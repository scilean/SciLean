/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Internal.Impl.Reconstruction
public import SciLean.FiniteDifferences.Internal.Impl.Stencils
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Scalar conservation laws: limiters, numerical fluxes, global speed and CFL step

The `Impl` of `Limiter.phi`, `Flux.eval`, `ConservationLaw.globalSpeed` and `cflStep`, generic in
`[RealModelOps R Rs]`. Each formula has the arithmetic and the grouping of the Theory definition
of `Internal/Theory/ConservationLaws.lean` (`ROps.max`, `ROps.min`, `ROps.abs` of
`LinearAlgebra/Internal/Impl/Scalar.lean` are `max`, `min`, `|·|` at `ℝ`), so that the Spec at
`ℝ` is algebra.

* `limiterPhi`: the five slope limiters.
* `globalSpeed`: `maxᵢ |f' uᵢ|` by one loop, accumulator from `0`.
* `laxFriedrichsFlux`, `fluxEval`: the numerical fluxes.
* `cflStep`: `cfl · h / α`, `cfl · h` for the speed `α = 0`.
* `musclSlope`, `interfaceFlux`, `interfaceFluxAt`, `rhsInPlace`: the flux at an interface from
  six cells and the semidiscrete right-hand side.

**The right-hand side.** `rhsInPlace` computes `α = globalSpeed law u` once and the flux at the
interface `-1/2`, then one loop over the cells `i < n` computes the flux `F` at `i + 1/2` and
writes `-(F - Fprev) / h`, `Fprev := F`: each interface flux once. `interfaceFlux` takes the cells
`i - 2 … i + 3`; `.weno rec` evaluates `law.flux` once per cell, splits `f^± = (f ± α c) / 2`, and
adds `windowValue rec` of `f^+` on `i - 2 … i + 2` and of `f^-` on the mirrored window
`i + 3 … i - 1`; `.muscl lim flux` takes the states `uL = c₂ + slope(c₁, c₂, c₃) / 2` and
`uR = c₃ - slope(c₂, c₃, c₄) / 2`. Where `2 ≤ i` and `i + 3 < n` the cells are read directly
from `u`, elsewhere through `Stencil.read bc h u` (the ghost values at the real spacing `h`:
periodic modulo `n`, Dirichlet by linear extrapolation, Neumann with the derivative at spacing
`h`, `oneSided` the nearest node). The old contents of `dst` are never read; the loop is total.
-/

@[expose] public section

namespace SciLean.Impl.FinDiff

open NumLean SciLean.FinDiff
open SciLean.Impl.LinearAlgebra (req)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The limiter function `φ(r)`: `minmod` `max 0 (min r 1)`, `vanLeer` `(r + |r|) / (1 + |r|)`,
`superbee` `max 0 (max (min (2 r) 1) (min r 2))`, `mc` `max 0 (min (min (2 r) ((1 + r) / 2)) 2)`,
`none` `0`. -/
@[inline] def limiterPhi (lim : Limiter) (r : R) : R :=
  match lim with
  | .minmod => ROps.max 0 (ROps.min r 1)
  | .vanLeer => (r + ROps.abs r) / (1 + ROps.abs r)
  | .superbee => ROps.max 0 (ROps.max (ROps.min (2 * r) 1) (ROps.min r 2))
  | .mc => ROps.max 0 (ROps.min (ROps.min (2 * r) ((1 + r) / 2)) 2)
  | .none => 0

/-- The global speed `maxᵢ |f' uᵢ|` of the grid data `u`: one loop over the nodes with the
accumulator started at `0`. `0` for `n = 0`. Specialized on `law` (see `rhsInPlace`). -/
@[specialize law]
def globalSpeed {n : ℕ} (law : ConservationLaw R) (u : R^[n]) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    acc := ROps.max acc (ROps.abs (law.speed (u.get ⟨i, hi'⟩)))
  return acc

/-- The Lax–Friedrichs flux of the law with the speed `s`: `(f a + f b) / 2 - s (b - a) / 2`. -/
@[inline] def laxFriedrichsFlux (law : ConservationLaw R) (s a b : R) : R :=
  (law.flux a + law.flux b) / 2 - s * (b - a) / 2

/-- The numerical flux `F(a, b)`: Lax–Friedrichs with the speed `α'` of `.laxFriedrichs α'`, the
argument `α` for `.globalLaxFriedrichs`, and `max |f' a| |f' b|` for `.rusanov`. -/
@[inline] def fluxEval (flux : Flux R) (law : ConservationLaw R) (α a b : R) : R :=
  match flux with
  | .laxFriedrichs α' => laxFriedrichsFlux law α' a b
  | .globalLaxFriedrichs => laxFriedrichsFlux law α a b
  | .rusanov => laxFriedrichsFlux law (ROps.max (ROps.abs (law.speed a)) (ROps.abs (law.speed b))) a b

/-- The largest stable explicit step: `cfl · h / α` with `α = globalSpeed law u`, and `cfl · h`
when `α` is `0` (the test is exact, `α ≥ 0`). -/
def cflStep {n : ℕ} (law : ConservationLaw R) (u : R^[n]) (h cfl : R) : R :=
  let α := globalSpeed law u
  if α ≤ 0 then cfl * h else cfl * h / α

/-- The limited slope of the cell `b` with the neighbours `a` and `c`: `φ(r) (c - b)` with
`r = (b - a) / (c - b)`, and `0` when `c - b` is `0` (exact test). -/
@[inline] def musclSlope (lim : Limiter) (a b c : R) : R :=
  if req (c - b) 0 then 0 else limiterPhi lim ((b - a) / (c - b)) * (c - b)

/-- The flux at the interface `i + 1/2` from the cells `c0 … c5 = u_{i-2} … u_{i+3}`. `.weno rec`:
`law.flux` once per cell, `f^±ⱼ = (fⱼ ± α cⱼ) / 2`, and `windowValue rec` of `f^+₀ … f^+₄` plus
`windowValue rec` of `f^-₅ … f^-₁`. `.muscl lim flux`: the states
`uL = c₂ + slope(c₁, c₂, c₃) / 2`, `uR = c₃ - slope(c₂, c₃, c₄) / 2` and `fluxEval flux law α uL
uR`. -/
@[inline] def interfaceFlux (law : ConservationLaw R) (scheme : Scheme R) (α : R)
    (c0 c1 c2 c3 c4 c5 : R) : R :=
  match scheme with
  | .weno rec =>
    let f0 : R := law.flux c0
    let f1 : R := law.flux c1
    let f2 : R := law.flux c2
    let f3 : R := law.flux c3
    let f4 : R := law.flux c4
    let f5 : R := law.flux c5
    windowValue rec ((f0 + α * c0) / 2) ((f1 + α * c1) / 2) ((f2 + α * c2) / 2)
        ((f3 + α * c3) / 2) ((f4 + α * c4) / 2) +
      windowValue rec ((f5 - α * c5) / 2) ((f4 - α * c4) / 2) ((f3 - α * c3) / 2)
        ((f2 - α * c2) / 2) ((f1 - α * c1) / 2)
  | .muscl lim flux =>
    let uL : R := c2 + musclSlope lim c1 c2 c3 / 2
    let uR : R := c3 - musclSlope lim c2 c3 c4 / 2
    fluxEval flux law α uL uR

/-- `interfaceFlux` on the cells `get (i - 2) … get (i + 3)` of a reader `get : ℤ → R`. -/
@[inline] def interfaceFluxAt (law : ConservationLaw R) (scheme : Scheme R) (α : R)
    (get : ℤ → R) (i : ℤ) : R :=
  interfaceFlux law scheme α (get (i - 2)) (get (i - 1)) (get i) (get (i + 1)) (get (i + 2))
    (get (i + 3))

/-- The semidiscrete right-hand side `-(F_{i+1/2} - F_{i-1/2}) / h` written into `dst`: see the
module docstring. `dst` is only written, never read.

`@[specialize law]`: the fields `flux` and `speed` of a `ConservationLaw` are closures, which the
compiler does not specialize on by default (a structure argument is not higher-order), so the
generic `Float` copy calls `law.flux` through `lean_apply_1` with a boxed argument and result, six
times per interface. With the attribute a call site with a known law (a constructor or an
`@[inline]` constant) gets a copy where `f` is a direct call on unboxed floats. `scheme` is not
specialized on: the copy would rebuild its literal parameters (`ε = 1e-6` of `.weno`) by
`Rat.ofScientific` and `Float.ofRat` on every pass of the loop; as an object, its fields are
computed once. -/
@[specialize law]
def rhsInPlace {n : ℕ} (law : ConservationLaw R) (scheme : Scheme R) (bc : Boundary R) (h : R)
    (u dst : R^[n]) : R^[n] :=
  Id.run do
    let α : R := globalSpeed law u
    let mut d := dst
    let mut fprev : R := interfaceFluxAt law scheme α (Stencil.read bc h u) (-1)
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      let F : R :=
        if hh : 2 ≤ i ∧ i + 3 < n then
          interfaceFlux law scheme α (u.get ⟨i - 2, by omega⟩) (u.get ⟨i - 1, by omega⟩)
            (u.get ⟨i, by omega⟩) (u.get ⟨i + 1, by omega⟩) (u.get ⟨i + 2, by omega⟩)
            (u.get ⟨i + 3, by omega⟩)
        else interfaceFluxAt law scheme α (Stencil.read bc h u) (i : ℤ)
      d := d.set ⟨i, hi'⟩ (-(F - fprev) / h)
      fprev := F
    return d

end SciLean.Impl.FinDiff
