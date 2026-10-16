module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# Scalar conservation laws: limiters, numerical fluxes, global speed and CFL step

The `Impl` of `Limiter.phi`, `Flux.eval`, `ConservationLaw.globalSpeed` and `cflStep`, generic in
`[RealModelOps R Rs]`. Each formula has the arithmetic and the grouping of the Theory definition
of `Internal/Theory/ConservationLaws.lean` (`rmax`, `rmin`, `rabs` of
`LinearAlgebra/Internal/Impl/Scalar.lean` are `max`, `min`, `|·|` at `ℝ`), so that the Spec at
`ℝ` is algebra.

* `limiterPhi`: the five slope limiters.
* `globalSpeed`: `maxᵢ |f' uᵢ|` by one loop, accumulator from `0`.
* `laxFriedrichsFlux`, `fluxEval`: the numerical fluxes.
* `cflStep`: `cfl · h / α`, `cfl · h` for the speed `α = 0`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff

open NumLean SciLeanReborn.FinDiff
open SciLeanReborn.Impl.LinearAlgebra (rle rmax rmin rabs)

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The limiter function `φ(r)`: `minmod` `max 0 (min r 1)`, `vanLeer` `(r + |r|) / (1 + |r|)`,
`superbee` `max 0 (max (min (2 r) 1) (min r 2))`, `mc` `max 0 (min (min (2 r) ((1 + r) / 2)) 2)`,
`none` `0`. -/
@[inline] def limiterPhi (lim : Limiter) (r : R) : R :=
  match lim with
  | .minmod => rmax 0 (rmin r 1)
  | .vanLeer => (r + rabs r) / (1 + rabs r)
  | .superbee => rmax 0 (rmax (rmin (2 * r) 1) (rmin r 2))
  | .mc => rmax 0 (rmin (rmin (2 * r) ((1 + r) / 2)) 2)
  | .none => 0

/-- The global speed `maxᵢ |f' uᵢ|` of the grid data `u`: one loop over the nodes with the
accumulator started at `0`. `0` for `n = 0`. -/
def globalSpeed {n : ℕ} (law : ConservationLaw R) (u : R^[n]) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    acc := rmax acc (rabs (law.speed (u.get ⟨i, hi'⟩)))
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
  | .rusanov => laxFriedrichsFlux law (rmax (rabs (law.speed a)) (rabs (law.speed b))) a b

/-- The largest stable explicit step: `cfl · h / α` with `α = globalSpeed law u`, and `cfl · h`
when `α` is `0` (the test is exact, `α ≥ 0`). -/
def cflStep {n : ℕ} (law : ConservationLaw R) (u : R^[n]) (h cfl : R) : R :=
  let α := globalSpeed law u
  if rle α 0 then cfl * h else cfl * h / α

end SciLeanReborn.Impl.FinDiff
