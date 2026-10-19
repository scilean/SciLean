module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# ENO and WENO reconstruction: the window formulas and the interface loop

The value at the right interface of a cell from the five cell averages
`v0 … v4 = ū_{i-2} … ū_{i+2}` around it (the centre cell is `v2`), by the five methods of
`Reconstruction`, and the loop that applies them to every interface of `ū : R^[n]`. Each window
formula has the arithmetic of the Theory definition of `Internal/Theory/Reconstruction.lean`
(same expressions, same grouping; `sq x` and `powNat x p` are `x ^ 2` and `x ^ p`, spelled with
multiplications for `p ≤ 2` so that `Float` makes no call of `pow`), so that the Spec at `ℝ` is algebra.

Sources (all formulas are written from memory of the papers, unchecked, and tested against the
NumPy model of `SciLeanRebornTests/reference/plan_values.py` and against exact reconstructions
of polynomials):

* ENO: Harten, Engquist, Osher, Chakravarthy, JCP 71 (1987); Shu, *Essentially non-oscillatory and
  weighted essentially non-oscillatory schemes for hyperbolic conservation laws*, ICASE Report
  97-65 (1998), §2.1 (the stencil is grown cell by cell by the smaller undivided difference; the
  value is the Newton form, written here with the coefficients `c_{rj}` of the stencil's shift,
  Shu's Table 2.1).
* WENO5-JS: Jiang and Shu, *Efficient implementation of weighted ENO schemes*, JCP 126 (1996),
  the substencil values Eq. 2.11, the smoothness indicators Eq. 2.17, the linear weights
  `(1/10, 3/5, 3/10)` and `αₖ = dₖ / (ε + βₖ)^p`, `ε = 1e-6`, `p = 2` (Eq. 2.59).
* WENO3: the same with the two two-cell substencils (linear weights `(1/3, 2/3)`,
  `β = (ū_i - ū_{i-1})², (ū_{i+1} - ū_i)²`).
* WENO-Z: Borges, Carmona, Costa, Don, *An improved weighted essentially non-oscillatory scheme
  for hyperbolic conservation laws*, JCP 227 (2008): `τ₅ = |β₀ - β₂|` and
  `αₖ = dₖ (1 + (τ₅ / (ε + βₖ))^p)`.

**ENO.** `eno2Window`: the cells `(i-1, i)` if `|ū_i - ū_{i-1}| ≤ |ū_{i+1} - ū_i|`, else
`(i, i+1)`; ties go left, as in `enoStencil`. `eno3Window` grows that stencil by one cell: the
neighbour on the left if `|Δ²|` of the stencil starting one cell further left is `≤ |Δ²|` of the
stencil at the current start, else on the right (ties left); the value is the three-cell
reconstruction with the coefficients of that stencil (`substencilValue`: `(2 v0 - 7 v1 + 11 v2) / 6`,
`(-v1 + 5 v2 + 2 v3) / 6`, `(2 v2 + 5 v3 - v4) / 6`), the Newton form of Shu's procedure written
with the `c_{rj}`.

**WENO.** `weno5Window`: `αₖ = dₖ / (ε + βₖ)^p` and the value `(∑ₖ αₖ qₖ) / ∑ₖ αₖ` (the sums from the
left; at `ℝ` this is `∑ₖ (αₖ / ∑ α) qₖ` also when the sum is `0`). `wenoZ5Window` and
`weno3Window` likewise.

**Interfaces.** `interfaceValues method get i = (u⁻, u⁺)` at the interface `i + 1/2`: `u⁻` is
`windowValue` on `get (i-2) … get (i+2)`, `u⁺` the same formula on the mirrored window
`get (i+3), get (i+2), get (i+1), get i, get (i-1)` (centre cell `i + 1`). It is generic in the
reader `get : ℤ → R`, so that the finite-difference WENO of `ConservationLaws` reuses it on the
split fluxes. `reconstructInPlace` reads the cells through `Stencil.read bc 1 ū`: one loop over
the interfaces `i < n` that writes the entry `i` of both buffers once and never reads them, with
the six cells read directly from `ū` where `2 ≤ i` and `i + 3 < n` (the same values), no
allocation inside.

**Ghost cells (reconstruction has no spacing).** The cells outside `0, …, n - 1` are those of
`Stencil.read bc 1`:

* `periodic`: the index modulo `n`;
* `dirichlet left right`: the ghost cells `-1` and `n` are `left` and `right`, further ones by linear
  extrapolation of the two nearest cells (`ū₋ⱼ = left + (j - 1)(left - ū₀)`, `ūₙ₋₁₊ⱼ = right +
  (j - 1)(right - ūₙ₋₁)`);
* `neumann left right`: unit spacing, `ū₋ⱼ = ū_j - 2 j left` and `ūₙ₋₁₊ⱼ = ū_{n-1-j} + 2 j right`
  (`left` and `right` are the differences per cell; indices that fall outside the grid are clamped
  to the nearest cell);
* `oneSided`: no ghost values, the nearest cell (constant extrapolation).

For `n = 0` every value is `0`. The loop is total for every `n`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff

open NumLean SciLeanReborn.FinDiff
open SciLeanReborn.Impl.LinearAlgebra (rle)

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The square `x * x` (`x ^ 2` at `ℝ`; the multiplication, not a call of `pow`, at `Float`). -/
@[inline] def sq (x : R) : R := x * x

/-- `x ^ p` for a natural `p`, with the exponents `0`, `1`, `2` (the defaults `p = 1`, `2` of the
weights) as `1`, `x`, `x * x` and `x ^ p` otherwise: the same value at `ℝ`, and at `Float` no
call of `pow` for the defaults. -/
@[inline] def powNat (x : R) (p : ℕ) : R :=
  match p with
  | 0 => 1
  | 1 => x
  | 2 => x * x
  | _ => x ^ p

/-- ENO2 at the right interface of the centre cell `v2`: `(3 v2 - v1) / 2` from the cells
`(v1, v2)` if `|v2 - v1| ≤ |v3 - v2|` (ties go left), else `(v2 + v3) / 2`. -/
@[inline] def eno2Window (v1 v2 v3 : R) : R :=
  if rle (ROps.abs (v2 - v1)) (ROps.abs (v3 - v2)) then (3 * v2 - v1) / 2 else (v2 + v3) / 2

/-- ENO3 at the right interface of the centre cell `v2`: the three-cell stencil grown from the
ENO2 choice by the smaller `|Δ²|` (ties go left), with the three-cell coefficients of its
position. With `dₖ = v_{k+1} - vₖ`, `Δ²` of the stencil starting `s` cells before the centre
is `d_{3-s} - d_{2-s}`. -/
@[inline] def eno3Window (v0 v1 v2 v3 v4 : R) : R :=
  let d0 : R := v1 - v0
  let d1 : R := v2 - v1
  let d2 : R := v3 - v2
  let d3 : R := v4 - v3
  if rle (ROps.abs d1) (ROps.abs d2) then
    if rle (ROps.abs (d1 - d0)) (ROps.abs (d2 - d1)) then (2 * v0 - 7 * v1 + 11 * v2) / 6
    else (-v1 + 5 * v2 + 2 * v3) / 6
  else
    if rle (ROps.abs (d2 - d1)) (ROps.abs (d3 - d2)) then (-v1 + 5 * v2 + 2 * v3) / 6
    else (2 * v2 + 5 * v3 - v4) / 6

/-- The normalized combination `(α₀ q₀ + α₁ q₁ + α₂ q₂) / (α₀ + α₁ + α₂)` of three substencil
values. -/
@[inline] def combine3 (α0 α1 α2 q0 q1 q2 : R) : R :=
  (α0 * q0 + α1 * q1 + α2 * q2) / (α0 + α1 + α2)

/-- The Jiang–Shu smoothness indicators `(β₀, β₁, β₂)` of the window. -/
@[inline] def smoothness5 (v0 v1 v2 v3 v4 : R) : R × R × R :=
  (13 / 12 * sq (v0 - 2 * v1 + v2) + 1 / 4 * sq (v0 - 4 * v1 + 3 * v2),
   13 / 12 * sq (v1 - 2 * v2 + v3) + 1 / 4 * sq (v1 - v3),
   13 / 12 * sq (v2 - 2 * v3 + v4) + 1 / 4 * sq (3 * v2 - 4 * v3 + v4))

/-- WENO3 (Jiang–Shu weights `ε`, `p`, linear weights `(1/3, 2/3)`) at the right interface of
the centre cell `v2`: `βₖ = (v2 - v1)², (v3 - v2)²`, `qₖ = (3 v2 - v1) / 2, (v2 + v3) / 2`. -/
@[inline] def weno3Window (ε : R) (p : ℕ) (v1 v2 v3 : R) : R :=
  let α0 : R := 1 / 3 / powNat (ε + sq (v2 - v1)) p
  let α1 : R := 2 / 3 / powNat (ε + sq (v3 - v2)) p
  (α0 * ((3 * v2 - v1) / 2) + α1 * ((v2 + v3) / 2)) / (α0 + α1)

/-- WENO5-JS at the right interface of the centre cell `v2`: `αₖ = dₖ / (ε + βₖ)^p`,
`d = (1/10, 3/5, 3/10)`, the value `(∑ₖ αₖ qₖ) / ∑ₖ αₖ`. -/
@[inline] def weno5Window (ε : R) (p : ℕ) (v0 v1 v2 v3 v4 : R) : R :=
  let β := smoothness5 v0 v1 v2 v3 v4
  combine3 (1 / 10 / powNat (ε + β.1) p) (3 / 5 / powNat (ε + β.2.1) p)
    (3 / 10 / powNat (ε + β.2.2) p)
    ((2 * v0 - 7 * v1 + 11 * v2) / 6) ((-v1 + 5 * v2 + 2 * v3) / 6)
    ((2 * v2 + 5 * v3 - v4) / 6)

/-- WENO-Z at the right interface of the centre cell `v2`: `τ = |β₀ - β₂|`,
`αₖ = dₖ (1 + (τ / (ε + βₖ))^p)`, the value `(∑ₖ αₖ qₖ) / ∑ₖ αₖ`. -/
@[inline] def wenoZ5Window (ε : R) (p : ℕ) (v0 v1 v2 v3 v4 : R) : R :=
  let β := smoothness5 v0 v1 v2 v3 v4
  let τ : R := ROps.abs (β.1 - β.2.2)
  combine3 (1 / 10 * (1 + powNat (τ / (ε + β.1)) p)) (3 / 5 * (1 + powNat (τ / (ε + β.2.1)) p))
    (3 / 10 * (1 + powNat (τ / (ε + β.2.2)) p))
    ((2 * v0 - 7 * v1 + 11 * v2) / 6) ((-v1 + 5 * v2 + 2 * v3) / 6)
    ((2 * v2 + 5 * v3 - v4) / 6)

/-- The value at the right interface of the centre cell `v2` of the window `v0 … v4` by the
method `method`: the window formula of the method. -/
@[inline] def windowValue (method : Reconstruction R) (v0 v1 v2 v3 v4 : R) : R :=
  match method with
  | .eno2 => eno2Window v1 v2 v3
  | .eno3 => eno3Window v0 v1 v2 v3 v4
  | .weno3 ε p => weno3Window ε p v1 v2 v3
  | .weno5 ε p => weno5Window ε p v0 v1 v2 v3 v4
  | .wenoZ5 ε p => wenoZ5Window ε p v0 v1 v2 v3 v4

/-- The two values `(u⁻, u⁺)` at the interface `i + 1/2` from the cells `get`: `u⁻` is
`windowValue` on `get (i-2) … get (i+2)`, `u⁺` the same on the mirrored window
`get (i+3), get (i+2), get (i+1), get i, get (i-1)`. -/
@[inline] def interfaceValues (method : Reconstruction R) (get : ℤ → R) (i : ℤ) : R × R :=
  (windowValue method (get (i - 2)) (get (i - 1)) (get i) (get (i + 1)) (get (i + 2)),
   windowValue method (get (i + 3)) (get (i + 2)) (get (i + 1)) (get i) (get (i - 1)))

/-- Both interface values of every cell of `ū : R^[n]`, written into `dstMinus` and `dstPlus`:
entry `i` is `interfaceValues method (Stencil.read bc 1 ū) i`; where `2 ≤ i` and `i + 3 < n`
the six cells `ū_{i-2}, …, ū_{i+3}` are read directly (the same values). One loop that writes
each entry of both buffers once and never reads them. -/
def reconstructInPlace {n : ℕ} (method : Reconstruction R) (bc : Boundary R) (ū : R^[n])
    (dstMinus dstPlus : R^[n]) : R^[n] × R^[n] :=
  Id.run do
    let mut dm := dstMinus
    let mut dp := dstPlus
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      let (um, up) : R × R :=
        if h : 2 ≤ i ∧ i + 3 < n then
          let c0 : R := ū.get ⟨i - 2, by omega⟩
          let c1 : R := ū.get ⟨i - 1, by omega⟩
          let c2 : R := ū.get ⟨i, by omega⟩
          let c3 : R := ū.get ⟨i + 1, by omega⟩
          let c4 : R := ū.get ⟨i + 2, by omega⟩
          let c5 : R := ū.get ⟨i + 3, by omega⟩
          (windowValue method c0 c1 c2 c3 c4, windowValue method c5 c4 c3 c2 c1)
        else interfaceValues method (Stencil.read bc 1 ū) (i : ℤ)
      dm := dm.set ⟨i, hi'⟩ um
      dp := dp.set ⟨i, hi'⟩ up
    return (dm, dp)

end SciLeanReborn.Impl.FinDiff
