/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Theory: ENO and WENO reconstruction

Mathlib-only definitions (no NumLean) for `SciLean.FiniteDifferences.Reconstruction`.
Cell averages are a function `v : ℤ → ℝ` (ENO) or a window `Fin 5 → ℝ` around the cell
(position `2`) for the WENO5 formulas.

* `substencilWeights`: the weights of the reconstruction from `r` cell averages, as the solution
  of the moment system of the primitive.
* `undividedDifference`, `enoStencil`, `enoShift`, `enoValue`: the ENO stencil choice and value.
* `smoothnessIndicator`, `linearWeights`, `substencilValue`: the pieces of WENO5.
* `wenoWeights` (Jiang–Shu) and `wenoZWeights` (Borges et al.); `weno5Value`, `wenoZ5Value`.
* `weno3Value` and its pieces.
* `windowExt`: a window `Fin 5 → ℝ` of cell averages as a function on `ℤ`, centre cell `0`.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Matrix

/-- The weights `cⱼ`, `j = 0, …, r - 1`, of the reconstruction of the value at the right end of
a cell from the `r` cell averages of the stencil whose cells are `l` cells to the left of the
cell up to `r - 1 - l` to its right (unit spacing, cell `j` is `[j - l, j - l + 1]`): the
solution of the moment system `∑ⱼ cⱼ ((j - l + 1)^{q+1} - (j - l)^{q+1}) / (q + 1) = 1`,
`q < r`, which says that the reconstruction is exact on the monomials `yᵠ` (their cell averages
on the left, their value at the interface `1` on the right). For `l < r` the matrix is
invertible and the weights are unique; e.g. `r = 2`, `l = 1` gives `(-1/2, 3/2)` and `r = 3`,
`l = 1` gives `(-1/6, 5/6, 1/3)`. -/
noncomputable def substencilWeights (r l : ℕ) : Fin r → ℝ :=
  (Matrix.of fun (q j : Fin r) =>
      (((j : ℕ) - (l : ℝ) + 1) ^ ((q : ℕ) + 1) - ((j : ℕ) - (l : ℝ)) ^ ((q : ℕ) + 1)) /
        ((q : ℕ) + 1))⁻¹ *ᵥ fun _ => 1

/-- A window `v` of five cell averages `ū_{i-2}, …, ū_{i+2}` as a function on the cells
relative to the centre cell (`0` is position `2`; cells outside the window are `0`). -/
noncomputable def windowExt (v : Fin 5 → ℝ) (z : ℤ) : ℝ :=
  if h : 0 ≤ z + 2 ∧ z + 2 < 5 then v ⟨(z + 2).toNat, by omega⟩ else 0


/-- The undivided difference of order `r` of the cell data `v` starting at the cell `i`:
`Δ⁰ vᵢ = vᵢ`, `Δ^{r+1} vᵢ = Δ^r v_{i+1} - Δ^r vᵢ`. -/
noncomputable def undividedDifference (v : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, i => v i
  | r + 1, i => undividedDifference v r (i + 1) - undividedDifference v r i

/-- The ENO stencil of `r` cells for the cell `i`: the index of its leftmost cell. It is grown
from the cell `i`; with `s` cells, the neighbour is added on the left (the stencil starting at
`a - 1`) if its undivided difference of order `s` is not larger in absolute value than that of
the stencil starting at `a`, else on the right. Ties go left. -/
noncomputable def enoStencil (v : ℤ → ℝ) (i : ℤ) : ℕ → ℤ
  | 0 => i
  | 1 => i
  | r + 2 =>
    let a := enoStencil v i (r + 1)
    if |undividedDifference v (r + 1) (a - 1)| ≤ |undividedDifference v (r + 1) a| then a - 1
    else a

/-- The ENO choice of the `r`-cell stencil for the centre cell of the window `v`: the number of
cells of the stencil to the left of the centre cell (`enoStencil` of `windowExt v` at `0`). It
is `< r` for `r ≥ 1`. -/
noncomputable def enoShift (r : ℕ) (v : Fin 5 → ℝ) : ℕ :=
  (-(enoStencil (windowExt v) 0 r)).toNat

/-- The ENO reconstruction `u⁻` at the right interface of the centre cell of the window `v`
from the `r` cells chosen by `enoShift`. -/
noncomputable def enoValue (r : ℕ) (v : Fin 5 → ℝ) : ℝ :=
  ∑ j : Fin r, substencilWeights r (enoShift r v) j *
    windowExt v ((j : ℕ) - (enoShift r v : ℤ))

/-- The smoothness indicator `βₖ` of the substencil `Sₖ` of the window `v` (Jiang and Shu 1996,
Eq. 2.17, unchecked). -/
noncomputable def smoothnessIndicator (k : Fin 3) (v : Fin 5 → ℝ) : ℝ :=
  match k with
  | 0 => 13 / 12 * (v 0 - 2 * v 1 + v 2) ^ 2 + 1 / 4 * (v 0 - 4 * v 1 + 3 * v 2) ^ 2
  | 1 => 13 / 12 * (v 1 - 2 * v 2 + v 3) ^ 2 + 1 / 4 * (v 1 - v 3) ^ 2
  | 2 => 13 / 12 * (v 2 - 2 * v 3 + v 4) ^ 2 + 1 / 4 * (3 * v 2 - 4 * v 3 + v 4) ^ 2

/-- The linear weights `d = (1/10, 3/5, 3/10)`. -/
noncomputable def linearWeights : Fin 3 → ℝ := ![1 / 10, 3 / 5, 3 / 10]

/-- The third-order reconstruction `qₖ` of the right interface value of the centre cell from the
substencil `Sₖ` of the window `v` (Jiang and Shu 1996, Eq. 2.11, unchecked). -/
noncomputable def substencilValue (k : Fin 3) (v : Fin 5 → ℝ) : ℝ :=
  match k with
  | 0 => (2 * v 0 - 7 * v 1 + 11 * v 2) / 6
  | 1 => (-v 1 + 5 * v 2 + 2 * v 3) / 6
  | 2 => (2 * v 2 + 5 * v 3 - v 4) / 6

/-- The nonlinear weights of WENO-JS: `αₖ = dₖ / (ε + βₖ)^p`, `ωₖ = αₖ / ∑ⱼ αⱼ`. -/
noncomputable def wenoWeights (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  (linearWeights k / (ε + smoothnessIndicator k v) ^ p) /
    ∑ j, linearWeights j / (ε + smoothnessIndicator j v) ^ p

/-- The nonlinear weights of WENO-Z with `τ = |β₀ - β₂|`:
`αₖ = dₖ (1 + (τ / (ε + βₖ))^p)`, `ωₖ = αₖ / ∑ⱼ αⱼ`. -/
noncomputable def wenoZWeights (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  let τ := |smoothnessIndicator 0 v - smoothnessIndicator 2 v|
  (linearWeights k * (1 + (τ / (ε + smoothnessIndicator k v)) ^ p)) /
    ∑ j, linearWeights j * (1 + (τ / (ε + smoothnessIndicator j v)) ^ p)

/-- The WENO-JS value `∑ₖ ωₖ qₖ` at the right interface of the centre cell of the window. -/
noncomputable def weno5Value (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) : ℝ :=
  ∑ k, wenoWeights ε p v k * substencilValue k v

/-- The WENO-Z value `∑ₖ ωₖ qₖ` at the right interface of the centre cell of the window. -/
noncomputable def wenoZ5Value (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) : ℝ :=
  ∑ k, wenoZWeights ε p v k * substencilValue k v

/-- The linear weights `(1/3, 2/3)` of the two two-cell substencils of WENO3. -/
noncomputable def linearWeights3 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

/-- The two-cell reconstructions of the right interface value of the centre cell: `(-v₁ + 3 v₂) / 2`
from `(ū_{i-1}, ū_i)` and `(v₂ + v₃) / 2` from `(ū_i, ū_{i+1})`. -/
noncomputable def substencilValue3 (k : Fin 2) (v : Fin 5 → ℝ) : ℝ :=
  match k with
  | 0 => (3 * v 2 - v 1) / 2
  | 1 => (v 2 + v 3) / 2

/-- The smoothness indicators of the two-cell substencils: the squared differences
`(v₂ - v₁)²` and `(v₃ - v₂)²`. -/
noncomputable def smoothnessIndicator3 (k : Fin 2) (v : Fin 5 → ℝ) : ℝ :=
  match k with
  | 0 => (v 2 - v 1) ^ 2
  | 1 => (v 3 - v 2) ^ 2

/-- The nonlinear weights of WENO3 (Jiang–Shu type): `αₖ = dₖ / (ε + βₖ)^p`, normalized. -/
noncomputable def weno3Weights (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 2) : ℝ :=
  (linearWeights3 k / (ε + smoothnessIndicator3 k v) ^ p) /
    ∑ j, linearWeights3 j / (ε + smoothnessIndicator3 j v) ^ p

/-- The WENO3 value `∑ₖ ωₖ qₖ` at the right interface of the centre cell of the window. -/
noncomputable def weno3Value (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) : ℝ :=
  ∑ k, weno3Weights ε p v k * substencilValue3 k v

end SciLean.Theory.FinDiff
