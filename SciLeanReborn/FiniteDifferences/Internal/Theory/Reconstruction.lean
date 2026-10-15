module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Theory: ENO and WENO reconstruction

Mathlib-only definitions (no NumLean) for `SciLeanReborn.FiniteDifferences.Reconstruction`.
Cell averages are a function `v : ℤ → ℝ` (ENO) or a window `Fin 5 → ℝ` around the cell
(position `2`) for the WENO5 formulas.

* `undividedDifference`, `enoStencil`: the ENO stencil choice.
* `smoothnessIndicator`, `linearWeights`, `substencilValue`: the pieces of WENO5.
* `wenoWeights` (Jiang–Shu) and `wenoZWeights` (Borges et al.).
-/

@[expose] public section

namespace SciLeanReborn.Theory.FinDiff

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

end SciLeanReborn.Theory.FinDiff
