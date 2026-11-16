module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Theory: the periodic second difference

Mathlib-only definition (no NumLean) of the second difference on `Fin n → ℝ` with wrap-around
indices, the reference for `SciLean.FinDiff.laplacian1D .periodic`.

* `periodicSecondDiff`: `(u (i - 1) - 2 u i + u (i + 1)) / h ^ 2`, the indices being `Fin n`
  arithmetic, so they wrap modulo `n`.
* `sum_comp_add_one`, `sum_comp_sub_one`: a sum over `Fin n` does not change when the index is
  shifted by one (cyclically).
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Finset

/-- The periodic second difference of `u` with step `h` at the node `i`: the indices `i - 1` and
`i + 1` wrap modulo `n`.
Proof: none (a definition). -/
noncomputable def periodicSecondDiff {n : ℕ} [NeZero n] (h : ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  (u (i - 1) - 2 * u i + u (i + 1)) / h ^ 2

/-- Shifting the summation index by `+1` modulo `n` does not change a sum over `Fin n`.
Proof: routine (`Equiv.sum_comp` with `Equiv.addRight 1`). -/
theorem sum_comp_add_one {n : ℕ} [NeZero n] (g : Fin n → ℝ) : ∑ i, g (i + 1) = ∑ i, g i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g

/-- Shifting the summation index by `-1` modulo `n` does not change a sum over `Fin n`.
Proof: routine (`Equiv.sum_comp` with `Equiv.subRight 1`). -/
theorem sum_comp_sub_one {n : ℕ} [NeZero n] (g : Fin n → ℝ) : ∑ i, g (i - 1) = ∑ i, g i :=
  Equiv.sum_comp (Equiv.subRight (1 : Fin n)) g

end SciLean.Theory.FinDiff
