module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring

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

/-- The periodic second difference is symmetric: it can be moved from one grid function to the
other inside a sum over the nodes (summation by parts).
Proof: routine (split the sums, reindex the two neighbour sums with `sum_comp_add_one` and
`sum_comp_sub_one`). -/
theorem sum_mul_periodicSecondDiff_comm {n : ℕ} [NeZero n] (h : ℝ) (u v : Fin n → ℝ) :
    ∑ i, v i * periodicSecondDiff h u i = ∑ i, periodicSecondDiff h v i * u i := by
  have h1 : ∑ i, v i * u (i + 1) = ∑ i, v (i - 1) * u i := by
    rw [← sum_comp_sub_one (fun i => v i * u (i + 1))]
    simp only [sub_add_cancel]
  have h2 : ∑ i, v i * u (i - 1) = ∑ i, v (i + 1) * u i := by
    rw [← sum_comp_add_one (fun i => v i * u (i - 1))]
    simp only [add_sub_cancel_right]
  have e1 : ∑ i, v i * periodicSecondDiff h u i =
      (∑ i, v i * u (i - 1) - 2 * ∑ i, v i * u i + ∑ i, v i * u (i + 1)) / h ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [periodicSecondDiff]
    ring
  have e2 : ∑ i, periodicSecondDiff h v i * u i =
      (∑ i, v (i - 1) * u i - 2 * ∑ i, v i * u i + ∑ i, v (i + 1) * u i) / h ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [periodicSecondDiff]
    ring
  rw [e1, e2, h1, h2]
  ring

end SciLean.Theory.FinDiff
