module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theory: the periodic second difference

Mathlib-only definition (no NumLean) of the second difference on `Fin n → ℝ` with wrap-around
indices, the reference for `SciLean.FinDiff.laplacian1D .periodic`.

* `periodicSecondDiff`: `(u (i - 1) - 2 u i + u (i + 1)) / h ^ 2`, the indices being `Fin n`
  arithmetic, so they wrap modulo `n`.
* `sum_comp_add_one`, `sum_comp_sub_one`: a sum over `Fin n` does not change when the index is
  shifted by one (cyclically).
* `sum_mul_periodicSecondDiff_comm`: summation by parts.
* `periodicSecondDiff_ground_state_transform`: the ground-state transform of the form
  `∑ u (-Δ u)` for a nowhere-zero `φ`.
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

/-- The ground-state transform of the periodic second difference: for a nowhere-zero grid function
`φ`, the form $⟨u, -Δ_h u⟩$ is the form weighted by the local energy $-(Δ_h φ)_i / φ_i$, plus
$1/h^2$ times the sum of $φ_i φ_{i+1} (u_{i+1}/φ_{i+1} - u_i/φ_i)^2$. It holds for every `h`
(both sides are `0` at `h = 0`).
Proof: routine (expand; the neighbour terms `u (i+1) ^ 2 * φ i / φ (i+1)` and
`u i ^ 2 * φ (i-1) / φ i` differ by a shift of the index, so their sums cancel). -/
theorem periodicSecondDiff_ground_state_transform {n : ℕ} [NeZero n] (h : ℝ)
    (φ u : Fin n → ℝ) (hφ : ∀ i, φ i ≠ 0) :
    ∑ i, u i * -periodicSecondDiff h u i =
      ∑ i, -periodicSecondDiff h φ i / φ i * u i ^ 2 +
        1 / h ^ 2 * ∑ i, φ i * φ (i + 1) * (u (i + 1) / φ (i + 1) - u i / φ i) ^ 2 := by
  by_cases h0 : h = 0
  · subst h0
    simp [periodicSecondDiff]
  have hh : h ^ 2 ≠ 0 := pow_ne_zero 2 h0
  set g : Fin n → ℝ := fun i => u i ^ 2 * φ (i - 1) / φ i with hg
  have hA : ∑ i, u i * u (i - 1) = ∑ i, u i * u (i + 1) := by
    rw [← sum_comp_add_one (fun i => u i * u (i - 1))]
    simp only [add_sub_cancel_right, mul_comm]
  have hG : ∑ i, (g (i + 1) - g i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_comp_add_one g, sub_self]
  have hL : ∑ i, u i * -periodicSecondDiff h u i =
      ∑ i, 1 / h ^ 2 * (2 * u i ^ 2 - u i * u (i - 1) - u i * u (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [periodicSecondDiff]
    field_simp
    ring
  have hR1 : ∀ i, -periodicSecondDiff h φ i / φ i * u i ^ 2 +
      1 / h ^ 2 * (φ i * φ (i + 1) * (u (i + 1) / φ (i + 1) - u i / φ i) ^ 2) =
      1 / h ^ 2 * (2 * u i ^ 2 - 2 * (u i * u (i + 1))) + 1 / h ^ 2 * (g (i + 1) - g i) := by
    intro i
    have h1 := hφ i
    have h2 := hφ (i + 1)
    simp only [periodicSecondDiff, hg, add_sub_cancel_right]
    field_simp
    ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, hL]
  simp only [hR1, Finset.sum_add_distrib, ← Finset.mul_sum, hG, mul_zero, add_zero]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hA]
  ring

end SciLean.Theory.FinDiff
