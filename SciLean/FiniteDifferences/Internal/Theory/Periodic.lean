/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.Interval.Finset.Fin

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
* `periodic_maxPrinciple`, `periodic_maxPrinciple_strict`, `periodic_form_injective`: the discrete
  maximum principle and injectivity of `-Δ_h / 2 + diag d` with `d > 0`.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Finset Fin.NatCast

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

/-! ### Discrete maximum principle for `-Δ_h / 2 + diag d` -/

/-- Weak maximum principle: if `-Δ_h y / 2 + d y ≥ 0` at every node and `d > 0`, then `y ≥ 0`.
Proof: routine (at a node of least `y` the second difference is `≥ 0`, so `d y ≥ 0`). -/
theorem periodic_maxPrinciple {n : ℕ} [NeZero n] (h : ℝ) (d y : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hrow : ∀ i, 0 ≤ -periodicSecondDiff h y i / 2 + d i * y i) : ∀ i, 0 ≤ y i := by
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  have h1 := hmin (i₀ - 1) (Finset.mem_univ _)
  have h2 := hmin (i₀ + 1) (Finset.mem_univ _)
  have hnn : 0 ≤ (y (i₀ - 1) - 2 * y i₀ + y (i₀ + 1)) / h ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg h)
  have h3 := hrow i₀
  simp only [periodicSecondDiff] at h3
  have h4 : 0 ≤ d i₀ * y i₀ := by linarith
  have h5 : 0 ≤ y i₀ :=
    not_lt.1 fun hneg => by nlinarith [hd i₀]
  exact fun j => h5.trans (hmin j (Finset.mem_univ j))

/-- Strong maximum principle: for `h ≠ 0`, if moreover the inequality is strict at some node, then
`y > 0` at every node (the grid is a cycle, so any zero of `y` spreads to all nodes).
Proof: routine (a zero of `y` forces its neighbours to be zero, by induction around the cycle). -/
theorem periodic_maxPrinciple_strict {n : ℕ} [NeZero n] (h : ℝ) (hh : h ≠ 0) (d y : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (hrow : ∀ i, 0 ≤ -periodicSecondDiff h y i / 2 + d i * y i)
    (hpos : ∃ j, 0 < -periodicSecondDiff h y j / 2 + d j * y j) : ∀ i, 0 < y i := by
  have hy0 := periodic_maxPrinciple h d y hd hrow
  have hh2 : 0 < h ^ 2 := by positivity
  -- a zero spreads to the next node
  have hnext : ∀ i, y i = 0 → y (i + 1) = 0 := by
    intro i hi
    have h3 := hrow i
    simp only [periodicSecondDiff, hi, mul_zero, sub_zero, add_zero] at h3
    have h4 : (y (i - 1) + y (i + 1)) / h ^ 2 ≤ 0 := by linarith
    have h5 : y (i - 1) + y (i + 1) ≤ 0 :=
      not_lt.1 fun hneg => by have := div_pos hneg hh2; linarith
    linarith [hy0 (i - 1), hy0 (i + 1)]
  have hprev : ∀ i, y i = 0 → y (i - 1) = 0 := by
    intro i hi
    have h3 := hrow i
    simp only [periodicSecondDiff, hi, mul_zero, sub_zero, add_zero] at h3
    have h4 : (y (i - 1) + y (i + 1)) / h ^ 2 ≤ 0 := by linarith
    have h5 : y (i - 1) + y (i + 1) ≤ 0 :=
      not_lt.1 fun hneg => by have := div_pos hneg hh2; linarith
    linarith [hy0 (i - 1), hy0 (i + 1)]
  intro i
  refine lt_of_le_of_ne (hy0 i) fun hi => ?_
  have hall : ∀ k : ℕ, y (i + (k : Fin n)) = 0 := by
    intro k
    induction k with
    | zero => simpa using hi.symm
    | succ k ih =>
      have := hnext _ ih
      simpa [Nat.cast_succ, add_assoc] using this
  have hzero : ∀ j, y j = 0 := by
    intro j
    have := hall ((j - i : Fin n) : ℕ)
    rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
  obtain ⟨j, hj⟩ := hpos
  simp only [periodicSecondDiff, hzero] at hj
  simp at hj

/-- The form `y ↦ -Δ_h y / 2 + d y` with `d > 0` is injective on the periodic grid.
Proof: routine (the weak maximum principle for `y - z` and `z - y`). -/
theorem periodic_form_injective {n : ℕ} [NeZero n] (h : ℝ) (d y z : Fin n → ℝ)
    (hd : ∀ i, 0 < d i)
    (hyz : ∀ i, -periodicSecondDiff h y i / 2 + d i * y i =
      -periodicSecondDiff h z i / 2 + d i * z i) : y = z := by
  have lin : ∀ (a b : Fin n → ℝ) (i : Fin n),
      periodicSecondDiff h (fun j => a j - b j) i = periodicSecondDiff h a i - periodicSecondDiff h b i := by
    intro a b i
    simp only [periodicSecondDiff]
    ring
  have h1 := periodic_maxPrinciple h d (fun j => y j - z j) hd (fun i => by
    rw [lin]; have := hyz i; linarith)
  have h2 := periodic_maxPrinciple h d (fun j => z j - y j) hd (fun i => by
    rw [lin]; have := hyz i; linarith)
  funext i
  have := h1 i
  have := h2 i
  linarith

end SciLean.Theory.FinDiff
