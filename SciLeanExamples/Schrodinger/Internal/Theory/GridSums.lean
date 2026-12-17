/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theory: sums over a periodic grid

* `sq_sub_le_card_div_mul_sum_jumps`: Cauchy–Schwarz along the grid. The squared difference of two values of `w` is
  at most `n / c` times the weighted sum of the squared jumps of `w` between neighbouring nodes
  (the node after the last one is the first).
* `abs_sub_inv_sqrt_le`: a positive function `w` with `h * ∑ i, (w i * φ i) ^ 2 = 1` whose values
  differ by at most `D` is within `D` of `1 / √(h * ∑ i, φ i ^ 2)`.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open Finset Fin.NatCast

/-- Cauchy–Schwarz along the periodic grid: for weights `a k ≥ c > 0`, the squared difference of
two values of `w` is at most `n / c` times `∑ k, a k * (w (k + 1) - w k) ^ 2`. Here `k + 1` is
the next node, and the node after the last is the first. -/
theorem sq_sub_le_card_div_mul_sum_jumps {n : ℕ} [NeZero n] (w a : Fin n → ℝ) {c : ℝ}
    (hc : 0 < c) (ha : ∀ k, c ≤ a k) (i j : Fin n) :
    (w j - w i) ^ 2 ≤ n / c * ∑ k, a k * (w (k + 1) - w k) ^ 2 := by
  -- the jumps
  set d : Fin n → ℝ := fun k => w (k + 1) - w k with hd
  -- one path from `i` to `j`, for `i ≤ j`
  have path : ∀ i j : Fin n, i.1 ≤ j.1 → (w j - w i) ^ 2 ≤ n * ∑ k, d k ^ 2 := by
    intro i j hij
    set g : ℕ → ℝ := fun m => w (m : Fin n) with hg
    have hstep : ∀ m : ℕ, g (m + 1) - g m = d (m : Fin n) := fun m => by
      simp only [hg, hd, Nat.cast_succ]
    have htel : w j - w i = ∑ m ∈ Ico i.1 j.1, d (m : Fin n) := by
      rw [← Finset.sum_congr rfl fun m _ => hstep m, Finset.sum_Ico_sub g hij]
      simp [hg]
    have habs : |w j - w i| ≤ ∑ k : Fin n, |d k| := by
      rw [htel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have := Fin.sum_univ_eq_sum_range (fun m : ℕ => |d (m : Fin n)|) n
      simp only [Fin.cast_val_eq_self] at this
      rw [this]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_range]
      exact hm.2.trans_le (Nat.le_of_lt_succ (by omega))
    calc (w j - w i) ^ 2 = |w j - w i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ k : Fin n, |d k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (Finset.univ : Finset (Fin n)).card * ∑ k, |d k| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = n * ∑ k, d k ^ 2 := by simp [sq_abs]
  have hpath : (w j - w i) ^ 2 ≤ n * ∑ k, d k ^ 2 := by
    rcases le_total i.1 j.1 with h | h
    · exact path i j h
    · have := path j i h
      rwa [← neg_sub, neg_sq] at this
  refine hpath.trans ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsum : ∑ k, d k ^ 2 ≤ (1 / c) * ∑ k, a k * d k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : c * d k ^ 2 ≤ a k * d k ^ 2 := mul_le_mul_of_nonneg_right (ha k) (sq_nonneg _)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  calc (n : ℝ) * ∑ k, d k ^ 2 ≤ n * ((1 / c) * ∑ k, a k * d k ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hn
    _ = n / c * ∑ k, a k * (w (k + 1) - w k) ^ 2 := by ring

/-- A positive function `w` with `h * ∑ i, (w i * φ i) ^ 2 = 1` whose values differ pairwise by at
most `D` lies within `D` of `1 / √(h * ∑ i, φ i ^ 2)`. -/
theorem abs_sub_inv_sqrt_le {n : ℕ} (w φ : Fin n → ℝ) (h D : ℝ) (hw : ∀ i, 0 < w i)
    (hS : 0 < h * ∑ i, φ i ^ 2) (hnorm : h * ∑ i, (w i * φ i) ^ 2 = 1)
    (hD : ∀ i j, |w i - w j| ≤ D) (i : Fin n) :
    |w i - 1 / √(h * ∑ j, φ j ^ 2)| ≤ D := by
  have hsum0 : 0 ≤ ∑ j, φ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hh : 0 < h := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hsum0
    linarith
  set S := h * ∑ j, φ j ^ 2 with hSdef
  have hsq : 0 < √S := Real.sqrt_pos.2 hS
  have hsqsq : √S ^ 2 = S := Real.sq_sqrt hS.le
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ _⟩
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ w hne
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ w hne
  have hpq : w q - w p ≤ D := (le_abs_self _).trans (hD q p)
  -- the normalization brackets `1 / √S`
  have e : ∀ t : ℝ, (t * √S) ^ 2 = h * ∑ j, (t * φ j) ^ 2 := fun t => by
    rw [mul_pow, hsqsq, hSdef]
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  have hlow : (w p * √S) ^ 2 ≤ 1 := by
    rw [e, ← hnorm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh.le
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hw p).le (hp j (Finset.mem_univ _)) 2) (sq_nonneg _)
  have hhigh : 1 ≤ (w q * √S) ^ 2 := by
    rw [e, ← hnorm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh.le
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hw j).le (hq j (Finset.mem_univ _)) 2) (sq_nonneg _)
  have h1 : w p * √S ≤ 1 := by
    by_contra hcon
    nlinarith [mul_pos (hw p) hsq]
  have h2 : 1 ≤ w q * √S := by
    by_contra hcon
    nlinarith [mul_pos (hw q) hsq]
  have hlo : w p ≤ 1 / √S := by rw [le_div_iff₀ hsq]; exact h1
  have hhi : 1 / √S ≤ w q := by rw [div_le_iff₀ hsq]; exact h2
  have hpi := hp i (Finset.mem_univ _)
  have hqi := hq i (Finset.mem_univ _)
  rw [abs_le]
  constructor <;> linarith

end SciLean.Theory.Examples.Schrodinger
