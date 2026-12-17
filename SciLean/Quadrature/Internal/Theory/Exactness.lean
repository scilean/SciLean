/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.Gauss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exactness degree of a rule

A rule with nodes `x` and weights `w` on `[-1, 1]` is exact to degree `d` if it integrates every
polynomial of degree `≤ d` exactly over `[-1, 1]`; then it does so over every `[a, b]`. Examples:
the trapezoid rule (`d = 1`), Simpson's rule (`d = 3`) and the exact `n`-point Gauss–Legendre rule
(`d = 2n - 1`). Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Polynomial

/-- The rule with nodes `x` and weights `w` integrates every polynomial of degree `≤ d` exactly
over `[-1, 1]`. -/
def ExactToDegree {n : ℕ} (x w : Fin n → ℝ) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ d →
    ruleApply x w p.eval (-1) 1 = ∫ t in (-1 : ℝ)..1, p.eval t

/-- The rule on `[-1, 1]` at the monomial `tᵏ` is `∑ wᵢ xᵢᵏ`. Proof: routine. -/
theorem ruleApply_pow {n : ℕ} (x w : Fin n → ℝ) (k : ℕ) :
    ruleApply x w (fun t : ℝ => t ^ k) (-1) 1 = ∑ i, w i * x i ^ k := by
  unfold ruleApply
  norm_num [smul_eq_mul]

/-- Exactness to degree `d` is exactness on the monomials of degree `≤ d`.
Proof: routine (linearity in `p`, `Polynomial.eval_eq_sum_range`, `integral_pow`). -/
theorem exactToDegree_iff_monomials {n : ℕ} (x w : Fin n → ℝ) (d : ℕ) :
    ExactToDegree x w d ↔ ∀ k ≤ d, ∑ i, w i * x i ^ k = ∫ t in (-1 : ℝ)..1, t ^ k := by
  constructor
  · intro h k hk
    have := h (X ^ k) (by simpa using hk)
    simpa [ruleApply_pow] using this
  · intro h p hp
    have hev : ∀ t, p.eval t = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k :=
      fun t => Polynomial.eval_eq_sum_range t
    have hL : ruleApply x w p.eval (-1) 1 =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∑ i, w i * x i ^ k := by
      unfold ruleApply
      simp only [hev, smul_eq_mul, Finset.mul_sum]
      norm_num
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hR : ∫ t in (-1 : ℝ)..1, p.eval t =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ t in (-1 : ℝ)..1, t ^ k := by
      simp only [hev]
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
      · intro k _
        exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    rw [hL, hR]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h k (by have := Finset.mem_range.mp hk; omega)]

/-- A rule exact to degree `d` on `[-1, 1]` integrates polynomials of degree `≤ d` exactly on every
`[a, b]`. Proof: routine (the affine map `p.comp (C ((a+b)/2) + C ((b-a)/2) * X)` and
`intervalIntegral.integral_comp_mul_add`, as in `gaussLegendre_exact`). -/
theorem ruleApply_eq_integral_of_exactToDegree {n : ℕ} {x w : Fin n → ℝ} {d : ℕ}
    (h : ExactToDegree x w d) (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (a b : ℝ) :
    ruleApply x w p.eval a b = ∫ t in a..b, p.eval t := by
  set c := (b - a) / 2 with hc
  set e := (a + b) / 2 with he
  set p' := p.comp (C e + C c * X) with hp'
  have hdeg : p'.natDegree ≤ d := by
    refine le_trans (natDegree_comp_le.trans ?_) hp
    have : (C e + C c * X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    simpa using Nat.mul_le_mul_left p.natDegree this
  have hsum : ∑ i, w i * p'.eval (x i) = ∫ t in (-1 : ℝ)..1, p'.eval t := by
    have := h p' hdeg
    unfold ruleApply at this
    norm_num [smul_eq_mul] at this
    exact this
  simp only [hp', eval_comp, eval_add, eval_mul, eval_C, eval_X] at hsum
  unfold ruleApply
  simp only [smul_eq_mul]
  rw [← hc, ← he, hsum]
  by_cases hc0 : c = 0
  · have hab : b = a := by rw [hc] at hc0; linarith
    rw [hc0, zero_mul, hab, intervalIntegral.integral_same]
  · have h' := intervalIntegral.integral_comp_mul_add (f := fun x => p.eval x) (a := (-1 : ℝ))
      (b := 1) hc0 e
    rw [show c * -1 + e = a by rw [hc, he]; ring, show c * 1 + e = b by rw [hc, he]; ring,
      smul_eq_mul] at h'
    simp only [add_comm e] at h' ⊢
    rw [h', ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

/-- The trapezoid rule is exact to degree `1`. Proof: routine (`exactToDegree_iff_monomials`). -/
theorem exactToDegree_trapezoid : ExactToDegree ![-1, 1] ![1, 1] 1 := by
  rw [exactToDegree_iff_monomials]
  intro k hk
  interval_cases k <;> norm_num [Fin.sum_univ_two]

/-- Simpson's rule is exact to degree `3`. Proof: routine (`exactToDegree_iff_monomials`). -/
theorem exactToDegree_simpson : ExactToDegree ![-1, 0, 1] ![1 / 3, 4 / 3, 1 / 3] 3 := by
  rw [exactToDegree_iff_monomials]
  intro k hk
  interval_cases k <;> norm_num [Fin.sum_univ_three, integral_pow]

/-- The exact `n`-point Gauss–Legendre rule is exact to degree `2n - 1`.
Proof: routine (`gaussLegendre_exact`). -/
theorem exactToDegree_gaussLegendre {n : ℕ} (hn : 0 < n) :
    ExactToDegree (gaussLegendreNodes n) (gaussLegendreWeights n) (2 * n - 1) :=
  fun p hp => gaussLegendre_exact n hn p (by omega) (-1) 1

end SciLean.Theory.Quad
