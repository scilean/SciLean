/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Internal.Theory.Exactness
public import SciLean.Quadrature.Internal.Theory.Seminorm
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The one-panel error of a rule exact to degree `d`

A rule with nodes `x ∈ [-1, 1]` and weights `w`, exact to degree `d`, applied once on `[a, b]`
has error at most `(W / 2 + 1) / d! · (b - a)^{d+2} · M` with `W = ∑ |wᵢ|` and `M` a bound on the
`(d + 1)`-th derivative: the Taylor polynomial of degree `d` at `a` is integrated exactly, and the
remainder is at most `M (b - a)^{d+1} / d!` on `[a, b]` (Lagrange's bound), both at the nodes and
under the integral. The constant is not sharp (a Peano kernel gives the sharp one). Mathlib only:
no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Set Polynomial MeasureTheory
open scoped Interval

/-- The Taylor polynomial of `g` of degree `d` at `a`, with derivatives within `s`, as a
`Polynomial ℝ`: `∑ k ≤ d, g^{(k)}(a) / k! · (X - a)^k`. -/
noncomputable def taylorPoly (g : ℝ → ℝ) (d : ℕ) (s : Set ℝ) (a : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1), C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k g s a) * (X - C a) ^ k

/-- The Taylor polynomial of degree `d` has degree `≤ d`. Proof: routine. -/
theorem natDegree_taylorPoly_le (g : ℝ → ℝ) (d : ℕ) (s : Set ℝ) (a : ℝ) :
    (taylorPoly g d s a).natDegree ≤ d := by
  unfold taylorPoly
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- `taylorPoly` evaluates to Mathlib's `taylorWithinEval`. Proof: routine
(`taylor_within_apply`). -/
theorem eval_taylorPoly (g : ℝ → ℝ) (d : ℕ) (s : Set ℝ) (a t : ℝ) :
    (taylorPoly g d s a).eval t = taylorWithinEval g d s a t := by
  rw [taylor_within_apply, taylorPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]
  ring

/-- For `x ∈ [-1, 1]` and `a ≤ b`, the mapped node `(a + b)/2 + (b - a)/2 * x` lies in `[a, b]`.
Proof: routine. -/
theorem affine_mem_Icc {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (a + b) / 2 + (b - a) / 2 * x ∈ Icc a b := by
  obtain ⟨h1, h2⟩ := hx
  have hc : 0 ≤ (b - a) / 2 := by linarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc]

/-- The rule applied to a function bounded by `K` on `[a, b]` is at most `(b - a)/2 · W · K`, with
`W = ∑ |wᵢ|`. Proof: routine (triangle inequality, `affine_mem_Icc`). -/
theorem abs_ruleApply_le {n : ℕ} {x w : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) {a b : ℝ}
    (hab : a ≤ b) (g : ℝ → ℝ) (K : ℝ) (hg : ∀ y ∈ Icc a b, |g y| ≤ K) :
    |ruleApply x w g a b| ≤ (b - a) / 2 * (∑ i, |w i|) * K := by
  unfold ruleApply
  simp only [smul_eq_mul]
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (b - a) / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg _ (affine_mem_Icc hab (hx i))) (abs_nonneg _)

/-- One-panel error, scalar, with the bound on the derivative within `[a, b]`:
`|Q g - ∫ₐᵇ g| ≤ (W / 2 + 1) / d! · (b - a)^{d+2} · M`.
Proof: routine (Taylor polynomial at `a` integrated exactly,
`ruleApply_eq_integral_of_exactToDegree`; remainder bounded by `taylor_mean_remainder_bound`, at
the nodes by `abs_ruleApply_le` and under the integral by
`intervalIntegral.norm_integral_le_of_norm_le_const`). -/
theorem abs_ruleApply_sub_integral_le_of_within {n d : ℕ} {x w : Fin n → ℝ}
    (h : ExactToDegree x w d) (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) {a b : ℝ} (hab : a ≤ b)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ (d + 1) g (Icc a b)) (M : ℝ)
    (hM : ∀ y ∈ Icc a b, |iteratedDerivWithin (d + 1) g (Icc a b) y| ≤ M) :
    |ruleApply x w g a b - ∫ y in a..b, g y| ≤
      ((∑ i, |w i|) / 2 + 1) / d.factorial * (b - a) ^ (d + 2) * M := by
  set P := taylorPoly g d (Icc a b) a with hP
  set K := M * (b - a) ^ (d + 1) / d.factorial with hK
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hR : ∀ y ∈ Icc a b, |g y - P.eval y| ≤ K := by
    intro y hy
    have := taylor_mean_remainder_bound hg hy (C := M) (fun z hz => by
      rw [Real.norm_eq_abs]; exact hM z hz)
    rw [Real.norm_eq_abs, ← eval_taylorPoly] at this
    refine this.trans ?_
    rw [hK]
    gcongr
    · linarith [hy.1]
    · exact hy.2
  have hrule : ruleApply x w (fun y => g y - P.eval y) a b =
      ruleApply x w g a b - ruleApply x w P.eval a b := by
    unfold ruleApply
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  have hint : ∫ y in a..b, (g y - P.eval y) = (∫ y in a..b, g y) - ∫ y in a..b, P.eval y :=
    intervalIntegral.integral_sub (hg.continuousOn.intervalIntegrable_of_Icc hab)
      (P.continuous.intervalIntegrable _ _)
  have hexact := ruleApply_eq_integral_of_exactToDegree h P (natDegree_taylorPoly_le _ _ _ _) a b
  have hsplit : ruleApply x w g a b - ∫ y in a..b, g y =
      ruleApply x w (fun y => g y - P.eval y) a b - ∫ y in a..b, (g y - P.eval y) := by
    rw [hrule, hint, hexact]
    ring
  have h1 := abs_ruleApply_le (w := w) hx hab (fun y => g y - P.eval y) K hR
  have h2 : ‖∫ y in a..b, (g y - P.eval y)‖ ≤ K * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [Real.norm_eq_abs]
      exact hR y (by rw [uIoc_of_le hab] at hy; exact Ioc_subset_Icc_self hy)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h2
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [hK]
  field_simp
  ring

/-- One-panel error of a rule exact to degree `d`, for an integrand in a real Banach space measured
in a continuous seminorm `p`: `p (Q f - ∫ₐᵇ f) ≤ (W / 2 + 1) / d! · (b - a)^{d+2} · M` with
`W = ∑ |wᵢ|` and `p (f^{(d+1)}) ≤ M` on `[a, b]`.
Proof: routine (a functional `φ` with `φ v = p v` and `|φ w| ≤ p w`, `exists_dual_le_seminorm`,
reduces it to `abs_ruleApply_sub_integral_le_of_within` for `φ ∘ f`, with
`seminorm_iteratedDerivWithin_le`; `a = b` is trivial). -/
theorem seminorm_ruleApply_sub_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : Seminorm ℝ E) (hp : Continuous p) {n d : ℕ} {x w : Fin n → ℝ}
    (h : ExactToDegree x w d) (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (f : ℝ → E) (a b : ℝ)
    (hab : a ≤ b) (hf : ContDiffOn ℝ (d + 1) f (Icc a b)) (M : ℝ)
    (hM : ∀ y ∈ Icc a b, p (iteratedDeriv (d + 1) f y) ≤ M) :
    p (ruleApply x w f a b - ∫ y in a..b, f y) ≤
      ((∑ i, |w i|) / 2 + 1) / d.factorial * (b - a) ^ (d + 2) * M := by
  rcases hab.lt_or_eq with hlt | rfl
  · set v := ruleApply x w f a b - ∫ y in a..b, f y with hv_def
    obtain ⟨φ, hφv, hφp⟩ := exists_dual_le_seminorm p hp v
    have hint : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable_of_Icc hab
    have hcomp : φ v = ruleApply x w (φ ∘ f) a b - ∫ y in a..b, (φ ∘ f) y := by
      rw [hv_def, map_sub, ← φ.intervalIntegral_comp_comm hint]
      congr 1
      simp only [ruleApply, map_sum, map_smul, Function.comp_apply]
    have hφf : ContDiffOn ℝ (d + 1) (φ ∘ f) (Icc a b) := φ.contDiff.comp_contDiffOn hf
    have hD : ∀ y ∈ Icc a b, |iteratedDerivWithin (d + 1) (φ ∘ f) (Icc a b) y| ≤ M := by
      intro y hy
      have hfD := seminorm_iteratedDerivWithin_le p hp (d + 1) f hlt hf M hM y hy
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        φ.iteratedFDerivWithin_comp_left (hf y hy) (uniqueDiffOn_Icc hlt) hy le_rfl]
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin] at hfD
      exact (hφp _).trans hfD
    calc p v = φ v := hφv.symm
      _ ≤ |φ v| := le_abs_self _
      _ ≤ _ := hcomp ▸ abs_ruleApply_sub_integral_le_of_within h hx hab _ hφf M hD
  · simp [ruleApply]

/-- One-panel error of a rule exact to degree `d`, scalar:
`|Q f - ∫ₐᵇ f| ≤ (W / 2 + 1) / d! · (b - a)^{d+2} · M` with `W = ∑ |wᵢ|` and `|f^{(d+1)}| ≤ M` on
`[a, b]`. Proof: routine (`seminorm_ruleApply_sub_integral_le` for the norm). -/
theorem abs_ruleApply_sub_integral_le {n d : ℕ} {x w : Fin n → ℝ} (h : ExactToDegree x w d)
    (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (d + 1) f (Icc a b)) (M : ℝ)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv (d + 1) f y| ≤ M) :
    |ruleApply x w f a b - ∫ y in a..b, f y| ≤
      ((∑ i, |w i|) / 2 + 1) / d.factorial * (b - a) ^ (d + 2) * M :=
  seminorm_ruleApply_sub_integral_le (normSeminorm ℝ ℝ) continuous_norm h hx f a b hab hf M hM

end SciLean.Theory.Quad
