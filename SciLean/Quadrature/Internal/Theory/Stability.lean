module

public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.LocalError
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Stability of a rule

Perturbation of the integrand: if two integrands differ by at most `ε` in a seminorm `p` on `[a, b]`
and the nodes lie in `[-1, 1]`, the rule and its composite version differ by at most
`(b - a)/2 · W · ε` in `p`, with `W = ∑ |wᵢ|`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Set

/-- The `k`-th of `m` equal subintervals of `[a, b]` (`a ≤ b`) lies in `[a, b]`.
Proof: routine. -/
theorem subinterval_subset_Icc {a b : ℝ} (hab : a ≤ b) (m : ℕ) (k : Fin m) :
    a ≤ a + k * ((b - a) / m) ∧ a + k * ((b - a) / m) ≤ a + (k + 1) * ((b - a) / m) ∧
      a + (k + 1) * ((b - a) / m) ≤ b := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; exact k.elim0)
  have hh : 0 ≤ (b - a) / m := div_nonneg (by linarith) hm.le
  have hk : (k : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmh : (m : ℝ) * ((b - a) / m) = b - a := by field_simp
  refine ⟨by nlinarith [mul_nonneg hk0 hh], by nlinarith, ?_⟩
  nlinarith [mul_nonneg hh (sub_nonneg.mpr hk)]

/-- One panel: if `p (f y - g y) ≤ ε` on `[a, b]` and the nodes lie in `[-1, 1]`, then
`p (Q f - Q g) ≤ (b - a)/2 · W · ε`. Proof: routine (linearity of the rule, the triangle
inequality, `affine_mem_Icc`). -/
theorem seminorm_ruleApply_sub_ruleApply_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) {n : ℕ} {x w : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) {a b : ℝ}
    (hab : a ≤ b) (f g : ℝ → E) (ε : ℝ) (hfg : ∀ y ∈ Icc a b, p (f y - g y) ≤ ε) :
    p (ruleApply x w f a b - ruleApply x w g a b) ≤ (b - a) / 2 * (∑ i, |w i|) * ε := by
  have hlin : ruleApply x w f a b - ruleApply x w g a b =
      ((b - a) / 2) • ∑ i, w i • (f ((a + b) / 2 + (b - a) / 2 * x i) -
        g ((a + b) / 2 + (b - a) / 2 * x i)) := by
    unfold ruleApply
    simp only [smul_sub, Finset.sum_sub_distrib]
  rw [hlin, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ (b - a) / 2),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hfg _ (affine_mem_Icc hab (hx i))) (abs_nonneg _)

/-- Stability of the composite rule under a perturbation of the integrand, in any seminorm `p`:
`p (T_m f - T_m g) ≤ (b - a)/2 · W · ε` if `p (f y - g y) ≤ ε` on `[a, b]` and the nodes lie in
`[-1, 1]`, `W = ∑ |wᵢ|`. Proof: routine (`seminorm_ruleApply_sub_ruleApply_le` on each of the `m`
panels, which have total length `b - a`). -/
theorem seminorm_ruleComposite_sub_ruleComposite_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) {n : ℕ} {x w : Fin n → ℝ} (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (m : ℕ)
    (f g : ℝ → E) {a b : ℝ} (hab : a ≤ b) (ε : ℝ)
    (hfg : ∀ y ∈ Icc a b, p (f y - g y) ≤ ε) :
    p (ruleComposite x w m f a b - ruleComposite x w m g a b) ≤
      (b - a) / 2 * (∑ i, |w i|) * ε := by
  have hε : 0 ≤ ε := (apply_nonneg p _).trans (hfg a ⟨le_rfl, hab⟩)
  have hW : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold ruleComposite
  rw [← Finset.sum_sub_distrib]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans ?_
  have hpanel : ∀ k : Fin m, p (ruleApply x w f (a + k * ((b - a) / m))
        (a + (k + 1) * ((b - a) / m)) - ruleApply x w g (a + k * ((b - a) / m))
        (a + (k + 1) * ((b - a) / m))) ≤
      (b - a) / m / 2 * (∑ i, |w i|) * ε := by
    intro k
    obtain ⟨h1, h2, h3⟩ := subinterval_subset_Icc hab m k
    refine (seminorm_ruleApply_sub_ruleApply_le p hx h2 f g ε fun y hy =>
      hfg y ⟨h1.trans hy.1, hy.2.trans h3⟩).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun k _ => hpanel k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : 0 ≤ (b - a) / 2 * (∑ i, |w i|) * ε :=
      mul_nonneg (mul_nonneg (by linarith) hW) hε
    simpa using this
  · have : (m : ℝ) ≠ 0 := by positivity
    refine le_of_eq ?_
    field_simp

end SciLean.Theory.Quad
