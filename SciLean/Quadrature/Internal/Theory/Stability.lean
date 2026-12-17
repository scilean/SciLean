/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

/-- One panel, perturbation of the rule data: for two rules with nodes in `[-1, 1]` within `δ` and
weights within `δ`, and `p (f y) ≤ B`, `p (f y - f y') ≤ L |y - y'|` on `[a, b]`,
`p (Q f - Q' f) ≤ (b - a)/2 · (n B + W L (b - a)/2) · δ` with `W = ∑ |wᵢ|`.
Proof: routine (per node `wᵢ f yᵢ - w'ᵢ f y'ᵢ = (wᵢ - w'ᵢ) f y'ᵢ + wᵢ (f yᵢ - f y'ᵢ)`, with
`|yᵢ - y'ᵢ| ≤ (b - a)/2 · δ`). -/
theorem seminorm_ruleApply_perturb_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) {n : ℕ} {x w x' w' : Fin n → ℝ} {δ : ℝ} (hδx : ∀ i, |x i - x' i| ≤ δ)
    (hδw : ∀ i, |w i - w' i| ≤ δ) {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) (B L : ℝ)
    (hB : ∀ y ∈ Icc a b, p (f y) ≤ B)
    (hL : ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, p (f y - f y') ≤ L * |y - y'|)
    (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (hx' : ∀ i, x' i ∈ Icc (-1 : ℝ) 1) :
    p (ruleApply x w f a b - ruleApply x' w' f a b) ≤
      (b - a) / 2 * (n * B + (∑ i, |w i|) * L * ((b - a) / 2)) * δ := by
  rcases hab.lt_or_eq with hlt | rfl
  swap
  · simp [ruleApply]
  set c := (b - a) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hL0 : 0 ≤ L := by
    have := hL a ⟨le_rfl, hlt.le⟩ b ⟨hlt.le, le_rfl⟩
    rw [abs_of_neg (by linarith)] at this
    have h0 := apply_nonneg p (f a - f b)
    nlinarith
  have hterm : ∀ i : Fin n, p (w i • f ((a + b) / 2 + c * x i) -
      w' i • f ((a + b) / 2 + c * x' i)) ≤ δ * B + |w i| * (L * (c * δ)) := by
    intro i
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδx i)
    have hy := affine_mem_Icc hlt.le (hx i)
    have hy' := affine_mem_Icc hlt.le (hx' i)
    have e : w i • f ((a + b) / 2 + c * x i) - w' i • f ((a + b) / 2 + c * x' i) =
        (w i - w' i) • f ((a + b) / 2 + c * x' i) +
          w i • (f ((a + b) / 2 + c * x i) - f ((a + b) / 2 + c * x' i)) := by
      rw [sub_smul, smul_sub]; abel
    have hyy : |((a + b) / 2 + c * x i) - ((a + b) / 2 + c * x' i)| ≤ c * δ := by
      rw [show ((a + b) / 2 + c * x i) - ((a + b) / 2 + c * x' i) = c * (x i - x' i) by ring,
        abs_mul, abs_of_pos hc0]
      exact mul_le_mul_of_nonneg_left (hδx i) hc0.le
    rw [e]
    refine (map_add_le_add p _ _).trans (add_le_add ?_ ?_)
    · rw [map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul (hδw i) (hB _ hy') (apply_nonneg p _) hδ0
    · rw [map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hL _ hy _ hy').trans
        (mul_le_mul_of_nonneg_left hyy hL0)) (abs_nonneg _)
  have hlin : ruleApply x w f a b - ruleApply x' w' f a b =
      c • ∑ i, (w i • f ((a + b) / 2 + c * x i) - w' i • f ((a + b) / 2 + c * x' i)) := by
    unfold ruleApply
    rw [← hc, Finset.sum_sub_distrib, smul_sub]
  rw [hlin, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc0]
  have hsum : p (∑ i, (w i • f ((a + b) / 2 + c * x i) - w' i • f ((a + b) / 2 + c * x' i))) ≤
      n * (δ * B) + (∑ i, |w i|) * (L * (c * δ)) := by
    refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul]
  calc c * _ ≤ c * (n * (δ * B) + (∑ i, |w i|) * (L * (c * δ))) :=
        mul_le_mul_of_nonneg_left hsum hc0.le
    _ = _ := by ring

/-- Stability of the composite rule under a perturbation of the rule data: for two rules with
nodes in `[-1, 1]` within `δ` and weights within `δ`, `p (f y) ≤ B` and
`p (f y - f y') ≤ L |y - y'|` on `[a, b]`,
`p (T_m f - T'_m f) ≤ (b - a)/2 · (n B + W L h/2) · δ` with `W = ∑ |wᵢ|`, `h = (b - a)/m`.
Proof: routine (`seminorm_ruleApply_perturb_le` on each of the `m` panels, of width `h`, which have
total length `b - a`). -/
theorem seminorm_ruleComposite_perturb_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) {n : ℕ} {x w x' w' : Fin n → ℝ} {δ : ℝ} (hδx : ∀ i, |x i - x' i| ≤ δ)
    (hδw : ∀ i, |w i - w' i| ≤ δ) (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1)
    (hx' : ∀ i, x' i ∈ Icc (-1 : ℝ) 1) (m : ℕ) (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) (B L : ℝ)
    (hB : ∀ y ∈ Icc a b, p (f y) ≤ B)
    (hL : ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, p (f y - f y') ≤ L * |y - y'|) :
    p (ruleComposite x w m f a b - ruleComposite x' w' m f a b) ≤
      (b - a) / 2 * (n * B + (∑ i, |w i|) * L * (((b - a) / m) / 2)) * δ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hB0 : 0 ≤ B := (apply_nonneg p _).trans (hB a ⟨le_rfl, hab⟩)
    have hnBδ : 0 ≤ n * B * δ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδx ⟨0, hn⟩)
        positivity
    have : 0 ≤ (b - a) / 2 * (n * B + (∑ i, |w i|) * L * (((b - a) / (0 : ℕ)) / 2)) * δ := by
      simp only [Nat.cast_zero, div_zero, zero_div, mul_zero, add_zero]
      have : (b - a) / 2 * (n * B) * δ = (b - a) / 2 * (n * B * δ) := by ring
      rw [this]
      exact mul_nonneg (by linarith) hnBδ
    simpa [ruleComposite] using this
  unfold ruleComposite
  rw [← Finset.sum_sub_distrib]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans ?_
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hpanel : ∀ k : Fin m, p (ruleApply x w f (a + k * ((b - a) / m))
        (a + (k + 1) * ((b - a) / m)) - ruleApply x' w' f (a + k * ((b - a) / m))
        (a + (k + 1) * ((b - a) / m))) ≤
      (b - a) / m / 2 * (n * B + (∑ i, |w i|) * L * (((b - a) / m) / 2)) * δ := by
    intro k
    obtain ⟨h1, h2, h3⟩ := subinterval_subset_Icc hab m k
    have hsub : Icc (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) ⊆ Icc a b :=
      fun y hy => ⟨h1.trans hy.1, hy.2.trans h3⟩
    have hwidth : (a + (k + 1) * ((b - a) / m)) - (a + k * ((b - a) / m)) = (b - a) / m := by
      ring
    have := seminorm_ruleApply_perturb_le p hδx hδw h2 f B L (fun y hy => hB y (hsub hy))
      (fun y hy y' hy' => hL y (hsub hy) y' (hsub hy')) hx hx'
    rwa [hwidth] at this
  refine (Finset.sum_le_sum fun k _ => hpanel k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end SciLean.Theory.Quad
