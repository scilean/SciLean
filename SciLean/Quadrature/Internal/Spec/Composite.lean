module

public import SciLean.Basic
public import SciLean.Quadrature.Internal.Spec.Rule
public import SciLean.Quadrature.Internal.Theory.CompositeError
public import SciLean.Quadrature.Internal.Theory.Exactness
public import SciLean.Quadrature.Internal.Theory.LocalError
public import SciLean.Quadrature.Internal.Theory.Sensitivity
public import SciLean.Quadrature.Internal.Theory.Stability

/-!
# Spec: composite rules

The `rnorm` seminorm of a value type with `LawfulRNorm`, and the statements of the Composite topic
proved from it.
-/

@[expose] public section

namespace SciLean.Spec.Quad

open NumLean SciLean.Quad

/-- The seminorm `RNorm.rnorm` of a value type whose `rnorm` is a continuous seminorm
(`LawfulRNorm`). -/
def rnormSeminorm (Y : Type) [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [RNorm Y ℝ]
    [LawfulRNorm Y] : Seminorm ℝ Y :=
  Seminorm.of (RNorm.rnorm : Y → ℝ) LawfulRNorm.rnorm_add_le fun c v => by
    rw [LawfulRNorm.rnorm_smul, Real.norm_eq_abs]

theorem continuous_rnormSeminorm (Y : Type) [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] : Continuous (rnormSeminorm Y) :=
  LawfulRNorm.continuous_rnorm

@[simp] theorem rnormSeminorm_apply (Y : Type) [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] (v : Y) : rnormSeminorm Y v = RNorm.rnorm v := rfl

/-- Sensitivity of the integral to the integrand in `rnorm`.
Proof: routine (`Theory.Quad.seminorm_integral_sub_integral_le` for `rnormSeminorm`). -/
theorem integral_sub_integral_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [RNorm Y ℝ] [LawfulRNorm Y] (f g : ℝ → Y) (a b : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, RNorm.rnorm (f x - g x) ≤ ε) :
    RNorm.rnorm ((∫ x in a..b, f x) - ∫ x in a..b, g x) ≤ (b - a) * ε :=
  Theory.Quad.seminorm_integral_sub_integral_le (rnormSeminorm Y)
    (continuous_rnormSeminorm Y) f g a b hab hf hg ε hfg

/-! ### Exactness degree -/

/-- The nodes of `Rule.simpson` at `ℝ` are `-1, 0, 1`. Proof: by computation. -/
theorem Rule.simpson_nodes :
    (fun i : Fin 3 => (Impl.Quad.Rule.simpson : Rule ℝ 3).nodes[i]) = ![-1, 0, 1] := by
  funext i
  fin_cases i <;> simp [Impl.Quad.Rule.simpson, Tensor.getElem_eq_get] <;> rfl

/-- The weights of `Rule.simpson` at `ℝ` are `1/3, 4/3, 1/3`. Proof: by computation. -/
theorem Rule.simpson_weights :
    (fun i : Fin 3 => (Impl.Quad.Rule.simpson : Rule ℝ 3).weights[i]) = ![1 / 3, 4 / 3, 1 / 3] := by
  funext i
  fin_cases i <;> simp [Impl.Quad.Rule.simpson, Tensor.getElem_eq_get] <;> rfl

/-- The unfolded predicate `Rule.ExactToDegree` is the Theory `ExactToDegree` at the nodes and
weights of the rule. Proof: routine (`Rule.apply_eq_real`). -/
theorem exactToDegree_iff {n : ℕ} (r : Rule ℝ n) (d : ℕ) :
    (∀ p : Polynomial ℝ, p.natDegree ≤ d →
      Impl.Quad.Rule.apply r p.eval (-1) 1 = ∫ x in (-1 : ℝ)..1, p.eval x) ↔
    Theory.Quad.ExactToDegree (fun i : Fin n => r.nodes[i]) (fun i : Fin n => r.weights[i]) d := by
  unfold Theory.Quad.ExactToDegree
  simp only [Rule.apply_eq_real]

/-- The trapezoid rule is exact to degree `1`. Proof: routine
(`Theory.Quad.exactToDegree_trapezoid`). -/
theorem Rule.trapezoid_exactToDegree :
    ∀ p : Polynomial ℝ, p.natDegree ≤ 1 →
      Impl.Quad.Rule.apply (Impl.Quad.Rule.trapezoid : Rule ℝ 2) p.eval (-1) 1 =
        ∫ x in (-1 : ℝ)..1, p.eval x := by
  rw [exactToDegree_iff, Rule.trapezoid_nodes, Rule.trapezoid_weights]
  exact Theory.Quad.exactToDegree_trapezoid

/-- Simpson's rule is exact to degree `3`. Proof: routine (`Theory.Quad.exactToDegree_simpson`). -/
theorem Rule.simpson_exactToDegree :
    ∀ p : Polynomial ℝ, p.natDegree ≤ 3 →
      Impl.Quad.Rule.apply (Impl.Quad.Rule.simpson : Rule ℝ 3) p.eval (-1) 1 =
        ∫ x in (-1 : ℝ)..1, p.eval x := by
  rw [exactToDegree_iff, Rule.simpson_nodes, Rule.simpson_weights]
  exact Theory.Quad.exactToDegree_simpson

/-- A rule with the exact Gauss–Legendre nodes and weights is exact to degree `2n - 1`.
Proof: routine (`Theory.Quad.exactToDegree_gaussLegendre`). -/
theorem Rule.exactToDegree_of_gaussLegendre (n : ℕ) (hn : 0 < n) (r : Rule ℝ n)
    (hx : ∀ i : Fin n, r.nodes[i] = Theory.Quad.gaussLegendreNodes n i)
    (hw : ∀ i : Fin n, r.weights[i] = Theory.Quad.gaussLegendreWeights n i) :
    ∀ p : Polynomial ℝ, p.natDegree ≤ 2 * n - 1 →
      Impl.Quad.Rule.apply r p.eval (-1) 1 = ∫ x in (-1 : ℝ)..1, p.eval x := by
  rw [exactToDegree_iff, show (fun i : Fin n => r.nodes[i]) = Theory.Quad.gaussLegendreNodes n
    from funext hx, show (fun i : Fin n => r.weights[i]) = Theory.Quad.gaussLegendreWeights n
    from funext hw]
  exact Theory.Quad.exactToDegree_gaussLegendre hn

/-! ### One-panel error -/

/-- One-panel error of a rule exact to degree `d` with nodes in `[-1, 1]`:
`rnorm (Q f - ∫ₐᵇ f) ≤ (W / 2 + 1) / d! * (b - a)^(d+2) * M` with `W = ∑ |wᵢ|` and
`rnorm f^{(d+1)} ≤ M` on `[a, b]`.
Proof: routine (`Rule.apply_eq_ruleApply`, `exactToDegree_iff`,
`Theory.Quad.seminorm_ruleApply_sub_integral_le` for `rnormSeminorm`). -/
theorem Rule.apply_error_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] {n d : ℕ} (r : Rule ℝ n)
    (hr : ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      Impl.Quad.Rule.apply r p.eval (-1) 1 = ∫ x in (-1 : ℝ)..1, p.eval x)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (d + 1) f x) ≤ M) :
    RNorm.rnorm (Impl.Quad.Rule.apply r f a b - ∫ x in a..b, f x) ≤
      ((∑ i : Fin n, |r.weights[i]|) / 2 + 1) / d.factorial * (b - a) ^ (d + 2) * M := by
  rw [Rule.apply_eq_ruleApply]
  exact Theory.Quad.seminorm_ruleApply_sub_integral_le (rnormSeminorm Y)
    (continuous_rnormSeminorm Y) ((exactToDegree_iff r d).mp hr) hnodes f a b hab hf M hM

/-! ### Stability -/

/-- Stability of the composite rule under a perturbation of the integrand, in `rnorm`:
`rnorm (T_m f - T_m g) ≤ (b - a)/2 * W * ε` if `rnorm (f x - g x) ≤ ε` on `[a, b]` and the nodes
lie in `[-1, 1]`, `W = ∑ |wᵢ|`.
Proof: routine (`Rule.composite_eq_ruleComposite`,
`Theory.Quad.seminorm_ruleComposite_sub_ruleComposite_le` for `rnormSeminorm`). -/
theorem Rule.composite_sub_composite_le {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [RNorm Y ℝ] [LawfulRNorm Y] {n : ℕ} (r : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (f g : ℝ → Y) (a b : ℝ)
    (hab : a ≤ b) (ε : ℝ) (hfg : ∀ x ∈ Set.Icc a b, RNorm.rnorm (f x - g x) ≤ ε) :
    RNorm.rnorm (Impl.Quad.Rule.composite r m f a b - Impl.Quad.Rule.composite r m g a b) ≤
      (b - a) / 2 * (∑ i : Fin n, |r.weights[i]|) * ε := by
  rw [Rule.composite_eq_ruleComposite, Rule.composite_eq_ruleComposite]
  exact Theory.Quad.seminorm_ruleComposite_sub_ruleComposite_le (rnormSeminorm Y) hnodes m f g hab
    ε hfg

/-- For nonnegative weights summing to `2`, `W = 2` and the bound is `(b - a) * ε`, the constant of
the exact problem (`integral_sub_integral_le`).
Proof: routine (`Rule.composite_sub_composite_le`). -/
theorem Rule.composite_sub_composite_le_of_nonneg {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [RNorm Y ℝ] [LawfulRNorm Y] {n : ℕ} (r : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (hw : ∀ i : Fin n, 0 ≤ r.weights[i])
    (hsum : ∑ i : Fin n, r.weights[i] = 2) (m : ℕ) (f g : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, RNorm.rnorm (f x - g x) ≤ ε) :
    RNorm.rnorm (Impl.Quad.Rule.composite r m f a b - Impl.Quad.Rule.composite r m g a b) ≤
      (b - a) * ε := by
  have hW : ∑ i : Fin n, |r.weights[i]| = 2 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hw i)
  have := Rule.composite_sub_composite_le r hnodes m f g a b hab ε hfg
  rwa [hW, show (b - a) / 2 * 2 * ε = (b - a) * ε by ring] at this

/-- Stability of the composite rule under a perturbation of the rule data, in `rnorm`: for two rules
with nodes in `[-1, 1]` within `δ` and weights within `δ`, `rnorm (f y) ≤ B` and
`rnorm (f y - f y') ≤ L |y - y'|` on `[a, b]`,
`rnorm (T_m f - T'_m f) ≤ (b - a)/2 * (n B + W L h/2) * δ` with `W = ∑ |wᵢ|`, `h = (b - a)/m`.
Proof: routine (`Rule.composite_eq_ruleComposite`,
`Theory.Quad.seminorm_ruleComposite_perturb_le` for `rnormSeminorm`). -/
theorem Rule.composite_perturb_le {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [RNorm Y ℝ] [LawfulRNorm Y] {n : ℕ} (r r' : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hnodes' : ∀ i : Fin n, r'.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (δ : ℝ)
    (hx : ∀ i : Fin n, |r.nodes[i] - r'.nodes[i]| ≤ δ)
    (hw : ∀ i : Fin n, |r.weights[i] - r'.weights[i]| ≤ δ) (m : ℕ) (f : ℝ → Y) (a b : ℝ)
    (hab : a ≤ b) (B L : ℝ) (hB : ∀ y ∈ Set.Icc a b, RNorm.rnorm (f y) ≤ B)
    (hL : ∀ y ∈ Set.Icc a b, ∀ y' ∈ Set.Icc a b, RNorm.rnorm (f y - f y') ≤ L * |y - y'|) :
    RNorm.rnorm (Impl.Quad.Rule.composite r m f a b - Impl.Quad.Rule.composite r' m f a b) ≤
      (b - a) / 2 * (n * B + (∑ i : Fin n, |r.weights[i]|) * L * (((b - a) / m) / 2)) * δ := by
  rw [Rule.composite_eq_ruleComposite, Rule.composite_eq_ruleComposite]
  exact Theory.Quad.seminorm_ruleComposite_perturb_le (rnormSeminorm Y) hx hw hnodes hnodes' m f
    hab B L hB hL

/-! ### Convergence -/

/-- Error of the composite rule exact to degree `d` with nodes in `[-1, 1]`, in `rnorm`:
`rnorm (T_m f - ∫ₐᵇ f) ≤ (W / 2 + 1) / d! * (b - a) * h^(d+1) * M` with `h = (b - a)/m`,
`W = ∑ |wᵢ|` and `rnorm f^{(d+1)} ≤ M` on `[a, b]`.
Proof: routine (`Rule.composite_eq_ruleComposite`, `exactToDegree_iff`,
`Theory.Quad.seminorm_ruleComposite_sub_integral_le` for `rnormSeminorm`). -/
theorem Rule.composite_error_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [RNorm Y ℝ] [LawfulRNorm Y] {n d : ℕ} (r : Rule ℝ n)
    (hr : ∀ p : Polynomial ℝ, p.natDegree ≤ d →
      Impl.Quad.Rule.apply r p.eval (-1) 1 = ∫ x in (-1 : ℝ)..1, p.eval x)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (hm : 0 < m) (f : ℝ → Y)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (d + 1) f x) ≤ M) :
    RNorm.rnorm (Impl.Quad.Rule.composite r m f a b - ∫ x in a..b, f x) ≤
      ((∑ i : Fin n, |r.weights[i]|) / 2 + 1) / d.factorial * (b - a) * ((b - a) / m) ^ (d + 1) *
        M := by
  rw [Rule.composite_eq_ruleComposite]
  exact Theory.Quad.seminorm_ruleComposite_sub_integral_le (rnormSeminorm Y)
    (continuous_rnormSeminorm Y) ((exactToDegree_iff r d).mp hr) hnodes m hm f hab hf M hM

end SciLean.Spec.Quad
