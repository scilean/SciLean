import SciLean
import SciLeanTests.Check

/-!
# Quadrature: the Composite topic statements

One `example` per public statement of the Composite topic, at `ℝ` and at `ℝ^[J]`:

* `Quad.integral_sub_integral_le` (sensitivity of the integral);
* `Quad.Rule.ExactToDegree` with `Rule.trapezoid_exactToDegree`, `Rule.simpson_exactToDegree` and
  `Rule.exactToDegree_of_gaussLegendre` (scalar statements: at `ℝ` only).

At `ℝ` the `LawfulRNorm` instance is local to this file: NumLean's bridge gives `RNorm ℝ ℝ` with
`rnorm x = ‖x‖`, and the library has no instance for it.
-/

namespace SciLeanTests.QuadratureComposite

open NumLean SciLean SciLean.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

instance : LawfulRNorm ℝ where
  rnorm_add_le u v := by simpa [RNorm.rnorm] using norm_add_le u v
  rnorm_smul c v := by simp [RNorm.rnorm]
  continuous_rnorm := by simpa [RNorm.rnorm] using continuous_abs

/-! ### `integral_sub_integral_le` -/

example (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, ‖f x - g x‖ ≤ ε) :
    ‖(∫ x in a..b, f x) - ∫ x in a..b, g x‖ ≤ (b - a) * ε := by
  have := integral_sub_integral_le f g a b hab hf hg ε (fun x hx => by
    simpa [RNorm.rnorm] using hfg x hx)
  simpa [RNorm.rnorm] using this

open SciLean.Spec.LinearAlgebra in
example (f g : ℝ → ℝ^[J]) (a b : ℝ) (hab : a ≤ b) (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, ‖f x - g x‖ ≤ ε) :
    ‖(∫ x in a..b, f x) - ∫ x in a..b, g x‖ ≤ (b - a) * ε := by
  simp only [← rnorm_eq_norm_tensor] at hfg ⊢
  exact integral_sub_integral_le f g a b hab hf hg ε hfg

/--
info: 'SciLean.Quad.integral_sub_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Quad.integral_sub_integral_le

/-! ### `Rule.ExactToDegree` -/

example : (∫ x in (-1 : ℝ)..1, (Polynomial.X : Polynomial ℝ).eval x) =
    Rule.trapezoid.apply (Polynomial.X : Polynomial ℝ).eval (-1) 1 :=
  (Rule.trapezoid_exactToDegree _ (by simp)).symm

example : Rule.simpson.apply ((Polynomial.X : Polynomial ℝ) ^ 3).eval (-1) 1 =
    ∫ x in (-1 : ℝ)..1, ((Polynomial.X : Polynomial ℝ) ^ 3).eval x :=
  Rule.simpson_exactToDegree _ (by simp)

example (n : ℕ) (hn : 0 < n) (r : Rule ℝ n)
    (hx : ∀ i : Fin n, r.nodes[i] = Theory.Quad.gaussLegendreNodes n i)
    (hw : ∀ i : Fin n, r.weights[i] = Theory.Quad.gaussLegendreWeights n i) :
    r.apply ((Polynomial.X : Polynomial ℝ) ^ (2 * n - 1)).eval (-1) 1 =
      ∫ x in (-1 : ℝ)..1, ((Polynomial.X : Polynomial ℝ) ^ (2 * n - 1)).eval x :=
  Rule.exactToDegree_of_gaussLegendre n hn r hx hw _ (by simp)

/--
info: 'SciLean.Quad.Rule.trapezoid_exactToDegree' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Quad.Rule.trapezoid_exactToDegree

/--
info: 'SciLean.Quad.Rule.simpson_exactToDegree' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Quad.Rule.simpson_exactToDegree

/--
info: 'SciLean.Quad.Rule.exactToDegree_of_gaussLegendre' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Quad.Rule.exactToDegree_of_gaussLegendre

end SciLeanTests.QuadratureComposite
