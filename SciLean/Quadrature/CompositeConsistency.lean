module

public import SciLean.Quadrature.Composite
public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Internal.Spec.Composite
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Quadrature: consistency of composite rules

Statement category: consistency (design §2.2). The exactness degree of a rule
(`Rule.ExactToDegree`) with the instances that follow from the area: trapezoid, Simpson and the
exact Gauss–Legendre rule; the local (one-panel) error of a rule exact to degree `d`
(`Rule.apply_error_le`, `O(h^{d+2})`).
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

/-- The rule `r` on `[-1, 1]` is exact to degree `d`: `r.apply p (-1) 1 = ∫ x in -1..1, p x` for
every polynomial `p` of degree `≤ d`. -/
def Rule.ExactToDegree {n : ℕ} (r : Rule ℝ n) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ d → r.apply p.eval (-1) 1 = ∫ x in (-1 : ℝ)..1, p.eval x

/-- The trapezoid rule is exact to degree `1`.
Proof: routine. -/
theorem Rule.trapezoid_exactToDegree : (Rule.trapezoid : Rule ℝ 2).ExactToDegree 1 :=
  Spec.Quad.Rule.trapezoid_exactToDegree

/-- Simpson's rule is exact to degree `3`.
Proof: routine. -/
theorem Rule.simpson_exactToDegree : (Rule.simpson : Rule ℝ 3).ExactToDegree 3 :=
  Spec.Quad.Rule.simpson_exactToDegree

/-- A rule whose nodes and weights are the exact Gauss–Legendre ones is exact to degree `2n - 1`.
Proof: routine. -/
theorem Rule.exactToDegree_of_gaussLegendre (n : ℕ) (hn : 0 < n) (r : Rule ℝ n)
    (hx : ∀ i : Fin n, r.nodes[i] = Theory.Quad.gaussLegendreNodes n i)
    (hw : ∀ i : Fin n, r.weights[i] = Theory.Quad.gaussLegendreWeights n i) :
    r.ExactToDegree (2 * n - 1) :=
  Spec.Quad.Rule.exactToDegree_of_gaussLegendre n hn r hx hw

section LocalError

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [RNorm Y ℝ]
  [LawfulRNorm Y]

/-- One-panel (local) error of a rule exact to degree `d` with nodes in `[-1, 1]`: on `[a, b]`,
with `rnorm f^{(d+1)} ≤ M` there,
`rnorm (r.apply f a b - ∫ x in a..b, f x) ≤ (W / 2 + 1) / d! * (b - a)^(d+2) * M`, where
`W = ∑ |wᵢ|` (`W = 2` for positive weights summing to `2`). So the error is `O(h^{d+2})` in the
panel width `h = b - a`; the constant `(W / 2 + 1) / d!` is not sharp (a Peano kernel or a
midpoint expansion gives smaller ones).
Proof: routine (Taylor with remainder at a; exactness on the Taylor polynomial). -/
theorem Rule.apply_error_le {n d : ℕ} (r : Rule ℝ n) (hr : r.ExactToDegree d)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (d + 1) f x) ≤ M) :
    let W := ∑ i : Fin n, |r.weights[i]|
    RNorm.rnorm (r.apply f a b - ∫ x in a..b, f x) ≤
      (W / 2 + 1) / d.factorial * (b - a) ^ (d + 2) * M :=
  Spec.Quad.Rule.apply_error_le r hr hnodes f a b hab hf M hM

end LocalError

end SciLean.Quad
