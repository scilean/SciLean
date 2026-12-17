/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Internal.Spec.Composite
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Quadrature: exactness of rules

Which polynomials a rule integrates exactly (`Rule.ExactToDegree`), for the trapezoid, Simpson and
exact Gauss–Legendre rules, and the resulting error on one interval (`Rule.apply_error_le`).
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

/-- The rule integrates every polynomial of degree at most `d` exactly on $[-1, 1]$. -/
def Rule.ExactToDegree {n : ℕ} (r : Rule ℝ n) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℝ, p.natDegree ≤ d → r.apply p.eval (-1) 1 = ∫ x in (-1 : ℝ)..1, p.eval x

/-- The trapezoid rule `SciLean.Quad.Rule.trapezoid` is exact to degree 1. -/
theorem Rule.trapezoid_exactToDegree : (Rule.trapezoid : Rule ℝ 2).ExactToDegree 1 :=
  Spec.Quad.Rule.trapezoid_exactToDegree

/-- Simpson's rule `SciLean.Quad.Rule.simpson` is exact to degree 3. -/
theorem Rule.simpson_exactToDegree : (Rule.simpson : Rule ℝ 3).ExactToDegree 3 :=
  Spec.Quad.Rule.simpson_exactToDegree

/-- For `0 < n`, a rule whose nodes are the exact roots of the Legendre polynomial $P_n$ in
increasing order, with the exact interpolatory weights, is exact to degree $2n - 1$. The computed
rule `SciLean.Quad.Rule.gaussLegendre` is only close to this one; see
`SciLean.Quad.Rule.gaussLegendre_exact`. -/
theorem Rule.exactToDegree_of_gaussLegendre (n : ℕ) (hn : 0 < n) (r : Rule ℝ n)
    (hx : ∀ i : Fin n, r.nodes[i] = Theory.Quad.gaussLegendreNodes n i)
    (hw : ∀ i : Fin n, r.weights[i] = Theory.Quad.gaussLegendreWeights n i) :
    r.ExactToDegree (2 * n - 1) :=
  Spec.Quad.Rule.exactToDegree_of_gaussLegendre n hn r hx hw

section LocalError

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The error of a rule on one interval, for `a ≤ b`: if the rule is exact to degree `d`, its nodes
lie in $[-1, 1]$, and `f` has $d + 1$ continuous derivatives with $‖f^{(d+1)}‖ ≤ M$ on $[a, b]$,
then the error is at most $(W/2 + 1) (b - a)^{d+2} M / d!$, where $W = ∑_i |w_i|$.

So the error is `O(h^(d+2))` in the width `h` of the interval. For positive weights summing to `2`,
$W = 2$. The constant is not sharp. -/
-- Proof: Taylor with remainder at `a`; exactness on the Taylor polynomial. A Peano kernel or a
-- midpoint expansion gives smaller constants.
theorem Rule.apply_error_le {n d : ℕ} (r : Rule ℝ n) (hr : r.ExactToDegree d)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv (d + 1) f x‖ ≤ M) :
    let W := ∑ i : Fin n, |r.weights[i]|
    ‖r.apply f a b - ∫ x in a..b, f x‖ ≤
      (W / 2 + 1) / d.factorial * (b - a) ^ (d + 2) * M :=
  Spec.Quad.Rule.apply_error_le r hr hnodes f a b hab hf M hM

end LocalError

end SciLean.Quad
