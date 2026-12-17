/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.IntegralSensitivity
public import SciLean.Quadrature.Internal.Spec.Composite

/-!
# Quadrature: stability of composite rules

How much `SciLean.Quad.Rule.composite` changes when the integrand changes
(`Rule.composite_sub_composite_le`) or when the nodes and weights change
(`Rule.composite_perturb_le`). A rule with positive weights summing to `2` is as stable as the exact
integral (`SciLean.Quad.integral_sub_integral_le`).
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

section Stability

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A small change of the integrand makes a small change of the composite rule: for `a ≤ b`, if the
two integrands differ by at most `ε` on $[a, b]$ and the nodes lie in $[-1, 1]$, the results differ
by at most $(b - a)/2 · W ε$, where $W = ∑_i |w_i|$.

The exact integral has the constant $b - a$ (`SciLean.Quad.integral_sub_integral_le`). The rule
matches it when $W = 2$ (`Rule.composite_sub_composite_le_of_nonneg`) and otherwise loses a factor
$W/2$. -/
theorem Rule.composite_sub_composite_le {n : ℕ} (r : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (f g : ℝ → Y) (a b : ℝ)
    (hab : a ≤ b) (ε : ℝ) (hfg : ∀ x ∈ Set.Icc a b, ‖f x - g x‖ ≤ ε) :
    let W := ∑ i : Fin n, |r.weights[i]|
    ‖r.composite m f a b - r.composite m g a b‖ ≤ (b - a) / 2 * W * ε :=
  Spec.Quad.Rule.composite_sub_composite_le r hnodes m f g a b hab ε hfg

/-- For `a ≤ b` and nonnegative weights summing to `2`, integrands within `ε` on $[a, b]$ give
composite results within $(b - a) ε$. This is the constant of the exact integral
(`SciLean.Quad.integral_sub_integral_le`), so the rule does not amplify errors in the integrand. -/
theorem Rule.composite_sub_composite_le_of_nonneg {n : ℕ} (r : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (hw : ∀ i : Fin n, 0 ≤ r.weights[i])
    (hsum : ∑ i : Fin n, r.weights[i] = 2) (m : ℕ) (f g : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, ‖f x - g x‖ ≤ ε) :
    ‖r.composite m f a b - r.composite m g a b‖ ≤ (b - a) * ε :=
  Spec.Quad.Rule.composite_sub_composite_le_of_nonneg r hnodes hw hsum m f g a b hab ε hfg

/-- A small change of the nodes and weights makes a small change of the composite rule. For `a ≤ b`,
if the nodes of both rules lie in $[-1, 1]$, nodes and weights differ by at most `δ`, and on
$[a, b]$ the integrand is bounded by `B` and `L`-Lipschitz, the results differ by at most
$(b - a)/2 · (n B + W L h/2) δ$, where $W = ∑_i |w_i|$ uses the weights of `r` and $h = (b - a)/m$.

This is how a computed rule, such as one from `SciLean.Quad.Rule.gaussLegendre`, inherits the error
bound of the exact rule. -/
theorem Rule.composite_perturb_le {n : ℕ} (r r' : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hnodes' : ∀ i : Fin n, r'.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (δ : ℝ)
    (hx : ∀ i : Fin n, |r.nodes[i] - r'.nodes[i]| ≤ δ)
    (hw : ∀ i : Fin n, |r.weights[i] - r'.weights[i]| ≤ δ) (m : ℕ) (f : ℝ → Y) (a b : ℝ)
    (hab : a ≤ b) (B L : ℝ) (hB : ∀ y ∈ Set.Icc a b, ‖f y‖ ≤ B)
    (hL : ∀ y ∈ Set.Icc a b, ∀ y' ∈ Set.Icc a b, ‖f y - f y'‖ ≤ L * |y - y'|) :
    let W := ∑ i : Fin n, |r.weights[i]|
    let h := (b - a) / m
    ‖r.composite m f a b - r'.composite m f a b‖ ≤
      (b - a) / 2 * (n * B + W * L * (h / 2)) * δ :=
  Spec.Quad.Rule.composite_perturb_le r r' hnodes hnodes' δ hx hw m f a b hab B L hB hL

end Stability

end SciLean.Quad
