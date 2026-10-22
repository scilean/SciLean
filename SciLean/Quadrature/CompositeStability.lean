module

public import SciLean.Quadrature.Composite
public import SciLean.Quadrature.IntegralSensitivity
public import SciLean.Quadrature.Internal.Spec.Composite

/-!
# Quadrature: stability of composite rules

Statement category: stability (design §2.2). The perturbation of the integrand: a composite rule
changes by at most `(b - a)/2 · W · ε` (`W = ∑ |wᵢ|`) when the integrand changes by at most `ε` on
`[a, b]`. For positive weights summing to `2` this is `(b - a) ε`, the constant of the exact
problem (`integral_sub_integral_le`). The perturbation of the rule data (nodes and weights within `δ`) is `Rule.composite_perturb_le`.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

section Stability

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [RNorm Y ℝ] [LawfulRNorm Y]

/-- Stability of the composite rule under a perturbation of the integrand: if
`rnorm (f x - g x) ≤ ε` on `[a, b]` and the nodes lie in `[-1, 1]`, then
`rnorm (r.composite m f a b - r.composite m g a b) ≤ (b - a)/2 * W * ε` with `W = ∑ |wᵢ|`.
The exact problem has the constant `b - a` (`integral_sub_integral_le`); the rule matches it when
`W = 2` (`Rule.composite_sub_composite_le_of_nonneg`), and loses a factor `W / 2` otherwise.
Proof: routine. -/
theorem Rule.composite_sub_composite_le {n : ℕ} (r : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (m : ℕ) (f g : ℝ → Y) (a b : ℝ)
    (hab : a ≤ b) (ε : ℝ) (hfg : ∀ x ∈ Set.Icc a b, RNorm.rnorm (f x - g x) ≤ ε) :
    let W := ∑ i : Fin n, |r.weights[i]|
    RNorm.rnorm (r.composite m f a b - r.composite m g a b) ≤ (b - a) / 2 * W * ε :=
  Spec.Quad.Rule.composite_sub_composite_le r hnodes m f g a b hab ε hfg

/-- For nonnegative weights summing to `2` (`W = 2`) the stability constant of the composite rule is
`(b - a)`, that of the exact problem (`integral_sub_integral_le`):
`rnorm (r.composite m f a b - r.composite m g a b) ≤ (b - a) * ε`.
Proof: routine. -/
theorem Rule.composite_sub_composite_le_of_nonneg {n : ℕ} (r : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (hw : ∀ i : Fin n, 0 ≤ r.weights[i])
    (hsum : ∑ i : Fin n, r.weights[i] = 2) (m : ℕ) (f g : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, RNorm.rnorm (f x - g x) ≤ ε) :
    RNorm.rnorm (r.composite m f a b - r.composite m g a b) ≤ (b - a) * ε :=
  Spec.Quad.Rule.composite_sub_composite_le_of_nonneg r hnodes hw hsum m f g a b hab ε hfg

/-- Stability of the composite rule under a perturbation of the rule data: if the nodes of `r` and
`r'` lie in `[-1, 1]` and are within `δ`, the weights are within `δ`, and on `[a, b]`
`rnorm (f y) ≤ B` and `rnorm (f y - f y') ≤ L |y - y'|`, then
`rnorm (r.composite m f a b - r'.composite m f a b) ≤ (b - a)/2 * (n * B + W * L * (h / 2)) * δ`
with `W = ∑ |wᵢ|` and `h = (b - a)/m`. This is how a computed rule, such as a certified
Gauss–Legendre rule, inherits the error of the exact rule: the rule data differ by `δ` from the exact
data, so the composite values differ by `C δ`.
Proof: routine. -/
theorem Rule.composite_perturb_le {n : ℕ} (r r' : Rule ℝ n)
    (hnodes : ∀ i : Fin n, r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hnodes' : ∀ i : Fin n, r'.nodes[i] ∈ Set.Icc (-1 : ℝ) 1) (δ : ℝ)
    (hx : ∀ i : Fin n, |r.nodes[i] - r'.nodes[i]| ≤ δ)
    (hw : ∀ i : Fin n, |r.weights[i] - r'.weights[i]| ≤ δ) (m : ℕ) (f : ℝ → Y) (a b : ℝ)
    (hab : a ≤ b) (B L : ℝ) (hB : ∀ y ∈ Set.Icc a b, RNorm.rnorm (f y) ≤ B)
    (hL : ∀ y ∈ Set.Icc a b, ∀ y' ∈ Set.Icc a b, RNorm.rnorm (f y - f y') ≤ L * |y - y'|) :
    let W := ∑ i : Fin n, |r.weights[i]|
    let h := (b - a) / m
    RNorm.rnorm (r.composite m f a b - r'.composite m f a b) ≤
      (b - a) / 2 * (n * B + W * L * (h / 2)) * δ :=
  Spec.Quad.Rule.composite_perturb_le r r' hnodes hnodes' δ hx hw m f a b hab B L hB hL

end Stability

end SciLean.Quad
