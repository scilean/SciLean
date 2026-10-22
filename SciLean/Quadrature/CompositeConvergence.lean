module

public import SciLean.Quadrature.Composite
public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Internal.Spec.Rule
public import SciLean.Quadrature.Internal.Spec.Gauss
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Quadrature: convergence of composite rules

Statement category: convergence (design §2.2). The error of a composite rule against
`∫ x in a..b, f x` as the number of subintervals grows: `Rule.trapezoid_composite_error_le` and
`Rule.gaussLegendre_composite_error_le`.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

section Normed

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

section ErrorBounds

variable [RNorm Y ℝ] [LawfulRNorm Y]

/-- Error of the composite `n`-point Gauss–Legendre rule with `m` subintervals, for
`f ∈ C^{2n}[a, b]` with `rnorm f^{(2n)} ≤ M` there:
`(b - a) * h^{2n} * (n!)⁴ / ((2n + 1) ((2n)!)³) * M`, `h = (b - a)/m`, plus `C δ` for the
tolerance `δ` of the check (small `δ`, checked rule), where `rnorm` is a continuous seminorm
(`LawfulRNorm`).
Proof: routine given the `Proof: hard` exact-rule bound
`Theory.Quad.gaussLegendre_composite_error_le_within` (Peano kernel of the Gauss rule with the
explicit constant); the rest is `Theory.Quad.gaussLegendre_perturb_composite` and the triangle
inequality. Depends on that unproved Theory theorem. -/
theorem Rule.gaussLegendre_composite_error_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv (2 * n) f x) ≤ M) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ < δ₀ → (Rule.gaussLegendre (R := ℝ) n δ).status = .success →
      RNorm.rnorm ((Rule.gaussLegendre (R := ℝ) n δ).rule.composite m f a b - ∫ x in a..b, f x) ≤
        (b - a) * ((b - a) / m) ^ (2 * n) *
          ((n.factorial : ℝ) ^ 4 / ((2 * n + 1) * ((2 * n).factorial : ℝ) ^ 3)) * M + C * δ :=
    Spec.Quad.Rule.gaussLegendre_composite_error_le n m hn hm f a b hab hf M hM

/-- Error of the composite trapezoid rule: `(b - a) * h² / 12 * M` with `rnorm f'' ≤ M`, where
`rnorm` is a continuous seminorm (`LawfulRNorm`; at `ℝ^[J]` it is the Mathlib norm, at a product
NumLean's L2 norm).
Proof: linear interpolation error on each subinterval, integrated. -/
theorem Rule.trapezoid_composite_error_le (m : ℕ) (hm : 0 < m) (f : ℝ → Y)
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, RNorm.rnorm (iteratedDeriv 2 f x) ≤ M) :
    RNorm.rnorm (Rule.trapezoid.composite m f a b - ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
    Spec.Quad.Rule.trapezoid_composite_error_le m hm f a b hab hf M hM

end ErrorBounds

end Normed

end SciLean.Quad
