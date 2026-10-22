module

public import SciLean.Basic
public import SciLean.Quadrature.Internal.Spec.Composite

/-!
# Quadrature: sensitivity of the integral

Statement category: sensitivity of the exact problem (design §2.2). `integral_sub_integral_le`
bounds the change of `∫ x in a..b, g x` under a perturbation of `g`; the stability statements of
the rules cite it.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

/-- Conditioning of the exact problem: if `rnorm (f x - g x) ≤ ε` on `[a, b]`, then
`rnorm (∫ₐᵇ f - ∫ₐᵇ g) ≤ (b - a) ε`, at a value type whose `rnorm` is a continuous seminorm
(`LawfulRNorm`). The rule stability statements cite it.
Proof: routine (Hahn–Banach reduction to the scalar bound). -/
theorem integral_sub_integral_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [RNorm Y ℝ] [LawfulRNorm Y] (f g : ℝ → Y) (a b : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, RNorm.rnorm (f x - g x) ≤ ε) :
    RNorm.rnorm ((∫ x in a..b, f x) - ∫ x in a..b, g x) ≤ (b - a) * ε :=
  Spec.Quad.integral_sub_integral_le f g a b hab hf hg ε hfg

end SciLean.Quad
