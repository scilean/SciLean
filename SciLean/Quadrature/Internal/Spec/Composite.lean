module

public import SciLean.Basic
public import SciLean.Quadrature.Internal.Theory.Sensitivity

/-!
# Spec: composite rules

The `rnorm` seminorm of a value type with `LawfulRNorm`, and the statements of the Composite topic
proved from it.
-/

@[expose] public section

namespace SciLean.Spec.Quad

open NumLean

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

end SciLean.Spec.Quad
