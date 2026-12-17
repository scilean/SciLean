/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.Quadrature.Internal.Spec.Composite

/-!
# Quadrature: sensitivity of the integral

How much the exact integral changes when the integrand changes, which is the best any rule can do.
See `integral_sub_integral_le`.
-/

@[expose] public section

namespace SciLean.Quad

/-- For `a ≤ b`, if two integrable functions differ by at most `ε` on $[a, b]$, their integrals
differ by at most $(b - a) ε$. -/
-- Proof: Hahn–Banach reduction to the scalar bound.
theorem integral_sub_integral_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (f g : ℝ → Y) (a b : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (ε : ℝ)
    (hfg : ∀ x ∈ Set.Icc a b, ‖f x - g x‖ ≤ ε) :
    ‖(∫ x in a..b, f x) - ∫ x in a..b, g x‖ ≤ (b - a) * ε :=
  Spec.Quad.integral_sub_integral_le f g a b hab hf hg ε hfg

end SciLean.Quad
