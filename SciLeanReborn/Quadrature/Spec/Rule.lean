module

public import SciLeanReborn.Quadrature.Basic
public import SciLeanReborn.Quadrature.Impl.Rule
public import SciLeanReborn.Quadrature.Impl.Gauss
public import SciLeanReborn.Quadrature.Impl.ClenshawCurtis
public import SciLeanReborn.Quadrature.Theory.Rule
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Spec: quadrature rules

The `Impl.Quad.Rule` functions satisfy the rule theorems of `SciLeanReborn.Quadrature`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Quad

open NumLean SciLeanReborn.Quad

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- What `Rule.apply` computes. Proof: routine. -/
theorem Rule.apply_eq {n : ℕ} (r : Rule ℝ n) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    Impl.Quad.Rule.apply r f a b =
      ((b - a) / 2) • ∑ i : Fin n, r.weights[i] • f ((a + b) / 2 + (b - a) / 2 * r.nodes[i]) := by
  sorry

/-- What `Rule.composite` computes. Proof: routine. -/
theorem Rule.composite_eq {n : ℕ} (r : Rule ℝ n) (m : ℕ) (f : ℝ → ℝ^[J]) (a b : ℝ) :
    Impl.Quad.Rule.composite r m f a b =
      ∑ k : Fin m, Impl.Quad.Rule.apply r f (a + k * ((b - a) / m)) (a + (k + 1) * ((b - a) / m)) := by
  sorry

/-- Error of the composite trapezoid rule: `(b - a) * h² / 12 * M` with `‖f''‖ ≤ M`.
Proof: planned (linear interpolation error on each subinterval, integrated). -/
theorem Rule.trapezoid_composite_error_le (m : ℕ) (hm : 0 < m) (f : ℝ → ℝ^[J])
    (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖Impl.Quad.Rule.composite Impl.Quad.Rule.trapezoid m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  sorry

end SciLeanReborn.Spec.Quad
