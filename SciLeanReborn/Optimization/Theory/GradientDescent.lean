module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Gradient descent

The exact gradient-descent step on a real inner product space, and its sublinear rate on convex
`L`-smooth functions. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Optim

/-- One step of gradient descent with a constant step. -/
noncomputable def gdStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (α : ℝ) (x : E) : E := x - α • gradient f x

/-- Sublinear rate of gradient descent on a convex `L`-smooth function with step `α ≤ 1/L`:
`f (xₖ) - f z ≤ ‖x₀ - z‖² / (2 α k)` for any minimizer `z`.
Proof: planned (descent lemma, convexity, telescoping; Nesterov Theorem 2.1.14). -/
theorem gdStep_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (L : NNReal) (hL : LipschitzWith L (gradient f)) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L)
    (z : E) (hz : ∀ x, f z ≤ f x) (x0 : E) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (gdStep f α) k x0) - f z ≤ ‖x0 - z‖ ^ 2 / (2 * α * k) := by
  sorry

end SciLeanReborn.Theory.Optim
