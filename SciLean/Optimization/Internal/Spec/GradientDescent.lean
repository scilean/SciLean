/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Internal.Theory.GradientDescent
public import SciLean.LinearAlgebra.Internal.Spec.L2

/-!
# Spec: the rate of gradient descent on an `AdjointSpace` point type

The rate `gdStep_rate` of `Theory/GradientDescent.lean` is about a real inner product space `E`.
Here it is read on a point type `{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
[AdjointSpace ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]` with the L2 norm `‖·‖₂`, by applying it at
`E := WithLp 2 X` with NumLean's scoped instances (`open scoped NumLean.AdjointSpace`) to
`f ∘ WithLp.ofLp` and the oracle `L2.lift g`:

* the line-derivative hypothesis transports pointwise (`WithLp.ofLp_add`, `WithLp.ofLp_smul`;
  the inner product of `WithLp 2 X` is that of `X`, `L2.inner_toLp`);
* convexity transports along the linear equivalence `WithLp.linearEquiv`
  (`ConvexOn.comp_linearMap`);
* the Lipschitz bound and the distance to `z` are in `‖·‖₂` (`L2.norm_toLp_eq_rnorm`,
  `WithLp.toLp_sub`);
* the iterates of the lifted step are `toLp` of the iterates on `X` (`lift_gdStep`,
  `L2.iterate_lift`).

`WithLp` appears only in this file's proofs.
-/

@[expose] public section

namespace SciLean.Spec.Optim

open NumLean SciLean.Spec.LinearAlgebra.L2
open scoped NumLean.AdjointSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]

/-- The gradient step on `WithLp 2 X` with the lifted oracle is the lift of the step on `X`.
Proof: routine (`WithLp.toLp_ofLp`, `WithLp.toLp_sub`, `WithLp.toLp_smul`). -/
theorem lift_gdStep (g : X → X) (α : ℝ) :
    (fun w : WithLp 2 X => w - α • lift g w) = lift (fun x => x - α • g x) := by
  funext w
  simp only [lift, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp]

/-- Sublinear rate of gradient descent `x ↦ x - α • g x` on a convex function with an
`L`-Lipschitz gradient oracle `g` (in `‖·‖₂`) and step `α ≤ 1/L`:
`f (xₖ) - f z ≤ ‖x₀ - z‖₂² / (2 α k)` for any minimizer `z`.
Proof: routine (`Theory.Optim.gdStep_rate` at `E := WithLp 2 X` for `f ∘ ofLp` and `lift g`;
`lift_gdStep`, `iterate_lift`, `norm_toLp_eq_rnorm`). -/
theorem gdStep_rate [RNorm X ℝ] [LawfulRNormInner ℝ X] (f : X → ℝ) (g : X → X)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
    (hL : ∀ x y, ‖g x - g y‖₂ ≤ L * ‖x - y‖₂) (α : ℝ) (hα₀ : 0 < α)
    (hα : α ≤ 1 / L) (z : X) (hz : ∀ x, f z ≤ f x) (x0 : X) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (fun x => x - α • g x) k x0) - f z ≤ ‖x0 - z‖₂² / (2 * α * k) := by
  let fW : WithLp 2 X → ℝ := fun w => f (WithLp.ofLp w)
  have hgW : ∀ w v : WithLp 2 X,
      HasDerivAt (fun t : ℝ => fW (w + t • v)) (inner ℝ (lift g w) v) 0 := by
    intro w v
    show HasDerivAt (fun t : ℝ => f (WithLp.ofLp (w + t • v)))
      (inner ℝ (g (WithLp.ofLp w)) (WithLp.ofLp v)) 0
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using hg (WithLp.ofLp w) (WithLp.ofLp v)
  have hconvW : ConvexOn ℝ Set.univ fW := by
    exact hconv.comp_linearMap (WithLp.linearEquiv 2 ℝ X).toLinearMap
  have hLW : ∀ w w' : WithLp 2 X, ‖lift g w - lift g w'‖ ≤ L * ‖w - w'‖ := by
    intro w w'
    have h := hL (WithLp.ofLp w) (WithLp.ofLp w')
    rw [← norm_toLp_eq_rnorm, ← norm_toLp_eq_rnorm, WithLp.toLp_sub, WithLp.toLp_sub,
      WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h
    exact h
  have h := Theory.Optim.gdStep_rate fW (lift g) hgW hconvW L hLW α hα₀ hα (WithLp.toLp 2 z)
    (fun w => hz (WithLp.ofLp w)) (WithLp.toLp 2 x0) k hk
  rw [lift_gdStep, iterate_lift, ← WithLp.toLp_sub, norm_toLp_sq_eq_rnormSq] at h
  exact h

end SciLean.Spec.Optim
