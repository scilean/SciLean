module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Internal.Theory.GradientDescent
public import SciLeanReborn.Optimization.Internal.Theory.Unimodal
public import SciLeanReborn.Optimization.Internal.Spec.Defs
public import SciLeanReborn.Optimization.Internal.Spec.Minimize
public import SciLeanReborn.Optimization.Internal.Spec.Newton
public import SciLeanReborn.Optimization.Internal.Spec.GradientDescent
public import SciLeanReborn.Optimization.Internal.Spec.Scalar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Optimization: specification

What the functions of `SciLeanReborn.Optimization.Basic` compute and what they guarantee.
Each statement delegates to `Optimization/Internal/Spec` or `Optimization/Internal/Theory`.
-/

@[expose] public section

namespace SciLeanReborn.Optim

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ## Specification

All statements are at `R := ℝ`. The statements about `minimize` are at a general point type `X`,
in the recipe `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X] [RNorm X ℝ]`
(NumLean's bridge supplies the mixins of `minimize`), with the oracle `fg : X → ℝ × X`, `(fg x).2`
the gradient for `Inner ℝ X`, and the norm `norm₂ ℝ x = √⟪x, x⟫` of the Hilbert norm (never `‖·‖`:
the Mathlib norm of a product is the max norm). `rnorm` of the stopping test and `norm₂` are assumed
to agree, the instance argument `[LawfulRNormInner ℝ X]` of `minimize_converged`
(`rnorm v = norm₂ ℝ v`); its instances are in `LinearAlgebra/Internal/Spec/Norm.lean`, at `ℝ^[I]`
from `rnorm_eq_norm_tensor`, `norm₂_eq_norm`, and at a product from the components (the L2
`instRNormProd`). The former `ℝ^[I]` statements, with Mathlib's `gradient f` and `‖·‖`, follow (see
`SciLeanRebornTests/OptimizationGeneral.lean`).

The rate `gdStep_rate` is at a point type `X` in the Krylov recipe `[NormedAddCommGroup X]
[NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]` (the norm of `X` is only its topology), with a
gradient oracle `g : X → X` given by its line derivatives and the norm `norm₂ ℝ`. The BFGS
statements and `minimizeNewton_step` stay at `ℝ^[I]`. -/

/-- A converged `minimize` with the `f`/`x` tests off has a small gradient in `norm₂ ℝ`, the
Hilbert norm of the `Inner ℝ X` for which `(fg x).2` is the gradient, if the `rnorm` of the
stopping test agrees with it (`LawfulRNormInner ℝ X`; it does at `ℝ^[I]`, products and `ℝ^[I, J]`). Proof: the
stopping test. -/
theorem minimize_converged {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
    [Inner ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] (fg : X → ℝ × X)
    (x0 : X) (method : Method ℝ) (cfg : Config ℝ) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimize fg x0 method cfg).status = .converged) :
    norm₂ ℝ (fg (minimize fg x0 method cfg).x).2 ≤ cfg.gtol :=
    Spec.Optim.minimize_converged fg x0 method cfg hf hx h

/-- `f` is reported at the returned point. Proof: by definition. -/
theorem minimize_f {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
    [Inner ℝ X] [RNorm X ℝ] (fg : X → ℝ × X) (x0 : X) (method : Method ℝ) (cfg : Config ℝ) :
    (minimize fg x0 method cfg).f = (fg (minimize fg x0 method cfg).x).1 :=
    Spec.Optim.minimize_f fg x0 method cfg

/-- With an Armijo line search (`backtracking`, `strongWolfe`), `f` decreases monotonically
along the iterates, whatever the method, and the returned point is the last iterate. Proof:
every accepted step satisfies the Armijo condition with `φ' 0 < 0`. -/
theorem minimize_antitone {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
    [Inner ℝ X] [RNorm X ℝ] (fg : X → ℝ × X) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → X, xs 0 = x0 ∧
      (∀ k < (minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimize fg x0 method cfg).x = xs (minimize fg x0 method cfg).iterations :=
    Spec.Optim.minimize_antitone fg x0 method cfg hls

/-- A converged `minimizeBFGS` with the `f`/`x` tests off has a small gradient. Proof: the stopping
test (the former `minimize_converged` with `.bfgs ls`). -/
theorem minimizeBFGS_converged (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (ls : LineSearch ℝ) (cfg : Config ℝ)
    (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimizeBFGS (fun x => (f x, gradient f x)) x0 ls cfg).status = .converged) :
    ‖gradient f (minimizeBFGS (fun x => (f x, gradient f x)) x0 ls cfg).x‖ ≤ cfg.gtol :=
    Spec.Optim.minimizeBFGS_converged f x0 ls cfg hf hx h

/-- `f` is reported at the point `minimizeBFGS` returns. Proof: by definition. -/
theorem minimizeBFGS_f (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) :
    (minimizeBFGS fg x0 ls cfg).f = (fg (minimizeBFGS fg x0 ls cfg).x).1 :=
    Spec.Optim.minimizeBFGS_f fg x0 ls cfg

/-- With an Armijo line search (`backtracking`, `strongWolfe`), `f` decreases monotonically along
the iterates of `minimizeBFGS`, and the returned point is the last iterate. Proof: every accepted
step satisfies the Armijo condition with `φ' 0 < 0`. -/
theorem minimizeBFGS_antitone (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) (hls : ls.Armijo) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (minimizeBFGS fg x0 ls cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimizeBFGS fg x0 ls cfg).x = xs (minimizeBFGS fg x0 ls cfg).iterations :=
    Spec.Optim.minimizeBFGS_antitone fg x0 ls cfg hls

/-- Plain gradient descent computes the textbook recurrence: with the tolerances off, the result
after `maxIter` iterations is `x ↦ x - α • ∇f x` applied `maxIter` times to `x0`, where
`(fg x).2 = ∇f x`. Proof: unfold the loop. -/
theorem minimize_gradientDescent_fixed_eq {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X]
    [LawfulAxpy ℝ X] [Inner ℝ X] [RNorm X ℝ] (fg : X → ℝ × X) (x0 : X) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (minimize fg x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (fun x => x - α • (fg x).2) cfg.maxIter x0 :=
    Spec.Optim.minimize_gradientDescent_fixed_eq fg x0 α cfg hg hf hx

/-- Sublinear rate of gradient descent `x ↦ x - α • g x` on a convex function whose gradient
oracle `g` is `L`-Lipschitz in `norm₂ ℝ`, with step `0 < α ≤ 1/L`:
`f (xₖ) - f z ≤ norm₂ (x₀ - z)² / (2 α k)` for any minimizer `z`. `g` is the gradient for the
`Inner ℝ X`: the derivative of `f` along every line `t ↦ x + t • v` at `0` is `⟪g x, v⟫` (`hg`).
Proof: descent lemma `f y ≤ f x + ⟪g x, y - x⟫ + L/2 ‖y - x‖²`, convexity, telescoping
(Nesterov, Theorem 2.1.14), on `WithLp 2 X`. -/
theorem gdStep_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
    [AdjointSpace ℝ X] (f : X → ℝ) (g : X → X)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
    (hL : ∀ x y, norm₂ ℝ (g x - g y) ≤ L * norm₂ ℝ (x - y)) (α : ℝ) (hα₀ : 0 < α)
    (hα : α ≤ 1 / L) (z : X) (hz : ∀ x, f z ≤ f x) (x0 : X) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (fun x => x - α • g x) k x0) - f z ≤ norm₂ ℝ (x0 - z) ^ 2 / (2 * α * k) :=
    Spec.Optim.gdStep_rate f g hg hconv L hL α hα₀ hα z hz x0 k hk

-- `αs` is existential and unused in the statement; the term proof does not mention it.
set_option linter.unusedVariables false in
/-- The Newton direction solves the Newton system. Proof: unfold the loop; the LU solve satisfies
`A *ᵥ (solve A b) = b` for invertible `A`. -/
theorem minimizeNewton_step (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I])
    (cfg : Config ℝ) (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fgh x).2.2)) :
    ∃ xs : ℕ → ℝ^[I], ∃ αs : ℕ → ℝ, xs 0 = x0 ∧
      (∀ k < (minimizeNewton fgh x0 (.fixed 1) cfg).iterations,
        (fgh (xs k)).2.2 *ᵥ (xs (k + 1) - xs k) = -(fgh (xs k)).2.1) ∧
      (minimizeNewton fgh x0 (.fixed 1) cfg).x = xs (minimizeNewton fgh x0 (.fixed 1) cfg).iterations :=
    Spec.Optim.minimizeNewton_step fgh x0 cfg hinv

/-- Golden-section search on a strictly unimodal function: the minimizer stays in the bracket,
which shrinks by `1/φ` per iteration, so the result is within
`(b - a) / φ ^ iterations` of the minimizer. Proof: bracket invariant of the golden-section
step. -/
theorem goldenSection_error_le (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ) :
    |(goldenSection f a b xtol rtol maxIter).x - z| ≤
      (b - a) / ((1 + Real.sqrt 5) / 2) ^ (goldenSection f a b xtol rtol maxIter).iterations :=
    Spec.Optim.goldenSection_error_le f a b z hab hu xtol rtol maxIter

/-- A converged `minimize1D` on a strictly unimodal function is within the tolerance of the
minimizer. Proof: Brent's method maintains a bracket containing the minimizer of a unimodal
function; the stopping test bounds its width. -/
theorem minimize1D_converged (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ)
    (h : (minimize1D f a b xtol rtol maxIter).status = .converged) :
    |(minimize1D f a b xtol rtol maxIter).x - z| ≤
      xtol + rtol * |(minimize1D f a b xtol rtol maxIter).x| :=
    Spec.Optim.minimize1D_converged f a b z hab hu xtol rtol maxIter h

end SciLeanReborn.Optim
