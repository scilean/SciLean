/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Basic
public import SciLean.Optimization.Internal.Theory.GradientDescent
public import SciLean.Optimization.Internal.Theory.Unimodal
public import SciLean.Optimization.Internal.Spec.Defs
public import SciLean.Optimization.Internal.Spec.Minimize
public import SciLean.Optimization.Internal.Spec.Newton
public import SciLean.Optimization.Internal.Spec.GradientDescent
public import SciLean.Optimization.Internal.Spec.Scalar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Optimization: guarantees

What the functions of `SciLean.Optimization.Basic` are proved to do.

* **What a result means:** `minimize_converged`, `minimizeBFGS_converged`, `minimize_f`,
  `minimizeBFGS_f`.
* **Progress:** `minimize_antitone`, `minimizeBFGS_antitone`.
* **The steps taken:** `minimize_gradientDescent_fixed_eq`, `minimizeNewton_step`.
* **Convergence rate:** `gdStep_rate`.
* **One variable:** `goldenSection_error_le`, `minimize1D_converged`.
-/

@[expose] public section

namespace SciLean.Optim

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ## How to read the statements

All statements are at `R := ℝ`. Those about `SciLean.Optim.minimize` and `gdStep_rate` hold for a
general point type `X`, whose instance arguments follow the levels `Lawful` and `Krylov` of
`SciLean.Basic`.
Those about `SciLean.Optim.minimizeBFGS` and `SciLean.Optim.minimizeNewton` are at `ℝ^[I]`.

On a general `X`, gradients are taken with respect to `Inner ℝ X` and sizes are measured in $‖x‖_2$
(`‖x‖₂`, the norm of the stopping tests), because Mathlib's norm $‖·‖$ on a product is the max norm.
The two must agree, $‖x‖_2 = √⟪x, x⟫$ (`LawfulRNormInner ℝ X`), which they do at `ℝ^[I]`, products
and `ℝ^[I, J]`. -/

section Lawful

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

section Minimize

variable [Inner ℝ X] [RNorm X ℝ]

section Converged

variable [LawfulRNormInner ℝ X]

/-- If `SciLean.Optim.minimize` reports `.converged` with the `ftol` and `xtol` tests off, the
gradient at the returned point is at most `cfg.gtol`. -/
theorem minimize_converged (fg : X → ℝ × X)
    (x0 : X) (method : Method ℝ) (cfg : Config ℝ) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimize fg x0 method cfg).status = .converged) :
    ‖(fg (minimize fg x0 method cfg).x).2‖₂ ≤ cfg.gtol :=
    Spec.Optim.minimize_converged fg x0 method cfg hf hx h

end Converged

/-- The reported `f` is the value of the function at the returned point. -/
theorem minimize_f (fg : X → ℝ × X) (x0 : X) (method : Method ℝ) (cfg : Config ℝ) :
    (minimize fg x0 method cfg).f = (fg (minimize fg x0 method cfg).x).1 :=
    Spec.Optim.minimize_f fg x0 method cfg

/-- With `backtracking` or `strongWolfe`, the function value never increases along the iterates of
`SciLean.Optim.minimize`, and the returned point is the last one. -/
-- Proof: every accepted step satisfies the Armijo condition with `φ' 0 < 0`.
theorem minimize_antitone (fg : X → ℝ × X) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → X, xs 0 = x0 ∧
      (∀ k < (minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimize fg x0 method cfg).x = xs (minimize fg x0 method cfg).iterations :=
    Spec.Optim.minimize_antitone fg x0 method cfg hls

/-- Gradient descent with a fixed step computes the textbook recurrence: with all tolerances off,
the result is $x ↦ x - α ∇f(x)$ applied `cfg.maxIter` times to `x0`, where `(fg x).2` is $∇f(x)$. -/
theorem minimize_gradientDescent_fixed_eq (fg : X → ℝ × X) (x0 : X) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (minimize fg x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (fun x => x - α • (fg x).2) cfg.maxIter x0 :=
    Spec.Optim.minimize_gradientDescent_fixed_eq fg x0 α cfg hg hf hx

end Minimize

end Lawful

/-- If `SciLean.Optim.minimizeBFGS` reports `.converged` with the `ftol` and `xtol` tests off, the
gradient at the returned point is at most `cfg.gtol`. -/
theorem minimizeBFGS_converged (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (ls : LineSearch ℝ) (cfg : Config ℝ)
    (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimizeBFGS (fun x => (f x, gradient f x)) x0 ls cfg).status = .converged) :
    ‖gradient f (minimizeBFGS (fun x => (f x, gradient f x)) x0 ls cfg).x‖ ≤ cfg.gtol :=
    Spec.Optim.minimizeBFGS_converged f x0 ls cfg hf hx h

/-- The reported `f` is the value of the function at the point `SciLean.Optim.minimizeBFGS`
returns. -/
theorem minimizeBFGS_f (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) :
    (minimizeBFGS fg x0 ls cfg).f = (fg (minimizeBFGS fg x0 ls cfg).x).1 :=
    Spec.Optim.minimizeBFGS_f fg x0 ls cfg

/-- With `backtracking` or `strongWolfe`, the function value never increases along the iterates of
`SciLean.Optim.minimizeBFGS`, and the returned point is the last one. -/
-- Proof: every accepted step satisfies the Armijo condition with `φ' 0 < 0`.
theorem minimizeBFGS_antitone (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) (hls : ls.Armijo) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (minimizeBFGS fg x0 ls cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimizeBFGS fg x0 ls cfg).x = xs (minimizeBFGS fg x0 ls cfg).iterations :=
    Spec.Optim.minimizeBFGS_antitone fg x0 ls cfg hls

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]

/-- The `O(1/k)` convergence rate of gradient descent on a convex function: after `k` steps of
$x ↦ x - α g(x)$, $f(x_k) - f(z) ≤ ‖x_0 - z‖_2^2 / (2 α k)$ for any minimizer `z`.

The function `f` must be convex, its gradient `g` must be `L`-Lipschitz in $‖·‖_2$, and the step
must satisfy $0 < α ≤ 1/L$. `hg` says that `g` is the gradient for `Inner ℝ X`: the derivative of
`f` along every line $t ↦ x + t v$ at $0$ is `⟪g x, v⟫`. -/
-- Proof: descent lemma `f y ≤ f x + ⟪g x, y - x⟫ + L/2 ‖y - x‖²`, convexity, telescoping
-- (Nesterov, Theorem 2.1.14), on `WithLp 2 X`.
theorem gdStep_rate [RNorm X ℝ] [LawfulRNormInner ℝ X] (f : X → ℝ) (g : X → X)
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
    (hL : ∀ x y, ‖g x - g y‖₂ ≤ L * ‖x - y‖₂) (α : ℝ) (hα₀ : 0 < α)
    (hα : α ≤ 1 / L) (z : X) (hz : ∀ x, f z ≤ f x) (x0 : X) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (fun x => x - α • g x) k x0) - f z ≤ ‖x0 - z‖₂² / (2 * α * k) :=
    Spec.Optim.gdStep_rate f g hg hconv L hL α hα₀ hα z hz x0 k hk

end Krylov

-- `αs` is existential and unused in the statement; the term proof does not mention it.
set_option linter.unusedVariables false in
/-- With an invertible Hessian everywhere and `.fixed 1`, every step of
`SciLean.Optim.minimizeNewton` solves the Newton system $∇^2f(x) (x' - x) = -∇f(x)$. -/
-- Proof: unfold the loop; the LU solve satisfies `A *ᵥ (solve A b) = b` for invertible `A`.
theorem minimizeNewton_step [Fintype I] [DecidableEq I] (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I])
    (cfg : Config ℝ) (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fgh x).2.2)) :
    ∃ xs : ℕ → ℝ^[I], ∃ αs : ℕ → ℝ, xs 0 = x0 ∧
      (∀ k < (minimizeNewton fgh x0 (.fixed 1) cfg).iterations,
        (fgh (xs k)).2.2 *ᵥ (xs (k + 1) - xs k) = -(fgh (xs k)).2.1) ∧
      (minimizeNewton fgh x0 (.fixed 1) cfg).x = xs (minimizeNewton fgh x0 (.fixed 1)
        cfg).iterations :=
    Spec.Optim.minimizeNewton_step fgh x0 cfg fun x =>
      (Spec.LinearAlgebra.isUnit_submatrix_fromFin_iff _).2 (hinv x)

/-- If `f` has a single minimum `z` on $[a, b]$ (strictly unimodal), `SciLean.Optim.goldenSection`
returns a point within `(b - a) / φ ^ iterations` of it. -/
-- Proof: bracket invariant of the golden-section step.
theorem goldenSection_error_le (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ) :
    |(goldenSection f a b xtol rtol maxIter).x - z| ≤
      (b - a) / ((1 + Real.sqrt 5) / 2) ^ (goldenSection f a b xtol rtol maxIter).iterations :=
    Spec.Optim.goldenSection_error_le f a b z hab hu xtol rtol maxIter

/-- If `f` has a single minimum `z` on $[a, b]$ (strictly unimodal) and `SciLean.Optim.minimize1D`
reports `.converged`, the returned `x` is within `xtol + rtol * |x|` of `z`. -/
-- Proof: Brent's method maintains a bracket containing the minimizer of a unimodal function; the
-- stopping test bounds its width.
theorem minimize1D_converged (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ)
    (h : (minimize1D f a b xtol rtol maxIter).status = .converged) :
    |(minimize1D f a b xtol rtol maxIter).x - z| ≤
      xtol + rtol * |(minimize1D f a b xtol rtol maxIter).x| :=
    Spec.Optim.minimize1D_converged f a b z hab hu xtol rtol maxIter h

end SciLean.Optim
