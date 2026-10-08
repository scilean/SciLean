module

public import SciLeanReborn.Basic
public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Impl.Minimize
public import SciLeanReborn.Optimization.Impl.Newton
public import SciLeanReborn.Optimization.Impl.NelderMead
public import SciLeanReborn.Optimization.Impl.Scalar
public import SciLeanReborn.Optimization.Theory.GradientDescent
public import SciLeanReborn.Optimization.Theory.Unimodal
public import SciLeanReborn.Optimization.Spec.Defs
public import SciLeanReborn.Optimization.Spec.Minimize
public import SciLeanReborn.Optimization.Spec.Newton
public import SciLeanReborn.Optimization.Spec.Scalar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Optimization

Unconstrained minimization of `f : R^[I] → R`, and of `f : R → R` on an interval.

* `minimize fg x0 method` for first-order methods (`gradientDescent`, `bfgs`, `lbfgs`), where
  `fg x = (f x, ∇f x)` returns the value and the gradient together (what reverse-mode AD
  produces). The line search is a parameter of the method.
* `minimizeNewton fgh x0` additionally takes the Hessian.
* `nelderMead f x0` is derivative-free.
* `minimize1D f a b` (Brent's `fminbnd`) and `goldenSection f a b` for one variable.

Constraints, least squares and stochastic methods are not part of this proposal.
-/

@[expose] public section

namespace SciLeanReborn.Optim

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Minimize `f` from `x0` with a first-order method. `fg x = (f x, ∇f x)`. -/
def minimize (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R (R^[I]) := Impl.Optim.minimize fg x0 method cfg

/-- Newton's method with a line search. `fgh x = (f x, ∇f x, ∇²f x)`; each step solves
`∇²f x *ᵥ d = -∇f x` by LU (Cholesky when positive definite later). If `d` is not a descent
direction the step falls back to `-∇f x` (with `backtracking` or `strongWolfe`; with `fixed α`
the step is always `x + α • d`). -/
def minimizeNewton (fgh : R^[I] → R × R^[I] × R^[I, I]) (x0 : R^[I])
    (ls : LineSearch R := .backtracking) (cfg : Config R := {}) :
    Result R (R^[I]) := Impl.Optim.minimizeNewton fgh x0 ls cfg

/-- Nelder–Mead simplex method (derivative-free). The initial simplex has `x0` as a vertex and
edges `step` along each coordinate. Stops when the simplex diameter (max norm) is `≤ cfg.xtol`
and the spread of values (largest minus smallest) is `≤ cfg.ftol`; `cfg.gtol` is unused. The
default tolerances are SciPy's `xatol = fatol = 1e-4`. -/
def nelderMead (f : R^[I] → R) (x0 : R^[I]) (step : R := 0.1)
    (cfg : Config R := { xtol := 1e-4, ftol := 1e-4 }) :
    Result R (R^[I]) := Impl.Optim.nelderMead f x0 step cfg

/-- Minimize `f : R → R` on `[a, b]` by Brent's method (golden section with parabolic
interpolation; MATLAB's `fminbnd`). Stops when the bracket has width `≤ xtol + rtol * |x|`. -/
def minimize1D (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8) (maxIter : ℕ := 500) :
    Result R R := Impl.Optim.minimize1D f a b xtol rtol maxIter

/-- Golden-section search on `[a, b]`; every iteration shrinks the bracket by `1/φ`. -/
def goldenSection (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8)
    (maxIter : ℕ := 500) : Result R R := Impl.Optim.goldenSection f a b xtol rtol maxIter

/-! ## Specification

All statements are at `R := ℝ`. `gradient` is Mathlib's; `ℝ^[I]` is a real inner product space. -/

/-- A converged `minimize` with the `f`/`x` tests off has a small gradient. Proof: the stopping
test. -/
theorem minimize_converged (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimize (fun x => (f x, gradient f x)) x0 method cfg).status = .converged) :
    ‖gradient f (minimize (fun x => (f x, gradient f x)) x0 method cfg).x‖ ≤ cfg.gtol :=
    Spec.Optim.minimize_converged f x0 method cfg hf hx h

/-- `f` is reported at the returned point. Proof: by definition. -/
theorem minimize_f (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) :
    (minimize fg x0 method cfg).f = (fg (minimize fg x0 method cfg).x).1 :=
    Spec.Optim.minimize_f fg x0 method cfg

/-- With an Armijo line search (`backtracking`, `strongWolfe`), `f` decreases monotonically
along the iterates, whatever the method, and the returned point is the last iterate. Proof:
every accepted step satisfies the Armijo condition with `φ' 0 < 0`. -/
theorem minimize_antitone (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimize fg x0 method cfg).x = xs (minimize fg x0 method cfg).iterations :=
    Spec.Optim.minimize_antitone fg x0 method cfg hls

/-- Plain gradient descent computes the textbook recurrence: with the tolerances off, the result
after `maxIter` iterations is `gdStep^[maxIter] x0`. Proof: unfold the loop. -/
theorem minimize_gradientDescent_fixed_eq (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (minimize (fun x => (f x, gradient f x)) x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (gdStep f α) cfg.maxIter x0 :=
    Spec.Optim.minimize_gradientDescent_fixed_eq f x0 α cfg hg hf hx

/-- Sublinear rate of gradient descent on a convex `L`-smooth function with step `α ≤ 1/L`:
`f (xₖ) - f z ≤ ‖x₀ - z‖² / (2 α k)` for any minimizer `z`.
Proof: descent lemma `f y ≤ f x + ⟪∇f x, y - x⟫ + L/2 ‖y - x‖²`, convexity, telescoping
(Nesterov, Theorem 2.1.14). -/
theorem gdStep_rate (f : ℝ^[I] → ℝ) (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (L : NNReal) (hL : LipschitzWith L (gradient f)) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L)
    (z : ℝ^[I]) (hz : ∀ x, f z ≤ f x) (x0 : ℝ^[I]) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (gdStep f α) k x0) - f z ≤ ‖x0 - z‖ ^ 2 / (2 * α * k) :=
    Theory.Optim.gdStep_rate f hconv hdiff L hL α hα₀ hα z hz x0 k hk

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
