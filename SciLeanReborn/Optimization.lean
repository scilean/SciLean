module

public import SciLeanReborn.Basic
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

/-- Step-length selection along a descent direction `d`, on `φ α = f (x + α • d)`. -/
inductive LineSearch (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Constant step `α`. With `gradientDescent` this is plain gradient descent `x - α • ∇f x`. -/
  | fixed (α : R)
  /-- Backtracking from `α = 1`, shrinking by `ρ` until the Armijo condition
  `φ α ≤ φ 0 + c₁ α φ' 0` holds. -/
  | backtracking (c₁ : R := 1e-4) (ρ : R := 0.5)
  /-- Strong Wolfe conditions (Armijo and `|φ' α| ≤ c₂ |φ' 0|`), bracketing and zoom
  (Nocedal–Wright, Algorithms 3.5 and 3.6). Required by `bfgs`/`lbfgs` for positive curvature. -/
  | strongWolfe (c₁ : R := 1e-4) (c₂ : R := 0.9)

/-- First-order methods for `minimize`. -/
inductive Method (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Steepest descent. -/
  | gradientDescent (ls : LineSearch R := .backtracking)
  /-- BFGS with a dense inverse-Hessian approximation (`O(n²)` memory). -/
  | bfgs (ls : LineSearch R := .strongWolfe)
  /-- Limited-memory BFGS keeping the last `memory` pairs (two-loop recursion). -/
  | lbfgs (memory : ℕ := 10) (ls : LineSearch R := .strongWolfe)

namespace LineSearch

/-- Whether every step the line search accepts satisfies the Armijo (sufficient decrease)
condition: true for `backtracking` and `strongWolfe`, false for `fixed`. -/
def Armijo : LineSearch R → Prop
  | .fixed _ => False
  | .backtracking _ _ | .strongWolfe _ _ => True

end LineSearch

namespace Method

/-- The line search a method uses. -/
def lineSearch : Method R → LineSearch R
  | .gradientDescent ls | .bfgs ls | .lbfgs _ ls => ls

end Method

/-- Stopping tests and the iteration limit. `converged` is reported when `‖∇f x‖ ≤ gtol`, or
when a step changes `f` by at most `ftol * (1 + |f x|)`, or moves `x` by at most
`xtol * (1 + ‖x‖)`; a tolerance of `0` disables that test. -/
structure Config (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Gradient norm tolerance (Euclidean norm). -/
  gtol : R := 1e-8
  /-- Relative tolerance on the change of `f` between iterations. -/
  ftol : R := 0
  /-- Relative tolerance on the change of `x` between iterations. -/
  xtol : R := 0
  /-- Maximum number of iterations. -/
  maxIter : ℕ := 1000

/-- Why a minimizer stopped. -/
inductive Status where
  /-- One of the stopping tests passed. -/
  | converged
  /-- `maxIter` iterations without passing a stopping test. -/
  | maxIter
  /-- The line search found no acceptable step (the direction was not a descent direction, or
  `f` is not bounded below along it). -/
  | lineSearchFailed
  /-- The Newton system was singular. -/
  | singular
  deriving Repr, DecidableEq, Inhabited

/-- The result of a minimizer. `X` is `R^[I]` or `R`. -/
structure Result (R X : Type) where
  /-- The minimizer found (or the last iterate). -/
  x : X
  /-- `f x`. -/
  f : R
  /-- Why the method stopped. -/
  status : Status
  /-- Number of iterations. -/
  iterations : ℕ
  /-- Number of evaluations of `f` (with its derivatives, when the method uses them). -/
  evals : ℕ

/-- Whether the method reports success. -/
def Result.converged {R X : Type} (r : Result R X) : Bool := r.status = .converged

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Minimize `f` from `x0` with a first-order method. `fg x = (f x, ∇f x)`. -/
def minimize (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R (R^[I]) := by
  sorry

/-- Newton's method with a line search. `fgh x = (f x, ∇f x, ∇²f x)`; each step solves
`∇²f x *ᵥ d = -∇f x` by LU (Cholesky when positive definite later). If `d` is not a descent
direction the step falls back to `-∇f x`. -/
def minimizeNewton (fgh : R^[I] → R × R^[I] × R^[I, I]) (x0 : R^[I])
    (ls : LineSearch R := .backtracking) (cfg : Config R := {}) : Result R (R^[I]) := by
  sorry

/-- Nelder–Mead simplex method (derivative-free). The initial simplex has `x0` as a vertex and
edges `step` along each coordinate. Stops when the simplex diameter is `≤ cfg.xtol` and the
spread of values `≤ cfg.ftol`; `cfg.gtol` is unused. -/
def nelderMead (f : R^[I] → R) (x0 : R^[I]) (step : R := 0.1) (cfg : Config R := {}) :
    Result R (R^[I]) := by
  sorry

/-- Minimize `f : R → R` on `[a, b]` by Brent's method (golden section with parabolic
interpolation; MATLAB's `fminbnd`). Stops when the bracket has width `≤ xtol + rtol * |x|`. -/
def minimize1D (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8) (maxIter : ℕ := 500) :
    Result R R := by
  sorry

/-- Golden-section search on `[a, b]`; every iteration shrinks the bracket by `1/φ`. -/
def goldenSection (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8)
    (maxIter : ℕ := 500) : Result R R := by
  sorry

/-! ## Specification

All statements are at `R := ℝ`. `gradient` is Mathlib's; `ℝ^[I]` is a real inner product space. -/

/-- One step of gradient descent with a constant step. -/
noncomputable def gdStep (f : ℝ^[I] → ℝ) (α : ℝ) (x : ℝ^[I]) : ℝ^[I] := x - α • gradient f x

/-- A converged `minimize` with the `f`/`x` tests off has a small gradient. Proof: the stopping
test. -/
theorem minimize_converged (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimize (fun x => (f x, gradient f x)) x0 method cfg).status = .converged) :
    ‖gradient f (minimize (fun x => (f x, gradient f x)) x0 method cfg).x‖ ≤ cfg.gtol := by
  sorry

/-- `f` is reported at the returned point. Proof: by definition. -/
theorem minimize_f (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) :
    (minimize fg x0 method cfg).f = (fg (minimize fg x0 method cfg).x).1 := by
  sorry

/-- With an Armijo line search (`backtracking`, `strongWolfe`), `f` decreases monotonically
along the iterates, whatever the method, and the returned point is the last iterate. Proof:
every accepted step satisfies the Armijo condition with `φ' 0 < 0`. -/
theorem minimize_antitone (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimize fg x0 method cfg).x = xs (minimize fg x0 method cfg).iterations := by
  sorry

/-- Plain gradient descent computes the textbook recurrence: with the tolerances off, the result
after `maxIter` iterations is `gdStep^[maxIter] x0`. Proof: unfold the loop. -/
theorem minimize_gradientDescent_fixed_eq (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (minimize (fun x => (f x, gradient f x)) x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (gdStep f α) cfg.maxIter x0 := by
  sorry

/-- Sublinear rate of gradient descent on a convex `L`-smooth function with step `α ≤ 1/L`:
`f (xₖ) - f z ≤ ‖x₀ - z‖² / (2 α k)` for any minimizer `z`.
Proof: descent lemma `f y ≤ f x + ⟪∇f x, y - x⟫ + L/2 ‖y - x‖²`, convexity, telescoping
(Nesterov, Theorem 2.1.14). -/
theorem gdStep_rate (f : ℝ^[I] → ℝ) (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (L : NNReal) (hL : LipschitzWith L (gradient f)) (α : ℝ) (hα₀ : 0 < α) (hα : α ≤ 1 / L)
    (z : ℝ^[I]) (hz : ∀ x, f z ≤ f x) (x0 : ℝ^[I]) (k : ℕ) (hk : 0 < k) :
    f (Nat.iterate (gdStep f α) k x0) - f z ≤ ‖x0 - z‖ ^ 2 / (2 * α * k) := by
  sorry

/-- The Newton direction solves the Newton system. Proof: unfold the loop; the LU solve satisfies
`A *ᵥ (solve A b) = b` for invertible `A`. -/
theorem minimizeNewton_step (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I])
    (cfg : Config ℝ) (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fgh x).2.2)) :
    ∃ xs : ℕ → ℝ^[I], ∃ αs : ℕ → ℝ, xs 0 = x0 ∧
      (∀ k < (minimizeNewton fgh x0 (.fixed 1) cfg).iterations,
        (fgh (xs k)).2.2 *ᵥ (xs (k + 1) - xs k) = -(fgh (xs k)).2.1) ∧
      (minimizeNewton fgh x0 (.fixed 1) cfg).x = xs (minimizeNewton fgh x0 (.fixed 1) cfg).iterations := by
  sorry

/-- Strict unimodality on `[a, b]` with minimizer `z`. -/
def StrictUnimodalOn (f : ℝ → ℝ) (a b z : ℝ) : Prop :=
  z ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a z) ∧ StrictMonoOn f (Set.Icc z b)

/-- Golden-section search on a strictly unimodal function: the minimizer stays in the bracket,
which shrinks by `1/φ` per iteration, so the result is within
`(b - a) / φ ^ iterations` of the minimizer. Proof: bracket invariant of the golden-section
step. -/
theorem goldenSection_error_le (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ) :
    |(goldenSection f a b xtol rtol maxIter).x - z| ≤
      (b - a) / ((1 + Real.sqrt 5) / 2) ^ (goldenSection f a b xtol rtol maxIter).iterations := by
  sorry

/-- A converged `minimize1D` on a strictly unimodal function is within the tolerance of the
minimizer. Proof: Brent's method maintains a bracket containing the minimizer of a unimodal
function; the stopping test bounds its width. -/
theorem minimize1D_converged (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ)
    (h : (minimize1D f a b xtol rtol maxIter).status = .converged) :
    |(minimize1D f a b xtol rtol maxIter).x - z| ≤
      xtol + rtol * |(minimize1D f a b xtol rtol maxIter).x| := by
  sorry

end SciLeanReborn.Optim
