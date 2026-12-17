/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic

/-!
# Optimization: options and results

The options of the minimizers (`Method`, `LineSearch`, `Config`) and what they return (`Result`,
`Status`).
-/

@[expose] public section

namespace SciLean.Optim

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- How far to move along a search direction $d$. Each option picks a step $α$ by looking at
$φ(α) = f(x + α d)$. -/
inductive LineSearch (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Always takes the step `α`, without any test, so the function value can increase. With
  `gradientDescent` this is plain gradient descent, $x - α ∇f(x)$. -/
  | fixed (α : R)
  /-- Tries the steps $1, ρ, ρ^2, …$ until one decreases the function enough:
  $φ(α) ≤ φ(0) + c_1 α φ'(0)$ and $φ(α) ≤ φ(0)$ (the Armijo condition). It fails after 1000 trials.

  * `c₁`: how much decrease is enough; smaller accepts more easily.
  * `ρ`: the factor that shrinks the step on each trial. -/
  | backtracking (c₁ : R := 1e-4) (ρ : R := 0.5)
  /-- Looks for a step that satisfies the Armijo condition and also flattens the slope:
  $|φ'(α)| ≤ c_2 |φ'(0)|$ (the strong Wolfe conditions; Nocedal–Wright, Algorithms 3.5 and 3.6). It
  fails after at most 60 trials, and tries no step above 65536. Recommended for
  `SciLean.Optim.minimizeBFGS` and `lbfgs`, whose updates need the positive curvature it provides.

  * `c₁`: how much decrease is enough, as in `backtracking`.
  * `c₂`: how much the slope must flatten; smaller is stricter. -/
  | strongWolfe (c₁ : R := 1e-4) (c₂ : R := 0.9)

/-- The method `SciLean.Optim.minimize` uses to choose its search direction. -/
inductive Method (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Steepest descent: moves along $-∇f(x)$. Simple, but often slow on badly scaled problems.

  * `ls`: the line search. -/
  | gradientDescent (ls : LineSearch R := .backtracking)
  /-- Limited-memory BFGS: approximates the curvature of the function from recent steps. A good
  default.

  * `memory`: how many recent steps to keep; `0` gives steepest descent.
  * `ls`: the line search. -/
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
  | .gradientDescent ls | .lbfgs _ ls => ls

end Method

/-- When a minimizer stops. Used by `SciLean.Optim.minimize`, `SciLean.Optim.minimizeBFGS` and
`SciLean.Optim.minimizeNewton` as described on each field: the gradient test runs at every point,
and the other two after every accepted step. A tolerance of `0` or less turns its test off.
`SciLean.Optim.nelderMead` reads `xtol` and `ftol` differently (see its docstring).
`SciLean.Optim.minimize1D` and `SciLean.Optim.goldenSection` take their tolerances directly. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Stop when the gradient norm is at most `gtol`. The norm is `‖·‖₂` of the point type, which is
  the Euclidean norm at `R^[I]`. -/
  gtol : R := 1e-8
  /-- Stop when a step changes the function value by at most `ftol` times $1 + |f'|$, where $f'$ is
  the new value. Off by default. -/
  ftol : R := 0
  /-- Stop when a step moves the point by at most `xtol` times $1 + ‖x'‖$, where $x'$ is the new
  point and the norm is `‖·‖₂`. Off by default. -/
  xtol : R := 0
  /-- The iteration limit: the most steps to accept before stopping with `Status.maxIter`. -/
  maxIter : ℕ := 1000

/-- Why a minimizer stopped. -/
inductive Status where
  /-- A stopping test passed. This does not prove `Result.x` is a minimum: the gradient test also
  passes at a saddle point. -/
  | converged
  /-- The iteration limit was reached without passing a stopping test. -/
  | maxIter
  /-- The line search found no acceptable step. Either the direction does not descend (its slope is
  not negative, as with a wrong gradient, or a zero gradient with `gtol` off), or the trials ran out
  without passing the tests. `LineSearch.strongWolfe` also fails on a function not bounded below
  along the direction, where `LineSearch.backtracking` keeps accepting steps instead. With `gtol`
  off or very small, a run that has reached the minimum can end here through rounding, so `Result.x`
  may still be good. It cannot happen with `LineSearch.fixed`. -/
  | lineSearchFailed
  /-- `SciLean.Optim.minimizeNewton` only: the Hessian at the current point could not be factored,
  because a pivot was zero up to rounding. A nearly singular Hessian above that level is not
  detected. -/
  | singular
  deriving Repr, DecidableEq, Inhabited

/-- What a minimizer returns. Check `status` before using `x`. `X` is the type of the points. -/
structure Result (R X : Type) where
  /-- The point found: the last accepted point, or for the derivative-free and one-variable methods
  the best one. -/
  x : X
  /-- The value of the function at `x`. -/
  f : R
  /-- Why the method stopped. -/
  status : Status
  /-- The number of iterations; for the line-search methods, the number of accepted steps. -/
  iterations : ℕ
  /-- The number of calls to the function you passed, including rejected line-search trials. -/
  evals : ℕ

/-- Whether `status` is `Status.converged`. -/
def Result.converged {R X : Type} (r : Result R X) : Bool := r.status = .converged

end SciLean.Optim
