module

public import SciLeanReborn.Basic

/-!
# Optimization: shared types

`LineSearch`, `Method`, `Config`, `Status` and `Result`, imported by the `Impl` and `Spec`
modules and re-exported by `SciLeanReborn.Optimization`.
-/

@[expose] public section

namespace SciLeanReborn.Optim

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- Step-length selection along a descent direction `d`, on `φ α = f (x + α • d)`. -/
inductive LineSearch (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Constant step `α`. With `gradientDescent` this is plain gradient descent `x - α • ∇f x`. -/
  | fixed (α : R)
  /-- Backtracking from `α = 1`, shrinking by `ρ` until the Armijo condition
  `φ α ≤ φ 0 + c₁ α φ' 0` holds. -/
  | backtracking (c₁ : R := 1e-4) (ρ : R := 0.5)
  /-- Strong Wolfe conditions (Armijo and `|φ' α| ≤ c₂ |φ' 0|`), bracketing and zoom
  (Nocedal–Wright, Algorithms 3.5 and 3.6). Required by `minimizeBFGS` and `lbfgs` for positive curvature. -/
  | strongWolfe (c₁ : R := 1e-4) (c₂ : R := 0.9)

/-- First-order methods for `minimize`. BFGS, which keeps a dense inverse-Hessian approximation
and needs the components of the point, is not a `Method`: it is the entry point `minimizeBFGS`. -/
inductive Method (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Steepest descent. -/
  | gradientDescent (ls : LineSearch R := .backtracking)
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
  | .gradientDescent ls | .lbfgs _ ls => ls

end Method

/-- Stopping tests and the iteration limit. `converged` is reported when `‖∇f x‖ ≤ gtol`, or
when a step changes `f` by at most `ftol * (1 + |f x|)`, or moves `x` by at most
`xtol * (1 + ‖x‖)`; a tolerance of `0` disables that test. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Gradient norm tolerance (the `rnorm` of the point space, the Euclidean norm at `R^[I]`). -/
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

/-- The result of a minimizer. `X` is the space of the points: a general vector space for
`minimize`, `R^[I]` for `minimizeBFGS`, `minimizeNewton` and `nelderMead`, `R` for `minimize1D`. -/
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

end SciLeanReborn.Optim
