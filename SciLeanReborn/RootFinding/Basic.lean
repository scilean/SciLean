module

public import SciLeanReborn.Basic

/-!
# Root finding: configuration and results

The option and result types shared by the root finders of `SciLeanReborn.RootFinding`, its
`Impl` and its `Spec`: `Config`, `Status`, `Result`.
-/

@[expose] public section

namespace SciLeanReborn.Roots

open NumLean

/-- Stopping tolerances and the iteration limit. The step/bracket test is
`|Δx| ≤ xtol + rtol * |x|`; the residual test `|f x| ≤ ftol` is used by the open methods and by
`newtonSystem` (with the Euclidean norm) and is ignored by the bracketing methods, so that their
bracket guarantee holds unconditionally. -/
structure Config (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Absolute tolerance on the root. -/
  xtol : R := 0
  /-- Relative tolerance on the root. -/
  rtol : R := 1e-12
  /-- Residual tolerance for the open methods and for systems. -/
  ftol : R := 0
  /-- Maximum number of iterations. -/
  maxIter : ℕ := 100

/-- Why a root finder stopped. -/
inductive Status where
  /-- The stopping test passed. -/
  | converged
  /-- `maxIter` iterations without passing the stopping test. -/
  | maxIter
  /-- The bracket is invalid: `f a * f b > 0`. -/
  | noBracket
  /-- A Newton or secant step hit a zero derivative (or a singular Jacobian). -/
  | singular
  deriving Repr, DecidableEq, Inhabited

/-- The result of a root finder: the point, the residual there, why it stopped, and how much
work it did. `X` is `R` for scalar equations and `R^[I]` for systems. -/
structure Result (X : Type) where
  /-- The computed root (or the last iterate). -/
  x : X
  /-- `f x`, the residual at `x`. -/
  fx : X
  /-- Why the method stopped. -/
  status : Status
  /-- Number of iterations taken. -/
  iterations : ℕ
  /-- Number of evaluations of `f` (and of the derivative, for the methods that use one). -/
  evals : ℕ

/-- Whether the method reports success. -/
def Result.converged {X : Type} (r : Result X) : Bool := r.status = .converged

end SciLeanReborn.Roots
