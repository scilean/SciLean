module

public import SciLeanReborn.Basic

/-!
# Root finding: configuration and results

The option and result types shared by the root finders of `SciLeanReborn.RootFinding`, its
`Impl` and its `Spec`: `Config`, `Status`, `Result`; and, in the namespace `NewtonKrylov`, those of
the matrix-free Newton–Krylov solver: `NewtonKrylov.Config`, `NewtonKrylov.Status`,
`NewtonKrylov.Result`.
-/

@[expose] public section

namespace SciLeanReborn.Roots

open NumLean

/-- Stopping tolerances and the iteration limit. The step/bracket test is
`|Δx| ≤ xtol + rtol * |x|`; the residual test `|f x| ≤ ftol` is used by the open methods and by
`newtonSystem` (with the Euclidean norm) and is ignored by the bracketing methods, so that their
bracket guarantee holds unconditionally. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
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
work it did. `X` is `R` (scalar equations), `R^[I]` (`newtonSystem`) or a general state
(`newtonKrylov`). -/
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

namespace NewtonKrylov

/-- Tolerances and limits of `newtonKrylov` / `newtonKrylovInPlace` (the algorithm is fixed in the
docstring of `newtonKrylovInPlace`). The residual threshold is
`thr = max ftol (rtol * ‖F x0‖)`; the defaults are SciPy's `newton_krylov` (`f_tol = 6e-6`,
`f_rtol` unset). -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Absolute residual tolerance: stop when `‖F x‖ ≤ ftol`. -/
  ftol : R := 6e-6
  /-- Residual tolerance relative to the initial residual: stop when `‖F x‖ ≤ rtol * ‖F x0‖`.
  `0` disables it. -/
  rtol : R := 0
  /-- Step tolerance: stop (`converged`) when an accepted step has
  `‖x⁺ - x‖ ≤ xtol * (1 + ‖x⁺‖)`. `0` disables it. -/
  xtol : R := 0
  /-- Maximum number of Newton iterations (accepted steps). -/
  maxIter : ℕ := 50
  /-- The forcing term `η₀` of the first inner solve, `0 < η₀ < 1`. -/
  eta0 : R := 0.1
  /-- The cap `ηmax < 1` on every forcing term `ηₖ` (Eisenstat–Walker choice 2). -/
  etaMax : R := 0.9
  /-- The factor `γ` of the choice-2 forcing term `ηₖ₊₁ = γ (‖F xₖ₊₁‖ / ‖F xₖ‖) ^ α`. -/
  gamma : R := 0.9
  /-- The exponent `α` of the choice-2 forcing term. -/
  alpha : R := 2
  /-- The restart length of the inner GMRES (`LinearAlgebra.gmresInPlace`'s `restart`; `0` means
  no restart). -/
  restart : ℕ := 20
  /-- The limit on the iterations of one inner GMRES solve (restarts included), taken as given:
  `0` makes the inner solve fail (`innerSolveFailed`). The former rule `0 ↦ 10 n` is gone (a
  general `X` has no dimension); use `Config.ofDim n` for the former default. -/
  innerMaxIter : ℕ := 100
  /-- The maximum number of backtracking reductions of the line search per Newton iteration (the
  step length is tried at `1, 1/2, …, 2 ^ (-maxBacktracks)`). -/
  maxBacktracks : ℕ := 10
  /-- The sufficient-decrease constant `c` of the line search:
  `‖F (x + λ s)‖ ≤ (1 - c * λ * (1 - ηₖ)) * ‖F x‖`. -/
  decrease : R := 1e-4

section Defaults

variable {R Rs : Type} [RealModelOps R Rs]

/-- The configuration of the former default inner limit at dimension `n`:
`innerMaxIter := 10 * n` (the former rule `innerMaxIter = 0`). -/
def Config.ofDim (n : ℕ) : Config R :=
  { innerMaxIter := 10 * n }

end Defaults

/-- Why `newtonKrylov` stopped. -/
inductive Status where
  /-- The residual test `‖F x‖ ≤ max ftol (rtol * ‖F x0‖)` passed, or the step test
  `‖x⁺ - x‖ ≤ xtol * (1 + ‖x⁺‖)` with `xtol > 0`. -/
  | converged
  /-- `Config.maxIter` Newton iterations without passing a stopping test. -/
  | maxIter
  /-- No step length of the line search gave sufficient decrease; the result is the last
  accepted iterate. -/
  | lineSearchFailed
  /-- The inner solve gave no usable direction: its residual did not drop below `‖F x‖`
  (the model `F x + J s` is not an improvement), or the step is zero to working precision;
  the result is the last accepted iterate. -/
  | innerSolveFailed
  /-- The accepted step moved `x` by at most `machinePrec * (1 + ‖x‖)`, so the iteration cannot
  progress at this precision, while the residual test has not passed. -/
  | stagnated
  deriving Repr, DecidableEq, Inhabited

/-- The result of `newtonKrylov`. -/
structure Result (R X : Type) where
  /-- The last accepted iterate. -/
  x : X
  /-- `F x`, the residual at `x`. -/
  fx : X
  /-- The residual norm `‖F x‖`. -/
  residualNorm : R
  /-- Why the solver stopped. -/
  status : Status
  /-- Number of Newton iterations (accepted steps). -/
  iterations : ℕ
  /-- Number of evaluations of `F` made by the solver itself: the one at `x0` and one per line
  search trial point. The evaluations inside the finite-difference JVP are not counted here
  (there is one per JVP application, see `jvps`). -/
  evals : ℕ
  /-- Number of applications of the Jacobian-vector product `J(x) v` (the `matvecs` of the inner
  GMRES solves, summed). With the finite-difference fallback each costs one evaluation of `F`. -/
  jvps : ℕ
  /-- Total number of inner GMRES iterations. -/
  innerIterations : ℕ
  /-- Total number of backtracking reductions of the line search (rejected trial points). -/
  backtracks : ℕ

/-- Whether the solver reports success. -/
def Result.converged {R X : Type} (r : Result R X) : Bool := r.status = .converged

end NewtonKrylov

end SciLeanReborn.Roots
