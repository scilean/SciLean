module

public import SciLean.Basic

/-!
# Root finding: options and results

The options of the root finders (`Roots.Config`) and what they return (`Roots.Result`,
`Roots.Status`). The namespace `NewtonKrylov` has the same three types for
`SciLean.Roots.newtonKrylov`.
-/

@[expose] public section

namespace SciLean.Roots

open NumLean

/-- When a root finder stops. Used by `SciLean.Roots.findZero`, `SciLean.Roots.brent`,
`SciLean.Roots.bisection`, `SciLean.Roots.secant`, `SciLean.Roots.newton` and
`SciLean.Roots.newtonSystem`. There are two tests, measured with the absolute value, or the
Euclidean norm for `SciLean.Roots.newtonSystem`:

* **Size test:** the bracket, or for the methods with starting points the last step, is no larger
  than `xtol` plus `rtol` times the size of the point.
* **Residual test:** the function value at the point is no larger than `ftol`. Only the methods
  with starting points use it. The bracketing methods ignore it, so that a converged result comes
  with a small bracket, or for `SciLean.Roots.brent` with a value that is exactly zero.

The default `xtol = 0` makes the size test purely relative, and that test does not pass at a root
at `0`. A run converging there ends with `Roots.Status.maxIter`, unless it lands exactly on zero
and stops on that, which `SciLean.Roots.bisection` does not do. If a root may be at or very near
`0`, set `xtol`, or for the methods with starting points `ftol`.

With `xtol = 0` and `rtol = 0` the methods with starting points switch the size test off.
`SciLean.Roots.bisection` then normally runs until `Roots.Status.maxIter`, and
`SciLean.Roots.brent` runs until it lands on an exact zero, which is common at `Float`, or until
`Roots.Status.maxIter`. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The absolute part of the size test. -/
  xtol : R := 0
  /-- The relative part of the size test, a multiple of the size of the point. -/
  rtol : R := 1e-12
  /-- The bound of the residual test. The default `0` passes only on an exact zero. The bracketing
  methods ignore it. -/
  ftol : R := 0
  /-- The iteration limit: the most halvings for `SciLean.Roots.bisection`, or the most steps
  otherwise, before stopping with `Roots.Status.maxIter`. -/
  maxIter : ℕ := 100

/-- Why a root finder stopped. Check it before using the point. -/
inductive Status where
  /-- A stopping test passed. For a method with starting points this does not prove a small
  residual, because the step test may be the one that passed. For a bracketing method it does not
  prove a root unless the function is continuous and free of `NaN` on the bracket. -/
  | converged
  /-- The iteration limit was reached without passing a stopping test. The method may have diverged,
  or the tolerance may be out of reach, as with a root at `0` and a purely relative test. -/
  | maxIter
  /-- Bracketing methods only: the values at the two ends have the same strict sign, tested as
  `f a * f b > 0`. The returned point is the first end, unchanged. The test misses two values so
  small that the product underflows to `0`; such a run goes on and can report
  `Roots.Status.converged` with no root there. -/
  | noBracket
  /-- Bracketing methods only: the function was `NaN` at the returned point, at an end of the
  bracket or inside it. No root is claimed there. -/
  | nonFinite
  /-- Methods with starting points only: no step could be computed, because the derivative is zero
  or too small, the last two values of `SciLean.Roots.secant` coincide, the Jacobian is singular up
  to rounding, or a value used in the step is `NaN`. -/
  | singular
  deriving Repr, DecidableEq, Inhabited

/-- What a root finder returns. Check `status` before using the point. `X` is the type of the
points: `R` for one variable and `R^[I]` for `SciLean.Roots.newtonSystem`. -/
structure Result (X : Type) where
  /-- The point found: the root if `status` says so, otherwise the last point the method reached. -/
  x : X
  /-- The function value at `Roots.Result.x`, the residual. -/
  fx : X
  /-- Why the method stopped. -/
  status : Status
  /-- The number of iterations: halvings for `SciLean.Roots.bisection`, otherwise steps, and for
  `SciLean.Roots.newtonSystem` accepted steps. -/
  iterations : ℕ
  /-- The number of calls to the function you passed, including rejected trials. A call that returns
  the value and the derivative or Jacobian together counts once. -/
  evals : ℕ

/-- Whether `status` is `Roots.Status.converged`. -/
def Result.converged {X : Type} (r : Result X) : Bool := r.status = .converged

namespace NewtonKrylov

/-- The tolerances and limits of `SciLean.Roots.newtonKrylov` and
`SciLean.Roots.newtonKrylovInPlace`, which are not implemented yet. The fields describe what the
solver will do.

The residual test will pass when `‖F x‖ ≤ max ftol (rtol * ‖F x0‖)`. The default tolerances follow
SciPy's `newton_krylov` (`f_tol = 6e-6`, `f_rtol` unset).

The forcing-term and line-search formulas below are written from memory and not yet checked against
Eisenstat and Walker's papers. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The absolute residual tolerance: stop when `‖F x‖ ≤ ftol`. -/
  ftol : R := 6e-6
  /-- The tolerance relative to the initial residual: stop when `‖F x‖ ≤ rtol * ‖F x0‖`. `0` turns
  it off. -/
  rtol : R := 0
  /-- The step tolerance: stop with `NewtonKrylov.Status.converged` when an accepted step moves the
  point by at most `xtol` times $1 + ‖x'‖$, where $x'$ is the new point. `0` turns it off. -/
  xtol : R := 0
  /-- The iteration limit: the most accepted Newton steps. -/
  maxIter : ℕ := 50
  /-- How accurately the first inner solve must solve the Newton equation, between `0` and `1`:
  it stops when its residual is at most `eta0` times the norm of `F x0`. Smaller means more work per
  step. This accuracy factor is called the forcing term in the literature. -/
  eta0 : R := 0.1
  /-- The cap on the accuracy factor of every later inner solve, below `1`. That factor adapts as
  the residual falls, as described on `NewtonKrylov.Config.gamma`. -/
  etaMax : R := 0.9
  /-- The factor $γ$ of the accuracy factor of the next inner solve, $η' = γ (r' / r)^α$, where
  $r$ and $r'$ are the residual norms before and after a step (Eisenstat–Walker, choice 2). The
  solver then applies safeguards against a too small $η'$, and the cap
  `NewtonKrylov.Config.etaMax`. -/
  gamma : R := 0.9
  /-- The exponent $α$ in the formula on `NewtonKrylov.Config.gamma`. -/
  alpha : R := 2
  /-- The restart length of the inner GMRES, as for `SciLean.LinearAlgebra.gmresInPlace`; `0` means
  no restart. Memory grows with it, or with `NewtonKrylov.Config.innerMaxIter` if it is `0`. -/
  restart : ℕ := 20
  /-- The most iterations of one inner GMRES solve, restarts included. It is taken as given: `0`
  makes every inner solve fail with `NewtonKrylov.Status.innerSolveFailed`.
  `NewtonKrylov.Config.ofDim` scales it with the dimension. -/
  innerMaxIter : ℕ := 100
  /-- The most halvings of the step per Newton iteration: the line search tries the lengths
  $1, 1/2, …, 2^{-m}$, where $m$ is this limit. -/
  maxBacktracks : ℕ := 10
  /-- How much decrease the line search asks for: a length $λ$ is accepted when
  $‖F(x + λ s)‖ ≤ (1 - c λ (1 - η)) ‖F(x)‖$, where $c$ is this constant and $η$ is the accuracy
  factor of the inner solve. A trial with a non-finite residual norm is rejected. -/
  decrease : R := 1e-4

section Defaults

variable {R Rs : Type} [RealModelOps R Rs]

/-- The default configuration with `innerMaxIter := 10 * n`, a limit suited to a problem of
dimension `n`. -/
def Config.ofDim (n : ℕ) : Config R :=
  { innerMaxIter := 10 * n }

end Defaults

/-- Why `SciLean.Roots.newtonKrylov` will stop. -/
inductive Status where
  /-- The residual test `‖F x‖ ≤ max ftol (rtol * ‖F x0‖)` passed, or with `xtol > 0` the step
  test. After the step test the residual may still be large. -/
  | converged
  /-- The iteration limit was reached without passing a stopping test. -/
  | maxIter
  /-- No step length gave enough decrease. The result is the last accepted point. -/
  | lineSearchFailed
  /-- The inner solve gave no usable direction: its residual did not drop below `‖F x‖`, or the step
  is zero to working precision. The result is the last accepted point. -/
  | innerSolveFailed
  /-- An accepted step moved the point by at most `machinePrec` times $1 + ‖x'‖$, so the iteration
  cannot progress at this precision, while the residual test has not passed. -/
  | stagnated
  deriving Repr, DecidableEq, Inhabited

/-- What `SciLean.Roots.newtonKrylov` will return. Check `status` before using the point. -/
structure Result (R X : Type) where
  /-- The last accepted point. -/
  x : X
  /-- The residual at `NewtonKrylov.Result.x`. -/
  fx : X
  /-- The norm of the residual, measured with `rnorm`. -/
  residualNorm : R
  /-- Why the solver stopped. -/
  status : Status
  /-- The number of accepted Newton steps. -/
  iterations : ℕ
  /-- The number of evaluations of `F` by the solver itself: one at `x0` and one per line-search
  trial. Those inside a finite-difference Jacobian-vector product are counted by
  `NewtonKrylov.Result.jvps` instead. -/
  evals : ℕ
  /-- The number of Jacobian-vector products, summed over the inner solves. With the
  finite-difference fallback each one costs one evaluation of `F`. -/
  jvps : ℕ
  /-- The total number of inner GMRES iterations. -/
  innerIterations : ℕ
  /-- The total number of rejected line-search trials. -/
  backtracks : ℕ

/-- Whether `status` is `NewtonKrylov.Status.converged`. -/
def Result.converged {R X : Type} (r : Result R X) : Bool := r.status = .converged

end NewtonKrylov

end SciLean.Roots
