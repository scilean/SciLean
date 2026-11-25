module

public import SciLean.Basic

/-!
# Root finding: options and results

The options of the root finders (`Roots.Config`) and what they return (`Roots.Result`,
`Roots.Status`).
-/

@[expose] public section

namespace SciLean.Roots

open NumLean

/-- When a root finder stops. Used by `SciLean.Roots.findZero`, `SciLean.Roots.brent`,
`SciLean.Roots.bisection`, `SciLean.Roots.secant`, `SciLean.Roots.newton`,
`SciLean.Roots.fixedPoint`, `SciLean.Roots.whittaker`, `SciLean.Roots.chord` and
`SciLean.Roots.newtonSystem`. There are two tests, measured with the absolute value, or the
Euclidean norm for `SciLean.Roots.newtonSystem`:

* **Size test:** the bracket, or for the methods with starting points the last step, is no larger
  than `xtol` plus `rtol` times the size of the point.
* **Residual test:** the function value at the point is no larger than `ftol`, or for
  `SciLean.Roots.fixedPoint` the residual $|g(x) - x|$. Only the methods with starting points use
  it. The bracketing methods ignore it, so that a converged result comes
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
  /-- The function was `NaN` at the returned point, or for a bracketing method at an end of the
  bracket or inside it. No root is claimed there. Reported by the bracketing methods,
  `SciLean.Roots.fixedPoint` and `SciLean.Roots.whittaker`. -/
  | nonFinite
  /-- Methods with starting points only: no step could be computed, because the derivative is zero
  or too small, the last two values of `SciLean.Roots.secant` coincide, the value of
  `SciLean.Roots.chord` equals the one at its fixed point, the slope of `SciLean.Roots.whittaker`
  is zero, the Jacobian is singular up to rounding, or a value used in the step is `NaN`. -/
  | singular
  deriving Repr, DecidableEq, Inhabited

/-- What a root finder returns. Check `status` before using the point. `X` is the type of the
points: `R` for one variable and `R^[I]` for `SciLean.Roots.newtonSystem`. -/
structure Result (X : Type) where
  /-- The point found: the root if `status` says so, otherwise the last point the method reached. -/
  x : X
  /-- The residual at `Roots.Result.x`: the function value, or $g(x) - x$ for
  `SciLean.Roots.fixedPoint`. -/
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

end SciLean.Roots
