/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic

/-!
# Quadrature: rules, options and results

A rule (`Rule`, `CertifiedRule`, `RuleStatus`), the options of the adaptive integrators (`Config`,
`Interval`), and what they return (`Result`, `Status`).
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

/-- A quadrature rule on the reference interval $[-1, 1]$: the sum $∑_i w_i g(x_i)$ approximates the
integral of $g$ over that interval. `SciLean.Quad.Rule.apply` maps it onto any interval.

The functions in `SciLean.Quadrature.Basic` build the usual rules. You can also build your own,
since nothing checks the fields. `n` is the number of nodes. -/
structure Rule (R : Type) (n : ℕ) {Rs : Type} [RealModelOps R Rs] where
  /-- The nodes $x_i$, which should lie in $[-1, 1]$. The rules of this library list them in
  increasing order. -/
  nodes : R^[n]
  /-- The weights $w_i$. They must sum to `2`, the length of the interval, for a constant to be
  integrated exactly. The rules of this library do so up to rounding; a rule you build yourself is
  not checked. -/
  weights : R^[n]

/-- The outcome of the check made by `SciLean.Quad.Rule.gaussLegendre`. -/
inductive RuleStatus where
  /-- The check passed. With $P_n$ the Legendre polynomial and $x_i$ the computed nodes: `0 < δ`;
  $P_n$
  changes sign on every bracket $[x_i - δ, x_i + δ]$, so a root lies within `δ` of each node; the
  brackets are disjoint, increasing and inside $(-1, 1)$; and every weight denominator
  $(1 - x_i^2) P_n'(x_i)^2$ is positive. -/
  | success
  /-- The check failed; the computed rule is still returned. This does not mean the rule is bad: a
  poor choice of `δ` also fails. See `SciLean.Quad.Rule.gaussLegendre`. -/
  | uncertified
  deriving Repr, DecidableEq, Inhabited

/-- A rule together with the outcome of its check. -/
structure CertifiedRule (R : Type) (n : ℕ) {Rs : Type} [RealModelOps R Rs] where
  /-- The computed rule, present whether or not the check passed. -/
  rule : Rule R n
  /-- Whether the check passed. Read this before relying on `rule`. -/
  status : RuleStatus

/-- Tolerances and limits for `SciLean.Quad.integrate` and `SciLean.Quad.integrateOn`. They stop
with `Status.converged` when `errorEstimate ≤ atol + rtol * ‖value‖₂`, so the two tolerances add
up. A negative total can never be met. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The absolute part of the tolerance. The default `0` means the test is purely relative, which
  fails on an integral near zero; set this if the integral may vanish. -/
  atol : R := 0
  /-- The relative part of the tolerance, a fraction of `‖value‖₂`. -/
  rtol : R := 1e-8
  /-- The most subintervals to use before stopping with `Status.maxSubintervals`; each bisection
  adds one. The whole interval is always evaluated first, so `0` behaves like `1`. -/
  maxSubintervals : ℕ := 200
  /-- The size `n` of the pair of rules from `SciLean.Quad.Rule.gaussKronrod`. The default `7` is
  the classical G7K15 pair, at 15 calls of the integrand per subinterval. Other values generally
  cost `3 * n + 1` calls per subinterval. Very small values estimate the error poorly: `0` has an
  empty first rule, so the estimate is the size of the value itself and the test fails at any usual
  tolerance, and `1` did not meet the default tolerance on $exp$ within the default limit. -/
  order : ℕ := 7

/-- Why `SciLean.Quad.integrate` or `SciLean.Quad.integrateOn` stopped. -/
inductive Status where
  /-- The tolerance test passed. The test compares an estimate, so this does not prove the value is
  accurate, nor even finite: an infinite value can pass when `Config.rtol` is positive. -/
  | converged
  /-- The subinterval limit `Config.maxSubintervals` was reached without passing the test; `value`
  is still the best estimate. This is also the outcome for a NaN estimate or a negative
  tolerance. -/
  | maxSubintervals
  deriving Repr, DecidableEq, Inhabited

/-- What `SciLean.Quad.integrate` and `SciLean.Quad.integrateOn` return. Check `status` before using
`value`. `Y` is the type of the integrand's values. -/
structure Result (R Y : Type) where
  /-- The estimate of the integral: the higher-order rule summed over the final subintervals. -/
  value : Y
  /-- The error estimate: the size (`‖·‖₂`) of the difference between the two rules, summed over
  the final subintervals. It is an estimate, not a bound. -/
  errorEstimate : R
  /-- Why integration stopped. -/
  status : Status
  /-- The number of subintervals in the final partition. It is `0` when the two ends are equal,
  and at least `1` otherwise. -/
  subintervals : ℕ
  /-- The number of calls of the integrand, including those on subintervals that were later
  bisected. It is `0` when the two ends are equal. -/
  evals : ℕ

/-- Whether `status` is `Status.converged`. -/
def Result.converged {R Y : Type} (r : Result R Y) : Bool := r.status = .converged

/-- The domain of `SciLean.Quad.integrateOn`. -/
inductive Interval (R : Type) where
  /-- The bounded interval $[a, b]$. With `b < a` the value is negated. -/
  | Icc (a b : R)
  /-- The half-line $[a, ∞)$. -/
  | Ici (a : R)
  /-- The half-line $(-∞, b]$. -/
  | Iic (b : R)
  /-- The whole real line. -/
  | univ

end SciLean.Quad
