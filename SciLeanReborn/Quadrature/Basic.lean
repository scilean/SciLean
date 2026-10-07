module

public import SciLeanReborn.Basic

/-!
# Quadrature: shared types

`Rule`, `RuleStatus`, `CertifiedRule`, `Config`, `Status`, `Result` and `Interval`, imported by the `Impl` and `Spec` modules
and re-exported by `SciLeanReborn.Quadrature`.
-/

@[expose] public section

namespace SciLeanReborn.Quad

open NumLean

/-- A quadrature rule on the reference interval `[-1, 1]`: `∫ x in -1..1, g x ≈ ∑ i, wᵢ g xᵢ`. -/
structure Rule (R : Type) (n : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Nodes in `[-1, 1]`. -/
  nodes : R^[n]
  /-- Weights; they sum to `2`. -/
  weights : R^[n]

/-- Whether the a posteriori check of `Rule.gaussLegendre` passed. -/
inductive RuleStatus where
  /-- The check passed: `0 < δ`, `Pₙ` changes sign on every `[xᵢ - δ, xᵢ + δ]`, these brackets are
  disjoint, increasing and inside `(-1, 1)`, and every weight denominator `(1 - xᵢ²) Pₙ'(xᵢ)²`
  is positive. -/
  | success
  /-- The check failed; the computed rule is still returned. -/
  | uncertified
  deriving Repr, DecidableEq, Inhabited

/-- A rule together with the outcome of its a posteriori check. -/
structure CertifiedRule (R : Type) (n : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- The computed rule. -/
  rule : Rule R n
  /-- Whether the check passed. -/
  status : RuleStatus

/-- Tolerances and limits for `integrate`. Stops when the error estimate is
`≤ atol + rtol * ‖value‖`. -/
structure Config (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Absolute tolerance. -/
  atol : R := 0
  /-- Relative tolerance. -/
  rtol : R := 1e-8
  /-- Maximum number of subintervals (each bisection adds one). -/
  maxSubintervals : ℕ := 200
  /-- Gauss order `n` of the `gaussKronrod n` pair; `7` gives the classical G7K15. -/
  order : ℕ := 7

/-- Why `integrate` stopped. -/
inductive Status where
  /-- The error estimate meets the tolerance. -/
  | converged
  /-- `maxSubintervals` reached with the tolerance unmet; `value` is still the best estimate. -/
  | maxSubintervals
  deriving Repr, DecidableEq, Inhabited

/-- The result of `integrate`. -/
structure Result (R Y : Type) where
  /-- The integral estimate. -/
  value : Y
  /-- The a posteriori error estimate (sum of the Gauss–Kronrod differences). It is an
  estimate, not a bound. -/
  errorEstimate : R
  /-- Why integration stopped. -/
  status : Status
  /-- Number of subintervals in the final partition. -/
  subintervals : ℕ
  /-- Number of integrand evaluations. -/
  evals : ℕ

/-- Whether the tolerance was met. -/
def Result.converged {R Y : Type} (r : Result R Y) : Bool := r.status = .converged

/-- Integration domains for `integrateOn`. -/
inductive Interval (R : Type) where
  /-- `[a, b]`. -/
  | Icc (a b : R)
  /-- `[a, ∞)`. -/
  | Ici (a : R)
  /-- `(-∞, b]`. -/
  | Iic (b : R)
  /-- The whole line. -/
  | univ

end SciLeanReborn.Quad
