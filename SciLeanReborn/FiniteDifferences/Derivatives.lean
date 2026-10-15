module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types

/-!
# Finite differences: numerical differentiation of functions

* `Derivatives.derivative`: the derivative of `f : R → R` at `x` with Richardson extrapolation
  and an error estimate (`Result`).
* `Derivatives.gradient`, `Derivatives.jacobian`, `Derivatives.hessian`: one fixed difference
  formula per entry, as `approx_fprime`; no extrapolation and no error estimate.

The step and the kind of the difference quotient are in `Derivatives.Config`. The statements
about these functions are in `SciLeanReborn.FiniteDifferences.DerivativesSpec`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff.Derivatives

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The derivative of `f` at `x`: the difference quotients `D(hⱼ)` of `cfg.kind` with the steps
`hⱼ = h₀ / factor ^ j`, `j = 0, …, levels`, combined by Richardson extrapolation
`T_{j,l} = T_{j,l-1} + (T_{j,l-1} - T_{j-1,l-1}) / (factor ^ (q l) - 1)` with `q = 2` for
`central` and `q = 1` for the one-sided kinds, and the value is the last diagonal entry. The
quotients are `D(h) = (f (x + h) - f (x - h)) / (2 h)` (central), `(f (x + h) - f x) / h`
(forward) and `(f x - f (x - h)) / h` (backward). The first step is `h₀ = cfg.step`, or when
that is `0` the automatic step (see `Config`). The loop stops at the first level `j ≥ 1` whose
error estimate `|T_{j,j} - T_{j-1,j-1}|` (the distance of the value from that of the
previous level, as `Result.error`) is `≤ cfg.atol + cfg.rtol * |T_{j,j}|` (`converged`), after
`levels` levels (`maxLevels`), or when the next step does not change the point
(`stepTooSmall`). `evals` counts the evaluations of `f`: `2` per central quotient and `1` per
one-sided quotient plus the shared `f x`, and the quotient with step `h₀ / factor` that the
error estimate of `levels = 0` needs. -/
def derivative (f : R → R) (x : R) (cfg : Config R := {}) : Result R :=
  sorry

/-- The gradient of `f : R^[I] → R` at `x`: the entry `i` is the difference quotient of
`cfg.kind` along the coordinate `i` with the step `h = cfg.step` (`0` is the automatic step of
`Config`, computed per coordinate from `|xᵢ|`), no extrapolation: `(f (x + h eᵢ) - f (x - h eᵢ)) /
(2 h)` (central), `(f (x + h eᵢ) - f x) / h` (forward), `(f x - f (x - h eᵢ)) / h` (backward).
`levels`, `factor` and the tolerances of `cfg` are not read. Costs `2 nI` (central) or `nI + 1`
evaluations of `f`. -/
def gradient (f : R^[I] → R) (x : R^[I]) (cfg : Config R := {}) : R^[I] :=
  sorry

/-- The Jacobian of `f : R^[I] → R^[J]` at `x`, the matrix with `[j, i] = ∂fⱼ/∂xᵢ`: column `i`
is the difference quotient of `f` along the coordinate `i`, formed as in `gradient` (so `cfg`
is read as there); `nI` or `2 nI` evaluations of `f` in all, not `nJ` times as many. -/
def jacobian (f : R^[I] → R^[J]) (x : R^[I]) (cfg : Config R := {}) : R^[J, I] :=
  sorry

/-- The Hessian of `f : R^[I] → R` at `x`, the symmetric matrix with `[i, j] = ∂²f/∂xᵢ∂xⱼ`, by
central second differences: `(f (x + h eᵢ) - 2 f x + f (x - h eᵢ)) / h²` on the diagonal and
`(f (x + h eᵢ + h eⱼ) - f (x + h eᵢ - h eⱼ) - f (x - h eᵢ + h eⱼ) + f (x - h eᵢ - h eⱼ)) /
(4 h²)` off it, with `h = cfg.step`; `0` means the automatic step `machinePrec ^ (1/4) ·
max 1 |xᵢ|` (the error balances at the fourth root). `kind`, `levels`, `factor` and the
tolerances are not read. -/
def hessian (f : R^[I] → R) (x : R^[I]) (cfg : Config R := {}) : R^[I, I] :=
  sorry

end SciLeanReborn.FinDiff.Derivatives
