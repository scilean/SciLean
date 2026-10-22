module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Derivatives
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Gradient
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Jvp

/-!
# Finite differences: numerical differentiation of functions

* `Derivatives.derivative`: the derivative of `f : R → R` at `x` by a `Stencil` with Richardson
  extrapolation and an error estimate (`Result`).
* `Derivatives.gradient`, `Derivatives.jacobian`, `Derivatives.hessian`: one fixed difference
  formula per entry, as `approx_fprime`; no extrapolation and no error estimate.
* `Derivatives.jvp`, `Derivatives.jvpInPlace`: the Jacobian-vector product `Df(x) v` of
  `f : X → Y` between general vector spaces (`R^[I]`, products, `R^[I, J]`, … with the NumLean
  mixins `AddGroupOps`, `SMul R`, `Axpy R`, and `RNorm X R`), by a directional difference written
  with vector operations only, with one evaluation of `f` for `forward1` when `f x` is known (the
  matrix-free fallback of `newtonKrylov`); `jvpInPlace` is destination-passing (it takes
  `CopyInto`), the caller owns the buffers.

The difference quotient is always a `Stencil` applied by `Stencil.applyAt` (default
`Stencil.central2`); the step and the Richardson options are in `Derivatives.Config` (only
`derivative` extrapolates). The statements about these functions are in
`SciLeanReborn.FiniteDifferences.DerivativesSpec`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff.Derivatives

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The `s.derivative`-th derivative of `f` at `x` (the first by default) by the stencil `s`:
the quotients `D(hⱼ) = s.applyAt f x hⱼ` with the steps `hⱼ = h₀ / factor ^ j`,
`j = 0, …, levels`, combined by Richardson extrapolation
`T_{j,l} = T_{j,l-1} + (T_{j,l-1} - T_{j-1,l-1}) / (factor ^ pₗ - 1)`, `T_{j,0} = D(hⱼ)`, and
the value is the last diagonal entry. Level `l` eliminates the error term `h ^ pₗ`, where the
exponents follow from the stencil: `p₁ = s.order`, and `pₗ₊₁ = pₗ + 2` if `s.isSymmetric`
(the error expansion has only every other power) and `pₗ₊₁ = pₗ + 1` otherwise. So `central2`
gains `h²` per level (`p = 2, 4, 6, …`) and `forward1` gains `h` (`p = 1, 2, 3, …`). This needs
`s.order` to be the exponent of the leading error term, as it is for the named stencils and
`Stencil.uniform`. The first step is `h₀ = cfg.step`, or the automatic step when that is `none`
(see `Config`). The loop stops at the first level `j ≥ 1` whose error estimate
`|T_{j,j} - T_{j-1,j-1}|` (the distance of the value from that of the previous level, as
`Result.error`) is `≤ cfg.atol + cfg.rtol * |T_{j,j}|` (`converged`), after `levels` levels
(`maxLevels`), or when the next step does not change the point (`stepTooSmall`). `evals` counts
the evaluations of `f`: one per distinct point `x + oⱼ hᵢ` of the quotients (`f x` is shared by
all of them), and the quotient with step `h₀ / factor` that the error estimate of `levels = 0`
needs. -/
def derivative {k : ℕ} (f : R → R) (x : R)
    (s : Stencil R k := by exact SciLeanReborn.FinDiff.Stencil.central2)
    (cfg : Config R := {}) : Result R :=
  Impl.FinDiff.Derivatives.derivative f x s cfg

/-- The gradient of `f : R^[I] → R` at `x`, for a first-derivative stencil `s` (`s.derivative =
1`): the entry `i` is `s` applied by `Stencil.applyAt` to `f` along the coordinate `i`,
`s.applyAt (fun t => f (x + (t - xᵢ) eᵢ)) xᵢ h`, with the step `h = step`, or when that is `none`
the automatic step of `Config` computed per coordinate from `|xᵢ|`; no extrapolation. For
`central2` this is `(f (x + h eᵢ) - f (x - h eᵢ)) / (2 h)`. Costs one evaluation of `f` per
nonzero offset of `s` and coordinate, and one more if `0` is an offset. -/
def gradient {k : ℕ} (f : R^[I] → R) (x : R^[I])
    (s : Stencil R k := by exact SciLeanReborn.FinDiff.Stencil.central2)
    (step : Option R := none) : R^[I] :=
  Impl.FinDiff.Derivatives.gradient f x s step

/-- The Jacobian of `f : R^[I] → R^[J]` at `x`, the matrix with `[j, i] = ∂fⱼ/∂xᵢ`: column `i`
is the stencil `s` applied to `f` along the coordinate `i`, formed as in `gradient` (so `s` and
`step` are read as there); the evaluations of `f` are those of one gradient, not `nJ` times as
many. -/
def jacobian {k : ℕ} (f : R^[I] → R^[J]) (x : R^[I])
    (s : Stencil R k := by exact SciLeanReborn.FinDiff.Stencil.central2)
    (step : Option R := none) : R^[J, I] :=
  Impl.FinDiff.Derivatives.jacobian f x s step

section Jvp

-- `AddGroupOps X` and `SMul R X` stay inline in `jvp` and `jvpInPlace`: a `def` includes a section
-- instance variable only if its body uses it, and the Impl needs neither.
variable {X : Type} [Axpy R X] [RNorm X R] {Y : Type} [AddGroupOps Y] [SMul R Y] [Axpy R Y]

/-- The Jacobian-vector product `Df(x) v` of `f : X → Y`, by a directional difference with a
first-derivative stencil `s` (`s.derivative = 1`; default `forward1`): the derivative at `0` of
`t ↦ f (x + t v)` by `s`, `(∑ₗ wₗ f (x + (oₗ h) • v)) / h`, where `x + c • v` is `axpy c v x` and
the sum is accumulated by `axpy wₗ (f ·)` in the order of the offsets (starting from the first
term, `copyInto` of it into the accumulator: the value is the sum from `0`), then scaled by
`1 / h ^ s.derivative`. The step is `h = step`, or when that is `none` the automatic step
`machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖) / ‖v‖` with `‖·‖` the `rnorm` of `X` (for `forward1`
`√machinePrec · (1 + ‖x‖) / ‖v‖`), so that the argument moves by
`machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖)` whatever the length of `v`. `v = 0` (that is
`‖v‖ ≤ 0`) gives `0` without evaluating `f`. A zero offset reads `fx` when it is `some (f x)`, the
caller's known value of `f x`; with `none`, `f x` is evaluated once, and only if `0` is an offset.
So `forward1` costs one evaluation of `f` with `fx = some (f x)` and two without, and `central2`
two. The value is the same either way (bitwise at `Float`). -/
def jvp {k : ℕ} [AddGroupOps X] [SMul R X] (f : X → Y) (x v : X)
    (s : Stencil R k := by exact SciLeanReborn.FinDiff.Stencil.forward1)
    (step : Option R := none) (fx : Option Y := none) : Y :=
  Impl.FinDiff.Derivatives.jvp f x v s step fx

section CopyInto

variable [CopyInto X] [CopyInto Y]

/-- `jvp` for an in-place `f`, destination-passing: `f y b` returns `f y` written into the buffer
`b`. The caller owns the buffers and passes them once: `xs` (the shifted point `x + (oₗ h) • v`,
`axpy (oₗ h) v (copyInto x xs)` at every offset), `fxb` (the destination of `f x`, used only if
`fx = none` and `0` is an offset), `w` (the destination of `f xs`) and `dst` (the accumulator, which
is returned as the result). Their contents on entry do not matter, and nothing is allocated but by
`f`, so that `newtonKrylovInPlace` allocates nothing per product. The value is that of `jvp`
(`jvpInPlace_eq`). -/
def jvpInPlace {k : ℕ} [AddGroupOps X] [SMul R X] (f : X → Y → Y)
    (x v xs : X) (fxb w dst : Y)
    (s : Stencil R k := by exact SciLeanReborn.FinDiff.Stencil.forward1)
    (step : Option R := none) (fx : Option Y := none) : Y :=
  Impl.FinDiff.Derivatives.jvpInPlace f x v xs fxb w dst s step fx

end CopyInto

end Jvp

/-- The Hessian of `f : R^[I] → R` at `x`, the symmetric matrix with `[i, j] = ∂²f/∂xᵢ∂xⱼ`, by
central second differences: `Stencil.secondCentral2` applied to `f` along the coordinate `i` on
the diagonal, and `(f (x + h eᵢ + h eⱼ) - f (x + h eᵢ - h eⱼ) - f (x - h eᵢ + h eⱼ) +
f (x - h eᵢ - h eⱼ)) / (4 h²)` off it, with `h = step`; `none` means the automatic step of
`Config` for `p = 2`, `m = 2`: `machinePrec ^ (1/4) · max 1 |xᵢ|`. -/
def hessian (f : R^[I] → R) (x : R^[I]) (step : Option R := none) : R^[I, I] :=
  Impl.FinDiff.Derivatives.hessian f x step

end SciLeanReborn.FinDiff.Derivatives
