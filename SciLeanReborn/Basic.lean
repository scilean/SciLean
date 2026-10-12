module

public import NumLean
public import NumLean.Interfaces.RealModel

/-!
# SciLeanReborn: shared conventions

This file is deliberately small. The areas (`RootFinding`, `Optimization`, `Quadrature`,
`Interpolation`) share only three things:

1. **The scalar.** Every algorithm is generic in `{R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]`
   and runs at `Float`. Specifications and theorems are stated at `R := ℝ` on the *same*
   functions, using Mathlib's analysis (`ContinuousOn`, `intervalIntegral`, `gradient`, …).
   `instRealModelOpsReal` below makes `ℝ` a NumLean scalar so that this is possible
   (NumLean gap N1: NumLean itself does not provide the instance).
2. **Scientific literals.** NumLean scalars have `RatCast` but no `OfScientific`
   (NumLean gap N4); the low-priority instance below lets option defaults read `1e-8`.
   `Float` and `ℝ` keep their own instances.
3. **Value spaces.** Integrands and interpolated data take values in `R` or in a tensor `R^[J]`.
   `ValueSpace Y R` names exactly the operations quadrature and interpolation need. The theorems
   are stated at `ℝ` with values in `ℝ^[J]` (`J := Unit` is the scalar case). A `ValueSpace`
   derived from an arbitrary real normed space was tried and dropped: on `ℝ^[J]` its norm is
   Mathlib's `Real.sqrt (∑ ‖xᵢ‖²)`, which is not definitionally NumLean's `rnorm` (gap N16), so
   the two instances would form a non-defeq diamond.

There is no shared problem/algorithm/options/result abstraction, no common return-code type and
no common statistics record: each area has one small `Config`, one `Result` and one `Status`
with only the outcomes that area can produce.
-/

@[expose] public section

namespace SciLeanReborn

open NumLean

/-- Scientific literals for any NumLean scalar, through `ℚ`. Low priority, so `Float` and `ℝ`
use their own instances. (NumLean gap N4: `ROps` has no `OfScientific`.) -/
instance (priority := low) instOfScientificOfRatCast {R : Type} [RatCast R] :
    OfScientific R where
  ofScientific m s e := ((OfScientific.ofScientific m s e : ℚ) : R)

/-- Value types that quadrature and interpolation can combine linearly: the scalar `R` itself and
tensors `R^[J]`. Only addition, subtraction, scaling by `R` and a norm into `R` are needed. -/
class ValueSpace (Y : Type) (R : outParam Type) extends AddGroupOps Y, SMul R Y, RNorm Y R

instance instValueSpaceScalar {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs] :
    ValueSpace R R where

instance instValueSpaceTensor {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
    {J : Type} {nJ : ℕ} [IndexType J nJ] : ValueSpace (R^[J]) R where

end SciLeanReborn
