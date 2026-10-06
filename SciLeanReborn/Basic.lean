module

public import NumLean
public import NumLean.Interfaces.RealModel
public import NumLean.Interfaces.MachinePrecision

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
   `ValueSpace Y R` names exactly the operations quadrature and interpolation need. At `ℝ` every
   real normed space is an instance, so the theorems are stated for a general `Y`.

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

/-- `ℝ` as a NumLean scalar, with `Vector ℝ` as the (never executed) storage. Every field is
supplied by NumLean's real scalar and tensor components. (NumLean gap N1.) -/
noncomputable instance instRealModelOpsReal : RealModelOps ℝ (Vector ℝ) where

/-- The real model is lawful; again everything is inherited. -/
noncomputable instance instLawfulRealModelReal : LawfulRealModel ℝ := {}

/-- Finite real tensors are complete (they are isometric to a Euclidean space), so Mathlib's
`gradient` can be stated on `ℝ^[I]`. (NumLean gap N15.) -/
noncomputable instance instCompleteSpaceTensorReal {I : Type} {nI : ℕ} [IndexType I nI] :
    CompleteSpace (ℝ^[I]) :=
  (Tensor.euclideanEquiv (K := ℝ) (X := ℝ) (I := I)).toIsometryEquiv.completeSpace

/-- Value types that quadrature and interpolation can combine linearly: the scalar `R` itself and
tensors `R^[J]`. Only addition, subtraction, scaling by `R` and a norm into `R` are needed. -/
class ValueSpace (Y : Type) (R : outParam Type) extends AddGroupOps Y, SMul R Y, RNorm Y R

instance instValueSpaceScalar {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs] :
    ValueSpace R R where

instance instValueSpaceTensor {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
    {J : Type} {nJ : ℕ} [IndexType J nJ] : ValueSpace (R^[J]) R where

/-- At `R := ℝ`, every real normed space is a value space, so the specifications can be stated
for integrands and data in an arbitrary `[NormedAddCommGroup Y] [NormedSpace ℝ Y]`. Low priority:
`ℝ` and `ℝ^[J]` keep NumLean's own instances above (definitionally the same operations). -/
noncomputable instance (priority := 40) instValueSpaceOfNormedSpace {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : ValueSpace Y ℝ where

end SciLeanReborn
