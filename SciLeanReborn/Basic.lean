module

public import NumLean
public import NumLean.Interfaces.RealModel

/-!
# SciLeanReborn: shared conventions

This file is deliberately small. The areas (`RootFinding`, `Optimization`, `Quadrature`,
`Interpolation`) share only three things:

1. **The scalar.** Every algorithm is generic in `{R : Type} {Rs : Type} [RealModelOps R Rs]`
   and runs at `Float`. Specifications and theorems are stated at `R := ℝ` on the *same*
   functions, using Mathlib's analysis (`ContinuousOn`, `intervalIntegral`, `gradient`, …).
   NumLean provides the `ℝ` model, so that this is possible.
2. **Scientific literals.** NumLean scalars have `RatCast`; Mathlib's `NNRatCast.toOfScientific`
   serves generic scalars (option defaults read `1e-8`), `Float` and `ℝ` keep their own.
3. **Value types.** Integrands and interpolated data take values in `Y`, and generic code takes
   one NumLean mixin per operation it uses: `[AddGroupOps Y] [SMul R Y]`, plus `[RNorm Y R]` where
   a norm is taken. `R` and `R^[J]` are instances (`J := Unit` is the scalar case), and the
   theorems stay at `ℝ^[J]`: the norm of `ℝ^[J]` in Mathlib is `Real.sqrt (∑ ‖xᵢ‖²)`, which is
   not definitionally NumLean's `rnorm` (gap N16), so an instance bundling a norm derived from a
   Mathlib structure would form a non-defeq diamond with the one derived from the operations.

There is no shared problem/algorithm/options/result abstraction, no common return-code type and
no common statistics record: each area has one small `Config`, one `Result` and one `Status`
with only the outcomes that area can produce.
-/

@[expose] public section

namespace SciLeanReborn

open NumLean

end SciLeanReborn
