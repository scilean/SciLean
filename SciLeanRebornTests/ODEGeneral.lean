import SciLeanReborn
import SciLeanRebornTests.Check

/-!
# Explicit ODE on a general state `X` (generalization plan, Phase 4)

Compile-time checks of the default error norm `ErrorNorm.Default.norm`: it is `ErrorNorm.wrms` for
a state with flat storage (`Float^[I]`, products, nested tensors) and `ErrorNorm.normwise`
otherwise (`Complex64^[I]`, which has an `RNorm` but no `HasFlatRepr`). The run-time values of both
norms are in `testErrorNorm` (`SciLeanRebornTests/ODE.lean`).
-/

namespace SciLeanRebornTests.ODEGeneral

open NumLean SciLeanReborn SciLeanReborn.ODE

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I] × Float^[J])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I, J])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Complex64^[I])) = ErrorNorm.normwise := by
  with_reducible_and_instances rfl

end SciLeanRebornTests.ODEGeneral
