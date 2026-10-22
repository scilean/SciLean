import SciLeanReborn
import SciLeanReborn.Examples

/-!
# Generalization review skeleton

The generalized public API of SciLeanReborn under review (generalization plan, Phase 1; owner's
decision (b), 2026-10-21): one section per area, with `sorry` bodies. The library kept its working,
proved `R^[I]` entry points. Phases 2–6 replaced each library entry point in place with the reviewed
signature (no twins) and deleted its section from this module. The only section left is `Instances`,
without `sorry`.

## Binder conventions

From NumLean's `Interfaces/Algebra/README.md` ("Vector spaces"); one mixin per operation used, no
bundle:
* ODE: `{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X]`, plus `[CopyInto X]`
  (`SciLeanReborn.CopyInto`, a local proposal) for the in-place solvers; the error norm is an
  `ErrorNorm R X` argument;
* Krylov: `{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`.

## The three classes of entry points

1. General `X`: only the mixins above (Quadrature values, ODE states, Krylov vectors).
2. `X` with `HasFlatRepr X Ks n`: needs flat storage (`Y^[n]` tables of interpolation and
   `solveTridiagonal`, the component-wise WRMS error norm, finite-difference Jacobians).
3. Stays `R^[I]`: genuinely coordinate-based (dense matrices, root finding in `R^[n]`, …).

## Sections, as built

The area sections end with `Calls`: `example`s at `Float^[n]` (the call shapes of the tests and of
`Examples`), `Float^[I] × Float^[J]`, `Float^[I, J]`, `Complex64^[I]` over `Float` and `ℝ^[I]`.
The section comments record the findings; `ai/notes/scilean_reborn_generalization_plan.md`,
`## Questions for review`, collects them. 
* `Instances`: `inferInstance` checks of the mixins and of the flat representations, with the
  missing ones commented out. No `sorry`.
* No `Values` section any more: Phase 3 moved the call shapes of `Quad.Rule.apply`,
  `Quad.integrate`, `Interp.interp1D` and `solveTridiagonal(Cyclic)` to
  `SciLeanRebornTests/ValuesGeneral.lean`, with their run-time tests.
* No `LinearAlgebra` section any more: Phase 2 moved every Krylov entry point to the library
  (`KrylovConfig`, `cg`, `cgInPlace`, `gmres`, `gmresInPlace`, `Arnoldi K X k`, `Lanczos R X k`,
  `arnoldi`, `lanczos`, `lanczosCoeffs`, the basis accessors and the Ritz values), and
  `SciLeanRebornTests/LinearAlgebraGeneral.lean` has their call shapes. Its findings (binders, the
  named scalar `K`, `KrylovConfig`, the storage of `K`) are recorded in the plan note and in
  `design.md` §12 (N23).
* No `ODE` section any more: Phase 4 moved the explicit solvers to the library (`CopyInto` and
  `LawfulCopyInto` in `SciLeanReborn/Basic.lean`, `ErrorNorm` (`wrms`, `normwise`, `Default`) in
  `ODE/ErrorNorm.lean`, and `step`, `stepError`, `errorNorm`, `solve`, `solveFixed`, `Result.eval`,
  `solveUntil` and the final-state solvers, all on a general `X`), and
  `SciLeanRebornTests/ODEGeneral.lean` has their call shapes.
* No `ODE.Implicit` section any more: Phase 5 moved `StageSolver R X σ`, `stepImplicit`,
  `stepBDF2`, the implicit solvers (with the trailing `errNorm`) and the adapters
  `StageSolver.dense` and `StageSolver.krylov` (`ODE/ImplicitAdapters.lean`) to the library, with
  `sorry` bodies until the stiff plan's Phase 2, and `SciLeanRebornTests/ODEGeneral.lean` has their
  call shapes.
* No `RootFinding` section any more: Phase 5 moved `newtonKrylov(InPlace)` and
  `NewtonKrylov.Config.ofDim` to the library (general `X`; the body of `newtonKrylovInPlace` stays
  `sorry` until the stiff plan's Phase 2), and `SciLeanRebornTests/RootFinding.lean` has their call
  shapes.
* No `FinDiff` section any more: Phase 5 moved `Derivatives.jvp` and `jvpInPlace` to the library
  (vector operations on a general `X`, `Y`; `jvpInPlace` with `CopyInto`), and
  `SciLeanRebornTests/FiniteDifferences.lean` has their call shapes and the former `R^[I]` forms.
* No `Optim` section any more: Phase 6 moved `minimize` on a general `X` (with the contract as its
  docstring), the split of `Method` and `minimizeBFGS` to the library, and
  `SciLeanRebornTests/OptimizationGeneral.lean` has their call shapes.
-/

namespace SciLeanReborn.Skeleton

open NumLean

noncomputable section Instances

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! ### `Float^[I]`, `Float^[I] × Float^[J]`, `Float^[I, J]` -/

example : AddGroupOps (Float^[I]) := inferInstance
example : SMul Float (Float^[I]) := inferInstance
example : Axpy Float (Float^[I]) := inferInstance
example : Inner Float (Float^[I]) := inferInstance
example : RNorm (Float^[I]) Float := inferInstance

example : AddGroupOps (Float^[I] × Float^[J]) := inferInstance
example : SMul Float (Float^[I] × Float^[J]) := inferInstance
example : Axpy Float (Float^[I] × Float^[J]) := inferInstance
example : Inner Float (Float^[I] × Float^[J]) := inferInstance
example : RNorm (Float^[I] × Float^[J]) Float := inferInstance

example : AddGroupOps (Float^[I, J]) := inferInstance
example : SMul Float (Float^[I, J]) := inferInstance
example : Axpy Float (Float^[I, J]) := inferInstance
example : Inner Float (Float^[I, J]) := inferInstance
example : RNorm (Float^[I, J]) Float := inferInstance

/-! ### `Complex64^[I]` over `Float` and over `Complex64` -/

example : AddGroupOps (Complex64^[I]) := inferInstance
example : SMul Float (Complex64^[I]) := inferInstance
example : Axpy Float (Complex64^[I]) := inferInstance
example : Inner Float (Complex64^[I]) := inferInstance
example : RNorm (Complex64^[I]) Float := inferInstance

example : RCOps Float Complex64 := inferInstance
example : SMul Complex64 (Complex64^[I]) := inferInstance
example : Axpy Complex64 (Complex64^[I]) := inferInstance
example : Inner Complex64 (Complex64^[I]) := inferInstance

/-! ### At `ℝ` -/

example : AddGroupOps (ℝ^[I]) := inferInstance
example : SMul ℝ (ℝ^[I]) := inferInstance
example : Axpy ℝ (ℝ^[I]) := inferInstance
example : Inner ℝ (ℝ^[I]) := inferInstance
example : RNorm (ℝ^[I]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I] × ℝ^[J]) := inferInstance
example : SMul ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Axpy ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Inner ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : RNorm (ℝ^[I] × ℝ^[J]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I, J]) := inferInstance
example : SMul ℝ (ℝ^[I, J]) := inferInstance
example : Axpy ℝ (ℝ^[I, J]) := inferInstance
example : Inner ℝ (ℝ^[I, J]) := inferInstance
example : RNorm (ℝ^[I, J]) ℝ := inferInstance

example : AddGroupOps (ℂ^[I]) := inferInstance
example : SMul ℝ (ℂ^[I]) := inferInstance
example : RNorm (ℂ^[I]) ℝ := inferInstance
example : Inner ℂ (ℂ^[I]) := inferInstance
-- NumLean deliberately has no `Inner ℝ (ℂ^[I])` (the real part of the Hermitian inner product is
-- not a `Inner` mixin of the complex tensor), and no `Axpy ℝ (ℂ^[I])`: both fail to synthesize
-- as of NumLean 2be7e9c. Real-scalar algorithms on complex vectors go through `Complex64^[I]` over
-- `Float` (where `Axpy Float` and `Inner Float` exist) or through `Inner ℂ`.

/-! ### Flat representations

`HasFlatRepr` resolves at every type below except the complex tensors. `HasDefaultFlatRepr`
(needed for `Y^[n]` storage of the values) is missing, as of NumLean 2be7e9c, at
* `Float^[I] × Float^[J]` over `Buffer Float` and `ℝ^[I] × ℝ^[J]` over `Array ℝ` (no product
  instance; the `HasFlatRepr` of the product exists),
* `Complex64^[I]`, `Complex64` over `Buffer Float`, `ℂ^[I]` over `Array ℝ` (no `HasFlatRepr` either).
Consequence: tables `Y^[n]` (interpolation, `solveTridiagonal`) exist for `Y := Float`,
`Float^[J]`, `Float^[I, J]` and the real analogues only. -/

example : ∃ n, Nonempty (HasFlatRepr (Float^[I]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I] × Float^[J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I, J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I, J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩

example : HasDefaultFlatRepr (Float^[I]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (Float^[I, J]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I]) (Array ℝ) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I, J]) (Array ℝ) := inferInstance

-- Missing (the checks are commented out; each fails to synthesize):
-- example : HasDefaultFlatRepr (Float^[I] × Float^[J]) (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) := inferInstance
-- example : HasDefaultFlatRepr Complex64 (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (Complex64^[I]) (Buffer Float) := inferInstance
-- example : HasFlatRepr (Complex64^[I]) (Buffer Float) _ := inferInstance
-- example : HasFlatRepr (ℂ^[I]) (Array ℝ) _ := inferInstance

end Instances

end SciLeanReborn.Skeleton
