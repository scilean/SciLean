module

public import NumLean
public import NumLean.Interfaces.RealModel

/-!
# SciLeanReborn: shared conventions

This file is deliberately small. The areas (`RootFinding`, `Optimization`, `Quadrature`,
`Interpolation`, `LinearAlgebra`, `ODE`, `FiniteDifferences`) share only three things:

1. **The scalar.** Every algorithm is generic in `{R : Type} {Rs : Type} [RealModelOps R Rs]`
   and runs at `Float`. Specifications and theorems are stated at `R := ℝ` on the *same*
   functions, using Mathlib's analysis (`ContinuousOn`, `intervalIntegral`, `gradient`, …).
   NumLean provides the `ℝ` model, so that this is possible.
2. **Scientific literals.** NumLean scalars have `RatCast`; Mathlib's `NNRatCast.toOfScientific`
   serves generic scalars (option defaults read `1e-8`), `Float` and `ℝ` keep their own.
3. **States and values are general vector spaces.** Integrands, interpolated data and solver
   states take values in `X` (or `Y`), and generic code takes one NumLean mixin per operation it
   uses: `[AddGroupOps X] [SMul R X]`, `[Axpy R X]`, `[Inner K X]`, `[RNorm X R]` where a norm is
   taken, `[CopyInto X]` for in-place forms. There is no bundle class (a norm derived from a
   Mathlib structure would form a non-defeq diamond with the one derived from the operations,
   gap N16). Instances: `R`, `R^[I]`, nested tensors, products, and `Complex64^[I]` over `Float`.
   Component-wise algorithms stay at `R^[I]` or take `[HasFlatRepr X Rs n]`; `Y^[n]` tables need
   `HasDefaultFlatRepr Y`. Statements are at `ℝ` on a generic `X`/`Y`. Their norms are written
   `RNorm.rnorm`, with laws such as `hsmul` as hypotheses, or `norm₂` over `AdjointSpace` for
   Krylov; they never use Mathlib's `‖·‖`, which is the max norm on a product. `ℝ^[I]` stays an
   instance of every statement.

There is no shared problem/algorithm/options/result abstraction, no common return-code type and
no common statistics record: each area has one small `Config`, one `Result` and one `Status`
with only the outcomes that area can produce.

The in-place solvers (ODE, implicit, `newtonKrylovInPlace`, `jvpInPlace`) take one more mixin of
their own, `CopyInto X` (`GAP(N20)`: NumLean has no in-place copy), with its law `LawfulCopyInto`.
-/

@[expose] public section

namespace SciLeanReborn

open NumLean

/-- The value of `x` written into `dst`: the result is `x`. The old contents of `dst` are never
read (a `0 • dst` would turn a `NaN` there into `NaN`), and the buffer of `dst` is reused when it
is unique; `x` is only read. A local proposal for NumLean (`GAP(N20)`: no in-place copy mixin);
`LawfulCopyInto` states what it computes. -/
class CopyInto (X : Type) where
  /-- `copyInto x dst`: `x` written into `dst`. -/
  copyInto : X → X → X

/-- `copyInto x dst = x`, whatever `dst` holds: the lawful form of `CopyInto`, in the style of
NumLean's `LawfulAxpy`. -/
class LawfulCopyInto (X : Type) [CopyInto X] : Prop where
  copyInto_eq : ∀ x dst : X, CopyInto.copyInto x dst = x

section CopyInto

open Tensor

variable {X : Type} {I : Type} {Ks : Type} {K : Type} {nX nI : ℕ}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorType Ks (K := K)]
  [HasFlatRepr X Ks nX] [IndexType I nI]

/-- Tensors: one `TensorType.copySlice` call with the identity layout (GAP(N7)/GAP(N8): no
`Tensor.copy`). -/
instance : CopyInto (Tensor X I) where
  copyInto x dst :=
    let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
    let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
    Tensor.ofFlat (TensorType.copySlice x.flat map dst.flat map hmap)

end CopyInto

/-- Products: componentwise. -/
instance {X Y : Type} [CopyInto X] [CopyInto Y] : CopyInto (X × Y) where
  copyInto x dst := (CopyInto.copyInto x.1 dst.1, CopyInto.copyInto x.2 dst.2)

instance {X Y : Type} [CopyInto X] [CopyInto Y] [LawfulCopyInto X] [LawfulCopyInto Y] :
    LawfulCopyInto (X × Y) where
  copyInto_eq _ _ := Prod.ext (LawfulCopyInto.copyInto_eq _ _) (LawfulCopyInto.copyInto_eq _ _)

/-- `RNorm.rnorm` is a continuous seminorm over `ℝ`: the triangle inequality, absolute
homogeneity and continuity. A local proposal for NumLean (`GAP(N24)`: no lawful class relates
`RNorm` to `Add` and `SMul`). It is a `Lawful*` class because rounded norms (`Float`) violate
these laws, as with `LawfulAxpy`. The topology is a class parameter because continuity needs
one; every statement that uses the class is over a `Normed…` `X`. Instances (in
`LinearAlgebra/Internal/Spec/Norm.lean`): `ℝ^[J]` (so `ℝ^[I, J]`), nested `Tensor (ℝ^[J]) I`,
products of lawful components (the L2 `instRNormProd`) and `ℂ^[I]`. -/
class LawfulRNorm (X : Type) [Add X] [SMul ℝ X] [TopologicalSpace X] [RNorm X ℝ] : Prop where
  rnorm_add_le : ∀ u v : X, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v
  rnorm_smul : ∀ (c : ℝ) (v : X), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v
  continuous_rnorm : Continuous (RNorm.rnorm : X → ℝ)

/-- The computable norm is the Hilbert norm of the inner product: `rnorm v = norm₂ 𝕜 v`
(`= √(re ⟪v, v⟫)`). A local proposal for NumLean (`GAP(N24)`: no lawful class relates `RNorm`
and `Inner`). It is the assumption on `X` of the methods that use both norms (`newtonKrylov`,
`minimize`, `StageSolver.krylov`). Instances (in `LinearAlgebra/Internal/Spec/Norm.lean`):
`ℝ^[J]` (so `ℝ^[I, J]`), nested `Tensor (ℝ^[J]) I` and products of components with an
`AdjointSpace` inner product. -/
class LawfulRNormInner (𝕜 : Type) (X : Type) [RCLike 𝕜] [Inner 𝕜 X] [RNorm X ℝ] : Prop where
  rnorm_eq_norm₂ : ∀ v : X, RNorm.rnorm v = norm₂ 𝕜 v

end SciLeanReborn
