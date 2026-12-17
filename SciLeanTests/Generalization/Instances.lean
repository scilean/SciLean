/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLean
import SciLeanExamples.Usage

/-!
# Instance checks for the generalization

`inferInstance` checks of the NumLean mixins (`AddGroupOps`, `SMul`, `Axpy`, `Inner`, `RNorm`, `RCOps`)
at `Float^[I]`, `Float^[I] × Float^[J]`, `Float^[I, J]`, `Complex64^[I]` and the same shapes at `ℝ`, and
of the flat representations (`HasFlatRepr`, `HasDefaultFlatRepr`) and of NumLean's lawful norm
classes `LawfulRNorm`, `LawfulRNormInner`. The missing instances are
commented out; they are NumLean gap N22. No `sorry`.

This module is what was left of the review skeleton (generalization plan, Phases 1–6) once every
entry point had moved into the library.
-/

namespace SciLean.GeneralizationTests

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

/-! ### The lawful norm classes

`LawfulRNorm` and `LawfulRNormInner ℝ` at the real shapes, `LawfulRNorm` at `ℂ^[I]`. The last
examples apply a statement over a `Normed…` `X` with `[LawfulRNorm X]` (resp. `AdjointSpace`
and `[LawfulRNormInner ℝ X]`), the form the Specs use, at those types: the instances found for the
class agree with the Mathlib ones there. -/

example : LawfulRNorm (ℝ^[I]) := inferInstance
example : LawfulRNormInner ℝ (ℝ^[I]) := inferInstance
example : LawfulRNorm (ℝ^[I, J]) := inferInstance
example : LawfulRNormInner ℝ (ℝ^[I, J]) := inferInstance
example : LawfulRNorm (ℝ^[I] × ℝ^[J]) := inferInstance
example : LawfulRNormInner ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : LawfulRNorm (Tensor (ℝ^[J]) I) := inferInstance
example : LawfulRNormInner ℝ (Tensor (ℝ^[J]) I) := inferInstance
example : LawfulRNorm (ℝ^[I] × (ℝ^[I] × ℝ^[J])) := inferInstance
example : LawfulRNormInner ℝ (ℝ^[I] × (ℝ^[I] × ℝ^[J])) := inferInstance
example : LawfulRNorm (ℂ^[I]) := inferInstance

theorem lawful_sub_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [RNorm X ℝ]
    [LawfulRNorm X] (u v : X) : ‖u - v‖₂ ≤ ‖u‖₂ + ‖v‖₂ := by
  have h := LawfulRNorm.rnorm_add_le u ((-1 : ℝ) • v)
  rwa [LawfulRNorm.rnorm_smul, neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h

theorem lawful_rnormSq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
    [AdjointSpace ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] (v : X) :
    ‖v‖₂² = inner ℝ v v := by
  rw [LawfulRNormInner.rnormSq_eq_re_inner (𝕜 := ℝ)]; rfl

example (u v : ℝ^[I]) : ‖u - v‖₂ ≤ ‖u‖₂ + ‖v‖₂ := lawful_sub_le u v
example (u v : ℝ^[I, J]) : ‖u - v‖₂ ≤ ‖u‖₂ + ‖v‖₂ := lawful_sub_le u v
example (u v : ℝ^[I] × ℝ^[J]) : ‖u - v‖₂ ≤ ‖u‖₂ + ‖v‖₂ :=
  lawful_sub_le u v
example (u v : ℂ^[I]) : ‖u - v‖₂ ≤ ‖u‖₂ + ‖v‖₂ := lawful_sub_le u v
example (v : ℝ^[I]) : ‖v‖₂² = inner ℝ v v := lawful_rnormSq v
example (v : ℝ^[I] × ℝ^[J]) : ‖v‖₂² = inner ℝ v v := lawful_rnormSq v

/-! `LawfulRNormInner ℝ` at `ℝ`, products with a scalar component and Mathlib's inner product spaces
(the instances of `SciLean/Basic.lean`), and the Krylov and gradient-descent theorems there. -/

example : LawfulRNormInner ℝ ℝ := inferInstance
example : LawfulRNormInner ℝ (ℝ^[I] × ℝ) := inferInstance
example : LawfulRNormInner ℝ (ℝ × ℝ^[I, J]) := inferInstance
example : LawfulRNormInner ℝ ℂ := inferInstance
example {ι : Type} [Fintype ι] : LawfulRNormInner ℝ (ι → ℝ) := inferInstance
example {ι : Type} [Fintype ι] : LawfulRNormInner ℝ (EuclideanSpace ℝ ι) := inferInstance
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] : LawfulRNormInner ℝ E :=
  inferInstance

section Theorems

open SciLean.LinearAlgebra

example (A : ℝ →ₗ[ℝ] ℝ) (b : ℝ) (hb : b ≠ 0) (k : ℕ) := arnoldi_orthonormal A b hb k
example (A : (ℝ^[I] × ℝ) →ₗ[ℝ] (ℝ^[I] × ℝ)) (b : ℝ^[I] × ℝ) (hb : b ≠ 0) (k : ℕ) :=
  arnoldi_orthonormal A b hb k
example (A : (ℝ^[I] × ℝ) →ₗ[ℝ] (ℝ^[I] × ℝ)) := lanczos_eq_arnoldi A
example (A : (ℝ^[I] × ℝ) →ₗ[ℝ] (ℝ^[I] × ℝ)) := cg_minimizes A
example (A : (ℝ^[I] × ℝ) →ₗ[ℝ] (ℝ^[I] × ℝ)) := gmres_minimizes A
example (fg : ℝ^[I] × ℝ → ℝ × (ℝ^[I] × ℝ)) := SciLean.Optim.minimize_converged fg
example (f : ℝ → ℝ) := SciLean.Optim.gdStep_rate f
example (f : ℝ^[I] × ℝ → ℝ) := SciLean.Optim.gdStep_rate f
example (f : ℂ → ℝ) := SciLean.Optim.gdStep_rate f
example {ι : Type} [Fintype ι] (f : (ι → ℝ) → ℝ) := SciLean.Optim.gdStep_rate f
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) :=
  SciLean.Optim.gdStep_rate f

end Theorems

/-! ### Flat representations

`HasFlatRepr` resolves at every type below except the complex tensors. `HasDefaultFlatRepr`
(needed for `Y^[n]` storage of the values) resolves at the real tensors and their products, and is
missing at `Complex64^[I]`, `Complex64` over `Buffer Float` and `ℂ^[I]` over `Array ℝ` (no
`HasFlatRepr` either). Consequence: tables `Y^[n]` (interpolation, `solveTridiagonal`) exist for
`Y := Float`, `Float^[J]`, `Float^[I, J]`, products of them, and the real analogues. -/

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
example : HasDefaultFlatRepr (Float^[I] × Float^[J]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) := inferInstance

-- Missing (the checks are commented out; each fails to synthesize):
-- example : HasDefaultFlatRepr Complex64 (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (Complex64^[I]) (Buffer Float) := inferInstance
-- example : HasFlatRepr (Complex64^[I]) (Buffer Float) _ := inferInstance
-- example : HasFlatRepr (ℂ^[I]) (Array ℝ) _ := inferInstance

end Instances

end SciLean.GeneralizationTests
