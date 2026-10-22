import SciLeanReborn
import SciLeanReborn.Examples

/-!
# Instance checks for the generalization

`inferInstance` checks of the NumLean mixins (`AddGroupOps`, `SMul`, `Axpy`, `Inner`, `RNorm`, `RCOps`)
at `Float^[I]`, `Float^[I] × Float^[J]`, `Float^[I, J]`, `Complex64^[I]` and the same shapes at `ℝ`, and
of the flat representations (`HasFlatRepr`, `HasDefaultFlatRepr`) and of the local lawful norm
classes `LawfulRNorm`, `LawfulRNormInner` (GAP(N24)). The missing instances are
commented out; they are NumLean gaps N21 and N22 (`ai/notes/design.md` §12). No `sorry`.

This module is what was left of the review skeleton (generalization plan, Phases 1–6) once every
entry point had moved into the library.
-/

namespace SciLeanReborn.GeneralizationTests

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

/-! ### The lawful norm classes (`GAP(N24)`)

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
    [LawfulRNorm X] (u v : X) : RNorm.rnorm (u - v) ≤ RNorm.rnorm u + RNorm.rnorm v := by
  have h := LawfulRNorm.rnorm_add_le u ((-1 : ℝ) • v)
  rwa [LawfulRNorm.rnorm_smul, neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h

theorem lawful_norm₂ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
    [AdjointSpace ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] (v : X) :
    RNorm.rnorm v ^ 2 = inner ℝ v v := by
  rw [LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ), norm₂_sq_eq_re_inner (𝕜 := ℝ)]; rfl

example (u v : ℝ^[I]) : RNorm.rnorm (u - v) ≤ RNorm.rnorm u + RNorm.rnorm v := lawful_sub_le u v
example (u v : ℝ^[I, J]) : RNorm.rnorm (u - v) ≤ RNorm.rnorm u + RNorm.rnorm v := lawful_sub_le u v
example (u v : ℝ^[I] × ℝ^[J]) : RNorm.rnorm (u - v) ≤ RNorm.rnorm u + RNorm.rnorm v :=
  lawful_sub_le u v
example (u v : ℂ^[I]) : RNorm.rnorm (u - v) ≤ RNorm.rnorm u + RNorm.rnorm v := lawful_sub_le u v
example (v : ℝ^[I]) : RNorm.rnorm v ^ 2 = inner ℝ v v := lawful_norm₂ v
example (v : ℝ^[I] × ℝ^[J]) : RNorm.rnorm v ^ 2 = inner ℝ v v := lawful_norm₂ v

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

end SciLeanReborn.GeneralizationTests
