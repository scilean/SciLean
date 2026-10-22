module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Internal.Impl.Step

/-!
# Spec: in-place vector helpers at `ℝ`

`Axpy.axpy a x y = y + a • x` at `ℝ` (NumLean's `LawfulAxpy`) and `CopyInto.copyInto x dst = x`
at `ℝ`, componentwise: `getElem_copySlice` for the copy. The second is the `LawfulCopyInto`
instance at `ℝ^[I]`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean Tensor

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The `Axpy` instance of `R^[I]` that generic code finds from `[RealModelOps R Rs]`, as a term:
its `Star R` comes from `RCOps`, not from Mathlib, so `axpy_eq` is stated for it to match the
instance in `Impl` code at `R := ℝ`, which is the same term. -/
abbrev axpyInst {R Rs : Type} [RealModelOps R Rs] : Axpy R (R^[I]) := inferInstance

/-- `Axpy.axpy` is `y + a • x`. Proof: routine (`LawfulAxpy.axpy_eq`, `add_comm`). -/
theorem axpy_eq (a : ℝ) (x y : ℝ^[I]) : @Axpy.axpy ℝ (ℝ^[I]) axpyInst a x y = y + a • x :=
  (LawfulAxpy.axpy_eq a x y).trans (add_comm _ _)

/-- `CopyInto.copyInto` is `x`, whatever `dst` holds. Proof: routine (componentwise through the
flat view, `getElem_copySlice`). -/
instance : LawfulCopyInto (ℝ^[I]) where
  copyInto_eq x dst := by
    apply Tensor.ext
    intro i
    have hi : ((toFin i).1 : ℕ) < nI * 1 := by have := (toFin i).2; omega
    have e : (CopyInto.copyInto x dst)[i] = (TensorType.copySlice x.flat (Layout.id h(nI * 1))
        dst.flat (Layout.id h(nI * 1)) (FinHTupleMap.injective_id h(nI * 1)))[(toFin i).1]'hi := rfl
    have ex : x[i] = x.flat[(toFin i).1]'hi := rfl
    have hmem : ((toFin i).1 : ℕ) ∈ (Layout.id h(nI * 1)).rangeNat :=
      ⟨⟨h((toFin i).1), by simp⟩, by simp⟩
    have hinv : (↑((Layout.id h(nI * 1)).rangeNatInv (toFin i).1 hmem).val : ℕ) = (toFin i).1 := by
      simpa using (Layout.id h(nI * 1)).eval_rangeNatInv (toFin i).1 hmem
    rw [e, TensorType.getElem_copySlice]
    simp only [hmem, ↓reduceDIte]
    rw [ex]
    simp [hinv]

/-- `CopyInto.copyInto` is `x`. -/
theorem copyInto_eq (x dst : ℝ^[I]) : CopyInto.copyInto x dst = x :=
  LawfulCopyInto.copyInto_eq x dst

/-- At a general state `X` with the Mathlib structure and a lawful `Axpy ℝ X`, `Axpy.axpy` is
`y + a • x`. Proof: routine (`LawfulAxpy.axpy_eq`, `add_comm`). -/
theorem axpy_eq_add_smul {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
    (a : ℝ) (x y : X) : Axpy.axpy a x y = y + a • x :=
  (LawfulAxpy.axpy_eq a x y).trans (add_comm _ _)

/-- The copy by value is lawful: `copyInto x dst = x` by `rfl`. -/
theorem copyByValue_lawful (X : Type) : @LawfulCopyInto X Impl.ODE.copyByValue :=
  @LawfulCopyInto.mk X Impl.ODE.copyByValue fun _ _ => rfl

/-- Two lawful `CopyInto` instances of the same type are equal: `CopyInto` is the one function
`copyInto`, and both are `fun x _ => x`. So the copy by value of the pure solvers is the tensor
instance of the in-place ones at `ℝ^[I]`. Proof: routine (`LawfulCopyInto.copyInto_eq`). -/
theorem copyInto_ext {X : Type} (i j : CopyInto X) (hi : @LawfulCopyInto X i)
    (hj : @LawfulCopyInto X j) : i = j := by
  have e : ∀ x dst : X, i.copyInto x dst = j.copyInto x dst := fun x dst =>
    (@LawfulCopyInto.copyInto_eq X i hi x dst).trans
      (@LawfulCopyInto.copyInto_eq X j hj x dst).symm
  cases i with | mk f =>
  cases j with | mk g =>
  congr
  funext x dst
  exact e x dst

/-- The copy by value is the tensor `CopyInto` at `ℝ^[I]`. -/
theorem copyByValue_eq_tensor :
    (Impl.ODE.copyByValue : CopyInto (ℝ^[I])) = (inferInstance : CopyInto (ℝ^[I])) :=
  copyInto_ext _ _ (copyByValue_lawful _) inferInstance

end SciLeanReborn.Spec.ODE
