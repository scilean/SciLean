module

public import SciLeanReborn.ODE.Internal.Impl.Vec

/-!
# Spec: in-place vector helpers at `ℝ`

`axpy a x y = y + a • x` and `copyInto x dst = x` at `ℝ`, componentwise: NumLean's
`get_tensorAxpy_id` and `get_copySlice` for the kernels, `Tensor.getElem_add` and
`Tensor.getElem_smul` for the right-hand side.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean Tensor

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `axpy` is `y + a • x`. Proof: routine (componentwise through the flat view,
`get_tensorAxpy_id`). -/
theorem axpy_eq (a : ℝ) (x y : ℝ^[I]) : Impl.ODE.axpy a x y = y + a • x := by
  apply Tensor.ext
  intro i
  have hi : ((toFin i).1 : ℕ) < nI * 1 := by have := (toFin i).2; omega
  have e : (Impl.ODE.axpy a x y)[i] = (TensorRingOps.tensorAxpy a x.flat (Layout.id h(nI * 1))
      y.flat (Layout.id h(nI * 1)) (FinHTupleMap.injective_id h(nI * 1)))[(toFin i).1]'hi := rfl
  have ex : x[i] = x.flat[(toFin i).1]'hi := rfl
  have ey : y[i] = y.flat[(toFin i).1]'hi := rfl
  rw [e, TensorRingOps.get_tensorAxpy_id, Tensor.getElem_add, Tensor.getElem_smul, ex, ey,
    smul_eq_mul]

/-- `copyInto` is `x`, whatever `dst` holds. Proof: routine (componentwise through the flat view,
`getElem_copySlice`). -/
theorem copyInto_eq (x dst : ℝ^[I]) : Impl.ODE.copyInto x dst = x := by
  apply Tensor.ext
  intro i
  have hi : ((toFin i).1 : ℕ) < nI * 1 := by have := (toFin i).2; omega
  have e : (Impl.ODE.copyInto x dst)[i] = (TensorType.copySlice x.flat (Layout.id h(nI * 1))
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

end SciLeanReborn.Spec.ODE
