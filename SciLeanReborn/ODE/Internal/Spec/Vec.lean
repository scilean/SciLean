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

/-- `axpy` is `y + a • x`. Proof: routine (componentwise, `get_tensorAxpy_id`). -/
theorem axpy_eq (a : ℝ) (x y : ℝ^[I]) : Impl.ODE.axpy a x y = y + a • x := by
  apply Tensor.ext
  intro i
  apply HasFlatRepr.ext (Ks := Vector ℝ)
  intro j hj
  rw [Tensor.getElem_add, Tensor.getElem_smul]
  simp [Impl.ODE.axpy, - TensorRingOps.get_tensorAxpy, TensorRingOps.get_tensorAxpy_id,
    HasFlatRepr.LawfulAdd.getComp_add]
  obtain rfl : j = 0 := by omega
  have h1 : HasFlatRepr.getComp (Vector ℝ) (a * x[i]) 0 hj = a * x[i] := rfl
  have h2 : HasFlatRepr.getComp (Vector ℝ) x[i] 0 hj = x[i] := rfl
  rw [h1, ← h2, Tensor.getComp_getElem_eq_get]
  simp

/-- `copyInto` is `x`, whatever `dst` holds. Proof: routine (componentwise, `get_copySlice`). -/
theorem copyInto_eq (x dst : ℝ^[I]) : Impl.ODE.copyInto x dst = x := by
  apply Tensor.ext
  intro i
  apply HasFlatRepr.ext (Ks := Vector ℝ)
  intro j hj
  obtain rfl : j = 0 := by omega
  rw [Tensor.getComp_getElem_eq_get, Tensor.getComp_getElem_eq_get]
  have hmem : ((toFin i).1 : ℕ) ∈ (Layout.id h(nI * 1)).rangeNat :=
    ⟨⟨h((toFin i).1), by simp⟩, by simp⟩
  have hinv : (↑((Layout.id h(nI * 1)).rangeNatInv (toFin i).1 hmem).val : ℕ) = (toFin i).1 := by
    simpa using (Layout.id h(nI * 1)).eval_rangeNatInv (toFin i).1 hmem
  simp [Impl.ODE.copyInto, hmem, hinv]

end SciLeanReborn.Spec.ODE
