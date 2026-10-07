module

public import SciLeanReborn.Basic

/-!
# Spec: NumLean's `rnorm` on real tensors

-- GAP(N16): the Mathlib norm on `ℝ^[J]` is `√(∑ j, ‖x[j]‖²)`, which is not definitionally NumLean's
`RNorm.rnorm` (`ROps.sqrt` of `tensorDot`). `rnorm_eq_norm_tensor` proves that they are equal, so
`Spec` theorems stated with `‖·‖` apply to Impl code that computes `rnorm`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- At `ℝ`, NumLean's `rnorm` of a real tensor is its Mathlib norm. GAP(N16).
Proof: routine (`tensorDot_eq_sum'`, reindexing through `IndexType.equivFin`). -/
theorem rnorm_eq_norm_tensor (x : ℝ^[J]) : RNorm.rnorm x = ‖x‖ := by
  rw [Tensor.norm_eq_sqrt_sum]
  unfold RNorm.rnorm Tensor.instRNorm
  dsimp only
  rw [TensorRingOps.tensorDot_eq_sum']
  change Real.sqrt _ = _
  simp [Tensor.getElem_eq_get, Tensor.get]
  congr 1
  simp only [Tensor.offset, HasFlatRepr.get, mul_one, pow_two]
  rw [← Equiv.sum_comp (IndexType.equivFin (I := J)).symm]
  simp only [IndexType.equivFin, IndexType.toFin_fromFin, Equiv.coe_fn_symm_mk]
  let g : ℕ → ℝ := fun k =>
    if h : k < nJ * 1 then VectorType.get x.data k h * VectorType.get x.data k h else 0
  calc _ = ∑ i : Fin (nJ * 1), g i := Fintype.sum_congr _ _ fun i => by
          simp only [g, show (i : ℕ) < nJ * 1 from i.2, dite_true]
          rfl
    _ = ∑ k ∈ Finset.range (nJ * 1), g k := Fin.sum_univ_eq_sum_range g _
    _ = ∑ k ∈ Finset.range nJ, g k := by rw [mul_one]
    _ = ∑ i : Fin nJ, g i := (Fin.sum_univ_eq_sum_range g _).symm
    _ = _ := Fintype.sum_congr _ _ fun i => by
          simp only [g, show (i : ℕ) < nJ * 1 by simp, dite_true]

end SciLeanReborn.Spec.LinearAlgebra
