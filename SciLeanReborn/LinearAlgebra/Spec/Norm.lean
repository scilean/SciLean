module

public import SciLeanReborn.Basic

/-!
# Spec: NumLean's `rnorm` on real tensors

-- GAP(N16): the Mathlib norm on `ℝ^[J]` is `√(∑ j, ‖x[j]‖²)`, which is not definitionally NumLean's
`RNorm.rnorm` (`ROps.sqrt` of `tensorDot`). `rnorm_eq_norm_tensor` proves that they are equal, so
`Spec` theorems stated with `‖·‖` apply to Impl code that computes `rnorm`. The same diamond holds
for the inner product: for `x y : ℝ^[J]`, `inner ℝ x y` elaborates to NumLean's `Tensor.instInner`
(`Tensor.dot`), not to the `InnerProductSpace` inner `∑ j, ⟪x[j], y[j]⟫` that `Orthonormal` and the
Mathlib-only Theory files use; `dot_eq_inner_tensor` proves that they are equal.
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

/-- At `ℝ`, NumLean's `Tensor.dot` of real tensors is the inner product of the
`InnerProductSpace ℝ ℝ^[J]` instance (`∑ j, ⟪x[j], y[j]⟫`), which is not definitionally
`Tensor.dot`. GAP(N16).
Proof: routine (`tensorDot_eq_sum'`, reindexing through `IndexType.equivFin`, as for
`rnorm_eq_norm_tensor`). -/
theorem dot_eq_inner_tensor (x y : ℝ^[J]) :
    Tensor.dot x y = @inner ℝ _ InnerProductSpace.toInner x y := by
  show _ = ∑ i : J, inner ℝ x[i] y[i]
  unfold Tensor.dot
  dsimp only
  rw [TensorRingOps.tensorDot_eq_sum']
  simp [Tensor.getElem_eq_get, Tensor.get]
  rw [← Equiv.sum_comp (IndexType.equivFin (I := J)).symm]
  simp only [Tensor.offset, HasFlatRepr.get, mul_one, IndexType.equivFin, IndexType.toFin_fromFin,
    Equiv.coe_fn_symm_mk]
  let g : ℕ → ℝ := fun k =>
    if h : k < nJ * 1 then VectorType.get x.data k h * VectorType.get y.data k h else 0
  calc _ = ∑ i : Fin (nJ * 1), g i := Fintype.sum_congr _ _ fun i => by
          simp only [g, show (i : ℕ) < nJ * 1 from i.2, dite_true]
          rfl
    _ = ∑ k ∈ Finset.range (nJ * 1), g k := Fin.sum_univ_eq_sum_range g _
    _ = ∑ k ∈ Finset.range nJ, g k := by rw [mul_one]
    _ = ∑ i : Fin nJ, g i := (Fin.sum_univ_eq_sum_range g _).symm
    _ = _ := Fintype.sum_congr _ _ fun i => by
          simp only [g, show (i : ℕ) < nJ * 1 by simp, dite_true]
          exact mul_comm _ _

/-- The squared Mathlib norm of a real tensor is the dot product of its `Fin nJ`-indexed vector
with itself (the norm of `Fin nJ → ℝ` is the sup norm, so this is the way to use the Euclidean
norm).
Proof: routine (`Tensor.norm_eq_sqrt_sum`, `Real.sq_sqrt`, reindexing through
`IndexType.equivFin`). -/
theorem norm_sq_eq_dotProduct (x : ℝ^[J]) :
    ‖x‖ ^ 2 = Tensor.finvecEquiv (K := ℝ) x ⬝ᵥ Tensor.finvecEquiv (K := ℝ) x := by
  rw [Tensor.norm_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  unfold dotProduct
  rw [← Equiv.sum_comp (IndexType.equivFin (I := J)).symm]
  refine Fintype.sum_congr _ _ fun k => ?_
  simp only [IndexType.equivFin, Equiv.coe_fn_symm_mk, Tensor.finvecEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
  rw [sq_abs, pow_two]

end SciLeanReborn.Spec.LinearAlgebra
