module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Internal.Impl.InnerNorm

/-!
# Spec: NumLean's norm `‖x‖₂` on real tensors

The Mathlib norm on `ℝ^[J]` is definitionally NumLean's `‖·‖₂` (`‖·‖₂`; `rnorm_eq_norm_tensor`,
`rfl`), so `Spec` theorems stated with `‖·‖` apply to Impl code that computes `‖·‖₂`. For `x y : ℝ^[J]`,
`inner ℝ x y` is NumLean's `Tensor.dot`, also definitionally the `InnerProductSpace` inner that
`Orthonormal` and the Mathlib-only Theory files use (`dot_eq_inner_tensor`).
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra

open NumLean

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- At `ℝ`, NumLean's `‖·‖₂` of a real tensor is its Mathlib norm.
Proof: definitional (`‖x‖₂ = sqrt (re ⟪x,x⟫)`). -/
theorem rnorm_eq_norm_tensor (x : ℝ^[J]) : ‖x‖₂ = ‖x‖ := by
  rfl

/-- At `ℝ`, NumLean's `rnormSq` of a real tensor is the square of its Mathlib norm.
Proof: routine (`LawfulRNorm.rnorm_sq`). -/
theorem rnormSq_eq_norm_sq_tensor (x : ℝ^[J]) : ‖x‖₂² = ‖x‖ ^ 2 :=
  (LawfulRNorm.rnorm_sq x).symm

/-- At `ℝ`, NumLean's `Tensor.dot` of real tensors is the inner product of the
`InnerProductSpace ℝ ℝ^[J]` instance. Proof: definitional (`inner := dot`). -/
theorem dot_eq_inner_tensor (x y : ℝ^[J]) :
    Tensor.dot x y = @inner ℝ _ InnerProductSpace.toInner x y := by
  rfl

/-- At `ℝ`, the Hilbert norm `innerNorm ℝ` of the Krylov methods of a real tensor is its Mathlib
norm (`innerNorm ℝ v = √(re ⟪v, v⟫)` with `re = id`).
Proof: definitional (as `rnorm_eq_norm_tensor`). -/
theorem innerNorm_eq_norm_tensor (v : ℝ^[J]) :
    SciLean.Impl.LinearAlgebra.innerNorm ℝ v = ‖v‖ := by
  rfl

/-- At `ℝ`, `RCOps.re` is the identity.
Proof: definitional. -/
@[simp] theorem re_real (x : ℝ) : RCOps.re x = x := by
  rfl

/-- At `ℝ`, the inner product `inner ℝ` of `Inner ℝ ℝ^[J]` that the Impl code uses is the one of
the `InnerProductSpace ℝ ℝ^[J]` instance.
Proof: definitional (`inner := dot`). -/
theorem inner_eq_inner_tensor (x y : ℝ^[J]) :
    (inner ℝ x y : ℝ) = @inner ℝ _ InnerProductSpace.toInner x y := by
  rfl

/-- The squared Mathlib norm of a real tensor is the dot product of its `Fin nJ`-indexed vector
with itself (the norm of `Fin nJ → ℝ` is the sup norm, so this is the way to use the Euclidean
norm).
Proof: routine (`Tensor.Lemmas.norm_eq_sqrt_sum`, `Real.sq_sqrt`, `IndexType.sum_fromFin`). -/
theorem norm_sq_eq_dotProduct (x : ℝ^[J]) :
    ‖x‖ ^ 2 = (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) ⬝ᵥ
      (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) := by
  let := IndexType.fintype J
  rw [Tensor.Lemmas.norm_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  unfold dotProduct
  rw [← IndexType.sum_fromFin]
  refine Fintype.sum_congr _ _ fun k => ?_
  simp only [Function.comp_apply, Tensor.Lemmas.linearEquivFun_apply, Real.norm_eq_abs]
  rw [sq_abs, pow_two]

/-- At `ℝ`, NumLean's `‖·‖₂` of a nested real tensor `Tensor (ℝ^[J]) I` is its Mathlib norm.
Proof: definitional (as `rnorm_eq_norm_tensor`). -/
theorem rnorm_eq_norm_tensor_nested {I : Type} {nI : ℕ} [IndexType I nI] (x : Tensor (ℝ^[J]) I) :
    ‖x‖₂ = ‖x‖ := by
  rfl

/-- At `ℝ`, NumLean's `‖·‖₂` of a complex tensor is its Mathlib norm (the bridge norm
`‖w‖ = toReal ‖w‖₂`, read through `ℝ`).
Proof: definitional. -/
theorem rnorm_eq_norm_complex (w : ℂ^[J]) : ‖w‖₂ = ‖w‖ := rfl

end SciLean.Spec.LinearAlgebra
