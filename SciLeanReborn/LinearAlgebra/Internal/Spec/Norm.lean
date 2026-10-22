module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Internal.Impl.InnerNorm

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
Proof: definitional (`rnorm x = sqrt (re ⟪x,x⟫)`). -/
theorem rnorm_eq_norm_tensor (x : ℝ^[J]) : RNorm.rnorm x = ‖x‖ := by
  rfl

/-- At `ℝ`, NumLean's `Tensor.dot` of real tensors is the inner product of the
`InnerProductSpace ℝ ℝ^[J]` instance. Proof: definitional (`inner := dot`). -/
theorem dot_eq_inner_tensor (x y : ℝ^[J]) :
    Tensor.dot x y = @inner ℝ _ InnerProductSpace.toInner x y := by
  rfl

/-- At `ℝ`, the Hilbert norm `innerNorm ℝ` of the Krylov methods of a real tensor is its Mathlib
norm (`innerNorm ℝ v = √(re ⟪v, v⟫)` with `re = id`). GAP(N16).
Proof: definitional (as `rnorm_eq_norm_tensor`). -/
theorem innerNorm_eq_norm_tensor (v : ℝ^[J]) :
    SciLeanReborn.Impl.LinearAlgebra.innerNorm ℝ v = ‖v‖ := by
  rfl

/-- At `ℝ`, `RCOps.re` is the identity.
Proof: definitional. -/
@[simp] theorem re_real (x : ℝ) : RCOps.re x = x := by
  rfl

/-- At `ℝ`, the inner product `inner ℝ` of `Inner ℝ ℝ^[J]` that the Impl code uses is the one of
the `InnerProductSpace ℝ ℝ^[J]` instance. GAP(N16).
Proof: definitional (`inner := dot`). -/
theorem inner_eq_inner_tensor (x y : ℝ^[J]) :
    (inner ℝ x y : ℝ) = @inner ℝ _ InnerProductSpace.toInner x y := by
  rfl

/-- `ℝ^[I]` is finite dimensional, through `Tensor.finvecEquiv`. GAP(N26): NumLean has no
`Module.Finite` instance on real tensors.
Proof: routine (`Module.Finite.equiv`). -/
-- GAP(N26): NumLean has no `Module.Finite ℝ (ℝ^[I])`; this local instance goes through `finvecEquiv`.
instance instFiniteDimensionalTensorReal : FiniteDimensional ℝ (ℝ^[J]) :=
  Module.Finite.equiv (Tensor.finvecEquiv (K := ℝ) (I := J) (X := ℝ)).symm

/-- `ℝ^[J]` has dimension `nJ`, through `Tensor.finvecEquiv`.
Proof: routine (`LinearEquiv.finrank_eq`, `Module.finrank_fin_fun`). -/
theorem finrank_tensor_real : Module.finrank ℝ (ℝ^[J]) = nJ := by
  rw [LinearEquiv.finrank_eq (Tensor.finvecEquiv (K := ℝ) (I := J) (X := ℝ))]
  simp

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

/-! ## The lawful norm classes (`GAP(N24)`)

`LawfulRNorm` and `LawfulRNormInner` (`SciLeanReborn/Basic.lean`) at real tensors `ℝ^[J]` (which
covers `ℝ^[I, J]`), nested real tensors `Tensor (ℝ^[J]) I`, products of lawful components and
`ℂ^[J]` (`LawfulRNorm` only). -- GAP(N24): local instances of the local classes, until NumLean has lawful norm classes. -/

section Lawful

open SciLeanReborn (LawfulRNorm LawfulRNormInner)

section Seminorm

variable {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [RNorm X ℝ] [LawfulRNorm X]

/-- A continuous seminorm is nonnegative: `0 = rnorm (v + (-1) • v) ≤ 2 * rnorm v`.
Proof: routine (`rnorm 0 = 0` by `rnorm_smul` at `c = 0`, then the triangle inequality). -/
theorem rnorm_nonneg_of_lawful (v : X) : 0 ≤ RNorm.rnorm v := by
  have h0 : RNorm.rnorm (0 : X) = 0 := by
    have := LawfulRNorm.rnorm_smul (0 : ℝ) (0 : X)
    rwa [zero_smul, abs_zero, zero_mul] at this
  have h := LawfulRNorm.rnorm_add_le v ((-1 : ℝ) • v)
  rw [LawfulRNorm.rnorm_smul, neg_one_smul, add_neg_cancel, h0] at h
  norm_num at h
  linarith

end Seminorm

/-- `ℝ^[J]` (so `ℝ^[I, J]`): `rnorm` is the Mathlib norm. GAP(N24).
Proof: routine (`rnorm_eq_norm_tensor`, `norm_add_le`, `norm_smul`, `continuous_norm`). -/
instance instLawfulRNormTensorReal : LawfulRNorm (ℝ^[J]) where
  rnorm_add_le u v := by simp only [rnorm_eq_norm_tensor]; exact norm_add_le u v
  rnorm_smul c v := by simp only [rnorm_eq_norm_tensor]; rw [norm_smul, Real.norm_eq_abs]
  continuous_rnorm := by
    have : (RNorm.rnorm : ℝ^[J] → ℝ) = fun w => ‖w‖ := funext rnorm_eq_norm_tensor
    rw [this]; exact continuous_norm

/-- `ℝ^[J]` (so `ℝ^[I, J]`): `rnorm` is the Hilbert norm of `Tensor.dot`. GAP(N24).
Proof: routine (`rnorm_eq_norm_tensor`, `norm₂_eq_norm`). -/
instance instLawfulRNormInnerTensorReal : LawfulRNormInner ℝ (ℝ^[J]) where
  rnorm_eq_norm₂ v := by rw [rnorm_eq_norm_tensor, norm₂_eq_norm]

/-- At `ℝ`, NumLean's `rnorm` of a nested real tensor `Tensor (ℝ^[J]) I` is its Mathlib norm.
GAP(N16). Proof: definitional (as `rnorm_eq_norm_tensor`). -/
theorem rnorm_eq_norm_tensor_nested {I : Type} {nI : ℕ} [IndexType I nI] (x : Tensor (ℝ^[J]) I) :
    RNorm.rnorm x = ‖x‖ := by
  rfl

/-- Nested real tensors `Tensor (ℝ^[J]) I`: `rnorm` is the Mathlib norm. GAP(N24).
Proof: routine (as `instLawfulRNormTensorReal`, with `rnorm_eq_norm_tensor_nested`). -/
instance instLawfulRNormTensorNested {I : Type} {nI : ℕ} [IndexType I nI] :
    LawfulRNorm (Tensor (ℝ^[J]) I) where
  rnorm_add_le u v := by simp only [rnorm_eq_norm_tensor_nested]; exact norm_add_le u v
  rnorm_smul c v := by simp only [rnorm_eq_norm_tensor_nested]; rw [norm_smul, Real.norm_eq_abs]
  continuous_rnorm := by
    have : (RNorm.rnorm : Tensor (ℝ^[J]) I → ℝ) = fun w => ‖w‖ :=
      funext rnorm_eq_norm_tensor_nested
    rw [this]; exact continuous_norm

/-- Nested real tensors `Tensor (ℝ^[J]) I`: `rnorm` is the Hilbert norm of `Tensor.dot`.
GAP(N24). Proof: routine (`rnorm_eq_norm_tensor_nested`, `norm₂_eq_norm`). -/
instance instLawfulRNormInnerTensorNested {I : Type} {nI : ℕ} [IndexType I nI] :
    LawfulRNormInner ℝ (Tensor (ℝ^[J]) I) where
  rnorm_eq_norm₂ v := by rw [rnorm_eq_norm_tensor_nested, norm₂_eq_norm]

/-- At `ℝ`, NumLean's `rnorm` of a complex tensor is its Mathlib norm (the bridge norm
`‖w‖ = requiv (rnorm w)`, read through `ℝ`). GAP(N16).
Proof: routine (`LawfulRNormOver.requiv_eq`). -/
theorem rnorm_eq_norm_complex (w : ℂ^[J]) : RNorm.rnorm w = ‖w‖ :=
  (LawfulRNormOver.requiv_eq (R := ℝ) (E := ℂ^[J]) _).symm

/-- `ℂ^[J]` over `ℝ`: `rnorm` is the Mathlib norm (`√(re ⟪w, w⟫)` with the Hermitian product).
Only `LawfulRNorm`: the quadrature bounds are tested there. GAP(N24).
Proof: routine (as `instLawfulRNormTensorReal`, with `rnorm_eq_norm_complex`). -/
instance instLawfulRNormTensorComplex : LawfulRNorm (ℂ^[J]) where
  rnorm_add_le u v := by simp only [rnorm_eq_norm_complex]; exact norm_add_le u v
  rnorm_smul c v := by simp only [rnorm_eq_norm_complex]; rw [norm_smul, Real.norm_eq_abs]
  continuous_rnorm := by
    have : (RNorm.rnorm : ℂ^[J] → ℝ) = fun w => ‖w‖ := funext rnorm_eq_norm_complex
    rw [this]; exact continuous_norm

/-- Products of lawful components, with NumLean's L2 `instRNormProd`
`rnorm x = √(rnorm x.1² + rnorm x.2²)`. GAP(N24).
Proof: routine (Minkowski in `ℝ²`, `NumLean.sqrt_sq_add_sq_le`; `rnorm_nonneg_of_lawful`). -/
instance instLawfulRNormProd {X Y : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [RNorm X ℝ] [LawfulRNorm X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [RNorm Y ℝ] [LawfulRNorm Y] : LawfulRNorm (X × Y) where
  rnorm_add_le u v := by
    rw [rnorm_prod_def, rnorm_prod_def, rnorm_prod_def]
    change Real.sqrt _ ≤ Real.sqrt _ + Real.sqrt _
    simp only [← sq]
    exact sqrt_sq_add_sq_le (rnorm_nonneg_of_lawful _) (rnorm_nonneg_of_lawful _)
      (rnorm_nonneg_of_lawful _) (rnorm_nonneg_of_lawful _) (rnorm_nonneg_of_lawful _)
      (rnorm_nonneg_of_lawful _) (LawfulRNorm.rnorm_add_le _ _) (LawfulRNorm.rnorm_add_le _ _)
  rnorm_smul c v := by
    rw [rnorm_prod_def, rnorm_prod_def, Prod.smul_fst, Prod.smul_snd, LawfulRNorm.rnorm_smul,
      LawfulRNorm.rnorm_smul]
    change Real.sqrt _ = |c| * Real.sqrt _
    rw [show |c| * RNorm.rnorm v.1 * (|c| * RNorm.rnorm v.1) + |c| * RNorm.rnorm v.2 *
        (|c| * RNorm.rnorm v.2) = (|c| * |c|) * (RNorm.rnorm v.1 * RNorm.rnorm v.1 +
        RNorm.rnorm v.2 * RNorm.rnorm v.2) by ring,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (abs_nonneg c)]
  continuous_rnorm := by
    have h : (RNorm.rnorm : X × Y → ℝ) = fun x => Real.sqrt
        (RNorm.rnorm x.1 * RNorm.rnorm x.1 + RNorm.rnorm x.2 * RNorm.rnorm x.2) :=
      funext fun x => rnorm_prod_def x
    have hX := LawfulRNorm.continuous_rnorm (X := X)
    have hY := LawfulRNorm.continuous_rnorm (X := Y)
    rw [h]
    exact Real.continuous_sqrt.comp
      (((hX.comp continuous_fst).mul (hX.comp continuous_fst)).add
        ((hY.comp continuous_snd).mul (hY.comp continuous_snd)))

/-- Products of lawful components whose inner products are nonnegative on the diagonal
(`AdjointSpace`), with the L2 `instRNormProd` and the sum `instInnerProd`. GAP(N24).
Proof: routine (`norm₂_sq_eq_re_inner` on the components; the computation of
`requiv_rnorm_prod_eq_norm₂` without its `requiv`). -/
instance instLawfulRNormInnerProd {𝕜 : Type} [RCLike 𝕜] {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Inner 𝕜 X] [AdjointSpace 𝕜 X] [RNorm X ℝ] [LawfulRNormInner 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Inner 𝕜 Y] [AdjointSpace 𝕜 Y] [RNorm Y ℝ]
    [LawfulRNormInner 𝕜 Y] : LawfulRNormInner 𝕜 (X × Y) where
  rnorm_eq_norm₂ v := by
    rw [rnorm_prod_def]
    change Real.sqrt _ = Real.sqrt _
    rw [LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := 𝕜) v.1, LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := 𝕜) v.2,
      ← sq, ← sq, norm₂_sq_eq_re_inner, norm₂_sq_eq_re_inner]
    change _ = Real.sqrt (RCLike.re (inner 𝕜 v.1 v.1 + inner 𝕜 v.2 v.2))
    rw [map_add]

end Lawful

end SciLeanReborn.Spec.LinearAlgebra
