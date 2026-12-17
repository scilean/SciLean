/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spec: tensors at the coordinates `Fin n`

The Theory modules and the flat kernels are indexed by `Fin n`. At a general index type `I`, a
matrix tensor is read there as `(Tensor.matrixEquiv A).submatrix fromFin fromFin`, a vector as
`Tensor.linearEquivFun x ∘ fromFin`. The first lemmas move the product of `A *ᵥ x` and `A *ᵥ B`,
and the
injectivity of the entries, to these coordinates. The bridge lemmas at the end relate the readings
at `I` of the public specifications to these: products, triangularity, invertibility, determinant,
symmetry, definiteness and orthogonality.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra

open NumLean

variable {I J L : Type} {nI nJ nL : ℕ} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

/-- A real tensor is determined by its entries at the coordinates `fromFin`.
Proof: routine (`fromFin` is surjective). -/
theorem eq_of_linearEquivFun_comp_fromFin {x y : ℝ^[I]}
    (h : Tensor.linearEquivFun (K := ℝ) x ∘ fromFin = Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) :
    x = y := by
  apply (Tensor.linearEquivFun (K := ℝ) (I := I) (X := ℝ)).injective
  funext i
  simpa using congrFun h (toFin i)

/-- Rebuilding a real tensor from its entries at the coordinates `fromFin` gives it back.
Proof: routine (entrywise). -/
@[simp] theorem ofFn_linearEquivFun_comp_toFin (x : ℝ^[I]) :
    Tensor.ofFn ((Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) ∘ toFin) = x := by
  apply (Tensor.linearEquivFun (K := ℝ) (I := I) (X := ℝ)).injective
  funext i
  simp

/-- The entries of `x - y` at the coordinates `fromFin`. Proof: `map_sub`. -/
theorem linearEquivFun_sub_comp (x y : ℝ^[I]) :
    Tensor.linearEquivFun (K := ℝ) (x - y) ∘ fromFin =
      Tensor.linearEquivFun (K := ℝ) x ∘ fromFin - Tensor.linearEquivFun (K := ℝ) y ∘ fromFin := by
  rw [map_sub]
  rfl

/-- `A *ᵥ x` at the coordinates `fromFin` is the Mathlib product of the readings of `A` and `x`.
Proof: routine (`Tensor.Lemmas.matrixEquiv_mulVec`, `IndexType.sum_fromFin`). -/
theorem linearEquivFun_mulVec_comp (A : ℝ^[I, J]) (x : ℝ^[J]) :
    Tensor.linearEquivFun (K := ℝ) (A *ᵥ x) ∘ fromFin =
      ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).mulVec
        (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) := by
  let := IndexType.fintype J
  funext i
  simp only [Function.comp_apply, Tensor.Lemmas.matrixEquiv_mulVec, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]
  exact (IndexType.sum_fromFin fun j : J =>
    Tensor.matrixEquiv (K := ℝ) A (fromFin i) j * Tensor.linearEquivFun (K := ℝ) x j).symm

/-- `A *ᵥ B` at the coordinates `fromFin` is the Mathlib product of the readings of `A` and `B`.
Proof: routine (`Tensor.Lemmas.matrixEquiv_mul`, `IndexType.sum_fromFin`). -/
theorem matrixEquiv_matMul_submatrix (A : ℝ^[I, J]) (B : ℝ^[J, L]) :
    (Tensor.matrixEquiv (K := ℝ) (A *ᵥ B)).submatrix fromFin fromFin =
      (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *
        (Tensor.matrixEquiv (K := ℝ) B).submatrix fromFin fromFin := by
  let := IndexType.fintype J
  ext i l
  simp only [Tensor.Lemmas.matrixEquiv_mul, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (IndexType.sum_fromFin fun j : J =>
    Tensor.matrixEquiv (K := ℝ) A (fromFin i) j * Tensor.matrixEquiv (K := ℝ) B j (fromFin l)).symm

/-! ### Reading statements at `I`

The public specifications read a matrix tensor directly as `Tensor.matrixEquiv A : Matrix I J ℝ`;
the
Theory modules read it at `Fin`, through `submatrix fromFin fromFin`. These lemmas move between
them. -/

section Bridge

variable {I J L : Type} {nI nJ nL : ℕ} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

/-- A matrix is determined by its reading at `Fin`. Proof: `fromFin` is surjective. -/
theorem submatrix_fromFin_inj {A B : Matrix I J ℝ} :
    A.submatrix fromFin fromFin = B.submatrix fromFin fromFin ↔ A = B := by
  constructor
  · intro h
    ext i j
    simpa using congrFun₂ h (toFin i) (toFin j)
  · rintro rfl
    rfl

/-- The reading at `Fin` of a product. Proof: `Matrix.submatrix_mul_equiv`. -/
theorem submatrix_fromFin_mul [Fintype J] (A : Matrix I J ℝ) (B : Matrix J L ℝ) :
    (A * B).submatrix fromFin fromFin =
      A.submatrix fromFin fromFin * B.submatrix fromFin fromFin :=
  (Matrix.submatrix_mul_equiv A B fromFin (IndexType.equivFin (I := J)).symm fromFin).symm

/-- The reading at `Fin` of `A B Cᵀ`. Proof: `submatrix_fromFin_mul` twice. -/
theorem submatrix_fromFin_mul_mul_transpose [Fintype J] (A : Matrix I J ℝ) (B : Matrix J J ℝ)
    (C : Matrix L J ℝ) :
    (A * B * C.transpose).submatrix fromFin fromFin =
      A.submatrix fromFin fromFin * B.submatrix fromFin fromFin *
        (C.submatrix fromFin fromFin).transpose :=
  (submatrix_fromFin_mul _ _).trans (congrArg (· * _) (submatrix_fromFin_mul _ _))

/-- The reading at `Fin` of `Qᵀ A Q - T`. Proof: `submatrix_fromFin_mul` twice. -/
theorem submatrix_fromFin_transpose_mul_mul_sub [Fintype I] (Q A T : Matrix I I ℝ) :
    (Q.transpose * A * Q - T).submatrix fromFin fromFin =
      (Q.submatrix fromFin fromFin).transpose * A.submatrix fromFin fromFin *
        Q.submatrix fromFin fromFin - T.submatrix fromFin fromFin := by
  change (Q.transpose * A * Q).submatrix fromFin fromFin - T.submatrix fromFin fromFin = _
  rw [submatrix_fromFin_mul, submatrix_fromFin_mul]
  rfl

/-- The reading at `Fin` of the identity. Proof: `Matrix.submatrix_one_equiv`. -/
theorem submatrix_fromFin_one [DecidableEq I] :
    (1 : Matrix I I ℝ).submatrix fromFin fromFin = 1 :=
  Matrix.submatrix_one_equiv (IndexType.equivFin (I := I)).symm

/-- Upper triangular at `Fin` is block triangular at `toFin`. Proof: entrywise. -/
theorem isUpperTriangular_submatrix_iff (A : Matrix I I ℝ) :
    (A.submatrix fromFin fromFin).IsUpperTriangular ↔ A.BlockTriangular toFin := by
  constructor
  · intro h i j hij
    simpa using h (i := toFin i) (j := toFin j) hij
  · intro h i j hij
    exact h (by simpa using hij)

/-- Lower triangular at `Fin` is block triangular at the reversed `toFin`. Proof: entrywise. -/
theorem isLowerTriangular_submatrix_iff (A : Matrix I I ℝ) :
    (A.submatrix fromFin fromFin).IsLowerTriangular ↔
      A.BlockTriangular (OrderDual.toDual ∘ toFin) := by
  constructor
  · intro h i j hij
    simpa using h (i := toFin i) (j := toFin j) hij
  · intro h i j hij
    exact h (by simpa using hij)

/-- Invertibility does not depend on the reading. Proof: `Matrix.isUnit_submatrix_equiv`. -/
theorem isUnit_submatrix_fromFin_iff [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    IsUnit (A.submatrix fromFin fromFin) ↔ IsUnit A :=
  Matrix.isUnit_submatrix_equiv (IndexType.equivFin (I := I)).symm
    (IndexType.equivFin (I := I)).symm

/-- The determinant does not depend on the reading. Proof: `Matrix.det_submatrix_equiv_self`. -/
theorem det_submatrix_fromFin [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    (A.submatrix fromFin fromFin).det = A.det :=
  Matrix.det_submatrix_equiv_self (IndexType.equivFin (I := I)).symm A

/-- Symmetry does not depend on the reading. Proof: `Matrix.IsSymm.submatrix` both ways. -/
theorem isSymm_submatrix_fromFin_iff (A : Matrix I I ℝ) :
    (A.submatrix fromFin fromFin).IsSymm ↔ A.IsSymm := by
  constructor
  · intro h
    have := congrArg (fun M : Matrix (Fin nI) (Fin nI) ℝ => M.submatrix (toFin (I := I)) (toFin (I
      := I))) h
    ext i j
    simpa [Matrix.IsSymm] using congrFun₂ this i j
  · exact fun h => h.submatrix fromFin

/-- Positive definiteness does not depend on the reading. Proof: `Matrix.PosDef.submatrix`
both ways. -/
theorem posDef_submatrix_fromFin_iff (A : Matrix I I ℝ) :
    (A.submatrix fromFin fromFin).PosDef ↔ A.PosDef := by
  constructor
  · intro h
    have := h.submatrix (e := toFin (I := I)) (IndexType.equivFin (I := I)).injective
    convert this using 1
    ext i j
    simp
  · exact fun h => h.submatrix (IndexType.equivFin (I := I)).symm.injective

/-- Orthogonality does not depend on the reading. Proof: `Matrix.mem_orthogonalGroup_iff` and the
readings of the product and the identity. -/
theorem mem_orthogonalGroup_submatrix_iff [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    A.submatrix fromFin fromFin ∈ Matrix.orthogonalGroup (Fin nI) ℝ ↔
      A ∈ Matrix.orthogonalGroup I ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff (Fin nI) ℝ, Matrix.mem_orthogonalGroup_iff I ℝ,
    Matrix.transpose_submatrix, ← submatrix_fromFin_mul, ← submatrix_fromFin_one (I := I),
    submatrix_fromFin_inj]

/-- Injectivity of `x ↦ A x` does not depend on the reading.
Proof: `Matrix.submatrix_mulVec_equiv`. -/
theorem mulVec_injective_submatrix_iff [Fintype J] (A : Matrix I J ℝ) :
    Function.Injective (A.submatrix fromFin fromFin).mulVec ↔ Function.Injective A.mulVec := by
  have hmv : ∀ v : Fin nJ → ℝ, (A.submatrix fromFin fromFin).mulVec v =
      A.mulVec (v ∘ toFin) ∘ fromFin := fun v =>
    Matrix.submatrix_mulVec_equiv A v fromFin (IndexType.equivFin (I := J)).symm
  constructor
  · intro h v w hvw
    have := h (a₁ := v ∘ fromFin) (a₂ := w ∘ fromFin) (by
      rw [hmv, hmv]
      have hc : ∀ u : J → ℝ, u ∘ fromFin ∘ toFin = u := fun u => by
        funext j
        simp
      simp only [Function.comp_assoc, hc, hvw])
    funext j
    simpa using congrFun this (toFin j)
  · intro h v w hvw
    rw [hmv, hmv] at hvw
    have := h ((Function.Surjective.injective_comp_right
      (IndexType.equivFin (I := I)).symm.surjective) hvw)
    funext j
    simpa using congrFun this (fromFin j)

end Bridge

end SciLean.Spec.LinearAlgebra
