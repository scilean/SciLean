module

public import SciLean.Basic

/-!
# Spec: tensors at the coordinates `Fin n`

The Theory modules and the flat kernels are indexed by `Fin n`. At a general index type `I`, a
matrix tensor is read there as `(Tensor.matrixEquiv A).submatrix fromFin fromFin`, a vector as
`Tensor.linearEquivFun x ∘ fromFin`. These lemmas move the product of `A *ᵥ x` and `A *ᵥ B`, and the
injectivity of the entries, to these coordinates.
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
Proof: routine (`Tensor.matrixEquiv_mulVec`, `IndexType.sum_fromFin`). -/
theorem linearEquivFun_mulVec_comp (A : ℝ^[I, J]) (x : ℝ^[J]) :
    Tensor.linearEquivFun (K := ℝ) (A *ᵥ x) ∘ fromFin =
      ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).mulVec
        (Tensor.linearEquivFun (K := ℝ) x ∘ fromFin) := by
  funext i
  simp only [Function.comp_apply, Tensor.matrixEquiv_mulVec, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]
  exact (IndexType.sum_fromFin fun j : J =>
    Tensor.matrixEquiv (K := ℝ) A (fromFin i) j * Tensor.linearEquivFun (K := ℝ) x j).symm

/-- `A *ᵥ B` at the coordinates `fromFin` is the Mathlib product of the readings of `A` and `B`.
Proof: routine (`Tensor.matrixEquiv_mul`, `IndexType.sum_fromFin`). -/
theorem matrixEquiv_matMul_submatrix (A : ℝ^[I, J]) (B : ℝ^[J, L]) :
    (Tensor.matrixEquiv (K := ℝ) (A *ᵥ B)).submatrix fromFin fromFin =
      (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *
        (Tensor.matrixEquiv (K := ℝ) B).submatrix fromFin fromFin := by
  ext i l
  simp only [Tensor.matrixEquiv_mul, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (IndexType.sum_fromFin fun j : J =>
    Tensor.matrixEquiv (K := ℝ) A (fromFin i) j * Tensor.matrixEquiv (K := ℝ) B j (fromFin l)).symm

end SciLean.Spec.LinearAlgebra
