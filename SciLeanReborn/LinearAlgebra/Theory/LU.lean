module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Basic.Real.Basic

/-!
# Theory: the determinant from an LU factorization

If `P A = L U` with `L` unit lower triangular and `U` upper triangular, where the row map `σ` of
`P` is a permutation (`(P A) i j = A (σ i) j`), then `det A = sign σ · ∏ U i i`
(`det_eq_of_lu`). Mathlib only: no NumLean.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.LU

/-- The determinant from a pivoted LU factorization: if `L * U = A.submatrix σ id` with `L` lower
triangular with ones on the diagonal and `U` upper triangular, then
`det A = sign σ * ∏ i, U i i`.
Proof: routine (`Matrix.det_permute`, `Matrix.det_mul`, `Matrix.det_of_isLowerTriangular`,
`Matrix.det_of_isUpperTriangular`, `sign σ * sign σ = 1`). -/
theorem det_eq_of_lu {n : ℕ} (σ : Equiv.Perm (Fin n)) (A L U : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsLowerTriangular) (hL1 : ∀ i, L i i = 1) (hU : U.IsUpperTriangular)
    (h : L * U = A.submatrix σ id) :
    A.det = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, U i i := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_permute] at h1
  rw [Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU] at h1
  simp only [hL1, Finset.prod_const_one, one_mul] at h1
  rw [h1, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
  simp
