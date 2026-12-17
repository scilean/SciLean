/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Direct
public import SciLean.LinearAlgebra.Eigen
public import SciLean.LinearAlgebra.Internal.Spec.LU
public import SciLean.LinearAlgebra.Internal.Spec.Schur
public import SciLean.LinearAlgebra.Internal.Spec.SVD

/-!
# Spec: the guarantees of LU, Schur and SVD at a general index type

The specifications of `Internal/Spec/LU`, `Schur` and `SVD` read the matrices at the coordinates
`Fin n`. These restate them at the index type `I` of the public functions, through the bridge
lemmas of `FinCoords`. The public theorems of `DirectSpec` and `EigenSpec` are these.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra

open NumLean SciLean.LinearAlgebra

variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- `LU.factor_spec` at the index type `I`. -/
theorem LU.factor_spec_index [Fintype I] (A : ℝ^[I, I]) (f : LU ℝ I) (h : SciLean.LinearAlgebra.LU.factor A = some f) :
    Function.Bijective (SciLean.LinearAlgebra.LU.rowPerm f) ∧
      (Tensor.matrixEquiv (K := ℝ) (SciLean.LinearAlgebra.LU.lower f)).BlockTriangular (OrderDual.toDual ∘ toFin) ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (SciLean.LinearAlgebra.LU.lower f) i i = 1) ∧
      (Tensor.matrixEquiv (K := ℝ) (SciLean.LinearAlgebra.LU.upper f)).BlockTriangular toFin ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (SciLean.LinearAlgebra.LU.upper f) i i ≠ 0) ∧
      Tensor.matrixEquiv (K := ℝ) (SciLean.LinearAlgebra.LU.lower f) * Tensor.matrixEquiv (K := ℝ) (SciLean.LinearAlgebra.LU.upper f) =
        Matrix.of fun i j =>
          Tensor.matrixEquiv (K := ℝ) A (fromFin (SciLean.LinearAlgebra.LU.rowPerm f (toFin i))) j := by
  obtain ⟨hp, hl, hld, hu, hud, hlu⟩ := Spec.LinearAlgebra.LU.factor_spec A f h
  refine ⟨hp, (Spec.LinearAlgebra.isLowerTriangular_submatrix_iff _).1 hl, fun i => ?_,
    (Spec.LinearAlgebra.isUpperTriangular_submatrix_iff _).1 hu, fun i => ?_,
    Spec.LinearAlgebra.submatrix_fromFin_inj.1
      ((Spec.LinearAlgebra.submatrix_fromFin_mul _ _).trans (hlu.trans ?_))⟩
  · have := hld (toFin i)
    simp only [Matrix.submatrix_apply, IndexType.fromFin_toFin] at this
    exact this
  · have := hud (toFin i)
    simp only [Matrix.submatrix_apply, IndexType.fromFin_toFin] at this
    exact this
  · ext i j
    simp
    rfl

/-- `schur_spec` at the index type `I`. -/
theorem schur_spec_index [Fintype I] [DecidableEq I] (A : ℝ^[I, I]) (cfg : Config ℝ) (s : Schur ℝ I)
    (hs : schur A cfg = s) :
    Tensor.matrixEquiv (K := ℝ) s.q ∈ Matrix.orthogonalGroup I ℝ ∧
      IsUpperHessenberg ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin) ∧
      (∑ i, ∑ j, (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.q) *
            Tensor.matrixEquiv (K := ℝ) A * Tensor.matrixEquiv (K := ℝ) s.q -
          Tensor.matrixEquiv (K := ℝ) s.t) i j ^ 2 ≤
        2 * (nI : ℝ) ^ 2 * cfg.tol ^ 2 * ∑ i, ∑ j, Tensor.matrixEquiv (K := ℝ) A i j ^ 2) ∧
      (s.status = .converged →
          IsQuasiUpperTriangular ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin)) :=
            by
  obtain ⟨hq, hh, hE, ht⟩ := Spec.LinearAlgebra.schur_spec A cfg s hs
  refine ⟨(Spec.LinearAlgebra.mem_orthogonalGroup_submatrix_iff _).1 hq, hh, ?_, ht⟩
  have hsum : ∀ M : Matrix I I ℝ,
      ∑ i, ∑ j, M.submatrix fromFin fromFin i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := fun M => by
    simp only [Matrix.submatrix_apply]
    rw [IndexType.sum_fromFin fun i : I => ∑ j : Fin nI, M i (fromFin j) ^ 2]
    exact Finset.sum_congr rfl fun i _ => IndexType.sum_fromFin fun j : I => M i j ^ 2
  rw [← hsum (Tensor.matrixEquiv (K := ℝ) A), ← hsum (_ - _)]
  rw [Spec.LinearAlgebra.submatrix_fromFin_transpose_mul_mul_sub]
  exact hE

/-- `svd_spec` at the index type `I`. -/
theorem svd_spec_index [Fintype I] [Fintype J] [DecidableEq J] (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SVD ℝ I J)
    (hs : svd A cfg = s) :
    Tensor.matrixEquiv (K := ℝ) s.v ∈ Matrix.orthogonalGroup J ℝ ∧
      Tensor.matrixEquiv (K := ℝ) A =
        Tensor.matrixEquiv (K := ℝ) s.u * Matrix.diagonal (Tensor.linearEquivFun (K := ℝ) s.sigma) *
          Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.v) ∧
      (∀ j, 0 ≤ Tensor.linearEquivFun (K := ℝ) s.sigma j) ∧
      Antitone (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin) ∧
      (∀ j, Tensor.linearEquivFun (K := ℝ) s.sigma j = 0 →
        ∀ i, Tensor.matrixEquiv (K := ℝ) s.u i j = 0) ∧
      (∀ j, 0 < Tensor.linearEquivFun (K := ℝ) s.sigma j →
        (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) * Tensor.matrixEquiv (K := ℝ) s.u)
          j j = 1) ∧
      (s.status = .converged → ∀ i j, i ≠ j →
        |(Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) * Tensor.matrixEquiv (K := ℝ) s.u)
          i j| ≤ max cfg.tol 0) ∧
      (s.status = .converged → cfg.tol ≤ 0 →
        IsSVD ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin)
            ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
          (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin)
            ((Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin)) := by
  obtain ⟨hv, hA, h0, hanti, hz, hu, hoff, hsvd⟩ := Spec.LinearAlgebra.svd_spec A cfg s hs
  have hdiag : Matrix.diagonal (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin) =
      (Matrix.diagonal (Tensor.linearEquivFun (K := ℝ) s.sigma)).submatrix fromFin fromFin := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have : (fromFin i : J) ≠ fromFin j := fun h => hij ((IndexType.equivFin (I :=
      J)).symm.injective h)
      simp [hij, this]
  have huu : ∀ i j : J, (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) *
      Tensor.matrixEquiv (K := ℝ) s.u) i j = (Matrix.transpose
        ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin) *
        (Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin) (toFin i) (toFin j) := by
    intro i j
    rw [Matrix.transpose_submatrix, ← Spec.LinearAlgebra.submatrix_fromFin_mul]
    simp
  refine ⟨(Spec.LinearAlgebra.mem_orthogonalGroup_submatrix_iff _).1 hv, ?_,
    fun j => by simpa using h0 (toFin j), hanti,
    fun j hj i => by simpa using hz (toFin j) (by simpa using hj) (toFin i),
    fun j hj => by rw [huu]; exact hu (toFin j) (by simpa using hj),
    fun hc i j hij => by
      rw [huu]
      exact hoff hc (toFin i) (toFin j) fun h => hij ((IndexType.equivFin (I := J)).injective h),
    hsvd⟩
  refine Spec.LinearAlgebra.submatrix_fromFin_inj.1 (hA.trans ?_)
  rw [Spec.LinearAlgebra.submatrix_fromFin_mul_mul_transpose, hdiag]

end SciLean.Spec.LinearAlgebra
