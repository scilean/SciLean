/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.LeastSquares
public import SciLean.LinearAlgebra.Internal.Spec.QR
public import SciLean.LinearAlgebra.Internal.Spec.LeastSquares
public import SciLean.LinearAlgebra.Internal.Spec.Givens
public import SciLean.LinearAlgebra.Internal.Theory.QR
public import SciLean.LinearAlgebra.Internal.Theory.LeastSquares
public import SciLean.LinearAlgebra.Internal.Theory.Householder
public import SciLean.LinearAlgebra.Internal.Theory.Rotation
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Linear algebra: guarantees of QR and least squares

What the functions of `SciLean.LinearAlgebra.LeastSquares` are proved to do.

* **QR:** `QR.factor_spec`, `QR.applyQ_applyQT`, `QR.applyQT_norm`, `QR.applyQT_eq_q`.
* **Rotations and reflectors:** `givens_spec`, `householderMatrix_transpose`,
  `householderMatrix_orthogonal`.
* **Least squares:** `lstsq_isMin`, `lstsq_isSome_iff`, `lstsq_unique`.

All statements are at `R := ℝ`, in exact arithmetic. At `Float` the rank test of
`SciLean.LinearAlgebra.lstsq` is only numerical, so these guarantees do not carry over exactly.

A matrix is read as `Tensor.matrixEquiv (K := ℝ) A`, a Mathlib `Matrix I J ℝ`, and a vector as
`Tensor.linearEquivFun (K := ℝ) x`, so that Mathlib's predicates apply. Triangularity uses the order
of the indices given by `toFin`.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ### QR and least squares -/

/-- The reflector `SciLean.LinearAlgebra.householderMatrix` is symmetric. -/
theorem householderMatrix_transpose {n : ℕ} (v : Fin n → ℝ) :
    Matrix.transpose (householderMatrix v) = householderMatrix v :=
  Theory.LinearAlgebra.Householder.householderMatrix_transpose v

/-- The reflector `SciLean.LinearAlgebra.householderMatrix` of a nonzero vector is orthogonal. -/
-- Proof: `H² = 1` from `(v vᵀ)² = (vᵀ v) v vᵀ`, and `Hᵀ = H`.
theorem householderMatrix_orthogonal {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    Matrix.transpose (householderMatrix v) * householderMatrix v = 1 :=
  Theory.LinearAlgebra.Householder.householderMatrix_orthogonal v hv

/-- `SciLean.LinearAlgebra.QR.factor` is correct for a tall or square matrix, `nJ ≤ nI`: the thin
$Q$ and $R$ satisfy $Q R = A$ and $Q^T Q = 1$, and $R$ is upper triangular. -/
-- Proof: the column loop is the recurrence `Theory.LinearAlgebra.QR.qrLoop`, whose invariant gives
-- `A = Q R` with `Q = H₀ ⋯ Hₖ₋₁` orthogonal, `Theory.LinearAlgebra.QR.inv_final_thin`.
theorem QR.factor_spec [Fintype J] [Fintype I] [DecidableEq J] (A : ℝ^[I, J]) (h : nJ ≤ nI) :
    Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A)) *
        Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A)) = Tensor.matrixEquiv (K := ℝ) A ∧
      Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A))) *
        Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A)) = 1 ∧
      (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).BlockTriangular toFin := by
  obtain ⟨hqr, hqq, hr⟩ := Spec.LinearAlgebra.QR.factor_spec A h
  exact ⟨Spec.LinearAlgebra.submatrix_fromFin_inj.1
      ((Spec.LinearAlgebra.submatrix_fromFin_mul _ _).trans hqr),
    Spec.LinearAlgebra.submatrix_fromFin_inj.1 ((Spec.LinearAlgebra.submatrix_fromFin_mul _ _).trans
      (hqq.trans Spec.LinearAlgebra.submatrix_fromFin_one.symm)),
    (Spec.LinearAlgebra.isUpperTriangular_submatrix_iff _).1 hr⟩

/-- The $Q$ of `SciLean.LinearAlgebra.QR.factor` is orthogonal: `SciLean.LinearAlgebra.QR.applyQ`
and `SciLean.LinearAlgebra.QR.applyQT` undo each other. This is for a factorization that `QR.factor`
computed: a hand-built `tau` other than $0$ or $2 / v_j^T v_j$ does not give an orthogonal $Q$. -/
-- Proof: the reflectors are applied in opposite orders, and each is an involution by
-- `householderMatrix_orthogonal`; a `τ = 0` reflector is the identity.
theorem QR.applyQ_applyQT (A : ℝ^[I, J]) (b : ℝ^[I]) :
    QR.applyQ (QR.factor A) (QR.applyQT (QR.factor A) b) = b ∧
      QR.applyQT (QR.factor A) (QR.applyQ (QR.factor A) b) = b :=
  Spec.LinearAlgebra.QR.applyQ_applyQT A b

/-- The $Q$ of `SciLean.LinearAlgebra.QR.factor` preserves the Euclidean norm:
`SciLean.LinearAlgebra.QR.applyQT` does not change $‖b‖$. As in `QR.applyQ_applyQT`, this is for a
factorization that `QR.factor` computed. -/
theorem QR.applyQT_norm (A : ℝ^[I, J]) (b : ℝ^[I]) :
    ‖QR.applyQT (QR.factor A) b‖ = ‖b‖ :=
  Spec.LinearAlgebra.QR.applyQT_norm A b

/-- Links the implicit $Q$ to the thin matrix: for `nJ ≤ nI`, the first `nJ` entries of
`SciLean.LinearAlgebra.QR.applyQT` are $Q^T b$ for the thin $Q$ of `SciLean.LinearAlgebra.QR.q`.
This
holds for every `f : QR ℝ I J`, whatever `tau` is. -/
-- Proof: `QR.q f` is `Q` applied to the first `nJ` unit vectors, so `(thin Q)ᵀ b` has entries `eⱼᵀ
-- Qᵀ b`.
theorem QR.applyQT_eq_q [Fintype I] (f : QR ℝ I J) (h : nJ ≤ nI) (b : ℝ^[I]) (j : Fin nJ) :
    Tensor.linearEquivFun (K := ℝ) (QR.applyQT f b) (fromFin (Fin.castLE h j)) =
      Matrix.mulVec (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q f)))
        (Tensor.linearEquivFun (K := ℝ) b) (fromFin j) :=
  (Spec.LinearAlgebra.QR.applyQT_eq_q f h b j).trans (by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply]
    exact IndexType.sum_fromFin fun i : I =>
      Tensor.matrixEquiv (K := ℝ) (QR.q f) i (fromFin j) * Tensor.linearEquivFun (K := ℝ) b i)

/-- `SciLean.LinearAlgebra.givens` returns a rotation that maps $(a, b)$ to $(√(a^2 + b^2), 0)$. -/
theorem givens_spec (a b : ℝ) :
    (givens a b).1 ^ 2 + (givens a b).2 ^ 2 = 1 ∧
      (givens a b).1 * a + (givens a b).2 * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -(givens a b).2 * a + (givens a b).1 * b = 0 :=
  Spec.LinearAlgebra.givens_spec _ a b

/-- A result of `SciLean.LinearAlgebra.lstsq` minimizes $‖A x - b‖$. -/
-- Proof: `R x = (Qᵀ b)₁` gives the normal equations, which minimize the residual.
theorem lstsq_isMin (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) : ‖A *ᵥ x - b‖ ≤ ‖A *ᵥ y - b‖ :=
  Spec.LinearAlgebra.QR.lstsq_isMin A b x h y

/-- `SciLean.LinearAlgebra.lstsq` succeeds exactly when the matrix has full column rank, that is,
when $x ↦ A x$ is injective. In particular it returns `none` for a wide matrix. -/
-- Proof: `R` has a nonzero diagonal iff `A = Q R` is injective; for `nJ > nI` a nontrivial kernel.
theorem lstsq_isSome_iff [Fintype J] (A : ℝ^[I, J]) (b : ℝ^[I]) :
    (lstsq A b).isSome ↔ Function.Injective (Tensor.matrixEquiv (K := ℝ) A).mulVec :=
  (Spec.LinearAlgebra.QR.lstsq_isSome_iff A b).trans
    (Spec.LinearAlgebra.mulVec_injective_submatrix_iff _)

/-- A result of `SciLean.LinearAlgebra.lstsq` is the only minimizer of $‖A x - b‖$. -/
-- Proof: `‖A y - b‖² = ‖A x - b‖² + ‖A (y - x)‖²` since `A x - b` is orthogonal to the range of
-- `A`, and `A` is injective.
theorem lstsq_unique (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) (hy : ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ x - b‖) : y = x :=
  Spec.LinearAlgebra.QR.lstsq_unique A b x h y hy

end SciLean.LinearAlgebra
