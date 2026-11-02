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
# Linear algebra: LeastSquares, specification

All statements are at `R := ℝ`, except where a statement says otherwise. Matrices are read as
`Tensor.matrixEquiv (K := ℝ) A : Matrix I J ℝ`, vectors as `Tensor.linearEquivFun (K := ℝ) x`, with
Mathlib's predicates; triangularity uses the order of `toFin` (`BlockTriangular toFin`). The lemmas
to the `Fin` reading of the Theory are in `Internal/Spec/FinCoords.lean`.

Each statement delegates to `LinearAlgebra/Internal/Spec` or `LinearAlgebra/Internal/Theory`.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ### QR and least squares

`QR.q f` is the thin `Q` and `QR.applyQT f` applies the implicit full `Qᵀ`: they are related
through the index map `Fin.castLE h : Fin nJ → Fin nI` (for `h : nJ ≤ nI`), which sends column `j`
of the thin `Q` to the entry `j` of a vector in `R^[I]`: the first `nJ` entries of `Qᵀ b`
(`applyQT`) are `(thin Q)ᵀ b`. -/

/-- The Householder reflector is symmetric.
Proof: routine (`Matrix.transpose_sub`, `Matrix.vecMulVec` is symmetric in `v v`). -/
theorem householderMatrix_transpose {n : ℕ} (v : Fin n → ℝ) :
    Matrix.transpose (householderMatrix v) = householderMatrix v :=
  Theory.LinearAlgebra.Householder.householderMatrix_transpose v

/-- The Householder reflector of a nonzero vector is orthogonal: `Hᵀ H = 1`.
Proof: routine (`H² = 1` from `(v vᵀ)² = (vᵀ v) v vᵀ`, and `Hᵀ = H`). -/
theorem householderMatrix_orthogonal {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    Matrix.transpose (householderMatrix v) * householderMatrix v = 1 :=
  Theory.LinearAlgebra.Householder.householderMatrix_orthogonal v hv

/-- `QR.factor` computes a QR factorization: for `nJ ≤ nI`, the thin `Q` and `R` of
`QR.factor A` satisfy `Q * R = A`, `Qᵀ * Q = 1`, and `R` is upper triangular.
Proof: routine (`Spec.LinearAlgebra.QR.factor_spec`: the Impl column loop is the recurrence
`Theory.LinearAlgebra.QR.qrLoop`, whose invariant gives `A = Q R` with `Q = H₀ ⋯ Hₖ₋₁`
orthogonal, `Theory.LinearAlgebra.QR.inv_final_thin`). -/
theorem QR.factor_spec [DecidableEq J] (A : ℝ^[I, J]) (h : nJ ≤ nI) :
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

/-- The implicit `Q` of a factorization computed by `QR.factor` is orthogonal: `QR.applyQ` and
`QR.applyQT` are inverse to each other. This is about `QR.factor A`, not about an arbitrary
`f : QR ℝ I J`: a hand-built `tau` other than `0` or `2 / vⱼᵀ vⱼ` makes `Hⱼ` non-orthogonal.
Proof: routine (`Spec.LinearAlgebra.QR.applyQ_applyQT`: the reflectors are applied in opposite
orders, and each is an involution by `householderMatrix_orthogonal`; a `τ = 0` reflector is the
identity). -/
theorem QR.applyQ_applyQT (A : ℝ^[I, J]) (b : ℝ^[I]) :
    QR.applyQ (QR.factor A) (QR.applyQT (QR.factor A) b) = b ∧
      QR.applyQT (QR.factor A) (QR.applyQ (QR.factor A) b) = b :=
  Spec.LinearAlgebra.QR.applyQ_applyQT A b

/-- The implicit `Q` of `QR.factor A` preserves the Euclidean norm (as for
`QR.applyQ_applyQT`, not for an arbitrary `f : QR ℝ I J`).
Proof: routine (`Spec.LinearAlgebra.QR.applyQT_norm`: each reflector `Hⱼ = householderMatrix vⱼ`
or `1` is orthogonal by `householderMatrix_orthogonal`). -/
theorem QR.applyQT_norm (A : ℝ^[I, J]) (b : ℝ^[I]) :
    ‖QR.applyQT (QR.factor A) b‖ = ‖b‖ :=
  Spec.LinearAlgebra.QR.applyQT_norm A b

/-- The link between the implicit and the formed `Q`: for `nJ ≤ nI`, the first `nJ` entries of
`QR.applyQT f b` (through `Fin.castLE h`) are `(thin Q)ᵀ b`. This holds for every `f : QR ℝ I J`,
whatever `tau` is, since each `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` is symmetric.
Proof: routine (`Spec.LinearAlgebra.QR.applyQT_eq_q`: `QR.q f` is `Q` applied to the first `nJ`
unit vectors, so `(thin Q)ᵀ b` has entries `eⱼᵀ Qᵀ b`). -/
theorem QR.applyQT_eq_q (f : QR ℝ I J) (h : nJ ≤ nI) (b : ℝ^[I]) (j : Fin nJ) :
    Tensor.linearEquivFun (K := ℝ) (QR.applyQT f b) (fromFin (Fin.castLE h j)) =
      Matrix.mulVec (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q f)))
        (Tensor.linearEquivFun (K := ℝ) b) (fromFin j) :=
  (Spec.LinearAlgebra.QR.applyQT_eq_q f h b j).trans (by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply]
    exact IndexType.sum_fromFin fun i : I =>
      Tensor.matrixEquiv (K := ℝ) (QR.q f) i (fromFin j) * Tensor.linearEquivFun (K := ℝ) b i)

/-- `givens a b = (c, s)` is a rotation that maps `(a, b)` to `(r, 0)`: `c² + s² = 1`,
`c a + s b = √(a² + b²)` and `-s a + c b = 0`.
Proof: routine (`Spec.LinearAlgebra.givens_spec`: cases `a = b = 0` and otherwise `c = a / r`,
`s = b / r`). -/
theorem givens_spec (a b : ℝ) :
    (givens a b).1 ^ 2 + (givens a b).2 ^ 2 = 1 ∧
      (givens a b).1 * a + (givens a b).2 * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -(givens a b).2 * a + (givens a b).1 * b = 0 :=
  Spec.LinearAlgebra.givens_spec _ a b

/-- The result of `lstsq` is a least squares solution: it minimizes `‖A x - b‖`.
Proof: routine (`Spec.LinearAlgebra.QR.lstsq_isMin`: `R x = (Qᵀ b)₁` gives the normal equations,
which minimize the residual). -/
theorem lstsq_isMin (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) : ‖A *ᵥ x - b‖ ≤ ‖A *ᵥ y - b‖ :=
  Spec.LinearAlgebra.QR.lstsq_isMin A b x h y

/-- `lstsq` succeeds iff `A` has full column rank, i.e. `x ↦ A x` is injective (this needs
`nJ ≤ nI`, and `lstsq` returns `none` for a wide matrix).
Proof: routine (`Spec.LinearAlgebra.QR.lstsq_isSome_iff`: `R` has a nonzero diagonal iff
`A = Q R` is injective; for `nJ > nI` a nontrivial kernel). -/
theorem lstsq_isSome_iff (A : ℝ^[I, J]) (b : ℝ^[I]) :
    (lstsq A b).isSome ↔ Function.Injective (Tensor.matrixEquiv (K := ℝ) A).mulVec :=
  (Spec.LinearAlgebra.QR.lstsq_isSome_iff A b).trans
    (Spec.LinearAlgebra.mulVec_injective_submatrix_iff _)

/-- With full column rank (which `lstsq A b = some x` implies, by `lstsq_isSome_iff`), the least
squares solution is the unique minimizer.
Proof: routine (`Spec.LinearAlgebra.QR.lstsq_unique`: `‖A y - b‖² = ‖A x - b‖² + ‖A (y - x)‖²`
since `A x - b` is orthogonal to the range of `A`, and `A` is injective). -/
theorem lstsq_unique (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) (hy : ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ x - b‖) : y = x :=
  Spec.LinearAlgebra.QR.lstsq_unique A b x h y hy

end SciLean.LinearAlgebra
