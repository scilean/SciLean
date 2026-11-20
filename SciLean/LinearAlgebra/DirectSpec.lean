module

public import SciLean.LinearAlgebra.Direct
public import SciLean.LinearAlgebra.Internal.Spec.LU
public import SciLean.LinearAlgebra.Internal.Spec.Triangular
public import SciLean.LinearAlgebra.Internal.Spec.Tridiagonal
public import SciLean.LinearAlgebra.Internal.Spec.Cholesky
public import SciLean.LinearAlgebra.Internal.Theory.LU
public import SciLean.LinearAlgebra.Internal.Theory.Cholesky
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
# Linear algebra: guarantees of the direct solvers

What the functions of `SciLean.LinearAlgebra.Direct` are proved to do.

* **LU:** `LU.factor_spec`, `LU.mulVec_solve`, `LU.factor_isSome_iff`, `LU.det_eq`.
* **Triangular systems:** `solveUpperTriangular_spec`, `solveLowerTriangular_spec`,
  `solveLowerTriangular_unit_spec`.
* **Tridiagonal systems:** `solveTridiagonal_spec`, `solveCyclicTridiagonal_spec`,
  `solveTridiagonal_isSome_of_dominant`, `solveCyclicTridiagonal_isSome_of_dominant`.
* **Cholesky:** `Cholesky.factor_spec`, `Cholesky.mulVec_solve`, `Cholesky.factor_isSome_iff`.

## How to read the statements

All statements are at `R := ℝ`, in exact arithmetic. At `Float` the same tests are only numerical,
so these guarantees do not carry over exactly.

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

/-! ### LU -/

/-- If `SciLean.LinearAlgebra.LU.factor` succeeds, its factors are correct:
`SciLean.LinearAlgebra.LU.lower` is unit lower triangular, `SciLean.LinearAlgebra.LU.upper` is upper
triangular with a nonzero diagonal, the row map `SciLean.LinearAlgebra.LU.rowPerm` is a bijection,
and $L U = P A$. -/
theorem LU.factor_spec [Fintype I] (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    Function.Bijective (LU.rowPerm f) ∧
      (Tensor.matrixEquiv (K := ℝ) (LU.lower f)).BlockTriangular (OrderDual.toDual ∘ toFin) ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (LU.lower f) i i = 1) ∧
      (Tensor.matrixEquiv (K := ℝ) (LU.upper f)).BlockTriangular toFin ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (LU.upper f) i i ≠ 0) ∧
      Tensor.matrixEquiv (K := ℝ) (LU.lower f) * Tensor.matrixEquiv (K := ℝ) (LU.upper f) =
        Matrix.of fun i j =>
          Tensor.matrixEquiv (K := ℝ) A (fromFin (LU.rowPerm f (toFin i))) j := by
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

/-- If `SciLean.LinearAlgebra.LU.factor` succeeds, `SciLean.LinearAlgebra.LU.solve` solves the
system: the result $x$ satisfies $A x = b$. -/
theorem LU.mulVec_solve (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) (b : ℝ^[I]) :
    A *ᵥ LU.solve f b = b :=
  Spec.LinearAlgebra.LU.mulVec_solve A f h b

/-- `SciLean.LinearAlgebra.LU.factor` succeeds exactly when the matrix is invertible: partial
pivoting never fails on an invertible matrix. -/
-- Proof: `⇒` from `Spec.LinearAlgebra.LU.factor_spec` and `Theory.LinearAlgebra.LU.det_eq_of_lu`,
-- as `det A = ±∏ U i i ≠ 0`; `⇐` by `Spec.LinearAlgebra.LU.factorLoop_isSome`: the pivot is a
-- partial pivot (`Spec.LinearAlgebra.LU.pivotRow_isPartialPivot`), and by
-- `Theory.LinearAlgebra.LU.exists_pivot_of_isUnit` the column of an invertible matrix has a nonzero
-- entry at or below the diagonal.
theorem LU.factor_isSome_iff [Fintype I] [DecidableEq I] (A : ℝ^[I, I]) :
    (LU.factor A).isSome ↔ IsUnit (Tensor.matrixEquiv (K := ℝ) A) :=
  (Spec.LinearAlgebra.LU.factor_isSome_iff A).trans
    (Spec.LinearAlgebra.isUnit_submatrix_fromFin_iff _)

/-- If `SciLean.LinearAlgebra.LU.factor` succeeds, `SciLean.LinearAlgebra.LU.det` is the determinant
of the matrix. -/
-- Proof: `LU.factor_spec` and `Matrix.det_mul`, `Matrix.det_of_isUpperTriangular` in
-- `Theory.LinearAlgebra.LU.det_eq_of_lu`, plus the sign of `rowPerm f`.
theorem LU.det_eq [Fintype I] [DecidableEq I] (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    LU.det f = (Tensor.matrixEquiv (K := ℝ) A).det :=
  (Spec.LinearAlgebra.LU.det_eq A f h).trans (Spec.LinearAlgebra.det_submatrix_fromFin _)

/-! ### Triangular systems -/

/-- `SciLean.LinearAlgebra.solveUpperTriangular` solves the system when the matrix is upper
triangular with a nonzero diagonal. -/
theorem solveUpperTriangular_spec (U : ℝ^[I, I]) (b : ℝ^[I])
    (hU : (Tensor.matrixEquiv (K := ℝ) U).BlockTriangular toFin)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) U i i ≠ 0) :
    U *ᵥ solveUpperTriangular U b = b :=
  Spec.LinearAlgebra.solveUpperTriangular_spec U b
    ((Spec.LinearAlgebra.isUpperTriangular_submatrix_iff _).2 hU) fun _ => hd _

/-- `SciLean.LinearAlgebra.solveLowerTriangular` solves the system when the matrix is lower
triangular with a nonzero diagonal. -/
theorem solveLowerTriangular_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).BlockTriangular (OrderDual.toDual ∘ toFin))
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i ≠ 0) :
    L *ᵥ solveLowerTriangular L b = b :=
  Spec.LinearAlgebra.solveLowerTriangular_spec L b
    ((Spec.LinearAlgebra.isLowerTriangular_submatrix_iff _).2 hL) fun _ => hd _

/-- With `unitDiagonal := true`, `SciLean.LinearAlgebra.solveLowerTriangular` solves the system when
the matrix is lower triangular with ones on the diagonal. -/
theorem solveLowerTriangular_unit_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).BlockTriangular (OrderDual.toDual ∘ toFin))
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i = 1) :
    L *ᵥ solveLowerTriangular L b true = b :=
  Spec.LinearAlgebra.solveLowerTriangular_unit_spec L b
    ((Spec.LinearAlgebra.isLowerTriangular_submatrix_iff _).2 hL) fun _ => hd _

/-! ### Tridiagonal systems

`SciLean.Spec.LinearAlgebra.Tridiagonal.triApply l d u x i` is row `i` of the tridiagonal product,
`l i • x (i - 1) + d i • x i + u i • x (i + 1)`, with the first term dropped for `i = 0` and the
last for `i = n - 1`. `SciLean.Spec.LinearAlgebra.Tridiagonal.cycApply` is row `i` of the cyclic
product, with `l i` at column $(i - 1) \bmod m$ and `u i` at column $(i + 1) \bmod m$. -/

/-- A result `some x` of `SciLean.LinearAlgebra.solveTridiagonal` solves the system, for right-hand
sides with values in `ℝ^[J]`: every row of the product equals the right-hand side. -/
theorem solveTridiagonal_spec {n : ℕ} {J : Type} {nJ : ℕ} [IndexType J nJ]
    (lower diag upper : ℝ^[n]) (b x : (ℝ^[J])^[n])
    (h : solveTridiagonal lower diag upper b = some x) (i : Fin n) :
    Spec.LinearAlgebra.Tridiagonal.triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solve_spec lower diag upper b x h i

/-- A result `some x` of `SciLean.LinearAlgebra.solveTridiagonal` solves the system, for scalar
right-hand sides. -/
theorem solveTridiagonal_spec_real {n : ℕ} (lower diag upper : ℝ^[n]) (b x : ℝ^[n])
    (h : solveTridiagonal lower diag upper b = some x) (i : Fin n) :
    Spec.LinearAlgebra.Tridiagonal.triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solve_spec_real lower diag upper b x h i

/-- A result `some x` of `SciLean.LinearAlgebra.solveCyclicTridiagonal` solves the system, for
right-hand sides with values in `ℝ^[J]`. -/
theorem solveCyclicTridiagonal_spec {m : ℕ} {J : Type} {nJ : ℕ} [IndexType J nJ]
    (lower diag upper : ℝ^[m]) (b x : (ℝ^[J])^[m]) (i : Fin m)
    (h : solveCyclicTridiagonal lower diag upper b = some x) :
    Spec.LinearAlgebra.Tridiagonal.cycApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec lower diag upper b x i h

/-- A result `some x` of `SciLean.LinearAlgebra.solveCyclicTridiagonal` solves the system, for
scalar right-hand sides. -/
theorem solveCyclicTridiagonal_spec_real {m : ℕ} (lower diag upper : ℝ^[m]) (b x : ℝ^[m])
    (i : Fin m) (h : solveCyclicTridiagonal lower diag upper b = some x) :
    Spec.LinearAlgebra.Tridiagonal.cycApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec_real lower diag upper b x i h

section NumLeanOpsFlat

variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y (Array ℝ)] [HasFlatRepr Y (Array ℝ) nY]
  [AddGroupOps Y] [SMul ℝ Y]

/-- `SciLean.LinearAlgebra.solveTridiagonal` succeeds on strictly diagonally dominant systems, for
any type of values: in every row, the off-diagonal entries that exist are smaller in total than the
diagonal entry. -/
theorem solveTridiagonal_isSome_of_dominant {n : ℕ} (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hdom : ∀ i : Fin n, (if 0 < (i : ℕ) then |lower[i]| else 0) +
      (if (i : ℕ) + 1 < n then |upper[i]| else 0) < |diag[i]|) :
    (solveTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant lower diag upper b hdom

/-- `SciLean.LinearAlgebra.solveCyclicTridiagonal` succeeds on strictly diagonally dominant systems,
for any type of values: $|lower_i| + |upper_i| < |diag_i|$ in every row. -/
theorem solveCyclicTridiagonal_isSome_of_dominant {m : ℕ} (lower diag upper : ℝ^[m]) (b : Y^[m])
    (hdom : ∀ i : Fin m, |lower[i]| + |upper[i]| < |diag[i]|) :
    (solveCyclicTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant lower diag upper b hdom

end NumLeanOpsFlat

/-! ### Cholesky

`SciLean.LinearAlgebra.Cholesky.factor` reads only the lower triangle of `A`. The statements are for
a symmetric `A`, where this determines the whole matrix. -/

/-- If `SciLean.LinearAlgebra.Cholesky.factor` succeeds on a symmetric matrix, its factor is
correct: lower triangular with a positive diagonal, and $L L^T = A$. -/
-- Proof: the loop invariant `Spec.LinearAlgebra.Cholesky.FactorInv` says that the finished rows
-- satisfy `Theory.LinearAlgebra.Cholesky.RowsInv`, `Lᵢⱼ = (Aᵢⱼ - ∑ₖ<ⱼ Lᵢₖ Lⱼₖ) / Lⱼⱼ` and `Lᵢᵢ =
-- √(Aᵢᵢ - ∑ₖ<ᵢ Lᵢₖ²)`, through `factorInv_step`, `row_fst` and `row_snd`; then
-- `Theory.LinearAlgebra.Cholesky.factor_of_rowsInv`.
theorem Cholesky.factor_spec [Fintype I] (A : ℝ^[I, I]) (c : Cholesky ℝ I)
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) (h : Cholesky.factor A = some c) :
    (Tensor.matrixEquiv (K := ℝ) c.l).BlockTriangular (OrderDual.toDual ∘ toFin) ∧
      (∀ i, 0 < Tensor.matrixEquiv (K := ℝ) c.l i i) ∧
      Tensor.matrixEquiv (K := ℝ) c.l * Matrix.transpose (Tensor.matrixEquiv (K := ℝ) c.l) =
        Tensor.matrixEquiv (K := ℝ) A := by
  obtain ⟨hl, hd, hll⟩ := Spec.LinearAlgebra.Cholesky.factor_spec A c
    ((Spec.LinearAlgebra.isSymm_submatrix_fromFin_iff _).2 hA) h
  refine ⟨(Spec.LinearAlgebra.isLowerTriangular_submatrix_iff _).1 hl, fun i => ?_,
    Spec.LinearAlgebra.submatrix_fromFin_inj.1
      ((Spec.LinearAlgebra.submatrix_fromFin_mul _ _).trans hll)⟩
  have := hd (toFin i)
  simp only [Matrix.submatrix_apply, IndexType.fromFin_toFin] at this
  exact this

/-- On a symmetric matrix, `SciLean.LinearAlgebra.Cholesky.factor` succeeds exactly when the matrix
is positive definite. -/
-- Proof: `⇒` from `Spec.LinearAlgebra.Cholesky.factor_spec` and
-- `Theory.LinearAlgebra.Cholesky.posDef_of_factor`; `⇐` by
-- `Spec.LinearAlgebra.Cholesky.factorLoop_isSome`, since every pivot of a positive definite matrix
-- is positive, `Theory.LinearAlgebra.Cholesky.pivot_pos_of_posDef`, through
-- `Spec.LinearAlgebra.Cholesky.row_pivot_pos`.
theorem Cholesky.factor_isSome_iff (A : ℝ^[I, I]) (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) :
    (Cholesky.factor A).isSome ↔ (Tensor.matrixEquiv (K := ℝ) A).PosDef :=
  (Spec.LinearAlgebra.Cholesky.factor_isSome_iff A
    ((Spec.LinearAlgebra.isSymm_submatrix_fromFin_iff _).2 hA)).trans
    (Spec.LinearAlgebra.posDef_submatrix_fromFin_iff _)

/-- If `SciLean.LinearAlgebra.Cholesky.factor` succeeds on a symmetric matrix,
`SciLean.LinearAlgebra.Cholesky.solve` solves the system. -/
-- Proof: `A = L Lᵀ` by `Spec.LinearAlgebra.Cholesky.factor_spec`, then
-- `Spec.LinearAlgebra.solveLowerTriangular_spec` for `L y = b` and
-- `Spec.LinearAlgebra.Cholesky.solveTransposed_spec` for `Lᵀ x = y`.
theorem Cholesky.mulVec_solve (A : ℝ^[I, I]) (c : Cholesky ℝ I)
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) (h : Cholesky.factor A = some c) (b : ℝ^[I]) :
    A *ᵥ Cholesky.solve c b = b :=
  Spec.LinearAlgebra.Cholesky.mulVec_solve A c
    ((Spec.LinearAlgebra.isSymm_submatrix_fromFin_iff _).2 hA) h b

end SciLean.LinearAlgebra
