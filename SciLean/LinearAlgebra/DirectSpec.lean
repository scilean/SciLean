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
# Linear algebra: Direct, specification

All statements are at `R := ℝ`, except where a statement says otherwise. Matrices are read as
`Tensor.matrixEquiv (K := ℝ) A : Matrix I J ℝ`, vectors as `Tensor.linearEquivFun (K := ℝ) x`, with
Mathlib's predicates; triangularity uses the order of `toFin` (`BlockTriangular toFin`). The lemmas
to the `Fin` reading of the Theory are in `Internal/Spec/FinCoords.lean`.

The two `…_isSome_of_dominant` statements are for any value type `Y` with flat storage, in the
section `NumLeanOpsFlat` (`[HasDefaultFlatRepr Y (Array ℝ)] [HasFlatRepr Y (Array ℝ) nY]
[AddGroupOps Y] [SMul ℝ Y]`: they use no law of the operations).

Each statement delegates to `LinearAlgebra/Internal/Spec` or `LinearAlgebra/Internal/Theory`.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ### LU -/

/-- `LU.factor` computes a pivoted LU factorization: if `LU.factor A = some f`, then the row map
of `f` is a bijection, `L` is unit lower triangular, `U` is upper triangular with a nonzero
diagonal, and `L * U = P A`, i.e. `(L * U) i j = A (rowPerm f i) j`.
Proof: routine (`Spec.LinearAlgebra.LU.factor_spec`, once `LU.lower` and `LU.upper` are
implemented, since `matrixEquiv (LU.lower f)` is its `lower f`). -/
theorem LU.factor_spec (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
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

/-- The LU correctness lemma: if `LU.factor A = some f`, then `LU.solve f b` solves `A x = b`.
Proof: routine (`Spec.LinearAlgebra.LU.mulVec_solve`). -/
theorem LU.mulVec_solve (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) (b : ℝ^[I]) :
    A *ᵥ LU.solve f b = b :=
  Spec.LinearAlgebra.LU.mulVec_solve A f h b

/-- Partial pivoting fails only for singular matrices: `LU.factor A` succeeds iff `A` is
invertible.
Proof: routine (`Spec.LinearAlgebra.LU.factor_isSome_iff`: `⇒` from
`Spec.LinearAlgebra.LU.factor_spec` and `Theory.LinearAlgebra.LU.det_eq_of_lu`, as
`det A = ±∏ U i i ≠ 0`; `⇐` by `Spec.LinearAlgebra.LU.factorLoop_isSome`: the pivot is a partial
pivot (`Spec.LinearAlgebra.LU.pivotRow_isPartialPivot`), and by
`Theory.LinearAlgebra.LU.exists_pivot_of_isUnit` the column of an invertible matrix has a nonzero
entry at or below the diagonal). -/
theorem LU.factor_isSome_iff [DecidableEq I] (A : ℝ^[I, I]) :
    (LU.factor A).isSome ↔ IsUnit (Tensor.matrixEquiv (K := ℝ) A) :=
  (Spec.LinearAlgebra.LU.factor_isSome_iff A).trans
    (Spec.LinearAlgebra.isUnit_submatrix_fromFin_iff _)

/-- The determinant of the factored matrix: if `LU.factor A = some f`, then `LU.det f` is the
determinant of `A`.
Proof: routine (`Spec.LinearAlgebra.LU.det_eq`: `LU.factor_spec` and `Matrix.det_mul`,
`Matrix.det_of_isUpperTriangular` in `Theory.LinearAlgebra.LU.det_eq_of_lu`, plus the sign of
`rowPerm f`). -/
theorem LU.det_eq [DecidableEq I] (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    LU.det f = (Tensor.matrixEquiv (K := ℝ) A).det :=
  (Spec.LinearAlgebra.LU.det_eq A f h).trans (Spec.LinearAlgebra.det_submatrix_fromFin _)

/-! ### Triangular systems -/

/-- `solveUpperTriangular` solves `U x = b` for an upper triangular `U` with a nonzero diagonal.
Proof: routine (`Spec.LinearAlgebra.solveUpperTriangular_spec`:
`Spec.LinearAlgebra.LU.solveUpper_spec` for the packed factor with `perm = id`, whose `upper`
is `U`). -/
theorem solveUpperTriangular_spec (U : ℝ^[I, I]) (b : ℝ^[I])
    (hU : (Tensor.matrixEquiv (K := ℝ) U).BlockTriangular toFin)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) U i i ≠ 0) :
    U *ᵥ solveUpperTriangular U b = b :=
  Spec.LinearAlgebra.solveUpperTriangular_spec U b
    ((Spec.LinearAlgebra.isUpperTriangular_submatrix_iff _).2 hU) fun _ => hd _

/-- `solveLowerTriangular` solves `L x = b` for a lower triangular `L` with a nonzero diagonal.
Proof: routine (`Spec.LinearAlgebra.solveLowerTriangular_spec`: induction on the row, as
`Spec.LinearAlgebra.LU.solveLower_spec`). -/
theorem solveLowerTriangular_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).BlockTriangular (OrderDual.toDual ∘ toFin))
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i ≠ 0) :
    L *ᵥ solveLowerTriangular L b = b :=
  Spec.LinearAlgebra.solveLowerTriangular_spec L b
    ((Spec.LinearAlgebra.isLowerTriangular_submatrix_iff _).2 hL) fun _ => hd _

/-- With `unitDiagonal`, `solveLowerTriangular` solves `L x = b` for a unit lower triangular `L`
(ones on the diagonal), without reading the diagonal.
Proof: routine (`Spec.LinearAlgebra.solveLowerTriangular_unit_spec`: `solveLower_spec` for the
packed factor with `perm = id`, whose `lower` is `L`). -/
theorem solveLowerTriangular_unit_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).BlockTriangular (OrderDual.toDual ∘ toFin))
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i = 1) :
    L *ᵥ solveLowerTriangular L b true = b :=
  Spec.LinearAlgebra.solveLowerTriangular_unit_spec L b
    ((Spec.LinearAlgebra.isLowerTriangular_submatrix_iff _).2 hL) fun _ => hd _

/-! ### Tridiagonal systems

`Spec.LinearAlgebra.Tridiagonal.triApply l d u x i` is row `i` of the tridiagonal product:
`l i • x (i - 1) + d i • x i + u i • x (i + 1)`, where the first term is dropped for `i = 0` and
the last for `i = n - 1`. `cycApply` is row `i` of the cyclic product, with `l i` at column
`(i - 1) mod m` and `u i` at column `(i + 1) mod m`. -/

/-- A result `some x` of `solveTridiagonal` solves the system, for values in `ℝ^[J]`: every row
of the product equals the right-hand side.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solve_spec`). -/
theorem solveTridiagonal_spec {n : ℕ} {J : Type} {nJ : ℕ} [IndexType J nJ]
    (lower diag upper : ℝ^[n]) (b x : (ℝ^[J])^[n])
    (h : solveTridiagonal lower diag upper b = some x) (i : Fin n) :
    Spec.LinearAlgebra.Tridiagonal.triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solve_spec lower diag upper b x h i

/-- A result `some x` of `solveTridiagonal` solves the system, for values in `ℝ`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solve_spec_real`). -/
theorem solveTridiagonal_spec_real {n : ℕ} (lower diag upper : ℝ^[n]) (b x : ℝ^[n])
    (h : solveTridiagonal lower diag upper b = some x) (i : Fin n) :
    Spec.LinearAlgebra.Tridiagonal.triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solve_spec_real lower diag upper b x h i

/-- A result `some x` of `solveCyclicTridiagonal` solves the cyclic system, for values in
`ℝ^[J]`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec`). -/
theorem solveCyclicTridiagonal_spec {m : ℕ} {J : Type} {nJ : ℕ} [IndexType J nJ]
    (lower diag upper : ℝ^[m]) (b x : (ℝ^[J])^[m]) (i : Fin m)
    (h : solveCyclicTridiagonal lower diag upper b = some x) :
    Spec.LinearAlgebra.Tridiagonal.cycApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec lower diag upper b x i h

/-- A result `some x` of `solveCyclicTridiagonal` solves the cyclic system, for values in `ℝ`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec_real`). -/
theorem solveCyclicTridiagonal_spec_real {m : ℕ} (lower diag upper : ℝ^[m]) (b x : ℝ^[m])
    (i : Fin m) (h : solveCyclicTridiagonal lower diag upper b = some x) :
    Spec.LinearAlgebra.Tridiagonal.cycApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec_real lower diag upper b x i h

section NumLeanOpsFlat

variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y (Array ℝ)] [HasFlatRepr Y (Array ℝ) nY]
  [AddGroupOps Y] [SMul ℝ Y]

/-- `solveTridiagonal` succeeds on strictly row diagonally dominant systems, for any value
space: if `|lower i|` (for `0 < i`) plus `|upper i|` (for `i + 1 < n`) is less than `|diag i|` in
every row, the result is `some`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant`). -/
theorem solveTridiagonal_isSome_of_dominant {n : ℕ} (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hdom : ∀ i : Fin n, (if 0 < (i : ℕ) then |lower[i]| else 0) +
      (if (i : ℕ) + 1 < n then |upper[i]| else 0) < |diag[i]|) :
    (solveTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant lower diag upper b hdom

/-- `solveCyclicTridiagonal` succeeds on strictly row diagonally dominant cyclic systems
(`|lower i| + |upper i| < |diag i|` in every row), for any values `Y`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant`). -/
theorem solveCyclicTridiagonal_isSome_of_dominant {m : ℕ} (lower diag upper : ℝ^[m]) (b : Y^[m])
    (hdom : ∀ i : Fin m, |lower[i]| + |upper[i]| < |diag[i]|) :
    (solveCyclicTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant lower diag upper b hdom

end NumLeanOpsFlat

/-! ### Cholesky

`Cholesky.factor` reads only the lower triangle of `A`; the statements are for a symmetric `A`,
where this is the whole matrix. -/

/-- `Cholesky.factor` computes `A = L Lᵀ`: if `Cholesky.factor A = some c` for a symmetric `A`,
then `L` is lower triangular with a positive diagonal and `L * Lᵀ = A`.
Proof: routine (`Spec.LinearAlgebra.Cholesky.factor_spec`: the loop invariant
`Spec.LinearAlgebra.Cholesky.FactorInv` says that the finished rows satisfy
`Theory.LinearAlgebra.Cholesky.RowsInv`, `Lᵢⱼ = (Aᵢⱼ - ∑ₖ<ⱼ Lᵢₖ Lⱼₖ) / Lⱼⱼ` and
`Lᵢᵢ = √(Aᵢᵢ - ∑ₖ<ᵢ Lᵢₖ²)`, through `factorInv_step`, `row_fst` and `row_snd`; then
`Theory.LinearAlgebra.Cholesky.factor_of_rowsInv`). -/
theorem Cholesky.factor_spec (A : ℝ^[I, I]) (c : Cholesky ℝ I)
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

/-- For a symmetric `A`, `Cholesky.factor A` succeeds iff `A` is positive definite.
Proof: routine (`Spec.LinearAlgebra.Cholesky.factor_isSome_iff`: `⇒` from
`Spec.LinearAlgebra.Cholesky.factor_spec` and `Theory.LinearAlgebra.Cholesky.posDef_of_factor`;
`⇐` by `Spec.LinearAlgebra.Cholesky.factorLoop_isSome`, since every pivot of a positive definite
matrix is positive, `Theory.LinearAlgebra.Cholesky.pivot_pos_of_posDef`, through
`Spec.LinearAlgebra.Cholesky.row_pivot_pos`). -/
theorem Cholesky.factor_isSome_iff (A : ℝ^[I, I]) (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) :
    (Cholesky.factor A).isSome ↔ (Tensor.matrixEquiv (K := ℝ) A).PosDef :=
  (Spec.LinearAlgebra.Cholesky.factor_isSome_iff A
    ((Spec.LinearAlgebra.isSymm_submatrix_fromFin_iff _).2 hA)).trans
    (Spec.LinearAlgebra.posDef_submatrix_fromFin_iff _)

/-- The Cholesky solve: if `Cholesky.factor A = some c` for a symmetric `A`, then
`Cholesky.solve c b` solves `A x = b`.
Proof: routine (`Spec.LinearAlgebra.Cholesky.mulVec_solve`: `A = L Lᵀ` by
`Spec.LinearAlgebra.Cholesky.factor_spec`, then `Spec.LinearAlgebra.solveLowerTriangular_spec`
for `L y = b` and `Spec.LinearAlgebra.Cholesky.solveTransposed_spec` for `Lᵀ x = y`). -/
theorem Cholesky.mulVec_solve (A : ℝ^[I, I]) (c : Cholesky ℝ I)
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) (h : Cholesky.factor A = some c) (b : ℝ^[I]) :
    A *ᵥ Cholesky.solve c b = b :=
  Spec.LinearAlgebra.Cholesky.mulVec_solve A c
    ((Spec.LinearAlgebra.isSymm_submatrix_fromFin_iff _).2 hA) h b

end SciLean.LinearAlgebra
