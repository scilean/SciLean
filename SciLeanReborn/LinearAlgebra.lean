module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Basic
public import SciLeanReborn.LinearAlgebra.Impl.LU
public import SciLeanReborn.LinearAlgebra.Impl.Tridiagonal
public import SciLeanReborn.LinearAlgebra.Spec.LU
public import SciLeanReborn.LinearAlgebra.Spec.Tridiagonal
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Linear algebra

Dense matrices `R^[I, J]` and vectors `R^[I]`, over index types `I`, `J`.

* **Direct solves** (`LU.factor`, `LU.solve`, `LU.lower`, `LU.upper`, `LU.det`): LU with partial
  pivoting. `solveUpperTriangular`, `solveLowerTriangular`: substitution. `solveTridiagonal`,
  `solveCyclicTridiagonal`: the Thomas algorithm and its cyclic variant, for values in any value
  space. `Cholesky.factor`, `Cholesky.solve`: for symmetric positive definite matrices.

Skeleton for review: the bodies are `sorry` except those that delegate to an existing `Impl`
(`LU.factor`, `LU.solve`, `solveUpperTriangular`, `solveTridiagonal`, `solveCyclicTridiagonal`),
and so are the proofs that no existing `Spec` lemma gives. Later steps add the other topics.

Every function is total: failure is reported by `Option` (a pivot that is exactly zero at
`Float`) or, for the iterative methods, by `Status`, never by `panic`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ## LU factorization -/

namespace LU

/-- LU factorization with partial pivoting, `P A = L U` (see `LU` for the packed storage). Reads
all of `A`. The result is `none` when a pivot is exactly zero, i.e. (at `ℝ`) exactly when `A` is
singular; at `Float`, only an exactly zero pivot gives `none`, so a nearly singular matrix is
factored with a large growth. -/
def factor (A : R^[I, I]) : Option (LU R I) :=
  Impl.LinearAlgebra.LU.factor A

/-- Solves `A x = b` from the factorization `f` of `A`: forward substitution with `L` on the
permuted `b`, then back substitution with `U`. Total: singularity was already reported by
`factor`. -/
def solve (f : LU R I) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.LU.solve f b

/-- The unit lower triangular factor `L` of `f` as a matrix: `1` on the diagonal, the multipliers
of `f.lu` strictly below it and `0` above. -/
def lower (f : LU R I) : R^[I, I] := sorry

/-- The upper triangular factor `U` of `f` as a matrix: the entries of `f.lu` on and above the
diagonal and `0` below. -/
def upper (f : LU R I) : R^[I, I] := sorry

/-- The determinant of the factored matrix: the sign of the permutation `f.perm` times the
product of the diagonal of `U`. -/
def det (f : LU R I) : R := sorry

/-- The row map of `f`: `rowPerm f i = f.perm[i]` is the original row now at row `i`, so that
`(P A) i j = A (rowPerm f i) j`. -/
def rowPerm (f : LU R I) : Fin nI → Fin nI := fun i => f.perm[(i : ℕ)]

end LU

/-! ## Triangular systems -/

/-- Solves `U x = b` by back substitution for an upper triangular `U`. Reads only the upper
triangle of `U` (the diagonal included); a zero on the diagonal gives a division by zero (at
`Float`, `inf` or `nan`), so check the diagonal first. -/
def solveUpperTriangular (U : R^[I, I]) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.LU.solveUpperTriangular U b

/-- Solves `L x = b` by forward substitution for a lower triangular `L`. Reads only the lower
triangle of `L`; with `unitDiagonal`, the diagonal is not read and taken to be `1`. -/
def solveLowerTriangular (L : R^[I, I]) (b : R^[I]) (unitDiagonal : Bool := false) : R^[I] :=
  sorry

/-! ## Tridiagonal systems -/

/-- Solves the tridiagonal system with sub-diagonal `lower`, diagonal `diag` and super-diagonal
`upper` by the Thomas algorithm (no pivoting); `lower[0]` and `upper[n-1]` are ignored. The
right-hand side `b` has values in a value space `Y` (`R`, or vectors `R^[J]` for the spline
moments). `none` when a pivot of the forward sweep is exactly zero; this does not happen for
strictly row diagonally dominant systems. -/
def solveTridiagonal {n : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs]
    [HasFlatRepr Y Rs nY] [ValueSpace Y R] (lower diag upper : R^[n]) (b : Y^[n]) :
    Option (Y^[n]) :=
  Impl.LinearAlgebra.Tridiagonal.solve lower diag upper b

/-- Solves the cyclic tridiagonal system, where the matrix has `diag i` on the diagonal and
`lower i` and `upper i` added at the columns `(i - 1) mod m` and `(i + 1) mod m` (periodic
splines). `none` when a block solve or the bordering pivot has an exactly zero pivot; this does
not happen when `|lower i| + |upper i| < |diag i|` in every row. -/
def solveCyclicTridiagonal {m : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs]
    [HasFlatRepr Y Rs nY] [ValueSpace Y R] (lower diag upper : R^[m]) (b : Y^[m]) :
    Option (Y^[m]) :=
  Impl.LinearAlgebra.Tridiagonal.solveCyclic lower diag upper b

/-! ## Cholesky factorization -/

namespace Cholesky

/-- Cholesky factorization `A = L Lᵀ` of a symmetric positive definite matrix. Reads only the
lower triangle of `A` (the diagonal included), so `A` is taken to be the symmetric matrix with
that lower triangle. The result is `none` when a pivot `Aᵢᵢ - ∑ⱼ<ᵢ Lᵢⱼ²` is not positive, i.e.
(at `ℝ`) exactly when that matrix is not positive definite; at `Float`, the same test on the
computed pivots. -/
def factor (A : R^[I, I]) : Option (Cholesky R I) := sorry

/-- Solves `A x = b` from the Cholesky factor `c` of `A`: forward substitution with `L`, then
back substitution with `Lᵀ`. Total: indefiniteness was already reported by `factor`. -/
def solve (c : Cholesky R I) (b : R^[I]) : R^[I] := sorry

end Cholesky

/-! ## Specification

All statements are at `R := ℝ`. Matrices go through `Tensor.matrixEquiv (K := ℝ)`, which reads a
`ℝ^[I, I]` as a `Matrix (Fin nI) (Fin nI) ℝ`, and through Mathlib's predicates. -/

/-! ### LU -/

/-- `LU.factor` computes a pivoted LU factorization: if `LU.factor A = some f`, then the row map
of `f` is a bijection, `L` is unit lower triangular, `U` is upper triangular with a nonzero
diagonal, and `L * U = P A`, i.e. `(L * U) i j = A (rowPerm f i) j`.
Proof: planned (`Spec.LinearAlgebra.LU.factor_spec`, once `LU.lower` and `LU.upper` are
implemented, since `matrixEquiv (LU.lower f)` is its `lower f`). -/
theorem LU.factor_spec (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    Function.Bijective (LU.rowPerm f) ∧
      (Tensor.matrixEquiv (K := ℝ) (LU.lower f)).IsLowerTriangular ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (LU.lower f) i i = 1) ∧
      (Tensor.matrixEquiv (K := ℝ) (LU.upper f)).IsUpperTriangular ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (LU.upper f) i i ≠ 0) ∧
      Tensor.matrixEquiv (K := ℝ) (LU.lower f) * Tensor.matrixEquiv (K := ℝ) (LU.upper f) =
        Matrix.of fun i j => Tensor.matrixEquiv (K := ℝ) A (LU.rowPerm f i) j :=
  sorry

/-- The LU correctness lemma: if `LU.factor A = some f`, then `LU.solve f b` solves `A x = b`.
Proof: routine (`Spec.LinearAlgebra.LU.mulVec_solve`). -/
theorem LU.mulVec_solve (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) (b : ℝ^[I]) :
    A *ᵥ LU.solve f b = b :=
  Spec.LinearAlgebra.LU.mulVec_solve A f h b

/-- Partial pivoting fails only for singular matrices: `LU.factor A` succeeds iff `A` is
invertible.
Proof: planned (`⇒` from `LU.factor_spec`: `L` and `U` have nonzero diagonals, so `P A` is
invertible; `⇐` by the loop invariant of `Spec.LinearAlgebra.LU.factorLoop_inv`: when the
remaining Schur complement is invertible, its column `k` has a nonzero entry, so the pivot is
nonzero). -/
theorem LU.factor_isSome_iff (A : ℝ^[I, I]) :
    (LU.factor A).isSome ↔ IsUnit (Tensor.matrixEquiv (K := ℝ) A) :=
  sorry

/-- The determinant of the factored matrix: if `LU.factor A = some f`, then `LU.det f` is the
determinant of `A`.
Proof: planned (`Matrix.det_mul`, `Matrix.det_of_isUpperTriangular` and `LU.factor_spec`, plus
the determinant of the permutation matrix of `rowPerm f`). -/
theorem LU.det_eq (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    LU.det f = (Tensor.matrixEquiv (K := ℝ) A).det :=
  sorry

/-! ### Triangular systems -/

/-- `solveUpperTriangular` solves `U x = b` for an upper triangular `U` with a nonzero diagonal.
Proof: routine (`Spec.LinearAlgebra.LU.solveUpper_spec` for the packed factor with
`perm = id`, whose `upper` is `U`). -/
theorem solveUpperTriangular_spec (U : ℝ^[I, I]) (b : ℝ^[I])
    (hU : (Tensor.matrixEquiv (K := ℝ) U).IsUpperTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) U i i ≠ 0) :
    U *ᵥ solveUpperTriangular U b = b := by
  let f : LU ℝ I := ⟨U, Vector.ofFn fun i => i⟩
  have hup : Spec.LinearAlgebra.LU.upper f = Tensor.matrixEquiv (K := ℝ) U := by
    ext i j
    simp only [Spec.LinearAlgebra.LU.upper, Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact (hU (lt_of_not_ge hij)).symm
  have h := Spec.LinearAlgebra.LU.solveUpper_spec f b (fun i => by rw [hup]; exact hd i)
  rw [hup] at h
  apply (Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).injective
  rw [Tensor.finvecEquiv_vecMatMul]
  exact h

/-- `solveLowerTriangular` solves `L x = b` for a lower triangular `L` with a nonzero diagonal.
Proof: routine (induction on the row, as `Spec.LinearAlgebra.LU.solveLower_spec`). -/
theorem solveLowerTriangular_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).IsLowerTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i ≠ 0) :
    L *ᵥ solveLowerTriangular L b = b :=
  sorry

/-- With `unitDiagonal`, `solveLowerTriangular` solves `L x = b` for a unit lower triangular `L`
(ones on the diagonal), without reading the diagonal.
Proof: routine (as `solveLowerTriangular_spec`). -/
theorem solveLowerTriangular_unit_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).IsLowerTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i = 1) :
    L *ᵥ solveLowerTriangular L b true = b :=
  sorry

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

/-- `solveTridiagonal` succeeds on strictly row diagonally dominant systems, for any value
space: if `|lower i|` (for `0 < i`) plus `|upper i|` (for `i + 1 < n`) is less than `|diag i|` in
every row, the result is `some`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant`). -/
theorem solveTridiagonal_isSome_of_dominant {n : ℕ} {Y : Type} {nY : ℕ}
    [HasDefaultFlatRepr Y (Vector ℝ)] [HasFlatRepr Y (Vector ℝ) nY] [ValueSpace Y ℝ]
    (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hdom : ∀ i : Fin n, (if 0 < (i : ℕ) then |lower[i]| else 0) +
      (if (i : ℕ) + 1 < n then |upper[i]| else 0) < |diag[i]|) :
    (solveTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant lower diag upper b hdom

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

/-- `solveCyclicTridiagonal` succeeds on strictly row diagonally dominant cyclic systems
(`|lower i| + |upper i| < |diag i|` in every row), for any value space.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant`). -/
theorem solveCyclicTridiagonal_isSome_of_dominant {m : ℕ} {Y : Type} {nY : ℕ}
    [HasDefaultFlatRepr Y (Vector ℝ)] [HasFlatRepr Y (Vector ℝ) nY] [ValueSpace Y ℝ]
    (lower diag upper : ℝ^[m]) (b : Y^[m])
    (hdom : ∀ i : Fin m, |lower[i]| + |upper[i]| < |diag[i]|) :
    (solveCyclicTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant lower diag upper b hdom

/-! ### Cholesky

`Cholesky.factor` reads only the lower triangle of `A`; the statements are for a symmetric `A`,
where this is the whole matrix. -/

/-- `Cholesky.factor` computes `A = L Lᵀ`: if `Cholesky.factor A = some c` for a symmetric `A`,
then `L` is lower triangular with a positive diagonal and `L * Lᵀ = A`.
Proof: planned (induction on the columns: `Lⱼⱼ = √(Aⱼⱼ - ∑ₖ<ⱼ Lⱼₖ²)` and
`Lᵢⱼ = (Aᵢⱼ - ∑ₖ<ⱼ Lᵢₖ Lⱼₖ) / Lⱼⱼ`, a loop invariant like `Spec.LinearAlgebra.LU.FactorInv`). -/
theorem Cholesky.factor_spec (A : ℝ^[I, I]) (c : Cholesky ℝ I)
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) (h : Cholesky.factor A = some c) :
    (Tensor.matrixEquiv (K := ℝ) c.l).IsLowerTriangular ∧
      (∀ i, 0 < Tensor.matrixEquiv (K := ℝ) c.l i i) ∧
      Tensor.matrixEquiv (K := ℝ) c.l * Matrix.transpose (Tensor.matrixEquiv (K := ℝ) c.l) =
        Tensor.matrixEquiv (K := ℝ) A :=
  sorry

/-- For a symmetric `A`, `Cholesky.factor A` succeeds iff `A` is positive definite.
Proof: hard (`⇒` is `Cholesky.factor_spec` and `Matrix.PosDef.mul_conjTranspose_self`-type
lemmas; `⇐` needs that every pivot of a positive definite matrix is positive, through the Schur
complement of a positive definite matrix being positive definite). -/
theorem Cholesky.factor_isSome_iff (A : ℝ^[I, I])
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) :
    (Cholesky.factor A).isSome ↔ (Tensor.matrixEquiv (K := ℝ) A).PosDef :=
  sorry

/-- The Cholesky solve: if `Cholesky.factor A = some c` for a symmetric `A`, then
`Cholesky.solve c b` solves `A x = b`.
Proof: routine (`Cholesky.factor_spec` and the triangular solves of `L` and `Lᵀ`). -/
theorem Cholesky.mulVec_solve (A : ℝ^[I, I]) (c : Cholesky ℝ I)
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) (h : Cholesky.factor A = some c) (b : ℝ^[I]) :
    A *ᵥ Cholesky.solve c b = b :=
  sorry

end SciLeanReborn.LinearAlgebra
