module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Basic
public import SciLeanReborn.LinearAlgebra.Impl.LU
public import SciLeanReborn.LinearAlgebra.Impl.Tridiagonal
public import SciLeanReborn.LinearAlgebra.Spec.LU
public import SciLeanReborn.LinearAlgebra.Spec.Tridiagonal
public import SciLeanReborn.LinearAlgebra.Theory.Householder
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
* **QR and least squares** (`QR.factor`, `QR.applyQT`, `QR.applyQ`, `QR.q`, `QR.r`, `givens`,
  `lstsq`): Householder QR in the compact form of `QR` with the implicit `Q`, Givens rotations,
  and least squares by QR. The reflectors are `householderMatrix` (`Theory/Householder.lean`).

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
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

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

/-! ## QR factorization and least squares -/

namespace QR

/-- Householder QR of `A : R^[I, J]` in the compact form of `QR` (LAPACK `geqrf`): for each
column `j` the reflector `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` zeroes the entries of column `j` below the diagonal
and is applied to the later columns, `vⱼ` is stored below the diagonal with the leading entry
`vⱼ[j] = 1` implicit, and `τⱼ = 2 / vⱼᵀ vⱼ`, so that `Hⱼ = householderMatrix vⱼ`. Then
`A = Q R` with `Q = H₀ ⋯ Hₙ₋₁`. Total: a column that is already zero below the diagonal gives
`τⱼ = 0` (`Hⱼ = 1`). The intended case is `nJ ≤ nI`; for a wide matrix, see `QR`.
Cost `O(m n²)`. -/
-- GAP(N18): the zero-column test `‖A[j.., j]‖ = 0` should be `‖A[j.., j]‖ ≤ machinePrec · ‖A‖`.
def factor (A : R^[I, J]) : QR R I J := sorry

/-- `Qᵀ b` for the implicit full `Q = H₀ ⋯ Hₙ₋₁` of `f`, a vector in `R^[I]`: the reflectors
`H₀, H₁, …` applied in this order to `b`. Cost `O(m n)` and no matrix is formed. -/
def applyQT (f : QR R I J) (b : R^[I]) : R^[I] := sorry

/-- `Q b` for the implicit full `Q` of `f`: the reflectors `Hₙ₋₁, …, H₀` applied in this order to
`b`. Cost `O(m n)`. -/
def applyQ (f : QR R I J) (b : R^[I]) : R^[I] := sorry

/-- The thin `Q` of `f`, the first `nJ` columns of the full `Q`, as a matrix `R^[I, J]` with
`Qᵀ Q = 1`: column `j` is `Q eⱼ`. Meant for `nJ ≤ nI`. Cost `O(m n²)`. -/
def q (f : QR R I J) : R^[I, J] := sorry

/-- The factor `R` of `f`, upper triangular and square, `R^[J, J]`: the entries of `f.qr` on and
above the diagonal (rows `j < nJ`), `0` below. Meant for `nJ ≤ nI`. -/
def r (f : QR R I J) : R^[J, J] := sorry

end QR

/-- The Givens rotation of `(a, b)`: returns `(c, s)` such that the rotation
`[[c, s], [-s, c]]` maps `(a, b)` to `(r, 0)` with `r = √(a² + b²) ≥ 0`. Sign convention:
`r` is nonnegative, so `c = a / r` and `s = b / r` (`c` has the sign of `a`). For `a = b = 0` the
result is `(1, 0)`. Computed without overflow of `a²` and `b²`. -/
-- GAP(N18): the test `r = 0` should be `r ≤ machinePrec · scale`, with `scale` the norm of the
-- column that `(a, b)` comes from.
def givens (a b : R) : R × R := sorry

/-- Least squares `min_x ‖A x - b‖` by QR: `QR.factor A`, then `Qᵀ b` (`QR.applyQT`), then back
substitution with `R` on the first `nJ` entries. Reads all of `A` and `b`. The result is `none`
when `R` has an exactly zero diagonal entry (`A` is rank deficient, then the minimizer is not
unique), and for a wide matrix `nJ > nI`; the minimum-norm minimizer in that case is the SVD
route. Cost `O(m n²)`. -/
-- GAP(N18): the test `rⱼⱼ = 0` should be `|rⱼⱼ| ≤ machinePrec · ‖A‖` (a numerical rank test).
def lstsq (A : R^[I, J]) (b : R^[I]) : Option (R^[J]) := sorry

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

/-! ### QR and least squares

`QR.q f` is the thin `Q` and `QR.applyQT f` applies the implicit full `Qᵀ`: they are related
through the index map `Fin.castLE h : Fin nJ → Fin nI` (for `h : nJ ≤ nI`), which sends column `j`
of the thin `Q` to the entry `j` of a vector in `R^[I]`: the first `nJ` entries of `Qᵀ b`
(`applyQT`) are `(thin Q)ᵀ b`. -/

/-- The Householder reflector is symmetric.
Proof: routine (`Matrix.transpose_sub`, `Matrix.vecMulVec` is symmetric in `v v`). -/
theorem householderMatrix_transpose {n : ℕ} (v : Fin n → ℝ) :
    Matrix.transpose (householderMatrix v) = householderMatrix v :=
  sorry

/-- The Householder reflector of a nonzero vector is orthogonal: `Hᵀ H = 1`.
Proof: routine (`H² = 1` from `(v vᵀ)² = (vᵀ v) v vᵀ`, and `Hᵀ = H`). -/
theorem householderMatrix_orthogonal {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    Matrix.transpose (householderMatrix v) * householderMatrix v = 1 :=
  sorry

/-- `QR.factor` computes a QR factorization: for `nJ ≤ nI`, the thin `Q` and `R` of
`QR.factor A` satisfy `Q * R = A`, `Qᵀ * Q = 1`, and `R` is upper triangular.
Proof: planned (induction on the columns: `Hⱼ` is `householderMatrix vⱼ`, orthogonal by
`householderMatrix_orthogonal`, and zeroes column `j` below the diagonal; `Q = H₀ ⋯ Hₙ₋₁`). -/
theorem QR.factor_spec (A : ℝ^[I, J]) (h : nJ ≤ nI) :
    Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A)) *
        Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A)) = Tensor.matrixEquiv (K := ℝ) A ∧
      Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A))) *
        Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A)) = 1 ∧
      (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).IsUpperTriangular :=
  sorry

/-- The implicit `Q` of a factorization computed by `QR.factor` is orthogonal: `QR.applyQ` and
`QR.applyQT` are inverse to each other. This is about `QR.factor A`, not about an arbitrary
`f : QR ℝ I J`: a hand-built `tau` other than `0` or `2 / vⱼᵀ vⱼ` makes `Hⱼ` non-orthogonal.
Proof: routine (the reflectors are applied in opposite orders, and each is an involution by
`householderMatrix_orthogonal`; a `τ = 0` reflector is the identity). -/
theorem QR.applyQ_applyQT (A : ℝ^[I, J]) (b : ℝ^[I]) :
    QR.applyQ (QR.factor A) (QR.applyQT (QR.factor A) b) = b ∧
      QR.applyQT (QR.factor A) (QR.applyQ (QR.factor A) b) = b :=
  sorry

/-- The implicit `Q` of `QR.factor A` preserves the Euclidean norm (as for
`QR.applyQ_applyQT`, not for an arbitrary `f : QR ℝ I J`).
Proof: routine (each reflector `Hⱼ = householderMatrix vⱼ` or `1` is orthogonal by
`householderMatrix_orthogonal`). -/
theorem QR.applyQT_norm (A : ℝ^[I, J]) (b : ℝ^[I]) :
    ‖QR.applyQT (QR.factor A) b‖ = ‖b‖ :=
  sorry

/-- The link between the implicit and the formed `Q`: for `nJ ≤ nI`, the first `nJ` entries of
`QR.applyQT f b` (through `Fin.castLE h`) are `(thin Q)ᵀ b`. This holds for every `f : QR ℝ I J`,
whatever `tau` is, since each `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` is symmetric.
Proof: planned (`QR.q f` is `Q` applied to the first `nJ` unit vectors, so
`(thin Q)ᵀ b` has entries `eⱼᵀ Qᵀ b`). -/
theorem QR.applyQT_eq_q (f : QR ℝ I J) (h : nJ ≤ nI) (b : ℝ^[I]) (j : Fin nJ) :
    Tensor.finvecEquiv (K := ℝ) (QR.applyQT f b) (Fin.castLE h j) =
      Matrix.mulVec (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q f)))
        (Tensor.finvecEquiv (K := ℝ) b) j :=
  sorry

/-- `givens a b = (c, s)` is a rotation that maps `(a, b)` to `(r, 0)`: `c² + s² = 1`,
`c a + s b = √(a² + b²)` and `-s a + c b = 0`.
Proof: routine (cases `a = b = 0` and otherwise `c = a / r`, `s = b / r`). -/
theorem givens_spec (a b : ℝ) :
    (givens a b).1 ^ 2 + (givens a b).2 ^ 2 = 1 ∧
      (givens a b).1 * a + (givens a b).2 * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -(givens a b).2 * a + (givens a b).1 * b = 0 :=
  sorry

/-- The result of `lstsq` is a least squares solution: it minimizes `‖A x - b‖`.
Proof: planned (`‖A y - b‖² = ‖R y - (Qᵀ b)₁‖² + ‖(Qᵀ b)₂‖²` by `QR.applyQT_norm`, minimal
when `R y = (Qᵀ b)₁`, which back substitution solves). -/
theorem lstsq_isMin (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) : ‖A *ᵥ x - b‖ ≤ ‖A *ᵥ y - b‖ :=
  sorry

/-- `lstsq` succeeds iff `A` has full column rank, i.e. `x ↦ A x` is injective (this needs
`nJ ≤ nI`, and `lstsq` returns `none` for a wide matrix).
Proof: planned (`R` has a nonzero diagonal iff `A = Q R` is injective; for `nJ > nI` a
nontrivial kernel). -/
theorem lstsq_isSome_iff (A : ℝ^[I, J]) (b : ℝ^[I]) :
    (lstsq A b).isSome ↔ Function.Injective (Tensor.matrixEquiv (K := ℝ) A).mulVec :=
  sorry

/-- With full column rank (which `lstsq A b = some x` implies, by `lstsq_isSome_iff`), the least
squares solution is the unique minimizer.
Proof: planned (`‖A y - b‖² = ‖A x - b‖² + ‖A (y - x)‖²` since `A x - b` is orthogonal to the
range of `A`, and `A` is injective). -/
theorem lstsq_unique (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) (hy : ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ x - b‖) : y = x :=
  sorry

end SciLeanReborn.LinearAlgebra
