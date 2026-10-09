module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Hessenberg and quasi-upper-triangular matrices

The shapes of the factors of `LinearAlgebra.Hessenberg` and `LinearAlgebra.Schur`. Mathlib only:
no NumLean, no `Impl`.

Mathlib has `Matrix.IsUpperTriangular` (the complex Schur form) and `Matrix.BlockTriangular`, but
no Hessenberg shape. A quasi-upper-triangular matrix is `Matrix.BlockTriangular` for the block
index that numbers its `1 × 1` and `2 × 2` diagonal blocks, so that
`Matrix.BlockTriangular.charpoly` factors its characteristic polynomial over the blocks; the
predicate below is stated directly on the subdiagonal instead, since the block index depends on
the matrix.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

/-- `H` is upper Hessenberg: the entries below the first subdiagonal are zero, `H i j = 0` for
`i > j + 1`. -/
def IsUpperHessenberg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) + 1 < i → H i j = 0

/-- `T` is quasi-upper-triangular (the real Schur form): upper Hessenberg, and no two consecutive
subdiagonal entries `T (i + 1) i` and `T (i + 2) (i + 1)` are both nonzero. Then `T` is block
upper triangular with `1 × 1` diagonal blocks and `2 × 2` diagonal blocks, a `2 × 2` block at
rows `i, i + 1` exactly where `T (i + 1) i ≠ 0`. Every upper triangular matrix is
quasi-upper-triangular. -/
def IsQuasiUpperTriangular {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUpperHessenberg T ∧
    ∀ i j k : Fin n, (j : ℕ) = i + 1 → (k : ℕ) = i + 2 → T j i = 0 ∨ T k j = 0

end SciLeanReborn.LinearAlgebra

namespace SciLeanReborn.Theory.LinearAlgebra.Schur

open SciLeanReborn.LinearAlgebra

/-- Schur's theorem: every complex square matrix is unitarily similar to an upper triangular
matrix, `A = U T Uᴴ`.
Proof: hard (not in Mathlib for matrices: induction on `n`, with a unit eigenvector from
`Module.End.exists_eigenvalue` extended to an orthonormal basis
(`Orthonormal.exists_orthonormalBasis_extension`) and the theorem for the compression to its
orthogonal complement; the reindexing between `Fin (n + 1)` and `Fin 1 ⊕ Fin n` is the work). -/
theorem schur_theorem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ T : Matrix (Fin n) (Fin n) ℂ,
      T.IsUpperTriangular ∧ A = U * T * star U :=
  sorry

/-- Schur's theorem, real form: every real square matrix is orthogonally similar to a
quasi-upper-triangular matrix, `A = Q T Qᵀ` (`IsQuasiUpperTriangular`).
Proof: hard (induction on `n` as `schur_theorem`, splitting off a real invariant subspace of
dimension `1` (a real eigenvalue and eigenvector) or `2` (for a nonreal eigenvalue with
eigenvector `u + i v`, the span of `u` and `v`), so that the diagonal blocks are `1 × 1` or
`2 × 2`; it does not follow from `schur_theorem` directly, since `U` is complex). -/
theorem schur_theorem_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ T : Matrix (Fin n) (Fin n) ℝ,
      IsQuasiUpperTriangular T ∧ A = Q * T * Matrix.transpose Q :=
  sorry

end SciLeanReborn.Theory.LinearAlgebra.Schur
