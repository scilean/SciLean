module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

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
