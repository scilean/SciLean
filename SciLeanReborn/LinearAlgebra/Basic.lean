module

public import SciLeanReborn.Basic

/-!
# Linear algebra: shared types

The packed `LU` factorization, imported by the `Impl` and `Spec` modules and re-exported by
`SciLeanReborn.LinearAlgebra`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

/-- A packed LU factorization `P A = L U`: `lu` holds the unit lower factor `L` strictly below
the diagonal and `U` on and above it; `perm` is the row permutation from partial pivoting, with
`(P A)[i, j] = A[perm[i], j]`. -/
structure LU (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- `L` (unit, strictly below the diagonal) and `U`, packed. -/
  lu : R^[I, I]
  /-- The row permutation from partial pivoting: `perm[i]` is the original row now at row `i`. -/
  perm : Vector (Fin nI) nI

end SciLeanReborn.LinearAlgebra
