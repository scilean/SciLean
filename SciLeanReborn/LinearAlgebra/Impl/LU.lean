module

public import SciLeanReborn.Basic

/-!
# Dense LU factorization with partial pivoting

Design §5.1 and §8. Used by `Roots.newtonSystem` and `Optim.minimizeNewton`. Failure is reported
by `Option` (a zero pivot gives `none`); callers map `none` to their own `.singular` status.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage,
fine for `n ≲ 100`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- A packed LU factorization `P A = L U`: `lu` holds the unit lower factor `L` strictly below
the diagonal and `U` on and above it; `perm` is the row permutation from partial pivoting. -/
structure LU (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- `L` (unit, strictly below the diagonal) and `U`, packed. -/
  lu : R^[I, I]
  /-- The row permutation from partial pivoting. -/
  perm : Array (Fin nI)

namespace LU

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- LU factorization with partial pivoting. Returns `none` on a zero pivot (singular matrix). -/
def factor (A : R^[I, I]) : Option (LU R I) := by
  sorry

/-- Forward substitution with the unit lower factor of `f`, applied to the permuted `b`. -/
def solveLower (f : LU R I) (b : R^[I]) : R^[I] := by
  sorry

/-- Back substitution with the upper factor `U` of `f`. -/
def solveUpper (f : LU R I) (b : R^[I]) : R^[I] := by
  sorry

/-- Solves `A x = b` from the factorization `f` of `A` (`solveLower` then `solveUpper`). Total:
singularity was already reported by `factor`. -/
def solve (f : LU R I) (b : R^[I]) : R^[I] := by
  sorry

end LU

end SciLeanReborn.Impl.LinearAlgebra
