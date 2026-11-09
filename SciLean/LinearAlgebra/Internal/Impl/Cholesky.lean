module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar
public import SciLean.LinearAlgebra.Internal.Impl.LU

/-!
# Dense Cholesky factorization

Design §5.1 and §8. `Cholesky.factor A` computes `A = L Lᵀ` for a symmetric positive definite
`A`, reading only the lower triangle of `A` (the diagonal included). Failure is reported by
`Option`: a pivot `Aᵢᵢ - Σ_{k<i} Lᵢₖ²` that is not positive gives `none`.

The algorithm is the row-oriented (Cholesky–Banachiewicz, dot-product) form: Higham, *Accuracy and
Stability of Numerical Algorithms* (2nd ed.), §10.1, Algorithm 10.2, which computes `A = Rᵀ R`
column by column with inner products; here `L = Rᵀ`, so the columns of `R` are the rows of `L`.
For `i = 0, …, n-1`: `L[i, j] = (A[i, j] - Σ_{k<j} L[i, k] L[j, k]) / L[j, j]` for `j < i`, then
`L[i, i] = √(A[i, i] - Σ_{k<i} L[i, k]²)`, and `none` if the radicand is not positive.

The kernel works on a flat row-major copy of `A` (the entry `(i, j)` at `i * n + j`) and a flat `L`
that starts at zero (so the entries above the diagonal stay zero), with `for_all_fast` loops
that allocate nothing in the inner loops. The early exit is a structural recursion on fuel over
the rows, as in `LU.factorLoop`. Scalars are compared only through `≤` and `<`.

-- GAP(N9): NumLean has no factorization kernels, so this is a Lean loop over flat storage, fine
for `n ≲ 100`.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loops index the flat
copy directly.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The public type `SciLean.LinearAlgebra.Cholesky`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev Cholesky (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] := SciLean.LinearAlgebra.Cholesky R I

namespace Cholesky

/-- Row `i` of the factor on the flat row-major matrices `a` (the matrix, of which only the entries
`a[i, j]` with `j ≤ i` are read) and `l` (the factor, with rows `< i` computed and everything else
zero). It sets `l[i, j] = (a[i, j] - Σ_{k<j} l[i, k] l[j, k]) / l[j, j]` for `j < i`, and returns
the new `l` (with `l[i, i]` still zero) with the pivot `a[i, i] - Σ_{k<i} l[i, k]²`. -/
def row (n i : ℕ) (hi : i < n) (a l : R^[n * n]) : R^[n * n] × R := Id.run do
  let mut l := l
  for_all_fast hj : j in 0...i do
    have hj' : j < n := lt_trans (Std.Rco.mem_iff.mp hj).2 hi
    let mut s : R := a.get (LU.flatIdx n i j hi hj')
    for_all_fast hk : k in 0...j do
      have hk' : k < n := lt_trans (Std.Rco.mem_iff.mp hk).2 hj'
      let lik : R := l.get (LU.flatIdx n i k hi hk')
      let ljk : R := l.get (LU.flatIdx n j k hj' hk')
      s := s - lik * ljk
    let ljj : R := l.get (LU.flatIdx n j j hj' hj')
    l := l.set (LU.flatIdx n i j hi hj') (s / ljj)
  let mut pivot : R := a.get (LU.flatIdx n i i hi hi)
  for_all_fast hk : k in 0...i do
    have hk' : k < n := lt_trans (Std.Rco.mem_iff.mp hk).2 hi
    let lik : R := l.get (LU.flatIdx n i k hi hk')
    pivot := pivot - lik * lik
  return (l, pivot)

/-- The row loop of `factor` on the flat matrix `a` and the flat factor `l`, from row `i`, with
`fuel` rows left (structural recursion on `fuel`). For each row it computes `row`, returns `none`
if the pivot is not above `machinePrec · Aᵢᵢ`, and otherwise stores `l[i, i] = √pivot`. -/
def factorLoop (n : ℕ) : (fuel i : ℕ) → R^[n * n] → R^[n * n] → Option (R^[n * n])
  | 0, _, _, l => some l
  | fuel + 1, i, a, l =>
    if hi : i < n then
      let (l, pivot) := row n i hi a l
      -- Written with `<` so that a `NaN` pivot also gives `none`.
      if !decide (machineEps * ROps.abs (a.get (LU.flatIdx n i i hi hi)) < pivot) then none
      else factorLoop n fuel (i + 1) a (l.set (LU.flatIdx n i i hi hi) (ROps.sqrt pivot))
    else some l

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Cholesky factorization of a symmetric positive definite matrix, reading only the lower
triangle of `A` (the diagonal included). Returns `none` when a pivot `Aᵢᵢ - Σ_{k<i} Lᵢₖ²` is not
above `machinePrec · Aᵢᵢ` (not positive at `ℝ`). With `factor A = some c`, `c.l` is lower triangular with zeros above the diagonal and
`A = c.l c.lᵀ`. -/
def factor (A : R^[I, I]) : Option (Cholesky R I) :=
  let a : R^[nI * nI] := A.reindex (J := Fin (nI * nI))
  match factorLoop nI nI 0 a 0 with
  | none => none
  | some l => some { l := l.reindex (J := I × I) }

/-- Back substitution with the transpose `Lᵀ` of a lower triangular `L`:
`x[i] = (y[i] - Σ_{j>i} L[j, i] x[j]) / L[i, i]`, for `i` from `nI - 1` down to `0`. It reads
`L[j, i]` (`j ≥ i`) directly from the flat row-major copy of `L`, so no transposed copy is made,
and writes `x` in place (no allocation in the inner loop). -/
def solveTransposed (L : R^[I, I]) (y : R^[I]) : R^[I] :=
  let a : R^[nI * nI] := L.reindex (J := Fin (nI * nI))
  let y : R^[nI] := y.reindex (J := Fin nI)
  let x : R^[nI] := Id.run do
    let mut x : R^[nI] := y
    for_all_fast hr : r in 0...nI do
      have hr' : r < nI := (Std.Rco.mem_iff.mp hr).2
      -- `i = nI - 1 - r` runs from `nI - 1` down to `0`
      let i : Fin nI := ⟨nI - 1 - r, by omega⟩
      let mut acc : R := x.get i
      for_all_fast hj : j in (i.1 + 1)...nI do
        have hj' : j < nI := (Std.Rco.mem_iff.mp hj).2
        let lji : R := a.get (LU.flatIdx nI j i.1 hj' i.2)
        let xj : R := x.get ⟨j, hj'⟩
        acc := acc - lji * xj
      let lii : R := a.get (LU.flatIdx nI i i i.2 i.2)
      x := x.set i (acc / lii)
    return x
  x.reindex (J := I)

/-- Solves `A x = b` from the Cholesky factor `c` of `A`: forward substitution with `L`
(`LU.solveLowerTriangular`), then back substitution with `Lᵀ` (`solveTransposed`). Total:
indefiniteness was already reported by `factor`. -/
def solve (c : Cholesky R I) (b : R^[I]) : R^[I] :=
  solveTransposed c.l (LU.solveLowerTriangular c.l b)

end Cholesky

end SciLean.Impl.LinearAlgebra
