module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Dense LU factorization with partial pivoting

Design §5.1 and §8. Used by `Roots.newtonSystem` and `Optim.minimizeNewton`. Failure is reported
by `Option` (a zero pivot gives `none`); callers map `none` to their own `.singular` status.

Conventions. For an `n × n` matrix `A`, `factor A = some f` gives `f.perm` and `f.lu` with
`(P A)[i, j] = A[f.perm[i], j]` (`f.perm[i]` is the original row that ended up in row `i`) and
`P A = L U`, where `L` is unit lower triangular (its multipliers are stored strictly below the
diagonal of `f.lu`) and `U` is upper triangular (stored on and above the diagonal).

The kernels work on a flat row-major copy of the matrix (the entry `(i, j)` at `i * n + j`) with
`for_all_fast` loops, comparing only through `≤`, `<`, `ROps.abs` and `req`.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage,
fine for `n ≲ 100`.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loops index the flat
copy directly.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The packed LU factorization: the public type `SciLean.LinearAlgebra.LU`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev LU (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] := SciLean.LinearAlgebra.LU R I

namespace LU

/-- The flat row-major index `i * n + j` of the entry `(i, j)` of an `n × n` matrix. -/
@[inline] def flatIdx (n i j : ℕ) (hi : i < n) (hj : j < n) : Fin (n * n) :=
  ⟨i * n + j, calc
    i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right n hi⟩

/-- The pivot row for column `k`: the first row `i ≥ k` maximizing `|a[i, k]|`, in the flat
row-major matrix `a`. -/
def pivotRow (n : ℕ) (k : Fin n) (a : R^[n * n]) : Fin n := Id.run do
  let mut p : Fin n := k
  let mut best : R := ROps.abs (a.get (flatIdx n k k k.2 k.2))
  for_all_fast hi : i in (k.1 + 1)...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let v := ROps.abs (a.get (flatIdx n i k.1 hi' k.2))
    if best < v then
      p := ⟨i, hi'⟩
      best := v
  return p

/-- Swaps the rows `k` and `p` (all columns) of the flat row-major matrix `a`. -/
def swapRows (n : ℕ) (k p : Fin n) (a : R^[n * n]) : R^[n * n] := Id.run do
  let mut a := a
  if p ≠ k then
    for_all_fast hj : j in 0...n do
      have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
      let t : R := a.get (flatIdx n k j k.2 hj')
      let u : R := a.get (flatIdx n p j p.2 hj')
      a := a.set (flatIdx n k j k.2 hj') u
      a := a.set (flatIdx n p j p.2 hj') t
  return a

/-- The elimination step of column `k` on the flat matrix `a`, after the pivot has been swapped to
row `k`: for `i > k`, `l := a[i, k] / a[k, k]` is stored in `a[i, k]`, and
`a[i, j] := a[i, j] - l * a[k, j]` for `j > k`. Row `k` and the pivot are not written, so every
update reads only entries that this step does not change. -/
def eliminate (n : ℕ) (k : Fin n) (a : R^[n * n]) : R^[n * n] := Id.run do
  let mut a := a
  let piv : R := a.get (flatIdx n k k k.2 k.2)
  for_all_fast hi : i in (k.1 + 1)...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let aik : R := a.get (flatIdx n i k.1 hi' k.2)
    let l : R := aik / piv
    a := a.set (flatIdx n i k.1 hi' k.2) l
    for_all_fast hj : j in (k.1 + 1)...n do
      have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
      let aij : R := a.get (flatIdx n i j hi' hj')
      let akj : R := a.get (flatIdx n k j k.2 hj')
      a := a.set (flatIdx n i j hi' hj') (aij - l * akj)
  return a

/-- The largest modulus of the entries of a flat array: the scale of the zero tests. -/
def maxAbs {k : ℕ} (a : R^[k]) : R := Id.run do
  let mut m : R := 0
  for_all_fast hi : i in 0...k do
    have hi' : i < k := (Std.Rco.mem_iff.mp hi).2
    m := ROps.max m (ROps.abs (a.get ⟨i, hi'⟩))
  return m

/-- The column loop of `factor` on the flat matrix `a` and the permutation `perm`, from column
`k`, with `fuel` columns left (structural recursion on `fuel`). For each column it finds the pivot
row, returns `none` if the pivot is tiny against `scale` (`scale` is the largest modulus of the
input, `|pv| ≤ machinePrec · ‖A‖`), and otherwise swaps rows `k` and the pivot row (in `a` and in
`perm`) and eliminates. -/
def factorLoop (n : ℕ) (scale : R) : (fuel k : ℕ) → R^[n * n] → Vector (Fin n) n →
    Option (R^[n * n] × Vector (Fin n) n)
  | 0, _, a, perm => some (a, perm)
  | fuel + 1, k, a, perm =>
    if hk : k < n then
      let k' : Fin n := ⟨k, hk⟩
      let p := pivotRow n k' a
      let pv : R := a.get (flatIdx n p k p.2 hk)
      if isTiny pv scale then none
      else
        let a := eliminate n k' (swapRows n k' p a)
        factorLoop n scale fuel (k + 1) a (perm.swap k p hk p.2)
    else some (a, perm)

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- LU factorization with partial pivoting. Returns `none` on a pivot `|pv| ≤ machinePrec · ‖A‖`
(a zero pivot at `ℝ`, numerically singular at `Float`).
With `factor A = some f`, `(P A)[i, j] = A[f.perm[i], j]` and `P A = L U` with `L` unit lower and
`U` upper triangular, packed in `f.lu`. -/
def factor (A : R^[I, I]) : Option (LU R I) :=
  let a : R^[nI * nI] := A.reindex (J := Fin (nI * nI))
  match factorLoop nI (maxAbs a) nI 0 a (Vector.ofFn fun i => i) with
  | none => none
  | some (a, perm) => some { lu := a.reindex (J := I × I), perm }

/-- Forward substitution with the unit lower factor `L` of `f`, applied to the permuted `b`:
`y[i] = b[perm[i]] - Σ_{j<i} L[i, j] y[j]`. -/
def solveLower (f : LU R I) (b : R^[I]) : R^[I] :=
  let a : R^[nI * nI] := f.lu.reindex (J := Fin (nI * nI))
  let b : R^[nI] := b.reindex (J := Fin nI)
  let y : R^[nI] := Id.run do
    let mut y : R^[nI] := 0
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      let mut acc : R := b.get f.perm[i]
      for_all_fast hj : j in 0...i do
        have hj' : j < nI := lt_trans (Std.Rco.mem_iff.mp hj).2 hi'
        let lij : R := a.get (flatIdx nI i j hi' hj')
        let yj : R := y.get ⟨j, hj'⟩
        acc := acc - lij * yj
      y := y.set ⟨i, hi'⟩ acc
    return y
  y.reindex (J := I)

/-- Back substitution with the upper factor `U` of `f`:
`x[i] = (y[i] - Σ_{j>i} U[i, j] x[j]) / U[i, i]`, for `i` from `nI - 1` down to `0`. -/
def solveUpper (f : LU R I) (y : R^[I]) : R^[I] :=
  let a : R^[nI * nI] := f.lu.reindex (J := Fin (nI * nI))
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
        let uij : R := a.get (flatIdx nI i j i.2 hj')
        let xj : R := x.get ⟨j, hj'⟩
        acc := acc - uij * xj
      let uii : R := a.get (flatIdx nI i i i.2 i.2)
      x := x.set i (acc / uii)
    return x
  x.reindex (J := I)

/-- The unit lower triangular factor `L` of `f`: `1` on the diagonal, the entries of `f.lu` (the
multipliers) strictly below it and `0` above. Built on the flat row-major copy of `f.lu`, entry
`k` being the entry `(k / nI, k % nI)`. -/
def lower (f : LU R I) : R^[I, I] :=
  letI : Inhabited R := ⟨0⟩
  let a : R^[nI * nI] := f.lu.reindex (J := Fin (nI * nI))
  let l : R^[nI * nI] := Tensor.ofFn fun k : Fin (nI * nI) =>
    if k.1 % nI < k.1 / nI then a.get k else if k.1 % nI = k.1 / nI then 1 else 0
  l.reindex (J := I × I)

/-- The upper triangular factor `U` of `f`: the entries of `f.lu` on and above the diagonal and `0`
below. Built on the flat row-major copy of `f.lu`, entry `k` being the entry `(k / nI, k % nI)`. -/
def upper (f : LU R I) : R^[I, I] :=
  letI : Inhabited R := ⟨0⟩
  let a : R^[nI * nI] := f.lu.reindex (J := Fin (nI * nI))
  let u : R^[nI * nI] := Tensor.ofFn fun k : Fin (nI * nI) =>
    if k.1 / nI ≤ k.1 % nI then a.get k else 0
  u.reindex (J := I × I)

/-- The sign `±1` of the row map `perm` of an `n × n` factorization: `(-1)` to the number
of inversions, i.e. of pairs `i < j` with `perm[j] < perm[i]`. Counted by two nested `for_all_fast`
loops, `O(n²)` comparisons, flipping the sign at each inversion (Mathlib's
`Equiv.Perm.sign_eq_prod_prod_Ioi`). -/
def permSign (n : ℕ) (perm : Vector (Fin n) n) : R := Id.run do
  let mut s : R := 1
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    for_all_fast hj : j in (i + 1)...n do
      have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
      s := if perm[j] < perm[i] then -s else s
  return s

/-- The determinant of the factored matrix: the sign of the row map `f.perm` times the product of
the diagonal of `U`, read from the flat copy of `f.lu`. The sign is `permSign` (`O(n²)`
comparisons), the product `O(n)` multiplications. -/
def det (f : LU R I) : R :=
  let a : R^[nI * nI] := f.lu.reindex (J := Fin (nI * nI))
  Id.run do
    let mut d : R := permSign nI f.perm
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      d := d * a.get (flatIdx nI i i hi' hi')
    return d

/-- Solves `A x = b` from the factorization `f` of `A` (`solveLower` then `solveUpper`). Total:
singularity was already reported by `factor`. -/
def solve (f : LU R I) (b : R^[I]) : R^[I] :=
  solveUpper f (solveLower f b)

/-- Back substitution with the upper triangular matrix `U`, which is `solveUpper` on the packed
factor `{ lu := U, perm := identity }`: back substitution reads only the upper triangle of `U`
(the diagonal included) and never `perm`. -/
def solveUpperTriangular (U : R^[I, I]) (y : R^[I]) : R^[I] :=
  solveUpper (⟨U, Vector.ofFn fun i => i⟩ : LU R I) y

/-- Forward substitution with a lower triangular matrix `L` that has a diagonal:
`x[i] = (b[i] - Σ_{j<i} L[i, j] x[j]) / L[i, i]`, for `i` from `0` up. It reads the strict lower
triangle and the diagonal of the flat row-major copy of `L`, and writes `x` in place (no
allocation in the inner loop). -/
def solveLowerDiag (L : R^[I, I]) (b : R^[I]) : R^[I] :=
  let a : R^[nI * nI] := L.reindex (J := Fin (nI * nI))
  let b : R^[nI] := b.reindex (J := Fin nI)
  let x : R^[nI] := Id.run do
    let mut x : R^[nI] := b
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      let mut acc : R := x.get ⟨i, hi'⟩
      for_all_fast hj : j in 0...i do
        have hj' : j < nI := lt_trans (Std.Rco.mem_iff.mp hj).2 hi'
        let lij : R := a.get (flatIdx nI i j hi' hj')
        let xj : R := x.get ⟨j, hj'⟩
        acc := acc - lij * xj
      let lii : R := a.get (flatIdx nI i i hi' hi')
      x := x.set ⟨i, hi'⟩ (acc / lii)
    return x
  x.reindex (J := I)

/-- Forward substitution with the lower triangular matrix `L`. With `unitDiagonal`, it is
`solveLower` on the packed factor `{ lu := L, perm := identity }`, which reads only the strict
lower triangle of `L` and takes the diagonal to be `1`; otherwise it is `solveLowerDiag`, which
also reads the diagonal. -/
def solveLowerTriangular (L : R^[I, I]) (b : R^[I]) (unitDiagonal : Bool := false) : R^[I] :=
  if unitDiagonal then solveLower (⟨L, Vector.ofFn fun i => i⟩ : LU R I) b
  else solveLowerDiag L b

end LU

end SciLean.Impl.LinearAlgebra
