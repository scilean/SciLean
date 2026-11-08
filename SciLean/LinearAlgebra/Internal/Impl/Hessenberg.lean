module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.QR
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Hessenberg reduction by Householder similarities

Design §5.1 and §8. `hessenberg A` computes `A = Q H Qᵀ` with `H` upper Hessenberg and `Q`
orthogonal: Golub–Van Loan, *Matrix Computations* (4th ed.), Algorithm 7.4.2; LAPACK `dgehd2`
(the reduction) and `dorghr` (forming `Q`).

For each column `j < n - 2` the pivot is `p = j + 1`, with `α = a[p, j]` and `s = Σ_{i>p} a[i, j]²`.
If `s = 0` nothing changes (`Pⱼ = 1`). Otherwise the reflector `Pⱼ = 1 - τⱼ vⱼ vⱼᵀ` has the `dlarfg`
conventions of `QR.step`: `β = -sign(α) √(α² + s)` (`sign 0 = 1`), `τⱼ = (β - α) / β`, `vⱼ[p] = 1`,
`vⱼ[i] = a[i, j] / (α - β)` for `i > p`, and `vⱼ` vanishes above `p`. It is applied from the left
(rows `p…n-1`, all columns), then the column `j` is set to its exact value `(β, 0, …, 0)` below
row `p - 1`, then from the right (columns `p…n-1`, all rows) to `H` and to the accumulated `Q`
(`H ← Pⱼ H Pⱼ`, `Q ← Q Pⱼ`, starting from `Q = 1`), so that `Q = P₀ ⋯ Pₙ₋₃`.

The two reflector kernels `Hessenberg.reflectRows` and `Hessenberg.reflectCols` act on full rows
and columns of a flat `n × n` matrix with no skipped ranges: at `ℝ` each is exactly a matrix
product, without a zero-pattern hypothesis. They are general (a vector `v` read on `[k0, k1)`), so
that the Francis iteration of `schur` reuses them.

The kernels work on flat row-major `n × n` storage (the entry `(i, j)` at `i * n + j`, `QR.flatIdx`)
with `for_all_fast` loops that allocate nothing in the inner loops, comparing scalars only through
`<` and `req`. The Householder vector lives in a work vector `v` that is passed through the steps.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage, fine
for matrices up to `≈ 100 × 100`.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loops index the flat
copy directly.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The public type `SciLean.LinearAlgebra.Hessenberg`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev Hessenberg (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] := SciLean.LinearAlgebra.Hessenberg R I

namespace Hessenberg

/-- The reflector `1 - τ v vᵀ`, with `v` read on `[k0, k1)` only, applied from the left to the flat
`n × n` matrix `a`: for every column `c < n`, `w = Σ_{i∈[k0,k1)} v[i] a[i, c]`, then
`a[i, c] -= τ w v[i]` for `i ∈ [k0, k1)`. Rows outside `[k0, k1)` are untouched. -/
def reflectRows (n k0 k1 : ℕ) (h : k0 ≤ k1 ∧ k1 ≤ n) (v : R^[n]) (tau : R) (a : R^[n * n]) :
    R^[n * n] := Id.run do
  let mut a := a
  for_all_fast hc : c in 0...n do
    have hc' : c < n := (Std.Rco.mem_iff.mp hc).2
    let mut w : R := 0
    for_all_fast hi : i in k0...k1 do
      have hi' : i < n := lt_of_lt_of_le (Std.Rco.mem_iff.mp hi).2 h.2
      w := w + v.get ⟨i, hi'⟩ * a.get (QR.flatIdx n n i c hi' hc')
    let tw : R := tau * w
    for_all_fast hi : i in k0...k1 do
      have hi' : i < n := lt_of_lt_of_le (Std.Rco.mem_iff.mp hi).2 h.2
      let aic : R := a.get (QR.flatIdx n n i c hi' hc')
      a := a.set (QR.flatIdx n n i c hi' hc') (aic - tw * v.get ⟨i, hi'⟩)
  return a

/-- The reflector `1 - τ v vᵀ`, with `v` read on `[k0, k1)` only, applied from the right to the
flat `n × n` matrix `a`: for every row `r < n`, `w = Σ_{i∈[k0,k1)} a[r, i] v[i]`, then
`a[r, i] -= τ w v[i]` for `i ∈ [k0, k1)`. Columns outside `[k0, k1)` are untouched. -/
def reflectCols (n k0 k1 : ℕ) (h : k0 ≤ k1 ∧ k1 ≤ n) (v : R^[n]) (tau : R) (a : R^[n * n]) :
    R^[n * n] := Id.run do
  let mut a := a
  for_all_fast hr : r in 0...n do
    have hr' : r < n := (Std.Rco.mem_iff.mp hr).2
    let mut w : R := 0
    for_all_fast hi : i in k0...k1 do
      have hi' : i < n := lt_of_lt_of_le (Std.Rco.mem_iff.mp hi).2 h.2
      w := w + a.get (QR.flatIdx n n r i hr' hi') * v.get ⟨i, hi'⟩
    let tw : R := tau * w
    for_all_fast hi : i in k0...k1 do
      have hi' : i < n := lt_of_lt_of_le (Std.Rco.mem_iff.mp hi).2 h.2
      let ari : R := a.get (QR.flatIdx n n r i hr' hi')
      a := a.set (QR.flatIdx n n r i hr' hi') (ari - tw * v.get ⟨i, hi'⟩)
  return a

/-- The Householder vector of column `j` in the work vector `v`: `v[p] = 1` and
`v[i] = a[i, j] / d` for `i > p` (`p = j + 1`, `d = α - β`). Entries of `v` below `p`'s range
`[p, n)` are not touched. -/
def setVector (n j : ℕ) (hj : j + 1 < n) (d : R) (a : R^[n * n]) (v : R^[n]) : R^[n] :=
  Id.run do
    let mut v := v
    v := v.set ⟨j + 1, hj⟩ 1
    for_all_fast hi : i in (j + 2)...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      v := v.set ⟨i, hi'⟩ (a.get (QR.flatIdx n n i j hi' (by omega)) / d)
    return v

/-- Writes the exact value of column `j` after the left reflector: `a[p, j] := β` and
`a[i, j] := 0` for `i > p` (`p = j + 1`). -/
def setColumn (n j : ℕ) (hj : j + 1 < n) (beta : R) (a : R^[n * n]) : R^[n * n] := Id.run do
  let mut a := a
  a := a.set (QR.flatIdx n n (j + 1) j hj (by omega)) beta
  for_all_fast hi : i in (j + 2)...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    a := a.set (QR.flatIdx n n i j hi' (by omega)) 0
  return a

/-- The squared norm `Σ_{i>p} a[i, j]²` of column `j` strictly below the pivot row `p = j + 1`. -/
def subColumnSq (n j : ℕ) (hj : j + 1 < n) (a : R^[n * n]) : R := Id.run do
  let mut s : R := 0
  for_all_fast hi : i in (j + 2)...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let x : R := a.get (QR.flatIdx n n i j hi' (by omega))
    s := s + x * x
  return s

/-- Column `j` of the flat `n × n` matrix `a` with the entries below the subdiagonal set to zero. -/
def zeroBelow (n j : ℕ) (hp : j + 1 < n) (a : R^[n * n]) : R^[n * n] := Id.run do
  let mut a := a
  for_all_fast hi : i in (j + 2)...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    a := a.set (QR.flatIdx n n i j hi' (by omega)) 0
  return a

/-- The step of column `j` on the flat matrices `a` (`H`), `q` and the work vector `v`. With
pivot `p = j + 1`, `α = a[p, j]` and `s = Σ_{i>p} a[i, j]²`: if `s = 0`, nothing changes.
Otherwise `β = -sign(α) √(α² + s)` (`sign 0 = 1`), `τ = (β - α) / β`, `v[p] = 1`,
`v[i] = a[i, j] / (α - β)` for `i > p`; then, in this order, `a := reflectRows p n v τ a`,
`a[p, j] := β` and `a[i, j] := 0` for `i > p` (the exact values of the left product at `ℝ`),
`a := reflectCols p n v τ a` and `q := reflectCols p n v τ q`. -/
def step (n j : ℕ) (scale : R) (hj : j + 2 < n) (a q : R^[n * n]) (v : R^[n]) :
    R^[n * n] × R^[n * n] × R^[n] :=
  have hp : j + 1 < n := by omega
  let alpha : R := a.get (QR.flatIdx n n (j + 1) j hp (by omega))
  let s : R := subColumnSq n j hp a
  if req s 0 then (a, q, v)
  -- `‖A[j+2.., j]‖ ≤ machinePrec · ‖A‖`, on the squares: no reflector, and the column is written as
  -- zero below the subdiagonal (never at `ℝ`, where this is the exact test above)
  else if isTiny s (machineEps * scale * scale) then (zeroBelow n j hp a, q, v)
  else
    let nrm : R := ROps.sqrt (alpha * alpha + s)
    let beta : R := if alpha < 0 then nrm else -nrm
    let tj : R := (beta - alpha) / beta
    let v := setVector n j hp (alpha - beta) a v
    let h : j + 1 ≤ n ∧ n ≤ n := ⟨by omega, le_refl n⟩
    let a := reflectRows n (j + 1) n ⟨h.1, h.2⟩ v tj a
    let a := setColumn n j hp beta a
    let a := reflectCols n (j + 1) n ⟨h.1, h.2⟩ v tj a
    let q := reflectCols n (j + 1) n ⟨h.1, h.2⟩ v tj q
    (a, q, v)

/-- The identity matrix in flat row-major `n × n` storage. -/
def identity (n : ℕ) : R^[n * n] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun k : Fin (n * n) => if k.1 / n = k.1 % n then 1 else 0

/-- The flat core of the Hessenberg reduction: `step` for the columns `j < n - 2` on the flat
matrix `a`, starting from `q = 1` and the work vector `v`; returns `(H, Q)`. -/
def reduce (n : ℕ) (a : R^[n * n]) (q : R^[n * n]) (v : R^[n]) : R^[n * n] × R^[n * n] :=
  Id.run do
    let a0 := a
    let mut a := a
    let mut q := q
    let mut v := v
    for_all_fast hj : j in 0...(n - 2) do
      have hj0 : j < n - 2 := (Std.Rco.mem_iff.mp hj).2
      have hj' : j + 2 < n := by omega
      let (a', q', v') := step n j (LU.maxAbs a0) hj' a q v
      a := a'
      q := q'
      v := v'
    return (a, q)

end Hessenberg

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Hessenberg reduction `A = Q H Qᵀ` of `A` by Householder similarities (Golub–Van Loan
Alg. 7.4.2; LAPACK `dgehd2` and `dorghr`): `H` is upper Hessenberg with exact zeros below the first
subdiagonal and `Q = P₀ ⋯ Pₙ₋₃` is orthogonal, with `Pⱼ = 1 - τⱼ vⱼ vⱼᵀ` zeroing column `j` below
row `j + 1` (`Pⱼ = 1` if it is already zero there). Cost `O(n³)`.

For each column `j < n - 2`, the reflector `Pⱼ = householderMatrix vⱼ` acting on the rows
`j + 1, …, n - 1` zeroes column `j` below the first subdiagonal and is applied on both sides,
`H ← Pⱼ H Pⱼ`; then `Q = P₀ ⋯ Pₙ₋₃` is formed. The zero-column test is
`‖A[j+1.., j]‖ ≤ machinePrec · ‖A‖`. -/
def hessenberg (A : R^[I, I]) : Hessenberg R I :=
  let a : R^[nI * nI] := A.reindex (J := Fin (nI * nI))
  let (h, q) := Hessenberg.reduce nI a (Hessenberg.identity nI) 0
  { q := q.reindex (J := I × I), h := h.reindex (J := I × I) }

end SciLean.Impl.LinearAlgebra
