module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.Givens
public import SciLean.LinearAlgebra.Internal.Impl.Hessenberg
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Real Schur form: the kernels of the QR algorithm, eigenvalues of the diagonal blocks

Design §5.1 and §8. `Schur.eigenvalues s` reads the eigenvalues of a quasi-upper-triangular `s.t`
as real and imaginary parts `(re, im)` (LAPACK `wr` and `wi`), on the flat row-major copy of `s.t`
(`QR.flatIdx n n`).

The blocks are read from the top, with a skip flag in a `for_all_fast` loop (no allocation in the
loop). At row `i`, a `2 × 2` block on the rows `i, i + 1` when `i + 1 < n` and `t[i+1, i] ≠ 0`
(`req`: an exact test by design, because `schur` writes exact zeros on the deflated subdiagonal
entries), otherwise a `1 × 1` block giving `(t[i, i], 0)`. For a block
`[[a, b], [c, d]]` let `p = (a - d) / 2`, `δ = p² + b c` and `mid = (a + d) / 2`: if `δ < 0` the
eigenvalues are `(mid, √(-δ))` then `(mid, -√(-δ))` (the conjugate pair adjacent, the positive
imaginary part first), and if `δ ≥ 0` they are `(mid + √δ, 0)` then `(mid - √δ, 0)`.

The kernels of the Francis double-shift QR algorithm (Golub–Van Loan, *Matrix Computations*
(4th ed.), Alg. 7.5.1 and 7.5.2; LAPACK `dlahqr` and `dlanv2`) work on the same flat storage, with
`for_all_fast` loops that allocate nothing in the inner loops:

* `Schur.rotateRows` and `Schur.rotateCols` apply a rotation `G` (the identity with
  `[[cs, -sn], [sn, cs]]` at `i, i + 1`) as `Gᵀ a` and `a G` on full rows and columns.
* `Schur.lanv2` standardizes a `2 × 2` diagonal block by one rotation (LAPACK `dlanv2`): to
  upper triangular for real eigenvalues, to an equal diagonal with `b c < 0` for a complex pair.
* `Schur.francisStep` does one double-shift step on a window `[lo, hi)`: the first column of the
  shift polynomial, then the bulge chase by `3 × 3` (and finally `2 × 2`) Householder reflectors,
  through the shared kernels `Hessenberg.reflectRows` and `Hessenberg.reflectCols` acting on full
  rows and columns.

The only direct writes into `T` are values that are exact at `ℝ` (the zeros below the
subdiagonal after a reflector, `t[i+1, i] = 0` and the equal diagonal of `lanv2`), so that at `ℝ`
every kernel is an exact orthogonal similarity.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loop indexes the flat
copy directly.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The public type `SciLean.LinearAlgebra.Schur`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev Schur (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] := SciLean.LinearAlgebra.Schur R I

namespace Schur

/-- The eigenvalues of the diagonal blocks of the flat row-major `n × n` matrix `t`, as `(re, im)`:
the blocks are read from the top, a `2 × 2` block at row `i` when `i + 1 < n` and `t[i+1, i] ≠ 0`
(then the row `i + 1` is skipped), otherwise a `1 × 1` block `(t[i, i], 0)`. A block
`[[a, b], [c, d]]` with `δ = ((a - d) / 2)² + b c` and `mid = (a + d) / 2` gives
`(mid, ±√(-δ))` for `δ < 0` and `(mid ± √δ, 0)` otherwise, the `+` first. -/
def eigenvaluesFlat (n : ℕ) (t : R^[n * n]) : R^[n] × R^[n] := Id.run do
  let mut re : R^[n] := 0
  let mut im : R^[n] := 0
  let mut skip : Bool := false
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    if skip then
      skip := false
    else if h : i + 1 < n then
      let a : R := t.get (QR.flatIdx n n i i hi' hi')
      let c : R := t.get (QR.flatIdx n n (i + 1) i h hi')
      -- exact test: `schur` writes exact zeros on deflated subdiagonal entries
      if req c 0 then
        re := re.set ⟨i, hi'⟩ a
      else
        let b : R := t.get (QR.flatIdx n n i (i + 1) hi' h)
        let d : R := t.get (QR.flatIdx n n (i + 1) (i + 1) h h)
        let p : R := (a - d) / 2
        let delta : R := p * p + b * c
        let mid : R := (a + d) / 2
        if delta < 0 then
          let w : R := ROps.sqrt (-delta)
          re := (re.set ⟨i, hi'⟩ mid).set ⟨i + 1, h⟩ mid
          im := (im.set ⟨i, hi'⟩ w).set ⟨i + 1, h⟩ (-w)
        else
          let w : R := ROps.sqrt delta
          re := (re.set ⟨i, hi'⟩ (mid + w)).set ⟨i + 1, h⟩ (mid - w)
        skip := true
    else
      re := re.set ⟨i, hi'⟩ (t.get (QR.flatIdx n n i i hi' hi'))
  return (re, im)

/-- The rotation `Gᵀ a` of the rows `i, i + 1` of the flat `n × n` matrix `a`, where `G` is the
identity with the block `[[cs, -sn], [sn, cs]]` on the rows and columns `i, i + 1`: for every column
`c < n`, `(a[i, c], a[i+1, c]) ← (cs a[i, c] + sn a[i+1, c], -sn a[i, c] + cs a[i+1, c])`. The
other rows are untouched (Golub–Van Loan §5.1.8; LAPACK `drot`). -/
def rotateRows (n i : ℕ) (hi : i + 1 < n) (cs sn : R) (a : R^[n * n]) : R^[n * n] := Id.run do
  let mut a := a
  for_all_fast hc : c in 0...n do
    have hc' : c < n := (Std.Rco.mem_iff.mp hc).2
    let x : R := a.get (QR.flatIdx n n i c (by omega) hc')
    let y : R := a.get (QR.flatIdx n n (i + 1) c hi hc')
    a := a.set (QR.flatIdx n n i c (by omega) hc') (cs * x + sn * y)
    a := a.set (QR.flatIdx n n (i + 1) c hi hc') (cs * y - sn * x)
  return a

/-- The rotation `a G` of the columns `i, i + 1` of the flat `n × n` matrix `a`, with `G` as in
`rotateRows`: for every row `r < n`,
`(a[r, i], a[r, i+1]) ← (cs a[r, i] + sn a[r, i+1], -sn a[r, i] + cs a[r, i+1])`. The other
columns are untouched. -/
def rotateCols (n i : ℕ) (hi : i + 1 < n) (cs sn : R) (a : R^[n * n]) : R^[n * n] := Id.run do
  let mut a := a
  for_all_fast hr : r in 0...n do
    have hr' : r < n := (Std.Rco.mem_iff.mp hr).2
    let x : R := a.get (QR.flatIdx n n r i hr' (by omega))
    let y : R := a.get (QR.flatIdx n n r (i + 1) hr' hi)
    a := a.set (QR.flatIdx n n r i hr' (by omega)) (cs * x + sn * y)
    a := a.set (QR.flatIdx n n r (i + 1) hr' hi) (cs * y - sn * x)
  return a

/-- The standardization of the `2 × 2` block on the rows and columns `i, i + 1` of the flat
`n × n` matrices `t` (`T`) and `q` (`Q`), by one rotation `G` (`rotateRows`): `T ← Gᵀ T G` on the
full rows and columns and `Q ← Q G` (LAPACK `dlanv2`, as called by `dlahqr`; Golub–Van Loan
§7.4.1). With the block `[[a, b], [c, d]]` (`c ≠ 0` when called), `p = (a - d) / 2` and
`δ = p² + b c`:

* `δ ≥ 0` (real eigenvalues): `z = p + sign(p) √δ` (`sign 0 = +1`) and `(cs, sn) = givens z c`, so
  that `(cs, sn)` is proportional to `(z, c)`, an eigenvector of the block for `d + z`; after the
  rotation `t[i+1, i] := 0`, its exact value at `ℝ`.
* `δ < 0` (a complex pair): nothing changes if `a = d`. Otherwise `σ = b + c`,
  `τ = √(σ² + (a - d)²)` (scaled by `max (|σ|, |a - d|)` as in `givens`),
  `cs = √((1 + |σ| / τ) / 2)` and `sn = -(p / (τ cs)) sign(σ)`; after the rotation the diagonal
  entries are equal at `ℝ`, and both are set to their mean `(t[i, i] + t[i+1, i+1]) / 2`, so
  that the block is `[[a', b'], [c', a']]` with `b' c' < 0`.

The block is updated by the rotation kernels and the only direct writes are values that are
exact at `ℝ`, so that at `ℝ` the result is `(Gᵀ T G, Q G)`. -/
def lanv2 (n i : ℕ) (hi : i + 1 < n) (t q : R^[n * n]) : R^[n * n] × R^[n * n] :=
  have hi0 : i < n := by omega
  let a : R := t.get (QR.flatIdx n n i i hi0 hi0)
  let b : R := t.get (QR.flatIdx n n i (i + 1) hi0 hi)
  let c : R := t.get (QR.flatIdx n n (i + 1) i hi hi0)
  let d : R := t.get (QR.flatIdx n n (i + 1) (i + 1) hi hi)
  let p : R := (a - d) / 2
  let delta : R := p * p + b * c
  -- a rounding-level `δ` of either sign (`|δ| ≤ machinePrec · scale²`, `scale` the largest entry of
  -- the block) is a double real eigenvalue
  let scale : R := ROps.max (ROps.max (ROps.abs a) (ROps.abs b)) (ROps.max (ROps.abs c) (ROps.abs d))
  if decide (delta < 0) && !isTiny delta (scale * scale) then
    if req a d then (t, q)
    else
      let sigma : R := b + c
      let e : R := a - d
      let m : R := ROps.max (ROps.abs sigma) (ROps.abs e)
      let x : R := sigma / m
      let y : R := e / m
      let tau : R := m * ROps.sqrt (x * x + y * y)
      let cs : R := ROps.sqrt ((1 + ROps.abs sigma / tau) / 2)
      let sn : R := if sigma < 0 then p / (tau * cs) else -(p / (tau * cs))
      let t := rotateRows n i hi cs sn t
      let t := rotateCols n i hi cs sn t
      let q := rotateCols n i hi cs sn q
      let mid : R := (t.get (QR.flatIdx n n i i hi0 hi0) +
        t.get (QR.flatIdx n n (i + 1) (i + 1) hi hi)) / 2
      let t := t.set (QR.flatIdx n n i i hi0 hi0) mid
      let t := t.set (QR.flatIdx n n (i + 1) (i + 1) hi hi) mid
      (t, q)
  else
    let w : R := ROps.sqrt (ROps.max delta 0)
    let z : R := if p < 0 then p - w else p + w
    let g := givens scale z c
    let t := rotateRows n i hi g.1 g.2 t
    let t := rotateCols n i hi g.1 g.2 t
    let t := t.set (QR.flatIdx n n (i + 1) i hi hi0) 0
    let q := rotateCols n i hi g.1 g.2 q
    (t, q)

/-- Writes the exact value of column `j` after the left reflector of a bulge-chasing step on the
rows `[k, k + r)`: `t[k, j] := β` and `t[i, j] := 0` for `k < i < k + r`. -/
def setBulge (n j k r : ℕ) (h : j < n ∧ k < k + r ∧ k + r ≤ n) (beta : R) (t : R^[n * n]) :
    R^[n * n] := Id.run do
  let mut t := t
  t := t.set (QR.flatIdx n n k j (by omega) h.1) beta
  for_all_fast hi : i in (k + 1)...(k + r) do
    have hi1 : i < k + r := (Std.Rco.mem_iff.mp hi).2
    have hi' : i < n := by omega
    t := t.set (QR.flatIdx n n i j hi' h.1) 0
  return t

/-- One reflector of the bulge chase, on the rows and columns `[k, k + r)` (`r = 3`, or `r = 2` at
the bottom of the window), from the vector `(x, y, z)` (`z = 0` for `r = 2`), with the `dlarfg`
conventions of `Hessenberg.step`: `s₂ = y² + z²`; if `s₂ = 0` nothing changes, and if `s₂` is tiny
against `x² + s₂` column `k - 1` is written for `write` and nothing else changes. Otherwise
`β = -sign(x) √(x² + s₂)` (`sign 0 = +1`), `τ = (β - x) / β` and `v = (1, y / (x - β), z / (x - β))`
written into the work vector at `[k, k + r)`; then, in this order, `t := reflectRows`, for
`write` (the steps `k > lo`) the write of column `k - 1` (`setBulge`: `β` at row `k`, zeros below,
the exact values of the left product at `ℝ`), `t := reflectCols` and `q := reflectCols`. Every
reflector acts on full rows and columns. -/
def chase (n k r : ℕ) (h : 2 ≤ r ∧ r ≤ 3 ∧ k + r ≤ n) (write : Bool) (x y z : R)
    (t q : R^[n * n]) (v : R^[n]) : R^[n * n] × R^[n * n] × R^[n] :=
  let s2 : R := y * y + z * z
  if req s2 0 then (t, q, v)
  -- `‖(y, z)‖ ≤ machinePrec · ‖(x, y, z)‖`, on the squares: no reflector, and column `k - 1` is
  -- written as if `(y, z)` were zero (never at `ℝ`, where this is the exact test above)
  else if isTiny s2 (machineEps * (x * x + s2)) then
    (if hw : write = true ∧ 0 < k then
      setBulge n (k - 1) k r ⟨by omega, by omega, h.2.2⟩ x t else t, q, v)
  else
    let nrm : R := ROps.sqrt (x * x + s2)
    let beta : R := if x < 0 then nrm else -nrm
    let tau : R := (beta - x) / beta
    let dd : R := x - beta
    let v := v.set ⟨k, by omega⟩ 1
    let v := v.set ⟨k + 1, by omega⟩ (y / dd)
    let v := if h3 : r = 3 then v.set ⟨k + 2, by omega⟩ (z / dd) else v
    let hk : k ≤ k + r ∧ k + r ≤ n := ⟨by omega, h.2.2⟩
    let t := Hessenberg.reflectRows n k (k + r) hk v tau t
    let t := if hw : write = true ∧ 0 < k then
      setBulge n (k - 1) k r ⟨by omega, by omega, h.2.2⟩ beta t else t
    let t := Hessenberg.reflectCols n k (k + r) hk v tau t
    let q := Hessenberg.reflectCols n k (k + r) hk v tau q
    (t, q, v)

/-- The reflector `k` of the bulge chase of `francisStep` on the window rows `[lo, hi)`: `r = 3`
for `k ≤ hi - 3` and `r = 2` for `k = hi - 2`. At `k = lo` the vector is the first column
`(x₀, y₀, z₀)` of the shift polynomial and nothing is written; for `k > lo` it is
`(t[k, k-1], t[k+1, k-1], t[k+2, k-1])` (`z = 0` for `r = 2`), and column `k - 1` is written. -/
def bulge (n lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n) (k : ℕ) (hk : lo ≤ k ∧ k + 2 ≤ hi)
    (x0 y0 z0 : R) (t q : R^[n * n]) (v : R^[n]) : R^[n * n] × R^[n * n] × R^[n] :=
  if h3 : k + 3 ≤ hi then
    if k = lo then chase n k 3 ⟨by omega, by omega, by omega⟩ false x0 y0 z0 t q v
    else
      let x : R := t.get (QR.flatIdx n n k (k - 1) (by omega) (by omega))
      let y : R := t.get (QR.flatIdx n n (k + 1) (k - 1) (by omega) (by omega))
      let z : R := t.get (QR.flatIdx n n (k + 2) (k - 1) (by omega) (by omega))
      chase n k 3 ⟨by omega, by omega, by omega⟩ true x y z t q v
  else
    let x : R := t.get (QR.flatIdx n n k (k - 1) (by omega) (by omega))
    let y : R := t.get (QR.flatIdx n n (k + 1) (k - 1) (by omega) (by omega))
    chase n k 2 ⟨by omega, by omega, by omega⟩ true x y 0 t q v

/-- The bulge chase of `francisStep` on the window `[lo, hi)`: the reflectors `k = lo, …, hi - 2`
(`bulge`), from the first column `(x₀, y₀, z₀)` of the shift polynomial, each applied to the full
rows and columns of `t` and to `q`, with the work vector `v`. -/
def chaseAll (n lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n) (x0 y0 z0 : R) (t q : R^[n * n])
    (v : R^[n]) : R^[n * n] × R^[n * n] × R^[n] := Id.run do
  let mut t := t
  let mut q := q
  let mut v := v
  for_all_fast hk : k in lo...(hi - 1) do
    have hk0 : lo ≤ k := (Std.Rco.mem_iff.mp hk).1
    have hk1 : k < hi - 1 := (Std.Rco.mem_iff.mp hk).2
    have hk' : lo ≤ k ∧ k + 2 ≤ hi := ⟨hk0, by omega⟩
    let (t', q', v') := bulge n lo hi h k hk' x0 y0 z0 t q v
    t := t'
    q := q'
    v := v'
  return (t, q, v)

/-- One Francis double-shift QR step (Golub–Van Loan Alg. 7.5.1, as used in Alg. 7.5.2; LAPACK
`dlahqr`) on the window rows and columns `[lo, hi)` of the flat `n × n` upper Hessenberg matrix
`t` (`T`), accumulated into `q` (`Q`), with the work vector `v`; `m = hi - 1`.

* Shifts, as their sum `s` and product `p`: the eigenvalues of the trailing `2 × 2` block of the
  window, `s = t[m-1, m-1] + t[m, m]`, `p = t[m-1, m-1] t[m, m] - t[m-1, m] t[m, m-1]`; or, for
  `exc`, the `dlahqr` exceptional shift: with `w = |t[m, m-1]| + |t[m-1, m-2]|` and
  `h = 0.75 w + t[m, m]`, `s = 2 h` and `p = h² + 0.4375 w²`.
* The first column of `(T - σ₁)(T - σ₂)`: `x = t[lo, lo]² + t[lo, lo+1] t[lo+1, lo] - s t[lo, lo] + p`,
  `y = t[lo+1, lo] (t[lo, lo] + t[lo+1, lo+1] - s)`, `z = t[lo+1, lo] t[lo+2, lo+1]`.
* The bulge chase `chaseAll`: the reflectors `k = lo, …, hi - 2` (`bulge`, `chase`), each applied
  to the full rows and columns of `T` (`T ← Pₖ T Pₖ`) and to `Q` (`Q ← Q Pₖ`).

At `ℝ` the result is an orthogonal similarity of `T`, upper Hessenberg in the window, with exact
zeros written below the subdiagonal. -/
def francisStep (n lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n) (exc : Bool) (t q : R^[n * n])
    (v : R^[n]) : R^[n * n] × R^[n * n] × R^[n] :=
  have hm : hi - 1 < n := by omega
  have hm1 : hi - 2 < n := by omega
  have hm2 : hi - 3 < n := by omega
  let tmm : R := t.get (QR.flatIdx n n (hi - 1) (hi - 1) hm hm)
  let tmm1 : R := t.get (QR.flatIdx n n (hi - 1) (hi - 2) hm hm1)
  let tm1m1 : R := t.get (QR.flatIdx n n (hi - 2) (hi - 2) hm1 hm1)
  let tm1m : R := t.get (QR.flatIdx n n (hi - 2) (hi - 1) hm1 hm)
  let sp : R × R :=
    if exc then
      let w : R := ROps.abs tmm1 + ROps.abs (t.get (QR.flatIdx n n (hi - 2) (hi - 3) hm1 hm2))
      let hh : R := (0.75 : R) * w + tmm
      (hh + hh, hh * hh + (0.4375 : R) * (w * w))
    else (tm1m1 + tmm, tm1m1 * tmm - tm1m * tmm1)
  let s : R := sp.1
  let p : R := sp.2
  have h0 : lo < n := by omega
  have h1 : lo + 1 < n := by omega
  have h2 : lo + 2 < n := by omega
  let t00 : R := t.get (QR.flatIdx n n lo lo h0 h0)
  let t01 : R := t.get (QR.flatIdx n n lo (lo + 1) h0 h1)
  let t10 : R := t.get (QR.flatIdx n n (lo + 1) lo h1 h0)
  let t11 : R := t.get (QR.flatIdx n n (lo + 1) (lo + 1) h1 h1)
  let t21 : R := t.get (QR.flatIdx n n (lo + 2) (lo + 1) h2 h1)
  let x0 : R := t00 * t00 + t01 * t10 - s * t00 + p
  let y0 : R := t10 * (t00 + t11 - s)
  let z0 : R := t10 * t21
  chaseAll n lo hi h x0 y0 z0 t q v

/-- The state of the QR iteration of `schur` on flat `n × n` storage: `T` (`t`), `Q` (`q`), the
work vector `v` of the reflectors, the active window `[lo, hi)` (the rows `hi, …, n - 1` are
finished blocks), `its` (QR steps taken), `kdefl` (QR steps since the last deflation or finished
block) and `conv` (the iteration converged). -/
structure State (R : Type) {Rs : Type} [RealModelOps R Rs] (n : ℕ) where
  /-- The current `T`, flat row-major. -/
  t : R^[n * n]
  /-- The accumulated `Q`, flat row-major. -/
  q : R^[n * n]
  /-- The work vector of the reflectors. -/
  v : R^[n]
  /-- The first row of the active window. -/
  lo : ℕ
  /-- The number of unfinished leading rows: the active window is `[lo, hi)`. -/
  hi : ℕ
  hlo : lo ≤ hi
  hhi : hi ≤ n
  /-- QR steps taken. -/
  its : ℕ
  /-- QR steps since the last deflation or finished block. -/
  kdefl : ℕ
  /-- The iteration converged (`hi = 0` was reached). -/
  conv : Bool

/-- The deflation test of a subdiagonal entry `c = t[i+1, i]` between the diagonal entries
`a = t[i, i]` and `d = t[i+1, i+1]`: `c = 0 ∨ |c| ≤ tol (|a| + |d|)`. -/
@[inline] def negligible (tol a c d : R) : Bool :=
  isTiny c (ROps.abs a + ROps.abs d) || decide (ROps.abs c ≤ tol * (ROps.abs a + ROps.abs d))

/-- The largest `i ∈ [lo, hi - 1)` whose subdiagonal entry `t[i+1, i]` is `negligible`, scanning
from the bottom `i = hi - 2` upwards (`none` if there is none). -/
def deflationIndex (n : ℕ) (tol : R) (t : R^[n * n]) (lo hi : ℕ) (hhi : hi ≤ n) :
    Option {i : ℕ // lo ≤ i ∧ i + 2 ≤ hi} := Id.run do
  let mut found : Option {i : ℕ // lo ≤ i ∧ i + 2 ≤ hi} := none
  for_all_fast hj : j in 0...(hi - lo - 1) do
    have hj' : j < hi - lo - 1 := (Std.Rco.mem_iff.mp hj).2
    if found.isNone then
      have hi' : lo ≤ hi - 2 - j ∧ hi - 2 - j + 2 ≤ hi := ⟨by omega, by omega⟩
      let a : R := t.get (QR.flatIdx n n (hi - 2 - j) (hi - 2 - j) (by omega) (by omega))
      let c : R := t.get (QR.flatIdx n n (hi - 1 - j) (hi - 2 - j) (by omega) (by omega))
      let d : R := t.get (QR.flatIdx n n (hi - 1 - j) (hi - 1 - j) (by omega) (by omega))
      if negligible tol a c d then
        found := some ⟨hi - 2 - j, hi'⟩
  return found

/-- The deflation scan: at the largest `i ∈ [lo, hi - 1)` whose subdiagonal entry `t[i+1, i]` is
`negligible` (`deflationIndex`, from the bottom), `t[i+1, i] := 0`, `lo := i + 1` and
`kdefl := 0`. Otherwise nothing changes. -/
def scan (n : ℕ) (tol : R) : State R n → State R n
  | ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩ =>
    match deflationIndex n tol t lo hi hhi with
    | none => ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩
    | some ⟨i, hi'⟩ =>
      let t := t.set (QR.flatIdx n n (i + 1) i (by omega) (by omega)) 0
      ⟨t, q, v, i + 1, hi, by omega, hhi, its, 0, conv⟩

/-- A finished `1 × 1` block `[lo, hi)` (`hi - lo = 1`), or the end of `finishPair`: the window is
reset to the unfinished rows above it, `hi := lo`, `lo := 0`, `kdefl := 0`. -/
def finishBlock (n : ℕ) : State R n → State R n
  | ⟨t, q, v, lo, _, _, hhi, its, _, conv⟩ => ⟨t, q, v, 0, lo, Nat.zero_le _, by omega, its, 0, conv⟩

/-- A finished `2 × 2` block `[lo, hi)` (`hi - lo = 2`): `lanv2` at row `lo` (a split into two
`1 × 1` blocks for real eigenvalues, the standard form for a complex pair), then `finishBlock`. -/
def finishPair (n : ℕ) : (s : State R n) → s.hi - s.lo = 2 → State R n
  | ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩, h =>
    let r := lanv2 n lo (by simp only at h; omega) t q
    finishBlock n ⟨r.1, r.2, v, lo, hi, hlo, hhi, its, kdefl, conv⟩

/-- The inner loop of `schur`, with fuel: a round is `scan`, then `hi = 0` (converged) leaves,
a finished `1 × 1` (`finishBlock`) or `2 × 2` (`finishPair`) block continues with the next
round, and a window of `hi - lo ≥ 3` rows leaves. Every round that continues lowers `hi`, so the
fuel `n + 1` is enough. -/
def inner (n : ℕ) (tol : R) : ℕ → State R n → State R n
  | 0, s => s
  | fuel + 1, s =>
    let s := scan n tol s
    if s.hi = 0 then s
    else if s.hi - s.lo = 1 then inner n tol fuel (finishBlock n s)
    else if h2 : s.hi - s.lo = 2 then inner n tol fuel (finishPair n s h2)
    else s

/-- One QR step of `schur` on the window `[lo, hi)` (`hi - lo ≥ 3`): `francisStep`, with the
exceptional shift when `kdefl > 0 ∧ kdefl % 10 = 0` (after every `10` steps without deflation),
then `its := its + 1` and `kdefl := kdefl + 1`. -/
def qrStep (n : ℕ) : (s : State R n) → s.lo + 3 ≤ s.hi → State R n
  | ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩, h =>
    let exc : Bool := decide (0 < kdefl ∧ kdefl % 10 = 0)
    let r := francisStep n lo hi ⟨h, hhi⟩ exc t q v
    ⟨r.1, r.2.1, r.2.2, lo, hi, hlo, hhi, its + 1, kdefl + 1, conv⟩

/-- The outer loop of `schur`, with fuel: a round is the inner loop (`inner` with fuel `n + 1`),
then `hi = 0` stops with `conv := true`, `its = maxIt` stops (the status `maxIter`), and
otherwise one `qrStep` on the window continues. The inner loop leaves with `hi = 0` or
`hi - lo ≥ 3`, so the last case is never taken; with the fuel `maxIt + 1` every run stops by one
of the first two. -/
def outer (n : ℕ) (tol : R) (maxIt : ℕ) : ℕ → State R n → State R n
  | 0, s => s
  | fuel + 1, s =>
    let s := inner n tol (n + 1) s
    if s.hi = 0 then { s with conv := true }
    else if s.its = maxIt then s
    else if h : s.lo + 3 ≤ s.hi then outer n tol maxIt fuel (qrStep n s h)
    else s

/-- The iteration limit of `schur`: `cfg.maxIter`, or `30 * n` for `cfg.maxIter = 0`. -/
def maxIters (n maxIter : ℕ) : ℕ := if maxIter = 0 then 30 * n else maxIter

/-- The QR iteration of `schur` from the flat upper Hessenberg `t` and `q` (`Hessenberg.reduce`):
`outer` with fuel `maxIt + 1` from the window `[0, n)`, `its = kdefl = 0` and a zero work
vector. -/
def iterate (n : ℕ) (tol : R) (maxIt : ℕ) (t q : R^[n * n]) : State R n :=
  outer n tol maxIt (maxIt + 1) ⟨t, q, 0, 0, n, Nat.zero_le _, le_refl _, 0, 0, false⟩

end Schur

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The real Schur form `A = Q T Qᵀ` by the Francis double-shift QR algorithm (Golub–Van Loan
Alg. 7.5.2; LAPACK `dhseqr`/`dlahqr`): `Hessenberg.reduce` gives the flat `T := H` and `Q`, then
`Schur.iterate` with `cfg.tol` and the limit `Schur.maxIters n cfg.maxIter` (`30 n` for
`cfg.maxIter = 0`). The status is `converged` when every block is finished and `maxIter`
otherwise; `iterations` is the number of QR steps.

First `hessenberg A` gives `Q` and `T := H`. Then, on an active window of rows and columns
`l, …, m` (initially all of them):

* **Deflation test.** A subdiagonal entry `t[i+1, i]` of the current iterate *deflates* when
  `t[i+1, i] = 0 ∨ |t[i+1, i]| ≤ cfg.tol * (|t[i, i]| + |t[i+1, i+1]|)`, with the current
  diagonal entries; it is then set to exactly `0`. Before every step the test is applied from
  the bottom `i = m - 1` upwards to `i = l`; at the first entry that deflates, the window becomes
  the rows and columns `i + 1, …, m` below it. With `cfg.tol ≤ 0` only exact zeros deflate at `ℝ`,
  where `A = Q T Qᵀ` stays exact; at `Float` the test is at least `machinePrec` relative.
* **Blocks.** A window of size `1` is a finished `1 × 1` block; a window of size `2` is finished
  by one rotation that splits it into two `1 × 1` blocks when its eigenvalues are real and
  otherwise standardizes it to `[[a, b], [c, a]]` with `b c < 0` (LAPACK `lanv2`); then `m`
  moves above the finished block and the window is reset.
* **QR step.** Otherwise one Francis double-shift step (the shifts are the eigenvalues of the
  trailing `2 × 2` block of the window, with an exceptional shift after every `10` steps without
  deflation) is chased through the window. Every step is an orthogonal similarity applied to the
  full rows and columns of `T` and accumulated into `Q`, and counts as one iteration.

The deflation test is `|t[i+1, i]| ≤ max (cfg.tol, machinePrec) · (|t[i, i]| + |t[i+1, i+1]|)`.
The real-eigenvalue test of the `2 × 2` blocks (`lanv2`) is `δ ≥ machinePrec · scale²`, `scale` the
largest entry of the block. -/
def schur (A : R^[I, I]) (cfg : SciLean.LinearAlgebra.Config R := {}) : Schur R I :=
  let a : R^[nI * nI] := A.reindex (J := Fin (nI * nI))
  let (h, q) := Hessenberg.reduce nI a (Hessenberg.identity nI) 0
  let s := Schur.iterate nI cfg.tol (Schur.maxIters nI cfg.maxIter) h q
  { q := s.q.reindex (J := I × I), t := s.t.reindex (J := I × I),
    status := if s.conv then .converged else .maxIter, iterations := s.its }

/-- The eigenvalues of `s.t` as `(re, im)`, read from its diagonal blocks (LAPACK `wr`, `wi`): a
`2 × 2` block with `t[i+1, i] ≠ 0` gives the conjugate pair adjacent, positive imaginary part
first; a `1 × 1` block `(t[i, i], 0)`. See `Schur.eigenvaluesFlat`. -/
def Schur.eigenvalues (s : Schur R I) : R^[I] × R^[I] :=
  let t : R^[nI * nI] := s.t.reindex (J := Fin (nI * nI))
  let r := Schur.eigenvaluesFlat nI t
  (r.1.reindex (J := I), r.2.reindex (J := I))

end SciLean.Impl.LinearAlgebra
