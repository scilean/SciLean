module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Basic
public import SciLeanReborn.LinearAlgebra.Impl.QR
public import SciLeanReborn.LinearAlgebra.Impl.Hessenberg
public import SciLeanReborn.LinearAlgebra.Impl.Scalar

/-!
# Singular value decomposition: the kernels of one-sided Jacobi

Design §5.1 and §8. One-sided Jacobi (Hestenes; Demmel, *Applied Numerical Linear Algebra*,
Alg. 5.11; LAPACK `dgesvj` without its preconditioning) on the flat row-major `W : R^[m * n]`
(`W = A` at the start) and `V : R^[n * n]` (`V = 1`), the entry `(r, c)` at `QR.flatIdx`. A sweep
rotates the column pairs `(i, j)`, `i < j`, of `W` and of `V` in the row-cyclic order
`(0, 1), (0, 2), …, (0, n - 1), (1, 2), …`, so that `W = A V` and `V` stays orthogonal.

Every event of a sweep is its own function, so that the `Theory` copy follows it formula by
formula:

* `SVD.colDots` is `(α, β, γ) = (‖wᵢ‖², ‖wⱼ‖², wᵢᵀ wⱼ)`, in one loop over the rows.
* `SVD.skip` is the stopping test of a pair, `γ = 0 ∨ |γ| ≤ tol √(α β)`.
* `SVD.rotation` is `(c, s)` of the Rutishauser rotation that makes `wᵢᵀ wⱼ` zero:
  `ζ = (β - α) / (2 γ)`, `t = sign ζ / (|ζ| + √(1 + ζ²))`, `c = 1 / √(1 + t²)`, `s = c t`.
* `SVD.rotateCols` applies it to the columns `i, j` of a flat matrix with any number of rows (to
  `W` with `m` rows and to `V` with `n` rows).
* `SVD.colNorms` is `σⱼ = √(Σ_r w[r, j]²)`, one loop per column.
* `SVD.order` is the stable descending sort of `σ` (`List.mergeSort`, which is stable), and
  `SVD.finish` permutes the columns of `W` and `V` by it and forms `U`: `u[r, k] = w[r, πk] / σ[πk]`,
  and `0` if `σ[πk] = 0`.
* `SVD.pair` is one pair (`colDots`, then `skip`, or `rotation` and two `rotateCols`),
  `SVD.sweep` is the row-cyclic loop over the pairs, and `SVD.iterate` is the sweep loop with
  fuel, `SVD.maxSweeps` the default fuel.

All loops are `for_all_fast` loops that allocate nothing in the inner loops. Scalars are compared
only through `req`, `rle`, `rlt` and `rabs`.

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so the loops index the flat
copy directly.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The public type `SciLeanReborn.LinearAlgebra.SVD`, declared in
`SciLeanReborn/LinearAlgebra/Basic.lean`. -/
abbrev SVD (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I J : Type) {nI nJ : ℕ}
    [IndexType I nI] [IndexType J nJ] := SciLeanReborn.LinearAlgebra.SVD R I J

namespace SVD

/-- The Gram entries `(α, β, γ) = (‖wᵢ‖², ‖wⱼ‖², wᵢᵀ wⱼ)` of the columns `i, j` of the flat
row-major `m × n` matrix `w`, accumulated over the rows `0, …, m - 1` in one loop. -/
def colDots (m n i j : ℕ) (hi : i < n) (hj : j < n) (w : R^[m * n]) : R × R × R := Id.run do
  let mut alpha : R := 0
  let mut beta : R := 0
  let mut gamma : R := 0
  for_all_fast hr : r in 0...m do
    have hr' : r < m := (Std.Rco.mem_iff.mp hr).2
    let x : R := w.get (QR.flatIdx m n r i hr' hi)
    let y : R := w.get (QR.flatIdx m n r j hr' hj)
    alpha := alpha + x * x
    beta := beta + y * y
    gamma := gamma + x * y
  return (alpha, beta, gamma)

/-- The stopping test of the pair `(i, j)` with `(α, β, γ) = colDots …`: `γ = 0` (an exact test)
or `|γ| ≤ tol √(α β)`, that is `|wᵢᵀ wⱼ| ≤ tol ‖wᵢ‖ ‖wⱼ‖`; with `tol ≤ 0` only an exactly
orthogonal pair (or a zero column) is skipped. -/
-- GAP(N18): the default `cfg.tol = 0` never stops at Float; the test should be
-- |γ| ≤ max cfg.tol (machinePrec · √nI) · √(α β) (LAPACK gesvj).
@[inline] def skip (tol α β γ : R) : Bool :=
  req γ 0 || rle (rabs γ) (tol * ROps.sqrt (α * β))

/-- The rotation `(c, s)` of the pair with `(α, β, γ)`, `γ ≠ 0` (Rutishauser; Demmel, Alg. 5.11):
`ζ = (β - α) / (2 γ)`, `t = sign ζ / (|ζ| + √(1 + ζ²))` with `sign 0 = 1`, `c = 1 / √(1 + t²)` and
`s = c t`. Then `t` is the root of smaller modulus of `t² + 2 ζ t - 1 = 0`, and at `ℝ` the columns
`c wᵢ - s wⱼ`, `s wᵢ + c wⱼ` are orthogonal (`rotateCols`). -/
def rotation (α β γ : R) : R × R :=
  let zeta : R := (β - α) / (2 * γ)
  let sgn : R := if rlt zeta 0 then -1 else 1
  let t : R := sgn / (rabs zeta + ROps.sqrt (1 + zeta * zeta))
  let c : R := 1 / ROps.sqrt (1 + t * t)
  (c, c * t)

/-- The rotation of the columns `i, j` of the flat row-major `m × n` matrix `a` (used for `W` with
`m` rows and for `V` with `n` rows): for every row `r < m`,
`(a[r, i], a[r, j]) ← (c a[r, i] - s a[r, j], s a[r, i] + c a[r, j])`. The other columns are
untouched. -/
def rotateCols (m n i j : ℕ) (hi : i < n) (hj : j < n) (c s : R) (a : R^[m * n]) :
    R^[m * n] := Id.run do
  let mut a := a
  for_all_fast hr : r in 0...m do
    have hr' : r < m := (Std.Rco.mem_iff.mp hr).2
    let x : R := a.get (QR.flatIdx m n r i hr' hi)
    let y : R := a.get (QR.flatIdx m n r j hr' hj)
    a := a.set (QR.flatIdx m n r i hr' hi) (c * x - s * y)
    a := a.set (QR.flatIdx m n r j hr' hj) (s * x + c * y)
  return a

/-- One column pair `(i, j)` of a sweep on `W` (`w`, `m × n`) and `V` (`v`, `n × n`): `colDots`;
if `skip` nothing changes. Otherwise `rotation`, `rotateCols` on `w` and then on `v`, and the flag
`rot` (some pair of the sweep was rotated) is set. -/
def pair (m n : ℕ) (tol : R) (i j : ℕ) (hi : i < n) (hj : j < n) (w : R^[m * n])
    (v : R^[n * n]) (rot : Bool) : R^[m * n] × R^[n * n] × Bool :=
  let (alpha, beta, gamma) := colDots m n i j hi hj w
  if skip tol alpha beta gamma then (w, v, rot)
  else
    let (c, s) := rotation alpha beta gamma
    let w := rotateCols m n i j hi hj c s w
    let v := rotateCols n n i j hi hj c s v
    (w, v, true)

/-- One sweep: the pairs `(i, j)`, `i < j`, in the row-cyclic order `(0, 1), (0, 2), …, (0, n-1),
(1, 2), …` (`i ∈ [0, n)`, `j ∈ [i + 1, n)`), each by `pair`, starting with `rot = false`. The
result is `(W, V, rot)`; `rot = false` says that no pair was rotated, so that every pair passes
`skip` at the returned `W`. -/
def sweep (m n : ℕ) (tol : R) (w : R^[m * n]) (v : R^[n * n]) :
    R^[m * n] × R^[n * n] × Bool := Id.run do
  let mut w := w
  let mut v := v
  let mut rot := false
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    for_all_fast hj : j in (i + 1)...n do
      have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
      let (w', v', rot') := pair m n tol i j hi' hj' w v rot
      w := w'
      v := v'
      rot := rot'
  return (w, v, rot)

/-- The sweep limit of `svd`: `cfg.maxIter`, or `30` for `cfg.maxIter = 0`. -/
def maxSweeps (maxIter : ℕ) : ℕ := if maxIter = 0 then 30 else maxIter

/-- The sweep loop, with fuel and the count `its` of the sweeps done: fuel `0` returns
`(w, v, its, false)`; otherwise one `sweep` is run and `its` grows by `1`, and the loop returns
`conv = true` if the sweep rotated nothing, and continues otherwise. From `its = 0` with the fuel
`maxSweeps cfg.maxIter` the count includes the final rotation-free sweep, and `conv = false`
(status `maxIter`) after `maxSweeps` sweeps that all rotated. -/
def iterate (m n : ℕ) (tol : R) :
    (fuel its : ℕ) → R^[m * n] → R^[n * n] → R^[m * n] × R^[n * n] × ℕ × Bool
  | 0, its, w, v => (w, v, its, false)
  | fuel + 1, its, w, v =>
    let (w, v, rot) := sweep m n tol w v
    if rot then iterate m n tol fuel (its + 1) w v else (w, v, its + 1, true)

/-- The column norms `σⱼ = √(Σ_r w[r, j]²)` of the flat row-major `m × n` matrix `w`, one loop per
column. -/
def colNorms (m n : ℕ) (w : R^[m * n]) : R^[n] := Id.run do
  let mut sigma : R^[n] := 0
  for_all_fast hj : j in 0...n do
    have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
    let mut acc : R := 0
    for_all_fast hr : r in 0...m do
      have hr' : r < m := (Std.Rco.mem_iff.mp hr).2
      let x : R := w.get (QR.flatIdx m n r j hr' hj')
      acc := acc + x * x
    sigma := sigma.set ⟨j, hj'⟩ (ROps.sqrt acc)
  return sigma

/-- The indices `0, …, n - 1` stably sorted by `σ` in nonincreasing order: `a` comes before `b`
when `σ[b] ≤ σ[a]`, and equal values keep their order (`List.mergeSort` is stable). -/
def order (n : ℕ) (sigma : R^[n]) : List (Fin n) :=
  (List.finRange n).mergeSort (fun a b => rle (sigma.get b) (sigma.get a))

theorem length_order (n : ℕ) (sigma : R^[n]) : (order n sigma).length = n := by
  simp [order, List.length_mergeSort]

/-- The `k`-th index `π k` of `order n sigma`. -/
def perm (n : ℕ) (sigma : R^[n]) (k : Fin n) : Fin n :=
  have h : k.1 < (order n sigma).length := by rw [length_order]; exact k.2
  (order n sigma)[k.1]

/-- The last step of `svd`, from the rotated `W` (`w`, `m × n`) and `V` (`v`, `n × n`): `σ = colNorms`,
then, with `π k` the `k`-th index of `order σ`, the sorted `σ'[k] = σ[π k]`, `V'[r, k] = V[r, π k]`
and `U'[r, k] = W[r, π k] / σ[π k]`, `0` for `σ[π k] = 0`. Returns `(U', σ', V')`. -/
def finish (m n : ℕ) (w : R^[m * n]) (v : R^[n * n]) : R^[m * n] × R^[n] × R^[n * n] := Id.run do
  let sigma : R^[n] := colNorms m n w
  let mut u : R^[m * n] := 0
  let mut sigma' : R^[n] := 0
  let mut v' : R^[n * n] := 0
  for_all_fast hk : k in 0...n do
    have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
    let j : Fin n := perm n sigma ⟨k, hk'⟩
    let sj : R := sigma.get j
    sigma' := sigma'.set ⟨k, hk'⟩ sj
    -- GAP(N18): the zero test σⱼ = 0 before uⱼ = wⱼ / σⱼ should be σⱼ ≤ machinePrec · σ₀.
    let zero : Bool := req sj 0
    for_all_fast hr : r in 0...m do
      have hr' : r < m := (Std.Rco.mem_iff.mp hr).2
      let x : R := w.get (QR.flatIdx m n r j.1 hr' j.2)
      u := u.set (QR.flatIdx m n r k hr' hk') (if zero then 0 else x / sj)
    for_all_fast hr : r in 0...n do
      have hr' : r < n := (Std.Rco.mem_iff.mp hr).2
      v' := v'.set (QR.flatIdx n n r k hr' hk') (v.get (QR.flatIdx n n r j.1 hr' j.2))
  return (u, sigma', v')

end SVD

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The singular value decomposition `A = U Σ Vᵀ` by one-sided Jacobi (see the module docstring):
`W := A` and `V := 1` in flat storage, `SVD.iterate` with `cfg.tol` and the sweep limit
`SVD.maxSweeps cfg.maxIter` (`30` for `cfg.maxIter = 0`), then `SVD.finish`. The status is
`converged` after a rotation-free sweep and `maxIter` otherwise; `iterations` is the number of
sweeps, the final rotation-free one included. -/
def svd (A : R^[I, J]) (cfg : SciLeanReborn.LinearAlgebra.Config R := {}) : SVD R I J :=
  let a : R^[nI * nJ] := A.reindex (J := Fin (nI * nJ))
  let (w, v, its, conv) :=
    SVD.iterate nI nJ cfg.tol (SVD.maxSweeps cfg.maxIter) 0 a (Hessenberg.identity nJ)
  let (u, sigma, v) := SVD.finish nI nJ w v
  { u := u.reindex (J := I × J), sigma := sigma.reindex (J := J), v := v.reindex (J := J × J),
    status := if conv then .converged else .maxIter, iterations := its }

end SciLeanReborn.Impl.LinearAlgebra
