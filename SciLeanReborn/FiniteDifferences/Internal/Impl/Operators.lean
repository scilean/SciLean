module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils

/-!
# Grid operators along the axes of `R^[n, m]`

A stencil along one axis of `u : R^[n, m]` is the 1D `Stencil.applyInPlace` on every line along
that axis. The per-node sums of `Internal/Impl/Stencils.lean` read the line `u : R^[n]` through
`getIn u`; here the line is a column or a row of the flat row-major copy of the grid, so the
sums are copies of those functions that read the line through a *reader* `get : ℤ → R` (the
in-range values, `0` outside `[0, n)`), with the same branches, loops and arithmetic order:
`readBy`, `interiorSumBy`, `ghostSumBy`, `windowSumBy` and `nodeSumBy`. With `get = getIn u`
they are the 1D functions (by unfolding), so every line is bitwise `Stencil.apply`. They are
`@[inline]`, so the reader (`colGet`, `rowGet`) is inlined at the call sites and the kernel loops
call no closure.

* `Stencil.applyAxisInPlace s axis bc h u dst`: `axis0InPlace` (the columns, line length `n`,
  node `i` of the column `j`) or `axis1InPlace` (the rows, line length `m`, node `j` of the row
  `i`). `reach`, `isOneSided`, the boundary counts `nl`, `nr`, the `boundaryWeights` of that line
  length and `h ^ derivative` are computed once per call.
* `Boundary.homogeneous`, `Stencil.toMatrix`, `Stencil.tridiagonal`: the operator as a dense matrix
  (`matEntry`: the node sum of the unit line `eⱼ`) and as band data, see below.
* `Stencil.applyAxisSumInPlace s bc hx hy u dst`: the axis-0 value with `hx` plus the axis-1 value
  with `hy`, each exactly the value written by `applyAxisInPlace` (`axis0Value`, `axis1Value`), in
  one write loop; at `Float` it is bitwise `applyAxis s 0 bc hx u + applyAxis s 1 bc hy u`.

The grid is flat row-major: the entry `(i, j)` of `R^[n, m]` is the entry `i * m + j` of
`u.reindex (J := Fin (n * m))` (`gridIdx`, the layout of `Impl.LinearAlgebra.QR.flatIdx`). Each
kernel is one flat loop over `p < n * m` with `i = p / m` and `j = p % m` that writes every entry
of `dst` once with a value that depends on `p` only, and never reads `dst`.

Cost `O(n m k)` plus the boundary weights (`oneSided` only). There is no buffer, closure or
boxed float inside the loops. As in the 1D `nodeSum`, the only allocation is the small range
object `0...k` of each inner `for_all_fast`, one per node sum. Measured at `Float` (512 × 512,
`secondCentral2`): `laplacian2D` takes ≈ 25 ms, twice the 1D `apply` on `512²` nodes
(≈ 12 ms), and a nested `i, j` loop is ≈ 4 % faster (24 ms). So the kernel keeps the flat loop,
which keeps the proof simple.

-- GAP(N11): product-index access `u[(i, j)]` is slow at run time, so the loops index the flat
copy directly.
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff

open NumLean SciLeanReborn.FinDiff

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Boundary

/-- The linear part of the affine boundary treatment: `dirichlet _ _` is `dirichlet 0 0`,
`neumann _ _` is `neumann 0 0`, `periodic` and `oneSided` stay. Its `apply` at `0` is `0`. -/
def homogeneous (bc : SciLeanReborn.FinDiff.Boundary R) : SciLeanReborn.FinDiff.Boundary R :=
  match bc with
  | .dirichlet _ _ => .dirichlet 0 0
  | .neumann _ _ => .neumann 0 0
  | .periodic => .periodic
  | .oneSided => .oneSided

end Boundary

namespace Stencil

/-- The value of the line read by `get` (the in-range values, `0` outside `[0, n)`) at the
integer index `idx`, with the ghost values of `bc` (spacing `h`): `read` with `get` in place of
`getIn u`. -/
@[inline] def readBy (bc : Boundary R) (h : R) (n : ℕ) (get : ℤ → R) (idx : ℤ) : R :=
  if n = 0 then 0
  else if 0 ≤ idx ∧ idx < n then get idx
  else
    match bc with
    | .periodic => get (idx % (n : ℤ))
    | .dirichlet left right =>
      if idx < 0 then left + ((-idx - 1).toNat : R) * (left - get 0)
      else right + ((idx - n).toNat : R) * (right - get ((n : ℤ) - 1))
    | .neumann left right =>
      if idx < 0 then
        get (min (-idx) ((n : ℤ) - 1)) - 2 * ((-idx).toNat : R) * h * left
      else
        get (max 0 (2 * (n : ℤ) - 2 - idx)) + 2 * ((idx - n + 1).toNat : R) * h * right
    | .oneSided => get (max 0 (min idx ((n : ℤ) - 1)))

/-- The weighted sum `∑ⱼ wⱼ u_{i + oⱼ}` of an interior node of the line of length `n` read by
`get`: `interiorSum` with `get` in place of `getIn u`. -/
@[inline] def interiorSumBy {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (_n : ℕ)
    (get : ℤ → R) (i : ℕ) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hj : j in 0...k do
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    acc := acc + s.weights.get ⟨j, hj'⟩ * get ((i : ℤ) + s.offsets[j]'hj')
  return acc

/-- The weighted sum of a boundary node of the line of length `n` read by `get`, with the ghost
values of `bc`: `ghostSum` with `readBy` in place of `read`. -/
@[inline] def ghostSumBy {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (n : ℕ) (get : ℤ → R) (i : ℕ) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hj : j in 0...k do
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    acc := acc + s.weights.get ⟨j, hj'⟩ * readBy bc h n get ((i : ℤ) + s.offsets[j]'hj')
  return acc

/-- The sum over the window of the row `r` of the boundary table `W` (`w` weights per row) of
the window starting at the node `a` of the line read by `get`: `windowSum` with `get` in place
of `getIn u`. -/
@[inline] def windowSumBy {N : ℕ} (W : R^[N]) (w r a : ℕ) (get : ℤ → R) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hj : j in 0...w do
    acc := acc + tableGet W (r * w + j) * get ((a + j : ℕ) : ℤ)
  return acc

/-- The weighted sum of the node `i` of the line of length `n` read by `get` (before the division
by `h ^ derivative`): `nodeSum` with `get` in place of `getIn u`, so
`nodeSum s bc h u lr os nl nr W i = nodeSumBy s bc h n (getIn u) lr os nl nr W i`. -/
@[inline] def nodeSumBy {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (n : ℕ) (get : ℤ → R) (lr : ℕ × ℕ) (isOneSided : Bool) (nl nr : ℕ)
    (W : R^[(nl + nr) * windowWidth s n]) (i : ℕ) : R :=
  if lr.1 ≤ i && i + lr.2 < n then interiorSumBy s n get i
  else if isOneSided then
    if i < lr.1 then windowSumBy W (windowWidth s n) i 0 get
    else windowSumBy W (windowWidth s n) (nl + (i + nr - n)) (n - windowWidth s n) get
  else ghostSumBy s bc h n get i

/-- The flat row-major index `i * m + j` of the entry `(i, j)` of `R^[n, m]`: the layout of
`u.reindex (J := Fin (n * m))` (as `Impl.LinearAlgebra.QR.flatIdx`). -/
@[inline] def gridIdx (n m i j : ℕ) (hi : i < n) (hj : j < m) : Fin (n * m) :=
  ⟨i * m + j, calc
    i * m + j < i * m + m := Nat.add_lt_add_left hj _
    _ = (i + 1) * m := by rw [Nat.succ_mul]
    _ ≤ n * m := Nat.mul_le_mul_right m hi⟩

/-- The reader of the column `j` of the flat grid `uf`: `uf[idx * m + j]` for `idx ∈ [0, n)`,
`0` outside. -/
@[inline] def colGet {n m : ℕ} (uf : R^[n * m]) (j : ℕ) (hj : j < m) (idx : ℤ) : R :=
  if h : 0 ≤ idx ∧ idx < n then uf.get (gridIdx n m idx.toNat j (by omega) hj) else 0

/-- The reader of the row `i` of the flat grid `uf`: `uf[i * m + idx]` for `idx ∈ [0, m)`, `0`
outside. -/
@[inline] def rowGet {n m : ℕ} (uf : R^[n * m]) (i : ℕ) (hi : i < n) (idx : ℤ) : R :=
  if h : 0 ≤ idx ∧ idx < m then uf.get (gridIdx n m i idx.toNat hi (by omega)) else 0

/-- The row `p / m < n` of the flat index `p < n * m`. -/
theorem div_lt_of_lt_mul {n m p : ℕ} (hp : p < n * m) : p / m < n :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)

/-- The column `p % m < m` of the flat index `p < n * m`. -/
theorem mod_lt_of_lt_mul {n m p : ℕ} (hp : p < n * m) : p % m < m :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simp [h] at hp)

/-- The value of the stencil along the axis `0` at the entry `(i, j)` of the flat grid `uf`:
the node `i` of the column `j`, `nodeSumBy … / hm`. -/
@[inline] def axis0Value {k n m : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R)
    (h : R) (uf : R^[n * m]) (lr : ℕ × ℕ) (os : Bool) (nl nr : ℕ)
    (W : R^[(nl + nr) * windowWidth s n]) (hm : R) (i j : ℕ) (hj : j < m) : R :=
  nodeSumBy s bc h n (colGet uf j hj) lr os nl nr W i / hm

/-- The value of the stencil along the axis `1` at the entry `(i, j)` of the flat grid `uf`:
the node `j` of the row `i`, `nodeSumBy … / hm`. -/
@[inline] def axis1Value {k n m : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R)
    (h : R) (uf : R^[n * m]) (lr : ℕ × ℕ) (os : Bool) (nl nr : ℕ)
    (W : R^[(nl + nr) * windowWidth s m]) (hm : R) (i j : ℕ) (hi : i < n) : R :=
  nodeSumBy s bc h m (rowGet uf i hi) lr os nl nr W j / hm

/-- The stencil along the axis `0` (the columns, line length `n`) of `u : R^[n, m]`, written
into `dst`: one flat loop over `p < n * m` that writes `axis0Value` at `(p / m, p % m)`. -/
def axis0InPlace {k n m : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (u : R^[n, m]) (dst : R^[n, m]) : R^[n, m] :=
  let uf : R^[n * m] := u.reindex (J := Fin (n * m))
  let lr : ℕ × ℕ := reach s.offsets
  let os : Bool := isOneSided bc
  let nl : ℕ := if os then min n lr.1 else 0
  let nr : ℕ := if os then min (n - nl) lr.2 else 0
  let W : R^[(nl + nr) * windowWidth s n] := boundaryWeights s n nl nr
  let hm : R := h ^ s.derivative
  let df : R^[n * m] := Id.run do
    let mut df : R^[n * m] := dst.reindex (J := Fin (n * m))
    for_all_fast hp : p in 0...(n * m) do
      have hp' : p < n * m := (Std.Rco.mem_iff.mp hp).2
      df := df.set ⟨p, hp'⟩
        (axis0Value s bc h uf lr os nl nr W hm (p / m) (p % m) (mod_lt_of_lt_mul hp'))
    return df
  df.reindex (J := Fin n × Fin m)

/-- The stencil along the axis `1` (the rows, line length `m`) of `u : R^[n, m]`, written into
`dst`: one flat loop over `p < n * m` that writes `axis1Value` at `(p / m, p % m)`. -/
def axis1InPlace {k n m : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (u : R^[n, m]) (dst : R^[n, m]) : R^[n, m] :=
  let uf : R^[n * m] := u.reindex (J := Fin (n * m))
  let lr : ℕ × ℕ := reach s.offsets
  let os : Bool := isOneSided bc
  let nl : ℕ := if os then min m lr.1 else 0
  let nr : ℕ := if os then min (m - nl) lr.2 else 0
  let W : R^[(nl + nr) * windowWidth s m] := boundaryWeights s m nl nr
  let hm : R := h ^ s.derivative
  let df : R^[n * m] := Id.run do
    let mut df : R^[n * m] := dst.reindex (J := Fin (n * m))
    for_all_fast hp : p in 0...(n * m) do
      have hp' : p < n * m := (Std.Rco.mem_iff.mp hp).2
      df := df.set ⟨p, hp'⟩
        (axis1Value s bc h uf lr os nl nr W hm (p / m) (p % m) (div_lt_of_lt_mul hp'))
    return df
  df.reindex (J := Fin n × Fin m)

/-- The stencil along the axis `axis` of `u : R^[n, m]`, written into `dst`: `axis0InPlace`
(`axis = 0`) or `axis1InPlace`. Every line along the axis is bitwise `Stencil.applyInPlace`. -/
def applyAxisInPlace {k n m : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (axis : Fin 2)
    (bc : Boundary R) (h : R) (u : R^[n, m]) (dst : R^[n, m]) : R^[n, m] :=
  if axis = 0 then axis0InPlace s bc h u dst else axis1InPlace s bc h u dst

/-- The stencil along the axis `0` with the spacing `hx` plus the stencil along the axis `1` with
the spacing `hy` of `u : R^[n, m]`, written into `dst`: one flat loop over `p < n * m` that
writes `axis0Value … + axis1Value …` at `(p / m, p % m)`, each term the value that
`applyAxisInPlace` writes. -/
def applyAxisSumInPlace {k n m : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R)
    (hx hy : R) (u : R^[n, m]) (dst : R^[n, m]) : R^[n, m] :=
  let uf : R^[n * m] := u.reindex (J := Fin (n * m))
  let lr : ℕ × ℕ := reach s.offsets
  let os : Bool := isOneSided bc
  let nl0 : ℕ := if os then min n lr.1 else 0
  let nr0 : ℕ := if os then min (n - nl0) lr.2 else 0
  let W0 : R^[(nl0 + nr0) * windowWidth s n] := boundaryWeights s n nl0 nr0
  let nl1 : ℕ := if os then min m lr.1 else 0
  let nr1 : ℕ := if os then min (m - nl1) lr.2 else 0
  let W1 : R^[(nl1 + nr1) * windowWidth s m] := boundaryWeights s m nl1 nr1
  let hmx : R := hx ^ s.derivative
  let hmy : R := hy ^ s.derivative
  let df : R^[n * m] := Id.run do
    let mut df : R^[n * m] := dst.reindex (J := Fin (n * m))
    for_all_fast hp : p in 0...(n * m) do
      have hp' : p < n * m := (Std.Rco.mem_iff.mp hp).2
      df := df.set ⟨p, hp'⟩
        (axis0Value s bc hx uf lr os nl0 nr0 W0 hmx (p / m) (p % m) (mod_lt_of_lt_mul hp') +
          axis1Value s bc hy uf lr os nl1 nr1 W1 hmy (p / m) (p % m) (div_lt_of_lt_mul hp'))
    return df
  df.reindex (J := Fin n × Fin m)

/-- The unit reader of the column `j`: the line `eⱼ` read at the integer index `idx` (`1` at `j`,
`0` elsewhere, also outside `[0, n)`). -/
@[inline] def unitGet (j : ℕ) (idx : ℤ) : R := if idx = (j : ℤ) then 1 else 0

/-- The entry `(i, j)` of the matrix of the stencil with the boundary `bc` (already homogeneous):
the node `i` of the line `eⱼ`, `nodeSumBy … (unitGet j) / hm`, that is the entry `i` of
`apply s bc h eⱼ` without forming `eⱼ`. -/
@[inline] def matEntry {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (lr : ℕ × ℕ) (os : Bool) (nl nr : ℕ) (W : R^[(nl + nr) * windowWidth s n]) (hm : R)
    (i j : ℕ) : R :=
  nodeSumBy s bc h n (unitGet j) lr os nl nr W i / hm

/-- The dense matrix of the stencil `s` with the boundary treatment `bc` on `n` nodes, the linear
part of the affine `apply` (`apply s bc h u = toMatrix s bc h n *ᵥ u + apply s bc h 0`): the
entry `(i, j)` is `matEntry` with the homogeneous boundary `Boundary.homogeneous bc`. `reach`, the
boundary counts, the `boundaryWeights` and `h ^ derivative` are computed once; one loop over the
flat index `p = i * n + j` writes every entry once. Cost `O(n² k)`. -/
def toMatrix {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (bc : Boundary R) (h : R) (n : ℕ) :
    R^[n, n] :=
  letI : Inhabited R := ⟨0⟩
  let bc : Boundary R := Boundary.homogeneous bc
  let lr : ℕ × ℕ := reach s.offsets
  let os : Bool := isOneSided bc
  let nl : ℕ := if os then min n lr.1 else 0
  let nr : ℕ := if os then min (n - nl) lr.2 else 0
  let W : R^[(nl + nr) * windowWidth s n] := boundaryWeights s n nl nr
  let hm : R := h ^ s.derivative
  let df : R^[n * n] := Id.run do
    let mut df : R^[n * n] := 0
    for_all_fast hp : p in 0...(n * n) do
      have hp' : p < n * n := (Std.Rco.mem_iff.mp hp).2
      df := df.set ⟨p, hp'⟩ (matEntry s bc h lr os nl nr W hm (p / n) (p % n))
    return df
  df.reindex (J := Fin n × Fin n)

/-- The sum `∑_{oₗ = o} wₗ` of the weights of the three-point stencil `s` at the offset `o`,
added in the order `l = 0, 1, 2` (repeated offsets add up). -/
def offsetWeight (s : SciLeanReborn.FinDiff.Stencil R 3) (o : ℤ) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hl : l in 0...(3 : ℕ) do
    have hl' : l < 3 := (Std.Rco.mem_iff.mp hl).2
    if s.offsets[l]'hl' = o then
      acc := acc + s.weights.get ⟨l, hl'⟩
  return acc

/-- The band data `(lower, diag, upper)` of the three-point stencil `s` with the boundary `bc`
on `n` nodes, without forming the matrix; cost `O(n k)`.

* `periodic`: every row has `(offsetWeight s (-1), offsetWeight s 0, offsetWeight s 1) / h ^ m`,
  the cyclic format;
* other `bc`: the entries `(i, i - 1)`, `(i, i)`, `(i, i + 1)` of `toMatrix` (the same `matEntry`
  with the unit reader of that column), `lower[0] = 0` and `upper[n - 1] = 0`. -/
def tridiagonal (s : SciLeanReborn.FinDiff.Stencil R 3) (bc : Boundary R) (h : R) (n : ℕ) :
    R^[n] × R^[n] × R^[n] :=
  letI : Inhabited R := ⟨0⟩
  let hm : R := h ^ s.derivative
  match bc with
  | .periodic =>
    let lo : R := offsetWeight s (-1) / hm
    let di : R := offsetWeight s 0 / hm
    let up : R := offsetWeight s 1 / hm
    (Tensor.ofFn fun _ : Fin n => lo, Tensor.ofFn fun _ : Fin n => di,
      Tensor.ofFn fun _ : Fin n => up)
  | _ =>
    let bc : Boundary R := Boundary.homogeneous bc
    let lr : ℕ × ℕ := reach s.offsets
    let os : Bool := isOneSided bc
    let nl : ℕ := if os then min n lr.1 else 0
    let nr : ℕ := if os then min (n - nl) lr.2 else 0
    let W : R^[(nl + nr) * windowWidth s n] := boundaryWeights s n nl nr
    (Tensor.ofFn fun i : Fin n =>
        if i.1 = 0 then 0 else matEntry s bc h lr os nl nr W hm i.1 (i.1 - 1),
      Tensor.ofFn fun i : Fin n => matEntry s bc h lr os nl nr W hm i.1 i.1,
      Tensor.ofFn fun i : Fin n =>
        if i.1 + 1 = n then 0 else matEntry s bc h lr os nl nr W hm i.1 (i.1 + 1))

end Stencil

end SciLeanReborn.Impl.FinDiff
