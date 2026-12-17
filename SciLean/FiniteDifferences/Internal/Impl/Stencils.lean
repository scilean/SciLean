/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types

/-!
# Fornberg's recursion and the uniform stencils

The weights of the `m`-th derivative at `x₀` on the nodes `x₀, …, x_{k-1}` by the recursion of
B. Fornberg, *Generation of finite difference formulas on arbitrarily spaced grids*, Math.
Comp. 51 (1988) 699–706; the in-place form is that of B. Fornberg, *Calculation of weights in
finite difference formulas*, SIAM Review 40 (1998) 685–691. Unchecked: written from memory of the
papers, and tested against Fornberg's tables and the Vandermonde solve
(`SciLeanTests/FiniteDifferences.lean`).

One table `C[j][d]` of `k (m + 1)` entries (flat, row `j`, column `d`, allocated once) holds the
weight of the node `j` for the `d`-th derivative on the nodes added so far. Adding the node `i`
(with `c1` the previous product `∏_{l<i-1} (x_{i-1} - x_l)`, `c2 = ∏_{l<i} (xᵢ - x_l)`,
`c4 = xᵢ - x₀` and `c5` the previous `c4`) is

* the new row `C[i][d] = c1 (d C[i-1][d-1] - c5 C[i-1][d]) / c2` from the old row `i - 1`
  (`newRow`),
* then the old rows `C[j][d] = (c4 C[j][d] - d C[j][d-1]) / (xᵢ - xⱼ)`, `j < i` (`oldRow`),

each for `d` from `min i m` down to `0` (so that `C[·][d-1]` is still the old value). The weights
are the column `m` of the final table: cost `O(k² m)`, no allocation in the loops. There are no
zero tests: repeated nodes divide by zero (at `Float`, `inf` or `nan`).

* `fornberg`: the weights, `0` for `m ≥ k`.
* `Stencil.uniform`: the stencil on integer offsets.
* `Stencil.applyAt`: a stencil applied to a function at a point.
* `Stencil.read`: the value of grid data at an integer index, with the ghost values of a
  `Boundary`; `Stencil.applyInPlace`: a stencil applied to grid data with a `Boundary`.

Grid data. A node `i` of `u : R^[n]` is *interior* for a stencil of offsets `oⱼ` exactly when
`i + oⱼ ∈ [0, n)` for all `j`, i.e. `L ≤ i` and `i + Rr < n` with `L = max (0, -min oⱼ)` and
`Rr = max (0, max oⱼ)` (`reach`). An interior node is the plain weighted sum for every `Boundary`.
A boundary node reads the ghost values of `read` (`periodic`, `dirichlet`, `neumann`), or for
`oneSided` uses the Fornberg weights of the window of the nearest
`w = min (max k (order + derivative)) n` (`windowWidth`) nodes inside the grid, so that the
boundary rows keep the formal order `order` (a centred stencil gets one node more than `k` when
`order + derivative > k`): the nodes `0 … w - 1` if some `i + oⱼ < 0`, otherwise `n - w … n - 1`,
weights for the `derivative`-th derivative at the node `i` (`boundaryWeights`, one `fornberg` call
per boundary node, before the interior loop). For `oneSided` with
`n < max k (order + derivative)` the stencil does not fit: the window is the whole grid
(`w = n` nodes), so the result is the derivative of the interpolation polynomial of all `n` nodes
(`0` if `n ≤ derivative`); no index is out of range.
-/

@[expose] public section

namespace SciLean.Impl.FinDiff

open NumLean SciLean.FinDiff

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The flat index `j (m + 1) + d` of the entry `(j, d)` of the `k × (m + 1)` table. -/
@[inline] def tableIdx (k m j d : ℕ) (hj : j < k) (hd : d ≤ m) : Fin (k * (m + 1)) :=
  ⟨j * (m + 1) + d, calc
    j * (m + 1) + d < j * (m + 1) + (m + 1) := Nat.add_lt_add_left (by omega) _
    _ = (j + 1) * (m + 1) := by rw [Nat.succ_mul]
    _ ≤ k * (m + 1) := Nat.mul_le_mul_right (m + 1) hj⟩

/-- The product `∏_{l<i} (xᵢ - x_l)` (`c2` of the recursion). -/
def prodDiff {k : ℕ} (nodes : R^[k]) (i : ℕ) (hi : i < k) : R := Id.run do
  let xi : R := nodes.get ⟨i, hi⟩
  let mut p : R := 1
  for_all_fast hl : l in 0...i do
    have hl' : l < k := lt_trans (Std.Rco.mem_iff.mp hl).2 hi
    p := p * (xi - nodes.get ⟨l, hl'⟩)
  return p

/-- The new row `i ≥ 1` of the table `C` from the old row `i - 1`:
`C[i][d] = c1 (d C[i-1][d-1] - c5 C[i-1][d]) / c2` for `d` from `min i m` down to `0`. -/
def newRow {k : ℕ} (m i : ℕ) (hi : i < k) (c1 c2 c5 : R) (C : R^[k * (m + 1)]) :
    R^[k * (m + 1)] := Id.run do
  let mut C := C
  let mn : ℕ := min i m
  for_all_fast hr : r in 0...(mn + 1) do
    have hr' : r < mn + 1 := (Std.Rco.mem_iff.mp hr).2
    let d : ℕ := mn - r
    have hd : d ≤ m := by omega
    let prev : R := C.get (tableIdx k m (i - 1) d (by omega) hd)
    let low : R :=
      if h : 0 < d then (d : R) * C.get (tableIdx k m (i - 1) (d - 1) (by omega) (by omega))
      else 0
    C := C.set (tableIdx k m i d hi hd) (c1 * (low - c5 * prev) / c2)
  return C

/-- The old row `j` of the table `C` after the node `i` is added:
`C[j][d] = (c4 C[j][d] - d C[j][d-1]) / c3` for `d` from `min i m` down to `0`, where `c4 = xᵢ - x₀`
and `c3 = xᵢ - xⱼ`. -/
def oldRow {k : ℕ} (m i j : ℕ) (hj : j < k) (c4 c3 : R) (C : R^[k * (m + 1)]) :
    R^[k * (m + 1)] := Id.run do
  let mut C := C
  let mn : ℕ := min i m
  for_all_fast hr : r in 0...(mn + 1) do
    have hr' : r < mn + 1 := (Std.Rco.mem_iff.mp hr).2
    let d : ℕ := mn - r
    have hd : d ≤ m := by omega
    let cur : R := C.get (tableIdx k m j d hj hd)
    let low : R :=
      if h : 0 < d then (d : R) * C.get (tableIdx k m j (d - 1) hj (by omega)) else 0
    C := C.set (tableIdx k m j d hj hd) ((c4 * cur - low) / c3)
  return C

/-- Adding the node `i ≥ 1` to the table `C`: `c1` is the previous product and `c5` the previous
`c4`. Returns the new table, the new `c1` (that is `c2 = ∏_{l<i} (xᵢ - x_l)`) and the new `c4`
(that is `xᵢ - x₀`). -/
def nodeStep {k : ℕ} (nodes : R^[k]) (x₀ : R) (m i : ℕ) (hi : i < k) (C : R^[k * (m + 1)])
    (c1 c5 : R) : R^[k * (m + 1)] × R × R :=
  let xi : R := nodes.get ⟨i, hi⟩
  let c2 : R := prodDiff nodes i hi
  let c4 : R := xi - x₀
  let C : R^[k * (m + 1)] := newRow m i hi c1 c2 c5 C
  let C : R^[k * (m + 1)] := Id.run do
    let mut C := C
    for_all_fast hj : j in 0...i do
      have hj' : j < k := lt_trans (Std.Rco.mem_iff.mp hj).2 hi
      C := oldRow m i j hj' c4 (xi - nodes.get ⟨j, hj'⟩) C
    return C
  (C, c2, c4)

/-- The table `C` of the weights after all `k` nodes are added. It starts with `C[0][0] = 1` and
all other entries `0`, `c1 = 1` and `c4 = nodes[0] - x₀`; the nodes `1, …, k - 1` are then added
by `nodeStep`. For `k = 0` the table is empty (`0`). -/
def table {k : ℕ} (nodes : R^[k]) (x₀ : R) (m : ℕ) : R^[k * (m + 1)] :=
  letI : Inhabited R := ⟨0⟩
  if h : 0 < k then Id.run do
    let mut C : R^[k * (m + 1)] := (0 : R^[k * (m + 1)])
    C := C.set (tableIdx k m 0 0 h (Nat.zero_le m)) 1
    let mut c1 : R := 1
    let mut c4 : R := nodes.get ⟨0, h⟩ - x₀
    for_all_fast hi : i in 1...k do
      have hi' : i < k := (Std.Rco.mem_iff.mp hi).2
      let (C', c1', c4') := nodeStep nodes x₀ m i hi' C c1 c4
      C := C'
      c1 := c1'
      c4 := c4'
    return C
  else 0

/-- The weights of the `m`-th derivative at `x₀` on the `nodes` (Fornberg's recursion, `O(k² m)`),
the column `m` of `table`; `0` for `m ≥ k`. Repeated nodes divide by zero. -/
def fornberg {k : ℕ} (nodes : R^[k]) (x₀ : R) (m : ℕ) : R^[k] :=
  letI : Inhabited R := ⟨0⟩
  if k ≤ m then 0
  else
    let C : R^[k * (m + 1)] := table nodes x₀ m
    Tensor.ofFn fun j : Fin k => C.get (tableIdx k m j.1 m j.2 (Nat.le_refl m))

namespace Stencil

/-- The stencil of the `m`-th derivative on the integer `offsets`: the weights are `fornberg` on
the nodes `oⱼ` at `0`, the order `k - m` (one more for symmetric offsets and odd `k - m`). -/
def uniform {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) : SciLean.FinDiff.Stencil R k :=
  letI : Inhabited R := ⟨0⟩
  let s : SciLean.FinDiff.Stencil R k :=
    { offsets := offsets
      weights := fornberg (Tensor.ofFn fun j : Fin k => ((offsets[j] : ℤ) : R)) 0 m
      derivative := m
      order := k - m }
  { s with order := if s.isSymmetric && (k - m) % 2 == 1 then k - m + 1 else k - m }

/-- `(∑ⱼ wⱼ f (x + oⱼ h)) / h ^ derivative`, one loop. -/
def applyAt {k : ℕ} (s : SciLean.FinDiff.Stencil R k) (f : R → R) (x h : R) : R :=
  let acc : R := Id.run do
    let mut acc : R := 0
    for_all_fast hj : j in 0...k do
      have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
      acc := acc + s.weights.get ⟨j, hj'⟩ * f (x + ((s.offsets[j]'hj' : ℤ) : R) * h)
    return acc
  acc / h ^ s.derivative

/-- `u[idx]` for an integer index in `[0, n)`, and `0` outside (total; only used for indices
known to be in range). -/
def getIn {n : ℕ} (u : R^[n]) (idx : ℤ) : R :=
  if h : 0 ≤ idx ∧ idx < n then u.get ⟨idx.toNat, by omega⟩ else 0

/-- The value of the grid data `u : R^[n]` at the integer index `idx`, with the ghost values of
the boundary treatment `bc` (spacing `h`) outside `[0, n)`; `0` for `n = 0`.

* in range: `u[idx]`;
* `periodic`: `u[idx mod n]` (the non-negative remainder);
* `dirichlet left right`: `u₋ⱼ = left + (j - 1)(left - u₀)` and
  `uₙ₋₁₊ⱼ = right + (j - 1)(right - uₙ₋₁)`, `j ≥ 1` (so `u₋₁ = left`, `uₙ = right`);
* `neumann left right`: `u₋ⱼ = u_j - 2 j h left` and `uₙ₋₁₊ⱼ = u_{n-1-j} + 2 j h right`; where
  the mirrored index `j` resp. `n - 1 - j` is outside `[0, n)` (a stencil wider than the grid)
  it is clamped to the nearest node `n - 1` resp. `0`;
* `oneSided`: there are no ghost values; `read` returns the nearest node (the index clamped to
  `[0, n - 1]`), which `applyInPlace` never uses. -/
def read {n : ℕ} (bc : Boundary R) (h : R) (u : R^[n]) (idx : ℤ) : R :=
  if n = 0 then 0
  else if 0 ≤ idx ∧ idx < n then getIn u idx
  else
    match bc with
    | .periodic => getIn u (idx % (n : ℤ))
    | .dirichlet left right =>
      if idx < 0 then left + ((-idx - 1).toNat : R) * (left - getIn u 0)
      else right + ((idx - n).toNat : R) * (right - getIn u ((n : ℤ) - 1))
    | .neumann left right =>
      if idx < 0 then
        getIn u (min (-idx) ((n : ℤ) - 1)) - 2 * ((-idx).toNat : R) * h * left
      else
        getIn u (max 0 (2 * (n : ℤ) - 2 - idx)) + 2 * ((idx - n + 1).toNat : R) * h * right
    | .oneSided => getIn u (max 0 (min idx ((n : ℤ) - 1)))

/-- The reach of the offsets: `(max (0, -min oⱼ), max (0, max oⱼ))`, the widths of the two
boundary layers of nodes. -/
def reach {k : ℕ} (offsets : Vector ℤ k) : ℕ × ℕ := Id.run do
  let mut l : ℕ := 0
  let mut r : ℕ := 0
  for_all_fast hj : j in 0...k do
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    let o : ℤ := offsets[j]'hj'
    l := max l (-o).toNat
    r := max r o.toNat
  return (l, r)

/-- The width of the window of the `oneSided` boundary nodes: the nearest
`max k (order + derivative)` nodes, so that the formal order `order` is kept (`order + derivative`
is `k` for the one-sided and non-symmetric stencils and `k + 1` for a centred one with odd
`k - derivative`), at most the whole grid. -/
def windowWidth {k : ℕ} (s : SciLean.FinDiff.Stencil R k) (n : ℕ) : ℕ :=
  min (max k (s.order + s.derivative)) n

/-- The Fornberg weights of the `oneSided` boundary nodes, a flat table of `nl + nr` rows of
`w = windowWidth s n` weights: row `r < nl` is the node `r` with the window `0 … w - 1`, row
`nl + q` the node `n - nr + q` with the window `n - w … n - 1`; the row of the node `i` is the
weights of the `s.derivative`-th derivative at the position of `i` in the window on the window
nodes. -/
def boundaryWeights {k : ℕ} (s : SciLean.FinDiff.Stencil R k) (n nl nr : ℕ) :
    R^[(nl + nr) * windowWidth s n] :=
  letI : Inhabited R := ⟨0⟩
  Id.run do
    let w : ℕ := windowWidth s n
    let mut W : R^[(nl + nr) * w] := 0
    for_all_fast hr : r in 0...(nl + nr) do
      have hr' : r < nl + nr := (Std.Rco.mem_iff.mp hr).2
      let i : ℕ := if r < nl then r else n - nr + (r - nl)
      let a : ℕ := if r < nl then 0 else n - w
      let wts : R^[w] :=
        fornberg (Tensor.ofFn fun j : Fin w => (j.1 : R)) (((i : ℤ) - (a : ℤ) : ℤ) : R) s.derivative
      for_all_fast hj : j in 0...w do
        have hj' : j < w := (Std.Rco.mem_iff.mp hj).2
        W := W.set ⟨r * w + j, calc
          r * w + j < r * w + w := Nat.add_lt_add_left hj' _
          _ = (r + 1) * w := by rw [Nat.succ_mul]
          _ ≤ (nl + nr) * w := Nat.mul_le_mul_right w hr'⟩ (wts.get ⟨j, hj'⟩)
    return W

/-- The entry `idx` of a flat table, `0` outside. -/
def tableGet {N : ℕ} (W : R^[N]) (idx : ℕ) : R :=
  if h : idx < N then W.get ⟨idx, h⟩ else 0

/-- The weighted sum `∑ⱼ wⱼ u_{i + oⱼ}` of an interior node: `u` is read directly. -/
def interiorSum {k n : ℕ} (s : SciLean.FinDiff.Stencil R k) (u : R^[n]) (i : ℕ) : R :=
  Id.run do
    let mut acc : R := 0
    for_all_fast hj : j in 0...k do
      have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
      acc := acc + s.weights.get ⟨j, hj'⟩ * getIn u ((i : ℤ) + s.offsets[j]'hj')
    return acc

/-- The weighted sum `∑ⱼ wⱼ u_{i + oⱼ}` of a boundary node with the ghost values of `bc`. -/
def ghostSum {k n : ℕ} (s : SciLean.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (u : R^[n]) (i : ℕ) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hj : j in 0...k do
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    acc := acc + s.weights.get ⟨j, hj'⟩ * read bc h u ((i : ℤ) + s.offsets[j]'hj')
  return acc

/-- The sum over the window of the row `r` of the boundary table `W` (`w` weights per row) of
the window starting at the node `a`: `∑ⱼ W[r, j] u_{a + j}`. -/
def windowSum {n N : ℕ} (W : R^[N]) (w r a : ℕ) (u : R^[n]) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hj : j in 0...w do
    acc := acc + tableGet W (r * w + j) * getIn u ((a + j : ℕ) : ℤ)
  return acc

/-- Whether the boundary treatment is `oneSided`. -/
def isOneSided (bc : Boundary R) : Bool :=
  match bc with
  | .oneSided => true
  | _ => false

/-- The weighted sum of the node `i` (before the division by `h ^ derivative`): `lr = reach
s.offsets`, `nl`, `nr` the numbers of left and right boundary nodes of `oneSided` (`0` otherwise)
and `W` the table of `boundaryWeights`.

* interior node (`lr.1 ≤ i` and `i + lr.2 < n`): `interiorSum`, for every `bc`;
* other node, `oneSided`: `windowSum` with the row of the node in `W` (`i < lr.1`: window `0 …`,
  row `i`; otherwise window `n - w …`, row `nl + (i - (n - nr))`);
* other node, other `bc`: `ghostSum` with the values of `read`. -/
def nodeSum {k n : ℕ} (s : SciLean.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (u : R^[n]) (lr : ℕ × ℕ) (isOneSided : Bool) (nl nr : ℕ)
    (W : R^[(nl + nr) * windowWidth s n]) (i : ℕ) : R :=
  if lr.1 ≤ i && i + lr.2 < n then interiorSum s u i
  else if isOneSided then
    if i < lr.1 then windowSum W (windowWidth s n) i 0 u
    else windowSum W (windowWidth s n) (nl + (i + nr - n)) (n - windowWidth s n) u
  else ghostSum s bc h u i

/-- The stencil applied to the grid data `u` with the boundary treatment `bc`, written into `dst`:
`dst[i] = (∑ⱼ wⱼ u_{i + oⱼ}) / h ^ derivative` (the division once per node, by `h ^ derivative`
computed once); one loop that writes each entry of `dst` once and never reads it. The sum of a
node is `nodeSum`, the weights of the boundary nodes of `oneSided` are precomputed by
`boundaryWeights`.

Cost `O(n k)` plus `O((L + Rr) w² m)` for the boundary weights (`oneSided` only). -/
def applyInPlace {k n : ℕ} (s : SciLean.FinDiff.Stencil R k) (bc : Boundary R) (h : R)
    (u : R^[n]) (dst : R^[n]) : R^[n] :=
  let lr : ℕ × ℕ := reach s.offsets
  let os : Bool := isOneSided bc
  let nl : ℕ := if os then min n lr.1 else 0
  let nr : ℕ := if os then min (n - nl) lr.2 else 0
  let W : R^[(nl + nr) * windowWidth s n] := boundaryWeights s n nl nr
  let hm : R := h ^ s.derivative
  Id.run do
    let mut dst := dst
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      dst := dst.set ⟨i, hi'⟩ (nodeSum s bc h u lr os nl nr W i / hm)
    return dst

end Stencil

end SciLean.Impl.FinDiff
