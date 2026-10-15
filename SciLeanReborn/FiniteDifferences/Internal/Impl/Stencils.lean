module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types

/-!
# Fornberg's recursion and the uniform stencils

The weights of the `m`-th derivative at `x₀` on the nodes `x₀, …, x_{k-1}` by the recursion of
B. Fornberg, *Generation of finite difference formulas on arbitrarily spaced grids*, Math.
Comp. 51 (1988) 699–706; the in-place form is that of B. Fornberg, *Calculation of weights in
finite difference formulas*, SIAM Review 40 (1998) 685–691. Unchecked: written from memory of the
papers, and tested against Fornberg's tables and the Vandermonde solve
(`SciLeanRebornTests/FiniteDifferences.lean`).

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
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff

open NumLean SciLeanReborn.FinDiff

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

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
def uniform {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) : SciLeanReborn.FinDiff.Stencil R k :=
  letI : Inhabited R := ⟨0⟩
  let s : SciLeanReborn.FinDiff.Stencil R k :=
    { offsets := offsets
      weights := fornberg (Tensor.ofFn fun j : Fin k => ((offsets[j] : ℤ) : R)) 0 m
      derivative := m
      order := k - m }
  { s with order := if s.isSymmetric && (k - m) % 2 == 1 then k - m + 1 else k - m }

/-- `(∑ⱼ wⱼ f (x + oⱼ h)) / h ^ derivative`, one loop. -/
def applyAt {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (f : R → R) (x h : R) : R :=
  let acc : R := Id.run do
    let mut acc : R := 0
    for_all_fast hj : j in 0...k do
      have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
      acc := acc + s.weights.get ⟨j, hj'⟩ * f (x + ((s.offsets[j]'hj' : ℤ) : R) * h)
    return acc
  acc / h ^ s.derivative

end Stencil

end SciLeanReborn.Impl.FinDiff
