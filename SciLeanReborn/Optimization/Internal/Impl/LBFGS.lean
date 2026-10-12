module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.Descent
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# L-BFGS

Limited-memory BFGS (two-loop recursion, Nocedal–Wright Algorithm 7.4) on the generic descent loop
of `Impl/Descent.lean`, with ring buffers for the last `memory` pairs `(s, y)`.

-- GAP(N11): product-index access is slow at run time, so the buffers are flat `R^[memory * nI]`
(row `k` at `k * nI`) and the loops index them directly (`ringIdx`).
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Impl.LinearAlgebra

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The flat row-major index `i * n + j` of the entry `(i, j)` of an `m × n` matrix. -/
@[inline] def ringIdx (m n i j : ℕ) (hi : i < m) (hj : j < n) : Fin (m * n) :=
  ⟨i * n + j, calc
    i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by rw [Nat.succ_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n hi⟩

/-- The inner product of row `i` of the flat `m × n` matrix `B` with `v`. -/
def rowDot (m n : ℕ) (B : R^[m * n]) (i : ℕ) (hi : i < m) (v : R^[n]) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hl : l in 0...n do
    have hl' : l < n := (Std.Rco.mem_iff.mp hl).2
    acc := acc + B.get (ringIdx m n i l hi hl') * v.get ⟨l, hl'⟩
  return acc

/-- `v + c • (row i of B)`, in place when `v` is uniquely owned. -/
def rowAxpy (m n : ℕ) (c : R) (B : R^[m * n]) (i : ℕ) (hi : i < m) (v : R^[n]) : R^[n] := Id.run do
  let mut v := v
  for_all_fast hl : l in 0...n do
    have hl' : l < n := (Std.Rco.mem_iff.mp hl).2
    v := v.set ⟨l, hl'⟩ (v.get ⟨l, hl'⟩ + c * B.get (ringIdx m n i l hi hl'))
  return v

/-- The memory of L-BFGS with `memory` pairs: the ring buffers `S`, `Y` (flat, row `k` at
`k * nI`), `ρ k = 1 / ⟪S k, Y k⟫`, a scratch array `α` for the two-loop coefficients, the slot
`head` to be written next, the number `count ≤ memory` of stored pairs, and
`γ = ⟪s, y⟫ / ⟪y, y⟫` of the newest pair (`1` before the first). -/
structure LBFGSMem (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] (memory : ℕ) where
  /-- The ring buffer of steps `s = x' - x`. -/
  S : R^[memory * nI]
  /-- The ring buffer of gradient differences `y = g' - g`. -/
  Y : R^[memory * nI]
  /-- `1 / ⟪s, y⟫` for each slot. -/
  ρ : R^[memory]
  /-- Scratch for the coefficients `αᵢ` of the first loop of the recursion. -/
  α : R^[memory]
  /-- The slot written by the next stored pair. -/
  head : ℕ
  /-- The number of stored pairs. -/
  count : ℕ
  /-- The scaling `γ` of `H₀ = γ 1`. -/
  γ : R

/-- The empty memory: zero buffers, no pairs, `γ = 1`. -/
def LBFGSMem.empty (memory : ℕ) : LBFGSMem R I memory :=
  { S := 0, Y := 0, ρ := 0, α := 0, head := 0, count := 0, γ := 1 }

/-- The two-loop recursion (Nocedal–Wright Algorithm 7.4): `d = -H g` with `H` built from the stored
pairs (newest `count` of them) and `H₀ = γ 1`. The first loop runs from the newest pair to the
oldest
(`qᵢ₋₁ = qᵢ - αᵢ yᵢ`, `αᵢ = ρᵢ ⟪sᵢ, qᵢ⟫`), then `r = γ q`, then the second loop from the oldest to
the newest (`r ← r + sᵢ (αᵢ - ρᵢ ⟪yᵢ, r⟫)`). With no pair (`memory = 0` or before the first update)
`d = -γ g = -g`. Every step works on flat tensors in place: `q` (then `r`, then `d`) is one array
and the buffers are only read. -/
def lbfgsDirection {memory : ℕ} (m : LBFGSMem R I memory) (g : R^[I]) : R^[I] :=
  let q0 : R^[nI] := g.reindex (J := Fin nI)
  if hm : 0 < memory then
    let slotNewest : ℕ → ℕ := fun k => (m.head + memory - 1 - k) % memory
    let slotOldest : ℕ → ℕ := fun k => (m.head + memory - m.count + k) % memory
    let p : R^[nI] × R^[memory] := Id.run do
      let mut q := q0
      let mut α := m.α
      for_all_fast k in 0...m.count do
        have hs : slotNewest k < memory := Nat.mod_lt _ hm
        let a : R := m.ρ.get ⟨slotNewest k, hs⟩ * rowDot memory nI m.S (slotNewest k) hs q
        α := α.set ⟨slotNewest k, hs⟩ a
        q := rowAxpy memory nI (-a) m.Y (slotNewest k) hs q
      return (q, α)
    let r : R^[nI] := Id.run do
      let mut r := p.1
      for_all_fast hl : l in 0...nI do
        have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
        r := r.set ⟨l, hl'⟩ (m.γ * r.get ⟨l, hl'⟩)
      for_all_fast k in 0...m.count do
        have hs : slotOldest k < memory := Nat.mod_lt _ hm
        let b : R := m.ρ.get ⟨slotOldest k, hs⟩ * rowDot memory nI m.Y (slotOldest k) hs r
        r := rowAxpy memory nI (p.2.get ⟨slotOldest k, hs⟩ - b) m.S (slotOldest k) hs r
      for_all_fast hl : l in 0...nI do
        have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
        r := r.set ⟨l, hl'⟩ (-(r.get ⟨l, hl'⟩))
      return r
    r.reindex (J := I)
  else
    (-g)

/-- The L-BFGS memory update after the accepted step `x → x'` with gradients `g → g'`
(`s = x' - x`, `y = g' - g`, `sy = ⟪s, y⟫`, `yy = ⟪y, y⟫`). If `memory > 0` and `sy > 0` the pair is
stored in slot `head` (overwriting the oldest pair when full) by a loop over the flat buffers,
`ρ = 1 / sy`, `γ = sy / yy`, `head` advances modulo `memory` and `count` grows up to `memory`; pairs
with `sy ≤ 0` are not stored (the memory is unchanged, so `γ` stays that of the newest stored pair).
`sy` and `yy` are computed in a read-only pass first, so a rejected pair overwrites nothing. -/
def lbfgsUpdate {memory : ℕ} (mem : LBFGSMem R I memory) (x g x' g' : R^[I]) :
    LBFGSMem R I memory :=
  if hm : 0 < memory then
    let xf : R^[nI] := x.reindex (J := Fin nI)
    let gf : R^[nI] := g.reindex (J := Fin nI)
    let xf' : R^[nI] := x'.reindex (J := Fin nI)
    let gf' : R^[nI] := g'.reindex (J := Fin nI)
    let p : R × R := Id.run do
      let mut sy : R := 0
      let mut yy : R := 0
      for_all_fast hl : l in 0...nI do
        have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
        let s : R := xf'.get ⟨l, hl'⟩ - xf.get ⟨l, hl'⟩
        let y : R := gf'.get ⟨l, hl'⟩ - gf.get ⟨l, hl'⟩
        sy := sy + s * y
        yy := yy + y * y
      return (sy, yy)
    if rlt 0 p.1 then
      let hd : ℕ := mem.head % memory
      have hs : hd < memory := Nat.mod_lt _ hm
      let SY : R^[memory * nI] × R^[memory * nI] := Id.run do
        let mut S := mem.S
        let mut Y := mem.Y
        for_all_fast hl : l in 0...nI do
          have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
          S := S.set (ringIdx memory nI hd l hs hl') (xf'.get ⟨l, hl'⟩ - xf.get ⟨l, hl'⟩)
          Y := Y.set (ringIdx memory nI hd l hs hl') (gf'.get ⟨l, hl'⟩ - gf.get ⟨l, hl'⟩)
        return (S, Y)
      { S := SY.1, Y := SY.2, ρ := mem.ρ.set ⟨hd, hs⟩ (1 / p.1), α := mem.α,
        head := (hd + 1) % memory, count := min (mem.count + 1) memory, γ := p.1 / p.2 }
    else mem
  else mem

/-- L-BFGS with `memory` pairs and the line search `ls`: the descent loop (`descentLoop`) with the
memory `LBFGSMem` and the direction `d = -H g` of the two-loop recursion (`lbfgsDirection`), where
`(f, g) = fg x`.
* **Buffers.** The last `memory` pairs `(s, y) = (x' - x, g' - g)` are kept in the ring buffers `S`,
  `Y` (flat `R^[memory * nI]`, row `k` at `k * nI`), with `ρ = 1 / ⟪s, y⟫` per slot; they are
  allocated once and written in place by the update loops.
* **Scaling.** `H₀ = γ 1` with `γ = ⟪s, y⟫ / ⟪y, y⟫` of the newest stored pair, and `γ = 1` before
  the first pair.
* **Skip rule.** A pair with `⟪s, y⟫ ≤ 0` is not stored (curvature condition), which keeps `H`
  positive definite.
* **`memory = 0`.** No pair is ever stored: steepest descent `d = -g`.
* **Allocation.** The buffers `S`, `Y`, `ρ` are allocated once (`LBFGSMem.empty`) and only written
  by flat-index `Tensor.set` loops; the two-loop recursion only reads them and works on one flat
  array `q` (then `r`, then `d`). Check of the generated C of the `Float` specialization
  (`.lake/build/ir/SciLeanReborn/Examples.c`, the specializations of `lbfgsDirection`,
  `lbfgsUpdate`, `rowDot`, `rowAxpy` under `rosenbrockMin`): every inner loop is a tail-recursive
  `goto _start` loop on unboxed `double`s (`lean_float_array_fget` / `lean_float_array_fset`), with
  no allocation per element and none per pair; a loop allocates only its small result tuple once at
  the end. `lean_float_array_fset` writes in place when the array is exclusively owned. The
  generic `descentStep` hands the memory to `dir` with one extra reference that `dir` releases on
  return, and releases the state's own reference when the state is exclusive, so `upd` receives
  the memory with reference count `1` and `S`, `Y` are not copied. What remains per iteration:
  the direction `d` (the interface needs a fresh tensor), the `O(memory)` coefficient array `α`
  (copied from the shared scratch in the memory, since `dir` cannot return the memory), a few
  `n`-vectors for the reindexing (`g`, `x'`) that share storage, and `O(1)` small boxed objects.

The exit order, the tests and the counts are those of the descent loop: (1) `0 < gtol ∧ ‖g‖ ≤ gtol`
gives `.converged`; (2) no iteration left gives `.maxIter`; (3) a failed line search gives
`.lineSearchFailed`; (4) an accepted step (`iterations + 1`) gives `.converged` if the f-test
`0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or the x-test `0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)`
passes. `evals` is `1` plus all line-search trials. -/
def lbfgs (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (memory : ℕ) (ls : LineSearch R)
    (cfg : Config R) : Result R (R^[I]) :=
  descentLoop fg Prod.fst Prod.snd
    (fun (m : LBFGSMem R I memory) _ o => some (lbfgsDirection m o.2))
    (fun m x o x' o' => lbfgsUpdate m x o.2 x' o'.2) ls cfg cfg.maxIter
    { x := x0, o := fg x0, mem := LBFGSMem.empty memory, iterations := 0, evals := 1 }

end SciLeanReborn.Impl.Optim
