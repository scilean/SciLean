module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.Descent
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# L-BFGS

Limited-memory BFGS (two-loop recursion, Nocedal–Wright Algorithm 7.4) on the generic descent loop
of `Impl/Descent.lean`, with a ring buffer of the last `memory` pairs `(s, y)`.

Conventions for the point type `X`:
* `X` carries only the mixins the recursion uses: `AddGroupOps X` (the pair `s = x' - x`,
  `y = g' - g` and `d = -r`), `SMul R X` (`r = γ • q`), `Axpy R X` (the fused updates of `q` and
  `r`) and `Inner R X` (the coefficients and the curvature `⟪s, y⟫`); there is no `Inhabited X`
  and no access to the components of `X`;
* the history is `S Y : Array X`, one vector per slot, so the buffers are not flattened: a slot
  is written by one `Array.set`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]

/-- The memory of L-BFGS with `memory` pairs: the ring of steps `S` and gradient differences `Y`
(`Array X`, slot `k` of each; they grow by `push` up to `memory` slots, then slots are overwritten
by `Array.set`), `ρ k = 1 / ⟪S k, Y k⟫`, the slot `head` to be written next, the number
`count ≤ memory` of stored pairs and `γ = ⟪s, y⟫ / ⟪y, y⟫` of the newest pair (`1` before the
first). -/
structure LBFGSMem (R : Type) (X : Type) (memory : ℕ) where
  /-- The ring of steps `s = x' - x`. -/
  S : Array X
  /-- The ring of gradient differences `y = g' - g`. -/
  Y : Array X
  /-- `1 / ⟪s, y⟫` for each slot. -/
  ρ : Array R
  /-- The slot written by the next stored pair. -/
  head : ℕ
  /-- The number of stored pairs. -/
  count : ℕ
  /-- The scaling `γ` of `H₀ = γ 1`. -/
  γ : R

/-- The empty memory: no slots, no pairs, `γ = 1`. -/
def LBFGSMem.empty (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (memory : ℕ) :
    LBFGSMem R X memory :=
  { S := #[], Y := #[], ρ := #[], head := 0, count := 0, γ := 1 }

-- GAP(N27): the generic `Inner.inner`/`Axpy.axpy` calls pay the fixed per-call cost of NumLean's
-- `Tensor` ops (shape and stride vectors rebuilt), so `optim.lbfgs` at `Float^[2]` takes 0.19 ms
-- against 0.137 ms with flat loops; accepted (owner, 2026-10-22), to be fixed upstream (design.md
-- §12).
/-- The two-loop recursion (Nocedal–Wright Algorithm 7.4): `d = -H g` with `H` built from the stored
pairs (newest `count` of them) and `H₀ = γ 1`. The first loop runs from the newest pair to the
oldest (`αᵢ = ρᵢ ⟪sᵢ, q⟫`, `q ← q - αᵢ yᵢ`, the `αᵢ` kept in a local array), then `r = γ • q`, then
the second loop from the oldest to the newest (`β = ρᵢ ⟪yᵢ, r⟫`, `r ← r + (αᵢ - β) sᵢ`), and
`d = -r`. With no pair (`memory = 0` or before the first update) `d = -g`. The updates are fused
`Axpy.axpy` and happen in place on `q` (then `r`, then `d`) once it is uniquely owned, which is
after the first write: that one copies `g`, which the descent state still holds. The history is
only read. -/
def lbfgsDirection {memory : ℕ} (m : LBFGSMem R X memory) (g : X) : X :=
  if 0 < memory then
    let p : X × Array R := Id.run do
      let mut q := g
      let mut αs : Array R := Array.mkEmpty m.count
      for_all_fast k in 0...m.count do
        let j := (m.head + memory - 1 - k) % memory
        match m.S[j]?, m.Y[j]?, m.ρ[j]? with
        | some s, some y, some ρ =>
          let a : R := ρ * Inner.inner R s q
          αs := αs.push a
          q := Axpy.axpy (-a) y q
        | _, _, _ => pure ()
      return (q, αs)
    let r : X := Id.run do
      let mut r : X := m.γ • p.1
      for_all_fast k in 0...m.count do
        let j := (m.head + memory - m.count + k) % memory
        match m.S[j]?, m.Y[j]?, m.ρ[j]?, p.2[m.count - 1 - k]? with
        | some s, some y, some ρ, some a =>
          let b : R := ρ * Inner.inner R y r
          r := Axpy.axpy (a - b) s r
        | _, _, _, _ => pure ()
      return r
    Neg.neg r
  else
    Neg.neg g

/-- The L-BFGS memory update after the accepted step `x → x'` with gradients `g → g'`
(`s = x' - x`, `y = g' - g`, `sy = ⟪s, y⟫`, `yy = ⟪y, y⟫`). If `memory > 0` and `sy > 0` the pair
is stored in slot `head` (a `push` while the ring grows, else `Array.set` over the oldest pair),
`ρ = 1 / sy`, `γ = sy / yy`, `head` advances modulo `memory` and `count` grows up to `memory`; pairs
with `sy ≤ 0` are not stored (the memory is unchanged, so `γ` stays that of the newest stored
pair). -/
def lbfgsUpdate {memory : ℕ} (mem : LBFGSMem R X memory) (x g x' g' : X) : LBFGSMem R X memory :=
  if 0 < memory then
    let s : X := x' - x
    let y : X := g' - g
    let sy : R := Inner.inner R s y
    if rlt 0 sy then
      match mem with
      | { S, Y, ρ, head, count, γ := _ } =>
        let hd : ℕ := head % memory
        let put {A : Type} (a : Array A) (v : A) : Array A :=
          if hd < a.size then a.set! hd v else a.push v
        { S := put S s, Y := put Y y, ρ := put ρ (1 / sy), head := (hd + 1) % memory,
          count := min (count + 1) memory, γ := sy / Inner.inner R y y }
    else mem
  else mem

/-- L-BFGS with `memory` pairs and the line search `ls`: the descent loop (`descentLoop`) with the
memory `LBFGSMem` and the direction `d = -H g` of the two-loop recursion (`lbfgsDirection`), where
`(f, g) = fg x`.
* **History.** The last `memory` pairs `(s, y) = (x' - x, g' - g)` are kept in the rings `S`, `Y`
  (`Array X`), with `ρ = 1 / ⟪s, y⟫` per slot; a slot is overwritten by one `Array.set`.
* **Scaling.** `H₀ = γ 1` with `γ = ⟪s, y⟫ / ⟪y, y⟫` of the newest stored pair, and `γ = 1` before
  the first pair.
* **Skip rule.** A pair with `⟪s, y⟫ ≤ 0` is not stored (curvature condition), which keeps `H`
  positive definite.
* **`memory = 0`.** No pair is ever stored: steepest descent `d = -g`.
* **Allocation.** Per iteration the update allocates the pair `s`, `y` (stored in the ring, where
  `Array.set` frees the overwritten pair), and the direction one copy of `g` (the first write to
  `q`, or `γ • q` before the first pair: the descent state still holds `g`); every later
  `Axpy.axpy` and the final `-r` write into that uniquely owned tensor (`uset` on the flat data in
  the generated C of `Examples.rosenbrockMin`, no allocation per pair). Besides these there are the
  `O(memory)` array of the coefficients `αᵢ` and `O(1)` small boxed objects (the `Option`s of the
  ring reads, the loop tuples). Each `Inner.inner`, `Axpy.axpy`, `•` and `Neg.neg` on a tensor
  rebuilds its shape and stride vectors, a fixed cost per call that shows at `n = 2`.

The exit order, the tests and the counts are those of the descent loop: (1) `0 < gtol ∧ ‖g‖ ≤ gtol`
gives `.converged`; (2) no iteration left gives `.maxIter`; (3) a failed line search gives
`.lineSearchFailed`; (4) an accepted step (`iterations + 1`) gives `.converged` if the f-test
`0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or the x-test `0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)`
passes, with `‖·‖ = rnorm` of `X`. `evals` is `1` plus all line-search trials. -/
def lbfgs [RNorm X R] (fg : X → R × X) (x0 : X) (memory : ℕ) (ls : LineSearch R)
    (cfg : Config R) : Result R X :=
  descentLoop fg Prod.fst Prod.snd
    (fun (m : LBFGSMem R X memory) _ o => some (lbfgsDirection m o.2))
    (fun m x o x' o' => lbfgsUpdate m x o.2 x' o'.2) ls cfg cfg.maxIter
    { x := x0, o := fg x0, mem := LBFGSMem.empty R X memory, iterations := 0, evals := 1 }

end SciLeanReborn.Impl.Optim
