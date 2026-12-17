/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Impl.Step
public import SciLean.ODE.Internal.Impl.Error
public import SciLean.ODE.Internal.Impl.Control

/-!
# ODE: one attempted step on caller-owned buffers

The kernels of the adaptive loop. An attempt starts from `(t, x)` with the step `h` and, for the
in-place right-hand side `f t x dx`, produces the candidate `x'` and the error estimate of the
step, in buffers that the caller owns and threads uniquely through the loop. An attempt allocates
nothing: it uses only `copyInto`, `axpy`, the in-place scaling `a • v` (`tensorScal` on a unique
buffer) and the kernels `stages`, `combine` and `addCombination`.

* `attemptEmbedded`: the embedded pair. Buffers: the stage buffers `ks`, the stage argument `arg`
  (it holds the candidate `x'` afterwards) and the error estimate `err`. These are the buffers the
  `solveFinalInPlace` docstring lists.
* `attemptDoubling`: step doubling. It needs one buffer more, `aux`, to keep stage 0 of the full
  step while the second half step overwrites it; the docs step records this as a question for the
  owner.

Both make the same `copyInto`/`axpy` sequence as `stepWith`, `stepErrorEmbedded` and
`stepErrorDoubling`, so that at `Float`, for `f = fun t x _ => fp t x`, the candidate is
`Impl.ODE.step method fp t h x` and the estimate is `Impl.ODE.stepError method fp t h x`, up to
the sign of zeros.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean
open SciLean.ODE (Tableau Method)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- The embedded estimate `h • ∑ᵢ eᵢ • kᵢ` of the stages `ks`, written into the buffer `err` (its
old contents are not read): `copyInto` of `ks[0]`, the in-place scaling by `h * e₀`, then one `axpy`
with `h * eᵢ` per further stage, the same operations as `combine e h ks 0 err` (`0 + h e₀ k₀ = h e₀ k₀`,
up to the sign of zeros) without the zero vector. With no stage (`s = 0`) the estimate is
`x - x`. -/
def embeddedEstimate [CopyInto X] {s : ℕ} (e : R^[s]) (h : R) (ks : Vector X s) (x err : X) :
    X :=
  if hs : 0 < s then
    let err := (h * e.get ⟨0, hs⟩) • CopyInto.copyInto (ks[0]'hs) err
    Id.run do
      let mut err := err
      for_all_fast hi : i in 1...s do
        have hi' : i < s := (Std.Rco.mem_iff.mp hi).2
        err := Axpy.axpy (h * e.get ⟨i, hi'⟩) (ks[i]'hi') err
      return err
  else Axpy.axpy (-1 : R) x (CopyInto.copyInto x err)

/-- One attempted step of the tableau `tab` with an embedded solution from `(t, x)` with step `h`,
for the in-place right-hand side `f t x dx`; `e = tab.b - bHat` is computed by the caller once per
solve. Computes the stages `i0, …, s - 1` (`i0 = 1` when `ks[0]` already holds `f t x`, else `0`),
writes the candidate `x' = combine tab.b h ks x arg` into the stage-argument buffer `arg` and the
estimate `h • ∑ᵢ eᵢ • kᵢ` into `err` (`embeddedEstimate`). Returns `(ks, x', err)`: the stage
buffers, the buffer `arg` now holding `x'`, and `err`. When `fsalReady tab`, the last stage
`ks[s - 1]` is `f (t + h) x'` afterwards, because its stage argument is `x'` (`a_{s-1,j} = b_j`,
`b_{s-1} = 0`, `c_{s-1} = 1`). Calls of `f`: `s - 1` when `i0 = 1`, else `s`. No allocation; the
buffers are the stage buffers, `arg` and `err` only. -/
def attemptEmbedded [CopyInto X] {s : ℕ} (tab : Tableau R s) (e : R^[s])
    (f : R → X → X → X) (t h : R) (x : X) (i0 : ℕ)
    (ks : Vector X s) (arg err : X) : Vector X s × X × X :=
  let (ks, arg) := stages tab f t h x i0 ks arg
  let xNew := combine tab.b h ks x arg
  let err := embeddedEstimate e h ks x err
  (ks, xNew, err)

/-- Swaps `v` with the buffer in slot `0` of `ks` (the stage vector is unchanged when `s = 0`):
returns the old `ks[0]` and the vector with `v` in its place. -/
def swapFirst {s : ℕ} (ks : Vector X s) (v : X) : X × Vector X s :=
  if hs : 0 < s then ks.swapAt 0 v hs else (v, ks)

/-- One attempted step of the tableau `tab` without an embedded solution, by step doubling, from
`(t, x)` with step `h`, for the in-place right-hand side `f t x dx`. The candidate is the full
step `x'` (`stepWith`), the estimate is `fac • (two steps of h/2 − x')` with the caller's
`fac = 2ᵖ/(2ᵖ − 1)` computed as `stepErrorDoubling` does. When `reuse` holds (`c₀ = 0` and `ks[0]`
holds `f t x`), stage 0 is shared by the full step and the first half step and survives the
attempt in `ks[0]`. The scheme: half step 1 from `x` with `i0 = 1` (all stages without `reuse`),
its result by `combine` into `err`; `ks[0]` swapped with `aux`; half step 2 from `(t + h/2, ·)`
with `i0 = 0`, its result by `addCombination` into `err`; swapped back; the full step with `i0 = 1`
(`0` without `reuse`), `x'` by `combine` into `arg`; then `err := fac • (err - x')`. Returns
`(ks, x', err, aux)`: the stage buffers, the buffer `arg` now holding `x'`, `err` and the spare
buffer `aux`. Calls of `f`: `3s - 2` with `reuse`, `3s` without. No allocation; it needs the
buffer `aux` in addition to the stage buffers, `arg` and `err` (one more than the docstring of
`ODE.solveFinalInPlace` lists for the embedded path). -/
def attemptDoubling [CopyInto X] {s : ℕ} (tab : Tableau R s) (fac : R)
    (f : R → X → X → X) (t h : R) (x : X) (reuse : Bool)
    (ks : Vector X s) (arg err aux : X) :
    Vector X s × X × X × X :=
  let half : R := h / 2
  let i0 : ℕ := if reuse then 1 else 0
  -- half step 1: `err := x₁`
  let (ks, arg) := stages tab f t half x i0 ks arg
  let err := combine tab.b half ks x err
  -- half step 2 from `x₁`, with stage 0 of the full step parked in the slot of `aux`
  let (park, ks) := if reuse then swapFirst ks aux else (aux, ks)
  let (ks, arg) := stages tab f (t + half) half err 0 ks arg
  let err := addCombination tab.b half ks err
  let (aux, ks) := if reuse then swapFirst ks park else (park, ks)
  -- the full step
  let (ks, arg) := stages tab f t h x i0 ks arg
  let xNew := combine tab.b h ks x arg
  let err := fac • Axpy.axpy (-1 : R) xNew err
  (ks, xNew, err, aux)

end SciLean.Impl.ODE
