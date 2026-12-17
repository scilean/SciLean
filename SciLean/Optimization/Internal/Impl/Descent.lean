/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.Optimization.Internal.Impl.LineSearch

/-!
# The generic line-search descent loop

One loop for `minimize` and `minimizeNewton`: from the point `x` with the oracle output `o`, find a
direction, run the line search of `Impl/LineSearch.lean` on it, accept the step, update the method
memory. It is generic in the oracle output `O` (value, gradient and, for Newton, the Hessian, read
by `val` and `grad`), the method memory `M` and the direction function, which returns `none` for a
singular system. The loop is a step function on an explicit state, driven by structural recursion
on the fuel, so that `Spec` can name the sequence of accepted points.

Conventions for the point type `X`:
* `X` carries only the mixins the loop uses: `AddGroupOps X` (the difference `x' - x` of the
  x-test), `Axpy R X` and `Inner R X` (the line search and the slope `⟪grad o, d⟫`), and
  `RNorm X R` (the norms of the gradient and x-tests);
* the slope handed to the line search is `Inner.inner R (grad s.o) d` (at tensors `Tensor.dot`,
  bitwise the same), and the trial points are those of `Impl/LineSearch.lean`;
* the tests use `‖·‖₂` of `X`, not a norm fixed by the loop.
-/

@[expose] public section

namespace SciLean.Impl.Optim

open NumLean SciLean.Optim SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [Axpy R X] [Inner R X] [RNorm X R]

/-- The state of the descent loop: the current point `x`, the oracle output `o` at `x`, the method
memory `mem`, the number of accepted steps and the number of oracle calls so far. -/
structure DescentState (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (O M : Type) where
  /-- The current point. -/
  x : X
  /-- The oracle output at `x`. -/
  o : O
  /-- The method memory. -/
  mem : M
  /-- The number of accepted steps. -/
  iterations : ℕ
  /-- The number of oracle calls. -/
  evals : ℕ

/-- The gradient test: `0 < gtol` and `‖g‖₂ ≤ gtol` for the gradient `g`. -/
def gradTest {O : Type} (grad : O → X) (gtol : R) (o : O) : Bool :=
  decide (0 < gtol) && decide (‖grad o‖₂ ≤ gtol)

/-- The step test after an accepted step `x → x'` with values `f → f'`: the f-test
`0 < ftol` and `|f' - f| ≤ ftol * (1 + |f'|)`, or the x-test `0 < xtol` and
`‖x' - x‖₂ ≤ xtol * (1 + ‖x'‖₂)`. -/
def stepTest (ftol xtol f f' : R) (x x' : X) : Bool :=
  (decide (0 < ftol) && decide (ROps.abs (f' - f) ≤ ftol * (1 + ROps.abs f'))) ||
  (decide (0 < xtol) && decide (‖x' - x‖₂ ≤ xtol * (1 + ‖x'‖₂)))

/-- One step of the descent loop with the oracle `oracle` from the state `s`, returning the new
state and, if the loop stops,
the status. With `d := dir s.mem s.x s.o` and the line search `ls` on `φ α = f (x + α • d)` from
`φ0 = val s.o` and `dφ0 = ⟪grad s.o, d⟫`:
* `d = none` stops with `.singular` and the state unchanged;
* a line search that is not ok stops with `.lineSearchFailed`, the state unchanged except that
  `evals` grows by the trial calls;
* otherwise the step is accepted: the new point and oracle output are those of the accepted trial
  `x' = x + α • d`, `iterations` grows by `1` and `evals` by the trial calls, and the memory is
  updated by `upd s.mem s.x s.o x' o'`; if `stepTest` passes the loop stops with `.converged` at
  `x'`. -/
def descentStep {O M : Type} (oracle : X → O) (val : O → R) (grad : O → X)
    (dir : M → X → O → Option X) (upd : M → X → O → X → O → M) (ls : LineSearch R)
    (cfg : Config R) (s : DescentState R X O M) : DescentState R X O M × Option Status :=
  match dir s.mem s.x s.o with
  | none => (s, some .singular)
  | some d =>
    let r := lineSearch oracle val grad ls s.x d s.o (val s.o)
      (Inner.inner R (grad s.o) d)
    if r.ok then
      let s' : DescentState R X O M :=
        { x := r.x', o := r.o', mem := upd s.mem s.x s.o r.x' r.o', iterations := s.iterations + 1,
          evals := s.evals + r.calls }
      (s', if stepTest cfg.ftol cfg.xtol (val s.o) (val r.o') s.x r.x' then some .converged
        else none)
    else ({ s with evals := s.evals + r.calls }, some .lineSearchFailed)

/-- The descent loop from the state `s` with `fuel = maxIter - s.iterations` steps left
(structural recursion on `fuel`). Each pass: (1) if `gradTest` passes, stop with `.converged`;
(2) else if `fuel = 0`, stop with `.maxIter`; (3) else take a `descentStep`, which stops with
`.singular` (no direction), `.lineSearchFailed` or `.converged` (the f- or x-test after an accepted
step), or continues from the new state. A tolerance `≤ 0` disables its test. The result is the
current point `x`, `f = val o` of its stored oracle output (so `f = val (oracle x)`), the status,
`iterations` = accepted steps and `evals` = oracle calls (`1` for the initial point plus the trials
of every line search). -/
def descentLoop {O M : Type} (oracle : X → O) (val : O → R) (grad : O → X)
    (dir : M → X → O → Option X) (upd : M → X → O → X → O → M) (ls : LineSearch R)
    (cfg : Config R) : ℕ → DescentState R X O M → Result R X
  | fuel, s =>
    if gradTest grad cfg.gtol s.o then
      { x := s.x, f := val s.o, status := .converged, iterations := s.iterations, evals := s.evals }
    else
      match fuel with
      | 0 => { x := s.x, f := val s.o, status := .maxIter, iterations := s.iterations,
               evals := s.evals }
      | fuel + 1 =>
        let p := descentStep oracle val grad dir upd ls cfg s
        match p.2 with
        | some st =>
          { x := p.1.x, f := val p.1.o, status := st, iterations := p.1.iterations,
            evals := p.1.evals }
        | none => descentLoop oracle val grad dir upd ls cfg fuel p.1

end SciLean.Impl.Optim
