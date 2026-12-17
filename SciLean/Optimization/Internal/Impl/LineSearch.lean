/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Line searches

The three line searches of `Optim.LineSearch` on `φ α = f (x + α • d)`, shared by `minimize` and
`minimizeNewton`. They are generic in the output type `O` of the oracle (`R × X` for
`minimize`, `R × X × H` with a Hessian `H` for `minimizeNewton`), with projections `val` to the
value and `grad` to the gradient. The inputs are the oracle, the point `x`, the direction `d`, the oracle
output `o0` at `x`, `φ0 = f x` and `dφ0 = ⟪∇f x, d⟫`.

Conventions, which the `Spec` of `minimize_antitone` relies on:
* the point type `X` carries only the mixins the searches use: `Axpy R X` (the fused update) and
  `Inner R X` (the slopes); the scalar tests and the cubic are scalar code on `R`;
* every trial computes `x' := Axpy.axpy α d x` (the fused `x + α • d`, no `α • d` temporary) once
  and calls the oracle on that point; the returned `x'` and `o'` are those of one trial;
* every slope is `Inner.inner R (grad o') d` (at tensors `Tensor.dot`, bitwise the same);
* the Armijo test is `armijoOk`, and every `ok = true` exit of `backtracking` and `strongWolfe`
  returns a trial that passed it;
* when no trial is made (`dφ0 ≥ 0`), the result is the starting point: `α = 0`, `x' = x`, `o' = o0`,
  `calls = 0`, `ok = false`; after exhausting the trials it is the last trial with `ok = false`.
-/

@[expose] public section

namespace SciLean.Impl.Optim

open NumLean SciLean.Optim SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [Axpy R X] [Inner R X]

/-- The result of a line search: the step `α`, the new point `x' = x + α • d`, the oracle output
`o'` at `x'`, the number of oracle calls, and whether the search succeeded. -/
structure LSResult (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (O : Type) where
  /-- The step. -/
  α : R
  /-- The new point `x + α • d`. -/
  x' : X
  /-- The oracle output at `x'`. -/
  o' : O
  /-- The number of calls of the oracle. -/
  calls : ℕ
  /-- Whether the step is accepted (`fixed`: always). -/
  ok : Bool

/-- The acceptance test of the Armijo searches: sufficient decrease `φα ≤ φ0 + c₁ α dφ0`, and
`φα ≤ φ0`. The second test follows from the first when `0 ≤ c₁`, `0 ≤ α` and `dφ0 ≤ 0`, and makes
the decrease hold for any parameters. -/
def armijoOk (c₁ φ0 dφ0 α φα : R) : Bool := decide (φα ≤ φ0 + c₁ * α * dφ0) && decide (φα ≤ φ0)

/-- Constant step: one trial at `α`, always accepted, no test. -/
def lsFixed {O : Type} (o : X → O) (x d : X) (α : R) : LSResult R X O :=
  let x' : X := Axpy.axpy α d x
  { α, x', o' := o x', calls := 1, ok := true }

/-- The backtracking loop: the trial `α`, then `ρ α`, … with `fuel` retrials left after this one
(structural recursion on `fuel`). A trial that passes `armijoOk` is accepted; otherwise the next one
follows, or, with `fuel = 0`, the search fails with the last trial. `calls` counts the earlier
trials. -/
def lsBacktrackLoop {O : Type} (o : X → O) (val : O → R) (c₁ ρ φ0 dφ0 : R) (x d : X) :
    ℕ → R → ℕ → LSResult R X O
  | fuel, α, calls =>
    let x' : X := Axpy.axpy α d x
    let o' := o x'
    if armijoOk c₁ φ0 dφ0 α (val o') then
      { α, x', o', calls := calls + 1, ok := true }
    else
      match fuel with
      | 0 => { α, x', o', calls := calls + 1, ok := false }
      | fuel + 1 => lsBacktrackLoop o val c₁ ρ φ0 dφ0 x d fuel (ρ * α) (calls + 1)

/-- Backtracking from `α = 1`, shrinking by `ρ` until `armijoOk` passes: the trials are
`1, ρ, ρ², …`, at most `1000` of them (then `ok = false` with the last trial). It requires a descent
direction `dφ0 < 0`; otherwise it makes no trial (`ok = false`, `calls = 0`, the starting point). -/
def lsBacktracking {O : Type} (o : X → O) (val : O → R) (c₁ ρ : R) (x d : X) (o0 : O)
    (φ0 dφ0 : R) : LSResult R X O :=
  if dφ0 < 0 then lsBacktrackLoop o val c₁ ρ φ0 dφ0 x d 999 1 0
  else { α := 0, x' := x, o' := o0, calls := 0, ok := false }

/-- The minimizer of the cubic through `(αl, φl)`, `(αh, φh)` with slopes `dφl`, `dφh`
(Nocedal–Wright (3.59)), or the midpoint of `αl`, `αh` if the cubic has no minimizer or it is not
well inside the bracket (closer than `margin` times the bracket length to an end). -/
def cubicOrBisect (margin αl φl dφl αh φh dφh : R) : R :=
  let mid := (αl + αh) / 2
  let d1 := dφl + dφh - 3 * (φl - φh) / (αl - αh)
  let disc := d1 ^ 2 - dφl * dφh
  if disc < 0 then mid
  else
    let s : R := if αh < αl then -1 else 1
    let d2 := s * ROps.sqrt disc
    let α := αh - (αh - αl) * (dφh + d2 - d1) / (dφh - dφl + 2 * d2)
    let lo := ROps.min αl αh
    let hi := ROps.max αl αh
    let m := margin * (hi - lo)
    if decide (lo + m ≤ α) && decide (α ≤ hi - m) then α else mid

/-- The zoom of Nocedal–Wright Algorithm 3.6 between `αlo` (the best Armijo point so far) and `αhi`,
with the values and slopes `φlo`, `dφlo`, `φhi`, `dφhi`, and `fuel` further zoom steps after this
one (structural recursion on `fuel`). The trial `α` is `cubicOrBisect`. If it fails `armijoOk` or
`φα ≥ φlo`, it replaces `αhi`; otherwise it is accepted if `|dφα| ≤ c₂ |dφ0|` (this exit follows
the `armijoOk` test), else it replaces `αlo` and `αhi` becomes `αlo` if `dφα (αhi - αlo) ≥ 0`.
With `fuel = 0` and no acceptance the search fails with the last trial. -/
def lsZoomLoop {O : Type} (o : X → O) (val : O → R) (grad : O → X)
    (c₁ c₂ margin φ0 dφ0 : R) (x d : X) :
    ℕ → R → R → R → R → R → R → ℕ → LSResult R X O
  | fuel, αlo, φlo, dφlo, αhi, φhi, dφhi, calls =>
    let α := cubicOrBisect margin αlo φlo dφlo αhi φhi dφhi
    let x' : X := Axpy.axpy α d x
    let o' := o x'
    let φα := val o'
    let dφα := Inner.inner R (grad o') d
    if !armijoOk c₁ φ0 dφ0 α φα || decide (φlo ≤ φα) then
      match fuel with
      | 0 => { α, x', o', calls := calls + 1, ok := false }
      | fuel + 1 =>
        lsZoomLoop o val grad c₁ c₂ margin φ0 dφ0 x d fuel αlo φlo dφlo α φα dφα (calls + 1)
    else if ROps.abs dφα ≤ c₂ * ROps.abs dφ0 then
      { α, x', o', calls := calls + 1, ok := true }
    else
      let flip := decide (0 ≤ dφα * (αhi - αlo))
      match fuel with
      | 0 => { α, x', o', calls := calls + 1, ok := false }
      | fuel + 1 =>
        lsZoomLoop o val grad c₁ c₂ margin φ0 dφ0 x d fuel α φα dφα
          (if flip then αlo else αhi) (if flip then φlo else φhi) (if flip then dφlo else dφhi)
          (calls + 1)

/-- The bracketing phase of Nocedal–Wright Algorithm 3.5 with the trial `α`, the previous trial
`αp` (`φp`, `dφp`; `first` for the first trial, where `αp = 0`) and `fuel` further expansions after
this one (structural recursion on `fuel`). If the trial fails `armijoOk`, or `φα ≥ φp` after the
first, the zoom runs on `(αp, α)`; else the trial is accepted if `|dφα| ≤ c₂ |dφ0|`; else if
`dφα ≥ 0` the zoom runs on `(α, αp)`; else the step doubles (capped at `αmax`). With `fuel = 0`, or
a trial already at `αmax`, and no acceptance, the search fails with the last trial. Every zoom runs
at most `zoomFuel + 1` trials. -/
def lsBracketLoop {O : Type} (o : X → O) (val : O → R) (grad : O → X)
    (c₁ c₂ αmax margin φ0 dφ0 : R) (zoomFuel : ℕ) (x d : X) :
    ℕ → Bool → R → R → R → R → ℕ → LSResult R X O
  | fuel, first, αp, φp, dφp, α, calls =>
    let x' : X := Axpy.axpy α d x
    let o' := o x'
    let φα := val o'
    let dφα := Inner.inner R (grad o') d
    if !armijoOk c₁ φ0 dφ0 α φα || (!first && decide (φp ≤ φα)) then
      lsZoomLoop o val grad c₁ c₂ margin φ0 dφ0 x d zoomFuel αp φp dφp α φα dφα (calls + 1)
    else if ROps.abs dφα ≤ c₂ * ROps.abs dφ0 then
      { α, x', o', calls := calls + 1, ok := true }
    else if 0 ≤ dφα then
      lsZoomLoop o val grad c₁ c₂ margin φ0 dφ0 x d zoomFuel α φα dφα αp φp dφp (calls + 1)
    else
      match fuel with
      | 0 => { α, x', o', calls := calls + 1, ok := false }
      | fuel + 1 =>
        if αmax ≤ α then { α, x', o', calls := calls + 1, ok := false }
        else lsBracketLoop o val grad c₁ c₂ αmax margin φ0 dφ0 zoomFuel x d fuel false α φα dφα
          (ROps.min (2 * α) αmax) (calls + 1)

/-- Strong Wolfe line search (Nocedal–Wright Algorithms 3.5 and 3.6): bracketing from `α₁ = 1`,
doubling up to `αmax = 65536`, then the zoom with the cubic interpolant of the bracket ends
(`cubicOrBisect`, bisection when the cubic minimizer is not at least `0.1` of the bracket length
from its ends). Acceptance is `armijoOk` and `|φ' α| ≤ c₂ |dφ0|`. At most `30` trials in the
bracketing and `30` in each zoom (so at most `60`), else `ok = false` with the last trial. It
requires a descent direction `dφ0 < 0`; otherwise it makes no trial (`ok = false`, `calls = 0`, the
starting point). A function unbounded below along `d` fails after the trial at `αmax`. -/
def lsStrongWolfe {O : Type} (o : X → O) (val : O → R) (grad : O → X) (c₁ c₂ : R)
    (x d : X) (o0 : O) (φ0 dφ0 : R) : LSResult R X O :=
  if dφ0 < 0 then
    lsBracketLoop o val grad c₁ c₂ 65536 0.1 φ0 dφ0 29 x d 29 true 0 φ0 dφ0 1 0
  else { α := 0, x' := x, o' := o0, calls := 0, ok := false }

/-- Dispatch on the line search of a method. -/
def lineSearch {O : Type} (o : X → O) (val : O → R) (grad : O → X) (ls : LineSearch R)
    (x d : X) (o0 : O) (φ0 dφ0 : R) : LSResult R X O :=
  match ls with
  | .fixed α => lsFixed o x d α
  | .backtracking c₁ ρ => lsBacktracking o val c₁ ρ x d o0 φ0 dφ0
  | .strongWolfe c₁ c₂ => lsStrongWolfe o val grad c₁ c₂ x d o0 φ0 dφ0

end SciLean.Impl.Optim
