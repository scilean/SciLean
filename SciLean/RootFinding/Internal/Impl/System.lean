/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.RootFinding.Types
public import SciLean.LinearAlgebra.Internal.Impl.LU

/-!
# Root finding for systems

Implementation of `Roots.newtonSystem`: damped Newton with a dense Jacobian and an LU solve
(`Impl.LinearAlgebra.LU`).
-/

@[expose] public section

namespace SciLean.Impl.Roots

open NumLean SciLean.Roots SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The outcome of the damping loop of `newtonSystem`: the accepted step `t`, the new point
`x' = x + t`, the residual and Jacobian `(fx', jx') = fjac x'` there, and the number of calls of
`fjac` that the trials took. -/
structure NewtonTrial (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The accepted step. -/
  t : R^[I]
  /-- The new point `x + t`. -/
  x' : R^[I]
  /-- `F` at the new point. -/
  fx' : R^[I]
  /-- The Jacobian at the new point. -/
  jx' : R^[I, I]
  /-- The number of calls of `fjac` made by the trials. -/
  calls : ℕ

/-- The backtracking loop of `newtonSystem` from the point `x`, with `nF = ‖F x‖`, the trial step
`t` and `fuel = maxDamping - j` halvings left, where `j` halvings have been done (structural
recursion on `fuel`). It evaluates `(F', J') := fjac (x + t)` (one call) and accepts the trial if
`‖F'‖ < nF` or if `fuel = 0`; otherwise it retries with `t` halved. So with `maxDamping = 0` the
full step is always accepted. -/
def newtonSystemDamp {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (x : R^[I]) (nF : R) (fuel : ℕ) (t : R^[I]) (calls : ℕ) :
    NewtonTrial R I :=
  let x' := x + t
  let p := fjac x'
  if ‖p.1‖₂ < nF then
    { t, x', fx' := p.1, jx' := p.2, calls := calls + 1 }
  else
    match fuel with
    | 0 => { t, x', fx' := p.1, jx' := p.2, calls := calls + 1 }
    | fuel + 1 => newtonSystemDamp fjac x nF fuel ((1 / 2 : R) • t) (calls + 1)

/-- The outer loop of `newtonSystem` after `k` accepted steps and `evals` calls of `fjac`, with
`fuel = maxIter - k` steps left (structural recursion on `fuel`), at the point `x` with
`(Fx, Jx) = fjac x`. With `nF := ‖Fx‖`: if `nF ≤ ftol`, stop with `.converged`; else if
`fuel = 0`, stop with `.maxIter`; else if `LU.factor Jx` is `none` (a zero pivot), stop with
`.singular`; otherwise solve `Δ := LU.solve lu (-Fx)`, run `newtonSystemDamp` from `Δ`, and stop
with `.converged` and the new point if the step test `0 < thr ∧ ‖t‖ ≤ thr` with
`thr := xtol + rtol * ‖x'‖` passes (zero tolerances switch it off); else continue from the new
point. The result is the current point with `fx = Fx`, `iterations = k` and `evals` as counted
(one more step adds the calls of its trials). -/
def newtonSystemLoop {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (cfg : Config R) (maxDamping : ℕ) (fuel k evals : ℕ)
    (x Fx : R^[I]) (Jx : R^[I, I]) : Result (R^[I]) :=
  let nF : R := ‖Fx‖₂
  if nF ≤ cfg.ftol then
    { x, fx := Fx, status := .converged, iterations := k, evals }
  else
    match fuel with
    | 0 => { x, fx := Fx, status := .maxIter, iterations := k, evals }
    | fuel + 1 =>
      match LU.factor Jx with
      | none => { x, fx := Fx, status := .singular, iterations := k, evals }
      | some lu =>
        let tr := newtonSystemDamp fjac x nF maxDamping (LU.solve lu (-Fx)) 0
        let thr : R := cfg.xtol + cfg.rtol * ‖tr.x'‖₂
        if decide (0 < thr) && decide (‖tr.t‖₂ ≤ thr) then
          { x := tr.x', fx := tr.fx', status := .converged, iterations := k + 1,
            evals := evals + tr.calls }
        else
          newtonSystemLoop fjac cfg maxDamping fuel (k + 1) (evals + tr.calls) tr.x' tr.fx'
            tr.jx'

/-- Damped Newton for a square system, with a dense Jacobian and an LU solve. Implements
`Roots.newtonSystem`; its docstring is the contract.

With `(Fx, Jx) := fjac x0` (one call), `newtonSystemLoop` runs from `x0` with `maxIter` as the
fuel. Each pass stops on `‖Fx‖ ≤ ftol` (`.converged`), on `k = maxIter` (`.maxIter`) and on a zero
pivot of the LU factorization of `Jx` (`.singular`), in this order. Otherwise `Δ` solves
`Jx Δ = -Fx`, and the trials `x + Δ / 2ʲ` for `j = 0, 1, …` call `fjac` until `‖F'‖ < ‖Fx‖` or
`j = maxDamping` (the full step when `maxDamping = 0`). The step test is `0 < thr ∧ ‖t‖ ≤ thr`
with `thr := xtol + rtol * ‖x'‖`, as for the scalar open methods: zero tolerances switch it off.
`iterations` counts accepted steps, `evals` counts calls of `fjac` (so `evals ≥ iterations + 1`),
and `fx` is `F` at the returned `x`. -/
def newtonSystem {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (x0 : R^[I]) (cfg : Config R := {})
    (maxDamping : ℕ := 10) : Result (R^[I]) :=
  let p := fjac x0
  newtonSystemLoop fjac cfg maxDamping cfg.maxIter 0 1 x0 p.1 p.2

end SciLean.Impl.Roots
