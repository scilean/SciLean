/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Impl.Adaptive
public import SciLean.ODE.Internal.Impl.Dense
public import SciLean.RootFinding.Internal.Impl.Bracketing

/-!
# ODE: events

`solveUntil` is `solve` with an event check on each accepted step. The check `eventCheck` carries
the value of the event function `g` at the current accepted point as its event state, and looks
for a sign change of `g` between the old and the new point. On a sign change it locates the root of
`τ ↦ g τ (hermite … τ)`, the event function along the cubic Hermite interpolant of the step, by
Brent, and stops the loop there: the located point is the last entry of the arrays. The solvers
`solveUntil` and `solveUntilFinalInPlace` are the two wrappers `solveWith` and
`solveFinalInPlaceWith` of the adaptive loop with this check; everything else (steps, buffers,
`evals`) is `solve`'s.

The interpolant needs the derivatives at the ends of the step, which the stages of the attempt
hold: `ks[0] = f t x` when stage 0 is reused (`c₀ = 0`) and `ks[s-1] = f tNew xNew` for an FSAL
method. Otherwise they cost one call of `f` each, into a new buffer; those calls are the `n` of
`EventStep.stop` and are added to `evals`. The check allocates only at an event.

The bracket test `g tᵢ ≠ 0` compares `|gPrev|` with `machinePrec` times the scale of `g`, here
`max |gPrev| |gNew|`.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean
open SciLean.ODE (Method Config Result FinalResult Status ErrorNorm)
open SciLean.Impl.LinearAlgebra (isTiny)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- The event check of `solveUntil`, for the in-place right-hand side `f t x dx`, the event function
`g` and the flags `reuse` (stage 0 is `f t x`) and `fsal` (the last stage is `f tNew xNew`) of the
method; its event state is `gPrev`, the value of `g` at the old point `(t, x)`. On the accepted
step to `(tNew, xNew)`, with `gNew := g tNew xNew`: if `gNew` is not finite the sign test cannot be
trusted, so it stops there with `.nonFinite`. Otherwise a sign change is `gPrev ≠ 0` and
`gPrev * gNew ≤ 0` (the exact tests of the `solveUntil` docstring). Without one it continues with
the event state `gNew`. With one, the end derivatives of the step's Hermite interpolant are
`dxa = ks[0]` when `reuse` (and `0 < s`) and `f t x` otherwise, `dxb = ks[s-1]` when `fsal` and
`f tNew xNew` otherwise, each of the two `f` calls counted; the event time is
`tE := (Brent on τ ↦ g τ (hermite t tNew x xNew dxa dxb τ) over [t, tNew]).x` with the default
`Roots.Config` (`xtol = 0`, `rtol = 1e-12`, `maxIter = 100`), `xE := hermite … tE`, and the check
stops at `(tE, xE)` with the counted calls, with `.nonFinite` if Brent met a `NaN` and `.event`
otherwise. The interpolant is exact at both ends (`hermite` at
`τ = t` and `τ = tNew` is `x` and `xNew`), so Brent's end values are `gPrev` and `gNew`, and an
exact zero `gNew = 0` is located at `tNew`. -/
def eventCheck {s : ℕ} (f : R → X → X → X) (g : R → X → R) (reuse fsal : Bool)
    (gPrev : R) (t : R) (x : X) (tNew : R) (xNew : X) (ks : Vector X s) :
    EventStep R X R :=
  let gNew := g tNew xNew
  if !ROps.isFinite gNew then .stop tNew xNew 0 false
  else if !isTiny gPrev (ROps.max (ROps.abs gPrev) (ROps.abs gNew)) && decide (gPrev * gNew ≤ 0)
  then
    let (dxa, na) : X × ℕ :=
      if reuse then (if hs : 0 < s then (ks[0], 0) else (f t x 0, 1)) else (f t x 0, 1)
    let (dxb, nb) : X × ℕ :=
      if fsal then (if hs : 0 < s then (ks[s - 1], 0) else (f tNew xNew 0, 1))
      else (f tNew xNew 0, 1)
    let r := Roots.brent (fun τ => g τ (hermite t tNew x xNew dxa dxb τ)) t tNew
    .stop r.x (hermite t tNew x xNew dxa dxb r.x) (na + nb) (r.status != .nonFinite)
  else .continue gNew

/-- Final-state `solveUntil` for an in-place right-hand side: the implementation of
`ODE.solveUntilFinalInPlace`, whose docstring is the contract. It is `solveFinalInPlaceWith` with
`eventCheck` (flags `reuse = firstStageIsDerivative` and `fsal = isFsal`, as in `adaptiveSolve`)
and the initial event state `g t0 x0`. -/
def solveUntilFinalInPlace [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (g : R → X → R) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) :
    FinalResult R X :=
  solveFinalInPlaceWith f t0 t1 x0 method cfg errNorm
    (eventCheck f g (firstStageIsDerivative method.tableau) (isFsal method)) (g t0 x0)

/-- `solve` stopped at the first sign change of `g`: the implementation of `ODE.solveUntil`, whose
docstring is the contract. It is `solveWith` with `eventCheck` (flags `reuse =
firstStageIsDerivative` and `fsal = isFsal`, as in `adaptiveSolve`) and the initial event state
`g t0 x0`, the copies by value (`CopyInto.byValue`). At an event the located point is pushed last, with
the uncounted `dxs` entry `f tE xE`.

`solve`, checking after each accepted step `(tᵢ, xᵢ) → (tᵢ₊₁, xᵢ₊₁)` for a sign change of the
event function: `g tᵢ xᵢ ≠ 0` and `g tᵢ xᵢ * g tᵢ₊₁ xᵢ₊₁ ≤ 0`. Then it locates the root of
`t ↦ g t (r.eval t)` on that step by Brent and stops with status `.event`, the located point being
the last entry of `ts`/`xs` (and `t`, `x`). `evals` counts as in `solve`, plus the end derivatives
of the Hermite interpolant used for the location; the `dxs` entry of the located point is not
counted. The error test is `errNorm`, as in `solve`.
-/
def solveUntil (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) : Result R X :=
  letI : CopyInto X := CopyInto.byValue X
  solveWith f t0 t1 x0 method cfg errNorm
    (eventCheck (fun t x _ => f t x) g (firstStageIsDerivative method.tableau) (isFsal method))
    (g t0 x0)

end SciLean.Impl.ODE
