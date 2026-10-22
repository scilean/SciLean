module

public import SciLeanReborn.ODE.Internal.Impl.Adaptive
public import SciLeanReborn.ODE.Internal.Impl.Dense
public import SciLeanReborn.RootFinding.Internal.Impl.Bracketing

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

-- GAP(N18): the bracket test `g tᵢ ≠ 0` is an exact zero test (`req gPrev 0`); it should compare
`|gPrev|` with `machinePrec` times the scale of `g`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.ODE

open NumLean
open SciLeanReborn.ODE (Method Config Result FinalResult Status ErrorNorm)
open SciLeanReborn.Impl.LinearAlgebra (req rle)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The event check of `solveUntil`, for the in-place right-hand side `f t x dx`, the event function
`g` and the flags `reuse` (stage 0 is `f t x`) and `fsal` (the last stage is `f tNew xNew`) of the
method; its event state is `gPrev`, the value of `g` at the old point `(t, x)`. On the accepted
step to `(tNew, xNew)`, with `gNew := g tNew xNew`, a sign change is `gPrev ≠ 0` and
`gPrev * gNew ≤ 0` (the exact tests of the `solveUntil` docstring). Without one it continues with
the event state `gNew`. With one, the end derivatives of the step's Hermite interpolant are
`dxa = ks[0]` when `reuse` (and `0 < s`) and `f t x` otherwise, `dxb = ks[s-1]` when `fsal` and
`f tNew xNew` otherwise, each of the two `f` calls counted; the event time is
`tE := (Brent on τ ↦ g τ (hermite t tNew x xNew dxa dxb τ) over [t, tNew]).x` with the default
`Roots.Config` (`xtol = 0`, `rtol = 1e-12`, `maxIter = 100`), `xE := hermite … tE`, and the check
stops at `(tE, xE)` with the counted calls. The interpolant is exact at both ends (`hermite` at
`τ = t` and `τ = tNew` is `x` and `xNew`), so Brent's end values are `gPrev` and `gNew`, and an
exact zero `gNew = 0` is located at `tNew`. -/
def eventCheck {s : ℕ} (f : R → R^[I] → R^[I] → R^[I]) (g : R → R^[I] → R) (reuse fsal : Bool)
    (gPrev : R) (t : R) (x : R^[I]) (tNew : R) (xNew : R^[I]) (ks : Vector (R^[I]) s) :
    EventStep R (R^[I]) R :=
  let gNew := g tNew xNew
  -- GAP(N18): `req gPrev 0` should be `|gPrev| ≤ machinePrec * (the scale of g)`
  if !req gPrev 0 && rle (gPrev * gNew) 0 then
    let (dxa, na) : R^[I] × ℕ :=
      if reuse then (if hs : 0 < s then (ks[0], 0) else (f t x 0, 1)) else (f t x 0, 1)
    let (dxb, nb) : R^[I] × ℕ :=
      if fsal then (if hs : 0 < s then (ks[s - 1], 0) else (f tNew xNew 0, 1))
      else (f tNew xNew 0, 1)
    let tE := (Roots.brent (fun τ => g τ (hermite t tNew x xNew dxa dxb τ)) t tNew).x
    .stop tE (hermite t tNew x xNew dxa dxb tE) (na + nb)
  else .continue gNew

/-- Final-state `solveUntil` for an in-place right-hand side: the implementation of
`ODE.solveUntilFinalInPlace`, whose docstring is the contract. It is `solveFinalInPlaceWith` with
`eventCheck` (flags `reuse = firstStageIsDerivative` and `fsal = isFsal`, as in `adaptiveSolve`)
and the initial event state `g t0 x0`. -/
def solveUntilFinalInPlace (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (g : R → R^[I] → R) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R (R^[I])) :
    FinalResult R (R^[I]) :=
  solveFinalInPlaceWith f t0 t1 x0 method cfg errNorm
    (eventCheck f g (firstStageIsDerivative method.tableau) (isFsal method)) (g t0 x0)

/-- `solve` stopped at the first sign change of `g`: the implementation of `ODE.solveUntil`, whose
docstring is the contract. It is `solveWith` with `eventCheck` (flags `reuse =
firstStageIsDerivative` and `fsal = isFsal`, as in `adaptiveSolve`) and the initial event state
`g t0 x0`. At an event the located point is pushed last, with the uncounted `dxs` entry `f tE xE`.
-/
def solveUntil (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (g : R → R^[I] → R)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R (R^[I])) : Result R (R^[I]) :=
  solveWith f t0 t1 x0 method cfg errNorm
    (eventCheck (fun t x _ => f t x) g (firstStageIsDerivative method.tableau) (isFsal method))
    (g t0 x0)

end SciLeanReborn.Impl.ODE
