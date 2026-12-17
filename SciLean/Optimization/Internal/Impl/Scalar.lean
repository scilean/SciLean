/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# One-dimensional minimization

Implementations of `minimize1D` and `goldenSection`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Optim

open NumLean SciLean.Optim SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The step from the best point `x` by `d`, of length at least `tol1`: `x + d` if `d ≥ 0`, else
`x - d`, with `|d|` replaced by `tol1` if it is smaller. -/
def brentStepTo (x d tol1 : R) : R :=
  if d < 0 then x - ROps.max (ROps.abs d) tol1 else x + ROps.max (ROps.abs d) tol1

/-- The trial point of Brent's minimizer on the bracket `[a, b]` with best point `x`, the two
previous best points `w`, `v` (values `fx`, `fw`, `fv` of `f` there), the step `e` before the last
one and the last step `d`; `tol1` is the minimum step and `gs = (3 - √5) / 2`. Returns the trial
point and the new `e` and `d` (SciPy `_minimize_scalar_bounded`, Brent 1973 `localmin`).

If `|e| > tol1`, the parabola through `(x, fx)`, `(w, fw)`, `(v, fv)` gives a step `p / q`, which is
accepted if it lies inside the bracket and is smaller than half the step before last
(`|p| < |q e| / 2`, `q (a - x) < p < q (b - x)`); if it brings the trial point within `2 tol1` of an
end of the bracket the step is `tol1` towards the midpoint. Otherwise the step is a golden-section
step `gs * e₁` into the larger part, `e₁ = a - x` if `x` is in the right half and `b - x` if not.
Every step has length at least `tol1`. -/
def brentTrial (gs tol1 a b x w v fx fw fv e d : R) : R × R × R :=
  let xm := (a + b) / 2
  let e₁ := if xm ≤ x then a - x else b - x
  let d₁ := gs * e₁
  let r := (x - w) * (fx - fv)
  let q := (x - v) * (fx - fw)
  let p := (x - v) * q - (x - w) * r
  let q₂ := 2 * (q - r)
  let p' := if 0 < q₂ then -p else p
  let q' := ROps.abs q₂
  if decide (tol1 < ROps.abs e) && decide (ROps.abs p' < ROps.abs (q' * e / 2)) && decide (q' * (a - x) < p') &&
      decide (p' < q' * (b - x)) then
    let u := x + p' / q'
    let d₂ := if decide (u - a < 2 * tol1) || decide (b - u < 2 * tol1) then
      (if xm < x then -tol1 else tol1) else p' / q'
    (brentStepTo x d₂ tol1, d, d₂)
  else
    (brentStepTo x d₁ tol1, e₁, d₁)

/-- The bracket update of Brent's minimizer (`Theory.Optim.brentMinUpdate` at `ℝ`) on the bracket
`[a, b]`, best point `x` and trial point `u`, with `fu = f u` and `fx = f x`: the new `a`, `b` and
best point. A trial point with `f u ≤ f x` becomes the best point and `x` the endpoint on its side
(`b` if `u < x`, else `a`); a worse one becomes the endpoint on its side (`a` if `u < x`, else `b`).
-/
def brentBracket (a b x u fu fx : R) : R × R × R :=
  if fu ≤ fx then (if u < x then (a, x, u) else (x, b, u))
  else (if u < x then (u, b, x) else (a, u, x))

/-- The loop of Brent's minimizer on the bracket `[a, b]` with best point `x`, the previous best
points `w`, `v` and their values `fx = f x`, `fw`, `fv`, the steps `e`, `d`, after `k` iterations
and with `fuel = maxIter - k` iterations left (structural recursion on `fuel`, so that `Spec` can
unfold it). Each pass first tests the bracket width: it stops with `.converged` if
`b - a ≤ xtol + rtol * |x|`, with `x` and `fx`; else with `.maxIter` if `fuel = 0`; else it takes
the trial point of `brentTrial` with `tol1 = (xtol + rtol * |x|) / 4`, clamps it into `[a, b]` by
`ROps.max a (ROps.min b u)`, evaluates `f` there once, and updates the state: if `u = x` (`req`) the bracket
and the best point stay; else the bracket and the best point follow `brentBracket`, and `w`, `v`
follow Brent's bookkeeping (an improvement shifts `x → w → v`; a worse `u` replaces `w` if
`fu ≤ fw` or `w = x`, else `v` if `fu ≤ fv` or `v = x` or `v = w`). The result has
`evals = k + 1`. -/
def minimize1DLoop (f : R → R) (xtol rtol gs : R) (fuel k : ℕ) (a b x w v fx fw fv e d : R) :
    Result R R :=
  let tol := xtol + rtol * ROps.abs x
  if b - a ≤ tol then
    { x := x, f := fx, status := .converged, iterations := k, evals := k + 1 }
  else
    match fuel with
    | 0 => { x := x, f := fx, status := .maxIter, iterations := k, evals := k + 1 }
    | fuel + 1 =>
      let t := brentTrial gs (tol / 4) a b x w v fx fw fv e d
      let u := ROps.max a (ROps.min b t.1)
      let fu := f u
      if req u x then
        minimize1DLoop f xtol rtol gs fuel (k + 1) a b x w v fu fw fv t.2.1 t.2.2
      else
        let br := brentBracket a b x u fu fx
        if fu ≤ fx then
          minimize1DLoop f xtol rtol gs fuel (k + 1) br.1 br.2.1 br.2.2 x w fu fx fw t.2.1 t.2.2
        else if decide (fu ≤ fw) || req w x then
          minimize1DLoop f xtol rtol gs fuel (k + 1) br.1 br.2.1 br.2.2 u w fx fu fw t.2.1 t.2.2
        else if decide (fu ≤ fv) || req v x || req v w then
          minimize1DLoop f xtol rtol gs fuel (k + 1) br.1 br.2.1 br.2.2 w u fx fw fu t.2.1 t.2.2
        else
          minimize1DLoop f xtol rtol gs fuel (k + 1) br.1 br.2.1 br.2.2 w v fx fw fv t.2.1 t.2.2

/-- Minimize `f : R → R` on `[a, b]` by Brent's method. Implements `Optim.minimize1D`; its
docstring is the contract.

Brent's `fminbnd` (golden section with parabolic interpolation; MATLAB `fminbnd`, SciPy
`_minimize_scalar_bounded`, Brent 1973 `localmin`). The endpoints are ordered first (`a ≤ b` is not
required). The first point is `x = a + c (b - a)` with `c = (3 - √5) / 2`, and `f` is evaluated
there. Each pass of `minimize1DLoop` then: with `x` the best point, if `b - a ≤ xtol + rtol * |x|`
(the bracket width) it stops with `.converged`, the best point `x` and `f x`; else if no iteration
is left (`iterations = maxIter`) it stops with `.maxIter`; else it evaluates `f` at one trial
point. The trial point (`brentTrial`) is the parabolic step if Brent's acceptance tests pass, else
a golden step into the larger part, at least `tol1 = (xtol + rtol * |x|) / 4` from `x` (so Brent's
own end condition `max (x - a) (b - x) ≤ 2 tol1` implies the width test); it is clamped into
`[a, b]` by `ROps.max a (ROps.min b u)`. The bracket and the best point are updated by `brentBracket`
(`u` becomes the best point if `f u ≤ f x`, and the old `x` or `u` becomes the endpoint on its
side); if the clamped `u` equals `x` they stay unchanged (this needs zero tolerances). The counts
are `evals = iterations + 1`: one evaluation at the first point and one per iteration, even for
`u = x`. -/
def minimize1D (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8) (maxIter : ℕ := 500) :
    Result R R :=
  let lo := ROps.min a b
  let hi := ROps.max a b
  let gs : R := (3 - ROps.sqrt (5 : R)) / 2
  let x := lo + gs * (hi - lo)
  let fx := f x
  minimize1DLoop f xtol rtol gs maxIter 0 lo hi x x x fx fx fx 0 0

/-- The golden-section loop on the bracket `[a, b]` with interior points `c = b - (b - a) * ip` and
`d = a + (b - a) * ip` and cached values `fc = f c`, `fd = f d`, after `k` steps and with
`fuel = maxIter - k` steps left (structural recursion on `fuel`, so that `Spec` can unfold it).
Each pass takes the better interior point `x` (`c` if `fc < fd`, else `d`). It stops with
`.converged` if `b - a ≤ xtol + rtol * |x|`, else with `.maxIter` if `fuel = 0`, else takes a step
with one new evaluation of `f`: if `fc < fd` the bracket becomes `[a, d]`, the old `c` becomes the
right interior point and the new left one is computed by the formula; otherwise the bracket becomes
`[c, b]`, the old `d` becomes the left interior point and the new right one is computed. The result
is `x` and `fc` or `fd` with `iterations = k`. -/
def goldenSectionLoop (f : R → R) (ip xtol rtol : R) (fuel k : ℕ) (a b c fc d fd : R) :
    Result R R :=
  let useC := decide (fc < fd)
  let x := if useC then c else d
  let fx := if useC then fc else fd
  if b - a ≤ xtol + rtol * ROps.abs x then
    { x := x, f := fx, status := .converged, iterations := k, evals := k + 2 }
  else
    match fuel with
    | 0 => { x := x, f := fx, status := .maxIter, iterations := k, evals := k + 2 }
    | fuel + 1 =>
      if useC then
        let c' := d - (d - a) * ip
        goldenSectionLoop f ip xtol rtol fuel (k + 1) a d c' (f c') c fc
      else
        let d' := c + (b - c) * ip
        goldenSectionLoop f ip xtol rtol fuel (k + 1) c b d fd d' (f d')

/-- Golden-section search on `[a, b]`. Implements `Optim.goldenSection`; its docstring is the
contract.

The endpoints are ordered first (`a ≤ b` is not required). With `ip := (√5 - 1) / 2 = 1/φ`, the
interior points are `c = b - (b - a) * ip` and `d = a + (b - a) * ip`, and each step reuses one of
them (see `goldenSectionLoop`), so `f` is evaluated twice at the start and once per step: `evals =
iterations + 2`. Each pass first takes `x`, the better interior point (`c` if `f c < f d`, else
`d`), and then: if `b - a ≤ xtol + rtol * |x|` it stops with `.converged`; else if no iteration is
left (`iterations = maxIter`) it stops with `.maxIter`; else it takes a step, which shrinks the
bracket by `ip`. The result is `x` and `f x`. -/
def goldenSection (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8)
    (maxIter : ℕ := 500) : Result R R :=
  let lo := ROps.min a b
  let hi := ROps.max a b
  let ip : R := (ROps.sqrt (5 : R) - 1) / 2
  let c := hi - (hi - lo) * ip
  let d := lo + (hi - lo) * ip
  goldenSectionLoop f ip xtol rtol maxIter 0 lo hi c (f c) d (f d)

end SciLean.Impl.Optim
