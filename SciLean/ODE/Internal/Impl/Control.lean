/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Impl.Error
public import SciLean.ODE.Internal.Impl.Fixed
public import SciLean.ODE.ErrorNorm
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: the pieces of the step size control

The scalar and one-vector pieces of the adaptive loop, each implementing a rule of the docstring of
`ODE.solve`: whether a method is FSAL (`isFsal`), the order `q` of the controller (`controlOrder`),
the controller itself (`Controller`, `stepFactor`), the cap on the step (`capStep`), the direction
of integration (`stepDir`) and the initial step (`initialStep`, SciPy's `select_initial_step`).
The loop that uses them is in a later module.

All comparisons are `<`, `≤`, `req`, `ROps.min`, `ROps.max` and `ROps.abs`, and the literals
are hoisted out of the computation.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean
open SciLean.ODE (Tableau Method Config ErrorNorm)
open SciLean.Impl.LinearAlgebra (req isTiny)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- Whether the tableau `tab` has the first-same-as-last shape: `0 < s`, `c₀ = 0`, `c_{s-1} = 1`,
`b_{s-1} = 0` and `a_{s-1,j} = b_j` for every `j < s - 1`, by exact comparison. Then the last stage
is `f` at the new point, the first stage of the next step. These are exact identities of a table
(`a` is read at the pairs `(s - 1, j)`, as in `stages`). Implements the FSAL rule of the
`ODE.solve` docstring. -/
def fsalReady {s : ℕ} (tab : Tableau R s) : Bool :=
  if hs : 0 < s then
    let last : ℕ := s - 1
    have hl : last < s := Nat.sub_lt hs Nat.one_pos
    let head : Bool :=
      req (tab.c.get ⟨0, hs⟩) 0 && req (tab.c.get ⟨last, hl⟩) 1 && req (tab.b.get ⟨last, hl⟩) 0
    Id.run do
      let mut ok : Bool := head
      for_all_fast hj : j in 0...last do
        have hj' : j < s := Nat.lt_trans (Std.Rco.mem_iff.mp hj).2 hl
        ok := ok && req (tab.a.get (⟨last, hl⟩, ⟨j, hj'⟩)) (tab.b.get ⟨j, hj'⟩)
      return ok
  else false

/-- Whether `solve` reuses the last stage of a step as the first stage of the next: the method is
`.dopri5` or `.tsit5` and its tableau is `fsalReady`. Implements the FSAL rule of the `ODE.solve`
docstring (`dopri5`, `tsit5` are FSAL, every other method, including an FSAL-shaped `custom`
tableau, is not). The shape is checked at run time, so that reusing the last stage as the next
first stage is correct by construction and the Spec needs no theorem about the `tsit5`
coefficients (owner's decision, ODE plan, Phase 1); for the two methods the check always holds. -/
def isFsal (method : Method R) : Bool :=
  (match method with
    | .dopri5 => true
    | .tsit5 => true
    | _ => false) && fsalReady method.tableau

/-- The order `q` of the step size controller: `p = method.order` for a method with an embedded
solution (`bHat` of the tableau), `p + 1` for step doubling. Implements the `q` of the
step-size rule of the `ODE.solve` docstring (`5` for `dopri5`, `tsit5`, `rk4`). -/
def controlOrder (method : Method R) : ℕ :=
  match method.tableau.bHat with
  | some _ => method.order
  | none => method.order + 1

/-- The constants of the step size controller, built once per solve from the order `q`
(`Controller.ofOrder`). Implements the step-size rule of the `ODE.solve` docstring: the next step
is `h * clamp (safety * err ^ expo) facMin facMax`. -/
structure Controller (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The safety factor, `0.9`. -/
  safety : R
  /-- The smallest factor, `0.2`. -/
  facMin : R
  /-- The largest factor, `10`. -/
  facMax : R
  /-- The exponent `-1/q` of the error norm. -/
  expo : R

/-- The controller of order `q`: `safety = 0.9`, `facMin = 0.2`, `facMax = 10`, `expo = -1/q`
(`ODE.solve` docstring, step-size rule; the constants are those of SciPy's `RK45`). -/
def Controller.ofOrder (q : ℕ) : Controller R :=
  let safety : R := 0.9
  let facMin : R := 0.2
  let facMax : R := 10
  { safety, facMin, facMax, expo := -1 / (q : R) }

/-- The factor by which the step size changes after a step with error norm `err`
(`ODE.solve` docstring, step-size rule): `facMin` for a `NaN` error, `facMax` for an exact step
`err = 0` (not
`0 ^ expo = 0` of ℝ), else `clamp (safety * err ^ expo) facMin facMax`; at most `1` when `rejected`
(a step was rejected since the last accepted one). -/
def stepFactor (ctl : Controller R) (rejected : Bool) (err : R) : R :=
  let fac : R :=
    -- A `NaN` error is not an exact step: shrink as much as allowed, so that a step that left the
    -- domain of `f` can recover.
    if ROps.isNaN err then ctl.facMin
    -- `err` is already relative to the tolerances, so its scale is `1`
    else if isTiny err 1 then ctl.facMax
    else ROps.min (ROps.max (ctl.safety * ROps.pow err ctl.expo) ctl.facMin) ctl.facMax
  if rejected then ROps.min 1 fac else fac

/-- The step size `habs` capped by `cfg.maxStep` if that is positive (`ODE.solve` docstring,
step-size rule: "then `h` is capped by `cfg.maxStep` if positive"). -/
def capStep (cfg : Config R) (habs : R) : R :=
  if 0 < cfg.maxStep then ROps.min habs cfg.maxStep else habs

/-- The direction of integration, the sign of the steps: `1` if `t0 < t1`, else `-1`
(`ODE.solve` docstring: "steps have the sign of `t1 - t0`"; `t0 = t1` takes no step). -/
def stepDir (t0 t1 : R) : R :=
  if t0 < t1 then 1 else -1

/-- The initial step `|h|` of the `ODE.solve` docstring when `cfg.initStep = 0`: SciPy 1.16's
`select_initial_step` (Hairer–Nørsett–Wanner I, §II.4), for the in-place right-hand side
`f t x dx`, controller order `q` and `f0 = f t0 x0`. With the error norm `errNorm` (at the
scale `atol + rtol |x0|`, for `x = xNew = x0`): `d0 = ‖x0‖`, `d1 = ‖f0‖`, `h0 = 0.01 d0 / d1` (`1e-6` if `d0` or `d1`
is below `1e-5`) at most `|t1 - t0|`; one Euler step of size `h0` in the direction of `t1`, with
the one extra call `f1 = f (t0 + dir h0) (x0 + dir h0 f0)`, gives `d2 = ‖f1 - f0‖ / h0`; then
`h1 = (0.01 / max d1 d2) ^ (1/q)` (`max 1e-6 (1e-3 h0)` if both are `0`), and the result is
`min (100 h0) h1 |t1 - t0|` capped by `capStep`. Hairer's `1e-5`, `1e-6`, `0.01`, `100`, `1e-3`
are parameters of the heuristic, like the controller's `0.9`, `0.2`, `10`, not rounding guards,
and are kept as SciPy has them so that step counts can be compared with SciPy. Requires
`t0 ≠ t1`. The temporaries are written into the caller's buffers `arg` (the Euler point) and `err`
(then `f1 - f0`), which are returned for reuse: no allocation, and the stage buffers are not
touched. -/
def initialStep [CopyInto X] (f : R → X → X → X) (cfg : Config R) (errNorm : ErrorNorm R X)
    (q : ℕ) (t0 t1 : R) (x0 f0 arg err : X) : R × X × X :=
  let tiny : R := 1e-5
  let h0tiny : R := 1e-6
  let ratio : R := 0.01
  let hundred : R := 100
  let milli : R := 1e-3
  let span : R := ROps.abs (t1 - t0)
  let d0 : R := errNorm.eval cfg.rtol cfg.atol x0 x0 x0
  let d1 : R := errNorm.eval cfg.rtol cfg.atol x0 x0 f0
  let h0 : R := if decide (d0 < tiny) || decide (d1 < tiny) then h0tiny else ratio * d0 / d1
  let h0 : R := ROps.min h0 span
  let dh : R := stepDir t0 t1 * h0
  let arg := Axpy.axpy dh f0 (CopyInto.copyInto x0 arg)
  let err := f (t0 + dh) arg err
  let err := Axpy.axpy (-1 : R) f0 err
  let d2 : R := errNorm.eval cfg.rtol cfg.atol x0 x0 err / h0
  let h1 : R :=
    -- The Euler probe can leave the domain of `f` although `f0` is finite: start small instead.
    if ROps.isFinite d1 && !ROps.isFinite d2 then ROps.max h0tiny (h0 * milli)
    else if ROps.max d1 d2 ≤ Impl.LinearAlgebra.machineEps then ROps.max h0tiny (h0 * milli)
    else ROps.pow (ratio / ROps.max d1 d2) (1 / (q : R))
  (capStep cfg (ROps.min (ROps.min (hundred * h0) h1) span), arg, err)

end SciLean.Impl.ODE
