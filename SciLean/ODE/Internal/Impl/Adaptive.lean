module

public import SciLean.ODE.Internal.Impl.Control
public import SciLean.ODE.Internal.Impl.Attempt
public import SciLean.ODE.Internal.Impl.Fixed

/-!
# ODE: the adaptive loop

One in-place loop, `adaptiveLoop`, serves the adaptive solvers. It implements the rules of the
`ODE.solve` docstring. It is generic in the attempt kernel (`attemptEmbedded` or `attemptDoubling`,
with their scratch: `Unit` or the extra buffer `aux`), in an observer of the accepted steps,
with the signature of `fixedLoop`'s observer, so that `fixedStore` can serve as the storing one,
and in an event check with its state (`EventStep`), which may stop the loop after an accepted
step. `adaptiveRun` chooses the initial step and runs the loop, `adaptiveSolve` chooses the kernel
and allocates the buffers. The wrappers `solveWith` (storing, the observer `fixedStore`) and
`solveFinalInPlaceWith` (the unit observer) are generic in the check and its initial state;
`solve` and `solveFinalInPlace` are their instances with `noEvent`, which never stops, and
`solveUntil` is the instance with the sign-change test.

One iteration of `adaptiveLoop` from `(t, x)` with the controller's step size `|h|`:
1. No attempt left (fuel `0`): stop with `.maxSteps`.
2. `|h| < cfg.minStep`: stop with `.stepTooSmall`. `h = 0`, or `h` or a time is `NaN`: stop with
   `.nonFinite`. The test is
  on the controller's `|h|`, before
   the last step is shortened, as in SciPy.
3. `h = dir · |h|`. If `t + h` reaches or passes `t1` in the direction (`dir · (t + h − t1) ≥ 0`),
   `h = t1 − t` and the step is the last one.
4. If stage 0 is reused (`c₀ = 0`) and `ks[0]` is stale, `ks[0] := f t x`.
5. The attempt gives `x'` and the estimate `e`; `err = errNorm.eval cfg.rtol cfg.atol x x' e`.
6. Accepted iff `err ≤ 1`. The observer sees `t`, `x` and the stages. `steps + 1`. The new time
   `tNew` is `t1` for the last step and `t + h` otherwise. The event check sees its state, the old
   point `(t, x)`, the new point `(tNew, x')` and the stages of the attempt (so `ks[0] = f t x`
   when stage 0 is reused, and `ks[s-1] = f tNew x'` for FSAL). If it stops at `(tE, xE)` with `n`
   extra calls of `f`, the loop ends there with `.event`, `evals + n` and `fresh = false`.
   Otherwise it continues with the new event state: the last step stops with `.success`;
   `x := x'` by swapping buffers: the old state becomes the stage-argument buffer. FSAL methods
   swap `ks[0]` and `ks[s-1]`, so `ks[0]` is `f` at the new point; for the others `ks[0]` is
   stale. The next `|h|` is `capStep cfg (|h| · stepFactor ctl rejected err)` and the rejection
   flag is cleared.
7. Rejected: the same point is retried with `|h| := capStep cfg (|h| · stepFactor ctl rejected
   err)`, and the rejection flag is set.

In 6 and 7, `|h|` is the size of the attempted step, `|t1 − t|` for a shortened last step, as in
SciPy's `RK45`. The event check in 6 is the only place where `solveUntil` differs from `solve`.

## The `evals` rule

`solve` and `solveFinal` count the calls of `f` as follows:
* `t0 = t1`: no call.
* Otherwise, if `cfg.initStep = 0`: `f t0 x0` and the probe of `initialStep`, 2 calls, even when
  `cfg.maxSteps = 0`. When `c₀ = 0`, `f t0 x0` is `ks[0]` of the first attempt.
* `f tᵢ xᵢ` once for each point from which an attempt is made, when stage 0 is reused (`c₀ = 0`)
  and neither FSAL nor the initial step provided it. A retry after a rejection reuses it.
* Per attempt, the kernel's count: embedded `s − 1` with reuse and `s` without; doubling `3s − 2`
  with reuse and `3s` without.
* Calls made only for `dxs` are never counted.

So `dopri5` with the automatic initial step has `evals = 2 + 6 · (accepted + rejected)`, which is
SciPy RK45's `nfev`.

A stop of the event check adds its own count `n` (the calls of `f` made to locate the event).

## Buffers

`solveFinalInPlace` allocates the buffers once: one per stage, the stage argument and the error
estimate, plus `aux` on the doubling path; `x0` is consumed as the state. The only other
allocation is `f t0 x0` for a tableau without stages (`s = 0`) and the automatic initial step.
The loop threads the buffers uniquely, so the steps allocate nothing beyond what `f` allocates.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean
open SciLean.ODE (Tableau Method Config Result FinalResult Status ErrorNorm)
open SciLean.Impl.LinearAlgebra (req reqStrict)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- `ks[0] := f t x`, computed into the buffer of slot `0` (the stage vector is unchanged when
`s = 0`). The buffer is taken out of `ks` while `f` writes into it, as in `stagesLoop`, so that it
stays unique. One call of `f` when `0 < s`. -/
def evalFirst {s : ℕ} (f : R → X → X → X) (t : R) (x : X)
    (ks : Vector X s) : Vector X s :=
  if hs : 0 < s then
    let (k0, ks) := ks.swapAt 0 x hs
    ks.set 0 (f t x k0) hs
  else ks

/-- Swaps the buffers `ks[0]` and `ks[s-1]`: after an accepted step of an FSAL method, the last
stage `f (t + h) x'` becomes the first stage of the next step. -/
def swapFirstLast {s : ℕ} (ks : Vector X s) : Vector X s :=
  if hs : 0 < s then ks.swap 0 (s - 1) hs (Nat.sub_lt hs Nat.one_pos) else ks

/-- What the event check of the adaptive loop returns after an accepted step. -/
inductive EventStep (R X ε : Type) where
  /-- No event in the step: the event state at the new point. -/
  | continue (ev : ε)
  /-- Stop at the located point `(t, x)`, with the number of extra calls of `f` made to locate
  it. `located` is false if the location met a `NaN`, which reports `.nonFinite`, not `.event`. -/
  | stop (t : R) (x : X) (evals : ℕ) (located : Bool)

/-- Whether the run has broken down: the step size `habs` or the distance from `t` to `t1` is `NaN`,
or the step size is `0`, which only happens when every smaller step was rejected too. -/
@[inline] def badStep (t t1 habs : R) : Bool :=
  ROps.isNaN habs || ROps.isNaN (t1 - t) || reqStrict habs 0

/-- The status of a run from `t0 = t1`, which takes no step: `.nonFinite` for a state that is not
finite. The tolerances `1` give a positive scale, so that only such a state makes the norm `NaN`. -/
@[inline] def emptyStatus {X : Type} (errNorm : ErrorNorm R X) (x0 : X) : Status :=
  if ROps.isNaN (errNorm.eval 1 1 x0 x0 x0) then .nonFinite else .success

/-- The event check that never stops (`solve`, `solveFinalInPlace`). -/
def noEvent {X : Type} {s : ℕ} : Unit → R → X → R → X → Vector X s → EventStep R X Unit :=
  fun _ _ _ _ _ _ => .continue ()

/-- What the adaptive loop ends with: the result (the time, the state, the status and the counts),
the observer state, the stage buffers and whether `ks[0]` holds `f` at the end point `(t, x)`
(`fresh`: then the storing solver takes the end derivative from it instead of calling `f`). -/
structure AdaptiveEnd (R X σ : Type) (s : ℕ) where
  /-- The result of the solve (without the arrays). -/
  result : FinalResult R X
  /-- The final observer state. -/
  acc : σ
  /-- The stage buffers at the end. -/
  ks : Vector X s
  /-- Whether `ks[0] = f t x` at the end point (and `0 < s`). -/
  fresh : Bool

/-- The adaptive loop, at most `fuel` attempts left, implementing the module docstring's
iteration and the rules of the `ODE.solve` docstring. The constants are the in-place right-hand
side `f t x dx`, the attempt kernel `attempt t h x ks arg err scratch`, which returns
`(ks, x', e, scratch)` with `x'` in the buffer `arg`, its count of `f` calls `attemptEvals`, the
observer `record`, `cfg`, the controller `ctl`, the end `t1`, the direction `dir`, whether stage 0
is reused (`reuse`: `c₀ = 0`, the kernel then expects `ks[0] = f t x`) and whether the method is
FSAL (`fsal`), and the event check `check ev t x tNew xNew ks`, called on each accepted step after
the observer with the event state, the old and the new point and the stages of the attempt; it
continues with a new event state or stops the loop at a located point (`.event`, its extra calls
added to `evals`, `fresh = false`). The state is the point `(t, x)`, the controller's step size `habs` (positive), the
stage buffers `ks`, the stage-argument buffer `arg`, the error buffer `err`, the kernel's
`scratch`, whether `ks[0]` holds `f t x` (`fresh`), whether a step was rejected since the last
accepted one (`rejected`), the counts `steps` and `evals`, the observer state `acc` and the event state `ev`. The
observer `record acc t x ks` is called on each accepted step with its start point and its stages,
before the state is replaced; nothing else depends on it. Returns the result (the time, the state,
the status and the counts), the observer state, the stage buffers and whether `ks[0]` holds `f` at
the end point (`AdaptiveEnd`; after the last accepted step of an FSAL method the buffers are swapped
too, so that `ks[0]` is the last stage `f (t + h) x'`, taken at `t + h ≈ t1`). -/
def adaptiveLoop {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → EventStep R X ε)
    (cfg : Config R) (errNorm : ErrorNorm R X) (ctl : Controller R) (t1 dir : R)
    (reuse fsal : Bool) :
    (fuel : ℕ) → (t : R) → (x : X) → (habs : R) → Vector X s → (arg err : X) → α →
      (fresh rejected : Bool) → (steps evals : ℕ) → σ → ε → AdaptiveEnd R X σ s
  | 0, t, x, _, ks, _, _, _, fresh, _, steps, evals, acc, _ =>
    { result := { t, x, status := .maxSteps, steps, evals }, acc, ks, fresh }
  | fuel + 1, t, x, habs, ks, arg, err, scratch, fresh, rejected, steps, evals, acc, ev =>
    -- A `NaN` step size or time can never recover. A step size of `0` would be accepted with no
    -- error and stay `0`, recording the same point again until the budget runs out.
    if decide (habs < cfg.minStep) || badStep t t1 habs then
      { result := { t, x, status := if badStep t t1 habs then .nonFinite else .stepTooSmall,
                    steps, evals }, acc, ks, fresh }
    else
      let h : R := dir * habs
      let last : Bool := decide (0 ≤ dir * (t + h - t1))
      let h : R := if last then t1 - t else h
      let (ks, evals) :=
        if reuse && !fresh then (evalFirst f t x ks, evals + 1) else (ks, evals)
      let (ks, xNew, err, scratch) := attempt t h x ks arg err scratch
      let evals := evals + attemptEvals
      let errn : R := errNorm.eval cfg.rtol cfg.atol x xNew err
      let habs := capStep cfg (ROps.abs h * stepFactor ctl rejected errn)
      if errn ≤ 1 then
        let acc := record acc t x ks
        let steps := steps + 1
        match check ev t x (if last then t1 else t + h) xNew ks with
        | .stop tE xE n located =>
          { result := { t := tE, x := xE, status := if located then .event else .nonFinite, steps,
                        evals := evals + n }, acc, ks,
            fresh := false }
        | .continue ev =>
          let ks := if fsal then swapFirstLast ks else ks
          if last then
            { result := { t := t1, x := xNew, status := .success, steps, evals }, acc, ks,
              fresh := fsal }
          else
            adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal fuel
              (t + h) xNew habs ks x err scratch fsal false steps evals acc ev
      else
        adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal fuel t x
          habs ks xNew err scratch reuse true steps evals acc ev

/-- The adaptive solve from `t0 ≠ t1` with the given attempt kernel and observer: chooses the
initial step and runs `adaptiveLoop` with `cfg.maxSteps` attempts. With `cfg.initStep = 0` it is
`initialStep` (controller order `q`), from `f t0 x0` computed into `ks[0]` (into a new buffer when
`s = 0`) and the buffers `arg` and `err`, 2 calls of `f`; `ks[0]` then holds `f t0 x0`, which the
first attempt reuses when `reuse`. Otherwise it is `capStep cfg |cfg.initStep|`, with no call.
The buffers `ks`, `arg`, `err`, `scratch` and the state `x0` are passed on uniquely; the loop
starts with the observer state `acc` and the event state `ev`. -/
def adaptiveRun [CopyInto X] {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → EventStep R X ε)
    (cfg : Config R) (errNorm : ErrorNorm R X) (q : ℕ) (t0 t1 : R) (x0 : X)
    (reuse fsal : Bool) (ks : Vector X s)
    (arg err : X) (scratch : α) (acc : σ) (ev : ε) : AdaptiveEnd R X σ s :=
  let ctl : Controller R := Controller.ofOrder q
  let dir : R := stepDir t0 t1
  if reqStrict cfg.initStep 0 then
    let ks := evalFirst f t0 x0 ks
    let f0 : X := if hs : 0 < s then ks[0] else f t0 x0 0
    let (habs, arg, err) := initialStep f cfg errNorm q t0 t1 x0 f0 arg err
    adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal
      cfg.maxSteps t0 x0 habs ks arg err scratch reuse false 0 2 acc ev
  else
    let habs := capStep cfg (ROps.abs cfg.initStep)
    adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal
      cfg.maxSteps t0 x0 habs ks arg err scratch false false 0 0 acc ev

/-- The calls of `f` per attempt of an embedded pair with `s` stages: `s − 1` when stage 0 is
reused, else `s`. -/
def embeddedEvals (s : ℕ) (reuse : Bool) : ℕ := if reuse then s - 1 else s

/-- The calls of `f` per attempt of step doubling with `s` stages: `3s − 2` when stage 0 is
reused, else `3s`. -/
def doublingEvals (s : ℕ) (reuse : Bool) : ℕ := if reuse then 3 * s - 2 else 3 * s

/-- The factor `2ᵖ / (2ᵖ − 1)` of the step doubling estimate of order `p`, as `stepErrorDoubling`
computes it. -/
def doublingFactor (p : ℕ) : R :=
  let p2 : R := (((2 : ℕ) ^ p : ℕ) : R)
  p2 / (p2 - 1)

/-- The adaptive solve from `t0 ≠ t1` for the in-place right-hand side `f t x dx`, with the
observer `record` and its initial state `acc` and the event check `check` and its initial state
`ev`: chooses the attempt kernel and runs `adaptiveRun`.
The buffers are allocated once: one per stage, the stage argument and the error estimate, and
`aux` for step doubling; `x0` is consumed as the state. The constants (the controller order, the
weights `e = b − b̂` or the doubling factor, whether stage 0 is reused, whether the method is FSAL,
the kernel's count of `f` calls) are computed once. The embedded pair is used when the tableau
has `bHat`, step doubling otherwise. `solveFinalInPlaceWith` runs it with the unit observer and
`solveWith` with `fixedStore`. -/
def adaptiveSolve [CopyInto X] {σ ε : Type} (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (record : σ → R → X → Vector X method.stages → σ) (acc : σ)
    (check : ε → R → X → R → X → Vector X method.stages → EventStep R X ε)
    (ev : ε) : AdaptiveEnd R X σ method.stages :=
  let tab := method.tableau
  let reuse : Bool := firstStageIsDerivative tab
  let fsal : Bool := isFsal method
  let q : ℕ := controlOrder method
  let ks : Vector X method.stages := Vector.replicate method.stages 0
  match tab.bHat with
  | some bHat =>
    let e : R^[method.stages] := tab.b - bHat
    let i0 : ℕ := if reuse then 1 else 0
    let attempt := fun (t h : R) (x : X) ks arg err (u : Unit) =>
      let (ks, xNew, err) := attemptEmbedded tab e f t h x i0 ks arg err
      (ks, xNew, err, u)
    adaptiveRun f attempt (embeddedEvals method.stages reuse) record check cfg errNorm q t0 t1 x0
      reuse fsal ks 0 0 () acc ev
  | none =>
    let fac : R := doublingFactor method.order
    let attempt := fun (t h : R) (x : X) ks arg err (aux : X) =>
      attemptDoubling tab fac f t h x reuse ks arg err aux
    adaptiveRun f attempt (doublingEvals method.stages reuse) record check cfg errNorm q t0 t1 x0
      reuse fsal ks 0 0 (0 : X) acc ev

/-- Final-state adaptive solve for an in-place right-hand side with the event check `check` and
its initial state `ev0`. `t0 = t1` returns `x0` at `t0` with `.success`, no step and no call (the
check is not called). Otherwise it is `adaptiveSolve` with the unit observer: the buffers are
allocated once, `x0` is consumed as the state and the constants are computed once. -/
def solveFinalInPlaceWith [CopyInto X] {ε : Type} (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (check : ε → R → X → R → X → Vector X method.stages → EventStep R X ε)
    (ev0 : ε) : FinalResult R X :=
  if reqStrict t0 t1 then
    { t := t0, x := x0, status := emptyStatus errNorm x0, steps := 0, evals := 0 }
  else
    (adaptiveSolve f t0 t1 x0 method cfg errNorm
      (fun (acc : Unit) (_ : R) (_ : X) (_ : Vector X method.stages) => acc) ()
      check ev0).result

/-- Final-state adaptive solve for an in-place right-hand side: the implementation of
`ODE.solveFinalInPlace`, whose docstring is the contract (with the rules of `ODE.solve` and the
`evals` rule of the module docstring). It is `solveFinalInPlaceWith` with `noEvent`. -/
def solveFinalInPlace [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) :
    FinalResult R X :=
  solveFinalInPlaceWith f t0 t1 x0 method cfg errNorm noEvent ()

/-- Storing adaptive solve with the event check `check` and its initial state `ev0`. It is
`adaptiveSolve` (the set-up of `solveFinalInPlaceWith`) with the wrapper `fun t x _ => f t x` and
the storing observer `fixedStore f useFirst`, `useFirst = firstStageIsDerivative method.tableau`,
which pushes the start point of every accepted step to `ts`, `xs` and `dxs`; so the final state is
that of `solveFinalInPlaceWith` (the observer does not influence the loop). After the loop the end
point `(t, x)` is pushed (the located point after a stop of the check), with `dx = ks[0]` when that
holds `f t x` (`fresh`: after an FSAL step, where it is the last stage `f (t + h) x'` taken at
`t + h ≈ t1`, or after a rejection) and with one extra call `f t x` otherwise, not counted in
`evals`. `t0 = t1` gives `ts = #[t0]`, `xs = #[x0]`, `dxs = #[f t0 x0]` (uncounted), `.success`, no
step and no call counted (the check is not called). -/
def solveWith [CopyInto X] {ε : Type} (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R)
    (cfg : Config R) (errNorm : ErrorNorm R X)
    (check : ε → R → X → R → X → Vector X method.stages → EventStep R X ε)
    (ev0 : ε) : Result R X :=
  if reqStrict t0 t1 then
    { t := t0, x := x0, ts := #[t0], xs := #[x0], dxs := #[f t0 x0],
      status := emptyStatus errNorm x0, steps := 0, evals := 0 }
  else
    let useFirst : Bool := firstStageIsDerivative method.tableau
    let init : Array R × Array X × Array X := (#[], #[], #[])
    let e := adaptiveSolve (fun t x _ => f t x) t0 t1 x0 method cfg errNorm (fixedStore f useFirst)
      init check ev0
    let r := e.result
    let dx : X :=
      if hs : 0 < method.stages then (if e.fresh then e.ks[0] else f r.t r.x) else f r.t r.x
    { t := r.t, x := r.x, ts := e.acc.1.push r.t, xs := e.acc.2.1.push r.x,
      dxs := e.acc.2.2.push dx, status := r.status, steps := r.steps, evals := r.evals }

/-- Storing adaptive solve: the implementation of `ODE.solve`, whose docstring is the contract (with
the `evals` rule of the module docstring). It is `solveWith` with `noEvent`, the copies by value
(`CopyInto.byValue`: the pure solver has no `CopyInto`).

The rules:

Adaptive solve of `x' = f t x`, `x t0 = x0` from `t0` to `t1`; `t1 < t0` integrates backwards.
Steps have the sign of `t1 - t0`; the bounds below are on `|h|`.
* Initial step `cfg.initStep`, or if it is `0` chosen from the scale of `x0` and `f t0 x0` (one
  extra `f` call), with the error norm `errNorm` in place of the norm of the heuristic.
* A step is accepted iff `errorNorm cfg x x' (stepError …) errNorm ≤ 1`, `x' = step …`; a
  rejected step is retried from the same point. The next `h` is `h * clamp (0.9 * err ^ (-1/q)) 0.2 10`, with
  `q = p` for a method with an embedded solution and `q = p + 1` for step doubling (`-1/5` for
  `dopri5`, `tsit5`, `rk4`), `p = method.order`; `err = 0` (an exact step) gives the factor `10`
  (not `0 ^ (-1/q) = 0` of ℝ); the factor is `≤ 1` right after a rejection; then `h` is capped by
  `cfg.maxStep` if positive.
* A step that would pass `t1` is shortened to end exactly at `t1`.
* The first stage of a step is `f tᵢ xᵢ`, which is also the `dxs` entry of that point.
  `dopri5`, `tsit5` are FSAL: their last stage is `f` at the new point, the next first stage; the
  other methods compute it as the first stage of the next step.
* Status: `.success` at `t1` (also for `t0 = t1`, with no step), `.maxSteps` after `cfg.maxSteps`
  attempted (accepted or rejected) steps, `.stepTooSmall` when `|h| < cfg.minStep` is asked for.
* `evals` counts the calls of `f` the integration needs: the stages (a stage shared with the next
  step or the `dxs` entry counts once), the initial step choice and the rejected steps. The calls
  made only to fill the last `dxs` entry (the end point of a method that is not FSAL, `x0` when no
  step is taken) are not counted, so that `solveFinal` reports the same `evals`.
The error test is `errNorm`, by default `ErrorNorm.Default` (`wrms` at `R^[I]`, products and nested
tensors: states with flat storage). A state without flat storage passes it explicitly,
`errNorm := ErrorNorm.normwise`. -/
def solve (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R) (cfg : Config R)
    (errNorm : ErrorNorm R X) : Result R X :=
  letI : CopyInto X := CopyInto.byValue X
  solveWith f t0 t1 x0 method cfg errNorm noEvent ()

end SciLean.Impl.ODE
