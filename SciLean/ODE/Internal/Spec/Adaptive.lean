module

public import SciLean.ODE.Internal.Impl.Adaptive
public import SciLean.ODE.Internal.Spec.Attempt
public import SciLean.ODE.Internal.Spec.Control
public import SciLean.ODE.Internal.Spec.Fixed
public import SciLean.ODE.Internal.Spec.Step
public import SciLean.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the adaptive loop, structurally

What `Impl.ODE.adaptiveLoop` does: the loop returns the same result whatever its observer does,
the storing observer adds one entry to each array per accepted step, `.success` is only returned
at the time `t1`, and at `R := ℝ` every accepted step is a `step` that passed the error test and the
accepted times move strictly from `t0` towards `t1`. The structural statements are at a general
`R` and state `X` (`[AddGroupOps X] [SMul R X] [Axpy R X]`, an arbitrary error norm); the chain and
time statements at `ℝ` and a general `X` with the Mathlib structure of the one-step Spec. The
generic statements hold for every event check and event state; the `ℝ` instances are for `noEvent`
(`solve`), where the check never stops.

* `adaptiveLoop_record`: the result, the stage buffers and the `fresh` flag do not depend on the
  observer or its state (induction on the fuel, like `fixedLoop_fst_record`); `adaptiveRun_record`
  and `adaptiveSolve_record` lift it.
* `adaptiveLoop_inv`: an invariant of the observer state that each recorded step maintains holds at
  the end, indexed by the number of accepted steps (a stop of the event check also records and
  counts its step); `solve_sizes` uses it for the three arrays of `fixedStore`.
* `adaptiveLoop_success`: a loop that returns `.success` returns the time `t1`.
* `solveWith_of_ne`, `solveWith_of_eq`, `solveFinalInPlaceWith_of_ne`,
  `solveFinalInPlaceWith_of_eq`: the wrappers through the projections of the loop's result;
  `solve_of_ne`, `solve_of_eq`, `solveFinalInPlace_of_ne`, `solveFinalInPlace_of_eq` are their
  `noEvent` instances.
* `solveFinal_eq`, `solve_sizes`, `solve_success_end`: the base statements, at a general `R`
  (`solve_success_end_of_req` with the hypothesis that `reqStrict t0 t1` means `t0 = t1`, which
  `reqStrict_real` gives at `ℝ`: `solve_success_end`).
* `LoopPreserves`, `adaptiveLoop_induct`, `adaptiveRun_induct`: the induction principle of the
  loop, for a predicate of the point, the step size, the stages, the `fresh` flag and the observer
  state that one iteration preserves, including a stop of the event check at a located point.
* `AcceptedChain`, `StoreChain`, `AttemptContract`, `loopPreserves_storeChain`: at `ℝ`, the stored
  points followed by the current point form a chain of accepted steps (each a `step` over
  `tᵢ₊₁ − tᵢ` with `errorNorm ≤ 1`), and a valid `ks[0]` is `f t x`; every iteration preserves it
  for a kernel with the contract of `Spec/Attempt.lean`. `adaptiveRun_storeChain` and
  `adaptiveSolve_storeChain` lift it (both kernels meet the contract), and `solve_accepted` is the
  base statement.
* `StoreDxs`, `loopPreserves_storeDxs`, `adaptiveRun_storeDxs`, `adaptiveSolve_storeDxs`: the same
  induction with the stored derivatives: `dxs[j] = fp ts[j] xs[j]` (the observer pushes `ks[0]`
  only when stage 0 is reused, where it is `fp t x`), and `solve_dxs` is the statement for `solve`,
  the end point included.
* `LoopPreservesUntil`, `adaptiveLoop_induct_until`, `adaptiveRun_induct_until`: the induction
  principle with a separate end predicate, for invariants that hold only while the loop runs; the
  end predicate must also hold at a located event point (`LoopPreserves` is the special case
  `loopPreservesUntil_of_loopPreserves`).
* `TimeChain`, `time_step`, `loopPreservesUntil_time`: at `ℝ`, while the loop runs the step size is
  positive (`Spec/Control.lean`), the time is strictly before `t1` in the direction `stepDir t0 t1`
  and the stored times followed by it start at `t0`, lie in `Set.uIcc t0 t1` and move strictly
  towards `t1`; `adaptiveRun_timeChain`, `adaptiveSolve_timeChain` lift it and
  `solve_ts_strictMono` is the base statement.
-/

@[expose] public section

namespace SciLean.Spec.ODE

open NumLean SciLean.ODE
open SciLean.Impl.LinearAlgebra (req reqStrict)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

section Structural

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-! ### Independence of the observer -/

omit [AddGroupOps X] [SMul R X] [Axpy R X] in
/-- Everything `adaptiveLoop` returns except the observer state (the result, the stage buffers and
the `fresh` flag) does not depend on the observer or on its initial state.
Proof: routine (induction on the fuel; the observer only feeds its own state). -/
theorem adaptiveLoop_record {s : ℕ} {α σ σ' ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (record' : σ' → R → X → Vector X s → σ')
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool) (fuel : ℕ)
    (t : R) (x : X) (habs : R) (ks : Vector X s) (arg err : X) (scratch : α)
    (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) (acc' : σ') (ev : ε) :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal
      fuel t x habs ks arg err scratch fresh rejected steps evals acc ev
    let b := Impl.ODE.adaptiveLoop f attempt attemptEvals record' check cfg errNorm ctl t1 dir reuse fsal
      fuel t x habs ks arg err scratch fresh rejected steps evals acc' ev
    a.result = b.result ∧ a.ks = b.ks ∧ a.fresh = b.fresh := by
  induction fuel generalizing t x habs ks arg err scratch fresh rejected steps evals acc acc' ev with
  | zero => simp [Impl.ODE.adaptiveLoop]
  | succ fuel ih =>
    simp only [Impl.ODE.adaptiveLoop]
    split_ifs <;> (try split) <;> first | exact ih .. | simp

omit [AddGroupOps X] [SMul R X] [Axpy R X] in
/-- An invariant `P` of the observer state, indexed by the number of accepted steps, that each
recorded step maintains, holds at the end of the loop, with the number of accepted steps of the
result (also after a stop of the event check, which comes after the observer and `steps + 1`).
Proof: routine (induction on the fuel; only the accepted branches call the observer). -/
theorem adaptiveLoop_inv {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool)
    (P : σ → ℕ → Prop) (hP : ∀ acc n t x ks, P acc n → P (record acc t x ks) (n + 1)) (fuel : ℕ)
    (t : R) (x : X) (habs : R) (ks : Vector X s) (arg err : X) (scratch : α)
    (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) (ev : ε) (h0 : P acc steps) :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal
      fuel t x habs ks arg err scratch fresh rejected steps evals acc ev
    P a.acc a.result.steps := by
  induction fuel generalizing t x habs ks arg err scratch fresh rejected steps evals acc ev with
  | zero => simpa [Impl.ODE.adaptiveLoop] using h0
  | succ fuel ih =>
    simp only [Impl.ODE.adaptiveLoop]
    split_ifs <;> (try split) <;>
      first
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h0
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ (hP _ _ _ _ _ h0)
      | exact hP _ _ _ _ _ h0
      | simpa using h0

omit [AddGroupOps X] [SMul R X] [Axpy R X] in
/-- A loop that returns `.success` returns the time `t1`, whatever the event check (a stop returns
`.event`).
Proof: routine (induction on the fuel; `.success` is only produced by the accepted last step,
whose new time is `t1`). -/
theorem adaptiveLoop_success {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool) (fuel : ℕ)
    (t : R) (x : X) (habs : R) (ks : Vector X s) (arg err : X) (scratch : α)
    (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) (ev : ε) :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal
      fuel t x habs ks arg err scratch fresh rejected steps evals acc ev
    a.result.status = .success → a.result.t = t1 := by
  induction fuel generalizing t x habs ks arg err scratch fresh rejected steps evals acc ev with
  | zero => dsimp only; intro h; simp [Impl.ODE.adaptiveLoop] at h
  | succ fuel ih =>
    simp only [Impl.ODE.adaptiveLoop]
    split_ifs <;> (try split) <;> intro h <;>
      first
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h
      | rfl
      | (simp at h; done)
      | (split at h <;> simp at h)

/-! ### The set-up: `adaptiveRun` and `adaptiveSolve` -/

omit [SMul R X] in
/-- `adaptiveRun` returns the same result, stage buffers and `fresh` flag whatever the observer.
Proof: routine (both branches run `adaptiveLoop`; `adaptiveLoop_record`). -/
theorem adaptiveRun_record [ci : CopyInto X] {s : ℕ} {α σ σ' ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (record' : σ' → R → X → Vector X s → σ')
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (q : ℕ) (t0 t1 : R) (x0 : X) (reuse fsal : Bool) (ks : Vector X s)
    (arg err : X) (scratch : α) (acc : σ) (acc' : σ') (ev : ε) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record check cfg errNorm q t0 t1 x0 reuse fsal ks
      arg err scratch acc ev
    let b := Impl.ODE.adaptiveRun f attempt attemptEvals record' check cfg errNorm q t0 t1 x0 reuse fsal ks
      arg err scratch acc' ev
    a.result = b.result ∧ a.ks = b.ks ∧ a.fresh = b.fresh := by
  simp only [Impl.ODE.adaptiveRun]
  split_ifs <;> exact adaptiveLoop_record ..

omit [SMul R X] in
/-- The invariant of `adaptiveLoop_inv` for `adaptiveRun`, which starts with no accepted step.
Proof: routine. -/
theorem adaptiveRun_inv [ci : CopyInto X] {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (q : ℕ) (t0 t1 : R) (x0 : X) (reuse fsal : Bool) (ks : Vector X s)
    (arg err : X) (scratch : α) (acc : σ) (ev : ε) (P : σ → ℕ → Prop)
    (hP : ∀ acc n t x ks, P acc n → P (record acc t x ks) (n + 1)) (h0 : P acc 0) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record check cfg errNorm q t0 t1 x0 reuse fsal ks
      arg err scratch acc ev
    P a.acc a.result.steps := by
  simp only [Impl.ODE.adaptiveRun]
  split_ifs <;> exact adaptiveLoop_inv _ _ _ _ _ _ _ _ _ _ _ _ P hP _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0

omit [SMul R X] in
/-- `adaptiveRun` returns `.success` only at the time `t1`. Proof: routine. -/
theorem adaptiveRun_success [ci : CopyInto X] {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (q : ℕ) (t0 t1 : R) (x0 : X) (reuse fsal : Bool) (ks : Vector X s)
    (arg err : X) (scratch : α) (acc : σ) (ev : ε) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record check cfg errNorm q t0 t1 x0 reuse fsal ks
      arg err scratch acc ev
    a.result.status = .success → a.result.t = t1 := by
  simp only [Impl.ODE.adaptiveRun]
  split_ifs <;> apply adaptiveLoop_success

/-- `adaptiveSolve` returns the same result, stage buffers and `fresh` flag whatever the observer.
Proof: routine (`adaptiveRun_record` in both branches of the kernel choice). -/
theorem adaptiveSolve_record [ci : CopyInto X] {σ σ' ε : Type} (f : R → X → X → X) (t0 t1 : R)
    (x0 : X) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (record : σ → R → X → Vector X method.stages → σ)
    (record' : σ' → R → X → Vector X method.stages → σ') (acc : σ) (acc' : σ')
    (check : ε → R → X → R → X → Vector X method.stages →
      Impl.ODE.EventStep R X ε) (ev : ε) :
    let a := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm record acc check ev
    let b := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm record' acc' check ev
    a.result = b.result ∧ a.ks = b.ks ∧ a.fresh = b.fresh := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split <;> exact adaptiveRun_record ..

/-- The invariant of `adaptiveLoop_inv` for `adaptiveSolve`. Proof: routine. -/
theorem adaptiveSolve_inv [ci : CopyInto X] {σ ε : Type} (f : R → X → X → X) (t0 t1 : R)
    (x0 : X) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (record : σ → R → X → Vector X method.stages → σ) (acc : σ)
    (check : ε → R → X → R → X → Vector X method.stages →
      Impl.ODE.EventStep R X ε) (ev : ε) (P : σ → ℕ → Prop)
    (hP : ∀ acc n t x ks, P acc n → P (record acc t x ks) (n + 1)) (h0 : P acc 0) :
    let a := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm record acc check ev
    P a.acc a.result.steps := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split <;> exact adaptiveRun_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P hP h0

/-- `adaptiveSolve` returns `.success` only at the time `t1`. Proof: routine. -/
theorem adaptiveSolve_success [ci : CopyInto X] {σ ε : Type} (f : R → X → X → X) (t0 t1 : R)
    (x0 : X) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (record : σ → R → X → Vector X method.stages → σ) (acc : σ)
    (check : ε → R → X → R → X → Vector X method.stages →
      Impl.ODE.EventStep R X ε) (ev : ε) :
    let a := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm record acc check ev
    a.result.status = .success → a.result.t = t1 := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split <;> apply adaptiveRun_success

/-! ### `solve` and `solveFinalInPlace` through the loop -/

/-- The storing observer's state after `n` accepted steps: three arrays of size `n`. -/
def StoreSizes {σ' : Type} (acc : Array R × Array σ' × Array σ') (n : ℕ) : Prop :=
  acc.1.size = n ∧ acc.2.1.size = n ∧ acc.2.2.size = n

/-- `Impl.ODE.solveWith` for `t0 ≠ t1` (`reqStrict t0 t1` false) in terms of the projections of the
loop's result: `adaptiveSolve` with the observer `fixedStore` and the event check, with the end
point pushed. Proof: `rfl` after the `if`. -/
theorem solveWith_of_ne [ci : CopyInto X] {ε : Type} (f : R → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (check : ε → R → X → R → X → Vector X method.stages →
      Impl.ODE.EventStep R X ε) (ev0 : ε) (h : ¬ reqStrict t0 t1 = true) :
    Impl.ODE.solveWith f t0 t1 x0 method cfg errNorm check ev0 =
      let e := Impl.ODE.adaptiveSolve (fun t x _ => f t x) t0 t1 x0 method cfg errNorm
        (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
        ((#[], #[], #[]) : Array R × Array X × Array X) check ev0
      let r := e.result
      let dx : X :=
        if hs : 0 < method.stages then (if e.fresh then e.ks[0] else f r.t r.x) else f r.t r.x
      { t := r.t, x := r.x, ts := e.acc.1.push r.t, xs := e.acc.2.1.push r.x,
        dxs := e.acc.2.2.push dx, status := r.status, steps := r.steps, evals := r.evals } := by
  unfold Impl.ODE.solveWith
  simp only [Bool.not_eq_true] at h
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `Impl.ODE.solveWith` for `t0 = t1` (`reqStrict t0 t1` true): the one-point arrays. Proof: `rfl`
after the `if`. -/
theorem solveWith_of_eq [ci : CopyInto X] {ε : Type} (f : R → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (check : ε → R → X → R → X → Vector X method.stages →
      Impl.ODE.EventStep R X ε) (ev0 : ε) (h : reqStrict t0 t1 = true) :
    Impl.ODE.solveWith f t0 t1 x0 method cfg errNorm check ev0 =
      { t := t0, x := x0, ts := #[t0], xs := #[x0], dxs := #[f t0 x0],
        status := Impl.ODE.emptyStatus errNorm x0, steps := 0, evals := 0 } := by
  unfold Impl.ODE.solveWith
  simp only [h, ↓reduceIte]

/-- `Impl.ODE.solveFinalInPlaceWith` for `t0 ≠ t1` is the result of `adaptiveSolve` with the unit
observer and the event check. Proof: `rfl` after the `if`. -/
theorem solveFinalInPlaceWith_of_ne [ci : CopyInto X] {ε : Type} (f : R → X → X → X) (t0 t1 : R)
    (x0 : X) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (check : ε → R → X → R → X → Vector X method.stages →
      Impl.ODE.EventStep R X ε) (ev0 : ε) (h : ¬ reqStrict t0 t1 = true) :
    Impl.ODE.solveFinalInPlaceWith f t0 t1 x0 method cfg errNorm check ev0 =
      (Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm
        (fun (acc : Unit) (_ : R) (_ : X) (_ : Vector X method.stages) => acc) ()
        check ev0).result := by
  unfold Impl.ODE.solveFinalInPlaceWith
  simp only [Bool.not_eq_true] at h
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `Impl.ODE.solveFinalInPlaceWith` for `t0 = t1`. Proof: `rfl` after the `if`. -/
theorem solveFinalInPlaceWith_of_eq [ci : CopyInto X] {ε : Type} (f : R → X → X → X) (t0 t1 : R)
    (x0 : X) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (check : ε → R → X → R → X → Vector X method.stages →
      Impl.ODE.EventStep R X ε) (ev0 : ε) (h : reqStrict t0 t1 = true) :
    Impl.ODE.solveFinalInPlaceWith f t0 t1 x0 method cfg errNorm check ev0 =
      { t := t0, x := x0, status := Impl.ODE.emptyStatus errNorm x0, steps := 0, evals := 0 } := by
  unfold Impl.ODE.solveFinalInPlaceWith
  simp only [h, ↓reduceIte]

/-- `Impl.ODE.solve` for `t0 ≠ t1` (`reqStrict t0 t1` false) in terms of the projections of the loop's
result: the storing solver is `adaptiveSolve` with the copies by value, the observer `fixedStore`
and `noEvent`, with the end point pushed. Proof: routine (`solveWith_of_ne`). -/
theorem solve_of_ne (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R)
    (cfg : Config R) (errNorm : ErrorNorm R X) (h : ¬ reqStrict t0 t1 = true) :
    Impl.ODE.solve f t0 t1 x0 method cfg errNorm =
      letI : CopyInto X := CopyInto.byValue X
      let e := Impl.ODE.adaptiveSolve (fun t x _ => f t x) t0 t1 x0 method cfg errNorm
        (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
        ((#[], #[], #[]) : Array R × Array X × Array X) Impl.ODE.noEvent ()
      let r := e.result
      let dx : X :=
        if hs : 0 < method.stages then (if e.fresh then e.ks[0] else f r.t r.x) else f r.t r.x
      { t := r.t, x := r.x, ts := e.acc.1.push r.t, xs := e.acc.2.1.push r.x,
        dxs := e.acc.2.2.push dx, status := r.status, steps := r.steps, evals := r.evals } :=
  solveWith_of_ne (ci := CopyInto.byValue X) f t0 t1 x0 method cfg errNorm _ () h

/-- `Impl.ODE.solve` for `t0 = t1` (`reqStrict t0 t1` true): the one-point arrays. Proof: routine
(`solveWith_of_eq`). -/
theorem solve_of_eq (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R)
    (cfg : Config R) (errNorm : ErrorNorm R X) (h : reqStrict t0 t1 = true) :
    Impl.ODE.solve f t0 t1 x0 method cfg errNorm =
      { t := t0, x := x0, ts := #[t0], xs := #[x0], dxs := #[f t0 x0],
        status := Impl.ODE.emptyStatus errNorm x0, steps := 0, evals := 0 } :=
  solveWith_of_eq (ci := CopyInto.byValue X) f t0 t1 x0 method cfg errNorm _ () h

/-- `Impl.ODE.solveFinalInPlace` for `t0 ≠ t1` is the result of `adaptiveSolve` with the unit
observer and `noEvent`. Proof: routine (`solveFinalInPlaceWith_of_ne`). -/
theorem solveFinalInPlace_of_ne [ci : CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) (h : ¬ reqStrict t0 t1 = true) :
    Impl.ODE.solveFinalInPlace f t0 t1 x0 method cfg errNorm =
      (Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm
        (fun (acc : Unit) (_ : R) (_ : X) (_ : Vector X method.stages) => acc) ()
        Impl.ODE.noEvent ()).result :=
  solveFinalInPlaceWith_of_ne f t0 t1 x0 method cfg errNorm _ () h

/-- `Impl.ODE.solveFinalInPlace` for `t0 = t1`. Proof: routine (`solveFinalInPlaceWith_of_eq`). -/
theorem solveFinalInPlace_of_eq [ci : CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) (h : reqStrict t0 t1 = true) :
    Impl.ODE.solveFinalInPlace f t0 t1 x0 method cfg errNorm =
      { t := t0, x := x0, status := Impl.ODE.emptyStatus errNorm x0, steps := 0, evals := 0 } :=
  solveFinalInPlaceWith_of_eq f t0 t1 x0 method cfg errNorm _ () h

/-- The final-state adaptive solver is the storing one without its arrays: all five fields agree
(`evals` counts only the calls the integration needs, not the calls for `dxs`). The observer of
the loop does not influence the result, and the two solvers copy differently (the in-place one with
the `CopyInto` of the state, the pure one by value), which is the same copy by `copyInto_ext`.
Proof: routine (`adaptiveSolve_record`, `copyInto_ext`; the other fields by unfolding). -/
theorem solveFinal_eq [ci : CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) :
    Impl.ODE.solveFinalInPlace (fun t x _ => f t x) t0 t1 x0 method cfg errNorm =
      (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).final := by
  by_cases h : reqStrict t0 t1 = true
  · rw [solveFinalInPlace_of_eq _ _ _ _ _ _ _ h, solve_of_eq _ _ _ _ _ _ _ h]
    rfl
  · rw [solveFinalInPlace_of_ne _ _ _ _ _ _ _ h, solve_of_ne _ _ _ _ _ _ _ h]
    have e : CopyInto.byValue X = ci :=
      copyInto_ext _ _
    rw [e]
    exact (adaptiveSolve_record (fun t x _ => f t x) t0 t1 x0 method cfg errNorm _ _ _ _ _ _).1

/-- `ts`, `xs` and `dxs` of `solve` have `steps + 1` entries: the storing observer adds one entry
to each array per accepted step, the loop adds one to `steps`, and the end point is pushed.
Proof: routine (`adaptiveSolve_inv` with `StoreSizes`, `Array.size_push`). -/
theorem solve_sizes (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R)
    (cfg : Config R) (errNorm : ErrorNorm R X) (r : Result R X)
    (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size := by
  subst hr
  by_cases h : reqStrict t0 t1 = true
  · rw [solve_of_eq _ _ _ _ _ _ _ h]
    simp
  · rw [solve_of_ne _ _ _ _ _ _ _ h]
    have key := adaptiveSolve_inv (ci := CopyInto.byValue X) (fun t x _ => f t x) t0 t1 x0
      method cfg errNorm
      (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
      ((#[], #[], #[]) : Array R × Array X × Array X) Impl.ODE.noEvent ()
      (fun acc n => StoreSizes acc n)
      (fun acc n t x ks hn => by
        obtain ⟨h1, h2, h3⟩ := hn
        simp [StoreSizes, Impl.ODE.fixedStore, h1, h2, h3])
      (by simp [StoreSizes])
    obtain ⟨h1, h2, h3⟩ := key
    simp only [Array.size_push, h1, h2, h3, and_self]

/-- A `solve` that ends in `.success` ends exactly at `t1`, with the last accepted point: `.success`
is only returned after an accepted last step, whose new time is `t1` itself (or for `t0 = t1`,
without a step), and `solve` pushes `(t, x)` last. With the hypothesis that
`reqStrict t0 t1` means `t0 = t1` (`reqStrict_real`).
Proof: routine (`adaptiveSolve_success`, `Array.back!` of a `push`). -/
theorem solve_success_end_of_req [Inhabited R] [Inhabited X] (f : R → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X)
    (hreq : reqStrict t0 t1 = true → t0 = t1) (r : Result R X)
    (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg errNorm) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! := by
  subst hr
  by_cases h : reqStrict t0 t1 = true
  · rw [solve_of_eq _ _ _ _ _ _ _ h]
    simp [hreq h]
  · rw [solve_of_ne _ _ _ _ _ _ _ h] at hsucc ⊢
    have ht := adaptiveSolve_success (ci := CopyInto.byValue X) (fun t x _ => f t x) t0 t1 x0 method cfg errNorm
      (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
      ((#[], #[], #[]) : Array R × Array X × Array X) Impl.ODE.noEvent () hsucc
    simp [ht]

/-- `solve_success_end_of_req` at `ℝ`, where `reqStrict t0 t1` means `t0 = t1` (`reqStrict_real`). Proof:
routine. -/
theorem solve_success_end [Inhabited X] [SMul ℝ X] [Axpy ℝ X] (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg errNorm) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  solve_success_end_of_req f t0 t1 x0 method cfg errNorm
    (fun h => by simpa [Spec.LinearAlgebra.reqStrict_real, Spec.LinearAlgebra.isTiny_real] using h) r hr hsucc

/-! ### Induction over the iterations -/

/-- One iteration of `adaptiveLoop` preserves the predicate `P t x habs ks fresh acc` of the
point, the controller's step size, the stage buffers, the `fresh` flag and the observer state.
From a state satisfying `P` with `¬ |h| < minStep`, the iteration makes the attempt with the step
`h` (`dir · |h|`, or `t1 − t` for the last step, `last`) from the stages `ks₁` (`ks[0] := f t x`
first when it is reused and stale); then `P` must hold at the new point (`t1` for the last step,
`t + h` otherwise) when the error test passes, and at the same point with `fresh := reuse` when it
fails, with the next step size `habs'`. When the error test passes and the event check stops at a
located point, `P` must hold there for some step size, with the stages of the attempt and
`fresh = false`. The buffers, the scratch, the rejection flag and the event state are arbitrary
(`P` does not see the event state). -/
def LoopPreserves {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool)
    (P : R → X → R → Vector X s → Bool → σ → Prop) : Prop :=
  ∀ t x habs ks fresh acc (ev : ε) (rejected : Bool) (arg err : X) (scratch : α),
    P t x habs ks fresh acc → ¬ habs < cfg.minStep →
    let last : Bool := decide (0 ≤ dir * (t + dir * habs - t1))
    let h : R := if last then t1 - t else dir * habs
    let ks₁ := if (reuse && !fresh) = true then Impl.ODE.evalFirst f t x ks else ks
    let r := attempt t h x ks₁ arg err scratch
    let errn : R := errNorm.eval cfg.rtol cfg.atol x r.2.1 r.2.2.1
    let habs' := Impl.ODE.capStep cfg (ROps.abs h * Impl.ODE.stepFactor ctl rejected errn)
    (decide (errn ≤ 1) = true →
      P (if last then t1 else t + h) r.2.1 habs'
        (if fsal then Impl.ODE.swapFirstLast r.1 else r.1) fsal (record acc t x r.1)) ∧
    (decide (errn ≤ 1) = true → ∀ tE xE n st,
      check ev t x (if last then t1 else t + h) r.2.1 r.1 = .stop tE xE n st →
      ∃ habs'', P tE xE habs'' r.1 false (record acc t x r.1)) ∧
    (decide (errn ≤ 1) = false → P t x habs' r.1 reuse acc)

/-- The variant of `LoopPreserves` with a separate predicate `Q` for the end of the loop (without
the step size): `P` implies `Q` (the loop may stop at any `P`-state), an accepted step that is
not the last one leads from `P` to `P` at `t + h`, an accepted last step leads from `P` to `Q` at
`t1`, an accepted step whose event check stops leads from `P` to `Q` at the located point (with the
stages of the attempt and `fresh = false`), and a rejected step leads from `P` to `P` at the same
point. So `P` may say that the loop is still before `t1`, which the end state need not satisfy.
The predicates do not see the event state, which is arbitrary. -/
def LoopPreservesUntil {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool)
    (P : R → X → R → Vector X s → Bool → σ → Prop)
    (Q : R → X → Vector X s → Bool → σ → Prop) : Prop :=
  (∀ t x habs ks fresh acc, P t x habs ks fresh acc → Q t x ks fresh acc) ∧
  ∀ t x habs ks fresh acc (ev : ε) (rejected : Bool) (arg err : X) (scratch : α),
    P t x habs ks fresh acc → ¬ habs < cfg.minStep →
    let last : Bool := decide (0 ≤ dir * (t + dir * habs - t1))
    let h : R := if last then t1 - t else dir * habs
    let ks₁ := if (reuse && !fresh) = true then Impl.ODE.evalFirst f t x ks else ks
    let r := attempt t h x ks₁ arg err scratch
    let errn : R := errNorm.eval cfg.rtol cfg.atol x r.2.1 r.2.2.1
    let habs' := Impl.ODE.capStep cfg (ROps.abs h * Impl.ODE.stepFactor ctl rejected errn)
    let ks' := if fsal then Impl.ODE.swapFirstLast r.1 else r.1
    (decide (errn ≤ 1) = true → ∀ tE xE n st,
      check ev t x (if last then t1 else t + h) r.2.1 r.1 = .stop tE xE n st →
      Q tE xE r.1 false (record acc t x r.1)) ∧
    (decide (errn ≤ 1) = true → last = true → Q t1 r.2.1 ks' fsal (record acc t x r.1)) ∧
    (decide (errn ≤ 1) = true → last = false → P (t + h) r.2.1 habs' ks' fsal (record acc t x r.1)) ∧
    (decide (errn ≤ 1) = false → P t x habs' r.1 reuse acc)

omit [AddGroupOps X] [SMul R X] [Axpy R X] in
/-- The induction principle of `adaptiveLoop` with an end predicate (`LoopPreservesUntil`): from
a `P`-state the loop ends in a `Q`-state.
Proof: routine (induction on the fuel; the stopping branches use `P → Q`, a stop of the event
check its own case). -/
theorem adaptiveLoop_induct_until {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool)
    (P : R → X → R → Vector X s → Bool → σ → Prop)
    (Q : R → X → Vector X s → Bool → σ → Prop)
    (hP : LoopPreservesUntil f attempt record check cfg errNorm ctl t1 dir reuse fsal P Q)
    (fuel : ℕ) (t : R) (x : X) (habs : R) (ks : Vector X s) (arg err : X)
    (scratch : α) (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) (ev : ε)
    (h0 : P t x habs ks fresh acc) :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal
      fuel t x habs ks arg err scratch fresh rejected steps evals acc ev
    Q a.result.t a.result.x a.ks a.fresh a.acc := by
  obtain ⟨hPQ, hstep⟩ := hP
  induction fuel generalizing t x habs ks arg err scratch fresh rejected steps evals acc ev with
  | zero => simpa [Impl.ODE.adaptiveLoop] using hPQ _ _ _ _ _ _ h0
  | succ fuel ih =>
    simp only [Impl.ODE.adaptiveLoop]
    by_cases hmin : (decide (habs < cfg.minStep) || Impl.ODE.badStep t t1 habs) = true
    · simpa only [hmin, ↓reduceIte] using hPQ _ _ _ _ _ _ h0
    · have hmin' : ¬ habs < cfg.minStep := fun h => hmin (by simp [h])
      have hk : (if (reuse && !fresh) = true then (Impl.ODE.evalFirst f t x ks, evals + 1)
          else (ks, evals)).1 = if (reuse && !fresh) = true then Impl.ODE.evalFirst f t x ks
          else ks := by split <;> rfl
      obtain ⟨hS, hL, hN, hR⟩ := hstep t x habs ks fresh acc ev rejected arg err scratch h0 hmin'
      simp only [hmin, hk]
      generalize decide (0 ≤ dir * (t + dir * habs - t1)) = last at hS hL hN hR ⊢
      generalize (if (reuse && !fresh) = true then Impl.ODE.evalFirst f t x ks else ks) = ks₁
        at hS hL hN hR ⊢
      generalize attempt t (if last = true then t1 - t else dir * habs) x ks₁ arg err scratch = r
        at hS hL hN hR ⊢
      generalize check ev t x (if last = true then t1 else t + if last = true then t1 - t
        else dir * habs) r.2.1 r.1 = c at hS ⊢
      by_cases b : errNorm.eval cfg.rtol cfg.atol x r.2.1 r.2.2.1 ≤ 1
      swap
      · simp only [b, ↓reduceIte]
        cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at hR ⊢ <;>
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ (hR (decide_eq_false b))
      · simp only [b, ↓reduceIte]
        cases c with
        | stop tE xE n st => exact hS (decide_eq_true b) tE xE n st rfl
        | «continue» ev' =>
          cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at hL hN ⊢
          · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ (hN (decide_eq_true b) trivial)
          · exact hL (decide_eq_true b) trivial

omit [SMul R X] in
/-- The induction principle of `adaptiveRun` with an end predicate: `adaptiveRun_induct` for
`LoopPreservesUntil`. Proof: routine (`adaptiveLoop_induct_until` in both branches). -/
theorem adaptiveRun_induct_until [ci : CopyInto X] {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (q : ℕ) (t0 t1 : R) (x0 : X) (reuse fsal : Bool) (ks : Vector X s)
    (arg err : X) (scratch : α) (acc : σ) (ev : ε)
    (P : R → X → R → Vector X s → Bool → σ → Prop)
    (Q : R → X → Vector X s → Bool → σ → Prop)
    (hP : LoopPreservesUntil f attempt record check cfg errNorm (Impl.ODE.Controller.ofOrder q) t1
      (Impl.ODE.stepDir t0 t1) reuse fsal P Q)
    (hauto : reqStrict cfg.initStep 0 = true →
      P t0 x0 (Impl.ODE.initialStep f cfg errNorm q t0 t1 x0
        (if hs : 0 < s then (Impl.ODE.evalFirst f t0 x0 ks)[0] else f t0 x0 0) arg err).1
        (Impl.ODE.evalFirst f t0 x0 ks) reuse acc)
    (hgiven : reqStrict cfg.initStep 0 = false →
      P t0 x0 (Impl.ODE.capStep cfg (ROps.abs cfg.initStep)) ks false acc) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record check cfg errNorm q t0 t1 x0 reuse fsal ks
      arg err scratch acc ev
    Q a.result.t a.result.x a.ks a.fresh a.acc := by
  simp only [Impl.ODE.adaptiveRun]
  cases h : reqStrict cfg.initStep 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact adaptiveLoop_induct_until _ _ _ _ _ _ _ _ _ _ _ _ P Q hP _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hgiven h)
  · simp only [↓reduceIte]
    exact adaptiveLoop_induct_until _ _ _ _ _ _ _ _ _ _ _ _ P Q hP _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hauto h)

omit [AddGroupOps X] [SMul R X] [Axpy R X] in
/-- A predicate that every iteration preserves (`LoopPreserves`) is preserved until the end with
`Q = ∃ habs, P` (`LoopPreservesUntil`). Proof: routine. -/
theorem loopPreservesUntil_of_loopPreserves {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool)
    (P : R → X → R → Vector X s → Bool → σ → Prop)
    (hP : LoopPreserves f attempt record check cfg errNorm ctl t1 dir reuse fsal P) :
    LoopPreservesUntil f attempt record check cfg errNorm ctl t1 dir reuse fsal P
      (fun t x ks fresh acc => ∃ habs, P t x habs ks fresh acc) := by
  refine ⟨fun _ _ habs _ _ _ hp => ⟨habs, hp⟩,
    fun t x habs ks fresh acc ev rejected arg err scratch hp hmin => ?_⟩
  obtain ⟨hA, hS, hR⟩ := hP t x habs ks fresh acc ev rejected arg err scratch hp hmin
  dsimp only at hA hS hR ⊢
  refine ⟨hS, fun hb hl => ⟨_, by simpa [hl] using hA hb⟩,
    fun hb hl => by simpa [hl] using hA hb, hR⟩

omit [AddGroupOps X] [SMul R X] [Axpy R X] in
/-- The induction principle of `adaptiveLoop`: a predicate that every iteration preserves
(`LoopPreserves`) holds at the end, for the returned point, stage buffers, `fresh` flag and
observer state (and some step size).
Proof: routine (`adaptiveLoop_induct_until` with `Q = ∃ habs, P`). -/
theorem adaptiveLoop_induct {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool)
    (P : R → X → R → Vector X s → Bool → σ → Prop)
    (hP : LoopPreserves f attempt record check cfg errNorm ctl t1 dir reuse fsal P)
    (fuel : ℕ) (t : R) (x : X) (habs : R) (ks : Vector X s) (arg err : X)
    (scratch : α) (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) (ev : ε)
    (h0 : P t x habs ks fresh acc) :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal
      fuel t x habs ks arg err scratch fresh rejected steps evals acc ev
    ∃ habs', P a.result.t a.result.x habs' a.ks a.fresh a.acc :=
  adaptiveLoop_induct_until f attempt attemptEvals record check cfg errNorm ctl t1 dir reuse fsal P _
    (loopPreservesUntil_of_loopPreserves f attempt record check cfg errNorm ctl t1 dir reuse fsal P hP)
    fuel t x habs ks arg err scratch fresh rejected steps evals acc ev h0

omit [SMul R X] in
/-- The induction principle of `adaptiveRun`: a predicate that every iteration of its loop
preserves (with the controller `Controller.ofOrder q` and the direction `stepDir t0 t1`) and that
holds at the start of the loop holds at the end. The start is `(t0, x0)` with the initial step of
`initialStep` and the stages `evalFirst f t0 x0 ks`, `fresh = reuse`, when `cfg.initStep = 0`, and
with `capStep cfg |cfg.initStep|`, the stages `ks` and `fresh = false` otherwise.
Proof: routine (`adaptiveRun_induct_until` with `Q = ∃ habs, P`). -/
theorem adaptiveRun_induct [ci : CopyInto X] {s : ℕ} {α σ ε : Type} (f : R → X → X → X)
    (attempt : R → R → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (record : σ → R → X → Vector X s → σ)
    (check : ε → R → X → R → X → Vector X s → Impl.ODE.EventStep R X ε)
    (cfg : Config R)
    (errNorm : ErrorNorm R X) (q : ℕ) (t0 t1 : R) (x0 : X) (reuse fsal : Bool) (ks : Vector X s)
    (arg err : X) (scratch : α) (acc : σ) (ev : ε)
    (P : R → X → R → Vector X s → Bool → σ → Prop)
    (hP : LoopPreserves f attempt record check cfg errNorm (Impl.ODE.Controller.ofOrder q) t1
      (Impl.ODE.stepDir t0 t1) reuse fsal P)
    (hauto : reqStrict cfg.initStep 0 = true →
      P t0 x0 (Impl.ODE.initialStep f cfg errNorm q t0 t1 x0
        (if hs : 0 < s then (Impl.ODE.evalFirst f t0 x0 ks)[0] else f t0 x0 0) arg err).1
        (Impl.ODE.evalFirst f t0 x0 ks) reuse acc)
    (hgiven : reqStrict cfg.initStep 0 = false →
      P t0 x0 (Impl.ODE.capStep cfg (ROps.abs cfg.initStep)) ks false acc) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record check cfg errNorm q t0 t1 x0 reuse fsal ks
      arg err scratch acc ev
    ∃ habs', P a.result.t a.result.x habs' a.ks a.fresh a.acc :=
  adaptiveRun_induct_until f attempt attemptEvals record check cfg errNorm q t0 t1 x0 reuse fsal ks arg err
    scratch acc ev P _
    (loopPreservesUntil_of_loopPreserves f attempt record check cfg errNorm _ t1 _ reuse fsal P hP)
    hauto hgiven
omit [AddGroupOps X] [SMul R X] [Axpy R X] in
/-- `evalFirst` writes `f t x` into `ks[0]`. Proof: routine (`vector_swapAt_eq`). -/
theorem evalFirst_zero {s : ℕ} (f : R → X → X → X) (t : R) (x : X)
    (ks : Vector X s) (hs : 0 < s) :
    (Impl.ODE.evalFirst f t x ks)[0] = f t x ks[0] := by
  unfold Impl.ODE.evalFirst
  simp [hs, vector_swapAt_eq]

omit [AddGroupOps X] in
/-- `swapFirstLast` puts the last stage into `ks[0]`. Proof: routine. -/
theorem swapFirstLast_zero {s : ℕ} (ks : Vector X s) (hs : 0 < s) :
    (Impl.ODE.swapFirstLast ks)[0] = ks[s - 1] := by
  unfold Impl.ODE.swapFirstLast
  simp [hs]

/-- `isFsal` implies the shape test `fsalReady`. Proof: routine. -/
theorem fsalReady_of_isFsal (method : Method R) (h : Impl.ODE.isFsal method = true) :
    Impl.ODE.fsalReady method.tableau = true := by
  unfold Impl.ODE.isFsal at h
  exact (Bool.and_eq_true _ _ |>.mp h).2

end Structural

/-! ### The accepted steps

At `R := ℝ` and a general state `X`. -/

section Chain

variable {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inhabited X]

/-- The entries of an array before a pushed one. Proof: routine. -/
theorem getElem!_push_lt {α : Type} [Inhabited α] (a : Array α) (v : α) (i : ℕ)
    (h : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos (a.push v) i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt h]

/-- The pushed entry of an array. Proof: routine. -/
theorem getElem!_push_size {α : Type} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  simp

/-- The arrays `ts`, `xs` form a chain of accepted steps from `(t0, x0)`: they have the same
size, start at `(t0, x0)`, and every consecutive pair is a `step` of the method over
`ts[i+1] − ts[i]` whose error estimate passes the test `errorNorm ≤ 1`. -/
def AcceptedChain (method : Method ℝ)
    (fp : ℝ → X → X) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (t0 : ℝ) (x0 : X) (ts : Array ℝ)
    (xs : Array X) : Prop :=
  xs.size = ts.size ∧ ts[0]! = t0 ∧ xs[0]! = x0 ∧
    ∀ i, i + 1 < ts.size →
      xs[i + 1]! = Impl.ODE.step method fp ts[i]! (ts[i + 1]! - ts[i]!) xs[i]! ∧
      errNorm.eval cfg.rtol cfg.atol xs[i]! xs[i + 1]!
        (Impl.ODE.stepError method fp ts[i]! (ts[i + 1]! - ts[i]!) xs[i]!) ≤ 1

/-- The one-point chain `#[t0]`, `#[x0]`. Proof: routine. -/
theorem acceptedChain_single (method : Method ℝ)
    (fp : ℝ → X → X) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (t0 : ℝ) (x0 : X) :
    AcceptedChain method fp cfg errNorm t0 x0 #[t0] #[x0] :=
  ⟨rfl, by simp, by simp, fun i hi => absurd hi (by simp)⟩

/-- A chain that ends at `(t, x)` extends by an accepted step to `(t', x')`.
Proof: routine (`getElem!_push_lt` for the old pairs). -/
theorem AcceptedChain.push {method : Method ℝ}
    {fp : ℝ → X → X} {cfg : Config ℝ} {errNorm : ErrorNorm ℝ X} {t0 : ℝ} {x0 : X} {ts : Array ℝ}
    {xs : Array X} {t t' : ℝ} {x x' : X}
    (hc : AcceptedChain method fp cfg errNorm t0 x0 (ts.push t) (xs.push x))
    (hx : x' = Impl.ODE.step method fp t (t' - t) x)
    (he : errNorm.eval cfg.rtol cfg.atol x x' (Impl.ODE.stepError method fp t (t' - t) x) ≤ 1) :
    AcceptedChain method fp cfg errNorm t0 x0 ((ts.push t).push t') ((xs.push x).push x') := by
  obtain ⟨hsz, h0, h1, hl⟩ := hc
  have hsz' : xs.size = ts.size := by simpa using hsz
  refine ⟨by simp [hsz'], ?_, ?_, fun i hi => ?_⟩
  · rw [getElem!_push_lt _ _ _ (by simp)]; exact h0
  · rw [getElem!_push_lt _ _ _ (by simp)]; exact h1
  · simp only [Array.size_push] at hi
    have hT : ((ts.push t).push t')[i]! = (ts.push t)[i]! :=
      getElem!_push_lt _ _ _ (by simp; omega)
    have hX : ((xs.push x).push x')[i]! = (xs.push x)[i]! :=
      getElem!_push_lt _ _ _ (by simp; omega)
    rw [hT, hX]
    rcases Nat.lt_or_ge (i + 1) (ts.size + 1) with hlt | hge
    · have hT1 : ((ts.push t).push t')[i + 1]! = (ts.push t)[i + 1]! :=
        getElem!_push_lt _ _ _ (by simpa using hlt)
      have hX1 : ((xs.push x).push x')[i + 1]! = (xs.push x)[i + 1]! :=
        getElem!_push_lt _ _ _ (by simp; omega)
      rw [hT1, hX1]
      exact hl i (by simpa using hlt)
    · have hi' : i = ts.size := by omega
      subst hi'
      have e1 : ((ts.push t).push t')[ts.size + 1]! = t' := by
        simpa using getElem!_push_size (ts.push t) t'
      have e2 : ((xs.push x).push x')[ts.size + 1]! = x' := by
        rw [← hsz']
        simpa using getElem!_push_size (xs.push x) x'
      have e3 : (ts.push t)[ts.size]! = t := getElem!_push_size ts t
      have e4 : (xs.push x)[ts.size]! = x := by rw [← hsz']; exact getElem!_push_size xs x
      rw [e1, e2, e3, e4]
      exact ⟨hx, hx ▸ he⟩

/-- The invariant of the storing loop at `ℝ`: the stored points followed by the current point
`(t, x)` form a chain of accepted steps from `(t0, x0)` (`AcceptedChain`), and when `ks[0]` is
marked valid (`fresh`) it is `fp t x`. -/
def StoreChain {s : ℕ} (method : Method ℝ)
    (fp : ℝ → X → X) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (t0 : ℝ) (x0 : X) (t : ℝ) (x : X)
    (_habs : ℝ) (ks : Vector X s) (fresh : Bool)
    (acc : Array ℝ × Array X × Array X) : Prop :=
  AcceptedChain method fp cfg errNorm t0 x0 (acc.1.push t) (acc.2.1.push x) ∧
    (fresh = true → ∀ hs : 0 < s, ks[0]'hs = fp t x)

/-- The contract of an attempt kernel of the loop at `ℝ`: from stages with `ks[0] = fp t x` when
stage 0 is reused, it returns the candidate `Impl.ODE.step`, the estimate `Impl.ODE.stepError`,
stages with `ks[0] = fp t x` again when stage 0 is reused, and for an FSAL method the last stage
`fp (t + h)` of the candidate. -/
def AttemptContract {α : Type} (method : Method ℝ)
    (fp : ℝ → X → X)
    (attempt : ℝ → ℝ → X → Vector X method.stages → X → X → α →
      Vector X method.stages × X × X × α) (reuse fsal : Bool) : Prop :=
  ∀ t h x ks arg err scratch, (reuse = true → ∀ hs : 0 < method.stages, ks[0]'hs = fp t x) →
    let r := attempt t h x ks arg err scratch
    r.2.1 = Impl.ODE.step method fp t h x ∧ r.2.2.1 = Impl.ODE.stepError method fp t h x ∧
      (reuse = true → ∀ hs : 0 < method.stages, (r.1)[0]'hs = fp t x) ∧
      (fsal = true → ∀ hs : 0 < method.stages,
        (r.1)[method.stages - 1]' (by omega) = fp (t + h) r.2.1)

/-- Each iteration of the storing loop at `ℝ`, with an attempt kernel that meets
`AttemptContract`, preserves `StoreChain`: an accepted step appends the old point to the arrays
and moves to `x' = step … t h x` with `errorNorm ≤ 1` , where the new time `t'` has
`t' − t = h` (`t1 − t` for the shortened step, `(t + h) − t = h` otherwise); `ks[0]` is valid at
the new point only for an FSAL method, where it is the swapped last stage `fp (t + h) x'`. A
rejected step keeps the arrays and the point, and `ks[0]` stays `fp t x` when stage 0 is reused.
The event check is `noEvent`, so the stop case is vacuous.
Proof: routine (`AcceptedChain.push`, `evalFirst_zero`, `swapFirstLast_zero`). -/
theorem loopPreserves_storeChain {α : Type}
    (method : Method ℝ) (fp : ℝ → X → X)
    (attempt : ℝ → ℝ → X → Vector X method.stages → X → X → α →
      Vector X method.stages × X × X × α)
    (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (ctl : Impl.ODE.Controller ℝ) (t0 t1 dir : ℝ) (x0 : X)
    (useFirst reuse fsal : Bool) (hatt : AttemptContract method fp attempt reuse fsal) :
    LoopPreserves (fun t x _ => fp t x) attempt (Impl.ODE.fixedStore fp useFirst) Impl.ODE.noEvent
      cfg errNorm ctl t1 dir reuse fsal (StoreChain method fp cfg errNorm t0 x0) := by
  intro t x habs ks fresh acc ev rejected arg err scratch ⟨hch, hfr⟩ _
  have hks₁ : reuse = true → ∀ hs : 0 < method.stages,
      (if (reuse && !fresh) = true then Impl.ODE.evalFirst (fun t x _ => fp t x) t x ks
        else ks)[0]'hs = fp t x := by
    intro hr hs
    split
    · exact evalFirst_zero _ t x ks hs
    · rename_i hn
      exact hfr (by simpa [hr] using hn) hs
  dsimp only
  generalize decide (0 ≤ dir * (t + dir * habs - t1)) = last
  generalize (if (reuse && !fresh) = true then Impl.ODE.evalFirst (fun t x _ => fp t x) t x ks
    else ks) = ks₁ at hks₁
  generalize hh : (if last = true then t1 - t else dir * habs) = h
  have hnew : (if last = true then t1 else t + h) = t + h := by
    cases last
    · simp
    · simp only [↓reduceIte] at hh ⊢; linarith
  rw [hnew]
  obtain ⟨hx, he, h0, hfsal⟩ := hatt t h x ks₁ arg err scratch hks₁
  generalize attempt t h x ks₁ arg err scratch = r at hx he h0 hfsal
  refine ⟨fun hb => ⟨?_, fun hf hs => ?_⟩, fun _ _ _ _ _ hc => by simp [Impl.ODE.noEvent] at hc,
    fun _ => ⟨hch, fun hr hs => h0 hr hs⟩⟩
  · have hle : errNorm.eval cfg.rtol cfg.atol x r.2.1 r.2.2.1 ≤ 1 := by
      simpa [] using hb
    have hsub : t + h - t = h := by ring
    exact AcceptedChain.push hch (by rw [hsub]; exact hx) (by rw [hsub, ← he]; exact hle)
  · simp only [hf, ↓reduceIte]
    rw [swapFirstLast_zero _ hs]
    exact hfsal hf hs

/-- The stored derivatives are `fp` at the stored points: the three arrays have the same size and
`dxs[j] = fp ts[j] xs[j]`. -/
def StoreDxs (fp : ℝ → X → X)
    (acc : Array ℝ × Array X × Array X) : Prop :=
  acc.2.1.size = acc.1.size ∧ acc.2.2.size = acc.1.size ∧
    ∀ j, j < acc.1.size → acc.2.2[j]! = fp acc.1[j]! acc.2.1[j]!

omit [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] in
/-- The empty arrays store no derivative wrongly. Proof: routine. -/
theorem storeDxs_empty (fp : ℝ → X → X) :
    StoreDxs fp ((#[], #[], #[]) : Array ℝ × Array X × Array X) :=
  ⟨rfl, rfl, fun j hj => absurd hj (by simp)⟩

omit [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] in
/-- Pushing a point with its derivative `fp t x` keeps `StoreDxs`.
Proof: routine (`getElem!_push_lt`, `getElem!_push_size`). -/
theorem StoreDxs.push {fp : ℝ → X → X}
    {acc : Array ℝ × Array X × Array X} (h : StoreDxs fp acc) (t : ℝ) (x : X) :
    StoreDxs fp (acc.1.push t, acc.2.1.push x, acc.2.2.push (fp t x)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun j hj => ?_⟩
  simp only [Array.size_push] at hj
  simp only
  rcases Nat.lt_or_ge j acc.1.size with hlt | hge
  · rw [getElem!_push_lt _ _ _ (by omega), getElem!_push_lt _ _ _ hlt,
      getElem!_push_lt _ _ _ (by omega)]
    exact h3 j hlt
  · have : j = acc.1.size := by omega
    subst this
    have e1 : (acc.1.push t)[acc.1.size]! = t := getElem!_push_size _ _
    have e2 : (acc.2.1.push x)[acc.1.size]! = x := by rw [← h1]; exact getElem!_push_size _ _
    have e3 : (acc.2.2.push (fp t x))[acc.1.size]! = fp t x := by
      rw [← h2]; exact getElem!_push_size _ _
    rw [e1, e2, e3]

/-- Each iteration of the storing loop at `ℝ` preserves `StoreChain` together with `StoreDxs`: the
observer `fixedStore fp useFirst` pushes `fp t x` as the derivative of the accepted point `(t, x)`,
because it pushes the first stage `ks[0]` only when `useFirst`, which implies that stage 0 is
reused (`huse`), and then `ks[0] = fp t x` by `AttemptContract`; otherwise it calls `fp`. The chain
part is `loopPreserves_storeChain`.
Proof: routine (`loopPreserves_storeChain` for the chain, `StoreDxs.push`). -/
theorem loopPreserves_storeDxs {α : Type}
    (method : Method ℝ) (fp : ℝ → X → X)
    (attempt : ℝ → ℝ → X → Vector X method.stages → X → X → α →
      Vector X method.stages × X × X × α)
    (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (ctl : Impl.ODE.Controller ℝ) (t0 t1 dir : ℝ) (x0 : X)
    (useFirst reuse fsal : Bool) (huse : useFirst = true → reuse = true)
    (hatt : AttemptContract method fp attempt reuse fsal) :
    LoopPreserves (fun t x _ => fp t x) attempt (Impl.ODE.fixedStore fp useFirst) Impl.ODE.noEvent
      cfg errNorm ctl t1 dir reuse fsal
      (fun t x habs ks fresh acc =>
        StoreChain method fp cfg errNorm t0 x0 t x habs ks fresh acc ∧ StoreDxs fp acc) := by
  intro t x habs ks fresh acc ev rejected arg err scratch ⟨hsc, hd⟩ hmin
  have old := loopPreserves_storeChain method fp attempt cfg errNorm ctl t0 t1 dir x0 useFirst reuse fsal
    hatt t x habs ks fresh acc ev rejected arg err scratch hsc hmin
  have hks₁ : reuse = true → ∀ hs : 0 < method.stages,
      (if (reuse && !fresh) = true then Impl.ODE.evalFirst (fun t x _ => fp t x) t x ks
        else ks)[0]'hs = fp t x := by
    intro hr hs
    split
    · exact evalFirst_zero _ t x ks hs
    · rename_i hn
      exact hsc.2 (by simpa [hr] using hn) hs
  dsimp only at old ⊢
  generalize decide (0 ≤ dir * (t + dir * habs - t1)) = last at old ⊢
  generalize (if (reuse && !fresh) = true then Impl.ODE.evalFirst (fun t x _ => fp t x) t x ks
    else ks) = ks₁ at hks₁ old ⊢
  generalize hh : (if last = true then t1 - t else dir * habs) = h at old ⊢
  obtain ⟨hx, he, h0, hfsal⟩ := hatt t h x ks₁ arg err scratch hks₁
  generalize attempt t h x ks₁ arg err scratch = r at hx he h0 hfsal old ⊢
  refine ⟨fun hb => ⟨old.1 hb, ?_⟩, fun _ _ _ _ _ hc => by simp [Impl.ODE.noEvent] at hc,
    fun hr => ⟨old.2.2 hr, hd⟩⟩
  have hdx : (if hs : 0 < method.stages then (if useFirst = true then r.1[0] else fp t x)
      else fp t x) = fp t x := by
    split
    · rename_i hs
      split
      · rename_i hu; exact h0 (huse hu) hs
      · rfl
    · rfl
  unfold Impl.ODE.fixedStore
  simp only [hdx]
  exact hd.push t x

/-- The storing `adaptiveRun` at `ℝ`, with an attempt kernel that meets `AttemptContract`: the
stored points followed by the returned point form a chain of accepted steps from `(t0, x0)`. The
loop starts from `(t0, x0)` with empty arrays; with the automatic initial step `ks[0]` is
`fp t0 x0` from `evalFirst` (`initialStep` only writes `arg` and `err`), otherwise it is not
marked valid.
Proof: routine (`adaptiveRun_induct` with `loopPreserves_storeChain`, `evalFirst_zero`). -/
theorem adaptiveRun_storeChain [ci : CopyInto X] {α : Type}
    (method : Method ℝ) (fp : ℝ → X → X)
    (attempt : ℝ → ℝ → X → Vector X method.stages → X → X → α →
      Vector X method.stages × X × X × α)
    (attemptEvals : ℕ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (q : ℕ) (t0 t1 : ℝ) (x0 : X)
    (useFirst reuse fsal : Bool) (ks : Vector X method.stages) (arg err : X)
    (scratch : α) (hatt : AttemptContract method fp attempt reuse fsal) :
    let a := Impl.ODE.adaptiveRun (fun t x _ => fp t x) attempt attemptEvals
      (Impl.ODE.fixedStore fp useFirst) Impl.ODE.noEvent cfg errNorm q t0 t1 x0 reuse fsal ks arg err
      scratch ((#[], #[], #[]) : Array ℝ × Array X × Array X) ()
    AcceptedChain method fp cfg errNorm t0 x0 (a.acc.1.push a.result.t) (a.acc.2.1.push a.result.x) := by
  obtain ⟨_, h, _⟩ := adaptiveRun_induct (fun t x _ => fp t x) attempt attemptEvals
    (Impl.ODE.fixedStore fp useFirst) Impl.ODE.noEvent cfg errNorm q t0 t1 x0 reuse fsal ks arg err scratch
    ((#[], #[], #[]) : Array ℝ × Array X × Array X) () (StoreChain method fp cfg errNorm t0 x0)
    (loopPreserves_storeChain method fp attempt cfg errNorm _ t0 t1 _ x0 useFirst reuse fsal hatt)
    (fun _ => ⟨acceptedChain_single method fp cfg errNorm t0 x0, fun _ hs => evalFirst_zero _ _ _ _ hs⟩)
    (fun _ => ⟨acceptedChain_single method fp cfg errNorm t0 x0, fun h => absurd h (by simp)⟩)
  exact h

/-- The storing `adaptiveRun` at `ℝ`, with an attempt kernel that meets `AttemptContract` and
`useFirst` implying `reuse`: the stored derivatives are `fp` at the stored points, and a valid
`ks[0]` is `fp` at the end point (the two facts that make the end point's derivative `fp`).
Proof: routine (`adaptiveRun_induct` with `loopPreserves_storeDxs`, as `adaptiveRun_storeChain`). -/
theorem adaptiveRun_storeDxs [ci : CopyInto X] {α : Type}
    (method : Method ℝ) (fp : ℝ → X → X)
    (attempt : ℝ → ℝ → X → Vector X method.stages → X → X → α →
      Vector X method.stages × X × X × α)
    (attemptEvals : ℕ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (q : ℕ) (t0 t1 : ℝ) (x0 : X)
    (useFirst reuse fsal : Bool) (ks : Vector X method.stages) (arg err : X)
    (scratch : α) (huse : useFirst = true → reuse = true)
    (hatt : AttemptContract method fp attempt reuse fsal) :
    let a := Impl.ODE.adaptiveRun (fun t x _ => fp t x) attempt attemptEvals
      (Impl.ODE.fixedStore fp useFirst) Impl.ODE.noEvent cfg errNorm q t0 t1 x0 reuse fsal ks arg err
      scratch ((#[], #[], #[]) : Array ℝ × Array X × Array X) ()
    StoreDxs fp a.acc ∧ (a.fresh = true → ∀ hs : 0 < method.stages,
      a.ks[0]'hs = fp a.result.t a.result.x) := by
  obtain ⟨_, ⟨_, hf⟩, hd⟩ := adaptiveRun_induct (fun t x _ => fp t x) attempt attemptEvals
    (Impl.ODE.fixedStore fp useFirst) Impl.ODE.noEvent cfg errNorm q t0 t1 x0 reuse fsal ks arg err scratch
    ((#[], #[], #[]) : Array ℝ × Array X × Array X) ()
    (fun t x habs ks fresh acc =>
      StoreChain method fp cfg errNorm t0 x0 t x habs ks fresh acc ∧ StoreDxs fp acc)
    (loopPreserves_storeDxs method fp attempt cfg errNorm _ t0 t1 _ x0 useFirst reuse fsal huse hatt)
    (fun _ => ⟨⟨acceptedChain_single method fp cfg errNorm t0 x0, fun _ hs => evalFirst_zero _ _ _ _ hs⟩,
      storeDxs_empty fp⟩)
    (fun _ => ⟨⟨acceptedChain_single method fp cfg errNorm t0 x0, fun h => absurd h (by simp)⟩,
      storeDxs_empty fp⟩)
  exact ⟨hd, hf⟩

/-! ### The accepted times -/

/-- The times `ts` start at `t0`, lie in `Set.uIcc t0 t1` and move strictly towards `t1`. -/
def TimeChain (t0 t1 : ℝ) (ts : Array ℝ) : Prop :=
  ts[0]! = t0 ∧ (∀ i, i < ts.size → ts[i]! ∈ Set.uIcc t0 t1) ∧
    ∀ i, i + 1 < ts.size → 0 < (t1 - t0) * (ts[i + 1]! - ts[i]!)

/-- The one-point chain `#[t0]`. Proof: routine. -/
theorem timeChain_single (t0 t1 : ℝ) : TimeChain t0 t1 #[t0] := by
  refine ⟨by simp, fun i hi => ?_, fun i hi => absurd hi (by simp)⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  simp

/-- The last time of a chain lies in `Set.uIcc t0 t1`. Proof: routine. -/
theorem TimeChain.last_mem {t0 t1 t : ℝ} {ts : Array ℝ} (hc : TimeChain t0 t1 (ts.push t)) :
    t ∈ Set.uIcc t0 t1 := by
  have := hc.2.1 ts.size (by simp)
  rwa [getElem!_push_size] at this

/-- A chain that ends at `t` extends by a time `t'` of `Set.uIcc t0 t1` further towards `t1`.
Proof: routine (`getElem!_push_lt` for the old pairs). -/
theorem TimeChain.push {t0 t1 t t' : ℝ} {ts : Array ℝ} (hc : TimeChain t0 t1 (ts.push t))
    (hmem : t' ∈ Set.uIcc t0 t1) (hlt : 0 < (t1 - t0) * (t' - t)) :
    TimeChain t0 t1 ((ts.push t).push t') := by
  obtain ⟨h0, hm, hl⟩ := hc
  have e1 : ((ts.push t).push t')[ts.size + 1]! = t' := by
    simpa using getElem!_push_size (ts.push t) t'
  refine ⟨by rw [getElem!_push_lt _ _ _ (by simp)]; exact h0, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [Array.size_push] at hi
    rcases Nat.lt_or_ge i (ts.size + 1) with h | h
    · rw [getElem!_push_lt _ _ _ (by simpa using h)]
      exact hm i (by simpa using h)
    · have hi' : i = ts.size + 1 := by omega
      subst hi'
      rw [e1]
      exact hmem
  · simp only [Array.size_push] at hi
    have hT : ((ts.push t).push t')[i]! = (ts.push t)[i]! :=
      getElem!_push_lt _ _ _ (by simp; omega)
    rw [hT]
    rcases Nat.lt_or_ge (i + 1) (ts.size + 1) with h | h
    · rw [getElem!_push_lt _ _ _ (by simpa using h)]
      exact hl i (by simpa using h)
    · have hi' : i = ts.size := by omega
      subst hi'
      rw [e1, getElem!_push_size]
      exact hlt

/-- One step towards `t1` in the direction `dir = ±1` (with `0 < (t1 − t0) · dir`) from a time
`t` of `Set.uIcc t0 t1`, not past `t1`, stays in `Set.uIcc t0 t1` and moves towards `t1`.
Proof: routine (cases on `dir`, `linarith`). -/
theorem time_step (t0 t1 dir t t' : ℝ) (hdir : dir = 1 ∨ dir = -1) (hd : 0 < (t1 - t0) * dir)
    (ht : t ∈ Set.uIcc t0 t1) (h1 : 0 < (t' - t) * dir) (h2 : 0 ≤ (t1 - t') * dir) :
    t' ∈ Set.uIcc t0 t1 ∧ 0 < (t1 - t0) * (t' - t) := by
  rw [Set.mem_uIcc] at ht ⊢
  rcases hdir with rfl | rfl
  · simp only [mul_one] at hd h1 h2
    exact ⟨Or.inl ⟨by rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith, by linarith⟩, mul_pos hd h1⟩
  · simp only [mul_neg, mul_one, neg_pos, Left.nonneg_neg_iff] at hd h1 h2
    refine ⟨Or.inr ⟨by linarith, by rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩, ?_⟩
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

omit [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inhabited X] in
/-- The time invariant of the storing loop at `ℝ`, for the direction `dir = ±1` towards `t1`
(`0 < (t1 − t0) · dir`) and the controller `Controller.ofOrder q`: while the loop runs, the step
size is positive, the current time is strictly before `t1` in the direction, and the stored times
followed by the current one form a `TimeChain`; at the end only the `TimeChain` is kept. An
accepted step that is not the last one moves by `h = dir · |h|` and stays before `t1` (the test
`dir · (t + h − t1) ≥ 0` failed); the last one moves to `t1`. The next step size is positive by
`capStep_pos` and `stepFactor_pos`, since `h ≠ 0`. Any kernel and right-hand side; the event check
is `noEvent`, so the stop case is vacuous.
Proof: routine (`time_step`, `TimeChain.push`). -/
theorem loopPreservesUntil_time {s : ℕ} {α : Type}
    (f : ℝ → X → X → X)
    (attempt : ℝ → ℝ → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (fp : ℝ → X → X) (useFirst : Bool) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (q : ℕ) (t0 t1 dir : ℝ)
    (reuse fsal : Bool) (hdir : dir = 1 ∨ dir = -1) (hd : 0 < (t1 - t0) * dir) :
    LoopPreservesUntil f attempt (Impl.ODE.fixedStore fp useFirst) Impl.ODE.noEvent cfg errNorm
      (Impl.ODE.Controller.ofOrder q) t1 dir reuse fsal
      (fun t _ habs _ _ acc => 0 < habs ∧ 0 < (t1 - t) * dir ∧ TimeChain t0 t1 (acc.1.push t))
      (fun t _ _ _ acc => TimeChain t0 t1 (acc.1.push t)) := by
  refine ⟨fun _ _ _ _ _ _ hp => hp.2.2,
    fun t x habs ks fresh acc ev rejected arg err scratch ⟨hpos, hbefore, hch⟩ _ => ?_⟩
  have ht := hch.last_mem
  have hdne : dir ≠ 0 := by rcases hdir with rfl | rfl <;> norm_num
  have hdd : dir * dir = 1 := by rcases hdir with rfl | rfl <;> norm_num
  dsimp only
  generalize hlast : decide (0 ≤ dir * (t + dir * habs - t1)) = last
  have hh : (if last = true then t1 - t else dir * habs) ≠ 0 := by
    cases last
    · simpa using mul_ne_zero hdne hpos.ne'
    · simp only [↓reduceIte]
      intro h0
      rw [h0, zero_mul] at hbefore
      exact lt_irrefl _ hbefore
  have hpos' : ∀ (rej : Bool) (e : ℝ), 0 < Impl.ODE.capStep cfg
      (ROps.abs (if last = true then t1 - t else dir * habs) *
        Impl.ODE.stepFactor (Impl.ODE.Controller.ofOrder q) rej e) := fun rej e =>
    capStep_pos cfg _ (mul_pos (by exact abs_pos.mpr hh)
      (stepFactor_pos q rej e))
  refine ⟨fun _ _ _ _ _ hc => by simp [Impl.ODE.noEvent] at hc, fun _ hl => ?_,
    fun _ hl => ⟨hpos' _ _, ?_⟩, fun _ => ⟨hpos' _ _, hbefore, hch⟩⟩
  · subst hl
    obtain ⟨hmem, hlt⟩ := time_step t0 t1 dir t t1 hdir hd ht (by linarith) (by simp)
    exact hch.push hmem hlt
  · subst hl
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnl : dir * (t + dir * habs - t1) < 0 := by
      simpa [] using hlast
    have h1 : 0 < (t + dir * habs - t) * dir := by
      have : (t + dir * habs - t) * dir = habs := by
        calc (t + dir * habs - t) * dir = (dir * dir) * habs := by ring
          _ = habs := by rw [hdd, one_mul]
      rw [this]; exact hpos
    have h2 : 0 < (t1 - (t + dir * habs)) * dir := by nlinarith
    obtain ⟨hmem, hlt⟩ := time_step t0 t1 dir t _ hdir hd ht h1 h2.le
    exact ⟨h2, hch.push hmem hlt⟩

end Chain

section ChainLaws

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inhabited X]

/-- The storing `adaptiveSolve` at `ℝ`: the stored points followed by the returned point form a
chain of accepted steps from `(t0, x0)`. Both kernels meet `AttemptContract`
(`attemptEmbedded_contract` with `attemptEmbedded_fsal`; `attemptDoubling_contract` with
`attemptDoubling_fsal`), and the loop starts from `(t0, x0)` with empty arrays, where `ks[0]` is
`fp t0 x0` from the initial step's `evalFirst` (`initialStep` does not write the stages).
Proof: routine (`adaptiveRun_induct` with `loopPreserves_storeChain`). -/
theorem adaptiveSolve_storeChain [ci : CopyInto X] (fp : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (useFirst : Bool) :
    let e := Impl.ODE.adaptiveSolve (fun t x _ => fp t x) t0 t1 x0 method cfg errNorm
      (Impl.ODE.fixedStore fp useFirst) ((#[], #[], #[]) : Array ℝ × Array X × Array X)
      Impl.ODE.noEvent ()
    AcceptedChain method fp cfg errNorm t0 x0 (e.acc.1.push e.result.t) (e.acc.2.1.push e.result.x) := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split
  · rename_i bHat hbh
    refine adaptiveRun_storeChain method fp _ _ cfg errNorm _ t0 t1 x0 useFirst _ _ _ _ _ _ ?_
    intro t h x ks arg err _ hks
    obtain ⟨hx, he, h0, hf⟩ := attemptEmbedded_contract method bHat hbh _ rfl
      (fun t x _ => fp t x) fp (fun _ _ _ => rfl) t h x ks arg err _ rfl hks
    exact ⟨hx, he, h0, fun hfs hs => hf (fsalReady_of_isFsal method hfs) hs⟩
  · rename_i hbh
    refine adaptiveRun_storeChain method fp _ _ cfg errNorm _ t0 t1 x0 useFirst _ _ _ _ _ _ ?_
    intro t h x ks arg err aux hks
    obtain ⟨hx, he, h0⟩ := attemptDoubling_contract method hbh _ rfl (fun t x _ => fp t x) fp
      (fun _ _ _ => rfl) t h x ks arg err aux _ rfl hks
    refine ⟨hx, he, h0, fun hfs hs => ?_⟩
    refine attemptDoubling_fsal method.tableau _ (fun t x _ => fp t x) fp (fun _ _ _ => rfl) t h x
      _ ks arg err aux (fun hr hs => ?_) (fsalReady_of_isFsal method hfs) hs
    obtain ⟨_, hc⟩ := firstStageIsDerivative_spec method.tableau hr
    exact ⟨hc, hks hr hs⟩

/-- The storing `adaptiveSolve` at `ℝ`, with `useFirst` implying that stage 0 is reused: as
`adaptiveRun_storeDxs`, for both kernels.
Proof: routine (`adaptiveRun_storeDxs`, with the contracts as in `adaptiveSolve_storeChain`). -/
theorem adaptiveSolve_storeDxs [ci : CopyInto X] (fp : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (useFirst : Bool)
    (huse : useFirst = true → Impl.ODE.firstStageIsDerivative method.tableau = true) :
    let e := Impl.ODE.adaptiveSolve (fun t x _ => fp t x) t0 t1 x0 method cfg errNorm
      (Impl.ODE.fixedStore fp useFirst) ((#[], #[], #[]) : Array ℝ × Array X × Array X)
      Impl.ODE.noEvent ()
    StoreDxs fp e.acc ∧ (e.fresh = true → ∀ hs : 0 < method.stages,
      e.ks[0]'hs = fp e.result.t e.result.x) := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split
  · rename_i bHat hbh
    refine adaptiveRun_storeDxs method fp _ _ cfg errNorm _ t0 t1 x0 useFirst _ _ _ _ _ _ huse ?_
    intro t h x ks arg err _ hks
    obtain ⟨hx, he, h0, hf⟩ := attemptEmbedded_contract method bHat hbh _ rfl
      (fun t x _ => fp t x) fp (fun _ _ _ => rfl) t h x ks arg err _ rfl hks
    exact ⟨hx, he, h0, fun hfs hs => hf (fsalReady_of_isFsal method hfs) hs⟩
  · rename_i hbh
    refine adaptiveRun_storeDxs method fp _ _ cfg errNorm _ t0 t1 x0 useFirst _ _ _ _ _ _ huse ?_
    intro t h x ks arg err aux hks
    obtain ⟨hx, he, h0⟩ := attemptDoubling_contract method hbh _ rfl (fun t x _ => fp t x) fp
      (fun _ _ _ => rfl) t h x ks arg err aux _ rfl hks
    refine ⟨hx, he, h0, fun hfs hs => ?_⟩
    refine attemptDoubling_fsal method.tableau _ (fun t x _ => fp t x) fp (fun _ _ _ => rfl) t h x
      _ ks arg err aux (fun hr hs => ?_) (fsalReady_of_isFsal method hfs) hs
    obtain ⟨_, hc⟩ := firstStageIsDerivative_spec method.tableau hr
    exact ⟨hc, hks hr hs⟩

/-- `solve` starts at `(t0, x0)`, and every accepted step is a `step` of the method from the
previous accepted point that passed the error test; for every status. The stored points of the
loop followed by its end point form the chain (`adaptiveSolve_storeChain`), and `solve` pushes
that end point; for `t0 = t1` there is one point.
Proof: routine (`adaptiveSolve_storeChain`, `solve_of_ne`, `solve_of_eq`). -/
theorem solve_accepted (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[0]! = t0 ∧
    (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[0]! = x0 ∧
    ∀ i, i + 1 < (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts.size →
      (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[i + 1]! =
        Impl.ODE.step method f (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[i]!
          ((Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[i + 1]! -
            (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[i]!)
          (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[i]! ∧
      errNorm.eval cfg.rtol cfg.atol (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[i]!
        (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[i + 1]!
        (Impl.ODE.stepError method f (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[i]!
          ((Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[i + 1]! -
            (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[i]!)
          (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[i]!) ≤ 1 := by
  by_cases h : reqStrict t0 t1 = true
  · rw [solve_of_eq _ _ _ _ _ _ _ h]
    obtain ⟨-, h0, h1, hl⟩ := acceptedChain_single method f cfg errNorm t0 x0
    exact ⟨h0, h1, hl⟩
  · rw [solve_of_ne _ _ _ _ _ _ _ h]
    let _ : CopyInto X := CopyInto.byValue X
    obtain ⟨-, h0, h1, hl⟩ := adaptiveSolve_storeChain (ci := CopyInto.byValue X) f t0 t1 x0 method cfg errNorm
      (Impl.ODE.firstStageIsDerivative method.tableau)
    exact ⟨h0, h1, hl⟩

/-- The derivative array of `solve` holds `f` at the stored points: `dxs[j] = f ts[j] xs[j]` for
every `j`, the end point included (its entry is `ks[0]` only when that is valid, otherwise a call
of `f`). For `t0 = t1` the arrays are `#[f t0 x0]`.
Proof: routine (`adaptiveSolve_storeDxs`, `solve_of_ne`, `solve_of_eq`). -/
theorem solve_dxs (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) :
    ∀ j, j < (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts.size →
      (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).dxs[j]! =
        f (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).ts[j]!
          (Impl.ODE.solve f t0 t1 x0 method cfg errNorm).xs[j]! := by
  by_cases h : reqStrict t0 t1 = true
  · rw [solve_of_eq _ _ _ _ _ _ _ h]
    intro j hj
    have : j = 0 := by simpa using hj
    subst this
    simp
  · rw [solve_of_ne _ _ _ _ _ _ _ h]
    let _ : CopyInto X := CopyInto.byValue X
    obtain ⟨hD, hF⟩ := adaptiveSolve_storeDxs (ci := CopyInto.byValue X) f t0 t1 x0 method cfg errNorm
      (Impl.ODE.firstStageIsDerivative method.tableau) id
    dsimp only at hD hF ⊢
    generalize Impl.ODE.adaptiveSolve (fun t x _ => f t x) t0 t1 x0 method cfg errNorm
      (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
      ((#[], #[], #[]) : Array ℝ × Array X × Array X) Impl.ODE.noEvent () = e at hD hF ⊢
    have hdx : (if hs : 0 < method.stages then (if e.fresh = true then e.ks[0] else
        f e.result.t e.result.x) else f e.result.t e.result.x) = f e.result.t e.result.x := by
      split
      · rename_i hs
        split
        · rename_i hfr; exact hF hfr hs
        · rfl
      · rfl
    simp only [hdx]
    exact (hD.push e.result.t e.result.x).2.2

omit [LawfulAxpy ℝ X] [Inhabited X] in
/-- The storing `adaptiveRun` at `ℝ` from `t0 ≠ t1`: the stored times followed by the returned
time form a `TimeChain`. The loop starts at `t0` with a positive step size (`initialStep_pos`, or
`capStep_initStep_pos` for a given `cfg.initStep ≠ 0`) in the direction `stepDir t0 t1`
(`stepDir_eq`, `stepDir_mul_pos`). Any kernel and right-hand side.
Proof: routine (`adaptiveRun_induct_until` with `loopPreservesUntil_time`). -/
theorem adaptiveRun_timeChain [ci : CopyInto X] {s : ℕ} {α : Type}
    (f : ℝ → X → X → X)
    (attempt : ℝ → ℝ → X → Vector X s → X → X → α →
      Vector X s × X × X × α)
    (attemptEvals : ℕ) (fp : ℝ → X → X) (useFirst : Bool) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (q : ℕ)
    (t0 t1 : ℝ) (ht : t0 ≠ t1) (x0 : X) (reuse fsal : Bool) (ks : Vector X s)
    (arg err : X) (scratch : α) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals (Impl.ODE.fixedStore fp useFirst)
      Impl.ODE.noEvent cfg errNorm q t0 t1 x0 reuse fsal ks arg err scratch
      ((#[], #[], #[]) : Array ℝ × Array X × Array X) ()
    TimeChain t0 t1 (a.acc.1.push a.result.t) := by
  have hd := stepDir_mul_pos t0 t1 ht
  exact adaptiveRun_induct_until f attempt attemptEvals (Impl.ODE.fixedStore fp useFirst)
    Impl.ODE.noEvent cfg errNorm q t0 t1 x0 reuse fsal ks arg err scratch _ () _ _
    (loopPreservesUntil_time f attempt fp useFirst cfg errNorm q t0 t1 _ reuse fsal (stepDir_eq t0 t1) hd)
    (fun _ => ⟨initialStep_pos f cfg errNorm q t0 t1 ht x0 _ arg err, hd, timeChain_single t0 t1⟩)
    (fun h => ⟨capStep_initStep_pos cfg (by simpa [Spec.LinearAlgebra.req_real, Spec.LinearAlgebra.isTiny_real] using h), hd,
      timeChain_single t0 t1⟩)

omit [LawfulAxpy ℝ X] [Inhabited X] in
/-- The storing `adaptiveSolve` at `ℝ` from `t0 ≠ t1`: the stored times followed by the returned
time form a `TimeChain`. Proof: routine (`adaptiveRun_timeChain` for both kernels). -/
theorem adaptiveSolve_timeChain [ci : CopyInto X] (fp : ℝ → X → X)
    (t0 t1 : ℝ) (ht : t0 ≠ t1) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X)
    (useFirst : Bool) :
    let e := Impl.ODE.adaptiveSolve (fun t x _ => fp t x) t0 t1 x0 method cfg errNorm
      (Impl.ODE.fixedStore fp useFirst) ((#[], #[], #[]) : Array ℝ × Array X × Array X)
      Impl.ODE.noEvent ()
    TimeChain t0 t1 (e.acc.1.push e.result.t) := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split <;> exact adaptiveRun_timeChain _ _ _ fp useFirst cfg errNorm _ t0 t1 ht x0 _ _ _ _ _ _

omit [LawfulAxpy ℝ X] [Inhabited X] in
/-- The accepted times start at `t0`, lie between `t0` and `t1` and move strictly towards `t1`;
for `t0 = t1` there is only `t0`. The stored times of the loop followed by its end time form a
`TimeChain` (`adaptiveSolve_timeChain`), and `solve` pushes that end time.
Proof: routine (`adaptiveSolve_timeChain`, `solve_of_ne`, `solve_of_eq`, `reqStrict_real`). -/
theorem solve_ts_strictMono (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg errNorm) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) := by
  subst hr
  by_cases h : reqStrict t0 t1 = true
  · rw [solve_of_eq _ _ _ _ _ _ _ h]
    obtain ⟨h0, h1, h2⟩ := timeChain_single t0 t1
    exact ⟨h0, h1, h2, fun _ => rfl⟩
  · have ht : t0 ≠ t1 := fun heq => h (by simp [Spec.LinearAlgebra.reqStrict_real, heq])
    rw [solve_of_ne _ _ _ _ _ _ _ h]
    let _ : CopyInto X := CopyInto.byValue X
    obtain ⟨h0, h1, h2⟩ := adaptiveSolve_timeChain (ci := CopyInto.byValue X) f t0 t1 ht x0 method cfg errNorm
      (Impl.ODE.firstStageIsDerivative method.tableau)
    exact ⟨h0, h1, h2, fun heq => absurd heq ht⟩


/-! ### The global error -/

omit [Inhabited X] in
/-- The chain bound of `solve_error_le_seminorm` for an abstract rate `Λ ≥ 0`: if on every accepted step
`hᵢ = tᵢ₊₁ − tᵢ ≥ 0` the step map `u ↦ step … tᵢ hᵢ u` is `(1 + Λ hᵢ)`-Lipschitz, then
`p (r.x − y t1) ≤ ∑ᵢ e^{Λ (t1 − tᵢ₊₁)} * p (y tᵢ₊₁ − step … tᵢ hᵢ (y tᵢ))`. The accepted points form the
chain `xᵢ₊₁ = step … tᵢ hᵢ xᵢ` (`solve_accepted`) from `x₀ = y t0` to `r.x` at the time `t1`
(`solve_success_end`, `solve_sizes`), with increasing times (`solve_ts_strictMono`), so
`chain_error_le_times` applies with `τ i = tsᵢ`; `t0 = t1` has no step, an empty sum, and
`r.x = y t0 = y t1`. Proof: routine (those theorems). -/
theorem solve_error_le_of_lipschitz_seminorm (p : Seminorm ℝ X) (f : ℝ → X → X) (y : ℝ → X)
    (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = Impl.ODE.solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hlip : ∀ k, k < r.steps → 0 ≤ r.ts[k + 1]! - r.ts[k]! → ∀ u v,
      p (Impl.ODE.step method f r.ts[k]! (r.ts[k + 1]! - r.ts[k]!) u -
          Impl.ODE.step method f r.ts[k]! (r.ts[k + 1]! - r.ts[k]!) v) ≤
        (1 + Λ * (r.ts[k + 1]! - r.ts[k]!)) * p (u - v)) :
    p (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (Λ * (t1 - r.ts[i + 1]!)) *
        p (y r.ts[i + 1]! - Impl.ODE.step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!)
          (y r.ts[i]!)) := by
  have : Inhabited X := ⟨0⟩
  obtain ⟨hsz1, hsz2, -⟩ := solve_sizes f t0 t1 (y t0) method cfg errNorm r hr
  obtain ⟨-, hend1, hend2⟩ := solve_success_end f t0 t1 (y t0) method cfg errNorm r hr hsucc
  obtain ⟨hts0, -, hmono, hsingle⟩ := solve_ts_strictMono f t0 t1 (y t0) method cfg errNorm r hr
  obtain ⟨-, hxs0, hacc⟩ := solve_accepted f t0 t1 (y t0) method cfg errNorm
  rw [← hr] at hxs0 hacc
  have hback_ts : r.ts.back! = r.ts[r.steps]! := by simp [Array.back!, hsz1]
  have hback_xs : r.xs.back! = r.xs[r.steps]! := by simp [Array.back!, hsz2, hsz1]
  rcases ht.eq_or_lt with h01 | h01
  · -- no step: `t0 = t1`
    subst h01
    have hn : r.steps = 0 := by have := hsingle rfl; omega
    rw [hn]
    simp only [Finset.range_zero, Finset.sum_empty]
    have : r.x = y t0 := by rw [hend2, hback_xs, hn, hxs0]
    rw [this, sub_self, map_zero p]
  · -- the chain
    have hpos : ∀ k, k < r.steps → 0 < r.ts[k + 1]! - r.ts[k]! := by
      intro k hk
      have := hmono k (by omega)
      have h01' : 0 < t1 - t0 := sub_pos.mpr h01
      exact pos_of_mul_pos_right this h01'.le
    have key := Theory.ODE.chain_error_le_times p
      (fun k u => Impl.ODE.step method f r.ts[k]! (r.ts[k + 1]! - r.ts[k]!) u)
      (fun k => r.ts[k]!) Λ r.steps hΛ0 (fun k hk => sub_nonneg.mp (hpos k hk).le)
      (fun k hk u v => hlip k hk (hpos k hk).le u v)
      (fun k => r.xs[k]!) (fun k => y r.ts[k]!)
      (by show r.xs[0]! = y r.ts[0]!; rw [hxs0, hts0])
      (fun k hk => (hacc k (by omega)).1)
    rw [← hback_ts, hend1, ← hback_xs, ← hend2] at key
    exact key

omit [Inhabited X] in
/-- Global error of `solve` along the solution `y` with `y t0 = x0`, for an `L`-Lipschitz `f` (in the seminorm `p`): if
it ends in `.success` and every accepted step `hᵢ = tᵢ₊₁ − tᵢ` has `hᵢ L ≤ 1`, then
`p (r.x − y t1) ≤ ∑ᵢ e^{Λ (t1 − tᵢ₊₁)} * p (y tᵢ₊₁ − step … tᵢ hᵢ (y tᵢ))`, with
`Λ = rkIncrementLipschitz … L` (the coefficients enter as plain functions, GAP(N14); the base
`Method.incrementLipschitz` unfolds to this). Each step is `(1 + hᵢ Λ)`-Lipschitz
(`rkStep_lipschitz` through `step_eq_rkStep`, `Λ ≥ 0` by `rk_iSup_nonneg`), so
`solve_error_le_of_lipschitz_seminorm` applies. Consistency is not needed: the local errors are the
terms of the sum.
Proof: routine (`solve_error_le_of_lipschitz_seminorm`, `rkStep_lipschitz`). -/
theorem solve_error_le_seminorm (p : Seminorm ℝ X) (f : ℝ → X → X)
    (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = Impl.ODE.solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t u v, p (f t u - f t v) ≤ L * p (u - v))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    p (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (Theory.ODE.rkIncrementLipschitz
          (fun i j : Fin method.stages => method.tableau.a[i, j])
          (fun i : Fin method.stages => method.tableau.b[i]) L * (t1 - r.ts[i + 1]!)) *
        p (y r.ts[i + 1]! - Impl.ODE.step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!)
          (y r.ts[i]!)) := by
  have hΛ0 : 0 ≤ Theory.ODE.rkIncrementLipschitz
      (fun i j : Fin method.stages => method.tableau.a[i, j])
      (fun i : Fin method.stages => method.tableau.b[i]) L := by
    unfold Theory.ODE.rkIncrementLipschitz
    have hα := Theory.ODE.rk_iSup_nonneg (fun i j : Fin method.stages => method.tableau.a[i, j])
    have hL0 : (0 : ℝ) ≤ L := L.2
    positivity
  refine solve_error_le_of_lipschitz_seminorm p f y t0 t1 ht method cfg errNorm r hr hsucc _ hΛ0
    (fun k hk hk0 u v => ?_)
  simp only [step_eq_rkStep]
  refine (Theory.ODE.rkStep_lipschitz p _ _ _ f _ _ u v L hL hk0 (hh k hk)).trans (le_of_eq ?_)
  ring

end ChainLaws

section Rnorm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ] [LawfulRNorm X]

/-- `solve_error_le_of_lipschitz_seminorm` in `RNorm.rnorm`, a seminorm (`LawfulRNorm`). Proof: routine (`Seminorm.of`). -/
theorem solve_error_le_of_lipschitz
    (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = Impl.ODE.solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hlip : ∀ k, k < r.steps → 0 ≤ r.ts[k + 1]! - r.ts[k]! → ∀ u v,
      RNorm.rnorm (Impl.ODE.step method f r.ts[k]! (r.ts[k + 1]! - r.ts[k]!) u -
          Impl.ODE.step method f r.ts[k]! (r.ts[k + 1]! - r.ts[k]!) v) ≤
        (1 + Λ * (r.ts[k + 1]! - r.ts[k]!)) * RNorm.rnorm (u - v)) :
    RNorm.rnorm (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (Λ * (t1 - r.ts[i + 1]!)) *
        RNorm.rnorm (y r.ts[i + 1]! - Impl.ODE.step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!)
          (y r.ts[i]!)) :=
  solve_error_le_of_lipschitz_seminorm
    (Seminorm.of (RNorm.rnorm : X → ℝ) LawfulRNorm.rnorm_add_le fun c v => by
      rw [LawfulRNorm.rnorm_smul, Real.norm_eq_abs])
    f y t0 t1 ht method cfg errNorm r hr hsucc Λ hΛ0 hlip

/-- `solve_error_le_seminorm` in `RNorm.rnorm`: the global error of `solve` along `y`, for an
`L`-Lipschitz `f` in `rnorm`, a seminorm (`LawfulRNorm`). `_hy` is unused. Proof: routine
(`Seminorm.of`). -/
theorem solve_error_le
    (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (_hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ X) (r : Result ℝ X)
    (hr : r = Impl.ODE.solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    RNorm.rnorm (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (Theory.ODE.rkIncrementLipschitz
          (fun i j : Fin method.stages => method.tableau.a[i, j])
          (fun i : Fin method.stages => method.tableau.b[i]) L * (t1 - r.ts[i + 1]!)) *
        RNorm.rnorm (y r.ts[i + 1]! - Impl.ODE.step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!)
          (y r.ts[i]!)) :=
  solve_error_le_seminorm
    (Seminorm.of (RNorm.rnorm : X → ℝ) LawfulRNorm.rnorm_add_le fun c v => by
      rw [LawfulRNorm.rnorm_smul, Real.norm_eq_abs])
    f y t0 t1 ht method cfg errNorm r hr hsucc L hL hh

end Rnorm

end SciLean.Spec.ODE