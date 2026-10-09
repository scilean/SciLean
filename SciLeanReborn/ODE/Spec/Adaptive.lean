module

public import SciLeanReborn.ODE.Impl.Adaptive
public import SciLeanReborn.ODE.Spec.Fixed
public import SciLeanReborn.ODE.Spec.Step
public import SciLeanReborn.LinearAlgebra.Spec.Scalar

/-!
# Spec: the adaptive loop, structurally

What `Impl.ODE.adaptiveLoop` does, independently of the numerics of the step: the loop returns
the same result whatever its observer does, the storing observer adds one entry to each array per
accepted step, and `.success` is only returned at the time `t1`.

* `adaptiveLoop_record`: the result, the stage buffers and the `fresh` flag do not depend on the
  observer or its state (induction on the fuel, like `fixedLoop_fst_record`); `adaptiveRun_record`
  and `adaptiveSolve_record` lift it.
* `adaptiveLoop_inv`: an invariant of the observer state that each recorded step maintains holds at
  the end, indexed by the number of accepted steps; `solve_loop_sizes` is the instance for the
  three arrays of `fixedStore`.
* `adaptiveLoop_success_t`: a loop that returns `.success` returns the time `t1`.
* `solve_of_ne`, `solve_of_eq`, `solveFinalInPlace_of_ne`: `Impl.ODE.solve` and
  `Impl.ODE.solveFinalInPlace` through the projections of the loop's result.
* `solveFinal_eq`, `solve_sizes`, `solve_success_end`: the base statements, at a general `R`
  (`solve_success_end_of_req` with the hypothesis that `req t0 t1` means `t0 = t1`, which
  `req_real` gives at `ℝ`: `solve_success_end`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean SciLeanReborn.ODE
open SciLeanReborn.Impl.LinearAlgebra (req)

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ### Independence of the observer -/

/-- Everything `adaptiveLoop` returns except the observer state (the result, the stage buffers and
the `fresh` flag) does not depend on the observer or on its initial state.
Proof: routine (induction on the fuel; the observer only feeds its own state). -/
theorem adaptiveLoop_record {s : ℕ} {α σ σ' : Type} (f : R → R^[I] → R^[I] → R^[I])
    (attempt : R → R → R^[I] → Vector (R^[I]) s → R^[I] → R^[I] → α →
      Vector (R^[I]) s × R^[I] × R^[I] × α)
    (attemptEvals : ℕ) (record : σ → R → R^[I] → Vector (R^[I]) s → σ)
    (record' : σ' → R → R^[I] → Vector (R^[I]) s → σ') (cfg : Config R)
    (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool) (fuel : ℕ) (t : R)
    (x : R^[I]) (habs : R) (ks : Vector (R^[I]) s) (arg err : R^[I]) (scratch : α)
    (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) (acc' : σ') :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record cfg ctl t1 dir reuse fsal fuel t x
      habs ks arg err scratch fresh rejected steps evals acc
    let b := Impl.ODE.adaptiveLoop f attempt attemptEvals record' cfg ctl t1 dir reuse fsal fuel t x
      habs ks arg err scratch fresh rejected steps evals acc'
    a.result = b.result ∧ a.ks = b.ks ∧ a.fresh = b.fresh := by
  induction fuel generalizing t x habs ks arg err scratch fresh rejected steps evals acc acc' with
  | zero => simp [Impl.ODE.adaptiveLoop]
  | succ fuel ih =>
    simp only [Impl.ODE.adaptiveLoop]
    split_ifs <;> first | exact ih .. | simp

/-- An invariant `P` of the observer state, indexed by the number of accepted steps, that each
recorded step maintains, holds at the end of the loop, with the number of accepted steps of the
result.
Proof: routine (induction on the fuel; only the accepted branches call the observer). -/
theorem adaptiveLoop_inv {s : ℕ} {α σ : Type} (f : R → R^[I] → R^[I] → R^[I])
    (attempt : R → R → R^[I] → Vector (R^[I]) s → R^[I] → R^[I] → α →
      Vector (R^[I]) s × R^[I] × R^[I] × α)
    (attemptEvals : ℕ) (record : σ → R → R^[I] → Vector (R^[I]) s → σ) (cfg : Config R)
    (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool) (P : σ → ℕ → Prop)
    (hP : ∀ acc n t x ks, P acc n → P (record acc t x ks) (n + 1)) (fuel : ℕ) (t : R)
    (x : R^[I]) (habs : R) (ks : Vector (R^[I]) s) (arg err : R^[I]) (scratch : α)
    (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) (h0 : P acc steps) :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record cfg ctl t1 dir reuse fsal fuel t x
      habs ks arg err scratch fresh rejected steps evals acc
    P a.acc a.result.steps := by
  induction fuel generalizing t x habs ks arg err scratch fresh rejected steps evals acc with
  | zero => simpa [Impl.ODE.adaptiveLoop] using h0
  | succ fuel ih =>
    simp only [Impl.ODE.adaptiveLoop]
    split_ifs <;>
      first
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h0
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ (hP _ _ _ _ _ h0)
      | exact hP _ _ _ _ _ h0
      | simpa using h0

/-- A loop that returns `.success` returns the time `t1`.
Proof: routine (induction on the fuel; `.success` is only produced by the accepted last step,
whose new time is `t1`). -/
theorem adaptiveLoop_success {s : ℕ} {α σ : Type} (f : R → R^[I] → R^[I] → R^[I])
    (attempt : R → R → R^[I] → Vector (R^[I]) s → R^[I] → R^[I] → α →
      Vector (R^[I]) s × R^[I] × R^[I] × α)
    (attemptEvals : ℕ) (record : σ → R → R^[I] → Vector (R^[I]) s → σ) (cfg : Config R)
    (ctl : Impl.ODE.Controller R) (t1 dir : R) (reuse fsal : Bool) (fuel : ℕ) (t : R)
    (x : R^[I]) (habs : R) (ks : Vector (R^[I]) s) (arg err : R^[I]) (scratch : α)
    (fresh rejected : Bool) (steps evals : ℕ) (acc : σ) :
    let a := Impl.ODE.adaptiveLoop f attempt attemptEvals record cfg ctl t1 dir reuse fsal fuel t x
      habs ks arg err scratch fresh rejected steps evals acc
    a.result.status = .success → a.result.t = t1 := by
  induction fuel generalizing t x habs ks arg err scratch fresh rejected steps evals acc with
  | zero => dsimp only; intro h; simp [Impl.ODE.adaptiveLoop] at h
  | succ fuel ih =>
    simp only [Impl.ODE.adaptiveLoop]
    intro h
    split_ifs at h ⊢ <;>
      first
      | exact ih _ _ _ _ _ _ _ _ _ _ _ _ h
      | rfl

/-! ### The set-up: `adaptiveRun` and `adaptiveSolve` -/

/-- `adaptiveRun` returns the same result, stage buffers and `fresh` flag whatever the observer.
Proof: routine (both branches run `adaptiveLoop`; `adaptiveLoop_record`). -/
theorem adaptiveRun_record {s : ℕ} {α σ σ' : Type} (f : R → R^[I] → R^[I] → R^[I])
    (attempt : R → R → R^[I] → Vector (R^[I]) s → R^[I] → R^[I] → α →
      Vector (R^[I]) s × R^[I] × R^[I] × α)
    (attemptEvals : ℕ) (record : σ → R → R^[I] → Vector (R^[I]) s → σ)
    (record' : σ' → R → R^[I] → Vector (R^[I]) s → σ') (cfg : Config R) (q : ℕ) (t0 t1 : R)
    (x0 : R^[I]) (reuse fsal : Bool) (ks : Vector (R^[I]) s) (arg err : R^[I]) (scratch : α)
    (acc : σ) (acc' : σ') :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record cfg q t0 t1 x0 reuse fsal ks arg err
      scratch acc
    let b := Impl.ODE.adaptiveRun f attempt attemptEvals record' cfg q t0 t1 x0 reuse fsal ks arg err
      scratch acc'
    a.result = b.result ∧ a.ks = b.ks ∧ a.fresh = b.fresh := by
  simp only [Impl.ODE.adaptiveRun]
  split_ifs <;> exact adaptiveLoop_record ..

/-- The invariant of `adaptiveLoop_inv` for `adaptiveRun`, which starts with no accepted step.
Proof: routine. -/
theorem adaptiveRun_inv {s : ℕ} {α σ : Type} (f : R → R^[I] → R^[I] → R^[I])
    (attempt : R → R → R^[I] → Vector (R^[I]) s → R^[I] → R^[I] → α →
      Vector (R^[I]) s × R^[I] × R^[I] × α)
    (attemptEvals : ℕ) (record : σ → R → R^[I] → Vector (R^[I]) s → σ) (cfg : Config R) (q : ℕ)
    (t0 t1 : R) (x0 : R^[I]) (reuse fsal : Bool) (ks : Vector (R^[I]) s) (arg err : R^[I])
    (scratch : α) (acc : σ) (P : σ → ℕ → Prop)
    (hP : ∀ acc n t x ks, P acc n → P (record acc t x ks) (n + 1)) (h0 : P acc 0) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record cfg q t0 t1 x0 reuse fsal ks arg err
      scratch acc
    P a.acc a.result.steps := by
  simp only [Impl.ODE.adaptiveRun]
  split_ifs <;> exact adaptiveLoop_inv _ _ _ _ _ _ _ _ _ _ P hP _ _ _ _ _ _ _ _ _ _ _ _ _ h0

/-- `adaptiveRun` returns `.success` only at the time `t1`. Proof: routine. -/
theorem adaptiveRun_success {s : ℕ} {α σ : Type} (f : R → R^[I] → R^[I] → R^[I])
    (attempt : R → R → R^[I] → Vector (R^[I]) s → R^[I] → R^[I] → α →
      Vector (R^[I]) s × R^[I] × R^[I] × α)
    (attemptEvals : ℕ) (record : σ → R → R^[I] → Vector (R^[I]) s → σ) (cfg : Config R) (q : ℕ)
    (t0 t1 : R) (x0 : R^[I]) (reuse fsal : Bool) (ks : Vector (R^[I]) s) (arg err : R^[I])
    (scratch : α) (acc : σ) :
    let a := Impl.ODE.adaptiveRun f attempt attemptEvals record cfg q t0 t1 x0 reuse fsal ks arg err
      scratch acc
    a.result.status = .success → a.result.t = t1 := by
  simp only [Impl.ODE.adaptiveRun]
  split_ifs <;> apply adaptiveLoop_success

/-- `adaptiveSolve` returns the same result, stage buffers and `fresh` flag whatever the observer.
Proof: routine (`adaptiveRun_record` in both branches of the kernel choice). -/
theorem adaptiveSolve_record {σ σ' : Type} (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R)
    (x0 : R^[I]) (method : Method R) (cfg : Config R)
    (record : σ → R → R^[I] → Vector (R^[I]) method.stages → σ)
    (record' : σ' → R → R^[I] → Vector (R^[I]) method.stages → σ') (acc : σ) (acc' : σ') :
    let a := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg record acc
    let b := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg record' acc'
    a.result = b.result ∧ a.ks = b.ks ∧ a.fresh = b.fresh := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split <;> exact adaptiveRun_record ..

/-- The invariant of `adaptiveLoop_inv` for `adaptiveSolve`. Proof: routine. -/
theorem adaptiveSolve_inv {σ : Type} (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (method : Method R) (cfg : Config R)
    (record : σ → R → R^[I] → Vector (R^[I]) method.stages → σ) (acc : σ) (P : σ → ℕ → Prop)
    (hP : ∀ acc n t x ks, P acc n → P (record acc t x ks) (n + 1)) (h0 : P acc 0) :
    let a := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg record acc
    P a.acc a.result.steps := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split <;> exact adaptiveRun_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P hP h0

/-- `adaptiveSolve` returns `.success` only at the time `t1`. Proof: routine. -/
theorem adaptiveSolve_success {σ : Type} (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R)
    (x0 : R^[I]) (method : Method R) (cfg : Config R)
    (record : σ → R → R^[I] → Vector (R^[I]) method.stages → σ) (acc : σ) :
    let a := Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg record acc
    a.result.status = .success → a.result.t = t1 := by
  unfold Impl.ODE.adaptiveSolve
  dsimp only
  split <;> apply adaptiveRun_success

/-! ### `solve` and `solveFinalInPlace` through the loop -/

/-- The storing observer's state after `n` accepted steps: three arrays of size `n`. -/
def StoreSizes {σ' : Type} (acc : Array R × Array σ' × Array σ') (n : ℕ) : Prop :=
  acc.1.size = n ∧ acc.2.1.size = n ∧ acc.2.2.size = n

/-- `Impl.ODE.solve` for `t0 ≠ t1` (`req t0 t1` false) in terms of the projections of the loop's
result: the storing solver is `adaptiveSolve` with the observer `fixedStore`, with the end point
pushed. Proof: `rfl` after the `if`. -/
theorem solve_of_ne (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R)
    (cfg : Config R) (h : ¬ req t0 t1 = true) :
    Impl.ODE.solve f t0 t1 x0 method cfg =
      let e := Impl.ODE.adaptiveSolve (fun t x _ => f t x) t0 t1 x0 method cfg
        (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
        ((#[], #[], #[]) : Array R × Array (R^[I]) × Array (R^[I]))
      let r := e.result
      let dx : R^[I] :=
        if hs : 0 < method.stages then (if e.fresh then e.ks[0] else f r.t r.x) else f r.t r.x
      { t := r.t, x := r.x, ts := e.acc.1.push r.t, xs := e.acc.2.1.push r.x,
        dxs := e.acc.2.2.push dx, status := r.status, steps := r.steps, evals := r.evals } := by
  unfold Impl.ODE.solve
  simp only [Bool.not_eq_true] at h
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `Impl.ODE.solve` for `t0 = t1` (`req t0 t1` true): the one-point arrays. Proof: `rfl` after
the `if`. -/
theorem solve_of_eq (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R)
    (cfg : Config R) (h : req t0 t1 = true) :
    Impl.ODE.solve f t0 t1 x0 method cfg =
      { t := t0, x := x0, ts := #[t0], xs := #[x0], dxs := #[f t0 x0], status := .success,
        steps := 0, evals := 0 } := by
  unfold Impl.ODE.solve
  simp only [h, ↓reduceIte]

/-- `Impl.ODE.solveFinalInPlace` for `t0 ≠ t1` is the result of `adaptiveSolve` with the unit
observer. Proof: `rfl` after the `if`. -/
theorem solveFinalInPlace_of_ne (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (method : Method R) (cfg : Config R) (h : ¬ req t0 t1 = true) :
    Impl.ODE.solveFinalInPlace f t0 t1 x0 method cfg =
      (Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg
        (fun (acc : Unit) (_ : R) (_ : R^[I]) (_ : Vector (R^[I]) method.stages) => acc) ()).result := by
  unfold Impl.ODE.solveFinalInPlace
  simp only [Bool.not_eq_true] at h
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `Impl.ODE.solveFinalInPlace` for `t0 = t1`. Proof: `rfl` after the `if`. -/
theorem solveFinalInPlace_of_eq (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (method : Method R) (cfg : Config R) (h : req t0 t1 = true) :
    Impl.ODE.solveFinalInPlace f t0 t1 x0 method cfg =
      { t := t0, x := x0, status := .success, steps := 0, evals := 0 } := by
  unfold Impl.ODE.solveFinalInPlace
  simp only [h, ↓reduceIte]

/-- The final-state adaptive solver is the storing one without its arrays: all five fields agree
(`evals` counts only the calls the integration needs, not the calls for `dxs`). The observer of
the loop does not influence the result.
Proof: routine (`adaptiveSolve_record`; the other fields by unfolding). -/
theorem solveFinal_eq (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R)
    (cfg : Config R) :
    Impl.ODE.solveFinalInPlace (fun t x _ => f t x) t0 t1 x0 method cfg =
      (Impl.ODE.solve f t0 t1 x0 method cfg).final := by
  by_cases h : req t0 t1 = true
  · rw [solveFinalInPlace_of_eq _ _ _ _ _ _ h, solve_of_eq _ _ _ _ _ _ h]
    rfl
  · rw [solveFinalInPlace_of_ne _ _ _ _ _ _ h, solve_of_ne _ _ _ _ _ _ h]
    exact (adaptiveSolve_record (fun t x _ => f t x) t0 t1 x0 method cfg _ _ _ _).1

/-- `ts`, `xs` and `dxs` of `solve` have `steps + 1` entries: the storing observer adds one entry
to each array per accepted step, the loop adds one to `steps`, and the end point is pushed.
Proof: routine (`adaptiveSolve_inv` with `StoreSizes`, `Array.size_push`). -/
theorem solve_sizes (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R)
    (cfg : Config R) (r : Result R (R^[I])) (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size := by
  subst hr
  by_cases h : req t0 t1 = true
  · rw [solve_of_eq _ _ _ _ _ _ h]
    simp
  · rw [solve_of_ne _ _ _ _ _ _ h]
    have key := adaptiveSolve_inv (fun t x _ => f t x) t0 t1 x0 method cfg
      (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
      ((#[], #[], #[]) : Array R × Array (R^[I]) × Array (R^[I])) (fun acc n => StoreSizes acc n)
      (fun acc n t x ks hn => by
        obtain ⟨h1, h2, h3⟩ := hn
        simp [StoreSizes, Impl.ODE.fixedStore, h1, h2, h3])
      (by simp [StoreSizes])
    obtain ⟨h1, h2, h3⟩ := key
    simp only [Array.size_push, h1, h2, h3, and_self]

/-- A `solve` that ends in `.success` ends exactly at `t1`, with the last accepted point: `.success`
is only returned after an accepted last step, whose new time is `t1` itself (or for `t0 = t1`,
without a step), and `solve` pushes `(t, x)` last. At a general `R`, with the hypothesis that
`req t0 t1` means `t0 = t1` (at `ℝ`, `req_real`).
Proof: routine (`adaptiveSolve_success`, `Array.back!` of a `push`). -/
theorem solve_success_end_of_req [Inhabited R] [Inhabited (R^[I])] (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R)
    (cfg : Config R) (hreq : req t0 t1 = true → t0 = t1) (r : Result R (R^[I]))
    (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! := by
  subst hr
  by_cases h : req t0 t1 = true
  · rw [solve_of_eq _ _ _ _ _ _ h]
    simp [hreq h]
  · rw [solve_of_ne _ _ _ _ _ _ h] at hsucc ⊢
    have ht := adaptiveSolve_success (fun t x _ => f t x) t0 t1 x0 method cfg
      (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
      ((#[], #[], #[]) : Array R × Array (R^[I]) × Array (R^[I])) hsucc
    simp [ht]

/-- `solve_success_end_of_req` at `ℝ`, where `req t0 t1` means `t0 = t1` (`req_real`). Proof:
routine. -/
theorem solve_success_end {I : Type} {nI : ℕ} [IndexType I nI] (f : ℝ → ℝ^[I] → ℝ^[I])
    (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) (r : Result ℝ (ℝ^[I]))
    (hr : r = Impl.ODE.solve f t0 t1 x0 method cfg) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  solve_success_end_of_req f t0 t1 x0 method cfg
    (fun h => by simpa [Spec.LinearAlgebra.req_real] using h) r hr hsucc

end SciLeanReborn.Spec.ODE
