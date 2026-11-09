module

public import SciLean.ODE.Internal.Impl.Fixed
public import SciLean.ODE.Internal.Spec.Step
public import SciLean.ODE.Internal.Theory.Gronwall
public import SciLean.ODE.Internal.Theory.Lipschitz

/-!
# Spec: the fixed-step loop at `ℝ`

The state of `Impl.ODE.fixedLoop` is the iterate of `step` on the grid `tₙ = t0 + n h`, whatever
the observer records.

* `fixedLoop_fst_record`: the final state does not depend on the observer.
* `fixedLoop_step_eq`: one loop step, `addCombination` of the stages, is `Impl.ODE.step`.
* `fixedLoop_fst_eq`: the state after `m` more steps is the `(n + m)`-th iterate (`Nat.rec` form of
  `solveFixed_eq_iterate`).
* `solveFixedFinal_eq`: the final-state solver is the storing solver without its arrays.
* `solveFixed_eq_iterate`, `solveFixed_sizes`: the storing solver's nodes and array sizes.
* `solveFixed_error_le`: the global error bound, from the Lipschitz bound of the step
  (`rkStep_lipschitz`) and the discrete Grönwall bound (`iterate_error_le`).
-/

@[expose] public section

namespace SciLean.Spec.ODE

open NumLean SciLean.ODE

section Generic

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

omit [SMul R X] [AddGroupOps X] in
/-- The state computed by `fixedLoop` does not depend on the observer or its state.
Proof: routine (induction on the fuel; the observer only feeds its own state). -/
theorem fixedLoop_fst_record [CopyInto X] {s : ℕ} {σ σ' : Type} (tab : Tableau R s)
    (f : R → X → X → X) (record : σ → R → X → Vector X s → σ)
    (record' : σ' → R → X → Vector X s → σ') (t0 h : R) (fuel n : ℕ) (x : X)
    (ks : Vector X s) (arg : X) (acc : σ) (acc' : σ') :
    (Impl.ODE.fixedLoop tab f record t0 h fuel n x ks arg acc).1 =
      (Impl.ODE.fixedLoop tab f record' t0 h fuel n x ks arg acc').1 := by
  induction fuel generalizing n x ks arg acc acc' with
  | zero => rfl
  | succ fuel ih =>
    simp only [Impl.ODE.fixedLoop]
    exact ih _ _ _ _ _ _

end Generic

section Real

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- One loop step: the combination of the stages of the step is `Impl.ODE.step`, for an in-place
`f` that computes `fp`, whatever the buffers hold.
Proof: routine (`addCombination_eq`, `stages_eq` with `i0 = 0`, `step_eq_rkStep`). -/
theorem fixedLoop_step_eq
    [CopyInto X] (method : Method ℝ) (f : ℝ → X → X → X)
    (fp : ℝ → X → X) (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X)
    (ks : Vector (X) method.stages) (arg : X) :
    Impl.ODE.addCombination method.tableau.b h
        (Impl.ODE.stages method.tableau f t h x 0 ks arg).1 x =
      Impl.ODE.step method fp t h x := by
  have hk := stages_eq method.tableau f fp hf t h x 0 ks arg
    (fun j hj => absurd hj (Nat.not_lt_zero _))
  rw [step_eq_rkStep, addCombination_eq]
  simp only [Theory.ODE.rkStep, Theory.ODE.rkIncrement]
  congr 3
  funext i
  rw [Fin.getElem_fin, ← hk i]

/-- The state after `m` more steps from the `n`-th iterate `Nat.rec x0 F n` of
`F k u = step method fp (t0 + k * h) h u` is the `(n + m)`-th iterate, whatever the buffers and the
observer.
Proof: routine (induction on `m` generalizing `n`, the buffers and the observer state;
`fixedLoop_step_eq`). -/
theorem fixedLoop_fst_eq
    [CopyInto X] {σ : Type} (method : Method ℝ) (f : ℝ → X → X → X)
    (fp : ℝ → X → X) (hf : ∀ t x dx, f t x dx = fp t x)
    (record : σ → ℝ → X → Vector (X) method.stages → σ) (t0 h : ℝ) (x0 : X)
    (m n : ℕ) (ks : Vector (X) method.stages) (arg : X) (acc : σ) :
    (Impl.ODE.fixedLoop method.tableau f record t0 h m n
        (Nat.rec (motive := fun _ => X) x0
          (fun k u => Impl.ODE.step method fp (t0 + k * h) h u) n) ks arg acc).1 =
      Nat.rec (motive := fun _ => X) x0
        (fun k u => Impl.ODE.step method fp (t0 + k * h) h u) (n + m) := by
  induction m generalizing n ks arg acc with
  | zero => rfl
  | succ m ih =>
    simp only [Impl.ODE.fixedLoop]
    rw [fixedLoop_step_eq method f fp hf]
    exact (ih (n + 1) _ _ _).trans (by rw [show n + 1 + m = n + (m + 1) by omega])

/-- Reading an earlier entry of an array after a `push`. Proof: routine. -/
theorem push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α) (k : ℕ)
    (hk : k < a.size) : (a.push x)[k]! = a[k]! := by
  simp [getElem!_def, Array.getElem?_push, hk.ne]

/-- Reading the pushed entry. Proof: routine. -/
theorem push_getElem!_size {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  simp

/-- Reading the pushed entry at a known size. Proof: routine. -/
theorem push_getElem!_eq {α : Type} [Inhabited α] (a : Array α) (x : α) (n : ℕ)
    (h : a.size = n) : (a.push x)[n]! = x := by
  subst h; exact push_getElem!_size a x

/-- The invariant of the storing observer `fixedStore`: if the observer state holds the nodes
`0 … n − 1` (`ts`, `xs`, `dxs` of size `n`, `tₖ = t0 + k * h`, `xₖ` the `k`-th iterate of
`F k u = step method f (t0 + k * h) h u` from `x0`), then after `m` more steps of `fixedLoop` from
the `n`-th iterate it holds the nodes `0 … n + m − 1`. The values of `dxs` are not tracked.
Proof: routine (induction on `m`; `fixedLoop_step_eq` for the state, `push_getElem!_*`). -/
theorem fixedLoop_fixedStore
    [CopyInto X] [Inhabited X] (method : Method ℝ) (f : ℝ → X → X) (useFirst : Bool)
    (t0 h : ℝ) (x0 : X) (m n : ℕ) (ks : Vector (X) method.stages) (arg : X)
    (acc : Array ℝ × Array (X) × Array (X))
    (hs1 : acc.1.size = n) (hs2 : acc.2.1.size = n) (hs3 : acc.2.2.size = n)
    (hts : ∀ k, k < n → acc.1[k]! = t0 + k * h)
    (hxs : ∀ k, k < n → acc.2.1[k]! = Nat.rec (motive := fun _ => X) x0
      (fun k u => Impl.ODE.step method f (t0 + k * h) h u) k) :
    let r := (Impl.ODE.fixedLoop method.tableau (fun t x _ => f t x)
      (Impl.ODE.fixedStore f useFirst) t0 h m n
      (Nat.rec (motive := fun _ => X) x0
        (fun k u => Impl.ODE.step method f (t0 + k * h) h u) n) ks arg acc).2
    r.1.size = n + m ∧ r.2.1.size = n + m ∧ r.2.2.size = n + m ∧
    (∀ k, k < n + m → r.1[k]! = t0 + k * h) ∧
    (∀ k, k < n + m → r.2.1[k]! = Nat.rec (motive := fun _ => X) x0
      (fun k u => Impl.ODE.step method f (t0 + k * h) h u) k) := by
  induction m generalizing n ks arg acc with
  | zero => exact ⟨hs1, hs2, hs3, hts, hxs⟩
  | succ m ih =>
    simp only [Impl.ODE.fixedLoop]
    rw [fixedLoop_step_eq method (fun t x _ => f t x) f (fun _ _ _ => rfl)]
    rw [show n + (m + 1) = n + 1 + m by omega]
    refine ih (n + 1) _ _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Impl.ODE.fixedStore, hs1]
    · simp [Impl.ODE.fixedStore, hs2]
    · simp [Impl.ODE.fixedStore, hs3]
    · intro k hk
      simp only [Impl.ODE.fixedStore]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [push_getElem!_lt _ _ _ (by omega), hts k hk]
      · rw [← hs1, push_getElem!_size]
    · intro k hk
      simp only [Impl.ODE.fixedStore]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [push_getElem!_lt _ _ _ (by omega), hxs k hk]
      · rw [← hs2, push_getElem!_size]

omit [Module ℝ X] [LawfulAxpy ℝ X] in
/-- `Impl.ODE.solveFixed` in terms of the projections of its loop result. Proof: `rfl`. -/
theorem solveFixed_eq_loop [RNorm X ℝ] (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (steps : ℕ) (method : Method ℝ) :
    Impl.ODE.solveFixed f t0 t1 x0 steps method =
      letI : CopyInto X := CopyInto.byValue X
      let L := Impl.ODE.fixedLoop method.tableau (fun t x _ => f t x)
        (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau)) t0
        ((t1 - t0) / (steps : ℝ)) steps 0 x0 (Vector.replicate method.stages (0 : X))
        (0 : X)
        (Array.emptyWithCapacity (steps + 1), Array.emptyWithCapacity (steps + 1),
          Array.emptyWithCapacity (steps + 1))
      { t := Impl.ODE.fixedEndTime t0 t1 steps, x := L.1,
        ts := L.2.1.push (Impl.ODE.fixedEndTime t0 t1 steps),
        xs := L.2.2.1.push L.1,
        dxs := L.2.2.2.push (f (Impl.ODE.fixedEndTime t0 t1 steps) L.1),
        status := Impl.ODE.fixedStatus t0 t1 steps L.1, steps,
        evals := steps * method.stages } := rfl

/-- The nodes `0 … steps − 1` held by the storing observer after the loop of `solveFixed`, and the
final state. Proof: routine (`fixedLoop_fixedStore`, `fixedLoop_fst_eq` from `n = 0`). -/
theorem solveFixed_loop [Inhabited X] (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (steps : ℕ) (method : Method ℝ) :
    let h := (t1 - t0) / (steps : ℝ)
    letI : CopyInto X := CopyInto.byValue X
    let L := Impl.ODE.fixedLoop method.tableau (fun t x _ => f t x)
        (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau)) t0 h steps 0 x0
        (Vector.replicate method.stages (0 : X)) (0 : X)
        (Array.emptyWithCapacity (steps + 1), Array.emptyWithCapacity (steps + 1),
          Array.emptyWithCapacity (steps + 1))
    L.2.1.size = steps ∧ L.2.2.1.size = steps ∧ L.2.2.2.size = steps ∧
    (∀ k, k < steps → L.2.1[k]! = t0 + k * h) ∧
    (∀ k, k < steps → L.2.2.1[k]! = Nat.rec (motive := fun _ => X) x0
      (fun k u => Impl.ODE.step method f (t0 + k * h) h u) k) ∧
    L.1 = Nat.rec (motive := fun _ => X) x0
      (fun k u => Impl.ODE.step method f (t0 + k * h) h u) steps := by
  intro h L
  let : CopyInto X := CopyInto.byValue X
  have key := fixedLoop_fixedStore method f (Impl.ODE.firstStageIsDerivative method.tableau)
    t0 h x0 steps 0 (Vector.replicate method.stages (0 : X)) (0 : X)
    (Array.emptyWithCapacity (steps + 1), Array.emptyWithCapacity (steps + 1),
      Array.emptyWithCapacity (steps + 1))
    (by simp) (by simp) (by simp) (fun k hk => absurd hk (Nat.not_lt_zero _))
    (fun k hk => absurd hk (Nat.not_lt_zero _))
  have hx := fixedLoop_fst_eq method (fun t x _ => f t x) f (fun _ _ _ => rfl)
    (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau)) t0 h x0 steps 0
    (Vector.replicate method.stages (0 : X)) (0 : X)
    (Array.emptyWithCapacity (steps + 1), Array.emptyWithCapacity (steps + 1),
      Array.emptyWithCapacity (steps + 1))
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  rw [Nat.zero_add] at k1 k2 k3 k4 k5 hx
  exact ⟨k1, k2, k3, k4, k5, hx⟩

/-- `ts`, `xs` and `dxs` of `solveFixed` have `steps + 1` entries (also for `steps = 0`).
Proof: routine (`solveFixed_loop`, `Array.size_push`). -/
theorem solveFixed_sizes [RNorm X ℝ] (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (steps : ℕ) (method : Method ℝ) (r : Result ℝ X)
    (hr : r = Impl.ODE.solveFixed f t0 t1 x0 steps method) :
    r.ts.size = steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size := by
  have : Inhabited X := ⟨0⟩
  obtain ⟨h1, h2, h3, -⟩ := solveFixed_loop f t0 t1 x0 steps method
  subst hr
  rw [solveFixed_eq_loop]
  simp only [Array.size_push, h1, h2, h3, and_self]

/-- `solveFixed` is the `steps`-fold iterate of `step` on the grid `tₙ = t0 + n h`: `ts[n]!` and
`xs[n]!` for `n ≤ steps`, ending at `t1` with `x = xs[steps]!` and status `.success`. Proof:
routine (`solveFixed_loop`, the `push` lemmas, and `t1 = t0 + steps * h` for `steps ≠ 0`). -/
theorem solveFixed_eq_iterate [Inhabited X] [RNorm X ℝ] (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (steps : ℕ) (method : Method ℝ) (hsteps : 0 < steps)
    (r : Result ℝ X) (hr : r = Impl.ODE.solveFixed f t0 t1 x0 steps method) :
    (∀ n, n ≤ steps → r.ts[n]! = t0 + n * ((t1 - t0) / steps) ∧
      r.xs[n]! = Nat.rec (motive := fun _ => X) x0
        (fun k x => Impl.ODE.step method f (t0 + k * ((t1 - t0) / steps)) ((t1 - t0) / steps) x)
        n) ∧
    r.t = t1 ∧ r.x = r.xs[steps]! ∧ r.status = .success := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := solveFixed_loop f t0 t1 x0 steps method
  have hne : (steps : ℝ) ≠ 0 := by exact_mod_cast hsteps.ne'
  have hend : Impl.ODE.fixedEndTime t0 t1 steps = t1 := by
    simp [Impl.ODE.fixedEndTime, hsteps.ne']
  have ht1 : t1 = t0 + steps * ((t1 - t0) / steps) := by field_simp; ring
  subst hr
  rw [solveFixed_eq_loop]
  simp only [hend]
  have hs : ∀ z : ℝ, Impl.LinearAlgebra.reqStrict z z = true := fun z => by
    simp [Impl.LinearAlgebra.reqStrict]
  refine ⟨fun n hn => ?_, trivial, ?_, by simp [Impl.ODE.fixedStatus, hsteps.ne', hs]⟩
  · rcases Nat.lt_or_eq_of_le hn with hn | rfl
    · rw [push_getElem!_lt _ _ _ (by omega), push_getElem!_lt _ _ _ (by omega)]
      exact ⟨h4 n hn, h5 n hn⟩
    · rw [push_getElem!_eq _ _ _ h1, push_getElem!_eq _ _ _ h2, h6]
      exact ⟨ht1, rfl⟩
  · rw [push_getElem!_eq _ _ _ h2]

/-- The final-state fixed-step solver is the storing one without its arrays: all five fields
agree. The two solvers copy differently (the in-place one with the `CopyInto` of the state, the
pure one by value), and both compute the iterates of `step`.
Proof: routine (`fixedLoop_fst_eq` for both loops; the other fields by unfolding). -/
theorem solveFixedFinal_eq [CopyInto X] [RNorm X ℝ] (f : ℝ → X → X)
    (t0 t1 : ℝ) (x0 : X) (steps : ℕ) (method : Method ℝ) :
    Impl.ODE.solveFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method =
      (Impl.ODE.solveFixed f t0 t1 x0 steps method).final := by
  unfold Impl.ODE.solveFixedFinalInPlace Impl.ODE.solveFixed Result.final
  simp only
  have h1 := fixedLoop_fst_eq method (fun t x _ => f t x) f (fun _ _ _ => rfl)
    (fun (acc : Unit) _ _ _ => acc) t0 ((t1 - t0) / (steps : ℝ)) x0 steps 0
    (Vector.replicate method.stages (0 : X)) (0 : X) ()
  let : CopyInto X := CopyInto.byValue X
  have h2 := fixedLoop_fst_eq method (fun t x _ => f t x) f (fun _ _ _ => rfl)
    (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau)) t0
    ((t1 - t0) / (steps : ℝ)) x0 steps 0 (Vector.replicate method.stages (0 : X))
    (0 : X)
    (Array.emptyWithCapacity (steps + 1), Array.emptyWithCapacity (steps + 1),
      Array.emptyWithCapacity (steps + 1))
  have hx := h1.trans h2.symm
  congr 1
  exact congrArg (Impl.ODE.fixedStatus t0 t1 steps) hx

end Real

section Seminorm

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- Global error `≤ C (e^{Λ (t1 − t0)} − 1) / Λ * hᵖ` of `solveFixed` along a solution `y`, for an
`L`-Lipschitz `f`, `h * L ≤ 1`, `Λ = rkIncrementLipschitz … L > 0` and the local error bound
`hloc`. The coefficients enter `Λ` as plain functions (GAP(N14)); the base
`Method.incrementLipschitz` unfolds to this. Consistency is carried by `hloc`. The error is measured in a seminorm `p`.
Proof: planned (`solveFixed_eq_iterate`, `rkStep_lipschitz` with `q = h Λ`, `iterate_error_le`
with `δ = C hᵖ⁺¹`; `h = 0` is the identity step). -/
theorem solveFixed_error_le_seminorm [RNorm X ℝ] (p : Seminorm ℝ X) (method : Method ℝ)
    (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (L : NNReal) (hL : ∀ t u v, p (f t u - f t v) ≤ L * p (u - v))
    (hΛ : 0 < Theory.ODE.rkIncrementLipschitz
      (fun i j : Fin method.stages => method.tableau.a[i, j])
      (fun i : Fin method.stages => method.tableau.b[i]) L)
    (C : ℝ)
    (hloc : ∀ t h, t0 ≤ t → 0 ≤ h → t + h ≤ t1 →
      p (y (t + h) - Impl.ODE.step method f t h (y t)) ≤ C * h ^ (method.order + 1))
    (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / steps * L ≤ 1) :
    p ((Impl.ODE.solveFixed f t0 t1 (y t0) steps method).x - y t1) ≤
      C * (Real.exp (Theory.ODE.rkIncrementLipschitz
          (fun i j : Fin method.stages => method.tableau.a[i, j])
          (fun i : Fin method.stages => method.tableau.b[i]) L * (t1 - t0)) - 1) /
        Theory.ODE.rkIncrementLipschitz (fun i j : Fin method.stages => method.tableau.a[i, j])
          (fun i : Fin method.stages => method.tableau.b[i]) L *
        ((t1 - t0) / steps) ^ method.order := by
  generalize hΛdef : Theory.ODE.rkIncrementLipschitz _ _ L = Λ at hΛ ⊢
  set h : ℝ := (t1 - t0) / steps with hhdef
  have hne : (steps : ℝ) ≠ 0 := by exact_mod_cast hsteps.ne'
  have hs : (steps : ℝ) * h = t1 - t0 := by rw [hhdef]; field_simp
  have h0 : 0 ≤ h := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have : Inhabited X := ⟨0⟩
  obtain ⟨-, -, hxx, -⟩ := solveFixed_eq_iterate f t0 t1 (y t0) steps method hsteps _ rfl
  have hit := (solveFixed_eq_iterate f t0 t1 (y t0) steps method hsteps _ rfl).1 steps le_rfl
  rw [← hhdef] at hit
  rw [hxx, hit.2]
  rcases h0.eq_or_lt with h00 | hpos
  · -- `h = 0`: every step is the identity
    have hF : ∀ k : ℕ, ∀ u : X, Impl.ODE.step method f (t0 + k * h) h u = u := by
      intro k u
      rw [← h00, step_eq_rkStep, Theory.ODE.rkStep_zero]
    have hrec : ∀ n : ℕ, Nat.rec (motive := fun _ => X) (y t0)
        (fun k x => Impl.ODE.step method f (t0 + k * h) h x) n = y t0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact (hF n _).trans ih
    have h1 : t1 = t0 := by
      have := hs; rw [← h00] at this; linarith
    rw [hrec, h1, sub_self, map_zero p]
    simp
  · have hq : 0 < h * Λ := mul_pos hpos hΛ
    have hlip : ∀ k < steps, ∀ u v : X,
        p (Impl.ODE.step method f (t0 + k * h) h u - Impl.ODE.step method f (t0 + k * h) h v) ≤
          (1 + h * Λ) * p (u - v) := by
      intro k _ u v
      rw [step_eq_rkStep, step_eq_rkStep]
      rw [← hΛdef]
      exact Theory.ODE.rkStep_lipschitz p _ _ _ f _ h u v L hL h0 hh
    have hloc' : ∀ k < steps, p (y (t0 + ((k + 1 : ℕ) : ℝ) * h) -
        Impl.ODE.step method f (t0 + k * h) h (y (t0 + k * h))) ≤ C * h ^ (method.order + 1) := by
      intro k hk
      have hk' : (k + 1 : ℝ) ≤ steps := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have e : t0 + ((k + 1 : ℕ) : ℝ) * h = t0 + k * h + h := by push_cast; ring
      have hle1 : t0 ≤ t0 + k * h := by have := mul_nonneg hk0 h0; linarith
      have hle2 : t0 + k * h + h ≤ t1 := by
        have := mul_le_mul_of_nonneg_right hk' h0
        linarith
      rw [e]
      exact hloc (t0 + k * h) h hle1 h0 hle2
    have key := Theory.ODE.iterate_error_le p
      (fun k u => Impl.ODE.step method f (t0 + k * h) h u) (fun k : ℕ => y (t0 + k * h)) steps
      (h * Λ) (C * h ^ (method.order + 1)) hq hlip hloc'
    have e0 : y (t0 + ((0 : ℕ) : ℝ) * h) = y t0 := by simp
    have e1 : y (t0 + (steps : ℝ) * h) = y t1 := by rw [hs]; congr 1; ring
    rw [e0, e1] at key
    refine key.trans (le_of_eq ?_)
    have : (steps : ℝ) * (h * Λ) = Λ * (t1 - t0) := by rw [← hs]; ring
    rw [this]
    field_simp
    ring

end Seminorm

section Rnorm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ] [LawfulRNorm X]

/-- Global error of `solveFixed` in `RNorm.rnorm`: `solveFixed_error_le_seminorm` for the seminorm
built from `rnorm` (a continuous seminorm: `LawfulRNorm`), with the Lipschitz bound of `f` and the
local error `hloc` in `rnorm` too. Proof: routine (`solveFixed_error_le_seminorm`). -/
theorem solveFixed_error_le (method : Method ℝ) (f : ℝ → X → X) (y : ℝ → X) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (_hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hΛ : 0 < Theory.ODE.rkIncrementLipschitz
      (fun i j : Fin method.stages => method.tableau.a[i, j])
      (fun i : Fin method.stages => method.tableau.b[i]) L)
    (C : ℝ)
    (hloc : ∀ t h, t0 ≤ t → 0 ≤ h → t + h ≤ t1 →
      RNorm.rnorm (y (t + h) - Impl.ODE.step method f t h (y t)) ≤ C * h ^ (method.order + 1))
    (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / steps * L ≤ 1) :
    RNorm.rnorm ((Impl.ODE.solveFixed f t0 t1 (y t0) steps method).x - y t1) ≤
      C * (Real.exp (Theory.ODE.rkIncrementLipschitz
          (fun i j : Fin method.stages => method.tableau.a[i, j])
          (fun i : Fin method.stages => method.tableau.b[i]) L * (t1 - t0)) - 1) /
        Theory.ODE.rkIncrementLipschitz (fun i j : Fin method.stages => method.tableau.a[i, j])
          (fun i : Fin method.stages => method.tableau.b[i]) L *
        ((t1 - t0) / steps) ^ method.order :=
  solveFixed_error_le_seminorm
    (Seminorm.of (RNorm.rnorm : X → ℝ) LawfulRNorm.rnorm_add_le fun c v => by
      rw [LawfulRNorm.rnorm_smul, Real.norm_eq_abs])
    method f y t0 t1 ht L hL hΛ C hloc steps hsteps hh

end Rnorm

end SciLean.Spec.ODE
