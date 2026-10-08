module

public import SciLeanReborn.ODE.Impl.Fixed
public import SciLeanReborn.ODE.Spec.Step

/-!
# Spec: the fixed-step loop at `ℝ`

The state of `Impl.ODE.fixedLoop` is the iterate of `step` on the grid `tₙ = t0 + n h`, whatever
the observer records.

* `fixedLoop_fst_record`: the final state does not depend on the observer.
* `fixedLoop_step_eq`: one loop step, `addCombination` of the stages, is `Impl.ODE.step`.
* `fixedLoop_fst_eq`: the state after `m` more steps is the `(n + m)`-th iterate (`Nat.rec` form of
  `solveFixed_eq_iterate`).
* `solveFixedFinal_eq`: the final-state solver is the storing solver without its arrays.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean SciLeanReborn.ODE

section Generic

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The state computed by `fixedLoop` does not depend on the observer or its state.
Proof: routine (induction on the fuel; the observer only feeds its own state). -/
theorem fixedLoop_fst_record {s : ℕ} {σ σ' : Type} (tab : Tableau R s)
    (f : R → R^[I] → R^[I] → R^[I]) (record : σ → R → R^[I] → Vector (R^[I]) s → σ)
    (record' : σ' → R → R^[I] → Vector (R^[I]) s → σ') (t0 h : R) (fuel n : ℕ) (x : R^[I])
    (ks : Vector (R^[I]) s) (arg : R^[I]) (acc : σ) (acc' : σ') :
    (Impl.ODE.fixedLoop tab f record t0 h fuel n x ks arg acc).1 =
      (Impl.ODE.fixedLoop tab f record' t0 h fuel n x ks arg acc').1 := by
  induction fuel generalizing n x ks arg acc acc' with
  | zero => rfl
  | succ fuel ih =>
    simp only [Impl.ODE.fixedLoop]
    exact ih _ _ _ _ _ _

end Generic

section Real

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- One loop step: the combination of the stages of the step is `Impl.ODE.step`, for an in-place
`f` that computes `fp`, whatever the buffers hold.
Proof: routine (`addCombination_eq`, `stages_eq` with `i0 = 0`, `step_eq_rkStep`). -/
theorem fixedLoop_step_eq (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I] → ℝ^[I])
    (fp : ℝ → ℝ^[I] → ℝ^[I]) (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : ℝ^[I])
    (ks : Vector (ℝ^[I]) method.stages) (arg : ℝ^[I]) :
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
theorem fixedLoop_fst_eq {σ : Type} (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I] → ℝ^[I])
    (fp : ℝ → ℝ^[I] → ℝ^[I]) (hf : ∀ t x dx, f t x dx = fp t x)
    (record : σ → ℝ → ℝ^[I] → Vector (ℝ^[I]) method.stages → σ) (t0 h : ℝ) (x0 : ℝ^[I])
    (m n : ℕ) (ks : Vector (ℝ^[I]) method.stages) (arg : ℝ^[I]) (acc : σ) :
    (Impl.ODE.fixedLoop method.tableau f record t0 h m n
        (Nat.rec (motive := fun _ => ℝ^[I]) x0
          (fun k u => Impl.ODE.step method fp (t0 + k * h) h u) n) ks arg acc).1 =
      Nat.rec (motive := fun _ => ℝ^[I]) x0
        (fun k u => Impl.ODE.step method fp (t0 + k * h) h u) (n + m) := by
  induction m generalizing n ks arg acc with
  | zero => rfl
  | succ m ih =>
    simp only [Impl.ODE.fixedLoop]
    rw [fixedLoop_step_eq method f fp hf]
    exact (ih (n + 1) _ _ _).trans (by rw [show n + 1 + m = n + (m + 1) by omega])

end Real

/-- The final-state fixed-step solver is the storing one without its arrays: all five fields
agree. Proof: routine (`fixedLoop_fst_record` for `x`; the other fields by unfolding). -/
theorem solveFixedFinal_eq {I : Type} {nI : ℕ} [IndexType I nI] (f : ℝ → ℝ^[I] → ℝ^[I])
    (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ) (method : Method ℝ) :
    Impl.ODE.solveFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method =
      (Impl.ODE.solveFixed f t0 t1 x0 steps method).final := by
  unfold Impl.ODE.solveFixedFinalInPlace Impl.ODE.solveFixed Result.final
  simp only
  congr 1
  exact fixedLoop_fst_record _ _ _ _ _ _ _ _ _ _ _ _ _

end SciLeanReborn.Spec.ODE
