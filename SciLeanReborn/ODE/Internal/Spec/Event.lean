module

public import SciLeanReborn.ODE.Internal.Impl.Event
public import SciLeanReborn.ODE.Internal.Spec.Adaptive

/-!
# Spec: the event solvers

`Impl.ODE.solveUntil` and `Impl.ODE.solveUntilFinalInPlace` are the `solveWith` and
`solveFinalInPlaceWith` wrappers with `eventCheck`, so the wrapper lemmas of `Spec/Adaptive.lean`
apply: `solveUntil_of_ne/_of_eq` and `solveUntilFinalInPlace_of_ne/_of_eq`.

* `solveUntilFinal_eq`: at a general `R`, the final-state event solver for the wrapper
  `fun t x _ => f t x` is the `final` of `solveUntil`. Both use the same check, and the loop's
  result does not depend on the observer (`adaptiveSolve_record`), as in `solveFinal_eq`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean SciLeanReborn.ODE
open SciLeanReborn.Impl.LinearAlgebra (req rle rlt rabs)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `solveUntil` for `t0 ≠ t1`: the storing body of `solveWith` with the event check.
Proof: routine (`solveWith_of_ne`). -/
theorem solveUntil_of_ne (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (g : ℝ → ℝ^[I] → ℝ)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I])) (h : ¬ req t0 t1 = true) :
    Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm =
      let e := Impl.ODE.adaptiveSolve (fun t x _ => f t x) t0 t1 x0 method cfg errNorm
        (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
        ((#[], #[], #[]) : Array ℝ × Array (ℝ^[I]) × Array (ℝ^[I]))
        (Impl.ODE.eventCheck (fun t x _ => f t x) g
          (Impl.ODE.firstStageIsDerivative method.tableau) (Impl.ODE.isFsal method)) (g t0 x0)
      let r := e.result
      let dx : ℝ^[I] :=
        if hs : 0 < method.stages then (if e.fresh then e.ks[0] else f r.t r.x) else f r.t r.x
      { t := r.t, x := r.x, ts := e.acc.1.push r.t, xs := e.acc.2.1.push r.x,
        dxs := e.acc.2.2.push dx, status := r.status, steps := r.steps, evals := r.evals } :=
  by
  unfold Impl.ODE.solveUntil
  rw [copyByValue_eq_tensor]
  exact solveWith_of_ne f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntil` for `t0 = t1`: the one-point result. Proof: routine (`solveWith_of_eq`). -/
theorem solveUntil_of_eq (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (g : ℝ → ℝ^[I] → ℝ)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I])) (h : req t0 t1 = true) :
    Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm =
      { t := t0, x := x0, ts := #[t0], xs := #[x0], dxs := #[f t0 x0], status := .success,
        steps := 0, evals := 0 } :=
  by
  unfold Impl.ODE.solveUntil
  rw [copyByValue_eq_tensor]
  exact solveWith_of_eq f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntilFinalInPlace` for `t0 ≠ t1`: the result of the loop with the event check and no
storing. Proof: routine (`solveFinalInPlaceWith_of_ne`). -/
theorem solveUntilFinalInPlace_of_ne (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (g : R → R^[I] → R) (method : Method R) (cfg : Config R)
    (errNorm : ErrorNorm R (R^[I])) (h : ¬ req t0 t1 = true) :
    Impl.ODE.solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      (Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm
        (fun (acc : Unit) (_ : R) (_ : R^[I]) (_ : Vector (R^[I]) method.stages) => acc) ()
        (Impl.ODE.eventCheck f g (Impl.ODE.firstStageIsDerivative method.tableau)
          (Impl.ODE.isFsal method)) (g t0 x0)).result :=
  solveFinalInPlaceWith_of_ne f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntilFinalInPlace` for `t0 = t1`: the start point. Proof: routine
(`solveFinalInPlaceWith_of_eq`). -/
theorem solveUntilFinalInPlace_of_eq (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (g : R → R^[I] → R) (method : Method R) (cfg : Config R)
    (errNorm : ErrorNorm R (R^[I])) (h : req t0 t1 = true) :
    Impl.ODE.solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      { t := t0, x := x0, status := .success, steps := 0, evals := 0 } :=
  solveFinalInPlaceWith_of_eq f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntilFinal` is `solveUntil` without the arrays: the same step sequence and event, so
all five fields agree. Proof: routine (`adaptiveSolve_record`, as `solveFinal_eq`). -/
theorem solveUntilFinal_eq (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (g : ℝ → ℝ^[I] → ℝ) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I])) :
    Impl.ODE.solveUntilFinalInPlace (fun t x _ => f t x) t0 t1 x0 g method cfg errNorm =
      (Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm).final := by
  by_cases h : req t0 t1 = true
  · rw [solveUntilFinalInPlace_of_eq _ _ _ _ _ _ _ _ h, solveUntil_of_eq _ _ _ _ _ _ _ _ h]
    rfl
  · rw [solveUntilFinalInPlace_of_ne _ _ _ _ _ _ _ _ h, solveUntil_of_ne _ _ _ _ _ _ _ _ h]
    exact (adaptiveSolve_record (fun t x _ => f t x) t0 t1 x0 method cfg errNorm _ _ _ _ _ _).1

end SciLeanReborn.Spec.ODE
