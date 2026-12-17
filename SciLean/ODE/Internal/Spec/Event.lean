/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Impl.Event
public import SciLean.ODE.Internal.Spec.Adaptive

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

namespace SciLean.Spec.ODE

open NumLean SciLean.ODE
open SciLean.Impl.LinearAlgebra (req reqStrict)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- `solveUntil` for `t0 ≠ t1`: the storing body of `solveWith` with the event check.
Proof: routine (`solveWith_of_ne`). -/
theorem solveUntil_of_ne (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) (h : ¬ reqStrict t0 t1 = true) :
    Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm =
      letI : CopyInto X := CopyInto.byValue X
      let e := Impl.ODE.adaptiveSolve (fun t x _ => f t x) t0 t1 x0 method cfg errNorm
        (Impl.ODE.fixedStore f (Impl.ODE.firstStageIsDerivative method.tableau))
        ((#[], #[], #[]) : Array R × Array X × Array X)
        (Impl.ODE.eventCheck (fun t x _ => f t x) g
          (Impl.ODE.firstStageIsDerivative method.tableau) (Impl.ODE.isFsal method)) (g t0 x0)
      let r := e.result
      let dx : X :=
        if hs : 0 < method.stages then (if e.fresh then e.ks[0] else f r.t r.x) else f r.t r.x
      { t := r.t, x := r.x, ts := e.acc.1.push r.t, xs := e.acc.2.1.push r.x,
        dxs := e.acc.2.2.push dx, status := r.status, steps := r.steps, evals := r.evals } :=
  solveWith_of_ne (ci := CopyInto.byValue X) f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntil` for `t0 = t1`: the one-point result. Proof: routine (`solveWith_of_eq`). -/
theorem solveUntil_of_eq (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) (h : reqStrict t0 t1 = true) :
    Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm =
      { t := t0, x := x0, ts := #[t0], xs := #[x0], dxs := #[f t0 x0], status := .success,
        steps := 0, evals := 0 } :=
  solveWith_of_eq (ci := CopyInto.byValue X) f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntilFinalInPlace` for `t0 ≠ t1`: the result of the loop with the event check and no
storing. Proof: routine (`solveFinalInPlaceWith_of_ne`). -/
theorem solveUntilFinalInPlace_of_ne [ci : CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (g : R → X → R) (method : Method R) (cfg : Config R)
    (errNorm : ErrorNorm R X) (h : ¬ reqStrict t0 t1 = true) :
    Impl.ODE.solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      (Impl.ODE.adaptiveSolve f t0 t1 x0 method cfg errNorm
        (fun (acc : Unit) (_ : R) (_ : X) (_ : Vector X method.stages) => acc) ()
        (Impl.ODE.eventCheck f g (Impl.ODE.firstStageIsDerivative method.tableau)
          (Impl.ODE.isFsal method)) (g t0 x0)).result :=
  solveFinalInPlaceWith_of_ne f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntilFinalInPlace` for `t0 = t1`: the start point. Proof: routine
(`solveFinalInPlaceWith_of_eq`). -/
theorem solveUntilFinalInPlace_of_eq [ci : CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (g : R → X → R) (method : Method R) (cfg : Config R)
    (errNorm : ErrorNorm R X) (h : reqStrict t0 t1 = true) :
    Impl.ODE.solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      { t := t0, x := x0, status := .success, steps := 0, evals := 0 } :=
  solveFinalInPlaceWith_of_eq f t0 t1 x0 method cfg errNorm _ _ h

/-- `solveUntilFinal` is `solveUntil` without the arrays: the same step sequence and event, so
all five fields agree. Proof: routine (`adaptiveSolve_record`, as `solveFinal_eq`). -/
theorem solveUntilFinal_eq [ci : CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X)
    (g : R → X → R) (method : Method R) (cfg : Config R) (errNorm : ErrorNorm R X) :
    Impl.ODE.solveUntilFinalInPlace (fun t x _ => f t x) t0 t1 x0 g method cfg errNorm =
      (Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm).final := by
  by_cases h : reqStrict t0 t1 = true
  · rw [solveUntilFinalInPlace_of_eq _ _ _ _ _ _ _ _ h, solveUntil_of_eq _ _ _ _ _ _ _ _ h]
    rfl
  · rw [solveUntilFinalInPlace_of_ne _ _ _ _ _ _ _ _ h, solveUntil_of_ne _ _ _ _ _ _ _ _ h]
    have e : CopyInto.byValue X = ci :=
      copyInto_ext _ _
    rw [e]
    exact (adaptiveSolve_record (fun t x _ => f t x) t0 t1 x0 method cfg errNorm _ _ _ _ _ _).1

end SciLean.Spec.ODE
