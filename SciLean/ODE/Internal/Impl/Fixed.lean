/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Impl.Step
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: the fixed-step solvers

One in-place loop, `fixedLoop`, serves both fixed-step solvers. Step `n` (from the node
`tₙ = t0 + n * h`, computed from `n`, not accumulated) computes the stages of the tableau into the
stage buffers `ks` (the stage argument lives in the buffer `arg`), shows the node, the state and
the stages to an observer, and only then overwrites the state with `x + h • ∑ᵢ bᵢ • kᵢ`
(`addCombination`). The state, the stage buffers and the stage-argument buffer are threaded
uniquely, so the loop allocates nothing per step beyond what the right-hand side allocates.

The two observers:
* `solveFixedFinalInPlace` records nothing (the unit observer `fun acc _ _ _ => acc`): memory
  `O(state)` whatever the number of steps. The buffers are allocated once and `x0` is consumed.
* `solveFixed` stores node `n` (`tₙ`, `xₙ`, and `f tₙ xₙ`) in the three arrays (`fixedStore`). The derivative is
  the first stage when the method has `c₀ = 0` (every named method), and one extra call of `f`
  otherwise. The end node is stored after the loop, with one extra call of `f`. The extra calls
  are not counted in `evals`.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean
open SciLean.ODE (Tableau Method Result FinalResult Status)
open SciLean.Impl.LinearAlgebra (req reqStrict)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- The fixed-step loop, `fuel` steps left from step number `n`, for the in-place right-hand side
`f t x dx`. The arguments after the counters are the state `x`, the stage buffers `ks`, the stage
argument buffer `arg` and the observer state; the observer `record acc tₙ x ks` is called with the
node, the state and the stages of step `n` before the state is overwritten. Returns the final
state and the observer state. -/
def fixedLoop [CopyInto X] {s : ℕ} {σ : Type} (tab : Tableau R s) (f : R → X → X → X)
    (record : σ → R → X → Vector X s → σ) (t0 h : R) :
    (fuel n : ℕ) → X → Vector X s → X → σ → X × σ
  | 0, _, x, _, _, acc => (x, acc)
  | fuel + 1, n, x, ks, arg, acc =>
    let tn := t0 + (n : R) * h
    let (ks, arg) := stages tab f tn h x 0 ks arg
    let acc := record acc tn x ks
    let x := addCombination tab.b h ks x
    fixedLoop tab f record t0 h fuel (n + 1) x ks arg acc

/-- The end time of `steps` steps from `t0` to `t1`: `t1` itself, or `t0` when there are no steps. -/
@[inline] def fixedEndTime (t0 t1 : R) (steps : ℕ) : R := if steps = 0 then t0 else t1

/-- The status of a fixed-step solve with final state `x`: `.nonFinite` if the norm of `x` is `NaN`,
`.maxSteps` for no steps unless `t0 = t1`, else `.success`. `NaN` carries through later steps, so
checking the final state is enough and costs nothing per step. Only `NaN` counts, because a finite
state can overflow its norm to infinity. A state that is only infinite is therefore not flagged. -/
def fixedStatus [RNorm X R] (t0 t1 : R) (steps : ℕ) (x : X) : Status :=
  let n : R := ‖x‖₂
  if ROps.isNaN n then .nonFinite
  else if steps = 0 && !reqStrict t0 t1 then .maxSteps
  else .success

/-- Final-state fixed-step solve for an in-place right-hand side: the implementation of
`ODE.solveFixedFinalInPlace`, whose docstring is the contract. The buffers are allocated once and
`x0` is consumed as the state. -/
def solveFixedFinalInPlace [CopyInto X] [RNorm X R] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (steps : ℕ)
    (method : Method R) : FinalResult R X :=
  let h : R := (t1 - t0) / (steps : R)
  let (x, _) := fixedLoop method.tableau f (fun (acc : Unit) _ _ _ => acc) t0 h steps 0 x0
    (Vector.replicate method.stages (0 : X)) (0 : X) ()
  { t := fixedEndTime t0 t1 steps, x, status := fixedStatus t0 t1 steps x, steps,
    evals := steps * method.stages }

/-- Whether the first stage of every step is `f tₙ xₙ`: the method has a stage and `c₀ = 0`. -/
def firstStageIsDerivative {s : ℕ} (tab : Tableau R s) : Bool :=
  if hs : 0 < s then req (tab.c.get ⟨0, hs⟩) 0 else false

/-- The storing observer of `solveFixed`: pushes node `n` (`tₙ`, `xₙ`, and `f tₙ xₙ`) to the three
arrays `ts`, `xs`, `dxs`. The derivative is the first stage `ks[0]` when `useFirst`
(`firstStageIsDerivative`) and the method has a stage, and one extra call of `f` otherwise. -/
def fixedStore {s : ℕ} (f : R → X → X) (useFirst : Bool)
    (acc : Array R × Array X × Array X) (tn : R) (x : X)
    (ks : Vector X s) : Array R × Array X × Array X :=
  let dx : X := if hs : 0 < s then (if useFirst then ks[0] else f tn x) else f tn x
  (acc.1.push tn, acc.2.1.push x, acc.2.2.push dx)

/-- Fixed-step solve storing every node: the implementation of `ODE.solveFixed`, whose docstring is
the contract. It runs `fixedLoop` with the wrapper `fun t x _ => f t x`, the copies by value
(`CopyInto.byValue`: the pure solver has no `CopyInto`) and the observer `fixedStore` (arrays of capacity
`steps + 1`), then pushes the end node with one extra call of `f`. -/
def solveFixed [RNorm X R] (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ) (method : Method R) :
    Result R X :=
  letI : CopyInto X := CopyInto.byValue X
  let h : R := (t1 - t0) / (steps : R)
  let useFirst : Bool := firstStageIsDerivative method.tableau
  let init : Array R × Array X × Array X :=
    (Array.emptyWithCapacity (steps + 1), Array.emptyWithCapacity (steps + 1),
      Array.emptyWithCapacity (steps + 1))
  let (x, ts, xs, dxs) := fixedLoop method.tableau (fun t x _ => f t x) (fixedStore f useFirst)
    t0 h steps 0 x0 (Vector.replicate method.stages (0 : X)) (0 : X) init
  let tEnd := fixedEndTime t0 t1 steps
  { t := tEnd, x, ts := ts.push tEnd, xs := xs.push x, dxs := dxs.push (f tEnd x),
    status := fixedStatus t0 t1 steps x, steps, evals := steps * method.stages }

end SciLean.Impl.ODE
