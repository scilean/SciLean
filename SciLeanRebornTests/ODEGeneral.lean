import SciLeanReborn
import SciLeanRebornTests.Check
import SciLeanRebornTests.ValuesGeneral

/-!
# Explicit ODE on a general state `X` (generalization plan, Phase 4)

The `example`s state the generalized one-step and fixed-step theorems of `ODE/Spec.lean` (`step_eq`
… `step_polynomial`, `solveFixed_eq_iterate`, `solveFixed_sizes`, `solveFixedFinal_eq`,
`solveFixedFinalInPlace_eq`, and `solve_sizes`, `solve_success_end`, `solveFinal_eq`,
`solveUntilFinal_eq`, `solveFinalInPlace_eq`, `solveUntilFinalInPlace_eq` with the error norm
`errNorm`, `solve_accepted`, `solve_ts_strictMono`, `solve_eval_node`, and the error bounds
`solveFixed_error_le`, `solve_error_le`, `solve_eval_error_le` in `rnorm`) at `ℝ^[I]` (the former
statements, derived from the general ones), at
`ℝ^[I] × ℝ^[J]` and at `ℝ^[I, J]`, with the library's instances, and `#guard_msgs` check their
axioms (only `propext`, `Classical.choice`, `Quot.sound`).

`run` (called from `Main.lean`) tests the explicit solvers at states that are not `Float^[n]`:

* **A product state, the split oscillator.** `q' = p`, `p' = -Ω² q` with `Ω = diag(1, 2, 3)` at
  `Float^[3] × Float^[3]`, and its flat twin at `Float^[6]` (components `q` then `p`, the order of
  the product's flat representation). With the default error norm (`wrms` over the flat components
  at both types) every operation is the same, componentwise, so the two runs agree bit for bit:
  `solve` with `dopri5` (embedded pair) and with `rk4` (step doubling), `solveFixed` with `rk4`
  (`ts`, `xs`, `dxs`, `steps`, `evals`, `status`), `solveFinal` and `solveFinalInPlace` (an in-place
  right-hand side writing by `CopyInto.copyInto`, on the product and componentwise) against
  `solve`'s `final`, `solveFixedFinal(InPlace)` against `solveFixed`'s `final`, `solveUntil` and
  `solveUntilFinalInPlace` with the event `q₀ = 0` (`t = π/2`), and `Result.eval` at interior times.
  The runs are also compared with the exact solution `qₖ(t) = qₖ(0) cos ωₖt + pₖ(0)/ωₖ sin ωₖt`
  within the tolerance of the global error of the step size control.
* **`ErrorNorm.normwise`** on the product (the L2 `instRNormProd`) against the flat `rnorm`: the two
  norms are the same real number computed with a different summation order, so the test of an
  attempt can differ only for an attempt within rounding of the threshold `1`. The counts and the
  states are compared with the flat run, as asserted below.
* **A nested tensor, `X' = A X`** at `Float^[2, 3]` (the rows of `X` are coupled by the `2 × 2`
  matrix `A`) against `Float^[6]` (component `3 i + j`), bit for bit for `solve` and `solveFixed`.

* **A complex Schrödinger toy model with real time**, `ψ' = -i H ψ` at `Complex64^[16]` over `Float`,
  `H` the periodic lattice Laplacian, `ψ(0)` two plane waves, with the closed form
  `∑ₘ cₘ e^{i (kₘ j − Eₘ t)}`. No flat storage, so there is no default error norm and the calls pass `ErrorNorm.normwise`. `solve` is
  compared with the exact solution (the steps' local errors add up), `solveFixed` with `rk4` has
  the observed order 4, the final-state and in-place solvers equal `solve`'s `final`, `Result.eval`
  is compared with the exact solution between the nodes, the norm is conserved up to the global
  error (and the `rk4` amplification factor), and the interleaved real twin at `Float^[32]` with
  `normwise` has the same steps and `evals`.

The heat equation at `ℝ^[n]` is `testHeat` of `ODE.lean`, unchanged.

Compile-time checks of the default error norm `ErrorNorm.Default.norm`: it is `ErrorNorm.wrms` for
a state with flat storage (`Float^[I]`, products, nested tensors) and does not exist otherwise
(`Complex64^[I]`, which has an `RNorm` but no `HasFlatRepr`, passes `ErrorNorm.normwise`). The run-time values of both
norms are in `testErrorNorm` (`SciLeanRebornTests/ODE.lean`).

Call shapes of the entry points that are generic in the state `X` (Phase 4): `ODE.step`,
`ODE.stepError`, `ODE.solveFixed` and `ODE.Result.eval` (no `CopyInto`), `ODE.solveFixedFinal` and
`ODE.solveFixedFinalInPlace` (`[CopyInto X]`), at `Float^[n]` (the call shapes of `testSolveFixed`,
`Examples.lotkaVolterraRK4` and the heat equation), the product `Float^[I] × Float^[J]` (a split
position/velocity system `q' = B p`, `p' = -C q`), `Float^[I, J]` (a matrix-valued unknown),
`Complex64^[I]` with real time `Float` (the Schrödinger equation `ψ' = -i H ψ`) and `ℝ^[I]`.
-/

namespace SciLeanRebornTests.ODEGeneral

open NumLean SciLeanReborn SciLeanReborn.ODE

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I] × Float^[J])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I, J])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : True := by
  fail_if_success
    have _ : ErrorNorm.Default Float (Complex64^[I]) := inferInstance
  trivial

/-! ### `Float^[n]` -/

example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solveFixed f 0.2 1.4 x0 7 .rk4
example (r : Result Float (Float^[2])) : Float^[2] := Result.eval r 0.5
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : FinalResult Float (Float^[2]) :=
  solveFixedFinal f 0 10 x0 100
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Float^[2] × Float^[2] :=
  (step .dopri5 f 0 0.1 x0, stepError .dopri5 f 0 0.1 x0)
/-- The in-place heat equation. -/
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    FinalResult Float (Float^[n]) :=
  solveFixedFinalInPlace rhs 0 0.1 u0 1000 .rk4

/-! ### `Float^[I] × Float^[J]` -/

example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  solveFixed (fun _ x => (B x.2, -C x.1)) 0 10 x0 1000
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    FinalResult Float (Float^[I] × Float^[J]) :=
  solveFixedFinal (fun _ x => (B x.2, -C x.1)) 0 10 x0 1000
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    Float^[I] × Float^[J] :=
  step .rk4 (fun _ x => (B x.2, -C x.1)) 0 0.1 x0
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    Float^[I] × Float^[J] :=
  stepError .dopri5 (fun _ x => (B x.2, -C x.1)) 0 0.1 x0
example (r : Result Float (Float^[I] × Float^[J])) : Float^[I] × Float^[J] := Result.eval r 0.5
example (x x' e : Float^[I] × Float^[J]) : Float := errorNorm {} x x' e

/-! ### `Float^[I, J]` -/

example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) : Result Float (Float^[I, J]) :=
  solveFixed (fun _ x => S x) 0 1 x0 100
example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) : FinalResult Float (Float^[I, J]) :=
  solveFixedFinalInPlace (fun _ x dx => CopyInto.copyInto (S x) dx) 0 1 x0 100
example (r : Result Float (Float^[I, J])) : Float^[I, J] := Result.eval r 0.5

/-! ### `Complex64^[I]`, real time `Float` -/

example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  solveFixed (fun _ ψ => (⟨0, -1⟩ : Complex64) • H ψ) 0 1 ψ0 100 .rk4
example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    FinalResult Float (Complex64^[I]) :=
  solveFixedFinal (fun _ ψ => (⟨0, -1⟩ : Complex64) • H ψ) 0 1 ψ0 100 .rk4
example (H : Complex64^[I] → Complex64^[I]) (ψ : Complex64^[I]) : Complex64^[I] :=
  step .rk4 (fun _ ψ => (⟨0, -1⟩ : Complex64) • H ψ) 0 0.1 ψ
example (r : Result Float (Complex64^[I])) : Complex64^[I] := Result.eval r 0.5

/-! ### `ℝ^[I]` -/

noncomputable example (f : ℝ → ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  solveFixed f 0 1 x0 10
noncomputable example (f : ℝ → ℝ^[I] → ℝ^[I]) (x : ℝ^[I]) : ℝ^[I] := step .rk4 f 0 0.1 x
noncomputable example (f : ℝ → ℝ^[I] → ℝ^[I]) (x : ℝ^[I]) : ℝ^[I] := stepError .dopri5 f 0 0.1 x
noncomputable example (r : Result ℝ (ℝ^[I])) : ℝ^[I] := Result.eval r 0.5
noncomputable example (f : ℝ → ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) : FinalResult ℝ (ℝ^[I]) :=
  solveFixedFinal f 0 1 x0 10

/-! ### The adaptive and event solvers, the in-place final-state solvers and the `CopyInto` instances

`ODE.solve`, `solveUntil` (pure, no `CopyInto`), `solveFinalInPlace`, `solveUntilFinalInPlace`,
`solveFinal` and `solveUntilFinal` (`[CopyInto X]`), with the trailing error norm `errNorm`
(default `ErrorNorm.Default`: `wrms` at `Float^[n]`, the product and `Float^[I, J]`, no default at
`Complex64^[I]`, which passes `ErrorNorm.normwise`). These are the call shapes of the generalization skeleton, which has no `ODE`
section any more. -/

example : CopyInto (Float^[I]) := inferInstance
example : CopyInto (Float^[I] × Float^[J]) := inferInstance
example : CopyInto (Float^[I, J]) := inferInstance
example : CopyInto (Complex64^[I]) := inferInstance

/-! #### `Float^[n]`: `testSolve`, `testSolveFixed`, `testSolveUntil`, `Examples.lotkaVolterra*`, the
heat equation (`Examples.heat`, `heatFixed`, `heatUntil`). -/

example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solve f 0 10 x0 .dopri5 { rtol := 1e-6, atol := 1e-9, maxSteps := 1000 }
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solve f 0 10 x0
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solve f 0 10 x0 .dopri5 {} ErrorNorm.normwise
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solveUntil f 0 10 x0 (fun _ x => x.get ⟨0, by omega⟩) .dopri5 { rtol := 1e-8, atol := 1e-10 }
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : FinalResult Float (Float^[2]) :=
  solveFinal f 0 10 x0
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : FinalResult Float (Float^[2]) :=
  solveUntilFinal f 0 10 x0 (fun _ x => x.get ⟨0, by omega⟩)
example (x x' e : Float^[2]) : Float := errorNorm {} x x' e
example (x x' e : Float^[2]) : Float := errorNorm {} x x' e ErrorNorm.normwise
/-- The in-place heat equation. -/
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    FinalResult Float (Float^[n]) :=
  solveFinalInPlace rhs 0 0.1 u0 .dopri5 { rtol := 1e-6, atol := 1e-9 }
example (m : ℕ) (rhs : Float → Float^[2 * m + 1] → Float^[2 * m + 1] → Float^[2 * m + 1])
    (u0 : Float^[2 * m + 1]) : FinalResult Float (Float^[2 * m + 1]) :=
  solveUntilFinalInPlace rhs 0 1 u0 (fun _ u => u.get ⟨m, by omega⟩ - 0.25) .dopri5
    { rtol := 1e-6, atol := 1e-9 }

/-! #### `Float^[I] × Float^[J]`: a split position/velocity system `q' = B p`, `p' = -C q`. -/

example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  solve (fun _ x => (B x.2, -C x.1)) 0 10 x0 .dopri5 { rtol := 1e-8, atol := 1e-10 }
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    FinalResult Float (Float^[I] × Float^[J]) :=
  solveFinal (fun _ x => (B x.2, -C x.1)) 0 10 x0
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    FinalResult Float (Float^[I] × Float^[J]) :=
  solveFinalInPlace (fun _ x _ => (B x.2, -C x.1)) 0 10 x0
example (x x' e : Float^[I] × Float^[J]) : Float := errorNorm {} x x' e

/-! #### `Float^[I, J]`: a matrix-valued unknown `X' = A X + X B`. -/

example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) : Result Float (Float^[I, J]) :=
  solve (fun _ x => S x) 0 1 x0
example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) : FinalResult Float (Float^[I, J]) :=
  solveFinalInPlace (fun _ x _ => S x) 0 1 x0
example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) :
    FinalResult Float (Float^[I, J]) :=
  solveUntilFinal (fun _ x => S x) 0 1 x0 (fun _ _ => 0)

/-! #### `Complex64^[I]` with real time `Float`: the Schrödinger equation `ψ' = -i H ψ`. No flat
storage, so there is no default error norm: the calls pass `ErrorNorm.normwise`. -/

example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  solve (fun _ ψ => (⟨0, -1⟩ : Complex64) • H ψ) 0 1 ψ0 .dopri5 { rtol := 1e-8, atol := 1e-10 }
    ErrorNorm.normwise
example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    FinalResult Float (Complex64^[I]) :=
  solveFinalInPlace (fun _ ψ dst => CopyInto.copyInto ((⟨0, -1⟩ : Complex64) • H ψ) dst) 0 1 ψ0
    .dopri5 {} ErrorNorm.normwise
example (ψ ψ' e : Complex64^[I]) : Float := errorNorm {} ψ ψ' e ErrorNorm.normwise

/-! #### `ℝ^[I]` -/

noncomputable example (f : ℝ → ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  solve f 0 1 x0

/-! ## The generalized one-step and fixed-step statements

`step_eq` … `step_polynomial`, `solveFixed_eq_iterate`, `solveFixed_sizes`, `solveFixedFinal_eq` and
`solveFixedFinalInPlace_eq` (`ODE/Spec.lean`) are stated at a general state `X` with
`[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` (and `[CopyInto X] [LawfulCopyInto X]`
for the final-state solver). Each of the `example`s below states one of them at a concrete type,
with the instances the library finds there, and proves it from the general statement: the former
`ℝ^[I]` statements, and the applications at `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`. At `ℂ^[I]` there is no
`Axpy ℝ (ℂ^[I])` (NumLean has the real-on-complex `axpy` only at `Complex64`), so the statements
do not apply there. -/

/-! ### The former `ℝ^[I]` statements -/

example (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    ∃ k : Fin method.stages → ℝ^[I],
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i :=
  step_eq method f t h x
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.euler : Method ℝ) f t h x = x + h • f t x :=
  step_euler f t h x
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.midpoint : Method ℝ) f t h x = x + h • f (t + h / 2) (x + (h / 2) • f t x) :=
  step_midpoint f t h x
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.heun : Method ℝ) f t h x = x + (h / 2) • (f t x + f (t + h) (x + h • f t x)) :=
  step_heun f t h x
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.ralston : Method ℝ) f t h x =
      x + h • ((1 / 4 : ℝ) • f t x + (3 / 4 : ℝ) • f (t + 2 * h / 3) (x + (2 * h / 3) • f t x)) :=
  step_ralston f t h x
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.heunEuler : Method ℝ) f t h x = step (.heun : Method ℝ) f t h x :=
  step_heunEuler f t h x
example (method : Method ℝ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ method.order →
      ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k)
    (a : Fin method.order → ℝ^[I]) (t h : ℝ) :
    step method (fun s _ => ∑ k : Fin method.order, s ^ (k : ℕ) • a k) t h
        (∑ k : Fin method.order, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k) =
      ∑ k : Fin method.order, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k :=
  step_polynomial method hord a t h
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ) (method : Method ℝ)
    (hsteps : 0 < steps) (r : Result ℝ (ℝ^[I])) (hr : r = solveFixed f t0 t1 x0 steps method) :
    (∀ n, n ≤ steps → r.ts[n]! = t0 + n * ((t1 - t0) / steps) ∧
      r.xs[n]! = Nat.rec (motive := fun _ => ℝ^[I]) x0
        (fun k x => step method f (t0 + k * ((t1 - t0) / steps)) ((t1 - t0) / steps) x) n) ∧
    r.t = t1 ∧ r.x = r.xs[steps]! ∧ r.status = .success :=
  solveFixed_eq_iterate f t0 t1 x0 steps method hsteps r hr
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ) (method : Method ℝ)
    (r : Result ℝ (ℝ^[I])) (hr : r = solveFixed f t0 t1 x0 steps method) :
    r.ts.size = steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  solveFixed_sizes f t0 t1 x0 steps method r hr
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ) (method : Method ℝ) :
    solveFixedFinal f t0 t1 x0 steps method = (solveFixed f t0 t1 x0 steps method).final :=
  solveFixedFinal_eq f t0 t1 x0 steps method
example (f : ℝ → ℝ^[I] → ℝ^[I] → ℝ^[I]) (fp : ℝ → ℝ^[I] → ℝ^[I]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ) (method : Method ℝ) :
    solveFixedFinalInPlace f t0 t1 x0 steps method = solveFixedFinal fp t0 t1 x0 steps method :=
  solveFixedFinalInPlace_eq f fp hf t0 t1 x0 steps method

/-! ### Products `ℝ^[I] × ℝ^[J]` -/

example (method : Method ℝ) (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t h : ℝ) (x : ℝ^[I] × ℝ^[J]) :
    ∃ k : Fin method.stages → ℝ^[I] × ℝ^[J],
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i :=
  step_eq method f t h x
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t h : ℝ) (x : ℝ^[I] × ℝ^[J]) :
    step (.euler : Method ℝ) f t h x = x + h • f t x :=
  step_euler f t h x
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t h : ℝ) (x : ℝ^[I] × ℝ^[J]) :
    step (.midpoint : Method ℝ) f t h x = x + h • f (t + h / 2) (x + (h / 2) • f t x) :=
  step_midpoint f t h x
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t h : ℝ) (x : ℝ^[I] × ℝ^[J]) :
    step (.heun : Method ℝ) f t h x = x + (h / 2) • (f t x + f (t + h) (x + h • f t x)) :=
  step_heun f t h x
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t h : ℝ) (x : ℝ^[I] × ℝ^[J]) :
    step (.ralston : Method ℝ) f t h x =
      x + h • ((1 / 4 : ℝ) • f t x + (3 / 4 : ℝ) • f (t + 2 * h / 3) (x + (2 * h / 3) • f t x)) :=
  step_ralston f t h x
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t h : ℝ) (x : ℝ^[I] × ℝ^[J]) :
    step (.heunEuler : Method ℝ) f t h x = step (.heun : Method ℝ) f t h x :=
  step_heunEuler f t h x
example (method : Method ℝ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ method.order →
      ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k)
    (a : Fin method.order → ℝ^[I] × ℝ^[J]) (t h : ℝ) :
    step method (fun s _ => ∑ k : Fin method.order, s ^ (k : ℕ) • a k) t h
        (∑ k : Fin method.order, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k) =
      ∑ k : Fin method.order, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k :=
  step_polynomial method hord a t h
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (steps : ℕ) (method : Method ℝ)
    (hsteps : 0 < steps) (r : Result ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solveFixed f t0 t1 x0 steps method) :
    (∀ n, n ≤ steps → r.ts[n]! = t0 + n * ((t1 - t0) / steps) ∧
      r.xs[n]! = Nat.rec (motive := fun _ => ℝ^[I] × ℝ^[J]) x0
        (fun k x => step method f (t0 + k * ((t1 - t0) / steps)) ((t1 - t0) / steps) x) n) ∧
    r.t = t1 ∧ r.x = r.xs[steps]! ∧ r.status = .success :=
  solveFixed_eq_iterate f t0 t1 x0 steps method hsteps r hr
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (steps : ℕ) (method : Method ℝ)
    (r : Result ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solveFixed f t0 t1 x0 steps method) :
    r.ts.size = steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  solveFixed_sizes f t0 t1 x0 steps method r hr
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (steps : ℕ) (method : Method ℝ) :
    solveFixedFinal f t0 t1 x0 steps method = (solveFixed f t0 t1 x0 steps method).final :=
  solveFixedFinal_eq f t0 t1 x0 steps method
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (fp : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (steps : ℕ) (method : Method ℝ) :
    solveFixedFinalInPlace f t0 t1 x0 steps method = solveFixedFinal fp t0 t1 x0 steps method :=
  solveFixedFinalInPlace_eq f fp hf t0 t1 x0 steps method

/-! ### Matrices `ℝ^[I, J]` -/

example (method : Method ℝ) (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t h : ℝ) (x : ℝ^[I, J]) :
    ∃ k : Fin method.stages → ℝ^[I, J],
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i :=
  step_eq method f t h x
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t h : ℝ) (x : ℝ^[I, J]) :
    step (.euler : Method ℝ) f t h x = x + h • f t x :=
  step_euler f t h x
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t h : ℝ) (x : ℝ^[I, J]) :
    step (.midpoint : Method ℝ) f t h x = x + h • f (t + h / 2) (x + (h / 2) • f t x) :=
  step_midpoint f t h x
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t h : ℝ) (x : ℝ^[I, J]) :
    step (.heun : Method ℝ) f t h x = x + (h / 2) • (f t x + f (t + h) (x + h • f t x)) :=
  step_heun f t h x
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t h : ℝ) (x : ℝ^[I, J]) :
    step (.ralston : Method ℝ) f t h x =
      x + h • ((1 / 4 : ℝ) • f t x + (3 / 4 : ℝ) • f (t + 2 * h / 3) (x + (2 * h / 3) • f t x)) :=
  step_ralston f t h x
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t h : ℝ) (x : ℝ^[I, J]) :
    step (.heunEuler : Method ℝ) f t h x = step (.heun : Method ℝ) f t h x :=
  step_heunEuler f t h x
example (method : Method ℝ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ method.order →
      ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k)
    (a : Fin method.order → ℝ^[I, J]) (t h : ℝ) :
    step method (fun s _ => ∑ k : Fin method.order, s ^ (k : ℕ) • a k) t h
        (∑ k : Fin method.order, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k) =
      ∑ k : Fin method.order, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k :=
  step_polynomial method hord a t h
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (steps : ℕ) (method : Method ℝ)
    (hsteps : 0 < steps) (r : Result ℝ (ℝ^[I, J])) (hr : r = solveFixed f t0 t1 x0 steps method) :
    (∀ n, n ≤ steps → r.ts[n]! = t0 + n * ((t1 - t0) / steps) ∧
      r.xs[n]! = Nat.rec (motive := fun _ => ℝ^[I, J]) x0
        (fun k x => step method f (t0 + k * ((t1 - t0) / steps)) ((t1 - t0) / steps) x) n) ∧
    r.t = t1 ∧ r.x = r.xs[steps]! ∧ r.status = .success :=
  solveFixed_eq_iterate f t0 t1 x0 steps method hsteps r hr
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (steps : ℕ) (method : Method ℝ)
    (r : Result ℝ (ℝ^[I, J])) (hr : r = solveFixed f t0 t1 x0 steps method) :
    r.ts.size = steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  solveFixed_sizes f t0 t1 x0 steps method r hr
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (steps : ℕ) (method : Method ℝ) :
    solveFixedFinal f t0 t1 x0 steps method = (solveFixed f t0 t1 x0 steps method).final :=
  solveFixedFinal_eq f t0 t1 x0 steps method
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J] → ℝ^[I, J]) (fp : ℝ → ℝ^[I, J] → ℝ^[I, J]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (steps : ℕ) (method : Method ℝ) :
    solveFixedFinalInPlace f t0 t1 x0 steps method = solveFixedFinal fp t0 t1 x0 steps method :=
  solveFixedFinalInPlace_eq f fp hf t0 t1 x0 steps method

/-! ## The generalized statements about the adaptive solvers

`solve_sizes`, `solve_success_end`, `solveFinal_eq`, `solveUntilFinal_eq`, `solveFinalInPlace_eq`
and `solveUntilFinalInPlace_eq` are stated at a general state `X` with the library's mixins
`[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]` (they use no law of them) and an arbitrary error norm
`errNorm`; the two comparisons of the pure solver with the in-place one add
`[CopyInto X] [LawfulCopyInto X]`. As above, the `example`s state them at `ℝ^[I]`, `ℝ^[I] × ℝ^[J]`
and `ℝ^[I, J]`, and prove them from the general statements. -/

/-! ### The former `ℝ^[I]` statements -/

example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I])) (r : Result ℝ (ℝ^[I])) (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  solve_sizes f t0 t1 x0 method cfg errNorm r hr
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I])) (r : Result ℝ (ℝ^[I])) (hr : r = solve f t0 t1 x0 method cfg errNorm)
    (hsucc : r.status = .success) : r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  solve_success_end f t0 t1 x0 method cfg errNorm r hr hsucc
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I])) :
    solveFinal f t0 t1 x0 method cfg errNorm = (solve f t0 t1 x0 method cfg errNorm).final :=
  solveFinal_eq f t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (g : ℝ → ℝ^[I] → ℝ) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I])) :
    solveUntilFinal f t0 t1 x0 g method cfg errNorm =
      (solveUntil f t0 t1 x0 g method cfg errNorm).final :=
  solveUntilFinal_eq f t0 t1 x0 g method cfg errNorm
example (f : ℝ → ℝ^[I] → ℝ^[I] → ℝ^[I]) (fp : ℝ → ℝ^[I] → ℝ^[I]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I])) :
    solveFinalInPlace f t0 t1 x0 method cfg errNorm = solveFinal fp t0 t1 x0 method cfg errNorm :=
  solveFinalInPlace_eq f fp hf t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I] → ℝ^[I] → ℝ^[I]) (fp : ℝ → ℝ^[I] → ℝ^[I]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I]) (g : ℝ → ℝ^[I] → ℝ) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I])) :
    solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      solveUntilFinal fp t0 t1 x0 g method cfg errNorm :=
  solveUntilFinalInPlace_eq f fp hf t0 t1 x0 g method cfg errNorm

/-! ### Products `ℝ^[I] × ℝ^[J]` -/

example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) (r : Result ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  solve_sizes f t0 t1 x0 method cfg errNorm r hr
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) (r : Result ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solve f t0 t1 x0 method cfg errNorm)
    (hsucc : r.status = .success) : r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  solve_success_end f t0 t1 x0 method cfg errNorm r hr hsucc
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) :
    solveFinal f t0 t1 x0 method cfg errNorm = (solve f t0 t1 x0 method cfg errNorm).final :=
  solveFinal_eq f t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (g : ℝ → ℝ^[I] × ℝ^[J] → ℝ) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) :
    solveUntilFinal f t0 t1 x0 g method cfg errNorm =
      (solveUntil f t0 t1 x0 g method cfg errNorm).final :=
  solveUntilFinal_eq f t0 t1 x0 g method cfg errNorm
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (fp : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) :
    solveFinalInPlace f t0 t1 x0 method cfg errNorm = solveFinal fp t0 t1 x0 method cfg errNorm :=
  solveFinalInPlace_eq f fp hf t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (fp : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (g : ℝ → ℝ^[I] × ℝ^[J] → ℝ) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) :
    solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      solveUntilFinal fp t0 t1 x0 g method cfg errNorm :=
  solveUntilFinalInPlace_eq f fp hf t0 t1 x0 g method cfg errNorm

/-! ### Matrices `ℝ^[I, J]` -/

example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J])) (r : Result ℝ (ℝ^[I, J])) (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  solve_sizes f t0 t1 x0 method cfg errNorm r hr
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J])) (r : Result ℝ (ℝ^[I, J])) (hr : r = solve f t0 t1 x0 method cfg errNorm)
    (hsucc : r.status = .success) : r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  solve_success_end f t0 t1 x0 method cfg errNorm r hr hsucc
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J])) :
    solveFinal f t0 t1 x0 method cfg errNorm = (solve f t0 t1 x0 method cfg errNorm).final :=
  solveFinal_eq f t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (g : ℝ → ℝ^[I, J] → ℝ) (method : Method ℝ)
    (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I, J])) :
    solveUntilFinal f t0 t1 x0 g method cfg errNorm =
      (solveUntil f t0 t1 x0 g method cfg errNorm).final :=
  solveUntilFinal_eq f t0 t1 x0 g method cfg errNorm
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J] → ℝ^[I, J]) (fp : ℝ → ℝ^[I, J] → ℝ^[I, J]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I, J])) :
    solveFinalInPlace f t0 t1 x0 method cfg errNorm = solveFinal fp t0 t1 x0 method cfg errNorm :=
  solveFinalInPlace_eq f fp hf t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J] → ℝ^[I, J]) (fp : ℝ → ℝ^[I, J] → ℝ^[I, J]) (hf : ∀ t x dx, f t x dx = fp t x)
    (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (g : ℝ → ℝ^[I, J] → ℝ) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J])) :
    solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm =
      solveUntilFinal fp t0 t1 x0 g method cfg errNorm :=
  solveUntilFinalInPlace_eq f fp hf t0 t1 x0 g method cfg errNorm

/-! ## The generalized statements about the accepted steps, times and nodes

`solve_accepted`, `solve_ts_strictMono` and `solve_eval_node` are stated at a general state `X` with
`[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` (and `[Inhabited X]` where `xs[i]!` is
read) for an arbitrary error norm `errNorm`: the acceptance test is `errorNorm cfg … errNorm ≤ 1`.
`solve_tendsto` stays at `ℝ^[I]` with the default error norm. The `example`s state the former
`ℝ^[I]` statements (with the default error norm, `wrms`), the applications at `ℝ^[I] × ℝ^[J]` and
`ℝ^[I, J]`, and the application at `ℝ^[I]` with an error norm that is identically `0`. -/

/-! ### The former `ℝ^[I]` statements -/

example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) :
    let r := solve f t0 t1 x0 method cfg
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      r.xs[i + 1]! = step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! ∧
      errorNorm cfg r.xs[i]! r.xs[i + 1]!
        (stepError method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]!) ≤ 1 :=
  solve_accepted f t0 t1 x0 method cfg _
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (r : Result ℝ (ℝ^[I])) (hr : r = solve f t0 t1 x0 method cfg) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) :=
  solve_ts_strictMono f t0 t1 x0 method cfg _ r hr
example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) (i : ℕ)
    (hi : i < (solve f t0 t1 x0 method cfg).ts.size) :
    (solve f t0 t1 x0 method cfg).eval (solve f t0 t1 x0 method cfg).ts[i]! =
      (solve f t0 t1 x0 method cfg).xs[i]! :=
  solve_eval_node f t0 t1 x0 method cfg _ i hi

/-! ### Products `ℝ^[I] × ℝ^[J]` -/

example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) :
    let r := solve f t0 t1 x0 method cfg errNorm
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      r.xs[i + 1]! = step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! ∧
      errorNorm cfg r.xs[i]! r.xs[i + 1]!
        (stepError method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]!) errNorm ≤ 1 :=
  solve_accepted f t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J]))
    (r : Result ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) :=
  solve_ts_strictMono f t0 t1 x0 method cfg errNorm r hr
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) (i : ℕ)
    (hi : i < (solve f t0 t1 x0 method cfg errNorm).ts.size) :
    (solve f t0 t1 x0 method cfg errNorm).eval (solve f t0 t1 x0 method cfg errNorm).ts[i]! =
      (solve f t0 t1 x0 method cfg errNorm).xs[i]! :=
  solve_eval_node f t0 t1 x0 method cfg errNorm i hi

/-! ### Matrices `ℝ^[I, J]` -/

example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J])) :
    let r := solve f t0 t1 x0 method cfg errNorm
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      r.xs[i + 1]! = step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! ∧
      errorNorm cfg r.xs[i]! r.xs[i + 1]!
        (stepError method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]!) errNorm ≤ 1 :=
  solve_accepted f t0 t1 x0 method cfg errNorm
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J]))
    (r : Result ℝ (ℝ^[I, J])) (hr : r = solve f t0 t1 x0 method cfg errNorm) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) :=
  solve_ts_strictMono f t0 t1 x0 method cfg errNorm r hr
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J])) (i : ℕ)
    (hi : i < (solve f t0 t1 x0 method cfg errNorm).ts.size) :
    (solve f t0 t1 x0 method cfg errNorm).eval (solve f t0 t1 x0 method cfg errNorm).ts[i]! =
      (solve f t0 t1 x0 method cfg errNorm).xs[i]! :=
  solve_eval_node f t0 t1 x0 method cfg errNorm i hi

/-! ### An arbitrary error norm: identically `0` accepts every step -/

example (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) :
    let zero : ErrorNorm ℝ (ℝ^[I]) := ⟨fun _ _ _ _ _ => 0⟩
    let r := solve f t0 t1 x0 method cfg zero
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      r.xs[i + 1]! = step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! ∧
      errorNorm cfg r.xs[i]! r.xs[i + 1]!
        (stepError method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) r.xs[i]!) zero ≤ 1 :=
  solve_accepted f t0 t1 x0 method cfg ⟨fun _ _ _ _ _ => 0⟩

/-! ## The global error bounds in `rnorm`

`solveFixed_error_le` and `solve_error_le` are stated at a general state `X` with
`[NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ]`, in
`RNorm.rnorm`, with the laws of a seminorm `hadd` and `hsmul` as hypotheses; the Lipschitz bound of
`f` and the local error `hloc` are in `rnorm` too, and `solve_error_le` holds for every error norm.
At `ℝ^[I]` `rnorm = ‖·‖` (`rnorm_eq_norm_tensor`), so the former statements with `‖·‖` and
`LipschitzWith` follow; at a product the laws are those proved in `ValuesGeneral.lean` for NumLean's
L2 `instRNormProd`, and at `ℝ^[I, J]` those of the tensors. -/

open SciLeanReborn.Spec.LinearAlgebra (rnorm_eq_norm_tensor)
open SciLeanRebornTests.ValuesGeneral (rnorm_add_tensor rnorm_smul_tensor rnorm_add_prod
  rnorm_smul_prod)

/-! ### The former `ℝ^[I]` statements, with `‖·‖` and `LipschitzWith` -/

example (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I]) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (L : NNReal) (hL : ∀ t, LipschitzWith L (f t))
    (hΛ : 0 < method.incrementLipschitz L) (C : ℝ)
    (hloc : ∀ t h, t0 ≤ t → 0 ≤ h → t + h ≤ t1 →
      ‖y (t + h) - step method f t h (y t)‖ ≤ C * h ^ (method.order + 1))
    (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / steps * L ≤ 1) :
    ‖(solveFixed f t0 t1 (y t0) steps method).x - y t1‖ ≤
      C * (Real.exp (method.incrementLipschitz L * (t1 - t0)) - 1) /
        method.incrementLipschitz L * ((t1 - t0) / steps) ^ method.order := by
  simp only [← rnorm_eq_norm_tensor] at hloc ⊢
  exact solveFixed_error_le rnorm_add_tensor rnorm_smul_tensor method f y t0 t1 ht hy L
    (fun t u v => by
      rw [rnorm_eq_norm_tensor, rnorm_eq_norm_tensor]; exact (hL t).norm_sub_le u v)
    hΛ C hloc steps hsteps hh
example (f : ℝ → ℝ^[I] → ℝ^[I]) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (r : Result ℝ (ℝ^[I]))
    (hr : r = solve f t0 t1 (y t0) method cfg) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t, LipschitzWith L (f t))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    ‖r.x - y t1‖ ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (method.incrementLipschitz L * (t1 - r.ts[i + 1]!)) *
        ‖y r.ts[i + 1]! - step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!)‖ := by
  simp only [← rnorm_eq_norm_tensor] at ⊢
  exact solve_error_le rnorm_add_tensor rnorm_smul_tensor f y t0 t1 ht hy method cfg _ r hr hsucc L
    (fun t u v => by
      rw [rnorm_eq_norm_tensor, rnorm_eq_norm_tensor]; exact (hL t).norm_sub_le u v)
    hh

/-! ### Products `ℝ^[I] × ℝ^[J]` -/

example (method : Method ℝ) (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (y : ℝ → ℝ^[I] × ℝ^[J])
    (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hΛ : 0 < method.incrementLipschitz L) (C : ℝ)
    (hloc : ∀ t h, t0 ≤ t → 0 ≤ h → t + h ≤ t1 →
      RNorm.rnorm (y (t + h) - step method f t h (y t)) ≤ C * h ^ (method.order + 1))
    (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / steps * L ≤ 1) :
    RNorm.rnorm ((solveFixed f t0 t1 (y t0) steps method).x - y t1) ≤
      C * (Real.exp (method.incrementLipschitz L * (t1 - t0)) - 1) /
        method.incrementLipschitz L * ((t1 - t0) / steps) ^ method.order := by
  exact solveFixed_error_le rnorm_add_prod rnorm_smul_prod method f y t0 t1 ht hy L hL hΛ C hloc
    steps hsteps hh
example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (y : ℝ → ℝ^[I] × ℝ^[J])
    (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J])) (r : Result ℝ (ℝ^[I] × ℝ^[J]))
    (hr : r = solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    RNorm.rnorm (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (method.incrementLipschitz L * (t1 - r.ts[i + 1]!)) *
        RNorm.rnorm (y r.ts[i + 1]! - step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!)) := by
  exact solve_error_le rnorm_add_prod rnorm_smul_prod f y t0 t1 ht hy method cfg errNorm r hr
    hsucc L hL hh

/-! ### Matrices `ℝ^[I, J]` -/

example (method : Method ℝ) (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (y : ℝ → ℝ^[I, J]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hΛ : 0 < method.incrementLipschitz L) (C : ℝ)
    (hloc : ∀ t h, t0 ≤ t → 0 ≤ h → t + h ≤ t1 →
      RNorm.rnorm (y (t + h) - step method f t h (y t)) ≤ C * h ^ (method.order + 1))
    (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / steps * L ≤ 1) :
    RNorm.rnorm ((solveFixed f t0 t1 (y t0) steps method).x - y t1) ≤
      C * (Real.exp (method.incrementLipschitz L * (t1 - t0)) - 1) /
        method.incrementLipschitz L * ((t1 - t0) / steps) ^ method.order := by
  exact solveFixed_error_le rnorm_add_tensor rnorm_smul_tensor method f y t0 t1 ht hy L hL hΛ C hloc
    steps hsteps hh
example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (y : ℝ → ℝ^[I, J]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ)
    (errNorm : ErrorNorm ℝ (ℝ^[I, J])) (r : Result ℝ (ℝ^[I, J]))
    (hr : r = solve f t0 t1 (y t0) method cfg errNorm) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    RNorm.rnorm (r.x - y t1) ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (method.incrementLipschitz L * (t1 - r.ts[i + 1]!)) *
        RNorm.rnorm (y r.ts[i + 1]! - step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!)) := by
  exact solve_error_le rnorm_add_tensor rnorm_smul_tensor f y t0 t1 ht hy method cfg errNorm r hr
    hsucc L hL hh

/-! ## The dense-output bound in `rnorm`

`solve_eval_error_le` is at a general `X`, in `RNorm.rnorm` with the laws of a continuous seminorm
`hadd`, `hsmul` and `hcont`; the Lipschitz bound of `f`, the bound `M4` of the fourth derivative and
the node errors are in `rnorm` too, for every error norm. At `ℝ^[I]` `rnorm = ‖·‖`, so the former
statement with `‖·‖` and `LipschitzWith` follows; at a product and at `ℝ^[I, J]` the laws are those
of `ValuesGeneral.lean` (`rnorm_cont_prod`, `rnorm_cont_tensor` as in Phase 3). -/

open SciLeanRebornTests.ValuesGeneral (rnorm_cont_tensor rnorm_cont_prod)

/-! ### The former `ℝ^[I]` statement, with `‖·‖` and `LipschitzWith` -/

example (f : ℝ → ℝ^[I] → ℝ^[I]) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I])) (x0 : ℝ^[I])
    (r : Result ℝ (ℝ^[I])) (hr : r = solve f t0 t1 x0 method cfg errNorm) (L : NNReal)
    (hL : ∀ t, LipschitzWith L (f t))
    (i : ℕ) (hi : i + 1 < r.ts.size) (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!))
    (M4 : ℝ) (hM : ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!,
      ‖iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s‖ ≤ M4)
    (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
    ‖r.eval t - y t‖ ≤
      max ‖r.xs[i]! - y r.ts[i]!‖ ‖r.xs[i + 1]! - y r.ts[i + 1]!‖ +
      (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * L *
        (‖r.xs[i]! - y r.ts[i]!‖ + ‖r.xs[i + 1]! - y r.ts[i + 1]!‖) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 := by
  simp only [← rnorm_eq_norm_tensor] at hM ⊢
  exact solve_eval_error_le rnorm_add_tensor rnorm_smul_tensor rnorm_cont_tensor f y t0 t1 ht hy
    method cfg errNorm x0 r hr L
    (fun t u v => by
      rw [rnorm_eq_norm_tensor, rnorm_eq_norm_tensor]; exact (hL t).norm_sub_le u v)
    i hi hy4 M4 hM t htm

/-! ### Products `ℝ^[I] × ℝ^[J]` -/

example (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (y : ℝ → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ)
    (ht : t0 ≤ t1) (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I] × ℝ^[J]))
    (x0 : ℝ^[I] × ℝ^[J]) (r : Result ℝ (ℝ^[I] × ℝ^[J]))
    (hr : r = solve f t0 t1 x0 method cfg errNorm) (L : NNReal)
    (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (i : ℕ) (hi : i + 1 < r.ts.size) (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!))
    (M4 : ℝ) (hM : ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!,
      RNorm.rnorm (iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s) ≤ M4)
    (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
    RNorm.rnorm (r.eval t - y t) ≤
      max (RNorm.rnorm (r.xs[i]! - y r.ts[i]!)) (RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * L *
        (RNorm.rnorm (r.xs[i]! - y r.ts[i]!) + RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 :=
  solve_eval_error_le rnorm_add_prod rnorm_smul_prod rnorm_cont_prod f y t0 t1 ht hy method cfg
    errNorm x0 r hr L hL i hi hy4 M4 hM t htm

/-! ### Matrices `ℝ^[I, J]` -/

example (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (y : ℝ → ℝ^[I, J]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (errNorm : ErrorNorm ℝ (ℝ^[I, J])) (x0 : ℝ^[I, J])
    (r : Result ℝ (ℝ^[I, J])) (hr : r = solve f t0 t1 x0 method cfg errNorm) (L : NNReal)
    (hL : ∀ t u v, RNorm.rnorm (f t u - f t v) ≤ L * RNorm.rnorm (u - v))
    (i : ℕ) (hi : i + 1 < r.ts.size) (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!))
    (M4 : ℝ) (hM : ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!,
      RNorm.rnorm (iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s) ≤ M4)
    (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
    RNorm.rnorm (r.eval t - y t) ≤
      max (RNorm.rnorm (r.xs[i]! - y r.ts[i]!)) (RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * L *
        (RNorm.rnorm (r.xs[i]! - y r.ts[i]!) + RNorm.rnorm (r.xs[i + 1]! - y r.ts[i + 1]!)) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 :=
  solve_eval_error_le rnorm_add_tensor rnorm_smul_tensor rnorm_cont_tensor f y t0 t1 ht hy method
    cfg errNorm x0 r hr L hL i hi hy4 M4 hM t htm

/-! ## Axioms of the generalized statements

Only `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`. -/

/--
info: 'SciLeanReborn.ODE.step_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_eq

/--
info: 'SciLeanReborn.ODE.step_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_euler

/--
info: 'SciLeanReborn.ODE.step_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_midpoint

/--
info: 'SciLeanReborn.ODE.step_heun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_heun

/--
info: 'SciLeanReborn.ODE.step_ralston' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_ralston

/--
info: 'SciLeanReborn.ODE.step_heunEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_heunEuler

/--
info: 'SciLeanReborn.ODE.step_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_polynomial

/--
info: 'SciLeanReborn.ODE.solveFixed_eq_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixed_eq_iterate

/--
info: 'SciLeanReborn.ODE.solveFixed_sizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixed_sizes

/--
info: 'SciLeanReborn.ODE.solveFixedFinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixedFinal_eq

/--
info: 'SciLeanReborn.ODE.solveFixedFinalInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixedFinalInPlace_eq

/--
info: 'SciLeanReborn.ODE.solve_sizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solve_sizes

/--
info: 'SciLeanReborn.ODE.solve_success_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solve_success_end

/--
info: 'SciLeanReborn.ODE.solveFinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFinal_eq

/--
info: 'SciLeanReborn.ODE.solveUntilFinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveUntilFinal_eq

/--
info: 'SciLeanReborn.ODE.solveFinalInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFinalInPlace_eq

/--
info: 'SciLeanReborn.ODE.solveUntilFinalInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveUntilFinalInPlace_eq

/--
info: 'SciLeanReborn.ODE.solve_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solve_accepted

/--
info: 'SciLeanReborn.ODE.solve_ts_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solve_ts_strictMono

/--
info: 'SciLeanReborn.ODE.solve_eval_node' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solve_eval_node

/--
info: 'SciLeanReborn.ODE.solveFixed_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixed_error_le

/--
info: 'SciLeanReborn.ODE.solve_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solve_error_le

/--
info: 'SciLeanReborn.ODE.solve_eval_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solve_eval_error_le

/-! ## The implicit solvers on a general state `X` (Phase 5)

`StageSolver R X σ`, `stepImplicit`, `stepBDF2` and the `solveImplicit*` family take any `X` with
`[AddGroupOps X] [SMul R X] [Axpy R X]` (`[CopyInto X]` for the in-place and final-state ones) and
the trailing `errNorm : ErrorNorm R X` (default `ErrorNorm.Default`: `wrms`, for flat storage
only). Their bodies are `sorry` until the stiff plan's Phase 2, so these are call
shapes. The adapters are in `ODE/ImplicitAdapters.lean`: `StageSolver.dense` on a state with flat
storage `[HasFlatRepr X Rs n]` (gap N25: the Jacobian is typed by the flat length, `nI * 1` at
`ℝ^[I]`, `nI * 1 + nJ * 1` at a product, and a numeral `n` at `Float^[n]`) and
`StageSolver.krylov` with the explicit `maxIter`. -/

section Implicit

/-! `Float^[n]` with `.dense` and `.krylov`: the heat equation `u' = L u` (mass identity). -/

example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitFinalResult Float (Float^[3]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitResult Float (Float^[3]) :=
  solveImplicit f 0 1 x0 .sdirk2 (StageSolver.dense jac) { rtol := 1e-6, atol := 1e-9 }
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitResult Float (Float^[3]) :=
  solveImplicitFixed f 0 1 x0 100 .crankNicolson (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitFinalResult Float (Float^[3]) :=
  solveImplicitFixedFinal f 0 1 x0 100 (.bdf 2) (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (mass : Float^[3] → Float^[3] → Float^[3]) (x0 : Float^[3]) :
    ImplicitFinalResult Float (Float^[3]) :=
  solveImplicitFinal f 0 1 x0 .esdirk43 (StageSolver.dense jac mass)
    { rtol := 1e-8, atol := 1e-10 } ErrorNorm.normwise
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitFinalResult Float (Float^[3]) × Float :=
  stepImplicit f 0 0.1 x0 .backwardEuler (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (xp x xpred : Float^[3]) : ImplicitFinalResult Float (Float^[3]) × Float :=
  stepBDF2 f 0 0.1 1 xp x xpred (StageSolver.dense jac)
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n])
    (jvp : Float → Float^[n] → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    ImplicitFinalResult Float (Float^[n]) :=
  solveImplicitFinalInPlace rhs 0 1 u0 .sdirk2 (StageSolver.krylov jvp (10 * n))
example (n : ℕ) (f : Float → Float^[n] → Float^[n])
    (jvp : Float → Float^[n] → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    ImplicitResult Float (Float^[n]) :=
  solveImplicit f 0 1 u0 .sdirk2 (StageSolver.krylov jvp (10 * n) (restart := 30))
    { rtol := 1e-6, atol := 1e-9 }
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n])
    (jvp : Float → Float^[n] → Float^[n] → Float^[n] → Float^[n])
    (prec : Float → Float^[n] → Float → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    ImplicitFinalResult Float (Float^[n]) :=
  solveImplicitFixedFinalInPlace rhs 0 1 u0 100 .backwardEuler
    (StageSolver.krylov jvp (10 * n) (prec := prec))

/-! The oracle's types at a generic `I`: the flat length of `Float^[I]` is `nI * 1`, so the dense
Jacobian is typed `Float^[nI * 1, nI * 1]`. -/

example (f : Float → Float^[I] → Float^[I]) (jac : Float → Float^[I] → Float^[nI * 1, nI * 1])
    (x0 : Float^[I]) : ImplicitFinalResult Float (Float^[I]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.dense jac)
example (f : Float → Float^[I] → Float^[I])
    (jvp : Float → Float^[I] → Float^[I] → Float^[I] → Float^[I]) (x0 : Float^[I]) :
    ImplicitFinalResult Float (Float^[I]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.krylov jvp (10 * nI))

/-! `Float^[I] × Float^[J]`: a coupled system, `.krylov` (and `.dense`, whose flat length is
`nI * 1 + nJ * 1`). -/

example (f : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jvp : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J] →
      Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    ImplicitFinalResult Float (Float^[I] × Float^[J]) :=
  solveImplicitFinal f 0 1 x0 .sdirk2 (StageSolver.krylov jvp (10 * (nI + nJ)))
example (f : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jvp : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J] →
      Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    ImplicitResult Float (Float^[I] × Float^[J]) :=
  solveImplicit f 0 1 x0 .esdirk32 (StageSolver.krylov jvp (10 * (nI + nJ)))
example (f : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jac : Float → Float^[I] × Float^[J] → Float^[nI * 1 + nJ * 1, nI * 1 + nJ * 1])
    (x0 : Float^[I] × Float^[J]) : ImplicitFinalResult Float (Float^[I] × Float^[J]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.dense jac)

/-! `Complex64^[I]` over `Float`: `.krylov` only (no flat storage, so no `.dense`); there is no
default error norm, so the calls pass `ErrorNorm.normwise`. -/

example (f : Float → Complex64^[I] → Complex64^[I])
    (jvp : Float → Complex64^[I] → Complex64^[I] → Complex64^[I] → Complex64^[I])
    (x0 : Complex64^[I]) : ImplicitFinalResult Float (Complex64^[I]) :=
  solveImplicitFinal f 0 1 x0 .sdirk2 (StageSolver.krylov jvp (10 * nI))
    {} ErrorNorm.normwise

/-! The hypotheses of `stepImplicit_theta_linear` are satisfiable at `ℝ^[I]`: the dense oracle's
flat Jacobian `Af : ℝ^[nI * 1, nI * 1]` is related to the matrix `A : ℝ^[I, I]` through the flat
vectors `HasFlatRepr.toVector`. At `I = Fin 2` (where `2 * 1` reduces to `2`) `Af = A` does it, since
`Tensor.ofVector ∘ HasFlatRepr.toVector` is the identity of `ℝ^[Fin 2]`. -/

theorem ofVector_toVector_fin2 (w : ℝ^[Fin 2]) :
    (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) w) : ℝ^[2 * 1]) = w := by
  apply Tensor.ext
  intro i
  simp [Tensor.getElem_ofVector, HasFlatRepr.toVector]
  simp [Tensor.getElem_eq_get, Tensor.get, Tensor.offset]
  rfl

example (A : ℝ^[Fin 2, Fin 2]) :
    ∃ Af : ℝ^[2 * 1, 2 * 1], ∀ v : ℝ^[Fin 2],
      (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) (A *ᵥ v)) : ℝ^[2 * 1]) =
        Af *ᵥ (Tensor.ofVector (HasFlatRepr.toVector (Ks := Array ℝ) v) : ℝ^[2 * 1]) :=
  ⟨A, fun v => by rw [ofVector_toVector_fin2, ofVector_toVector_fin2]⟩

/-! The generic solver statements of `ODE/ImplicitSpec.lean` at `ℝ^[I]` (default `wrms`),
`ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` with the library's instances, by plain application. -/

section SolversI

variable {σ : Type} (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (m : ImplicitMethod ℝ)
  (o : StageSolver ℝ (ℝ^[I]) σ) (cfg : ImplicitConfig ℝ)

example (r : ImplicitResult ℝ (ℝ^[I])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_accepted f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_sizes f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_ts_strictMono f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm)
    (hs : r.status = .success) :=
  solveImplicit_success_end f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr hs
example (n : ℕ) (hn : 0 < n) (r : ImplicitResult ℝ (ℝ^[I]))
    (hr : r = solveImplicitFixed f t0 t1 x0 n m o cfg ErrorNorm.Default.norm) :=
  solveImplicitFixed_grid f t0 t1 x0 n hn m o cfg ErrorNorm.Default.norm r hr
example := solveImplicitFinal_eq f t0 t1 x0 m o cfg ErrorNorm.Default.norm
example (n : ℕ) := solveImplicitFixedFinal_eq f t0 t1 x0 n m o cfg ErrorNorm.Default.norm

end SolversI

section SolversP

variable {σ : Type} (f : ℝ → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (t0 t1 : ℝ) (x0 : ℝ^[I] × ℝ^[J]) (m : ImplicitMethod ℝ)
  (o : StageSolver ℝ (ℝ^[I] × ℝ^[J]) σ) (cfg : ImplicitConfig ℝ)

example (r : ImplicitResult ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_accepted f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_sizes f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_ts_strictMono f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I] × ℝ^[J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm)
    (hs : r.status = .success) :=
  solveImplicit_success_end f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr hs
example (n : ℕ) (hn : 0 < n) (r : ImplicitResult ℝ (ℝ^[I] × ℝ^[J]))
    (hr : r = solveImplicitFixed f t0 t1 x0 n m o cfg ErrorNorm.Default.norm) :=
  solveImplicitFixed_grid f t0 t1 x0 n hn m o cfg ErrorNorm.Default.norm r hr
example := solveImplicitFinal_eq f t0 t1 x0 m o cfg ErrorNorm.Default.norm
example (n : ℕ) := solveImplicitFixedFinal_eq f t0 t1 x0 n m o cfg ErrorNorm.Default.norm

end SolversP

section SolversM

variable {σ : Type} (f : ℝ → ℝ^[I, J] → ℝ^[I, J]) (t0 t1 : ℝ) (x0 : ℝ^[I, J]) (m : ImplicitMethod ℝ)
  (o : StageSolver ℝ (ℝ^[I, J]) σ) (cfg : ImplicitConfig ℝ)

example (r : ImplicitResult ℝ (ℝ^[I, J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_accepted f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I, J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_sizes f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I, J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm) :=
  solveImplicit_ts_strictMono f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr
example (r : ImplicitResult ℝ (ℝ^[I, J])) (hr : r = solveImplicit f t0 t1 x0 m o cfg ErrorNorm.Default.norm)
    (hs : r.status = .success) :=
  solveImplicit_success_end f t0 t1 x0 m o cfg ErrorNorm.Default.norm r hr hs
example (n : ℕ) (hn : 0 < n) (r : ImplicitResult ℝ (ℝ^[I, J]))
    (hr : r = solveImplicitFixed f t0 t1 x0 n m o cfg ErrorNorm.Default.norm) :=
  solveImplicitFixed_grid f t0 t1 x0 n hn m o cfg ErrorNorm.Default.norm r hr
example := solveImplicitFinal_eq f t0 t1 x0 m o cfg ErrorNorm.Default.norm
example (n : ℕ) := solveImplicitFixedFinal_eq f t0 t1 x0 n m o cfg ErrorNorm.Default.norm

end SolversM

end Implicit

/-! ## Run-time tests -/

section Run

/-- The product state of the split oscillator. -/
abbrev PState := Float^[3] × Float^[3]

/-- The flat twin: components `q₀ q₁ q₂ p₀ p₁ p₂`. -/
abbrev FState := Float^[6]

/-- `Ω²` of the component `k`: `Ω = diag(1, 2, 3)`. -/
def om2 (k : Nat) : Float := (k.toFloat + 1) * (k.toFloat + 1)

/-- The split oscillator `q' = p`, `p' = -Ω² q`. -/
def fP (_ : Float) (x : PState) : PState :=
  (x.2, Tensor.ofFn fun k : Fin 3 => -(om2 k.val * x.1[k]))

/-- Its flat twin, with the same arithmetic on the same components. -/
def fF (_ : Float) (u : FState) : FState :=
  Tensor.ofFn fun i : Fin 6 =>
    if h : i.val < 3 then u[(⟨i.val + 3, by omega⟩ : Fin 6)]
    else -(om2 (i.val - 3) * u[(⟨i.val - 3, by omega⟩ : Fin 6)])

/-- The in-place right-hand side of the product: `f t x` copied into the buffer by the `CopyInto`
of the product. -/
def fPi (t : Float) (x dst : PState) : PState := CopyInto.copyInto (fP t x) dst

/-- The same, componentwise. -/
def fPc (t : Float) (x dst : PState) : PState :=
  (CopyInto.copyInto (fP t x).1 dst.1, CopyInto.copyInto (fP t x).2 dst.2)

/-- The in-place right-hand side of the flat twin. -/
def fFi (t : Float) (u dst : FState) : FState := CopyInto.copyInto (fF t u) dst

/-- The flat form of a product state. -/
def flat (x : PState) : FState :=
  Tensor.ofFn fun i : Fin 6 =>
    if h : i.val < 3 then x.1[(⟨i.val, h⟩ : Fin 3)] else x.2[(⟨i.val - 3, by omega⟩ : Fin 3)]

/-- The product form of a flat state. -/
def unflat (u : FState) : PState :=
  (Tensor.ofFn fun k : Fin 3 => u[(⟨k.val, by omega⟩ : Fin 6)],
    Tensor.ofFn fun k : Fin 3 => u[(⟨k.val + 3, by omega⟩ : Fin 6)])

/-- Bitwise (`==`) equality of a product state and a flat state. -/
def sameP (a : PState) (b : FState) : Bool :=
  (List.finRange 6).all fun i => (flat a)[i] == b[i]

/-- Bitwise equality of two flat states. -/
def same6 (a b : FState) : Bool := (List.finRange 6).all fun i => a[i] == b[i]

/-- Bitwise equality of an array of product states and one of flat states. -/
def samePs (a : Array PState) (b : Array FState) : Bool :=
  a.size == b.size && (List.range a.size).all fun i => sameP a[i]! b[i]!

/-- All fields of a product result and a flat result, bitwise. -/
def sameRes (a : Result Float PState) (b : Result Float FState) : Bool :=
  a.t == b.t && sameP a.x b.x && a.ts == b.ts && samePs a.xs b.xs && samePs a.dxs b.dxs &&
    a.status == b.status && a.steps == b.steps && a.evals == b.evals

/-- All fields of a product final result and a flat final result, bitwise. -/
def sameFin (a : FinalResult Float PState) (b : FinalResult Float FState) : Bool :=
  a.t == b.t && sameP a.x b.x && a.status == b.status && a.steps == b.steps && a.evals == b.evals

/-- The `final` of a result against a final result, on the product. -/
def sameFinP (a b : FinalResult Float PState) : Bool :=
  a.t == b.t && same6 (flat a.x) (flat b.x) && a.status == b.status && a.steps == b.steps &&
    a.evals == b.evals

/-- The exact solution `qₖ(t) = qₖ(0) cos ωₖt + pₖ(0)/ωₖ sin ωₖt`, `pₖ = qₖ'`, `ωₖ = k + 1`. -/
def exact (q0 p0 : Float^[3]) (t : Float) : PState :=
  (Tensor.ofFn fun k : Fin 3 =>
      q0[k] * Float.cos ((k.val.toFloat + 1) * t) +
        p0[k] / (k.val.toFloat + 1) * Float.sin ((k.val.toFloat + 1) * t),
    Tensor.ofFn fun k : Fin 3 =>
      -(q0[k] * (k.val.toFloat + 1)) * Float.sin ((k.val.toFloat + 1) * t) +
        p0[k] * Float.cos ((k.val.toFloat + 1) * t))

/-- The largest componentwise distance of two product states. -/
def distP (a b : PState) : Float :=
  (List.finRange 6).foldl (fun m i => max m ((flat a)[i] - (flat b)[i]).abs) 0

/-- The initial state of the oscillator. -/
def x0P : PState := (⊞[1.0, 0.5, -0.25], ⊞[0.0, 1.0, 2.0])

/-- The largest distance of the stored states of a result from the exact solution. -/
def maxExactErr (r : Result Float PState) : Float :=
  (List.range r.ts.size).foldl
    (fun m i => max m (distP r.xs[i]! (exact x0P.1 x0P.2 r.ts[i]!))) 0

/-- A number in scientific notation with three digits (`0` for `0`). -/
def sci (x : Float) : String :=
  if x == 0 then "0" else
    let e := Float.floor (Float.log10 x.abs)
    let m := Float.round (x / Float.pow 10 e * 100) / 100
    s!"{m}e{e.toInt64.toInt}"

/-- The bound for the global error of an adaptive run with `steps` accepted steps: the local error
of every step is controlled to `atol + rtol |x|`, and the errors of the steps add up (the
oscillator is neutrally stable, so they are not amplified): `2 · steps · (atol + rtol · xmax)` with
`xmax = 3` above the largest component of the exact solution (`2.3`). -/
def globalBound (cfg : Config Float) (steps : ℕ) : Float :=
  2 * steps.toFloat * (cfg.atol + cfg.rtol * 3)

/-- The product runs against the flat runs. -/
def testProduct : IO Unit := do
  let x0F := flat x0P
  let cfg : Config Float := { rtol := 1e-8, atol := 1e-10 }
  -- `solve`: an embedded pair and step doubling
  for (name, m) in [("dopri5", Method.dopri5), ("rk4", Method.rk4)] do
    let rp := solve fP 0 10 x0P m cfg
    let rf := solve fF 0 10 x0F m cfg
    expect s!"product solve {name} = flat" (sameRes rp rf)
    let e := maxExactErr rp
    let tol := globalBound cfg rp.steps
    IO.println s!"product solve {name}: steps {rp.steps}, evals {rp.evals}, max error vs exact {sci e} (bound {sci tol})"
    expect s!"product solve {name} success" (rp.status == .success && rp.t == 10)
    expect s!"product solve {name} exact" (e ≤ tol) s!"{e}"
    -- the final-state solvers against `solve`
    expect s!"product solveFinal {name}" (sameFinP (solveFinal fP 0 10 x0P m cfg) rp.final)
    expect s!"product solveFinalInPlace {name} (CopyInto)"
      (sameFinP (solveFinalInPlace fPi 0 10 x0P m cfg) rp.final)
    expect s!"product solveFinalInPlace {name} (componentwise)"
      (sameFinP (solveFinalInPlace fPc 0 10 x0P m cfg) rp.final)
    expect s!"flat solveFinalInPlace {name}" (sameFin (solveFinalInPlace fPc 0 10 x0P m cfg)
      (solveFinalInPlace fFi 0 10 x0F m cfg))
  -- `solveFixed`
  let rp := solveFixed fP 0 10 x0P 1000 .rk4
  let rf := solveFixed fF 0 10 x0F 1000 .rk4
  expect "product solveFixed rk4 = flat" (sameRes rp rf)
  let e := maxExactErr rp
  IO.println s!"product solveFixed rk4: 1000 steps, max error vs exact {sci e}"
  -- `rk4` is of order 4: the global error is about `ω⁵ t h⁴ / 120` times the amplitude, `ω = 3`,
  -- `t = 10`, `h = 0.01`; measured `4.2e-7`
  expect "product solveFixed rk4 exact" (e ≤ 1e-6) s!"{e}"
  expect "product solveFixedFinal" (sameFinP (solveFixedFinal fP 0 10 x0P 1000 .rk4) rp.final)
  expect "product solveFixedFinalInPlace"
    (sameFinP (solveFixedFinalInPlace fPi 0 10 x0P 1000 .rk4) rp.final)
  -- the event `q₀ = 0` at `t = π/2`
  let gP : Float → PState → Float := fun _ x => x.1[(0 : Fin 3)]
  let gF : Float → FState → Float := fun _ u => u[(0 : Fin 6)]
  let pi2 := 1.5707963267948966
  for (name, m) in [("dopri5", Method.dopri5), ("rk4", Method.rk4)] do
    let up := solveUntil fP 0 10 x0P gP m cfg
    let uf := solveUntil fF 0 10 x0F gF m cfg
    expect s!"product solveUntil {name} = flat" (sameRes up uf)
    expect s!"product solveUntil {name} event" (up.status == .event)
    IO.println s!"product solveUntil {name}: t {up.t}, |t - π/2| {sci (up.t - pi2).abs}"
    -- the root of the Hermite interpolant of the step: its error is of the order of the local error
    expect s!"product solveUntil {name} at π/2" ((up.t - pi2).abs ≤ 1e-7) s!"{up.t}"
    expect s!"product solveUntilFinal {name}" (sameFinP (solveUntilFinal fP 0 10 x0P gP m cfg) up.final)
    expect s!"product solveUntilFinalInPlace {name}"
      (sameFinP (solveUntilFinalInPlace fPi 0 10 x0P gP m cfg) up.final)
    expect s!"flat solveUntilFinalInPlace {name}"
      (sameFin (solveUntilFinalInPlace fPc 0 10 x0P gP m cfg) (solveUntilFinalInPlace fFi 0 10 x0F gF m cfg))
  -- dense output
  let rp := solve fP 0 10 x0P .dopri5 cfg
  let rf := solve fF 0 10 x0F .dopri5 cfg
  for t in [0.37, 2.9, 5.55, 7.123, 9.99] do
    expect s!"product Result.eval {t} = flat" (sameP (Result.eval rp t) (Result.eval rf t))
    let e := distP (Result.eval rp t) (exact x0P.1 x0P.2 t)
    IO.println s!"product Result.eval {t}: error vs exact {sci e}"
    expect s!"product Result.eval {t} exact" (e ≤ globalBound cfg rp.steps) s!"{e}"
  -- the normwise error test: the L2 `rnorm` of the product against the flat `rnorm`
  for (name, m) in [("dopri5", Method.dopri5), ("rk4", Method.rk4)] do
    let np := solve fP 0 10 x0P m cfg ErrorNorm.normwise
    let nf := solve fF 0 10 x0F m cfg ErrorNorm.normwise
    let wp := solve fP 0 10 x0P m cfg
    let dx := distP np.x (unflat nf.x)
    IO.println s!"product normwise {name}: steps {np.steps} (flat {nf.steps}, wrms {wp.steps}), evals {np.evals} (flat {nf.evals}), identical to flat {sameRes np nf}, |x - x_flat| {sci dx}"
    expect s!"product normwise {name} status" (np.status == .success && nf.status == .success)
    expect s!"product normwise {name} steps and evals" (np.steps == nf.steps && np.evals == nf.evals)
    -- the states are not bitwise equal (measured `4e-14`, `1e-14`): the attempts and the step
    -- sizes agree, but the norm of the product is `√(‖q‖² + ‖p‖²)` and the flat one a single sum
    expect s!"product normwise {name} state vs flat" (dx ≤ 1e-9) s!"{dx}"
    IO.println s!"product normwise {name}: max error vs exact {sci (maxExactErr np)}"
    expect s!"product normwise {name} exact" (maxExactErr np ≤ globalBound cfg np.steps)
      s!"{maxExactErr np}"

/-- The nested state `X : Float^[2, 3]`. -/
abbrev NState := Float^[2, 3]

/-- The coupling matrix `A = [[-1/2, 1], [-1, -1/2]]` of `X' = A X`, `Aᵢₖ` as `a i k`. -/
def aEntry (i k : Fin 2) : Float :=
  if i.val == k.val then -0.5 else if i.val == 0 then 1 else -1

/-- `X' = A X` at `Float^[2, 3]`: `(A X)ᵢⱼ = Aᵢ₀ X₀ⱼ + Aᵢ₁ X₁ⱼ`. -/
def fN (_ : Float) (x : NState) : NState :=
  Tensor.ofFn fun ij : Fin 2 × Fin 3 =>
    aEntry ij.1 0 * x[((0 : Fin 2), ij.2)] + aEntry ij.1 1 * x[((1 : Fin 2), ij.2)]

/-- Its flat twin, component `3 i + j`, with the same arithmetic. -/
def fNF (_ : Float) (u : FState) : FState :=
  Tensor.ofFn fun c : Fin 6 =>
    let i : Fin 2 := ⟨c.val / 3, by omega⟩
    aEntry i 0 * u[(⟨c.val % 3, by omega⟩ : Fin 6)] +
      aEntry i 1 * u[(⟨3 + c.val % 3, by omega⟩ : Fin 6)]

/-- The flat form of a nested state, component `3 i + j`. -/
def flatN (x : NState) : FState :=
  Tensor.ofFn fun c : Fin 6 => x[((⟨c.val / 3, by omega⟩ : Fin 2), (⟨c.val % 3, by omega⟩ : Fin 3))]

/-- Bitwise equality of a nested state and a flat state. -/
def sameN (a : NState) (b : FState) : Bool := same6 (flatN a) b

/-- The initial nested state, component `3 i + j`. -/
def x0N : NState := Tensor.ofFn fun ij : Fin 2 × Fin 3 => 1.0 + 0.5 * ij.1.val.toFloat - 0.25 * ij.2.val.toFloat

/-- The exact solution `X(t) = e^{-t/2} (cos t X₀ + sin t J X₀)`, `J = [[0, 1], [-1, 0]]`. -/
def exactN (t : Float) : NState :=
  Tensor.ofFn fun ij : Fin 2 × Fin 3 =>
    Float.exp (-0.5 * t) *
      (Float.cos t * x0N[ij] +
        Float.sin t * (if ij.1.val == 0 then x0N[((1 : Fin 2), ij.2)] else -x0N[((0 : Fin 2), ij.2)]))

/-- The nested runs against the flat runs. -/
def testNested : IO Unit := do
  let x0F := flatN x0N
  let cfg : Config Float := { rtol := 1e-8, atol := 1e-10 }
  let sameResN (a : Result Float NState) (b : Result Float FState) : Bool :=
    a.t == b.t && sameN a.x b.x && a.ts == b.ts && a.xs.size == b.xs.size &&
      (List.range a.xs.size).all (fun i => sameN a.xs[i]! b.xs[i]!) &&
      (List.range a.dxs.size).all (fun i => sameN a.dxs[i]! b.dxs[i]!) && a.dxs.size == b.dxs.size &&
      a.status == b.status && a.steps == b.steps && a.evals == b.evals
  for (name, m) in [("dopri5", Method.dopri5), ("rk4", Method.rk4)] do
    let rn := solve fN 0 5 x0N m cfg
    let rf := solve fNF 0 5 x0F m cfg
    expect s!"nested solve {name} = flat" (sameResN rn rf)
    let e := (List.range rn.ts.size).foldl (fun m i =>
      max m (((List.finRange 6).foldl (fun m c => max m ((flatN rn.xs[i]!)[c] - (flatN (exactN rn.ts[i]!))[c]).abs) 0))) 0
    IO.println s!"nested solve {name}: steps {rn.steps}, evals {rn.evals}, max error vs exact {sci e}"
    expect s!"nested solve {name} exact" (e ≤ globalBound cfg rn.steps) s!"{e}"
  let rn := solveFixed fN 0 5 x0N 500 .rk4
  let rf := solveFixed fNF 0 5 x0F 500 .rk4
  expect "nested solveFixed rk4 = flat" (sameResN rn rf)
  expect "nested Result.eval = flat" (sameN (Result.eval rn 1.234) (Result.eval rf 1.234))

/-! ### A complex Schrödinger toy model with real time

`ψ' = -i H ψ` at `Complex64^[16]` over `Float`, `H` the periodic lattice Laplacian
`(H ψ)ⱼ = 2ψⱼ − ψⱼ₋₁ − ψⱼ₊₁`, `ψ(0) = e^{i k₁ j} + ½ e^{i k₂ j}` with `kₘ = 2π mₘ / 16`
(`m₁ = 1`, `m₂ = 3`). The plane waves are eigenvectors of `H` with `Eₘ = 2 − 2 cos kₘ`, so
`ψⱼ(t) = e^{i (k₁ j − E₁ t)} + ½ e^{i (k₂ j − E₂ t)}`, and the evolution is unitary. The state has no
flat storage, so there is no default error norm and the solves pass `ErrorNorm.normwise` (the L2
`rnorm`). -/

/-- The state of the Schrödinger model. -/
abbrev CState := Complex64^[16]

/-- The interleaved real twin: `re, im` per site, component `2 j` and `2 j + 1`. -/
abbrev RState := Float^[32]

/-- The wave numbers `kₘ = 2π m / 16` of the two plane waves, `m = 1, 3`. -/
def kWave (m : Nat) : Float := 2 * 3.141592653589793 * m.toFloat / 16

/-- The energies `Eₘ = 2 − 2 cos kₘ` of the plane waves. -/
def eWave (m : Nat) : Float := 2 - 2 * Float.cos (kWave m)

/-- The wave function at time `t`: `∑ₘ cₘ e^{i (kₘ j − Eₘ t)}`, `c = (1, ½)`, `m = (1, 3)`. -/
def psiExact (t : Float) : CState :=
  Tensor.ofFn fun j : Fin 16 =>
    let θ1 := kWave 1 * j.val.toFloat - eWave 1 * t
    let θ3 := kWave 3 * j.val.toFloat - eWave 3 * t
    (⟨Float.cos θ1 + 0.5 * Float.cos θ3, Float.sin θ1 + 0.5 * Float.sin θ3⟩ : Complex64)

/-- The lattice Laplacian `2 aⱼ − aⱼ₋₁ − aⱼ₊₁` of the real or imaginary parts `a`, periodic. -/
def lap (a : Fin 16 → Float) (j : Fin 16) : Float :=
  2 * a j - a ⟨(j.val + 15) % 16, by omega⟩ - a ⟨(j.val + 1) % 16, by omega⟩

/-- `ψ' = -i H ψ`: `-i (u + i v) = v − i u` with `u + i v = (H ψ)ⱼ`. -/
def fS (_ : Float) (ψ : CState) : CState :=
  Tensor.ofFn fun j : Fin 16 =>
    (⟨lap (fun k => ψ[k].im) j, -lap (fun k => ψ[k].re) j⟩ : Complex64)

/-- The in-place right-hand side: `f t ψ` copied into the buffer by `CopyInto (Complex64^[16])`. -/
def fSi (t : Float) (ψ dst : CState) : CState := CopyInto.copyInto (fS t ψ) dst

/-- The interleaved real form of a state. -/
def interleave (ψ : CState) : RState :=
  Tensor.ofFn fun c : Fin 32 =>
    let z := ψ[(⟨c.val / 2, by omega⟩ : Fin 16)]
    if c.val % 2 == 0 then z.re else z.im

/-- The real twin of `fS`, the same arithmetic on the same numbers. -/
def fR (_ : Float) (u : RState) : RState :=
  Tensor.ofFn fun c : Fin 32 =>
    let j : Fin 16 := ⟨c.val / 2, by omega⟩
    let a := lap (fun k => u[(⟨2 * k.val, by omega⟩ : Fin 32)]) j
    let b := lap (fun k => u[(⟨2 * k.val + 1, by omega⟩ : Fin 32)]) j
    if c.val % 2 == 0 then b else -a

/-- Bitwise equality of two states. -/
def sameC (a b : CState) : Bool :=
  (List.finRange 16).all fun j => a[j].re == b[j].re && a[j].im == b[j].im

/-- The L2 norm of the difference of two states. -/
def distC (a b : CState) : Float :=
  Float.sqrt ((List.finRange 16).foldl
    (fun m j => m + (a[j].re - b[j].re) * (a[j].re - b[j].re) +
      (a[j].im - b[j].im) * (a[j].im - b[j].im)) 0)

/-- The library's L2 norm `rnorm` of a state. -/
def normC (a : CState) : Float := RNorm.rnorm a

/-- The largest distance of the stored states of `r` from the exact solution. -/
def maxExactErrC (r : Result Float CState) : Float :=
  (List.range r.ts.size).foldl (fun m i => max m (distC (r.xs.getD i (psiExact 0)) (psiExact r.ts[i]!))) 0

/-- The largest drift of the norm along the stored states of `r`. -/
def maxDriftC (r : Result Float CState) : Float :=
  (List.range r.ts.size).foldl (fun m i => max m (normC (r.xs.getD i (psiExact 0)) - normC (psiExact 0)).abs) 0

/-- The Schrödinger model. -/
def testSchrodinger : IO Unit := do
  let ψ0 := psiExact 0
  let n0 := normC ψ0
  let cfg : Config Float := { rtol := 1e-8, atol := 1e-10 }
  IO.println s!"schrodinger: ‖ψ0‖ {n0}, E₁ {eWave 1}, E₃ {eWave 3}"
  expect "schrodinger: ‖ψ0‖² = 16 (1 + 1/4) (the plane waves are orthogonal)"
    ((n0 * n0 - 20).abs ≤ 1e-12) s!"{n0}"
  -- the exact solution satisfies the equation: `ψ'(t) = -i H ψ(t)` by a central difference
  let hh := 1e-5
  let dpsi := Tensor.ofFn fun j : Fin 16 =>
    (⟨((psiExact (0.7 + hh))[j].re - (psiExact (0.7 - hh))[j].re) / (2 * hh),
      ((psiExact (0.7 + hh))[j].im - (psiExact (0.7 - hh))[j].im) / (2 * hh)⟩ : Complex64)
  expect "schrodinger: the closed form solves ψ' = -i H ψ" (distC dpsi (fS 0.7 (psiExact 0.7)) ≤ 1e-8)
    s!"{distC dpsi (fS 0.7 (psiExact 0.7))}"
  -- `solve` against the exact solution; the global error of the steps adds up
  let r := solve fS 0 10 ψ0 .dopri5 cfg ErrorNorm.normwise
  expect "schrodinger solve success" (r.status == .success && r.t == 10)
  -- the local error of a step is `atol + rtol ‖ψ‖` in the L2 norm and the steps add up (unitary
  -- evolution: no amplification)
  let bound := 2 * r.steps.toFloat * (cfg.atol + cfg.rtol * n0)
  let e := maxExactErrC r
  IO.println s!"schrodinger solve dopri5: steps {r.steps}, evals {r.evals}, max L2 error vs exact {sci e} (bound {sci bound})"
  expect "schrodinger solve exact" (e ≤ bound) s!"{e} vs {bound}"
  -- norm conservation: `|‖ψ‖ − ‖ψ(0)‖| ≤ ‖ψ − ψ_exact‖`, and the exact norm is constant
  let d := maxDriftC r
  IO.println s!"schrodinger solve dopri5: max norm drift {sci d}"
  expect "schrodinger norm conservation" (d ≤ bound + 1e-13) s!"{d} vs {bound}"
  -- the final-state solvers are `solve`'s `final`, field by field
  let fin := r.final
  let sameFinC (a b : FinalResult Float CState) : Bool :=
    a.t == b.t && sameC a.x b.x && a.status == b.status && a.steps == b.steps && a.evals == b.evals
  expect "schrodinger solveFinal = solve.final" (sameFinC (solveFinal fS 0 10 ψ0 .dopri5 cfg ErrorNorm.normwise) fin)
  expect "schrodinger solveFinalInPlace = solve.final"
    (sameFinC (solveFinalInPlace fSi 0 10 ψ0 .dopri5 cfg ErrorNorm.normwise) fin)
  -- dense output between the nodes: the node error, the derivative error (`‖H‖ ≤ 4`) and the
  -- cubic Hermite remainder `h⁴/384 ‖ψ‖`, `‖ψ‖ ≤ E₃⁴ ‖ψ‖`
  let hmax := (List.range (r.ts.size - 1)).foldl (fun m i => max m (r.ts[i + 1]! - r.ts[i]!).abs) 0
  let hermiteBound := 3 * bound + hmax ^ 4 / 384 * (eWave 3) ^ 4 * n0
  let eEval := (List.range (r.ts.size - 1)).foldl (fun m i =>
    let t := (r.ts[i]! + r.ts[i + 1]!) / 2
    max m (distC (Result.eval r t) (psiExact t))) 0
  IO.println s!"schrodinger Result.eval at the midpoints: max L2 error {sci eEval} (bound {sci hermiteBound})"
  expect "schrodinger Result.eval exact" (eEval ≤ hermiteBound) s!"{eEval} vs {hermiteBound}"
  expect "schrodinger Result.eval at the nodes" ((List.range r.ts.size).all fun i =>
    sameC (Result.eval r r.ts[i]!) (r.xs.getD i (psiExact 0)))
  -- `solveFixed` with `rk4`: observed order 4 when `h` is halved (`ω h ≈ 0.1`)
  let errs := [40, 80, 160].map fun steps =>
    let rf := solveFixed fS 0 4 ψ0 steps .rk4
    (distC rf.x (psiExact 4), (normC rf.x - n0).abs)
  let o1 := Float.log (errs[0]!.1 / errs[1]!.1) / Float.log 2
  let o2 := Float.log (errs[1]!.1 / errs[2]!.1) / Float.log 2
  IO.println s!"schrodinger solveFixed rk4: errors {errs.map (sci ·.1)}, orders {o1}, {o2}, norm drifts {errs.map (sci ·.2)}"
  expect "schrodinger rk4 observed order" (o1 > 3.8 && o1 < 4.3 && o2 > 3.8 && o2 < 4.3) s!"{o1}, {o2}"
  -- the amplification factor of rk4 is `|R(i y)|² = 1 − y⁶/72 + …`, `y = h E₃`; 40 steps of 0.1
  let y := 0.1 * eWave 3
  let driftBound := 2 * 40 * y ^ 6 / 144 * n0
  expect "schrodinger rk4 norm drift (40 steps)" (errs[0]!.2 ≤ driftBound + 1e-13)
    s!"{errs[0]!.2} vs {driftBound}"
  let rf := solveFixed fS 0 4 ψ0 160 .rk4
  expect "schrodinger solveFixedFinal = solveFixed.final"
    (sameFinC (solveFixedFinal fS 0 4 ψ0 160 .rk4) rf.final)
  expect "schrodinger solveFixedFinalInPlace = solveFixed.final"
    (sameFinC (solveFixedFinalInPlace fSi 0 4 ψ0 160 .rk4) rf.final)
  -- the interleaved real twin with `normwise`: the same L2 norm up to rounding
  let u0 := interleave ψ0
  let rr := solve fR 0 10 u0 .dopri5 cfg ErrorNorm.normwise
  let dx := distC r.x (Tensor.ofFn fun j : Fin 16 =>
    (⟨rr.x[(⟨2 * j.val, by omega⟩ : Fin 32)], rr.x[(⟨2 * j.val + 1, by omega⟩ : Fin 32)]⟩ : Complex64))
  IO.println s!"schrodinger real twin: steps {rr.steps} (complex {r.steps}), evals {rr.evals} ({r.evals}), |x - x_twin| {sci dx}"
  -- the attempts and the step sizes agree, the states differ by rounding (measured `9e-15`, not
  -- bitwise): the complex `rnorm` sums `re² + im²` per site, the real one a single sum
  expect "schrodinger twin steps and evals" (rr.steps == r.steps && rr.evals == r.evals)
  expect "schrodinger twin state" (dx ≤ 1e-9) s!"{dx}"

/-- Runs the tests of this module. -/
def run : IO Unit := do
  testProduct
  testNested
  testSchrodinger

end Run

end SciLeanRebornTests.ODEGeneral
