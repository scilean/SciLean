import SciLeanReborn
import SciLeanRebornTests.Check

/-!
# Explicit ODE on a general state `X` (generalization plan, Phase 4)

Compile-time checks of the default error norm `ErrorNorm.Default.norm`: it is `ErrorNorm.wrms` for
a state with flat storage (`Float^[I]`, products, nested tensors) and `ErrorNorm.normwise`
otherwise (`Complex64^[I]`, which has an `RNorm` but no `HasFlatRepr`). The run-time values of both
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
example : (ErrorNorm.Default.norm : ErrorNorm Float (Complex64^[I])) = ErrorNorm.normwise := by
  with_reducible_and_instances rfl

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
(default `ErrorNorm.Default`: `wrms` at `Float^[n]`, the product and `Float^[I, J]`, `normwise` at
`Complex64^[I]`). These are the call shapes of the generalization skeleton, which has no `ODE`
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
storage, so the default error norm is `normwise`. -/

example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  solve (fun _ ψ => (⟨0, -1⟩ : Complex64) • H ψ) 0 1 ψ0 .dopri5 { rtol := 1e-8, atol := 1e-10 }
example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    FinalResult Float (Complex64^[I]) :=
  solveFinalInPlace (fun _ ψ dst => CopyInto.copyInto ((⟨0, -1⟩ : Complex64) • H ψ) dst) 0 1 ψ0
example (ψ ψ' e : Complex64^[I]) : Float := errorNorm {} ψ ψ' e

/-! #### `ℝ^[I]` -/

noncomputable example (f : ℝ → ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  solve f 0 1 x0

end SciLeanRebornTests.ODEGeneral
