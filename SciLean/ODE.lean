module

public import SciLean.Basic
public import SciLean.ODE.Types
public import SciLean.ODE.ErrorNorm
public import SciLean.ODE.Basic
public import SciLean.ODE.Spec
public import SciLean.ODE.Implicit
public import SciLean.ODE.ImplicitAdapters
public import SciLean.ODE.ImplicitMethodsSpec
public import SciLean.ODE.ImplicitSpec

/-!
# ODE

Solves initial value problems: finds the solution of $x'(t) = f(t, x(t))$, $x(t_0) = x_0$ from `t0`
to `t1`. With `t1 < t0` it integrates backwards. Choose a function by what you need:

| You need | Use |
|---|---|
| Error-controlled solution, with all accepted points (start here) | `SciLean.ODE.solve` |
| Equal steps, without error control | `SciLean.ODE.solveFixed` |
| To stop when a condition is met | `SciLean.ODE.solveUntil` |
| The solution between the accepted points | `SciLean.ODE.Result.eval` |
| Only the final state, in constant memory | `SciLean.ODE.solveFinal`, `SciLean.ODE.solveFixedFinal`, `SciLean.ODE.solveUntilFinal` |
| The same, without allocating in each step | `SciLean.ODE.solveFinalInPlace`, `SciLean.ODE.solveFixedFinalInPlace`, `SciLean.ODE.solveUntilFinalInPlace` |
| One step, its error estimate, the acceptance test | `SciLean.ODE.step`, `SciLean.ODE.stepError`, `SciLean.ODE.errorNorm` |

The state can be `R^[I]`, a product, `R^[I, J]`, or `Complex64^[I]` over `Float`: any `X` with
`[AddGroupOps X] [SMul R X] [Axpy R X]`. The final-state and in-place solvers also need
`[CopyInto X]`, and the fixed-step solvers `[RNorm X R]`.
`Complex64^[I]` has no default error norm, so pass
`errNorm := ErrorNorm.normwise`; see `SciLean.ODE.ErrorNorm`.

Every solver returns a `SciLean.ODE.Result` or `SciLean.ODE.FinalResult`. Check its `status`
(`SciLean.ODE.Status`) before using the state. The method and the tolerances are chosen with
`SciLean.ODE.Method` and `SciLean.ODE.Config`.

```lean
-- The harmonic oscillator x₀' = x₁, x₁' = -x₀ from 0 to π.
let r := ODE.solve
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 3.141592653589793 ⊞[1.0, 0.0]
  .dopri5 { rtol := 1e-8, atol := 1e-10 }
-- r.status is .success and r.x is close to (-1, 0).
-- r.eval 1.5 is the state at t = 1.5.
```

The methods here are explicit, so on a stiff problem they stay stable only with very small steps.
The implicit solvers meant for stiff problems, with an invertible mass operator, are
`SciLean.ODE.solveImplicit` and its relatives in `SciLean.ODE.Implicit`; they are not implemented
yet. Differential-algebraic equations (a singular mass operator) are not covered.

For what each function guarantees, see `SciLean.ODE.Spec`, and for the implicit methods
`SciLean.ODE.ImplicitSpec` and `SciLean.ODE.ImplicitMethodsSpec`.
-/
