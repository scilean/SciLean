import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# ODE tests

Entry points to test: `ODE.solve`, `ODE.solveFixed`, `ODE.Result.eval`, `ODE.solveUntil`,
`ODE.step`.
References: SciPy `solve_ivp` with `RK45`/`DOP853`, `dense_output` and `events`; the
Lotka–Volterra system of `Examples.lotkaVolterra`; the observed convergence rate of `rk4`.
-/

namespace SciLeanRebornTests.ODE

/-- No tests until the ODE area is implemented. -/
def run : IO Unit := pure ()

end SciLeanRebornTests.ODE
