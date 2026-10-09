module

public import SciLeanReborn.Basic
public import SciLeanReborn.RootFinding
public import SciLeanReborn.Quadrature
public import SciLeanReborn.Interpolation
public import SciLeanReborn.Optimization
public import SciLeanReborn.ODE
public import SciLeanReborn.LinearAlgebra

/-!
# SciLeanReborn (API proposal, 2026-10-06)

Five areas, each with a base file that delegates to `Impl/`, `Spec/` and `Theory/`
(`SciLeanReborn/<Area>.lean` is the public API, bodies and proofs are still `sorry` in places):

| Area | Entry points | Guarantees (at `ℝ`) |
|---|---|---|
| `Roots` | `findZero`/`brent`, `bisection`, `secant`, `newton`, `newtonSystem` | bracket ⇒ root within tolerance; Newton = textbook iterate, quadratic locally |
| `Quad` | `Rule` (`gaussLegendre`, `gaussKronrod`, `clenshawCurtis`, `trapezoid`, `simpson`), `integrate`, `integrateOn` | exactness on polynomials, composite error bounds, converged ⇒ estimate ≤ tol |
| `Interp` | `interp1D`, `Interp1D.uniform`, `eval`/`deriv`/`integral`, `chebyshevNodes`, `Interp2D` | interpolates the data, `h²/8`, `5/384 h⁴`, Chebyshev bound, `= Lagrange.interpolate` |
| `Optim` | `minimize` (`gradientDescent`/`bfgs`/`lbfgs` × line search), `minimizeNewton`, `nelderMead`, `minimize1D`, `goldenSection` | converged ⇒ `‖∇f‖ ≤ gtol`, monotone decrease, GD rate, unimodal 1D guarantee |
| `ODE` | `solve`, `solveFixed`, `Result.eval`, `solveUntil`, `step`, `stepError`, `errorNorm`, and the final-state solvers `solveFinal`, `solveFixedFinal`, `solveUntilFinal` with their in-place variants (all implemented, with their theorems proved, except `solve_tendsto`; memory `O(state)`, tested on a heat equation with 2001 unknowns) | step = Butcher formula, `O(hᵖ)` with Lipschitz `f`, accepted steps pass the error test, dense output interpolates, final-state solvers equal the storing ones |
| `LinearAlgebra` | `LU.factor`/`solve`/`det`, `solveUpperTriangular`, `solveTridiagonal`, `Cholesky.factor`, `QR.factor`/`applyQT`, `lstsq`, `schur`, `svd`, `lstsqMinNorm`, `arnoldi`/`lanczos`, `cg`, `gmres` (skeleton; bodies `sorry` except the LU and tridiagonal delegations) | `P A = L U`, `A x = b` after a successful solve, `A = Q R`, `A = Q T Qᵀ`, `A = U Σ Vᵀ`, Arnoldi relation, CG minimizes the `A`-norm error, GMRES the residual |

Conventions: `SciLeanReborn/Basic.lean`. Usage: `SciLeanReborn/Examples.lean`, which is built
separately (`lake build SciLeanReborn.Examples`); nothing in the library imports it.
-/
