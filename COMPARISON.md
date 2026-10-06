# SciLeanReborn and the others: equivalent functionality

One row per piece of functionality, across SciLeanReborn, [SciPy](https://docs.scipy.org/doc/scipy/reference/),
Julia (the [SciML](https://docs.sciml.ai/) and [JuliaMath](https://github.com/JuliaMath) packages) and the
[GNU Scientific Library](https://www.gnu.org/software/gsl/doc/html/). Where one ecosystem has one
function with a `method` setting and another has several functions, the row lists all of them.
Links go to the reference documentation. The table is also the progress tracker: the *Status*
column is updated by every phase of `ai/notes/scilean_reborn_api_plan.md`, and the *Bench* id
names the benchmark problem in `SciLeanRebornTests/bench/` (see the last section).

Status: ✅ implemented and tested · 🟡 public API in place, body `sorry` · 📐 planned (named in the
plan) · 💭 considered, decision pending · — not planned.

## Root finding

| Functionality | SciLeanReborn | SciPy | Julia | GSL | Status | Bench |
|---|---|---|---|---|---|---|
| Bracketing, Brent–Dekker | `Roots.brent`, `Roots.findZero` | [`optimize.brentq`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.brentq.html), [`brenth`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.brenth.html), [`root_scalar(method='brentq')`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.root_scalar.html) | [Roots.jl](https://juliamath.github.io/Roots.jl/stable/) `find_zero(f, (a, b), Brent())`; [NonlinearSolve.jl](https://docs.sciml.ai/NonlinearSolve/stable/) `IntervalNonlinearProblem` + `Brent()` | [`gsl_root_fsolver_brent`](https://www.gnu.org/software/gsl/doc/html/roots.html) | 🟡 | `roots.brent` |
| Bisection | `Roots.bisection` | [`optimize.bisect`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.bisect.html) | Roots.jl `Bisection()` | `gsl_root_fsolver_bisection` | 🟡 | `roots.bisection` |
| Other bracketing (Ridders, TOMS 748, ITP, false position) | — | [`ridder`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.ridder.html), [`toms748`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.toms748.html) | Roots.jl `Ridders()`, `A42()`, `ITP()`; NonlinearSolve.jl `ITP()`, `Ridder()`, `Falsi()` | `gsl_root_fsolver_falsepos` | — | |
| Secant | `Roots.secant` | [`optimize.newton`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.newton.html) without `fprime` | Roots.jl `Secant()`, `Order1()` | [`gsl_root_fdfsolver_secant`](https://www.gnu.org/software/gsl/doc/html/roots.html) | 🟡 | `roots.secant` |
| Newton (scalar) | `Roots.newton` (value and derivative together) | `optimize.newton(fprime=)` | Roots.jl `Newton()` | `gsl_root_fdfsolver_newton`, `steffenson` | 🟡 | `roots.newton` |
| Halley, higher order | — | `optimize.newton(fprime2=)` | Roots.jl `Halley()`, `Order2()`… | — | — | |
| Square systems, Newton with dense Jacobian | `Roots.newtonSystem` | [`optimize.fsolve`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.fsolve.html), [`optimize.root`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.root.html) (`hybr`, `lm`) | NonlinearSolve.jl `NewtonRaphson()`, `TrustRegion()` | [`gsl_multiroot_fdfsolver_newton`](https://www.gnu.org/software/gsl/doc/html/multiroots.html), `gnewton`, `hybridsj` | 🟡 | `roots.system` |
| Systems without Jacobian (Broyden, finite differences) | — | `optimize.root(method='broyden1')`, `fsolve` (FD) | NonlinearSolve.jl `Broyden()`, `Klement()`; FD via AD | `gsl_multiroot_fsolver_hybrids`, `broyden` | 💭 | |
| Matrix-free / large systems (Newton–Krylov) | — | `optimize.root(method='krylov')` | NonlinearSolve.jl with `KrylovJL_GMRES` | — | — | |

## Quadrature

| Functionality | SciLeanReborn | SciPy | Julia | GSL | Status | Bench |
|---|---|---|---|---|---|---|
| Adaptive 1D, finite interval (Gauss–Kronrod) | `Quad.integrate` | [`integrate.quad`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.quad.html) (QUADPACK `qags`) | [QuadGK.jl](https://juliamath.github.io/QuadGK.jl/stable/) `quadgk`; [Integrals.jl](https://docs.sciml.ai/Integrals/stable/) `QuadGKJL()` | [`gsl_integration_qag`](https://www.gnu.org/software/gsl/doc/html/integration.html), `qags`, `cquad` | 🟡 | `quad.adaptive` |
| Infinite and half-infinite intervals | `Quad.integrateOn` | `integrate.quad` with `inf` limits (`qagi`) | `quadgk(f, -Inf, Inf)` | `gsl_integration_qagi`, `qagiu`, `qagil` | 🟡 | `quad.infinite` |
| Vector-valued integrands | `Quad.integrate` with `ValueSpace Y` | [`integrate.quad_vec`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.quad_vec.html) | `quadgk` on any normed type | — | 🟡 | `quad.vector` |
| Gauss–Legendre nodes and weights | `Quad.Rule.gaussLegendre` | [`integrate.fixed_quad`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.fixed_quad.html), [`special.roots_legendre`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.special.roots_legendre.html) | [FastGaussQuadrature.jl](https://juliaapproximation.github.io/FastGaussQuadrature.jl/stable/) `gausslegendre(n)` | `gsl_integration_glfixed_table_alloc`, `gsl_integration_fixed_legendre` | 🟡 | `quad.gauss` |
| Gauss–Kronrod pairs | `Quad.Rule.gaussKronrod` | (internal to `quad`) | `QuadGK.kronrod(n)` | (internal to `qag`) | 🟡 | |
| Clenshaw–Curtis | `Quad.Rule.clenshawCurtis` | — | — ([FastChebInterp.jl](https://github.com/JuliaMath/FastChebInterp.jl) for Chebyshev) | — (`gsl_integration_fixed_chebyshev` is Gauss–Chebyshev) | 🟡 | |
| Composite Newton–Cotes on samples or functions | `Rule.trapezoid.composite`, `Rule.simpson.composite` | [`integrate.trapezoid`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.trapezoid.html), [`simpson`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.simpson.html), [`romb`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.romb.html) | [NumericalIntegration.jl](https://github.com/JuliaMath/NumericalIntegration.jl), [Trapz.jl](https://github.com/francescoalemanno/Trapz.jl); Integrals.jl `TrapezoidalRule()`, `SimpsonsRule()` | — | 🟡 | `quad.composite` |
| Weighted rules (Jacobi, Laguerre, Hermite, Chebyshev) | 💭 `Rule` with a weight function | [`special.roots_jacobi`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.special.roots_jacobi.html), `roots_laguerre`, `roots_hermite` | FastGaussQuadrature.jl `gaussjacobi`, `gausslaguerre`, `gausshermite`, `gausslobatto`, `gaussradau` | `gsl_integration_fixed_alloc` (`jacobi`, `laguerre`, `hermite`, `exponential`, `rational`, `gegenbauer`) | 💭 | |
| Endpoint singularities, weight functions | 💭 tanh-sinh, weighted rules | `quad(weight='alg'/'cauchy'/'cos'/'sin')` (`qaws`, `qawc`, `qawo`), [`integrate.tanhsinh`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.tanhsinh.html) | `quadgk` (adaptive handles integrable endpoint singularities); DoubleExponentialFormulas.jl | `gsl_integration_qaws`, `qawc`, `qawo`, `qawf` | 💭 | `quad.singular` |
| Multi-dimensional: boxes | 💭 product rules + `Domain` | [`integrate.dblquad`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.dblquad.html), `tplquad`, `nquad`, [`cubature`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.cubature.html) | [HCubature.jl](https://github.com/JuliaMath/HCubature.jl) `hcubature`, [Cubature.jl](https://github.com/JuliaMath/Cubature.jl); Integrals.jl `HCubatureJL()`, `CubatureJLh()` | — (Monte Carlo only: [`gsl_monte_vegas`](https://www.gnu.org/software/gsl/doc/html/montecarlo.html), `miser`, `plain`) | 💭 | `quad.box` |
| Multi-dimensional: simplices, balls, general domains | 💭 `Domain` maps (Duffy, polar) | — (`nquad` with variable limits) | HCubature on a mapped domain; MeshIntegrals.jl | — | 💭 | |
| Monte Carlo / quasi-Monte Carlo | — | [`integrate.qmc_quad`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.qmc_quad.html) | MonteCarloIntegration.jl; Integrals.jl `VEGAS()` | `gsl_monte_*` | — | |

## Interpolation

| Functionality | SciLeanReborn | SciPy | Julia | GSL | Status | Bench |
|---|---|---|---|---|---|---|
| Nearest, piecewise linear, 1D | `Interp.interp1D .nearest / .linear` | [`numpy.interp`](https://numpy.org/doc/stable/reference/generated/numpy.interp.html), [`interpolate.interp1d`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.interp1d.html) (legacy) | [Interpolations.jl](https://juliamath.github.io/Interpolations.jl/stable/) `linear_interpolation`; [DataInterpolations.jl](https://docs.sciml.ai/DataInterpolations/stable/) `LinearInterpolation` | [`gsl_interp_linear`](https://www.gnu.org/software/gsl/doc/html/interp.html) via `gsl_spline` | 🟡 | `interp.linear` |
| Cubic spline with boundary conditions | `Interp.interp1D (.cubicSpline bc)`: not-a-knot, natural, clamped, periodic | [`interpolate.CubicSpline`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.CubicSpline.html) (`bc_type`) | Interpolations.jl `cubic_spline_interpolation` (uniform grids); DataInterpolations.jl `CubicSpline` | `gsl_interp_cspline`, `cspline_periodic` | 🟡 | `interp.spline` |
| Shape-preserving cubics (Akima, PCHIP, Steffen) | 📐 later `Method` constructors | [`Akima1DInterpolator`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.Akima1DInterpolator.html), [`PchipInterpolator`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.PchipInterpolator.html) | DataInterpolations.jl `AkimaInterpolation`, `QuadraticSpline` | `gsl_interp_akima`, `akima_periodic`, `steffen` | 📐 | |
| Cubic Hermite from values and slopes | 📐 | [`CubicHermiteSpline`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.CubicHermiteSpline.html) | DataInterpolations.jl `CubicHermiteSpline` | — | 📐 | |
| Polynomial interpolation (barycentric), Chebyshev nodes | `Interp.interp1D .lagrange`, `Interp.chebyshevNodes` | [`BarycentricInterpolator`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.BarycentricInterpolator.html), [`KroghInterpolator`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.KroghInterpolator.html) | FastChebInterp.jl `chebinterp`; Polynomials.jl `fit` | `gsl_interp_polynomial` | 🟡 | `interp.lagrange` |
| Derivative and integral of an interpolant | `Interp1D.deriv`, `Interp1D.integral` | `CubicSpline.derivative()`, `.antiderivative()`, `.integrate()` | Interpolations.jl `gradient`; DataInterpolations.jl `derivative`, `integral` | `gsl_spline_eval_deriv`, `eval_integ` | 🟡 | |
| B-splines of any degree, knot vectors, fitting | 💭 fit/eval split, `BSpline` object | [`BSpline`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.BSpline.html), [`make_interp_spline`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.make_interp_spline.html), [`make_lsq_spline`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.make_lsq_spline.html), `splrep`/`splev` | [BSplineKit.jl](https://jipolanco.github.io/BSplineKit.jl/stable/); Interpolations.jl `BSpline(Cubic(...))` | [`gsl_bspline_*`](https://www.gnu.org/software/gsl/doc/html/bspline.html) | 💭 | |
| Smoothing splines | — | [`make_smoothing_spline`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.make_smoothing_spline.html), `UnivariateSpline` | BSplineKit.jl `fit`; SmoothingSplines.jl | `gsl_bspline` + `gsl_multifit_linear` | — | |
| Rectangular 2D grid | `Interp.Interp2D` (tensor product) | [`RegularGridInterpolator`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.RegularGridInterpolator.html), [`RectBivariateSpline`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.RectBivariateSpline.html), `interpn` | Interpolations.jl `linear_interpolation((xs, ys), A)`, `interpolate(A, BSpline(Cubic(...)))` | `gsl_interp2d_bilinear`, `bicubic` | 🟡 | `interp.grid2d` |
| nd grids (uniform and rectilinear) | 💭 recursion on product indices | `RegularGridInterpolator`, `interpn` | Interpolations.jl on nd arrays | — | 💭 | `interp.gridnd` |
| Scattered data (RBF, Delaunay) | — | [`RBFInterpolator`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.RBFInterpolator.html), [`griddata`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.interpolate.griddata.html), `LinearNDInterpolator` | [ScatteredInterpolation.jl](https://github.com/eljungsk/ScatteredInterpolation.jl) | — | — | |

## Optimization

| Functionality | SciLeanReborn | SciPy | Julia | GSL | Status | Bench |
|---|---|---|---|---|---|---|
| One variable on an interval (Brent, golden section) | `Optim.minimize1D`, `Optim.goldenSection` | [`optimize.minimize_scalar`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.minimize_scalar.html) (`bounded`, `brent`, `golden`) | [Optim.jl](https://julianlsolvers.github.io/Optim.jl/stable/) `optimize(f, a, b, Brent())`, `GoldenSection()` | [`gsl_min_fminimizer_brent`](https://www.gnu.org/software/gsl/doc/html/min.html), `goldensection`, `quad_golden` | 🟡 | `optim.1d` |
| Derivative-free, several variables | `Optim.nelderMead` | [`optimize.minimize`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.minimize.html) (`Nelder-Mead`, `Powell`) | Optim.jl `NelderMead()`, `ParticleSwarm()`, `SimulatedAnnealing()` | [`gsl_multimin_fminimizer_nmsimplex2`](https://www.gnu.org/software/gsl/doc/html/multimin.html), `nmsimplex2rand` | 🟡 | `optim.neldermead` |
| Gradient descent | `Optim.minimize (.gradientDescent ls)` | — | Optim.jl `GradientDescent()` | `gsl_multimin_fdfminimizer_steepest_descent` | 🟡 | `optim.gd` |
| Nonlinear conjugate gradient | 📐 | `minimize(method='CG')` | Optim.jl `ConjugateGradient()` | `conjugate_fr`, `conjugate_pr` | 📐 | `optim.cg` |
| BFGS (dense) | `Optim.minimize (.bfgs ls)` | `minimize(method='BFGS')` | Optim.jl `BFGS()` | `vector_bfgs2` | 🟡 | `optim.bfgs` |
| L-BFGS | `Optim.minimize (.lbfgs m ls)` | `minimize(method='L-BFGS-B')` (unbounded use) | Optim.jl `LBFGS()` | — | 🟡 | `optim.lbfgs` |
| Newton with explicit Hessian | `Optim.minimizeNewton` | `minimize(method='trust-exact')`, `'dogleg'`, `'trust-ncg'` | Optim.jl `Newton()`, `NewtonTrustRegion()` | — | 🟡 | `optim.newton` |
| Newton with Hessian-vector products (Newton–CG) | 💭 `minimizeNewtonCG` | `minimize(method='Newton-CG', hessp=)` | Optim.jl `KrylovTrustRegion()` | — | 💭 | |
| Line searches | `Optim.LineSearch.fixed / .backtracking / .strongWolfe` | [`optimize.line_search`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.line_search.html) (strong Wolfe) | [LineSearches.jl](https://julianlsolvers.github.io/LineSearches.jl/stable/) `Static()`, `BackTracking()`, `StrongWolfe()`, `HagerZhang()`, `MoreThuente()` | (internal) | 🟡 | |
| Nonlinear least squares (Gauss–Newton, LM, trust region) | 💭 | [`optimize.least_squares`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.least_squares.html) (`trf`, `dogbox`, `lm`), [`curve_fit`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.curve_fit.html) | [LsqFit.jl](https://github.com/JuliaNLSolvers/LsqFit.jl) `curve_fit`; [NonlinearSolve.jl](https://docs.sciml.ai/NonlinearSolve/stable/solvers/nonlinear_least_squares_solvers/) `LevenbergMarquardt()`, `TrustRegion()` | [`gsl_multifit_nlinear`](https://www.gnu.org/software/gsl/doc/html/nls.html) (`lm`, `lmaccel`, `dogleg`, `ddogleg`, `subspace2D`) | 💭 | `optim.lsq` |
| Bounds and constraints | — | `'L-BFGS-B'`, `'SLSQP'`, `'trust-constr'`, `'COBYLA'`, [`milp`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.milp.html), `linprog` | Optim.jl `Fminbox`, `IPNewton`; [Optimization.jl](https://docs.sciml.ai/Optimization/stable/) (NLopt, Ipopt, …) | — | — | |
| Stochastic first-order steppers (SGD, Adam, …) | 💭 stepper family, elementwise class on `X` | — | [Optimisers.jl](https://fluxml.ai/Optimisers.jl/stable/) `Adam()`, `Descent()`, `Momentum()` | — | 💭 | |
| Proximal and splitting methods (proximal gradient, FISTA, ADMM) | 💭 composite family with prox oracles | — | [ProximalAlgorithms.jl](https://github.com/JuliaFirstOrder/ProximalAlgorithms.jl), [ProximalOperators.jl](https://github.com/JuliaFirstOrder/ProximalOperators.jl) | — | 💭 | |

## ODE initial value problems (area planned, API not written)

| Functionality | SciLeanReborn | SciPy | Julia | GSL | Status | Bench |
|---|---|---|---|---|---|---|
| Explicit adaptive Runge–Kutta | 📐 `ODE.solve` (`dopri5`, `tsit5`) | [`integrate.solve_ivp`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.solve_ivp.html) (`RK45`, `RK23`, `DOP853`) | [OrdinaryDiffEq.jl](https://docs.sciml.ai/DiffEqDocs/stable/) `Tsit5()`, `DP5()`, `Vern7()` | [`gsl_odeiv2_step_rkf45`](https://www.gnu.org/software/gsl/doc/html/ode-initval.html), `rkck`, `rk8pd` with `gsl_odeiv2_driver` | 📐 | `ode.explicit` |
| Fixed-step methods | 📐 `ODE.solveFixed` (`rk4`) | — | OrdinaryDiffEq.jl `RK4()` with `adaptive=false` | `gsl_odeiv2_step_rk4` | 📐 | |
| Stiff and implicit | — (later) | `solve_ivp` (`BDF`, `Radau`, `LSODA`) | `Rodas5()`, `QNDF()`, `KenCarp4()`, `FBDF()` | `rk1imp`, `rk2imp`, `rk4imp`, `bsimp`, `msadams`, `msbdf` | — | |
| Dense output | 📐 `Result.eval` | `solve_ivp(dense_output=True)` | `sol(t)` | — | 📐 | |
| Events | 📐 `ODE.solveUntil` | `solve_ivp(events=)` | `ContinuousCallback` | — | 📐 | |
| Sensitivities / adjoints | — | — | SciMLSensitivity.jl | — | — | |

## Linear algebra (support for the areas above)

| Functionality | SciLeanReborn | SciPy | Julia | GSL | Status | Bench |
|---|---|---|---|---|---|---|
| Dense LU, solve | 📐 `LinearAlgebra/Impl/LU` | [`linalg.lu_factor`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.linalg.lu_factor.html), `lu_solve`, `solve` | `LinearAlgebra.lu`, `\`; [LinearSolve.jl](https://docs.sciml.ai/LinearSolve/stable/) | `gsl_linalg_LU_decomp`, `LU_solve` | 📐 | `linalg.lu` |
| Tridiagonal solve | 📐 `LinearAlgebra/Impl/Tridiagonal` | [`linalg.solve_banded`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.linalg.solve_banded.html) | `Tridiagonal` `\` | `gsl_linalg_solve_tridiag`, `solve_symm_tridiag` | 📐 | |

## Benchmarks

Every row with a *Bench* id has one benchmark problem, defined once and run in all four
ecosystems on the same machine with the same tolerances, so the numbers are comparable:

- `SciLeanRebornTests/bench/problems/<id>.json`: the problem (function by name from a fixed
  catalogue, domain or starting point, tolerances, output to check) and the accepted reference
  value with its tolerance.
- Runners: `SciLeanRebornTests/Bench.lean` (`lake exe scileanbench`), `bench/run_scipy.py`,
  `bench/run_julia.jl`, `bench/run_gsl.c`. Each prints one JSON line per problem: id, median
  and minimum wall time over `N` repetitions after warm-up, number of function evaluations,
  achieved error against the reference.
- `bench/results.md`: the generated table, one row per id, columns SciLeanReborn / SciPy /
  Julia / GSL, each cell `time (evals)`, with the machine, versions and date in the header.
  Regenerated by `bench/report.py` from the JSON lines; committed with each phase.

Rules: the integrand or objective is the same closed-form function in every language; Python
and Julia overhead is part of the measurement (it is what a user experiences); Julia is timed
after a warm-up call; GSL is compiled with `-O2`; Lean is the compiled executable. Accuracy is
reported next to time, never time alone. Float accuracy here is *measured*; the theorems in the
base files are at `ℝ`.

Initial scope (plan phases 1–4): the problem files, the Lean runner and the SciPy runner, since
the SciPy reference script already exists. The Julia and GSL runners and `results.md` with all
four columns come after the four areas are implemented. Until then the *Bench* id only names
the problem.

## Updating this table

- A phase of the plan that implements a row sets its status to ✅ and adds the benchmark problem.
- A new entry point gets a row (or extends one) in the same commit that adds it to a base file.
- Keep the links to reference documentation, not to tutorials; one line per row; no prose.
