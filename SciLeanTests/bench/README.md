# Benchmarks

One or more problems per `comparison.json` row with `"bench": true` (see the Benchmarks section of
`COMPARISON.md`), defined once and run by every runner on the same machine with the same
tolerances. Accuracy is reported next to time.

* `problems/<id>.json`: the problem; a phase that implements a row adds its file. A row may have
  several problem files, `<row id>.json` and `<row id>.<problem>.json` (e.g. `ode.explicit.json`,
  `ode.explicit.vdp.json`); the `id` of a problem and of its output line is the file stem.
* `../Bench.lean`: the Lean runner, `lake exe scileanbench [DIR]`.
* `run_scipy.py`: the SciPy runner, `python3 run_scipy.py [DIR]`.

`DIR` defaults to `SciLeanTests/bench/problems`. Each runner reads every `*.json` in `DIR`,
sorted by file name, and prints one JSON line per problem. With no problem files it prints nothing
and exits 0.

## Problem file

One file `<id>.json` per problem, `<id>` the benchmark row id (e.g. `roots.brent.json`) or, for a
row with more than one problem, the row id and a problem name (`ode.explicit.vdp.json`):

| field | meaning |
| --- | --- |
| `id` | the file stem: the row id in `comparison.json`, e.g. `"roots.brent"`, or the row id followed by `.<problem>` for an additional problem of the row, e.g. `"ode.explicit.vdp"` |
| `entry` | the SciLean entry point, e.g. `"Roots.brent"` |
| `function` | a name from the fixed closed-form catalogue shared by all runners, e.g. `"cos_minus_x"` |
| `args` | object: bracket, starting point, interval, … (`{"a": 0, "b": 1}`) |
| `config` | object of tolerances (`{"xtol": 1e-12, "rtol": 1e-12}`) |
| `output` | the result field compared with `reference`, e.g. `"x"` or `"value"` |
| `reference` | the accepted value: a number or an array of numbers |
| `tol` | the tolerance of the comparison with `reference` |
| `repetitions` | number of timed calls (after one warm-up call) |

All fields are required. The catalogue of functions is defined in each runner (the same function
in every language); a problem whose `entry`/`function` pair is not in a runner's catalogue is
`unsupported` there.

## Output line

```
{"id": "roots.brent", "runner": "scilean", "status": "ok", "median_s": 1.2e-6, "min_s": 1.1e-6,
 "evals": 9, "error": 3.1e-13, "repetitions": 20}
```

(one line per problem). `runner` is `scilean` or `scipy`. `status`:

* `ok`: ran; `median_s` and `min_s` are wall times in seconds of one call over `repetitions` timed
  calls after a warm-up call, `evals` the number of function evaluations, `error` the achieved
  error of `output` against `reference`.
* `unsupported`: the `entry`/`function` pair is not in this runner's catalogue; the measurements
  are `null`.
* `error`: the problem file is malformed or the run failed; the measurements are `null` and an
  extra `message` field says why (`repetitions` is `null` if the file could not be read).

## Catalogue

The functions are closed-form and the same in every runner. A problem is run by the runner whose
catalogue has its `(entry, function)` pair.

| id | entry | function | args | Lean | SciPy |
| --- | --- | --- | --- | --- | --- |
| `roots.bisection` | `Roots.bisection` | `cos_minus_x` | `a`, `b` | `Roots.bisection` | `optimize.bisect` |
| `roots.brent` | `Roots.brent` | `cos_minus_x` | `a`, `b` | `Roots.brent` | `optimize.brentq` |
| `roots.secant` | `Roots.secant` | `cos_minus_x` | `x0`, `x1` | `Roots.secant` | `optimize.newton` (no `fprime`, with `x1`) |
| `roots.newton` | `Roots.newton` | `cos_minus_x` | `x0` | `Roots.newton` with `fdf` | `optimize.newton` with `fprime` |
| `roots.system` | `Roots.newtonSystem` | `circle_line` | `x0` (array) | `Roots.newtonSystem` with `fjac` | `optimize.fsolve` with `fprime` |
| `quad.adaptive` | `Quad.integrate` | `exp_neg_sq` | `a`, `b` | `Quad.integrate` | `integrate.quad` |
| `quad.infinite` | `Quad.integrateOn` | `exp_neg_sq` | `domain` (`"univ"`) | `Quad.integrateOn` with `.univ` | `integrate.quad` with `-inf, inf` |
| `quad.vector` | `Quad.integrate` | `moments` | `a`, `b` | `Quad.integrate` at `Float^[2]` | `integrate.quad_vec` |
| `quad.gauss` | `Quad.Rule.gaussLegendre` | `exp` | `n` (20), `a`, `b`, `delta` | `Quad.Rule.gaussLegendre 20 delta`, built and applied | `special.roots_legendre(20)`, applied |
| `quad.composite` | `Quad.Rule.composite` | `exp` | `a`, `b`, `m` | `Rule.trapezoid` and `Rule.simpson` `.composite m` | `integrate.trapezoid` (`m + 1` points), `integrate.simpson` (`2m + 1` points) |
| `optim.1d` | `Optim.minimize1D` | `quad_plus_sin` | `a`, `b` | `Optim.minimize1D` | `optimize.minimize_scalar(method='bounded')` |
| `optim.neldermead` | `Optim.nelderMead` | `rosenbrock` | `x0` (array), `step` | `Optim.nelderMead` | `optimize.minimize(method='Nelder-Mead')` with the same initial simplex |
| `optim.gd` | `Optim.minimize.gradientDescent` | `quadratic` | `x0` (array) | `Optim.minimize (.gradientDescent .backtracking)` | none (`unsupported`) |
| `optim.bfgs` | `Optim.minimizeBFGS` | `rosenbrock` | `x0` (array) | `Optim.minimizeBFGS .strongWolfe` | `optimize.minimize(method='BFGS')` with `jac` |
| `optim.lbfgs` | `Optim.minimize.lbfgs` | `rosenbrock` | `x0` (array), `memory` | `Optim.minimize (.lbfgs memory .strongWolfe)` | `optimize.minimize(method='L-BFGS-B')` with `jac`, `maxcor = memory` |
| `optim.lbfgs.large` | `Optim.minimize.lbfgs` | `rosenbrock_chain` | `n` (200), `memory` (10); `config.gtol`, `config.maxIter` | `Optim.minimize (.lbfgs memory .strongWolfe)` at `Float^[n]`, `n` a runtime value | `optimize.minimize(method='L-BFGS-B')` with `rosen`, `rosen_der`, `maxcor = memory` |
| `optim.newton` | `Optim.minimizeNewton` | `rosenbrock` | `x0` (array) | `Optim.minimizeNewton` with the exact Hessian, `.backtracking` | `optimize.minimize(method='Newton-CG')` with `jac` and `hess` |
| `ode.explicit` | `ODE.solve` | `lotka_volterra` | `t0`, `t1`, `x0` (array), `method` (`"dopri5"`) | `ODE.solve … .dopri5` | `integrate.solve_ivp(method='RK45')` |
| `ode.explicit.vdp` | `ODE.solve` | `van_der_pol` | `t0`, `t1`, `x0` (array), `method` | `ODE.solve … .dopri5` | `integrate.solve_ivp(method='RK45')` |
| `ode.explicit.decay` | `ODE.solve` | `decay` | `t0`, `t1`, `x0` (array), `method` | `ODE.solve … .dopri5` | `integrate.solve_ivp(method='RK45')` |
| `ode.explicit.heat` | `ODE.solveFinalInPlace` | `heat1d` | `n` (odd), `t0`, `t1`, `method` | `ODE.solveFinalInPlace (heat1dRhs n) … .dopri5` | `integrate.solve_ivp(method='RK45')`, vectorized right-hand side |
| `diff.finite` | `FinDiff.Derivatives.gradient` | `rosenbrock_chain` | `n` (100), `stencil` (`"forward1"`), `step` | `Derivatives.gradient … Stencil.forward1 (some step)` | `optimize.approx_fprime(x0, f, step)` |
| `diff.finite.jacobian` | `FinDiff.Derivatives.jacobian` | `broyden_tridiagonal` | `n` (50), `stencil` (`"forward1"`), `step` | `Derivatives.jacobian … Stencil.forward1 (some step)` | `optimize.approx_fprime(x0, F, step)` (vector function: the Jacobian) |
| `pde.operators` | `FinDiff.laplacian2D` | `sin_sin_grid` | `n` (512) | `laplacian2D (.dirichlet 0 0)`, pure | the 5-point Laplacian by NumPy slicing on the zero-padded array |
| `pde.operators.poisson2d` | `Examples.poisson2D` | `sin_sin` | `n` (128); `config.rtol` | `Examples.poisson2D` (`cgInPlace` with `laplacian2DInPlace`, `b = f`) | `sparse.linalg.cg` on the CSR matrix `kron(I, T) + kron(T, I)` |
| `pde.operators.cg2d` | `LinearAlgebra.cgInPlace` | `laplacian2d` | `n` (128); `config.rtol` | `cgInPlace` with `laplacian2DInPlace`, `b = 1` | `sparse.linalg.cg` on the same matrix, `b = 1` |
| `pde.weno` | `FinDiff.reconstruct` | `sin_cells_periodic` | `n` (100000) | `reconstruct .weno5 .periodic`, pure | vectorized WENO5-JS, `np.roll` windows |
| `pde.conservation` | `FinDiff.rhsInPlace` | `burgers_sin_periodic` | `n` (10000), `t1` (1), `cfl` (0.5) | `ODE.solveFixedFinalInPlace` with `rhsInPlace law .weno .periodic` and `.custom sspRK3 3` | vectorized WENO5-JS rhs on `np.roll` windows, SSP-RK3 in Shu–Osher form |
| `pde.compact` | `FinDiff.Compact.applyPeriodic` | `sin_periodic` | `n` (100000) | `Compact.applyPeriodic Compact.first6`, pure | the right side by `np.roll`, the cyclic system by `solve_banded` with the Sherman–Morrison correction (two banded solves) |
| `examples.schrodinger` | `Examples.Schrodinger.groundState` | `demo_potential` | `n` (100000), `iterations` (100) | `groundState` of `SciLeanExamples/Schrodinger.lean` | inverse iteration on `solve_banded` with the Sherman–Morrison correction |

* `cos_minus_x`: `f x = cos x - x`, `f' x = -sin x - 1`, root `0.7390851332151607`.
* `circle_line`: `F (x, y) = (x² + y² - 1, x - y)`, `DF = [[2x, 2y], [1, -1]]`, root
  `(1/√2, 1/√2)`; the error of a system is the max-norm of `x - reference`.
* Tolerances: `xtol`, `rtol` (and `ftol` if present) of `config` go to `Roots.Config`; SciPy gets
  `xtol`/`rtol` (`newton`: `tol := xtol`; `fsolve` has only a relative `xtol`, taken from `rtol`).
* `evals` is what each library counts: the Lean runner reports `Result.evals` (calls of `f`, of the
  combined `fdf` or of `fjac`); SciPy reports `function_calls` (`newton` with `fprime` counts `f`
  and `fprime` separately) or `nfev + njev` (`fsolve`), so the counts are not directly comparable
  for Newton and the system.

| `interp.linear` | `Interp.interp1D.linear` | `sin_uniform` | `n` (100), `a`, `b`, `x` | `interp1D .linear` | `numpy.interp` |
| `interp.spline` | `Interp.interp1D.cubicSpline` | `sin_uniform` | `n`, `a`, `b`, `x` | `interp1D (.cubicSpline .notAKnot)` | `CubicSpline` |
| `interp.lagrange` | `Interp.interp1D.lagrange` | `sin_chebyshev` | `n` (20), `a`, `b`, `x` | `interp1D .lagrange` at `chebyshevNodes` | `BarycentricInterpolator` |
| `interp.grid2d` | `Interp.Interp2D.eval` | `sin_sin_grid` | `n`, `m` (20), `a`, `b`, `x`, `y` | `Interp2D.eval` with `.linear` | `RegularGridInterpolator('linear')` |
| `linalg.lu` | `LinearAlgebra.LU.factor` | `diag_dominant` | `n` (100), `diag` (20) | `LU.factor` then `LU.solve` | `linalg.lu_factor` then `lu_solve` |
| `linalg.qr` | `LinearAlgebra.lstsq` | `diag_dominant_tall` | `m` (200), `n` (50), `diag` (10) | `lstsq` (Householder QR, `Qᵀ b`, back substitution) | `linalg.qr(mode='economic')` then `solve_triangular` |
| `linalg.eigen` | `LinearAlgebra.schur` | `dense_nonsymmetric` | `n` (100); `config.tol` | `schur` (Hessenberg, Francis QR, `Q`) then `Schur.eigenvalues` | `linalg.schur(output='real')` then the blocks of `T` |
| `linalg.svd` | `LinearAlgebra.svd` | `dense_rect` | `m` (100), `n` (50); `config.tol` | `svd` (one-sided Jacobi, `U`, `σ`, `V`) | `linalg.svd(full_matrices=False)` |
| `linalg.eigen-iterative` | `LinearAlgebra.lanczosCoeffs` | `laplacian1d` | `n` (2000), `k` (60); `config.tol` | `lanczosCoeffs` then `LanczosCoeffs.ritzValues` | the same `k`-step recurrence (NumPy, `sparse.diags`) then `linalg.eigh_tridiagonal` (SciPy has no fixed-`k` Lanczos: `eigsh` restarts) |
| `linalg.iterative` | `LinearAlgebra.cg` | `laplacian1d` | `n` (1000); `config.rtol` | `cg` (matrix-free, unpreconditioned, `atol = 0`) | `sparse.linalg.cg` on a `sparse.diags` matrix (`rtol`, `atol = 0`) |
| `linalg.iterative.gmres` | `LinearAlgebra.gmres` | `convection1d` | `n` (200), `restart` (20); `config.rtol` | `gmres` (matrix-free, unpreconditioned, `atol = 0`) | `sparse.linalg.gmres` on a `sparse.diags` matrix (`restart`, `rtol`, `atol = 0`) |

* Interpolation rows: the timed call samples `sin` (or `sin x sin y`) at the nodes, builds the
  interpolant and evaluates it once at `x` (`(x, y)`), since the base `Interp1D` stores data only and
  `eval` recomputes the spline system or the barycentric weights on every call; SciPy times the
  same (samples, construction, one evaluation). `evals` is the number of samples (`n`, `n m`).
  The error is against `sin x` (`sin x sin y`); the tolerances are the interpolation error of the
  method (`h²/8` for `linear`), not rounding. Nodes are uniform on `[a, b]`; `interp.lagrange` uses
  Chebyshev nodes (`(a+b)/2 - (b-a)/2 cos((2k+1)π/(2n))`).
* `diag_dominant` (`linalg.lu`): `A i i = diag`, `A i j = 1 / (1 + |i - j|)` for `i ≠ j`, `b i = i + 1`
  (`i = 0, …, n - 1`); the timed call builds `A` and `b`, factors and solves; `output` is `x_sum`, the
  sum of the solution (`reference` from `numpy.linalg.solve`), `evals` is 1.
* `diag_dominant_tall` (`linalg.qr`): `A i i = diag`, `A i j = 1 / (1 + |i - j|)` for `i ≠ j`
  (`i < m`, `j < n`), `b i = i + 1`; the timed call builds `A` and `b` and solves the least squares
  problem; `output` is `x_sum`, the sum of the solution (`reference` from `numpy.linalg.lstsq`),
  `evals` is 1. The SciPy runner times a QR solve, not the SVD-based `linalg.lstsq`.
* `dense_nonsymmetric` (`linalg.eigen`): `A i j = (((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51`
  (`n × n`, `n = 100`; full rank, condition number 1034, largest eigenvalue condition number 12);
  the timed call builds `A`, runs `schur` with `cfg.tol := config.tol` (`2.220446049250313e-16`, the
  machine precision: with the default `tol = 0` only exact zeros deflate, which at `Float` does not
  end in `converged` on general inputs, see the Findings of the linear algebra plan) and reads the
  eigenvalues; `output` is `eig_checksum`, the sum of the real parts (the trace) plus the sum of
  the absolute imaginary parts (`reference` from `scipy.linalg.eigvals`, `249.9637704578003`:
  `-1.8627450980393332 + 251.82651555583965`), `evals` is 1. The Lean runner reports NaN if the
  iteration does not converge. The SciPy runner times `schur(output='real')` (which also forms
  `Z`, as `LinearAlgebra.schur` forms `Q`) and the block reading, not `eigvals` (`geev`, no `Z`).
* `dense_rect` (`linalg.svd`): the same entries `A i j = (((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51`
  as a 100×50 matrix (`m × n`; full column rank, condition number 4.06); the timed call builds `A`
  and runs `svd` with `cfg.tol := config.tol` (`2.220446049250313e-16`, the machine precision: with
  the default `tol = 0` the sweeps stop only on exact zeros, which at `Float` ends in `maxIter`, see
  the Findings of the linear algebra plan); `output` is `sigma_sum`, the sum of the singular values
  (`reference` from `scipy.linalg.svdvals`, `275.5999045529858`), `evals` is 1. The Lean runner
  reports NaN if the sweeps do not converge (10 sweeps are needed). The SciPy runner times
  `svd(a, full_matrices=False)`, which forms `U` and `Vh` as `LinearAlgebra.svd` forms `U` and
  `V`, not `svdvals`.
* `laplacian1d` (`linalg.eigen-iterative`): the matrix-free 1D Laplacian `(A x)ᵢ = 2 xᵢ - xᵢ₋₁ -
  xᵢ₊₁` (Dirichlet ends) of size `n = 2000` with `b = 1`; the timed call runs `k = 60` steps of the
  Lanczos recurrence of `lanczosCoeffs` (Paige's ordering, no reorthogonalization, exact breakdown
  test) and then `LanczosCoeffs.ritzValues` with `cfg.tol := config.tol`
  (`2.220446049250313e-16`; with the default `tol = 0` `schur` of the 60×60 block runs to its
  iteration limit at `Float`, see the Findings of the linear algebra plan); `output` is `ritz_max`,
  the largest Ritz value (`reference` from a float64 NumPy model of the same recurrence with
  `scipy.linalg.eigh_tridiagonal`, `3.9972590937950976`; the largest eigenvalue of `A` is
  `3.99999753…`, which 60 steps do not reach), `evals` is `k`, the applications of `A`. The Lean
  runner reports NaN if the recurrence breaks down before `k` steps. **SciPy has no fixed-`k`
  Lanczos** (`sparse.linalg.eigsh` is ARPACK, which restarts and reorthogonalizes, so it is not a
  like-for-like row): the SciPy runner times the same recurrence written with NumPy vector
  operations on a `sparse.diags` matrix, followed by `eigh_tridiagonal(eigvals_only=True)`.
* `laplacian1d` (`linalg.iterative`): the same matrix-free 1D Laplacian of size `n = 1000` with
  `b = 1` and `x₀ = 0`; the timed call runs `LinearAlgebra.cg` with `cfg.rtol := config.rtol`
  (`1e-10`; `atol = 0`, no preconditioner, the default iteration limit `10 n`) and `output` is
  `x_max`, the largest entry of the solution (`reference` `125250.0`, the maximum of the exact
  solution `xᵢ = (i + 1)(n - i) / 2`, which float64 CG reproduces exactly: with `b = 1` the Krylov
  space has dimension `n / 2`, CG terminates exactly after 500 iterations and the data are
  dyadic, so the error is `0` and the iteration count does not depend on `rtol`). `evals` is the
  number of applications of `A`: Lean's `matvecs = iterations + 2 = 502` (the initial and the
  recomputed final residual included), the SciPy runner's count is one per iteration, `500`, from
  an untimed run with a callback (SciPy skips `A x₀` for `x₀ = 0`). The Lean runner reports NaN
  unless the status is `converged`. The SciPy runner times `scipy.sparse.linalg.cg` on a
  `sparse.diags` matrix built inside the timed call.
* `convection1d` (`linalg.iterative.gmres`): the matrix-free 1D convection–diffusion operator
  `(A x)ᵢ = 2 xᵢ - 1.5 xᵢ₋₁ - 0.5 xᵢ₊₁` (`tridiag(-1.5, 2, -0.5)`, the stencil of
  `Examples.gmresConvection`) of size `n = 200` with `b = 1`, `x₀ = 0`, `restart = 20` and
  `rtol = 1e-10` (`atol = 0`, no preconditioner); `output` is `x_max`, the largest entry of the
  solution (`reference` `195.17283950617283` from `scipy.linalg.solve_banded`; restarted GMRES
  reaches `4e-9` of it, `tol = 1e-6`). Lean's `matvecs` is 482, SciPy's inner iterations 458. `evals` is the
  number of applications of `A`: Lean's `matvecs`, SciPy's inner iterations from an untimed run
  with a callback. The Lean runner reports NaN unless the status is `converged`.
* Grid operator rows (`pde.operators`, three problem files): `sin_sin_grid` is the grid
  `u = sin(π x) sin(π y)` at the `n × n` interior nodes `((i + 1) h, (j + 1) h)`, `h = 1 / (n + 1)`
  (`n = 512`), built **outside** the timed call (and passed through `hide`); the timed call is the
  pure `FinDiff.laplacian2D (.dirichlet 0 0) h h u` and the sum of its entries (`lap_sum`). The
  reference is the closed form: `u` is an eigenvector of the discrete Laplacian,
  `Δ_h u = −(8/h²) sin²(π h/2) u`, and `∑ᵢ sin(π xᵢ) = cot(π h/2)`, so the sum is
  `−(8/h²) cos²(π h/2) = −2105332.260852888`. The error is rounding only (the entry
  `(uᵢ₋₁ − 2uᵢ + uᵢ₊₁)/h²` loses `≈ 1e-16 · 2.6e5` per entry; the sums are `≈ 9e-9` (Lean,
  sequential) and `≈ 2e-8` (NumPy, pairwise), i.e. `~1e-14` relative), so `tol = 1e-6`. NumPy
  computes `(up[:-2, 1:-1] − 2u + up[2:, 1:-1]) / h² + (up[1:-1, :-2] − 2u + up[1:-1, 2:]) / h²` on
  the zero-padded array (the padding is inside the timed call), the same arithmetic order as
  `laplacian2D`. `evals` is `n²`.
* `pde.operators.poisson2d`: `Examples.poisson2D 128` (`−Δu = 2π² sin(πx) sin(πy)`,
  `rtol = 1e-10`, `atol = 0`, `x₀ = 0`; the right-hand side is built inside the timed call), SciPy
  `cg` on the CSR matrix `kron(I, T) + kron(T, I)`, `T = tridiag(−1, 2, −1)/h²`, built inside the
  timed call. The output is `u_max`, the largest entry; the reference `0.9999011531953346` is the
  closed form of the *discrete* solution (`2π² / λ_h · cos²(π/258)`, `λ_h = (8/h²) sin²(π h/2)`,
  `h = 1/129`): the right-hand side is an eigenvector of the discrete Laplacian, so both solvers
  stop after **1 iteration** (`evals` is the iterations; Lean's `matvecs` is 2 more). That makes
  this row mostly the setup, so `pde.operators.cg2d` is the real `cg` benchmark.
* `pde.operators.cg2d`: the same operator with `b = 1`, `n = 128`: `cgInPlace` with
  `fun u dst => (−1) • laplacian2DInPlace (.dirichlet 0 0) h h u dst` against SciPy `cg` (matrix
  and `b` built inside the timed call). Both take **266 iterations** (`evals`); the output is
  `u_max`, `0.07366035410518273` (SciPy's value; `tol = 1e-8`).
* `examples.schrodinger`: the ground state of the Schrödinger example, `V x = cos (2 π x) + cos (4 π x)`,
  period `1`, `n = 100000`, exactly `100` iterations of inverse iteration at `Float` (one call of
  `groundState` including the potential values at the nodes); the output is the computed `energy`
  against the continuum ground energy `-0.030692439159253963` (Fourier–Galerkin, `reference/plan_values.py`),
  `tol = 1e-9` (both runners differ from it by the discretization error `1.57e-11`). NumPy does the
  same iteration: the shift `min V - 1`, the start `1`, each step `(H - σ) y = u` and
  `u = y / sqrt (h ∑ y²)`. The periodic corners are removed by Sherman–Morrison: one
  `solve_banded` for the correction vector before the loop and one per iteration (the matrix is
  refactored in every call; the Lean solver does its two block solves per call). `evals` is the
  iterations. Measured (5 calls, two runs of each runner): Lean median `0.6`–`0.8 s`, SciPy median
  `0.6`–`1.2 s` (timings on this machine vary by a factor of two between runs).
* `pde.weno`: `FinDiff.reconstruct .weno5 .periodic` (Jiang–Shu defaults `ε = 1e-6`, `p = 2`) on
  `n = 100000` periodic cell averages of `sin(2π x)`, `ū_i = sin(w (i + ½)) · sin(w/2) / (w/2)`,
  `w = 2π/n` (the average `(cos a − cos(a + w)) / w` without the cancellation: its rounding noise
  `≈ 1e-16 / w` would otherwise dominate the checksum), built **outside** the timed call (passed
  through `hide`). The timed call is the pure `reconstruct` and the sum of `u⁻ᵢ + u⁺ᵢ`
  (`weno_sum`). The reference is `0`: the exact interface values `sin(2π xᵢ₊₁/₂)` sum to `0` over a
  period and the formal error `O(h⁵)` is far below rounding; the measured sums are `1.4e-11`
  (Lean, sequential) and `7.3e-12` (NumPy, pairwise), so `tol = 1e-9`. NumPy computes the same
  formulas as `weno5Window` in the same operation order on the `np.roll` copies of `ū`
  (`u⁻` from `ū_{i−2} … ū_{i+2}`, `u⁺` from the mirrored window `ū_{i+3} … ū_{i−1}`), all arrays
  of length `n` allocated in every call. `evals` is `n`, the number of interfaces.
* `pde.compact`: the sixth-order periodic compact derivative `FinDiff.Compact.applyPeriodic
  Compact.first6 h u` (`α = 1/3`, right side `(−u_{i−2}/36 − 7 u_{i−1}/9 + 7 u_{i+1}/9 + u_{i+2}/36) / h`)
  of `sin(2π xᵢ)`, `xᵢ = i h`, `h = 1/n`, `n = 100000`; data and the weights `cos(2π xᵢ)` are built
  **outside** the timed call (one `hide`d pair). The timed call is the pure `applyPeriodic` (bands,
  right side, cyclic Thomas solve) and the checksum `cos_dot = h ∑ vᵢ cos(2π xᵢ)`, whose exact
  value is `π` (`∫₀¹ 2π cos²(2π x) dx`; the sixth-order error `O(h⁶)` and the rounding are far below
  `tol = 1e-9`: the measured error is `2.4e-14` (Lean) and `0` (NumPy)). NumPy: the right side by
  `np.roll` on the data, the cyclic system `α vᵢ₋₁ + vᵢ + α vᵢ₊₁ = bᵢ` (periodic) by
  `scipy.linalg.solve_banded((1, 1), …)` of the tridiagonal part plus the Sherman–Morrison
  correction (two banded solves, for `b` and for the corner vector). `scipy.linalg.solve_circulant`
  (FFT) is slower (see the Findings of Phase 7 in the plan note). `evals` is `n`.
* `pde.conservation`: Burgers' equation `uₜ + (u²/2)ₓ = 0` (the law `⟨fun u => u * u / 2, id⟩`)
  on the periodic `[0, 2π)` with `n = 10⁴` nodes `xᵢ = i h`, `h = 2π / n`, `u₀ = sin x` (built
  **outside** the timed call and passed through `hide`; the solver consumes its initial state, so
  the shared `u₀` is copied once per call), to `t1 = 1`, the time the shock forms at `x = π`. The
  scheme is `.weno` (WENO5-JS, `ε = 1e-6`, `p = 2`, global Lax–Friedrichs splitting with
  `α = maxᵢ |uᵢ|` of the current stage data) and SSP-RK3 with `⌈t1 / cflStep law u₀ h cfl⌉ = 3184`
  fixed steps (`cfl = 0.5`, `max |u₀| = 1`); `evals` is the number of right-hand sides,
  `3 · 3184 = 9552`. Lean: `ODE.solveFixedFinalInPlace (fun _ x dx => FinDiff.rhsInPlace law
  .weno .periodic h x dx) 0 t1 u₀ steps (.custom FinDiff.sspRK3 3)` (the Butcher form of the
  tableau); NumPy: the same splitting and WENO5 formulas as `pde.weno` on `np.roll` copies of
  `f^±`, `-(F - roll(F, 1)) / h`, and SSP-RK3 in the Shu–Osher form (the same scheme, different
  rounding). The output is `abs_sum = h ∑ |uᵢ|` at `t1`; the reference is NumPy's value
  `3.9999204023267754` (the exact `∫ |u| = 4` is conserved while the solution is smooth; the
  scheme loses `8.0e-5` at the forming shock), and the two runners agree to `7.7e-13`, so
  `tol = 1e-10`.
* `optim.lbfgs.large`: the extended Rosenbrock function of the finite-difference rows (`rosen` in
  SciPy) with its gradient `∂ᵢ = -2 (1 - xᵢ) - 400 xᵢ (xᵢ₊₁ - xᵢ²) + 200 (xᵢ - xᵢ₋₁²)` (the first
  term for `i < n - 1`, the last for `i > 0`), computed with the value in one pass, at `n = 200`
  from `x₀ = (-1.2, 1, -1.2, 1, …)`, `memory = 10`, `gtol = 1e-6`, `maxIter = 5000`, `ftol = 0`
  for SciPy. It is the one optimization row where `n` is a runtime value and the per-element work
  and the allocations of the iteration matter (the 2-dimensional rows measure the loop overhead).
  `output` is `x_dist`, the max-norm distance of the result to the minimizer `(1, …, 1)`
  (`reference` `0`, `tol` `1e-4`; the error is the distance). The number of iterations grows like
  `5 n` (`n = 1000` needs about 5000 and takes seconds per run; with the iteration limit 1000 both
  libraries stop at a point with `f ≈ 787`), so `n = 200`, about 1000 iterations. `evals` is the
  number of evaluations of `(f, ∇f)`: Lean's `Result.evals`, SciPy's `nfev`; the two L-BFGS
  variants take different but similar paths.
* Finite-difference rows: `rosenbrock_chain` is the extended Rosenbrock function
  `f x = ∑ᵢ₌₀ⁿ⁻² 100 (xᵢ₊₁ - xᵢ²)² + (1 - xᵢ)²` and `broyden_tridiagonal` the map
  `Fᵢ = (3 - 2 xᵢ) xᵢ - xᵢ₋₁ - 2 xᵢ₊₁ + 1` with `x₋₁ = xₙ = 0`; the point is
  `xᵢ = ((7 i + 3) mod 11) / 5 - 1` (both problems), the stencil `forward1` and `step =
  1.4901161193847656e-8 = √machinePrec`, the formula and `epsilon` of `optimize.approx_fprime`
  (`(f (x + ε eᵢ) - f x) / ε`), so both runners make `n + 1` evaluations (`evals`; Lean's count
  is the known one, SciPy's is counted by a wrapper in an untimed run). `output` is `grad_sum`
  (the sum of the gradient) and `jac_sum` (the sum of the Jacobian); the references are those of
  the analytic derivatives, `-1782` and `-1` (`tol` `1e-2` and `1e-5`): the error is the
  forward-difference error, truncation `h f'' / 2` (`≈ 1e-6` for the Jacobian) and rounding
  `machinePrec |f| / h` per entry (`f ≈ 4700`, so up to `≈ 7e-5` per entry and a few `1e-3` for
  the sum of 100: Lean's sequential sums in `f` give `1.8e-3`, NumPy's pairwise sums `6e-5`).
  `FinDiff.Derivatives.jacobian` returns the `n × n` matrix, so the Jacobian problem is `n = 50`.
  The timed call builds the point, runs the gradient or Jacobian and sums the result (the
  Jacobian is summed through a flat reindex, no per-entry product index); `f` is a
  `for_all_fast` loop (the Broyden map writes into a zero tensor: `Tensor.ofFn` costs about
  `80 ns` per entry), `step` goes through `hide`. SciPy's `f` is vectorized NumPy.
* `exp_neg_sq`: `f x = e^{-x²}`; `quad.adaptive` is `∫₋₁¹ = 1.493648265624854`, `quad.infinite` is
  `∫ℝ = √π`. `moments`: `f x = (x, x²)`, `∫₀¹ = (1/2, 1/3)` (max-norm error). `exp`: `f x = eˣ`,
  `∫₀¹ = e - 1`.
* Quadrature tolerances: `atol`, `rtol` of `config` go to `Quad.Config` and to `epsabs`, `epsrel` of
  `quad` and `quad_vec`. `quad.gauss` takes the check tolerance `delta` of `gaussLegendre` (the
  runner fails if the rule is not `.success`) and is only defined for `n = 20`; Lean builds the
  rule inside the timed call (Newton on `Pₙ`, check, weights), SciPy calls `roots_legendre`.
* `quad.composite` times both composite rules in one call (`m = 1000`) and reports the larger of
  their two errors (the trapezoid one, `~1.4e-7`; Simpson is `~1e-13`), so `tol` is `1e-6`. Lean's
  `evals` is `2m + 3m` integrand calls (`Rule.trapezoid` has 2 nodes, `Rule.simpson` 3, per
  subinterval); SciPy's is the number of sample points, `(m + 1) + (2m + 1)`: not comparable.
* `evals` of the adaptive rows is `Result.evals` in Lean and `infodict['neval']` /
  `info.neval` in SciPy; the two algorithms differ (Gauss–Kronrod with bisection against QUADPACK
  with extrapolation), so the counts are not directly comparable either.

* Optimization rows: `quad_plus_sin` is `f x = (x - 1)² + sin x` on `[0, 3]`, minimizer
  `0.5824379427697453` (the root of `2 (x - 1) + cos x`); `rosenbrock` is
  `(1 - x₀)² + 100 (x₁ - x₀²)²` from `(-1.2, 1)`, minimizer `(1, 1)`; `quadratic` is
  `½ (x₀² + 4 x₁²) - x₀ - 2 x₁` from `(-3, 4)`, minimizer `(1, 1/2)`. The error is the distance of
  `x` to `reference` (max norm for arrays). `config`: `xtol`, `rtol` (`optim.1d`), `xtol`, `ftol`
  and `maxIter` (`optim.neldermead`), `gtol` and `maxIter` (the rest). SciPy gets `xatol := xtol`
  (`bounded`), `xatol := xtol`, `fatol := ftol` (Nelder–Mead), the max-norm `gtol` (`BFGS`,
  `L-BFGS-B` with `ftol = 0`) and `xtol := gtol` (`Newton-CG`, which has no gradient test). The
  Lean tests are `‖g‖₂ ≤ gtol` (Euclidean); SciPy's `gtol` is the max norm, so the algorithms stop
  at slightly different points. `evals` is `Result.evals` in Lean (calls of the combined oracle,
  including line-search trials) and `nfev` in SciPy, so the counts are not directly comparable.
  `optim.gd` has no SciPy counterpart (SciPy has no plain gradient descent) and is `unsupported`
  there.

* ODE rows: `lotka_volterra` is `u' = (1.5 u₀ - u₀ u₁, u₀ u₁ - 3 u₁)` on `[0, 15]` from `(10, 5)`,
  `van_der_pol` is `u' = (u₁, (1 - u₀²) u₁ - u₀)` (`μ = 1`) on `[0, 20]` from `(2, 0)`, `decay` is
  `x' = -2 t x²` on `[0, 2]` from `1` (`x(2) = 1/5`). The references of the first two are SciPy's
  DOP853 at `rtol = atol = 1e-13` (`reference/plan_values.py`); the error is the max-norm distance
  of the final state. `config`: `rtol`, `atol` go to `ODE.Config` and to `rtol`, `atol` of
  `solve_ivp`. Only `method = "dopri5"` is in the catalogue (any other method is `error`), the
  counterpart of SciPy's `RK45`: the same tableau, error estimate and step control, so the two take
  the same steps (Phase 3: identical accepted and rejected counts) and `evals` (`Result.evals`
  against `nfev`) is comparable for these rows. `run_scipy.py` calls
  `solve_ivp(fun, (t0, t1), x0, method='RK45', rtol, atol)` with the same closed forms, and
  `evals` is `nfev`. Measured: `nfev` equals the Lean `evals` on all four ODE problems (2558,
  1436, 212 and, for the heat equation, 33776), as in Phase 3. The Lean timed call is `ODE.solve`, which stores
  every step (`ts`, `xs`, `dxs`), as SciPy's `solve_ivp` does; `t0`, `t1`, `x0` go through `hide`.
* `ode.explicit.heat`: the 1D heat equation `u_t = u_xx` on `(0, 1)` with zero Dirichlet values on
  `n = 2001` interior nodes (`Δx = 1/(n+1)`, `duᵢ = (uᵢ₋₁ - 2 uᵢ + uᵢ₊₁)/Δx²`), initial value
  `sin πx + ½ sin 3πx`, `t1 = 1e-3`. The right-hand side is in place (`du` written element by
  element, the formula of `Examples.heatRhs`) and the entry is the final-state solver
  `ODE.solveFinalInPlace`; the initial state is built inside the timed call because the solver
  consumes it. The output `x_mid` is the middle node (`x = 1/2`); the reference is the exact
  semi-discrete value `e^{-λ₁ t1} - ½ e^{-λ₃ t1}`, `λₖ = (4/Δx²) sin²(kπΔx/2)`
  (`0.5326766831053885`), so the error is the absolute error of that one value. The SciPy side uses a vectorized numpy
  right-hand side (`du[1:-1] = u[:-2] - 2u[1:-1] + u[2:]`, the boundary rows with the zero Dirichlet
  value left out, divided by `Δx²`) and `t_eval = [t1]`; it reports the middle node. The system is stiff
  (`4/Δx² = 1.6e7`): the step is limited by stability, about `5000` steps and `3.4e4` evaluations.
