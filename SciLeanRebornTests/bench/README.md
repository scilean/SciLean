# Benchmarks

One problem per `comparison.json` row with `"bench": true` (see the Benchmarks section of
`COMPARISON.md`), defined once and run by every runner on the same machine with the same
tolerances. Accuracy is reported next to time.

* `problems/<id>.json`: the problem; a phase that implements a row adds its file.
* `../Bench.lean`: the Lean runner, `lake exe scileanbench [DIR]`.
* `run_scipy.py`: the SciPy runner, `python3 run_scipy.py [DIR]`.

`DIR` defaults to `SciLeanRebornTests/bench/problems`. Each runner reads every `*.json` in `DIR`,
sorted by file name, and prints one JSON line per problem. With no problem files it prints nothing
and exits 0.

## Problem file

One file `<id>.json` per benchmark row id, e.g. `roots.brent.json`:

| field | meaning |
| --- | --- |
| `id` | the row id in `comparison.json`, e.g. `"roots.brent"` |
| `entry` | the SciLeanReborn entry point, e.g. `"Roots.brent"` |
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
| `optim.bfgs` | `Optim.minimize.bfgs` | `rosenbrock` | `x0` (array) | `Optim.minimize (.bfgs .strongWolfe)` | `optimize.minimize(method='BFGS')` with `jac` |
| `optim.lbfgs` | `Optim.minimize.lbfgs` | `rosenbrock` | `x0` (array), `memory` | `Optim.minimize (.lbfgs memory .strongWolfe)` | `optimize.minimize(method='L-BFGS-B')` with `jac`, `maxcor = memory` |
| `optim.newton` | `Optim.minimizeNewton` | `rosenbrock` | `x0` (array) | `Optim.minimizeNewton` with the exact Hessian, `.backtracking` | `optimize.minimize(method='Newton-CG')` with `jac` and `hess` |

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
