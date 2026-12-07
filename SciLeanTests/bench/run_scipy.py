#!/usr/bin/env python3
"""SciPy runner of the benchmark problems: `python3 run_scipy.py [DIR]`.

Reads every `*.json` in DIR (default `SciLeanTests/bench/problems`), sorted by file name, and
prints one JSON line per problem; the schema and the output line are documented in `docs/benchmarks.md`.
Only the standard library is imported at top level; scipy is imported inside the catalogue
entries. The catalogue holds the five root-finding rows (`optimize.bisect`, `brentq`, `newton`
without and with `fprime`, `fsolve`) and the five quadrature rows (`integrate.quad` finite and with
infinite limits, `quad_vec`, `special.roots_legendre`, `integrate.trapezoid`/`simpson`) and the four
interpolation rows (`interp1d`/`numpy.interp`, `CubicSpline`, `BarycentricInterpolator`,
`RegularGridInterpolator`) and the optimization rows (`minimize_scalar` bounded, `minimize` with
`Nelder-Mead`, `BFGS`, `L-BFGS-B` and `Newton-CG`) and the four ODE problems (`integrate.solve_ivp`
with `RK45`: Lotka-Volterra, van der Pol, `x' = -2 t x^2` and the 1D heat equation by the method
of lines) and the dense LU solve (`linalg.lu_factor` and `lu_solve`) and the dense least squares
solve (`linalg.qr` plus `solve_triangular`) and the real Schur form with its eigenvalues
(`linalg.schur`) and the thin SVD (`linalg.svd`) and the Lanczos Ritz values
(`linalg.eigen-iterative`, see `linalg_eigen_iterative`) and conjugate gradients
(`sparse.linalg.cg`, `linalg.iterative`) and the finite-difference rows (`optimize.approx_fprime`
of the extended Rosenbrock function and of the Broyden tridiagonal map, `diff.finite` and
`diff.finite.jacobian`) and the grid operator rows (the 5-point Laplacian by NumPy slicing and
`sparse.linalg.cg` on `kron(I, T) + kron(T, I)`, `pde.operators`) and the vectorized WENO5-JS
reconstruction by `np.roll` windows (`pde.weno`) and Burgers' equation by the vectorized WENO5
right-hand side and SSP-RK3 (`pde.conservation`) and the sixth-order periodic compact derivative by
`np.roll` and `solve_banded` with the Sherman-Morrison correction (`pde.compact`); any other problem (in particular gradient descent,
`optim.gd`) is reported as `unsupported`.
"""
import json
import math
import statistics
import sys
import time
from pathlib import Path

RUNNER = "scipy"
DEFAULT_DIR = "SciLeanTests/bench/problems"
FIELDS = ("id", "entry", "function", "args", "config", "output", "reference", "tol", "repetitions")


def time_runs(repetitions, run, force):
    """One warm-up call, then `repetitions` timed calls of `run()`.

    `force(result)` is applied to every result before the clock is read (a cheap summary of the
    result, e.g. the root as a float). Returns `(median_s, min_s, last_result)`.
    """
    warm = run()
    force(warm)
    times = []
    last = warm
    for _ in range(repetitions):
        t0 = time.perf_counter()
        last = run()
        force(last)
        times.append(time.perf_counter() - t0)
    return statistics.median(times), min(times), last


def cos_minus_x(x):
    return math.cos(x) - x


def cos_minus_x_deriv(x):
    return -math.sin(x) - 1.0


def circle_line(x):
    return [x[0] * x[0] + x[1] * x[1] - 1.0, x[0] - x[1]]


def circle_line_jac(x):
    return [[2.0 * x[0], 2.0 * x[1]], [1.0, -1.0]]


def scalar_measurement(p, solve, root_of, evals_of):
    """Time `solve()` and report the evaluations and the error of its root against `reference`."""
    median, least, last = time_runs(p["repetitions"], solve, root_of)
    return {"median_s": median, "min_s": least, "evals": evals_of(last),
            "error": abs(root_of(last) - p["reference"])}


def roots_bisection(p):
    from scipy.optimize import bisect
    a, b, c = p["args"]["a"], p["args"]["b"], p["config"]
    return scalar_measurement(
        p, lambda: bisect(cos_minus_x, a, b, xtol=c["xtol"], rtol=c["rtol"], full_output=True),
        lambda r: r[0], lambda r: r[1].function_calls)


def roots_brent(p):
    from scipy.optimize import brentq
    a, b, c = p["args"]["a"], p["args"]["b"], p["config"]
    return scalar_measurement(
        p, lambda: brentq(cos_minus_x, a, b, xtol=c["xtol"], rtol=c["rtol"], full_output=True),
        lambda r: r[0], lambda r: r[1].function_calls)


def roots_secant(p):
    from scipy.optimize import newton
    x0, x1, c = p["args"]["x0"], p["args"]["x1"], p["config"]
    return scalar_measurement(
        p, lambda: newton(cos_minus_x, x0, x1=x1, tol=c["xtol"], rtol=c["rtol"], full_output=True),
        lambda r: r[0], lambda r: r[1].function_calls)


def roots_newton(p):
    from scipy.optimize import newton
    x0, c = p["args"]["x0"], p["config"]
    return scalar_measurement(
        p, lambda: newton(cos_minus_x, x0, fprime=cos_minus_x_deriv, tol=c["xtol"],
                          rtol=c["rtol"], full_output=True),
        lambda r: r[0], lambda r: r[1].function_calls)


def roots_system(p):
    """`fsolve` with the analytic Jacobian; `evals` is `nfev + njev`, the calls of `F` and of `DF`
    (the Lean `evals` counts calls of the combined `fjac`, so this is an upper bound on it)."""
    from scipy.optimize import fsolve
    x0, c = p["args"]["x0"], p["config"]
    median, least, last = time_runs(
        p["repetitions"],
        lambda: fsolve(circle_line, x0, fprime=circle_line_jac, xtol=c["rtol"], full_output=True),
        lambda r: float(r[0][0]) + float(r[0][1]))
    x, info = last[0], last[1]
    err = max(abs(float(x[i]) - p["reference"][i]) for i in range(2))
    return {"median_s": median, "min_s": least, "evals": info["nfev"] + info.get("njev", 0),
            "error": err}


def quad_measurement(p, solve):
    """Time `solve()`, which returns `(value, evals)`, and report the error against `reference`."""
    median, least, last = time_runs(p["repetitions"], solve, lambda r: float(r[0]))
    return {"median_s": median, "min_s": least, "evals": last[1],
            "error": abs(float(last[0]) - p["reference"])}


def quad_adaptive(p):
    """`integrate.quad` (QUADPACK qags); `evals` is `infodict['neval']`."""
    import numpy as np
    from scipy.integrate import quad
    a, b, c = p["args"]["a"], p["args"]["b"], p["config"]
    return quad_measurement(
        p, lambda: (lambda r: (r[0], r[2]["neval"]))(
            quad(lambda x: np.exp(-x * x), a, b, epsabs=c["atol"], epsrel=c["rtol"],
                 full_output=True)))


def quad_infinite(p):
    """`integrate.quad` with infinite limits (QUADPACK qagi); `evals` is `infodict['neval']`."""
    import numpy as np
    from scipy.integrate import quad
    c = p["config"]
    return quad_measurement(
        p, lambda: (lambda r: (r[0], r[2]["neval"]))(
            quad(lambda x: np.exp(-x * x), -np.inf, np.inf, epsabs=c["atol"], epsrel=c["rtol"],
                 full_output=True)))


def quad_vector(p):
    """`integrate.quad_vec` on `(x, x^2)`; `evals` is `info.neval`, the error is the max norm."""
    import numpy as np
    from scipy.integrate import quad_vec
    a, b, c = p["args"]["a"], p["args"]["b"], p["config"]
    median, least, last = time_runs(
        p["repetitions"],
        lambda: quad_vec(lambda x: np.array([x, x * x]), a, b, epsabs=c["atol"],
                         epsrel=c["rtol"], full_output=True),
        lambda r: float(r[0][0]) + float(r[0][1]))
    err = max(abs(float(last[0][i]) - p["reference"][i]) for i in range(2))
    return {"median_s": median, "min_s": least, "evals": last[2].neval, "error": err}


def quad_gauss(p):
    """`special.roots_legendre(20)` (nodes and weights computed in the timed call, as in Lean)
    applied to `exp` on `[a, b]`; `evals` is `n`."""
    import numpy as np
    from scipy.special import roots_legendre
    n, a, b = p["args"]["n"], p["args"]["a"], p["args"]["b"]

    def solve():
        x, w = roots_legendre(n)
        half = (b - a) / 2
        return float(half * np.sum(w * np.exp((a + b) / 2 + half * x))), n
    return quad_measurement(p, solve)


def quad_composite(p):
    """`integrate.trapezoid` on `m + 1` points and `integrate.simpson` on `2m + 1` points (the
    composite Simpson rule with `m` panels), both timed in one call; `evals` is the number of
    sample points (the Lean runner counts `2m + 3m` integrand calls); the error is the larger of
    the two."""
    import numpy as np
    from scipy.integrate import simpson, trapezoid
    a, b, m = p["args"]["a"], p["args"]["b"], p["args"]["m"]
    x1 = np.linspace(a, b, m + 1)
    x2 = np.linspace(a, b, 2 * m + 1)
    median, least, last = time_runs(
        p["repetitions"],
        lambda: (float(trapezoid(np.exp(x1), x1)), float(simpson(np.exp(x2), x=x2))),
        lambda r: r[0] + r[1])
    err = max(abs(last[0] - p["reference"]), abs(last[1] - p["reference"]))
    return {"median_s": median, "min_s": least, "evals": (m + 1) + (2 * m + 1), "error": err}


def interp_measurement(p, evals, solve):
    """Time `solve(a, b, x)`, which builds the interpolant from `sin` samples and evaluates it at
    `x`; the error is against the scalar `reference`."""
    a, b, x = p["args"]["a"], p["args"]["b"], p["args"]["x"]
    median, least, last = time_runs(p["repetitions"], lambda: solve(a, b, x), float)
    return {"median_s": median, "min_s": least, "evals": evals,
            "error": abs(float(last) - p["reference"])}


def interp_linear(p):
    """`numpy.interp` on `n` uniform samples of `sin`, built and evaluated in the timed call (same
    as the other interpolation rows; `interp1d(kind='linear')` gives the same value)."""
    import numpy as np
    n = p["args"]["n"]

    def solve(a, b, x):
        xs = np.linspace(a, b, n)
        return np.interp(x, xs, np.sin(xs))
    return interp_measurement(p, n, solve)


def interp_spline(p):
    """`CubicSpline` (not-a-knot) on `n` uniform samples of `sin`, built and evaluated."""
    import numpy as np
    from scipy.interpolate import CubicSpline
    n = p["args"]["n"]

    def solve(a, b, x):
        xs = np.linspace(a, b, n)
        return CubicSpline(xs, np.sin(xs))(x)
    return interp_measurement(p, n, solve)


def interp_lagrange(p):
    """`BarycentricInterpolator` on `n` Chebyshev nodes (`(a+b)/2 - (b-a)/2 cos((2k+1)pi/(2n))`),
    built and evaluated."""
    import numpy as np
    from scipy.interpolate import BarycentricInterpolator
    n = p["args"]["n"]

    def solve(a, b, x):
        xs = (a + b) / 2 - (b - a) / 2 * np.cos((2 * np.arange(n) + 1) * np.pi / (2 * n))
        return BarycentricInterpolator(xs, np.sin(xs))(x)
    return interp_measurement(p, n, solve)


def interp_grid2d(p):
    """`RegularGridInterpolator(method='linear')` on an `n x m` grid of `sin x sin y`, built and
    evaluated at `(x, y)`; `evals` is `n m`."""
    import numpy as np
    from scipy.interpolate import RegularGridInterpolator
    n, m, y = p["args"]["n"], p["args"]["m"], p["args"]["y"]

    def solve(a, b, x):
        xs = np.linspace(a, b, n)
        ys = np.linspace(a, b, m)
        values = np.sin(xs)[:, None] * np.sin(ys)[None, :]
        return RegularGridInterpolator((xs, ys), values, method="linear")([[x, y]])[0]
    return interp_measurement(p, n * m, solve)


def minimize_measurement(p, solve):
    """Time `solve(x0)`, a SciPy `minimize` call returning an `OptimizeResult`, from the start point
    `args.x0`; `evals` is `nfev`, the error is the max-norm distance of `x` to `reference`."""
    import numpy as np
    x0 = p["args"]["x0"]
    median, least, last = time_runs(p["repetitions"], lambda: solve(np.array(x0, dtype=float)),
                                    lambda r: float(r.x[0]) + float(r.x[1]))
    err = max(abs(float(last.x[i]) - p["reference"][i]) for i in range(2))
    return {"median_s": median, "min_s": least, "evals": int(last.nfev), "error": err}


def optim_1d(p):
    """`minimize_scalar(method='bounded')` on `(x - 1)^2 + sin x`; `xatol := xtol`."""
    import math
    from scipy.optimize import minimize_scalar
    a, b, c = p["args"]["a"], p["args"]["b"], p["config"]
    median, least, last = time_runs(
        p["repetitions"],
        lambda: minimize_scalar(lambda x: (x - 1) ** 2 + math.sin(x), bounds=(a, b),
                                method="bounded", options={"xatol": c["xtol"]}),
        lambda r: float(r.x))
    return {"median_s": median, "min_s": least, "evals": int(last.nfev),
            "error": abs(float(last.x) - p["reference"])}


def optim_neldermead(p):
    """`minimize(method='Nelder-Mead')` on Rosenbrock with the simplex of `Optim.nelderMead`
    (`x0` and `x0 + step e_k`) and `xatol := xtol`, `fatol := ftol`."""
    import numpy as np
    from scipy.optimize import minimize, rosen
    step, c = p["args"]["step"], p["config"]

    def solve(x0):
        simplex = np.array([x0] + [x0 + step * np.eye(2)[k] for k in range(2)])
        return minimize(rosen, x0, method="Nelder-Mead",
                        options={"initial_simplex": simplex, "xatol": c["xtol"],
                                 "fatol": c["ftol"], "maxiter": c["maxIter"],
                                 "maxfev": 10 * c["maxIter"]})
    return minimize_measurement(p, solve)


def optim_bfgs(p):
    """`minimize(method='BFGS')` with the analytic gradient, `gtol` (max-norm) from the problem."""
    from scipy.optimize import minimize, rosen, rosen_der
    c = p["config"]
    return minimize_measurement(
        p, lambda x0: minimize(rosen, x0, jac=rosen_der, method="BFGS",
                               options={"gtol": c["gtol"], "maxiter": c["maxIter"]}))


def optim_lbfgs(p):
    """`minimize(method='L-BFGS-B')` without bounds, `maxcor` = `memory`, `gtol` from the problem
    and `ftol = 0` so that only `gtol` stops it."""
    from scipy.optimize import minimize, rosen, rosen_der
    m, c = p["args"]["memory"], p["config"]
    return minimize_measurement(
        p, lambda x0: minimize(rosen, x0, jac=rosen_der, method="L-BFGS-B",
                               options={"maxcor": m, "gtol": c["gtol"], "ftol": 0.0,
                                        "maxiter": c["maxIter"]}))


def optim_lbfgs_large(p):
    """`minimize(method='L-BFGS-B')` on the extended Rosenbrock function `rosen` at dimension `n`,
    from `x0 = (-1.2, 1, -1.2, 1, ...)`, `maxcor` = `memory`, `gtol` and `maxIter` from the
    problem, `ftol = 0`; the error is the max-norm distance of `x` to the all-ones vector."""
    import numpy as np
    from scipy.optimize import minimize, rosen, rosen_der
    n, m, c = p["args"]["n"], p["args"]["memory"], p["config"]

    def solve():
        x0 = np.where(np.arange(n) % 2 == 0, -1.2, 1.0)
        return minimize(rosen, x0, jac=rosen_der, method="L-BFGS-B",
                        options={"maxcor": m, "gtol": c["gtol"], "ftol": 0.0,
                                 "maxiter": c["maxIter"]})
    median, least, last = time_runs(p["repetitions"], solve, lambda r: float(r.x[0]) + float(r.x[-1]))
    err = float(np.max(np.abs(last.x - 1.0))) - p["reference"]
    return {"median_s": median, "min_s": least, "evals": int(last.nfev), "error": abs(err)}


def optim_newton(p):
    """`minimize(method='Newton-CG')` with `jac` and `hess`; it has no gradient test, only the
    step tolerance `xtol`, which gets the problem's `gtol`."""
    from scipy.optimize import minimize, rosen, rosen_der, rosen_hess
    c = p["config"]
    return minimize_measurement(
        p, lambda x0: minimize(rosen, x0, jac=rosen_der, hess=rosen_hess, method="Newton-CG",
                               options={"xtol": c["gtol"], "maxiter": c["maxIter"]}))


def lotka_volterra_rhs(t, u):
    return [1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3.0 * u[1]]


def van_der_pol_rhs(t, u):
    return [u[1], (1.0 - u[0] * u[0]) * u[1] - u[0]]


def decay_rhs(t, u):
    return [-2.0 * t * u[0] * u[0]]


def ode_measurement(p, rhs):
    """Time `solve_ivp(rhs, (t0, t1), x0, method='RK45', rtol, atol)`; `evals` is `nfev` and the
    error is the max-norm distance of the final state to `reference` (a list), as in the Lean
    runner. A run that does not succeed is an error."""
    import numpy as np
    from scipy.integrate import solve_ivp
    a, c = p["args"], p["config"]
    x0 = np.array(a["x0"], dtype=float)

    def solve():
        r = solve_ivp(rhs, (a["t0"], a["t1"]), x0, method="RK45", rtol=c["rtol"], atol=c["atol"])
        if r.status != 0:
            raise RuntimeError("solve_ivp: " + r.message)
        return r
    median, least, last = time_runs(p["repetitions"], solve, lambda r: float(r.y[0, -1]))
    final = last.y[:, -1]
    err = max(abs(float(final[i]) - p["reference"][i]) for i in range(len(final)))
    return {"median_s": median, "min_s": least, "evals": int(last.nfev), "error": err}


def ode_explicit(rhs):
    return lambda p: ode_measurement(p, rhs)


def ode_heat(p):
    """The 1D heat equation `u_t = u_xx` on `(0, 1)`, `n` interior nodes, `dx = 1 / (n + 1)`,
    zero Dirichlet values, initial value `sin(pi x) + sin(3 pi x) / 2`, vectorized right-hand
    side `(u[i-1] - 2 u[i] + u[i+1]) / dx^2`, `t_eval = [t1]`. The output is the middle node."""
    import numpy as np
    from scipy.integrate import solve_ivp
    a, c = p["args"], p["config"]
    n = a["n"]
    dx = 1.0 / (n + 1)
    x = (np.arange(n) + 1) * dx
    x0 = np.sin(np.pi * x) + 0.5 * np.sin(3 * np.pi * x)

    def rhs(t, u):
        du = np.empty_like(u)
        du[1:-1] = u[:-2] - 2.0 * u[1:-1] + u[2:]
        du[0] = -2.0 * u[0] + u[1]
        du[-1] = u[-2] - 2.0 * u[-1]
        return du / (dx * dx)

    def solve():
        r = solve_ivp(rhs, (a["t0"], a["t1"]), x0, method="RK45", rtol=c["rtol"], atol=c["atol"],
                      t_eval=[a["t1"]])
        if r.status != 0:
            raise RuntimeError("solve_ivp: " + r.message)
        return r
    median, least, last = time_runs(p["repetitions"], solve, lambda r: float(r.y[n // 2, -1]))
    return {"median_s": median, "min_s": least, "evals": int(last.nfev),
            "error": abs(float(last.y[n // 2, -1]) - p["reference"])}


def linalg_lu(p):
    """`lu_factor` and `lu_solve` on the diagonally dominant matrix `A i i = diag`,
    `A i j = 1 / (1 + |i - j|)`, `b i = i + 1`; the matrix is built inside the timed call (as in the
    Lean runner), the reported value is the sum of `x`; `evals` is 1."""
    import numpy as np
    from scipy.linalg import lu_factor, lu_solve
    n, diag = p["args"]["n"], p["args"]["diag"]
    idx = np.arange(n)
    b = idx + 1.0

    def solve():
        a = 1.0 / (1.0 + np.abs(idx[:, None] - idx[None, :]))
        a[idx, idx] = diag
        return lu_solve(lu_factor(a), b)
    median, least, last = time_runs(p["repetitions"], solve, lambda x: float(x.sum()))
    return {"median_s": median, "min_s": least, "evals": 1,
            "error": abs(float(last.sum()) - p["reference"])}


def linalg_qr(p):
    """A like-for-like QR solve of the tall least squares problem: `qr(A, mode='economic')` and
    `solve_triangular` (`x = R^{-1} Qᵀ b`, as `LinearAlgebra.lstsq` does), not `linalg.lstsq` (which
    is SVD based, `gelsd`). The matrix `A i i = diag`, `A i j = 1 / (1 + |i - j|)` (`m × n`) and
    `b i = i + 1` are built inside the timed call (as in the Lean runner); the reported value is
    the sum of `x`; `evals` is 1."""
    import numpy as np
    from scipy.linalg import qr, solve_triangular
    m, n, diag = p["args"]["m"], p["args"]["n"], p["args"]["diag"]
    ii = np.arange(m)
    jj = np.arange(n)
    b = ii + 1.0

    def solve():
        a = 1.0 / (1.0 + np.abs(ii[:, None] - jj[None, :]))
        a[jj, jj] = diag
        q, r = qr(a, mode="economic")
        return solve_triangular(r, q.T @ b)
    median, least, last = time_runs(p["repetitions"], solve, lambda x: float(x.sum()))
    return {"median_s": median, "min_s": least, "evals": 1,
            "error": abs(float(last.sum()) - p["reference"])}


def linalg_eigen(p):
    """A like-for-like real Schur form and eigenvalue reading: `schur(a, output='real')` (Hessenberg
    reduction, Francis QR iteration, `T` and `Z`, as `LinearAlgebra.schur` computes `Q`), then the
    eigenvalues from the diagonal blocks of `T` (not `linalg.eigvals`, which skips `Z`): the real
    parts are `diag(T)` and each `2 x 2` block `[[a, b], [c, a]]` has the imaginary parts
    `± sqrt(-b c)`. The matrix `A i j = (((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51`
    is built inside the timed call (as in the Lean runner); the reported value is the checksum
    `Σ re + Σ |im|`; `evals` is 1."""
    import numpy as np
    from scipy.linalg import schur
    n = p["args"]["n"]
    ii = np.arange(n)[:, None]
    jj = np.arange(n)[None, :]

    def solve():
        a = (((13 * ii + 29 * jj + 7 * ii * jj + 3 * ii * ii + 11 * jj * jj) % 103) - 51) / 51.0
        t, _ = schur(a, output="real")
        idx = np.nonzero(np.diag(t, -1))[0]
        im = np.sqrt(np.abs(t[idx, idx + 1] * t[idx + 1, idx]))
        return float(np.trace(t)) + 2.0 * float(im.sum())
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": 1,
            "error": abs(last - p["reference"])}


def linalg_svd(p):
    """A like-for-like thin SVD: `svd(a, full_matrices=False)` forms `U`, `s` and `Vh`, as
    `LinearAlgebra.svd` forms `U`, `σ` and `V` (not `svdvals`, which skips the vectors). LAPACK
    `gesdd` is a bidiagonalization with divide and conquer, the Lean one is one-sided Jacobi. The
    matrix `A i j = (((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51` (`m × n`) is built
    inside the timed call (as in the Lean runner); the reported value is the checksum `Σ σ`;
    `evals` is 1."""
    import numpy as np
    from scipy.linalg import svd
    m, n = p["args"]["m"], p["args"]["n"]
    ii = np.arange(m)[:, None]
    jj = np.arange(n)[None, :]

    def solve():
        a = (((13 * ii + 29 * jj + 7 * ii * jj + 3 * ii * ii + 11 * jj * jj) % 103) - 51) / 51.0
        u, s, vh = svd(a, full_matrices=False)
        return float(s.sum())
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": 1,
            "error": abs(last - p["reference"])}


def linalg_eigen_iterative(p):
    """`k` steps of the Lanczos recurrence on the 1D Laplacian `tridiag(-1, 2, -1)` of size `n` with
    `b = 1`, then the Ritz values `eigh_tridiagonal(alpha, beta[:k-1], eigvals_only=True)`.
    SciPy has no fixed-`k` Lanczos (`sparse.linalg.eigsh` calls ARPACK, which restarts and
    reorthogonalizes), so this is the recurrence of `LinearAlgebra.lanczosCoeffs` (Paige's
    ordering, no reorthogonalization) written with NumPy vector operations on a
    `scipy.sparse.diags` matrix, as in `reference/plan_values.py`. The operator and `b` are built
    inside the timed call (as in the Lean runner); the reported value is the largest Ritz value;
    `evals` is `k` (applications of `A`)."""
    import numpy as np
    import scipy.sparse as sp
    from scipy.linalg import eigh_tridiagonal
    n, k = p["args"]["n"], p["args"]["k"]

    def solve():
        a = sp.diags([-np.ones(n - 1), 2.0 * np.ones(n), -np.ones(n - 1)], [-1, 0, 1],
                     format="csr")
        alpha = np.zeros(k)
        beta = np.zeros(k)
        v = np.ones(n)
        v = v / np.linalg.norm(v)
        vprev = np.zeros(n)
        bprev = 0.0
        for j in range(k):
            w = a @ v - bprev * vprev
            alpha[j] = v @ w
            w = w - alpha[j] * v
            beta[j] = np.linalg.norm(w)
            vprev, v, bprev = v, w / beta[j], beta[j]
        return float(eigh_tridiagonal(alpha, beta[:k - 1], eigvals_only=True).max())
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": k,
            "error": abs(last - p["reference"])}


def linalg_iterative(p):
    """`scipy.sparse.linalg.cg` on the 1D Laplacian `tridiag(-1, 2, -1)` of size `n` (a
    `scipy.sparse.diags` matrix) with `b = 1`, `x0 = 0`, `rtol` from `config` and `atol = 0`, as
    `LinearAlgebra.cg` with `cfg.rtol := rtol` and no preconditioner. The matrix and `b` are built
    inside the timed call (as in the Lean runner, which builds `b` and applies the stencil); the
    reported value is the largest entry of the solution. `evals` is the number of applications of
    `A`, counted by one untimed run with a callback (one per iteration: SciPy skips `A x0` for
    `x0 = 0`, so Lean's `matvecs` is two more, the initial and the final residual)."""
    import numpy as np
    import scipy.sparse as sp
    from scipy.sparse.linalg import cg
    n, rtol = p["args"]["n"], p["config"]["rtol"]

    def build():
        a = sp.diags([-np.ones(n - 1), 2.0 * np.ones(n), -np.ones(n - 1)], [-1, 0, 1],
                     format="csr")
        return a, np.ones(n)

    def solve():
        a, b = build()
        x, info = cg(a, b, rtol=rtol, atol=0.0)
        return float(x.max()) if info == 0 else float("nan")
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    a, b = build()
    count = [0]

    def tick(_):
        count[0] += 1
    cg(a, b, rtol=rtol, atol=0.0, callback=tick)
    return {"median_s": median, "min_s": least, "evals": count[0],
            "error": abs(last - p["reference"])}


def linalg_iterative_gmres(p):
    """`scipy.sparse.linalg.gmres` on the convection–diffusion operator `tridiag(-1.5, 2, -0.5)` of
    size `n` (a `scipy.sparse.diags` matrix) with `b = 1`, `x0 = 0`, `restart` from `args`, `rtol`
    from `config` and `atol = 0`, as `LinearAlgebra.gmres` with `cfg.rtol := rtol` and no
    preconditioner. The matrix and `b` are built inside the timed call; the reported value is the
    largest entry of the solution. `evals` is the number of applications of `A` (inner iterations,
    counted by one untimed run with a callback; Lean's `matvecs` adds one per cycle and one)."""
    import numpy as np
    import scipy.sparse as sp
    from scipy.sparse.linalg import gmres
    n, restart, rtol = p["args"]["n"], p["args"]["restart"], p["config"]["rtol"]

    def build():
        a = sp.diags([-1.5 * np.ones(n - 1), 2.0 * np.ones(n), -0.5 * np.ones(n - 1)], [-1, 0, 1],
                     format="csr")
        return a, np.ones(n)

    def solve():
        a, b = build()
        x, info = gmres(a, b, restart=restart, rtol=rtol, atol=0.0)
        return float(x.max()) if info == 0 else float("nan")
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    a, b = build()
    count = [0]

    def tick(_):
        count[0] += 1
    gmres(a, b, restart=restart, rtol=rtol, atol=0.0, callback=tick, callback_type="pr_norm")
    return {"median_s": median, "min_s": least, "evals": count[0],
            "error": abs(last - p["reference"])}


# The runnable problems by (entry, function). Each entry takes the parsed problem and returns
# {"median_s", "min_s", "evals", "error"}; it imports scipy itself. Tolerances: `bisect`, `brentq`
# and `newton` take `xtol`/`rtol` (`newton`'s `tol` is the absolute one); `fsolve` has only a
# relative `xtol`, which gets the problem's `rtol`.
def diff_point(n):
    """The fixed point of the finite-difference rows: `x_i = ((7 i + 3) mod 11) / 5 - 1`."""
    import numpy as np
    return np.array([((7 * i + 3) % 11) / 5 - 1 for i in range(n)])


def rosenbrock_chain(x):
    """The extended Rosenbrock function `sum_i 100 (x_{i+1} - x_i^2)^2 + (1 - x_i)^2`."""
    a = 1.0 - x[:-1]
    b = x[1:] - x[:-1] * x[:-1]
    return float((a * a + 100.0 * b * b).sum())


def broyden_tridiagonal(x):
    """`F_i = (3 - 2 x_i) x_i - x_{i-1} - 2 x_{i+1} + 1` with `x_{-1} = x_n = 0`."""
    import numpy as np
    xm = np.concatenate(([0.0], x[:-1]))
    xp = np.concatenate((x[1:], [0.0]))
    return (3.0 - 2.0 * x) * x - xm - 2.0 * xp + 1.0


def approx_fprime_row(p, f, force_sum):
    """`optimize.approx_fprime(x0, f, step)` timed; `evals` is the number of calls of `f` of one
    run (`n + 1`: `f(x0)` and one per coordinate), `error` the distance of the checksum
    (`sum` of the gradient or of the Jacobian) from `reference`."""
    from scipy.optimize import approx_fprime
    if p["args"]["stencil"] != "forward1":
        raise ValueError("stencil: only forward1 is in the catalogue")
    n, h = p["args"]["n"], p["args"]["step"]
    calls = [0]

    def counted(x):
        calls[0] += 1
        return f(x)

    x0 = diff_point(n)
    median, least, last = time_runs(
        p["repetitions"], lambda: approx_fprime(x0, f, h), lambda r: float(r.sum()))
    calls[0] = 0
    approx_fprime(x0, counted, h)
    return {"median_s": median, "min_s": least, "evals": calls[0],
            "error": abs(float(last.sum()) - p["reference"])}


def diff_gradient(p):
    return approx_fprime_row(p, rosenbrock_chain, True)


def diff_jacobian(p):
    return approx_fprime_row(p, broyden_tridiagonal, True)


def sin_sin_grid(n):
    """`sin(pi x_i) sin(pi x_j)` at the `n x n` interior nodes `x_i = (i + 1) h`, `h = 1 / (n + 1)`."""
    import numpy as np
    s = np.sin(np.pi * (np.arange(n) + 1) / (n + 1))
    return np.outer(s, s)


def pde_operators(p):
    """The 5-point Laplacian with `dirichlet 0 0` by NumPy slicing on the zero-padded array
    (vectorized: `(u[i-1] - 2 u + u[i+1]) / hx^2 + (u[j-1] - 2 u + u[j+1]) / hy^2`, the order of
    `FinDiff.laplacian2D`), the sum of the entries as the checksum. The grid `u` is built outside
    the timed call (as in the Lean runner); `evals` is the number of nodes."""
    import numpy as np
    n = p["args"]["n"]
    h = 1.0 / (n + 1)
    u = sin_sin_grid(n)

    def solve():
        up = np.zeros((n + 2, n + 2))
        up[1:-1, 1:-1] = u
        lap = ((up[:-2, 1:-1] - 2.0 * u + up[2:, 1:-1]) / (h * h)
               + (up[1:-1, :-2] - 2.0 * u + up[1:-1, 2:]) / (h * h))
        return float(lap.sum())
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": n * n,
            "error": abs(last - p["reference"])}


def sin_cells_periodic(n):
    """The periodic cell averages of `sin(2 pi x)` on the `n` cells `[i h, (i + 1) h]`, `h = 1 / n`:
    `sin(w (i + 1/2)) sin(w/2) / (w/2)`, `w = 2 pi h` (the formula of the Lean runner; the average
    `(cos a - cos(a + w)) / w` without its cancellation)."""
    import numpy as np
    w = 6.283185307179586 / n
    i = np.arange(n, dtype=float)
    return np.sin(w * (i + 0.5)) * (np.sin(w / 2) / (w / 2))


def weno5_js_window(v0, v1, v2, v3, v4, eps=1e-6):
    """WENO5-JS at the right interface of the cell `v2` from the five windows `v0 ... v4` (arrays),
    `p = 2`: the formulas and operation order of `weno5Window` of `Impl/Reconstruction.lean`."""
    b0 = 13 / 12 * (v0 - 2 * v1 + v2) ** 2 + 1 / 4 * (v0 - 4 * v1 + 3 * v2) ** 2
    b1 = 13 / 12 * (v1 - 2 * v2 + v3) ** 2 + 1 / 4 * (v1 - v3) ** 2
    b2 = 13 / 12 * (v2 - 2 * v3 + v4) ** 2 + 1 / 4 * (3 * v2 - 4 * v3 + v4) ** 2
    a0 = 1 / 10 / (eps + b0) ** 2
    a1 = 3 / 5 / (eps + b1) ** 2
    a2 = 3 / 10 / (eps + b2) ** 2
    q0 = (2 * v0 - 7 * v1 + 11 * v2) / 6
    q1 = (-v1 + 5 * v2 + 2 * v3) / 6
    q2 = (2 * v2 + 5 * v3 - v4) / 6
    return (a0 * q0 + a1 * q1 + a2 * q2) / (a0 + a1 + a2)


def pde_weno(p):
    """Vectorized WENO5-JS (`eps = 1e-6`, `p = 2`) on the periodic cell averages: the windows are
    `np.roll` copies (`u^-` from `u_{i-2} ... u_{i+2}`, `u^+` from the mirrored window
    `u_{i+3} ... u_{i-1}`), the checksum is the sum of `u^- + u^+`. The data are built outside the
    timed call (as in the Lean runner); `evals` is the number of interfaces."""
    import numpy as np
    n = p["args"]["n"]
    u = sin_cells_periodic(n)

    def solve():
        um = weno5_js_window(np.roll(u, 2), np.roll(u, 1), u, np.roll(u, -1), np.roll(u, -2))
        up = weno5_js_window(np.roll(u, -3), np.roll(u, -2), np.roll(u, -1), u, np.roll(u, 1))
        return float((um + up).sum())
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": n,
            "error": abs(last - p["reference"])}


def sin_periodic(n):
    """The data `sin(2 pi x_i)` and the weights `cos(2 pi x_i)`, `x_i = i h`, `h = 1 / n` (the Lean
    runner's `sinPeriodicPair`)."""
    import numpy as np
    h = 1 / n
    x = np.arange(n, dtype=float) * h
    return np.sin(6.283185307179586 * x), np.cos(6.283185307179586 * x)


def cyclic_solve_banded(alpha, b):
    """The cyclic tridiagonal system `alpha v_{i-1} + v_i + alpha v_{i+1} = b_i` (periodic indices)
    by `scipy.linalg.solve_banded` and the Sherman-Morrison correction (Numerical Recipes `cyclic`):
    `gamma = -1`, the tridiagonal matrix with the diagonal `2` at the first and `1 - alpha^2 / gamma`
    at the last row, two banded solves for `b` and for `u = (gamma, 0, ..., 0, alpha)`, then
    `x - (v . x) / (1 + v . z) z` with `v = (1, 0, ..., alpha / gamma)`."""
    import numpy as np
    from scipy.linalg import solve_banded
    n = len(b)
    gamma = -1.0
    ab = np.empty((3, n))
    ab[0, 1:] = alpha
    ab[1, :] = 1.0
    ab[2, :-1] = alpha
    ab[1, 0] = 1.0 - gamma
    ab[1, -1] = 1.0 - alpha * alpha / gamma
    x = solve_banded((1, 1), ab, b)
    u = np.zeros(n)
    u[0] = gamma
    u[-1] = alpha
    z = solve_banded((1, 1), ab, u)
    fact = (x[0] + alpha / gamma * x[-1]) / (1.0 + z[0] + alpha / gamma * z[-1])
    return x - fact * z


def pde_compact(p):
    """The sixth-order periodic compact derivative (`Compact.first6`: `alpha = 1/3`, the right side
    `-1/36 u_{i-2} - 7/9 u_{i-1} + 7/9 u_{i+1} + 1/36 u_{i+2}`, over `h`) of `sin(2 pi x)` on `n` nodes: the right side by `np.roll`, the cyclic
    system by `solve_banded` with the Sherman-Morrison correction (two banded solves); the checksum
    is `h sum v_i cos(2 pi x_i)`. The data and the weights are built outside the timed call (as in
    the Lean runner); `evals` is `n`. `solve_circulant` (FFT) solves the same system; it is timed
    separately for the Findings (see the README)."""
    import numpy as np
    n = p["args"]["n"]
    u, c = sin_periodic(n)
    h = 1.0 / n

    def solve():
        b = (-1 / 36 * np.roll(u, 2) - 7 / 9 * np.roll(u, 1) + 7 / 9 * np.roll(u, -1)
             + 1 / 36 * np.roll(u, -2)) / h
        v = cyclic_solve_banded(1 / 3, b)
        return float(h * np.dot(v, c))
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": n,
            "error": abs(last - p["reference"])}


def burgers_weno_rhs(u, h):
    """The WENO5-JS right-hand side of Burgers' equation (`f = u^2 / 2`) on periodic point values
    with the global Lax-Friedrichs splitting `f^+- = (f +- alpha u) / 2`, `alpha = max |u|` of the
    current data: `F_{i+1/2}` is WENO5 of `f^+` on `i-2 ... i+2` plus WENO5 of `f^-` on the mirrored
    window `i+3 ... i-1` (`np.roll` copies), and `-(F_{i+1/2} - F_{i-1/2}) / h`."""
    import numpy as np
    alpha = np.max(np.abs(u))
    f = u * u / 2
    fp = (f + alpha * u) / 2
    fm = (f - alpha * u) / 2
    F = (weno5_js_window(np.roll(fp, 2), np.roll(fp, 1), fp, np.roll(fp, -1), np.roll(fp, -2))
         + weno5_js_window(np.roll(fm, -3), np.roll(fm, -2), np.roll(fm, -1), fm, np.roll(fm, 1)))
    return -(F - np.roll(F, 1)) / h


def pde_conservation(p):
    """Burgers' equation `u_t + (u^2 / 2)_x = 0` on the periodic `[0, 2 pi)` with `n` nodes
    `x_i = i h`, `h = 2 pi / n`, `u_0 = sin x`, to `t1` by `burgers_weno_rhs` and SSP-RK3 in the
    Shu-Osher form with `steps = ceil(t1 / (cfl h / max |u_0|))` fixed steps (the step of
    `FinDiff.cflStep`). The initial data are built outside the timed call; the checksum is
    `h sum |u_i|`, `evals` the number of right-hand sides (`3 steps`)."""
    import numpy as np
    n = p["args"]["n"]
    t1 = p["args"]["t1"]
    cfl = p["args"]["cfl"]
    h = 6.283185307179586 / n
    u0 = np.sin(h * np.arange(n, dtype=float))
    steps = math.ceil(t1 / (cfl * h / np.max(np.abs(u0))))
    tau = t1 / steps

    def solve():
        u = u0.copy()
        for _ in range(steps):
            u1 = u + tau * burgers_weno_rhs(u, h)
            u2 = 3 / 4 * u + 1 / 4 * (u1 + tau * burgers_weno_rhs(u1, h))
            u = 1 / 3 * u + 2 / 3 * (u2 + tau * burgers_weno_rhs(u2, h))
        return float(h * np.abs(u).sum())
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": 3 * steps,
            "error": abs(last - p["reference"])}


def laplacian2d_matrix(n):
    """`kron(I, T) + kron(T, I)` with `T = tridiag(-1, 2, -1) / h^2`, `h = 1 / (n + 1)`, in CSR."""
    import numpy as np
    import scipy.sparse as sp
    h = 1.0 / (n + 1)
    t = sp.diags([-np.ones(n - 1), 2.0 * np.ones(n), -np.ones(n - 1)], [-1, 0, 1]) / (h * h)
    eye = sp.identity(n)
    return (sp.kron(eye, t) + sp.kron(t, eye)).tocsr()


def cg_counted(p, rhs):
    """`scipy.sparse.linalg.cg` on `laplacian2d_matrix(n)` with `b = rhs(n)`, `x0 = 0`, `rtol` from
    `config`, `atol = 0`; the matrix and `b` are built inside the timed call. The reported value
    is the largest entry of the solution, `evals` the iterations (callback count of an untimed
    run, as the Lean `iterations`)."""
    from scipy.sparse.linalg import cg
    n, rtol = p["args"]["n"], p["config"]["rtol"]

    def solve():
        x, info = cg(laplacian2d_matrix(n), rhs(n), rtol=rtol, atol=0.0)
        return float(x.max()) if info == 0 else float("nan")
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    count = [0]

    def tick(_):
        count[0] += 1
    cg(laplacian2d_matrix(n), rhs(n), rtol=rtol, atol=0.0, callback=tick)
    return {"median_s": median, "min_s": least, "evals": count[0],
            "error": abs(last - p["reference"])}


def pde_poisson2d(p):
    """`-Delta u = 2 pi^2 sin(pi x) sin(pi y)`, `b` the right-hand side at the nodes (`Examples.poisson2D`)."""
    import numpy as np
    return cg_counted(p, lambda n: (2.0 * np.pi ** 2 * sin_sin_grid(n)).ravel())


def pde_cg2d(p):
    """`b = 1`."""
    import numpy as np
    return cg_counted(p, lambda n: np.ones(n * n))


def schrodinger_demo(p):
    """Inverse iteration for `H = -Delta_h / 2 + diag V` with period `1`, `h = 1 / n`,
    `V = cos(2 pi x) + cos(4 pi x)` (the demo potential of `SciLeanExamples/Schrodinger.lean`):
    the fixed shift `sigma = min V - 1`, the start `1`, and `iterations` steps of
    `(H - sigma) y = u`, `u = y / sqrt(h sum y^2)`, then `energy = h sum u (H u)`. The cyclic
    tridiagonal system is solved by `scipy.linalg.solve_banded` on the system without the two
    corners and the Sherman-Morrison correction (the corrected vector `z` is solved for once,
    before the loop). Everything is built inside the timed call, as in the Lean runner."""
    import numpy as np
    from scipy.linalg import solve_banded
    n = p["args"]["n"]
    iterations = p["args"]["iterations"]

    def solve():
        h = 1.0 / n
        x = np.arange(n, dtype=float) * h
        V = np.cos(2 * np.pi * x) + np.cos(4 * np.pi * x)
        sigma = V.min() - 1.0
        off = -0.5 / (h * h)
        diag = 1.0 / (h * h) + (V - sigma)
        # cyclic = T + u v^T (Sherman-Morrison), gamma = -diag[0]
        gamma = -diag[0]
        d = diag.copy()
        d[0] -= gamma
        d[-1] -= off * off / gamma
        ab = np.zeros((3, n))
        ab[0, 1:] = off
        ab[1, :] = d
        ab[2, :-1] = off
        w = np.zeros(n)
        w[0] = gamma
        w[-1] = off
        z = solve_banded((1, 1), ab, w)
        vz = z[0] + off / gamma * z[-1]
        u = np.ones(n)
        u = u / np.sqrt(h * (u @ u))
        for _ in range(iterations):
            y = solve_banded((1, 1), ab, u)
            y = y - (y[0] + off / gamma * y[-1]) / (1.0 + vz) * z
            u = y / np.sqrt(h * (y @ y))
        Hu = -0.5 * (np.roll(u, 1) - 2 * u + np.roll(u, -1)) / (h * h) + V * u
        return float(h * (u @ Hu))
    median, least, last = time_runs(p["repetitions"], solve, lambda x: x)
    return {"median_s": median, "min_s": least, "evals": iterations,
            "error": abs(last - p["reference"])}


CATALOGUE = {
    ("Roots.bisection", "cos_minus_x"): roots_bisection,
    ("Roots.brent", "cos_minus_x"): roots_brent,
    ("Roots.secant", "cos_minus_x"): roots_secant,
    ("Roots.newton", "cos_minus_x"): roots_newton,
    ("Roots.newtonSystem", "circle_line"): roots_system,
    ("Quad.integrate", "exp_neg_sq"): quad_adaptive,
    ("Quad.integrateOn", "exp_neg_sq"): quad_infinite,
    ("Quad.integrate", "moments"): quad_vector,
    ("Quad.Rule.gaussLegendre", "exp"): quad_gauss,
    ("Quad.Rule.composite", "exp"): quad_composite,
    ("LinearAlgebra.LU.factor", "diag_dominant"): linalg_lu,
    ("LinearAlgebra.lstsq", "diag_dominant_tall"): linalg_qr,
    ("LinearAlgebra.schur", "dense_nonsymmetric"): linalg_eigen,
    ("LinearAlgebra.svd", "dense_rect"): linalg_svd,
    ("LinearAlgebra.lanczosCoeffs", "laplacian1d"): linalg_eigen_iterative,
    ("LinearAlgebra.cg", "laplacian1d"): linalg_iterative,
    ("LinearAlgebra.gmres", "convection1d"): linalg_iterative_gmres,
    ("FinDiff.Derivatives.gradient", "rosenbrock_chain"): diff_gradient,
    ("FinDiff.Derivatives.jacobian", "broyden_tridiagonal"): diff_jacobian,
    ("FinDiff.laplacian2D", "sin_sin_grid"): pde_operators,
    ("Examples.poisson2D", "sin_sin"): pde_poisson2d,
    ("LinearAlgebra.cgInPlace", "laplacian2d"): pde_cg2d,
    ("FinDiff.reconstruct", "sin_cells_periodic"): pde_weno,
    ("Examples.Schrodinger.groundState", "demo_potential"): schrodinger_demo,
    ("FinDiff.rhsInPlace", "burgers_sin_periodic"): pde_conservation,
    ("FinDiff.Compact.applyPeriodic", "sin_periodic"): pde_compact,
    ("Interp.interp1D.linear", "sin_uniform"): interp_linear,
    ("Interp.interp1D.cubicSpline", "sin_uniform"): interp_spline,
    ("Interp.interp1D.lagrange", "sin_chebyshev"): interp_lagrange,
    ("Interp.Interp2D.eval", "sin_sin_grid"): interp_grid2d,
    ("Optim.minimize1D", "quad_plus_sin"): optim_1d,
    ("Optim.nelderMead", "rosenbrock"): optim_neldermead,
    ("Optim.minimizeBFGS", "rosenbrock"): optim_bfgs,
    ("Optim.minimize.lbfgs", "rosenbrock"): optim_lbfgs,
    ("Optim.minimize.lbfgs", "rosenbrock_chain"): optim_lbfgs_large,
    ("Optim.minimizeNewton", "rosenbrock"): optim_newton,
    ("ODE.solve", "lotka_volterra"): ode_explicit(lotka_volterra_rhs),
    ("ODE.solve", "van_der_pol"): ode_explicit(van_der_pol_rhs),
    ("ODE.solve", "decay"): ode_explicit(decay_rhs),
    ("ODE.solveFinalInPlace", "heat1d"): ode_heat,
}


def output_line(pid, status, repetitions=None, measurement=None, message=None):
    m = measurement or {}
    line = {
        "id": pid,
        "runner": RUNNER,
        "status": status,
        "median_s": m.get("median_s"),
        "min_s": m.get("min_s"),
        "evals": m.get("evals"),
        "error": m.get("error"),
        "repetitions": repetitions,
    }
    if message is not None:
        line["message"] = message
    return line


def run_file(path):
    """Run one problem file and return its output line."""
    try:
        problem = json.loads(path.read_text())
        missing = [k for k in FIELDS if k not in problem]
        if missing:
            raise ValueError("missing fields: " + ", ".join(missing))
    except (OSError, ValueError) as e:
        return output_line(path.stem, "error", message=str(e))
    key = (problem["entry"], problem["function"])
    if key not in CATALOGUE:
        return output_line(problem["id"], "unsupported", problem["repetitions"])
    try:
        m = CATALOGUE[key](problem)
        return output_line(problem["id"], "ok", problem["repetitions"], m)
    except Exception as e:  # report and go on with the next problem
        return output_line(problem["id"], "error", problem["repetitions"], message=str(e))


def main(argv):
    directory = Path(argv[1] if len(argv) > 1 else DEFAULT_DIR)
    if not directory.is_dir():
        print(f"run_scipy: {directory} is not a directory", file=sys.stderr)
        return 1
    for path in sorted(directory.glob("*.json"), key=lambda p: p.name):
        print(json.dumps(run_file(path)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
