#!/usr/bin/env python3
"""SciPy runner of the benchmark problems: `python3 run_scipy.py [DIR]`.

Reads every `*.json` in DIR (default `SciLeanRebornTests/bench/problems`), sorted by file name, and
prints one JSON line per problem; the schema and the output line are documented in `README.md`.
Only the standard library is imported at top level; scipy is imported inside the catalogue
entries. The catalogue holds the five root-finding rows (`optimize.bisect`, `brentq`, `newton`
without and with `fprime`, `fsolve`) and the five quadrature rows (`integrate.quad` finite and with
infinite limits, `quad_vec`, `special.roots_legendre`, `integrate.trapezoid`/`simpson`); any other
problem is reported as `unsupported`.
"""
import json
import math
import statistics
import sys
import time
from pathlib import Path

RUNNER = "scipy"
DEFAULT_DIR = "SciLeanRebornTests/bench/problems"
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


# The runnable problems by (entry, function). Each entry takes the parsed problem and returns
# {"median_s", "min_s", "evals", "error"}; it imports scipy itself. Tolerances: `bisect`, `brentq`
# and `newton` take `xtol`/`rtol` (`newton`'s `tol` is the absolute one); `fsolve` has only a
# relative `xtol`, which gets the problem's `rtol`.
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
