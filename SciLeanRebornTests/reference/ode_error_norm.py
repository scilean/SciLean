"""Prediction for the review of the generalization plan's Q3 (computed 2026-10-21, SciPy 1.16.2,
NumPy 2.3.3): what SciPy's RK45 and RK23 do when the component-wise WRMS error test is replaced by
a normwise one, as `ErrorNorm.normwise` of the skeleton would do at `R^[I]`.

The error ratio of an attempt (and the `d0`, `d1`, `d2` of the initial step) is `ratio(mode, ...)`:
- `wrms`: SciPy's own test, `‖e / (atol + rtol · max(|y|, |y_new|))‖₂ / √n` (`ErrorNorm.wrms`, the
  default at `R^[I]`, so every existing test keeps its numbers);
- `l2`: `‖e‖₂ / (atol + rtol · max(‖y‖₂, ‖y_new‖₂))` (`ErrorNorm.normwise` with the Euclidean
  `rnorm` of `R^[I]`);
- `rms`: the normwise test with `N(v) = ‖v‖₂ / √n` (the norm of an RMS type synonym), which is
  `‖e‖₂ / (√n · atol + rtol · max(‖y‖₂, ‖y_new‖₂))`.
`RK45`/`RK23` subclasses copy SciPy 1.16.2's `RungeKutta._step_impl` and `select_initial_step` with
the ratio pluggable (and count the rejected attempts); they go through `solve_ivp`, so events and
dense output work. Self-check: mode `wrms` reproduces stock `solve_ivp` exactly (nfev, steps,
`y(t1)` bitwise, event times, dense output) on every problem; the script exits 1 otherwise. For
`n = 1` the three modes coincide. The problems are those of `plan_values.py` (initial steps, the
`solve_ivp` rows, the Lotka-Volterra event and dense output, the one-step error of
`Examples.lotkaVolterraErrorNorm`, heat), the adaptive tests of `SciLeanRebornTests/ODE.lean` that
quote or assert numbers (`testErrorNorm`, `testSolveFinal`, `testHeat`, `testHeatMemory`, the
bouncing ball and the events of `testSolveUntil`, `testEvalError`) and the bench rows
`ode.explicit*` (their errors against the rows' `reference`/`tol`). The table of the
generalization plan's `### Q3: the normwise error test` is taken from this output.

Run: python3 -I SciLeanRebornTests/reference/ode_error_norm.py
"""
import sys

import numpy as np
import scipy
from scipy import optimize
from scipy.integrate import solve_ivp
from scipy.integrate._ivp import rk as _rk
from scipy.integrate._ivp.common import norm as rms_norm
from scipy.integrate._ivp.common import select_initial_step as stock_select_initial_step

MODES = ("wrms", "l2", "rms")
FAILURES = []


def check(cond, what):
    if not cond:
        FAILURES.append(what)
        print("SELF-CHECK FAILED:", what)


# Error ratios


def ratio(mode, e, y, y_new, rtol, atol):
    """The error ratio of `e` at the states `y`, `y_new`; the step is accepted iff it is `< 1`."""
    if mode == "wrms":
        # SciPy's expressions verbatim (`RungeKutta._step_impl`, `_estimate_error_norm`)
        scale = atol + np.maximum(np.abs(y), np.abs(y_new)) * rtol
        return rms_norm(e / scale)
    if mode == "l2":
        nrm = np.linalg.norm
    elif mode == "rms":
        def nrm(v):
            return np.linalg.norm(v) / np.sqrt(v.size)
    else:
        raise ValueError(mode)
    return nrm(e) / (atol + rtol * max(nrm(y), nrm(y_new)))


def select_initial_step(mode, fun, t0, y0, t_bound, max_step, f0, direction, order, rtol, atol):
    """SciPy 1.16.2's `select_initial_step` with `d0`, `d1`, `d2` by `ratio(mode, ·, y0, y0)` (the
    library's `d0 = errorNorm cfg x0 x0 x0`, `refInitialStep` in `SciLeanRebornTests/ODE.lean`)."""
    if y0.size == 0:
        return np.inf
    interval_length = abs(t_bound - t0)
    if interval_length == 0.0:
        return 0.0
    d0 = ratio(mode, y0, y0, y0, rtol, atol)
    d1 = ratio(mode, f0, y0, y0, rtol, atol)
    if d0 < 1e-5 or d1 < 1e-5:
        h0 = 1e-6
    else:
        h0 = 0.01 * d0 / d1
    h0 = min(h0, interval_length)
    y1 = y0 + h0 * direction * f0
    f1 = fun(t0 + h0 * direction, y1)
    d2 = ratio(mode, f1 - f0, y0, y0, rtol, atol) / h0
    if d1 <= 1e-15 and d2 <= 1e-15:
        h1 = max(1e-6, h0 * 1e-3)
    else:
        h1 = (0.01 / max(d1, d2)) ** (1 / (order + 1))
    return min(100 * h0, h1, interval_length, max_step)


# Solver classes

LAST = []  # the solver object of the latest run (`solve_ivp` does not return it)


class _PluggableNorm:
    """Mixin over `RK45`/`RK23`: the error ratio and the initial step by `ratio(self.mode, ...)`."""
    mode = "wrms"

    def __init__(self, fun, t0, y0, t_bound, max_step=np.inf, rtol=1e-3, atol=1e-6,
                 vectorized=False, first_step=None, **extraneous):
        auto = first_step is None and t_bound != t0
        if auto:
            first_step = abs(t_bound - t0)  # a valid dummy, replaced below; no `fun` call
        super().__init__(fun, t0, y0, t_bound, max_step=max_step, rtol=rtol, atol=atol,
                         vectorized=vectorized, first_step=first_step, **extraneous)
        if auto:
            # through `self.fun`, so the probe is counted in `nfev` as in SciPy
            self.h_abs = select_initial_step(
                self.mode, self.fun, self.t, self.y, t_bound, max_step, self.f, self.direction,
                self.error_estimator_order, self.rtol, self.atol)
        self.n_accepted = 0
        self.n_rejected = 0
        LAST[:] = [self]

    def _step_impl(self):
        # SciPy 1.16.2 `RungeKutta._step_impl`, with `error_norm` by `ratio` and the counters
        t = self.t
        y = self.y

        max_step = self.max_step
        rtol = self.rtol
        atol = self.atol

        min_step = 10 * np.abs(np.nextafter(t, self.direction * np.inf) - t)

        if self.h_abs > max_step:
            h_abs = max_step
        elif self.h_abs < min_step:
            h_abs = min_step
        else:
            h_abs = self.h_abs

        step_accepted = False
        step_rejected = False

        while not step_accepted:
            if h_abs < min_step:
                return False, self.TOO_SMALL_STEP

            h = h_abs * self.direction
            t_new = t + h

            if self.direction * (t_new - self.t_bound) > 0:
                t_new = self.t_bound

            h = t_new - t
            h_abs = np.abs(h)

            y_new, f_new = _rk.rk_step(self.fun, t, y, self.f, h, self.A,
                                       self.B, self.C, self.K)
            error_norm = ratio(self.mode, self._estimate_error(self.K, h), y, y_new, rtol, atol)

            if error_norm < 1:
                if error_norm == 0:
                    factor = _rk.MAX_FACTOR
                else:
                    factor = min(_rk.MAX_FACTOR,
                                 _rk.SAFETY * error_norm ** self.error_exponent)

                if step_rejected:
                    factor = min(1, factor)

                h_abs *= factor

                step_accepted = True
            else:
                h_abs *= max(_rk.MIN_FACTOR,
                             _rk.SAFETY * error_norm ** self.error_exponent)
                step_rejected = True
                self.n_rejected += 1

        self.n_accepted += 1
        self.h_previous = h
        self.y_old = y

        self.t = t_new
        self.y = y_new

        self.h_abs = h_abs
        self.f = f_new

        return True, None


STOCK = {"RK45": _rk.RK45, "RK23": _rk.RK23}
PER_ATTEMPT = {"RK45": 6, "RK23": 3}
SOLVERS = {(m, mode): type(f"{m}_{mode}", (_PluggableNorm, base), {"mode": mode})
           for m, base in STOCK.items() for mode in MODES}


# Runs and the self-check

COUNTS = []  # (id, method, {mode: (accepted, rejected, nfev)})
VALUES = []  # (id, what, {mode: value})
RESULTS = {}  # (id, method) -> ({mode: result}, reference, scale) of the `solve_ivp` rows


def fmt(v, digits=12):
    return f"{float(v):.{digits}g}"


def fmt_vec(v, digits=12):
    v = np.atleast_1d(v)
    return "[" + ", ".join(fmt(c, digits) for c in v) + "]"


def header(pid, desc, n):
    print(f"\n## {pid}: {desc}, n={n}")


def run(pid, method, fun, t_span, y0, rtol, atol, show=None, **kw):
    """All modes of one (problem, method), checked against stock `solve_ivp`; one line per mode.
    `show(r)` is the printed state summary (default `y(t1)`). Returns {mode: result}."""
    y0 = np.asarray(y0, dtype=float)
    n = y0.size
    show = show or (lambda r: "y(t1) " + fmt_vec(r.y[:, -1]))
    stock = solve_ivp(fun, t_span, y0, method=method, rtol=rtol, atol=atol, **kw)
    offset = 1 if kw.get("first_step") is not None else 2
    stock_rej = (stock.nfev - offset) // PER_ATTEMPT[method] - (len(stock.t) - 1)
    out, counts = {}, {}
    for mode in MODES:
        r = solve_ivp(fun, t_span, y0, method=SOLVERS[(method, mode)], rtol=rtol, atol=atol, **kw)
        s = LAST[0]
        acc = len(r.t) - 1
        check(s.n_accepted == acc, f"{pid} {method} {mode}: accepted counter {s.n_accepted}, "
                                   f"len(t) - 1 = {acc}")
        check(r.nfev == offset + PER_ATTEMPT[method] * (acc + s.n_rejected),
              f"{pid} {method} {mode}: nfev {r.nfev} is not the attempt formula")
        if mode == "wrms":
            tag = f"{pid} {method} wrms vs stock"
            check(r.status == stock.status, f"{tag}: status {r.status} / {stock.status}")
            check(r.nfev == stock.nfev, f"{tag}: nfev {r.nfev} / {stock.nfev}")
            check(len(r.t) == len(stock.t), f"{tag}: len(t) {len(r.t)} / {len(stock.t)}")
            check(np.array_equal(r.y[:, -1], stock.y[:, -1]), f"{tag}: y(t1) not bitwise")
            check(s.n_rejected == stock_rej, f"{tag}: rejected {s.n_rejected} / {stock_rej}")
            if stock.t_events is not None:
                check(len(r.t_events) == len(stock.t_events) and
                      all(np.array_equal(a, b) for a, b in zip(r.t_events, stock.t_events)),
                      f"{tag}: event times")
            if stock.sol is not None:
                check(np.array_equal(r.sol(7.5), stock.sol(7.5)), f"{tag}: sol(7.5)")
        counts[mode] = (acc, s.n_rejected, r.nfev)
        out[mode] = r
        print(f"{pid:8} {method} {mode:4} n={n} acc {acc:5d} rej {s.n_rejected:4d} "
              f"nfev {r.nfev:6d} {show(r)}")
    COUNTS.append((pid, method, counts))
    return out


def lotka_volterra(t, u):
    return [1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]]


def van_der_pol(t, u):
    return [u[1], (1 - u[0] ** 2) * u[1] - u[0]]


def x_decay(t, u):
    return [-2 * t * u[0] ** 2]


def pendulum(t, u):
    return [u[1], -np.sin(u[0]) + np.cos(t)]


def decay(t, u):
    return [-u[0]]


def heat_setup(n):
    """`heat_setup` of `plan_values.py`: `u_t = u_xx` on (0, 1), n interior nodes, zero Dirichlet
    values, `u0 = sin(pi x) + sin(3 pi x) / 2`."""
    dx = 1.0 / (n + 1)
    xs = (np.arange(n) + 1) * dx
    lam = lambda k: 4.0 / dx**2 * np.sin(k * np.pi * dx / 2) ** 2  # noqa: E731
    u0 = np.sin(np.pi * xs) + 0.5 * np.sin(3 * np.pi * xs)

    def rhs(t, u):
        p = np.zeros(n + 2)
        p[1:-1] = u
        return (p[:-2] - 2 * u + p[2:]) / dx**2

    return dx, xs, lam, u0, rhs


print(f"SciPy {scipy.__version__}, NumPy {np.__version__} (written against 1.16.2 / 2.3.3)")
print("Line: id method mode n accepted rejected nfev, then the state (old = wrms, new = l2/rms)")

# 1. `select_initial_step` (order 4 = RK45, max_step = inf), the cases of `plan_values.py`
for pid, desc, fun, t0, t1, u0, rtol, atol in [
        ("IS-LV", "select_initial_step Lotka-Volterra [0, 15] from (10, 5), 1e-8/1e-8",
         lotka_volterra, 0.0, 15.0, [10.0, 5.0], 1e-8, 1e-8),
        ("IS-VdP", "select_initial_step Van der Pol mu=1 [0, 20] from (2, 0), 1e-3/1e-6",
         van_der_pol, 0.0, 20.0, [2.0, 0.0], 1e-3, 1e-6),
        ("IS-LVb", "select_initial_step Lotka-Volterra backward [15, 0], 1e-8/1e-8",
         lotka_volterra, 15.0, 0.0, [10.0, 5.0], 1e-8, 1e-8)]:
    u0 = np.array(u0)
    f0 = np.array(fun(t0, u0))
    direction = 1.0 if t1 > t0 else -1.0
    header(pid, desc, u0.size)
    hs = {}
    for mode in MODES:
        hs[mode] = select_initial_step(mode, lambda t, y: np.array(fun(t, y)), t0, u0, t1,
                                       np.inf, f0, direction, 4, rtol, atol)
        print(f"{pid:8} RK45 {mode:4} n={u0.size} |h| {float(hs[mode])!r}")
    stock_h = stock_select_initial_step(lambda t, y: np.array(fun(t, y)), t0, u0, t1, np.inf,
                                        f0, direction, 4, rtol, atol)
    check(hs["wrms"] == stock_h, f"{pid}: wrms |h| {hs['wrms']!r} / stock {stock_h!r}")
    VALUES.append((pid, "|h|", hs))

# 2. The `solve_ivp` rows of `plan_values.py`
for pid, desc, fun, t0, t1, u0, rtol, atol in [
        ("LV8", "Lotka-Volterra [0, 15] rtol=atol=1e-8", lotka_volterra, 0.0, 15.0,
         [10.0, 5.0], 1e-8, 1e-8),
        ("LVd", "Lotka-Volterra [0, 15] defaults", lotka_volterra, 0.0, 15.0, [10.0, 5.0],
         1e-3, 1e-6),
        ("LVb8", "Lotka-Volterra backward [15, 0] rtol=atol=1e-8", lotka_volterra, 15.0, 0.0,
         [10.0, 5.0], 1e-8, 1e-8),
        ("VdPd", "Van der Pol mu=1 [0, 20] defaults", van_der_pol, 0.0, 20.0, [2.0, 0.0],
         1e-3, 1e-6),
        ("VdP6", "Van der Pol mu=1 [0, 20] rtol=1e-6 atol=1e-9", van_der_pol, 0.0, 20.0,
         [2.0, 0.0], 1e-6, 1e-9),
        ("XDd", "x' = -2 t x^2 [0, 2] defaults", x_decay, 0.0, 2.0, [1.0], 1e-3, 1e-6),
        ("XD8", "x' = -2 t x^2 [0, 2] rtol=1e-8 atol=1e-10", x_decay, 0.0, 2.0, [1.0],
         1e-8, 1e-10)]:
    header(pid, desc, len(u0))
    # `testSolveSciPy`: the error against DOP853 at 1e-13 (or the exact 1/5) in units of
    # `scale = atol + rtol * max |ref|` (the test bounds it by 600 for dopri5)
    if fun is x_decay:
        ref = np.array([0.2])
    else:
        ref = solve_ivp(fun, (t0, t1), u0, method="DOP853", rtol=1e-13, atol=1e-13).y[:, -1]
    scale = atol + rtol * np.max(np.abs(ref))
    for method in ("RK45", "RK23"):
        rs = run(pid, method, fun, (t0, t1), u0, rtol, atol,
                 show=lambda r, ref=ref, scale=scale: "y(t1) " + fmt_vec(r.y[:, -1], 9) +
                 f" e/scale {np.max(np.abs(r.y[:, -1] - ref)) / scale:.3g}")
        RESULTS[(pid, method)] = (rs, ref, scale)


# 3. The Lotka-Volterra event u1 = 9 (`Examples.lotkaVolterraEvent`), RK45, terminal
def lv_event(t, y):
    return y[1] - 9


lv_event.terminal = True


def show_event(r):
    return "t_event " + (repr(float(r.t_events[0][0])) if r.t_events[0].size else "none")


for pid, desc, rtol, atol in [("EV-LVd", "Lotka-Volterra event u1 = 9, defaults", 1e-3, 1e-6),
                              ("EV-LV8", "Lotka-Volterra event u1 = 9, rtol=atol=1e-8",
                               1e-8, 1e-8)]:
    header(pid, desc, 2)
    rs = run(pid, "RK45", lotka_volterra, (0.0, 15.0), [10.0, 5.0], rtol, atol, show=show_event,
             events=lv_event)
    VALUES.append((pid, "t_event", {m: float(r.t_events[0][0]) for m, r in rs.items()}))

# 4. The dense output (`Examples.lotkaVolterraAt`): RK45 rtol=atol=1e-8, sol(7.5)
header("DENSE", "Lotka-Volterra [0, 15] dense output, RK45 rtol=atol=1e-8, sol(7.5)", 2)
rs = run("DENSE", "RK45", lotka_volterra, (0.0, 15.0), [10.0, 5.0], 1e-8, 1e-8,
         show=lambda r: "sol(7.5) " + fmt_vec(r.sol(7.5)), dense_output=True)
VALUES.append(("DENSE", "sol(7.5)[0]", {m: float(r.sol(7.5)[0]) for m, r in rs.items()}))

# 5. The one-step error ratio of `Examples.lotkaVolterraErrorNorm`: `rk_step` RK45, h = 0.01
# from (10, 5), defaults (the sign of SciPy's estimate is irrelevant to the norms)
header("STEP", "Lotka-Volterra one RK45 step h = 0.01 from (10, 5), error ratio at defaults", 2)
y0 = np.array([10.0, 5.0])
K = np.empty((_rk.RK45.n_stages + 1, 2))
y1, _ = _rk.rk_step(lambda t, y: np.array(lotka_volterra(t, y)), 0.0, y0,
                    np.array(lotka_volterra(0.0, y0)), 0.01, _rk.RK45.A, _rk.RK45.B, _rk.RK45.C, K)
err = 0.01 * (K.T @ _rk.RK45.E)
vals = {m: ratio(m, err, y0, y1, 1e-3, 1e-6) for m in MODES}
for m in MODES:
    print(f"{'STEP':8} RK45 {m:4} n=2 ratio {float(vals[m])!r}")
scale = 1e-6 + 1e-3 * np.maximum(np.abs(y0), np.abs(y1))
plan = float(np.linalg.norm(err / scale) / np.sqrt(2))
check(abs(vals["wrms"] - plan) <= 1e-15 * plan, f"STEP: wrms {vals['wrms']!r} / {plan!r}")
VALUES.append(("STEP", "ratio", vals))

# 6. The `errorNorm` unit cases of `testErrorNorm` (rtol = 1e-3, atol = 1e-6)
x = np.array([1.0, -2.0, 0.5])
xn = np.array([1.5, -1.0, -0.25])
e = np.array([1e-3, -2e-3, 5e-4])
for pid, desc, ev in [("UNIT", "testErrorNorm (rtol 1e-3, atol 1e-6), err=(1e-3,-2e-3,5e-4)", e),
                      ("UNIT0", "testErrorNorm (rtol 1e-3, atol 1e-6), err = 0", np.zeros(3))]:
    header(pid, desc, 3)
    vals = {m: ratio(m, ev, x, xn, 1e-3, 1e-6) for m in MODES}
    for m in MODES:
        print(f"{pid:8} --   {m:4} n=3 ratio {float(vals[m])!r}")
    VALUES.append((pid, "ratio", vals))
    if pid == "UNIT":
        check(abs(vals["wrms"] - 0.9016402019834) <= 1e-12,
              f"UNIT: wrms {vals['wrms']!r}, the test's literal 0.9016402019834")
    else:
        check(all(v == 0 for v in vals.values()), "UNIT0: a nonzero ratio")

# 7. `testSolveFinal`: the forced pendulum and the decay, RK45 (= dopri5), three configurations,
# against the counts quoted in its docstring (a disagreement is a finding, not a failure)
QUOTED = {("PEN", "d"): (12, 4), ("PEN", "6"): (37, 3), ("PEN", "6h1"): (36, 4),
          ("DEC", "d"): (7, 0), ("DEC", "6"): (16, 0), ("DEC", "6h1"): (15, 1)}
COMPARE = []
for name, desc, fun, t1, u0 in [("PEN", "forced pendulum [0, 10] from (0.5, -0.3)", pendulum,
                                 10.0, [0.5, -0.3]),
                                ("DEC", "x' = -x [0, 5] from 1", decay, 5.0, [1.0])]:
    for cname, cdesc, rtol, atol, kw in [("d", "defaults", 1e-3, 1e-6, {}),
                                         ("6", "1e-6", 1e-6, 1e-6, {}),
                                         ("6h1", "1e-6, first_step=1", 1e-6, 1e-6,
                                          {"first_step": 1.0})]:
        pid = f"{name}-{cname}"
        header(pid, f"testSolveFinal {desc}, {cdesc}", len(u0))
        run(pid, "RK45", fun, (0.0, t1), u0, rtol, atol, **kw)
        acc, rej, _ = COUNTS[-1][2]["wrms"]
        q = QUOTED[(name, cname)]
        COMPARE.append((pid, (acc, rej), q))
        print(f"{pid:8} RK45 wrms vs testSolveFinal docstring (dopri5): {acc}/{rej} vs "
              f"{q[0]}/{q[1]} {'agree' if (acc, rej) == q else 'DISAGREE'}")

# 8. Heat (`heat_setup`): n = 2001 to t1 = 1e-5 (the test, 30/7/224) and to 1e-3 (the bench row
# `ode.explicit.heat`), RK45 rtol 1e-6 atol 1e-9; n = 51 with the terminal event u_mid = 1/4
# (the test asserts the max error against the exact semi-discrete solution <= 3e-7)
for pid, n, t1 in [("HEAT-5", 2001, 1e-5), ("HEAT-3", 2001, 1e-3)]:
    _, xs, lam, u0, rhs = heat_setup(n)
    exact = (np.exp(-lam(1) * t1) * np.sin(np.pi * xs) +
             0.5 * np.exp(-lam(3) * t1) * np.sin(3 * np.pi * xs))
    header(pid, f"heat [0, {t1}], RK45 rtol=1e-6 atol=1e-9, middle value", n)
    rs = run(pid, "RK45", rhs, (0.0, t1), u0, 1e-6, 1e-9,
             show=lambda r, n=n, exact=exact: "u_mid " + repr(float(r.y[n // 2, -1])) +
             f" max err {np.max(np.abs(r.y[:, -1] - exact)):.3g}")
    VALUES.append((pid, "u_mid", {m: float(r.y[n // 2, -1]) for m, r in rs.items()}))
    VALUES.append((pid, "max error", {m: float(np.max(np.abs(r.y[:, -1] - exact)))
                                      for m, r in rs.items()}))

n_ev = 51
_, _, lam, u0, rhs = heat_setup(n_ev)


def heat_event(t, u):
    return u[n_ev // 2] - 0.25


heat_event.terminal = True
t_exact = optimize.brentq(lambda t: np.exp(-lam(1) * t) - 0.5 * np.exp(-lam(3) * t) - 0.25,
                          0.0, 1.0, xtol=1e-16, rtol=1e-15)
header("HEAT-EV", "heat [0, 1] terminal event u_mid = 1/4, RK45 rtol=1e-6 atol=1e-9", n_ev)
print(f"HEAT-EV  semi-discrete exact event time {t_exact!r}")
rs = run("HEAT-EV", "RK45", rhs, (0.0, 1.0), u0, 1e-6, 1e-9,
         show=lambda r: show_event(r) + " u_mid " + fmt(r.y[n_ev // 2, -1]), events=heat_event)
VALUES.append(("HEAT-EV", "t_event", {m: float(r.t_events[0][0]) for m, r in rs.items()}))
VALUES.append(("HEAT-EV", "|t - exact|", {m: abs(float(r.t_events[0][0]) - t_exact)
                                          for m, r in rs.items()}))

# 9. `testHeatMemory` (a): the adaptive runs at n = 4000, h = 0.4 dx^2, to 1000 h and 10^4 h with
# the tolerances of `Examples.heat` (its docstring quotes 464 and 4812 accepted steps)
n_mem = 4000
dx_mem, _, _, u0, rhs = heat_setup(n_mem)
for pid, k in [("MEM-1e3", 1000), ("MEM-1e4", 10000)]:
    t1 = k * 0.4 * dx_mem**2
    header(pid, f"testHeatMemory heat [0, {k} h], h = 0.4 dx^2, RK45 rtol=1e-6 atol=1e-9", n_mem)
    run(pid, "RK45", rhs, (0.0, t1), u0, 1e-6, 1e-9,
        show=lambda r: "u_mid " + fmt(r.y[n_mem // 2, -1]))


# 10. Events of `testSolveUntil` with RK45 (= dopri5) at the defaults
def osc(t, u):
    return [u[1], -u[0]]


def ball(t, u):
    return [u[1], -9.81]


def ball_event(t, u):
    return u[0]


ball_event.terminal = True
ball_event.direction = -1  # a restart at height 0 going up does not stop (the Lean rule)
T1 = np.sqrt(2 * 10 / 9.81)
times = [T1, T1 + 1.8 * T1, T1 + 1.8 * T1 + 1.62 * T1]
starts = [(0.0, [10.0, 0.0]), (T1, [0.0, 0.9 * 9.81 * T1]),
          (T1 + 1.8 * T1, [0.0, 0.81 * 9.81 * T1])]
for k, ((t0, x0), tk) in enumerate(zip(starts, times)):
    # restarted from the exact impact (the test restarts from its located one)
    pid = f"BALL-{k + 1}"
    header(pid, f"testBouncingBall bounce {k + 1}, t0 = {t0:.6g}, event height = 0 "
           "(test: 6 steps, 38 evals)", 2)
    rs = run(pid, "RK45", ball, (t0, 100.0), x0, 1e-3, 1e-6, events=ball_event,
             show=lambda r, tk=tk: show_event(r) + f" |dt| {abs(r.t_events[0][0] - tk):.2g}")


def osc_event(t, u):
    return u[0]


osc_event.terminal = True
header("EV-OSCb", "testUntilBackward oscillator (1, 0) on [0, -5], event u0 = 0 "
       "(test: 5 steps)", 2)
rs = run("EV-OSCb", "RK45", osc, (0.0, -5.0), [1.0, 0.0], 1e-3, 1e-6, events=osc_event,
         show=lambda r: show_event(r) + f" |t + pi/2| {abs(r.t_events[0][0] + np.pi / 2):.2g}")
VALUES.append(("EV-OSCb", "|t + pi/2|", {m: abs(float(r.t_events[0][0]) + np.pi / 2)
                                          for m, r in rs.items()}))


def pen_event(t, u):
    return u[0] - 0.2


pen_event.terminal = True
for pid, rtol, atol in [("EV-PENd", 1e-3, 1e-6), ("EV-PEN6", 1e-6, 1e-6)]:
    header(pid, f"testUntilEvent/Evals pendulum, event u0 = 0.2, rtol {rtol} atol {atol}", 2)
    run(pid, "RK45", pendulum, (0.0, 10.0), [0.5, -0.3], rtol, atol, events=pen_event,
        show=show_event)

# 11. `testEvalError`: the harmonic oscillator (cos t, -sin t) on [0, 5], RK45 at the defaults and
# at 1e-8 (the test measures its own Hermite dense output; here: the steps and the final error)
for pid, rtol, atol in [("OSCd", 1e-3, 1e-6), ("OSC8", 1e-8, 1e-8)]:
    header(pid, f"testEvalError oscillator [0, 5] from (1, 0), rtol {rtol} atol {atol}", 2)
    run(pid, "RK45", osc, (0.0, 5.0), [1.0, 0.0], rtol, atol,
        show=lambda r: "max err " +
        f"{np.max(np.abs(r.y[:, -1] - [np.cos(5.0), -np.sin(5.0)])):.3g}")

# 12. The bench rows `ode.explicit*` (`SciLeanRebornTests/bench/problems`): the error the bench
# reports (max norm of the final state, or the middle node) against the row's `reference`/`tol`
print()
for bid, key, ref, tol in [("ode.explicit", ("LV8", "RK45"),
                            [0.7137513780977714, 0.07540779624079567], 1e-6),
                           ("ode.explicit.vdp", ("VdP6", "RK45"),
                            [2.0081497621749382, -0.042508875273136626], 1e-4),
                           ("ode.explicit.decay", ("XD8", "RK45"), [0.2], 1e-8)]:
    rs = RESULTS[key][0]
    errs = {m: float(np.max(np.abs(r.y[:, -1] - ref))) for m, r in rs.items()}
    VALUES.append((key[0], "bench error", errs))
    for m in MODES:
        print(f"{bid:18} {key[0]:5} {m:4} error {errs[m]:.3g} (tol {tol:g}) "
              f"{'ok' if errs[m] <= tol else 'ABOVE TOL'}")
HEAT_REF = 0.5326766831053885
heat3 = [v for pid, what, v in VALUES if pid == "HEAT-3" and what == "u_mid"][0]
errs = {m: abs(heat3[m] - HEAT_REF) for m in MODES}
VALUES.append(("HEAT-3", "bench error", errs))
for m in MODES:
    print(f"{'ode.explicit.heat':18} HEAT-3 {m:4} error {errs[m]:.3g} (tol 2e-07) "
          f"{'ok' if errs[m] <= 2e-7 else 'ABOVE TOL'}")

# Summary
print("\n# Summary: accepted/rejected/nfev (old = wrms, new = l2, rms)")
print(f"{'id':8} {'meth':4} | {'wrms':>16} | {'l2':>16} | {'rms':>16} | nfev l2/wrms rms/wrms")
for pid, method, c in COUNTS:
    cells = " | ".join(f"{'/'.join(str(v) for v in c[m]):>16}" for m in MODES)
    rl2, rrms = (c[m][2] / c["wrms"][2] for m in ("l2", "rms"))
    print(f"{pid:8} {method} | {cells} | {rl2:.2f} {rrms:.2f}")
print("\n# Summary: values")
print(f"{'id':8} {'value':11} | {'wrms':>19} | {'l2':>19} | {'rms':>19}")
for pid, what, v in VALUES:
    print(f"{pid:8} {what:11} | " + " | ".join(f"{v[m]:19.12g}" for m in MODES))
print("\n# testSolveFinal docstring vs wrms (accepted/rejected)")
for pid, got, q in COMPARE:
    print(f"{pid:8} wrms {got[0]}/{got[1]} docstring {q[0]}/{q[1]}: "
          f"{'agree' if got == q else 'DISAGREE'}")

if FAILURES:
    print(f"\nself-check: {len(FAILURES)} FAILURES")
    sys.exit(1)
print("\nself-check: mode wrms reproduces stock solve_ivp RK45/RK23 on every problem")
