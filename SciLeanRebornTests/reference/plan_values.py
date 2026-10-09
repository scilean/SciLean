"""Reference values quoted in ai/notes/scilean_reborn_plan.md (computed 2026-10-03,
SciPy 1.16.2, NumPy 2.3.3). Phases split these into per-area scripts as they add tests.

Run: python3 SciLeanRebornTests/reference/plan_values.py
"""
import numpy as np
from scipy import integrate, interpolate, optimize

np.set_printoptions(precision=17)

# Quadrature
x, w = np.polynomial.legendre.leggauss(5)
print("Gauss-Legendre 5 nodes", repr(x), "weights", repr(w))
x7, w7 = np.polynomial.legendre.leggauss(7)
print("Gauss-Legendre 7 nodes", x7.tolist(), "weights", w7.tolist())
# G7K15 (QUADPACK qk15): the classical constants are tabulated in Impl/Gauss.lean; their check is
# that K15 is exact to degree 22 and that the odd-indexed Kronrod nodes and the G7 weights are
# `leggauss(7)` (here to 2e-16, see the test)
print("Gauss-Legendre 5 nodes (full precision)", x.tolist(), "weights", w.tolist())
# fixed_quad(np.exp, 0, 1, n=5) is the 5-point Gauss-Legendre rule mapped to [0, 1]
print("fixed_quad(exp, 0, 1, n=5) =", repr(integrate.fixed_quad(np.exp, 0, 1, n=5)[0]))


def clenshaw_curtis(n):
    """Clenshaw-Curtis nodes (increasing) and weights by the direct cosine sum (Waldvogel 2006);
    SciPy has no Clenshaw-Curtis rule, so this is the reference for `Quad.Rule.clenshawCurtis`."""
    if n == 1:
        return np.array([0.0]), np.array([2.0])
    N = n - 1
    j = np.arange(N + 1)
    nodes = -np.cos(j * np.pi / N)
    w = np.zeros(N + 1)
    for jj in j:
        c = 1.0 if jj in (0, N) else 2.0
        s = sum((1.0 if 2 * k == N else 2.0) * np.cos(2 * k * jj * np.pi / N) / (4 * k * k - 1)
                for k in range(1, N // 2 + 1))
        w[jj] = c / N * (1 - s)
    return nodes, w


for n in (3, 5, 17):
    xs, ws = clenshaw_curtis(n)
    print(f"Clenshaw-Curtis {n}: weights", ws.tolist(), "sum", repr(ws.sum()))
xs, ws = clenshaw_curtis(17)
print("Clenshaw-Curtis 17: int_-1^1 e^x =", repr(float(ws @ np.exp(xs))), "exact", repr(np.e - 1 / np.e))
print("int_0^1 e^x =", repr(np.e - 1))
print("int_0^inf e^{-x^2} =", repr(np.sqrt(np.pi) / 2))
print("int_-1^1 1/(1+25x^2) =", repr(2 * np.arctan(5) / 5))
# Adaptive integration (`Quad.integrate` tests): QUADPACK QAGS with its default G10K21 pair
r = integrate.quad(lambda x: np.exp(-x * x), -1, 1, epsabs=0, epsrel=1e-10, full_output=1)
print("quad(exp(-x^2), -1, 1, epsrel=1e-10) =", repr(r[0]), "abserr", r[1],
      "neval", r[2]["neval"], "subintervals", r[2]["last"])
r = integrate.quad(lambda x: x**-0.5, 0, 1, full_output=1)
print("quad(x^-1/2, 0, 1) =", repr(r[0]), "abserr", r[1], "neval", r[2]["neval"],
      "subintervals", r[2]["last"])
# improper integrals: SciPy `quad` with infinite limits (default tolerances), value / abserr /
# neval / subintervals
for name, f, lo, hi in [("int_R e^{-x^2}", lambda x: np.exp(-x * x), -np.inf, np.inf),
                        ("int_0^inf e^{-x^2}", lambda x: np.exp(-x * x), 0, np.inf),
                        ("int_-inf^0 e^x", np.exp, -np.inf, 0)]:
    r = integrate.quad(f, lo, hi, full_output=1)
    print(f"quad {name} =", repr(r[0]), "abserr", r[1], "neval", r[2]["neval"],
          "subintervals", r[2]["last"])
for f, name in [(np.sqrt, "sqrt"), (np.log, "log")]:
    r = integrate.quad(f, 0, 1, full_output=1, epsabs=1e-12, epsrel=1e-12)
    print(f"int_0^1 {name} =", repr(r[0]), "SciPy quad evaluations:", r[2]["neval"])

# Root finding (brentq, xtol = 1e-15)
print("x^3-2x-5:", repr(optimize.brentq(lambda t: t**3 - 2*t - 5, 2, 3, xtol=1e-15)))
print("cos x - x:", repr(optimize.brentq(lambda t: np.cos(t) - t, 0, 1, xtol=1e-15)))
print("Kepler e=0.5, M=1:", repr(optimize.brentq(lambda E: E - 0.5*np.sin(E) - 1, 0, 2, xtol=1e-15)))
print("x^2+y^2=4, xy=1:", repr(np.sqrt(2 + np.sqrt(3))), repr(1 / np.sqrt(2 + np.sqrt(3))))

# Interpolation
xs = np.linspace(0, np.pi, 5)
cs = interpolate.CubicSpline(xs, np.sin(xs), bc_type="natural")
print("natural spline of sin, 5 points: s(1.0) =", repr(cs(1.0)), " s(2.5) =", repr(cs(2.5)))
cs2 = interpolate.CubicSpline(xs, np.sin(xs), bc_type="not-a-knot")
print("not-a-knot spline: s(1.0) =", repr(cs2(1.0)))
n = 50
k = np.arange(n + 1)
xc = np.cos(np.pi * k / n)
p = interpolate.BarycentricInterpolator(xc, 1 / (1 + 25 * xc**2))
t = np.linspace(-1, 1, 10001)
print("Chebyshev (51 nodes) Runge max error:", repr(np.max(np.abs(p(t) - 1 / (1 + 25 * t**2)))))

# ODEs
def rob(t, y):
    return [-0.04*y[0] + 1e4*y[1]*y[2], 0.04*y[0] - 1e4*y[1]*y[2] - 3e7*y[1]**2, 3e7*y[1]**2]
def robj(t, y):
    return [[-0.04, 1e4*y[2], 1e4*y[1]], [0.04, -1e4*y[2] - 6e7*y[1], -1e4*y[1]], [0, 6e7*y[1], 0]]
r = integrate.solve_ivp(rob, (0, 40), [1, 0, 0], method="Radau", jac=robj, rtol=1e-12, atol=1e-14)
print("Robertson t=40:", repr(r.y[:, -1]))
v = integrate.solve_ivp(lambda t, y: [y[1], (1 - y[0]**2)*y[1] - y[0]], (0, 2), [2, 0],
                        method="DOP853", rtol=1e-13, atol=1e-14)
print("Van der Pol mu=1, t=2:", repr(v.y[:, -1]))
vs = integrate.solve_ivp(lambda t, y: [y[1], 1000*(1 - y[0]**2)*y[1] - y[0]], (0, 3000), [2, 0],
                         method="Radau",
                         jac=lambda t, y: [[0, 1], [-2000*y[0]*y[1] - 1, 1000*(1 - y[0]**2)]],
                         rtol=1e-10, atol=1e-12)
print("Van der Pol mu=1000, t=3000:", repr(vs.y[:, -1]))
lo = integrate.solve_ivp(lambda t, y: [10*(y[1] - y[0]), y[0]*(28 - y[2]) - y[1], y[0]*y[1] - 8/3*y[2]],
                         (0, 1), [1, 1, 1], method="DOP853", rtol=1e-13, atol=1e-13)
print("Lorenz t=1:", repr(lo.y[:, -1]))
lv = integrate.solve_ivp(lambda t, y: [1.5*y[0] - y[0]*y[1], -3*y[1] + y[0]*y[1]], (0, 10), [1, 1],
                         method="DOP853", rtol=1e-13, atol=1e-13)
print("Lotka-Volterra t=10:", repr(lv.y[:, -1]))

# Root finding, bisection (SciPy `bisect` needs xtol > 0, so xtol = 1e-15, rtol = 1e-12, maxiter = 100)
for name, f, a, b in [("x^2-2", lambda t: t*t - 2, 1, 2),
                      ("x^3-2x-5", lambda t: t**3 - 2*t - 5, 2, 3),
                      ("x-1", lambda t: t - 1, 1, 2)]:
    r = optimize.bisect(f, a, b, xtol=1e-15, rtol=1e-12, maxiter=100, full_output=True)
    print(f"bisect {name} on [{a}, {b}]:", repr(r[0]), "iterations:", r[1].iterations)

# Root finding, brentq (xtol = 1e-15, rtol = 1e-12): root, iterations, function calls
for name, f, a, b in [("x^2-2", lambda t: t*t - 2, 1, 2),
                      ("x^3-2x-5", lambda t: t**3 - 2*t - 5, 2, 3),
                      ("cos x - x", lambda t: np.cos(t) - t, 0, 1),
                      ("Kepler e=0.5, M=1", lambda E: E - 0.5*np.sin(E) - 1, 0, 2),
                      ("x-1", lambda t: t - 1, 1, 2)]:
    r = optimize.brentq(f, a, b, xtol=1e-15, rtol=1e-12, full_output=True)
    print(f"brentq {name} on [{a}, {b}]:", repr(r[0]), "iterations:", r[1].iterations,
          "function_calls:", r[1].function_calls)

# Root finding, Newton and secant (SciPy `newton`, tol = 1e-14; with `fprime` it is Newton, with
# `x1` the secant method, without both the secant method from x0 and x0 * (1 + 1e-4) + 1e-4)
for name, f, fp, x0, x1 in [("x^2-2", lambda t: t*t - 2, lambda t: 2*t, 1.0, 2.0),
                            ("cos x - x", lambda t: np.cos(t) - t, lambda t: -np.sin(t) - 1, 1.0, 0.0)]:
    print(f"newton {name} from {x0} (fprime):", repr(float(optimize.newton(f, x0, fprime=fp, tol=1e-14))))
    print(f"newton {name} (secant {x0}, {x1}):", repr(float(optimize.newton(f, x0, x1=x1, tol=1e-14))))
    print(f"newton {name} from {x0} (no fprime):", repr(float(optimize.newton(f, x0, tol=1e-14))))

# Interpolation: Chebyshev nodes (first kind) `(a + b)/2 - (b - a)/2 cos((2k + 1) pi / (2 n))`
for n, a, b in [(5, -1, 1), (20, 0, 3)]:
    k = np.arange(n)
    print(f"chebyshevNodes {n} {a} {b}:", repr(((a + b) / 2 - (b - a) / 2 * np.cos((2 * k + 1) * np.pi / (2 * n))).tolist()))

# Interpolation: nearest and piecewise linear on non-uniform nodes (SciPy `interp1d`, extrapolating;
# `numpy.interp` inside the span), their exact integrals and the slopes of the linear pieces
ix = np.array([0.0, 0.5, 1.5, 2.0, 3.5])
iy = np.array([1.0, 2.0, -1.0, 0.5, 3.0])
iq = [-1.0, 0.0, 0.1, 0.25, 0.5, 1.0, 1.2, 1.5, 1.75, 2.0, 2.8, 3.5, 4.5]
f_lin = interpolate.interp1d(ix, iy, kind="linear", fill_value="extrapolate")
f_nn = interpolate.interp1d(ix, iy, kind="nearest", fill_value="extrapolate")
print("interp1d linear at", iq, ":", [float(f_lin(q)) for q in iq])
print("interp1d nearest at", iq, ":", [float(f_nn(q)) for q in iq])
print("numpy.interp at the queries inside [0, 3.5]:",
      [float(np.interp(q, ix, iy)) for q in iq if 0 <= q <= 3.5])


def exact_integral(f, a, b, extra):
    """Exact integral of a piecewise linear (or step) function with kinks/breaks at `extra`."""
    pts = sorted(set([a, b] + [t for t in extra if a < t < b]))
    total = 0.0
    for lo, hi in zip(pts[:-1], pts[1:]):
        total += (hi - lo) * float(f((lo + hi) / 2))  # exact for linear and for steps
    return float(total)


mids = [(ix[i] + ix[i + 1]) / 2 for i in range(len(ix) - 1)]
for a, b in [(0.0, 3.5), (0.2, 2.9), (-1.0, 0.3), (3.0, 5.0), (-0.5, 4.5), (1.0, 1.0)]:
    print(f"integral linear [{a}, {b}]:", repr(exact_integral(f_lin, a, b, list(ix))),
          " nearest:", repr(exact_integral(f_nn, a, b, mids)))
print("linear slopes of the pieces:", [float((iy[i + 1] - iy[i]) / (ix[i + 1] - ix[i])) for i in range(4)])
# sin on [0, pi], uniform nodes, piecewise linear: max error on a dense grid
dense = np.linspace(0, np.pi, 100001)
prev = None
for npts in (5, 9, 17):
    gx = np.linspace(0, np.pi, npts)
    err = float(np.max(np.abs(np.interp(dense, gx, np.sin(gx)) - np.sin(dense))))
    print(f"sin linear {npts} nodes: max error", repr(err),
          "rate", None if prev is None else prev / err)
    prev = err

# Interpolation: cubic splines (SciPy `CubicSpline`, `extrapolate=True`, so the end pieces are
# extended also for the periodic condition). Data of `SciLeanRebornTests/Interpolation.lean`:
# nodes are the first `n` of `SPL_X`, values `sin x + x^2 / 10` (the last value equal to the first
# for `periodic`), clamped with the exact end slopes `cos x + x / 5`; the Lean side lists, per
# boundary condition and `n`, the values and first derivatives at `SPL_Q` and the integrals over
# `SPL_I` (`CubicSpline.__call__`, `.derivative()` and `.integrate(a, b)`).
SPL_X = [0.0, 0.3, 0.7, 1.0, 1.6, 2.0, 2.2, 3.0, 3.5]
SPL_Q = [-0.5, 0.1, 0.45, 0.85, 1.3, 1.9, 2.5, 3.2, 4.0]
SPL_I = [(0.2, 1.4), (-0.5, 2.0), (0.0, 3.5), (1.0, 4.0)]


def spl_data(bc, n):
    xs = np.array(SPL_X[:n])
    ys = np.sin(xs) + xs ** 2 / 10
    if bc == "periodic":
        ys[-1] = ys[0]
    if bc == "clamped":
        d = lambda t: np.cos(t) + t / 5
        bct = ((1, d(xs[0])), (1, d(xs[-1])))
    else:
        bct = {"natural": "natural", "notAKnot": "not-a-knot", "periodic": "periodic"}[bc]
    return xs, ys, interpolate.CubicSpline(xs, ys, bc_type=bct, extrapolate=True)


for bc in ("natural", "clamped", "notAKnot", "periodic"):
    for n in (2, 3, 4, 5, 9):
        xs, ys, cs = spl_data(bc, n)
        print(f'LEAN spline ("{bc}", {n}, {[float(v) for v in cs(SPL_Q)]}, '
              f'{[float(v) for v in cs.derivative()(SPL_Q)]}, '
              f'{[float(cs.integrate(a, b)) for a, b in SPL_I]})')
for npts in (5, 9, 17):
    gx = np.linspace(0, np.pi, npts)
    dense = np.linspace(0, np.pi, 100001)
    for name, bct in (("clamped", ((1, 1.0), (1, -1.0))), ("not-a-knot", "not-a-knot")):
        cs = interpolate.CubicSpline(gx, np.sin(gx), bc_type=bct)
        print(f"sin spline {name} {npts} nodes: max error",
              repr(float(np.max(np.abs(cs(dense) - np.sin(dense))))))
ex = interpolate.CubicSpline(np.array([0.0, 0.25, 0.5, 0.75, 1.0]), np.array([0.0, 1, 0, -1, 0]),
                             bc_type="natural")
print("Examples.spline natural: value and derivative at 0.3:", repr(float(ex(0.3))),
      repr(float(ex.derivative()(0.3))))

# Interpolation: barycentric Lagrange (SciPy `BarycentricInterpolator`, values and `.derivative`).
# `sin` on `[0, pi]`, 5/9/17 uniform nodes, at `BRY_Q`; the max errors are on a dense grid.
BRY_Q = [-0.3, 0.1, 0.77, 1.5, 2.2, 3.0, 3.5]
for npts in (5, 9, 17):
    gx = np.linspace(0, np.pi, npts)
    bi = interpolate.BarycentricInterpolator(gx, np.sin(gx))
    dense = np.linspace(0, np.pi, 2001)
    print(f'LEAN bary ({npts}, {[float(v) for v in bi(BRY_Q)]}, '
          f'{[float(v) for v in bi.derivative(np.array(BRY_Q))]}, '
          f'{float(np.max(np.abs(bi(dense) - np.sin(dense))))}, '
          f'{float(np.max(np.abs(bi.derivative(dense) - np.cos(dense))))})')
# Runge `1/(1 + 25 x^2)` on `[-1, 1]`: max error on the grid `linspace(-1, 1, 2001)` of the
# interpolant at Chebyshev nodes (first kind, `chebyshevNodes`) and at uniform nodes, and the
# integral over `[-1, 1]` of the Chebyshev interpolant (`quad`, epsabs 1e-14)
runge = lambda t: 1 / (1 + 25 * t * t)
grid = np.linspace(-1, 1, 2001)
for npts in (10, 20, 40):
    k = np.arange(npts)
    cx = -np.cos((2 * k + 1) * np.pi / (2 * npts))  # increasing, = chebyshevNodes npts -1 1
    ux = np.linspace(-1, 1, npts)
    ce = interpolate.BarycentricInterpolator(cx, runge(cx))
    ue = interpolate.BarycentricInterpolator(ux, runge(ux))
    ci = integrate.quad(lambda t: float(ce(t)), -1, 1, epsabs=1e-14, epsrel=1e-14, limit=200)[0]
    print(f'LEAN runge ({npts}, {float(np.max(np.abs(ce(grid) - runge(grid))))}, '
          f'{float(np.max(np.abs(ue(grid) - runge(grid))))}, {ci})')
print("integral of the Runge function over [-1, 1] (exact, 2 atan(5) / 5):", repr(2 * np.arctan(5) / 5))

# Linear algebra: dense LU solves (numpy.linalg.solve)
A = np.array([[0, 2, 1], [1, 1, 1], [2, 1, 3]], float)
print("solve [[0,2,1],[1,1,1],[2,1,3]] x = [1,2,3]:", repr(np.linalg.solve(A, np.array([1.0, 2.0, 3.0])).tolist()))
print("solve [[0,1],[1,0]] x = [3,5]:", repr(np.linalg.solve(np.array([[0.0, 1.0], [1.0, 0.0]]), np.array([3.0, 5.0])).tolist()))

# Linear algebra: tridiagonal and cyclic tridiagonal solves (numpy.linalg.solve on the dense matrix),
# the systems of `SciLeanRebornTests/LinearAlgebra.lean`: d_i = 4 + i%3, l_i = -1 + 0.1 (i%4),
# u_i = -1.5 + 0.2 (i%3), b_i = i + 1
def tri_system(n, cyclic):
    d = np.array([4.0 + i % 3 for i in range(n)])
    l = np.array([-1.0 + 0.1 * (i % 4) for i in range(n)])
    u = np.array([-1.5 + 0.2 * (i % 3) for i in range(n)])
    A = np.diag(d)
    for i in range(n):
        if cyclic:
            A[i, (i - 1) % n] += l[i]
            A[i, (i + 1) % n] += u[i]
        else:
            if i > 0:
                A[i, i - 1] += l[i]
            if i < n - 1:
                A[i, i + 1] += u[i]
    return A, np.array([i + 1.0 for i in range(n)])


for n, cyc in [(5, False), (2, False), (3, True), (2, True), (10, True)]:
    A, b = tri_system(n, cyc)
    print(f"tridiagonal{' cyclic' if cyc else ''} n={n}:", repr(np.linalg.solve(A, b).tolist()))

# Root finding, systems (fsolve with fprime, xtol = 1e-14)
cl = optimize.fsolve(lambda v: [v[0]**2 + v[1]**2 - 1, v[0] - v[1]], [1.0, 0.0],
                     fprime=lambda v: [[2*v[0], 2*v[1]], [1.0, -1.0]], xtol=1e-14)
print("fsolve circle-line from [1, 0]:", [float(c) for c in cl], "1/sqrt(2) =", repr(1 / np.sqrt(2)))
cx = optimize.fsolve(lambda v: [v[0]**2 + v[1]**2 - 4, v[0]*v[1] - 1], [2.0, 0.5],
                     fprime=lambda v: [[2*v[0], 2*v[1]], [v[1], v[0]]], xtol=1e-14)
print("fsolve x^2+y^2=4, xy=1 from [2, 0.5]:", [float(c) for c in cx])

# Interp2D: SciPy RegularGridInterpolator (linear, and cubic = tensor not-a-knot splines) of
# g(x, y) = (sin x + x y^2 / 3, cos x * y, x y), componentwise (SciLeanRebornTests/Interpolation.lean)
from scipy.interpolate import RegularGridInterpolator


def grid2d_g(x, y):
    return np.array([np.sin(x) + x * y * y / 3, np.cos(x) * y, x * y])


def grid2d_refs(xs, ys, method, queries):
    vals = np.array([[grid2d_g(x, y) for y in ys] for x in xs])
    out = []
    for q in queries:
        out.append([float(RegularGridInterpolator((xs, ys), vals[:, :, c], method=method)([q])[0])
                    for c in range(3)])
    return out


G1X, G1Y = np.array([0.0, 1, 2, 3]), np.array([0.0, 1, 2])
G1Q = [(1.5, 0.5), (0.3, 1.7), (2.9, 0.1), (1.0, 2.0), (0.0, 0.0), (2.2, 1.0)]
G2X = np.array([0.0, 0.4, 1.1, 1.5, 2.6, 3.0])
G2Y = np.array([-1.0, -0.2, 0.5, 1.3, 2.0])
G2Q = [(0.2, -0.7), (1.3, 0.9), (2.8, 1.8), (1.5, 0.5), (0.9, 0.0), (2.0, -0.9)]
print("grid2D linear G1:", repr(grid2d_refs(G1X, G1Y, "linear", G1Q)))
print("grid2D linear G2:", repr(grid2d_refs(G2X, G2Y, "linear", G2Q)))
# RegularGridInterpolator(method='cubic') is NOT the tensor not-a-knot spline (it reproduces x*y
# only to ~5e-6), so the tensor spline reference is CubicSpline on the columns, then on the rows.
from scipy.interpolate import CubicSpline


def grid2d_spline_refs(xs, ys, bc, queries):
    vals = np.array([[grid2d_g(x, y) for y in ys] for x in xs])
    out = []
    for q in queries:
        row = []
        for c in range(3):
            col = [float(CubicSpline(xs, vals[:, j, c], bc_type=bc)(q[0])) for j in range(len(ys))]
            row.append(float(CubicSpline(ys, col, bc_type=bc)(q[1])))
        out.append(row)
    return out


print("grid2D not-a-knot G2:", repr(grid2d_spline_refs(G2X, G2Y, "not-a-knot", G2Q)))
print("grid2D natural G2:", repr(grid2d_spline_refs(G2X, G2Y, "natural", G2Q)))

# Optimization: scalar minimization. Reference minimizer of (x-1)^2 + sin x on [0, 3]: the root of
# its derivative 2(x-1) + cos x (`brentq`, xtol = 1e-15). SciPy `minimize_scalar(method='golden')`
# takes `bracket` as a starting pair for a downhill bracketing search, not as the interval, and
# `tol` is a relative tolerance; `nit` and `nfev` below include that bracketing and are recorded in
# the tests, not asserted. A monotone function has no downhill bracket, so SciPy fails on it.
zr = optimize.brentq(lambda t: 2 * (t - 1) + np.cos(t), 0, 3, xtol=1e-15)
print("argmin (x-1)^2 + sin x on [0, 3]:", repr(zr), " value:", repr(float((zr - 1) ** 2 + np.sin(zr))))
for name, g, br in [("(x-1)^2 + sin x", lambda t: (t - 1) ** 2 + np.sin(t), (0, 3)),
                    ("|x - 0.3|", lambda t: abs(t - 0.3), (0, 1))]:
    r = optimize.minimize_scalar(g, bracket=br, method="golden", tol=1e-8)
    print(f"minimize_scalar golden {name}, bracket {br}:", repr(float(r.x)), "fun", repr(float(r.fun)),
          "nit", r.nit, "nfev", r.nfev)

# Optimization: Brent's bounded minimizer, SciPy `minimize_scalar(method='bounded')` (its default
# `xatol = 1e-5`; ours stops at `xtol + rtol |x|`, so the reference uses `xatol = 1e-8`)
for name, g, bnds in [("(x-1)^2 + sin x", lambda t: (t - 1) ** 2 + np.sin(t), (0, 3)),
                      ("|x - 0.3|", lambda t: abs(t - 0.3), (0, 1)),
                      ("x", lambda t: t, (0, 1))]:
    r = optimize.minimize_scalar(g, bounds=bnds, method="bounded", options={"xatol": 1e-8})
    print(f"minimize_scalar bounded {name} on {bnds}:", repr(float(r.x)), "fun", repr(float(r.fun)),
          "nit", r.nit, "nfev", r.nfev)

# Optimization: line search. SciPy `optimize.line_search` (Wolfe, MINPACK-2 `dcsrch`) on Rosenbrock
# from (-1.2, 1) along -grad, c1 = 1e-4, c2 = 0.9: step, function evaluations, gradient evaluations
def rosen(p):
    return (1 - p[0]) ** 2 + 100 * (p[1] - p[0] ** 2) ** 2


def rosen_grad(p):
    return np.array([-2 * (1 - p[0]) - 400 * p[0] * (p[1] - p[0] ** 2), 200 * (p[1] - p[0] ** 2)])


p0 = np.array([-1.2, 1.0])
pk = -rosen_grad(p0)
ls = optimize.line_search(rosen, rosen_grad, p0, pk, c1=1e-4, c2=0.9)
print("line_search Rosenbrock (-1.2, 1) along -grad: alpha", repr(ls[0]), "fc", ls[1], "gc", ls[2],
      "new_fval", repr(ls[3]), "old_fval", repr(ls[4]))
print("Rosenbrock at start: f", repr(rosen(p0)), "grad", rosen_grad(p0).tolist(),
      "slope", repr(float(rosen_grad(p0) @ pk)))

# Optimization: BFGS. SciPy `minimize(rosen, [-1.2, 1], jac=rosen_der, method='BFGS')` (strong Wolfe
# line search, gtol is the max-norm of the gradient): minimizer, iterations, function and gradient
# evaluations, at the default gtol = 1e-5 and at gtol = 1e-8
for gt in (1e-5, 1e-8):
    r = optimize.minimize(optimize.rosen, [-1.2, 1.0], jac=optimize.rosen_der, method="BFGS",
                          options={"gtol": gt})
    print(f"minimize BFGS Rosenbrock gtol={gt}: x", r.x.tolist(), "fun", repr(float(r.fun)),
          "nit", r.nit, "nfev", r.nfev, "njev", r.njev, "status", r.status)
# BFGS on the 5-dimensional quadratic of `SciLeanRebornTests/Optimization.lean`:
# `f x = 1/2 sum_i (i+1) x_i^2 + 1/4 (sum x)^2 - b . x`, `b = (1, 2, 3, 4, 5)`, from the origin
Aq = np.diag(np.arange(1.0, 6.0)) + 0.5 * np.ones((5, 5))
bq = np.arange(1.0, 6.0)
r = optimize.minimize(lambda x: 0.5 * x @ Aq @ x - bq @ x, np.zeros(5), jac=lambda x: Aq @ x - bq,
                      method="BFGS", options={"gtol": 1e-8})
print("minimize BFGS quadratic n=5: nit", r.nit, "nfev", r.nfev, "x", r.x.tolist(),
      "exact", np.linalg.solve(Aq, bq).tolist())

# Optimization: L-BFGS. SciPy `minimize(method='L-BFGS-B')` without bounds, `maxcor = 10` (the
# default), on Rosenbrock from (-1.2, 1) and on the 5-dimensional quadratic of the BFGS section;
# `gtol` is the max-norm of the projected gradient; also with `ftol = 0` so that only `gtol` stops it
for gt in (1e-5, 1e-8):
    r = optimize.minimize(optimize.rosen, [-1.2, 1.0], jac=optimize.rosen_der, method="L-BFGS-B",
                          options={"maxcor": 10, "gtol": gt, "ftol": 0})
    print(f"minimize L-BFGS-B Rosenbrock gtol={gt}: x", r.x.tolist(), "fun", repr(float(r.fun)),
          "nit", r.nit, "nfev", r.nfev, "njev", r.njev, "status", r.status)
r = optimize.minimize(lambda x: 0.5 * x @ Aq @ x - bq @ x, np.zeros(5), jac=lambda x: Aq @ x - bq,
                      method="L-BFGS-B", options={"maxcor": 10, "gtol": 1e-8, "ftol": 0})
print("minimize L-BFGS-B quadratic n=5: nit", r.nit, "nfev", r.nfev, "x", r.x.tolist())

# Optimization: Newton. SciPy `minimize(method='Newton-CG', jac, hess)` on Rosenbrock from (-1.2, 1)
# (line-search Newton with conjugate gradient inner solves; `xtol` is its default 1e-5)
for xt in (1e-5, 1e-8):
    r = optimize.minimize(optimize.rosen, [-1.2, 1.0], jac=optimize.rosen_der,
                          hess=optimize.rosen_hess, method="Newton-CG", options={"xtol": xt})
    print(f"minimize Newton-CG Rosenbrock xtol={xt}: x", r.x.tolist(), "fun", repr(float(r.fun)),
          "nit", r.nit, "nfev", r.nfev, "njev", r.njev, "nhev", r.nhev, "status", r.status)

# Optimization: Nelder-Mead. SciPy `minimize(method='Nelder-Mead')` with the same initial simplex as
# `Optim.nelderMead` (x0 and x0 + step * e_k, step = 0.1), xatol = fatol = 1e-4, no adaptive
# coefficients: minimizer, iterations, function evaluations. Its stopping test is the same two-part
# test (max coordinate distance to the best vertex, max value difference to the best vertex).
def nm_simplex(x0, step=0.1):
    x0 = np.array(x0, dtype=float)
    return np.array([x0] + [x0 + step * np.eye(len(x0))[k] for k in range(len(x0))])


for name, g, x0 in [("Rosenbrock", optimize.rosen, [-1.2, 1.0]),
                    ("|x0 - 1| + 2 |x1 + 0.5|", lambda p: abs(p[0] - 1) + 2 * abs(p[1] + 0.5),
                     [0.0, 0.0]),
                    ("(x - 2)^2 + 1 (one variable)", lambda p: (p[0] - 2) ** 2 + 1, [0.0])]:
    r = optimize.minimize(g, x0, method="Nelder-Mead",
                          options={"initial_simplex": nm_simplex(x0), "xatol": 1e-4, "fatol": 1e-4,
                                   "maxiter": 10000, "maxfev": 10000})
    print(f"minimize Nelder-Mead {name}: x", r.x.tolist(), "fun", repr(float(r.fun)), "nit", r.nit,
          "nfev", r.nfev, "status", r.status)

# ODE: the Lotka-Volterra system of `Examples.lotkaVolterra` from (10, 5) on [0, 15]. SciPy
# `solve_ivp` with DOP853 at rtol = atol = 1e-13 is the high-accuracy reference of the fixed-step RK4
# example (`Examples.lotkaVolterraRK4`, 1500 steps).
import scipy


def lotka_volterra(t, u):
    return [1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]]


sol = integrate.solve_ivp(lotka_volterra, (0, 15), [10.0, 5.0], method="DOP853", rtol=1e-13,
                          atol=1e-13)
print(f"solve_ivp DOP853 Lotka-Volterra (SciPy {scipy.__version__}) u(15) =", sol.y[:, -1].tolist(),
      "nfev", sol.nfev, "steps", len(sol.t) - 1, "status", sol.status)

# ODE Phase 3: the initial step of the adaptive solver. SciPy's `select_initial_step` (Hairer,
# Norsett, Wanner I, Sec. II.4) is called directly, with `order` the SciPy error estimator order
# (4 for RK45, so `q = 5` in `Impl.ODE.initialStep`), `max_step = inf`: the value is `|h|`.
from scipy.integrate._ivp.common import select_initial_step


def van_der_pol(t, u):
    return [u[1], (1 - u[0] ** 2) * u[1] - u[0]]


for name, fun, t0, t1, u0, order, rtol, atol in [
        ("Lotka-Volterra [0, 15]", lotka_volterra, 0.0, 15.0, [10.0, 5.0], 4, 1e-8, 1e-8),
        ("Van der Pol mu=1 [0, 20]", van_der_pol, 0.0, 20.0, [2.0, 0.0], 4, 1e-3, 1e-6),
        ("Lotka-Volterra backward [15, 0]", lotka_volterra, 15.0, 0.0, [10.0, 5.0], 4, 1e-8, 1e-8)]:
    u0 = np.array(u0)
    h = select_initial_step(fun, t0, u0, t1, np.inf, np.array(fun(t0, u0)),
                            1.0 if t1 > t0 else -1.0, order, rtol, atol)
    print(f"select_initial_step {name} (SciPy {scipy.__version__}):", repr(float(h)))

# ODE Phase 3: `solve` against `solve_ivp`. RK45 is `dopri5` (same method, controller, acceptance and
# initial step); its `nfev = 2 + 6 * attempts` with the automatic first step (1 for the first
# `f(t0, y0)` of `__init__`, 1 for the probe of `select_initial_step`, 6 per attempt thanks to FSAL), so
# rejected = (nfev - 2) / 6 - accepted. RK23 is the Bogacki-Shampine pair (`bsMethod` of the tests,
# the same tableau and the same order-2 estimate, controller exponent -1/3); its `nfev = 2 + 3 *
# attempts` the same way. The reference is DOP853 at rtol = atol = 1e-13, or the exact solution.
def x_decay(t, u):
    return [-2 * t * u[0] ** 2]


problems = [
    ("Lotka-Volterra [0, 15] rtol=atol=1e-8", lotka_volterra, 0.0, 15.0, [10.0, 5.0], 1e-8, 1e-8),
    ("Lotka-Volterra [0, 15] defaults", lotka_volterra, 0.0, 15.0, [10.0, 5.0], 1e-3, 1e-6),
    ("Lotka-Volterra backward [15, 0] rtol=atol=1e-8", lotka_volterra, 15.0, 0.0, [10.0, 5.0], 1e-8, 1e-8),
    ("Van der Pol mu=1 [0, 20] defaults", van_der_pol, 0.0, 20.0, [2.0, 0.0], 1e-3, 1e-6),
    ("Van der Pol mu=1 [0, 20] rtol=1e-6 atol=1e-9", van_der_pol, 0.0, 20.0, [2.0, 0.0], 1e-6, 1e-9),
    ("x' = -2 t x^2 [0, 2] defaults", x_decay, 0.0, 2.0, [1.0], 1e-3, 1e-6),
    ("x' = -2 t x^2 [0, 2] rtol=1e-8 atol=1e-10", x_decay, 0.0, 2.0, [1.0], 1e-8, 1e-10)]
for name, fun, t0, t1, u0, rtol, atol in problems:
    ref = integrate.solve_ivp(fun, (t0, t1), u0, method="DOP853", rtol=1e-13, atol=1e-13)
    print(f"solve_ivp DOP853 rtol=atol=1e-13 {name} (SciPy {scipy.__version__}): y(t1) =",
          ref.y[:, -1].tolist(), "nfev", ref.nfev)
    for method, per in [("RK45", 6), ("RK23", 3)]:
        r = integrate.solve_ivp(fun, (t0, t1), u0, method=method, rtol=rtol, atol=atol)
        acc = len(r.t) - 1
        rej = (r.nfev - 2) // per - acc
        print(f"solve_ivp {method} {name}: y(t1) =", r.y[:, -1].tolist(), "nfev", r.nfev,
              "accepted", acc, "rejected", rej, "status", r.status)
print("exact x' = -2 t x^2, x(0) = 1: x(2) = 1/(1 + 4) =", repr(1 / 5))


# ODE Phase 4: dense output. `Examples.lotkaVolterraAt` is the dopri5 solution (rtol = atol = 1e-8) on
# [0, 15] from (10, 5), evaluated at t = 7.5 by the cubic Hermite dense output; the reference is the
# DOP853 dense output (rtol = atol = 1e-13), SciPy 1.16.2.
lvd = integrate.solve_ivp(lotka_volterra, (0, 15), [10.0, 5.0], method="DOP853", rtol=1e-13,
                          atol=1e-13, dense_output=True)
print(f"Lotka-Volterra dense output t=7.5 (SciPy {scipy.__version__}, DOP853 1e-13):",
      lvd.sol(7.5).tolist())


# ODE Phase 4: events. `Examples.lotkaVolterraEvent` is `solveUntil` (dopri5, default tolerances) on
# [0, 15] from (10, 5) with the event g = u[1] - 9 (the predators peak at 9.32, so the threshold 10
# of the first version of the example never fires). The reference is `solve_ivp` with a terminal
# event, DOP853 at rtol = atol = 1e-13 (SciPy 1.16.2: event time 0.1399393840096231, state
# [4.458077733105842, 9.0]); RK45 at its default tolerances locates the event with its own dense
# output at 0.13971068247238316 (2 steps), and at rtol = atol = 1e-8 at 0.13993938730580074.
def lv_event(t, y):
    return y[1] - 9


lv_event.terminal = True
for method, rtol, atol in [("DOP853", 1e-13, 1e-13), ("RK45", 1e-3, 1e-6), ("RK45", 1e-8, 1e-8)]:
    ev = integrate.solve_ivp(lotka_volterra, (0, 15), [10.0, 5.0], method=method, rtol=rtol,
                             atol=atol, events=lv_event)
    print(f"Lotka-Volterra event u1 = 9 (SciPy {scipy.__version__}, {method} rtol={rtol} atol={atol}):",
          "t", repr(float(ev.t_events[0][0])), "y", ev.y_events[0][0].tolist(), "steps", len(ev.t) - 1)


# ODE Phase 5: one step of `Examples.lotkaVolterraStep`, `lotkaVolterraStepError` and
# `lotkaVolterraErrorNorm`. SciPy's `rk_step` with the RK45 tableau (= dopri5) from t = 0,
# y = (10, 5), h = 0.01. SciPy's error estimate is `h * K.T @ E` for the 7 stages
# (the last row of K is f(t + h, y_new)). SciPy's `E = bhat - b` (RK45.E[0] = -0.0012326), so its
# estimate is `h ∑ (b̂ᵢ − bᵢ) kᵢ`, the opposite sign of our `stepError`, `h ∑ (bᵢ − b̂ᵢ) kᵢ`.
# The norm is `‖err / (atol + rtol · max(|y|, |y_new|))‖₂ / √n` at rtol = 1e-3,
# atol = 1e-6 (the defaults of `ODE.Config`).
from scipy.integrate._ivp.rk import RK45, rk_step

y0 = np.array([10.0, 5.0])
h = 0.01
K = np.empty((RK45.n_stages + 1, 2))
f0 = np.array(lotka_volterra(0.0, y0))
y1, f1 = rk_step(lambda t, y: np.array(lotka_volterra(t, y)), 0.0, y0, f0, h, RK45.A, RK45.B,
                 RK45.C, K)
err = h * (K.T @ RK45.E)
scale = 1e-6 + 1e-3 * np.maximum(np.abs(y0), np.abs(y1))
print(f"Lotka-Volterra rk_step RK45 (SciPy {scipy.__version__}) h = 0.01: y_new", y1.tolist(),
      "error", err.tolist(), "norm", repr(float(np.linalg.norm(err / scale) / np.sqrt(2))))


# ODE Phase 5: the heat equation u_t = u_xx on (0, 1), zero Dirichlet values, by the method of lines
# (`Examples.heatRhs`, `heatInit`, `heat`, `heatFixed`, `heatUntil`): n interior nodes
# x_i = (i+1) dx, dx = 1/(n+1), u' = (u_{i-1} - 2 u_i + u_{i+1}) / dx^2. The initial value
# sin(pi x) + sin(3 pi x) / 2 is a sum of two eigenvectors of the discrete Laplacian, so the
# semi-discrete solution is exp(-l1 t) sin(pi x) + exp(-l3 t) sin(3 pi x) / 2,
# l_k = 4 / dx^2 sin^2(k pi dx / 2). `heat` = RK45 (rtol = 1e-6, atol = 1e-9) on n = 2001, t1 = 1e-5.
def heat_setup(n):
    dx = 1.0 / (n + 1)
    xs = (np.arange(n) + 1) * dx
    lam = lambda k: 4.0 / dx**2 * np.sin(k * np.pi * dx / 2) ** 2
    u0 = np.sin(np.pi * xs) + 0.5 * np.sin(3 * np.pi * xs)

    def rhs(t, u):
        p = np.zeros(n + 2)
        p[1:-1] = u
        return (p[:-2] - 2 * u + p[2:]) / dx**2

    def exact(t):
        return np.exp(-lam(1) * t) * np.sin(np.pi * xs) + 0.5 * np.exp(-lam(3) * t) * np.sin(3 * np.pi * xs)

    return dx, xs, lam, u0, rhs, exact


n_heat, t1_heat = 2001, 1e-5
dx, xs, lam, u0, rhs, exact = heat_setup(n_heat)
r = integrate.solve_ivp(rhs, (0.0, t1_heat), u0, method="RK45", rtol=1e-6, atol=1e-9)
acc = len(r.t) - 1
rej = (r.nfev - 2) // 6 - acc
print(f"heat n={n_heat} t1={t1_heat} RK45 rtol=1e-6 atol=1e-9 (SciPy {scipy.__version__}):",
      "accepted", acc, "rejected", rej, "nfev", r.nfev, "status", r.status,
      "middle value", repr(float(r.y[n_heat // 2, -1])),
      "max error vs exact", float(np.max(np.abs(r.y[:, -1] - exact(t1_heat)))))
# the event u_mid = 1/4: the root of exp(-l1 t) - exp(-l3 t) / 2 = 1/4 (n = 51 for `heatUntil`)
n_ev = 51
dx, xs, lam, u0, rhs, exact = heat_setup(n_ev)
t_ev = optimize.brentq(lambda t: np.exp(-lam(1) * t) - 0.5 * np.exp(-lam(3) * t) - 0.25, 0.0, 1.0,
                       xtol=1e-16, rtol=1e-15)
print(f"heat n={n_ev} event middle value = 1/4: t =", repr(t_ev))
def heat_event(t, u):
    return u[n_ev // 2] - 0.25
heat_event.terminal = True
r = integrate.solve_ivp(rhs, (0.0, 1.0), u0, method="RK45", rtol=1e-6, atol=1e-9, events=heat_event)
acc = len(r.t) - 1
print(f"heat n={n_ev} RK45 rtol=1e-6 atol=1e-9 terminal event (SciPy {scipy.__version__}):",
      "t", repr(float(r.t_events[0][0])), "accepted", acc, "nfev", r.nfev)
