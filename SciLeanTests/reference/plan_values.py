"""Reference values quoted in ai/notes/scilean_reborn_plan.md (computed 2026-10-03,
SciPy 1.16.2, NumPy 2.3.3). Phases split these into per-area scripts as they add tests.

Run: python3 SciLeanTests/reference/plan_values.py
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
# extended also for the periodic condition). Data of `SciLeanTests/Interpolation.lean`:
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

# Linear algebra: unpacked LU factors (scipy.linalg.lu, SciPy 1.16.2): `A = P L U`, so our row map
# `perm` (with `P_ours A = L U`) is `P_scipy^T`, here `perm = [2, 0, 1]`
from scipy import linalg as sla
Ps, Ls, Us = sla.lu(A)
print("scipy.linalg.lu of [[0,2,1],[1,1,1],[2,1,3]]: L =", repr(Ls.tolist()), " U =", repr(Us.tolist()),
      " perm =", [int(np.argmax(Ps[:, i])) for i in range(3)])

# Linear algebra: determinants (numpy.linalg.det): the 3x3 pivoting matrix, the 2x2 permutation
# matrix, a 1x1 matrix, and the 50x50 diagonally dominant matrix of `SciLeanTests/LinearAlgebra.lean`
# (60 on the diagonal, `(((7 i + 13 j) % 11) - 5) / 10` off it)
print("det [[0,2,1],[1,1,1],[2,1,3]] =", repr(float(np.linalg.det(A))), "(exact -3)")
print("det [[0,1],[1,0]] =", repr(float(np.linalg.det(np.array([[0.0, 1.0], [1.0, 0.0]])))))
print("det [[4]] =", repr(float(np.linalg.det(np.array([[4.0]])))))
D50 = np.fromfunction(lambda i, j: np.where(i == j, 60.0, (((7 * i + 13 * j) % 11) - 5.0) / 10.0), (50, 50))
print("det 50x50 =", repr(float(np.linalg.det(D50))), " slogdet:", [float(v) for v in np.linalg.slogdet(D50)])

# Linear algebra: triangular solves (scipy.linalg.solve_triangular, SciPy 1.16.2), lower=True, with
# and without unit_diagonal; the test matrices hold garbage (99) above the diagonal, and on the
# diagonal for the unit variant, which must not be read
from scipy.linalg import solve_triangular as sla_st
L3 = np.array([[2.0, 0, 0], [1, 3, 0], [-1, 2, 4]])
b3 = np.array([2.0, 7, 3])
print("solve_triangular 3x3 lower:", sla_st(L3, b3, lower=True).tolist(),
      " unit_diagonal:", sla_st(L3, b3, lower=True, unit_diagonal=True).tolist())
L4 = np.array([[4.0, 0, 0, 0], [1, -2, 0, 0], [0.5, 3, 5, 0], [2, -1, 1, 0.5]])
b4 = np.array([8.0, 1, 4, 3])
print("solve_triangular 4x4 lower:", repr(sla_st(L4, b4, lower=True).tolist()),
      " unit_diagonal:", sla_st(L4, b4, lower=True, unit_diagonal=True).tolist())
# 50x50: strict lower part of the 50x50 matrix above (`(((7 i + 13 j) % 11) - 5) / 10`), diagonal 60,
# right-hand side `b_i = i - 20`; sum of the solution
L50 = np.tril(D50, -1) + 60.0 * np.eye(50)
b50 = np.arange(50) - 20.0
print("solve_triangular 50x50 lower: sum x =", repr(float(sla_st(L50, b50, lower=True).sum())),
      " unit_diagonal: sum x =",
      repr(float(sla_st(np.tril(D50, -1) + np.eye(50), b50, lower=True, unit_diagonal=True).sum())))

# Linear algebra: Cholesky (scipy.linalg.cholesky(A, lower=True), SciPy 1.16.2): the 3x3 matrix of
# `Examples.cholesky`, and the symmetric strictly diagonally dominant 50x50 matrix of
# `SciLeanTests/LinearAlgebra.lean` (60 on the diagonal, `(((7 (i + j) + i j) % 11) - 5) / 10`
# off it): sum and trace of `L`, and max |L L^T - A|; indefinite, zero and negative-diagonal matrices
# raise LinAlgError (our `factor` gives `none`)
Ac = np.array([[4.0, 2, 2], [2, 5, 3], [2, 3, 6]])
print("cholesky 3x3 lower:", sla.cholesky(Ac, lower=True).tolist())
C50 = np.fromfunction(lambda i, j: np.where(i == j, 60.0, (((7 * (i + j) + i * j) % 11) - 5.0) / 10.0), (50, 50))
assert (C50 == C50.T).all()
Lc50 = sla.cholesky(C50, lower=True)
print("cholesky 50x50 lower: sum L =", repr(float(Lc50.sum())), " trace L =", repr(float(np.trace(Lc50))),
      " max |L L^T - A| =", float(np.abs(Lc50 @ Lc50.T - C50).max()))
for M in ([[1.0, 2], [2, 1]], [[0.0, 0], [0, 0]], [[-1.0, 0], [0, 1]]):
    try:
        sla.cholesky(np.array(M), lower=True)
        print("cholesky", M, "succeeds")
    except np.linalg.LinAlgError:
        print("cholesky", M, "raises LinAlgError (not positive definite)")
print("cholesky [[4]]:", sla.cholesky(np.array([[4.0]]), lower=True).tolist())
# cho_solve (SciPy 1.16.2): the 3x3 matrix with b = [1, 2, 3], and the 50x50 matrix with b_i = i - 20
print("cho_solve 3x3:", repr(sla.cho_solve(sla.cho_factor(Ac, lower=True), np.array([1.0, 2, 3])).tolist()))
b50c = np.arange(50) - 20.0
x50c = sla.cho_solve(sla.cho_factor(C50, lower=True), b50c)
print("cho_solve 50x50: sum x =", repr(float(x50c.sum())), " max |A x - b| =", float(np.abs(C50 @ x50c - b50c).max()))

# Linear algebra: tridiagonal and cyclic tridiagonal solves (numpy.linalg.solve on the dense matrix),
# the systems of `SciLeanTests/LinearAlgebra.lean`: d_i = 4 + i%3, l_i = -1 + 0.1 (i%4),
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
# g(x, y) = (sin x + x y^2 / 3, cos x * y, x y), componentwise (SciLeanTests/Interpolation.lean)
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
# BFGS on the 5-dimensional quadratic of `SciLeanTests/Optimization.lean`:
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

# Linear algebra: Householder QR (scipy.linalg.qr, SciPy 1.16.2): `mode='raw'` returns the LAPACK
# `geqrf` output (`qr` with `R` on and above the diagonal and the reflector vectors below, `tau`),
# `mode='economic'` the thin `Q` and `R`. Same `dlarfg` conventions as `QR.factor`: a column that is
# zero below the diagonal gives `tau = 0`, and `beta = -sign(alpha) norm` with `sign 0 = +1`.
def qr_refs(M):
    M = np.array(M, dtype=float)
    qrm, tau = sla.qr(M, mode="raw")[0]
    Rm = sla.qr(M, mode="economic")[1]
    return qrm, tau, Rm


for name, M in [("Examples.qr 4x3", [[1.0, 0.0, 1.0], [1.0, 1.0, 0.0], [1.0, 2.0, 1.0], [1.0, 3.0, 3.0]]),
                ("3x3", [[12.0, -51.0, 4.0], [6.0, 167.0, -68.0], [-4.0, 24.0, -41.0]]),
                ("wide 2x3", [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]),
                ("[[2,1],[0,3],[0,4]]", [[2.0, 1.0], [0.0, 3.0], [0.0, 4.0]])]:
    qrm, tau, Rm = qr_refs(M)
    print(f"qr {name}: qr =", repr(qrm.tolist()), " tau =", repr(tau.tolist()), " R =", repr(Rm.tolist()))

# The 50x30 matrix `((37 i + 91 j + 17 i j + 5 i^2 j) % 101 - 50) / 50`, i < 50, j < 30 (full rank,
# cond below): entry sums and a few entries of `qr`, `tau`, `R`
Q50 = np.array([[(((37 * i + 91 * j + 17 * i * j + 5 * i * i * j) % 101) - 50) / 50 for j in range(30)]
                for i in range(50)])
q50, t50, R50 = qr_refs(Q50)
print("qr 50x30: cond", repr(float(np.linalg.cond(Q50))), " rank", int(np.linalg.matrix_rank(Q50)))
print("qr 50x30: sum qr", repr(float(q50.sum())), " sum |qr|", repr(float(np.abs(q50).sum())),
      " sum tau", repr(float(t50.sum())), " max tau", repr(float(t50.max())),
      " min tau", repr(float(t50.min())))
print("qr 50x30: qr[0,0]", repr(float(q50[0, 0])), " qr[29,29]", repr(float(q50[29, 29])),
      " qr[49,29]", repr(float(q50[49, 29])), " qr[10,3]", repr(float(q50[10, 3])),
      " tau[0]", repr(float(t50[0])), " tau[29]", repr(float(t50[29])))
print("qr 50x30: sum R", repr(float(R50.sum())), " sum |R|", repr(float(np.abs(R50).sum())),
      " trace R", repr(float(np.trace(R50))), " ||R||_F", repr(float(np.linalg.norm(R50))),
      " ||A||_F", repr(float(np.linalg.norm(Q50))))

# Linear algebra: the implicit Q (`QR.applyQT`, `QR.applyQ`, `QR.q`): `Q_full.T @ b` and `Q_full @ b`
# from the full `scipy.linalg.qr(A)` (an m x m `Q` formed by LAPACK `orgqr` from the same reflectors),
# and the thin `Q` of `mode='economic'` (m x min(m, n); ours is m x n, with zero columns `c >= m` for
# a wide matrix)
def qmul_refs(M, b):
    M = np.array(M, dtype=float)
    Qf, _ = sla.qr(M)
    Qe, _ = sla.qr(M, mode="economic")
    b = np.array(b, dtype=float)
    return Qf.T @ b, Qf @ b, Qe

for name, M, b in [("Examples.qr 4x3", [[1.0, 0.0, 1.0], [1.0, 1.0, 0.0], [1.0, 2.0, 1.0], [1.0, 3.0, 3.0]],
                    [1.0, 2.0, 3.0, 4.0]),
                   ("wide 2x3", [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]], [1.0, -2.0]),
                   ("[[2,1],[0,3],[0,4]]", [[2.0, 1.0], [0.0, 3.0], [0.0, 4.0]], [1.0, 2.0, 3.0])]:
    qtb, qb, Qe = qmul_refs(M, b)
    print(f"Q {name}: b =", b, " Q^T b =", repr(qtb.tolist()), " Q b =", repr(qb.tolist()),
          " thin Q =", repr(Qe.tolist()))

# 50x30 matrix `Q50` above with `b_i = i - 20`
b50 = np.array([i - 20.0 for i in range(50)])
qtb50, qb50, Qe50 = qmul_refs(Q50, b50)
print("Q 50x30: ||b||", repr(float(np.linalg.norm(b50))))
for nm, v in [("Q^T b", qtb50), ("Q b", qb50)]:
    print(f"Q 50x30 {nm}: sum", repr(float(v.sum())), " sum |.|", repr(float(np.abs(v).sum())),
          " entries 0, 10, 29, 30, 49:", [repr(float(v[k])) for k in (0, 10, 29, 30, 49)])
print("Q 50x30 thin Q: sum", repr(float(Qe50.sum())), " sum |Q|", repr(float(np.abs(Qe50).sum())),
      " Q[0,0]", repr(float(Qe50[0, 0])), " Q[49,29]", repr(float(Qe50[49, 29])),
      " Q[10,3]", repr(float(Qe50[10, 3])), " Q[25,17]", repr(float(Qe50[25, 17])))

# Linear algebra: least squares by QR (numpy.linalg.lstsq, NumPy 2.3.3). `Examples.lineFit`: a line
# through (0, 1), (1, 2), (2, 2), (3, 4); exact answer (0.9, 0.9) (normal equations
# 4 c0 + 6 c1 = 9, 6 c0 + 14 c1 = 18).
Al = np.array([[1.0, 0.0], [1.0, 1.0], [1.0, 2.0], [1.0, 3.0]])
print("lstsq lineFit:", repr(np.linalg.lstsq(Al, np.array([1.0, 2.0, 2.0, 4.0]), rcond=None)[0].tolist()))
# the 50x10 problem `A[i, j] = (((13 i + 29 j + 7 i j + 3 i^2) % 31) - 15) / 15`, `b_i = (((5 i + 3) % 17) - 8) / 4`
A50 = np.array([[(((13 * i + 29 * j + 7 * i * j + 3 * i * i) % 31) - 15) / 15 for j in range(10)]
                for i in range(50)])
b50l = np.array([(((5 * i + 3) % 17) - 8) / 4 for i in range(50)])
x50, res50, rk50, sv50 = np.linalg.lstsq(A50, b50l, rcond=None)
print("lstsq 50x10: cond", repr(float(np.linalg.cond(A50))), " rank", int(rk50), " x =", repr(x50.tolist()),
      " sum x", repr(float(x50.sum())), " ||A x - b||", repr(float(np.linalg.norm(A50 @ x50 - b50l))),
      " max |A^T (A x - b)|", repr(float(np.abs(A50.T @ (A50 @ x50 - b50l)).max())))
# a square nonsingular system: the pivoting 3x3 matrix of the LU tests
print("lstsq 3x3:", repr(np.linalg.lstsq(np.array([[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]]),
                                         np.array([1.0, 2.0, 3.0]), rcond=None)[0].tolist()))

# Linear algebra: Hessenberg reduction `hessenberg` (SciPy 1.16.2, NumPy 2.3.3):
# `scipy.linalg.hessenberg(A, calc_q=True)` is LAPACK `dgehrd` + `dorghr` with the `dlarfg` signs of
# `QR.step`, so `H` and `Q` agree entry by entry. `A = Q H Q^T`.
def hess_refs(M):
    M = np.array(M, dtype=float)
    H, Q = sla.hessenberg(M, calc_q=True)
    return H, Q

for name, M in [("generic 5x5", [[1.0, 2.0, 3.0, 4.0, 5.0], [2.0, -1.0, 0.0, 3.0, 1.0],
                                  [4.0, 1.0, 2.0, -2.0, 0.0], [0.5, 3.0, -1.0, 1.0, 2.0],
                                  [3.0, 0.0, 2.0, 1.0, -4.0]]),
                ("zero column 5x5", [[1.0, 2.0, 3.0, 4.0, 5.0], [2.0, -1.0, 0.0, 3.0, 1.0],
                                      [0.0, 1.0, 2.0, -2.0, 0.0], [0.0, 3.0, -1.0, 1.0, 2.0],
                                      [0.0, 0.0, 2.0, 1.0, -4.0]]),
                ("1x1", [[3.0]]),
                ("2x2", [[1.0, 2.0], [3.0, 4.0]])]:
    H, Q = hess_refs(M)
    print(f"hessenberg {name}: H =", repr(H.tolist()), " Q =", repr(Q.tolist()))

# the 50x50 nonsymmetric matrix `A[i, j] = (((37 i + 91 j + 17 i j + 5 i^2 j) % 101) - 50) / 50`
# (the first 50 columns of the 50x30 QR matrix pattern; full rank)
Hs50 = np.array([[(((37 * i + 91 * j + 17 * i * j + 5 * i * i * j) % 101) - 50) / 50
                  for j in range(50)] for i in range(50)])
print("hessenberg 50x50: cond", repr(float(np.linalg.cond(Hs50))), " rank", int(np.linalg.matrix_rank(Hs50)))
H50, Qh50 = hess_refs(Hs50)
print("hessenberg 50x50: sum H", repr(float(H50.sum())), " sum |H|", repr(float(np.abs(H50).sum())),
      " sum Q", repr(float(Qh50.sum())), " sum |Q|", repr(float(np.abs(Qh50).sum())),
      " trace H", repr(float(np.trace(H50))), " ||H||_F", repr(float(np.linalg.norm(H50))),
      " ||A||_F", repr(float(np.linalg.norm(Hs50))),
      " max |Q H Q^T - A|", repr(float(np.abs(Qh50 @ H50 @ Qh50.T - Hs50).max())),
      " max |Q^T Q - I|", repr(float(np.abs(Qh50.T @ Qh50 - np.eye(50)).max())),
      " H[0,0], H[1,0], H[10,9], H[49,49], H[0,49], H[49,48]:",
      [repr(float(H50[a, b])) for a, b in [(0, 0), (1, 0), (10, 9), (49, 49), (0, 49), (49, 48)]],
      " Q[1,1], Q[25,10], Q[49,49]:", [repr(float(Qh50[a, b])) for a, b in [(1, 1), (25, 10), (49, 49)]])

# Linear algebra: `Schur.eigenvalues` reads (re, im) from the diagonal blocks of a quasi-upper-
# triangular factor. numpy.linalg.eigvals (NumPy 2.3.3, LAPACK dgeev) of the same matrices; for a
# real 2x2 block we output `mid + sqrt(delta)` first, numpy has the smaller one first.
for name, M in [("upper triangular 3x3", [[2.0, 1.0, 3.0], [0.0, -1.0, 4.0], [0.0, 0.0, 5.0]]),
                ("complex block [[1,-5],[2,1]]", [[1.0, -5.0], [2.0, 1.0]]),
                ("4x4 complex block between 1x1 blocks",
                 [[3.0, 1.0, 2.0, 1.0], [0.0, 1.0, -5.0, 2.0], [0.0, 2.0, 1.0, 0.5], [0.0, 0.0, 0.0, -2.0]]),
                ("real 2x2 block [[1,2],[3,4]]", [[1.0, 2.0], [3.0, 4.0]]),
                ("1x1", [[7.0]])]:
    w = np.linalg.eigvals(np.array(M))
    print(f"schur eigenvalues {name}: re =", repr(w.real.tolist()), " im =", repr(w.imag.tolist()))

# Linear algebra: the kernels of the QR algorithm (`Impl/Schur.lean`). `Schur.lanv2` on a 2x2 block
# against `scipy.linalg.schur(B, output='real')` (SciPy 1.16.2): for n = 2, LAPACK `dgees` -> `dhseqr`
# -> `dlahqr` goes straight to `dlanv2` (no QR step), so `T` and `Z` are the `dlanv2` standardization
# `T = G^T B G`, `Z = G`. In the real case `T[1,0] = 0`; in the complex case `T[0,0] = T[1,1]` and
# `T[0,1] T[1,0] < 0`.
lanv2_blocks = [("real p<0", [[1.0, 2.0], [3.0, 4.0]]),
                ("real p>0", [[4.0, 1.0], [-0.5, -1.0]]),
                ("complex sigma<0", [[4.0, -5.0], [2.0, 1.5]]),
                ("complex sigma>0", [[-2.0, 3.0], [-1.0, 0.5]]),
                ("standard [[0.5,-1.25],[3,0.5]]", [[0.5, -1.25], [3.0, 0.5]])]
for name, B in lanv2_blocks:
    T, Z = sla.schur(np.array(B), output='real')
    print(f"lanv2 2x2 {name}: T =", repr(T.tolist()), " Z =", repr(Z.tolist()))

# the 4x4 cases: the block at rows and columns 1, 2 of `T4`, with `Q4` orthogonal; the expected result
# is `G4^T T4 G4` and `Q4 G4`, `G4` the identity with the 2x2 `Z` of SciPy at 1, 2, and the block
# itself replaced by SciPy's `T` (exact zero below it in the real case)
Q4 = np.array([[0.6, 0.0, 0.8, 0.0], [0.0, 0.6, 0.0, -0.8], [-0.8, 0.0, 0.6, 0.0], [0.0, 0.8, 0.0, 0.6]])
for name, blk in [("real", [[1.0, 2.0], [3.0, 4.0]]), ("complex", [[4.0, -5.0], [2.0, 1.5]])]:
    T4 = np.array([[2.0, 1.0, -1.0, 0.5], [1.5, 0.0, 0.0, 1.0], [0.0, 0.0, 0.0, -2.0], [0.0, 0.0, 0.75, -1.0]])
    T4[1:3, 1:3] = blk
    T2, Z2 = sla.schur(np.array(blk), output='real')
    G4 = np.eye(4); G4[1:3, 1:3] = Z2
    Tr = G4.T @ T4 @ G4; Tr[1:3, 1:3] = T2
    print(f"lanv2 4x4 {name}: T4 =", repr(T4.tolist()), " T =", repr(Tr.tolist()), " Q =", repr((Q4 @ G4).tolist()))

# `Schur.francisStep` on the full window of two 6x6 upper Hessenberg matrices (tested by its
# identities: `Q^T A Q = T`, `Q^T Q = I`, exact zeros below the subdiagonal). The eigenvalues
# (numpy.linalg.eigvals, NumPy 2.3.3) the trailing entries converge to: a complex pair for `F1`
# (`t[4,3] -> 0`, the trailing 2x2 block has the pair 0.926 +- 0.691 i), a real eigenvalue for `F2`
# (`t[5,4] -> 0`, `t[5,5]` the eigenvalue).
F1 = np.array([[4.0, 1, -2, 3, 0.5, 1], [3, 2, 1, -1, 2, 0], [0, -1, 3, 2, 1, 1], [0, 0, 2, -2, 1, 3],
               [0, 0, 0, 1.5, 1, -1], [0, 0, 0, 0, 2, -3]])
F2 = np.array([[2.0, 1, 0.5, -1, 0.25, 1], [1, 3, 1, 0.5, -1, 2], [0, 1, -1, 2, 1, 0.5], [0, 0, 1, 4, -1, 1],
               [0, 0, 0, 0.5, 6, 1], [0, 0, 0, 0, 0.25, -5]])
for name, F in [("F1", F1), ("F2", F2)]:
    w = np.linalg.eigvals(F)
    print(f"francis {name}: eigenvalues re =", repr(w.real.tolist()), " im =", repr(w.imag.tolist()))

# Linear algebra: `schur` (the Francis double-shift QR iteration). Its `T` and `Q` are not
# compared with `scipy.linalg.schur` (`dhseqr` takes other shifts, so the blocks come in another
# order); the tests check `Q T Q^T = A`, `Q^T Q = I`, the shape of `T` and the eigenvalues read from
# `T` (`Schur.eigenvalues`) against numpy.linalg.eigvals (NumPy 2.3.3), both sorted by `(re, im)`.
def sorted_eigs(M):
    w = np.linalg.eigvals(np.array(M, dtype=float))
    w = sorted(w.tolist() if np.iscomplexobj(w) else [complex(x) for x in w], key=lambda z: (z.real, z.imag))
    return [z.real for z in w], [z.imag for z in w]

schur_cases = [
    ("Examples.schur", [[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 2.0]]),
    ("real 3x3", [[4.0, 1.0, 2.0], [1.0, 3.0, 0.0], [2.0, -1.0, 1.0]]),
    ("complex 4x4", [[1.0, 2.0, 0.0, -1.0], [-3.0, 1.0, 1.0, 2.0], [0.0, 1.0, 2.0, 1.0], [1.0, 0.0, -1.0, 3.0]]),
    # S diag(2, 2, -1, 3) S^-1 with S = [[1,2,0,1],[0,1,1,0],[1,0,1,0],[0,0,1,1]] (det 4): dyadic entries
    ("repeated 4x4", [[2.25, -0.5, -0.25, 0.75], [0.75, 0.5, -0.75, -0.75], [0.75, -1.5, 1.25, -0.75],
                      [1.0, -2.0, -1.0, 2.0]]),
    ("repeated symmetric 3x3", [[2.0, 1.0, 1.0], [1.0, 2.0, 1.0], [1.0, 1.0, 2.0]]),
    # defective: the double eigenvalue 2 of a Jordan block; numpy gets 2 +- 2.1e-8 (sqrt(eps) sensitivity)
    ("defective 2x2", [[3.0, 1.0], [-1.0, 1.0]]),
    ("symmetric 5x5", [[4.0, 1.0, 0.0, 2.0, 1.0], [1.0, 3.0, 1.0, 0.0, 0.0], [0.0, 1.0, 2.0, 1.0, 0.0],
                       [2.0, 0.0, 1.0, 5.0, 1.0], [1.0, 0.0, 0.0, 1.0, 1.0]]),
    # the cyclic permutation: zero shifts, the standard Francis step stalls; needs the exceptional shift
    ("cyclic 3x3", [[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]]),
]
for name, M in schur_cases:
    re, im = sorted_eigs(M)
    print(f"schur {name}: sorted eigenvalues re =", repr(re), " im =", repr(im))
# the 50x50 matrix of the Hessenberg tests
re50, im50 = sorted_eigs(Hs50)
print("schur 50x50: sorted eigenvalues re =", repr(re50), " im =", repr(im50),
      " max |lambda|", repr(float(np.abs(np.linalg.eigvals(Hs50)).max())),
      " complex pairs", sum(1 for x in im50 if x > 0))

# Linear algebra: `svd` (one-sided Jacobi). Singular values are compared with
# `scipy.linalg.svdvals` (SciPy 1.16.2, LAPACK `gesdd`), singular vectors with
# `numpy.linalg.svd(A, full_matrices=False)` (NumPy 2.3.3) up to the sign of each column pair
# `(u_k, v_k)` (the tests fix it by the sign of `u_k . u_np_k`); only for simple singular values.
import scipy.linalg as sla

svd_a53 = np.array([[1.0, 2.0, 0.5], [0.3, -1.0, 4.0], [2.5, 1.5, -0.5], [-1.0, 0.7, 2.0], [0.2, 3.0, 1.0]])
svd_rank = np.array([[1.0, 2.0, 3.0], [0.0, 1.0, 1.0], [2.0, -1.0, 1.0], [1.0, 1.0, 2.0]])  # col 2 = col 0 + col 1
svd_zcol = np.array([[1.0, 0.0, 2.0], [2.0, 0.0, -1.0], [0.0, 0.0, 3.0], [1.0, 0.0, 1.0]])  # zero column 1
svd_wide = np.array([[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]])
svd_ties = np.array([[2.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 2.0]])
svd_1x1 = np.array([[-4.0]])
svd_a50 = np.array([[((37 * i + 91 * j + 17 * i * j + 5 * i * i * j) % 101 - 50) / 50 for j in range(30)]
                    for i in range(50)])
for name, M in [("5x3", svd_a53), ("rank-deficient 4x3", svd_rank), ("zero column 4x3", svd_zcol),
                ("wide 2x3", svd_wide), ("ties 3x3", svd_ties), ("1x1", svd_1x1)]:
    U, s, Vt = np.linalg.svd(M, full_matrices=False)
    print(f"svd {name}: svdvals =", repr(sla.svdvals(M).tolist()))
    print(f"svd {name}: U =", repr(U.tolist()))
    print(f"svd {name}: V =", repr(Vt.T.tolist()))
s50 = sla.svdvals(svd_a50)
print("svd 50x30: sum sigma =", repr(float(s50.sum())), " sigma_0 =", repr(float(s50[0])),
      " sigma_29 =", repr(float(s50[-1])), " sum sigma^2 =", repr(float((s50 ** 2).sum())),
      " ||A||_F^2 =", repr(float((svd_a50 ** 2).sum())), " cond =", repr(float(s50[0] / s50[-1])))
print("svd 50x30: sigma[:5] =", repr(s50[:5].tolist()), " sigma[-3:] =", repr(s50[-3:].tolist()))

# Linear algebra: `SVD.truncate` (`U[:, :k] @ diag(s[:k]) @ Vh[:k]`, NumPy 2.3.3) and `lstsqMinNorm`
# (`numpy.linalg.lstsq(A, b, rcond=...)` and `scipy.linalg.pinv(A, rtol=...) @ b`, SciPy 1.16.2).
# `lstsq` treats `s <= rcond * s.max()` as zero, `pinv` keeps `s > rtol * s.max()`: the same rule as
# `lstsqMinNorm` (kept iff `rcond * sigma_0 < sigma_i`).
def truncations(M, name, ks):
    U, s, Vt = np.linalg.svd(M, full_matrices=False)
    for k in ks:
        T = U[:, :k] @ np.diag(s[:k]) @ Vt[:k]
        print(f"svd truncate {name} k={k}:", repr(T.tolist()), " ||A - T||_2 =", repr(float(np.linalg.norm(M - T, 2))))

truncations(svd_a53, "5x3", [0, 1, 2, 3])
truncations(svd_wide, "wide 2x3", [0, 1, 2])
truncations(svd_rank, "rank-deficient 4x3", [1, 2])

def minnorm(M, b, name, rcond):
    x, res, rank, sv = np.linalg.lstsq(M, b, rcond=rcond)
    x2 = sla.pinv(M, rtol=rcond) @ b
    assert np.allclose(x, x2, rtol=1e-12, atol=1e-13), (x, x2)
    print(f"lstsqMinNorm {name} (rcond={rcond!r}): x =", repr(x.tolist()), " rank", int(rank),
          " ||b - A x|| =", repr(float(np.linalg.norm(b - M @ x))), " sv =", repr(sv.tolist()))

eps_ = float(np.finfo(float).eps)
Al = np.array([[1.0, 0.0], [1.0, 1.0], [1.0, 2.0], [1.0, 3.0]])
bl = np.array([1.0, 2.0, 2.0, 4.0])
minnorm(Al, bl, "Examples.lineFitMinNorm", 0.0)
A50l = np.array([[(((13 * i + 29 * j + 7 * i * j + 3 * i * i) % 31) - 15) / 15 for j in range(10)]
                 for i in range(50)])
b50l = np.array([(((5 * i + 3) % 17) - 8) / 4 for i in range(50)])
minnorm(A50l, b50l, "50x10", 0.0)
b_rank = np.array([1.0, 2.0, 3.0, 4.0])
minnorm(svd_rank, b_rank, "rank-deficient 4x3", 4 * eps_)
minnorm(svd_wide, np.array([1.0, -2.0]), "wide 2x3", 3 * eps_)
b53 = np.array([1.0, -1.0, 2.0, 0.5, 3.0])
minnorm(svd_a53, b53, "5x3", 0.0)
minnorm(svd_a53, b53, "5x3 cut sigma_2", 0.6)
minnorm(svd_zcol, np.array([1.0, 2.0, 3.0, 4.0]), "zero column 4x3", 0.0)

# Benchmark `linalg.svd` (`bench/problems/linalg.svd.json`) and its test (`svdA100`): the 100x50
# matrix `A i j = (((13 i + 29 j + 7 i j + 3 i^2 + 11 j^2) % 103) - 51) / 51`; the checksum is
# `sum(sigma)` from `scipy.linalg.svdvals` (SciPy 1.16.2).
svd_a100 = np.array([[(((13 * i + 29 * j + 7 * i * j + 3 * i * i + 11 * j * j) % 103) - 51) / 51
                      for j in range(50)] for i in range(100)])
s100 = sla.svdvals(svd_a100)
print("svd 100x50: sum sigma =", repr(float(s100.sum())), " sigma[:3] =", repr(s100[:3].tolist()),
      " sigma_49 =", repr(float(s100[-1])), " sum sigma^2 =", repr(float((s100 ** 2).sum())),
      " cond =", repr(float(s100[0] / s100[-1])))

# Linear algebra: `arnoldi` (modified Gram-Schmidt, one pass, exact breakdown test). SciPy has no
# fixed-`k` Arnoldi (`scipy.sparse.linalg.eigs` calls ARPACK, which restarts and reorthogonalizes),
# so the reference is this NumPy 2.3.3 model of the same recurrence: `v_0 = b / ||b||`; for
# `j = 0..k-1`, `w = A v_j`, `h[i, j] = v_i . w` and `w -= h[i, j] v_i` for `i = 0..j` (the next
# product uses the updated `w`), `h[j+1, j] = ||w||`; `h[j+1, j] == 0` stops with `steps = j`,
# otherwise `v_{j+1} = w / h[j+1, j]`. `b = 0` gives the zero result with `steps = 0`.
def arnoldi_model(A, b, k):
    n = len(b)
    V = np.zeros((k + 1, n))
    H = np.zeros((k + 1, k))
    nb = np.linalg.norm(b)
    if nb == 0:
        return V, H, 0
    V[0] = b / nb
    steps = k
    for j in range(k):
        w = A @ V[j]
        for i in range(j + 1):
            H[i, j] = V[i] @ w
            w = w - H[i, j] * V[i]
        H[j + 1, j] = np.linalg.norm(w)
        if H[j + 1, j] == 0:
            steps = j
            break
        V[j + 1] = w / H[j + 1, j]
    return V, H, steps


def arnoldi_checks(A, V, H, k, name):
    # `A V_k = V_{k+1} H_k` and `V^T V = I`, over the vectors that exist
    print(name, "max |A V_k - V_{k+1} H_k| =", repr(float(np.abs(A @ V[:k].T - V.T @ H).max())),
          " max |V^T V - I| =", repr(float(np.abs(V @ V.T - np.eye(k + 1)).max())))


# the generic nonsymmetric 6x6 matrix `A[i, j] = (((5 i + 11 j + 3 i j + 2 i^2) % 13) - 6) / 4`
# with `b = [1, -2, 0.5, 3, -1, 2]` and `k = 4`
ar_a6 = np.array([[(((5 * i + 11 * j + 3 * i * j + 2 * i * i) % 13) - 6) / 4 for j in range(6)]
                  for i in range(6)])
ar_b6 = np.array([1.0, -2.0, 0.5, 3.0, -1.0, 2.0])
V6, H6, st6 = arnoldi_model(ar_a6, ar_b6, 4)
print("arnoldi 6x6 k=4: steps", st6, " H =", repr(H6.tolist()))
print("arnoldi 6x6 k=4: V =", repr(V6.tolist()))
arnoldi_checks(ar_a6, V6, H6, 4, "arnoldi 6x6 k=4:")
# the 50x50 matrix of the Hessenberg tests (`Hs50`) with `b_i = i - 20` and `k = 20`
ar_b50 = np.array([i - 20.0 for i in range(50)])
V50, H50a, st50 = arnoldi_model(Hs50, ar_b50, 20)
print("arnoldi 50x50 k=20: steps", st50, " sum H", repr(float(H50a.sum())),
      " sum |V|", repr(float(np.abs(V50).sum())), " H[1,0], H[20,19], H[0,0], H[19,19]:",
      [repr(float(H50a[a, b])) for a, b in [(1, 0), (20, 19), (0, 0), (19, 19)]])
arnoldi_checks(Hs50, V50, H50a, 20, "arnoldi 50x50 k=20:")
# exact breakdowns: the cyclic shift of size 3 with `b = e_0` and `k = 4` (steps 2, `h[3, 2] = 0`,
# `h[0, 2] = 1`); a diagonal matrix with `b = e_0` (steps 0, `h[0, 0] = d_0`)
shift3 = np.array([[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]])
Vs, Hs_, sts = arnoldi_model(shift3, np.array([1.0, 0.0, 0.0]), 4)
print("arnoldi shift3 k=4: steps", sts, " H =", repr(Hs_.tolist()), " V =", repr(Vs.tolist()))
Vd, Hd, std_ = arnoldi_model(np.diag([2.0, 3.0, 5.0]), np.array([1.0, 0.0, 0.0]), 3)
print("arnoldi diag(2,3,5) b=e_0 k=3: steps", std_, " H =", repr(Hd.tolist()))
# a mathematical breakdown of a generic matrix is not exact at Float (the test is relative to machinePrec): the Krylov space of
# a 3x3 matrix has dimension 3, and with `k = 4` the model has `h[3, 2]` at the rounding level
V3, H3, st3 = arnoldi_model(np.array([[4.0, 1.0, 2.0], [1.0, 3.0, 0.0], [2.0, -1.0, 1.0]]),
                            np.array([1.0, 2.0, 3.0]), 4)
print("arnoldi generic 3x3 k=4: steps", st3, " h[3,2] =", repr(float(H3[3, 2])),
      " h[4,3] =", repr(float(H3[4, 3])))

# Linear algebra: `lanczos` and `lanczosCoeffs` (the three-term recurrence in Paige's ordering, exact
# breakdown test, no reorthogonalization). SciPy has no fixed-`k` Lanczos (`eigsh` calls ARPACK),
# so the reference is this NumPy 2.3.3 model of the same recurrence: `v_0 = b / ||b||`, `v_{-1} = 0`,
# `beta_{-1} = 0`; for `j = 0..k-1`, `w = A v_j - beta_{j-1} v_{j-1}`, `alpha_j = v_j . w`,
# `w -= alpha_j v_j`, `beta_j = ||w||`; `beta_j == 0` stops with `steps = j`, otherwise
# `v_{j+1} = w / beta_j`. `b = 0` gives the zero result with `steps = 0`.
def lanczos_model(A, b, k):
    n = len(b)
    V = np.zeros((k + 1, n))
    alpha = np.zeros(k)
    beta = np.zeros(k)
    nb = np.linalg.norm(b)
    if nb == 0:
        return V, alpha, beta, 0
    V[0] = b / nb
    vprev = np.zeros(n)
    bprev = 0.0
    steps = k
    for j in range(k):
        w = A @ V[j] - bprev * vprev
        alpha[j] = V[j] @ w
        w = w - alpha[j] * V[j]
        beta[j] = np.linalg.norm(w)
        if beta[j] == 0:
            steps = j
            break
        V[j + 1] = w / beta[j]
        vprev = V[j]
        bprev = beta[j]
    return V, alpha, beta, steps


def lanczos_checks(A, V, alpha, beta, k, name):
    # `A V_k = V_{k+1} T_k` with `T_k` tridiagonal (`beta_{k-1}` couples to `v_k`), `V^T V = I`
    T = np.zeros((k + 1, k))
    for j in range(k):
        T[j, j] = alpha[j]
        T[j + 1, j] = beta[j]
        if j > 0:
            T[j - 1, j] = beta[j - 1]
    print(name, "max |A V_k - V_{k+1} T_k| =", repr(float(np.abs(A @ V[:k].T - V.T @ T).max())),
          " max |V^T V - I| =", repr(float(np.abs(V @ V.T - np.eye(k + 1)).max())))


# the symmetric matrices `S[i, j] = (((7 (i + j) + 3 i j + (i + j)^2) % m) - c) / d`: 8x8 with
# `(m, c, d) = (11, 5, 4)`, 50x50 with `(101, 50, 50)`
def lan_sym(n, m, c, d):
    return np.array([[(((7 * (i + j) + 3 * i * j + (i + j) ** 2) % m) - c) / d for j in range(n)]
                     for i in range(n)])


lan_a8 = lan_sym(8, 11, 5, 4)
lan_b8 = np.array([1.0, -1.0, 2.0, 0.5, -2.0, 1.0, 3.0, -0.5])
Vl8, al8, be8, stl8 = lanczos_model(lan_a8, lan_b8, 5)
print("lanczos 8x8 k=5: steps", stl8, " alpha =", repr(al8.tolist()), " beta =", repr(be8.tolist()))
print("lanczos 8x8 k=5: V =", repr(Vl8.tolist()))
lanczos_checks(lan_a8, Vl8, al8, be8, 5, "lanczos 8x8 k=5:")
lan_a50 = lan_sym(50, 101, 50, 50)
lan_b50 = np.array([i - 20.0 for i in range(50)])
Vl50, al50, be50, stl50 = lanczos_model(lan_a50, lan_b50, 20)
print("lanczos 50x50 k=20: steps", stl50, " sum alpha", repr(float(al50.sum())),
      " sum beta", repr(float(be50.sum())), " alpha[0], alpha[19], beta[0], beta[19]:",
      [repr(float(x)) for x in (al50[0], al50[19], be50[0], be50[19])])
lanczos_checks(lan_a50, Vl50, al50, be50, 20, "lanczos 50x50 k=20:")
# against the Arnoldi model on the same matrix: `alpha = diag H`, `beta = subdiag H`, `H` tridiagonal
Va50, Ha50, sta50 = arnoldi_model(lan_a50, lan_b50, 20)
print("lanczos vs arnoldi 50x50 k=20: max |alpha - diag H| =",
      repr(float(np.abs(al50 - np.diag(Ha50[:20])).max())),
      " max |beta - subdiag H| =", repr(float(np.abs(be50 - Ha50[np.arange(1, 21), np.arange(20)]).max())),
      " max |H above the superdiagonal| =",
      repr(float(max(abs(Ha50[i, j]) for i in range(21) for j in range(20) if j > i + 0 and i < j - 1))),
      " max |H[j-1,j] - beta[j-1]| =",
      repr(float(max(abs(Ha50[j - 1, j] - be50[j - 1]) for j in range(1, 20)))),
      " max |V_lanczos - V_arnoldi| =", repr(float(np.abs(Vl50 - Va50).max())))
# exact breakdown (dyadic arithmetic): `A = diag(1, 1, 3, 3)`, `b = (1, 1, 1, 1)`, `k = 4`:
# `v_0 = (1/2)(1,1,1,1)`, `alpha_0 = 2`, `beta_0 = 1`, `v_1 = (1/2)(-1,-1,1,1)`, `alpha_1 = 2`,
# `beta_1 = 0`: `steps = 1`
Vb, alb, beb, stb = lanczos_model(np.diag([1.0, 1.0, 3.0, 3.0]), np.ones(4), 4)
print("lanczos diag(1,1,3,3) b=1 k=4: steps", stb, " alpha =", repr(alb.tolist()),
      " beta =", repr(beb.tolist()), " V =", repr(Vb.tolist()))

# Linear algebra: Ritz values (`Arnoldi.ritzValues`, `LanczosCoeffs.ritzValues`): the eigenvalues of
# the leading `m x m` block of `H_k` / `T_k`, `m = min(steps + 1, k)`, by `numpy.linalg.eigvals`
# (nonsymmetric, sorted by `(re, im)`) and `numpy.linalg.eigvalsh` (symmetric, ascending), NumPy 2.3.3,
# of the blocks of the models above.
def sort_eigs(ev):
    return sorted([(float(z.real), float(z.imag)) for z in ev])


print("ritz arnoldi 6x6 k=4: eigvals(H[:4,:4]) sorted =", repr(sort_eigs(np.linalg.eigvals(H6[:4, :4]))))


def tridiag(alpha, beta, m):
    return np.diag(alpha[:m]) + np.diag(beta[:m - 1], 1) + np.diag(beta[:m - 1], -1)


print("ritz lanczos 8x8 k=5: eigvalsh(T_5) =", repr(np.linalg.eigvalsh(tridiag(al8, be8, 5)).tolist()))
print("ritz lanczos 50x50 k=20: eigvalsh(T_20) =",
      repr(np.linalg.eigvalsh(tridiag(al50, be50, 20)).tolist()),
      " smallest eigenvalue of A =", repr(float(np.linalg.eigvalsh(lan_a50)[0])))
# breakdown: the cyclic shift gives the cube roots of unity, `diag(1, 1, 3, 3)` with `b = (1, 1, 1, 1)`
# gives the eigenvalues 1 and 3 of `T_2 = [[2, 1], [1, 2]]`
print("ritz shift3 k=4: eigvals(H[:3,:3]) sorted =", repr(sort_eigs(np.linalg.eigvals(Hs_[:3, :3]))))
print("ritz diag(1,1,3,3) k=4: eigvalsh(T_2) =", repr(np.linalg.eigvalsh(tridiag(alb, beb, 2)).tolist()))
# `Examples.ritzValues`: Lanczos on the 1D Laplacian tridiag(-1, 2, -1) of size 20 with `b = ones`,
# `k = 5`, whose `T_5` eigenvalues are the Ritz values; the eigenvalues of the Laplacian are
# `2 - 2 cos(j pi / 21)`
lap20 = 2 * np.eye(20) - np.eye(20, k=1) - np.eye(20, k=-1)
Vlap, allap, belap, stlap = lanczos_model(lap20, np.ones(20), 5)
print("ritz Examples.ritzValues: steps", stlap, " alpha =", repr(allap.tolist()), " beta =",
      repr(belap.tolist()), " eigvalsh(T_5) =", repr(np.linalg.eigvalsh(tridiag(allap, belap, 5)).tolist()),
      " extreme eigenvalues of A =", repr(np.linalg.eigvalsh(lap20)[[0, -1]].tolist()))

# Benchmark `linalg.eigen-iterative` (`bench/problems/linalg.eigen-iterative.json`) and its tests:
# `k = 60` steps of the Lanczos recurrence of `lanczosCoeffs` on the 1D Laplacian `tridiag(-1, 2, -1)`
# of size `n = 2000` with `b = ones`, then the Ritz values (`scipy.linalg.eigh_tridiagonal` of the
# `alpha`, `beta` of the model above, NumPy 2.3.3 / SciPy 1.16.2); the checksum is the largest.
# SciPy has no fixed-`k` Lanczos (`eigsh` restarts), so the SciPy runner times this recurrence.
import scipy.sparse as sp
from scipy.linalg import eigh_tridiagonal


def lanczos_ritz_max(n, k):
    A = sp.diags([-np.ones(n - 1), 2.0 * np.ones(n), -np.ones(n - 1)], [-1, 0, 1], format="csr")
    alpha = np.zeros(k)
    beta = np.zeros(k)
    v = np.ones(n) / np.sqrt(float(n))
    vprev = np.zeros(n)
    bprev = 0.0
    for j in range(k):
        w = A @ v - bprev * vprev
        alpha[j] = v @ w
        w = w - alpha[j] * v
        beta[j] = np.linalg.norm(w)
        vprev, v, bprev = v, w / beta[j], beta[j]
    ev = eigh_tridiagonal(alpha, beta[:k - 1], eigvals_only=True)
    return float(ev.max()), float(ev.min())


rmax, rmin = lanczos_ritz_max(2000, 60)
print("benchmark linalg.eigen-iterative: n = 2000, k = 60: largest Ritz value", repr(rmax),
      " smallest", repr(rmin), " lambda_max(A) =", repr(2 - 2 * np.cos(2000 * np.pi / 2001)))

# Phase 7: conjugate gradients (`LinearAlgebra.cgInPlace`, `Impl/CG.lean`, `checkCGWith`).
# `cg_model` is the recurrence of `cgInPlace`, event by event, in NumPy 2.3.3 (the same arithmetic
# as the Lean code up to the order of summation of the dot products and norms). Order of the tests:
# the stopping test `||r|| <= max(rtol ||b||, atol)` for `x0`, then the breakdown `rho0 <= 0`; each
# iteration `q = A p`, `delta = p.q`, breakdown `delta <= 0` (counted, `x` unchanged),
# `x += alpha p`, `r -= alpha q`, the iteration is counted, stopping test, budget (`maxIter`),
# `z = M r`, `rho' = r.z`, breakdown `rho' <= 0`, `p = z + (rho'/rho) p`; then
# `matvecs = iterations + 2`. `scipy.sparse.linalg.cg` (SciPy 1.16.2) stops on `||r|| <
# max(atol, rtol ||b||)` at the start of the next iteration and reports no iteration count, so it
# is compared by `x` only.
from scipy.sparse.linalg import cg as sp_cg, LinearOperator


def cg_model(A, b, x0, rtol=1e-5, atol=0.0, maxiter=0, Minv=None):
    n = len(b)
    A = np.asarray(A)
    mv = (lambda v: A @ v) if not callable(A) else A
    M = Minv if Minv is not None else (lambda r: r.copy())
    thr = max(rtol * np.linalg.norm(b), atol)
    budget = maxiter if maxiter != 0 else 10 * n
    x = x0.copy()
    r = b - mv(x)
    if np.linalg.norm(r) <= thr:
        return x, "converged", 0, 2
    z = M(r)
    rho = r @ z
    if rho <= 0:
        return x, "breakdown", 0, 2
    p = z.copy()
    its = 0
    status = "maxIter"
    while its < budget:
        q = mv(p)
        delta = p @ q
        if delta <= 0:
            its += 1
            status = "breakdown"
            break
        alpha = rho / delta
        x = x + alpha * p
        r = r - alpha * q
        its += 1
        if np.linalg.norm(r) <= thr:
            status = "converged"
            break
        if its == budget:
            status = "maxIter"
            break
        z = M(r)
        rho2 = r @ z
        if rho2 <= 0:
            status = "breakdown"
            break
        p = z + (rho2 / rho) * p
        rho = rho2
    return x, status, its, its + 2


def cg_scipy(A, b, x0, rtol=1e-5, atol=0.0, maxiter=None, Minv=None):
    n = len(b)
    M = None if Minv is None else LinearOperator((n, n), matvec=Minv)
    x, info = sp_cg(A, b, x0=x0, rtol=rtol, atol=atol, maxiter=maxiter, M=M)
    return x, info


def cg_report(name, A, b, x0, rtol, atol=0.0, maxiter=0, Minv=None, scipy_maxiter=None):
    xm, st, its, mv = cg_model(A, b, x0, rtol, atol, maxiter, Minv)
    xs, info = cg_scipy(A, b, x0, rtol, atol, scipy_maxiter, Minv)
    res = np.linalg.norm(b - A @ xm)
    print(f"cg {name}: model status {st} iterations {its} matvecs {mv} residual {res!r}"
          f" |x_model - x_scipy|_max {np.abs(xm - xs).max()!r} scipy info {info}")
    print(f"cg {name}: x_model sum {float(xm.sum())!r} sum|x| {float(np.abs(xm).sum())!r}"
          f" x_scipy sum {float(xs.sum())!r}")
    return xm, xs


lap20c = 2 * np.eye(20) - np.eye(20, k=1) - np.eye(20, k=-1)
ones20 = np.ones(20)
xex20 = np.array([(i + 1) * (20 - i) / 2 for i in range(20)])
print("cg laplacian20: exact solution error of A x*=b:", np.abs(lap20c @ xex20 - ones20).max())
xm, xs = cg_report("laplacian20 rtol 1e-10", lap20c, ones20, np.zeros(20), 1e-10)
print("cg laplacian20: |x_model - exact| =", np.abs(xm - xex20).max(), " |x_scipy - exact| =",
      np.abs(xs - xex20).max(), " ||b - A x_model|| =", np.linalg.norm(ones20 - lap20c @ xm))
print("cg laplacian20: x_model =", repr(xm.tolist()))
for mi in (3, 7):
    xm, xs = cg_report(f"laplacian20 maxIter {mi}", lap20c, ones20, np.zeros(20), 1e-10,
                       maxiter=mi, scipy_maxiter=mi)
    print(f"cg laplacian20 maxIter {mi}: x_model =", repr(xm.tolist()))

n50 = 50
cho50 = np.array([[60.0 if i == j else (((7 * (i + j) + i * j) % 11) - 5.0) / 10.0
                   for j in range(n50)] for i in range(n50)])
b50 = np.array([i - 20.0 for i in range(n50)])
print("cg cholD50: symmetric", np.abs(cho50 - cho50.T).max(), " min eig",
      np.linalg.eigvalsh(cho50)[0], " cond", np.linalg.cond(cho50))
xm, xs = cg_report("choleskyD50 rtol 1e-10", cho50, b50, np.zeros(n50), 1e-10)
xd = np.linalg.solve(cho50, b50)
print("cg cholD50: |x_model - solve| =", np.abs(xm - xd).max(), " sum solve =", repr(float(xd.sum())))
dg = np.diag(cho50)
xmj, xsj = cg_report("choleskyD50 Jacobi rtol 1e-10", cho50, b50, np.zeros(n50), 1e-10,
                     Minv=lambda r: r / dg)
# the scaled matrix S A S, S = diag(1 + (i % 4) / 2): Jacobi is no longer a scalar
sc50 = np.array([1.0 + (i % 4) / 2 for i in range(n50)])
cgs50 = (sc50[:, None] * cho50) * sc50[None, :]
dgs = np.diag(cgs50)
print("cg scaled50: min eig", np.linalg.eigvalsh(cgs50)[0], " cond", np.linalg.cond(cgs50))
xm, xs = cg_report("scaled50 rtol 1e-10", cgs50, b50, np.zeros(n50), 1e-10)
xmj, xsj = cg_report("scaled50 Jacobi rtol 1e-10", cgs50, b50, np.zeros(n50), 1e-10,
                     Minv=lambda r: r / dgs)
xds = np.linalg.solve(cgs50, b50)
print("cg scaled50: |x_model - solve| =", np.abs(xm - xds).max(), " |x_jacobi - solve| =",
      np.abs(xmj - xds).max(), " sum solve =", repr(float(xds.sum())))
# `x0 = 0` versus a generic `x0`
x0g = np.array([((3 * i) % 7) - 3.0 for i in range(n50)])
xm, xs = cg_report("choleskyD50 x0 generic rtol 1e-10", cho50, b50, x0g, 1e-10)
# exact `x0`: 0 iterations, converged, matvecs = 2; `b = 0`: 0 iterations
print("cg exact x0:", cg_model(lap20c, ones20, xex20, 1e-10)[1:])
print("cg b = 0:", cg_model(lap20c, np.zeros(20), np.zeros(20), 1e-10)[1:])
xm, xs = cg_report("laplacian20 b = 0, x0 = ones, atol 1e-8", lap20c, np.zeros(20), ones20, 1e-10,
                   atol=1e-8)
# breakdowns (dyadic data, exact in Float)
Ai = np.diag([1.0, -2.0])
print("cg breakdown delta:", cg_model(Ai, np.array([1.0, 1.0]), np.zeros(2), 1e-5))
print("cg breakdown rho0 (M = -I):",
      cg_model(np.diag([2.0, 3.0]), np.array([1.0, 2.0]), np.zeros(2), 1e-5, Minv=lambda r: -r))
print("cg breakdown rho' (A = 2 I, rtol = atol = -1):",
      cg_model(2 * np.eye(2), np.array([1.0, 2.0]), np.zeros(2), -1.0, -1.0))
print("cg exact x0 with negative threshold (rho0 = 0):",
      cg_model(lap20c, ones20, xex20, -1.0, -1.0)[1:])
# entries 0, 17 and 49 of the iterates of the three 50x50 cases (`b_i = i - 20`, `rtol = 1e-10`)
for name, Am, Mi in [("choleskyD50", cho50, None), ("scaled50", cgs50, None),
                     ("scaled50 Jacobi", cgs50, lambda r: r / dgs)]:
    xm_, _, its_, _ = cg_model(Am, b50, np.zeros(n50), 1e-10, Minv=Mi)
    print(f"cg {name} (its {its_}): x[0], x[17], x[49] =", repr(xm_[[0, 17, 49]].tolist()),
          " sum", repr(float(xm_.sum())), " sum|x|", repr(float(np.abs(xm_).sum())))

# Phase 7: one GMRES cycle (`Impl/GMRES.lean`, `GMRES.cycle`, `checkGMRESCycle`). `gmres_cycle_model`
# is the cycle event by event in NumPy 2.3.3 (the same arithmetic as the Lean code up to the order
# of summation of the dot products and norms): from `v_0 = (1 / beta) r_0`, `g = beta e_0`, step `j`
# is `z = M v_j`, `w = A z`, modified Gram-Schmidt `h[i, j] = v_i . w`, `w -= h[i, j] v_i` for
# `i = 0..j`, `h[j+1, j] = ||w||`; the earlier rotations `i = 0..j-1` map
# `(a, b) = (h[i, j], h[i+1, j])` to `(c_i a + s_i b, -s_i a + c_i b)`; the new rotation is
# `givens(h[j, j], h[j+1, j])` (scaled as `Impl/Givens.lean`), `h[j, j] = c a + s b`,
# `h[j+1, j] = 0`, `g[j+1] = -s g[j]`, `g[j] = c g[j]`. A step with `||w|| == 0` is a lucky
# breakdown (`converged` if `r_jj != 0`, `breakdown` with one solution column fewer if
# `r_jj == 0`); otherwise `v_{j+1} = (1 / ||w||) w` and the stopping test `|g[j+1]| <= thr`.
# `fuel` is the iteration budget (`maxIter` when it runs out); a full cycle returns `None`.
def givens_model(a, b):
    m = max(abs(a), abs(b))
    if m == 0:
        return 1.0, 0.0
    x, y = a / m, b / m
    r = m * np.sqrt(x * x + y * y)
    return a / r, b / r


def gmres_cycle_model(A, r0, m, thr=-1.0, fuel=None, Minv=None):
    n = len(r0)
    M = Minv if Minv is not None else (lambda v: v.copy())
    fuel = m + 1 if fuel is None else fuel
    V = np.zeros((m + 1, n))
    H = np.zeros((m + 1, m))      # rotated in place
    Hu = np.zeros((m + 1, m))     # the unrotated H-bar, for the least squares check
    cs, sn, g = np.zeros(m), np.zeros(m), np.zeros(m + 1)
    beta = np.linalg.norm(r0)
    V[0] = (1 / beta) * r0
    g[0] = beta
    j, out = 0, None
    while True:
        if fuel == 0:
            return V, H, Hu, cs, sn, g, j, j, "maxIter"
        if j >= m:
            return V, H, Hu, cs, sn, g, j, j, None
        fuel -= 1
        w = A @ M(V[j])
        for i in range(j + 1):
            H[i, j] = V[i] @ w
            w = w - H[i, j] * V[i]
        bnorm = np.linalg.norm(w)
        H[j + 1, j] = bnorm
        Hu[:, j] = H[:, j]
        for i in range(j):
            a, b = H[i, j], H[i + 1, j]
            H[i, j], H[i + 1, j] = cs[i] * a + sn[i] * b, -sn[i] * a + cs[i] * b
        a, b = H[j, j], H[j + 1, j]
        c, s = givens_model(a, b)
        H[j, j] = c * a + s * b
        H[j + 1, j] = 0.0
        g[j + 1] = -s * g[j]
        g[j] = c * g[j]
        cs[j], sn[j] = c, s
        if bnorm == 0:
            if H[j, j] == 0:
                return V, H, Hu, cs, sn, g, j + 1, j, "breakdown"
            return V, H, Hu, cs, sn, g, j + 1, j + 1, "converged"
        V[j + 1] = (1 / bnorm) * w
        if abs(g[j + 1]) <= thr:
            return V, H, Hu, cs, sn, g, j + 1, j + 1, "converged"
        j += 1


from scipy.linalg import solve_triangular

# the generic nonsymmetric 6x6 `ar_a6` with `r_0 = ar_b6` (so `v_0` is that of the Arnoldi test)
# and `m = 4`, no preconditioner, threshold -1 (never passes)
Vg, Hg, Hug, csg, sng, gg, stg, colg, outg = gmres_cycle_model(ar_a6, ar_b6, 4)
print("gmres cycle 6x6 m=4: steps", stg, " columns", colg, " outcome", outg)
print("gmres cycle 6x6 m=4: unrotated H-bar equals the Arnoldi model:",
      np.abs(Hug - H6).max(), " basis:", np.abs(Vg - V6).max())
print("gmres cycle 6x6 m=4: rotated h =", repr(Hg.tolist()))
print("gmres cycle 6x6 m=4: g =", repr(gg.tolist()))
print("gmres cycle 6x6 m=4: cs =", repr(csg.tolist()), " sn =", repr(sng.tolist()))
print("gmres cycle 6x6 m=4: V =", repr(Vg.tolist()))
beta6 = np.linalg.norm(ar_b6)
e0b = np.zeros(5)
e0b[0] = beta6
ylq = np.linalg.lstsq(Hug, e0b, rcond=None)[0]
print("gmres cycle 6x6 m=4: min_y ||beta e_0 - H y|| (lstsq) =", repr(float(np.linalg.norm(e0b - Hug @ ylq))),
      " |g[4]| =", repr(float(abs(gg[4]))))
yg = solve_triangular(Hg[:4, :4], gg[:4], lower=False)
print("gmres cycle 6x6 m=4: y (solve_triangular) =", repr(yg.tolist()),
      " |y - y_lstsq| =", np.abs(yg - ylq).max())
xg = Vg[:4].T @ yg
print("gmres cycle 6x6 m=4: V y =", repr(xg.tolist()),
      " ||b - A V y|| =", repr(float(np.linalg.norm(ar_b6 - ar_a6 @ xg))))
# stopping test in the middle of the cycle: |g| after each step, and the budget
# (the residual after step `j` is `|g[j+1]|` at that time, `beta |s_0 ... s_j|`; the final `g[j+1]`
# is that value times `c_{j+1}`)
print("gmres cycle 6x6 m=4: residual after each step =",
      repr([float(beta6 * np.prod(np.abs(sng[:j + 1]))) for j in range(4)]))
r = gmres_cycle_model(ar_a6, ar_b6, 4, thr=3.0)
print("gmres cycle 6x6 m=4 thr = 3: steps", r[6], " columns", r[7], " outcome", r[8],
      " |g[3]| =", repr(float(abs(r[5][3]))))
r = gmres_cycle_model(ar_a6, ar_b6, 4, fuel=2)
print("gmres cycle 6x6 m=4 fuel 2: steps", r[6], " columns", r[7], " outcome", r[8],
      " g[0..3) =", repr(r[5][:3].tolist()))
# exact lucky breakdowns: the cyclic shift of size 3 and the nilpotent shift, b = e_0, m = 4
for name, Ab in [("cyclic shift", shift3),
                 ("nilpotent shift", np.array([[0.0, 0, 0], [1, 0, 0], [0, 1, 0]]))]:
    Vb, Hb, Hub, csb, snb, gb, stb, colb, outb = gmres_cycle_model(Ab, np.array([1.0, 0, 0]), 4)
    yb = solve_triangular(Hb[:colb, :colb], gb[:colb], lower=False) if colb > 0 else np.zeros(0)
    xb = Vb[:colb].T @ yb
    print(f"gmres cycle {name} m=4: steps {stb} columns {colb} outcome {outb}"
          f" h[3,2] unrotated {Hub[3, 2]} r22 {Hb[2, 2]}")
    print(f"gmres cycle {name} m=4: rotated h =", repr(Hb.tolist()), " g =", repr(gb.tolist()),
          " cs =", repr(csb.tolist()), " sn =", repr(snb.tolist()))
    print(f"gmres cycle {name} m=4: y =", repr(yb.tolist()), " x = V y =", repr(xb.tolist()),
          " ||b - A x|| =", np.linalg.norm(np.array([1.0, 0, 0]) - Ab @ xb))

# Phase 7: restarted GMRES (`LinearAlgebra.gmresInPlace`, `Impl/GMRES.lean`, `checkGMRESWith`).
# `gmres_model` is the driver of `GMRES.outer`/`gmresInPlace` around `gmres_cycle_model`: every
# cycle computes `r = b - A x`, `beta = ||r||` and counts itself; `beta <= thr` or `beta == 0`
# (negative threshold) is `converged`, `maxIt <= its` is `maxIter`; otherwise a cycle of length `m`
# (`restart`, or `maxIt = 10 n` for `restart = 0`) with the budget `maxIt - its`, `y` by back
# substitution of its `c` columns, `x += M (V y)`; the run stops with the cycle's outcome, a full
# cycle (`None`) is followed by the next one. `matvecs = iterations + cycles + 1`.
# `scipy.sparse.linalg.gmres` (SciPy 1.16.2) counts restart cycles in `maxiter`, applies `M` on the
# left and stops on `||b - A x|| <= max(atol, rtol ||b||)`: it is compared by `x` only, unpreconditioned.
from scipy.sparse.linalg import gmres as sp_gmres


def gmres_model(A, b, x0, rtol=1e-5, atol=0.0, maxiter=0, restart=20, Minv=None):
    n = len(b)
    max_it = maxiter if maxiter != 0 else 10 * n
    m = max_it if restart == 0 else restart
    M = Minv if Minv is not None else (lambda v: v.copy())
    thr = max(rtol * np.linalg.norm(b), atol)
    x = x0.copy()
    its = cycles = 0
    for _ in range(max_it + 1):
        r = b - A @ x
        beta = np.linalg.norm(r)
        cycles += 1
        if beta <= thr or beta == 0:
            return x, "converged", its, cycles, its + cycles + 1
        if max_it <= its:
            return x, "maxIter", its, cycles, its + cycles + 1
        V, H, Hu, cs, sn, g, steps, c, out = gmres_cycle_model(A, r, m, thr, max_it - its, Minv)
        y = solve_triangular(H[:c, :c], g[:c], lower=False) if c > 0 else np.zeros(0)
        u = V[:c].T @ y if c > 0 else np.zeros(n)
        x = x + M(u)
        its += steps
        if out is not None:
            return x, out, its, cycles, its + cycles + 1
    return x, "maxIter", its, cycles, its + cycles + 1


def gmres_report(name, A, b, x0, idx=(0, 17, 49), **kw):
    x, st, its, cyc, mv = gmres_model(A, b, x0, **kw)
    res = float(np.linalg.norm(b - A @ x))
    print(f"gmres {name}: status {st} iterations {its} cycles {cyc} matvecs {mv} residual {res!r}"
          f" x[idx] = {repr(x[list(idx)].tolist())} sum {float(x.sum())!r} sum|x| {float(np.abs(x).sum())!r}")
    return x


# `Examples.gmresConvection`: tridiag(-1.5, 2, -0.5) of size 10, b = 1, x0 = 0, rtol = 1e-10,
# the default restart 20
conv10 = 2 * np.eye(10) - 1.5 * np.eye(10, k=-1) - 0.5 * np.eye(10, k=1)
ones10 = np.ones(10)
xc = gmres_report("convection10 rtol 1e-10", conv10, ones10, np.zeros(10), idx=(0, 4, 9), rtol=1e-10)
xcs, infocs = sp_gmres(conv10, ones10, x0=np.zeros(10), rtol=1e-10, atol=0.0, restart=20, maxiter=10)
xce = np.linalg.solve(conv10, ones10)
print("gmres convection10: solve x =", repr(xce.tolist()), " |model - solve| =",
      np.abs(xc - xce).max(), " scipy info", infocs, " |scipy - solve| =", np.abs(xcs - xce).max(),
      " |model - scipy| =", np.abs(xc - xcs).max())

xc4 = gmres_report("convection10 restart 4 rtol 1e-10", conv10, ones10, np.zeros(10), idx=(0, 4, 9),
                   rtol=1e-10, restart=4)
print("gmres convection10 restart 4: |model - solve| =", np.abs(xc4 - xce).max())

# the nonsymmetric 50x50 `gmresA50 = diag(30 s_i^2) + off`, `off_ij = (((5 i + 11 j + 3 i j + 2 i^2)
# % 13) - 6) / 4` (the `arnoldiA6` formula), `s_i = 1 + (i % 4) / 2`, `b_i = i - 20`
gs50 = np.array([1.0 + (i % 4) / 2 for i in range(n50)])
goff50 = np.array([[(((5 * i + 11 * j + 3 * i * j + 2 * i * i) % 13) - 6.0) / 4.0
                    for j in range(n50)] for i in range(n50)])
gA50 = np.diag(30.0 * gs50 * gs50) + goff50
gdg = np.diag(gA50)
print("gmres gA50: cond", np.linalg.cond(gA50), " min |eig|", np.abs(np.linalg.eigvals(gA50)).min(),
      " asymmetry", np.abs(gA50 - gA50.T).max())
xg_ex = np.linalg.solve(gA50, b50)
print("gmres gA50: solve x[0, 17, 49] =", repr(xg_ex[[0, 17, 49]].tolist()), " sum",
      repr(float(xg_ex.sum())))
for rs in (0, 5):
    xs_, info_ = sp_gmres(gA50, b50, x0=np.zeros(n50), rtol=1e-10, atol=0.0,
                          restart=(n50 if rs == 0 else rs), maxiter=200)
    print(f"gmres gA50 scipy restart {rs or 'none'}: info {info_} x[0, 17, 49] ="
          f" {repr(xs_[[0, 17, 49]].tolist())} sum {float(xs_.sum())!r}"
          f" ||b - A x|| {np.linalg.norm(b50 - gA50 @ xs_)!r} |scipy - solve| {np.abs(xs_ - xg_ex).max()!r}")
    for jac in (False, True):
        xm_ = gmres_report(f"gA50 restart {rs} {'Jacobi' if jac else 'plain'} rtol 1e-10", gA50, b50,
                           np.zeros(n50), rtol=1e-10, restart=rs,
                           Minv=(lambda v: v / gdg) if jac else None)
        print(f"   |model - solve| {np.abs(xm_ - xg_ex).max()!r} |model - scipy| {np.abs(xm_ - xs_).max()!r}")
# the budget: restart 0 is one cycle of length maxIter, restart 5 several; the budget ends the
# run inside a cycle (maxIter 12, restart 5: 5 + 5 + 2) or at the end of one (maxIter 10)
gmres_report("gA50 restart 0 maxIter 5", gA50, b50, np.zeros(n50), rtol=1e-10, restart=0, maxiter=5)
gmres_report("gA50 restart 5 maxIter 12", gA50, b50, np.zeros(n50), rtol=1e-10, restart=5, maxiter=12)
gmres_report("gA50 restart 5 maxIter 10", gA50, b50, np.zeros(n50), rtol=1e-10, restart=5, maxiter=10)
gmres_report("gA50 restart 0 Jacobi maxIter 12 (converges in 12)", gA50, b50, np.zeros(n50),
             rtol=1e-10, restart=0, maxiter=12, Minv=lambda v: v / gdg)
gmres_report("gA50 restart 0 Jacobi maxIter 11", gA50, b50, np.zeros(n50), rtol=1e-10,
             restart=0, maxiter=11, Minv=lambda v: v / gdg)
# exact `x0` and `b = 0`
print("gmres exact x0:", gmres_model(lap20c, ones20, xex20, rtol=1e-10)[1:])
print("gmres exact x0, negative threshold:", gmres_model(lap20c, ones20, xex20, rtol=-1.0, atol=-1.0)[1:])
print("gmres b = 0:", gmres_model(lap20c, np.zeros(20), np.zeros(20), rtol=1e-10)[1:])
xz = gmres_report("laplacian20 b = 0, x0 = ones, atol 1e-8", lap20c, np.zeros(20), ones20, idx=(0, 10, 19),
                  rtol=1e-10, atol=1e-8)
# exact lucky breakdowns (cyclic shift: converged; nilpotent shift: breakdown) and the stagnation
# of GMRES(2) on the cyclic shift
shift3g = np.array([[0.0, 0, 1], [1, 0, 0], [0, 1, 0]])
nil3g = np.array([[0.0, 0, 0], [1, 0, 0], [0, 1, 0]])
e0g = np.array([1.0, 0, 0])
for name, Ab, kw in [("cyclic shift", shift3g, {}), ("nilpotent shift", nil3g, {}),
                     ("cyclic shift restart 3", shift3g, {"restart": 3}),
                     ("cyclic shift restart 2 (stagnates)", shift3g, {"restart": 2})]:
    gmres_report(name, Ab, e0g, np.zeros(3), idx=(0, 1, 2), **kw)

# Benchmark `linalg.iterative` (`bench/problems/linalg.iterative.json`): `LinearAlgebra.cg` on the
# matrix-free 1D Laplacian `tridiag(-1, 2, -1)` of size `n = 1000` with `b = 1`, `x0 = 0`,
# `rtol = 1e-10`, `atol = 0` (`scipy.sparse.linalg.cg`, SciPy 1.16.2, and `cg_model` of this
# script). With `b = 1` the Krylov space has dimension `n / 2`, so CG terminates exactly after 500
# iterations and, the data being dyadic, returns the exact integers `x_i = (i + 1)(n - i) / 2`:
# the largest entry is `125250.0` (error `0.0` in float64) whatever `rtol` is. The tracked and the
# recomputed residual norms agree at every iteration (they are `566.39…`, `354.26…`, `142.13…`, `2.0`
# after 100, 250, 400, 499 iterations and exactly `0` at 500).
import scipy.sparse as sp_bench

n_it = 1000
a_it = sp_bench.diags([-np.ones(n_it - 1), 2.0 * np.ones(n_it), -np.ones(n_it - 1)], [-1, 0, 1],
                      format="csr")
b_it = np.ones(n_it)
x_it, info_it = sp_cg(a_it, b_it, rtol=1e-10, atol=0.0)
xe_it = np.array([(i + 1) * (n_it - i) / 2 for i in range(n_it)])
print("benchmark linalg.iterative: n = 1000, rtol = 1e-10: scipy info", info_it,
      " x_max", repr(float(x_it.max())), " |x - exact|_max", float(np.abs(x_it - xe_it).max()),
      " exact max", repr(float(xe_it.max())))

# Finite differences: stencils (`SciLeanTests/FiniteDifferences.lean`, `testFornberg`).
# `fornberg_vandermonde` is the defining linear system of the weights, the reference for the
# recursion at arbitrary nodes: `sum_j w_j (x_j - x0)^q = m! delta_{qm}`, `q < k`.
from fractions import Fraction
from math import factorial

print(f"finite differences: stencils (NumPy {np.__version__})")


def fornberg_vandermonde(nodes, x0, m):
    nodes = np.asarray(nodes, dtype=float)
    k = len(nodes)
    V = np.vander(nodes - x0, k, increasing=True)  # V[j, q] = (x_j - x0)^q
    c = np.zeros(k)
    if m < k:
        c[m] = factorial(m)
    return np.linalg.solve(V.T, c)


def fornberg_exact(nodes, x0, m):
    """The same solve in exact rational arithmetic (Gauss-Jordan on `Fraction`s)."""
    k = len(nodes)
    A = [[(Fraction(nodes[j]) - x0) ** q for j in range(k)] for q in range(k)]
    b = [Fraction(factorial(m)) if q == m else Fraction(0) for q in range(k)]
    for i in range(k):
        p = next(r for r in range(i, k) if A[r][i] != 0)
        A[i], A[p], b[i], b[p] = A[p], A[i], b[p], b[i]
        for r in range(k):
            if r != i and A[r][i] != 0:
                f = A[r][i] / A[i][i]
                A[r] = [a - f * c for a, c in zip(A[r], A[i])]
                b[r] -= f * b[i]
    return [b[i] / A[i][i] for i in range(k)]


def den_and_nums(ws):
    from math import lcm
    d = 1
    for w in ws:
        d = lcm(d, w.denominator)
    return d, [int(w * d) for w in ws]


# Fornberg's 1988 tables as `(m, k, denominator, numerators)`: centred nodes `-(k-1)/2 ... (k-1)/2`
# (`k = p + 1` points for the accuracy orders `p = 2, 4, 6, 8`) and forward nodes `0 ... n`; the
# rows of the Lean test `centredTable` and `forwardTable` (the classical tables, e.g. `m = 1`,
# `k = 5`: `(12, [1, -8, 0, 8, -1])`; `m = 2`, `k = 5`: `(12, [-1, 16, -30, 16, -1])`)
print("centred table rows (m, k, den, nums):")
for m in (1, 2, 3, 4):
    for k in (3, 5, 7, 9):
        nodes = list(range(-(k // 2), k // 2 + 1))
        d, nums = den_and_nums(fornberg_exact(nodes, 0, m))
        print(f"  ({m}, {k}, {d}, {nums}),")
print("forward table rows (m, k, den, nums):")
for m in (1, 2):
    for k in range(m + 1, 11):
        d, nums = den_and_nums(fornberg_exact(list(range(k)), 0, m))
        print(f"  ({m}, {k}, {d}, {nums}),")
for nodes, x0 in [([0.0, 0.1, 0.35, 0.7, 1.2], 0.3), ([-1.3, -0.4, 0.05, 0.9, 1.1, 2.0], 0.5)]:
    for m in range(len(nodes) + 1):
        w = fornberg_vandermonde(nodes, x0, m)
        print(f"fornberg_vandermonde nodes {nodes} x0 {x0} m {m}:", repr(w.tolist()))


# Finite differences: stencils on grid data (`testApply` of `SciLeanTests/FiniteDifferences.lean`).
# `stencil_apply_model` is the definition of `Stencil.apply`: the ghost values of `Boundary`
# (periodic, Dirichlet with linear extrapolation, Neumann with the mirrored node and `2 j h u'`;
# a mirrored index beyond the grid is clamped to the nearest node) and, for `oneSided`, the
# Fornberg weights on the window of the nearest `w = min(max(k, order + m), n)` nodes inside the
# grid (`0 ... w-1` if some `i + o_j < 0`, otherwise `n-w ... n-1`; `order + m` is `k` except for
# a centred stencil with odd `k - m`, where it is `k + 1`) by the Vandermonde solve.
def stencil_apply_model(offsets, weights, m, order, bc, h, u):
    n, k = len(u), len(offsets)

    def at(idx):
        if 0 <= idx < n:
            return u[idx]
        if bc[0] == "periodic":
            return u[idx % n]
        if bc[0] == "dirichlet":
            left, right = bc[1], bc[2]
            return left + (-idx - 1) * (left - u[0]) if idx < 0 else right + (idx - n) * (right - u[n - 1])
        if bc[0] == "neumann":
            left, right = bc[1], bc[2]
            if idx < 0:
                j = -idx
                return u[min(j, n - 1)] - 2 * j * h * left
            j = idx - n + 1
            return u[max(0, n - 1 - j)] + 2 * j * h * right
        raise ValueError("oneSided has no ghost values")

    out = []
    for i in range(n):
        pos = [i + o for o in offsets]
        if all(0 <= p < n for p in pos):
            s = sum(w * u[p] for w, p in zip(weights, pos))
        elif bc[0] == "oneSided":
            w_ = min(max(k, order + m), n)
            a = 0 if min(pos) < 0 else n - w_
            wts = fornberg_vandermonde(np.arange(w_), i - a, m)
            s = sum(wts[j] * u[a + j] for j in range(w_))
        else:
            s = sum(w * at(p) for w, p in zip(weights, pos))
        out.append(s / h ** m)
    return out


def apply_data(n):
    return [((7 * i * i + 3 * i) % 11) / 4 - 1 for i in range(n)]


APPLY_H = 0.3
APPLY_BCS = [("periodic",), ("dirichlet", 0.5, -0.25), ("neumann", 0.8, -1.1), ("oneSided",)]
APPLY_STENCILS = [("central2", [-1, 1], 1, 2), ("secondCentral2", [-1, 0, 1], 2, 2),
                  ("central4", [-2, -1, 1, 2], 1, 4), ("forward2", [0, 1, 2], 1, 2),
                  ("asymmetric", [-1, 0, 2], 1, 2)]
print("stencil_apply_model: u_i = ((7 i^2 + 3 i) % 11) / 4 - 1, h =", APPLY_H, "(the `applyRef` of the test;",
      "per stencil, per bc, n = 5 ... 8)")
for name, offs, m, order in APPLY_STENCILS:
    ws = [float(w) for w in fornberg_exact(offs, 0, m)]
    print(f"  -- {name}: offsets {offs} weights {ws}")
    for bc in APPLY_BCS:
        rows = []
        for n in range(5, 9):
            y = stencil_apply_model(offs, ws, m, order, bc, APPLY_H, apply_data(n))
            rows.append("[" + ", ".join(f"{v:.10g}" for v in y) + "]")
        print(f"  -- {bc}")
        print("   [" + ",\n    ".join(rows) + "],")

# Order of convergence of the central stencils on sin: max error over the periodic grid of
# [0, 2 pi) with n = 16 ... 512, and `applyAt` at x = 1 with h = 0.4 / 2^i
def central_error(offs, ws, m, n):
    x = 2 * np.pi * np.arange(n) / n
    h = 2 * np.pi / n
    u = np.sin(x)
    d = sum(w * np.roll(u, -o) for w, o in zip(ws, offs)) / h ** m
    return float(np.abs(d - np.cos(x)).max())


for name, offs, m, order in APPLY_STENCILS[:1] + APPLY_STENCILS[2:3]:
    ws = [float(w) for w in fornberg_exact(offs, 0, m)]
    errs = [central_error(offs, ws, m, 16 * 2 ** i) for i in range(6)]
    print(f"periodic sin {name}: max errors n = 16 ... 512", errs, " orders",
          [float(np.log2(errs[i] / errs[i + 1])) for i in range(5)])
    errs = [abs(sum(w * np.sin(1 + o * h) for w, o in zip(ws, offs)) / h - np.cos(1)) for h in (0.4 / 2 ** i for i in range(6))]
    print(f"applyAt sin {name}: errors at x = 1, h = 0.4 / 2^i", errs, " orders",
          [float(np.log2(errs[i] / errs[i + 1])) for i in range(5)])


# Finite differences: derivatives (`testDerivative` of `SciLeanTests/FiniteDifferences.lean`).
# `derivative_model` is the definition of `Derivatives.derivative` (`Impl/Derivatives.lean`), not
# SciPy's `differentiate.derivative`, whose table, stopping rules and point reuse differ: the
# Richardson table with the exponents `order + l * (2 if symmetric else 1)`, the flat point
# cache with the reuse rule (a point `(j, l)` with `o_l != 0` takes the stored value of
# `(j - d, l')`, `1 <= d <= j`, first `d` then first `l'`, when `1 < factor` and `o_l <= o_l'
# factor^d <= o_l`, and stores it at `(j, l)` like an evaluated point; zero offsets are `f x`,
# once), the evaluation count, and the stopping rules
# (`|h_j| <= tiny` or a non-finite quotient: `stepTooSmall` with the last diagonal entry; `levels
# = 0`: the second quotient gives the error).
import math

MACHINE_EPS = 2.220446049250313e-16
DER_STATUS = {"converged": 0, "maxLevels": 1, "stepTooSmall": 2}


def derivative_model(f, x, offsets, weights, m, order, step=None, levels=4, factor=2.0,
                     rtol=1e-8, atol=1e-12):
    """Returns `(value, error, evals, levels, status)` of `Derivatives.derivative`."""
    k = len(offsets)
    sym = all(-o in offsets for o in offsets)
    inc = 2 if sym else 1
    h0 = step if step is not None else MACHINE_EPS ** (1.0 / (order + m)) * max(1.0, abs(x))
    tiny = MACHINE_EPS * max(1.0, abs(x))
    use_reuse = 1.0 < factor
    has_zero = 0 in offsets
    fx = f(x) if has_zero else 0.0
    evals = 1 if has_zero else 0
    cache = {}

    def quotient(j, h):
        nonlocal evals
        acc = 0.0
        for l in range(k):
            o = offsets[l]
            v = fx
            if o != 0:
                found = None
                if use_reuse:
                    for d in range(1, j + 1):
                        for lp in range(k):
                            op = offsets[lp]
                            t = float(op) * factor ** d
                            if found is None and op != 0 and float(o) <= t and t <= float(o):
                                found = cache[(j - d, lp)]
                if found is not None:
                    v = found
                    cache[(j, l)] = v  # a reused point is stored too (chains of reuse)
                else:
                    v = f(x + float(o) * h)
                    evals += 1
                    cache[(j, l)] = v
            acc = acc + weights[l] * v
        return acc / h ** m

    def stop(v, e, lev):
        return (v, e, evals, lev, DER_STATUS["stepTooSmall"])

    D0 = quotient(0, h0)
    if levels == 0:
        h1 = h0 / factor
        if abs(h1) <= tiny:
            return stop(D0, abs(D0), 0)
        D1 = quotient(1, h1)
        if not math.isfinite(D1):
            return stop(D0, abs(D0), 0)
        err = abs(D1 - D0)
        ok = err <= atol + rtol * abs(D0)
        return (D0, err, evals, 0, DER_STATUS["converged" if ok else "maxLevels"])
    row = [D0]
    prev, prev_err, h = D0, abs(D0), h0
    for j in range(1, levels + 1):
        h = h / factor
        if abs(h) <= tiny:
            return stop(prev, prev_err, j - 1)
        D = quotient(j, h)
        if not math.isfinite(D):
            return stop(prev, prev_err, j - 1)
        new = [D]
        for l in range(1, j + 1):
            p = order + (l - 1) * inc
            new.append(new[l - 1] + (new[l - 1] - row[l - 1]) / (factor ** p - 1))
        row = new
        T = row[j]
        err = abs(T - prev)
        if err <= atol + rtol * abs(T):
            return (T, err, evals, j, DER_STATUS["converged"])
        prev, prev_err = T, err
    return (prev, prev_err, evals, levels, DER_STATUS["maxLevels"])


DER_FUNCS = [("sin", math.sin, 1.0, [math.cos(1.0), -math.sin(1.0)]),
             ("exp", math.exp, 0.5, [math.exp(0.5), math.exp(0.5)])]
DER_STENCILS = [("central2", [-1, 1], 1, 2), ("central4", [-2, -1, 1, 2], 1, 4),
                ("forward1", [0, 1], 1, 1), ("secondCentral2", [-1, 0, 1], 2, 2)]
DER_WEIGHTS = {name: [float(w) for w in fornberg_exact(offs, 0, m)]
               for name, offs, m, _ in DER_STENCILS}


def der_case(fi, si, step, levels, factor=2.0, rtol=1e-8, atol=1e-12, f=None):
    name, fn, x, exact = DER_FUNCS[fi]
    sname, offs, m, order = DER_STENCILS[si]
    r = derivative_model(f or fn, x, offs, DER_WEIGHTS[sname], m, order, step, levels, factor,
                         rtol, atol)
    return r, exact[m - 1]


def lean_float(v):
    return "(0.0/0.0)" if math.isnan(v) else repr(float(v))


def der_row(label, fi, si, step, levels, factor=2.0, rtol=1e-8, atol=1e-12):
    (v, e, ev, lv, st), exact = der_case(fi, si, step, levels, factor, rtol, atol)
    # `⟨function, stencil, step (0: automatic), levels, factor, rtol, atol, value, error, evals,
    #   levels used, status, exact derivative⟩`
    print(f"    ⟨{fi}, {si}, {0.0 if step is None else step!r}, {levels}, {factor!r}, {rtol!r}, "
          f"{atol!r}, {lean_float(v)}, {lean_float(e)}, {ev}, {lv}, {st}, {exact!r}⟩, "
          f"-- {label}: {DER_FUNCS[fi][0]} {DER_STENCILS[si][0]}")


print("derivative_model rows (`derivativeRef` of the test; function 0 = sin at 1, 1 = exp at 0.5; "
      "stencil 0 = central2, 1 = central4, 2 = forward1, 3 = secondCentral2; status 0 converged, "
      "1 maxLevels, 2 stepTooSmall):")
for fi in range(2):
    for si in range(4):
        for h in (0.1, 0.4):
            for L in range(5):
                der_row(f"h={h} levels={L}", fi, si, h, L)
for fi in range(2):
    for si in range(4):
        der_row("rtol=atol=0", fi, si, 0.1, 4, 2.0, 0.0, 0.0)
        der_row("factor 3", fi, si, 0.4, 3, 3.0, 0.0, 0.0)
        der_row("factor 1.5", fi, si, 0.4, 3, 1.5, 0.0, 0.0)
        der_row("automatic step", fi, si, None, 4)
        der_row("automatic step, levels 0", fi, si, None, 0)
for si in range(3):
    der_row("step 1e-300", 0, si, 1e-300, 4)
    der_row("step 1e-300, levels 0", 0, si, 1e-300, 0)
# `h = 1e-15`, `tiny = 2.2e-16`: `h_3 = 1.25e-16 <= tiny` stops before the quotient 3 (the values
# are rounding noise: only `evals`, `levels` and `status` are compared; `central2` is left out, its
# quotients agree exactly and it converges at level 1)
for si in (1, 2):
    der_row("step 1e-15 (h3 <= tiny)", 0, si, 1e-15, 4)

# non-finite quotient: `f` is NaN within `0.15` of `1`, so `central2` with `h = 0.4` gets the
# quotients at `h = 0.4, 0.2` and stops before the `0.1` one (levels 1, 6 evaluations)
nan_f = lambda t: float("nan") if abs(t - 1.0) < 0.15 else math.sin(t)
print("non-finite quotient (`nanSin` central2, h = 0.4, levels 4):",
      der_case(0, 0, 0.4, 4, f=nan_f)[0])

# cross-check against the exact derivative where truncation dominates (explicit step): the error
# estimate is above the true error up to a factor 3 (`|value - exact| <= 3 error + 1e-12`, the
# bound of `testDerivative`), and the textbook counts
for fi in range(2):
    for si in range(4):
        for h in (0.1, 0.4):
            for L in range(5):
                (v, e, _, _, _), ex = der_case(fi, si, h, L)
                assert abs(v - ex) <= 3 * e + 1e-12, (fi, si, h, L, v - ex, e)
r, ex = der_case(0, 0, 0.1, 4, rtol=0.0, atol=0.0)
assert r[4] == 1 and r[2] == 10 and abs(r[0] - ex) < 1e-12
r, ex = der_case(0, 1, 0.4, 4, rtol=0.0, atol=0.0)
assert r[2] == 12 and abs(r[0] - ex) < 1e-9
assert der_case(0, 2, 0.1, 4, rtol=0.0, atol=0.0)[0][2] == 6
assert der_case(0, 0, 0.1, 0)[0][2] == 4

# a chain of reuse: offsets 1, 2, 4 with factor 2 (the point 4 h_2 is 2 h_1 is h_0): the count and
# the value are those of direct evaluation of every point (`derivative_model` with a cache that
# keeps reused values must agree with `applyAt` at each level, here `uniform [1, 2, 4]` m = 1,
# order 1, not symmetric)
chain_offs = [1, 2, 4]
chain_ws = [float(w) for w in fornberg_exact(chain_offs, 0, 1)]
chain = derivative_model(math.sin, 1.0, chain_offs, chain_ws, 1, 1, 0.4, 3, 2.0, 0.0, 0.0)
print("chain reuse offsets [1, 2, 4], sin at 1, h = 0.4, levels 3, factor 2, rtol = atol = 0:",
      "value, error, evals, levels, status =", chain)


def direct_chain(h0, levels, factor):
    ds = []
    for j in range(levels + 1):
        h = h0 / factor ** j
        ds.append(sum(w * math.sin(1.0 + o * h) for w, o in zip(chain_ws, chain_offs)) / h)
    row = [ds[0]]
    for j in range(1, levels + 1):
        new = [ds[j]]
        for l in range(1, j + 1):
            new.append(new[l - 1] + (new[l - 1] - row[l - 1]) / (factor ** l - 1))
        row = new
    return row[levels]


# the distinct points: 1 2 4 at level 0, then 1/2 (2/2 and 4/2 reused), then 1/4 (2/4, 4/4 reused)...
assert chain[2] == 3 + 1 + 1 + 1, chain  # evals: h0 {1,2,4} -> 3, then one new point per level
assert abs(chain[0] - direct_chain(0.4, 3, 2.0)) < 1e-12


# Finite differences: gradient, Jacobian, Hessian (`testGradient` of
# `SciLeanTests/FiniteDifferences.lean`). The models are the formulas of
# `Impl/Gradient.lean`: entry `i` is `(sum_l w_l v_l) / h_i^m` with `v_l = f(x with x_i replaced
# by x_i + o_l h_i)` (`f x` for the offset 0), summed in the order of the offsets from 0; the
# Hessian diagonal is `(f(x + h_i e_i) - 2 f x + f(x - h_i e_i)) / h_i^2` and the pair `i < j`
# `(f(++) - f(+-) - f(-+) + f(--)) / (4 h_i h_j)`.
def gradient_model(f, x, offsets, weights, m, step):
    n = len(x)
    g = []
    for i in range(n):
        h = step
        acc = 0.0
        for o, w in zip(offsets, weights):
            if o == 0:
                v = f(list(x))
            else:
                y = list(x)
                y[i] = x[i] + float(o) * h
                v = f(y)
            acc = acc + w * v
        g.append(acc / h ** m)
    return g


def jacobian_model(f, x, offsets, weights, m, step, nj):
    """Row-major `[j, i]`."""
    n = len(x)
    cols = []
    for i in range(n):
        col = [0.0] * nj
        for o, w in zip(offsets, weights):
            if o == 0:
                v = f(list(x))
            else:
                y = list(x)
                y[i] = x[i] + float(o) * step
                v = f(y)
            col = [c + w * vj for c, vj in zip(col, v)]
        cols.append([c / step ** m for c in col])
    return [cols[i][j] for j in range(nj) for i in range(n)]


def hessian_model(f, x, step):
    n = len(x)
    fx = f(list(x))
    H = [[0.0] * n for _ in range(n)]

    def at(i, di, j=None, dj=0.0):
        y = list(x)
        y[i] = x[i] + di
        if j is not None:
            y[j] = x[j] + dj
        return f(y)
    for i in range(n):
        h = step
        H[i][i] = (at(i, h) - 2 * fx + at(i, -h)) / h ** 2
        for j in range(i + 1, n):
            v = (at(i, h, j, h) - at(i, h, j, -h) - at(i, -h, j, h) + at(i, -h, j, -h)) / (4 * h * h)
            H[i][j] = v
            H[j][i] = v
    return [H[i][j] for i in range(n) for j in range(n)]


def rosen(y):
    # the operation order of `Examples.rosenbrock`: `a * a + 100 * b * b`
    a = 1 - y[0]
    b = y[1] - y[0] * y[0]
    return a * a + 100 * b * b


def lv_rhs(u):
    return [1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]]


def xy_sin(u):
    return [u[0] * u[1], u[0] + math.sin(u[1])]


GRAD_STENCILS = [("central2", [-1, 1], 1), ("forward1", [0, 1], 1), ("central4", [-2, -1, 1, 2], 1)]
GRAD_STEPS = [1e-2, 1e-3]
print("gradient/jacobian/hessian models (`gradRef`, `hessRef`, `lvRef`, `xySinRef` of the test; stencil "
      "0 = central2, 1 = forward1, 2 = central4):")
xr = [-1.2, 1.0]
print("  rosenbrock gradient at (-1.2, 1), rows (stencil, step, [g0, g1]); analytic",
      [-2 * (1 - xr[0]) - 400 * xr[0] * (xr[1] - xr[0] ** 2), 200 * (xr[1] - xr[0] ** 2)])
for si, (name, offs, m) in enumerate(GRAD_STENCILS):
    ws = [float(w) for w in fornberg_exact(offs, 0, m)]
    for h in GRAD_STEPS:
        print(f"    ({si}, {h!r}, {gradient_model(rosen, xr, offs, ws, m, h)!r}), -- {name}")
print("  rosenbrock hessian at (-1.2, 1), rows (step, [h00, h01, h10, h11]); analytic",
      [2 - 400 * xr[1] + 1200 * xr[0] ** 2, -400 * xr[0], -400 * xr[0], 200.0])
for h in (1e-2, 1e-3):
    print(f"    ({h!r}, {hessian_model(rosen, xr, h)!r}),")
xl = [10.0, 5.0]
print("  Lotka-Volterra jacobian at (10, 5), rows (stencil, step, [J00, J01, J10, J11]); analytic",
      [1.5 - xl[1], -xl[0], xl[1], xl[0] - 3])
for si, (name, offs, m) in enumerate(GRAD_STENCILS):
    ws = [float(w) for w in fornberg_exact(offs, 0, m)]
    for h in GRAD_STEPS:
        print(f"    ({si}, {h!r}, {jacobian_model(lv_rhs, xl, offs, ws, m, h, 2)!r}), -- {name}")
xs = [1.0, 2.0]
print("  (x y, x + sin y) jacobian at (1, 2), rows (stencil, step, [J00, J01, J10, J11]); analytic",
      [xs[1], xs[0], 1.0, math.cos(xs[1])])
for si, (name, offs, m) in enumerate(GRAD_STENCILS):
    ws = [float(w) for w in fornberg_exact(offs, 0, m)]
    for h in GRAD_STEPS:
        print(f"    ({si}, {h!r}, {jacobian_model(xy_sin, xs, offs, ws, m, h, 2)!r}), -- {name}")
# the evaluation count of the Hessian: `1 + 2 n^2`
calls = 0


def counted(y):
    global calls
    calls += 1
    return rosen(y[:2]) + y[2] ** 2 * y[0]


hessian_model(counted, [0.3, -0.7, 1.1], 1e-3)
assert calls == 1 + 2 * 3 * 3, calls


# Finite differences: SciPy references (`testSciPy` of `SciLeanTests/FiniteDifferences.lean`).
# `scipy.differentiate.derivative` (default `order = 8`, and `order = 2`), `jacobian` and `hessian`
# (Richardson on central differences, adaptive step) and `optimize.approx_fprime` (forward
# differences, `epsilon = sqrt(eps)`). The functions are those of `SciLeanExamples/Usage.lean`: `exp`, `sin`,
# `rosenbrock` (`a * a + 100 * b * b`, `a = 1 - x0`, `b = x1 - x0 * x0`, the operation order of
# the Lean function) and `lotkaVolterraRhs` (`(1.5 u0 - u0 u1, u0 u1 - 3 u1)`).
import scipy
from scipy import differentiate as sp_diff
from scipy import optimize as sp_opt

print(f"finite differences: SciPy references (SciPy {scipy.__version__}, NumPy {np.__version__})")

SP_POINTS = [0.1, 0.5, 1.0, 2.0]
print("scipy.differentiate.derivative rows (`sciDerRef`: function 0 = sin, 1 = exp; order 8 | 2; "
      "x; df; error; nfev; nit; status):")
for fi, (fname, fn) in enumerate([("sin", np.sin), ("exp", np.exp)]):
    for order in (8, 2):
        for x0 in SP_POINTS:
            r = sp_diff.derivative(fn, x0, order=order)
            print(f"    ⟨{fi}, {order}, {x0!r}, {float(r.df)!r}, {float(r.error)!r}, {int(r.nfev)}, "
                  f"{int(r.nit)}, {int(r.status)}⟩, -- {fname}")


def rosen_np(x):
    x = np.asarray(x)
    a = 1 - x[0]
    b = x[1] - x[0] * x[0]
    return a * a + 100 * b * b


def lv_np(u):
    u = np.asarray(u)
    return np.array([1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]])


xr_np = np.array([-1.2, 1.0])
xl_np = np.array([10.0, 5.0])
r = sp_diff.jacobian(rosen_np, xr_np)
print("scipy.differentiate.jacobian rosenbrock (-1.2, 1): df", r.df.tolist(), "error", r.error.tolist(),
      "nfev", r.nfev.tolist())
r = sp_diff.jacobian(lv_np, xl_np)
print("scipy.differentiate.jacobian lotkaVolterraRhs (10, 5): df", r.df.ravel().tolist(), "error",
      r.error.ravel().tolist(), "nfev", r.nfev.tolist())
r = sp_diff.hessian(rosen_np, xr_np)
print("scipy.differentiate.hessian rosenbrock (-1.2, 1): ddf", r.ddf.ravel().tolist(), "error",
      r.error.ravel().tolist())
for comp in range(2):
    r = sp_diff.hessian(lambda u, c=comp: lv_np(u)[c], xl_np)
    print(f"scipy.differentiate.hessian lotkaVolterraRhs component {comp} (10, 5): ddf",
          r.ddf.ravel().tolist(), "error", r.error.ravel().tolist())
EPS_FP = 1.4901161193847656e-08
print("approx_fprime epsilon", EPS_FP, "= sqrt(eps)", float(np.sqrt(np.finfo(float).eps)))
print("approx_fprime rosenbrock (-1.2, 1):", sp_opt.approx_fprime(xr_np, rosen_np, EPS_FP).tolist())
print("approx_fprime lotkaVolterraRhs (10, 5) (row-major [j, i]):",
      sp_opt.approx_fprime(xl_np, lv_np, EPS_FP).ravel().tolist())


# Finite differences: grid operators (`testOperators` of `SciLeanTests/FiniteDifferences.lean`).
# (a) `Stencil.toMatrix` for `central2`, `secondCentral2` and `central4` with the homogeneous part of
# each boundary of `applyBcs` (`periodic`, `dirichlet 0 0`, `neumann 0 0`, `oneSided`) at n = 7,
# h = 0.5: column j is `stencil_apply_model` on the unit vector e_j with the homogeneous boundary (the
# linear part of the affine map). The interior rows (stencil fits) are built independently by
# `scipy.sparse.diags` (the weights over h^m on the offsets) and asserted equal to the model.
# (b) `poisson1D`: `scipy.linalg.solve_banded((1, 1), ...)` on the band (-1, 2, -1) / h^2 with the
# right-hand side f(x_i) = sin(x_i + 1), x_i = (i + 1) h, plus left / h^2 and right / h^2 at the two ends
# (n = 99, h = 0.01, left = 1, right = 2).
from scipy import sparse as sp_sparse
from scipy.linalg import solve_banded as sla_solve_banded

OPS_N = 7
OPS_H = 0.5
OPS_BCS = [("periodic",), ("dirichlet", 0.0, 0.0), ("neumann", 0.0, 0.0), ("oneSided",)]
OPS_STENCILS = [("central2", [-1, 1], 1, 2), ("secondCentral2", [-1, 0, 1], 2, 2),
                ("central4", [-2, -1, 1, 2], 1, 4)]
print("toMatrix: n =", OPS_N, "h =", OPS_H, "(the `matRef` of the test; per stencil, per bc, rows of the matrix)")
for name, offs, m, order in OPS_STENCILS:
    ws = [float(w) for w in fornberg_exact(offs, 0, m)]
    diags = sp_sparse.diags([w / OPS_H ** m for w in ws], offs, shape=(OPS_N, OPS_N)).toarray()
    print(f"  -- {name}: offsets {offs} weights {ws}")
    for bc in OPS_BCS:
        cols = []
        for j in range(OPS_N):
            e = [1.0 if i == j else 0.0 for i in range(OPS_N)]
            cols.append(stencil_apply_model(offs, ws, m, order, bc, OPS_H, e))
        M = np.array(cols).T
        lo, hi = max(0, -min(offs)), OPS_N - max(0, max(offs))
        assert np.allclose(M[lo:hi], diags[lo:hi], rtol=1e-13, atol=1e-13), (name, bc)
        print(f"  -- {bc}")
        print("   [" + ",\n    ".join("[" + ", ".join(f"{v:.15g}" for v in row) + "]" for row in M) + "],")

PN, PH = 99, 0.01
px = (np.arange(PN) + 1) * PH
pb = np.sin(px + 1)
pb[0] += 1.0 / PH ** 2
pb[-1] += 2.0 / PH ** 2
pab = np.zeros((3, PN))
pab[0, 1:] = -1.0 / PH ** 2
pab[1, :] = 2.0 / PH ** 2
pab[2, :-1] = -1.0 / PH ** 2
pu = sla_solve_banded((1, 1), pab, pb)
print("poisson1D solve_banded n = 99, h = 0.01, f = sin(x + 1), left 1, right 2 (the `poissonRef`):")
print("   [" + ", ".join(f"{v:.15g}" for v in pu) + "]")


# Finite differences: the Poisson problems (`testPoisson` of `SciLeanTests/FiniteDifferences.lean`).
# (a) 1D: `scipy.linalg.solve_banded` on `(-1, 2, -1) / h^2` for `-u'' = f` on n = 2^k - 1 nodes,
# h = 1 / (n + 1), x_i = (i + 1) h, with the ghost values `left = u(0)`, `right = u(1)` added to the
# right-hand side as `left / h^2`, `right / h^2`: `u = sin(pi x)` (`f = pi^2 sin(pi x)`, `left = right = 0`)
# and `u = exp(x)` (`f = -exp(x)`, `left = 1`, `right = e`). The max error and the observed orders.
# (b) 2D: `scipy.sparse.linalg.cg` (`rtol = 1e-10`, `x0 = 0`, `b = f`) on `kron(I, T) + kron(T, I)`,
# `T = tridiag(-1, 2, -1) / h^2`, for `f = 2 pi^2 sin(pi x) sin(pi y)` (`Examples.poisson2D`, exact
# solution `sin(pi x) sin(pi y)`) at n = 16, 32, 64, 128: the iteration count (by callback), the max error
# and the observed orders. For this `f` (an eigenvector of the discrete Laplacian) CG stops after one
# iteration, so the counts are also taken for `b = 1` (a spectrum-wide right-hand side): the iteration
# count and the largest entry of the solution.
import scipy.sparse.linalg as sp_sla


def poisson1d_error(n, u, f, left, right):
    h = 1.0 / (n + 1)
    x = (np.arange(n) + 1) * h
    b = f(x)
    b[0] += left / h ** 2
    b[-1] += right / h ** 2
    ab = np.zeros((3, n))
    ab[0, 1:] = -1.0 / h ** 2
    ab[1, :] = 2.0 / h ** 2
    ab[2, :-1] = -1.0 / h ** 2
    return float(np.abs(sla_solve_banded((1, 1), ab, b) - u(x)).max())


print("scipy", scipy.__version__, "numpy", np.__version__)
P1_CASES = [("sin", lambda x: np.sin(np.pi * x), lambda x: np.pi ** 2 * np.sin(np.pi * x), 0.0, 0.0),
            ("exp", np.exp, lambda x: -np.exp(x), 1.0, float(np.e))]
for name, u, f, left, right in P1_CASES:
    errs = [poisson1d_error(2 ** k - 1, u, f, left, right) for k in range(4, 11)]
    print(f"poisson1D {name}: max errors n = 2^k - 1, k = 4 ... 10:", errs, " orders",
          [float(np.log2(errs[i] / errs[i + 1])) for i in range(len(errs) - 1)])

P2_NS = [16, 32, 64, 128]
p2_errs = []
for n in P2_NS:
    h = 1.0 / (n + 1)
    x = (np.arange(n) + 1) * h
    T = sp_sparse.diags([-np.ones(n - 1), 2 * np.ones(n), -np.ones(n - 1)], [-1, 0, 1]) / h ** 2
    A = sp_sparse.kron(sp_sparse.identity(n), T) + sp_sparse.kron(T, sp_sparse.identity(n))
    exact = np.outer(np.sin(np.pi * x), np.sin(np.pi * x))
    b = (2 * np.pi ** 2 * exact).ravel()
    count = [0]
    u, info = sp_sla.cg(A.tocsr(), b, x0=np.zeros(n * n), rtol=1e-10,
                        callback=lambda xk: count.__setitem__(0, count[0] + 1))
    err = float(np.abs(u.reshape(n, n) - exact).max())
    p2_errs.append(err)
    print(f"poisson2D cg n = {n}: info {info}, iterations {count[0]}, max error {err}")
print("poisson2D cg orders", [float(np.log2(p2_errs[i] / p2_errs[i + 1] / 1)) for i in range(len(p2_errs) - 1)],
      "(per halving of h; h = 1 / (n + 1) so the ratios are of h ratios",
      [(P2_NS[i + 1] + 1) / (P2_NS[i] + 1) for i in range(len(P2_NS) - 1)], ")")
print("poisson2D cg orders against log h:",
      [float(np.log(p2_errs[i] / p2_errs[i + 1]) / np.log((P2_NS[i + 1] + 1) / (P2_NS[i] + 1)))
       for i in range(len(P2_NS) - 1)])

for n in P2_NS:
    h = 1.0 / (n + 1)
    T = sp_sparse.diags([-np.ones(n - 1), 2 * np.ones(n), -np.ones(n - 1)], [-1, 0, 1]) / h ** 2
    A = sp_sparse.kron(sp_sparse.identity(n), T) + sp_sparse.kron(T, sp_sparse.identity(n))
    count = [0]
    u, info = sp_sla.cg(A.tocsr(), np.ones(n * n), x0=np.zeros(n * n), rtol=1e-10,
                        callback=lambda xk: count.__setitem__(0, count[0] + 1))
    print(f"poisson2D cg b = 1, n = {n}: info {info}, iterations {count[0]}, max u {float(u.max())}")

# Finite differences: ENO and WENO reconstruction (`testReconstruct` of
# `SciLeanTests/FiniteDifferences.lean`). `reconstruct_model(method, eps, p, bc, u)` is
# `Reconstruction.reconstruct` of `Impl/Reconstruction.lean`: the five window formulas on
# `v0 .. v4 = u_{i-2} .. u_{i+2}` (the value at the right interface of the centre cell `v2`), in
# the operation order of the Lean code, `u^-_i` from the window at `i` and `u^+_i` from the mirrored
# window `u_{i+3}, .., u_{i-1}`, with the ghost cells of `Stencil.read bc 1` (unit spacing: the
# spacing does not enter the cell averages):
#   periodic    index modulo n;
#   dirichlet   u_{-j} = left + (j - 1) (left - u_0), u_{n-1+j} = right + (j - 1) (right - u_{n-1});
#   neumann     u_{-j} = u_{min(j, n-1)} - 2 j left, u_{n-1+j} = u_{max(0, n-1-j)} + 2 j right;
#   oneSided    the nearest cell (constant extrapolation).
# The model is cross-checked against the exact cell averages of polynomials of degree < r.
print("finite differences: ENO and WENO reconstruction")


def rec_read(bc, u, idx):
    n = len(u)
    if n == 0:
        return 0.0
    if 0 <= idx < n:
        return u[idx]
    kind = bc[0]
    if kind == "periodic":
        return u[idx % n]
    if kind == "dirichlet":
        _, left, right = bc
        if idx < 0:
            return left + float(-idx - 1) * (left - u[0])
        return right + float(idx - n) * (right - u[n - 1])
    if kind == "neumann":
        _, left, right = bc
        if idx < 0:
            return u[min(-idx, n - 1)] - 2 * float(-idx) * 1.0 * left
        return u[max(0, 2 * n - 2 - idx)] + 2 * float(idx - n + 1) * 1.0 * right
    return u[max(0, min(idx, n - 1))]  # oneSided


def eno2_window(v1, v2, v3):
    if abs(v2 - v1) <= abs(v3 - v2):
        return (3 * v2 - v1) / 2
    return (v2 + v3) / 2


def eno3_window(v0, v1, v2, v3, v4):
    d0, d1, d2, d3 = v1 - v0, v2 - v1, v3 - v2, v4 - v3
    if abs(d1) <= abs(d2):
        if abs(d1 - d0) <= abs(d2 - d1):
            return (2 * v0 - 7 * v1 + 11 * v2) / 6
        return (-v1 + 5 * v2 + 2 * v3) / 6
    if abs(d2 - d1) <= abs(d3 - d2):
        return (-v1 + 5 * v2 + 2 * v3) / 6
    return (2 * v2 + 5 * v3 - v4) / 6


def smoothness5(v0, v1, v2, v3, v4):
    return (13 / 12 * (v0 - 2 * v1 + v2) ** 2 + 1 / 4 * (v0 - 4 * v1 + 3 * v2) ** 2,
            13 / 12 * (v1 - 2 * v2 + v3) ** 2 + 1 / 4 * (v1 - v3) ** 2,
            13 / 12 * (v2 - 2 * v3 + v4) ** 2 + 1 / 4 * (3 * v2 - 4 * v3 + v4) ** 2)


def q5(v0, v1, v2, v3, v4):
    return ((2 * v0 - 7 * v1 + 11 * v2) / 6, (-v1 + 5 * v2 + 2 * v3) / 6,
            (2 * v2 + 5 * v3 - v4) / 6)


def combine3(a0, a1, a2, q0, q1, q2):
    return (a0 * q0 + a1 * q1 + a2 * q2) / (a0 + a1 + a2)


def weno3_window(eps, p, v1, v2, v3):
    a0 = 1 / 3 / (eps + (v2 - v1) ** 2) ** p
    a1 = 2 / 3 / (eps + (v3 - v2) ** 2) ** p
    return (a0 * ((3 * v2 - v1) / 2) + a1 * ((v2 + v3) / 2)) / (a0 + a1)


def weno5_window(eps, p, v0, v1, v2, v3, v4):
    b = smoothness5(v0, v1, v2, v3, v4)
    return combine3(1 / 10 / (eps + b[0]) ** p, 3 / 5 / (eps + b[1]) ** p,
                    3 / 10 / (eps + b[2]) ** p, *q5(v0, v1, v2, v3, v4))


def wenoz5_window(eps, p, v0, v1, v2, v3, v4):
    b = smoothness5(v0, v1, v2, v3, v4)
    tau = abs(b[0] - b[2])
    return combine3(1 / 10 * (1 + (tau / (eps + b[0])) ** p),
                    3 / 5 * (1 + (tau / (eps + b[1])) ** p),
                    3 / 10 * (1 + (tau / (eps + b[2])) ** p), *q5(v0, v1, v2, v3, v4))


def window_value(method, eps, p, v0, v1, v2, v3, v4):
    if method == "eno2":
        return eno2_window(v1, v2, v3)
    if method == "eno3":
        return eno3_window(v0, v1, v2, v3, v4)
    if method == "weno3":
        return weno3_window(eps, p, v1, v2, v3)
    if method == "weno5":
        return weno5_window(eps, p, v0, v1, v2, v3, v4)
    return wenoz5_window(eps, p, v0, v1, v2, v3, v4)


def reconstruct_model(method, eps, p, bc, u):
    """`(u^-, u^+)` at the `n` interfaces `i + 1/2`, `i = 0 .. n - 1`."""
    n = len(u)
    g = lambda j: rec_read(bc, u, j)
    um, up = [], []
    for i in range(n):
        um.append(window_value(method, eps, p, g(i - 2), g(i - 1), g(i), g(i + 1), g(i + 2)))
        up.append(window_value(method, eps, p, g(i + 3), g(i + 2), g(i + 1), g(i), g(i - 1)))
    return um, up


def poly_cell_average(coeffs, i):
    """The average of `sum_k coeffs[k] y^k` over the cell `[i, i + 1]`, exactly."""
    P = lambda t: sum(Fraction(c) * Fraction(t) ** (k + 1) / (k + 1) for k, c in enumerate(coeffs))
    return P(i + 1) - P(i)


# the cross-check: on the cell averages of a polynomial of degree < r (r = 2: eno2, weno3;
# r = 3: eno3, weno5, wenoZ5) every method returns the value `p(i + 1)` at the interface (both
# sides) to rounding, where the window fits (`2 <= i`, `i + 3 < n`); the nonlinear weights of the
# WENO methods are convex, so each substencil value is exact. A cubic is not reproduced
# (ENO/WENO: the error is `O(1)` in the units of the coefficient).
import random

random.seed(5)
for method, eps, p, r in [("eno2", 0, 0, 2), ("weno3", 1e-6, 2, 2), ("weno3", 1e-2, 1, 2),
                          ("eno3", 0, 0, 3), ("weno5", 1e-6, 2, 3), ("weno5", 1e-12, 1, 3),
                          ("wenoZ5", 1e-40, 1, 3), ("wenoZ5", 1e-6, 2, 3)]:
    worst = 0.0
    for trial in range(20):
        coeffs = [Fraction(random.randint(-9, 9), random.randint(1, 5)) for _ in range(r)]
        u = [float(poly_cell_average(coeffs, i)) for i in range(12)]
        um, up = reconstruct_model(method, eps, p, ("oneSided",), u)
        for i in range(2, 12 - 3):
            want = float(sum(c * Fraction(i + 1) ** k for k, c in enumerate(coeffs)))
            worst = max(worst, abs(um[i] - want), abs(up[i] - want))
    print(f"  exact on degree < {r}: {method} eps {eps} p {p}: max error {worst:.3e}")
    assert worst < 1e-12
cubic = [float(poly_cell_average([0, 0, 0, 1], i)) for i in range(12)]
for method, eps, p in [("eno3", 0, 0), ("weno5", 1e-6, 2), ("wenoZ5", 1e-40, 1)]:
    um, _ = reconstruct_model(method, eps, p, ("oneSided",), cubic)
    err = max(abs(um[i] - float((i + 1) ** 3)) for i in range(2, 9))
    print(f"  cubic (degree {3} = r): {method} max error {err:.3e}")

# the reference tables of `testReconstruct`: `reconstructRef[config][bc][size]` is `u^-` then `u^+`
# for the data `u_i = ((7 i^2 + 3 i) mod 11) / 4 - 1` (the data of `applyRef`) on `n = 1, 2, 3, 7`
# cells, in the order of `reconstructConfigs`, `reconstructBcs` and `reconstructSizes` of the test;
# full precision (`repr`: the shortest string that reads back to the same double)
REC_CONFIGS = [("eno2", 0, 0), ("eno3", 0, 0), ("weno3", 1e-6, 2), ("weno3", 1e-2, 1),
               ("weno5", 1e-6, 2), ("weno5", 1e-2, 3), ("weno5", 1e-12, 1),
               ("wenoZ5", 1e-40, 1), ("wenoZ5", 1e-6, 2)]
REC_BCS = [("periodic",), ("dirichlet", 0.5, -0.25), ("neumann", 0.8, -1.1), ("oneSided",)]
REC_SIZES = [1, 2, 3, 7]
rec_u = lambda n: [((7 * i * i + 3 * i) % 11) / 4 - 1 for i in range(n)]
print("reconstructRef = [")
for (m, e, p) in REC_CONFIGS:
    print(f"  -- {m} eps {e!r} p {p}\n  [")
    for bc in REC_BCS:
        rows = []
        for n in REC_SIZES:
            um, up = reconstruct_model(m, e, p, bc, rec_u(n))
            rows.append("[" + ", ".join(repr(float(x)) for x in um + up) + "]")
        print("   [" + ",\n    ".join(rows) + "],")
    print("  ],")
print("]")
wum, wup = reconstruct_model("weno5", 1e-6, 2, ("dirichlet", 0.0, 1.0), [0.0, 0, 0, 0, 1, 1, 1, 1])
print("wenoStep (weno5, dirichlet 0 1, the step):\n  u^-", [repr(x) for x in wum],
      "\n  u^+", [repr(x) for x in wup])

# Finite differences: the semidiscrete right-hand side of a scalar conservation law
# (`testRhs` of `SciLeanTests/FiniteDifferences.lean`; `rhs_model` is the model of
# `Impl.FinDiff.rhsInPlace`). Same formulas, operation order and ghost rules as the Lean code:
# the cells outside the grid are those of `Stencil.read bc h` at the real spacing `h` (Neumann:
# `u_{-j} = u_j - 2 j h left`), `alpha = max_i |f'(u_i)|` once, the flux `F_{i+1/2}` of the cells
# `i - 2 .. i + 3`, and `dst[i] = -(F_i - F_{i-1}) / h`.


def rhs_read(bc, u, idx, h):
    n = len(u)
    if n == 0:
        return 0.0
    if 0 <= idx < n:
        return u[idx]
    kind = bc[0]
    if kind == "periodic":
        return u[idx % n]
    if kind == "dirichlet":
        _, left, right = bc
        if idx < 0:
            return left + float(-idx - 1) * (left - u[0])
        return right + float(idx - n) * (right - u[n - 1])
    if kind == "neumann":
        _, left, right = bc
        if idx < 0:
            return u[min(-idx, n - 1)] - 2 * float(-idx) * h * left
        return u[max(0, 2 * n - 2 - idx)] + 2 * float(idx - n + 1) * h * right
    return u[max(0, min(idx, n - 1))]  # oneSided


def rmax(a, b):
    return b if a < b else a


def rmin(a, b):
    return b if b < a else a


def lim_phi(lim, r):
    if lim == "minmod":
        return rmax(0.0, rmin(r, 1.0))
    if lim == "vanLeer":
        return (r + abs(r)) / (1 + abs(r))
    if lim == "superbee":
        return rmax(0.0, rmax(rmin(2 * r, 1.0), rmin(r, 2.0)))
    if lim == "mc":
        return rmax(0.0, rmin(rmin(2 * r, (1 + r) / 2), 2.0))
    return 0.0  # none


def muscl_slope(lim, a, b, c):
    if c - b == 0:
        return 0.0
    return lim_phi(lim, (b - a) / (c - b)) * (c - b)


def law_funcs(law):
    """`(f, f')` of a law: `("adv", c)` with `c = 1` or `-1` is `f = c u`, `f' = c`;
    `("burgers",)` is `f = u^2 / 2`, `f' = u`."""
    if law[0] == "adv":
        c = law[1]
        return (lambda u: u if c == 1 else -u), (lambda u: float(c))
    return (lambda u: u * u / 2), (lambda u: u)


def flux_eval(flux, law, alpha, a, b):
    f, fp = law_funcs(law)
    if flux[0] == "lf":
        s = flux[1]
    elif flux[0] == "glf":
        s = alpha
    else:
        s = rmax(abs(fp(a)), abs(fp(b)))
    return (f(a) + f(b)) / 2 - s * (b - a) / 2


def interface_flux(law, scheme, alpha, c0, c1, c2, c3, c4, c5):
    f, _ = law_funcs(law)
    if scheme[0] == "weno":
        _, method, eps, p = scheme
        fs = [f(c) for c in (c0, c1, c2, c3, c4, c5)]
        cs = (c0, c1, c2, c3, c4, c5)
        plus = [(fs[j] + alpha * cs[j]) / 2 for j in range(6)]
        minus = [(fs[j] - alpha * cs[j]) / 2 for j in range(6)]
        return (window_value(method, eps, p, plus[0], plus[1], plus[2], plus[3], plus[4]) +
                window_value(method, eps, p, minus[5], minus[4], minus[3], minus[2], minus[1]))
    _, lim, flux = scheme
    uL = c2 + muscl_slope(lim, c1, c2, c3) / 2
    uR = c3 - muscl_slope(lim, c2, c3, c4) / 2
    return flux_eval(flux, law, alpha, uL, uR)


def rhs_model(law, scheme, bc, h, u):
    n = len(u)
    _, fp = law_funcs(law)
    alpha = 0.0
    for x in u:
        alpha = rmax(alpha, abs(fp(x)))
    g = lambda j: rhs_read(bc, u, j, h)
    iface = lambda i: interface_flux(law, scheme, alpha, g(i - 2), g(i - 1), g(i), g(i + 1),
                                     g(i + 2), g(i + 3))
    fprev = iface(-1)
    out = []
    for i in range(n):
        F = iface(i)
        out.append(-(F - fprev) / h)
        fprev = F
    return out


RHS_LAWS = [("adv", 1), ("adv", -1), ("burgers",)]
RHS_SCHEMES = [("weno", "eno2", 0, 0), ("weno", "eno3", 0, 0), ("weno", "weno3", 1e-6, 2),
               ("weno", "weno5", 1e-6, 2), ("weno", "wenoZ5", 1e-40, 1),
               ("muscl", "minmod", ("rusanov",)), ("muscl", "vanLeer", ("rusanov",)),
               ("muscl", "superbee", ("rusanov",)), ("muscl", "mc", ("rusanov",)),
               ("muscl", "none", ("rusanov",)), ("muscl", "minmod", ("lf", 1.5)),
               ("muscl", "minmod", ("glf",))]
RHS_H = 0.1

# cross-checks: periodic sums vanish to rounding, constant data gives zero
worst_sum, worst_const = 0.0, 0.0
for law in RHS_LAWS:
    for scheme in RHS_SCHEMES:
        for n in [1, 2, 3, 7, 12]:
            r = rhs_model(law, scheme, ("periodic",), RHS_H, rec_u(n))
            worst_sum = max(worst_sum, abs(sum(r)))
        for bc in REC_BCS[:1] + REC_BCS[3:]:
            for n in [1, 2, 7]:
                r = rhs_model(law, scheme, bc, RHS_H, [0.75] * n)
                if bc[0] == "periodic" or bc[0] == "oneSided":
                    worst_const = max(worst_const, max(abs(x) for x in r))
print(f"rhs_model: max |sum over a period| {worst_sum:.3e}, max |rhs of constant data| {worst_const:.3e}")
assert worst_sum < 1e-12 and worst_const < 1e-12

# the reference table of `testRhs`: `rhsRef[law][scheme][bc][size]`, in the order of `rhsLaws`,
# `rhsSchemes`, `applyBcs` and `reconstructSizes` of the Lean test, `h = 0.1`, the data `rec_u`
print("rhsRef = [")
for law in RHS_LAWS:
    print("  [")
    for scheme in RHS_SCHEMES:
        print("   [")
        for bc in REC_BCS:
            rows = ["[" + ", ".join(repr(float(x)) for x in rhs_model(law, scheme, bc, RHS_H, rec_u(n))) + "]"
                    for n in REC_SIZES]
            print("    [" + ",\n     ".join(rows) + "],")
        print("   ],")
    print("  ],")
print("]")

# Finite differences: SSP-RK3 in time (`testAdvection` of `SciLeanTests/FiniteDifferences.lean`).
# `ssprk3_model` steps `u' = rhs_model(u)` with the Butcher tableau of `sspRK3` in the operation
# order of `Impl.ODE.step` / `fixedLoop`: the stage argument is `x` plus `(h a_ij) * k_j` added one
# stage at a time, the new state is `x` plus `(h b_i) * k_i` added one stage at a time, the step is
# `(t1 - 0) / steps` (the rhs does not depend on `t`).
SSP3_A = [[0.0, 0.0, 0.0], [1.0, 0.0, 0.0], [1 / 4, 1 / 4, 0.0]]
SSP3_B = [1 / 6, 1 / 6, 2 / 3]


def ssprk3_model(law, scheme, bc, h, u, steps, t1):
    dt = (t1 - 0.0) / steps
    x = list(u)
    for _ in range(steps):
        ks = []
        for i in range(3):
            arg = list(x)
            for j in range(i):
                c = dt * SSP3_A[i][j]
                arg = [a + c * kj for a, kj in zip(arg, ks[j])]
            ks.append(rhs_model(law, scheme, bc, h, arg))
        for i in range(3):
            c = dt * SSP3_B[i]
            x = [a + c * ki for a, ki in zip(x, ks[i])]
    return x


def cfl_steps(law, u, h, cfl, t1):
    """`ceil (t1 / cflStep law u h cfl)` of `Examples.advectionWENO` / `burgersMUSCL`."""
    _, fp = law_funcs(law)
    alpha = 0.0
    for x in u:
        alpha = rmax(alpha, abs(fp(x)))
    tau = cfl * h if alpha == 0 else cfl * h / alpha
    return math.ceil(t1 / tau)


import math

print(f"finite differences: SSP-RK3 model (NumPy {np.__version__})")
# cross-check: one period of linear advection of sin(2 pi x) is the exact translation
for scheme in [RHS_SCHEMES[3], RHS_SCHEMES[5]]:
    for n in [32, 64]:
        h_adv = 1.0 / n
        u0 = [math.sin(6.283185307179586 * i * h_adv) for i in range(n)]
        st = cfl_steps(("adv", 1), u0, h_adv, 0.5, 1.0)
        u1 = ssprk3_model(("adv", 1), scheme, ("periodic",), h_adv, u0, st, 1.0)
        err = max(abs(a - b) for a, b in zip(u1, u0))
        print(f"  {scheme[1]} n = {n}: {st} steps, max |u(1) - u0| = {err:.3e}")
        assert err < 0.2 and (scheme[1] != "weno5" or err < 1e-3)

# the references of `testAdvection`: n = 32, sin(2 pi x) advection by WENO5 (`advectionWENO 32 0.25`)
# and Burgers' Riemann problem (uL = 1, uR = 0, a shock) by MUSCL-minmod on [-1, 1]
# (`burgersMUSCL 32 1 0 0.5`), `steps = ceil (t1 / cflStep)` for the Courant number 0.5
n_ref = 32
h_a = 1.0 / n_ref
u0_a = [math.sin(6.283185307179586 * i * h_a) for i in range(n_ref)]
st_a = cfl_steps(("adv", 1), u0_a, h_a, 0.5, 0.25)
adv_ref = ssprk3_model(("adv", 1), RHS_SCHEMES[3], ("periodic",), h_a, u0_a, st_a, 0.25)
h_b = 2.0 / n_ref
u0_b = [1.0 if -1 + (i + 0.5) * h_b < 0 else 0.0 for i in range(n_ref)]
st_b = cfl_steps(("burgers",), u0_b, h_b, 0.5, 0.5)
burg_ref = ssprk3_model(("burgers",), RHS_SCHEMES[5], ("oneSided",), h_b, u0_b, st_b, 0.5)
print(f"advWenoRef: {st_a} steps\n[" + ", ".join(repr(float(x)) for x in adv_ref) + "]")
print(f"burgersMusclRef: {st_b} steps\n[" + ", ".join(repr(float(x)) for x in burg_ref) + "]")

# Finite differences: Burgers' Riemann problems (`testBurgers` of
# `SciLeanTests/FiniteDifferences.lean`). The exact solutions of `u_t + (u^2/2)_x = 0` with
# `u = uL` for `x < 0`, `uR` for `x >= 0`: for `uL > uR` the shock `u = uL` for `x < s t`, `uR`
# otherwise, `s = (uL + uR) / 2`; for `uL < uR` the rarefaction `u = uL` for `x / t <= uL`,
# `x / t` in the fan, `uR` for `x / t >= uR`. Sampled at the cell centres of `burgersMUSCL`.


def burgers_exact(uL, uR, t, x):
    if uL > uR:
        return uL if x < (uL + uR) / 2 * t else uR
    xi = x / t
    if xi <= uL:
        return uL
    if xi >= uR:
        return uR
    return xi


def burgers_data(n, uL, uR):
    h = 2.0 / n
    return [uL if -1 + (i + 0.5) * h < 0 else uR for i in range(n)]


def burgers_l1(model_scheme, n, uL, uR, t1):
    """`h sum |u_i - exact(x_i)|` of the model run (MUSCL or WENO5, outflow boundaries)."""
    h = 2.0 / n
    law = ("burgers",)
    u0 = burgers_data(n, uL, uR)
    st = cfl_steps(law, u0, h, 0.5, t1)
    u = ssprk3_model(law, model_scheme, ("oneSided",), h, u0, st, t1)
    return h * sum(abs(u[i] - burgers_exact(uL, uR, t1, -1 + (i + 0.5) * h)) for i in range(n)), u


print(f"finite differences: Burgers Riemann problems (NumPy {np.__version__})")
for name, (uL, uR) in [("shock 1 0", (1.0, 0.0)), ("rarefaction 0 1", (0.0, 1.0))]:
    for t1 in [0.5, 1.0]:
        for sn, sch in [("MUSCL", RHS_SCHEMES[5]), ("WENO5", RHS_SCHEMES[3])]:
            errs = [burgers_l1(sch, n, uL, uR, t1)[0] for n in [50, 100, 200]]
            print(f"  {name} t1 = {t1} {sn}: L1 errors n = 50, 100, 200:",
                  ["%.4e" % e for e in errs], "orders",
                  ["%.3f" % math.log2(a / b) for a, b in zip(errs, errs[1:])])
# the reference runs of `testBurgers` (n = 32, t1 = 0.5, 16 steps): the shock and the rarefaction
# by MUSCL-minmod and WENO5
for name, (uL, uR) in [("burgersShockMusclRef", (1.0, 0.0)), ("burgersShockWenoRef", (1.0, 0.0)),
                       ("burgersRarefMusclRef", (0.0, 1.0)), ("burgersRarefWenoRef", (0.0, 1.0))]:
    sch = RHS_SCHEMES[5] if "Muscl" in name else RHS_SCHEMES[3]
    _, u = burgers_l1(sch, 32, uL, uR, 0.5)
    print(f"{name}\n[" + ", ".join(repr(float(x)) for x in u) + "]")

# Finite differences: the accuracy of the reconstruction (`testReconstructAccuracy` of
# `SciLeanTests/FiniteDifferences.lean`); the model is `reconstruct_model` above.
print(f"finite differences: reconstruction accuracy (NumPy {np.__version__})")
import math

ACC_METHODS = [("eno2", 0, 0, 2), ("eno3", 0, 0, 3), ("weno3", 1e-6, 2, 2),
               ("weno5", 1e-6, 2, 3), ("wenoZ5", 1e-40, 1, 3)]  # (method, eps, p, r = ghostCells)

# (a) exact cell averages of the polynomial `sum_k c_k y^k` of degree d on the cells
# `[x0 + i h, x0 + (i + 1) h]`, h = 1/2, x0 = -1, n = 12 cells: `((P(b) - P(a)) / h`,
# `P(t) = sum_k c_k t^(k+1) / (k+1)`. The interfaces whose windows lie inside the grid are
# `i = 2 .. n - 4`; the error is measured against `p(x_{i+1/2})` relative to `1 + sum |c_k| |x|^k`.
POLY_C = [1.5, -2.25, 0.8, 1.2, -0.6, 0.9]
POLY_N, POLY_X0, POLY_H = 12, -1.0, 0.5


def poly_eval(c, x):
    return sum(ck * x ** k for k, ck in enumerate(c))


def poly_scale(c, x):
    return 1 + sum(abs(ck) * abs(x) ** k for k, ck in enumerate(c))


def poly_cells(c):
    P = lambda t: sum(ck * t ** (k + 1) / (k + 1) for k, ck in enumerate(c))
    return [(P(POLY_X0 + (i + 1) * POLY_H) - P(POLY_X0 + i * POLY_H)) / POLY_H
            for i in range(POLY_N)]


def poly_error(c, rec):
    """The largest scaled error of `rec = (u^-, u^+)` at the interfaces `2 .. n - 4`."""
    um, up = rec
    e = 0.0
    for i in range(2, POLY_N - 3):
        x = POLY_X0 + (i + 1) * POLY_H
        s = poly_scale(c, x)
        e = max(e, abs(um[i] - poly_eval(c, x)) / s, abs(up[i] - poly_eval(c, x)) / s)
    return e


def linear5(u):
    """The linear 5-cell combination `(2 v0 - 13 v1 + 47 v2 + 27 v3 - 3 v4) / 60` (the weights
    `d` of the three substencils), `u^-` at the interfaces `2 .. n - 3`."""
    return [(2 * u[i - 2] - 13 * u[i - 1] + 47 * u[i] + 27 * u[i + 1] - 3 * u[i + 2]) / 60
            if 2 <= i <= len(u) - 3 else 0.0 for i in range(len(u))]


print("(a) exact polynomial reconstructions (scaled max error, degrees 0 .. r, r = ghostCells):")
for (m, e, p, r) in ACC_METHODS:
    errs = []
    for d in range(r + 1):
        c = POLY_C[:d + 1]
        errs.append(poly_error(c, reconstruct_model(m, e, p, ("oneSided",), poly_cells(c))))
    print(f"  {m} (r = {r}): degrees 0 .. {r}: {['%.2e' % x for x in errs]}")
    assert all(x < 1e-13 for x in errs[:r]) and errs[r] > 1e-5
print("  linear 5-cell combination, degrees 0 .. 5:")
lin_errs = []
for d in range(6):
    c = POLY_C[:d + 1]
    um = linear5(poly_cells(c))
    um = (um, um)
    lin_errs.append(poly_error(c, um))
print(f"    {['%.2e' % x for x in lin_errs]}")
assert all(x < 1e-13 for x in lin_errs[:5]) and lin_errs[5] > 1e-5

# (b) periodic cell averages of `sin` on `[0, 2 pi)`, `(cos a - cos (a + h)) / h`, `h = 2 pi / n`,
# a = i h: the max error of `u^-` and `u^+` against `sin ((i + 1) h)` over all interfaces
SIN_NS = [16, 32, 64, 128, 256, 512, 1024]


def sin_cells(n):
    h = 6.283185307179586 / n
    return [(math.cos(i * h) - math.cos(i * h + h)) / h for i in range(n)]


def sin_errors(m, e, p, ns=SIN_NS, near=None):
    """`near = k`: only the interfaces within `k h` of `pi / 2`."""
    out = []
    for n in ns:
        h = 6.283185307179586 / n
        um, up = reconstruct_model(m, e, p, ("periodic",), sin_cells(n))
        idx = [i for i in range(n) if near is None or abs((i + 1) * h - 1.5707963267948966) <= near * h]
        out.append(max(max(abs(um[i] - math.sin((i + 1) * h)), abs(up[i] - math.sin((i + 1) * h)))
                       for i in idx))
    return out


def orders(errs):
    return [math.log2(a / b) for a, b in zip(errs, errs[1:])]


print("(b) periodic cell averages of sin, n = 16 .. 1024: max errors and observed orders")
SIN_ERRS = []
for (m, e, p, r) in ACC_METHODS:
    errs = sin_errors(m, e, p)
    SIN_ERRS.append(errs)
    print(f"  {m} eps {e} p {p}: {['%.3e' % x for x in errs]}\n    orders {['%.2f' % o for o in orders(errs)]}")
# (b') WENO-Z against WENO-JS at the critical point `x = pi / 2` of sin: the interfaces within `3 h`
CRIT_NS = [16, 32, 64, 128, 256, 512]
CRIT_ERRS = []
print("(b') interfaces within 3 h of pi / 2:")
for (m, e, p) in [("weno5", 1e-6, 2), ("wenoZ5", 1e-40, 1), ("weno5", 1e-12, 2), ("wenoZ5", 1e-6, 2)]:
    errs = sin_errors(m, e, p, CRIT_NS, near=3)
    CRIT_ERRS.append(errs)
    print(f"  {m} eps {e} p {p}: {['%.3e' % x for x in errs]}\n    orders {['%.2f' % o for o in orders(errs)]}")
print("  WENO-JS / WENO-Z error ratio:", ["%.2f" % (a / b) for a, b in zip(CRIT_ERRS[0], CRIT_ERRS[1])])

# (c) a step with Dirichlet ghost values `0` and `1`: the overshoot `max u - 1` and the undershoot
# `-min u` over all `2 n` interface values, for the nine configurations of `reconstructConfigs`
STEPS = [[0.0, 0, 0, 0, 1, 1, 1, 1], [0.0, 0, 0, 0, 0.5, 1, 1, 1]]
STEP_OVER = []
print("(c) step overshoot / undershoot (data 0 0 0 0 1 1 1 1 and 0 0 0 0 0.5 1 1 1):")
for u in STEPS:
    row = []
    for (m, e, p) in REC_CONFIGS:
        um, up = reconstruct_model(m, e, p, ("dirichlet", 0.0, 1.0), u)
        a = um + up
        row.append((max(a) - 1, -min(a)))
        print(f"  jump cell {u[4]}: {m} eps {e} p {p}: over {row[-1][0]:.3e}, under {row[-1][1]:.3e}")
    STEP_OVER.append(row)
# the reference tables of `testReconstructAccuracy` (full precision), in the order of the Lean test
print("sinErrRef =", [[float(x) for x in row] for row in SIN_ERRS])
print("critErrRef =", [[float(x) for x in row] for row in CRIT_ERRS])
print("stepOverRef =", [[[float(a), float(b)] for (a, b) in row] for row in STEP_OVER])


# Finite differences: the compact (Padé) schemes (Phase 7, `testCompact`).
# `compact_model` assembles the system of `Compact.applyPeriodic` / `Compact.applyClosed`
# (`Internal/Impl/Compact.lean`, `bands` and `rightSide`) in NumPy and solves it with SciPy:
# the closed ones (`n >= 4`) by `scipy.linalg.solve_banded((1, 1), ...)`, the periodic ones by
# `scipy.linalg.solve_circulant` (a dense solve for `n <= 2`, where the cyclic neighbours coincide);
# both are cross-checked against `np.linalg.solve` of the full matrix.
# Rows of the closed system: `diag = 1`; row 0 `upper = alpha0`, row n-1 `lower = alpha0`;
# rows 1 and n-2 couple with the narrowest scheme of the same derivative (1/4 for m = 1, 1/10 for
# m = 2, else alpha) and the right side of `first4` / `second4`; the closure rows read the nodes 0..3
# (mirrored with the sign (-1)^m0 at the right end). Reads outside the grid take the nearest node.
import scipy
from scipy.linalg import solve_banded as cm_solve_banded, solve_circulant as cm_solve_circulant

print(f"compact_model: SciPy {scipy.__version__}, NumPy {np.__version__}")


def compact_scheme(name, alpha=None):
    """`(alpha, offsets, weights, m, closure)` of the named schemes of `Compact.lean` and of the
    user scheme of the test (Lele's family, order 4, alpha = 3/10, with the explicit third-order
    one-sided closure)."""
    cl_first3 = (2.0, [0, 1, 2, 3], [-5 / 2, 2, 1 / 2, 0.0], 1)
    cl_second3 = (11.0, [0, 1, 2, 3], [13.0, -27.0, 15.0, -1.0], 2)
    if name == "first4":
        return (1 / 4, [-1, 1], [-3 / 4, 3 / 4], 1, cl_first3)
    if name == "first6":
        return (1 / 3, [-2, -1, 1, 2], [-1 / 36, -7 / 9, 7 / 9, 1 / 36], 1, cl_first3)
    if name == "second4":
        return (1 / 10, [-1, 0, 1], [6 / 5, -12 / 5, 6 / 5], 2, cl_second3)
    if name == "lele4":
        al = 3 / 10
        a, b = 2 * (al + 2) / 3, (4 * al - 1) / 3
        return (al, [-2, -1, 1, 2], [-b / 4, -a / 2, a / 2, b / 4], 1,
                (0.0, [0, 1, 2, 3], [-11 / 6, 3.0, -3 / 2, 1 / 3], 1))
    if name == "periodic-only":
        return (1 / 4, [-1, 1], [-3 / 4, 3 / 4], 1, None)
    raise ValueError(name)


def cm_read(u, idx):
    return u[min(max(idx, 0), len(u) - 1)]


def compact_matrix(scheme, periodic, n):
    """The full left-side matrix."""
    alpha, offs, ws, m, cl = scheme
    A = np.eye(n)
    if periodic:
        for i in range(n):
            A[i, (i - 1) % n] += alpha
            A[i, (i + 1) % n] += alpha
        return A
    a0 = cl[0] if cl is not None else 0.0
    narrow = 1 / 4 if m == 1 else (1 / 10 if m == 2 else alpha)
    for i in range(1, n - 1):
        c = narrow if i in (1, n - 2) else alpha
        A[i, i - 1] = c
        A[i, i + 1] = c
    A[0, 1] = a0
    A[n - 1, n - 2] = a0
    return A


def compact_rhs(scheme, periodic, h, u):
    alpha, offs, ws, m, cl = scheme
    n = len(u)
    b = np.zeros(n)
    if periodic:
        for i in range(n):
            b[i] = sum(w * u[(i + o) % n] for o, w in zip(offs, ws)) / h ** m
        return b
    for i in range(n):
        if i == 0:
            b[i] = 0.0 if cl is None else sum(w * cm_read(u, o) for o, w in zip(cl[1], cl[2])) / h ** cl[3]
        elif i == n - 1:
            b[i] = 0.0 if cl is None else (-1) ** cl[3] * sum(
                w * cm_read(u, n - 1 - o) for o, w in zip(cl[1], cl[2])) / h ** cl[3]
        elif i in (1, n - 2) and m == 1:
            b[i] = 3 / 4 * (cm_read(u, i + 1) - cm_read(u, i - 1)) / h
        elif i in (1, n - 2) and m == 2:
            b[i] = (6 / 5 * cm_read(u, i - 1) - 12 / 5 * cm_read(u, i) + 6 / 5 * cm_read(u, i + 1)) / h ** 2
        else:
            b[i] = sum(w * cm_read(u, i + o) for o, w in zip(offs, ws)) / h ** m
    return b


def compact_model(scheme, periodic, h, u):
    """The solution `v` of the compact system for the data `u` (list) and the spacing `h`, or
    `None` for the cases `applyClosed` answers `none` (`n < 4`, no closure)."""
    alpha = scheme[0]
    n = len(u)
    if not periodic and (n < 4 or scheme[4] is None):
        return None
    A = compact_matrix(scheme, periodic, n)
    b = compact_rhs(scheme, periodic, h, np.array(u, dtype=float))
    dense = np.linalg.solve(A, b)
    if periodic:
        if n <= 2:
            v = dense
        else:
            col = np.zeros(n)
            col[0], col[1], col[-1] = 1.0, alpha, alpha
            v = cm_solve_circulant(col, b)
    else:
        ab = np.zeros((3, n))
        ab[0, 1:] = np.diag(A, 1)
        ab[1, :] = np.diag(A)
        ab[2, :-1] = np.diag(A, -1)
        v = cm_solve_banded((1, 1), ab, b)
    assert np.allclose(v, dense, rtol=1e-10, atol=1e-10), (scheme[0], periodic, n)
    return v


COMPACT_H = 0.1
COMPACT_SCHEMES = ["first4", "first6", "second4", "lele4"]
COMPACT_PERIODIC_NS = [1, 2, 3, 8, 17]
COMPACT_CLOSED_NS = [4, 5, 8, 17]
print("compactRef[scheme][periodic = 0 / closed = 1][size] = compact_model, u_i = ((7 i^2 + 3 i) % 11) / 4 - 1,",
      "h =", COMPACT_H, "(second4 closed starts at n = 5: its n = 4 system is singular)")
print("compactRef = [")
for name in COMPACT_SCHEMES:
    sch = compact_scheme(name)
    rows = []
    for periodic, ns in ((True, COMPACT_PERIODIC_NS), (False, COMPACT_CLOSED_NS)):
        vs = []
        for n in ns:
            if name == "second4" and not periodic and n == 4:
                assert abs(np.linalg.det(compact_matrix(sch, False, 4))) < 1e-12
                continue
            vs.append("[" + ", ".join(repr(float(x)) for x in compact_model(sch, periodic, COMPACT_H, apply_data(n))) + "]")
        rows.append("[" + ", ".join(vs) + "]")
    print("  [" + ", ".join(rows) + "],")
print("]")
# the `none` cases
assert compact_model(compact_scheme("first4"), False, COMPACT_H, apply_data(3)) is None
assert compact_model(compact_scheme("periodic-only"), False, COMPACT_H, apply_data(8)) is None
# the order on sin: the sixth-order derivative of sin (2 pi x) on a periodic grid
for name in ("first4", "first6"):
    sch = compact_scheme(name)
    errs = []
    for n in (16, 32, 64):
        x = np.arange(n) / n
        v = compact_model(sch, True, 1 / n, list(np.sin(2 * np.pi * x)))
        errs.append(float(np.max(np.abs(v - 2 * np.pi * np.cos(2 * np.pi * x)))))
    print(f"compact {name} periodic error on sin(2 pi x), n = 16, 32, 64: {errs}, orders {orders(errs)}")


# Compact schemes: accuracy and modified wavenumbers (`testCompactAccuracy`).
# (a) periodic `sin (2 pi x)`, n = 16 .. 512: max error of the first derivative (`first4`, `first6`) and
#     of the second derivative (`second4`) against the exact derivative, with `compact_model`.
# (b) non-periodic on [0, 1], x_i = i / (n - 1), `exp` and `sin`, n = 16 .. 512: the max error over all
#     nodes and over the nodes 5 <= i <= n - 6 (away from the closures), first derivative for
#     `first4`/`first6`, second derivative for `second4`.
# (c) modified wavenumbers: for sin (k x) on the periodic grid with n = 16 (w = k h = pi j / 8,
#     j = 1, 2, 4, 6), `applyPeriodic` gives exactly `(w'/h) cos (k x_i)` with
#     w' = (a sin w + b/2 sin 2w) / (1 + 2 alpha cos w), resp. `-(w''^2 / h^2) sin (k x_i)` with
#     w''^2 = (2 a (1 - cos w) + b/2 (1 - cos 2w)) / (1 + 2 alpha cos w); the ratios w'/w, w''^2/w^2,
#     and those of `central2` (sin w) and `central4` (4/3 sin w - 1/6 sin 2w), `secondCentral2`
#     (2 (1 - cos w)).
CA_NS = [16, 32, 64, 128, 256, 512]
CA_SCHEMES = [("first4", 1), ("first6", 1), ("second4", 2)]


def ca_exact(f, m, x):
    if f == "sin2pi":
        k = 2 * np.pi
        return k ** m * (np.cos(k * x) if m == 1 else -np.sin(k * x))
    if f == "exp":
        return np.exp(x)
    if f == "sin":
        return np.cos(x) if m == 1 else -np.sin(x)


def ca_func(f, x):
    return {"sin2pi": np.sin(2 * np.pi * x), "exp": np.exp(x), "sin": np.sin(x)}[f]


CA_PER = []
print("(a) periodic sin(2 pi x), max errors, n = 16 .. 512:")
for name, m in CA_SCHEMES:
    sch = compact_scheme(name)
    errs = []
    for n in CA_NS:
        x = np.arange(n) / n
        v = compact_model(sch, True, 1 / n, list(ca_func("sin2pi", x)))
        errs.append(float(np.max(np.abs(v - ca_exact("sin2pi", m, x)))))
    CA_PER.append(errs)
    print(f"  {name}: {['%.3e' % e for e in errs]} orders {['%.2f' % o for o in orders(errs)]}")
CA_CLOSED = []
print("(b) non-periodic on [0, 1], (all nodes, nodes 5 <= i <= n - 6):")
for name, m in CA_SCHEMES:
    sch = compact_scheme(name)
    for f in ("exp", "sin"):
        eall, eint = [], []
        for n in CA_NS:
            x = np.arange(n) / (n - 1)
            v = compact_model(sch, False, 1 / (n - 1), list(ca_func(f, x)))
            d = np.abs(v - ca_exact(f, m, x))
            eall.append(float(d.max()))
            eint.append(float(d[5:n - 5].max()))
        CA_CLOSED.append((eall, eint))
        print(f"  {name} {f}: all {['%.3e' % e for e in eall]} orders {['%.2f' % o for o in orders(eall)]}")
        print(f"      interior {['%.3e' % e for e in eint]} orders {['%.2f' % o for o in orders(eint)]}")
print("caPeriodicRef =", CA_PER)
print("caClosedRef =", [[a, b] for a, b in CA_CLOSED])

CA_W = [np.pi / 8, np.pi / 4, np.pi / 2, 3 * np.pi / 4]
CA_ABAL = {"first4": (1 / 4, 3 / 2, 0.0), "first6": (1 / 3, 14 / 9, 1 / 9), "second4": (1 / 10, 6 / 5, 0.0)}
print("(c) modified wavenumbers, w = pi/8, pi/4, pi/2, 3 pi/4:")
for name, (al, a, b) in CA_ABAL.items():
    row = []
    for w in CA_W:
        if name == "second4":
            val = (2 * a * (1 - np.cos(w)) + b / 2 * (1 - np.cos(2 * w))) / (1 + 2 * al * np.cos(w)) / w ** 2
        else:
            val = (a * np.sin(w) + b / 2 * np.sin(2 * w)) / (1 + 2 * al * np.cos(w)) / w
        row.append(float(val))
    print(f"  {name}: {['%.6f' % r for r in row]}")
    # the model reproduces the closed form at the grid wavenumbers
    n = 16
    sch = compact_scheme(name)
    for j, w in zip((1, 2, 4, 6), CA_W):
        x = np.arange(n) / n
        k = 2 * np.pi * j
        v = compact_model(sch, True, 1 / n, list(np.sin(k * x)))
        if name == "second4":
            want = -(row[(1, 2, 4, 6).index(j)] * w ** 2) * n ** 2 * np.sin(k * x)
        else:
            want = row[(1, 2, 4, 6).index(j)] * w * n * np.cos(k * x)
        assert np.allclose(v, want, rtol=1e-12, atol=1e-12), (name, j)
for name, f in (("central2", lambda w: np.sin(w)), ("central4", lambda w: 4 / 3 * np.sin(w) - np.sin(2 * w) / 6)):
    print(f"  {name}: {['%.6f' % (f(w) / w) for w in CA_W]}")
print("  secondCentral2:", ['%.6f' % (2 * (1 - np.cos(w)) / w ** 2) for w in CA_W])

# Generalization plan, Phase 2: CG on `Complex64^[8]` (`SciLeanTests/LinearAlgebraGeneral.lean`).
# The Hermitian positive definite tridiagonal `H` with diagonal 3 and superdiagonal
# `u_i = (-1 + 0.1 i) + (0.5 - 0.05 i) j` (i = 0 .. 6), subdiagonal `conj u_i`, and
# `b_i = (i + 1) + (0.5 i - 1) j`. `numpy.linalg.solve` gives `x` (the K := Complex64 run and the
# real-symmetric K := Float run of the same operator both converge to it).
CG_C_N = 8
CG_C_H = np.zeros((CG_C_N, CG_C_N), dtype=complex)
for i in range(CG_C_N):
    CG_C_H[i, i] = 3.0
for i in range(CG_C_N - 1):
    u = complex(-1.0 + 0.1 * i, 0.5 - 0.05 * i)
    CG_C_H[i, i + 1] = u
    CG_C_H[i + 1, i] = np.conj(u)
CG_C_B = np.array([complex(i + 1.0, 0.5 * i - 1.0) for i in range(CG_C_N)])
assert np.allclose(CG_C_H, CG_C_H.conj().T) and np.linalg.eigvalsh(CG_C_H).min() > 0
CG_C_X = np.linalg.solve(CG_C_H, CG_C_B)
print("CG Complex64 Hermitian tridiagonal: eigenvalues", np.linalg.eigvalsh(CG_C_H).tolist())
print("  ‖b‖ =", repr(float(np.linalg.norm(CG_C_B))))
print("  x.re =", [float(v) for v in CG_C_X.real])
print("  x.im =", [float(v) for v in CG_C_X.imag])

# Generalization plan, Phase 2: Arnoldi on `Complex64^[8]` (`SciLeanTests/LinearAlgebraGeneral.lean`).
# The non-Hermitian tridiagonal `G` with diagonal `d_i = (2 + 0.1 i) + (0.3 (i % 3) - 0.3) j`,
# superdiagonal `u_i = (-1 + 0.1 i) + (0.5 - 0.05 i) j` (as `CG_C_H`), subdiagonal
# `l_i = (-0.5 + 0.05 i) + (-0.2 + 0.1 i) j` (`G[i + 1, i]`), and `b` of `CG_C_B`.
# `arnoldi_model` is complex modified Gram-Schmidt Arnoldi, `h_ij = vdot(v_i, w)` (conjugate-linear
# in `v_i`), `h_{j+1,j} = ‖w‖` (real, positive); the 7 x 6 matrix `h` of `k = 6` steps is quoted in
# the test (row-major, real and imaginary parts).
def arnoldi_model(A, b, k):
    n = len(b)
    V = np.zeros((k + 1, n), dtype=complex)
    H = np.zeros((k + 1, k), dtype=complex)
    V[0] = b / np.linalg.norm(b)
    for j in range(k):
        w = A @ V[j]
        for i in range(j + 1):
            H[i, j] = np.vdot(V[i], w)
            w = w - H[i, j] * V[i]
        H[j + 1, j] = np.linalg.norm(w)
        V[j + 1] = w / H[j + 1, j]
    return V, H


AR_C_G = np.zeros((CG_C_N, CG_C_N), dtype=complex)
for i in range(CG_C_N):
    AR_C_G[i, i] = complex(2.0 + 0.1 * i, 0.3 * (i % 3) - 0.3)
for i in range(CG_C_N - 1):
    AR_C_G[i, i + 1] = complex(-1.0 + 0.1 * i, 0.5 - 0.05 * i)
    AR_C_G[i + 1, i] = complex(-0.5 + 0.05 * i, -0.2 + 0.1 * i)
AR_C_V, AR_C_H = arnoldi_model(AR_C_G, CG_C_B, 6)
assert np.allclose(AR_C_G @ AR_C_V[:6].T, AR_C_V.T @ AR_C_H, atol=1e-13)
assert np.allclose(AR_C_V.conj() @ AR_C_V.T, np.eye(7), atol=1e-13)
print("Arnoldi Complex64 non-Hermitian tridiagonal, k = 6: h.re (row-major 7 x 6) =",
      [float(v) for v in AR_C_H.real.ravel()])
print("  h.im =", [float(v) for v in AR_C_H.imag.ravel()])
print("  eigenvalues of the Hermitian CG_C_H (Lanczos, R := Float, k = 8) =",
      [float(v) for v in np.linalg.eigvalsh(CG_C_H)])

# Generalization plan, Phase 2: GMRES on `Complex64^[8]` (`SciLeanTests/LinearAlgebraGeneral.lean`).
# `numpy.linalg.solve(AR_C_G, CG_C_B)`, the solution of the non-Hermitian system of the Arnoldi test
# (restarted GMRES with `K := Complex64`, with and without the diagonal right preconditioner
# `M r = r / diag G`, and with `K := Float` on the real form, all converge to it); and the solution
# of the cyclic shift system `A x = e_0`, `A e_j = j_unit e_{j+1}` (j < 3), `A e_3 = (0.6 + 0.8 j_unit) e_0`,
# which is `e_3 / (0.6 + 0.8 j_unit) = (0.6 - 0.8 j_unit) e_3` (exact lucky breakdown).
AR_C_X = np.linalg.solve(AR_C_G, CG_C_B)
print("GMRES Complex64 non-Hermitian: x.re =", [float(v) for v in AR_C_X.real])
print("  x.im =", [float(v) for v in AR_C_X.imag])
print("  ‖b - G x‖ =", float(np.linalg.norm(CG_C_B - AR_C_G @ AR_C_X)))
CYC = np.zeros((4, 4), dtype=complex)
for j in range(3):
    CYC[j + 1, j] = 1j
CYC[0, 3] = 0.6 + 0.8j
print("GMRES cyclic shift: x =", np.linalg.solve(CYC, np.array([1, 0, 0, 0], dtype=complex)).tolist())

# Quadrature at other value types (`SciLeanTests/ValuesGeneral.lean`): the closed forms used
# there, against SciPy `quad` (complex_func=True for the complex integrands)
import math
for k in range(6):
    exact = math.factorial(k) * (1 - math.exp(-6) * sum(6 ** j / math.factorial(j) for j in range(k + 1)))
    print(f"int_0^6 x^{k} e^-x =", repr(exact), "quad", repr(integrate.quad(lambda x: x ** k * np.exp(-x), 0, 6)[0]))
for k in range(3):
    closed = 1 if k == 0 else (np.exp(1j * k) - 1) / (1j * k)
    num = integrate.quad(lambda x: np.exp(1j * k * x), 0, 1, complex_func=True)[0]
    print(f"int_0^1 e^(i {k} x) =", repr(complex(closed)), "quad", repr(num))
    closed = np.sqrt(np.pi) * np.exp(-k * k / 4) * np.exp(1j * k)
    num = integrate.quad(lambda x: np.exp(-(x - 1) ** 2) * np.exp(1j * k * x), -np.inf, np.inf,
                         complex_func=True)[0]
    print(f"int_R e^(-(x-1)^2) e^(i {k} x) =", repr(complex(closed)), "quad", repr(num))

# Schrödinger example (`SciLeanTests/Schrodinger.lean`): the ground-state energy of
# -ψ''/2 + V ψ with period 1. For V = lam cos(2 π x) it is π² a₀(lam / π²) / 2, with a₀ the Mathieu
# characteristic value (`scipy.special.mathieu_a(0, q)`; z = π x turns the equation into
# y'' + (a - 2 q cos 2z) y = 0 with a = 2 E / π², q = lam / π²).
from scipy import special


def fourier_ground_state(lam, mu, K=40):
    """Ground energy and the expectation of cos(2 π x) for V = lam cos(2 π x) + mu cos(4 π x),
    in the Fourier basis e^{2 π i k x}, |k| ≤ K (converged far below 1e-15)."""
    k = np.arange(-K, K + 1)
    H = np.diag(2 * np.pi**2 * k**2) + 0.5 * lam * (np.eye(2 * K + 1, k=1) + np.eye(2 * K + 1, k=-1)) \
        + 0.5 * mu * (np.eye(2 * K + 1, k=2) + np.eye(2 * K + 1, k=-2))
    w, v = np.linalg.eigh(H)
    psi = v[:, 0]
    c = psi[1:] @ psi[:-1]  # <psi| cos(2 pi x) |psi> = sum_k psi_k psi_{k+1} (psi is real)
    return float(w[0]), float(c)


for lam in (1.0, 4.0):
    q = lam / np.pi**2
    e_scipy = np.pi**2 * special.mathieu_a(0, q) / 2
    e_fourier = fourier_ground_state(lam, 0.0)[0]
    print(f"Mathieu: lam = {lam}, q = {q!r}, a0 = {float(special.mathieu_a(0, q))!r}, "
          f"E = pi^2 a0 / 2 = {float(e_scipy)!r} (Fourier basis: {e_fourier!r})")
e1, d1 = fourier_ground_state(1.0, 1.0)
print("Schrodinger demo potential V = lam cos(2 pi x) + cos(4 pi x), lam = 1:",
      f"E = {e1!r}, dE/dlam = <cos(2 pi x)> = {d1!r}")
