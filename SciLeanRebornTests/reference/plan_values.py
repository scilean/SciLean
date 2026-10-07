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
