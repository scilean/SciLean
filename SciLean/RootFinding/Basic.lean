module

public import SciLean.Basic
public import SciLean.RootFinding.Types
public import SciLean.RootFinding.Internal.Impl.Bracketing
public import SciLean.RootFinding.Internal.Impl.Open
public import SciLean.RootFinding.Internal.Impl.Iteration
public import SciLean.RootFinding.Internal.Impl.System

/-!
# Root finding: functions

The root finders for one variable and for square systems. `SciLean.RootFinding` helps you choose
one, and `SciLean.RootFinding.Spec` states what they guarantee.
-/

@[expose] public section

namespace SciLean.Roots

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Bracketing methods -/

/-- Looks for a root of `f : R → R` in a bracket by bisection: halves the bracket until it is small.
Usually slower than `brent`, but the bracket shrinks by the same factor every iteration, whatever
`f` does, so the error is known at any stage.

* `f`: the function. A sign change only proves a root if `f` is continuous on the bracket.
* `a`, `b`: the ends of the bracket, in either order. The values `f a` and `f b` must not have the
  same strict sign; a zero is allowed.
* `cfg`: stops when the bracket is no wider than `cfg.xtol + cfg.rtol * |x|`, where `x` is its
  midpoint. `cfg.ftol` is ignored. See `SciLean.Roots.Config`.

Returns a `SciLean.Roots.Result`. Unless the status is `.noBracket` or `.nonFinite`, `x` is the
midpoint of the
last bracket, which has been halved `iterations` times, and `evals = iterations + 3`. Its `status`
(`SciLean.Roots.Status`) is one of:
* `.converged`: the bracket is small enough.
* `.maxIter`: `cfg.maxIter` halvings without getting there. `x` is still the midpoint.
* `.noBracket`: `f a * f b > 0`. `x` is `a`, with `iterations = 0` and `evals = 2`.
* `.nonFinite`: the function was `NaN` at `x`, an end of the bracket or a point inside it, as
  `Float.sqrt x - 1` on $[-1, 4]$ is at `-1`.

Things to watch for:
* **A root at `0`:** the default tolerance is relative, so the test does not pass there and the run
  ends with `.maxIter`, with an accurate `x`. Set `cfg.xtol`.
* **An exact zero does not stop the run:** the bracket keeps shrinking towards it.
* **A sign change is not always a root:** at a pole such as `1 / (x - 1)` the run reports
  `.converged` at the pole, and `fx` is huge.
* **Not every `NaN` is seen:** the run only sees the points it evaluates, so a function can be `NaN`
  on part of the bracket and still return another status.

```lean
-- Solve cos x = x. Takes 41 halvings, to x about 0.739085.
Roots.bisection (fun x : Float => Float.cos x - x) 0 1

-- An absolute tolerance, for a root at 0.
Roots.bisection (fun x : Float => x) (-1) 2 { xtol := 1e-10 }
```
-/
def bisection (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.bisection f a b cfg

/-- Looks for a root of `f : R → R` in a bracket with Brent's method (inverse quadratic
interpolation and secant steps, falling back to bisection). `findZero` is the same function.

On a smooth function it usually needs far fewer evaluations than `bisection`, but not always: on a
function very flat around its root it can need more.

* `f`: the function. A sign change only proves a root if `f` is continuous on the bracket.
* `a`, `b`: the ends of the bracket, in either order. The values `f a` and `f b` must not have the
  same strict sign; a zero is allowed.
* `cfg`: stops when the value is exactly zero, or when the bracket is no wider than
  `cfg.xtol + cfg.rtol * |x|`. `cfg.ftol` is ignored. See `SciLean.Roots.Config`.

Returns a `SciLean.Roots.Result`. Unless the status is `.noBracket` or `.nonFinite`, `x` is the end
of the last
bracket with the smaller value, and `evals = iterations + 2`. Its `status`
(`SciLean.Roots.Status`) is one of:
* `.converged`: the value is exactly zero or the bracket is small enough. A root at `a` or `b` is
  found with `iterations = 0`.
* `.maxIter`: `cfg.maxIter` steps without getting there. `x` is the best point so far, with no
  error bound.
* `.noBracket`: `f a * f b > 0`. `x` is `a`, with `iterations = 0` and `evals = 2`.
* `.nonFinite`: the function was `NaN` at `x`, an end of the bracket or a point inside it, as
  `Float.sqrt x - 1` on $[-1, 4]$ is at `-1`.

Things to watch for:
* **A root at `0`:** the default tolerance is relative, so unless the run lands exactly on zero it
  ends with `.maxIter`, as with `x * x * x` on $[-1, 2]$. Set `cfg.xtol`.
* **A sign change is not always a root:** at a pole such as `1 / (x - 1)` the run reports
  `.converged` at the pole, and `fx` is huge.
* **Not every `NaN` is seen:** the run only sees the points it evaluates, so a function can be `NaN`
  on part of the bracket and still return another status.

```lean
-- Solve cos x = x. Takes 7 steps, to x about 0.739085.
Roots.brent (fun x : Float => Float.cos x - x) 0 1

-- An absolute tolerance, for a root at 0.
Roots.brent (fun x : Float => x * x * x) (-1) 2 { xtol := 1e-10 }
```
-/
def brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.brent f a b cfg

/-- Looks for a root of `f : R → R` in a bracket. This is the default choice for one variable, and
it is `brent`, whose docstring describes the parameters, the result and the traps.

* `f`: the function.
* `a`, `b`: the ends of the bracket, in either order. The values `f a` and `f b` must not have the
  same strict sign.
* `cfg`: the tolerances and the iteration limit; see `SciLean.Roots.Config`.

```lean
-- Solve cos x = x. r.x is about 0.739085.
let r := Roots.findZero (fun x : Float => Float.cos x - x) 0 1
```
-/
@[inline] def findZero (f : R → R) (a b : R) (cfg : Config R := {}) : Result R :=
  brent f a b cfg

/-! ## Open methods -/

/-- Looks for a root of `f : R → R` with the secant method, which needs no derivative and no
bracket. It may diverge; use `findZero` if you know a sign change.

* `f`: the function.
* `x0`, `x1`: the starting points. They need not bracket a root, but their function values must
  differ, or the first step fails.
* `cfg`: stops when the absolute value of the function at the current point, starting with `x1`,
  is at most `cfg.ftol`, or when a step is no longer than `cfg.xtol + cfg.rtol * |x|`, at the new
  point `x`. With `cfg.xtol = 0` and `cfg.rtol = 0` the step test is off. See
  `SciLean.Roots.Config`.

Returns a `SciLean.Roots.Result` with `evals = iterations + 2`. Its `status`
(`SciLean.Roots.Status`) is one of:
* `.converged`: a stopping test passed. After a step test the residual may still be large, so check
  `fx` if that matters.
* `.maxIter`: `cfg.maxIter` steps without passing a test, for example because the iteration
  diverges. `x` is the last point.
* `.singular`: the last two function values are equal up to rounding, or one of them is `NaN`, so
  no step can be computed. `x` is the current point. With the step test off, this can happen at the
  root itself.

With the default tolerances, a run converging to a root at `0` passes a test only if it lands
exactly on zero; otherwise it ends with `.maxIter`. Set `cfg.xtol` or `cfg.ftol`.

```lean
-- Solve cos x = x. Takes 6 steps, to x about 0.739085.
Roots.secant (fun x : Float => Float.cos x - x) 0 1
```
-/
def secant (f : R → R) (x0 x1 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.secant f x0 x1 cfg

/-- Looks for a root of `f : R → R` with Newton's method. It converges fast near a simple root, but
it may diverge; use `findZero` if you know a sign change.

* `fdf`: returns the value and the derivative together, `fdf x = (f x, f' x)`, which is what
  automatic differentiation produces.
* `x0`: the starting point.
* `cfg`: stops when the absolute value of the function at the current point is at most `cfg.ftol`,
  or when a step is no longer than `cfg.xtol + cfg.rtol * |x|`, at the new point `x`. With
  `cfg.xtol = 0` and `cfg.rtol = 0` the step test is off. See `SciLean.Roots.Config`.

Returns a `SciLean.Roots.Result` with `evals = iterations + 1`, counting calls of `fdf`. Its
`status` (`SciLean.Roots.Status`) is one of:
* `.converged`: a stopping test passed. After a step test the residual may still be large, for
  example if `cfg.xtol` is large enough for the first step to pass. Check `fx` if that matters.
* `.maxIter`: `cfg.maxIter` steps without passing a test, for example because the iteration
  diverges or cycles. `x` is the last point.
* `.singular`: the derivative at the current point is zero, or so small that the step would be
  meaningless (`|f' x| * (1 + |x|)` at most `machinePrec * |f x|`), or the value or the derivative
  is `NaN`. `x` is that point.

With the default tolerances, a root at `0` can end with `.maxIter`. A multiple root such as `x * x`
converges only linearly, so it never passes the relative step test there. Set `cfg.xtol` or
`cfg.ftol`.

```lean
-- Solve cos x = x. Takes 5 steps, to x about 0.739085.
Roots.newton
  (fun x : Float => (Float.cos x - x, -Float.sin x - 1)) 0
```
-/
def newton (fdf : R → R × R) (x0 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.newton fdf x0 cfg

/-! ## One-point iterations

Methods that iterate a fixed map $x ↦ g(x)$. They converge at least linearly when the map is a
contraction, and they come with explicit error bounds (see `SciLean.RootFinding.Spec`). -/

/-- Looks for a fixed point of `g : R → R`, a point with $g(x) = x$, by iterating
$x_{k+1} = g(x_k)$. If `g` maps an interval into itself and is a contraction there, with
$|g(x) - g(y)| ≤ k |x - y|$ and $k < 1$, the iteration converges to the only fixed point in the
interval from any start in it, and the error after `n` steps is at most
$k^n / (1 - k) \, |g(x_0) - x_0|$ (Banach's fixed point theorem). Otherwise it may diverge or
cycle.

* `g`: the map.
* `x0`: the starting point.
* `cfg`: stops when $|g(x) - x| ≤$ `cfg.ftol` at the current point, or when a step is no longer
  than `cfg.xtol + cfg.rtol * |x|`, at the new point `x`. With `cfg.xtol = 0` and `cfg.rtol = 0`
  the step test is off. See `SciLean.Roots.Config`.

Returns a `SciLean.Roots.Result` whose `x` is $g$ applied `iterations` times to `x0`, whose `fx` is
the residual $g(x) - x$ there, **not a function value**, and with `evals = iterations + 1`. Its
`status` (`SciLean.Roots.Status`) is one of:
* `.converged`: a stopping test passed. With a contraction of constant `k`, a step test that passes
  bounds the error by `k / (1 - k)` times the step, so for `k` close to `1` it says little.
* `.maxIter`: `cfg.maxIter` steps without passing a test. `x` is the last point.
* `.nonFinite`: $g(x)$ was `NaN` at the returned point.

```lean
-- Solve x = cos x. |g'| is about 0.67 at the fixed point: takes 71 steps, to x about 0.739085.
Roots.fixedPoint (fun x : Float => Float.cos x) 0
```
-/
def fixedPoint (g : R → R) (x0 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.fixedPoint g x0 cfg

/-- Looks for a root of `f : R → R` with Whittaker's method, $x_{k+1} = x_k - f(x_k) / λ$: Newton's
method with the derivative frozen at the constant `lam`. It needs no derivative and one evaluation
per step, and converges linearly.

It is the fixed-point iteration of $g(x) = x - f(x) / λ$. If on an interval $[a, b]$ with
$f(a) ≤ 0 ≤ f(b)$ the slopes of `f` lie between `m > 0` and `lam`, that is
$m (x - y) ≤ f(x) - f(y) ≤ λ (x - y)$ for $y ≤ x$, then `g` maps $[a, b]$ into itself and is a
contraction there with constant $1 - m / λ$, and the iteration converges from any start in
$[a, b]$ to the only root there. With a derivative, take `lam` at least $\max f'$; a smaller `lam`
is faster as long as it stays above that maximum. For a decreasing `f`, take `lam` negative.

* `f`: the function.
* `lam`: the slope used in every step. It must not be zero.
* `x0`: the starting point.
* `cfg`: stops when the absolute value of the function at the current point is at most `cfg.ftol`,
  or when a step is no longer than `cfg.xtol + cfg.rtol * |x|`, at the new point `x`. With
  `cfg.xtol = 0` and `cfg.rtol = 0` the step test is off. See `SciLean.Roots.Config`.

Returns a `SciLean.Roots.Result` with `evals = iterations + 1`. Its `status`
(`SciLean.Roots.Status`) is one of:
* `.converged`: a stopping test passed. After a step test the error can still be
  $(λ - m) / m$ times the step, so check `fx` if that matters.
* `.maxIter`: `cfg.maxIter` steps without passing a test. `x` is the last point.
* `.singular`: `lam` is zero or `NaN`. `x` is `x0`, with `iterations = 0`.
* `.nonFinite`: the function was `NaN` at the returned point.

```lean
-- Solve cos x = x. f' = -sin x - 1 lies in [-1.85, -1] on [0, 1], so take λ = -1.85.
-- Takes 14 steps, to x about 0.739085.
Roots.whittaker (fun x : Float => Float.cos x - x) (-1.85) 0
```
-/
def whittaker (f : R → R) (lam x0 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.whittaker f lam x0 cfg

/-- Looks for a root of `f : R → R` with the chord method: every step takes the zero of the line
through the fixed point $(c, f(c))$ and the current point $(x, f(x))$,
$x_{k+1} = x_k - f(x_k) (x_k - c) / (f(x_k) - f(c))$. It is the secant method with one end frozen,
and converges linearly.

The classical use: if on $[a, b]$ the function is increasing and convex with $f(a) < 0 < f(b)$
(Fourier's conditions, `SciLean.Roots.FourierConditions`), then `chord f b a` increases
monotonically to the only root, and every point it returns is below the root. Concave or decreasing
functions are handled by the matching choice of `c` and `x0`: freeze the end where $f$ and $f''$
have the same sign, and start from the other. On these functions it is the same iteration as
*regula falsi*.

* `f`: the function.
* `c`: the fixed point, usually an end of a bracket.
* `x0`: the starting point, usually the other end.
* `cfg`: stops when the absolute value of the function at the current point is at most `cfg.ftol`,
  or when a step is no longer than `cfg.xtol + cfg.rtol * |x|`, at the new point `x`. With
  `cfg.xtol = 0` and `cfg.rtol = 0` the step test is off. See `SciLean.Roots.Config`.

Returns a `SciLean.Roots.Result` with `evals = iterations + 2`. Its `status`
(`SciLean.Roots.Status`) is one of:
* `.converged`: a stopping test passed. Convergence is linear, so the step can be much smaller than
  the error: under Fourier's conditions the error is at most $(M - m) / m$ times the step, where
  $m$ and $M$ bound $f'$. Check `fx` if that matters.
* `.maxIter`: `cfg.maxIter` steps without passing a test. `x` is the last point.
* `.singular`: the values at `c` and at the current point are equal up to rounding, or one of them
  is `NaN`, so no step can be computed. `x` is the current point.

```lean
-- Solve x² = 2 on [1, 2]: x² - 2 is increasing and convex, so freeze 2 and start at 1.
-- Takes 16 steps, to x about 1.414214.
Roots.chord (fun x : Float => x * x - 2) 2 1
```
-/
def chord (f : R → R) (c x0 : R) (cfg : Config R := {}) : Result R :=
  Impl.Roots.chord f c x0 cfg

/-! ## Systems -/

/-- Looks for a root of a square system $F(x) = 0$ with damped Newton: each step solves
$J(x) Δ = -F(x)$ by LU factorization with partial pivoting, then halves $Δ$ until the residual
norm decreases. It may diverge from a poor starting point.

* `fjac`: returns the residual and the dense Jacobian together, `fjac x = (F x, J x)`, where row `i`
  of `J x` is the gradient of component `i` of `F`.
* `x0`: the starting point.
* `cfg`: stops when the Euclidean norm of the residual at the current point is at most `cfg.ftol`,
  or when an accepted step has norm at most `cfg.xtol + cfg.rtol * ‖x‖`, at the new point `x`. With
  `cfg.xtol = 0` and `cfg.rtol = 0` the step test is off. See `SciLean.Roots.Config`.
* `maxDamping`: the most halvings per step. If none of the trials decreases the residual, the last
  and shortest one is accepted anyway, so **the residual can grow**. With `0` the full step is
  always taken.

Returns a `SciLean.Roots.Result`, where `fx` is the residual at `x`. Its `status`
(`SciLean.Roots.Status`) is one of:
* `.converged`: a stopping test passed. After a step test the residual may still be large, so check
  `fx` if that matters.
* `.maxIter`: `cfg.maxIter` steps accepted without passing a test. `x` is the last point.
* `.singular`: the factorization met a pivot at most `machinePrec` times the largest entry of the
  Jacobian, or a `NaN`. `x` is the current point.

`iterations` counts accepted steps and `evals` counts calls of `fjac`, including rejected trials,
so it is at least `iterations + 1`. Every trial computes a Jacobian, even if it is rejected, and
each step costs $O(n^3)$ for the factorization.

A `NaN` residual is not detected: with a finite Jacobian the run ends with `.maxIter`, after up to
`maxDamping + 1` calls per step, and `x` is `NaN`.

```lean
-- Solve x₀² - x₁ + 1 = 0 and x₀ + x₁ - 3 = 0 from (2, 2).
-- Takes 5 steps, to x = (1, 2).
Roots.newtonSystem
  (fun x : Float^[2] =>
    (⊞[x[0] * x[0] - x[1] + 1, x[0] + x[1] - 3],
     ⊞[[2 * x[0], -1], [1, 1]]))
  ⊞[2.0, 2.0]
```
-/
def newtonSystem {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (x0 : R^[I]) (cfg : Config R := {})
    (maxDamping : ℕ := 10) : Result (R^[I]) :=
  Impl.Roots.newtonSystem fjac x0 cfg maxDamping

end SciLean.Roots
