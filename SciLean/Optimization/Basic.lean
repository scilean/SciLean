/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.Optimization.Types
public import SciLean.Optimization.Internal.Impl.BFGS
public import SciLean.Optimization.Internal.Impl.Minimize
public import SciLean.Optimization.Internal.Impl.Newton
public import SciLean.Optimization.Internal.Impl.NelderMead
public import SciLean.Optimization.Internal.Impl.Scalar

/-!
# Optimization: functions

The minimizers. `SciLean.Optimization` helps you choose one, and `SciLean.Optimization.Spec` states
what they guarantee.
-/

@[expose] public section

namespace SciLean.Optim

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

section NumLeanOps

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]

/-- Looks for a local minimum of a differentiable function, starting from `x0`. This is the default
choice when you have the gradient.

* `fg`: returns the value and the gradient together, `fg x = (f x, ∇f x)`. The gradient is taken
  with respect to the inner product of `X`.
* `x0`: the starting point.
* `method`: `.lbfgs` (default) or `.gradientDescent`, each with its own line search; see
  `SciLean.Optim.Method`.
* `cfg`: the stopping tolerances and the iteration limit; see `SciLean.Optim.Config`.

Returns a `SciLean.Optim.Result` whose `status` (`SciLean.Optim.Status`) is one of:
* `.converged`: a stopping test passed. If `x0` already passes the gradient test, `x0` is returned
  with `iterations = 0`.
* `.maxIter`: `cfg.maxIter` steps were accepted without passing a test.
* `.lineSearchFailed`: no acceptable step was found. `x` is the last accepted point.

`.converged` means a stopping test passed, not that `x` is a minimum: the gradient test also passes
at a saddle point.

`X` can be `R^[I]`, a product, `R^[I, J]`, or `Complex64^[I]` over `Float`. For another `X`, its
`‖·‖₂` must satisfy `‖v‖₂ = √⟪v, v⟫`; otherwise the stopping tests measure in a different norm
from the line search and the directions.

```lean
-- Minimize x₀² + 2 x₁² from (1, 1) with L-BFGS.
Optim.minimize
  (fun x : Float^[2] =>
    (x[0] ^ 2 + 2 * x[1] ^ 2, ⊞[2 * x[0], 4 * x[1]]))
  ⊞[1.0, 1.0]

-- The same with gradient descent and a fixed step.
Optim.minimize
  (fun x : Float^[2] =>
    (x[0] ^ 2 + 2 * x[1] ^ 2, ⊞[2 * x[0], 4 * x[1]]))
  ⊞[1.0, 1.0]
  (.gradientDescent (.fixed 0.1))
```
-/
def minimize (fg : X → R × X) (x0 : X) (method : Method R := .lbfgs) (cfg : Config R := {}) :
    Result R X := Impl.Optim.minimize fg x0 method cfg

end NumLeanOps

/-- Looks for a local minimum with BFGS, which keeps a dense approximation of the inverse Hessian.
It needs `O(n²)` memory, so it suits small problems; for large ones use `minimize` with `.lbfgs`.

* `fg`: returns the value and the gradient together, `fg x = (f x, ∇f x)`.
* `x0`: the starting point.
* `ls`: the line search. The default `.strongWolfe` is recommended: it gives the positive curvature
  BFGS needs, while with other searches updates may be skipped. See `SciLean.Optim.LineSearch`.
* `cfg`: the stopping tolerances and the iteration limit; see `SciLean.Optim.Config`.

The result and its `status` are as for `minimize`.

```lean
Optim.minimizeBFGS
  (fun x : Float^[2] =>
    (x[0] ^ 2 + 2 * x[1] ^ 2, ⊞[2 * x[0], 4 * x[1]]))
  ⊞[1.0, 1.0]
```
-/
def minimizeBFGS (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (ls : LineSearch R := .strongWolfe)
    (cfg : Config R := {}) : Result R (R^[I]) := Impl.Optim.bfgs fg x0 ls cfg

/-- Looks for a local minimum with Newton's method, using the Hessian. Each step solves
$∇^2f(x) d = -∇f(x)$ by LU factorization.

* `fgh`: returns the value, the gradient and the Hessian, `fgh x = (f x, ∇f x, ∇²f x)`.
* `x0`: the starting point.
* `ls`: the line search; see `SciLean.Optim.LineSearch`. With `.backtracking` (default) or
  `.strongWolfe`, a direction that does not descend is replaced by $-∇f(x)$. With `.fixed α` the
  step is always $x + α d$, so it can go uphill.
* `cfg`: the stopping tolerances and the iteration limit; see `SciLean.Optim.Config`.

The result and its `status` are as for `minimize`, plus `.singular` when the Hessian at the current
point cannot be factored. `x` is then that point.

```lean
Optim.minimizeNewton
  (fun x : Float^[2] =>
    (x[0] ^ 2 + 2 * x[1] ^ 2,
     ⊞[2 * x[0], 4 * x[1]],
     ⊞[[2.0, 0], [0, 4]]))
  ⊞[1.0, 1.0]
```
-/
def minimizeNewton (fgh : R^[I] → R × R^[I] × R^[I, I]) (x0 : R^[I])
    (ls : LineSearch R := .backtracking) (cfg : Config R := {}) :
    Result R (R^[I]) := Impl.Optim.minimizeNewton fgh x0 ls cfg

/-- Looks for a local minimum with the Nelder–Mead simplex method, which needs no derivatives.

* `f`: the function to minimize.
* `x0`: the starting point, one vertex of the initial simplex.
* `step`: the length of the other edges of that simplex, one along each coordinate.
* `cfg` (`SciLean.Optim.Config`): stops with `.converged` when the simplex diameter (max norm) is at
  most `cfg.xtol` and the largest minus the smallest vertex value is at most `cfg.ftol`. Both tests
  must pass, and they are absolute. `cfg.gtol` is unused.

The default tolerances are `xtol = ftol = 1e-4`, and they belong to the default value of `cfg`.
**Passing your own `cfg` replaces them**: `{ maxIter := 50 }` has `xtol = ftol = 0`, so it will
usually run until `maxIter`. Set all three together.

Returns the best vertex. `status` is `.converged` or `.maxIter`, and `evals` counts the calls of
`f`.

```lean
Optim.nelderMead
  (fun x : Float^[2] => x[0] ^ 2 + 2 * x[1] ^ 2)
  ⊞[1.0, 1.0]

-- With a custom iteration limit, keeping the default tolerances.
Optim.nelderMead
  (fun x : Float^[2] => x[0] ^ 2 + 2 * x[1] ^ 2)
  ⊞[1.0, 1.0]
  (cfg := { xtol := 1e-4, ftol := 1e-4, maxIter := 500 })
```
-/
def nelderMead (f : R^[I] → R) (x0 : R^[I]) (step : R := 0.1)
    (cfg : Config R := { xtol := 1e-4, ftol := 1e-4 }) :
    Result R (R^[I]) := Impl.Optim.nelderMead f x0 step cfg

/-- Looks for a minimum of `f : R → R` on an interval with Brent's method (golden section with
parabolic interpolation, as in MATLAB's `fminbnd`). Usually needs fewer evaluations than
`goldenSection`.

* `f`: the function to minimize.
* `a`, `b`: the ends of the interval, in either order.
* `xtol`, `rtol`: stops when the bracket is no wider than `xtol + rtol * |x|`.
* `maxIter`: the iteration limit.

Returns the best point found. `status` is `.converged` or `.maxIter`. The result is only guaranteed
to be near the minimizer when `f` has a single minimum on the interval; otherwise it may be any
local minimum.

```lean
Optim.minimize1D (fun x => (x - 1) ^ 2 + Float.sin x) 0 3
```
-/
def minimize1D (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8) (maxIter : ℕ := 500) :
    Result R R := Impl.Optim.minimize1D f a b xtol rtol maxIter

/-- Looks for a minimum of `f : R → R` on an interval by golden-section search. The bracket shrinks
by the same factor `1/φ` (about `0.618`) every iteration, whatever `f` does, which makes the error
easy to bound; `minimize1D` is usually faster.

* `f`: the function to minimize.
* `a`, `b`: the ends of the interval, in either order.
* `xtol`, `rtol`: stops when the bracket is no wider than `xtol + rtol * |x|`.
* `maxIter`: the iteration limit.

Returns the better of the last two interior points. `status` is `.converged` or `.maxIter`. The
error bound needs `f` to have a single minimum on the interval; otherwise the result may be any
local minimum.

```lean
Optim.goldenSection (fun x => (x - 1) ^ 2 + Float.sin x) 0 3
```
-/
def goldenSection (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8)
    (maxIter : ℕ := 500) : Result R R := Impl.Optim.goldenSection f a b xtol rtol maxIter

end SciLean.Optim
