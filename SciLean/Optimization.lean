/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.Optimization.Types
public import SciLean.Optimization.Basic
public import SciLean.Optimization.Spec

/-!
# Optimization

Finds a local minimum of a function, without constraints. Choose a function by what you can compute:

| You have | Use | Point type |
|---|---|---|
| Value and gradient | `SciLean.Optim.minimize` (start here) | any vector space: `R^[I]`, products, `R^[I, J]`, `Complex64^[I]` |
| Value and gradient, small problem | `SciLean.Optim.minimizeBFGS` | `R^[I]` |
| Value, gradient and Hessian | `SciLean.Optim.minimizeNewton` | `R^[I]` |
| Value only | `SciLean.Optim.nelderMead` | `R^[I]` |
| One variable on an interval | `SciLean.Optim.minimize1D`, or `SciLean.Optim.goldenSection` | `R` |

Every function returns a `SciLean.Optim.Result`. Check its `status` before using the point.

```lean
-- Minimize x₀² + 2 x₁² from (1, 1), passing the value and the gradient.
let r := Optim.minimize
  (fun x : Float^[2] =>
    (x[0] ^ 2 + 2 * x[1] ^ 2, ⊞[2 * x[0], 4 * x[1]]))
  ⊞[1.0, 1.0]
-- r.status is .converged and r.x is close to (0, 0).
```

Constraints, least squares and stochastic methods are not covered. For what each function
guarantees, see `SciLean.Optimization.Spec`.
-/
