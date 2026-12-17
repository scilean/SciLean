/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.Interpolation.Types
public import SciLean.Interpolation.Basic
public import SciLean.Interpolation.Spec

/-!
# Interpolation

Builds a function through values given at strictly increasing nodes, then evaluates, differentiates
or integrates it. Choose a function by the shape of your data:

| You have | Use |
|---|---|
| Values at nodes of your choice | `SciLean.Interp.interp1D` (start here) |
| Values on an evenly spaced grid | `SciLean.Interp.Interp1D.uniform` |
| A function you can sample | `SciLean.Interp.chebyshevNodes`, `SciLean.Interp.Method.lagrange` |
| Values on a rectangular grid | `SciLean.Interp.Interp2D` |

Then choose a `SciLean.Interp.Method`. The cost is for one call of `SciLean.Interp.Interp1D.eval`
on `n` nodes. Nothing is stored between calls, so the cost is paid at every call.

| Method | The result is | Cost | Good for |
|---|---|---|---|
| `nearest` | a step function | `O(log n)` | lookup tables |
| `linear` | continuous, with kinks at the nodes | `O(log n)` | a robust default, many queries |
| `cubicSpline` | twice continuously differentiable | `O(n)` | smooth data on any nodes |
| `lagrange` | one polynomial through all nodes | `O(n²)` | few samples at Chebyshev nodes |

The values can be `Float`, tensors such as `Float^[J]` and `Float^[I, J]`, or pairs of them such as
`Float^[3] × Float^[2]`. The value type must be storable in a real tensor, so complex values do not
work: pass them as their real and imaginary parts in a real tensor.

```lean
-- Connect three points with straight lines.
let p := Interp.interp1D .linear ⊞[0.0, 1.0, 3.0] ⊞[0.0, 2.0, 3.0]
p.eval 2.0           -- 2.5
p.deriv 2.0          -- 0.5
p.integral 0.0 3.0   -- 6.0
```

Scattered data, radial basis functions and grids in more than two dimensions, uniform or not, are
not covered. For what each function guarantees, see `SciLean.Interpolation.Spec`.
-/
