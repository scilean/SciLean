/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.RootFinding.Types
public import SciLean.RootFinding.Basic
public import SciLean.RootFinding.Spec
public import SciLean.RootFinding.Internal.Theory.NewtonKrylov

/-!
# Root finding

Solves equations $f(x) = 0$. Choose a function by what you have:

| You have | Use | Point type |
|---|---|---|
| One variable, a sign change on an interval | `SciLean.Roots.findZero` (start here) | `R` |
| The same, with a known error at every stage | `SciLean.Roots.bisection` | `R` |
| One variable, the value and the derivative | `SciLean.Roots.newton` | `R` |
| One variable, the value only, no sign change known | `SciLean.Roots.secant` | `R` |
| A square system, the value and a dense Jacobian | `SciLean.Roots.newtonSystem` | `R^[I]` |

Prefer a method with a bracket when you can find one: it stays inside the bracket, while the
methods with starting points may diverge.

Every function returns a `SciLean.Roots.Result`. Failure is reported in its `status`, never by a
panic, so check it before using the point.

```lean
-- Solve cos x = x on the interval from 0 to 1.
let r := Roots.findZero (fun x : Float => Float.cos x - x) 0 1
-- r.status is .converged and r.x is about 0.739085.
```

Polynomial root solvers, Newton–Krylov methods for large systems, and methods that look for all
the roots of a function are not covered. For what each function guarantees, see
`SciLean.RootFinding.Spec`. The local convergence theorem of inexact Newton methods
(Dembo–Eisenstat–Steihaug) is proved, but no solver of this area uses it yet.
-/
