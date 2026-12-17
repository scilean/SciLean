/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.Quadrature.Types
public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Spec
public import SciLean.Quadrature.CompositeSpec
public import SciLean.Quadrature.CompositeConsistency
public import SciLean.Quadrature.CompositeStability
public import SciLean.Quadrature.CompositeConvergence
public import SciLean.Quadrature.CompositeRounding
public import SciLean.Quadrature.IntegralSensitivity

/-!
# Numerical quadrature

Computes one-dimensional integrals. The integrand maps `R` to any value type with addition and
scalar multiplication: `R`, tensors, products, `Complex64^[I]`. The adaptive integrators also need
`NumLean.RNorm` on it. Choose a function by what you need:

| You want | Use |
|---|---|
| An integral to a tolerance (start here) | `SciLean.Quad.integrate` |
| An integral over a half-line or the whole line | `SciLean.Quad.integrateOn` |
| A fixed number of integrand evaluations | `SciLean.Quad.Rule.composite` |
| One rule on one interval | `SciLean.Quad.Rule.apply` |

The rules of type `SciLean.Quad.Rule` are `SciLean.Quad.Rule.gaussLegendre`,
`SciLean.Quad.Rule.gaussKronrod`, `SciLean.Quad.Rule.clenshawCurtis`, `SciLean.Quad.Rule.trapezoid`
and `SciLean.Quad.Rule.simpson`. Their nodes and weights are plain tensors, so you can also use them
directly, for example in finite elements or tensor-product rules.

`SciLean.Quad.integrate` and `SciLean.Quad.integrateOn` return a `SciLean.Quad.Result`. Check its
`status` before using the
value.

```lean
-- The integral of sin x from 0 to π, which is 2.
let r := Quad.integrate Float.sin 0 3.141592653589793
-- r.status is .converged and r.value is about 2.0, after 15 calls.

-- The same with Simpson's rule on 10 subintervals, 30 calls.
(Quad.Rule.simpson (R := Float)).composite 10
  Float.sin 0 3.141592653589793
-- About 2.000007.
```

Boxes and other multi-dimensional domains are not covered; combine rules by tensor product instead.

## Guarantees

* `SciLean.Quadrature.Spec`: what `SciLean.Quad.integrate`, `SciLean.Quad.integrateOn` and the
  Gauss–Legendre rules guarantee.
* `SciLean.Quadrature.CompositeSpec`: the formulas of `SciLean.Quad.Rule.apply` and
  `SciLean.Quad.Rule.composite`.
* `SciLean.Quadrature.CompositeConsistency`: which polynomials a rule integrates exactly, and its
  error on one interval.
* `SciLean.Quadrature.CompositeConvergence`: the error as the number of subintervals grows, and
  the limit of the left Riemann sums.
* `SciLean.Quadrature.CompositeStability`: the effect of perturbing the integrand or the rule.
* `SciLean.Quadrature.CompositeRounding`: the floating-point error of a composite rule.
* `SciLean.Quadrature.IntegralSensitivity`: the effect of perturbing the integrand on the exact
  integral.
-/
