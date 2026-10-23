module

public import SciLean.Basic
public import SciLean.Quadrature.Types
public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.Spec
public import SciLean.Quadrature.Composite
public import SciLean.Quadrature.CompositeSpec
public import SciLean.Quadrature.CompositeConsistency
public import SciLean.Quadrature.CompositeStability
public import SciLean.Quadrature.CompositeConvergence
public import SciLean.Quadrature.CompositeRounding
public import SciLean.Quadrature.IntegralSensitivity

/-!
# Numerical quadrature

One-dimensional integrals `∫ x in a..b, f x` of `f : R → Y`, where `Y` is any value type with
`AddGroupOps` and `SMul R` (`R`, tensors, products, `Complex64^[I]`); `integrate` also needs `RNorm`.

* **Rules** (`Rule R n`): `n` nodes and weights on the reference interval `[-1, 1]`, applied to
  any `[a, b]` by the affine map, or as a composite rule on `m` equal subintervals. Constructors:
  `gaussLegendre`, `gaussKronrod`, `clenshawCurtis`, `trapezoid`, `simpson`. Nodes and weights
  are plain tensors, so they can be used directly (finite elements, tensor-product rules).
* **Adaptive integration** (`integrate`): Gauss–Kronrod with bisection of the subinterval with
  the largest error estimate, until the estimate meets `atol + rtol * rnorm value`.
* **Improper integrals** (`integrateOn`): half-lines and the whole line by a fixed change of
  variables onto `[-1, 1]`, then `integrate`.

Boxes and other multi-dimensional domains are not part of this proposal; tensor products of
rules are the intended route.

## Map of the area

* `Types`: `Rule`, `Config`, `Result`, `Interval`.
* `Basic`: the constructors of rules and the adaptive entry points `integrate`, `integrateOn`.
* `Spec`: what `integrate`, `integrateOn` and the Gauss–Legendre rules guarantee.
* Composite rules (topic):
  * `Composite`: `Rule.apply`, `Rule.composite`.
  * `CompositeSpec`: specification, `Rule.apply_eq`, `Rule.composite_eq`.
  * `CompositeConsistency`: `Rule.ExactToDegree` (trapezoid, Simpson, Gauss–Legendre) and the one-panel error
    `Rule.apply_error_le`.
  * `CompositeStability`: perturbation of the integrand (`Rule.composite_sub_composite_le`) and of the rule
    data (`Rule.composite_perturb_le`).
  * `CompositeConvergence`: the generic `Rule.composite_error_le` and its sharper instances
    `Rule.trapezoid_composite_error_le`, `Rule.gaussLegendre_composite_error_le`.
  * `CompositeRounding`: rounding of the composite rule at a scalar `R` (`Rule.toReal`, `Rule.CompositeFinite`,
    `Rule.composite_rounding_le`, `Rule.composite_rounding_eq_of_exact`, the headline `Rule.composite_rounding_integral_le`).
  * `IntegralSensitivity`: sensitivity of `∫ x in a..b, g x` to `g` (`integral_sub_integral_le`).
-/
