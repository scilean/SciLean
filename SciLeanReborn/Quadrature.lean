module

public import SciLeanReborn.Basic
public import SciLeanReborn.Quadrature.Types
public import SciLeanReborn.Quadrature.Basic
public import SciLeanReborn.Quadrature.Spec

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
-/
