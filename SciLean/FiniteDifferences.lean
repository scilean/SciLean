/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Stencils
public import SciLean.FiniteDifferences.StencilsSpec
public import SciLean.FiniteDifferences.Derivatives
public import SciLean.FiniteDifferences.DerivativesSpec
public import SciLean.FiniteDifferences.Operators
public import SciLean.FiniteDifferences.OperatorsSpec
public import SciLean.FiniteDifferences.Reconstruction
public import SciLean.FiniteDifferences.ReconstructionSpec
public import SciLean.FiniteDifferences.ConservationLaws
public import SciLean.FiniteDifferences.ConservationLawsSpec
public import SciLean.FiniteDifferences.Compact
public import SciLean.FiniteDifferences.CompactSpec

/-!
# Finite differences

Approximates derivatives from function values or grid data. Choose a function by what you have and
what you want from it:

* A function `R → R`, one derivative with an error estimate:
  `SciLean.FinDiff.Derivatives.derivative` (start here).
* A function `R^[I] → R`, its gradient or Hessian: `SciLean.FinDiff.Derivatives.gradient`,
  `SciLean.FinDiff.Derivatives.hessian`.
* A function `R^[I] → R^[J]`, its Jacobian: `SciLean.FinDiff.Derivatives.jacobian`.
* A function between vector spaces, its Jacobian times a vector:
  `SciLean.FinDiff.Derivatives.jvp`.
* Grid data `R^[n]`, a derivative at every node: `SciLean.FinDiff.Stencil.apply`.
* Grid data `R^[n, m]`, a derivative along an axis or the Laplacian:
  `SciLean.FinDiff.Stencil.applyAxis`, `SciLean.FinDiff.laplacian2D`.
* Grid data `R^[n]`, a more accurate derivative by one linear solve:
  `SciLean.FinDiff.Compact.applyPeriodic`, `SciLean.FinDiff.Compact.applyClosed`.
* A right-hand side on a grid, the solution of $-u'' = f$: `SciLean.FinDiff.poisson1D`.
* Cell averages, the values at the cell interfaces (ENO, WENO): `SciLean.FinDiff.reconstruct`.
* A conservation law $u_t + f(u)_x = 0$, the right-hand side for an ODE solver:
  `SciLean.FinDiff.rhs`.
* Points and a derivative order, the weights of the formula: `SciLean.FinDiff.fornberg`,
  `SciLean.FinDiff.Stencil.uniform`.

The formula is a `SciLean.FinDiff.Stencil`, and the treatment of the grid ends is a
`SciLean.FinDiff.Boundary`. The spacing `h` is always an explicit argument, and functions on grid
data usually take their arguments in the same order: the method, then `bc`, `h` and the data. The
grid conventions and the exceptions are in `SciLean.FiniteDifferences.Types`.

No function panics. Those that can fail report it: `SciLean.FinDiff.Derivatives.Result` has a
status, and the linear solves return an `Option`. Bad input such as `h = 0` gives `NaN` or an
infinity.

```lean
-- The derivative of sin at 1, with an error estimate.
let r := FinDiff.Derivatives.derivative Float.sin 1
-- r.status is .converged and r.value is close to cos 1.

-- The first derivative of grid data, by central differences.
let du := FinDiff.Stencil.central2.apply .oneSided 1.0
  (⊞[0.0, 1, 4, 9, 16] : Float^[5])
-- du is (0, 2, 4, 6, 8).
```

For what each function guarantees, see `SciLean.FiniteDifferences.StencilsSpec`,
`SciLean.FiniteDifferences.DerivativesSpec`, `SciLean.FiniteDifferences.OperatorsSpec`,
`SciLean.FiniteDifferences.ReconstructionSpec`, `SciLean.FiniteDifferences.ConservationLawsSpec` and
`SciLean.FiniteDifferences.CompactSpec`. Longer examples are in `SciLeanExamples.Usage`, section "Finite
differences".
-/
