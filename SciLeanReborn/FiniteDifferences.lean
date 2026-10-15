module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Stencils
public import SciLeanReborn.FiniteDifferences.StencilsSpec
public import SciLeanReborn.FiniteDifferences.Derivatives
public import SciLeanReborn.FiniteDifferences.DerivativesSpec
public import SciLeanReborn.FiniteDifferences.Operators
public import SciLeanReborn.FiniteDifferences.OperatorsSpec
public import SciLeanReborn.FiniteDifferences.Reconstruction
public import SciLeanReborn.FiniteDifferences.ReconstructionSpec
public import SciLeanReborn.FiniteDifferences.ConservationLaws
public import SciLeanReborn.FiniteDifferences.ConservationLawsSpec
public import SciLeanReborn.FiniteDifferences.Compact
public import SciLeanReborn.FiniteDifferences.CompactSpec

/-!
# Finite differences

Finite difference stencils on grids, numerical differentiation of functions, differential
operators on uniform grids, ENO/WENO reconstruction, scalar conservation laws by the method of
lines, and compact (Padé) schemes. Nodal data is `R^[n]` (or `R^[n, m]` along an axis); the
spacing `h` is an explicit argument. Every function is total: failure is reported by `Status`
or `Option`, never by `panic`. The conventions of the grids (nodes, cells, interfaces, periodic
indices) are in the module docstring of `Types`.

Where to look. `Types` has the shared structures. Each topic is a pair of files: the file named
after the topic has the functions, and the file with the suffix `Spec` has the statements about
them (what they compute and what they guarantee).

| Topic | Functions | Statements | Offers |
|---|---|---|---|
| Types | `Types` | | `Stencil`, `Boundary`, `UniformGrid`, `Derivatives.Config`, `Reconstruction`, `ConservationLaw`, `Limiter`, `Flux`, `Scheme`, `Compact` |
| Stencils | `Stencils` | `StencilsSpec` | Fornberg weights, uniform and named stencils, application to functions and grid data |
| Numerical differentiation | `Derivatives` | `DerivativesSpec` | `derivative` with Richardson extrapolation and error estimate, `gradient`, `jacobian`, `hessian` |
| Grid operators | `Operators` | `OperatorsSpec` | operators along an axis, 1D and 2D Laplacians, matrix and tridiagonal form, 1D Poisson |
| ENO and WENO | `Reconstruction` | `ReconstructionSpec` | ENO2/3, WENO3, WENO5 (Jiang–Shu), WENO-Z, interface values from cell averages |
| Conservation laws | `ConservationLaws` | `ConservationLawsSpec` | Lax–Friedrichs and Rusanov fluxes, WENO and MUSCL right-hand sides, limiters, SSP-RK tableaus |
| Compact schemes | `Compact` | `CompactSpec` | Lele's tridiagonal first and second derivatives, periodic and with closures |

Usage: `SciLeanReborn/Examples.lean`, section "Finite differences".

The directory `FiniteDifferences/Internal/` holds the machine-written implementations (`Impl`),
the Mathlib-only mathematics (`Theory`) and the correctness proofs (`Spec`) that the files above
delegate to. It is not meant to be read; the statements in the `…Spec` files are the contract.
-/
