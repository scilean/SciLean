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

Finite difference stencils on grids, numerical differentiation of functions, differential
operators on uniform grids, ENO/WENO reconstruction, scalar conservation laws by the method of
lines, and compact (Padé) schemes. Nodal data is `R^[n]` (or `R^[n, m]` along an axis); the
spacing `h` is an explicit argument. Every function is total: failure is reported by `Status`
or `Option`, never by `panic`. The conventions of the grids (nodes, cells, interfaces, periodic
indices) are in the module docstring of `Types`.

The few shared abstractions: a `Stencil` is the finite difference formula (used by the numerical
derivatives, the grid operators and, as the right side, by the compact schemes), a `Boundary`
is the boundary treatment of every operator on grid data, and a `ConservationLaw` with a
`Scheme` gives the right-hand side `rhs`. Every operator on grid data has the argument order
implicit sizes, method, `bc`, `h`, data: `Stencil.apply s bc h u`, `laplacian1D bc h u`,
`reconstruct method bc ū`, `rhs law scheme bc h u`.

Where to look. `Types` has the shared structures. Each topic is a pair of files: the file named
after the topic has the functions, and the file with the suffix `Spec` has the statements about
them (what they compute and what they guarantee).

| Topic | Functions | Statements | Offers |
|---|---|---|---|
| Types | `Types` | | `Stencil`, `Boundary`, `Derivatives.Config`/`Status`/`Result`, `Reconstruction`, `ConservationLaw`, `Limiter`, `Flux`, `Scheme`, `Compact` |
| Stencils | `Stencils` | `StencilsSpec` | `fornberg`, `Stencil.uniform`, the named stencils, `Stencil.applyAt` (functions) and `Stencil.apply` (grid data) |
| Numerical differentiation | `Derivatives` | `DerivativesSpec` | `derivative` by a `Stencil` with Richardson extrapolation and error estimate, `gradient`, `jacobian`, `hessian`, `jvp` / `jvpInPlace` (the directional difference `Df(x) v` of `f : X → Y` on general vector spaces) |
| Grid operators | `Operators` | `OperatorsSpec` | `Stencil.applyAxis`, `laplacian1D`, `laplacian2D`, `Stencil.toMatrix`, `Stencil.tridiagonal`, `poisson1D` |
| ENO and WENO | `Reconstruction` | `ReconstructionSpec` | `reconstruct`: ENO2/3, WENO3, WENO5 (Jiang–Shu), WENO-Z, interface values from cell averages |
| Conservation laws | `ConservationLaws` | `ConservationLawsSpec` | `rhs law scheme` (WENO, MUSCL), Lax–Friedrichs and Rusanov `Flux.eval`, `Limiter.phi`, `cflStep`, `sspRK2`, `sspRK3` |
| Compact schemes | `Compact` | `CompactSpec` | `first4`, `first6`, `second4`, `applyPeriodic`, `applyClosed` (Lele's tridiagonal schemes) |

Usage: `SciLean/Examples.lean`, section "Finite differences".

`Derivatives.jvp` and `jvpInPlace` (the Jacobian-vector product `Df(x) v` of `f : X → Y` between
general vector spaces by a directional difference, written with vector operations) were added for
the matrix-free `Roots.newtonKrylov` by the owner's decision of 2026-10-19; they are implemented,
proved (`DerivativesSpec`) and tested like the rest of the area.

The directory `FiniteDifferences/Internal/` holds the machine-written implementations (`Impl`),
the Mathlib-only mathematics (`Theory`) and the correctness proofs (`Spec`) that the files above
delegate to. It is not meant to be read; the statements in the `…Spec` files are the contract.
-/
