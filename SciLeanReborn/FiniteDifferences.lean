module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types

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
| Types | `Types` | | `Stencil`, `Boundary`, `UniformGrid`, `Derivatives.Config`, `Reconstruction`, `Limiter`, `Flux`, `Scheme`, `Compact` |

The directory `FiniteDifferences/Internal/` holds the machine-written implementations (`Impl`),
the Mathlib-only mathematics (`Theory`) and the correctness proofs (`Spec`) that the files above
delegate to. It is not meant to be read; the statements in the `…Spec` files are the contract.
-/
