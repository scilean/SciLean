module

public import SciLeanReborn.Basic
public import SciLeanReborn.RootFinding
public import SciLeanReborn.Quadrature
public import SciLeanReborn.Interpolation
public import SciLeanReborn.Optimization
public import SciLeanReborn.ODE
public import SciLeanReborn.LinearAlgebra
public import SciLeanReborn.FiniteDifferences

/-!
# SciLeanReborn

Numerical algorithms with specifications on Mathlib types and fast NumLean implementations.
Start here to see what the library offers; open the area file for the topics and the files that
hold them.

| Area | File | Offers (statements at `ℝ`) |
|---|---|---|
| Root finding | `SciLeanReborn/RootFinding.lean` | bisection, Brent, secant, Newton, Newton for systems, Newton–Krylov (API skeleton) |
| Quadrature | `SciLeanReborn/Quadrature.lean` | Gauss–Legendre, Gauss–Kronrod, Clenshaw–Curtis, trapezoid, adaptive integration |
| Interpolation | `SciLeanReborn/Interpolation.lean` | 1D and 2D interpolation, splines, Chebyshev |
| Optimization | `SciLeanReborn/Optimization.lean` | gradient descent, BFGS, L-BFGS, Newton, Nelder–Mead, 1D minimization |
| ODE | `SciLeanReborn/ODE.lean` | explicit Runge–Kutta, adaptive steps, dense output, events; implicit methods for mass-matrix problems (skeleton) |
| Linear algebra | `SciLeanReborn/LinearAlgebra.lean` | LU, Cholesky, QR, Schur, SVD, Arnoldi, Lanczos, CG, GMRES |
| Finite differences | `SciLeanReborn/FiniteDifferences.lean` | stencils, numerical differentiation, grid operators, ENO/WENO, conservation laws, compact schemes |

Layout of an area `A`. `A/Types.lean` has the shared structures. The functions are in
`A/Basic.lean` (or in topic files for a large area) and the statements about them in
`A/Spec.lean` (or `…Spec.lean`). The directory `A/Internal/` is machine-written (implementations,
Mathlib-only mathematics, correctness proofs) and is not meant to be read.

Conventions: `SciLeanReborn/Basic.lean`. Usage: `SciLeanReborn/Examples.lean` (at `Float`) and
`SciLeanReborn/ExamplesGeneral.lean` (a product state), which are built separately
(`lake build SciLeanReborn.Examples`, `lake build SciLeanReborn.ExamplesGeneral`); nothing in the
library imports them.
-/
