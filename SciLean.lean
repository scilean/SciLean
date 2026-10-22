module

public import SciLean.Basic
public import SciLean.RootFinding
public import SciLean.Quadrature
public import SciLean.Interpolation
public import SciLean.Optimization
public import SciLean.ODE
public import SciLean.LinearAlgebra
public import SciLean.FiniteDifferences

/-!
# SciLean

Numerical algorithms with specifications on Mathlib types and fast NumLean implementations.
Start here to see what the library offers; open the area file for the topics and the files that
hold them.

| Area | File | Offers (statements at `ℝ`) |
|---|---|---|
| Root finding | `SciLean/RootFinding.lean` | bisection, Brent, secant, Newton, Newton for systems, Newton–Krylov (API skeleton) |
| Quadrature | `SciLean/Quadrature.lean` | Gauss–Legendre, Gauss–Kronrod, Clenshaw–Curtis, trapezoid, adaptive integration |
| Interpolation | `SciLean/Interpolation.lean` | 1D and 2D interpolation, splines, Chebyshev |
| Optimization | `SciLean/Optimization.lean` | gradient descent, BFGS, L-BFGS, Newton, Nelder–Mead, 1D minimization |
| ODE | `SciLean/ODE.lean` | explicit Runge–Kutta, adaptive steps, dense output, events; implicit methods for mass-matrix problems (skeleton) |
| Linear algebra | `SciLean/LinearAlgebra.lean` | LU, Cholesky, QR, Schur, SVD, Arnoldi, Lanczos, CG, GMRES |
| Finite differences | `SciLean/FiniteDifferences.lean` | stencils, numerical differentiation, grid operators, ENO/WENO, conservation laws, compact schemes |

Layout of an area `A`. `A/Types.lean` has the shared structures. The functions are in
`A/Basic.lean` (or in topic files for a large area) and the statements about them in
`A/Spec.lean` (or `…Spec.lean`). The directory `A/Internal/` is machine-written (implementations,
Mathlib-only mathematics, correctness proofs) and is not meant to be read.

Conventions: `SciLean/Basic.lean`. Usage: `SciLean/Examples.lean` (at `Float`) and
`SciLean/ExamplesGeneral.lean` (a product state), which are built separately
(`lake build SciLean.Examples`, `lake build SciLean.ExamplesGeneral`); nothing in the
library imports them.
-/
