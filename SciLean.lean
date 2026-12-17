/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

Numerical algorithms in Lean: you run them at `Float`, and they come with theorems at `ℝ` about what
they compute. Open an area to choose a function.

| Area | Module | Offers |
|---|---|---|
| Root finding | `SciLean.RootFinding` | bisection, Brent, secant, Newton, Newton for systems; Newton–Krylov is not implemented yet |
| Quadrature | `SciLean.Quadrature` | Gauss–Legendre, Gauss–Kronrod, Clenshaw–Curtis, trapezoid, adaptive integration |
| Interpolation | `SciLean.Interpolation` | 1D and 2D interpolation, splines, Chebyshev |
| Optimization | `SciLean.Optimization` | gradient descent, BFGS, L-BFGS, Newton, Nelder–Mead, 1D minimization |
| ODE | `SciLean.ODE` | explicit Runge–Kutta, adaptive steps, dense output, events; implicit methods for mass-matrix problems are not implemented yet |
| Linear algebra | `SciLean.LinearAlgebra` | LU, Cholesky, QR, Schur, SVD, Arnoldi, Lanczos, CG, GMRES |
| Finite differences | `SciLean.FiniteDifferences` | stencils, numerical differentiation, grid operators, ENO/WENO, conservation laws, compact schemes |

Each area has the same layout. `Types` holds the options and results, `Basic` or a topic file holds
the functions, and `Spec` or `…Spec` holds the theorems about them. Everything under an `Internal`
directory is implementation, not API.

* **Usage:** `SciLeanExamples.Usage` (at `Float`) and `SciLeanExamples.UsageGeneral` (product and
  complex states), in the separate library `SciLeanExamples` (top-level directory `SciLeanExamples/`).
  `SciLean` does not import it; build it with `lake build SciLeanExamples`.
* **Conventions:** `SciLean.Basic` explains the scalar, the state types, and how to read the
  theorems.
-/
