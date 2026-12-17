/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Direct
public import SciLean.LinearAlgebra.DirectSpec
public import SciLean.LinearAlgebra.LeastSquares
public import SciLean.LinearAlgebra.LeastSquaresSpec
public import SciLean.LinearAlgebra.Eigen
public import SciLean.LinearAlgebra.EigenSpec
public import SciLean.LinearAlgebra.Krylov
public import SciLean.LinearAlgebra.KrylovSpec
public import SciLean.LinearAlgebra.Iterative
public import SciLean.LinearAlgebra.IterativeSpec

/-!
# Linear algebra

Solves linear systems and least squares problems, and computes eigenvalues and singular values.
Matrices are `R^[I, J]` and vectors `R^[I]`, over any index types. Choose a function by your
problem:

| You want | Use |
|---|---|
| To solve a general square system | `SciLean.LinearAlgebra.LU.factor` |
| To solve a symmetric positive definite system | `SciLean.LinearAlgebra.Cholesky.factor` |
| To solve a triangular system | `SciLean.LinearAlgebra.solveUpperTriangular` |
| To solve a tridiagonal system | `SciLean.LinearAlgebra.solveTridiagonal` |
| To solve a large symmetric positive definite system | `SciLean.LinearAlgebra.cg` |
| To solve a large general system | `SciLean.LinearAlgebra.gmres` |
| Least squares, full column rank | `SciLean.LinearAlgebra.lstsq` |
| Least squares, any shape and rank | `SciLean.LinearAlgebra.lstsqMinNorm` |
| Eigenvalues of a square matrix | `SciLean.LinearAlgebra.schur` |
| Singular values, low-rank approximation | `SciLean.LinearAlgebra.svd` |
| Eigenvalue estimates, large symmetric operator | `SciLean.LinearAlgebra.lanczos` |
| Eigenvalue estimates, large general operator | `SciLean.LinearAlgebra.arnoldi` |

No function panics. The direct solvers return `none` when a matrix cannot be factored. The iterative
methods always return a value, with a `SciLean.LinearAlgebra.Status`: check it before using the
result.

```lean
-- Solve a 2 × 2 system with LU.
let A : Float^[2, 2] := ⊞[[2.0, 1.0], [1.0, 3.0]]
(LinearAlgebra.LU.factor A).map
  (fun f => LinearAlgebra.LU.solve f ⊞[3.0, 5.0])
-- some ⊞[0.8, 1.4]

-- The same system without forming a matrix.
let r := LinearAlgebra.cg (K := Float)
  (fun v : Float^[2] => ⊞[2 * v[0] + v[1], v[0] + 3 * v[1]])
  ⊞[3.0, 5.0] 0 { rtol := 1e-10, maxIter := 10 }
-- r.status is .converged and r.x is close to (0.8, 1.4).
```

`SciLean.LinearAlgebra.cg`, `SciLean.LinearAlgebra.gmres`, `SciLean.LinearAlgebra.arnoldi` and
`SciLean.LinearAlgebra.lanczos` take the operator as a function on any state type, so they
suit large problems. The factorizations are plain Lean loops over dense storage, meant for matrices
up to a size of about 100.

The guarantees are stated in `SciLean.LinearAlgebra.DirectSpec`,
`SciLean.LinearAlgebra.LeastSquaresSpec`, `SciLean.LinearAlgebra.EigenSpec`,
`SciLean.LinearAlgebra.KrylovSpec` and `SciLean.LinearAlgebra.IterativeSpec`.
-/
