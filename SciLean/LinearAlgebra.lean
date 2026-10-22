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

Dense matrices `R^[I, J]` and vectors `R^[I]`, over index types `I`, `J`. Every function is
total: failure is reported by `Option` (a pivot that is exactly zero at `Float`) or, for the
iterative methods, by `Status`, never by `panic`.

Where to look. `Types` has the shared structures. Each topic is a pair of files: the file named
after the topic has the functions, and the file with the suffix `Spec` has the statements about
them (what they compute and what they guarantee).

| Topic | Functions | Statements | Offers |
|---|---|---|---|
| Types | `Types` | | `LU`, `Cholesky`, `QR`, `Hessenberg`, `Schur`, `SVD`, `Arnoldi`, `Lanczos`, `Config`, `KrylovConfig`, `Status`, `Result` |
| Direct solves | `Direct` | `DirectSpec` | LU, triangular, tridiagonal and cyclic tridiagonal systems, Cholesky |
| Least squares | `LeastSquares` | `LeastSquaresSpec` | Householder QR, Givens rotations, `lstsq` |
| Eigenvalues and SVD | `Eigen` | `EigenSpec` | Hessenberg reduction, real Schur form, eigenvalues, SVD and truncation, minimum-norm least squares |
| Krylov subspaces | `Krylov` | `KrylovSpec` | Arnoldi, Lanczos, Ritz values, matrix-free on a general state type `X` (`R^[I]`, products, nested tensors, `Complex64^[I]`) |
| Krylov solvers | `Iterative` | `IterativeSpec` | preconditioned CG and restarted GMRES, matrix-free on a general `X`, configured by `KrylovConfig` |

The directory `LinearAlgebra/Internal/` holds the machine-written implementations (`Impl`), the
Mathlib-only mathematics (`Theory`) and the correctness proofs (`Spec`) that the files above
delegate to. It is not meant to be read; the statements in the `…Spec` files are the contract.
-/
