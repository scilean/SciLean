module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.QR
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Givens

/-!
# Linear algebra: LeastSquares

* `QR.factor`, `QR.applyQT`, `QR.applyQ`, `QR.q`, `QR.r`: Householder QR in the compact form of `QR` with the implicit `Q`.
* `givens`: the Givens rotation of a pair.
* `lstsq`: least squares by QR.

The statements about these functions are in `SciLeanReborn.LinearAlgebra.LeastSquaresSpec`; the bodies delegate to
`LinearAlgebra/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## QR factorization and least squares -/

namespace QR

/-- Householder QR of `A : R^[I, J]` in the compact form of `QR` (LAPACK `geqrf`): for each
column `j` the reflector `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` zeroes the entries of column `j` below the diagonal
and is applied to the later columns, `vⱼ` is stored below the diagonal with the leading entry
`vⱼ[j] = 1` implicit, and `τⱼ = 2 / vⱼᵀ vⱼ`, so that `Hⱼ = householderMatrix vⱼ`. Then
`A = Q R` with `Q = H₀ ⋯ Hₙ₋₁`. Total: a column that is already zero below the diagonal gives
`τⱼ = 0` (`Hⱼ = 1`). The intended case is `nJ ≤ nI`; for a wide matrix, see `QR`.
Cost `O(m n²)`. -/
-- GAP(N18): the zero-column test `‖A[j.., j]‖ = 0` should be `‖A[j.., j]‖ ≤ machinePrec · ‖A‖`.
def factor (A : R^[I, J]) : QR R I J :=
  Impl.LinearAlgebra.QR.factor A

/-- `Qᵀ b` for the implicit full `Q = H₀ ⋯ Hₙ₋₁` of `f`, a vector in `R^[I]`: the reflectors
`H₀, H₁, …` applied in this order to `b`. Cost `O(m n)` and no matrix is formed. -/
def applyQT (f : QR R I J) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.QR.applyQT f b

/-- `Q b` for the implicit full `Q` of `f`: the reflectors `Hₙ₋₁, …, H₀` applied in this order to
`b`. Cost `O(m n)`. -/
def applyQ (f : QR R I J) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.QR.applyQ f b

/-- The thin `Q` of `f`, the first `nJ` columns of the full `Q`, as a matrix `R^[I, J]` with
`Qᵀ Q = 1`: column `j` is `Q eⱼ`. Meant for `nJ ≤ nI`. Cost `O(m n²)`. -/
def q (f : QR R I J) : R^[I, J] :=
  Impl.LinearAlgebra.QR.q f

/-- The factor `R` of `f`, upper triangular and square, `R^[J, J]`: the entries of `f.qr` on and
above the diagonal (rows `j < nJ`), `0` below. Meant for `nJ ≤ nI`. -/
def r (f : QR R I J) : R^[J, J] :=
  Impl.LinearAlgebra.QR.r f

end QR

/-- The Givens rotation of `(a, b)`: returns `(c, s)` such that the rotation
`[[c, s], [-s, c]]` maps `(a, b)` to `(r, 0)` with `r = √(a² + b²) ≥ 0`. Sign convention:
`r` is nonnegative, so `c = a / r` and `s = b / r` (`c` has the sign of `a`). For `a = b = 0` the
result is `(1, 0)`. Computed without overflow of `a²` and `b²`. -/
-- GAP(N18): the test `r = 0` should be `r ≤ machinePrec · scale`, with `scale` the norm of the
-- column that `(a, b)` comes from.
def givens (a b : R) : R × R :=
  Impl.LinearAlgebra.givens a b

/-- Least squares `min_x ‖A x - b‖` by QR: `QR.factor A`, then `Qᵀ b` (`QR.applyQT`), then back
substitution with `R` on the first `nJ` entries. Reads all of `A` and `b`. The result is `none`
when `R` has an exactly zero diagonal entry (`A` is rank deficient, then the minimizer is not
unique), and for a wide matrix `nJ > nI`; the minimum-norm minimizer in that case is the SVD
route. Cost `O(m n²)`. -/
-- GAP(N18): the test `rⱼⱼ = 0` should be `|rⱼⱼ| ≤ machinePrec · ‖A‖` (a numerical rank test).
def lstsq (A : R^[I, J]) (b : R^[I]) : Option (R^[J]) :=
  Impl.LinearAlgebra.QR.lstsq A b

end SciLeanReborn.LinearAlgebra
