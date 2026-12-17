/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.QR
public import SciLean.LinearAlgebra.Internal.Impl.Givens

/-!
# Linear algebra: QR and least squares

* `lstsq`: solves a least squares problem with a full-rank matrix. Start here.
* `QR.factor`: Householder QR, with `QR.applyQ`, `QR.applyQT`, `QR.q` and `QR.r` to use the factors.
* `givens`: the rotation that zeroes one entry of a pair.

For a rank-deficient or wide matrix, use `SciLean.LinearAlgebra.lstsqMinNorm`.
`SciLean.LinearAlgebra.LeastSquaresSpec` states what these functions guarantee.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## QR factorization and least squares -/

namespace QR

/-- Factors `A : R^[I, J]` as $A = Q R$ with Householder reflectors. Costs $O(m n^2)$ for $m$ rows
and $n$ columns.

* `A`: the matrix. It is meant to be tall or square, `nJ ≤ nI`; for a wide matrix, see
  `SciLean.LinearAlgebra.QR`.

Returns a `SciLean.LinearAlgebra.QR`. It cannot fail: a rank-deficient matrix gets a zero on the
diagonal of $R$ (up to rounding at `Float`).

The diagonal of $R$ can be negative: this function does not normalize its sign.

```lean
let A : Float^[3, 2] := ⊞[[1.0, 0.0], [1.0, 1.0], [1.0, 2.0]]
let f := LinearAlgebra.QR.factor A
(LinearAlgebra.QR.q f, LinearAlgebra.QR.r f)
```
-/
def factor (A : R^[I, J]) : QR R I J :=
  Impl.LinearAlgebra.QR.factor A

/-- Applies $Q^T$ of `f` to a vector, without forming $Q$. This is the full $Q$ of size `nI × nI`,
so
the result has `nI` entries. Costs $O(m n)$.

* `f`: the factorization.
* `b`: the vector. -/
def applyQT (f : QR R I J) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.QR.applyQT f b

/-- Applies $Q$ of `f` to a vector, without forming $Q$. This is the full $Q$ of size `nI × nI`.
Costs $O(m n)$.

* `f`: the factorization.
* `b`: the vector. -/
def applyQ (f : QR R I J) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.QR.applyQ f b

/-- The thin $Q$ of `f` as a matrix `R^[I, J]`, the first `nJ` columns of the full $Q$, with
$Q^T Q = 1$. Costs $O(m n^2)$. Prefer `QR.applyQ` and `QR.applyQT` when they are enough.

It is meant for `nJ ≤ nI`. For a wide matrix, the columns from `nI` on are zero. -/
def q (f : QR R I J) : R^[I, J] :=
  Impl.LinearAlgebra.QR.q f

/-- The factor $R$ of `f` as a square upper triangular matrix `R^[J, J]`, with `0` below the
diagonal. It is meant for `nJ ≤ nI`. For a wide matrix, the rows from `nI` on are zero. -/
def r (f : QR R I J) : R^[J, J] :=
  Impl.LinearAlgebra.QR.r f

end QR

/-- The Givens rotation of a pair: returns `(c, s)` such that $[[c, s], [-s, c]]$ maps $(a, b)$ to
$(r, 0)$, with $r = √(a^2 + b^2) ≥ 0$.

* `a`, `b`: the pair.

So $c = a / r$ and $s = b / r$, and $c$ has the sign of $a$. For `a = b = 0` the result is `(1, 0)`.
It does not overflow when $a^2$ or $b^2$ would.

```lean
LinearAlgebra.givens (3.0 : Float) 4.0
-- (0.6, 0.8)
```
-/
def givens (a b : R) : R × R :=
  Impl.LinearAlgebra.givens (ROps.max (ROps.abs a) (ROps.abs b)) a b

/-- Finds `x` minimizing $‖A x - b‖$, for a matrix of full column rank, using QR. Costs $O(m n^2)$
for $m$ rows and $n$ columns.

* `A`: the matrix. All its entries are read.
* `b`: the right-hand side.

Returns `none` for a wide matrix, `nJ > nI`, and when a diagonal entry $r_{jj}$ of $R$ has
$|r_{jj}| ≤ ε ‖A‖$, where $ε$ is machine precision and $‖A‖$ the largest absolute value of an entry.
At
`ℝ` ($ε = 0$) this means exactly that the columns of $A$ are linearly dependent.

At `Float` this test can miss rank deficiency, because QR does not pivot and rounding can leave a
diagonal entry just above the threshold. With the columns $(1, 2, 3)$ and $(2, 4, 6)$ and $b = (1,
0, 0)$ the result is `some` with entries near $10^{15}$. If the rank is in doubt, use
`SciLean.LinearAlgebra.lstsqMinNorm`, which also returns the minimum-norm solution when the
minimizer is not unique.

```lean
-- Fit a line through (0, 1), (1, 2), (2, 2).
let A : Float^[3, 2] := ⊞[[1.0, 0.0], [1.0, 1.0], [1.0, 2.0]]
LinearAlgebra.lstsq A ⊞[1.0, 2.0, 2.0]
-- some ⊞[1.1667, 0.5]
```
-/
def lstsq (A : R^[I, J]) (b : R^[I]) : Option (R^[J]) :=
  Impl.LinearAlgebra.QR.lstsq A b

end SciLean.LinearAlgebra
