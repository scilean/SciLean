/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Eigen
public import SciLean.LinearAlgebra.Internal.Impl.Arnoldi
public import SciLean.LinearAlgebra.Internal.Impl.Lanczos
public import SciLean.LinearAlgebra.Internal.Impl.Ritz

/-!
# Linear algebra: Krylov subspaces

Estimates eigenvalues of a large operator, using only applications of the operator $A$, on any
vector space `X`: `R^[I]`, products, nested tensors, `Complex64^[I]`.

* `lanczos`, `lanczosCoeffs`: for a symmetric operator, real only. `lanczosCoeffs` keeps no basis,
  so start there when you only need eigenvalues.
* `arnoldi`: for a general operator.
* `Arnoldi.ritzValues`, `Lanczos.ritzValues`, `LanczosCoeffs.ritzValues`: the eigenvalue estimates.

These functions take the operator as `A : X → X`. The norm is `‖v‖₂`; for a state
type of your own it must be the norm of the inner product, $‖v‖_2 = √(re ⟪v, v⟫)$. The scalar `K`
of the inner product is not determined by `X`, so name it at the call, `arnoldi (K := Float) A b k`,
unless the expected type fixes it. Lanczos needs the real scalar, `lanczos (R := Float) A b k`.

`SciLean.LinearAlgebra.KrylovSpec` states what these functions guarantee.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R Rs : Type} [RealModelOps R Rs]

/-! ## Krylov subspaces: Arnoldi, Lanczos and Ritz values -/

section Arnoldi

variable {K : Type} {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc]
  [HasFlatRepr K Ks nK] {X : Type}

section Operator

variable [RCOps R K] [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] [RNorm X R]

/-- Builds an orthonormal basis of the Krylov space of $A$ and $b$, with the Arnoldi process using
modified Gram–Schmidt (Saad, Algorithm 6.2). It costs `k` applications of `A` and $O(k^2 n)$, and
uses $O(k n)$ memory.

* `A`: the operator. It does not need to be symmetric.
* `b`: the start vector.
* `k`: the number of steps.

Returns a `SciLean.LinearAlgebra.Arnoldi`. It stops at a breakdown, when the new vector has norm at
most machine precision times $‖A v_j‖$; then `steps < k` and the rest is zero. A breakdown is good
news: the space is invariant and the Ritz values are exact. For `b = 0` the result is zero, without
applying `A`.

On a space of dimension `n`, at `ℝ` a breakdown always happens for `k ≥ n`. At `Float` rounding can
hide it: the process then continues from rounding noise, so `steps` can reach `n` and `k > n` can
give a spurious extra Ritz value. Keep `k ≤ n`.

There is no reorthogonalization, so at `Float` the basis can lose orthogonality for large `k`.

```lean
let A := fun v : Float^[3] =>
  (⊞[2 * v[0] - v[1], -v[0] + 2 * v[1] - v[2], -v[1] + 2 * v[2]]
    : Float^[3])
let a := LinearAlgebra.arnoldi (K := Float) A ⊞[1.0, 2.0, 3.0] 2
a.ritzValues.1
-- ⊞[0.6202, 2.5798], an estimate of the eigenvalues of A
```
-/
def arnoldi (A : X → X) (b : X) (k : ℕ) : Arnoldi K X k :=
  Impl.LinearAlgebra.arnoldi (R := R) A b k

end Operator

/-- The basis vector $v_j$ of `a`, which is zero for `j > a.steps`. -/
def Arnoldi.vec {k : ℕ} (a : Arnoldi K X k) (j : Fin (k + 1)) : X :=
  Impl.LinearAlgebra.Arnoldi.vec a j

/-- The number of valid Ritz values of `a`, `min (a.steps + 1) k`: `k` without a breakdown, and
`a.steps + 1` after one. -/
def Arnoldi.ritzSize {k : ℕ} (a : Arnoldi K X k) : ℕ :=
  min (a.steps + 1) k

end Arnoldi

section NumLeanOps

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]

/-- Builds an orthonormal basis of the Krylov space of a symmetric $A$, with the Lanczos three-term
recurrence (Saad, Algorithm 6.15, Paige's ordering). It is cheaper than `arnoldi`: `k` applications
of `A` and $O(k n)$, with $O(k n)$ memory for the basis. Real only. If you only need eigenvalues,
use `lanczosCoeffs`.

* `A`: the operator. It is not checked to be symmetric, and the recurrence assumes it is.
* `b`: the start vector.
* `k`: the number of steps.

Returns a `SciLean.LinearAlgebra.Lanczos`. It stops at a breakdown, when the new vector has norm at
most machine precision times $‖A v_j‖$; then `steps < k` and the rest is zero. For `b = 0` the
result
is zero, without applying `A`.

There is no reorthogonalization. At `Float` the basis loses orthogonality as Ritz values converge,
so for large `k` a converged eigenvalue can appear several times among the Ritz values, although $A$
has it only once.

```lean
let A := fun v : Float^[3] =>
  (⊞[2 * v[0] - v[1], -v[0] + 2 * v[1] - v[2], -v[1] + 2 * v[2]]
    : Float^[3])
let l := LinearAlgebra.lanczos (R := Float) A ⊞[1.0, 2.0, 3.0] 2
l.ritzValues
-- ⊞[0.6202, 2.5798]
```
-/
def lanczos (A : X → X) (b : X) (k : ℕ) : Lanczos R X k :=
  Impl.LinearAlgebra.lanczos A b k

/-- The coefficients of `lanczos` without the basis, computed by the same recurrence with the same
breakdown test. Memory is $O(n)$ for the recurrence and $O(k)$ for the result, so this is the form
for eigenvalue estimates of large operators.

* `A`: the operator, symmetric but not checked to be.
* `b`: the start vector.
* `k`: the number of steps.

Returns a `SciLean.LinearAlgebra.LanczosCoeffs`. The trap of `lanczos` about repeated eigenvalues
applies here too.

```lean
let A := fun v : Float^[3] =>
  (⊞[2 * v[0] - v[1], -v[0] + 2 * v[1] - v[2], -v[1] + 2 * v[2]]
    : Float^[3])
let c := LinearAlgebra.lanczosCoeffs (R := Float) A
  ⊞[1.0, 2.0, 3.0] 3
c.ritzValues
-- ⊞[0.5858, 2.0, 3.4142], the exact eigenvalues
```
-/
def lanczosCoeffs (A : X → X) (b : X) (k : ℕ) : LanczosCoeffs R k :=
  Impl.LinearAlgebra.lanczosCoeffs A b k

end NumLeanOps

section Ritz

variable {X : Type}

/-- The basis vector $v_j$ of `l`, which is zero for `j > l.steps`. -/
def Lanczos.vec {k : ℕ} (l : Lanczos R X k) (j : Fin (k + 1)) : X :=
  Impl.LinearAlgebra.Lanczos.vec l j

/-- The square matrix whose eigenvalues are the Ritz values of a real `a`: the leading block of
`a.h` of size `a.ritzSize`. After a breakdown it is the matrix of the operator on the invariant
space. -/
def Arnoldi.ritzBlock {k : ℕ} (a : Arnoldi R X k) : R^[a.ritzSize, a.ritzSize] :=
  Impl.LinearAlgebra.Arnoldi.ritzBlock a

/-- The number of valid Ritz values of `c`, `min (c.steps + 1) k`: `k` without a breakdown, and
`c.steps + 1` after one. A `SciLean.LinearAlgebra.Lanczos` also has it, as `l.ritzSize`. -/
def LanczosCoeffs.ritzSize {k : ℕ} (c : LanczosCoeffs R k) :
    ℕ :=
  min (c.steps + 1) k

/-- The square matrix whose eigenvalues are the Ritz values of `c`: the leading block of size
`c.ritzSize` of the symmetric tridiagonal matrix with `c.alpha` on the diagonal and `c.beta` on the
off-diagonals. -/
def LanczosCoeffs.ritzBlock {k : ℕ} (c : LanczosCoeffs R k) :
    R^[c.ritzSize, c.ritzSize] :=
  Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c

/-- The Ritz values of a real `a`, which estimate eigenvalues of the operator, as a pair `(re, im)`
of real and imaginary parts. Costs $O(m^3)$ for $m$ = `a.ritzSize`. Real only: a complex `K` has no
Ritz values yet.

* `a`: the decomposition.
* `cfg` (`SciLean.LinearAlgebra.Config`): passed to `SciLean.LinearAlgebra.schur`.

Traps:
* Only the first `a.ritzSize` entries are values. The rest are `0` and look like zero eigenvalues.
* The values are not sorted. They follow `SciLean.LinearAlgebra.Schur.eigenvalues`, with conjugate
  pairs adjacent.
* The status of the Schur iteration is not returned, and after `.maxIter` the values are unreliable.
  To check it, look at `(schur a.ritzBlock cfg).status`.
* For a zero start vector the only value is `0`. -/
def Arnoldi.ritzValues {k : ℕ} (a : Arnoldi R X k) (cfg : Config R := {}) : R^[k] × R^[k] :=
  Impl.LinearAlgebra.Arnoldi.ritzValues a cfg

/-- The Ritz values of `c`, which estimate eigenvalues of the operator. They are real, and sorted in
ascending order. Costs $O(m^3)$ for $m$ = `c.ritzSize`.

* `c`: the coefficients.
* `cfg` (`SciLean.LinearAlgebra.Config`): passed to `SciLean.LinearAlgebra.schur`.

Traps:
* Only the first `c.ritzSize` entries are values. The rest are `0`, placed after the sorted values,
  so the whole vector need not be sorted.
* The status of the Schur iteration is not returned, and after `.maxIter` the values are unreliable.
  To check it, look at `(schur c.ritzBlock cfg).status`.
* At `Float`, a converged eigenvalue can appear several times for large `k`; see
  `SciLean.LinearAlgebra.lanczos`.
* For a zero start vector the only value is `0`. -/
def LanczosCoeffs.ritzValues {k : ℕ} (c : LanczosCoeffs R k)
    (cfg : Config R := {}) : R^[k] :=
  Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg

/-- The Ritz values of `l`: `LanczosCoeffs.ritzValues` of its coefficients, with the same traps. -/
def Lanczos.ritzValues {k : ℕ} (l : Lanczos R X k) (cfg : Config R := {}) : R^[k] :=
  l.toLanczosCoeffs.ritzValues cfg

end Ritz

end SciLean.LinearAlgebra
