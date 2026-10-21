module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Lanczos
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Schur
public import SciLeanReborn.LinearAlgebra.Internal.Impl.SVD

/-!
# Ritz blocks and Ritz values

Design §5.1. The Ritz values of a real Arnoldi (`K = R`) or Lanczos decomposition, on any state type
`X` (only `h`, `α`, `β` and `steps` are read), are the eigenvalues of the
leading `m × m` block of `H̄ₖ` or `Tₖ`, `m = min (steps + 1) k` (`Ritz.size`): `k` without a
breakdown, `steps + 1` after one (the matrix of `A` on the invariant Krylov space). They are
computed by `schur` of that block (Phase 4) and read by `Schur.eigenvalues`.

* `Ritz.hessBlock` is the leading block of `h`, `Ritz.tridiagBlock` the symmetric tridiagonal
  block of `α` and `β`. The block is built once (`O(m²)` reads) by `Tensor.ofFn` with product
  indices (GAP(N11) is no concern for a single pass).
* `Arnoldi.ritzValues` is `(re, im)` of `Schur.eigenvalues (schur block cfg)` in its order in the
  entries `i < m`, and `0` from `m` on (`Ritz.pad`).
* `LanczosCoeffs.ritzValues` is the real parts of those eigenvalues, sorted ascending in the
  entries `i < m` (`Ritz.sortAsc`), and `0` from `m` on.

The ascending sort is `SVD.perm` of the **negated** values, not a new `Ritz.order`: `SVD.order` is
the stable nonincreasing sort `a` before `b` iff `σ[b] ≤ σ[a]`, so on `σ = -x` it is the stable
nondecreasing sort of `x` (`-x[b] ≤ -x[a]` iff `x[a] ≤ x[b]`; negation is exact at `Float`). The
Spec then reuses `order_real`, `perm_real`, `orderT` and `sortPerm` of Phase 5 instead of a second
copy of the sorted-permutation lemmas.

The status of the Schur iteration is not returned (as in the base declarations); with
`cfg.tol = 0` at `Float` the iteration may run to `maxIter`, and the values are then estimates.

-- GAP(N18): inherited from `schur`: with the default `cfg.tol = 0` only exact zeros deflate, so
the Ritz values of a generic block are estimates unless `cfg.tol` is given (e.g. `2.22e-16`).
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Ritz

/-- The size `m = min (steps + 1) k` of the Ritz block: `k` without a breakdown (`steps = k`),
`steps + 1` after one. -/
def size (steps k : ℕ) : ℕ := min (steps + 1) k

/-- `Ritz.size steps k ≤ k`, so that the block is a leading block of `H̄ₖ` and `Tₖ`. -/
theorem size_le (steps k : ℕ) : size steps k ≤ k := Nat.min_le_right _ _

/-- The leading `m × m` block (`m ≤ k`) of the `(k + 1) × k` Hessenberg matrix `h`: entry
`(i, j)` is `h[i, j]`. -/
def hessBlock (k m : ℕ) (hm : m ≤ k) (h : R^[k + 1, k]) : R^[m, m] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun ij : Fin m × Fin m =>
    h.get (⟨ij.1.1, by omega⟩, ⟨ij.2.1, by omega⟩)

/-- The leading `m × m` block (`m ≤ k`) of the symmetric tridiagonal `Tₖ`: `α` on the diagonal,
`β` on both off-diagonals (`T[i, i + 1] = T[i + 1, i] = βᵢ`), zero elsewhere. -/
def tridiagBlock (k m : ℕ) (hm : m ≤ k) (alpha beta : R^[k]) : R^[m, m] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun ij : Fin m × Fin m =>
    if ij.1.1 = ij.2.1 then alpha.get ⟨ij.1.1, by omega⟩
    else if ij.1.1 + 1 = ij.2.1 then beta.get ⟨ij.1.1, by omega⟩
    else if ij.2.1 + 1 = ij.1.1 then beta.get ⟨ij.2.1, by omega⟩
    else 0

/-- `x` of length `m` extended by zeros (or cut) to length `k`; used with `m ≤ k`. -/
def pad (k m : ℕ) (x : R^[m]) : R^[k] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin k => if h : i.1 < m then x.get ⟨i.1, h⟩ else 0

/-- `x` sorted ascending (stably): entry `i` is `x[π i]`, `π = SVD.perm m (-x)` (see the module
docstring). -/
def sortAsc (m : ℕ) (x : R^[m]) : R^[m] :=
  letI : Inhabited R := ⟨0⟩
  let p : R^[m] := -x
  Tensor.ofFn fun i : Fin m => x.get (SVD.perm m p i)

end Ritz

namespace Arnoldi

variable {X : Type}

/-- The Ritz block of a real `a` (`K = R`): the leading `m × m` block of `a.h`, `m = Ritz.size a.steps k`
(`Ritz.hessBlock`); entry `(i, j)` is `a.h[i, j]`. After a breakdown it is the matrix of `A` on the
invariant Krylov space. -/
def ritzBlock {k : ℕ} (a : Arnoldi R X k) : R^[Ritz.size a.steps k, Ritz.size a.steps k] :=
  Ritz.hessBlock k (Ritz.size a.steps k) (Ritz.size_le a.steps k) a.h

/-- The Ritz values of a real `a` (`K = R`; `schur` is the real Schur form): `(re, im)` of `Schur.eigenvalues (schur a.ritzBlock cfg)` in its order
(conjugate pairs adjacent) in the entries `i < m`, `m = Ritz.size a.steps k`, and `0` from `m`
on. -/
def ritzValues {k : ℕ} (a : Arnoldi R X k)
    (cfg : SciLeanReborn.LinearAlgebra.Config R := {}) : R^[k] × R^[k] :=
  let m := Ritz.size a.steps k
  let ev : R^[m] × R^[m] := Schur.eigenvalues (schur (ritzBlock a) cfg)
  (Ritz.pad k m ev.1, Ritz.pad k m ev.2)

end Arnoldi

namespace LanczosCoeffs

/-- The Ritz block of `c`: the leading `m × m` block of the symmetric tridiagonal `Tₖ`,
`m = Ritz.size c.steps k` (`Ritz.tridiagBlock`), with `α₀, …, α_{m-1}` on the diagonal and
`β₀, …, β_{m-2}` on the sub- and superdiagonal. -/
def ritzBlock {k : ℕ} (c : LanczosCoeffs R k) : R^[Ritz.size c.steps k, Ritz.size c.steps k] :=
  Ritz.tridiagBlock k (Ritz.size c.steps k) (Ritz.size_le c.steps k) c.alpha c.beta

/-- The Ritz values of `c`: the real parts of `Schur.eigenvalues (schur c.ritzBlock cfg)`, sorted
ascending (`Ritz.sortAsc`, stable) in the entries `i < m`, `m = Ritz.size c.steps k`, and `0` from
`m` on. The imaginary parts are dropped: the block is symmetric, so they vanish at `ℝ`. -/
def ritzValues {k : ℕ} (c : LanczosCoeffs R k)
    (cfg : SciLeanReborn.LinearAlgebra.Config R := {}) : R^[k] :=
  let m := Ritz.size c.steps k
  let ev : R^[m] × R^[m] := Schur.eigenvalues (schur (ritzBlock c) cfg)
  Ritz.pad k m (Ritz.sortAsc m ev.1)

end LanczosCoeffs

end SciLeanReborn.Impl.LinearAlgebra
