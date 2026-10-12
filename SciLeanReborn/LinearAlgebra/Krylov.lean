module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Eigen
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Lanczos
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Ritz

/-!
# Linear algebra: Krylov

* `arnoldi`, `lanczos`, `lanczosCoeffs`, `Arnoldi.vec`, `Lanczos.vec`: matrix-free Krylov decompositions of operators `R^[I] -> R^[I]`.
* `Arnoldi.ritzValues`, `Lanczos.ritzValues`: Ritz values through `schur`.

The statements about these functions are in `SciLeanReborn.LinearAlgebra.KrylovSpec`; the bodies delegate to
`LinearAlgebra/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## Krylov subspaces: Arnoldi, Lanczos and Ritz values

The operator is a function `A : R^[I] → R^[I]` (matrix-free); at `ℝ` the theorems take a linear
map `A : ℝ^[I] →ₗ[ℝ] ℝ^[I]` applied as a function. -/

/-- The Arnoldi process with modified Gram–Schmidt (Saad, *Iterative Methods for Sparse Linear
Systems*, Alg. 6.2): `v₀ = b / ‖b‖`; for `j = 0, …, k - 1`: `w = A vⱼ`, then for `i = 0, …, j`
`hᵢⱼ = vᵢᵀ w` and `w ← w - hᵢⱼ vᵢ`, then `hⱼ₊₁ⱼ = ‖w‖`. **Breakdown test**: exact,
`hⱼ₊₁ⱼ = 0`, with no tolerance (there is no `cfg`); then `steps = j` and the process stops,
otherwise `vⱼ₊₁ = w / hⱼ₊₁ⱼ`. Without a breakdown `steps = k`. The layout of the result, also
at a breakdown, is that of `Arnoldi`; for `b = 0` the result is zero with `steps = 0`.
**No reorthogonalization**: one Gram–Schmidt pass per step (the recommendation for the review;
a second pass, "twice is enough", would be an option). `k` applications of `A`; memory
`O((k + 1) n)`, cost `O(k² n)` plus the applications. -/
-- GAP(N18): the breakdown test `hⱼ₊₁ⱼ = 0` should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A vⱼ‖`.
def arnoldi (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : Arnoldi R I k :=
  Impl.LinearAlgebra.arnoldi A b k

/-- The Lanczos three-term recurrence for a symmetric `A` (Saad, Alg. 6.15, Paige's ordering):
`v₀ = b / ‖b‖`, `v₋₁ = 0`, `β₋₁ = 0`; for `j = 0, …, k - 1`: `w = A vⱼ - βⱼ₋₁ vⱼ₋₁`,
`αⱼ = vⱼᵀ w`, `w ← w - αⱼ vⱼ`, `βⱼ = ‖w‖`. **Breakdown test**: exact, `βⱼ = 0`; then
`steps = j` and the process stops, otherwise `vⱼ₊₁ = w / βⱼ`. The layout is that of `Lanczos`
(as `Arnoldi`); for `b = 0` the result is zero with `steps = 0`. **No reorthogonalization** (the
recommendation for the review: at `Float` the basis loses orthogonality as Ritz values converge,
which later phases measure; full or selective reorthogonalization against the stored basis
would be an option of `lanczos` only). `A` is not checked to be symmetric. `k` applications of
`A`, cost `O(k n)` plus the applications, memory `O((k + 1) n)` for the basis. -/
-- GAP(N18): the breakdown test `βⱼ = 0` should be `βⱼ ≤ machinePrec · ‖A vⱼ‖`.
def lanczos (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : Lanczos R I k :=
  Impl.LinearAlgebra.lanczos A b k

/-- The storage-free Lanczos recurrence: the `α` and `β` of `lanczos A b k` (the same recurrence
and breakdown test) without the basis, keeping only `vⱼ₋₁`, `vⱼ` and `w`. Memory `O(n)` for the
recurrence and `O(k)` for the result, the form for eigenvalue estimates of large operators. -/
-- GAP(N18): the breakdown test `βⱼ = 0` should be `βⱼ ≤ machinePrec · ‖A vⱼ‖`.
def lanczosCoeffs (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : LanczosCoeffs R k :=
  Impl.LinearAlgebra.lanczosCoeffs A b k

/-- The vector `vⱼ` of `a`, row `j` of `a.basis` (zero for `j > a.steps`). -/
def Arnoldi.vec {k : ℕ} (a : Arnoldi R I k) (j : Fin (k + 1)) : R^[I] :=
  have : Inhabited R := ⟨0⟩
  a.basis.curry[j]

/-- The vector `vⱼ` of `l`, row `j` of `l.basis` (zero for `j > l.steps`). -/
def Lanczos.vec {k : ℕ} (l : Lanczos R I k) (j : Fin (k + 1)) : R^[I] :=
  have : Inhabited R := ⟨0⟩
  l.basis.curry[j]

/-- The size `m = min (a.steps + 1) k` of the Ritz block of `a`: `k` without a breakdown
(`Hₖ`), `steps + 1` after one (the invariant block). -/
def Arnoldi.ritzSize {k : ℕ} (a : Arnoldi R I k) : ℕ := min (a.steps + 1) k

/-- The Ritz block of `a`: the leading `m × m` block of `a.h`, `m = a.ritzSize`, entry
`(i, j)` is `a.h[i, j]`. It is square because `m ≤ k`; after a breakdown it is the matrix of `A`
on the invariant Krylov space. -/
def Arnoldi.ritzBlock {k : ℕ} (a : Arnoldi R I k) : R^[a.ritzSize, a.ritzSize] :=
  Impl.LinearAlgebra.Arnoldi.ritzBlock a

/-- The size `m = min (c.steps + 1) k` of the Ritz block of `c`, as for `Arnoldi.ritzSize`. -/
def LanczosCoeffs.ritzSize {k : ℕ} (c : LanczosCoeffs R k) : ℕ := min (c.steps + 1) k

/-- The Ritz block of `c`: the leading `m × m` block of the symmetric tridiagonal `Tₖ`,
`m = c.ritzSize`, with `α₀, …, α_{m-1}` on the diagonal and `β₀, …, β_{m-2}` on the sub- and
superdiagonal. -/
def LanczosCoeffs.ritzBlock {k : ℕ} (c : LanczosCoeffs R k) : R^[c.ritzSize, c.ritzSize] :=
  Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c

/-- The Ritz values of `a`: the eigenvalues of `a.ritzBlock`, the leading `m × m` block of `a.h`
with `m = a.ritzSize`, computed by `schur` of that block with `cfg` and read by
`Schur.eigenvalues` as real and imaginary parts `(re, im)`, in its order (conjugate pairs
adjacent). The entries from `m` on are `0`. The status of the Schur iteration is not returned;
on `maxIter` the values are estimates, and the theorems below that need the exact values state
the status of `schur a.ritzBlock cfg` as a hypothesis. Cost `O(m³)`. -/
def Arnoldi.ritzValues {k : ℕ} (a : Arnoldi R I k) (cfg : Config R := {}) : R^[k] × R^[k] :=
  Impl.LinearAlgebra.Arnoldi.ritzValues a cfg

/-- The Ritz values of the coefficients `c`: the eigenvalues of `c.ritzBlock`, the leading
`m × m` block of the symmetric tridiagonal `Tₖ` with `m = c.ritzSize`, which are real; computed
by `schur` of that block with `cfg` (the symmetric tridiagonal QR algorithm, LAPACK `steqr`, is
the `O(m²)` alternative), sorted in ascending order in the entries `0, …, m - 1`; the entries
from `m` on are `0`. The status of the Schur iteration is not returned, as for
`Arnoldi.ritzValues`. Cost `O(m³)`. -/
def LanczosCoeffs.ritzValues {k : ℕ} (c : LanczosCoeffs R k) (cfg : Config R := {}) : R^[k] :=
  Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg

/-- The Ritz values of `l`, those of its coefficients (`LanczosCoeffs.ritzValues`). -/
def Lanczos.ritzValues {k : ℕ} (l : Lanczos R I k) (cfg : Config R := {}) : R^[k] :=
  l.toLanczosCoeffs.ritzValues cfg

end SciLeanReborn.LinearAlgebra
