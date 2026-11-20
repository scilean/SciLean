module

public import SciLean.LinearAlgebra.Eigen
public import SciLean.LinearAlgebra.Internal.Spec.Hessenberg
public import SciLean.LinearAlgebra.Internal.Spec.Schur
public import SciLean.LinearAlgebra.Internal.Spec.SVD
public import SciLean.LinearAlgebra.Internal.Theory.Hessenberg
public import SciLean.LinearAlgebra.Internal.Theory.Schur
public import SciLean.LinearAlgebra.Internal.Theory.SVD
public import SciLean.LinearAlgebra.Internal.Theory.Francis
public import SciLean.LinearAlgebra.Internal.Theory.QRAlgorithm
public import SciLean.LinearAlgebra.Internal.Theory.Jacobi
public import SciLean.LinearAlgebra.Internal.Theory.JacobiFinish
public import SciLean.LinearAlgebra.Internal.Theory.EckartYoung
public import SciLean.LinearAlgebra.Internal.Theory.MinNorm
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Linear algebra: guarantees of the eigenvalue and singular value functions

What the functions of `SciLean.LinearAlgebra.Eigen` are proved to do.

* **Hessenberg and Schur:** `hessenberg_spec`, `schur_spec`, `schur_spec_exact`,
  `schur_eigenvalues`.
* **SVD:** `svd_spec`, `svd_sigma_eq_singularValues`, `SVD.truncate_spec`, `SVD.truncate_isMin`.
* **Minimum-norm least squares:** `lstsqMinNorm_spec`.
* **Pure mathematics on Mathlib matrices:** `schur_theorem`, `schur_theorem_real`, `eckart_young`,
  `IsSVD.sigma_eq_singularValues`.

All statements are at `R := ℝ`, in exact arithmetic. The tests of these methods have a floor at
machine precision at `Float`, so the guarantees do not carry over exactly.

A matrix is read as `Tensor.matrixEquiv (K := ℝ) A`, a Mathlib `Matrix I J ℝ`, and a vector as
`Tensor.linearEquivFun (K := ℝ) x`. The notions that depend on an order of the indices
(`SciLean.LinearAlgebra.IsUpperHessenberg`, `SciLean.LinearAlgebra.IsQuasiUpperTriangular`,
`SciLean.LinearAlgebra.IsSVD`, `SciLean.LinearAlgebra.svdTruncate`) are defined over `Fin`, so they
read `(Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin`.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ### Schur's theorem, Hessenberg reduction and the real Schur form

The computed form is exact only without inexact deflation: `schur_spec` bounds the difference for
every status, and `schur_spec_exact` gives $A = Q T Q^T$ when `cfg.tol ≤ 0`. -/

/-- Schur's theorem: every complex square matrix is unitarily similar to an upper triangular matrix,
$A = U T Uᴴ$. Not proved yet. -/
-- Proof: hard (not in Mathlib for matrices: induction on `n`, with a unit eigenvector from
-- `Module.End.exists_eigenvalue` extended to an orthonormal basis
-- (`Orthonormal.exists_orthonormalBasis_extension`) and the theorem for the compression to its
-- orthogonal complement; the reindexing between `Fin (n + 1)` and `Fin 1 ⊕ Fin n` is the work).
theorem schur_theorem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ T : Matrix (Fin n) (Fin n) ℂ,
      T.IsUpperTriangular ∧ A = U * T * star U :=
  Theory.LinearAlgebra.Schur.schur_theorem A

/-- Schur's theorem in real form: every real square matrix is orthogonally similar to a
quasi-upper-triangular matrix (`SciLean.LinearAlgebra.IsQuasiUpperTriangular`), $A = Q T Q^T$. Not
proved yet. -/
-- Proof: hard (induction on `n` as `schur_theorem`, splitting off a real invariant subspace of
-- dimension `1` (a real eigenvalue and eigenvector) or `2` (for a nonreal eigenvalue with
-- eigenvector `u + i v`, the span of `u` and `v`), so that the diagonal blocks are `1 × 1` or `2 ×
-- 2`; it does not follow from `schur_theorem` directly, since `U` is complex).
theorem schur_theorem_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ T : Matrix (Fin n) (Fin n) ℝ,
      IsQuasiUpperTriangular T ∧ A = Q * T * Matrix.transpose Q :=
  Theory.LinearAlgebra.Schur.schur_theorem_real A

/-- `SciLean.LinearAlgebra.hessenberg` is correct: $Q$ is orthogonal, $H$ is upper Hessenberg and
$A = Q H Q^T$. -/
-- Proof: the column loop is the recurrence `Theory.LinearAlgebra.Hessenberg.hessLoop`, whose
-- invariant gives `A = Q H Qᵀ` with `Q = P₀ ⋯ Pₙ₋₃` orthogonal (each `Pⱼ` symmetric, `Pⱼ Pⱼ = 1`,
-- `houseTau_orth`) and the zeros of the finished columns kept, since `Pⱼ` fixes `e_c` for `c ≤ j`
-- and acts on rows `> j` only; `hessLoop_final`.
theorem hessenberg_spec [Fintype I] [DecidableEq I] (A : ℝ^[I, I]) :
    Tensor.matrixEquiv (K := ℝ) (hessenberg A).q ∈ Matrix.orthogonalGroup I ℝ ∧
      IsUpperHessenberg ((Tensor.matrixEquiv (K := ℝ) (hessenberg A).h).submatrix fromFin fromFin) ∧
      Tensor.matrixEquiv (K := ℝ) A =
        Tensor.matrixEquiv (K := ℝ) (hessenberg A).q * Tensor.matrixEquiv (K := ℝ) (hessenberg A).h
          *
          Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (hessenberg A).q) := by
  obtain ⟨hq, hh, heq⟩ := Spec.LinearAlgebra.hessenberg_spec A
  exact ⟨(Spec.LinearAlgebra.mem_orthogonalGroup_submatrix_iff _).1 hq, hh,
    Spec.LinearAlgebra.submatrix_fromFin_inj.1
      (heq.trans (Spec.LinearAlgebra.submatrix_fromFin_mul_mul_transpose _ _ _).symm)⟩

/-- What `SciLean.LinearAlgebra.schur` computes, for every status: $Q$ is orthogonal, $T$ is upper
Hessenberg, and $E = Q^T A Q - T$ is small, $‖E‖_F^2 ≤ 2 n^2 tol^2 ‖A‖_F^2$. So $T$ is exactly the
Schur
form of the nearby matrix $A - Q E Q^T$. With `.converged`, $T$ is quasi-upper-triangular.

$E$ is not limited to the entries that were set to zero, since later steps spread it over the block
below the diagonal; only its norm is bounded. -/
-- Proof: the iteration is the recurrence `Theory.LinearAlgebra.Schur.schurT`, whose invariants
-- give: every step is an orthogonal similarity, which keeps `‖·‖_F`; a deflation of an entry `ε`
-- adds `ε` to `E` and removes it from `T`, so `‖T‖_F² + ∑ ε² = ‖A‖_F²`, and the deflation test
-- gives `|ε| ≤ tol (|tᵢᵢ| + |tᵢ₊₁ᵢ₊₁|) ≤ √2 tol ‖A‖_F`; a subdiagonal position deflates a nonzero
-- entry at most once, so `‖E‖_F ≤ ∑ |ε| ≤ (n - 1) √2 tol ‖A‖_F`. On `converged` every block is
-- finished and the `2 × 2` blocks are separated by zero subdiagonal entries.
theorem schur_spec [Fintype I] [DecidableEq I] (A : ℝ^[I, I]) (cfg : Config ℝ) (s : Schur ℝ I)
    (hs : schur A cfg = s) :
    Tensor.matrixEquiv (K := ℝ) s.q ∈ Matrix.orthogonalGroup I ℝ ∧
      IsUpperHessenberg ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin) ∧
      (∑ i, ∑ j, (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.q) *
            Tensor.matrixEquiv (K := ℝ) A * Tensor.matrixEquiv (K := ℝ) s.q -
          Tensor.matrixEquiv (K := ℝ) s.t) i j ^ 2 ≤
        2 * (nI : ℝ) ^ 2 * cfg.tol ^ 2 * ∑ i, ∑ j, Tensor.matrixEquiv (K := ℝ) A i j ^ 2) ∧
      (s.status = .converged →
          IsQuasiUpperTriangular ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin)) :=
            by
  obtain ⟨hq, hh, hE, ht⟩ := Spec.LinearAlgebra.schur_spec A cfg s hs
  refine ⟨(Spec.LinearAlgebra.mem_orthogonalGroup_submatrix_iff _).1 hq, hh, ?_, ht⟩
  have hsum : ∀ M : Matrix I I ℝ,
      ∑ i, ∑ j, M.submatrix fromFin fromFin i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := fun M => by
    simp only [Matrix.submatrix_apply]
    rw [IndexType.sum_fromFin fun i : I => ∑ j : Fin nI, M i (fromFin j) ^ 2]
    exact Finset.sum_congr rfl fun i _ => IndexType.sum_fromFin fun j : I => M i j ^ 2
  rw [← hsum (Tensor.matrixEquiv (K := ℝ) A), ← hsum (_ - _)]
  rw [Spec.LinearAlgebra.submatrix_fromFin_transpose_mul_mul_sub]
  exact hE

/-- With `cfg.tol ≤ 0`, such as the default, `SciLean.LinearAlgebra.schur` is an exact orthogonal
similarity for every status: $A = Q T Q^T$. With `cfg.tol > 0` this is false in general; see
`schur_spec`. -/
-- Proof: with `cfg.tol ≤ 0` only exact zeros deflate, so `E = 0` in the invariant of `schur_spec`;
-- then `Q` orthogonal gives `A = Q T Qᵀ`.
theorem schur_spec_exact [Fintype I] (A : ℝ^[I, I]) (cfg : Config ℝ) (s : Schur ℝ I) (hs : schur A cfg = s)
    (htol : cfg.tol ≤ 0) :
    Tensor.matrixEquiv (K := ℝ) A =
      Tensor.matrixEquiv (K := ℝ) s.q * Tensor.matrixEquiv (K := ℝ) s.t *
        Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.q) :=
  Spec.LinearAlgebra.submatrix_fromFin_inj.1 ((Spec.LinearAlgebra.schur_spec_exact A cfg s hs
    htol).trans
    (Spec.LinearAlgebra.submatrix_fromFin_mul_mul_transpose _ _ _).symm)

/-- `SciLean.LinearAlgebra.Schur.eigenvalues` returns exactly the eigenvalues of the matrix, with
multiplicity, when `cfg.tol ≤ 0` and the status is `.converged`: their product form is the
characteristic polynomial. With `cfg.tol > 0` they are the eigenvalues of the nearby matrix of
`schur_spec` instead. -/
-- Proof: `A = Q T Qᵀ` by `schur_spec_exact` with `Q` orthogonal, so `A` and `T` have the same
-- characteristic polynomial; `T` is block triangular, so it is the product over the diagonal blocks
-- by `Matrix.BlockTriangular.charpoly`; a `2 × 2` block `[[a, b], [c, d]]` has `X² - (a + d) X + (a
-- d - b c) = (X - λ) (X - λ̄)` over `ℂ` with `λ` read as in `Schur.eigenvalues`,
-- `Theory.LinearAlgebra.Schur.charpoly_map_eq_prod_blockEigs`.
theorem schur_eigenvalues [Fintype I] [DecidableEq I] (A : ℝ^[I, I]) (cfg : Config ℝ) (s : Schur ℝ I)
    (hs : schur A cfg = s) (htol : cfg.tol ≤ 0) (hc : s.status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) A).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : I, (Polynomial.X -
          Polynomial.C (⟨Tensor.linearEquivFun (K := ℝ) s.eigenvalues.1 i,
        Tensor.linearEquivFun (K := ℝ) s.eigenvalues.2 i⟩ : ℂ)) := by
  have h := Spec.LinearAlgebra.schur_eigenvalues A cfg s hs htol hc
  have hc' := Matrix.charpoly_reindex (IndexType.equivFin (I := I)) (Tensor.matrixEquiv (K := ℝ) A)
  rw [Matrix.reindex_apply] at hc'
  rw [← hc']
  refine Eq.trans (by rfl) (h.trans ?_)
  exact Fintype.prod_equiv (IndexType.equivFin (I := I)).symm _ _ fun _ => rfl

/-! ### Singular value decomposition, Eckart–Young and minimum-norm least squares

`SciLean.LinearAlgebra.IsSVD A U σ V` says that $A = U \mathrm{diag}(σ) V^T$ is a thin SVD, in which
only the columns of $U$ with $σ_i > 0$ are constrained, so that it covers rank-deficient and wide
matrices.

One-sided Jacobi keeps $A = U Σ V^T$ exactly, for every status and every `cfg.tol`. The tolerance
relaxes only the orthogonality of $U$, so an exact `IsSVD`, and all that follows from it, is claimed
only for `cfg.tol ≤ 0` and `.converged`. -/

/-- What `SciLean.LinearAlgebra.svd` computes.

For every status: $V$ is orthogonal, $A = U Σ V^T$, the singular values are nonnegative and
nonincreasing, a column of $U$ is zero when its singular value is zero and a unit vector when it is
positive.

With `.converged`, the columns of $U$ are orthogonal up to `cfg.tol`. With `.converged` and `cfg.tol
≤ 0`, it is an exact `SciLean.LinearAlgebra.IsSVD`: for a matrix of rank $r$, exactly the first $r$
singular values are positive, those columns of $U$ are orthonormal and the others are zero. No
assumption on the shape is needed. -/
-- Proof: the iteration is the recurrence `svdT` (`Spec.LinearAlgebra.matrixEquiv_svd`); loop
-- invariant of the sweeps: `W = A V` and `V` orthogonal, since every rotation is orthogonal and
-- applied to both; the final permutation keeps it; `σⱼ uⱼ = wⱼ` in both cases of `uⱼ`; on
-- `converged` every pair passes the stopping test at the final `W`, and `uᵢᵀ uⱼ = wᵢᵀ wⱼ / (σᵢ
-- σⱼ)`, `Theory.LinearAlgebra.SVD.svdT_spec`.
theorem svd_spec [Fintype I] [Fintype J] [DecidableEq J] (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SVD ℝ I J)
    (hs : svd A cfg = s) :
    Tensor.matrixEquiv (K := ℝ) s.v ∈ Matrix.orthogonalGroup J ℝ ∧
      Tensor.matrixEquiv (K := ℝ) A =
        Tensor.matrixEquiv (K := ℝ) s.u * Matrix.diagonal (Tensor.linearEquivFun (K := ℝ) s.sigma) *
          Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.v) ∧
      (∀ j, 0 ≤ Tensor.linearEquivFun (K := ℝ) s.sigma j) ∧
      Antitone (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin) ∧
      (∀ j, Tensor.linearEquivFun (K := ℝ) s.sigma j = 0 →
        ∀ i, Tensor.matrixEquiv (K := ℝ) s.u i j = 0) ∧
      (∀ j, 0 < Tensor.linearEquivFun (K := ℝ) s.sigma j →
        (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) * Tensor.matrixEquiv (K := ℝ) s.u)
          j j = 1) ∧
      (s.status = .converged → ∀ i j, i ≠ j →
        |(Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) * Tensor.matrixEquiv (K := ℝ) s.u)
          i j| ≤ max cfg.tol 0) ∧
      (s.status = .converged → cfg.tol ≤ 0 →
        IsSVD ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin)
            ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
          (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin)
            ((Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin)) := by
  obtain ⟨hv, hA, h0, hanti, hz, hu, hoff, hsvd⟩ := Spec.LinearAlgebra.svd_spec A cfg s hs
  have hdiag : Matrix.diagonal (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin) =
      (Matrix.diagonal (Tensor.linearEquivFun (K := ℝ) s.sigma)).submatrix fromFin fromFin := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have : (fromFin i : J) ≠ fromFin j := fun h => hij ((IndexType.equivFin (I :=
      J)).symm.injective h)
      simp [hij, this]
  have huu : ∀ i j : J, (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) *
      Tensor.matrixEquiv (K := ℝ) s.u) i j = (Matrix.transpose
        ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin) *
        (Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin) (toFin i) (toFin j) := by
    intro i j
    rw [Matrix.transpose_submatrix, ← Spec.LinearAlgebra.submatrix_fromFin_mul]
    simp
  refine ⟨(Spec.LinearAlgebra.mem_orthogonalGroup_submatrix_iff _).1 hv, ?_,
    fun j => by simpa using h0 (toFin j), hanti,
    fun j hj i => by simpa using hz (toFin j) (by simpa using hj) (toFin i),
    fun j hj => by rw [huu]; exact hu (toFin j) (by simpa using hj),
    fun hc i j hij => by
      rw [huu]
      exact hoff hc (toFin i) (toFin j) fun h => hij ((IndexType.equivFin (I := J)).injective h),
    hsvd⟩
  refine Spec.LinearAlgebra.submatrix_fromFin_inj.1 (hA.trans ?_)
  rw [Spec.LinearAlgebra.submatrix_fromFin_mul_mul_transpose, hdiag]

/-- The diagonal of a `SciLean.LinearAlgebra.IsSVD` is unique: it is the sequence of singular values
of the matrix, as Mathlib's `LinearMap.singularValues` defines them. -/
-- Proof: `Aᵀ A = V diag (σ²) Vᵀ` by `IsSVD.orthonormal`, since the columns of `U` with `σᵢ = 0` are
-- multiplied by `0`; so `σᵢ²` are the eigenvalues of `Aᵀ A` with multiplicity, sorted as in
-- `LinearMap.sq_singularValues_fin`.
theorem IsSVD.sigma_eq_singularValues {m n : ℕ} {A U : Matrix (Fin m) (Fin n) ℝ}
    {σ : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (i : Fin n) :
    σ i = (Matrix.toEuclideanLin A).singularValues i :=
  Theory.LinearAlgebra.SVD.sigma_eq_singularValues h i

/-- With `.converged` and `cfg.tol ≤ 0`, the values computed by `SciLean.LinearAlgebra.svd` are the
singular values of the matrix. -/
theorem svd_sigma_eq_singularValues (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SVD ℝ I J)
    (hs : svd A cfg = s) (hc : s.status = .converged) (htol : cfg.tol ≤ 0) (i : Fin nJ) :
    Tensor.linearEquivFun (K := ℝ) s.sigma (fromFin i) =
      (Matrix.toEuclideanLin
          ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin)).singularValues i :=
  Spec.LinearAlgebra.svd_sigma_eq_singularValues A cfg s hs hc htol i

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young**: for a singular value decomposition, the truncation to `k` terms
(`SciLean.LinearAlgebra.svdTruncate`) is a best approximation among the matrices of rank at most
`k`, in the spectral norm. This is pure mathematics on Mathlib matrices. -/
-- Proof: `‖A - Aₖ‖₂ ≤ σₖ` (or `0` for `k ≥ n`), since `A - Aₖ = ∑_{i ≥ k} σᵢ uᵢ vᵢᵀ` with
-- orthonormal `uᵢ`, `vᵢ` for `σᵢ > 0`; for `rank B ≤ k`, `B` restricted to the span of `v₀, …, vₖ`
-- has a nonzero kernel vector `x`, by `LinearMap.finrank_range_add_finrank_ker`, and `‖(A - B) x‖ =
-- ‖A x‖ ≥ σₖ ‖x‖`.
theorem eckart_young {m n : ℕ} {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (k : ℕ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : B.rank ≤ k) : ‖A - svdTruncate U σ V k‖ ≤ ‖A - B‖ :=
  Theory.LinearAlgebra.SVD.eckart_young h k B hB

/-- `SciLean.LinearAlgebra.SVD.truncate` computes the truncation `SciLean.LinearAlgebra.svdTruncate`
of the factors, so its result has rank at most `k`. This holds for every `s : SVD ℝ I J`. -/
-- Proof: the flat loops are the entrywise `∑_{l < k} σₗ uᵢₗ vⱼₗ`,
-- `Theory.LinearAlgebra.SVD.svdTruncate_apply`; the rank by
-- `Theory.LinearAlgebra.SVD.rank_svdTruncate_le`, from `Matrix.rank_mul_le_left`, `_right` and a
-- diagonal with at most `k` nonzero entries.
theorem SVD.truncate_spec [Fintype J] (s : SVD ℝ I J) (k : ℕ) :
    (Tensor.matrixEquiv (K := ℝ) (SVD.truncate s k)).submatrix fromFin fromFin =
        svdTruncate ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
            (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin)
          ((Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin) k ∧
      (Tensor.matrixEquiv (K := ℝ) (SVD.truncate s k)).rank ≤ k := by
  obtain ⟨h, hr⟩ := Spec.LinearAlgebra.SVD.truncate_spec s k
  exact ⟨h, le_of_eq_of_le (Matrix.rank_submatrix _ (IndexType.equivFin (I := I)).symm
    (IndexType.equivFin (I := J)).symm).symm hr⟩

open scoped Matrix.Norms.L2Operator in
/-- Eckart–Young for computed results: with `.converged` and `cfg.tol ≤ 0`,
`SciLean.LinearAlgebra.SVD.truncate` is a best approximation of the matrix of rank at most `k`, in
the spectral norm. -/
theorem SVD.truncate_isMin (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SVD ℝ I J) (hs : svd A cfg = s)
    (hc : s.status = .converged) (htol : cfg.tol ≤ 0) (k : ℕ)
    (B : Matrix (Fin nI) (Fin nJ) ℝ) (hB : B.rank ≤ k) :
    ‖(Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin -
        (Tensor.matrixEquiv (K := ℝ) (SVD.truncate s k)).submatrix fromFin fromFin‖ ≤
      ‖(Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin - B‖ :=
  Spec.LinearAlgebra.SVD.truncate_isMin A cfg s hs hc htol k B hB

/-- With `rcond ≤ 0`, `cfg.tol ≤ 0` and `.converged`, `SciLean.LinearAlgebra.lstsqMinNorm` returns
the minimum-norm least squares solution, for any shape and rank: `x` minimizes $‖A x - b‖$, and
every other minimizer has norm at least $‖x‖$.

With `rcond > 0` this does not apply: `x` then solves the problem for the matrix without the small
singular values. -/
-- Proof: `x = V Σ⁺ Uᵀ b` is `pinvSolve` of the `IsSVD` given by `svd_spec`; then `Aᵀ (A x - b) =
-- 0`, the normal equations, so `x` is a minimizer, and `x` lies in the span of the `vᵢ` with `σᵢ >
-- 0`, the row space of `A`, so it is the minimizer of least norm:
-- `Theory.LinearAlgebra.SVD.IsSVD.pinvSolve_isMinNorm`.
theorem lstsqMinNorm_spec (A : ℝ^[I, J]) (b : ℝ^[I]) (rcond : ℝ) (cfg : Config ℝ)
    (r : Result ℝ (ℝ^[J])) (hr : lstsqMinNorm A b rcond cfg = r) (hc : r.status = .converged)
    (hrcond : rcond ≤ 0) (htol : cfg.tol ≤ 0) :
    (∀ y : ℝ^[J], ‖A *ᵥ r.x - b‖ ≤ ‖A *ᵥ y - b‖) ∧
      ∀ y : ℝ^[J], ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ r.x - b‖ → ‖r.x‖ ≤ ‖y‖ :=
  Spec.LinearAlgebra.lstsqMinNorm_spec A b rcond cfg r hr hc hrcond htol

end SciLean.LinearAlgebra
