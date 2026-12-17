/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SciLean.LinearAlgebra.Internal.Theory.Schur

/-!
# Singular value decompositions

The mathematical objects behind `LinearAlgebra.SVD`: the predicate `IsSVD` for a (thin) singular
value decomposition `A = U diag σ Vᵀ` and the truncation `svdTruncate` of Eckart–Young. Mathlib
only: no NumLean, no `Impl`.

Mathlib has the singular values of a linear map (`LinearMap.singularValues`,
`Analysis/InnerProductSpace/SingularValues.lean`) but no matrix factorization `A = U Σ Vᵀ`.

The diagonal of an `IsSVD` is Mathlib's sequence of singular values
(`Theory.LinearAlgebra.SVD.sigma_eq_singularValues`): `Aᵀ A = V diag (σ²) Vᵀ`
(`transpose_mul_self_of_orthonormal`, `IsSVD.transpose_mul_self`), so the characteristic
polynomial of `T* T` for `T = toEuclideanLin A` is that of `diag (σ²)`
(`charpoly_eq_of_orthogonal_conj`), and its eigenvalues, sorted in nonincreasing order, are `σ²`.
Conversely every real matrix has such a decomposition (`exists_isSVD`), built from the orthonormal
eigenvectors of `Aᵀ A` (the spectral theorem for `T* T`).
-/

@[expose] public section

namespace SciLean.LinearAlgebra

/-- `A = U diag σ Vᵀ` is a singular value decomposition of `A : m × n`, in the thin form with `n`
columns of `U`: `V` is orthogonal, `σ` is nonnegative and nonincreasing, and the columns of `U`
that belong to a positive `σᵢ` are orthonormal. The columns of `U` with `σᵢ = 0` are not
constrained: they do not contribute to `U diag σ Vᵀ`. So a rank-deficient `A` (rank `r`, then
`σᵢ > 0` exactly for `i < r`) has an `IsSVD` with zero columns in `U`, and so does a wide `A`
(`n > m`, then at least `n - m` of the `σᵢ` are zero). -/
structure IsSVD {m n : ℕ} (A U : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- The factorization. -/
  eq : A = U * Matrix.diagonal σ * Matrix.transpose V
  /-- `V` is orthogonal. -/
  orthogonal : V ∈ Matrix.orthogonalGroup (Fin n) ℝ
  /-- The singular values are nonnegative. -/
  nonneg : ∀ i, 0 ≤ σ i
  /-- The singular values are nonincreasing. -/
  antitone : Antitone σ
  /-- The columns of `U` with a positive singular value are orthonormal. -/
  orthonormal : ∀ i j, 0 < σ i → 0 < σ j → (Matrix.transpose U * U) i j = (1 : Matrix _ _ ℝ) i j

/-- The truncation `∑_{i < k} σᵢ uᵢ vᵢᵀ = U diag (σ₀, …, σₖ₋₁, 0, …) Vᵀ` of the decomposition
`U diag σ Vᵀ` to its first `k` terms: for an `IsSVD`, the best approximation of rank at most `k`
(Eckart–Young). For `k ≥ n` it is `U diag σ Vᵀ`. -/
noncomputable def svdTruncate {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  U * Matrix.diagonal (fun i : Fin n => if (i : ℕ) < k then σ i else 0) * Matrix.transpose V

end SciLean.LinearAlgebra

namespace SciLean.Theory.LinearAlgebra.SVD

open Matrix SciLean.LinearAlgebra

variable {m n : ℕ}

/-- `Aᵀ A = V diag (τ²) Vᵀ` for `A = U diag τ Vᵀ` with `τ ≥ 0`, when the columns of `U` with
`τᵢ > 0` are orthonormal: the columns with `τᵢ = 0` are multiplied by `0`. `V` is arbitrary.
Proof: routine (`Aᵀ A = V (diag τ Uᵀ U diag τ) Vᵀ`, and `diag τ Uᵀ U diag τ = diag (τ²)` entry by
entry). -/
theorem transpose_mul_self_of_orthonormal {U : Matrix (Fin m) (Fin n) ℝ} {τ : Fin n → ℝ}
    (V : Matrix (Fin n) (Fin n) ℝ) (hτ : ∀ i, 0 ≤ τ i)
    (hU : ∀ i j, 0 < τ i → 0 < τ j → (Uᵀ * U) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    (U * diagonal τ * Vᵀ)ᵀ * (U * diagonal τ * Vᵀ) = V * diagonal (fun i => τ i ^ 2) * Vᵀ := by
  have hD : diagonal τ * (Uᵀ * U) * diagonal τ = diagonal (fun i => τ i ^ 2) := by
    ext i j
    rw [mul_diagonal, diagonal_mul, diagonal_apply]
    rcases (hτ i).eq_or_lt with hi | hi
    · rw [← hi]; split_ifs with h <;> simp [h]
    · rcases (hτ j).eq_or_lt with hj | hj
      · rw [← hj]; split_ifs with h <;> simp [h, ← hj]
      · rw [hU i j hi hj, Matrix.one_apply]
        split_ifs with h
        · subst h; ring
        · simp
  calc (U * diagonal τ * Vᵀ)ᵀ * (U * diagonal τ * Vᵀ)
      = V * (diagonal τ * (Uᵀ * U) * diagonal τ) * Vᵀ := by
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    _ = V * diagonal (fun i => τ i ^ 2) * Vᵀ := by rw [hD]

/-- For an `IsSVD`, `Aᵀ A = V diag (σ²) Vᵀ`.
Proof: routine (`transpose_mul_self_of_orthonormal` with `h.nonneg`, `h.orthonormal`). -/
theorem IsSVD.transpose_mul_self {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) :
    Aᵀ * A = V * diagonal (fun i => σ i ^ 2) * Vᵀ := by
  rw [h.eq]
  exact transpose_mul_self_of_orthonormal V h.nonneg h.orthonormal

/-- For `T = toEuclideanLin A`, `T* T` is `toEuclideanLin (Aᵀ A)`.
Proof: routine (`Matrix.toEuclideanLin_conjTranspose_eq_adjoint`, `Matrix.toLpLin_mul`). -/
theorem adjoint_comp_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) :
    (toEuclideanLin A).adjoint ∘ₗ toEuclideanLin A = toEuclideanLin (Aᵀ * A) := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.toLpLin_mul_same 2 Aᵀ A).symm

/-- The characteristic polynomial of `toEuclideanLin M` is that of `M`.
Proof: routine (`toEuclideanLin_eq_toLin_orthonormal`, `Matrix.charpoly_toLin`). -/
theorem charpoly_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) :
    (toEuclideanLin M).charpoly = M.charpoly := by
  rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]

/-- The diagonal of an `IsSVD` is the sequence of singular values of `A` as a linear map between
Euclidean spaces (Mathlib's `LinearMap.singularValues`).
Proof: routine (with `T = toEuclideanLin A`: `T* T = toEuclideanLin (Aᵀ A)` and
`Aᵀ A = V diag (σ²) Vᵀ`, so `T* T` has the characteristic polynomial of `diag (σ²)`
(`charpoly_eq_of_orthogonal_conj`); its eigenvalues are the sorted roots
(`LinearMap.IsSymmetric.sort_roots_charpoly_eq_eigenvalues`), and `σ²` is already sorted since `σ`
is antitone and nonnegative; then `LinearMap.singularValues_fin` and `Real.sqrt_sq`). -/
theorem sigma_eq_singularValues {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (i : Fin n) :
    σ i = (Matrix.toEuclideanLin A).singularValues i := by
  set T := toEuclideanLin A
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hT := T.isSymmetric_adjoint_comp_self
  have hchar : (T.adjoint ∘ₗ T).charpoly = (diagonal (fun i => σ i ^ 2)).charpoly := by
    rw [adjoint_comp_toEuclideanLin, charpoly_toEuclideanLin]
    exact Theory.LinearAlgebra.Schur.charpoly_eq_of_orthogonal_conj h.orthogonal (IsSVD.transpose_mul_self h)
  have hsorted : List.ofFn (hT.eigenvalues hn) = List.ofFn (fun i => σ i ^ 2) := by
    rw [← hT.sort_roots_charpoly_eq_eigenvalues hn, hchar, Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun a _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, RCLike.re_to_real,
      Fin.univ_val_map, Multiset.map_coe, Multiset.coe_sort, List.map_ofFn]
    apply List.mergeSort_of_pairwise
    refine List.pairwise_ofFn.mpr fun a b hab => ?_
    simp only [ge_iff_le, decide_eq_true_eq]
    exact pow_le_pow_left₀ (h.nonneg b) (h.antitone hab.le) 2
  have he := congrFun (List.ofFn_injective hsorted) i
  rw [T.singularValues_fin hn i]
  rw [he, Real.sqrt_sq (h.nonneg i)]

/-- **Existence of the SVD**: every real `m × n` matrix has an `IsSVD` whose diagonal is the
sequence of its singular values (Mathlib's `LinearMap.singularValues` of `toEuclideanLin A`).
Proof: routine (the spectral theorem for `T* T`, `T = toEuclideanLin A`: `V` has the orthonormal
eigenvectors `vᵢ` of `Aᵀ A` as columns, so `Vᵀ V = 1` and `Aᵀ A V = V diag λ`; with `W = A V`,
`Wᵀ W = diag λ` and `σᵢ = √λᵢ` (`LinearMap.singularValues_fin`); `uᵢ = wᵢ / σᵢ` for `σᵢ ≠ 0`
and `0` otherwise, where `wᵢ = 0` since `‖wᵢ‖² = λᵢ = 0`; so `U diag σ = W` and
`A = W Vᵀ = U diag σ Vᵀ`; antitone by `LinearMap.singularValues_antitone`). -/
theorem exists_isSVD (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ U V, IsSVD A U (fun i => (Matrix.toEuclideanLin A).singularValues i) V := by
  set T := toEuclideanLin A
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis hn
  set lam : Fin n → ℝ := hT.eigenvalues hn
  set σ : Fin n → ℝ := fun i => T.singularValues i with hσdef
  have hσ2 : ∀ i, σ i ^ 2 = lam i := fun i => T.sq_singularValues_fin hn i
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => T.singularValues_nonneg i
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => b j r
  -- the columns of `V` are orthonormal
  have hVV : Vᵀ * V = 1 := by
    ext i j
    have := orthonormal_iff_ite.mp b.orthonormal i j
    simp only [PiLp.inner_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    simp [V, mul_comm]
  have hVV' : V * Vᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hVV
  -- the columns of `V` are eigenvectors of `Aᵀ A`
  have hev : ∀ j r, ((Aᵀ * A) *ᵥ (fun k => b j k)) r = lam j * b j r := by
    intro j r
    have key : ∀ x, (T.adjoint ∘ₗ T) x = toEuclideanLin (Aᵀ * A) x := fun x => by
      rw [adjoint_comp_toEuclideanLin]
    have := hT.apply_eigenvectorBasis hn j
    rw [key] at this
    have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x r) this
    simpa [Matrix.toLpLin_apply] using this
  have hAV : Aᵀ * A * V = V * diagonal lam := by
    ext r j
    rw [mul_diagonal, show V r j * lam j = lam j * b j r from mul_comm _ _, ← hev j r]
    simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set W := A * V with hW
  have hWW : Wᵀ * W = diagonal lam := by
    rw [hW, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hAV, ← Matrix.mul_assoc, hVV,
      Matrix.one_mul]
  have hgram : ∀ i j, ∑ r, W r i * W r j = if i = j then lam i else 0 := by
    intro i j
    have := congrFun (congrFun hWW i) j
    rw [Matrix.mul_apply, diagonal_apply] at this
    simpa using this
  -- a column with `σᵢ = 0` is zero
  have hzero : ∀ i, σ i = 0 → ∀ r, W r i = 0 := by
    intro i hi r
    have h1 : ∑ r, W r i * W r i = 0 := by rw [hgram, ite_eq_left rfl, ← hσ2, hi]; ring
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_self_nonneg (W r i))).mp h1 r
        (Finset.mem_univ _))
  let U : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r i => if σ i = 0 then 0 else W r i / σ i
  have hUσ : U * diagonal σ = W := by
    ext r i
    rw [mul_diagonal]
    simp only [U, Matrix.of_apply]
    split_ifs with h
    · rw [zero_mul, hzero i h r]
    · exact div_mul_cancel₀ _ h
  refine ⟨U, V, ⟨?_, ?_, hσ0, ?_, ?_⟩⟩
  · rw [hUσ, hW, Matrix.mul_assoc, hVV', Matrix.mul_one]
  · rw [Matrix.mem_orthogonalGroup_iff']
    exact hVV
  · intro a c hac
    exact T.singularValues_antitone (Fin.val_le_of_le hac)
  · intro i j hi hj
    have hi' : σ i ≠ 0 := hi.ne'
    have hj' : σ j ≠ 0 := hj.ne'
    have e : (Uᵀ * U) i j = (∑ r, W r i * W r j) / (σ i * σ j) := by
      rw [Matrix.mul_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [U, Matrix.transpose_apply, Matrix.of_apply, hi', hj', ↓reduceIte]
      rw [div_mul_div_comm]
    rw [e, hgram, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [← hσ2, sq]
      exact div_self (mul_ne_zero hi' hi')
    · exact zero_div _

/-! ### The truncation -/

/-- The entry `(i, j)` of the truncation is `∑ₗ [l < k] σₗ Uᵢₗ Vⱼₗ`.
Proof: routine (`Matrix.mul_apply`, `Matrix.mul_diagonal`). -/
theorem svdTruncate_apply (U : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i : Fin m) (j : Fin n) :
    svdTruncate U σ V k i j =
      ∑ l : Fin n, (if (l : ℕ) < k then σ l else 0) * U i l * V j l := by
  unfold svdTruncate
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- The truncation to `k` terms has rank at most `k`: its diagonal factor has at most `k` nonzero
entries.
Proof: routine (`Matrix.rank_mul_le_left`, `Matrix.rank_mul_le_right`, `Matrix.rank_diagonal`; the
nonzero entries are indexed by `l < k`, an injection into `Fin k`). -/
theorem rank_svdTruncate_le (U : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : (svdTruncate U σ V k).rank ≤ k := by
  unfold svdTruncate
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.rank_diagonal]
  have hlt : ∀ i : Fin n, (if (i : ℕ) < k then σ i else 0) ≠ 0 → (i : ℕ) < k := by
    intro i hi
    by_contra h
    exact hi (by simp [h])
  let f : {i : Fin n // (if (i : ℕ) < k then σ i else 0) ≠ 0} → Fin k :=
    fun x => ⟨x.1.1, hlt x.1 x.2⟩
  have hf : Function.Injective f := fun x y hxy => by
    apply Subtype.ext
    apply Fin.ext
    simpa [f] using congrArg Fin.val hxy
  simpa using Fintype.card_le_of_injective f hf

end SciLean.Theory.LinearAlgebra.SVD
