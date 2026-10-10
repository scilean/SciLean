module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import SciLeanReborn.LinearAlgebra.Theory.Schur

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
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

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

end SciLeanReborn.LinearAlgebra

namespace SciLeanReborn.Theory.LinearAlgebra.SVD

open Matrix SciLeanReborn.LinearAlgebra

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
      · rw [hU i j hi hj, one_apply]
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

end SciLeanReborn.Theory.LinearAlgebra.SVD
