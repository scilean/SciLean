/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hessenberg and quasi-upper-triangular matrices

The shapes of the factors of `LinearAlgebra.Hessenberg` and `LinearAlgebra.Schur`. Mathlib only:
no NumLean, no `Impl`.

Mathlib has `Matrix.IsUpperTriangular` (the complex Schur form) and `Matrix.BlockTriangular`, but
no Hessenberg shape. A quasi-upper-triangular matrix is `Matrix.BlockTriangular` for the block
index that numbers its `1 × 1` and `2 × 2` diagonal blocks, so that
`Matrix.BlockTriangular.charpoly_eq` factors its characteristic polynomial over the blocks; the
predicate below is stated directly on the subdiagonal instead, since the block index depends on
the matrix.

The eigenvalues of a quasi-upper-triangular `T` (in namespace `Theory.LinearAlgebra.Schur`):
`blockEigs T` is the Theory mirror of `Impl.LinearAlgebra.Schur.eigenvalues`, as `⟨re, im⟩`. It
reads the rows greedily from the top through the skip flag `secondRow` and the `2 × 2` values
`blockVal`, with the Impl's formulas and `Real.sqrt`. `ent T i j` is the total entry reader (`0`
out of range), shared with `Theory/QRAlgorithm.lean`. `blockIdx T` (the first row of the block of
row `i`) makes `T` block triangular (`blockTriangular_blockIdx`). Each block's characteristic
polynomial over `ℂ` is the product of `X - λ` over its rows (`charpoly_block`, with `blockVal_add`
and `blockVal_mul` for `2 × 2` blocks of either sign of `δ`). Hence
`charpoly_map_eq_prod_blockEigs`: `T.charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (blockEigs T i))`.
`charpoly_eq_of_orthogonal_conj`: `A = Q T Qᵀ` with `Q` orthogonal gives `A.charpoly = T.charpoly`.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

/-- `H` is upper Hessenberg: the entries below the first subdiagonal are zero, `H i j = 0` for
`i > j + 1`. -/
def IsUpperHessenberg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) + 1 < i → H i j = 0

/-- `T` is quasi-upper-triangular (the real Schur form): upper Hessenberg, and no two consecutive
subdiagonal entries `T (i + 1) i` and `T (i + 2) (i + 1)` are both nonzero. Then `T` is block
upper triangular with `1 × 1` diagonal blocks and `2 × 2` diagonal blocks, a `2 × 2` block at
rows `i, i + 1` exactly where `T (i + 1) i ≠ 0`. Every upper triangular matrix is
quasi-upper-triangular. -/
def IsQuasiUpperTriangular {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUpperHessenberg T ∧
    ∀ i j k : Fin n, (j : ℕ) = i + 1 → (k : ℕ) = i + 2 → T j i = 0 ∨ T k j = 0

end SciLean.LinearAlgebra

namespace SciLean.Theory.LinearAlgebra.Schur

open SciLean.LinearAlgebra

/-- Schur's theorem: every complex square matrix is unitarily similar to an upper triangular
matrix, `A = U T Uᴴ`.
Proof: hard (not in Mathlib for matrices: induction on `n`, with a unit eigenvector from
`Module.End.exists_eigenvalue` extended to an orthonormal basis
(`Orthonormal.exists_orthonormalBasis_extension`) and the theorem for the compression to its
orthogonal complement; the reindexing between `Fin (n + 1)` and `Fin 1 ⊕ Fin n` is the work). -/
theorem schur_theorem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ T : Matrix (Fin n) (Fin n) ℂ,
      T.IsUpperTriangular ∧ A = U * T * star U := by
  induction n with
  | zero => exact ⟨1, one_mem _, A, fun i => i.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toEuclideanLin A)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 := hv.2
    have hAv := hv.apply_eq_smul
    set u : EuclideanSpace ℂ (Fin (n+1)) := ((‖v‖ : ℂ)⁻¹) • v
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, hv0]
    have hon : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict fun _ => u) :=
      ⟨fun _ => hu, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have hb0 : b 0 = u := hb 0 rfl
    set W := (EuclideanSpace.basisFun (Fin (n+1)) ℂ).toBasis.toMatrix b
    have hW : W ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ := (EuclideanSpace.basisFun _ _).toMatrix_orthonormalBasis_mem_unitary b
    have hWij : ∀ i j, W i j = b j i := fun i j => by simp [W, Module.Basis.toMatrix_apply]
    have hAu : Matrix.toEuclideanLin A u = μ • u := by
      simp only [u, map_smul, hAv]; rw [smul_comm]
    have hcol : ∀ k, (A * W) k 0 = μ * u k := by
      intro k
      have := congrArg (fun x : EuclideanSpace ℂ (Fin (n+1)) => x k) hAu
      simp only [Matrix.mul_apply, hWij, hb0]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
    have hB : ∀ i : Fin n, (star W * A * W) i.succ 0 = 0 := by
      intro i
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [hcol, Matrix.star_apply, hWij]
      have ho := b.orthonormal
      rw [orthonormal_iff_ite] at ho
      have h := ho i.succ 0
      rw [ite_eq_right_iff.2 (fun h' => absurd h' (Fin.succ_ne_zero i)), hb0] at h
      simp only [PiLp.inner_apply, RCLike.inner_apply] at h
      rw [show (0 : ℂ) = μ * 0 by simp, ← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.star_def]; ring
    set B := star W * A * W with hBdef
    obtain ⟨U', hU', T', hT', hB'⟩ := ih (B.submatrix Fin.succ Fin.succ)
    -- `V = diag(1, U')`
    let V : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hU'1 : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.1 hU'
    have hU'2 : U' * star U' = 1 := Matrix.mem_unitaryGroup_iff.1 hU'
    have hV : V ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [V, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [V, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
      · simp [V, Matrix.mul_apply, Fin.sum_univ_succ]
      · have := congrFun (congrFun hU'2 i') j'
        simpa [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
    have hW1 : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW
    have hW2 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.1 hW
    have hV1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.1 hV
    have hT'' : star U' * B.submatrix Fin.succ Fin.succ * U' = T' := by
      rw [hB', show star U' * (U' * T' * star U') * U' = (star U' * U') * T' * (star U' * U') by
        simp only [Matrix.mul_assoc], hU'1, Matrix.one_mul, Matrix.mul_one]
    refine ⟨W * V, mul_mem hW hV, star V * B * V, ?_, ?_⟩
    · intro i j hji
      induction i using Fin.cases with
      | zero => exact absurd hji (Fin.not_lt_zero _)
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simp only [Matrix.mul_apply, Fin.sum_univ_succ]
          simp [V, hB]
        | succ j' =>
          have hlt : j' < i' := Fin.succ_lt_succ_iff.1 hji
          rw [← hT' hlt, ← hT'']
          simp [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix_apply]
    · calc A = W * B * star W := by
            rw [hBdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW1, Matrix.one_mul,
              Matrix.mul_assoc, hW1, Matrix.mul_one]
        _ = W * V * (star V * B * V) * star (W * V) := by
            rw [star_mul]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc V (star V), hV1, Matrix.one_mul,
              ← Matrix.mul_assoc V (star V), hV1, Matrix.one_mul]

/-! ### The real Schur form: deflation and the block step -/

/-- The entries of `Wᴴ A W`, `W` the matrix of an orthonormal basis, are inner products. -/
private theorem entry_eq_inner {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (A : Matrix ι ι 𝕜) (i j : ι) :
    (star ((EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix b) * A *
        (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix b) i j =
      inner 𝕜 (b i) (Matrix.toEuclideanLin A (b j)) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.star_apply, Module.Basis.toMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Deflation: an orthonormal family `q` spanning an `A`-invariant subspace extends to an
orthogonal `W` with `Wᵀ A W` zero below the first `k` rows in its first `k` columns. -/
private theorem deflate {k m : ℕ} (A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ)
    (q : Fin k → EuclideanSpace ℝ (Fin (k + m))) (hq : Orthonormal ℝ q)
    (hinv : ∀ j, Matrix.toEuclideanLin A (q j) ∈ Submodule.span ℝ (Set.range q)) :
    ∃ W ∈ Matrix.orthogonalGroup (Fin (k + m)) ℝ,
      ∀ i j, (star W * A * W) (Fin.natAdd k i) (Fin.castAdd m j) = 0 := by
  classical
  let v : Fin (k + m) → EuclideanSpace ℝ (Fin (k + m)) := Fin.addCases q (fun _ => 0)
  have hv : Orthonormal ℝ ((Set.range (Fin.castAdd m)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, j, rfl⟩ ⟨_, j', rfl⟩
    have := (orthonormal_iff_ite.1 hq) j j'
    simpa [v, Set.domRestrict, Subtype.ext_iff, Fin.castAdd_inj] using this
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbq : ∀ j, b (Fin.castAdd m j) = q j := fun j => by
    simpa [v] using hb (Fin.castAdd m j) ⟨j, rfl⟩
  refine ⟨_, (EuclideanSpace.basisFun _ ℝ).toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  intro i j
  rw [entry_eq_inner, hbq]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hinv j)
  rw [← hc, inner_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [inner_smul_right, ← hbq, orthonormal_iff_ite.1 b.orthonormal,
    ite_eq_right_iff.2 fun h => absurd (congrArg Fin.val h) (by simp; omega), mul_zero]

private theorem castAdd_ne_natAdd {k m : ℕ} (a : Fin k) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd k b := fun h => by
  have := congrArg Fin.val h; simp at this; omega

private theorem natAdd_ne_castAdd {k m : ℕ} (a : Fin m) (b : Fin k) :
    Fin.natAdd k a ≠ Fin.castAdd m b := fun h => castAdd_ne_natAdd b a h.symm

/-- `diag(I_k, U')`. -/
private def blockDiag {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
  Matrix.of fun i j =>
    Fin.addCases (fun a => Fin.addCases (fun b => if a = b then 1 else 0) (fun _ => 0) j)
      (fun a => Fin.addCases (fun _ => 0) (fun b => U' a b) j) i

@[simp] private theorem blockDiag_ll {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ) (a b : Fin k) :
    blockDiag (k := k) U' (Fin.castAdd m a) (Fin.castAdd m b) = if a = b then 1 else 0 := by
  simp [blockDiag]
@[simp] private theorem blockDiag_lr {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ) (a : Fin k) (b : Fin m) :
    blockDiag (k := k) U' (Fin.castAdd m a) (Fin.natAdd k b) = 0 := by
  simp [blockDiag]
@[simp] private theorem blockDiag_rl {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ) (a : Fin m) (b : Fin k) :
    blockDiag (k := k) U' (Fin.natAdd k a) (Fin.castAdd m b) = 0 := by
  simp [blockDiag]
@[simp] private theorem blockDiag_rr {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) :
    blockDiag (k := k) U' (Fin.natAdd k a) (Fin.natAdd k b) = U' a b := by
  simp [blockDiag]

private theorem blockDiag_mem {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ)
    (hU' : U' ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    blockDiag (k := k) U' ∈ Matrix.orthogonalGroup (Fin (k + m)) ℝ := by
  have h := congrFun₂ (Matrix.mem_unitaryGroup_iff.1 hU')
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, Fin.castAdd_inj]
  · simp [Matrix.mul_apply, Fin.sum_univ_add, castAdd_ne_natAdd]
  · simp [Matrix.mul_apply, Fin.sum_univ_add, natAdd_ne_castAdd]
  · simpa [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, Fin.natAdd_inj] using h a b

private theorem blockDiag_conj_rl {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin (k + m)) (Fin (k + m)) ℝ)
    (hB : ∀ i j, B (Fin.natAdd k i) (Fin.castAdd m j) = 0) (i : Fin m) (j : Fin k) :
    (star (blockDiag (k := k) U') * B * blockDiag (k := k) U') (Fin.natAdd k i) (Fin.castAdd m j) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_add, hB]

private theorem blockDiag_conj_rr {k m : ℕ} (U' : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) (i j : Fin m) :
    (star (blockDiag (k := k) U') * B * blockDiag (k := k) U') (Fin.natAdd k i) (Fin.natAdd k j) =
      (star U' * B.submatrix (Fin.natAdd k) (Fin.natAdd k) * U') i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_add]

/-- A matrix with a leading diagonal block of size `k ≤ 2`, zeros below it, and a
quasi-upper-triangular trailing block is quasi-upper-triangular. -/
private theorem quasi_of_blocks {k m : ℕ} (hk : k ≤ 2) (T : Matrix (Fin (k + m)) (Fin (k + m)) ℝ)
    (T' : Matrix (Fin m) (Fin m) ℝ) (h1 : ∀ i j, T (Fin.natAdd k i) (Fin.castAdd m j) = 0)
    (h2 : ∀ i j, T (Fin.natAdd k i) (Fin.natAdd k j) = T' i j)
    (hT' : IsQuasiUpperTriangular T') : IsQuasiUpperTriangular T := by
  -- every index is `castAdd` of one below `k` or `natAdd` of one above
  have hc : ∀ x : Fin (k + m), (hx : (x : ℕ) < k) → x = Fin.castAdd m ⟨x, hx⟩ :=
    fun x _ => Fin.ext rfl
  have hn : ∀ x : Fin (k + m), (hx : k ≤ (x : ℕ)) → x = Fin.natAdd k ⟨x - k, by omega⟩ :=
    fun x hx => Fin.ext (by simp; omega)
  refine ⟨fun i j hij => ?_, fun i j l hj hl => ?_⟩
  · have hi : k ≤ (i : ℕ) := by
      by_contra h
      omega
    rw [hn i hi]
    by_cases hjk : (j : ℕ) < k
    · rw [hc j hjk]; exact h1 _ _
    · rw [hn j (by omega), h2]
      exact hT'.1 _ _ (by simp; omega)
  · by_cases hik : k ≤ (i : ℕ)
    · obtain ⟨i', rfl⟩ : ∃ i', i = Fin.natAdd k i' := ⟨_, hn i hik⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd k j' := ⟨_, hn j (by simp at hj ⊢; omega)⟩
      obtain ⟨l', rfl⟩ : ∃ l', l = Fin.natAdd k l' := ⟨_, hn l (by simp at hl ⊢; omega)⟩
      rw [h2, h2]
      exact hT'.2 _ _ _ (by simp at hj; omega) (by simp at hl; omega)
    · by_cases hjk : k ≤ (j : ℕ)
      · left
        obtain ⟨j', rfl⟩ : ∃ j', j = Fin.natAdd k j' := ⟨_, hn j hjk⟩
        obtain ⟨i', rfl⟩ : ∃ i', i = Fin.castAdd m i' := ⟨_, hc i (by omega)⟩
        exact h1 _ _
      · right
        obtain ⟨l', rfl⟩ : ∃ l', l = Fin.natAdd k l' := ⟨_, hn l (by omega)⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = Fin.castAdd m j' := ⟨_, hc j (by omega)⟩
        exact h1 _ _

private theorem transpose_eq_star {ι : Type*} (M : Matrix ι ι ℝ) : M.transpose = star M := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- One step of the real Schur induction: deflate by an invariant orthonormal family of size
`k ≤ 2`, then use the theorem for the trailing block. -/
private theorem step {k m : ℕ} (hk : k ≤ 2) (A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ)
    (q : Fin k → EuclideanSpace ℝ (Fin (k + m))) (hq : Orthonormal ℝ q)
    (hinv : ∀ j, Matrix.toEuclideanLin A (q j) ∈ Submodule.span ℝ (Set.range q))
    (ih : ∀ A' : Matrix (Fin m) (Fin m) ℝ, ∃ Q ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ T : Matrix (Fin m) (Fin m) ℝ, IsQuasiUpperTriangular T ∧ A' = Q * T * Matrix.transpose Q) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin (k + m)) ℝ, ∃ T : Matrix (Fin (k + m)) (Fin (k + m)) ℝ,
      IsQuasiUpperTriangular T ∧ A = Q * T * Matrix.transpose Q := by
  obtain ⟨W, hW, hB⟩ := deflate A q hq hinv
  set B := star W * A * W with hBdef
  obtain ⟨U', hU', T', hT', hB'⟩ := ih (B.submatrix (Fin.natAdd k) (Fin.natAdd k))
  rw [transpose_eq_star] at hB'
  have hV := blockDiag_mem (k := k) U' hU'
  set V := blockDiag (k := k) U'
  have hU'1 : star U' * U' = 1 := Matrix.mem_unitaryGroup_iff'.1 hU'
  have hT'' : star U' * B.submatrix (Fin.natAdd k) (Fin.natAdd k) * U' = T' := by
    rw [hB', show star U' * (U' * T' * star U') * U' = (star U' * U') * T' * (star U' * U') by
      simp only [Matrix.mul_assoc], hU'1, Matrix.one_mul, Matrix.mul_one]
  have hW1 : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW
  have hV1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  refine ⟨W * V, mul_mem hW hV, star V * B * V,
    quasi_of_blocks hk _ T' (blockDiag_conj_rl U' B hB)
      (fun i j => by rw [blockDiag_conj_rr, hT'']) hT', ?_⟩
  rw [transpose_eq_star]
  calc A = W * B * star W := by
        rw [hBdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW1, Matrix.one_mul,
          Matrix.mul_assoc, hW1, Matrix.mul_one]
    _ = W * V * (star V * B * V) * star (W * V) := by
        rw [star_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V (star V), hV1, Matrix.one_mul,
          ← Matrix.mul_assoc V (star V), hV1, Matrix.one_mul]

/-- Schur's theorem, real form: every real square matrix is orthogonally similar to a
quasi-upper-triangular matrix, `A = Q T Qᵀ` (`IsQuasiUpperTriangular`).
Proof: hard (induction on `n` as `schur_theorem`, splitting off a real invariant subspace of
dimension `1` (a real eigenvalue and eigenvector) or `2` (for a nonreal eigenvalue with
eigenvector `u + i v`, the span of `u` and `v`), so that the diagonal blocks are `1 × 1` or
`2 × 2`; it does not follow from `schur_theorem` directly, since `U` is complex). -/
theorem schur_theorem_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ T : Matrix (Fin n) (Fin n) ℝ,
      IsQuasiUpperTriangular T ∧ A = Q * T * Matrix.transpose Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_mem _, A, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
  -- a complex eigenpair `μ`, `z = x + i y` of `A`
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by simp; omega)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
    (Matrix.toEuclideanLin (A.map (algebraMap ℝ ℂ)))
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  have hz0 := hz.2
  have hAz := hz.apply_eq_smul
  have hcomp : ∀ k, ∑ l, (A k l : ℂ) * z l = μ * z k := fun k => by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v k) hAz
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  set x : Fin n → ℝ := fun k => (z k).re with hxdef
  set y : Fin n → ℝ := fun k => (z k).im with hydef
  have hx : ∀ k, ∑ l, A k l * x l = μ.re * x k - μ.im * y k := fun k => by
    have := congrArg Complex.re (hcomp k)
    simpa [Complex.re_sum, Complex.mul_re] using this
  have hy : ∀ k, ∑ l, A k l * y l = μ.re * y k + μ.im * x k := fun k => by
    have := congrArg Complex.im (hcomp k)
    simpa [Complex.im_sum, Complex.mul_im, add_comm] using this
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    ext k
    apply Complex.ext
    · simpa using congrFun h.1 k
    · simpa using congrFun h.2 k
  let X : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let Y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hAX : Matrix.toEuclideanLin A X = μ.re • X - μ.im • Y := by
    ext k; simpa [X, Y, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hx k
  have hAY : Matrix.toEuclideanLin A Y = μ.re • Y + μ.im • X := by
    ext k; simpa [X, Y, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hy k
  by_cases hβ : μ.im = 0
  · -- a real eigenvector: a `1 × 1` block
    obtain ⟨w, hw0, hAw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧
        Matrix.toEuclideanLin A w = μ.re • w := by
      rcases hxy with h | h
      · refine ⟨X, fun h' => h ?_, by rw [hAX, hβ]; simp⟩
        funext k; simpa [X] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) h'
      · refine ⟨Y, fun h' => h ?_, by rw [hAY, hβ]; simp⟩
        funext k; simpa [Y] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) h'
    set q0 : EuclideanSpace ℝ (Fin n) := (‖w‖⁻¹ : ℝ) • w
    have hq0 : ‖q0‖ = 1 := by simp [q0, norm_smul, hw0]
    have hAq0 : Matrix.toEuclideanLin A q0 = μ.re • q0 := by
      simp only [q0, map_smul, hAw]; rw [smul_comm]
    obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
    exact step (by norm_num) A (fun _ => q0)
      ⟨fun _ => hq0, fun i j h => (h (Subsingleton.elim i j)).elim⟩
      (fun _ => by rw [hAq0]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (fun A' => ih m (by omega) A')
  · -- a nonreal eigenvalue: the invariant plane `span {x, y}`, a `2 × 2` block
    have hli : LinearIndependent ℝ ![X, Y] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hk : ∀ k, s * x k + t * y k = 0 := fun k => by
        simpa [X, Y] using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) hst
      have hk2 : ∀ k, t * x k - s * y k = 0 := by
        intro k
        have h1 : ∑ l, A k l * (s * x l + t * y l) = 0 := by simp [hk]
        have h2 : ∑ l, A k l * (s * x l + t * y l) =
            s * (μ.re * x k - μ.im * y k) + t * (μ.re * y k + μ.im * x k) := by
          rw [← hx, ← hy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        have : μ.im * (t * x k - s * y k) = 0 := by
          linear_combination h2.symm.trans h1 - μ.re * hk k
        exact (mul_eq_zero.1 this).resolve_left hβ
      by_contra hne
      have hst2 : s ^ 2 + t ^ 2 ≠ 0 := by
        intro h
        apply hne
        constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
      rcases hxy with h | h
      · apply h; funext k
        have : (s ^ 2 + t ^ 2) * x k = 0 := by linear_combination s * hk k + t * hk2 k
        exact (mul_eq_zero.1 this).resolve_left hst2
      · apply h; funext k
        have : (s ^ 2 + t ^ 2) * y k = 0 := by linear_combination t * hk k - s * hk2 k
        exact (mul_eq_zero.1 this).resolve_left hst2
    set S := Submodule.span ℝ (Set.range ![X, Y])
    have hS2 : Module.finrank ℝ S = 2 := by rw [finrank_span_eq_card hli]; simp
    have hSinv : S ≤ S.comap (Matrix.toEuclideanLin A) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have hX : X ∈ S := Submodule.subset_span ⟨0, rfl⟩
      have hY : Y ∈ S := Submodule.subset_span ⟨1, rfl⟩
      fin_cases i
      · show Matrix.toEuclideanLin A X ∈ S
        rw [hAX]; exact S.sub_mem (S.smul_mem _ hX) (S.smul_mem _ hY)
      · show Matrix.toEuclideanLin A Y ∈ S
        rw [hAY]; exact S.add_mem (S.smul_mem _ hY) (S.smul_mem _ hX)
    let ob := (stdOrthonormalBasis ℝ S).reindex (finCongr hS2)
    let q : Fin 2 → EuclideanSpace ℝ (Fin n) := fun j => (ob j : EuclideanSpace ℝ (Fin n))
    have hq : Orthonormal ℝ q := ob.orthonormal.comp_linearIsometry S.subtypeₗᵢ
    have hSq : ∀ v ∈ S, v ∈ Submodule.span ℝ (Set.range q) := by
      intro v hv
      have h := congrArg Subtype.val (ob.sum_repr ⟨v, hv⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [← h]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hn2 : 2 ≤ n := by
      have := Submodule.finrank_le S
      rw [hS2, finrank_euclideanSpace, Fintype.card_fin] at this
      exact this
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
    exact step le_rfl A q hq (fun j => hSq _ (hSinv (ob j).2)) (fun A' => ih m (by omega) A')

/-! ### The eigenvalues of a quasi-upper-triangular matrix -/

variable {n : ℕ}

/-- The entry `(i, j)` of `T`, `0` out of range.
Proof: not applicable (definition). -/
noncomputable def ent (T : Matrix (Fin n) (Fin n) ℝ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n then T ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- `ent` in range is the entry.
Proof: routine (unfold). -/
theorem ent_eq (T : Matrix (Fin n) (Fin n) ℝ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ent T i j = T ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [ent, hi, hj]

/-- The skip flag of `Impl.LinearAlgebra.Schur.eigenvaluesCore`: row `i` is the second row of a
`2 × 2` block. The rows are read greedily from the top: row `i + 1` is a second row exactly when
row `i` is not one and `t[i+1, i] ≠ 0`.
Proof: not applicable (definition). -/
def secondRow (T : Matrix (Fin n) (Fin n) ℝ) : ℕ → Prop
  | 0 => False
  | i + 1 => ¬ secondRow T i ∧ i + 1 < n ∧ ent T (i + 1) i ≠ 0

/-- The two eigenvalues of the `2 × 2` block `[[a, b], [c, d]]` as `Impl…Schur.eigenvaluesCore`
reads them, the `first` one or the second: with `p = (a - d) / 2`, `δ = p² + b c`,
`mid = (a + d) / 2`, `(mid, ±√(-δ))` for `δ < 0` (positive imaginary part first) and
`(mid ± √δ, 0)` otherwise (`+` first).
Proof: not applicable (definition). -/
noncomputable def blockVal (a b c d : ℝ) (first : Bool) : ℂ :=
  let p : ℝ := (a - d) / 2
  let δ : ℝ := p ^ 2 + b * c
  let mid : ℝ := (a + d) / 2
  if δ < 0 then
    let w : ℝ := Real.sqrt (-δ)
    ⟨mid, if first then w else -w⟩
  else
    let w : ℝ := Real.sqrt δ
    ⟨if first then mid + w else mid - w, 0⟩

open Classical in
/-- The eigenvalues read from the diagonal blocks of `T`, the Theory mirror of
`Impl.LinearAlgebra.Schur.eigenvalues` (as `⟨re, im⟩`): the rows are read greedily from the top
(`secondRow`); a row that starts a `2 × 2` block (`t[i+1, i] ≠ 0`) gets the first value of
`blockVal` of the block and its second row the second value; any other row `i` gets `t[i, i]`.
Proof: not applicable (definition). -/
noncomputable def blockEigs (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℂ :=
  if secondRow T i then
    blockVal (ent T (i - 1) (i - 1)) (ent T (i - 1) i) (ent T i (i - 1)) (ent T i i) false
  else if (i : ℕ) + 1 < n ∧ ent T (i + 1) i ≠ 0 then
    blockVal (ent T i i) (ent T i (i + 1)) (ent T (i + 1) i) (ent T (i + 1) (i + 1)) true
  else ⟨T i i, 0⟩

/-- The two values of `blockVal` add up to the trace `a + d` of the block.
Proof: routine (unfold; `Complex.ext`). -/
theorem blockVal_add (a b c d : ℝ) :
    blockVal a b c d true + blockVal a b c d false = (a : ℂ) + d := by
  unfold blockVal
  dsimp only
  by_cases h : ((a - d) / 2) ^ 2 + b * c < 0
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    apply Complex.ext <;> simp
  · simp only [h, ↓reduceIte, Bool.false_eq_true]
    apply Complex.ext <;> simp

/-- The two values of `blockVal` multiply to the determinant `a d - b c` of the block.
Proof: routine (unfold; `Complex.ext`; `w² = -δ` or `w² = δ` by `Real.sq_sqrt`). -/
theorem blockVal_mul (a b c d : ℝ) :
    blockVal a b c d true * blockVal a b c d false = (a : ℂ) * d - b * c := by
  unfold blockVal
  dsimp only
  by_cases h : ((a - d) / 2) ^ 2 + b * c < 0
  · have hw := Real.sq_sqrt (show 0 ≤ -(((a - d) / 2) ^ 2 + b * c) by linarith)
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    generalize Real.sqrt (-(((a - d) / 2) ^ 2 + b * c)) = w at hw ⊢
    apply Complex.ext <;> simp <;> nlinarith [hw]
  · have hw := Real.sq_sqrt (show 0 ≤ ((a - d) / 2) ^ 2 + b * c by linarith)
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    generalize Real.sqrt (((a - d) / 2) ^ 2 + b * c) = w at hw ⊢
    apply Complex.ext
    · simp
      nlinarith [hw]
    · simp

/-- Orthogonally similar matrices have the same characteristic polynomial: `A = Q T Qᵀ` with `Q`
orthogonal.
Proof: routine (`Q` is a unit with `Q⁻¹ = Qᵀ`; `Matrix.charpoly_units_conj`). -/
theorem charpoly_eq_of_orthogonal_conj {A Q T : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = Q * T * Q.transpose) :
    A.charpoly = T.charpoly := by
  have h1 : Q * Q.transpose = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 : Q.transpose * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := ⟨Q, Q.transpose, h1, h2⟩
  have hinv : (u.val)⁻¹ = Q.transpose := Matrix.inv_eq_right_inv h1
  rw [hA, show Q * T * Q.transpose = u.val * T * (u.val)⁻¹ by rw [hinv]]
  exact Matrix.charpoly_units_conj u T

/-! #### The block index of a quasi-upper-triangular matrix -/

/-- A second row `i` has `0 < i < n` and `t[i, i-1] ≠ 0`, and row `i - 1` is not a second row.
Proof: routine (unfold `secondRow`). -/
theorem secondRow_spec {T : Matrix (Fin n) (Fin n) ℝ} {i : ℕ} (h : secondRow T i) :
    ∃ k, i = k + 1 ∧ ¬ secondRow T k ∧ k + 1 < n ∧ ent T (k + 1) k ≠ 0 := by
  cases i with
  | zero => exact absurd h id
  | succ k => exact ⟨k, rfl, h⟩

/-- For a quasi-upper-triangular `T`, a row `j` with `t[j+1, j] ≠ 0` is not a second row (its
block starts at `j`), and row `j + 1` is one.
Proof: routine (a second row `j` has `t[j, j-1] ≠ 0`, and two consecutive nonzero subdiagonal
entries contradict `IsQuasiUpperTriangular`). -/
theorem secondRow_of_ne {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsQuasiUpperTriangular T) {j : ℕ}
    (hj : j + 1 < n) (hne : ent T (j + 1) j ≠ 0) : ¬ secondRow T j ∧ secondRow T (j + 1) := by
  have hnot : ¬ secondRow T j := by
    intro h
    obtain ⟨k, rfl, -, hk, hk0⟩ := secondRow_spec h
    rcases hT.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ ⟨k + 2, hj⟩ rfl rfl with h1 | h1
    · exact hk0 (by rw [ent_eq T hk (by omega)]; exact h1)
    · exact hne (by rw [ent_eq T hj hk]; exact h1)
  exact ⟨hnot, hnot, hj, hne⟩

open Classical in
/-- The block index of row `i`: the first row of its diagonal block (`i - 1` for a second row,
`i` otherwise).
Proof: not applicable (definition). -/
noncomputable def blockIdx (T : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℕ :=
  if secondRow T i then (i : ℕ) - 1 else i

/-- A quasi-upper-triangular `T` is block triangular for its block index.
Proof: routine (`blockIdx j < blockIdx i` forces `i > j`; for `i > j + 1` it is the Hessenberg
shape, and `i = j + 1` with `t[i, j] ≠ 0` would make `i` a second row with the block index of `j`,
`secondRow_of_ne`). -/
theorem blockTriangular_blockIdx {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsQuasiUpperTriangular T) :
    T.BlockTriangular (blockIdx T) := by
  intro i j hij
  have hbi : blockIdx T i ≤ i ∧ (i : ℕ) ≤ blockIdx T i + 1 := by
    unfold blockIdx; split_ifs <;> omega
  have hbj : blockIdx T j ≤ j ∧ (j : ℕ) ≤ blockIdx T j + 1 := by
    unfold blockIdx; split_ifs <;> omega
  have hji : (j : ℕ) < i := by
    by_contra hc
    rcases Nat.lt_or_ge (i : ℕ) j with h | h
    · omega
    · have e : i = j := Fin.ext (by omega)
      subst e
      exact lt_irrefl _ hij
  by_cases h2 : (j : ℕ) + 1 < i
  · exact hT.1 i j h2
  · by_contra hne
    have hi : (i : ℕ) = j + 1 := by omega
    have hent : ent T (j + 1) j ≠ 0 := by
      rw [ent_eq T (by omega) j.2]
      convert hne using 2
      exact Fin.ext hi.symm
    obtain ⟨h1, h2'⟩ := secondRow_of_ne hT (by omega) hent
    have e1 : blockIdx T j = j := by simp [blockIdx, h1]
    have e2 : blockIdx T i = j := by
      simp [blockIdx, hi, h2']
    omega

/-- A block index `a` is the first row of its block: `a < n` and `a` is not a second row.
Proof: routine (`secondRow_spec`). -/
theorem blockIdx_start {T : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) :
    blockIdx T i < n ∧ ¬ secondRow T (blockIdx T i) := by
  unfold blockIdx
  split_ifs with h
  · obtain ⟨k, hk, hk1, -⟩ := secondRow_spec h
    refine ⟨by omega, ?_⟩
    rw [hk, Nat.add_sub_cancel]
    exact hk1
  · exact ⟨i.2, h⟩

/-- The rows of the block starting at `a` (not a second row): `a`, and `a + 1` when that is a
second row.
Proof: routine (unfold `blockIdx`; `secondRow_spec`). -/
theorem blockIdx_eq_iff {T : Matrix (Fin n) (Fin n) ℝ} {a : ℕ} (ha : ¬ secondRow T a)
    (i : Fin n) : blockIdx T i = a ↔ (i : ℕ) = a ∨ ((i : ℕ) = a + 1 ∧ secondRow T (a + 1)) := by
  unfold blockIdx
  split_ifs with h
  · obtain ⟨k, hk, -⟩ := secondRow_spec h
    constructor
    · intro e
      right
      refine ⟨by omega, ?_⟩
      have : (i : ℕ) = a + 1 := by omega
      rw [← this]; exact h
    · rintro (e | ⟨e, -⟩)
      · exact absurd (e ▸ h) ha
      · omega
  · constructor
    · exact Or.inl
    · rintro (e | ⟨e, he⟩)
      · exact e
      · exact absurd (e ▸ he) h

/-! #### The characteristic polynomial over the blocks -/

open Polynomial in
/-- The characteristic polynomial of the diagonal block that starts at `a` (mapped to `ℂ`) is the
product of `X - λ` over its rows `i`, with `λ = blockEigs T i`: `X - t[a, a]` for a `1 × 1` block,
and `X² - (a + d) X + (a d - b c) = (X - λ₁)(X - λ₂)` for a `2 × 2` block.
Proof: routine (`1 × 1`: the block is upper triangular, `Matrix.charpoly_of_isUpperTriangular`;
`2 × 2`: reindex to `Fin 2`, `Matrix.charpoly_fin_two`, `blockVal_add`, `blockVal_mul`;
`Finset.prod_subtype`). -/
theorem charpoly_block {T : Matrix (Fin n) (Fin n) ℝ} {a : ℕ} (ha : a < n)
    (hs : ¬ secondRow T a) :
    ((T.map (algebraMap ℝ ℂ)).toSquareBlock (blockIdx T) a).charpoly =
      ∏ i ∈ Finset.univ.filter (fun i => blockIdx T i = a), (X - C (blockEigs T i)) := by
  rw [Finset.prod_subtype (p := fun i => blockIdx T i = a) _ (fun i => by simp)]
  by_cases h2 : secondRow T (a + 1)
  · obtain ⟨k, hk, -, hk1, hne⟩ := secondRow_spec h2
    have hka : k = a := by omega
    subst hka
    let xa : {i : Fin n // blockIdx T i = k} :=
      ⟨⟨k, ha⟩, (blockIdx_eq_iff hs _).mpr (Or.inl rfl)⟩
    let xb : {i : Fin n // blockIdx T i = k} :=
      ⟨⟨k + 1, hk1⟩, (blockIdx_eq_iff hs _).mpr (Or.inr ⟨rfl, h2⟩)⟩
    have hinj : Function.Injective ![xa, xb] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [xa, xb, Subtype.ext_iff, Fin.ext_iff]
    have hsurj : Function.Surjective ![xa, xb] := by
      intro x
      rcases (blockIdx_eq_iff hs x.1).mp x.2 with e | ⟨e, -⟩
      · exact ⟨0, Subtype.ext (Fin.ext e.symm)⟩
      · exact ⟨1, Subtype.ext (Fin.ext e.symm)⟩
    let e : Fin 2 ≃ {i : Fin n // blockIdx T i = k} := Equiv.ofBijective _ ⟨hinj, hsurj⟩
    rw [← Matrix.charpoly_reindex e.symm, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, ← e.prod_comp, Fin.prod_univ_two]
    have hl1 : blockEigs T ⟨k, ha⟩ = blockVal (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
        (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩) true := by
      have hc : (k : ℕ) + 1 < n ∧ ent T (k + 1) k ≠ 0 := ⟨hk1, hne⟩
      have hc' : (k + 1 < n ∧ ent T (k + 1) k ≠ 0) = True := eq_true hc
      simp only [blockEigs, hs, hc', ↓reduceIte]
      rw [ent_eq T ha ha, ent_eq T ha hk1, ent_eq T hk1 ha, ent_eq T hk1 hk1]
    have hl2 : blockEigs T ⟨k + 1, hk1⟩ = blockVal (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
        (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩) false := by
      simp only [blockEigs, h2, ↓reduceIte, Nat.add_sub_cancel]
      rw [ent_eq T ha ha, ent_eq T ha hk1, ent_eq T hk1 ha, ent_eq T hk1 hk1]
    have he0 : e 0 = xa := rfl
    have he1 : e 1 = xb := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he0, he1,
      Matrix.toSquareBlock_def, Matrix.map_apply, xa, xb, hl1, hl2]
    have hsum := blockVal_add (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
      (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩)
    have hprod := blockVal_mul (T ⟨k, ha⟩ ⟨k, ha⟩) (T ⟨k, ha⟩ ⟨k + 1, hk1⟩)
      (T ⟨k + 1, hk1⟩ ⟨k, ha⟩) (T ⟨k + 1, hk1⟩ ⟨k + 1, hk1⟩)
    simp only [Complex.coe_algebraMap]
    rw [← hsum, ← hprod]
    simp only [C_add, C_mul]
    ring
  · have hup : ((T.map (algebraMap ℝ ℂ)).toSquareBlock (blockIdx T) a).IsUpperTriangular := by
      intro x y hxy
      exfalso
      have hx := (blockIdx_eq_iff hs x.1).mp x.2
      have hy := (blockIdx_eq_iff hs y.1).mp y.2
      have hx' : (x.1 : ℕ) = a := hx.resolve_right fun h => h2 h.2
      have hy' : (y.1 : ℕ) = a := hy.resolve_right fun h => h2 h.2
      have : x = y := Subtype.ext (Fin.ext (hx'.trans hy'.symm))
      subst this
      exact lt_irrefl _ hxy
    rw [Matrix.charpoly_of_isUpperTriangular _ hup]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hx' : (x.1 : ℕ) = a :=
      ((blockIdx_eq_iff hs x.1).mp x.2).resolve_right fun h => h2 h.2
    have hs' : ¬ secondRow T (x.1 : ℕ) := by rw [hx']; exact hs
    have hc : ¬ ((x.1 : ℕ) + 1 < n ∧ ent T (x.1 + 1) x.1 ≠ 0) := by
      rintro ⟨h1, h3⟩
      have h4 : secondRow T ((x.1 : ℕ) + 1) := ⟨hs', h1, h3⟩
      rw [hx'] at h4
      exact h2 h4
    simp only [Matrix.toSquareBlock_def, blockEigs, hs', hc,
      ↓reduceIte]
    rfl

open Polynomial in
/-- The characteristic polynomial of a quasi-upper-triangular `T`, mapped to `ℂ`, is the product of
`X - λᵢ` over the eigenvalues `λᵢ = blockEigs T i` read from its diagonal blocks.
Proof: routine (`T` is block triangular for `blockIdx` (`blockTriangular_blockIdx`), so its
characteristic polynomial is the product over the blocks (`Matrix.BlockTriangular.charpoly_eq`, after
`Matrix.charpoly_map`); each block is `charpoly_block`; `Finset.prod_fiberwise_of_maps_to`
regroups the product). -/
theorem charpoly_map_eq_prod_blockEigs {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsQuasiUpperTriangular T) :
    T.charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (blockEigs T i)) := by
  have hbt : (T.map (algebraMap ℝ ℂ)).BlockTriangular (blockIdx T) := by
    intro i j hij
    simp [blockTriangular_blockIdx hT hij]
  rw [← Matrix.charpoly_map, hbt.charpoly_eq,
    ← Finset.prod_fiberwise_of_maps_to (g := blockIdx T)
      (t := Finset.image (blockIdx T) Finset.univ)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  refine Finset.prod_congr rfl fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨h1, h2⟩ := blockIdx_start (T := T) i
  exact charpoly_block h1 h2

end SciLean.Theory.LinearAlgebra.Schur
