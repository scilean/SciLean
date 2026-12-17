/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.Jacobi
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Algebra.BigOperators.Field

/-!
# Theory: the last step of one-sided Jacobi, and `svdT`

Mathlib only: no NumLean, no `Impl`. The functions `colNorms`, `order`, `perm`, `finish` and `svd`
of `Impl/SVD.lean` mirrored at `ℝ` on Mathlib matrices, formula by formula, after the sweep loop
of `Theory/Jacobi.lean`.

* `colNormsT W j = √(Σ_r W[r, j]²)`.
* `orderT σ`: the indices stably sorted by `σ` in nonincreasing order (the same `List.mergeSort`
  with the comparator `σ b ≤ σ a`), and `sortPerm σ : Fin n ≃ Fin n`, `sortPerm σ k` the `k`-th
  index of `orderT σ` (`sortPerm_apply`); `σ ∘ sortPerm σ` is antitone (`sortPerm_antitone`).
* `finishT W V = (U', σ', V')` with `π = sortPerm (colNormsT W)`: `σ' = colNormsT W ∘ π`,
  `V' = V.submatrix id π` and `U'[r, k] = W[r, π k] / σ'[k]`, `0` for `σ'[k] = 0`.
* `svdT A tol maxIter = (U, σ, V, its, conv)`: `iterateT` from `W = A`, `V = 1` with fuel
  `maxSweepsT maxIter`, then `finishT`.

`svdT_spec` gives the eight clauses of the base `svd_spec` for `svdT`, for every `tol` and
`maxIter`. The invariant `W = A V`, `Vᵀ V = 1` of `iterateT_inv` survives the column permutation
(`finishT_orthogonal`, `finishT_mul_diagonal`), `σⱼ uⱼ = wⱼ` also for `σⱼ = 0` (a column with
`Σ w² = 0` is zero), `(Uᵀ U)[k, l] = γ / (σₖ σₗ)` (`finishT_gram`), and on `conv` the Jacobi test
`|γ| ≤ tol √(α β) = tol σₖ σₗ` holds for every pair (`iterateT_conv`).
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.SVD

open Matrix
open SciLean.LinearAlgebra (IsSVD)

variable {m n : ℕ}

/-! ### Column norms and the sort permutation -/

/-- The mirror of `Impl.LinearAlgebra.SVD.colNorms`: `σⱼ = √(Σ_r W[r, j]²)`.
Proof: not applicable (definition). -/
noncomputable def colNormsT (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  Real.sqrt (∑ r, W r j ^ 2)

/-- The mirror of `Impl.LinearAlgebra.SVD.order`: the indices `0, …, n - 1` stably sorted by `σ`
in nonincreasing order, `a` before `b` when `σ b ≤ σ a`.
Proof: not applicable (definition). -/
noncomputable def orderT (σ : Fin n → ℝ) : List (Fin n) :=
  (List.finRange n).mergeSort (fun a b => decide (σ b ≤ σ a))

/-- `orderT σ` has length `n`.
Proof: routine (`List.length_mergeSort`). -/
theorem length_orderT (σ : Fin n → ℝ) : (orderT σ).length = n := by
  simp [orderT]

/-- `orderT σ` has no duplicates.
Proof: routine (`List.mergeSort_perm`, `List.nodup_finRange`). -/
theorem nodup_orderT (σ : Fin n → ℝ) : (orderT σ).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)

/-- Every index is in `orderT σ`.
Proof: routine (`List.mem_mergeSort`, `List.mem_finRange`). -/
theorem mem_orderT (σ : Fin n → ℝ) (a : Fin n) : a ∈ orderT σ := by
  simp [orderT]

/-- `orderT σ` is sorted: `σ b ≤ σ a` whenever `a` comes before `b`.
Proof: routine (`List.pairwise_mergeSort` for the total, transitive comparator). -/
theorem orderT_pairwise (σ : Fin n → ℝ) : (orderT σ).Pairwise (fun a b => σ b ≤ σ a) := by
  have h := List.pairwise_mergeSort (le := fun a b : Fin n => decide (σ b ≤ σ a))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; linarith)
    (fun a b => by simpa using le_total (σ b) (σ a)) (List.finRange n)
  simpa [orderT] using h

/-- The permutation of the stable sort: `sortPerm σ k` is the `k`-th index of `orderT σ` (the
mirror of `Impl.LinearAlgebra.SVD.perm`).
Proof: not applicable (definition). -/
noncomputable def sortPerm (σ : Fin n → ℝ) : Fin n ≃ Fin n :=
  (finCongr (length_orderT σ).symm).trans
    (List.Nodup.getEquivOfForallMemList (orderT σ) (nodup_orderT σ) (mem_orderT σ))

/-- `sortPerm σ k` is the `k`-th element of `orderT σ`.
Proof: routine (unfold). -/
theorem sortPerm_apply (σ : Fin n → ℝ) (k : Fin n) :
    sortPerm σ k = (orderT σ)[k.1]'(by rw [length_orderT]; exact k.2) := by
  simp [sortPerm]

/-- The sorted values `σ ∘ sortPerm σ` are nonincreasing.
Proof: routine (`orderT_pairwise`, `List.pairwise_iff_getElem`). -/
theorem sortPerm_antitone (σ : Fin n → ℝ) : Antitone (σ ∘ sortPerm σ) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · simp only [Function.comp_apply, sortPerm_apply]
    exact List.pairwise_iff_getElem.mp (orderT_pairwise σ) a.1 b.1 _ _ h

/-! ### The final step and `svdT` -/

/-- The mirror of `Impl.LinearAlgebra.SVD.finish`: with `σ = colNormsT W` and
`π = sortPerm σ`, the sorted `σ' = σ ∘ π`, `V' = V.submatrix id π` and
`U'[r, k] = W[r, π k] / σ'[k]`, `0` for `σ'[k] = 0`. Returns `(U', σ', V')`.
Proof: not applicable (definition). -/
noncomputable def finishT (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  let σ : Fin n → ℝ := colNormsT W
  let π : Fin n ≃ Fin n := sortPerm σ
  let σ' : Fin n → ℝ := σ ∘ π
  (Matrix.of fun r k => if σ' k = 0 then 0 else W r (π k) / σ' k, σ', V.submatrix id π)

/-- The mirror of `Impl.LinearAlgebra.svd`: `iterateT` from `W = A`, `V = 1` with the fuel
`maxSweepsT maxIter`, then `finishT`. Returns `(U, σ, V, its, conv)`: `its` is the number of
sweeps and `conv` the convergence flag (status `converged` for `conv = true`).
Proof: not applicable (definition). -/
noncomputable def svdT (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) (maxIter : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × ℕ × Bool :=
  let r := iterateT tol (maxSweepsT maxIter) 0 A 1
  let f := finishT r.1 r.2.1
  (f.1, f.2.1, f.2.2, r.2.2.1, r.2.2.2)

/-! ### Properties of `finishT` -/

/-- `σⱼ² = Σ_r W[r, j]²`.
Proof: routine (`Real.sq_sqrt`, the sum is nonnegative). -/
theorem colNormsT_sq (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colNormsT W j ^ 2 = ∑ r, W r j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg (W r j))

/-- The column norms are nonnegative.
Proof: routine (`Real.sqrt_nonneg`). -/
theorem colNormsT_nonneg (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : 0 ≤ colNormsT W j :=
  Real.sqrt_nonneg _

/-- A column with norm `0` is zero.
Proof: routine (`Real.sqrt_eq_zero'`; a sum of squares `≤ 0` has every term `0`). -/
theorem col_eq_zero_of_colNormsT (W : Matrix (Fin m) (Fin n) ℝ) {j : Fin n}
    (h : colNormsT W j = 0) (r : Fin m) : W r j = 0 := by
  have h2 : ∑ r, W r j ^ 2 = 0 := by rw [← colNormsT_sq, h]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (W r j))).mp h2 r
    (Finset.mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- The entries of `U'`, in terms of `σ'`.
Proof: routine (unfold). -/
theorem finishT_U_apply (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin m) (k : Fin n) :
    (finishT W V).1 r k = if (finishT W V).2.1 k = 0 then 0
      else W r (sortPerm (colNormsT W) k) / (finishT W V).2.1 k := rfl

/-- The sorted `σ'` of `finishT`.
Proof: routine (unfold). -/
theorem finishT_sigma_apply (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n) : (finishT W V).2.1 k = colNormsT W (sortPerm (colNormsT W) k) := rfl

/-- `σ'[k] U'[r, k] = W[r, π k]`, also for `σ'[k] = 0` (then the column of `W` is zero).
Proof: routine (`col_eq_zero_of_colNormsT`; `div_mul_cancel₀`). -/
theorem finishT_U_mul_sigma (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin m) (k : Fin n) :
    (finishT W V).1 r k * (finishT W V).2.1 k = W r (sortPerm (colNormsT W) k) := by
  rw [finishT_U_apply]
  split_ifs with h
  · rw [zero_mul, col_eq_zero_of_colNormsT W ((finishT_sigma_apply W V k).symm.trans h) r]
  · exact div_mul_cancel₀ _ h

/-- `U' diag σ' = W.submatrix id π`: the columns of `W`, permuted.
Proof: routine (`Matrix.mul_diagonal`, `finishT_U_mul_sigma`). -/
theorem finishT_mul_diagonal (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    (finishT W V).1 * Matrix.diagonal (finishT W V).2.1 =
      W.submatrix id (sortPerm (colNormsT W)) := by
  ext r k
  rw [Matrix.mul_diagonal, finishT_U_mul_sigma]
  rfl

/-- A column permutation keeps `Vᵀ V = 1`.
Proof: routine (entry-wise: `(Vᵀ V)[π a, π b]`, and `π` is injective). -/
theorem submatrix_transpose_mul_self {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1)
    (π : Fin n ≃ Fin n) : (V.submatrix id π)ᵀ * V.submatrix id π = 1 := by
  ext a b
  have := congrFun (congrFun hV (π a)) (π b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this ⊢
  simpa [π.injective.eq_iff] using this

/-- `V'` is orthogonal when `Vᵀ V = 1`.
Proof: routine (`submatrix_transpose_mul_self`, `Matrix.mem_orthogonalGroup_iff'`). -/
theorem finishT_orthogonal (W : Matrix (Fin m) (Fin n) ℝ) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : Vᵀ * V = 1) : (finishT W V).2.2 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  exact submatrix_transpose_mul_self hV (sortPerm (colNormsT W))

/-- `A = U' diag σ' V'ᵀ` when `W = A V` and `Vᵀ V = 1`.
Proof: routine (`U' diag σ' = A V'` by `finishT_mul_diagonal`; `V' V'ᵀ = 1`). -/
theorem finishT_eq {A W : Matrix (Fin m) (Fin n) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (h : JacInv A W V) :
    A = (finishT W V).1 * Matrix.diagonal (finishT W V).2.1 * (finishT W V).2.2ᵀ := by
  have h1 := submatrix_transpose_mul_self h.2 (sortPerm (colNormsT W))
  have h2 : (finishT W V).2.2 * (finishT W V).2.2ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
  have h3 : W.submatrix id (sortPerm (colNormsT W)) = A * (finishT W V).2.2 := by
    rw [h.1]
    ext r k
    simp [finishT, Matrix.mul_apply]
  rw [finishT_mul_diagonal, h3, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- The Gram entries of `U'` with positive `σ'[k]`, `σ'[l]`:
`(U'ᵀ U')[k, l] = (Σ_r W[r, π k] W[r, π l]) / (σ'[k] σ'[l])`.
Proof: routine (`Finset.sum_div`, term by term). -/
theorem finishT_gram (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) {k l : Fin n}
    (hk : (finishT W V).2.1 k ≠ 0) (hl : (finishT W V).2.1 l ≠ 0) :
    ((finishT W V).1ᵀ * (finishT W V).1) k l =
      (∑ r, W r (sortPerm (colNormsT W) k) * W r (sortPerm (colNormsT W) l)) /
        ((finishT W V).2.1 k * (finishT W V).2.1 l) := by
  rw [Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.transpose_apply, finishT_U_apply, finishT_U_apply, ite_eq_right hk, ite_eq_right hl,
    div_mul_div_comm]

/-- The Gram entries of `U'` in a column with `σ'[k] = 0` are `0`.
Proof: routine (the column of `U'` is zero). -/
theorem finishT_gram_zero (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    {k l : Fin n} (h : (finishT W V).2.1 k = 0 ∨ (finishT W V).2.1 l = 0) :
    ((finishT W V).1ᵀ * (finishT W V).1) k l = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Matrix.transpose_apply, finishT_U_apply, finishT_U_apply]
  rcases h with h | h <;> simp [h]

/-- The columns of `U'` with `σ'[k] > 0` have norm `1`.
Proof: routine (`finishT_gram`, `colNormsT_sq`). -/
theorem finishT_gram_diag (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin n} (hk : 0 < (finishT W V).2.1 k) :
    ((finishT W V).1ᵀ * (finishT W V).1) k k = 1 := by
  rw [finishT_gram W V hk.ne' hk.ne']
  have h2 := colNormsT_sq W (sortPerm (colNormsT W) k)
  have hk' : (finishT W V).2.1 k = colNormsT W (sortPerm (colNormsT W) k) := rfl
  simp only [← sq]
  rw [← h2, hk']
  rw [hk'] at hk
  exact div_self (pow_pos hk 2).ne'

/-- `passT` is symmetric in the pair.
Proof: routine (`α` and `β` swap, `γ` is symmetric). -/
theorem passT_symm {tol : ℝ} {W : Matrix (Fin m) (Fin n) ℝ} {i j : Fin n}
    (h : passT tol W i j) : passT tol W j i := by
  have hγ : ∑ r, W r j * W r i = ∑ r, W r i * W r j :=
    Finset.sum_congr rfl fun r _ => mul_comm _ _
  unfold passT skipT colDotsT at h ⊢
  simp only at h ⊢
  rw [hγ, mul_comm (∑ r, W r j ^ 2)]
  exact h

/-- When every pair passes the Jacobi test at `W`, the off-diagonal Gram entries of `U'` are at
most `max tol 0` in absolute value: `(U'ᵀ U')[k, l] = γ / (σ'ₖ σ'ₗ)` and `√(α β) = σ'ₖ σ'ₗ`.
Proof: routine (`finishT_gram`, `finishT_gram_zero`, `passT_symm`, `Real.sqrt_mul`). -/
theorem finishT_gram_off {tol : ℝ} (W : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i j : Fin n, i < j → passT tol W i j) {k l : Fin n} (hkl : k ≠ l) :
    |((finishT W V).1ᵀ * (finishT W V).1) k l| ≤ max tol 0 := by
  by_cases hz : (finishT W V).2.1 k = 0 ∨ (finishT W V).2.1 l = 0
  · rw [finishT_gram_zero W V hz, abs_zero]
    exact le_max_right _ _
  obtain ⟨hk, hl⟩ := not_or.mp hz
  rw [finishT_gram W V hk hl]
  set π := sortPerm (colNormsT W)
  have hπ : π k ≠ π l := fun e => hkl (π.injective e)
  have hp' : passT tol W (π k) (π l) := by
    rcases lt_or_gt_of_ne hπ with h | h
    · exact hp _ _ h
    · exact passT_symm (hp _ _ h)
  have hσk : (finishT W V).2.1 k = colNormsT W (π k) := rfl
  have hσl : (finishT W V).2.1 l = colNormsT W (π l) := rfl
  have hpos : 0 < (finishT W V).2.1 k * (finishT W V).2.1 l := by
    rw [hσk] at hk ⊢
    rw [hσl] at hl ⊢
    exact mul_pos ((colNormsT_nonneg W _).lt_of_ne' hk) ((colNormsT_nonneg W _).lt_of_ne' hl)
  have hsq : Real.sqrt ((∑ r, W r (π k) ^ 2) * ∑ r, W r (π l) ^ 2) =
      (finishT W V).2.1 k * (finishT W V).2.1 l := by
    rw [hσk, hσl, colNormsT, colNormsT,
      Real.sqrt_mul (Finset.sum_nonneg fun r _ => sq_nonneg (W r (π k)))]
  unfold passT skipT colDotsT at hp'
  simp only at hp'
  rw [hsq] at hp'
  rcases hp' with h0 | hle
  · rw [h0, zero_div, abs_zero]
    exact le_max_right _ _
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)

/-! ### `svdT` satisfies the clauses of `svd_spec` -/

/-- `svdT` satisfies the eight clauses of the base `svd_spec`, on Mathlib matrices, for every
`tol` and `maxIter`: `V` is orthogonal, `A = U diag σ Vᵀ`, `σ` is nonnegative and nonincreasing,
the columns of `U` with `σⱼ = 0` are zero and those with `σⱼ > 0` have norm `1`; on `conv` the
off-diagonal Gram entries of `U` are at most `max tol 0` in absolute value, and on `conv` with
`tol ≤ 0` the result is an `IsSVD`.
Proof: routine (`iterateT_inv` from `JacInv A A 1`, `iterateT_conv`, then the `finishT` lemmas:
`finishT_orthogonal`, `finishT_eq`, `sortPerm_antitone`, `finishT_gram_diag`,
`finishT_gram_off`). -/
theorem svdT_spec (A : Matrix (Fin m) (Fin n) ℝ) (tol : ℝ) (maxIter : ℕ)
    (U : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (its : ℕ)
    (conv : Bool) (hs : svdT A tol maxIter = (U, σ, V, its, conv)) :
    V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      A = U * Matrix.diagonal σ * Vᵀ ∧
      (∀ j, 0 ≤ σ j) ∧
      Antitone σ ∧
      (∀ j, σ j = 0 → ∀ i, U i j = 0) ∧
      (∀ j, 0 < σ j → (Uᵀ * U) j j = 1) ∧
      (conv = true → ∀ i j, i ≠ j → |(Uᵀ * U) i j| ≤ max tol 0) ∧
      (conv = true → tol ≤ 0 → IsSVD A U σ V) := by
  simp only [svdT, Prod.mk.injEq] at hs
  obtain ⟨hU, hσ, hV, -, hconv⟩ := hs
  set r := iterateT tol (maxSweepsT maxIter) 0 A 1 with hr
  have hinv : JacInv A r.1 r.2.1 :=
    iterateT_inv tol (maxSweepsT maxIter) 0 (W := A) (V := 1)
      ⟨(Matrix.mul_one A).symm, by simp⟩
  subst hU hσ hV hconv
  have horth := finishT_orthogonal r.1 hinv.2
  have heq := finishT_eq hinv
  have hnn : ∀ j, 0 ≤ (finishT r.1 r.2.1).2.1 j := fun j => colNormsT_nonneg _ _
  have hanti : Antitone (finishT r.1 r.2.1).2.1 := sortPerm_antitone (colNormsT r.1)
  have hdiag : ∀ j, 0 < (finishT r.1 r.2.1).2.1 j →
      ((finishT r.1 r.2.1).1ᵀ * (finishT r.1 r.2.1).1) j j = 1 :=
    fun j hj => finishT_gram_diag _ _ hj
  have hoff : r.2.2.2 = true → ∀ i j, i ≠ j →
      |((finishT r.1 r.2.1).1ᵀ * (finishT r.1 r.2.1).1) i j| ≤ max tol 0 :=
    fun hc i j hij => finishT_gram_off _ _ (iterateT_conv tol _ _ _ _ hc) hij
  refine ⟨horth, heq, hnn, hanti, ?_, hdiag, hoff, ?_⟩
  · intro j hj i
    rw [finishT_U_apply, ite_eq_left hj]
  · intro hc htol
    refine ⟨heq, horth, hnn, hanti, fun i j hi hj => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [hdiag i hi, Matrix.one_apply_eq]
    · have h := hoff hc i j hij
      rw [max_eq_right htol, abs_nonpos_iff] at h
      rw [h, Matrix.one_apply_ne hij]

end SciLean.Theory.LinearAlgebra.SVD
