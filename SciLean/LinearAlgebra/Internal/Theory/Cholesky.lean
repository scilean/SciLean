/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theory: Cholesky factors of symmetric positive definite matrices

A Cholesky factor of `A` is a lower triangular `L` with a positive diagonal and `L * Lᵀ = A`.

* `posDef_of_factor`: `L * Lᵀ` is positive definite for such an `L` (`vecMul` by `L` is injective
  because `det L = ∏ L i i ≠ 0`).
* The row-oriented algorithm (`Impl.LinearAlgebra.Cholesky.factor`) as a recurrence: row `i` of `L`
  is `L i j = (A i j - ∑ k < j, L i k * L j k) / L j j` for `j < i`, then
  `L i i = √(pivot A L i)` with `pivot A L i = A i i - ∑ k < i, L i k ^ 2 > 0`, and `0` above the
  diagonal. `RowsInv A L m` says that the first `m` rows satisfy these equations.
* `factor_of_rowsInv`: for a symmetric `A`, all `n` rows give a lower triangular `L` with a
  positive diagonal and `L * Lᵀ = A`.
* `rowsInv_of_factor`: conversely, every Cholesky factor of `A` satisfies `RowsInv A L n`, because
  the equations are forced by `(L Lᵀ) i j = A i j` and the triangularity of `L`.
* `factor_unique`: two Cholesky factors of the same matrix are equal (strong induction on the rows,
  and in each row on the columns).

* `pivot_pos_of_posDef`: for a positive definite `A`, the pivot of every row of the recurrence is
  positive. With `ℓ` the new row before the diagonal and `y` the solution of `L_iᵀ y = ℓ` for the
  leading block `L_i` (invertible: lower triangular with a positive diagonal), the test vector
  `x = eᵢ - y` gives `xᵀ A x = pivot A L i`.
* `exists_factor`: every positive definite matrix has a Cholesky factor, the matrix `chol A` of
  the recurrence (`cholEntry`, well-founded recursion on the row and the column), which satisfies
  `RowsInv` in all rows by `pivot_pos_of_posDef` (`rowsInv_chol`).

Mathlib only: no NumLean.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Cholesky

open Matrix

variable {n : ℕ}

/-- The pivot of row `i`: the diagonal entry `A i i` minus the squares of the entries of row `i` of
`L` before the diagonal. -/
def pivot (A L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  A i i - ∑ k ∈ Finset.Iio i, L i k ^ 2

/-- The row-oriented Cholesky recurrence holds in the first `m` rows of `L`: for every row `i < m`
we have `L i j = (A i j - ∑ k < j, L i k * L j k) / L j j` for `j < i`, `0 < pivot A L i`,
`L i i = √(pivot A L i)`, and `L i j = 0` for `j > i`. -/
def RowsInv (A L : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Prop :=
  ∀ i : Fin n, (i : ℕ) < m →
    (∀ j, j < i → L i j = (A i j - ∑ k ∈ Finset.Iio j, L i k * L j k) / L j j) ∧
    0 < pivot A L i ∧ L i i = √(pivot A L i) ∧ ∀ j, i < j → L i j = 0

/-- The product `L Lᵀ` of a lower triangular `L` splits at the diagonal: for every `i`, `j`,
`(L Lᵀ) i j = ∑ k < j, L i k * L j k + L i j * L j j`, since `L j k = 0` for `k > j`.
Proof: routine (the sum over `k ≤ j`, `Finset.Iic` is `insert j (Finset.Iio j)`). -/
theorem mul_transpose_apply_of_lower {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (i j : Fin n) :
    (L * Lᵀ) i j = ∑ k ∈ Finset.Iio j, L i k * L j k + L i j * L j j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h : ∑ k, L i k * L j k = ∑ k ∈ Finset.Iic j, L i k * L j k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    have hjk : j < k := by simpa using hk
    rw [hL hjk, mul_zero]
  rw [h, ← Finset.insert_Iio, Finset.sum_insert (by simp), add_comm]

/-- A lower triangular `L` with a positive diagonal gives a positive definite `L * Lᵀ`.
Proof: routine (`Matrix.PosDef.mul_conjTranspose_self`; `ᴴ = ᵀ` over `ℝ`; `vecMul` by `L` is
injective because `det L = ∏ L i i ≠ 0`). -/
theorem posDef_of_factor {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (hd : ∀ i, 0 < L i i) : (L * Lᵀ).PosDef := by
  have hdet : L.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne'
  have hinj : Function.Injective L.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hdet))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self L hinj

/-- If the recurrence holds in all `n` rows and `A` is symmetric, then `L` is lower triangular
with a positive diagonal and `L * Lᵀ = A`.
Proof: routine (`mul_transpose_apply_of_lower`: for `j < i`, the row formula gives
`∑ k < j + L i j * L j j = A i j`; for `j = i`, `L i i ^ 2 = pivot`; for `i < j` use symmetry). -/
theorem factor_of_rowsInv {A L : Matrix (Fin n) (Fin n) ℝ} (h : RowsInv A L n) (hA : A.IsSymm) :
    L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = A := by
  have hrow := fun i : Fin n => h i i.2
  have hL : L.IsLowerTriangular := fun i j hij => (hrow i).2.2.2 j hij
  have hd : ∀ i, 0 < L i i := fun i => by
    rw [(hrow i).2.2.1]; exact Real.sqrt_pos.mpr (hrow i).2.1
  refine ⟨hL, hd, ?_⟩
  -- the entries on and below the diagonal
  have hlow : ∀ i j : Fin n, j ≤ i → (L * Lᵀ) i j = A i j := by
    intro i j hji
    rw [mul_transpose_apply_of_lower hL]
    rcases hji.lt_or_eq with hlt | rfl
    · rw [(hrow i).1 j hlt]
      have := (hd j).ne'
      field_simp
      ring
    · have hp := (hrow j).2.1
      have hs : L j j * L j j = pivot A L j := by
        rw [(hrow j).2.2.1]; exact Real.mul_self_sqrt hp.le
      simp only [pivot, sq] at hs
      linarith
  ext i j
  rcases le_total j i with hji | hij
  · exact hlow i j hji
  · have hsymm : (L * Lᵀ) i j = (L * Lᵀ) j i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsymm, hlow j i hij]
    exact hA.apply i j

/-- A Cholesky factor satisfies the recurrence in all rows: if `L` is lower triangular with a
positive diagonal and `L * Lᵀ = A`, then `RowsInv A L n`.
Proof: routine (`mul_transpose_apply_of_lower` solved for `L i j` and for `L i i`). -/
theorem rowsInv_of_factor {A L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (hd : ∀ i, 0 < L i i) (h : L * Lᵀ = A) : RowsInv A L n := by
  intro i _
  have hent := fun j => mul_transpose_apply_of_lower hL i j
  refine ⟨fun j hji => ?_, ?_, ?_, fun j hij => hL hij⟩
  · have h1 := hent j
    rw [h] at h1
    have := (hd j).ne'
    field_simp
    linarith
  · have h1 := hent i
    rw [h] at h1
    have : pivot A L i = L i i * L i i := by
      simp only [pivot, sq]
      linarith
    rw [this]
    exact mul_pos (hd i) (hd i)
  · have h1 := hent i
    rw [h] at h1
    have : pivot A L i = L i i * L i i := by
      simp only [pivot, sq]
      linarith
    rw [this, Real.sqrt_mul_self (hd i).le]

/-- The Cholesky factor is unique: two lower triangular matrices with positive diagonals and the
same product `L Lᵀ` are equal.
Proof: routine (`rowsInv_of_factor` for both; strong induction on the row `i`, and in row `i` on
the column `j`, since the entries of the recurrence depend only on earlier rows and earlier
columns of the same row). -/
theorem factor_unique {A L₁ L₂ : Matrix (Fin n) (Fin n) ℝ} (hL₁ : L₁.IsLowerTriangular)
    (hd₁ : ∀ i, 0 < L₁ i i) (h₁ : L₁ * L₁ᵀ = A) (hL₂ : L₂.IsLowerTriangular)
    (hd₂ : ∀ i, 0 < L₂ i i) (h₂ : L₂ * L₂ᵀ = A) : L₁ = L₂ := by
  have r₁ := fun i : Fin n => rowsInv_of_factor hL₁ hd₁ h₁ i i.2
  have r₂ := fun i : Fin n => rowsInv_of_factor hL₂ hd₂ h₂ i i.2
  ext i j
  induction i using WellFoundedLT.induction generalizing j with
  | _ i ih =>
    induction j using WellFoundedLT.induction with
    | _ j ihj =>
      rcases lt_trichotomy j i with hji | rfl | hij
      · rw [(r₁ i).1 j hji, (r₂ i).1 j hji, ih j hji j]
        congr 2
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [ihj k hkj, ih j hji k]
      · have hp : pivot A L₁ j = pivot A L₂ j := by
          simp only [pivot]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k < j := by simpa using hk
          rw [ihj k hkj]
        rw [(r₁ j).2.2.1, (r₂ j).2.2.1, hp]
      · rw [(r₁ i).2.2.2 j hij, (r₂ i).2.2.2 j hij]

/-! ### Existence for positive definite matrices -/

/-- The product of a vector `v` and row `s` of `L`, when row `s` vanishes after the diagonal,
splits at `s`: `∑ k, v k * L s k = ∑ k < s, v k * L s k + v s * L s s`.
Proof: routine (the sum over `k ≤ s`; `Finset.Iic` is `insert s (Finset.Iio s)`). -/
theorem sum_mul_row_of_zero {L : Matrix (Fin n) (Fin n) ℝ} {s : Fin n}
    (hs : ∀ k, s < k → L s k = 0) (v : Fin n → ℝ) :
    ∑ k, v k * L s k = ∑ k ∈ Finset.Iio s, v k * L s k + v s * L s s := by
  have h : ∑ k, v k * L s k = ∑ k ∈ Finset.Iic s, v k * L s k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    have hsk : s < k := by simpa using hk
    rw [hs k hsk, mul_zero]
  rw [h, ← Finset.insert_Iio, Finset.sum_insert (by simp), add_comm]

/-- The finished rows reproduce `A`: if the first `m` rows of `L` satisfy the recurrence for a
symmetric `A`, then `∑ k, L r k * L s k = A r s` for all rows `r, s < m`.
Proof: routine (`sum_mul_row_of_zero` for the smaller of `r` and `s`, then the row formula or
`L s s ^ 2 = pivot`; symmetry for the other case). -/
theorem sum_mul_eq_of_rowsInv {A L : Matrix (Fin n) (Fin n) ℝ} {m : ℕ} (hA : A.IsSymm)
    (hR : RowsInv A L m) {r s : Fin n} (hr : (r : ℕ) < m) (hs : (s : ℕ) < m) :
    ∑ k, L r k * L s k = A r s := by
  have key : ∀ r s : Fin n, (r : ℕ) < m → s ≤ r → ∑ k, L r k * L s k = A r s := by
    intro r s hr hsr
    have hsm : (s : ℕ) < m := lt_of_le_of_lt (Fin.le_def.mp hsr) hr
    obtain ⟨-, h2, h3, h4⟩ := hR s hsm
    have hss : 0 < L s s := by rw [h3]; exact Real.sqrt_pos.mpr h2
    rw [sum_mul_row_of_zero h4 (L r)]
    rcases hsr.lt_or_eq with hlt | rfl
    · rw [(hR r hr).1 s hlt]
      field_simp
      ring
    · have hsq : L s s * L s s = pivot A L s := by
        rw [h3]; exact Real.mul_self_sqrt h2.le
      simp only [pivot, sq] at hsq
      linarith
  rcases le_total s r with h | h
  · exact key r s hr h
  · rw [← hA.apply r s, ← key s r hs h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Every pivot of a positive definite matrix is positive: if the first `i` rows of `L` satisfy
the recurrence for `A` and the entries `L i j`, `j < i`, are given by the row formula, then
`0 < pivot A L i`.
Proof: routine. The matrix `M` with the rows `< i` of `L` and the rows `≥ i` of the identity is
lower triangular with a positive diagonal, so `Mᵀ y = ℓ` has a solution for `ℓ k = L i k`
(`k < i`, else `0`), and `y` vanishes from `i` on. With `L''` the rows `< i` of `L` and the row
`ℓ`, `A` agrees with `L'' L''ᵀ + pivot · eᵢ eᵢᵀ` on the indices `≤ i` (`sum_mul_eq_of_rowsInv`
and the row formula), and `L''ᵀ x = 0` for `x = eᵢ - y`. So `xᵀ A x = pivot`, which is positive
by `Matrix.PosDef.dotProduct_mulVec_pos`. -/
theorem pivot_pos_of_posDef {A L : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n)
    (hR : RowsInv A L i)
    (hrow : ∀ j, j < i → L i j = (A i j - ∑ k ∈ Finset.Iio j, L i k * L j k) / L j j) :
    0 < pivot A L i := by
  have hS : A.IsSymm := hA.isHermitian.isSymm
  have hpos : ∀ r : Fin n, r < i → 0 < L r r := fun r hr => by
    rw [(hR r hr).2.2.1]; exact Real.sqrt_pos.mpr (hR r hr).2.1
  have hz : ∀ r : Fin n, r < i → ∀ k, r < k → L r k = 0 := fun r hr k hk => (hR r hr).2.2.2 k hk
  -- the last row `ℓ` and the solution `y` of `Mᵀ y = ℓ`
  set ℓ : Fin n → ℝ := fun k => if k < i then L i k else 0 with hℓ
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r k => if r < i then L r k else if r = k then 1 else 0
  have hMl : M.IsLowerTriangular := by
    intro r k hrk
    have hrk' : r < k := hrk
    simp only [M, Matrix.of_apply]
    split_ifs with h1 h2
    · exact hz r h1 k hrk'
    · exact absurd h2 hrk'.ne
    · rfl
  have hMu : IsUnit Mᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
      Matrix.det_of_isLowerTriangular M hMl, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    simp only [M, Matrix.of_apply]
    split_ifs with h1
    · exact (hpos r h1).ne'
    · exact one_ne_zero
  obtain ⟨y, hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hMu ℓ
  have hyk : ∀ k, ∑ r, M r k * y r = ℓ k := fun k => by
    have := congrFun hy k
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
  have hy0 : ∀ k : Fin n, i ≤ k → y k = 0 := by
    intro k hk
    have h := hyk k
    rw [Finset.sum_eq_single k] at h
    · simpa [M, ℓ, not_lt.mpr hk] using h
    · intro r _ hrk
      by_cases h1 : r < i
      · simp [M, h1, hz r h1 k (lt_of_lt_of_le h1 hk)]
      · simp [M, h1, hrk]
    · simp
  have hy1 : ∀ k, ∑ r, (if r < i then L r k else 0) * y r = ℓ k := by
    intro k
    rw [← hyk k]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : r < i
    · simp [M, h1]
    · by_cases h2 : r = k
      · subst h2
        simp [M, h1, hy0 r (not_lt.mp h1)]
      · simp [M, h1, h2]
  -- the test vector
  let x : Fin n → ℝ := fun r => (if r = i then 1 else 0) - y r
  have hxi : x i = 1 := by simp [x, hy0 i le_rfl]
  have hx0 : ∀ r : Fin n, i < r → x r = 0 := fun r hr => by
    simp [x, hr.ne', hy0 r hr.le]
  have hx : x ≠ 0 := fun h => by
    have := congrFun h i
    rw [hxi] at this
    exact one_ne_zero this
  -- the factor of the indices `≤ i`
  let L'' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r k => if r < i then L r k else if r = i then ℓ k else 0
  have hLx : L''ᵀ *ᵥ x = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have e : ∀ r, L'' r k * x r =
        (if r = i then ℓ k else 0) - (if r < i then L r k else 0) * y r := by
      intro r
      simp only [L'', x, Matrix.of_apply]
      by_cases h1 : r < i
      · simp [h1, h1.ne]
      · by_cases h2 : r = i
        · subst h2; simp [hy0 r le_rfl]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      hy1 k]
    simp
  -- the row `i` against the finished rows
  have hrowi : ∀ s : Fin n, s < i → ∑ k, ℓ k * L s k = A i s := by
    intro s hs
    rw [sum_mul_row_of_zero (hz s hs) ℓ]
    have hss := (hpos s hs).ne'
    have e : ∑ k ∈ Finset.Iio s, ℓ k * L s k = ∑ k ∈ Finset.Iio s, L i k * L s k :=
      Finset.sum_congr rfl fun k hk => by
        simp [ℓ, lt_trans (Finset.mem_Iio.mp hk) hs]
    simp only [ℓ, hs, ↓reduceIte] at e ⊢
    rw [e, hrow s hs]
    field_simp
    ring
  have hsq : ∑ k, ℓ k * ℓ k = ∑ k ∈ Finset.Iio i, L i k ^ 2 := by
    have e : ∀ k, ℓ k * ℓ k = if k < i then L i k ^ 2 else 0 := fun k => by
      simp only [ℓ]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_filter]
    congr 1
    ext k
    simp
  -- `A` agrees with `L'' L''ᵀ + pivot · eᵢ eᵢᵀ` where `x` lives
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r s => if r = i ∧ s = i then pivot A L i else 0
  have hAB : ∀ r s, x r * A r s * x s = x r * (L'' * L''ᵀ + D) r s * x s := by
    intro r s
    by_cases hr : i < r
    · simp [hx0 r hr]
    by_cases hs : i < s
    · simp [hx0 s hs]
    congr 2
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rcases (not_lt.mp hr).lt_or_eq with hr' | rfl <;>
      rcases (not_lt.mp hs).lt_or_eq with hs' | hs'
    · simp only [L'', D, Matrix.of_apply, hr', hs', ↓reduceIte, hr'.ne, false_and, add_zero]
      exact (sum_mul_eq_of_rowsInv hS hR hr' hs').symm
    · subst hs'
      simp only [L'', D, Matrix.of_apply, hr', lt_irrefl, ↓reduceIte, hr'.ne, false_and,
        add_zero]
      rw [← hS.apply r s, ← hrowi r hr']
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · simp only [L'', D, Matrix.of_apply, hs', lt_irrefl, ↓reduceIte, hs'.ne, and_false,
        add_zero]
      exact (hrowi s hs').symm
    · subst hs'
      simp only [L'', D, Matrix.of_apply, lt_irrefl, ↓reduceIte, and_self]
      rw [hsq, pivot]
      ring
  have hq : star x ⬝ᵥ (A *ᵥ x) = pivot A L i := by
    have e1 : star x ⬝ᵥ (A *ᵥ x) = ∑ r, ∑ s, x r * A r s * x s := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have e2 : ∑ r, ∑ s, x r * (L'' * L''ᵀ + D) r s * x s = x ⬝ᵥ ((L'' * L''ᵀ + D) *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [e1, Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => hAB r s, e2,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hLx, Matrix.mulVec_zero, zero_add]
    simp only [dotProduct, Matrix.mulVec, D, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [hxi]
      · intro s _ hs; simp [hs]
      · simp
    · intro r _ hr; simp [hr]
    · simp
  rw [← hq]
  exact hA.dotProduct_mulVec_pos hx

/-- The entries of the Cholesky factor, by the row-oriented recurrence (well-founded recursion on
the row and then the column): `(A i j - ∑ k < j, L i k * L j k) / L j j` below the diagonal,
`√(A i i - ∑ k < i, L i k ^ 2)` on it, `0` above it. -/
noncomputable def cholEntry (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if j < i then
    (A i j - ∑ k ∈ (Finset.Iio j).attach, cholEntry A i k * cholEntry A j k) / cholEntry A j j
  else if i = j then
    √(A i i - ∑ k ∈ (Finset.Iio i).attach, cholEntry A i k ^ 2)
  else 0
termination_by ((i : ℕ), (j : ℕ))
decreasing_by
  all_goals first
    | (have := Finset.mem_Iio.mp k.2; rw [Fin.lt_def] at this; omega)
    | omega

/-- The matrix of `cholEntry`. -/
noncomputable def chol (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (cholEntry A)

/-- `chol A` below the diagonal is the row formula.
Proof: routine (unfold `cholEntry`; `Finset.sum_attach`). -/
theorem chol_of_lt (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (h : j < i) :
    chol A i j = (A i j - ∑ k ∈ Finset.Iio j, chol A i k * chol A j k) / chol A j j := by
  simp only [chol, Matrix.of_apply]
  rw [cholEntry]
  simp only [h, ↓reduceIte]
  rw [Finset.sum_attach (Finset.Iio j) fun k => cholEntry A i k * cholEntry A j k]

/-- `chol A` on the diagonal is `√(pivot A (chol A) i)`.
Proof: routine (unfold `cholEntry`; `Finset.sum_attach`). -/
theorem chol_diag (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    chol A i i = √(pivot A (chol A) i) := by
  simp only [chol, pivot, Matrix.of_apply]
  rw [cholEntry]
  simp only [lt_irrefl, ↓reduceIte]
  rw [Finset.sum_attach (Finset.Iio i) fun k => cholEntry A i k ^ 2]

/-- `chol A` vanishes above the diagonal.
Proof: routine (unfold `cholEntry`). -/
theorem chol_of_gt (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (h : i < j) : chol A i j = 0 := by
  simp only [chol, Matrix.of_apply]
  rw [cholEntry]
  simp only [not_lt.mpr h.le, h.ne, ↓reduceIte]

/-- For a positive definite `A`, `chol A` satisfies the row recurrence in the first `m` rows.
Proof: routine (induction on `m`; the new row has a positive pivot by `pivot_pos_of_posDef`, and
the other conditions are `chol_of_lt`, `chol_diag`, `chol_of_gt`). -/
theorem rowsInv_chol {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∀ m : ℕ, RowsInv A (chol A) m
  | 0 => fun i hi => absurd hi (Nat.not_lt_zero _)
  | m + 1 => by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact rowsInv_chol hA m i hi
    · have hR : RowsInv A (chol A) i := hi ▸ rowsInv_chol hA m
      exact ⟨fun j hj => chol_of_lt A hj,
        pivot_pos_of_posDef hA i hR fun j hj => chol_of_lt A hj, chol_diag A i,
        fun j hj => chol_of_gt A hj⟩

/-- Every positive definite matrix has a Cholesky factor: a lower triangular `L` with a positive
diagonal and `L * Lᵀ = A`. With `factor_unique` this is the existence and uniqueness of the
Cholesky factorization.
Proof: routine (`rowsInv_chol` for all `n` rows, then `factor_of_rowsInv`). -/
theorem exists_factor {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = A :=
  ⟨chol A, factor_of_rowsInv (rowsInv_chol hA n) hA.isHermitian.isSymm⟩

end SciLean.Theory.LinearAlgebra.Cholesky
