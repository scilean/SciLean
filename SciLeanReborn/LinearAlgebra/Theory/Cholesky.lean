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

Existence for a positive definite `A` is not in this file. Mathlib only: no NumLean.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.Cholesky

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
  rw [h, ← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]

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

end SciLeanReborn.Theory.LinearAlgebra.Cholesky
