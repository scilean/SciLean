/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.SVD
public import SciLean.LinearAlgebra.Internal.Theory.LeastSquares

/-!
# Theory: minimum-norm least squares through the pseudoinverse of an `IsSVD`

Mathlib only: no NumLean, no `Impl`. `pinvSolve U σ V thr b = V c` with
`cᵢ = (Uᵀ b)ᵢ / σᵢ` if `0 < σᵢ ∧ thr < σᵢ` and `0` otherwise: what
`Impl.LinearAlgebra.lstsqMinNorm` computes, with `thr = rcond σ₀` (`V Σ⁺ Uᵀ b` over the kept
singular values). For `thr ≤ 0` every positive `σᵢ` is kept, and for `A = U diag σ Vᵀ` (`IsSVD`):

* `IsSVD.normal_pinvSolve`: `Aᵀ (A x - b) = 0`, the normal equations (`Uᵀ U` is the identity on
  the columns with `σᵢ > 0`);
* `IsSVD.pinvSolve_eq_transpose_mulVec`: `x = Aᵀ z`, with `z = U e`, `eᵢ = cᵢ / σᵢ`: `x` lies in
  the row space of `A`;
* `IsSVD.pinvSolve_isMinNorm`: `x` minimizes `|A y - b|²` (`isMin_of_normal`), and every other
  minimizer `y` has `x ⬝ x ≤ y ⬝ y` (`minNorm_of_normal_of_eq_transpose_mulVec`).
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.SVD

open Matrix SciLean.LinearAlgebra

variable {m n : ℕ}

/-- The pseudoinverse solution `V Σ⁺ Uᵀ b` over the singular values kept by the rank test
`0 < σᵢ ∧ thr < σᵢ`: `V *ᵥ c` with `cᵢ = (Uᵀ b)ᵢ / σᵢ` for the kept `i` and `cᵢ = 0` otherwise.
Proof: not applicable (definition). -/
noncomputable def pinvSolve (U : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (thr : ℝ) (b : Fin m → ℝ) : Fin n → ℝ :=
  V *ᵥ fun i => if 0 < σ i ∧ thr < σ i then (Uᵀ *ᵥ b) i / σ i else 0

/-- For `thr ≤ 0` the rank test keeps exactly the positive singular values.
Proof: routine (`0 < σᵢ` gives `thr ≤ 0 < σᵢ`). -/
theorem keep_iff {σ : Fin n → ℝ} {thr : ℝ} (hthr : thr ≤ 0) (i : Fin n) :
    (0 < σ i ∧ thr < σ i) ↔ 0 < σ i :=
  ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt hthr h⟩⟩

/-- `Uᵀ U` is the identity on the columns with a positive singular value: for `σᵢ > 0` and a vector
`e` that vanishes where `σⱼ ≤ 0`, `((Uᵀ U) e)ᵢ = eᵢ`.
Proof: routine (`IsSVD.orthonormal`: the sum has the single nonzero term `j = i`). -/
theorem IsSVD.UtU_mulVec {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (e : Fin n → ℝ)
    (he : ∀ j, ¬ 0 < σ j → e j = 0) (i : Fin n) (hi : 0 < σ i) :
    ((Uᵀ * U) *ᵥ e) i = e i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · rw [h.orthonormal i i hi hi, Matrix.one_apply_eq, one_mul]
  · intro j _ hji
    by_cases hj : 0 < σ j
    · rw [h.orthonormal i j hi hj, Matrix.one_apply_ne (Ne.symm hji), zero_mul]
    · rw [he j hj, mul_zero]
  · intro hh; exact absurd (Finset.mem_univ _) hh

/-- `V` orthogonal gives `Vᵀ V = 1`.
Proof: routine (`Matrix.mem_orthogonalGroup_iff'`). -/
theorem IsSVD.transpose_mul_eq_one {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) : Vᵀ * V = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.orthogonal
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this

/-- The pseudoinverse solution solves the normal equations for `thr ≤ 0`: `Aᵀ (A x - b) = 0`.
Proof: routine (`A x = U (σ c)` and `Aᵀ = V diag σ Uᵀ`; the component `i` of
`diag σ (Uᵀ U (σ c) - Uᵀ b)` is `0` for `σᵢ > 0` by `IsSVD.UtU_mulVec` and `σᵢ cᵢ = (Uᵀ b)ᵢ`,
and `σᵢ = 0` otherwise). -/
theorem IsSVD.normal_pinvSolve {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) {thr : ℝ} (hthr : thr ≤ 0)
    (b : Fin m → ℝ) :
    Aᵀ *ᵥ (A *ᵥ pinvSolve U σ V thr b - b) = 0 := by
  have hV : Vᵀ * V = 1 := IsSVD.transpose_mul_eq_one h
  set c : Fin n → ℝ := fun i => if 0 < σ i ∧ thr < σ i then (Uᵀ *ᵥ b) i / σ i else 0 with hc
  set s : Fin n → ℝ := fun j => σ j * c j with hs
  have hAx : A *ᵥ pinvSolve U σ V thr b = U *ᵥ s := by
    unfold pinvSolve
    rw [h.eq, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
      ← mulVec_mulVec]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
  have hAt : Aᵀ = V * diagonal σ * Uᵀ := by
    rw [h.eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hs0 : ∀ j, ¬ 0 < σ j → s j = 0 := fun j hj => by
    simp [hs, hc, hj]
  have key : ∀ i, σ i * ((Uᵀ *ᵥ (U *ᵥ s - b)) i) = 0 := by
    intro i
    rcases (h.nonneg i).lt_or_eq with hi | hi
    · have h1 : (Uᵀ *ᵥ (U *ᵥ s)) i = s i := by
        rw [mulVec_mulVec]
        exact IsSVD.UtU_mulVec h s hs0 i hi
      have h2 : s i = (Uᵀ *ᵥ b) i := by
        simp only [hs, hc, (keep_iff hthr i).mpr hi, and_self, ↓reduceIte]
        rw [mul_div_cancel₀ _ hi.ne']
      rw [Matrix.mulVec_sub, Pi.sub_apply, h1, h2, sub_self, mul_zero]
    · rw [← hi, zero_mul]
  rw [hAx, hAt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have : diagonal σ *ᵥ (Uᵀ *ᵥ (U *ᵥ s - b)) = 0 := by
    funext i
    rw [Matrix.mulVec_diagonal]
    exact key i
  rw [this, Matrix.mulVec_zero]

/-- The pseudoinverse solution lies in the row space of `A`: `x = Aᵀ z`. This holds for every
threshold (the vector `c` is supported on the positive `σᵢ`); the hypothesis `thr ≤ 0` is not used
and is kept for the uniform interface with `IsSVD.normal_pinvSolve`.
Proof: routine (`z = U e` with `eᵢ = cᵢ / σᵢ` for `σᵢ > 0`; `Aᵀ z = V diag σ (Uᵀ U e)` and
`σᵢ ((Uᵀ U) e)ᵢ = σᵢ eᵢ = cᵢ` by `IsSVD.UtU_mulVec`, also for `σᵢ = 0` where `cᵢ = 0`). -/
theorem IsSVD.pinvSolve_eq_transpose_mulVec {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) {thr : ℝ} (_hthr : thr ≤ 0)
    (b : Fin m → ℝ) : ∃ z, pinvSolve U σ V thr b = Aᵀ *ᵥ z := by
  set c : Fin n → ℝ := fun i => if 0 < σ i ∧ thr < σ i then (Uᵀ *ᵥ b) i / σ i else 0 with hc
  set e : Fin n → ℝ := fun j => if 0 < σ j then c j / σ j else 0 with he
  have hAt : Aᵀ = V * diagonal σ * Uᵀ := by
    rw [h.eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  refine ⟨U *ᵥ e, ?_⟩
  have he0 : ∀ j, ¬ 0 < σ j → e j = 0 := fun j hj => by simp [he, hj]
  have key : diagonal σ *ᵥ (Uᵀ *ᵥ (U *ᵥ e)) = c := by
    funext i
    rw [Matrix.mulVec_diagonal, mulVec_mulVec]
    rcases (h.nonneg i).lt_or_eq with hi | hi
    · rw [IsSVD.UtU_mulVec h e he0 i hi]
      simp only [he, hi, ↓reduceIte]
      rw [mul_div_cancel₀ _ hi.ne']
    · have : ¬ 0 < σ i := by rw [← hi]; exact lt_irrefl _
      have hci : c i = 0 := by simp [hc, this]
      rw [hci, ← hi, zero_mul]
  unfold pinvSolve
  rw [hAt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, key]

/-- For `thr ≤ 0` the pseudoinverse solution minimizes the squared residual, and every other
minimizer has at least its norm.
Proof: routine (`IsSVD.normal_pinvSolve` with `isMin_of_normal`;
`IsSVD.pinvSolve_eq_transpose_mulVec` with `minNorm_of_normal_of_eq_transpose_mulVec`). -/
theorem IsSVD.pinvSolve_isMinNorm {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) {thr : ℝ} (hthr : thr ≤ 0)
    (b : Fin m → ℝ) :
    (∀ y : Fin n → ℝ,
      (A *ᵥ pinvSolve U σ V thr b - b) ⬝ᵥ (A *ᵥ pinvSolve U σ V thr b - b) ≤
        (A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b)) ∧
    ∀ y : Fin n → ℝ,
      (A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b) ≤
          (A *ᵥ pinvSolve U σ V thr b - b) ⬝ᵥ (A *ᵥ pinvSolve U σ V thr b - b) →
        pinvSolve U σ V thr b ⬝ᵥ pinvSolve U σ V thr b ≤ y ⬝ᵥ y := by
  have hx := IsSVD.normal_pinvSolve h hthr b
  obtain ⟨z, hz⟩ := IsSVD.pinvSolve_eq_transpose_mulVec h hthr b
  exact ⟨fun y => SciLean.Theory.LinearAlgebra.LeastSquares.isMin_of_normal hx y,
    fun y hy => SciLean.Theory.LinearAlgebra.LeastSquares.minNorm_of_normal_of_eq_transpose_mulVec
      hx hz hy⟩

end SciLean.Theory.LinearAlgebra.SVD
