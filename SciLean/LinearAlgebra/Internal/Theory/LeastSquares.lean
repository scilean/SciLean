/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.QR
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Least squares by QR

Mathlib only: no NumLean, no `Impl`. Residuals are measured by `r ⬝ᵥ r`, never by the norm of
`Fin m → ℝ` (the sup norm).

For `A : Matrix (Fin m) (Fin n) ℝ`, `b` and `x`, the normal equations `Aᵀ (A x - b) = 0` make `x`
a minimizer of the squared residual (`sq_eq_of_normal`: the Pythagorean identity,
`isMin_of_normal`), the unique one when `A *ᵥ` is injective (`eq_of_normal_of_injective`).
`normal_of_qr`: if `A = Q R` with `Qᵀ Q = 1` and `R x = Qᵀ b`, then `x` satisfies the normal
equations. `injective_iff_diag_ne_zero`: for such a thin QR with `R` upper triangular,
`A *ᵥ` is injective iff the diagonal of `R` has no zero (the rank test of `lstsq`);
`not_injective_of_lt`: a wide matrix is never injective. `exists_normal_of_injective` and
`exists_unique_min` give the minimizer for full column rank through `Theory…QR.exists_qr`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.LeastSquares

open Matrix

variable {m n : ℕ}

/-- A dot product of a vector with itself is nonnegative.
Proof: routine (sum of squares). -/
theorem dotProduct_self_nonneg' {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The normal equations `Aᵀ (A x - b) = 0` give the Pythagorean identity: for every `y`,
`|A y - b|² = |A x - b|² + |A (y - x)|²` (squares as dot products).
Proof: routine (`A y - b = (A x - b) + A (y - x)`, and the cross term `(A x - b) ⬝ᵥ A (y - x) =
(Aᵀ (A x - b)) ⬝ᵥ (y - x) = 0`). -/
theorem sq_eq_of_normal {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ (A *ᵥ x - b) = 0) (y : Fin n → ℝ) :
    (A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b) =
      (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) + (A *ᵥ (y - x)) ⬝ᵥ (A *ᵥ (y - x)) := by
  have hy : A *ᵥ y - b = (A *ᵥ x - b) + A *ᵥ (y - x) := by
    rw [Matrix.mulVec_sub]; abel
  have hc : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ (y - x)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx]
    simp
  rw [hy, add_dotProduct, dotProduct_add, dotProduct_add, hc, dotProduct_comm (A *ᵥ (y - x)), hc]
  ring

/-- A solution of the normal equations minimizes the squared residual.
Proof: routine (`sq_eq_of_normal` and the nonnegativity of the second term). -/
theorem isMin_of_normal {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ (A *ᵥ x - b) = 0) (y : Fin n → ℝ) :
    (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) ≤ (A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b) := by
  rw [sq_eq_of_normal hx y]
  linarith [dotProduct_self_nonneg' (A *ᵥ (y - x))]

/-- With `A *ᵥ` injective, a vector `y` whose squared residual is at most that of a solution `x`
of the normal equations equals `x`: the minimizer is unique.
Proof: routine (`sq_eq_of_normal` gives `|A (y - x)|² ≤ 0`, so `A (y - x) = 0`, so `y = x`). -/
theorem eq_of_normal_of_injective {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ (A *ᵥ x - b) = 0) (hA : Function.Injective A.mulVec) {y : Fin n → ℝ}
    (hy : (A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b) ≤ (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) : y = x := by
  have h := sq_eq_of_normal hx y
  have h0 : (A *ᵥ (y - x)) ⬝ᵥ (A *ᵥ (y - x)) = 0 :=
    le_antisymm (by linarith) (dotProduct_self_nonneg' _)
  have h1 : A *ᵥ (y - x) = 0 := dotProduct_self_eq_zero.mp h0
  have h2 : y - x = 0 := hA (by rw [h1, Matrix.mulVec_zero])
  exact sub_eq_zero.mp h2

/-- Among the minimizers of the squared residual, a solution `x` of the normal equations that lies
in the row space of `A` (`x = Aᵀ z`) has the least norm: every `y` whose squared residual is at
most that of `x` has `x ⬝ᵥ x ≤ y ⬝ᵥ y`.
Proof: routine (`sq_eq_of_normal` gives `A (y - x) = 0`; then `x ⬝ᵥ (y - x) = z ⬝ᵥ A (y - x) = 0`
and the Pythagorean identity `y ⬝ᵥ y = x ⬝ᵥ x + (y - x) ⬝ᵥ (y - x)`). -/
theorem minNorm_of_normal_of_eq_transpose_mulVec {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x y : Fin n → ℝ} {z : Fin m → ℝ}
    (hx : Aᵀ *ᵥ (A *ᵥ x - b) = 0) (hxz : x = Aᵀ *ᵥ z)
    (hy : (A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b) ≤ (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) :
    x ⬝ᵥ x ≤ y ⬝ᵥ y := by
  have h := sq_eq_of_normal hx y
  have h0 : (A *ᵥ (y - x)) ⬝ᵥ (A *ᵥ (y - x)) = 0 :=
    le_antisymm (by linarith) (dotProduct_self_nonneg' _)
  have h1 : A *ᵥ (y - x) = 0 := dotProduct_self_eq_zero.mp h0
  have h2 : x ⬝ᵥ (y - x) = 0 := by
    have e : (Aᵀ *ᵥ z) ⬝ᵥ (y - x) = z ⬝ᵥ (A *ᵥ (y - x)) := by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [← hxz] at e
    rw [e, h1, dotProduct_zero]
  have h3 : y ⬝ᵥ y = x ⬝ᵥ x + 2 * (x ⬝ᵥ (y - x)) + (y - x) ⬝ᵥ (y - x) := by
    have e : y = x + (y - x) := by abel
    conv_lhs => rw [e]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (y - x) x]
    ring
  rw [h3, h2]
  linarith [dotProduct_self_nonneg' (y - x)]

/-- A thin QR factorization turns the triangular system `R x = Qᵀ b` into the normal equations:
`A = Q R` with `Qᵀ Q = 1` and `R x = Qᵀ b` give `Aᵀ (A x - b) = 0`.
Proof: routine (`A x = Q (R x) = Q Qᵀ b` and `Aᵀ = Rᵀ Qᵀ`, so
`Aᵀ (A x - b) = Rᵀ (Qᵀ Q (R x) - Qᵀ b) = Rᵀ (R x - Qᵀ b) = 0`). -/
theorem normal_of_qr {A Q : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} (hQ : Qᵀ * Q = 1) (hA : Q * R = A)
    (hx : R *ᵥ x = Qᵀ *ᵥ b) : Aᵀ *ᵥ (A *ᵥ x - b) = 0 := by
  subst hA
  have h1 : (Q * R)ᵀ * (Q * R) = Rᵀ * R := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
  have h2 : (Q * R)ᵀ *ᵥ b = Rᵀ *ᵥ (Qᵀ *ᵥ b) := by
    rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
  have h3 : (Rᵀ * R) *ᵥ x = Rᵀ *ᵥ (R *ᵥ x) := by rw [Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, h2, h3, hx, sub_self]

/-- A matrix with a thin QR factorization is injective iff the diagonal of `R` has no zero.
Proof: routine (`Q *ᵥ` is injective as `Qᵀ Q = 1`, so `A *ᵥ` is injective iff `R *ᵥ` is, iff
`R` is a unit (`Matrix.mulVec_injective_iff_isUnit`), iff `det R = ∏ R i i ≠ 0` for a triangular
`R`). -/
theorem injective_iff_diag_ne_zero {A Q : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (hA : Q * R = A) (hR : R.IsUpperTriangular) :
    Function.Injective A.mulVec ↔ ∀ i, R i i ≠ 0 := by
  have hQi : Function.Injective Q.mulVec := by
    intro u v h
    have := congrArg (Qᵀ.mulVec) h
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec,
      Matrix.one_mulVec] at this
  have hcomp : A.mulVec = Q.mulVec ∘ R.mulVec := by
    funext v
    simp [← hA, Matrix.mulVec_mulVec]
  have h1 : Function.Injective A.mulVec ↔ Function.Injective R.mulVec := by
    rw [hcomp]
    exact ⟨fun h => Function.Injective.of_comp h, fun h => hQi.comp h⟩
  rw [h1, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hR, Finset.prod_ne_zero_iff]
  simp

/-- A wide matrix (`m < n`) is never injective.
Proof: routine (`LinearMap.finrank_le_finrank_of_injective` for `Matrix.mulVecLin A` gives
`n ≤ m`). -/
theorem not_injective_of_lt (A : Matrix (Fin m) (Fin n) ℝ) (h : m < n) :
    ¬ Function.Injective A.mulVec := by
  intro hA
  have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin A) hA
  simp only [Module.finrank_fin_fun] at this
  omega

/-- For full column rank there is a solution of the normal equations.
Proof: routine (`exists_qr`, then `R` is a unit by `injective_iff_diag_ne_zero`, so
`R x = Qᵀ b` is solvable, and `normal_of_qr`). -/
theorem exists_normal_of_injective {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : Fin m → ℝ) :
    ∃ x, Aᵀ *ᵥ (A *ᵥ x - b) = 0 := by
  have hnm : n ≤ m := by
    by_contra h
    exact not_injective_of_lt A (not_le.mp h) hA
  obtain ⟨Q, R, hQR, hQ, hR⟩ := SciLean.Theory.LinearAlgebra.QR.exists_qr A hnm
  have hd := (injective_iff_diag_ne_zero hQ hQR hR).mp hA
  have hRi : Function.Injective R.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hR,
        Finset.prod_ne_zero_iff]
      simpa using hd)
  have hsurj : Function.Surjective R.mulVec :=
    (Matrix.mulVec_surjective_iff_isUnit).mpr (Matrix.mulVec_injective_iff_isUnit.mp hRi)
  obtain ⟨x, hx⟩ := hsurj (Qᵀ *ᵥ b)
  exact ⟨x, normal_of_qr hQ hQR hx⟩

/-- For full column rank the minimizer of the squared residual exists and is unique.
Proof: routine (`exists_normal_of_injective`, `isMin_of_normal`, `eq_of_normal_of_injective`). -/
theorem exists_unique_min {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (b : Fin m → ℝ) :
    ∃! x, ∀ y, (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) ≤ (A *ᵥ y - b) ⬝ᵥ (A *ᵥ y - b) := by
  obtain ⟨x, hx⟩ := exists_normal_of_injective hA b
  refine ⟨x, isMin_of_normal hx, fun y hy => ?_⟩
  exact eq_of_normal_of_injective hx hA (hy x)

end SciLean.Theory.LinearAlgebra.LeastSquares
