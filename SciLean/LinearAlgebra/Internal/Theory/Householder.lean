/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Real.Basic

/-!
# Householder reflectors

The mathematical object behind the compact Householder QR of `LinearAlgebra.QR`. Mathlib only:
no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

/-- The Householder reflector `H = 1 - (2 / vᵀ v) v vᵀ` of a vector `v`: the reflection in the
hyperplane orthogonal to `v`. For `v = 0` the division by zero makes `H = 1` (in Lean,
`2 / 0 = 0`). -/
noncomputable def householderMatrix {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / dotProduct v v) • Matrix.vecMulVec v v

end SciLean.LinearAlgebra

namespace SciLean.Theory.LinearAlgebra.Householder

open SciLean.LinearAlgebra Matrix

/-- The general reflector `1 - τ v vᵀ`, the LAPACK form `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` of the compact QR.
It is orthogonal exactly when `τ = 0` or `τ vᵀ v = 2` (see `reflector_mul_self`).
Proof: not applicable (definition). -/
noncomputable def reflector {n : ℕ} (τ : ℝ) (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - τ • Matrix.vecMulVec v v

/-- With `τ = 0` the reflector is the identity.
Proof: routine (`zero_smul`, `sub_zero`). -/
theorem reflector_zero_tau {n : ℕ} (v : Fin n → ℝ) : reflector 0 v = 1 := by
  simp [reflector]

/-- `householderMatrix` is the reflector with `τ = 2 / vᵀ v`.
Proof: routine (unfold both). -/
theorem householderMatrix_eq_reflector {n : ℕ} (v : Fin n → ℝ) :
    householderMatrix v = reflector (2 / (v ⬝ᵥ v)) v := rfl

/-- The reflector applied to a vector: `(1 - τ v vᵀ) x = x - (τ vᵀ x) v`.
Proof: routine (`Matrix.sub_mulVec`, `Matrix.vecMulVec_mulVec`). -/
theorem reflector_mulVec {n : ℕ} (τ : ℝ) (v x : Fin n → ℝ) :
    reflector τ v *ᵥ x = x - (τ * (v ⬝ᵥ x)) • v := by
  simp [reflector, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    mul_smul]

/-- The reflector is symmetric, for every `τ`.
Proof: routine (`Matrix.transpose_sub`, `Matrix.transpose_vecMulVec`). -/
theorem reflector_transpose {n : ℕ} (τ : ℝ) (v : Fin n → ℝ) :
    (reflector τ v)ᵀ = reflector τ v := by
  simp [reflector, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- The reflector is an involution when `τ = 0` or `τ vᵀ v = 2`.
Proof: routine (`(v vᵀ)² = (vᵀ v) v vᵀ` by `Matrix.vecMulVec_mul_vecMulVec`). -/
theorem reflector_mul_self {n : ℕ} {τ : ℝ} {v : Fin n → ℝ}
    (h : τ = 0 ∨ τ * (v ⬝ᵥ v) = 2) : reflector τ v * reflector τ v = 1 := by
  rcases h with rfl | h
  · simp [reflector_zero_tau]
  · simp only [reflector, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.vecMulVec_mul_vecMulVec, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.smul_apply]
    by_cases hij : i = j
    · subst hij
      linear_combination (τ * v i * v i) * h
    · linear_combination (τ * v i * v j) * h

/-- The reflector is orthogonal when `τ = 0` or `τ vᵀ v = 2`: `Hᵀ H = 1`.
Proof: routine (`reflector_transpose` and `reflector_mul_self`). -/
theorem reflector_orthogonal {n : ℕ} {τ : ℝ} {v : Fin n → ℝ}
    (h : τ = 0 ∨ τ * (v ⬝ᵥ v) = 2) : (reflector τ v)ᵀ * reflector τ v = 1 := by
  rw [reflector_transpose]; exact reflector_mul_self h

/-- The Householder reflector is symmetric.
Proof: routine (`reflector_transpose`). -/
theorem householderMatrix_transpose {n : ℕ} (v : Fin n → ℝ) :
    Matrix.transpose (householderMatrix v) = householderMatrix v :=
  reflector_transpose _ v

/-- The Householder reflector of a nonzero vector is orthogonal: `Hᵀ H = 1`.
Proof: routine (`reflector_orthogonal` with `τ = 2 / vᵀ v`, `vᵀ v ≠ 0`). -/
theorem householderMatrix_orthogonal {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    Matrix.transpose (householderMatrix v) * householderMatrix v = 1 := by
  have : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
  exact reflector_orthogonal (Or.inr (div_mul_cancel₀ _ this))

end SciLean.Theory.LinearAlgebra.Householder
