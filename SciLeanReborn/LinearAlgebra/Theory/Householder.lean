module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Householder reflectors

The mathematical object behind the compact Householder QR of `LinearAlgebra.QR`. Mathlib only:
no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

/-- The Householder reflector `H = 1 - (2 / vᵀ v) v vᵀ` of a vector `v`: the reflection in the
hyperplane orthogonal to `v`. For `v = 0` the division by zero makes `H = 1` (in Lean,
`2 / 0 = 0`). -/
noncomputable def householderMatrix {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / dotProduct v v) • Matrix.vecMulVec v v

end SciLeanReborn.LinearAlgebra
