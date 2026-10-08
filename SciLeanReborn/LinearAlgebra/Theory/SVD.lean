module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Singular value decompositions

The mathematical objects behind `LinearAlgebra.SVD`: the predicate `IsSVD` for a (thin) singular
value decomposition `A = U diag σ Vᵀ` and the truncation `svdTruncate` of Eckart–Young. Mathlib
only: no NumLean, no `Impl`.

Mathlib has the singular values of a linear map (`LinearMap.singularValues`,
`Analysis/InnerProductSpace/SingularValues.lean`) but no matrix factorization `A = U Σ Vᵀ`.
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
