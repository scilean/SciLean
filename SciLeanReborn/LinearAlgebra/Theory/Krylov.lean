module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Krylov subspaces

The subspaces behind `LinearAlgebra.Arnoldi`, `LinearAlgebra.Lanczos` and the Krylov solvers,
and the energy norm in which conjugate gradients is optimal. Mathlib only: no NumLean, no `Impl`.
Mathlib has no Krylov subspaces and no energy norm.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

/-- The Krylov subspace `Kₖ(A, b) = span {b, A b, …, Aᵏ⁻¹ b}` of dimension at most `k`, for a map
`A : E → E` on a real vector space `E` (used at `E := ℝ^[I]`, with `A` linear). `K₀ = 0`. -/
def krylov {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E → E) (b : E) (k : ℕ) :
    Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Fin k => A^[i] b)

/-- The energy norm (`A`-norm) `‖x‖_A = √⟪x, A x⟫` of a symmetric positive definite `A` on a real
inner product space (used at `E := ℝ^[I]`). For an `A` that is not positive semidefinite, the
square root makes it `0` where `⟪x, A x⟫ < 0`. -/
noncomputable def energyNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (x : E) : ℝ :=
  Real.sqrt (inner ℝ x (A x))

end SciLeanReborn.LinearAlgebra
