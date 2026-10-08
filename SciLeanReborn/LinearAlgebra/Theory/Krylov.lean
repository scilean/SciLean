module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Krylov subspaces

The subspaces behind `LinearAlgebra.Arnoldi`, `LinearAlgebra.Lanczos` and the Krylov solvers.
Mathlib only: no NumLean, no `Impl`. Mathlib has no Krylov subspaces.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

/-- The Krylov subspace `Kₖ(A, b) = span {b, A b, …, Aᵏ⁻¹ b}` of dimension at most `k`, for a map
`A : E → E` on a real vector space `E` (used at `E := ℝ^[I]`, with `A` linear). `K₀ = 0`. -/
def krylov {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E → E) (b : E) (k : ℕ) :
    Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Fin k => A^[i] b)

end SciLeanReborn.LinearAlgebra
