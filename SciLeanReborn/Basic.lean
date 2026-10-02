module

public import NumLean

/-!
# SciLeanReborn: basic setup

Placeholder module of the project skeleton. Phase 1 of `ai/notes/scilean_reborn_plan.md`
replaces it by `SciLeanReborn/Core/*`.

Conventions (see `ai/notes/design.md`): implementations are generic over the scalar
`{R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]` and run at `Float`; specifications are stated
on Mathlib types (`ℝ`, `EuclideanSpace ℝ (Fin n)`, `Matrix`).
-/

@[expose] public section

namespace SciLeanReborn

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Smoke test of the toolchain: `∑ᵢ xᵢ²` of a NumLean vector, generic in the scalar. -/
def sumSq {n : ℕ} (x : R^[n]) : R := x.dot x

end SciLeanReborn
