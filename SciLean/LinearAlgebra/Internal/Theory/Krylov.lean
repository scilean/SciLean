/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Krylov subspaces

The subspaces behind `LinearAlgebra.Arnoldi`, `LinearAlgebra.Lanczos` and the Krylov solvers,
and the energy norm in which conjugate gradients is optimal. Mathlib only: no NumLean, no `Impl`.
Mathlib has no Krylov subspaces and no energy norm.

Lemmas on `krylov`: `krylov_zero`, `krylov_mono` (monotone in `k`), `krylov_succ`
(`K_{k+1} = K_k ⊔ span {Aᵏ b}`), `mem_krylov_self`, `mem_krylov_iterate`,
`map_mem_krylov_succ` (a linear `A` maps `K_k` into `K_{k+1}`) and `krylov_eq_of_invariant` (once
`A` maps `K_m` into itself, the Krylov spaces stop growing).
-/

@[expose] public section

namespace SciLean.LinearAlgebra

/-- The Krylov subspace `Kₖ(A, b) = span {b, A b, …, Aᵏ⁻¹ b}` of dimension at most `k`, for a map
`A : E → E` on a real vector space `E` (used at `E := ℝ^[I]`, with `A` linear). `K₀ = 0`. -/
def krylov {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E → E) (b : E) (k : ℕ) :
    Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i : Fin k => A^[i] b)

/-- The energy norm (`A`-norm) `‖x‖_A = √⟪x, A x⟫` of a symmetric positive definite `A` on a real
vector space with an inner product `Inner ℝ E` (an inner product space, or a state type `X` with
NumLean's `AdjointSpace ℝ X`). For an `A` that is not positive semidefinite, the square root makes
it `0` where `⟪x, A x⟫ < 0`. -/
noncomputable def energyNorm {E : Type*} [AddCommGroup E] [Module ℝ E] [Inner ℝ E]
    (A : E →ₗ[ℝ] E) (x : E) : ℝ :=
  Real.sqrt (inner ℝ x (A x))

section Lemmas

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : E → E} {b : E}

/-- `K₀(A, b) = 0`.
Proof: routine (the generating family is indexed by `Fin 0`). -/
theorem krylov_zero : krylov A b 0 = ⊥ := by
  simp [krylov]

/-- `Aⁱ b ∈ Kₖ(A, b)` for `i < k`.
Proof: routine (`Submodule.subset_span`). -/
theorem mem_krylov_iterate {k i : ℕ} (hi : i < k) : A^[i] b ∈ krylov A b k :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- `b ∈ Kₖ₊₁(A, b)`.
Proof: routine (`mem_krylov_iterate` at `i = 0`). -/
theorem mem_krylov_self (k : ℕ) : b ∈ krylov A b (k + 1) :=
  mem_krylov_iterate (A := A) (b := b) (Nat.succ_pos k)

/-- The Krylov spaces grow with `k`: `Kₖ ≤ Kₗ` for `k ≤ l`.
Proof: routine (`Submodule.span_le`, `mem_krylov_iterate`). -/
theorem krylov_mono {k l : ℕ} (h : k ≤ l) : krylov A b k ≤ krylov A b l := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact mem_krylov_iterate (lt_of_lt_of_le i.2 h)

/-- `Kₖ₊₁(A, b) = Kₖ(A, b) ⊔ span {Aᵏ b}`.
Proof: routine (`le_antisymm`; every generator `Aⁱ b`, `i < k + 1`, has `i < k` or `i = k`). -/
theorem krylov_succ (k : ℕ) : krylov A b (k + 1) = krylov A b k ⊔ Submodule.span ℝ {A^[k] b} := by
  refine le_antisymm ?_ (sup_le (krylov_mono (Nat.le_succ k)) ?_)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < k
    · exact Submodule.mem_sup_left (mem_krylov_iterate hi)
    · have : (i : ℕ) = k := by have := i.2; omega
      show A^[(i : ℕ)] b ∈ _
      rw [this]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · refine Submodule.span_le.mpr ?_
    rintro _ rfl
    exact mem_krylov_iterate (Nat.lt_succ_self k)

/-- A linear `A` maps `Kₖ(A, b)` into `Kₖ₊₁(A, b)`.
Proof: routine (`Submodule.map_span_le`: `A (Aⁱ b) = Aⁱ⁺¹ b`, `Function.iterate_succ_apply'`). -/
theorem map_mem_krylov_succ (A : E →ₗ[ℝ] E) (b : E) {k : ℕ} {x : E}
    (hx : x ∈ krylov (A : E → E) b k) : A x ∈ krylov (A : E → E) b (k + 1) := by
  have h : (krylov (A : E → E) b k).map A ≤ krylov (A : E → E) b (k + 1) := by
    refine (Submodule.map_span_le A _ _).mpr ?_
    rintro _ ⟨i, rfl⟩
    have := mem_krylov_iterate (A := (A : E → E)) (b := b) (Nat.succ_lt_succ i.2)
    rwa [Function.iterate_succ_apply'] at this
  exact h (Submodule.mem_map_of_mem hx)

/-- If `A` maps `Kₘ(A, b)` into itself, `1 ≤ m`, then `Kⱼ(A, b) = Kₘ(A, b)` for all `j ≥ m`: the
Krylov space is invariant and stops growing.
Proof: routine (`Aⁱ b ∈ Kₘ` for every `i` by induction, from `b ∈ Kₘ` and the invariance; then
`Submodule.span_le` and `krylov_mono`). -/
theorem krylov_eq_of_invariant {m : ℕ} (hm : 1 ≤ m)
    (hinv : ∀ x ∈ krylov A b m, A x ∈ krylov A b m) {j : ℕ} (hj : m ≤ j) :
    krylov A b j = krylov A b m := by
  have hall : ∀ i, A^[i] b ∈ krylov A b m := by
    intro i
    induction i with
    | zero => exact mem_krylov_iterate (A := A) (b := b) hm
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  refine le_antisymm ?_ (krylov_mono hj)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact hall i

end Lemmas

end SciLean.LinearAlgebra
