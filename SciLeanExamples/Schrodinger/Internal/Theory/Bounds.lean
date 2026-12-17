/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import SciLeanExamples.Schrodinger.Internal.Theory.PositiveGroundState
public import SciLeanExamples.Schrodinger.Internal.Theory.PeriodicCalculus

/-!
# Theory: bounds for a positive ground state

A continuous periodic function attains its minimum and is bounded. Hence a positive ground state has
a positive lower bound, an upper bound, and a bounded fourth derivative.

* `exists_forall_le_of_periodic`: a continuous periodic function attains its minimum.
* `exists_abs_le_of_periodic`: a continuous periodic function is bounded.
* `IsPosGroundState.exists_lower_bound`: a positive ground state is bounded below by a positive
  constant.
* `IsPosGroundState.exists_upper_bound`: a positive ground state is bounded above.
* `IsPosGroundState.exists_iteratedDeriv_four_le`: the fourth derivative is bounded.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

section

variable {V ρ f : ℝ → ℝ} {L : ℝ}

/-- A continuous periodic function attains its minimum. -/
theorem exists_forall_le_of_periodic (hf : Continuous f) (hp : Function.Periodic f L)
    (hL : 0 < L) : ∃ x₀, ∀ x, f x₀ ≤ f x := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hL.le) hf.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ hL x
  rw [hxy]
  exact hx₀ ⟨hy.1, hy.2.le⟩

/-- A continuous periodic function is bounded. -/
theorem exists_abs_le_of_periodic (hf : Continuous f) (hp : Function.Periodic f L)
    (hL : 0 < L) : ∃ C, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hL.ne' hf).exists_norm_le
  exact ⟨C, fun x => by simpa using hC (f x) ⟨x, rfl⟩⟩

/-- A positive ground state is bounded below by a positive constant. -/
theorem IsPosGroundState.exists_lower_bound (hρ : IsPosGroundState V L ρ) (hL : 0 < L) :
    ∃ c₀, 0 < c₀ ∧ ∀ x, c₀ ≤ ρ x := by
  obtain ⟨x₀, hx₀⟩ := exists_forall_le_of_periodic
    (hρ.contDiff.continuous) hρ.periodic hL
  exact ⟨ρ x₀, hρ.pos x₀, hx₀⟩

/-- A positive ground state is bounded above. -/
theorem IsPosGroundState.exists_upper_bound (hρ : IsPosGroundState V L ρ) (hL : 0 < L) :
    ∃ c₁, ∀ x, ρ x ≤ c₁ := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_periodic hρ.contDiff.continuous hρ.periodic hL
  exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-- The fourth derivative of a positive ground state is bounded. -/
theorem IsPosGroundState.exists_iteratedDeriv_four_le (hρ : IsPosGroundState V L ρ)
    (hL : 0 < L) : ∃ M, ∀ y, |iteratedDeriv 4 ρ y| ≤ M :=
  exists_abs_le_of_periodic (hρ.contDiff.continuous_iteratedDeriv 4 le_rfl)
    (periodic_iteratedDeriv hρ.periodic 4) hL

end

end SciLean.Theory.Examples.Schrodinger
