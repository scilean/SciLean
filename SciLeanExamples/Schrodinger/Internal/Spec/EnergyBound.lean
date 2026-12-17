/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger.Internal.Spec.IterationBound
public import SciLeanExamples.Schrodinger.Internal.Spec.Discretization

/-!
# Schrödinger example: the energy error of the iterate

The computed energy differs from the ground-state energy by at most a constant times the squared
grid spacing, plus a constant times a power of a rate below one in the number of iterations. The
constants and the rate are the same on every fine enough grid.

* `exists_abs_energy_iterate_sub_groundEnergy_le_pow`: the bound, for every number of iterations
  including none.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundEnergy IsGroundState)
open SciLean.Theory.Examples.Schrodinger (exists_abs_le_of_periodic)

section

variable {V : ℝ → ℝ} {L : ℝ}

/-- The energy of the start vector of `iterate` (no iterations) is at most a bound of `V`. -/
theorem energy_iterate_zero_le {B : ℝ} (hB : ∀ x, |V x| ≤ B) (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    energy V L (iterate V L n 0) ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : NeZero n := ⟨hn.ne'⟩
  have h0 := energy_iterate_mul_eq V L 0 hL hn
  simp only [Nat.iterate] at h0
  have hv1 : ∀ i : Fin n, (Tensor.ofFn fun _ : Fin n => (1 : ℝ) : ℝ^[n])[i] = 1 := fun i => by
    rw [Tensor.Lemmas.getElem_ofFn]
  have hH : ∀ i : Fin n, (applyH (nodeValues V L n) (L / (n : ℝ))
      (Tensor.ofFn fun _ : Fin n => (1 : ℝ) : ℝ^[n]))[i] = V ((i.1 : ℝ) * L / (n : ℝ)) := by
    intro i
    rw [applyH_getElem, SciLean.Spec.FinDiff.laplacian1D_periodic_get, nodeValues_getElem, hv1]
    simp only [SciLean.Theory.FinDiff.periodicSecondDiff, hv1]
    ring
  simp only [hv1, hH, one_pow, mul_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h0
  have hsum : ∑ i : Fin n, V ((i.1 : ℝ) * L / (n : ℝ)) ≤ n * B := by
    calc ∑ i : Fin n, V ((i.1 : ℝ) * L / (n : ℝ)) ≤ ∑ _i : Fin n, B :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hB _)
      _ = n * B := by simp
  have : energy V L (iterate V L n 0) * n ≤ B * n := by linarith
  exact le_of_mul_le_mul_right this hn'

end

section

variable {V : ℝ → ℝ} {L : ℝ}

/-- The energy error of the iterate: for a smooth `L`-periodic potential `V` with a ground state,
there are constants `C` and `K`, a rate `0 ≤ q < 1` and a grid size `n₀` such that for every grid
with `n ≥ n₀` nodes and every number `k` of iterations,
$$|E_k - E| ≤ C (L/n)^2 + K q^k,$$
where `E_k` is the energy of the iterate and `E` the ground-state energy. -/
theorem exists_abs_energy_iterate_sub_groundEnergy_le_pow (hV : ContDiff ℝ 2 V)
    (hVL : Function.Periodic V L) (hL : 0 < L) (hgs : ∃ ψ, IsGroundState V L ψ) :
    ∃ (C K q : ℝ) (n₀ : ℕ), 0 ≤ q ∧ q < 1 ∧ ∀ n k : ℕ, n₀ ≤ n →
      |energy V L (iterate V L n k) - groundEnergy V L| ≤ C * (L / (n : ℝ)) ^ 2 + K * q ^ k := by
  obtain ⟨ψ, hψ⟩ := hgs
  obtain ⟨-, ρ, -, hρ, -, -⟩ :=
    SciLean.Theory.Examples.Schrodinger.IsGroundState.exists_pos hV hVL hL hψ
  obtain ⟨c₀, hc₀, hρc₀⟩ := hρ.exists_lower_bound hL
  obtain ⟨M, hM⟩ := hρ.exists_iteratedDeriv_four_le hL
  obtain ⟨C', q', n₁, hq0, hq1, hup⟩ :=
    exists_energy_iterate_le hV.continuous hVL hρ hL hc₀ hρc₀ hM
  obtain ⟨B, hB⟩ := exists_abs_le_of_periodic hV.continuous hVL hL
  set K : ℝ := max (max (C' / q') (B - groundEnergy V L)) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK1 : C' / q' ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : B - groundEnergy V L ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨M / (24 * c₀), K, q' ^ 2, max 3 n₁, by positivity, pow_lt_one₀ hq0.le hq1 (by norm_num),
    fun n k hn => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn1 : n₁ ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := by omega
  have hqk : 0 ≤ (q' ^ 2) ^ k := by positivity
  have hlow := groundEnergy_sub_le_energy hρ hL hn0 hc₀ hρc₀ hM _
    (iterate_normalized V L n k hL hn3)
  have e : (L / (n : ℝ)) ^ 2 * M / (24 * c₀) = M / (24 * c₀) * (L / (n : ℝ)) ^ 2 := by ring
  rw [e] at hlow
  have hKq : 0 ≤ K * (q' ^ 2) ^ k := mul_nonneg hK0 hqk
  rw [abs_le]
  constructor
  · linarith
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 := energy_iterate_zero_le hB hL hn0 (n := n)
      simp only [pow_zero, mul_one]
      have : 0 ≤ M / (24 * c₀) * (L / (n : ℝ)) ^ 2 := by
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
        positivity
      linarith
    · have h1 := hup n k hn1 hk
      rw [e] at h1
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e2 : C' * q' ^ (2 * (j + 1) - 1) = C' / q' * (q' ^ 2) ^ (j + 1) := by
        have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [this]
        field_simp
        ring
      rw [e2] at h1
      have : C' / q' * (q' ^ 2) ^ (j + 1) ≤ K * (q' ^ 2) ^ (j + 1) :=
        mul_le_mul_of_nonneg_right hK1 hqk
      linarith

end

end SciLean.Spec.Examples.Schrodinger
