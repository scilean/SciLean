/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger.Internal.Spec.GroundState
public import SciLeanExamples.Schrodinger.Internal.Theory.PositiveGroundState

/-!
# Schrödinger example: the samples of the positive ground state on the grid

Let `ρ` be the positive ground state, `φ` its samples on the grid of `n` nodes, `c₀` a positive
lower bound of `ρ`, and `M` a bound of the fourth derivative of `ρ`. With `h = L / n`, the local
energy `(H φ)[i] / φ[i]` is within `τ / c₀ = h ^ 2 * M / (24 * c₀)` of the ground-state energy.

* `abs_localEnergy_samples_sub_le`: the bound on the local energy at every node.
* `groundEnergy_sub_mul_le_energy`, `groundEnergy_sub_le_energy`: every discrete energy is at
  least the ground-state energy minus `τ / c₀`.
* `energy_samples_le`, `le_groundEnergy_add`: a lower bound `c` of all discrete energies is at
  most the ground-state energy plus `τ / c₀`.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundEnergy IsGroundState)
open SciLean.Theory.Examples.Schrodinger (IsPosGroundState)

section

variable {V ρ : ℝ → ℝ} {L c₀ M : ℝ} {n : ℕ}

/-- At every node, the local energy `(H φ)[i] / φ[i]` of the samples `φ` of the positive ground
state is within `(L / n) ^ 2 * M / (24 * c₀)` of the ground-state energy. -/
theorem abs_localEnergy_samples_sub_le (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M) (i : Fin n) :
    |(-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) (nodeValues ρ L n))[i] / 2 +
        (nodeValues V L n)[i] * (nodeValues ρ L n)[i]) / (nodeValues ρ L n)[i] -
      groundEnergy V L| ≤ (L / (n : ℝ)) ^ 2 * M / (24 * c₀) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hper : Function.Periodic ρ ((n : ℝ) * (L / (n : ℝ))) := by
    rw [mul_div_cancel₀ _ hn'.ne']; exact hρ.periodic
  have hx : ∀ j : Fin n, (j.1 : ℝ) * L / (n : ℝ) = 0 + (j.1 : ℝ) * (L / (n : ℝ)) := fun j => by
    ring
  have hcons := SciLean.Spec.FinDiff.laplacian1D_consistent_periodic ρ (hρ.contDiff) 0
    (L / (n : ℝ)) M hh hper hM (nodeValues ρ L n)
    (fun j => by rw [nodeValues_getElem, hx]) i
  have hφ : (nodeValues ρ L n)[i] = ρ ((i.1 : ℝ) * L / (n : ℝ)) := nodeValues_getElem ρ L i
  have hVi : (nodeValues V L n)[i] = V ((i.1 : ℝ) * L / (n : ℝ)) := nodeValues_getElem V L i
  have heq := hρ.eq ((i.1 : ℝ) * L / (n : ℝ))
  rw [← hx i] at hcons
  set x : ℝ := (i.1 : ℝ) * L / (n : ℝ)
  set lap := (FinDiff.laplacian1D .periodic (L / (n : ℝ)) (nodeValues ρ L n))[i]
  set E := groundEnergy V L
  set h := L / (n : ℝ)
  have hpos : 0 < ρ x := hρ.pos x
  rw [hφ, hVi]
  have key : (-lap / 2 + V x * ρ x) / ρ x - E = -(lap - iteratedDeriv 2 ρ x) / 2 / ρ x := by
    field_simp
    linarith
  rw [key, abs_div, abs_of_pos hpos, abs_div, abs_neg, abs_two]
  have hnum : |lap - iteratedDeriv 2 ρ x| / 2 ≤ h ^ 2 * M / 24 := by linarith
  calc |lap - iteratedDeriv 2 ρ x| / 2 / ρ x ≤ (h ^ 2 * M / 24) / ρ x := by
        gcongr
    _ ≤ (h ^ 2 * M / 24) / c₀ := by
        have : 0 ≤ h ^ 2 * M / 24 := by
          have := (abs_nonneg _).trans hcons
          linarith
        exact div_le_div_of_nonneg_left this hc₀ (hρc₀ x)
    _ = h ^ 2 * M / (24 * c₀) := by field_simp

/-- Rayleigh form of the lower bound: for every grid function `u`,
`(E - τ / c₀) * ⟨u, u⟩ ≤ energy u`, where `E` is the ground-state energy and
`τ / c₀ = (L / n) ^ 2 * M / (24 * c₀)`. -/
theorem groundEnergy_sub_mul_le_energy (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M)
    (u : ℝ^[n]) :
    (groundEnergy V L - (L / (n : ℝ)) ^ 2 * M / (24 * c₀)) *
        (L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2) ≤ energy V L u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hφ : ∀ i : Fin n, 0 < (nodeValues ρ L n)[i] := fun i => by
    rw [nodeValues_getElem]; exact hρ.pos _
  have hc : ∀ i : Fin n, groundEnergy V L - (L / (n : ℝ)) ^ 2 * M / (24 * c₀) ≤
      (-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) (nodeValues ρ L n))[i] / 2 +
        (nodeValues V L n)[i] * (nodeValues ρ L n)[i]) / (nodeValues ρ L n)[i] := fun i => by
    have := abs_localEnergy_samples_sub_le hρ hL hn hc₀ hρc₀ hM i
    have := (abs_le.1 this).1
    linarith
  have := SciLean.Spec.FinDiff.laplacian1D_periodic_form_ge (L / (n : ℝ)) (nodeValues V L n)
    (nodeValues ρ L n) u _ hφ hc
  rw [energy_eq]
  have e : ∀ i : Fin n, (nodeValues V L n)[i] = V ((i.1 : ℝ) * L / (n : ℝ)) :=
    fun i => nodeValues_getElem V L i
  simp only [e] at this
  calc _ = L / (n : ℝ) * ((groundEnergy V L - (L / (n : ℝ)) ^ 2 * M / (24 * c₀)) *
        ∑ i : Fin n, u[i] ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hh.le

/-- Every normalized grid function, `(L / n) * ∑ i, u[i] ^ 2 = 1`, has energy at least the
ground-state energy minus `(L / n) ^ 2 * M / (24 * c₀)`. -/
theorem groundEnergy_sub_le_energy (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M)
    (u : ℝ^[n]) (hu : L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2 = 1) :
    groundEnergy V L - (L / (n : ℝ)) ^ 2 * M / (24 * c₀) ≤ energy V L u := by
  simpa [hu] using groundEnergy_sub_mul_le_energy hρ hL hn hc₀ hρc₀ hM u

/-- The energy of the samples `φ` of the positive ground state is at most
`(E + τ / c₀) * ⟨φ, φ⟩`, with `τ / c₀ = (L / n) ^ 2 * M / (24 * c₀)`. -/
theorem energy_samples_le (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M) :
    energy V L (nodeValues ρ L n) ≤
      (groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀)) *
        (L / (n : ℝ) * ∑ i : Fin n, (nodeValues ρ L n)[i] ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hφ : ∀ i : Fin n, 0 < (nodeValues ρ L n)[i] := fun i => by
    rw [nodeValues_getElem]; exact hρ.pos _
  have hc : ∀ i : Fin n,
      (-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) (nodeValues ρ L n))[i] / 2 +
        (nodeValues V L n)[i] * (nodeValues ρ L n)[i]) / (nodeValues ρ L n)[i] ≤
      groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀) := fun i => by
    have := (abs_le.1 (abs_localEnergy_samples_sub_le hρ hL hn hc₀ hρc₀ hM i)).2
    linarith
  have := SciLean.Spec.FinDiff.laplacian1D_periodic_form_le (L / (n : ℝ)) (nodeValues V L n)
    (nodeValues ρ L n) _ hφ hc
  rw [energy_eq]
  have e : ∀ i : Fin n, (nodeValues V L n)[i] = V ((i.1 : ℝ) * L / (n : ℝ)) :=
    fun i => nodeValues_getElem V L i
  simp only [e] at this
  calc _ ≤ L / (n : ℝ) * ((groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀)) *
        ∑ i : Fin n, (nodeValues ρ L n)[i] ^ 2) := mul_le_mul_of_nonneg_left this hh.le
    _ = _ := by ring

/-- If `c * ⟨v, v⟩ ≤ energy v` for every grid function `v` (for example, `c` is the lowest
discrete energy of normalized grid functions), then `c` is at most
`E + (L / n) ^ 2 * M / (24 * c₀)`. -/
theorem le_groundEnergy_add (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M) (c : ℝ)
    (hc : ∀ v : ℝ^[n], c * (L / (n : ℝ) * ∑ i : Fin n, v[i] ^ 2) ≤ energy V L v) :
    c ≤ groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum : 0 < L / (n : ℝ) * ∑ i : Fin n, (nodeValues ρ L n)[i] ^ 2 := by
    refine mul_pos hh (Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty)
    rw [nodeValues_getElem]; exact pow_pos (hρ.pos _) 2
  exact le_of_mul_le_mul_right ((hc _).trans (energy_samples_le hρ hL hn hc₀ hρc₀ hM)) hsum

end

end SciLean.Spec.Examples.Schrodinger
