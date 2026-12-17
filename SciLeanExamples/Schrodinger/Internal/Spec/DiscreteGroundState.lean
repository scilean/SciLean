/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger.Internal.Spec.InverseIteration
public import SciLeanExamples.Schrodinger.Internal.Theory.DiscreteGroundState
public import SciLeanExamples.Schrodinger.Internal.Theory.SpectralGap
public import SciLeanExamples.Schrodinger.Internal.Spec.StateConvergence

/-!
# Schrödinger example: the discrete ground state, its gap, and its entries for large `n`

The discrete problem is `H = -laplacian1D .periodic h / 2 + diag (V xᵢ)` on the `n` nodes
`xᵢ = i L / n` with `h = L / n`, and its energy is `energy V L`. A discrete ground state is a
positive grid function `φ` with `h * ∑ i, φ[i] ^ 2 = 1` and `H φ = E₀ φ`, where `E₀` is the least
energy of a grid function of unit norm.

* `exists_discreteGroundState`: a discrete ground state exists on every grid.
* `energy_eq_of_eigen`: the energy of a normalized eigenvector is its eigenvalue.
* `gap_of_discreteGroundState`: if the entries of `φ` are at least `m`, every grid function
  orthogonal to `φ` has energy at least `E₀ + m ^ 2 / (2 * L)` times its squared norm.
* `exists_half_le_discreteGroundState`: for a positive ground state `ρ` with `ρ ≥ c₀`, every
  discrete ground state on a fine enough grid has all entries at least `c₀ / 2`.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundEnergy)
open SciLean.Theory.Examples.Schrodinger (IsPosGroundState exists_pos_eigenvector
  add_mul_sum_sq_le_of_orthogonal)

section

variable {ρ : ℝ → ℝ} {L c₀ M : ℝ} {n : ℕ}

/-- A discrete ground state exists on every grid: a positive grid function `φ` with
`(L / n) * ∑ i, φ[i] ^ 2 = 1` and `H φ = E₀ φ`, where `E₀` is the least value of
`energy V L v / ((L / n) * ∑ i, v[i] ^ 2)`. -/
theorem exists_discreteGroundState (V : ℝ → ℝ) (hL : 0 < L) (hn : 0 < n) :
    ∃ (E₀ : ℝ) (φ : ℝ^[n]), (∀ i : Fin n, 0 < φ[i]) ∧ L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2 = 1 ∧
      (∀ i : Fin n, (applyH (nodeValues V L n) (L / (n : ℝ)) φ)[i] = E₀ * φ[i]) ∧
      ∀ v : ℝ^[n], E₀ * (L / (n : ℝ) * ∑ i : Fin n, v[i] ^ 2) ≤ energy V L v := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  obtain ⟨E₀, φ', hpos, h1, hE, hmin⟩ :=
    exists_pos_eigenvector (L / (n : ℝ)) hh.ne' (fun j : Fin n => (nodeValues V L n)[j])
  have hc : 0 < 1 / √(L / (n : ℝ)) := one_div_pos.2 (Real.sqrt_pos.2 hh)
  have hc2 : (1 / √(L / (n : ℝ))) ^ 2 * (L / (n : ℝ)) = 1 := by
    rw [div_pow, Real.sq_sqrt hh.le]
    field_simp
  refine ⟨E₀, Tensor.ofFn fun i => (1 / √(L / (n : ℝ))) * φ' i, fun i => ?_, ?_, fun i => ?_,
    fun v => ?_⟩
  · rw [Tensor.Lemmas.getElem_ofFn]
    exact mul_pos hc (hpos i)
  · simp only [Tensor.Lemmas.getElem_ofFn, mul_pow]
    rw [← Finset.mul_sum, h1]
    linarith
  · rw [applyH_getElem_eq_discreteH]
    have hfun : (fun j : Fin n => (Tensor.ofFn fun i => (1 / √(L / (n : ℝ))) * φ' i : ℝ^[n])[j]) =
        (1 / √(L / (n : ℝ))) • φ' :=
      funext fun j => by simp [Tensor.Lemmas.getElem_ofFn]
    rw [hfun, map_smul, hE]
    simp only [Pi.smul_apply, smul_eq_mul, Tensor.Lemmas.getElem_ofFn]
    ring
  · rw [energy_eq_sum]
    simp only [applyH_getElem_eq_discreteH]
    have := mul_le_mul_of_nonneg_left (hmin fun j : Fin n => v[j]) hh.le
    calc E₀ * (L / (n : ℝ) * ∑ i : Fin n, v[i] ^ 2)
        = L / (n : ℝ) * (E₀ * ∑ i : Fin n, v[i] ^ 2) := by ring
      _ ≤ _ := this

/-- The energy of a normalized eigenvector of `H` is its eigenvalue. -/
theorem energy_eq_of_eigen (V : ℝ → ℝ) {E₀ : ℝ} (φ : ℝ^[n])
    (hnorm : L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2 = 1)
    (heig : ∀ i : Fin n, (applyH (nodeValues V L n) (L / (n : ℝ)) φ)[i] = E₀ * φ[i]) :
    energy V L φ = E₀ := by
  rw [energy_eq_sum]
  calc L / (n : ℝ) * ∑ i : Fin n, φ[i] * (applyH (nodeValues V L n) (L / (n : ℝ)) φ)[i]
      = E₀ * (L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heig]
        ring
    _ = E₀ := by rw [hnorm, mul_one]

/-- The gap above the discrete ground state: if `φ` is a normalized eigenvector of `H` with
eigenvalue `E₀` and all entries at least `m > 0`, then every `v` orthogonal to `φ`,
`∑ i, v[i] * φ[i] = 0`, has energy at least `E₀ + m ^ 2 / (2 * L)` times its squared norm. -/
theorem gap_of_discreteGroundState (V : ℝ → ℝ) (hL : 0 < L) (hn : 0 < n) {E₀ m : ℝ}
    (φ : ℝ^[n]) (hnorm : L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2 = 1)
    (heig : ∀ i : Fin n, (applyH (nodeValues V L n) (L / (n : ℝ)) φ)[i] = E₀ * φ[i])
    (hm : 0 < m) (hmφ : ∀ i : Fin n, m ≤ φ[i]) (v : ℝ^[n]) (hv : ∑ i : Fin n, v[i] * φ[i] = 0) :
    (E₀ + m ^ 2 / (2 * L)) * (L / (n : ℝ) * ∑ i : Fin n, v[i] ^ 2) ≤ energy V L v := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hE : SciLean.Theory.Examples.Schrodinger.discreteH (L / (n : ℝ))
      (fun j : Fin n => (nodeValues V L n)[j]) (fun j : Fin n => φ[j]) =
        E₀ • fun j : Fin n => φ[j] := by
    funext i
    rw [← applyH_getElem_eq_discreteH, heig]
    rfl
  have hgap := add_mul_sum_sq_le_of_orthogonal (L / (n : ℝ)) hh.ne'
    (fun j : Fin n => (nodeValues V L n)[j]) (fun j : Fin n => φ[j]) E₀ m hE hm hmφ
    (fun j : Fin n => v[j]) hv
  have hS : (2 * (L / (n : ℝ)) ^ 2 * n * ∑ i : Fin n, φ[i] ^ 2) = 2 * L := by
    have h1 : (L / (n : ℝ)) * (n : ℝ) = L := by field_simp
    calc 2 * (L / (n : ℝ)) ^ 2 * n * ∑ i : Fin n, φ[i] ^ 2
        = 2 * ((L / (n : ℝ)) * n) * (L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2) := by ring
      _ = 2 * L := by rw [h1, hnorm, mul_one]
  rw [hS] at hgap
  rw [energy_eq_sum]
  simp only [applyH_getElem_eq_discreteH]
  have := mul_le_mul_of_nonneg_left hgap hh.le
  calc (E₀ + m ^ 2 / (2 * L)) * (L / (n : ℝ) * ∑ i : Fin n, v[i] ^ 2)
      = L / (n : ℝ) * ((E₀ + m ^ 2 / (2 * L)) * ∑ i : Fin n, v[i] ^ 2) := by ring
    _ ≤ _ := this

/-- For `n` large, every discrete ground state has all entries at least `c₀ / 2`, where `ρ ≥ c₀`
is the positive ground state. Precisely, there is `n₀` such that for every `n ≥ n₀`: a positive,
normalized eigenvector `φ` of `H` whose eigenvalue `E₀` is the least energy of a unit-norm grid
function satisfies `c₀ / 2 ≤ φ[i]` at every node. Hence the gap of `gap_of_discreteGroundState`
is at least `c₀ ^ 2 / (8 * L)` for all large `n`. -/
theorem exists_half_le_discreteGroundState {V : ℝ → ℝ} (hρ : IsPosGroundState V L ρ) (hL : 0 < L)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n ∧ ∀ (E₀ : ℝ) (φ : ℝ^[n]), (∀ i : Fin n, 0 < φ[i]) →
      L / (n : ℝ) * ∑ i : Fin n, φ[i] ^ 2 = 1 →
      (∀ i : Fin n, (applyH (nodeValues V L n) (L / (n : ℝ)) φ)[i] = E₀ * φ[i]) →
      (∀ v : ℝ^[n], E₀ * (L / (n : ℝ) * ∑ i : Fin n, v[i] ^ 2) ≤ energy V L v) →
      ∀ i : Fin n, c₀ / 2 ≤ φ[i] := by
  obtain ⟨δ, hδ, hδc⟩ := exists_delta_abs_sub_samples_lt hρ hL (half_pos hc₀)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set m : ℝ := M / (24 * c₀) with hm
  have hm0 : 0 ≤ m := by positivity
  set θ : ℝ := min (min 1 δ) (δ / (1 + m)) with hθ
  have hθ0 : 0 < θ := lt_min (lt_min one_pos hδ) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (L / θ)
  refine ⟨n₀, fun n hn => ?_⟩
  have hnr : L / θ < (n : ℝ) := hn₀.trans_le (by exact_mod_cast hn)
  have hn' : (0 : ℝ) < n := lt_trans (div_pos hL hθ0) hnr
  have hn0 : 0 < n := by exact_mod_cast hn'
  refine ⟨hn0, fun E₀ φ hpos hnorm heig hlow i => ?_⟩
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hlt : L / (n : ℝ) < θ := by
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hθ0] at hnr
    linarith
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hθδ : θ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hθm : θ ≤ δ / (1 + m) := min_le_right _ _
  have hEφ := energy_eq_of_eigen V φ hnorm heig
  have hup := le_groundEnergy_add hρ hL hn0 hc₀ hρc₀ hM E₀ hlow
  have hsq : (L / (n : ℝ)) ^ 2 * m ≤ θ * m := by
    have : (L / (n : ℝ)) ^ 2 ≤ θ := by
      have h1 : (L / (n : ℝ)) ^ 2 ≤ L / (n : ℝ) * 1 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hh.le
      linarith
    exact mul_le_mul_of_nonneg_right this hm0
  have hτ : (L / (n : ℝ)) ^ 2 * M / (24 * c₀) < δ := by
    have e : (L / (n : ℝ)) ^ 2 * M / (24 * c₀) = (L / (n : ℝ)) ^ 2 * m := by rw [hm]; ring
    have h2 : θ * (1 + m) ≤ δ := by
      calc θ * (1 + m) ≤ δ / (1 + m) * (1 + m) :=
            mul_le_mul_of_nonneg_right hθm (by positivity)
        _ = δ := by field_simp
    nlinarith
  have hexc : energy V L φ - groundEnergy V L < δ := by linarith
  have := hδc n φ hn0 hpos hnorm (hlt.trans_le hθδ) hexc i
  have h3 := hρc₀ ((i.1 : ℝ) * L / (n : ℝ))
  rw [abs_lt] at this
  linarith [this.1]

end

end SciLean.Spec.Examples.Schrodinger
