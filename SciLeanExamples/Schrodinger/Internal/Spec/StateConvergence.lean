/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger.Internal.Spec.Discretization
public import SciLeanExamples.Schrodinger.Internal.Theory.GridSums
public import SciLeanExamples.Schrodinger.Internal.Theory.Bounds

/-!
# Schrödinger example: a normalized grid function with a small energy excess is close to `ρ`

Let `ρ` be the positive ground state, `φ` its samples on the grid, `c₀ ≤ ρ ≤ c₁`, `M` a bound of
the fourth derivative of `ρ`, and `u` a grid function with `(L / n) * ∑ i, u[i] ^ 2 = 1`. The
energy excess is `T = energy u - E + (L / n) ^ 2 * M / (24 * c₀)` with `E` the ground-state
energy. On a fixed grid, `u / φ` is nearly constant when `T` is small, and the constant is close
to `1` when the discrete norm of `φ` is close to `1`.

* `jumps_le`: the weighted sum of the squared jumps of `u / φ` is at most `2 * (L / n) * T`.
* `abs_ratio_sub_le`: any two values of `u / φ` differ by at most `√(2 * L * T) / c₀`.
* `abs_sub_samples_le`: for positive `u`, `|u[i] - ρ xᵢ|` is bounded by
  `c₁ * (√(2 * L * T) / c₀ + |1 / ‖φ‖ - 1|)`, with `‖φ‖ = √((L / n) * ∑ j, φ[j] ^ 2)`.
* `exists_delta_leftRiemannSum`: the left Riemann sums on the grid converge to the integral, as a
  threshold on `L / n`.
* `exists_delta_abs_sub_samples_lt`: for every `ε` there is `δ` such that every positive
  normalized `u` on a grid with `L / n < δ` and energy excess `energy u - E < δ` is within `ε` of
  the samples of `ρ` at every node. Only the energy enters, not the residual bound of `u`.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundEnergy)
open SciLean.Theory.Examples.Schrodinger (IsPosGroundState
  sq_sub_le_card_div_mul_sum_jumps abs_sub_inv_sqrt_le)

section

variable {V ρ : ℝ → ℝ} {L c₀ c₁ M : ℝ} {n : ℕ}

/-- The weighted sum of the squared jumps of `u / φ` between neighbouring nodes, divided by
`2 * (L / n)`, is at most the energy excess `energy u - E + (L / n) ^ 2 * M / (24 * c₀)`, for
`u` normalized to `(L / n) * ∑ i, u[i] ^ 2 = 1`. The node after the last one is the first. -/
theorem jumps_le [NeZero n] (hρ : IsPosGroundState V L ρ) (hL : 0 < L)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M)
    (u : ℝ^[n]) (hnorm : L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2 = 1) :
    1 / (2 * (L / (n : ℝ))) * ∑ i : Fin n, (nodeValues ρ L n)[i] * (nodeValues ρ L n)[i + 1] *
        (u[i + 1] / (nodeValues ρ L n)[i + 1] - u[i] / (nodeValues ρ L n)[i]) ^ 2 ≤
      energy V L u - groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hφ : ∀ i : Fin n, 0 < (nodeValues ρ L n)[i] := fun i => by
    rw [nodeValues_getElem]; exact hρ.pos _
  have heq := SciLean.Spec.FinDiff.laplacian1D_periodic_form_eq (L / (n : ℝ))
    (nodeValues V L n) (nodeValues ρ L n) u hφ
  simp only at heq
  set T : ℝ := ∑ i : Fin n, (nodeValues ρ L n)[i] * (nodeValues ρ L n)[i + 1] *
        (u[i + 1] / (nodeValues ρ L n)[i + 1] - u[i] / (nodeValues ρ L n)[i]) ^ 2 with hT
  set ℓ : Fin n → ℝ := fun i =>
    (-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) (nodeValues ρ L n))[i] / 2 +
        (nodeValues V L n)[i] * (nodeValues ρ L n)[i]) / (nodeValues ρ L n)[i] with hℓ
  have hlow : (groundEnergy V L - (L / (n : ℝ)) ^ 2 * M / (24 * c₀)) * ∑ i : Fin n, u[i] ^ 2 ≤
      ∑ i : Fin n, ℓ i * u[i] ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := (abs_le.1 (abs_localEnergy_samples_sub_le hρ hL hn hc₀ hρc₀ hM i)).1
    simp only [hℓ]
    linarith
  have hE : energy V L u = L / (n : ℝ) * ∑ i : Fin n, ℓ i * u[i] ^ 2 +
      1 / (2 * (L / (n : ℝ))) * T := by
    have e : ∀ i : Fin n, (nodeValues V L n)[i] = V ((i.1 : ℝ) * L / (n : ℝ)) :=
      fun i => nodeValues_getElem V L i
    have hE0 : energy V L u = L / (n : ℝ) * ∑ i : Fin n, u[i] *
        (-(FinDiff.laplacian1D .periodic (L / (n : ℝ)) u)[i] / 2 + (nodeValues V L n)[i] * u[i]) := by
      rw [energy_eq V L n u]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [e i]
    have hh0 : L / (n : ℝ) ≠ 0 := hh.ne'
    have e2 : L / (n : ℝ) * (1 / (2 * (L / (n : ℝ)) ^ 2) * T) = 1 / (2 * (L / (n : ℝ))) * T := by
      field_simp
    rw [hE0, heq, mul_add, e2]
  have h2 := mul_le_mul_of_nonneg_left hlow hh.le
  have h3 : L / (n : ℝ) * ((groundEnergy V L - (L / (n : ℝ)) ^ 2 * M / (24 * c₀)) *
      ∑ i : Fin n, u[i] ^ 2) = groundEnergy V L - (L / (n : ℝ)) ^ 2 * M / (24 * c₀) := by
    rw [mul_left_comm, hnorm, mul_one]
  linarith

/-- For `u` normalized to `(L / n) * ∑ i, u[i] ^ 2 = 1`, any two values of `u / φ` differ by at
most `√(2 * L * T) / c₀`, with `T = energy u - E + (L / n) ^ 2 * M / (24 * c₀)` the energy
excess. -/
theorem abs_ratio_sub_le (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M)
    (u : ℝ^[n]) (hnorm : L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2 = 1) (i j : Fin n) :
    |u[i] / (nodeValues ρ L n)[i] - u[j] / (nodeValues ρ L n)[j]| ≤
      √(2 * L * (energy V L u - groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀))) / c₀ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hφ : ∀ k : Fin n, c₀ ≤ (nodeValues ρ L n)[k] := fun k => by
    rw [nodeValues_getElem]; exact hρc₀ _
  have hJ := jumps_le hρ hL hc₀ hρc₀ hM u hnorm
  set w : Fin n → ℝ := fun k => u[k] / (nodeValues ρ L n)[k] with hw
  set T := energy V L u - groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀) with hT
  have hCS := sq_sub_le_card_div_mul_sum_jumps w (fun k => (nodeValues ρ L n)[k] *
    (nodeValues ρ L n)[k + 1]) (c := c₀ ^ 2) (by positivity)
    (fun k => by
      have := mul_le_mul (hφ k) (hφ (k + 1)) hc₀.le ((hc₀.trans_le (hφ k)).le)
      nlinarith) j i
  have hS : ∑ k : Fin n, (nodeValues ρ L n)[k] * (nodeValues ρ L n)[k + 1] *
      (w (k + 1) - w k) ^ 2 ≤ 2 * (L / (n : ℝ)) * T := by
    have hJ' : 1 / (2 * (L / (n : ℝ))) * ∑ k : Fin n, (nodeValues ρ L n)[k] *
        (nodeValues ρ L n)[k + 1] * (w (k + 1) - w k) ^ 2 ≤ T := hJ
    have h2 := mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ 2 * (L / (n : ℝ)))
    have hh0 : L / (n : ℝ) ≠ 0 := hh.ne'
    have e : 2 * (L / (n : ℝ)) * (1 / (2 * (L / (n : ℝ))) * ∑ k : Fin n,
        (nodeValues ρ L n)[k] * (nodeValues ρ L n)[k + 1] * (w (k + 1) - w k) ^ 2) =
        ∑ k : Fin n, (nodeValues ρ L n)[k] * (nodeValues ρ L n)[k + 1] *
          (w (k + 1) - w k) ^ 2 := by
      field_simp
    rwa [e] at h2
  have hsq : (w i - w j) ^ 2 * c₀ ^ 2 ≤ 2 * L * T := by
    have h1 : (w i - w j) ^ 2 ≤ n / c₀ ^ 2 * (2 * (L / (n : ℝ)) * T) := by
      exact hCS.trans (mul_le_mul_of_nonneg_left hS (by positivity))
    have h2 : (w i - w j) ^ 2 * c₀ ^ 2 ≤ n / c₀ ^ 2 * (2 * (L / (n : ℝ)) * T) * c₀ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (n : ℝ) / c₀ ^ 2 * (2 * (L / (n : ℝ)) * T) * c₀ ^ 2 = 2 * L * T := by
      field_simp
    linarith
  show |w i - w j| ≤ _
  rw [le_div_iff₀ hc₀]
  calc |w i - w j| * c₀ = |(w i - w j) * c₀| := by rw [abs_mul, abs_of_pos hc₀]
    _ ≤ _ := Real.abs_le_sqrt (by rw [mul_pow]; exact hsq)

/-- For a positive `u` normalized to `(L / n) * ∑ i, u[i] ^ 2 = 1`, with `c₁` an upper bound of `ρ`
and `T = energy u - E + (L / n) ^ 2 * M / (24 * c₀)`, the entry `u[i]` is within
`c₁ * (√(2 * L * T) / c₀ + |1 / ‖φ‖ - 1|)` of `ρ xᵢ`, where `‖φ‖ = √((L / n) * ∑ j, ρ xⱼ ^ 2)`
is the discrete norm of the samples. -/
theorem abs_sub_samples_le (hρ : IsPosGroundState V L ρ) (hL : 0 < L) (hn : 0 < n)
    (hc₀ : 0 < c₀) (hρc₀ : ∀ x, c₀ ≤ ρ x) (hρc₁ : ∀ x, ρ x ≤ c₁)
    (hM : ∀ y, |iteratedDeriv 4 ρ y| ≤ M)
    (u : ℝ^[n]) (hnorm : L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2 = 1) (hu : ∀ i : Fin n, 0 < u[i])
    (i : Fin n) :
    |u[i] - ρ ((i.1 : ℝ) * L / (n : ℝ))| ≤
      c₁ * (√(2 * L * (energy V L u - groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀))) /
          c₀ + |1 / √(L / (n : ℝ) * ∑ j : Fin n, ρ ((j.1 : ℝ) * L / (n : ℝ)) ^ 2) - 1|) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L / (n : ℝ) := div_pos hL hn'
  have hφpos : ∀ k : Fin n, 0 < (nodeValues ρ L n)[k] := fun k => by
    rw [nodeValues_getElem]; exact hρ.pos _
  have hφsum : ∀ k : Fin n, (nodeValues ρ L n)[k] = ρ ((k.1 : ℝ) * L / (n : ℝ)) :=
    fun k => nodeValues_getElem ρ L k
  set φ := nodeValues ρ L n with hφdef
  set w : Fin n → ℝ := fun k => u[k] / φ[k] with hw
  have hwpos : ∀ k, 0 < w k := fun k => div_pos (hu k) (hφpos k)
  have hwφ : ∀ k, w k * φ[k] = u[k] := fun k => div_mul_cancel₀ _ (hφpos k).ne'
  have hS : 0 < L / (n : ℝ) * ∑ k : Fin n, φ[k] ^ 2 :=
    mul_pos hh (Finset.sum_pos (fun k _ => pow_pos (hφpos k) 2) Finset.univ_nonempty)
  have hnorm' : L / (n : ℝ) * ∑ k : Fin n, (w k * φ[k]) ^ 2 = 1 := by
    simp only [hwφ]; exact hnorm
  have hD := abs_ratio_sub_le hρ hL hn hc₀ hρc₀ hM u hnorm
  have key := abs_sub_inv_sqrt_le w (fun k => φ[k]) (L / (n : ℝ)) _ hwpos hS hnorm' hD i
  have hSρ : L / (n : ℝ) * ∑ j : Fin n, ρ ((j.1 : ℝ) * L / (n : ℝ)) ^ 2 =
      L / (n : ℝ) * ∑ k : Fin n, φ[k] ^ 2 := by
    simp only [hφsum]
  rw [hSρ, ← hφsum i]
  set s := 1 / √(L / (n : ℝ) * ∑ k : Fin n, φ[k] ^ 2)
  have hφle : φ[i] ≤ c₁ := by rw [hφsum]; exact hρc₁ _
  have e : u[i] - φ[i] = φ[i] * (w i - 1) := by rw [mul_sub, mul_one, mul_comm, hwφ]
  rw [e, abs_mul, abs_of_pos (hφpos i)]
  have h1 : |w i - 1| ≤ |w i - s| + |s - 1| := abs_sub_le _ _ _
  have h2 : |w i - 1| ≤ √(2 * L * (energy V L u - groundEnergy V L +
      (L / (n : ℝ)) ^ 2 * M / (24 * c₀))) / c₀ + |s - 1| := h1.trans (by gcongr)
  calc φ[i] * |w i - 1| ≤ c₁ * |w i - 1| := mul_le_mul_of_nonneg_right hφle (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 ((hφpos i).le.trans hφle)

end

section

open Filter Topology in
/-- The left Riemann sum of a continuous function on `n` nodes of `[0, L]` is within `η` of the
integral as soon as the spacing `L / n` is below a threshold `δ`. -/
theorem exists_delta_leftRiemannSum (f : ℝ → ℝ) (hf : Continuous f) {L : ℝ} (hL : 0 < L) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ n : ℕ, 0 < n → L / (n : ℝ) < δ →
      |L / (n : ℝ) * ∑ i : Fin n, f ((i.1 : ℝ) * L / (n : ℝ)) - ∫ x in (0 : ℝ)..L, f x| < η := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (SciLean.Quad.tendsto_leftRiemannSum f hf L) η hη
  refine ⟨L / ((N : ℝ) + 1), by positivity, fun n hn hlt => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hNn : N ≤ n := by
    by_contra hcon
    have h1 : (n : ℝ) ≤ (N : ℝ) + 1 := by
      have : n ≤ N := by omega
      exact_mod_cast this.trans (Nat.le_succ N)
    have := div_le_div_of_nonneg_left hL.le hn' h1
    linarith
  simpa [Real.dist_eq] using hN n hNn

/-- **State convergence.** For every `ε > 0` there is `δ > 0` such that every positive grid
function `u` with `(L / n) * ∑ i, u[i] ^ 2 = 1`, on a grid with `L / n < δ`, whose energy
exceeds the ground-state energy by less than `δ`, is within `ε` of the samples of the positive
ground state `ρ` at every node. -/
theorem exists_delta_abs_sub_samples_lt {V ρ : ℝ → ℝ} {L : ℝ} (hρ : IsPosGroundState V L ρ)
    (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (u : ℝ^[n]), 0 < n → (∀ i : Fin n, 0 < u[i]) →
      L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2 = 1 → L / (n : ℝ) < δ →
      energy V L u - groundEnergy V L < δ →
      ∀ i : Fin n, |u[i] - ρ ((i.1 : ℝ) * L / (n : ℝ))| < ε := by
  obtain ⟨c₀, hc₀, hρc₀⟩ := hρ.exists_lower_bound hL
  obtain ⟨c₁, hρc₁⟩ := hρ.exists_upper_bound hL
  obtain ⟨M, hM⟩ := hρ.exists_iteratedDeriv_four_le hL
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hc₁ : 0 < c₁ := (hρ.pos 0).trans_le (hρc₁ 0)
  set ε₁ : ℝ := ε / (2 * c₁) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  -- the discrete norm of the samples is close to `1`
  obtain ⟨η, hη, hηc⟩ : ∃ η > 0, ∀ t : ℝ, |t - 1| < η → |1 / √t - 1| < ε₁ := by
    have hcont : ContinuousAt (fun t : ℝ => 1 / √t) 1 :=
      continuousAt_const.div (Real.continuous_sqrt.continuousAt) (by simp)
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hcont ε₁ hε₁0
    refine ⟨η, hη, fun t ht => ?_⟩
    have := h (x := t) (by simpa [Real.dist_eq] using ht)
    simpa [Real.dist_eq] using this
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := exists_delta_leftRiemannSum (fun x => ρ x ^ 2)
    ((hρ.contDiff.continuous).pow 2) hL hη
  -- the energy excess is small
  set m : ℝ := M / (24 * c₀) with hm
  have hm0 : 0 ≤ m := by positivity
  set θ : ℝ := (ε₁ * c₀) ^ 2 / (2 * L) with hθ
  have hθ0 : 0 < θ := by positivity
  set δ₂ : ℝ := θ / (1 + m) with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  refine ⟨min 1 (min δ₁ δ₂), by positivity, fun n u hn hu hnorm hh hE i => ?_⟩
  have hδ1 : min 1 (min δ₁ δ₂) ≤ 1 := min_le_left _ _
  have hδ1' : min 1 (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2' : min 1 (min δ₁ δ₂) ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < L / (n : ℝ) := div_pos hL hn'
  -- the norm bound
  have hS := hδ₁c n hn (lt_of_lt_of_le hh hδ1')
  rw [hρ.normalized] at hS
  have hB : |1 / √(L / (n : ℝ) * ∑ j : Fin n, ρ ((j.1 : ℝ) * L / (n : ℝ)) ^ 2) - 1| < ε₁ :=
    hηc _ hS
  -- the energy bound
  set T : ℝ := energy V L u - groundEnergy V L + (L / (n : ℝ)) ^ 2 * M / (24 * c₀) with hT
  have hsq : (L / (n : ℝ)) ^ 2 ≤ min 1 (min δ₁ δ₂) := by
    have : (L / (n : ℝ)) ^ 2 ≤ L / (n : ℝ) * 1 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
    calc (L / (n : ℝ)) ^ 2 ≤ L / (n : ℝ) * 1 := this
      _ = L / (n : ℝ) := mul_one _
      _ ≤ _ := hh.le
  have hT' : T < θ := by
    have e : T = (energy V L u - groundEnergy V L) + (L / (n : ℝ)) ^ 2 * m := by
      rw [hT, hm]; ring
    have h1 : (L / (n : ℝ)) ^ 2 * m ≤ min 1 (min δ₁ δ₂) * m :=
      mul_le_mul_of_nonneg_right hsq hm0
    have h2 : min 1 (min δ₁ δ₂) * (1 + m) ≤ δ₂ * (1 + m) :=
      mul_le_mul_of_nonneg_right hδ2' (by positivity)
    have h3 : δ₂ * (1 + m) = θ := by rw [hδ₂]; field_simp
    nlinarith
  have hA : √(2 * L * T) / c₀ < ε₁ := by
    rw [div_lt_iff₀ hc₀, Real.sqrt_lt' (by positivity)]
    have h4 : 2 * L * T < 2 * L * θ := mul_lt_mul_of_pos_left hT' (by positivity)
    have h5 : 2 * L * θ = (ε₁ * c₀) ^ 2 := by rw [hθ]; field_simp
    linarith
  have key := abs_sub_samples_le hρ hL hn hc₀ hρc₀ hρc₁ hM u hnorm hu i
  refine key.trans_lt ?_
  calc c₁ * (√(2 * L * T) / c₀ + |1 / √(L / (n : ℝ) * ∑ j : Fin n,
        ρ ((j.1 : ℝ) * L / (n : ℝ)) ^ 2) - 1|) < c₁ * (ε₁ + ε₁) := by
        gcongr
    _ = ε := by rw [hε₁]; field_simp; ring

end

end SciLean.Spec.Examples.Schrodinger
