module

public import SciLeanExamples.Schrodinger.Internal.Spec.Discretization
public import SciLeanExamples.Schrodinger.Internal.Theory.GridSums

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
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Theory.Examples.Schrodinger (groundEnergy IsPosGroundState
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

end SciLean.Spec.Examples.Schrodinger
