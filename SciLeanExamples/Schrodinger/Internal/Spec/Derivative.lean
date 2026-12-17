/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger.Internal.Spec.StateConvergence
public import SciLeanExamples.Schrodinger.Internal.Theory.HellmannFeynman
public import SciLeanExamples.Schrodinger.Internal.Theory.Bounds

/-!
# Schrödinger example: the computed expectation approximates the derivative of the energy

For a family of potentials `V lam` with partial derivative `dV lam x` in `lam`, the derivative of
the ground-state energy is `∫ dV lam x * ρ x ^ 2` for the positive ground state `ρ`
(Hellmann–Feynman). The expectation value of `dV lam` in a normalized positive grid function that
is close to the ground state in energy and fine in the grid approximates it.

* `exists_posGroundState_deriv_eq`: a positive ground state `ρ` with the Hellmann–Feynman formula.
* `exists_delta_abs_expect_sub_deriv_lt`: the error of the expectation value of any positive
  normalized grid function, in terms of `L / n` and `energy - E`.
* `exists_delta_abs_expect_iterate_sub_deriv_lt`: the same for `iterate`.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundEnergy IsGroundState)
open SciLean.Theory.Examples.Schrodinger (IsPosGroundState)

section

variable (V dV : ℝ → ℝ → ℝ) (L lam : ℝ)
variable (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L) (hVL : ∀ lam, Function.Periodic (V lam) L)
  (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam)
  (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
  (hE : DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam)

include hV hL hVL hdV hgs hE

/-- There is a positive ground state `ρ` of `V lam` such that the derivative of the ground-state
energy in `lam` is `∫ x in 0..L, dV lam x * ρ x ^ 2` (Hellmann–Feynman). -/
theorem exists_posGroundState_deriv_eq :
    ∃ ρ : ℝ → ℝ, IsPosGroundState (V lam) L ρ ∧
      deriv (fun lam => groundEnergy (V lam) L) lam = ∫ x in (0 : ℝ)..L, dV lam x * ρ x ^ 2 := by
  obtain ⟨ψ, hψ⟩ := hgs
  have hVlam : ContDiff ℝ 2 (V lam) :=
    hV.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨-, ρ, -, hρ, -, hnorm⟩ := SciLean.Theory.Examples.Schrodinger.IsGroundState.exists_pos hVlam (hVL lam) hL hψ
  refine ⟨ρ, hρ, ?_⟩
  rw [SciLean.Theory.Examples.Schrodinger.deriv_groundEnergy hV hL hdV hρ.isGroundState hE]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Complex.norm_real, Real.norm_of_nonneg (hρ.pos x).le]

/-- **Statement (d) for a grid function.** For every `ε > 0` there is `δ > 0` such that every
positive grid function `u` with `(L / n) * ∑ i, u[i] ^ 2 = 1`, on a grid with `L / n < δ`, whose
energy exceeds the ground-state energy by less than `δ`, has an expectation value of `dV lam`
within `ε` of the derivative of the ground-state energy in `lam`. -/
theorem exists_delta_abs_expect_sub_deriv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (u : ℝ^[n]), 0 < n → (∀ i : Fin n, 0 < u[i]) →
      L / (n : ℝ) * ∑ i : Fin n, u[i] ^ 2 = 1 → L / (n : ℝ) < δ →
      energy (V lam) L u - groundEnergy (V lam) L < δ →
      |expect u (dV lam) L - deriv (fun lam => groundEnergy (V lam) L) lam| < ε := by
  obtain ⟨ρ, hρ, hder⟩ := exists_posGroundState_deriv_eq V dV L lam hV hL hVL hdV hgs hE
  obtain ⟨c₁, hρc₁⟩ := hρ.exists_upper_bound hL
  have hc₁ : 0 < c₁ := (hρ.pos 0).trans_le (hρc₁ 0)
  have hdVc : Continuous fun x => dV lam x :=
    (SciLean.Theory.Examples.Schrodinger.continuous_dV (hV.of_le (by norm_num)) hdV).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hdVc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 Set.left_mem_uIcc)
  set D : ℝ := L * (K + 1) * (1 + 2 * c₁) with hD
  have hD0 : 0 < D := by positivity
  set ε' : ℝ := min 1 (ε / (2 * D)) with hε'
  have hε'0 : 0 < ε' := lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'2 : ε' ≤ ε / (2 * D) := min_le_right _ _
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := exists_delta_abs_sub_samples_lt hρ hL hε'0
  obtain ⟨δ₂, hδ₂, hδ₂c⟩ := exists_delta_leftRiemannSum (fun x => dV lam x * ρ x ^ 2)
    (hdVc.mul (hρ.contDiff.continuous.pow 2)) hL (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun n u hn hu hnorm hh hEx => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < L / (n : ℝ) := div_pos hL hn'
  have hlt1 : L / (n : ℝ) < δ₁ := hh.trans_le (min_le_left _ _)
  have hlt2 : L / (n : ℝ) < δ₂ := hh.trans_le (min_le_right _ _)
  have hstate := hδ₁c n u hn hu hnorm hlt1 (hEx.trans_le (min_le_left _ _))
  have hriem := hδ₂c n hn hlt2
  rw [hder, expect_eq]
  set F : ℝ → ℝ := fun x => dV lam x * ρ x ^ 2 with hF
  -- the difference at the nodes
  have hnode : ∀ i : Fin n, |dV lam ((i.1 : ℝ) * L / (n : ℝ)) *
      (u[i] ^ 2 - ρ ((i.1 : ℝ) * L / (n : ℝ)) ^ 2)| ≤ K * (ε' * (1 + 2 * c₁)) := by
    intro i
    have hx := SciLean.Theory.Quad.gridPoint_mem_uIcc hn L i.2.le
    have hdv : |dV lam ((i.1 : ℝ) * L / (n : ℝ))| ≤ K := by
      simpa [Real.norm_eq_abs] using hK _ hx
    have hs := hstate i
    have hρi := hρ.pos ((i.1 : ℝ) * L / (n : ℝ))
    have hρc := hρc₁ ((i.1 : ℝ) * L / (n : ℝ))
    set r := ρ ((i.1 : ℝ) * L / (n : ℝ))
    have h1 : |u[i] + r| ≤ 1 + 2 * c₁ := by
      have : u[i] + r = (u[i] - r) + 2 * r := by ring
      rw [this]
      calc |(u[i] - r) + 2 * r| ≤ |u[i] - r| + |2 * r| := abs_add_le _ _
        _ ≤ 1 + 2 * c₁ := by
          rw [abs_of_pos (by positivity : 0 < 2 * r)]
          linarith
    have h2 : |u[i] ^ 2 - r ^ 2| ≤ ε' * (1 + 2 * c₁) := by
      have : u[i] ^ 2 - r ^ 2 = (u[i] - r) * (u[i] + r) := by ring
      rw [this, abs_mul]
      exact mul_le_mul hs.le h1 (abs_nonneg _) hε'0.le
    rw [abs_mul]
    exact mul_le_mul hdv h2 (abs_nonneg _) hK0
  have hfirst : |L / (n : ℝ) * ∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) *
      (u[i] ^ 2 - ρ ((i.1 : ℝ) * L / (n : ℝ)) ^ 2)| ≤ ε / 2 := by
    have hsum : |∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) *
        (u[i] ^ 2 - ρ ((i.1 : ℝ) * L / (n : ℝ)) ^ 2)| ≤ n * (K * (ε' * (1 + 2 * c₁))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hnode i).trans ?_
      simp
    rw [abs_mul, abs_of_pos hpos]
    calc L / (n : ℝ) * |∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) *
          (u[i] ^ 2 - ρ ((i.1 : ℝ) * L / (n : ℝ)) ^ 2)|
        ≤ L / (n : ℝ) * (n * (K * (ε' * (1 + 2 * c₁)))) :=
          mul_le_mul_of_nonneg_left hsum hpos.le
      _ = L * K * (ε' * (1 + 2 * c₁)) := by field_simp
      _ ≤ D * ε' := by
          rw [hD]
          have : 0 ≤ ε' * (1 + 2 * c₁) * L := by positivity
          nlinarith
      _ ≤ D * (ε / (2 * D)) := mul_le_mul_of_nonneg_left hε'2 hD0.le
      _ = ε / 2 := by field_simp
  have hsplit : L / (n : ℝ) * ∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) * u[i] ^ 2 -
      ∫ x in (0 : ℝ)..L, F x =
      L / (n : ℝ) * ∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) *
        (u[i] ^ 2 - ρ ((i.1 : ℝ) * L / (n : ℝ)) ^ 2) +
      (L / (n : ℝ) * ∑ i : Fin n, F ((i.1 : ℝ) * L / (n : ℝ)) - ∫ x in (0 : ℝ)..L, F x) := by
    have : ∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) * u[i] ^ 2 =
        ∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) *
          (u[i] ^ 2 - ρ ((i.1 : ℝ) * L / (n : ℝ)) ^ 2) +
        ∑ i : Fin n, F ((i.1 : ℝ) * L / (n : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hF]
      ring
    rw [this]
    ring
  rw [hsplit]
  calc _ ≤ |L / (n : ℝ) * ∑ i : Fin n, dV lam ((i.1 : ℝ) * L / (n : ℝ)) *
        (u[i] ^ 2 - ρ ((i.1 : ℝ) * L / (n : ℝ)) ^ 2)| +
      |L / (n : ℝ) * ∑ i : Fin n, F ((i.1 : ℝ) * L / (n : ℝ)) - ∫ x in (0 : ℝ)..L, F x| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hfirst hriem
    _ = ε := by ring

/-- **Statement (d) for `iterate`.** For every `ε > 0` there is `δ > 0` such that for every grid
with `3 ≤ n` and `L / n < δ` and every number of iterations `k` whose energy exceeds the
ground-state energy by less than `δ`, the expectation value of `dV lam` in the iterate is within
`ε` of the derivative of the ground-state energy in `lam`. -/
theorem exists_delta_abs_expect_iterate_sub_deriv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n k : ℕ, 3 ≤ n → L / (n : ℝ) < δ →
      energy (V lam) L (iterate (V lam) L n k) - groundEnergy (V lam) L < δ →
      |expect (iterate (V lam) L n k) (dV lam) L -
        deriv (fun lam => groundEnergy (V lam) L) lam| < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_delta_abs_expect_sub_deriv_lt V dV L lam hV hL hVL hdV hgs hE hε
  exact ⟨δ, hδ, fun n k hn hh hEx => h n _ (by omega)
    (fun i => iterate_pos (V lam) L n k hL hn i) (iterate_normalized (V lam) L n k hL hn) hh hEx⟩

end

end SciLean.Spec.Examples.Schrodinger
