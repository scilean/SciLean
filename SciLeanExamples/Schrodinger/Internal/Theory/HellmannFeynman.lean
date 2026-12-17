/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import SciLeanExamples.Schrodinger.Internal.Theory.Problem

/-!
# Theory: the derivative of the energy of a fixed state in the potential parameter

For a family of potentials `V lam` with `C²` joint dependence on `(lam, x)` and partial derivative
`dV lam x` in `lam`, the energy of a fixed `C¹` wavefunction has the derivative
$∫ dV ‖ψ‖²$ in `lam`.

* `dV_eq_fderiv`, `continuous_dV`: the partial derivative is the joint derivative in the direction
  `(1, 0)`, hence continuous.
* `hasDerivAt_energy`: differentiation under the integral sign.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open SciLean.Examples.Schrodinger (energy groundEnergy IsGroundState)

open MeasureTheory Filter Topology

section

variable {V dV : ℝ → ℝ → ℝ} {L : ℝ} {ψ : ℝ → ℂ}

/-- The partial derivative in the parameter is the joint derivative in the direction `(1, 0)`. -/
theorem dV_eq_fderiv (hV : ContDiff ℝ 1 ↿V)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam) (mu x : ℝ) :
    dV mu x = fderiv ℝ ↿V (mu, x) (1, 0) := by
  have h1 : HasDerivAt (fun mu : ℝ => (mu, x)) ((1 : ℝ), (0 : ℝ)) mu :=
    (hasDerivAt_id mu).prodMk (hasDerivAt_const mu x)
  have h2 := (hV.differentiable (by norm_num) (mu, x)).hasFDerivAt.comp_hasDerivAt mu h1
  exact (hdV mu x).unique h2

/-- The partial derivative in the parameter is jointly continuous. -/
theorem continuous_dV (hV : ContDiff ℝ 1 ↿V)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam) : Continuous ↿dV := by
  have : ↿dV = fun p : ℝ × ℝ => fderiv ℝ ↿V p (1, 0) :=
    funext fun p => dV_eq_fderiv hV hdV p.1 p.2
  rw [this]
  exact (hV.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Differentiation under the integral sign: the energy of a fixed `C¹` wavefunction has the
derivative $∫ dV ‖ψ‖²$ in the parameter of the potential. -/
theorem hasDerivAt_energy (hV : ContDiff ℝ 2 ↿V)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam) (hψ : ContDiff ℝ 1 ψ)
    (lam : ℝ) :
    HasDerivAt (fun mu => energy (V mu) L ψ) (∫ x in (0 : ℝ)..L, dV lam x * ‖ψ x‖ ^ 2) lam := by
  have hV1 : ContDiff ℝ 1 ↿V := hV.of_le (by norm_num)
  have hVc : Continuous ↿V := hV.continuous
  have hdVc : Continuous ↿dV := continuous_dV hV1 hdV
  have hψc : Continuous ψ := hψ.continuous
  have hdψ : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have hVx : ∀ mu, Continuous fun x => V mu x := fun mu =>
    hVc.comp (continuous_const.prodMk continuous_id)
  have hdVx : ∀ mu, Continuous fun x => dV mu x := fun mu =>
    hdVc.comp (continuous_const.prodMk continuous_id)
  -- a constant bound on the compact set
  have hK : IsCompact (Metric.closedBall lam 1 ×ˢ Set.uIcc (0 : ℝ) L) :=
    (isCompact_closedBall lam 1).prod isCompact_uIcc
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hdVc.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    (by fun_prop : Continuous fun x => ‖ψ x‖ ^ 2).continuousOn
  have hC1' : 0 ≤ C1 :=
    (norm_nonneg _).trans (hC1 (lam, 0) ⟨Metric.mem_closedBall_self zero_le_one,
      Set.left_mem_uIcc⟩)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun mu x => ‖deriv ψ x‖ ^ 2 / 2 + V mu x * ‖ψ x‖ ^ 2)
    (F' := fun mu x => dV mu x * ‖ψ x‖ ^ 2) (a := 0) (b := L) (μ := volume) (x₀ := lam)
    (s := Metric.ball lam 1) (bound := fun _ => C1 * C2) (Metric.ball_mem_nhds lam one_pos)
    (Eventually.of_forall fun mu => (by
      have := hVx mu
      fun_prop : Continuous fun x => ‖deriv ψ x‖ ^ 2 / 2 + V mu x * ‖ψ x‖ ^ 2).aestronglyMeasurable)
    ((by
      have := hVx lam
      fun_prop : Continuous fun x => ‖deriv ψ x‖ ^ 2 / 2 + V lam x * ‖ψ x‖ ^ 2).intervalIntegrable
      _ _)
    ((by
      have := hdVx lam
      fun_prop : Continuous fun x => dV lam x * ‖ψ x‖ ^ 2).aestronglyMeasurable)
    (ae_of_all _ fun t ht mu hmu => by
      have ht' : t ∈ Set.uIcc (0 : ℝ) L := Set.uIoc_subset_uIcc ht
      have h1 := hC1 (mu, t) ⟨Metric.ball_subset_closedBall hmu, ht'⟩
      have h2 := hC2 t ht'
      calc ‖dV mu t * ‖ψ t‖ ^ 2‖ = ‖dV mu t‖ * ‖‖ψ t‖ ^ 2‖ := norm_mul _ _
        _ ≤ C1 * C2 := mul_le_mul h1 h2 (norm_nonneg _) hC1')
    intervalIntegrable_const
    (ae_of_all _ fun t _ mu _ => ((hdV mu t).mul_const _).const_add _)
  exact hmain.2

/-- Hellmann–Feynman: the derivative of the ground-state energy in the parameter of the potential
is the expectation of the derivative of the potential in a ground state. -/
theorem deriv_groundEnergy {lam : ℝ} (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam)
    (hψ : IsGroundState (V lam) L ψ)
    (hE : DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam) :
    deriv (fun lam => groundEnergy (V lam) L) lam =
      ∫ x in (0 : ℝ)..L, dV lam x * ‖ψ x‖ ^ 2 := by
  have hVc : ∀ mu, Continuous (V mu) := fun mu =>
    hV.continuous.comp (continuous_const.prodMk continuous_id)
  have hle : ∀ mu, groundEnergy (V mu) L ≤ energy (V mu) L ψ := fun mu =>
    groundEnergy_le_energy (hVc mu) hL hψ.toIsState
  have hmin : IsLocalMin (fun mu => energy (V mu) L ψ - groundEnergy (V mu) L) lam := by
    refine Filter.Eventually.of_forall fun mu => ?_
    have : energy (V lam) L ψ - groundEnergy (V lam) L = 0 := by rw [hψ.energy_eq]; ring
    simp only [this]
    linarith [hle mu]
  have hd := (hasDerivAt_energy (L := L) hV hdV (hψ.contDiff.of_le (by norm_num)) lam).sub
    hE.hasDerivAt
  have := hmin.hasDerivAt_eq_zero hd
  rw [hE.hasDerivAt.deriv]
  linarith

end

end SciLean.Theory.Examples.Schrodinger
