/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger
public import SciLeanExamples.Schrodinger.Internal.Spec.EnergyBound
public import SciLeanExamples.Schrodinger.Internal.Spec.Derivative

/-!
# Schrödinger example: convergence of the computed ground state

The two public convergence statements of `SciLeanExamples.SchrodingerSpec`, proved from the
uniform energy bound `exists_abs_energy_iterate_sub_groundEnergy_le_pow` and the approximation of
the derivative `exists_delta_abs_expect_iterate_sub_deriv_lt`.

* `groundState_energy_isBigO`: the energy error is `O((L / n) ^ 2 + q ^ k)` along any sequence of
  runs with `n → ∞`.
* `groundState_expect_tendsto`: the computed expectation value converges to the derivative of the
  ground-state energy when `n → ∞` and `k → ∞`.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open Filter Topology Asymptotics
open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Examples.Schrodinger (groundState groundEnergy IsGroundState)

variable (V dV : ℝ → ℝ → ℝ) (L lam : ℝ)
variable (n k : ℕ → ℕ)

/-- The computed energy converges to the ground-state energy: along any sequence of runs on finer
and finer grids, the error is of the order of the squared grid spacing plus a term that decays
geometrically with the number of iterations, with a factor `q < 1` that is the same on every grid.
A ground state is assumed to exist. -/
theorem groundState_energy_isBigO (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L) (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
    (hn : Tendsto n atTop atTop) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1,
      (fun j => (groundState (V lam) L (n j) (k j)).energy - groundEnergy (V lam) L)
        =O[atTop] fun j => (L / n j) ^ 2 + q ^ k j := by
  have hVlam : ContDiff ℝ 2 (V lam) := hV.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨C, K, q, n₀, hq0, hq1, hb⟩ :=
    exists_abs_energy_iterate_sub_groundEnergy_le_pow hVlam (hVL lam) hL hgs
  refine ⟨q, ⟨hq0, hq1⟩, Asymptotics.IsBigO.of_bound (max C K) ?_⟩
  filter_upwards [hn.eventually_ge_atTop n₀] with j hj
  have h1 := hb (n j) (k j) hj
  have e : (groundState (V lam) L (n j) (k j)).energy =
      energy (V lam) L (iterate (V lam) L (n j) (k j)) := rfl
  have hq : 0 ≤ q ^ k j := pow_nonneg hq0 _
  have hs : 0 ≤ (L / (n j : ℝ)) ^ 2 := sq_nonneg _
  simp only [Real.norm_eq_abs]
  rw [e, abs_of_nonneg (by positivity : 0 ≤ (L / (n j : ℝ)) ^ 2 + q ^ k j)]
  calc _ ≤ C * (L / (n j : ℝ)) ^ 2 + K * q ^ k j := h1
    _ ≤ max C K * (L / (n j : ℝ)) ^ 2 + max C K * q ^ k j :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left C K) hs)
          (mul_le_mul_of_nonneg_right (le_max_right C K) hq)
    _ = _ := by ring

/-- The computed expectation value of `dV` converges to the derivative of the ground-state energy
in `lam`, along any sequence of runs with finer and finer grids and more and more iterations. A
ground state and the derivative are assumed to exist. -/
theorem groundState_expect_tendsto (hV : ContDiff ℝ 2 ↿V) (hL : 0 < L)
    (hVL : ∀ lam, Function.Periodic (V lam) L)
    (hdV : ∀ lam x, HasDerivAt (fun lam => V lam x) (dV lam x) lam)
    (hgs : ∃ ψ, IsGroundState (V lam) L ψ)
    (hE : DifferentiableAt ℝ (fun lam => groundEnergy (V lam) L) lam)
    (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun j => (groundState (V lam) L (n j) (k j)).expect (dV lam) L) atTop
      (𝓝 (deriv (fun lam => groundEnergy (V lam) L) lam)) := by
  have hVlam : ContDiff ℝ 2 (V lam) := hV.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨C, K, q, n₀, hq0, hq1, hb⟩ :=
    exists_abs_energy_iterate_sub_groundEnergy_le_pow hVlam (hVL lam) hL hgs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ :=
    exists_delta_abs_expect_iterate_sub_deriv_lt V dV L lam hV hL hVL hdV hgs hE hε
  have hnr : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h3 : Tendsto (fun j => L / (n j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnr
  have h4 : Tendsto (fun j => q ^ k j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hk
  have h5 : Tendsto (fun j => C * (L / (n j : ℝ)) ^ 2 + K * q ^ k j) atTop
      (𝓝 (C * 0 ^ 2 + K * 0)) :=
    (((h3.pow 2).const_mul C)).add (h4.const_mul K)
  have hlt : (C * 0 ^ 2 + K * 0 : ℝ) < δ := by simpa using hδ
  have hev : ∀ᶠ j in atTop, n₀ ≤ n j ∧ 3 ≤ n j ∧ L / (n j : ℝ) < δ ∧
      C * (L / (n j : ℝ)) ^ 2 + K * q ^ k j < δ :=
    (hn.eventually_ge_atTop n₀).and ((hn.eventually_ge_atTop 3).and
      ((h3.eventually (gt_mem_nhds hδ)).and (h5.eventually (gt_mem_nhds hlt))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨hj1, hj2, hj3, hj4⟩ := hN j hj
  have h1 := hb (n j) (k j) hj1
  have hexc : energy (V lam) L (iterate (V lam) L (n j) (k j)) - groundEnergy (V lam) L < δ :=
    (le_abs_self _).trans_lt (h1.trans_lt hj4)
  rw [Real.dist_eq]
  exact hd (n j) (k j) hj2 hj3 hexc

end SciLean.Spec.Examples.Schrodinger
