/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SciLeanExamples.Schrodinger.Internal.Theory.GroundStateEquation

/-!
# Theory: real ground states do not change sign

A real function whose coercion is a ground state has no zero, hence is positive or negative. The
real part of a ground state is zero or a positive multiple of a real ground state.

* `integral_deriv_sq_div_le`, `log_sub_log_le`: the two bounds behind it.
* `IsGroundState.ofReal_ne_zero`: no zero.
* `IsGroundState.ofReal_pos_or_neg`: constant sign.
* `IsGroundState.re_eq_zero_or`: the real part is zero or a multiple of a real ground state.
* `IsPosGroundState`, `IsGroundState.exists_pos`: a ground state is a phase times a positive `C⁴`
  ground state.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open SciLean.Examples.Schrodinger (energy groundEnergy IsGroundState)

open MeasureTheory

section

variable {V : ℝ → ℝ} {L : ℝ} {ψ : ℝ → ℂ}

/-- For a real ground state `a` and `δ > 0`, the integral of `a'² / (a² + δ)` over a cell is bounded
independently of `δ`: the positive function `√(a² + δ)` cannot have less energy than `a`. -/
theorem integral_deriv_sq_div_le (hV : Continuous V) (hL : 0 < L) {a : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hap : Function.Periodic a L)
    (hn : ∫ x in (0 : ℝ)..L, a x ^ 2 = 1) (hE : realEnergy V L a = groundEnergy V L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in (0 : ℝ)..L, deriv a x ^ 2 / (a x ^ 2 + δ)
      ≤ 2 * ((∫ x in (0 : ℝ)..L, V x) - groundEnergy V L * L) := by
  have hpos : ∀ x, 0 < a x ^ 2 + δ := fun x => by positivity
  have hac : Continuous a := ha.continuous
  have hdc : Continuous (deriv a) := ha.continuous_deriv (by norm_num)
  have hJc : Continuous fun x => deriv a x ^ 2 / (a x ^ 2 + δ) :=
    (hdc.pow 2).div ((hac.pow 2).add continuous_const) fun x => (hpos x).ne'
  set φ : ℝ → ℝ := fun x => √(a x ^ 2 + δ) with hφ
  have hφ2 : ContDiff ℝ 2 φ := ((ha.pow 2).add contDiff_const).sqrt fun x => (hpos x).ne'
  have hφp : Function.Periodic φ L := fun x => by simp only [hφ, hap x]
  have hR := groundEnergy_mul_le_realEnergy hV hL hφ2 hφp
  have hφsq : ∀ x, φ x ^ 2 = a x ^ 2 + δ := fun x => Real.sq_sqrt (hpos x).le
  have hdφ : ∀ x, deriv φ x ^ 2 = a x ^ 2 * deriv a x ^ 2 / (a x ^ 2 + δ) := by
    intro x
    have h1 : HasDerivAt (fun y => a y ^ 2 + δ) (2 * a x * deriv a x) x := by
      have := ((ha.differentiable (by norm_num) x).hasDerivAt.pow 2).add_const δ
      simpa using this
    have h2 := h1.sqrt (hpos x).ne'
    rw [h2.deriv]
    simp only [div_pow, mul_pow, Real.sq_sqrt (hpos x).le]
    have := (hpos x).ne'
    field_simp
  have hint1 : ∫ x in (0 : ℝ)..L, φ x ^ 2 = 1 + δ * L := by
    simp_rw [hφsq]
    rw [intervalIntegral.integral_add
      ((show Continuous fun x => a x ^ 2 from hac.pow 2).intervalIntegrable _ _)
      intervalIntegrable_const, hn]
    simp [mul_comm]
  have hint2 : realEnergy V L φ = groundEnergy V L
      - δ / 2 * (∫ x in (0 : ℝ)..L, deriv a x ^ 2 / (a x ^ 2 + δ))
      + δ * ∫ x in (0 : ℝ)..L, V x := by
    have c1 : Continuous fun x => deriv a x ^ 2 / 2 + V x * a x ^ 2 := by fun_prop
    have c2 : Continuous fun x => δ / 2 * (deriv a x ^ 2 / (a x ^ 2 + δ)) :=
      continuous_const.mul hJc
    have c3 : Continuous fun x => δ * V x := continuous_const.mul hV
    have c4 : Continuous fun x => deriv a x ^ 2 / 2 + V x * a x ^ 2
        - δ / 2 * (deriv a x ^ 2 / (a x ^ 2 + δ)) := c1.sub c2
    rw [← hE]
    unfold realEnergy
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (c4.intervalIntegrable _ _)
        (c3.intervalIntegrable _ _)]
    congr 1
    ext x
    rw [hdφ, hφsq]
    have := (hpos x).ne'
    field_simp
    ring
  rw [hint1, hint2] at hR
  have h : δ * (∫ x in (0 : ℝ)..L, deriv a x ^ 2 / (a x ^ 2 + δ))
      ≤ δ * (2 * ((∫ x in (0 : ℝ)..L, V x) - groundEnergy V L * L)) := by linarith
  exact le_of_mul_le_mul_left h hδ

/-- The logarithm of `a² + δ` varies over a cell by at most the integral of `a'² / (a² + δ)` plus
the cell length. -/
theorem log_sub_log_le {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {δ : ℝ} (hδ : 0 < δ)
    {p q : ℝ}
    (hp : p ∈ Set.Icc 0 L) (hq : q ∈ Set.Icc 0 L) :
    Real.log (a q ^ 2 + δ) / 2 - Real.log (a p ^ 2 + δ) / 2
      ≤ (∫ x in (0 : ℝ)..L, deriv a x ^ 2 / (a x ^ 2 + δ)) / 2 + L / 2 := by
  have hpos : ∀ x, 0 < a x ^ 2 + δ := fun x => by positivity
  have hac : Continuous a := ha.continuous
  have hdc : Continuous (deriv a) := ha.continuous_deriv (by norm_num)
  have hdenc : Continuous fun x => a x ^ 2 + δ := (hac.pow 2).add continuous_const
  have hJc : Continuous fun x => deriv a x ^ 2 / (a x ^ 2 + δ) :=
    (hdc.pow 2).div hdenc fun x => (hpos x).ne'
  set g : ℝ → ℝ := fun x => Real.log (a x ^ 2 + δ) / 2 with hg
  set u : ℝ → ℝ := fun x => 2 * a x * deriv a x / (a x ^ 2 + δ) / 2 with hu
  set w : ℝ → ℝ := fun x => deriv a x ^ 2 / (a x ^ 2 + δ) / 2 + 1 / 2 with hw
  have huc : Continuous u :=
    (((continuous_const.mul hac).mul hdc).div hdenc fun x => (hpos x).ne').div_const 2
  have hwc : Continuous w := (hJc.div_const 2).add continuous_const
  have hgd : ∀ x, HasDerivAt g (u x) x := by
    intro x
    have h1 : HasDerivAt (fun y => a y ^ 2 + δ) (2 * a x * deriv a x) x := by
      have := ((ha.differentiable (by norm_num) x).hasDerivAt.pow 2).add_const δ
      simpa using this
    exact (h1.log (hpos x).ne').div_const 2
  have hle1 : ∀ x, u x ≤ w x := by
    intro x
    have h : w x - u x = ((deriv a x - a x) ^ 2 + δ) / (2 * (a x ^ 2 + δ)) := by
      have := (hpos x).ne'
      simp only [hu, hw]
      field_simp
      ring
    have h0 : 0 ≤ w x - u x := by
      rw [h]; have := hpos x; positivity
    linarith
  have hle2 : ∀ x, -u x ≤ w x := by
    intro x
    have h : w x + u x = ((deriv a x + a x) ^ 2 + δ) / (2 * (a x ^ 2 + δ)) := by
      have := (hpos x).ne'
      simp only [hu, hw]
      field_simp
      ring
    have h0 : 0 ≤ w x + u x := by
      rw [h]; have := hpos x; positivity
    linarith
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    have := hpos x
    simp only [hw]; positivity
  have key : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ L →
      |g s - g r| ≤ ∫ x in (0 : ℝ)..L, w x := by
    intro r s h0r hrs hsL
    have hftc : ∫ x in r..s, u x = g s - g r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hgd x)
        (huc.intervalIntegrable _ _)
    have hmono : ∫ x in r..s, w x ≤ ∫ x in (0 : ℝ)..L, w x :=
      intervalIntegral.integral_mono_interval h0r hrs hsL
        (Filter.Eventually.of_forall hw0) (hwc.intervalIntegrable _ _)
    have h1 : ∫ x in r..s, u x ≤ ∫ x in r..s, w x :=
      intervalIntegral.integral_mono_on hrs (huc.intervalIntegrable _ _)
        (hwc.intervalIntegrable _ _) fun x _ => hle1 x
    have h2 : ∫ x in r..s, -u x ≤ ∫ x in r..s, w x :=
      intervalIntegral.integral_mono_on hrs (huc.neg.intervalIntegrable _ _)
        (hwc.intervalIntegrable _ _) fun x _ => hle2 x
    rw [intervalIntegral.integral_neg] at h2
    rw [abs_le]
    constructor <;> linarith
  have hW : ∫ x in (0 : ℝ)..L, w x
      = (∫ x in (0 : ℝ)..L, deriv a x ^ 2 / (a x ^ 2 + δ)) / 2 + L / 2 := by
    simp only [hw]
    rw [intervalIntegral.integral_add ((hJc.div_const 2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_div]
    simp
    ring
  rw [← hW]
  rcases le_total p q with hpq | hqp
  · have := (abs_le.1 (key p q hp.1 hpq hq.2)).2
    simpa [hg] using this
  · have := (abs_le.1 (key q p hq.1 hqp hp.2)).1
    simp only [hg] at this ⊢
    linarith

/-- A real function whose coercion is a ground state has no zero. -/
-- At a zero `p` and a point `q` with `a q ≠ 0`, the two lemmas above bound
-- `log (a q ^ 2 + δ) - log δ` independently of `δ`, which fails as `δ → 0`.
theorem IsGroundState.ofReal_ne_zero (hV : Continuous V)
    (hL : 0 < L) {a : ℝ → ℝ} (ha : IsGroundState V L (fun x => (a x : ℂ))) (x : ℝ) :
    a x ≠ 0 := by
  intro hx
  have ha2 : ContDiff ℝ 2 a := by
    have := Complex.reCLM.contDiff.comp ha.contDiff (n := 2)
    simpa [Function.comp_def] using this
  have hap : Function.Periodic a L := fun y => Complex.ofReal_injective (ha.periodic y)
  have hn : ∫ x in (0 : ℝ)..L, a x ^ 2 = 1 := by
    rw [← integral_norm_ofReal_sq]; exact ha.normalized
  have hE : realEnergy V L a = groundEnergy V L := by
    rw [← energy_ofReal (ha2.differentiable (by norm_num))]; exact ha.energy_eq
  -- a zero and a nonzero point in the cell
  obtain ⟨p, hp, hxp⟩ := hap.exists_mem_Ico₀ hL x
  have hp0 : a p = 0 := by rw [← hxp]; exact hx
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Set.Icc (0 : ℝ) L, a q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ∫ x in (0 : ℝ)..L, a x ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro y hy
        rw [Set.uIcc_of_le hL.le] at hy
        simp [hcon y hy]
    rw [hn] at this
    exact one_ne_zero this
  set M : ℝ := 2 * ((∫ x in (0 : ℝ)..L, V x) - groundEnergy V L * L) + L with hM
  set δ : ℝ := a q ^ 2 / Real.exp M with hδdef
  have hq2 : 0 < a q ^ 2 := by positivity
  have hδ : 0 < δ := div_pos hq2 (Real.exp_pos M)
  have h1 := log_sub_log_le ha2 hδ ⟨hp.1, hp.2.le⟩ hq
  have h2 := integral_deriv_sq_div_le hV hL ha2 hap hn hE hδ
  rw [hp0] at h1
  have h3 : Real.log (a q ^ 2 + δ) ≤ M + Real.log δ := by
    have : (0 : ℝ) ^ 2 + δ = δ := by ring
    rw [this] at h1
    linarith
  have h4 : a q ^ 2 + δ ≤ Real.exp M * δ := by
    have := Real.exp_le_exp.2 h3
    rwa [Real.exp_log (by positivity), Real.exp_add, Real.exp_log hδ] at this
  have h5 : Real.exp M * δ = a q ^ 2 := by
    rw [hδdef]; field_simp
  linarith

/-- A real function whose coercion is a ground state is everywhere positive or everywhere
negative. -/
theorem IsGroundState.ofReal_pos_or_neg (hV : Continuous V) (hL : 0 < L) {a : ℝ → ℝ}
    (ha : IsGroundState V L (fun x => (a x : ℂ))) :
    (∀ x, 0 < a x) ∨ ∀ x, a x < 0 := by
  have ha2 : ContDiff ℝ 2 a := by
    have := Complex.reCLM.contDiff.comp ha.contDiff (n := 2)
    simpa [Function.comp_def] using this
  have hc : Continuous a := ha2.continuous
  have hne := IsGroundState.ofReal_ne_zero hV hL ha
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · right
    intro x
    by_contra hx
    obtain ⟨y, hy⟩ := intermediate_value_univ 0 x hc (show (0 : ℝ) ∈ Set.Icc (a 0) (a x) from
      ⟨h0.le, not_lt.1 hx⟩)
    exact hne y hy
  · left
    intro x
    by_contra hx
    obtain ⟨y, hy⟩ := intermediate_value_univ x 0 hc (show (0 : ℝ) ∈ Set.Icc (a x) (a 0) from
      ⟨not_lt.1 hx, h0.le⟩)
    exact hne y hy

/-- Scaling a real wavefunction by `k` scales its real energy by `k ^ 2`. -/
theorem realEnergy_const_mul (V : ℝ → ℝ) (L k : ℝ) (a : ℝ → ℝ) :
    realEnergy V L (fun x => k * a x) = k ^ 2 * realEnergy V L a := by
  unfold realEnergy
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext x
  rw [deriv_const_mul_field']
  ring

/-- The real part of a ground state is zero, or a positive multiple of it is a real ground state. -/
theorem IsGroundState.re_eq_zero_or (hV : Continuous V) (hL : 0 < L)
    (hψ : IsGroundState V L ψ) :
    (∀ x, (ψ x).re = 0) ∨
      ∃ k : ℝ, 0 < k ∧ IsGroundState V L (fun x => ((k * (ψ x).re : ℝ) : ℂ)) := by
  have hre2 : ContDiff ℝ 2 (fun x => (ψ x).re) := Complex.reCLM.contDiff.comp hψ.contDiff
  have hrep : Function.Periodic (fun x => (ψ x).re) L := fun y =>
    congrArg Complex.re (hψ.periodic y)
  have hc : Continuous fun x => (ψ x).re := hre2.continuous
  set N : ℝ := ∫ x in (0 : ℝ)..L, (ψ x).re ^ 2 with hN
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hL.le fun x _ => by positivity
  rcases hN0.eq_or_lt with h0 | hpos
  · left
    have hzero : ∀ x ∈ Set.Icc (0 : ℝ) L, (ψ x).re = 0 := by
      intro x hx
      by_contra hne
      have : 0 < N := intervalIntegral.integral_pos hL (hc.pow 2).continuousOn (fun y _ => by positivity)
        ⟨x, hx, by positivity⟩
      exact this.ne h0
    intro x
    obtain ⟨y, hy, hxy⟩ := hrep.exists_mem_Ico₀ hL x
    rw [hxy]
    exact hzero y ⟨hy.1, hy.2.le⟩
  · right
    have hs : 0 < √N := Real.sqrt_pos.2 hpos
    refine ⟨1 / √N, by positivity, ?_⟩
    have hk : (1 / √N) ^ 2 * N = 1 := by
      rw [div_pow, Real.sq_sqrt hpos.le]; field_simp
    refine isGroundState_ofReal (a := fun x => 1 / √N * (ψ x).re)
      (contDiff_const.mul hre2) (fun x => by simp only [hrep x]) ?_ ?_
    · have h2 : ∫ x in (0 : ℝ)..L, (1 / √N * (ψ x).re) ^ 2
          = (1 / √N) ^ 2 * N := by
        rw [hN, ← intervalIntegral.integral_const_mul]
        congr 1; ext x; ring
      rw [h2, hk]
    · rw [realEnergy_const_mul, IsGroundState.realEnergy_re hV hL hψ, ← hN]
      calc (1 / √N) ^ 2 * (groundEnergy V L * N) = groundEnergy V L * ((1 / √N) ^ 2 * N) := by ring
        _ = groundEnergy V L := by rw [hk, mul_one]

/-- A positive ground state: a real, positive, `C⁴`, periodic, normalized function that solves
$-ρ''/2 + V ρ = E ρ$ with `E` the ground-state energy and is a ground state. -/
structure IsPosGroundState (V : ℝ → ℝ) (L : ℝ) (ρ : ℝ → ℝ) : Prop where
  /-- The function is positive everywhere. -/
  pos : ∀ x, 0 < ρ x
  /-- The function is four times continuously differentiable. -/
  contDiff : ContDiff ℝ 4 ρ
  /-- The function has the period `L` of the ring. -/
  periodic : Function.Periodic ρ L
  /-- The squared function integrates to one over a cell. -/
  normalized : ∫ x in (0 : ℝ)..L, ρ x ^ 2 = 1
  /-- The function solves the Schrödinger equation with the ground-state energy. -/
  eq : ∀ x, -iteratedDeriv 2 ρ x / 2 + V x * ρ x = groundEnergy V L * ρ x
  /-- The function, as a complex wavefunction, is a ground state. -/
  isGroundState : IsGroundState V L (fun x => (ρ x : ℂ))

/-- Every complex number has a phase of norm one that makes it purely imaginary. -/
theorem exists_phase_re_eq_zero (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * z).re = 0 := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine ⟨Complex.I * (starRingEnd ℂ) z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_conj, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_self hr.ne']
    · have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have : Complex.I * (starRingEnd ℂ) z / (‖z‖ : ℂ) * z = Complex.I * (‖z‖ : ℂ) := by
        rw [div_mul_eq_mul_div, mul_assoc, Complex.conj_mul', div_eq_iff hr']
        ring
      rw [this]
      simp

/-- Rotating the phase of a ground state makes its real part vanish. -/
theorem IsGroundState.exists_phase_re_eq_zero (hV : Continuous V) (hL : 0 < L)
    (hψ : IsGroundState V L ψ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, (c * ψ x).re = 0 := by
  obtain ⟨c, hc, hc0⟩ := _root_.SciLean.Theory.Examples.Schrodinger.exists_phase_re_eq_zero (ψ 0)
  refine ⟨c, hc, ?_⟩
  have hφ := IsGroundState.const_mul hψ hc
  rcases IsGroundState.re_eq_zero_or hV hL hφ with h | ⟨k, hk, hkg⟩
  · exact h
  · exfalso
    exact IsGroundState.ofReal_ne_zero hV hL hkg 0 (by simp only [hc0, mul_zero])

/-- A ground state is, up to a phase, the coercion of a positive real ground state. -/
theorem IsGroundState.exists_phase_real_pos (hV : Continuous V) (hL : 0 < L)
    (hψ : IsGroundState V L ψ) :
    ∃ (d : ℂ) (ρ : ℝ → ℝ), ‖d‖ = 1 ∧ (∀ x, d * ψ x = (ρ x : ℂ)) ∧ ∀ x, 0 < ρ x := by
  obtain ⟨c, hc, hre⟩ := IsGroundState.exists_phase_re_eq_zero hV hL hψ
  have hφ := IsGroundState.const_mul hψ hc
  set b : ℝ → ℝ := fun x => (c * ψ x).im with hb
  have hbx : ∀ x, (b x : ℂ) = -Complex.I * (c * ψ x) := fun x => by
    apply Complex.ext <;> simp [hb, hre x]
  have hgb : IsGroundState V L (fun x => (b x : ℂ)) := by
    have := IsGroundState.const_mul hφ (c := -Complex.I) (by simp)
    convert this using 1
    funext x
    exact hbx x
  have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, 0 < s * b x := by
    rcases IsGroundState.ofReal_pos_or_neg hV hL hgb with h | h
    · exact ⟨1, Or.inl rfl, fun x => by simpa using h x⟩
    · exact ⟨-1, Or.inr rfl, fun x => by simpa using h x⟩
  obtain ⟨s, hs, hpos⟩ := hsign
  have hs1 : ‖(s : ℂ)‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  refine ⟨(s : ℂ) * (-Complex.I) * c, fun x => s * b x, ?_, fun x => ?_, hpos⟩
  · rw [norm_mul, norm_mul, hs1, norm_neg, Complex.norm_I, hc]; norm_num
  · push_cast
    rw [hbx x]
    ring

/-- A ground state is a phase times a positive `C⁴` ground state, when the potential is `C²`. -/
theorem IsGroundState.exists_pos (hV : ContDiff ℝ 2 V) (hVL : Function.Periodic V L)
    (hL : 0 < L) (hψ : IsGroundState V L ψ) :
    ∃ (c : ℂ) (ρ : ℝ → ℝ), ‖c‖ = 1 ∧ IsPosGroundState V L ρ ∧ (∀ x, ψ x = c * ρ x) ∧
      ∀ x, ‖ψ x‖ = ρ x := by
  obtain ⟨d, ρ, hd, hdρ, hpos⟩ := IsGroundState.exists_phase_real_pos hV.continuous hL hψ
  have hg : IsGroundState V L (fun x => (ρ x : ℂ)) := by
    have := IsGroundState.const_mul hψ hd
    convert this using 1
    funext x
    exact (hdρ x).symm
  have hd0 : d ≠ 0 := norm_ne_zero_iff.1 (by rw [hd]; norm_num)
  have hψρ : ∀ x, ψ x = d⁻¹ * ρ x := fun x => by
    rw [← hdρ x, inv_mul_cancel_left₀ hd0]
  have hρ2 : ContDiff ℝ 2 ρ := by
    have := Complex.reCLM.contDiff.comp hg.contDiff (n := 2)
    simpa [Function.comp_def] using this
  refine ⟨d⁻¹, ρ, by rw [norm_inv, hd]; norm_num, ?_, hψρ, fun x => ?_⟩
  · exact
      { pos := hpos
        contDiff := IsGroundState.ofReal_contDiff_four hV hVL hL hg
        periodic := fun y => by simpa using congrArg Complex.re (hg.periodic y)
        normalized := by
          have := hg.normalized
          rwa [integral_norm_ofReal_sq] at this
        eq := IsGroundState.ofReal_eq hV.continuous hVL hL hg
        isGroundState := hg }
  · rw [hψρ x, norm_mul, norm_inv, hd, Complex.norm_real, Real.norm_of_nonneg (hpos x).le]
    norm_num

end

end SciLean.Theory.Examples.Schrodinger
