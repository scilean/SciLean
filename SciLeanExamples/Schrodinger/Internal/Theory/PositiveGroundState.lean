module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import SciLeanExamples.Schrodinger.Internal.Theory.GroundStateEquation

/-!
# Theory: real ground states do not change sign

A real function whose coercion is a ground state has no zero, hence is positive or negative. The
real part of a ground state is zero or a positive multiple of a real ground state.

* `IsGroundState.ofReal_ne_zero`: no zero (`Proof: hard`, not proved yet).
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

/-- A real function whose coercion is a ground state has no zero.
Proof: hard.
-/
-- Sketch: at a zero `x₀` the derivative of `a` is not zero (otherwise `a = 0` by uniqueness for
-- the linear ODE of `IsGroundState.ofReal_eq`). The function `|a|` has the same energy and norm as
-- `a` and a corner at each zero. Replacing each corner on `[x₀ - ε, x₀ + ε]` by a `C²` blend lowers
-- the kinetic term by an amount of order `ε` and changes the other terms by order `ε³`, which
-- contradicts the minimality of the energy.
theorem IsGroundState.ofReal_ne_zero (hV : Continuous V) (hVL : Function.Periodic V L)
    (hL : 0 < L) {a : ℝ → ℝ} (ha : IsGroundState V L (fun x => (a x : ℂ))) (x : ℝ) :
    a x ≠ 0 := by
  sorry

/-- A real function whose coercion is a ground state is everywhere positive or everywhere
negative. -/
theorem IsGroundState.ofReal_pos_or_neg (hV : Continuous V) (hVL : Function.Periodic V L)
    (hL : 0 < L) {a : ℝ → ℝ} (ha : IsGroundState V L (fun x => (a x : ℂ))) :
    (∀ x, 0 < a x) ∨ ∀ x, a x < 0 := by
  have ha2 : ContDiff ℝ 2 a := by
    have := Complex.reCLM.contDiff.comp ha.contDiff (n := 2)
    simpa [Function.comp_def] using this
  have hc : Continuous a := ha2.continuous
  have hne := IsGroundState.ofReal_ne_zero hV hVL hL ha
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
  /-- The function has the period `L` of the crystal. -/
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
theorem IsGroundState.exists_phase_re_eq_zero (hV : Continuous V) (hVL : Function.Periodic V L)
    (hL : 0 < L) (hψ : IsGroundState V L ψ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, (c * ψ x).re = 0 := by
  obtain ⟨c, hc, hc0⟩ := _root_.SciLean.Theory.Examples.Schrodinger.exists_phase_re_eq_zero (ψ 0)
  refine ⟨c, hc, ?_⟩
  have hφ := IsGroundState.const_mul hψ hc
  rcases IsGroundState.re_eq_zero_or hV hL hφ with h | ⟨k, hk, hkg⟩
  · exact h
  · exfalso
    exact IsGroundState.ofReal_ne_zero hV hVL hL hkg 0 (by simp only [hc0, mul_zero])

/-- A ground state is, up to a phase, the coercion of a positive real ground state. -/
theorem IsGroundState.exists_phase_real_pos (hV : Continuous V) (hVL : Function.Periodic V L)
    (hL : 0 < L) (hψ : IsGroundState V L ψ) :
    ∃ (d : ℂ) (ρ : ℝ → ℝ), ‖d‖ = 1 ∧ (∀ x, d * ψ x = (ρ x : ℂ)) ∧ ∀ x, 0 < ρ x := by
  obtain ⟨c, hc, hre⟩ := IsGroundState.exists_phase_re_eq_zero hV hVL hL hψ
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
    rcases IsGroundState.ofReal_pos_or_neg hV hVL hL hgb with h | h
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
  obtain ⟨d, ρ, hd, hdρ, hpos⟩ := IsGroundState.exists_phase_real_pos hV.continuous hVL hL hψ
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
