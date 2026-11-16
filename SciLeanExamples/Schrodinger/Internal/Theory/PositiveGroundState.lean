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
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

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
  have hne := ha.ofReal_ne_zero hV hVL hL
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
    · rw [realEnergy_const_mul, hψ.realEnergy_re hV hL, ← hN]
      calc (1 / √N) ^ 2 * (groundEnergy V L * N) = groundEnergy V L * ((1 / √N) ^ 2 * N) := by ring
        _ = groundEnergy V L := by rw [hk, mul_one]
end

end SciLean.Theory.Examples.Schrodinger
