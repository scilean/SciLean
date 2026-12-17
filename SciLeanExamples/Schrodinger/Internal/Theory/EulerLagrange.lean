/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import SciLeanExamples.Schrodinger.Internal.Theory.RealParts
public import SciLeanExamples.Schrodinger.Internal.Theory.PeriodicCalculus

/-!
# Theory: a real least-energy function solves the Schrödinger equation

The first variation of the energy at a function that attains the Rayleigh bound, with `C²` periodic
perturbations, gives the equation $-a''/2 + V a = E a$. A solution is `C⁴` when the potential is
`C²`.

* `solution_of_isMin_real`: the equation for a real function of least energy.
* `contDiff_four_of_iteratedDeriv_two_eq`: regularity of solutions of `u'' = W u`.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open SciLean.Examples.Schrodinger (energy)

open MeasureTheory

section

variable {V : ℝ → ℝ} {L : ℝ} {a φ : ℝ → ℝ}

/-- If `b t + c t² ≥ 0` for every real `t`, then `b = 0`. -/
theorem eq_zero_of_forall_mul_add_sq_nonneg {b c : ℝ} (h : ∀ t : ℝ, 0 ≤ b * t + c * t ^ 2) :
    b = 0 := by
  by_contra hb
  set ε : ℝ := 1 / (|c| + 1) with hε
  have hpos : 0 < |c| + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have hcε : c * ε < 1 := by
    have : c * ε ≤ |c| * ε := by
      rw [← abs_of_pos hε0] at *
      nlinarith [le_abs_self c, abs_nonneg c]
    have h2 : |c| * ε < 1 := by
      rw [hε, mul_one_div, div_lt_one hpos]; linarith
    linarith
  have := h (-ε * b)
  have hb2 : 0 < b ^ 2 := by positivity
  nlinarith [mul_pos hε0 hb2]

/-- The expansion of the energy along a line `a + t φ` of `C¹` functions. -/
theorem realEnergy_add_mul (hV : Continuous V) (ha : ContDiff ℝ 1 a) (hφ : ContDiff ℝ 1 φ)
    (t : ℝ) :
    realEnergy V L (fun x => a x + t * φ x)
      = realEnergy V L a
        + t * (∫ x in (0 : ℝ)..L, deriv a x * deriv φ x + 2 * V x * a x * φ x)
        + t ^ 2 * realEnergy V L φ := by
  have hda : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hca : Continuous a := ha.continuous
  have hcφ : Continuous φ := hφ.continuous
  have hca' : Continuous (deriv a) := ha.continuous_deriv_one
  have hcφ' : Continuous (deriv φ) := hφ.continuous_deriv_one
  have hpt : ∀ x, deriv (fun x => a x + t * φ x) x ^ 2 / 2 + V x * (a x + t * φ x) ^ 2
      = (deriv a x ^ 2 / 2 + V x * a x ^ 2)
        + t * (deriv a x * deriv φ x + 2 * V x * a x * φ x)
        + t ^ 2 * (deriv φ x ^ 2 / 2 + V x * φ x ^ 2) := fun x => by
    have hd : HasDerivAt (fun x => a x + t * φ x) (deriv a x + t * deriv φ x) x :=
      (hda x).hasDerivAt.add ((hdφ x).hasDerivAt.const_mul t)
    rw [hd.deriv]
    ring
  unfold realEnergy
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact (by fun_prop : Continuous fun x => deriv a x ^ 2 / 2 + V x * a x ^ 2).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x =>
      t * (deriv a x * deriv φ x + 2 * V x * a x * φ x)).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun x => deriv a x ^ 2 / 2 + V x * a x ^ 2).add
      (by fun_prop : Continuous fun x => t * (deriv a x * deriv φ x + 2 * V x * a x * φ x))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x =>
      t ^ 2 * (deriv φ x ^ 2 / 2 + V x * φ x ^ 2)).intervalIntegrable _ _

/-- The expansion of the squared norm along a line `a + t φ` of continuous functions. -/
theorem integral_sq_add_mul (ha : Continuous a) (hφ : Continuous φ) (t : ℝ) :
    ∫ x in (0 : ℝ)..L, (a x + t * φ x) ^ 2
      = (∫ x in (0 : ℝ)..L, a x ^ 2) + 2 * t * (∫ x in (0 : ℝ)..L, a x * φ x)
        + t ^ 2 * ∫ x in (0 : ℝ)..L, φ x ^ 2 := by
  have hpt : ∀ x, (a x + t * φ x) ^ 2
      = a x ^ 2 + (2 * t) * (a x * φ x) + t ^ 2 * φ x ^ 2 := fun x => by ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · exact (by fun_prop : Continuous fun x => a x ^ 2).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x => 2 * t * (a x * φ x)).intervalIntegrable _ _
  · exact ((by fun_prop : Continuous fun x => a x ^ 2).add
      (by fun_prop : Continuous fun x => 2 * t * (a x * φ x))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x => t ^ 2 * φ x ^ 2).intervalIntegrable _ _

/-- The first variation of the energy: a real `C²` periodic function that attains the Rayleigh bound
with constant `E` solves $-a''/2 + V a = E a$. -/
theorem solution_of_isMin_real (hV : Continuous V) (hVL : Function.Periodic V L) (hL : 0 < L)
    (E : ℝ)
    (hmin : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → Function.Periodic φ L →
      E * ∫ x in (0 : ℝ)..L, φ x ^ 2 ≤ realEnergy V L φ)
    (ha : ContDiff ℝ 2 a) (hap : Function.Periodic a L)
    (haE : realEnergy V L a = E * ∫ x in (0 : ℝ)..L, a x ^ 2) (x : ℝ) :
    -iteratedDeriv 2 a x / 2 + V x * a x = E * a x := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hca : Continuous a := ha.continuous
  have hc2 : Continuous (iteratedDeriv 2 a) := ha.continuous_iteratedDeriv 2 le_rfl
  set g : ℝ → ℝ := fun x => -iteratedDeriv 2 a x / 2 + (V x - E) * a x with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hgp : Function.Periodic g L := fun x => by
    simp only [hg, periodic_iteratedDeriv hap 2 x, hVL x, hap x]
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → Function.Periodic φ L →
      ∫ x in (0 : ℝ)..L, g x * φ x = 0 := by
    intro φ hφ hφp
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hcφ : Continuous φ := hφ.continuous
    have hca' : Continuous (deriv a) := ha1.continuous_deriv_one
    have hcφ' : Continuous (deriv φ) := hφ1.continuous_deriv_one
    set I1 := ∫ x in (0 : ℝ)..L, deriv a x * deriv φ x with hI1
    set I2 := ∫ x in (0 : ℝ)..L, iteratedDeriv 2 a x * φ x with hI2
    set I3 := ∫ x in (0 : ℝ)..L, V x * a x * φ x with hI3
    set I4 := ∫ x in (0 : ℝ)..L, a x * φ x with hI4
    have hI12 : I1 = -I2 := integral_deriv_mul_deriv_of_periodic ha hap hφ1 hφp
    have hB : (∫ x in (0 : ℝ)..L, deriv a x * deriv φ x + 2 * V x * a x * φ x) = I1 + 2 * I3 := by
      have : ∀ x, 2 * V x * a x * φ x = 2 * (V x * a x * φ x) := fun x => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
      · exact (by fun_prop : Continuous fun x => deriv a x * deriv φ x).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x => 2 * (V x * a x * φ x)).intervalIntegrable _ _
    -- the first variation vanishes
    have hb : (I1 + 2 * I3) - 2 * E * I4 = 0 := by
      apply eq_zero_of_forall_mul_add_sq_nonneg
        (c := realEnergy V L φ - E * (∫ x in (0 : ℝ)..L, φ x ^ 2))
      intro t
      have h1 := hmin (fun x => a x + t * φ x) (ha.add (contDiff_const.mul hφ))
        (fun x => by simp only [hap x, hφp x])
      rw [realEnergy_add_mul hV ha1 hφ1, integral_sq_add_mul hca hcφ, hB, haE] at h1
      have : (I1 + 2 * I3 - 2 * E * I4) * t + (realEnergy V L φ - E * (∫ x in (0 : ℝ)..L, φ x ^ 2)) * t ^ 2
          = (E * (∫ x in (0 : ℝ)..L, a x ^ 2) + t * (I1 + 2 * I3) + t ^ 2 * realEnergy V L φ)
            - E * ((∫ x in (0 : ℝ)..L, a x ^ 2) + 2 * t * I4 + t ^ 2 * (∫ x in (0 : ℝ)..L, φ x ^ 2)) := by
        ring
      rw [this]
      linarith
    have hgφ : ∫ x in (0 : ℝ)..L, g x * φ x = -(1 / 2) * I2 + (I3 - E * I4) := by
      have : ∀ x, g x * φ x = (-(1 / 2)) * (iteratedDeriv 2 a x * φ x)
          + (V x * a x * φ x - E * (a x * φ x)) := fun x => by simp only [hg]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · exact (by fun_prop : Continuous fun x => V x * a x * φ x).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x => E * (a x * φ x)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x => -(1 / 2) * (iteratedDeriv 2 a x * φ x)).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun x => V x * a x * φ x - E * (a x * φ x)).intervalIntegrable _ _
    rw [hgφ]
    linarith
  have := eq_zero_of_forall_integral_mul_eq_zero hL hgc hgp key x
  simp only [hg] at this
  linarith

end

section

/-- If `u` is `C²`, `u'' = W u` and `W` is `C²`, then `u` is `C⁴`. -/
theorem contDiff_four_of_iteratedDeriv_two_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : ℝ → F} {W : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hW : ContDiff ℝ 2 W)
    (heq : ∀ x, iteratedDeriv 2 u x = W x • u x) : ContDiff ℝ 4 u := by
  have h2 : iteratedDeriv 2 u = fun x => W x • u x := funext heq
  have hdd : deriv (deriv u) = fun x => W x • u x := by
    rw [← h2, iteratedDeriv_succ, iteratedDeriv_one]
  have hr : ContDiff ℝ 2 (deriv (deriv u)) := by rw [hdd]; exact hW.smul hu
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu : Differentiable ℝ (deriv u) := by
    have := hu.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have h3 : ContDiff ℝ 3 (deriv u) := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdu, by simp, hr⟩
  rw [show (4 : WithTop ℕ∞) = 3 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨hu1, by simp, h3⟩

end

end SciLean.Theory.Examples.Schrodinger
