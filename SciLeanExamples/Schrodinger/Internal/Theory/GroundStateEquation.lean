/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import SciLeanExamples.Schrodinger.Internal.Theory.RealParts
public import SciLeanExamples.Schrodinger.Internal.Theory.EulerLagrange

/-!
# Theory: a ground state solves the Schrödinger equation

A ground state `ψ` with energy `E = groundEnergy V L` solves $-ψ''/2 + V ψ = E ψ$, and is `C⁴`
when the potential is `C²`. The same holds for a real function whose coercion is a ground state.

* `IsGroundState.eq`, `IsGroundState.contDiff_four`: the complex statements.
* `IsGroundState.ofReal_eq`, `IsGroundState.ofReal_contDiff_four`: the real statements.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open SciLean.Examples.Schrodinger (energy groundEnergy IsGroundState)

open MeasureTheory

section

variable {V : ℝ → ℝ} {L : ℝ} {ψ u : ℝ → ℂ} {a : ℝ → ℝ}

/-- The second derivative of the real part is the real part of the second derivative. -/
theorem iteratedDeriv_two_re (hu : ContDiff ℝ 2 u) (x : ℝ) :
    iteratedDeriv 2 (fun x => (u x).re) x = (iteratedDeriv 2 u x).re := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv u) := by
    have := hu.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have h1 : deriv (fun x => (u x).re) = fun x => (deriv u x).re := funext (deriv_re hd)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_re hdd, iteratedDeriv_succ,
    iteratedDeriv_one]

/-- The second derivative of the imaginary part is the imaginary part of the second derivative. -/
theorem iteratedDeriv_two_im (hu : ContDiff ℝ 2 u) (x : ℝ) :
    iteratedDeriv 2 (fun x => (u x).im) x = (iteratedDeriv 2 u x).im := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv u) := by
    have := hu.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have h1 : deriv (fun x => (u x).im) = fun x => (deriv u x).im := funext (deriv_im hd)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_im hdd, iteratedDeriv_succ,
    iteratedDeriv_one]

/-- A ground state solves $-ψ''/2 + V ψ = E ψ$ with `E` the ground-state energy. -/
theorem IsGroundState.eq (hV : Continuous V) (hVL : Function.Periodic V L) (hL : 0 < L)
    (hψ : IsGroundState V L ψ) (x : ℝ) :
    -iteratedDeriv 2 ψ x / 2 + (V x : ℂ) * ψ x = (groundEnergy V L : ℂ) * ψ x := by
  have hre2 : ContDiff ℝ 2 (fun x => (ψ x).re) := Complex.reCLM.contDiff.comp hψ.contDiff
  have him2 : ContDiff ℝ 2 (fun x => (ψ x).im) := Complex.imCLM.contDiff.comp hψ.contDiff
  have hre := solution_of_isMin_real hV hVL hL (groundEnergy V L)
    (fun φ hφ hφp => groundEnergy_mul_le_realEnergy hV hL hφ hφp)
    hre2 (fun y => congrArg Complex.re (hψ.periodic y))
    (IsGroundState.realEnergy_re hV hL hψ) x
  have him := solution_of_isMin_real hV hVL hL (groundEnergy V L)
    (fun φ hφ hφp => groundEnergy_mul_le_realEnergy hV hL hφ hφp)
    him2 (fun y => congrArg Complex.im (hψ.periodic y))
    (IsGroundState.realEnergy_im hV hL hψ) x
  have hre' : iteratedDeriv 2 (fun x => (ψ x).re) x = (iteratedDeriv 2 ψ x).re :=
    iteratedDeriv_two_re hψ.contDiff x
  have him' : iteratedDeriv 2 (fun x => (ψ x).im) x = (iteratedDeriv 2 ψ x).im :=
    iteratedDeriv_two_im hψ.contDiff x
  rw [hre'] at hre
  rw [him'] at him
  apply Complex.ext
  · simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  · simp only [Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    linarith

/-- A ground state is `C⁴` when the potential is `C²`. -/
theorem IsGroundState.contDiff_four (hV : ContDiff ℝ 2 V) (hVL : Function.Periodic V L)
    (hL : 0 < L) (hψ : IsGroundState V L ψ) : ContDiff ℝ 4 ψ := by
  refine contDiff_four_of_iteratedDeriv_two_eq (W := fun x => 2 * (V x - groundEnergy V L))
    hψ.contDiff (contDiff_const.mul (hV.sub contDiff_const)) fun x => ?_
  have h := IsGroundState.eq hV.continuous hVL hL hψ x
  rw [Complex.real_smul]
  push_cast
  linear_combination (-2 : ℂ) * h

/-- A real function whose coercion is a ground state solves $-a''/2 + V a = E a$. -/
theorem IsGroundState.ofReal_eq (hV : Continuous V) (hVL : Function.Periodic V L) (hL : 0 < L)
    (ha : IsGroundState V L (fun x => (a x : ℂ))) (x : ℝ) :
    -iteratedDeriv 2 a x / 2 + V x * a x = groundEnergy V L * a x := by
  have ha2 : ContDiff ℝ 2 a := by
    have := Complex.reCLM.contDiff.comp ha.contDiff (n := 2)
    simpa [Function.comp_def] using this
  have hap : Function.Periodic a L := fun y => by
    have := congrArg Complex.re (ha.periodic y)
    simpa using this
  refine solution_of_isMin_real hV hVL hL (groundEnergy V L)
    (fun φ hφ hφp => groundEnergy_mul_le_realEnergy hV hL hφ hφp) ha2 hap ?_ x
  have h1 := ha.energy_eq
  rw [energy_ofReal (ha2.differentiable (by norm_num))] at h1
  have h2 := ha.normalized
  rw [integral_norm_ofReal_sq] at h2
  rw [h1, h2, mul_one]

/-- A real function whose coercion is a ground state is `C⁴` when the potential is `C²`. -/
theorem IsGroundState.ofReal_contDiff_four (hV : ContDiff ℝ 2 V) (hVL : Function.Periodic V L)
    (hL : 0 < L) (ha : IsGroundState V L (fun x => (a x : ℂ))) : ContDiff ℝ 4 a := by
  have ha2 : ContDiff ℝ 2 a := by
    have := Complex.reCLM.contDiff.comp ha.contDiff (n := 2)
    simpa [Function.comp_def] using this
  refine contDiff_four_of_iteratedDeriv_two_eq (W := fun x => 2 * (V x - groundEnergy V L))
    ha2 (contDiff_const.mul (hV.sub contDiff_const)) fun x => ?_
  have h := IsGroundState.ofReal_eq hV.continuous hVL hL ha x
  rw [smul_eq_mul]
  linarith

end

end SciLean.Theory.Examples.Schrodinger
