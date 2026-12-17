/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SciLeanExamples.Schrodinger.Internal.Theory.Problem

/-!
# Theory: real and imaginary parts of a wavefunction

The energy and the squared norm of a complex wavefunction are the sums of those of its real and
imaginary parts. A real function has a real energy `realEnergy`, which agrees with `energy` of its
coercion. The parts of a ground state attain the Rayleigh bound with equality.

* `energy_eq_re_add_im`, `integral_norm_sq_eq_re_add_im`: the splitting.
* `groundEnergy_mul_le_realEnergy`: the Rayleigh bound for a real `C²` periodic function.
* `IsGroundState.realEnergy_re`, `IsGroundState.realEnergy_im`: equality for the parts of a ground
  state.
* `isGroundState_ofReal`: a real state of energy `groundEnergy` is a ground state.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open SciLean.Examples.Schrodinger (energy groundEnergy IsGroundState)

open MeasureTheory

noncomputable section

/-- The energy of a real wavefunction `a` on one cell, in units with $ħ = m = 1$. -/
def realEnergy (V : ℝ → ℝ) (L : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, deriv a x ^ 2 / 2 + V x * a x ^ 2

end

section

variable {V : ℝ → ℝ} {L : ℝ} {a : ℝ → ℝ} {ψ u : ℝ → ℂ}

/-- The squared norm integral of a real function seen as complex. -/
theorem integral_norm_ofReal_sq (L : ℝ) (a : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..L, ‖(a x : ℂ)‖ ^ 2 = ∫ x in (0 : ℝ)..L, a x ^ 2 := by
  congr 1
  ext x
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The energy of a real differentiable function seen as complex is its real energy. -/
theorem energy_ofReal (ha : Differentiable ℝ a) :
    energy V L (fun x => (a x : ℂ)) = realEnergy V L a := by
  unfold energy realEnergy
  congr 1
  ext x
  rw [(ha x).hasDerivAt.ofReal_comp.deriv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The derivative of the real part is the real part of the derivative. -/
theorem deriv_re (hu : Differentiable ℝ u) (x : ℝ) :
    deriv (fun x => (u x).re) x = (deriv u x).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hu x).hasDerivAt).deriv

/-- The derivative of the imaginary part is the imaginary part of the derivative. -/
theorem deriv_im (hu : Differentiable ℝ u) (x : ℝ) :
    deriv (fun x => (u x).im) x = (deriv u x).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hu x).hasDerivAt).deriv

/-- The squared norm integral is the sum of those of the real and imaginary parts. -/
theorem integral_norm_sq_eq_re_add_im (hu : Continuous u) :
    ∫ x in (0 : ℝ)..L, ‖u x‖ ^ 2
      = (∫ x in (0 : ℝ)..L, (u x).re ^ 2) + ∫ x in (0 : ℝ)..L, (u x).im ^ 2 := by
  rw [← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x => (u x).re ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => (u x).im ^ 2).intervalIntegrable _ _)]
  congr 1
  ext x
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Energy is the sum of the real energies of the real and imaginary parts. -/
theorem energy_eq_re_add_im (hV : Continuous V) (hu : ContDiff ℝ 1 u) :
    energy V L u = realEnergy V L (fun x => (u x).re) + realEnergy V L (fun x => (u x).im) := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hc : Continuous u := hu.continuous
  have hdc : Continuous (deriv u) := hu.continuous_deriv_one
  unfold energy realEnergy
  simp only [deriv_re hd, deriv_im hd]
  rw [← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x => (deriv u x).re ^ 2 / 2 + V x * (u x).re ^ 2).intervalIntegrable
      _ _)
    ((by fun_prop : Continuous fun x => (deriv u x).im ^ 2 / 2 + V x * (u x).im ^ 2).intervalIntegrable
      _ _)]
  congr 1
  ext x
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The Rayleigh bound for a real `C²` periodic function. -/
theorem groundEnergy_mul_le_realEnergy (hV : Continuous V) (hL : 0 < L)
    (ha : ContDiff ℝ 2 a) (hap : Function.Periodic a L) :
    groundEnergy V L * ∫ x in (0 : ℝ)..L, a x ^ 2 ≤ realEnergy V L a := by
  have h := groundEnergy_mul_le_energy (V := V) (φ := fun x => (a x : ℂ)) hV hL
    (Complex.ofRealCLM.contDiff.comp ha) (fun x => by simp only [hap x])
  rwa [energy_ofReal (ha.differentiable (by norm_num)), integral_norm_ofReal_sq] at h

/-- The real and imaginary parts of a ground state attain the Rayleigh bound. -/
theorem IsGroundState.realEnergy_re_and_im (hV : Continuous V) (hL : 0 < L)
    (hψ : IsGroundState V L ψ) :
    realEnergy V L (fun x => (ψ x).re)
        = groundEnergy V L * (∫ x in (0 : ℝ)..L, (ψ x).re ^ 2) ∧
      realEnergy V L (fun x => (ψ x).im)
        = groundEnergy V L * (∫ x in (0 : ℝ)..L, (ψ x).im ^ 2) := by
  have h1 : groundEnergy V L * (∫ x in (0 : ℝ)..L, (ψ x).re ^ 2)
      ≤ realEnergy V L (fun x => (ψ x).re) :=
    groundEnergy_mul_le_realEnergy hV hL (Complex.reCLM.contDiff.comp hψ.contDiff)
      (fun x => congrArg Complex.re (hψ.periodic x))
  have h2 : groundEnergy V L * (∫ x in (0 : ℝ)..L, (ψ x).im ^ 2)
      ≤ realEnergy V L (fun x => (ψ x).im) :=
    groundEnergy_mul_le_realEnergy hV hL (Complex.imCLM.contDiff.comp hψ.contDiff)
      (fun x => congrArg Complex.im (hψ.periodic x))
  have h3 := energy_eq_re_add_im (L := L) hV (hψ.contDiff.of_le (by norm_num))
  have h4 := integral_norm_sq_eq_re_add_im (L := L) hψ.contDiff.continuous
  rw [hψ.normalized] at h4
  have h5 := hψ.energy_eq
  have h6 : groundEnergy V L * (∫ x in (0 : ℝ)..L, (ψ x).re ^ 2)
      + groundEnergy V L * (∫ x in (0 : ℝ)..L, (ψ x).im ^ 2) = groundEnergy V L := by
    rw [← mul_add, ← h4, mul_one]
  constructor <;> linarith

/-- The real part of a ground state attains the Rayleigh bound. -/
theorem IsGroundState.realEnergy_re (hV : Continuous V) (hL : 0 < L)
    (hψ : IsGroundState V L ψ) :
    realEnergy V L (fun x => (ψ x).re)
      = groundEnergy V L * ∫ x in (0 : ℝ)..L, (ψ x).re ^ 2 :=
  (IsGroundState.realEnergy_re_and_im hV hL hψ).1

/-- The imaginary part of a ground state attains the Rayleigh bound. -/
theorem IsGroundState.realEnergy_im (hV : Continuous V) (hL : 0 < L)
    (hψ : IsGroundState V L ψ) :
    realEnergy V L (fun x => (ψ x).im)
      = groundEnergy V L * ∫ x in (0 : ℝ)..L, (ψ x).im ^ 2 :=
  (IsGroundState.realEnergy_re_and_im hV hL hψ).2

/-- A real `C²` periodic function of unit norm and energy `groundEnergy` is a ground state. -/
theorem isGroundState_ofReal (ha : ContDiff ℝ 2 a) (hap : Function.Periodic a L)
    (hn : ∫ x in (0 : ℝ)..L, a x ^ 2 = 1) (hE : realEnergy V L a = groundEnergy V L) :
    IsGroundState V L (fun x => (a x : ℂ)) where
  contDiff := Complex.ofRealCLM.contDiff.comp ha
  periodic := fun x => by simp only [hap x]
  normalized := by rw [integral_norm_ofReal_sq, hn]
  energy_eq := by rw [energy_ofReal (ha.differentiable (by norm_num)), hE]

end

end SciLean.Theory.Examples.Schrodinger
