/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Theory: calculus over one period

Facts about periodic functions used to turn the first variation of the energy into the
Schrödinger equation.

* `periodic_deriv`, `periodic_iteratedDeriv`: derivatives of a periodic function are periodic.
* `integral_deriv_mul_deriv_of_periodic`: integration by parts over one period has no boundary
  terms.
* `periodicBump`: a smooth periodic bump supported near one point of each period.
* `eq_zero_of_forall_integral_mul_eq_zero`: a continuous periodic function that integrates to zero
  against every `C²` periodic test function vanishes.
-/

@[expose] public section

namespace SciLean.Theory.Examples.Schrodinger

open MeasureTheory Real

section

variable {L : ℝ}

/-- The derivative of a periodic function is periodic with the same period. -/
theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : Function.Periodic f L) : Function.Periodic (deriv f) L := fun x => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g x) (funext hf)

/-- Every iterated derivative of a periodic function is periodic with the same period. -/
theorem periodic_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : Function.Periodic f L) (k : ℕ) : Function.Periodic (iteratedDeriv k f) L := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih

/-- Integration by parts over one period has no boundary terms: for a `C²` periodic `a` and a `C¹`
periodic `φ`, `∫ a' φ' = -∫ a'' φ`. -/
theorem integral_deriv_mul_deriv_of_periodic {a φ : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hap : Function.Periodic a L) (hφ : ContDiff ℝ 1 φ) (hφp : Function.Periodic φ L) :
    ∫ x in (0 : ℝ)..L, deriv a x * deriv φ x = -∫ x in (0 : ℝ)..L, iteratedDeriv 2 a x * φ x := by
  have hda : Differentiable ℝ (deriv a) := by
    have := ha.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at this
  have hu : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (deriv a) (iteratedDeriv 2 a x) x := fun x _ => by
    have h : iteratedDeriv 2 a = deriv (deriv a) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h]
    exact (hda x).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt φ (deriv φ x) x := fun x _ =>
    (hφ.differentiable (by norm_num) x).hasDerivAt
  have hc2 : Continuous (iteratedDeriv 2 a) := ha.continuous_iteratedDeriv 2 le_rfl
  have hcφ : Continuous (deriv φ) := hφ.continuous_deriv_one
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hc2.intervalIntegrable _ _) (hcφ.intervalIntegrable _ _)
  rw [this]
  have h1 : deriv a L = deriv a 0 := by simpa using periodic_deriv hap 0
  have h2 : φ L = φ 0 := by simpa using hφp 0
  rw [h1, h2]
  ring

end

noncomputable section

/-- A smooth bump of period `L`, centred at `x₀`, positive within `δ` of `x₀` and zero elsewhere in
the period. -/
def periodicBump (L x₀ δ : ℝ) (x : ℝ) : ℝ :=
  expNegInvGlue (Real.cos (2 * π * (x - x₀) / L) - Real.cos (2 * π * δ / L))

variable {L x₀ δ : ℝ}

/-- The periodic bump is `C²` (indeed smooth). -/
theorem periodicBump_contDiff (L x₀ δ : ℝ) : ContDiff ℝ 2 (periodicBump L x₀ δ) := by
  unfold periodicBump
  exact expNegInvGlue.contDiff.comp
    ((Real.contDiff_cos.comp (by fun_prop)).sub contDiff_const)

/-- The periodic bump has period `L`. -/
theorem periodicBump_periodic (hL : L ≠ 0) (x₀ δ : ℝ) : Function.Periodic (periodicBump L x₀ δ) L :=
  fun x => by
    unfold periodicBump
    have : 2 * π * (x + L - x₀) / L = 2 * π * (x - x₀) / L + 2 * π := by field_simp; ring
    rw [this, Real.cos_add_two_pi]

/-- The periodic bump is nonnegative. -/
theorem periodicBump_nonneg (L x₀ δ x : ℝ) : 0 ≤ periodicBump L x₀ δ x :=
  expNegInvGlue.nonneg _

/-- The periodic bump is positive at its centre. -/
theorem periodicBump_pos (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) :
    0 < periodicBump L x₀ δ x₀ := by
  unfold periodicBump
  apply expNegInvGlue.pos_of_pos
  have h1 : 2 * π * δ / L < π := by
    rw [div_lt_iff₀ hL]; nlinarith [Real.pi_pos]
  have h2 : 0 < 2 * π * δ / L := by positivity
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h1.le h2
  rw [Real.cos_zero] at this
  rw [sub_self, mul_zero, zero_div, Real.cos_zero]
  linarith

/-- The periodic bump vanishes in the period at distance at least `δ` from the centre. -/
theorem periodicBump_eq_zero (hL : 0 < L) (hδ : 0 < δ) {x : ℝ} (hx : |x - x₀| ≤ L / 2)
    (hxδ : δ ≤ |x - x₀|) : periodicBump L x₀ δ x = 0 := by
  unfold periodicBump
  rw [expNegInvGlue.zero_of_nonpos]
  have h1 : 2 * π * δ / L ≤ 2 * π * |x - x₀| / L := by gcongr
  have h2 : 2 * π * |x - x₀| / L ≤ π := by
    rw [div_le_iff₀ hL]; nlinarith [Real.pi_pos]
  have h3 : Real.cos (2 * π * (x - x₀) / L) = Real.cos (2 * π * |x - x₀| / L) := by
    rw [← Real.cos_abs (2 * π * (x - x₀) / L), abs_div, abs_mul, abs_of_pos hL,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  linarith

end

section

variable {L : ℝ} {g : ℝ → ℝ}

/-- The positive case of the fundamental lemma: if `g x₀ > 0`, some `C²` periodic test function
has a positive integral against `g`. -/
theorem exists_test_integral_pos (hL : 0 < L) (hg : Continuous g) (hgp : Function.Periodic g L)
    {x₀ : ℝ} (hx₀ : 0 < g x₀) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧ 0 < ∫ x in (0 : ℝ)..L, g x * φ x := by
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.1 (hg.continuousAt.eventually (lt_mem_nhds hx₀))
  set δ : ℝ := min (ε / 2) (L / 4) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδL : δ < L / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨periodicBump L x₀ δ, periodicBump_contDiff L x₀ δ,
    periodicBump_periodic hL.ne' x₀ δ, ?_⟩
  have hper : Function.Periodic (fun x => g x * periodicBump L x₀ δ x) L := fun x => by
    simp only [hgp x, periodicBump_periodic hL.ne' x₀ δ x]
  have hcont : Continuous fun x => g x * periodicBump L x₀ δ x :=
    hg.mul (periodicBump_contDiff L x₀ δ).continuous
  have hnn : ∀ x, |x - x₀| ≤ L / 2 → 0 ≤ g x * periodicBump L x₀ δ x := fun x hx => by
    by_cases h : |x - x₀| < δ
    · have : 0 < g x := hεg (by rw [Real.dist_eq]; linarith)
      exact mul_nonneg this.le (periodicBump_nonneg _ _ _ _)
    · rw [periodicBump_eq_zero hL hδpos hx (not_lt.1 h), mul_zero]
  have hI := hper.intervalIntegral_add_eq 0 (x₀ - L / 2)
  rw [zero_add] at hI
  rw [hI]
  have hlt : x₀ - L / 2 < x₀ - L / 2 + L := by linarith
  refine intervalIntegral.integral_pos hlt hcont.continuousOn (fun x hx => hnn x ?_)
    ⟨x₀, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  · exact mul_pos hx₀ (periodicBump_pos hL hδpos hδL)

/-- The fundamental lemma of the calculus of variations on a period: a continuous periodic function
that integrates to zero against every `C²` periodic test function is zero. -/
theorem eq_zero_of_forall_integral_mul_eq_zero (hL : 0 < L) (hg : Continuous g)
    (hgp : Function.Periodic g L)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → Function.Periodic φ L →
      ∫ x in (0 : ℝ)..L, g x * φ x = 0) (x : ℝ) : g x = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨φ, hφ, hφp, hpos⟩ := exists_test_integral_pos hL hg.neg
      (fun y => by simp only [Pi.neg_apply, hgp y]) (x₀ := x) (by simpa using hneg)
    have := h φ hφ hφp
    simp only [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, this, neg_zero] at hpos
    exact lt_irrefl _ hpos
  · obtain ⟨φ, hφ, hφp, hpos⟩ := exists_test_integral_pos hL hg hgp hpos
    exact hpos.ne' (h φ hφ hφp)

end

end SciLean.Theory.Examples.Schrodinger
