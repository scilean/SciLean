/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.Seminorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The composite trapezoid rule: error bound

The composite rule with nodes `±1` and weights `1` is Mathlib's `trapezoidal_integral`, and its
error on `[a, b]` with `m` subintervals is at most `(b - a) h² / 12 · M` when `‖f''‖ ≤ M`, for
integrands in any real Banach space. The scalar case is Mathlib's `trapezoidal_error_le_of_c2`;
the vector case reduces to it through a norm-one functional. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Set MeasureTheory
open scoped Interval

/-- The composite rule with nodes `±1` and weights `1` is Mathlib's trapezoidal rule.
Proof: routine (`sum_trapezoidal_integral_adjacent_intervals`). -/
theorem ruleComposite_trapezoid_eq (m : ℕ) (hm : 0 < m) (g : ℝ → ℝ) (a b : ℝ) :
    ruleComposite ![-1, 1] ![1, 1] m g a b = trapezoidal_integral g m a b := by
  have hb : a + (m : ℝ) * ((b - a) / m) = b := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring
  conv_rhs => rw [← hb]
  rw [← sum_trapezoidal_integral_adjacent_intervals hm, ruleComposite,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trapezoidal_integral_one, ruleApply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  congr 2 <;> ring_nf

/-- The scalar error bound in the form used here: `|g''| ≤ M` within `[a, b]`.
Proof: routine (`trapezoidal_error_le_of_c2`; the second derivative within `[a, b]` vanishes off
`[a, b]`). -/
theorem abs_trapezoidal_error_le (g : ℝ → ℝ) (m : ℕ) (hm : 0 < m) {a b : ℝ} (hab : a ≤ b)
    (hg : ContDiffOn ℝ 2 g (Icc a b)) {M : ℝ} (hM0 : 0 ≤ M)
    (hD : a < b → ∀ x ∈ Icc a b, |iteratedDerivWithin 2 g (Icc a b) x| ≤ M) :
    |trapezoidal_error g m a b| ≤ (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  rcases hab.lt_or_eq with hlt | rfl
  · have hfpp : ∀ x, |iteratedDerivWithin 2 g [[a, b]] x| ≤ M := by
      intro x
      rw [uIcc_of_le hab]
      by_cases hx : x ∈ Icc a b
      · exact hD hlt x hx
      · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]),
          abs_zero]
        exact hM0
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine (trapezoidal_error_le_of_c2 (by rwa [uIcc_of_le hab]) hfpp hm).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    field_simp
  · simp [trapezoidal_error_eq]

/-- Error of the composite trapezoid rule for an integrand with values in a real Banach space,
measured in a continuous seminorm `p`: `p (T_m f - ∫ₐᵇ f) ≤ (b - a) h² / 12 · M` with
`h = (b - a)/m` and `p (f'') ≤ M` on `[a, b]`.
Proof: routine (a functional `φ` with `φ v = p v` and `|φ w| ≤ p w`, `exists_dual_le_seminorm`,
reduces it to the scalar `abs_trapezoidal_error_le` for `φ ∘ f`). -/
theorem trapezoid_composite_error_le_seminorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : Seminorm ℝ E) (hp : Continuous p) (m : ℕ)
    (hm : 0 < m) (f : ℝ → E) (a b : ℝ) (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (M : ℝ) (hM : ∀ x ∈ Set.Icc a b, p (iteratedDeriv 2 f x) ≤ M) :
    p (ruleComposite ![-1, 1] ![1, 1] m f a b - ∫ x in a..b, f x) ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  have hM0 : 0 ≤ M := (apply_nonneg p _).trans (hM a ⟨le_rfl, hab⟩)
  set v := ruleComposite ![-1, 1] ![1, 1] m f a b - ∫ x in a..b, f x with hv_def
  obtain ⟨φ, hφv, hφp⟩ := exists_dual_le_seminorm p hp v
  have hint : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable_of_Icc hab
  have hcomp : φ v = trapezoidal_error (φ ∘ f) m a b := by
    rw [hv_def, map_sub, trapezoidal_error, ← ruleComposite_trapezoid_eq m hm,
      ← φ.intervalIntegral_comp_comm hint]
    congr 1
    simp only [ruleComposite, ruleApply, map_sum, map_smul, Function.comp_apply]
  have hφf : ContDiffOn ℝ 2 (φ ∘ f) (Icc a b) := φ.contDiff.comp_contDiffOn hf
  have hD : a < b → ∀ x ∈ Icc a b, |iteratedDerivWithin 2 (φ ∘ f) (Icc a b) x| ≤ M := by
    intro hlt x hx
    have hfD := seminorm_iteratedDerivWithin_le p hp 2 f hlt hf M hM x hx
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      φ.iteratedFDerivWithin_comp_left (hf x hx) (uniqueDiffOn_Icc hlt) hx le_rfl]
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin] at hfD
    exact (hφp _).trans hfD
  calc p v = φ v := hφv.symm
    _ ≤ |trapezoidal_error (φ ∘ f) m a b| := hcomp ▸ le_abs_self _
    _ ≤ _ := abs_trapezoidal_error_le _ m hm hab hφf hM0 hD

/-- Error of the composite trapezoid rule for an integrand with values in a real Banach space:
`‖T_m f - ∫ₐᵇ f‖ ≤ (b - a) h² / 12 · M` with `h = (b - a)/m` and `‖f''‖ ≤ M` on `[a, b]`.
Proof: routine (`trapezoid_composite_error_le_seminorm` for the norm seminorm). -/
theorem trapezoid_composite_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (hm : 0 < m) (f : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖ruleComposite ![-1, 1] ![1, 1] m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M :=
  trapezoid_composite_error_le_seminorm (normSeminorm ℝ E) continuous_norm m hm f a b hab hf M hM

end SciLean.Theory.Quad
