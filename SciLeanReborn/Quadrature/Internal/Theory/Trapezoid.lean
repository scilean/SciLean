module

public import SciLeanReborn.Quadrature.Internal.Theory.Rule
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

namespace SciLeanReborn.Theory.Quad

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

/-- A bound on `‖f''‖` on `[a, b]` bounds the second derivative within `[a, b]` there, endpoints
included. Proof: routine (the two agree on `(a, b)`; continuity on `[a, b]`). -/
theorem norm_iteratedDerivWithin_two_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ 2 f (Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ∀ x ∈ Icc a b, ‖iteratedDerivWithin 2 f (Icc a b) x‖ ≤ M := by
  have hcont : ContinuousOn (iteratedDerivWithin 2 f (Icc a b)) (Icc a b) :=
    hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
  have hin : ∀ y ∈ Ioo a b, ‖iteratedDerivWithin 2 f (Icc a b) y‖ ≤ M := fun y hy => by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hf.contDiffAt (Icc_mem_nhds hy.1 hy.2)) (Ioo_subset_Icc_self hy)]
    exact hM y (Ioo_subset_Icc_self hy)
  intro x hx
  have hxc : x ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hx
  exact ContinuousWithinAt.closure_le hxc ((hcont x hx).norm.mono Ioo_subset_Icc_self)
    continuousWithinAt_const hin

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

/-- Error of the composite trapezoid rule for an integrand with values in a real Banach space:
`‖T_m f - ∫ₐᵇ f‖ ≤ (b - a) h² / 12 · M` with `h = (b - a)/m` and `‖f''‖ ≤ M` on `[a, b]`.
Proof: routine (a norm-one functional `φ` with `φ v = ‖v‖` reduces it to the scalar
`abs_trapezoidal_error_le` for `φ ∘ f`). -/
theorem trapezoid_composite_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (hm : 0 < m) (f : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv 2 f x‖ ≤ M) :
    ‖ruleComposite ![-1, 1] ![1, 1] m f a b - ∫ x in a..b, f x‖ ≤
      (b - a) * ((b - a) / m) ^ 2 / 12 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  set v := ruleComposite ![-1, 1] ![1, 1] m f a b - ∫ x in a..b, f x with hv_def
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    have := sub_nonneg.mpr hab
    positivity
  obtain ⟨φ, hφ1, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hint : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable_of_Icc hab
  have hcomp : φ v = trapezoidal_error (φ ∘ f) m a b := by
    rw [hv_def, map_sub, trapezoidal_error, ← ruleComposite_trapezoid_eq m hm,
      ← φ.intervalIntegral_comp_comm hint]
    congr 1
    simp only [ruleComposite, ruleApply, map_sum, map_smul, Function.comp_apply]
  have hφf : ContDiffOn ℝ 2 (φ ∘ f) (Icc a b) := φ.contDiff.comp_contDiffOn hf
  have hD : a < b → ∀ x ∈ Icc a b, |iteratedDerivWithin 2 (φ ∘ f) (Icc a b) x| ≤ M := by
    intro hlt x hx
    have hfD := norm_iteratedDerivWithin_two_le f hlt hf M hM x hx
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      φ.iteratedFDerivWithin_comp_left (hf x hx) (uniqueDiffOn_Icc hlt) hx le_rfl]
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin] at hfD
    calc _ = ‖φ (iteratedFDerivWithin ℝ 2 f (Icc a b) x fun _ => 1)‖ := rfl
      _ ≤ ‖φ‖ * ‖iteratedFDerivWithin ℝ 2 f (Icc a b) x fun _ => 1‖ := φ.le_opNorm _
      _ ≤ M := by rw [hφ1, one_mul]; exact hfD
  have hφv' : φ v = ‖v‖ := by simpa using hφv
  calc ‖v‖ = φ v := hφv'.symm
    _ ≤ |trapezoidal_error (φ ∘ f) m a b| := hcomp ▸ le_abs_self _
    _ ≤ _ := abs_trapezoidal_error_le _ m hm hab hφf hM0 hD

end SciLeanReborn.Theory.Quad
