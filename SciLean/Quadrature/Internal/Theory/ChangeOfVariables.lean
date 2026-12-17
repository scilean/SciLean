/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The change of variables behind improper integrals

`integrateOn f .univ` integrates `f` over `ℝ` through `x = t / (1 - t²)` on `(-1, 1)`;
`integral_univ_eq_transformed` says the substitution is exact. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

/-- The substitution `t ↦ t / (1 - t²)` has the derivative `(1 + t²)/(1 - t²)²` on `(-1, 1)`.
Proof: routine. -/
theorem hasDerivAt_univ_map {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => t / (1 - t ^ 2)) ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
  have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub 1)
  have h := (hasDerivAt_id' t).div h1 hne
  have e : (1 + t ^ 2) / (1 - t ^ 2) ^ 2 = (1 * (1 - t ^ 2) - t * -(2 * t)) / (1 - t ^ 2) ^ 2 := by
    ring
  rw [e]
  exact h

/-- The substitution `t ↦ t / (1 - t²)` is injective on `(-1, 1)`.
Proof: routine (`a/(1-a²) = b/(1-b²)` gives `(a - b)(1 + a b) = 0` and `1 + a b > 0`). -/
theorem injOn_univ_map : Set.InjOn (fun t : ℝ => t / (1 - t ^ 2)) (Set.Ioo (-1 : ℝ) 1) := by
  intro a ha b hb h
  have hna : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  have hnb : 1 - b ^ 2 ≠ 0 := by nlinarith [hb.1, hb.2]
  simp only at h
  rw [div_eq_div_iff hna hnb] at h
  have hab : (a - b) * (1 + a * b) = 0 := by linear_combination h
  have hpos : 0 < 1 + a * b := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  rcases mul_eq_zero.mp hab with h | h
  · linarith
  · linarith

/-- The substitution `t ↦ t / (1 - t²)` maps `(-1, 1)` onto `ℝ`: `x` is the image of
`2x / (1 + √(1 + 4x²))`. Proof: routine. -/
theorem image_univ_map :
    (fun t : ℝ => t / (1 - t ^ 2)) '' Set.Ioo (-1 : ℝ) 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  set s : ℝ := Real.sqrt (1 + 4 * x ^ 2) with hs_def
  have hs2 : s ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    rw [hs_def]
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have hpos : 0 < 1 + s := by linarith
  have habs : |2 * x| < 1 + s := abs_lt_of_sq_lt_sq (by nlinarith) hpos.le
  have h1 : 1 - (2 * x / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp
    nlinarith [hs2]
  refine ⟨2 * x / (1 + s), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ hpos]
    linarith [(abs_lt.mp habs).1]
  · rw [div_lt_one hpos]
    linarith [(abs_lt.mp habs).2]
  · simp only
    rw [h1]
    field_simp

/-- The change of variables behind `integrateOn f .univ` is exact: for integrable `f` the
transformed integral over `(-1, 1)` equals `∫ x, f x` (the identity holds for every `f`, also
non-integrable ones, where both sides are `0`; the hypothesis is kept for the statement).
Proof: planned (`x = t / (1 - t²)` is a smooth increasing bijection `(-1, 1) → ℝ` with derivative
`(1 + t²)/(1 - t²)²`; `intervalIntegral.integral_comp_mul_deriv` /
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`). -/
theorem integral_univ_eq_transformed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) (_hf : MeasureTheory.Integrable f) :
    ∫ x, f x = ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)) := by
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (-1 : ℝ) 1) (f := fun t : ℝ => t / (1 - t ^ 2))
    (f' := fun t : ℝ => (1 + t ^ 2) / (1 - t ^ 2) ^ 2) measurableSet_Ioo
    (fun t ht => (hasDerivAt_univ_map ht).hasDerivWithinAt) injOn_univ_map f
  rw [image_univ_map, MeasureTheory.setIntegral_univ] at hchange
  rw [hchange, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  rw [abs_of_nonneg (by positivity)]

end SciLean.Theory.Quad
