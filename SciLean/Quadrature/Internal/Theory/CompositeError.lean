/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Internal.Theory.Rule
public import SciLean.Quadrature.Internal.Theory.LocalError
public import SciLean.Quadrature.Internal.Theory.Stability

/-!
# Convergence of a composite rule

A rule exact to degree `d` with nodes in `[-1, 1]` and weight sum `W = ∑ |wᵢ|` has the composite
error `(W/2 + 1)/d! · (b - a) · h^{d+1} · M` on `m` equal panels of width `h = (b - a)/m`, if
`p (f^{(d+1)}) ≤ M` on `[a, b]`: the local error `O(h^{d+2})` of each panel (`LocalError`), summed
over the `m` panels. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Set MeasureTheory
open scoped Interval

/-- Error of the composite rule exact to degree `d`, for an integrand with values in a real Banach
space, measured in a continuous seminorm `p`:
`p (T_m f - ∫ₐᵇ f) ≤ (W/2 + 1)/d! · (b - a) · h^{d+1} · M` with `h = (b - a)/m`, `W = ∑ |wᵢ|` and
`p (f^{(d+1)}) ≤ M` on `[a, b]`.
Proof: routine (`∫ₐᵇ` split into the `m` panels, `intervalIntegral.sum_integral_adjacent_intervals`;
`seminorm_ruleApply_sub_integral_le` on each; `m · h^{d+2} = (b - a) h^{d+1}`). -/
theorem seminorm_ruleComposite_sub_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : Seminorm ℝ E) (hp : Continuous p) {n d : ℕ}
    {x w : Fin n → ℝ} (h : ExactToDegree x w d) (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) (m : ℕ)
    (hm : 0 < m) (f : ℝ → E) {a b : ℝ} (hab : a ≤ b) (hf : ContDiffOn ℝ (d + 1) f (Icc a b))
    (M : ℝ) (hM : ∀ y ∈ Icc a b, p (iteratedDeriv (d + 1) f y) ≤ M) :
    p (ruleComposite x w m f a b - ∫ y in a..b, f y) ≤
      ((∑ i, |w i|) / 2 + 1) / d.factorial * (b - a) * ((b - a) / m) ^ (d + 1) * M := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hmh : (m : ℝ) * ((b - a) / m) = b - a := by field_simp
  set h' := (b - a) / m with hh'
  set K := ((∑ i, |w i|) / 2 + 1) / d.factorial with hK
  have hsub : ∀ k : Fin m, Icc (a + k * h') (a + (k + 1) * h') ⊆ Icc a b := fun k y hy => by
    obtain ⟨h1, h2, h3⟩ := subinterval_subset_Icc hab m k
    exact ⟨h1.trans hy.1, hy.2.trans h3⟩
  have hint : ∀ k : Fin m, IntervalIntegrable f volume (a + k * h') (a + (k + 1) * h') := fun k => by
    obtain ⟨-, h2, -⟩ := subinterval_subset_Icc hab m k
    exact (hf.continuousOn.mono (hsub k)).intervalIntegrable_of_Icc h2
  have hsplit : ∫ y in a..b, f y = ∑ k : Fin m, ∫ y in (a + k * h')..(a + (k + 1) * h'), f y := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
      (a := fun k : ℕ => a + k * h') (n := m) (fun k hk => by
        simpa using hint ⟨k, hk⟩)
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ => ∫ y in (a + (k : ℝ) * h')..(a + ((k : ℝ) + 1) * h'), f y) m]
    push_cast at this
    rw [this]
    simp [hmh]
  unfold ruleComposite
  rw [hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans ?_
  have hpanel : ∀ k : Fin m, p (ruleApply x w f (a + k * h') (a + (k + 1) * h') -
        ∫ y in (a + k * h')..(a + (k + 1) * h'), f y) ≤ K * h' ^ (d + 2) * M := by
    intro k
    obtain ⟨-, h2, -⟩ := subinterval_subset_Icc hab m k
    have := seminorm_ruleApply_sub_integral_le p hp h hx f _ _ h2 (hf.mono (hsub k)) M
      (fun y hy => hM y (hsub k hy))
    rwa [show (a + (k + 1) * h') - (a + k * h') = h' by ring] at this
  refine (Finset.sum_le_sum fun k _ => hpanel k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (m : ℝ) • (K * h' ^ (d + 2) * M) = K * ((m : ℝ) * h') * h' ^ (d + 1) * M := by
        rw [smul_eq_mul]; ring
    _ = _ := by rw [hmh]

end SciLean.Theory.Quad
