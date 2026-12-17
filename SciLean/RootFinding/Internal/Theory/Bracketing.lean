/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bisection: the exact recurrence

`bisectStep` is one halving of a bracket, `exists_root_of_mul_nonpos` the intermediate value
theorem for a sign-changing bracket, and the iterate lemmas say that `(bisectStep f)^[k] (a, b)` is
a sign-changing bracket inside `[a, b]` of width `(b - a) / 2 ^ k`. Mathlib only: no scalar-class
or `Impl` imports.
-/

@[expose] public section

namespace SciLean.Theory.Roots

/-- One bisection step on the bracket `p = (a, b)`: with `m = (a + b) / 2`, keep `(a, m)` if
`f a * f m ≤ 0` and `(m, b)` otherwise. This is the recurrence that `Impl.Roots.bisectionLoop`
computes (the midpoint `(a + b) / 2` and the test `fa * fm ≤ 0`). -/
noncomputable def bisectStep (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let m := (p.1 + p.2) / 2
  if f p.1 * f m ≤ 0 then (p.1, m) else (m, p.2)

/-- A continuous function with `f a * f b ≤ 0` has a root in `[a, b]`.
Proof: routine. -/
theorem exists_root_of_mul_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hs : f a * f b ≤ 0) :
    ∃ x ∈ Set.Icc a b, f x = 0 := by
  rcases lt_trichotomy (f a) 0 with ha | ha | ha
  · have hb : 0 ≤ f b := by
      by_contra h
      have := mul_pos_of_neg_of_neg ha (not_le.mp h)
      linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb⟩
    exact ⟨x, hx, hfx⟩
  · exact ⟨a, ⟨le_rfl, hab⟩, ha⟩
  · have hb : f b ≤ 0 := by
      by_contra h
      have := mul_pos ha (not_le.mp h)
      linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
    exact ⟨x, hx, hfx⟩

/-- `exists_root_of_mul_nonpos` for a bracket whose endpoints are in either order.
Proof: routine. -/
theorem exists_root_of_mul_nonpos_uIcc {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Set.uIcc a b)) (hs : f a * f b ≤ 0) :
    ∃ x ∈ Set.uIcc a b, f x = 0 := by
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab] at hc ⊢
    exact exists_root_of_mul_nonpos hab hc hs
  · rw [Set.uIcc_of_ge hab] at hc ⊢
    exact exists_root_of_mul_nonpos hab hc (by rwa [mul_comm])

/-- A bisection step keeps the sign change of the bracket.
Proof: routine. -/
theorem bisectStep_mul_nonpos (f : ℝ → ℝ) (p : ℝ × ℝ) (hs : f p.1 * f p.2 ≤ 0) :
    f (bisectStep f p).1 * f (bisectStep f p).2 ≤ 0 := by
  unfold bisectStep
  dsimp only
  split_ifs with h
  · exact h
  · have hn : 0 < f p.1 * f ((p.1 + p.2) / 2) := not_le.mp h
    by_contra hc
    have h2 := mul_pos hn (not_le.mp hc)
    have h3 : (f ((p.1 + p.2) / 2)) ^ 2 * (f p.1 * f p.2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs
    nlinarith

/-- A bisection step halves the width of the bracket.
Proof: routine. -/
theorem bisectStep_sub (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (bisectStep f p).2 - (bisectStep f p).1 = (p.2 - p.1) / 2 := by
  unfold bisectStep
  dsimp only
  split_ifs <;> simp <;> ring

/-- A bisection step of an ordered bracket stays ordered and inside it.
Proof: routine. -/
theorem bisectStep_le (f : ℝ → ℝ) (p : ℝ × ℝ) (h : p.1 ≤ p.2) :
    p.1 ≤ (bisectStep f p).1 ∧ (bisectStep f p).1 ≤ (bisectStep f p).2 ∧
      (bisectStep f p).2 ≤ p.2 := by
  unfold bisectStep
  dsimp only
  split_ifs <;> simp <;> constructor <;> linarith

/-- The `k`-th bracket of bisection from `(a, b)` keeps the sign change.
Proof: routine. -/
theorem bisectStep_iterate_mul_nonpos (f : ℝ → ℝ) (a b : ℝ) (hs : f a * f b ≤ 0) (k : ℕ) :
    f ((bisectStep f)^[k] (a, b)).1 * f ((bisectStep f)^[k] (a, b)).2 ≤ 0 := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact bisectStep_mul_nonpos f _ ih

/-- The `k`-th bracket of bisection from `(a, b)` has width `(b - a) / 2 ^ k`.
Proof: routine. -/
theorem bisectStep_iterate_sub (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    ((bisectStep f)^[k] (a, b)).2 - ((bisectStep f)^[k] (a, b)).1 = (b - a) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bisectStep_sub, ih, pow_succ]
    ring

/-- The `k`-th bracket of bisection from `(a, b)` is ordered and inside `[a, b]`.
Proof: routine. -/
theorem bisectStep_iterate_mem (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (k : ℕ) :
    a ≤ ((bisectStep f)^[k] (a, b)).1 ∧
      ((bisectStep f)^[k] (a, b)).1 ≤ ((bisectStep f)^[k] (a, b)).2 ∧
      ((bisectStep f)^[k] (a, b)).2 ≤ b := by
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := bisectStep_le f _ h2
    exact ⟨h1.trans g1, g2, g3.trans h3⟩

/-- A root of a continuous function lies in every sign-changing ordered bracket, and the midpoint
of the bracket is within half its width of it.
Proof: routine. -/
theorem exists_root_midpoint_error_le {f : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2)
    (hc : ContinuousOn f (Set.Icc p.1 p.2)) (hs : f p.1 * f p.2 ≤ 0) :
    ∃ x ∈ Set.Icc p.1 p.2, f x = 0 ∧ |(p.1 + p.2) / 2 - x| ≤ (p.2 - p.1) / 2 := by
  obtain ⟨x, hx, hfx⟩ := exists_root_of_mul_nonpos hp hc hs
  refine ⟨x, hx, hfx, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [hx.1, hx.2]

/-- After `k` bisection steps from a sign-changing bracket `[a, b]` of a continuous function, the
midpoint of the current bracket is within `(b - a) / 2 ^ (k + 1)` of a root in `[a, b]`.
Proof: routine. -/
theorem bisectStep_iterate_error_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hs : f a * f b ≤ 0)
    (hc : ContinuousOn f (Set.Icc a b)) (k : ℕ) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(((bisectStep f)^[k] (a, b)).1 + ((bisectStep f)^[k] (a, b)).2) / 2 - x| ≤
        (b - a) / 2 ^ (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := bisectStep_iterate_mem f a b hab k
  obtain ⟨x, hx, hfx, hxe⟩ := exists_root_midpoint_error_le h2
    (hc.mono (Set.Icc_subset_Icc h1 h3)) (bisectStep_iterate_mul_nonpos f a b hs k)
  refine ⟨x, ⟨h1.trans hx.1, hx.2.trans h3⟩, hfx, hxe.trans (le_of_eq ?_)⟩
  rw [bisectStep_iterate_sub, pow_succ]
  field_simp
