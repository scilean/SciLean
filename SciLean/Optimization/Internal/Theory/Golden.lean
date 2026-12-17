/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SciLean.Optimization.Internal.Theory.Unimodal

/-!
# Golden-section search

The golden-section step on a bracket, its bracket invariant on a strictly unimodal function and its
shrink factor `1/φ`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Optim

open SciLean.Optim

/-- The inverse golden ratio `1/φ = (√5 - 1) / 2`.
Proof: routine. -/
noncomputable def invPhi : ℝ := (Real.sqrt 5 - 1) / 2

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt5 : 2 < Real.sqrt 5 := by
  nlinarith [Real.sqrt_nonneg 5, sqrt5_sq]

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  nlinarith [Real.sqrt_nonneg 5, sqrt5_sq]

/-- `0 < 1/φ`.
Proof: routine. -/
theorem invPhi_pos : 0 < invPhi := by
  unfold invPhi; linarith [two_lt_sqrt5]

/-- `1/φ < 1`.
Proof: routine. -/
theorem invPhi_lt_one : invPhi < 1 := by
  unfold invPhi; linarith [sqrt5_lt_three]

/-- `1/φ > 1/2`, so that the left interior point is left of the right one.
Proof: routine. -/
theorem half_lt_invPhi : 1 / 2 < invPhi := by
  unfold invPhi; linarith [two_lt_sqrt5]

/-- `(1/φ)² = 1 - 1/φ`.
Proof: routine. -/
theorem invPhi_sq : invPhi ^ 2 = 1 - invPhi := by
  unfold invPhi; nlinarith [sqrt5_sq]

/-- `1/φ = 1 / ((1 + √5) / 2)`.
Proof: routine. -/
theorem invPhi_eq : invPhi = 1 / ((1 + Real.sqrt 5) / 2) := by
  have : 0 < 1 + Real.sqrt 5 := by linarith [Real.sqrt_nonneg 5]
  unfold invPhi
  field_simp
  nlinarith [sqrt5_sq]

/-- The left interior point `b - (b - a) / φ` of the bracket `[a, b]`.
Proof: routine. -/
noncomputable def goldenLeft (a b : ℝ) : ℝ := b - (b - a) * invPhi

/-- The right interior point `a + (b - a) / φ` of the bracket `[a, b]`.
Proof: routine. -/
noncomputable def goldenRight (a b : ℝ) : ℝ := a + (b - a) * invPhi

/-- The left interior point lies in the bracket.
Proof: routine. -/
theorem goldenLeft_mem {a b : ℝ} (h : a ≤ b) : goldenLeft a b ∈ Set.Icc a b := by
  unfold goldenLeft
  have := invPhi_pos; have := invPhi_lt_one
  constructor <;> nlinarith

/-- The right interior point lies in the bracket.
Proof: routine. -/
theorem goldenRight_mem {a b : ℝ} (h : a ≤ b) : goldenRight a b ∈ Set.Icc a b := by
  unfold goldenRight
  have := invPhi_pos; have := invPhi_lt_one
  constructor <;> nlinarith

/-- The interior points are ordered.
Proof: routine. -/
theorem goldenLeft_le_goldenRight {a b : ℝ} (h : a ≤ b) : goldenLeft a b ≤ goldenRight a b := by
  unfold goldenLeft goldenRight
  have := half_lt_invPhi
  nlinarith

/-- The right interior point of `[a, goldenRight a b]` is the left interior point of `[a, b]`.
Proof: routine. -/
theorem goldenRight_goldenRight (a b : ℝ) :
    goldenRight a (goldenRight a b) = goldenLeft a b := by
  unfold goldenRight goldenLeft
  have := invPhi_sq
  linear_combination (b - a) * this

/-- The left interior point of `[goldenLeft a b, b]` is the right interior point of `[a, b]`.
Proof: routine. -/
theorem goldenLeft_goldenLeft (a b : ℝ) :
    goldenLeft (goldenLeft a b) b = goldenRight a b := by
  unfold goldenRight goldenLeft
  have := invPhi_sq
  linear_combination (-(b - a)) * this

/-- One step of golden-section search on a bracket: keep the side of the smaller interior value.
Proof: routine. -/
noncomputable def goldenStep (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if f (goldenLeft p.1 p.2) < f (goldenRight p.1 p.2) then (p.1, goldenRight p.1 p.2)
  else (goldenLeft p.1 p.2, p.2)

/-- A golden-section step shrinks the bracket by `1/φ`.
Proof: routine. -/
theorem goldenStep_width (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (goldenStep f p).2 - (goldenStep f p).1 = (p.2 - p.1) * invPhi := by
  unfold goldenStep goldenLeft goldenRight
  split_ifs <;> ring

/-- `k` golden-section steps shrink the bracket by `(1/φ) ^ k`.
Proof: routine. -/
theorem goldenStep_iterate_width (f : ℝ → ℝ) (p : ℝ × ℝ) (k : ℕ) :
    ((Nat.iterate (goldenStep f) k p).2 - (Nat.iterate (goldenStep f) k p).1) =
      (p.2 - p.1) * invPhi ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', goldenStep_width, ih]
    ring

/-- A golden-section step on a strictly unimodal function keeps the minimizer in the bracket (and
the bracket in `[a, b]`).
Proof: routine. -/
theorem goldenStep_mem {f : ℝ → ℝ} {a b z : ℝ} (hu : StrictUnimodalOn f a b z) {p : ℝ × ℝ}
    (hap : a ≤ p.1) (hpp : p.1 ≤ p.2) (hpb : p.2 ≤ b) (hz : z ∈ Set.Icc p.1 p.2) :
    a ≤ (goldenStep f p).1 ∧ (goldenStep f p).1 ≤ (goldenStep f p).2 ∧
      (goldenStep f p).2 ≤ b ∧ z ∈ Set.Icc (goldenStep f p).1 (goldenStep f p).2 := by
  have hL := goldenLeft_mem hpp
  have hR := goldenRight_mem hpp
  have hLR := goldenLeft_le_goldenRight hpp
  have hLab : goldenLeft p.1 p.2 ∈ Set.Icc a b := ⟨hap.trans hL.1, hL.2.trans hpb⟩
  have hRab : goldenRight p.1 p.2 ∈ Set.Icc a b := ⟨hap.trans hR.1, hR.2.trans hpb⟩
  unfold goldenStep
  split_ifs with hlt
  · have hne : goldenLeft p.1 p.2 < goldenRight p.1 p.2 :=
      lt_of_le_of_ne hLR (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
    have := lt_of_unimodal_le hu hLab hRab hne hlt.le
    exact ⟨hap, hR.1, hR.2.trans hpb, hz.1, this.le⟩
  · rcases hLR.lt_or_eq with hne | heq
    · have := lt_of_unimodal_ge hu hLab hRab hne (not_lt.1 hlt)
      exact ⟨hap.trans hL.1, hL.2, hpb, this.le, hz.2⟩
    · have hpe : p.1 = p.2 := by
        unfold goldenLeft goldenRight at heq
        have := half_lt_invPhi
        nlinarith
      have hLe : goldenLeft p.1 p.2 = p.1 := by
        unfold goldenLeft; rw [← hpe]; ring
      rw [hLe]
      exact ⟨hap, hpe.le, hpb, hz⟩

/-- `k` golden-section steps on a strictly unimodal function keep the minimizer in the bracket.
Proof: routine. -/
theorem goldenStep_iterate_mem {f : ℝ → ℝ} {a b z : ℝ} (hu : StrictUnimodalOn f a b z)
    {p : ℝ × ℝ} (hap : a ≤ p.1) (hpp : p.1 ≤ p.2) (hpb : p.2 ≤ b) (hz : z ∈ Set.Icc p.1 p.2)
    (k : ℕ) :
    a ≤ (Nat.iterate (goldenStep f) k p).1 ∧
      (Nat.iterate (goldenStep f) k p).1 ≤ (Nat.iterate (goldenStep f) k p).2 ∧
      (Nat.iterate (goldenStep f) k p).2 ≤ b ∧
      z ∈ Set.Icc (Nat.iterate (goldenStep f) k p).1 (Nat.iterate (goldenStep f) k p).2 := by
  induction k with
  | zero => exact ⟨hap, hpp, hpb, hz⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact goldenStep_mem hu ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

end SciLean.Theory.Optim
