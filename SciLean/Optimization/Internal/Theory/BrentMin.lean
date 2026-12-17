/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import SciLean.Optimization.Internal.Theory.Unimodal

/-!
# Brent's minimization: the bracket update

The update of the bracket `[a, b]` and the best point `x` after a trial point `u` (Brent 1973,
`localmin`; SciPy `fminbound`), and its invariant on a strictly unimodal function: the minimizer
stays in the bracket, which stays inside `[a₀, b₀]`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Optim

open SciLean.Optim

/-- The bracket update of Brent's minimization, on the bracket `[a, b]`, the best point `x` and
the trial point `u`: the triple is the new `a`, `b` and best point. A trial point that is not worse
than `x` becomes the best point and `x` becomes the endpoint on its side; a worse one becomes the
endpoint on its side.
Proof: routine. -/
noncomputable def brentMinUpdate (f : ℝ → ℝ) (a b x u : ℝ) : ℝ × ℝ × ℝ :=
  if f u ≤ f x then (if u < x then (a, x, u) else (x, b, u))
  else (if u < x then (u, b, x) else (a, u, x))

/-- The invariant of Brent's minimization on `[a₀, b₀]`: the bracket `[a, b]` lies inside it, the
best point `x` lies in the bracket, and the minimizer `z` lies in the bracket.
Proof: routine. -/
def BrentMinInv (_f : ℝ → ℝ) (a₀ b₀ z a b x : ℝ) : Prop :=
  a₀ ≤ a ∧ a ≤ x ∧ x ≤ b ∧ b ≤ b₀ ∧ z ∈ Set.Icc a b

/-- The bracket update keeps the invariant on a strictly unimodal function, for a trial point in
the bracket different from the best point.
Proof: routine (four cases; the comparison lemmas `lt_of_unimodal_le` / `lt_of_unimodal_ge`
place the minimizer on the side of the better point). -/
theorem brentMinUpdate_inv {f : ℝ → ℝ} {a₀ b₀ z a b x u : ℝ} (hu : StrictUnimodalOn f a₀ b₀ z)
    (h : BrentMinInv f a₀ b₀ z a b x) (hu' : u ∈ Set.Icc a b) (hne : u ≠ x) :
    BrentMinInv f a₀ b₀ z (brentMinUpdate f a b x u).1 (brentMinUpdate f a b x u).2.1
      (brentMinUpdate f a b x u).2.2 := by
  obtain ⟨h1, h2, h3, h4, hz⟩ := h
  have hx : x ∈ Set.Icc a₀ b₀ := ⟨h1.trans h2, h3.trans h4⟩
  have hu₀ : u ∈ Set.Icc a₀ b₀ := ⟨h1.trans hu'.1, hu'.2.trans h4⟩
  unfold brentMinUpdate
  by_cases hf : f u ≤ f x <;> by_cases hlt : u < x
  · have := lt_of_unimodal_le hu hu₀ hx hlt hf
    simp only [hf, hlt, ↓reduceIte]
    exact ⟨h1, hu'.1, hlt.le, h3.trans h4, hz.1, this.le⟩
  · have hlt' : x < u := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
    have := lt_of_unimodal_ge hu hx hu₀ hlt' hf
    simp only [hf, hlt, ↓reduceIte]
    exact ⟨h1.trans h2, hlt'.le, hu'.2, h4, this.le, hz.2⟩
  · have := lt_of_unimodal_ge hu hu₀ hx hlt (not_le.1 hf).le
    simp only [hf, hlt, ↓reduceIte]
    exact ⟨h1.trans hu'.1, hlt.le, h3, h4, this.le, hz.2⟩
  · have hlt' : x < u := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
    have := lt_of_unimodal_le hu hx hu₀ hlt' (not_le.1 hf).le
    simp only [hf, hlt, ↓reduceIte]
    exact ⟨h1, h2, hlt'.le, hu'.2.trans h4, hz.1, this.le⟩

/-- The invariant holds for the whole interval and any best point in it.
Proof: routine. -/
theorem brentMinInv_init {f : ℝ → ℝ} {a₀ b₀ z x : ℝ} (_hab : a₀ ≤ b₀) (hx : x ∈ Set.Icc a₀ b₀)
    (hu : StrictUnimodalOn f a₀ b₀ z) : BrentMinInv f a₀ b₀ z a₀ b₀ x :=
  ⟨le_rfl, hx.1, hx.2, le_rfl, hu.1⟩

/-- Under the invariant the best point is within the bracket width of the minimizer.
Proof: routine. -/
theorem BrentMinInv.abs_sub_le {f : ℝ → ℝ} {a₀ b₀ z a b x : ℝ} (h : BrentMinInv f a₀ b₀ z a b x) :
    |x - z| ≤ b - a := by
  obtain ⟨-, h2, h3, -, hz1, hz2⟩ := h
  rw [abs_le]
  constructor <;> linarith

/-- Clamping a point to `[a, b]` lands in `[a, b]` (for `a ≤ b`).
Proof: routine. -/
theorem clamp_mem {a b : ℝ} (hab : a ≤ b) (u : ℝ) : max a (min b u) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

end SciLean.Theory.Optim
