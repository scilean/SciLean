/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Strictly unimodal functions

The hypothesis of the scalar minimization theorems. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Optim

/-- Strict unimodality on `[a, b]` with minimizer `z`. -/
def StrictUnimodalOn (f : ℝ → ℝ) (a b z : ℝ) : Prop :=
  z ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a z) ∧ StrictMonoOn f (Set.Icc z b)

/-- The comparison `f u ≤ f v` with `u < v` puts the minimizer left of `v`.
Proof: routine. -/
theorem lt_of_unimodal_le {f : ℝ → ℝ} {a b z u v : ℝ} (hu : StrictUnimodalOn f a b z)
    (hu' : u ∈ Set.Icc a b) (_hv' : v ∈ Set.Icc a b) (huv : u < v) (h : f u ≤ f v) : z < v := by
  by_contra hzv
  have hvz : v ≤ z := not_lt.1 hzv
  have := hu.2.1 ⟨hu'.1, huv.le.trans hvz⟩ ⟨hu'.1.trans huv.le, hvz⟩ huv
  exact absurd h (not_le.2 this)

/-- The comparison `f v ≤ f u` with `u < v` puts the minimizer right of `u`.
Proof: routine. -/
theorem lt_of_unimodal_ge {f : ℝ → ℝ} {a b z u v : ℝ} (hu : StrictUnimodalOn f a b z)
    (hu' : u ∈ Set.Icc a b) (hv' : v ∈ Set.Icc a b) (huv : u < v) (h : f v ≤ f u) : u < z := by
  by_contra hzu
  have hzu : z ≤ u := not_lt.1 hzu
  have := hu.2.2 ⟨hzu, hu'.2⟩ ⟨hzu.trans huv.le, hv'.2⟩ huv
  exact absurd h (not_le.2 this)

end SciLean.Optim
