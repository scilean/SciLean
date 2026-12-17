/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Theory.RungeKutta
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Theory: the three-stage Runge–Kutta step and the SSP-RK3 convex combination

Mathlib only.

* `rkStep_three`: the unrolled form of `Theory.ODE.rkStep` for three stages.
* `tv_sspRK3_le`: the total variation (any subadditive, positively homogeneous functional) does
  not increase under the SSP-RK3 combination `(1/3) x + (2/3) E₃ ((3/4) x + (1/4) E₂ (E₁ x))` of
  three forward Euler steps `E₁ E₂ E₃` that do not increase it.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open SciLean.Theory.ODE

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Three stages: with `k₀ = f (t + c₀ h) x`, `k₁ = f (t + c₁ h) (x + h • (a₁₀ • k₀))` and
`k₂ = f (t + c₂ h) (x + h • (a₂₀ • k₀ + a₂₁ • k₁))`,
`rkStep a b c f t h x = x + h • (b₀ • k₀ + b₁ • k₁ + b₂ • k₂)`.
Proof: routine. -/
theorem rkStep_three (a : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (f : ℝ → E → E) (t h : ℝ)
    (x : E) :
    rkStep a b c f t h x =
      x + h • (b 0 • f (t + c 0 * h) x +
        b 1 • f (t + c 1 * h) (x + h • (a 1 0 • f (t + c 0 * h) x)) +
        b 2 • f (t + c 2 * h)
          (x + h • (a 2 0 • f (t + c 0 * h) x +
            a 2 1 • f (t + c 1 * h) (x + h • (a 1 0 • f (t + c 0 * h) x))))) := by
  have h0 : rkStages a c f t h x 0 = f (t + c 0 * h) x := by
    rw [rkStages_eq]; simp
  have h1 : rkStages a c f t h x 1 =
      f (t + c 1 * h) (x + h • (a 1 0 • f (t + c 0 * h) x)) := by
    rw [rkStages_eq]
    have : (Finset.univ.filter (· < (1 : Fin 3))) = {0} := by decide
    rw [this, Finset.sum_singleton, h0]
  have h2 : rkStages a c f t h x 2 =
      f (t + c 2 * h) (x + h • (a 2 0 • f (t + c 0 * h) x +
        a 2 1 • f (t + c 1 * h) (x + h • (a 1 0 • f (t + c 0 * h) x)))) := by
    rw [rkStages_eq]
    have : (Finset.univ.filter (· < (2 : Fin 3))) = {0, 1} := by decide
    rw [this, Finset.sum_pair (by decide), h0, h1]
  simp only [rkStep, rkIncrement, Fin.sum_univ_three, h0, h1, h2]

/-- The SSP-RK3 combination does not increase `TV`, for `TV` subadditive and positively
homogeneous, when the three forward Euler steps `E₁ E₂ E₃` do not.
Proof: routine (`TV` of the convex combinations). -/
theorem tv_sspRK3_le (TV : E → ℝ) (hadd : ∀ x y, TV (x + y) ≤ TV x + TV y)
    (hsmul : ∀ (c : ℝ) x, 0 ≤ c → TV (c • x) = c * TV x) (E₁ E₂ E₃ : E → E)
    (h₁ : ∀ y, TV (E₁ y) ≤ TV y) (h₂ : ∀ y, TV (E₂ y) ≤ TV y) (h₃ : ∀ y, TV (E₃ y) ≤ TV y)
    (x : E) :
    TV ((1 / 3 : ℝ) • x + (2 / 3 : ℝ) • E₃ ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) • E₂ (E₁ x))) ≤
      TV x := by
  have u2 : TV ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) • E₂ (E₁ x)) ≤ TV x := by
    calc _ ≤ TV ((3 / 4 : ℝ) • x) + TV ((1 / 4 : ℝ) • E₂ (E₁ x)) := hadd _ _
      _ = 3 / 4 * TV x + 1 / 4 * TV (E₂ (E₁ x)) := by
        rw [hsmul _ _ (by norm_num), hsmul _ _ (by norm_num)]
      _ ≤ 3 / 4 * TV x + 1 / 4 * TV x := by
        have := (h₂ (E₁ x)).trans (h₁ x)
        linarith
      _ = TV x := by ring
  calc _ ≤ TV ((1 / 3 : ℝ) • x) + TV ((2 / 3 : ℝ) • E₃ ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) • E₂ (E₁ x))) :=
        hadd _ _
    _ = 1 / 3 * TV x + 2 / 3 * TV (E₃ ((3 / 4 : ℝ) • x + (1 / 4 : ℝ) • E₂ (E₁ x))) := by
      rw [hsmul _ _ (by norm_num), hsmul _ _ (by norm_num)]
    _ ≤ 1 / 3 * TV x + 2 / 3 * TV x := by
      have := (h₃ _).trans u2
      linarith
    _ = TV x := by ring

end SciLean.Theory.FinDiff
