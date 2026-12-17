/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Theory.RungeKutta
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Theory: Lipschitz bound of the explicit Runge–Kutta step

For a right-hand side `f t` that is `L`-Lipschitz in `x` and a step `0 ≤ h` with `h L ≤ 1`, the
stages, the increment and the step of the explicit Runge–Kutta method are Lipschitz in `x`. With
`α = maxᵢ ∑ⱼ<ᵢ |aᵢⱼ|` the stage `i` is `L (1 + α)ⁱ`-Lipschitz, the increment is
`Λ = L (∑ᵢ |bᵢ|) (1 + α)^(s-1)`-Lipschitz (`rkIncrementLipschitz`) and the step is
`(1 + h Λ)`-Lipschitz: the rate of the discrete Grönwall argument. Mathlib only: no NumLean.

The bounds are stated in a seminorm `p : Seminorm ℝ E` on any real vector space `E`, with the
Lipschitz hypothesis `∀ t u v, p (f t u - f t v) ≤ L * p (u - v)`; the norm of a normed space is the
case `p = normSeminorm ℝ E`.

* `seminorm_sum_le`: the triangle inequality of a seminorm for a finite sum.
* `rkIncrementLipschitz`: the constant `Λ`.
* `rkStages_lipschitz`, `rkIncrement_lipschitz`, `rkStep_lipschitz`: the bounds.
-/

@[expose] public section

namespace SciLean.Theory.ODE

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) {s : ℕ}

/-- The triangle inequality of a seminorm for a finite sum. Proof: routine
(`Finset.le_sum_of_subadditive`). -/
theorem seminorm_sum_le {ι : Type*} (s : Finset ι) (g : ι → E) :
    p (∑ i ∈ s, g i) ≤ ∑ i ∈ s, p (g i) :=
  Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) s g

/-- The Lipschitz constant `L (∑ᵢ |bᵢ|) (1 + α)^(s-1)`, `α = maxᵢ ∑ⱼ<ᵢ |aᵢⱼ|`, of the increment
`rkIncrement a b c f t h` in `x` for an `L`-Lipschitz `f t` and `0 ≤ h`, `h L ≤ 1`
(`rkIncrement_lipschitz`). -/
noncomputable def rkIncrementLipschitz (a : Fin s → Fin s → ℝ) (b : Fin s → ℝ) (L : ℝ) : ℝ :=
  L * (∑ i : Fin s, |b i|) *
    (1 + ⨆ i : Fin s, ∑ j ∈ Finset.univ.filter (· < i), |a i j|) ^ (s - 1)

/-- The row sums `∑ⱼ<ᵢ |aᵢⱼ|` are at most their supremum `α`. Proof: routine (`le_ciSup`). -/
theorem rk_row_le_iSup (a : Fin s → Fin s → ℝ) (i : Fin s) :
    ∑ j ∈ Finset.univ.filter (· < i), |a i j| ≤
      ⨆ i : Fin s, ∑ j ∈ Finset.univ.filter (· < i), |a i j| :=
  le_ciSup (f := fun i : Fin s => ∑ j ∈ Finset.univ.filter (· < i), |a i j|)
    (Set.finite_range _).bddAbove i

/-- The supremum `α = maxᵢ ∑ⱼ<ᵢ |aᵢⱼ|` is nonnegative (also for `s = 0`).
Proof: routine (`Real.iSup_nonneg`). -/
theorem rk_iSup_nonneg (a : Fin s → Fin s → ℝ) :
    0 ≤ ⨆ i : Fin s, ∑ j ∈ Finset.univ.filter (· < i), |a i j| :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The stage `i` is `L (1 + α)ⁱ`-Lipschitz in `x`, `α = maxᵢ ∑ⱼ<ᵢ |aᵢⱼ|`, for an `L`-Lipschitz
`f t`, `0 ≤ h` and `h L ≤ 1`. Proof: routine (strong induction on the stage index:
`p (kᵢ − kᵢ') ≤ L (1 + h ∑ⱼ<ᵢ |aᵢⱼ| L (1 + α)^(i-1)) p (x − x')` and
`1 + α (1 + α)^(i-1) ≤ (1 + α)ⁱ`). -/
theorem rkStages_lipschitz (a : Fin s → Fin s → ℝ) (c : Fin s → ℝ) (f : ℝ → E → E) (t h : ℝ)
    (x x' : E) (L : NNReal) (hf : ∀ t u v, p (f t u - f t v) ≤ L * p (u - v))
    (hh : 0 ≤ h) (hhL : h * L ≤ 1)
    (i : Fin s) :
    p (rkStages a c f t h x i - rkStages a c f t h x' i) ≤
      L * (1 + ⨆ i : Fin s, ∑ j ∈ Finset.univ.filter (· < i), |a i j|) ^ (i : ℕ) *
        p (x - x') := by
  have hα0 := rk_iSup_nonneg a
  set α := ⨆ i : Fin s, ∑ j ∈ Finset.univ.filter (· < i), |a i j| with hα
  set D := p (x - x') with hD
  have hD0 : 0 ≤ D := apply_nonneg p _
  have hL0 : (0 : ℝ) ≤ L := L.2
  induction i using WellFounded.induction (r := fun i j : Fin s => i < j) with
  | hwf => exact wellFounded_lt
  | h i ih =>
    set r := ∑ j ∈ Finset.univ.filter (· < i), |a i j| with hr
    set β := (1 + α) ^ ((i : ℕ) - 1) with hβ
    -- the earlier stages are `L β`-Lipschitz
    have hj : ∀ j ∈ Finset.univ.filter (· < i),
        p (rkStages a c f t h x j - rkStages a c f t h x' j) ≤ L * β * D := by
      intro j hj
      have hji : j < i := (Finset.mem_filter.mp hj).2
      refine (ih j hji).trans ?_
      rw [hβ]
      gcongr
      · linarith
      · exact Nat.le_sub_one_of_lt hji
    -- the stage sums differ by at most `r L β D`
    have hS : p (∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x j -
        ∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x' j) ≤ r * (L * β * D) := by
      rw [← Finset.sum_sub_distrib, hr, Finset.sum_mul]
      refine (seminorm_sum_le p _ _).trans (Finset.sum_le_sum fun j hj' => ?_)
      rw [← smul_sub, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hj j hj') (abs_nonneg _)
    -- `r β ≤ (1 + α)ⁱ - 1`
    have hrβ : r * β ≤ (1 + α) ^ (i : ℕ) - 1 := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · have : Finset.univ.filter (· < i) = ∅ := by
          ext j; simp [Fin.lt_def, hi]
        simp [hr, this, hi]
      · obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + 1 := ⟨(i : ℕ) - 1, by omega⟩
        have hβm : β = (1 + α) ^ m := by rw [hβ, hm, Nat.add_sub_cancel]
        have h1 : 1 ≤ (1 + α) ^ m := one_le_pow₀ (by linarith)
        have hrα : r ≤ α := rk_row_le_iSup a i
        rw [hm, pow_succ, hβm]
        nlinarith
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hβ0 : 0 ≤ β := pow_nonneg (by linarith) _
    rw [rkStages_eq, rkStages_eq a c f t h x']
    refine (hf _ _ _).trans ?_
    have hsplit : x + h • ∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x j -
        (x' + h • ∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x' j) =
        (x - x') + h • (∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x j -
          ∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x' j) := by
      rw [smul_sub]; abel
    rw [hsplit]
    have hnorm : p ((x - x') + h • (∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x j -
          ∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x' j)) ≤
        D + h * (r * (L * β * D)) := by
      refine (map_add_le_add p _ _).trans ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hh]
      gcongr
    -- `h r L β D ≤ r β D ≤ ((1 + α)ⁱ - 1) D`
    have hfin : D + h * (r * (L * β * D)) ≤ (1 + α) ^ (i : ℕ) * D := by
      have e1 : h * (r * (L * β * D)) = (h * L) * (r * β * D) := by ring
      have e2 : (h * L) * (r * β * D) ≤ r * β * D :=
        mul_le_of_le_one_left (by positivity) hhL
      have e3 : r * β * D ≤ ((1 + α) ^ (i : ℕ) - 1) * D := mul_le_mul_of_nonneg_right hrβ hD0
      nlinarith
    calc (L : ℝ) * p ((x - x') + h • (∑ j ∈ Finset.univ.filter (· < i),
            a i j • rkStages a c f t h x j -
          ∑ j ∈ Finset.univ.filter (· < i), a i j • rkStages a c f t h x' j))
        ≤ L * ((1 + α) ^ (i : ℕ) * D) :=
          mul_le_mul_of_nonneg_left (hnorm.trans hfin) hL0
      _ = L * (1 + α) ^ (i : ℕ) * D := by ring

/-- The increment is `rkIncrementLipschitz a b L`-Lipschitz in `x` for an `L`-Lipschitz `f t`,
`0 ≤ h` and `h L ≤ 1`. Proof: routine (`rkStages_lipschitz` and `(1 + α)ⁱ ≤ (1 + α)^(s-1)` for
`i < s`). -/
theorem rkIncrement_lipschitz (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E)
    (t h : ℝ) (x x' : E) (L : NNReal) (hf : ∀ t u v, p (f t u - f t v) ≤ L * p (u - v))
    (hh : 0 ≤ h)
    (hhL : h * L ≤ 1) :
    p (rkIncrement a b c f t h x - rkIncrement a b c f t h x') ≤
      rkIncrementLipschitz a b L * p (x - x') := by
  have hα0 := rk_iSup_nonneg a
  set α := ⨆ i : Fin s, ∑ j ∈ Finset.univ.filter (· < i), |a i j| with hα
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hD0 : 0 ≤ p (x - x') := apply_nonneg p _
  have hk : ∀ i : Fin s, p (rkStages a c f t h x i - rkStages a c f t h x' i) ≤
      L * (1 + α) ^ (s - 1) * p (x - x') := fun i => by
    refine (rkStages_lipschitz p a c f t h x x' L hf hh hhL i).trans ?_
    gcongr
    · linarith
    · omega
  rw [rkIncrementLipschitz, rkIncrement, rkIncrement, ← Finset.sum_sub_distrib]
  calc p (∑ i, (b i • rkStages a c f t h x i - b i • rkStages a c f t h x' i))
      ≤ ∑ i, |b i| * (L * (1 + α) ^ (s - 1) * p (x - x')) := by
        refine (seminorm_sum_le p _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← smul_sub, map_smul_eq_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hk i) (abs_nonneg _)
    _ = L * (∑ i, |b i|) * (1 + α) ^ (s - 1) * p (x - x') := by
        rw [← Finset.sum_mul]; ring

/-- The step is `(1 + h rkIncrementLipschitz a b L)`-Lipschitz in `x` for an `L`-Lipschitz
`f t`, `0 ≤ h` and `h L ≤ 1`. Proof: routine (`rkIncrement_lipschitz`, triangle inequality). -/
theorem rkStep_lipschitz (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (f : ℝ → E → E)
    (t h : ℝ) (x x' : E) (L : NNReal) (hf : ∀ t u v, p (f t u - f t v) ≤ L * p (u - v))
    (hh : 0 ≤ h)
    (hhL : h * L ≤ 1) :
    p (rkStep a b c f t h x - rkStep a b c f t h x') ≤
      (1 + h * rkIncrementLipschitz a b L) * p (x - x') := by
  have hI := rkIncrement_lipschitz p a b c f t h x x' L hf hh hhL
  have hsplit : rkStep a b c f t h x - rkStep a b c f t h x' =
      (x - x') + h • (rkIncrement a b c f t h x - rkIncrement a b c f t h x') := by
    rw [rkStep, rkStep, smul_sub]; abel
  rw [hsplit]
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hh]
  have := mul_le_mul_of_nonneg_left hI hh
  nlinarith

end SciLean.Theory.ODE
