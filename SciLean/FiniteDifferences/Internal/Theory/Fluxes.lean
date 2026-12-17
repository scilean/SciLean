/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.ConservationLaws
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Theory: limiters, fluxes and the CFL step

Mathlib-only facts about the definitions of `Theory/ConservationLaws.lean`.

* `limiterPhi_nonpos`, `limiterPhi_nonneg`, `limiterPhi_le`, `limiterPhi_one`: the limiters lie
  in Sweby's TVD region and are second order at `r = 1`.
* `laxFriedrichs_self`, `rusanov_self`: the fluxes are consistent.
* `laxFriedrichs_eq_split`, `laxFriedrichs_mono_left`, `laxFriedrichs_anti_right`: the
  Lax–Friedrichs flux is monotone when `α ≥ |f'|` on the range of the states.
* `globalSpeed_nonneg`, `abs_le_globalSpeed`, `cflStep_mul_le`: the global speed and the CFL
  bound `τ |f' uᵢ| ≤ cfl · h`.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

/-! ### Sweby's region -/

/-- Every limiter vanishes for `r ≤ 0`.
Proof: case analysis on the five formulas. -/
theorem limiterPhi_nonpos (k : LimiterKind) (r : ℝ) (hr : r ≤ 0) : limiterPhi k r = 0 := by
  cases k <;> simp only [limiterPhi]
  · exact max_eq_left (min_le_of_left_le hr)
  · rw [abs_of_nonpos hr]; simp
  · refine max_eq_left (max_le ?_ ?_)
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_left _ _).trans hr
  · refine max_eq_left ((min_le_left _ _).trans ?_)
    exact (min_le_left _ _).trans (by linarith)

/-- Every limiter is nonnegative.
Proof: case analysis on the five formulas. -/
theorem limiterPhi_nonneg (k : LimiterKind) (r : ℝ) : 0 ≤ limiterPhi k r := by
  cases k <;> simp only [limiterPhi]
  · exact le_max_left _ _
  · have := abs_nonneg r
    have := neg_abs_le r
    exact div_nonneg (by linarith) (by linarith)
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_rfl

/-- The upper edge of Sweby's region: `φ(r) ≤ min (2 r) 2` for `r ≥ 0`.
Proof: case analysis on the five formulas. -/
theorem limiterPhi_le (k : LimiterKind) (r : ℝ) (hr : 0 ≤ r) :
    limiterPhi k r ≤ min (2 * r) 2 := by
  cases k <;> simp only [limiterPhi]
  · refine max_le (le_min (by linarith) (by norm_num)) ?_
    refine le_min ?_ ?_
    · rcases min_cases r 1 with h | h <;> rw [h.1] <;> linarith [h.2]
    · exact (min_le_right _ _).trans (by norm_num)
  · rw [abs_of_nonneg hr]
    refine le_min ?_ ?_
    · rw [div_le_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  · refine max_le (le_min (by linarith) (by norm_num)) (max_le ?_ ?_)
    · exact le_min ((min_le_left _ _)) ((min_le_right _ _).trans (by norm_num))
    · exact le_min ((min_le_left _ _).trans (by linarith)) (min_le_right _ _)
  · refine max_le (le_min (by linarith) (by norm_num)) ?_
    exact le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
  · exact le_min (by linarith) (by norm_num)

/-- A limiter other than `none` is second order for smooth data: `φ(1) = 1`.
Proof: case analysis on the five formulas. -/
theorem limiterPhi_one (k : LimiterKind) (hk : k ≠ .none) : limiterPhi k 1 = 1 := by
  cases k <;> simp only [limiterPhi]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact absurd rfl hk

/-! ### Fluxes -/

/-- The Lax–Friedrichs flux is consistent: `F(u, u) = f(u)`.
Proof: unfold and `ring`. -/
theorem laxFriedrichs_self (f : ℝ → ℝ) (α u : ℝ) : laxFriedrichs f α u u = f u := by
  unfold laxFriedrichs; ring

/-- The Rusanov flux is consistent: `F(u, u) = f(u)`.
Proof: `laxFriedrichs_self`. -/
theorem rusanov_self (f f' : ℝ → ℝ) (u : ℝ) : rusanov f f' u u = f u :=
  laxFriedrichs_self f _ u

/-- The splitting `F(a, b) = (f a + α a) / 2 + (f b - α b) / 2`.
Proof: unfold and `ring`. -/
theorem laxFriedrichs_eq_split (f : ℝ → ℝ) (α a b : ℝ) :
    laxFriedrichs f α a b = (f a + α * a) / 2 + (f b - α * b) / 2 := by
  unfold laxFriedrichs; ring

/-- `x ↦ f x + α x` is monotone on `[lo, hi]` when `|f'| ≤ α` there.
Proof: the mean value theorem (`monotoneOn_of_deriv_nonneg`). -/
theorem monotoneOn_add_mul (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |f' x| ≤ α) :
    MonotoneOn (fun x => f x + α * x) (Set.Icc lo hi) := by
  have hd : ∀ x, HasDerivAt (fun x => f x + α * x) (f' x + α) x := fun x => by
    simpa using (hf x).fun_add ((hasDerivAt_id x).const_mul α)
  refine monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  have := hα x (interior_subset hx)
  linarith [neg_abs_le (f' x)]

/-- `x ↦ f x - α x` is antitone on `[lo, hi]` when `|f'| ≤ α` there.
Proof: the mean value theorem (`antitoneOn_of_deriv_nonpos`). -/
theorem antitoneOn_sub_mul (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (α lo hi : ℝ)
    (hα : ∀ x ∈ Set.Icc lo hi, |f' x| ≤ α) :
    AntitoneOn (fun x => f x - α * x) (Set.Icc lo hi) := by
  have hd : ∀ x, HasDerivAt (fun x => f x - α * x) (f' x - α) x := fun x => by
    simpa using (hf x).fun_sub ((hasDerivAt_id x).const_mul α)
  refine antitoneOn_of_deriv_nonpos (convex_Icc lo hi)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  have := hα x (interior_subset hx)
  linarith [le_abs_self (f' x)]

/-- Lax–Friedrichs is nondecreasing in the left state when `α ≥ |f'|` on the range of the states.
Proof: `laxFriedrichs_eq_split` and `monotoneOn_add_mul`. -/
theorem laxFriedrichs_mono_left (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (α lo hi : ℝ) (hα : ∀ x ∈ Set.Icc lo hi, |f' x| ≤ α) (a a' b : ℝ)
    (ha : a ∈ Set.Icc lo hi) (ha' : a' ∈ Set.Icc lo hi) (hle : a ≤ a') :
    laxFriedrichs f α a b ≤ laxFriedrichs f α a' b := by
  rw [laxFriedrichs_eq_split, laxFriedrichs_eq_split]
  have := monotoneOn_add_mul f f' hf α lo hi hα ha ha' hle
  simp only at this
  linarith

/-- Lax–Friedrichs is nonincreasing in the right state when `α ≥ |f'|` on the range of the states.
Proof: `laxFriedrichs_eq_split` and `antitoneOn_sub_mul`. -/
theorem laxFriedrichs_anti_right (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (α lo hi : ℝ) (hα : ∀ x ∈ Set.Icc lo hi, |f' x| ≤ α) (a b b' : ℝ)
    (hb : b ∈ Set.Icc lo hi) (hb' : b' ∈ Set.Icc lo hi) (hle : b ≤ b') :
    laxFriedrichs f α a b' ≤ laxFriedrichs f α a b := by
  rw [laxFriedrichs_eq_split, laxFriedrichs_eq_split]
  have := antitoneOn_sub_mul f f' hf α lo hi hα hb hb' hle
  simp only at this
  linarith

/-! ### Speed and step -/

/-- The global speed is nonnegative.
Proof: `Real.iSup_nonneg`. -/
theorem globalSpeed_nonneg (f' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) : 0 ≤ globalSpeed f' u :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- The global speed bounds the speed at every node.
Proof: `le_ciSup` for the finite range. -/
theorem abs_le_globalSpeed (f' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    |f' (u i)| ≤ globalSpeed f' u := by
  unfold globalSpeed
  exact le_ciSup (f := fun j : Fin n => |f' (u j)|) (Set.finite_range _).bddAbove i

/-- `cflStep` keeps `τ |f' uᵢ| ≤ cfl · h` for every node.
Proof: `abs_le_globalSpeed`, and `cfl · h` for the speed `0`. -/
theorem cflStep_mul_le (f' : ℝ → ℝ) {n : ℕ} (u : Fin n → ℝ) (h cfl : ℝ) (hh : 0 < h)
    (hc : 0 ≤ cfl) (i : Fin n) : cflStep f' u h cfl * |f' (u i)| ≤ cfl * h := by
  have hch : 0 ≤ cfl * h := by positivity
  have hle := abs_le_globalSpeed f' u i
  unfold cflStep
  split_ifs with h0
  · rw [h0] at hle
    have : |f' (u i)| = 0 := le_antisymm hle (abs_nonneg _)
    rw [this]; simpa using hch
  · have hpos : 0 < globalSpeed f' u := lt_of_le_of_ne (globalSpeed_nonneg f' u) (Ne.symm h0)
    calc cfl * h / globalSpeed f' u * |f' (u i)|
        ≤ cfl * h / globalSpeed f' u * globalSpeed f' u :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = cfl * h := div_mul_cancel₀ _ hpos.ne'

end SciLean.Theory.FinDiff
