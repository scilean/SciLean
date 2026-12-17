/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.Reconstruction
public import SciLean.FiniteDifferences.Internal.Theory.Substencil
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Theory: the weights of WENO and the ENO choice

Mathlib-only facts about the definitions of `Internal/Theory/Reconstruction.lean` that need no
smoothness of the data.

* `smoothnessIndicator_nonneg`, `smoothnessIndicator3_nonneg`: the indicators are sums of squares.
* `normalized_pos`, `normalized_sum`: `αₖ / ∑ αⱼ` for positive `αₖ` is positive and sums to `1`.
* `wenoWeights_pos`, `wenoWeights_sum`, `wenoZWeights_pos`, `wenoZWeights_sum`,
  `weno3Weights_pos`, `weno3Weights_sum`: the weights are positive and sum to `1` for `ε > 0`.
* `convex_bounds`: a convex combination of values in `[a, b]` is in `[a, b]`;
  `weno5Value_bounds`, `wenoZ5Value_bounds`, `weno3Value_bounds`.
* `windowExt_*`: the entries of a window as a function on `ℤ`.
* `enoShift_lt`, `enoShift_two`, `enoShift_three`: the ENO choice is a stencil that contains the
  cell, and its explicit form as nested `if`s on the undivided differences, the same comparisons
  (in the same form) as `eno2Window` and `eno3Window` of `Internal/Impl/Reconstruction.lean`;
  `enoValue_two`, `enoValue_three`: the ENO values as the same `if`s over the coefficient tables
  of `Internal/Theory/Substencil.lean`.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

/-! ### Smoothness indicators and weights -/

/-- The smoothness indicators `βₖ` of WENO5 are nonnegative (sums of squares). -/
theorem smoothnessIndicator_nonneg (v : Fin 5 → ℝ) (k : Fin 3) : 0 ≤ smoothnessIndicator k v := by
  fin_cases k <;> simp only [smoothnessIndicator] <;> positivity

/-- The smoothness indicators of WENO3 are nonnegative (squares). -/
theorem smoothnessIndicator3_nonneg (v : Fin 5 → ℝ) (k : Fin 2) :
    0 ≤ smoothnessIndicator3 k v := by
  fin_cases k <;> simp only [smoothnessIndicator3] <;> positivity

/-- The linear weights `d = (1/10, 3/5, 3/10)` are positive. -/
theorem linearWeights_pos (k : Fin 3) : 0 < linearWeights k := by
  fin_cases k <;> simp [linearWeights]

/-- The linear weights `(1/3, 2/3)` of WENO3 are positive. -/
theorem linearWeights3_pos (k : Fin 2) : 0 < linearWeights3 k := by
  fin_cases k <;> simp [linearWeights3]

/-- A normalized positive family is positive. -/
theorem normalized_pos {ι : Type} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (h : ∀ i, 0 < α i)
    (k : ι) : 0 < α k / ∑ j, α j :=
  div_pos (h k) (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty)

/-- A normalized positive family sums to `1`. -/
theorem normalized_sum {ι : Type} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (h : ∀ i, 0 < α i) :
    ∑ k, α k / ∑ j, α j = 1 := by
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty).ne'

/-- The unnormalized WENO-JS weights `dₖ / (ε + βₖ)^p` are positive for `ε > 0`. -/
theorem wenoAlpha_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < linearWeights k / (ε + smoothnessIndicator k v) ^ p :=
  div_pos (linearWeights_pos k)
    (pow_pos (add_pos_of_pos_of_nonneg hε (smoothnessIndicator_nonneg v k)) p)

/-- The WENO-JS weights are positive for `ε > 0`. -/
theorem wenoWeights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoWeights ε p v k :=
  normalized_pos (fun j => linearWeights j / (ε + smoothnessIndicator j v) ^ p)
    (wenoAlpha_pos ε hε p v) k

/-- The WENO-JS weights sum to `1` for `ε > 0`. -/
theorem wenoWeights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoWeights ε p v k = 1 :=
  normalized_sum (fun j => linearWeights j / (ε + smoothnessIndicator j v) ^ p)
    (wenoAlpha_pos ε hε p v)

/-- The unnormalized WENO-Z weights `dₖ (1 + (τ / (ε + βₖ))^p)` are positive for `ε > 0`
(`τ ≥ 0`, so they are `≥ dₖ`). -/
theorem wenoZAlpha_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < linearWeights k *
      (1 + (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| /
        (ε + smoothnessIndicator k v)) ^ p) := by
  have hβ := add_pos_of_pos_of_nonneg hε (smoothnessIndicator_nonneg v k)
  have : 0 ≤ (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| /
      (ε + smoothnessIndicator k v)) ^ p := by positivity
  exact mul_pos (linearWeights_pos k) (by linarith)

/-- The WENO-Z weights are positive for `ε > 0`. -/
theorem wenoZWeights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoZWeights ε p v k :=
  normalized_pos (fun j => linearWeights j *
    (1 + (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| /
      (ε + smoothnessIndicator j v)) ^ p)) (wenoZAlpha_pos ε hε p v) k

/-- The WENO-Z weights sum to `1` for `ε > 0`. -/
theorem wenoZWeights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoZWeights ε p v k = 1 :=
  normalized_sum (fun j => linearWeights j *
    (1 + (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| /
      (ε + smoothnessIndicator j v)) ^ p)) (wenoZAlpha_pos ε hε p v)

/-- The unnormalized WENO3 weights `dₖ / (ε + βₖ)^p` are positive for `ε > 0`. -/
theorem weno3Alpha_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 2) :
    0 < linearWeights3 k / (ε + smoothnessIndicator3 k v) ^ p :=
  div_pos (linearWeights3_pos k)
    (pow_pos (add_pos_of_pos_of_nonneg hε (smoothnessIndicator3_nonneg v k)) p)

/-- The WENO3 weights are positive for `ε > 0`. -/
theorem weno3Weights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 2) :
    0 < weno3Weights ε p v k :=
  normalized_pos (fun j => linearWeights3 j / (ε + smoothnessIndicator3 j v) ^ p)
    (weno3Alpha_pos ε hε p v) k

/-- The WENO3 weights sum to `1` for `ε > 0`. -/
theorem weno3Weights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 2, weno3Weights ε p v k = 1 :=
  normalized_sum (fun j => linearWeights3 j / (ε + smoothnessIndicator3 j v) ^ p)
    (weno3Alpha_pos ε hε p v)

/-! ### The min/max bound -/

/-- A convex combination of values in `[a, b]` lies in `[a, b]`. -/
theorem convex_bounds {ι : Type} [Fintype ι] (ω q : ι → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (hs : ∑ i, ω i = 1) (a b : ℝ) (hq : ∀ i, a ≤ q i ∧ q i ≤ b) :
    a ≤ ∑ i, ω i * q i ∧ ∑ i, ω i * q i ≤ b := by
  constructor
  · calc a = ∑ i, ω i * a := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i, ω i * q i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i).1 (hω i)
  · calc ∑ i, ω i * q i ≤ ∑ i, ω i * b :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i).2 (hω i)
      _ = b := by rw [← Finset.sum_mul, hs, one_mul]

/-- The WENO5-JS value lies between the bounds of the substencil values. -/
theorem weno5Value_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ substencilValue k v ∧ substencilValue k v ≤ b) :
    a ≤ weno5Value ε p v ∧ weno5Value ε p v ≤ b :=
  convex_bounds _ _ (fun k => (wenoWeights_pos ε hε p v k).le) (wenoWeights_sum ε hε p v) a b hab

/-- The WENO-Z value lies between the bounds of the substencil values. -/
theorem wenoZ5Value_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ substencilValue k v ∧ substencilValue k v ≤ b) :
    a ≤ wenoZ5Value ε p v ∧ wenoZ5Value ε p v ≤ b :=
  convex_bounds _ _ (fun k => (wenoZWeights_pos ε hε p v k).le) (wenoZWeights_sum ε hε p v) a b
    hab

/-- The WENO3 value lies between the bounds of the two-cell values. -/
theorem weno3Value_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (a b : ℝ)
    (hab : ∀ k : Fin 2, a ≤ substencilValue3 k v ∧ substencilValue3 k v ≤ b) :
    a ≤ weno3Value ε p v ∧ weno3Value ε p v ≤ b :=
  convex_bounds _ _ (fun k => (weno3Weights_pos ε hε p v k).le) (weno3Weights_sum ε hε p v) a b
    hab

/-! ### The window as a function on `ℤ` -/

theorem windowExt_neg_two (v : Fin 5 → ℝ) : windowExt v (-2) = v 0 := by
  simp [windowExt]

theorem windowExt_neg_one (v : Fin 5 → ℝ) : windowExt v (-1) = v 1 := by
  simp [windowExt]

theorem windowExt_zero (v : Fin 5 → ℝ) : windowExt v 0 = v 2 := by
  simp [windowExt]

theorem windowExt_one (v : Fin 5 → ℝ) : windowExt v 1 = v 3 := by
  simp [windowExt]

theorem windowExt_two (v : Fin 5 → ℝ) : windowExt v 2 = v 4 := by
  simp [windowExt]

/-! ### The ENO choice -/

/-- The first undivided difference at `i`. -/
theorem undividedDifference_one (v : ℤ → ℝ) (i : ℤ) :
    undividedDifference v 1 i = v (i + 1) - v i := rfl

/-- The second undivided difference at `i`. -/
theorem undividedDifference_two (v : ℤ → ℝ) (i : ℤ) :
    undividedDifference v 2 i = (v (i + 2) - v (i + 1)) - (v (i + 1) - v i) := by
  simp only [undividedDifference]
  rw [show i + 1 + 1 = i + 2 by ring]

/-- The ENO stencil of two cells: the left one if `|Δ¹|` there is not larger. -/
theorem enoStencil_two (v : Fin 5 → ℝ) :
    enoStencil (windowExt v) 0 2 =
      if |v 2 - v 1| ≤ |v 3 - v 2| then -1 else 0 := by
  have h1 : enoStencil (windowExt v) 0 1 = 0 := rfl
  show (if |undividedDifference (windowExt v) 1 (enoStencil (windowExt v) 0 1 - 1)| ≤
      |undividedDifference (windowExt v) 1 (enoStencil (windowExt v) 0 1)|
      then enoStencil (windowExt v) 0 1 - 1 else enoStencil (windowExt v) 0 1) = _
  rw [h1]
  simp only [undividedDifference_one, zero_sub, zero_add, windowExt_neg_one, windowExt_zero,
    windowExt_one, show (-1 : ℤ) + 1 = 0 by rfl]

/-- The ENO shift is nonnegative stencil position: `enoShift r v < r` for `r = 2, 3`. -/
theorem enoShift_lt (r : ℕ) (hr : r = 2 ∨ r = 3) (v : Fin 5 → ℝ) : enoShift r v < r := by
  have h2 := enoStencil_two v
  rcases hr with rfl | rfl
  · unfold enoShift
    rw [h2]
    split_ifs <;> simp
  · unfold enoShift
    show (-(if |undividedDifference (windowExt v) 2 (enoStencil (windowExt v) 0 2 - 1)| ≤
      |undividedDifference (windowExt v) 2 (enoStencil (windowExt v) 0 2)|
      then enoStencil (windowExt v) 0 2 - 1 else enoStencil (windowExt v) 0 2)).toNat < 3
    rw [h2]
    split_ifs <;> simp

/-- ENO of order 2 chooses the stencil with the smaller undivided difference, the left one on a
tie. -/
theorem enoShift_two (v : Fin 5 → ℝ) :
    enoShift 2 v = if |v 2 - v 1| ≤ |v 3 - v 2| then 1 else 0 := by
  unfold enoShift
  rw [enoStencil_two]
  split_ifs <;> simp

/-- The second undivided differences at `-2`, `-1`, `0` of the window, as in `eno3Window`. -/
theorem undividedDifference_two_window (v : Fin 5 → ℝ) :
    undividedDifference (windowExt v) 2 (-2) = (v 2 - v 1) - (v 1 - v 0) ∧
    undividedDifference (windowExt v) 2 (-1) = (v 3 - v 2) - (v 2 - v 1) ∧
    undividedDifference (windowExt v) 2 0 = (v 4 - v 3) - (v 3 - v 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [undividedDifference_two, windowExt_neg_two, windowExt_neg_one, windowExt_zero,
      windowExt_one, windowExt_two]

/-- The ENO stencil of three cells: the two-cell choice, grown by the neighbour with the smaller
`|Δ²|` (the left one on a tie). The `Δ²` are written as in `eno3Window`: with
`d₀ = v₁ - v₀`, `d₁ = v₂ - v₁`, `d₂ = v₃ - v₂`, `d₃ = v₄ - v₃`, they are `d₁ - d₀`, `d₂ - d₁`,
`d₃ - d₂`. -/
theorem enoStencil_three (v : Fin 5 → ℝ) :
    enoStencil (windowExt v) 0 3 =
      if |v 2 - v 1| ≤ |v 3 - v 2| then
        (if |(v 2 - v 1) - (v 1 - v 0)| ≤ |(v 3 - v 2) - (v 2 - v 1)| then -2 else -1)
      else
        (if |(v 3 - v 2) - (v 2 - v 1)| ≤ |(v 4 - v 3) - (v 3 - v 2)| then -1 else 0) := by
  obtain ⟨h0, h1, h2⟩ := undividedDifference_two_window v
  show (if |undividedDifference (windowExt v) 2 (enoStencil (windowExt v) 0 2 - 1)| ≤
      |undividedDifference (windowExt v) 2 (enoStencil (windowExt v) 0 2)|
      then enoStencil (windowExt v) 0 2 - 1 else enoStencil (windowExt v) 0 2) = _
  rw [enoStencil_two]
  by_cases h : |v 2 - v 1| ≤ |v 3 - v 2|
  · simp only [h, ite_true]
    norm_num [h0, h1]
  · simp only [h, ite_false]
    norm_num [h1, h2]

/-- ENO of order 3: the number of cells of the stencil to the left of the cell is `2`, `1` or
`0`, chosen by `|v₂ - v₁| ≤ |v₃ - v₂|` (the two-cell stencil) and then by the comparison of the
second differences of the stencils starting one cell further left and at the current start
(ties go left), the nested `if` of `eno3Window`. -/
theorem enoShift_three (v : Fin 5 → ℝ) :
    enoShift 3 v =
      if |v 2 - v 1| ≤ |v 3 - v 2| then
        (if |(v 2 - v 1) - (v 1 - v 0)| ≤ |(v 3 - v 2) - (v 2 - v 1)| then 2 else 1)
      else
        (if |(v 3 - v 2) - (v 2 - v 1)| ≤ |(v 4 - v 3) - (v 3 - v 2)| then 1 else 0) := by
  unfold enoShift
  rw [enoStencil_three]
  split_ifs <;> simp

/-- The ENO2 value as an `if` on the choice, with the coefficients `(-1/2, 3/2)` and `(1/2, 1/2)`
(`eno2Window`). -/
theorem enoValue_two (v : Fin 5 → ℝ) :
    enoValue 2 v = if |v 2 - v 1| ≤ |v 3 - v 2| then (3 * v 2 - v 1) / 2 else (v 2 + v 3) / 2 := by
  by_cases h : |v 2 - v 1| ≤ |v 3 - v 2|
  · have hs : enoShift 2 v = 1 := by simp [enoShift_two, h]
    simp only [enoValue, hs, h, ite_true, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, substencilWeights_two_one]
    norm_num [windowExt_neg_one, windowExt_zero]
    ring
  · have hs : enoShift 2 v = 0 := by simp [enoShift_two, h]
    simp only [enoValue, hs, h, ite_false, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, substencilWeights_two_zero]
    norm_num [windowExt_zero, windowExt_one]
    ring

/-- The ENO3 value as nested `if`s on the choice of `enoShift_three`, with the coefficients
`(2, -7, 11) / 6`, `(-1, 5, 2) / 6`, `(2, 5, -1) / 6` (`eno3Window`). -/
theorem enoValue_three (v : Fin 5 → ℝ) :
    enoValue 3 v =
      if |v 2 - v 1| ≤ |v 3 - v 2| then
        (if |(v 2 - v 1) - (v 1 - v 0)| ≤ |(v 3 - v 2) - (v 2 - v 1)|
          then (2 * v 0 - 7 * v 1 + 11 * v 2) / 6 else (-v 1 + 5 * v 2 + 2 * v 3) / 6)
      else
        (if |(v 3 - v 2) - (v 2 - v 1)| ≤ |(v 4 - v 3) - (v 3 - v 2)|
          then (-v 1 + 5 * v 2 + 2 * v 3) / 6 else (2 * v 2 + 5 * v 3 - v 4) / 6) := by
  by_cases h : |v 2 - v 1| ≤ |v 3 - v 2|
  · by_cases h' : |(v 2 - v 1) - (v 1 - v 0)| ≤ |(v 3 - v 2) - (v 2 - v 1)|
    · have hs : enoShift 3 v = 2 := by simp [enoShift_three, h, h']
      simp only [enoValue, hs, h, h', ite_true, Fin.sum_univ_succ, Finset.univ_eq_empty,
        Finset.sum_empty, substencilWeights_three_two]
      norm_num [windowExt_neg_two, windowExt_neg_one, windowExt_zero]
      ring
    · have hs : enoShift 3 v = 1 := by simp [enoShift_three, h, h']
      simp only [enoValue, hs, h, h', ite_true, ite_false, Fin.sum_univ_succ,
        Finset.univ_eq_empty, Finset.sum_empty, substencilWeights_three_one]
      norm_num [windowExt_neg_one, windowExt_zero, windowExt_one]
      ring
  · by_cases h' : |(v 3 - v 2) - (v 2 - v 1)| ≤ |(v 4 - v 3) - (v 3 - v 2)|
    · have hs : enoShift 3 v = 1 := by simp [enoShift_three, h, h']
      simp only [enoValue, hs, h, h', ite_true, ite_false, Fin.sum_univ_succ,
        Finset.univ_eq_empty, Finset.sum_empty, substencilWeights_three_one]
      norm_num [windowExt_neg_one, windowExt_zero, windowExt_one]
      ring
    · have hs : enoShift 3 v = 0 := by simp [enoShift_three, h, h']
      simp only [enoValue, hs, h, h', ite_false, Fin.sum_univ_succ, Finset.univ_eq_empty,
        Finset.sum_empty, substencilWeights_three_zero]
      norm_num [windowExt_zero, windowExt_one, windowExt_two]
      ring

/-! ### Exactness on cell averages of polynomials -/

open Polynomial in
/-- The substencil sum over entries `f j` of a window of cell averages of `P`, where entry `f j`
is the cell `j - l` cells from the centre cell, is `P (a + h)` (`substencilWeights_exact`). -/
theorem sum_window_exact (r l : ℕ) (P : ℝ[X]) (hP : P.natDegree < r) (a h : ℝ) (hh : h ≠ 0)
    (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), P.eval y)
    (f : Fin r → Fin 5) (hf : ∀ j : Fin r, ((f j : ℕ) : ℝ) = ((j : ℕ) : ℝ) - l + 2) :
    ∑ j : Fin r, substencilWeights r l j * v (f j) = P.eval (a + h) := by
  rw [← substencilWeights_exact r l P hP a h hh]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv (f j)]
  have : ((f j : ℕ) : ℝ) - 2 = ((j : ℕ) : ℝ) - l := by rw [hf j]; ring
  rw [this]

/-- A convex combination of equal values is that value. -/
theorem convex_const {ι : Type} [Fintype ι] (ω q : ι → ℝ) (hs : ∑ i, ω i = 1) (c : ℝ)
    (hq : ∀ i, q i = c) : ∑ i, ω i * q i = c := by
  simp only [hq, ← Finset.sum_mul, hs, one_mul]

/-- The window entry `m` as the window on `ℤ` at `m - 2`. -/
theorem windowExt_natCast (v : Fin 5 → ℝ) (m : ℕ) (hm : m < 5) :
    windowExt v ((m : ℤ) - 2) = v ⟨m, hm⟩ := by
  have hc : 0 ≤ ((m : ℤ) - 2) + 2 ∧ ((m : ℤ) - 2) + 2 < 5 := by omega
  unfold windowExt
  simp only [hc, and_self, dite_true]
  congr 2
  omega

open Polynomial in
/-- ENO of order `r = 2, 3` reproduces the cell averages of polynomials of degree `< r`: the
stencil is `substencilWeights r (enoShift r v)` with `enoShift r v < r`. -/
theorem enoValue_poly (r : ℕ) (hr : r = 2 ∨ r = 3) (P : ℝ[X]) (hP : P.natDegree < r)
    (a h : ℝ) (hh : h ≠ 0) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), P.eval y) :
    enoValue r v = P.eval (a + h) := by
  have hl := enoShift_lt r hr v
  have hr3 : r ≤ 3 := by omega
  rw [← sum_window_exact r (enoShift r v) P hP a h hh v hv
    (fun j => ⟨j.1 + 2 - enoShift r v, by have := j.2; omega⟩)
    (fun j => by
      have := j.2
      have : enoShift r v ≤ j.1 + 2 := by omega
      push_cast [Nat.cast_sub this]; ring)]
  unfold enoValue
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := j.2
  have h1 : ((j : ℕ) : ℤ) - (enoShift r v : ℤ) = ((j.1 + 2 - enoShift r v : ℕ) : ℤ) - 2 := by
    omega
  rw [h1, windowExt_natCast]

open Polynomial in
/-- WENO3 reproduces the cell averages of polynomials of degree `< 2` (`ε > 0`). -/
theorem weno3Value_poly (ε : ℝ) (hε : 0 < ε) (m : ℕ) (P : ℝ[X]) (hP : P.natDegree < 2)
    (a h : ℝ) (hh : h ≠ 0) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), P.eval y) :
    weno3Value ε m v = P.eval (a + h) := by
  refine convex_const _ _ (weno3Weights_sum ε hε m v) _ fun k => ?_
  rw [substencilValue3_eq]
  refine sum_window_exact 2 (1 - k) P hP a h hh v hv
    (fun j => ⟨j.1 + k.1 + 1, by have := j.2; have := k.2; omega⟩) fun j => ?_
  have := k.2
  have h1 : ((1 - (k : ℕ) : ℕ) : ℝ) = 1 - ((k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [h1]; push_cast; ring

open Polynomial in
/-- Each substencil value of WENO5 is `P (a + h)` on the cell averages of a polynomial of
degree `< 3`. -/
theorem substencilValue_poly (k : Fin 3) (P : ℝ[X]) (hP : P.natDegree < 3) (a h : ℝ)
    (hh : h ≠ 0) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), P.eval y) :
    substencilValue k v = P.eval (a + h) := by
  rw [substencilValue_eq]
  refine sum_window_exact 3 (2 - k) P hP a h hh v hv
    (fun j => ⟨j.1 + k.1, by have := j.2; have := k.2; omega⟩) fun j => ?_
  have := k.2
  have h1 : ((2 - (k : ℕ) : ℕ) : ℝ) = 2 - ((k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [h1]; push_cast; ring

open Polynomial in
/-- WENO5-JS reproduces the cell averages of polynomials of degree `< 3` (`ε > 0`). -/
theorem weno5Value_poly (ε : ℝ) (hε : 0 < ε) (m : ℕ) (P : ℝ[X]) (hP : P.natDegree < 3)
    (a h : ℝ) (hh : h ≠ 0) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), P.eval y) :
    weno5Value ε m v = P.eval (a + h) :=
  convex_const _ _ (wenoWeights_sum ε hε m v) _ fun k => substencilValue_poly k P hP a h hh v hv

open Polynomial in
/-- WENO-Z reproduces the cell averages of polynomials of degree `< 3` (`ε > 0`). -/
theorem wenoZ5Value_poly (ε : ℝ) (hε : 0 < ε) (m : ℕ) (P : ℝ[X]) (hP : P.natDegree < 3)
    (a h : ℝ) (hh : h ≠ 0) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), P.eval y) :
    wenoZ5Value ε m v = P.eval (a + h) :=
  convex_const _ _ (wenoZWeights_sum ε hε m v) _ fun k => substencilValue_poly k P hP a h hh v hv

open Polynomial in
/-- A constant window is the window of the cell averages of the constant polynomial (`a = 0`,
`h = 1`). -/
theorem const_isWindow (c : ℝ) (v : Fin 5 → ℝ) (hv : ∀ j : Fin 5, v j = c) (j : Fin 5) :
    v j = (1 / (1 : ℝ)) * ∫ y in (0 + (((j : ℕ) : ℝ) - 2) * 1)..
      (0 + (((j : ℕ) : ℝ) - 2) * 1 + 1), (C c).eval y := by
  simp [hv j]

/-- ENO reproduces constants. -/
theorem enoValue_const (r : ℕ) (hr : r = 2 ∨ r = 3) (c : ℝ) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = c) : enoValue r v = c := by
  have := enoValue_poly r hr (Polynomial.C c) (by rw [Polynomial.natDegree_C]; omega) 0 1
    one_ne_zero v (const_isWindow c v hv)
  simpa using this

/-- WENO3 reproduces constants (`ε > 0`). -/
theorem weno3Value_const (ε : ℝ) (hε : 0 < ε) (m : ℕ) (c : ℝ) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = c) : weno3Value ε m v = c := by
  have := weno3Value_poly ε hε m (Polynomial.C c) (by rw [Polynomial.natDegree_C]; omega) 0 1
    one_ne_zero v (const_isWindow c v hv)
  simpa using this

/-- WENO5-JS reproduces constants (`ε > 0`). -/
theorem weno5Value_const (ε : ℝ) (hε : 0 < ε) (m : ℕ) (c : ℝ) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = c) : weno5Value ε m v = c := by
  have := weno5Value_poly ε hε m (Polynomial.C c) (by rw [Polynomial.natDegree_C]; omega) 0 1
    one_ne_zero v (const_isWindow c v hv)
  simpa using this

/-- WENO-Z reproduces constants (`ε > 0`). -/
theorem wenoZ5Value_const (ε : ℝ) (hε : 0 < ε) (m : ℕ) (c : ℝ) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = c) : wenoZ5Value ε m v = c := by
  have := wenoZ5Value_poly ε hε m (Polynomial.C c) (by rw [Polynomial.natDegree_C]; omega) 0 1
    one_ne_zero v (const_isWindow c v hv)
  simpa using this

end SciLean.Theory.FinDiff
