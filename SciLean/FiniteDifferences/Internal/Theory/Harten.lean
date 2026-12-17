/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.ConservationLaws
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

/-!
# Theory: Harten's lemma for forward Euler with the Lax–Friedrichs flux

Mathlib-only. On `n`-periodic grid data `v : ℤ → ℝ`, one forward Euler step of the first-order
scheme with the Lax–Friedrichs flux (`eulerLaxFriedrichs`) does not increase the total variation
`∑ᵢ |v (i + 1) - v i|` under the CFL condition `lam α ≤ 1`, `α ≥ sup |f'|`.

* `sum_fin_periodic_add`: a periodic sum over `Fin n` is invariant under a shift of the index.
* `eulerLaxFriedrichs_incr`: Harten's incremental form `wᵢ = vᵢ + Cᵢ Δᵢ - D_{i-1} Δ_{i-1}`.
* `tv_euler_laxFriedrichs`: the TVD bound.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

/-- One forward Euler step of the first-order Lax–Friedrichs scheme with the ratio `lam = τ / h`:
`vᵢ - lam (F(vᵢ, vᵢ₊₁) - F(vᵢ₋₁, vᵢ))`. -/
noncomputable def eulerLaxFriedrichs (f : ℝ → ℝ) (α lam : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  v i - lam * (laxFriedrichs f α (v i) (v (i + 1)) - laxFriedrichs f α (v (i - 1)) (v i))

/-- The sum over `Fin n` of an `n`-periodic function shifted by one is the unshifted sum.
Proof: `Finset.sum_range_succ`, `Finset.sum_range_succ'` and `g n = g 0`. -/
theorem sum_fin_periodic_add_one {n : ℕ} (g : ℤ → ℝ) (hg : ∀ i, g (i + n) = g i) :
    ∑ i : Fin n, g ((i : ℤ) + 1) = ∑ i : Fin n, g i := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g ((i : ℤ) + 1)) n,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => g (i : ℤ)) n]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i : ℕ => g (i : ℤ))]
    have h0 := hg 0
    simp only [zero_add] at h0
    have : ((m : ℤ) + 1) = (((m + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [this, h0]
    push_cast
    ring

/-- The sum over `Fin n` of an `n`-periodic function is invariant under a shift `k` of the index.
Proof: induction on `k` (`Int.induction_on`) with `sum_fin_periodic_add_one`. -/
theorem sum_fin_periodic_add {n : ℕ} (g : ℤ → ℝ) (hg : ∀ i, g (i + n) = g i) (k : ℤ) :
    ∑ i : Fin n, g ((i : ℤ) + k) = ∑ i : Fin n, g i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← sum_fin_periodic_add_one (fun j => g (j + k))
      (fun j => by simp only [add_right_comm j (n : ℤ) k, hg])]
    simp only [add_assoc, add_comm (1 : ℤ) k]
  | pred k ih =>
    rw [← ih, ← sum_fin_periodic_add_one (fun j => g (j + (-(k : ℤ) - 1)))
      (fun j => by simp only [add_right_comm j (n : ℤ), hg])]
    simp only [add_assoc]
    congr 1; funext i; congr 1; ring

/-- A function with `|f'| ≤ α` changes by at most `α |y - x|`.
Proof: the mean value inequality (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`). -/
theorem abs_sub_le_of_deriv (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (α : ℝ)
    (hα : ∀ x, |f' x| ≤ α) (x y : ℝ) : |f y - f x| ≤ α * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f')
    (s := Set.univ) (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => hα z) convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using this

/-- The difference quotient `(f y - f x) / (y - x)`, `0` where `y = x`. -/
noncomputable def slope' (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y - x = 0 then 0 else (f y - f x) / (y - x)

/-- `f y - f x = slope' f x y * (y - x)`.
Proof: unfold, the case `y = x`. -/
theorem sub_eq_slope'_mul (f : ℝ → ℝ) (x y : ℝ) : f y - f x = slope' f x y * (y - x) := by
  unfold slope'
  split_ifs with h
  · rw [show y = x by linarith]; simp
  · field_simp

/-- The difference quotient of a function with `|f'| ≤ α` is at most `α` in absolute value.
Proof: `abs_sub_le_of_deriv`. -/
theorem abs_slope'_le (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (α : ℝ)
    (hα : ∀ x, |f' x| ≤ α) (x y : ℝ) : |slope' f x y| ≤ α := by
  have hα0 : 0 ≤ α := (abs_nonneg _).trans (hα 0)
  unfold slope'
  split_ifs with h
  · simpa using hα0
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr h)]
    exact abs_sub_le_of_deriv f f' hf α hα x y

/-- Harten's incremental form of the Lax–Friedrichs step: with `Δⱼ = vⱼ₊₁ - vⱼ` and the slope
`aⱼ = slope' f vⱼ vⱼ₊₁`, `wᵢ = vᵢ + Cᵢ Δᵢ - D_{i-1} Δ_{i-1}`, `C = lam (α - a) / 2`,
`D = lam (α + a) / 2`.
Proof: `sub_eq_slope'_mul` at `i` and `i - 1`, `linear_combination`. -/
theorem eulerLaxFriedrichs_incr (f : ℝ → ℝ) (α lam : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    eulerLaxFriedrichs f α lam v i =
      v i + lam * (α - slope' f (v i) (v (i + 1))) / 2 * (v (i + 1) - v i) -
        lam * (α + slope' f (v (i - 1)) (v i)) / 2 * (v i - v (i - 1)) := by
  have h1 := sub_eq_slope'_mul f (v i) (v (i + 1))
  have h2 := sub_eq_slope'_mul f (v (i - 1)) (v i)
  unfold eulerLaxFriedrichs laxFriedrichs
  linear_combination (-lam / 2) * h1 + (-lam / 2) * h2

/-- `|x + y + z| ≤ |x| + |y| + |z|`. -/
private theorem abs_add_three (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le _ _).trans (by linarith [abs_add_le x y])

/-- Harten's lemma for forward Euler with the Lax–Friedrichs flux: on `n`-periodic data, if
`|f'| ≤ α` and `lam α ≤ 1`, one step does not increase the total variation.
Proof: routine (the incremental form `eulerLaxFriedrichs_incr` gives
`Δwᵢ = (1 - Cᵢ - Dᵢ) Δᵢ + C_{i+1} Δ_{i+1} + D_{i-1} Δ_{i-1}` with nonnegative coefficients
(`abs_slope'_le`), the triangle inequality, and the periodic reindexing
`sum_fin_periodic_add`). -/
theorem tv_euler_laxFriedrichs (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (α : ℝ)
    (hα : ∀ x, |f' x| ≤ α) (lam : ℝ) (hlam : 0 ≤ lam) (hcfl : lam * α ≤ 1) {n : ℕ}
    (v : ℤ → ℝ) (hv : ∀ i, v (i + n) = v i) :
    ∑ i : Fin n, |eulerLaxFriedrichs f α lam v ((i : ℤ) + 1) - eulerLaxFriedrichs f α lam v i| ≤
      ∑ i : Fin n, |v ((i : ℤ) + 1) - v i| := by
  set Δ : ℤ → ℝ := fun j => v (j + 1) - v j with hΔ
  set a : ℤ → ℝ := fun j => slope' f (v j) (v (j + 1)) with ha
  set C : ℤ → ℝ := fun j => lam * (α - a j) / 2 with hC
  set D : ℤ → ℝ := fun j => lam * (α + a j) / 2 with hD
  have hab : ∀ j, |a j| ≤ α := fun j => abs_slope'_le f f' hf α hα _ _
  have hC0 : ∀ j, 0 ≤ C j := fun j => by
    have := (abs_le.mp (hab j)).2
    simp only [hC]; exact div_nonneg (mul_nonneg hlam (by linarith)) (by norm_num)
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    have := (abs_le.mp (hab j)).1
    simp only [hD]; exact div_nonneg (mul_nonneg hlam (by linarith)) (by norm_num)
  have hCD : ∀ j, 0 ≤ 1 - C j - D j := fun j => by
    simp only [hC, hD]; nlinarith
  have hw : ∀ j, eulerLaxFriedrichs f α lam v j = v j + C j * Δ j - D (j - 1) * Δ (j - 1) :=
    fun j => by
      rw [eulerLaxFriedrichs_incr]
      simp only [hC, hD, ha, hΔ, sub_add_cancel]
  have hdw : ∀ j, eulerLaxFriedrichs f α lam v (j + 1) - eulerLaxFriedrichs f α lam v j =
      (1 - C j - D j) * Δ j + C (j + 1) * Δ (j + 1) + D (j - 1) * Δ (j - 1) := fun j => by
    rw [hw, hw, add_sub_cancel_right]
    simp only [hΔ]
    ring
  have hle : ∀ j, |eulerLaxFriedrichs f α lam v (j + 1) - eulerLaxFriedrichs f α lam v j| ≤
      (1 - C j - D j) * |Δ j| + C (j + 1) * |Δ (j + 1)| + D (j - 1) * |Δ (j - 1)| := fun j => by
    rw [hdw]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hCD j), abs_of_nonneg (hC0 _),
      abs_of_nonneg (hD0 _)]
  have hΔp : ∀ j, Δ (j + n) = Δ j := fun j => by
    simp only [hΔ, add_right_comm j (n : ℤ) 1, hv]
  have hap : ∀ j, a (j + n) = a j := fun j => by
    simp only [ha, add_right_comm j (n : ℤ) 1, hv]
  have hgC := sum_fin_periodic_add (n := n) (fun j => C j * |Δ j|)
    (fun j => by simp only [hC, hΔp, hap]) 1
  have hgD := sum_fin_periodic_add (n := n) (fun j => D j * |Δ j|)
    (fun j => by simp only [hD, hΔp, hap]) (-1)
  simp only [← sub_eq_add_neg] at hgD
  refine (Finset.sum_le_sum fun (i : Fin n) _ => hle ((i : ℕ) : ℤ)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hgC, hgD, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hΔ]
  ring

end SciLean.Theory.FinDiff
