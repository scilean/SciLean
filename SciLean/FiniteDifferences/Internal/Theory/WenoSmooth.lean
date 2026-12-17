/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.Weno
public import SciLean.FiniteDifferences.Internal.Theory.Stencils
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Theory: the WENO weights and values on smooth data

Mathlib-only bounds, with explicit constants, for the nonlinear weights and the WENO5 values on
the window
`v j = (1/h) ∫ f` over the cells `[a + (j - 2) h, a + (j - 1) h]` of a smooth `f` (the unfolded
`IsWindow` of `ReconstructionSpec.lean`), `ε > 0` and `p` fixed, `0 < h ≤ 1`.

* `taylorPoly`, `eval_taylorPoly`, `natDegree_taylorPoly_lt`, `sub_eval_taylorPoly`: the Taylor
  polynomial at `a` as a `Polynomial`; `f` minus it is `taylorRemainder` (`Theory/Stencils.lean`).
* `abs_window_functional_sub_le`, `abs_window_functional_le`, `abs_window_le`: a functional
  `∑ⱼ wⱼ vⱼ - w' f(a + h)` that vanishes on polynomials of degree `< k` (the moment conditions
  `∑ⱼ M_{mj} wⱼ = w'` with `momentMatrix 5 2`) is at most `(∑ⱼ |wⱼ| + |w'|) M_k (3h)^k / k!`,
  `M_k ≥ |f⁽ᵏ⁾|` on `|y - a| ≤ 3h` (Taylor at `a` with the Lagrange remainder
  `abs_taylorRemainder_le`; the polynomial part is `w' P(a + h)` by `integral_eval_cell`).
* `smoothnessIndicator_le_of_window`: `βₖ ≤ 300 M₁² h²`.
* `tau_le_of_window`: `τ = |β₀ - β₂| ≤ (1053 M₂ M₃ + 405 M₁ M₄) h⁵`, from
  `β₀ - β₂ = 13/12 (A₀ - A₂)(A₀ + A₂) + 1/4 (B₀ - B₂)(B₀ + B₂)` with the factors of order
  `h³, h², h, h⁴`.
* `normalized_sub_le`, `one_add_pow_sub_one_le`, `wenoWeights_sub_le`, `wenoZWeights_sub_le`,
  `wenoZWeights_pow_zero`: the perturbation of `dₖ xₖ / ∑ dⱼ xⱼ` for `xⱼ ∈ [L, U]`, so
  `|ωₖ - dₖ| ≤ dₖ ((1 + B/ε)^p - 1)` for WENO-JS with `βⱼ ≤ B` and `≤ dₖ (τ/ε)^p` for WENO-Z.
* `wenoWeights_sub_le_of_window`: `|ωₖ - dₖ| ≤ p (1 + 300 M₁²/ε)^p (300 M₁²/ε) h²`.
* `wenoZWeights_sub_le_of_window`: `|ωₖ - dₖ| ≤ ((1053 M₂ M₃ + 405 M₁ M₄)/ε)^p h⁴`.
* `exists_iteratedDeriv_bound`, `wenoWeights_smooth`, `wenoZWeights_smooth`: the existential
  statements of `ReconstructionSpec.lean` (`h₀ = 1`, `M_q` the bounds on `[a - 3, a + 3]`).
* `substencilValue_sub_le_of_window`: `|qₖ - f(a + h)| ≤ 39/2 M₃ h³`;
  `linearValue_sub_le_of_window`: `|∑ dₖ qₖ - f(a + h)| ≤ 513/100 M₅ h⁵` (the five-cell
  reconstruction).
* `weighted_sub_eq`, `weighted_sub_le`: `∑ ωₖ qₖ - F = (∑ dₖ qₖ - F) + ∑ (ωₖ - dₖ)(qₖ - F)` for
  `∑ ω = ∑ d = 1`, and the resulting bound.
* `weno5Value_sub_le_of_window`, `wenoZ5Value_sub_le_of_window`: fifth order,
  `|value - f(a + h)| ≤ (513/100 M₅ + 3 C_ω · 39/2 M₃) h⁵` with the weight constants `C_ω` above;
  `weno5Value_order`, `wenoZ5Value_order`: the existential statements of `ReconstructionSpec.lean`.

The bounds hold for every `0 < h ≤ 1`, but the constants grow like `ε^{-p}` (`ε^{-p-1}` for
WENO-JS): they are informative only for `h² ≲ ε`, not in the regime `ε ≪ h²` of the tests
(`ε = 1e-6`, `1e-12`).
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Polynomial

/-! ### Linear functionals of a window of cell averages -/

/-- The Taylor polynomial `∑_{q<k} f⁽ᵠ⁾(x) (X - x)^q / q!` of order `k` of `f` at `x`. -/
noncomputable def taylorPoly (f : ℝ → ℝ) (x : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ q ∈ Finset.range k, C (iteratedDeriv q f x / (q.factorial : ℝ)) * (X - C x) ^ q

theorem eval_taylorPoly (f : ℝ → ℝ) (x : ℝ) (k : ℕ) (y : ℝ) :
    (taylorPoly f x k).eval y =
      ∑ q ∈ Finset.range k, iteratedDeriv q f x * (y - x) ^ q / (q.factorial : ℝ) := by
  simp only [taylorPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem natDegree_taylorPoly_lt (f : ℝ → ℝ) (x : ℝ) (k : ℕ) (hk : 0 < k) :
    (taylorPoly f x k).natDegree < k := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun q hq => ?_) (Nat.sub_lt hk one_pos)
  have hq' := Finset.mem_range.mp hq
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  omega

/-- `f` minus its Taylor polynomial at `x` is the Taylor remainder. -/
theorem sub_eval_taylorPoly (f : ℝ → ℝ) (x : ℝ) (k : ℕ) (y : ℝ) :
    f y - (taylorPoly f x k).eval y = taylorRemainder f x (y - x) k := by
  rw [eval_taylorPoly, taylorRemainder, add_sub_cancel]

/-- A linear functional `∑ⱼ wⱼ ūⱼ - w' f(a + h)` of the window of cell averages of `f` around
`[a, a + h]` and of the value at the interface `a + h` that vanishes on polynomials of degree
`< k` (the moment conditions `∑ⱼ M_{mj} wⱼ = w'`, `m < k`, with the moment matrix of the five cells:
the cell averages of `tᵐ` against its value `1` at the interface) is bounded by
`(∑ⱼ |wⱼ| + |w'|) · M (3h)^k / k!`, where `M` bounds `|f⁽ᵏ⁾|` on `|y - a| ≤ 3h`. -/
theorem abs_window_functional_sub_le (k : ℕ) (hk : 0 < k) (hk5 : k ≤ 5) (w : Fin 5 → ℝ)
    (w' : ℝ) (hw : ∀ m : Fin 5, (m : ℕ) < k → ∑ j, momentMatrix 5 2 m j * w j = w')
    (f : ℝ → ℝ) (hf : ContDiff ℝ k f) (a h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv k f y| ≤ M) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) :
    |∑ j, w j * v j - w' * f (a + h)| ≤
      (∑ j, |w j| + |w'|) * (M * (3 * h) ^ k / (k.factorial : ℝ)) := by
  set P := taylorPoly f a k with hPdef
  have hP : P.natDegree < k := natDegree_taylorPoly_lt f a k hk
  have hfc : Continuous f := hf.continuous
  have hPc : Continuous fun y => P.eval y := P.continuous
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (by rw [sub_self, abs_zero]; positivity))
  set B := M * (3 * h) ^ k / (k.factorial : ℝ)
  -- the remainder is bounded by `B` on `|y - a| ≤ 3h`
  have hR : ∀ y, |y - a| ≤ 3 * h → |f y - P.eval y| ≤ B := fun y hy3 => by
    rw [sub_eval_taylorPoly]
    refine (abs_taylorRemainder_le f k hk hf a (y - a) M
      fun z hz => hM z (hz.trans hy3)).trans ?_
    show _ ≤ M * (3 * h) ^ k / (k.factorial : ℝ)
    gcongr
  -- the cell averages of `P` and of the remainder
  set vP : Fin 5 → ℝ := fun j => (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), P.eval y
  set vR : Fin 5 → ℝ := fun j => (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), (f y - P.eval y)
  have hsplit : ∀ j, v j = vP j + vR j := fun j => by
    simp only [hv j, vP, vR, ← mul_add]
    rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _) (hPc.intervalIntegrable _ _)]
    ring
  -- the polynomial part is `w' P(a + h)`
  have hpoly : ∑ j, w j * vP j = w' * P.eval (a + h) := by
    set Q := P.comp (C h * X + C a) with hQdef
    have hQ : Q.natDegree < k := by
      rw [natDegree_comp, natDegree_linear hh.ne', mul_one]
      exact hP
    have hc : ∀ j : Fin 5, vP j = ∑ m : Fin 5, Q.coeff m * momentMatrix 5 2 m j := fun j => by
      simp only [vP]
      rw [cellAverage_eq_integral_comp P a h hh.ne']
      have := integral_eval_cell (r := 5) 2 Q (by omega) j
      simp only [Nat.cast_ofNat] at this
      exact this
    have hQ1 : P.eval (a + h) = ∑ m : Fin 5, Q.coeff m := by
      have e : P.eval (a + h) = Q.eval 1 := by
        rw [hQdef, eval_comp]
        congr 1
        simp only [eval_add, eval_mul, eval_C, eval_X]
        ring
      rw [e, eval_eq_sum_range' (n := 5) (by omega), Finset.sum_range]
      simp
    simp only [hc, Finset.mul_sum]
    rw [Finset.sum_comm, hQ1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : (m : ℕ) < k
    · calc ∑ x, w x * (Q.coeff m * momentMatrix 5 2 m x)
          = Q.coeff m * ∑ j, momentMatrix 5 2 m j * w j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = w' * Q.coeff m := by rw [hw m hm, mul_comm]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  -- the remainder part is bounded by `B` in each cell
  have hrem : ∀ j, |vR j| ≤ B := fun j => by
    have hj : ((j : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (j : ℕ) ≤ 4)
    have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hbound : ∀ y ∈ Set.uIoc (a + (((j : ℕ) : ℝ) - 2) * h)
        (a + (((j : ℕ) : ℝ) - 2) * h + h), ‖f y - P.eval y‖ ≤ B := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      obtain ⟨hy1, hy2⟩ := hy
      have hy3 : |y - a| ≤ 3 * h := by
        rw [abs_le]
        constructor <;> nlinarith
      rw [Real.norm_eq_abs]
      exact hR y hy3
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simp only [vR, abs_mul, Real.norm_eq_abs] at this ⊢
    rw [show a + (((j : ℕ) : ℝ) - 2) * h + h - (a + (((j : ℕ) : ℝ) - 2) * h) = h by ring,
      abs_of_pos hh] at this
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / h)]
    calc 1 / h * |∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..(a + (((j : ℕ) : ℝ) - 2) * h + h),
          (f y - P.eval y)| ≤ 1 / h * (B * h) := by gcongr
      _ = B := by field_simp
  -- the value at the interface
  have hend : |f (a + h) - P.eval (a + h)| ≤ B :=
    hR _ (by rw [add_sub_cancel_left, abs_of_pos hh]; linarith)
  have hsum : ∑ j, w j * v j - w' * f (a + h) =
      ∑ j, w j * vR j - w' * (f (a + h) - P.eval (a + h)) := by
    simp only [hsplit, mul_add, Finset.sum_add_distrib, hpoly]
    ring
  rw [hsum, add_mul, Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hrem j) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hend (abs_nonneg _)

/-- A linear functional `∑ⱼ wⱼ ūⱼ` of the window of cell averages of `f` around `[a, a + h]` that
vanishes on the cell averages of the polynomials of degree `< k` (the moment conditions
`∑ⱼ M_{mj} wⱼ = 0`, `m < k`, with the moment matrix of the five cells) is bounded by
`(∑ⱼ |wⱼ|) · M (3h)^k / k!`, where `M` bounds `|f⁽ᵏ⁾|` on `|y - a| ≤ 3h`
(`abs_window_functional_sub_le` with `w' = 0`). -/
theorem abs_window_functional_le (k : ℕ) (hk : 0 < k) (hk5 : k ≤ 5) (w : Fin 5 → ℝ)
    (hw : ∀ m : Fin 5, (m : ℕ) < k → ∑ j, momentMatrix 5 2 m j * w j = 0)
    (f : ℝ → ℝ) (hf : ContDiff ℝ k f) (a h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv k f y| ≤ M) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) :
    |∑ j, w j * v j| ≤ (∑ j, |w j|) * (M * (3 * h) ^ k / (k.factorial : ℝ)) := by
  simpa using abs_window_functional_sub_le k hk hk5 w 0 hw f hf a h M hh hM v hv

/-- `abs_window_functional_le` for a functional given by its value `e` and its weight sum `S`. -/
theorem abs_window_le (k : ℕ) (hk : 0 < k) (hk5 : k ≤ 5) (w : Fin 5 → ℝ)
    (hw : ∀ m : Fin 5, (m : ℕ) < k → ∑ j, momentMatrix 5 2 m j * w j = 0)
    (f : ℝ → ℝ) (hf : ContDiff ℝ k f) (a h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv k f y| ≤ M) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y)
    (e S : ℝ) (he : ∑ j, w j * v j = e) (hS : ∑ j, |w j| = S) :
    |e| ≤ S * (M * (3 * h) ^ k / (k.factorial : ℝ)) := by
  rw [← he, ← hS]
  exact abs_window_functional_le k hk hk5 w hw f hf a h M hh hM v hv

/-- On the window of cell averages of a `C¹` function, every smoothness indicator is at most
`300 M₁² h²`, where `M₁` bounds `|f'|` on `|y - a| ≤ 3h`: each square in `βₖ` is of a
combination of the cell averages with zero sum, bounded by `(∑ⱼ |wⱼ|) · 3 M₁ h`. -/
theorem smoothnessIndicator_le_of_window (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (a h M₁ : ℝ)
    (hh : 0 < h) (hM : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 1 f y| ≤ M₁) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) (k : Fin 3) :
    smoothnessIndicator k v ≤ 300 * M₁ ^ 2 * h ^ 2 := by
  have key := fun (w : Fin 5 → ℝ) (hw : ∀ m : Fin 5, (m : ℕ) < 1 →
      ∑ j, momentMatrix 5 2 m j * w j = 0) =>
    abs_window_le 1 one_pos (by norm_num) w hw f hf a h M₁ hh hM v hv
  have sq_le : ∀ x c : ℝ, |x| ≤ c → x ^ 2 ≤ c ^ 2 := fun x c hx => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have m0 : ∀ (w : Fin 5 → ℝ), ∑ j, w j = 0 →
      ∀ m : Fin 5, (m : ℕ) < 1 → ∑ j, momentMatrix 5 2 m j * w j = 0 := by
    intro w hw m hm
    have : m = 0 := Fin.ext (by simpa using hm)
    subst this
    simpa [momentMatrix] using hw
  have hA0 := key ![1, -2, 1, 0, 0] (m0 _ (by simp [Fin.sum_univ_five]; norm_num))
    (v 0 - 2 * v 1 + v 2) 4 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hB0 := key ![1, -4, 3, 0, 0] (m0 _ (by simp [Fin.sum_univ_five]; norm_num))
    (v 0 - 4 * v 1 + 3 * v 2) 8 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hA1 := key ![0, 1, -2, 1, 0] (m0 _ (by simp [Fin.sum_univ_five]; norm_num))
    (v 1 - 2 * v 2 + v 3) 4 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hB1 := key ![0, 1, 0, -1, 0] (m0 _ (by simp [Fin.sum_univ_five]))
    (v 1 - v 3) 2 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hA2 := key ![0, 0, 1, -2, 1] (m0 _ (by simp [Fin.sum_univ_five]; norm_num))
    (v 2 - 2 * v 3 + v 4) 4 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hB2 := key ![0, 0, 3, -4, 1] (m0 _ (by simp [Fin.sum_univ_five]; norm_num))
    (3 * v 2 - 4 * v 3 + v 4) 8 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  norm_num at hA0 hB0 hA1 hB1 hA2 hB2
  fin_cases k
  · have := sq_le _ _ hA0
    have := sq_le _ _ hB0
    simp only [smoothnessIndicator]
    nlinarith
  · have := sq_le _ _ hA1
    have := sq_le _ _ hB1
    simp only [smoothnessIndicator]
    nlinarith
  · have := sq_le _ _ hA2
    have := sq_le _ _ hB2
    simp only [smoothnessIndicator]
    nlinarith

/-- The WENO-Z quantity `τ = |β₀ - β₂|` on the window of cell averages of a `C⁴` function is
`O(h⁵)`: `τ ≤ (1053 M₂ M₃ + 405 M₁ M₄) h⁵`, where `M_q` bounds `|f⁽ᵠ⁾|` on `|y - a| ≤ 3h`.
With `Aₖ`, `Bₖ` the two terms of `βₖ`,
`β₀ - β₂ = 13/12 (A₀ - A₂)(A₀ + A₂) + 1/4 (B₀ - B₂)(B₀ + B₂)`;
`A₀ - A₂` annihilates quadratics, `A₀ + A₂` linear functions, `B₀ + B₂ = Δ⁴` cubics and
`B₀ - B₂` constants. -/
theorem tau_le_of_window (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (a h M₁ M₂ M₃ M₄ : ℝ) (hh : 0 < h)
    (hM₁ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 1 f y| ≤ M₁)
    (hM₂ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 2 f y| ≤ M₂)
    (hM₃ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 3 f y| ≤ M₃)
    (hM₄ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 4 f y| ≤ M₄) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) :
    |smoothnessIndicator 0 v - smoothnessIndicator 2 v| ≤
      (1053 * M₂ * M₃ + 405 * M₁ * M₄) * h ^ 5 := by
  have hX := abs_window_le 3 (by norm_num) (by norm_num) ![1, -2, 0, 2, -1]
    (by intro m hm; fin_cases m <;> simp at hm <;> simp [momentMatrix, Fin.sum_univ_five] <;>
      norm_num)
    f (hf.of_le (by norm_num)) a h M₃ hh hM₃ v hv
    (v 0 - 2 * v 1 + 2 * v 3 - v 4) 6 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hY := abs_window_le 2 (by norm_num) (by norm_num) ![1, -2, 2, -2, 1]
    (by intro m hm; fin_cases m <;> simp at hm <;> simp [momentMatrix, Fin.sum_univ_five] <;>
      norm_num)
    f (hf.of_le (by norm_num)) a h M₂ hh hM₂ v hv
    (v 0 - 2 * v 1 + 2 * v 2 - 2 * v 3 + v 4) 8 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hZ := abs_window_le 1 (by norm_num) (by norm_num) ![1, -4, 0, 4, -1]
    (by intro m hm; fin_cases m <;> simp at hm; simp [momentMatrix, Fin.sum_univ_five])
    f (hf.of_le (by norm_num)) a h M₁ hh hM₁ v hv
    (v 0 - 4 * v 1 + 4 * v 3 - v 4) 10 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  have hW := abs_window_le 4 (by norm_num) (by norm_num) ![1, -4, 6, -4, 1]
    (by intro m hm; fin_cases m <;> simp at hm <;> simp [momentMatrix, Fin.sum_univ_five] <;>
      norm_num)
    f (hf.of_le (by norm_num)) a h M₄ hh hM₄ v hv
    (v 0 - 4 * v 1 + 6 * v 2 - 4 * v 3 + v 4) 16 (by simp [Fin.sum_univ_five]; ring)
    (by simp [Fin.sum_univ_five]; norm_num)
  norm_num [Nat.factorial] at hX hY hZ hW
  set X := v 0 - 2 * v 1 + 2 * v 3 - v 4
  set Y := v 0 - 2 * v 1 + 2 * v 2 - 2 * v 3 + v 4
  set Z := v 0 - 4 * v 1 + 4 * v 3 - v 4
  set W := v 0 - 4 * v 1 + 6 * v 2 - 4 * v 3 + v 4
  have hid : smoothnessIndicator 0 v - smoothnessIndicator 2 v =
      13 / 12 * (X * Y) + 1 / 4 * (Z * W) := by
    simp only [smoothnessIndicator, X, Y, Z, W]
    ring
  have hX' : |X| ≤ 27 * M₃ * h ^ 3 := by linarith
  have hY' : |Y| ≤ 36 * M₂ * h ^ 2 := by linarith
  have hZ' : |Z| ≤ 30 * M₁ * h := by linarith
  have hW' : |W| ≤ 54 * M₄ * h ^ 4 := by linarith
  have hXY : |X * Y| ≤ 27 * M₃ * h ^ 3 * (36 * M₂ * h ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hX' hY' (abs_nonneg _) ((abs_nonneg _).trans hX')
  have hZW : |Z * W| ≤ 30 * M₁ * h * (54 * M₄ * h ^ 4) := by
    rw [abs_mul]
    exact mul_le_mul hZ' hW' (abs_nonneg _) ((abs_nonneg _).trans hZ')
  rw [hid]
  calc |13 / 12 * (X * Y) + 1 / 4 * (Z * W)|
      ≤ 13 / 12 * |X * Y| + 1 / 4 * |Z * W| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (13 / 12 : ℝ), abs_mul (1 / 4 : ℝ),
          abs_of_pos (by norm_num : (0 : ℝ) < 13 / 12),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    _ ≤ 13 / 12 * (27 * M₃ * h ^ 3 * (36 * M₂ * h ^ 2)) +
          1 / 4 * (30 * M₁ * h * (54 * M₄ * h ^ 4)) := by
        gcongr
    _ = (1053 * M₂ * M₃ + 405 * M₁ * M₄) * h ^ 5 := by ring

/-! ### Perturbation of the normalized weights -/

/-- Normalized weights `dₖ xₖ / ∑ⱼ dⱼ xⱼ` for convex `d` and `xⱼ ∈ [L, U]`, `L > 0`, are within
`dₖ (U - L) / L` of `dₖ`. -/
theorem normalized_sub_le {ι : Type} [Fintype ι] (d x : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, d i = 1) (L U : ℝ) (hL : 0 < L) (hx : ∀ i, L ≤ x i ∧ x i ≤ U) (k : ι) :
    |d k * x k / ∑ j, d j * x j - d k| ≤ d k * ((U - L) / L) := by
  set S := ∑ j, d j * x j
  have hSL : L ≤ S := by
    calc L = ∑ j, d j * L := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ S := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).1 (hd j)
  have hSU : S ≤ U := by
    calc S ≤ ∑ j, d j * U :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j).2 (hd j)
      _ = U := by rw [← Finset.sum_mul, hs, one_mul]
  have hS : 0 < S := hL.trans_le hSL
  have hxS : |x k - S| ≤ U - L := by
    rw [abs_le]
    constructor <;> linarith [(hx k).1, (hx k).2]
  have e : d k * x k / S - d k = d k * (x k - S) / S := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_nonneg (hd k), abs_of_pos hS]
  have hUL : 0 ≤ U - L := (abs_nonneg _).trans hxS
  calc d k * |x k - S| / S ≤ d k * (U - L) / S := by
        gcongr
        exact hd k
    _ ≤ d k * (U - L) / L := by
        have := hd k
        gcongr
    _ = d k * ((U - L) / L) := by ring

/-- `(1 + t)^p - 1 ≤ p t (1 + t)^p` for `t ≥ 0`. -/
theorem one_add_pow_sub_one_le (t : ℝ) (ht : 0 ≤ t) :
    ∀ p : ℕ, (1 + t) ^ p - 1 ≤ p * t * (1 + t) ^ p
  | 0 => by simp
  | p + 1 => by
    have ih := one_add_pow_sub_one_le t ht p
    have h1 : 1 ≤ (1 + t) ^ p := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + t)
    have h3 : t ≤ t * ((1 + t) ^ p * (1 + t)) :=
      le_mul_of_one_le_right ht (one_le_mul_of_one_le_of_one_le h1 (by linarith))
    push_cast
    rw [pow_succ]
    linarith

/-- The WENO-JS weights with every `βⱼ ≤ B` are within `dₖ ((1 + B/ε)^p - 1)` of `dₖ`
(`αₖ / dₖ = (ε + βₖ)^{-p} ∈ [(ε + B)^{-p}, ε^{-p}]`). -/
theorem wenoWeights_sub_le (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (B : ℝ)
    (hB : ∀ j, smoothnessIndicator j v ≤ B) (k : Fin 3) :
    |wenoWeights ε p v k - linearWeights k| ≤ linearWeights k * ((1 + B / ε) ^ p - 1) := by
  have hβ0 := smoothnessIndicator_nonneg v
  have hB0 : 0 ≤ B := (hβ0 0).trans (hB 0)
  have hd : ∀ i, 0 ≤ linearWeights i := fun i => (linearWeights_pos i).le
  have hs : ∑ i, linearWeights i = 1 := by
    simp [linearWeights, Fin.sum_univ_three]
    norm_num
  have h := normalized_sub_le linearWeights (fun j => ((ε + smoothnessIndicator j v) ^ p)⁻¹) hd
    hs (((ε + B) ^ p)⁻¹) ((ε ^ p)⁻¹) (by positivity) (fun i => ⟨?_, ?_⟩) k
  · have e1 : wenoWeights ε p v k = linearWeights k * ((ε + smoothnessIndicator k v) ^ p)⁻¹ /
        ∑ j, linearWeights j * ((ε + smoothnessIndicator j v) ^ p)⁻¹ := by
      simp only [wenoWeights, div_eq_mul_inv]
    have e2 : ((ε ^ p)⁻¹ - ((ε + B) ^ p)⁻¹) / ((ε + B) ^ p)⁻¹ = (1 + B / ε) ^ p - 1 := by
      rw [show 1 + B / ε = (ε + B) / ε by field_simp, div_pow]
      field_simp
    rw [e1, ← e2]
    exact h
  · exact inv_anti₀ (by have := hβ0 i; positivity)
      (pow_le_pow_left₀ (by have := hβ0 i; positivity) (by linarith [hB i]) p)
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (by linarith [hβ0 i]) p)

/-- The WENO-Z weights are within `dₖ (τ/ε)^p` of `dₖ`, `τ = |β₀ - β₂|`
(`αₖ / dₖ = 1 + (τ / (ε + βₖ))^p ∈ [1, 1 + (τ/ε)^p]`). -/
theorem wenoZWeights_sub_le (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    |wenoZWeights ε p v k - linearWeights k| ≤
      linearWeights k * (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| / ε) ^ p := by
  have hβ0 := smoothnessIndicator_nonneg v
  set τ := |smoothnessIndicator 0 v - smoothnessIndicator 2 v| with hτ
  have hτ0 : 0 ≤ τ := abs_nonneg _
  have hd : ∀ i, 0 ≤ linearWeights i := fun i => (linearWeights_pos i).le
  have hs : ∑ i, linearWeights i = 1 := by
    simp [linearWeights, Fin.sum_univ_three]
    norm_num
  have h := normalized_sub_le linearWeights
    (fun j => 1 + (τ / (ε + smoothnessIndicator j v)) ^ p) hd hs 1 (1 + (τ / ε) ^ p) one_pos
    (fun i => ⟨?_, ?_⟩) k
  · have e1 : wenoZWeights ε p v k =
        linearWeights k * (1 + (τ / (ε + smoothnessIndicator k v)) ^ p) /
        ∑ j, linearWeights j * (1 + (τ / (ε + smoothnessIndicator j v)) ^ p) := by
      simp only [wenoZWeights, hτ]
    rw [e1]
    simpa using h
  · have := hβ0 i
    have : 0 ≤ (τ / (ε + smoothnessIndicator i v)) ^ p := by positivity
    linarith
  · have := hβ0 i
    have : (τ / (ε + smoothnessIndicator i v)) ^ p ≤ (τ / ε) ^ p :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hτ0 hε (by linarith)) p
    linarith

/-- With `p = 0` the WENO-Z weights are the linear weights. -/
theorem wenoZWeights_pow_zero (ε : ℝ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoZWeights ε 0 v k = linearWeights k := by
  have hs : ∑ i, linearWeights i = 1 := by
    simp [linearWeights, Fin.sum_univ_three]
    norm_num
  simp only [wenoZWeights, pow_zero]
  rw [← Finset.sum_mul, hs]
  field_simp

/-! ### The weights on smooth data, with explicit constants -/

/-- WENO-JS on the window of cell averages of a `C¹` function, `0 < h ≤ 1`, `ε > 0` fixed:
`|ωₖ - dₖ| ≤ p (1 + 300 M₁²/ε)^p (300 M₁²/ε) h²`, where `M₁` bounds `|f'|` on `|y - a| ≤ 3h`
(`βⱼ ≤ 300 M₁² h²` and `wenoWeights_sub_le`). -/
theorem wenoWeights_sub_le_of_window (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (a h M₁ : ℝ) (hh : 0 < h) (h1 : h ≤ 1)
    (hM : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 1 f y| ≤ M₁) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) (k : Fin 3) :
    |wenoWeights ε p v k - linearWeights k| ≤
      p * (1 + 300 * M₁ ^ 2 / ε) ^ p * (300 * M₁ ^ 2 / ε) * h ^ 2 := by
  have hβ := smoothnessIndicator_le_of_window f hf a h M₁ hh hM v hv
  have h0 := wenoWeights_sub_le ε hε p v _ hβ k
  have hc : 0 ≤ 300 * M₁ ^ 2 / ε := by positivity
  have hBe : 300 * M₁ ^ 2 * h ^ 2 / ε = 300 * M₁ ^ 2 / ε * h ^ 2 := by ring
  rw [hBe] at h0
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le h1
  have hdk : linearWeights k ≤ 1 := by fin_cases k <;> norm_num [linearWeights]
  have hb := one_add_pow_sub_one_le (300 * M₁ ^ 2 / ε * h ^ 2) (by positivity) p
  have hpow : (1 + 300 * M₁ ^ 2 / ε * h ^ 2) ^ p ≤ (1 + 300 * M₁ ^ 2 / ε) ^ p :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) p
  have hge : 0 ≤ (1 + 300 * M₁ ^ 2 / ε * h ^ 2) ^ p - 1 :=
    sub_nonneg.2 (one_le_pow₀ (by nlinarith))
  calc |wenoWeights ε p v k - linearWeights k|
      ≤ linearWeights k * ((1 + 300 * M₁ ^ 2 / ε * h ^ 2) ^ p - 1) := h0
    _ ≤ 1 * (p * (300 * M₁ ^ 2 / ε * h ^ 2) * (1 + 300 * M₁ ^ 2 / ε * h ^ 2) ^ p) :=
        mul_le_mul hdk hb hge zero_le_one
    _ ≤ p * (300 * M₁ ^ 2 / ε * h ^ 2) * (1 + 300 * M₁ ^ 2 / ε) ^ p := by
        rw [one_mul]
        gcongr
    _ = p * (1 + 300 * M₁ ^ 2 / ε) ^ p * (300 * M₁ ^ 2 / ε) * h ^ 2 := by ring

/-- WENO-Z on the window of cell averages of a `C⁴` function, `0 < h ≤ 1`, `ε > 0` fixed:
`|ωₖ - dₖ| ≤ ((1053 M₂ M₃ + 405 M₁ M₄) / ε)^p h⁴`, where `M_q` bounds `|f⁽ᵠ⁾|` on
`|y - a| ≤ 3h` (`τ = O(h⁵)` by `tau_le_of_window`, then `wenoZWeights_sub_le`; for `p = 0` the
weights are the linear weights). -/
theorem wenoZWeights_sub_le_of_window (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 4 f) (a h M₁ M₂ M₃ M₄ : ℝ) (hh : 0 < h) (h1 : h ≤ 1)
    (hM₁ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 1 f y| ≤ M₁)
    (hM₂ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 2 f y| ≤ M₂)
    (hM₃ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 3 f y| ≤ M₃)
    (hM₄ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 4 f y| ≤ M₄) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) (k : Fin 3) :
    |wenoZWeights ε p v k - linearWeights k| ≤
      ((1053 * M₂ * M₃ + 405 * M₁ * M₄) / ε) ^ p * h ^ 4 := by
  have hnn : ∀ (M : ℝ) (q : ℕ), (∀ y, |y - a| ≤ 3 * h → |iteratedDeriv q f y| ≤ M) → 0 ≤ M :=
    fun M q hM => (abs_nonneg _).trans (hM a (by rw [sub_self, abs_zero]; positivity))
  have h1' := hnn _ _ hM₁
  have h2' := hnn _ _ hM₂
  have h3' := hnn _ _ hM₃
  have h4' := hnn _ _ hM₄
  set K := 1053 * M₂ * M₃ + 405 * M₁ * M₄
  have hK : 0 ≤ K := by positivity
  rcases p with _ | q
  · rw [wenoZWeights_pow_zero, sub_self, abs_zero]
    positivity
  have hτ := tau_le_of_window f hf a h M₁ M₂ M₃ M₄ hh hM₁ hM₂ hM₃ hM₄ v hv
  have h0 := wenoZWeights_sub_le ε hε (q + 1) v k
  have hdk : linearWeights k ≤ 1 := by fin_cases k <;> norm_num [linearWeights]
  have hτε : |smoothnessIndicator 0 v - smoothnessIndicator 2 v| / ε ≤ K / ε * h ^ 5 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hτ hε.le
  have hpow : (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| / ε) ^ (q + 1) ≤
      (K / ε) ^ (q + 1) * h ^ 4 := by
    calc (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| / ε) ^ (q + 1)
        ≤ (K / ε * h ^ 5) ^ (q + 1) := pow_le_pow_left₀ (by positivity) hτε _
      _ = (K / ε) ^ (q + 1) * h ^ (5 * (q + 1)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (K / ε) ^ (q + 1) * h ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le h1 (by omega)) (by positivity)
  calc |wenoZWeights ε (q + 1) v k - linearWeights k|
      ≤ linearWeights k * (|smoothnessIndicator 0 v - smoothnessIndicator 2 v| / ε) ^ (q + 1) := h0
    _ ≤ 1 * ((K / ε) ^ (q + 1) * h ^ 4) := mul_le_mul hdk hpow (by positivity) zero_le_one
    _ = (K / ε) ^ (q + 1) * h ^ 4 := one_mul _

/-- A bound for `|f⁽ᵠ⁾|` on `|y - a| ≤ 3` for `f` of class `Cⁿ`, `q ≤ n`. -/
theorem exists_iteratedDeriv_bound (f : ℝ → ℝ) (n q : ℕ) (hq : q ≤ n) (hf : ContDiff ℝ n f)
    (a : ℝ) : ∃ M : ℝ, ∀ y, |y - a| ≤ 3 → |iteratedDeriv q f y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a - 3) (b := a + 3)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv q (by exact_mod_cast hq)).continuousOn
  refine ⟨M, fun y hy => ?_⟩
  rw [abs_le] at hy
  have := hM y ⟨by linarith, by linarith⟩
  rwa [Real.norm_eq_abs] at this

/-- On smooth data the WENO-JS weights are the linear weights up to `O(h²)` (the shape of the
statement of `ReconstructionSpec.lean`; `h₀ = 1`, the constant of
`wenoWeights_sub_le_of_window` with `M₁` a bound of `|f'|` on `[a - 3, a + 3]`). -/
theorem wenoWeights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ →
      (∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
        (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) →
      ∀ k : Fin 3, |wenoWeights ε p v k - linearWeights k| ≤ C * h ^ 2 := by
  obtain ⟨M₁, hM₁⟩ := exists_iteratedDeriv_bound f 5 1 (by norm_num) hf a
  refine ⟨p * (1 + 300 * M₁ ^ 2 / ε) ^ p * (300 * M₁ ^ 2 / ε), 1, one_pos,
    fun h v hh h1 hv k => ?_⟩
  exact wenoWeights_sub_le_of_window ε hε p f (hf.of_le (by norm_num)) a h M₁ hh h1
    (fun y hy => hM₁ y (by linarith)) v hv k

/-- On smooth data the WENO-Z weights are the linear weights up to `O(h⁴)` (the shape of the
statement of `ReconstructionSpec.lean`; `h₀ = 1`, the constant of
`wenoZWeights_sub_le_of_window` with `M_q` bounds of `|f⁽ᵠ⁾|` on `[a - 3, a + 3]`). -/
theorem wenoZWeights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ →
      (∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
        (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) →
      ∀ k : Fin 3, |wenoZWeights ε p v k - linearWeights k| ≤ C * h ^ 4 := by
  obtain ⟨M₁, hM₁⟩ := exists_iteratedDeriv_bound f 6 1 (by norm_num) hf a
  obtain ⟨M₂, hM₂⟩ := exists_iteratedDeriv_bound f 6 2 (by norm_num) hf a
  obtain ⟨M₃, hM₃⟩ := exists_iteratedDeriv_bound f 6 3 (by norm_num) hf a
  obtain ⟨M₄, hM₄⟩ := exists_iteratedDeriv_bound f 6 4 (by norm_num) hf a
  refine ⟨((1053 * M₂ * M₃ + 405 * M₁ * M₄) / ε) ^ p, 1, one_pos, fun h v hh h1 hv k => ?_⟩
  exact wenoZWeights_sub_le_of_window ε hε p f (hf.of_le (by norm_num)) a h M₁ M₂ M₃ M₄ hh h1
    (fun y hy => hM₁ y (by linarith)) (fun y hy => hM₂ y (by linarith))
    (fun y hy => hM₃ y (by linarith)) (fun y hy => hM₄ y (by linarith)) v hv k

/-! ### The reconstruction on smooth data -/

/-- Each three-cell reconstruction `qₖ` is third order on the window of cell averages of a `C³`
function: `|qₖ - f(a + h)| ≤ 39/2 M₃ h³`, where `M₃` bounds `|f⁽³⁾|` on `|y - a| ≤ 3h`
(`qₖ` is exact on quadratics; `abs_window_functional_sub_le` with `∑ⱼ |cⱼ| ≤ 10/3`). -/
theorem substencilValue_sub_le_of_window (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (a h M₃ : ℝ)
    (hh : 0 < h) (hM₃ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 3 f y| ≤ M₃) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) (k : Fin 3) :
    |substencilValue k v - f (a + h)| ≤ 39 / 2 * M₃ * h ^ 3 := by
  have hM0 : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ a (by rw [sub_self, abs_zero]; positivity))
  have key := fun (w : Fin 5 → ℝ) (hw : ∀ m : Fin 5, (m : ℕ) < 3 →
      ∑ j, momentMatrix 5 2 m j * w j = 1) =>
    abs_window_functional_sub_le 3 (by norm_num) (by norm_num) w 1 hw f hf a h M₃ hh hM₃ v hv
  fin_cases k
  · have := key ![1 / 3, -7 / 6, 11 / 6, 0, 0]
      (by intro m hm; fin_cases m <;> simp at hm <;> simp [momentMatrix, Fin.sum_univ_five] <;>
        norm_num)
    have e : ∑ j, ![(1 / 3 : ℝ), -7 / 6, 11 / 6, 0, 0] j * v j = substencilValue 0 v := by
      simp [Fin.sum_univ_five, substencilValue]
      ring
    have hs : ∑ j, |![(1 / 3 : ℝ), -7 / 6, 11 / 6, 0, 0] j| = 10 / 3 := by
      simp [Fin.sum_univ_five]
      norm_num
    rw [e, hs, one_mul] at this
    norm_num [Nat.factorial] at this
    simp only [Fin.zero_eta, Fin.isValue]
    have : 0 ≤ M₃ * h ^ 3 := by positivity
    nlinarith
  · have := key ![0, -1 / 6, 5 / 6, 1 / 3, 0]
      (by intro m hm; fin_cases m <;> simp at hm <;> simp [momentMatrix, Fin.sum_univ_five] <;>
        norm_num)
    have e : ∑ j, ![(0 : ℝ), -1 / 6, 5 / 6, 1 / 3, 0] j * v j = substencilValue 1 v := by
      simp [Fin.sum_univ_five, substencilValue]
      ring
    have hs : ∑ j, |![(0 : ℝ), -1 / 6, 5 / 6, 1 / 3, 0] j| = 4 / 3 := by
      simp [Fin.sum_univ_five]
      norm_num
    rw [e, hs, one_mul] at this
    norm_num [Nat.factorial] at this
    simp only [Fin.mk_one, Fin.isValue]
    have : 0 ≤ M₃ * h ^ 3 := by positivity
    nlinarith
  · have := key ![0, 0, 1 / 3, 5 / 6, -1 / 6]
      (by intro m hm; fin_cases m <;> simp at hm <;> simp [momentMatrix, Fin.sum_univ_five] <;>
        norm_num)
    have e : ∑ j, ![(0 : ℝ), 0, 1 / 3, 5 / 6, -1 / 6] j * v j = substencilValue 2 v := by
      simp [Fin.sum_univ_five, substencilValue]
      ring
    have hs : ∑ j, |![(0 : ℝ), 0, 1 / 3, 5 / 6, -1 / 6] j| = 4 / 3 := by
      simp [Fin.sum_univ_five]
      norm_num
    rw [e, hs, one_mul] at this
    norm_num [Nat.factorial] at this
    simp only [Fin.reduceFinMk, Fin.isValue]
    have : 0 ≤ M₃ * h ^ 3 := by positivity
    nlinarith

/-- The combination `∑ₖ dₖ qₖ` with the linear weights (the five-cell reconstruction, exact on
quartics) is fifth order on the window of cell averages of a `C⁵` function:
`|∑ₖ dₖ qₖ - f(a + h)| ≤ 513/100 M₅ h⁵`, where `M₅` bounds `|f⁽⁵⁾|` on `|y - a| ≤ 3h`. -/
theorem linearValue_sub_le_of_window (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f) (a h M₅ : ℝ)
    (hh : 0 < h) (hM₅ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 5 f y| ≤ M₅) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) :
    |∑ k, linearWeights k * substencilValue k v - f (a + h)| ≤ 513 / 100 * M₅ * h ^ 5 := by
  have := abs_window_functional_sub_le 5 (by norm_num) le_rfl
    ![1 / 30, -13 / 60, 47 / 60, 9 / 20, -1 / 20] 1
    (by intro m _; fin_cases m <;> simp [momentMatrix, Fin.sum_univ_five] <;> norm_num)
    f hf a h M₅ hh hM₅ v hv
  have e : ∑ j, ![(1 / 30 : ℝ), -13 / 60, 47 / 60, 9 / 20, -1 / 20] j * v j =
      ∑ k, linearWeights k * substencilValue k v := by
    simp [Fin.sum_univ_five, Fin.sum_univ_three, linearWeights, substencilValue]
    ring
  have hs : ∑ j, |![(1 / 30 : ℝ), -13 / 60, 47 / 60, 9 / 20, -1 / 20] j| = 23 / 15 := by
    simp [Fin.sum_univ_five]
    norm_num
  rw [e, hs, one_mul] at this
  norm_num [Nat.factorial] at this
  linarith

/-- For weights `ω` and `d` that both sum to `1`,
`∑ ωₖ qₖ - F = (∑ dₖ qₖ - F) + ∑ (ωₖ - dₖ)(qₖ - F)`. -/
theorem weighted_sub_eq (ω d q : Fin 3 → ℝ) (F : ℝ) (hω : ∑ k, ω k = 1) (hd : ∑ k, d k = 1) :
    ∑ k, ω k * q k - F = (∑ k, d k * q k - F) + ∑ k, (ω k - d k) * (q k - F) := by
  simp only [Fin.sum_univ_three] at *
  linear_combination F * hω - F * hd

/-- The error of `∑ ωₖ qₖ` for weights within `W` of `d` and values within `Q` of `F`:
`|∑ ωₖ qₖ - F| ≤ |∑ dₖ qₖ - F| + 3 W Q`. -/
theorem weighted_sub_le (ω d q : Fin 3 → ℝ) (F W Q : ℝ) (hω : ∑ k, ω k = 1)
    (hd : ∑ k, d k = 1) (hW : ∀ k, |ω k - d k| ≤ W) (hQ : ∀ k, |q k - F| ≤ Q) :
    |∑ k, ω k * q k - F| ≤ |∑ k, d k * q k - F| + 3 * (W * Q) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  rw [weighted_sub_eq ω d q F hω hd]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |(ω k - d k) * (q k - F)| ≤ ∑ _k : Fin 3, W * Q :=
        Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (hW k) (hQ k) (abs_nonneg _) hW0
    _ = 3 * (W * Q) := by simp

/-- WENO5-JS is fifth order on the window of cell averages of a `C⁵` function, `0 < h ≤ 1`,
`ε > 0` fixed: `|value - f(a + h)| ≤ (513/100 M₅ + 3 C_ω · 39/2 M₃) h⁵` with the constant
`C_ω = p (1 + 300 M₁²/ε)^p (300 M₁²/ε)` of `wenoWeights_sub_le_of_window`
(`weighted_sub_le`: the linear part is fifth order, the weights deviate by `O(h²)` and each
`qₖ` by `O(h³)`). -/
theorem weno5Value_sub_le_of_window (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 5 f) (a h M₁ M₃ M₅ : ℝ) (hh : 0 < h) (h1 : h ≤ 1)
    (hM₁ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 1 f y| ≤ M₁)
    (hM₃ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 3 f y| ≤ M₃)
    (hM₅ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 5 f y| ≤ M₅) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) :
    |weno5Value ε p v - f (a + h)| ≤
      (513 / 100 * M₅ + 3 * (p * (1 + 300 * M₁ ^ 2 / ε) ^ p * (300 * M₁ ^ 2 / ε)) *
        (39 / 2 * M₃)) * h ^ 5 := by
  have hs : ∑ i, linearWeights i = 1 := by
    simp [linearWeights, Fin.sum_univ_three]
    norm_num
  have h0 := weighted_sub_le (wenoWeights ε p v) linearWeights (fun k => substencilValue k v)
    (f (a + h)) _ _ (wenoWeights_sum ε hε p v) hs
    (wenoWeights_sub_le_of_window ε hε p f (hf.of_le (by norm_num)) a h M₁ hh h1 hM₁ v hv)
    (substencilValue_sub_le_of_window f (hf.of_le (by norm_num)) a h M₃ hh hM₃ v hv)
  have hlin := linearValue_sub_le_of_window f hf a h M₅ hh hM₅ v hv
  calc |weno5Value ε p v - f (a + h)|
      ≤ 513 / 100 * M₅ * h ^ 5 + 3 * (p * (1 + 300 * M₁ ^ 2 / ε) ^ p * (300 * M₁ ^ 2 / ε) *
          h ^ 2 * (39 / 2 * M₃ * h ^ 3)) := by
        unfold weno5Value
        linarith
    _ = _ := by ring

/-- WENO-Z is fifth order on the window of cell averages of a `C⁵` function, `0 < h ≤ 1`,
`ε > 0` fixed: `|value - f(a + h)| ≤ (513/100 M₅ + 3 C_ω · 39/2 M₃) h⁵` with the constant
`C_ω = ((1053 M₂ M₃ + 405 M₁ M₄)/ε)^p` of `wenoZWeights_sub_le_of_window` (the weights deviate by
`O(h⁴)`, so the nonlinear part is `O(h⁷)`, bounded by `h⁵` for `h ≤ 1`). -/
theorem wenoZ5Value_sub_le_of_window (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 5 f) (a h M₁ M₂ M₃ M₄ M₅ : ℝ) (hh : 0 < h) (h1 : h ≤ 1)
    (hM₁ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 1 f y| ≤ M₁)
    (hM₂ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 2 f y| ≤ M₂)
    (hM₃ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 3 f y| ≤ M₃)
    (hM₄ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 4 f y| ≤ M₄)
    (hM₅ : ∀ y, |y - a| ≤ 3 * h → |iteratedDeriv 5 f y| ≤ M₅) (v : Fin 5 → ℝ)
    (hv : ∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
      (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) :
    |wenoZ5Value ε p v - f (a + h)| ≤
      (513 / 100 * M₅ + 3 * ((1053 * M₂ * M₃ + 405 * M₁ * M₄) / ε) ^ p * (39 / 2 * M₃)) *
        h ^ 5 := by
  have hnn : ∀ (M : ℝ) (q : ℕ), (∀ y, |y - a| ≤ 3 * h → |iteratedDeriv q f y| ≤ M) → 0 ≤ M :=
    fun M q hM => (abs_nonneg _).trans (hM a (by rw [sub_self, abs_zero]; positivity))
  have h1' := hnn _ _ hM₁
  have h2' := hnn _ _ hM₂
  have h3' := hnn _ _ hM₃
  have h4' := hnn _ _ hM₄
  have hs : ∑ i, linearWeights i = 1 := by
    simp [linearWeights, Fin.sum_univ_three]
    norm_num
  set Cz := ((1053 * M₂ * M₃ + 405 * M₁ * M₄) / ε) ^ p
  have hCz : 0 ≤ Cz := by positivity
  have h0 := weighted_sub_le (wenoZWeights ε p v) linearWeights (fun k => substencilValue k v)
    (f (a + h)) _ _ (wenoZWeights_sum ε hε p v) hs
    (wenoZWeights_sub_le_of_window ε hε p f (hf.of_le (by norm_num)) a h M₁ M₂ M₃ M₄ hh h1
      hM₁ hM₂ hM₃ hM₄ v hv)
    (substencilValue_sub_le_of_window f (hf.of_le (by norm_num)) a h M₃ hh hM₃ v hv)
  have hlin := linearValue_sub_le_of_window f hf a h M₅ hh hM₅ v hv
  have h75 : h ^ 7 ≤ h ^ 5 := pow_le_pow_of_le_one hh.le h1 (by norm_num)
  have hprod : 0 ≤ 3 * Cz * (39 / 2 * M₃) := by positivity
  calc |wenoZ5Value ε p v - f (a + h)|
      ≤ 513 / 100 * M₅ * h ^ 5 + 3 * (Cz * h ^ 4 * (39 / 2 * M₃ * h ^ 3)) := by
        unfold wenoZ5Value
        linarith
    _ = 513 / 100 * M₅ * h ^ 5 + 3 * Cz * (39 / 2 * M₃) * h ^ 7 := by ring
    _ ≤ 513 / 100 * M₅ * h ^ 5 + 3 * Cz * (39 / 2 * M₃) * h ^ 5 := by gcongr
    _ = _ := by ring

/-- WENO5-JS is fifth order on smooth data (the shape of the statement of
`ReconstructionSpec.lean`; `h₀ = 1`, the constant of `weno5Value_sub_le_of_window` with `M_q`
bounds of `|f⁽ᵠ⁾|` on `[a - 3, a + 3]`; only `C⁵` is used). -/
theorem weno5Value_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ →
      (∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
        (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) →
      |weno5Value ε p v - f (a + h)| ≤ C * h ^ 5 := by
  obtain ⟨M₁, hM₁⟩ := exists_iteratedDeriv_bound f 6 1 (by norm_num) hf a
  obtain ⟨M₃, hM₃⟩ := exists_iteratedDeriv_bound f 6 3 (by norm_num) hf a
  obtain ⟨M₅, hM₅⟩ := exists_iteratedDeriv_bound f 6 5 (by norm_num) hf a
  refine ⟨513 / 100 * M₅ + 3 * (p * (1 + 300 * M₁ ^ 2 / ε) ^ p * (300 * M₁ ^ 2 / ε)) *
    (39 / 2 * M₃), 1, one_pos, fun h v hh h1 hv => ?_⟩
  exact weno5Value_sub_le_of_window ε hε p f (hf.of_le (by norm_num)) a h M₁ M₃ M₅ hh h1
    (fun y hy => hM₁ y (by linarith)) (fun y hy => hM₃ y (by linarith))
    (fun y hy => hM₅ y (by linarith)) v hv

/-- WENO-Z is fifth order on smooth data (the shape of the statement of
`ReconstructionSpec.lean`; `h₀ = 1`, the constant of `wenoZ5Value_sub_le_of_window` with `M_q`
bounds of `|f⁽ᵠ⁾|` on `[a - 3, a + 3]`; only `C⁵` is used). -/
theorem wenoZ5Value_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ →
      (∀ j : Fin 5, v j = (1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - 2) * h)..
        (a + (((j : ℕ) : ℝ) - 2) * h + h), f y) →
      |wenoZ5Value ε p v - f (a + h)| ≤ C * h ^ 5 := by
  obtain ⟨M₁, hM₁⟩ := exists_iteratedDeriv_bound f 6 1 (by norm_num) hf a
  obtain ⟨M₂, hM₂⟩ := exists_iteratedDeriv_bound f 6 2 (by norm_num) hf a
  obtain ⟨M₃, hM₃⟩ := exists_iteratedDeriv_bound f 6 3 (by norm_num) hf a
  obtain ⟨M₄, hM₄⟩ := exists_iteratedDeriv_bound f 6 4 (by norm_num) hf a
  obtain ⟨M₅, hM₅⟩ := exists_iteratedDeriv_bound f 6 5 (by norm_num) hf a
  refine ⟨513 / 100 * M₅ + 3 * ((1053 * M₂ * M₃ + 405 * M₁ * M₄) / ε) ^ p * (39 / 2 * M₃), 1,
    one_pos, fun h v hh h1 hv => ?_⟩
  exact wenoZ5Value_sub_le_of_window ε hε p f (hf.of_le (by norm_num)) a h M₁ M₂ M₃ M₄ M₅ hh h1
    (fun y hy => hM₁ y (by linarith)) (fun y hy => hM₂ y (by linarith))
    (fun y hy => hM₃ y (by linarith)) (fun y hy => hM₄ y (by linarith))
    (fun y hy => hM₅ y (by linarith)) v hv

end SciLean.Theory.FinDiff
