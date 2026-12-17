/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theory: the Chebyshev bound of the CG convergence rate

Mathlib only: no NumLean, no `Impl`. The polynomial part of the CG error bound (`cg_error_le`):
for `0 < μ ≤ L` and every `k` there is a polynomial `p` of degree at most `k` with `p(0) = 1` and
`|p(t)| ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ` on `[μ, L]`, `κ = L / μ` (`exists_poly_chebyshev_bound`).

For `L > μ` it is the shifted and scaled Chebyshev polynomial
`p(t) = T_k((L + μ - 2t) / (L - μ)) / T_k(x₀)` with `x₀ = (κ + 1) / (κ - 1) > 1`: the affine map
sends `[μ, L]` onto `[-1, 1]`, where `|T_k| ≤ 1` (`Polynomial.Chebyshev.abs_eval_T_real_le_one`),
and `0` to `x₀`. Outside `[-1, 1]`, `x₀ = cosh θ` for `θ = log ((√κ + 1) / (√κ - 1))`
(`cosh_log_chebyshev`), so `T_k(x₀) = cosh (k θ) ≥ exp (k θ) / 2 = ((√κ + 1) / (√κ - 1))ᵏ / 2`
(`Polynomial.Chebyshev.T_real_cosh`, `eval_T_chebyshev_ge`). For `L = μ` the bound is `0` for
`k ≥ 1`, attained by `p = 1 - X / μ`, and `2` for `k = 0`, attained by `p = 1`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Krylov

open Polynomial Real

/-- For `s > 1` and `θ = log ((s + 1) / (s - 1))`, `cosh θ = (s² + 1) / (s² - 1)`.
Proof: routine (`cosh θ = (eᶿ + e⁻ᶿ) / 2`, `exp_log`, `field_simp`). -/
theorem cosh_log_chebyshev {s : ℝ} (hs : 1 < s) :
    cosh (log ((s + 1) / (s - 1))) = (s ^ 2 + 1) / (s ^ 2 - 1) := by
  have h1 : 0 < s - 1 := by linarith
  have h2 : 0 < s + 1 := by linarith
  have hpos : 0 < (s + 1) / (s - 1) := div_pos h2 h1
  rw [cosh_eq, exp_neg, exp_log hpos, inv_div]
  have h3 : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  rw [h3]
  field_simp
  ring

/-- For `s > 1`, `T_k((s² + 1) / (s² - 1)) ≥ ((s + 1) / (s - 1))ᵏ / 2`.
Proof: routine (`cosh_log_chebyshev`, `T_real_cosh`, `cosh x ≥ exp x / 2`, `exp_natCast_mul`). -/
theorem eval_T_chebyshev_ge {s : ℝ} (hs : 1 < s) (k : ℕ) :
    ((s + 1) / (s - 1)) ^ k / 2 ≤ (Chebyshev.T ℝ (k : ℤ)).eval ((s ^ 2 + 1) / (s ^ 2 - 1)) := by
  have hpos : 0 < (s + 1) / (s - 1) := div_pos (by linarith) (by linarith)
  rw [← cosh_log_chebyshev hs, Chebyshev.T_real_cosh, cosh_eq]
  have he : exp (((k : ℤ) : ℝ) * log ((s + 1) / (s - 1))) = ((s + 1) / (s - 1)) ^ k := by
    rw [Int.cast_natCast, exp_natCast_mul, exp_log hpos]
  rw [he]
  have := exp_pos (-(((k : ℤ) : ℝ) * log ((s + 1) / (s - 1))))
  linarith

/-- The degenerate case `L = μ` of `exists_poly_chebyshev_bound`: `p = 1` for `k = 0`, and
`p = 1 - X / μ`, which vanishes at `μ`, for `k ≥ 1`.
Proof: routine. -/
theorem exists_poly_chebyshev_bound_eq {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ k ∧ ∀ t ∈ Set.Icc μ μ,
      |p.eval t| ≤ 2 * ((√(μ / μ) - 1) / (√(μ / μ) + 1)) ^ k := by
  rw [div_self hμ.ne', sqrt_one, sub_self, zero_div]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, by simp, by simp, fun t _ => by norm_num⟩
  · refine ⟨C 1 - C (1 / μ) * X, by simp, ?_, fun t ht => ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp; omega)
    · have : t = μ := le_antisymm ht.2 ht.1
      subst this
      simp [hμ.ne', zero_pow hk.ne']

/-- **The Chebyshev bound** of the CG convergence rate: for `0 < μ ≤ L` and every `k` there is a
real polynomial `p` with `p(0) = 1`, `deg p ≤ k` and `|p(t)| ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ` for all
`t ∈ [μ, L]`, `κ = L / μ`.
Proof: medium. `L = μ`: `exists_poly_chebyshev_bound_eq`. `L > μ`: with `s = √κ > 1`,
`p(t) = T_k((L + μ - 2t) / (L - μ)) / T_k(x₀)`, `x₀ = (s² + 1) / (s² - 1) = (L + μ) / (L - μ)`;
the affine map sends `[μ, L]` into `[-1, 1]` where `|T_k| ≤ 1` (`abs_eval_T_real_le_one`), and
`T_k(x₀) ≥ ((s + 1) / (s - 1))ᵏ / 2 > 0` (`eval_T_chebyshev_ge`); the degree is that of `T_k`
(`natDegree_T`) times `1`. -/
theorem exists_poly_chebyshev_bound {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (k : ℕ) :
    ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ k ∧ ∀ t ∈ Set.Icc μ L,
      |p.eval t| ≤ 2 * ((√(L / μ) - 1) / (√(L / μ) + 1)) ^ k := by
  rcases hμL.lt_or_eq with hlt | heq
  swap
  · subst heq
    exact exists_poly_chebyshev_bound_eq hμ k
  -- `s = √κ > 1` and `x₀ = (s² + 1) / (s² - 1) = (L + μ) / (L - μ)`
  set s : ℝ := √(L / μ) with hs_def
  have hκ : 1 < L / μ := (one_lt_div hμ).mpr hlt
  have hs : 1 < s := by rw [hs_def, lt_sqrt zero_le_one]; simpa using hκ
  have hs2 : s ^ 2 = L / μ := sq_sqrt (by positivity)
  have hLμ : 0 < L - μ := sub_pos.mpr hlt
  have hx₀ : (s ^ 2 + 1) / (s ^ 2 - 1) = (L + μ) / (L - μ) := by
    rw [hs2]
    field_simp
  set T : ℝ[X] := Chebyshev.T ℝ (k : ℤ) with hT
  set c : ℝ := T.eval ((L + μ) / (L - μ)) with hc
  have hcge : ((s + 1) / (s - 1)) ^ k / 2 ≤ c := by
    rw [hc, ← hx₀]
    exact eval_T_chebyshev_ge hs k
  have hq : 0 < (s + 1) / (s - 1) := div_pos (by linarith) (by linarith)
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hcge
  -- the affine map `t ↦ (L + μ - 2 t) / (L - μ)`
  set a : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X with ha
  have heval_a : ∀ t, a.eval t = (L + μ - 2 * t) / (L - μ) := by
    intro t
    simp only [ha, eval_sub, eval_C, eval_mul, eval_X]
    field_simp
  refine ⟨C c⁻¹ * T.comp a, ?_, ?_, fun t ht => ?_⟩
  · simp only [eval_mul, eval_C, eval_comp, heval_a, mul_zero, sub_zero]
    rw [← hc]
    exact inv_mul_cancel₀ hcpos.ne'
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_)
    have hTdeg : T.natDegree = k := by
      rw [hT, Chebyshev.natDegree_T]
      simp
    have hadeg : a.natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    rw [hTdeg]
    calc k * a.natDegree ≤ k * 1 := Nat.mul_le_mul_left k hadeg
      _ = k := mul_one k
  · simp only [eval_mul, eval_C, eval_comp, heval_a]
    have hy : |(L + μ - 2 * t) / (L - μ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hLμ, div_le_one hLμ, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hT1 : |T.eval ((L + μ - 2 * t) / (L - μ))| ≤ 1 := Chebyshev.abs_eval_T_real_le_one _ hy
    rw [abs_mul, abs_inv, abs_of_pos hcpos]
    -- `1 / c ≤ 2 / ((s + 1) / (s - 1))ᵏ = 2 ((s - 1) / (s + 1))ᵏ`
    have hinv : c⁻¹ ≤ 2 * ((s - 1) / (s + 1)) ^ k := by
      have hqk : 0 < ((s + 1) / (s - 1)) ^ k := pow_pos hq k
      have e : ((s - 1) / (s + 1)) ^ k = (((s + 1) / (s - 1)) ^ k)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [e, inv_le_comm₀ hcpos (by positivity), mul_inv, inv_inv]
      linarith
    calc c⁻¹ * |T.eval ((L + μ - 2 * t) / (L - μ))| ≤ c⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hT1 (inv_nonneg.mpr hcpos.le)
      _ = c⁻¹ := mul_one _
      _ ≤ 2 * ((s - 1) / (s + 1)) ^ k := hinv

end SciLean.Theory.LinearAlgebra.Krylov
