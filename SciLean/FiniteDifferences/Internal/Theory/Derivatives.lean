/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import SciLean.FiniteDifferences.Internal.Theory.Stencils

/-!
# Theory: Richardson extrapolation and the coordinate formulas

Mathlib-only statements behind `SciLean.FiniteDifferences.DerivativesSpec`.

* `richardsonExponent`, `richardson`: the exponents of the levels and the Richardson table
  `T j 0 = D (h / t ^ j)`, `T (j + 1) (l + 1) = T (j + 1) l + (T (j + 1) l - T j l) / (t ^ e l - 1)`
  (`derivative_central2_richardson`, `derivative_forward1_richardson`, and the table of
  `Impl.FinDiff.Derivatives.derivative` at `ℝ`).
* `richardson_one_one`: the first level is `(t ^ e₀ D (h / t) - D h) / (t ^ e₀ - 1)`
  (`derivative_central2_richardson`).
* `richardson_step_error_le`: the order gain of one level, from an expansion of `D` with a
  leading term `c η ^ p` and a remainder of order `q` (`derivative_central2_richardson_error`).
* `central_quotient_expansion`: the even expansion of the central quotient from Taylor
  (`derivative_central2_richardson_error`).
* `central_quotient_error_le`: the truncation error of the central quotient
  (`derivative_central2_error`).
* `central_richardson_error_le`: the error of one Richardson level of the central quotient,
  `h ^ 4 M / 288` (`derivative_central2_richardson_error`).
* `mixedDifference`, `mixedDifference_swap`, `mixedDifference_quadratic`: the mixed second
  difference of the Hessian (`hessian_offDiag`, `hessian_symm`).
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Finset

/-! ### The Richardson table -/

/-- The power of `h` removed by the Richardson level `l + 1` for a stencil of order `p`:
`p + l` times `2` if the error expansion has only every other power (`symm`), else `p + l`.
Proof: none (a definition). -/
def richardsonExponent (p : ℕ) (symm : Bool) (l : ℕ) : ℕ :=
  p + l * (if symm then 2 else 1)

/-- The Richardson table of the quotient `D` with the first step `h`, ratio `t` and level
exponents `e`: `T j 0 = D (h / t ^ j)`, and
`T (j + 1) (l + 1) = T (j + 1) l + (T (j + 1) l - T j l) / (t ^ e l - 1)`. The entries with
`l > j` are unused; the entry `(0, l + 1)` is fixed as `T 0 l`.
Proof: none (a definition). -/
noncomputable def richardson (D : ℝ → ℝ) (h t : ℝ) (e : ℕ → ℕ) : ℕ → ℕ → ℝ
  | j, 0 => D (h / t ^ j)
  | 0, l + 1 => richardson D h t e 0 l
  | j + 1, l + 1 =>
    richardson D h t e (j + 1) l +
      (richardson D h t e (j + 1) l - richardson D h t e j l) / (t ^ e l - 1)

/-- The first column of the table is the quotients `D (h / t ^ j)`.
Proof: routine (the defining equation). -/
@[simp] theorem richardson_zero_right (D : ℝ → ℝ) (h t : ℝ) (e : ℕ → ℕ) (j : ℕ) :
    richardson D h t e j 0 = D (h / t ^ j) := by
  cases j <;> simp [richardson]

/-- The recurrence of the table.
Proof: routine (the defining equation). -/
@[simp] theorem richardson_succ_succ (D : ℝ → ℝ) (h t : ℝ) (e : ℕ → ℕ) (j l : ℕ) :
    richardson D h t e (j + 1) (l + 1) =
      richardson D h t e (j + 1) l +
        (richardson D h t e (j + 1) l - richardson D h t e j l) / (t ^ e l - 1) := by
  rw [richardson]

/-- The unused entries above the diagonal at the first row.
Proof: routine (the defining equation). -/
@[simp] theorem richardson_zero_succ (D : ℝ → ℝ) (h t : ℝ) (e : ℕ → ℕ) (l : ℕ) :
    richardson D h t e 0 (l + 1) = richardson D h t e 0 l := by
  rw [richardson]

/-- The first level with the first two quotients: `T 1 1 = (t ^ e₀ D (h / t) - D h) / (t ^ e₀ - 1)`.
Used by `derivative_central2_richardson` (`t = 2`, `e₀ = 2`: `(4 D (h / 2) - D h) / 3`) and
`derivative_forward1_richardson` (`e₀ = 1`).
Proof: routine (unfold the table, `field_simp`). -/
theorem richardson_one_one (D : ℝ → ℝ) (h t : ℝ) (e : ℕ → ℕ) (he : t ^ e 0 ≠ 1) :
    richardson D h t e 1 1 = (t ^ e 0 * D (h / t) - D h) / (t ^ e 0 - 1) := by
  have h1 : t ^ e 0 - 1 ≠ 0 := sub_ne_zero.mpr he
  rw [richardson_succ_succ, richardson_zero_right, richardson_zero_right]
  simp only [pow_zero, zero_add, pow_one, div_one]
  field_simp
  ring

/-! ### The order gain of one level -/

/-- The order gain of one Richardson level: if `D η = L + c η ^ p + E η` for `η ∈ {h, h / t}`
with `|E η| ≤ K |η| ^ q`, `1 < t` and `0 < p`, then the extrapolated value
`(t ^ p D (h / t) - D h) / (t ^ p - 1)` has the term `c η ^ p` eliminated and the error
`|· - L| ≤ K (t ^ p (|h| / t) ^ q + |h| ^ q) / (t ^ p - 1)`.
Used by `central_richardson_error_le` (`derivative_central2_richardson_error`).
Proof: routine (`t ^ p (h / t) ^ p = h ^ p`, so the numerator is `(t ^ p - 1) L + t ^ p E (h / t) -
E h`; triangle inequality). -/
theorem richardson_step_error_le (D E : ℝ → ℝ) (L c K h t : ℝ) (p q : ℕ) (ht : 1 < t)
    (hp : 0 < p)
    (hD : ∀ η, η = h ∨ η = h / t → D η = L + c * η ^ p + E η)
    (hE : ∀ η, η = h ∨ η = h / t → |E η| ≤ K * |η| ^ q) :
    |(t ^ p * D (h / t) - D h) / (t ^ p - 1) - L| ≤
      K * (t ^ p * (|h| / t) ^ q + |h| ^ q) / (t ^ p - 1) := by
  have ht0 : 0 < t := by linarith
  have htp : 1 < t ^ p := one_lt_pow₀ ht hp.ne'
  have hden : 0 < t ^ p - 1 := by linarith
  have h1 := hD (h / t) (Or.inr rfl)
  have h0 := hD h (Or.inl rfl)
  have hpow : t ^ p * (h / t) ^ p = h ^ p := by
    rw [div_pow]
    field_simp
  have key : (t ^ p * D (h / t) - D h) / (t ^ p - 1) - L =
      (t ^ p * E (h / t) - E h) / (t ^ p - 1) := by
    rw [h1, h0]
    field_simp
    have : t ^ p * (c * (h / t) ^ p) = c * h ^ p := by rw [← hpow]; ring
    linear_combination this
  rw [key, abs_div, abs_of_pos hden]
  refine div_le_div_of_nonneg_right ?_ hden.le
  have e1 := hE (h / t) (Or.inr rfl)
  have e0 := hE h (Or.inl rfl)
  have habs : |h / t| = |h| / t := by rw [abs_div, abs_of_pos ht0]
  rw [habs] at e1
  calc |t ^ p * E (h / t) - E h| ≤ |t ^ p * E (h / t)| + |E h| := abs_sub _ _
    _ = t ^ p * |E (h / t)| + |E h| := by rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ t ^ p * (K * (|h| / t) ^ q) + K * |h| ^ q := by
        gcongr
    _ = K * (t ^ p * (|h| / t) ^ q + |h| ^ q) := by ring

/-! ### The central quotient -/

/-- The sum of the odd Taylor terms: `f (x + h) - f (x - h)` is twice the odd part of the
Taylor polynomial plus the difference of the two remainders of order `n`.
Proof: routine (`taylorRemainder` and `Finset.sum_range_succ`). -/
theorem sub_eq_remainders (f : ℝ → ℝ) (x h : ℝ) (n : ℕ) :
    f (x + h) - f (x - h) =
      taylorRemainder f x h n - taylorRemainder f x (-h) n +
        ∑ q ∈ range n, iteratedDeriv q f x * (h ^ q - (-h) ^ q) / (q.factorial : ℝ) := by
  unfold taylorRemainder
  rw [← sub_eq_add_neg x h]
  have hS : ∑ q ∈ range n, iteratedDeriv q f x * h ^ q / (q.factorial : ℝ) -
      ∑ q ∈ range n, iteratedDeriv q f x * (-h) ^ q / (q.factorial : ℝ) =
        ∑ q ∈ range n, iteratedDeriv q f x * (h ^ q - (-h) ^ q) / (q.factorial : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  linarith

/-- The even expansion of the central quotient: for `f` of class `C⁵`, `0 < h` and
`|f⁽⁵⁾| ≤ M` on `|y - x| ≤ h`,
`|(f (x + h) - f (x - h)) / (2 h) - f' x - f''' x h² / 6| ≤ M h⁴ / 120`.
Used by `central_richardson_error_le` (`derivative_central2_richardson_error`).
Proof: medium (the Taylor polynomials of `f (x ± h)` of order `5` differ by twice the odd
terms `f' h + f''' h³ / 6`; each remainder is at most `M h⁵ / 120` by `abs_taylorRemainder_le`). -/
theorem central_quotient_expansion (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f) (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 5 f y| ≤ M) :
    |(f (x + h) - f (x - h)) / (2 * h) - deriv f x - iteratedDeriv 3 f x * h ^ 2 / 6| ≤
      M * h ^ 4 / 120 := by
  have hf' : ContDiff ℝ ((5 : ℕ) : WithTop ℕ∞) f := by exact_mod_cast hf
  have hR1 := abs_taylorRemainder_le f 5 (by norm_num) hf' x h M
    (fun y hy => hM y (by rwa [abs_of_pos hh] at hy))
  have hR2 := abs_taylorRemainder_le f 5 (by norm_num) hf' x (-h) M
    (fun y hy => hM y (by rwa [abs_neg, abs_of_pos hh] at hy))
  rw [abs_neg, abs_of_pos hh] at hR2
  rw [abs_of_pos hh] at hR1
  have hs := sub_eq_remainders f x h 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add,
    iteratedDeriv_one] at hs
  have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at hR1 hR2
  have hq : (f (x + h) - f (x - h)) / (2 * h) - deriv f x - iteratedDeriv 3 f x * h ^ 2 / 6 =
      (taylorRemainder f x h 5 - taylorRemainder f x (-h) 5) / (2 * h) := by
    rw [hs]
    simp only [iteratedDeriv_zero]
    field_simp
    norm_num [Nat.factorial]
    ring
  rw [hq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h), div_le_iff₀ (by positivity)]
  calc |taylorRemainder f x h 5 - taylorRemainder f x (-h) 5|
      ≤ |taylorRemainder f x h 5| + |taylorRemainder f x (-h) 5| := abs_sub _ _
    _ ≤ M * h ^ 5 / 120 + M * h ^ 5 / 120 := add_le_add hR1 hR2
    _ = M * h ^ 4 / 120 * (2 * h) := by ring

/-- The truncation error of the central quotient: for `f` of class `C³` and `|f'''| ≤ M` on
`|y - x| ≤ h`, `|(f (x + h) - f (x - h)) / (2 h) - f' x| ≤ h² M / 6`.
Used by `derivative_central2_error`.
Proof: medium (the Taylor polynomials of `f (x ± h)` of order `3` differ by `2 f' h`; each
remainder is at most `M h³ / 6` by `abs_taylorRemainder_le`). -/
theorem central_quotient_error_le (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 3 f y| ≤ M) :
    |(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ h ^ 2 * M / 6 := by
  have hf' : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) f := by exact_mod_cast hf
  have hR1 := abs_taylorRemainder_le f 3 (by norm_num) hf' x h M
    (fun y hy => hM y (by rwa [abs_of_pos hh] at hy))
  have hR2 := abs_taylorRemainder_le f 3 (by norm_num) hf' x (-h) M
    (fun y hy => hM y (by rwa [abs_neg, abs_of_pos hh] at hy))
  rw [abs_neg, abs_of_pos hh] at hR2
  rw [abs_of_pos hh] at hR1
  have hs := sub_eq_remainders f x h 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add,
    iteratedDeriv_one] at hs
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at hR1 hR2
  have hq : (f (x + h) - f (x - h)) / (2 * h) - deriv f x =
      (taylorRemainder f x h 3 - taylorRemainder f x (-h) 3) / (2 * h) := by
    rw [hs]
    simp only [iteratedDeriv_zero]
    field_simp
    norm_num [Nat.factorial]
  rw [hq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h), div_le_iff₀ (by positivity)]
  calc |taylorRemainder f x h 3 - taylorRemainder f x (-h) 3|
      ≤ |taylorRemainder f x h 3| + |taylorRemainder f x (-h) 3| := abs_sub _ _
    _ ≤ M * h ^ 3 / 6 + M * h ^ 3 / 6 := add_le_add hR1 hR2
    _ = h ^ 2 * M / 6 * (2 * h) := by ring

/-- One Richardson level of the central quotient `D η = (f (x + η) - f (x - η)) / (2 η)` with the
ratio `2`: for `f` of class `C⁵`, `0 < h` and `|f⁽⁵⁾| ≤ M` on `|y - x| ≤ h`,
`|(4 D (h / 2) - D h) / 3 - f' x| ≤ h⁴ M / 288`.
Used by `derivative_central2_richardson_error`.
Proof: medium (`central_quotient_expansion` at `h` and `h / 2` gives the expansion with
`c = f''' x / 6`, `p = 2`, `q = 4`, `K = M / 120`; `richardson_step_error_le` with `t = 2`:
`(M / 120) (4 (h / 2) ^ 4 + h ^ 4) / 3 = M h ^ 4 / 288`). -/
theorem central_richardson_error_le (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f) (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 5 f y| ≤ M) :
    |(4 * ((f (x + h / 2) - f (x - h / 2)) / (2 * (h / 2))) -
        (f (x + h) - f (x - h)) / (2 * h)) / 3 - deriv f x| ≤ h ^ 4 * M / 288 := by
  set D : ℝ → ℝ := fun η => (f (x + η) - f (x - η)) / (2 * η) with hD
  set E : ℝ → ℝ := fun η => D η - deriv f x - iteratedDeriv 3 f x * η ^ 2 / 6 with hE
  have hexp : ∀ η, 0 < η → η ≤ h → |E η| ≤ M / 120 * |η| ^ 4 := by
    intro η hη hηh
    have := central_quotient_expansion f hf x η M hη (fun y hy => hM y (hy.trans hηh))
    rw [abs_of_pos hη]
    calc |E η| ≤ M * η ^ 4 / 120 := this
      _ = M / 120 * η ^ 4 := by ring
  have hh2 : 0 < h / 2 := by positivity
  have step := richardson_step_error_le D E (deriv f x) (iteratedDeriv 3 f x / 6) (M / 120) h 2 2 4
    (by norm_num) (by norm_num)
    (fun η _ => by simp only [hE]; ring)
    (fun η hη => by
      rcases hη with rfl | rfl
      · exact hexp _ hh le_rfl
      · exact hexp _ hh2 (by linarith))
  have e : (4 * D (h / 2) - D h) / 3 = (2 ^ 2 * D (h / 2) - D h) / (2 ^ 2 - 1) := by norm_num
  show |(4 * D (h / 2) - D h) / 3 - deriv f x| ≤ h ^ 4 * M / 288
  have hb : M / 120 * (2 ^ 2 * (|h| / 2) ^ 4 + |h| ^ 4) / (2 ^ 2 - 1) = h ^ 4 * M / 288 := by
    rw [abs_of_pos hh]; ring
  rw [e, ← hb]
  exact step

/-! ### The mixed second difference -/

/-- The mixed second difference of `g` at `(a, b)` with the steps `h` and `k`:
`(g (a + h, b + k) - g (a + h, b - k) - g (a - h, b + k) + g (a - h, b - k)) / (4 h k)`, the
off-diagonal Hessian entry (`hessian_offDiag`).
Proof: none (a definition). -/
noncomputable def mixedDifference (g : ℝ → ℝ → ℝ) (a b h k : ℝ) : ℝ :=
  (g (a + h) (b + k) - g (a + h) (b - k) - g (a - h) (b + k) + g (a - h) (b - k)) / (4 * h * k)

/-- The mixed difference is symmetric when the two variables (with their steps) are exchanged:
`mixedDifference g a b h k = mixedDifference (fun u v => g v u) b a k h`. Used by `hessian_symm`.
Proof: routine (unfold, `ring`). -/
theorem mixedDifference_swap (g : ℝ → ℝ → ℝ) (a b h k : ℝ) :
    mixedDifference g a b h k = mixedDifference (fun u v => g v u) b a k h := by
  unfold mixedDifference
  dsimp only
  ring

/-- The mixed difference is exact on the quadratics
`g a b = c₀ + c₁ a + c₂ b + c₃ a b + c₄ a² + c₅ b²`: it is `c₃` for `h, k ≠ 0`.
Used by `hessian_offDiag`.
Proof: routine (unfold, `field_simp`, `ring`). -/
theorem mixedDifference_quadratic (c₀ c₁ c₂ c₃ c₄ c₅ a b h k : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) :
    mixedDifference (fun a b => c₀ + c₁ * a + c₂ * b + c₃ * a * b + c₄ * a ^ 2 + c₅ * b ^ 2)
      a b h k = c₃ := by
  unfold mixedDifference
  field_simp
  ring

end SciLean.Theory.FinDiff
