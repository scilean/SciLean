/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Qify
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Data.Finset.Sort

/-!
# Legendre polynomials

The Legendre polynomial `Pₙ` over `ℝ` in the standard normalization `Pₙ(1) = 1`, defined from
Mathlib's shifted Legendre polynomial by `Pₙ(x) = P̃ₙ((1 - x)/2)`, with Bonnet's three-term
recurrence (`legendre_succ_succ`, proved coefficient by coefficient for `P̃ₙ`), its derivative form,
the leading coefficient, and orthogonality to lower degrees (`integral_legendre_mul_eq_zero`, from
Rodrigues' formula and iterated integration by parts), and its `n` simple roots in `(-1, 1)`
(`card_roots_toFinset_legendre`, by Rolle on Rodrigues' formula), `Pₙ(-1) = (-1)ⁿ` and the norm
`∫₋₁¹ Pₙ² = 2/(2n + 1)` (`integral_legendre_sq`). Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open Polynomial

/-- The Legendre polynomial `Pₙ` over `ℝ`, with `Pₙ(x) = P̃ₙ((1 - x)/2)` where `P̃ₙ` is Mathlib's
shifted Legendre polynomial; so `Pₙ(1) = 1`. -/
noncomputable def legendre (n : ℕ) : Polynomial ℝ :=
  ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).comp
    (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))

private lemma natDegree_affine : (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)).natDegree = 1 := by
  have : Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) =
      Polynomial.C (-(1 / 2) : ℝ) * Polynomial.X + Polynomial.C (1 / 2) := by
    simp only [map_neg]; ring
  rw [this]
  exact Polynomial.natDegree_linear (by norm_num)

/-- `P₀ = 1`. Proof: routine. -/
theorem legendre_zero : legendre 0 = 1 := by
  simp [legendre, Polynomial.shiftedLegendre]

/-- The degree of `Pₙ` is `n`. Proof: routine. -/
theorem natDegree_legendre (n : ℕ) : (legendre n).natDegree = n := by
  unfold legendre
  rw [Polynomial.natDegree_comp, natDegree_affine, mul_one,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.natDegree_shiftedLegendre]

/-- `Pₙ(1) = 1`. Proof: routine. -/
theorem eval_one_legendre (n : ℕ) : (legendre n).eval 1 = 1 := by
  have h := Polynomial.coeff_shiftedLegendre n 0
  simp only [legendre, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self, mul_zero]
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, h]
  simp

/-- `Pₙ ≠ 0`. Proof: routine. -/
theorem legendre_ne_zero (n : ℕ) : legendre n ≠ 0 := by
  intro h
  have := eval_one_legendre n
  rw [h] at this
  simp at this

/-- `P₁ = X`. Proof: routine. -/
theorem legendre_one : legendre 1 = (Polynomial.X : Polynomial ℝ) := by
  have h : (Polynomial.shiftedLegendre 1) = 1 - Polynomial.C 2 * Polynomial.X := by
    ext k
    rw [Polynomial.coeff_shiftedLegendre]
    rcases k with _ | _ | k <;> simp [Nat.choose_eq_zero_of_lt, Polynomial.coeff_one, Polynomial.coeff_X]
  simp only [legendre, h]
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp]
  simp only [eq_intCast, Int.cast_ofNat]
  rw [← mul_assoc, ← Polynomial.C_mul]
  norm_num

open Nat in
/-- `C(k, j) C(k + j, k) j!² (k - j)! = (k + j)!`, with `d = k - j` given explicitly. -/
private lemma choose_mul_choose_mul_factorial (k j d : ℕ) (h : k = j + d) :
    k.choose j * (k + j).choose k * (j ! * j ! * d !) = (k + j)! := by
  subst h
  have h1 := Nat.add_choose_mul_factorial_mul_factorial d j
  rw [Nat.add_comm d j] at h1
  have h2 := Nat.add_choose_mul_factorial_mul_factorial (j + d) j
  have h3 : (j + d + j).choose (j + d) = (j + d + j).choose j := Nat.choose_symm_add
  rw [h3, ← h2, ← h1]; ring

open Nat in
/-- Bonnet's recurrence for the coefficient `j = i + 1` of `P̃ₙ`, divided by its sign
`(-1)ʲ` and with the subtraction moved to the left. -/
private lemma shifted_rec_nat (n i : ℕ) :
    (n + 2) * ((n + 2).choose (i + 1) * (n + 2 + (i + 1)).choose (n + 2)) +
      (n + 1) * (n.choose (i + 1) * (n + (i + 1)).choose n) =
    (2 * n + 3) * ((n + 1).choose (i + 1) * (n + 1 + (i + 1)).choose (n + 1) +
      2 * ((n + 1).choose i * (n + 1 + i).choose (n + 1))) := by
  obtain h | rfl | rfl | h : i + 1 ≤ n ∨ i = n ∨ i = n + 1 ∨ n + 2 ≤ i := by omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
    have e2 := choose_mul_choose_mul_factorial (i + 1 + m + 2) (i + 1) (m + 2) (by omega)
    have e0 := choose_mul_choose_mul_factorial (i + 1 + m) (i + 1) m rfl
    have e1 := choose_mul_choose_mul_factorial (i + 1 + m + 1) (i + 1) (m + 1) (by omega)
    have e1' := choose_mul_choose_mul_factorial (i + 1 + m + 1) i (m + 2) (by omega)
    have fi : (i + 1)! = (i + 1) * i ! := Nat.factorial_succ i
    have fm1 : (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
    have fm2 : (m + 2)! = (m + 2) * ((m + 1) * m !) := by rw [← fm1]; exact Nat.factorial_succ _
    have f2 : (i + 1 + m + 2 + (i + 1))! =
        (2 * i + m + 4) * ((2 * i + m + 3) * (2 * i + m + 2)!) := by
      rw [show i + 1 + m + 2 + (i + 1) = 2 * i + m + 2 + 1 + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    have f0 : (i + 1 + m + (i + 1))! = (2 * i + m + 2)! := by
      rw [show i + 1 + m + (i + 1) = 2 * i + m + 2 by omega]
    have f1 : (i + 1 + m + 1 + (i + 1))! = (2 * i + m + 3) * (2 * i + m + 2)! := by
      rw [show i + 1 + m + 1 + (i + 1) = 2 * i + m + 2 + 1 by omega, Nat.factorial_succ]
    have f1' : (i + 1 + m + 1 + i)! = (2 * i + m + 2)! := by
      rw [show i + 1 + m + 1 + i = 2 * i + m + 2 by omega]
    rw [f2, fi, fm2] at e2
    rw [f0, fi] at e0
    rw [f1, fi, fm1] at e1
    rw [f1', fm2] at e1'
    have hD : ((i + 1 : ℚ) * (i + 1) * i ! * i ! * (m + 2) * (m + 1) * m !) ≠ 0 := by positivity
    qify at e2 e0 e1 e1' ⊢
    apply mul_right_cancel₀ hD
    linear_combination ((i + 1 + m : ℚ) + 2) * e2 + ((i + 1 + m : ℚ) + 1) * (m + 2) * (m + 1) * e0
      - (2 * (i + 1 + m : ℚ) + 3) * (m + 2) * e1 - 2 * (2 * (i + 1 + m : ℚ) + 3) * (i + 1) ^ 2 * e1'
  · have e2 := choose_mul_choose_mul_factorial (i + 2) (i + 1) 1 rfl
    have e1 := choose_mul_choose_mul_factorial (i + 1) (i + 1) 0 rfl
    have e1' := choose_mul_choose_mul_factorial (i + 1) i 1 rfl
    have f2 : (i + 2 + (i + 1))! = (2 * i + 3) * ((2 * i + 2) * (2 * i + 1)!) := by
      rw [show i + 2 + (i + 1) = 2 * i + 1 + 1 + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    have f1 : (i + 1 + (i + 1))! = (2 * i + 2) * (2 * i + 1)! := by
      rw [show i + 1 + (i + 1) = 2 * i + 1 + 1 by omega, Nat.factorial_succ]
    have f1' : (i + 1 + i)! = (2 * i + 1)! := by rw [show i + 1 + i = 2 * i + 1 by omega]
    rw [f2, Nat.factorial_succ i] at e2
    rw [f1, Nat.factorial_succ i] at e1
    rw [f1'] at e1'
    rw [Nat.choose_eq_zero_of_lt (by omega : i < i + 1)]
    have hD : ((i + 1 : ℚ) * (i + 1) * i ! * i !) ≠ 0 := by positivity
    simp only [Nat.factorial_zero, Nat.factorial_one, mul_one] at e2 e1 e1'
    qify at e2 e1 e1' ⊢
    apply mul_right_cancel₀ hD
    linear_combination ((i : ℚ) + 2) * e2 - (2 * (i : ℚ) + 3) * e1
      - 2 * (2 * (i : ℚ) + 3) * (i + 1) ^ 2 * e1'
  · have e2 := choose_mul_choose_mul_factorial (n + 2) (n + 1 + 1) 0 rfl
    have e1' := choose_mul_choose_mul_factorial (n + 1) (n + 1) 0 rfl
    have f2 : (n + 2 + (n + 1 + 1))! = (2 * n + 4) * ((2 * n + 3) * (2 * n + 2)!) := by
      rw [show n + 2 + (n + 1 + 1) = 2 * n + 2 + 1 + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    have f1' : (n + 1 + (n + 1))! = (2 * n + 2)! := by
      rw [show n + 1 + (n + 1) = 2 * n + 2 by omega]
    rw [f2, Nat.factorial_succ (n + 1)] at e2
    rw [f1'] at e1'
    rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1)]
    have hD : ((n + 2 : ℚ) * (n + 2) * (n + 1)! * (n + 1)!) ≠ 0 := by positivity
    simp only [Nat.factorial_zero, mul_one] at e2 e1'
    qify at e2 e1' ⊢
    apply mul_right_cancel₀ hD
    linear_combination ((n : ℚ) + 2) * e2 - 2 * (2 * (n : ℚ) + 3) * (n + 2) ^ 2 * e1'
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < i + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < i + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < i + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < i)]
    simp

/-- Bonnet's recurrence for the shifted Legendre polynomials over `ℤ`, in the form
`(n + 2) P̃ₙ₊₂ = (2n + 3) (1 - 2X) P̃ₙ₊₁ - (n + 1) P̃ₙ`. -/
private lemma shiftedLegendre_succ_succ (n : ℕ) :
    C ((n : ℤ) + 2) * shiftedLegendre (n + 2) =
      C (2 * (n : ℤ) + 3) * (shiftedLegendre (n + 1) - C 2 * (X * shiftedLegendre (n + 1))) -
        C ((n : ℤ) + 1) * shiftedLegendre n := by
  ext j
  rcases j with _ | i
  · simp [coeff_shiftedLegendre]
    ring
  · simp only [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_shiftedLegendre]
    have h : ((n : ℤ) + 2) * ((n + 2).choose (i + 1) * (n + 2 + (i + 1)).choose (n + 2) : ℕ) +
        ((n : ℤ) + 1) * (n.choose (i + 1) * (n + (i + 1)).choose n : ℕ) =
        (2 * (n : ℤ) + 3) * ((n + 1).choose (i + 1) * (n + 1 + (i + 1)).choose (n + 1) +
          2 * ((n + 1).choose i * (n + 1 + i).choose (n + 1)) : ℕ) := by
      exact_mod_cast shifted_rec_nat n i
    push_cast at h
    linear_combination (-(-1 : ℤ) ^ i) * h

private lemma legendre_eq (n : ℕ) :
    ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X)) =
      legendre n := rfl

/-- Bonnet's three-term recurrence
`(n + 2) Pₙ₊₂ = (2n + 3) X Pₙ₊₁ - (n + 1) Pₙ`. Proof: routine. -/
theorem legendre_succ_succ (n : ℕ) :
    ((n : ℝ) + 2) • legendre (n + 2) =
      (2 * (n : ℝ) + 3) • (Polynomial.X * legendre (n + 1)) - ((n : ℝ) + 1) • legendre n := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).comp
    (C (1 / 2 : ℝ) * (1 - X))) (shiftedLegendre_succ_succ n)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
    Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp,
    legendre_eq] at h
  simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at h
  have hy : C (2 : ℝ) * (C (1 / 2 : ℝ) * (1 - X)) = 1 - X := by
    rw [← mul_assoc, ← C_mul]; norm_num
  simp only [smul_eq_C_mul]
  linear_combination h - C (2 * (n : ℝ) + 3) * legendre (n + 1) * hy

/-- The derivative form of Bonnet's recurrence,
`(n + 2) P'ₙ₊₂ = (2n + 3) (Pₙ₊₁ + X P'ₙ₊₁) - (n + 1) P'ₙ`. Proof: routine. -/
theorem derivative_legendre_succ_succ (n : ℕ) :
    ((n : ℝ) + 2) • Polynomial.derivative (legendre (n + 2)) =
      (2 * (n : ℝ) + 3) • (legendre (n + 1) +
        Polynomial.X * Polynomial.derivative (legendre (n + 1))) -
        ((n : ℝ) + 1) • Polynomial.derivative (legendre n) := by
  have h := congrArg Polynomial.derivative (legendre_succ_succ n)
  simpa only [derivative_smul, derivative_sub, derivative_mul, derivative_X, one_mul] using h

/-- The leading coefficient of `Pₙ` is `C(2n, n) / 2ⁿ`. Proof: routine. -/
theorem leadingCoeff_legendre (n : ℕ) :
    (legendre n).leadingCoeff = ((2 * n).choose n : ℝ) / 2 ^ n := by
  have haff : C (1 / 2 : ℝ) * (1 - X) = C (-(1 / 2) : ℝ) * X + C (1 / 2) := by
    simp only [map_neg]; ring
  unfold legendre
  rw [leadingCoeff_comp (by rw [natDegree_affine]; exact one_ne_zero),
    leadingCoeff_map_of_injective (RingHom.injective_int _),
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
    natDegree_shiftedLegendre, haff, leadingCoeff_linear (by norm_num), Polynomial.leadingCoeff,
    natDegree_shiftedLegendre, coeff_shiftedLegendre, Nat.choose_self, ← two_mul]
  have h2 : ((-1 : ℝ) ^ n) * (-1 / 2) ^ n = 1 / 2 ^ n := by
    rw [← mul_pow, one_div, ← inv_pow]; norm_num
  simp only [eq_intCast]
  push_cast
  linear_combination ((2 * n).choose n : ℝ) * h2

/-! ### Orthogonality (Rodrigues' formula and integration by parts) -/

/-- The polynomial `wₙ = Xⁿ (1 - X)ⁿ` of Rodrigues' formula: `n! P̃ₙ = wₙ⁽ⁿ⁾`. -/
noncomputable def rodriguesPoly (n : ℕ) : Polynomial ℝ := X ^ n * (1 - X) ^ n

/-- `wₙ ≠ 0`. Proof: routine. -/
theorem rodriguesPoly_ne_zero (n : ℕ) : rodriguesPoly n ≠ 0 := by
  have h1 : (1 - X : Polynomial ℝ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h1)

/-- The derivatives of `wₙ` of order `j < n` vanish at `0` (a root of multiplicity `n`).
Proof: routine (`isRoot_iterate_derivative_of_lt_rootMultiplicity`). -/
theorem eval_zero_iterate_derivative_rodriguesPoly {n j : ℕ} (hj : j < n) :
    (derivative^[j] (rodriguesPoly n)).eval 0 = 0 := by
  have hm : n ≤ (rodriguesPoly n).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff (rodriguesPoly_ne_zero n), map_zero, sub_zero]
    exact dvd_mul_right _ _
  exact isRoot_iterate_derivative_of_lt_rootMultiplicity (lt_of_lt_of_le hj hm)

/-- The derivatives of `wₙ` of order `j < n` vanish at `1` (a root of multiplicity `n`).
Proof: routine (`isRoot_iterate_derivative_of_lt_rootMultiplicity`). -/
theorem eval_one_iterate_derivative_rodriguesPoly {n j : ℕ} (hj : j < n) :
    (derivative^[j] (rodriguesPoly n)).eval 1 = 0 := by
  have hm : n ≤ (rodriguesPoly n).rootMultiplicity 1 := by
    rw [le_rootMultiplicity_iff (rodriguesPoly_ne_zero n), map_one]
    refine dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ⟨-1, by ring⟩ n) _
  exact isRoot_iterate_derivative_of_lt_rootMultiplicity (lt_of_lt_of_le hj hm)

/-- Rodrigues' formula over `ℝ`: `n! P̃ₙ = wₙ⁽ⁿ⁾` (Mathlib's
`factorial_mul_shiftedLegendre_eq`, mapped from `ℤ`). Proof: routine. -/
theorem factorial_mul_shiftedLegendre_real (n : ℕ) :
    (n.factorial : Polynomial ℝ) * (shiftedLegendre n).map (Int.castRingHom ℝ) =
      derivative^[n] (rodriguesPoly n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n)
  rw [← iterate_derivative_map] at h
  simpa [rodriguesPoly] using h

/-- Iterated integration by parts against `wₙ⁽ⁿ⁾` on `[0, 1]`: for `k ≤ n`,
`∫₀¹ wₙ⁽ⁿ⁾ q = (-1)ᵏ ∫₀¹ wₙ⁽ⁿ⁻ᵏ⁾ q⁽ᵏ⁾`; the boundary terms vanish since `wₙ` has roots of
multiplicity `n` at `0` and `1`. Proof: routine (induction on `k`,
`intervalIntegral.integral_mul_deriv_eq_deriv_mul`). -/
theorem integral_iterate_derivative_mul {n k : ℕ} (hk : k ≤ n) (q : Polynomial ℝ) :
    ∫ y in (0 : ℝ)..1, (derivative^[n] (rodriguesPoly n)).eval y * q.eval y =
      (-1) ^ k * ∫ y in (0 : ℝ)..1,
        (derivative^[n - k] (rodriguesPoly n)).eval y * (derivative^[k] q).eval y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega)]
    set u := derivative^[n - (k + 1)] (rodriguesPoly n) with hu
    set v := derivative^[k] q with hv
    have hu' : derivative^[n - k] (rodriguesPoly n) = derivative u := by
      rw [hu, ← Function.iterate_succ_apply' derivative, show (n - (k + 1)).succ = n - k by omega]
    have hv' : derivative^[k + 1] q = derivative v := by
      rw [hv, Function.iterate_succ_apply']
    rw [hu', hv']
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun y => u.eval y) (v := fun y => v.eval y) (u' := fun y => (derivative u).eval y)
      (v' := fun y => (derivative v).eval y) (fun x _ => u.hasDerivAt x)
      (fun x _ => v.hasDerivAt x) ((derivative u).continuous.intervalIntegrable _ _)
      ((derivative v).continuous.intervalIntegrable _ _)
    have h0 : u.eval 0 = 0 := eval_zero_iterate_derivative_rodriguesPoly (by omega)
    have h1 : u.eval 1 = 0 := eval_one_iterate_derivative_rodriguesPoly (by omega)
    simp only [h0, h1, zero_mul, sub_zero, zero_sub] at hparts
    rw [pow_succ, hparts]
    ring

/-- `Pₙ` is orthogonal on `[-1, 1]` to every polynomial of degree `< n`. Proof: routine
(`x = 1 - 2y` turns `Pₙ` into `P̃ₙ = wₙ⁽ⁿ⁾ / n!` on `[0, 1]`; `integral_iterate_derivative_mul`
with `k = n` moves all `n` derivatives onto `q`). -/
theorem integral_legendre_mul_eq_zero (n : ℕ) (q : Polynomial ℝ) (hq : q.natDegree < n) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * q.eval x = 0 := by
  set S := (shiftedLegendre n).map (Int.castRingHom ℝ)
  set q' := q.comp (1 - C 2 * X) with hq'
  have hdeg : q'.natDegree < n := by
    refine lt_of_le_of_lt (natDegree_comp_le.trans ?_) hq
    have : (1 - C 2 * X : Polynomial ℝ).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    simpa using Nat.mul_le_mul_left q.natDegree this
  -- the change of variables `x = -2 y + 1`
  have hcv : ∫ x in (-1 : ℝ)..1, (legendre n).eval x * q.eval x =
      2 * ∫ y in (0 : ℝ)..1, S.eval y * q'.eval y := by
    have h := intervalIntegral.integral_comp_mul_add
      (f := fun x => (legendre n).eval x * q.eval x) (a := (0 : ℝ)) (b := 1)
      (show (-2 : ℝ) ≠ 0 by norm_num) 1
    have hfun : (fun y : ℝ => (legendre n).eval (-2 * y + 1) * q.eval (-2 * y + 1)) =
        fun y => S.eval y * q'.eval y := by
      funext y
      simp only [legendre, S, q', eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]
      congr 2 <;> ring
    rw [hfun, show (-2 : ℝ) * 0 + 1 = 1 by norm_num, show (-2 : ℝ) * 1 + 1 = -1 by norm_num,
      intervalIntegral.integral_symm (-1) 1, smul_eq_mul] at h
    rw [h]
    ring
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hS : ∀ y, S.eval y = (n.factorial : ℝ)⁻¹ * (derivative^[n] (rodriguesPoly n)).eval y := by
    intro y
    rw [← factorial_mul_shiftedLegendre_real, eval_mul, eval_natCast, ← mul_assoc,
      inv_mul_cancel₀ hfac, one_mul]
  simp_rw [hS, mul_assoc] at hcv
  rw [hcv, intervalIntegral.integral_const_mul, integral_iterate_derivative_mul le_rfl q',
    iterate_derivative_eq_zero hdeg]
  simp

/-! ### The roots of `Pₙ` (Rolle on Rodrigues' formula) -/

/-- `wₙ⁽ᵏ⁾` has at least `k` distinct roots in `(0, 1)` for `k ≤ n`.
Proof: routine (induction on `k`; Rolle between consecutive points of `{0} ∪ roots ∪ {1}`, all
roots of `wₙ⁽ᵏ⁾` when `k < n`). -/
theorem exists_roots_iterate_derivative_rodriguesPoly (n : ℕ) :
    ∀ k, k ≤ n → ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i, (derivative^[k] (rodriguesPoly n)).eval (r i) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨r, hr, hrI, hr0⟩ := ih (by omega)
    set p := derivative^[k] (rodriguesPoly n) with hp
    set T : Finset ℝ := insert 0 (insert 1 (Finset.univ.image r)) with hT
    have h1T : (1 : ℝ) ∉ Finset.univ.image r := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => (hrI i).2.ne h
    have h0T : (0 : ℝ) ∉ insert 1 (Finset.univ.image r) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists]
      exact ⟨by norm_num, fun i h => (hrI i).1.ne' h⟩
    have hcard : T.card = k + 2 := by
      rw [hT, Finset.card_insert_of_notMem h0T, Finset.card_insert_of_notMem h1T,
        Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
    set t := T.orderEmbOfFin hcard
    have htT : ∀ i, t i ∈ T := Finset.orderEmbOfFin_mem T hcard
    have htI : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      rcases Finset.mem_insert.mp (htT i) with h | h
      · rw [h]; norm_num
      rcases Finset.mem_insert.mp h with h | h
      · rw [h]; norm_num
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      rw [← hj]
      exact Set.Ioo_subset_Icc_self (hrI j)
    have htroot : ∀ i, p.eval (t i) = 0 := by
      intro i
      rcases Finset.mem_insert.mp (htT i) with h | h
      · rw [h]; exact eval_zero_iterate_derivative_rodriguesPoly (by omega)
      rcases Finset.mem_insert.mp h with h | h
      · rw [h]; exact eval_one_iterate_derivative_rodriguesPoly (by omega)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      rw [← hj]
      exact hr0 j
    have hrolle : ∀ i : Fin (k + 1), ∃ c ∈ Set.Ioo (t i.castSucc) (t i.succ),
        deriv (fun x => p.eval x) c = 0 := fun i =>
      exists_deriv_eq_zero (t.strictMono Fin.castSucc_lt_succ) p.continuous.continuousOn
        (by rw [htroot, htroot])
    choose c hc hc0 using hrolle
    refine ⟨c, ?_, fun i => ?_, fun i => ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      calc c i.castSucc < t i.castSucc.succ := (hc _).2
        _ = t i.succ.castSucc := by rw [Fin.succ_castSucc]
        _ < c i.succ := (hc _).1
    · exact ⟨lt_of_le_of_lt (htI _).1 (hc i).1, lt_of_lt_of_le (hc i).2 (htI _).2⟩
    · rw [Function.iterate_succ_apply', ← Polynomial.deriv]
      exact hc0 i

/-- `Pₙ(1 - 2y) = P̃ₙ(y)`. Proof: routine. -/
theorem eval_legendre_one_sub_two_mul (n : ℕ) (y : ℝ) :
    (legendre n).eval (1 - 2 * y) = ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval y := by
  simp only [legendre, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]
  congr 1
  ring

/-- `Pₙ` has `n` distinct roots in `(-1, 1)`, increasing, and they are all its roots.
Proof: routine (`exists_roots_iterate_derivative_rodriguesPoly` at `k = n`, Rodrigues' formula,
`x = 1 - 2y`; `Pₙ` has at most `n` roots). -/
theorem exists_roots_legendre (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (legendre n).roots.toFinset = Finset.univ.image x := by
  obtain ⟨r, hr, hrI, hr0⟩ := exists_roots_iterate_derivative_rodriguesPoly n n le_rfl
  refine ⟨fun i => 1 - 2 * r (Fin.rev i), fun i j hij => ?_, fun i => ?_, ?_⟩
  · have := hr (Fin.rev_lt_rev.mpr hij)
    dsimp only
    linarith
  · have := hrI (Fin.rev i)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hroot : ∀ i, (legendre n).eval (1 - 2 * r (Fin.rev i)) = 0 := by
    intro i
    rw [eval_legendre_one_sub_two_mul]
    have h := hr0 (Fin.rev i)
    rw [← factorial_mul_shiftedLegendre_real, eval_mul, eval_natCast] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hinj : Function.Injective fun i => 1 - 2 * r (Fin.rev i) := by
    intro i j hij
    have : r (Fin.rev i) = r (Fin.rev j) := by dsimp only at hij; linarith
    exact Fin.rev_injective (hr.injective this)
  have hsub : Finset.univ.image (fun i => 1 - 2 * r (Fin.rev i)) ⊆
      (legendre n).roots.toFinset := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (legendre_ne_zero n)).mpr (hroot i))
  have hcard : (legendre n).roots.toFinset.card ≤
      (Finset.univ.image fun i => 1 - 2 * r (Fin.rev i)).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    calc (legendre n).roots.toFinset.card ≤ (legendre n).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (legendre n).natDegree := Polynomial.card_roots' _
      _ = n := natDegree_legendre n
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- `Pₙ` has exactly `n` distinct roots. Proof: routine (`exists_roots_legendre`). -/
theorem card_roots_toFinset_legendre (n : ℕ) : (legendre n).roots.toFinset.card = n := by
  obtain ⟨x, hx, -, h⟩ := exists_roots_legendre n
  rw [h, Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin]

/-- The roots of `Pₙ` are simple. Proof: routine (`n` distinct roots, at most `n` roots). -/
theorem nodup_roots_legendre (n : ℕ) : (legendre n).roots.Nodup := by
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  refine le_antisymm (Multiset.toFinset_card_le _) ?_
  rw [card_roots_toFinset_legendre]
  calc (legendre n).roots.card ≤ (legendre n).natDegree := Polynomial.card_roots' _
    _ = n := natDegree_legendre n

/-- Every root of `Pₙ` lies in `(-1, 1)`. Proof: routine (`exists_roots_legendre`). -/
theorem mem_Ioo_of_isRoot_legendre {n : ℕ} {x : ℝ} (h : (legendre n).IsRoot x) :
    x ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨y, -, hI, hroots⟩ := exists_roots_legendre n
  have hx : x ∈ (legendre n).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (legendre_ne_zero n)).mpr h)
  rw [hroots] at hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  exact hI i

/-! ### The value at `-1` and the norm -/

/-- `Pₙ(-1) = (-1)ⁿ`. Proof: routine (induction with `legendre_succ_succ`). -/
theorem eval_neg_one_legendre (n : ℕ) : (legendre n).eval (-1) = (-1) ^ n := by
  have key : ∀ n, (legendre n).eval (-1) = (-1) ^ n ∧
      (legendre (n + 1)).eval (-1) = (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [legendre_zero, legendre_one]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := congrArg (Polynomial.eval (-1 : ℝ)) (legendre_succ_succ n)
      simp only [eval_smul, eval_sub, eval_mul, eval_X, smul_eq_mul, ih.1, ih.2] at h
      have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      rw [h]; ring
  exact (key n).1

/-- Bonnet's recurrence integrated against `q` on `[-1, 1]`. Proof: routine. -/
private lemma integral_legendre_succ_succ_mul (m : ℕ) (q : Polynomial ℝ) :
    ((m : ℝ) + 2) * ∫ x in (-1 : ℝ)..1, (legendre (m + 2)).eval x * q.eval x =
      (2 * (m : ℝ) + 3) * (∫ x in (-1 : ℝ)..1, x * (legendre (m + 1)).eval x * q.eval x) -
        ((m : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, (legendre m).eval x * q.eval x := by
  have h := congrArg (fun p : Polynomial ℝ => ∫ x in (-1 : ℝ)..1, (p * q).eval x)
    (legendre_succ_succ m)
  simp only [smul_mul_assoc, sub_mul, eval_sub, eval_smul, eval_mul, eval_X, smul_eq_mul] at h
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  · rw [h]
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The norm of `Pₙ`: `∫₋₁¹ Pₙ² = 2 / (2n + 1)`. Proof: routine (Bonnet's recurrence against
`Pₘ` and `Pₘ₊₂` with orthogonality gives `∫ Pₙ₊₂² = (2n + 3)/(2n + 5) ∫ Pₙ₊₁²`; induction from
`∫ P₁² = 2/3`). -/
theorem integral_legendre_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((legendre n).eval x) ^ 2 = 2 / (2 * n + 1) := by
  have horth : ∀ m, ∫ x in (-1 : ℝ)..1, (legendre (m + 2)).eval x * (legendre m).eval x = 0 :=
    fun m => integral_legendre_mul_eq_zero _ _ (by rw [natDegree_legendre]; omega)
  -- `∫ x Pₘ₊₁ Pₘ`, from the recurrence against `Pₘ`
  have hA : ∀ m : ℕ, (2 * (m : ℝ) + 3) *
      ∫ x in (-1 : ℝ)..1, x * (legendre (m + 1)).eval x * (legendre m).eval x =
      ((m : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (legendre m).eval x := by
    intro m
    have h := integral_legendre_succ_succ_mul m (legendre m)
    rw [horth, mul_zero] at h
    linarith
  -- `∫ x Pₘ₊₁ Pₘ₊₂`, from the recurrence against `Pₘ₊₂`
  have hB : ∀ m : ℕ, ((m : ℝ) + 2) *
      ∫ x in (-1 : ℝ)..1, (legendre (m + 2)).eval x * (legendre (m + 2)).eval x =
      (2 * (m : ℝ) + 3) *
        ∫ x in (-1 : ℝ)..1, x * (legendre (m + 1)).eval x * (legendre (m + 2)).eval x := by
    intro m
    have h := integral_legendre_succ_succ_mul m (legendre (m + 2))
    have h0 : ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (legendre (m + 2)).eval x = 0 := by
      simp_rw [mul_comm ((legendre m).eval _)]; exact horth m
    rw [h0, mul_zero, sub_zero] at h
    exact h
  simp_rw [sq]
  -- the norms of `Pₖ₊₁`, by induction
  have hsucc : ∀ k : ℕ, ∫ x in (-1 : ℝ)..1, (legendre (k + 1)).eval x * (legendre (k + 1)).eval x =
      2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, legendre_one, eval_X]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x ^ 3 / 3)
        (fun x _ => by simpa [sq] using (hasDerivAt_pow 3 x).div_const 3)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    | succ k ih =>
      have ha := hA (k + 1)
      have hb := hB k
      have hsym : ∫ x in (-1 : ℝ)..1, x * (legendre (k + 1 + 1)).eval x *
          (legendre (k + 1)).eval x =
          ∫ x in (-1 : ℝ)..1, x * (legendre (k + 1)).eval x * (legendre (k + 2)).eval x := by
        congr 1; funext x; ring
      rw [hsym, ih] at ha
      push_cast at ha hb ⊢
      have hk : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hk5 : (2 * ((k : ℝ) + 1 + 1) + 1) ≠ 0 := by positivity
      field_simp at ha hb ⊢
      nlinarith [ha, hb]
  rcases n with _ | k
  · simp [legendre_zero]
    norm_num
  · exact hsucc k

end SciLean.Theory.Quad
