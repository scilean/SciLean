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

/-!
# Legendre polynomials

The Legendre polynomial `Pₙ` over `ℝ` in the standard normalization `Pₙ(1) = 1`, defined from
Mathlib's shifted Legendre polynomial by `Pₙ(x) = P̃ₙ((1 - x)/2)`, with Bonnet's three-term
recurrence (`legendre_succ_succ`, proved coefficient by coefficient for `P̃ₙ`), its derivative form,
the leading coefficient, and orthogonality to lower degrees (`integral_legendre_mul_eq_zero`, from
Rodrigues' formula and iterated integration by parts). Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Quad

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

end SciLeanReborn.Theory.Quad
