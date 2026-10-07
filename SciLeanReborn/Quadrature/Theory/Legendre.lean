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

/-!
# Legendre polynomials

The Legendre polynomial `Pₙ` over `ℝ` in the standard normalization `Pₙ(1) = 1`, defined from
Mathlib's shifted Legendre polynomial by `Pₙ(x) = P̃ₙ((1 - x)/2)`, with Bonnet's three-term
recurrence (`legendre_succ_succ`, proved coefficient by coefficient for `P̃ₙ`), its derivative form
and the leading coefficient. Mathlib only: no NumLean, no `Impl`.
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

end SciLeanReborn.Theory.Quad
