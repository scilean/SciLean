/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Theory.Lagrange

/-!
# Interpolation: piecewise linear error

On one piece `[a, b]`, the linear interpolant `f a + ((x − a)/(b − a)) • (f b − f a)` of a `C²`
function with values in a normed space is the two-node `lagrangeVec`, so
`norm_sub_lagrangeVec_le` with `n = 2` and `(x − a)(b − x) ≤ (b − a)²/4` give the error bound
`M (b − a)² / 8`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Interp

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-node Lagrange interpolant is the linear interpolant.
Proof: routine (the two basis polynomials evaluate to `(b − t)/(b − a)` and `(t − a)/(b − a)`). -/
theorem lagrangeVec_two {a b : ℝ} (hab : a ≠ b) (y : Fin 2 → E) (t : ℝ) :
    lagrangeVec ![a, b] y t = y 0 + ((t - a) / (b - a)) • (y 1 - y 0) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [lagrangeVec, Fin.sum_univ_two, Lagrange.basis, e0, e1, Finset.prod_singleton,
    Lagrange.basisDivisor, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have c0 : (a - b)⁻¹ * (t - b) = 1 - (t - a) / (b - a) := by
    field_simp
    ring
  have c1 : (b - a)⁻¹ * (t - a) = (t - a) / (b - a) := inv_mul_eq_div _ _
  rw [c0, c1]
  module

/-- Error of piecewise linear interpolation on one piece: for `f` that is `C²` on `[a, b]` with
`‖f''‖ ≤ M` on `(a, b)` and `x ∈ [a, b]`,
`‖f x − (f a + ((x − a)/(b − a)) • (f b − f a))‖ ≤ M (b − a)² / 8`.
Proof: routine (`norm_sub_lagrangeVec_le` with the nodes `a`, `b`, and `|(x − a)(x − b)| ≤ (b −
a)²/4`). -/
theorem norm_sub_linear_le {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ 2 f (Icc a b))
    {M : ℝ} (hM : ∀ t ∈ Ioo a b, ‖iteratedDeriv 2 f t‖ ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖f x - (f a + ((x - a) / (b - a)) • (f b - f a))‖ ≤ M * (b - a) ^ 2 / 8 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have hinj : Function.Injective (![a, b] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have hva : ∀ i, (![a, b] : Fin 2 → ℝ) i ∈ Icc a b := by
    intro i
    fin_cases i <;> simp [hab.le]
  have key := norm_sub_lagrangeVec_le (n := 2) (by norm_num) hab (f := f)
    (by exact_mod_cast hf) hinj hva hx (M := M) (by exact_mod_cast hM)
  rw [lagrangeVec_two hab.ne] at key
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two,
    Nat.factorial_two] at key
  refine key.trans ?_
  have h1 : 0 ≤ x - a := by linarith [hx.1]
  have h2 : 0 ≤ b - x := by linarith [hx.2]
  rw [abs_of_nonpos (by nlinarith : (x - a) * (x - b) ≤ 0)]
  have : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * x - a - b)]
  have h3 : -((x - a) * (x - b)) = (x - a) * (b - x) := by ring
  rw [h3]
  push_cast
  nlinarith

end SciLean.Theory.Interp
