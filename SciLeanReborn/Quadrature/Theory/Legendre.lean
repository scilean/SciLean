module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Legendre polynomials

The Legendre polynomial `Pₙ` over `ℝ` in the standard normalization `Pₙ(1) = 1`, defined from
Mathlib's shifted Legendre polynomial by `Pₙ(x) = P̃ₙ((1 - x)/2)`. Mathlib only: no NumLean, no
`Impl`.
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

end SciLeanReborn.Theory.Quad
