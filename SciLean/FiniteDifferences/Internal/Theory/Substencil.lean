/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.Reconstruction
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Theory: the substencil weights

The moment matrix behind `substencilWeights` (`Internal/Theory/Reconstruction.lean`) is
invertible, so the weights are the unique solution of the moment equations, and the
reconstruction from `r` cell averages is exact on polynomials of degree `< r`.

* `momentMatrix`: the matrix `M_{qj} = ((j - l + 1)^{q+1} - (j - l)^{q+1}) / (q + 1)`, the
  average of `t^q` over the cell `[j - l, j - l + 1]`; `substencilWeights_eq_inv_mulVec`.
* `momentPrimitive`: the polynomial `∑ y_q X^{q+1} / (q + 1)`, whose increments over the cells
  are the entries of `y ᵥ* M` (`eval_momentPrimitive_succ_sub`).
* `eq_zero_of_vecMul_momentMatrix`, `isUnit_det_momentMatrix`: if `y ᵥ* M = 0`, the primitive
  takes one value at the `r + 1` points `-l, …, r - l`, so it is constant and `y = 0`.
* `momentMatrix_mulVec_substencilWeights`, `substencilWeights_eq_of_moments`: the weights solve
  the moment equations, and every solution is the weights.
* `integral_eval_cell`, `cellAverage_eq_integral_comp`: the average of a polynomial over a cell
  of width `h`, after the substitution `y = a + h t`, is a combination of the moments.
* `substencilWeights_exact`: exactness on the cell averages of polynomials of degree `< r`.
* `substencilWeights_two_zero`, …, `substencilWeights_five_two`: the coefficient tables `c_{rj}`
  (through the uniqueness lemma, by `Fin` sums and `norm_num`).
* `substencilValue_eq`, `substencilValue3_eq`: the WENO5 and WENO3 substencil values are the
  reconstructions with these weights; `substencilWeights_linear_combination`: the 5-cell weights
  are the linear weights `d` times the 3-cell ones.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Matrix Polynomial

/-- The moment matrix of the stencil of `r` cells with `l` cells to the left of the cell (unit
spacing, cell `j` is `[j - l, j - l + 1]`): the entry `(q, j)` is the average
`((j - l + 1)^{q+1} - (j - l)^{q+1}) / (q + 1)` of `t^q` over the cell `j`. -/
noncomputable def momentMatrix (r l : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun (q j : Fin r) =>
    (((j : ℕ) - (l : ℝ) + 1) ^ ((q : ℕ) + 1) - ((j : ℕ) - (l : ℝ)) ^ ((q : ℕ) + 1)) /
      ((q : ℕ) + 1)

theorem substencilWeights_eq_inv_mulVec (r l : ℕ) :
    substencilWeights r l = (momentMatrix r l)⁻¹ *ᵥ 1 :=
  rfl

/-- The primitive `∑ y_q X^{q+1} / (q + 1)` of `∑ y_q X^q`. -/
noncomputable def momentPrimitive {r : ℕ} (y : Fin r → ℝ) : ℝ[X] :=
  ∑ q : Fin r, monomial ((q : ℕ) + 1) (y q / ((q : ℕ) + 1))

/-- The increment of the primitive over the cell `j` is the entry `j` of `y ᵥ* M`. -/
theorem eval_momentPrimitive_succ_sub {r : ℕ} (y : Fin r → ℝ) (l : ℕ) (j : Fin r) :
    (momentPrimitive y).eval ((j : ℕ) - (l : ℝ) + 1) -
        (momentPrimitive y).eval ((j : ℕ) - (l : ℝ)) =
      (y ᵥ* momentMatrix r l) j := by
  simp only [momentPrimitive, eval_finsetSum, eval_monomial, vecMul, dotProduct, momentMatrix,
    of_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- If `y ᵥ* M = 0`, the primitive takes the same value at the points `k - l`, `k ≤ r`. -/
theorem eval_momentPrimitive_eq {r l : ℕ} {y : Fin r → ℝ} (hy : y ᵥ* momentMatrix r l = 0) :
    ∀ k ≤ r, (momentPrimitive y).eval ((k : ℝ) - l) = (momentPrimitive y).eval (-(l : ℝ))
  | 0, _ => by simp
  | k + 1, hk => by
    have h := eval_momentPrimitive_succ_sub y l ⟨k, by omega⟩
    rw [hy, Pi.zero_apply, sub_eq_zero] at h
    push_cast
    rw [show (k : ℝ) + 1 - l = k - l + 1 by ring]
    exact h.trans (eval_momentPrimitive_eq hy k (by omega))

theorem coeff_momentPrimitive {r : ℕ} (y : Fin r → ℝ) (q : Fin r) :
    (momentPrimitive y).coeff ((q : ℕ) + 1) = y q / ((q : ℕ) + 1) := by
  rw [momentPrimitive, finsetSum_coeff, Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    intro h
    exact absurd (Fin.ext (by omega)) hb
  · simp

theorem natDegree_momentPrimitive_le {r : ℕ} (y : Fin r → ℝ) :
    (momentPrimitive y).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun q _ =>
    (natDegree_monomial_le _).trans (by have := q.2; omega)

/-- The rows of the moment matrix are linearly independent: `y ᵥ* M = 0` forces `y = 0`. -/
theorem eq_zero_of_vecMul_momentMatrix {r l : ℕ} {y : Fin r → ℝ}
    (hy : y ᵥ* momentMatrix r l = 0) : y = 0 := by
  set P := momentPrimitive y
  have hQ : P - C (P.eval (-(l : ℝ))) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun k : Fin (r + 1) => ((k : ℕ) : ℝ) - l) (fun a b hab => ?_) (fun k => ?_) ?_
    · simpa [Fin.ext_iff] using hab
    · simp [P, eval_momentPrimitive_eq hy k (by omega)]
    · rw [natDegree_sub_C, Fintype.card_fin]
      exact Nat.lt_succ_of_le (natDegree_momentPrimitive_le y)
  funext q
  have h := congrArg (fun p => p.coeff ((q : ℕ) + 1)) hQ
  simp only [coeff_sub, coeff_C_succ, sub_zero, coeff_zero, P, coeff_momentPrimitive] at h
  simpa [div_eq_zero_iff, Nat.cast_add_one_ne_zero] using h

theorem det_momentMatrix_ne_zero (r l : ℕ) : (momentMatrix r l).det ≠ 0 := fun h => by
  obtain ⟨y, hy0, hy⟩ := exists_vecMul_eq_zero_iff.2 h
  exact hy0 (eq_zero_of_vecMul_momentMatrix hy)

/-- The moment matrix is invertible, for every `l`. -/
theorem isUnit_det_momentMatrix (r l : ℕ) : IsUnit (momentMatrix r l).det :=
  (det_momentMatrix_ne_zero r l).isUnit

/-- The weights solve the moment equations `M *ᵥ c = 1`. -/
theorem momentMatrix_mulVec_substencilWeights (r l : ℕ) :
    momentMatrix r l *ᵥ substencilWeights r l = 1 := by
  rw [substencilWeights_eq_inv_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_det_momentMatrix r l), one_mulVec]

/-- The weights are the only solution of the moment equations. -/
theorem substencilWeights_eq_of_moments {r l : ℕ} {c : Fin r → ℝ}
    (hc : momentMatrix r l *ᵥ c = 1) : substencilWeights r l = c := by
  rw [substencilWeights_eq_inv_mulVec, ← hc, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_det_momentMatrix r l), one_mulVec]

/-- The integral of a polynomial of degree `< r` over the cell `j` is the combination of the
column `j` of the moment matrix with its coefficients. -/
theorem integral_eval_cell {r : ℕ} (l : ℕ) (P : ℝ[X]) (hP : P.natDegree < r) (j : Fin r) :
    ∫ t in ((j : ℕ) - (l : ℝ))..((j : ℕ) - (l : ℝ) + 1), P.eval t =
      ∑ k : Fin r, P.coeff k * momentMatrix r l k j := by
  have hP' : ∀ t, P.eval t = ∑ k : Fin r, P.coeff k * t ^ (k : ℕ) := fun t => by
    rw [eval_eq_sum_range' hP, Finset.sum_range]
  simp_rw [hP']
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [momentMatrix]

/-- The substitution `y = a + h t`: the cell average of `p` over `[a + s h, a + s h + h]` is the
integral of `p (a + h t)` over `[s, s + 1]`. -/
theorem cellAverage_eq_integral_comp (p : ℝ[X]) (a h : ℝ) (hh : h ≠ 0) (s : ℝ) :
    (1 / h) * ∫ y in (a + s * h)..(a + s * h + h), p.eval y =
      ∫ t in s..(s + 1), (p.comp (C h * X + C a)).eval t := by
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X]
  rw [intervalIntegral.integral_comp_mul_add (fun t => p.eval t) hh a, smul_eq_mul, one_div]
  congr 2 <;> ring

/-- The reconstruction from the `r` cells with `l` cells to the left of the cell `[a, a + h]` is
exact on the cell averages of polynomials of degree `< r`. -/
theorem substencilWeights_exact (r l : ℕ) (p : ℝ[X]) (hp : p.natDegree < r) (a h : ℝ)
    (hh : h ≠ 0) :
    ∑ j : Fin r, substencilWeights r l j *
        ((1 / h) * ∫ y in (a + (((j : ℕ) : ℝ) - l) * h)..(a + (((j : ℕ) : ℝ) - l) * h + h),
          p.eval y) =
      p.eval (a + h) := by
  have hM : ∀ k : Fin r, ∑ j : Fin r, momentMatrix r l k j * substencilWeights r l j = 1 :=
    fun k => congrFun (momentMatrix_mulVec_substencilWeights r l) k
  have hQ : (p.comp (C h * X + C a)).natDegree < r := by
    rw [natDegree_comp, natDegree_linear hh, mul_one]
    exact hp
  have hval : (p.comp (C h * X + C a)).eval 1 = p.eval (a + h) := by
    simp [eval_comp, add_comm]
  simp_rw [cellAverage_eq_integral_comp p a h hh]
  generalize p.comp (C h * X + C a) = Q at hQ hval ⊢
  simp_rw [integral_eval_cell l Q hQ, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ k : Fin r, ∑ j : Fin r,
          substencilWeights r l j * (Q.coeff k * momentMatrix r l k j)
      = ∑ k : Fin r, Q.coeff k * ∑ j : Fin r, momentMatrix r l k j * substencilWeights r l j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = Q.eval 1 := by
        simp only [hM, mul_one]
        rw [eval_eq_sum_range' hQ, Finset.sum_range]
        simp
    _ = p.eval (a + h) := hval

/-! ### The coefficient tables `c_{rj}` -/

/-- The two-cell weights with the cell itself on the left: `(1/2, 1/2)`. -/
theorem substencilWeights_two_zero : substencilWeights 2 0 = ![1 / 2, 1 / 2] := by
  apply substencilWeights_eq_of_moments
  ext i
  fin_cases i <;> simp [momentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The two-cell weights `(-1/2, 3/2)` (the cell and its left neighbour). -/
theorem substencilWeights_two_one : substencilWeights 2 1 = ![-1 / 2, 3 / 2] := by
  apply substencilWeights_eq_of_moments
  ext i
  fin_cases i <;> simp [momentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The three-cell weights `(1/3, 5/6, -1/6)` (the cell and its two right neighbours). -/
theorem substencilWeights_three_zero : substencilWeights 3 0 = ![1 / 3, 5 / 6, -1 / 6] := by
  apply substencilWeights_eq_of_moments
  ext i
  fin_cases i <;> simp [momentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The three-cell weights `(-1/6, 5/6, 1/3)` (one neighbour on each side). -/
theorem substencilWeights_three_one : substencilWeights 3 1 = ![-1 / 6, 5 / 6, 1 / 3] := by
  apply substencilWeights_eq_of_moments
  ext i
  fin_cases i <;> simp [momentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The three-cell weights `(1/3, -7/6, 11/6)` (the cell and its two left neighbours). -/
theorem substencilWeights_three_two : substencilWeights 3 2 = ![1 / 3, -7 / 6, 11 / 6] := by
  apply substencilWeights_eq_of_moments
  ext i
  fin_cases i <;> simp [momentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The five-cell weights `(1/30, -13/60, 47/60, 9/20, -1/20)` (two neighbours on each side). -/
theorem substencilWeights_five_two :
    substencilWeights 5 2 = ![1 / 30, -13 / 60, 47 / 60, 9 / 20, -1 / 20] := by
  apply substencilWeights_eq_of_moments
  ext i
  fin_cases i <;> simp [momentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-! ### The WENO substencil values and the linear weights -/

/-- `substencilValue` is the three-cell reconstruction on the substencil `Sₖ`:
`qₖ = ∑ⱼ c_{3, 2-k, j} v_{j+k}`. -/
theorem substencilValue_eq (v : Fin 5 → ℝ) (k : Fin 3) :
    substencilValue k v =
      ∑ j : Fin 3, substencilWeights 3 (2 - k) j *
        v ⟨j.1 + k.1, by have := j.2; have := k.2; omega⟩ := by
  fin_cases k
  · simp [substencilValue, Fin.sum_univ_succ, substencilWeights_three_two]
    ring
  · simp [substencilValue, Fin.sum_univ_succ, substencilWeights_three_one]
    ring
  · simp [substencilValue, Fin.sum_univ_succ, substencilWeights_three_zero]
    ring

/-- The WENO3 substencil values are the two-cell reconstructions:
`qₖ = ∑ⱼ c_{2, 1-k, j} v_{j+k+1}` (`k = 0`: the cells `(ū_{i-1}, ū_i)`, `k = 1`:
`(ū_i, ū_{i+1})`). -/
theorem substencilValue3_eq (v : Fin 5 → ℝ) (k : Fin 2) :
    substencilValue3 k v =
      ∑ j : Fin 2, substencilWeights 2 (1 - k) j *
        v ⟨j.1 + k.1 + 1, by have := j.2; have := k.2; omega⟩ := by
  fin_cases k
  · simp [substencilValue3, Fin.sum_univ_succ, substencilWeights_two_one]
    ring
  · simp [substencilValue3, Fin.sum_univ_succ, substencilWeights_two_zero]
    ring

/-- The combination of the three 3-cell reconstructions with the linear weights
`d = (1/10, 3/5, 3/10)` is the 5-cell reconstruction. -/
theorem substencilWeights_linear_combination (w : Fin 5 → ℝ) :
    ∑ j : Fin 5, substencilWeights 5 2 j * w j =
      (1 / 10 : ℝ) * ∑ j : Fin 3, substencilWeights 3 2 j *
          w ⟨j.1, by have := j.2; omega⟩ +
      (3 / 5 : ℝ) * ∑ j : Fin 3, substencilWeights 3 1 j *
          w ⟨j.1 + 1, by have := j.2; omega⟩ +
      (3 / 10 : ℝ) * ∑ j : Fin 3, substencilWeights 3 0 j *
          w ⟨j.1 + 2, by have := j.2; omega⟩ := by
  simp [Fin.sum_univ_succ, substencilWeights_five_two, substencilWeights_three_two,
    substencilWeights_three_one, substencilWeights_three_zero]
  ring

end SciLean.Theory.FinDiff
