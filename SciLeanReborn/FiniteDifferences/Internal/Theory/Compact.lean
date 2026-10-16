module

public import SciLeanReborn.FiniteDifferences.Internal.Theory.Stencils

/-!
# Theory: the equations of the compact schemes

Mathlib-only definitions (no NumLean) of the residual of a compact equation on a function, and its
vanishing on polynomials for the five equations of `SciLeanReborn.FiniteDifferences.Compact`.

* `residual`, `closureResidual`: the left side minus the right side of the interior equation
  `α f⁽ᵐ⁾(x - h) + f⁽ᵐ⁾(x) + α f⁽ᵐ⁾(x + h) = (∑ⱼ wⱼ f(x + oⱼ h)) / h ^ m` and of the closure equation
  `f⁽ᵐ⁾(x) + α₀ f⁽ᵐ⁾(x + h) = (∑ⱼ wⱼ f(x + oⱼ h)) / h ^ m`.
* `residual_poly_of_monomials`, `closureResidual_poly_of_monomials`: the residual vanishes on the
  polynomials of degree `< K` as soon as it vanishes on the monomials `y ^ i`, `i < K`.
* `first4_residual_poly`, `first6_residual_poly`, `second4_residual_poly`,
  `first3_closureResidual_poly`, `second3_closureResidual_poly`: the five equations, with the
  coefficients of Lele (1992), are exact on polynomials of degree `≤ 4`, `≤ 6`, `≤ 5`, `≤ 3`, `≤ 3`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.FinDiff.Compact

open Finset

/-- The residual of the interior equation of a compact scheme with the coupling `α` and the
right-hand stencil `(o, w, m)` on the function `f` at `x` with spacing `h`. -/
noncomputable def residual (α : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m : ℕ)
    (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  α * iteratedDeriv m f (x - h) + iteratedDeriv m f x + α * iteratedDeriv m f (x + h) -
    (∑ j, w j * f (x + (o j : ℝ) * h)) / h ^ m

/-- The residual of the closure equation at the end node `x` with the coupling `α₀` and the
one-sided stencil `(o, w, m)`. -/
noncomputable def closureResidual (α₀ : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m : ℕ)
    (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  iteratedDeriv m f x + α₀ * iteratedDeriv m f (x + h) -
    (∑ j, w j * f (x + (o j : ℝ) * h)) / h ^ m

/-- The `m`-th derivative of a polynomial of degree `< K` is the sum over its monomials.
Proof: routine (`iteratedDeriv_eval`, `as_sum_range'`, `iterate_derivative_X_pow_eq_smul`). -/
theorem iteratedDeriv_poly (p : Polynomial ℝ) (K : ℕ) (hp : p.natDegree < K) (m : ℕ) (y : ℝ) :
    iteratedDeriv m (fun y => p.eval y) y =
      ∑ i ∈ range K, p.coeff i * ((i.descFactorial m : ℝ) * y ^ (i - m)) := by
  rw [SciLeanReborn.Theory.Interp.iteratedDeriv_eval]
  conv_lhs => rw [p.as_sum_range' K hp]
  simp only [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.iterate_derivative_C_mul,
    Polynomial.iterate_derivative_X_pow_eq_smul]
  simp
  ring

/-- A polynomial of degree `< K` evaluated, as a sum over its monomials.
Proof: routine (`eval_eq_sum_range'`). -/
theorem eval_poly (p : Polynomial ℝ) (K : ℕ) (hp : p.natDegree < K) (y : ℝ) :
    p.eval y = ∑ i ∈ range K, p.coeff i * y ^ i :=
  Polynomial.eval_eq_sum_range' hp y

/-- The weighted sum of a polynomial of degree `< K` at the stencil points, as a sum over its
monomials.
Proof: routine (`eval_poly`, exchange of the sums). -/
theorem stencil_sum_poly {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (p : Polynomial ℝ) (K : ℕ)
    (hp : p.natDegree < K) (x h : ℝ) :
    ∑ j, w j * p.eval (x + (o j : ℝ) * h) =
      ∑ i ∈ range K, p.coeff i * ∑ j, w j * (x + (o j : ℝ) * h) ^ i := by
  simp only [eval_poly p K hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The residual of a polynomial of degree `< K` is the combination of the residuals of its
monomials.
Proof: routine (`iteratedDeriv_poly`, `stencil_sum_poly`). -/
theorem residual_poly_eq (α : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m : ℕ)
    (p : Polynomial ℝ) (K : ℕ) (hp : p.natDegree < K) (x h : ℝ) :
    residual α o w m (fun y => p.eval y) x h =
      ∑ i ∈ range K, p.coeff i *
        (α * ((i.descFactorial m : ℝ) * (x - h) ^ (i - m)) +
          (i.descFactorial m : ℝ) * x ^ (i - m) +
          α * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m)) -
          (∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m) := by
  unfold residual
  rw [iteratedDeriv_poly p K hp, iteratedDeriv_poly p K hp, iteratedDeriv_poly p K hp,
    stencil_sum_poly o w p K hp]
  have e1 : α * ∑ i ∈ range K, p.coeff i * ((i.descFactorial m : ℝ) * (x - h) ^ (i - m)) =
      ∑ i ∈ range K, p.coeff i * (α * ((i.descFactorial m : ℝ) * (x - h) ^ (i - m))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : α * ∑ i ∈ range K, p.coeff i * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m)) =
      ∑ i ∈ range K, p.coeff i * (α * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : (∑ i ∈ range K, p.coeff i * ∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m =
      ∑ i ∈ range K, p.coeff i * ((∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e3, e4]
  simp only [mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- The residual of the closure equation, likewise. -/
theorem closureResidual_poly_eq (α₀ : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m : ℕ)
    (p : Polynomial ℝ) (K : ℕ) (hp : p.natDegree < K) (x h : ℝ) :
    closureResidual α₀ o w m (fun y => p.eval y) x h =
      ∑ i ∈ range K, p.coeff i *
        ((i.descFactorial m : ℝ) * x ^ (i - m) +
          α₀ * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m)) -
          (∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m) := by
  unfold closureResidual
  rw [iteratedDeriv_poly p K hp, iteratedDeriv_poly p K hp, stencil_sum_poly o w p K hp]
  have e3 : α₀ * ∑ i ∈ range K, p.coeff i * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m)) =
      ∑ i ∈ range K, p.coeff i * (α₀ * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : (∑ i ∈ range K, p.coeff i * ∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m =
      ∑ i ∈ range K, p.coeff i * ((∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3, e4]
  simp only [mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- The residual vanishes on the polynomials of degree `< K` if it vanishes on the monomials
`y ^ i`, `i < K` (stated through the `m`-th derivative `i.descFactorial m * y ^ (i - m)`).
Proof: routine (`residual_poly_eq`). -/
theorem residual_poly_of_monomials (α : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m K : ℕ)
    (x h : ℝ)
    (hmono : ∀ i < K,
      α * ((i.descFactorial m : ℝ) * (x - h) ^ (i - m)) +
          (i.descFactorial m : ℝ) * x ^ (i - m) +
          α * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m)) -
          (∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m = 0)
    (p : Polynomial ℝ) (hp : p.natDegree < K) :
    residual α o w m (fun y => p.eval y) x h = 0 := by
  rw [residual_poly_eq α o w m p K hp]
  exact Finset.sum_eq_zero fun i hi => by rw [hmono i (Finset.mem_range.mp hi), mul_zero]

/-- The closure residual vanishes on the polynomials of degree `< K` if it vanishes on the
monomials `y ^ i`, `i < K`.
Proof: routine (`closureResidual_poly_eq`). -/
theorem closureResidual_poly_of_monomials (α₀ : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ)
    (m K : ℕ) (x h : ℝ)
    (hmono : ∀ i < K,
      (i.descFactorial m : ℝ) * x ^ (i - m) +
          α₀ * ((i.descFactorial m : ℝ) * (x + h) ^ (i - m)) -
          (∑ j, w j * (x + (o j : ℝ) * h) ^ i) / h ^ m = 0)
    (p : Polynomial ℝ) (hp : p.natDegree < K) :
    closureResidual α₀ o w m (fun y => p.eval y) x h = 0 := by
  rw [closureResidual_poly_eq α₀ o w m p K hp]
  exact Finset.sum_eq_zero fun i hi => by rw [hmono i (Finset.mem_range.mp hi), mul_zero]

/-! ### The five equations -/

/-- The interior equation of `first4` (`α = 1/4`, `(-3/4, 3/4)` at `-1, 1`, `m = 1`) is exact on
polynomials of degree `≤ 4`.
Proof: routine (`residual_poly_of_monomials`; the five monomials by `ring`). -/
theorem first4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) (x h : ℝ) (hh : h ≠ 0) :
    residual (1 / 4) (k := 2) ![-1, 1] ![-3 / 4, 3 / 4] 1 (fun y => p.eval y) x h = 0 := by
  refine residual_poly_of_monomials _ _ _ _ 5 x h (fun i hi => ?_) p (by omega)
  interval_cases i <;>
    norm_num [Fin.sum_univ_two, Nat.descFactorial] <;> field_simp <;> ring

/-- The interior equation of `first6` (`α = 1/3`, `(-1/36, -7/9, 7/9, 1/36)` at `-2, -1, 1, 2`,
`m = 1`) is exact on polynomials of degree `≤ 6`.
Proof: routine (seven monomials by `ring`). -/
theorem first6_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 6) (x h : ℝ) (hh : h ≠ 0) :
    residual (1 / 3) (k := 4) ![-2, -1, 1, 2] ![-1 / 36, -7 / 9, 7 / 9, 1 / 36] 1
      (fun y => p.eval y) x h = 0 := by
  refine residual_poly_of_monomials _ _ _ _ 7 x h (fun i hi => ?_) p (by omega)
  interval_cases i <;>
    norm_num [Fin.sum_univ_four, Nat.descFactorial] <;> field_simp <;> ring

/-- The interior equation of `second4` (`α = 1/10`, `(6/5, -12/5, 6/5)` at `-1, 0, 1`, `m = 2`)
is exact on polynomials of degree `≤ 5`.
Proof: routine (six monomials by `ring`). -/
theorem second4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 5) (x h : ℝ) (hh : h ≠ 0) :
    residual (1 / 10) (k := 3) ![-1, 0, 1] ![6 / 5, -12 / 5, 6 / 5] 2 (fun y => p.eval y) x h
      = 0 := by
  refine residual_poly_of_monomials _ _ _ _ 6 x h (fun i hi => ?_) p (by omega)
  interval_cases i <;>
    norm_num [Fin.sum_univ_three, Nat.descFactorial] <;> first | (left; ring1) | (field_simp; ring1)

/-- The closure of the first derivative (`α₀ = 2`, `(-5/2, 2, 1/2, 0)` at `0 … 3`, `m = 1`) is
exact on polynomials of degree `≤ 3`.
Proof: routine (four monomials by `ring`). -/
theorem first3_closureResidual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3) (x h : ℝ)
    (hh : h ≠ 0) :
    closureResidual 2 (k := 4) ![0, 1, 2, 3] ![-5 / 2, 2, 1 / 2, 0] 1 (fun y => p.eval y) x h
      = 0 := by
  refine closureResidual_poly_of_monomials _ _ _ _ 4 x h (fun i hi => ?_) p (by omega)
  interval_cases i <;>
    norm_num [Fin.sum_univ_four, Nat.descFactorial] <;> field_simp <;> ring

/-- The closure of the second derivative (`α₀ = 11`, `(13, -27, 15, -1)` at `0 … 3`, `m = 2`) is
exact on polynomials of degree `≤ 3`.
Proof: routine (four monomials by `ring`). -/
theorem second3_closureResidual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3) (x h : ℝ)
    (hh : h ≠ 0) :
    closureResidual 11 (k := 4) ![0, 1, 2, 3] ![13, -27, 15, -1] 2 (fun y => p.eval y) x h
      = 0 := by
  refine closureResidual_poly_of_monomials _ _ _ _ 4 x h (fun i hi => ?_) p (by omega)
  interval_cases i <;>
    norm_num [Fin.sum_univ_four, Nat.descFactorial] <;> first | (left; ring1) | (field_simp; ring1)

end SciLeanReborn.Theory.FinDiff.Compact
