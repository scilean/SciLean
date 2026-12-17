/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Internal.Theory.Stencils

/-!
# Theory: the equations of the compact schemes

Mathlib-only definitions (no NumLean) of the residual of a compact equation on a function, and its
vanishing on polynomials for the five equations of `SciLean.FiniteDifferences.Compact`.

* `residual`, `closureResidual`: the left side minus the right side of the interior equation
  `α f⁽ᵐ⁾(x - h) + f⁽ᵐ⁾(x) + α f⁽ᵐ⁾(x + h) = (∑ⱼ wⱼ f(x + oⱼ h)) / h ^ m` and of the closure equation
  `f⁽ᵐ⁾(x) + α₀ f⁽ᵐ⁾(x + h) = (∑ⱼ wⱼ f(x + oⱼ h)) / h ^ m`.
* `residual_poly_of_monomials`, `closureResidual_poly_of_monomials`: the residual vanishes on the
  polynomials of degree `< K` as soon as it vanishes on the monomials `y ^ i`, `i < K`.
* `first4_residual_poly`, `first6_residual_poly`, `second4_residual_poly`,
  `first3_closureResidual_poly`, `second3_closureResidual_poly`: the five equations, with the
  coefficients of Lele (1992), are exact on polynomials of degree `≤ 4`, `≤ 6`, `≤ 5`, `≤ 3`, `≤ 3`.
* `stencil_taylor_sum`, `abs_residual_le_of_moments`: the Taylor bound
  `(2 |α| / (K - m)! + ∑ⱼ |wⱼ| |oⱼ|^K / K!) h^(K-m) M` of the residual of an interior equation whose
  weights satisfy the moment equations for `q < K`.
* `first4_residual_bound`, `first6_residual_bound`, `second4_residual_bound`: the three interior
  equations, with the constants `1/30`, `1/378`, `7/600`.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff.Compact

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
  rw [SciLean.Theory.Interp.iteratedDeriv_eval]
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

/-! ### The Taylor bound -/

/-- The `p`-th derivative of the `m`-th derivative is the `(m + p)`-th derivative.
Proof: routine (`iteratedDeriv_eq_iterate`, `Function.iterate_add_apply`). -/
theorem iteratedDeriv_iteratedDeriv (f : ℝ → ℝ) (m p : ℕ) :
    iteratedDeriv p (iteratedDeriv m f) = iteratedDeriv (m + p) f := by
  simp only [iteratedDeriv_eq_iterate]
  rw [add_comm, Function.iterate_add]
  rfl

/-- The moment equations of a compact equation: the weights reproduce the left side on the
monomials, `∑ⱼ wⱼ oⱼ ^ q = q.descFactorial m · (α (-1) ^ (q - m) + [q = m] + α)` (the
residual of `y ^ q` at `x = 0`, `h = 1`), so the Taylor polynomials of order `m + L` of the
right side collapse to `hᵐ` times the left side of the Taylor polynomials of order `L` of
`f⁽ᵐ⁾` at `x ± h`.
Proof: medium (exchange of the sums, the moments, `Finset.sum_range_add`: the terms `q < m`
vanish and `(m + p).descFactorial m = (m + p)! / p!`). -/
theorem stencil_taylor_sum (α : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m L : ℕ)
    (hL : 0 < L)
    (hw : ∀ q < m + L, ∑ j, w j * (o j : ℝ) ^ q =
      (q.descFactorial m : ℝ) * (α * (-1) ^ (q - m) + (if q = m then 1 else 0) + α))
    (f : ℝ → ℝ) (x h : ℝ) :
    ∑ j, w j * ∑ q ∈ range (m + L),
        iteratedDeriv q f x * ((o j : ℝ) * h) ^ q / (q.factorial : ℝ) =
      h ^ m * (α * ∑ p ∈ range L, iteratedDeriv (m + p) f x * (-h) ^ p / (p.factorial : ℝ) +
        iteratedDeriv m f x +
        α * ∑ p ∈ range L, iteratedDeriv (m + p) f x * h ^ p / (p.factorial : ℝ)) := by
  have h1 : ∑ j, w j * ∑ q ∈ range (m + L),
        iteratedDeriv q f x * ((o j : ℝ) * h) ^ q / (q.factorial : ℝ) =
      ∑ q ∈ range (m + L), iteratedDeriv q f x * h ^ q / (q.factorial : ℝ) *
        ∑ j, w j * (o j : ℝ) ^ q := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.sum_congr rfl fun q hq => by rw [hw q (Finset.mem_range.mp hq)],
    Finset.sum_range_add, Finset.sum_eq_zero (fun q hq => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hq)]; simp), zero_add]
  have hD : iteratedDeriv m f x = ∑ p ∈ range L,
      iteratedDeriv (m + p) f x * h ^ p / (p.factorial : ℝ) * (if p = 0 then 1 else 0) := by
    rw [Finset.sum_eq_single 0 (fun p _ hp => by simp [hp])
      (fun h0 => absurd (Finset.mem_range.mpr hL) h0)]
    simp
  rw [hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfac : ((m + p).descFactorial m : ℝ) = ((m + p).factorial : ℝ) / (p.factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial (n := m + p) (k := m) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast this
  rw [hfac, Nat.add_sub_cancel_left, neg_pow, pow_add]
  by_cases hp : p = 0
  · subst hp
    simp
    field_simp
  · have : m + p ≠ m := by omega
    simp only [hp, this, ite_false]
    field_simp
    ring

/-- The Taylor bound of the interior equation of a compact scheme whose weights satisfy the
moment equations of `stencil_taylor_sum` for `q < K`: for `m < K`, `f` of class `C ᴷ`, `h > 0`,
`|oⱼ| ≤ r` with `1 ≤ r` and `|f⁽ᴷ⁾ y| ≤ M` on `|y - x| ≤ r h`,
`|residual α o w m f x h| ≤ (2 |α| / (K - m)! + ∑ⱼ |wⱼ| |oⱼ|^K / K!) h^(K-m) M`.
Proof: medium (`f (x + oⱼ h)` to order `K` and `f⁽ᵐ⁾ (x ± h)` to order `K - m` by
`taylorRemainder`, bounded by `abs_taylorRemainder_le`; the Taylor polynomials cancel by
`stencil_taylor_sum`). -/
theorem abs_residual_le_of_moments (α : ℝ) {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m K : ℕ)
    (hmK : m < K)
    (hw : ∀ q < K, ∑ j, w j * (o j : ℝ) ^ q =
      (q.descFactorial m : ℝ) * (α * (-1) ^ (q - m) + (if q = m then 1 else 0) + α))
    (f : ℝ → ℝ) (hf : ContDiff ℝ K f) (x h r M : ℝ) (hh : 0 < h) (hr1 : 1 ≤ r)
    (hr : ∀ j, |(o j : ℝ)| ≤ r)
    (hM : ∀ y, |y - x| ≤ r * h → |iteratedDeriv K f y| ≤ M) :
    |residual α o w m f x h| ≤
      (2 * |α| / ((K - m).factorial : ℝ) +
          ∑ j, |w j| * |(o j : ℝ)| ^ K / (K.factorial : ℝ)) * h ^ (K - m) * M := by
  obtain ⟨L, rfl⟩ : ∃ L, K = m + L := ⟨K - m, by omega⟩
  have hL : 0 < L := by omega
  rw [Nat.add_sub_cancel_left]
  have hDD : ∀ p, iteratedDeriv p (iteratedDeriv m f) = iteratedDeriv (m + p) f :=
    iteratedDeriv_iteratedDeriv f m
  have hDc : ContDiff ℝ L (iteratedDeriv m f) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv' L m (by rw [add_comm]; exact hf)
  have hMD : ∀ t, |t| = h → ∀ y, |y - x| ≤ |t| → |iteratedDeriv L (iteratedDeriv m f) y| ≤ M :=
    fun t ht y hy => by
      rw [hDD]
      exact hM y (hy.trans (by rw [ht]; nlinarith))
  have hRD : ∀ t, |t| = h → |taylorRemainder (iteratedDeriv m f) x t L| ≤
      M * h ^ L / (L.factorial : ℝ) := fun t ht => by
    have := abs_taylorRemainder_le (iteratedDeriv m f) L hL hDc x t M (hMD t ht)
    rwa [ht] at this
  set R : Fin k → ℝ := fun j => taylorRemainder f x ((o j : ℝ) * h) (m + L) with hRdef
  have hRj : ∀ j, |R j| ≤ M * (|(o j : ℝ)| * h) ^ (m + L) / ((m + L).factorial : ℝ) := by
    intro j
    have := abs_taylorRemainder_le f (m + L) (by omega) hf x ((o j : ℝ) * h) M (fun y hy => hM y
      (hy.trans (by rw [abs_mul, abs_of_pos hh]; exact mul_le_mul_of_nonneg_right (hr j) hh.le)))
    rwa [abs_mul, abs_of_pos hh] at this
  have hsplit : ∑ j, w j * f (x + (o j : ℝ) * h) =
      ∑ j, w j * ∑ q ∈ range (m + L),
        iteratedDeriv q f x * ((o j : ℝ) * h) ^ q / (q.factorial : ℝ) + ∑ j, w j * R j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hRdef, taylorRemainder]
    ring
  have hTD : ∀ t, iteratedDeriv m f (x + t) =
      ∑ p ∈ range L, iteratedDeriv (m + p) f x * t ^ p / (p.factorial : ℝ) +
        taylorRemainder (iteratedDeriv m f) x t L := by
    intro t
    simp only [taylorRemainder, hDD]
    ring
  have hhm : (0 : ℝ) < h ^ m := pow_pos hh m
  have hE : residual α o w m f x h =
      α * taylorRemainder (iteratedDeriv m f) x (-h) L +
        α * taylorRemainder (iteratedDeriv m f) x h L - (∑ j, w j * R j) / h ^ m := by
    unfold residual
    rw [hsplit, stencil_taylor_sum α o w m L hL hw f x h, sub_eq_add_neg x h, hTD, hTD]
    field_simp
    ring
  have hS : |(∑ j, w j * R j) / h ^ m| ≤
      (∑ j, |w j| * |(o j : ℝ)| ^ (m + L) / ((m + L).factorial : ℝ)) * h ^ L * M := by
    rw [abs_div, abs_of_pos hhm, div_le_iff₀ hhm]
    calc |∑ j, w j * R j| ≤ ∑ j, |w j| * |R j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp only [abs_mul]
      _ ≤ ∑ j, |w j| * (M * (|(o j : ℝ)| * h) ^ (m + L) / ((m + L).factorial : ℝ)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hRj j) (abs_nonneg _)
      _ = (∑ j, |w j| * |(o j : ℝ)| ^ (m + L) / ((m + L).factorial : ℝ)) * h ^ L * M *
            h ^ m := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, pow_add]
          ring
  have hm := hRD (-h) (by rw [abs_neg, abs_of_pos hh])
  have hp := hRD h (abs_of_pos hh)
  have hLf : (0 : ℝ) < (L.factorial : ℝ) := by positivity
  rw [hE]
  calc |α * taylorRemainder (iteratedDeriv m f) x (-h) L +
          α * taylorRemainder (iteratedDeriv m f) x h L - (∑ j, w j * R j) / h ^ m|
        ≤ |α| * |taylorRemainder (iteratedDeriv m f) x (-h) L| +
          |α| * |taylorRemainder (iteratedDeriv m f) x h L| + |(∑ j, w j * R j) / h ^ m| := by
        rw [← abs_mul, ← abs_mul]
        exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ |α| * (M * h ^ L / (L.factorial : ℝ)) + |α| * (M * h ^ L / (L.factorial : ℝ)) +
          (∑ j, |w j| * |(o j : ℝ)| ^ (m + L) / ((m + L).factorial : ℝ)) * h ^ L * M := by
        gcongr
    _ = _ := by
        field_simp
        ring

/-- The Taylor bound of `first4`: for `f` of class `C⁵`, `h > 0` and `|f⁽⁵⁾| ≤ M` on
`[x - h, x + h]`, `|residual| ≤ h⁴ M / 30` (`K = 5`, `r = 1`:
`2 · (1/4) / 4! + 2 · (3/4) / 5! = 1/30`).
Proof: routine (`abs_residual_le_of_moments`; the five moments by `norm_num`). -/
theorem first4_residual_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f) (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 5 f y| ≤ M) :
    |residual (1 / 4) (k := 2) ![-1, 1] ![-3 / 4, 3 / 4] 1 f x h| ≤ 1 / 30 * h ^ 4 * M := by
  have := abs_residual_le_of_moments (1 / 4) (k := 2) ![-1, 1] ![-3 / 4, 3 / 4] 1 5
    (by norm_num) (fun q hq => by
      interval_cases q <;> norm_num [Fin.sum_univ_two, Nat.descFactorial])
    f hf x h 1 M hh le_rfl (fun j => by fin_cases j <;> norm_num)
    (fun y hy => hM y (by simpa using hy))
  norm_num [Fin.sum_univ_two, Nat.factorial] at this
  linarith

/-- The Taylor bound of `first6`: for `f` of class `C⁷`, `h > 0` and `|f⁽⁷⁾| ≤ M` on
`[x - 2h, x + 2h]`, `|residual| ≤ h⁶ M / 378` (`K = 7`, `r = 2`:
`2 · (1/3) / 6! + (2 · (1/36) · 2⁷ + 2 · (7/9)) / 7! = 1/378`).
Proof: routine. -/
theorem first6_residual_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 7 f) (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 7 f y| ≤ M) :
    |residual (1 / 3) (k := 4) ![-2, -1, 1, 2] ![-1 / 36, -7 / 9, 7 / 9, 1 / 36] 1 f x h| ≤
      1 / 378 * h ^ 6 * M := by
  have := abs_residual_le_of_moments (1 / 3) (k := 4) ![-2, -1, 1, 2]
    ![-1 / 36, -7 / 9, 7 / 9, 1 / 36] 1 7
    (by norm_num) (fun q hq => by
      interval_cases q <;> norm_num [Fin.sum_univ_four, Nat.descFactorial])
    f hf x h 2 M hh (by norm_num) (fun j => by fin_cases j <;> norm_num) hM
  norm_num [Fin.sum_univ_four, Nat.factorial] at this
  linarith

/-- The Taylor bound of `second4`: for `f` of class `C⁶`, `h > 0` and `|f⁽⁶⁾| ≤ M` on
`[x - h, x + h]`, `|residual| ≤ 7 h⁴ M / 600` (`K = 6`, `r = 1`:
`2 · (1/10) / 4! + 2 · (6/5) / 6! = 7/600`).
Proof: routine. -/
theorem second4_residual_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f) (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 6 f y| ≤ M) :
    |residual (1 / 10) (k := 3) ![-1, 0, 1] ![6 / 5, -12 / 5, 6 / 5] 2 f x h| ≤
      7 / 600 * h ^ 4 * M := by
  have := abs_residual_le_of_moments (1 / 10) (k := 3) ![-1, 0, 1] ![6 / 5, -12 / 5, 6 / 5] 2 6
    (by norm_num) (fun q hq => by
      interval_cases q <;> norm_num [Fin.sum_univ_three, Nat.descFactorial])
    f hf x h 1 M hh le_rfl (fun j => by fin_cases j <;> norm_num)
    (fun y hy => hM y (by simpa using hy))
  norm_num [Fin.sum_univ_three, Nat.factorial] at this
  linarith

end SciLean.Theory.FinDiff.Compact
