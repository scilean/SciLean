/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SciLean.FiniteDifferences.Internal.Theory.Stencils

/-!
# Theory: the Dirichlet Laplacian matrix and the second difference

Mathlib-only statements behind `SciLean.FiniteDifferences.OperatorsSpec`.

* `laplacianMatrix`: the 1D Dirichlet second difference `tridiag(1, -2, 1) / h²`.
* `laplacianMatrix_transpose`, `neg_laplacianMatrix_isHermitian`: its symmetry.
* `dirichletExtension`, `neg_laplacianMatrix_quadForm`: the quadratic form of `-laplacianMatrix`
  by summation by parts, `h² x ⬝ᵥ (-L) x = ∑_{t ≤ n} (x̃_{t+1} - x̃_t)²` where `x̃` is `x` extended
  by `0` at both ends.
* `neg_laplacianMatrix_posDef`: `-laplacianMatrix n h` is positive definite for `h ≠ 0`.
* `laplacianEigenvector`, `neg_laplacianMatrix_mulVec_eigenvector`, `laplacianEigenvector_ne_zero`:
  the sine eigenvectors with the eigenvalues `(4 / h²) sin² ((k + 1) π / (2 (n + 1)))`.
* `sum_eq_remainders`, `secondDifference_error_le`: the truncation error `h² M / 12` of the
  second difference from the Taylor remainders of order `4`.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff

open Finset Matrix

/-! ### The matrix -/

/-- The 1D Dirichlet second difference `tridiag(1, -2, 1) / h²` on `n` interior nodes (the ghost
values are `0`).
Proof: none (a definition). -/
noncomputable def laplacianMatrix (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ((if i = j then -2 else 0) + (if (j : ℕ) + 1 = i then 1 else 0) +
      (if (i : ℕ) + 1 = j then 1 else 0)) / h ^ 2

/-- The Laplacian matrix is symmetric.
Proof: routine (the two off-diagonal indicators swap). -/
theorem laplacianMatrix_transpose (n : ℕ) (h : ℝ) : (laplacianMatrix n h)ᵀ =
    laplacianMatrix n h := by
  ext i j
  simp only [Matrix.transpose_apply, laplacianMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    congr 1
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte]
    congr 1
    ring

/-- `-laplacianMatrix n h` is Hermitian.
Proof: routine (`laplacianMatrix_transpose`; over `ℝ` the conjugate transpose is the transpose). -/
theorem neg_laplacianMatrix_isHermitian (n : ℕ) (h : ℝ) : (-laplacianMatrix n h).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
    laplacianMatrix_transpose]

/-! ### The quadratic form -/

/-- `x : Fin n → ℝ` extended by `0` at both ends to `ℕ`: `x̃ t = x (t - 1)` for `1 ≤ t ≤ n`, else
`0`, so that the Dirichlet ghost nodes `-1` and `n` are `x̃ 0` and `x̃ (n + 1)`.
Proof: none (a definition). -/
noncomputable def dirichletExtension {n : ℕ} (x : Fin n → ℝ) (t : ℕ) : ℝ :=
  if ht : 1 ≤ t ∧ t ≤ n then x ⟨t - 1, by omega⟩ else 0

/-- The extension agrees with `x` on the nodes: `x̃ (i + 1) = x i`.
Proof: routine (unfold, the index is in range). -/
theorem dirichletExtension_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    dirichletExtension x ((i : ℕ) + 1) = x i := by
  have h : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ n := ⟨by omega, i.2⟩
  simp [dirichletExtension, h]

/-- The left ghost node is `0`.
Proof: routine (unfold). -/
theorem dirichletExtension_zero {n : ℕ} (x : Fin n → ℝ) : dirichletExtension x 0 = 0 := by
  simp [dirichletExtension]

/-- The extension is `0` beyond the right ghost node.
Proof: routine (unfold, the index is out of range). -/
theorem dirichletExtension_of_lt {n : ℕ} (x : Fin n → ℝ) {t : ℕ} (ht : n < t) :
    dirichletExtension x t = 0 := by
  have h : ¬ (1 ≤ t ∧ t ≤ n) := by omega
  simp [dirichletExtension, h]

/-- One row of `-laplacianMatrix` applied to `x`: `h² ((-L) x)ᵢ = 2 x̃_{i+1} - x̃ᵢ - x̃_{i+2}`.
Proof: routine (the three indicator sums collapse to one term each, `Finset.sum_eq_single`). -/
theorem neg_laplacianMatrix_mulVec (n : ℕ) (h : ℝ) (hh : h ≠ 0) (x : Fin n → ℝ) (i : Fin n) :
    ((-laplacianMatrix n h) *ᵥ x) i * h ^ 2 =
      2 * dirichletExtension x ((i : ℕ) + 1) - dirichletExtension x i -
        dirichletExtension x ((i : ℕ) + 2) := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hB : ∑ j : Fin n, (if (j : ℕ) + 1 = i then x j else 0) = dirichletExtension x i := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · rw [h0, dirichletExtension_zero]
      exact Finset.sum_eq_zero fun j _ => by simp
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      rw [hk]
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin n)]
      · simpa using (dirichletExtension_succ x ⟨k, by omega⟩).symm
      · intro j _ hj
        have : (j : ℕ) ≠ k := fun hjk => hj (Fin.ext hjk)
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ _) hj
  have hC : ∑ j : Fin n, (if (i : ℕ) + 1 = j then x j else 0) =
      dirichletExtension x ((i : ℕ) + 2) := by
    by_cases hi : (i : ℕ) + 1 < n
    · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin n)]
      · simpa using (dirichletExtension_succ x ⟨(i : ℕ) + 1, hi⟩).symm
      · intro j _ hj
        have : (i : ℕ) + 1 ≠ j := fun hjk => hj (Fin.ext hjk.symm)
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    · rw [dirichletExtension_of_lt x (by omega)]
      exact Finset.sum_eq_zero fun j _ => by
        have : (i : ℕ) + 1 ≠ j := by have := j.2; omega
        simp [this]
  have hA : ∑ j : Fin n, (if i = j then x j else 0) = x i := by simp
  have hrow : ((-laplacianMatrix n h) *ᵥ x) i =
      (2 * ∑ j : Fin n, (if i = j then x j else 0) -
        ∑ j : Fin n, (if (j : ℕ) + 1 = i then x j else 0) -
        ∑ j : Fin n, (if (i : ℕ) + 1 = j then x j else 0)) / h ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, laplacianMatrix, Matrix.of_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hrow, hA, hB, hC, dirichletExtension_succ, div_mul_cancel₀ _ hh2]

/-- Summation by parts for a sequence with `e 0 = 0` and `e (n + 1) = 0`:
`∑_{i < n} e (i + 1) (2 e (i + 1) - e i - e (i + 2)) = ∑_{t ≤ n} (e (t + 1) - e t)²`.
Proof: routine (induction on `n` with the defect `e (n + 1)² - e (n + 1) e n + e 0² - e 1 e 0`). -/
theorem sum_by_parts (e : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range (n + 1), (e (t + 1) - e t) ^ 2 =
      ∑ i ∈ range n, e (i + 1) * (2 * e (i + 1) - e i - e (i + 2)) +
        (e (n + 1) ^ 2 - e (n + 1) * e n + e 0 ^ 2 - e 1 * e 0) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n)]
    ring

/-- The quadratic form of the negative Dirichlet Laplacian:
`h² x ⬝ᵥ ((-L) x) = ∑_{t ≤ n} (x̃_{t+1} - x̃_t)²`, with `x̃ = dirichletExtension x`; for `0 < n` it
is `x₀² + ∑_{i + 1 < n} (x_{i+1} - xᵢ)² + x_{n-1}²`.
Proof: routine (`neg_laplacianMatrix_mulVec` and `sum_by_parts`). -/
theorem neg_laplacianMatrix_quadForm (n : ℕ) (h : ℝ) (hh : h ≠ 0) (x : Fin n → ℝ) :
    (x ⬝ᵥ ((-laplacianMatrix n h) *ᵥ x)) * h ^ 2 =
      ∑ t ∈ range (n + 1), (dirichletExtension x (t + 1) - dirichletExtension x t) ^ 2 := by
  have h1 : (x ⬝ᵥ ((-laplacianMatrix n h) *ᵥ x)) * h ^ 2 =
      ∑ i : Fin n, dirichletExtension x ((i : ℕ) + 1) *
        (2 * dirichletExtension x ((i : ℕ) + 1) - dirichletExtension x i -
          dirichletExtension x ((i : ℕ) + 2)) := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, neg_laplacianMatrix_mulVec n h hh x i, dirichletExtension_succ]
  have h2 : ∑ i : Fin n, dirichletExtension x ((i : ℕ) + 1) *
        (2 * dirichletExtension x ((i : ℕ) + 1) - dirichletExtension x i -
          dirichletExtension x ((i : ℕ) + 2)) =
      ∑ i ∈ range n, dirichletExtension x (i + 1) *
        (2 * dirichletExtension x (i + 1) - dirichletExtension x i -
          dirichletExtension x (i + 2)) :=
    Fin.sum_univ_eq_sum_range (fun i => dirichletExtension x (i + 1) *
      (2 * dirichletExtension x (i + 1) - dirichletExtension x i -
        dirichletExtension x (i + 2))) n
  rw [h1, h2, sum_by_parts (dirichletExtension x) n]
  rw [dirichletExtension_zero, dirichletExtension_of_lt x (by omega : n < n + 1)]
  ring

/-- `-laplacianMatrix n h` is positive definite for `h ≠ 0` (for `n = 0` vacuously).
Proof: medium (Hermitian by `laplacianMatrix_transpose`; the quadratic form is a sum of squares
`(x̃_{t+1} - x̃_t)² / h²`, which vanishes only if `x̃` is constant, hence `0` as `x̃ 0 = 0`). -/
theorem neg_laplacianMatrix_posDef (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (-laplacianMatrix n h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨neg_laplacianMatrix_isHermitian n h, fun x hx => ?_⟩
  have hh2 : 0 < h ^ 2 := by positivity
  have hq := neg_laplacianMatrix_quadForm n h hh x
  simp only [star_trivial]
  rw [← mul_pos_iff_of_pos_right hh2, hq]
  by_contra hneg
  have hsum_nonneg : 0 ≤ ∑ t ∈ range (n + 1),
      (dirichletExtension x (t + 1) - dirichletExtension x t) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hzero : ∑ t ∈ range (n + 1),
      (dirichletExtension x (t + 1) - dirichletExtension x t) ^ 2 = 0 :=
    le_antisymm (not_lt.mp hneg) hsum_nonneg
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).mp hzero
  have hconst : ∀ t, t ≤ n + 1 → dirichletExtension x t = 0 := by
    intro t
    induction t with
    | zero => intro _; exact dirichletExtension_zero x
    | succ t ih =>
      intro ht
      have := hall t (Finset.mem_range.mpr (by omega))
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      rw [ih (by omega)] at this
      linarith
  apply hx
  funext i
  have := hconst ((i : ℕ) + 1) (by have := i.2; omega)
  rw [dirichletExtension_succ] at this
  simpa using this

/-! ### The eigenvectors -/

/-- The sine eigenvector `j ↦ sin ((j + 1) (k + 1) π / (n + 1))` of the Dirichlet Laplacian for
the eigenvalue number `k` (`k = 0, …, n - 1`).
Proof: none (a definition). -/
noncomputable def laplacianEigenvector (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun j => Real.sin (((j : ℕ) + 1) * ((k : ℕ) + 1) * Real.pi / ((n : ℝ) + 1))

/-- The extension of the eigenvector is the sine sequence on the grid and the ghost nodes:
`x̃ t = sin (t θ)` for `t ≤ n + 1`, `θ = (k + 1) π / (n + 1)` (the ghost values are
`sin 0 = 0` and `sin ((n + 1) θ) = sin ((k + 1) π) = 0`).
Proof: routine (the three cases `t = 0`, `1 ≤ t ≤ n`, `t = n + 1`). -/
theorem dirichletExtension_laplacianEigenvector (n : ℕ) (k : Fin n) (t : ℕ) (ht : t ≤ n + 1) :
    dirichletExtension (laplacianEigenvector n k) t =
      Real.sin ((t : ℝ) * (((k : ℕ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    simp [dirichletExtension_zero]
  · by_cases htn : t ≤ n
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = t := ⟨⟨t - 1, by omega⟩, by simp; omega⟩
      rw [← hi, dirichletExtension_succ, laplacianEigenvector]
      congr 1
      push_cast
      ring
    · have htn1 : t = n + 1 := by omega
      subst htn1
      rw [dirichletExtension_of_lt _ (by omega)]
      have : ((n + 1 : ℕ) : ℝ) * (((k : ℕ) + 1) * Real.pi / ((n : ℝ) + 1)) =
          (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast
        field_simp
      rw [this, Real.sin_nat_mul_pi]

/-- The eigenvector is nonzero: its entry `0` is `sin θ > 0` since `0 < θ < π`.
Proof: routine (`Real.sin_pos_of_pos_of_lt_pi`). -/
theorem laplacianEigenvector_ne_zero (n : ℕ) (k : Fin n) : laplacianEigenvector n k ≠ 0 := by
  intro h0
  have hn : 0 < n := k.pos
  have hk : ((k : ℕ) : ℝ) + 1 < (n : ℝ) + 1 := by
    have : (k : ℕ) < n := k.2
    exact_mod_cast Nat.succ_lt_succ this
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := congrFun h0 ⟨0, hn⟩
  simp only [laplacianEigenvector, Pi.zero_apply] at h1
  have hpos : 0 < ((0 : ℕ) + 1 : ℝ) * ((k : ℕ) + 1) * Real.pi / ((n : ℝ) + 1) := by
    simp only [Nat.cast_zero, zero_add, one_mul]
    positivity
  have hlt : ((0 : ℕ) + 1 : ℝ) * ((k : ℕ) + 1) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [div_lt_iff₀ hn1]
    nlinarith [Real.pi_pos]
  have := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  simp only [Nat.cast_zero, zero_add, one_mul] at h1 this
  linarith

/-- The sine vectors are eigenvectors of the negative Dirichlet Laplacian, with the eigenvalue
`(4 / h²) sin² ((k + 1) π / (2 (n + 1)))`.
Proof: medium (`h² ((-L) v)ᵢ = 2 ṽ_{i+1} - ṽᵢ - ṽ_{i+2}` with `ṽ_t = sin (t θ)`; then
`sin (φ - θ) + sin (φ + θ) = 2 sin φ cos θ` and `1 - cos θ = 2 sin² (θ / 2)`; for `h = 0` both
sides are `0`). -/
theorem neg_laplacianMatrix_mulVec_eigenvector (n : ℕ) (h : ℝ) (k : Fin n) :
    (-laplacianMatrix n h) *ᵥ laplacianEigenvector n k =
      (4 / h ^ 2 * Real.sin (((k : ℕ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2) •
        laplacianEigenvector n k := by
  by_cases hh : h = 0
  · subst hh
    ext i
    simp [laplacianMatrix, Matrix.mulVec, dotProduct]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  set θ : ℝ := ((k : ℕ) + 1) * Real.pi / ((n : ℝ) + 1) with hθ
  funext i
  have hrow := neg_laplacianMatrix_mulVec n h hh (laplacianEigenvector n k) i
  rw [dirichletExtension_laplacianEigenvector n k _ (by have := i.2; omega),
    dirichletExtension_laplacianEigenvector n k _ (by have := i.2; omega),
    dirichletExtension_laplacianEigenvector n k _ (by have := i.2; omega)] at hrow
  have hv : laplacianEigenvector n k i = Real.sin (((i : ℕ) + 1 : ℝ) * θ) := by
    simp only [laplacianEigenvector, hθ]
    congr 1
    ring
  set φ : ℝ := ((i : ℕ) + 1 : ℝ) * θ with hφ
  have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) * θ = φ := by rw [hφ]; push_cast; ring
  have h0 : ((i : ℕ) : ℝ) * θ = φ - θ := by rw [hφ]; ring
  have h2 : (((i : ℕ) + 2 : ℕ) : ℝ) * θ = φ + θ := by rw [hφ]; push_cast; ring
  rw [h1, h0, h2] at hrow
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have e : θ = 2 * (θ / 2) := by ring
    rw [e, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (θ / 2)
    rw [← e]
    nlinarith [this]
  have harg : θ / 2 = ((k : ℕ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) := by
    rw [hθ]; field_simp
  have key : 2 * Real.sin φ - Real.sin (φ - θ) - Real.sin (φ + θ) =
      4 * Real.sin (θ / 2) ^ 2 * Real.sin φ := by
    rw [Real.sin_sub, Real.sin_add, hcos]
    ring
  rw [key] at hrow
  simp only [Pi.smul_apply, smul_eq_mul, hv, ← harg]
  field_simp
  linarith

/-! ### The truncation error of the second difference -/

/-- The sum of the even Taylor terms: `f (x + h) + f (x - h)` is the sum of the two remainders of
order `n` and `∑_{q < n} f⁽q⁾ x (h^q + (-h)^q) / q!`.
Proof: routine (`taylorRemainder` and `Finset.sum_range_succ`). -/
theorem sum_eq_remainders (f : ℝ → ℝ) (x h : ℝ) (n : ℕ) :
    f (x + h) + f (x - h) =
      taylorRemainder f x h n + taylorRemainder f x (-h) n +
        ∑ q ∈ range n, iteratedDeriv q f x * (h ^ q + (-h) ^ q) / (q.factorial : ℝ) := by
  unfold taylorRemainder
  rw [← sub_eq_add_neg x h]
  have hS : ∑ q ∈ range n, iteratedDeriv q f x * h ^ q / (q.factorial : ℝ) +
      ∑ q ∈ range n, iteratedDeriv q f x * (-h) ^ q / (q.factorial : ℝ) =
        ∑ q ∈ range n, iteratedDeriv q f x * (h ^ q + (-h) ^ q) / (q.factorial : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  linarith

/-- The truncation error of the second difference: for `f` of class `C⁴` and `|f⁗| ≤ M` on
`|y - x| ≤ h`, `|(f (x - h) - 2 f x + f (x + h)) / h² - f'' x| ≤ h² M / 12`.
Proof: medium (the Taylor polynomials of order `4` of `f (x ± h)` add up to `2 f x + f'' x h²`;
each remainder is at most `M h⁴ / 24` by `abs_taylorRemainder_le`). -/
theorem secondDifference_error_le (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (x h M : ℝ) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 4 f y| ≤ M) :
    |(f (x - h) - 2 * f x + f (x + h)) / h ^ 2 - iteratedDeriv 2 f x| ≤ h ^ 2 * M / 12 := by
  have hf' : ContDiff ℝ ((4 : ℕ) : WithTop ℕ∞) f := by exact_mod_cast hf
  have hR1 := abs_taylorRemainder_le f 4 (by norm_num) hf' x h M
    (fun y hy => hM y (by rwa [abs_of_pos hh] at hy))
  have hR2 := abs_taylorRemainder_le f 4 (by norm_num) hf' x (-h) M
    (fun y hy => hM y (by rwa [abs_neg, abs_of_pos hh] at hy))
  rw [abs_neg, abs_of_pos hh] at hR2
  rw [abs_of_pos hh] at hR1
  have hs := sum_eq_remainders f x h 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add,
    iteratedDeriv_zero] at hs
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at hR1 hR2
  have hq : (f (x - h) - 2 * f x + f (x + h)) / h ^ 2 - iteratedDeriv 2 f x =
      (taylorRemainder f x h 4 + taylorRemainder f x (-h) 4) / h ^ 2 := by
    have hne : h ^ 2 ≠ 0 := by positivity
    rw [div_sub' hne, div_eq_div_iff hne hne]
    have : f (x - h) - 2 * f x + f (x + h) - h ^ 2 * iteratedDeriv 2 f x =
        taylorRemainder f x h 4 + taylorRemainder f x (-h) 4 := by
      rw [show f (x - h) - 2 * f x + f (x + h) = (f (x + h) + f (x - h)) - 2 * f x by ring, hs]
      norm_num [Nat.factorial]
      ring
    rw [this]
  rw [hq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2), div_le_iff₀ (by positivity)]
  calc |taylorRemainder f x h 4 + taylorRemainder f x (-h) 4|
      ≤ |taylorRemainder f x h 4| + |taylorRemainder f x (-h) 4| := abs_add_le _ _
    _ ≤ M * h ^ 4 / 24 + M * h ^ 4 / 24 := add_le_add hR1 hR2
    _ = h ^ 2 * M / 12 * h ^ 2 := by ring

end SciLean.Theory.FinDiff
