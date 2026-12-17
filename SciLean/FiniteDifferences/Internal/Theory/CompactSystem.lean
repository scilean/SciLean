/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Theory: the matrices of the compact systems

Mathlib-only definitions (no NumLean) of the left sides of the systems solved by
`Compact.applyPeriodic` and `Compact.applyClosed`, and their unique solvability.

* `cyclicMatrix α n`: `1` on the diagonal and `α` at the columns `(i - 1) mod n` and
  `(i + 1) mod n` (`finRotate`), the entries adding where these meet (`n ≤ 2`).
* `triMatrix lo up`: the tridiagonal matrix with `1` on the diagonal and `lo i`, `up i` at the
  columns `i - 1` and `i + 1` of the row `i` (the format of `LinearAlgebra.solveTridiagonal`).
* `closedMatrix α α₁ α₀ n`: the left side of `applyClosed`, `triMatrix` with the couplings of
  `bands`: `α₀` at `(0, 1)` and `(n - 1, n - 2)`, `α₁` in the rows `1` and `n - 2`, `α` in the
  rows `2 … n - 3`.
* `cyclicMatrix_mulVec`, `triMatrix_mulVec`, `closedMatrix_mulVec_*`: the row formulas.
* `cyclicMatrix_dominant`, `closedMatrix_dominant`: strict row diagonal dominance,
  `∑ j ∈ univ.erase i, ‖A i j‖ < ‖A i i‖`, for `|α| < 1/2` (cyclic, every `n`), and for
  `|α| < 1/2`, `|α₁| < 1/2`, `|α₀| < 1`, `4 ≤ n` (closed).
* `cyclicMatrix_det_ne_zero`, `closedMatrix_det_ne_zero`, `…_mulVec_injective`,
  `…_existsUnique`: the matrices are invertible, so the systems have exactly one solution.

Lele's closures (`α₀ = 2` for the first derivative and `α₀ = 11` for the second) have
`|α₀| ≥ 1`, so they fall outside the dominance theorems; the solvability of those systems is a
separate statement.
-/

@[expose] public section

namespace SciLean.Theory.FinDiff.Compact

open Finset Matrix

/-! ### Sums over the neighbours -/

/-- The sum over the nodes `j` with `j + 1 = i` (the left neighbour): one term, or none for
`i = 0`.
Proof: routine (`Finset.sum_eq_single`). -/
theorem sum_prev {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, (if (j : ℕ) + 1 = i then c else 0) * f j =
      if h : 0 < (i : ℕ) then c * f ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  by_cases h : 0 < (i : ℕ)
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin n)]
    · simp only [show (i : ℕ) - 1 + 1 = i by omega, ↓reduceIte]
    · intro j _ hj
      have : (j : ℕ) + 1 ≠ i := fun e => hj (Fin.ext (by simp only; omega))
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (j : ℕ) + 1 ≠ i := by omega
    simp [this]

/-- The sum over the nodes `j` with `j = i + 1` (the right neighbour): one term, or none for
`i = n - 1`.
Proof: routine. -/
theorem sum_next {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, (if (j : ℕ) = i + 1 then c else 0) * f j =
      if h : (i : ℕ) + 1 < n then c * f ⟨(i : ℕ) + 1, h⟩ else 0 := by
  by_cases h : (i : ℕ) + 1 < n
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      have : (j : ℕ) ≠ i + 1 := fun e => hj (Fin.ext (by simp only; omega))
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (j : ℕ) ≠ i + 1 := by have := j.2; omega
    simp [this]

/-! ### The matrices -/

/-- The left side of the periodic system on `n` nodes: `1` on the diagonal plus `α` at the
columns `(i - 1) mod n` (`(finRotate n).symm i`) and `(i + 1) mod n` (`finRotate n i`) of the row
`i`; for `n ≤ 2` the entries add where the columns meet. -/
noncomputable def cyclicMatrix (α : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if j = i then 1 else 0) + (if j = (finRotate n).symm i then α else 0) +
    (if j = finRotate n i then α else 0)

/-- The tridiagonal matrix with `1` on the diagonal and `lo i`, `up i` at the columns `i - 1`
and `i + 1` of the row `i` (no entry outside the matrix). -/
noncomputable def triMatrix {n : ℕ} (lo up : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if j = i then 1 else 0) + (if (j : ℕ) + 1 = i then lo i else 0) +
    (if (j : ℕ) = i + 1 then up i else 0)

/-- The coupling to the left neighbour in the row `i` of the closed system: `0` in the row `0`,
`α₀` in the row `n - 1`, `α₁` in the rows `1` and `n - 2`, `α` in the others. -/
def closedLower (α α₁ α₀ : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then 0 else if (i : ℕ) = n - 1 then α₀
  else if (i : ℕ) = 1 ∨ (i : ℕ) = n - 2 then α₁ else α

/-- The coupling to the right neighbour in the row `i` of the closed system: `α₀` in the row
`0`, `0` in the row `n - 1`, `α₁` in the rows `1` and `n - 2`, `α` in the others. -/
def closedUpper (α α₁ α₀ : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = n - 1 then 0 else if (i : ℕ) = 0 then α₀
  else if (i : ℕ) = 1 ∨ (i : ℕ) = n - 2 then α₁ else α

/-- The left side of the non-periodic system on `n` nodes (the bands of `Compact.bands c false`):
`1` on the diagonal, `α₀` at `(0, 1)` and `(n - 1, n - 2)`, `α₁` at both neighbours in the rows
`1` and `n - 2`, `α` at both neighbours in the rows `2 … n - 3`. -/
noncomputable def closedMatrix (α α₁ α₀ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  triMatrix (closedLower α α₁ α₀ n) (closedUpper α α₁ α₀ n)

/-! ### Row formulas -/

/-- The row `i` of the periodic system: `α v_{i-1} + vᵢ + α v_{i+1}`, the indices modulo `n`.
Proof: routine (`Finset.sum_ite_eq`). -/
theorem cyclicMatrix_mulVec (α : ℝ) {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (cyclicMatrix α n *ᵥ v) i =
      α * v ((finRotate n).symm i) + v i + α * v (finRotate n i) := by
  simp only [Matrix.mulVec, dotProduct, cyclicMatrix, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The row `i` of a tridiagonal system: `lo i · v_{i-1} + vᵢ + up i · v_{i+1}`, the neighbours
outside the grid being absent.
Proof: routine (`sum_prev`, `sum_next`). -/
theorem triMatrix_mulVec {n : ℕ} (lo up : Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (triMatrix lo up *ᵥ v) i =
      (if h : 0 < (i : ℕ) then lo i * v ⟨(i : ℕ) - 1, by omega⟩ else 0) + v i +
        (if h : (i : ℕ) + 1 < n then up i * v ⟨(i : ℕ) + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, triMatrix, add_mul, Finset.sum_add_distrib]
  rw [sum_prev (lo i) v i, sum_next (up i) v i]
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Row `0` of the closed system: `v₀ + α₀ v₁`.
Proof: routine (`triMatrix_mulVec`). -/
theorem closedMatrix_mulVec_zero (α α₁ α₀ : ℝ) {n : ℕ} (hn : 4 ≤ n) (v : Fin n → ℝ) :
    (closedMatrix α α₁ α₀ n *ᵥ v) ⟨0, by omega⟩ =
      v ⟨0, by omega⟩ + α₀ * v ⟨1, by omega⟩ := by
  unfold closedMatrix
  rw [triMatrix_mulVec]
  have h1 : 1 < n := by omega
  have h2 : ¬ (0 = n - 1) := by omega
  simp [closedUpper, h1, h2]

/-- Row `n - 1` of the closed system: `v_{n-1} + α₀ v_{n-2}`.
Proof: routine. -/
theorem closedMatrix_mulVec_last (α α₁ α₀ : ℝ) {n : ℕ} (hn : 4 ≤ n) (v : Fin n → ℝ) :
    (closedMatrix α α₁ α₀ n *ᵥ v) ⟨n - 1, by omega⟩ =
      v ⟨n - 1, by omega⟩ + α₀ * v ⟨n - 2, by omega⟩ := by
  unfold closedMatrix
  rw [triMatrix_mulVec]
  have h1 : 0 < n - 1 := by omega
  have h2 : ¬ (n - 1 + 1 < n) := by omega
  have h3 : ¬ (n - 1 = 0) := by omega
  simp [closedLower, h1, h2, h3, show n - 1 - 1 = n - 2 by omega]
  ring

/-- Row `1` of the closed system: `α₁ v₀ + v₁ + α₁ v₂`.
Proof: routine. -/
theorem closedMatrix_mulVec_one (α α₁ α₀ : ℝ) {n : ℕ} (hn : 4 ≤ n) (v : Fin n → ℝ) :
    (closedMatrix α α₁ α₀ n *ᵥ v) ⟨1, by omega⟩ =
      α₁ * v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + α₁ * v ⟨2, by omega⟩ := by
  unfold closedMatrix
  rw [triMatrix_mulVec]
  have h2 : 1 + 1 < n := by omega
  have h3 : ¬ (1 = n - 1) := by omega
  simp [closedLower, closedUpper, h2, h3]

/-- Row `n - 2` of the closed system: `α₁ v_{n-3} + v_{n-2} + α₁ v_{n-1}`.
Proof: routine. -/
theorem closedMatrix_mulVec_pen (α α₁ α₀ : ℝ) {n : ℕ} (hn : 4 ≤ n) (v : Fin n → ℝ) :
    (closedMatrix α α₁ α₀ n *ᵥ v) ⟨n - 2, by omega⟩ =
      α₁ * v ⟨n - 3, by omega⟩ + v ⟨n - 2, by omega⟩ + α₁ * v ⟨n - 1, by omega⟩ := by
  unfold closedMatrix
  rw [triMatrix_mulVec]
  have h0 : 0 < n - 2 := by omega
  have h1 : 0 < n := by omega
  have h2 : ¬ (n - 2 = 0) := by omega
  have h3 : ¬ (n - 2 = n - 1) := by omega
  simp [closedLower, closedUpper, h0, h1, h2, h3, show n - 2 - 1 = n - 3 by omega,
    show n - 2 + 1 = n - 1 by omega]

/-- Row `i` of the closed system for `2 ≤ i ≤ n - 3`: `α v_{i-1} + vᵢ + α v_{i+1}`.
Proof: routine. -/
theorem closedMatrix_mulVec_interior (α α₁ α₀ : ℝ) {n : ℕ} (v : Fin n → ℝ) (i : Fin n)
    (hi : 2 ≤ (i : ℕ)) (hi' : (i : ℕ) + 3 ≤ n) :
    (closedMatrix α α₁ α₀ n *ᵥ v) i =
      α * v ⟨(i : ℕ) - 1, by omega⟩ + v i + α * v ⟨(i : ℕ) + 1, by omega⟩ := by
  unfold closedMatrix
  rw [triMatrix_mulVec]
  have h0 : 0 < (i : ℕ) := by omega
  have h1 : (i : ℕ) + 1 < n := by omega
  have h2 : ¬ ((i : ℕ) = 0) := by omega
  have h3 : ¬ ((i : ℕ) = n - 1) := by omega
  have h4 : ¬ ((i : ℕ) = 1) := by omega
  have h5 : ¬ ((i : ℕ) = n - 2) := by omega
  simp [closedLower, closedUpper, h0, h1, h2, h3, h4, h5]

/-! ### Strict diagonal dominance -/

/-- A tridiagonal matrix with `|lo i| + |up i| < 1` in every row is strictly row diagonally
dominant.
Proof: routine (the row sum of the off-diagonal entries is at most `|lo i| + |up i|`, by
`sum_prev` and `sum_next`). -/
theorem triMatrix_dominant {n : ℕ} (lo up : Fin n → ℝ) (hlu : ∀ i, |lo i| + |up i| < 1)
    (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ‖triMatrix lo up i j‖ < ‖triMatrix lo up i i‖ := by
  have hd : triMatrix lo up i i = 1 := by
    simp [triMatrix]
  rw [hd, norm_one]
  have hle : ∀ j ∈ Finset.univ.erase i, ‖triMatrix lo up i j‖ ≤
      (if (j : ℕ) + 1 = i then |lo i| else 0) * 1 +
        (if (j : ℕ) = i + 1 then |up i| else 0) * 1 := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [triMatrix, hji, ↓reduceIte, zero_add, mul_one]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · split_ifs <;> simp
    · split_ifs <;> simp
  refine (Finset.sum_le_sum hle).trans_lt ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
    (fun j _ _ => by positivity)) ?_
  rw [Finset.sum_add_distrib, sum_prev |lo i| (fun _ => 1) i, sum_next |up i| (fun _ => 1) i]
  have h1 : (if h : 0 < (i : ℕ) then |lo i| * 1 else 0) ≤ |lo i| := by
    split_ifs <;> simp
  have h2 : (if h : (i : ℕ) + 1 < n then |up i| * 1 else 0) ≤ |up i| := by
    split_ifs <;> simp
  linarith [hlu i]

/-- The periodic matrix is strictly row diagonally dominant for `|α| < 1/2` and every `n`
(for `n = 1` the diagonal entry is `1 + 2 α`, for `n = 2` the off-diagonal entry is `2 α`).
Proof: routine (the off-diagonal row sum is at most `(2 - c) |α|` and the diagonal entry at least
`1 - c |α|`, where `c ∈ {0, 1, 2}` counts the neighbours that coincide with `i`). -/
theorem cyclicMatrix_dominant {α : ℝ} (hα : |α| < 1 / 2) {n : ℕ} (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ‖cyclicMatrix α n i j‖ < ‖cyclicMatrix α n i i‖ := by
  set a := (finRotate n).symm i with ha
  set b := finRotate n i with hb
  have hle : ∀ j ∈ Finset.univ.erase i, ‖cyclicMatrix α n i j‖ ≤
      (if j = a then |α| else 0) + (if j = b then |α| else 0) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [cyclicMatrix, hji, ↓reduceIte, zero_add]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hsum : ∑ j ∈ Finset.univ.erase i, ((if j = a then |α| else 0) + (if j = b then |α| else 0))
      = (if a ∈ Finset.univ.erase i then |α| else 0) +
        (if b ∈ Finset.univ.erase i then |α| else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hdiag : 1 - ((if i = a then |α| else 0) + (if i = b then |α| else 0)) ≤
      ‖cyclicMatrix α n i i‖ := by
    have e : cyclicMatrix α n i i = 1 + (if i = a then α else 0) + (if i = b then α else 0) := by
      simp [cyclicMatrix, ha, hb]
    rw [e]
    have h1 : ‖(1 : ℝ) + (if i = a then α else 0) + (if i = b then α else 0)‖ ≥
        1 - ‖(if i = a then α else 0)‖ - ‖(if i = b then α else 0)‖ := by
      have := norm_sub_norm_le (1 : ℝ) (-((if i = a then α else 0) + (if i = b then α else 0)))
      have e2 : (1 : ℝ) - -((if i = a then α else 0) + (if i = b then α else 0)) =
          1 + (if i = a then α else 0) + (if i = b then α else 0) := by ring
      rw [e2] at this
      have h3 := norm_add_le (if i = a then α else 0) (if i = b then α else 0)
      rw [norm_neg] at this
      simp only [norm_one] at this
      linarith
    have h2 : ‖(if i = a then α else 0)‖ = (if i = a then |α| else 0) := by
      split_ifs <;> simp
    have h3 : ‖(if i = b then α else 0)‖ = (if i = b then |α| else 0) := by
      split_ifs <;> simp
    linarith
  refine lt_of_le_of_lt ((Finset.sum_le_sum hle).trans_eq hsum) (lt_of_lt_of_le ?_ hdiag)
  have ha' : a ≠ i ↔ ¬ i = a := ne_comm
  have hb' : b ≠ i ↔ ¬ i = b := ne_comm
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ha', hb']
  have h0 := abs_nonneg α
  split_ifs <;> linarith

/-- The closed matrix is strictly row diagonally dominant for `|α| < 1/2`, `|α₁| < 1/2`,
`|α₀| < 1` and `4 ≤ n`.
Proof: routine (`triMatrix_dominant`; row by row `|lo| + |up|` is `|α₀|`, `|α₀|`, `2 |α₁|` or
`2 |α|`). -/
theorem closedMatrix_dominant {α α₁ α₀ : ℝ} (hα : |α| < 1 / 2) (hα₁ : |α₁| < 1 / 2)
    (hα₀ : |α₀| < 1) {n : ℕ} (_hn : 4 ≤ n) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ‖closedMatrix α α₁ α₀ n i j‖ < ‖closedMatrix α α₁ α₀ n i i‖ := by
  refine triMatrix_dominant (closedLower α α₁ α₀ n) (closedUpper α α₁ α₀ n) (fun i => ?_) i
  unfold closedLower closedUpper
  split_ifs <;> simp_all <;> linarith [abs_nonneg α₀, abs_nonneg α, abs_nonneg α₁]

/-! ### Unique solvability -/

/-- The periodic matrix is invertible for `|α| < 1/2`.
Proof: routine (`det_ne_zero_of_sum_row_lt_diag`). -/
theorem cyclicMatrix_det_ne_zero {α : ℝ} (hα : |α| < 1 / 2) (n : ℕ) :
    (cyclicMatrix α n).det ≠ 0 :=
  det_ne_zero_of_sum_row_lt_diag fun i => cyclicMatrix_dominant hα i

/-- The closed matrix is invertible for `|α| < 1/2`, `|α₁| < 1/2`, `|α₀| < 1` and `4 ≤ n`. -/
theorem closedMatrix_det_ne_zero {α α₁ α₀ : ℝ} (hα : |α| < 1 / 2) (hα₁ : |α₁| < 1 / 2)
    (hα₀ : |α₀| < 1) {n : ℕ} (hn : 4 ≤ n) : (closedMatrix α α₁ α₀ n).det ≠ 0 :=
  det_ne_zero_of_sum_row_lt_diag fun i => closedMatrix_dominant hα hα₁ hα₀ hn i

/-- The periodic system has at most one solution for `|α| < 1/2`.
Proof: routine (`mulVec_injective_iff_isUnit`). -/
theorem cyclicMatrix_mulVec_injective {α : ℝ} (hα : |α| < 1 / 2) (n : ℕ) :
    Function.Injective (cyclicMatrix α n).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (cyclicMatrix_det_ne_zero hα n)))

/-- The closed system has at most one solution under the hypotheses of `closedMatrix_dominant`. -/
theorem closedMatrix_mulVec_injective {α α₁ α₀ : ℝ} (hα : |α| < 1 / 2) (hα₁ : |α₁| < 1 / 2)
    (hα₀ : |α₀| < 1) {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (closedMatrix α α₁ α₀ n).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (closedMatrix_det_ne_zero hα hα₁ hα₀ hn)))

/-- The periodic system has exactly one solution for every right side when `|α| < 1/2`.
Proof: routine (`mulVec_surjective_iff_isUnit` and injectivity). -/
theorem cyclicMatrix_existsUnique {α : ℝ} (hα : |α| < 1 / 2) (n : ℕ) (b : Fin n → ℝ) :
    ∃! v, cyclicMatrix α n *ᵥ v = b := by
  have hu : IsUnit (cyclicMatrix α n) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (cyclicMatrix_det_ne_zero hα n))
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu b
  exact ⟨v, hv, fun w hw => cyclicMatrix_mulVec_injective hα n (hw.trans hv.symm)⟩

/-- The closed system has exactly one solution for every right side under the hypotheses of
`closedMatrix_dominant`. -/
theorem closedMatrix_existsUnique {α α₁ α₀ : ℝ} (hα : |α| < 1 / 2) (hα₁ : |α₁| < 1 / 2)
    (hα₀ : |α₀| < 1) {n : ℕ} (hn : 4 ≤ n) (b : Fin n → ℝ) :
    ∃! v, closedMatrix α α₁ α₀ n *ᵥ v = b := by
  have hu : IsUnit (closedMatrix α α₁ α₀ n) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (closedMatrix_det_ne_zero hα hα₁ hα₀ hn))
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu b
  exact ⟨v, hv, fun w hw => closedMatrix_mulVec_injective hα hα₁ hα₀ hn (hw.trans hv.symm)⟩

end SciLean.Theory.FinDiff.Compact
