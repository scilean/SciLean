module

public import SciLeanReborn.LinearAlgebra.Theory.Householder
public import Mathlib.Analysis.Real.Sqrt

/-!
# The Householder vector of one column (LAPACK `dlarfg` convention)

The exact-arithmetic column step of `Impl.LinearAlgebra.QR`, on one column `x : Fin m → ℝ` with
pivot `j`. With `α = x j` and `s = belowSq x j = Σ_{i>j} x i²`:
* if `s = 0` nothing changes: `τ = 0`, `v = (0, …, 0, 1, x_{j+1}, …)` (whose tail is zero) and the
  new diagonal value is `α`;
* otherwise `β = -sign(α) √(α² + s)` (`β = -√…` for `α ≥ 0`), `τ = (β - α) / β`,
  `v i = x i / (α - β)` for `i > j` and `v j = 1`, and the new diagonal value is `β`.

`reflector_house_mulVec`: the reflector `1 - τ v vᵀ` maps `x` to `(x₀, …, x_{j-1}, β, 0, …, 0)`.
`houseTau_orth`: `τ = 0` or `τ vᵀ v = 2`, so the reflector is orthogonal
(`Householder.reflector_orthogonal`). Squares are written as sums or `⬝ᵥ`, never with the norm of
`Fin m → ℝ` (the sup norm). Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.QR

open SciLeanReborn.Theory.LinearAlgebra.Householder Matrix

variable {m : ℕ}

/-- The squared norm of the part of `x` below the pivot `j`: `Σ_{i>j} x i²`.
Proof: not applicable (definition). -/
noncomputable def belowSq (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, if j < i then x i ^ 2 else 0

/-- The new diagonal value `β = -sign(α) √(α² + s)` of the Householder step (`dlarfg`: `-√…` for
`α ≥ 0`, `+√…` for `α < 0`), with `α = x j` and `s = belowSq x j`.
Proof: not applicable (definition). -/
noncomputable def houseBeta (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if x j < 0 then Real.sqrt (x j ^ 2 + belowSq x j) else -Real.sqrt (x j ^ 2 + belowSq x j)

/-- The reflector scalar `τ = (β - α) / β`, and `0` when the column is already zero below the
pivot.
Proof: not applicable (definition). -/
noncomputable def houseTau (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if belowSq x j = 0 then 0 else (houseBeta x j - x j) / houseBeta x j

/-- The Householder vector: `0` above the pivot, `1` at the pivot, and below it `x i / (α - β)`
(`x i` when the column is already zero below the pivot, where it is `0` anyway).
Proof: not applicable (definition). -/
noncomputable def houseVec (x : Fin m → ℝ) (j : Fin m) : Fin m → ℝ := fun i =>
  if i < j then 0 else if i = j then 1
  else if belowSq x j = 0 then x i else x i / (x j - houseBeta x j)

/-- The new value of the column at the pivot: `β`, or `x j` when the column is already zero below
the pivot.
Proof: not applicable (definition). -/
noncomputable def houseDiag (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if belowSq x j = 0 then x j else houseBeta x j

/-- `belowSq` is nonnegative.
Proof: routine (sum of squares). -/
theorem belowSq_nonneg (x : Fin m → ℝ) (j : Fin m) : 0 ≤ belowSq x j :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- `belowSq x j = 0` exactly when `x` is zero below the pivot.
Proof: routine (a sum of nonnegative terms vanishes iff each term does). -/
theorem belowSq_eq_zero_iff (x : Fin m → ℝ) (j : Fin m) :
    belowSq x j = 0 ↔ ∀ i, j < i → x i = 0 := by
  unfold belowSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> positivity)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  by_cases h : j < i <;> simp [h]

/-- `β² = α² + s`.
Proof: routine (`Real.sq_sqrt`, both signs). -/
theorem houseBeta_sq (x : Fin m → ℝ) (j : Fin m) :
    houseBeta x j ^ 2 = x j ^ 2 + belowSq x j := by
  have h : 0 ≤ x j ^ 2 + belowSq x j := add_nonneg (sq_nonneg _) (belowSq_nonneg x j)
  unfold houseBeta
  split_ifs
  · exact Real.sq_sqrt h
  · rw [neg_sq]; exact Real.sq_sqrt h

/-- `β ≠ 0` when the column is not zero below the pivot.
Proof: routine (`β² = α² + s > 0`). -/
theorem houseBeta_ne_zero {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    houseBeta x j ≠ 0 := by
  intro h
  have h1 := houseBeta_sq x j
  have h2 := lt_of_le_of_ne (belowSq_nonneg x j) (Ne.symm hs)
  rw [h] at h1
  nlinarith [sq_nonneg (x j)]

/-- `α - β ≠ 0` when the column is not zero below the pivot: `β` has the sign opposite to `α`.
Proof: routine (`α < 0 → β > 0`; `α ≥ 0 → β < 0`, since `√(α² + s) > 0`). -/
theorem sub_houseBeta_ne_zero {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    x j - houseBeta x j ≠ 0 := by
  have h2 := lt_of_le_of_ne (belowSq_nonneg x j) (Ne.symm hs)
  have hpos : 0 < Real.sqrt (x j ^ 2 + belowSq x j) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (x j)])
  unfold houseBeta
  split_ifs with hα
  · linarith
  · have hα' : 0 ≤ x j := not_lt.mp hα
    linarith

/-- The algebra of one step: with `β² = α² + s`, `β ≠ 0`, `α ≠ β`,
`τ (1 + s / (α - β)²) = 2` and `τ (α + s / (α - β)) = α - β` for `τ = (β - α) / β`.
Proof: routine (`s = β² - α²`, `field_simp`). -/
theorem step_algebra (α β s : ℝ) (hβ : β ≠ 0) (hd : α - β ≠ 0) (h : β ^ 2 = α ^ 2 + s) :
    (β - α) / β * (1 + s / (α - β) ^ 2) = 2 ∧ (β - α) / β * (α + s / (α - β)) = α - β := by
  have hs : s = β ^ 2 - α ^ 2 := by linarith
  subst hs
  have hd' : β - α ≠ 0 := fun h' => hd (by linarith)
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- For `s ≠ 0`: `vᵀ v = 1 + s / (α - β)²`.
Proof: routine (the entries of `v` are `0`, `1`, `x i / (α - β)`). -/
theorem houseVec_dot_self {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    houseVec x j ⬝ᵥ houseVec x j = 1 + belowSq x j / (x j - houseBeta x j) ^ 2 := by
  have key : ∀ i, houseVec x j i * houseVec x j i =
      (if i = j then (1 : ℝ) else 0) + (if j < i then x i ^ 2 else 0) / (x j - houseBeta x j) ^ 2 := by
    intro i
    rcases lt_trichotomy i j with h | h | h
    · simp [houseVec, h, h.ne, not_lt.mpr h.le]
    · subst h; simp [houseVec]
    · simp [houseVec, h, h.ne', not_lt.mpr h.le, hs, div_mul_div_comm, sq]
  unfold dotProduct
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp only [div_eq_mul_inv, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  rfl

/-- For `s ≠ 0`: `vᵀ x = α + s / (α - β)`.
Proof: routine (the entries of `v` are `0`, `1`, `x i / (α - β)`). -/
theorem houseVec_dot {x : Fin m → ℝ} {j : Fin m} (hs : belowSq x j ≠ 0) :
    houseVec x j ⬝ᵥ x = x j + belowSq x j / (x j - houseBeta x j) := by
  have key : ∀ i, houseVec x j i * x i =
      (if i = j then x j else 0) + (if j < i then x i ^ 2 else 0) / (x j - houseBeta x j) := by
    intro i
    rcases lt_trichotomy i j with h | h | h
    · simp [houseVec, h, h.ne, not_lt.mpr h.le]
    · subst h; simp [houseVec]
    · simp [houseVec, h, h.ne', not_lt.mpr h.le, hs, div_mul_eq_mul_div, sq]
  unfold dotProduct
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp only [div_eq_mul_inv, Finset.mem_univ, ite_true, ← Finset.sum_mul]
  rfl

/-- The reflector of the step is orthogonal: `τ = 0` or `τ vᵀ v = 2`, so that
`Householder.reflector_mul_self` and `reflector_orthogonal` apply.
Proof: routine (`τ vᵀ v = (β - α)/β · (1 + s/(α - β)²) = 2` by `step_algebra`; `τ = 0` when
`s = 0`). -/
theorem houseTau_orth (x : Fin m → ℝ) (j : Fin m) :
    houseTau x j = 0 ∨ houseTau x j * (houseVec x j ⬝ᵥ houseVec x j) = 2 := by
  by_cases hs : belowSq x j = 0
  · left; simp [houseTau, hs]
  · right
    rw [houseVec_dot_self hs]
    have := (step_algebra (x j) (houseBeta x j) (belowSq x j) (houseBeta_ne_zero hs)
      (sub_houseBeta_ne_zero hs) (houseBeta_sq x j)).1
    simpa [houseTau, hs] using this

/-- Rows `i < j` are unchanged by a reflector whose vector vanishes above `j`, for every `τ`.
Proof: routine (`reflector_mulVec`, `v i = 0`). -/
theorem reflector_mulVec_apply_of_lt {τ : ℝ} {v y : Fin m → ℝ} {j : Fin m}
    (hv : ∀ i, i < j → v i = 0) {i : Fin m} (hi : i < j) :
    (reflector τ v *ᵥ y) i = y i := by
  rw [reflector_mulVec]
  simp [hv i hi]

/-- Finished columns are untouched: if `v i = 0` for `i < j` and `y i = 0` for `i ≥ j`, then
`reflector τ v *ᵥ y = y`, for every `τ`.
Proof: routine (`v ⬝ᵥ y = 0` termwise, `reflector_mulVec`). -/
theorem reflector_mulVec_of_zero {τ : ℝ} {v y : Fin m → ℝ} {j : Fin m}
    (hv : ∀ i, i < j → v i = 0) (hy : ∀ i, j ≤ i → y i = 0) :
    reflector τ v *ᵥ y = y := by
  have h : v ⬝ᵥ y = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge i j with hi | hi
    · simp [hv i hi]
    · simp [hy i hi]
  rw [reflector_mulVec, h]
  simp

/-- The reflector of the step zeroes the column below the pivot and puts the new diagonal value
at the pivot, leaving the rows above it: `(1 - τ v vᵀ) x` is `x i` for `i < j`, `houseDiag x j`
(`β`, or `x j` for a column that is zero below the pivot) at `j`, and `0` for `i > j`.
Proof: routine (`reflector_mulVec`; `τ vᵀ x = α - β` by `step_algebra` and `houseVec_dot`, so row
`i > j` is `x i - (α - β) · x i / (α - β) = 0` and row `j` is `α - (α - β) = β`). -/
theorem reflector_house_mulVec (x : Fin m → ℝ) (j i : Fin m) :
    (reflector (houseTau x j) (houseVec x j) *ᵥ x) i =
      if i < j then x i else if i = j then houseDiag x j else 0 := by
  by_cases hs : belowSq x j = 0
  · have hτ : houseTau x j = 0 := by simp [houseTau, hs]
    rw [hτ, reflector_zero_tau, Matrix.one_mulVec]
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h; simp [houseDiag, hs]
    · simp [h.ne', not_lt.mpr h.le, (belowSq_eq_zero_iff x j).mp hs i h]
  · have hd := sub_houseBeta_ne_zero hs
    have hτ : houseTau x j * (houseVec x j ⬝ᵥ x) = x j - houseBeta x j := by
      rw [houseVec_dot hs]
      have := (step_algebra (x j) (houseBeta x j) (belowSq x j) (houseBeta_ne_zero hs) hd
        (houseBeta_sq x j)).2
      simpa [houseTau, hs] using this
    rw [reflector_mulVec, hτ]
    rcases lt_trichotomy i j with h | h | h
    · simp [houseVec, h]
    · subst h; simp [houseVec, houseDiag, hs]
    · simp [houseVec, h.ne', not_lt.mpr h.le, hs]
      field_simp
      ring

end SciLeanReborn.Theory.LinearAlgebra.QR
