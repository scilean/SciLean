module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Impl.Scalar

/-!
# Spec: scalar helpers at `ℝ`

At `R := ℝ` the comparison helpers of `LinearAlgebra/Impl/Scalar.lean` are `decide` of Mathlib's
order, `|·|`, `max` and `min`. The other areas' `Spec` rewrite their Impl loops with these.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra

open SciLeanReborn.Impl.LinearAlgebra

/-- At `ℝ`, `rle` is `decide (a ≤ b)`.
Proof: routine. -/
@[simp] theorem rle_real (a b : ℝ) : rle a b = decide (a ≤ b) := rfl

/-- At `ℝ`, `rlt` is `decide (a < b)`.
Proof: routine. -/
@[simp] theorem rlt_real (a b : ℝ) : rlt a b = decide (a < b) := rfl

/-- At `ℝ`, `req` is `decide (a = b)`.
Proof: routine. -/
@[simp] theorem req_real (a b : ℝ) : req a b = decide (a = b) := by
  unfold req
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

/-- At `ℝ`, `rabs` is the absolute value.
Proof: routine. -/
@[simp] theorem rabs_real (a : ℝ) : rabs a = |a| := by
  unfold rabs
  rcases lt_or_ge a 0 with h | h
  · simp [h, abs_of_neg h]
  · simp [not_lt.mpr h, abs_of_nonneg h]

/-- At `ℝ`, `rmax` is `max`.
Proof: routine. -/
@[simp] theorem rmax_real (a b : ℝ) : rmax a b = max a b := by
  unfold rmax
  rcases lt_or_ge a b with h | h
  · simp [h, max_eq_right h.le]
  · simp [not_lt.mpr h, max_eq_left h]

/-- At `ℝ`, `rmin` is `min`.
Proof: routine. -/
@[simp] theorem rmin_real (a b : ℝ) : rmin a b = min a b := by
  unfold rmin
  rcases lt_or_ge b a with h | h
  · simp [h, min_eq_right h.le]
  · simp [not_lt.mpr h, min_eq_left h]

end SciLeanReborn.Spec.LinearAlgebra
