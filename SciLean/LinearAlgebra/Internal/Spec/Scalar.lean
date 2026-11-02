module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Internal.Impl.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spec: scalar helpers at `ℝ`

At `R := ℝ`, `req` is `decide` of equality, and `ROps.abs`, `ROps.max` and `ROps.min` are `|·|`,
`max` and `min`. The other areas' `Spec` rewrite their Impl loops with these.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra

open SciLean.Impl.LinearAlgebra

/-- At `ℝ`, `req` is `decide (a = b)`.
Proof: routine. -/
@[simp] theorem req_real (a b : ℝ) : req a b = decide (a = b) := by
  unfold req
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

/-- At `ℝ`, `ROps.abs` is the absolute value.
Proof: definitional. -/
@[simp] theorem abs_real (a : ℝ) : NumLean.ROps.abs a = |a| := rfl

/-- At `ℝ`, `ROps.max` is `max`.
Proof: definitional. -/
@[simp] theorem max_real (a b : ℝ) : NumLean.ROps.max a b = max a b := rfl

/-- At `ℝ`, `ROps.min` is `min`.
Proof: definitional. -/
@[simp] theorem min_real (a b : ℝ) : NumLean.ROps.min a b = min a b := rfl

/-- At `ℝ`, `rcosPi t` is `cos (t π)` (GAP(N17)): `ROps.pow` is `Real.rpow`, and `(-1) ^ t = cos (t
π)`.
Proof: routine (`Real.rpow_def_of_neg`). -/
theorem rcosPi_real (t : ℝ) : rcosPi t = Real.cos (t * Real.pi) := by
  have h : (NumLean.ROps.pow (-1 : ℝ) t : ℝ) = Real.cos (t * Real.pi) := by
    change (-1 : ℝ) ^ t = _
    rw [Real.rpow_def_of_neg (by norm_num)]
    simp
  unfold rcosPi
  simp only [h, le_refl, ite_true]

end SciLean.Spec.LinearAlgebra
