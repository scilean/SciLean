/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

/-- At `ℝ` nothing is `NaN`. -/
@[simp] theorem isNaN_real (a : ℝ) : NumLean.ROps.isNaN a = false := rfl

/-- At `ℝ` everything is finite. -/
@[simp] theorem isFinite_real (a : ℝ) : NumLean.ROps.isFinite a = true := rfl

/-- At `ℝ`, `reqStrict` is `decide (a = b)`. -/
@[simp] theorem reqStrict_real (a b : ℝ) : reqStrict a b = decide (a = b) := by
  unfold reqStrict
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr le_antisymm_iff.symm

/-- At `ℝ`, `isTiny x scale` is `decide (x = 0)`: `machinePrec = 0`.
Proof: routine. -/
@[simp] theorem isTiny_real (x scale : ℝ) : isTiny x scale = decide (x = 0) := by
  have h0 : (machineEps : ℝ) = 0 := rfl
  have ha : NumLean.ROps.abs x = |x| := rfl
  unfold isTiny
  rw [h0, zero_mul, ha]
  by_cases hx : x = 0 <;> simp [hx]

/-- At `ℝ`, `machinePrec` is `0`. Proof: definitional. -/
@[simp] theorem machineEps_real : (machineEps : ℝ) = 0 := rfl

/-- At `ℝ`, `ROps.abs` is the absolute value.
Proof: definitional. -/
@[simp] theorem abs_real (a : ℝ) : NumLean.ROps.abs a = |a| := rfl

/-- At `ℝ`, `ROps.max` is `max`.
Proof: definitional. -/
@[simp] theorem max_real (a b : ℝ) : NumLean.ROps.max a b = max a b := rfl

/-- At `ℝ`, `ROps.min` is `min`.
Proof: definitional. -/
@[simp] theorem min_real (a b : ℝ) : NumLean.ROps.min a b = min a b := rfl

end SciLean.Spec.LinearAlgebra
