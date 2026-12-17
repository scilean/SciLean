/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Line search: the Armijo condition

Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Optim

/-- The Armijo (sufficient decrease) condition for `φ α = f (x + α d)`: `φα ≤ φ0 + c₁ α dφ0`, where
`φ0 = φ 0` and `dφ0 = φ' 0`.
Proof: routine. -/
def Armijo (c₁ φ0 dφ0 α φα : ℝ) : Prop := φα ≤ φ0 + c₁ * α * dφ0

/-- Armijo acceptance implies decrease along a descent direction. This is why the Impl's extra
acceptance test `φα ≤ φ0` changes nothing for parameters in range.
Proof: routine. -/
theorem armijo_le {c₁ φ0 dφ0 α φα : ℝ} (hc : 0 ≤ c₁) (hα : 0 ≤ α) (hd : dφ0 ≤ 0)
    (h : Armijo c₁ φ0 dφ0 α φα) : φα ≤ φ0 := by
  have : c₁ * α * dφ0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hα) hd
  unfold Armijo at h
  linarith

/-- With `0 < c₁`, `0 < α` and `dφ0 < 0`, Armijo acceptance gives a strict decrease.
Proof: routine. -/
theorem armijo_lt {c₁ φ0 dφ0 α φα : ℝ} (hc : 0 < c₁) (hα : 0 < α) (hd : dφ0 < 0)
    (h : Armijo c₁ φ0 dφ0 α φα) : φα < φ0 := by
  have : c₁ * α * dφ0 < 0 := mul_neg_of_pos_of_neg (mul_pos hc hα) hd
  unfold Armijo at h
  linarith

end SciLean.Theory.Optim
