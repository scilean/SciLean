/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SciLean.RootFinding.Internal.Theory.Newton

/-!
# Newton's method for minimization

The Newton step for minimizing `f` is the Newton system step for `g = ∇f` with Jacobian
`H = ∇²f`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Optim

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Newton step for minimization: `x - H⁻¹ g`, for the gradient `g` and Hessian `H` (junk if
`H x` is singular).
Proof: routine. -/
noncomputable def newtonMinStep (g : (ι → ℝ) → ι → ℝ) (H : (ι → ℝ) → Matrix ι ι ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  x - (H x)⁻¹ *ᵥ g x

/-- The Newton step for minimization is the Newton system step for `g` with Jacobian `H`.
Proof: routine. -/
theorem newtonMinStep_eq_newtonSystemStep (g : (ι → ℝ) → ι → ℝ)
    (H : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    newtonMinStep g H x = Theory.Roots.newtonSystemStep g H x := rfl

/-- `y` solves `H x *ᵥ (y - x) = -g x` iff it is the Newton step for minimization.
Proof: routine. -/
theorem eq_newtonMinStep_iff (g : (ι → ℝ) → ι → ℝ) (H : (ι → ℝ) → Matrix ι ι ℝ)
    (x y : ι → ℝ) (h : IsUnit (H x)) :
    H x *ᵥ (y - x) = -g x ↔ y = newtonMinStep g H x :=
  Theory.Roots.eq_newtonSystemStep_iff g H x y h

end SciLean.Theory.Optim
