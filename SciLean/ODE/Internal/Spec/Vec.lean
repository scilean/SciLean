/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.ODE.Internal.Impl.Step

/-!
# Spec: in-place vector helpers at `ℝ`

`Axpy.axpy a x y = y + a • x` at `ℝ` (NumLean's `LawfulAxpy`), and the copy instances agree.
-/

@[expose] public section

namespace SciLean.Spec.ODE

open NumLean Tensor

variable {I : Type} {nI : ℕ} [IndexType I nI]

section Instance

variable {R Rs : Type} [RealModelOps R Rs]

/-- The `Axpy` instance of `R^[I]` that generic code finds from `[RealModelOps R Rs]`, as a term:
its `Star R` comes from `RCOps`, not from Mathlib, so `axpy_eq` is stated for it to match the
instance in `Impl` code at `R := ℝ`, which is the same term. -/
abbrev axpyInst : Axpy R (R^[I]) := inferInstance

end Instance

/-- `Axpy.axpy` is `y + a • x`. Proof: routine (`LawfulAxpy.axpy_eq`, `add_comm`). -/
theorem axpy_eq (a : ℝ) (x y : ℝ^[I]) : @Axpy.axpy ℝ (ℝ^[I]) axpyInst a x y = y + a • x :=
  (LawfulAxpy.axpy_eq a x y).trans (add_comm _ _)

section Lawful

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- At a general state `X` with the Mathlib structure and a lawful `Axpy ℝ X`, `Axpy.axpy` is
`y + a • x`. Proof: routine (`LawfulAxpy.axpy_eq`, `add_comm`). -/
theorem axpy_eq_add_smul (a : ℝ) (x y : X) : Axpy.axpy a x y = y + a • x :=
  (LawfulAxpy.axpy_eq a x y).trans (add_comm _ _)

end Lawful

/-- Any two `CopyInto` instances of the same type are equal: `CopyInto` is the one function
`copyInto`, and both are `fun x _ => x`. So the copy by value of the pure solvers is the tensor
instance of the in-place ones at `ℝ^[I]`. Proof: routine (`CopyInto.copyInto_eq`). -/
theorem copyInto_ext {X : Type} (i j : CopyInto X) : i = j := by
  cases i with | mk f hf =>
  cases j with | mk g hg =>
  congr
  funext x dst
  exact (hf x dst).trans (hg x dst).symm

end SciLean.Spec.ODE
