/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.Optimization.Internal.Theory.GradientDescent

/-!
# Optimization: vocabulary of the specification

`gdStep` on tensors, defined through the Mathlib-only step of `Theory/GradientDescent.lean`.
-/

@[expose] public section

namespace SciLean.Optim

open NumLean

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- One step of gradient descent with a constant step. -/
noncomputable def gdStep (f : ℝ^[I] → ℝ) (α : ℝ) (x : ℝ^[I]) : ℝ^[I] :=
  Theory.Optim.gdStep f α x

end SciLean.Optim
