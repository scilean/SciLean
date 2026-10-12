module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Theory.GradientDescent

/-!
# Optimization: vocabulary of the specification

`gdStep` on tensors, defined through the Mathlib-only step of `Theory/GradientDescent.lean`.
-/

@[expose] public section

namespace SciLeanReborn.Optim

open NumLean

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- One step of gradient descent with a constant step. -/
noncomputable def gdStep (f : ℝ^[I] → ℝ) (α : ℝ) (x : ℝ^[I]) : ℝ^[I] :=
  Theory.Optim.gdStep f α x

end SciLeanReborn.Optim
