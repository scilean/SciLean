module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Impl.Newton
public import SciLeanReborn.Optimization.Theory.Newton

/-!
# Spec: Newton minimization

`Impl.Optim.minimizeNewton` satisfies the theorem of `SciLeanReborn.Optimization`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Optim

open NumLean SciLeanReborn.Optim

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The Newton direction solves the Newton system. Proof: planned (unfold the loop; the LU solve
satisfies `A *ᵥ (solve A b) = b` for invertible `A`). -/
theorem minimizeNewton_step (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I])
    (cfg : Config ℝ) (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fgh x).2.2)) :
    ∃ xs : ℕ → ℝ^[I], ∃ αs : ℕ → ℝ, xs 0 = x0 ∧
      (∀ k < (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).iterations,
        (fgh (xs k)).2.2 *ᵥ (xs (k + 1) - xs k) = -(fgh (xs k)).2.1) ∧
      (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).x =
        xs (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).iterations := by
  sorry

end SciLeanReborn.Spec.Optim
