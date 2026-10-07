module

public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.RootFinding.Impl.System
public import SciLeanReborn.RootFinding.Theory.Newton
public import SciLeanReborn.LinearAlgebra.Spec.LU

/-!
# Spec: root finding for systems

`Impl.Roots.newtonSystem` satisfies the theorem of `SciLeanReborn.RootFinding` about systems,
at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Roots

open NumLean SciLeanReborn.Roots

/-- With `maxDamping = 0`, `newtonSystem` computes the undamped Newton iterates: every step
`Δ = x' - x` solves `DF x *ᵥ Δ = -F x` (the Jacobians along the way being invertible).
Proof: planned (unfold the loop; the LU solve satisfies `A *ᵥ (solve A b) = b` for invertible
`A`). -/
theorem newtonSystem_step {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fjac x).2)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (Impl.Roots.newtonSystem fjac x0 cfg 0).iterations,
        (fjac (xs k)).2 *ᵥ (xs (k + 1) - xs k) = -(fjac (xs k)).1) ∧
      (Impl.Roots.newtonSystem fjac x0 cfg 0).x =
        xs (Impl.Roots.newtonSystem fjac x0 cfg 0).iterations := by
  sorry

end SciLeanReborn.Spec.Roots
