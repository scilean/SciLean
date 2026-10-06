module

public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.LinearAlgebra.Impl.LU

/-!
# Root finding for systems

Implementation of `Roots.newtonSystem`: damped Newton with a dense Jacobian and an LU solve
(`Impl.LinearAlgebra.LU`).
-/

@[expose] public section

namespace SciLeanReborn.Impl.Roots

open NumLean SciLeanReborn.Roots

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Damped Newton for a square system, with a dense Jacobian and an LU solve. Implements `Roots.newtonSystem`; its docstring is the contract. -/
def newtonSystem {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : R^[I] → R^[I] × R^[I, I]) (x0 : R^[I]) (cfg : Config R := {})
    (maxDamping : ℕ := 10) : Result (R^[I]) := by
  sorry

end SciLeanReborn.Impl.Roots
