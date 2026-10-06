module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.LinearAlgebra.Impl.LU

/-!
# Newton minimization

Implementations of `minimizeNewton`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Newton's method with a line search. Implements `Optim.minimizeNewton`; its docstring is the contract. -/
def minimizeNewton (fgh : R^[I] → R × R^[I] × R^[I, I]) (x0 : R^[I])
    (ls : LineSearch R := .backtracking) (cfg : Config R := {}) : Result R (R^[I]) := by
  sorry

end SciLeanReborn.Impl.Optim
