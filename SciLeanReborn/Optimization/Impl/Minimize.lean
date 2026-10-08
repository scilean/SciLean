module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Impl.LineSearch

/-!
# First-order minimization

Implementations of `minimize`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Minimize `f` from `x0` with a first-order method. Implements `Optim.minimize`; its docstring is the contract. -/
def minimize (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R (R^[I]) := by
  sorry

end SciLeanReborn.Impl.Optim
