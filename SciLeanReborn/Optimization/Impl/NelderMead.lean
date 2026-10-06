module

public import SciLeanReborn.Optimization.Basic

/-!
# Nelder–Mead

Implementations of `nelderMead`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Nelder–Mead simplex method (derivative-free). Implements `Optim.nelderMead`; its docstring is the contract. -/
def nelderMead (f : R^[I] → R) (x0 : R^[I]) (step : R := 0.1) (cfg : Config R := {}) :
    Result R (R^[I]) := by
  sorry

end SciLeanReborn.Impl.Optim
