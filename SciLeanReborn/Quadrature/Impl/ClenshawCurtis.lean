module

public import SciLeanReborn.Quadrature.Basic

/-!
# Clenshaw–Curtis rule

Implementations of `Rule.clenshawCurtis`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Quad

open NumLean SciLeanReborn.Quad

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Rule

/-- `n`-point Clenshaw–Curtis rule. Implements `Quad.Rule.clenshawCurtis`; its docstring is the contract. -/
def clenshawCurtis (n : ℕ) : Quad.Rule R n := by
  sorry

end Rule

end SciLeanReborn.Impl.Quad
