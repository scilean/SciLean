module

public import SciLeanReborn.Quadrature.Basic

/-!
# Gauss rules

Implementations of `Rule.gaussLegendre` and `Rule.gaussKronrod`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Quad

open NumLean SciLeanReborn.Quad

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Rule

/-- `n`-point Gauss–Legendre rule. Implements `Quad.Rule.gaussLegendre`; its docstring is the contract. -/
def gaussLegendre (n : ℕ) (δ : R) : Quad.CertifiedRule R n := by
  sorry

/-- Gauss–Kronrod pair. Implements `Quad.Rule.gaussKronrod`; its docstring is the contract. -/
def gaussKronrod (n : ℕ) : Quad.Rule R n × Quad.Rule R (2 * n + 1) := by
  sorry

end Rule

end SciLeanReborn.Impl.Quad
