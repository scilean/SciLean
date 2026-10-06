module

public import SciLeanReborn.Quadrature.Basic

/-!
# Adaptive and improper integration

Implementations of `integrate` and `integrateOn`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Quad

open NumLean SciLeanReborn.Quad

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Adaptive Gauss–Kronrod integration over `[a, b]`. Implements `Quad.integrate`; its docstring is the contract. -/
def integrate {Y : Type} [ValueSpace Y R] (f : R → Y) (a b : R) (cfg : Config R := {}) :
    Result R Y := by
  sorry

/-- Integration over a possibly unbounded interval. Implements `Quad.integrateOn`; its docstring is the contract. -/
def integrateOn {Y : Type} [ValueSpace Y R] (f : R → Y) (d : Interval R) (cfg : Config R := {}) :
    Result R Y := by
  sorry

end SciLeanReborn.Impl.Quad
