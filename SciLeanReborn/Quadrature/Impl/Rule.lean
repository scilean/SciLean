module

public import SciLeanReborn.Quadrature.Basic

/-!
# Quadrature rules: application and composite

Implementations of `Rule.apply`, `Rule.composite`, `Rule.trapezoid` and `Rule.simpson`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Quad

open NumLean SciLeanReborn.Quad

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Rule

variable {n : ℕ}

/-- Apply the rule on `[a, b]`. Implements `Quad.Rule.apply`; its docstring is the contract. -/
def apply {Y : Type} [ValueSpace Y R] (r : Quad.Rule R n) (f : R → Y) (a b : R) : Y := by
  sorry

/-- Composite rule: `[a, b]` split into `m` equal subintervals. Implements `Quad.Rule.composite`; its docstring is the contract. -/
def composite {Y : Type} [ValueSpace Y R] (r : Quad.Rule R n) (m : ℕ) (f : R → Y) (a b : R) :
    Y := by
  sorry

/-- The trapezoid rule. Implements `Quad.Rule.trapezoid`; its docstring is the contract. -/
def trapezoid : Quad.Rule R 2 := by
  sorry

/-- Simpson's rule. Implements `Quad.Rule.simpson`; its docstring is the contract. -/
def simpson : Quad.Rule R 3 := by
  sorry

end Rule

end SciLeanReborn.Impl.Quad
