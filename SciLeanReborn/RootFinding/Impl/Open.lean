module

public import SciLeanReborn.RootFinding.Basic

/-!
# Open root finders

Implementations of `Roots.secant` and `Roots.newton`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Roots

open NumLean SciLeanReborn.Roots

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Secant method from two starting points. Implements `Roots.secant`; its docstring is the contract. -/
def secant (f : R → R) (x0 x1 : R) (cfg : Config R := {}) : Result R := by
  sorry

/-- Newton's method from a starting point, with the derivative supplied together with the value. Implements `Roots.newton`; its docstring is the contract. -/
def newton (fdf : R → R × R) (x0 : R) (cfg : Config R := {}) : Result R := by
  sorry

end SciLeanReborn.Impl.Roots
