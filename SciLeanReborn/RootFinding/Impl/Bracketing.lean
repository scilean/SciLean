module

public import SciLeanReborn.RootFinding.Basic

/-!
# Bracketing root finders

Implementations of `Roots.bisection` and `Roots.brent`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Roots

open NumLean SciLeanReborn.Roots

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Bisection on a sign-changing bracket. Implements `Roots.bisection`; its docstring is the contract. -/
def bisection (f : R → R) (a b : R) (cfg : Config R := {}) : Result R := by
  sorry

/-- Brent–Dekker on a sign-changing bracket. Implements `Roots.brent`; its docstring is the contract. -/
def brent (f : R → R) (a b : R) (cfg : Config R := {}) : Result R := by
  sorry

end SciLeanReborn.Impl.Roots
