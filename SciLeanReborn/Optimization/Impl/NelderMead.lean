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

/-- Nelder–Mead simplex method (derivative-free). Implements `Optim.nelderMead`; its docstring is the contract.
Stops when the simplex diameter (max norm) is `≤ cfg.xtol` and the spread of values (largest
minus smallest) is `≤ cfg.ftol`; `cfg.gtol` is unused. The default tolerances are SciPy's
`xatol = fatol = 1e-4`. -/
def nelderMead (f : R^[I] → R) (x0 : R^[I]) (step : R := 0.1)
    (cfg : Config R := { xtol := 1e-4, ftol := 1e-4 }) :
    Result R (R^[I]) := by
  sorry

end SciLeanReborn.Impl.Optim
