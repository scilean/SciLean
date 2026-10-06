module

public import SciLeanReborn.Interpolation.Basic

/-!
# Two-dimensional interpolation

Implementation of `Interp.Interp2D.eval`; see its docstring for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Interp

open NumLean SciLeanReborn.Interp

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`ValueSpace`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [ValueSpace Y R]

namespace Interp2D

variable {n m : ℕ}

/-- Evaluate the tensor-product interpolant. Implements `Interp.Interp2D.eval`; its docstring is
the contract. -/
def eval (p : Interp2D R Y n m) (x y : R) : Y := by
  sorry

end Interp2D

end SciLeanReborn.Impl.Interp
