module

public import SciLeanReborn.Interpolation.Basic

/-!
# Chebyshev nodes

Implementation of `Interp.chebyshevNodes`; see its docstring for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Interp

open NumLean SciLeanReborn.Interp

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`ValueSpace`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [ValueSpace Y R]

/-- Chebyshev nodes of the first kind on `[a, b]`. Implements `Interp.chebyshevNodes`; its
docstring is the contract. -/
def chebyshevNodes (n : ℕ) (a b : R) : R^[n] := by
  sorry

end SciLeanReborn.Impl.Interp
