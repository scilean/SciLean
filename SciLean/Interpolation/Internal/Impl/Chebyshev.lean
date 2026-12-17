/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Chebyshev nodes

Implementation of `Interp.chebyshevNodes`; see its docstring for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Interp

open NumLean SciLean.Interp

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

/-- Chebyshev nodes of the first kind on `[a, b]`: `(a + b)/2 − (b − a)/2 · cos ((2i + 1) π / 2n)`,
which increase with `i` for `a < b`. Implements `Interp.chebyshevNodes`; its docstring is the
contract. -/
def chebyshevNodes (n : ℕ) (a b : R) : R^[n] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin n =>
    (a + b) / 2 - (b - a) / 2 *
      ROps.cos ((2 * ((i : ℕ) : R) + 1) / (2 * (n : R)) * ROps.pi)

end SciLean.Impl.Interp
