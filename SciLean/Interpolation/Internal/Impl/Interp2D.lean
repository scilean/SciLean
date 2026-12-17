/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Types
public import SciLean.Interpolation.Internal.Impl.Interp1D

/-!
# Two-dimensional interpolation

Implementation of `Interp.Interp2D.eval`; see its docstring for the contract.
-/

@[expose] public section

namespace SciLean.Impl.Interp

open NumLean SciLean.Interp

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

namespace Interp2D

variable {n m : ℕ}

/-- Evaluate the tensor-product interpolant. Implements `Interp.Interp2D.eval`; its docstring is
the contract. -/
def eval (p : Interp2D R Y n m) (x y : R) : Y :=
  letI : Inhabited Y := ⟨0⟩
  Interp1D.eval (interp1D p.method p.ys
    (Tensor.ofFn fun j : Fin m =>
      Interp1D.eval (interp1D p.method p.xs (Tensor.ofFn fun i : Fin n => p.values[i, j])) x)) y

end Interp2D

end SciLean.Impl.Interp
