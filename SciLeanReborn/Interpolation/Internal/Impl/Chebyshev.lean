module

public import SciLeanReborn.Interpolation.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# Chebyshev nodes

Implementation of `Interp.chebyshevNodes`; see its docstring for the contract.

-- GAP(N17): `ROps`/`RCOps` have no `acos`/`atan`, hence no exact `π`: the cosine of a rational
multiple of `π` is `rcosPi`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Interp

open NumLean SciLeanReborn.Interp

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

/-- Chebyshev nodes of the first kind on `[a, b]`: `(a + b)/2 − (b − a)/2 · cos ((2i + 1) π / 2n)`,
which increase with `i` for `a < b`. Implements `Interp.chebyshevNodes`; its docstring is the
contract.

GAP(N17): NumLean has no `acos`/`atan`, so no exact `π`. The cosine is `rcosPi t = cos (t π)` of
`SciLeanReborn.Impl.LinearAlgebra`, computed as `(-1) ^ t` (exact at `ℝ`, `NaN` for non-integer `t`
at `Float`) with the hoisted literal `π` as the fallback. -/
def chebyshevNodes (n : ℕ) (a b : R) : R^[n] :=
  letI : Inhabited R := ⟨0⟩
  Tensor.ofFn fun i : Fin n =>
    (a + b) / 2 - (b - a) / 2 *
      LinearAlgebra.rcosPi ((2 * ((i : ℕ) : R) + 1) / (2 * (n : R)))

end SciLeanReborn.Impl.Interp
