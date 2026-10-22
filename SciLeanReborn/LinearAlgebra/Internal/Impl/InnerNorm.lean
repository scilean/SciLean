module

public import SciLeanReborn.Basic

/-!
# The Hilbert norm of the Krylov methods

`innerNorm K v = √(re ⟪v, v⟫)`, the norm of every Krylov contract (CG, GMRES, Arnoldi, Lanczos):
the one that the `Inner K X` of the state type gives, with no `RNorm X R`. At `X := R^[I]` and
`K := R` it is NumLean's `rnorm`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable (K : Type) {R Rs : Type} [RealModelOps R Rs] [RCOps R K] {X : Type} [Inner K X]

/-- The Hilbert norm `√(re ⟪v, v⟫)` of the inner product `Inner K X`, in the real scalar `R` of
`K`. The inner product is conjugate-linear in the first argument. -/
@[inline] def innerNorm (v : X) : R :=
  ROps.sqrt (RCOps.re (inner K v v))

end SciLeanReborn.Impl.LinearAlgebra
