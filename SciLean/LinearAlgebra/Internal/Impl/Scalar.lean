module

public import SciLean.Basic

/-!
# Scalar helpers

Impl code compares scalars with NumLean's generic `≤` and `<` and uses `ROps.abs`, `ROps.max` and
`ROps.min`. `req` is the exact equality test of the zero tests (`GAP(N18)`).
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- Exact equality `a = b` as a `Bool`, from two strict comparisons. -/
@[inline] def req (a b : R) : Bool := !(decide (a < b) || decide (b < a))

end SciLean.Impl.LinearAlgebra
