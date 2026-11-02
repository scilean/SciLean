module

public import SciLean.Basic

/-!
# Scalar helpers

Impl code compares scalars with NumLean's generic `≤` and `<` and uses `ROps.abs`, `ROps.max` and
`ROps.min`. `req` is the exact equality test of the zero tests (`GAP(N18)`).

-- GAP(N17): `ROps`/`RCOps` have no `acos`/`atan`, hence no exact `π`; `rcosPi` computes `cos (t π)`
through `(-1) ^ t` instead.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- Exact equality `a = b` as a `Bool`, from two strict comparisons. -/
@[inline] def req (a b : R) : Bool := !(decide (a < b) || decide (b < a))

/-- `cos (t π)`. -- GAP(N17): `ROps`/`RCOps` have no `acos`/`atan`, so there is no exact `π` in
generic code. At `ℝ`, `ROps.pow` is `Real.rpow` and `(-1) ^ t = cos (t π)` exactly. At `Float`, C
`pow` with a negative base returns `NaN` for non-integer `t` (and `NaN ≤ NaN` is `false`) and `±1`
for integer `t`; so `c` is used exactly when it is a number, and otherwise `cos (t * 3.14159…)` with
the hoisted literal `π`. -/
@[inline] def rcosPi (t : R) : R :=
  let c : R := ROps.pow (-1) t
  if c ≤ c then c else ROps.cos (t * 3.141592653589793)

end SciLean.Impl.LinearAlgebra
