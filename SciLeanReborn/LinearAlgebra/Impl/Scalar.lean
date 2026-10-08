module

public import SciLeanReborn.Basic

/-!
# Scalar comparison helpers

Fast comparisons, `abs`, `max` and `min` on a generic NumLean scalar, shared by the `Impl` of every
area. Impl code compares scalars only through these. At `ℝ` they are `decide` of the Mathlib
order (for example `rlt a b = decide (a < b)` is `rfl`); the lemmas are in `Spec`.

-- GAP(N3): generic `≤`/`<` on `R` box floats and call the generic instance (about 200 ns instead
of 10 ns), so `rle` and `rlt` go through the `RCOps` decision procedures directly.

-- GAP(N10): `ROps` has no `abs`/`max`/`min`, so `rabs`, `rmax` and `rmin` are built from `rlt`.

-- GAP(N17): `ROps`/`RCOps` have no `acos`/`atan`, hence no exact `π`; `rcosPi` computes `cos (t π)`
through `(-1) ^ t` instead.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- `a ≤ b` as a `Bool`, through the decision procedure of `RCOps` (fast at `Float`). -/
@[inline] def rle (a b : R) : Bool :=
  @decide (RCOps.le (R := R) (K := R) a b) (RCOps.decLe (R := R) (K := R) a b)

/-- `a < b` as a `Bool`, through the decision procedure of `RCOps` (fast at `Float`). -/
@[inline] def rlt (a b : R) : Bool :=
  @decide (RCOps.lt (R := R) (K := R) a b) (RCOps.decLt (R := R) (K := R) a b)

/-- Exact equality `a = b` as a `Bool`, from two strict comparisons (`BEq` has no law at `ℝ`). -/
@[inline] def req (a b : R) : Bool := !(rlt a b || rlt b a)

/-- The absolute value `|a|`: `-a` if `a < 0`, else `a`. -/
@[inline] def rabs (a : R) : R := if rlt a 0 then -a else a

/-- The larger of `a` and `b`; `a` when they compare equal. -/
@[inline] def rmax (a b : R) : R := if rlt a b then b else a

/-- The smaller of `a` and `b`; `a` when they compare equal. -/
@[inline] def rmin (a b : R) : R := if rlt b a then b else a

/-- `cos (t π)`. -- GAP(N17): `ROps`/`RCOps` have no `acos`/`atan`, so there is no exact `π` in
generic code. At `ℝ`, `ROps.pow` is `Real.rpow` and `(-1) ^ t = cos (t π)` exactly. At `Float`, C
`pow` with a negative base returns `NaN` for non-integer `t` (and `NaN ≤ NaN` is `false`) and `±1`
for integer `t`; so `c` is used exactly when it is a number, and otherwise `cos (t * 3.14159…)` with
the hoisted literal `π`. -/
@[inline] def rcosPi (t : R) : R :=
  let c : R := ROps.pow (-1) t
  if rle c c then c else ROps.cos (t * 3.141592653589793)

end SciLeanReborn.Impl.LinearAlgebra
