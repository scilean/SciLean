/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic

/-!
# Scalar helpers

Impl code compares scalars with NumLean's generic `≤` and `<` and uses `ROps.abs`, `ROps.max` and
`ROps.min`. `req` is the exact equality test; `isTiny` is the zero test of the tests before a division
or a breakdown.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- Exact equality `a = b` as a `Bool`, from two strict comparisons. -/
@[inline] def req (a b : R) : Bool := !(decide (a < b) || decide (b < a))

/-- Exact equality `a = b` as a `Bool`, false when either side is `NaN`. Use it where `req`'s `NaN`
counts as equal would report a false result, such as an exact root. At `ℝ` it agrees with `req`. -/
@[inline] def reqStrict (a b : R) : Bool := decide (a ≤ b) && decide (b ≤ a)

/-- `ROps.machinePrec`, read from the instance. It is `noinline` because at `Float` the field is
the literal `2.220446049250313e-16`: inlined by specialization, it becomes a call of
`Float.ofScientific` outside its fast path (exponent `31`), about `10 µs`, once per loop iteration. -/
@[noinline] def machineEps : R := ROps.machinePrec

/-- `x` is zero up to rounding at the scale `scale`: `|x| ≤ machinePrec · scale`. A `NaN` in `x` or
in `scale` also counts as tiny (as in `req`), so a caller stops instead of dividing by it. At `ℝ`,
where `machinePrec = 0`, it is `x = 0` for every `scale`. -/
@[inline] def isTiny (x scale : R) : Bool := !decide (machineEps * scale < ROps.abs x)

end SciLean.Impl.LinearAlgebra
