module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types

/-!
# Compact schemes: the system

The band data and the right-hand side of the system of a `Compact` scheme, the parts of
`Compact.applyPeriodic` and `Compact.applyClosed` that the public statements do not name.

* `bands`: the `(lower, diag, upper)` arrays of the left side, in the format of
  `LinearAlgebra.solveTridiagonal`.
* `rightSide`: the right-hand side `rhs.apply u` with the closure rows.
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff.Compact

open NumLean SciLeanReborn.FinDiff

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The band data `(lower, diag, upper)` of the left side of the system on `n` nodes, in the
format of `LinearAlgebra.solveTridiagonal`: `diag = 1`, `lower = upper = α` in the interior; if
`periodic` also at the corners (the cyclic format); otherwise the first row has `upper[0] = α₀`
and the last row `lower[n - 1] = α₀` (the closure), and rows `1` and `n - 2` use the coupling of
the narrowest scheme of the same derivative (`1/4` resp. `1/10`). -/
def bands {k : ℕ} (c : Compact R k) (periodic : Bool) (n : ℕ) : R^[n] × R^[n] × R^[n] :=
  sorry

/-- The right-hand side of the system for the grid data `u : R^[n]` and the spacing `h`:
`c.rhs.apply u` in the interior rows (with indices modulo `n` if `periodic`), the closure rows
`cl.rhs` at both ends otherwise (mirrored at the right end, with the sign `(-1) ^ m`), and the
narrowest scheme of the same derivative in rows `1` and `n - 2`. -/
def rightSide {k n : ℕ} (c : Compact R k) (periodic : Bool) (h : R) (u : R^[n]) : R^[n] :=
  sorry

end SciLeanReborn.Impl.FinDiff.Compact
