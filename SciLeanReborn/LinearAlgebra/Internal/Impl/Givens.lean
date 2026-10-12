module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# Givens rotations

Golub–Van Loan, *Matrix Computations* (4th ed.), §5.1.8; LAPACK `dlartg`.

`givens a b = (c, s)` is the rotation `[[c, s], [-s, c]]` that maps `(a, b)` to `(r, 0)` with
`r = √(a² + b²) ≥ 0`: `c = a / r`, `s = b / r`, and `(1, 0)` for `a = b = 0`. To avoid overflow and
underflow of `a²` and `b²`, `r` is computed as `m √((a / m)² + (b / m)²)` with
`m = max (|a|, |b|)`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The Givens rotation of `(a, b)`: `(c, s) = (a / r, b / r)` with `r = √(a² + b²) ≥ 0`, computed
as `m √((a / m)² + (b / m)²)` for `m = max (|a|, |b|)` so that `a²` and `b²` cannot overflow or
underflow. For `a = b = 0` (`m = 0`) it is `(1, 0)`. -/
def givens (a b : R) : R × R :=
  let m : R := rmax (rabs a) (rabs b)
  -- GAP(N18): r ≤ machinePrec · scale, with scale the norm of the column that (a, b) comes from
  if req m 0 then (1, 0)
  else
    let x : R := a / m
    let y : R := b / m
    let r : R := m * ROps.sqrt (x * x + y * y)
    (a / r, b / r)

end SciLeanReborn.Impl.LinearAlgebra
