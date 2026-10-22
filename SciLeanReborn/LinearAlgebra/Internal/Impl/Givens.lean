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

`givensK a b = (c, s)` is the complex rotation `G = [c, s; -conj s, c]` with `c` real,
`c² + |s|² = 1`, that maps `(a, b)` to `(ρ, 0)` with `|ρ| = √(|a|² + |b|²)` (the moduli are
`RCOps.cabs`); the real rotation for `K = R`, where it is `givens` bit for bit. The phase of `a`
is kept: `ρ = σ (a / |a|) r` for `a ≠ 0`, with `σ = -1` if `re a < 0` else `1` (so that `c a`
is `a / r` at real `K`).
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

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

section Complex

variable {K : Type} [RCOps R K]

/-- The division `z / r` of `z : K` by a real `r : R`, componentwise (`RCOps.make (re z / r)
(im z / r)`): no `|r|²` is formed, so it cannot overflow. At a real `K` it is `z / r`. -/
@[inline] def divReal (z : K) (r : R) : K :=
  RCOps.make (RCOps.re z / r) (RCOps.im z / r)

/-- The complex Givens rotation of `(a, b)`: `(c, s)` with `c` real, `G = [c, s; -conj s, c]`,
`G (a, b) = (ρ, 0)`, `|ρ| = r = m √((|a| / m)² + (|b| / m)²)` for `m = max (|a|, |b|)` (so that the
squares cannot overflow or underflow) and `(1, 0)` for `m = 0`. For `|a| = 0`: `c = re a / r`
(which keeps the sign of a zero) and `s = conj b / r`. Otherwise `σ = -1` if `re a < 0` else `1`,
`c = σ |a| / r` and `s = ((σ • (a / |a|)) * conj b) / r`. At a real `K` this is `givens a b`
exactly (`σ |a| = a`, `σ (a / |a|) = 1`). -/
def givensK (a b : K) : R × K :=
  let aa : R := RCOps.cabs a
  let bb : R := RCOps.cabs b
  let m : R := rmax aa bb
  -- GAP(N18): r ≤ machinePrec · scale, with scale the norm of the column that (a, b) comes from
  if req m 0 then (1, 0)
  else
    let x : R := aa / m
    let y : R := bb / m
    let r : R := m * ROps.sqrt (x * x + y * y)
    if req aa 0 then (RCOps.re a / r, divReal (star b) r)
    else
      let sigma : R := if rlt (RCOps.re a) 0 then -1 else 1
      (sigma * aa / r, divReal ((sigma • divReal a aa) * star b) r)

end Complex

end SciLeanReborn.Impl.LinearAlgebra
