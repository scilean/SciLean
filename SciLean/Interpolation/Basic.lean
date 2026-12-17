/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.Interpolation.Types
public import SciLean.Interpolation.Internal.Impl.Interp1D
public import SciLean.Interpolation.Internal.Impl.Chebyshev
public import SciLean.Interpolation.Internal.Impl.Interp2D

/-!
# Interpolation: functions

The functions that build and use interpolants. `SciLean.Interpolation` helps you choose one, and
`SciLean.Interpolation.Spec` states what they guarantee.
-/

@[expose] public section

namespace SciLean.Interp

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

/-- Builds the interpolant through the points `(xs[i], ys[i])`. This only stores the data. The work
happens at each call of `Interp1D.eval`, `Interp1D.deriv` or `Interp1D.integral`.

* `method`: how to fill the gaps between the nodes; see `SciLean.Interp.Method`.
* `xs`: the nodes. They must be strictly increasing, and nothing checks this: with unsorted nodes
  the results are silently wrong, and repeated nodes can give `NaN`.
* `ys`: the value at each node. `Y` can be `R` or a tensor, as `Float^[J]` or `Float^[I, J]`.

Returns a `SciLean.Interp.Interp1D`. Building one cannot fail.

```lean
-- A cubic spline through samples of x³, with the default
-- not-a-knot ends, which reproduce a cubic exactly.
let p := Interp.interp1D .cubicSpline
  ⊞[0.0, 1.0, 2.0, 3.0] ⊞[0.0, 1.0, 8.0, 27.0]
p.eval 1.5   -- 3.375

-- The same data with natural ends.
let q := Interp.interp1D (.cubicSpline .natural)
  ⊞[0.0, 1.0, 2.0, 3.0] ⊞[0.0, 1.0, 8.0, 27.0]
q.eval 1.5   -- 3.15

-- Vector values: each node holds a Float^[2].
let ys : (Float^[2])^[2] := ⊞[⊞[0.0, 1.0], ⊞[10.0, 21.0]]
(Interp.interp1D .linear ⊞[0.0, 1.0] ys).eval 0.5   -- [5, 11]
```
-/
@[inline] def interp1D {n : ℕ} (method : Method Y) (xs : R^[n]) (ys : Y^[n]) :
    Interp1D R Y n :=
  Impl.Interp.interp1D method xs ys

namespace Interp1D

variable {n : ℕ}

/-- Builds the interpolant for values on an evenly spaced grid. The nodes are
$x_i = lo + i (hi - lo) / (n - 1)$, computed once, in `O(n)`.

* `method`: how to fill the gaps between the nodes; see `SciLean.Interp.Method`.
* `lo`, `hi`: the first and the last node. `lo < hi` is needed for increasing nodes, and nothing
  checks this. With one node, that node is `lo`.
* `ys`: the value at each node. Its length fixes `n`.

```lean
-- The nodes are 0, 1, 2.
let ys : Float^[3] := ⊞[0.0, 1.0, 4.0]
(Interp.Interp1D.uniform .linear 0.0 2.0 ys).eval 1.5   -- 2.5
```
-/
def uniform (method : Method Y) (lo hi : R) (ys : Y^[n]) : Interp1D R Y n :=
  Impl.Interp.Interp1D.uniform method lo hi ys

/-- The value of the interpolant at `x`.

* `p`: the interpolant.
* `x`: the point. It can lie outside the nodes, where `linear` and `cubicSpline` continue the first
  or the last piece, `lagrange` continues the polynomial, and `nearest` gives the first or the last
  value. The cubic and the polynomial grow quickly there, so the result may mean little.

At a node, the result is the value of that node. With no nodes the result is `0`, and with one node
it is that node's value.

The cost is per call, since nothing is stored: `O(log n)` for `nearest` and `linear`, `O(n)` for
`cubicSpline`, `O(n²)` for `lagrange`. Evaluating a spline at many points therefore costs `O(n)` for
each point. See `SciLean.Interp.Method.lagrange` for when `lagrange` gives `NaN`.

```lean
let p := Interp.interp1D .linear ⊞[0.0, 1.0, 3.0] ⊞[0.0, 2.0, 3.0]
p.eval 2.0      -- 2.5
p.eval (-1.0)   -- -2, continuing the first line
```
-/
def eval (p : Interp1D R Y n) (x : R) : Y :=
  Impl.Interp.Interp1D.eval p x

/-- The derivative of the interpolant at `x`.

* `p`: the interpolant.
* `x`: the point. Outside the nodes it follows the same extension as `Interp1D.eval`.

The result depends on the `SciLean.Interp.Method`:
* `nearest`: always `0`, even at the jumps.
* `linear`: the slope of the line piece. At an interior node and at the first node that is the piece
  to the right, and at the last node the piece to the left, so the result jumps at interior nodes.
* `cubicSpline`: continuous across the nodes.
* `lagrange`: the derivative of the polynomial.

With fewer than two nodes the result is `0`. The cost is as for `Interp1D.eval`.

```lean
let p := Interp.interp1D .linear ⊞[0.0, 1.0, 3.0] ⊞[0.0, 2.0, 3.0]
p.deriv 1.0   -- 0.5, the slope to the right of the node
p.deriv 3.0   -- 0.5, the slope to the left of the last node
```
-/
def deriv (p : Interp1D R Y n) (x : R) : Y :=
  Impl.Interp.Interp1D.deriv p x

/-- The integral of the interpolant from `a` to `b`, exact up to rounding: closed-form
antiderivatives for `nearest`, `linear` and `cubicSpline`, and for `lagrange` a Gauss–Legendre rule
with enough points for the degree.

* `p`: the interpolant. For `nearest` it is the step function that jumps halfway between nodes.
* `a`, `b`: the limits, in any order. With `a > b` the sign flips. They can lie outside the nodes,
  where the extension of `Interp1D.eval` is integrated.

With no nodes the result is `0`, and with one node it is $(b - a) y_0$.

The cost per call is `O(n)`, and `O(n²)` for `lagrange`. See `SciLean.Interp.Method.lagrange` for
when `lagrange` gives `NaN`.

```lean
let p := Interp.interp1D .linear ⊞[0.0, 1.0, 3.0] ⊞[0.0, 2.0, 3.0]
p.integral 0.0 3.0    -- 6
p.integral 3.0 0.0    -- -6
```
-/
def integral (p : Interp1D R Y n) (a b : R) : Y :=
  Impl.Interp.Interp1D.integral p a b

end Interp1D

/-- The Chebyshev nodes of the first kind on $[a, b]$, in increasing order. Sample your function
here to use `SciLean.Interp.Method.lagrange`, which keeps the error small where evenly spaced nodes
fail.
The nodes are $(a + b)/2 - (b - a)/2 · cos((2i + 1)π / (2n))$.

* `n`: the number of nodes. With `n = 0` the result is empty, and with `n = 1` it is the midpoint.
* `a`, `b`: the ends of the interval, with `a < b`. With `a > b` the nodes decrease, which an
  interpolant does not allow, and nothing checks this.

All nodes lie strictly inside the interval, so `a` and `b` are not nodes and values there come from
the polynomial. The polynomial can give `NaN` for large `n`; see `SciLean.Interp.Method.lagrange`.

```lean
-- Interpolate exp on [0, 1] with 5 samples.
let xs := Interp.chebyshevNodes 5 0.0 1.0
let ys : Float^[5] := Tensor.ofFn fun i : Fin 5 =>
  Float.exp xs[i]
let p := Interp.interp1D .lagrange xs ys
p.eval 0.5           -- 1.648721, as exp 0.5
p.integral 0.0 1.0   -- 1.718282, as e - 1
```
-/
def chebyshevNodes (n : ℕ) (a b : R) : R^[n] :=
  Impl.Interp.chebyshevNodes n a b

namespace Interp2D

variable {n m : ℕ}

/-- The value of the two-dimensional interpolant at the point `(x, y)`. It interpolates each column
`p.values[·, j]` in `x`, and then interpolates those results in `y`, using `p.method` both times.
Outside the grid it follows the extension of `Interp1D.eval` in each direction.

* `p`: the interpolant; see `SciLean.Interp.Interp2D`.
* `x`: the first coordinate, which goes with `p.xs`.
* `y`: the second coordinate, which goes with `p.ys`.

At a grid point the result is the value there. Every call visits all columns, since nothing is
stored, so it costs `O(n m)` even for `linear`, and `O(m n² + m²)` for `lagrange`.

```lean
let p : Interp.Interp2D Float Float 2 3 :=
  { method := .linear
    xs := ⊞[0.0, 1.0]
    ys := ⊞[0.0, 1.0, 2.0]
    values := ⊞[[0.0, 1.0, 2.0], [10.0, 11.0, 12.0]] }
p.eval 0.5 1.5   -- 6.5
```
-/
def eval (p : Interp2D R Y n m) (x y : R) : Y :=
  Impl.Interp.Interp2D.eval p x y

end Interp2D

end SciLean.Interp
