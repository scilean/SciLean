/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Internal.Impl.Stencils

/-!
# Finite differences: stencils

Builds difference formulas and applies them.

* To a function at a point: `Stencil.applyAt`.
* To grid data: `Stencil.apply`, or `Stencil.applyInPlace` to reuse a buffer.
* The formulas: the named `Stencil.central2`, `Stencil.central4`, `Stencil.forward1`,
  `Stencil.forward2`, `Stencil.backward1`, `Stencil.backward2`, `Stencil.secondCentral2` and
  `Stencil.secondCentral4`, or your own with `Stencil.uniform`.
* The weights for arbitrary points: `fornberg`.

```lean
-- The first derivative of sampled data, at every node.
let du := FinDiff.Stencil.central2.apply .oneSided 1.0
  (⊞[0.0, 1, 4, 9, 16] : Float^[5])
-- du is (0, 2, 4, 6, 8).
```

For what these functions guarantee, see `SciLean.FiniteDifferences.StencilsSpec`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- Computes the weights of the finite difference formula for the `m`-th derivative at a point, by
Fornberg's recursion (Math. Comp. 51, 1988), at the cost `O(k² m)`.

* `nodes`: the `k` points, pairwise distinct, with any spacing.
* `x₀`: where the derivative is wanted; it need not be a node.
* `m`: the order of the derivative.

Returns the unique weights $w$ with $∑_j w_j p(x_j) = p^{(m)}(x_0)$ for every polynomial $p$ of
degree less than `k`.

For `m ≥ k` all the weights are `0`, since the derivative of such a polynomial vanishes. Repeated
nodes divide by zero, which gives infinite or `NaN` weights at `Float`.

```lean
let w := FinDiff.fornberg (⊞[-1.0, 0, 1] : Float^[3]) 0 2
-- w is (1, -2, 1), the second difference.
```
-/
def fornberg {k : ℕ} (nodes : R^[k]) (x₀ : R) (m : ℕ) : R^[k] :=
  Impl.FinDiff.fornberg nodes x₀ m

/-- Builds the stencil of the `m`-th derivative on the given points of a uniform grid, with the
weights of `fornberg`.

* `offsets`: the positions in grid units, relative to the node, pairwise distinct.
* `m`: the order of the derivative.

Its `order` is `k - m`, plus one when the offsets are symmetric and `k - m` is odd, because the
leading error term then cancels. Repeated offsets give infinite or `NaN` weights. For `m ≥ k` the
weights are `0` and the order `0`, which makes `SciLean.FinDiff.Derivatives.derivative` return
`NaN`, or a converged `0` when `levels` is `0`.

```lean
let s : FinDiff.Stencil Float 3 :=
  FinDiff.Stencil.uniform #v[-1, 0, 1] 1
-- s.weights is (-0.5, 0, 0.5) and s.order is 2.
```
-/
def Stencil.uniform {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) : Stencil R k :=
  Impl.FinDiff.Stencil.uniform offsets m

namespace Stencil

/-- The forward difference $(u_{i+1} - u_i) / h$: first derivative, order 1. -/
def forward1 : Stencil R 2 := { Stencil.uniform #v[0, 1] 1 with order := 1 }

/-- The backward difference $(u_i - u_{i-1}) / h$: first derivative, order 1. -/
def backward1 : Stencil R 2 := { Stencil.uniform #v[-1, 0] 1 with order := 1 }

/-- The three-point forward difference $(-3 u_i + 4 u_{i+1} - u_{i+2}) / (2 h)$: first derivative,
order 2. -/
def forward2 : Stencil R 3 := { Stencil.uniform #v[0, 1, 2] 1 with order := 2 }

/-- The three-point backward difference $(3 u_i - 4 u_{i-1} + u_{i-2}) / (2 h)$: first derivative,
order 2. -/
def backward2 : Stencil R 3 := { Stencil.uniform #v[-2, -1, 0] 1 with order := 2 }

/-- The central difference $(u_{i+1} - u_{i-1}) / (2 h)$: first derivative, order 2. The default of
`SciLean.FinDiff.Derivatives.derivative` and `SciLean.FinDiff.Derivatives.gradient`. -/
def central2 : Stencil R 2 := { Stencil.uniform #v[-1, 1] 1 with order := 2 }

/-- The wider central difference $(u_{i-2} - 8 u_{i-1} + 8 u_{i+1} - u_{i+2}) / (12 h)$: first
derivative, order 4. It has four points, since the middle one has weight `0`. -/
def central4 : Stencil R 4 := { Stencil.uniform #v[-2, -1, 1, 2] 1 with order := 4 }

/-- The second difference $(u_{i-1} - 2 u_i + u_{i+1}) / h^2$: second derivative, order 2. -/
def secondCentral2 : Stencil R 3 := { Stencil.uniform #v[-1, 0, 1] 2 with order := 2 }

/-- The five-point second difference
$(-u_{i-2} + 16 u_{i-1} - 30 u_i + 16 u_{i+1} - u_{i+2}) / (12 h^2)$: second derivative, order 4. -/
def secondCentral4 : Stencil R 5 := { Stencil.uniform #v[-2, -1, 0, 1, 2] 2 with order := 4 }

/-- Applies the stencil to a function at a point: $(∑_j w_j f(x + o_j h)) / h^m$, an approximation
of the $m$-th derivative.

* `s`: the stencil.
* `f`: the function, called once per offset, even at a weight of `0`.
* `x`: the point.
* `h`: the step. `h = 0` gives `NaN` or an infinity, depending on the rounding of the weights.

```lean
let d := FinDiff.Stencil.central2.applyAt
  (fun x : Float => x ^ 3) 1 0.1
-- d is 3.01; the exact derivative is 3.
```
-/
def applyAt {k : ℕ} (s : Stencil R k) (f : R → R) (x h : R) : R :=
  Impl.FinDiff.Stencil.applyAt s f x h

/-- Same as `apply`, writing into the buffer `dst`. The old contents of `dst` are never read, and
`dst` is reused when it is unique. See `apply` for the other arguments. -/
def applyInPlace {k n : ℕ} (s : Stencil R k) (bc : Boundary R) (h : R) (u : R^[n])
    (dst : R^[n]) : R^[n] :=
  Impl.FinDiff.Stencil.applyInPlace s bc h u dst

/-- Applies the stencil to grid data at every node: entry `i` is $(∑_j w_j u_{i + o_j}) / h^m$. The
cost is `O(n k)`, plus the boundary weights for `oneSided`.

* `s`: the stencil.
* `bc`: what to read beyond the ends of the grid; see `SciLean.FinDiff.Boundary`.
* `h`: the spacing.
* `u`: the data, one value per node.

```lean
let u : Float^[5] := ⊞[0.0, 1, 2, 3, 4]
let a := FinDiff.Stencil.central2.apply .oneSided 1.0 u
-- a is (1, 1, 1, 1, 1).
let b := FinDiff.Stencil.central2.apply .periodic 1.0 u
-- b is (-1.5, 1, 1, 1, -1.5): the data wraps around.
```
-/
def apply {k n : ℕ} (s : Stencil R k) (bc : Boundary R) (h : R) (u : R^[n]) : R^[n] :=
  s.applyInPlace bc h u 0

end Stencil

end SciLean.FinDiff
