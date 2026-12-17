/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Stencils
public import SciLean.FiniteDifferences.Internal.Impl.Compact
public import SciLean.LinearAlgebra.Direct

/-!
# Finite differences: compact (Padé) schemes

Computes a derivative of grid data by solving one tridiagonal system, which gives higher order than
an explicit stencil of the same width (Lele, JCP 103, 1992).

* The schemes: `Compact.first4`, `Compact.first6`, `Compact.second4`.
* On a periodic grid: `Compact.applyPeriodic`. With two ends: `Compact.applyClosed`, which uses the
  closures `Compact.Closure.first3` and `Compact.Closure.second3`.

The coefficients are from memory of the paper and not yet checked against it, though
`SciLean.FiniteDifferences.CompactSpec` proves their order.

```lean
-- The derivative of a line, on a grid with two ends.
let d := FinDiff.Compact.first4.applyClosed 1.0
  (⊞[0.0, 1, 2, 3] : Float^[4])
-- d is some (1, 1, 1, 1).
```
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Compact

/-- Lele's one-sided closure for the first derivative, third order:
$v_0 + 2 v_1 = (-5/2 u_0 + 2 u_1 + 1/2 u_2) / h$. Not yet checked against the paper. -/
def Closure.first3 : Closure R :=
  letI : Inhabited R := ⟨0⟩
  ⟨2, { offsets := #v[0, 1, 2, 3], weights := ⊞[-5 / 2, 2, 1 / 2, 0], derivative := 1,
        order := 3 }⟩

/-- Lele's one-sided closure for the second derivative, third order:
$v_0 + 11 v_1 = (13 u_0 - 27 u_1 + 15 u_2 - u_3) / h^2$. Not yet checked against the paper. -/
def Closure.second3 : Closure R :=
  letI : Inhabited R := ⟨0⟩
  ⟨11, { offsets := #v[0, 1, 2, 3], weights := ⊞[13, -27, 15, -1], derivative := 2,
         order := 3 }⟩

/-- The fourth-order first derivative: $α = 1/4$ and the right side
$3/2 (u_{i+1} - u_{i-1}) / (2 h)$, with the closure `Closure.first3`. Not yet checked against the
paper. -/
def first4 : Compact R 2 :=
  letI : Inhabited R := ⟨0⟩
  { α := 1 / 4
    rhs := { offsets := #v[-1, 1], weights := ⊞[-3 / 4, 3 / 4], derivative := 1, order := 4 }
    closure := some Closure.first3 }

/-- The sixth-order first derivative: $α = 1/3$ and the right side
$14/9 (u_{i+1} - u_{i-1}) / (2 h) + 1/9 (u_{i+2} - u_{i-2}) / (4 h)$, with the closure
`Closure.first3`. With `applyClosed`, the third-order closure limits the global order. Not yet
checked against the paper. -/
def first6 : Compact R 4 :=
  letI : Inhabited R := ⟨0⟩
  { α := 1 / 3
    rhs := { offsets := #v[-2, -1, 1, 2], weights := ⊞[-1 / 36, -7 / 9, 7 / 9, 1 / 36],
             derivative := 1, order := 6 }
    closure := some Closure.first3 }

/-- The fourth-order second derivative: $α = 1/10$ and the right side
$6/5 (u_{i+1} - 2 u_i + u_{i-1}) / h^2$, with the closure `Closure.second3`. Not yet checked against
the paper.

`applyClosed` needs `n ≥ 5`: with this closure, the system on `n = 4` nodes is singular, and
`applyClosed` returns `none` for that size at `Float` and `Float32`. -/
def second4 : Compact R 3 :=
  letI : Inhabited R := ⟨0⟩
  { α := 1 / 10
    rhs := { offsets := #v[-1, 0, 1], weights := ⊞[6 / 5, -12 / 5, 6 / 5], derivative := 2,
             order := 4 }
    closure := some Closure.second3 }

/-- Computes the compact derivative on a periodic grid, by a cyclic tridiagonal solve at the cost
`O(n)`.

* `c`: the scheme. Its `closure` is ignored.
* `h`: the spacing.
* `u`: the data at the `n` distinct nodes of a period.

Returns the derivative at the nodes, or `none` if the solver finds a tiny pivot. That cannot happen
for $|α| < 1/2$, so it does not happen for the named schemes.

```lean
let h : Float := 6.283185307179586 / 8
let u : Float^[8] := Tensor.ofFn fun i : Fin 8 =>
  Float.sin (i.val.toFloat * h)
let d := FinDiff.Compact.first6.applyPeriodic h u
-- d is some v, where v is close to cos at the nodes: v[0] is 0.99988.
```
-/
def applyPeriodic {k n : ℕ} (c : Compact R k) (h : R) (u : R^[n]) : Option (R^[n]) :=
  let t := Impl.FinDiff.Compact.bands c true n
  LinearAlgebra.solveCyclicTridiagonal t.1 t.2.1 t.2.2 (Impl.FinDiff.Compact.rightSide c true h u)

/-- Computes the compact derivative on a grid with two ends, by a tridiagonal solve at the cost
`O(n)`. It reads only nodes on the grid, so it plays the role of
`SciLean.FinDiff.Boundary.oneSided`.

* `c`: the scheme. It must have a `closure`.
* `h`: the spacing.
* `u`: the data.

The first and last rows are the closure, and the other rows are the equation of the scheme. Rows `1`
and `n - 2` always use `first4` for a first derivative and `second4` for a second derivative,
because they reach only the nearest neighbours: there, your `α` and `Compact.rhs` are not used.

Returns the derivative at the nodes, or `none` in these cases:

* `n < 4`;
* the scheme has no `closure`;
* the solver finds a tiny pivot, as for `second4` on `n = 4`. This cannot happen for `first4` and
  `first6` with `n ≥ 4`, `second4` with `n ≥ 5`, or any scheme with $|α| < 1/2$ and $|α_0| < 1$.

A stencil reaching beyond two nodes reads the nearest grid node instead of a node off the grid,
which lowers its accuracy near the ends. Accuracy at the ends is lower in any case: the closure is
third order.

```lean
let d := FinDiff.Compact.first4.applyClosed 1.0
  (⊞[0.0, 1, 2, 3] : Float^[4])
-- d is some (1, 1, 1, 1).
let e := FinDiff.Compact.first4.applyClosed 1.0
  (⊞[0.0, 1, 2] : Float^[3])
-- e is none, because the grid is too short.
```
-/
def applyClosed {k n : ℕ} (c : Compact R k) (h : R) (u : R^[n]) : Option (R^[n]) :=
  if n < 4 then none else
  let t := Impl.FinDiff.Compact.bands c false n
  match c.closure with
  | none => none
  | some _ =>
    LinearAlgebra.solveTridiagonal t.1 t.2.1 t.2.2 (Impl.FinDiff.Compact.rightSide c false h u)

end Compact

end SciLean.FinDiff
