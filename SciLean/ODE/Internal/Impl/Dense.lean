/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Types
public import SciLean.Basic
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: dense output

`Result.eval` is the cubic Hermite interpolant of the accepted points `(tᵢ, xᵢ, dxsᵢ)` on the
accepted interval that contains `t`. `findStep` is the binary search for that interval (direction
aware, so a backward run, with decreasing `ts`, works), `hermite` the interpolant on one interval
in the form of `Theory.ODE.hermite`: one result buffer, filled with `axpy`.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean
open SciLean.ODE (Result)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- The cubic with values `xa`, `xb` and derivatives `dxa`, `dxb` at `ta`, `tb`, evaluated at `t`:
the formula of `Theory.ODE.hermite`, `h = tb − ta`, `s = (t − ta) / h`,
`h00 s • xa + h01 s • xb + (h h10 s) • dxa + (h h11 s) • dxb` with the factored basis
`(1 + 2 s)(1 − s)²`, `s²(3 − 2 s)`, `s(1 − s)²`, `s²(s − 1)`. The result is one buffer: `h00 s • xa`,
then three `axpy`. For finite data it is exact at the ends: `s = 0` gives `xa` and `s = 1` gives
`xb` bitwise (`x / x = 1` and the other basis values are exact zeros).

There is no guard on `h = 0`: the times of a solver result are distinct. -/
def hermite (ta tb : R) (xa xb dxa dxb : X) (t : R) : X :=
  let h := tb - ta
  let s := (t - ta) / h
  let u := 1 - s
  let h00 := (1 + 2 * s) * u ^ 2
  let h01 := s ^ 2 * (3 - 2 * s)
  let h10 := s * u ^ 2
  let h11 := s ^ 2 * (s - 1)
  Axpy.axpy (h * h11) dxb (Axpy.axpy (h * h10) dxa (Axpy.axpy h01 xb (h00 • xa)))

/-- The binary search loop on the times `ts`, from the window `lo < hi` (with `dir·ts[lo] ≤ dir·t`
or `lo = 0`), with `fuel` halvings left (structural recursion on `fuel`): it keeps the window to the
largest `i < hi` with `dir·ts[i] ≤ dir·t`. -/
def findStepLoop (ts : Array R) (dir t : R) : (fuel lo hi : ℕ) → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if dir * ts.getD mid 0 ≤ dir * t then findStepLoop ts dir t fuel mid hi
      else findStepLoop ts dir t fuel lo mid

/-- The piece of `t` in the monotone times `ts`. With `dir = 1` for increasing and `dir = -1` for
decreasing `ts` (decided from the first and the last time) and `n = ts.size ≥ 2`, it returns the
largest `i ≤ n − 2` with `dir·ts[i] ≤ dir·t`, and `0` before `ts[0]`: an interior time `tᵢ` gets
the piece `[tᵢ, tᵢ₊₁]` and the last time and everything beyond it the last piece, so the end pieces
extend. For `n < 2` it returns `0`. -/
def findStep (ts : Array R) (t : R) : ℕ :=
  let n := ts.size
  if n < 2 then 0
  else
    let dir : R := if ts.getD 0 0 ≤ ts.getD (n - 1) 0 then 1 else -1
    findStepLoop ts dir t n 0 (n - 1)

/-- Dense output: the implementation of `ODE.Result.eval`, whose docstring is the contract. `0` for
no points, `xs[0]` for one, otherwise `hermite` on the piece `i = findStep r.ts t` with the data at
`i` and `i + 1` (missing entries of the arrays read as `0`). -/
def Result.eval (r : Result R X) (t : R) : X :=
  let n := r.ts.size
  if n = 0 then 0
  else if n = 1 then r.xs.getD 0 0
  else
    let i := findStep r.ts t
    hermite (r.ts.getD i 0) (r.ts.getD (i + 1) 0) (r.xs.getD i 0) (r.xs.getD (i + 1) 0)
      (r.dxs.getD i 0) (r.dxs.getD (i + 1) 0) t

end SciLean.Impl.ODE
