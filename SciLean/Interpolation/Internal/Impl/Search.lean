/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Interval search

Binary search for the piece `[xᵢ, xᵢ₊₁]` of a sorted node array that contains `x`, shared by the
piecewise methods of `Interp1D`. Comparisons are `≤`.
-/

@[expose] public section

namespace SciLean.Impl.Interp

open NumLean SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The binary search loop on the nodes `xs`, from the window `lo < hi` (with `xs[lo] ≤ x` or
`lo = 0`), with `fuel` halvings left (structural recursion on `fuel`): it keeps the window to the
largest `i < hi` with `xs[i] ≤ x`. -/
def findIntervalLoop {n : ℕ} (xs : R^[n]) (x : R) : (fuel lo hi : ℕ) → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if h : mid < n then
        if xs.get ⟨mid, h⟩ ≤ x then findIntervalLoop xs x fuel mid hi
        else findIntervalLoop xs x fuel lo mid
      else lo

/-- Interval search on strictly increasing nodes. For `n ≥ 2` it returns the largest `i ≤ n - 2`
with `xs[i] ≤ x`, and `0` if `x < xs[0]`: an interior node `xᵢ` gets the piece `[xᵢ, xᵢ₊₁]` and
the last node and everything to its right get the last piece. For `n < 2` it returns `0`. -/
def findInterval {n : ℕ} (xs : R^[n]) (x : R) : ℕ :=
  if n < 2 then 0 else findIntervalLoop xs x n 0 (n - 1)

end SciLean.Impl.Interp
