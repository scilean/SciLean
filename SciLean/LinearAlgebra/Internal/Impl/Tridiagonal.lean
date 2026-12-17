/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Tridiagonal solve

Design §5.1 and §8. Used by the spline moment systems of `Interp`. The right-hand side lives in
a value space `Y` because the spline carries the data's values. Failure is reported by `Option`.

`solve` is the Thomas algorithm. For the system with sub-diagonal `l`, diagonal `d` and
super-diagonal `u` (`l₀` and `uₙ₋₁` are ignored), the forward sweep is
`β₀ = d₀`, `βᵢ = dᵢ − lᵢ c'ᵢ₋₁`, `c'ᵢ = uᵢ/βᵢ`, `g'ᵢ = (bᵢ − lᵢ • g'ᵢ₋₁)/βᵢ`, and the back
substitution `xₙ₋₁ = g'ₙ₋₁`, `xᵢ = g'ᵢ − c'ᵢ • xᵢ₊₁`. The result is `none` iff some pivot `βᵢ`
is tiny against its terms.

`solveCyclic` is the cyclic variant for periodic splines: the matrix `A` has `A i i = dᵢ`, `lᵢ`
added at column `(i − 1) mod m` and `uᵢ` added at column `(i + 1) mod m`. It borders the
tridiagonal block of rows and columns `1…m−1` and uses two `solve`s on that block (one with
values in `Y`, one with values in `R`).

-- GAP(N9): NumLean has no factorization kernels, so this is a Lean loop over flat storage.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Tridiagonal

variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y]
  [SMul R Y]

/-- Thomas algorithm for the tridiagonal system with sub-diagonal `lower`, diagonal `diag` and
super-diagonal `upper`; `lower[0]` and `upper[n-1]` are ignored. Returns `none` on a zero
pivot.

The pivot test is `|βᵢ| ≤ machinePrec · (|lᵢ| |c'ᵢ₋₁| + |dᵢ|)`. -/
def solve {n : ℕ} (lower diag upper : R^[n]) (b : Y^[n]) : Option (Y^[n]) :=
  letI : Inhabited R := ⟨0⟩
  letI : Inhabited Y := ⟨0⟩
  let r : Option (R^[n] × Y^[n]) := Id.run do
    -- forward sweep: `c` holds `c'`, `g` holds `g'`
    let mut c : R^[n] := upper
    let mut g : Y^[n] := b
    let mut ok : Bool := true
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      let l : R := lower.get ⟨i, hi'⟩
      let beta : R :=
        if h : 0 < i then diag.get ⟨i, hi'⟩ - l * c.get ⟨i - 1, by omega⟩
        else diag.get ⟨i, hi'⟩
      let pivotScale : R :=
        if h : 0 < i then ROps.abs l * ROps.abs (c.get ⟨i - 1, by omega⟩) + ROps.abs (diag.get ⟨i, hi'⟩)
        else ROps.abs (diag.get ⟨i, hi'⟩)
      if isTiny beta pivotScale then ok := false
      let inv : R := 1 / beta
      let prev : Y :=
        if h : 0 < i then g.get ⟨i - 1, by omega⟩ else 0
      c := c.set ⟨i, hi'⟩ (upper.get ⟨i, hi'⟩ * inv)
      g := g.set ⟨i, hi'⟩ (inv • (b.get ⟨i, hi'⟩ - l • prev))
    -- back substitution, in place in `g`
    for_all_fast hr : r in 1...n do
      have hr' : 1 ≤ r ∧ r < n := Std.Rco.mem_iff.mp hr
      -- `i = n - 1 - r` runs from `n - 2` down to `0`
      let i : Fin n := ⟨n - 1 - r, by omega⟩
      let nxt : Y := g.get ⟨n - r, by omega⟩
      g := g.set i (g.get i - c.get i • nxt)
    return if ok then some (c, g) else none
  r.map (·.2)

/-- The cyclic tridiagonal solve: the matrix `A` has `A i i = diag i`, `lower i` added at column
`(i - 1) mod m` and `upper i` added at column `(i + 1) mod m`, so for `m = 2` the two couplings
add and for `m = 1`, `A = diag 0 + lower 0 + upper 0`. Returns `none` if a block solve fails or
the bordering pivot is tiny against its terms.

For `m ≥ 2` the block `T` of rows and columns `1…m-1` is solved twice (`T z = b[1…]` with values
in `Y` and `T w = r` with values in `R`, `r` the column `A[1…, 0]`), then
`α = d₀ − u₀ w₁ − l₀ w_{m-1}`, `x₀ = (b₀ − u₀ • z₁ − l₀ • z_{m-1})/α` and `xᵢ = zᵢ − wᵢ • x₀`.

The block pivot tests are those of `solve`; for `m = 1` the test is
`|s| ≤ machinePrec · (|d₀| + |l₀| + |u₀|)`, and the bordering pivot test is
`|α| ≤ machinePrec · (|d₀| + |u₀ w₁| + |l₀ w_{m-1}|)`. -/
def solveCyclic {m : ℕ} (lower diag upper : R^[m]) (b : Y^[m]) : Option (Y^[m]) :=
  letI : Inhabited R := ⟨0⟩
  letI : Inhabited Y := ⟨0⟩
  if h0 : m = 0 then some (Tensor.ofFn fun i : Fin m => absurd i.2 (by omega))
  else if h1 : m = 1 then
    let s : R := diag.get ⟨0, by omega⟩ + lower.get ⟨0, by omega⟩ + upper.get ⟨0, by omega⟩
    if isTiny s (ROps.abs (diag.get ⟨0, by omega⟩) + ROps.abs (lower.get ⟨0, by omega⟩) +
        ROps.abs (upper.get ⟨0, by omega⟩)) then none
    else some (Tensor.ofFn fun _ : Fin m => (1 / s) • b.get ⟨0, by omega⟩)
  else
    let k := m - 1
    -- the block of rows and columns `1…m-1`, indexed by `0…k-1`
    let bl : R^[k] := Tensor.ofFn fun i : Fin k => lower.get ⟨i.1 + 1, by omega⟩
    let bd : R^[k] := Tensor.ofFn fun i : Fin k => diag.get ⟨i.1 + 1, by omega⟩
    let bu : R^[k] := Tensor.ofFn fun i : Fin k => upper.get ⟨i.1 + 1, by omega⟩
    let bb : Y^[k] := Tensor.ofFn fun i : Fin k => b.get ⟨i.1 + 1, by omega⟩
    -- the coupling column `A[1…, 0]`
    let r : R^[k] := Tensor.ofFn fun i : Fin k =>
      (if i.1 = 0 then lower.get ⟨1, by omega⟩ else 0) +
        (if i.1 = k - 1 then upper.get ⟨m - 1, by omega⟩ else 0)
    match solve bl bd bu bb, solve bl bd bu r with
    | some z, some w =>
      let first : Fin k := ⟨0, by omega⟩
      let last : Fin k := ⟨k - 1, by omega⟩
      let l0 : R := lower.get ⟨0, by omega⟩
      let u0 : R := upper.get ⟨0, by omega⟩
      let alpha : R := diag.get ⟨0, by omega⟩ - u0 * w.get first - l0 * w.get last
      if isTiny alpha (ROps.abs (diag.get ⟨0, by omega⟩) + ROps.abs (u0 * w.get first) +
          ROps.abs (l0 * w.get last)) then none
      else
        let x0 : Y := (1 / alpha) • (b.get ⟨0, by omega⟩ - u0 • z.get first - l0 • z.get last)
        some (Tensor.ofFn fun i : Fin m =>
          if h : i.1 = 0 then x0
          else z.get ⟨i.1 - 1, by omega⟩ - w.get ⟨i.1 - 1, by omega⟩ • x0)
    | _, _ => none

end Tridiagonal

end SciLean.Impl.LinearAlgebra
