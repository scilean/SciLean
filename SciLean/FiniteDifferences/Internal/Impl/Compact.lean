/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Internal.Impl.Stencils

/-!
# Compact schemes: the system

The band data and the right-hand side of the system of a `Compact` scheme, the parts of
`Compact.applyPeriodic` and `Compact.applyClosed` that the public statements do not name.

* `bands`: the `(lower, diag, upper)` arrays of the left side, in the format of
  `LinearAlgebra.solveTridiagonal`.
* `rightSide`: the right-hand side `rhs.apply u` with the closure rows (rows `0` and `n - 1` are the closures).
-/

@[expose] public section

namespace SciLean.Impl.FinDiff.Compact

open NumLean SciLean.FinDiff

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The coupling of rows `1` and `n - 2` of the non-periodic system: the coupling of the
narrowest scheme of the same derivative `m = c.rhs.derivative` (`Compact.first4`: `1/4` for
`m = 1`, `Compact.second4`: `1/10` for `m = 2`), which reaches only the nearest neighbours;
`c.α` for any other `m`. -/
def narrowCoupling {k : ℕ} (c : Compact R k) : R :=
  if c.rhs.derivative = 1 then 1 / 4 else if c.rhs.derivative = 2 then 1 / 10 else c.α

/-- The band data `(lower, diag, upper)` of the left side of the system on `n` nodes, in the
format of `LinearAlgebra.solveTridiagonal`: `diag = 1` in every row.

* `periodic` (the cyclic format): `lower = upper = c.α` in every row, the corners included;
* otherwise, with `α₀ = cl.α₀` if `c.closure = some cl` and `0` without a closure: row `0` has
  `upper = α₀` and row `n - 1` has `lower = α₀` (the closure rows `v₀ + α₀ v₁`, Lele 1992
  Eq. 4.1.1, unchecked); rows `1` and `n - 2` have `lower = upper = narrowCoupling c`; the rows
  `2 … n - 3` have `lower = upper = c.α`; `lower[0] = upper[n - 1] = 0` (ignored by the solver). -/
def bands {k : ℕ} (c : Compact R k) (periodic : Bool) (n : ℕ) : R^[n] × R^[n] × R^[n] :=
  letI : Inhabited R := ⟨0⟩
  let α₀ : R := match c.closure with
    | some cl => cl.α₀
    | none => 0
  let β : R := narrowCoupling c
  Id.run do
    let mut lower : R^[n] := 0
    let mut diag : R^[n] := 0
    let mut upper : R^[n] := 0
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      let inner : R := if i = 1 || i = n - 2 then β else c.α
      diag := diag.set ⟨i, hi'⟩ 1
      lower := lower.set ⟨i, hi'⟩
        (if periodic then c.α else if i = 0 then 0 else if i = n - 1 then α₀ else inner)
      upper := upper.set ⟨i, hi'⟩
        (if periodic then c.α else if i = n - 1 then 0 else if i = 0 then α₀ else inner)
    return (lower, diag, upper)

/-- The weighted sum `∑ⱼ wⱼ u[i + oⱼ]` of the stencil `s` at the node `i`; a read outside
`[0, n)` takes the nearest node (`Stencil.read .oneSided`), so it is total. -/
def rowSum {k n : ℕ} (s : Stencil R k) (h : R) (u : R^[n]) (i : ℕ) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hj : j in 0...k do
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    acc := acc + s.weights.get ⟨j, hj'⟩ *
      Stencil.read .oneSided h u ((i : ℤ) + s.offsets[j]'hj')
  return acc

/-- The mirror image `∑ⱼ wⱼ u[n - 1 - oⱼ]` of the closure sum at the right end (the sign
`(-1) ^ m` is the caller's). -/
def mirrorSum {k n : ℕ} (s : Stencil R k) (h : R) (u : R^[n]) : R := Id.run do
  let mut acc : R := 0
  for_all_fast hj : j in 0...k do
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    acc := acc + s.weights.get ⟨j, hj'⟩ *
      Stencil.read .oneSided h u ((n : ℤ) - 1 - s.offsets[j]'hj')
  return acc

/-- The right-hand side of the system for the grid data `u : R^[n]` and the spacing `h`, with
`m = c.rhs.derivative`.

* `periodic`: `c.rhs.apply .periodic h u` (indices modulo `n`), by `Stencil.applyInPlace`;
* otherwise one loop over the rows `i < n`, each entry written once into a fresh buffer and
  never read, `h ^ m` and `h ^ m₀` (`m₀ = cl.rhs.derivative`) computed once:
  * row `0`: `(∑ⱼ cl.wⱼ u[cl.oⱼ]) / h ^ m₀`, and row `n - 1`, the mirror image:
    `(-1) ^ m₀ (∑ⱼ cl.wⱼ u[n - 1 - cl.oⱼ]) / h ^ m₀` (Lele 1992 Eq. 4.1.1 for `m = 1`,
    unchecked); both `0` without a closure;
  * rows `1` and `n - 2`, written with literal coefficients: for `m = 1` the right side of
    `Compact.first4`, `3/4 (u[i+1] - u[i-1]) / h`; for `m = 2` that of `Compact.second4`,
    `(6/5 u[i-1] - 12/5 u[i] + 6/5 u[i+1]) / h²` (Lele 1992 Eqs. 2.1.1, 2.2.1, unchecked); the
    interior row for any other `m`;
  * every other row: `(∑ⱼ wⱼ u[i + oⱼ]) / h ^ m`.

A read outside `[0, n)` takes the nearest node, so the function is total; for `n ≥ 4`, closure
offsets in `0 … 3` and interior offsets `|oⱼ| ≤ 2` no read leaves the grid.

The named schemes of Lele. For the first derivative (Lele Eq. 2.1.1, unchecked, from memory) the
right side is `a (u_{i+1} - u_{i-1}) / 2 + b (u_{i+2} - u_{i-2}) / 4`: `α = 1/4, a = 3/2, b = 0` is the
fourth-order scheme `Compact.first4`, `α = 1/3, a = 14/9, b = 1/9` the sixth-order `Compact.first6`
(Lele Eq. 2.1.1 with `a = 2 (α + 2) / 3`, `b = (4 α - 1) / 3`, unchecked); for the second derivative
`a (u_{i+1} - 2 u_i + u_{i-1}) + b (u_{i+2} - 2 u_i + u_{i-2}) / 4` (Eq. 2.2.1),
`α = 1/10, a = 6/5, b = 0` is the fourth-order `Compact.second4` (Lele Eq. 2.2.1 with
`a = 4 (1 - α) / 3`, `b = (10 α - 1) / 3`, unchecked). -/
def rightSide {k n : ℕ} (c : Compact R k) (periodic : Bool) (h : R) (u : R^[n]) : R^[n] :=
  letI : Inhabited R := ⟨0⟩
  if periodic then
    Stencil.applyInPlace c.rhs .periodic h u 0
  else
    let m : ℕ := c.rhs.derivative
    let hm : R := h ^ m
    let m₀ : ℕ := match c.closure with
      | some cl => cl.rhs.derivative
      | none => 0
    let hm₀ : R := h ^ m₀
    Id.run do
      let mut dst : R^[n] := 0
      for_all_fast hi : i in 0...n do
        have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
        let interior : R := rowSum c.rhs h u i / hm
        let value : R :=
          if i = 0 then
            (match c.closure with
              | some cl => rowSum cl.rhs h u 0 / hm₀
              | none => 0)
          else if i = n - 1 then
            (match c.closure with
              | some cl => (-1) ^ m₀ * mirrorSum cl.rhs h u / hm₀
              | none => 0)
          else if i = 1 || i = n - 2 then
            (if m = 1 then
              3 / 4 * (Stencil.read .oneSided h u ((i : ℤ) + 1) -
                Stencil.read .oneSided h u ((i : ℤ) - 1)) / hm
            else if m = 2 then
              (6 / 5 * Stencil.read .oneSided h u ((i : ℤ) - 1) -
                12 / 5 * Stencil.read .oneSided h u (i : ℤ) +
                6 / 5 * Stencil.read .oneSided h u ((i : ℤ) + 1)) / hm
            else interior)
          else interior
        dst := dst.set ⟨i, hi'⟩ value
      return dst

end SciLean.Impl.FinDiff.Compact
