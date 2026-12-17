/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Internal.Impl.Stencils
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# The derivative of a function: Richardson extrapolation of a stencil

The algorithm of `FinDiff.Derivatives.derivative`, with the details the Spec follows.

**Steps.** `autoStep s x = machinePrec ^ (1 / (p + m)) * max 1 |x|` (`p = s.order`,
`m = s.derivative`); the first step is `h₀ = cfg.step.getD (autoStep s x)` and `hⱼ₊₁ = hⱼ / factor`
(repeated division).

**Table.** `Tⱼ,₀ = Dⱼ` and `Tⱼ,ₗ = Tⱼ,ₗ₋₁ + (Tⱼ,ₗ₋₁ - Tⱼ₋₁,ₗ₋₁) / (factor ^ exponent s (l - 1) - 1)`,
`exponent s l = s.order + l * (2 if s.isSymmetric else 1)`; only the previous row (`levels + 1`
entries) is kept, and the value is the last diagonal entry `Tⱼ,ⱼ`.

**Quotients and points.** `Dⱼ = (∑ₗ wₗ vⱼₗ) / hⱼ ^ s.derivative`, the sum in the order of the
offsets, with the points written `x + (oₗ : R) * hⱼ` as `Stencil.applyAt` does. Every point is
evaluated once:

* a zero offset is `f x`, computed once before the first quotient (if the stencil has one);
* a point `(j, l)` with `oₗ ≠ 0` reuses the stored value of the point `(j - d, l')` with
  `oₗ' ≠ 0` and `(oₗ : R) = (oₗ' : R) * factor ^ d`, `1 ≤ d ≤ j` (the first one, `d` ascending and
  then `l'` ascending), but only when `1 < factor` (with `factor = ±1` the points repeat and the
  count would be wrong); the equality is tested in `R` by `≤` both ways, exact at `Float` for
  integer factors;
* otherwise `f` is evaluated; the value of every nonzero-offset point, evaluated or reused, is
  stored in the flat cache of `(levels + 2) * k` values (entry `j * k + l`), allocated once (a
  reused point must be stored too: a later point may match it, as `4 h₂ = 2 h₁` after `2 h₁ = h₀`
  for the offsets `1, 2, 4`).

`evals` counts the calls of `f`.

**Stopping**, with `tiny = machinePrec * max 1 |x|`. The quotient `D₀` is always computed, and if
it is not finite the result is `D₀` with `stepTooSmall`. Before each further quotient `|hⱼ| ≤ tiny`
stops with `stepTooSmall` (at `ℝ`: `hⱼ = 0`), and a quotient
that is not finite stops with `stepTooSmall` too. For `levels ≥ 1`, after `Tⱼ,ⱼ` with `j ≥ 1`:
`error = |Tⱼ,ⱼ - Tⱼ₋₁,ⱼ₋₁|`, `converged` if `error ≤ atol + rtol * |Tⱼ,ⱼ|`, otherwise
`maxLevels` if `j = levels`, otherwise the next level. A `stepTooSmall` stop returns the last
diagonal entry, its level and its error (`|value|` if it is `D₀`). For `levels = 0` the value is
`D₀`, the quotient `D₁` is computed with the same checks, `error = |D₁ - D₀|`, `converged` if
`error ≤ atol + rtol * |D₀|` and `maxLevels` otherwise, `levels = 0`. There is no stop for an
increasing error estimate.

The level loop recurses structurally on the number of levels left, so a run with fewer levels is
a prefix of a run with more.

The step test is scaled, `|h| ≤ machinePrec * max 1 |x|` (`RCOps.machinePrec`); at `ℝ`
(`machinePrec = 0`) it is `h = 0`.
-/

@[expose] public section

namespace SciLean.Impl.FinDiff.Derivatives

open NumLean
open SciLean.FinDiff.Derivatives (Config Result Status)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The automatic first step `machinePrec ^ (1 / (p + m)) * max 1 |x|` with `p = s.order` and
`m = s.derivative`. -/
def autoStep {k : ℕ} (s : SciLean.FinDiff.Stencil R k) (x : R) : R :=
  ROps.pow (ROps.machinePrec (R := R)) (1 / ((s.order + s.derivative : ℕ) : R)) *
    ROps.max 1 (ROps.abs x)

/-- The power of `h` removed by the Richardson level `l + 1`: `s.order + l` times `2` for a
symmetric stencil (the error expansion has every other power) and `1` otherwise. -/
def exponent {k : ℕ} (s : SciLean.FinDiff.Stencil R k) (l : ℕ) : ℕ :=
  s.order + l * (if s.isSymmetric then 2 else 1)

/-- The flat index `j * k + l` of the point `(j, l)` in the cache of `(L + 2) * k` values. -/
@[inline] def cacheIdx (k L j l : ℕ) (hj : j < L + 2) (hl : l < k) : Fin ((L + 2) * k) :=
  ⟨j * k + l, calc
    j * k + l < j * k + k := Nat.add_lt_add_left hl _
    _ = (j + 1) * k := by rw [Nat.succ_mul]
    _ ≤ (L + 2) * k := Nat.mul_le_mul_right k hj⟩

/-- The stored value of the first point `(j - d, l')` (`d` ascending, then `l'` ascending) with
`oₗ' ≠ 0` and `(o : R) = (oₗ' : R) * F ^ d`, `1 ≤ d ≤ j`; `none` if there is none. -/
def reuse {k L : ℕ} (s : SciLean.FinDiff.Stencil R k) (F : R) (cache : R^[(L + 2) * k])
    (j : ℕ) (hj : j < L + 2) (o : ℤ) : Option R := Id.run do
  let mut found : Option R := none
  for_all_fast hd : d in 1...(j + 1) do
    have hd' : d < j + 1 := (Std.Rco.mem_iff.mp hd).2
    for_all_fast hl : l in 0...k do
      have hl' : l < k := (Std.Rco.mem_iff.mp hl).2
      if found.isNone then
        let o' : ℤ := s.offsets[l]'hl'
        let t : R := (o' : R) * F ^ d
        if o' != 0 && decide ((o : R) ≤ t) && decide (t ≤ (o : R)) then
          found := some (cache.get (cacheIdx k L (j - d) l (by omega) hl'))
  return found

/-- The quotient `Dⱼ` with the step `h`: `(∑ₗ wₗ vₗ) / h ^ s.derivative`, where `vₗ` is `fx` for a
zero offset, the stored value of an earlier point (`reuse`, only if `useReuse`; stored again at
`(j, l)`, so that chains `o, 2 o, 4 o, …` find their value), or `f (x + oₗ h)` (counted in `evals`
and stored in the cache). Returns the quotient, the cache and `evals`. -/
def quotient {k L : ℕ} (f : R → R) (x : R) (s : SciLean.FinDiff.Stencil R k)
    (F fx h : R) (useReuse : Bool) (j : ℕ) (hj : j < L + 2) (cache : R^[(L + 2) * k])
    (evals : ℕ) : R × R^[(L + 2) * k] × ℕ := Id.run do
  let mut acc : R := 0
  let mut cache := cache
  let mut evals := evals
  for_all_fast hl : l in 0...k do
    have hl' : l < k := (Std.Rco.mem_iff.mp hl).2
    let o : ℤ := s.offsets[l]'hl'
    let mut v : R := fx
    if o != 0 then
      match (if useReuse then reuse s F cache j hj o else none) with
      | some w =>
        v := w
        cache := cache.set (cacheIdx k L j l hj hl') w
      | none =>
        v := f (x + (o : R) * h)
        evals := evals + 1
        cache := cache.set (cacheIdx k L j l hj hl') v
    acc := acc + s.weights.get ⟨l, hl'⟩ * v
  return (acc / h ^ s.derivative, cache, evals)

/-- The row `j` of the Richardson table from the row `j - 1` (in place) and the quotient
`D = Tⱼ,₀`: `Tⱼ,ₗ = Tⱼ,ₗ₋₁ + (Tⱼ,ₗ₋₁ - Tⱼ₋₁,ₗ₋₁) / (F ^ exponent s (l - 1) - 1)`, `l = 1, …, j`. -/
def richardsonRow {k L : ℕ} (s : SciLean.FinDiff.Stencil R k) (F : R) (j : ℕ)
    (hj : j < L + 1) (D : R) (row : R^[L + 1]) : R^[L + 1] := Id.run do
  let mut row := row
  let mut prevOld : R := row.get ⟨0, Nat.succ_pos L⟩
  row := row.set ⟨0, Nat.succ_pos L⟩ D
  for_all_fast hl : l in 1...(j + 1) do
    have hl' : l < j + 1 := (Std.Rco.mem_iff.mp hl).2
    let oldL : R := row.get ⟨l, by omega⟩
    let cur : R := row.get ⟨l - 1, by omega⟩
    row := row.set ⟨l, by omega⟩ (cur + (cur - prevOld) / (F ^ exponent s (l - 1) - 1))
    prevOld := oldL
  return row

/-- The levels `j, j + 1, …` of the table, `n` of them at most (`n + j ≤ L + 1`): `h` is the
previous step, `row` the previous row, `prev` the previous diagonal entry and `prevErr` its error
estimate (`j - 1` is its level). Recurses on `n`; `n = 0` is `maxLevels`. -/
def levelsLoop {k L : ℕ} (f : R → R) (x : R) (s : SciLean.FinDiff.Stencil R k)
    (F fx rtol atol tiny : R) (useReuse : Bool) :
    (n j : ℕ) → n + j ≤ L + 1 → R → R^[L + 1] → R^[(L + 2) * k] → ℕ → R → R → Result R
  | 0, j, _, _, _, _, evals, prev, prevErr =>
    { value := prev, error := prevErr, evals := evals, levels := j - 1, status := .maxLevels }
  | n + 1, j, hnj, hPrev, row, cache, evals, prev, prevErr =>
    let h : R := hPrev / F
    if ROps.abs h ≤ tiny then
      { value := prev, error := prevErr, evals := evals, levels := j - 1,
        status := .stepTooSmall }
    else
      let (D, cache, evals) := quotient f x s F fx h useReuse j (by omega) cache evals
      if !ROps.isFinite D then
        { value := prev, error := prevErr, evals := evals, levels := j - 1,
          status := .stepTooSmall }
      else
        let row : R^[L + 1] := richardsonRow s F j (by omega) D row
        let T : R := row.get ⟨j, by omega⟩
        let err : R := ROps.abs (T - prev)
        if err ≤ atol + rtol * ROps.abs T then
          { value := T, error := err, evals := evals, levels := j, status := .converged }
        else
          levelsLoop f x s F fx rtol atol tiny useReuse n (j + 1) (by omega) h row cache evals
            T err

/-- `FinDiff.Derivatives.derivative`: see the module docstring. -/
def derivative {k : ℕ} (f : R → R) (x : R) (s : SciLean.FinDiff.Stencil R k)
    (cfg : Config R) : Result R :=
  letI : Inhabited R := ⟨0⟩
  let L : ℕ := cfg.levels
  let F : R := cfg.factor
  let h0 : R := cfg.step.getD (autoStep s x)
  let tiny : R := ROps.machinePrec (R := R) * ROps.max 1 (ROps.abs x)
  let useReuse : Bool := decide (1 < F)
  let hasZero : Bool := s.offsets.toArray.contains 0
  let fx : R := if hasZero then f x else 0
  let evals0 : ℕ := if hasZero then 1 else 0
  let cache0 : R^[(L + 2) * k] := 0
  let (D0, cache1, evals1) := quotient f x s F fx h0 useReuse 0 (by omega) cache0 evals0
  if !ROps.isFinite D0 then
    { value := D0, error := ROps.abs D0, evals := evals1, levels := 0, status := .stepTooSmall }
  else if L = 0 then
    let h1 : R := h0 / F
    let stop (e : ℕ) : Result R :=
      { value := D0, error := ROps.abs D0, evals := e, levels := 0, status := .stepTooSmall }
    if ROps.abs h1 ≤ tiny then stop evals1
    else
      let (D1, _, evals2) := quotient f x s F fx h1 useReuse 1 (by omega) cache1 evals1
      if !ROps.isFinite D1 then stop evals2
      else
        let err : R := ROps.abs (D1 - D0)
        { value := D0, error := err, evals := evals2, levels := 0,
          status := if err ≤ cfg.atol + cfg.rtol * ROps.abs D0 then .converged
            else .maxLevels }
  else
    let row0 : R^[L + 1] := (0 : R^[L + 1]).set ⟨0, Nat.succ_pos L⟩ D0
    levelsLoop f x s F fx cfg.rtol cfg.atol tiny useReuse L 1 (by omega) h0 row0 cache1 evals1
      D0 (ROps.abs D0)

end SciLean.Impl.FinDiff.Derivatives
