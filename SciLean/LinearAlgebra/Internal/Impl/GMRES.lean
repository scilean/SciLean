/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.Arnoldi
public import SciLean.LinearAlgebra.Internal.Impl.Givens
public import SciLean.LinearAlgebra.Internal.Impl.QR
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# Restarted GMRES

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 6.9 and 9.5), on a
general state type `X` with the scalar `K` of its inner product: `{R Rs} [RealModelOps R Rs] {K}
[RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] [RNorm X R]` (`K := R` for real
vectors, `K := Complex64` over `R := Float` for complex ones), with no storage binders for `K`. A
cycle of length `m` with right preconditioning, as the base docstring of `gmresInPlace` describes
it: an Arnoldi process on `A M` from `v₀ = r₀ / β` with modified Gram–Schmidt (the generic
`Arnoldi.mgs` of `Impl/Arnoldi.lean`), the complex Givens rotations (`givensK`) that reduce `H̄` to
upper triangular form as it grows, and the right-hand side `g = β e₀` rotated with it, so that
`|gⱼ₊₁|` is the residual norm of the least squares solution after step `j`. The operator `A` and the
preconditioner `M` are in place and matrix-free: `A x y` returns `A x` written into `y`, `M r z`
returns `M r` written into `z`. The norm is `‖v‖₂` (`RNorm X R`), which the methods assume is
`√(re ⟪v, v⟫)`.

The storage of a cycle (`GMRES.Storage`), allocated once and reused by every cycle:

* the basis `v₀, …, vₘ`, a `Vector X (m + 1)` whose entries are read and written whole;
* the Hessenberg matrix `h`, a flat row-major `Vector K ((m + 1) * m)` with the entry `(i, j)` at
  `Arnoldi.flatIdx (m + 1) m i j` (the storage of `Arnoldi.mgs`), rotated in place: after step `j`,
  column `j` holds column `j` of the triangular `R̄` (with `h[j + 1, j] = 0`) instead of column `j`
  of `H̄`;
* the rotations: the real cosines `cs : Vector R m` and the sines `sn : Vector K m` (`(cⱼ, sⱼ)` of
  step `j`, `G = [c, s; -conj s, c]`), and the right-hand side `g : Vector K (m + 1)`;
* the buffers `w = A (M vⱼ)` and `z = M vⱼ`.

-- GAP(N23): `RCOps R K` carries no tensor storage for `K`, so `h`, `sn` and `g` are `Vector K`.

Every event of a cycle is its own function, so that a `Theory` copy follows it formula by formula:

* `GMRES.applyRotations` applies the rotations `0, …, j - 1` of the earlier steps to column `j`:
  `(a, b) ↦ (c a + s b, -conj s · a + c b)`;
* `GMRES.rotate` computes the rotation `j` (`givensK`) that zeroes `h[j + 1, j]` and applies it to
  `h` and `g`: `g[j + 1] ← -conj s · g[j]`, `g[j] ← c g[j]`;
* `GMRES.step` is step `j`: `z = M vⱼ`, `w = A z`, `Arnoldi.mgs`, `hⱼ₊₁ⱼ = ‖w‖` (stored as the real
  `K` `RCOps.make ‖w‖ 0`), the rotations, and the lucky breakdown test or the new vector
  `vⱼ₊₁ = (1 / hⱼ₊₁ⱼ) w`;
* `GMRES.cycle` is the loop over the steps with fuel (the iteration budget), with the stopping test
  `|gⱼ₊₁| ≤ thr` (`RCOps.cabs`) after every step that continues;
* `GMRES.backSolve` solves the leading triangular block for `y` (in `K`), and `GMRES.combine` forms
  `V y = Σᵢ yᵢ vᵢ` by `Axpy.axpy`.

The driver (`GMRES.outer` and `gmresInPlace`) is the loop over the cycles:

* `GMRES.outer` is the loop over the cycles, with fuel (structural recursion on the cycles left):
  `w ← A x w`, `r = b - w`, `β = ‖r‖`, the cycle is counted, then the stopping test
  (`converged`), the start test `β = 0` (`converged`, possible only with a negative threshold),
  the budget (`maxIter`), otherwise `GMRES.start`, `GMRES.cycle`, `y = GMRES.backSolve`,
  `z ← M (V y) z` and `x ← x + z`; a new cycle starts only after a cycle that ended by its length;
* `gmresInPlace` has the iteration limit `cfg.maxIter` and the cycle length `m = restart` (`0`:
  `m = cfg.maxIter`), allocates the storage once for `m`, runs `GMRES.outer` and recomputes
  `residualNorm = ‖b - A x‖` with one more application of `A`, so that
  `matvecs = iterations + cycles + 1`.

`GMRES.start` sets up a cycle from a residual `r₀` with `β = ‖r₀‖ ≠ 0`: `v₀ = (1 / β) r₀` and
`g[0] = β`. A restart does not clear the rest of the storage: step `j` writes the entries `j + 1`
of the basis, the entries `(0, j), …, (j + 1, j)` of `h`, `cs[j]`, `sn[j]` and `g[j + 1]` before any
of them is read, and `backSolve` reads only the leading block of the steps taken.

Comparisons are `≤` and `req` (`Impl/Scalar.lean`).

-- GAP(N9): NumLean has no Krylov kernels, so these are Lean loops.


`(1 / hⱼ₊₁ⱼ) • w` (the new basis vector, kept besides the buffer `w`) and `(1 / β) • r₀` are new
vectors, by design; the projections of `Arnoldi.mgs` and the terms of `combine` are `Axpy.axpy`.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

namespace GMRES

/-- The storage of a GMRES cycle of length `m` (see the module docstring): the basis
`v₀, …, vₘ`, the flat `(m + 1) × m` Hessenberg storage `h` (rotated in place), the rotations
`cs` (real) and `sn`, the rotated right-hand side `g`, and the buffers `w` and `z` of the
operators. -/
structure Storage (R K X : Type) (m : ℕ) where
  /-- The basis: entry `i` is `vᵢ`. -/
  basis : Vector X (m + 1)
  /-- The Hessenberg matrix `H̄`, flat row-major, entry `(i, j)` at `Arnoldi.flatIdx (m + 1) m i j`;
  the columns of the steps taken are rotated to those of `R̄`. GAP(N23). -/
  h : Vector K ((m + 1) * m)
  /-- The (real) cosines `cⱼ` of the rotations. -/
  cs : Vector R m
  /-- The sines `sⱼ` of the rotations. GAP(N23). -/
  sn : Vector K m
  /-- The rotated right-hand side, starting from `β e₀`. GAP(N23). -/
  g : Vector K (m + 1)
  /-- The buffer of `A`: `w = A (M vⱼ)`, then the vector that `Arnoldi.mgs` orthogonalizes. -/
  w : X
  /-- The buffer of `M`: `z = M vⱼ`. -/
  z : X

end GMRES

variable {R : Type} {Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K]
  {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] [RNorm X R]

namespace GMRES

/-- The storage of a cycle of length `m`, all zero. -/
def Storage.zero (m : ℕ) : Storage R K X m :=
  { basis := Vector.replicate (m + 1) 0, h := Vector.replicate ((m + 1) * m) 0,
    cs := Vector.replicate m 0, sn := Vector.replicate m 0, g := Vector.replicate (m + 1) 0,
    w := 0, z := 0 }

/-- The start of a cycle from the residual `r₀` with `β = ‖r₀‖ ≠ 0`: `v₀ = (1 / β) r₀` (entry `0`
of the basis) and `g[0] = β`. The rest of the storage is left as it is (see the module
docstring). -/
def start {m : ℕ} (s : Storage R K X m) (r : X) (beta : R) : Storage R K X m :=
  let ⟨basis, h, cs, sn, g, w, z⟩ := s
  ⟨basis.set 0 ((RCOps.make (1 / beta) 0 : K) • r), h, cs, sn, g.set 0 (RCOps.make beta 0), w, z⟩

/-- The rotations `0, …, j - 1` of the earlier steps, in this order, applied to column `j`
(`j < m`) of the flat storage `h`: rotation `i` maps the entries `(a, b) = (h[i, j], h[i + 1, j])`
to `(cᵢ a + sᵢ b, -conj sᵢ · a + cᵢ b)`, the convention of `givensK`. -/
def applyRotations {m : ℕ} (j : ℕ) (hj : j < m) (cs : Vector R m) (sn : Vector K m)
    (h : Vector K ((m + 1) * m)) : Vector K ((m + 1) * m) := Id.run do
  let mut h := h
  for_all_fast hi : i in 0...j do
    have hi' : i < j := (Std.Rco.mem_iff.mp hi).2
    have him : i < m := by omega
    let c : R := cs[i]
    let s : K := sn[i]
    let ia := Arnoldi.flatIdx (m + 1) m i j (by omega) hj
    let ib := Arnoldi.flatIdx (m + 1) m (i + 1) j (by omega) hj
    let a : K := h[ia]
    let b : K := h[ib]
    h := h.set ia (c • a + s * b) ia.2
    h := h.set ib (-(star s) * a + c • b) ib.2
  return h

/-- The new rotation of step `j` (`j < m`): `(c, s) = givensK a b` for `a = h[j, j]` and
`b = h[j + 1, j]`; then `h[j, j] ← c a + s b` (this is `rⱼⱼ`), `h[j + 1, j] ← 0`,
`g[j + 1] ← -conj s · g[j]` and `g[j] ← c g[j]`, and `c`, `s` are stored at `cs[j]`, `sn[j]`.
Returns `(h, g, cs, sn)`. -/
def rotate {m : ℕ} (scale : R) (j : ℕ) (hj : j < m) (h : Vector K ((m + 1) * m)) (g : Vector K (m + 1))
    (cs : Vector R m) (sn : Vector K m) :
    Vector K ((m + 1) * m) × Vector K (m + 1) × Vector R m × Vector K m :=
  let ia := Arnoldi.flatIdx (m + 1) m j j (by omega) hj
  let ib := Arnoldi.flatIdx (m + 1) m (j + 1) j (by omega) hj
  let a : K := h[ia]
  let b : K := h[ib]
  let (c, s) := givensK scale a b
  let h := h.set ia (c • a + s * b) ia.2
  let h := h.set ib 0 ib.2
  let gj : K := g[j]
  let g := g.set (j + 1) (-(star s) * gj)
  let g := g.set j (c • gj)
  (h, g, cs.set j c, sn.set j s)

/-- Step `j` (`j < m`) of a cycle: `z ← M vⱼ z`, `w ← A z w`, then `Arnoldi.mgs` on `w` (the
coefficients `h[0, j], …, h[j, j]`), `hⱼ₊₁ⱼ = ‖w‖` stored at `(j + 1, j)` as the real `K`
`RCOps.make ‖w‖ 0`, `applyRotations` and `rotate`. If `‖w‖` is tiny against `‖A (M vⱼ)‖` (`‖w‖ = 0` at
`ℝ`) the step is a **lucky breakdown**: the result is `some converged` if the rotated diagonal
`rⱼⱼ = h[j, j]` is not tiny against the same scale (the norm of the column of `H̄`) and
`some breakdown` if it is, and the basis is unchanged. Otherwise entry
`j + 1` of the basis is set to `vⱼ₊₁ = (1 / ‖w‖) w` and the result is `none` (the cycle
continues). -/
def step {m : ℕ} (A M : X → X → X) (j : ℕ) (hj : j < m) (s : Storage R K X m) :
    Storage R K X m × Option SciLean.LinearAlgebra.Status :=
  let ⟨basis, h, cs, sn, g, w, z⟩ := s
  let vj : X := basis[j]
  let z : X := M vj z
  let w : X := A z w
  let scale : R := ‖w‖₂
  let (w, h) := Arnoldi.mgs (R := R) j hj basis w h
  let beta : R := ‖w‖₂
  let idx := Arnoldi.flatIdx (m + 1) m (j + 1) j (by omega) hj
  let h := h.set idx (RCOps.make beta 0) idx.2
  let h := applyRotations j hj cs sn h
  let (h, g, cs, sn) := rotate scale j hj h g cs sn
  let rjj : K := h[Arnoldi.flatIdx (m + 1) m j j (by omega) hj]
  if isTiny beta scale then
    let out : SciLean.LinearAlgebra.Status :=
      if isTiny (RCOps.cabs rjj) scale then .breakdown else .converged
    (⟨basis, h, cs, sn, g, w, z⟩, some out)
  else
    (⟨basis.set (j + 1) ((RCOps.make (1 / beta) 0 : K) • w), h, cs, sn, g, w, z⟩, none)

/-- The loop over the steps `j, j + 1, …` of a cycle (called with `j = 0` after `start`), with
`fuel` iterations of the caller's budget left. Returns the storage, the number of steps taken
(the breakdown step included), the number of solution columns `c` (the steps, or one fewer after a
lucky breakdown with `rⱼⱼ = 0`) and the outcome:

* `some breakdown` or `some converged` from a lucky breakdown (`step`);
* `some converged` when the stopping test `|gⱼ₊₁| ≤ thr` passes after a step that continues;
* `some maxIter` when the budget is used up (no fuel left), also at `j = m`;
* `none` when the cycle is full (`j = m`) and the budget is not used up: the caller restarts. -/
def cycle {m : ℕ} (A M : X → X → X) (thr : R) :
    (fuel j : ℕ) → Storage R K X m →
      Storage R K X m × ℕ × ℕ × Option SciLean.LinearAlgebra.Status
  | 0, j, s => (s, j, j, some .maxIter)
  | fuel + 1, j, s =>
    if hj : j < m then
      let (s, out) := step A M j hj s
      match out with
      | some .breakdown => (s, j + 1, j, some .breakdown)
      | some st => (s, j + 1, j + 1, some st)
      | none =>
        if RCOps.cabs s.g[j + 1] ≤ thr then (s, j + 1, j + 1, some .converged)
        else cycle A M thr fuel (j + 1) s
    else (s, j, j, none)

/-- Back substitution on the leading `c × c` block (`c ≤ m`) of the rotated (upper triangular)
storage `h` with the right-hand side `g[0], …, g[c - 1]`, in `K`:
`y[i] = (g[i] - Σ_{l = i + 1}^{c - 1} h[i, l] y[l]) / h[i, i]` for `i` from `c - 1` down to `0`;
the entries `y[c], …, y[m - 1]` are zero. The diagonal entries `rᵢᵢ` of the solution columns are
nonzero (`cycle` drops a column with `rⱼⱼ = 0`). Local because `LU.solveUpperTriangular` takes a
full real `R^[I, I]`. -/
def backSolve {m : ℕ} (c : ℕ) (hc : c ≤ m) (h : Vector K ((m + 1) * m)) (g : Vector K (m + 1)) :
    Vector K m := Id.run do
  let mut y : Vector K m := Vector.replicate m 0
  for_all_fast hr : r in 0...c do
    have hr' : r < c := (Std.Rco.mem_iff.mp hr).2
    -- `i = c - 1 - r` runs from `c - 1` down to `0`
    let i : ℕ := c - 1 - r
    have hi : i < m := by omega
    have hi1 : i < m + 1 := by omega
    let mut acc : K := g[i]
    for_all_fast hl : l in (i + 1)...c do
      have hl' : l < m := lt_of_lt_of_le (Std.Rco.mem_iff.mp hl).2 hc
      let hil : K := h[Arnoldi.flatIdx (m + 1) m i l (by omega) hl']
      let yl : K := y[l]
      acc := acc - hil * yl
    let hii : K := h[Arnoldi.flatIdx (m + 1) m i i (by omega) hi]
    y := y.set i (acc / hii)
  return y

/-- The combination `Σ_{i < c} yᵢ vᵢ` (`c ≤ m`) of the first `c` basis vectors, summed from
`i = 0` up starting from `0`, each term by `Axpy.axpy yᵢ vᵢ`. -/
def combine {m : ℕ} (c : ℕ) (hc : c ≤ m) (basis : Vector X (m + 1)) (y : Vector K m) : X :=
  Id.run do
    let mut u : X := 0
    for_all_fast hi : i in 0...c do
      have hi' : i < c := (Std.Rco.mem_iff.mp hi).2
      have him : i < m := by omega
      have hi1 : i < m + 1 := by omega
      let yi : K := y[i]
      let vi : X := basis[i]
      u := Axpy.axpy yi vi u
    return u

/-- The loop over the cycles, with `fuel` cycles left (called with `fuel = maxIt + 1`, `its = 0`,
`cycles = 0`, `x = x₀` and the zero storage; every cycle that continues takes at least one
iteration, so the fuel is not used up before the budget `maxIt`). A cycle starts with the true
residual `r = b - A x` (`w ← A x w`, counted in `cycles`) and `β = ‖r‖`; then:

* `β ≤ thr`: `converged`;
* `β ≤ machinePrec · ‖b‖` (`β = 0` at `ℝ`; possible only with a negative threshold): `converged`;
* `maxIt ≤ its`: `maxIter`, before any step;
* otherwise the cycle: `start` with `g` reset to `β e₀`, `cycle` with the budget `maxIt - its`,
  `y = backSolve` of its `c` columns, `z ← M (V y) z`, `x ← x + z`, and `its` increased by its
  steps. The run stops with the outcome of the cycle (`converged`, `breakdown`, `maxIter`); a cycle
  that ended by its length (`none`) is followed by the next one.

Returns `x`, the buffer `w` (so that the final residual is computed into it), the status, the
number of iterations (the Arnoldi steps over all cycles, the breakdown step included) and the
number of cycles started. Without fuel the status is `maxIter`. -/
def outer {m : ℕ} (A M : X → X → X) (b : X) (thr : R) (maxIt : ℕ) :
    (fuel its cycles : ℕ) → X → Storage R K X m →
      X × X × SciLean.LinearAlgebra.Status × ℕ × ℕ
  | 0, its, cycles, x, s => (x, s.w, .maxIter, its, cycles)
  | fuel + 1, its, cycles, x, s =>
    let w : X := A x s.w
    let r : X := b - w
    let beta : R := ‖r‖₂
    let cycles := cycles + 1
    let s : Storage R K X m := { s with w := w }
    if beta ≤ thr then (x, w, .converged, its, cycles)
    else if isTiny beta ‖b‖₂ then (x, w, .converged, its, cycles)
    else if maxIt ≤ its then (x, w, .maxIter, its, cycles)
    else
      let s : Storage R K X m := start { s with g := Vector.replicate (m + 1) 0 } r beta
      let (s, steps, c, out) := cycle A M thr (maxIt - its) 0 s
      -- `c ≤ steps ≤ m`: the `min` only supplies the bound
      let c' : ℕ := min c m
      let y : Vector K m := backSolve c' (Nat.min_le_right c m) s.h s.g
      let u : X := combine c' (Nat.min_le_right c m) s.basis y
      let z : X := M u s.z
      let x : X := x + z
      let its := its + steps
      match out with
      | some st => (x, s.w, st, its, cycles)
      | none => outer A M b thr maxIt fuel its cycles x { s with z := z }

end GMRES

/-- Restarted GMRES with right preconditioning, in place (see the module docstring and the base
`SciLean.LinearAlgebra.gmresInPlace`, whose docstring is the contract): the iteration limit
`maxIt = cfg.maxIter`, the threshold `max (cfg.rtol * ‖b‖) cfg.atol`, the cycle length
`m = restart` (`maxIt` for `restart = 0`), the storage allocated once for `m`, and `GMRES.outer`
with `maxIt + 1` cycles. The result has `residualNorm = ‖b - A x‖`, one more application of `A`,
into the buffer `w`, and `matvecs = iterations + cycles + 1`.

It solves `A M u = b` and returns `x = x₀ + M V y`, so the stopping test is on the true residual
`b - A x` (left preconditioning would test `M (b - A x)`). A **cycle** starts from `r₀ = b - A x`,
`β = ‖r₀‖`, `v₀ = r₀ / β`; its step `j` (one **iteration**) is an Arnoldi step on `A M` with modified
Gram–Schmidt: `w = A (M vⱼ)`, `hᵢⱼ = ⟪vᵢ, w⟫`, `w ← w - hᵢⱼ vᵢ`, `hⱼ₊₁ⱼ = ‖w‖` (real). The earlier
**complex Givens rotations** `G = [c, s; -conj s, c]` (`c` real, `c² + |s|² = 1`; the real rotations
`givens` for `K = R`) are applied to column `j` of `H̄`, a new one zeroes `hⱼ₊₁ⱼ` and updates
`g = β e₀`, so that `|gⱼ₊₁|` is the residual norm of the least squares solution over the cycle's
Krylov space. Then the stopping test `|gⱼ₊₁| ≤ max (cfg.rtol * ‖b‖) cfg.atol`. A cycle ends when the
test passes, after `restart` steps (`0`: no restart), at `cfg.maxIter` iterations in total, or when
`hⱼ₊₁ⱼ = 0`; then `y` solves the triangular system by back substitution and `x ← x + M (V y)`. A step
with `hⱼ₊₁ⱼ = 0` is a **lucky breakdown**: if the rotated diagonal `rⱼⱼ ≠ 0` the residual is zero and
the status is `converged`; if `rⱼⱼ = 0` (`A M` singular on the Krylov space) the status is `breakdown`
and `x` is the minimizer over the previous steps (which minimizes over this Krylov space too). A cycle
with `β = 0` (possible only with a negative stopping threshold) takes no step and reports `converged`,
since `x` is exact. The breakdown tests are `hⱼ₊₁ⱼ ≤ machinePrec · ‖A (M vⱼ)‖` and
`|rⱼⱼ| ≤ machinePrec · ‖A (M vⱼ)‖`; the start test is `β ≤ machinePrec · ‖b‖`. -/
def gmresInPlace (A : X → X → X) (b x0 : X) (cfg : SciLean.LinearAlgebra.KrylovConfig R)
    (M : X → X → X := fun r _ => r) (restart : ℕ := 20) :
    SciLean.LinearAlgebra.Result R X :=
  let thr : R := ROps.max (cfg.rtol * ‖b‖₂) cfg.atol
  let maxIt : ℕ := cfg.maxIter
  let m : ℕ := if restart = 0 then maxIt else restart
  let (x, w, status, its, cycles) :=
    GMRES.outer A M b thr maxIt (maxIt + 1) 0 0 x0 (GMRES.Storage.zero (R := R) (K := K) m)
  let w : X := A x w
  { x := x, residualNorm := ‖b - w‖₂, status := status, iterations := its,
    matvecs := its + cycles + 1 }

end SciLean.Impl.LinearAlgebra
