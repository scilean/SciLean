module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Givens
public import SciLeanReborn.LinearAlgebra.Internal.Impl.QR
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# Restarted GMRES

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 6.9 and 9.5). A
cycle of length `m` with right preconditioning, as the base docstring of `gmresInPlace` describes
it: an Arnoldi process on `A M` from `v₀ = r₀ / β` with modified Gram–Schmidt (`GMRES.mgs`, a
temporary copy of the former real `Arnoldi.mgs`), the
Givens rotations that reduce `H̄` to upper triangular form as it grows, and the right-hand side
`g = β e₀` rotated with it, so that `|gⱼ₊₁|` is the residual norm of the least squares solution
after step `j`. The operator `A` and the preconditioner `M` are in place and matrix-free: `A x y`
returns `A x` written into `y`, `M r z` returns `M r` written into `z`.

The storage of a cycle (`GMRES.Storage`), allocated once and reused by every cycle:

* the basis `v₀, …, vₘ`, a nested tensor `Tensor (Tensor R I) (Fin (m + 1))` whose rows are read
  and written whole (as the former `Impl/Arnoldi.lean`, with `[Inhabited R]`, supplied as `⟨0⟩`);
* the Hessenberg matrix `h`, flat row-major `R^[(m + 1) * m]` with the entry `(i, j)` at
  `QR.flatIdx (m + 1) m i j`, rotated in place: after step `j`, column `j` holds column `j` of the
  triangular `R̄` (with `h[j + 1, j] = 0`) instead of column `j` of `H̄`;
* the rotations `cs`, `sn : R^[m]` (`(cⱼ, sⱼ)` of step `j`) and the right-hand side `g : R^[m + 1]`;
* the buffers `w = A (M vⱼ)` and `z = M vⱼ`.

Every event of a cycle is its own function, so that a `Theory` copy follows it formula by formula:

* `GMRES.applyRotations` applies the rotations `0, …, j - 1` of the earlier steps to column `j`;
* `GMRES.rotate` computes the rotation `j` that zeroes `h[j + 1, j]` and applies it to `h` and `g`;
* `GMRES.step` is step `j`: `z = M vⱼ`, `w = A z`, `GMRES.mgs`, `hⱼ₊₁ⱼ = ‖w‖`, the rotations,
  and the lucky breakdown test or the new vector `vⱼ₊₁ = (1 / hⱼ₊₁ⱼ) w`;
* `GMRES.cycle` is the loop over the steps with fuel (the iteration budget), with the stopping test
  `|gⱼ₊₁| ≤ thr` after every step that continues;
* `GMRES.backSolve` solves the leading triangular block for `y`, and `GMRES.combine` forms
  `V y = Σᵢ yᵢ vᵢ`.

The driver (`GMRES.outer` and `gmresInPlace`) is the loop over the cycles:

* `GMRES.maxIters` is the iteration limit, `10 * n` for `cfg.maxIter = 0`;
* `GMRES.outer` is the loop over the cycles, with fuel (structural recursion on the cycles left):
  `w ← A x w`, `r = b - w`, `β = ‖r‖`, the cycle is counted, then the stopping test
  (`converged`), the start test `β = 0` (`converged`, possible only with a negative threshold),
  the budget (`maxIter`), otherwise `GMRES.start`, `GMRES.cycle`, `y = GMRES.backSolve`,
  `z ← M (V y) z` and `x ← x + z`; a new cycle starts only after a cycle that ended by its length;
* `gmresInPlace` has the cycle length `m = restart` (`0`: `m` is the iteration limit), allocates the
  storage once for `m`, runs `GMRES.outer` and recomputes `residualNorm = ‖b - A x‖` with one more
  application of `A`, so that `matvecs = iterations + cycles + 1`.

`GMRES.start` sets up a cycle from a residual `r₀` with `β = ‖r₀‖ ≠ 0`: `v₀ = (1 / β) r₀` and
`g[0] = β`. A restart does not clear the rest of the storage: step `j` writes the rows `j + 1` of
the basis, the entries `(0, j), …, (j + 1, j)` of `h`, `cs[j]`, `sn[j]` and `g[j + 1]` before any of
them is read, and `backSolve` reads only the leading block of the steps taken.

Comparisons go only through `rle`/`req`/`rabs` (`Impl/Scalar.lean`).

-- GAP(N9): NumLean has no Krylov kernels, so these are Lean loops.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so `h` is kept flat.

-- GAP(N19): the basis is a tensor of tensors, which needs `[Inhabited R]`.

-- GAP(N7): `(1 / hⱼ₊₁ⱼ) • w` and the terms `yᵢ • vᵢ` of `combine` are temporaries (and so are the
-- projections `hᵢⱼ • vᵢ` of `GMRES.mgs`), and so is `x + z` of the driver.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace GMRES

/-- The storage of a GMRES cycle of length `m` (see the module docstring): the basis
`v₀, …, vₘ` as the rows of a nested tensor, the flat `(m + 1) × m` Hessenberg storage `h` (rotated
in place), the rotations `cs`, `sn`, the rotated right-hand side `g`, and the buffers `w` and `z`
of the operators. -/
structure Storage (R : Type) {Rs : Type} [RealModelOps R Rs] [Inhabited R] (I : Type)
    {nI : ℕ} [IndexType I nI] (m : ℕ) where
  /-- The basis: row `i` is `vᵢ`. -/
  basis : Tensor (Tensor R I) (Fin (m + 1))
  /-- The Hessenberg matrix `H̄`, flat row-major, entry `(i, j)` at `QR.flatIdx (m + 1) m i j`;
  the columns of the steps taken are rotated to those of `R̄`. -/
  h : R^[(m + 1) * m]
  /-- The cosines `cⱼ` of the rotations. -/
  cs : R^[m]
  /-- The sines `sⱼ` of the rotations. -/
  sn : R^[m]
  /-- The rotated right-hand side, starting from `β e₀`. -/
  g : R^[m + 1]
  /-- The buffer of `A`: `w = A (M vⱼ)`, then the vector that `GMRES.mgs` orthogonalizes. -/
  w : R^[I]
  /-- The buffer of `M`: `z = M vⱼ`. -/
  z : R^[I]

variable {I : Type} {nI : ℕ} [IndexType I nI] [Inhabited R]

/-- The storage of a cycle of length `m`, all zero. -/
def Storage.zero (m : ℕ) : Storage R I m :=
  { basis := (0 : R^[m + 1, I]).curry, h := 0, cs := 0, sn := 0, g := 0, w := 0, z := 0 }

/-- The start of a cycle from the residual `r₀` with `β = ‖r₀‖ ≠ 0`: `v₀ = (1 / β) r₀` (row `0`
of the basis) and `g[0] = β`. The rest of the storage is left as it is (see the module
docstring). -/
def start {m : ℕ} (s : Storage R I m) (r : R^[I]) (beta : R) : Storage R I m :=
  let ⟨basis, h, cs, sn, g, w, z⟩ := s
  -- GAP(N7): `(1 / β) • r₀` is a temporary.
  ⟨basis.set 0 ((1 / beta) • r), h, cs, sn, g.set 0 beta, w, z⟩

/-- The rotations `0, …, j - 1` of the earlier steps, in this order, applied to column `j`
(`j < m`) of the flat storage `h`: rotation `i` maps the entries `(a, b) = (h[i, j], h[i + 1, j])`
to `(cᵢ a + sᵢ b, -sᵢ a + cᵢ b)`, the convention of `givens`. -/
def applyRotations {m : ℕ} (j : ℕ) (hj : j < m) (cs sn : R^[m]) (h : R^[(m + 1) * m]) :
    R^[(m + 1) * m] := Id.run do
  let mut h := h
  for_all_fast hi : i in 0...j do
    have hi' : i < j := (Std.Rco.mem_iff.mp hi).2
    let c : R := cs.get ⟨i, by omega⟩
    let s : R := sn.get ⟨i, by omega⟩
    let a : R := h.get (QR.flatIdx (m + 1) m i j (by omega) hj)
    let b : R := h.get (QR.flatIdx (m + 1) m (i + 1) j (by omega) hj)
    h := h.set (QR.flatIdx (m + 1) m i j (by omega) hj) (c * a + s * b)
    h := h.set (QR.flatIdx (m + 1) m (i + 1) j (by omega) hj) (-s * a + c * b)
  return h

/-- The new rotation of step `j` (`j < m`): `(c, s) = givens a b` for `a = h[j, j]` and
`b = h[j + 1, j]`; then `h[j, j] ← c a + s b` (this is `rⱼⱼ`), `h[j + 1, j] ← 0`,
`g[j + 1] ← -s g[j]` and `g[j] ← c g[j]`, and `c`, `s` are stored at `cs[j]`, `sn[j]`. Returns
`(h, g, cs, sn)`. -/
def rotate {m : ℕ} (j : ℕ) (hj : j < m) (h : R^[(m + 1) * m]) (g : R^[m + 1]) (cs sn : R^[m]) :
    R^[(m + 1) * m] × R^[m + 1] × R^[m] × R^[m] :=
  let a : R := h.get (QR.flatIdx (m + 1) m j j (by omega) hj)
  let b : R := h.get (QR.flatIdx (m + 1) m (j + 1) j (by omega) hj)
  let (c, s) := givens a b
  let h := h.set (QR.flatIdx (m + 1) m j j (by omega) hj) (c * a + s * b)
  let h := h.set (QR.flatIdx (m + 1) m (j + 1) j (by omega) hj) 0
  let gj : R := g.get ⟨j, by omega⟩
  let g := g.set ⟨j + 1, by omega⟩ (-s * gj)
  let g := g.set ⟨j, by omega⟩ (c * gj)
  (h, g, cs.set ⟨j, hj⟩ c, sn.set ⟨j, hj⟩ s)

/-- **Temporary** (to be deleted by the GMRES step of the generalization plan, Phase 2, which moves
GMRES to a general `X` and to the generic `Arnoldi.mgs`): the former real nested-tensor
Gram–Schmidt loop of `Impl/Arnoldi.lean`, unchanged. Step `j` (`j < k`) on `w = A vⱼ`, with the
basis `basis` (rows `0, …, j` are `v₀, …, vⱼ`) and the flat `(k + 1) × k` storage `h`: for
`i = 0, …, j`, `hᵢⱼ = vᵢᵀ w` is stored at `(i, j)` and `w ← w - hᵢⱼ vᵢ`. Returns `(w, h)`; `h`
changes only in the entries `(0, j), …, (j, j)`. -/
def mgs {k : ℕ} (j : ℕ) (hj : j < k) (basis : Tensor (Tensor R I) (Fin (k + 1)))
    (w : R^[I]) (h : R^[(k + 1) * k]) : R^[I] × R^[(k + 1) * k] := Id.run do
  let mut w := w
  let mut h := h
  for_all_fast hi : i in 0...(j + 1) do
    have hi' : i < j + 1 := (Std.Rco.mem_iff.mp hi).2
    have hik : i < k + 1 := by omega
    let v : R^[I] := basis.get ⟨i, hik⟩
    let hij : R := Tensor.dot v w
    h := h.set (QR.flatIdx (k + 1) k i j hik hj) hij
    w := w - hij • v
  return (w, h)

/-- Step `j` (`j < m`) of a cycle: `z ← M vⱼ z`, `w ← A z w`, then `GMRES.mgs` on `w` (the
coefficients `h[0, j], …, h[j, j]`), `hⱼ₊₁ⱼ = ‖w‖` stored at `(j + 1, j)`, `applyRotations` and
`rotate`. If `hⱼ₊₁ⱼ = 0` (exactly) the step is a **lucky breakdown**: the result is `some converged`
if the rotated diagonal `rⱼⱼ = h[j, j]` is nonzero and `some breakdown` if it is zero, and the
basis is unchanged. Otherwise row `j + 1` of the basis is set to `vⱼ₊₁ = (1 / hⱼ₊₁ⱼ) w` and the
result is `none` (the cycle continues). -/
def step {m : ℕ} (A M : R^[I] → R^[I] → R^[I]) (j : ℕ) (hj : j < m) (s : Storage R I m) :
    Storage R I m × Option SciLeanReborn.LinearAlgebra.Status :=
  let ⟨basis, h, cs, sn, g, w, z⟩ := s
  let vj : R^[I] := basis.get ⟨j, by omega⟩
  let z : R^[I] := M vj z
  let w : R^[I] := A z w
  let (w, h) := mgs j hj basis w h
  let beta : R := RNorm.rnorm w
  let h := h.set (QR.flatIdx (m + 1) m (j + 1) j (by omega) hj) beta
  let h := applyRotations j hj cs sn h
  let (h, g, cs, sn) := rotate j hj h g cs sn
  let rjj : R := h.get (QR.flatIdx (m + 1) m j j (by omega) hj)
  -- GAP(N18): the lucky breakdown test `hⱼ₊₁ⱼ = 0` should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A (M vⱼ)‖`.
  if req beta 0 then
    -- GAP(N18): the singularity test `rⱼⱼ = 0` should be `|rⱼⱼ| ≤ machinePrec · ‖H̄‖`.
    let out : SciLeanReborn.LinearAlgebra.Status := if req rjj 0 then .breakdown else .converged
    (⟨basis, h, cs, sn, g, w, z⟩, some out)
  else
    -- GAP(N7): `(1 / hⱼ₊₁ⱼ) • w` is a temporary.
    (⟨basis.set ⟨j + 1, by omega⟩ ((1 / beta) • w), h, cs, sn, g, w, z⟩, none)

/-- The loop over the steps `j, j + 1, …` of a cycle (called with `j = 0` after `start`), with
`fuel` iterations of the caller's budget left. Returns the storage, the number of steps taken
(the breakdown step included), the number of solution columns `c` (the steps, or one fewer after a
lucky breakdown with `rⱼⱼ = 0`) and the outcome:

* `some breakdown` or `some converged` from a lucky breakdown (`step`);
* `some converged` when the stopping test `|gⱼ₊₁| ≤ thr` passes after a step that continues;
* `some maxIter` when the budget is used up (no fuel left), also at `j = m`;
* `none` when the cycle is full (`j = m`) and the budget is not used up: the caller restarts. -/
def cycle {m : ℕ} (A M : R^[I] → R^[I] → R^[I]) (thr : R) :
    (fuel j : ℕ) → Storage R I m →
      Storage R I m × ℕ × ℕ × Option SciLeanReborn.LinearAlgebra.Status
  | 0, j, s => (s, j, j, some .maxIter)
  | fuel + 1, j, s =>
    if hj : j < m then
      let (s, out) := step A M j hj s
      match out with
      | some .breakdown => (s, j + 1, j, some .breakdown)
      | some st => (s, j + 1, j + 1, some st)
      | none =>
        if rle (rabs (s.g.get ⟨j + 1, by omega⟩)) thr then (s, j + 1, j + 1, some .converged)
        else cycle A M thr fuel (j + 1) s
    else (s, j, j, none)

/-- Back substitution on the leading `c × c` block (`c ≤ m`) of the rotated (upper triangular)
storage `h` with the right-hand side `g[0], …, g[c - 1]`:
`y[i] = (g[i] - Σ_{l = i + 1}^{c - 1} h[i, l] y[l]) / h[i, i]` for `i` from `c - 1` down to `0`;
the entries `y[c], …, y[m - 1]` are zero. The diagonal entries `rᵢᵢ` of the solution columns are
nonzero (`cycle` drops a column with `rⱼⱼ = 0`). Local because `LU.solveUpperTriangular` takes a
full `R^[I, I]`. -/
def backSolve {m : ℕ} (c : ℕ) (hc : c ≤ m) (h : R^[(m + 1) * m]) (g : R^[m + 1]) : R^[m] :=
  Id.run do
    let mut y : R^[m] := 0
    for_all_fast hr : r in 0...c do
      have hr' : r < c := (Std.Rco.mem_iff.mp hr).2
      -- `i = c - 1 - r` runs from `c - 1` down to `0`
      let i : ℕ := c - 1 - r
      have hi : i < m := by omega
      let mut acc : R := g.get ⟨i, by omega⟩
      for_all_fast hl : l in (i + 1)...c do
        have hl' : l < m := lt_of_lt_of_le (Std.Rco.mem_iff.mp hl).2 hc
        let hil : R := h.get (QR.flatIdx (m + 1) m i l (by omega) hl')
        let yl : R := y.get ⟨l, hl'⟩
        acc := acc - hil * yl
      let hii : R := h.get (QR.flatIdx (m + 1) m i i (by omega) hi)
      y := y.set ⟨i, hi⟩ (acc / hii)
    return y

/-- The combination `Σ_{i < c} yᵢ vᵢ` (`c ≤ m`) of the first `c` basis vectors, summed from
`i = 0` up starting from `0`. -/
def combine {m : ℕ} (c : ℕ) (hc : c ≤ m) (basis : Tensor (Tensor R I) (Fin (m + 1)))
    (y : R^[m]) : R^[I] := Id.run do
  let mut u : R^[I] := 0
  for_all_fast hi : i in 0...c do
    have hi' : i < c := (Std.Rco.mem_iff.mp hi).2
    let yi : R := y.get ⟨i, by omega⟩
    let vi : R^[I] := basis.get ⟨i, by omega⟩
    -- GAP(N7): `yᵢ • vᵢ` is a temporary.
    u := u + yi • vi
  return u

/-- The iteration limit of `gmresInPlace`: `cfg.maxIter`, or `10 * n` for `cfg.maxIter = 0`. -/
def maxIters (n maxIter : ℕ) : ℕ := if maxIter = 0 then 10 * n else maxIter

/-- The loop over the cycles, with `fuel` cycles left (called with `fuel = maxIt + 1`, `its = 0`,
`cycles = 0`, `x = x₀` and the zero storage; every cycle that continues takes at least one
iteration, so the fuel is not used up before the budget `maxIt`). A cycle starts with the true
residual `r = b - A x` (`w ← A x w`, counted in `cycles`) and `β = ‖r‖`; then:

* `β ≤ thr`: `converged`;
* `β = 0` (exactly; possible only with a negative threshold): `converged`, since `x` is exact;
  -- GAP(N18): the start test `β = 0` should be `β ≤ machinePrec · ‖b‖`;
* `maxIt ≤ its`: `maxIter`, before any step;
* otherwise the cycle: `start` with `g` reset to `β e₀`, `cycle` with the budget `maxIt - its`,
  `y = backSolve` of its `c` columns, `z ← M (V y) z`, `x ← x + z`, and `its` increased by its
  steps. The run stops with the outcome of the cycle (`converged`, `breakdown`, `maxIter`); a cycle
  that ended by its length (`none`) is followed by the next one.

Returns `x`, the buffer `w` (so that the final residual is computed into it), the status, the
number of iterations (the Arnoldi steps over all cycles, the breakdown step included) and the
number of cycles started. Without fuel the status is `maxIter`. -/
def outer {m : ℕ} (A M : R^[I] → R^[I] → R^[I]) (b : R^[I]) (thr : R) (maxIt : ℕ) :
    (fuel its cycles : ℕ) → R^[I] → Storage R I m →
      R^[I] × R^[I] × SciLeanReborn.LinearAlgebra.Status × ℕ × ℕ
  | 0, its, cycles, x, s => (x, s.w, .maxIter, its, cycles)
  | fuel + 1, its, cycles, x, s =>
    let w : R^[I] := A x s.w
    let r : R^[I] := b - w
    let beta : R := RNorm.rnorm r
    let cycles := cycles + 1
    let s : Storage R I m := { s with w := w }
    if rle beta thr then (x, w, .converged, its, cycles)
    -- GAP(N18): the start test `β = 0` should be `β ≤ machinePrec · ‖b‖`.
    else if req beta 0 then (x, w, .converged, its, cycles)
    else if maxIt ≤ its then (x, w, .maxIter, its, cycles)
    else
      let s : Storage R I m := start { s with g := 0 } r beta
      let (s, steps, c, out) := cycle A M thr (maxIt - its) 0 s
      -- `c ≤ steps ≤ m`: the `min` only supplies the bound
      let c' : ℕ := min c m
      let y : R^[m] := backSolve c' (Nat.min_le_right c m) s.h s.g
      let u : R^[I] := combine c' (Nat.min_le_right c m) s.basis y
      let z : R^[I] := M u s.z
      let x : R^[I] := x + z
      let its := its + steps
      match out with
      | some st => (x, s.w, st, its, cycles)
      | none => outer A M b thr maxIt fuel its cycles x { s with z := z }

end GMRES

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Restarted GMRES with right preconditioning, in place (see the module docstring and the base
`SciLeanReborn.LinearAlgebra.gmresInPlace`, whose docstring is the contract): the iteration limit
`maxIt = GMRES.maxIters nI cfg.maxIter`, the threshold `max (cfg.rtol * ‖b‖) cfg.atol`, the cycle
length `m = restart` (`maxIt` for `restart = 0`), the storage allocated once for `m`, and
`GMRES.outer` with `maxIt + 1` cycles. The result has `residualNorm = ‖b - A x‖`, one more
application of `A`, into the buffer `w`, and `matvecs = iterations + cycles + 1`. -/
def gmresInPlace (A : R^[I] → R^[I] → R^[I]) (b x0 : R^[I])
    (cfg : SciLeanReborn.LinearAlgebra.Config R := {})
    (M : R^[I] → R^[I] → R^[I] := fun r _ => r) (restart : ℕ := 20) :
    SciLeanReborn.LinearAlgebra.Result R (R^[I]) :=
  letI : Inhabited R := ⟨0⟩
  let thr : R := rmax (cfg.rtol * RNorm.rnorm b) cfg.atol
  let maxIt : ℕ := GMRES.maxIters nI cfg.maxIter
  let m : ℕ := if restart = 0 then maxIt else restart
  let (x, w, status, its, cycles) :=
    GMRES.outer A M b thr maxIt (maxIt + 1) 0 0 x0 (GMRES.Storage.zero (I := I) m)
  let w : R^[I] := A x w
  { x := x, residualNorm := RNorm.rnorm (b - w), status := status, iterations := its,
    matvecs := its + cycles + 1 }

end SciLeanReborn.Impl.LinearAlgebra
