module

public import SciLeanReborn.LinearAlgebra.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Theory.CG
public import SciLeanReborn.LinearAlgebra.Theory.Rotation

/-!
# Theory: one cycle of restarted GMRES as a recurrence

Mathlib only: no NumLean, no `Impl`. The cycle kernels of `Impl/GMRES.lean` mirrored on an
abstract real inner product space `E` with an operator and a right preconditioner `A M : E → E`,
one definition per Impl function and formula by formula (`inner ℝ`, `‖·‖`, `|·|`, `givensT` where
the Impl has `Tensor.dot`, `rnorm`, `rabs`, `givens`; the exact tests `req β 0` are `β = 0`). The
operator buffers `w` and `z` do not exist here: an in-place operator that ignores its buffer is a
function `E → E`, and the step operator is `A (M v)`.

The storage is `GMRESStoreT`: the basis `V : ℕ → E`, the Hessenberg storage `H : ℕ → ℕ → ℝ`
(written by `setEntry`, as in `Theory/Arnoldi.lean`, and rotated in place), and `cs sn g : ℕ → ℝ`
written by `Function.update`.

* `GMRESStoreT.zero` and `startT` are `GMRES.Storage.zero` and `GMRES.start`;
* `applyRotationsT` (a `List.foldl` of `rotPassStepT` over `List.range j`) and `rotateT` are
  `GMRES.applyRotations` and `GMRES.rotate`;
* `gmresStepT` is `GMRES.step` (the Gram–Schmidt pass is `mgsT`), and `cycleT` is `GMRES.cycle`;
* `backSolveT` (a `List.foldl` of `backStepT`) and `combineT` are `GMRES.backSolve` and
  `GMRES.combine`.

The outcome of a step or a cycle is `Option CGOutcome` (`Theory/CG.lean`: `converged`,
`breakdown`, `maxIter`, the local copy of `Status`), `none` for a step that continues or a full
cycle.
-/

@[expose] public section

namespace SciLeanReborn.Theory.LinearAlgebra.Krylov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open SciLeanReborn.Theory.LinearAlgebra.Schur (givensT)

/-- The storage of a GMRES cycle (the mirror of `GMRES.Storage` without the operator buffers): the
basis, the Hessenberg storage (rotated in place), the rotations and the rotated right-hand side.
Proof: not applicable (definition). -/
structure GMRESStoreT (E : Type*) where
  /-- The basis `V`: row `i` is `vᵢ`. -/
  basis : ℕ → E
  /-- The Hessenberg storage `H̄`, rotated in place. -/
  h : ℕ → ℕ → ℝ
  /-- The cosines `cⱼ`. -/
  cs : ℕ → ℝ
  /-- The sines `sⱼ`. -/
  sn : ℕ → ℝ
  /-- The rotated right-hand side. -/
  g : ℕ → ℝ

/-- The mirror of `GMRES.Storage.zero`: all zero.
Proof: not applicable (definition). -/
def GMRESStoreT.zero [Zero E] : GMRESStoreT E :=
  ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- The mirror of `GMRES.start`: `v₀ = (1 / β) • r₀` and `g[0] = β`; the rest is left as it is.
Proof: not applicable (definition). -/
noncomputable def startT (s : GMRESStoreT E) (r : E) (beta : ℝ) : GMRESStoreT E :=
  { s with basis := Function.update s.basis 0 ((1 / beta) • r),
           g := Function.update s.g 0 beta }

/-- The mirror of one pass of the loop of `GMRES.applyRotations`: rotation `i` maps
`(a, b) = (H[i, j], H[i + 1, j])` to `(cᵢ a + sᵢ b, -sᵢ a + cᵢ b)` in column `j`.
Proof: not applicable (definition). -/
def rotPassStepT (j : ℕ) (cs sn : ℕ → ℝ) (H : ℕ → ℕ → ℝ) (i : ℕ) : ℕ → ℕ → ℝ :=
  let c : ℝ := cs i
  let s : ℝ := sn i
  let a : ℝ := H i j
  let b : ℝ := H (i + 1) j
  setEntry (setEntry H i j (c * a + s * b)) (i + 1) j (-s * a + c * b)

/-- The mirror of `GMRES.applyRotations`: the rotations `0, …, j - 1` in this order, as a
`List.foldl` over `List.range j`.
Proof: not applicable (definition). -/
def applyRotationsT (j : ℕ) (cs sn : ℕ → ℝ) (H : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  (List.range j).foldl (rotPassStepT j cs sn) H

/-- The mirror of `GMRES.rotate`: `(c, s) = givensT H[j, j] H[j + 1, j]`, then `H[j, j] ← c a + s b`,
`H[j + 1, j] ← 0`, `g[j + 1] ← -s g[j]`, `g[j] ← c g[j]` and `cs[j] ← c`, `sn[j] ← s`. Returns
`(H, g, cs, sn)`.
Proof: not applicable (definition). -/
noncomputable def rotateT (j : ℕ) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) :
    (ℕ → ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) :=
  let a : ℝ := H j j
  let b : ℝ := H (j + 1) j
  let cr := givensT a b
  let c : ℝ := cr.1
  let s : ℝ := cr.2
  let H' := setEntry (setEntry H j j (c * a + s * b)) (j + 1) j 0
  let gj : ℝ := g j
  let g' := Function.update (Function.update g (j + 1) (-s * gj)) j (c * gj)
  (H', g', Function.update cs j c, Function.update sn j s)

/-- The mirror of `GMRES.step`: `z = M vⱼ`, `w = A z`, `mgsT` (the coefficients `H[0, j], …,
H[j, j]`), `hⱼ₊₁ⱼ = ‖w‖` stored at `(j + 1, j)`, `applyRotationsT` and `rotateT`. If
`hⱼ₊₁ⱼ = 0` the step is a lucky breakdown: the outcome is `some converged` if `rⱼⱼ = H[j, j] ≠ 0`
and `some breakdown` if `rⱼⱼ = 0`, and the basis is unchanged; otherwise `V[j + 1] ← (1 / hⱼ₊₁ⱼ) • w`
and the outcome is `none`.
Proof: not applicable (definition). -/
noncomputable def gmresStepT (A M : E → E) (j : ℕ) (s : GMRESStoreT E) :
    GMRESStoreT E × Option CGOutcome :=
  let vj : E := s.basis j
  let z : E := M vj
  let w : E := A z
  let p := mgsT j s.basis w s.h
  let beta : ℝ := ‖p.1‖
  let H := setEntry p.2 (j + 1) j beta
  let H := applyRotationsT j s.cs s.sn H
  let r := rotateT j H s.g s.cs s.sn
  let rjj : ℝ := r.1 j j
  if beta = 0 then
    (⟨s.basis, r.1, r.2.2.1, r.2.2.2, r.2.1⟩,
      some (if rjj = 0 then CGOutcome.breakdown else CGOutcome.converged))
  else
    (⟨Function.update s.basis (j + 1) ((1 / beta) • p.1), r.1, r.2.2.1, r.2.2.2, r.2.1⟩, none)

/-- The mirror of `GMRES.cycle`: the loop over the steps `j, j + 1, …` of a cycle of length `m`
with `fuel` iterations of the budget left. Returns the storage, the number of steps taken (the
breakdown step included), the number of solution columns (one fewer after a lucky breakdown with
`rⱼⱼ = 0`) and the outcome: `some breakdown` or `some converged` from a lucky breakdown;
`some converged` when `|gⱼ₊₁| ≤ thr` after a step that continues; `some maxIter` when the budget is
used up; `none` when the cycle is full (`j = m`) with budget left.
Proof: not applicable (definition). -/
noncomputable def cycleT (A M : E → E) (m : ℕ) (thr : ℝ) :
    (fuel j : ℕ) → GMRESStoreT E → GMRESStoreT E × ℕ × ℕ × Option CGOutcome
  | 0, j, s => (s, j, j, some .maxIter)
  | fuel + 1, j, s =>
    if j < m then
      let r := gmresStepT A M j s
      match r.2 with
      | some .breakdown => (r.1, j + 1, j, some .breakdown)
      | some st => (r.1, j + 1, j + 1, some st)
      | none =>
        if |r.1.g (j + 1)| ≤ thr then (r.1, j + 1, j + 1, some .converged)
        else cycleT A M m thr fuel (j + 1) r.1
    else (s, j, j, none)

/-- The mirror of one pass of the outer loop of `GMRES.backSolve` (`r = 0, …, c - 1`, row
`i = c - 1 - r`): `acc = g[i] - Σ_{l = i + 1}^{c - 1} H[i, l] y[l]`, the inner loop in order, and
`y[i] ← acc / H[i, i]`.
Proof: not applicable (definition). -/
noncomputable def backStepT (c : ℕ) (H : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (y : ℕ → ℝ) (r : ℕ) : ℕ → ℝ :=
  let i : ℕ := c - 1 - r
  let acc : ℝ :=
    (List.range' (i + 1) (c - (i + 1))).foldl (fun acc l => acc - H i l * y l) (g i)
  Function.update y i (acc / H i i)

/-- The mirror of `GMRES.backSolve`: back substitution on the leading `c × c` block, as a
`List.foldl` of `backStepT` over `List.range c` from `y = 0`.
Proof: not applicable (definition). -/
noncomputable def backSolveT (c : ℕ) (H : ℕ → ℕ → ℝ) (g : ℕ → ℝ) : ℕ → ℝ :=
  (List.range c).foldl (backStepT c H g) (fun _ => 0)

/-- The mirror of `GMRES.combine`: `Σ_{i < c} yᵢ vᵢ`, summed from `i = 0` up starting from `0`.
Proof: not applicable (definition). -/
noncomputable def combineT (c : ℕ) (V : ℕ → E) (y : ℕ → ℝ) : E :=
  (List.range c).foldl (fun u i => u + y i • V i) 0

/-- The mirror of `GMRES.outer`: the loop over the cycles with `fuel` cycles left, the iteration
count `its`, the number of started cycles `cycles`, the iterate `x` and the storage `s` (the cycle
reuses it, the buffers do not exist here). A cycle computes `r = b - A x`, `β = ‖r‖` and counts
itself; then `β ≤ thr` is `converged`; `β = 0` (only with a negative threshold) is `converged`;
`maxIt ≤ its` is `maxIter`; otherwise `startT` (with `g` reset to zero), `cycleT` with the budget
`maxIt - its`, `backSolveT` of its `min c m` columns, `x ← x + M (V y)`, and `its` increased by the
steps of the cycle. The run stops with the outcome of the cycle; a full cycle (`none`) is followed
by the next one. Returns `x`, the outcome, the iterations and the cycles; with no fuel left the
outcome is `maxIter`.
Proof: not applicable (definition). -/
noncomputable def gmresOuterT (A M : E → E) (b : E) (thr : ℝ) (maxIt m : ℕ) :
    (fuel its cycles : ℕ) → E → GMRESStoreT E → E × CGOutcome × ℕ × ℕ
  | 0, its, cycles, x, _ => (x, .maxIter, its, cycles)
  | fuel + 1, its, cycles, x, s =>
    let r : E := b - A x
    let beta : ℝ := ‖r‖
    let cycles := cycles + 1
    if beta ≤ thr then (x, .converged, its, cycles)
    else if beta = 0 then (x, .converged, its, cycles)
    else if maxIt ≤ its then (x, .maxIter, its, cycles)
    else
      let s0 : GMRESStoreT E := startT { s with g := fun _ => 0 } r beta
      let cr := cycleT A M m thr (maxIt - its) 0 s0
      let c' : ℕ := min cr.2.2.1 m
      let y : ℕ → ℝ := backSolveT c' cr.1.h cr.1.g
      let u : E := combineT c' cr.1.basis y
      let x' : E := x + M u
      let its' := its + cr.2.1
      match cr.2.2.2 with
      | some st => (x', st, its', cycles)
      | none => gmresOuterT A M b thr maxIt m fuel its' cycles x' cr.1

/-- The mirror of `Impl.LinearAlgebra.gmresInPlace` for operators that ignore their buffers: the
threshold `max (rtol * ‖b‖) atol`, `gmresOuterT` with `maxIt + 1` cycles from `x₀` and the zero
storage, the cycle length `m` (the caller passes `maxIt` for `restart = 0`). Returns `x`, the
outcome, the iterations and the cycles.
Proof: not applicable (definition). -/
noncomputable def gmresT (A M : E → E) (b x₀ : E) (rtol atol : ℝ) (maxIt m : ℕ) :
    E × CGOutcome × ℕ × ℕ :=
  gmresOuterT A M b (cgThresholdT b rtol atol) maxIt m (maxIt + 1) 0 0 x₀ GMRESStoreT.zero

end SciLeanReborn.Theory.LinearAlgebra.Krylov
