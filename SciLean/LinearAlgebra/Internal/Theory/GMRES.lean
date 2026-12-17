/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLean.LinearAlgebra.Internal.Theory.CG
public import SciLean.LinearAlgebra.Internal.Theory.Rotation

/-!
# Theory: one cycle of restarted GMRES as a recurrence

Mathlib only: no NumLean, no `Impl`. The cycle kernels of `Impl/GMRES.lean` mirrored on an
abstract real inner product space `E` with an operator and a right preconditioner `A M : E → E`,
one definition per Impl function and formula by formula (`inner ℝ`, `‖·‖`, `|·|`, `givensT` where
the Impl at `K := ℝ` has `inner K`, `‖·‖₂`, `RCOps.cabs`, `givensK`; `star` and
`RCOps.make x 0` are trivial at `ℝ`; the exact tests `req β 0` are `β = 0`). The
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

Facts for the minimization property (no operator involved):

* the rotation of `givensT` has `c² + s² = 1`, `c a + s b = √(a² + b²) ≥ 0` (`> 0` for `b ≠ 0`)
  and `-s a + c b = 0` (`givensT_sq_add_sq`, `givensT_fst_mul_add`, `givensT_neg_snd_mul_add`,
  `givensT_diag_nonneg`, `givensT_diag_pos`), and `rotateT` stores `c² + s² = 1`, zeroes the
  subdiagonal entry, has the diagonal `√(a² + b²)` and keeps the norm of `g`
  (`rotateT_sq_add_sq`, `rotateT_subdiag`, `rotateT_diag`, `rotateT_diag_pos`,
  `rotateT_g_sq_add_sq`);
* a rotation as a change of basis: `rotCoef` rotates a coefficient function and `rotBasis` a basis
  at `(i, i + 1)`; for `c² + s² = 1` and `i + 1 ≤ n` they keep `Σ_{l ≤ n} aₗ • Uₗ`
  (`sum_rotCoef_smul_rotBasis`), the orthonormality (`OrthoUpTo.rotBasis`) and the span
  (`span_rotBasis_eq`);
* the iterated forms for the rotations `0, …, j - 1` of a pass (`rotCoefUpTo`, `rotBasisUpTo`,
  equal to `V` after the index `j`): `sum_rotCoefUpTo_smul_rotBasisUpTo`,
  `OrthoUpTo.rotBasisUpTo`, `span_rotBasisUpTo_eq`; and the pass of the mirror on a column,
  `applyRotationsT_col` (it is `rotCoefUpTo`), `applyRotationsT_of_ne` and
  `sum_applyRotationsT_smul_rotBasisUpTo` (the rotated column has the coefficients, in the rotated
  basis, of the same vector).

The invariant of the first cycle (for a step operator `B` with `A (M v) = B v` and `r₀ ≠ 0`, from
the zero storage started with `v₀ = r₀ / ‖r₀‖`, `g = ‖r₀‖ e₀`): `GmresInv B r₀ j s Ha` at the start
of step `j` holds the Arnoldi invariant of the basis on a ghost storage `Ha` run by `stepT B` in
parallel (the basis update of `gmresStepT` is `stepT`'s, `mgsT_fst_congr`), and, for the basis `U`
rotated by the stored rotations, `B v_c = Σ_{i ≤ c} H i c • Uᵢ` with `H c c > 0` (`c < j`) and
`r₀ = Σ_{i ≤ j} gᵢ • Uᵢ`; `GmresInv.ortho`, `GmresInv.span_eq`, `GmresInv.span_eq_krylov` give
the orthonormality of `U`, its span and the Krylov spaces. `gmresInv_init` starts it,
`GmresInv.stepFacts` is one step, and `GmresInv.step_none`, `GmresInv.step_converged`,
`GmresInv.step_breakdown` are its three outcomes; `GmresPost` is the state where the cycle stops
(`GmresInv.post`, `GmresPost.rel_breakdown`, `GmresPost.span_eq_krylov`), reached by every run of
the cycle (`cycleT_post`, `cycleT_first_post`).

The minimization: back substitution solves the triangular system (`backSolveT_spec`), so the
iterate `x₀ + Σ_{l < cols} y_l v_l` of the first cycle leaves the residual `Σ_{cols ≤ i ≤ t} gᵢ Uᵢ`,
orthogonal to `A K_steps`, and minimizes `‖b - A (x₀ + y)‖` over `K_steps` (`norm_res_le_of_orth`,
`GmresPost.minimizes`); without a restart within the run the result of `gmresT` is that of the
first cycle (`cycleT_steps`, `gmresOuterT_cases`, `gmresOuterT_first`), hence `gmresT_minimizes`.
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Krylov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open SciLean.Theory.LinearAlgebra.Schur (givensT)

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

/-! ### The facts about `givensT` -/

open SciLean.Theory.LinearAlgebra.Schur (scaledNorm_eq)

/-- For `(a, b) ≠ (0, 0)` (`max |a| |b| ≠ 0`) the rotation is `(a / r, b / r)`, `r = √(a² + b²)`.
Proof: routine (`scaledNorm_eq`). -/
theorem givensT_of_ne {a b : ℝ} (hm : max |a| |b| ≠ 0) :
    givensT a b = (a / Real.sqrt (a ^ 2 + b ^ 2), b / Real.sqrt (a ^ 2 + b ^ 2)) := by
  have hmpos : 0 < max |a| |b| :=
    lt_of_le_of_ne (le_trans (abs_nonneg a) (le_max_left _ _)) (Ne.symm hm)
  simp [givensT, hm, scaledNorm_eq a b hmpos]

/-- `givensT 0 0 = (1, 0)`.
Proof: routine. -/
theorem givensT_zero : givensT 0 0 = (1, 0) := by
  simp [givensT]

/-- `a² + b² > 0` for `(a, b) ≠ (0, 0)` in the form `max |a| |b| ≠ 0`.
Proof: routine (`nlinarith`). -/
theorem sq_add_sq_pos_of_max_ne {a b : ℝ} (hm : max |a| |b| ≠ 0) : 0 < a ^ 2 + b ^ 2 := by
  rcases lt_or_ge 0 (a ^ 2 + b ^ 2) with h | h
  · exact h
  · exfalso
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb] at hm

/-- The rotation of `givensT` has `c² + s² = 1`.
Proof: routine (`givensT_zero`; otherwise `(a / r)² + (b / r)² = (a² + b²) / r² = 1`). -/
theorem givensT_sq_add_sq (a b : ℝ) : (givensT a b).1 ^ 2 + (givensT a b).2 ^ 2 = 1 := by
  by_cases hm : max |a| |b| = 0
  · have ha : a = 0 := abs_nonpos_iff.mp (hm ▸ le_max_left _ _)
    have hb : b = 0 := abs_nonpos_iff.mp (hm ▸ le_max_right _ _)
    simp [ha, hb, givensT_zero]
  · have hab := sq_add_sq_pos_of_max_ne hm
    have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab
    rw [givensT_of_ne hm]
    simp only []
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hab.le, div_self hab.ne']

/-- The rotation of `givensT` maps `(a, b)` to `(√(a² + b²), 0)`: `c a + s b = √(a² + b²)`.
Proof: routine (`givensT_zero`; otherwise `(a² + b²) / r = r`). -/
theorem givensT_fst_mul_add (a b : ℝ) :
    (givensT a b).1 * a + (givensT a b).2 * b = Real.sqrt (a ^ 2 + b ^ 2) := by
  by_cases hm : max |a| |b| = 0
  · have ha : a = 0 := abs_nonpos_iff.mp (hm ▸ le_max_left _ _)
    have hb : b = 0 := abs_nonpos_iff.mp (hm ▸ le_max_right _ _)
    simp [ha, hb, givensT_zero]
  · have hab := sq_add_sq_pos_of_max_ne hm
    have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab
    rw [givensT_of_ne hm]
    simp only []
    have h2 : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
    field_simp
    linarith

/-- The new rotation zeroes the second entry: `-s a + c b = 0`.
Proof: routine (`givensT_zero`; otherwise `-(b / r) a + (a / r) b = 0`). -/
theorem givensT_neg_snd_mul_add (a b : ℝ) :
    -(givensT a b).2 * a + (givensT a b).1 * b = 0 := by
  by_cases hm : max |a| |b| = 0
  · have ha : a = 0 := abs_nonpos_iff.mp (hm ▸ le_max_left _ _)
    have hb : b = 0 := abs_nonpos_iff.mp (hm ▸ le_max_right _ _)
    simp [ha, hb, givensT_zero]
  · have hab := sq_add_sq_pos_of_max_ne hm
    have hr : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab
    rw [givensT_of_ne hm]
    simp only []
    field_simp
    ring

/-- The rotated diagonal entry is nonnegative: `c a + s b ≥ 0`.
Proof: routine (`givensT_fst_mul_add`, `Real.sqrt_nonneg`). -/
theorem givensT_diag_nonneg (a b : ℝ) : 0 ≤ (givensT a b).1 * a + (givensT a b).2 * b := by
  rw [givensT_fst_mul_add]
  exact Real.sqrt_nonneg _

/-- The rotated diagonal entry is positive when `b ≠ 0`: `c a + s b > 0`.
Proof: routine (`givensT_fst_mul_add`, `a² + b² ≥ b² > 0`). -/
theorem givensT_diag_pos {a b : ℝ} (hb : b ≠ 0) : 0 < (givensT a b).1 * a + (givensT a b).2 * b := by
  rw [givensT_fst_mul_add]
  exact Real.sqrt_pos.mpr (by positivity)

/-- The new rotation of `rotateT` zeroes the subdiagonal entry: the entry `(j + 1, j)` of the
returned storage is `0`.
Proof: routine (`setEntry`). -/
theorem rotateT_subdiag (j : ℕ) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) :
    (rotateT j H g cs sn).1 (j + 1) j = 0 := by
  simp [rotateT, setEntry]

/-- The rotated diagonal entry of `rotateT` is `√(H[j, j]² + H[j + 1, j]²)`, so `rⱼⱼ ≥ 0`.
Proof: routine (`givensT_fst_mul_add`). -/
theorem rotateT_diag (j : ℕ) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) :
    (rotateT j H g cs sn).1 j j = Real.sqrt (H j j ^ 2 + H (j + 1) j ^ 2) := by
  have := givensT_fst_mul_add (H j j) (H (j + 1) j)
  simp only [rotateT, setEntry]
  simpa using this

/-- The rotated diagonal entry of `rotateT` is positive when `H[j + 1, j] ≠ 0`.
Proof: routine (`rotateT_diag`). -/
theorem rotateT_diag_pos {j : ℕ} {H : ℕ → ℕ → ℝ} (g cs sn : ℕ → ℝ) (hb : H (j + 1) j ≠ 0) :
    0 < (rotateT j H g cs sn).1 j j := by
  rw [rotateT_diag]
  exact Real.sqrt_pos.mpr (by positivity)

/-- The new rotation is stored with `c² + s² = 1`: `cs[j]² + sn[j]² = 1` in the returned storage.
Proof: routine (`givensT_sq_add_sq`). -/
theorem rotateT_sq_add_sq (j : ℕ) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) :
    (rotateT j H g cs sn).2.2.1 j ^ 2 + (rotateT j H g cs sn).2.2.2 j ^ 2 = 1 := by
  have := givensT_sq_add_sq (H j j) (H (j + 1) j)
  simpa [rotateT] using this

/-- The rotation of the right-hand side keeps its norm: `g'[j]² + g'[j + 1]² = g[j]²`.
Proof: routine (`givensT_sq_add_sq`). -/
theorem rotateT_g_sq_add_sq (j : ℕ) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) :
    (rotateT j H g cs sn).2.1 j ^ 2 + (rotateT j H g cs sn).2.1 (j + 1) ^ 2 = g j ^ 2 := by
  have h := givensT_sq_add_sq (H j j) (H (j + 1) j)
  have hne : j + 1 ≠ j := Nat.succ_ne_self j
  simp only [rotateT, Function.update_self, Function.update_of_ne hne]
  nlinarith [h, sq_nonneg (g j)]

/-! ### A rotation as a change of basis -/

/-- The rotation of a coefficient function at the pair `(i, i + 1)`:
`(aᵢ, aᵢ₊₁) ↦ (c aᵢ + s aᵢ₊₁, -s aᵢ + c aᵢ₊₁)`, the other entries unchanged. It is the pass
`rotPassStepT` read on one column (`rotPassStepT_col`).
Proof: not applicable (definition). -/
def rotCoef (c s : ℝ) (i : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  Function.update (Function.update a i (c * a i + s * a (i + 1))) (i + 1)
    (-s * a i + c * a (i + 1))

/-- The rotation of a basis at the pair `(i, i + 1)`:
`(Uᵢ, Uᵢ₊₁) ↦ (c Uᵢ + s Uᵢ₊₁, -s Uᵢ + c Uᵢ₊₁)`, the other vectors unchanged.
Proof: not applicable (definition). -/
noncomputable def rotBasis (c s : ℝ) (i : ℕ) (U : ℕ → E) : ℕ → E :=
  Function.update (Function.update U i (c • U i + s • U (i + 1))) (i + 1)
    ((-s) • U i + c • U (i + 1))

/-- `rotCoef` away from the pair.
Proof: routine (`Function.update_of_ne`). -/
theorem rotCoef_of_ne {c s : ℝ} {i l : ℕ} (a : ℕ → ℝ) (h1 : l ≠ i) (h2 : l ≠ i + 1) :
    rotCoef c s i a l = a l := by
  simp [rotCoef, Function.update_of_ne h1, Function.update_of_ne h2]

/-- `rotBasis` away from the pair.
Proof: routine (`Function.update_of_ne`). -/
theorem rotBasis_of_ne {c s : ℝ} {i l : ℕ} (U : ℕ → E) (h1 : l ≠ i) (h2 : l ≠ i + 1) :
    rotBasis c s i U l = U l := by
  simp [rotBasis, Function.update_of_ne h1, Function.update_of_ne h2]

/-- The entries `i` and `i + 1` of `rotBasis`.
Proof: routine (`Function.update_self`, `Function.update_of_ne`). -/
theorem rotBasis_fst (c s : ℝ) (i : ℕ) (U : ℕ → E) :
    rotBasis c s i U i = c • U i + s • U (i + 1) := by
  simp [rotBasis]

/-- The entries `i` and `i + 1` of `rotBasis`.
Proof: routine (`Function.update_self`). -/
theorem rotBasis_snd (c s : ℝ) (i : ℕ) (U : ℕ → E) :
    rotBasis c s i U (i + 1) = (-s) • U i + c • U (i + 1) := by
  simp [rotBasis]

/-- The entries `i` and `i + 1` of `rotCoef`.
Proof: routine (`Function.update_self`, `Function.update_of_ne`). -/
theorem rotCoef_fst (c s : ℝ) (i : ℕ) (a : ℕ → ℝ) :
    rotCoef c s i a i = c * a i + s * a (i + 1) := by
  simp [rotCoef]

/-- The entries `i` and `i + 1` of `rotCoef`.
Proof: routine (`Function.update_self`). -/
theorem rotCoef_snd (c s : ℝ) (i : ℕ) (a : ℕ → ℝ) :
    rotCoef c s i a (i + 1) = -s * a i + c * a (i + 1) := by
  simp [rotCoef]

/-- A sum over `range (n + 1)` with the pair `i, i + 1 ≤ n` split off.
Proof: routine (`Finset.add_sum_erase` twice). -/
theorem sum_range_pair {M : Type*} [AddCommMonoid M] (g : ℕ → M) {i n : ℕ} (hi : i + 1 ≤ n) :
    ∑ l ∈ Finset.range (n + 1), g l =
      g i + g (i + 1) + ∑ l ∈ ((Finset.range (n + 1)).erase i).erase (i + 1), g l := by
  have h1 : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have h2 : i + 1 ∈ (Finset.range (n + 1)).erase i :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ g h1, ← Finset.add_sum_erase _ g h2, add_assoc]

/-- **A rotation keeps the combination**: for `c² + s² = 1` and `i + 1 ≤ n`,
`Σ_{l ≤ n} a'ₗ • U'ₗ = Σ_{l ≤ n} aₗ • Uₗ`, where `a'` is `a` and `U'` is `U` rotated at `(i, i + 1)`.
Proof: routine (`sum_range_pair`; the entries off the pair are unchanged, and on the pair
`(c a + s a₊)(c U + s U₊) + (-s a + c a₊)(-s U + c U₊) = a U + a₊ U₊` by `c² + s² = 1`). -/
theorem sum_rotCoef_smul_rotBasis {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {i n : ℕ}
    (hi : i + 1 ≤ n) (a : ℕ → ℝ) (U : ℕ → E) :
    ∑ l ∈ Finset.range (n + 1), rotCoef c s i a l • rotBasis c s i U l =
      ∑ l ∈ Finset.range (n + 1), a l • U l := by
  rw [sum_range_pair _ hi, sum_range_pair (fun l => a l • U l) hi]
  congr 1
  · rw [rotCoef_fst, rotCoef_snd, rotBasis_fst, rotBasis_snd]
    have e1 : (c * a i + s * a (i + 1)) * c + (-s * a i + c * a (i + 1)) * (-s) = a i := by
      linear_combination a i * hcs
    have e2 : (c * a i + s * a (i + 1)) * s + (-s * a i + c * a (i + 1)) * c = a (i + 1) := by
      linear_combination a (i + 1) * hcs
    calc (c * a i + s * a (i + 1)) • (c • U i + s • U (i + 1)) +
          (-s * a i + c * a (i + 1)) • ((-s) • U i + c • U (i + 1))
        = ((c * a i + s * a (i + 1)) * c + (-s * a i + c * a (i + 1)) * (-s)) • U i +
          ((c * a i + s * a (i + 1)) * s + (-s * a i + c * a (i + 1)) * c) • U (i + 1) := by
          module
      _ = a i • U i + a (i + 1) • U (i + 1) := by rw [e1, e2]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_erase.mp hl
    have hl'' := Finset.mem_erase.mp hl'.2
    rw [rotCoef_of_ne a hl''.1 hl'.1, rotBasis_of_ne U hl''.1 hl'.1]

/-- A rotation keeps orthonormality of `U₀, …, Uₙ` (`c² + s² = 1`, `i + 1 ≤ n`).
Proof: medium (the rotated pair has `⟪U'ᵢ, U'ᵢ⟫ = c² + s² = 1`, `⟪U'ᵢ, U'ᵢ₊₁⟫ = -c s + s c = 0`,
`⟪U'ᵢ₊₁, U'ᵢ₊₁⟫ = s² + c² = 1`; against an unchanged vector both are `0`). -/
theorem OrthoUpTo.rotBasis {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {i n : ℕ} (hi : i + 1 ≤ n)
    {U : ℕ → E} (hU : OrthoUpTo n U) : OrthoUpTo n (rotBasis c s i U) := by
  intro a b ha hb
  have hii := hU i i (by omega) (by omega)
  have hjj := hU (i + 1) (i + 1) (by omega) hi
  have hij := hU i (i + 1) (by omega) hi
  have hji := hU (i + 1) i hi (by omega)
  rw [if_pos' rfl] at hii hjj
  rw [if_neg' (by omega)] at hij hji
  by_cases ha1 : a = i
  · subst ha1
    by_cases hb1 : b = a
    · subst hb1
      rw [rotBasis_fst]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hii, hjj, hij, hji, ↓reduceIte]
      linear_combination hcs
    · by_cases hb2 : b = a + 1
      · subst hb2
        rw [rotBasis_fst, rotBasis_snd, if_neg' (by omega)]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hii, hjj, hij, hji]
        ring
      · rw [rotBasis_fst, rotBasis_of_ne U hb1 hb2, if_neg' (Ne.symm hb1)]
        simp only [inner_add_left, real_inner_smul_left, hU a b (by omega) hb, if_neg' (Ne.symm hb1),
          hU (a + 1) b hi hb, if_neg' (Ne.symm hb2)]
        ring
  · by_cases ha2 : a = i + 1
    · subst ha2
      by_cases hb1 : b = i
      · subst hb1
        rw [rotBasis_snd, rotBasis_fst, if_neg' (by omega)]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hii, hjj, hij, hji]
        ring
      · by_cases hb2 : b = i + 1
        · subst hb2
          rw [rotBasis_snd, if_pos' rfl]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            hii, hjj, hij, hji, neg_mul, mul_neg, neg_neg]
          linear_combination hcs
        · rw [rotBasis_snd, rotBasis_of_ne U hb1 hb2, if_neg' (Ne.symm hb2)]
          simp only [inner_add_left, real_inner_smul_left, hU i b (by omega) hb, if_neg' (Ne.symm hb1),
            hU (i + 1) b hi hb, if_neg' (Ne.symm hb2)]
          ring
    · by_cases hb1 : b = i
      · subst hb1
        rw [rotBasis_of_ne U ha1 ha2, rotBasis_fst, if_neg' ha1]
        simp only [inner_add_right, real_inner_smul_right, hU a b ha (by omega), if_neg' ha1,
          hU a (b + 1) ha hi, if_neg' ha2]
        ring
      · by_cases hb2 : b = i + 1
        · subst hb2
          rw [rotBasis_of_ne U ha1 ha2, rotBasis_snd, if_neg' ha2]
          simp only [inner_add_right, real_inner_smul_right, hU a i ha (by omega), if_neg' ha1,
            hU a (i + 1) ha hi, if_neg' ha2]
          ring
        · rw [rotBasis_of_ne U ha1 ha2, rotBasis_of_ne U hb1 hb2]
          exact hU a b ha hb

/-- A rotation maps the span of `U₀, …, Uₙ` into itself.
Proof: routine (the rotated vectors are combinations of `Uᵢ`, `Uᵢ₊₁`). -/
theorem span_rotBasis_le (c s : ℝ) {i n : ℕ} (hi : i + 1 ≤ n) (U : ℕ → E) :
    Submodule.span ℝ (rotBasis c s i U '' Set.Iic n) ≤ Submodule.span ℝ (U '' Set.Iic n) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  have hl' : l ≤ n := hl
  have hUi : U i ∈ Submodule.span ℝ (U '' Set.Iic n) :=
    Submodule.subset_span ⟨i, show i ≤ n by omega, rfl⟩
  have hUj : U (i + 1) ∈ Submodule.span ℝ (U '' Set.Iic n) :=
    Submodule.subset_span ⟨i + 1, hi, rfl⟩
  by_cases h1 : l = i
  · subst h1
    rw [rotBasis_fst]
    exact add_mem (Submodule.smul_mem _ _ hUi) (Submodule.smul_mem _ _ hUj)
  · by_cases h2 : l = i + 1
    · subst h2
      rw [rotBasis_snd]
      exact add_mem (Submodule.smul_mem _ _ hUi) (Submodule.smul_mem _ _ hUj)
    · rw [rotBasis_of_ne U h1 h2]
      exact Submodule.subset_span ⟨l, hl', rfl⟩

/-- Rotating by `(c, -s)` undoes the rotation by `(c, s)` when `c² + s² = 1`.
Proof: routine (entrywise; `(c² + s²) Uᵢ = Uᵢ`). -/
theorem rotBasis_rotBasis_neg {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (i : ℕ) (U : ℕ → E) :
    rotBasis c (-s) i (rotBasis c s i U) = U := by
  funext l
  by_cases h1 : l = i
  · subst h1
    rw [rotBasis_fst, rotBasis_fst, rotBasis_snd]
    have : c • (c • U l + s • U (l + 1)) + (-s) • ((-s) • U l + c • U (l + 1)) =
        (c ^ 2 + s ^ 2) • U l := by module
    rw [this, hcs, one_smul]
  · by_cases h2 : l = i + 1
    · subst h2
      rw [rotBasis_snd, rotBasis_fst, rotBasis_snd]
      have : (-(-s)) • (c • U i + s • U (i + 1)) + c • ((-s) • U i + c • U (i + 1)) =
          (c ^ 2 + s ^ 2) • U (i + 1) := by module
      rw [this, hcs, one_smul]
    · rw [rotBasis_of_ne _ h1 h2, rotBasis_of_ne _ h1 h2]

/-- A rotation keeps the span of `U₀, …, Uₙ` (`c² + s² = 1`, `i + 1 ≤ n`).
Proof: routine (`span_rotBasis_le` and the inverse rotation `rotBasis_rotBasis_neg`). -/
theorem span_rotBasis_eq {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {i n : ℕ} (hi : i + 1 ≤ n)
    (U : ℕ → E) :
    Submodule.span ℝ (rotBasis c s i U '' Set.Iic n) = Submodule.span ℝ (U '' Set.Iic n) := by
  refine le_antisymm (span_rotBasis_le c s hi U) ?_
  have := span_rotBasis_le c (-s) hi (rotBasis c s i U)
  rwa [rotBasis_rotBasis_neg hcs] at this

/-! ### The rotations `0, …, j - 1` of a pass -/

/-- The coefficient function rotated by the rotations `0, …, j - 1` with the stored `cs`, `sn`,
in this order: the column of `applyRotationsT` (`applyRotationsT_col`).
Proof: not applicable (definition). -/
def rotCoefUpTo (cs sn : ℕ → ℝ) (j : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  (List.range j).foldl (fun a i => rotCoef (cs i) (sn i) i a) a

/-- The basis rotated by the rotations `0, …, j - 1` with the stored `cs`, `sn`, in this order.
Proof: not applicable (definition). -/
noncomputable def rotBasisUpTo (cs sn : ℕ → ℝ) (j : ℕ) (V : ℕ → E) : ℕ → E :=
  (List.range j).foldl (fun U i => rotBasis (cs i) (sn i) i U) V

/-- One more rotation.
Proof: routine (`List.range_succ`). -/
theorem rotCoefUpTo_succ (cs sn : ℕ → ℝ) (j : ℕ) (a : ℕ → ℝ) :
    rotCoefUpTo cs sn (j + 1) a = rotCoef (cs j) (sn j) j (rotCoefUpTo cs sn j a) := by
  simp [rotCoefUpTo, List.range_succ, List.foldl_append]

/-- One more rotation.
Proof: routine (`List.range_succ`). -/
theorem rotBasisUpTo_succ (cs sn : ℕ → ℝ) (j : ℕ) (V : ℕ → E) :
    rotBasisUpTo cs sn (j + 1) V = rotBasis (cs j) (sn j) j (rotBasisUpTo cs sn j V) := by
  simp [rotBasisUpTo, List.range_succ, List.foldl_append]

/-- The rotated basis agrees with `V` after the index `j`: the rotations `0, …, j - 1` touch the
pairs `(i, i + 1)` with `i + 1 ≤ j`.
Proof: routine (induction on `j`). -/
theorem rotBasisUpTo_of_gt (cs sn : ℕ → ℝ) (V : ℕ → E) :
    ∀ (j l : ℕ), j < l → rotBasisUpTo cs sn j V l = V l := by
  intro j
  induction j with
  | zero => intro l _; rfl
  | succ j ih =>
    intro l hl
    rw [rotBasisUpTo_succ, rotBasis_of_ne _ (by omega) (by omega)]
    exact ih l (by omega)

/-- The rotated coefficients agree with `a` after the index `j`.
Proof: routine (induction on `j`). -/
theorem rotCoefUpTo_of_gt (cs sn : ℕ → ℝ) (a : ℕ → ℝ) :
    ∀ (j l : ℕ), j < l → rotCoefUpTo cs sn j a l = a l := by
  intro j
  induction j with
  | zero => intro l _; rfl
  | succ j ih =>
    intro l hl
    rw [rotCoefUpTo_succ, rotCoef_of_ne _ (by omega) (by omega)]
    exact ih l (by omega)

/-- **The pass keeps the combination**: for rotations with `cᵢ² + sᵢ² = 1` (`i < j`) and `j ≤ n`,
`Σ_{l ≤ n} (rotated a)ₗ • (rotated V)ₗ = Σ_{l ≤ n} aₗ • Vₗ`.
Proof: routine (induction on `j`; `sum_rotCoef_smul_rotBasis` for the last rotation). -/
theorem sum_rotCoefUpTo_smul_rotBasisUpTo {cs sn : ℕ → ℝ} {n : ℕ} (a : ℕ → ℝ) (V : ℕ → E) :
    ∀ j : ℕ, (∀ i, i < j → cs i ^ 2 + sn i ^ 2 = 1) → j ≤ n →
      ∑ l ∈ Finset.range (n + 1), rotCoefUpTo cs sn j a l • rotBasisUpTo cs sn j V l =
        ∑ l ∈ Finset.range (n + 1), a l • V l := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro hcs hj
    rw [rotCoefUpTo_succ, rotBasisUpTo_succ,
      sum_rotCoef_smul_rotBasis (hcs j (Nat.lt_succ_self j)) (by omega)]
    exact ih (fun i hi => hcs i (by omega)) (by omega)

/-- The basis rotated by the pass is orthonormal when `V` is: `OrthoUpTo n V` and `j ≤ n` give
`OrthoUpTo n (rotBasisUpTo cs sn j V)`.
Proof: routine (induction on `j`; `OrthoUpTo.rotBasis`). -/
theorem OrthoUpTo.rotBasisUpTo {cs sn : ℕ → ℝ} {n : ℕ} {V : ℕ → E} (hV : OrthoUpTo n V) :
    ∀ j : ℕ, (∀ i, i < j → cs i ^ 2 + sn i ^ 2 = 1) → j ≤ n →
      OrthoUpTo n (rotBasisUpTo cs sn j V) := by
  intro j
  induction j with
  | zero => intro _ _; exact hV
  | succ j ih =>
    intro hcs hj
    rw [rotBasisUpTo_succ]
    exact (ih (fun i hi => hcs i (by omega)) (by omega)).rotBasis (hcs j (Nat.lt_succ_self j))
      (by omega)

/-- The basis rotated by the pass spans the same space.
Proof: routine (induction on `j`; `span_rotBasis_eq`). -/
theorem span_rotBasisUpTo_eq {cs sn : ℕ → ℝ} {n : ℕ} (V : ℕ → E) :
    ∀ j : ℕ, (∀ i, i < j → cs i ^ 2 + sn i ^ 2 = 1) → j ≤ n →
      Submodule.span ℝ (rotBasisUpTo cs sn j V '' Set.Iic n) =
        Submodule.span ℝ (V '' Set.Iic n) := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro hcs hj
    rw [rotBasisUpTo_succ, span_rotBasis_eq (hcs j (Nat.lt_succ_self j)) (by omega)]
    exact ih (fun i hi => hcs i (by omega)) (by omega)

/-! ### The pass of the mirror on a column -/

/-- One pass `rotPassStepT` of the mirror read on the column `j` is `rotCoef` of the column.
Proof: routine (`setEntry`, `Function.update_apply`). -/
theorem rotPassStepT_col (j : ℕ) (cs sn : ℕ → ℝ) (H : ℕ → ℕ → ℝ) (i : ℕ) :
    (fun r => rotPassStepT j cs sn H i r j) = rotCoef (cs i) (sn i) i (fun r => H r j) := by
  funext r
  simp only [rotPassStepT, setEntry, rotCoef, Function.update_apply, and_true]

/-- The pass does not touch the other columns.
Proof: routine (`setEntry`). -/
theorem rotPassStepT_of_ne {j j' : ℕ} (h : j' ≠ j) (cs sn : ℕ → ℝ) (H : ℕ → ℕ → ℝ) (i r : ℕ) :
    rotPassStepT j cs sn H i r j' = H r j' := by
  simp [rotPassStepT, setEntry, h]

/-- The column `j` of the whole pass `applyRotationsT` is `rotCoefUpTo` of the column.
Proof: routine (induction on the number of rotations, `rotPassStepT_col`). -/
theorem applyRotationsT_col (j : ℕ) (cs sn : ℕ → ℝ) (H : ℕ → ℕ → ℝ) :
    (fun r => applyRotationsT j cs sn H r j) = rotCoefUpTo cs sn j (fun r => H r j) := by
  unfold applyRotationsT rotCoefUpTo
  have key : ∀ l : ℕ, (fun r => (List.range l).foldl (rotPassStepT j cs sn) H r j) =
      (List.range l).foldl (fun a i => rotCoef (cs i) (sn i) i a) (fun r => H r j) := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ← ih]
      exact rotPassStepT_col j cs sn _ l
  exact key j

/-- The pass does not change the other columns.
Proof: routine (induction on the number of rotations, `rotPassStepT_of_ne`). -/
theorem applyRotationsT_of_ne {j j' : ℕ} (h : j' ≠ j) (cs sn : ℕ → ℝ) (H : ℕ → ℕ → ℝ) (r : ℕ) :
    applyRotationsT j cs sn H r j' = H r j' := by
  unfold applyRotationsT
  have key : ∀ l : ℕ, (List.range l).foldl (rotPassStepT j cs sn) H r j' = H r j' := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        rotPassStepT_of_ne h, ih]
  exact key j

/-- A column with entries only in rows `≤ j + 1` keeps this shape under the pass.
Proof: routine (`rotCoefUpTo_of_gt`). -/
theorem applyRotationsT_col_zero {j : ℕ} (cs sn : ℕ → ℝ) (H : ℕ → ℕ → ℝ)
    (hz : ∀ r, j + 1 < r → H r j = 0) (r : ℕ) (hr : j + 1 < r) :
    applyRotationsT j cs sn H r j = 0 := by
  have := congrFun (applyRotationsT_col j cs sn H) r
  rw [this, rotCoefUpTo_of_gt cs sn _ j r (by omega)]
  exact hz r hr

/-- **The rotation pass of the mirror gives the coefficients in the rotated basis**: for rotations
`cs i`, `sn i` with `cᵢ² + sᵢ² = 1` (`i < j`), `j ≤ n` and any storage `H`, the column `j` of
`applyRotationsT j cs sn H` has the coefficients, in the basis `rotBasisUpTo cs sn j V`, of the same
vector `Σ_{r ≤ n} H[r, j] • Vᵣ` as the column of `H` in `V`; for a column with entries only in rows
`≤ j + 1` take `n = j + 1`.
Proof: routine (`applyRotationsT_col`, `sum_rotCoefUpTo_smul_rotBasisUpTo`). -/
theorem sum_applyRotationsT_smul_rotBasisUpTo {j n : ℕ} {cs sn : ℕ → ℝ}
    (hcs : ∀ i, i < j → cs i ^ 2 + sn i ^ 2 = 1) (hj : j ≤ n) (H : ℕ → ℕ → ℝ) (V : ℕ → E) :
    ∑ r ∈ Finset.range (n + 1), applyRotationsT j cs sn H r j • rotBasisUpTo cs sn j V r =
      ∑ r ∈ Finset.range (n + 1), H r j • V r := by
  have hc := applyRotationsT_col j cs sn H
  have : ∀ r, applyRotationsT j cs sn H r j = rotCoefUpTo cs sn j (fun r => H r j) r :=
    fun r => congrFun hc r
  simp only [this]
  exact sum_rotCoefUpTo_smul_rotBasisUpTo (fun r => H r j) V j hcs hj

/-! ### Helpers for the invariant of the first cycle -/

/-- The rotated basis depends only on the rotations `0, …, j - 1`.
Proof: routine (induction on `j`). -/
theorem rotBasisUpTo_congr_rot {cs sn cs' sn' : ℕ → ℝ} (V : ℕ → E) :
    ∀ j : ℕ, (∀ i, i < j → cs i = cs' i ∧ sn i = sn' i) →
      rotBasisUpTo cs sn j V = rotBasisUpTo cs' sn' j V := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [rotBasisUpTo_succ, rotBasisUpTo_succ, ih (fun i hi => h i (by omega)),
      (h j (Nat.lt_succ_self j)).1, (h j (Nat.lt_succ_self j)).2]

/-- The rotated basis on the indices `≤ n` depends only on the vectors with indices `≤ n`, for
`j ≤ n` rotations.
Proof: routine (induction on `j`; a rotation at `(i, i + 1)`, `i + 1 ≤ n`, reads indices `≤ n`). -/
theorem rotBasisUpTo_congr_vec (cs sn : ℕ → ℝ) {n : ℕ} {V V' : ℕ → E}
    (hV : ∀ l, l ≤ n → V l = V' l) :
    ∀ j : ℕ, j ≤ n → ∀ l, l ≤ n → rotBasisUpTo cs sn j V l = rotBasisUpTo cs sn j V' l := by
  intro j
  induction j with
  | zero => intro _ l hl; exact hV l hl
  | succ j ih =>
    intro hj l hl
    rw [rotBasisUpTo_succ, rotBasisUpTo_succ]
    simp only [rotBasis, Function.update_apply]
    rw [ih (by omega) l hl, ih (by omega) j (by omega), ih (by omega) (j + 1) (by omega)]

/-- A last rotation with `s = 0` and `c² = 1` at the pair `(n, n + 1)` only scales `Uₙ` by `c`.
Proof: routine (`rotBasis_fst`, `rotBasis_of_ne`). -/
theorem rotBasis_last_apply {c : ℝ} {n : ℕ} (U : ℕ → E) {l : ℕ} (hl : l ≤ n) :
    rotBasis c 0 n U l = (if l = n then c else 1) • U l := by
  by_cases h : l = n
  · subst h
    rw [rotBasis_fst, if_pos' rfl, zero_smul, add_zero]
  · rw [rotBasis_of_ne U h (by omega), if_neg' h, one_smul]

/-- A last rotation with `s = 0` and `c² = 1` keeps the orthonormality of `U₀, …, Uₙ`.
Proof: routine (`rotBasis_last_apply`; `c² = 1`). -/
theorem orthoUpTo_rotBasis_last {c : ℝ} (hc : c ^ 2 = 1) {n : ℕ} {U : ℕ → E}
    (hU : OrthoUpTo n U) : OrthoUpTo n (rotBasis c 0 n U) := by
  intro a b ha hb
  rw [rotBasis_last_apply U ha, rotBasis_last_apply U hb, real_inner_smul_left,
    real_inner_smul_right, hU a b ha hb]
  by_cases hab : a = b
  · subst hab
    split_ifs <;> nlinarith [hc]
  · simp [hab]

/-- A last rotation with `s = 0` and `c² = 1` keeps the span of `U₀, …, Uₙ`.
Proof: routine (`rotBasis_last_apply`; `c ≠ 0`). -/
theorem span_rotBasis_last {c : ℝ} (hc : c ^ 2 = 1) (n : ℕ) (U : ℕ → E) :
    Submodule.span ℝ (rotBasis c 0 n U '' Set.Iic n) = Submodule.span ℝ (U '' Set.Iic n) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, hl, rfl⟩
    rw [rotBasis_last_apply U hl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · rintro _ ⟨l, hl, rfl⟩
    have hk : (if l = n then c else 1) ≠ 0 := by split_ifs <;> simp [hc0]
    have : U l = (if l = n then c else 1)⁻¹ • rotBasis c 0 n U l := by
      rw [rotBasis_last_apply U hl, smul_smul, inv_mul_cancel₀ hk, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)

/-- The rotation of `(a, 0)` has `s = 0`.
Proof: routine (`givensT_zero`, `givensT_of_ne`). -/
theorem givensT_snd_zero (a : ℝ) : (givensT a 0).2 = 0 := by
  by_cases hm : max |a| |(0 : ℝ)| = 0
  · have ha : a = 0 := by simpa using hm
    rw [ha, givensT_zero]
  · rw [givensT_of_ne hm]
    simp

/-- The rotation of `(a, 0)` has `c² = 1`.
Proof: routine (`givensT_sq_add_sq`, `givensT_snd_zero`). -/
theorem givensT_fst_sq_zero (a : ℝ) : (givensT a 0).1 ^ 2 = 1 := by
  have := givensT_sq_add_sq a 0
  rw [givensT_snd_zero] at this
  simpa using this

/-- The column `j` of the storage returned by `rotateT` is the rotation `rotCoef c s j` of the
column, with `(c, s) = givensT H[j, j] H[j + 1, j]`.
Proof: routine (`setEntry`; the entry `(j + 1, j)` by `givensT_neg_snd_mul_add`). -/
theorem rotateT_col (j : ℕ) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) :
    (fun r => (rotateT j H g cs sn).1 r j) =
      rotCoef (givensT (H j j) (H (j + 1) j)).1 (givensT (H j j) (H (j + 1) j)).2 j
        (fun r => H r j) := by
  funext r
  have h0 := givensT_neg_snd_mul_add (H j j) (H (j + 1) j)
  simp only [rotateT, setEntry, rotCoef, Function.update_apply, and_true]
  split_ifs <;> linarith

/-- `rotateT` does not change the other columns.
Proof: routine (`setEntry`). -/
theorem rotateT_of_ne {j b : ℕ} (hb : b ≠ j) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) (a : ℕ) :
    (rotateT j H g cs sn).1 a b = H a b := by
  simp [rotateT, setEntry, hb]

/-- The rotations stored by `rotateT`.
Proof: routine (unfold). -/
theorem rotateT_cs (j : ℕ) (H : ℕ → ℕ → ℝ) (g cs sn : ℕ → ℝ) :
    (rotateT j H g cs sn).2.2.1 = Function.update cs j (givensT (H j j) (H (j + 1) j)).1 ∧
      (rotateT j H g cs sn).2.2.2 = Function.update sn j (givensT (H j j) (H (j + 1) j)).2 :=
  ⟨rfl, rfl⟩

/-- The right-hand side returned by `rotateT` is the rotation `rotCoef c s j` of `g` when
`g[j + 1] = 0`.
Proof: routine (`Function.update_apply`). -/
theorem rotateT_g {j : ℕ} (H : ℕ → ℕ → ℝ) {g : ℕ → ℝ} (cs sn : ℕ → ℝ) (hg : g (j + 1) = 0) :
    (rotateT j H g cs sn).2.1 =
      rotCoef (givensT (H j j) (H (j + 1) j)).1 (givensT (H j j) (H (j + 1) j)).2 j g := by
  funext r
  simp only [rotateT, rotCoef, Function.update_apply, hg]
  split_ifs <;> first | omega | ring

/-! ### The pieces of a step -/

/-- The Gram–Schmidt result `w` of step `j` of `gmresStepT`.
Proof: not applicable (definition). -/
noncomputable def stepW (A M : E → E) (j : ℕ) (s : GMRESStoreT E) : E :=
  (mgsT j s.basis (A (M (s.basis j))) s.h).1

/-- The storage of step `j` before the rotations: the Gram–Schmidt coefficients and `‖w‖` at
`(j + 1, j)`.
Proof: not applicable (definition). -/
noncomputable def stepH1 (A M : E → E) (j : ℕ) (s : GMRESStoreT E) : ℕ → ℕ → ℝ :=
  setEntry (mgsT j s.basis (A (M (s.basis j))) s.h).2 (j + 1) j ‖stepW A M j s‖

/-- The storage of step `j` after the earlier rotations.
Proof: not applicable (definition). -/
noncomputable def stepH2 (A M : E → E) (j : ℕ) (s : GMRESStoreT E) : ℕ → ℕ → ℝ :=
  applyRotationsT j s.cs s.sn (stepH1 A M j s)

/-- `gmresStepT` in terms of its pieces.
Proof: routine (unfold, case split on the test). -/
theorem gmresStepT_eq (A M : E → E) (j : ℕ) (s : GMRESStoreT E) :
    gmresStepT A M j s =
      (⟨if ‖stepW A M j s‖ = 0 then s.basis
          else Function.update s.basis (j + 1) ((1 / ‖stepW A M j s‖) • stepW A M j s),
        (rotateT j (stepH2 A M j s) s.g s.cs s.sn).1,
        (rotateT j (stepH2 A M j s) s.g s.cs s.sn).2.2.1,
        (rotateT j (stepH2 A M j s) s.g s.cs s.sn).2.2.2,
        (rotateT j (stepH2 A M j s) s.g s.cs s.sn).2.1⟩,
       if ‖stepW A M j s‖ = 0 then
         some (if (rotateT j (stepH2 A M j s) s.g s.cs s.sn).1 j j = 0 then CGOutcome.breakdown
           else CGOutcome.converged)
       else none) := by
  by_cases h : ‖stepW A M j s‖ = 0
  · simp only [stepW] at h
    simp only [gmresStepT, stepW, stepH2, stepH1, h, ↓reduceIte]
  · simp only [stepW] at h
    simp only [gmresStepT, stepW, stepH2, stepH1, h, ↓reduceIte]

/-- A step never reports `maxIter`.
Proof: routine (`gmresStepT_eq`). -/
theorem gmresStepT_snd_ne_maxIter (A M : E → E) (j : ℕ) (s : GMRESStoreT E) :
    (gmresStepT A M j s).2 ≠ some .maxIter := by
  rw [gmresStepT_eq]
  split_ifs <;> simp

/-! ### The invariant of the first cycle -/

/-- **The invariant of the first GMRES cycle** at the start of step `j`, for the step operator `B`
(`v ↦ A (M v)`), the initial residual `r₀` and a ghost Arnoldi storage `Ha`; with
`U = rotBasisUpTo s.cs s.sn j s.basis` the basis rotated by the rotations `0, …, j - 1`:
(a) the Arnoldi invariant of the basis on the ghost storage and `v₀ = r₀ / ‖r₀‖`; the storage
columns from `j` on are zero and the stored rotations have `cᵢ² + sᵢ² = 1`; (c) for `c < j`,
`B v_c = Σ_{i ≤ c} H i c • Uᵢ` with `H` upper triangular in these columns and `H c c > 0`; (d)
`r₀ = Σ_{i ≤ j} gᵢ • Uᵢ`, with `gᵢ = 0` for `i > j`. The orthonormality and the span of
`U₀, …, Uⱼ` (b) follow (`GmresInv.ortho`, `GmresInv.span_eq`).
Proof: not applicable (definition). -/
structure GmresInv (B : E → E) (r₀ : E) (j : ℕ) (s : GMRESStoreT E) (Ha : ℕ → ℕ → ℝ) :
    Prop where
  /-- The Arnoldi invariant of the basis on the ghost storage. -/
  arnoldi : ArnoldiInv B j s.basis Ha
  /-- `v₀ = r₀ / ‖r₀‖`. -/
  basis_zero : s.basis 0 = (1 / ‖r₀‖) • r₀
  /-- The storage columns from `j` on are zero. -/
  col_zero : ∀ a b, j ≤ b → s.h a b = 0
  /-- The stored rotations are rotations. -/
  rot_norm : ∀ i, i < j → s.cs i ^ 2 + s.sn i ^ 2 = 1
  /-- `B v_c = Σ_{i ≤ c} H i c • Uᵢ` for `c < j`. -/
  rel : ∀ c, c < j →
    B (s.basis c) = ∑ i ∈ Finset.range (c + 1), s.h i c • rotBasisUpTo s.cs s.sn j s.basis i
  /-- The written columns are upper triangular. -/
  tri : ∀ a c, c < j → c < a → s.h a c = 0
  /-- The diagonal entries of the written columns are positive. -/
  diag_pos : ∀ c, c < j → 0 < s.h c c
  /-- `gᵢ = 0` for `i > j`. -/
  g_zero : ∀ i, j < i → s.g i = 0
  /-- `r₀ = Σ_{i ≤ j} gᵢ • Uᵢ`. -/
  res : r₀ = ∑ i ∈ Finset.range (j + 1), s.g i • rotBasisUpTo s.cs s.sn j s.basis i

/-- **The state where the first cycle stops**, after `steps` steps with `cols` solution columns;
`t` is the index of the last basis vector (`t = steps` after a continuing step or without a step,
`t = steps - 1` after a lucky breakdown); `U = rotBasisUpTo st.cs st.sn steps st.basis`. The
Arnoldi part with `v₀ = r₀ / ‖r₀‖`; `B v_l = Σ_{i ≤ l} H i l • Uᵢ` for `l < steps`, `l ≤ t`, with
`H` upper triangular there, `H l l > 0` for `l < cols` and, if `cols ≤ t < steps` (a breakdown with
`r_tt = 0`), `H t t = 0`; `U₀, …, U_t` orthonormal with the span of `v₀, …, v_t`;
`r₀ = Σ_{i ≤ t} gᵢ • Uᵢ` and `gᵢ = 0` for `t < i ≤ steps`.
Proof: not applicable (definition). -/
structure GmresPost (B : E → E) (r₀ : E) (st : GMRESStoreT E) (steps cols t : ℕ) : Prop where
  /-- The Arnoldi shape of the basis on some ghost storage. -/
  arnoldi : ∃ Ha, ArnoldiPost B steps t st.basis Ha
  /-- `v₀ = r₀ / ‖r₀‖`. -/
  basis_zero : st.basis 0 = (1 / ‖r₀‖) • r₀
  /-- `t ≤ steps`. -/
  t_le : t ≤ steps
  /-- `steps ≤ t + 1`. -/
  steps_le : steps ≤ t + 1
  /-- `cols ≤ steps`. -/
  cols_le : cols ≤ steps
  /-- `t ≤ cols`. -/
  t_le_cols : t ≤ cols
  /-- `B v_l = Σ_{i ≤ l} H i l • Uᵢ` for `l < steps`, `l ≤ t`. -/
  rel : ∀ l, l < steps → l ≤ t →
    B (st.basis l) =
      ∑ i ∈ Finset.range (l + 1), st.h i l • rotBasisUpTo st.cs st.sn steps st.basis i
  /-- The written columns are upper triangular. -/
  tri : ∀ a l, l < steps → l < a → st.h a l = 0
  /-- The diagonal entries of the solution columns are positive. -/
  diag_pos : ∀ l, l < cols → 0 < st.h l l
  /-- At a breakdown with `r_tt = 0` the last diagonal entry is zero. -/
  diag_zero : cols ≤ t → t < steps → st.h t t = 0
  /-- `gᵢ = 0` for `t < i ≤ steps`. -/
  g_zero : ∀ i, t < i → i ≤ steps → st.g i = 0
  /-- `U₀, …, U_t` are orthonormal. -/
  ortho : OrthoUpTo t (rotBasisUpTo st.cs st.sn steps st.basis)
  /-- `U₀, …, U_t` span the space of `v₀, …, v_t`. -/
  span_eq : Submodule.span ℝ (rotBasisUpTo st.cs st.sn steps st.basis '' Set.Iic t) =
    Submodule.span ℝ (st.basis '' Set.Iic t)
  /-- `r₀ = Σ_{i ≤ t} gᵢ • Uᵢ`. -/
  res : r₀ = ∑ i ∈ Finset.range (t + 1), st.g i • rotBasisUpTo st.cs st.sn steps st.basis i

variable {B : E → E} {r₀ : E}

/-- (b) The rotated basis `U₀, …, Uⱼ` is orthonormal.
Proof: routine (`OrthoUpTo.rotBasisUpTo`). -/
theorem GmresInv.ortho {j : ℕ} {s : GMRESStoreT E} {Ha : ℕ → ℕ → ℝ}
    (h : GmresInv B r₀ j s Ha) : OrthoUpTo j (rotBasisUpTo s.cs s.sn j s.basis) :=
  h.arnoldi.ortho.rotBasisUpTo j h.rot_norm le_rfl

/-- (b) The rotated basis `U₀, …, Uⱼ` spans the space of `v₀, …, vⱼ`.
Proof: routine (`span_rotBasisUpTo_eq`). -/
theorem GmresInv.span_eq {j : ℕ} {s : GMRESStoreT E} {Ha : ℕ → ℕ → ℝ}
    (h : GmresInv B r₀ j s Ha) :
    Submodule.span ℝ (rotBasisUpTo s.cs s.sn j s.basis '' Set.Iic j) =
      Submodule.span ℝ (s.basis '' Set.Iic j) :=
  span_rotBasisUpTo_eq s.basis j h.rot_norm le_rfl

/-- (a) The basis spans the Krylov spaces: `span {v₀, …, v_l} = K_{l+1}(B, r₀)` for `l ≤ j`, for a
linear `B` and `r₀ ≠ 0`.
Proof: routine (`ArnoldiInv.post`, `ArnoldiPost.span_eq_krylov`). -/
theorem GmresInv.span_eq_krylov (B : E →ₗ[ℝ] E) (hr₀ : r₀ ≠ 0) {j : ℕ} {s : GMRESStoreT E}
    {Ha : ℕ → ℕ → ℝ} (h : GmresInv (⇑B) r₀ j s Ha) :
    ∀ l, l ≤ j → Submodule.span ℝ (s.basis '' Set.Iic l) =
      SciLean.LinearAlgebra.krylov (⇑B) r₀ (l + 1) :=
  (h.arnoldi.post (⇑B) (k := j) le_rfl).span_eq_krylov B hr₀ le_rfl h.basis_zero

/-- The invariant at the start of the first cycle: from the zero storage, `startT` with `r₀ ≠ 0`
and `β = ‖r₀‖` gives the invariant at `j = 0` with the zero ghost storage.
Proof: routine (`arnoldiInv_init`; `β • (1 / β) • r₀ = r₀`). -/
theorem gmresInv_init (hr₀ : r₀ ≠ 0) :
    GmresInv B r₀ 0 (startT GMRESStoreT.zero r₀ ‖r₀‖) (fun _ _ => 0) where
  arnoldi := arnoldiInv_init B hr₀
  basis_zero := by simp [startT]
  col_zero _ _ _ := rfl
  rot_norm i hi := absurd hi (by omega)
  rel c hc := absurd hc (by omega)
  tri _ c hc := absurd hc (by omega)
  diag_pos c hc := absurd hc (by omega)
  g_zero i hi := by
    simp [startT, GMRESStoreT.zero, Function.update_of_ne (Nat.pos_iff_ne_zero.mp hi)]
  res := by
    have hn : ‖r₀‖ ≠ 0 := norm_ne_zero_iff.mpr hr₀
    simp only [zero_add, Finset.sum_range_one, startT, Function.update_self, rotBasisUpTo,
      List.range_zero, List.foldl_nil, smul_smul]
    rw [mul_one_div_cancel hn, one_smul]

/-- The invariant at `j` is the stopping state with `steps = cols = t = j` (no step taken in the
cycle after the `j` steps).
Proof: routine (`GmresInv.ortho`, `GmresInv.span_eq`). -/
theorem GmresInv.post {j : ℕ} {s : GMRESStoreT E} {Ha : ℕ → ℕ → ℝ} (h : GmresInv B r₀ j s Ha) :
    GmresPost B r₀ s j j j where
  arnoldi := ⟨Ha, h.arnoldi.post B le_rfl⟩
  basis_zero := h.basis_zero
  t_le := le_rfl
  steps_le := Nat.le_succ j
  cols_le := le_rfl
  t_le_cols := le_rfl
  rel l hl _ := h.rel l hl
  tri := h.tri
  diag_pos := h.diag_pos
  diag_zero _ h' := absurd h' (lt_irrefl j)
  g_zero i h1 h2 := absurd h2 (by omega)
  ortho := h.ortho
  span_eq := h.span_eq
  res := h.res

/-! ### One step from the invariant -/

/-- The facts after step `j` from the invariant, common to the three outcomes, for the new
storage `st` and `β = ‖w‖` (the Gram–Schmidt result); `U' = rotBasisUpTo st.cs st.sn (j + 1)
st.basis`: the basis is that of the ghost Arnoldi step `stepT`; the columns `c ≤ j` satisfy
`B v_c = Σ_{i ≤ c} H i c • U'ᵢ` and are upper triangular, with `H c c > 0` for `c < j`,
`H j j ≥ 0` and `H j j > 0` if `β ≠ 0`; `r₀ = Σ_{i ≤ j + 1} gᵢ • U'ᵢ`, `g_{j+1} = 0` if `β = 0`; at
`β = 0` the vectors `U'₀, …, U'ⱼ` are orthonormal with the span of `v₀, …, vⱼ`.
Proof: not applicable (definition). -/
structure GmresStepFacts (B : E → E) (r₀ : E) (j : ℕ) (s st : GMRESStoreT E)
    (Ha : ℕ → ℕ → ℝ) (β : ℝ) : Prop where
  /-- The basis is that of the ghost Arnoldi step. -/
  basis_eq : st.basis = (stepT B j s.basis Ha).1
  /-- `β` is the norm of the ghost Gram–Schmidt result. -/
  beta_eq : β = ‖(mgsT j s.basis (B (s.basis j)) Ha).1‖
  /-- `v₀ = r₀ / ‖r₀‖`. -/
  basis_zero : st.basis 0 = (1 / ‖r₀‖) • r₀
  /-- The columns from `j + 1` on are zero. -/
  col_zero : ∀ a b, j + 1 ≤ b → st.h a b = 0
  /-- The stored rotations are rotations. -/
  rot_norm : ∀ i, i < j + 1 → st.cs i ^ 2 + st.sn i ^ 2 = 1
  /-- `B v_c = Σ_{i ≤ c} H i c • U'ᵢ` for `c ≤ j`. -/
  rel : ∀ c, c < j + 1 →
    B (st.basis c) =
      ∑ i ∈ Finset.range (c + 1), st.h i c • rotBasisUpTo st.cs st.sn (j + 1) st.basis i
  /-- The columns `c ≤ j` are upper triangular. -/
  tri : ∀ a c, c < j + 1 → c < a → st.h a c = 0
  /-- `H c c > 0` for `c < j`. -/
  diag_pos : ∀ c, c < j → 0 < st.h c c
  /-- `rⱼⱼ ≥ 0`. -/
  diag_nonneg : 0 ≤ st.h j j
  /-- `rⱼⱼ > 0` if `β ≠ 0`. -/
  diag_pos_of : β ≠ 0 → 0 < st.h j j
  /-- `gᵢ = 0` for `i > j + 1`. -/
  g_zero : ∀ i, j + 1 < i → st.g i = 0
  /-- `g_{j+1} = 0` at a lucky breakdown. -/
  g_succ : β = 0 → st.g (j + 1) = 0
  /-- `r₀ = Σ_{i ≤ j + 1} gᵢ • U'ᵢ`. -/
  res : r₀ = ∑ i ∈ Finset.range (j + 2), st.g i • rotBasisUpTo st.cs st.sn (j + 1) st.basis i
  /-- At a lucky breakdown `U'₀, …, U'ⱼ` are orthonormal. -/
  ortho_lucky : β = 0 → OrthoUpTo j (rotBasisUpTo st.cs st.sn (j + 1) st.basis)
  /-- At a lucky breakdown `U'₀, …, U'ⱼ` span the space of `v₀, …, vⱼ`. -/
  span_lucky : β = 0 →
    Submodule.span ℝ (rotBasisUpTo st.cs st.sn (j + 1) st.basis '' Set.Iic j) =
      Submodule.span ℝ (st.basis '' Set.Iic j)

section StepFacts

variable {A M : E → E}

/-- **One step from the invariant**: for the step operator `B` with `A (M v) = B v` and the
invariant at `j`, the new storage of `gmresStepT A M j s` has the facts of `GmresStepFacts` with the
ghost storage `Ha` and `β = ‖w‖`.
Proof: medium. The Gram–Schmidt vector equals that of `stepT B j` on the ghost storage
(`mgsT_fst_congr`), so the basis update is `stepT`'s and the column before the rotations is the
ghost column (`mgsT_snd`, `stepT_snd_apply`). The ghost relation
`B vⱼ = Σ_{r ≤ j + 1} Ha' r j • v'ᵣ` (`stepT_arnoldiInv` or `stepT_arnoldiPost`) carries over
to the rotated column in the rotated basis (`sum_applyRotationsT_smul_rotBasisUpTo`, `sum_rotCoef_smul_rotBasis`, `rotateT_col`), with the
entry `(j + 1, j)` zero (`rotateT_subdiag`); the old columns and `U₀, …, U_{j-1}` are unchanged;
`g` is rotated by `rotCoef` (`rotateT_g`, `gⱼ₊₁ = 0`); at `β = 0` the new rotation has `s = 0`
(`givensT_snd_zero`), so `U'ⱼ = c Uⱼ` with `c² = 1` (`orthoUpTo_rotBasis_last`). -/
theorem GmresInv.stepFacts (hB : ∀ v, A (M v) = B v) {j : ℕ} {s : GMRESStoreT E}
    {Ha : ℕ → ℕ → ℝ} (h : GmresInv B r₀ j s Ha) :
    GmresStepFacts B r₀ j s (gmresStepT A M j s).1 Ha ‖stepW A M j s‖ := by
  have hV := h.arnoldi.ortho
  have hw : stepW A M j s = (mgsT j s.basis (B (s.basis j)) Ha).1 := by
    unfold stepW
    rw [hB]
    exact mgsT_fst_congr hV _ _ _
  -- the column before the rotations is the ghost column
  have hH1col : ∀ r, stepH1 A M j s r j = (stepT B j s.basis Ha).2.1 r j := by
    intro r
    rw [stepT_snd_apply B hV]
    simp only [stepH1, setEntry, mgsT_snd hV, hB, hw, h.col_zero r j le_rfl,
      h.arnoldi.col_zero r j le_rfl]
  have hH1ne : ∀ a b, b ≠ j → stepH1 A M j s a b = s.h a b := by
    intro a b hb
    simp only [stepH1, setEntry]
    rw [if_neg' (fun hh => hb hh.2), mgsT_snd_of_ne j _ _ _ hb]
  have hH2col : ∀ r, stepH2 A M j s r j =
      rotCoefUpTo s.cs s.sn j (fun r => stepH1 A M j s r j) r :=
    fun r => congrFun (applyRotationsT_col j s.cs s.sn _) r
  have hH2sub : stepH2 A M j s (j + 1) j = ‖stepW A M j s‖ := by
    rw [hH2col, rotCoefUpTo_of_gt _ _ _ j (j + 1) (by omega)]
    simp [stepH1, setEntry]
  have hH1zero : ∀ r, j + 1 < r → stepH1 A M j s r j = 0 := by
    intro r hr
    simp only [stepH1, setEntry]
    rw [if_neg' (fun hh => by omega), mgsT_snd hV, if_neg' (fun hh => by omega)]
    exact h.col_zero r j le_rfl
  have hH2zero : ∀ r, j + 1 < r → stepH2 A M j s r j = 0 :=
    fun r hr => applyRotationsT_col_zero s.cs s.sn _ hH1zero r hr
  have hH2ne : ∀ a b, b ≠ j → stepH2 A M j s a b = s.h a b := by
    intro a b hb
    rw [stepH2, applyRotationsT_of_ne hb, hH1ne a b hb]
  -- the new storage
  have e := gmresStepT_eq A M j s
  obtain ⟨hbasis, hh, hcs', hsn', hg⟩ :
      (gmresStepT A M j s).1.basis = (if ‖stepW A M j s‖ = 0 then s.basis
          else Function.update s.basis (j + 1) ((1 / ‖stepW A M j s‖) • stepW A M j s)) ∧
      (gmresStepT A M j s).1.h = (rotateT j (stepH2 A M j s) s.g s.cs s.sn).1 ∧
      (gmresStepT A M j s).1.cs = (rotateT j (stepH2 A M j s) s.g s.cs s.sn).2.2.1 ∧
      (gmresStepT A M j s).1.sn = (rotateT j (stepH2 A M j s) s.g s.cs s.sn).2.2.2 ∧
      (gmresStepT A M j s).1.g = (rotateT j (stepH2 A M j s) s.g s.cs s.sn).2.1 := by
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hcolj : ∀ r, (gmresStepT A M j s).1.h r j =
      rotCoef (givensT (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j)).1
        (givensT (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j)).2 j
        (fun r => stepH2 A M j s r j) r := by
    intro r
    rw [hh]
    exact congrFun (rotateT_col j (stepH2 A M j s) s.g s.cs s.sn) r
  have hhne : ∀ a b, b ≠ j → (gmresStepT A M j s).1.h a b = s.h a b := by
    intro a b hb
    rw [hh, rotateT_of_ne hb, hH2ne a b hb]
  have hhsub : (gmresStepT A M j s).1.h (j + 1) j = 0 := by
    rw [hh, rotateT_subdiag]
  have hhdiag : (gmresStepT A M j s).1.h j j =
      Real.sqrt (stepH2 A M j s j j ^ 2 + ‖stepW A M j s‖ ^ 2) := by
    rw [hh, rotateT_diag, hH2sub]
  have hgrot : (gmresStepT A M j s).1.g =
      rotCoef (givensT (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j)).1
        (givensT (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j)).2 j s.g := by
    rw [hg]
    exact rotateT_g _ _ _ (h.g_zero (j + 1) (Nat.lt_succ_self j))
  have hcs'' := (rotateT_cs j (stepH2 A M j s) s.g s.cs s.sn).1
  have hsn'' := (rotateT_cs j (stepH2 A M j s) s.g s.cs s.sn).2
  rw [← hcs'] at hcs''
  rw [← hsn'] at hsn''
  have hsv0 : ‖stepW A M j s‖ = 0 →
      (givensT (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j)).2 = 0 := by
    intro hβ
    rw [hH2sub, hβ, givensT_snd_zero]
  have hc1 : ‖stepW A M j s‖ = 0 →
      (givensT (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j)).1 ^ 2 = 1 := by
    intro hβ
    rw [hH2sub, hβ, givensT_fst_sq_zero]
  have hcs := givensT_sq_add_sq (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j)
  generalize givensT (stepH2 A M j s j j) (stepH2 A M j s (j + 1) j) = cr at *
  generalize (gmresStepT A M j s).1 = st at *
  clear e hh hcs' hsn' hg
  -- the basis
  have hbasis_eq : st.basis = (stepT B j s.basis Ha).1 := by
    rw [hbasis, stepT_fst, ← hw]
  have hVeq : ∀ l, l ≤ j → st.basis l = s.basis l := by
    intro l hl
    rw [hbasis]
    split_ifs
    · rfl
    · exact Function.update_of_ne (by omega) _ _
  -- the rotated bases
  have hU' : rotBasisUpTo st.cs st.sn (j + 1) st.basis =
      rotBasis cr.1 cr.2 j (rotBasisUpTo s.cs s.sn j st.basis) := by
    rw [rotBasisUpTo_succ, hcs'', hsn'', Function.update_self, Function.update_self,
      rotBasisUpTo_congr_rot st.basis j (cs' := s.cs) (sn' := s.sn)
        (fun i hi => ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩)]
  have hUt : ∀ l, l ≤ j →
      rotBasisUpTo s.cs s.sn j st.basis l = rotBasisUpTo s.cs s.sn j s.basis l :=
    rotBasisUpTo_congr_vec s.cs s.sn hVeq j le_rfl
  have hU'old : ∀ l, l < j →
      rotBasisUpTo st.cs st.sn (j + 1) st.basis l = rotBasisUpTo s.cs s.sn j s.basis l := by
    intro l hl
    rw [hU', rotBasis_of_ne _ (by omega) (by omega), hUt l hl.le]
  -- the ghost relation of column `j`
  have hrelA : B (s.basis j) =
      ∑ i ∈ Finset.range (j + 2), (stepT B j s.basis Ha).2.1 i j • st.basis i := by
    have hvj : (stepT B j s.basis Ha).1 j = s.basis j := by rw [← hbasis_eq, hVeq j le_rfl]
    rw [hbasis_eq]
    by_cases hc : (stepT B j s.basis Ha).2.2 = true
    · have := (stepT_arnoldiInv B h.arnoldi hc).rel j (Nat.lt_succ_self j)
      rwa [hvj] at this
    · have hc' : (stepT B j s.basis Ha).2.2 = false := by simpa using hc
      have := (stepT_arnoldiPost B (j + 1) h.arnoldi hc').rel j le_rfl (Nat.lt_succ_self j)
      rwa [hvj] at this
  have hrelj : B (st.basis j) = ∑ i ∈ Finset.range (j + 1),
      st.h i j • rotBasisUpTo st.cs st.sn (j + 1) st.basis i := by
    have h2 := sum_applyRotationsT_smul_rotBasisUpTo h.rot_norm (Nat.le_succ j)
      (stepH1 A M j s) st.basis
    have h3 := sum_rotCoef_smul_rotBasis hcs (le_refl (j + 1)) (fun r => stepH2 A M j s r j)
      (rotBasisUpTo s.cs s.sn j st.basis)
    rw [hVeq j le_rfl, hrelA]
    calc ∑ i ∈ Finset.range (j + 2), (stepT B j s.basis Ha).2.1 i j • st.basis i
        = ∑ i ∈ Finset.range (j + 2), stepH1 A M j s i j • st.basis i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hH1col]
      _ = ∑ i ∈ Finset.range (j + 2), stepH2 A M j s i j • rotBasisUpTo s.cs s.sn j st.basis i :=
          h2.symm
      _ = ∑ i ∈ Finset.range (j + 2), st.h i j • rotBasisUpTo st.cs st.sn (j + 1) st.basis i := by
          rw [← h3, hU']
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hcolj]
      _ = ∑ i ∈ Finset.range (j + 1), st.h i j • rotBasisUpTo st.cs st.sn (j + 1) st.basis i := by
          rw [Finset.sum_range_succ, hhsub, zero_smul, add_zero]
  refine ⟨hbasis_eq, by rw [hw], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- basis_zero
    rw [hVeq 0 (Nat.zero_le _)]
    exact h.basis_zero
  · -- col_zero
    intro a b hb
    rw [hhne a b (by omega)]
    exact h.col_zero a b (by omega)
  · -- rot_norm
    intro i hi
    rw [hcs'', hsn'']
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_self]
      exact hcs
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact h.rot_norm i (by omega)
  · -- rel
    intro c hc
    rcases Nat.lt_or_ge c j with hcj | hcj
    · rw [hVeq c hcj.le, h.rel c hcj]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [hhne i c (by omega), hU'old i (by omega)]
    · obtain rfl : c = j := by omega
      exact hrelj
  · -- tri
    intro a c hc hca
    rcases Nat.lt_or_ge c j with hcj | hcj
    · rw [hhne a c (by omega)]
      exact h.tri a c hcj hca
    · obtain rfl : c = j := by omega
      rcases Nat.lt_or_ge (c + 1) a with ha | ha
      · rw [hcolj, rotCoef_of_ne _ (by omega) (by omega)]
        exact hH2zero a ha
      · obtain rfl : a = c + 1 := by omega
        exact hhsub
  · -- diag_pos
    intro c hc
    rw [hhne c c (by omega)]
    exact h.diag_pos c hc
  · -- diag_nonneg
    rw [hhdiag]
    exact Real.sqrt_nonneg _
  · -- diag_pos_of
    intro hβ
    rw [hhdiag]
    exact Real.sqrt_pos.mpr (by positivity)
  · -- g_zero
    intro i hi
    rw [hgrot, rotCoef_of_ne _ (by omega) (by omega)]
    exact h.g_zero i (by omega)
  · -- g_succ
    intro hβ
    rw [hgrot, rotCoef_snd, hsv0 hβ, h.g_zero (j + 1) (Nat.lt_succ_self j)]
    ring
  · -- res
    rw [hgrot, hU', sum_rotCoef_smul_rotBasis hcs (le_refl (j + 1)), Finset.sum_range_succ,
      h.g_zero (j + 1) (Nat.lt_succ_self j), zero_smul, add_zero]
    conv_lhs => rw [h.res]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hUt i (by have := Finset.mem_range.mp hi; omega)]
  · -- ortho_lucky
    intro hβ
    rw [hU', hsv0 hβ]
    refine orthoUpTo_rotBasis_last (hc1 hβ) ?_
    intro a b ha hb
    rw [hUt a ha, hUt b hb]
    exact h.ortho a b ha hb
  · -- span_lucky
    intro hβ
    rw [hU', hsv0 hβ, span_rotBasis_last (hc1 hβ)]
    have hs := span_rotBasisUpTo_eq (n := j) st.basis j h.rot_norm le_rfl
    exact hs

/-- The outcome of a step: a lucky breakdown iff `β = ‖w‖ = 0`, then `breakdown` iff the new
diagonal entry `rⱼⱼ` is zero.
Proof: routine (`gmresStepT_eq`). -/
theorem gmresStepT_snd (A M : E → E) (j : ℕ) (s : GMRESStoreT E) :
    (gmresStepT A M j s).2 =
      if ‖stepW A M j s‖ = 0 then
        some (if (gmresStepT A M j s).1.h j j = 0 then CGOutcome.breakdown
          else CGOutcome.converged)
      else none := by
  rw [gmresStepT_eq]

/-- A continuing step (`none`) keeps the invariant, at `j + 1` with the ghost storage of `stepT`.
Proof: routine (`GmresInv.stepFacts`; `β ≠ 0`, so `stepT` continues (`stepT_arnoldiInv`) and
`rⱼⱼ > 0`). -/
theorem GmresInv.step_none (hB : ∀ v, A (M v) = B v) {j : ℕ} {s : GMRESStoreT E}
    {Ha : ℕ → ℕ → ℝ} (h : GmresInv B r₀ j s Ha) (hout : (gmresStepT A M j s).2 = none) :
    GmresInv B r₀ (j + 1) (gmresStepT A M j s).1 (stepT B j s.basis Ha).2.1 := by
  have hf := h.stepFacts hB (A := A) (M := M)
  have hβ : ‖stepW A M j s‖ ≠ 0 := by
    intro hβ
    rw [gmresStepT_snd, if_pos' hβ] at hout
    exact absurd hout (by simp)
  have hc : (stepT B j s.basis Ha).2.2 = true :=
    (stepT_cont_iff B j s.basis Ha).mpr (hf.beta_eq ▸ hβ)
  refine ⟨?_, hf.basis_zero, hf.col_zero, hf.rot_norm, hf.rel, hf.tri, fun c hc' => ?_,
    hf.g_zero, hf.res⟩
  · rw [hf.basis_eq]
    exact stepT_arnoldiInv B h.arnoldi hc
  · rcases Nat.lt_or_ge c j with hcj | hcj
    · exact hf.diag_pos c hcj
    · obtain rfl : c = j := by omega
      exact hf.diag_pos_of hβ

/-- A lucky breakdown has `β = 0`, the ghost Arnoldi step breaks down too, and the result is the
stopping state with `t = j`, `steps = j + 1`.
Proof: routine (`stepT_cont_iff`, `stepT_arnoldiPost`). -/
theorem GmresInv.step_lucky (hB : ∀ v, A (M v) = B v) {j : ℕ} {s : GMRESStoreT E}
    {Ha : ℕ → ℕ → ℝ} (h : GmresInv B r₀ j s Ha) (hβ : ‖stepW A M j s‖ = 0) {cols : ℕ}
    (hcols : cols = j ∨ cols = j + 1)
    (hdiag : ∀ l, l < cols → 0 < (gmresStepT A M j s).1.h l l)
    (hzero : cols ≤ j → (gmresStepT A M j s).1.h j j = 0) :
    GmresPost B r₀ (gmresStepT A M j s).1 (j + 1) cols j := by
  have hf := h.stepFacts hB (A := A) (M := M)
  have hc : (stepT B j s.basis Ha).2.2 = false := by
    rcases hc : (stepT B j s.basis Ha).2.2
    · rfl
    · exact absurd (hf.beta_eq ▸ hβ) ((stepT_cont_iff B j s.basis Ha).mp hc)
  refine ⟨⟨(stepT B j s.basis Ha).2.1, ?_⟩, hf.basis_zero, Nat.le_succ j, le_rfl, ?_, ?_,
    fun l hl _ => hf.rel l hl, hf.tri, hdiag, fun hct _ => hzero hct, fun i h1 h2 => ?_,
    hf.ortho_lucky hβ, hf.span_lucky hβ, ?_⟩
  · rw [hf.basis_eq]
    exact stepT_arnoldiPost B (j + 1) h.arnoldi hc
  · rcases hcols with rfl | rfl <;> omega
  · rcases hcols with rfl | rfl <;> omega
  · obtain rfl : i = j + 1 := by omega
    exact hf.g_succ hβ
  · rw [hf.res, Finset.sum_range_succ, hf.g_succ hβ, zero_smul, add_zero]

/-- A lucky breakdown with `rⱼⱼ ≠ 0` (outcome `converged`) ends in the stopping state with
`steps = cols = j + 1` and `t = j`: (c) also for the column `j`, with `rⱼⱼ > 0`, and `g_{j+1} = 0`.
Proof: routine (`gmresStepT_snd`, `GmresInv.step_lucky`). -/
theorem GmresInv.step_converged (hB : ∀ v, A (M v) = B v) {j : ℕ} {s : GMRESStoreT E}
    {Ha : ℕ → ℕ → ℝ} (h : GmresInv B r₀ j s Ha)
    (hout : (gmresStepT A M j s).2 = some .converged) :
    GmresPost B r₀ (gmresStepT A M j s).1 (j + 1) (j + 1) j := by
  have hf := h.stepFacts hB (A := A) (M := M)
  rw [gmresStepT_snd] at hout
  split_ifs at hout with hβ hjj
  · simp at hout
  refine h.step_lucky hB hβ (Or.inr rfl) (fun l hl => ?_) (fun hl => absurd hl (by omega))
  rcases Nat.lt_or_ge l j with hlj | hlj
  · exact hf.diag_pos l hlj
  · obtain rfl : l = j := by omega
    exact lt_of_le_of_ne hf.diag_nonneg (Ne.symm hjj)

/-- A lucky breakdown with `rⱼⱼ = 0` (outcome `breakdown`) ends in the stopping state with
`steps = j + 1`, `cols = t = j` and `rⱼⱼ = 0`, so `B vⱼ = Σ_{i < j} H i j • Uᵢ`
(`GmresPost.rel_breakdown`).
Proof: routine (`gmresStepT_snd`, `GmresInv.step_lucky`). -/
theorem GmresInv.step_breakdown (hB : ∀ v, A (M v) = B v) {j : ℕ} {s : GMRESStoreT E}
    {Ha : ℕ → ℕ → ℝ} (h : GmresInv B r₀ j s Ha)
    (hout : (gmresStepT A M j s).2 = some .breakdown) :
    GmresPost B r₀ (gmresStepT A M j s).1 (j + 1) j j := by
  have hf := h.stepFacts hB (A := A) (M := M)
  rw [gmresStepT_snd] at hout
  split_ifs at hout with hβ hjj
  · exact h.step_lucky hB hβ (Or.inl rfl) hf.diag_pos (fun _ => hjj)
  · simp at hout

end StepFacts

/-- At a breakdown with `r_tt = 0` (`cols ≤ t < steps`): `B v_t = Σ_{i < t} H i t • Uᵢ`.
Proof: routine (`GmresPost.rel` at `t`, `GmresPost.diag_zero`). -/
theorem GmresPost.rel_breakdown {st : GMRESStoreT E} {steps cols t : ℕ}
    (hp : GmresPost B r₀ st steps cols t) (hct : cols ≤ t) (hts : t < steps) :
    B (st.basis t) =
      ∑ i ∈ Finset.range t, st.h i t • rotBasisUpTo st.cs st.sn steps st.basis i := by
  rw [hp.rel t hts le_rfl, Finset.sum_range_succ, hp.diag_zero hct hts, zero_smul, add_zero]

/-- (a) At the stopping state the basis spans the Krylov spaces: `span {v₀, …, v_l} =
K_{l+1}(B, r₀)` for `l ≤ t`, for a linear `B` and `r₀ ≠ 0`.
Proof: routine (`ArnoldiPost.span_eq_krylov`). -/
theorem GmresPost.span_eq_krylov (B : E →ₗ[ℝ] E) (hr₀ : r₀ ≠ 0) {st : GMRESStoreT E}
    {steps cols t : ℕ} (hp : GmresPost (⇑B) r₀ st steps cols t) :
    ∀ l, l ≤ t → Submodule.span ℝ (st.basis '' Set.Iic l) =
      SciLean.LinearAlgebra.krylov (⇑B) r₀ (l + 1) := by
  obtain ⟨Ha, hpost⟩ := hp.arnoldi
  exact hpost.span_eq_krylov B hr₀ hp.t_le hp.basis_zero

/-- **The cycle from the invariant**: for the step operator `B` with `A (M v) = B v`, from a state
with the invariant at `j`, `cycleT A M m thr fuel j s` stops in a state `GmresPost` for its steps
and solution columns, for some `t` (every outcome: budget, full cycle, stopping test, lucky
breakdown with `rⱼⱼ ≠ 0` or `= 0`).
Proof: medium (induction on the fuel: `GmresInv.post` when no step is taken or after the stopping
test, `GmresInv.step_none` for a continuing step, `GmresInv.step_converged` and
`GmresInv.step_breakdown` for the lucky breakdowns; a step never reports `maxIter`). -/
theorem cycleT_post {A M : E → E} (hB : ∀ v, A (M v) = B v) (m : ℕ) (thr : ℝ) :
    ∀ (fuel j : ℕ) (s : GMRESStoreT E) (Ha : ℕ → ℕ → ℝ), GmresInv B r₀ j s Ha →
      ∃ t, GmresPost B r₀ (cycleT A M m thr fuel j s).1 (cycleT A M m thr fuel j s).2.1
        (cycleT A M m thr fuel j s).2.2.1 t := by
  intro fuel
  induction fuel with
  | zero =>
    intro j s Ha h
    exact ⟨j, h.post⟩
  | succ fuel ih =>
    intro j s Ha h
    by_cases hj : j < m
    · rcases hout : (gmresStepT A M j s).2 with _ | st
      · have hinv := h.step_none hB hout
        simp only [cycleT, hj, ↓reduceIte, hout]
        split_ifs with hthr
        · exact ⟨j + 1, hinv.post⟩
        · exact ih (j + 1) _ _ hinv
      · cases st with
        | converged =>
          simp only [cycleT, hj, ↓reduceIte, hout]
          exact ⟨j, h.step_converged hB hout⟩
        | breakdown =>
          simp only [cycleT, hj, ↓reduceIte, hout]
          exact ⟨j, h.step_breakdown hB hout⟩
        | maxIter => exact absurd hout (gmresStepT_snd_ne_maxIter A M j s)
    · simp only [cycleT, hj, ↓reduceIte]
      exact ⟨j, h.post⟩

/-- **The first cycle**: from the zero storage started with `r₀ ≠ 0` (`v₀ = r₀ / ‖r₀‖`,
`g = ‖r₀‖ e₀`), for the step operator `B` with `A (M v) = B v`, the cycle stops after `steps`
steps with `cols` solution columns in a state `GmresPost` for some `t`.
Proof: routine (`gmresInv_init`, `cycleT_post`). -/
theorem cycleT_first_post {A M : E → E} (hB : ∀ v, A (M v) = B v) (hr₀ : r₀ ≠ 0) (m : ℕ)
    (thr : ℝ) (fuel : ℕ) :
    ∃ t, GmresPost B r₀ (cycleT A M m thr fuel 0 (startT GMRESStoreT.zero r₀ ‖r₀‖)).1
      (cycleT A M m thr fuel 0 (startT GMRESStoreT.zero r₀ ‖r₀‖)).2.1
      (cycleT A M m thr fuel 0 (startT GMRESStoreT.zero r₀ ‖r₀‖)).2.2.1 t :=
  cycleT_post hB m thr fuel 0 _ _ (gmresInv_init hr₀)

/-! ### Back substitution and the basis combination -/

/-- The inner loop of `backStepT` is a subtraction of a sum.
Proof: routine (induction on the length, `Finset.sum_eq_sum_Ico_succ_bot`). -/
theorem foldl_sub_range' (f : ℕ → ℝ) :
    ∀ (n a : ℕ) (x : ℝ),
      (List.range' a n).foldl (fun acc l => acc - f l) x = x - ∑ l ∈ Finset.Ico a (a + n), f l := by
  intro n
  induction n with
  | zero => intro a x; simp
  | succ n ih =>
    intro a x
    rw [List.range'_succ, List.foldl_cons, ih (a + 1),
      Finset.sum_eq_sum_Ico_succ_bot (show a < a + (n + 1) by omega)]
    rw [show a + 1 + n = a + (n + 1) by omega]
    ring

/-- `combineT c V y = Σ_{i < c} yᵢ • vᵢ`.
Proof: routine (induction on `c`, `List.range_succ`). -/
theorem combineT_eq (c : ℕ) (V : ℕ → E) (y : ℕ → ℝ) :
    combineT c V y = ∑ i ∈ Finset.range c, y i • V i := by
  unfold combineT
  induction c with
  | zero => simp
  | succ c ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

/-- The invariant of the back substitution after `r ≤ c` passes: the rows `i ≥ c - r` of the
leading `c × c` block are solved, `H i i yᵢ + Σ_{i < l < c} H i l y_l = gᵢ`.
Proof: routine (induction on `r`; pass `r` writes only the row `c - 1 - r`, from the solved rows
after it, by `foldl_sub_range'`). -/
theorem backSolveT_fold {c : ℕ} {H : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hdiag : ∀ i, i < c → H i i ≠ 0) :
    ∀ r, r ≤ c → ∀ i, c - r ≤ i → i < c →
      H i i * (List.range r).foldl (backStepT c H g) (fun _ => 0) i +
        ∑ l ∈ Finset.Ico (i + 1) c, H i l * (List.range r).foldl (backStepT c H g) (fun _ => 0) l =
          g i := by
  intro r
  induction r with
  | zero => intro _ i hi hic; omega
  | succ r ih =>
    intro hr i hi hic
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hy : (List.range r).foldl (backStepT c H g) (fun _ => 0) = y at ih ⊢
    have ih' := ih (by omega)
    simp only [backStepT]
    rw [foldl_sub_range', show c - 1 - r + 1 + (c - (c - 1 - r + 1)) = c by omega]
    have hoff : ∀ l, c - 1 - r < l →
        Function.update y (c - 1 - r)
          ((g (c - 1 - r) - ∑ l ∈ Finset.Ico (c - 1 - r + 1) c, H (c - 1 - r) l * y l) /
            H (c - 1 - r) (c - 1 - r)) l = y l :=
      fun l hl => Function.update_of_ne (by omega) _ _
    rcases Nat.lt_or_ge (c - 1 - r) i with hi' | hi'
    · rw [hoff i hi', Finset.sum_congr rfl fun l hl => by
        rw [hoff l (by have := (Finset.mem_Ico.mp hl).1; omega)]]
      exact ih' i (by omega) hic
    · obtain rfl : i = c - 1 - r := by omega
      have hs : ∑ l ∈ Finset.Ico (c - 1 - r + 1) c, H (c - 1 - r) l *
            Function.update y (c - 1 - r)
              ((g (c - 1 - r) - ∑ l ∈ Finset.Ico (c - 1 - r + 1) c, H (c - 1 - r) l * y l) /
                H (c - 1 - r) (c - 1 - r)) l =
          ∑ l ∈ Finset.Ico (c - 1 - r + 1) c, H (c - 1 - r) l * y l :=
        Finset.sum_congr rfl fun l hl => by
          rw [hoff l (by have := (Finset.mem_Ico.mp hl).1; omega)]
      rw [hs, Function.update_self]
      field_simp [hdiag _ hic]
      ring

/-- **Back substitution solves the triangular system**: for an upper triangular leading `c × c`
block (`H i l = 0` for `l < i < c`) with nonzero diagonal, `y = backSolveT c H g` has
`Σ_{l < c} H i l y_l = gᵢ` for `i < c`.
Proof: routine (`backSolveT_fold` at `r = c`; the entries left of the diagonal vanish). -/
theorem backSolveT_spec {c : ℕ} {H : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hdiag : ∀ i, i < c → H i i ≠ 0)
    (htri : ∀ i l, i < c → l < i → H i l = 0) :
    ∀ i, i < c → ∑ l ∈ Finset.range c, H i l * backSolveT c H g l = g i := by
  intro i hi
  have h := backSolveT_fold (g := g) hdiag c le_rfl i (by omega) hi
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ c by omega), Finset.sum_range_succ,
    Finset.sum_eq_zero (fun l hl => by rw [htri i l hi (Finset.mem_range.mp hl), zero_mul]),
    zero_add]
  exact h

/-! ### The residual of the first cycle is minimal -/

/-- **Pythagoras**: if `x - x₀ ∈ K` and the residual `b - A x` is orthogonal to `A K`, then `x`
minimizes `‖b - A (x₀ + y)‖` over `y ∈ K`.
Proof: routine (`b - A (x₀ + y) = (b - A x) + A (x - x₀ - y)`,
`norm_add_sq_eq_norm_sq_add_norm_sq_real`). -/
theorem norm_res_le_of_orth (A : E →ₗ[ℝ] E) {b x x₀ : E} {K : Submodule ℝ E} (hx : x - x₀ ∈ K)
    (horth : ∀ z ∈ K, inner ℝ (b - A x) (A z) = 0) :
    ∀ y ∈ K, ‖b - A x‖ ≤ ‖b - A (x₀ + y)‖ := by
  intro y hy
  have hd : x - x₀ - y ∈ K := Submodule.sub_mem _ hx hy
  have he : b - A (x₀ + y) = (b - A x) + A (x - x₀ - y) := by
    simp only [map_sub, map_add]
    abel
  rw [he]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (horth _ hd)
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr ?_
  rw [h]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- **The first cycle minimizes the residual**: at a stopping state `GmresPost A r₀ st steps cols t`
of a linear `A` (no preconditioner) with `r₀ = b - A x₀ ≠ 0`, the iterate
`x = x₀ + Σ_{l < cols} y_l v_l` with `y = backSolveT cols st.h st.g` has `x - x₀ ∈ K_steps(A, r₀)`
and minimizes `‖b - A (x₀ + y)‖` over `y ∈ K_steps(A, r₀)`. The residual is
`b - A x = Σ_{cols ≤ i ≤ t} gᵢ • Uᵢ`: `g_t • U_t` after a stop without breakdown (`cols = t`
steps) or a breakdown with `r_tt = 0` (`cols = t`), and `0` after a lucky breakdown with
`r_tt ≠ 0` (`cols = t + 1`).
Proof: medium. `backSolveT_spec` gives `Σ_{l < cols} H i l y_l = gᵢ` (`i < cols`); every `A v_l`,
`l < steps`, is `Σ_{i < cols} H i l • Uᵢ` (`GmresPost.rel` and the triangular shape, or
`GmresPost.rel_breakdown` at `l = t`); so `A (x - x₀) = Σ_{i < cols} gᵢ • Uᵢ` and, with
`r₀ = Σ_{i ≤ t} gᵢ • Uᵢ`, the residual is `Σ_{cols ≤ i ≤ t} gᵢ • Uᵢ`, orthogonal to every `A v_l`
(`GmresPost.ortho`); `K_steps = span {v₀, …, v_{steps - 1}}` (`GmresPost.span_eq_krylov`), so the
residual is orthogonal to `A K_steps` (`Submodule.span_induction`); then `norm_res_le_of_orth`. -/
theorem GmresPost.minimizes (A : E →ₗ[ℝ] E) {b x₀ : E} (hr₀ : b - A x₀ ≠ 0) {st : GMRESStoreT E}
    {steps cols t : ℕ} (hp : GmresPost (⇑A) (b - A x₀) st steps cols t) :
    x₀ + combineT cols st.basis (backSolveT cols st.h st.g) - x₀ ∈
        SciLean.LinearAlgebra.krylov (⇑A) (b - A x₀) steps ∧
      ∀ y ∈ SciLean.LinearAlgebra.krylov (⇑A) (b - A x₀) steps,
        ‖b - A (x₀ + combineT cols st.basis (backSolveT cols st.h st.g))‖ ≤ ‖b - A (x₀ + y)‖ := by
  have hct : cols ≤ t + 1 := hp.cols_le.trans hp.steps_le
  have hcs := hp.cols_le
  -- back substitution
  have hsolve : ∀ i, i < cols →
      ∑ l ∈ Finset.range cols, st.h i l * backSolveT cols st.h st.g l = st.g i :=
    backSolveT_spec (fun i hi => (hp.diag_pos i hi).ne')
      (fun i l hi hli => hp.tri i l (by omega) hli)
  -- every `A v_l`, `l < steps`, is a combination of `U₀, …, U_{cols - 1}`
  have hAv : ∀ l, l < steps → A (st.basis l) =
      ∑ i ∈ Finset.range cols, st.h i l • rotBasisUpTo st.cs st.sn steps st.basis i := by
    intro l hl
    rcases Nat.lt_or_ge l cols with hlc | hlc
    · rw [hp.rel l hl (by omega), ← Finset.sum_range_add_sum_Ico _ (show l + 1 ≤ cols by omega),
        Finset.sum_eq_zero (s := Finset.Ico (l + 1) cols) (fun i hi => by
          rw [hp.tri i l hl (by have := (Finset.mem_Ico.mp hi).1; omega), zero_smul]),
        add_zero]
    · have h1 := hp.t_le_cols
      have h2 := hp.steps_le
      obtain rfl : l = t := by omega
      obtain rfl : cols = l := by omega
      exact hp.rel_breakdown le_rfl hl
  -- the residual
  have hres : b - A (x₀ + combineT cols st.basis (backSolveT cols st.h st.g)) =
      ∑ i ∈ Finset.Ico cols (t + 1), st.g i • rotBasisUpTo st.cs st.sn steps st.basis i := by
    have e1 : A (combineT cols st.basis (backSolveT cols st.h st.g)) =
        ∑ i ∈ Finset.range cols, st.g i • rotBasisUpTo st.cs st.sn steps st.basis i := by
      rw [combineT_eq, map_sum]
      calc ∑ l ∈ Finset.range cols, A (backSolveT cols st.h st.g l • st.basis l)
          = ∑ l ∈ Finset.range cols, backSolveT cols st.h st.g l •
              ∑ i ∈ Finset.range cols, st.h i l • rotBasisUpTo st.cs st.sn steps st.basis i := by
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [map_smul, hAv l (by have := Finset.mem_range.mp hl; omega)]
        _ = ∑ i ∈ Finset.range cols, (∑ l ∈ Finset.range cols,
              st.h i l * backSolveT cols st.h st.g l) •
                rotBasisUpTo st.cs st.sn steps st.basis i := by
            simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
            rw [mul_comm]
        _ = _ := Finset.sum_congr rfl fun i hi => by rw [hsolve i (Finset.mem_range.mp hi)]
    have e2 : b - A (x₀ + combineT cols st.basis (backSolveT cols st.h st.g)) =
        (b - A x₀) - A (combineT cols st.basis (backSolveT cols st.h st.g)) := by
      rw [map_add]
      abel
    rw [e2, e1]
    conv_lhs => rw [hp.res]
    rw [← Finset.sum_range_add_sum_Ico _ hct]
    abel
  -- the residual is orthogonal to every `A v_l`, `l < steps`
  have horthv : ∀ l, l < steps →
      inner ℝ (b - A (x₀ + combineT cols st.basis (backSolveT cols st.h st.g)))
        (A (st.basis l)) = 0 := by
    intro l hl
    rw [hres, hAv l hl, sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i' hi' => ?_
    have hi1 := Finset.mem_Ico.mp hi
    have hi2 := Finset.mem_range.mp hi'
    rw [real_inner_smul_left, real_inner_smul_right, hp.ortho i i' (by omega) (by omega),
      if_neg' (by omega)]
    ring
  rcases Nat.eq_zero_or_pos steps with h0 | hpos
  · have hc0 : cols = 0 := by omega
    subst h0 hc0
    rw [SciLean.LinearAlgebra.krylov_zero, combineT_eq]
    refine ⟨by simp, fun z hz => ?_⟩
    rw [Submodule.mem_bot] at hz
    simp [hz]
  · obtain ⟨s', hs'⟩ : ∃ s', steps = s' + 1 := ⟨steps - 1, by omega⟩
    have hK := hp.span_eq_krylov A hr₀ s' (by have := hp.steps_le; omega)
    rw [hs', ← hK]
    have hx : x₀ + combineT cols st.basis (backSolveT cols st.h st.g) - x₀ ∈
        Submodule.span ℝ (st.basis '' Set.Iic s') := by
      rw [add_sub_cancel_left, combineT_eq]
      refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨l, ?_, rfl⟩)
      have := Finset.mem_range.mp hl
      exact Set.mem_Iic.mpr (by omega)
    refine ⟨hx, norm_res_le_of_orth A hx ?_⟩
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, hl, rfl⟩ := hz
      exact horthv l (by have := Set.mem_Iic.mp hl; omega)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add A u v, inner_add_right, hu, hv, add_zero]
    | smul a u _ hu => rw [map_smul A a u, real_inner_smul_right, hu, mul_zero]

/-! ### The run is its first cycle -/

/-- The step count of `cycleT` from `j ≤ m`: at least `j`, at most `m`, equal to `m` for a full
cycle (`none`), and at least `j + 1` if there is fuel and `j < m`.
Proof: routine (induction on the fuel; a step never reports `maxIter`). -/
theorem cycleT_steps (A M : E → E) (m : ℕ) (thr : ℝ) :
    ∀ (fuel j : ℕ) (s : GMRESStoreT E), j ≤ m →
      j ≤ (cycleT A M m thr fuel j s).2.1 ∧ (cycleT A M m thr fuel j s).2.1 ≤ m ∧
        ((cycleT A M m thr fuel j s).2.2.2 = none → (cycleT A M m thr fuel j s).2.1 = m) ∧
        (0 < fuel → j < m → j + 1 ≤ (cycleT A M m thr fuel j s).2.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j s hj
    simp only [cycleT]
    exact ⟨le_rfl, hj, fun h => absurd h (by simp), fun h => absurd h (lt_irrefl 0)⟩
  | succ fuel ih =>
    intro j s hjm
    by_cases hj : j < m
    · rcases hout : (gmresStepT A M j s).2 with _ | st
      · simp only [cycleT, hj, ↓reduceIte, hout]
        split_ifs with hthr
        · dsimp only
          exact ⟨by omega, by omega, fun h => absurd h (by simp), fun _ _ => le_rfl⟩
        · obtain ⟨h1, h2, h3, -⟩ := ih (j + 1) _ (by omega)
          exact ⟨by omega, h2, h3, fun _ _ => h1⟩
      · cases st with
        | converged =>
          simp only [cycleT, hj, ↓reduceIte, hout]
          exact ⟨by omega, by omega, fun h => absurd h (by simp), fun _ _ => le_rfl⟩
        | breakdown =>
          simp only [cycleT, hj, ↓reduceIte, hout]
          exact ⟨by omega, by omega, fun h => absurd h (by simp), fun _ _ => le_rfl⟩
        | maxIter => exact absurd hout (gmresStepT_snd_ne_maxIter A M j s)
    · simp only [cycleT, hj, ↓reduceIte]
      exact ⟨le_rfl, hjm, fun _ => by omega, fun _ h => by simp_all⟩

/-- The iteration count of `gmresOuterT` never decreases.
Proof: routine (induction on the fuel; a cycle adds its steps). -/
theorem gmresOuterT_its_ge (A M : E → E) (b : E) (thr : ℝ) (maxIt m : ℕ) :
    ∀ (fuel its cycles : ℕ) (x : E) (s : GMRESStoreT E),
      its ≤ (gmresOuterT A M b thr maxIt m fuel its cycles x s).2.2.1 := by
  intro fuel
  induction fuel with
  | zero => intro its cycles x s; simp [gmresOuterT]
  | succ fuel ih =>
    intro its cycles x s
    simp only [gmresOuterT]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · split
      · exact Nat.le_add_right _ _
      · exact le_trans (Nat.le_add_right _ _) (ih _ _ _ _)

/-- `gmresOuterT` either stops without a cycle (`x` and `its` unchanged) or runs a cycle, which
for `m ≥ 1` takes at least one step: then `its < maxIt` and the result has at least `its + 1`
iterations.
Proof: routine (`cycleT_steps`, `gmresOuterT_its_ge`). -/
theorem gmresOuterT_cases (A M : E → E) (b : E) (thr : ℝ) (maxIt m : ℕ) (hm : 1 ≤ m)
    (fuel its cycles : ℕ) (x : E) (s : GMRESStoreT E) :
    ((gmresOuterT A M b thr maxIt m fuel its cycles x s).1 = x ∧
        (gmresOuterT A M b thr maxIt m fuel its cycles x s).2.2.1 = its) ∨
      (its < maxIt ∧ its + 1 ≤ (gmresOuterT A M b thr maxIt m fuel its cycles x s).2.2.1) := by
  cases fuel with
  | zero => left; simp [gmresOuterT]
  | succ fuel =>
    simp only [gmresOuterT]
    split_ifs with h1 h2 h3
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      have hst := (cycleT_steps A M m thr (maxIt - its) 0
        (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖) (Nat.zero_le _)).2.2.2
        (by omega) (by omega)
      split
      · dsimp only
        exact ⟨by omega, by omega⟩
      · exact ⟨by omega, le_trans (by omega) (gmresOuterT_its_ge A M b thr maxIt m _ _ _ _ _)⟩

/-- The first pass of `gmresOuterT` from `its = 0`: it stops at `x` with `0` iterations, or (for
`b - A x ≠ 0`, `0 < maxIt`) it returns the iterate `x + M (V y)` of the first cycle with its steps,
or the first cycle was full (`none`) with fewer than `maxIt` steps and the run has more iterations
than the first cycle.
Proof: routine (unfold one pass; `gmresOuterT_cases` after a full cycle). -/
theorem gmresOuterT_first (A M : E → E) (b : E) (thr : ℝ) (maxIt m : ℕ) (hm : 0 < maxIt → 1 ≤ m)
    (fuel cycles : ℕ) (x : E) (s : GMRESStoreT E) :
    ((gmresOuterT A M b thr maxIt m (fuel + 1) 0 cycles x s).1 = x ∧
        (gmresOuterT A M b thr maxIt m (fuel + 1) 0 cycles x s).2.2.1 = 0) ∨
      (b - A x ≠ 0 ∧ 0 < maxIt ∧
        (((gmresOuterT A M b thr maxIt m (fuel + 1) 0 cycles x s).1 =
            x + M (combineT
              (min (cycleT A M m thr maxIt 0
                (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).2.2.1 m)
              (cycleT A M m thr maxIt 0
                (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).1.basis
              (backSolveT
                (min (cycleT A M m thr maxIt 0
                  (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).2.2.1 m)
                (cycleT A M m thr maxIt 0
                  (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).1.h
                (cycleT A M m thr maxIt 0
                  (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).1.g)) ∧
          (gmresOuterT A M b thr maxIt m (fuel + 1) 0 cycles x s).2.2.1 =
            (cycleT A M m thr maxIt 0
              (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).2.1) ∨
        ((cycleT A M m thr maxIt 0
            (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).2.2.2 = none ∧
          (cycleT A M m thr maxIt 0
            (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).2.1 < maxIt ∧
          (cycleT A M m thr maxIt 0
            (startT { s with g := fun _ => 0 } (b - A x) ‖b - A x‖)).2.1 + 1 ≤
            (gmresOuterT A M b thr maxIt m (fuel + 1) 0 cycles x s).2.2.1))) := by
  simp only [gmresOuterT, Nat.sub_zero, zero_add]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    refine ⟨fun h => h2 (by rw [h, norm_zero]), by omega, ?_⟩
    split
    · next heq => exact Or.inl ⟨rfl, rfl⟩
    · next heq =>
      rcases gmresOuterT_cases A M b thr maxIt m (hm (by omega)) fuel _ (cycles + 1) _ _ with
        h | h
      · exact Or.inl ⟨h.1, h.2⟩
      · exact Or.inr ⟨heq, h.1, h.2⟩

/-- **GMRES minimizes the residual** (no preconditioner, no restart within the run): for a linear
`A`, the run `gmresT A id b x₀ rtol atol maxIt m` with `m = restart` (`maxIt` for `restart = 0`)
and `restart = 0` or `k ≤ restart` for its iteration count `k` returns an `x` with
`x - x₀ ∈ K_k(A, r₀)`, `r₀ = b - A x₀`, that minimizes `‖b - A (x₀ + y)‖` over `y ∈ K_k(A, r₀)`, for
every outcome. The runs that stop before any step (the stopping test or `r₀ = 0` at `x₀`,
`maxIt = 0`) have `k = 0` and `x = x₀`.
Proof: medium. `gmresOuterT_first`: the run stops at `x₀` with `k = 0` (`K₀ = ⊥`), or its result is
the first cycle's iterate with its steps, where `GmresPost.minimizes` applies (`cycleT_first_post`,
with `cols ≤ steps ≤ m` by `cycleT_steps`), or the first cycle was full (`steps = m`) with
`m < maxIt` and the run has more than `m` iterations: impossible for `restart = 0` (`m = maxIt`) and
contrary to `k ≤ restart = m` otherwise. -/
theorem gmresT_minimizes (A : E →ₗ[ℝ] E) (b x₀ : E) (rtol atol : ℝ) (maxIt restart : ℕ)
    (hres : restart = 0 ∨ (gmresT (⇑A) (fun v => v) b x₀ rtol atol maxIt
      (if restart = 0 then maxIt else restart)).2.2.1 ≤ restart) :
    (gmresT (⇑A) (fun v => v) b x₀ rtol atol maxIt
        (if restart = 0 then maxIt else restart)).1 - x₀ ∈
        SciLean.LinearAlgebra.krylov (⇑A) (b - A x₀)
          (gmresT (⇑A) (fun v => v) b x₀ rtol atol maxIt
            (if restart = 0 then maxIt else restart)).2.2.1 ∧
      ∀ y ∈ SciLean.LinearAlgebra.krylov (⇑A) (b - A x₀)
          (gmresT (⇑A) (fun v => v) b x₀ rtol atol maxIt
            (if restart = 0 then maxIt else restart)).2.2.1,
        ‖b - A (gmresT (⇑A) (fun v => v) b x₀ rtol atol maxIt
          (if restart = 0 then maxIt else restart)).1‖ ≤ ‖b - A (x₀ + y)‖ := by
  generalize hm : (if restart = 0 then maxIt else restart) = m at hres ⊢
  have hm1 : 0 < maxIt → 1 ≤ m := by
    intro h
    rw [← hm]
    split_ifs with h0 <;> omega
  have hunf : gmresT (⇑A) (fun v => v) b x₀ rtol atol maxIt m =
      gmresOuterT (⇑A) (fun v => v) b (cgThresholdT b rtol atol) maxIt m (maxIt + 1) 0 0 x₀
        GMRESStoreT.zero := rfl
  rw [hunf] at hres ⊢
  have hz : ({ (GMRESStoreT.zero : GMRESStoreT E) with g := fun _ => 0 } : GMRESStoreT E) =
      GMRESStoreT.zero := rfl
  rcases gmresOuterT_first (⇑A) (fun v => v) b (cgThresholdT b rtol atol) maxIt m hm1 maxIt 0 x₀
      GMRESStoreT.zero with ⟨h1, h2⟩ | ⟨hr₀, hmax, hcase⟩
  · rw [h1, h2, SciLean.LinearAlgebra.krylov_zero]
    refine ⟨by simp, fun y hy => ?_⟩
    rw [Submodule.mem_bot] at hy
    simp [hy]
  · rw [hz] at hcase
    obtain ⟨t, hp⟩ := cycleT_first_post (B := ⇑A) (A := ⇑A) (M := fun v => v) (fun v => rfl) hr₀
      m (cgThresholdT b rtol atol) maxIt
    have hst := cycleT_steps (⇑A) (fun v => v) m (cgThresholdT b rtol atol) maxIt 0
      (startT GMRESStoreT.zero (b - A x₀) ‖b - A x₀‖) (Nat.zero_le _)
    have hmin : min (cycleT (⇑A) (fun v => v) m (cgThresholdT b rtol atol) maxIt 0
          (startT GMRESStoreT.zero (b - A x₀) ‖b - A x₀‖)).2.2.1 m =
        (cycleT (⇑A) (fun v => v) m (cgThresholdT b rtol atol) maxIt 0
          (startT GMRESStoreT.zero (b - A x₀) ‖b - A x₀‖)).2.2.1 :=
      min_eq_left (hp.cols_le.trans hst.2.1)
    rcases hcase with ⟨h1, h2⟩ | ⟨hnone, hlt, hle⟩
    · rw [h1, h2, hmin]
      exact hp.minimizes A hr₀
    · exfalso
      have hsm := hst.2.2.1 hnone
      by_cases h0 : restart = 0
      · rw [if_pos' h0] at hm
        omega
      · rw [if_neg' h0] at hm
        rcases hres with h0' | hk
        · exact h0 h0'
        · omega

end SciLean.Theory.LinearAlgebra.Krylov
