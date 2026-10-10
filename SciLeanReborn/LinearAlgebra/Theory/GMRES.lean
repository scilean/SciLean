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

/-! ### The facts about `givensT` -/

open SciLeanReborn.Theory.LinearAlgebra.Schur (scaledNorm_eq)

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

end SciLeanReborn.Theory.LinearAlgebra.Krylov
