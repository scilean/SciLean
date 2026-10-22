module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.GMRES
public import SciLeanReborn.LinearAlgebra.Internal.Theory.GMRES
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Spec.CG
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Givens
public import SciLeanReborn.LinearAlgebra.Internal.Spec.L2
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Schur

/-!
# Spec: the GMRES cycle kernels at `ℝ` are the Theory recurrences, on a generic state type

`Impl.LinearAlgebra.gmresInPlace` at `K := ℝ` on a state type
`{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X]` computes `gmresT` of `Theory/GMRES.lean` on the inner product space
`E := WithLp 2 X` (the scoped instances of `NumLean.AdjointSpace`; the transport lemmas are in
`Spec/L2.lean`) for the operators `L2.lift A` and `L2.lift M`. The storage of
`Impl.LinearAlgebra.GMRES.Storage` is read as that of `GMRESStoreT (WithLp 2 X)` (`storeN`), with
the readings of `Spec/Arnoldi.lean`: the basis through `Arnoldi.basisL` (`toLp` of `basisV`), the
vectors `cs`, `sn`, `g` through `Arnoldi.basisV` (entry `i` for `i < n`, `0` after) and the flat
Hessenberg storage through `Arnoldi.hV` (entry `(a, b)` at `QR.flatIdx`, `0` outside); writes are
`setEntry` (`hV_set`) and `Function.update` (`basisV_set`, `basisL_set`). At `ℝ` the complex
operations are the real ones: `star = id`, the action of `R` on `K` is the product,
`RCOps.make x 0 = x` (`make_real`), `RCOps.cabs = |·|` (`RCOps.cabs_real`), and
`givensK = givens = givensT` (`givensK_real`, `Schur.givens_real`). Every kernel at `ℝ`, for
operators that ignore their buffers (`fun x _ => A x`, `fun r _ => M r`), is its mirror, with no
hypothesis on the data:

* `zero_real`, `start_real`: `Storage.zero` and `start` (the residual through `toLp`);
* `applyRotations_real` and `rotate_real`: the rotation pass (the `for_all_fast` loop is the fold
  of `rotPassStepT`) and the new rotation (no state vectors);
* `step_real`: `GMRES.step` is `gmresStepT` (the generic `Arnoldi.mgs_real`, `L2.lift_toLp`,
  `L2.innerNorm_eq_norm₂`, `L2.norm_toLp`, `req_real`), the outcome through `CG.statusOf`;
* `cycle_real`: `GMRES.cycle` is `cycleT` (induction on the fuel);
* `backSolve_real` and `combine_real`: back substitution (the nested `for_all_fast` loops are the
  folds of `backStepT`) and the basis combination, through `toLp` (`axpy yᵢ vᵢ u = u + yᵢ • vᵢ`,
  `CG.axpy_eq_add_smul'`, `List.foldl_hom`);
* `outer_real`: the loop over the cycles `GMRES.outer` is `gmresOuterT` for every storage (a later
  cycle reuses it, `start_real` with `g` reset), by induction on the fuel; the iterate through
  `toLp`;
* `gmres_real`: `gmresInPlace` at `ℝ` for operators that ignore their buffers has the iterate
  (through `WithLp.ofLp`), the status (through `CG.statusOf`), the iterations,
  `matvecs = iterations + cycles + 1` and the recomputed `residualNorm = norm₂ ℝ (b - A x)` of
  `gmresT … cfg.maxIter`, from the zero storage (`zero_real`);
* `gmres_minimizes`: the base theorem on `X`, from `gmres_real` with `M = fun v => v` and
  `gmresT_minimizes` of `Theory/GMRES.lean` for `L2.liftLin A`, read back on `X` by
  `L2.mem_krylov_lift` (the norms are definitionally `norm₂ ℝ`, `L2.norm_toLp`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.GMRES

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov SciLeanReborn.Spec.LinearAlgebra.L2
open SciLeanReborn.Spec.LinearAlgebra.Arnoldi (basisV basisV_set basisV_replicate basisL basisL_get
  basisL_set basisL_replicate hV hV_set hV_replicate make_real mgs_real)
open scoped NumLean.AdjointSpace

/-! ### Scalars and readings at `ℝ` -/

/-- At `ℝ`, `star` is the identity.
Proof: definitional. -/
theorem star_real (x : ℝ) : (star x : ℝ) = x := rfl

/-- At `ℝ`, the action of the real scalar on `K := ℝ` is the product.
Proof: definitional. -/
theorem smul_real (c x : ℝ) : (c • x : ℝ) = c * x := rfl

/-- Reading a vector at an index below its size is `basisV`.
Proof: routine (unfold `basisV`). -/
theorem basisV_get {E : Type} [Zero E] {n : ℕ} (v : Vector E n) (i : ℕ) (hi : i < n) :
    v[i] = basisV v i := by
  simp [basisV, hi]

/-- The flat storage read as a vector (`basisV`, after `Fin.getElem_fin` and `basisV_get`) at
`flatIdx` is `hV`.
Proof: routine (unfold `basisV` and `hV`). -/
theorem basisV_flatIdx {m : ℕ} (h : Vector ℝ ((m + 1) * m)) (i j : ℕ) (hi : i < m + 1)
    (hj : j < m) :
    basisV h (Impl.LinearAlgebra.QR.flatIdx (m + 1) m i j hi hj : ℕ) = hV h i j := by
  simp [basisV, hV, hi, hj]

variable {m : ℕ}

/-- The rotation pass at `ℝ` is `applyRotationsT`, for every rotations and storage.
Proof: routine (`LU.forAllIn'_rco_result` with the invariant: the state read through `hV` is the
fold of `rotPassStepT` over `List.range i`; `basisV_get`, `basisV_flatIdx`, `hV_set`, `star_real`,
`smul_real`). -/
theorem applyRotations_real (j : ℕ) (hj : j < m) (cs sn : Vector ℝ m)
    (h : Vector ℝ ((m + 1) * m)) :
    hV (Impl.LinearAlgebra.GMRES.applyRotations (R := ℝ) j hj cs sn h) =
      applyRotationsT j (basisV cs) (basisV sn) (hV h) := by
  unfold Impl.LinearAlgebra.GMRES.applyRotations applyRotationsT
  simp only [Id.run]
  refine Spec.LinearAlgebra.LU.forAllIn'_rco_result 0 j (Nat.zero_le _) h _
    (fun i s => hV s = (List.range i).foldl (rotPassStepT j (basisV cs) (basisV sn)) (hV h))
    (fun s => hV s = (List.range j).foldl (rotPassStepT j (basisV cs) (basisV sn)) (hV h))
    rfl ?_ (fun s hs => hs)
  intro i hi s hs
  have hi' : i < j := (Std.Rco.mem_iff.mp hi).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
  simp only [Spec.LinearAlgebra.LU.id_pure, rotPassStepT, hV_set, Fin.getElem_fin, basisV_get, basisV_flatIdx,
    star_real, smul_real]

/-- The new rotation at `ℝ` is `rotateT`, for every storage: `h` read through `hV` and `g`, `cs`,
`sn` through `basisV`.
Proof: routine (`givensK_real`, `givens_real`, `basisV_get`, `basisV_flatIdx`, `hV_set`, `basisV_set`,
`star_real`, `smul_real`). -/
theorem rotate_real (j : ℕ) (hj : j < m) (h : Vector ℝ ((m + 1) * m)) (g : Vector ℝ (m + 1))
    (cs sn : Vector ℝ m) :
    (hV (Impl.LinearAlgebra.GMRES.rotate (R := ℝ) j hj h g cs sn).1,
        basisV (Impl.LinearAlgebra.GMRES.rotate (R := ℝ) j hj h g cs sn).2.1,
        basisV (Impl.LinearAlgebra.GMRES.rotate (R := ℝ) j hj h g cs sn).2.2.1,
        basisV (Impl.LinearAlgebra.GMRES.rotate (R := ℝ) j hj h g cs sn).2.2.2) =
      rotateT j (hV h) (basisV g) (basisV cs) (basisV sn) := by
  unfold Impl.LinearAlgebra.GMRES.rotate rotateT
  simp only [Spec.LinearAlgebra.givensK_real, Spec.LinearAlgebra.Schur.givens_real,
    Fin.getElem_fin, basisV_get, basisV_flatIdx, hV_set, basisV_set, star_real, smul_real]

/-- A `for_all_fast` loop over `lo...hi` whose pass `a` is `F a` is the fold of `F` over
`List.range' lo (hi - lo)`.
Proof: routine (`LU.forAllIn'_rco_induction`, `List.range'_concat`). -/
theorem forAllIn'_range'_foldl {β : Type} (lo hi : ℕ) (hle : lo ≤ hi) (init : β) (F : ℕ → β → β)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → β → β) (hf : ∀ a ha s, f a ha s = F a s) :
    Meta.ForAll.ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f =
      (List.range' lo (hi - lo)).foldl (fun s a => F a s) init := by
  have := Spec.LinearAlgebra.LU.forAllIn'_rco_induction lo hi hle init f
    (fun k s => s = (List.range' lo (k - lo)).foldl (fun s a => F a s) init) (by simp) ?_
  · exact this
  · intro k hk s hs
    have hk' : lo ≤ k ∧ k < hi := Std.Rco.mem_iff.mp hk
    rw [hf, hs, show k + 1 - lo = (k - lo) + 1 by omega, List.range'_concat, List.foldl_append,
      List.foldl_cons, List.foldl_nil, show lo + 1 * (k - lo) = k by omega]

/-- Back substitution at `ℝ` is `backSolveT`, for every `c ≤ m` and storage.
Proof: routine (`LU.forAllIn'_rco_result` over the rows with the invariant `basisV y` is the fold
of `backStepT`; the inner loop is `forAllIn'_range'_foldl`; `basisV_get`, `basisV_flatIdx`,
`basisV_set`). -/
theorem backSolve_real (c : ℕ) (hc : c ≤ m) (h : Vector ℝ ((m + 1) * m)) (g : Vector ℝ (m + 1)) :
    basisV (Impl.LinearAlgebra.GMRES.backSolve (R := ℝ) c hc h g) =
      backSolveT c (hV h) (basisV g) := by
  unfold Impl.LinearAlgebra.GMRES.backSolve backSolveT
  simp only [Id.run]
  refine Spec.LinearAlgebra.LU.forAllIn'_rco_result 0 c (Nat.zero_le _) _ _
    (fun r y => basisV y = (List.range r).foldl (backStepT c (hV h) (basisV g)) (fun _ => 0))
    (fun y => basisV y = (List.range c).foldl (backStepT c (hV h) (basisV g)) (fun _ => 0))
    (by simpa using basisV_replicate) ?_ (fun s hs => hs)
  intro r hr y hy
  have hr' : r < c := (Std.Rco.mem_iff.mp hr).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hy]
  simp only [bind, pure, backStepT]
  rw [forAllIn'_range'_foldl _ _ _ _ (fun l acc => acc - hV h (c - 1 - r) l * basisV y l)]
  · simp only [basisV_set, Fin.getElem_fin, basisV_get, basisV_flatIdx]
  · intro a ha s
    simp only [Fin.getElem_fin, basisV_get, basisV_flatIdx]
  · omega

/-! ### The kernels on `X` -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

omit [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- The storage of a cycle read as the Theory storage on `WithLp 2 X`: the basis through
`basisL`, the rest through `hV` and `basisV`.
Proof: not applicable (definition). -/
def storeN (s : Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m) : GMRESStoreT (WithLp 2 X) :=
  ⟨basisL s.basis, hV s.h, basisV s.cs, basisV s.sn, basisV s.g⟩

omit [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- The zero storage at `ℝ` is the zero Theory storage.
Proof: routine (`basisL_replicate`, `basisV_replicate`, `hV_replicate`). -/
theorem zero_real :
    storeN (Impl.LinearAlgebra.GMRES.Storage.zero (R := ℝ) (K := ℝ) (X := X) m) =
      GMRESStoreT.zero := by
  simp only [storeN, Impl.LinearAlgebra.GMRES.Storage.zero, GMRESStoreT.zero, basisL_replicate,
    basisV_replicate, hV_replicate]

omit [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- `start` at `ℝ` is `startT`, with the residual through `toLp`.
Proof: routine (`make_real`, `basisL_set`, `basisV_set`, `WithLp.toLp_smul`). -/
theorem start_real (s : Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m) (r : X) (beta : ℝ) :
    storeN (Impl.LinearAlgebra.GMRES.start s r beta) =
      startT (storeN s) (WithLp.toLp 2 r) beta := by
  obtain ⟨basis, h, cs, sn, g, w, z⟩ := s
  simp only [storeN, Impl.LinearAlgebra.GMRES.start, startT, make_real]
  rw [basisL_set, basisV_set, WithLp.toLp_smul]

/-- The step at `ℝ` on `X` is `gmresStepT` on `WithLp 2 X` for `lift A` and `lift M`, for every
operator, preconditioner and storage: the storage (through `storeN`) and the outcome (through
`CG.statusOf`).
Proof: routine (`Arnoldi.mgs_real`, `lift_toLp`, `innerNorm_eq_norm₂`, `norm_toLp`, `make_real`,
`applyRotations_real`, `rotate_real`, `hV_set`, `basisL_set`; `by_cases` on the Theory-form tests
`‖w‖ = 0` with `req_real`, and `rⱼⱼ = 0` with `RCOps.cabs_real`, `abs_eq_zero`). -/
theorem step_real (A M : X → X) (j : ℕ) (hj : j < m)
    (s : Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m) :
    storeN (Impl.LinearAlgebra.GMRES.step (R := ℝ) (fun x _ => A x) (fun r _ => M r) j hj s).1 =
        (gmresStepT (lift A) (lift M) j (storeN s)).1 ∧
      (Impl.LinearAlgebra.GMRES.step (R := ℝ) (fun x _ => A x) (fun r _ => M r) j hj s).2 =
        (gmresStepT (lift A) (lift M) j (storeN s)).2.map CG.statusOf := by
  obtain ⟨basis, h, cs, sn, g, w, z⟩ := s
  have hb : basisL basis j = WithLp.toLp 2 basis[j] := basisL_get basis j (by omega)
  have hm := mgs_real j hj basis (A (M basis[j])) h
  unfold Impl.LinearAlgebra.GMRES.step gmresStepT
  simp only [storeN, hb, lift_toLp]
  generalize Impl.LinearAlgebra.Arnoldi.mgs (R := ℝ) (K := ℝ) j hj basis (A (M basis[j])) h = p
    at hm ⊢
  obtain ⟨w', h'⟩ := p
  have hm1 : WithLp.toLp 2 w' =
      (mgsT j (basisL basis) (WithLp.toLp 2 (A (M basis[j]))) (hV h)).1 :=
    (Prod.mk.inj hm).1
  have hm2 : hV h' = (mgsT j (basisL basis) (WithLp.toLp 2 (A (M basis[j]))) (hV h)).2 :=
    (Prod.mk.inj hm).2
  dsimp only
  rw [← hm1, ← hm2]
  simp only [innerNorm_eq_norm₂, norm_toLp, make_real]
  set h2 := Impl.LinearAlgebra.GMRES.applyRotations (R := ℝ) j hj cs sn
    (h'.set (Impl.LinearAlgebra.QR.flatIdx (m + 1) m (j + 1) j (by omega) hj) (norm₂ ℝ w')
      (Impl.LinearAlgebra.QR.flatIdx (m + 1) m (j + 1) j (by omega) hj).2) with hh2
  have e2 : hV h2 =
      applyRotationsT j (basisV cs) (basisV sn) (setEntry (hV h') (j + 1) j (norm₂ ℝ w')) := by
    rw [hh2, applyRotations_real, hV_set]
  set rr := Impl.LinearAlgebra.GMRES.rotate (R := ℝ) j hj h2 g cs sn with hrr
  have e3 := rotate_real j hj h2 g cs sn
  rw [← hrr, e2] at e3
  set T := rotateT j (applyRotationsT j (basisV cs) (basisV sn)
    (setEntry (hV h') (j + 1) j (norm₂ ℝ w'))) (basisV g) (basisV cs) (basisV sn) with hT
  have e3h : hV rr.1 = T.1 := congrArg (fun p => p.1) e3
  have e3g : basisV rr.2.1 = T.2.1 := congrArg (fun p => p.2.1) e3
  have e3c : basisV rr.2.2.1 = T.2.2.1 := congrArg (fun p => p.2.2.1) e3
  have e3s : basisV rr.2.2.2 = T.2.2.2 := congrArg (fun p => p.2.2.2) e3
  simp only [req_real, RCOps.cabs_real, abs_eq_zero, decide_eq_true_eq, Fin.getElem_fin,
    basisV_get, basisV_flatIdx]
  rw [← hh2, ← hrr, e3h, hT]
  split_ifs <;> dsimp only <;> rw [e3h, e3g, e3c, e3s, hT]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨?_, rfl⟩
    rw [basisL_set, WithLp.toLp_smul]

/-- The cycle loop at `ℝ` on `X` is `cycleT` on `WithLp 2 X` for `lift A` and `lift M`, for every
operator, preconditioner, threshold, fuel, index and storage: the storage (through `storeN`), the
steps, the solution columns and the outcome (through `CG.statusOf`).
Proof: routine (induction on the fuel; `step_real`; `RCOps.cabs_real`, `rle_real`; `by_cases` on
`j < m` and on the outcome of the step). -/
theorem cycle_real (A M : X → X) (thr : ℝ) :
    ∀ (fuel j : ℕ) (s : Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m),
      storeN (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).1 =
          (cycleT (lift A) (lift M) m thr fuel j (storeN s)).1 ∧
        (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).2.1 =
          (cycleT (lift A) (lift M) m thr fuel j (storeN s)).2.1 ∧
        (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).2.2.1 =
          (cycleT (lift A) (lift M) m thr fuel j (storeN s)).2.2.1 ∧
        (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).2.2.2 =
          (cycleT (lift A) (lift M) m thr fuel j (storeN s)).2.2.2.map CG.statusOf := by
  intro fuel
  induction fuel with
  | zero =>
    intro j s
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro j s
    by_cases hj : j < m
    · unfold Impl.LinearAlgebra.GMRES.cycle cycleT
      simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hs := step_real A M j hj s
      generalize Impl.LinearAlgebra.GMRES.step (R := ℝ) (fun x _ => A x) (fun r _ => M r) j hj s
        = r at hs ⊢
      generalize gmresStepT (lift A) (lift M) j (storeN s) = t at hs ⊢
      obtain ⟨s', out⟩ := r
      obtain ⟨t1, t2⟩ := t
      obtain ⟨hs1, hs2⟩ := hs
      simp only [] at hs1 hs2
      subst hs1 hs2
      rcases t2 with _ | st
      · have hg : s'.g[j + 1] = (storeN s').g (j + 1) := basisV_get _ _ _
        simp only [Option.map_none, hg, RCOps.cabs_real, Spec.LinearAlgebra.rle_real,
          decide_eq_true_eq]
        split_ifs with hc
        · simp [CG.statusOf]
        · exact ih (j + 1) s'
      · cases st <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · simp [Impl.LinearAlgebra.GMRES.cycle, cycleT, hj]

/-- The basis combination at `ℝ` on `X`, through `toLp`, is `combineT` on `WithLp 2 X`, for every
`c ≤ m`, basis and coefficients.
Proof: routine (`forAllIn'_range'_foldl`, `List.range_eq_range'`; `basisV_get`,
`CG.axpy_eq_add_smul'`; `List.foldl_hom` for `toLp`, which is additive). -/
theorem combine_real (c : ℕ) (hc : c ≤ m) (basis : Vector X (m + 1)) (y : Vector ℝ m) :
    WithLp.toLp 2 (Impl.LinearAlgebra.GMRES.combine (K := ℝ) c hc basis y) =
      combineT c (basisL basis) (basisV y) := by
  unfold Impl.LinearAlgebra.GMRES.combine combineT
  simp only [Id.run, bind, pure]
  rw [forAllIn'_range'_foldl 0 c (Nat.zero_le _) _ (fun i u => u + basisV y i • basisV basis i),
    List.range_eq_range', Nat.sub_zero]
  · rw [← WithLp.toLp_zero 2 (V := X)]
    exact (List.foldl_hom (WithLp.toLp 2) fun u i => rfl).symm
  · intro a ha s
    have ha' : a < c := (Std.Rco.mem_iff.mp ha).2
    simp only [basisV_get, CG.axpy_eq_add_smul']

/-- The loop over the cycles at `ℝ` on `X` is `gmresOuterT` on `WithLp 2 X` for `lift A` and
`lift M`, for every operator, preconditioner, threshold, budget, fuel, counters, iterate and
storage (a later cycle reuses the storage as the Impl does): the iterate (through `toLp`), the
status (through `CG.statusOf`), the iterations and the cycles.
Proof: routine (induction on the fuel; `start_real` on the storage with `g` reset
(`basisV_replicate`), `cycle_real`, `backSolve_real`, `combine_real`; `lift_toLp`, `norm_toLp`,
`innerNorm_eq_norm₂`, `rle_real`, `req_real`; `by_cases` on the three tests and on the outcome of
the cycle). -/
theorem outer_real (A M : X → X) (b : X) (thr : ℝ) (maxIt : ℕ) :
    ∀ (fuel its cycles : ℕ) (x : X) (s : Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m),
      (WithLp.toLp 2 (Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt
            fuel its cycles x s).1,
          (Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt fuel its
            cycles x s).2.2.1,
          (Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt fuel its
            cycles x s).2.2.2.1,
          (Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt fuel its
            cycles x s).2.2.2.2) =
        ((gmresOuterT (lift A) (lift M) (WithLp.toLp 2 b) thr maxIt m fuel its cycles
            (WithLp.toLp 2 x) (storeN s)).1,
          CG.statusOf (gmresOuterT (lift A) (lift M) (WithLp.toLp 2 b) thr maxIt m fuel its cycles
            (WithLp.toLp 2 x) (storeN s)).2.1,
          (gmresOuterT (lift A) (lift M) (WithLp.toLp 2 b) thr maxIt m fuel its cycles
            (WithLp.toLp 2 x) (storeN s)).2.2.1,
          (gmresOuterT (lift A) (lift M) (WithLp.toLp 2 b) thr maxIt m fuel its cycles
            (WithLp.toLp 2 x) (storeN s)).2.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro its cycles x s
    rfl
  | succ fuel ih =>
    intro its cycles x s
    obtain ⟨basis, h, cs, sn, g, w, z⟩ := s
    unfold Impl.LinearAlgebra.GMRES.outer gmresOuterT
    simp only [lift_toLp, ← WithLp.toLp_sub, norm_toLp, innerNorm_eq_norm₂,
      Spec.LinearAlgebra.rle_real, Spec.LinearAlgebra.req_real, decide_eq_true_eq]
    by_cases h1 : norm₂ ℝ (b - A x) ≤ thr
    · simp [h1, CG.statusOf]
    by_cases h2 : norm₂ ℝ (b - A x) = 0
    · simp [h2, CG.statusOf]
    by_cases h3 : maxIt ≤ its
    · simp [h1, h2, h3, CG.statusOf]
    simp only [h1, h2, h3, ↓reduceIte]
    set s0 : Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m :=
      ⟨basis, h, cs, sn, Vector.replicate (m + 1) 0, A x, z⟩ with hs0
    have e0 : storeN s0 =
        { storeN (⟨basis, h, cs, sn, g, w, z⟩ : Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m)
          with g := fun _ => 0 } := by
      simp [s0, storeN, basisV_replicate]
    have hcr := cycle_real A M thr (maxIt - its) 0
      (Impl.LinearAlgebra.GMRES.start s0 (b - A x) (norm₂ ℝ (b - A x)))
    rw [start_real, e0] at hcr
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hcr
    show (_, _, _, _) = _
    rw [← hs1, ← hs2, ← hs3]
    set C := Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr
      (maxIt - its) 0 (Impl.LinearAlgebra.GMRES.start s0 (b - A x) (norm₂ ℝ (b - A x))) with hC
    have hy := backSolve_real (m := m) (min C.2.2.1 m) (Nat.min_le_right _ m) C.1.h C.1.g
    have hu := combine_real (m := m) (min C.2.2.1 m) (Nat.min_le_right _ m) C.1.basis
      (Impl.LinearAlgebra.GMRES.backSolve (R := ℝ) (min C.2.2.1 m) (Nat.min_le_right _ m) C.1.h
        C.1.g)
    rw [hy] at hu
    generalize ht : (cycleT (lift A) (lift M) m thr (maxIt - its) 0
      (startT { storeN (⟨basis, h, cs, sn, g, w, z⟩ :
        Impl.LinearAlgebra.GMRES.Storage ℝ ℝ X m) with g := fun _ => 0 }
        (WithLp.toLp 2 (b - A x)) (norm₂ ℝ (b - A x)))).2.2.2 = t4 at hs4 ⊢
    rcases t4 with _ | st
    · rw [Option.map_none] at hs4
      rw [hs4]
      dsimp only [storeN] at hu ⊢
      rw [← hu, lift_toLp, ← WithLp.toLp_add]
      exact ih _ _ _ _
    · rw [Option.map_some] at hs4
      rw [hs4]
      dsimp only [storeN] at hu ⊢
      rw [← hu, lift_toLp, ← WithLp.toLp_add]

end SciLeanReborn.Spec.LinearAlgebra.GMRES

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov SciLeanReborn.Spec.LinearAlgebra.L2
open scoped NumLean.AdjointSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- Restarted GMRES at `ℝ` on `X` is `gmresT` on `WithLp 2 X`: for operators that ignore their
buffers (the base `gmres`), `gmresInPlace (K := ℝ)` has the iterate (through `WithLp.ofLp`), the
status (through `CG.statusOf`) and the iterations of
`gmresT (lift A) (lift M) (toLp b) (toLp x0) cfg.rtol cfg.atol cfg.maxIter m` with
`m = if restart = 0 then cfg.maxIter else restart`; `matvecs` is the iterations plus the cycles
plus `1` and `residualNorm` is `norm₂ ℝ (b - A x)` of that iterate, for every operator,
preconditioner and data.
Proof: routine (`GMRES.outer_real` from the zero storage (`zero_real`); `cgThresholdT` is the
threshold of `gmresInPlace`; `innerNorm_eq_norm₂`, `norm_toLp`, `rmax_real`). -/
theorem gmres_real (A M : X → X) (b x0 : X)
    (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig ℝ) (restart : ℕ) :
    let r := Impl.LinearAlgebra.gmresInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => M r)
      restart
    let t := gmresT (lift A) (lift M) (WithLp.toLp 2 b) (WithLp.toLp 2 x0) cfg.rtol cfg.atol
      cfg.maxIter (if restart = 0 then cfg.maxIter else restart)
    r.x = WithLp.ofLp t.1 ∧ r.status = CG.statusOf t.2.1 ∧ r.iterations = t.2.2.1 ∧
      r.matvecs = t.2.2.1 + t.2.2.2 + 1 ∧
      r.residualNorm = norm₂ ℝ (b - A (WithLp.ofLp t.1)) := by
  intro r t
  have h := GMRES.outer_real (m := if restart = 0 then cfg.maxIter else restart) A M b
    (max (cfg.rtol * norm₂ ℝ b) cfg.atol) cfg.maxIter (cfg.maxIter + 1) 0 0 x0
    (Impl.LinearAlgebra.GMRES.Storage.zero (R := ℝ) (K := ℝ) (X := X)
      (if restart = 0 then cfg.maxIter else restart))
  rw [GMRES.zero_real] at h
  simp only [r, t, Impl.LinearAlgebra.gmresInPlace, gmresT, cgThresholdT, rmax_real,
    innerNorm_eq_norm₂, norm_toLp] at h ⊢
  generalize Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b
    (max (cfg.rtol * norm₂ ℝ b) cfg.atol) cfg.maxIter (cfg.maxIter + 1) 0 0 x0
    (Impl.LinearAlgebra.GMRES.Storage.zero (R := ℝ) (K := ℝ) (X := X)
      (if restart = 0 then cfg.maxIter else restart)) = o at h ⊢
  generalize gmresOuterT (lift A) (lift M) (WithLp.toLp 2 b) (max (cfg.rtol * norm₂ ℝ b) cfg.atol)
    cfg.maxIter (if restart = 0 then cfg.maxIter else restart) (cfg.maxIter + 1) 0 0
    (WithLp.toLp 2 x0) GMRESStoreT.zero = ot at h ⊢
  obtain ⟨ox, ow, os, oi, oc⟩ := o
  obtain ⟨tx, ts, ti, tc⟩ := ot
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2 h3 h4
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **GMRES minimizes the residual** at `ℝ` on `X` (the statement of the base `gmres_minimizes`,
with `gmres (K := ℝ) A b x0 cfg (fun v => v) restart` unfolded to
`gmresInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r) restart`): for a linear `A`,
without preconditioning and without a restart within the run (`restart = 0` or
`iterations ≤ restart`), the returned `x` lies in `x₀ + K_k(A, r₀)` with `k = iterations` and
`r₀ = b - A x₀`, and minimizes `norm₂ ℝ (b - A y)` over it, for every status.
Proof: routine (`gmres_real` with `M = fun v => v`: the result is `gmresT` on `WithLp 2 X` for
`liftLin A`; then `gmresT_minimizes` there, read back on `X` by `mem_krylov_lift` and
`norm_toLp`). -/
theorem gmres_minimizes (A : X →ₗ[ℝ] X) (b x0 : X)
    (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig ℝ) (restart : ℕ)
    (r : SciLeanReborn.LinearAlgebra.Result ℝ X)
    (hr : Impl.LinearAlgebra.gmresInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r)
      restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ SciLeanReborn.LinearAlgebra.krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ SciLeanReborn.LinearAlgebra.krylov A (b - A x0) r.iterations,
        norm₂ ℝ (b - A r.x) ≤ norm₂ ℝ (b - A (x0 + y)) := by
  have h := gmres_real (⇑A) (fun v => v) b x0 cfg restart
  simp only [lift_id, ← coe_liftLin] at h
  rw [hr] at h
  obtain ⟨hx, -, hi, -, -⟩ := h
  rw [hi] at hrestart
  obtain ⟨hmem, hmin⟩ := gmresT_minimizes (liftLin A) (WithLp.toLp 2 b) (WithLp.toLp 2 x0)
    cfg.rtol cfg.atol cfg.maxIter restart hrestart
  rw [hx, hi]
  exact ⟨(mem_krylov_lift (⇑A) (b - A x0) _ _).mp hmem,
    fun y hy => hmin (WithLp.toLp 2 y) ((mem_krylov_lift (⇑A) (b - A x0) y _).mpr hy)⟩

end SciLeanReborn.Spec.LinearAlgebra
