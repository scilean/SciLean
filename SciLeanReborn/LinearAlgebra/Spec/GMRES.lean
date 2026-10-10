module

public import SciLeanReborn.LinearAlgebra.Impl.GMRES
public import SciLeanReborn.LinearAlgebra.Theory.GMRES
public import SciLeanReborn.LinearAlgebra.Spec.Arnoldi
public import SciLeanReborn.LinearAlgebra.Spec.CG
public import SciLeanReborn.LinearAlgebra.Spec.Lanczos
public import SciLeanReborn.LinearAlgebra.Spec.Schur

/-!
# Spec: the GMRES cycle kernels at `ℝ` are the Theory recurrences

The storage of `Impl.LinearAlgebra.GMRES.Storage` is read as that of `GMRESStoreT` on
`E := ℝ^[I]`, as `Spec/Arnoldi.lean` and `Spec/Lanczos.lean` do: the nested basis through
`Arnoldi.basisN`, the flat Hessenberg storage through `Arnoldi.hN`, and the vectors `cs`, `sn`, `g`
through `Lanczos.vecN` (entry `i` for `i < k`, `0` after); writes are `setEntry` (`hN_set`) and
`Function.update` (`basisN_set`, `vecN_set`). Every kernel at `ℝ`, for operators that ignore
their buffers (`fun x _ => A x`, `fun r _ => M r`), is its mirror, with no hypothesis on the data:

* `zero_real`, `start_real`: `Storage.zero` and `start`;
* `applyRotations_real` and `rotate_real`: the rotation pass (the `for_all_fast` loop is the fold
  of `rotPassStepT`) and the new rotation (`givens_real`);
* `step_real`: `GMRES.step` is `gmresStepT` (`Arnoldi.mgs_real`, `rnorm_eq_norm_tensor`,
  `req_real`; GAP(N16)), the outcome through `CG.statusOf`;
* `cycle_real`: `GMRES.cycle` is `cycleT` (induction on the fuel);
* `backSolve_real` and `combine_real`: back substitution (the nested `for_all_fast` loops are the
  folds of `backStepT`) and the basis combination.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.GMRES

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov
open SciLeanReborn.Spec.LinearAlgebra.Arnoldi (mgs_real basisN basisN_set hN hN_set hN_zero
  curry_zero get_zero_nested)
open SciLeanReborn.Spec.LinearAlgebra.Lanczos (vecN vecN_set vecN_zero)

variable {I : Type} {nI : ℕ} [IndexType I nI] {m : ℕ}

/-- The storage of a cycle read as the Theory storage.
Proof: not applicable (definition). -/
noncomputable def storeN [Inhabited ℝ] (s : Impl.LinearAlgebra.GMRES.Storage ℝ I m) :
    GMRESStoreT (ℝ^[I]) :=
  ⟨basisN s.basis, hN s.h, vecN s.cs, vecN s.sn, vecN s.g⟩

/-- Reading the flat storage at `flatIdx` is `hN`.
Proof: routine (unfold `hN`). -/
theorem hN_get (h : ℝ^[(m + 1) * m]) (i j : ℕ) (hi : i < m + 1) (hj : j < m) :
    h.get (Impl.LinearAlgebra.QR.flatIdx (m + 1) m i j hi hj) = hN h i j := by
  simp [hN, hi, hj]

/-- Reading a vector at an index below its size is `vecN`.
Proof: routine (unfold `vecN`). -/
theorem vecN_get {k : ℕ} (x : ℝ^[k]) (i : ℕ) (hi : i < k) : x.get ⟨i, hi⟩ = vecN x i := by
  simp [vecN, hi]

/-- The read of the zero basis storage is zero.
Proof: routine (`basisN`, `curry_zero`, `get_zero_nested`). -/
theorem basisN_curry_zero [Inhabited ℝ] :
    basisN ((0 : ℝ^[m + 1, I]).curry) = fun _ => (0 : ℝ^[I]) := by
  funext i
  simp only [basisN, curry_zero]
  split_ifs
  · exact get_zero_nested _
  · rfl

/-- The zero storage at `ℝ` is the zero Theory storage.
Proof: routine (`basisN_curry_zero`, `hN_zero`, `vecN_zero`). -/
theorem zero_real [Inhabited ℝ] :
    storeN (Impl.LinearAlgebra.GMRES.Storage.zero (R := ℝ) (I := I) m) = GMRESStoreT.zero := by
  simp only [storeN, Impl.LinearAlgebra.GMRES.Storage.zero, GMRESStoreT.zero, basisN_curry_zero,
    hN_zero, vecN_zero]

/-- `start` at `ℝ` is `startT`.
Proof: routine (`basisN_set`, `vecN_set`). -/
theorem start_real [Inhabited ℝ] (s : Impl.LinearAlgebra.GMRES.Storage ℝ I m) (r : ℝ^[I])
    (beta : ℝ) :
    storeN (Impl.LinearAlgebra.GMRES.start s r beta) = startT (storeN s) r beta := by
  obtain ⟨basis, h, cs, sn, g, w, z⟩ := s
  simp only [storeN, Impl.LinearAlgebra.GMRES.start, startT]
  rw [show (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ from rfl, basisN_set, vecN_set _ 0 (Nat.succ_pos m)]

/-- The rotation pass at `ℝ` is `applyRotationsT`, for every rotations and storage.
Proof: routine (`LU.forAllIn'_rco_result` with the invariant: the state read through `hN` is the
fold of `rotPassStepT` over `List.range i`; `hN_get`, `vecN_get`, `hN_set`). -/
theorem applyRotations_real (j : ℕ) (hj : j < m) (cs sn : ℝ^[m]) (h : ℝ^[(m + 1) * m]) :
    hN (Impl.LinearAlgebra.GMRES.applyRotations j hj cs sn h) =
      applyRotationsT j (vecN cs) (vecN sn) (hN h) := by
  unfold Impl.LinearAlgebra.GMRES.applyRotations applyRotationsT
  simp only [Id.run]
  refine Spec.LinearAlgebra.LU.forAllIn'_rco_result 0 j (Nat.zero_le _) h _
    (fun i s => hN s = (List.range i).foldl (rotPassStepT j (vecN cs) (vecN sn)) (hN h))
    (fun s => hN s = (List.range j).foldl (rotPassStepT j (vecN cs) (vecN sn)) (hN h))
    rfl ?_ (fun s hs => hs)
  intro i hi s hs
  have hi' : i < j := (Std.Rco.mem_iff.mp hi).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
  simp only [Spec.LinearAlgebra.LU.id_pure, rotPassStepT, hN_set, hN_get, vecN_get]

/-- The new rotation at `ℝ` is `rotateT`, for every storage: `h` read through `hN` and `g`, `cs`,
`sn` through `vecN`.
Proof: routine (`givens_real`, `hN_get`, `vecN_get`, `hN_set`, `vecN_set`). -/
theorem rotate_real (j : ℕ) (hj : j < m) (h : ℝ^[(m + 1) * m]) (g : ℝ^[m + 1]) (cs sn : ℝ^[m]) :
    (hN (Impl.LinearAlgebra.GMRES.rotate j hj h g cs sn).1,
        vecN (Impl.LinearAlgebra.GMRES.rotate j hj h g cs sn).2.1,
        vecN (Impl.LinearAlgebra.GMRES.rotate j hj h g cs sn).2.2.1,
        vecN (Impl.LinearAlgebra.GMRES.rotate j hj h g cs sn).2.2.2) =
      rotateT j (hN h) (vecN g) (vecN cs) (vecN sn) := by
  unfold Impl.LinearAlgebra.GMRES.rotate rotateT
  simp only [Spec.LinearAlgebra.Schur.givens_real, hN_get, vecN_get, hN_set, vecN_set]

/-- The step at `ℝ` is `gmresStepT`, for every operator, preconditioner and storage: the storage
(through `storeN`) and the outcome (through `CG.statusOf`).
Proof: routine (`Arnoldi.mgs_real`, `rnorm_eq_norm_tensor`, `applyRotations_real`,
`rotate_real`, `hN_set`, `basisN_set`; `by_cases` on the Theory-form tests `‖w‖ = 0` with
`req_real`, and `rⱼⱼ = 0`). -/
theorem step_real [Inhabited ℝ] (A M : ℝ^[I] → ℝ^[I]) (j : ℕ) (hj : j < m)
    (s : Impl.LinearAlgebra.GMRES.Storage ℝ I m) :
    storeN (Impl.LinearAlgebra.GMRES.step (fun x _ => A x) (fun r _ => M r) j hj s).1 =
        (gmresStepT A M j (storeN s)).1 ∧
      (Impl.LinearAlgebra.GMRES.step (fun x _ => A x) (fun r _ => M r) j hj s).2 =
        (gmresStepT A M j (storeN s)).2.map CG.statusOf := by
  obtain ⟨basis, h, cs, sn, g, w, z⟩ := s
  have hV : basisN basis j = basis.get ⟨j, by omega⟩ := by
    simp [basisN, show j < m + 1 by omega]
  have hm := mgs_real j hj basis (A (M (basis.get ⟨j, by omega⟩))) h
  unfold Impl.LinearAlgebra.GMRES.step gmresStepT
  simp only [storeN, hV]
  generalize Impl.LinearAlgebra.Arnoldi.mgs j hj basis (A (M (basis.get ⟨j, by omega⟩))) h = p
    at hm ⊢
  obtain ⟨w', h'⟩ := p
  have hm1 : w' = (mgsT j (basisN basis) (A (M (basis.get ⟨j, by omega⟩))) (hN h)).1 :=
    (Prod.mk.inj hm).1
  have hm2 : hN h' = (mgsT j (basisN basis) (A (M (basis.get ⟨j, by omega⟩))) (hN h)).2 :=
    (Prod.mk.inj hm).2
  dsimp only
  rw [← hm1, ← hm2]
  generalize hh2 : Impl.LinearAlgebra.GMRES.applyRotations j hj cs sn
    (h'.set (Impl.LinearAlgebra.QR.flatIdx (m + 1) m (j + 1) j (by omega) hj)
      (RNorm.rnorm w')) = h2
  have e2 := applyRotations_real j hj cs sn
    (h'.set (Impl.LinearAlgebra.QR.flatIdx (m + 1) m (j + 1) j (by omega) hj) (RNorm.rnorm w'))
  rw [hh2, hN_set, rnorm_eq_norm_tensor] at e2
  have e3 := rotate_real j hj h2 g cs sn
  rw [e2] at e3
  generalize Impl.LinearAlgebra.GMRES.rotate j hj h2 g cs sn = rr at e3 ⊢
  obtain ⟨h3, g3, cs3, sn3⟩ := rr
  dsimp only at e3 ⊢
  set T := rotateT j (applyRotationsT j (vecN cs) (vecN sn) (setEntry (hN h') (j + 1) j ‖w'‖))
    (vecN g) (vecN cs) (vecN sn) with hT
  have e3h : hN h3 = T.1 := congrArg (fun p => p.1) e3
  have e3g : vecN g3 = T.2.1 := congrArg (fun p => p.2.1) e3
  have e3c : vecN cs3 = T.2.2.1 := congrArg (fun p => p.2.2.1) e3
  have e3s : vecN sn3 = T.2.2.2 := congrArg (fun p => p.2.2.2) e3
  simp only [rnorm_eq_norm_tensor, req_real, decide_eq_true_eq, hN_get]
  rw [← e3h, ← e3g, ← e3c, ← e3s]
  split_ifs with hb hr
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨?_, rfl⟩
    dsimp only
    rw [basisN_set]

/-- The cycle loop at `ℝ` is `cycleT`, for every operator, preconditioner, threshold, fuel, index
and storage: the storage (through `storeN`), the steps, the solution columns and the outcome
(through `CG.statusOf`).
Proof: routine (induction on the fuel; `step_real`; `rabs_real`, `rle_real`; `by_cases` on `j < m`
and on the outcome of the step). -/
theorem cycle_real [Inhabited ℝ] (A M : ℝ^[I] → ℝ^[I]) (thr : ℝ) :
    ∀ (fuel j : ℕ) (s : Impl.LinearAlgebra.GMRES.Storage ℝ I m),
      storeN (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).1 =
          (cycleT A M m thr fuel j (storeN s)).1 ∧
        (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).2.1 =
          (cycleT A M m thr fuel j (storeN s)).2.1 ∧
        (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).2.2.1 =
          (cycleT A M m thr fuel j (storeN s)).2.2.1 ∧
        (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr fuel j s).2.2.2 =
          (cycleT A M m thr fuel j (storeN s)).2.2.2.map CG.statusOf := by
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
      generalize Impl.LinearAlgebra.GMRES.step (fun x _ => A x) (fun r _ => M r) j hj s = r
        at hs ⊢
      generalize gmresStepT A M j (storeN s) = t at hs ⊢
      obtain ⟨s', out⟩ := r
      obtain ⟨t1, t2⟩ := t
      obtain ⟨hs1, hs2⟩ := hs
      simp only [] at hs1 hs2
      subst hs1 hs2
      rcases t2 with _ | st
      · have hg : s'.g.get ⟨j + 1, by omega⟩ = (storeN s').g (j + 1) := vecN_get _ _ _
        simp only [Option.map_none, hg, Spec.LinearAlgebra.rabs_real,
          Spec.LinearAlgebra.rle_real, decide_eq_true_eq]
        split_ifs with hc
        · simp [CG.statusOf]
        · exact ih (j + 1) s'
      · cases st <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · simp [Impl.LinearAlgebra.GMRES.cycle, cycleT, hj]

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
Proof: routine (`LU.forAllIn'_rco_result` over the rows with the invariant `vecN y` is the fold of
`backStepT`; the inner loop is `forAllIn'_range'_foldl`; `hN_get`, `vecN_get`, `vecN_set`). -/
theorem backSolve_real (c : ℕ) (hc : c ≤ m) (h : ℝ^[(m + 1) * m]) (g : ℝ^[m + 1]) :
    vecN (Impl.LinearAlgebra.GMRES.backSolve c hc h g) = backSolveT c (hN h) (vecN g) := by
  unfold Impl.LinearAlgebra.GMRES.backSolve backSolveT
  simp only [Id.run]
  refine Spec.LinearAlgebra.LU.forAllIn'_rco_result 0 c (Nat.zero_le _) 0 _
    (fun r y => vecN y = (List.range r).foldl (backStepT c (hN h) (vecN g)) (fun _ => 0))
    (fun y => vecN y = (List.range c).foldl (backStepT c (hN h) (vecN g)) (fun _ => 0))
    (by simpa using vecN_zero) ?_ (fun s hs => hs)
  intro r hr y hy
  have hr' : r < c := (Std.Rco.mem_iff.mp hr).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hy]
  simp only [bind, pure, backStepT]
  rw [forAllIn'_range'_foldl _ _ _ _ (fun l acc => acc - hN h (c - 1 - r) l * vecN y l)]
  · simp only [vecN_set, hN_get, vecN_get]
  · intro a ha s
    simp only [hN_get, vecN_get]
  · omega

/-- The basis combination at `ℝ` is `combineT`, for every `c ≤ m`, basis and coefficients.
Proof: routine (`forAllIn'_range'_foldl`, `List.range_eq_range'`; `basisN`, `vecN_get`). -/
theorem combine_real [Inhabited ℝ] (c : ℕ) (hc : c ≤ m) (basis : Tensor (ℝ^[I]) (Fin (m + 1)))
    (y : ℝ^[m]) :
    Impl.LinearAlgebra.GMRES.combine c hc basis y = combineT c (basisN basis) (vecN y) := by
  unfold Impl.LinearAlgebra.GMRES.combine combineT
  simp only [Id.run, bind, pure]
  rw [forAllIn'_range'_foldl 0 c (Nat.zero_le _) _ (fun i u => u + vecN y i • basisN basis i),
    List.range_eq_range', Nat.sub_zero]
  intro a ha s
  have ha' : a < c := (Std.Rco.mem_iff.mp ha).2
  simp only [vecN_get, basisN, show a < m + 1 by omega, ↓reduceDIte]

end SciLeanReborn.Spec.LinearAlgebra.GMRES
