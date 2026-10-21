module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.GMRES
public import SciLeanReborn.LinearAlgebra.Internal.Theory.GMRES
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import SciLeanReborn.LinearAlgebra.Internal.Spec.QR
public import SciLeanReborn.LinearAlgebra.Internal.Spec.CG
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Lanczos
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Schur

/-!
# Spec: the GMRES cycle kernels at `ℝ` are the Theory recurrences

The storage of `Impl.LinearAlgebra.GMRES.Storage` is read as that of `GMRESStoreT` on
`E := ℝ^[I]`: the nested basis through `basisN` (row `i` for `i ≤ m`, `0` after), the flat
Hessenberg storage through `hN` (entry `(a, b)` at `QR.flatIdx`, `0` outside), and the vectors
`cs`, `sn`, `g` through `Lanczos.vecN` (entry `i` for `i < k`, `0` after); writes are `setEntry`
(`hN_set`) and
`Function.update` (`basisN_set`, `vecN_set`). Every kernel at `ℝ`, for operators that ignore
their buffers (`fun x _ => A x`, `fun r _ => M r`), is its mirror, with no hypothesis on the data:

* `zero_real`, `start_real`: `Storage.zero` and `start`;
* `applyRotations_real` and `rotate_real`: the rotation pass (the `for_all_fast` loop is the fold
  of `rotPassStepT`) and the new rotation (`givens_real`);
* `mgs_real`: the temporary real Gram–Schmidt loop `GMRES.mgs` is the fold of `mgsStepT` over
  `List.range (j + 1)` (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result`; `dot_eq_inner_tensor`,
  GAP(N16));
* `step_real`: `GMRES.step` is `gmresStepT` (`mgs_real`, `rnorm_eq_norm_tensor`,
  `req_real`; GAP(N16)), the outcome through `CG.statusOf`;
* `cycle_real`: `GMRES.cycle` is `cycleT` (induction on the fuel);
* `backSolve_real` and `combine_real`: back substitution (the nested `for_all_fast` loops are the
  folds of `backStepT`) and the basis combination;
* `outer_real`: the loop over the cycles `GMRES.outer` is `gmresOuterT` for every storage (a later
  cycle reuses it, `start_real` with `g` reset), by induction on the fuel;
* `gmres_real`: `gmresInPlace` at `ℝ` for operators that ignore their buffers has the iterate, the
  status (through `CG.statusOf`), the iterations, `matvecs = iterations + cycles + 1` and the
  recomputed `residualNorm` of `gmresT`, from the zero storage (`zero_real`);
* `gmres_minimizes`: the base theorem at `ℝ`, from `gmres_real` with `M = fun v => v` and
  `gmresT_minimizes` of `Theory/GMRES.lean`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.GMRES

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov
open SciLeanReborn.Spec.LinearAlgebra.Lanczos (vecN vecN_set vecN_zero)

/-! ### The nested-tensor storage (temporary)

**Temporary**, to be deleted with `Impl.LinearAlgebra.GMRES.mgs` by the GMRES step of the
generalization plan (Phase 2): the readings of the real nested-tensor basis and of the flat
Hessenberg storage, and `mgs_real`, moved unchanged from the former `Spec/Arnoldi.lean` (Arnoldi
and Lanczos no longer use a nested-tensor basis).

-- GAP(N19): NumLean has no reasoning lemmas for `Tensor.curry`, and no `HasFlatRepr.LawfulZero`
instance for a tensor of tensors; `curry_zero` and `get_zero_nested` are proved here.
-/

section Nested

variable {X : Type} {I J : Type} {Ks : Type} {K : Type} {nX nI nJ : ℕ}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-- The `curry` of the zero tensor is the zero tensor of tensors. GAP(N19).
Proof: routine (both storages are `replicate _ 0`, sizes equal by `Nat.mul_assoc`). -/
theorem curry_zero [Zero K] : (0 : Tensor X (I × J)).curry = (0 : Tensor (Tensor X J) I) := by
  simp only [Tensor.curry, Tensor.zero_def, Tensor.mk.injEq]
  rw [Nat.mul_assoc]

end Nested

section Storage

variable {I : Type} {nI : ℕ} [IndexType I nI] {k : ℕ}

/-- Reading a nested tensor at the index just written.
Proof: routine (`Tensor.getElem_set_eq`). -/
theorem get_set_self' [Inhabited ℝ] (y : Tensor (ℝ^[I]) (Fin (k + 1))) (i : Fin (k + 1))
    (v : ℝ^[I]) : (y.set i v).get i = v := by
  simpa [Tensor.getElem_eq_get, Tensor.setElem_eq_set] using Tensor.getElem_set_eq y i v trivial

/-- Reading a nested tensor at an index other than the one written.
Proof: routine (`Tensor.getElem_set_ne`). -/
theorem get_set_of_ne' [Inhabited ℝ] (y : Tensor (ℝ^[I]) (Fin (k + 1))) {i l : Fin (k + 1)}
    (v : ℝ^[I]) (h : i ≠ l) : (y.set i v).get l = y.get l := by
  simpa [Tensor.getElem_eq_get, Tensor.setElem_eq_set] using
    Tensor.getElem_set_ne y i l v trivial trivial h

/-- The basis storage of the Impl read as the Theory basis `V : ℕ → ℝ^[I]`: row `i` for
`i ≤ k`, `0` after.
Proof: not applicable (definition). -/
noncomputable def basisN [Inhabited ℝ] (basis : Tensor (ℝ^[I]) (Fin (k + 1))) : ℕ → ℝ^[I] :=
  fun i => if hi : i < k + 1 then basis.get ⟨i, hi⟩ else 0

/-- The flat `(k + 1) × k` storage of the Impl read as the Theory storage `H : ℕ → ℕ → ℝ`:
entry `(a, b)` for `a ≤ k`, `b < k`, `0` elsewhere.
Proof: not applicable (definition). -/
noncomputable def hN (h : ℝ^[(k + 1) * k]) : ℕ → ℕ → ℝ :=
  fun a b => if hab : a < k + 1 ∧ b < k then h.get (Impl.LinearAlgebra.QR.flatIdx (k + 1) k a b
    hab.1 hab.2) else 0

/-- A write of the flat storage is `setEntry` of the read storage.
Proof: routine (`QR.ent_set`). -/
theorem hN_set (h : ℝ^[(k + 1) * k]) (i j : ℕ) (hi : i < k + 1) (hj : j < k) (x : ℝ) :
    hN (h.set (Impl.LinearAlgebra.QR.flatIdx (k + 1) k i j hi hj) x) = setEntry (hN h) i j x := by
  funext a b
  simp only [hN, setEntry]
  by_cases hab : a < k + 1 ∧ b < k
  · simp only [hab, and_self, ↓reduceDIte]
    have := Spec.LinearAlgebra.QR.ent_set h i j hi hj x ⟨a, hab.1⟩ ⟨b, hab.2⟩
    simp only [Spec.LinearAlgebra.QR.ent] at this
    rw [this]
  · simp only [hab, ↓reduceDIte]
    split_ifs with he
    · exact absurd ⟨he.1 ▸ hi, he.2 ▸ hj⟩ hab
    · rfl

/-- A write of the basis storage is `Function.update` of the read basis.
Proof: routine (`get_set_self'`, `get_set_of_ne'`). -/
theorem basisN_set [Inhabited ℝ] (basis : Tensor (ℝ^[I]) (Fin (k + 1))) (i : ℕ) (hi : i < k + 1)
    (v : ℝ^[I]) : basisN (basis.set ⟨i, hi⟩ v) = Function.update (basisN basis) i v := by
  funext a
  simp only [basisN]
  by_cases ha : a < k + 1
  · by_cases hai : a = i
    · subst hai
      simp only [ha, ↓reduceDIte, Function.update_self, get_set_self']
    · simp only [ha, ↓reduceDIte, Function.update_of_ne hai, basisN]
      exact get_set_of_ne' basis (i := ⟨i, hi⟩) (l := ⟨a, ha⟩) v
        (fun e => hai (congrArg Fin.val e).symm)
  · have hai : a ≠ i := fun e => ha (by omega)
    simp only [ha, ↓reduceDIte, Function.update_of_ne hai, basisN]

/-- The temporary Gram–Schmidt loop `GMRES.mgs` at `ℝ` is `mgsT`, for every basis, `w` and
storage.
Proof: routine (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result` with the invariant: the state
read through `hN` is the fold of `mgsStepT` over `List.range i`; `dot_eq_inner_tensor`,
`hN_set`). -/
theorem mgs_real [Inhabited ℝ] (j : ℕ) (hj : j < k) (basis : Tensor (ℝ^[I]) (Fin (k + 1)))
    (w : ℝ^[I]) (h : ℝ^[(k + 1) * k]) :
    ((Impl.LinearAlgebra.GMRES.mgs j hj basis w h).1,
        hN (Impl.LinearAlgebra.GMRES.mgs j hj basis w h).2) =
      mgsT j (basisN basis) w (hN h) := by
  unfold Impl.LinearAlgebra.GMRES.mgs mgsT
  simp only [Id.run]
  rw [Spec.LinearAlgebra.LU.forAllIn'_rco_mprod]
  refine Spec.LinearAlgebra.LU.forAllIn'_rco_result 0 (j + 1) (Nat.zero_le _) _ _
    (fun i (s : MProd (ℝ^[I]) (ℝ^[(k + 1) * k])) =>
      (s.fst, hN s.snd) = (List.range i).foldl (mgsStepT j (basisN basis)) (w, hN h))
    (fun s => (s.fst, hN s.snd) = (List.range (j + 1)).foldl (mgsStepT j (basisN basis)) (w, hN h))
    rfl ?_ (fun s hs => hs)
  intro i hi s hs
  have hi' : i < j + 1 := (Std.Rco.mem_iff.mp hi).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
  simp only [Spec.LinearAlgebra.LU.id_pure, mgsStepT, basisN, show i < k + 1 by omega,
    ↓reduceDIte, dot_eq_inner_tensor, hN_set]

/-- A row of the zero tensor of tensors is zero (NumLean has no `LawfulZero` instance for
`ℝ^[I]`, so `Tensor.getElem_zero` does not apply). GAP(N19).
Proof: routine (`HasFlatRepr.ext`, both storages are `replicate _ 0`). -/
theorem get_zero_nested [Inhabited ℝ] {n : ℕ} (i : Fin n) :
    (0 : Tensor (ℝ^[I]) (Fin n)).get i = 0 := by
  apply HasFlatRepr.ext (Ks := Array ℝ)
  intro j h
  rw [← Tensor.getElem_eq_get, Tensor.getComp_getElem_eq_get]
  simp only [Tensor.zero_def]
  rw [ArrayType.get_replicate]
  show (0 : ℝ) = ArrayType.get (ArrayType.replicate (Ks := Array ℝ) (nI * 1) (0 : ℝ)) j _
  rw [ArrayType.get_replicate]

/-- The read of the zero flat storage is zero.
Proof: routine (`Tensor.getElem_zero`). -/
theorem hN_zero : hN (0 : ℝ^[(k + 1) * k]) = fun _ _ => 0 := by
  funext a b
  simp only [hN]
  split_ifs
  · rw [← Tensor.getElem_eq_get, Tensor.getElem_zero]
  · rfl

end Storage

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
Proof: routine (`mgs_real`, `rnorm_eq_norm_tensor`, `applyRotations_real`,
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
  generalize Impl.LinearAlgebra.GMRES.mgs j hj basis (A (M (basis.get ⟨j, by omega⟩))) h = p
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

/-- The loop over the cycles at `ℝ` is `gmresOuterT`, for every operator, preconditioner,
threshold, budget, fuel, counters, iterate and storage (a later cycle reuses the storage as the
Impl does): the iterate, the status (through `CG.statusOf`), the iterations and the cycles.
Proof: routine (induction on the fuel; `start_real` on the storage with `g` reset (`vecN_zero`),
`cycle_real`, `backSolve_real`, `combine_real`; `rnorm_eq_norm_tensor`, `rle_real`, `req_real`;
`by_cases` on the three tests and on the outcome of the cycle). -/
theorem outer_real [Inhabited ℝ] (A M : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) (thr : ℝ) (maxIt : ℕ) :
    ∀ (fuel its cycles : ℕ) (x : ℝ^[I]) (s : Impl.LinearAlgebra.GMRES.Storage ℝ I m),
      ((Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt fuel its
            cycles x s).1,
          (Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt fuel its
            cycles x s).2.2.1,
          (Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt fuel its
            cycles x s).2.2.2.1,
          (Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b thr maxIt fuel its
            cycles x s).2.2.2.2) =
        ((gmresOuterT A M b thr maxIt m fuel its cycles x (storeN s)).1,
          CG.statusOf (gmresOuterT A M b thr maxIt m fuel its cycles x (storeN s)).2.1,
          (gmresOuterT A M b thr maxIt m fuel its cycles x (storeN s)).2.2.1,
          (gmresOuterT A M b thr maxIt m fuel its cycles x (storeN s)).2.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro its cycles x s
    rfl
  | succ fuel ih =>
    intro its cycles x s
    obtain ⟨basis, h, cs, sn, g, w, z⟩ := s
    unfold Impl.LinearAlgebra.GMRES.outer gmresOuterT
    simp only [rnorm_eq_norm_tensor, Spec.LinearAlgebra.rle_real, Spec.LinearAlgebra.req_real,
      decide_eq_true_eq]
    by_cases h1 : ‖b - A x‖ ≤ thr
    · simp [h1, CG.statusOf]
    by_cases h2 : ‖b - A x‖ = 0
    · simp [h2, CG.statusOf]
    by_cases h3 : maxIt ≤ its
    · simp [h1, h2, h3, CG.statusOf]
    simp only [h1, h2, h3, ↓reduceIte]
    have e0 : storeN (⟨basis, h, cs, sn, 0, A x, z⟩ : Impl.LinearAlgebra.GMRES.Storage ℝ I m) =
        { storeN (⟨basis, h, cs, sn, g, w, z⟩ : Impl.LinearAlgebra.GMRES.Storage ℝ I m) with
          g := fun _ => 0 } := by
      simp [storeN, vecN_zero]
    have hcr := cycle_real A M thr (maxIt - its) 0
      (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)
    rw [start_real, e0] at hcr
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hcr
    rw [← hs1, ← hs2, ← hs3]
    have hy := backSolve_real (m := m) (min (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).2.2.1 m) (Nat.min_le_right _ m)
      (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).1.h (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).1.g
    have hu := combine_real (m := m) (min (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).2.2.1 m) (Nat.min_le_right _ m)
      (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).1.basis
      (Impl.LinearAlgebra.GMRES.backSolve (min (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).2.2.1 m) (Nat.min_le_right _ m)
        (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).1.h (Impl.LinearAlgebra.GMRES.cycle (fun x _ => A x) (fun r _ => M r) thr (maxIt - its) 0
        (Impl.LinearAlgebra.GMRES.start ⟨basis, h, cs, sn, 0, A x, z⟩ (b - A x) ‖b - A x‖)).1.g)
    rw [hy] at hu
    generalize ht : (cycleT A M m thr (maxIt - its) 0
      (startT { storeN (⟨basis, h, cs, sn, g, w, z⟩ : Impl.LinearAlgebra.GMRES.Storage ℝ I m) with
        g := fun _ => 0 } (b - A x) ‖b - A x‖)).2.2.2 = t4 at hs4 ⊢
    rcases t4 with _ | st
    · rw [Option.map_none] at hs4
      rw [hs4]
      dsimp only [storeN] at hu ⊢
      rw [← hu]
      exact ih _ _ _ _
    · rw [Option.map_some] at hs4
      rw [hs4]
      dsimp only [storeN] at hu ⊢
      rw [← hu]

end SciLeanReborn.Spec.LinearAlgebra.GMRES

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Restarted GMRES at `ℝ` is `gmresT`: for operators that ignore their buffers (the base `gmres`),
`gmresInPlace` has the iterate, the status (through `CG.statusOf`) and the iterations of
`gmresT A M b x0 cfg.rtol cfg.atol maxIt m`, `maxIt = GMRES.maxIters nI cfg.maxIter` and
`m = if restart = 0 then maxIt else restart`; `matvecs` is the iterations plus the cycles plus `1`
and `residualNorm` is `‖b - A x‖` of that iterate, for every operator, preconditioner and data.
Proof: routine (`GMRES.outer_real` from the zero storage (`zero_real`); `cgThresholdT` is
`CG.threshold`; `rnorm_eq_norm_tensor`). -/
theorem gmres_real (A M : ℝ^[I] → ℝ^[I]) (b x0 : ℝ^[I])
    (cfg : SciLeanReborn.LinearAlgebra.Config ℝ) (restart : ℕ) :
    let r := Impl.LinearAlgebra.gmresInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r) restart
    let maxIt := Impl.LinearAlgebra.GMRES.maxIters nI cfg.maxIter
    let t := gmresT A M b x0 cfg.rtol cfg.atol maxIt (if restart = 0 then maxIt else restart)
    r.x = t.1 ∧ r.status = CG.statusOf t.2.1 ∧ r.iterations = t.2.2.1 ∧
      r.matvecs = t.2.2.1 + t.2.2.2 + 1 ∧ r.residualNorm = ‖b - A t.1‖ := by
  intro r maxIt t
  let _ : Inhabited ℝ := ⟨0⟩
  have h := GMRES.outer_real (m := if restart = 0 then maxIt else restart) A M b
    (max (cfg.rtol * ‖b‖) cfg.atol) maxIt (maxIt + 1) 0 0 x0
    (Impl.LinearAlgebra.GMRES.Storage.zero (R := ℝ) (I := I) (if restart = 0 then maxIt else restart))
  rw [GMRES.zero_real] at h
  simp only [r, t, maxIt, Impl.LinearAlgebra.gmresInPlace, gmresT, cgThresholdT, rmax_real,
    rnorm_eq_norm_tensor] at h ⊢
  generalize Impl.LinearAlgebra.GMRES.outer (fun x _ => A x) (fun r _ => M r) b
    (max (cfg.rtol * ‖b‖) cfg.atol) (Impl.LinearAlgebra.GMRES.maxIters nI cfg.maxIter)
    (Impl.LinearAlgebra.GMRES.maxIters nI cfg.maxIter + 1) 0 0 x0
    (Impl.LinearAlgebra.GMRES.Storage.zero
      (if restart = 0 then Impl.LinearAlgebra.GMRES.maxIters nI cfg.maxIter else restart)) = o
    at h ⊢
  generalize gmresOuterT A M b (max (cfg.rtol * ‖b‖) cfg.atol)
    (Impl.LinearAlgebra.GMRES.maxIters nI cfg.maxIter)
    (if restart = 0 then Impl.LinearAlgebra.GMRES.maxIters nI cfg.maxIter else restart)
    (Impl.LinearAlgebra.GMRES.maxIters nI cfg.maxIter + 1) 0 0 x0 GMRESStoreT.zero = ot at h ⊢
  obtain ⟨ox, ow, os, oi, oc⟩ := o
  obtain ⟨tx, ts, ti, tc⟩ := ot
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2 h3 h4
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **GMRES minimizes the residual** at `ℝ` (the statement of the base `gmres_minimizes`, with
`gmres A b x0 cfg (fun v => v) restart` unfolded to
`gmresInPlace (fun x _ => A x) b x0 cfg (fun r _ => r) restart`): for a linear `A`, without
preconditioning and without a restart within the run (`restart = 0` or `iterations ≤ restart`),
the returned `x` lies in `x₀ + K_k(A, r₀)` with `k = iterations` and `r₀ = b - A x₀`, and minimizes
`‖b - A y‖` over it, for every status.
Proof: routine (`gmres_real` with `M = fun v => v`: the result is `gmresT`; then
`gmresT_minimizes`). -/
theorem gmres_minimizes (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b x0 : ℝ^[I])
    (cfg : SciLeanReborn.LinearAlgebra.Config ℝ) (restart : ℕ)
    (r : SciLeanReborn.LinearAlgebra.Result ℝ (ℝ^[I]))
    (hr : Impl.LinearAlgebra.gmresInPlace (fun x _ => A x) b x0 cfg (fun r _ => r) restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ SciLeanReborn.LinearAlgebra.krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ SciLeanReborn.LinearAlgebra.krylov A (b - A x0) r.iterations,
        ‖b - A r.x‖ ≤ ‖b - A (x0 + y)‖ := by
  have h := gmres_real (⇑A) (fun v => v) b x0 cfg restart
  simp only at h
  rw [hr] at h
  obtain ⟨hx, -, hi, -, -⟩ := h
  rw [hi] at hrestart
  rw [hx, hi]
  exact gmresT_minimizes A b x0 cfg.rtol cfg.atol _ restart hrestart

end SciLeanReborn.Spec.LinearAlgebra
