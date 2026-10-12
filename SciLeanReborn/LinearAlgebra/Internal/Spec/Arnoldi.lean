module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Ritz
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import SciLeanReborn.LinearAlgebra.Internal.Spec.QR
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the Arnoldi process at `ℝ` is the Theory recurrence

The storage of `Impl.LinearAlgebra.Arnoldi` is read as that of the Mathlib-only mirror in
`Theory/Arnoldi.lean` on `E := ℝ^[I]`: the nested basis `Tensor (ℝ^[I]) (Fin (k + 1))` through
`Arnoldi.basisN` (row `i` for `i ≤ k`, `0` after) and the flat `(k + 1) × k` storage through
`Arnoldi.hN` (entry `(a, b)` at `QR.flatIdx`, `0` outside). Writes are `Function.update` and
`setEntry` (`basisN_set`, `hN_set`). Every kernel at `ℝ` is its mirror, with no hypothesis on the
data:

* `mgs_real`: the `for_all_fast` Gram–Schmidt loop is the fold of `mgsStepT` over
  `List.range (j + 1)` (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result`); the coefficient
  `Tensor.dot v w` is the `InnerProductSpace` inner by `dot_eq_inner_tensor` (GAP(N16));
* `step_real` (`rnorm_eq_norm_tensor`, `req_real`, `by_cases` on the Theory-form test `‖w‖ = 0`);
* `loop_real` (induction on the fuel);
* `arnoldi_real`: the vectors `vec` (the body of the base `Arnoldi.vec`, through `curry` of the
  `uncurry` of the nested basis, `curry_uncurry`), the matrix `matrixEquiv h` (through
  `QR.matrixEquiv_reindex`) and `steps` of `Impl.LinearAlgebra.arnoldi A b k` are those of
  `arnoldiT A b k`.

The base theorems `arnoldi_orthonormal`, `arnoldi_span`, `arnoldi_relation` and
`arnoldi_breakdown` are stated here exactly as in the base file (with `Arnoldi.vec` for the base
accessor, which is the same definition), from `arnoldiT_orthonormal`, `arnoldiT_span`,
`arnoldiT_relation`, `arnoldiT_hessenberg`, `arnoldiT_subdiag_pos`, `arnoldiT_h_breakdown`,
`arnoldiT_invariant` and, for the characteristic polynomial, `arnoldiT_charpoly_dvd`
(`charpoly_dvd_of_invariant` on `Fin nI → ℝ` for `finvecEquiv.conj A`).

-- GAP(N19): NumLean has no reasoning lemmas for `Tensor.curry` / `Tensor.uncurry`, and no
`HasFlatRepr.LawfulZero` instance for a tensor of tensors; `curry_uncurry`, `curry_zero` and
`get_zero_nested` are proved here.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.Arnoldi

open NumLean SciLeanReborn.Impl.LinearAlgebra SciLeanReborn.Theory.LinearAlgebra.Krylov

/-! ### Nested tensors -/

section Curry

variable {X : Type} {I J : Type} {Ks : ℕ → Type} {K : Type} {nX nI nJ : ℕ}
  [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] [TensorType Ks] [Inhabited K]

/-- Casting the storage there and back is the identity.
Proof: routine (`subst`). -/
theorem cast_cast_data {a b : ℕ} (h : a = b) (h' : b = a) (d : Ks a) : h' ▸ h ▸ d = d := by
  subst h; rfl

/-- `curry` undoes `uncurry`. GAP(N19).
Proof: routine (`cast_cast_data`). -/
theorem curry_uncurry (x : Tensor (Tensor X J) I) : x.uncurry.curry = x := by
  cases x with
  | mk d =>
    simp only [Tensor.curry, Tensor.uncurry]
    exact congrArg Tensor.mk (cast_cast_data _ _ d)

/-- The `curry` of the zero tensor is the zero tensor of tensors. GAP(N19).
Proof: routine (both storages are `replicate _ 0`; `subst` on the size). -/
theorem curry_zero [Zero K] : (0 : Tensor X (I × J)).curry = (0 : Tensor (Tensor X J) I) := by
  have key : ∀ {a b : ℕ} (h : a = b), h ▸ VectorType.replicate (As := Ks) a (0 : K) =
      VectorType.replicate b 0 := by
    intro a b h; subst h; rfl
  simp only [Tensor.curry, Tensor.zero_def]
  exact congrArg Tensor.mk (key _)

end Curry

/-! ### Reading the storage -/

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
  fun a b => if hab : a < k + 1 ∧ b < k then h.get (QR.flatIdx (k + 1) k a b hab.1 hab.2) else 0

/-- A write of the flat storage is `setEntry` of the read storage.
Proof: routine (`QR.ent_set`). -/
theorem hN_set (h : ℝ^[(k + 1) * k]) (i j : ℕ) (hi : i < k + 1) (hj : j < k) (x : ℝ) :
    hN (h.set (QR.flatIdx (k + 1) k i j hi hj) x) = setEntry (hN h) i j x := by
  funext a b
  simp only [hN, setEntry]
  by_cases hab : a < k + 1 ∧ b < k
  · simp only [hab, and_self, ↓reduceDIte]
    have := QR.ent_set h i j hi hj x ⟨a, hab.1⟩ ⟨b, hab.2⟩
    simp only [QR.ent] at this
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

/-! ### The kernels at `ℝ` -/

/-- The Gram–Schmidt loop `mgs` at `ℝ` is `mgsT`, for every basis, `w` and storage.
Proof: routine (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result` with the invariant: the state
read through `hN` is the fold of `mgsStepT` over `List.range i`; `dot_eq_inner_tensor`,
`hN_set`). -/
theorem mgs_real [Inhabited ℝ] (j : ℕ) (hj : j < k) (basis : Tensor (ℝ^[I]) (Fin (k + 1)))
    (w : ℝ^[I]) (h : ℝ^[(k + 1) * k]) :
    ((Arnoldi.mgs j hj basis w h).1, hN (Arnoldi.mgs j hj basis w h).2) =
      mgsT j (basisN basis) w (hN h) := by
  unfold Arnoldi.mgs mgsT
  simp only [Id.run]
  rw [LU.forAllIn'_rco_mprod]
  refine LU.forAllIn'_rco_result 0 (j + 1) (Nat.zero_le _) _ _
    (fun i (s : MProd (ℝ^[I]) (ℝ^[(k + 1) * k])) =>
      (s.fst, hN s.snd) = (List.range i).foldl (mgsStepT j (basisN basis)) (w, hN h))
    (fun s => (s.fst, hN s.snd) = (List.range (j + 1)).foldl (mgsStepT j (basisN basis)) (w, hN h))
    rfl ?_ (fun s hs => hs)
  intro i hi s hs
  have hi' : i < j + 1 := (Std.Rco.mem_iff.mp hi).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
  simp only [LU.id_pure, mgsStepT, basisN, show i < k + 1 by omega, ↓reduceDIte,
    dot_eq_inner_tensor, hN_set]

/-- Step `j` at `ℝ` is `stepT`, for every operator, basis and storage.
Proof: routine (`mgs_real`, `rnorm_eq_norm_tensor`, `hN_set`, `basisN_set`; `by_cases` on the
Theory-form test `‖w‖ = 0` with `req_real`). -/
theorem step_real [Inhabited ℝ] (A : ℝ^[I] → ℝ^[I]) (j : ℕ) (hj : j < k)
    (basis : Tensor (ℝ^[I]) (Fin (k + 1))) (h : ℝ^[(k + 1) * k]) :
    (basisN (Arnoldi.step A j hj basis h).1, hN (Arnoldi.step A j hj basis h).2.1,
        (Arnoldi.step A j hj basis h).2.2) = stepT A j (basisN basis) (hN h) := by
  have hV : basisN basis j = basis.get ⟨j, by omega⟩ := by
    simp [basisN, show j < k + 1 by omega]
  have hm := mgs_real j hj basis (A (basis.get ⟨j, by omega⟩)) h
  unfold Arnoldi.step stepT
  rw [hV, ← hm]
  simp only [rnorm_eq_norm_tensor, req_real]
  by_cases hb : ‖(Arnoldi.mgs j hj basis (A (basis.get ⟨j, by omega⟩)) h).1‖ = 0
  · simp only [hb, decide_true, ↓reduceIte]
    rw [hN_set]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hN_set, basisN_set]

/-- The loop at `ℝ` is `loopT`, for every operator, fuel, index, basis and storage.
Proof: routine (induction on the fuel; `step_real`; `by_cases` on `j < k` and on the continuation
flag). -/
theorem loop_real [Inhabited ℝ] (A : ℝ^[I] → ℝ^[I]) :
    ∀ (fuel j : ℕ) (basis : Tensor (ℝ^[I]) (Fin (k + 1))) (h : ℝ^[(k + 1) * k]),
      (basisN (Arnoldi.loop A fuel j basis h).1, hN (Arnoldi.loop A fuel j basis h).2.1,
          (Arnoldi.loop A fuel j basis h).2.2) = loopT A k fuel j (basisN basis) (hN h)
  | 0, j, basis, h => rfl
  | fuel + 1, j, basis, h => by
    unfold Arnoldi.loop loopT
    by_cases hj : j < k
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hs := step_real A j hj basis h
      rw [← hs]
      generalize Arnoldi.step A j hj basis h = r at hs ⊢
      obtain ⟨b', h', c⟩ := r
      cases c
      · rfl
      · exact loop_real A fuel (j + 1) b' h'
    · simp only [hj, ↓reduceDIte, ↓reduceIte]

/-- The vector `vⱼ` of `a`: the body of the base `Arnoldi.vec` (which this Spec cannot import),
row `j` of `a.basis` through `curry`; `Arnoldi.vec a j` is `vec a j` by definition.
Proof: not applicable (definition). -/
noncomputable def vec (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k) (j : Fin (k + 1)) : ℝ^[I] :=
  have : Inhabited ℝ := ⟨0⟩
  a.basis.curry[j]

/-- A row of the zero tensor of tensors is zero (NumLean has no `LawfulZero` instance for
`ℝ^[I]`, so `Tensor.getElem_zero` does not apply). GAP(N19).
Proof: routine (`HasFlatRepr.ext`, both storages are `replicate _ 0`). -/
theorem get_zero_nested [Inhabited ℝ] {n : ℕ} (i : Fin n) :
    (0 : Tensor (ℝ^[I]) (Fin n)).get i = 0 := by
  apply HasFlatRepr.ext (Ks := Vector ℝ)
  intro j h
  rw [← Tensor.getElem_eq_get, Tensor.getComp_getElem_eq_get]
  simp only [Tensor.zero_def]
  show _ = VectorType.get (VectorType.replicate (As := Vector ℝ) (nI * 1) (0 : ℝ)) j h
  simp

/-- The start of the basis storage, `(0 : ℝ^[k + 1, I]).curry` with row `0` set to `v`, read as
`Function.update 0 0 v`.
Proof: routine (`basisN_set`, `curry_zero`, `get_zero_nested`). -/
theorem basisN_init [Inhabited ℝ] (v : ℝ^[I]) :
    basisN (((0 : ℝ^[k + 1, I]).curry).set 0 v) =
      Function.update (fun _ => (0 : ℝ^[I])) 0 v := by
  rw [show (0 : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ from rfl, basisN_set]
  congr 1
  funext i
  simp only [basisN, curry_zero]
  split_ifs
  · exact get_zero_nested _
  · rfl

/-- The read of the zero flat storage is zero.
Proof: routine (`Tensor.getElem_zero`). -/
theorem hN_zero : hN (0 : ℝ^[(k + 1) * k]) = fun _ _ => 0 := by
  funext a b
  simp only [hN]
  split_ifs
  · rw [← Tensor.getElem_eq_get, Tensor.getElem_zero]
  · rfl

/-- `arnoldi` at `ℝ` is `arnoldiT` on `E := ℝ^[I]`: the vectors (`vec`, through `curry` of the
`uncurry` of the nested basis), the matrix `H̄ₖ` (through `matrixEquiv`) and `steps`, for every
operator, `b` and `k`.
Proof: routine (`rnorm_eq_norm_tensor`, `req_real`; `by_cases` on `‖b‖ = 0`; `basisN_set`,
`basisN_curry_zero`, `hN_zero`, `loop_real`; `curry_uncurry`, `QR.matrixEquiv_reindex`). -/
theorem arnoldi_real (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) (k : ℕ) :
    (∀ j : Fin (k + 1), vec (Impl.LinearAlgebra.arnoldi A b k) j = (arnoldiT A b k).basis j) ∧
      Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.arnoldi A b k).h = (arnoldiT A b k).h ∧
      (Impl.LinearAlgebra.arnoldi A b k).steps = (arnoldiT A b k).steps := by
  let _ : Inhabited ℝ := ⟨0⟩
  unfold Impl.LinearAlgebra.arnoldi arnoldiT
  simp only [rnorm_eq_norm_tensor, req_real]
  by_cases hb : ‖b‖ = 0
  · simp only [hb, decide_true, ↓reduceIte]
    refine ⟨fun j => ?_, ?_, trivial⟩
    · simp only [vec, curry_zero, Tensor.getElem_eq_get, get_zero_nested]
    · ext i j
      simp [Tensor.matrixEquiv]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hl := loop_real A k 0 (((0 : ℝ^[k + 1, I]).curry).set 0 ((1 / ‖b‖) • b))
      (0 : ℝ^[(k + 1) * k])
    rw [basisN_init, hN_zero] at hl
    rw [← hl]
    generalize Arnoldi.loop A k 0 _ _ = r
    obtain ⟨b', h', s⟩ := r
    refine ⟨fun j => ?_, ?_, rfl⟩
    · simp only [vec, curry_uncurry, basisN, j.2, ↓reduceDIte, Tensor.getElem_eq_get]
    · ext i j
      rw [QR.matrixEquiv_reindex]
      show QR.ent h' i j = hN h' i j
      simp only [hN, i.2, j.2, and_self, ↓reduceDIte]
      rfl

end SciLeanReborn.Spec.LinearAlgebra.Arnoldi

/-! ### The base theorems -/

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov
open SciLeanReborn.LinearAlgebra (krylov)

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The Arnoldi vectors of `arnoldi` are those of `arnoldiT`, as functions.
Proof: routine (`Arnoldi.arnoldi_real`). -/
theorem arnoldi_vec_eq (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) (k : ℕ) :
    Arnoldi.vec (Impl.LinearAlgebra.arnoldi A b k) = (arnoldiT A b k).basis :=
  funext (Arnoldi.arnoldi_real A b k).1

/-- The base `arnoldi_orthonormal`: for `b ≠ 0`, `steps ≤ k`, the vectors `v₀, …, v_steps` are
orthonormal and the rows after `steps` are zero.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_orthonormal`). -/
theorem arnoldi_orthonormal (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k) (ha : Impl.LinearAlgebra.arnoldi A b k = a) :
    a.steps ≤ k ∧
      Orthonormal ℝ (fun j : {j : Fin (k + 1) // (j : ℕ) ≤ a.steps} => Arnoldi.vec a j) ∧
      ∀ j : Fin (k + 1), a.steps < (j : ℕ) → Arnoldi.vec a j = 0 := by
  subst ha
  rw [arnoldi_vec_eq, (Arnoldi.arnoldi_real A b k).2.2]
  exact arnoldiT_orthonormal (A : ℝ^[I] → ℝ^[I]) hb k

/-- The base `arnoldi_span`: `span {v₀, …, vⱼ} = K_{j+1}(A, b)` for `j ≤ steps`.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_span`). -/
theorem arnoldi_span (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k) (ha : Impl.LinearAlgebra.arnoldi A b k = a)
    (j : Fin (k + 1)) (hj : (j : ℕ) ≤ a.steps) :
    Submodule.span ℝ (Arnoldi.vec a '' Set.Iic j) = krylov A b ((j : ℕ) + 1) := by
  subst ha
  rw [arnoldi_vec_eq]
  rw [(Arnoldi.arnoldi_real A b k).2.2] at hj
  exact arnoldiT_span A b k j hj

/-- The base `arnoldi_relation`: `A vⱼ = ∑ᵢ hᵢⱼ vᵢ` for every `j < k`, `H̄ₖ` upper Hessenberg,
and a positive subdiagonal before the breakdown.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_relation`, `arnoldiT_hessenberg`,
`arnoldiT_subdiag_pos`). -/
theorem arnoldi_relation (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k) (ha : Impl.LinearAlgebra.arnoldi A b k = a) :
    (∀ j : Fin k, A (Arnoldi.vec a j.castSucc) =
        ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • Arnoldi.vec a i) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → Tensor.matrixEquiv (K := ℝ) a.h i j = 0) ∧
      ∀ j : Fin k, (j : ℕ) < a.steps → 0 < Tensor.matrixEquiv (K := ℝ) a.h j.succ j := by
  subst ha
  rw [arnoldi_vec_eq, (Arnoldi.arnoldi_real A b k).2.1, (Arnoldi.arnoldi_real A b k).2.2]
  exact ⟨arnoldiT_relation A b k, arnoldiT_hessenberg A b k, arnoldiT_subdiag_pos A b k⟩

/-- At a breakdown, the leading `(steps + 1) × (steps + 1)` block of `H̄ₖ` of `arnoldiT` on
`ℝ^[I]` has a characteristic polynomial dividing that of `A` in the coordinates of `finvecEquiv`.
Proof: routine (`charpoly_dvd_of_invariant` on `Fin nI → ℝ` for `finvecEquiv.conj A` and the
vectors `finvecEquiv vᵢ`, `i ≤ steps`: linearly independent by `arnoldiT_orthonormal`, and
`A vⱼ = Σ_{i ≤ steps} hᵢⱼ vᵢ` by `arnoldiT_relation`, since `vᵢ = 0` for `i > steps`
(`arnoldiT_basis_zero`)). -/
theorem arnoldiT_charpoly_dvd (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) {b : ℝ^[I]} (hb : b ≠ 0) (k : ℕ)
    (hs : (arnoldiT A b k).steps < k) :
    (Matrix.submatrix (arnoldiT A b k).h (Fin.castLE (Nat.le_succ_of_le hs))
        (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣
      ((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly := by
  set e := Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ) with he
  set s := (arnoldiT A b k).steps with hsdef
  set V := (arnoldiT A b k).basis with hV
  set H := (arnoldiT A b k).h with hH
  let v : Fin (s + 1) → (Fin nI → ℝ) := fun i => e (V (Fin.castLE (Nat.le_succ_of_le hs) i))
  refine charpoly_dvd_of_invariant (e.conj A) v ?_ _ ?_
  · have hli := (arnoldiT_orthonormal (A : ℝ^[I] → ℝ^[I]) hb k).2.1.linearIndependent
    let f : Fin (s + 1) → {j : Fin (k + 1) // (j : ℕ) ≤ s} :=
      fun i => ⟨Fin.castLE (Nat.le_succ_of_le hs) i, by simp only [Fin.val_castLE]; omega⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have := congrArg (fun z => ((z.1 : Fin (k + 1)) : ℕ)) hxy
      simp only [f, Fin.val_castLE] at this
      exact Fin.ext this
    exact (hli.comp f hf).map' e.toLinearMap e.ker
  · intro j
    let jk : Fin k := Fin.castLE (Nat.succ_le_of_lt hs) j
    have hcol : (Fin.castLE (Nat.le_succ_of_le hs) j : Fin (k + 1)) = jk.castSucc := Fin.ext rfl
    have hrel := arnoldiT_relation A b k jk
    simp only [v, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, hcol]
    rw [hrel, map_sum]
    simp only [map_smul, Matrix.submatrix_apply]
    let g : ℕ → (Fin nI → ℝ) := fun i =>
      if hi : i < k + 1 then H ⟨i, hi⟩ jk • e (V ⟨i, hi⟩) else 0
    have h1 : ∑ i : Fin (k + 1), H i jk • e (V i) = ∑ i ∈ Finset.range (k + 1), g i := by
      rw [← Fin.sum_univ_eq_sum_range g]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [g, i.2, ↓reduceDIte]
    have h2 : ∑ i : Fin (s + 1), H (Fin.castLE (Nat.le_succ_of_le hs) i) jk •
        e (V (Fin.castLE (Nat.le_succ_of_le hs) i)) = ∑ i ∈ Finset.range (s + 1), g i := by
      rw [← Fin.sum_univ_eq_sum_range g]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [g, show (i : ℕ) < k + 1 by omega, ↓reduceDIte]
        rfl
    rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ (show s + 1 ≤ k + 1 by omega)]
    have h3 : ∑ i ∈ Finset.Ico (s + 1) (k + 1), g i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hi' := Finset.mem_Ico.mp hi
        simp only [g, show i < k + 1 by omega, ↓reduceDIte]
        rw [hV, arnoldiT_basis_zero (A : ℝ^[I] → ℝ^[I]) b k ⟨i, by omega⟩ (by
          simp only; omega), map_zero, smul_zero]
    rw [h3, add_zero]

/-- The base `arnoldi_breakdown`: at a breakdown (`steps < k`, `b ≠ 0`), `h[steps + 1, steps] = 0`,
`K_{steps+1}(A, b)` is `A`-invariant, and the characteristic polynomial of the leading
`(steps + 1) × (steps + 1)` block of `H̄ₖ` divides that of `A`.
Proof: routine (`Arnoldi.arnoldi_real`; `arnoldiT_h_breakdown`, `arnoldiT_invariant`,
`arnoldiT_charpoly_dvd`). -/
theorem arnoldi_breakdown (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ I k) (ha : Impl.LinearAlgebra.arnoldi A b k = a)
    (hs : a.steps < k) :
    Tensor.matrixEquiv (K := ℝ) a.h (Fin.succ ⟨a.steps, hs⟩) ⟨a.steps, hs⟩ = 0 ∧
      (∀ x ∈ krylov A b (a.steps + 1), A x ∈ krylov A b (a.steps + 1)) ∧
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣
        ((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly := by
  subst ha
  rw [(Arnoldi.arnoldi_real A b k).2.1]
  have hst := (Arnoldi.arnoldi_real A b k).2.2
  generalize (Impl.LinearAlgebra.arnoldi (A : ℝ^[I] → ℝ^[I]) b k).steps = s at hs hst ⊢
  subst hst
  exact ⟨arnoldiT_h_breakdown (A : ℝ^[I] → ℝ^[I]) b k hs, arnoldiT_invariant A hb k hs,
    arnoldiT_charpoly_dvd A hb k hs⟩

end SciLeanReborn.Spec.LinearAlgebra
