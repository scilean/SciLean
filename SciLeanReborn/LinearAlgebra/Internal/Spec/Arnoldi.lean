module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Ritz
public import SciLeanReborn.LinearAlgebra.Internal.Spec.CG
public import SciLeanReborn.LinearAlgebra.Internal.Spec.L2
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import SciLeanReborn.LinearAlgebra.Internal.Spec.QR
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the Arnoldi process at `ℝ` is the Theory recurrence, on a generic state type

`Impl.LinearAlgebra.arnoldi` at `K := ℝ` on a state type
`{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X]` computes `arnoldiT` of `Theory/Arnoldi.lean` on the inner product space
`E := WithLp 2 X` (the scoped instances of `NumLean.AdjointSpace`; the transport lemmas are in
`Spec/L2.lean`) for the operator `L2.lift A`. The storage of the Impl is read as that of the Theory
mirror: the basis `Vector X (k + 1)` through `basisV` (entry `i` for `i ≤ k`, `0` after) and `toLp`
(`basisL`), and the flat `(k + 1) × k` storage `Vector ℝ ((k + 1) * k)` through `hV` (entry
`(a, b)` at `QR.flatIdx`, `0` outside). Writes are `Function.update` and `setEntry` (`basisV_set`,
`basisL_set`, `hV_set`). Every kernel at `ℝ` is its mirror, with no hypothesis on the data:

* `mgs_real`: the `for_all_fast` Gram–Schmidt loop is the fold of `mgsStepT` over
  `List.range (j + 1)` (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result`); the coefficient
  `inner ℝ v w` of `X` is that of `WithLp 2 X` (`L2.inner_toLp`) and the update
  `axpy (-hᵢⱼ) vᵢ w` is `w - hᵢⱼ • vᵢ` (`L2.toLp_axpy`);
* `step_real` (`L2.innerNorm_eq_norm₂`, `L2.norm_toLp`, `make_real`, `req_real`, `by_cases` on the
  Theory-form test `‖w‖ = 0`);
* `loop_real` (induction on the fuel);
* `arnoldi_real`: the vectors `Arnoldi.vec` (`basis[j]` of the `Array` of the basis, through
  `toLp`), the matrix `matrixEquiv h` (through `matrixEquiv_hMatrix`) and `steps` of
  `Impl.LinearAlgebra.arnoldi A b k` are those of `arnoldiT (lift A) (toLp b) k`.

`mgs_real_tensor` is the same loop at `X := ℝ^[I]` against `mgsT` on `E := ℝ^[I]`
(`inner_eq_inner_tensor`, GAP(N16)), for the GMRES Spec, which stays at `ℝ^[I]`.

The base theorems `arnoldi_orthonormal`, `arnoldi_span`, `arnoldi_relation` and
`arnoldi_breakdown` are stated here exactly as in the base file (with `Impl.LinearAlgebra.Arnoldi.vec`
for the base accessor, its one-line delegation), from `arnoldiT_orthonormal`, `arnoldiT_span`,
`arnoldiT_relation`, `arnoldiT_hessenberg`, `arnoldiT_subdiag_pos`, `arnoldiT_h_breakdown`,
`arnoldiT_invariant` and `arnoldiT_charpoly_dvd` at `WithLp 2 X` for `L2.liftLin A`, read back
on `X`: inner products by `L2.inner_toLp`, spans and Krylov spaces as images by the inverse of
`WithLp.linearEquiv` (`Submodule.span_image`, `L2.krylov_lift`, `L2.mem_krylov_lift`), sums by
`WithLp.toLp_sum`, and the characteristic polynomial of `liftLin A` is that of `A`
(`LinearEquiv.charpoly_conj`). `arnoldiT_charpoly_dvd` (on any finite dimensional inner product
space) is `charpoly_dvd_of_invariant` for the orthonormal vectors `v₀, …, v_steps`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.Arnoldi

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov SciLeanReborn.Spec.LinearAlgebra.L2
open scoped NumLean.AdjointSpace

/-! ### Scalars at `ℝ` -/

/-- At `ℝ`, the real `K` `RCOps.make x 0` (the subdiagonal entry and the scaling of the Impl) is
`x`.
Proof: routine (`make x 0 = x + 0 * I`). -/
@[simp] theorem make_real (x : ℝ) : (RCOps.make x 0 : ℝ) = x := by
  show (algebraMap ℝ ℝ) x + (algebraMap ℝ ℝ) 0 * RCLike.I = x
  simp

/-! ### Reading the storage -/

section Storage

variable {E : Type} [Zero E]

/-- A basis `Vector E n` of the Impl read as the Theory basis `V : ℕ → E`: entry `i` for `i < n`,
`0` after.
Proof: not applicable (definition). -/
def basisV {n : ℕ} (basis : Vector E n) : ℕ → E :=
  fun i => if hi : i < n then basis[i] else 0

/-- A write of the basis is `Function.update` of the read basis.
Proof: routine (`Vector.getElem_set`). -/
theorem basisV_set {n : ℕ} (basis : Vector E n) (i : ℕ) (hi : i < n) (v : E) :
    basisV (basis.set i v hi) = Function.update (basisV basis) i v := by
  funext a
  by_cases ha : a < n
  · by_cases hai : a = i
    · subst hai
      simp [basisV, ha]
    · simp [basisV, ha, Function.update_of_ne hai, Ne.symm hai]
  · have hai : a ≠ i := fun e => ha (by omega)
    simp [basisV, ha, Function.update_of_ne hai]

/-- The zero basis reads as zero.
Proof: routine (`Vector.getElem_replicate`). -/
theorem basisV_replicate {n : ℕ} : basisV (Vector.replicate n (0 : E)) = fun _ => 0 := by
  funext a
  simp only [basisV]
  split_ifs <;> simp

end Storage

variable {k : ℕ}

/-- The flat `(k + 1) × k` storage of the Impl read as the Theory storage `H : ℕ → ℕ → ℝ`:
entry `(a, b)` for `a ≤ k`, `b < k`, `0` elsewhere.
Proof: not applicable (definition). -/
def hV (h : Vector ℝ ((k + 1) * k)) : ℕ → ℕ → ℝ :=
  fun a b => if hab : a < k + 1 ∧ b < k then
    h[Impl.LinearAlgebra.QR.flatIdx (k + 1) k a b hab.1 hab.2] else 0

/-- A write of the flat storage is `setEntry` of the read storage.
Proof: routine (`Vector.getElem_set`, `QR.flatIdx_inj`). -/
theorem hV_set (h : Vector ℝ ((k + 1) * k)) (i j : ℕ) (hi : i < k + 1) (hj : j < k) (x : ℝ) :
    hV (h.set (Impl.LinearAlgebra.QR.flatIdx (k + 1) k i j hi hj) x
        (Impl.LinearAlgebra.QR.flatIdx (k + 1) k i j hi hj).2) = setEntry (hV h) i j x := by
  funext a b
  simp only [hV, setEntry]
  by_cases hab : a < k + 1 ∧ b < k
  · simp only [hab, and_self, ↓reduceDIte, Fin.getElem_fin, Vector.getElem_set]
    by_cases he : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := he
      simp
    · simp only [he, ↓reduceIte]
      refine if_neg' fun e => he ?_
      have := QR.flatIdx_inj hi hj hab.1 hab.2 (Fin.ext e)
      exact ⟨this.1.symm, this.2.symm⟩
  · simp only [hab, ↓reduceDIte]
    split_ifs with he
    · exact absurd ⟨he.1 ▸ hi, he.2 ▸ hj⟩ hab
    · rfl

/-- The zero flat storage reads as zero.
Proof: routine (`Vector.getElem_replicate`). -/
theorem hV_replicate : hV (Vector.replicate ((k + 1) * k) (0 : ℝ)) = fun _ _ => 0 := by
  funext a b
  simp only [hV]
  split_ifs <;> simp

/-- The matrix `K^[k + 1, k]` of the flat storage, read through `matrixEquiv`, is the Theory
matrix of the read storage.
Proof: routine (`Tensor.getElem_ofFn`). -/
theorem matrixEquiv_hMatrix (h : Vector ℝ ((k + 1) * k)) :
    Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.Arnoldi.hMatrix (K := ℝ) h) =
      Matrix.of fun (i : Fin (k + 1)) (j : Fin k) => hV h i j := by
  ext i j
  have := Tensor.getElem_ofFn (X := ℝ) (fun ij : Fin (k + 1) × Fin k =>
    h[Impl.LinearAlgebra.QR.flatIdx (k + 1) k ij.1 ij.2 ij.1.2 ij.2.2]) (i, j)
  simp only [Matrix.of_apply, hV, i.2, j.2, and_self, ↓reduceDIte]
  exact this

/-! ### The Gram–Schmidt loop at `ℝ^[I]` (GMRES) -/

section Tensor

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The Gram–Schmidt loop `mgs` at `ℝ` on `ℝ^[I]` is `mgsT` on `E := ℝ^[I]`, for every basis, `w`
and storage. The GMRES Spec (at `ℝ^[I]`) uses it; Arnoldi uses the generic `mgs_real`.
Proof: routine (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result` with the invariant: the state
read through `hV` is the fold of `mgsStepT` over `List.range i`; `inner_eq_inner_tensor`,
`CG.axpy_eq_add_smul`, `hV_set`). -/
theorem mgs_real_tensor (j : ℕ) (hj : j < k) (basis : Vector (ℝ^[I]) (k + 1)) (w : ℝ^[I])
    (h : Vector ℝ ((k + 1) * k)) :
    ((Impl.LinearAlgebra.Arnoldi.mgs (K := ℝ) j hj basis w h).1,
        hV (Impl.LinearAlgebra.Arnoldi.mgs (K := ℝ) j hj basis w h).2) =
      mgsT j (basisV basis) w (hV h) := by
  unfold Impl.LinearAlgebra.Arnoldi.mgs mgsT
  simp only [Id.run]
  rw [LU.forAllIn'_rco_mprod]
  refine LU.forAllIn'_rco_result 0 (j + 1) (Nat.zero_le _) _ _
    (fun i (s : MProd (ℝ^[I]) (Vector ℝ ((k + 1) * k))) =>
      (s.fst, hV s.snd) = (List.range i).foldl (mgsStepT j (basisV basis)) (w, hV h))
    (fun s => (s.fst, hV s.snd) = (List.range (j + 1)).foldl (mgsStepT j (basisV basis)) (w, hV h))
    rfl ?_ (fun s hs => hs)
  intro i hi s hs
  have hi' : i < j + 1 := (Std.Rco.mem_iff.mp hi).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
  simp only [LU.id_pure, mgsStepT, basisV, show i < k + 1 by omega, ↓reduceDIte,
    inner_eq_inner_tensor, hV_set, CG.axpy_eq_add_smul, neg_smul, ← sub_eq_add_neg]

end Tensor

/-! ### The kernels at `ℝ` on `X` -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

omit [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- A basis `Vector X n` of the Impl read as the Theory basis on `WithLp 2 X`: `toLp` of
`basisV`.
Proof: not applicable (definition). -/
def basisL {n : ℕ} (basis : Vector X n) : ℕ → WithLp 2 X :=
  fun i => WithLp.toLp 2 (basisV basis i)

omit [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- A write of the basis is `Function.update` of the read basis.
Proof: routine (`basisV_set`; `by_cases` on the index). -/
theorem basisL_set {n : ℕ} (basis : Vector X n) (i : ℕ) (hi : i < n) (v : X) :
    basisL (basis.set i v hi) = Function.update (basisL basis) i (WithLp.toLp 2 v) := by
  funext a
  simp only [basisL, basisV_set]
  by_cases hai : a = i
  · subst hai
    simp
  · simp [Function.update_of_ne hai, basisL]

omit [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- The zero basis reads as zero.
Proof: routine (`basisV_replicate`, `WithLp.toLp_zero`). -/
theorem basisL_replicate {n : ℕ} : basisL (Vector.replicate n (0 : X)) = fun _ => 0 := by
  funext a
  simp [basisL, basisV_replicate]

omit [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- Reading the basis below its size is `toLp` of the entry.
Proof: routine (unfold `basisV`). -/
theorem basisL_get {n : ℕ} (basis : Vector X n) (i : ℕ) (hi : i < n) :
    basisL basis i = WithLp.toLp 2 basis[i] := by
  simp [basisL, basisV, hi]

/-- The Gram–Schmidt loop `mgs` at `ℝ` on `X` is `mgsT` on `WithLp 2 X`, for every basis, `w` and
storage: `w` through `toLp`, the storage through `hV`.
Proof: routine (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result` with the invariant: the state
read through `toLp` and `hV` is the fold of `mgsStepT` over `List.range i`; `inner_toLp`,
`toLp_axpy`, `hV_set`). -/
theorem mgs_real (j : ℕ) (hj : j < k) (basis : Vector X (k + 1)) (w : X)
    (h : Vector ℝ ((k + 1) * k)) :
    (WithLp.toLp 2 (Impl.LinearAlgebra.Arnoldi.mgs (K := ℝ) j hj basis w h).1,
        hV (Impl.LinearAlgebra.Arnoldi.mgs (K := ℝ) j hj basis w h).2) =
      mgsT j (basisL basis) (WithLp.toLp 2 w) (hV h) := by
  unfold Impl.LinearAlgebra.Arnoldi.mgs mgsT
  simp only [Id.run]
  rw [LU.forAllIn'_rco_mprod]
  refine LU.forAllIn'_rco_result 0 (j + 1) (Nat.zero_le _) _ _
    (fun i (s : MProd X (Vector ℝ ((k + 1) * k))) =>
      (WithLp.toLp 2 s.fst, hV s.snd) =
        (List.range i).foldl (mgsStepT j (basisL basis)) (WithLp.toLp 2 w, hV h))
    (fun s => (WithLp.toLp 2 s.fst, hV s.snd) =
      (List.range (j + 1)).foldl (mgsStepT j (basisL basis)) (WithLp.toLp 2 w, hV h))
    rfl ?_ (fun s hs => hs)
  intro i hi s hs
  have hi' : i < j + 1 := (Std.Rco.mem_iff.mp hi).2
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
  simp only [LU.id_pure, mgsStepT, basisL_get basis i (show i < k + 1 by omega), inner_toLp,
    hV_set, toLp_axpy, neg_smul, ← sub_eq_add_neg]

/-- Step `j` at `ℝ` on `X` is `stepT` on `WithLp 2 X` for `lift A`, for every operator, basis and
storage.
Proof: routine (`mgs_real`, `innerNorm_eq_norm₂`, `norm_toLp`, `make_real`, `hV_set`,
`basisL_set`, `WithLp.toLp_smul`; `by_cases` on the Theory-form test `‖w‖ = 0` with `req_real`). -/
theorem step_real (A : X → X) (j : ℕ) (hj : j < k) (basis : Vector X (k + 1))
    (h : Vector ℝ ((k + 1) * k)) :
    (basisL (Impl.LinearAlgebra.Arnoldi.step (K := ℝ) A j hj basis h).1,
        hV (Impl.LinearAlgebra.Arnoldi.step (K := ℝ) A j hj basis h).2.1,
        (Impl.LinearAlgebra.Arnoldi.step (K := ℝ) A j hj basis h).2.2) =
      stepT (lift A) j (basisL basis) (hV h) := by
  have hv : basisL basis j = WithLp.toLp 2 basis[j] := basisL_get basis j (by omega)
  have hm := mgs_real j hj basis (A basis[j]) h
  unfold Impl.LinearAlgebra.Arnoldi.step stepT
  rw [hv, lift_toLp, ← hm]
  simp only [innerNorm_eq_norm₂, norm_toLp, make_real, req_real]
  by_cases hb : norm₂ ℝ (Impl.LinearAlgebra.Arnoldi.mgs (K := ℝ) j hj basis (A basis[j]) h).1 = 0
  · simp only [hb, decide_true, ↓reduceIte]
    rw [hV_set]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hV_set, basisL_set, WithLp.toLp_smul]

/-- The loop at `ℝ` on `X` is `loopT` on `WithLp 2 X` for `lift A`, for every operator, fuel,
index, basis and storage.
Proof: routine (induction on the fuel; `step_real`; `by_cases` on `j < k` and on the continuation
flag). -/
theorem loop_real (A : X → X) :
    ∀ (fuel j : ℕ) (basis : Vector X (k + 1)) (h : Vector ℝ ((k + 1) * k)),
      (basisL (Impl.LinearAlgebra.Arnoldi.loop (K := ℝ) A fuel j basis h).1,
          hV (Impl.LinearAlgebra.Arnoldi.loop (K := ℝ) A fuel j basis h).2.1,
          (Impl.LinearAlgebra.Arnoldi.loop (K := ℝ) A fuel j basis h).2.2) =
        loopT (lift A) k fuel j (basisL basis) (hV h)
  | 0, j, basis, h => rfl
  | fuel + 1, j, basis, h => by
    unfold Impl.LinearAlgebra.Arnoldi.loop loopT
    by_cases hj : j < k
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hs := step_real A j hj basis h
      rw [← hs]
      generalize Impl.LinearAlgebra.Arnoldi.step (K := ℝ) A j hj basis h = r at hs ⊢
      obtain ⟨b', h', c⟩ := r
      cases c
      · rfl
      · exact loop_real A fuel (j + 1) b' h'
    · simp only [hj, ↓reduceDIte, ↓reduceIte]

omit [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- The vector `vⱼ` of a result built from a basis `Vector`, read through `toLp`, is `basisL`.
Proof: routine (`Vector.getElem_toArray`). -/
theorem vec_mk (basis : Vector X (k + 1)) (h : ℝ^[k + 1, k]) (s : ℕ) (j : Fin (k + 1)) :
    WithLp.toLp 2 (Impl.LinearAlgebra.Arnoldi.vec
        ({ basis := basis.toArray, basis_size := basis.size_toArray, h := h, steps := s } :
          SciLeanReborn.LinearAlgebra.Arnoldi ℝ X k) j) = basisL basis j := by
  simp [Impl.LinearAlgebra.Arnoldi.vec, basisL, basisV, j.2]

/-- `arnoldi` at `ℝ` on `X` is `arnoldiT (lift A) (toLp b) k` on `WithLp 2 X`: the vectors
(`Arnoldi.vec`, through `toLp`), the matrix `H̄ₖ` (through `matrixEquiv`) and `steps`, for every
operator, `b` and `k`.
Proof: routine (`innerNorm_eq_norm₂`, `norm_toLp`, `make_real`, `req_real`; `by_cases` on
`norm₂ ℝ b = 0`; `basisL_set`, `basisL_replicate`, `hV_replicate`, `loop_real`; `vec_mk`,
`matrixEquiv_hMatrix`). -/
theorem arnoldi_real (A : X → X) (b : X) (k : ℕ) :
    (∀ j : Fin (k + 1), WithLp.toLp 2 (Impl.LinearAlgebra.Arnoldi.vec
        (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k) j) =
          (arnoldiT (lift A) (WithLp.toLp 2 b) k).basis j) ∧
      Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k).h =
        (arnoldiT (lift A) (WithLp.toLp 2 b) k).h ∧
      (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k).steps =
        (arnoldiT (lift A) (WithLp.toLp 2 b) k).steps := by
  unfold Impl.LinearAlgebra.arnoldi arnoldiT
  simp only [innerNorm_eq_norm₂, norm_toLp, req_real]
  by_cases hb : norm₂ ℝ b = 0
  · simp only [hb, decide_true, ↓reduceIte]
    refine ⟨fun j => ?_, ?_, trivial⟩
    · simp [Impl.LinearAlgebra.Arnoldi.vec]
    · rw [matrixEquiv_hMatrix, hV_replicate]
      ext i j
      simp
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hl := loop_real A k 0
      ((Vector.replicate (k + 1) (0 : X)).set 0 ((RCOps.make (1 / norm₂ ℝ b) 0 : ℝ) • b))
      (Vector.replicate ((k + 1) * k) 0)
    have hinit : basisL ((Vector.replicate (k + 1) (0 : X)).set 0
        ((RCOps.make (1 / norm₂ ℝ b) 0 : ℝ) • b)) =
          Function.update (fun _ => 0) 0 ((1 / norm₂ ℝ b) • WithLp.toLp 2 b) := by
      rw [basisL_set, basisL_replicate, make_real, WithLp.toLp_smul]
    rw [hinit, hV_replicate] at hl
    exact ⟨fun j => (vec_mk _ _ _ j).trans (by rw [← hl]),
      (matrixEquiv_hMatrix _).trans (by rw [← hl]), by rw [← hl]⟩

end SciLeanReborn.Spec.LinearAlgebra.Arnoldi

/-! ### The base theorems -/

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov SciLeanReborn.Spec.LinearAlgebra.L2
open SciLeanReborn.LinearAlgebra (krylov)
open scoped NumLean.AdjointSpace

/-- At a breakdown, the leading `(steps + 1) × (steps + 1)` block of `H̄ₖ` of `arnoldiT` on a
finite dimensional inner product space `E` has a characteristic polynomial dividing that of `A`.
Proof: routine (`charpoly_dvd_of_invariant` for `A` and the vectors `vᵢ`, `i ≤ steps`: linearly
independent by `arnoldiT_orthonormal`, and `A vⱼ = Σ_{i ≤ steps} hᵢⱼ vᵢ` by `arnoldiT_relation`,
since `vᵢ = 0` for `i > steps` (`arnoldiT_basis_zero`)). -/
theorem arnoldiT_charpoly_dvd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) {b : E} (hb : b ≠ 0) (k : ℕ)
    (hs : (arnoldiT A b k).steps < k) :
    (Matrix.submatrix (arnoldiT A b k).h (Fin.castLE (Nat.le_succ_of_le hs))
        (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣ A.charpoly := by
  set s := (arnoldiT A b k).steps with hsdef
  set V := (arnoldiT A b k).basis with hV
  set H := (arnoldiT A b k).h with hH
  let v : Fin (s + 1) → E := fun i => V (Fin.castLE (Nat.le_succ_of_le hs) i)
  refine charpoly_dvd_of_invariant A v ?_ _ ?_
  · have hli := (arnoldiT_orthonormal (A : E → E) hb k).2.1.linearIndependent
    let f : Fin (s + 1) → {j : Fin (k + 1) // (j : ℕ) ≤ s} :=
      fun i => ⟨Fin.castLE (Nat.le_succ_of_le hs) i, by simp only [Fin.val_castLE]; omega⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have := congrArg (fun z => ((z.1 : Fin (k + 1)) : ℕ)) hxy
      simp only [f, Fin.val_castLE] at this
      exact Fin.ext this
    exact hli.comp f hf
  · intro j
    let jk : Fin k := Fin.castLE (Nat.succ_le_of_lt hs) j
    have hcol : (Fin.castLE (Nat.le_succ_of_le hs) j : Fin (k + 1)) = jk.castSucc := Fin.ext rfl
    have hrel := arnoldiT_relation A b k jk
    simp only [v, hcol]
    rw [hrel]
    simp only [Matrix.submatrix_apply]
    let g : ℕ → E := fun i => if hi : i < k + 1 then H ⟨i, hi⟩ jk • V ⟨i, hi⟩ else 0
    have h1 : ∑ i : Fin (k + 1), H i jk • V i = ∑ i ∈ Finset.range (k + 1), g i := by
      rw [← Fin.sum_univ_eq_sum_range g]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [g, i.2, ↓reduceDIte]
    have h2 : ∑ i : Fin (s + 1), H (Fin.castLE (Nat.le_succ_of_le hs) i) jk •
        V (Fin.castLE (Nat.le_succ_of_le hs) i) = ∑ i ∈ Finset.range (s + 1), g i := by
      rw [← Fin.sum_univ_eq_sum_range g]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [g, show (i : ℕ) < k + 1 by omega, ↓reduceDIte]
        rfl
    rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ (show s + 1 ≤ k + 1 by omega)]
    have h3 : ∑ i ∈ Finset.Ico (s + 1) (k + 1), g i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hi' := Finset.mem_Ico.mp hi
        simp only [g, show i < k + 1 by omega, ↓reduceDIte]
        rw [hV, arnoldiT_basis_zero (A : E → E) b k ⟨i, by omega⟩ (by
          simp only; omega), smul_zero]
    rw [h3, add_zero]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- The Arnoldi vectors of `arnoldi` on `X`, read through `toLp`, are those of `arnoldiT` on
`WithLp 2 X`, as functions.
Proof: routine (`Arnoldi.arnoldi_real`). -/
theorem arnoldi_vec_eq (A : X → X) (b : X) (k : ℕ) :
    (fun j => WithLp.toLp 2 (Impl.LinearAlgebra.Arnoldi.vec
        (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k) j)) =
      (arnoldiT (lift A) (WithLp.toLp 2 b) k).basis :=
  funext (Arnoldi.arnoldi_real A b k).1

/-- The base `arnoldi_orthonormal` on `X`: for `b ≠ 0`, `steps ≤ k`, the vectors
`v₀, …, v_steps` are orthonormal for the inner product of `X`, and the vectors after `steps` are
zero.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_orthonormal` on `WithLp 2 X` for `lift A`,
`orthonormal_iff_ite`, `inner_toLp`, `WithLp.toLp_eq_zero`). -/
theorem arnoldi_orthonormal (A : X →ₗ[ℝ] X) (b : X) (hb : b ≠ 0) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ X k)
    (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a) :
    a.steps ≤ k ∧
      (∀ i j : Fin (k + 1), (i : ℕ) ≤ a.steps → (j : ℕ) ≤ a.steps →
        inner ℝ (Impl.LinearAlgebra.Arnoldi.vec a i) (Impl.LinearAlgebra.Arnoldi.vec a j) =
          if i = j then 1 else 0) ∧
      ∀ j : Fin (k + 1), a.steps < (j : ℕ) → Impl.LinearAlgebra.Arnoldi.vec a j = 0 := by
  subst ha
  have hv := (Arnoldi.arnoldi_real (A : X → X) b k).1
  rw [(Arnoldi.arnoldi_real (A : X → X) b k).2.2]
  have hb' : WithLp.toLp 2 b ≠ 0 := by rwa [ne_eq, WithLp.toLp_eq_zero]
  obtain ⟨hle, ho, hz⟩ := arnoldiT_orthonormal (lift (A : X → X)) hb' k
  rw [orthonormal_iff_ite] at ho
  refine ⟨hle, fun i j hi hj => ?_, fun j hj => ?_⟩
  · have h := ho ⟨i, hi⟩ ⟨j, hj⟩
    rw [← inner_toLp, hv, hv]
    refine h.trans ?_
    congr 1
    exact propext ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  · rw [← WithLp.toLp_eq_zero 2, hv]
    exact hz j hj

/-- The base `arnoldi_span` on `X`: `span {v₀, …, vⱼ} = K_{j+1}(A, b)` for `j ≤ steps`.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_span` on `WithLp 2 X` for `liftLin A`; the
basis there is the image of that of `X` by the inverse of `WithLp.linearEquiv`
(`Submodule.span_image`), and so are the Krylov spaces (`krylov_lift`); the map is injective,
`Submodule.map_injective_of_injective`). -/
theorem arnoldi_span (A : X →ₗ[ℝ] X) (b : X) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ X k)
    (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a)
    (j : Fin (k + 1)) (hj : (j : ℕ) ≤ a.steps) :
    Submodule.span ℝ (Impl.LinearAlgebra.Arnoldi.vec a '' Set.Iic j) = krylov A b ((j : ℕ) + 1) := by
  subst ha
  rw [(Arnoldi.arnoldi_real (A : X → X) b k).2.2] at hj
  have h := arnoldiT_span (liftLin A) (WithLp.toLp 2 b) k j hj
  rw [coe_liftLin, ← arnoldi_vec_eq, krylov_lift] at h
  have himg : (fun j => WithLp.toLp 2 (Impl.LinearAlgebra.Arnoldi.vec
        (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k) j)) '' Set.Iic j =
      (WithLp.linearEquiv 2 ℝ X).symm.toLinearMap ''
        (Impl.LinearAlgebra.Arnoldi.vec (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k) '' Set.Iic j) := by
    rw [Set.image_image]
    rfl
  rw [himg, Submodule.span_image] at h
  exact Submodule.map_injective_of_injective (WithLp.linearEquiv 2 ℝ X).symm.injective h

/-- The base `arnoldi_relation` on `X`: `A vⱼ = ∑ᵢ hᵢⱼ vᵢ` for every `j < k`, `H̄ₖ` upper
Hessenberg, and a positive subdiagonal before the breakdown.
Proof: routine (`Arnoldi.arnoldi_real`; `arnoldiT_relation` on `WithLp 2 X` for `liftLin A`, read
back by the injectivity of `toLp` (`WithLp.toLp_sum`, `WithLp.toLp_smul`); `arnoldiT_hessenberg`,
`arnoldiT_subdiag_pos`). -/
theorem arnoldi_relation (A : X →ₗ[ℝ] X) (b : X) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ X k)
    (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a) :
    (∀ j : Fin k, A (Impl.LinearAlgebra.Arnoldi.vec a j.castSucc) =
        ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • Impl.LinearAlgebra.Arnoldi.vec a i) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → Tensor.matrixEquiv (K := ℝ) a.h i j = 0) ∧
      ∀ j : Fin k, (j : ℕ) < a.steps → 0 < Tensor.matrixEquiv (K := ℝ) a.h j.succ j := by
  subst ha
  have hv := (Arnoldi.arnoldi_real (A : X → X) b k).1
  rw [(Arnoldi.arnoldi_real (A : X → X) b k).2.1, (Arnoldi.arnoldi_real (A : X → X) b k).2.2]
  refine ⟨fun j => ?_, arnoldiT_hessenberg _ _ k, arnoldiT_subdiag_pos _ _ k⟩
  apply WithLp.toLp_injective 2
  have h := arnoldiT_relation (liftLin A) (WithLp.toLp 2 b) k j
  rw [coe_liftLin] at h
  rw [WithLp.toLp_sum]
  simp only [WithLp.toLp_smul, hv]
  rw [← h, ← hv]
  rfl

/-- The base `arnoldi_breakdown` on a finite dimensional `X`: at a breakdown (`steps < k`,
`b ≠ 0`), `h[steps + 1, steps] = 0`, `K_{steps+1}(A, b)` is `A`-invariant, and the characteristic
polynomial of the leading `(steps + 1) × (steps + 1)` block of `H̄ₖ` divides that of `A`.
Proof: routine (`Arnoldi.arnoldi_real`; on `WithLp 2 X` for `liftLin A`: `arnoldiT_h_breakdown`,
`arnoldiT_invariant` read back by `mem_krylov_lift`, and `arnoldiT_charpoly_dvd`, with
`LinearEquiv.charpoly_conj` for the polynomial of `liftLin A`). -/
theorem arnoldi_breakdown [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) (b : X) (hb : b ≠ 0) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ X k)
    (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a) (hs : a.steps < k) :
    Tensor.matrixEquiv (K := ℝ) a.h (Fin.succ ⟨a.steps, hs⟩) ⟨a.steps, hs⟩ = 0 ∧
      (∀ x ∈ krylov A b (a.steps + 1), A x ∈ krylov A b (a.steps + 1)) ∧
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣ A.charpoly := by
  subst ha
  rw [(Arnoldi.arnoldi_real (A : X → X) b k).2.1]
  have hst := (Arnoldi.arnoldi_real (A : X → X) b k).2.2
  generalize (Impl.LinearAlgebra.arnoldi (K := ℝ) (A : X → X) b k).steps = s at hs hst ⊢
  subst hst
  have hb' : WithLp.toLp 2 b ≠ 0 := by rwa [ne_eq, WithLp.toLp_eq_zero]
  refine ⟨arnoldiT_h_breakdown _ _ k hs, fun x hx => ?_, ?_⟩
  · have h := arnoldiT_invariant (liftLin A) hb' k hs (WithLp.toLp 2 x)
    rw [coe_liftLin, mem_krylov_lift] at h
    have h' := h hx
    rw [← coe_liftLin, show liftLin A (WithLp.toLp 2 x) = WithLp.toLp 2 (A x) from rfl,
      coe_liftLin, mem_krylov_lift] at h'
    exact h'
  · have h := arnoldiT_charpoly_dvd (liftLin A) hb' k hs
    rw [show (liftLin A).charpoly = A.charpoly from
      (WithLp.linearEquiv 2 ℝ X).symm.charpoly_conj A] at h
    exact h

end SciLeanReborn.Spec.LinearAlgebra
