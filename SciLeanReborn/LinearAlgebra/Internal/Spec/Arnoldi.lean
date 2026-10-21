module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Ritz
public import SciLeanReborn.LinearAlgebra.Internal.Spec.CG
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import SciLeanReborn.LinearAlgebra.Internal.Spec.QR
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the Arnoldi process at `ℝ` is the Theory recurrence

`Impl.LinearAlgebra.arnoldi` at `K := ℝ` on `X := ℝ^[I]` computes `arnoldiT` of
`Theory/Arnoldi.lean` on `E := ℝ^[I]`. The storage of the Impl is read as that of the Theory
mirror: the basis `Vector (ℝ^[I]) (k + 1)` through `basisV` (entry `i` for `i ≤ k`, `0` after) and
the flat `(k + 1) × k` storage `Vector ℝ ((k + 1) * k)` through `hV` (entry `(a, b)` at
`QR.flatIdx`, `0` outside). Writes are `Function.update` and `setEntry` (`basisV_set`, `hV_set`).
Every kernel at `ℝ` is its mirror, with no hypothesis on the data:

* `mgs_real`: the `for_all_fast` Gram–Schmidt loop is the fold of `mgsStepT` over
  `List.range (j + 1)` (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result`); the coefficient
  `inner ℝ v w` is the `InnerProductSpace` inner by `inner_eq_inner_tensor` (GAP(N16)) and the
  update `axpy (-hᵢⱼ) vᵢ w` is `w - hᵢⱼ • vᵢ` (`CG.axpy_eq_add_smul`);
* `step_real` (`innerNorm_eq_norm_tensor`, `make_real`, `req_real`, `by_cases` on the Theory-form
  test `‖w‖ = 0`);
* `loop_real` (induction on the fuel);
* `arnoldi_real`: the vectors `Arnoldi.vec` (`basis[j]` of the `Array` of the basis), the matrix
  `matrixEquiv h` (through `matrixEquiv_hMatrix`) and `steps` of `Impl.LinearAlgebra.arnoldi A b k`
  are those of `arnoldiT A b k`.

The base theorems `arnoldi_orthonormal`, `arnoldi_span`, `arnoldi_relation` and
`arnoldi_breakdown` are stated here exactly as in the base file (with `Impl.LinearAlgebra.Arnoldi.vec`
for the base accessor, its one-line delegation), from `arnoldiT_orthonormal`, `arnoldiT_span`,
`arnoldiT_relation`, `arnoldiT_hessenberg`, `arnoldiT_subdiag_pos`, `arnoldiT_h_breakdown`,
`arnoldiT_invariant` and, for the characteristic polynomial, `arnoldiT_charpoly_dvd`
(`charpoly_dvd_of_invariant` on `Fin nI → ℝ` for `finvecEquiv.conj A`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.Arnoldi

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov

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

/-! ### The kernels at `ℝ` -/

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The Gram–Schmidt loop `mgs` at `ℝ` is `mgsT`, for every basis, `w` and storage.
Proof: routine (`LU.forAllIn'_rco_mprod`, `LU.forAllIn'_rco_result` with the invariant: the state
read through `hV` is the fold of `mgsStepT` over `List.range i`; `inner_eq_inner_tensor`,
`CG.axpy_eq_add_smul`, `hV_set`). -/
theorem mgs_real (j : ℕ) (hj : j < k) (basis : Vector (ℝ^[I]) (k + 1)) (w : ℝ^[I])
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

/-- Step `j` at `ℝ` is `stepT`, for every operator, basis and storage.
Proof: routine (`mgs_real`, `innerNorm_eq_norm_tensor`, `make_real`, `hV_set`, `basisV_set`;
`by_cases` on the Theory-form test `‖w‖ = 0` with `req_real`). -/
theorem step_real (A : ℝ^[I] → ℝ^[I]) (j : ℕ) (hj : j < k) (basis : Vector (ℝ^[I]) (k + 1))
    (h : Vector ℝ ((k + 1) * k)) :
    (basisV (Impl.LinearAlgebra.Arnoldi.step (K := ℝ) A j hj basis h).1,
        hV (Impl.LinearAlgebra.Arnoldi.step (K := ℝ) A j hj basis h).2.1,
        (Impl.LinearAlgebra.Arnoldi.step (K := ℝ) A j hj basis h).2.2) =
      stepT A j (basisV basis) (hV h) := by
  have hv : basisV basis j = basis[j] := by
    simp [basisV, show j < k + 1 by omega]
  have hm := mgs_real j hj basis (A basis[j]) h
  unfold Impl.LinearAlgebra.Arnoldi.step stepT
  rw [hv, ← hm]
  simp only [innerNorm_eq_norm_tensor, make_real, req_real]
  by_cases hb : ‖(Impl.LinearAlgebra.Arnoldi.mgs (K := ℝ) j hj basis (A basis[j]) h).1‖ = 0
  · simp only [hb, decide_true, ↓reduceIte]
    rw [hV_set]
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hV_set, basisV_set]

/-- The loop at `ℝ` is `loopT`, for every operator, fuel, index, basis and storage.
Proof: routine (induction on the fuel; `step_real`; `by_cases` on `j < k` and on the continuation
flag). -/
theorem loop_real (A : ℝ^[I] → ℝ^[I]) :
    ∀ (fuel j : ℕ) (basis : Vector (ℝ^[I]) (k + 1)) (h : Vector ℝ ((k + 1) * k)),
      (basisV (Impl.LinearAlgebra.Arnoldi.loop (K := ℝ) A fuel j basis h).1,
          hV (Impl.LinearAlgebra.Arnoldi.loop (K := ℝ) A fuel j basis h).2.1,
          (Impl.LinearAlgebra.Arnoldi.loop (K := ℝ) A fuel j basis h).2.2) =
        loopT A k fuel j (basisV basis) (hV h)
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

/-- The vector `vⱼ` of a result built from a basis `Vector` is `basisV`.
Proof: routine (`Vector.getElem_toArray`). -/
theorem vec_mk (basis : Vector (ℝ^[I]) (k + 1)) (h : ℝ^[k + 1, k]) (s : ℕ) (j : Fin (k + 1)) :
    Impl.LinearAlgebra.Arnoldi.vec
        ({ basis := basis.toArray, basis_size := basis.size_toArray, h := h, steps := s } :
          SciLeanReborn.LinearAlgebra.Arnoldi ℝ (ℝ^[I]) k) j = basisV basis j := by
  simp [Impl.LinearAlgebra.Arnoldi.vec, basisV, j.2]

/-- `arnoldi` at `ℝ` is `arnoldiT` on `E := ℝ^[I]`: the vectors (`Arnoldi.vec`, `basis[j]`), the
matrix `H̄ₖ` (through `matrixEquiv`) and `steps`, for every operator, `b` and `k`.
Proof: routine (`innerNorm_eq_norm_tensor`, `make_real`, `req_real`; `by_cases` on `‖b‖ = 0`;
`basisV_set`, `basisV_replicate`, `hV_replicate`, `loop_real`; `vec_toArray`,
`matrixEquiv_hMatrix`). -/
theorem arnoldi_real (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) (k : ℕ) :
    (∀ j : Fin (k + 1), Impl.LinearAlgebra.Arnoldi.vec
        (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k) j = (arnoldiT A b k).basis j) ∧
      Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k).h =
        (arnoldiT A b k).h ∧
      (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k).steps = (arnoldiT A b k).steps := by
  unfold Impl.LinearAlgebra.arnoldi arnoldiT
  simp only [innerNorm_eq_norm_tensor, req_real]
  by_cases hb : ‖b‖ = 0
  · simp only [hb, decide_true, ↓reduceIte]
    refine ⟨fun j => ?_, ?_, trivial⟩
    · simp [Impl.LinearAlgebra.Arnoldi.vec]
    · rw [matrixEquiv_hMatrix, hV_replicate]
      ext i j
      simp
  · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hl := loop_real A k 0
      ((Vector.replicate (k + 1) (0 : ℝ^[I])).set 0 ((RCOps.make (1 / ‖b‖) 0 : ℝ) • b))
      (Vector.replicate ((k + 1) * k) 0)
    have hinit : basisV ((Vector.replicate (k + 1) (0 : ℝ^[I])).set 0
        ((RCOps.make (1 / ‖b‖) 0 : ℝ) • b)) = Function.update (fun _ => 0) 0 ((1 / ‖b‖) • b) := by
      rw [basisV_set, basisV_replicate, make_real]
    rw [hinit, hV_replicate] at hl
    exact ⟨fun j => (vec_mk _ _ _ j).trans (by rw [← hl]),
      (matrixEquiv_hMatrix _).trans (by rw [← hl]), by rw [← hl]⟩

end SciLeanReborn.Spec.LinearAlgebra.Arnoldi

/-! ### The base theorems -/

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov
open SciLeanReborn.LinearAlgebra (krylov)

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The Arnoldi vectors of `arnoldi` are those of `arnoldiT`, as functions.
Proof: routine (`Arnoldi.arnoldi_real`). -/
theorem arnoldi_vec_eq (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) (k : ℕ) :
    Impl.LinearAlgebra.Arnoldi.vec (Impl.LinearAlgebra.arnoldi (K := ℝ) A b k) = (arnoldiT A b k).basis :=
  funext (Arnoldi.arnoldi_real A b k).1

/-- The base `arnoldi_orthonormal`: for `b ≠ 0`, `steps ≤ k`, the vectors `v₀, …, v_steps` are
orthonormal and the vectors after `steps` are zero.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_orthonormal`). -/
theorem arnoldi_orthonormal (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ (ℝ^[I]) k) (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a) :
    a.steps ≤ k ∧
      Orthonormal ℝ (fun j : {j : Fin (k + 1) // (j : ℕ) ≤ a.steps} => Impl.LinearAlgebra.Arnoldi.vec a j) ∧
      ∀ j : Fin (k + 1), a.steps < (j : ℕ) → Impl.LinearAlgebra.Arnoldi.vec a j = 0 := by
  subst ha
  rw [arnoldi_vec_eq, (Arnoldi.arnoldi_real A b k).2.2]
  exact arnoldiT_orthonormal (A : ℝ^[I] → ℝ^[I]) hb k

/-- The base `arnoldi_span`: `span {v₀, …, vⱼ} = K_{j+1}(A, b)` for `j ≤ steps`.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_span`). -/
theorem arnoldi_span (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ (ℝ^[I]) k) (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a)
    (j : Fin (k + 1)) (hj : (j : ℕ) ≤ a.steps) :
    Submodule.span ℝ (Impl.LinearAlgebra.Arnoldi.vec a '' Set.Iic j) = krylov A b ((j : ℕ) + 1) := by
  subst ha
  rw [arnoldi_vec_eq]
  rw [(Arnoldi.arnoldi_real A b k).2.2] at hj
  exact arnoldiT_span A b k j hj

/-- The base `arnoldi_relation`: `A vⱼ = ∑ᵢ hᵢⱼ vᵢ` for every `j < k`, `H̄ₖ` upper Hessenberg,
and a positive subdiagonal before the breakdown.
Proof: routine (`Arnoldi.arnoldi_real`, `arnoldiT_relation`, `arnoldiT_hessenberg`,
`arnoldiT_subdiag_pos`). -/
theorem arnoldi_relation (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ (ℝ^[I]) k) (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a) :
    (∀ j : Fin k, A (Impl.LinearAlgebra.Arnoldi.vec a j.castSucc) =
        ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • Impl.LinearAlgebra.Arnoldi.vec a i) ∧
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
    (a : SciLeanReborn.LinearAlgebra.Arnoldi ℝ (ℝ^[I]) k) (ha : Impl.LinearAlgebra.arnoldi (K := ℝ) A b k = a)
    (hs : a.steps < k) :
    Tensor.matrixEquiv (K := ℝ) a.h (Fin.succ ⟨a.steps, hs⟩) ⟨a.steps, hs⟩ = 0 ∧
      (∀ x ∈ krylov A b (a.steps + 1), A x ∈ krylov A b (a.steps + 1)) ∧
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣
        ((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly := by
  subst ha
  rw [(Arnoldi.arnoldi_real A b k).2.1]
  have hst := (Arnoldi.arnoldi_real A b k).2.2
  generalize (Impl.LinearAlgebra.arnoldi (K := ℝ) (A : ℝ^[I] → ℝ^[I]) b k).steps = s at hs hst ⊢
  subst hst
  exact ⟨arnoldiT_h_breakdown (A : ℝ^[I] → ℝ^[I]) b k hs, arnoldiT_invariant A hb k hs,
    arnoldiT_charpoly_dvd A hb k hs⟩

end SciLeanReborn.Spec.LinearAlgebra
