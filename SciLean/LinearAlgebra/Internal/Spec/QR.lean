module

public import SciLean.LinearAlgebra.Internal.Impl.QR
public import SciLean.LinearAlgebra.Internal.Theory.QR
public import SciLean.LinearAlgebra.Internal.Spec.LU
public import SciLean.LinearAlgebra.Internal.Spec.Norm

/-!
# Spec: Householder QR at `ℝ`

The flat row-major `m × n` storage of `Impl.LinearAlgebra.QR` is read through `ent a i j` (the
entry at `QR.flatIdx m n i j`) and `mat a`, a `Matrix (Fin m) (Fin n) ℝ`; a flat vector through
`vec x`. `get_reindex_flatIdx` and `matrixEquiv_reindex` link the flat copies to
`Tensor.matrixEquiv`, as in `Spec/LU.lean` but rectangular.

The vector kernels follow the Theory reflector products of `Theory/QR.lean`, for every packed
`qr` and every `tau` (no hypothesis on `τ`):
* `vecDot_eq`: the dot-product loop is `packedVec (mat qr) j ⬝ᵥ vec x`;
* `vec_vecUpdate`: the update loop is `vec x - tw • packedVec (mat qr) j`;
* `vec_applyReflector`: one reflector application is
  `Householder.reflector (τ j) (packedVec (mat qr) j) *ᵥ vec x`;
* `vec_applyQTLoop`: the forward loop is `qAccT (mat qr) (vec tau) (min m n) *ᵥ vec x`, i.e.
  `Hₖ₋₁ ⋯ H₀ x`;
* `vec_applyQLoop`: the reversed loop is `qTail … (min m n) (min m n) = qAcc (mat qr) (vec tau)
  (min m n)` applied to `vec x`, i.e. `H₀ ⋯ Hₖ₋₁ x`.

`linearEquivFun_applyQT` and `linearEquivFun_applyQ` state these for `f : Impl.LinearAlgebra.QR ℝ I
    J`
through `Tensor.matrixEquiv f.qr` and `Tensor.linearEquivFun f.tau`: `applyQT f` is `Qᵀ` and
`applyQ f` is `Q`, with `Q = Theory.LinearAlgebra.QR.qAcc … (min nI nJ)`. The `for_all_fast`
loops are handled by `Spec.forAllIn'_rco_result` and `forAllIn'_sub_sum`.

The factorization follows the Theory recurrence, as in `Spec/LU.lean`: `subColumnSq_eq`,
`ent_scaleColumn`, `reflectorDot_eq` and `ent_reflectorUpdate` describe the kernels of one column
step on the flat storage, and `mat_step` says that the column step `QR.step`, read through `mat`
and `vec`, is `Theory.LinearAlgebra.QR.qrStep` (`step_beta`: `ROps.sqrt` is
`Real.sqrt`). `stepLoop_eq` says that the column loop is `qrLoop`, `factor_eq_qrLoop` reads
`QR.factor A` through `matrixEquiv`/`linearEquivFun`, and `factor_inv` is the Theory invariant `Inv`
after all `min nI nJ` columns, for every shape. `factor_spec` (`Q R = A`, `Qᵀ Q = 1`, `R` upper
triangular for `nJ ≤ nI`) is `Theory…inv_final_thin` with `matrixEquiv_q` and
`matrixEquiv_r_eq_rTop`.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.QR

open NumLean SciLean.Impl.LinearAlgebra SciLean.Theory.LinearAlgebra.QR
  SciLean.Theory.LinearAlgebra.Householder Matrix

/-! ### Flat rectangular storage at `ℝ` -/

section Flat

variable {m n : ℕ}

/-- The entry `(i, j)` of a flat row-major `m × n` matrix, as stored by `QR`. -/
def ent (a : ℝ^[m * n]) (i : Fin m) (j : Fin n) : ℝ := a.get (QR.flatIdx m n i j i.2 j.2)

/-- The flat row-major state `a`, read as a matrix. -/
def mat (a : ℝ^[m * n]) : Matrix (Fin m) (Fin n) ℝ := Matrix.of (ent a)

/-- A flat vector, read as a function. -/
def vec (x : ℝ^[m]) : Fin m → ℝ := fun i => x.get i

/-- A read at `flatIdx m n i j` is `ent`.
Proof: routine. -/
theorem get_flatIdx (a : ℝ^[m * n]) (i j : ℕ) (hi : i < m) (hj : j < n) :
    a.get (QR.flatIdx m n i j hi hj) = ent a ⟨i, hi⟩ ⟨j, hj⟩ := rfl

/-- Reading the flat state as a matrix, entry by entry.
Proof: routine. -/
theorem mat_apply (a : ℝ^[m * n]) (i : Fin m) (j : Fin n) : mat a i j = ent a i j := rfl

/-- `flatIdx m n` is injective on `i < m`, `j < n`.
Proof: routine (`i * n + j` with `j < n` determines `i` and `j`). -/
theorem flatIdx_inj {i i' j j' : ℕ} (hi : i < m) (hj : j < n) (hi' : i' < m) (hj' : j' < n)
    (h : QR.flatIdx m n i j hi hj = QR.flatIdx m n i' j' hi' hj') : i = i' ∧ j = j' := by
  have h' : i * n + j = i' * n + j' := congrArg Fin.val h
  have hii : i = i' := by
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · exact h1
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  subst hii
  exact ⟨rfl, by omega⟩

/-- Reading a flat matrix after a write at `(i, j)`.
Proof: routine (`flatIdx_inj`). -/
theorem ent_set (a : ℝ^[m * n]) (i j : ℕ) (hi : i < m) (hj : j < n) (v : ℝ) (i' : Fin m)
    (j' : Fin n) :
    ent (a.set (QR.flatIdx m n i j hi hj) v) i' j' =
      if (i' : ℕ) = i ∧ (j' : ℕ) = j then v else ent a i' j' := by
  unfold ent
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    subst h1 h2
    exact LU.get_set_self _ _ _
  · apply LU.get_set_of_ne
    intro e
    obtain ⟨h1, h2⟩ := flatIdx_inj hi hj i'.2 j'.2 e
    exact h ⟨h1.symm, h2.symm⟩

end Flat

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- Reading the flat row-major copy of a matrix at `flatIdx nI nJ i j` reads the entry `(i, j)`
of its `Matrix`.
Proof: routine (`flatIdx` is `toFin` of the pair, `Tensor.getElem_reindex_to_fin`). -/
theorem get_reindex_flatIdx (A : ℝ^[I, J]) (i j : ℕ) (hi : i < nI) (hj : j < nJ) :
    (A.reindex (J := Fin (nI * nJ))).get (QR.flatIdx nI nJ i j hi hj) =
      (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin ⟨i, hi⟩ ⟨j, hj⟩ := by
  -- GAP(N29): no NumLean row-major flat index of two coordinates; `QR.flatIdx` is `toFin` of the
  -- pair.
  have e : QR.flatIdx nI nJ i j hi hj = toFin ((fromFin ⟨i, hi⟩ : I), (fromFin ⟨j, hj⟩ : J)) := by
    ext; simp [QR.flatIdx, IndexType.toFin_prod, IndexType.toFin_fromFin]; ring
  rw [← Tensor.getElem_eq_get, Tensor.getElem_reindex_to_fin, e, IndexType.fromFin_toFin]
  simp [Matrix.submatrix_apply, Tensor.matrixEquiv_apply]

/-- The flat copy of a matrix, read as a matrix, is `matrixEquiv` of it.
Proof: routine (`get_reindex_flatIdx`). -/
theorem mat_reindex (A : ℝ^[I, J]) :
    mat (A.reindex (J := Fin (nI * nJ))) =
        (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin := by
  ext i j
  exact get_reindex_flatIdx A i j i.2 j.2

/-- A flat matrix reindexed to `I × J`, read through `matrixEquiv`, is `ent` of it.
Proof: routine (`get_reindex_flatIdx`; reindexing twice is the identity on the storage). -/
theorem matrixEquiv_reindex (a : ℝ^[nI * nJ]) (i : Fin nI) (j : Fin nJ) :
    (Tensor.matrixEquiv (K := ℝ) (a.reindex (J := I × J))).submatrix fromFin fromFin i j =
        ent a i j := by
  rw [← get_reindex_flatIdx]
  rfl

/-- The `Fin nI`-indexed copy of a vector, read as a function, is `linearEquivFun` of it.
Proof: routine (`LU.get_reindex_fin`). -/
theorem vec_reindex (b : ℝ^[I]) :
    vec (b.reindex (J := Fin nI)) = (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) := by
  funext k
  exact LU.get_reindex_fin b k

/-! ### The reflector kernels -/

section Kernels

variable {m n : ℕ}

/-- The dot-product loop of `QR.vecDot` is `vⱼ ⬝ᵥ x` with `vⱼ = packedVec (mat qr) j`.
Proof: routine (`LU.forAllIn'_sub_sum` for the sum over `i > j`; the entry `j` of `vⱼ` is
`1`). -/
theorem vecDot_eq (j : ℕ) (hjm : j < m) (hjn : j < n) (qr : ℝ^[m * n]) (x : ℝ^[m]) :
    QR.vecDot m n j hjm hjn qr x = packedVec (mat qr) ⟨j, hjn⟩ ⬝ᵥ vec x := by
  unfold QR.vecDot
  simp only [Id.run]
  rw [LU.forAllIn'_sub_sum (j + 1) m (by omega) le_rfl _
    (fun i : Fin m => -(ent qr i ⟨j, hjn⟩ * x.get i)) _ fun i hi acc => by
      simp only [get_flatIdx, LU.id_pure]
      ring]
  have key : ∀ i : Fin m, packedVec (mat qr) ⟨j, hjn⟩ i * vec x i =
      (if i = ⟨j, hjm⟩ then x.get ⟨j, hjm⟩ else 0) -
        (if j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then -(ent qr i ⟨j, hjn⟩ * x.get i) else 0) := by
    intro i
    by_cases hij : (i : ℕ) = j
    · have hi : i = ⟨j, hjm⟩ := Fin.ext hij
      subst hi
      simp [packedVec, vec]
    · have hi : i ≠ ⟨j, hjm⟩ := fun e => hij (by rw [e])
      by_cases hlt : (i : ℕ) < j
      · simp [packedVec, hlt, hi, show ¬(j + 1 ≤ (i : ℕ)) by omega]
      · simp [packedVec, hlt, hij, hi, show j + 1 ≤ (i : ℕ) by omega, mat_apply, vec]
  change x.get ⟨j, hjm⟩ - _ = _
  simp only [dotProduct, key, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- The update loop of `QR.vecUpdate` is `x - tw • vⱼ` with `vⱼ = packedVec (mat qr) j`.
Proof: routine (`forAllIn'_rco_result`; invariant after the rows `< i₀`: the entries `j` and
`j < k < i₀` are updated, the others untouched). -/
theorem vec_vecUpdate (j : ℕ) (hjm : j < m) (hjn : j < n) (tw : ℝ) (qr : ℝ^[m * n])
    (x : ℝ^[m]) :
    vec (QR.vecUpdate m n j hjm hjn tw qr x) = vec x - tw • packedVec (mat qr) ⟨j, hjn⟩ := by
  unfold QR.vecUpdate
  simp only [Id.run]
  refine forAllIn'_rco_result (j + 1) m (by omega) _ _
    (fun i₀ s => ∀ k : Fin m, s.get k =
      if (k : ℕ) = j ∨ (j < (k : ℕ) ∧ (k : ℕ) < i₀) then
        x.get k - tw * packedVec (mat qr) ⟨j, hjn⟩ k
      else x.get k)
    (fun s => vec s = vec x - tw • packedVec (mat qr) ⟨j, hjn⟩) ?_ ?_ ?_
  · intro k
    by_cases hk : (k : ℕ) = j
    · have hk' : k = ⟨j, hjm⟩ := Fin.ext hk
      subst hk'
      simp [LU.get_set_self, packedVec]
    · have hk' : (⟨j, hjm⟩ : Fin m) ≠ k := fun e => hk (by rw [← e])
      rw [LU.get_set_of_ne _ _ hk']
      simp [hk]
  · intro i₀ hi₀ s hs k
    have h1 : j + 1 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
    have h2 : i₀ < m := (Std.Rco.mem_iff.mp hi₀).2
    by_cases hk : (k : ℕ) = i₀
    · have hk' : k = ⟨i₀, h2⟩ := Fin.ext hk
      subst hk'
      simp only [LU.id_pure, LU.get_set_self, hs, get_flatIdx]
      simp [packedVec, show ¬(i₀ = j) by omega, show ¬(i₀ < j) by omega,
        show j < i₀ by omega, mat_apply]
    · have hk' : (⟨i₀, h2⟩ : Fin m) ≠ k := fun e => hk (by rw [← e])
      simp only [LU.id_pure, LU.get_set_of_ne _ _ hk', hs]
      have e : (j < (k : ℕ) ∧ (k : ℕ) < i₀ + 1) ↔ (j < (k : ℕ) ∧ (k : ℕ) < i₀) := by omega
      simp only [e]
  · intro s hs
    funext k
    simp only [vec, hs k, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : (k : ℕ) < j
    · simp [packedVec, hk, show ¬((k : ℕ) = j) by omega, show ¬(j < (k : ℕ)) by omega]
    · exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

/-- One reflector application of the Impl is the Theory reflector:
`applyReflector … x = reflector (τ j) (packedVec (mat qr) j) *ᵥ x`, for every `τ j`.
Proof: routine (`vecDot_eq`, `vec_vecUpdate`, `Householder.reflector_mulVec`). -/
theorem vec_applyReflector (j : ℕ) (hjm : j < m) (hjn : j < n) (qr : ℝ^[m * n]) (tau : ℝ^[n])
    (x : ℝ^[m]) :
    vec (QR.applyReflector m n j hjm hjn qr tau x) =
      reflector (vec tau ⟨j, hjn⟩) (packedVec (mat qr) ⟨j, hjn⟩) *ᵥ vec x := by
  unfold QR.applyReflector
  rw [vec_vecUpdate, vecDot_eq, reflector_mulVec]
  rfl

/-- The reflector `reflAt` of a column `j < n` is the one applied by `applyReflector`.
Proof: routine (unfold `reflAt`). -/
theorem vec_applyReflector_eq_reflAt (j : ℕ) (hjm : j < m) (hjn : j < n) (qr : ℝ^[m * n])
    (tau : ℝ^[n]) (x : ℝ^[m]) :
    vec (QR.applyReflector m n j hjm hjn qr tau x) = reflAt (mat qr) (vec tau) j *ᵥ vec x := by
  rw [vec_applyReflector]
  simp only [reflAt, hjn, ↓reduceDIte]

/-- The forward loop `applyQTLoop` applies `H₀` first: it is `Hₖ₋₁ ⋯ H₀ x = qAccT … k *ᵥ x` with
`k = min m n`.
Proof: routine (`forAllIn'_rco_result` with the invariant `vec s = qAccT … i *ᵥ vec x`, and
`vec_applyReflector_eq_reflAt`). -/
theorem vec_applyQTLoop (qr : ℝ^[m * n]) (tau : ℝ^[n]) (x : ℝ^[m]) :
    vec (QR.applyQTLoop m n qr tau x) = qAccT (mat qr) (vec tau) (min m n) *ᵥ vec x := by
  unfold QR.applyQTLoop
  simp only [Id.run]
  refine forAllIn'_rco_result 0 (min m n) (Nat.zero_le _) _ _
    (fun k s => vec s = qAccT (mat qr) (vec tau) k *ᵥ vec x) _ ?_ ?_ fun s hs => hs
  · simp [qAccT]
  · intro k hk s hs
    rw [LU.id_pure, vec_applyReflector_eq_reflAt, hs, qAccT, Matrix.mulVec_mulVec]

/-- The reversed loop `applyQLoop` applies `Hₖ₋₁` first: it is `H₀ ⋯ Hₖ₋₁ x = qAcc … k *ᵥ x`
with `k = min m n`.
Proof: routine (`forAllIn'_rco_result` with the invariant `vec s = qTail … k r *ᵥ vec x` after
`r` passes, then `qTail_self`). -/
theorem vec_applyQLoop (qr : ℝ^[m * n]) (tau : ℝ^[n]) (x : ℝ^[m]) :
    vec (QR.applyQLoop m n qr tau x) = qAcc (mat qr) (vec tau) (min m n) *ᵥ vec x := by
  unfold QR.applyQLoop
  simp only [Id.run]
  rw [← qTail_self]
  refine forAllIn'_rco_result 0 (min m n) (Nat.zero_le _) _ _
    (fun r s => vec s = qTail (mat qr) (vec tau) (min m n) r *ᵥ vec x) _ ?_ ?_ fun s hs => hs
  · simp [qTail]
  · intro r hr s hs
    rw [LU.id_pure, vec_applyReflector_eq_reflAt, hs, qTail, Matrix.mulVec_mulVec]

end Kernels

/-! ### `applyQT` and `applyQ` -/

/-- `applyQT f` applies `Qᵀ`, for every `f` (no hypothesis on `f.tau`), with
`Q = qAcc (matrixEquiv f.qr) (linearEquivFun f.tau) (min nI nJ) = H₀ ⋯ Hₖ₋₁`.
Proof: routine (`vec_applyQTLoop`, `mat_reindex`, `vec_reindex`, `qAcc_transpose`). -/
theorem linearEquivFun_applyQT (f : QR ℝ I J) (b : ℝ^[I]) :
    (Tensor.linearEquivFun (K := ℝ) (QR.applyQT f b) ∘ fromFin) =
      (qAcc ((Tensor.matrixEquiv (K := ℝ) f.qr).submatrix fromFin fromFin)
          (Tensor.linearEquivFun (K := ℝ) f.tau ∘ fromFin)
        (min nI nJ))ᵀ *ᵥ (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) := by
  funext k
  unfold QR.applyQT
  rw [Function.comp_apply, LU.linearEquivFun_reindex]
  show vec _ k = _
  rw [vec_applyQTLoop, mat_reindex, vec_reindex, vec_reindex, qAcc_transpose]

/-- `applyQ f` applies `Q`, for every `f` (no hypothesis on `f.tau`), with
`Q = qAcc (matrixEquiv f.qr) (linearEquivFun f.tau) (min nI nJ) = H₀ ⋯ Hₖ₋₁`.
Proof: routine (`vec_applyQLoop`, `mat_reindex`, `vec_reindex`). -/
theorem linearEquivFun_applyQ (f : QR ℝ I J) (b : ℝ^[I]) :
    (Tensor.linearEquivFun (K := ℝ) (QR.applyQ f b) ∘ fromFin) =
      qAcc ((Tensor.matrixEquiv (K := ℝ) f.qr).submatrix fromFin fromFin)
          (Tensor.linearEquivFun (K := ℝ) f.tau ∘ fromFin)
        (min nI nJ) *ᵥ (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) := by
  funext k
  unfold QR.applyQ
  rw [Function.comp_apply, LU.linearEquivFun_reindex]
  show vec _ k = _
  rw [vec_applyQLoop, mat_reindex, vec_reindex, vec_reindex]

/-! ### The thin `Q` and the factor `R` -/

section ThinQ

variable {m n : ℕ}

/-- The flat zero matrix is zero entrywise.
Proof: routine (`Tensor.getElem_zero`). -/
theorem ent_zero (i : Fin m) (j : Fin n) : ent (0 : ℝ^[m * n]) i j = 0 :=
  (Tensor.getElem_eq_get (0 : ℝ^[m * n]) _).symm.trans (Tensor.getElem_zero _)

/-- A flat matrix built by `Tensor.ofFn` reads `g` at the flat index `i * n + j`.
Proof: routine (`Tensor.getElem_ofFn`). -/
theorem ent_ofFn (g : Fin (m * n) → ℝ) (i : Fin m) (j : Fin n) :
    ent (Tensor.ofFn g) i j = g (QR.flatIdx m n i j i.2 j.2) :=
  (Tensor.getElem_eq_get (Tensor.ofFn g) _).symm.trans (Tensor.getElem_ofFn g _)

/-- The unit vector `e_c`, read as a function.
Proof: routine (`Tensor.getElem_ofFn`). -/
theorem vec_unitVec (c : ℕ) :
    vec (QR.unitVec (R := ℝ) m c) = fun i : Fin m => if (i : ℕ) = c then (1 : ℝ) else 0 := by
  funext i
  exact (Tensor.getElem_eq_get (QR.unitVec (R := ℝ) m c) i).symm.trans (Tensor.getElem_ofFn _ i)

/-- `setColumn` writes the vector `x` into column `c` and leaves the other columns.
Proof: routine (`forAllIn'_rco_result`; invariant: after the rows `< i₀` the entries
`(i, c)`, `i < i₀`, are `x i`, everything else is untouched; `ent_set`). -/
theorem ent_setColumn (c : ℕ) (hcn : c < n) (x : ℝ^[m]) (out : ℝ^[m * n]) (i : Fin m)
    (j : Fin n) :
    ent (QR.setColumn m n c hcn x out) i j = if (j : ℕ) = c then x.get i else ent out i j := by
  unfold QR.setColumn
  simp only [Id.run]
  refine forAllIn'_rco_result 0 m (Nat.zero_le _) _ _
    (fun i₀ s => ∀ (i : Fin m) (j : Fin n), ent s i j =
      if (j : ℕ) = c ∧ (i : ℕ) < i₀ then x.get i else ent out i j)
    (fun s => ent s i j = if (j : ℕ) = c then x.get i else ent out i j) ?_ ?_ ?_
  · intro i j
    simp
  · intro i₀ hi₀ s hs i j
    have h2 : i₀ < m := (Std.Rco.mem_iff.mp hi₀).2
    simp only [LU.id_pure, ent_set, hs]
    by_cases h : (i : ℕ) = i₀ ∧ (j : ℕ) = c
    · obtain ⟨h1, h2'⟩ := h
      have hi : i = ⟨i₀, h2⟩ := Fin.ext h1
      subst hi
      simp [h2']
    · by_cases h3 : (j : ℕ) = c
      · have h4 : (i : ℕ) ≠ i₀ := fun e => h ⟨e, h3⟩
        have e : (i : ℕ) < i₀ + 1 ↔ (i : ℕ) < i₀ := by omega
        simp [h3, h4, e]
      · simp [h3]
  · intro s hs
    rw [hs i j]
    have := i.2
    by_cases h : (j : ℕ) = c <;> simp [h, this]

end ThinQ

section ThinQ'

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The flat thin `Q` (`thinQ`), read as a matrix, is `Q * E`: column `c` is `Q e_c`.
Proof: routine (`forAllIn'_rco_result` over the columns with the invariant that the columns
`< c` hold `(Q * E) i c'` and the others are `0`; one column is `ent_setColumn` with
`vec_applyQLoop` and `vec_unitVec`; for `c ≥ m` the column of `E` is zero). -/
theorem mat_thinQ (qr : ℝ^[nI * nJ]) (tau : ℝ^[nJ]) :
    mat (QR.thinQ nI nJ qr tau) =
      qAcc (mat qr) (vec tau) (min nI nJ) * idCols nI nJ := by
  unfold QR.thinQ
  simp only [Id.run]
  ext i c'
  refine forAllIn'_rco_result 0 nJ (Nat.zero_le _) _ _
    (fun c s => ∀ (i : Fin nI) (c' : Fin nJ), ent s i c' =
      if (c' : ℕ) < c then (qAcc (mat qr) (vec tau) (min nI nJ) * idCols nI nJ) i c' else 0)
    (fun s => ent s i c' = (qAcc (mat qr) (vec tau) (min nI nJ) * idCols nI nJ) i c') ?_ ?_ ?_
  · intro i c'
    simp [ent_zero]
  · intro c hc s hs i c''
    have hc' : c < nJ := (Std.Rco.mem_iff.mp hc).2
    by_cases hm : c < nI
    · simp only [LU.id_pure, hm, ↓reduceIte, ent_setColumn, hs]
      by_cases h : (c'' : ℕ) = c
      · have hcc : c'' = ⟨c, hc'⟩ := Fin.ext h
        subst hcc
        simp only [↓reduceIte, lt_add_iff_pos_right, Nat.lt_one_iff]
        change vec (QR.applyQLoop nI nJ qr tau (QR.unitVec nI c)) i = _
        rw [vec_applyQLoop, vec_unitVec]
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, idCols]
      · have e : (c'' : ℕ) < c + 1 ↔ (c'' : ℕ) < c := by omega
        simp [h, e]
    · simp only [LU.id_pure, hm, ↓reduceIte, hs]
      by_cases h : (c'' : ℕ) = c
      · have h1 : ¬ ((c'' : ℕ) < c) := by omega
        have h2 : (c'' : ℕ) < c + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [Matrix.mul_apply]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        have : (k : ℕ) ≠ c'' := by have := k.2; omega
        simp [idCols, this]
      · have e : (c'' : ℕ) < c + 1 ↔ (c'' : ℕ) < c := by omega
        simp [e]
  · intro s hs
    rw [hs i c']
    simp [c'.2]

end ThinQ'

section Final

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The thin `Q` of `f`, read as a matrix, is `Q * E` with `Q = qAcc … (min nI nJ)` and `E` the
first `nJ` columns of the identity (`idCols`): column `c` is `Q e_c`, and zero for `c ≥ nI`. It
holds for every `f`.
Proof: routine (`mat_thinQ`, `mat_reindex`, `vec_reindex`). -/
theorem matrixEquiv_q (f : QR ℝ I J) :
    (Tensor.matrixEquiv (K := ℝ) (QR.q f)).submatrix fromFin fromFin =
      qAcc ((Tensor.matrixEquiv (K := ℝ) f.qr).submatrix fromFin fromFin)
          (Tensor.linearEquivFun (K := ℝ) f.tau ∘ fromFin) (min nI nJ) *
        idCols nI nJ := by
  unfold QR.q
  ext i c
  rw [matrixEquiv_reindex, ← mat_apply, mat_thinQ, mat_reindex, vec_reindex]

/-- The flat index `i * n + j` of the square `n × n` matrix is the entry `(i, j)`: its division and
remainder by `n`.
Proof: routine. -/
theorem flatIdx_div_mod (i j : Fin nJ) :
    (QR.flatIdx nJ nJ i j i.2 j.2).1 / nJ = i ∧ (QR.flatIdx nJ nJ i j i.2 j.2).1 % nJ = j := by
  have hn : 0 < nJ := lt_of_le_of_lt (Nat.zero_le _) i.2
  simp only [QR.flatIdx]
  constructor
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.2]; simp
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt j.2

/-- The factor `R` of `f`, read as a matrix: the entries `(i, j)` of `f.qr` with `i ≤ j` and
`i < nI`, and `0` elsewhere. It holds for every `f` (also for a wide matrix, where the rows
`i ≥ nI` are zero).
Proof: routine (`matrixEquiv_reindex`, `ent_ofFn` and the division and remainder of the flat
index, as `Spec.LinearAlgebra.LU.matrixEquiv_upper`). -/
theorem matrixEquiv_r (f : QR ℝ I J) :
    (Tensor.matrixEquiv (K := ℝ) (QR.r f)).submatrix fromFin fromFin =
      Matrix.of fun (i j : Fin nJ) =>
        if h : i ≤ j ∧
            (i : ℕ) < nI then (Tensor.matrixEquiv (K := ℝ) f.qr).submatrix fromFin fromFin ⟨i,
            h.2⟩ j else 0 := by
  ext i j
  obtain ⟨hd, hm⟩ := flatIdx_div_mod i j
  simp only [QR.r, matrixEquiv_reindex, ent_ofFn, hd, hm, Matrix.of_apply, Fin.le_def]
  split_ifs with h1
  · have := get_reindex_flatIdx f.qr i j h1.2 j.2
    simpa using this
  · rfl

/-- For `nJ ≤ nI`, `R` is the top block `rTop` of `upper (matrixEquiv f.qr)`, the form used by
`Theory.LinearAlgebra.QR.inv_final_thin`.
Proof: routine (`matrixEquiv_r`; `i ≤ j` iff `¬ j < castLE i`). -/
theorem matrixEquiv_r_eq_rTop (f : QR ℝ I J) (hnm : nJ ≤ nI) :
    (Tensor.matrixEquiv (K := ℝ) (QR.r f)).submatrix fromFin fromFin =
        rTop hnm ((Tensor.matrixEquiv (K := ℝ) f.qr).submatrix fromFin fromFin) := by
  rw [matrixEquiv_r]
  ext i j
  have hi : (i : ℕ) < nI := lt_of_lt_of_le i.2 hnm
  simp only [rTop, upper, Matrix.of_apply, Fin.val_castLE, hi, and_true]
  by_cases h : i ≤ j
  · have h' : ¬ (j : ℕ) < i := not_lt.mpr h
    simp [h, h']
    rfl
  · have h' : (j : ℕ) < i := not_le.mp h
    simp [h, h']

/-- `QR.applyQT f b` at the first `nJ` entries is `(thin Q)ᵀ b`; this holds for every `f`,
whatever `tau` is.
Proof: routine (`linearEquivFun_applyQT`, `matrixEquiv_q`, `Matrix.transpose_mul`: `(Q E)ᵀ b =
Eᵀ (Qᵀ b)`, and `Eᵀ` selects the entries `Fin.castLE h j`). -/
theorem applyQT_eq_q (f : QR ℝ I J) (h : nJ ≤ nI) (b : ℝ^[I]) (j : Fin nJ) :
    Tensor.linearEquivFun (K := ℝ) (QR.applyQT f b) (fromFin (Fin.castLE h j)) =
      Matrix.mulVec
          (Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) (QR.q f)).submatrix fromFin fromFin))
        (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) j := by
  rw [← Function.comp_apply (f := Tensor.linearEquivFun (K := ℝ) (QR.applyQT f b)),
    linearEquivFun_applyQT, matrixEquiv_q, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  generalize
      (qAcc ((Tensor.matrixEquiv (K := ℝ) f.qr).submatrix fromFin fromFin)
      (Tensor.linearEquivFun (K := ℝ) f.tau ∘ fromFin)
    (min nI nJ))ᵀ *ᵥ (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) = w
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE h j)]
  · simp [idCols]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun e => hk (Fin.ext e)
    simp [idCols, this]
  · simp

end Final

/-! ### The column step of `factor` -/

section Step

variable {m n : ℕ}

/-- The loop of `QR.subColumnSq` is `belowSq` of column `j`.
Proof: routine (`LU.forAllIn'_sub_sum` over `j < i < m`). -/
theorem subColumnSq_eq (j : ℕ) (hjm : j < m) (hjn : j < n) (a : ℝ^[m * n]) :
    QR.subColumnSq m n j hjn a = belowSq (fun i => mat a i ⟨j, hjn⟩) ⟨j, hjm⟩ := by
  unfold QR.subColumnSq
  simp only [Id.run]
  rw [LU.forAllIn'_sub_sum (j + 1) m (by omega) le_rfl _
    (fun i : Fin m => -(ent a i ⟨j, hjn⟩ * ent a i ⟨j, hjn⟩)) _ fun i hi acc => by
      simp only [get_flatIdx, LU.id_pure]
      ring]
  change 0 - _ = _
  unfold belowSq
  rw [zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < m) ↔ (⟨j, hjm⟩ : Fin m) < i := by
    rw [Fin.lt_def]
    have := i.2
    simp only
    omega
  by_cases h : (⟨j, hjm⟩ : Fin m) < i
  · simp [h, e.mpr h, mat_apply, sq]
  · have h' : ¬(j < (i : ℕ)) := fun h'' => h (Fin.lt_def.mpr h'')
    simp [h, h']

/-- `QR.scaleColumn` divides the entries of column `j` below the diagonal by `d`.
Proof: routine (`forAllIn'_rco_result`; invariant: the rows `j < i < i₀` of column `j` are
divided). -/
theorem ent_scaleColumn (j : ℕ) (hjm : j < m) (hjn : j < n) (d : ℝ) (a : ℝ^[m * n])
    (i : Fin m) (c : Fin n) :
    ent (QR.scaleColumn m n j hjn d a) i c =
      if (c : ℕ) = j ∧ j < (i : ℕ) then ent a i c / d else ent a i c := by
  unfold QR.scaleColumn
  simp only [Id.run]
  refine forAllIn'_rco_result (j + 1) m (by omega) _ _
    (fun i₀ s => ∀ (i : Fin m) (c : Fin n), ent s i c =
      if (c : ℕ) = j ∧ j < (i : ℕ) ∧ (i : ℕ) < i₀ then ent a i c / d else ent a i c)
    (fun s => ent s i c = if (c : ℕ) = j ∧ j < (i : ℕ) then ent a i c / d else ent a i c)
    ?_ ?_ ?_
  · intro i c
    simp
  · intro i₀ hi₀ s hs i c
    have h1 : j + 1 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
    have h2 : i₀ < m := (Std.Rco.mem_iff.mp hi₀).2
    simp only [LU.id_pure, ent_set, get_flatIdx, hs]
    by_cases h : (i : ℕ) = i₀ ∧ (c : ℕ) = j
    · obtain ⟨hi, hc⟩ := h
      have hi' : i = ⟨i₀, h2⟩ := Fin.ext hi
      have hc' : c = ⟨j, hjn⟩ := Fin.ext hc
      subst hi' hc'
      simp [show j < i₀ by omega]
    · have e : ((c : ℕ) = j ∧ j < (i : ℕ) ∧ (i : ℕ) < i₀ + 1) ↔
          ((c : ℕ) = j ∧ j < (i : ℕ) ∧ (i : ℕ) < i₀) := by omega
      simp only [h, ↓reduceIte, e]
  · intro s hs
    rw [hs i c]
    have := i.2
    have e : ((c : ℕ) = j ∧ j < (i : ℕ) ∧ (i : ℕ) < m) ↔ ((c : ℕ) = j ∧ j < (i : ℕ)) := by omega
    simp only [e]

/-- The dot-product loop of `QR.reflectorDot` is `vⱼ ⬝ᵥ a[:, c]` with
`vⱼ = packedVec (mat a) j`.
Proof: routine (`LU.forAllIn'_sub_sum` for the sum over `i > j`; the entry `j` of `vⱼ` is
`1`). -/
theorem reflectorDot_eq (j c : ℕ) (hjm : j < m) (hjn : j < n) (hcn : c < n) (a : ℝ^[m * n]) :
    QR.reflectorDot m n j c hjm hjn hcn a =
      packedVec (mat a) ⟨j, hjn⟩ ⬝ᵥ fun r => mat a r ⟨c, hcn⟩ := by
  unfold QR.reflectorDot
  simp only [Id.run]
  rw [LU.forAllIn'_sub_sum (j + 1) m (by omega) le_rfl _
    (fun i : Fin m => -(ent a i ⟨j, hjn⟩ * ent a i ⟨c, hcn⟩)) _ fun i hi acc => by
      simp only [get_flatIdx, LU.id_pure]
      ring]
  have key : ∀ i : Fin m, packedVec (mat a) ⟨j, hjn⟩ i * mat a i ⟨c, hcn⟩ =
      (if i = ⟨j, hjm⟩ then ent a ⟨j, hjm⟩ ⟨c, hcn⟩ else 0) -
        (if j + 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then -(ent a i ⟨j, hjn⟩ * ent a i ⟨c, hcn⟩)
          else 0) := by
    intro i
    by_cases hij : (i : ℕ) = j
    · have hi : i = ⟨j, hjm⟩ := Fin.ext hij
      subst hi
      simp [packedVec, mat_apply]
    · have hi : i ≠ ⟨j, hjm⟩ := fun e => hij (by rw [e])
      by_cases hlt : (i : ℕ) < j
      · simp [packedVec, hlt, hi, show ¬(j + 1 ≤ (i : ℕ)) by omega]
      · simp [packedVec, hlt, hij, hi, show j + 1 ≤ (i : ℕ) by omega, mat_apply]
  change ent a ⟨j, hjm⟩ ⟨c, hcn⟩ - _ = _
  simp only [dotProduct, key, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- `QR.reflectorUpdate` for a column `c ≠ j` subtracts `tw • vⱼ` from column `c`, with
`vⱼ = packedVec (mat a) j`, and leaves the other columns.
Proof: routine (`forAllIn'_rco_result`; invariant: the rows `j` and `j < i < i₀` of column `c`
are updated; column `j`, which the loop reads, is not written as `c ≠ j`). -/
theorem ent_reflectorUpdate (j c : ℕ) (hjm : j < m) (hjn : j < n) (hcn : c < n) (hcj : c ≠ j)
    (tw : ℝ) (a : ℝ^[m * n]) (i : Fin m) (c' : Fin n) :
    ent (QR.reflectorUpdate m n j c hjm hjn hcn tw a) i c' =
      if (c' : ℕ) = c then ent a i c' - tw * packedVec (mat a) ⟨j, hjn⟩ i else ent a i c' := by
  unfold QR.reflectorUpdate
  simp only [Id.run]
  refine forAllIn'_rco_result (j + 1) m (by omega) _ _
    (fun i₀ s => ∀ (i : Fin m) (c' : Fin n), ent s i c' =
      if (c' : ℕ) = c ∧ ((i : ℕ) = j ∨ (j < (i : ℕ) ∧ (i : ℕ) < i₀)) then
        ent a i c' - tw * packedVec (mat a) ⟨j, hjn⟩ i
      else ent a i c')
    (fun s => ent s i c' =
      if (c' : ℕ) = c then ent a i c' - tw * packedVec (mat a) ⟨j, hjn⟩ i else ent a i c')
    ?_ ?_ ?_
  · intro i c'
    simp only [ent_set, get_flatIdx]
    by_cases h : (i : ℕ) = j ∧ (c' : ℕ) = c
    · obtain ⟨hi, hc⟩ := h
      have hi' : i = ⟨j, hjm⟩ := Fin.ext hi
      have hc' : c' = ⟨c, hcn⟩ := Fin.ext hc
      subst hi' hc'
      simp [packedVec]
    · have e : ¬((c' : ℕ) = c ∧ ((i : ℕ) = j ∨ (j < (i : ℕ) ∧ (i : ℕ) < j + 1))) := by omega
      simp only [h, e, ↓reduceIte]
  · intro i₀ hi₀ s hs i c'
    have h1 : j + 1 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
    have h2 : i₀ < m := (Std.Rco.mem_iff.mp hi₀).2
    have hsj : ent s ⟨i₀, h2⟩ ⟨j, hjn⟩ = ent a ⟨i₀, h2⟩ ⟨j, hjn⟩ := by
      rw [hs]
      simp [hcj.symm]
    have hsc : ent s ⟨i₀, h2⟩ ⟨c, hcn⟩ = ent a ⟨i₀, h2⟩ ⟨c, hcn⟩ := by
      rw [hs]
      simp [show i₀ ≠ j by omega]
    simp only [LU.id_pure, ent_set, get_flatIdx, hsj, hsc]
    by_cases h : (i : ℕ) = i₀ ∧ (c' : ℕ) = c
    · obtain ⟨hi, hc⟩ := h
      have hi' : i = ⟨i₀, h2⟩ := Fin.ext hi
      have hc' : c' = ⟨c, hcn⟩ := Fin.ext hc
      subst hi' hc'
      simp [packedVec, show ¬(i₀ < j) by omega, show i₀ ≠ j by omega, show j < i₀ by omega,
        mat_apply]
    · have e : ((c' : ℕ) = c ∧ ((i : ℕ) = j ∨ (j < (i : ℕ) ∧ (i : ℕ) < i₀ + 1))) ↔
          ((c' : ℕ) = c ∧ ((i : ℕ) = j ∨ (j < (i : ℕ) ∧ (i : ℕ) < i₀))) := by omega
      simp only [h, ↓reduceIte, hs, e]
  · intro s hs
    rw [hs i c']
    have := i.2
    by_cases hc : (c' : ℕ) = c
    · by_cases hi : (i : ℕ) < j
      · simp [hc, packedVec, hi]
      · have e : (c' : ℕ) = c ∧ ((i : ℕ) = j ∨ (j < (i : ℕ) ∧ (i : ℕ) < m)) := by omega
        simp only [e, and_self, ↓reduceIte]
    · simp [hc]

/-- The `β` of `QR.step` at `ℝ` (`ROps.sqrt` is `Real.sqrt`) is `houseBeta` of the
column, with `belowSq` for the Impl's `s`.
Proof: routine (unfold `houseBeta`, `α * α = α ^ 2`). -/
theorem step_beta (j : ℕ) (hjm : j < m) (hjn : j < n) (a : ℝ^[m * n]) :
    (if a.get (QR.flatIdx m n j j hjm hjn) < 0 then
        ROps.sqrt (a.get (QR.flatIdx m n j j hjm hjn) * a.get (QR.flatIdx m n j j hjm hjn) +
          belowSq (fun i => mat a i ⟨j, hjn⟩) ⟨j, hjm⟩)
      else -ROps.sqrt (a.get (QR.flatIdx m n j j hjm hjn) * a.get (QR.flatIdx m n j j hjm hjn) +
          belowSq (fun i => mat a i ⟨j, hjn⟩) ⟨j, hjm⟩)) =
      houseBeta (fun i => mat a i ⟨j, hjn⟩) ⟨j, hjm⟩ := by
  simp only [houseBeta, sq]
  rfl

/-- The column step of the Impl at `ℝ`, with the flat matrix read through `mat` and `tau` through
`vec`, is `Theory.LinearAlgebra.QR.qrStep`.
Proof: routine (`subColumnSq_eq` for `s`, `step_beta` for `β`; then entry by entry: `ent_set` and
`ent_scaleColumn` give column `j`, whose `packedVec` is `houseVec`; the loop over the columns
`c > j` (`forAllIn'_rco_result`, invariant: the columns `j < c < c₀` are updated) reads
column `j` and column `c`, both unchanged so far, so `reflectorDot_eq` and
`ent_reflectorUpdate` give `M[:, c] - τ (vᵀ M[:, c]) v`). -/
theorem mat_step (s : ℝ) (j : ℕ) (hjm : j < m) (hjn : j < n) (a : ℝ^[m * n]) (tau : ℝ^[n]) :
    (mat (QR.step m n j s hjm hjn a tau).1, vec (QR.step m n j s hjm hjn a tau).2) =
      qrStep (mat a) (vec tau) j hjm hjn := by
  have hs := subColumnSq_eq j hjm hjn a
  by_cases h0 : belowSq (fun i => mat a i ⟨j, hjn⟩) ⟨j, hjm⟩ = 0
  · rw [qrStep_of_belowSq_eq_zero _ _ _ _ _ h0]
    unfold QR.step
    simp [hs, h0]
  · unfold QR.step
    simp only [isTiny_real, hs, h0, decide_false, Bool.false_eq_true, ↓reduceIte, step_beta]
    simp only [qrStep, h0, ↓reduceIte, get_flatIdx]
    set x : Fin m → ℝ := fun i => mat a i ⟨j, hjn⟩ with hx
    set β := houseBeta x ⟨j, hjm⟩ with hβ
    have hα : ent a ⟨j, hjm⟩ ⟨j, hjn⟩ = x ⟨j, hjm⟩ := rfl
    have htau : (β - ent a ⟨j, hjm⟩ ⟨j, hjn⟩) / β = houseTau x ⟨j, hjm⟩ := by
      simp only [houseTau, h0, ↓reduceIte, hα]
      rfl
    rw [htau]
    set a1 := (QR.scaleColumn m n j hjn (ent a ⟨j, hjm⟩ ⟨j, hjn⟩ - β) a).set
      (QR.flatIdx m n j j hjm hjn) β with ha1
    have hent1 : ∀ i c, ent a1 i c =
        if (i : ℕ) = j ∧ (c : ℕ) = j then β
        else if (c : ℕ) = j ∧ j < (i : ℕ) then ent a i c / (x ⟨j, hjm⟩ - β) else ent a i c :=
      fun i c => by
        rw [ha1, ent_set, ent_scaleColumn _ hjm]
        rfl
    have hv : packedVec (mat a1) ⟨j, hjn⟩ = houseVec x ⟨j, hjm⟩ := by
      funext i
      have hlt : i < (⟨j, hjm⟩ : Fin m) ↔ (i : ℕ) < j := Fin.lt_def
      have heq : i = (⟨j, hjm⟩ : Fin m) ↔ (i : ℕ) = j := Fin.ext_iff
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · simp [packedVec, houseVec, hlt, h]
      · have hi : i = ⟨j, hjm⟩ := Fin.ext h
        subst hi
        simp [packedVec, houseVec]
      · simp only [packedVec, houseVec, hlt, heq, mat_apply, hent1, h0,
          show ¬((i : ℕ) < j) by omega,
          show (i : ℕ) ≠ j by omega, h, and_true, ↓reduceIte]
        rfl
    have hcol : ∀ c : Fin n, (c : ℕ) ≠ j → (fun r => mat a1 r c) = fun r => mat a r c := by
      intro c hc
      funext r
      simp [mat_apply, hent1, hc]
    refine Prod.ext ?_ ?_
    · ext i c
      simp only [Id.run, bind_pure, Matrix.of_apply]
      rw [mat_apply]
      refine forAllIn'_rco_result (j + 1) n (by omega) _ _
        (fun c₀ s => ∀ (i : Fin m) (c : Fin n), ent s i c =
          if j < (c : ℕ) ∧ (c : ℕ) < c₀ then
            ent a1 i c - houseTau x ⟨j, hjm⟩ * (houseVec x ⟨j, hjm⟩ ⬝ᵥ fun r => mat a r c) *
              houseVec x ⟨j, hjm⟩ i
          else ent a1 i c) (fun s => ent s i c = _) ?_ ?_ ?_
      · intro i c
        have : ¬(j < (c : ℕ) ∧ (c : ℕ) < j + 1) := by omega
        simp only [this, ↓reduceIte]
      · intro c₀ hc₀ s hs i c
        have h1 : j + 1 ≤ c₀ := (Std.Rco.mem_iff.mp hc₀).1
        have h2 : c₀ < n := (Std.Rco.mem_iff.mp hc₀).2
        have hsv : packedVec (mat s) ⟨j, hjn⟩ = houseVec x ⟨j, hjm⟩ := by
          rw [← hv]
          funext r
          simp only [packedVec, mat_apply, hs, show ¬(j < j) from lt_irrefl j, false_and,
            ↓reduceIte]
        have hsc : (fun r => mat s r ⟨c₀, h2⟩) = fun r => mat a r ⟨c₀, h2⟩ := by
          rw [← hcol ⟨c₀, h2⟩ (by simp only; omega)]
          funext r
          simp only [mat_apply, hs, lt_irrefl, and_false, ↓reduceIte]
        simp only [LU.id_pure, ent_reflectorUpdate _ _ hjm hjn h2 (by omega : c₀ ≠ j),
          reflectorDot_eq, hsv, hsc, hs]
        by_cases hc : (c : ℕ) = c₀
        · have hc' : c = ⟨c₀, h2⟩ := Fin.ext hc
          subst hc'
          simp only [show j < c₀ by omega, lt_irrefl, and_false, ↓reduceIte, lt_add_one,
            and_self]
        · have e : (j < (c : ℕ) ∧ (c : ℕ) < c₀ + 1) ↔ (j < (c : ℕ) ∧ (c : ℕ) < c₀) := by omega
          simp only [hc, ↓reduceIte, e]
      · intro s hs
        rw [hs i c]
        have := c.2
        rcases lt_trichotomy (c : ℕ) j with h | h | h
        · simp [show ¬(j < (c : ℕ)) by omega, show (c : ℕ) ≠ j by omega, hent1, mat_apply]
        · have hc' : c = ⟨j, hjn⟩ := Fin.ext h
          subst hc'
          rcases lt_trichotomy (i : ℕ) j with hi | hi | hi
          · simp [hent1, hi, show (i : ℕ) ≠ j by omega, show ¬(j < (i : ℕ)) by omega, mat_apply]
          · simp [hent1, hi]
          · simp only [hent1, lt_irrefl, false_and, ↓reduceIte, show (i : ℕ) ≠ j by omega,
              show ¬((i : ℕ) < j) by omega, hi, and_self]
            rw [← hv]
            simp [packedVec, show ¬((i : ℕ) < j) by omega, show (i : ℕ) ≠ j by omega, mat_apply,
              hent1, hi]
        · have hcol' := congrFun (hcol c (by omega)) i
          simp only [mat_apply] at hcol'
          simp [h, show (c : ℕ) ≠ j by omega, hcol', mat_apply]
    · funext k
      show vec (tau.set ⟨j, hjn⟩ (houseTau x ⟨j, hjm⟩)) k = _
      by_cases hk : k = ⟨j, hjn⟩
      · subst hk
        simp [vec, LU.get_set_self]
      · simp [vec, hk, LU.get_set_of_ne _ _ (Ne.symm hk)]

/-- The column loop `QR.stepLoop` at `ℝ`, read through `mat` and `vec`, is
`Theory.LinearAlgebra.QR.qrLoop` over the columns `0, …, min m n - 1`.
Proof: routine (`forAllIn'_rco_mprod` for the two mutable variables, then
`forAllIn'_rco_result` with the invariant `(mat a, vec tau) = qrLoop … k` and `mat_step`). -/
theorem stepLoop_eq (s : ℝ) (a : ℝ^[m * n]) (tau : ℝ^[n]) :
    (mat (QR.stepLoop m n s a tau).1, vec (QR.stepLoop m n s a tau).2) =
      qrLoop (mat a) (vec tau) (min m n) := by
  unfold QR.stepLoop
  simp only [Id.run]
  rw [forAllIn'_rco_mprod]
  refine forAllIn'_rco_result 0 (min m n) (Nat.zero_le _) _ _
    (fun k (s : MProd (ℝ^[m * n]) (ℝ^[n])) => (mat s.fst, vec s.snd) = qrLoop (mat a) (vec tau) k)
    (fun s : MProd (ℝ^[m * n]) (ℝ^[n]) =>
      (mat s.fst, vec s.snd) = qrLoop (mat a) (vec tau) (min m n)) rfl ?_ fun s hs => hs
  intro k hk s hs
  have hk' : k < min m n := (Std.Rco.mem_iff.mp hk).2
  have h : k < m ∧ k < n := ⟨by omega, by omega⟩
  simp only [LU.id_pure, qrLoop, h, and_self, ↓reduceDIte]
  rw [← hs]
  exact mat_step _ k h.1 h.2 _ _

end Step

/-! ### `factor` follows the Theory recurrence -/

section FactorSpec

/-- The flat zero vector is zero.
Proof: routine (`Tensor.getElem_zero`). -/
theorem vec_zero {n : ℕ} : vec (0 : ℝ^[n]) = 0 := by
  funext i
  exact (Tensor.getElem_eq_get (0 : ℝ^[n]) i).symm.trans (Tensor.getElem_zero _)

/-- `QR.factor A` at `ℝ`, read through `matrixEquiv` and `linearEquivFun`, is the result of
`Theory.LinearAlgebra.QR.qrLoop` from `matrixEquiv A` and `τ = 0` over the columns
`0, …, min nI nJ - 1`.
Proof: routine (`stepLoop_eq` on the flat copy, `mat_reindex`, `vec_zero`, and
`matrixEquiv_reindex`, `LU.linearEquivFun_reindex` for the results). -/
theorem factor_eq_qrLoop (A : ℝ^[I, J]) :
    ((Tensor.matrixEquiv (K := ℝ) (QR.factor A).qr).submatrix fromFin fromFin,
        (Tensor.linearEquivFun (K := ℝ) (QR.factor A).tau ∘ fromFin)) =
      qrLoop ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) 0 (min nI nJ) := by
  have h := stepLoop_eq (LU.maxAbs (A.reindex (J := Fin (nI * nJ)))) (A.reindex (J := Fin (nI * nJ))) 0
  rw [mat_reindex, vec_zero] at h
  rw [← h]
  unfold QR.factor
  dsimp only
  generalize QR.stepLoop nI nJ (LU.maxAbs (A.reindex (J := Fin (nI * nJ))))
    (A.reindex (J := Fin (nI * nJ))) 0 = L
  obtain ⟨a, t⟩ := L
  refine Prod.ext ?_ ?_
  · ext i j
    exact matrixEquiv_reindex (I := I) (J := J) a i j
  · funext k
    exact LU.linearEquivFun_reindex (I := J) t k

/-- The invariant of `Theory.LinearAlgebra.QR` holds for `QR.factor A` after all `min nI nJ`
columns, for every shape (wide included): `A = Q * rPart …` with `Q` the product of the
reflectors of `f.qr`, `f.tau`, each reflector orthogonal (`τ j = 0` or `τ j vⱼᵀ vⱼ = 2`), and
`τ j = 0` for `j ≥ min nI nJ`.
Proof: routine (`factor_eq_qrLoop`, `Theory.LinearAlgebra.QR.qrLoop_inv`). -/
theorem factor_inv (A : ℝ^[I, J]) :
    Inv ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) (min nI nJ)
      ((Tensor.matrixEquiv (K := ℝ) (QR.factor A).qr).submatrix fromFin fromFin)
      (Tensor.linearEquivFun (K := ℝ) (QR.factor A).tau ∘ fromFin) := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (factor_eq_qrLoop A)
  dsimp only at h1 h2
  rw [h1, h2]
  exact qrLoop_inv _ _ le_rfl

/-- `QR.factor` computes a QR factorization: for `nJ ≤ nI`, the thin `Q` and `R` of
`QR.factor A` satisfy `Q * R = A`, `Qᵀ * Q = 1`, and `R` is upper triangular.
Proof: routine (`factor_inv`, then `Theory.LinearAlgebra.QR.inv_final_thin` with
`matrixEquiv_q` and `matrixEquiv_r_eq_rTop`). -/
theorem factor_spec (A : ℝ^[I, J]) (h : nJ ≤ nI) :
    (Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A))).submatrix fromFin fromFin *
        (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).submatrix fromFin fromFin =
            (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin ∧
      Matrix.transpose
          ((Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A))).submatrix fromFin fromFin) *
        (Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A))).submatrix fromFin fromFin = 1 ∧
      ((Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).submatrix fromFin
          fromFin).IsUpperTriangular := by
  rw [matrixEquiv_q, matrixEquiv_r_eq_rTop _ h]
  exact inv_final_thin h (factor_inv A)

end FactorSpec

section Orthogonal

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The implicit `Q` of `QR.factor A` is orthogonal: `Qᵀ Q = 1` and `Q Qᵀ = 1`, with
`Q = qAcc (matrixEquiv (factor A).qr) (linearEquivFun (factor A).tau) (min nI nJ)`. Wide included.
Proof: routine (`factor_inv`, `Theory.LinearAlgebra.QR.qAcc_orthogonal`). -/
theorem qAcc_factor_orthogonal (A : ℝ^[I, J]) :
    (qAcc ((Tensor.matrixEquiv (K := ℝ) (QR.factor A).qr).submatrix fromFin fromFin)
        (Tensor.linearEquivFun (K := ℝ) (QR.factor A).tau ∘ fromFin) (min nI nJ))ᵀ *
      qAcc ((Tensor.matrixEquiv (K := ℝ) (QR.factor A).qr).submatrix fromFin fromFin)
        (Tensor.linearEquivFun (K := ℝ) (QR.factor A).tau ∘ fromFin) (min nI nJ) = 1 ∧
    qAcc ((Tensor.matrixEquiv (K := ℝ) (QR.factor A).qr).submatrix fromFin fromFin)
        (Tensor.linearEquivFun (K := ℝ) (QR.factor A).tau ∘ fromFin) (min nI nJ) *
      (qAcc ((Tensor.matrixEquiv (K := ℝ) (QR.factor A).qr).submatrix fromFin fromFin)
        (Tensor.linearEquivFun (K := ℝ) (QR.factor A).tau ∘ fromFin) (min nI nJ))ᵀ = 1 :=
  qAcc_orthogonal _ _ _ (factor_inv A).2.1

/-- `applyQ` and `applyQT` are inverse to each other for the factorization `QR.factor A`, for
every shape.
Proof: routine (`linearEquivFun_applyQ`, `linearEquivFun_applyQT`, `qAcc_factor_orthogonal`,
injectivity of `linearEquivFun`). -/
theorem applyQ_applyQT (A : ℝ^[I, J]) (b : ℝ^[I]) :
    QR.applyQ (QR.factor A) (QR.applyQT (QR.factor A) b) = b ∧
      QR.applyQT (QR.factor A) (QR.applyQ (QR.factor A) b) = b := by
  obtain ⟨h1, h2⟩ := qAcc_factor_orthogonal A
  constructor
  · apply eq_of_linearEquivFun_comp_fromFin
    rw [linearEquivFun_applyQ, linearEquivFun_applyQT, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  · apply eq_of_linearEquivFun_comp_fromFin
    rw [linearEquivFun_applyQT, linearEquivFun_applyQ, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

/-- `applyQT` for the factorization `QR.factor A` preserves the Euclidean norm, for every shape.
Proof: routine (`norm_sq_eq_dotProduct`; `(Qᵀ x) ⬝ᵥ (Qᵀ x) = x ⬝ᵥ (Q (Qᵀ x)) = x ⬝ᵥ x` by
`Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose` and `qAcc_factor_orthogonal`). -/
theorem applyQT_norm (A : ℝ^[I, J]) (b : ℝ^[I]) :
    ‖QR.applyQT (QR.factor A) b‖ = ‖b‖ := by
  obtain ⟨-, h2⟩ := qAcc_factor_orthogonal A
  have h : ‖QR.applyQT (QR.factor A) b‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [norm_sq_eq_dotProduct, norm_sq_eq_dotProduct, linearEquivFun_applyQT]
    generalize hx : (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) = x
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Orthogonal

end SciLean.Spec.LinearAlgebra.QR
