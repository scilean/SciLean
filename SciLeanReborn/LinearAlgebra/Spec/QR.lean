module

public import SciLeanReborn.LinearAlgebra.Impl.QR
public import SciLeanReborn.LinearAlgebra.Theory.QR
public import SciLeanReborn.LinearAlgebra.Spec.LU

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

`finvecEquiv_applyQT` and `finvecEquiv_applyQ` state these for `f : Impl.LinearAlgebra.QR ℝ I J`
through `Tensor.matrixEquiv f.qr` and `Tensor.finvecEquiv f.tau`: `applyQT f` is `Qᵀ` and
`applyQ f` is `Q`, with `Q = Theory.LinearAlgebra.QR.qAcc … (min nI nJ)`. The `for_all_fast`
loops are handled by `Spec.LinearAlgebra.LU.forAllIn'_rco_result` and `forAllIn'_sub_sum`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.QR

open NumLean SciLeanReborn.Impl.LinearAlgebra SciLeanReborn.Theory.LinearAlgebra.QR
  SciLeanReborn.Theory.LinearAlgebra.Householder Matrix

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
Proof: routine (both read the storage at offset `i * nJ + j`). -/
theorem get_reindex_flatIdx (A : ℝ^[I, J]) (i j : ℕ) (hi : i < nI) (hj : j < nJ) :
    (A.reindex (J := Fin (nI * nJ))).get (QR.flatIdx nI nJ i j hi hj) =
      Tensor.matrixEquiv (K := ℝ) A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [Tensor.matrixEquiv, Tensor.reindex, Tensor.get, Tensor.getElem_eq_get]
  congr 1
  simp [Tensor.offset, QR.flatIdx, toFin, finProdFinEquiv_apply_val]
  ring

/-- The flat copy of a matrix, read as a matrix, is `matrixEquiv` of it.
Proof: routine (`get_reindex_flatIdx`). -/
theorem mat_reindex (A : ℝ^[I, J]) :
    mat (A.reindex (J := Fin (nI * nJ))) = Tensor.matrixEquiv (K := ℝ) A := by
  ext i j
  exact get_reindex_flatIdx A i j i.2 j.2

/-- A flat matrix reindexed to `I × J`, read through `matrixEquiv`, is `ent` of it.
Proof: routine (`get_reindex_flatIdx`; reindexing twice is the identity on the storage). -/
theorem matrixEquiv_reindex (a : ℝ^[nI * nJ]) (i : Fin nI) (j : Fin nJ) :
    Tensor.matrixEquiv (K := ℝ) (a.reindex (J := I × J)) i j = ent a i j := by
  rw [← get_reindex_flatIdx]
  rfl

/-- The `Fin nI`-indexed copy of a vector, read as a function, is `finvecEquiv` of it.
Proof: routine (`LU.get_reindex_fin`). -/
theorem vec_reindex (b : ℝ^[I]) : vec (b.reindex (J := Fin nI)) = Tensor.finvecEquiv (K := ℝ) b := by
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
Proof: routine (`LU.forAllIn'_rco_result`; invariant after the rows `< i₀`: the entries `j` and
`j < k < i₀` are updated, the others untouched). -/
theorem vec_vecUpdate (j : ℕ) (hjm : j < m) (hjn : j < n) (tw : ℝ) (qr : ℝ^[m * n])
    (x : ℝ^[m]) :
    vec (QR.vecUpdate m n j hjm hjn tw qr x) = vec x - tw • packedVec (mat qr) ⟨j, hjn⟩ := by
  unfold QR.vecUpdate
  simp only [Id.run]
  refine LU.forAllIn'_rco_result (j + 1) m (by omega) _ _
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
Proof: routine (`LU.forAllIn'_rco_result` with the invariant `vec s = qAccT … i *ᵥ vec x`, and
`vec_applyReflector_eq_reflAt`). -/
theorem vec_applyQTLoop (qr : ℝ^[m * n]) (tau : ℝ^[n]) (x : ℝ^[m]) :
    vec (QR.applyQTLoop m n qr tau x) = qAccT (mat qr) (vec tau) (min m n) *ᵥ vec x := by
  unfold QR.applyQTLoop
  simp only [Id.run]
  refine LU.forAllIn'_rco_result 0 (min m n) (Nat.zero_le _) _ _
    (fun k s => vec s = qAccT (mat qr) (vec tau) k *ᵥ vec x) _ ?_ ?_ fun s hs => hs
  · simp [qAccT]
  · intro k hk s hs
    rw [LU.id_pure, vec_applyReflector_eq_reflAt, hs, qAccT, Matrix.mulVec_mulVec]

/-- The reversed loop `applyQLoop` applies `Hₖ₋₁` first: it is `H₀ ⋯ Hₖ₋₁ x = qAcc … k *ᵥ x`
with `k = min m n`.
Proof: routine (`LU.forAllIn'_rco_result` with the invariant `vec s = qTail … k r *ᵥ vec x` after
`r` passes, then `qTail_self`). -/
theorem vec_applyQLoop (qr : ℝ^[m * n]) (tau : ℝ^[n]) (x : ℝ^[m]) :
    vec (QR.applyQLoop m n qr tau x) = qAcc (mat qr) (vec tau) (min m n) *ᵥ vec x := by
  unfold QR.applyQLoop
  simp only [Id.run]
  rw [← qTail_self]
  refine LU.forAllIn'_rco_result 0 (min m n) (Nat.zero_le _) _ _
    (fun r s => vec s = qTail (mat qr) (vec tau) (min m n) r *ᵥ vec x) _ ?_ ?_ fun s hs => hs
  · simp [qTail]
  · intro r hr s hs
    rw [LU.id_pure, vec_applyReflector_eq_reflAt, hs, qTail, Matrix.mulVec_mulVec]

end Kernels

/-! ### `applyQT` and `applyQ` -/

/-- `applyQT f` applies `Qᵀ`, for every `f` (no hypothesis on `f.tau`), with
`Q = qAcc (matrixEquiv f.qr) (finvecEquiv f.tau) (min nI nJ) = H₀ ⋯ Hₖ₋₁`.
Proof: routine (`vec_applyQTLoop`, `mat_reindex`, `vec_reindex`, `qAcc_transpose`). -/
theorem finvecEquiv_applyQT (f : QR ℝ I J) (b : ℝ^[I]) :
    Tensor.finvecEquiv (K := ℝ) (QR.applyQT f b) =
      (qAcc (Tensor.matrixEquiv (K := ℝ) f.qr) (Tensor.finvecEquiv (K := ℝ) f.tau)
        (min nI nJ))ᵀ *ᵥ Tensor.finvecEquiv (K := ℝ) b := by
  funext k
  unfold QR.applyQT
  rw [LU.finvecEquiv_reindex]
  show vec _ k = _
  rw [vec_applyQTLoop, mat_reindex, vec_reindex, vec_reindex, qAcc_transpose]

/-- `applyQ f` applies `Q`, for every `f` (no hypothesis on `f.tau`), with
`Q = qAcc (matrixEquiv f.qr) (finvecEquiv f.tau) (min nI nJ) = H₀ ⋯ Hₖ₋₁`.
Proof: routine (`vec_applyQLoop`, `mat_reindex`, `vec_reindex`). -/
theorem finvecEquiv_applyQ (f : QR ℝ I J) (b : ℝ^[I]) :
    Tensor.finvecEquiv (K := ℝ) (QR.applyQ f b) =
      qAcc (Tensor.matrixEquiv (K := ℝ) f.qr) (Tensor.finvecEquiv (K := ℝ) f.tau)
        (min nI nJ) *ᵥ Tensor.finvecEquiv (K := ℝ) b := by
  funext k
  unfold QR.applyQ
  rw [LU.finvecEquiv_reindex]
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
Proof: routine (`LU.forAllIn'_rco_result`; invariant: after the rows `< i₀` the entries
`(i, c)`, `i < i₀`, are `x i`, everything else is untouched; `ent_set`). -/
theorem ent_setColumn (c : ℕ) (hcn : c < n) (x : ℝ^[m]) (out : ℝ^[m * n]) (i : Fin m)
    (j : Fin n) :
    ent (QR.setColumn m n c hcn x out) i j = if (j : ℕ) = c then x.get i else ent out i j := by
  unfold QR.setColumn
  simp only [Id.run]
  refine LU.forAllIn'_rco_result 0 m (Nat.zero_le _) _ _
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
Proof: routine (`LU.forAllIn'_rco_result` over the columns with the invariant that the columns
`< c` hold `(Q * E) i c'` and the others are `0`; one column is `ent_setColumn` with
`vec_applyQLoop` and `vec_unitVec`; for `c ≥ m` the column of `E` is zero). -/
theorem mat_thinQ (qr : ℝ^[nI * nJ]) (tau : ℝ^[nJ]) :
    mat (QR.thinQ nI nJ qr tau) =
      qAcc (mat qr) (vec tau) (min nI nJ) * idCols nI nJ := by
  unfold QR.thinQ
  simp only [Id.run]
  ext i c'
  refine LU.forAllIn'_rco_result 0 nJ (Nat.zero_le _) _ _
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
    Tensor.matrixEquiv (K := ℝ) (QR.q f) =
      qAcc (Tensor.matrixEquiv (K := ℝ) f.qr) (Tensor.finvecEquiv (K := ℝ) f.tau) (min nI nJ) *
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
    Tensor.matrixEquiv (K := ℝ) (QR.r f) =
      Matrix.of fun (i j : Fin nJ) =>
        if h : i ≤ j ∧ (i : ℕ) < nI then Tensor.matrixEquiv (K := ℝ) f.qr ⟨i, h.2⟩ j else 0 := by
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
    Tensor.matrixEquiv (K := ℝ) (QR.r f) = rTop hnm (Tensor.matrixEquiv (K := ℝ) f.qr) := by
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
Proof: routine (`finvecEquiv_applyQT`, `matrixEquiv_q`, `Matrix.transpose_mul`: `(Q E)ᵀ b =
Eᵀ (Qᵀ b)`, and `Eᵀ` selects the entries `Fin.castLE h j`). -/
theorem applyQT_eq_q (f : QR ℝ I J) (h : nJ ≤ nI) (b : ℝ^[I]) (j : Fin nJ) :
    Tensor.finvecEquiv (K := ℝ) (QR.applyQT f b) (Fin.castLE h j) =
      Matrix.mulVec (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q f)))
        (Tensor.finvecEquiv (K := ℝ) b) j := by
  rw [finvecEquiv_applyQT, matrixEquiv_q, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  generalize (qAcc (Tensor.matrixEquiv (K := ℝ) f.qr) (Tensor.finvecEquiv (K := ℝ) f.tau)
    (min nI nJ))ᵀ *ᵥ Tensor.finvecEquiv (K := ℝ) b = w
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castLE h j)]
  · simp [idCols]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun e => hk (Fin.ext e)
    simp [idCols, this]
  · simp

end Final

end SciLeanReborn.Spec.LinearAlgebra.QR
