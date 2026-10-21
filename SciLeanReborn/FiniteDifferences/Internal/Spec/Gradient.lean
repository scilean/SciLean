module

public import SciLeanReborn.FiniteDifferences.Internal.Impl.Gradient
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Derivatives
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Derivatives
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU
public import SciLeanReborn.LinearAlgebra.Internal.Spec.QR

/-!
# Spec: the entries of `gradient`, `jacobian` and `hessian` at `ℝ`

What `Impl.FinDiff.Derivatives.gradient`, `jacobian` and `hessian` compute at `ℝ`, entry by entry.
The statements of `DerivativesSpec.lean` are the last section here, with `unitVec` and
`alongCoord` unfolded (`ev i` is `unitVec i`): the base proofs are one-line delegations.

* `getElem_reindex_fin`, `getElem_reindex_flat`: reading the reindexed flat vector and matrix.
* `set_eq_add_smul`, `set_self_getElem`, `set_set_same`, `set_comm`, `set_set_eq`: the working
  copy with a coordinate set is `x + (t - xᵢ) eᵢ`; writes to the same coordinate overwrite,
  writes to different coordinates commute, so the copy is restored after the calls.
* `coordSum_spec`, `gradient_entry`: entry `i` of the gradient is the stencil sum over the points
  `x` with the coordinate `i` set to `xᵢ + oₗ h`, divided by `h ^ m`.
* `addScaled_get`, `coordColumn_spec`, `storeColumn_get`, `jacobian_entry`: the same for the
  columns of the Jacobian.
* `diagValue_spec`, `mixedValue_spec`, `hessianRow_spec`, `hessian_entry`: the diagonal is `hessD`
  and the pair `i < j` is `hessM` once, written to `[i, j]` and `[j, i]`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff.Derivatives

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff.Derivatives

variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- Reading the `I`-indexed copy of a `Fin nI`-indexed vector. -/
theorem getElem_reindex_fin (y : ℝ^[nI]) (i : I) :
    (y.reindex (J := I))[i] = y.get (toFin i) := by
  simp [Tensor.reindex, Tensor.get, Tensor.getElem_eq_get]
  congr 1

/-- The coordinate vector. -/
noncomputable def ev [DecidableEq I] (i : I) : ℝ^[I] :=
  Tensor.ofFn fun j : I => if j = i then (1 : ℝ) else 0

/-- Setting coordinate `i` of `x` to `t` is `x + (t - xᵢ) eᵢ`. -/
theorem set_eq_add_smul [DecidableEq I] (x : ℝ^[I]) (i : I) (t : ℝ) :
    x.set i t = x + (t - x[i]) • ev i := by
  apply Tensor.ext
  intro j
  rw [Tensor.getElem_add, Tensor.getElem_smul]
  by_cases hj : j = i
  · subst hj
    have := Tensor.getElem_set_eq x j t trivial
    simp only [Tensor.setElem_eq_set] at this
    rw [this]
    simp [ev, Tensor.getElem_ofFn]
  · have := Tensor.getElem_set_ne x i j t trivial trivial (Ne.symm hj)
    simp only [Tensor.setElem_eq_set] at this
    rw [this]
    simp [ev, Tensor.getElem_ofFn, hj]

open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_inv forAllIn'_rco_result forAllIn'_rco_mprod)
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (forAllIn'_rco_result₃ get_set_self get_set_of_ne)

/-- Writing the entry that is already there changes nothing. -/
theorem set_self_getElem (y : ℝ^[I]) (i : I) : y.set i y[i] = y := by
  apply Tensor.ext
  intro j
  by_cases hj : j = i
  · subst hj
    have := Tensor.getElem_set_eq y j y[j] trivial
    simpa only [Tensor.setElem_eq_set] using this
  · have := Tensor.getElem_set_ne y i j y[i] trivial trivial (Ne.symm hj)
    simpa only [Tensor.setElem_eq_set] using this

/-- The second write to the same coordinate wins. -/
theorem set_set_same (y : ℝ^[I]) (i : I) (a b : ℝ) : (y.set i a).set i b = y.set i b := by
  apply Tensor.ext
  intro j
  by_cases hj : j = i
  · subst hj
    have h1 := Tensor.getElem_set_eq (y.set j a) j b trivial
    have h2 := Tensor.getElem_set_eq y j b trivial
    simp only [Tensor.setElem_eq_set] at h1 h2
    rw [h1, h2]
  · have h1 := Tensor.getElem_set_ne (y.set i a) i j b trivial trivial (Ne.symm hj)
    have h2 := Tensor.getElem_set_ne y i j b trivial trivial (Ne.symm hj)
    have h3 := Tensor.getElem_set_ne y i j a trivial trivial (Ne.symm hj)
    simp only [Tensor.setElem_eq_set] at h1 h2 h3
    rw [h1, h2, h3]

/-- Writes to different coordinates commute. -/
theorem set_comm (y : ℝ^[I]) {i j : I} (hij : i ≠ j) (a b : ℝ) :
    (y.set i a).set j b = (y.set j b).set i a := by
  apply Tensor.ext
  intro m
  have e1 := Tensor.getElem_set_eq y i a trivial
  have e2 := Tensor.getElem_set_eq y j b trivial
  have n1 := fun m' (h : i ≠ m') => Tensor.getElem_set_ne y i m' a trivial trivial h
  have n2 := fun m' (h : j ≠ m') => Tensor.getElem_set_ne y j m' b trivial trivial h
  simp only [Tensor.setElem_eq_set] at e1 e2 n1 n2
  by_cases hmj : m = j
  · subst hmj
    have h1 := Tensor.getElem_set_eq (y.set i a) m b trivial
    have h2 := Tensor.getElem_set_ne (y.set m b) i m a trivial trivial hij
    simp only [Tensor.setElem_eq_set] at h1 h2
    rw [h1, h2, e2]
  · by_cases hmi : m = i
    · subst hmi
      have h1 := Tensor.getElem_set_ne (y.set m a) j m b trivial trivial (Ne.symm hij)
      have h2 := Tensor.getElem_set_eq (y.set j b) m a trivial
      simp only [Tensor.setElem_eq_set] at h1 h2
      rw [h1, h2, e1]
    · have h1 := Tensor.getElem_set_ne (y.set i a) j m b trivial trivial (Ne.symm hmj)
      have h2 := Tensor.getElem_set_ne (y.set j b) i m a trivial trivial (Ne.symm hmi)
      simp only [Tensor.setElem_eq_set] at h1 h2
      rw [h1, h2, n1 m (Ne.symm hmi), n2 m (Ne.symm hmj)]

/-- The weighted sum of a coordinate (`coordSum`): the working copy is restored and the sum is
the sum over the offsets of the points `xw` with the coordinate `ii` set to `xi + oₗ h`.
Proof: routine (`forAllIn'_rco_result` on the pair `(xw, acc)`; a write of `xi = xw[ii]`
restores the copy). -/
theorem coordSum_spec {k : ℕ} (f : ℝ^[I] → ℝ) (s : Stencil ℝ k) (fx : ℝ) (ii : I)
    (xi h : ℝ) (xw : ℝ^[I]) (hxi : xw[ii] = xi)
    (hfx : ∀ l (hl : l < k), s.offsets[l] = 0 → fx = f xw) :
    coordSum f s fx ii xi h xw =
      (xw, ∑ l : Fin k, s.weights.get l * f (xw.set ii (xi + (s.offsets[l] : ℝ) * h))) := by
  unfold coordSum
  simp only [Id.run, bind, pure]
  rw [forAllIn'_rco_mprod]
  have hrest : ∀ t : ℝ, (xw.set ii t).set ii xi = xw := by
    intro t
    rw [set_set_same, ← hxi, set_self_getElem]
  refine forAllIn'_rco_result (Q := fun st : MProd (ℝ^[I]) ℝ => (st.fst, st.snd) =
      (xw, ∑ l : Fin k, s.weights.get l * f (xw.set ii (xi + (s.offsets[l] : ℝ) * h)))) 0 k
    (Nat.zero_le _) _ _
    (fun m st => st.fst = xw ∧ st.snd = ∑ l ∈ Finset.range m,
      if hl : l < k then s.weights.get ⟨l, hl⟩ * f (xw.set ii (xi + (s.offsets[l] : ℝ) * h))
      else 0) ⟨rfl, by simp⟩ ?_ ?_
  · intro m hm st ⟨hf, hs⟩
    have hm' : m < k := (Std.Rco.mem_iff.mp hm).2
    have hsum : ∑ l ∈ Finset.range (m + 1),
        (if hl : l < k then s.weights.get ⟨l, hl⟩ * f (xw.set ii (xi + (s.offsets[l] : ℝ) * h))
          else 0) =
        st.snd + s.weights.get ⟨m, hm'⟩ * f (xw.set ii (xi + (s.offsets[m] : ℝ) * h)) := by
      rw [Finset.sum_range_succ, ← hs]
      simp only [hm', ↓reduceDIte]
    by_cases ho : s.offsets[m] = 0
    · have hne : (s.offsets[m] != 0) = false := by simp [ho]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hf, ?_⟩
      rw [hsum, ho, hfx m hm' ho]
      have : xw.set ii (xi + ((0 : ℤ) : ℝ) * h) = xw := by
        rw [← hxi]; simp [set_self_getElem]
      rw [this]
    · have hne : (s.offsets[m] != 0) = true := by simpa using ho
      simp only [hne, ↓reduceIte]
      refine ⟨by rw [hf, hrest], ?_⟩
      rw [hsum, hf, hs]
  · intro st ⟨hf, hs⟩
    rw [hf, hs, Finset.sum_range]
    simp only [Fin.is_lt, dite_true]
    rfl

/-- The flat entry `i` of the gradient at `ℝ`. -/
theorem gradient_entry {k : ℕ} (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (i : I) :
    (Impl.FinDiff.Derivatives.gradient f x s step)[i] =
      (∑ l : Fin k, s.weights.get l *
          f (x.set i (x[i] + (s.offsets[l] : ℝ) * coordStep s step x[i]))) /
        coordStep s step x[i] ^ s.derivative := by
  unfold Impl.FinDiff.Derivatives.gradient
  simp only [Id.run, bind, pure]
  rw [getElem_reindex_fin, forAllIn'_rco_mprod]
  have hfx : ∀ l (hl : l < k), s.offsets[l] = 0 →
      (if s.offsets.toArray.contains 0 = true then f x else 0) = f x := by
    intro l hl h0
    have hc : s.offsets.toArray.contains 0 = true := by
      simp only [Array.contains_iff_mem, ← h0]
      exact Array.getElem_mem _
    simp only [hc, ↓reduceIte]
  generalize (if s.offsets.toArray.contains 0 = true then f x else 0) = fx at hfx ⊢
  refine forAllIn'_rco_result (Q := fun st : MProd (ℝ^[I]) (ℝ^[nI]) =>
      st.snd.get (toFin i) =
        (∑ l : Fin k, s.weights.get l *
          f (x.set i (x[i] + (s.offsets[l] : ℝ) * coordStep s step x[i]))) /
        coordStep s step x[i] ^ s.derivative) 0 nI (Nat.zero_le _) _ _
    (fun m st => st.fst = x ∧ ∀ i' (hi' : i' < nI), i' < m →
      st.snd.get ⟨i', hi'⟩ =
        (∑ l : Fin k, s.weights.get l *
          f (x.set (fromFin ⟨i', hi'⟩) (x[(fromFin ⟨i', hi'⟩ : I)] + (s.offsets[l] : ℝ) *
            coordStep s step x[(fromFin ⟨i', hi'⟩ : I)]))) /
        coordStep s step x[(fromFin ⟨i', hi'⟩ : I)] ^ s.derivative)
    ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro m hm st ⟨hf, hst⟩
    have hm' : m < nI := (Std.Rco.mem_iff.mp hm).2
    have hcs := coordSum_spec f s fx (fromFin ⟨m, hm'⟩) (x.get (fromFin ⟨m, hm'⟩))
      (coordStep s step (x.get (fromFin ⟨m, hm'⟩))) st.fst
      (by rw [hf]; rfl) (fun l hl h0 => by rw [hf]; exact hfx l hl h0)
    simp only [hcs]
    refine ⟨hf, fun i' hi' hlt => ?_⟩
    by_cases he : i' = m
    · subst he
      rw [get_set_self]
      simp only [hf]
      rfl
    · rw [get_set_of_ne _ _ (fun e => he (congrArg Fin.val e).symm)]
      exact hst i' hi' (by omega)
  · intro st ⟨hf, hst⟩
    have := hst (toFin i).1 (toFin i).2 (toFin i).2
    simpa only [Fin.eta, IndexType.fromFin_toFin] using this

/-- Reading the `J × I`-indexed copy of a flat `nJ × nI` matrix. -/
theorem getElem_reindex_flat (a : ℝ^[nJ * nI]) (j : J) (i : I) :
    (a.reindex (J := J × I))[(j, i)] =
      a.get (flatIdx2 nJ nI (toFin j).1 (toFin i).1 (toFin j).2 (toFin i).2) := by
  simp [Tensor.reindex, Tensor.get, Tensor.getElem_eq_get]
  congr 1
  simp [Tensor.offset, flatIdx2, toFin]
  ring

/-- `addScaled` adds `w * v[j]` to the entry `j`.
Proof: routine (`forAllIn'_rco_result`). -/
theorem addScaled_get (acc : ℝ^[nJ]) (w : ℝ) (v : ℝ^[J]) (j : ℕ) (hj : j < nJ) :
    (addScaled acc w v).get ⟨j, hj⟩ = acc.get ⟨j, hj⟩ + w * v.get (fromFin ⟨j, hj⟩) := by
  unfold addScaled
  simp only [Id.run, bind, pure]
  refine forAllIn'_rco_result (Q := fun st : ℝ^[nJ] => st.get ⟨j, hj⟩ =
      acc.get ⟨j, hj⟩ + w * v.get (fromFin ⟨j, hj⟩)) 0 nJ (Nat.zero_le _) _ _
    (fun m st => ∀ j' (hj' : j' < nJ), st.get ⟨j', hj'⟩ =
      acc.get ⟨j', hj'⟩ + if j' < m then w * v.get (fromFin ⟨j', hj'⟩) else 0)
    (fun j' hj' => by simp) ?_ ?_
  · intro m hm st hst j' hj'
    have hm' : m < nJ := (Std.Rco.mem_iff.mp hm).2
    by_cases he : j' = m
    · subst he
      rw [get_set_self, hst j' hm']
      simp
    · rw [get_set_of_ne _ _ (fun e => he (congrArg Fin.val e).symm), hst j' hj']
      have : (j' < m + 1) ↔ (j' < m) := by omega
      simp only [this]
  · intro st hst
    rw [hst j hj]
    simp [hj]

/-- `if c then a else b = a` for `c`. -/
theorem ite_of_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- `if c then a else b = b` for `¬ c`. -/
theorem ite_of_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- The zero vector has zero entries. -/
theorem get_zero_fin (j : Fin nJ) : (0 : ℝ^[nJ]).get j = 0 := by
  simpa only [Tensor.getElem_eq_get] using Tensor.getElem_zero (X := ℝ) (I := Fin nJ) j

/-- Distinct matrix entries have distinct flat indices.
Proof: routine (`Nat.mul_add_div`). -/
theorem flatIdx2_inj {j i j' i' : ℕ} (hj : j < nJ) (hi : i < nI) (hj' : j' < nJ) (hi' : i' < nI)
    (h : flatIdx2 nJ nI j i hj hi = flatIdx2 nJ nI j' i' hj' hi') : j = j' ∧ i = i' := by
  have h' : j * nI + i = j' * nI + i' := congrArg Fin.val h
  have e1 : (j * nI + i) / nI = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; simp
  have e2 : (j' * nI + i') / nI = j' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi']; simp
  have hjj : j = j' := by rw [← e1, ← e2, h']
  subst hjj
  exact ⟨rfl, by omega⟩

/-- `storeColumn` writes `col[j] / hm` to the column `i` and leaves the other entries.
Proof: routine (`forAllIn'_rco_result`, `flatIdx2_inj`). -/
theorem storeColumn_get (a : ℝ^[nJ * nI]) (i : ℕ) (hi : i < nI) (col : ℝ^[nJ]) (hm : ℝ)
    (j : ℕ) (hj : j < nJ) (i' : ℕ) (hi' : i' < nI) :
    (storeColumn a i hi col hm).get (flatIdx2 nJ nI j i' hj hi') =
      if i' = i then col.get ⟨j, hj⟩ / hm else a.get (flatIdx2 nJ nI j i' hj hi') := by
  unfold storeColumn
  simp only [Id.run, bind, pure]
  refine forAllIn'_rco_result (Q := fun st : ℝ^[nJ * nI] => st.get (flatIdx2 nJ nI j i' hj hi') =
      if i' = i then col.get ⟨j, hj⟩ / hm else a.get (flatIdx2 nJ nI j i' hj hi')) 0 nJ
    (Nat.zero_le _) _ _
    (fun m st => ∀ j' (hj' : j' < nJ), st.get (flatIdx2 nJ nI j' i' hj' hi') =
      if i' = i ∧ j' < m then col.get ⟨j', hj'⟩ / hm else a.get (flatIdx2 nJ nI j' i' hj' hi'))
    (fun j' hj' => by simp) ?_ ?_
  · intro m hm' st hst j' hj'
    have hm'' : m < nJ := (Std.Rco.mem_iff.mp hm').2
    by_cases he : i' = i ∧ j' = m
    · obtain ⟨rfl, rfl⟩ := he
      rw [get_set_self]
      simp
    · rw [get_set_of_ne _ _ (fun e => he (by
        have := flatIdx2_inj hm'' hi hj' hi' e
        exact ⟨this.2.symm, this.1.symm⟩)), hst j' hj']
      by_cases h1 : i' = i
      · have : (j' < m + 1) ↔ (j' < m) := by
          constructor
          · intro h; exact lt_of_le_of_ne (by omega) (fun e => he ⟨h1, e⟩)
          · intro h; omega
        simp only [h1, true_and, this]
      · simp [h1]
  · intro st hst
    rw [hst j hj]
    by_cases h1 : i' = i <;> simp [h1, hj]

/-- The column of the coordinate `ii`: the working copy is restored and the entry `j` is the sum
over the offsets of `wₗ (f pointₗ)[j]`.
Proof: routine (`forAllIn'_rco_result` on the pair `(xw, acc)`, `addScaled_get`). -/
theorem coordColumn_spec {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (s : Stencil ℝ k) (fx : ℝ^[J]) (ii : I)
    (xi h : ℝ) (xw : ℝ^[I]) (hxi : xw[ii] = xi)
    (hfx : ∀ l (hl : l < k), s.offsets[l] = 0 → fx = f xw) :
    (coordColumn f s fx ii xi h xw (nJ := nJ)).1 = xw ∧
      ∀ j (hj : j < nJ), (coordColumn f s fx ii xi h xw (nJ := nJ)).2.get ⟨j, hj⟩ =
        ∑ l : Fin k, s.weights.get l *
          (f (xw.set ii (xi + (s.offsets[l] : ℝ) * h))).get (fromFin ⟨j, hj⟩) := by
  unfold coordColumn
  simp only [Id.run, bind, pure]
  rw [forAllIn'_rco_mprod]
  have hrest : ∀ t : ℝ, (xw.set ii t).set ii xi = xw := by
    intro t
    rw [set_set_same, ← hxi, set_self_getElem]
  refine forAllIn'_rco_result (Q := fun st : MProd (ℝ^[I]) (ℝ^[nJ]) => st.fst = xw ∧
      ∀ j (hj : j < nJ), st.snd.get ⟨j, hj⟩ =
        ∑ l : Fin k, s.weights.get l *
          (f (xw.set ii (xi + (s.offsets[l] : ℝ) * h))).get (fromFin ⟨j, hj⟩)) 0 k
    (Nat.zero_le _) _ _
    (fun m st => st.fst = xw ∧ ∀ j (hj : j < nJ), st.snd.get ⟨j, hj⟩ =
      ∑ l ∈ Finset.range m, if hl : l < k then s.weights.get ⟨l, hl⟩ *
        (f (xw.set ii (xi + (s.offsets[l] : ℝ) * h))).get (fromFin ⟨j, hj⟩) else 0)
    ⟨rfl, fun j hj => by simp [get_zero_fin]⟩ ?_ ?_
  · intro m hm st ⟨hf, hs⟩
    have hm' : m < k := (Std.Rco.mem_iff.mp hm).2
    by_cases ho : s.offsets[m] = 0
    · have hne : (s.offsets[m] != 0) = false := by simp [ho]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hf, fun j hj => ?_⟩
      rw [addScaled_get, hs j hj, Finset.sum_range_succ]
      simp only [hm', ↓reduceDIte]
      rw [ho, hfx m hm' ho]
      have : xw.set ii (xi + ((0 : ℤ) : ℝ) * h) = xw := by
        rw [← hxi]; simp [set_self_getElem]
      rw [this]
    · have hne : (s.offsets[m] != 0) = true := by simpa using ho
      simp only [hne, ↓reduceIte]
      refine ⟨by rw [hf, hrest], fun j hj => ?_⟩
      rw [addScaled_get, hs j hj, Finset.sum_range_succ, hf]
      simp only [hm', ↓reduceDIte]
  · intro st ⟨hf, hs⟩
    refine ⟨hf, fun j hj => ?_⟩
    rw [hs j hj, Finset.sum_range]
    simp only [Fin.is_lt, dite_true]
    rfl

/-- The entry `[j, i]` of the Jacobian at `ℝ`: the stencil sum of the component `j` along the
coordinate `i`, divided by `h ^ m`. -/
noncomputable def jacEntry {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (j : J) (i : I) : ℝ :=
  (∑ l : Fin k, s.weights.get l *
      (f (x.set i (x[i] + (s.offsets[l] : ℝ) * coordStep s step x[i]))).get j) /
    coordStep s step x[i] ^ s.derivative

/-- The entry `[j, i]` of the Jacobian at `ℝ`.
Proof: routine (`forAllIn'_rco_result` over the columns; `coordColumn_spec`, `storeColumn_get`). -/
theorem jacobian_entry {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (j : J) (i : I) :
    (Impl.FinDiff.Derivatives.jacobian f x s step)[(j, i)] = jacEntry f x s step j i := by
  unfold Impl.FinDiff.Derivatives.jacobian
  simp only [Id.run, bind, pure]
  rw [getElem_reindex_flat, forAllIn'_rco_mprod]
  have hfx : ∀ l (hl : l < k), s.offsets[l] = 0 →
      (if s.offsets.toArray.contains 0 = true then f x else 0) = f x := by
    intro l hl h0
    have hc : s.offsets.toArray.contains 0 = true := by
      simp only [Array.contains_iff_mem, ← h0]
      exact Array.getElem_mem _
    simp only [hc, ↓reduceIte]
  generalize (if s.offsets.toArray.contains 0 = true then f x else 0) = fx at hfx ⊢
  refine forAllIn'_rco_result (Q := fun st : MProd (ℝ^[I]) (ℝ^[nJ * nI]) =>
      st.snd.get (flatIdx2 nJ nI (toFin j).1 (toFin i).1 (toFin j).2 (toFin i).2) =
        jacEntry f x s step j i) 0 nI (Nat.zero_le _) _ _
    (fun m st => st.fst = x ∧ ∀ j' (hj' : j' < nJ) i' (hi' : i' < nI), i' < m →
      st.snd.get (flatIdx2 nJ nI j' i' hj' hi') =
        jacEntry f x s step (fromFin ⟨j', hj'⟩) (fromFin ⟨i', hi'⟩))
    ⟨rfl, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro m hm st ⟨hf, hst⟩
    have hm' : m < nI := (Std.Rco.mem_iff.mp hm).2
    obtain ⟨hc1, hc2⟩ := coordColumn_spec (nJ := nJ) f s fx (fromFin ⟨m, hm'⟩)
      (x.get (fromFin ⟨m, hm'⟩)) (coordStep s step (x.get (fromFin ⟨m, hm'⟩))) st.fst
      (by rw [hf]; rfl) (fun l hl h0 => by rw [hf]; exact hfx l hl h0)
    simp only [hc1]
    refine ⟨hf, fun j' hj' i' hi' hlt => ?_⟩
    rw [storeColumn_get, hc2 j' hj']
    by_cases he : i' = m
    · subst he
      simp only [↓reduceIte, hf]
      unfold jacEntry
      rfl
    · simp only [he, ↓reduceIte]
      exact hst j' hj' i' hi' (by omega)
  · intro st ⟨hf, hst⟩
    have := hst (toFin j).1 (toFin j).2 (toFin i).1 (toFin i).2 (toFin i).2
    simpa only [Fin.eta, IndexType.fromFin_toFin] using this

/-! ### The Hessian -/

/-- The diagonal entry `i` of the Hessian at `ℝ`. -/
noncomputable def hessD (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (step : Option ℝ) (i : I) : ℝ :=
  (f (x.set i (x[i] + hessianStep step x[i])) - 2 * f x +
      f (x.set i (x[i] - hessianStep step x[i]))) / hessianStep step x[i] ^ 2

/-- The mixed entry `(i, j)`, `i ≠ j`, of the Hessian at `ℝ` (computed once for the pair). -/
noncomputable def hessM (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (step : Option ℝ) (i j : I) : ℝ :=
  (f ((x.set i (x[i] + hessianStep step x[i])).set j (x[j] + hessianStep step x[j])) -
      f ((x.set i (x[i] + hessianStep step x[i])).set j (x[j] - hessianStep step x[j])) -
      f ((x.set i (x[i] - hessianStep step x[i])).set j (x[j] + hessianStep step x[j])) +
      f ((x.set i (x[i] - hessianStep step x[i])).set j (x[j] - hessianStep step x[j]))) /
    (4 * hessianStep step x[i] * hessianStep step x[j])

/-- The restoring write: `xw.set ii xw[ii] = xw`. -/
theorem set_restore (xw : ℝ^[I]) (ii : I) (xi : ℝ) (hxi : xw[ii] = xi) : xw.set ii xi = xw := by
  rw [← hxi]
  exact set_self_getElem xw ii

/-- `diagValue` at `ℝ`.
Proof: routine (`set_set_same`, `set_restore`). -/
theorem diagValue_spec (f : ℝ^[I] → ℝ) (fx : ℝ) (ii : I) (xi hi : ℝ) (xw : ℝ^[I])
    (hxi : xw[ii] = xi) :
    diagValue f fx ii xi hi xw =
      (xw, (f (xw.set ii (xi + hi)) - 2 * fx + f (xw.set ii (xi - hi))) / hi ^ 2) := by
  simp only [diagValue, set_set_same, set_restore xw ii xi hxi]

/-- `mixedValue` at `ℝ` for two different coordinates.
Proof: routine (`set_set_same`, `set_comm`, `set_restore`). -/
theorem mixedValue_spec (f : ℝ^[I] → ℝ) {ii jj : I} (hij : ii ≠ jj) (xi xj hi hj : ℝ)
    (xw : ℝ^[I]) (hxi : xw[ii] = xi) (hxj : xw[jj] = xj) :
    mixedValue f ii jj xi xj hi hj xw =
      (xw, (f ((xw.set ii (xi + hi)).set jj (xj + hj)) -
          f ((xw.set ii (xi + hi)).set jj (xj - hj)) -
          f ((xw.set ii (xi - hi)).set jj (xj + hj)) +
          f ((xw.set ii (xi - hi)).set jj (xj - hj))) / (4 * hi * hj)) := by
  have e2 : ∀ (y : ℝ^[I]) (a a' b : ℝ),
      ((y.set ii a).set jj b).set ii a' = (y.set ii a').set jj b := by
    intro y a a' b
    rw [set_comm _ hij.symm, set_set_same]
  have hr1 := set_restore xw ii xi hxi
  have hr2 := set_restore xw jj xj hxj
  simp only [mixedValue, set_set_same, e2, hr1, hr2]

/-- The point with two coordinates set, as `x + p eᵢ + q eⱼ`.
Proof: routine (`set_eq_add_smul` twice). -/
theorem set_set_eq [DecidableEq I] (x : ℝ^[I]) {i j : I} (hij : i ≠ j) (p q : ℝ) :
    (x.set i (x[i] + p)).set j (x[j] + q) = x + p • ev i + q • ev j := by
  rw [set_eq_add_smul, set_eq_add_smul]
  have h1 : (x + (x[i] + p - x[i]) • ev i)[j] = x[j] := by
    rw [Tensor.getElem_add, Tensor.getElem_smul]
    simp [ev, Tensor.getElem_ofFn, hij.symm]
  rw [h1]
  have : x[j] + q - x[j] = q := by ring
  rw [this]
  have : x[i] + p - x[i] = p := by ring
  rw [this]

/-- The row of off-diagonal entries (`hessianRow`) at `ℝ`: the entries `[i, j]` and `[j, i]`,
`j > i`, are `hessM`, the others are those of `a`.
Proof: routine (`forAllIn'_rco_result`, `mixedValue_spec`, `flatIdx2_inj`). -/
theorem hessianRow_spec (f : ℝ^[I] → ℝ) (step : Option ℝ) (x : ℝ^[I]) (i : ℕ) (hi : i < nI)
    (a : ℝ^[nI * nI]) :
    (hessianRow f step x i hi (fromFin ⟨i, hi⟩) ((x.get (fromFin ⟨i, hi⟩ : I)))
        (hessianStep step (x.get (fromFin ⟨i, hi⟩ : I))) x a).1 = x ∧
    ∀ a' b' (ha : a' < nI) (hb : b' < nI),
      (hessianRow f step x i hi (fromFin ⟨i, hi⟩) ((x.get (fromFin ⟨i, hi⟩ : I)))
        (hessianStep step (x.get (fromFin ⟨i, hi⟩ : I))) x a).2.get (flatIdx2 nI nI a' b' ha hb) =
      if a' = i ∧ i < b' then hessM f x step (fromFin ⟨i, hi⟩) (fromFin ⟨b', hb⟩)
      else if b' = i ∧ i < a' then hessM f x step (fromFin ⟨i, hi⟩) (fromFin ⟨a', ha⟩)
      else a.get (flatIdx2 nI nI a' b' ha hb) := by
  unfold hessianRow
  simp only [Id.run, bind, pure]
  rw [forAllIn'_rco_mprod]
  refine forAllIn'_rco_result (Q := fun st : MProd (ℝ^[I]) (ℝ^[nI * nI]) => st.fst = x ∧
      ∀ a' b' (ha : a' < nI) (hb : b' < nI), st.snd.get (flatIdx2 nI nI a' b' ha hb) =
      if a' = i ∧ i < b' then hessM f x step (fromFin ⟨i, hi⟩) (fromFin ⟨b', hb⟩)
      else if b' = i ∧ i < a' then hessM f x step (fromFin ⟨i, hi⟩) (fromFin ⟨a', ha⟩)
      else a.get (flatIdx2 nI nI a' b' ha hb)) (i + 1) nI (by omega) _ _
    (fun m st => st.fst = x ∧ ∀ a' b' (ha : a' < nI) (hb : b' < nI),
      st.snd.get (flatIdx2 nI nI a' b' ha hb) =
      if a' = i ∧ i < b' ∧ b' < m then hessM f x step (fromFin ⟨i, hi⟩) (fromFin ⟨b', hb⟩)
      else if b' = i ∧ i < a' ∧ a' < m then
        hessM f x step (fromFin ⟨i, hi⟩) (fromFin ⟨a', ha⟩)
      else a.get (flatIdx2 nI nI a' b' ha hb))
    ⟨rfl, fun a' b' ha hb => by
      have h1 : ¬ (a' = i ∧ i < b' ∧ b' < i + 1) := fun h => by omega
      have h2 : ¬ (b' = i ∧ i < a' ∧ a' < i + 1) := fun h => by omega
      simp only [h1, h2, ↓reduceIte]⟩ ?_ ?_
  · intro m hm st ⟨hf, hst⟩
    have hm1 : i + 1 ≤ m ∧ m < nI := Std.Rco.mem_iff.mp hm
    have hne : (fromFin ⟨i, hi⟩ : I) ≠ fromFin ⟨m, hm1.2⟩ := by
      intro e
      have := congrArg toFin e
      simp only [IndexType.toFin_fromFin, Fin.mk.injEq] at this
      omega
    have hms : mixedValue f (fromFin ⟨i, hi⟩) (fromFin ⟨m, hm1.2⟩) (x.get (fromFin ⟨i, hi⟩ : I))
        (x.get (fromFin ⟨m, hm1.2⟩)) (hessianStep step (x.get (fromFin ⟨i, hi⟩ : I)))
        (hessianStep step (x.get (fromFin ⟨m, hm1.2⟩))) x =
        (x, hessM f x step (fromFin ⟨i, hi⟩) (fromFin ⟨m, hm1.2⟩)) := by
      rw [mixedValue_spec f hne (x.get (fromFin ⟨i, hi⟩ : I)) (x.get (fromFin ⟨m, hm1.2⟩))
        (hessianStep step (x.get (fromFin ⟨i, hi⟩ : I)))
        (hessianStep step (x.get (fromFin ⟨m, hm1.2⟩))) x rfl rfl]
      rfl
    simp only [hf, hms]
    refine ⟨trivial, fun a' b' ha hb => ?_⟩
    have him : i ≠ m := by omega
    by_cases h1 : a' = m ∧ b' = i
    · have hflat : flatIdx2 nI nI a' b' ha hb = flatIdx2 nI nI m i hm1.2 hi :=
        Fin.ext (by simp [flatIdx2, h1.1, h1.2])
      have hfin : (⟨a', ha⟩ : Fin nI) = ⟨m, hm1.2⟩ := Fin.ext h1.1
      rw [hflat, get_set_self]
      have c1 : ¬ (a' = i ∧ i < b' ∧ b' < m + 1) := fun h => by omega
      have c2 : (b' = i ∧ i < a' ∧ a' < m + 1) := ⟨h1.2, by omega, by omega⟩
      rw [ite_of_neg' c1, ite_of_pos' c2, hfin]
    · by_cases h2 : a' = i ∧ b' = m
      · have hflat : flatIdx2 nI nI a' b' ha hb = flatIdx2 nI nI i m hi hm1.2 :=
          Fin.ext (by simp [flatIdx2, h2.1, h2.2])
        have hfin : (⟨b', hb⟩ : Fin nI) = ⟨m, hm1.2⟩ := Fin.ext h2.2
        rw [hflat, get_set_of_ne _ _ (fun e => by
          have := flatIdx2_inj hm1.2 hi hi hm1.2 e
          omega), get_set_self]
        have c1 : (a' = i ∧ i < b' ∧ b' < m + 1) := ⟨h2.1, by omega, by omega⟩
        rw [ite_of_pos' c1, hfin]
      · rw [get_set_of_ne _ _ (fun e => h1 (by
          have := flatIdx2_inj hm1.2 hi ha hb e
          exact ⟨this.1.symm, this.2.symm⟩)),
          get_set_of_ne _ _ (fun e => h2 (by
          have := flatIdx2_inj hi hm1.2 ha hb e
          exact ⟨this.1.symm, this.2.symm⟩)), hst a' b' ha hb]
        have c1 : (a' = i ∧ i < b' ∧ b' < m + 1) ↔ (a' = i ∧ i < b' ∧ b' < m) := by
          constructor
          · rintro ⟨h, h', h''⟩
            exact ⟨h, h', by
              by_contra hc
              exact h2 ⟨h, by omega⟩⟩
          · rintro ⟨h, h', h''⟩
            exact ⟨h, h', by omega⟩
        have c2 : (b' = i ∧ i < a' ∧ a' < m + 1) ↔ (b' = i ∧ i < a' ∧ a' < m) := by
          constructor
          · rintro ⟨h, h', h''⟩
            exact ⟨h, h', by
              by_contra hc
              exact h1 ⟨by omega, h⟩⟩
          · rintro ⟨h, h', h''⟩
            exact ⟨h, h', by omega⟩
        simp only [c1, c2]
  · intro st ⟨hf, hst⟩
    refine ⟨hf, fun a' b' ha hb => ?_⟩
    rw [hst a' b' ha hb]
    by_cases h1 : a' = i ∧ i < b' <;> by_cases h2 : b' = i ∧ i < a' <;> simp_all

/-- The entry `(a, b)` of the Hessian at `ℝ`, by position. -/
noncomputable def hessAt (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (step : Option ℝ) (a b : ℕ) (ha : a < nI)
    (hb : b < nI) : ℝ :=
  if a = b then hessD f x step (fromFin ⟨a, ha⟩)
  else if a < b then hessM f x step (fromFin ⟨a, ha⟩) (fromFin ⟨b, hb⟩)
  else hessM f x step (fromFin ⟨b, hb⟩) (fromFin ⟨a, ha⟩)

/-- The entries of the Hessian at `ℝ`: the diagonal is `hessD`, the pair `i < j` is `hessM` once
(position order), written to both `[i, j]` and `[j, i]`.
Proof: routine (`forAllIn'_rco_result` over the rows; `diagValue_spec`, `hessianRow_spec`). -/
theorem hessian_entry (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (step : Option ℝ) (i j : I) :
    (Impl.FinDiff.Derivatives.hessian f x step)[(i, j)] =
      hessAt f x step (toFin i).1 (toFin j).1 (toFin i).2 (toFin j).2 := by
  unfold Impl.FinDiff.Derivatives.hessian
  simp only [Id.run, bind, pure]
  rw [getElem_reindex_flat, forAllIn'_rco_mprod]
  refine forAllIn'_rco_result (Q := fun st : MProd (ℝ^[I]) (ℝ^[nI * nI]) =>
      st.snd.get (flatIdx2 nI nI (toFin i).1 (toFin j).1 (toFin i).2 (toFin j).2) =
        hessAt f x step (toFin i).1 (toFin j).1 (toFin i).2 (toFin j).2) 0 nI (Nat.zero_le _) _ _
    (fun m st => st.fst = x ∧ ∀ a' b' (ha : a' < nI) (hb : b' < nI), (a' < m ∨ b' < m) →
      st.snd.get (flatIdx2 nI nI a' b' ha hb) = hessAt f x step a' b' ha hb)
    ⟨rfl, fun a' b' ha hb h => by omega⟩ ?_ ?_
  · intro m hm st ⟨hf, hst⟩
    have hm' : m < nI := (Std.Rco.mem_iff.mp hm).2
    have hd : diagValue f (f x) (fromFin ⟨m, hm'⟩) (x.get (fromFin ⟨m, hm'⟩))
        (hessianStep step (x.get (fromFin ⟨m, hm'⟩))) st.fst =
        (x, hessD f x step (fromFin ⟨m, hm'⟩)) := by
      rw [diagValue_spec f (f x) _ _ _ st.fst (by rw [hf]; rfl), hf]
      rfl
    simp only [hd]
    obtain ⟨hr1, hr2⟩ := hessianRow_spec f step x m hm'
      (st.snd.set (flatIdx2 nI nI m m hm' hm') (hessD f x step (fromFin ⟨m, hm'⟩)))
    simp only [hr1]
    refine ⟨trivial, fun a' b' ha hb hlt => ?_⟩
    rw [hr2 a' b' ha hb]
    by_cases h1 : a' = m ∧ m < b'
    · rw [ite_of_pos' h1]
      have : hessAt f x step a' b' ha hb = hessM f x step (fromFin ⟨m, hm'⟩) (fromFin ⟨b', hb⟩) := by
        unfold hessAt
        have e : (⟨a', ha⟩ : Fin nI) = ⟨m, hm'⟩ := Fin.ext h1.1
        rw [ite_of_neg' (by omega), ite_of_pos' (by omega), e]
      rw [this]
    · by_cases h2 : b' = m ∧ m < a'
      · rw [ite_of_neg' h1, ite_of_pos' h2]
        have : hessAt f x step a' b' ha hb = hessM f x step (fromFin ⟨m, hm'⟩) (fromFin ⟨a', ha⟩) := by
          unfold hessAt
          have e : (⟨b', hb⟩ : Fin nI) = ⟨m, hm'⟩ := Fin.ext h2.1
          rw [ite_of_neg' (by omega), ite_of_neg' (by omega), e]
        rw [this]
      · rw [ite_of_neg' h1, ite_of_neg' h2]
        by_cases h3 : a' = m ∧ b' = m
        · obtain ⟨rfl, rfl⟩ := h3
          rw [get_set_self]
          unfold hessAt
          rw [ite_of_pos' rfl]
        · rw [get_set_of_ne _ _ (fun e => h3 (by
            have := flatIdx2_inj hm' hm' ha hb e
            exact ⟨this.1.symm, this.2.symm⟩))]
          exact hst a' b' ha hb (by omega)
  · intro st ⟨hf, hst⟩
    exact hst _ _ _ _ (Or.inl (toFin i).2)

/-! ### The statements of `DerivativesSpec.lean`, unfolded -/

/-- The gradient is the stencil applied along each coordinate (`gradient_eq_applyAt`, with
`alongCoord f x i = fun t => f (x + (t - xᵢ) eᵢ)`, `eᵢ = ev i`).
Proof: routine (`gradient_entry`, `Stencil.applyAt_eq`, `set_eq_add_smul`). -/
theorem gradient_eq_applyAt [DecidableEq I] {k : ℕ} (f : ℝ^[I] → ℝ) (x : ℝ^[I])
    (s : Stencil ℝ k) (h : ℝ) (_hh : h ≠ 0) (i : I) :
    (Impl.FinDiff.Derivatives.gradient f x s (some h))[i] =
      Impl.FinDiff.Stencil.applyAt s (fun t => f (x + (t - x[i]) • ev i)) x[i] h := by
  rw [gradient_entry, Stencil.applyAt_eq]
  simp only [coordStep, Option.getD_some, set_eq_add_smul, add_sub_cancel_left]

/-- The central gradient (`gradient_central2`).
Proof: routine (`gradient_eq_applyAt`, `Stencil.central2_applyAt`). -/
theorem gradient_central2 [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0)
    (i : I) :
    (Impl.FinDiff.Derivatives.gradient f x SciLeanReborn.FinDiff.Stencil.central2 (some h))[i] =
      (f (x + h • ev i) - f (x - h • ev i)) / (2 * h) := by
  have e : Impl.FinDiff.Stencil.applyAt (SciLeanReborn.FinDiff.Stencil.central2 : Stencil ℝ 2)
      (fun t => f (x + (t - x[i]) • ev i)) x[i] h =
      (f (x + (x[i] + h - x[i]) • ev i) - f (x + (x[i] - h - x[i]) • ev i)) / (2 * h) :=
    Stencil.central2_applyAt (fun t => f (x + (t - x[i]) • ev i)) x[i] h hh
  rw [gradient_eq_applyAt f x _ h hh i, e]
  have h1 : x[i] + h - x[i] = h := by ring
  have h2 : x[i] - h - x[i] = -h := by ring
  simp only [h1, h2, neg_smul, ← sub_eq_add_neg]

/-- Each Jacobian column is the stencil applied to `f` along the coordinate
(`jacobian_eq_applyAt`).
Proof: routine (`jacobian_entry`, `Stencil.applyAt_eq`, `set_eq_add_smul`). -/
theorem jacobian_eq_applyAt [DecidableEq I] {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I])
    (s : Stencil ℝ k) (h : ℝ) (_hh : h ≠ 0) (j : J) (i : I) :
    (Impl.FinDiff.Derivatives.jacobian f x s (some h))[(j, i)] =
      Impl.FinDiff.Stencil.applyAt s (fun t => (f (x + (t - x[i]) • ev i))[j]) x[i] h := by
  rw [jacobian_entry, Stencil.applyAt_eq]
  simp only [jacEntry, coordStep, Option.getD_some, set_eq_add_smul, add_sub_cancel_left]
  rfl

/-- The Jacobian of a scalar function is its gradient (`jacobian_eq_gradient`), for every step.
Proof: routine (`jacobian_entry`, `gradient_entry`: the same sum). -/
theorem jacobian_eq_gradient {k : ℕ} (g : ℝ^[I] → ℝ) (x : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (i : I) :
    (Impl.FinDiff.Derivatives.jacobian (fun y => (Tensor.ofFn fun _ : Unit => g y : ℝ^[Unit]))
      x s step)[((), i)] = (Impl.FinDiff.Derivatives.gradient g x s step)[i] := by
  rw [jacobian_entry, gradient_entry]
  simp only [jacEntry]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [← Tensor.getElem_eq_get, Tensor.getElem_ofFn]

/-- The Hessian diagonal (`hessian_diag`).
Proof: routine (`hessian_entry`, `Stencil.secondCentral2_applyAt`, `set_eq_add_smul`). -/
theorem hessian_diag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0) (i : I) :
    (Impl.FinDiff.Derivatives.hessian f x (some h))[(i, i)] =
      Impl.FinDiff.Stencil.applyAt (SciLeanReborn.FinDiff.Stencil.secondCentral2 : Stencil ℝ 3)
        (fun t => f (x + (t - x[i]) • ev i)) x[i] h := by
  rw [hessian_entry]
  unfold hessAt hessD
  rw [ite_of_pos' rfl]
  simp only [Fin.eta, IndexType.fromFin_toFin, hessianStep, Option.getD_some]
  rw [show Impl.FinDiff.Stencil.applyAt (SciLeanReborn.FinDiff.Stencil.secondCentral2 : Stencil ℝ 3)
      (fun t => f (x + (t - x[i]) • ev i)) x[i] h =
      (SciLeanReborn.FinDiff.Stencil.secondCentral2 : Stencil ℝ 3).applyAt
      (fun t => f (x + (t - x[i]) • ev i)) x[i] h from rfl,
    Stencil.secondCentral2_applyAt _ _ _ hh]
  simp only [set_eq_add_smul, add_sub_cancel_left, sub_self, zero_smul, add_zero]
  ring_nf

/-- The mixed point `x + p eᵢ + q eⱼ` of the Hessian at the positions of the two coordinates
(`ij`), whichever is first. -/
theorem hessM_eq [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) {i j : I} (hij : i ≠ j) :
    hessM f x (some h) i j =
      (f (x + h • ev i + h • ev j) - f (x + h • ev i - h • ev j) -
        f (x - h • ev i + h • ev j) + f (x - h • ev i - h • ev j)) / (4 * h * h) := by
  unfold hessM
  simp only [hessianStep, Option.getD_some]
  have key : ∀ p q : ℝ, (x.set i (x[i] + p)).set j (x[j] + q) = x + p • ev i + q • ev j :=
    fun p q => set_set_eq x hij p q
  simp only [sub_eq_add_neg, key, neg_smul]

/-- The off-diagonal entries of the Hessian (`hessian_offDiag`).
Proof: routine (`hessian_entry`, `hessM_eq`; for `j < i` the arguments of the four values are
exchanged, `add_right_comm`). -/
theorem hessian_offDiag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (_hh : h ≠ 0)
    (i j : I) (hij : i ≠ j) :
    (Impl.FinDiff.Derivatives.hessian f x (some h))[(i, j)] =
      (f (x + h • ev i + h • ev j) - f (x + h • ev i - h • ev j) -
        f (x - h • ev i + h • ev j) + f (x - h • ev i - h • ev j)) / (4 * h ^ 2) := by
  rw [hessian_entry]
  unfold hessAt
  have hne : (toFin i).1 ≠ (toFin j).1 := fun e => hij (by
    have := Fin.ext e
    exact (IndexType.equivFin).injective this)
  rw [ite_of_neg' hne]
  simp only [Fin.eta, IndexType.fromFin_toFin]
  by_cases hlt : (toFin i).1 < (toFin j).1
  · rw [ite_of_pos' hlt, hessM_eq f x h hij]
    ring_nf
  · rw [ite_of_neg' hlt, hessM_eq f x h hij.symm]
    have e1 : x + h • ev j + h • ev i = x + h • ev i + h • ev j := add_right_comm _ _ _
    have e2 : x + h • ev j - h • ev i = x - h • ev i + h • ev j := by abel
    have e3 : x - h • ev j + h • ev i = x + h • ev i - h • ev j := by abel
    have e4 : x - h • ev j - h • ev i = x - h • ev i - h • ev j := by abel
    rw [e1, e2, e3, e4]
    ring_nf

/-- The Hessian is symmetric for every step (`hessian_symm`).
Proof: routine (`hessian_entry`: the entry is read by position, `hessAt` is symmetric). -/
theorem hessian_symm (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (step : Option ℝ) (i j : I) :
    (Impl.FinDiff.Derivatives.hessian f x step)[(i, j)] =
      (Impl.FinDiff.Derivatives.hessian f x step)[(j, i)] := by
  rw [hessian_entry, hessian_entry]
  unfold hessAt
  by_cases h1 : (toFin i).1 = (toFin j).1
  · have : i = j := (IndexType.equivFin).injective (Fin.ext h1)
    subst this
    rfl
  · have h2 : (toFin j).1 ≠ (toFin i).1 := fun e => h1 e.symm
    rw [ite_of_neg' h1, ite_of_neg' h2]
    by_cases h3 : (toFin i).1 < (toFin j).1
    · have h4 : ¬ (toFin j).1 < (toFin i).1 := by omega
      rw [ite_of_pos' h3, ite_of_neg' h4]
    · have h4 : (toFin j).1 < (toFin i).1 := by omega
      rw [ite_of_neg' h3, ite_of_pos' h4]

end SciLeanReborn.Spec.FinDiff.Derivatives
