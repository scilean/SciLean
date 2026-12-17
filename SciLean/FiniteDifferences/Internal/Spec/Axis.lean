/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Operators
public import SciLean.FiniteDifferences.Internal.Impl.Operators
public import SciLean.FiniteDifferences.Internal.Spec.Stencils
public import SciLean.LinearAlgebra.Internal.Spec.QR

/-!
# Spec: the axis operators and the 2D Laplacian at `ℝ`

What `Stencil.applyAxisInPlace` and `laplacian2DInPlace` compute, from the nested write loops of
`Internal/Impl/Operators.lean`.

* `gridIdx_inj`, `writeLoop2_get`: a nested loop over the rows and columns that writes `F i j` at
  the flat index `i * m + j` returns the tensor whose entry `(i, j)` is `F i j`, whatever the
  buffer was; `getElem_reindex_grid` reads it back through `reindex`.
* `axis0At`, `axis1At`, `axis0InPlace_get`, `axis1InPlace_get`, `applyAxisSumInPlace_get`: the
  value written at `(i, j)`.
* `colVec`, `rowVec`, `colGet_eq`, `rowGet_eq`: the readers of the flat copy are `getIn` of the
  extracted line.
* `flatTerms_eq`, `interiorFlat_eq`, `interiorFlat_col`, `interiorFlat_row`: the interior fast
  path is the interior sum of the line.
* `axis0At_eq_entry`, `axis1At_eq_entry`: the value is entry `i` (`j`) of the 1D operator on the
  line.
* `Stencil.applyAxis_zero`, `Stencil.applyAxis_one`, `Stencil.applyAxisInPlace_eq`,
  `laplacian2DInPlace_eq`, `laplacian2D_eq`: the statements of `OperatorsSpec.lean`.
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean SciLean.FinDiff SciLean.Impl.FinDiff
open SciLean.Spec.LinearAlgebra.Tridiagonal (get_set_self get_set_of_ne)

/-! ### The nested write loop -/

/-- The flat index `i * m + j` is injective on `i < n`, `j < m`. Proof: routine. -/
theorem gridIdx_inj {n m i j i' j' : ℕ} (hi : i < n) (hj : j < m) (hi' : i' < n) (hj' : j' < m)
    (e : Stencil.gridIdx n m i j hi hj = Stencil.gridIdx n m i' j' hi' hj') : i = i' ∧ j = j' := by
  have e' : i * m + j = i' * m + j' := congrArg Fin.val e
  have hm : 0 < m := by omega
  have h1 : (i * m + j) / m = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i' * m + j') / m = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj', Nat.zero_add]
  have hi_eq : i = i' := by rw [← h1, ← h2, e']
  subst hi_eq
  exact ⟨rfl, by omega⟩

/-- A nested `for_all_fast` loop over the rows `i < n` and the columns `j < m` that writes `F i j`
at the flat index `i * m + j` returns the flat tensor whose entry `(i, j)` is `F i j`, whatever
the initial buffer was.
Proof: routine (`forAllIn'_rco_result` twice: after the row `k` the entries of the rows `≤ k` are
written). -/
theorem writeLoop2_get {n m : ℕ} (F : (i j : ℕ) → i < n → j < m → ℝ) (dst : ℝ^[n * m]) (i j : ℕ) (hi : i < n)
    (hj : j < m) :
    (ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) dst
      (fun i' hi' d => ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) d
        (fun j' hj' d' => d'.set (Stencil.gridIdx n m i' j' (Std.Rco.mem_iff.mp hi').2
          (Std.Rco.mem_iff.mp hj').2) (F i' j' (Std.Rco.mem_iff.mp hi').2
          (Std.Rco.mem_iff.mp hj').2)))).get (Stencil.gridIdx n m i j hi hj) = F i j hi hj := by
  refine forAllIn'_rco_result (Q := fun d : ℝ^[n * m] => d.get (Stencil.gridIdx n m i j hi hj) = F i j hi hj)
    0 n (Nat.zero_le _) dst _
    (fun k d => ∀ i' j' (h1 : i' < n) (h2 : j' < m), i' < k →
      d.get (Stencil.gridIdx n m i' j' h1 h2) = F i' j' h1 h2) ?_ ?_ ?_
  · intro i' j' h1 h2 h
    omega
  · intro k hk d hd
    have hkn : k < n := (Std.Rco.mem_iff.mp hk).2
    refine forAllIn'_rco_result (Q := fun d' : ℝ^[n * m] => ∀ i' j' (h1 : i' < n) (h2 : j' < m),
        i' < k + 1 → d'.get (Stencil.gridIdx n m i' j' h1 h2) = F i' j' h1 h2) 0 m (Nat.zero_le _) d _
      (fun jj d' => (∀ i' j' (h1 : i' < n) (h2 : j' < m), i' < k →
          d'.get (Stencil.gridIdx n m i' j' h1 h2) = F i' j' h1 h2) ∧
        ∀ j' (h2 : j' < m), j' < jj → d'.get (Stencil.gridIdx n m k j' hkn h2) = F k j' hkn h2) ?_ ?_ ?_
    · exact ⟨hd, fun j' h2 h => by omega⟩
    · intro jj hjj d' hd'
      have hjm : jj < m := (Std.Rco.mem_iff.mp hjj).2
      refine ⟨fun i' j' h1 h2 hlt => ?_, fun j' h2 hlt => ?_⟩
      · rw [get_set_of_ne]
        · exact hd'.1 i' j' h1 h2 hlt
        · intro e
          have := (gridIdx_inj _ _ _ _ e).1
          omega
      · by_cases hj' : j' = jj
        · subst hj'
          rw [get_set_self]
        · rw [get_set_of_ne]
          · exact hd'.2 j' h2 (by omega)
          · intro e
            have := (gridIdx_inj _ _ _ _ e).2
            omega
    · intro d' hd' i' j' h1 h2 hlt
      by_cases hik : i' = k
      · subst hik
        exact hd'.2 j' h2 h2
      · exact hd'.1 i' j' h1 h2 (by omega)
  · intro d hd
    exact hd i j hi hj (hi)

/-! ### The value written at `(i, j)` -/

/-- The value that `axis0InPlace` writes at `(i, j)`: `axis0Value` with the precomputed `reach`,
shifts, boundary counts, `boundaryWeights` and `h ^ derivative` of `axis0InPlace`.
Proof: none (a definition; the `let`s are those of `Impl.Stencil.axis0InPlace`). -/
noncomputable def axis0At {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (u : ℝ^[n, m]) (i j : ℕ) (hj : j < m) : ℝ :=
  let uf : ℝ^[n * m] := u.reindex (J := Fin (n * m))
  let lr : ℕ × ℕ := Stencil.reach s.offsets
  let sh : Array ℕ := Stencil.shiftsOf s.offsets lr.1
  let os : Bool := Stencil.isOneSided bc
  let nl : ℕ := if os then min n lr.1 else 0
  let nr : ℕ := if os then min (n - nl) lr.2 else 0
  let W : ℝ^[(nl + nr) * Stencil.windowWidth s n] := Stencil.boundaryWeights s n nl nr
  let hm : ℝ := h ^ s.derivative
  Stencil.axis0Value s bc h uf lr sh os nl nr W hm i j hj

/-- The value that `axis1InPlace` writes at `(i, j)`. Proof: none (a definition). -/
noncomputable def axis1At {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (u : ℝ^[n, m]) (i j : ℕ) (hi : i < n) : ℝ :=
  let uf : ℝ^[n * m] := u.reindex (J := Fin (n * m))
  let lr : ℕ × ℕ := Stencil.reach s.offsets
  let sh : Array ℕ := Stencil.shiftsOf s.offsets lr.1
  let os : Bool := Stencil.isOneSided bc
  let nl : ℕ := if os then min m lr.1 else 0
  let nr : ℕ := if os then min (m - nl) lr.2 else 0
  let W : ℝ^[(nl + nr) * Stencil.windowWidth s m] := Stencil.boundaryWeights s m nl nr
  let hm : ℝ := h ^ s.derivative
  Stencil.axis1Value s bc h uf lr sh os nl nr W hm i j hi

/-- `gridIdx n m i j` is the flat position `toFin (i, j)` of the pair.
Proof: routine (`IndexType.toFin_prod`). -/
theorem gridIdx_eq_toFin {n m : ℕ} (i j : ℕ) (hi : i < n) (hj : j < m) :
    Stencil.gridIdx n m i j hi hj = IndexType.toFin ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin m)) := by
  -- GAP(N29): no lemma `toFin (i : Fin n) = i`; `IndexType.toFin` is unfolded at `Fin`.
  ext; simp [Stencil.gridIdx, IndexType.toFin]; ring

/-- Reading the grid written by a nested loop through `reindex`: the entry `(i, j)` of
`df.reindex` is the flat entry `i * m + j` of `df`.
Proof: routine (`Tensor.Lemmas.getElem_reindex`, `gridIdx_eq_toFin`). -/
theorem getElem_reindex_grid {n m : ℕ} (df : ℝ^[n * m]) (i : Fin n) (j : Fin m) :
    (df.reindex (J := Fin n × Fin m))[i, j] = df.get (Stencil.gridIdx n m i j i.2 j.2) := by
  rw [gridIdx_eq_toFin, ← Tensor.Lemmas.getElem_eq_get]
  exact Tensor.Lemmas.getElem_reindex_of_fin df (i, j)

/-- Entry `(i, j)` of `axis0InPlace` is `axis0At`, whatever `dst` was.
Proof: routine (`writeLoop2_get` and `getElem_reindex_grid`). -/
theorem axis0InPlace_get {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (u dst : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (Stencil.axis0InPlace s bc h u dst)[i, j] = axis0At s bc h u i j j.2 := by
  unfold Stencil.axis0InPlace
  rw [getElem_reindex_grid]
  exact writeLoop2_get (fun i j _ hj => axis0At s bc h u i j hj) _ i j i.2 j.2

/-- Entry `(i, j)` of `axis1InPlace` is `axis1At`, whatever `dst` was. Proof: routine. -/
theorem axis1InPlace_get {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (u dst : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (Stencil.axis1InPlace s bc h u dst)[i, j] = axis1At s bc h u i j i.2 := by
  unfold Stencil.axis1InPlace
  rw [getElem_reindex_grid]
  exact writeLoop2_get (fun i j hi _ => axis1At s bc h u i j hi) _ i j i.2 j.2

/-- Entry `(i, j)` of `applyAxisSumInPlace` is the sum of the two axis values, whatever `dst` was.
Proof: routine (`writeLoop2_get`; the `let`s of `applyAxisSumInPlace` are those of the two axis
kernels). -/
theorem applyAxisSumInPlace_get {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (hx hy : ℝ) (u dst : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (Stencil.applyAxisSumInPlace s bc hx hy u dst)[i, j] =
      axis0At s bc hx u i j j.2 + axis1At s bc hy u i j i.2 := by
  unfold Stencil.applyAxisSumInPlace
  rw [getElem_reindex_grid]
  exact writeLoop2_get (fun i j hi hj => axis0At s bc hx u i j hj + axis1At s bc hy u i j hi) _
    i j i.2 j.2

/-! ### The lines of the grid -/

/-- The column `j` of `u` as a vector. Proof: none (a definition). -/
noncomputable def colVec {n m : ℕ} (u : ℝ^[n, m]) (j : Fin m) : ℝ^[n] :=
  Tensor.ofFn fun i' : Fin n => u[i', j]

/-- The row `i` of `u` as a vector. Proof: none (a definition). -/
noncomputable def rowVec {n m : ℕ} (u : ℝ^[n, m]) (i : Fin n) : ℝ^[m] :=
  Tensor.ofFn fun j' : Fin m => u[i, j']

/-- Reading the flat view `u.reindex` at the flat index of `(i, j)` is the entry `u[i, j]`.
Proof: routine (`Tensor.Lemmas.getElem_reindex_to_fin`, `gridIdx_eq_toFin`). -/
theorem get_reindex_gridIdx {n m : ℕ} (u : ℝ^[n, m]) (i j : ℕ) (hi : i < n) (hj : j < m) :
    (u.reindex (J := Fin (n * m))).get (Stencil.gridIdx n m i j hi hj) =
      u[(⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin m)] := by
  rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_reindex_to_fin, gridIdx_eq_toFin,
    IndexType.fromFin_toFin]

/-- The column reader of the flat copy is `getIn` of the column.
Proof: routine (`get_reindex_gridIdx`). -/
theorem colGet_eq {n m : ℕ} (u : ℝ^[n, m]) (j : Fin m) :
    Stencil.colGet (u.reindex (J := Fin (n * m))) j j.2 = Stencil.getIn (colVec u j) := by
  funext idx
  unfold Stencil.colGet Stencil.getIn
  by_cases hr : 0 ≤ idx ∧ idx < n
  · simp only [hr, and_self, dite_true]
    rw [get_reindex_gridIdx, colVec, ← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_ofFn]
  · simp only [hr, dite_false]

/-- The row reader of the flat copy is `getIn` of the row.
Proof: routine (`get_reindex_gridIdx`). -/
theorem rowGet_eq {n m : ℕ} (u : ℝ^[n, m]) (i : Fin n) :
    Stencil.rowGet (u.reindex (J := Fin (n * m))) i i.2 = Stencil.getIn (rowVec u i) := by
  funext idx
  unfold Stencil.rowGet Stencil.getIn
  by_cases hr : 0 ≤ idx ∧ idx < m
  · simp only [hr, and_self, dite_true]
    rw [get_reindex_gridIdx, rowVec, ← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_ofFn]
  · simp only [hr, dite_false]

/-! ### The interior fast path -/

/-- The tail loop `flatTerms` adds the terms `j₀, …, j₀ + fuel - 1` in order.
Proof: routine (induction on the fuel). -/
theorem flatTerms_eq {k N : ℕ} (w : ℝ^[k]) (sh : Array ℕ) (uf : ℝ^[N]) (base stride : ℕ)
    (fuel j₀ : ℕ) (acc : ℝ) :
    Stencil.flatTerms w sh uf base stride fuel j₀ acc =
      acc + ∑ t ∈ Finset.range fuel,
        (if h : j₀ + t < k then w.get ⟨j₀ + t, h⟩ else 0) *
          Stencil.flatGet uf (base + sh.getD (j₀ + t) 0 * stride) := by
  induction fuel generalizing j₀ acc with
  | zero => simp [Stencil.flatTerms]
  | succ f ih =>
    rw [Stencil.flatTerms, ih, Finset.sum_range_succ' _ f]
    have : ∀ t, j₀ + 1 + t = j₀ + (t + 1) := fun t => by ring
    simp only [this, add_zero]
    ring

/-- The interior sum on the flat grid is `∑ₗ wₗ uf[base + shiftₗ stride]`.
Proof: routine (`flatTerms_eq`). -/
theorem interiorFlat_eq {k N : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (sh : Array ℕ)
    (uf : ℝ^[N]) (base stride : ℕ) :
    Stencil.interiorFlat s sh uf base stride =
      ∑ l : Fin k, s.weights.get l * Stencil.flatGet uf (base + sh.getD l 0 * stride) := by
  unfold Stencil.interiorFlat
  rw [flatTerms_eq, zero_add, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [zero_add, l.2, dite_true]

/-- The shifts are the offsets moved by the left reach: `shiftₗ = (oₗ + L).toNat`.
Proof: routine. -/
theorem shiftsOf_getD {k : ℕ} (offsets : Vector ℤ k) (L : ℕ) (l : Fin k) :
    (Stencil.shiftsOf offsets L).getD l 0 = (offsets[l] + (L : ℤ)).toNat := by
  simp [Stencil.shiftsOf, Array.getD_eq_getD_getElem?, Vector.getElem_toArray]

/-- At an interior node, the flat column sum is the sum of the column vector read by `getIn`.
Proof: routine (`interiorFlat_eq`, `interiorSum_eq`; the flat index is that of the node
`i + oₗ` of the column). -/
theorem interiorFlat_col {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (u : ℝ^[n, m])
    (j : Fin m) (i : ℕ) (hc : (Stencil.reach s.offsets).1 ≤ i ∧
      i + (Stencil.reach s.offsets).2 < n) :
    Stencil.interiorFlat s (Stencil.shiftsOf s.offsets (Stencil.reach s.offsets).1)
        (u.reindex (J := Fin (n * m))) (j + (i - (Stencil.reach s.offsets).1) * m) m =
      Stencil.interiorSum s (colVec u j) i := by
  rw [interiorFlat_eq, interiorSum_eq]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hr := reach_ge s.offsets l
  rw [shiftsOf_getD, ← colGet_eq]
  have h1 : 0 ≤ (i : ℤ) + s.offsets[l] := by omega
  have h2 : (i : ℤ) + s.offsets[l] < n := by omega
  unfold Stencil.flatGet Stencil.colGet
  simp only [h1, h2, and_self, dite_true]
  have hlt : ((i : ℤ) + s.offsets[l]).toNat < n := by omega
  have hidx : j + (i - (Stencil.reach s.offsets).1) * m +
      (s.offsets[l] + ((Stencil.reach s.offsets).1 : ℤ)).toNat * m =
      ((i : ℤ) + s.offsets[l]).toNat * m + j := by
    have : (s.offsets[l] + ((Stencil.reach s.offsets).1 : ℤ)).toNat + (i - (Stencil.reach s.offsets).1) =
        ((i : ℤ) + s.offsets[l]).toNat := by omega
    rw [← this]; ring
  have hlt2 : j + (i - (Stencil.reach s.offsets).1) * m +
      (s.offsets[l] + ((Stencil.reach s.offsets).1 : ℤ)).toNat * m < n * m := by
    rw [hidx]
    calc _ < (((i : ℤ) + s.offsets[l]).toNat + 1) * m := by
          have := j.2; nlinarith
      _ ≤ n * m := Nat.mul_le_mul_right m hlt
  simp only [hlt2, dite_true]
  congr 1
  exact Fin.ext (by simp only [Stencil.gridIdx]; exact hidx)

/-- At an interior node, the flat row sum is the sum of the row vector read by `getIn`.
Proof: routine (`interiorFlat_eq`, `interiorSum_eq`; the flat index is that of the node
`j + oₗ` of the row). -/
theorem interiorFlat_row {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (u : ℝ^[n, m])
    (i : Fin n) (j : ℕ) (hc : (Stencil.reach s.offsets).1 ≤ j ∧
      j + (Stencil.reach s.offsets).2 < m) :
    Stencil.interiorFlat s (Stencil.shiftsOf s.offsets (Stencil.reach s.offsets).1)
        (u.reindex (J := Fin (n * m))) (i * m + (j - (Stencil.reach s.offsets).1)) 1 =
      Stencil.interiorSum s (rowVec u i) j := by
  rw [interiorFlat_eq, interiorSum_eq]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hr := reach_ge s.offsets l
  rw [shiftsOf_getD, ← rowGet_eq]
  have h1 : 0 ≤ (j : ℤ) + s.offsets[l] := by omega
  have h2 : (j : ℤ) + s.offsets[l] < m := by omega
  unfold Stencil.flatGet Stencil.rowGet
  simp only [h1, h2, and_self, dite_true]
  have hlt : ((j : ℤ) + s.offsets[l]).toNat < m := by omega
  have hidx : i * m + (j - (Stencil.reach s.offsets).1) +
      (s.offsets[l] + ((Stencil.reach s.offsets).1 : ℤ)).toNat * 1 =
      i * m + ((j : ℤ) + s.offsets[l]).toNat := by omega
  have hlt2 : i * m + (j - (Stencil.reach s.offsets).1) +
      (s.offsets[l] + ((Stencil.reach s.offsets).1 : ℤ)).toNat * 1 < n * m := by
    rw [hidx]
    calc _ < i * m + m := by omega
      _ = (i + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m i.2
  simp only [hlt2, dite_true]
  congr 1
  exact Fin.ext (by simp only [Stencil.gridIdx]; exact hidx)

/-! ### The axis values are the 1D entries -/

/-- The value written along the axis `0` at `(i, j)` is the entry `i` of the 1D operator on the
column `j`.
Proof: routine (`colGet_eq`, `interiorFlat_col` for an interior node, the bridge to `nodeSum`). -/
theorem axis0At_eq_entry {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (u : ℝ^[n, m]) (i : ℕ) (j : Fin m) :
    axis0At s bc h u i j j.2 = entry s bc h (colVec u j) i := by
  unfold axis0At entry Stencil.axis0Value
  dsimp only
  congr 1
  by_cases hc : ((Stencil.reach s.offsets).1 ≤ i && i + (Stencil.reach s.offsets).2 < n) = true
  · have hc' : (Stencil.reach s.offsets).1 ≤ i ∧ i + (Stencil.reach s.offsets).2 < n := by
      simpa using hc
    unfold Stencil.nodeSum
    simp only [hc, ↓reduceIte]
    exact interiorFlat_col s u j i hc'
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [colGet_eq]
    rfl

/-- The value written along the axis `1` at `(i, j)` is the entry `j` of the 1D operator on the
row `i`. Proof: routine. -/
theorem axis1At_eq_entry {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (u : ℝ^[n, m]) (i : Fin n) (j : ℕ) :
    axis1At s bc h u i j i.2 = entry s bc h (rowVec u i) j := by
  unfold axis1At entry Stencil.axis1Value
  dsimp only
  congr 1
  by_cases hc : ((Stencil.reach s.offsets).1 ≤ j && j + (Stencil.reach s.offsets).2 < m) = true
  · have hc' : (Stencil.reach s.offsets).1 ≤ j ∧ j + (Stencil.reach s.offsets).2 < m := by
      simpa using hc
    unfold Stencil.nodeSum
    simp only [hc, ↓reduceIte]
    exact interiorFlat_row s u i j hc'
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [rowGet_eq]
    rfl

/-! ### The statements -/

/-- Entry `(i, j)` of `applyAxisInPlace`, whatever `dst` was: the 1D entry of the line along the
axis.
Proof: routine (`axis0InPlace_get`, `axis1InPlace_get`, `axis0At_eq_entry`, `axis1At_eq_entry`). -/
theorem applyAxisInPlace_get {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k) (axis : Fin 2)
    (bc : Boundary ℝ) (h : ℝ) (u dst : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (Impl.FinDiff.Stencil.applyAxisInPlace s axis bc h u dst)[i, j] =
      if axis = 0 then entry s bc h (colVec u j) i else entry s bc h (rowVec u i) j := by
  unfold Impl.FinDiff.Stencil.applyAxisInPlace
  split_ifs
  · rw [axis0InPlace_get, axis0At_eq_entry]
  · rw [axis1InPlace_get, axis1At_eq_entry]

/-- For the axis `0` and a column `j`, `(applyAxis s 0 bc h u)[i, j] = (apply s bc h (u[·, j]))[i]`.
Proof: routine (`applyAxisInPlace_get`, `applyInPlace_get`). -/
theorem Stencil.applyAxis_zero {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (s.applyAxis 0 bc h u)[i, j] =
      (s.apply bc h (Tensor.ofFn fun i' : Fin n => u[i', j]))[i] := by
  show (Impl.FinDiff.Stencil.applyAxisInPlace s 0 bc h u 0)[i, j] =
    (Impl.FinDiff.Stencil.applyInPlace s bc h (colVec u j) 0)[i]
  rw [applyAxisInPlace_get]
  simp only [↓reduceIte]
  simpa [Tensor.Lemmas.getElem_eq_get] using (applyInPlace_get s bc h (colVec u j) 0 i).symm

/-- For the axis `1` and a row `i`, `(applyAxis s 1 bc h u)[i, j] = (apply s bc h (u[i, ·]))[j]`.
Proof: routine (`applyAxisInPlace_get`, `applyInPlace_get`). -/
theorem Stencil.applyAxis_one {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (s.applyAxis 1 bc h u)[i, j] =
      (s.apply bc h (Tensor.ofFn fun j' : Fin m => u[i, j']))[j] := by
  show (Impl.FinDiff.Stencil.applyAxisInPlace s 1 bc h u 0)[i, j] =
    (Impl.FinDiff.Stencil.applyInPlace s bc h (rowVec u i) 0)[j]
  rw [applyAxisInPlace_get]
  have : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [this, ↓reduceIte]
  simpa [Tensor.Lemmas.getElem_eq_get] using (applyInPlace_get s bc h (rowVec u i) 0 j).symm

/-- The in-place variants ignore the contents of the destination.
Proof: routine (`applyAxisInPlace_get` does not depend on `dst`). -/
theorem Stencil.applyAxisInPlace_eq {k n m : ℕ} (s : SciLean.FinDiff.Stencil ℝ k)
    (axis : Fin 2) (bc : Boundary ℝ) (h : ℝ) (u dst : ℝ^[n, m]) :
    s.applyAxisInPlace axis bc h u dst = s.applyAxis axis bc h u := by
  refine Tensor.Lemmas.ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  show (Impl.FinDiff.Stencil.applyAxisInPlace s axis bc h u dst)[(i, j)] =
    (Impl.FinDiff.Stencil.applyAxisInPlace s axis bc h u 0)[(i, j)]
  rw [applyAxisInPlace_get, applyAxisInPlace_get]

/-- The in-place 2D Laplacian ignores the contents of the destination.
Proof: routine (`applyAxisSumInPlace_get` does not depend on `dst`). -/
theorem laplacian2DInPlace_eq {n m : ℕ} (bc : Boundary ℝ) (hx hy : ℝ) (u dst : ℝ^[n, m]) :
    laplacian2DInPlace bc hx hy u dst = laplacian2D bc hx hy u := by
  refine Tensor.Lemmas.ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  show (Stencil.applyAxisSumInPlace Stencil.secondCentral2 bc hx hy u dst)[(i, j)] =
    (Stencil.applyAxisSumInPlace Stencil.secondCentral2 bc hx hy u 0)[(i, j)]
  rw [applyAxisSumInPlace_get, applyAxisSumInPlace_get]

/-- The 2D five-point Laplacian is the sum of the two axis operators.
Proof: routine (`applyAxisSumInPlace_get`, `applyAxisInPlace_get`). -/
theorem laplacian2D_eq {n m : ℕ} (bc : Boundary ℝ) (hx hy : ℝ) (u : ℝ^[n, m]) :
    laplacian2D bc hx hy u =
      (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).applyAxis 0 bc hx u +
        (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).applyAxis 1 bc hy u := by
  refine Tensor.Lemmas.ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [Tensor.Lemmas.getElem_add]
  show (Stencil.applyAxisSumInPlace Stencil.secondCentral2 bc hx hy u 0)[(i, j)] =
    (Impl.FinDiff.Stencil.applyAxisInPlace Stencil.secondCentral2 0 bc hx u 0)[(i, j)] +
      (Impl.FinDiff.Stencil.applyAxisInPlace Stencil.secondCentral2 1 bc hy u 0)[(i, j)]
  have : ¬ ((1 : Fin 2) = 0) := by decide
  rw [applyAxisSumInPlace_get, applyAxisInPlace_get, applyAxisInPlace_get]
  simp only [this, ↓reduceIte]
  rw [axis0At_eq_entry, axis1At_eq_entry]

end SciLean.Spec.FinDiff
