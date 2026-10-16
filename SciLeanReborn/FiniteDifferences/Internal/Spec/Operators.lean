module

public import SciLeanReborn.FiniteDifferences.Operators
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Operators
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils
public import SciLeanReborn.LinearAlgebra.Internal.Spec.QR

/-!
# Spec: the matrix form of the stencil operators at `ℝ`

The statements of `OperatorsSpec.lean` about `Stencil.toMatrix`, proved from the entry formula of
`Internal/Spec/Stencils.lean`.

* `read_eq_readBy`, `interiorSum_eq_by`, `ghostSum_eq_by`, `windowSum_eq_by`,
  `Stencil.nodeSum_eq_nodeSumBy`: the bridge from the node sums of the 1D `apply` to the
  reader form of `Impl/Operators.lean` (definitional: `rfl`).
* `unitVec`, `getIn_unitVec`, `getIn_unitVec_eq`, `getIn_zero`: the unit vector `eⱼ` and its reader.
* `Stencil.toMatrix_get`: the entry `(i, j)` of `toMatrix` is entry `i` of `apply` of the
  homogeneous boundary to `eⱼ` (`writeLoop_get` over the flat index, the flat reindex lemma of
  `Spec/QR.lean`).
* `read_split`, `ghostSum_split`, `nodeSum_split`, `entry_homogeneous`: the affine split
  `entry bc u = entry bc.homogeneous u + entry bc 0`.
* `getIn_linear`, `read_homogeneous_form`, `read_linear`, `nodeSum_linear`, `entry_linear`: the
  homogeneous part is linear, `entry bc.homogeneous u = ∑ⱼ u[j] entry bc.homogeneous eⱼ`.
* `Stencil.apply_eq_toMatrix_mulVec`: `apply s bc h u = toMatrix s bc h n *ᵥ u + apply s bc h 0`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff

/-! ### The bridge to the reader form -/

theorem read_eq_readBy {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (idx : ℤ) :
    Stencil.read bc h u idx = Stencil.readBy bc h n (Stencil.getIn u) idx := rfl

theorem interiorSum_eq_by {k n : ℕ} (s : Stencil ℝ k) (u : ℝ^[n]) (i : ℕ) :
    Stencil.interiorSum s u i = Stencil.interiorSumBy s n (Stencil.getIn u) i := rfl

theorem ghostSum_eq_by {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n])
    (i : ℕ) : Stencil.ghostSum s bc h u i = Stencil.ghostSumBy s bc h n (Stencil.getIn u) i := rfl

theorem windowSum_eq_by {n N : ℕ} (W : ℝ^[N]) (w r a : ℕ) (u : ℝ^[n]) :
    Stencil.windowSum W w r a u = Stencil.windowSumBy W w r a (Stencil.getIn u) := rfl

theorem Stencil.nodeSum_eq_nodeSumBy {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (lr : ℕ × ℕ) (os : Bool) (nl nr : ℕ)
    (W : ℝ^[(nl + nr) * Impl.FinDiff.Stencil.windowWidth s n]) (i : ℕ) :
    Impl.FinDiff.Stencil.nodeSum s bc h u lr os nl nr W i =
      Impl.FinDiff.Stencil.nodeSumBy s bc h n (Impl.FinDiff.Stencil.getIn u) lr os nl nr W i := rfl

/-! ### The unit vectors and `toMatrix` -/

/-- The unit vector `eⱼ`.
Proof: none (a definition). -/
noncomputable def unitVec (n : ℕ) (j : Fin n) : ℝ^[n] :=
  Tensor.ofFn fun i : Fin n => if i = j then (1 : ℝ) else 0

theorem unitVec_get {n : ℕ} (j i : Fin n) : (unitVec n j).get i = if i = j then 1 else 0 := by
  simp [unitVec, ← Tensor.getElem_eq_get, Tensor.getElem_ofFn]

/-- `getIn` of the zero vector is `0`.
Proof: routine. -/
theorem getIn_zero {n : ℕ} (idx : ℤ) : Stencil.getIn (0 : ℝ^[n]) idx = 0 := by
  unfold Stencil.getIn
  split_ifs
  · simp [← Tensor.getElem_eq_get, Tensor.getElem_zero]
  · rfl

/-- `getIn` of the unit vector `eⱼ` is the indicator of `j`.
Proof: routine. -/
theorem getIn_unitVec {n : ℕ} (j : Fin n) (idx : ℤ) :
    Stencil.getIn (unitVec n j) idx = if idx = (j : ℤ) then 1 else 0 := by
  unfold Stencil.getIn
  by_cases hr : 0 ≤ idx ∧ idx < n
  · simp only [hr, and_self, dite_true, unitVec_get]
    have : (⟨idx.toNat, by omega⟩ : Fin n) = j ↔ idx = (j : ℤ) := by
      rw [Fin.ext_iff]; have := j.2; simp only; omega
    simp only [this]
  · simp only [hr, dite_false]
    have : idx ≠ (j : ℤ) := by have := j.2; omega
    simp [this]

/-- The unit-vector reader of `Impl.Operators` is `getIn (eⱼ)`.
Proof: routine (`getIn_unitVec`). -/
theorem getIn_unitVec_eq {n : ℕ} (j : Fin n) :
    Stencil.getIn (unitVec n j) = Stencil.unitGet (j : ℕ) := by
  funext idx
  rw [getIn_unitVec]
  rfl

/-- The entry `(i, j)` of `toMatrix` is entry `i` of `apply` of the homogeneous boundary to the
unit vector `eⱼ`.
Proof: routine (`writeLoop_get` over the flat index, the flat reindex lemma, the bridge
`nodeSum_eq_nodeSumBy` and `getIn_unitVec_eq`). -/
theorem Stencil.toMatrix_get {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (n : ℕ) (i j : Fin n) :
    (s.toMatrix bc h n)[i, j] = (s.apply (Boundary.homogeneous bc) h (unitVec n j))[i] := by
  show (Impl.FinDiff.Stencil.toMatrix s bc h n)[i, j] =
    (Impl.FinDiff.Stencil.applyInPlace s (Boundary.homogeneous bc) h (unitVec n j) 0)[i]
  have hR : (Impl.FinDiff.Stencil.applyInPlace s (Boundary.homogeneous bc) h (unitVec n j) 0)[i] =
      entry s (Boundary.homogeneous bc) h (unitVec n j) i := by
    simpa [Tensor.getElem_eq_get] using
      applyInPlace_get s (Boundary.homogeneous bc) h (unitVec n j) 0 i
  rw [hR]
  have hL := SciLeanReborn.Spec.LinearAlgebra.QR.matrixEquiv_reindex (I := Fin n) (J := Fin n)
    (Impl.FinDiff.Stencil.toMatrixFlat s bc h n) i j
  have hM : Tensor.matrixEquiv (K := ℝ) (Impl.FinDiff.Stencil.toMatrix s bc h n) i j =
      (Impl.FinDiff.Stencil.toMatrix s bc h n)[i, j] := rfl
  refine hM.symm.trans (hL.trans ?_)
  have hn : 0 < n := i.pos
  have hdiv : ((i : ℕ) * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have hmod : ((i : ℕ) * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  unfold LinearAlgebra.QR.ent
  unfold Impl.FinDiff.Stencil.toMatrixFlat
  refine (writeLoop_get _ _ _).trans ?_
  simp only [SciLeanReborn.Impl.LinearAlgebra.QR.flatIdx, hdiv, hmod]
  unfold Stencil.matEntry entry
  dsimp only
  rw [Stencil.nodeSum_eq_nodeSumBy, getIn_unitVec_eq]

/-! ### The affine split -/

/-- The ghost values are affine in `u`: `read bc = read bc.homogeneous + read bc 0`.
Proof: routine (the cases of `read`; every ghost value is `c * getIn u m + (boundary values)`). -/
theorem read_split {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (idx : ℤ) :
    Stencil.read bc h u idx =
      Stencil.read (Boundary.homogeneous bc) h u idx + Stencil.read bc h (0 : ℝ^[n]) idx := by
  unfold Stencil.read
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    by_cases hr : 0 ≤ idx ∧ idx < n
    · simp only [hr, and_self, ↓reduceIte, getIn_zero, add_zero]
    · simp only [hr, ↓reduceIte]
      cases bc <;> simp only [Boundary.homogeneous, getIn_zero, add_zero] <;> (try split_ifs) <;> ring

/-- The window sum is `∑ₜ W[r w + t] u_{a + t}`.
Proof: routine (`forAllIn'_add_sum`). -/
theorem windowSum_eq {n N : ℕ} (W : ℝ^[N]) (w r a : ℕ) (u : ℝ^[n]) :
    Stencil.windowSum W w r a u =
      ∑ t ∈ Finset.range w, Stencil.tableGet W (r * w + t) * Stencil.getIn u ((a + t : ℕ) : ℤ) := by
  unfold Stencil.windowSum
  simp only [Id.run, pure, bind]
  refine (SciLeanReborn.Spec.Quad.forAllIn'_add_sum w _
    (fun t => Stencil.tableGet W (r * w + t) * Stencil.getIn u ((a + t : ℕ) : ℤ)) _
    fun _ _ _ => rfl).trans ?_
  rw [zero_add]

theorem interiorSum_zero {k n : ℕ} (s : Stencil ℝ k) (i : ℕ) :
    Stencil.interiorSum s (0 : ℝ^[n]) i = 0 := by
  rw [interiorSum_eq]
  simp [getIn_zero]

theorem windowSum_zero {n N : ℕ} (W : ℝ^[N]) (w r a : ℕ) :
    Stencil.windowSum W w r a (0 : ℝ^[n]) = 0 := by
  rw [windowSum_eq]
  simp [getIn_zero]

theorem ghostSum_split {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n])
    (i : ℕ) :
    Stencil.ghostSum s bc h u i = Stencil.ghostSum s (Boundary.homogeneous bc) h u i +
      Stencil.ghostSum s bc h (0 : ℝ^[n]) i := by
  rw [ghostSum_eq, ghostSum_eq, ghostSum_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [read_split bc h u, mul_add]

theorem isOneSided_homogeneous (bc : Boundary ℝ) :
    Stencil.isOneSided (Boundary.homogeneous bc) = Stencil.isOneSided bc := by
  cases bc <;> rfl

/-- The node sum is affine in `u`: `nodeSum bc = nodeSum bc.homogeneous + nodeSum bc 0`.
Proof: routine (the three branches: `interiorSum`, `windowSum` and `ghostSum`). -/
theorem nodeSum_split {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n])
    (lr : ℕ × ℕ) (os : Bool) (nl nr : ℕ) (W : ℝ^[(nl + nr) * Stencil.windowWidth s n]) (i : ℕ) :
    Stencil.nodeSum s bc h u lr os nl nr W i =
      Stencil.nodeSum s (Boundary.homogeneous bc) h u lr os nl nr W i +
        Stencil.nodeSum s bc h (0 : ℝ^[n]) lr os nl nr W i := by
  unfold Stencil.nodeSum
  split_ifs
  · rw [interiorSum_zero, add_zero]
  · rw [windowSum_zero, add_zero]
  · rw [windowSum_zero, add_zero]
  · exact ghostSum_split s bc h u i

/-- The entry is affine in `u`: `entry bc = entry bc.homogeneous + entry bc 0`; the second term is
the contribution of the boundary values.
Proof: routine (`nodeSum_split`; `isOneSided` and the boundary table do not see the values). -/
theorem entry_homogeneous {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n])
    (i : ℕ) :
    entry s bc h u i = entry s (Boundary.homogeneous bc) h u i + entry s bc h (0 : ℝ^[n]) i := by
  unfold entry
  dsimp only
  rw [isOneSided_homogeneous, nodeSum_split s bc h u, add_div]

/-! ### Linearity -/

/-- `getIn` is linear in `u`: `getIn u m = ∑ⱼ u[j] getIn eⱼ m`.
Proof: routine (the unit vector `eⱼ` reads `1` at `m = j` only). -/
theorem getIn_linear {n : ℕ} (u : ℝ^[n]) (m : ℤ) :
    Stencil.getIn u m = ∑ j : Fin n, u.get j * Stencil.getIn (unitVec n j) m := by
  simp only [getIn_unitVec]
  by_cases hr : 0 ≤ m ∧ m < n
  · have hj : (⟨m.toNat, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨m.toNat, by omega⟩ : Fin n)]
    · have : m = ((⟨m.toNat, by omega⟩ : Fin n) : ℤ) := by simp only; omega
      have h1 : (if m = ((⟨m.toNat, by omega⟩ : Fin n) : ℤ) then (1 : ℝ) else 0) = 1 := by
        split_ifs with hh
        · rfl
        · exact absurd this hh
      rw [h1, mul_one]
      unfold Stencil.getIn
      simp only [hr, and_self, dite_true]
    · intro j _ hj
      have : m ≠ (j : ℤ) := by
        intro e; apply hj; apply Fin.ext; simp only; omega
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · unfold Stencil.getIn
    simp only [hr, dite_false]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have : m ≠ (j : ℤ) := by have := j.2; omega
    simp [this]

/-- The homogeneous ghost values have the form `c * getIn u m`, with `c` and `m` independent of
`u`.
Proof: routine (the cases of `read`). -/
theorem read_homogeneous_form {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (idx : ℤ) :
    ∃ (c : ℝ) (m : ℤ), ∀ u : ℝ^[n],
      Stencil.read (Boundary.homogeneous bc) h u idx = c * Stencil.getIn u m := by
  unfold Stencil.read
  by_cases hn : n = 0
  · exact ⟨0, 0, fun u => by simp [hn]⟩
  · by_cases hr : 0 ≤ idx ∧ idx < n
    · exact ⟨1, idx, fun u => by simp [hn, hr]⟩
    · cases bc with
      | periodic => exact ⟨1, idx % n, fun u => by simp [Boundary.homogeneous, hn, hr]⟩
      | oneSided =>
        exact ⟨1, max 0 (min idx ((n : ℤ) - 1)), fun u => by simp [Boundary.homogeneous, hn, hr]⟩
      | dirichlet l r =>
        by_cases hneg : idx < 0
        · exact ⟨-(((-idx - 1).toNat : ℕ) : ℝ), 0, fun u => by
            simp only [Boundary.homogeneous, hn, hr, hneg, ↓reduceIte]
            ring⟩
        · exact ⟨-(((idx - n).toNat : ℕ) : ℝ), (n : ℤ) - 1, fun u => by
            simp only [Boundary.homogeneous, hn, hr, hneg, ↓reduceIte]
            ring⟩
      | neumann l r =>
        by_cases hneg : idx < 0
        · exact ⟨1, min (-idx) ((n : ℤ) - 1), fun u => by
            simp [Boundary.homogeneous, hn, hr, hneg]⟩
        · exact ⟨1, max 0 (2 * (n : ℤ) - 2 - idx), fun u => by
            simp [Boundary.homogeneous, hn, hr, hneg]⟩

/-- The homogeneous ghost values are linear in `u`: `read bc.homogeneous u = ∑ⱼ u[j] read bc.homogeneous eⱼ`.
Proof: routine (`read_homogeneous_form` and `getIn_linear`). -/
theorem read_linear {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (idx : ℤ) :
    Stencil.read (Boundary.homogeneous bc) h u idx =
      ∑ j : Fin n, u.get j * Stencil.read (Boundary.homogeneous bc) h (unitVec n j) idx := by
  obtain ⟨c, m, hcm⟩ := read_homogeneous_form (n := n) bc h idx
  simp only [hcm, getIn_linear u m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A weighted sum of terms that are linear in `u` is linear in `u`.
Proof: routine (`Finset.sum_comm`). -/
theorem sum_linear_of {n : ℕ} {ι : Type} (S : Finset ι) (c : ι → ℝ) (f : ℝ^[n] → ι → ℝ)
    (u : ℝ^[n]) (hf : ∀ v t, f v t = ∑ j : Fin n, v.get j * f (unitVec n j) t) :
    ∑ t ∈ S, c t * f u t = ∑ j : Fin n, u.get j * ∑ t ∈ S, c t * f (unitVec n j) t := by
  simp only [hf u, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The node sum of a homogeneous boundary is linear in `u`.
Proof: routine (`interiorSum_eq`, `windowSum_eq`, `ghostSum_eq` with `getIn_linear` and
`read_linear`, then `sum_linear_of`). -/
theorem nodeSum_linear {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n])
    (lr : ℕ × ℕ) (os : Bool) (nl nr : ℕ) (W : ℝ^[(nl + nr) * Stencil.windowWidth s n]) (i : ℕ) :
    Stencil.nodeSum s (Boundary.homogeneous bc) h u lr os nl nr W i =
      ∑ j : Fin n, u.get j *
        Stencil.nodeSum s (Boundary.homogeneous bc) h (unitVec n j) lr os nl nr W i := by
  unfold Stencil.nodeSum
  have hwin : ∀ (r a : ℕ), Stencil.windowSum W (Stencil.windowWidth s n) r a u =
      ∑ j : Fin n, u.get j * Stencil.windowSum W (Stencil.windowWidth s n) r a (unitVec n j) := by
    intro r a
    simp only [windowSum_eq]
    exact sum_linear_of _ _ (fun v t => Stencil.getIn v ((a + t : ℕ) : ℤ)) u
      (fun v t => getIn_linear v _)
  split_ifs
  · simp only [interiorSum_eq]
    exact sum_linear_of _ _ (fun v (l : Fin k) => Stencil.getIn v ((i : ℤ) + s.offsets[l])) u
      (fun v t => getIn_linear v _)
  · exact hwin _ _
  · exact hwin _ _
  · simp only [ghostSum_eq]
    exact sum_linear_of _ _
      (fun v (l : Fin k) => Stencil.read (Boundary.homogeneous bc) h v ((i : ℤ) + s.offsets[l])) u
      (fun v t => read_linear bc h v _)

/-- The entry of a homogeneous boundary is linear in `u`:
`entry bc.homogeneous u i = ∑ⱼ u[j] entry bc.homogeneous eⱼ i`.
Proof: routine (`nodeSum_linear`). -/
theorem entry_linear {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (i : ℕ) :
    entry s (Boundary.homogeneous bc) h u i =
      ∑ j : Fin n, u.get j * entry s (Boundary.homogeneous bc) h (unitVec n j) i := by
  unfold entry
  dsimp only
  rw [nodeSum_linear, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### The matrix form -/

/-- Entry `i` of `A *ᵥ u` is `∑ⱼ A[i, j] u[j]`.
Proof: routine (`Tensor.getElem_matVecMul_fin`). -/
theorem getElem_mulVec_fin {n : ℕ} (A : ℝ^[n, n]) (u : ℝ^[n]) (i : Fin n) :
    (A *ᵥ u)[i] = ∑ j : Fin n, A[i, j] * u[j] := by
  exact Tensor.getElem_matVecMul_fin A u i

/-- The matrix form is the operator up to the boundary values:
`apply s bc h u = toMatrix s bc h n *ᵥ u + apply s bc h 0`.
Proof: routine (`entry_homogeneous`, `entry_linear`, `toMatrix_get`). -/
theorem Stencil.apply_eq_toMatrix_mulVec {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) :
    s.apply bc h u = s.toMatrix bc h n *ᵥ u + s.apply bc h (0 : ℝ^[n]) := by
  refine Tensor.ext fun i => ?_
  have hA : ∀ (v : ℝ^[n]), (s.apply bc h v)[i] = entry s bc h v i := fun v => by
    show (Impl.FinDiff.Stencil.applyInPlace s bc h v 0)[i] = _
    simpa [Tensor.getElem_eq_get] using applyInPlace_get s bc h v 0 i
  have hH : ∀ (v : ℝ^[n]), (s.apply (Boundary.homogeneous bc) h v)[i] =
      entry s (Boundary.homogeneous bc) h v i := fun v => by
    show (Impl.FinDiff.Stencil.applyInPlace s (Boundary.homogeneous bc) h v 0)[i] = _
    simpa [Tensor.getElem_eq_get] using applyInPlace_get s (Boundary.homogeneous bc) h v 0 i
  rw [Tensor.getElem_add, getElem_mulVec_fin, hA, hA, entry_homogeneous s bc h u i,
    entry_linear s bc h u i]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Stencil.toMatrix_get s bc h n i j, hH, Tensor.getElem_eq_get, mul_comm]

end SciLeanReborn.Spec.FinDiff
