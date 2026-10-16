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
* `matEntryAt`, `Stencil.toMatrix_get_matEntryAt`, `tridiagonal_get_of_ne_periodic`: the entries
  of `toMatrix` and of the non-periodic `tridiagonal` are the same `matEntry`.
* `read_unitVec_offBand`, `Stencil.toMatrix_get_offBand`: off the band the matrix is `0` (Dirichlet
  and Neumann ghosts read in-band nodes).
* `Stencil.tridiagonal_eq_toMatrix`: the band data is the matrix, non-periodic.
* `finRotate_val_int`, `emod_add_zero_iff`, `emod_add_one_iff`, `emod_sub_one_iff'`,
  `Stencil.toMatrix_periodic_get`, `offsetWeight_eq`, `periodic_term`,
  `Stencil.tridiagonal_eq_toMatrix_periodic`: the periodic matrix `(∑ₗ wₗ [(i + oₗ) mod n = j]) / hᵐ`
  grouped by offset class, and the cyclic band data.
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

/-- The entry `(i, j)` of the matrix, as `toMatrix` and `tridiagonal` compute it: `matEntry` with
the homogeneous boundary and the precomputed `reach`, boundary counts, `boundaryWeights` and
`h ^ derivative`.
Proof: none (a definition; the `let`s are those of `Impl.Stencil.toMatrixFlat` and
`Impl.Stencil.tridiagonal`). -/
noncomputable def matEntryAt {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (n : ℕ) (i j : ℕ) : ℝ :=
  let bc : Boundary ℝ := Boundary.homogeneous bc
  let lr : ℕ × ℕ := Stencil.reach s.offsets
  let os : Bool := Stencil.isOneSided bc
  let nl : ℕ := if os then min n lr.1 else 0
  let nr : ℕ := if os then min (n - nl) lr.2 else 0
  let W : ℝ^[(nl + nr) * Stencil.windowWidth s n] := Stencil.boundaryWeights s n nl nr
  let hm : ℝ := h ^ s.derivative
  Stencil.matEntry s bc h lr os nl nr W hm i j

/-- The entry `(i, j)` of `toMatrix` is `matEntryAt`.
Proof: routine (`writeLoop_get` over the flat index, the flat reindex lemma). -/
theorem Stencil.toMatrix_get_matEntryAt {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (h : ℝ) (n : ℕ) (i j : Fin n) :
    (Impl.FinDiff.Stencil.toMatrix s bc h n)[i, j] = matEntryAt s bc h n i j := by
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
  rfl

/-- The entry `(i, j)` of `toMatrix` is entry `i` of `apply` of the homogeneous boundary to the
unit vector `eⱼ`.
Proof: routine (`toMatrix_get_matEntryAt`, the bridge `nodeSum_eq_nodeSumBy` and
`getIn_unitVec_eq`). -/
theorem Stencil.toMatrix_get {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k) (bc : Boundary ℝ)
    (h : ℝ) (n : ℕ) (i j : Fin n) :
    (s.toMatrix bc h n)[i, j] = (s.apply (Boundary.homogeneous bc) h (unitVec n j))[i] := by
  show (Impl.FinDiff.Stencil.toMatrix s bc h n)[i, j] =
    (Impl.FinDiff.Stencil.applyInPlace s (Boundary.homogeneous bc) h (unitVec n j) 0)[i]
  have hR : (Impl.FinDiff.Stencil.applyInPlace s (Boundary.homogeneous bc) h (unitVec n j) 0)[i] =
      entry s (Boundary.homogeneous bc) h (unitVec n j) i := by
    simpa [Tensor.getElem_eq_get] using
      applyInPlace_get s (Boundary.homogeneous bc) h (unitVec n j) 0 i
  rw [hR, Stencil.toMatrix_get_matEntryAt]
  unfold matEntryAt Stencil.matEntry entry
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

/-! ### The band data -/

/-- The entries of `tridiagonal` for a boundary other than `periodic`: `lower[i]`, `diag[i]` and
`upper[i]` are `matEntryAt` at `(i, i - 1)`, `(i, i)` and `(i, i + 1)`, with `lower[0] = 0` and
`upper[n - 1] = 0`.
Proof: routine (`Tensor.getElem_ofFn`; the `let`s of `tridiagonal` and `toMatrixFlat` agree). -/
theorem tridiagonal_get_of_ne_periodic (s : SciLeanReborn.FinDiff.Stencil ℝ 3) (bc : Boundary ℝ)
    (hbc : bc ≠ .periodic) (h : ℝ) (n : ℕ) (i : Fin n) :
    (Impl.FinDiff.Stencil.tridiagonal s bc h n).1[i] =
        (if (i : ℕ) = 0 then 0 else matEntryAt s bc h n i ((i : ℕ) - 1)) ∧
      (Impl.FinDiff.Stencil.tridiagonal s bc h n).2.1[i] = matEntryAt s bc h n i i ∧
      (Impl.FinDiff.Stencil.tridiagonal s bc h n).2.2[i] =
        (if (i : ℕ) + 1 = n then 0 else matEntryAt s bc h n i ((i : ℕ) + 1)) := by
  cases bc with
  | periodic => exact absurd rfl hbc
  | _ =>
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Impl.FinDiff.Stencil.tridiagonal, Tensor.getElem_ofFn] <;> rfl

/-- The Dirichlet and Neumann ghost values read an in-band node: for a boundary other than
`periodic` and `oneSided` and an offset `o ∈ {-1, 0, 1}`, the homogeneous read of the unit vector
`eⱼ` at `i + o` is `0` when `|i - j| ≥ 2`.
Proof: routine (in range `eⱼ` is `0` there; the Dirichlet ghosts at `-1` and `n` are `0`; the
Neumann ghosts read the nodes `min 1 (n - 1)` and `max 0 (n - 2)`, which are within `1` of the
end). -/
theorem read_unitVec_offBand {n : ℕ} (bc : Boundary ℝ) (hper : bc ≠ .periodic)
    (hos : bc ≠ .oneSided) (h : ℝ) (i j : Fin n) (o : ℤ) (ho1 : -1 ≤ o) (ho2 : o ≤ 1)
    (hoff : (j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j) :
    Stencil.read (Boundary.homogeneous bc) h (unitVec n j) ((i : ℤ) + o) = 0 := by
  have hn : n ≠ 0 := by have := i.2; omega
  have hi := i.2
  have hj := j.2
  unfold Stencil.read
  simp only [hn, ↓reduceIte]
  by_cases hr : 0 ≤ (i : ℤ) + o ∧ (i : ℤ) + o < n
  · simp only [hr, and_self, ↓reduceIte, getIn_unitVec]
    have : ¬ ((i : ℤ) + o = (j : ℤ)) := by omega
    simp [this]
  · simp only [hr, ↓reduceIte]
    cases bc with
    | periodic => exact absurd rfl hper
    | oneSided => exact absurd rfl hos
    | dirichlet l r =>
      simp only [Boundary.homogeneous]
      by_cases hneg : (i : ℤ) + o < 0
      · have h0 : (-((i : ℤ) + o) - 1).toNat = 0 := by omega
        simp only [hneg, ↓reduceIte, h0, Nat.cast_zero, zero_mul, zero_add]
      · have h0 : ((i : ℤ) + o - n).toNat = 0 := by omega
        simp only [hneg, ↓reduceIte, h0, Nat.cast_zero, zero_mul, zero_add]
    | neumann l r =>
      simp only [Boundary.homogeneous]
      by_cases hneg : (i : ℤ) + o < 0
      · simp only [hneg, ↓reduceIte, getIn_unitVec]
        have : ¬ (min (-((i : ℤ) + o)) ((n : ℤ) - 1) = (j : ℤ)) := by omega
        simp only [this, ↓reduceIte, mul_zero, sub_zero]
      · simp only [hneg, ↓reduceIte, getIn_unitVec]
        have : ¬ (max 0 (2 * (n : ℤ) - 2 - ((i : ℤ) + o)) = (j : ℤ)) := by omega
        simp only [this, ↓reduceIte, mul_zero, add_zero]

/-- Off the band, the matrix is `0`: for a boundary other than `periodic` and `oneSided` and
offsets in `{-1, 0, 1}`, `toMatrix[i, j] = 0` when `j + 1 < i` or `i + 1 < j`.
Proof: routine (`toMatrix_get`, the entry formula `applyInPlace_get_of_ne_oneSided` and
`read_unitVec_offBand`). -/
theorem Stencil.toMatrix_get_offBand {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (hper : bc ≠ .periodic) (hos : bc ≠ .oneSided) (h : ℝ) (n : ℕ)
    (hs : ∀ l : Fin k, -1 ≤ s.offsets[l] ∧ s.offsets[l] ≤ 1) (i j : Fin n)
    (hoff : (j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j) :
    (s.toMatrix bc h n)[i, j] = 0 := by
  rw [Stencil.toMatrix_get]
  have hho : Boundary.homogeneous bc ≠ .oneSided := by
    cases bc <;> simp [Boundary.homogeneous] at hos ⊢
  show (Impl.FinDiff.Stencil.applyInPlace s (Boundary.homogeneous bc) h (unitVec n j) 0)[i] = 0
  rw [Stencil.applyInPlace_get_of_ne_oneSided s _ hho]
  have : ∀ l : Fin k, s.weights[l] *
      Impl.FinDiff.Stencil.read (Boundary.homogeneous bc) h (unitVec n j)
        ((i : ℤ) + s.offsets[l]) = 0 := fun l => by
    rw [read_unitVec_offBand bc hper hos h i j _ (hs l).1 (hs l).2 hoff, mul_zero]
  rw [Finset.sum_eq_zero fun l _ => this l, zero_div]

/-- The band data of a three-point stencil is the matrix (non-periodic, offsets in `{-1, 0, 1}`).
Proof: routine (`tridiagonal_get_of_ne_periodic` reads the band off `toMatrix_get_matEntryAt`;
off the band `toMatrix_get_offBand`). -/
theorem Stencil.tridiagonal_eq_toMatrix {n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ 3)
    (bc : Boundary ℝ) (h : ℝ) (hbc : bc ≠ .oneSided) (hper : bc ≠ .periodic)
    (hs : ∀ j : Fin 3, -1 ≤ s.offsets[j] ∧ s.offsets[j] ≤ 1) :
    Tensor.matrixEquiv (K := ℝ) (s.toMatrix bc h n) =
      Matrix.of fun i j : Fin n =>
        (if i = j then (s.tridiagonal bc h n).2.1[i] else 0) +
        (if (j : ℕ) + 1 = i then (s.tridiagonal bc h n).1[i] else 0) +
        (if (i : ℕ) + 1 = j then (s.tridiagonal bc h n).2.2[i] else 0) := by
  ext i j
  have hM : Tensor.matrixEquiv (K := ℝ) (s.toMatrix bc h n) i j = (s.toMatrix bc h n)[i, j] := rfl
  rw [hM, Matrix.of_apply]
  obtain ⟨hlo, hdi, hup⟩ := tridiagonal_get_of_ne_periodic s bc hper h n i
  have hlo' : (s.tridiagonal bc h n).1[i] =
      (if (i : ℕ) = 0 then 0 else matEntryAt s bc h n i ((i : ℕ) - 1)) := hlo
  have hdi' : (s.tridiagonal bc h n).2.1[i] = matEntryAt s bc h n i i := hdi
  have hup' : (s.tridiagonal bc h n).2.2[i] =
      (if (i : ℕ) + 1 = n then 0 else matEntryAt s bc h n i ((i : ℕ) + 1)) := hup
  have hi := i.2
  have hj := j.2
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ ((i : ℕ) + 1 = i) := by omega
    simp only [h1, ↓reduceIte, add_zero]
    rw [hdi']
    exact Stencil.toMatrix_get_matEntryAt s bc h n i i
  · by_cases hlow : (j : ℕ) + 1 = i
    · have h1 : ¬ ((i : ℕ) + 1 = j) := by omega
      have h2 : (i : ℕ) ≠ 0 := by omega
      have hj' : j = ⟨(i : ℕ) - 1, by omega⟩ := Fin.ext (by simp only; omega)
      simp only [hij, hlow, h1, ↓reduceIte, zero_add, add_zero]
      rw [hlo', hj']
      simp only [h2, ↓reduceIte]
      exact Stencil.toMatrix_get_matEntryAt s bc h n i ⟨(i : ℕ) - 1, by omega⟩
    · by_cases hupp : (i : ℕ) + 1 = j
      · have h2 : (i : ℕ) + 1 ≠ n := by omega
        have hj' : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by simp only; omega)
        simp only [hij, hlow, hupp, ↓reduceIte, zero_add]
        rw [hup', hj']
        simp only [h2, ↓reduceIte]
        exact Stencil.toMatrix_get_matEntryAt s bc h n i ⟨(i : ℕ) + 1, by omega⟩
      · simp only [hij, hlow, hupp, ↓reduceIte, add_zero]
        refine Stencil.toMatrix_get_offBand s bc hper hbc h n hs i j ?_
        have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
        omega

/-! ### The periodic band -/

/-- The rotation `finRotate n` is `i ↦ (i + 1) mod n`.
Proof: routine (`coe_finRotate`). -/
theorem finRotate_val_int {n : ℕ} [NeZero n] (j : Fin n) :
    ((finRotate n j : Fin n) : ℤ) = ((j : ℤ) + 1) % (n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  rw [coe_finRotate]
  by_cases hj : j = Fin.last m
  · subst hj
    simp
  · have hjm : (j : ℕ) < m := by
      have := j.2
      have : (j : ℕ) ≠ m := fun e => hj (Fin.ext e)
      omega
    simp only [hj, ↓reduceIte]
    push_cast
    rw [Int.emod_eq_of_lt (by omega) (by omega)]

/-- `(i - 1) mod n = j` iff `i = (j + 1) mod n`, for `i, j < n`.
Proof: routine (`Int.ModEq`). -/
theorem emod_sub_one_iff {n : ℕ} (hn : 0 < n) (i j : ℕ) (hi : i < n) (hj : j < n) :
    ((i : ℤ) + -1) % (n : ℤ) = (j : ℤ) ↔ (i : ℤ) = ((j : ℤ) + 1) % (n : ℤ) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hi' : (i : ℤ) % n = i := Int.emod_eq_of_lt (by omega) (by omega)
  have hj' : (j : ℤ) % n = j := Int.emod_eq_of_lt (by omega) (by omega)
  constructor
  · intro e
    have h1 : Int.ModEq n ((i : ℤ) + -1) j := by unfold Int.ModEq; rw [e, hj']
    have h2 := h1.add_right 1
    unfold Int.ModEq at h2
    rw [show (i : ℤ) + -1 + 1 = i by ring, hi'] at h2
    exact h2
  · intro e
    have h1 : Int.ModEq n (i : ℤ) ((j : ℤ) + 1) := by unfold Int.ModEq; rw [hi']; exact e
    have h2 := h1.add_right (-1)
    unfold Int.ModEq at h2
    rw [show (j : ℤ) + 1 + -1 = j by ring, hj'] at h2
    exact h2

/-- The residue of `i + 0` is `j` iff `i = j`. Proof: routine. -/
theorem emod_add_zero_iff {n : ℕ} (i j : Fin n) :
    ((i : ℤ) + 0) % (n : ℤ) = (j : ℤ) ↔ i = j := by
  have hi := i.2
  rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega), Fin.ext_iff]
  constructor
  · intro e; exact_mod_cast e
  · intro e; exact_mod_cast e

/-- The residue of `i + 1` is `j` iff `j = finRotate n i`. Proof: routine. -/
theorem emod_add_one_iff {n : ℕ} [NeZero n] (i j : Fin n) :
    ((i : ℤ) + 1) % (n : ℤ) = (j : ℤ) ↔ j = finRotate n i := by
  rw [Fin.ext_iff, ← Int.natCast_inj, finRotate_val_int]
  exact eq_comm

/-- The residue of `i - 1` is `j` iff `j = (finRotate n).symm i`. Proof: routine. -/
theorem emod_sub_one_iff' {n : ℕ} [NeZero n] (i j : Fin n) :
    ((i : ℤ) + -1) % (n : ℤ) = (j : ℤ) ↔ j = (finRotate n).symm i := by
  rw [Equiv.eq_symm_apply, emod_sub_one_iff (Nat.pos_of_ne_zero (NeZero.ne n)) i j i.2 j.2,
    Fin.ext_iff, ← Int.natCast_inj, finRotate_val_int]
  exact eq_comm

/-- The periodic matrix: `toMatrix[i, j] = (∑ₗ wₗ [(i + oₗ) mod n = j]) / hᵐ`.
Proof: routine (`toMatrix_get`, `Stencil.apply_periodic` with the periodic indicator of `j`). -/
theorem Stencil.toMatrix_periodic_get {k n : ℕ} [NeZero n] (s : SciLeanReborn.FinDiff.Stencil ℝ k)
    (h : ℝ) (i j : Fin n) :
    (s.toMatrix .periodic h n)[i, j] =
      (∑ l : Fin k, s.weights[l] *
        (if ((i : ℤ) + s.offsets[l]) % (n : ℤ) = (j : ℤ) then 1 else 0)) / h ^ s.derivative := by
  rw [Stencil.toMatrix_get]
  show (s.apply .periodic h (unitVec n j))[i] = _
  rw [Stencil.apply_periodic s h (unitVec n j) (fun idx => if idx % (n : ℤ) = (j : ℤ) then 1 else 0)
    (fun idx => by simp only [Eq.symm Int.emod_eq_add_self_emod])
    (fun i' => by
      have hi' := i'.2
      rw [Tensor.getElem_eq_get, unitVec_get, Int.emod_eq_of_lt (by omega) (by omega)]
      have : ((i' : ℤ) = (j : ℤ)) ↔ i' = j := by rw [Fin.ext_iff]; exact_mod_cast Iff.rfl
      simp only [this])]

/-- The offset-class sum of `Impl.tridiagonal` is the sum of the weights with that offset.
Proof: routine (`forAllIn'_add_sum`). -/
theorem offsetWeight_eq (s : SciLeanReborn.FinDiff.Stencil ℝ 3) (o : ℤ) :
    Impl.FinDiff.Stencil.offsetWeight s o =
      ∑ l : Fin 3, if s.offsets[l] = o then s.weights[l] else 0 := by
  unfold Impl.FinDiff.Stencil.offsetWeight
  simp only [Id.run, pure, bind]
  refine (SciLeanReborn.Spec.Quad.forAllIn'_add_sum 3 _
    (fun l => if hl : l < 3 then (if s.offsets[l]'hl = o then s.weights.get ⟨l, hl⟩ else 0) else 0)
    _ ?_).trans ?_
  · intro l hl acc
    have hl' : l < 3 := (Std.Rco.mem_iff.mp hl).2
    simp only [hl', dite_true]
    split_ifs <;> simp
  · rw [Finset.sum_range, zero_add]
    simp only [Fin.is_lt, dite_true]
    rfl

/-- One term of the periodic sum, grouped by offset class: for `o ∈ {-1, 0, 1}`,
`w [(i + o) mod n = j]` is `w` in exactly one of the diagonal, the cyclic lower and the cyclic
upper class.
Proof: routine (`emod_add_zero_iff`, `emod_sub_one_iff'`, `emod_add_one_iff`). -/
theorem periodic_term {n : ℕ} [NeZero n] (i j : Fin n) (o : ℤ) (ho1 : -1 ≤ o) (ho2 : o ≤ 1)
    (w : ℝ) :
    w * (if ((i : ℤ) + o) % (n : ℤ) = (j : ℤ) then 1 else 0) =
      (if i = j then (if o = 0 then w else 0) else 0) +
        (if j = (finRotate n).symm i then (if o = -1 then w else 0) else 0) +
        (if j = finRotate n i then (if o = 1 then w else 0) else 0) := by
  rcases (by omega : o = -1 ∨ o = 0 ∨ o = 1) with rfl | rfl | rfl
  · simp only [emod_sub_one_iff']
    by_cases hj : j = (finRotate n).symm i <;> simp [hj]
  · simp only [emod_add_zero_iff]
    by_cases hj : i = j <;> simp [hj]
  · simp only [emod_add_one_iff]
    by_cases hj : j = finRotate n i <;> simp [hj]

/-- The band data of a three-point stencil is the matrix, periodic, in the cyclic format
(`n ≥ 1`, collisions at `n ≤ 2` included).
Proof: routine (`toMatrix_periodic_get`, the offset-class sums `offsetWeight_eq` and
`periodic_term` term by term). -/
theorem Stencil.tridiagonal_eq_toMatrix_periodic {n : ℕ} [NeZero n]
    (s : SciLeanReborn.FinDiff.Stencil ℝ 3) (h : ℝ)
    (hs : ∀ j : Fin 3, -1 ≤ s.offsets[j] ∧ s.offsets[j] ≤ 1) :
    Tensor.matrixEquiv (K := ℝ) (s.toMatrix .periodic h n) =
      Matrix.of fun i j : Fin n =>
        (if i = j then (s.tridiagonal .periodic h n).2.1[i] else 0) +
        (if j = (finRotate n).symm i then (s.tridiagonal .periodic h n).1[i] else 0) +
        (if j = finRotate n i then (s.tridiagonal .periodic h n).2.2[i] else 0) := by
  ext i j
  have hM : Tensor.matrixEquiv (K := ℝ) (s.toMatrix .periodic h n) i j =
      (s.toMatrix .periodic h n)[i, j] := rfl
  rw [hM, Matrix.of_apply, Stencil.toMatrix_periodic_get]
  have hlo : (s.tridiagonal .periodic h n).1[i] =
      Impl.FinDiff.Stencil.offsetWeight s (-1) / h ^ s.derivative := by
    show (Impl.FinDiff.Stencil.tridiagonal s .periodic h n).1[i] = _
    simp only [Impl.FinDiff.Stencil.tridiagonal, Tensor.getElem_ofFn]
  have hdi : (s.tridiagonal .periodic h n).2.1[i] =
      Impl.FinDiff.Stencil.offsetWeight s 0 / h ^ s.derivative := by
    show (Impl.FinDiff.Stencil.tridiagonal s .periodic h n).2.1[i] = _
    simp only [Impl.FinDiff.Stencil.tridiagonal, Tensor.getElem_ofFn]
  have hup : (s.tridiagonal .periodic h n).2.2[i] =
      Impl.FinDiff.Stencil.offsetWeight s 1 / h ^ s.derivative := by
    show (Impl.FinDiff.Stencil.tridiagonal s .periodic h n).2.2[i] = _
    simp only [Impl.FinDiff.Stencil.tridiagonal, Tensor.getElem_ofFn]
  rw [hlo, hdi, hup, offsetWeight_eq, offsetWeight_eq, offsetWeight_eq]
  have hnum : ∑ l : Fin 3, s.weights[l] *
      (if ((i : ℤ) + s.offsets[l]) % (n : ℤ) = (j : ℤ) then 1 else 0) =
      (if i = j then ∑ l : Fin 3, (if s.offsets[l] = 0 then s.weights[l] else 0) else 0) +
      (if j = (finRotate n).symm i then
        ∑ l : Fin 3, (if s.offsets[l] = -1 then s.weights[l] else 0) else 0) +
      (if j = finRotate n i then
        ∑ l : Fin 3, (if s.offsets[l] = 1 then s.weights[l] else 0) else 0) := by
    simp only [periodic_term i j _ (hs _).1 (hs _).2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 2
    · by_cases hij : i = j <;> simp [hij]
    · by_cases hij : j = (finRotate n).symm i <;> simp [hij]
    · by_cases hij : j = finRotate n i <;> simp [hij]
  rw [hnum, add_div, add_div]
  congr 2 <;> split_ifs <;> simp

end SciLeanReborn.Spec.FinDiff
