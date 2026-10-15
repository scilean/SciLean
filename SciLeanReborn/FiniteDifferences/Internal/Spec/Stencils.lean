module

public import SciLeanReborn.FiniteDifferences.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Tridiagonal
public import SciLeanReborn.Quadrature.Internal.Spec.Rule

/-!
# Spec: stencils on grid data at `ℝ`

What `Stencil.applyInPlace` computes, through one entry formula (statements about the grid
functions of Phase 4 reuse it).

* `writeLoop_get`: the write loop of `applyInPlace` (one `set` per index, the value depending on
  the index only): entry `i` of the result is the value written at `i`, whatever the buffer was.
* `reach_ge`, `reach_le`: the reach of the offsets bounds every offset, and is bounded by any
  common bound.
* `read_of_mem`, `read_periodic`: the ghost values are `u[idx]` in range, and for `periodic` the
  value of any periodic extension.
* `interiorSum_eq`, `ghostSum_eq`: the sum loops are `∑ⱼ wⱼ u_{i + oⱼ}`, with `getIn` and `read`.
* `entry`, `applyInPlace_get`: the entry `i` of `applyInPlace` is `entry s bc h u i`
  (`nodeSum / h ^ derivative`), independent of `dst`.
* `entry_of_ne_oneSided`, `entry_of_fits`: `entry` as a sum over `read` for every boundary except
  `oneSided`, and as a sum over the grid at the nodes whose stencil fits, for every boundary.
* `Stencil.applyInPlace_get_of_ne_oneSided`, `Stencil.applyInPlace_get_interior`: the general
  entry formula, stated on `applyInPlace` (Phase 4 reuses them for `toMatrix` and the kernels).
* `Stencil.apply_periodic`, `Stencil.applyInPlace_eq_apply`, `Stencil.apply_interior`: the
  statements of `StencilsSpec.lean`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result forAllIn'_inv forAllIn'_rco_mprod)
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (get_set_self get_set_of_ne)

/-! ### The write loop -/

/-- A `for_all_fast` loop over `0...n` that writes `F j` at `j` returns the tensor whose entry `i`
is `F i`, whatever the initial `dst` was.
Proof: routine (`forAllIn'_rco_result`; the entries `< k` are written after `k` passes). -/
theorem writeLoop_get {n : ℕ} {X : Type} {nX : ℕ} [HasDefaultFlatRepr X (Vector ℝ)]
    [HasFlatRepr X (Vector ℝ) nX] (F : ℕ → X) (dst : X^[n]) (i : Fin n) :
    (Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) dst
      (fun j hj d => d.set ⟨j, (Std.Rco.mem_iff.mp hj).2⟩ (F j))).get i = F i := by
  refine forAllIn'_rco_result (Q := fun d : X^[n] => d.get i = F i) 0 n (Nat.zero_le _) dst _
    (fun k d => ∀ j : Fin n, (j : ℕ) < k → d.get j = F j) ?_ ?_ ?_
  · intro j hj
    omega
  · intro k hk d hd j hj
    by_cases hjk : (j : ℕ) = k
    · have : j = ⟨k, (Std.Rco.mem_iff.mp hk).2⟩ := Fin.ext hjk
      subst this
      rw [get_set_self, hjk]
    · rw [get_set_of_ne _ _ (by intro e; apply hjk; rw [← e])]
      exact hd j (by omega)
  · intro d hd
    exact hd i i.2

/-! ### The reach of the offsets -/

/-- The reach is at least every offset.
Proof: routine (loop invariant: the first `m` offsets are bounded by the state). -/
theorem reach_ge {k : ℕ} (offsets : Vector ℤ k) (j : Fin k) :
    (-offsets[j]).toNat ≤ (Stencil.reach offsets).1 ∧
      offsets[j].toNat ≤ (Stencil.reach offsets).2 := by
  unfold Stencil.reach
  simp only [Id.run, pure, bind]
  rw [forAllIn'_rco_mprod]
  refine forAllIn'_rco_result (Q := fun s : MProd ℕ ℕ => (-offsets[j]).toNat ≤ s.fst ∧
      offsets[j].toNat ≤ s.snd) 0 k (Nat.zero_le _) _ _
    (fun m s => ∀ i : Fin k, (i : ℕ) < m → (-offsets[i]).toNat ≤ s.fst ∧
      offsets[i].toNat ≤ s.snd) ?_ ?_ ?_
  · intro i hi
    omega
  · intro m hm s hs i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact ⟨(hs i h).1.trans (le_max_left _ _), (hs i h).2.trans (le_max_left _ _)⟩
    · rcases i with ⟨i, hik⟩
      simp only at h
      subst h
      exact ⟨le_max_right _ _, le_max_right _ _⟩
  · intro s hs
    exact hs j j.2

/-- The reach is at most any common bound of the offsets.
Proof: routine (`forAllIn'_inv`: both bounds are kept by every pass). -/
theorem reach_le {k : ℕ} (offsets : Vector ℤ k) (a b : ℕ)
    (ha : ∀ j : Fin k, (-offsets[j]).toNat ≤ a) (hb : ∀ j : Fin k, offsets[j].toNat ≤ b) :
    (Stencil.reach offsets).1 ≤ a ∧ (Stencil.reach offsets).2 ≤ b := by
  unfold Stencil.reach
  simp only [Id.run, pure, bind]
  rw [forAllIn'_rco_mprod]
  refine forAllIn'_rco_result (Q := fun s : MProd ℕ ℕ => s.fst ≤ a ∧ s.snd ≤ b) 0 k
    (Nat.zero_le _) _ _ (fun _ s => s.fst ≤ a ∧ s.snd ≤ b) ⟨Nat.zero_le _, Nat.zero_le _⟩ ?_
    fun s hs => hs
  intro m hm s hs
  have hmk : m < k := (Std.Rco.mem_iff.mp hm).2
  exact ⟨max_le hs.1 (ha ⟨m, hmk⟩), max_le hs.2 (hb ⟨m, hmk⟩)⟩

/-! ### Reading grid data -/

/-- `getIn` at a node of the grid is the entry.
Proof: routine. -/
theorem getIn_fin {n : ℕ} (u : ℝ^[n]) (j : Fin n) : Stencil.getIn u (j : ℤ) = u.get j := by
  unfold Stencil.getIn
  have h : (0 : ℤ) ≤ j ∧ (j : ℤ) < n := ⟨Int.natCast_nonneg _, by exact_mod_cast j.2⟩
  simp only [h, and_self, dite_true]
  congr 1

/-- In range, `read` is `getIn`, whatever the boundary treatment.
Proof: routine. -/
theorem read_of_inRange {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (idx : ℤ) (hlo : 0 ≤ idx)
    (hhi : idx < n) : Stencil.read bc h u idx = Stencil.getIn u idx := by
  unfold Stencil.read
  have hn : n ≠ 0 := by omega
  simp [hn, hlo, hhi]

/-- In range, `read` is the grid value `u[j]`.
Proof: routine (`read_of_inRange`, `getIn_fin`). -/
theorem read_fin {n : ℕ} (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (j : Fin n) :
    Stencil.read bc h u (j : ℤ) = u.get j := by
  rw [read_of_inRange bc h u _ (Int.natCast_nonneg _) (by exact_mod_cast j.2), getIn_fin]

/-- A function `v` with `v (i + n) = v i` has `v (a + q n) = v a` for every integer `q`.
Proof: routine (induction on `q`). -/
theorem periodic_add_mul {n : ℕ} (v : ℤ → ℝ) (hv : ∀ i : ℤ, v (i + n) = v i) (q a : ℤ) :
    v (a + q * n) = v a := by
  induction q using Int.induction_on generalizing a with
  | zero => simp
  | succ q ih =>
    rw [show a + ((q : ℤ) + 1) * n = (a + q * n) + n by ring, hv, ih]
  | pred q ih =>
    have h := hv (a + (-(q : ℤ) - 1) * n)
    rw [show a + (-(q : ℤ) - 1) * n + n = a + (-(q : ℤ)) * n by ring, ih] at h
    exact h.symm

/-- On the periodic boundary `read` is the periodic extension: for `v` with `v (i + n) = v i` and
`u[i] = v i`, `read .periodic h u idx = v idx`, for every integer index (`0 < n`).
Proof: routine (the remainder `idx mod n` is in range, and `v` is `n`-periodic). -/
theorem read_periodic {n : ℕ} (hn : 0 < n) (h : ℝ) (u : ℝ^[n]) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, u.get i = v i) (idx : ℤ) :
    Stencil.read .periodic h u idx = v idx := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmod : Stencil.getIn u (idx % n) = v idx := by
    have h0 : 0 ≤ idx % n := Int.emod_nonneg _ hn'.ne'
    have h1 : idx % n < n := Int.emod_lt_of_pos _ hn'
    have e : idx % n = (((⟨(idx % n).toNat, by omega⟩ : Fin n) : ℕ) : ℤ) := by
      simp only; omega
    rw [e, getIn_fin, hu, ← e]
    have := periodic_add_mul v hv (idx / n) (idx % n)
    rw [show idx % n + idx / n * n = idx by have := Int.emod_add_mul_ediv idx n; linarith] at this
    exact this.symm
  unfold Stencil.read
  simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
  by_cases hin : 0 ≤ idx ∧ idx < n
  · simp only [hin, and_self, ↓reduceIte]
    rw [← hmod, Int.emod_eq_of_lt hin.1 hin.2]
  · simp only [hin, ↓reduceIte]
    exact hmod

/-! ### The sum loops -/

/-- The interior sum is `∑ⱼ wⱼ u_{i + oⱼ}`, `u` read directly.
Proof: routine (`forAllIn'_add_sum`). -/
theorem interiorSum_eq {k n : ℕ} (s : Stencil ℝ k) (u : ℝ^[n]) (i : ℕ) :
    Stencil.interiorSum s u i =
      ∑ j : Fin k, s.weights.get j * Stencil.getIn u ((i : ℤ) + s.offsets[j]) := by
  unfold Stencil.interiorSum
  simp only [Id.run, pure, bind]
  refine (SciLeanReborn.Spec.Quad.forAllIn'_add_sum k _ (fun j => if h : j < k then
      s.weights.get ⟨j, h⟩ * Stencil.getIn u ((i : ℤ) + s.offsets[j]'h) else 0) _ ?_).trans ?_
  · intro j hj acc
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
  · rw [Finset.sum_range, zero_add]
    simp only [Fin.is_lt, dite_true]
    rfl

/-- The boundary sum is `∑ⱼ wⱼ read bc h u (i + oⱼ)`.
Proof: routine (`forAllIn'_add_sum`). -/
theorem ghostSum_eq {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (i : ℕ) :
    Stencil.ghostSum s bc h u i =
      ∑ j : Fin k, s.weights.get j * Stencil.read bc h u ((i : ℤ) + s.offsets[j]) := by
  unfold Stencil.ghostSum
  simp only [Id.run, pure, bind]
  refine (SciLeanReborn.Spec.Quad.forAllIn'_add_sum k _ (fun j => if hj : j < k then
      s.weights.get ⟨j, hj⟩ * Stencil.read bc h u ((i : ℤ) + s.offsets[j]'hj) else 0) _ ?_).trans ?_
  · intro j hj acc
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
  · rw [Finset.sum_range, zero_add]
    simp only [Fin.is_lt, dite_true]
    rfl

/-! ### The entry formula -/

/-- The value written at the node `i` by `applyInPlace`: the `nodeSum` with the precomputed
`oneSided` weights, divided by `h ^ derivative`. -/
noncomputable def entry {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n])
    (i : ℕ) : ℝ :=
  let lr : ℕ × ℕ := Stencil.reach s.offsets
  let os : Bool := Stencil.isOneSided bc
  let nl : ℕ := if os then min n lr.1 else 0
  let nr : ℕ := if os then min (n - nl) lr.2 else 0
  let W : ℝ^[(nl + nr) * min k n] := Stencil.boundaryWeights s n nl nr
  Stencil.nodeSum s bc h u lr os nl nr W i / h ^ s.derivative

/-- Entry `i` of `applyInPlace` is `entry s bc h u i`, whatever `dst` was: the old contents of
`dst` are never read.
Proof: routine (`writeLoop_get`). -/
theorem applyInPlace_get {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u dst : ℝ^[n])
    (i : Fin n) : (Impl.FinDiff.Stencil.applyInPlace s bc h u dst).get i = entry s bc h u i := by
  exact writeLoop_get (fun j => entry s bc h u j) dst i

/-- At a node `i < n` whose stencil fits the grid (`0 ≤ i + oⱼ < n` for all `j`), `entry` is the
sum with `u` read directly, for every boundary treatment (also `oneSided`).
Proof: routine (`reach_le` makes the node interior, then `interiorSum_eq`). -/
theorem entry_of_fits {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n])
    (i : ℕ) (hin : i < n)
    (hfit : ∀ j : Fin k, 0 ≤ (i : ℤ) + s.offsets[j] ∧ (i : ℤ) + s.offsets[j] < n) :
    entry s bc h u i =
      (∑ j : Fin k, s.weights.get j * Stencil.getIn u ((i : ℤ) + s.offsets[j])) /
        h ^ s.derivative := by
  have hr := reach_le s.offsets i (n - 1 - i)
    (fun j => by have := hfit j; omega) (fun j => by have := hfit j; omega)
  have hcond : ((Stencil.reach s.offsets).1 ≤ i && i + (Stencil.reach s.offsets).2 < n) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold entry
  dsimp only
  unfold Stencil.nodeSum
  simp only [hcond, ↓reduceIte]
  rw [interiorSum_eq]

/-- For a boundary other than `oneSided`, `entry` is the sum of the ghost values `read`, at every
node `i < n` (interior nodes read the grid directly, which is `read` in range).
Proof: routine (`reach_ge` shows that an interior node reads in range, `ghostSum_eq`). -/
theorem entry_of_ne_oneSided {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (hbc : bc ≠ .oneSided)
    (h : ℝ) (u : ℝ^[n]) (i : ℕ) (hin : i < n) :
    entry s bc h u i =
      (∑ j : Fin k, s.weights.get j * Stencil.read bc h u ((i : ℤ) + s.offsets[j])) /
        h ^ s.derivative := by
  have hos : Stencil.isOneSided bc = false := by
    cases bc <;> simp_all [Stencil.isOneSided]
  unfold entry
  dsimp only
  rw [hos]
  unfold Stencil.nodeSum
  by_cases hc : ((Stencil.reach s.offsets).1 ≤ i && i + (Stencil.reach s.offsets).2 < n) = true
  · simp only [hc, ↓reduceIte]
    rw [interiorSum_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := reach_ge s.offsets j
    rw [read_of_inRange bc h u _ (by omega) (by omega)]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [ghostSum_eq]

/-! ### The statements -/

/-- The general entry formula for every boundary except `oneSided`: entry `i` of `applyInPlace`
is `(∑ⱼ wⱼ read bc h u (i + oⱼ)) / h ^ derivative`, with the ghost values of `read`, whatever
`dst` was.
Proof: routine (`applyInPlace_get`, `entry_of_ne_oneSided`). -/
theorem Stencil.applyInPlace_get_of_ne_oneSided {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ)
    (hbc : bc ≠ .oneSided) (h : ℝ) (u dst : ℝ^[n]) (i : Fin n) :
    (Impl.FinDiff.Stencil.applyInPlace s bc h u dst)[i] =
      (∑ j : Fin k, s.weights[j] * Impl.FinDiff.Stencil.read bc h u ((i : ℤ) + s.offsets[j])) /
        h ^ s.derivative := by
  simp only [Tensor.getElem_eq_get]
  rw [applyInPlace_get, entry_of_ne_oneSided s bc hbc h u i i.2]

/-- At a node whose stencil fits the grid, every boundary treatment (also `oneSided`) reads only
grid values: entry `i` of `applyInPlace` is `(∑ⱼ wⱼ u[j l]) / h ^ derivative` for any `j l : Fin n`
with `j l = i + oₗ`.
Proof: routine (`applyInPlace_get`, `entry_of_fits`, `getIn_fin`). -/
theorem Stencil.applyInPlace_get_interior {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u dst : ℝ^[n]) (i : Fin n) (j : Fin k → Fin n)
    (hj : ∀ l, ((j l : Fin n) : ℤ) = (i : ℤ) + s.offsets[l]) :
    (Impl.FinDiff.Stencil.applyInPlace s bc h u dst)[i] =
      (∑ l : Fin k, s.weights[l] * u[j l]) / h ^ s.derivative := by
  simp only [Tensor.getElem_eq_get]
  rw [applyInPlace_get, entry_of_fits s bc h u i i.2
    (fun l => by rw [← hj l]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast (j l).2⟩)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hj l, getIn_fin]

/-- With the periodic boundary, `apply` is the convolution sum on the periodic extension.
Proof: routine (`applyInPlace_get_of_ne_oneSided`, `read_periodic`). -/
theorem Stencil.apply_periodic {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k) (h : ℝ)
    (u : ℝ^[n]) (v : ℤ → ℝ) (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, u[i] = v i)
    (i : Fin n) :
    (s.apply .periodic h u)[i] =
      (∑ j : Fin k, s.weights[j] * v ((i : ℤ) + s.offsets[j])) / h ^ s.derivative := by
  show (Impl.FinDiff.Stencil.applyInPlace s .periodic h u 0)[i] = _
  rw [Stencil.applyInPlace_get_of_ne_oneSided s .periodic (by intro e; cases e) h u 0 i]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [read_periodic i.pos h u v hv (fun i => by simpa [Tensor.getElem_eq_get] using hu i)]

/-- The pure variant is the in-place one run into a fresh buffer: the result does not depend on
the buffer `dst`.
Proof: routine (`applyInPlace_get`: entry `i` is `entry s bc h u i`, never reading `dst`). -/
theorem Stencil.applyInPlace_eq_apply {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (h : ℝ) (u dst : ℝ^[n]) : s.applyInPlace bc h u dst = s.apply bc h u := by
  refine Tensor.ext fun i => ?_
  show (Impl.FinDiff.Stencil.applyInPlace s bc h u dst)[i] =
    (Impl.FinDiff.Stencil.applyInPlace s bc h u 0)[i]
  simp only [Tensor.getElem_eq_get, applyInPlace_get]

/-- At an interior node `apply` reads only grid values, for every boundary treatment.
Proof: routine (`applyInPlace_get_interior`). -/
theorem Stencil.apply_interior {k n : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k)
    (bc : Boundary ℝ) (h : ℝ) (u : ℝ^[n]) (i : Fin n) (j : Fin k → Fin n)
    (hj : ∀ l, ((j l : Fin n) : ℤ) = (i : ℤ) + s.offsets[l]) :
    (s.apply bc h u)[i] = (∑ l, s.weights[l] * u[j l]) / h ^ s.derivative :=
  Stencil.applyInPlace_get_interior s bc h u 0 i j hj

end SciLeanReborn.Spec.FinDiff
