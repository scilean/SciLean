module

public import SciLeanReborn.FiniteDifferences.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Fornberg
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
* `Stencil.applyAt_eq`: `applyAt` at `ℝ` is `(∑ⱼ wⱼ f (x + oⱼ h)) / h ^ derivative`.
* `Stencil.uniform_offsets`, `Stencil.uniform_derivative`, `Stencil.uniform_weights`: the fields
  of `Stencil.uniform` at `ℝ`; for distinct offsets the weights are `fornbergWeights` at `0`.
* `Stencil.uniform_applyAt_poly`: a `uniform` stencil is exact on polynomials of degree `< k`
  (the statement of `StencilsSpec.lean`, from `truncationError_fornbergWeights_poly`).
* `Stencil.uniform_applyAt_error`: the Taylor bound of a `uniform` stencil (the statement of
  `StencilsSpec.lean`, from `truncationError_le_of_moments`).
* `Stencil.uniform_weights_eq_of_moments`, `Stencil.applyAt_uniform_of_moments`: weights that
  satisfy the moment equations on distinct offsets are the weights of `Stencil.uniform`, and the
  `applyAt` of a `uniform` stencil with another `order` is their sum.
* `Stencil.forward1_applyAt`, …, `Stencil.secondCentral4_applyAt`: the closed forms of the eight
  named stencils (the statements of `StencilsSpec.lean`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff
open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_rco_result forAllIn'_inv forAllIn'_rco_mprod)
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (forAllIn'_rco_result₃)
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
  let W : ℝ^[(nl + nr) * Stencil.windowWidth s n] := Stencil.boundaryWeights s n nl nr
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

/-! ### Fornberg's recursion: the mirror -/

section Fornberg

open SciLeanReborn.Theory.FinDiff (fornbergWeights fornbergRec fornbergWeights_moments
  fornbergWeights_unique)
open SciLeanReborn.Theory.FinDiff.Fornberg (loop setEntry node)

variable {k m : ℕ}

/-- The flat table `T` of the Impl is the function `C` on the entries `j < k`, `d ≤ m`. -/
def TableRel (T : ℝ^[k * (m + 1)]) (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ (j d : ℕ) (hj : j < k) (hd : d ≤ m), T.get (Impl.FinDiff.tableIdx k m j d hj hd) = C j d

/-- Distinct entries have distinct flat indices.
Proof: routine (`Nat.mul_add_div`, `Nat.mul_add_mod`). -/
theorem tableIdx_inj {j d j' d' : ℕ} (hj : j < k) (hd : d ≤ m) (hj' : j' < k) (hd' : d' ≤ m)
    (h : Impl.FinDiff.tableIdx k m j d hj hd = Impl.FinDiff.tableIdx k m j' d' hj' hd') :
    j = j' ∧ d = d' := by
  have h' : j * (m + 1) + d = j' * (m + 1) + d' := congrArg Fin.val h
  have e1 : (j * (m + 1) + d) / (m + 1) = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; simp
  have e2 : (j' * (m + 1) + d') / (m + 1) = j' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; simp
  have hjj : j = j' := by rw [← e1, ← e2, h']
  subst hjj
  exact ⟨rfl, by omega⟩

/-- Writing the entry `(j, d)` on both sides keeps `TableRel` (the written values are equal).
Proof: routine (`get_set_self`, `get_set_of_ne`, `tableIdx_inj`). -/
theorem TableRel.set {T : ℝ^[k * (m + 1)]} {C : ℕ → ℕ → ℝ} (h : TableRel T C) (j d : ℕ)
    (hj : j < k) (hd : d ≤ m) {v v' : ℝ} (hv : v = v') :
    TableRel (T.set (Impl.FinDiff.tableIdx k m j d hj hd) v) (setEntry C j d v') := by
  intro j' d' hj' hd'
  unfold setEntry
  by_cases hc : j' = j ∧ d' = d
  · obtain ⟨rfl, rfl⟩ := hc
    rw [get_set_self, ite_eq_left ⟨rfl, rfl⟩, hv]
  · rw [get_set_of_ne _ _ (fun e => hc (by
      have := tableIdx_inj hj hd hj' hd' e
      exact ⟨this.1.symm, this.2.symm⟩)), ite_eq_right hc, h j' d' hj' hd']

/-- A `for_all_fast` loop over `0...n` whose pass `r` preserves `TableRel` against the pass `g r` of
`loop` preserves it.
Proof: routine (`forAllIn'_rco_result`). -/
theorem rel_loop (n : ℕ) (T : ℝ^[k * (m + 1)]) (C : ℕ → ℕ → ℝ)
    (body : (a : ℕ) → a ∈ (0...n : Std.Rco ℕ) → ℝ^[k * (m + 1)] → ℝ^[k * (m + 1)])
    (g : ℕ → (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ)) (h0 : TableRel T C)
    (hstep : ∀ r (hr : r ∈ (0...n : Std.Rco ℕ)) T' C', TableRel T' C' →
      TableRel (body r hr T') (g r C')) :
    TableRel (Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) T body) (loop g C n) := by
  refine forAllIn'_rco_result (Q := fun T' => TableRel T' (loop g C n)) 0 n (Nat.zero_le _) T body
    (fun r T' => TableRel T' (loop g C r)) h0 ?_ fun T' hT' => hT'
  intro r hr T' hT'
  exact hstep r hr T' _ hT'

/-- A `for_all_fast` loop over `0...n` with a single mutable variable is the mirror `loop`.
Proof: routine (`forAllIn'_rco_result`). -/
theorem forAllIn'_eq_loop {β : Type} (n : ℕ) (init : β) (g : ℕ → β → β)
    (body : (a : ℕ) → a ∈ (0...n : Std.Rco ℕ) → β → β) (hbody : ∀ a ha s, body a ha s = g a s) :
    Meta.ForAll.ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) init body = loop g init n := by
  refine forAllIn'_rco_result (Q := fun s => s = loop g init n) 0 n (Nat.zero_le _) init body
    (fun r s => s = loop g init r) rfl ?_ fun s hs => hs
  intro r hr s hs
  rw [hbody, hs]
  rfl

/-- The nodes of `Fornberg` at `ℝ`: `node x l = x ⟨l, _⟩` below `k`.
Proof: routine. -/
theorem node_of_lt (x : Fin k → ℝ) (l : ℕ) (hl : l < k) : node x l = x ⟨l, hl⟩ := by
  simp [node, hl]

/-- The product loop of the Impl is `Fornberg.prodDiff` on the nodes read as `Fin k → ℝ`.
Proof: routine (`forAllIn'_eq_loop`). -/
theorem prodDiff_real (nodes : ℝ^[k]) (i : ℕ) (hi : i < k) :
    Impl.FinDiff.prodDiff nodes i hi =
      Theory.FinDiff.Fornberg.prodDiff (fun j : Fin k => nodes.get j) i := by
  unfold Impl.FinDiff.prodDiff Theory.FinDiff.Fornberg.prodDiff
  simp only [Id.run, pure, bind]
  refine (forAllIn'_eq_loop i _ (fun l p => p * (nodes.get ⟨i, hi⟩ - node (fun j : Fin k =>
    nodes.get j) l)) _ ?_).trans ?_
  · intro l hl p
    have hl' : l < i := (Std.Rco.mem_iff.mp hl).2
    rw [node_of_lt _ l (by omega)]
  · rw [node_of_lt _ i hi]

/-- The new row of the Impl is `Fornberg.newRow` on the table read as a function.
Proof: medium (`rel_loop`; the passes read the old row `i - 1`). -/
theorem newRow_rel (m i : ℕ) (hi : i < k) (c1 c2 c5 : ℝ) {T : ℝ^[k * (m + 1)]}
    {C : ℕ → ℕ → ℝ} (h : TableRel T C) :
    TableRel (Impl.FinDiff.newRow m i hi c1 c2 c5 T)
      (Theory.FinDiff.Fornberg.newRow m i c1 c2 c5 C) := by
  unfold Impl.FinDiff.newRow Theory.FinDiff.Fornberg.newRow
  simp only [Id.run, pure, bind]
  refine rel_loop _ _ _ _ _ h ?_
  intro r hr T' C' hT
  have hr' : r < min i m + 1 := (Std.Rco.mem_iff.mp hr).2
  refine hT.set i (min i m - r) hi (by omega) ?_
  rw [hT (i - 1) (min i m - r) (by omega) (by omega)]
  by_cases hd : 0 < min i m - r
  · simp only [hd, dite_true, ite_true, hT (i - 1) (min i m - r - 1) (by omega) (by omega)]
  · simp only [hd, dite_false, ite_false]

/-- The old row of the Impl is `Fornberg.oldRow` on the table read as a function.
Proof: medium (`rel_loop`). -/
theorem oldRow_rel (m i j : ℕ) (hj : j < k) (c4 c3 : ℝ) {T : ℝ^[k * (m + 1)]}
    {C : ℕ → ℕ → ℝ} (h : TableRel T C) :
    TableRel (Impl.FinDiff.oldRow m i j hj c4 c3 T)
      (Theory.FinDiff.Fornberg.oldRow m i j c4 c3 C) := by
  unfold Impl.FinDiff.oldRow Theory.FinDiff.Fornberg.oldRow
  simp only [Id.run, pure, bind]
  refine rel_loop _ _ _ _ _ h ?_
  intro r hr T' C' hT
  have hr' : r < min i m + 1 := (Std.Rco.mem_iff.mp hr).2
  refine hT.set j (min i m - r) hj (by omega) ?_
  rw [hT j (min i m - r) hj (by omega)]
  by_cases hd : 0 < min i m - r
  · simp only [hd, dite_true, ite_true, hT j (min i m - r - 1) hj (by omega)]
  · simp only [hd, dite_false, ite_false]

/-- One node step of the Impl is `Fornberg.nodeStep`: the new table is related, and the new
`c1` and `c4` are equal.
Proof: medium (`prodDiff_real`, `newRow_rel`, `rel_loop` over the old rows with `oldRow_rel`). -/
theorem nodeStep_rel (nodes : ℝ^[k]) (x₀ : ℝ) (m i : ℕ) (hi : i < k) {T : ℝ^[k * (m + 1)]}
    {C : ℕ → ℕ → ℝ} (c1 c5 : ℝ) (h : TableRel T C) :
    TableRel (Impl.FinDiff.nodeStep nodes x₀ m i hi T c1 c5).1
        (Theory.FinDiff.Fornberg.nodeStep (fun j : Fin k => nodes.get j) x₀ m i C c1 c5).1 ∧
      (Impl.FinDiff.nodeStep nodes x₀ m i hi T c1 c5).2.1 =
        (Theory.FinDiff.Fornberg.nodeStep (fun j : Fin k => nodes.get j) x₀ m i C c1 c5).2.1 ∧
      (Impl.FinDiff.nodeStep nodes x₀ m i hi T c1 c5).2.2 =
        (Theory.FinDiff.Fornberg.nodeStep (fun j : Fin k => nodes.get j) x₀ m i C c1 c5).2.2 := by
  unfold Impl.FinDiff.nodeStep Theory.FinDiff.Fornberg.nodeStep
  simp only [Id.run, pure, bind, prodDiff_real, node_of_lt _ i hi]
  refine ⟨?_, trivial, trivial⟩
  refine rel_loop _ _ _ _ _ (newRow_rel m i hi _ _ _ h) ?_
  intro r hr T' C' hT
  have hr' : r < i := (Std.Rco.mem_iff.mp hr).2
  rw [node_of_lt _ r (by omega)]
  exact oldRow_rel m i r (by omega) _ _ hT

/-- The table of the Impl is `Fornberg.table` read as a function.
Proof: medium (the loop over the nodes `1 … k - 1` keeps the relation, `nodeStep_rel`). -/
theorem table_rel (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) :
    TableRel (Impl.FinDiff.table nodes x₀ m)
      (Theory.FinDiff.Fornberg.table (fun j : Fin k => nodes.get j) x₀ m) := by
  by_cases hk : 0 < k
  · unfold Impl.FinDiff.table Theory.FinDiff.Fornberg.table
    simp only [hk, Id.run, pure, bind, dite_true, ite_true]
    refine forAllIn'_rco_result₃ (Q := fun s : MProd (ℝ^[k * (m + 1)]) (MProd ℝ ℝ) =>
      TableRel s.fst (loop (fun r s => Theory.FinDiff.Fornberg.nodeStep
        (fun j : Fin k => nodes.get j) x₀ m (r + 1) s.1 s.2.1 s.2.2)
        (setEntry 0 0 0 1, 1, node (fun j : Fin k => nodes.get j) 0 - x₀) (k - 1)).1) 1 k
      (by omega) _ _
      (fun k' s => TableRel s.fst (loop (fun r s => Theory.FinDiff.Fornberg.nodeStep
          (fun j : Fin k => nodes.get j) x₀ m (r + 1) s.1 s.2.1 s.2.2)
          (setEntry 0 0 0 1, 1, node (fun j : Fin k => nodes.get j) 0 - x₀) (k' - 1)).1 ∧
        s.snd.fst = (loop (fun r s => Theory.FinDiff.Fornberg.nodeStep
          (fun j : Fin k => nodes.get j) x₀ m (r + 1) s.1 s.2.1 s.2.2)
          (setEntry 0 0 0 1, 1, node (fun j : Fin k => nodes.get j) 0 - x₀) (k' - 1)).2.1 ∧
        s.snd.snd = (loop (fun r s => Theory.FinDiff.Fornberg.nodeStep
          (fun j : Fin k => nodes.get j) x₀ m (r + 1) s.1 s.2.1 s.2.2)
          (setEntry 0 0 0 1, 1, node (fun j : Fin k => nodes.get j) 0 - x₀) (k' - 1)).2.2)
      ?_ ?_ fun s hs => hs.1
    · have h0 : TableRel (0 : ℝ^[k * (m + 1)]) (0 : ℕ → ℕ → ℝ) := by
        intro j d hj hd
        rw [← Tensor.getElem_eq_get]
        exact Tensor.getElem_zero _
      refine ⟨h0.set 0 0 hk (Nat.zero_le _) rfl, rfl, ?_⟩
      show nodes.get ⟨0, hk⟩ - x₀ = node (fun j : Fin k => nodes.get j) 0 - x₀
      rw [node_of_lt _ 0 hk]
    · intro k' hk' s hs
      have hk1 : 1 ≤ k' := (Std.Rco.mem_iff.mp hk').1
      have hk2 : k' < k := (Std.Rco.mem_iff.mp hk').2
      obtain ⟨h1, h2, h3⟩ := hs
      rw [show k' + 1 - 1 = (k' - 1) + 1 by omega]
      simp only [loop, Nat.sub_add_cancel hk1]
      rw [← h2, ← h3]
      exact nodeStep_rel nodes x₀ m k' hk2 _ _ h1
  · have hk0 : ¬ 0 < k := hk
    unfold Impl.FinDiff.table Theory.FinDiff.Fornberg.table
    intro j d hj hd
    exact absurd hj (by omega)

end Fornberg

/-- At `ℝ` the Impl `fornberg` is the Theory mirror `fornbergRec`, entry by entry.
Proof: routine (`table_rel`; the short-circuit `k ≤ m` is the same on both sides). -/
theorem fornberg_real {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (j : Fin k) :
    (Impl.FinDiff.fornberg nodes x₀ m)[j] =
      Theory.FinDiff.fornbergRec (fun j : Fin k => nodes[j]) x₀ m j := by
  unfold Impl.FinDiff.fornberg Theory.FinDiff.fornbergRec
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte]
    exact Tensor.getElem_zero j
  · simp only [hkm, ↓reduceIte]
    rw [Tensor.getElem_ofFn]
    exact table_rel nodes x₀ m j.1 m j.2 le_rfl

/-- At `ℝ` and for distinct nodes, `fornberg` is the Vandermonde weights `fornbergWeights`.
Proof: routine (`fornberg_real`, `fornbergRec_eq_fornbergWeights`). -/
theorem fornberg_eq_fornbergWeights {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ)
    (hnodes : ∀ i j : Fin k, nodes[i] = nodes[j] → i = j) (j : Fin k) :
    (Impl.FinDiff.fornberg nodes x₀ m)[j] =
      Theory.FinDiff.fornbergWeights (fun j : Fin k => nodes[j]) x₀ m j := by
  rw [fornberg_real, Theory.FinDiff.fornbergRec_eq_fornbergWeights _
    (fun i j h => hnodes i j h) x₀ m]

/-- The `fornberg` weights satisfy the moment equations of the Vandermonde system (`_hm` is not
needed: for `m ≥ k` both sides vanish).
Proof: routine (`fornberg_eq_fornbergWeights`, `fornbergWeights_moments`). -/
theorem fornberg_moments {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (_hm : m < k)
    (hnodes : ∀ i j : Fin k, nodes[i] = nodes[j] → i = j) (q : Fin k) :
    ∑ j : Fin k, (Impl.FinDiff.fornberg nodes x₀ m)[j] * (nodes[j] - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0 := by
  simp only [fornberg_eq_fornbergWeights nodes x₀ m hnodes]
  exact Theory.FinDiff.fornbergWeights_moments (fun j : Fin k => nodes[j])
    (fun i j h => hnodes i j h) x₀ m q

/-- The weights are unique: any `w` satisfying the moment equations is `fornberg nodes x₀ m`.
Proof: routine (`fornbergWeights_unique`, `fornberg_eq_fornbergWeights`). -/
theorem fornberg_unique {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (_hm : m < k)
    (hnodes : ∀ i j : Fin k, nodes[i] = nodes[j] → i = j) (w : ℝ^[k])
    (hw : ∀ q : Fin k, ∑ j : Fin k, w[j] * (nodes[j] - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0) :
    w = Impl.FinDiff.fornberg nodes x₀ m := by
  refine Tensor.ext fun j => ?_
  rw [fornberg_eq_fornbergWeights nodes x₀ m hnodes]
  exact congrFun (Theory.FinDiff.fornbergWeights_unique (fun j : Fin k => nodes[j])
    (fun i j h => hnodes i j h) x₀ m (fun j : Fin k => w[j]) hw) j

/-! ### `applyAt` and `uniform` -/

/-- What `Stencil.applyAt` computes at `ℝ`: `(∑ⱼ wⱼ f (x + oⱼ h)) / h ^ derivative`.
Proof: routine (`forAllIn'_add_sum`). -/
theorem Stencil.applyAt_eq {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil ℝ k) (f : ℝ → ℝ)
    (x h : ℝ) :
    Impl.FinDiff.Stencil.applyAt s f x h =
      (∑ j : Fin k, s.weights.get j * f (x + (s.offsets[j] : ℝ) * h)) / h ^ s.derivative := by
  unfold Impl.FinDiff.Stencil.applyAt
  simp only [Id.run, pure, bind]
  congr 1
  refine (SciLeanReborn.Spec.Quad.forAllIn'_add_sum k _ (fun j => if hj : j < k then
      s.weights.get ⟨j, hj⟩ * f (x + (s.offsets[j]'hj : ℝ) * h) else 0) _ ?_).trans ?_
  · intro j hj acc
    have hj' : j < k := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true]
  · rw [Finset.sum_range, zero_add]
    simp only [Fin.is_lt, dite_true]
    rfl

/-- The offsets of `Stencil.uniform` are the given ones.
Proof: routine. -/
theorem Stencil.uniform_offsets {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) :
    (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k).offsets =
      offsets := rfl

/-- The derivative order of `Stencil.uniform` is `m`.
Proof: routine. -/
theorem Stencil.uniform_derivative {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) :
    (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k).derivative =
      m := rfl

/-- The weights of `Stencil.uniform` at `ℝ` are the Vandermonde weights `fornbergWeights` of the
offsets at `0` (for distinct offsets).
Proof: routine (`fornberg_eq_fornbergWeights`, the integer cast at `ℝ`). -/
theorem Stencil.uniform_weights {k : ℕ} (offsets : Vector ℤ k) (m : ℕ)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (j : Fin k) :
    (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k).weights.get j =
      Theory.FinDiff.fornbergWeights (fun j : Fin k => (offsets[j] : ℝ)) 0 m j := by
  have hnodes : ∀ i j : Fin k,
      (Tensor.ofFn fun j : Fin k => ((offsets[j] : ℤ) : ℝ) : ℝ^[k])[i] =
        (Tensor.ofFn fun j : Fin k => ((offsets[j] : ℤ) : ℝ) : ℝ^[k])[j] → i = j := by
    intro i j hij
    simp only [Tensor.getElem_ofFn] at hij
    exact hoff i j (Int.cast_injective hij)
  have h := fornberg_eq_fornbergWeights
    (Tensor.ofFn fun j : Fin k => ((offsets[j] : ℤ) : ℝ) : ℝ^[k]) 0 m hnodes j
  simp only [Tensor.getElem_ofFn] at h
  exact h

/-- A `uniform` stencil is exact on polynomials of degree `< k`: its `applyAt` is the `m`-th
derivative of the polynomial.
Proof: routine (`applyAt_eq`, `uniform_weights`, `truncationError_fornbergWeights_poly`). -/
theorem Stencil.uniform_applyAt_poly {k : ℕ} (offsets : Vector ℤ k) (m : ℕ)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (p : Polynomial ℝ)
    (hp : p.natDegree < k) (x h : ℝ) (hh : h ≠ 0) :
    Impl.FinDiff.Stencil.applyAt
        (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k)
        (fun y => p.eval y) x h = iteratedDeriv m (fun y => p.eval y) x := by
  have ho : Function.Injective (fun j : Fin k => offsets[j]) := fun i j hij => hoff i j hij
  have h0 := Theory.FinDiff.truncationError_fornbergWeights_poly (fun j : Fin k => offsets[j]) ho
    m p hp x h hh
  unfold Theory.FinDiff.truncationError at h0
  rw [Stencil.applyAt_eq, Stencil.uniform_derivative]
  simp only [Stencil.uniform_weights offsets m hoff, Stencil.uniform_offsets]
  exact sub_eq_zero.mp h0

/-- The Taylor bound of a `uniform` stencil at `ℝ`: for `m < k`, distinct offsets, `f` of class
`C ᵏ`, `|oⱼ| ≤ r`, `h > 0` and `|f⁽ᵏ⁾ y| ≤ M` on `|y - x| ≤ r h`,
`|applyAt f x h - f⁽ᵐ⁾ x| ≤ (∑ⱼ |wⱼ| |oⱼ|^k / k!) h^(k-m) M`.
Proof: routine (`applyAt_eq`, `uniform_weights`, `fornbergWeights_moments`,
`truncationError_le_of_moments`). -/
theorem Stencil.uniform_applyAt_error {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) (hmk : m < k)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (f : ℝ → ℝ)
    (hf : ContDiff ℝ k f) (x h r M : ℝ) (hh : 0 < h)
    (hr : ∀ j : Fin k, |(offsets[j] : ℝ)| ≤ r)
    (hM : ∀ y, |y - x| ≤ r * h → |iteratedDeriv k f y| ≤ M) :
    |Impl.FinDiff.Stencil.applyAt
        (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k) f x h -
        iteratedDeriv m f x| ≤
      (∑ j : Fin k,
          |(Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k).weights[j]| *
          |(offsets[j] : ℝ)| ^ k / (k.factorial : ℝ)) * h ^ (k - m) * M := by
  have ho : Function.Injective (fun j : Fin k => (offsets[j] : ℝ)) :=
    fun i j hij => hoff i j (Int.cast_injective hij)
  have h0 := Theory.FinDiff.truncationError_le_of_moments (fun j : Fin k => offsets[j])
    (Theory.FinDiff.fornbergWeights (fun j : Fin k => (offsets[j] : ℝ)) 0 m) m hmk
    (fun q => by
      simpa only [sub_zero] using
        Theory.FinDiff.fornbergWeights_moments (fun j : Fin k => (offsets[j] : ℝ)) ho 0 m q)
    f hf x h r M hh hr hM
  unfold Theory.FinDiff.truncationError at h0
  have hget : ∀ j : Fin k,
      (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k).weights[j] =
        (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k).weights.get j :=
    fun _ => rfl
  rw [Stencil.applyAt_eq, Stencil.uniform_derivative]
  simp only [hget, Stencil.uniform_weights offsets m hoff, Stencil.uniform_offsets]
  exact h0

/-! ### The named stencils -/

/-- Weights satisfying the moment equations on distinct offsets are the weights of
`Stencil.uniform offsets m` at `ℝ`.
Proof: routine (`uniform_weights` and `fornbergWeights_unique`). -/
theorem Stencil.uniform_weights_eq_of_moments {k : ℕ} (offsets : Vector ℤ k) (m : ℕ)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (w : Fin k → ℝ)
    (hw : ∀ q : Fin k, ∑ j : Fin k, w j * ((offsets[j] : ℝ) - 0) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0) (j : Fin k) :
    (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k).weights.get j =
      w j := by
  have ho : Function.Injective (fun j : Fin k => (offsets[j] : ℝ)) :=
    fun i j hij => hoff i j (Int.cast_injective hij)
  rw [Stencil.uniform_weights offsets m hoff j,
    ← congrFun (Theory.FinDiff.fornbergWeights_unique _ ho 0 m w hw) j]

/-- `applyAt` of a stencil built from `Stencil.uniform` (with another `order`) whose weights are
`w`: `(∑ⱼ wⱼ f (x + oⱼ h)) / h ^ m`.
Proof: routine (`applyAt_eq`, `uniform_weights_eq_of_moments`). -/
theorem Stencil.applyAt_uniform_of_moments {k : ℕ} (offsets : Vector ℤ k) (m : ℕ)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (w : Fin k → ℝ)
    (hw : ∀ q : Fin k, ∑ j : Fin k, w j * ((offsets[j] : ℝ) - 0) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0) (o : ℕ) (f : ℝ → ℝ) (x h : ℝ) :
    Impl.FinDiff.Stencil.applyAt
        { (Impl.FinDiff.Stencil.uniform offsets m : SciLeanReborn.FinDiff.Stencil ℝ k) with
          order := o } f x h =
      (∑ j : Fin k, w j * f (x + (offsets[j] : ℝ) * h)) / h ^ m := by
  rw [Stencil.applyAt_eq]
  simp only [Stencil.uniform_weights_eq_of_moments offsets m hoff w hw, Stencil.uniform_offsets,
    Stencil.uniform_derivative]

/-- The closed form of `forward1`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.forward1_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.forward1 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (f (x + h) - f x) / h := by
  have hoff : ∀ i j : Fin _, (#v[0, 1] : Vector ℤ _)[i] = (#v[0, 1] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[0, 1] : Vector ℤ _) 1 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 1 hoff ![-1, 1]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

/-- The closed form of `backward1`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.backward1_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.backward1 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (f x - f (x - h)) / h := by
  have hoff : ∀ i j : Fin _, (#v[-1, 0] : Vector ℤ _)[i] = (#v[-1, 0] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[-1, 0] : Vector ℤ _) 1 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 1 hoff ![-1, 1]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

/-- The closed form of `forward2`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.forward2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.forward2 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h) := by
  have hoff : ∀ i j : Fin _, (#v[0, 1, 2] : Vector ℤ _)[i] = (#v[0, 1, 2] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[0, 1, 2] : Vector ℤ _) 1 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 1 hoff ![-3/2, 2, -1/2]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

/-- The closed form of `backward2`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.backward2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.backward2 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (3 * f x - 4 * f (x - h) + f (x - 2 * h)) / (2 * h) := by
  have hoff : ∀ i j : Fin _, (#v[-2, -1, 0] : Vector ℤ _)[i] = (#v[-2, -1, 0] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[-2, -1, 0] : Vector ℤ _) 1 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 1 hoff ![1/2, -2, 3/2]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

/-- The closed form of `central2`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.central2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.central2 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (f (x + h) - f (x - h)) / (2 * h) := by
  have hoff : ∀ i j : Fin _, (#v[-1, 1] : Vector ℤ _)[i] = (#v[-1, 1] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[-1, 1] : Vector ℤ _) 1 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 1 hoff ![-1/2, 1/2]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

/-- The closed form of `central4`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.central4_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.central4 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (f (x - 2 * h) - 8 * f (x - h) + 8 * f (x + h) - f (x + 2 * h)) / (12 * h) := by
  have hoff : ∀ i j : Fin _, (#v[-2, -1, 1, 2] : Vector ℤ _)[i] = (#v[-2, -1, 1, 2] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[-2, -1, 1, 2] : Vector ℤ _) 1 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 1 hoff ![1/12, -2/3, 2/3, -1/12]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

/-- The closed form of `secondCentral2`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.secondCentral2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.secondCentral2 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (f (x - h) - 2 * f x + f (x + h)) / h ^ 2 := by
  have hoff : ∀ i j : Fin _, (#v[-1, 0, 1] : Vector ℤ _)[i] = (#v[-1, 0, 1] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[-1, 0, 1] : Vector ℤ _) 2 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 2 hoff ![1, -2, 1]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

/-- The closed form of `secondCentral4`.
Proof: routine (`applyAt_uniform_of_moments`, the moments checked on the `Fin` sums). -/
theorem Stencil.secondCentral4_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (SciLeanReborn.FinDiff.Stencil.secondCentral4 : SciLeanReborn.FinDiff.Stencil ℝ _).applyAt f x h =
      (-f (x - 2 * h) + 16 * f (x - h) - 30 * f x + 16 * f (x + h) - f (x + 2 * h)) /
        (12 * h ^ 2) := by
  have hoff : ∀ i j : Fin _, (#v[-2, -1, 0, 1, 2] : Vector ℤ _)[i] = (#v[-2, -1, 0, 1, 2] : Vector ℤ _)[j] → i = j := by
    decide
  show Impl.FinDiff.Stencil.applyAt
      { (Impl.FinDiff.Stencil.uniform (#v[-2, -1, 0, 1, 2] : Vector ℤ _) 2 :
        SciLeanReborn.FinDiff.Stencil ℝ _) with order := _ } f x h = _
  rw [Stencil.applyAt_uniform_of_moments _ 2 hoff ![-1/12, 4/3, -5/2, 4/3, -1/12]]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    try simp only [← sub_eq_add_neg]
    field_simp
    ring
  · intro q
    fin_cases q <;> norm_num [Fin.sum_univ_succ]

end SciLeanReborn.Spec.FinDiff
