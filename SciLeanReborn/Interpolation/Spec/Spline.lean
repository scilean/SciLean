module

public import SciLeanReborn.Interpolation.Impl.Spline
public import SciLeanReborn.Interpolation.Theory.Spline
public import SciLeanReborn.Interpolation.Spec.Defs
public import SciLeanReborn.LinearAlgebra.Spec.Tridiagonal

/-!
# Spec: the natural and clamped spline moments

At `ℝ` with values in `ℝ^[J]`, for strictly increasing nodes and `2 ≤ n`, the moments computed by
`Impl.Interp.Spline.splineMoments` for `natural` and `clamped d0 dn` satisfy the moment equations of
`Theory/Spline.lean` (`splineMoments_natural_eq`, `splineMoments_clamped_eq`, the latter with the two
end equations of `ClampedMomentEq`). The assembled tridiagonal systems are strictly diagonally
dominant (`2 (hᵢ₋₁ + hᵢ) > hᵢ₋₁ + hᵢ`; at the ends of the clamped system `2 h₀ > h₀`), so the Thomas
solve succeeds (`solve_isSome_of_dominant`) and `solve_spec` gives the rows.

The statements go through plain functions (`Nodes xs`, `fun i => ys[i]`; GAP(N14)). The proofs
translate to the natural-index accessors `nodeN`, `valN` and `spacing` of `Impl/Spline.lean`
(`splineMomentEq_of_nat`, `clampedMomentEq_of_nat`), where the rows of the systems are read off
by cases on the first and last interior row.
-/

@[expose] public section

open NumLean SciLeanReborn SciLeanReborn.Interp SciLeanReborn.Impl.Interp
  SciLeanReborn.Impl.Interp.Spline
open SciLeanReborn.Theory.Interp (SplineMomentEq ClampedMomentEq)

namespace SciLeanReborn.Spec.Interp

variable {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ}

/-- `nodeN` reads the node `xᵢ` for `i < n`. Proof: routine. -/
theorem nodeN_eq (xs : ℝ^[n]) {i : ℕ} (h : i < n) : nodeN xs i = Nodes xs ⟨i, h⟩ := by
  simp [nodeN, Nodes, h, Tensor.getElem_eq_get]

/-- `valN` reads the value `yᵢ` for `i < n`. Proof: routine. -/
theorem valN_eq (ys : (ℝ^[J])^[n]) {i : ℕ} (h : i < n) : valN ys i = ys[(⟨i, h⟩ : Fin n)] := by
  simp [valN, h, Tensor.getElem_eq_get]

/-- The spacing `hᵢ = xᵢ₊₁ − xᵢ` of `Nodes xs`. Proof: routine. -/
theorem spacing_eq (xs : ℝ^[n]) {i : ℕ} (h : i + 1 < n) :
    spacing xs i = Nodes xs ⟨i + 1, h⟩ - Nodes xs ⟨i, by omega⟩ := by
  rw [spacing, nodeN_eq xs h, nodeN_eq xs (by omega)]

/-- The spacings of strictly increasing nodes are positive. Proof: routine. -/
theorem spacing_pos (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) {i : ℕ} (h : i + 1 < n) :
    0 < spacing xs i := by
  rw [spacing_eq xs h, sub_pos]
  exact hx (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, h⟩ from by simp [Fin.lt_def])

/-- The moment equations from their natural-index form (with `valN`, `spacing`).
Proof: routine (`spacing_eq`, `valN_eq`). -/
theorem splineMomentEq_of_nat (xs : ℝ^[n]) (ys Mt : (ℝ^[J])^[n])
    (H : ∀ i : ℕ, 1 ≤ i → i + 1 < n →
      spacing xs (i - 1) • valN Mt (i - 1) + (2 * (spacing xs (i - 1) + spacing xs i)) • valN Mt i +
        spacing xs i • valN Mt (i + 1) =
      (6 : ℝ) • ((spacing xs i)⁻¹ • (valN ys (i + 1) - valN ys i) -
        (spacing xs (i - 1))⁻¹ • (valN ys i - valN ys (i - 1)))) :
    SplineMomentEq (Nodes xs) (fun i => ys[i]) (fun i => Mt[i]) := by
  intro i h1 h2
  have := H i h1 h2
  rw [spacing_eq xs (by omega : i - 1 + 1 < n), spacing_eq xs h2,
    valN_eq Mt (by omega : i - 1 < n), valN_eq Mt (by omega : i < n), valN_eq Mt h2,
    valN_eq ys h2, valN_eq ys (by omega : i < n), valN_eq ys (by omega : i - 1 < n)] at this
  simp only [Nat.sub_add_cancel h1] at this
  exact this


/-- `valN` of a tensor built by `Tensor.ofFn`. Proof: routine. -/
theorem valN_ofFn {m : ℕ} (f : Fin m → ℝ^[J]) {j : ℕ} (hj : j < m) [Inhabited (ℝ^[J])] :
    valN (Tensor.ofFn f) j = f ⟨j, hj⟩ := by
  simp [valN, hj, ← Tensor.getElem_eq_get]

/-- `valN` is the entry for an in-range index. Proof: routine. -/
theorem getElem_eq_valN {m : ℕ} (z : (ℝ^[J])^[m]) (j : ℕ) (h : j < m) :
    z[(⟨j, h⟩ : Fin m)] = valN z j := (valN_eq z h).symm

open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal in
/-- The natural spline moments satisfy the moment equations. The interior system (size `n − 2`)
is strictly diagonally dominant, so `solve` succeeds, and its rows are the moment equations
(`M₀ = Mₙ₋₁ = 0` accounts for the dropped end terms).
Proof: routine (`solve_isSome_of_dominant`, `solve_spec`, then the four cases `i = 1`,
`i + 2 = n`). -/
theorem splineMoments_natural_eq (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (hn : 2 ≤ n) :
    SplineMomentEq (Nodes xs) (fun i => ys[i]) (fun i => (splineMoments .natural xs ys)[i]) := by
  refine splineMomentEq_of_nat xs ys _ ?_
  intro i h1 h2
  have hdom : ∀ k : Fin (n - 2), (if 0 < (k : ℕ) then |(naturalLower xs)[k]| else 0) +
      (if (k : ℕ) + 1 < n - 2 then |(naturalUpper xs)[k]| else 0) < |(naturalDiag xs)[k]| := by
    intro k
    have p1 := spacing_pos xs hx (show k.1 + 1 < n by omega)
    have p2 := spacing_pos xs hx (show k.1 + 1 + 1 < n by omega)
    simp only [naturalLower, naturalDiag, naturalUpper, Tensor.getElem_ofFn]
    rw [abs_of_pos p1, abs_of_pos p2, abs_of_pos (by linarith)]
    split_ifs <;> linarith
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (solve_isSome_of_dominant (Y := ℝ^[J]) (naturalLower xs) (naturalDiag xs) (naturalUpper xs)
      (naturalRhs xs ys) hdom)
  have hrow := solve_spec (naturalLower xs) (naturalDiag xs) (naturalUpper xs) (naturalRhs xs ys) z hz
  have hM : splineMoments .natural xs ys = Tensor.ofFn fun i : Fin n =>
      if i.1 = 0 ∨ i.1 + 1 = n then 0 else valN z (i.1 - 1) := by
    simp only [splineMoments, naturalMoments, hz]
    rfl
  have hk := hrow ⟨i - 1, by omega⟩
  simp only [triApply, naturalLower, naturalDiag, naturalUpper, naturalRhs,
    Tensor.getElem_ofFn] at hk
  have hMi : valN (splineMoments .natural xs ys) i = valN z (i - 1) := by
    rw [hM, valN_ofFn _ (by omega : i < n)]
    have : ¬(i = 0 ∨ i + 1 = n) := by omega
    simp only [this, ↓reduceIte]
  have hMp1 : i = 1 → valN (splineMoments .natural xs ys) (i - 1) = 0 := by
    intro ha
    rw [hM, valN_ofFn _ (by omega : i - 1 < n)]
    have : (i - 1 = 0 ∨ i - 1 + 1 = n) := Or.inl (by omega)
    simp only [this, ↓reduceIte]
  have hMp2 : i ≠ 1 → valN (splineMoments .natural xs ys) (i - 1) = valN z (i - 1 - 1) := by
    intro ha
    rw [hM, valN_ofFn _ (by omega : i - 1 < n)]
    have : ¬(i - 1 = 0 ∨ i - 1 + 1 = n) := by omega
    simp only [this, ↓reduceIte]
  have hMn1 : i + 2 = n → valN (splineMoments .natural xs ys) (i + 1) = 0 := by
    intro hb
    rw [hM, valN_ofFn _ h2]
    have : (i + 1 = 0 ∨ i + 1 + 1 = n) := Or.inr (by omega)
    simp only [this, ↓reduceIte]
  have hMn2 : i + 2 ≠ n → valN (splineMoments .natural xs ys) (i + 1) = valN z i := by
    intro hb
    rw [hM, valN_ofFn _ h2]
    have : ¬(i + 1 = 0 ∨ i + 1 + 1 = n) := by omega
    simp only [this, ↓reduceIte]
    simp
  simp only [getElem_eq_valN, divDiff, one_div] at hk
  have e1 : i - 1 + 1 = i := by omega
  simp only [e1] at hk
  rw [hMi]
  by_cases ha : i = 1 <;> by_cases hb : i + 2 = n
  · rw [hMp1 ha, hMn1 hb]
    have c1 : ¬0 < i - 1 := by omega
    have c2 : ¬i < n - 2 := by omega
    simp only [c1, c2, ↓reduceDIte] at hk
    linear_combination (norm := module) hk
  · rw [hMp1 ha, hMn2 hb]
    have c1 : ¬0 < i - 1 := by omega
    have c2 : i < n - 2 := by omega
    simp only [c1, c2, ↓reduceDIte] at hk
    linear_combination (norm := module) hk
  · rw [hMp2 ha, hMn1 hb]
    have c1 : 0 < i - 1 := by omega
    have c2 : ¬i < n - 2 := by omega
    simp only [c1, c2, ↓reduceDIte] at hk
    linear_combination (norm := module) hk
  · rw [hMp2 ha, hMn2 hb]
    have c1 : 0 < i - 1 := by omega
    have c2 : i < n - 2 := by omega
    simp only [c1, c2, ↓reduceDIte] at hk
    linear_combination (norm := module) hk


/-- The clamped moment equations from their natural-index form. Proof: routine. -/
theorem clampedMomentEq_of_nat (hn : 2 ≤ n) (xs : ℝ^[n]) (ys Mt : (ℝ^[J])^[n]) (d0 dn : ℝ^[J])
    (H : SplineMomentEq (Nodes xs) (fun i => ys[i]) (fun i => Mt[i]))
    (H0 : (2 * spacing xs 0) • valN Mt 0 + spacing xs 0 • valN Mt 1 =
      (6 : ℝ) • ((spacing xs 0)⁻¹ • (valN ys 1 - valN ys 0) - d0))
    (H1 : spacing xs (n - 2) • valN Mt (n - 2) + (2 * spacing xs (n - 2)) • valN Mt (n - 1) =
      (6 : ℝ) • (dn - (spacing xs (n - 2))⁻¹ • (valN ys (n - 1) - valN ys (n - 2)))) :
    ClampedMomentEq hn (Nodes xs) (fun i => ys[i]) d0 dn (fun i => Mt[i]) := by
  refine ⟨H, ?_, ?_⟩
  · have := H0
    rw [spacing_eq xs (by omega : 0 + 1 < n), valN_eq Mt (by omega : 0 < n),
      valN_eq Mt (by omega : 1 < n), valN_eq ys (by omega : 1 < n),
      valN_eq ys (by omega : 0 < n)] at this
    exact this
  · have := H1
    have e : n - 2 + 1 = n - 1 := by omega
    rw [spacing_eq xs (by omega : n - 2 + 1 < n), valN_eq Mt (by omega : n - 2 < n),
      valN_eq Mt (by omega : n - 1 < n), valN_eq ys (by omega : n - 1 < n),
      valN_eq ys (by omega : n - 2 < n)] at this
    simp only [e] at this
    exact this

/-- The spacing to the left is nonnegative. Proof: routine. -/
theorem hPrev_nonneg (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) {k : ℕ} (hk : k < n) :
    0 ≤ hPrev xs k := by
  unfold hPrev
  split_ifs with h
  · exact le_rfl
  · exact (spacing_pos xs hx (by omega)).le

/-- The spacing to the right is nonnegative. Proof: routine. -/
theorem hNext_nonneg (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (k : ℕ) : 0 ≤ hNext xs k := by
  unfold hNext
  split_ifs with h
  · exact (spacing_pos xs hx h).le
  · exact le_rfl

/-- At every node of at least two, one of the two spacings exists, so the sum is positive.
Proof: routine. -/
theorem hPrev_add_hNext_pos (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) {k : ℕ}
    (hk : k < n) : 0 < hPrev xs k + hNext xs k := by
  have := hPrev_nonneg xs hx hk
  have := hNext_nonneg xs hx k
  by_cases h0 : k = 0
  · have p := spacing_pos xs hx (show 0 + 1 < n by omega)
    simp only [hPrev, hNext, h0, ↓reduceIte, show 0 + 1 < n by omega, zero_add]
    exact p
  · have p := spacing_pos xs hx (show k - 1 + 1 < n by omega)
    simp only [hPrev, hNext, h0, ↓reduceIte]
    split_ifs with h
    · have := spacing_pos xs hx h
      linarith
    · simpa using p

open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal in
/-- The clamped spline moments satisfy the moment equations and the two end equations. The full
system is strictly diagonally dominant (`2 (hᵢ₋₁ + hᵢ) > hᵢ₋₁ + hᵢ`, and `2 h₀ > h₀` at the
ends), so `solve` succeeds, and its rows are the equations; `n = 2` has only the end rows.
Proof: routine (`solve_isSome_of_dominant`, `solve_spec`, rows `i`, `0` and `n − 1`). -/
theorem splineMoments_clamped_eq (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (d0 dn : ℝ^[J])
    (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) :
    ClampedMomentEq hn (Nodes xs) (fun i => ys[i]) d0 dn
      (fun i => (splineMoments (.clamped d0 dn) xs ys)[i]) := by
  have hdom : ∀ k : Fin n, (if 0 < (k : ℕ) then |(clampedLower xs)[k]| else 0) +
      (if (k : ℕ) + 1 < n then |(clampedUpper xs)[k]| else 0) < |(clampedDiag xs)[k]| := by
    intro k
    have a0 := hPrev_nonneg xs hx k.2
    have b0 := hNext_nonneg xs hx k.1
    have ab := hPrev_add_hNext_pos xs hx hn k.2
    simp only [clampedLower, clampedDiag, clampedUpper, Tensor.getElem_ofFn]
    rw [abs_of_nonneg a0, abs_of_nonneg b0, abs_of_nonneg (by linarith)]
    split_ifs <;> linarith
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (solve_isSome_of_dominant (Y := ℝ^[J]) (clampedLower xs) (clampedDiag xs) (clampedUpper xs)
      (clampedRhs d0 dn xs ys) hdom)
  have hrow := solve_spec (clampedLower xs) (clampedDiag xs) (clampedUpper xs)
    (clampedRhs d0 dn xs ys) z hz
  have hM : splineMoments (.clamped d0 dn) xs ys = z := by
    simp only [splineMoments, clampedMoments, hz]
  have hk : ∀ i : ℕ, i < n →
      ((if h : 0 < i then hPrev xs i • valN z (i - 1) else 0) +
        (2 * (hPrev xs i + hNext xs i)) • valN z i +
        if h : i + 1 < n then hNext xs i • valN z (i + 1) else 0) =
      (6 : ℝ) • ((if i + 1 < n then divDiff xs ys i else dn) -
        (if i = 0 then d0 else divDiff xs ys (i - 1))) := by
    intro i hi
    have := hrow ⟨i, hi⟩
    simp only [triApply, clampedLower, clampedDiag, clampedUpper, clampedRhs, Tensor.getElem_ofFn,
      getElem_eq_valN] at this
    exact this
  rw [hM]
  refine clampedMomentEq_of_nat hn xs ys z d0 dn ?_ ?_ ?_
  · refine splineMomentEq_of_nat xs ys z ?_
    intro i h1 h2
    have := hk i (by omega)
    have p : 0 < i := by omega
    have q : i ≠ 0 := by omega
    have e1 : i - 1 + 1 = i := by omega
    simp only [hPrev, hNext, divDiff, one_div, p, q, h2, e1, ↓reduceDIte, ↓reduceIte] at this
    linear_combination (norm := module) this
  · have := hk 0 (by omega)
    simp only [hPrev, hNext, divDiff, one_div, show ¬0 < 0 from lt_irrefl 0, show 0 + 1 < n by omega,
      ↓reduceDIte, ↓reduceIte, zero_add] at this
    linear_combination (norm := module) this
  · have := hk (n - 1) (by omega)
    have e : n - 1 - 1 = n - 2 := by omega
    have e2 : n - 2 + 1 = n - 1 := by omega
    have c1 : 0 < n - 1 := by omega
    have c2 : ¬n - 1 + 1 < n := by omega
    have c3 : n - 1 ≠ 0 := by omega
    simp only [hPrev, hNext, divDiff, one_div, c1, c2, c3, e, e2, ↓reduceDIte, ↓reduceIte] at this
    linear_combination (norm := module) this

end SciLeanReborn.Spec.Interp
