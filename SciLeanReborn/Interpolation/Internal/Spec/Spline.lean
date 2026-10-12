module

public import SciLeanReborn.Interpolation.Internal.Impl.Spline
public import SciLeanReborn.Interpolation.Internal.Theory.Spline
public import SciLeanReborn.Interpolation.Internal.Spec.Defs
public import SciLeanReborn.Interpolation.Internal.Spec.Piecewise
public import SciLeanReborn.Interpolation.Internal.Theory.SplineError
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Tridiagonal

/-!
# Spec: the spline moments solve the moment equations

At `ℝ` with values in `ℝ^[J]`, for strictly increasing nodes and `2 ≤ n`, the moments computed by
`Impl.Interp.Spline.splineMoments` for `natural` and `clamped d0 dn` satisfy the moment equations of
`Theory/Spline.lean` (`splineMoments_natural_eq`, `splineMoments_clamped_eq`, the latter with the
two
end equations of `ClampedMomentEq`). The assembled tridiagonal systems are strictly diagonally
dominant (`2 (hᵢ₋₁ + hᵢ) > hᵢ₋₁ + hᵢ`; at the ends of the clamped system `2 h₀ > h₀`), so the Thomas
solve succeeds (`solve_isSome_of_dominant`) and `solve_spec` gives the rows.

`splineMoments_notAKnot_eq` and `splineMoments_periodic_eq` give the same for `notAKnot` and
`periodic`. The reduced not-a-knot system (`n ≥ 4`) is strictly dominant
(`(h₀+h₁)(h₀+2h₁) > |h₁² − h₀²|` and its mirror, `notAKnot_dominant`); its first and last rows
are the moment equations at the nodes `1` and `n − 2` times `h₁`, `hₙ₋₃` once the eliminated `M₀`,
`Mₙ₋₁` are substituted. For `n = 3` the moments are constant and for `n = 2` there is no equation.
The periodic cyclic system (`n ≥ 3`, size `n − 1`) is strictly dominant, so
`solveCyclic_isSome_of_dominant` applies, and its rows `1 … n − 2` (`solveCyclic_spec`, with
`prev_mod`/`next_mod`) are the moment equations, the wrap-around column matching `Mₙ₋₁ = M₀`.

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
  have hrow := solve_spec (naturalLower xs) (naturalDiag xs) (naturalUpper xs) (naturalRhs xs ys) z
      hz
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
    simp only [hPrev, hNext, divDiff, one_div, show ¬0 < 0 from lt_irrefl 0, show 0 + 1 < n by
        omega,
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

/-! ### Not-a-knot -/

/-- The first row of the reduced not-a-knot system is strictly dominant:
`|h₁² − h₀²| < (h₀ + h₁)(h₀ + 2h₁)` for positive spacings. Proof: routine. -/
theorem abs_sq_sub_sq_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |b * b - a * a| < (a + b) * (a + 2 * b) := by
  rw [abs_lt]
  constructor <;> nlinarith [mul_pos ha hb, mul_pos ha ha, mul_pos hb hb]

open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal in
/-- The reduced not-a-knot system (`n ≥ 4`) is strictly diagonally dominant. Proof: routine
(`abs_sq_sub_sq_lt` in the first and last rows, `hₖ + hₖ₊₁ < 2 (hₖ + hₖ₊₁)` in the others). -/
theorem notAKnot_dominant (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 4 ≤ n) :
    ∀ k : Fin (n - 2), (if 0 < (k : ℕ) then |(notAKnotLower xs)[k]| else 0) +
      (if (k : ℕ) + 1 < n - 2 then |(notAKnotUpper xs)[k]| else 0) < |(notAKnotDiag xs)[k]| := by
  intro k
  have p0 := spacing_pos xs hx (show 0 + 1 < n by omega)
  have p1 := spacing_pos xs hx (show 1 + 1 < n by omega)
  have q0 := spacing_pos xs hx (show n - 3 + 1 < n by omega)
  have q1 := spacing_pos xs hx (show n - 2 + 1 < n by omega)
  simp only [notAKnotLower, notAKnotDiag, notAKnotUpper, Tensor.getElem_ofFn]
  by_cases h0 : k.1 = 0
  · have c1 : ¬0 < k.1 := by omega
    have c2 : k.1 + 1 < n - 2 := by omega
    simp only [eq_true h0, c1, c2, ↓reduceIte, zero_add]
    have hd : 0 < (spacing xs 0 + spacing xs 1) * (spacing xs 0 + 2 * spacing xs 1) :=
      mul_pos (by linarith) (by linarith)
    rw [abs_of_pos hd]
    exact abs_sq_sub_sq_lt p0 p1
  · by_cases hl : k.1 + 1 = n - 2
    · have c1 : 0 < k.1 := by omega
      have c2 : ¬k.1 + 1 < n - 2 := by omega
      simp only [h0, eq_true hl, c1, c2, ↓reduceIte, add_zero]
      have hd : 0 < (spacing xs (n - 3) + spacing xs (n - 2)) *
          (2 * spacing xs (n - 3) + spacing xs (n - 2)) := mul_pos (by linarith) (by linarith)
      rw [abs_of_pos hd]
      have := abs_sq_sub_sq_lt q1 q0
      have e : (spacing xs (n - 2) + spacing xs (n - 3)) *
            (spacing xs (n - 2) + 2 * spacing xs (n - 3)) =
          (spacing xs (n - 3) + spacing xs (n - 2)) *
            (2 * spacing xs (n - 3) + spacing xs (n - 2)) := by
        ring
      rw [e] at this
      exact this
    · have c1 : 0 < k.1 := by omega
      have c2 : k.1 + 1 < n - 2 := by omega
      have r0 := spacing_pos xs hx (show k.1 + 1 < n by omega)
      have r1 := spacing_pos xs hx (show k.1 + 1 + 1 < n by omega)
      simp only [h0, hl, c1, c2, ↓reduceIte]
      rw [abs_of_pos r0, abs_of_pos r1, abs_of_pos (by linarith)]
      linarith

open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal in
/-- The not-a-knot spline moments satisfy the moment equations. For `n ≥ 4` the reduced system
is strictly dominant (`notAKnot_dominant`), and its rows, after substituting the eliminated `M₀`
and `Mₙ₋₁`, are the moment equations at the nodes `1` and `n − 2` (scaled by `h₁`, `hₙ₋₃`) and
at the other interior nodes; for `n = 3` the moments are the constant `2 (δ₁ − δ₀)/(h₀ + h₁)`, and
for `n = 2` there is no equation.
Proof: routine (`solve_isSome_of_dominant`, `solve_spec`, cases on the row). -/
theorem splineMoments_notAKnot_eq (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (hn : 2 ≤ n) :
    SplineMomentEq (Nodes xs) (fun i => ys[i]) (fun i => (splineMoments .notAKnot xs ys)[i]) := by
  refine splineMomentEq_of_nat xs ys _ ?_
  intro i h1 h2
  by_cases h3 : n = 3
  · subst h3
    obtain rfl : i = 1 := by omega
    have p0 := spacing_pos xs hx (show 0 + 1 < 3 by omega)
    have p1 := spacing_pos xs hx (show 1 + 1 < 3 by omega)
    have hM3 : splineMoments .notAKnot xs ys = Tensor.ofFn fun _ : Fin 3 =>
        (2 / (spacing xs 0 + spacing xs 1)) • (divDiff xs ys 1 - divDiff xs ys 0) := by
      simp only [splineMoments, notAKnotMoments, show ¬3 < 3 by omega, ↓reduceIte]
      rfl
    have hM : ∀ j, j < 3 → valN (splineMoments .notAKnot xs ys) j =
        (2 / (spacing xs 0 + spacing xs 1)) • (divDiff xs ys 1 - divDiff xs ys 0) := by
      intro j hj
      rw [hM3, valN_ofFn _ hj]
    rw [hM 0 (by omega), hM 1 (by omega), hM 2 (by omega)]
    simp only [divDiff, Nat.sub_self, zero_add, Nat.reduceAdd, one_div]
    match_scalars <;> (try field_simp) <;> ring
  have h4 : 4 ≤ n := by omega
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (solve_isSome_of_dominant (Y := ℝ^[J]) (notAKnotLower xs) (notAKnotDiag xs)
      (notAKnotUpper xs) (notAKnotRhs xs ys) (notAKnot_dominant xs hx h4))
  have hrow := solve_spec (notAKnotLower xs) (notAKnotDiag xs) (notAKnotUpper xs)
    (notAKnotRhs xs ys) z hz
  have hM : splineMoments .notAKnot xs ys = Tensor.ofFn fun i : Fin n =>
      if i.1 = 0 then
        (1 / spacing xs 1) • ((spacing xs 0 + spacing xs 1) • valN z 0 - spacing xs 0 • valN z 1)
      else if i.1 + 1 = n then
        (1 / spacing xs (n - 3)) • ((spacing xs (n - 3) + spacing xs (n - 2)) • valN z (n - 3) -
          spacing xs (n - 2) • valN z (n - 4))
      else valN z (i.1 - 1) := by
    simp only [splineMoments, notAKnotMoments, show ¬n < 3 by omega, h3, ↓reduceIte, hz]
    rfl
  -- the moments at the nodes
  have hMv : ∀ j, j < n → valN (splineMoments .notAKnot xs ys) j =
      if j = 0 then
        (1 / spacing xs 1) • ((spacing xs 0 + spacing xs 1) • valN z 0 - spacing xs 0 • valN z 1)
      else if j + 1 = n then
        (1 / spacing xs (n - 3)) • ((spacing xs (n - 3) + spacing xs (n - 2)) • valN z (n - 3) -
          spacing xs (n - 2) • valN z (n - 4))
      else valN z (j - 1) := by
    intro j hj
    rw [hM, valN_ofFn _ hj]
  -- the rows of the reduced system
  have hk : ∀ k : ℕ, k < n - 2 →
      ((if h : 0 < k then (if k + 1 = n - 2 then spacing xs (n - 3) * spacing xs (n - 3) -
          spacing xs (n - 2) * spacing xs (n - 2) else spacing xs k) • valN z (k - 1) else 0) +
        (if k = 0 then (spacing xs 0 + spacing xs 1) * (spacing xs 0 + 2 * spacing xs 1)
          else if k + 1 = n - 2 then
            (spacing xs (n - 3) + spacing xs (n - 2)) *
              (2 * spacing xs (n - 3) + spacing xs (n - 2))
          else 2 * (spacing xs k + spacing xs (k + 1))) • valN z k +
        if h : k + 1 < n - 2 then (if k = 0 then spacing xs 1 * spacing xs 1 -
          spacing xs 0 * spacing xs 0 else spacing xs (k + 1)) • valN z (k + 1) else 0) =
      (if k = 0 then spacing xs 1 • ((6 : ℝ) • (divDiff xs ys 1 - divDiff xs ys 0))
        else if k + 1 = n - 2 then
          spacing xs (n - 3) • ((6 : ℝ) • (divDiff xs ys (n - 2) - divDiff xs ys (n - 3)))
        else (6 : ℝ) • (divDiff xs ys (k + 1) - divDiff xs ys k)) := by
    intro k hk
    have := hrow ⟨k, hk⟩
    simp only [triApply, notAKnotLower, notAKnotDiag, notAKnotUpper, notAKnotRhs,
      Tensor.getElem_ofFn, getElem_eq_valN] at this
    exact this
  have pi := spacing_pos xs hx (show i + 1 < n by omega)
  have pim := spacing_pos xs hx (show i - 1 + 1 < n by omega)
  have e1 : i - 1 + 1 = i := by omega
  have hMfirst : valN (splineMoments .notAKnot xs ys) 0 = (1 / spacing xs 1) •
      ((spacing xs 0 + spacing xs 1) • valN z 0 - spacing xs 0 • valN z 1) := by
    rw [hMv 0 (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hMlast : valN (splineMoments .notAKnot xs ys) (n - 1) =
      (1 / spacing xs (n - 3)) • ((spacing xs (n - 3) + spacing xs (n - 2)) • valN z (n - 3) -
        spacing xs (n - 2) • valN z (n - 4)) := by
    rw [hMv (n - 1) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hMmid : ∀ j, j ≠ 0 → j + 1 ≠ n → j < n →
      valN (splineMoments .notAKnot xs ys) j = valN z (j - 1) := by
    intro j hj0 hj1 hj
    rw [hMv j hj]
    split_ifs <;> first | rfl | (exfalso; omega)
  by_cases ha : i = 1
  · subst ha
    have r := hk 0 (by omega)
    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, zero_add, show 0 + 1 < n - 2 by omega] at r
    have e0 : (1 : ℕ) - 1 = 0 := rfl
    have e2 : (1 : ℕ) + 1 = 2 := rfl
    have e3 : (2 : ℕ) - 1 = 1 := rfl
    rw [e0, e2, hMfirst, hMmid 1 (by omega) (by omega) (by omega),
      hMmid 2 (by omega) (by omega) (by omega), e0, e3]
    simp only [divDiff, one_div, e2, zero_add] at r
    linear_combination (norm := skip) (1 / spacing xs 1) • r
    match_scalars <;> (try field_simp) <;> ring
  by_cases hb : i + 2 = n
  · have r := hk (n - 3) (by omega)
    simp only [show 0 < n - 3 by omega, show n - 3 + 1 = n - 2 by omega, show ¬n - 3 = 0 by omega,
      lt_irrefl, ↓reduceDIte, ↓reduceIte, add_zero] at r
    have hMl : valN (splineMoments .notAKnot xs ys) (i + 1) =
        (1 / spacing xs (n - 3)) • ((spacing xs (n - 3) + spacing xs (n - 2)) • valN z (n - 3) -
          spacing xs (n - 2) • valN z (n - 4)) := by
      rw [show i + 1 = n - 1 by omega]
      exact hMlast
    rw [hMl, hMmid i (by omega) (by omega) (by omega),
      hMmid (i - 1) (by omega) (by omega) (by omega)]
    simp only [show n - 3 = i - 1 by omega, show n - 2 = i by omega,
      show n - 4 = i - 1 - 1 by omega] at r ⊢
    simp only [divDiff, one_div, e1] at r ⊢
    linear_combination (norm := skip) (1 / spacing xs (i - 1)) • r
    match_scalars <;> (try field_simp) <;> ring
  · have r := hk (i - 1) (by omega)
    have c3 : ¬i - 1 = 0 := by omega
    have c5 : ¬i = n - 2 := by omega
    simp only [show 0 < i - 1 by omega, c3, e1, c5, show i < n - 2 by omega, ↓reduceDIte,
      ↓reduceIte] at r
    rw [hMmid i (by omega) (by omega) (by omega), hMmid (i - 1) (by omega) (by omega) (by omega),
      hMmid (i + 1) (by omega) (by omega) h2, Nat.add_sub_cancel]
    simp only [divDiff, one_div, e1] at r ⊢
    linear_combination (norm := module) r

/-! ### Periodic -/

open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal in
/-- The periodic spline moments satisfy the moment equations. For `n ≥ 3` the cyclic system of size
`n − 1` is strictly dominant (`2 (hₖ₋₁ + hₖ) > hₖ₋₁ + hₖ`), and its rows `1 … n − 2` are the
moment equations, with `Mₙ₋₁ = M₀` matching the wrap-around column; for `n = 2` there is no
equation.
Proof: routine (`solveCyclic_isSome_of_dominant`, `solveCyclic_spec`, `prev_mod`, `next_mod`). -/
theorem splineMoments_periodic_eq (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (hn : 2 ≤ n) :
    SplineMomentEq (Nodes xs) (fun i => ys[i]) (fun i => (splineMoments .periodic xs ys)[i]) := by
  refine splineMomentEq_of_nat xs ys _ ?_
  intro i h1 h2
  have h3 : 3 ≤ n := by omega
  have hdom : ∀ k : Fin (n - 1),
      |(periodicLower xs)[k]| + |(periodicUpper xs)[k]| < |(periodicDiag xs)[k]| := by
    intro k
    have pl := spacing_pos xs hx
      (show (if k.1 = 0 then n - 2 else k.1 - 1) + 1 < n by split_ifs <;> omega)
    have pu := spacing_pos xs hx (show k.1 + 1 < n by omega)
    simp only [periodicLower, periodicDiag, periodicUpper, Tensor.getElem_ofFn]
    rw [abs_of_pos pl, abs_of_pos pu, abs_of_pos (by positivity)]
    linarith
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    (solveCyclic_isSome_of_dominant (Y := ℝ^[J]) (periodicLower xs) (periodicDiag xs)
      (periodicUpper xs) (periodicRhs xs ys) hdom)
  have hM : splineMoments .periodic xs ys =
      Tensor.ofFn fun i : Fin n => valN z (if i.1 + 1 = n then 0 else i.1) := by
    simp only [splineMoments, periodicMoments, show ¬n < 3 by omega, ↓reduceIte, hz]
    rfl
  have hMv : ∀ j, j < n → valN (splineMoments .periodic xs ys) j =
      valN z (if j + 1 = n then 0 else j) := by
    intro j hj
    rw [hM, valN_ofFn _ hj]
  have hm : i < n - 1 := by omega
  have r := solveCyclic_spec (periodicLower xs) (periodicDiag xs) (periodicUpper xs)
    (periodicRhs xs ys) z ⟨i, hm⟩ hz
  simp only [cycApply, periodicLower, periodicDiag, periodicUpper, periodicRhs,
    Tensor.getElem_ofFn, getElem_eq_valN] at r
  rw [prev_mod hm, next_mod hm] at r
  have c1 : ¬i = 0 := by omega
  simp only [c1, show 0 < i by omega, ↓reduceIte] at r
  rw [hMv (i - 1) (by omega), hMv i (by omega), hMv (i + 1) h2]
  have e1 : i - 1 + 1 = i := by omega
  simp only [e1, show ¬i + 1 = n by omega, ↓reduceIte, show ¬i = n by omega]
  have e2 : (if i + 1 + 1 = n then 0 else i + 1) = (if i + 1 < n - 1 then i + 1 else 0) := by
    split_ifs <;> omega
  rw [e2]
  simp only [divDiff, one_div, e1] at r ⊢
  linear_combination (norm := module) r

/-! ### The spline of `eval`, smoothness and the node case -/

/-- The moments of every boundary condition satisfy the moment equations (for strictly increasing
nodes and `2 ≤ n`).
Proof: routine (`splineMoments_natural_eq`, `splineMoments_clamped_eq`,
`splineMoments_notAKnot_eq`, `splineMoments_periodic_eq`). -/
theorem splineMoments_momentEq (bc : BoundaryCondition (ℝ^[J])) (xs : ℝ^[n]) (ys : (ℝ^[J])^[n])
    (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) :
    SplineMomentEq (Nodes xs) (fun i => ys[i]) (fun i => (splineMoments bc xs ys)[i]) := by
  cases bc with
  | notAKnot => exact splineMoments_notAKnot_eq xs ys hx hn
  | natural => exact splineMoments_natural_eq xs ys hx hn
  | clamped d0 dn => exact (splineMoments_clamped_eq xs ys d0 dn hx hn).1
  | periodic => exact splineMoments_periodic_eq xs ys hx hn

/-- `eval` of the cubic spline is the moment-form spline `Theory.Interp.splineEval` of the nodes,
the data and the computed moments: the search finds the same piece (`findInterval_eq_pieceIndex`)
and the piece formulas agree (`h * h = h ^ 2`, `A * A * A = A ^ 3`).
Proof: routine. -/
theorem eval_cubicSpline_eq_splineEval (bc : BoundaryCondition (ℝ^[J])) (xs : ℝ^[n])
    (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) (x : ℝ) :
    Impl.Interp.Interp1D.eval (Impl.Interp.interp1D (.cubicSpline bc) xs ys) x =
      Theory.Interp.splineEval (Nodes xs) (fun i => ys[i])
        (fun i => (splineMoments bc xs ys)[i]) x := by
  have hple := Theory.Interp.pieceIndex_le (Nodes xs) x
  have hp := piece_eq_some xs x (i := Theory.Interp.pieceIndex (Nodes xs) x) (by omega)
    (findInterval_eq_pieceIndex xs hx hn x)
  unfold Impl.Interp.Interp1D.eval
  simp only [Impl.Interp.interp1D, show ¬n < 2 by omega, ↓reduceIte]
  unfold Impl.Interp.Interp1D.cubicSplineEval splineEvalWith
  rw [hp]
  unfold Theory.Interp.splineEval
  simp only [hn, ↓reduceDIte]
  unfold Theory.Interp.splinePiece Theory.Interp.momentCubic
  simp only [sq, pow_three', Nodes, Tensor.getElem_eq_get]

/-- The `cubicSpline` case of `eval_node`: the spline interpolates the data at the nodes, for the
computed moments of any boundary condition (the value at a node does not depend on the moments, so
this also covers the zero-moment fallback).
Proof: routine (`eval_cubicSpline_eq_splineEval`, `Theory.Interp.splineEval_node`; `n ≤ 1` is
`y₀`). -/
theorem eval_node_cubicSpline (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (bc : BoundaryCondition (ℝ^[J])) (hm : p.method = .cubicSpline bc) (i : Fin n) :
    Impl.Interp.Interp1D.eval p p.nodes[i] = p.values[i] := by
  obtain ⟨m, xs, ys⟩ := p
  simp only at hm hx ⊢
  subst hm
  simp only [Tensor.getElem_eq_get]
  change Impl.Interp.Interp1D.eval (Impl.Interp.interp1D _ xs ys) _ = _
  have hn0 : 0 < n := i.pos
  by_cases hn : n < 2
  · rw [eval_of_lt_two _ hn]
    have : i = ⟨0, hn0⟩ := Fin.ext (by have := i.2; omega)
    subst this
    simp [Impl.Interp.firstValue, Impl.Interp.interp1D, hn0]
  · have hn2 : 2 ≤ n := by omega
    rw [eval_cubicSpline_eq_splineEval bc xs ys hx hn2]
    exact Theory.Interp.splineEval_node hx hn2 i

/-- The clamped spline error for end slopes `d0`, `dn` given as variables with their defining
equations (the form used by the base theorem; the proof is kept here, where the statement
elaborates cheaply).
Proof: composition (`splineMoments_clamped_eq` for the data `sample f xs`,
`eval_cubicSpline_eq_splineEval`, `Theory.Interp.cubicSpline_clamped_error_le`). -/
theorem clamped_error_of_slopes {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n)
    (f : ℝ → ℝ^[J]) (d0 dn : ℝ^[J]) (hf : ContDiffOn ℝ 4 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ t ∈ span xs (by omega), ‖iteratedDeriv 4 f t‖ ≤ M)
    (hd0 : d0 = derivWithin f (span xs (by omega)) (Nodes xs ⟨0, by omega⟩))
    (hdn : dn = derivWithin f (span xs (by omega)) (Nodes xs ⟨n - 1, by omega⟩)) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - Impl.Interp.Interp1D.eval
        (Impl.Interp.interp1D (.cubicSpline (.clamped d0 dn)) xs (sample f xs)) x‖ ≤
      5 / 384 * meshSize xs ^ 4 * M := by
  have hmom := splineMoments_clamped_eq xs (sample f xs) d0 dn hx hn
  have hy : (fun i => (sample f xs)[i]) = f ∘ Nodes xs := funext fun i => by
    simp [sample, Tensor.getElem_ofFn, Nodes]
  rw [hy] at hmom
  rw [eval_cubicSpline_eq_splineEval _ xs (sample f xs) hx hn x, hy]
  subst hd0 hdn
  exact Theory.Interp.cubicSpline_clamped_error_le hx hn hf
    (fun t ht => hM t (Set.Ioo_subset_Icc_self ht)) hmom hxx

end SciLeanReborn.Spec.Interp
