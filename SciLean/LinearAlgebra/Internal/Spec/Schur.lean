module

public import SciLean.LinearAlgebra.Internal.Impl.Schur
public import SciLean.LinearAlgebra.Internal.Theory.QRAlgorithm
public import SciLean.LinearAlgebra.Internal.Spec.Hessenberg
public import SciLean.LinearAlgebra.Internal.Spec.Givens

/-!
# Spec: the Schur kernels at `ℝ` are the Theory recurrences

The flat row-major storage of `Impl.LinearAlgebra.Schur` is read through `Spec…QR.ent`/`mat`/`vec`
(`m = n`). Every kernel at `ℝ` is its Theory mirror, with no hypothesis on the data:

* `mat_rotateRows : mat (rotateRows …) = (rotAt n i cs sn)ᵀ * mat a` and
  `mat_rotateCols : mat (rotateCols …) = mat a * rotAt n i cs sn`;
* `givens_real : givens s a b = givensT a b`, and `scaledNorm_real` (the scaled radius of `givens`
  and of the `τ` of `lanv2` is `√(x² + y²)`, `scaled_radius`);
* `lanv2_real : lanv2 … = lanv2T …` (the writes by `mat_meanWrite`, `mat_zeroWrite`);
* `francisStep_real : francisStep … = francisStepT …`, through `chase_real` (the buffer on
  `[k, k + r)` is `houseVec` of the embedded vector, `vecOn_chaseBuf`; the test `s₂ = 0` is
  `belowSq = 0`, `belowSq_bulgeVec`; the column write is `mat_setBulge`; the reflectors are
  `Spec…Hessenberg.mat_reflectRows`/`mat_reflectCols`), `bulge_real` and `chaseAll_real` (the
  loop is `chaseLoop`); the shift scalars and the literals `0.75`, `0.4375` are Mathlib's at `ℝ`
  (`abs_real`);
* the control flow: `stateT` reads the Impl state as `QRState` (`mat t`, `mat q`, the window and
  counters); `deflationIndex_real` (`negligible_real`), `scan_real`, `finishBlock_real`,
  `finishPair_real` and `qrStep_real` say that each event is its Theory mirror.

The loops and `schur`: `inner_real`, `outer_real` and `iterate_real` (every `fuel`) say that the
Impl loops, read through `stateT`, are `innerT`, `outerT` and `iterateT`; `matrixEquiv_schur` reads
`schur A cfg` through `Tensor.matrixEquiv`, with `Hessenberg.reduce_eq` for the start, as
`Theory…schurT (matrixEquiv A) cfg.tol cfg.maxIter` (`Q`, `T`, `status = converged ↔ conv`,
`iterations = its`). `Spec.LinearAlgebra.schur_spec` and `schur_spec_exact` have exactly the base
statements, from `schurT_structure`, `schurT_backward` and `schurT_exact`.

The eigenvalues: `eigenvaluesFlat_spec` (the skip-flag loop of `Schur.eigenvaluesFlat` reads
`blockEigs`; invariant `EigInv`, with `eigInv_single` for a `1 × 1` block and `blockEigs_single`,
`blockEigs_start`, `blockEigs_second` for the flat entries) and `eigenvalues_eq` (entry `i` of
`Schur.eigenvalues s`, as a complex number, is `blockEigs (matrixEquiv s.t) i`).
`Spec.LinearAlgebra.schur_eigenvalues` has exactly the base statement, from `schur_spec`
(`converged` gives quasi-triangular), `schur_spec_exact`, `charpoly_eq_of_orthogonal_conj` and
`charpoly_map_eq_prod_blockEigs`.

The comparisons are `req_real`; the Impl's literals and operations at `ℝ`
are Mathlib's up to instance unfolding, so the scalar tests are settled by `by_cases` on the
Theory form and `simp`.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.Schur

open NumLean SciLean.Impl.LinearAlgebra SciLean.Theory.LinearAlgebra.QR
  SciLean.Theory.LinearAlgebra.Householder Matrix
open SciLean.Spec.LinearAlgebra.QR (ent mat vec get_flatIdx ent_set mat_apply)
open SciLean.Spec.LinearAlgebra.Hessenberg (vecOn mat_reflectRows mat_reflectCols)
open SciLean.Theory.LinearAlgebra.Schur (rotAt rotAt_transpose_mul_apply mul_rotAt_apply
  scaledNorm givensT blockDisc lanv2T bulgeVec chaseT bulgeT chaseLoop francisStepT
  chaseLoop_of_le QRState negligibleT subNegl deflSearch deflationIndexT scanT finishBlockT
  finishPairT qrStepT setEnt outerT innerT iterateT)

variable {n : ℕ}

/-! ### Literals and scalars -/

/-- `givens` at `ℝ` is `givensT`.
Proof: routine (`max_real`, `abs_real`, `req_real`; `scaledNorm` is the Impl's scaled radius
`m √((a/m)² + (b/m)²)`). -/
theorem givens_real (s a b : ℝ) : givens s a b = givensT a b := by
  unfold givens givensT scaledNorm
  simp only [max_real, abs_real, isTiny_real, decide_eq_true_eq]
  rfl

/-- The scaled radius `m √((x/m)² + (y/m)²)`, `m = max (|x|, |y|) > 0`, of `givens` and of the
`τ` of `lanv2` is `√(x² + y²)`.
Proof: routine (`scaled_radius`). -/
theorem scaledNorm_real (x y : ℝ) (hm : 0 < max |x| |y|) :
    scaledNorm x y = Real.sqrt (x ^ 2 + y ^ 2) :=
  scaled_radius x y _ hm

/-! ### Rotations -/

/-- `rotateRows` at `ℝ` is `Gᵀ a` for `G = rotAt n i cs sn`, for every `cs`, `sn`, `a`.
Proof: routine (`forAllIn'_rco_result` over the columns; invariant: the columns `< c₀` are
those of `Gᵀ a`; `rotAt_transpose_mul_apply`). -/
theorem mat_rotateRows (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ) (a : ℝ^[n * n]) :
    mat (Schur.rotateRows n i hi cs sn a) = (rotAt n i cs sn)ᵀ * mat a := by
  unfold Schur.rotateRows
  simp only [Id.run, bind_pure]
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) _ _
    (fun c₀ s => ∀ (r c : Fin n), ent s r c =
       if (c : ℕ) < c₀ then ((rotAt n i cs sn)ᵀ * mat a) r c else ent a r c)
    (fun s => mat s = (rotAt n i cs sn)ᵀ * mat a) ?_ ?_ ?_
  · intro r c; simp
  · intro c₀ hc₀ s hs r c
    have hc₀' : c₀ < n := (Std.Rco.mem_iff.mp hc₀).2
    simp only [LU.id_pure, ent_set, get_flatIdx]
    have hx : ent s ⟨i, by omega⟩ ⟨c₀, hc₀'⟩ = ent a ⟨i, by omega⟩ ⟨c₀, hc₀'⟩ := by
      rw [hs]; simp
    have hy : ent s ⟨i + 1, hi⟩ ⟨c₀, hc₀'⟩ = ent a ⟨i + 1, hi⟩ ⟨c₀, hc₀'⟩ := by
      rw [hs]; simp
    rw [hx, hy, rotAt_transpose_mul_apply i hi]
    by_cases hc : (c : ℕ) = c₀
    · have hc' : c = ⟨c₀, hc₀'⟩ := Fin.ext hc
      subst hc'
      by_cases h1 : (r : ℕ) = i + 1
      · simp only [h1, and_self, ↓reduceIte, show i + 1 ≠ i by omega, lt_add_one]
        simp only [mat_apply]
        ring
      · by_cases h2 : (r : ℕ) = i
        · simp only [h2, and_self, ↓reduceIte, lt_add_one, mat_apply,
            show ¬(i = i + 1) by omega, and_true]
        · simp only [h1, h2, false_and, ↓reduceIte, lt_add_one, mat_apply, hs r ⟨c₀, hc₀'⟩,
            lt_self_iff_false]
    · have e : (c : ℕ) < c₀ + 1 ↔ (c : ℕ) < c₀ := by omega
      simp only [hc, and_false, ↓reduceIte, e, hs r c, rotAt_transpose_mul_apply i hi]
  · intro s hs
    ext r c
    rw [mat_apply, hs r c]
    simp [c.2]

/-- `rotateCols` at `ℝ` is `a G` for `G = rotAt n i cs sn`, for every `cs`, `sn`, `a`.
Proof: routine (as `mat_rotateRows`, over the rows; `mul_rotAt_apply`). -/
theorem mat_rotateCols (i : ℕ) (hi : i + 1 < n) (cs sn : ℝ) (a : ℝ^[n * n]) :
    mat (Schur.rotateCols n i hi cs sn a) = mat a * rotAt n i cs sn := by
  unfold Schur.rotateCols
  simp only [Id.run, bind_pure]
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) _ _
    (fun r₀ s => ∀ (r c : Fin n), ent s r c =
       if (r : ℕ) < r₀ then (mat a * rotAt n i cs sn) r c else ent a r c)
    (fun s => mat s = mat a * rotAt n i cs sn) ?_ ?_ ?_
  · intro r c; simp
  · intro r₀ hr₀ s hs r c
    have hr₀' : r₀ < n := (Std.Rco.mem_iff.mp hr₀).2
    simp only [LU.id_pure, ent_set, get_flatIdx]
    have hx : ent s ⟨r₀, hr₀'⟩ ⟨i, by omega⟩ = ent a ⟨r₀, hr₀'⟩ ⟨i, by omega⟩ := by
      rw [hs]; simp
    have hy : ent s ⟨r₀, hr₀'⟩ ⟨i + 1, hi⟩ = ent a ⟨r₀, hr₀'⟩ ⟨i + 1, hi⟩ := by
      rw [hs]; simp
    rw [hx, hy, mul_rotAt_apply i hi]
    by_cases hr : (r : ℕ) = r₀
    · have hr' : r = ⟨r₀, hr₀'⟩ := Fin.ext hr
      subst hr'
      by_cases h1 : (c : ℕ) = i + 1
      · simp only [h1, and_self, ↓reduceIte, show i + 1 ≠ i by omega, lt_add_one]
        simp only [mat_apply]
        ring
      · by_cases h2 : (c : ℕ) = i
        · simp only [h2, and_self, ↓reduceIte, lt_add_one, mat_apply,
            show ¬(i = i + 1) by omega, and_false]
        · simp only [h1, h2, and_false, ↓reduceIte, lt_add_one, mat_apply, hs ⟨r₀, hr₀'⟩ c,
            lt_self_iff_false]
    · have e : (r : ℕ) < r₀ + 1 ↔ (r : ℕ) < r₀ := by omega
      simp only [hr, false_and, ↓reduceIte, e, hs r c, mul_rotAt_apply i hi]
  · intro s hs
    ext r c
    rw [mat_apply, hs r c]
    simp [r.2]

/-! ### `lanv2` -/

/-- A write into the flat storage, read through `mat`.
Proof: routine (`ent_set`). -/
theorem mat_set (a : ℝ^[n * n]) (i j : ℕ) (hi : i < n) (hj : j < n) (x : ℝ) :
    mat (a.set (QR.flatIdx n n i j hi hj) x) =
      Matrix.of fun (r c : Fin n) => if (r : ℕ) = i ∧ (c : ℕ) = j then x else mat a r c := by
  ext r c
  simp only [mat_apply, ent_set, Matrix.of_apply]

/-- The write of the complex branch of `lanv2`: both diagonal entries of the block set to their
mean.
Proof: routine (`ent_set` twice). -/
theorem mat_meanWrite (i : ℕ) (hi : i + 1 < n) (a : ℝ^[n * n]) :
    mat ((a.set (QR.flatIdx n n i i (by omega) (by omega))
        ((ent a ⟨i, by omega⟩ ⟨i, by omega⟩ + ent a ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) / 2)).set
          (QR.flatIdx n n (i + 1) (i + 1) hi hi)
        ((ent a ⟨i, by omega⟩ ⟨i, by omega⟩ + ent a ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) / 2)) =
      Matrix.of fun r s =>
        if (r = ⟨i, by omega⟩ ∧ s = ⟨i, by omega⟩) ∨ (r = ⟨i + 1, hi⟩ ∧ s = ⟨i + 1, hi⟩) then
          (mat a ⟨i, by omega⟩ ⟨i, by omega⟩ + mat a ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) / 2
        else mat a r s := by
  ext r c
  simp only [mat_apply, ent_set, Matrix.of_apply, Fin.ext_iff]
  by_cases h1 : (r : ℕ) = i + 1 ∧ (c : ℕ) = i + 1
  · simp [h1]
  · by_cases h2 : (r : ℕ) = i ∧ (c : ℕ) = i
    · simp [h2]
    · simp only [h1, h2, ↓reduceIte, or_self]

/-- The write of the real branch of `lanv2`: the entry `(i+1, i)` set to `0`.
Proof: routine (`ent_set`). -/
theorem mat_zeroWrite (i : ℕ) (hi : i + 1 < n) (a : ℝ^[n * n]) :
    mat (a.set (QR.flatIdx n n (i + 1) i hi (by omega)) 0) =
      Matrix.of fun r s => if r = ⟨i + 1, hi⟩ ∧ s = ⟨i, by omega⟩ then 0 else mat a r s := by
  ext r c
  simp only [mat_apply, ent_set, Matrix.of_apply, Fin.ext_iff]

/-- `lanv2` at `ℝ`, read through `mat`, is `lanv2T`, for every `t` and `q`.
Proof: routine (the branch tests are the same at `ℝ`, `req_real`; `givens_real`;
the scaled `τ` is `scaledNorm`; the rotations are `mat_rotateRows`, `mat_rotateCols`; the writes
by `mat_set`). -/
theorem lanv2_real (i : ℕ) (hi : i + 1 < n) (t q : ℝ^[n * n]) :
    (mat (Schur.lanv2 n i hi t q).1, mat (Schur.lanv2 n i hi t q).2) =
      lanv2T (mat t) (mat q) i hi := by
  have hi0 : i < n := by omega
  unfold Schur.lanv2 lanv2T scaledNorm givensT
  simp only [req_real, isTiny_real, max_real, abs_real, decide_eq_true_eq,
    get_flatIdx, givens_real, givensT, scaledNorm]
  by_cases h1 : blockDisc (mat t) i hi < 0
  · have h1' := h1
    simp only [blockDisc, mat_apply] at h1'
    simp only [h1', h1, h1'.ne, decide_true, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
    by_cases h2 : ent t ⟨i, hi0⟩ ⟨i, hi0⟩ = ent t ⟨i + 1, hi⟩ ⟨i + 1, hi⟩
    · simp only [mat_apply]
      simp only [eq_true h2, ↓reduceIte]
    · simp only [mat_apply]
      simp only [eq_false h2, ↓reduceIte]
      by_cases hσ : ent t ⟨i, hi0⟩ ⟨i + 1, hi⟩ + ent t ⟨i + 1, hi⟩ ⟨i, hi0⟩ < 0
      · simp only [hσ, ↓reduceIte]
        rw [mat_meanWrite, mat_rotateCols, mat_rotateCols, mat_rotateRows]
        rfl
      · simp only [hσ, ↓reduceIte]
        rw [mat_meanWrite, mat_rotateCols, mat_rotateCols, mat_rotateRows]
        rfl
  · have h1' := h1
    simp only [blockDisc, mat_apply] at h1'
    simp only [h1', h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      max_eq_left (not_lt.mp h1')]
    by_cases hp : (ent t ⟨i, hi0⟩ ⟨i, hi0⟩ - ent t ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) / 2 < 0
    · simp only [mat_apply, hp, ↓reduceIte]
      rw [mat_zeroWrite, mat_rotateCols, mat_rotateCols, mat_rotateRows]
      rfl
    · simp only [mat_apply, hp, ↓reduceIte]
      rw [mat_zeroWrite, mat_rotateCols, mat_rotateCols, mat_rotateRows]
      rfl

/-! ### The Francis step -/

/-- A write into a flat vector, read through `vec`.
Proof: routine (`LU.get_set_self`, `LU.get_set_of_ne`). -/
theorem vec_set (v : ℝ^[n]) (j : Fin n) (x : ℝ) (i : Fin n) :
    vec (v.set j x) i = if i = j then x else vec v i := by
  unfold QR.vec
  by_cases h : i = j
  · subst h; simp [LU.get_set_self]
  · simp [h, LU.get_set_of_ne _ _ (Ne.symm h)]

/-- `setBulge` writes `β` at row `k` and `0` at the rows `k < i < k + r` of column `j`.
Proof: routine (`ent_set`; `forAllIn'_rco_result` over the zeros). -/
theorem mat_setBulge (j k r : ℕ) (h : j < n ∧ k < k + r ∧ k + r ≤ n) (β : ℝ) (t : ℝ^[n * n]) :
    mat (Schur.setBulge n j k r h β t) = Matrix.of fun (i c : Fin n) =>
      if (c : ℕ) = j ∧ k ≤ (i : ℕ) ∧ (i : ℕ) < k + r then (if (i : ℕ) = k then β else 0)
      else mat t i c := by
  unfold Schur.setBulge
  simp only [Id.run]
  refine forAllIn'_rco_result (k + 1) (k + r) (by omega) _ _
    (fun i₀ s => ∀ (i c : Fin n), ent s i c =
      if (c : ℕ) = j ∧ k ≤ (i : ℕ) ∧ (i : ℕ) < i₀ then (if (i : ℕ) = k then β else 0)
      else ent t i c)
    (fun s => mat s = _) ?_ ?_ ?_
  · intro i c
    simp only [ent_set]
    by_cases h1 : (i : ℕ) = k ∧ (c : ℕ) = j
    · simp [h1.1, h1.2]
    · have e : ¬((c : ℕ) = j ∧ k ≤ (i : ℕ) ∧ (i : ℕ) < k + 1) := by omega
      simp only [h1, e, ↓reduceIte]
  · intro i₀ hi₀ s hs i c
    have h1 : k + 1 ≤ i₀ := (Std.Rco.mem_iff.mp hi₀).1
    have h2 : i₀ < k + r := (Std.Rco.mem_iff.mp hi₀).2
    simp only [LU.id_pure, ent_set, hs]
    by_cases hh : (i : ℕ) = i₀ ∧ (c : ℕ) = j
    · simp [hh.1, hh.2, show i₀ ≠ k by omega, show k ≤ i₀ by omega]
    · by_cases hin : (c : ℕ) = j ∧ k ≤ (i : ℕ) ∧ (i : ℕ) < i₀
      · have hii : (i : ℕ) ≠ i₀ := fun e => hh ⟨e, hin.1⟩
        simp only [hii, hin, ↓reduceIte, show (i : ℕ) < i₀ + 1 by omega, and_self, false_and]
      · have : ¬((c : ℕ) = j ∧ k ≤ (i : ℕ) ∧ (i : ℕ) < i₀ + 1) := by omega
        simp only [hh, hin, this, ↓reduceIte]
  · intro s hs
    ext i c
    rw [mat_apply, hs i c, Matrix.of_apply, mat_apply]

/-- The embedded vector at its pivot is `x`.
Proof: routine (unfold). -/
theorem bulgeVec_self (k : ℕ) (hk : k < n) (x y z : ℝ) : bulgeVec n k x y z ⟨k, hk⟩ = x := by
  simp [bulgeVec]

/-- The part of the embedded vector below its pivot has `belowSq = y² + z²` (the row `k + 2`
exists, or `z = 0`).
Proof: routine (the terms are `y²` at row `k + 1`, `z²` at row `k + 2`, `0` elsewhere). -/
theorem belowSq_bulgeVec (k : ℕ) (hk : k + 1 < n) (x y z : ℝ) (hz : k + 2 < n ∨ z = 0) :
    belowSq (bulgeVec n k x y z) ⟨k, by omega⟩ = y * y + z * z := by
  have key : ∀ i : Fin n, (if (⟨k, by omega⟩ : Fin n) < i then bulgeVec n k x y z i ^ 2 else 0) =
      (if i = (⟨k + 1, hk⟩ : Fin n) then y * y else 0) +
        (if (i : ℕ) = k + 2 then z * z else 0) := by
    intro i
    simp only [bulgeVec, Fin.lt_def, Fin.ext_iff]
    by_cases h1 : (i : ℕ) = k + 1
    · simp [h1, sq]
    · by_cases h2 : (i : ℕ) = k + 2
      · simp [h2, sq]
      · by_cases h3 : k < (i : ℕ)
        · simp [h1, h2, h3, show (i : ℕ) ≠ k by omega]
        · simp [h1, h2, h3]
  unfold belowSq
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hk2 : k + 2 < n
  · have : ∀ i : Fin n, (if (i : ℕ) = k + 2 then z * z else 0) =
        if i = (⟨k + 2, hk2⟩ : Fin n) then z * z else 0 := fun i => by simp [Fin.ext_iff]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ]
    simp
  · have hz0 : z = 0 := hz.resolve_left hk2
    simp [hz0]

/-- The work vector of `chase`, restricted to `[k, k + r)`, is `houseVec` of the embedded vector
(`r = 3`, or `r = 2` with `z = 0`), when `y² + z² ≠ 0`.
Proof: routine (`vec_set`; the cases `i < k`, `i = k`, `k + 1`, `k + 2`, `i ≥ k + r`). -/
theorem vecOn_chaseBuf (k r : ℕ) (h : 2 ≤ r ∧ r ≤ 3 ∧ k + r ≤ n) (x y z : ℝ)
    (hz : r = 3 ∨ z = 0) (v : ℝ^[n]) (hs : ¬ y * y + z * z = 0) :
    vecOn k (k + r) (if h3 : r = 3 then
        ((v.set ⟨k, by omega⟩ 1).set ⟨k + 1, by omega⟩
          (y / (x - houseBeta (bulgeVec n k x y z) ⟨k, by omega⟩))).set ⟨k + 2, by omega⟩
          (z / (x - houseBeta (bulgeVec n k x y z) ⟨k, by omega⟩))
      else (v.set ⟨k, by omega⟩ 1).set ⟨k + 1, by omega⟩
          (y / (x - houseBeta (bulgeVec n k x y z) ⟨k, by omega⟩))) =
      houseVec (bulgeVec n k x y z) ⟨k, by omega⟩ := by
  have hk1 : k + 1 < n := by omega
  have hz' : k + 2 < n ∨ z = 0 := by
    rcases hz with h3 | h3
    · left; omega
    · right; exact h3
  have hbs := belowSq_bulgeVec k hk1 x y z hz'
  funext i
  have hi := i.2
  by_cases h3 : r = 3
  · subst h3
    simp only [↓reduceDIte]
    unfold vecOn houseVec
    simp only [vec_set, Fin.ext_iff, Fin.lt_def, hbs, hs, ↓reduceIte]
    by_cases e0 : (i : ℕ) < k
    · simp [e0, show ¬(k ≤ (i : ℕ)) by omega]
    · by_cases e1 : (i : ℕ) = k
      · simp [e1]
      · by_cases e2 : (i : ℕ) = k + 1
        · simp [e2, bulgeVec]
        · by_cases e3 : (i : ℕ) = k + 2
          · simp [e3, bulgeVec]
          · have : ¬((i : ℕ) < k + 3) := by omega
            simp [e0, e1, e2, e3, this, bulgeVec]
  · have hr2 : r = 2 := by omega
    have hz0 : z = 0 := hz.resolve_left h3
    subst hr2 hz0
    simp only [show ¬((2 : ℕ) = 3) by omega, ↓reduceDIte]
    unfold vecOn houseVec
    simp only [vec_set, Fin.ext_iff, Fin.lt_def, hbs, hs, ↓reduceIte]
    by_cases e0 : (i : ℕ) < k
    · simp [e0, show ¬(k ≤ (i : ℕ)) by omega]
    · by_cases e1 : (i : ℕ) = k
      · simp [e1]
      · by_cases e2 : (i : ℕ) = k + 1
        · simp [e2, bulgeVec]
        · have : ¬((i : ℕ) < k + 2) := by omega
          simp [e0, e1, e2, this, bulgeVec]

/-- `chase` at `ℝ`, read through `mat`, is `chaseT`, for every `write`, `x`, `y`, `z`, `t`, `q`,
`v` (`r = 3`, or `z = 0`).
Proof: routine (the test `s₂ = 0` is `belowSq = 0` by `belowSq_bulgeVec`; `β` is `houseBeta`,
`τ` is `houseTau`, the buffer is `houseVec` (`vecOn_chaseBuf`); `mat_reflectRows`,
`mat_setBulge`, `mat_reflectCols`). -/
theorem chase_real (k r : ℕ) (h : 2 ≤ r ∧ r ≤ 3 ∧ k + r ≤ n) (write : Bool) (x y z : ℝ)
    (hz : r = 3 ∨ z = 0) (t q : ℝ^[n * n]) (v : ℝ^[n]) :
    (mat (Schur.chase n k r h write x y z t q v).1,
      mat (Schur.chase n k r h write x y z t q v).2.1) =
      chaseT (mat t) (mat q) k r h write x y z := by
  have hk1 : k + 1 < n := by omega
  have hk : k < n := by omega
  have hz' : k + 2 < n ∨ z = 0 := by
    rcases hz with h3 | h3
    · left; omega
    · right; exact h3
  have hbs := belowSq_bulgeVec k hk1 x y z hz'
  have hux := bulgeVec_self (n := n) k hk x y z
  unfold Schur.chase chaseT
  dsimp only
  simp only [req_real, isTiny_real, decide_eq_true_eq, hbs]
  by_cases hs : y * y + z * z = 0
  · simp only [hs, ↓reduceIte]
  · simp only [hs, ↓reduceIte]
    have hτ : houseTau (bulgeVec n k x y z) ⟨k, hk⟩ =
        (houseBeta (bulgeVec n k x y z) ⟨k, hk⟩ - x) / houseBeta (bulgeVec n k x y z) ⟨k, hk⟩ := by
      simp [houseTau, hbs, hs, hux]
    have hβ : (if x < 0 then ROps.sqrt (x * x + (y * y + z * z))
        else -ROps.sqrt (x * x + (y * y + z * z))) = houseBeta (bulgeVec n k x y z) ⟨k, hk⟩ := by
      simp only [houseBeta, hux, hbs, sq]
      rfl
    rw [hβ, ← hτ]
    by_cases hw : write = true ∧ 0 < k
    · have hw' : (write = true ∧ 0 < k) = True := eq_true hw
      simp only [hw', ↓reduceDIte, ↓reduceIte]
      rw [mat_reflectCols, mat_setBulge, mat_reflectRows, mat_reflectCols,
        vecOn_chaseBuf k r h x y z hz v hs]
      refine Prod.ext ?_ rfl
      refine congrArg (· * _) (congrArg Matrix.of ?_)
      funext i c
      exact if_congr (by omega) rfl rfl
    · have hw' : (write = true ∧ 0 < k) = False := eq_false hw
      simp only [hw', ↓reduceDIte, ↓reduceIte]
      rw [mat_reflectCols, mat_reflectRows, mat_reflectCols, vecOn_chaseBuf k r h x y z hz v hs]

/-- `bulge` at `ℝ`, read through `mat`, is `bulgeT`, for every first column `(x₀, y₀, z₀)`.
Proof: routine (`chase_real` in the three cases; the entries read from `t` are `mat t`). -/
theorem bulge_real (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n) (k : ℕ) (hk : lo ≤ k ∧ k + 2 ≤ hi)
    (x0 y0 z0 : ℝ) (t q : ℝ^[n * n]) (v : ℝ^[n]) :
    (mat (Schur.bulge n lo hi h k hk x0 y0 z0 t q v).1,
      mat (Schur.bulge n lo hi h k hk x0 y0 z0 t q v).2.1) =
      bulgeT (mat t) (mat q) lo hi h k hk x0 y0 z0 := by
  unfold Schur.bulge bulgeT
  split_ifs with h3 hkl
  · exact chase_real _ _ _ _ _ _ _ (Or.inl rfl) _ _ _
  · exact chase_real _ _ _ _ _ _ _ (Or.inl rfl) _ _ _
  · exact chase_real _ _ _ _ _ _ _ (Or.inr rfl) _ _ _

/-- The bulge chase `chaseAll` at `ℝ`, read through `mat`, is `chaseLoop … (hi - 1)`, for every
first column `(x₀, y₀, z₀)`.
Proof: routine (`forAllIn'_rco_result₃` from `lo`, invariant `(mat t, mat q) = chaseLoop … k`;
`chaseLoop_of_le` at `lo`, `bulge_real` for a pass). -/
theorem chaseAll_real (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n) (x0 y0 z0 : ℝ)
    (t q : ℝ^[n * n]) (v : ℝ^[n]) :
    (mat (Schur.chaseAll n lo hi h x0 y0 z0 t q v).1,
      mat (Schur.chaseAll n lo hi h x0 y0 z0 t q v).2.1) =
      chaseLoop (mat t) (mat q) lo hi h x0 y0 z0 (hi - 1) := by
  unfold Schur.chaseAll
  simp only [Id.run]
  refine forAllIn'_rco_result₃ lo (hi - 1) (by omega) _ _
    (fun k (s : MProd (ℝ^[n * n]) (MProd (ℝ^[n * n]) (ℝ^[n]))) =>
      (mat s.fst, mat s.snd.fst) = chaseLoop (mat t) (mat q) lo hi h x0 y0 z0 k)
    (fun s : MProd (ℝ^[n * n]) (MProd (ℝ^[n * n]) (ℝ^[n])) =>
      (mat (s.fst, s.snd.fst, s.snd.snd).1, mat (s.fst, s.snd.fst, s.snd.snd).2.1) =
        chaseLoop (mat t) (mat q) lo hi h x0 y0 z0 (hi - 1)) ?_ ?_ fun s hs => hs
  · rw [chaseLoop_of_le _ _ _ _ _ _ _ _ lo le_rfl]
  · intro k hk s hs
    have hk0 : lo ≤ k := (Std.Rco.mem_iff.mp hk).1
    have hk1 : k < hi - 1 := (Std.Rco.mem_iff.mp hk).2
    have hk' : lo ≤ k ∧ k + 2 ≤ hi := ⟨hk0, by omega⟩
    simp only [LU.id_pure]
    rw [chaseLoop]
    simp only [hk', and_self, ↓reduceDIte]
    rw [← hs]
    exact bulge_real lo hi h k hk' x0 y0 z0 _ _ _

/-- `francisStep` at `ℝ`, read through `mat`, is `francisStepT`, for every `exc`, `t`, `q`, `v`.
Proof: routine (`chaseAll_real`; the shift data and the first column are the same scalars at `ℝ`:
`abs_real`, `get_flatIdx`). -/
theorem francisStep_real (lo hi : ℕ) (h : lo + 3 ≤ hi ∧ hi ≤ n) (exc : Bool)
    (t q : ℝ^[n * n]) (v : ℝ^[n]) :
    (mat (Schur.francisStep n lo hi h exc t q v).1,
      mat (Schur.francisStep n lo hi h exc t q v).2.1) =
      francisStepT (mat t) (mat q) lo hi h exc := by
  unfold Schur.francisStep francisStepT
  dsimp only
  rw [chaseAll_real]
  cases exc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [↓reduceIte, abs_real]
    rfl

/-! ### The scan and the finished blocks -/

/-- The Impl state at `ℝ` read as the Theory state: the flat `t` and `q` through `mat`, the
window and the counters as they are (the work vector and the proof fields are dropped).
Proof: not applicable (definition). -/
def stateT (s : Schur.State ℝ n) : QRState n :=
  ⟨mat s.t, mat s.q, s.lo, s.hi, s.its, s.kdefl, s.conv⟩

/-- The deflation test at `ℝ` is `negligibleT`.
Proof: routine (`req_real`, `abs_real`). -/
theorem negligible_real (tol a c d : ℝ) :
    Schur.negligible tol a c d = true ↔ negligibleT tol a c d := by
  unfold Schur.negligible negligibleT
  simp [isTiny_real, abs_real]

/-- The Theory entry `ent T i j` of `mat t` in range is the flat entry.
Proof: routine (unfold). -/
theorem entT_mat (t : ℝ^[n * n]) {i j : ℕ} (hi : i < n) (hj : j < n) :
    SciLean.Theory.LinearAlgebra.Schur.ent (mat t) i j = ent t ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [SciLean.Theory.LinearAlgebra.Schur.ent, hi, hj, mat_apply]

/-- `deflationIndex` at `ℝ` is `deflationIndexT` (forgetting the bound proofs).
Proof: routine (`forAllIn'_rco_result` over the passes `j`; invariant: the found value is
`deflSearch … j`; `negligible_real`). -/
theorem deflationIndex_real (tol : ℝ) (t : ℝ^[n * n]) (lo hi : ℕ) (hhi : hi ≤ n) :
    (Schur.deflationIndex n tol t lo hi hhi).map Subtype.val = deflationIndexT tol (mat t) lo hi := by
  unfold Schur.deflationIndex deflationIndexT
  simp only [Id.run]
  refine forAllIn'_rco_result 0 (hi - lo - 1) (Nat.zero_le _) _ _
    (fun j (f : Option {i : ℕ // lo ≤ i ∧ i + 2 ≤ hi}) =>
      f.map Subtype.val = deflSearch tol (mat t) hi j)
    (fun (f : Option {i : ℕ // lo ≤ i ∧ i + 2 ≤ hi}) =>
      f.map Subtype.val = deflSearch tol (mat t) hi (hi - lo - 1)) rfl ?_ fun f hf => hf
  intro j hj f hf
  have hj' : j < hi - lo - 1 := (Std.Rco.mem_iff.mp hj).2
  rw [deflSearch]
  rcases f with _ | ⟨i, hi'⟩
  · simp only [Option.map_none] at hf
    rw [← hf]
    have e : subNegl tol (mat t) (hi - 2 - j) ↔ Schur.negligible tol
        (ent t ⟨hi - 2 - j, by omega⟩ ⟨hi - 2 - j, by omega⟩)
        (ent t ⟨hi - 1 - j, by omega⟩ ⟨hi - 2 - j, by omega⟩)
        (ent t ⟨hi - 1 - j, by omega⟩ ⟨hi - 1 - j, by omega⟩) = true := by
      rw [negligible_real]
      unfold subNegl
      rw [entT_mat t (by omega) (by omega), entT_mat t (by omega) (by omega),
        entT_mat t (by omega) (by omega)]
      have e1 : hi - 2 - j + 1 = hi - 1 - j := by omega
      simp only [e1]
    by_cases hn : subNegl tol (mat t) (hi - 2 - j)
    · simp [hn, e.mp hn, get_flatIdx, LU.id_pure]
    · have hn' : ¬ Schur.negligible tol _ _ _ = true := fun h => hn (e.mpr h)
      simp [hn, hn', get_flatIdx, LU.id_pure]
  · simp only [Option.map_some] at hf
    rw [← hf]
    simp [LU.id_pure]

/-- The scan at `ℝ` is `scanT`.
Proof: routine (`deflationIndex_real`; the write is `setEnt` by `mat_set`). -/
theorem scan_real (tol : ℝ) (s : Schur.State ℝ n) :
    stateT (Schur.scan n tol s) = scanT tol (stateT s) := by
  obtain ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩ := s
  have e := deflationIndex_real tol t lo hi hhi
  unfold Schur.scan scanT
  simp only [stateT]
  rcases hd : Schur.deflationIndex n tol t lo hi hhi with _ | ⟨i, hi'⟩
  · rw [hd] at e
    simp only [Option.map_none] at e
    simp only [← e]
  · rw [hd] at e
    simp only [Option.map_some] at e
    simp only [← e, mat_set, setEnt]

/-- Finishing a `1 × 1` block at `ℝ` is `finishBlockT`.
Proof: routine (unfold). -/
theorem finishBlock_real (s : Schur.State ℝ n) :
    stateT (Schur.finishBlock n s) = finishBlockT (stateT s) := by
  obtain ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩ := s
  rfl

/-- Finishing a `2 × 2` block at `ℝ` is `finishPairT`.
Proof: routine (`lanv2_real`). -/
theorem finishPair_real (s : Schur.State ℝ n) (h : s.hi - s.lo = 2) :
    stateT (Schur.finishPair n s h) = finishPairT (stateT s) := by
  obtain ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩ := s
  simp only at h
  have hl : lo + 1 < n := by omega
  unfold Schur.finishPair finishPairT
  simp only [stateT, hl, ↓reduceDIte]
  have e := lanv2_real lo hl t q
  rw [← e]
  rfl

/-- One QR step at `ℝ` is `qrStepT`.
Proof: routine (`francisStep_real`). -/
theorem qrStep_real (s : Schur.State ℝ n) (h : s.lo + 3 ≤ s.hi) :
    stateT (Schur.qrStep n s h) = qrStepT (stateT s) ⟨h, s.hhi⟩ := by
  obtain ⟨t, q, v, lo, hi, hlo, hhi, its, kdefl, conv⟩ := s
  unfold Schur.qrStep qrStepT
  simp only [stateT]
  have e := francisStep_real lo hi ⟨h, hhi⟩ (decide (0 < kdefl ∧ kdefl % 10 = 0)) t q v
  congr 1
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e

/-! ### The loops and `schur` -/

/-- The inner loop at `ℝ` is `innerT`, for every fuel.
Proof: routine (induction on the fuel; `scan_real`, `finishBlock_real`, `finishPair_real`). -/
theorem inner_real (tol : ℝ) (fuel : ℕ) :
    ∀ s : Schur.State ℝ n, stateT (Schur.inner n tol fuel s) = innerT tol fuel (stateT s) := by
  induction fuel with
  | zero => intro s; rfl
  | succ fuel ih =>
    intro s
    have e := scan_real tol s
    simp only [Schur.inner, innerT]
    rw [← e]
    generalize Schur.scan n tol s = s1
    have h1 : (stateT s1).hi = s1.hi := rfl
    have hl : (stateT s1).lo = s1.lo := rfl
    simp only [h1, hl]
    by_cases h0 : s1.hi = 0
    · simp only [h0, ↓reduceIte]
    · by_cases ha : s1.hi - s1.lo = 1
      · simp only [h0, eq_true ha, ↓reduceIte]
        rw [ih, finishBlock_real]
      · by_cases hb : s1.hi - s1.lo = 2
        · simp only [h0, eq_false ha, eq_true hb, ↓reduceIte, ↓reduceDIte]
          rw [ih, finishPair_real s1 hb]
        · simp only [h0, eq_false ha, eq_false hb, ↓reduceIte, ↓reduceDIte]

/-- The outer loop at `ℝ` is `outerT`, for every fuel.
Proof: routine (induction on the fuel; `inner_real`, `qrStep_real`; `hi ≤ n` is the field `hhi`). -/
theorem outer_real (tol : ℝ) (maxIt fuel : ℕ) :
    ∀ s : Schur.State ℝ n,
      stateT (Schur.outer n tol maxIt fuel s) = outerT tol maxIt fuel (stateT s) := by
  induction fuel with
  | zero => intro s; rfl
  | succ fuel ih =>
    intro s
    have e := inner_real tol (n + 1) s
    simp only [Schur.outer, outerT]
    rw [← e]
    generalize Schur.inner n tol (n + 1) s = s1
    have h1 : (stateT s1).hi = s1.hi := rfl
    have hl : (stateT s1).lo = s1.lo := rfl
    have hits : (stateT s1).its = s1.its := rfl
    simp only [h1, hl, hits]
    by_cases h0 : s1.hi = 0
    · simp only [h0, ↓reduceIte]
      rfl
    · by_cases hit : s1.its = maxIt
      · simp only [h0, hit, ↓reduceIte]
      · by_cases hlo : s1.lo + 3 ≤ s1.hi
        · have hh : s1.lo + 3 ≤ s1.hi ∧ s1.hi ≤ n := ⟨hlo, s1.hhi⟩
          simp only [h0, hit, ↓reduceIte, hlo, hh, ↓reduceDIte, and_self]
          rw [ih, qrStep_real s1 hlo]
        · have hh : ¬ (s1.lo + 3 ≤ s1.hi ∧ s1.hi ≤ n) := fun h => hlo h.1
          simp only [h0, hit, ↓reduceIte, eq_false hlo, false_and, ↓reduceDIte]

/-- The iteration at `ℝ`, from the flat `t`, `q`, is `iterateT` from `mat t`, `mat q`.
Proof: routine (`outer_real`; the initial states agree). -/
theorem iterate_real (tol : ℝ) (maxIt : ℕ) (t q : ℝ^[n * n]) :
    stateT (Schur.iterate n tol maxIt t q) = iterateT tol maxIt (mat t) (mat q) := by
  unfold Schur.iterate iterateT
  rw [outer_real]
  rfl

end SciLean.Spec.LinearAlgebra.Schur

namespace SciLean.Spec.LinearAlgebra.Schur

open NumLean SciLean.Impl.LinearAlgebra
open SciLean.Spec.LinearAlgebra.QR (ent mat vec get_flatIdx ent_set mat_apply)
open SciLean.Theory.LinearAlgebra.Schur (blockEigs secondRow)

variable {n : ℕ}

/-! ### The eigenvalues -/

/-- The invariant of the loop of `Schur.eigenvaluesFlat` after `k` rows, at `T = mat t`: the skip
flag is `secondRow T k`; the entries `j < k` of `(re, im)` are `blockEigs T j`; the entry `k` is
`blockEigs T k` when `k` is a second row (it was written with its block start); every other
imaginary part is still `0`. -/
def EigInv (T : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (s : MProd (ℝ^[n]) (MProd (ℝ^[n]) Bool)) : Prop :=
  (s.snd.snd = true ↔ secondRow T k) ∧
  (∀ j : Fin n, (j : ℕ) < k →
    s.fst.get j = (blockEigs T j).re ∧ s.snd.fst.get j = (blockEigs T j).im) ∧
  (∀ j : Fin n, k ≤ (j : ℕ) → ¬ ((j : ℕ) = k ∧ secondRow T k) → s.snd.fst.get j = 0) ∧
  (∀ j : Fin n, (j : ℕ) = k → secondRow T k →
    s.fst.get j = (blockEigs T j).re ∧ s.snd.fst.get j = (blockEigs T j).im)

/-- A row that is neither a second row nor a block start is a `1 × 1` block: `blockEigs` is
`⟨t[i, i], 0⟩`.
Proof: routine (unfold `blockEigs`, `entT_mat`). -/
theorem blockEigs_single (t : ℝ^[n * n]) (i : ℕ) (hi : i < n)
    (h1 : ¬ secondRow (mat t) i)
    (h2 : ¬ (i + 1 < n ∧ SciLean.Theory.LinearAlgebra.Schur.ent (mat t) (i + 1) i ≠ 0)) :
    blockEigs (mat t) ⟨i, hi⟩ = ⟨ent t ⟨i, hi⟩ ⟨i, hi⟩, 0⟩ := by
  unfold blockEigs
  simp only [h1, h2, ↓reduceIte]
  rfl

/-- A block start: `blockEigs` is the first value of `blockVal` of the block `[[a, b], [c, d]]`
read from the flat entries.
Proof: routine (unfold `blockEigs`, `entT_mat`). -/
theorem blockEigs_start (t : ℝ^[n * n]) (i : ℕ) (hi : i + 1 < n)
    (h1 : ¬ secondRow (mat t) i)
    (h2 : SciLean.Theory.LinearAlgebra.Schur.ent (mat t) (i + 1) i ≠ 0) :
    blockEigs (mat t) ⟨i, by omega⟩ =
      SciLean.Theory.LinearAlgebra.Schur.blockVal (ent t ⟨i, by omega⟩ ⟨i, by omega⟩)
        (ent t ⟨i, by omega⟩ ⟨i + 1, hi⟩) (ent t ⟨i + 1, hi⟩ ⟨i, by omega⟩)
        (ent t ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) true := by
  unfold blockEigs
  split_ifs with c1 c2
  · exact absurd c1 h1
  · rw [entT_mat t (by omega) (by omega), entT_mat t (by omega) hi,
      entT_mat t hi (by omega), entT_mat t hi hi]
  · exact absurd ⟨hi, h2⟩ c2

/-- A second row: `blockEigs` is the second value of `blockVal` of the block starting one row
above.
Proof: routine (unfold `blockEigs`, `entT_mat`). -/
theorem blockEigs_second (t : ℝ^[n * n]) (i : ℕ) (hi : i + 1 < n)
    (h : secondRow (mat t) (i + 1)) :
    blockEigs (mat t) ⟨i + 1, hi⟩ =
      SciLean.Theory.LinearAlgebra.Schur.blockVal (ent t ⟨i, by omega⟩ ⟨i, by omega⟩)
        (ent t ⟨i, by omega⟩ ⟨i + 1, hi⟩) (ent t ⟨i + 1, hi⟩ ⟨i, by omega⟩)
        (ent t ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) false := by
  unfold blockEigs
  split_ifs with c1
  · simp only [Nat.add_sub_cancel]
    rw [entT_mat t (by omega) (by omega), entT_mat t (by omega) hi,
      entT_mat t hi (by omega), entT_mat t hi hi]
  · exact absurd h c1

/-- A `1 × 1` block step of the loop: writing `t[i, i]` at `re[i]`, with the flag cleared, keeps
the invariant at `i + 1`, when row `i` is neither a second row nor a block start.
Proof: routine (`blockEigs_single`, `LU.get_set_self`, `LU.get_set_of_ne`). -/
theorem eigInv_single (t : ℝ^[n * n]) (i : ℕ) (hi' : i < n)
    (s : MProd (ℝ^[n]) (MProd (ℝ^[n]) Bool)) (hs : EigInv (mat t) i s)
    (hnsec : ¬ secondRow (mat t) i)
    (hno : ¬ (i + 1 < n ∧ SciLean.Theory.LinearAlgebra.Schur.ent (mat t) (i + 1) i ≠ 0)) :
    EigInv (mat t) (i + 1)
      ⟨s.fst.set ⟨i, hi'⟩ (t.get (QR.flatIdx n n i i hi' hi')), s.snd.fst, false⟩ := by
  obtain ⟨hD, hA, hB, hC⟩ := hs
  have hnext : ¬ secondRow (mat t) (i + 1) := fun h => hno ⟨h.2.1, h.2.2⟩
  refine ⟨⟨fun h => absurd h (by simp), fun h => absurd h hnext⟩, fun j hj => ?_,
    fun j hj hj' => hB j (by omega) (by omega), fun j _ h => absurd h hnext⟩
  by_cases hji : (j : ℕ) = i
  · have hj' : j = ⟨i, hi'⟩ := Fin.ext hji
    subst hj'
    rw [blockEigs_single t i hi' hnsec hno]
    refine ⟨?_, ?_⟩
    · exact LU.get_set_self _ _ _
    · exact hB _ le_rfl (fun h => hnsec h.2)
  · have hne : (⟨i, hi'⟩ : Fin n) ≠ j := fun e => hji (by rw [← e])
    exact ⟨by rw [LU.get_set_of_ne _ _ hne]; exact (hA j (by omega)).1, (hA j (by omega)).2⟩

/-- The loop of `Schur.eigenvaluesFlat` reads the blocks as `blockEigs`: entry `j` of `re`, `im`
is the real and imaginary part of `blockEigs (mat t) j`, for every flat `t`.
Proof: routine (`forAllIn'_rco_result₃` with the invariant `EigInv`: a skipped row keeps the
state, a block start writes both rows of its block with the formulas of `blockVal`, a `1 × 1`
block writes `t[i, i]`; `secondRow` is the skip flag). -/
theorem eigenvaluesFlat_spec (t : ℝ^[n * n]) (j : Fin n) :
    (Schur.eigenvaluesFlat n t).1.get j = (blockEigs (mat t) j).re ∧
      (Schur.eigenvaluesFlat n t).2.get j = (blockEigs (mat t) j).im := by
  unfold Schur.eigenvaluesFlat
  simp only [Id.run]
  refine forAllIn'_rco_result₃ 0 n (Nat.zero_le _) _ _
    (fun k s => EigInv (mat t) k s)
    (fun s : MProd (ℝ^[n]) (MProd (ℝ^[n]) Bool) =>
      (s.fst, s.snd.fst).1.get j = (blockEigs (mat t) j).re ∧
        (s.fst, s.snd.fst).2.get j = (blockEigs (mat t) j).im) ?_ ?_ ?_
  · refine ⟨by simp [secondRow], fun j hj => absurd hj (Nat.not_lt_zero _), ?_,
      fun j hj hsec => absurd hsec (by simp [secondRow])⟩
    intro j _ _
    exact congrFun (Spec.LinearAlgebra.QR.vec_zero (n := n)) j
  · intro i hi s hs
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    obtain ⟨hD, hA, hB, hC⟩ := hs
    simp only [LU.id_pure]
    by_cases hsk : s.snd.snd = true
    · simp only [hsk, ↓reduceIte]
      have hsec : secondRow (mat t) i := hD.mp hsk
      have hns : ¬ secondRow (mat t) (i + 1) := fun h => h.1 hsec
      refine ⟨by simp [hns], fun j hj => ?_, fun j hj hj' => hB j (by omega) (by omega),
        fun j _ h => absurd h hns⟩
      by_cases hji : (j : ℕ) = i
      · exact hC j hji hsec
      · exact hA j (by omega)
    · simp only [hsk]
      have hnsec : ¬ secondRow (mat t) i := fun h => hsk (hD.mpr h)
      have hsk' : s.snd.snd = false := by simpa using hsk
      by_cases h : i + 1 < n
      · simp only [h, ↓reduceDIte, req_real, decide_eq_true_eq]
        have hce : SciLean.Theory.LinearAlgebra.Schur.ent (mat t) (i + 1) i =
            t.get (QR.flatIdx n n (i + 1) i h hi') := entT_mat t h hi'
        by_cases hc : t.get (QR.flatIdx n n (i + 1) i h hi') = 0
        · simp only [hc, ↓reduceIte, Bool.false_eq_true]
          refine eigInv_single t i hi' s ⟨hD, hA, hB, hC⟩ hnsec ?_
          rintro ⟨-, hne⟩
          exact hne (by rw [hce]; exact hc)
        · simp only [hc, ↓reduceIte, Bool.false_eq_true]
          have hne : SciLean.Theory.LinearAlgebra.Schur.ent (mat t) (i + 1) i ≠ 0 := by
            rw [hce]; exact hc
          have hnext : secondRow (mat t) (i + 1) := ⟨hnsec, h, hne⟩
          have hstart := blockEigs_start t i h hnsec hne
          have hsecond := blockEigs_second t i h hnext
          set a : ℝ := t.get (QR.flatIdx n n i i hi' hi') with ha
          set b : ℝ := t.get (QR.flatIdx n n i (i + 1) hi' h) with hb
          set c : ℝ := t.get (QR.flatIdx n n (i + 1) i h hi') with hcc
          set d : ℝ := t.get (QR.flatIdx n n (i + 1) (i + 1) h h) with hd
          have hstart' : blockEigs (mat t) ⟨i, hi'⟩ =
              SciLean.Theory.LinearAlgebra.Schur.blockVal a b c d true := hstart
          have hsecond' : blockEigs (mat t) ⟨i + 1, h⟩ =
              SciLean.Theory.LinearAlgebra.Schur.blockVal a b c d false := hsecond
          have hne1 : ∀ j : Fin n, (j : ℕ) ≠ i → (⟨i, hi'⟩ : Fin n) ≠ j :=
            fun j hj e => hj (by rw [← e])
          have hne2 : ∀ j : Fin n, (j : ℕ) ≠ i + 1 → (⟨i + 1, h⟩ : Fin n) ≠ j :=
            fun j hj e => hj (by rw [← e])
          have hne12 : (⟨i + 1, h⟩ : Fin n) ≠ ⟨i, hi'⟩ := fun e => by
            have := congrArg Fin.val e; simp at this
          by_cases hδ : (a - d) / 2 * ((a - d) / 2) + b * c < 0
          · simp only [hδ, ↓reduceIte]
            have hbv : ∀ first : Bool,
                SciLean.Theory.LinearAlgebra.Schur.blockVal a b c d first =
                  ⟨(a + d) / 2, if first then Real.sqrt (-((a - d) / 2 * ((a - d) / 2) + b * c))
                    else -Real.sqrt (-((a - d) / 2 * ((a - d) / 2) + b * c))⟩ := by
              intro first
              unfold SciLean.Theory.LinearAlgebra.Schur.blockVal
              dsimp only
              simp only [hδ, ↓reduceIte]
            refine ⟨⟨fun _ => hnext, fun _ => rfl⟩, fun j hj => ?_, fun j hj hj' => ?_,
              fun j hj _ => ?_⟩
            · by_cases hji : (j : ℕ) = i
              · have hj' : j = ⟨i, hi'⟩ := Fin.ext hji
                subst hj'
                rw [hstart', hbv]
                refine ⟨?_, ?_⟩
                · show ((s.fst.set ⟨i, hi'⟩ ((a + d) / 2)).set ⟨i + 1, h⟩ ((a + d) / 2)).get
                    ⟨i, hi'⟩ = _
                  rw [LU.get_set_of_ne _ _ hne12, LU.get_set_self]
                · show ((s.snd.fst.set ⟨i, hi'⟩ (ROps.sqrt _)).set ⟨i + 1, h⟩ _).get ⟨i, hi'⟩ = _
                  rw [LU.get_set_of_ne _ _ hne12, LU.get_set_self]
                  rfl
              · have hjl : (j : ℕ) < i := by omega
                have h1 := hA j hjl
                refine ⟨?_, ?_⟩
                · show ((s.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ _).get j = _
                  rw [LU.get_set_of_ne _ _ (hne2 j (by omega)),
                    LU.get_set_of_ne _ _ (hne1 j hji)]
                  exact h1.1
                · show ((s.snd.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ _).get j = _
                  rw [LU.get_set_of_ne _ _ (hne2 j (by omega)),
                    LU.get_set_of_ne _ _ (hne1 j hji)]
                  exact h1.2
            · have hj1 : (j : ℕ) ≠ i + 1 := fun e => hj' ⟨e, hnext⟩
              have hj0 : (j : ℕ) ≠ i := by omega
              show ((s.snd.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ _).get j = 0
              rw [LU.get_set_of_ne _ _ (hne2 j hj1), LU.get_set_of_ne _ _ (hne1 j hj0)]
              exact hB j (by omega) (fun h' => hj0 h'.1)
            · have hj' : j = ⟨i + 1, h⟩ := Fin.ext hj
              subst hj'
              rw [hsecond', hbv]
              refine ⟨?_, ?_⟩
              · show ((s.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ ((a + d) / 2)).get ⟨i + 1, h⟩ = _
                rw [LU.get_set_self]
              · show ((s.snd.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ _).get ⟨i + 1, h⟩ = _
                rw [LU.get_set_self]
                rfl
          · simp only [hδ, ↓reduceIte]
            have hbv : ∀ first : Bool,
                SciLean.Theory.LinearAlgebra.Schur.blockVal a b c d first =
                  ⟨if first then (a + d) / 2 + Real.sqrt ((a - d) / 2 * ((a - d) / 2) + b * c)
                    else (a + d) / 2 - Real.sqrt ((a - d) / 2 * ((a - d) / 2) + b * c), 0⟩ := by
              intro first
              unfold SciLean.Theory.LinearAlgebra.Schur.blockVal
              dsimp only
              simp only [hδ, ↓reduceIte]
            refine ⟨⟨fun _ => hnext, fun _ => rfl⟩, fun j hj => ?_, fun j hj hj' => ?_,
              fun j hj _ => ?_⟩
            · by_cases hji : (j : ℕ) = i
              · have hj' : j = ⟨i, hi'⟩ := Fin.ext hji
                subst hj'
                rw [hstart', hbv]
                refine ⟨?_, ?_⟩
                · show ((s.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ _).get ⟨i, hi'⟩ = _
                  rw [LU.get_set_of_ne _ _ hne12, LU.get_set_self]
                  rfl
                · exact hB _ le_rfl (fun h' => hnsec h'.2)
              · have hjl : (j : ℕ) < i := by omega
                have h1 := hA j hjl
                refine ⟨?_, h1.2⟩
                show ((s.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ _).get j = _
                rw [LU.get_set_of_ne _ _ (hne2 j (by omega)), LU.get_set_of_ne _ _ (hne1 j hji)]
                exact h1.1
            · have hj0 : (j : ℕ) ≠ i := by
                intro e
                have : (j : ℕ) = i := e
                exact hj' ⟨by omega, hnext⟩ |>.elim
              exact hB j (by omega) (fun h' => hj0 h'.1)
            · have hj' : j = ⟨i + 1, h⟩ := Fin.ext hj
              subst hj'
              rw [hsecond', hbv]
              refine ⟨?_, ?_⟩
              · show ((s.fst.set ⟨i, hi'⟩ _).set ⟨i + 1, h⟩ _).get ⟨i + 1, h⟩ = _
                rw [LU.get_set_self]
                rfl
              · exact hB _ (by simp) (fun h' => by simp at h')
      · simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        exact eigInv_single t i hi' s ⟨hD, hA, hB, hC⟩ hnsec (fun h' => h h'.1)
  · intro s hs
    exact (hs.2.1 j j.2) |> fun h => by simpa using ⟨h.1, h.2⟩

end SciLean.Spec.LinearAlgebra.Schur

namespace SciLean.Spec.LinearAlgebra

open NumLean SciLean.Impl.LinearAlgebra SciLean.LinearAlgebra
open SciLean.Spec.LinearAlgebra.QR (ent mat)
open SciLean.Theory.LinearAlgebra.Schur (schurT iterateT maxItersT QRState blockEigs
  charpoly_eq_of_orthogonal_conj charpoly_map_eq_prod_blockEigs)

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `schur A cfg` at `ℝ`, read through `matrixEquiv`, is the Theory iteration `schurT` on
`matrixEquiv A`: `Q`, `T`, the status (`converged` iff the flag `conv`) and the iteration count.
Proof: routine (`Hessenberg.reduce_eq` for the start, `QR.mat_reindex`, `Hessenberg.mat_identity`;
`Schur.iterate_real`; `QR.matrixEquiv_reindex` for the results). -/
theorem matrixEquiv_schur (A : ℝ^[I, I]) (cfg : Config ℝ) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.schur A cfg).q).submatrix fromFin fromFin =
        (schurT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter).Q ∧
      (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.schur A cfg).t).submatrix fromFin fromFin =
        (schurT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter).T ∧
      ((Impl.LinearAlgebra.schur A cfg).status = .converged ↔
        (schurT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol
            cfg.maxIter).conv = true) ∧
      (Impl.LinearAlgebra.schur A cfg).iterations =
        (schurT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol
            cfg.maxIter).its := by
  have hred := Hessenberg.reduce_eq (A.reindex (J := Fin (nI * nI))) (Hessenberg.identity nI) 0
  rw [QR.mat_reindex, Hessenberg.mat_identity] at hred
  unfold Impl.LinearAlgebra.schur
  dsimp only
  generalize Hessenberg.reduce nI (A.reindex (J := Fin (nI * nI))) (Hessenberg.identity nI) 0 = r
    at hred ⊢
  obtain ⟨h, q⟩ := r
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hred
  dsimp only at h1 h2
  have hit := Schur.iterate_real cfg.tol (Schur.maxIters nI cfg.maxIter) h q
  generalize Schur.iterate nI cfg.tol (Schur.maxIters nI cfg.maxIter) h q = s at hit ⊢
  have hS : Schur.stateT s =
      schurT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter := by
    rw [hit, h1, h2]
    rfl
  rw [← hS]
  refine ⟨?_, ?_, ?_, rfl⟩
  · ext i j
    exact QR.matrixEquiv_reindex (I := I) (J := I) s.q i j
  · ext i j
    exact QR.matrixEquiv_reindex (I := I) (J := I) s.t i j
  · cases hcv : s.conv <;> simp [Schur.stateT, hcv]

/-- What `schur` computes, for every status: `Q` is orthogonal, `T` is upper Hessenberg, the
deflated part `E = Qᵀ A Q - T` has `‖E‖_F² ≤ 2 n² tol² ‖A‖_F²`, and on `converged` `T` is
quasi-upper-triangular.
Proof: routine (`matrixEquiv_schur`: the Impl iteration is the Theory recurrence `schurT`;
`Theory.LinearAlgebra.Schur.schurT_structure` and `schurT_backward`). -/
theorem schur_spec (A : ℝ^[I, I]) (cfg : Config ℝ) (s : SciLean.LinearAlgebra.Schur ℝ I)
    (hs : Impl.LinearAlgebra.schur A cfg = s) :
    (Tensor.matrixEquiv (K := ℝ) s.q).submatrix fromFin fromFin ∈ Matrix.orthogonalGroup (Fin nI)
        ℝ ∧
      IsUpperHessenberg ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin) ∧
      (∑ i, ∑ j, (Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) s.q).submatrix fromFin fromFin) *
            (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *
                (Tensor.matrixEquiv (K := ℝ) s.q).submatrix fromFin fromFin -
          (Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin) i j ^ 2 ≤
        2 * (nI : ℝ) ^ 2 * cfg.tol ^ 2 * ∑ i, ∑ j,
            (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin i j ^ 2) ∧
      (s.status = .converged →
          IsQuasiUpperTriangular ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin)) :=
          by
  subst hs
  obtain ⟨hq, ht, hc, -⟩ := matrixEquiv_schur A cfg
  obtain ⟨h1, h2, h3⟩ := Theory.LinearAlgebra.Schur.schurT_structure
    ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter
  have hb := Theory.LinearAlgebra.Schur.schurT_backward
    ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter
  rw [hq, ht]
  exact ⟨h1, h2, hb, fun hconv => h3 (hc.mp hconv)⟩

/-- Without inexact deflation (`cfg.tol ≤ 0`), `schur` is an exact orthogonal similarity for every
status: `A = Q T Qᵀ`.
Proof: routine (`matrixEquiv_schur`, `Theory.LinearAlgebra.Schur.schurT_exact`). -/
theorem schur_spec_exact (A : ℝ^[I, I]) (cfg : Config ℝ)
    (s : SciLean.LinearAlgebra.Schur ℝ I) (hs : Impl.LinearAlgebra.schur A cfg = s)
    (htol : cfg.tol ≤ 0) :
    (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin =
      (Tensor.matrixEquiv (K := ℝ) s.q).submatrix fromFin fromFin *
          (Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin *
        Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) s.q).submatrix fromFin fromFin) := by
  subst hs
  obtain ⟨hq, ht, -, -⟩ := matrixEquiv_schur A cfg
  rw [hq, ht]
  exact Theory.LinearAlgebra.Schur.schurT_exact
      ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter
    htol

/-- `Schur.eigenvalues` at `ℝ` is the block reading: entry `i` of `(re, im)`, as a complex number, is
`blockEigs (matrixEquiv s.t) i`, for every `s`.
Proof: routine (`Schur.eigenvaluesFlat_spec` on the flat copy of `s.t`, `QR.mat_reindex`,
`LU.linearEquivFun_reindex`). -/
theorem eigenvalues_eq (s : SciLean.LinearAlgebra.Schur ℝ I) (i : Fin nI) :
    (⟨Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).1 (fromFin i),
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 (fromFin i)⟩ :
            ℂ) =
      blockEigs ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin) i := by
  have h := Schur.eigenvaluesFlat_spec (s.t.reindex (J := Fin (nI * nI))) i
  rw [QR.mat_reindex] at h
  unfold Impl.LinearAlgebra.Schur.eigenvalues
  dsimp only
  refine Complex.ext ?_ ?_
  · show Tensor.linearEquivFun (K := ℝ) ((Impl.LinearAlgebra.Schur.eigenvaluesFlat nI
      (s.t.reindex (J := Fin (nI * nI)))).1.reindex (J := I)) (fromFin i) = _
    rw [LU.linearEquivFun_reindex]
    exact h.1
  · show Tensor.linearEquivFun (K := ℝ) ((Impl.LinearAlgebra.Schur.eigenvaluesFlat nI
      (s.t.reindex (J := Fin (nI * nI)))).2.reindex (J := I)) (fromFin i) = _
    rw [LU.linearEquivFun_reindex]
    exact h.2

/-- The eigenvalues read by `Schur.eigenvalues` are those of `A` with multiplicity: with
`cfg.tol ≤ 0` and `converged`, the characteristic polynomial of `A`, mapped to `ℂ`, is
`∏ᵢ (X - (re i + im i * I))` for `(re, im) = s.eigenvalues`.
Proof: routine (`schur_spec_exact`: `A = Q T Qᵀ` with `Q` orthogonal, so `A` and `T` have the same
characteristic polynomial, `charpoly_eq_of_orthogonal_conj`; `T` is quasi-upper-triangular on
`converged` (`schur_spec`), so `charpoly_map_eq_prod_blockEigs`; `eigenvalues_eq`). -/
theorem schur_eigenvalues (A : ℝ^[I, I]) (cfg : Config ℝ)
    (s : SciLean.LinearAlgebra.Schur ℝ I) (hs : Impl.LinearAlgebra.schur A cfg = s)
    (htol : cfg.tol ≤ 0) (hc : s.status = .converged) :
    ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i, (Polynomial.X - Polynomial.C (⟨Tensor.linearEquivFun (K := ℝ)
        (Impl.LinearAlgebra.Schur.eigenvalues s).1 (fromFin i),
        Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.Schur.eigenvalues s).2 (fromFin i)⟩ :
            ℂ)) := by
  obtain ⟨hq, -, -, hquasi⟩ := schur_spec A cfg s hs
  have hex := schur_spec_exact A cfg s hs htol
  have hcp : ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin).charpoly =
      ((Tensor.matrixEquiv (K := ℝ) s.t).submatrix fromFin fromFin).charpoly :=
          charpoly_eq_of_orthogonal_conj hq hex
  rw [hcp, charpoly_map_eq_prod_blockEigs (hquasi hc)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eigenvalues_eq s i]

end SciLean.Spec.LinearAlgebra
