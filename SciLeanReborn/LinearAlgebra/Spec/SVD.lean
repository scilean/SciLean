module

public import SciLeanReborn.LinearAlgebra.Impl.SVD
public import SciLeanReborn.LinearAlgebra.Theory.Jacobi
public import SciLeanReborn.LinearAlgebra.Spec.QR
public import SciLeanReborn.LinearAlgebra.Spec.Hessenberg
public import SciLeanReborn.LinearAlgebra.Spec.Scalar
public import SciLeanReborn.LinearAlgebra.Spec.Schur

/-!
# Spec: the one-sided Jacobi kernels at `ℝ` are the Theory recurrence

The flat row-major storage of `Impl.LinearAlgebra.SVD` is read through `Spec…QR.ent`/`mat`
(`W` is `m × n`, `V` is `n × n`). Every kernel at `ℝ` is its mirror in `Theory/Jacobi.lean`, with no
hypothesis on the data:

* `colDots_real : colDots … w = colDotsT (mat w) i j`: the three accumulators of the row loop are
  the partial sums `psum` (`psum_succ`, `psum_all`), through `forAllIn'_rco_result₃`;
* `skip_real : skip tol α β γ = true ↔ skipT tol α β γ` (`req_real`, `rle_real`, `rabs_real`);
* `rotation_real : rotation α β γ = rotationT α β γ` (`rlt_real`, `rabs_real`; the rest agrees up
  to instance unfolding);
* `mat_rotateColsT : mat (rotateCols … a) = rotateColsT (mat a) i j c s` for all `i`, `j`, and
  `mat_rotateCols : mat (rotateCols … a) = mat a * jacobiRot n i j c s` for `i ≠ j`;
* `pair_real : stT (pair …) = pairT …`, with `stT` reading the flat state `(w, v, rot)` as
  `(mat w, mat v, rot)` (`by_cases` on `skipT`);
* `sweep_real : stT (sweep m n tol w v) = sweepT tol (mat w) (mat v)`: the outer loop is the fold
  of `sweepRowT` over `List.range i`, the inner loop the fold of `pairAtT` over
  `List.range' (i + 1) (j - (i + 1))` (both through `forAllIn'_rco_result₃`, the loop state read
  by `stM`);
* `iterate_real : itT (iterate m n tol fuel its w v) = iterateT tol fuel its (mat w) (mat v)`, by
  induction on the fuel.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.SVD

open NumLean SciLeanReborn.Impl.LinearAlgebra SciLeanReborn.Theory.LinearAlgebra.SVD Matrix
open SciLeanReborn.Spec.LinearAlgebra.QR (ent mat vec get_flatIdx ent_set mat_apply)
open SciLeanReborn.Spec.LinearAlgebra.Hessenberg (forAllIn'_rco_result₃)

variable {m n : ℕ}

/-- The partial sum `Σ_{r < k} f r` over `Fin m`.
Proof: not applicable (definition). -/
noncomputable def psum (k : ℕ) (f : Fin m → ℝ) : ℝ := ∑ r : Fin m, if (r : ℕ) < k then f r else 0

/-- `psum 0 f = 0`.
Proof: routine. -/
theorem psum_zero (f : Fin m → ℝ) : psum 0 f = 0 := by simp [psum]

/-- `psum (k + 1) f = psum k f + f k` for `k < m`.
Proof: routine (`if r < k + 1` is `if r < k` plus `if r = k`). -/
theorem psum_succ (f : Fin m → ℝ) (k : ℕ) (hk : k < m) :
    psum (k + 1) f = psum k f + f ⟨k, hk⟩ := by
  have e : ∀ r : Fin m, (if (r : ℕ) < k + 1 then f r else 0) =
      (if (r : ℕ) < k then f r else 0) + (if r = ⟨k, hk⟩ then f r else 0) := by
    intro r
    by_cases h1 : (r : ℕ) < k
    · have : r ≠ ⟨k, hk⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      simp [h1, this, show (r : ℕ) < k + 1 by omega]
    · by_cases h2 : (r : ℕ) = k
      · have : r = ⟨k, hk⟩ := Fin.ext h2
        simp [this]
      · have : r ≠ ⟨k, hk⟩ := fun e => h2 (by rw [e])
        simp [h1, this, show ¬ (r : ℕ) < k + 1 by omega]
  simp only [psum, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `psum m f` is the full sum.
Proof: routine. -/
theorem psum_all (f : Fin m → ℝ) : psum m f = ∑ r, f r := by
  simp [psum]

/-- `colDots` at `ℝ` is `colDotsT`: the three accumulators are the sums over the rows.
Proof: routine (`forAllIn'_rco_result₃`; invariant: the accumulators are `psum k` of the three
products; `psum_succ`, `psum_all`). -/
theorem colDots_real (i j : ℕ) (hi : i < n) (hj : j < n) (w : ℝ^[m * n]) :
    SVD.colDots m n i j hi hj w = colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold SVD.colDots
  simp only [Id.run]
  refine forAllIn'_rco_result₃ 0 m (Nat.zero_le _) _ _
    (fun k (s : MProd ℝ (MProd ℝ ℝ)) =>
      s.fst = psum k (fun r => mat w r ⟨i, hi⟩ * mat w r ⟨i, hi⟩) ∧
      s.snd.fst = psum k (fun r => mat w r ⟨j, hj⟩ * mat w r ⟨j, hj⟩) ∧
      s.snd.snd = psum k (fun r => mat w r ⟨i, hi⟩ * mat w r ⟨j, hj⟩))
    (fun s : MProd ℝ (MProd ℝ ℝ) =>
      (s.fst, s.snd.fst, s.snd.snd) = colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩) ?_ ?_ ?_
  · simp [psum_zero]
  · intro k hk s hs
    have hk' : k < m := (Std.Rco.mem_iff.mp hk).2
    simp only [LU.id_pure, psum_succ _ k hk', hs.1, hs.2.1, hs.2.2, get_flatIdx, mat_apply]
    exact ⟨trivial, trivial, trivial⟩
  · intro s hs
    simp only [colDotsT, hs.1, hs.2.1, hs.2.2, psum_all]

/-- `rotation` at `ℝ` is `rotationT`.
Proof: routine (`rlt_real`, `rabs_real`; the rest agrees up to instance unfolding). -/
theorem rotation_real (α β γ : ℝ) : SVD.rotation α β γ = rotationT α β γ := by
  unfold SVD.rotation rotationT
  simp only [rlt_real, rabs_real, decide_eq_true_eq]
  rfl

/-- `skip` at `ℝ` is `skipT`.
Proof: routine (`req_real`, `rle_real`, `rabs_real`). -/
theorem skip_real (tol α β γ : ℝ) : SVD.skip tol α β γ = true ↔ skipT tol α β γ := by
  unfold SVD.skip skipT
  simp only [req_real, rle_real, rabs_real, Bool.or_eq_true, decide_eq_true_eq]
  rfl

/-- `rotateCols` at `ℝ` is the entry-wise update `rotateColsT`, for every `i`, `j`, `c`, `s`.
Proof: routine (`LU.forAllIn'_rco_result` over the rows; invariant: the rows `< r₀` are those of
`rotateColsT`; `ent_set` for the two writes). -/
theorem mat_rotateColsT (i j : ℕ) (hi : i < n) (hj : j < n) (c s : ℝ) (a : ℝ^[m * n]) :
    mat (SVD.rotateCols m n i j hi hj c s a) = rotateColsT (mat a) ⟨i, hi⟩ ⟨j, hj⟩ c s := by
  unfold SVD.rotateCols
  simp only [Id.run, bind_pure]
  refine LU.forAllIn'_rco_result 0 m (Nat.zero_le _) _ _
    (fun r₀ b => ∀ (r : Fin m) (k : Fin n), ent b r k =
       if (r : ℕ) < r₀ then rotateColsT (mat a) ⟨i, hi⟩ ⟨j, hj⟩ c s r k else ent a r k)
    (fun b => mat b = rotateColsT (mat a) ⟨i, hi⟩ ⟨j, hj⟩ c s) ?_ ?_ ?_
  · intro r k; simp
  · intro r₀ hr₀ b hb r k
    have hr₀' : r₀ < m := (Std.Rco.mem_iff.mp hr₀).2
    simp only [LU.id_pure, ent_set, get_flatIdx]
    have hx : ent b ⟨r₀, hr₀'⟩ ⟨i, hi⟩ = ent a ⟨r₀, hr₀'⟩ ⟨i, hi⟩ := by
      rw [hb]; simp
    have hy : ent b ⟨r₀, hr₀'⟩ ⟨j, hj⟩ = ent a ⟨r₀, hr₀'⟩ ⟨j, hj⟩ := by
      rw [hb]; simp
    rw [hx, hy]
    by_cases hr : (r : ℕ) = r₀
    · have hr' : r = ⟨r₀, hr₀'⟩ := Fin.ext hr
      subst hr'
      by_cases h1 : (k : ℕ) = j
      · have hk : k = ⟨j, hj⟩ := Fin.ext h1
        subst hk
        simp [rotateColsT, mat_apply]
      · by_cases h2 : (k : ℕ) = i
        · have hk : k = ⟨i, hi⟩ := Fin.ext h2
          subst hk
          simp [rotateColsT, mat_apply, h1]
        · have hk1 : k ≠ ⟨j, hj⟩ := fun e => h1 (by rw [e])
          have hk2 : k ≠ ⟨i, hi⟩ := fun e => h2 (by rw [e])
          simp [rotateColsT, mat_apply, h1, h2, hk1, hk2, hb ⟨r₀, hr₀'⟩ k]
    · have e : (r : ℕ) < r₀ + 1 ↔ (r : ℕ) < r₀ := by omega
      simp only [hr, false_and, ↓reduceIte, e, hb r k]
  · intro b hb
    ext r k
    rw [mat_apply, hb r k]
    simp [r.2]

/-- `rotateCols` at `ℝ` is the product with the plane rotation `jacobiRot n i j c s`, for
`i ≠ j`.
Proof: routine (`mat_rotateColsT`, `rotateColsT_eq_mul`). -/
theorem mat_rotateCols (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) (c s : ℝ)
    (a : ℝ^[m * n]) :
    mat (SVD.rotateCols m n i j hi hj c s a) = mat a * jacobiRot n ⟨i, hi⟩ ⟨j, hj⟩ c s := by
  rw [mat_rotateColsT, rotateColsT_eq_mul]
  exact fun e => hij (congrArg Fin.val e)

/-- The flat sweep state `(w, v, rot)`, read as the Theory state `(mat w, mat v, rot)`.
Proof: not applicable (definition). -/
noncomputable def stT (S : ℝ^[m * n] × ℝ^[n * n] × Bool) : JState m n :=
  (mat S.1, mat S.2.1, S.2.2)

/-- `pair` at `ℝ` is `pairT`, for every state.
Proof: routine (`colDots_real`; `by_cases` on `skipT`, `skip_real`; `rotation_real`,
`mat_rotateColsT`). -/
theorem pair_real (tol : ℝ) (i j : ℕ) (hi : i < n) (hj : j < n) (w : ℝ^[m * n])
    (v : ℝ^[n * n]) (rot : Bool) :
    stT (SVD.pair m n tol i j hi hj w v rot) = pairT tol ⟨i, hi⟩ ⟨j, hj⟩ (mat w) (mat v) rot := by
  unfold SVD.pair pairT
  rw [colDots_real]
  by_cases h : skipT tol (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).1 (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).2.1
      (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).2.2
  · have h' := (skip_real _ _ _ _).mpr h
    simp only [h', h, ↓reduceIte]
    rfl
  · have h' : ¬ SVD.skip tol (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).1
        (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).2.1 (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).2.2 = true :=
      fun e => h ((skip_real _ _ _ _).mp e)
    simp only [h', h, ↓reduceIte, Bool.false_eq_true, rotation_real]
    simp only [stT, mat_rotateColsT]

/-- The loop state `⟨w, v, rot⟩` of `sweep`, read as the Theory state.
Proof: not applicable (definition). -/
noncomputable def stM (S : MProd (ℝ^[m * n]) (MProd (ℝ^[n * n]) Bool)) : JState m n :=
  (mat S.fst, mat S.snd.fst, S.snd.snd)

/-- `sweep` at `ℝ` is `sweepT`, for every `W`, `V` and `tol`.
Proof: routine (`forAllIn'_rco_result₃` for the outer loop over `i`, invariant: the state is the
fold of `sweepRowT` over `List.range i`; inside, `forAllIn'_rco_result₃` for the inner loop over
`j`, invariant: the fold of `pairAtT` over `List.range' (i + 1) (j - (i + 1))`; `pair_real`). -/
theorem sweep_real (tol : ℝ) (w : ℝ^[m * n]) (v : ℝ^[n * n]) :
    stT (SVD.sweep m n tol w v) = sweepT tol (mat w) (mat v) := by
  unfold SVD.sweep
  simp only [Id.run]
  refine forAllIn'_rco_result₃ 0 n (Nat.zero_le _) _ _
    (fun k (S : MProd (ℝ^[m * n]) (MProd (ℝ^[n * n]) Bool)) =>
      stM S = (List.range k).foldl (fun S i => sweepRowT tol i S) (mat w, mat v, false))
    (fun S => stT (S.fst, S.snd.fst, S.snd.snd) = sweepT tol (mat w) (mat v)) rfl ?_
    (fun S hS => hS)
  intro k hk S hS
  have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
  refine forAllIn'_rco_result₃ (k + 1) n hk' _ _
    (fun j (S' : MProd (ℝ^[m * n]) (MProd (ℝ^[n * n]) Bool)) =>
      stM S' = (List.range' (k + 1) (j - (k + 1))).foldl (fun S j => pairAtT tol k j S) (stM S))
    (fun S' => stM ⟨S'.fst, S'.snd.fst, S'.snd.snd⟩ =
      (List.range (k + 1)).foldl (fun S i => sweepRowT tol i S) (mat w, mat v, false))
    (by simp [stM]) ?_ ?_
  · intro j hj S' hS'
    have hj1 : k + 1 ≤ j := (Std.Rco.mem_iff.mp hj).1
    have hj2 : j < n := (Std.Rco.mem_iff.mp hj).2
    have e : j + 1 - (k + 1) = (j - (k + 1)) + 1 := by omega
    rw [e, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hS',
      show k + 1 + (j - (k + 1)) = j by omega]
    simp only [LU.id_pure, pairAtT, hk', hj2, and_self, ↓reduceDIte]
    exact pair_real tol k j hk' hj2 _ _ _
  · intro S' hS'
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hS]
    exact hS'

/-- The result `(w, v, its, conv)` of `iterate`, read as the Theory result.
Proof: not applicable (definition). -/
noncomputable def itT (S : ℝ^[m * n] × ℝ^[n * n] × ℕ × Bool) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℕ × Bool :=
  (mat S.1, mat S.2.1, S.2.2.1, S.2.2.2)

/-- The sweep loop `iterate` at `ℝ` is `iterateT`, for every `tol`, fuel, count and start.
Proof: routine (induction on the fuel; `sweep_real`). -/
theorem iterate_real (tol : ℝ) : ∀ (fuel its : ℕ) (w : ℝ^[m * n]) (v : ℝ^[n * n]),
    itT (SVD.iterate m n tol fuel its w v) = iterateT tol fuel its (mat w) (mat v)
  | 0, its, w, v => rfl
  | fuel + 1, its, w, v => by
    have h := sweep_real tol w v
    simp only [stT] at h
    simp only [SVD.iterate, iterateT, ← h]
    cases hr : (SVD.sweep m n tol w v).2.2
    · rfl
    · exact iterate_real tol fuel (its + 1) _ _

end SciLeanReborn.Spec.LinearAlgebra.SVD
