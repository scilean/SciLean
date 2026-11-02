module

public import SciLean.LinearAlgebra.Internal.Impl.SVD
public import SciLean.LinearAlgebra.Internal.Theory.Jacobi
public import SciLean.LinearAlgebra.Internal.Theory.JacobiFinish
public import SciLean.LinearAlgebra.Internal.Theory.EckartYoung
public import SciLean.LinearAlgebra.Internal.Theory.MinNorm
public import SciLean.LinearAlgebra.Internal.Spec.LeastSquares
public import SciLean.LinearAlgebra.Internal.Spec.Norm
public import SciLean.LinearAlgebra.Internal.Spec.QR
public import SciLean.LinearAlgebra.Internal.Spec.Hessenberg
public import SciLean.LinearAlgebra.Internal.Spec.Scalar
public import SciLean.LinearAlgebra.Internal.Spec.Schur

/-!
# Spec: one-sided Jacobi at `ℝ` is the Theory recurrence

The flat row-major storage of `Impl.LinearAlgebra.SVD` is read through `Spec…QR.ent`/`mat`
(`W` is `m × n`, `V` is `n × n`). Every kernel at `ℝ` is its mirror in `Theory/Jacobi.lean`, with no
hypothesis on the data:

* `colDots_real : colDots … w = colDotsT (mat w) i j`: the three accumulators of the row loop are
  the partial sums `psum` (`psum_succ`, `psum_all`), through `forAllIn'_rco_result₃`;
* `skip_real : skip m tol α β γ = true ↔ skipT tol α β γ` (`req_real`, `abs_real`);
* `rotation_real : rotation α β γ = rotationT α β γ` (`abs_real`; the rest agrees up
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

The final step (`Theory/JacobiFinish.lean`): `colNorms_real : vec (colNorms m n w) =
colNormsT (mat w)`, `order_real : order n σ = orderT (vec σ)` (the comparators agree), `perm_real : perm n σ k = sortPerm (vec σ) k`, and `finish_real` (the column loop with
its two row loops, `ent_colWrite`). `Spec.LinearAlgebra.matrixEquiv_svd` reads `svd A cfg` through
`Tensor.matrixEquiv`/`linearEquivFun` as `svdT (matrixEquiv A) cfg.tol cfg.maxIter` (`U`, `σ`, `V`,
`status = converged ↔ conv`, `iterations = its`), and `Spec.LinearAlgebra.svd_spec` has exactly
the base statement, from `svdT_spec`; `Spec.LinearAlgebra.svd_sigma_eq_singularValues` follows
from its last clause and `Theory.LinearAlgebra.SVD.sigma_eq_singularValues`, and
`Spec.LinearAlgebra.SVD.truncate_isMin` from it, `SVD.truncate_spec` and
`Theory.LinearAlgebra.SVD.eckart_young`.

The minimum-norm solve: `minNorm_cLoop` (the coefficients `(Σ_r u[r, i] b[r]) / σᵢ` of the kept
singular values) and `minNorm_xLoop` (`x = V *ᵥ c`) give `minNorm_real : vec (minNorm …) =
pinvSolve (mat u) (vec σ) (mat v) thr (vec b)` with `thr = rcond σ₀` (`0` for `n = 0`);
`Spec.LinearAlgebra.linearEquivFun_lstsqMinNorm` reads `lstsqMinNorm A b rcond cfg` through
`linearEquivFun` as `pinvSolve` of the factors of `svd A cfg` (and its `status` is that of the SVD),
and `Spec.LinearAlgebra.lstsqMinNorm_spec` has exactly the base statement, from the last clause of
`svd_spec` and `Theory.LinearAlgebra.SVD.IsSVD.pinvSolve_isMinNorm`.
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.SVD

open NumLean SciLean.Impl.LinearAlgebra SciLean.Theory.LinearAlgebra.SVD Matrix
open SciLean.LinearAlgebra (svdTruncate)
open SciLean.Theory.LinearAlgebra.SVD (pinvSolve)
open SciLean.Spec.LinearAlgebra.QR (ent mat vec get_flatIdx ent_set mat_apply)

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
Proof: routine (`abs_real`; the rest agrees up to instance unfolding). -/
theorem rotation_real (α β γ : ℝ) : SVD.rotation α β γ = rotationT α β γ := by
  unfold SVD.rotation rotationT
  simp only [abs_real]
  rfl

/-- `skip` at `ℝ` is `skipT`.
Proof: routine (`req_real`, `abs_real`). -/
theorem skip_real (m : ℕ) (tol α β γ : ℝ) : SVD.skip m tol α β γ = true ↔ skipT tol α β γ := by
  unfold SVD.skip skipT
  simp only [isTiny_real, abs_real, Bool.or_eq_true, decide_eq_true_eq]
  rfl

/-- `rotateCols` at `ℝ` is the entry-wise update `rotateColsT`, for every `i`, `j`, `c`, `s`.
Proof: routine (`forAllIn'_rco_result` over the rows; invariant: the rows `< r₀` are those of
`rotateColsT`; `ent_set` for the two writes). -/
theorem mat_rotateColsT (i j : ℕ) (hi : i < n) (hj : j < n) (c s : ℝ) (a : ℝ^[m * n]) :
    mat (SVD.rotateCols m n i j hi hj c s a) = rotateColsT (mat a) ⟨i, hi⟩ ⟨j, hj⟩ c s := by
  unfold SVD.rotateCols
  simp only [Id.run, bind_pure]
  refine forAllIn'_rco_result 0 m (Nat.zero_le _) _ _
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
  · have h' := (skip_real m _ _ _ _).mpr h
    simp only [h', h, ↓reduceIte]
    rfl
  · have h' : ¬ SVD.skip m tol (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).1
        (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).2.1 (colDotsT (mat w) ⟨i, hi⟩ ⟨j, hj⟩).2.2 = true :=
      fun e => h ((skip_real m _ _ _ _).mp e)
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

/-! ### The final step -/

/-- `colNorms` at `ℝ` is `colNormsT`.
Proof: routine (`forAllIn'_rco_result` over the columns, invariant: the entries `< j₀` are
`colNormsT`, the others `0`; the inner sum loop by `Hessenberg.forAllIn'_add_sum`; `vec_set`). -/
theorem colNorms_real (w : ℝ^[m * n]) : vec (SVD.colNorms m n w) = colNormsT (mat w) := by
  unfold SVD.colNorms
  simp only [Id.run, bind_pure]
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) _ _
    (fun j₀ S => ∀ k : Fin n, vec S k = if (k : ℕ) < j₀ then colNormsT (mat w) k else 0)
    (fun S => vec S = colNormsT (mat w)) ?_ ?_ ?_
  · intro k; simp [QR.vec_zero]
  · intro j hj S hS k
    have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
    show vec (S.set ⟨j, hj'⟩ (ROps.sqrt (ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) (0 : ℝ)
      (fun r hr acc => acc + w.get (QR.flatIdx m n r j (Std.Rco.mem_iff.mp hr).2 hj') *
        w.get (QR.flatIdx m n r j (Std.Rco.mem_iff.mp hr).2 hj'))))) k = _
    rw [Hessenberg.forAllIn'_add_sum 0 m (Nat.zero_le _) le_rfl 0
      (fun r => mat w r ⟨j, hj'⟩ * mat w r ⟨j, hj'⟩)
      (fun r hr acc => acc + w.get (QR.flatIdx m n r j (Std.Rco.mem_iff.mp hr).2 hj') *
        w.get (QR.flatIdx m n r j (Std.Rco.mem_iff.mp hr).2 hj')) (fun r hr acc => rfl),
      Schur.vec_set, hS]
    by_cases hk : (k : ℕ) = j
    · have hk' : k = ⟨j, hj'⟩ := Fin.ext hk
      subst hk'
      simp only [↓reduceIte, lt_add_one, zero_add, Nat.zero_le, true_and, Fin.is_lt, colNormsT]
      rfl
    · have hk' : k ≠ ⟨j, hj'⟩ := fun e => hk (by rw [e])
      have e : (k : ℕ) < j + 1 ↔ (k : ℕ) < j := by omega
      simp only [hk', ↓reduceIte, e]
  · intro S hS
    funext k
    rw [hS k]
    simp [k.2]

/-- `order` at `ℝ` is `orderT`: the comparators agree .
Proof: routine (unfold). -/
theorem order_real (σ : ℝ^[n]) : SVD.order n σ = orderT (vec σ) := rfl

/-- `perm` at `ℝ` is `sortPerm`.
Proof: routine (`order_real`, `sortPerm_apply`). -/
theorem perm_real (σ : ℝ^[n]) (k : Fin n) : SVD.perm n σ k = sortPerm (vec σ) k := by
  rw [sortPerm_apply]
  simp only [SVD.perm, order_real]

/-- A loop over the rows `r < p` that writes `g r` at `(r, k)` of a flat `p × q` matrix: the
column `k` becomes `g`, the others are unchanged.
Proof: routine (`forAllIn'_rco_result`; invariant: the rows `< r₀` of column `k` are written;
`ent_set`). -/
theorem ent_colWrite {p q : ℕ} (k : ℕ) (hk : k < q) (g : Fin p → ℝ) (a : ℝ^[p * q])
    (f : (r : ℕ) → r ∈ (0...p : Std.Rco ℕ) → ℝ^[p * q] → ℝ^[p * q])
    (hf : ∀ r hr b, f r hr b =
      b.set (QR.flatIdx p q r k (Std.Rco.mem_iff.mp hr).2 hk) (g ⟨r, (Std.Rco.mem_iff.mp hr).2⟩))
    (r : Fin p) (c : Fin q) :
    ent (ForAllIn'.forAllIn' (0...p : Std.Rco ℕ) a f) r c =
      if (c : ℕ) = k then g r else ent a r c := by
  refine forAllIn'_rco_result 0 p (Nat.zero_le _) a f
    (fun r₀ b => ∀ (r : Fin p) (c : Fin q),
      ent b r c = if (c : ℕ) = k ∧ (r : ℕ) < r₀ then g r else ent a r c)
    (fun b => ent b r c = if (c : ℕ) = k then g r else ent a r c) ?_ ?_ ?_
  · intro r c; simp
  · intro r₀ hr₀ b hb r c
    have hr₀' : r₀ < p := (Std.Rco.mem_iff.mp hr₀).2
    rw [hf, ent_set, hb]
    by_cases h1 : (c : ℕ) = k
    · by_cases h2 : (r : ℕ) = r₀
      · have : r = ⟨r₀, hr₀'⟩ := Fin.ext h2
        subst this
        simp [h1]
      · have e : (r : ℕ) < r₀ + 1 ↔ (r : ℕ) < r₀ := by omega
        simp [h1, h2, e]
    · simp [h1]
  · intro b hb
    rw [hb r c]
    simp [r.2]

/-- `finish` at `ℝ` is `finishT`: `(U', σ', V')` read through `mat`, `vec`, `mat`.
Proof: routine (`forAllIn'_rco_result₃` over the columns `k`, invariant: the columns `< k` of the
three results are those of `finishT`, the others `0`; the two row loops by `ent_colWrite`, the
`σ'` write by `Schur.vec_set`; `perm_real` and `colNorms_real` for `π k` and `σ[π k]`, `req_real`
for the zero test). -/
theorem finish_real (w : ℝ^[m * n]) (v : ℝ^[n * n]) :
    (mat (SVD.finish m n w v).1, vec (SVD.finish m n w v).2.1, mat (SVD.finish m n w v).2.2) =
      finishT (mat w) (mat v) := by
  unfold SVD.finish
  simp only [Id.run]
  refine forAllIn'_rco_result₃ 0 n (Nat.zero_le _) _ _
    (fun k (S : MProd (ℝ^[m * n]) (MProd (ℝ^[n]) (ℝ^[n * n]))) =>
      (∀ r c, ent S.fst r c = if (c : ℕ) < k then (finishT (mat w) (mat v)).1 r c else 0) ∧
      (∀ c, vec S.snd.fst c = if (c : ℕ) < k then (finishT (mat w) (mat v)).2.1 c else 0) ∧
      (∀ r c, ent S.snd.snd r c = if (c : ℕ) < k then (finishT (mat w) (mat v)).2.2 r c else 0))
    (fun S => (mat S.fst, vec S.snd.fst, mat S.snd.snd) = finishT (mat w) (mat v)) ?_ ?_ ?_
  · refine ⟨fun r c => ?_, fun c => ?_, fun r c => ?_⟩ <;> simp [QR.ent_zero, QR.vec_zero]
  · intro k hk S hS
    have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
    have hj : SVD.perm n (SVD.colNorms m n w) ⟨k, hk'⟩ = sortPerm (colNormsT (mat w)) ⟨k, hk'⟩ := by
      rw [perm_real, colNorms_real]
    have hσ : (SVD.colNorms m n w).get (SVD.perm n (SVD.colNorms m n w) ⟨k, hk'⟩) =
        (finishT (mat w) (mat v)).2.1 ⟨k, hk'⟩ := by
      rw [finishT_sigma_apply, ← hj]
      show vec (SVD.colNorms m n w) _ = _
      rw [colNorms_real]
    have e : ∀ c : Fin n, (c : ℕ) ≠ k → ((c : ℕ) < k + 1 ↔ (c : ℕ) < k) := fun c hc => by omega
    simp only [bind, LU.id_pure]
    refine ⟨fun r c => ?_, fun c => ?_, fun r c => ?_⟩
    · refine (ent_colWrite k hk' (fun r => if isTiny ((SVD.colNorms m n w).get (SVD.perm n (SVD.colNorms m n w) ⟨k, hk'⟩))
          (LU.maxAbs (SVD.colNorms m n w)) = true then 0 else
          mat w r (SVD.perm n (SVD.colNorms m n w) ⟨k, hk'⟩) /
            (SVD.colNorms m n w).get (SVD.perm n (SVD.colNorms m n w) ⟨k, hk'⟩))
          S.fst _ (fun r hr b => rfl) r c).trans ?_
      rw [hS.1 r c]
      by_cases hc : (c : ℕ) = k
      · have : c = ⟨k, hk'⟩ := Fin.ext hc
        subst this
        simp only [lt_add_one, ↓reduceIte, hσ]
        simp only [isTiny_real, decide_eq_true_eq, finishT_U_apply, hj]
      · simp only [hc, ↓reduceIte, e c hc]
    · rw [Schur.vec_set, hS.2.1 c]
      by_cases hc : (c : ℕ) = k
      · have : c = ⟨k, hk'⟩ := Fin.ext hc
        subst this
        simp only [lt_add_one, ↓reduceIte, hσ]
      · have hc' : c ≠ ⟨k, hk'⟩ := fun h => hc (by rw [h])
        simp only [hc', ↓reduceIte, e c hc]
    · refine (ent_colWrite k hk' (fun r => mat v r (SVD.perm n (SVD.colNorms m n w) ⟨k, hk'⟩))
          S.snd.snd _ (fun r hr b => rfl) r c).trans ?_
      rw [hS.2.2 r c]
      by_cases hc : (c : ℕ) = k
      · have : c = ⟨k, hk'⟩ := Fin.ext hc
        subst this
        simp only [lt_add_one, ↓reduceIte, hj]
        rfl
      · simp only [hc, ↓reduceIte, e c hc]
  · intro S hS
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r c; show mat S.fst r c = _; rw [mat_apply, hS.1 r c]; simp [c.2]
    · funext c; show vec S.snd.fst c = _; rw [hS.2.1 c]; simp [c.2]
    · ext r c; show mat S.snd.snd r c = _; rw [mat_apply, hS.2.2 r c]; simp [c.2]

/-! ### The truncation -/

/-- A double loop over the rows `i < p` and columns `j < q` that adds `G i j` to the entry
`(i, j)` of a flat `p × q` matrix adds `G` entry-wise.
Proof: routine (`forAllIn'_rco_result` over the rows, and over the columns of the row `i₀`;
invariants: the entries of the rows `< i₀` (and of the row `i₀` for columns `< j₀`) have the
term added; `ent_set`). -/
theorem ent_addLoop {p q : ℕ} (G : Fin p → Fin q → ℝ) (a : ℝ^[p * q])
    (f : (i : ℕ) → i ∈ (0...p : Std.Rco ℕ) → ℝ^[p * q] → ℝ^[p * q])
    (hf : ∀ i (hi : i ∈ (0...p : Std.Rco ℕ)) (b : ℝ^[p * q]),
      f i hi b = ForAllIn'.forAllIn' (0...q : Std.Rco ℕ) b
        (fun j (hj : j ∈ (0...q : Std.Rco ℕ)) t =>
          t.set (QR.flatIdx p q i j (Std.Rco.mem_iff.mp hi).2 (Std.Rco.mem_iff.mp hj).2)
            (t.get (QR.flatIdx p q i j (Std.Rco.mem_iff.mp hi).2 (Std.Rco.mem_iff.mp hj).2) +
              G ⟨i, (Std.Rco.mem_iff.mp hi).2⟩ ⟨j, (Std.Rco.mem_iff.mp hj).2⟩)))
    (r : Fin p) (c : Fin q) :
    ent (ForAllIn'.forAllIn' (0...p : Std.Rco ℕ) a f) r c = ent a r c + G r c := by
  refine forAllIn'_rco_result 0 p (Nat.zero_le _) a f
    (fun i₀ b => ∀ (r : Fin p) (c : Fin q),
      ent b r c = ent a r c + if (r : ℕ) < i₀ then G r c else 0)
    (fun b => ent b r c = ent a r c + G r c) ?_ ?_ ?_
  · intro r c; simp
  · intro i₀ hi₀ b hb r c
    have hi₀' : i₀ < p := (Std.Rco.mem_iff.mp hi₀).2
    rw [hf i₀ hi₀ b]
    have key : ∀ (r : Fin p) (c : Fin q),
        ent (ForAllIn'.forAllIn' (0...q : Std.Rco ℕ) b
          (fun j (hj : j ∈ (0...q : Std.Rco ℕ)) t =>
            t.set (QR.flatIdx p q i₀ j hi₀' (Std.Rco.mem_iff.mp hj).2)
              (t.get (QR.flatIdx p q i₀ j hi₀' (Std.Rco.mem_iff.mp hj).2) +
                G ⟨i₀, hi₀'⟩ ⟨j, (Std.Rco.mem_iff.mp hj).2⟩))) r c =
          ent b r c + if (r : ℕ) = i₀ then G r c else 0 := by
      intro r c
      refine forAllIn'_rco_result 0 q (Nat.zero_le _) b _
        (fun j₀ t => ∀ (r : Fin p) (c : Fin q),
          ent t r c = ent b r c + if (r : ℕ) = i₀ ∧ (c : ℕ) < j₀ then G r c else 0)
        (fun t => ent t r c = ent b r c + if (r : ℕ) = i₀ then G r c else 0) ?_ ?_ ?_
      · intro r c; simp
      · intro j₀ hj₀ t ht r' c'
        have hj₀' : j₀ < q := (Std.Rco.mem_iff.mp hj₀).2
        simp only [ent_set, get_flatIdx]
        by_cases h : (r' : ℕ) = i₀ ∧ (c' : ℕ) = j₀
        · obtain ⟨h1, h2⟩ := h
          have e1 : r' = ⟨i₀, hi₀'⟩ := Fin.ext h1
          have e2 : c' = ⟨j₀, hj₀'⟩ := Fin.ext h2
          subst e1 e2
          simp only [and_self, ↓reduceIte]
          rw [ht]
          simp
        · simp only [h, ↓reduceIte]
          rw [ht]
          have : ((r' : ℕ) = i₀ ∧ (c' : ℕ) < j₀ + 1) ↔ ((r' : ℕ) = i₀ ∧ (c' : ℕ) < j₀) := by
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨h1, by omega⟩
            · rintro ⟨h1, h2⟩
              exact ⟨h1, by omega⟩
          simp only [this]
      · intro t ht
        rw [ht r c]
        simp [c.2]
    rw [key r c, hb r c]
    by_cases h1 : (r : ℕ) < i₀
    · have : (r : ℕ) ≠ i₀ := by omega
      simp [h1, this, show (r : ℕ) < i₀ + 1 by omega]
    · by_cases h2 : (r : ℕ) = i₀
      · simp [h2]
      · simp [h1, h2, show ¬ (r : ℕ) < i₀ + 1 by omega]
  · intro b hb
    rw [hb r c]
    simp [r.2]

/-- `truncateFlat` at `ℝ` is `svdTruncate` of the flat factors: the terms `l < min k n` are added
in order.
Proof: routine (`forAllIn'_rco_result` over `l`; invariant: the entries are `psum l` of the
terms; `ent_addLoop` for the row and column loops; `psum_succ`, `psum_zero`). -/
theorem truncateFlat_real (k : ℕ) (u : ℝ^[m * n]) (sigma : ℝ^[n]) (v : ℝ^[n * n]) :
    mat (SVD.truncateFlat m n k u sigma v) = svdTruncate (mat u) (vec sigma) (mat v) k := by
  unfold SVD.truncateFlat
  simp only [Id.run]
  refine forAllIn'_rco_result 0 (min k n) (Nat.zero_le _) _ _
    (fun l₀ t => ∀ (r : Fin m) (c : Fin n),
      ent t r c = psum l₀ (fun l => vec sigma l * mat u r l * mat v c l))
    (fun t => mat t = svdTruncate (mat u) (vec sigma) (mat v) k) ?_ ?_ ?_
  · intro r c
    rw [psum_zero]
    exact QR.ent_zero r c
  · intro l₀ hl₀ t ht r c
    have hl' : l₀ < n := lt_of_lt_of_le (Std.Rco.mem_iff.mp hl₀).2 (Nat.min_le_right k n)
    refine (ent_addLoop (fun i j => vec sigma ⟨l₀, hl'⟩ * mat u i ⟨l₀, hl'⟩ * mat v j ⟨l₀, hl'⟩)
      t _ (fun i hi b => rfl) r c).trans ?_
    rw [ht r c, psum_succ _ l₀ hl']
  · intro t ht
    ext r c
    rw [mat_apply, ht r c, svdTruncate_apply, psum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : (l : ℕ) < k
    · simp [h, l.2]
    · simp [h]

/-! ### The minimum-norm solve -/

/-- The coefficient loop of `minNorm`: entry `k` is `(Σ_r u[r, k] b[r]) / σₖ` if `0 < σₖ ∧ thr < σₖ`
and `0` otherwise.
Proof: routine (`forAllIn'_rco_result` over `i`, invariant: the entries `< i₀` are the
coefficients, the others `0`; the inner sum loop by `Hessenberg.forAllIn'_add_sum`; `vec_set`). -/
theorem minNorm_cLoop (K thr : ℝ) (u : ℝ^[m * n]) (sigma : ℝ^[n]) (b : ℝ^[m])
    (f : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → ℝ^[n] → ℝ^[n])
    (hf : ∀ i (hi : i ∈ (0...n : Std.Rco ℕ)) (s : ℝ^[n]), f i hi s =
      if (decide (0 < sigma.get ⟨i, (Std.Rco.mem_iff.mp hi).2⟩) &&
          decide (thr < sigma.get ⟨i, (Std.Rco.mem_iff.mp hi).2⟩) &&
          !isTiny (sigma.get ⟨i, (Std.Rco.mem_iff.mp hi).2⟩) K) = true then
        s.set ⟨i, (Std.Rco.mem_iff.mp hi).2⟩
          ((ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) (0 : ℝ) fun r hr acc =>
            acc + u.get (QR.flatIdx m n r i (Std.Rco.mem_iff.mp hr).2 (Std.Rco.mem_iff.mp hi).2) *
              b.get ⟨r, (Std.Rco.mem_iff.mp hr).2⟩) / sigma.get ⟨i, (Std.Rco.mem_iff.mp hi).2⟩)
      else s) (k : Fin n) :
    vec (ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) (0 : ℝ^[n]) f) k =
      if 0 < vec sigma k ∧ thr < vec sigma k then
        (∑ r : Fin m, mat u r k * vec b r) / vec sigma k else 0 := by
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) 0 f
    (fun i₀ s => ∀ k : Fin n, vec s k =
      if (k : ℕ) < i₀ then
        (if 0 < vec sigma k ∧ thr < vec sigma k then
          (∑ r : Fin m, mat u r k * vec b r) / vec sigma k else 0) else 0)
    (fun s => vec s k =
      if 0 < vec sigma k ∧ thr < vec sigma k then
        (∑ r : Fin m, mat u r k * vec b r) / vec sigma k else 0) ?_ ?_ ?_
  · intro k; simp [QR.vec_zero]
  · intro i hi s hs k
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    rw [hf i hi s]
    have e : ∀ k : Fin n, (k : ℕ) ≠ i → ((k : ℕ) < i + 1 ↔ (k : ℕ) < i) := fun k hk => by omega
    have hkey : (decide (0 < sigma.get ⟨i, hi'⟩) && decide (thr < sigma.get ⟨i, hi'⟩) &&
        !isTiny (sigma.get ⟨i, hi'⟩) K) =
        (decide (0 < sigma.get ⟨i, hi'⟩) && decide (thr < sigma.get ⟨i, hi'⟩)) := by
      rw [isTiny_real]
      by_cases h0 : 0 < sigma.get ⟨i, hi'⟩
      · simp [h0, h0.ne']
      · simp [h0]
    rw [hkey]
    by_cases hc : (decide (0 < sigma.get ⟨i, hi'⟩) && decide (thr < sigma.get ⟨i, hi'⟩)) = true
    · simp only [hc, ↓reduceIte]
      rw [Schur.vec_set, hs k]
      by_cases hk : k = ⟨i, hi'⟩
      · subst hk
        have hc' : 0 < vec sigma ⟨i, hi'⟩ ∧ thr < vec sigma ⟨i, hi'⟩ := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc
        rw [Hessenberg.forAllIn'_add_sum 0 m (Nat.zero_le _) le_rfl 0
          (fun r => mat u r ⟨i, hi'⟩ * vec b r)
          (fun r hr acc => acc + u.get (QR.flatIdx m n r i (Std.Rco.mem_iff.mp hr).2 hi') *
            b.get ⟨r, (Std.Rco.mem_iff.mp hr).2⟩) (fun r hr acc => rfl)]
        simp only [↓reduceIte, lt_add_one, hc', and_self, zero_add, Nat.zero_le, true_and]
        simp [Fin.is_lt]
        rfl
      · have hk' : (k : ℕ) ≠ i := fun e' => hk (Fin.ext e')
        simp only [hk, ↓reduceIte, e k hk']
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [hs k]
      have hc' : ¬ (0 < vec sigma ⟨i, hi'⟩ ∧ thr < vec sigma ⟨i, hi'⟩) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc
      by_cases hk : (k : ℕ) = i
      · have : k = ⟨i, hi'⟩ := Fin.ext hk
        subst this
        simp [hc']
      · simp only [e k hk]
  · intro s hs
    rw [hs k]
    simp [k.2]

/-- The solve loop of `minNorm`: `x[j] = Σ_i v[j, i] c[i]`, that is `V *ᵥ c`.
Proof: routine (`forAllIn'_rco_result` over `j`, `Hessenberg.forAllIn'_add_sum` for the inner
sum, `vec_set`). -/
theorem minNorm_xLoop (v : ℝ^[n * n]) (c : ℝ^[n])
    (f : (j : ℕ) → j ∈ (0...n : Std.Rco ℕ) → ℝ^[n] → ℝ^[n])
    (hf : ∀ j (hj : j ∈ (0...n : Std.Rco ℕ)) (x : ℝ^[n]), f j hj x =
      x.set ⟨j, (Std.Rco.mem_iff.mp hj).2⟩
        (ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) (0 : ℝ) fun i hi acc =>
          acc + v.get (QR.flatIdx n n j i (Std.Rco.mem_iff.mp hj).2 (Std.Rco.mem_iff.mp hi).2) *
            c.get ⟨i, (Std.Rco.mem_iff.mp hi).2⟩)) :
    vec (ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) (0 : ℝ^[n]) f) = mat v *ᵥ vec c := by
  refine forAllIn'_rco_result 0 n (Nat.zero_le _) 0 f
    (fun j₀ x => ∀ k : Fin n, vec x k = if (k : ℕ) < j₀ then (mat v *ᵥ vec c) k else 0)
    (fun x => vec x = mat v *ᵥ vec c) ?_ ?_ ?_
  · intro k; simp [QR.vec_zero]
  · intro j hj x hx k
    have hj' : j < n := (Std.Rco.mem_iff.mp hj).2
    rw [hf j hj x, Schur.vec_set, hx k,
      Hessenberg.forAllIn'_add_sum 0 n (Nat.zero_le _) le_rfl 0
        (fun i => mat v ⟨j, hj'⟩ i * vec c i)
        (fun i hi acc => acc + v.get (QR.flatIdx n n j i hj' (Std.Rco.mem_iff.mp hi).2) *
          c.get ⟨i, (Std.Rco.mem_iff.mp hi).2⟩) (fun i hi acc => rfl)]
    by_cases hk : k = ⟨j, hj'⟩
    · subst hk
      simp only [↓reduceIte, lt_add_one, zero_add, Nat.zero_le, true_and, Fin.is_lt]
      simp [Matrix.mulVec, dotProduct]
    · have hk' : (k : ℕ) ≠ j := fun e => hk (Fin.ext e)
      have e : (k : ℕ) < j + 1 ↔ (k : ℕ) < j := by omega
      simp only [hk, ↓reduceIte, e]
  · intro x hx
    funext k
    rw [hx k]
    simp [k.2]

/-- `minNorm` at `ℝ` is `pinvSolve` of the flat factors, with the threshold `rcond σ₀`.
Proof: routine (`minNorm_xLoop` and `minNorm_cLoop`; `Uᵀ *ᵥ b` is the sum over the rows). -/
theorem minNorm_real (rcond : ℝ) (u : ℝ^[m * n]) (sigma : ℝ^[n]) (v : ℝ^[n * n]) (b : ℝ^[m]) :
    vec (SVD.minNorm m n rcond u sigma v b) =
      pinvSolve (mat u) (vec sigma) (mat v)
        (if h : 0 < n then rcond * vec sigma ⟨0, h⟩ else 0) (vec b) := by
  unfold SVD.minNorm
  simp only [Id.run, bind, LU.id_pure]
  refine (minNorm_xLoop v _ _ (fun j hj x => rfl)).trans ?_
  unfold pinvSolve
  congr 1
  funext k
  refine (minNorm_cLoop _ _ u sigma b _ (fun i hi s => rfl) k).trans ?_
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rfl

end SciLean.Spec.LinearAlgebra.SVD

namespace SciLean.Spec.LinearAlgebra

open NumLean SciLean.Impl.LinearAlgebra SciLean.LinearAlgebra Matrix
open SciLean.Spec.LinearAlgebra.QR (ent mat vec)
open SciLean.Theory.LinearAlgebra.SVD (svdT svdT_spec iterateT maxSweepsT finishT pinvSolve)

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- `svd A cfg` at `ℝ`, read through `matrixEquiv` and `linearEquivFun`, is the Theory recurrence
`svdT` on `matrixEquiv A`: `U`, `σ`, `V`, the status (`converged` iff the flag `conv`) and the
sweep count.
Proof: routine (`SVD.iterate_real` from `QR.mat_reindex` and `Hessenberg.mat_identity`;
`SVD.finish_real`; `QR.matrixEquiv_reindex` and `LU.linearEquivFun_reindex` for the results). -/
theorem matrixEquiv_svd (A : ℝ^[I, J]) (cfg : Config ℝ) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.svd A cfg).u).submatrix fromFin fromFin =
        (svdT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter).1 ∧
      (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.svd A cfg).sigma ∘ fromFin) =
        (svdT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter).2.1 ∧
      (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.svd A cfg).v).submatrix fromFin fromFin =
        (svdT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol
            cfg.maxIter).2.2.1 ∧
      ((Impl.LinearAlgebra.svd A cfg).status = .converged ↔
        (svdT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol
            cfg.maxIter).2.2.2.2 = true) ∧
      (Impl.LinearAlgebra.svd A cfg).iterations =
        (svdT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol
            cfg.maxIter).2.2.2.1 := by
  have hit := SVD.iterate_real cfg.tol (Impl.LinearAlgebra.SVD.maxSweeps cfg.maxIter) 0
    (A.reindex (J := Fin (nI * nJ))) (Hessenberg.identity nJ)
  rw [QR.mat_reindex, Hessenberg.mat_identity] at hit
  unfold Impl.LinearAlgebra.svd
  dsimp only
  generalize Impl.LinearAlgebra.SVD.iterate nI nJ cfg.tol
    (Impl.LinearAlgebra.SVD.maxSweeps cfg.maxIter) 0 (A.reindex (J := Fin (nI * nJ)))
    (Hessenberg.identity nJ) = r at hit ⊢
  obtain ⟨w, v, its, conv⟩ := r
  have hfin := SVD.finish_real w v
  generalize Impl.LinearAlgebra.SVD.finish nI nJ w v = f at hfin ⊢
  obtain ⟨u, sigma, v'⟩ := f
  have hS : svdT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter =
      ((finishT (mat w) (mat v)).1, (finishT (mat w) (mat v)).2.1, (finishT (mat w) (mat v)).2.2,
        its, conv) := by
    simp only [svdT]
    rw [show maxSweepsT cfg.maxIter = Impl.LinearAlgebra.SVD.maxSweeps cfg.maxIter from rfl,
      ← hit]
    rfl
  rw [hS, ← hfin]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · ext i j
    exact QR.matrixEquiv_reindex (I := I) (J := J) u i j
  · funext k
    exact LU.linearEquivFun_reindex (I := J) sigma k
  · ext i j
    exact QR.matrixEquiv_reindex (I := J) (J := J) v' i j
  · cases conv <;> simp

/-- What `svd` computes (the base `svd_spec`): for every status `V` is orthogonal, `A = U Σ Vᵀ`,
`σ` is nonnegative and nonincreasing, the columns of `U` with `σⱼ = 0` are zero and those with
`σⱼ > 0` are unit vectors; on `converged` `|uᵢᵀ uⱼ| ≤ max cfg.tol 0` for `i ≠ j`, and with
`cfg.tol ≤ 0` it is an `IsSVD`.
Proof: routine (`matrixEquiv_svd`: the Impl is the Theory recurrence `svdT`;
`Theory.LinearAlgebra.SVD.svdT_spec`). -/
theorem svd_spec (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SciLean.LinearAlgebra.SVD ℝ I J)
    (hs : Impl.LinearAlgebra.svd A cfg = s) :
    (Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin ∈ Matrix.orthogonalGroup (Fin nJ)
        ℝ ∧
      (Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin =
        (Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin *
            Matrix.diagonal (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin) *
          Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin) ∧
      (∀ j, 0 ≤ Tensor.linearEquivFun (K := ℝ) s.sigma (fromFin j)) ∧
      Antitone (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin) ∧
      (∀ j, Tensor.linearEquivFun (K := ℝ) s.sigma (fromFin j) = 0 →
        ∀ i, (Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin i j = 0) ∧
      (∀ j, 0 < Tensor.linearEquivFun (K := ℝ) s.sigma (fromFin j) →
        (Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin) *
            (Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
          j j = 1) ∧
      (s.status = .converged → ∀ i j, i ≠ j →
        |(Matrix.transpose ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin) *
            (Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
          i j| ≤ max cfg.tol 0) ∧
      (s.status = .converged → cfg.tol ≤ 0 →
        IsSVD ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin)
            ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
          (Tensor.linearEquivFun (K := ℝ) s.sigma ∘
              fromFin) ((Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin)) := by
  subst hs
  obtain ⟨hu, hσ, hv, hc, -⟩ := matrixEquiv_svd A cfg
  set T := svdT ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter with
      hT
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    svdT_spec ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin) cfg.tol cfg.maxIter T.1
        T.2.1 T.2.2.1 T.2.2.2.1
      T.2.2.2.2 rfl
  have hσ' := congrFun hσ
  simp only [Function.comp_apply] at hσ'
  rw [hu, hσ, hv]
  simp only [hσ']
  exact ⟨h1, h2, h3, h4, h5, h6, fun hcv => h7 (hc.mp hcv), fun hcv => h8 (hc.mp hcv)⟩

/-- The singular values computed by `svd` on `converged` with `cfg.tol ≤ 0` are those of `A` (the
base `svd_sigma_eq_singularValues`).
Proof: routine (the last clause of `svd_spec` gives an `IsSVD`;
`Theory.LinearAlgebra.SVD.sigma_eq_singularValues`). -/
theorem svd_sigma_eq_singularValues (A : ℝ^[I, J]) (cfg : Config ℝ)
    (s : SciLean.LinearAlgebra.SVD ℝ I J) (hs : Impl.LinearAlgebra.svd A cfg = s)
    (hc : s.status = .converged) (htol : cfg.tol ≤ 0) (i : Fin nJ) :
    Tensor.linearEquivFun (K := ℝ) s.sigma (fromFin i) =
      (Matrix.toEuclideanLin
          ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin)).singularValues i :=
  Theory.LinearAlgebra.SVD.sigma_eq_singularValues ((svd_spec A cfg s hs).2.2.2.2.2.2.2 hc htol) i

/-- `SVD.truncate` at `ℝ` is `svdTruncate` of the factors of `s`, read through `matrixEquiv` and
`linearEquivFun`, for every `s`.
Proof: routine (`SVD.truncateFlat_real`; `QR.mat_reindex`, `LU.vec_reindex`, `QR.matrixEquiv_reindex`
for the reindexing in and out). -/
theorem matrixEquiv_truncate (s : SciLean.LinearAlgebra.SVD ℝ I J) (k : ℕ) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.SVD.truncate s k)).submatrix fromFin fromFin =
      svdTruncate ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
          (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin)
        ((Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin) k := by
  have h := SVD.truncateFlat_real (m := nI) (n := nJ) k (s.u.reindex (J := Fin (nI * nJ)))
    (s.sigma.reindex (J := Fin nJ)) (s.v.reindex (J := Fin (nJ * nJ)))
  rw [QR.mat_reindex, QR.vec_reindex, QR.mat_reindex] at h
  unfold Impl.LinearAlgebra.SVD.truncate
  ext i j
  rw [QR.matrixEquiv_reindex, ← h]
  rfl

/-- What `SVD.truncate` computes (the base `SVD.truncate_spec`): `svdTruncate` of the factors of
`s`, which has rank at most `k`; this holds for every `s : SVD ℝ I J`.
Proof: routine (`matrixEquiv_truncate`; `Theory.LinearAlgebra.SVD.rank_svdTruncate_le`). -/
theorem SVD.truncate_spec (s : SciLean.LinearAlgebra.SVD ℝ I J) (k : ℕ) :
    (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.SVD.truncate s k)).submatrix fromFin fromFin =
        svdTruncate ((Tensor.matrixEquiv (K := ℝ) s.u).submatrix fromFin fromFin)
            (Tensor.linearEquivFun (K := ℝ) s.sigma ∘ fromFin)
          ((Tensor.matrixEquiv (K := ℝ) s.v).submatrix fromFin fromFin) k ∧
      ((Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.SVD.truncate s k)).submatrix fromFin
          fromFin).rank ≤ k := by
  rw [matrixEquiv_truncate]
  exact ⟨rfl, Theory.LinearAlgebra.SVD.rank_svdTruncate_le _ _ _ k⟩

open scoped Matrix.Norms.L2Operator in
/-- Eckart–Young for `svd` (the base `SVD.truncate_isMin`): on `converged` with `cfg.tol ≤ 0`,
`SVD.truncate s k` is a best approximation of `A` of rank at most `k` in the spectral norm.
Proof: routine (the last clause of `svd_spec` gives an `IsSVD`; `SVD.truncate_spec` reads the
truncation as `svdTruncate`; `Theory.LinearAlgebra.SVD.eckart_young`). -/
theorem SVD.truncate_isMin (A : ℝ^[I, J]) (cfg : Config ℝ)
    (s : SciLean.LinearAlgebra.SVD ℝ I J) (hs : Impl.LinearAlgebra.svd A cfg = s)
    (hc : s.status = .converged) (htol : cfg.tol ≤ 0) (k : ℕ)
    (B : Matrix (Fin nI) (Fin nJ) ℝ) (hB : B.rank ≤ k) :
    ‖(Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin -
        (Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.SVD.truncate s k)).submatrix fromFin
            fromFin‖ ≤
      ‖(Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin - B‖ := by
  rw [(SVD.truncate_spec s k).1]
  exact Theory.LinearAlgebra.SVD.eckart_young ((svd_spec A cfg s hs).2.2.2.2.2.2.2 hc htol) k B hB

/-- `lstsqMinNorm` at `ℝ`, read through `linearEquivFun`, is `pinvSolve` of the factors of
`s = svd A cfg` with the threshold `rcond σ₀` (`0` for `nJ = 0`), and its `status` is that of `s`.
Proof: routine (`SVD.minNorm_real` on the flat copies; `QR.mat_reindex`, `QR.vec_reindex` and
`LU.linearEquivFun_reindex` for the reindexing in and out). -/
theorem linearEquivFun_lstsqMinNorm (A : ℝ^[I, J]) (b : ℝ^[I]) (rcond : ℝ) (cfg : Config ℝ) :
    (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg).x ∘ fromFin) =
        pinvSolve
            ((Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.svd A cfg).u).submatrix fromFin
            fromFin)
          (Tensor.linearEquivFun (K := ℝ) (Impl.LinearAlgebra.svd A cfg).sigma ∘ fromFin)
          ((Tensor.matrixEquiv (K := ℝ) (Impl.LinearAlgebra.svd A cfg).v).submatrix fromFin fromFin)
          (if h : 0 < nJ then
            rcond * Tensor.linearEquivFun (K :=
                ℝ) (Impl.LinearAlgebra.svd A cfg).sigma (fromFin ⟨0, h⟩)
            else 0)
          (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin) ∧
      (Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg).status =
        (Impl.LinearAlgebra.svd A cfg).status := by
  have h := SVD.minNorm_real (m := nI) (n := nJ) rcond
    ((Impl.LinearAlgebra.svd A cfg).u.reindex (J := Fin (nI * nJ)))
    ((Impl.LinearAlgebra.svd A cfg).sigma.reindex (J := Fin nJ))
    ((Impl.LinearAlgebra.svd A cfg).v.reindex (J := Fin (nJ * nJ))) (b.reindex (J := Fin nI))
  rw [QR.mat_reindex, QR.vec_reindex, QR.mat_reindex, QR.vec_reindex] at h
  refine ⟨?_, rfl⟩
  funext k
  unfold Impl.LinearAlgebra.lstsqMinNorm
  dsimp only
  rw [Function.comp_apply, LU.linearEquivFun_reindex (I := J)]
  exact congrFun h k

/-- What `lstsqMinNorm` computes (the base `lstsqMinNorm_spec`): on `converged` with `rcond ≤ 0`
and `cfg.tol ≤ 0`, `x` minimizes `‖A x - b‖` and every other minimizer has at least its norm.
Proof: routine (`linearEquivFun_lstsqMinNorm`; the last clause of `svd_spec` gives an `IsSVD`;
`rcond σ₀ ≤ 0`; `Theory.LinearAlgebra.SVD.IsSVD.pinvSolve_isMinNorm`; squares to norms by
`norm_sq_resid`, `norm_sq_eq_dotProduct` and `sq_le_sq₀`). -/
theorem lstsqMinNorm_spec (A : ℝ^[I, J]) (b : ℝ^[I]) (rcond : ℝ) (cfg : Config ℝ)
    (r : Result ℝ (ℝ^[J])) (hr : Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg = r)
    (hc : r.status = .converged) (hrcond : rcond ≤ 0) (htol : cfg.tol ≤ 0) :
    (∀ y : ℝ^[J], ‖A *ᵥ r.x - b‖ ≤ ‖A *ᵥ y - b‖) ∧
      ∀ y : ℝ^[J], ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ r.x - b‖ → ‖r.x‖ ≤ ‖y‖ := by
  subst hr
  obtain ⟨hx, hst⟩ := linearEquivFun_lstsqMinNorm A b rcond cfg
  generalize hs : Impl.LinearAlgebra.svd A cfg = s at hx hst
  have hconv : s.status = .converged := by rw [← hst]; exact hc
  have hspec := svd_spec A cfg s hs
  have hIsSVD := hspec.2.2.2.2.2.2.2 hconv htol
  have hσ0 : ∀ h : 0 < nJ, 0 ≤ Tensor.linearEquivFun (K := ℝ) s.sigma (fromFin ⟨0, h⟩) :=
      fun h => hspec.2.2.1 _
  have hthr : (if h : 0 < nJ then rcond *
      Tensor.linearEquivFun (K := ℝ) s.sigma (fromFin ⟨0, h⟩) else 0) ≤ 0 := by
    split_ifs with h
    · exact mul_nonpos_of_nonpos_of_nonneg hrcond (hσ0 h)
    · exact le_rfl
  obtain ⟨h1, h2⟩ := Theory.LinearAlgebra.SVD.IsSVD.pinvSolve_isMinNorm hIsSVD hthr
    (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)
  rw [← hx] at h1 h2
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · have := h1 (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin)
    rw [← QR.norm_sq_resid, ← QR.norm_sq_resid] at this
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  · have hy' : ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
      (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) -
          (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) ⬝ᵥ
        ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
            (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) -
          (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) ≤
        ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
            (Tensor.linearEquivFun (K := ℝ)
            (Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg).x ∘ fromFin) -
                (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) ⬝ᵥ
        ((Tensor.matrixEquiv (K := ℝ) A).submatrix fromFin fromFin *ᵥ
            (Tensor.linearEquivFun (K := ℝ)
            (Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg).x ∘ fromFin) -
                (Tensor.linearEquivFun (K := ℝ) b ∘ fromFin)) := by
      rw [← QR.norm_sq_resid, ← QR.norm_sq_resid]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    have := h2 (Tensor.linearEquivFun (K := ℝ) y ∘ fromFin) hy'
    rw [← norm_sq_eq_dotProduct, ← norm_sq_eq_dotProduct] at this
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

end SciLean.Spec.LinearAlgebra
