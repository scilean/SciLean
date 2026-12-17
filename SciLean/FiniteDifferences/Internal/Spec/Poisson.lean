/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Operators
public import SciLean.FiniteDifferences.Internal.Spec.Laplacian
public import SciLean.LinearAlgebra.Direct
public import SciLean.LinearAlgebra.DirectSpec
public import SciLean.LinearAlgebra.Internal.Spec.Tridiagonal

/-!
# Spec: the 1D Poisson solve at `ℝ`

What `poisson1D` computes: it solves the system, and it succeeds for `h ≠ 0`.

* `secondCentral2_offsets_mem`, `band_mulVec_get`, `triApply_neg`: row `i` of `toMatrix *ᵥ u` is the
  tridiagonal row of the band, and negating the band negates the row.
* `poisson1D_spec`: a result `some u` has `-laplacian1D (.dirichlet left right) h u = f`
  (`solveTridiagonal_spec_real`, `tridiagonal_eq_toMatrix`, `apply_eq_toMatrix_mulVec`).
* `fwd_ok_laplacian`, `solve_isSome_laplacian`: on the band `(-a, 2a, -a)`, `a ≠ 0`, the forward
  sweep of `Tridiagonal.solve` has the pivots `a (k + 2) / (k + 1)` and `c'ₖ = -(k + 1) / (k + 2)`,
  so no pivot is zero (the invariant is that of `fwd_ok`, with the loop lemmas of the LinearAlgebra
  area's `Internal/Spec/Tridiagonal.lean`, which is not changed).
* `matEntryAt_dirichlet`, `tridiagonal_dirichlet_entries`, `poisson1D_isSome`: the band of
  `tridiagonal secondCentral2 (.dirichlet left right)` is `(1/h², -2/h², 1/h²)`, so the negated
  system is that band with `a = 1 / h²`.
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean SciLean.FinDiff

/-- The offsets of `secondCentral2` lie in `{-1, 0, 1}`. Proof: routine. -/
theorem secondCentral2_offsets_mem (j : Fin 3) :
    -1 ≤ (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[j] ∧
      (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[j] ≤ 1 := by
  have ho0 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(0 : Fin 3)] =
    -1 := rfl
  have ho1 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(1 : Fin 3)] =
    0 := rfl
  have ho2 : (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).offsets[(2 : Fin 3)] =
    1 := rfl
  fin_cases j
  · simp [ho0]
  · simp [ho1]
  · simp [ho2]

/-- Row `i` of `A *ᵥ u` for a matrix with the band `l, d, up` is the tridiagonal row `triApply`.
Proof: routine (`getElem_mulVec_fin` and the three indicator sums). -/
theorem band_mulVec_get {n : ℕ} (A : ℝ^[n, n]) (l d up u : ℝ^[n])
    (hA : Tensor.matrixEquiv (K := ℝ) A =
      Matrix.of fun i j : Fin n =>
        (if i = j then d[i] else 0) + (if (j : ℕ) + 1 = i then l[i] else 0) +
        (if (i : ℕ) + 1 = j then up[i] else 0)) (i : Fin n) :
    (A *ᵥ u)[i] = Spec.LinearAlgebra.Tridiagonal.triApply (l[·]) (d[·]) (up[·]) (u[·]) i := by
  rw [getElem_mulVec_fin]
  have hAij : ∀ j : Fin n, A[i, j] = (if i = j then d[i] else 0) +
      (if (j : ℕ) + 1 = i then l[i] else 0) + (if (i : ℕ) + 1 = j then up[i] else 0) :=
    fun j => congrFun (congrFun hA i) j
  simp only [hAij, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  unfold Spec.LinearAlgebra.Tridiagonal.triApply
  have s1 : ∑ x : Fin n, (if i = x then d[i] * u[x] else 0) = d[i] * u[i] := by simp
  have s2 : ∑ x : Fin n, (if (x : ℕ) + 1 = i then l[i] * u[x] else 0) =
      if h : 0 < (i : ℕ) then l[i] * u[(⟨(i : ℕ) - 1, by omega⟩ : Fin n)] else 0 := by
    by_cases h0 : 0 < (i : ℕ)
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin n)]
      · have : ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1 = i := by simp only; omega
        simp only [this, ↓reduceIte]
      · intro x _ hx
        have : (x : ℕ) + 1 ≠ i := fun e => hx (Fin.ext (by simp only; omega))
        simp [this]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · simp only [h0, ↓reduceDIte]
      exact Finset.sum_eq_zero fun x _ => by
        have : (x : ℕ) + 1 ≠ i := by omega
        simp [this]
  have s3 : ∑ x : Fin n, (if (i : ℕ) + 1 = x then up[i] * u[x] else 0) =
      if h : (i : ℕ) + 1 < n then up[i] * u[(⟨(i : ℕ) + 1, h⟩ : Fin n)] else 0 := by
    by_cases h0 : (i : ℕ) + 1 < n
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h0⟩ : Fin n)]
      · simp
      · intro x _ hx
        have : (i : ℕ) + 1 ≠ x := fun e => hx (Fin.ext (by simp only; omega))
        simp [this]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · simp only [h0, ↓reduceDIte]
      exact Finset.sum_eq_zero fun x _ => by
        have : (i : ℕ) + 1 ≠ x := by have := x.2; omega
        simp [this]
  rw [s1, s2, s3]
  simp only [smul_eq_mul]
  ring

/-- Negating the three bands negates the row. Proof: routine. -/
theorem triApply_neg {n : ℕ} (l d u x : Fin n → ℝ) (i : Fin n) :
    Spec.LinearAlgebra.Tridiagonal.triApply (fun j => -l j) (fun j => -d j) (fun j => -u j) x i =
      -Spec.LinearAlgebra.Tridiagonal.triApply l d u x i := by
  unfold Spec.LinearAlgebra.Tridiagonal.triApply
  simp only [smul_eq_mul, neg_mul]
  split_ifs <;> simp <;> ring

/-- A result `some u` of `poisson1D` solves `-u'' = f` with the Dirichlet values at the ghost
nodes.
Proof: routine (`solveTridiagonal_spec_real`; the band is the matrix, `tridiagonal_eq_toMatrix`
with `band_mulVec_get`; `apply_eq_toMatrix_mulVec` splits off the boundary values). -/
theorem poisson1D_spec {n : ℕ} (h : ℝ) (f u : ℝ^[n]) (left right : ℝ)
    (hu : poisson1D h f left right = some u) :
    -laplacian1D (.dirichlet left right) h u = f := by
  refine Tensor.Lemmas.ext fun i => ?_
  unfold poisson1D at hu
  have key := LinearAlgebra.solveTridiagonal_spec_real _ _ _ _ _ hu i
  set s2 : SciLean.FinDiff.Stencil ℝ 3 := Stencil.secondCentral2 with hs2
  have hband := Stencil.tridiagonal_eq_toMatrix (n := n) s2 (.dirichlet left right) h
    (by simp) (by simp) secondCentral2_offsets_mem
  have hrow := band_mulVec_get (s2.toMatrix (.dirichlet left right) h n) _ _ _ u hband i
  have hsplit := Stencil.apply_eq_toMatrix_mulVec s2 (.dirichlet left right) h u
  have hs := congrArg (fun v => v[i]) hsplit
  simp only [Tensor.Lemmas.getElem_add] at hs
  simp only [Tensor.Lemmas.getElem_neg, Tensor.Lemmas.getElem_add] at key ⊢
  have hn := triApply_neg ((s2.tridiagonal (.dirichlet left right) h n).1[·])
    ((s2.tridiagonal (.dirichlet left right) h n).2.1[·])
    ((s2.tridiagonal (.dirichlet left right) h n).2.2[·]) (u[·]) i
  have hlap : (laplacian1D (.dirichlet left right) h u)[i] = (s2.apply (.dirichlet left right) h u)[i] := rfl
  have hlap0 : (laplacian1D (.dirichlet left right) h (0 : ℝ^[n]))[i] =
    (s2.apply (.dirichlet left right) h (0 : ℝ^[n]))[i] := rfl
  rw [hlap]
  rw [hlap0] at key
  rw [hn, ← hrow] at key
  linarith

/-! ### The Thomas sweep on the Laplacian band -/

section Sweep

open SciLean.Spec.LinearAlgebra.Tridiagonal (get_set_self get_set_of_ne
  pivot FwdStep fwd_body)

variable {n : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y (Array ℝ)]
  [HasFlatRepr Y (Array ℝ) nY] [AddGroupOps Y] [SMul ℝ Y]

/-- On the band `(-a, 2a, -a)` (`a ≠ 0`) the forward sweep of the Thomas solve has the pivots
`βₖ = a (k + 2) / (k + 1)` and `c'ₖ = -(k + 1) / (k + 2)` (for `k + 1 < n`), so no pivot is zero
and the flag stays set.
Proof: routine (invariant of `forAllIn'_rco_result₃`, as `fwd_ok` for strict dominance). -/
theorem fwd_ok_laplacian (a : ℝ) (ha : a ≠ 0) (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hl : ∀ i (hi : i < n), 0 < i → lower.get ⟨i, hi⟩ = -a)
    (hd : ∀ i (hi : i < n), diag.get ⟨i, hi⟩ = 2 * a)
    (hu : ∀ i (hi : i < n), i + 1 < n → upper.get ⟨i, hi⟩ = -a)
    (body : (i : ℕ) → i ∈ (0...n : Std.Rco ℕ) → MProd (ℝ^[n]) (MProd (Y^[n]) Bool) →
      MProd (ℝ^[n]) (MProd (Y^[n]) Bool))
    (hbody : ∀ i (hi : i ∈ (0...n : Std.Rco ℕ)) s,
      body i hi s = FwdStep lower diag upper b i (Std.Rco.mem_iff.mp hi).2 s) :
    (ForAllIn'.forAllIn' (0...n : Std.Rco ℕ) ⟨upper, b, true⟩ body).snd.snd =
      true := by
  refine forAllIn'_rco_result₃ 0 n (Nat.zero_le _) ⟨upper, b, true⟩ body
    (fun k s => s.snd.snd = true ∧ ∀ i (hi : i < n), i < k → i + 1 < n →
      s.fst.get ⟨i, hi⟩ = -((i : ℝ) + 1) / ((i : ℝ) + 2))
    (fun s => s.snd.snd = true) ⟨rfl, fun i hi h => absurd h (Nat.not_lt_zero _)⟩ ?_
    (fun _ h => h.1)
  intro k hk s ⟨hs, hc⟩
  have hk' : k < n := (Std.Rco.mem_iff.mp hk).2
  have hp : pivot lower diag s.fst k hk' = a * ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    unfold pivot
    by_cases h0 : 0 < k
    · simp only [h0, ↓reduceDIte]
      rw [hd, hl k hk' h0, hc (k - 1) (by omega) (by omega) (by omega)]
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred h0
      rw [this]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) - 1 + 2 = (k : ℝ) + 1 := by ring
      rw [hk2]
      field_simp
      ring
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [h0, ↓reduceDIte, hd]
      push_cast
      ring
  have hpne : pivot lower diag s.fst k hk' ≠ 0 := by
    rw [hp]
    exact div_ne_zero (mul_ne_zero ha (by positivity)) (by positivity)
  rw [hbody]
  refine ⟨by simp [FwdStep, hpne, hs], fun i hi hik hi1 => ?_⟩
  simp only [FwdStep]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik | rfl
  · rw [get_set_of_ne _ _ (by simp only [ne_eq, Fin.mk.injEq]; omega), hc i hi hik hi1]
  · rw [get_set_self, hu i hk' hi1, hp]
    have hk1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (i : ℝ) + 2 ≠ 0 := by positivity
    field_simp

/-- The Thomas solve succeeds on the band `(-a, 2a, -a)` with `a ≠ 0` (the entries `lower[0]` and
`upper[n-1]` are ignored).
Proof: routine (`fwd_ok_laplacian`; the result is `some` iff the flag of the forward sweep is
set, as in `solve_isSome_of_dominant`). -/
theorem solve_isSome_laplacian (a : ℝ) (ha : a ≠ 0) (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hl : ∀ i (hi : i < n), 0 < i → lower.get ⟨i, hi⟩ = -a)
    (hd : ∀ i (hi : i < n), diag.get ⟨i, hi⟩ = 2 * a)
    (hu : ∀ i (hi : i < n), i + 1 < n → upper.get ⟨i, hi⟩ = -a) :
    (Impl.LinearAlgebra.Tridiagonal.solve lower diag upper b).isSome := by
  unfold Impl.LinearAlgebra.Tridiagonal.solve
  simp only [Id.run, bind, pure]
  rw [ite_eq_left_of_eq_true _ _ (eq_true
    (fwd_ok_laplacian a ha lower diag upper b hl hd hu _ ?_))]
  · rfl
  · exact fwd_body lower diag upper b

end Sweep

/-- The matrix entry of `secondCentral2` with Dirichlet values (the homogeneous part is zero
Dirichlet) is the Theory entry.
Proof: routine (`toMatrix_get_matEntryAt`, `toMatrix_secondCentral2_dirichlet`). -/
theorem matEntryAt_dirichlet {n : ℕ} (h left right : ℝ) (i j : Fin n) :
    matEntryAt (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3) (.dirichlet left right)
      h n i j = Theory.FinDiff.laplacianMatrix n h i j := by
  have e := congrFun (congrFun (toMatrix_secondCentral2_dirichlet n h) i) j
  rw [← e]
  show _ = (Stencil.toMatrix (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
    (.dirichlet 0 0) h n)[i, j]
  exact (Stencil.toMatrix_get_matEntryAt _ (.dirichlet 0 0) h n i j).symm

/-- The band of `tridiagonal secondCentral2 (.dirichlet left right)`: `(1/h², -2/h², 1/h²)`,
with `lower[0] = 0` and `upper[n-1] = 0`.
Proof: routine (`tridiagonal_get_of_ne_periodic`, `matEntryAt_dirichlet`, the entries of the
Theory matrix). -/
theorem tridiagonal_dirichlet_entries {n : ℕ} (h left right : ℝ) (i : Fin n) :
    ((Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).tridiagonal
        (.dirichlet left right) h n).1[i] = (if (i : ℕ) = 0 then 0 else 1 / h ^ 2) ∧
    ((Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).tridiagonal
        (.dirichlet left right) h n).2.1[i] = -2 / h ^ 2 ∧
    ((Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3).tridiagonal
        (.dirichlet left right) h n).2.2[i] = (if (i : ℕ) + 1 = n then 0 else 1 / h ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := tridiagonal_get_of_ne_periodic
    (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3) (.dirichlet left right)
    (by simp) h n i
  have hi := i.2
  refine ⟨?_, ?_, ?_⟩
  · show (Impl.FinDiff.Stencil.tridiagonal _ _ h n).1[i] = _
    rw [h1]
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have e : matEntryAt (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
          (.dirichlet left right) h n i ((i : ℕ) - 1) =
          Theory.FinDiff.laplacianMatrix n h i ⟨(i : ℕ) - 1, by omega⟩ :=
        matEntryAt_dirichlet h left right i ⟨(i : ℕ) - 1, by omega⟩
      rw [e]
      have c1 : ¬ (i = (⟨(i : ℕ) - 1, by omega⟩ : Fin n)) := by simp [Fin.ext_iff]; omega
      have c3 : ¬ ((i : ℕ) + 1 = ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ)) := by simp; omega
      have c2 : (((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1 = i) := by simp; omega
      simp only [Theory.FinDiff.laplacianMatrix, Matrix.of_apply, c1, c2, c3, ↓reduceIte]
      ring
  · show (Impl.FinDiff.Stencil.tridiagonal _ _ h n).2.1[i] = _
    rw [h2]
    have e : matEntryAt (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
        (.dirichlet left right) h n i i = Theory.FinDiff.laplacianMatrix n h i i :=
      matEntryAt_dirichlet h left right i i
    rw [e]
    have c2 : ¬ (((i : ℕ)) + 1 = i) := by omega
    simp only [Theory.FinDiff.laplacianMatrix, Matrix.of_apply, c2, ↓reduceIte]
    ring
  · show (Impl.FinDiff.Stencil.tridiagonal _ _ h n).2.2[i] = _
    rw [h3]
    by_cases h0 : (i : ℕ) + 1 = n
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : (i : ℕ) + 1 < n := by omega
      have e : matEntryAt (Stencil.secondCentral2 : SciLean.FinDiff.Stencil ℝ 3)
          (.dirichlet left right) h n i ((i : ℕ) + 1) =
          Theory.FinDiff.laplacianMatrix n h i ⟨(i : ℕ) + 1, hlt⟩ :=
        matEntryAt_dirichlet h left right i ⟨(i : ℕ) + 1, hlt⟩
      rw [e]
      have c1 : ¬ (i = (⟨(i : ℕ) + 1, hlt⟩ : Fin n)) := by simp [Fin.ext_iff]
      have c3 : ¬ (((⟨(i : ℕ) + 1, hlt⟩ : Fin n) : ℕ) + 1 = i) := by simp only; omega
      simp only [Theory.FinDiff.laplacianMatrix, Matrix.of_apply, c1, c3, ↓reduceIte]
      ring

/-- `poisson1D` succeeds for `h ≠ 0`.
Proof: routine (the negated band of `tridiagonal secondCentral2 (.dirichlet left right)` is
`(-1/h², 2/h², -1/h²)` by `tridiagonal_dirichlet_entries`; `solve_isSome_laplacian`). -/
theorem poisson1D_isSome {n : ℕ} (h : ℝ) (hh : h ≠ 0) (f : ℝ^[n]) (left right : ℝ) :
    (poisson1D h f left right).isSome := by
  unfold poisson1D
  show (Impl.LinearAlgebra.Tridiagonal.solve _ _ _ _).isSome
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  refine solve_isSome_laplacian (1 / h ^ 2) (by positivity) _ _ _ _ ?_ ?_ ?_
  · intro i hi h0
    have := (tridiagonal_dirichlet_entries h left right ⟨i, hi⟩).1
    rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_neg, this]
    simp [Nat.pos_iff_ne_zero.mp h0]
  · intro i hi
    have := (tridiagonal_dirichlet_entries h left right ⟨i, hi⟩).2.1
    rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_neg, this]
    ring
  · intro i hi hi1
    have := (tridiagonal_dirichlet_entries h left right ⟨i, hi⟩).2.2
    rw [← Tensor.Lemmas.getElem_eq_get, Tensor.Lemmas.getElem_neg, this]
    simp [Nat.ne_of_lt hi1]

end SciLean.Spec.FinDiff
