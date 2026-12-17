/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger.Internal.Spec.GroundState
public import SciLeanExamples.Schrodinger.Internal.Theory.DiscreteHamiltonian

/-!
# Schrödinger example: the computed iterate is the exact inverse iteration

At `ℝ`, with `h = L / n`, the node values `Vx = nodeValues V L n`, the shift
`σ = minEntry Vx - 1` and the bands `bands Vx h σ` of `H - σ`: the cyclic tridiagonal solve always
succeeds (`solve_isSome`) and solves `(H - σ) y = u` (`solve_spec_H`). `exactStep` is that exact
solve, `H` is the discrete Hamiltonian `discreteH` of the theory side, and the iterate of
`iterate` is a positive multiple of `exactStep` applied `k` times to the constant vector
(`iterate_eq_smul`). `energy_iterate_mul_eq` expresses the energy of the iterate as the quadratic
form of `H` on that unnormalized vector.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean SciLean.Impl.Examples.Schrodinger
open SciLean.Theory.Examples.Schrodinger (discreteH discreteH_apply)

section Index

variable {n : ℕ}

/-- The column `(i - 1) mod n` of the cyclic matrix is the index `i - 1` of `Fin n`. -/
theorem prev_index_eq [NeZero n] (i : Fin n) :
    (⟨((i : ℕ) + n - 1) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i - 1 := by
  apply Fin.ext
  rw [Fin.val_sub, Fin.val_one']
  have hi := i.2
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    show ((i : ℕ) + n - 1) % n = (n - 1 + (i : ℕ)) % n
    rw [show n - 1 + (i : ℕ) = (i : ℕ) + n - 1 by omega]
  · have : n = 1 := by omega
    subst this
    simp

/-- The column `(i + 1) mod n` of the cyclic matrix is the index `i + 1` of `Fin n`. -/
theorem next_index_eq [NeZero n] (i : Fin n) :
    (⟨((i : ℕ) + 1) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

end Index

section Solve

variable {n : ℕ}

/-- The entries of `H u` are those of the theory-side Hamiltonian `discreteH`. -/
theorem applyH_getElem_eq_discreteH [NeZero n] (Vx : ℝ^[n]) (h : ℝ) (u : ℝ^[n]) (i : Fin n) :
    (applyH Vx h u)[i] = discreteH h (fun j => Vx[j]) (fun j => u[j]) i := by
  rw [applyH_getElem, SciLean.Spec.FinDiff.laplacian1D_periodic_get, discreteH_apply]

/-- The second difference is linear: scaling `u` scales the entries of `H u`. -/
theorem applyH_smul_getElem (Vx : ℝ^[n]) (h c : ℝ) (u : ℝ^[n]) (i : Fin n) :
    (applyH Vx h (c • u))[i] = c * (applyH Vx h u)[i] := by
  have : NeZero n := NeZero.of_pos i.pos
  rw [applyH_getElem, applyH_getElem, SciLean.Spec.FinDiff.laplacian1D_periodic_get,
    SciLean.Spec.FinDiff.laplacian1D_periodic_get, smul_getElem]
  simp only [SciLean.Theory.FinDiff.periodicSecondDiff, smul_getElem]
  ring

/-- If `Vx ≥ σ + 1` at every node, the solve of `H - σ` succeeds for every right-hand side: the
matrix is strictly diagonally dominant. -/
theorem solve_isSome (Vx : ℝ^[n]) (h σ : ℝ) (hσ : ∀ i : Fin n, σ + 1 ≤ Vx[i]) (u : ℝ^[n]) :
    (LinearAlgebra.solveCyclicTridiagonal (bands Vx h σ).1 (bands Vx h σ).2.1
      (bands Vx h σ).2.2 u).isSome := by
  refine LinearAlgebra.solveCyclicTridiagonal_isSome_of_dominant _ _ _ u fun i => ?_
  obtain ⟨h1, h2, h3⟩ := bands_entries Vx h σ i
  rw [h1, h2, h3]
  have hp : 0 ≤ 1 / (2 * h ^ 2) := by positivity
  have hq : 0 ≤ 1 / h ^ 2 := by positivity
  have := hσ i
  have e : 1 / h ^ 2 = 1 / (2 * h ^ 2) + 1 / (2 * h ^ 2) := by ring
  rw [abs_neg, abs_of_nonneg hp, abs_of_nonneg (by linarith)]
  linarith

/-- A result `some y` of the solve satisfies `-Δ_h y / 2 + (Vx - σ) y = u` at every node. -/
theorem solve_spec_lap (Vx : ℝ^[n]) (h σ : ℝ) (u y : ℝ^[n])
    (hs : LinearAlgebra.solveCyclicTridiagonal (bands Vx h σ).1 (bands Vx h σ).2.1
      (bands Vx h σ).2.2 u = some y) (i : Fin n) :
    -(FinDiff.laplacian1D .periodic h y)[i] / 2 + (Vx[i] - σ) * y[i] = u[i] := by
  have : NeZero n := NeZero.of_pos i.pos
  have key := LinearAlgebra.solveCyclicTridiagonal_spec_real _ _ _ u y i hs
  unfold SciLean.Spec.LinearAlgebra.Tridiagonal.cycApply at key
  simp only [smul_eq_mul] at key
  obtain ⟨h1, h2, h3⟩ := bands_entries Vx h σ i
  rw [h1, h2, h3, prev_index_eq, next_index_eq] at key
  rw [SciLean.Spec.FinDiff.laplacian1D_periodic_get]
  simp only [SciLean.Theory.FinDiff.periodicSecondDiff]
  linear_combination key

/-- A result `some y` of the solve satisfies `(H y)[i] - σ * y[i] = u[i]` at every node. -/
theorem solve_spec_H (Vx : ℝ^[n]) (h σ : ℝ) (u y : ℝ^[n])
    (hs : LinearAlgebra.solveCyclicTridiagonal (bands Vx h σ).1 (bands Vx h σ).2.1
      (bands Vx h σ).2.2 u = some y) (i : Fin n) :
    (applyH Vx h y)[i] - σ * y[i] = u[i] := by
  rw [applyH_getElem, ← solve_spec_lap Vx h σ u y hs i]
  ring

end Solve

section ExactStep

variable {n : ℕ}

/-- The exact inverse-iteration step for the potential `V` on `n` nodes of a cell of length `L`:
the solution `y` of `(H - σ) y = u`, with `σ = minEntry Vx - 1`. The solve always succeeds
(`solve_isSome`), so the default `0` is never used. -/
noncomputable def exactStep (V : ℝ → ℝ) (L : ℝ) (u : ℝ^[n]) : ℝ^[n] :=
  let Vx : ℝ^[n] := nodeValues V L n
  let σ : ℝ := minEntry Vx - 1
  (LinearAlgebra.solveCyclicTridiagonal (bands Vx (L / (n : ℝ)) σ).1
    (bands Vx (L / (n : ℝ)) σ).2.1 (bands Vx (L / (n : ℝ)) σ).2.2 u).getD 0

/-- The solve of `H - σ` for `iterate` succeeds, and returns `exactStep`. -/
theorem solve_exactStep (V : ℝ → ℝ) (L : ℝ) (u : ℝ^[n]) :
    LinearAlgebra.solveCyclicTridiagonal
      (bands (nodeValues V L n) (L / (n : ℝ)) (minEntry (nodeValues V L n) - 1)).1
      (bands (nodeValues V L n) (L / (n : ℝ)) (minEntry (nodeValues V L n) - 1)).2.1
      (bands (nodeValues V L n) (L / (n : ℝ)) (minEntry (nodeValues V L n) - 1)).2.2 u =
      some (exactStep V L u) := by
  have hs := solve_isSome (nodeValues V L n) (L / (n : ℝ)) (minEntry (nodeValues V L n) - 1)
    (fun i => by have := minEntry_le (nodeValues V L n) i; linarith) u
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  unfold exactStep
  simp only [hy, Option.getD_some]

/-- `exactStep` solves `-Δ_h y / 2 + (V xᵢ - σ) yᵢ = uᵢ`, `σ = minEntry Vx - 1`. -/
theorem exactStep_spec_lap (V : ℝ → ℝ) (L : ℝ) (u : ℝ^[n]) (i : Fin n) :
    -(FinDiff.laplacian1D .periodic (L / (n : ℝ)) (exactStep V L u))[i] / 2 +
      ((nodeValues V L n)[i] - (minEntry (nodeValues V L n) - 1)) * (exactStep V L u)[i] =
      u[i] :=
  solve_spec_lap _ _ _ u _ (solve_exactStep V L u) i

/-- `exactStep` solves `(H - σ) y = u`, with `H = applyH` the matrix of the discrete problem and
`σ = minEntry Vx - 1`. -/
theorem exactStep_spec (V : ℝ → ℝ) (L : ℝ) (u : ℝ^[n]) (i : Fin n) :
    (applyH (nodeValues V L n) (L / (n : ℝ)) (exactStep V L u))[i] -
      (minEntry (nodeValues V L n) - 1) * (exactStep V L u)[i] = u[i] :=
  solve_spec_H _ _ _ u _ (solve_exactStep V L u) i

/-- `exactStep` solves `(H - σ) y = u` in the form of the theory-side Hamiltonian `discreteH`. -/
theorem exactStep_spec_discreteH [NeZero n] (V : ℝ → ℝ) (L : ℝ) (u : ℝ^[n]) (i : Fin n) :
    discreteH (L / (n : ℝ)) (fun j => (nodeValues V L n)[j]) (fun j => (exactStep V L u)[j]) i -
      (minEntry (nodeValues V L n) - 1) * (exactStep V L u)[i] = u[i] := by
  rw [← applyH_getElem_eq_discreteH]
  exact exactStep_spec V L u i

/-- `exactStep` is homogeneous: the solution of a scaled system is the scaled solution, because
the solution is unique (`H - σ` is positive definite). -/
theorem exactStep_smul (V : ℝ → ℝ) (L c : ℝ) (u : ℝ^[n]) :
    exactStep V L (c • u) = c • exactStep V L u := by
  refine SciLean.Spec.FinDiff.laplacian1D_periodic_injective (L / (n : ℝ))
    (Tensor.ofFn fun i : Fin n => (nodeValues V L n)[i] - (minEntry (nodeValues V L n) - 1))
    _ _ (fun i => ?_) (fun i => ?_)
  · rw [Tensor.Lemmas.getElem_ofFn]
    have := minEntry_le (nodeValues V L n) i
    linarith
  · have h1 := exactStep_spec_lap V L (c • u) i
    have h2 := exactStep_spec_lap V L u i
    have h3 : (FinDiff.laplacian1D .periodic (L / (n : ℝ)) (c • exactStep V L u))[i] =
        c * (FinDiff.laplacian1D .periodic (L / (n : ℝ)) (exactStep V L u))[i] := by
      have : NeZero n := NeZero.of_pos i.pos
      rw [SciLean.Spec.FinDiff.laplacian1D_periodic_get,
        SciLean.Spec.FinDiff.laplacian1D_periodic_get]
      simp only [SciLean.Theory.FinDiff.periodicSecondDiff, smul_getElem]
      ring
    rw [Tensor.Lemmas.getElem_ofFn, h3, smul_getElem]
    rw [smul_getElem] at h1
    linear_combination h1 - c * h2

end ExactStep

section Iterate

variable {n : ℕ}

/-- `exactStep` keeps positive vectors positive. -/
theorem exactStep_pos (V : ℝ → ℝ) (L : ℝ) (hn : 0 < n) (u : ℝ^[n]) (hu : ∀ i : Fin n, 0 < u[i])
    (i : Fin n) : 0 < (exactStep V L u)[i] := by
  refine solve_pos _ _ _ u _ hn (fun i => ?_) (fun i => ?_) (fun i => ?_) hu
    (solve_exactStep V L u) i
  · rw [(bands_entries _ _ _ i).1]
    exact neg_nonpos.2 (by positivity)
  · rw [(bands_entries _ _ _ i).2.2]
    exact neg_nonpos.2 (by positivity)
  · obtain ⟨h1, h2, h3⟩ := bands_entries (nodeValues V L n) (L / (n : ℝ))
      (minEntry (nodeValues V L n) - 1) i
    rw [h1, h2, h3]
    have := minEntry_le (nodeValues V L n) i
    have e : 1 / (L / (n : ℝ)) ^ 2 + ((nodeValues V L n)[i] - (minEntry (nodeValues V L n) - 1)) +
        -(1 / (2 * (L / (n : ℝ)) ^ 2)) + -(1 / (2 * (L / (n : ℝ)) ^ 2)) =
        (nodeValues V L n)[i] - minEntry (nodeValues V L n) + 1 := by ring
    rw [e]
    linarith

/-- The normalization of a positive vector is a positive multiple of it. -/
theorem normalize_eq_smul (h : ℝ) (hh : 0 < h) (hn : 0 < n) (y : ℝ^[n])
    (hy : ∀ i : Fin n, 0 < y[i]) : ∃ s : ℝ, 0 < s ∧ normalize h y = s • y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hS : 0 < h * ∑ i : Fin n, y[i] ^ 2 :=
    mul_pos hh (Finset.sum_pos (fun i _ => pow_pos (hy i) 2) Finset.univ_nonempty)
  refine ⟨1 / √(h * ‖y‖₂²), ?_, rfl⟩
  rw [rnormSq_eq_sum]
  exact one_div_pos.2 (Real.sqrt_pos.2 hS)

/-- A homogeneous map applied `k` times is homogeneous. -/
theorem iterate_smul_of {F : ℝ^[n] → ℝ^[n]} (hsm : ∀ (c : ℝ) (u : ℝ^[n]), F (c • u) = c • F u)
    (k : ℕ) (s : ℝ) (y : ℝ^[n]) : Nat.iterate F k (s • y) = s • Nat.iterate F k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hsm, ih]

/-- The loop of `iterate` is a positive multiple of the iterated exact step `F`, when `F` is the
solve of the system, homogeneous, and preserves positivity. -/
theorem loop_eq_smul (h : ℝ) (hh : 0 < h) (hn : 0 < n) (b : ℝ^[n] × ℝ^[n] × ℝ^[n])
    (F : ℝ^[n] → ℝ^[n])
    (hF : ∀ u, LinearAlgebra.solveCyclicTridiagonal b.1 b.2.1 b.2.2 u = some (F u))
    (hsm : ∀ (c : ℝ) (u : ℝ^[n]), F (c • u) = c • F u)
    (hpos : ∀ u : ℝ^[n], (∀ i : Fin n, 0 < u[i]) → ∀ i : Fin n, 0 < (F u)[i])
    (fuel : ℕ) :
    ∀ u : ℝ^[n], (∀ i : Fin n, 0 < u[i]) →
      ∃ c : ℝ, 0 < c ∧ loop h b fuel u = c • Nat.iterate F fuel u := by
  induction fuel with
  | zero => intro u _; exact ⟨1, one_pos, by simp [loop]⟩
  | succ fuel ih =>
    intro u hu
    obtain ⟨s, hs, hsn⟩ := normalize_eq_smul h hh hn (F u) (hpos u hu)
    have hposn : ∀ i : Fin n, 0 < (normalize h (F u))[i] := fun i => by
      rw [hsn, smul_getElem]
      exact mul_pos hs (hpos u hu i)
    obtain ⟨c, hc, hcl⟩ := ih (normalize h (F u)) hposn
    refine ⟨c * s, mul_pos hc hs, ?_⟩
    have e : loop h b (fuel + 1) u = loop h b fuel (normalize h (F u)) := by
      simp only [loop, hF u]
    rw [e, hcl, hsn, iterate_smul_of hsm, smul_smul, Function.iterate_succ_apply]

/-- The computed iterate is a positive multiple of the exact inverse iteration `exactStep`
applied `k` times to the constant vector. -/
theorem iterate_eq_smul (V : ℝ → ℝ) (L : ℝ) (k : ℕ) (hL : 0 < L) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧
      iterate V L n k =
        c • Nat.iterate (exactStep V L) k (Tensor.ofFn fun _ : Fin n => (1 : ℝ)) := by
  have hh : 0 < L / (n : ℝ) := div_pos hL (by exact_mod_cast hn)
  have hone : ∀ i : Fin n, 0 < (Tensor.ofFn fun _ : Fin n => (1 : ℝ) : ℝ^[n])[i] := fun i => by
    rw [Tensor.Lemmas.getElem_ofFn]; exact one_pos
  obtain ⟨s, hs, hsn⟩ := normalize_eq_smul (L / (n : ℝ)) hh hn _ hone
  have hg := normalize_good (L / (n : ℝ)) hh hn _ hone
  obtain ⟨c, hc, hcl⟩ := loop_eq_smul (L / (n : ℝ)) hh hn
    (bands (nodeValues V L n) (L / (n : ℝ)) (minEntry (nodeValues V L n) - 1))
    (exactStep V L) (fun u => solve_exactStep V L u) (fun c u => exactStep_smul V L c u)
    (fun u hu i => exactStep_pos V L hn u hu i) k _ hg.1
  refine ⟨c * s, mul_pos hc hs, ?_⟩
  have e : iterate V L n k = loop (L / (n : ℝ))
      (bands (nodeValues V L n) (L / (n : ℝ)) (minEntry (nodeValues V L n) - 1)) k
      (normalize (L / (n : ℝ)) (Tensor.ofFn fun _ : Fin n => (1 : ℝ))) := rfl
  rw [e, hcl, hsn, iterate_smul_of (fun c u => exactStep_smul V L c u), smul_smul]

/-- The energy of the state in the form of a sum: `h * ∑ i, u[i] * (H u)[i]`. -/
theorem energy_eq_sum (V : ℝ → ℝ) (L : ℝ) (u : ℝ^[n]) :
    energy V L u = L / (n : ℝ) *
      ∑ i : Fin n, u[i] * (applyH (nodeValues V L n) (L / (n : ℝ)) u)[i] := by
  unfold energy energyAt
  rw [inner_eq_sum]

/-- The energy of the iterate, times `∑ i, v[i] ^ 2`, is the quadratic form `∑ i, v[i] * (H v)[i]`
of the unnormalized exact iterate `v`: `exactStep` applied `k` times to the constant vector `1`. -/
theorem energy_iterate_mul_eq (V : ℝ → ℝ) (L : ℝ) (k : ℕ) (hL : 0 < L) (hn : 0 < n) :
    energy V L (iterate V L n k) *
        ∑ i : Fin n, (Nat.iterate (exactStep V L) k (Tensor.ofFn fun _ : Fin n => (1 : ℝ)))[i] ^ 2 =
      ∑ i : Fin n, (Nat.iterate (exactStep V L) k (Tensor.ofFn fun _ : Fin n => (1 : ℝ)))[i] *
        (applyH (nodeValues V L n) (L / (n : ℝ))
          (Nat.iterate (exactStep V L) k (Tensor.ofFn fun _ : Fin n => (1 : ℝ))))[i] := by
  obtain ⟨c, hc, he⟩ := iterate_eq_smul V L k hL hn
  have hg := (iterate_good V L hL hn k).2
  generalize Nat.iterate (exactStep V L) k (Tensor.ofFn fun _ : Fin n => (1 : ℝ)) = v at he ⊢
  rw [he] at hg ⊢
  have e1 : energy V L (c • v) = L / (n : ℝ) * (c ^ 2 *
      ∑ i : Fin n, v[i] * (applyH (nodeValues V L n) (L / (n : ℝ)) v)[i]) := by
    rw [energy_eq_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_getElem, applyH_smul_getElem]
    ring
  have e2 : L / (n : ℝ) * (c ^ 2 * ∑ i : Fin n, v[i] ^ 2) = 1 := by
    rw [← hg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_getElem]
    ring
  rw [e1]
  calc L / (n : ℝ) * (c ^ 2 *
        ∑ i : Fin n, v[i] * (applyH (nodeValues V L n) (L / (n : ℝ)) v)[i]) *
        ∑ i : Fin n, v[i] ^ 2
      = (∑ i : Fin n, v[i] * (applyH (nodeValues V L n) (L / (n : ℝ)) v)[i]) *
        (L / (n : ℝ) * (c ^ 2 * ∑ i : Fin n, v[i] ^ 2)) := by ring
    _ = _ := by rw [e2, mul_one]

end Iterate

end SciLean.Spec.Examples.Schrodinger
