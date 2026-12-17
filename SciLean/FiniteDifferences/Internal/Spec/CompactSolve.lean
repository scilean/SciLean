/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Compact
public import SciLean.FiniteDifferences.Internal.Spec.CompactSystem

/-!
# Spec: the solve of the compact schemes at `ℝ`

What `Compact.applyPeriodic` and `Compact.applyClosed` return, from the theorems of the
tridiagonal solvers (`LinearAlgebra.Internal.Spec.Tridiagonal`), the bands and the right-hand side
(`CompactSystem.lean`) and the matrices of `Theory.FinDiff.Compact`.

* `Compact.applyPeriodic_spec`, `Compact.applyClosed_interior`, `Compact.applyClosed_closure`,
  `Compact.applyPeriodic_isSome`, `Compact.applyClosed_isSome`: the statements of
  `CompactSpec.lean`, the equations of the result and the solvability under diagonal dominance.
* `Compact.applyClosed_eq_some`: a result `some v` of `applyClosed` means `4 ≤ n`, a closure, and a
  result of `solveTridiagonal` on the bands.
* `Compact.applyPeriodic_mulVec`, `Compact.applyClosed_mulVec`: the result solves the Theory
  system `cyclicMatrix c.α n *ᵥ v = rightSide`, resp. `closedMatrix … *ᵥ v = rightSide`.
* `Compact.applyPeriodic_unique`, `Compact.applyClosed_unique`: under the dominance hypotheses
  the result is the only solution of the Theory system.
-/

@[expose] public section

namespace SciLean.Spec.FinDiff

open NumLean Matrix SciLean.FinDiff SciLean.Impl.FinDiff

/-! ### The periodic case -/

/-- A result `some v` of `applyPeriodic` solves the cyclic system of the bands: the result of the
solver, with the right-hand side `rightSide c true h u`.
Proof: routine (`solveCyclic_spec_real`). -/
theorem Compact.applyPeriodic_row {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u v : ℝ^[n])
    (hv : c.applyPeriodic h u = some v) (i : Fin n) :
    (Theory.FinDiff.Compact.cyclicMatrix c.α n *ᵥ (v[·])) i =
      (Impl.FinDiff.Compact.rightSide c true h u)[i] := by
  rw [← Compact.cycApply_bands]
  exact SciLean.Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec_real _ _ _ _ _ i hv

/-- The statement of `CompactSpec.lean`: the result of `applyPeriodic` satisfies the equations of
the scheme for the periodic extension `w` of the data.
Proof: routine (`applyPeriodic_row`, `cyclicMatrix_mulVec`, `rightSide_periodic`). -/
theorem Compact.applyPeriodic_spec {k n : ℕ} [NeZero n] (c : Compact ℝ k) (h : ℝ)
    (u v : ℝ^[n]) (w : ℤ → ℝ) (hw : ∀ i : ℤ, w (i + n) = w i)
    (hu : ∀ i : Fin n, u[i] = w i) (hv : c.applyPeriodic h u = some v) (i : Fin n) :
    c.α * v[(finRotate n).symm i] + v[i] + c.α * v[finRotate n i] =
      (∑ j : Fin k, c.rhs.weights[j] * w ((i : ℤ) + c.rhs.offsets[j])) / h ^ c.rhs.derivative := by
  have h1 := Compact.applyPeriodic_row c h u v hv i
  rw [Theory.FinDiff.Compact.cyclicMatrix_mulVec] at h1
  simp only [Tensor.Lemmas.getElem_eq_get] at h1 ⊢
  rw [h1]
  exact Compact.rightSide_periodic c h u w hw (fun j => by simpa [Tensor.Lemmas.getElem_eq_get] using hu j) i

/-- The solve is the Theory system: `cyclicMatrix c.α n *ᵥ v = rightSide`.
Proof: routine (`applyPeriodic_row`). -/
theorem Compact.applyPeriodic_mulVec {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u v : ℝ^[n])
    (hv : c.applyPeriodic h u = some v) :
    Theory.FinDiff.Compact.cyclicMatrix c.α n *ᵥ (v[·]) =
      (fun j => (Impl.FinDiff.Compact.rightSide c true h u)[j]) :=
  funext fun i => Compact.applyPeriodic_row c h u v hv i

/-- For `|c.α| < 1/2` the result of `applyPeriodic` is the only solution of the Theory system.
Proof: routine (`cyclicMatrix_mulVec_injective`). -/
theorem Compact.applyPeriodic_unique {k n : ℕ} (c : Compact ℝ k) (hα : |c.α| < 1 / 2) (h : ℝ)
    (u v : ℝ^[n]) (hv : c.applyPeriodic h u = some v) (x : Fin n → ℝ)
    (hx : Theory.FinDiff.Compact.cyclicMatrix c.α n *ᵥ x =
      (fun j => (Impl.FinDiff.Compact.rightSide c true h u)[j])) :
    x = (v[·]) :=
  Theory.FinDiff.Compact.cyclicMatrix_mulVec_injective hα n
    (hx.trans (Compact.applyPeriodic_mulVec c h u v hv).symm)

/-- The statement of `CompactSpec.lean`: `applyPeriodic` returns `some` for `|α| < 1/2`.
Proof: routine (`solveCyclic_isSome_of_dominant`, `bands_get`). -/
theorem Compact.applyPeriodic_isSome {k n : ℕ} (c : Compact ℝ k) (hα : |c.α| < 1 / 2) (h : ℝ)
    (u : ℝ^[n]) : (c.applyPeriodic h u).isSome := by
  refine SciLean.Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant _ _ _ _
    (fun i => ?_)
  simp only [Tensor.Lemmas.getElem_eq_get, (Compact.bands_get c true i).1, (Compact.bands_get c true i).2.1,
    (Compact.bands_get c true i).2.2, ↓reduceIte, abs_one]
  linarith [abs_nonneg c.α]

/-! ### The closed case -/

/-- A result `some v` of `applyClosed` means `4 ≤ n`, a closure `cl`, and a result of the
tridiagonal solver on the closed bands.
Proof: routine (unfold `applyClosed`). -/
theorem Compact.applyClosed_eq_some {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u v : ℝ^[n])
    (hv : c.applyClosed h u = some v) :
    4 ≤ n ∧ ∃ cl : Compact.Closure ℝ, c.closure = some cl ∧
      Impl.LinearAlgebra.Tridiagonal.solve (Impl.FinDiff.Compact.bands c false n).1
        (Impl.FinDiff.Compact.bands c false n).2.1 (Impl.FinDiff.Compact.bands c false n).2.2
        (Impl.FinDiff.Compact.rightSide c false h u) = some v := by
  unfold Compact.applyClosed at hv
  by_cases hn : n < 4
  · simp [hn] at hv
  · simp only [hn, ↓reduceIte] at hv
    refine ⟨by omega, ?_⟩
    cases hc : c.closure with
    | none => simp [hc] at hv
    | some cl =>
      simp only [hc] at hv
      exact ⟨cl, rfl, hv⟩

/-- A result `some v` of `applyClosed` solves the closed Theory system with the closure `cl`:
`closedMatrix c.α (narrowCoupling c) cl.α₀ n *ᵥ v = rightSide`.
Proof: routine (`solve_spec_real`, `triApply_bands`). -/
theorem Compact.applyClosed_mulVec {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (h : ℝ) (u v : ℝ^[n]) (hv : c.applyClosed h u = some v) :
    Theory.FinDiff.Compact.closedMatrix c.α (Impl.FinDiff.Compact.narrowCoupling c) cl.α₀ n *ᵥ
        (v[·]) = (fun j => (Impl.FinDiff.Compact.rightSide c false h u)[j]) := by
  obtain ⟨_, cl', hc', hs⟩ := Compact.applyClosed_eq_some c h u v hv
  funext i
  rw [← Compact.triApply_bands c cl hc]
  exact SciLean.Spec.LinearAlgebra.Tridiagonal.solve_spec_real _ _ _ _ _ hs i

/-- Under `|c.α| < 1/2`, `|α₀| < 1` the result of `applyClosed` is the only solution of the
closed Theory system.
Proof: routine (`closedMatrix_mulVec_injective`, `narrowCoupling_abs_lt`). -/
theorem Compact.applyClosed_unique {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (hα : |c.α| < 1 / 2) (hα₀ : |cl.α₀| < 1) (h : ℝ) (u v : ℝ^[n])
    (hv : c.applyClosed h u = some v) (x : Fin n → ℝ)
    (hx : Theory.FinDiff.Compact.closedMatrix c.α (Impl.FinDiff.Compact.narrowCoupling c) cl.α₀ n
      *ᵥ x = (fun j => (Impl.FinDiff.Compact.rightSide c false h u)[j])) :
    x = (v[·]) :=
  Theory.FinDiff.Compact.closedMatrix_mulVec_injective hα (Compact.narrowCoupling_abs_lt c hα) hα₀
    (Compact.applyClosed_eq_some c h u v hv).1
    (hx.trans (Compact.applyClosed_mulVec c cl hc h u v hv).symm)

/-- The statement of `CompactSpec.lean`: the interior equation in the rows `2 … n - 3`.
Proof: routine (`applyClosed_mulVec`, `closedMatrix_mulVec_interior`, `rightSide_closed_interior`). -/
theorem Compact.applyClosed_interior {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u v : ℝ^[n])
    (w : ℤ → ℝ) (hu : ∀ i : Fin n, u[i] = w i) (hv : c.applyClosed h u = some v)
    (hoff : ∀ j : Fin k, |c.rhs.offsets[j]| ≤ 2) (i : Fin n) (hi : 2 ≤ (i : ℕ))
    (hi' : (i : ℕ) + 3 ≤ n) :
    c.α * v[(⟨(i : ℕ) - 1, by omega⟩ : Fin n)] + v[i] +
        c.α * v[(⟨(i : ℕ) + 1, by omega⟩ : Fin n)] =
      (∑ j : Fin k, c.rhs.weights[j] * w ((i : ℤ) + c.rhs.offsets[j])) / h ^ c.rhs.derivative := by
  obtain ⟨_, cl, hc, _⟩ := Compact.applyClosed_eq_some c h u v hv
  have h1 := congrFun (Compact.applyClosed_mulVec c cl hc h u v hv) i
  rw [Theory.FinDiff.Compact.closedMatrix_mulVec_interior _ _ _ _ i hi hi'] at h1
  simp only [Tensor.Lemmas.getElem_eq_get] at h1 ⊢
  rw [h1]
  exact Compact.rightSide_closed_interior c h u w (fun j => by simpa [Tensor.Lemmas.getElem_eq_get] using hu j)
    hoff i hi hi'

/-- The statement of `CompactSpec.lean`: the closure rows at both ends.
Proof: routine (`applyClosed_mulVec`, `closedMatrix_mulVec_zero` and `_last`,
`rightSide_closed_zero` and `_last`). -/
theorem Compact.applyClosed_closure {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (h : ℝ) (u v : ℝ^[n]) (w : ℤ → ℝ) (hu : ∀ i : Fin n, u[i] = w i)
    (hv : c.applyClosed h u = some v) (hn : 4 ≤ n)
    (hoff : ∀ j : Fin 4, 0 ≤ cl.rhs.offsets[j] ∧ cl.rhs.offsets[j] ≤ 3) :
    v[(⟨0, by omega⟩ : Fin n)] + cl.α₀ * v[(⟨1, by omega⟩ : Fin n)] =
        (∑ j : Fin 4, cl.rhs.weights[j] * w (cl.rhs.offsets[j])) / h ^ cl.rhs.derivative ∧
      v[(⟨n - 1, by omega⟩ : Fin n)] + cl.α₀ * v[(⟨n - 2, by omega⟩ : Fin n)] =
        (-1) ^ cl.rhs.derivative *
          (∑ j : Fin 4, cl.rhs.weights[j] * w ((n : ℤ) - 1 - cl.rhs.offsets[j])) /
            h ^ cl.rhs.derivative := by
  have hu' : ∀ i : Fin n, u.get i = w i := fun j => by simpa [Tensor.Lemmas.getElem_eq_get] using hu j
  have hm := Compact.applyClosed_mulVec c cl hc h u v hv
  constructor
  · have h1 := congrFun hm ⟨0, by omega⟩
    rw [Theory.FinDiff.Compact.closedMatrix_mulVec_zero _ _ _ hn] at h1
    simp only [Tensor.Lemmas.getElem_eq_get] at h1 ⊢
    rw [h1]
    exact Compact.rightSide_closed_zero c cl hc h u w hu' hn hoff
  · have h1 := congrFun hm ⟨n - 1, by omega⟩
    rw [Theory.FinDiff.Compact.closedMatrix_mulVec_last _ _ _ hn] at h1
    simp only [Tensor.Lemmas.getElem_eq_get] at h1 ⊢
    rw [h1]
    exact Compact.rightSide_closed_last c cl hc h u w hu' hn hoff

/-- The statement of `CompactSpec.lean`: `applyClosed` returns `some` when the closed system is
strictly diagonally dominant (`|α| < 1/2`, `|α₀| < 1`, `4 ≤ n`).
Proof: routine (`solve_isSome_of_dominant`, `bands_get`, `narrowCoupling_abs_lt`). -/
theorem Compact.applyClosed_isSome {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (hα : |c.α| < 1 / 2) (hα₀ : |cl.α₀| < 1) (hn : 4 ≤ n) (h : ℝ)
    (u : ℝ^[n]) : (c.applyClosed h u).isSome := by
  have hcc : Compact.closureCoupling c = cl.α₀ := by
    unfold Compact.closureCoupling; rw [hc]
  have hβ := Compact.narrowCoupling_abs_lt c hα
  unfold Compact.applyClosed
  simp only [show ¬ n < 4 by omega, ↓reduceIte, hc]
  refine SciLean.Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant _ _ _ _ (fun i => ?_)
  simp only [Tensor.Lemmas.getElem_eq_get, (Compact.bands_get c false i).1, (Compact.bands_get c false i).2.1,
    (Compact.bands_get c false i).2.2, hcc, Bool.false_eq_true, ↓reduceIte, abs_one]
  have hnn := abs_nonneg (Impl.FinDiff.Compact.narrowCoupling c)
  have h0 := abs_nonneg c.α
  have h1 := abs_nonneg cl.α₀
  unfold Theory.FinDiff.Compact.closedLower Theory.FinDiff.Compact.closedUpper
  split_ifs <;> simp_all <;> linarith

end SciLean.Spec.FinDiff
