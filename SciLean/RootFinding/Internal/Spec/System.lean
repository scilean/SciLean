/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.RootFinding.Types
public import SciLean.RootFinding.Internal.Impl.System
public import SciLean.RootFinding.Internal.Theory.Newton
public import SciLean.LinearAlgebra.Internal.Spec.LU

/-!
# Spec: root finding for systems

`Impl.Roots.newtonSystem` satisfies the theorem of `SciLean.RootFinding` about systems,
at `ℝ`.
-/

@[expose] public section

namespace SciLean.Spec.Roots

open NumLean SciLean.Roots

/-- With `maxDamping = 0`, the damping loop accepts the full step: the step is `t`, the new
point is `x + t`, and the residual and Jacobian are those of `fjac (x + t)`.
Proof: routine (both exits of the loop at fuel `0` return the first trial). -/
theorem newtonSystemDamp_zero {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x : ℝ^[I]) (nF : ℝ) (t : ℝ^[I]) (calls : ℕ) :
    (Impl.Roots.newtonSystemDamp fjac x nF 0 t calls).x' = x + t ∧
      (Impl.Roots.newtonSystemDamp fjac x nF 0 t calls).fx' = (fjac (x + t)).1 ∧
      (Impl.Roots.newtonSystemDamp fjac x nF 0 t calls).jx' = (fjac (x + t)).2 := by
  unfold Impl.Roots.newtonSystemDamp
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- The undamped Newton iterates as `newtonSystem` computes them: `x₀`, then
`x + LU.solve lu (-F x)` while `LU.factor (DF x) = some lu` (and the point is kept once the
factorization fails). -/
noncomputable def newtonSystemSeq {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) : ℕ → ℝ^[I]
  | 0 => x0
  | k + 1 =>
    match Impl.LinearAlgebra.LU.factor (fjac (newtonSystemSeq fjac x0 k)).2 with
    | some lu => newtonSystemSeq fjac x0 k +
        Impl.LinearAlgebra.LU.solve lu (-(fjac (newtonSystemSeq fjac x0 k)).1)
    | none => newtonSystemSeq fjac x0 k

/-- A loop exit at the `k`-th iterate with `iterations = k` satisfies the conclusion of
`newtonSystemLoop_seq`.
Proof: routine. -/
theorem newtonSystemLoop_seq_of_stop {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) {k : ℕ} (r : Result (ℝ^[I]))
    (hx : r.x = newtonSystemSeq fjac x0 k) (hi : r.iterations = k) :
    k ≤ r.iterations ∧ r.x = newtonSystemSeq fjac x0 r.iterations ∧
      ∀ m, k ≤ m → m < r.iterations →
        ∃ lu, Impl.LinearAlgebra.LU.factor (fjac (newtonSystemSeq fjac x0 m)).2 = some lu :=
  ⟨hi.ge, by rw [hx, hi], fun m h1 h2 => absurd (hi ▸ h2) (by omega)⟩

/-- The outer loop of `newtonSystem` with `maxDamping = 0`, started after `k` steps at the `k`-th
iterate of `newtonSystemSeq`, returns the iterate with index `iterations`, and every step `m`
it took (`k ≤ m < iterations`) had a successful factorization.
Proof: routine (induction on the fuel; `newtonSystemDamp_zero` for the step). -/
theorem newtonSystemLoop_seq {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ) :
    ∀ (fuel k evals : ℕ),
      let r := Impl.Roots.newtonSystemLoop fjac cfg 0 fuel k evals (newtonSystemSeq fjac x0 k)
        (fjac (newtonSystemSeq fjac x0 k)).1 (fjac (newtonSystemSeq fjac x0 k)).2
      k ≤ r.iterations ∧ r.x = newtonSystemSeq fjac x0 r.iterations ∧
        ∀ m, k ≤ m → m < r.iterations →
          ∃ lu, Impl.LinearAlgebra.LU.factor (fjac (newtonSystemSeq fjac x0 m)).2 = some lu
  | 0, k, evals => by
    intro r
    simp only [r, Impl.Roots.newtonSystemLoop]
    split_ifs <;> exact newtonSystemLoop_seq_of_stop fjac x0 _ rfl rfl
  | fuel + 1, k, evals => by
    intro r
    simp only [r, Impl.Roots.newtonSystemLoop]
    split_ifs with hF
    · exact newtonSystemLoop_seq_of_stop fjac x0 _ rfl rfl
    · cases hf : Impl.LinearAlgebra.LU.factor (fjac (newtonSystemSeq fjac x0 k)).2 with
      | none => exact newtonSystemLoop_seq_of_stop fjac x0 _ rfl rfl
      | some lu =>
        dsimp only
        obtain ⟨hx', hfx', hjx'⟩ := newtonSystemDamp_zero fjac (newtonSystemSeq fjac x0 k)
          ‖(fjac (newtonSystemSeq fjac x0 k)).1‖₂
          (Impl.LinearAlgebra.LU.solve lu (-(fjac (newtonSystemSeq fjac x0 k)).1)) 0
        have hseq : newtonSystemSeq fjac x0 (k + 1) = newtonSystemSeq fjac x0 k +
            Impl.LinearAlgebra.LU.solve lu (-(fjac (newtonSystemSeq fjac x0 k)).1) := by
          simp [newtonSystemSeq, hf]
        split_ifs
        · refine ⟨Nat.le_succ k, by simp [hx', hseq], fun m h1 h2 => ?_⟩
          have hm : m = k := by simp at h2; omega
          subst hm
          exact ⟨lu, hf⟩
        · rw [hx', hfx', hjx', ← hseq]
          obtain ⟨h1, h2, h3⟩ := newtonSystemLoop_seq fjac x0 cfg fuel (k + 1) _
          refine ⟨by omega, h2, fun m hm1 hm2 => ?_⟩
          rcases Nat.lt_or_ge m (k + 1) with hm | hm
          · have : m = k := by omega
            subst this
            exact ⟨lu, hf⟩
          · exact h3 m hm hm2

-- `hinv` is not needed: a step is only taken when `LU.factor` succeeds, and then
-- `mulVec_solve` gives the linear equation without any invertibility assumption.
set_option linter.unusedVariables false in
/-- With `maxDamping = 0`, `newtonSystem` computes the undamped Newton iterates: every step
`Δ = x' - x` solves `DF x *ᵥ Δ = -F x` (the Jacobians along the way being invertible).
Proof: routine (`newtonSystemLoop_seq` with the witness `newtonSystemSeq`: every step taken had
`LU.factor = some lu`, and `mulVec_solve` gives `DF x *ᵥ LU.solve lu (-F x) = -F x`; the
hypothesis `hinv` is not used). -/
theorem newtonSystem_step {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hinv : ∀ x, IsUnit ((Tensor.matrixEquiv (K := ℝ) (fjac x).2).submatrix fromFin fromFin)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (Impl.Roots.newtonSystem fjac x0 cfg 0).iterations,
        (fjac (xs k)).2 *ᵥ (xs (k + 1) - xs k) = -(fjac (xs k)).1) ∧
      (Impl.Roots.newtonSystem fjac x0 cfg 0).x =
        xs (Impl.Roots.newtonSystem fjac x0 cfg 0).iterations := by
  obtain ⟨-, hx, hsteps⟩ := newtonSystemLoop_seq fjac x0 cfg cfg.maxIter 0 1
  refine ⟨newtonSystemSeq fjac x0, rfl, fun k hk => ?_, hx⟩
  obtain ⟨lu, hf⟩ := hsteps k (Nat.zero_le _) hk
  have hseq : newtonSystemSeq fjac x0 (k + 1) = newtonSystemSeq fjac x0 k +
      Impl.LinearAlgebra.LU.solve lu (-(fjac (newtonSystemSeq fjac x0 k)).1) := by
    simp [newtonSystemSeq, hf]
  rw [hseq, add_sub_cancel_left]
  exact Spec.LinearAlgebra.LU.mulVec_solve _ lu hf _

/-- Under `hinv`, each step of `newtonSystem` with `maxDamping = 0` is the exact Newton step
`Theory.Roots.newtonSystemStep`, read through `Tensor.linearEquivFun` and `Tensor.matrixEquiv`.
Proof: routine (`newtonSystem_step`, moved to `Matrix` with `linearEquivFun_mulVec_comp`, then
`eq_newtonSystemStep_iff`). -/
theorem newtonSystem_step_eq {I : Type} {nI : ℕ} [IndexType I nI]
    (fjac : ℝ^[I] → ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hinv : ∀ x, IsUnit ((Tensor.matrixEquiv (K := ℝ) (fjac x).2).submatrix fromFin fromFin)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (Impl.Roots.newtonSystem fjac x0 cfg 0).iterations,
        (Tensor.linearEquivFun (K := ℝ) (xs (k + 1)) ∘ fromFin) =
          Theory.Roots.newtonSystemStep
            (fun v => (Tensor.linearEquivFun (K := ℝ) (fjac (Tensor.ofFn (v ∘ toFin))).1 ∘ fromFin))
            (fun v => (Tensor.matrixEquiv (K := ℝ) (fjac (Tensor.ofFn (v ∘ toFin))).2).submatrix
                fromFin fromFin)
            (Tensor.linearEquivFun (K := ℝ) (xs k) ∘ fromFin)) ∧
      (Impl.Roots.newtonSystem fjac x0 cfg 0).x =
        xs (Impl.Roots.newtonSystem fjac x0 cfg 0).iterations := by
  obtain ⟨xs, h0, hstep, hx⟩ := newtonSystem_step fjac x0 cfg hinv
  refine ⟨xs, h0, fun k hk => ?_, hx⟩
  rw [← Theory.Roots.eq_newtonSystemStep_iff]
  · simp only [Spec.LinearAlgebra.ofFn_linearEquivFun_comp_toFin]
    rw [← Spec.LinearAlgebra.linearEquivFun_sub_comp,
      ← Spec.LinearAlgebra.linearEquivFun_mulVec_comp, hstep k hk, map_neg]
    rfl
  · simpa only [Spec.LinearAlgebra.ofFn_linearEquivFun_comp_toFin] using hinv (xs k)

end SciLean.Spec.Roots
