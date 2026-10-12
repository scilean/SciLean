module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.Newton
public import SciLeanReborn.Optimization.Internal.Theory.Newton
public import SciLeanReborn.Optimization.Internal.Spec.Descent
public import SciLeanReborn.LinearAlgebra.Internal.Spec.LU

/-!
# Spec: Newton minimization

`Impl.Optim.minimizeNewton` satisfies the theorem of `SciLeanReborn.Optimization`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Impl.LinearAlgebra

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `Impl.Optim.minimizeNewton` with `.fixed 1` is the descent loop with the Newton direction and
no memory.
Proof: routine (unfold). -/
theorem minimizeNewton_fixed_eq (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I])
    (cfg : Config ℝ) :
    Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg =
      Impl.Optim.descentLoop fgh Prod.fst (fun o => o.2.1)
        (fun (_ : Unit) _ o => Impl.Optim.newtonDirection (.fixed 1) o)
        (fun m _ _ _ _ => m) (.fixed 1) cfg cfg.maxIter
        { x := x0, o := fgh x0, mem := (), iterations := 0, evals := 1 } := by
  simp only [Impl.Optim.minimizeNewton]

/-- With `.fixed 1` the Newton direction is `LU.solve lu (-g)` for the factorization `lu` of the
Hessian, and `none` if there is none.
Proof: routine (unfold; `newtonFallback (.fixed _) = false`). -/
theorem newtonDirection_fixed {d : ℝ^[I]} {o : ℝ × ℝ^[I] × ℝ^[I, I]} {a : ℝ}
    (h : Impl.Optim.newtonDirection (.fixed a) o = some d) :
    ∃ lu, LU.factor o.2.2 = some lu ∧ d = LU.solve lu (-o.2.1) := by
  unfold Impl.Optim.newtonDirection at h
  split at h
  · exact absurd h (by simp)
  · rename_i lu hlu
    simp only [Impl.Optim.newtonFallback, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at h
    exact ⟨lu, hlu, h.symm⟩

-- `αs` is existential and unused in the statement; the term proof does not mention it.
set_option linter.unusedVariables false in
/-- The Newton direction solves the Newton system. Proof: routine (`descentLoop_fixed` gives the
points `xs` with `xs (k + 1) = xs k + 1 • d` where `d = LU.solve lu (-g)` for the factorization
`lu` of the Hessian, `newtonDirection_fixed`; `Spec.LinearAlgebra.LU.mulVec_solve` gives
`H *ᵥ d = -g`; `hinv` and `αs` are not needed). -/
theorem minimizeNewton_step (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I])
    (cfg : Config ℝ) (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fgh x).2.2)) :
    ∃ xs : ℕ → ℝ^[I], ∃ αs : ℕ → ℝ, xs 0 = x0 ∧
      (∀ k < (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).iterations,
        (fgh (xs k)).2.2 *ᵥ (xs (k + 1) - xs k) = -(fgh (xs k)).2.1) ∧
      (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).x =
        xs (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).iterations := by
  rw [minimizeNewton_fixed_eq]
  obtain ⟨xs, ms, h0, -, hstep, hlast⟩ := descentLoop_fixed fgh Prod.fst (fun o => o.2.1)
    (fun (_ : Unit) _ o => Impl.Optim.newtonDirection (.fixed 1) o) (fun m _ _ _ _ => m) cfg 1
    cfg.maxIter { x := x0, o := fgh x0, mem := (), iterations := 0, evals := 1 } rfl rfl
  refine ⟨xs, fun _ => 1, h0, fun k hk => ?_, hlast⟩
  obtain ⟨d, hd, hxs⟩ := hstep k hk
  obtain ⟨lu, hf, rfl⟩ := newtonDirection_fixed hd
  rw [hxs, one_smul, add_sub_cancel_left]
  exact Spec.LinearAlgebra.LU.mulVec_solve _ lu hf _

/-- Under `hinv`, each step of `minimizeNewton` with `.fixed 1` is the exact Newton step
`Theory.Optim.newtonMinStep`, read through `Tensor.finvecEquiv` and `Tensor.matrixEquiv`.
Proof: routine (`minimizeNewton_step`, moved to `Matrix` with `finvecEquiv_vecMatMul`, then
`eq_newtonMinStep_iff`). -/
theorem minimizeNewton_step_eq (fgh : ℝ^[I] → ℝ × ℝ^[I] × ℝ^[I, I]) (x0 : ℝ^[I])
    (cfg : Config ℝ) (hinv : ∀ x, IsUnit (Tensor.matrixEquiv (K := ℝ) (fgh x).2.2)) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).iterations,
        Tensor.finvecEquiv (K := ℝ) (xs (k + 1)) =
          Theory.Optim.newtonMinStep
            (fun v => Tensor.finvecEquiv (K := ℝ) (fgh ((Tensor.finvecEquiv (K := ℝ)).symm v)).2.1)
            (fun v => Tensor.matrixEquiv (K := ℝ) (fgh ((Tensor.finvecEquiv (K := ℝ)).symm v)).2.2)
            (Tensor.finvecEquiv (K := ℝ) (xs k))) ∧
      (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).x =
        xs (Impl.Optim.minimizeNewton fgh x0 (.fixed 1) cfg).iterations := by
  obtain ⟨xs, -, h0, hstep, hx⟩ := minimizeNewton_step fgh x0 cfg hinv
  refine ⟨xs, h0, fun k hk => ?_, hx⟩
  rw [← Theory.Optim.eq_newtonMinStep_iff]
  · simp only [LinearEquiv.symm_apply_apply]
    rw [← map_sub, ← Tensor.finvecEquiv_vecMatMul, hstep k hk, map_neg]
  · simpa using hinv (xs k)

end SciLeanReborn.Spec.Optim
