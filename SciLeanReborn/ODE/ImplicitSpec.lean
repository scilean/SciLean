module

public import SciLeanReborn.ODE.Implicit
public import SciLeanReborn.ODE.Internal.Theory.Implicit
public import SciLeanReborn.ODE.Internal.Theory.ImplicitStability
public import SciLeanReborn.ODE.Internal.Theory.BDF
public import SciLeanReborn.ODE.Internal.Theory.DAE
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# ODE: specification of the implicit methods

What the solvers of `SciLeanReborn.ODE.Implicit` compute and what they guarantee, at `ℝ` (where
`machinePrec = 0`); the statements about the methods themselves (one-step formulas, tableaus,
stability, BDF2 zero stability) are in `ODE.ImplicitMethodsSpec`.

Each statement delegates in one line to `ODE/Internal/Spec` (the implementation at `ℝ` is the
Theory step) or to `ODE/Internal/Theory` (Mathlib-only mathematics: `Theory/Implicit.lean`,
`Theory/ImplicitStability.lean`, `Theory/BDF.lean`, `Theory/DAE.lean`). In Phase 1 of the stiff
ODE plan the proofs are `sorry`, except the stage residual bound (proved in Theory), the two
`…InPlace_eq` (`rfl`), and the `Proof: hard` theorems, which delegate to `sorry`s of the Theory
files (`dirk_error_le`, `dirk_indexOne_error_le`).

* *Stage residual.* `implicitStage_residual_le` and its form for `stepImplicit`'s backward Euler
  step, `‖y - y*‖ ≤ ‖M⁻¹‖ r / (1 - h L ‖M⁻¹‖)` (`r / (1 - h L)` for `M = 1`).
* *Global error* of the exact steps for invertible `M`: θ order 1, Crank–Nicolson order 2, DIRK
  order `p` from the order conditions.
* *Solvers.* Accepted steps are solver steps (`IsImplicitSolverStep`, with the states the oracle
  prepared, so that Jacobian reuse does not falsify it), sizes, end point, monotone times, the
  fixed grid, `…Final_eq`, `…InPlace_eq`; `consistentInit`.
* *Index 1.* The reduction of stiffly accurate DIRK steps to the underlying ODE, and their
  convergence with the method's order.
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean SciLeanReborn.Theory.ODE

/-! ## The stage equation residual -/

section Residual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Stage equation residual** (`design.md` §5), at the Theory level: if `zs` solves
`M z - hγ • g z = rhs` (a stage of `stepImplicit`: `g z = f (t + cᵢ h) (x + z)`, `hγ = h aᵢᵢ`)
and `z` solves it up to a residual of norm `≤ r`, then
`‖z - zs‖ ≤ ‖M⁻¹‖ r / (1 - |hγ| L ‖M⁻¹‖)` for an `L`-Lipschitz `g` and `|hγ| L ‖M⁻¹‖ < 1`.
Proof: routine (`Theory.ODE.stage_residual_le`). -/
theorem implicitStage_residual_le (M : E ≃L[ℝ] E) (g : E → E) (L : NNReal)
    (hg : LipschitzWith L g) (hγ r : ℝ) (rhs z zs : E) (hzs : M zs - hγ • g zs = rhs)
    (hz : ‖M z - hγ • g z - rhs‖ ≤ r) (hc : |hγ| * L * ‖(M.symm : E →L[ℝ] E)‖ < 1) :
    ‖z - zs‖ ≤ ‖(M.symm : E →L[ℝ] E)‖ * r / (1 - |hγ| * L * ‖(M.symm : E →L[ℝ] E)‖) :=
  stage_residual_le M g L hg hγ r rhs z zs hzs hz hc

end Residual

section StepResidual

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The residual bound for the output of `stepImplicit` with backward Euler, for an invertible
`M`, whatever the oracle, the Newton outcome and `cfg`: with the residual
`r = ‖M (y - x) - h f (t + h) y‖` of the stage equation at `y = res.x`, and `ys` the exact step
(`IsThetaStep M 1 f t h x ys`), `‖y - ys‖ ≤ ‖M⁻¹‖ r / (1 - h L ‖M⁻¹‖)` for an `L`-Lipschitz
`f (t + h)`, `0 ≤ h` and `h L ‖M⁻¹‖ < 1`.
Proof: routine (`implicitStage_residual_le` with `z = y - x`, `zs = ys - x`, `rhs = 0`). -/
theorem stepImplicit_backwardEuler_residual_le {σ : Type} (M : ℝ^[I] ≃L[ℝ] ℝ^[I])
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h eta : ℝ) (x ys : ℝ^[I]) (oracle : StageSolver ℝ I σ)
    (cfg : ImplicitConfig ℝ) (L : NNReal) (hL : LipschitzWith L (f (t + h))) (hh : 0 ≤ h)
    (hc : h * L * ‖(M.symm : ℝ^[I] →L[ℝ] ℝ^[I])‖ < 1)
    (hys : IsThetaStep (M : ℝ^[I] →L[ℝ] ℝ^[I]) 1 f t h x ys) :
    let y := (stepImplicit f t h x .backwardEuler oracle cfg (fun v => M v) eta).1.x
    ‖y - ys‖ ≤ ‖(M.symm : ℝ^[I] →L[ℝ] ℝ^[I])‖ * ‖M (y - x) - h • f (t + h) y‖ /
      (1 - h * L * ‖(M.symm : ℝ^[I] →L[ℝ] ℝ^[I])‖) := by
  sorry

/-- The same for `M = 1` (the default): `‖y - ys‖ ≤ r / (1 - h L)` with
`r = ‖y - x - h f (t + h) y‖`, the bound of `design.md` §5.
Proof: routine (`stepImplicit_backwardEuler_residual_le` with `M = 1`, `‖1‖ ≤ 1`). -/
theorem stepImplicit_backwardEuler_residual_le_one {σ : Type} (f : ℝ → ℝ^[I] → ℝ^[I])
    (t h eta : ℝ) (x ys : ℝ^[I]) (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ)
    (L : NNReal) (hL : LipschitzWith L (f (t + h))) (hh : 0 ≤ h) (hc : h * L < 1)
    (hys : ys - x = h • f (t + h) ys) :
    let y := (stepImplicit f t h x .backwardEuler oracle cfg).1.x
    ‖y - ys‖ ≤ ‖y - x - h • f (t + h) y‖ / (1 - h * L) := by
  sorry

end StepResidual

/-! ## Global error of the exact steps, fixed step, invertible `M` -/

section GlobalError

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The θ-method has order 1** for every `θ ∈ [0, 1]`: for an invertible `M`, an `L`-Lipschitz
`f t` and a `C²` solution `y` of `M y' = f t y`, every sequence of θ steps on the grid
`tₙ = t0 + n h`, `h = (t1 - t0) / steps`, from `y t0` ends within `C h` of `y t1`, for every
`steps` with `h L ‖M⁻¹‖ ≤ ½` (which makes the steps unique). `C` depends on the data, not on
`steps`.
Proof: planned (local defect `y(t + h) - y t - h (θ y'(t + h) + (1 - θ) y' t) = O(h²)` by Taylor,
then the error recursion `(1 - hθL‖M⁻¹‖) eₙ₊₁ ≤ (1 + h(1 - θ)L‖M⁻¹‖) eₙ + O(h²)` and
`Theory.ODE.iterate_error_le`). -/
theorem theta_error_le (M : E ≃L[ℝ] E) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → E → E)
    (L : NNReal) (hL : ∀ t, LipschitzWith L (f t)) (y : ℝ → E) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ContDiff ℝ 2 y) (hode : ∀ t, M (deriv y t) = f t (y t)) :
    ∃ C : ℝ, ∀ steps : ℕ, 0 < steps →
      (t1 - t0) / steps * (L * ‖(M.symm : E →L[ℝ] E)‖) ≤ 1 / 2 →
      ∀ x : ℕ → E, x 0 = y t0 →
        (∀ n < steps, IsThetaStep (M : E →L[ℝ] E) θ f (t0 + n * ((t1 - t0) / steps))
          ((t1 - t0) / steps) (x n) (x (n + 1))) →
        ‖x steps - y t1‖ ≤ C * ((t1 - t0) / steps) := by
  sorry

/-- **Crank–Nicolson (`θ = ½`) has order 2**: as `theta_error_le`, for a `C³` solution, with the
bound `C h²`.
Proof: planned (the trapezoidal defect is `O(h³)`; the same recursion). -/
theorem crankNicolson_error_le (M : E ≃L[ℝ] E) (f : ℝ → E → E) (L : NNReal)
    (hL : ∀ t, LipschitzWith L (f t)) (y : ℝ → E) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ContDiff ℝ 3 y) (hode : ∀ t, M (deriv y t) = f t (y t)) :
    ∃ C : ℝ, ∀ steps : ℕ, 0 < steps →
      (t1 - t0) / steps * (L * ‖(M.symm : E →L[ℝ] E)‖) ≤ 1 / 2 →
      ∀ x : ℕ → E, x 0 = y t0 →
        (∀ n < steps, IsThetaStep (M : E →L[ℝ] E) (1 / 2) f (t0 + n * ((t1 - t0) / steps))
          ((t1 - t0) / steps) (x n) (x (n + 1))) →
        ‖x steps - y t1‖ ≤ C * ((t1 - t0) / steps) ^ 2 := by
  sorry

/-- **SDIRK/ESDIRK have the order of their order conditions**: for an invertible `M`, a tableau
of order `p ≤ 4` (`HasOrder`, `cᵢ = ∑ⱼ aᵢⱼ`; `sdirk2_order`, `esdirk32_order`, `esdirk43_order`
of `ODE.ImplicitMethodsSpec` give `p = 2, 3, 4`), a `C^(p+1)`, `L`-Lipschitz `f` and a solution
`y` of `M y' = f t y`, the DIRK iterates on the grid are within `C hᵖ` of `y t1` for small `h`
(where `h L ‖M⁻¹‖ maxᵢ |aᵢᵢ| < 1` makes the stages unique).
Proof: hard (`Theory.ODE.dirk_error_le`). -/
theorem implicitDIRK_error_le {s : ℕ} (M : E ≃L[ℝ] E) (a : Fin s → Fin s → ℝ)
    (b c : Fin s → ℝ) (p : ℕ)
    (hp : p ≤ 4) (hord : HasOrder a b p) (hc : ∀ i, c i = rowSum a i) (f : ℝ → E → E)
    (hf : ContDiff ℝ (p + 1) fun q : ℝ × E => f q.1 q.2) (L : NNReal)
    (hL : ∀ t, LipschitzWith L (f t)) (y : ℝ → E) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t, HasDerivAt y (M.symm (f t (y t))) t) :
    ∃ C h0 : ℝ, 0 < h0 ∧ ∀ steps : ℕ, 0 < steps → (t1 - t0) / steps ≤ h0 →
      ∀ x : ℕ → E, x 0 = y t0 →
        (∀ n < steps, IsDIRKStep (M : E →L[ℝ] E) a b c f (t0 + n * ((t1 - t0) / steps))
          ((t1 - t0) / steps) (x n) (x (n + 1))) →
        ‖x steps - y t1‖ ≤ C * ((t1 - t0) / steps) ^ p :=
  dirk_error_le M a b c p hp hord hc f hf L hL y t0 t1 ht hy

end GlobalError

/-! ## The solvers -/

section Solvers

variable {I : Type} {nI : ℕ} [IndexType I nI] {σ : Type}

/-- The oracle `S` with prepared states: `factor _ hγ` returns `P hγ` (status `converged`),
`jacobian` does nothing, and `solve` is `S.solve`. An accepted step of the solvers is a step of
`stepImplicit` (or `stepBDF2`) with such an oracle, whatever Jacobian reuse prepared the states. -/
def StageSolver.prepared (S : StageSolver ℝ I σ) (P : ℝ → σ) : StageSolver ℝ I σ where
  init := P 0
  jacobian := fun st _ _ => st
  factor := fun _ hγ => (P hγ, .converged)
  solve := S.solve

/-- `y` is what one accepted attempt of the solvers computes from `x` at `t` with step `h`
(`tp`, `xp` the previous accepted point, read by BDF2): for some states `P hγ`, each produced by
`oracle.factor` (so with a Jacobian at some frozen point: the current one, or a kept one), and
some starting rates `η`, `y` is
* one `stepImplicit` step of `method` (embedded estimates, BDF1 steps, the fixed-step solver), or
* two `stepImplicit` steps of `h / 2` of `method` or of backward Euler (step doubling, Rannacher
  startup), or
* for `bdf`, one `stepBDF2` step with ratio `h / (t - tp)` from some predictor;
each with status `success`. -/
def IsImplicitSolverStep (f : ℝ → ℝ^[I] → ℝ^[I]) (M : ℝ^[I] → ℝ^[I]) (method : ImplicitMethod ℝ)
    (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ) (tp : ℝ) (xp : ℝ^[I]) (t h : ℝ)
    (x y : ℝ^[I]) : Prop :=
  ∃ P : ℝ → σ, (∀ hγ, ∃ st, (oracle.factor st hγ).1 = P hγ) ∧
    ((∃ η, (stepImplicit f t h x method (oracle.prepared P) cfg M η).1.status = .success ∧
        (stepImplicit f t h x method (oracle.prepared P) cfg M η).1.x = y) ∨
      (∃ m : ImplicitMethod ℝ, (m = method ∨ m = .backwardEuler) ∧ ∃ (η₁ η₂ : ℝ) (xm : ℝ^[I]),
        (stepImplicit f t (h / 2) x m (oracle.prepared P) cfg M η₁).1.status = .success ∧
        (stepImplicit f t (h / 2) x m (oracle.prepared P) cfg M η₁).1.x = xm ∧
        (stepImplicit f (t + h / 2) (h / 2) xm m (oracle.prepared P) cfg M η₂).1.status =
          .success ∧
        (stepImplicit f (t + h / 2) (h / 2) xm m (oracle.prepared P) cfg M η₂).1.x = y) ∨
      (method.isBDF = true ∧ ∃ (xpred : ℝ^[I]) (η : ℝ),
        (stepBDF2 f t h (h / (t - tp)) xp x xpred (oracle.prepared P) cfg M η).1.status =
          .success ∧
        (stepBDF2 f t h (h / (t - tp)) xp x xpred (oracle.prepared P) cfg M η).1.x = y))

/-- **Every accepted step of `solveImplicit` is a solver step**: the result starts at
`(t0, x0)`, and each accepted point is an `IsImplicitSolverStep` from the previous one (the
previous-but-one point is the BDF2 history; at `i = 0` it is `(t0, x0)` again, unused). The form
with prepared states is not falsified by Jacobian or factorization reuse; the error test of the
attempt is not part of the statement (its estimate is internal to the solver). For every status.
Proof: planned (loop invariant: a point is appended only after an attempt succeeded). -/
theorem solveImplicit_accepted (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ)
    (M : ℝ^[I] → ℝ^[I]) (r : ImplicitResult ℝ (ℝ^[I]))
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg M) :
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      IsImplicitSolverStep f M method oracle cfg r.ts[i - 1]! r.xs[i - 1]! r.ts[i]!
        (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! r.xs[i + 1]! := by
  sorry

/-- `ts` and `xs` of `solveImplicit` have `steps + 1` entries. Proof: planned. -/
theorem solveImplicit_sizes (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ)
    (M : ℝ^[I] → ℝ^[I]) (r : ImplicitResult ℝ (ℝ^[I]))
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg M) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size := by
  sorry

/-- A `solveImplicit` that ends in `success` ends exactly at `t1`, with the last accepted point.
Proof: planned (the last step is shortened to end at `t1`). -/
theorem solveImplicit_success_end (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ)
    (M : ℝ^[I] → ℝ^[I]) (r : ImplicitResult ℝ (ℝ^[I]))
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg M) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! := by
  sorry

/-- The accepted times start at `t0`, lie between `t0` and `t1` and move strictly towards `t1`;
for `t0 = t1` there is only `t0`. Proof: planned. -/
theorem solveImplicit_ts_strictMono (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ)
    (M : ℝ^[I] → ℝ^[I]) (r : ImplicitResult ℝ (ℝ^[I]))
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg M) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) := by
  sorry

/-- **The fixed grid of `solveImplicitFixed`**: the stored times are the grid `t0 + n h`,
`h = (t1 - t0) / steps`, from `(t0, x0)`, each step is an `IsImplicitSolverStep` of size `h`, the
status is `success`, `newtonFailed` or `oracleFailed`, and a success stores all `steps + 1` nodes
and ends at `t1`. Proof: planned (induction on the steps). -/
theorem solveImplicitFixed_grid (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ)
    (hsteps : 0 < steps) (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ I σ)
    (cfg : ImplicitConfig ℝ) (M : ℝ^[I] → ℝ^[I]) (r : ImplicitResult ℝ (ℝ^[I]))
    (hr : r = solveImplicitFixed f t0 t1 x0 steps method oracle cfg M) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.ts.size ≤ steps + 1 ∧
    (∀ n, n < r.ts.size → r.ts[n]! = t0 + n * ((t1 - t0) / steps)) ∧ r.xs[0]! = x0 ∧
    (∀ n, n + 1 < r.ts.size →
      IsImplicitSolverStep f M method oracle cfg r.ts[n - 1]! r.xs[n - 1]! r.ts[n]!
        ((t1 - t0) / steps) r.xs[n]! r.xs[n + 1]!) ∧
    (r.status = .success ∨ r.status = .newtonFailed ∨ r.status = .oracleFailed) ∧
    (r.status = .success → r.ts.size = steps + 1 ∧ r.t = t1 ∧ r.x = r.xs.back!) := by
  sorry

/-- `solveImplicitFinal` is `solveImplicit` without the arrays: the same steps, so the final
point, the status and every count agree. Proof: planned (the loops are the same; the storing one
appends to the arrays). -/
theorem solveImplicitFinal_eq (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ)
    (M : ℝ^[I] → ℝ^[I]) :
    solveImplicitFinal f t0 t1 x0 method oracle cfg M =
      (solveImplicit f t0 t1 x0 method oracle cfg M).final := by
  sorry

/-- `solveImplicitFixedFinal` is `solveImplicitFixed` without the arrays. Proof: planned. -/
theorem solveImplicitFixedFinal_eq (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ I σ) (cfg : ImplicitConfig ℝ)
    (M : ℝ^[I] → ℝ^[I]) :
    solveImplicitFixedFinal f t0 t1 x0 steps method oracle cfg M =
      (solveImplicitFixed f t0 t1 x0 steps method oracle cfg M).final := by
  sorry

/-- **Consistent initialization**: the differential components of `x0` are kept exactly, the
algebraic ones are those of the Newton–Krylov result, and if it converged (with its step test off,
`nk.xtol = 0`, and `0 ≤ nk.rtol`) every algebraic equation holds to the tolerance:
`|(f t0 x)ₐ| ≤ max nk.ftol (nk.rtol ‖f t0 x0‖)`.
Proof: planned (`Roots.newtonKrylov_converged` for `G`; `‖G x0‖ ≤ ‖f t0 x0‖` and the algebraic
rows of `G` at `res.x` are those of `f t0 x`). -/
theorem consistentInit_spec (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 : ℝ) (x0 : ℝ^[I])
    (cfg : ImplicitConfig ℝ) (nk : Roots.NewtonKrylov.Config ℝ) (hrtol : 0 ≤ nk.rtol) :
    let x := (consistentInit f t0 x0 cfg nk).1
    let res := (consistentInit f t0 x0 cfg nk).2
    (∀ i : I, cfg.algebraic (toFin i).val = false → x[i] = x0[i]) ∧
    (∀ i : I, cfg.algebraic (toFin i).val = true → x[i] = res.x[i]) ∧
    (res.status = .converged → nk.xtol = 0 →
      ∀ i : I, cfg.algebraic (toFin i).val = true →
        |(f t0 x)[i]| ≤ max nk.ftol (nk.rtol * ‖f t0 x0‖)) := by
  sorry

end Solvers

/-! ## Semi-explicit index-1 DAEs -/

section IndexOne

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂]

/-- **Reduction to the underlying ODE** (Hairer–Wanner VI.1; unchecked): for a semi-explicit DAE
with index 1 along `z = G y` (`G y` the only root of `g y`), a consistent `x = (y, G y)`, `h ≠ 0`
and a tableau whose only explicit stage is the first, stages `zs` of the Z-form for
`M = diag(1, 0)` with `zs i = 0` at an explicit stage are consistent,
`(x + zs i).2 = G (x + zs i).1`, and their `y`-parts are the stages of the same tableau for the
underlying ODE `y' = f(y, G y)` (with `M = 1`); for a stiffly accurate tableau the step
`x + zs last` is then consistent and its `y`-part is the DIRK step of the underlying ODE.
Proof: planned (the algebraic rows give `h ∑ⱼ≤ᵢ aᵢⱼ g(Yⱼ, Zⱼ) = 0`, so `g(Yᵢ, Zᵢ) = 0` by
induction since `aᵢᵢ ≠ 0`, and `Zᵢ = G Yᵢ`). -/
theorem dirk_indexOne_reduction {s : ℕ} (f : E₁ → E₂ → E₁) (g : E₁ → E₂ → E₂) (G : E₁ → E₂)
    (hG : IsIndexOne g G) (huniq : ∀ y z, g y z = 0 → z = G y) (a : Fin s → Fin s → ℝ)
    (b c : Fin s → ℝ) (hs : 0 < s) (hdiag : ∀ i : Fin s, a i i = 0 → (i : ℕ) = 0) (t h : ℝ)
    (hh : h ≠ 0) (x : E₁ × E₂) (hx : x.2 = G x.1) (zs : Fin s → E₁ × E₂)
    (hzs : IsDIRKStages (semiExplicitMass E₁ E₂) a c (semiExplicitRHS f g) t h x zs)
    (hz0 : ∀ i, a i i = 0 → zs i = 0) :
    (∀ i, (x + zs i).2 = G (x + zs i).1) ∧
    IsDIRKStages (1 : E₁ →L[ℝ] E₁) a c (underlyingODE f G) t h x.1 (fun i => (zs i).1) ∧
    (IsStifflyAccurate a b →
      IsDIRKStep (1 : E₁ →L[ℝ] E₁) a b c (underlyingODE f G) t h x.1
        (x + zs ⟨s - 1, Nat.sub_lt hs one_pos⟩).1) := by
  sorry

/-- **Index-1 convergence of the stiffly accurate methods**: the solvers' steps for a
semi-explicit index-1 DAE with a stiffly accurate tableau of order `p ≤ 4` converge with order
`p` in both components, `‖yₙ - y t1‖, ‖zₙ - z t1‖ ≤ C hᵖ` for small `h` (backward Euler, SDIRK2,
the ESDIRKs).
Proof: hard (`Theory.ODE.dirk_indexOne_error_le`). -/
theorem implicitDIRK_indexOne_error_le {s p : ℕ} (f : E₁ → E₂ → E₁) (g : E₁ → E₂ → E₂)
    (G : E₁ → E₂) (hG : IsIndexOne g G) (huniq : ∀ y z, g y z = 0 → z = G y)
    (hf : ContDiff ℝ (p + 1) fun q : E₁ × E₂ => f q.1 q.2)
    (hg : ContDiff ℝ (p + 1) fun q : E₁ × E₂ => g q.1 q.2) (hGs : ContDiff ℝ (p + 1) G)
    (L LG : NNReal) (hL : LipschitzWith L fun y => f y (G y)) (hLG : LipschitzWith LG G)
    (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (hs : 0 < s) (hp : p ≤ 4) (hord : HasOrder a b p)
    (hc : ∀ i, c i = rowSum a i) (hsa : IsStifflyAccurate a b)
    (hdiag : ∀ i : Fin s, a i i = 0 → (i : ℕ) = 0) (y : ℝ → E₁) (z : ℝ → E₂) (t0 t1 : ℝ)
    (ht : t0 ≤ t1) (hy : ∀ t, HasDerivAt y (f (y t) (z t)) t) (hz : ∀ t, g (y t) (z t) = 0) :
    ∃ C h0 : ℝ, 0 < h0 ∧ ∀ steps : ℕ, 0 < steps → (t1 - t0) / steps ≤ h0 →
      ∀ x : ℕ → E₁ × E₂, x 0 = (y t0, z t0) →
        (∀ n < steps, ∃ zs : Fin s → E₁ × E₂,
          IsDIRKStages (semiExplicitMass E₁ E₂) a c (semiExplicitRHS f g)
            (t0 + n * ((t1 - t0) / steps)) ((t1 - t0) / steps) (x n) zs ∧
          (∀ i, a i i = 0 → zs i = 0) ∧ x (n + 1) = x n + zs ⟨s - 1, Nat.sub_lt hs one_pos⟩) →
        ‖(x steps).1 - y t1‖ ≤ C * ((t1 - t0) / steps) ^ p ∧
          ‖(x steps).2 - z t1‖ ≤ C * ((t1 - t0) / steps) ^ p :=
  dirk_indexOne_error_le f g G hG huniq hf hg hGs L LG hL hLG a b c hs hp hord hc hsa hdiag y z
    t0 t1 ht hy hz

end IndexOne

/-! ## In-place solvers -/

section InPlace

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs] {I : Type} {nI : ℕ} [IndexType I nI]
  {σ : Type}

/-- An in-place right-hand side and mass operator that ignore their buffers and compute `fp t x`
and `Mp v` give `solveImplicitFinal fp … Mp`. Proof: routine (`funext`, then `rfl`). -/
theorem solveImplicitFinalInPlace_eq (f : R → R^[I] → R^[I] → R^[I]) (fp : R → R^[I] → R^[I])
    (hf : ∀ t x dx, f t x dx = fp t x) (M : R^[I] → R^[I] → R^[I]) (Mp : R^[I] → R^[I])
    (hM : ∀ v dst, M v dst = Mp v) (t0 t1 : R) (x0 : R^[I]) (method : ImplicitMethod R)
    (oracle : StageSolver R I σ) (cfg : ImplicitConfig R) :
    solveImplicitFinalInPlace f t0 t1 x0 method oracle cfg M =
      solveImplicitFinal fp t0 t1 x0 method oracle cfg Mp := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  obtain rfl : M = fun v _ => Mp v := funext fun v => funext (hM v)
  rfl

/-- As `solveImplicitFinalInPlace_eq`, for `solveImplicitFixedFinalInPlace`. Proof: routine. -/
theorem solveImplicitFixedFinalInPlace_eq (f : R → R^[I] → R^[I] → R^[I])
    (fp : R → R^[I] → R^[I]) (hf : ∀ t x dx, f t x dx = fp t x) (M : R^[I] → R^[I] → R^[I])
    (Mp : R^[I] → R^[I]) (hM : ∀ v dst, M v dst = Mp v) (t0 t1 : R) (x0 : R^[I]) (steps : ℕ)
    (method : ImplicitMethod R) (oracle : StageSolver R I σ) (cfg : ImplicitConfig R) :
    solveImplicitFixedFinalInPlace f t0 t1 x0 steps method oracle cfg M =
      solveImplicitFixedFinal fp t0 t1 x0 steps method oracle cfg Mp := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  obtain rfl : M = fun v _ => Mp v := funext fun v => funext (hM v)
  rfl

end InPlace

end SciLeanReborn.ODE
