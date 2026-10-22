module

public import SciLeanReborn.ODE.Implicit
public import SciLeanReborn.ODE.Internal.Theory.Implicit
public import SciLeanReborn.ODE.Internal.Theory.ImplicitStability
public import SciLeanReborn.ODE.Internal.Theory.BDF
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# ODE: specification of the implicit methods

What the solvers of `SciLeanReborn.ODE.Implicit` compute and what they guarantee, at `ℝ` (where
`machinePrec = 0`); the statements about the methods themselves (one-step formulas, tableaus,
stability, BDF2 zero stability) are in `ODE.ImplicitMethodsSpec`.

The mass operator `M` is assumed invertible throughout (singular `M`, i.e. DAEs, is left to a later
plan).

Each statement delegates in one line to `ODE/Internal/Spec` (the implementation at `ℝ` is the
Theory step) or to `ODE/Internal/Theory` (Mathlib-only mathematics: `Theory/Implicit.lean`,
`Theory/ImplicitStability.lean`, `Theory/BDF.lean`). In Phase 1 of the stiff
ODE plan the proofs are `sorry`, except the stage residual bound (proved in Theory), the two
`…InPlace_eq` (`rfl`), and the `Proof: hard` theorems, which delegate to `sorry`s of the Theory
files (`dirk_error_le`).

* *Stage residual.* `implicitStage_residual_le` and its form for `stepImplicit`'s backward Euler
  step, `‖y - y*‖ ≤ ‖M⁻¹‖ r / (1 - h L ‖M⁻¹‖)` (`r / (1 - h L)` for `M = 1`). The two step
  residual bounds carry `‖·‖` and `M : ℝ^[I] ≃L[ℝ] ℝ^[I]` and stay at `ℝ^[I]`; a general form in
  `rnorm` is left to the stiff plan.
* *Global error* of the exact steps for invertible `M`: θ order 1, Crank–Nicolson order 2, DIRK
  order `p` from the order conditions.
* *Solvers*, at a generic `X` in the level `NumLeanOps` of `SciLeanReborn/Basic.lean`
  (`[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]`, `[Inhabited X]` where `xs[i]!` is read, `[CopyInto X]
  [LawfulCopyInto X]` for the `…Final_eq`, the nested section `CopyInto`; the `…InPlace_eq` at a
  general scalar are in `NumLeanOpsInPlace`) and an explicit
  `errNorm : ErrorNorm ℝ X`, which no structural statement constrains. Accepted steps are solver
  steps (`IsImplicitSolverStep`, with the states the oracle prepared, so that Jacobian reuse does
  not falsify it), sizes, end point, monotone times, the fixed grid, `…Final_eq`, `…InPlace_eq`.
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
`M` (the oracle's mass operator, `hM`), whatever the Newton outcome and `cfg`: with the residual
`r = ‖M (y - x) - h f (t + h) y‖` of the stage equation at `y = res.x`, and `ys` the exact step
(`IsThetaStep M 1 f t h x ys`), `‖y - ys‖ ≤ ‖M⁻¹‖ r / (1 - h L ‖M⁻¹‖)` for an `L`-Lipschitz
`f (t + h)`, `0 ≤ h` and `h L ‖M⁻¹‖ < 1`.
This statement stays at `ℝ^[I]`: it carries `‖·‖` and `M : ℝ^[I] ≃L[ℝ] ℝ^[I]`; a general form in
`rnorm` is left to the stiff plan when it proves it.
Proof: routine (`implicitStage_residual_le` with `z = y - x`, `zs = ys - x`, `rhs = 0`). -/
theorem stepImplicit_backwardEuler_residual_le {σ : Type} (M : ℝ^[I] ≃L[ℝ] ℝ^[I])
    (f : ℝ → ℝ^[I] → ℝ^[I]) (t h eta : ℝ) (x ys : ℝ^[I]) (oracle : StageSolver ℝ (ℝ^[I]) σ)
    (cfg : ImplicitConfig ℝ) (hM : ∀ v dst, oracle.applyMass v dst = M v) (L : NNReal)
    (hL : LipschitzWith L (f (t + h))) (hh : 0 ≤ h)
    (hc : h * L * ‖(M.symm : ℝ^[I] →L[ℝ] ℝ^[I])‖ < 1)
    (hys : IsThetaStep (M : ℝ^[I] →L[ℝ] ℝ^[I]) 1 f t h x ys) :
    let y := (stepImplicit f t h x .backwardEuler oracle cfg eta).1.x
    ‖y - ys‖ ≤ ‖(M.symm : ℝ^[I] →L[ℝ] ℝ^[I])‖ * ‖M (y - x) - h • f (t + h) y‖ /
      (1 - h * L * ‖(M.symm : ℝ^[I] →L[ℝ] ℝ^[I])‖) := by
  sorry

/-- The same for the identity mass (`oracle.applyMass v dst = v`, the default of the adapters):
`‖y - ys‖ ≤ r / (1 - h L)` with `r = ‖y - x - h f (t + h) y‖`, the bound of `design.md` §5.
It stays at `ℝ^[I]`, as `stepImplicit_backwardEuler_residual_le`.
Proof: routine (`stepImplicit_backwardEuler_residual_le` with `M = 1`, `‖1‖ ≤ 1`). -/
theorem stepImplicit_backwardEuler_residual_le_one {σ : Type} (f : ℝ → ℝ^[I] → ℝ^[I])
    (t h eta : ℝ) (x ys : ℝ^[I]) (oracle : StageSolver ℝ (ℝ^[I]) σ) (cfg : ImplicitConfig ℝ)
    (hM : ∀ v dst, oracle.applyMass v dst = v) (L : NNReal) (hL : LipschitzWith L (f (t + h)))
    (hh : 0 ≤ h) (hc : h * L < 1)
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

section NumLeanOps

variable {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] {σ : Type}

/-- The oracle `S` with prepared states: `factor _ hγ` returns `P hγ` (status `converged`),
`jacobian` does nothing, and `solve` and `applyMass` are those of `S`. An accepted step of the solvers is a step of
`stepImplicit` (or `stepBDF2`) with such an oracle, whatever Jacobian reuse prepared the states. -/
def StageSolver.prepared (S : StageSolver ℝ X σ) (P : ℝ → σ) : StageSolver ℝ X σ where
  init := P 0
  applyMass := S.applyMass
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
def IsImplicitSolverStep (f : ℝ → X → X) (method : ImplicitMethod ℝ)
    (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ) (errNorm : ErrorNorm ℝ X) (tp : ℝ)
    (xp : X) (t h : ℝ) (x y : X) : Prop :=
  ∃ P : ℝ → σ, (∀ hγ, ∃ st, (oracle.factor st hγ).1 = P hγ) ∧
    ((∃ η, (stepImplicit f t h x method (oracle.prepared P) cfg η errNorm).1.status = .success ∧
        (stepImplicit f t h x method (oracle.prepared P) cfg η errNorm).1.x = y) ∨
      (∃ m : ImplicitMethod ℝ, (m = method ∨ m = .backwardEuler) ∧ ∃ (η₁ η₂ : ℝ) (xm : X),
        (stepImplicit f t (h / 2) x m (oracle.prepared P) cfg η₁ errNorm).1.status = .success ∧
        (stepImplicit f t (h / 2) x m (oracle.prepared P) cfg η₁ errNorm).1.x = xm ∧
        (stepImplicit f (t + h / 2) (h / 2) xm m (oracle.prepared P) cfg η₂ errNorm).1.status =
          .success ∧
        (stepImplicit f (t + h / 2) (h / 2) xm m (oracle.prepared P) cfg η₂ errNorm).1.x = y) ∨
      (method.isBDF = true ∧ ∃ (xpred : X) (η : ℝ),
        (stepBDF2 f t h (h / (t - tp)) xp x xpred (oracle.prepared P) cfg η errNorm).1.status =
          .success ∧
        (stepBDF2 f t h (h / (t - tp)) xp x xpred (oracle.prepared P) cfg η errNorm).1.x = y))

/-- **Every accepted step of `solveImplicit` is a solver step**: the result starts at
`(t0, x0)`, and each accepted point is an `IsImplicitSolverStep` from the previous one (the
previous-but-one point is the BDF2 history; at `i = 0` it is `(t0, x0)` again, unused). The form
with prepared states is not falsified by Jacobian or factorization reuse; the error test of the
attempt is not part of the statement (its estimate is internal to the solver). For every status.
Proof: planned (loop invariant: a point is appended only after an attempt succeeded). -/
theorem solveImplicit_accepted [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) :
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      IsImplicitSolverStep f method oracle cfg errNorm r.ts[i - 1]! r.xs[i - 1]! r.ts[i]!
        (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! r.xs[i + 1]! := by
  sorry

/-- `ts` and `xs` of `solveImplicit` have `steps + 1` entries. Proof: planned. -/
theorem solveImplicit_sizes (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size := by
  sorry

/-- A `solveImplicit` that ends in `success` ends exactly at `t1`, with the last accepted point.
Proof: planned (the last step is shortened to end at `t1`). -/
theorem solveImplicit_success_end [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! := by
  sorry

/-- The accepted times start at `t0`, lie between `t0` and `t1` and move strictly towards `t1`;
for `t0 = t1` there is only `t0`. Proof: planned. -/
theorem solveImplicit_ts_strictMono (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) := by
  sorry

/-- **The fixed grid of `solveImplicitFixed`**: the stored times are the grid `t0 + n h`,
`h = (t1 - t0) / steps`, from `(t0, x0)`, each step is an `IsImplicitSolverStep` of size `h`, the
status is `success`, `newtonFailed` or `oracleFailed`, and a success stores all `steps + 1` nodes
and ends at `t1`. Proof: planned (induction on the steps). -/
theorem solveImplicitFixed_grid [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (steps : ℕ)
    (hsteps : 0 < steps) (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ)
    (cfg : ImplicitConfig ℝ) (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicitFixed f t0 t1 x0 steps method oracle cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.ts.size ≤ steps + 1 ∧
    (∀ n, n < r.ts.size → r.ts[n]! = t0 + n * ((t1 - t0) / steps)) ∧ r.xs[0]! = x0 ∧
    (∀ n, n + 1 < r.ts.size →
      IsImplicitSolverStep f method oracle cfg errNorm r.ts[n - 1]! r.xs[n - 1]! r.ts[n]!
        ((t1 - t0) / steps) r.xs[n]! r.xs[n + 1]!) ∧
    (r.status = .success ∨ r.status = .newtonFailed ∨ r.status = .oracleFailed) ∧
    (r.status = .success → r.ts.size = steps + 1 ∧ r.t = t1 ∧ r.x = r.xs.back!) := by
  sorry

section CopyInto

variable [CopyInto X] [LawfulCopyInto X]

/-- `solveImplicitFinal` is `solveImplicit` without the arrays: the same steps, so the final
point, the status and every count agree. Proof: planned (the loops are the same; the storing one
appends to the arrays). -/
theorem solveImplicitFinal_eq (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : ImplicitMethod ℝ)
    (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ) (errNorm : ErrorNorm ℝ X) :
    solveImplicitFinal f t0 t1 x0 method oracle cfg errNorm =
      (solveImplicit f t0 t1 x0 method oracle cfg errNorm).final := by
  sorry

/-- `solveImplicitFixedFinal` is `solveImplicitFixed` without the arrays. Proof: planned. -/
theorem solveImplicitFixedFinal_eq (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (steps : ℕ)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ) (errNorm : ErrorNorm ℝ X) :
    solveImplicitFixedFinal f t0 t1 x0 steps method oracle cfg errNorm =
      (solveImplicitFixed f t0 t1 x0 steps method oracle cfg errNorm).final := by
  sorry

end CopyInto

end NumLeanOps

/-! ## In-place solvers -/

section NumLeanOpsInPlace

variable {R : Type} {Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
  [Axpy R X] [CopyInto X] {σ : Type}

/-- An in-place right-hand side that ignores its buffer and computes `fp t x` gives
`solveImplicitFinal fp …` (the mass is the oracle's, the same on both sides), at any scalar, state
and error norm. Proof: routine (`funext`, then `rfl`). -/
theorem solveImplicitFinalInPlace_eq (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R) (errNorm : ErrorNorm R X) :
    solveImplicitFinalInPlace f t0 t1 x0 method oracle cfg errNorm =
      solveImplicitFinal fp t0 t1 x0 method oracle cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- As `solveImplicitFinalInPlace_eq`, for `solveImplicitFixedFinalInPlace`. Proof: routine. -/
theorem solveImplicitFixedFinalInPlace_eq (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : ImplicitMethod R) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R)
    (errNorm : ErrorNorm R X) :
    solveImplicitFixedFinalInPlace f t0 t1 x0 steps method oracle cfg errNorm =
      solveImplicitFixedFinal fp t0 t1 x0 steps method oracle cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

end NumLeanOpsInPlace

end SciLeanReborn.ODE
