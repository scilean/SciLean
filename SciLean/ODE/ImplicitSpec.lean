module

public import SciLean.ODE.Implicit
public import SciLean.ODE.Internal.Theory.Implicit
public import SciLean.ODE.Internal.Theory.ImplicitStability
public import SciLean.ODE.Internal.Theory.BDF
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# ODE: guarantees of the implicit solvers

What the solvers of `SciLean.ODE.Implicit` will guarantee, at `ℝ`, for an invertible mass
operator $M$. The solvers are not implemented yet, so most of these are not proved yet; each
statement says so. The statements about the methods themselves are in
`SciLean.ODE.ImplicitMethodsSpec`.

* **Stage residual:** `implicitStage_residual_le` (proved),
  `stepImplicit_backwardEuler_residual_le`, `stepImplicit_backwardEuler_residual_le_one`.
* **Global error of exact steps:** `theta_error_le`, `crankNicolson_error_le`,
  `implicitDIRK_error_le`.
* **The solvers:** `solveImplicit_accepted`, `solveImplicit_sizes`, `solveImplicit_success_end`,
  `solveImplicit_ts_strictMono`, `solveImplicitFixed_grid`, `solveImplicitFinal_eq`,
  `solveImplicitFixedFinal_eq`.
* **In-place forms:** `solveImplicitFinalInPlace_eq`, `solveImplicitFixedFinalInPlace_eq`. These
  are proved from the definitions alone, so they hold whatever the solvers compute, but
  `#print axioms` lists `sorry` until the solvers exist.

The statements about the solvers hold for any `errNorm`, at a generic state
(`[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]`, with `[CopyInto X]` for the final-state forms). The
residual bounds of `SciLean.ODE.stepImplicit` are at `ℝ^[I]`.
-/

@[expose] public section

namespace SciLean.ODE

open NumLean SciLean.Theory.ODE

/-! ## The stage equation residual -/

section Residual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A stage equation solved approximately is close to its exact solution. If `zs` solves
$M z - hγ g(z) = rhs$ and `z` solves it up to a residual of norm at most `r`, then
$‖z - zs‖ ≤ ‖M^{-1}‖ r / (1 - |hγ| L ‖M^{-1}‖)$, for an `L`-Lipschitz `g` and $|hγ| L ‖M^{-1}‖ < 1$.
The
stages of `SciLean.ODE.stepImplicit` have this form, so Newton's stopping accuracy bounds the
stage error. -/
theorem implicitStage_residual_le (M : E ≃L[ℝ] E) (g : E → E) (L : NNReal)
    (hg : LipschitzWith L g) (hγ r : ℝ) (rhs z zs : E) (hzs : M zs - hγ • g zs = rhs)
    (hz : ‖M z - hγ • g z - rhs‖ ≤ r) (hc : |hγ| * L * ‖(M.symm : E →L[ℝ] E)‖ < 1) :
    ‖z - zs‖ ≤ ‖(M.symm : E →L[ℝ] E)‖ * r / (1 - |hγ| * L * ‖(M.symm : E →L[ℝ] E)‖) :=
  stage_residual_le M g L hg hγ r rhs z zs hzs hz hc

end Residual

section StepResidual

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The output `y` of `SciLean.ODE.stepImplicit` with backward Euler is close to the exact step
`ys`, whatever Newton did and whatever `cfg` is: $‖y - ys‖ ≤ ‖M^{-1}‖ r / (1 - h L ‖M^{-1}‖)$, where
$r = ‖M (y - x) - h f(t + h, y)‖$ is the residual you can compute. It needs the oracle's mass to
be $M$ (`hM`), `f (t + h)` to be `L`-Lipschitz, $h ≥ 0$ and $h L ‖M^{-1}‖ < 1$.

Not proved yet. -/
-- `implicitStage_residual_le` with z = y - x, zs = ys - x, rhs = 0.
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

/-- `stepImplicit_backwardEuler_residual_le` for the identity mass, the default of the stage
solvers: $‖y - ys‖ ≤ r / (1 - h L)$ with $r = ‖y - x - h f(t + h, y)‖$.

Not proved yet. -/
-- `stepImplicit_backwardEuler_residual_le` with M = 1, ‖1‖ ≤ 1.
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

/-- The θ-method has order 1 for every θ in $[0, 1]$: exact θ steps on an equal grid end within
$C h$ of the solution. It needs $t_0 ≤ t_1$, an invertible $M$, an `L`-Lipschitz right-hand side,
a $C^2$ solution `y` of $M y' = f(t, y)$, and $h L ‖M^{-1}‖ ≤ ½$, which makes the steps unique.
`C` does not depend on `steps`.

Not proved yet. -/
-- Local defect y(t + h) - y t - h (θ y'(t + h) + (1 - θ) y' t) = O(h²) by Taylor, then the error
-- recursion (1 - hθL‖M⁻¹‖) eₙ₊₁ ≤ (1 + h(1 - θ)L‖M⁻¹‖) eₙ + O(h²) and `iterate_error_le`.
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

/-- Crank–Nicolson has order 2: as `theta_error_le` at $θ = ½$, for a $C^3$ solution, with the
bound $C h^2$.

Not proved yet. -/
-- The trapezoidal defect is O(h³); the same recursion.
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

/-- A DIRK method has the order of its order conditions: for an invertible $M$ and a tableau of
order $p ≤ 4$ with nodes equal to the row sums, exact steps on an equal grid end within $C h^p$ of
the solution for small $h$. It needs $t_0 ≤ t_1$, a right-hand side that is $C^{p+1}$ and
`L`-Lipschitz, and a solution `y` of $M y' = f(t, y)$. `SciLean.ODE.sdirk2_order`,
`SciLean.ODE.esdirk32_order` and `SciLean.ODE.esdirk43_order` give the orders of the named tableaus.

Not proved yet. -/
-- Proof: hard (`Theory.ODE.dirk_error_le`).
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

/-- The stage solver `S` with fixed prepared states: `factor _ hγ` returns `P hγ` with status
`converged`, `jacobian` does nothing, and `solve` and `applyMass` are those of `S`. Used to state
`IsImplicitSolverStep`, so that it holds whatever Jacobian reuse prepared the states. -/
def StageSolver.prepared (S : StageSolver ℝ X σ) (P : ℝ → σ) : StageSolver ℝ X σ where
  init := P 0
  applyMass := S.applyMass
  jacobian := fun st _ _ => st
  factor := fun _ hγ => (P hγ, .converged)
  solve := S.solve

/-- `y` is what one accepted attempt of the implicit solvers computes from `x` at time `t` with
step size `h`. `tp` and `xp` are the previous accepted point, which BDF2 reads. For some states
prepared by `oracle.factor` and some starting rates, `y` is one of the following, each with
status `success`:
* one `SciLean.ODE.stepImplicit` of `method`, as with embedded estimates, BDF1 and fixed steps;
* two `SciLean.ODE.stepImplicit` of size `h / 2` of `method` or of backward Euler, as with step
  doubling and Rannacher startup;
* for `bdf`, one `SciLean.ODE.stepBDF2` with ratio `h / (t - tp)` from some predictor. -/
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

/-- Every accepted step of `SciLean.ODE.solveImplicit` is an `IsImplicitSolverStep` from the
previous accepted point, and the result starts at `(t0, x0)`. This holds for every status and is
not affected by Jacobian or factorization reuse. The error test is not part of the statement.

Not proved yet. -/
-- Loop invariant: a point is appended only after an attempt succeeded.
theorem solveImplicit_accepted [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) :
    r.ts[0]! = t0 ∧ r.xs[0]! = x0 ∧
    ∀ i, i + 1 < r.ts.size →
      IsImplicitSolverStep f method oracle cfg errNorm r.ts[i - 1]! r.xs[i - 1]! r.ts[i]!
        (r.ts[i + 1]! - r.ts[i]!) r.xs[i]! r.xs[i + 1]! := by
  sorry

/-- `ts` and `xs` of `SciLean.ODE.solveImplicit` have `steps + 1` entries.

Not proved yet. -/
theorem solveImplicit_sizes (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size := by
  sorry

/-- A `SciLean.ODE.solveImplicit` that ends in `success` ends exactly at `t1`, with the last
accepted point.

Not proved yet. -/
-- The last step is shortened to end at t1.
theorem solveImplicit_success_end [Inhabited X] (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) (hsucc : r.status = .success) :
    r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! := by
  sorry

/-- The accepted times of `SciLean.ODE.solveImplicit` start at `t0`, stay between `t0` and `t1`
and move strictly towards `t1`. For `t0 = t1` there is only `t0`.

Not proved yet. -/
theorem solveImplicit_ts_strictMono (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X)
    (method : ImplicitMethod ℝ) (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ)
    (errNorm : ErrorNorm ℝ X) (r : ImplicitResult ℝ X)
    (hr : r = solveImplicit f t0 t1 x0 method oracle cfg errNorm) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) := by
  sorry

/-- `SciLean.ODE.solveImplicitFixed` stays on the equal grid $t_n = t_0 + n h$, from `(t0, x0)`,
and each step is an `IsImplicitSolverStep` of size $h$. The status is `success`, `newtonFailed`
or `oracleFailed`. A success stores all `steps + 1` nodes and ends at `t1`.

Not proved yet. -/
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

variable [CopyInto X]

/-- `SciLean.ODE.solveImplicitFinal` gives `SciLean.ODE.solveImplicit` without the arrays: the
same steps, so the final point, the status and every count agree.

Not proved yet. -/
theorem solveImplicitFinal_eq (f : ℝ → X → X) (t0 t1 : ℝ) (x0 : X) (method : ImplicitMethod ℝ)
    (oracle : StageSolver ℝ X σ) (cfg : ImplicitConfig ℝ) (errNorm : ErrorNorm ℝ X) :
    solveImplicitFinal f t0 t1 x0 method oracle cfg errNorm =
      (solveImplicit f t0 t1 x0 method oracle cfg errNorm).final := by
  sorry

/-- `SciLean.ODE.solveImplicitFixedFinal` gives `SciLean.ODE.solveImplicitFixed` without the
arrays.

Not proved yet. -/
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

/-- A right-hand side for `SciLean.ODE.solveImplicitFinalInPlace` that ignores its buffer and
computes `fp t x` gives the same result as `SciLean.ODE.solveImplicitFinal` with `fp`, at any
scalar, state and error norm. -/
theorem solveImplicitFinalInPlace_eq (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R) (errNorm : ErrorNorm R X) :
    solveImplicitFinalInPlace f t0 t1 x0 method oracle cfg errNorm =
      solveImplicitFinal fp t0 t1 x0 method oracle cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- As `solveImplicitFinalInPlace_eq`, for `SciLean.ODE.solveImplicitFixedFinalInPlace`. -/
theorem solveImplicitFixedFinalInPlace_eq (f : R → X → X → X) (fp : R → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : ImplicitMethod R) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R)
    (errNorm : ErrorNorm R X) :
    solveImplicitFixedFinalInPlace f t0 t1 x0 steps method oracle cfg errNorm =
      solveImplicitFixedFinal fp t0 t1 x0 steps method oracle cfg errNorm := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

end NumLeanOpsInPlace

end SciLean.ODE
