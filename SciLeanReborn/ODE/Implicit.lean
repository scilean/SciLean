module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Types
public import SciLeanReborn.ODE.Internal.Impl.ImplicitTableau
public import SciLeanReborn.LinearAlgebra.Direct
public import SciLeanReborn.LinearAlgebra.Iterative
public import SciLeanReborn.RootFinding.NewtonKrylov

/-!
# ODE: implicit methods

Problems `M x' = f t x`, `x t0 = x0`, with a constant linear mass operator `M : R^[I] → R^[I]`
(identity for ordinary ODEs, singular for semi-explicit DAEs), solved by the implicit methods
`ImplicitMethod` with a stage-solver oracle `StageSolver` (types in `SciLeanReborn.ODE.Types`).

* `ImplicitMethod.order`, `stages`, `tableau?`, `hasEmbedded`, `usesRannacher`, `isBDF`: the
  method data; the coefficients are in `ODE/Internal/Impl/ImplicitTableau.lean`.
* `stepImplicit`: one step (the BDF1 step for `bdf`), with simplified Newton for the stages;
  `stepBDF2`: one variable-step BDF2 step.
* `solveImplicit`, `solveImplicitFixed`: adaptive and fixed-step solvers storing `ts`, `xs`.
* `solveImplicitFinal`, `solveImplicitFixedFinal`: final state only (memory `O(state)`), defined
  from `solveImplicitFinalInPlace`, `solveImplicitFixedFinalInPlace` (in-place `f` and `M`).
* `StageSolver.dense`, `StageSolver.krylov`: the oracle adapters (LU of `M - hγ J`; GMRES on
  `v ↦ M v - hγ J v`); `consistentInit`: consistent `x0` for a semi-explicit index-1 DAE.

`M` is the last argument, the identity by default. The bodies delegate to `ODE/Internal/Impl`
(`sorry` in this skeleton).

## Algorithms of the solvers

**Steps.** A step from `(t, x)` with step `h` is `stepImplicit` (stages, simplified Newton, its
tests and counts), except for the oracle calls, which follow the reuse rules below, and `η`,
which is carried from step to step (`1` at the start). For `bdf`, see *BDF*.

**Oracle reuse.** `jacobian` is called at `(t, x)` at the start of a step unless the Jacobian is
kept: after an accepted step whose Newton rate `Θ` (the largest last `Θₖ` over its stages, `0`
for a stage that stopped at `k = 0`) is `≤ cfg.jacobianRate`, the next step keeps it; a retry
after an error-test rejection keeps it if it was evaluated at this `(t, x)`. `factor st hγ` is
called only when `hγ` differs from the last `factor`'s (exact comparison of the computed values)
or the Jacobian changed since; with `cfg.keepStep` a proposed step ratio in `[1, keepStep]` keeps
`h`, so a step with a kept Jacobian needs no `factor`.

**Newton or oracle failure** (adaptive): the attempt is rejected, `newtonFailures` counted, `h`
divided by `4`, and the Jacobian re-evaluated at `(t, x)` if the failed attempt used a kept one;
`|h| < cfg.minStep` stops with `stepTooSmall`; `cfg.maxNewtonFailures` consecutive failures stop
with `newtonFailed` (`oracleFailed` if the last was the oracle's `breakdown`).

**Error estimate** `e` of an attempt with result `x₁`, by method:
* `theta`, `backwardEuler`, `crankNicolson`: step doubling. One step of `h` gives `x_F`, two
  steps of `h/2` give `x_H`, the accepted value; `e = (x_H - x_F) / (2ᵖ - 1)`, `p = method.order`
  (the error of `x_H`). The three steps share the Jacobian at `(t, x)`, with two `factor` calls.
* `sdirk2`, `esdirk32`, `esdirk43`, `customDIRK` with `bHat`: the embedded estimate, filtered:
  `e = W⁻¹ ∑ᵢ (bᵢ - b̂ᵢ) gᵢ` with the `W = M - hγ J` of the last implicit stage (one extra
  `solve`). This is `W⁻¹ M (x₁ - x̂₁)`, Shampine's filter (Hairer–Wanner IV.8 (8.19)–(8.20);
  unchecked): it needs no `M⁻¹`, so it works for singular `M`, and it damps the stiff components
  that the raw `x₁ - x̂₁` overestimates (`sdirk2`'s `b̂` is not L-stable). Recommended over the
  raw estimate, which needs `M⁻¹`. A `customDIRK` without `bHat` uses step doubling.
* `bdf`: the predictor–corrector difference times the variable-step constant (*BDF*).
The error norm is the weighted RMS norm `√(1/m ∑ₗ (wₗ eₗ / sₗ)²)` with
`sₗ = atol + rtol · max |xₗ| |x₁ₗ|` (as `errorNorm`): an algebraic component (`cfg.algebraic`) has
`wₗ = 1` for `full`, `wₗ = |h|` for `scaleByStep`, and is left out for `exclude`; `m` counts the
components not left out (the norm is `0` if `m = 0`). An attempt is accepted iff `err ≤ 1`.

**Step size.** The explicit solver's elementary controller (`ODE.solve`, not PI; a PI controller
is a review question): `h_new = h · min(clamp(0.9 · err^(-1/q), 0.2, 10), cfg.maxStepRatio)`,
the factor `10` (before the cap) for `err = 0` and at most `1` after a rejection; then a factor in
`[1, keepStep]` becomes `1`, `|h_new|` is capped by `cfg.maxStep` if positive, and a step that
would pass `t1` ends exactly at `t1`. `q = p` with an embedded estimate, `p + 1` with step
doubling, and `k + 1` for BDFk.

**Initial step.** `cfg.initStep`, or for `0` the heuristic of `ODE.solve` (SciPy's
`select_initial_step`, with `q`) applied to `f t0 x0` as the derivative, in the error norm above
(two extra evaluations of `f`). It is exact for `M = 1`; for another `M` it is off by the scale of
`M`, which the first error tests correct by rejections (`M⁻¹ f` through the oracle at `hγ = 0` is
the alternative, for the review; it fails for singular `M`).

**Rannacher startup** (`theta`, `backwardEuler`, `crankNicolson`; `m = cfg.rannacherSteps`).
Fixed step: each of the first `min m steps` steps of size `h` is replaced by two backward Euler
steps of size `h/2`, so the grid `t0 + n h` is kept and the half-step points are not stored.
Adaptive: each of the first `m` accepted steps is two backward Euler steps of `h/2` with the
step-doubling estimate of backward Euler (`p = 1`, `q = 2`).

**BDF** (`bdf k`, order `min (max k 1) 2`). With `hₙ = tₙ₊₁ - tₙ` and `ω = hₙ / hₙ₋₁`, the
variable-step BDF2 is `M ((1 + 2ω)/(1 + ω) xₙ₊₁ - (1 + ω) xₙ + ω²/(1 + ω) xₙ₋₁) = hₙ f tₙ₊₁ xₙ₊₁`
(Hairer–Wanner III.5; unchecked), i.e. one stage `M z = γ hₙ f tₙ₊₁ (xₙ + z) + ω²/(1 + 2ω) ·
M (xₙ - xₙ₋₁)` for `z = xₙ₊₁ - xₙ`, `γ = (1 + ω)/(1 + 2ω)`, solved by the Newton iteration of
`stepImplicit` from the predictor (`stepBDF2`). Startup: BDF1 steps (`stepImplicit`, from
`z⁰ = 0`) for the first step, estimated by step doubling (no history), and the second, estimated
with the linear predictor `xᵖ = xₙ + ω (xₙ - xₙ₋₁)`, `e = -ω (xₙ₊₁ - xᵖ)`; then BDF2 with the
quadratic predictor through `xₙ₋₂, xₙ₋₁, xₙ` and `e = -A hₙ³ / (Π - A hₙ³) · (xₙ₊₁ - xᵖ)`,
`A = (1 + ω)² / (ω (1 + 2ω))`,
`Π = hₙ (hₙ + hₙ₋₁) (hₙ + hₙ₋₁ + hₙ₋₂)` (`-2/7` at constant steps: the leading local errors of
corrector and predictor, by Milne's device). The ratio is limited by `ω ≤ ωmax = cfg.maxStepRatio`,
which must be `< 1 + √2` for zero stability (Grigorieff); a rejection or Newton failure keeps the
history and only changes `hₙ`.

**Statuses and counts.** `success` at `t1` (also for `t0 = t1`, with no step); `maxSteps` after
`cfg.maxSteps` attempts (accepted, rejected and failed in Newton); `stepTooSmall`, `newtonFailed`,
`oracleFailed` as above. `steps` the accepted steps, `rejected` the error-test rejections,
`newtonFailures` the failed attempts; `newtonIters`, `jacobians`, `factorizations`, `solves`
(Newton, filter and `M⁻¹` solves) and `evals` (as in `stepImplicit`, plus the initial step's)
over all attempts and the step-doubling substeps.

**DAEs.** `M` may be singular: `x0` must then be consistent (`consistentInit` for semi-explicit
index 1). The stiffly accurate methods with `|R(∞)| < 1` (backward Euler, `sdirk2`, the ESDIRKs)
and `bdf` satisfy the algebraic equations at every step up to the Newton tolerance, and have the
index-1 convergence theorems; `theta θ` propagates the residual of the algebraic equations by the
factor `-(1 - θ)/θ` (`-1` for Crank–Nicolson). The Stokes-type index 2 (`M = diag(M_u, 0)`,
`B u = 0`) is allowed and tested (Phase 6), without theorems; `algebraicError := .exclude` and
`theta (½ + ε)` or Rannacher startup are recommended there.
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]

/-! ## Method data -/

section Method

/-- Order of the propagated solution: `theta θ` has order `1` for every `θ` (the scalar is not
compared; `crankNicolson` is the order-2 θ-method), `bdf k` the order of its highest formula,
`min (max k 1) 2`; `customDIRK` its given order. -/
def ImplicitMethod.order : ImplicitMethod R → ℕ
  | .theta _ => 1
  | .backwardEuler => 1
  | .crankNicolson => 2
  | .sdirk2 => 2
  | .esdirk32 => 3
  | .esdirk43 => 4
  | .bdf k => min (max k 1) 2
  | .customDIRK _ p => p

/-- Number of tableau stages, the explicit first stage of an ESDIRK included (so `theta` and
`crankNicolson` have `2`, of which one implicit); `1` for `bdf`, which solves one nonlinear
system per step. -/
def ImplicitMethod.stages : ImplicitMethod R → ℕ
  | .theta _ => 2
  | .backwardEuler => 1
  | .crankNicolson => 2
  | .sdirk2 => 2
  | .esdirk32 => 4
  | .esdirk43 => 6
  | .bdf _ => 1
  | .customDIRK (s := s) _ _ => s

/-- The tableau of a one-step method, `none` for `bdf` (a multistep method). The θ family is the
two-stage stiffly accurate ESDIRK `c = (0, 1)`, `a = [[0, 0], [1 - θ, θ]]`, `b = (1 - θ, θ)`,
Crank–Nicolson at `θ = ½`; backward Euler is the one-stage `a = [[1]]`, `b = c = (1)`; neither
has an embedded pair. `sdirk2` has `b̂ = (1, 0)` (`Impl.ODE.sdirk2BHat`). The ESDIRK coefficients
are `sorry` until Phase 4. -/
def ImplicitMethod.tableau? : (m : ImplicitMethod R) → Option (ImplicitTableau R m.stages)
  | .theta θ => some ⟨Impl.ODE.thetaA θ, Impl.ODE.thetaB θ, Impl.ODE.thetaC, none⟩
  | .backwardEuler =>
    some ⟨Impl.ODE.backwardEulerA, Impl.ODE.backwardEulerB, Impl.ODE.backwardEulerC, none⟩
  | .crankNicolson =>
    some ⟨Impl.ODE.thetaA (1 / 2), Impl.ODE.thetaB (1 / 2), Impl.ODE.thetaC, none⟩
  | .sdirk2 =>
    some ⟨Impl.ODE.sdirk2A, Impl.ODE.sdirk2B, Impl.ODE.sdirk2C, some Impl.ODE.sdirk2BHat⟩
  | .esdirk32 =>
    some ⟨Impl.ODE.esdirk32A, Impl.ODE.esdirk32B, Impl.ODE.esdirk32C, some Impl.ODE.esdirk32BHat⟩
  | .esdirk43 =>
    some ⟨Impl.ODE.esdirk43A, Impl.ODE.esdirk43B, Impl.ODE.esdirk43C, some Impl.ODE.esdirk43BHat⟩
  | .bdf _ => none
  | .customDIRK tab _ => some tab

/-- Whether the adaptive solver estimates the error by an embedded pair (`sdirk2`, `esdirk32`,
`esdirk43`, a `customDIRK` with `bHat`). Otherwise the one-step methods use step doubling and
`bdf` its predictor–corrector difference. Decided without reading the coefficients. -/
def ImplicitMethod.hasEmbedded : ImplicitMethod R → Bool
  | .sdirk2 | .esdirk32 | .esdirk43 => true
  | .customDIRK tab _ => tab.bHat.isSome
  | _ => false

/-- Whether `ImplicitConfig.rannacherSteps` applies: `theta`, `backwardEuler`, `crankNicolson`. -/
def ImplicitMethod.usesRannacher : ImplicitMethod R → Bool
  | .theta _ | .backwardEuler | .crankNicolson => true
  | _ => false

/-- Whether the method is the multistep `bdf`. -/
def ImplicitMethod.isBDF : ImplicitMethod R → Bool
  | .bdf _ => true
  | _ => false

end Method

/-! ## One step -/

/-- One step of `method` from `(t, x)` with step `h` for `M x' = f t x`, with the oracle `oracle`
(started from `oracle.init`) and the Newton options of `cfg`; for `bdf` it is the BDF1 step,
backward Euler (the variable-step BDF2 step needs the history, kept by the solvers). Returns
`(res, η)`: `res` is the step as an `ImplicitFinalResult` (`t + h` and `x₁`, status `success`,
`steps = 1`; on failure `t` and `x` unchanged, status `newtonFailed` or `oracleFailed`,
`steps = 0`, `newtonFailures = 1`; `rejected = 0`: there is no error test here), and `η` the last
Newton rate estimate, to pass as `eta` to the next step (`eta = 1` for a first step).

**Stages** (tableau `(a, b, c)` of `method.tableau?`), with `gⱼ = h f (t + cⱼ h) (x + zⱼ)`, the
Z-form `M zᵢ = ∑ⱼ≤ᵢ aᵢⱼ gⱼ` (Hairer–Wanner IV.8 (8.2a); unchecked), for `i = 0, …, s - 1`:
* `aᵢᵢ = 0` (only `i = 0`, the explicit first stage of an ESDIRK): `z₀ = 0`, `g₀ = h f t x`;
* `aᵢᵢ ≠ 0`: `zᵢ` by simplified Newton (below), then `gᵢ = (M zᵢ - ∑ⱼ<ᵢ aᵢⱼ gⱼ) / aᵢᵢ` from the
  stage equation, by one application of `M` and without evaluating `f` at the converged stage
  (an evaluation would amplify the Newton error by `‖h J‖`; Hairer–Wanner IV.8, unchecked).

**Update.** A stiffly accurate tableau (`b` equal to the last row of `a`) gives
`x₁ = x + zₛ₋₁`. Otherwise, if every `aᵢᵢ ≠ 0`, `x₁ = x + ∑ᵢ dᵢ zᵢ` with `dᵀ = bᵀ a⁻¹`
(Hairer–Wanner IV.8 (8.2b); unchecked), which needs no solve with `M`. A tableau that is neither
(an ESDIRK that is not stiffly accurate, only possible for `customDIRK`) needs
`x₁ = x + ∑ᵢ bᵢ M⁻¹ gᵢ`: the step applies `M⁻¹` by the oracle at `hγ = 0` (`factor st 0`, then
one `solve` per `gᵢ`), which reports `breakdown` for singular `M` and ends in `oracleFailed`;
whether such tableaus should rather be rejected is a review question.

**Oracle calls.** `jacobian st t x` once, at the start of the step. `factor st (h aᵢᵢ)` at the
first implicit stage and again at a stage whose `aᵢᵢ` differs from the previous implicit stage's
(once per step for SDIRK, ESDIRK and the θ family); a `breakdown` ends the step with
`oracleFailed`. Every `solve` gets the tolerance `cfg.linearRtol` (relative, as in
`StageSolver`) and a solver-owned buffer.

**Simplified Newton for stage `i`** (Hairer–Wanner IV.8; equation numbers unchecked). With the
residual `ρ(z) = ∑ⱼ<ᵢ aᵢⱼ gⱼ + aᵢᵢ h f (t + cᵢ h) (x + z) - M z` and the frozen
`W = M - h aᵢᵢ J`, iteration `k = 0, 1, …` solves `W Δₖ = ρ(zₖ)` by `solve` and sets
`zₖ₊₁ = zₖ + Δₖ`: one evaluation of `f`, one application of `M` and one `solve` per iteration. A
`solve` with `maxIter` still gives `Δₖ`; with `breakdown` the step ends with `oracleFailed`.
* Start: `z⁰ = (cᵢ / cⱼ) zⱼ` for the last earlier stage `j` with `cⱼ ≠ 0` (extrapolation linear
  in `c` through `z = 0` at `c = 0`), else `z⁰ = 0`.
* Norm: `‖v‖ = √(1/n ∑ₗ (vₗ / sₗ)²)` with `sₗ = cfg.atol + cfg.rtol |xₗ|` at the start of the step
  (the scale of `errorNorm`; `sₗ > 0` is the caller's, e.g. `atol > 0`), over all components:
  the `algebraic` mask does not apply here (a review question for index 2).
* Rate: for `k ≥ 1`, `Θₖ = ‖Δₖ‖ / ‖Δₖ₋₁‖` and `ηₖ = Θₖ / (1 - Θₖ)`; for `k = 0`,
  `η₀ = max(η', machinePrec) ^ 0.8`, where `η'` is the last `η` of the previous implicit stage, or
  `eta` for the first one (`radau5`'s `faccon`).
* Tests after iteration `k`, in this order:
  1. `‖Δₖ‖ ≤ machinePrec · ‖x + zₖ₊₁‖` (the increment is at the rounding level of the stage
     value): converged, `zᵢ = zₖ₊₁`;
  2. `k ≥ 1` and `Θₖ ≥ 1`: diverged, failure;
  3. `ηₖ ‖Δₖ‖ ≤ cfg.kappa`: converged, `zᵢ = zₖ₊₁`;
  4. `k ≥ 1` and `Θₖ ^ (kmax - 1 - k) / (1 - Θₖ) · ‖Δₖ‖ > cfg.kappa`: too slow, failure.
     After iteration `k` there are `kmax - 1 - k` iterations left, which shrink the increment
     to about `Θₖ ^ (kmax - 1 - k) · ‖Δₖ‖`; divided by `1 - Θₖ` it still exceeds `κ`. This is
     `radau5`'s `faccon · θ^(nit-1-newt) · dyno ≥ fnewt` with its 1-based `newt = k + 1`.
     `k` is 0-based here, so the exponent is one less than in the 1-based
     `Θₖ ^ (kmax - k)` of Hairer–Wanner IV.8 (unchecked);
  5. `k + 1 = cfg.kmax`: failure.
  Every failure ends the step with `newtonFailed`.
* Zero tests: test 1 is the `machinePrec · scale` test (at `ℝ`, `Δₖ = 0`). `Θₖ` divides by
  `‖Δₖ₋₁‖ > 0`, since test 1 or 3 would have stopped at `k - 1` (`kappa > 0`), and `ηₖ` by
  `1 - Θₖ > 0` after test 2. The tests `aᵢᵢ = 0`, `cⱼ = 0`, equal diagonal entries and stiff
  accuracy are exact on the tableau data, by design.

**Counts.** `newtonIters` the iterations of all stages; `jacobians = 1`; `factorizations` the
`factor` calls; `solves` the `solve` calls; `evals` the evaluations of `f` (one per Newton
iteration, plus `g₀` of an explicit first stage). Applications of `M` are not counted. -/
def stepImplicit {σ : Type} (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I])
    (method : ImplicitMethod R) (oracle : StageSolver R I σ) (cfg : ImplicitConfig R := {})
    (M : R^[I] → R^[I] := fun v => v) (eta : R := 1) : ImplicitFinalResult R (R^[I]) × R :=
  sorry

/-- One variable-step BDF2 step (*Algorithms*, BDF) from `x` at `t` with step `h`, ratio
`ω = h / hₙ₋₁` and previous value `xp` at `t - h / ω`: the stage
`M z = γ h f (t + h) (x + z) + ω²/(1 + 2ω) M (x - xp)`, `γ = (1 + ω)/(1 + 2ω)`, by the simplified
Newton iteration of `stepImplicit` (its norm, rates, tests, failures and counts) started from the
predictor, `z⁰ = xpred - x`; `jacobian st t x` once and `factor st (h γ)` once. Returns
`(res, η)` as `stepImplicit`, with `res.x = x + z` on success. -/
def stepBDF2 {σ : Type} (f : R → R^[I] → R^[I]) (t h ω : R) (xp x xpred : R^[I])
    (oracle : StageSolver R I σ) (cfg : ImplicitConfig R := {}) (M : R^[I] → R^[I] := fun v => v)
    (eta : R := 1) : ImplicitFinalResult R (R^[I]) × R :=
  sorry

/-! ## Solvers

The algorithms are fixed in the section *Algorithms of the solvers* of the module docstring. -/

/-- Adaptive final-state solve of `M x' = f t x`, `x t0 = x0` from `t0` to `t1` (`t1 < t0`
integrates backwards), in place: `f t x dst` and `M x dst` return `f t x` and `M x` written into
the solver-owned buffer `dst`. The buffers (the state, from the consumed `x0`; per stage `zᵢ` and
`gᵢ`; the Newton residual and increment; the error estimate; the BDF history or the step-doubling
results) are allocated once: memory `O(s · n)` plus the oracle's state, whatever the number of
steps. Steps, error estimates (step doubling for `theta`, `backwardEuler`, `crankNicolson`; the
filtered embedded estimate for `sdirk2`, `esdirk32`, `esdirk43`, `customDIRK` with `bHat`; the
predictor–corrector difference for `bdf`), step-size control, initial step, Rannacher startup,
Newton failures, Jacobian reuse, statuses and counts: module docstring, *Algorithms*. `M` must
be the operator the oracle was built with. -/
def solveImplicitFinalInPlace {σ : Type} (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R)
    (x0 : R^[I]) (method : ImplicitMethod R) (oracle : StageSolver R I σ)
    (cfg : ImplicitConfig R := {}) (M : R^[I] → R^[I] → R^[I] := fun v _ => v) :
    ImplicitFinalResult R (R^[I]) :=
  sorry

/-- `steps` equal steps of `h = (t1 - t0) / steps` in place, buffers as in
`solveImplicitFinalInPlace`; no error estimate. Each step is `stepImplicit` with the oracle reuse
rules (*Algorithms*), `bdf` is BDF1 for the first step and BDF2 with `ω = 1` after (if
`maxOrder ≥ 2`), and Rannacher startup keeps the grid. A Newton or oracle failure, after one retry
with a fresh Jacobian if it was reused, stops at the last node with `newtonFailed` or
`oracleFailed`; otherwise the status is `success`. `steps = 0` returns `x0` at `t0`. -/
def solveImplicitFixedFinalInPlace {σ : Type} (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R)
    (x0 : R^[I]) (steps : ℕ) (method : ImplicitMethod R) (oracle : StageSolver R I σ)
    (cfg : ImplicitConfig R := {}) (M : R^[I] → R^[I] → R^[I] := fun v _ => v) :
    ImplicitFinalResult R (R^[I]) :=
  sorry

/-- Final-state adaptive solve for a pure `f` and `M`, defined from `solveImplicitFinalInPlace`
(which then ignores its buffers), so that their equality is definitional. -/
def solveImplicitFinal {σ : Type} (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (method : ImplicitMethod R) (oracle : StageSolver R I σ) (cfg : ImplicitConfig R := {})
    (M : R^[I] → R^[I] := fun v => v) : ImplicitFinalResult R (R^[I]) :=
  solveImplicitFinalInPlace (fun t x _ => f t x) t0 t1 x0 method oracle cfg (fun v _ => M v)

/-- Final-state fixed-step solve for a pure `f` and `M`, defined from
`solveImplicitFixedFinalInPlace`. -/
def solveImplicitFixedFinal {σ : Type} (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (steps : ℕ) (method : ImplicitMethod R) (oracle : StageSolver R I σ)
    (cfg : ImplicitConfig R := {}) (M : R^[I] → R^[I] := fun v => v) :
    ImplicitFinalResult R (R^[I]) :=
  solveImplicitFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method oracle cfg
    (fun v _ => M v)

/-- Adaptive solve storing the accepted points: the same steps, status and counts as
`solveImplicitFinal`, with `ts` (`t0` first, `t1` last on success) and `xs` the states there.
There is no dense output: `x' = M⁻¹ f t x` is not available for singular `M`. -/
def solveImplicit {σ : Type} (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (method : ImplicitMethod R) (oracle : StageSolver R I σ) (cfg : ImplicitConfig R := {})
    (M : R^[I] → R^[I] := fun v => v) : ImplicitResult R (R^[I]) :=
  sorry

/-- Fixed-step solve storing every grid node `tₙ = t0 + n h` in `ts` and `xs` (not the Rannacher
half-step points): the same steps as `solveImplicitFixedFinal`; no dense output. -/
def solveImplicitFixed {σ : Type} (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (steps : ℕ) (method : ImplicitMethod R) (oracle : StageSolver R I σ)
    (cfg : ImplicitConfig R := {}) (M : R^[I] → R^[I] := fun v => v) :
    ImplicitResult R (R^[I]) :=
  sorry

/-! ## Oracle adapters and consistent initialization -/

/-- The **dense** stage solver. `jac t x` is the Jacobian `∂f/∂x (t, x)` and `Mmat` the mass matrix
as data: the mass operator given to the solver must be `v ↦ Mmat v` (passing `M` both as operator
and as data is a review question; the dense adapter needs entries). State: the last Jacobian and
the factorization of the last `factor`. `jacobian st t x` stores `jac t x` and drops the
factorization. `factor st hγ` assembles `W = Mmat - hγ J` and factors it once by
`LinearAlgebra.LU.factor`: `converged` with the factorization stored, or `breakdown` when
`LU.factor` returns `none`, a zero pivot (exactly singular `W` at `ℝ`, an exact `0` at `Float`;
GAP(N18): the test should be `|pivot| ≤ machinePrec · ‖W‖`). `solve st r tol dst` is
`LinearAlgebra.LU.solve` on the stored factorization, status `converged`; `tol` is ignored (the
solve is direct); without a factorization it returns `dst` unchanged with `breakdown`. The
factorization is reused by every stage and Newton iteration until the next `jacobian` or
`factor`. -/
def StageSolver.dense (jac : R → R^[I] → R^[I, I]) (Mmat : R^[I, I]) :
    StageSolver R I (R^[I, I] × Option (LinearAlgebra.LU R I)) :=
  sorry

/-- The **Krylov** (matrix-free) stage solver, in place. `jvp t x v dst` writes `J(t, x) v` into
`dst`, `M v dst` writes `M v`, and the right preconditioner `prec t x hγ r z` writes `P r ≈ W⁻¹ r`
into `z` (default: none). State: the frozen point `(t, x)` (a copy of `x`) and the last `hγ`;
`jacobian st t x` records the point, `factor st hγ` records `hγ` and returns `converged` (nothing
is factored; a preconditioner that factors would do so here). `solve st r tol dst` is
`LinearAlgebra.gmresInPlace` with right preconditioning for `W δ = r`, `W v = M v - hγ J(t, x) v`
(one scratch vector), zero initial guess, `restart` and `maxIter` (`0` is `gmres`'s default
`10 n`), and **tolerance mapping** `rtol := tol`, `atol := 0`: GMRES stops at
`‖r - W δ‖ ≤ tol ‖r‖`, exactly the contract of `StageSolver.solve`. The forcing is therefore the
solver's `tol ≤ cfg.linearRtol`, fixed in this skeleton; an Eisenstat–Walker choice per Newton
iteration would be a smaller `tol` passed by the solver (a review question). GMRES's status
(`converged`, `maxIter`, `breakdown`) is returned as is. -/
def StageSolver.krylov (jvp : R → R^[I] → R^[I] → R^[I] → R^[I])
    (M : R^[I] → R^[I] → R^[I])
    (prec : R → R^[I] → R → R^[I] → R^[I] → R^[I] := fun _ _ _ r _ => r)
    (restart : ℕ := 20) (maxIter : ℕ := 0) : StageSolver R I (R × R^[I] × R) :=
  sorry

/-- A consistent initial value for the semi-explicit index-1 DAE `M x' = f t x` (`M` singular,
the rows `a` with `cfg.algebraic a` the algebraic equations `(f t0 x)ₐ = 0`, the other components
the differential ones): the differential components of `x0` are kept and the algebraic ones are
corrected so that `(f t0 x)ₐ = 0`. With `x0 ⊕ z` the vector with the differential components of
`x0` and the algebraic ones of `z`, it solves `G z = 0`, `Gᵢ z = zᵢ - x0ᵢ` (differential `i`) and
`Gₐ z = (f t0 (x0 ⊕ z))ₐ`, from `z = x0` by `Roots.newtonKrylov` with `nk` and its finite-difference
Jacobian-vector product (`jvp = none`, no extra oracle; `nk.ftol` defaults to `1e-10` here, tighter
than the solver's default), and returns `(x, res)`: `res` the Newton–Krylov result and
`x = x0 ⊕ res.x`, so the algebraic residual of `res` is that of `x`. Index 1 means that
`∂fₐ/∂xₐ` is invertible, so `J(x0)` is invertible and Newton–Krylov converges locally; if `res`
is not `converged` the caller decides (`x` is the last iterate). No algebraic components
(`cfg.algebraic` constantly `false`) gives `x0`, with `res.iterations = 0`. -/
def consistentInit (f : R → R^[I] → R^[I]) (t0 : R) (x0 : R^[I]) (cfg : ImplicitConfig R := {})
    (nk : Roots.NewtonKrylov.Config R := { ftol := 1e-10 }) :
    R^[I] × Roots.NewtonKrylov.Result R (R^[I]) :=
  sorry

end SciLeanReborn.ODE
