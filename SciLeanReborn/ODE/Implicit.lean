module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Types
public import SciLeanReborn.ODE.Internal.Impl.ImplicitTableau

/-!
# ODE: implicit methods

Problems `M x' = f t x`, `x t0 = x0`, with a constant linear mass operator `M : R^[I] → R^[I]`
(identity for ordinary ODEs, singular for semi-explicit DAEs), solved by the implicit methods
`ImplicitMethod` with a stage-solver oracle `StageSolver` (types in `SciLeanReborn.ODE.Types`).

* `ImplicitMethod.order`, `stages`, `tableau?`, `hasEmbedded`, `usesRannacher`, `isBDF`: the
  method data; the coefficients are in `ODE/Internal/Impl/ImplicitTableau.lean`.
* `stepImplicit`: one step (the BDF1 step for `bdf`), with simplified Newton for the stages.

The bodies delegate to `ODE/Internal/Impl` (`sorry` in this skeleton).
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
def stepImplicit {σ : Type} (M : R^[I] → R^[I]) (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I])
    (method : ImplicitMethod R) (oracle : StageSolver R I σ) (cfg : ImplicitConfig R := {})
    (eta : R := 1) : ImplicitFinalResult R (R^[I]) × R :=
  sorry

end SciLeanReborn.ODE
