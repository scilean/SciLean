module

public import SciLeanReborn.RootFinding.NewtonKrylov
public import SciLeanReborn.RootFinding.Internal.Theory.NewtonKrylov
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Spec: Newton–Krylov at `ℝ`, for a general state `X`

What `Roots.newtonKrylov` computes at `ℝ` with the exact Jacobian-vector product
`J x v = fderiv ℝ F x v` and no preconditioner, in terms of the algorithm that the docstring of
`newtonKrylovInPlace` fixes. Phase 1 of the stiff ODE plan states these theorems; their proofs
are `sorry` (the algorithm's body is) and are the work of Phase 2 (the last one, the local
convergence, is `Proof: hard` and uses `Theory.Roots.inexactNewton_local_convergence`).

The statements about the result use the mixins `[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inner ℝ X]
[RNorm X ℝ] [CopyInto X]` and `RNorm.rnorm`; those with derivatives and GMRES the Krylov recipe
(`[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X]`, `[CopyInto X] [LawfulCopyInto X]`, the norm `norm₂ ℝ`) and the agreement
hypothesis `hnorm : ∀ v, RNorm.rnorm v = norm₂ ℝ v`.

* `fx_eq`, `residualNorm_eq`: the result carries `F x` and `rnorm (F x)` at the returned point.
* `converged_residual`: `converged` with `xtol = 0` means the residual threshold passed.
* `residual_le`: the line search never increases the residual.
* `first_step_inexact`: the first iterate is `x₀ + λ s`, `λ ∈ (0, 1]`, with `s` the inner GMRES
  solution, which satisfies the inexact Newton condition with forcing term `η₀`.
* `local_convergence`: near a regular root the iterates converge to it.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Roots

open NumLean SciLeanReborn.Roots SciLeanReborn.Theory.Roots

section Result

variable {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inner ℝ X] [RNorm X ℝ] [CopyInto X]

/-- The result carries `F x` at the returned point.
Proof: routine (the accepted trial point's value is stored with it). -/
theorem fx_eq (F : X → X) (x0 : X) (jvp : Option (X → X → X)) (cfg : NewtonKrylov.Config ℝ)
    (M : X → X) : (newtonKrylov F x0 jvp cfg M).fx = F (newtonKrylov F x0 jvp cfg M).x := by
  sorry

/-- The result carries the residual norm `rnorm (F x)` at the returned point.
Proof: routine (`fx_eq`). -/
theorem residualNorm_eq (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) :
    (newtonKrylov F x0 jvp cfg M).residualNorm = RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) := by
  sorry

/-- A converged result passes the residual test (with the step test off).
Proof: routine (the only exits with status `converged` and `xtol = 0` are the residual tests). -/
theorem converged_residual (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) (hx : cfg.xtol = 0)
    (h : (newtonKrylov F x0 jvp cfg M).status = .converged) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤
      max cfg.ftol (cfg.rtol * RNorm.rnorm (F x0)) := by
  sorry

/-- The residual never increases: every accepted step passes the sufficient-decrease test
`rnorm (F x⁺) ≤ (1 - c λ (1 - ηₖ)) rnorm (F x) ≤ rnorm (F x)` (`rnorm ≥ 0`, `c ≥ 0`, `ηₖ ≤ 1`,
which every forcing term is, being `η₀` or capped by `etaMax`), and a failed iteration returns
the previous iterate.
Proof: routine (induction over the iterations). -/
theorem residual_le (hnn : ∀ v : X, 0 ≤ RNorm.rnorm v) (F : X → X) (x0 : X)
    (jvp : Option (X → X → X)) (cfg : NewtonKrylov.Config ℝ) (M : X → X)
    (h1 : cfg.eta0 ≤ 1) (h2 : cfg.etaMax ≤ 1) (h3 : 0 ≤ cfg.decrease) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤ RNorm.rnorm (F x0) := by
  sorry

end Result

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [CopyInto X] [LawfulCopyInto X]

/-- The first iterate is a damped inexact Newton step: if one Newton iteration was taken
(`maxIter = 1`, `iterations = 1`), the exact Jacobian is applied, and the first inner GMRES solve
(`res`: zero guess, right-hand side `-F x₀`, `rtol = η₀`, `atol = 0`, the configured limits)
converged, then the iterate is `x₀ + λ s` with `λ ∈ (0, 1]` and `s = res.x`, and `x₀ + s` is an
inexact Newton step with forcing term `η₀`.
Proof: routine (the inner solve is exactly this `gmres` call; its stopping test is
`‖-F x₀ - J s‖₂ ≤ η₀ ‖F x₀‖₂`, with `norm₂`, the norm of the test, `rnorm` by `hnorm`; the line
search takes a step length `λ_j = 2 ^ (-j)`). -/
theorem first_step_inexact (hnorm : ∀ v : X, RNorm.rnorm v = norm₂ ℝ v) (F : X → X) (x0 : X)
    (cfg : NewtonKrylov.Config ℝ) (hmax : cfg.maxIter = 1)
    (hit : 0 < (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).iterations)
    (res : LinearAlgebra.Result ℝ X)
    (hres : res = LinearAlgebra.gmres (K := ℝ) (fun v => fderiv ℝ F x0 v) (-F x0) 0
      { rtol := cfg.eta0, atol := 0, maxIter := cfg.innerMaxIter } (fun r => r) cfg.restart)
    (hconv : res.converged = true) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).x = x0 + lam • res.x ∧
      norm₂ ℝ (F x0 + fderiv ℝ F x0 res.x) ≤ cfg.eta0 * norm₂ ℝ (F x0) := by
  sorry

/-- Local convergence of Newton–Krylov to a regular root: let `X` be finite dimensional, `F` be
`C¹` with a root `xs` where `fderiv ℝ F xs` is invertible, and let the tolerances be zero (so that
only `maxIter` stops the run), the forcing terms stay in `[0, etaMax]` with `etaMax < 1`, `c < 1`,
and the inner solves are exact up to the forcing term (no restart and at least `finrank ℝ X`
inner iterations, the limit being taken as given).
Then there is `ε > 0` such that for `norm₂ ℝ (x₀ - xs) < ε` the iterate after `N` Newton
iterations tends to `xs` as `N → ∞`.
Proof: hard (near the root the sufficient-decrease test at `λ = 1` holds, because
`‖F (x + s)‖ ≤ (ηₖ + o(1)) ‖F x‖ < (1 - c (1 - ηₖ)) ‖F x‖`, so the iterates are the inexact Newton
sequence of `Theory.Roots.inexactNewton_local_convergence` (the Mathlib norm of the finite
dimensional `X` and `norm₂` are equivalent, a ball of one contains a ball of the other), whose
linear convergence gives the limit; GMRES without restart solves a nonsingular system exactly in
`finrank` steps). -/
theorem local_convergence [FiniteDimensional ℝ X] (hnorm : ∀ v : X, RNorm.rnorm v = norm₂ ℝ v)
    (F : X → X) (hF : ContDiff ℝ 1 F) (xs : X) (A : X ≃L[ℝ] X)
    (hA : (A : X →L[ℝ] X) = fderiv ℝ F xs) (h0 : F xs = 0)
    (cfg : NewtonKrylov.Config ℝ) (hf : cfg.ftol = 0) (hr : cfg.rtol = 0) (hx : cfg.xtol = 0)
    (he : 0 ≤ cfg.eta0 ∧ cfg.eta0 ≤ cfg.etaMax) (hm : 0 ≤ cfg.etaMax ∧ cfg.etaMax < 1)
    (hg : 0 ≤ cfg.gamma) (hc : 0 ≤ cfg.decrease ∧ cfg.decrease < 1)
    (hre : cfg.restart = 0) (hin : Module.finrank ℝ X ≤ cfg.innerMaxIter) :
    ∃ ε > 0, ∀ x0 : X, norm₂ ℝ (x0 - xs) < ε →
      Filter.Tendsto (fun N : ℕ =>
        (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) { cfg with maxIter := N }).x)
        Filter.atTop (nhds xs) := by
  sorry

end Krylov

end SciLeanReborn.Spec.Roots
