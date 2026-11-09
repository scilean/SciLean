module

public import SciLean.RootFinding.NewtonKrylov
public import SciLean.RootFinding.Internal.Theory.NewtonKrylov
public import SciLean.RootFinding.Internal.Spec.NewtonKrylov
public import SciLean.LinearAlgebra.Internal.Spec.Norm

/-!
# Root finding: Newton–Krylov guarantees

What `SciLean.Roots.newtonKrylov` and `SciLean.Roots.newtonKrylovInPlace` will guarantee. The
solver is not implemented yet, so only `newtonKrylovInPlace_eq` is proved; the rest are stated and
not proved yet. Its proof does not use the missing body, but `#print axioms` still lists `sorryAx`
for it, through that body.

* **What a result means:** `newtonKrylov_fx`, `newtonKrylov_residualNorm`, `newtonKrylov_converged`.
* **Progress:** `newtonKrylov_residual_le`.
* **The steps taken:** `newtonKrylov_first_step`.
* **Convergence:** `newtonKrylov_local_convergence`.

## How to read the statements

Except for `newtonKrylovInPlace_eq`, which holds at any scalar, all statements are at `R := ℝ` and a
general point type `X`, whose instance arguments follow the levels `NumLeanOps` and `Krylov` of
`SciLean.Basic`. The statements about the result measure in `rnorm`. Those with derivatives and
inner solves measure in `norm₂ ℝ x = √⟪x, x⟫`, because Mathlib's norm $‖·‖$ on a product is the max
norm, and they take `LawfulRNormInner ℝ X`, the agreement of `rnorm` with `norm₂`. All these hold at
`ℝ^[I]`, products and `ℝ^[I, J]`.
-/

@[expose] public section

namespace SciLean.Roots

open NumLean SciLean.Theory.Roots

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

section NumLeanOpsInPlace

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]

/-- `SciLean.Roots.newtonKrylovInPlace` gives the same result as `SciLean.Roots.newtonKrylov`, when
its function,
Jacobian-vector product and preconditioner ignore their buffers and compute `Fp`, `jvpp` and
`Mp`. -/
theorem newtonKrylovInPlace_eq (F : X → X → X) (Fp : X → X)
    (hF : ∀ x y, F x y = Fp x) (jvp : Option (X → X → X → X))
    (jvpp : Option (X → X → X))
    (hJ : jvp = jvpp.map fun J x v _ => J x v) (M : X → X → X)
    (Mp : X → X) (hM : ∀ r z, M r z = Mp r) (x0 : X)
    (cfg : NewtonKrylov.Config R) :
    newtonKrylovInPlace F x0 jvp cfg M = newtonKrylov Fp x0 jvpp cfg Mp := by
  obtain rfl : F = fun x _ => Fp x := funext fun x => funext (hF x)
  obtain rfl : M = fun r _ => Mp r := funext fun r => funext (hM r)
  subst hJ
  rfl

end NumLeanOpsInPlace

/-! ### The result -/

section NumLeanOps

variable {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inner ℝ X] [RNorm X ℝ] [CopyInto X]

/-- The reported `fx` is `F` at the returned point, whatever the options. Not proved yet. -/
theorem newtonKrylov_fx (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) :
    (newtonKrylov F x0 jvp cfg M).fx = F (newtonKrylov F x0 jvp cfg M).x :=
  Spec.Roots.fx_eq F x0 jvp cfg M

/-- The reported `residualNorm` is `rnorm` of `F` at the returned point, whatever the options. Not
proved yet. -/
theorem newtonKrylov_residualNorm (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) :
    (newtonKrylov F x0 jvp cfg M).residualNorm = RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) :=
  Spec.Roots.residualNorm_eq F x0 jvp cfg M

/-- If the solver reports `.converged` with the step test off (`cfg.xtol = 0`), the residual at the
returned point passes the residual test, `max cfg.ftol (cfg.rtol * rnorm (F x0))`. Not proved
yet. -/
theorem newtonKrylov_converged (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) (hx : cfg.xtol = 0)
    (h : (newtonKrylov F x0 jvp cfg M).status = .converged) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤
      max cfg.ftol (cfg.rtol * RNorm.rnorm (F x0)) :=
  Spec.Roots.converged_residual F x0 jvp cfg M hx h

/-- The residual at the returned point is no larger than at `x0`, whatever the status. It needs
`rnorm` nonnegative, `cfg.decrease` nonnegative, and `cfg.eta0` and `cfg.etaMax` at most `1`. Not
proved yet. -/
-- Proof: induction over the iterations; sufficient decrease.
theorem newtonKrylov_residual_le (hnn : ∀ v : X, 0 ≤ RNorm.rnorm v) (F : X → X) (x0 : X)
    (jvp : Option (X → X → X)) (cfg : NewtonKrylov.Config ℝ) (M : X → X) (h1 : cfg.eta0 ≤ 1)
    (h2 : cfg.etaMax ≤ 1) (h3 : 0 ≤ cfg.decrease) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤ RNorm.rnorm (F x0) :=
  Spec.Roots.residual_le hnn F x0 jvp cfg M h1 h2 h3

end NumLeanOps

/-! ### The inner solves and local convergence -/

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] [CopyInto X]

/-- The first step is a damped inexact Newton step, for the exact Jacobian-vector product
`fderiv ℝ F x v` and no preconditioner. If `cfg.maxIter = 1`, a step was taken, and the first inner
solve `res` converged, then the returned point is `x0 + lam • res.x` with `lam` in $(0, 1]$, and
`res.x` reduces the linear residual by the factor `cfg.eta0`, in `norm₂ ℝ`. Not proved yet. -/
-- Proof: the inner solve is this `gmres` call, and its stopping test is the condition.
theorem newtonKrylov_first_step (F : X → X) (x0 : X)
    (cfg : NewtonKrylov.Config ℝ) (hmax : cfg.maxIter = 1)
    (hit : 0 < (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).iterations)
    (res : LinearAlgebra.Result ℝ X)
    (hres : res = LinearAlgebra.gmres (K := ℝ) (fun v => fderiv ℝ F x0 v) (-F x0) 0
      { rtol := cfg.eta0, atol := 0, maxIter := cfg.innerMaxIter } (fun r => r) cfg.restart)
    (hconv : res.converged = true) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).x = x0 + lam • res.x ∧
      norm₂ ℝ (F x0 + fderiv ℝ F x0 res.x) ≤ cfg.eta0 * norm₂ ℝ (F x0) :=
  Spec.Roots.first_step_inexact F x0 cfg hmax hit res hres hconv

/-- Newton–Krylov converges to a regular root from any start close enough: as `N` grows, the point
returned with `cfg.maxIter = N` tends to `xs`. Not proved yet.

It needs a finite-dimensional `X`, a continuously differentiable `F`, a root `xs` with an invertible
derivative (`A`) and the exact Jacobian-vector product. The options must have:
* all stopping tolerances zero, so only the iteration limit stops the run;
* the accuracy factors in $[0, 1)$: `cfg.eta0` at most `cfg.etaMax`, and `cfg.etaMax` below `1`;
* `cfg.gamma` nonnegative, and `cfg.decrease` in $[0, 1)$;
* inner solves that reach their accuracy factor: `cfg.restart = 0` and `cfg.innerMaxIter` at least
  the dimension of `X`. -/
-- Proof: hard (`Theory.Roots.inexactNewton_local_convergence`, the local convergence theorem of
-- Dembo, Eisenstat and Steihaug for inexact Newton sequences: near the root the line search accepts
-- `λ = 1`, so the iterates are an inexact Newton sequence; on a finite dimensional `X` the norms
-- `norm₂` and `‖·‖` are equivalent).
theorem newtonKrylov_local_convergence [FiniteDimensional ℝ X]
    (F : X → X) (hF : ContDiff ℝ 1 F) (xs : X)
    (A : X ≃L[ℝ] X) (hA : (A : X →L[ℝ] X) = fderiv ℝ F xs) (h0 : F xs = 0)
    (cfg : NewtonKrylov.Config ℝ) (hf : cfg.ftol = 0) (hr : cfg.rtol = 0) (hx : cfg.xtol = 0)
    (he : 0 ≤ cfg.eta0 ∧ cfg.eta0 ≤ cfg.etaMax) (hm : 0 ≤ cfg.etaMax ∧ cfg.etaMax < 1)
    (hg : 0 ≤ cfg.gamma) (hc : 0 ≤ cfg.decrease ∧ cfg.decrease < 1)
    (hre : cfg.restart = 0) (hin : Module.finrank ℝ X ≤ cfg.innerMaxIter) :
    ∃ ε > 0, ∀ x0 : X, norm₂ ℝ (x0 - xs) < ε →
      Filter.Tendsto (fun N : ℕ =>
        (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) { cfg with maxIter := N }).x)
        Filter.atTop (nhds xs) :=
  Spec.Roots.local_convergence F hF xs A hA h0 cfg hf hr hx he hm hg hc hre hin

end Krylov

end SciLean.Roots
