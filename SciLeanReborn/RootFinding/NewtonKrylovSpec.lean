module

public import SciLeanReborn.RootFinding.NewtonKrylov
public import SciLeanReborn.RootFinding.Internal.Theory.NewtonKrylov
public import SciLeanReborn.RootFinding.Internal.Spec.NewtonKrylov
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm

/-!
# RootFinding: Newton–Krylov, specification

What `newtonKrylov` and `newtonKrylovInPlace` compute and guarantee, for the algorithm fixed in
the docstring of `newtonKrylovInPlace`. Besides the definitional equality of the in-place and the
pure variant (`newtonKrylovInPlace_eq`, at any scalar), all statements are at `ℝ` and a general
state type `X`, mostly with the exact Jacobian-vector product `fderiv ℝ F x v` and no
preconditioner, and each delegates to `RootFinding/Internal/Spec/NewtonKrylov.lean`.

The statements about the result (`newtonKrylov_fx`, `_residualNorm`, `_converged`, `_residual_le`)
are in the level `NumLeanOps` of `SciLeanReborn/Basic.lean`: the library's mixins `[AddGroupOps X]
[SMul ℝ X] [Axpy ℝ X]`, with `[Inner ℝ X] [RNorm X ℝ] [CopyInto X]` that `newtonKrylov` needs, and
are in `RNorm.rnorm`. The statements with derivatives and GMRES (`newtonKrylov_first_step`,
`_local_convergence`) are in the level `Krylov` (the Krylov recipe of
`LinearAlgebra/IterativeSpec.lean`): `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
[AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` and `[CopyInto X] [LawfulCopyInto X]`, with the
norms `norm₂ ℝ x = √⟪x, x⟫` (never `‖·‖`, the Mathlib norm of a product is the max norm) and an
explicit `[RNorm X ℝ]` (the library's L2 norm, which the algorithm's tests read) together with
`[LawfulRNormInner ℝ X]`, the agreement `rnorm v = norm₂ ℝ v` (the assumption of `newtonKrylov` on
`X`). `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` are instances; at `ℝ^[I]` `rnorm = norm₂ = ‖·‖`
(`rnorm_eq_norm_tensor`, `norm₂_eq_norm`) and `Module.finrank ℝ (ℝ^[I]) = nI`
(`finrank_tensor_real`). `newtonKrylovInPlace_eq`, at any scalar, is in the section
`NumLeanOpsInPlace`.

In Phase 1 of the stiff ODE plan their proofs are `sorry` (except `newtonKrylovInPlace_eq`); they are proved in Phase 2, and the local convergence
(`Proof: hard`) from `Theory.Roots.inexactNewton_local_convergence`, the local convergence theorem
of Dembo, Eisenstat and Steihaug for inexact Newton sequences (`IsInexactNewtonSeq`).
-/

@[expose] public section

namespace SciLeanReborn.Roots

open NumLean SciLeanReborn.Theory.Roots

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

section NumLeanOpsInPlace

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]

/-- An in-place `F`, Jacobian-vector product and preconditioner that ignore their buffers and
compute `Fp x`, `jvpp x v` and `Mp r` give `newtonKrylov Fp x0 jvpp cfg Mp`.
Proof: routine (`funext`, then `rfl`). -/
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

/-! ### The result at `ℝ`, for a general state `X` -/

section NumLeanOps

variable {X : Type} [AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inner ℝ X] [RNorm X ℝ] [CopyInto X]

/-- The result carries `F x` at the returned point, for every Jacobian-vector product,
preconditioner and configuration.
Proof: routine. -/
theorem newtonKrylov_fx (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) :
    (newtonKrylov F x0 jvp cfg M).fx = F (newtonKrylov F x0 jvp cfg M).x :=
  Spec.Roots.fx_eq F x0 jvp cfg M

/-- The result carries the residual norm `rnorm (F x)` at the returned point.
Proof: routine. -/
theorem newtonKrylov_residualNorm (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) :
    (newtonKrylov F x0 jvp cfg M).residualNorm = RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) :=
  Spec.Roots.residualNorm_eq F x0 jvp cfg M

/-- A converged result (with the step test off, `xtol = 0`) is within the residual threshold of
`cfg`: `rnorm (F x) ≤ max ftol (rtol * rnorm (F x₀))`.
Proof: routine. -/
theorem newtonKrylov_converged (F : X → X) (x0 : X) (jvp : Option (X → X → X))
    (cfg : NewtonKrylov.Config ℝ) (M : X → X) (hx : cfg.xtol = 0)
    (h : (newtonKrylov F x0 jvp cfg M).status = .converged) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤
      max cfg.ftol (cfg.rtol * RNorm.rnorm (F x0)) :=
  Spec.Roots.converged_residual F x0 jvp cfg M hx h

/-- The residual is monotone, from the line search: `rnorm (F x) ≤ rnorm (F x₀)` for the returned
point, if `rnorm` is nonnegative (`hnn`), the constant `c = decrease` is nonnegative and the
forcing terms are at most `1` (`eta0 ≤ 1`, `etaMax ≤ 1`).
Proof: routine (induction over the iterations; sufficient decrease). -/
theorem newtonKrylov_residual_le (hnn : ∀ v : X, 0 ≤ RNorm.rnorm v) (F : X → X) (x0 : X)
    (jvp : Option (X → X → X)) (cfg : NewtonKrylov.Config ℝ) (M : X → X) (h1 : cfg.eta0 ≤ 1)
    (h2 : cfg.etaMax ≤ 1) (h3 : 0 ≤ cfg.decrease) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤ RNorm.rnorm (F x0) :=
  Spec.Roots.residual_le hnn F x0 jvp cfg M h1 h2 h3

end NumLeanOps

/-! ### The inner solves and the local convergence, for a general state `X`

The Krylov recipe: see the module docstring. `[LawfulRNormInner ℝ X]` says that the library's
`rnorm` of `X` is the `norm₂` of the inner solves. -/

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] [CopyInto X] [LawfulCopyInto X]

/-- With the exact Jacobian-vector product `fderiv ℝ F x v` and no preconditioner, the first
iterate is a damped inexact Newton step: if one Newton iteration was taken (`maxIter = 1`,
`iterations = 1`) and the first inner GMRES solve `res` converged (zero initial guess, right-hand
side `-F x₀`, `rtol = eta0`, `atol = 0`, the limits `innerMaxIter` and `restart` of `cfg`), then the
iterate is `x₀ + λ s` with `λ ∈ (0, 1]` and `s = res.x`, and `x₀ + s` is an inexact Newton step
with forcing term `eta0`: `‖F x₀ + F'(x₀) s‖₂ ≤ eta0 ‖F x₀‖₂` (`‖·‖₂ = norm₂ ℝ`).
Proof: routine (the inner solve is this `gmres` call, and its stopping test is the condition). -/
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

/-- Local convergence of Newton–Krylov to a regular root, from the inexact Newton theory: let `X`
be finite dimensional and `F` be `C¹` with a root `xs` at which `fderiv ℝ F xs` is invertible
(`A`); let the tolerances be zero (only `maxIter` stops the run), the forcing terms in
`[0, etaMax]` with `etaMax < 1`, `decrease < 1`, `gamma ≥ 0`, and the inner solves exact up to the
forcing term (`restart = 0` and `innerMaxIter` at least the dimension `finrank ℝ X`, the limit
being taken as given). Then there is `ε > 0` such that for `norm₂ ℝ (x₀ - xs) < ε` the iterate of
the run with `N` iterations tends to `xs` as `N → ∞`.
Proof: hard (`Theory.Roots.inexactNewton_local_convergence`: near the root the line search
accepts `λ = 1`, so the iterates are an inexact Newton sequence; on a finite dimensional `X` the
norms `norm₂` and `‖·‖` are equivalent). -/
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

end SciLeanReborn.Roots
