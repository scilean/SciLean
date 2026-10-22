module

public import SciLeanReborn.RootFinding.NewtonKrylov
public import SciLeanReborn.RootFinding.Internal.Theory.NewtonKrylov
public import SciLeanReborn.RootFinding.Internal.Spec.NewtonKrylov

/-!
# RootFinding: Newton–Krylov, specification

What `newtonKrylov` and `newtonKrylovInPlace` compute and guarantee, for the algorithm fixed in
the docstring of `newtonKrylovInPlace`. Besides the definitional equality of the in-place and the
pure variant (`newtonKrylovInPlace_eq`, at any scalar), all statements are at `ℝ`, mostly with the
exact Jacobian-vector product `fderiv ℝ F x v` and no preconditioner, and each delegates to
`RootFinding/Internal/Spec/NewtonKrylov.lean`. In Phase 1 of the stiff ODE plan their proofs are
`sorry` (except `newtonKrylovInPlace_eq`); they are proved in Phase 2, and the local convergence
(`Proof: hard`) from `Theory.Roots.inexactNewton_local_convergence`, the local convergence theorem
of Dembo, Eisenstat and Steihaug for inexact Newton sequences (`IsInexactNewtonSeq`).
-/

@[expose] public section

namespace SciLeanReborn.Roots

open NumLean SciLeanReborn.Theory.Roots

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- An in-place `F`, Jacobian-vector product and preconditioner that ignore their buffers and
compute `Fp x`, `jvpp x v` and `Mp r` give `newtonKrylov Fp x0 jvpp cfg Mp`.
Proof: routine (`funext`, then `rfl`). -/
theorem newtonKrylovInPlace_eq {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]
    [RNorm X R] [CopyInto X] (F : X → X → X) (Fp : X → X)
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

/-! ### The result at `ℝ` -/

/-- The result carries `F x` at the returned point, for every Jacobian-vector product,
preconditioner and configuration.
Proof: routine. -/
theorem newtonKrylov_fx (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I])
    (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I])) (cfg : NewtonKrylov.Config ℝ)
    (M : ℝ^[I] → ℝ^[I]) :
    (newtonKrylov F x0 jvp cfg M).fx = F (newtonKrylov F x0 jvp cfg M).x :=
  Spec.Roots.fx_eq F x0 jvp cfg M

/-- The result carries the residual norm `‖F x‖` at the returned point.
Proof: routine. -/
theorem newtonKrylov_residualNorm (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I])
    (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I])) (cfg : NewtonKrylov.Config ℝ)
    (M : ℝ^[I] → ℝ^[I]) :
    (newtonKrylov F x0 jvp cfg M).residualNorm = ‖F (newtonKrylov F x0 jvp cfg M).x‖ :=
  Spec.Roots.residualNorm_eq F x0 jvp cfg M

/-- A converged result (with the step test off, `xtol = 0`) is within the residual threshold of
`cfg`: `‖F x‖ ≤ max ftol (rtol * ‖F x₀‖)`.
Proof: routine. -/
theorem newtonKrylov_converged (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I])
    (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I])) (cfg : NewtonKrylov.Config ℝ)
    (M : ℝ^[I] → ℝ^[I]) (hx : cfg.xtol = 0)
    (h : (newtonKrylov F x0 jvp cfg M).status = .converged) :
    ‖F (newtonKrylov F x0 jvp cfg M).x‖ ≤ max cfg.ftol (cfg.rtol * ‖F x0‖) :=
  Spec.Roots.converged_residual F x0 jvp cfg M hx h

/-- The residual is monotone, from the line search: `‖F x‖ ≤ ‖F x₀‖` for the returned point,
if the constant `c = decrease` is nonnegative and the forcing terms are at most `1`
(`eta0 ≤ 1`, `etaMax ≤ 1`).
Proof: routine (induction over the iterations; sufficient decrease). -/
theorem newtonKrylov_residual_le (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I])
    (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I])) (cfg : NewtonKrylov.Config ℝ)
    (M : ℝ^[I] → ℝ^[I]) (h1 : cfg.eta0 ≤ 1) (h2 : cfg.etaMax ≤ 1) (h3 : 0 ≤ cfg.decrease) :
    ‖F (newtonKrylov F x0 jvp cfg M).x‖ ≤ ‖F x0‖ :=
  Spec.Roots.residual_le F x0 jvp cfg M h1 h2 h3

/-- With the exact Jacobian-vector product `fderiv ℝ F x v` and no preconditioner, the first
iterate is a damped inexact Newton step: if one Newton iteration was taken (`maxIter = 1`,
`iterations = 1`) and the first inner GMRES solve `res` converged (zero initial guess, right-hand
side `-F x₀`, `rtol = eta0`, `atol = 0`, the limits `innerMaxIter` and `restart` of `cfg`), then the
iterate is `x₀ + λ s` with `λ ∈ (0, 1]` and `s = res.x`, and `x₀ + s` is an inexact Newton step
with forcing term `eta0`, `‖F x₀ + F'(x₀) s‖ ≤ eta0 ‖F x₀‖`.
Proof: routine (the inner solve is this `gmres` call, and its stopping test is the condition). -/
theorem newtonKrylov_first_step (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) (cfg : NewtonKrylov.Config ℝ)
    (hmax : cfg.maxIter = 1)
    (hit : 0 < (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).iterations)
    (res : LinearAlgebra.Result ℝ (ℝ^[I]))
    (hres : res = LinearAlgebra.gmres (K := ℝ) (fun v => fderiv ℝ F x0 v) (-F x0) 0
      { rtol := cfg.eta0, atol := 0, maxIter := cfg.innerMaxIter } (fun r => r) cfg.restart)
    (hconv : res.converged = true) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).x = x0 + lam • res.x ∧
      IsInexactNewtonStep F (fun x => fderiv ℝ F x) cfg.eta0 x0 (x0 + res.x) :=
  Spec.Roots.first_step_inexact F x0 cfg hmax hit res hres hconv

/-- Local convergence of Newton–Krylov to a regular root, from the inexact Newton theory: let `F`
be `C¹` with a root `xs` at which `fderiv ℝ F xs` is invertible; let the tolerances be zero (only
`maxIter` stops the run), the forcing terms in `[0, etaMax]` with `etaMax < 1`, `decrease < 1`,
`gamma ≥ 0`, and the inner solves exact up to the forcing term (`restart = 0` and
`innerMaxIter` at least the dimension `n`, the limit being taken as given). Then there is `ε > 0`
such that for `‖x₀ - xs‖ < ε` the iterate of the run with `N` iterations tends to `xs` as `N → ∞`.
Proof: hard (`Theory.Roots.inexactNewton_local_convergence`: near the root the line search
accepts `λ = 1`, so the iterates are an inexact Newton sequence). -/
theorem newtonKrylov_local_convergence (F : ℝ^[I] → ℝ^[I]) (hF : ContDiff ℝ 1 F) (xs : ℝ^[I])
    (A : ℝ^[I] ≃L[ℝ] ℝ^[I]) (hA : (A : ℝ^[I] →L[ℝ] ℝ^[I]) = fderiv ℝ F xs) (h0 : F xs = 0)
    (cfg : NewtonKrylov.Config ℝ) (hf : cfg.ftol = 0) (hr : cfg.rtol = 0) (hx : cfg.xtol = 0)
    (he : 0 ≤ cfg.eta0 ∧ cfg.eta0 ≤ cfg.etaMax) (hm : 0 ≤ cfg.etaMax ∧ cfg.etaMax < 1)
    (hg : 0 ≤ cfg.gamma) (hc : 0 ≤ cfg.decrease ∧ cfg.decrease < 1)
    (hre : cfg.restart = 0) (hin : nI ≤ cfg.innerMaxIter) :
    ∃ ε > 0, ∀ x0 : ℝ^[I], ‖x0 - xs‖ < ε →
      Filter.Tendsto (fun N : ℕ =>
        (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) { cfg with maxIter := N }).x)
        Filter.atTop (nhds xs) :=
  Spec.Roots.local_convergence F hF xs A hA h0 cfg hf hr hx he hm hg hc hre hin

end SciLeanReborn.Roots
