module

public import SciLeanReborn.Basic
public import SciLeanReborn.RootFinding.Types
public import SciLeanReborn.LinearAlgebra.Iterative
public import SciLeanReborn.FiniteDifferences.Derivatives

/-!
# Root finding: Newton–Krylov

* `newtonKrylovInPlace`, `newtonKrylov`: matrix-free inexact Newton for a square system
  `F x = 0`, `F : X → X` on a general vector space `X` (`AddGroupOps`, `SMul R`, `Axpy`, `Inner R`,
  `RNorm`, `CopyInto`), with GMRES inner solves, the Eisenstat–Walker forcing term and a
  backtracking line search. The pure `newtonKrylov` is defined from the in-place one.

**Assumption on `X`.** GMRES measures with `√⟪v, v⟫` while the line search and the tests use `rnorm`:
the methods assume `rnorm v = √⟪v, v⟫` on `X`, i.e. `LawfulRNormInner ℝ X` (at `ℝ`; at `Float` the
analogue, up to rounding). They do at `R^[I]`, products and `Complex64^[I]` over `Float`. With a
different `RNorm` the stopping tests mix two norms (the inner solves stop in `√⟪v, v⟫`, the outer
tests in `rnorm`). The Spec takes `[LawfulRNormInner ℝ X]` as an instance argument.

The statements about these functions are in `SciLeanReborn.RootFinding.NewtonKrylovSpec`. The body
of `newtonKrylovInPlace` is `sorry` until the stiff ODE plan's Phase 2 (the Impl is missing and the
Spec unproved). The module imports `LinearAlgebra.Iterative`
(`gmresInPlace`) and, for the finite-difference Jacobian-vector product,
`FiniteDifferences.Derivatives` only (not the FinDiff umbrella, which would reach `ODE`).
-/

@[expose] public section

namespace SciLeanReborn.Roots

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

section NumLeanOps

-- A `def` includes a section instance variable only if its body uses it, and the body here is a
-- `sorry` skeleton: the instance binders stay inline so that the signature is the contract.
variable {X : Type}

/-- Newton–Krylov for `F x = 0`, in place, from `x0` (Brown–Saad inexact Newton with a
line search; Eisenstat–Walker, *Choosing the forcing terms in an inexact Newton method*, SIAM J.
Sci. Comput. 17 (1996) — the formulas below are from memory and unchecked against the paper).
`F x dst` returns `F x` written into the buffer `dst`, `jvp x v dst` returns `J(x) v` written
into `dst`, and the preconditioner `M r z` returns `M r` written into `z`, as for `gmresInPlace`;
the solver owns all buffers and allocates them once. `‖·‖` is `rnorm` of `X`, `ε` is
`machinePrec`, and `thr = max cfg.ftol (cfg.rtol * ‖F x0‖)`.

**Assumption on `X`.** The method assumes `rnorm v = √⟪v, v⟫` on `X`, i.e. `LawfulRNormInner ℝ X` (at
`ℝ`; at `Float` the analogue): GMRES stops in `√⟪v, v⟫`, the line search and the outer tests use
`rnorm`, and with a different `RNorm` they mix two norms.

**Iteration.** Start with `x₀`, `F₀ = F x₀`, `η₀ = cfg.eta0`. At the iterate `xₖ` with
`rₖ = ‖Fₖ‖`, `Fₖ = F xₖ`:
1. *Stopping.* `rₖ ≤ thr` gives `converged` (also for `k = 0`, with `0` iterations);
   `k = cfg.maxIter` gives `maxIter`.
2. *Inner solve.* `s` solves `J(xₖ) s = -Fₖ` by `LinearAlgebra.gmresInPlace` (with `K := R`) with
   the operator `v ↦ J(xₖ) v`, right-hand side `-Fₖ`, initial guess `0`, right preconditioner `M`,
   restart `cfg.restart`, `atol = 0`, `rtol = ηₖ` and `maxIter = cfg.innerMaxIter` (taken as
   given: Q4): it stops at `‖Fₖ + J(xₖ) s‖ ≤ ηₖ rₖ` (the inexact Newton condition) or at its
   limit. Its `iterations` go to `innerIterations` and its `matvecs` to `jvps`. The direction is
   used if `ρ = ‖Fₖ + J(xₖ) s‖ < rₖ` and `‖s‖ > ε (1 + ‖xₖ‖)` (also when GMRES stopped at its limit
   or with `breakdown`); otherwise the status is `innerSolveFailed` and the result is `xₖ`.
3. *Line search.* Backtracking on `‖F‖` along `s`: the trial step lengths are
   `λ_j = 2 ^ (-j)`, `j = 0, 1, …, cfg.maxBacktracks` (each reduction halves `λ`), with
   `x⁺ = xₖ + λ_j s` (`axpy`) and `F⁺ = F x⁺`. The first `j` with the sufficient-decrease test
   `‖F⁺‖ ≤ (1 - c λ_j (1 - ηₖ)) rₖ`, `c = cfg.decrease` (Eisenstat–Walker 1994), is accepted; a
   rejected trial point is a *backtrack*. A non-finite `‖F⁺‖` fails the test. If `j =
   cfg.maxBacktracks` is rejected the status is `lineSearchFailed` and the result is `xₖ`. Since
   `η < 1` the test at `λ = 1` is the usual `‖F⁺‖ < rₖ` with room for the inexactness of `s`.
4. *Update.* `xₖ₊₁ = x⁺`, `Fₖ₊₁ = F⁺`, `rₖ₊₁ = ‖F⁺‖`, `δ = λ_j ‖s‖`, one more iteration. Then
   the tests in this order: `rₖ₊₁ ≤ thr` → `converged`; `cfg.xtol > 0` and
   `δ ≤ cfg.xtol (1 + ‖xₖ₊₁‖)` → `converged`; `δ ≤ ε (1 + ‖xₖ₊₁‖)` → `stagnated`.
5. *Forcing term*, Eisenstat–Walker choice 2:
   `ηₖ₊₁ = γ (rₖ₊₁ / rₖ) ^ α`, with `γ = cfg.gamma = 0.9` and `α = cfg.alpha = 2`;
   the safeguard against a too fast drop: if `γ ηₖ ^ α > 1/10` then
   `ηₖ₊₁ = max ηₖ₊₁ (γ ηₖ ^ α)`; the oversolving safeguard `ηₖ₊₁ = max ηₖ₊₁ (thr / (2 rₖ₊₁))`;
   and the cap `ηₖ₊₁ = min ηₖ₊₁ cfg.etaMax` (`etaMax < 1`).
   (`rₖ₊₁ > thr ≥ 0`, so no division by zero.)

**Jacobian-vector product.** With `jvp = some J`, `J x v dst` is used as given. With `jvp = none`
the product is the directional difference `FinDiff.Derivatives.jvpInPlace` with `forward1`, the
automatic step `√ε (1 + ‖xₖ‖) / ‖v‖` (the `rnorm` of `X`) and the stored `Fₖ` as `fx`:
`J(xₖ) v ≈ (F (xₖ + h v) - Fₖ) / h`, one evaluation of `F` per product. These evaluations are not
in `evals`, they are the `jvps` (and `jvpInPlace` returns `0` for `v = 0` without evaluating `F`).

**Counts and result.** `Result.x` is the last accepted iterate, `fx = F x`, `residualNorm = ‖F x‖`,
`iterations` the accepted steps, `evals` the evaluations of `F` outside the JVP (`1` at `x0` and
one per trial point), `jvps`, `innerIterations` and `backtracks` as above. Every zero or
size test is relative to the working precision (`≤ ε · scale`, which is an exact zero test at
`ℝ`, where `ε = 0`), and the stopping tolerances are the user's. The solver never panics: all
failures are statuses.

**Buffers.** `x`, `Fₖ`, `s`, `x⁺` and `F⁺`, the three buffers of the finite-difference product
(shifted point, `F x`, output) and those of `gmresInPlace` (the basis of `restart + 1` vectors, the
Hessenberg matrix and the work vectors), allocated once, each filled by `CopyInto.copyInto`; memory
`O(restart · n)`. Cost per iteration: at most `innerMaxIter` JVPs and `maxBacktracks + 1`
evaluations of `F`, and `O(restart · n)` per GMRES step. -/
def newtonKrylovInPlace [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]
    (F : X → X → X) (x0 : X)
    (jvp : Option (X → X → X → X) := none) (cfg : NewtonKrylov.Config R := {})
    (M : X → X → X := fun r _ => r) : NewtonKrylov.Result R X :=
  sorry

/-- Newton–Krylov for a pure `F`, `jvp x v = J(x) v` and preconditioner `M`, defined from
`newtonKrylovInPlace` (which then ignores its buffers), so that their equality is definitional
(`newtonKrylovInPlace_eq`). The algorithm, the counts and the finite-difference product for
`jvp = none` are those of `newtonKrylovInPlace`, and so is the assumption on `X`:
`rnorm v = √⟪v, v⟫`, i.e. `LawfulRNormInner ℝ X` (at `Float` the analogue); with a different `RNorm`
the stopping tests mix two norms. -/
def newtonKrylov [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]
    (F : X → X) (x0 : X)
    (jvp : Option (X → X → X) := none) (cfg : NewtonKrylov.Config R := {})
    (M : X → X := fun r => r) : NewtonKrylov.Result R X :=
  newtonKrylovInPlace (fun x _ => F x) x0 (jvp.map fun J x v _ => J x v) cfg (fun r _ => M r)

end NumLeanOps

end SciLeanReborn.Roots
