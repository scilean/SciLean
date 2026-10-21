import SciLeanReborn
import SciLeanReborn.Examples

/-!
# Generalization review skeleton

The generalized public API of SciLeanReborn under review (generalization plan, Phase 1; owner's
decision (b), 2026-10-21): one section per area, with `sorry` bodies. The library keeps its working,
proved `R^[I]` entry points. Phases 2–6 replace each library entry point in place with the reviewed
signature (no twins) and delete its section from this module.

## Binder conventions

From NumLean's `Interfaces/Algebra/README.md` ("Vector spaces"); one mixin per operation used, no
bundle:
* ODE: `{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X]`, plus `[CopyInto X]`
  (a local proposal) for the in-place solvers; the error norm is an `ErrorNorm R X` argument;
* Krylov: `{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`.

## The three classes of entry points

1. General `X`: only the mixins above (Quadrature values, ODE states, Krylov vectors).
2. `X` with `HasFlatRepr X Ks n`: needs flat storage (`Y^[n]` tables of interpolation and
   `solveTridiagonal`, the component-wise WRMS error norm, finite-difference Jacobians).
3. Stays `R^[I]`: genuinely coordinate-based (dense matrices, root finding in `R^[n]`, …).

## Sections, as built

The area sections end with `Calls`: `example`s at `Float^[n]` (the call shapes of the tests and of
`Examples`), `Float^[I] × Float^[J]`, `Float^[I, J]`, `Complex64^[I]` over `Float` and `ℝ^[I]`.
The section comments record the findings; `ai/notes/scilean_reborn_generalization_plan.md`,
`## Questions for review`, collects them. The `sorry` bodies (26) are listed there.
* `Instances`: `inferInstance` checks of the mixins and of the flat representations, with the
  missing ones commented out. No `sorry`.
* `Values`: `Quad.Rule.apply`, `Quad.integrate`, `Interp.interp1D` and `solveTridiagonal` at
  general values (generalized in the library by phase-1/s1; Phase 3 does their Spec and tests).
  No `sorry`.
* `LinearAlgebra` (Phase 2): `KrylovConfig`, `cg`, `gmres` and their in-place forms,
  `Arnoldi K X k`, `Lanczos R X k`, the basis accessors and the Ritz values. 5 `sorry` bodies.
* `ODE` (Phase 4): `CopyInto`, `ErrorNorm` (`wrms`, `normwise`, `Default`), `step`, `stepError`,
  `errorNorm`, `solve`, `solveFixed`, `Result.eval`, `solveUntil` and the final-state solvers.
  9 `sorry` bodies.
* `ODE.Implicit` (Phase 5): `StageSolver R X σ`, `stepImplicit`, `stepBDF2`, the implicit solvers
  and the adapters `StageSolver.dense` and `StageSolver.krylov`. 8 `sorry` bodies.
* `RootFinding` (Phase 5): `newtonKrylov(InPlace)`. 1 `sorry` body.
* `FinDiff` (Phase 5): `Derivatives.jvp(InPlace)`. 2 `sorry` bodies.
* `Optim` (Phase 6): `minimize` on `X`, the split of `Method` and `minimizeBFGS`. 1 `sorry` body.
-/

namespace SciLeanReborn.Skeleton

open NumLean

noncomputable section Instances

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! ### `Float^[I]`, `Float^[I] × Float^[J]`, `Float^[I, J]` -/

example : AddGroupOps (Float^[I]) := inferInstance
example : SMul Float (Float^[I]) := inferInstance
example : Axpy Float (Float^[I]) := inferInstance
example : Inner Float (Float^[I]) := inferInstance
example : RNorm (Float^[I]) Float := inferInstance

example : AddGroupOps (Float^[I] × Float^[J]) := inferInstance
example : SMul Float (Float^[I] × Float^[J]) := inferInstance
example : Axpy Float (Float^[I] × Float^[J]) := inferInstance
example : Inner Float (Float^[I] × Float^[J]) := inferInstance
example : RNorm (Float^[I] × Float^[J]) Float := inferInstance

example : AddGroupOps (Float^[I, J]) := inferInstance
example : SMul Float (Float^[I, J]) := inferInstance
example : Axpy Float (Float^[I, J]) := inferInstance
example : Inner Float (Float^[I, J]) := inferInstance
example : RNorm (Float^[I, J]) Float := inferInstance

/-! ### `Complex64^[I]` over `Float` and over `Complex64` -/

example : AddGroupOps (Complex64^[I]) := inferInstance
example : SMul Float (Complex64^[I]) := inferInstance
example : Axpy Float (Complex64^[I]) := inferInstance
example : Inner Float (Complex64^[I]) := inferInstance
example : RNorm (Complex64^[I]) Float := inferInstance

example : RCOps Float Complex64 := inferInstance
example : SMul Complex64 (Complex64^[I]) := inferInstance
example : Axpy Complex64 (Complex64^[I]) := inferInstance
example : Inner Complex64 (Complex64^[I]) := inferInstance

/-! ### At `ℝ` -/

example : AddGroupOps (ℝ^[I]) := inferInstance
example : SMul ℝ (ℝ^[I]) := inferInstance
example : Axpy ℝ (ℝ^[I]) := inferInstance
example : Inner ℝ (ℝ^[I]) := inferInstance
example : RNorm (ℝ^[I]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I] × ℝ^[J]) := inferInstance
example : SMul ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Axpy ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Inner ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : RNorm (ℝ^[I] × ℝ^[J]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I, J]) := inferInstance
example : SMul ℝ (ℝ^[I, J]) := inferInstance
example : Axpy ℝ (ℝ^[I, J]) := inferInstance
example : Inner ℝ (ℝ^[I, J]) := inferInstance
example : RNorm (ℝ^[I, J]) ℝ := inferInstance

example : AddGroupOps (ℂ^[I]) := inferInstance
example : SMul ℝ (ℂ^[I]) := inferInstance
example : RNorm (ℂ^[I]) ℝ := inferInstance
example : Inner ℂ (ℂ^[I]) := inferInstance
-- NumLean deliberately has no `Inner ℝ (ℂ^[I])` (the real part of the Hermitian inner product is
-- not a `Inner` mixin of the complex tensor), and no `Axpy ℝ (ℂ^[I])`: both fail to synthesize
-- as of NumLean 2be7e9c. Real-scalar algorithms on complex vectors go through `Complex64^[I]` over
-- `Float` (where `Axpy Float` and `Inner Float` exist) or through `Inner ℂ`.

/-! ### Flat representations

`HasFlatRepr` resolves at every type below except the complex tensors. `HasDefaultFlatRepr`
(needed for `Y^[n]` storage of the values) is missing, as of NumLean 2be7e9c, at
* `Float^[I] × Float^[J]` over `Buffer Float` and `ℝ^[I] × ℝ^[J]` over `Array ℝ` (no product
  instance; the `HasFlatRepr` of the product exists),
* `Complex64^[I]`, `Complex64` over `Buffer Float`, `ℂ^[I]` over `Array ℝ` (no `HasFlatRepr` either).
Consequence: tables `Y^[n]` (interpolation, `solveTridiagonal`) exist for `Y := Float`,
`Float^[J]`, `Float^[I, J]` and the real analogues only. -/

example : ∃ n, Nonempty (HasFlatRepr (Float^[I]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I] × Float^[J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I, J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I, J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩

example : HasDefaultFlatRepr (Float^[I]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (Float^[I, J]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I]) (Array ℝ) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I, J]) (Array ℝ) := inferInstance

-- Missing (the checks are commented out; each fails to synthesize):
-- example : HasDefaultFlatRepr (Float^[I] × Float^[J]) (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) := inferInstance
-- example : HasDefaultFlatRepr Complex64 (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (Complex64^[I]) (Buffer Float) := inferInstance
-- example : HasFlatRepr (Complex64^[I]) (Buffer Float) _ := inferInstance
-- example : HasFlatRepr (ℂ^[I]) (Array ℝ) _ := inferInstance

end Instances

section Values

open SciLeanReborn

variable {J : Type} {nJ : ℕ} [IndexType J nJ] {I : Type} {nI : ℕ} [IndexType I nI]

/-! `Quad.Rule.apply` and `Quad.integrate` take values in any `[AddGroupOps Y] [SMul R Y]`
(`[RNorm Y R]` for `integrate`). -/

example : Float → Float := fun a => Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3)
  (fun x : Float => x) a 1
example (f : Float → Float^[J]) : Float^[J] := Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3) f 0 1
example (f : Float → Float^[I] × Float^[J]) : Float^[I] × Float^[J] :=
  Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3) f 0 1
example (f : Float → Complex64^[J]) : Complex64^[J] :=
  Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3) f 0 1

example : Quad.Result Float Float := Quad.integrate (fun x : Float => x) 0 1
example (f : Float → Float^[J]) : Quad.Result Float (Float^[J]) := Quad.integrate f 0 1
example (f : Float → Float^[I] × Float^[J]) : Quad.Result Float (Float^[I] × Float^[J]) :=
  Quad.integrate f 0 1
example (f : Float → Complex64^[J]) : Quad.Result Float (Complex64^[J]) := Quad.integrate f 0 1

/-! Interpolation and `solveTridiagonal` take `Y^[n]` tables, so they need `HasDefaultFlatRepr Y`
and `HasFlatRepr Y`. They elaborate for `Y := Float`, `Float^[J]` and `Float^[I, J]`. They do not
elaborate for `Float^[I] × Float^[J]` and `Complex64^[J]`: NumLean has no `HasDefaultFlatRepr` there
(see `Instances`). Generalizing past these needs a NumLean instance (or Phase 3 dropping the table
type for an `Array Y`-valued variant); recorded for the review. -/

example (xs : Float^[3]) (ys : Float^[3]) : Float :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
example (xs : Float^[3]) (ys : (Float^[J])^[3]) : Float^[J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
example (xs : Float^[3]) (ys : (Float^[I, J])^[3]) : Float^[I, J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5

example (l d u : Float^[3]) (b : Float^[3]) : Option (Float^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
example (l d u : Float^[3]) (b : (Float^[J])^[3]) : Option ((Float^[J])^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
example (l d u : Float^[3]) (b : (Float^[I, J])^[3]) : Option ((Float^[I, J])^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b

-- Missing: `Y := Float^[I] × Float^[J]` and `Y := Complex64^[J]`, no `HasDefaultFlatRepr Y`.
-- example (xs : Float^[3]) (ys : (Float^[I] × Float^[J])^[3]) :=
--   (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
-- example (xs : Float^[3]) (ys : (Complex64^[J])^[3]) :=
--   (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5

end Values

namespace LinearAlgebra

/-! ## LinearAlgebra: Krylov methods on a general `X` (Phase 2 replaces this section)

The generalized signatures of `cgInPlace`, `cg`, `gmresInPlace`, `gmres`, `arnoldi`, `lanczos`,
`lanczosCoeffs`, the basis accessors and the Ritz values (`LinearAlgebra/Iterative.lean`,
`LinearAlgebra/Krylov.lean`), with the contracts of the library adapted to `X`.

### Binders (Q2)

* CG, GMRES and Arnoldi: `{R Rs} [RealModelOps R Rs] {K} [RCOps R K] {X} [AddGroupOps X]
  [SMul K X] [Axpy K X] [Inner K X]`. `[RealModelOps R Rs]` is the smallest addition that
  elaborates: the real scalar `R` needs its own operations (`sqrt`, the comparisons `rle`/`rlt`
  of `Impl/Scalar.lean`, literals for the tolerances), which `RCOps R K` does not carry, and the
  library's `Result R X` and `LanczosCoeffs R k` and the configs are stated over it.
* Lanczos (`lanczos`, `lanczosCoeffs`) is real only: `{R Rs} [RealModelOps R Rs] {X}
  [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]`.
* No `[RNorm X R]`: every norm of the contracts is the Hilbert norm `‖v‖ = √(re ⟪v, v⟫)`
  (`ROps.sqrt (RCOps.re (inner K v v))`), which the `Inner` already gives. (At products it is the
  L2 `rnorm` anyway; see the Q1 probe.)
* At `K := R := Float` there is a single `RCOps Float Float` path: the direct `instRCOpsFloat` is
  `ROps.toRCOps` of the `RealModelOps` model at instance transparency (checked below).
* **Finding: `K` is not inferable.** `X` does not determine `K` (`Complex64^[I]` has `SMul`,
  `Axpy` and `Inner` over both `Float` and `Complex64`), `K` occurs only in instance arguments,
  and Lean does not search `Inner ?K X`: a call without `K` fails with `typeclass instance problem
  is stuck`. Every call names it, `cg (K := Float) …`, unless an expected result type fixes it
  (`Arnoldi K X k` does, `Result R X` does not). Options for the review: (a) the named argument
  at every call (used here); (b) an explicit argument `cg K A b x0 cfg`; (c) a real entry point
  with `K := R` and a complex one (twins, against the plan). Recommendation: (a). The same holds
  for the real scalar `R` of `lanczos`/`lanczosCoeffs` (today fixed by `R^[I]`): it comes from
  the expected type (`Lanczos R X k`, `.ritzValues : R^[k]`) or is named, `lanczos (R := Float)`.

### Iteration limit (Q4)

The shared `LinearAlgebra.Config` keeps its shape: `schur` and `svd` read it, with
`maxIter = 0 ↦ 30 n` and `30`. The Krylov solvers take a new `KrylovConfig R` (`rtol`, `atol`
with the SciPy defaults, and `maxIter` **without a default**), and the configuration is an explicit
argument with no default: there is no `maxIter = 0 ↦ 10 n` rule, because a general `X` has no
`n`. `KrylovConfig.ofDim n` is `maxIter := 10 * n`, today's default at `R^[I]` with `n = nI`.
Phase 2 adds `KrylovConfig` to `LinearAlgebra/Types.lean` (a change of the public layer).

### Storage of `K` (`Arnoldi.h : K^[k + 1, k]`)

`RCOps R K` carries no tensor storage for `K`, and NumLean has no complex analogue of
`RealModelOps` bundling it. What elaborates is the three storage binders of `Tensor`,
`{Ks Kc nK} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]`; they resolve at
`Float` (`Buffer Float`) and at `Complex64` (`Buffer Complex64 16`). Recorded as a NumLean gap: a
`ComplexModelOps`-style bundle (or storage in `RCOps`) would replace them.

### Real-only pieces

`Arnoldi.ritzBlock` and `Arnoldi.ritzValues` are real (`K = R`): `schur` is the real Schur form
and `Schur.eigenvalues` returns `(re, im)`. A complex Ritz value routine needs a complex Schur
form (a NumLean/LinearAlgebra gap). `Lanczos.ritzValues` is real with the rest of Lanczos.
They are implemented (not `sorry`) through the existing `Impl` helpers.

### Call sites that change in Phase 2

* `cg A b x0 cfg M`, `cgInPlace …`, `gmres …`, `gmresInPlace …`: name `K`
  (`cg (K := Float) …`), and pass a `KrylovConfig`: `{}` becomes `.ofDim nI`, and
  `{ rtol := 1e-10 }` becomes `{ KrylovConfig.ofDim nI with rtol := 1e-10 }`. This affects
  `SciLeanRebornTests/LinearAlgebra.lean` (`checkCGWith`, `checkCGPure`, `checkGMRESWith`,
  `checkGMRESPure`, the `{ rtol := 1e-10, maxIter := … }` calls),
  `Examples.cgLaplacian`, `Examples.gmresConvection`, the Poisson solve in
  `FiniteDifferences/Operators.lean`, the inner GMRES of `RootFinding/NewtonKrylov.lean` (its
  `NewtonKrylov.Config` documents "gmres's default `10 * n`") and `StageSolver.krylov`.
* `Arnoldi R I k` becomes `Arnoldi K X k` and `Lanczos R I k` becomes `Lanczos R X k`;
  `basis : R^[k + 1, I]` becomes `basis : Array X` with `basis_size`. `a.basis.curry[j]` becomes
  `a.vec j` (or `a.basis[j]`). The test helpers that read the basis (`arnoldiRelErr`,
  `arnoldiOrthErr`, `arnoldiLayout`, `lanczosRelErr`, `lanczosOrthErr`, `lanczosLayout`,
  `lanczosBasisDiff`) and the `KrylovSpec` statements about rows of `basis` follow.
* `arnoldi`, `lanczos`, `lanczosCoeffs` keep their arguments; `arnoldi` needs `K` named or the
  result type ascribed. The Ritz values keep `cfg : LinearAlgebra.Config R := {}` (it configures
  `schur`).
-/

open NumLean

/-- The single `RCOps Float Float` path. -/
example : (inferInstance : RCOps Float Float) =
    @ROps.toRCOps Float (RealModelOps.toROps (Rs := Buffer Float)) := by
  with_reducible_and_instances rfl

/-- Tolerances and the iteration limit of the Krylov solvers `cg` and `gmres` (Q4): the stopping
test is `‖b - A x‖ ≤ max (rtol * ‖b‖) atol`; `maxIter` is the number of CG steps or GMRES steps
(without restarts) and has no default, since a general `X` has no dimension. -/
structure KrylovConfig (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Relative tolerance of the residual test (SciPy default). -/
  rtol : R := 1e-5
  /-- Absolute tolerance of the residual test (SciPy default). -/
  atol : R := 0
  /-- Maximum number of iterations; no default. -/
  maxIter : ℕ

/-- The configuration of today's default at dimension `n`: `maxIter := 10 * n`, SciPy's
tolerances. -/
def KrylovConfig.ofDim {R Rs : Type} [RealModelOps R Rs] (n : ℕ) : KrylovConfig R :=
  { maxIter := 10 * n }

/-! ### Solvers -/

/-- Preconditioned conjugate gradients (Saad, Alg. 9.1) for a Hermitian positive definite `A`
(`⟪A u, v⟫ = ⟪u, A v⟫`, `re ⟪u, A u⟫ > 0` for `u ≠ 0`; symmetric positive definite for `K = R`),
in place, with a Hermitian positive definite preconditioner `M ≈ A⁻¹` (default: none). The inner
product `⟪·, ·⟫` is that of `Inner K X`, conjugate-linear in the first argument, and
`‖v‖ = √(re ⟪v, v⟫)`. With `r₀ = b - A x₀`, `z₀ = M r₀`, `p₀ = z₀`, `ρ₀ = ⟪r₀, z₀⟫`, one
**iteration** is `q = A p`, `δ = ⟪p, q⟫`, `α = ρ / δ`, `x ← x + α p`, `r ← r - α q` (`axpy`),
then the stopping test, then `z = M r`, `ρ' = ⟪r, z⟫`, `p ← z + (ρ' / ρ) p`. For Hermitian `A`
and `M`, `δ` and `ρ` are real. **Breakdown** (status `breakdown`, returning the current `x`) when
`re ρ₀ ≤ 0`, `re δ ≤ 0` or `re ρ' ≤ 0`; it does not happen for Hermitian positive definite `A`
and `M` before `r = 0`. **Stopping test** `‖r‖ ≤ max (cfg.rtol * ‖b‖) cfg.atol` for the
recurrence's residual, checked for `x0` and after every step. Status `converged` when it passes,
`maxIter` after `cfg.maxIter` iterations. The result has the recomputed
`residualNorm = ‖b - A x‖` and `matvecs = iterations + 2`. `A x y` returns `A x` written into the
scratch buffer `y`, `M r z` returns `M r` written into `z`; the solver owns the buffers `x` (from
`x0`), `r`, `z`, `p`, `q`; memory `O(n)`. -/
-- GAP(N18): the breakdown tests should be relative to `machinePrec`.
def cgInPlace {R Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K] {X : Type}
    [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] (A : X → X → X) (b x0 : X)
    (cfg : KrylovConfig R) (M : X → X → X := fun r _ => r) :
    SciLeanReborn.LinearAlgebra.Result R X :=
  sorry

/-- Conjugate gradients for a pure operator and preconditioner, defined from `cgInPlace` (which
then ignores its buffers). -/
def cg {R Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K] {X : Type}
    [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] (A : X → X) (b x0 : X)
    (cfg : KrylovConfig R) (M : X → X := fun r => r) : SciLeanReborn.LinearAlgebra.Result R X :=
  cgInPlace (K := K) (fun x _ => A x) b x0 cfg (fun r _ => M r)

/-- Restarted GMRES(`restart`) (Saad, Alg. 6.9 and 9.5) with **right preconditioning**, in place:
it solves `A M u = b` and returns `x = x₀ + M V y`, so the stopping test is on the true residual
`b - A x`. A **cycle** starts from `r₀ = b - A x`, `β = ‖r₀‖ = √(re ⟪r₀, r₀⟫)`,
`v₀ = r₀ / β`; its step `j` (one **iteration**) is an Arnoldi step on `A M` with modified
Gram–Schmidt (as `arnoldi`): `w = A (M vⱼ)`, `hᵢⱼ = ⟪vᵢ, w⟫` (conjugate-linear in `vᵢ`),
`w ← w - hᵢⱼ vᵢ`, `hⱼ₊₁ⱼ = ‖w‖` (real). The earlier **complex Givens rotations** `G = [c, s;
-conj s, c]` (`c` real, `c² + |s|² = 1`; the real rotations for `K = R`) are applied to column `j`
of `H̄`, a new one zeroes `hⱼ₊₁ⱼ` and updates `g = β e₀`, so that `|gⱼ₊₁|` is the residual norm of
the least squares solution over the cycle's Krylov space. Then the stopping test
`|gⱼ₊₁| ≤ max (cfg.rtol * ‖b‖) cfg.atol`. A cycle ends when the test passes, after `restart`
steps (`0`: no restart), at `cfg.maxIter` iterations in total, or when `hⱼ₊₁ⱼ = 0`; then `y`
solves the triangular system and `x ← x + M (V y)`. A step with `hⱼ₊₁ⱼ = 0` is a **lucky
breakdown**: `converged` if the rotated diagonal `rⱼⱼ ≠ 0`, `breakdown` if `rⱼⱼ = 0` (then `x` is
the minimizer over the previous steps). A cycle with `β = 0` takes no step and reports
`converged`. Otherwise `converged` when the test passes and `maxIter` after `cfg.maxIter`
iterations (over all cycles). `iterations` counts the Arnoldi steps, `matvecs = iterations +
cycles + 1`. Buffers, allocated once: the basis of `restart + 1` vectors (`Array X`), `H̄` of size
`(restart + 1) × restart` in `K`, the rotations, `g`, `w`, `z = M vⱼ` and `x` (from `x0`);
memory `O(restart · n)`. -/
-- GAP(N18): the breakdown tests should be relative to `machinePrec`.
def gmresInPlace {R Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K] {X : Type}
    [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] (A : X → X → X) (b x0 : X)
    (cfg : KrylovConfig R) (M : X → X → X := fun r _ => r) (restart : ℕ := 20) :
    SciLeanReborn.LinearAlgebra.Result R X :=
  sorry

/-- Restarted GMRES for a pure operator and preconditioner, defined from `gmresInPlace` (which
then ignores its buffers). -/
def gmres {R Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K] {X : Type}
    [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] (A : X → X) (b x0 : X)
    (cfg : KrylovConfig R) (M : X → X := fun r => r) (restart : ℕ := 20) :
    SciLeanReborn.LinearAlgebra.Result R X :=
  gmresInPlace (K := K) (fun x _ => A x) b x0 cfg (fun r _ => M r) restart

/-! ### Krylov decompositions -/

/-- An Arnoldi decomposition of dimension `k`, started at `b ≠ 0`: `A Vₖ = Vₖ₊₁ H̄ₖ`, where `Vₖ`
has the orthonormal (for `⟪·, ·⟫`) vectors `v₀ = b / ‖b‖, …, vₖ₋₁`. After `steps` steps the
recurrence has produced `v₀, …, v_steps`; without a breakdown `steps = k`; with a breakdown at step
`steps < k`, `h[steps + 1, steps] = 0` and `v₀, …, v_steps` span an invariant subspace. The
vectors after `steps` and the columns of `h` after `steps` are zero. For `b = 0` everything is
zero and `steps = 0`. -/
structure Arnoldi (K X : Type) {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks]
    [ArrayType Ks Kc] [HasFlatRepr K Ks nK] (k : ℕ) where
  /-- The basis vectors `v₀, …, vₖ` (Q6), zero after `steps`. -/
  basis : Array X
  /-- There are `k + 1` of them. -/
  basis_size : basis.size = k + 1
  /-- The upper Hessenberg `H̄ₖ` of size `(k + 1) × k`: `A vⱼ = ∑ᵢ≤ⱼ₊₁ h[i, j] vᵢ`, with
  `h[i, j] = ⟪vᵢ, A vⱼ⟫` for `i ≤ j` and the real `h[j + 1, j] = ‖wⱼ‖`. -/
  h : K^[k + 1, k]
  /-- Number of steps that produced a new vector, `steps ≤ k`. -/
  steps : ℕ

/-- A Lanczos decomposition `A Vₖ = Vₖ₊₁ T̄ₖ` of dimension `k` of a symmetric (real) `A`: the
library's coefficients `LanczosCoeffs R k` together with the basis. -/
structure Lanczos (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (k : ℕ) extends
    SciLeanReborn.LinearAlgebra.LanczosCoeffs R k where
  /-- The basis vectors `v₀, …, vₖ`, zero after `steps`. -/
  basis : Array X
  /-- There are `k + 1` of them. -/
  basis_size : basis.size = k + 1

/-- The Arnoldi process with modified Gram–Schmidt (Saad, Alg. 6.2): `v₀ = b / ‖b‖`; for
`j = 0, …, k - 1`: `w = A vⱼ`, then for `i = 0, …, j` `hᵢⱼ = ⟪vᵢ, w⟫` (conjugate-linear in `vᵢ`)
and `w ← w - hᵢⱼ vᵢ`, then `hⱼ₊₁ⱼ = ‖w‖ = √(re ⟪w, w⟫)`. **Breakdown test**: exact,
`hⱼ₊₁ⱼ = 0`; then `steps = j` and the process stops, otherwise `vⱼ₊₁ = w / hⱼ₊₁ⱼ`. Layout as in
`Arnoldi`; for `b = 0` the result is zero with `steps = 0`. No reorthogonalization. `k`
applications of `A`; memory `O((k + 1) n)`, cost `O(k² n)` plus the applications. -/
-- GAP(N18): the breakdown test should be relative to `machinePrec`.
def arnoldi {R Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K] {Ks Kc : Type} {nK : ℕ}
    [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK] {X : Type}
    [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] (A : X → X) (b : X) (k : ℕ) :
    Arnoldi K X k :=
  sorry

/-- The Lanczos three-term recurrence for a symmetric `A` (Saad, Alg. 6.15, Paige's ordering):
`v₀ = b / ‖b‖`, `v₋₁ = 0`, `β₋₁ = 0`; for `j = 0, …, k - 1`: `w = A vⱼ - βⱼ₋₁ vⱼ₋₁`,
`αⱼ = ⟪vⱼ, w⟫`, `w ← w - αⱼ vⱼ`, `βⱼ = ‖w‖`. **Breakdown test**: exact, `βⱼ = 0`; then
`steps = j` and the process stops, otherwise `vⱼ₊₁ = w / βⱼ`. Real only. No
reorthogonalization; `A` is not checked to be symmetric. `k` applications of `A`, memory
`O((k + 1) n)` for the basis. -/
-- GAP(N18): the breakdown test should be relative to `machinePrec`.
def lanczos {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [Inner R X] (A : X → X) (b : X) (k : ℕ) : Lanczos R X k :=
  sorry

/-- The storage-free Lanczos recurrence: the `α` and `β` of `lanczos A b k` without the basis,
keeping only `vⱼ₋₁`, `vⱼ` and `w`; memory `O(n)` for the recurrence and `O(k)` for the result. -/
-- GAP(N18): the breakdown test should be relative to `machinePrec`.
def lanczosCoeffs {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [Inner R X] (A : X → X) (b : X) (k : ℕ) :
    SciLeanReborn.LinearAlgebra.LanczosCoeffs R k :=
  sorry

/-- The vector `vⱼ` of `a`, `a.basis[j]` (zero for `j > a.steps`). -/
def Arnoldi.vec {K X : Type} {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks]
    [ArrayType Ks Kc] [HasFlatRepr K Ks nK] {k : ℕ} (a : Arnoldi K X k) (j : Fin (k + 1)) : X :=
  have : j.1 < a.basis.size := by rw [a.basis_size]; exact j.2
  a.basis[j.1]

/-- The vector `vⱼ` of `l`, `l.basis[j]` (zero for `j > l.steps`). -/
def Lanczos.vec {R Rs : Type} [RealModelOps R Rs] {X : Type} {k : ℕ} (l : Lanczos R X k)
    (j : Fin (k + 1)) : X :=
  have : j.1 < l.basis.size := by rw [l.basis_size]; exact j.2
  l.basis[j.1]

/-! ### Ritz values -/

/-- The size `m = min (a.steps + 1) k` of the Ritz block of `a`. -/
def Arnoldi.ritzSize {K X : Type} {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks]
    [ArrayType Ks Kc] [HasFlatRepr K Ks nK] {k : ℕ} (a : Arnoldi K X k) : ℕ :=
  min (a.steps + 1) k

/-- The Ritz block of a real `a`: the leading `m × m` block of `a.h`, `m = a.ritzSize`. Real
only (`K = R`), as `Arnoldi.ritzValues`. -/
def Arnoldi.ritzBlock {R Rs : Type} [RealModelOps R Rs] {X : Type} {k : ℕ} (a : Arnoldi R X k) :
    R^[a.ritzSize, a.ritzSize] :=
  Impl.LinearAlgebra.Ritz.hessBlock k a.ritzSize (Nat.min_le_right _ _) a.h

/-- The Ritz values of a real `a`: the eigenvalues of `a.ritzBlock` by `schur` with `cfg`, as
`(re, im)` in the order of `Schur.eigenvalues`, `0` from `m = a.ritzSize` on. Real only: `schur`
is the real Schur form, so complex `K` has no Ritz values yet. -/
def Arnoldi.ritzValues {R Rs : Type} [RealModelOps R Rs] {X : Type} {k : ℕ} (a : Arnoldi R X k)
    (cfg : SciLeanReborn.LinearAlgebra.Config R := {}) : R^[k] × R^[k] :=
  let ev : R^[a.ritzSize] × R^[a.ritzSize] :=
    SciLeanReborn.LinearAlgebra.Schur.eigenvalues
      (SciLeanReborn.LinearAlgebra.schur a.ritzBlock cfg)
  (Impl.LinearAlgebra.Ritz.pad k a.ritzSize ev.1, Impl.LinearAlgebra.Ritz.pad k a.ritzSize ev.2)

/-- The Ritz values of `l`, those of its coefficients (`LanczosCoeffs.ritzValues`). -/
def Lanczos.ritzValues {R Rs : Type} [RealModelOps R Rs] {X : Type} {k : ℕ} (l : Lanczos R X k)
    (cfg : SciLeanReborn.LinearAlgebra.Config R := {}) : R^[k] :=
  l.toLanczosCoeffs.ritzValues cfg

/-! ### Call shapes

The calls of `SciLeanRebornTests/LinearAlgebra.lean` and `Examples.lean` at `Float^[n]`, then the
same entry points at a product (a block-diagonal operator), at a matrix-valued `Float^[I, J]`, at
`Complex64^[I]` over `K := Complex64` (CG, GMRES, Arnoldi), and at `ℝ^[I]`. -/

section Calls

open SciLeanReborn.LinearAlgebra (Result LanczosCoeffs)

/-! `Float^[n]`: `checkCGWith`, `checkCGPure`, `checkGMRESWith`, `checkGMRESPure`,
`Examples.cgLaplacian`, `Examples.gmresConvection`, `checkArnoldiWith`, `checkLanczosWith`,
`checkRitzWith`, `Examples.ritzValues`. -/

example (lap : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg (K := Float) lap ones20 0 { KrylovConfig.ofDim 20 with rtol := 1e-10 }
example (lap jac : Float^[20] → Float^[20] → Float^[20]) (ones20 x0 : Float^[20]) :
    Result Float (Float^[20]) :=
  cgInPlace (K := Float) lap ones20 x0 { rtol := 1e-10, maxIter := 9 } jac
example (a1 : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg (K := Float) a1 ones20 0 { rtol := 1e-10, maxIter := 3 } (fun r => r)
example (a50 M : Float^[50] → Float^[50]) (b50 : Float^[50]) : Result Float (Float^[50]) :=
  gmres (K := Float) a50 b50 0 { rtol := 1e-10, maxIter := 10 } M 5
example (a50 M : Float^[50] → Float^[50] → Float^[50]) (b50 x0 : Float^[50]) (maxIter : ℕ) :
    Result Float (Float^[50]) :=
  gmresInPlace (K := Float) a50 b50 x0 { rtol := 1e-10, maxIter := maxIter } M 0
example (conv : Float^[10] → Float^[10]) : Result Float (Float^[10]) :=
  gmres (K := Float) conv (Tensor.ofFn fun _ : Fin 10 => 1) 0
    { KrylovConfig.ofDim 10 with rtol := 1e-10 }

example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) : Arnoldi Float (Float^[6]) 4 := arnoldi A6 b 4
example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) : Float^[6] :=
  (arnoldi (K := Float) A6 b 4).vec 2
example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) : Float^[4] × Float^[4] :=
  (arnoldi (K := Float) A6 b 4).ritzValues
example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) :
    Float^[(arnoldi (K := Float) A6 b 4).ritzSize, (arnoldi (K := Float) A6 b 4).ritzSize] :=
  (arnoldi (K := Float) A6 b 4).ritzBlock
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : Lanczos Float (Float^[8]) 5 := lanczos A8 b 5
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : Float^[8] :=
  (lanczos (R := Float) A8 b 5).vec 0
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : LanczosCoeffs Float 5 := lanczosCoeffs A8 b 5
example (lap : Float^[20] → Float^[20]) : Float^[5] :=
  (lanczos lap (Tensor.ofFn fun _ : Fin 20 => 1) 5).ritzValues
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : Float^[5] :=
  (lanczosCoeffs A8 b 5).ritzValues { maxIter := 150 }

/- Without `K` the call is stuck (`typeclass instance problem is stuck: Inner ?K (Float^[20])`),
and `{}` is not a `KrylovConfig` (`maxIter` has no default):

example (lap : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg lap ones20 0 { rtol := 1e-10, maxIter := 200 }
example (lap : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg (K := Float) lap ones20 0 {}
-/

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! `Float^[I] × Float^[J]`, a block-diagonal operator. -/

example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  cg (K := Float) (fun x => (A1 x.1, A2 x.2)) b 0 (.ofDim (nI + nJ))
example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  gmres (K := Float) (fun x => (A1 x.1, A2 x.2)) b 0 (.ofDim (nI + nJ)) (fun r => r) 10
example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Arnoldi Float (Float^[I] × Float^[J]) 3 :=
  arnoldi (fun x => (A1 x.1, A2 x.2)) b 3
example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Float^[3] :=
  (lanczos (fun x => (A1 x.1, A2 x.2)) b 3).ritzValues

/-! `Float^[I, J]`, a matrix-valued unknown (e.g. a Sylvester operator `X ↦ A X + X B`). -/

example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Result Float (Float^[I, J]) :=
  cg (K := Float) S b 0 (.ofDim (nI * nJ))
example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Result Float (Float^[I, J]) :=
  gmres (K := Float) S b 0 (.ofDim (nI * nJ))
example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Arnoldi Float (Float^[I, J]) 3 :=
  arnoldi S b 3
example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Lanczos Float (Float^[I, J]) 3 :=
  lanczos S b 3

/-! `Complex64^[I]` over `K := Complex64`, the residual norms and tolerances in `Float`. -/

example (H : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Result Float (Complex64^[I]) :=
  cg (K := Complex64) H b 0 (.ofDim nI)
example (H : Complex64^[I] → Complex64^[I] → Complex64^[I]) (b x0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  cgInPlace (K := Complex64) H b x0 { rtol := 1e-10, maxIter := 100 }
example (A M : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Result Float (Complex64^[I]) :=
  gmres (K := Complex64) A b 0 (.ofDim nI) M 20
example (A : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) :
    Arnoldi Complex64 (Complex64^[I]) 4 :=
  arnoldi A b 4
example (A : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Complex64^[5, 4] :=
  (arnoldi (K := Complex64) A b 4).h
example (A : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Complex64^[I] :=
  (arnoldi (K := Complex64) A b 4).vec 1
/-- The real scalar on complex vectors also elaborates (`Inner Float (Complex64^[I])` is the real
part of the Hermitian product): CG for the real-symmetric form. -/
example (H : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Result Float (Complex64^[I]) :=
  cg (K := Float) H b 0 (.ofDim (2 * nI))

/-! `ℝ^[I]`. -/

noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  cg (K := ℝ) A b 0 (.ofDim nI)
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : Arnoldi ℝ (ℝ^[I]) 3 := arnoldi A b 3
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : ℝ^[3] := (lanczos A b 3).ritzValues

end Calls

end LinearAlgebra

namespace ODE

/-! ## ODE: explicit solvers on a general state `X` (Phase 4 replaces this section)

The generalized signatures of `step`, `stepError`, `errorNorm`, `solve`, `solveFixed`,
`Result.eval`, `solveUntil`, `solveFinal`, `solveFixedFinal`, `solveUntilFinal`,
`solveFinalInPlace`, `solveFixedFinalInPlace`, `solveUntilFinalInPlace` (`ODE/Basic.lean`), with the
contracts of the library adapted to `X`. The library's `Method R`, `Tableau R s`, `Config R`,
`Status`, `Result R X` and `FinalResult R X` are reused unchanged (`Result` and `FinalResult` are
already generic in `X`).

### Binders

`{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X]`. A step reads
`x + h • ∑ᵢ bᵢ • kᵢ` with the stage arguments accumulated by `axpy`, so no `[RNorm X R]` is needed
by `step`, `stepError`, the fixed-step solvers or `Result.eval`. The solvers with error control
take no `[RNorm X R]` either: the norm is the argument `errNorm : ErrorNorm R X` (below), whose
default is chosen by instance search. The in-place solvers (and the final-state solvers defined
from them) need `[CopyInto X]`.

### Error control (Q3, amended 2026-10-21)

A step from `x` to `xNew` with local error estimate `e` is accepted when
`errNorm.eval cfg.rtol cfg.atol x xNew e ≤ 1`, and the same function serves the initial-step
heuristic. An `ErrorNorm R X` is a small structure holding that function; the library gives two,
and the default is by instance search (`ErrorNorm.Default`):
* `ErrorNorm.wrms`, today's component-wise weighted RMS norm
  `√(1/n ∑ᵢ (eᵢ / (atol + rtol * max |xᵢ| |xNewᵢ|))²)` over the flat components of a state with
  `[HasFlatRepr X Rs n]` (`R^[I]`, products, nested tensors; `0` for `n = 0`). It is the default
  there, so every existing test keeps its numbers, in particular the step counts that match SciPy
  (`dopri5 steps 56 (RK45 56)`, …).
* `ErrorNorm.normwise`, `rnorm e / (atol + rtol * max (rnorm x) (rnorm xNew))` for any state with
  `[RNorm X R]`. The default for a state without `HasFlatRepr` (`Complex64^[I]`). Another norm is
  attached to a state by a type synonym with its own `RNorm` (and Mathlib `Norm`) instance. At
  `R^[I]`, `rnorm` is the Euclidean norm, not RMS, so this test differs from `wrms` by the factor
  `√n` and depends on the dimension (for the review: whether `normwise` is rescaled by `1/√n` at
  `R^[I]`; no existing test uses it).

The pluggable norm replaces the fixed WRMS test: `Config` keeps the tolerances and step bounds, and
the `Config` docstring's sentence "the weighted RMS error norm (`errorNorm` in the base file)"
changes to "the error norm (`ErrorNorm`)" (the removed sentence is quoted at `ErrorNorm`).

### The in-place copy mixin

`Impl.ODE.copyInto` is `R^[I]` only and NumLean 2be7e9c has no in-place copy mixin. `CopyInto X`
below is a local proposal, `GAP(N20)` (`design.md` §12): `copyInto x dst` is the
value of `x` written into `dst`, whose old contents are never read, and `dst` is reused when it is
unique. Instances: tensors (the `TensorType.copySlice` code of `Impl.ODE.copyInto`, for any element
storage, so also `Complex64^[I]`), products (componentwise).
-/

open SciLeanReborn.ODE (Method Tableau Config Status Result FinalResult)
open SciLeanReborn.Impl.LinearAlgebra (rabs rmax)

/-- The value of `x` written into `dst`: the result is `x`. The old contents of `dst` are never
read (a `0 • dst` would turn a `NaN` there into `NaN`), and the buffer of `dst` is reused when it
is unique; `x` is only read. A local proposal for NumLean (`GAP(N20)`: no in-place copy
mixin). -/
class CopyInto (X : Type) where
  /-- `copyInto x dst`: `x` written into `dst`. -/
  copyInto : X → X → X

section CopyInto

open Tensor

variable {X : Type} {I : Type} {Ks : Type} {K : Type} {nX nI : ℕ}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorType Ks (K := K)]
  [HasFlatRepr X Ks nX] [IndexType I nI]

/-- Tensors: one `copySlice` call with the identity layout (the code of `Impl.ODE.copyInto`). -/
instance : CopyInto (Tensor X I) where
  copyInto x dst :=
    let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
    let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
    Tensor.ofFlat (TensorType.copySlice x.flat map dst.flat map hmap)

end CopyInto

/-- Products: componentwise. -/
instance {X Y : Type} [CopyInto X] [CopyInto Y] : CopyInto (X × Y) where
  copyInto x dst := (CopyInto.copyInto x.1 dst.1, CopyInto.copyInto x.2 dst.2)

-- Phase 4 removes this sentence from the `Config` docstring: "A step is accepted when the weighted
-- RMS error norm (`errorNorm` in the base file) is `≤ 1`; …" (the test is the `ErrorNorm`'s).
/-- The error norm of the step size controller: a scaled norm of the local error `e` of a step from
`x` to `xNew`; a step is accepted when it is `≤ 1`. The tolerances are passed as scalars, so that
the explicit (`Config`) and the implicit (`ImplicitConfig`) solvers share the norms. -/
structure ErrorNorm (R X : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- `eval rtol atol x xNew e`: the scaled norm of the error `e` of the step from `x` to `xNew`
  with the relative and absolute tolerances `rtol`, `atol`. -/
  eval : (rtol atol : R) → X → X → X → R

/-- The default error norm of a state type, by instance search: `ErrorNorm.wrms` for a state with
flat storage, else `ErrorNorm.normwise`. -/
class ErrorNorm.Default (R X : Type) {Rs : Type} [RealModelOps R Rs] where
  norm : ErrorNorm R X

/-- Component-wise weighted RMS norm: `√(1/n ∑ᵢ (eᵢ / (atol + rtol * max |xᵢ| |xNewᵢ|))²)` over
the `n` flat components (`0` for `n = 0`), the norm of the library today. At `R^[I]` it is
`Impl.ODE.errorNorm`. -/
def ErrorNorm.wrms {R Rs : Type} [RealModelOps R Rs] {X : Type} {n : ℕ} [HasFlatRepr X Rs n] :
    ErrorNorm R X where
  eval rtol atol x xNew e := Id.run do
    if n = 0 then return 0
    let mut acc : R := 0
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      let big : R := rmax (rabs (HasFlatRepr.getComp (Ks := Rs) x i hi'))
        (rabs (HasFlatRepr.getComp (Ks := Rs) xNew i hi'))
      let d : R := HasFlatRepr.getComp (Ks := Rs) e i hi' / (atol + rtol * big)
      acc := acc + d * d
    return ROps.sqrt (acc / (n : R))

/-- Normwise error norm: `rnorm e / (atol + rtol * max (rnorm x) (rnorm xNew))`, for any state with
an `RNorm`. A different norm is attached to a state by a type synonym with its own `RNorm` (and
Mathlib `Norm`) instance. At `R^[I]`, `rnorm` is the Euclidean norm, not RMS: the test depends on
the dimension, unlike `wrms`. -/
def ErrorNorm.normwise {R Rs : Type} [RealModelOps R Rs] {X : Type} [RNorm X R] :
    ErrorNorm R X where
  eval rtol atol x xNew e :=
    RNorm.rnorm e / (atol + rtol * rmax (RNorm.rnorm x) (RNorm.rnorm xNew))

instance (priority := low) {R Rs : Type} [RealModelOps R Rs] {X : Type} [RNorm X R] :
    ErrorNorm.Default R X := ⟨ErrorNorm.normwise⟩

instance {R Rs : Type} [RealModelOps R Rs] {X : Type} {n : ℕ} [HasFlatRepr X Rs n] :
    ErrorNorm.Default R X := ⟨ErrorNorm.wrms⟩

/-- One step of `method` from `(t, x)` with step `h`, by the Butcher formula of `method.tableau`:
`kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)` (only `j < i` is read), result `x + h • ∑ᵢ bᵢ • kᵢ`.
The map `solveFixed` iterates and the state `solve` accepts. -/
def step {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  sorry

/-- Local error estimate of `step method f t h x`, `p = method.order`. With an embedded solution
(`bHat` of the tableau: `heunEuler`, `dopri5`, `tsit5`, a `custom` tableau with `bHat`) it is
`h • ∑ᵢ (bᵢ - b̂ᵢ) • kᵢ`, which assumes embedded order `p - 1`. Without (`euler`, `midpoint`,
`heun`, `ralston`, `rk4`, a `custom` tableau without `bHat`) it is step doubling,
`2ᵖ/(2ᵖ − 1) · (two steps of h/2 − one step of h)`, `16/15` for `rk4` (extrapolation: the error of
the one full step, which is the accepted state `step`; the two half steps only measure it). -/
def stepError {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  sorry

/-- The error test of the step size controller: `errNorm.eval cfg.rtol cfg.atol x x' err`, the
scaled norm of the error `err` of a step from `x` to `x'`. A step is accepted iff it is `≤ 1`.
The norm is chosen by
instance search (`ErrorNorm.Default`): at `R^[I]`, on products and nested tensors it is the
component-wise weighted RMS norm `ErrorNorm.wrms`,
`√(1/n ∑ᵢ (errᵢ / (atol + rtol * max |xᵢ| |x'ᵢ|))²)`, `n` the number of flat components (`0` if
`n = 0`), so that step counts match SciPy; on a state without flat storage it is
`ErrorNorm.normwise`, `rnorm err / (atol + rtol * max (rnorm x) (rnorm x'))`. A different norm is
attached to a state by a type synonym with its own `RNorm` instance, or passed as `errNorm`. -/
def errorNorm {R Rs : Type} [RealModelOps R Rs] {X : Type} (cfg : Config R) (x x' err : X)
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : R :=
  errNorm.eval cfg.rtol cfg.atol x x' err

/-- Adaptive solve of `x' = f t x`, `x t0 = x0` from `t0` to `t1`; `t1 < t0` integrates backwards.
Steps have the sign of `t1 - t0`; the bounds below are on `|h|`.
* Initial step `cfg.initStep`, or if it is `0` chosen from the scale of `x0` and `f t0 x0` (one
  extra `f` call), with the error norm `errNorm` in place of the norm of the heuristic.
* A step is accepted iff `errorNorm cfg x x' (stepError …) errNorm ≤ 1`, `x' = step …`; a
  rejected step is retried from the same point. The next `h` is `h * clamp (0.9 * err ^ (-1/q))
  0.2 10`, with `q = p` for a method with an embedded solution and `q = p + 1` for step doubling
  (`-1/5` for `dopri5`, `tsit5`, `rk4`), `p = method.order`; `err = 0` (an exact step) gives the
  factor `10` (not `0 ^ (-1/q) = 0` of ℝ); the factor is `≤ 1` right after a rejection; then `h`
  is capped by `cfg.maxStep` if positive.
* A step that would pass `t1` is shortened to end exactly at `t1`.
* The first stage of a step is `f tᵢ xᵢ`, which is also the `dxs` entry of that point.
  `dopri5`, `tsit5` are FSAL: their last stage is `f` at the new point, the next first stage; the
  other methods compute it as the first stage of the next step.
* Status: `.success` at `t1` (also for `t0 = t1`, with no step), `.maxSteps` after `cfg.maxSteps`
  attempted (accepted or rejected) steps, `.stepTooSmall` when `|h| < cfg.minStep` is asked for.
* `evals` counts the calls of `f` the integration needs: the stages (a stage shared with the next
  step or the `dxs` entry counts once), the initial step choice and the rejected steps. The calls
  made only to fill the last `dxs` entry (the end point of a method that is not FSAL, `x0` when no
  step is taken) are not counted, so that `solveFinal` reports the same `evals`.
The error test is `errNorm`, by default the one of the state type (`ErrorNorm.Default`: `wrms` at
`R^[I]`, products and nested tensors, `normwise` otherwise); see the section docstring. -/
def solve {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : Result R X :=
  sorry

/-- `steps` equal steps of `h = (t1 - t0) / steps`: `xₙ₊₁ = step method f tₙ h xₙ` with
`tₙ = t0 + n * h`. The error estimate is not computed; `ts`, `xs`, `dxs` hold every node and the
status is `.success`. `steps = 0` returns `x0` at `t0`. `evals` counts the stages, as in `solve`. -/
def solveFixed {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ) (method : Method R := .rk4) :
    Result R X :=
  sorry

/-- Dense output: the cubic Hermite interpolant of `(tᵢ, xᵢ, dxsᵢ)` on the accepted interval
containing `t` (at a node either neighbor gives `xᵢ`); outside `[ts[0], ts[last]]` the end
interval is extended. With one point it is `xs[0]`, with none `0`. -/
def Result.eval {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] (r : Result R X) (t : R) : X :=
  sorry

/-- `solve`, checking after each accepted step `(tᵢ, xᵢ) → (tᵢ₊₁, xᵢ₊₁)` for a sign change of the
event function: `g tᵢ xᵢ ≠ 0` and `g tᵢ xᵢ * g tᵢ₊₁ xᵢ₊₁ ≤ 0`. Then it locates the root of
`t ↦ g t (r.eval t)` on that step by Brent and stops with status `.event`, the located point being
the last entry of `ts`/`xs` (and `t`, `x`). `evals` counts as in `solve`, plus the end derivatives
of the Hermite interpolant used for the location; the `dxs` entry of the located point is not
counted. The error test is `errNorm`, as in `solve`. -/
def solveUntil {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R) (method : Method R := .dopri5)
    (cfg : Config R := {}) (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) :
    Result R X :=
  sorry

/-- Final-state `solve`: the same step sequence, but only the final time, state, status and the
counts are returned, in memory `O(state)`. `f t x dx` returns `f t x` written into the scratch
buffer `dx`, which the solver owns: it allocates its buffers once (one per stage, one for the stage
argument, one for the error estimate), and `x0` is consumed, so its buffer becomes the state.
The buffers are filled by `CopyInto.copyInto`. The error test is `errNorm`, as in `solve`. -/
def solveFinalInPlace {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : FinalResult R X :=
  sorry

/-- Final-state `solveFixed` for an in-place right-hand side: `f t x dx` returns `f t x` written
into the scratch buffer `dx`, which the solver owns. The buffers (one per stage, one for the stage
argument) are allocated once and `x0` is consumed, so its buffer becomes the state: memory
`O(state)`, whatever `steps` is. -/
def solveFixedFinalInPlace {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X]
    [SMul R X] [Axpy R X] [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R X :=
  sorry

/-- Final-state `solveUntil` for an in-place right-hand side: `f t x dx` returns `f t x` written
into the scratch buffer `dx`, which the solver owns. The buffers (one per stage, one for the stage
argument, one for the error estimate) are allocated once and `x0` is consumed, so its buffer
becomes the state: memory `O(state)`. The error test is `errNorm`, as in `solve`. -/
def solveUntilFinalInPlace {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X]
    [SMul R X] [Axpy R X] [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : FinalResult R X :=
  sorry

/-- Final-state `solve` for a pure right-hand side, defined from `solveFinalInPlace` (which
ignores `dx`): the same step sequence as `solve`, without the arrays. -/
def solveFinal {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    [CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R := .dopri5)
    (cfg : Config R := {}) (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) :
    FinalResult R X :=
  solveFinalInPlace (fun t x _ => f t x) t0 t1 x0 method cfg errNorm

/-- Final-state `solveFixed`: the same steps as `solveFixed`, without the arrays. -/
def solveFixedFinal {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R X :=
  solveFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method

/-- Final-state `solveUntil`: the same steps and event as `solveUntil`, without the arrays. -/
def solveUntilFinal {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : FinalResult R X :=
  solveUntilFinalInPlace (fun t x _ => f t x) t0 t1 x0 g method cfg errNorm

section Calls

/-! `ErrorNorm.Default` at the four state types: `wrms` where the state has flat storage,
`normwise` otherwise. -/

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I] × Float^[J])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Float^[I, J])) = ErrorNorm.wrms := by
  with_reducible_and_instances rfl
example : (ErrorNorm.Default.norm : ErrorNorm Float (Complex64^[I])) = ErrorNorm.normwise := by
  with_reducible_and_instances rfl
example : CopyInto (Float^[I]) := inferInstance
example : CopyInto (Float^[I] × Float^[J]) := inferInstance
example : CopyInto (Float^[I, J]) := inferInstance
example : CopyInto (Complex64^[I]) := inferInstance

/-! `Float^[n]`: `testSolve`, `testSolveFixed`, `testSolveUntil`, `Examples.lotkaVolterra*`, the
heat equation (`Examples.heat`, `heatFixed`, `heatUntil`). -/

example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solve f 0 10 x0 .dopri5 { rtol := 1e-6, atol := 1e-9, maxSteps := 1000 }
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solve f 0 10 x0
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solve f 0 10 x0 .dopri5 {} ErrorNorm.normwise
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solveFixed f 0.2 1.4 x0 7 .rk4
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Result Float (Float^[2]) :=
  solveUntil f 0 10 x0 (fun _ x => x.get ⟨0, by omega⟩) .dopri5 { rtol := 1e-8, atol := 1e-10 }
example (r : Result Float (Float^[2])) : Float^[2] := Result.eval r 0.5
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : FinalResult Float (Float^[2]) :=
  solveFinal f 0 10 x0
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : FinalResult Float (Float^[2]) :=
  solveFixedFinal f 0 10 x0 100
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : FinalResult Float (Float^[2]) :=
  solveUntilFinal f 0 10 x0 (fun _ x => x.get ⟨0, by omega⟩)
example (f : Float → Float^[2] → Float^[2]) (x0 : Float^[2]) : Float^[2] × Float^[2] :=
  (step .dopri5 f 0 0.1 x0, stepError .dopri5 f 0 0.1 x0)
example (x x' e : Float^[2]) : Float := errorNorm {} x x' e
example (x x' e : Float^[2]) : Float := errorNorm {} x x' e ErrorNorm.normwise
/-- The in-place heat equation. -/
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    FinalResult Float (Float^[n]) :=
  solveFinalInPlace rhs 0 0.1 u0 .dopri5 { rtol := 1e-6, atol := 1e-9 }
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    FinalResult Float (Float^[n]) :=
  solveFixedFinalInPlace rhs 0 0.1 u0 1000 .rk4
example (m : ℕ) (rhs : Float → Float^[2 * m + 1] → Float^[2 * m + 1] → Float^[2 * m + 1])
    (u0 : Float^[2 * m + 1]) : FinalResult Float (Float^[2 * m + 1]) :=
  solveUntilFinalInPlace rhs 0 1 u0 (fun _ u => u.get ⟨m, by omega⟩ - 0.25) .dopri5
    { rtol := 1e-6, atol := 1e-9 }

/-! `Float^[I] × Float^[J]`: a split position/velocity system `q' = B p`, `p' = -C q`. -/

example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  solve (fun _ x => (B x.2, -C x.1)) 0 10 x0 .dopri5 { rtol := 1e-8, atol := 1e-10 }
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  solveFixed (fun _ x => (B x.2, -C x.1)) 0 10 x0 1000
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    FinalResult Float (Float^[I] × Float^[J]) :=
  solveFinal (fun _ x => (B x.2, -C x.1)) 0 10 x0
example (B : Float^[J] → Float^[I]) (C : Float^[I] → Float^[J]) (x0 : Float^[I] × Float^[J]) :
    FinalResult Float (Float^[I] × Float^[J]) :=
  solveFinalInPlace (fun _ x _ => (B x.2, -C x.1)) 0 10 x0
example (r : Result Float (Float^[I] × Float^[J])) : Float^[I] × Float^[J] := Result.eval r 0.5
example (x x' e : Float^[I] × Float^[J]) : Float := errorNorm {} x x' e

/-! `Float^[I, J]`: a matrix-valued unknown `X' = A X + X B`. -/

example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) : Result Float (Float^[I, J]) :=
  solve (fun _ x => S x) 0 1 x0
example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) : Result Float (Float^[I, J]) :=
  solveFixed (fun _ x => S x) 0 1 x0 100
example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) : FinalResult Float (Float^[I, J]) :=
  solveFinalInPlace (fun _ x _ => S x) 0 1 x0
example (S : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) :
    FinalResult Float (Float^[I, J]) :=
  solveUntilFinal (fun _ x => S x) 0 1 x0 (fun _ _ => 0)

/-! `Complex64^[I]` with real time `Float`: the Schrödinger equation `ψ' = -i H ψ`. No flat
storage, so the default error norm is `normwise`. -/

example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  solve (fun _ ψ => (⟨0, -1⟩ : Complex64) • H ψ) 0 1 ψ0 .dopri5 { rtol := 1e-8, atol := 1e-10 }
example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  solveFixed (fun _ ψ => (⟨0, -1⟩ : Complex64) • H ψ) 0 1 ψ0 100 .rk4
example (H : Complex64^[I] → Complex64^[I]) (ψ0 : Complex64^[I]) :
    FinalResult Float (Complex64^[I]) :=
  solveFinalInPlace (fun _ ψ dst => CopyInto.copyInto ((⟨0, -1⟩ : Complex64) • H ψ) dst) 0 1 ψ0
example (ψ ψ' e : Complex64^[I]) : Float := errorNorm {} ψ ψ' e
example (r : Result Float (Complex64^[I])) : Complex64^[I] := Result.eval r 0.5

/-! `ℝ^[I]`. -/

noncomputable example (f : ℝ → ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  solve f 0 1 x0

end Calls

end ODE

namespace ODE.Implicit

/-! ## ODE.Implicit: implicit methods on a general state `X` (Phase 5 replaces this section)

The generalized signatures of `stepImplicit`, `stepBDF2`, `solveImplicitFinalInPlace`,
`solveImplicitFixedFinalInPlace`, `solveImplicitFinal`, `solveImplicitFixedFinal`, `solveImplicit`,
`solveImplicitFixed`, the oracle type `StageSolver R X σ` (Q7) and its adapters `StageSolver.dense`
and `StageSolver.krylov` (`ODE/Implicit.lean`, `ODE/Types.lean`). `ImplicitMethod`,
`ImplicitTableau`, `ImplicitConfig`, `ImplicitStatus`, `ImplicitFinalResult` and `ImplicitResult`
are reused unchanged (the results are already generic in `X`); the method data
(`ImplicitMethod.order`, `stages`, `tableau?`, …) does not depend on the state. The algorithms are
those of the section *Algorithms of the solvers* of the module docstring of `ODE/Implicit.lean`
(steps, oracle reuse, Newton failures, step size, BDF, statuses and counts), with the changes below.

### Binders

`{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X]`, as the explicit solvers,
and `{σ : Type}` for the state of the oracle. The simplified Newton iteration needs nothing more:
the residual `ρ(z) = ∑ⱼ<ᵢ aᵢⱼ gⱼ + aᵢᵢ h f (t + cᵢ h) (x + z) - M z` is `axpy`s, `M` is applied
by the oracle, and the norms are the error norm. The oracle hides the components. The in-place
solvers take `[CopyInto X]` (s6) for their buffers, and so do the pure final-state solvers defined
from them; the pure `stepImplicit`, `stepBDF2`, `solveImplicit` and `solveImplicitFixed` do not
(a fresh buffer is `0 : X`).

### Error control (Q3, amended 2026-10-21)

The error norm is the argument `errNorm : ErrorNorm R X` of the adaptive solvers (the default is
that of the state type, `ErrorNorm.Default`: `wrms` at `R^[I]`, products and nested tensors,
`normwise` otherwise), with the tolerances `cfg.rtol`, `cfg.atol` of the `ImplicitConfig`; so
`ErrorNorm.eval` takes `rtol atol` as scalars (s6 changed it from a `Config R` argument for this).
It replaces the weighted RMS norm of the module docstring of `ODE/Implicit.lean` in three places:
* the **error test**: an attempt with error estimate `e` and result `x₁` is accepted iff
  `errNorm.eval cfg.rtol cfg.atol x x₁ e ≤ 1`;
* the **Newton norm**: `‖v‖ := errNorm.eval cfg.rtol cfg.atol x x v`, with the scale of the state at
  the start of the step (`atol + rtol |xₗ|`; for `wrms` the scale of the library today);
* the **initial step**, as `ODE.solve`.
At `R^[I]` the default is the weighted RMS norm, so the numbers of the existing implicit tests
(Phase 5 of the stiff plan) are those of today.

### The oracle `StageSolver R X σ` (Q7)

The fields of the library's `StageSolver R I σ` with `R^[I]` replaced by `X`; the **Tolerance**
paragraph now reads `rnorm (r - W δ) ≤ tol * rnorm r` in the norm of `X` (WRMS is not mentioned).
New finding: the contract names `rnorm` of `X`, while the Krylov adapter measures the residual with
the Hilbert norm of its `Inner R X`, `√⟪v, v⟫`. They agree at `R^[I]` and at products (the L2
`rnorm`) and at `Complex64^[I]` over `Float`; a state whose `RNorm` and `Inner` disagree would break
the contract (a review question: whether `krylov` should take `[RNorm X R]` and test with it).

### Adapter `StageSolver.dense`: on `X` with `[HasFlatRepr X Rs n]`

Chosen: the dense adapter works on any `X` with flat storage, `jac : R → X → R^[n, n]`, with the
LU on `Fin n`, flattened and unflattened around the factorization, `σ = R^[n, n] × Option (LU R
(Fin n))`. Reasons: a dense matrix needs an indexing of the components, and `HasFlatRepr` is exactly
that (class 2 of the module docstring), the same hypothesis as `ErrorNorm.wrms` and the
finite-difference Jacobians; it covers product states (a coupled position/velocity system with a
Jacobian) and `R^[I, J]`, which keeping `R^[I]` would exclude; `Complex64^[I]` has no `HasFlatRepr`
and a complex LU is out of scope, so it needs `krylov` (or a real-valued synonym). The price is the
type of `n`: `HasFlatRepr` of `R^[I]` has `n = nI * 1`, of `R^[I, J]` `nI * (nJ * 1)` and of a
product `nI * 1 + nJ * 1`, so at a generic `I` the Jacobian is typed `R^[nI * 1, nI * 1]`
(`R^[n, n]` at a numeral `n`, where `n * 1` reduces); see the examples. A review question: whether
NumLean should normalize `nI * 1` (or give `R^[I]` the flat length `nI`).

### Adapter `StageSolver.krylov`: on `X` with GMRES's binders

`[AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]` (the scalar of the Krylov space is `R`) and
`[CopyInto X]` for "a copy of `x`" (the state `R × X × R` is the frozen point and the last `hγ`).
Q4: the dimension is explicit, `maxIter : ℕ` has no default (`0 ↦ 10 n` needs an `n`); it is the
GMRES `KrylovConfig.maxIter` (an argument, not a default, so it precedes the defaulted ones).
-/

-- Phase 5 changes the docstring of `ImplicitConfig`: the sentence "A step is accepted when the
-- weighted RMS error norm (`errorNorm`, scale `atol + rtol |xᵢ|`) is `≤ 1`" becomes "A step is
-- accepted when the error norm (`ErrorNorm`) is `≤ 1`", and the `κ` field's "in the error norm"
-- stays.

open SciLeanReborn.ODE (ImplicitMethod ImplicitConfig ImplicitFinalResult ImplicitResult)

/-- The **stage-solver oracle**: a linear solver for `W = M - hγ J` with `J ≈ ∂f/∂x (t, x)` frozen
at a point `(t, x)`, threading a state `σ` (Jacobian, factorization, preconditioner). The mass
operator `M` (linear and invertible) and the Jacobian (or JVP) of `f` are part of the oracle, so
`M` has one source of truth: the solver applies `M` only through `applyMass`. The preparation is
split in two so that work is reused (Hairer–Wanner IV.8): `jacobian` at most once per step, kept
across steps while Newton converges fast (`ImplicitConfig.jacobianRate`); `factor` once per step
(per distinct `aᵢᵢ` of a general DIRK) and when `h` changes, so a dense adapter does one LU per
`(hγ, t, x)`, reused across stages and Newton iterations; `solve` once per Newton iteration.

**Ownership.** The state is used linearly: `jacobian` and `factor` consume the state they get
(the solver keeps no other reference), so the oracle may update it in place; `init` is the state
before the first call. `x` and `r` are borrowed (copy `x` to keep it). `dst` is a solver-owned
buffer whose entries on entry are not read (the initial guess is `0`); `solve` writes `δ` into it
and returns it, as does `applyMass`. `solve` and `applyMass` only read the state.

**Tolerance.** `solve st r tol dst` returns `δ` with `rnorm (r - W δ) ≤ tol * rnorm r`, a relative
residual in the norm of `X` (a forcing term, as `rtol` of `gmres`); a direct solver may ignore
`tol`. The solver passes `tol ≤ ImplicitConfig.linearRtol`.

**Status** (`LinearAlgebra.Status`): `converged` when the bound holds; `maxIter` when an
iterative oracle stopped early (`δ` is still used; the Newton rate test catches poor
corrections); `breakdown` when `W` is singular (`factor`) or the solve failed: a Newton failure,
the step is retried with a smaller `h`. -/
structure StageSolver (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (σ : Type) where
  /-- The state before the first `jacobian` call. -/
  init : σ
  /-- `applyMass v dst` writes `M v` into the solver-owned `dst` and returns it (the entries of
  `dst` on entry are not read; `v` is borrowed). `M` must be linear and invertible: the identity,
  an SPD FEM mass matrix or a lumped diagonal one. It is the only way the solvers apply `M`: in the
  Newton residual, in the recovery of the `gᵢ`, and in the error filter. -/
  applyMass : (v : X) → (dst : X) → X
  /-- `jacobian st t x` evaluates (or records, for a matrix-free oracle) the Jacobian
  `∂f/∂x (t, x)` into the state. A factorization in `st` is invalid afterwards. -/
  jacobian : (st : σ) → (t : R) → (x : X) → σ
  /-- `factor st hγ` prepares the solves with `W = M - hγ J` for the last Jacobian (dense: assembly
  and LU; Krylov: the preconditioner); status `converged` or `breakdown`. -/
  factor : (st : σ) → (hγ : R) → σ × SciLeanReborn.LinearAlgebra.Status
  /-- `solve st r tol dst` returns `δ ≈ W⁻¹ r`, written into `dst`, and its status, for the
  `W` of the last `factor`. -/
  solve : (st : σ) → (r : X) → (tol : R) → (dst : X) → X × SciLeanReborn.LinearAlgebra.Status

/-! ### One step -/

/-- One step of `method` from `(t, x)` with step `h` for `M x' = f t x`, with the oracle `oracle`
(started from `oracle.init`) and the Newton options of `cfg`; for `bdf` it is the BDF1 step,
backward Euler (the variable-step BDF2 step needs the history, kept by the solvers). Returns
`(res, η)`: `res` is the step as an `ImplicitFinalResult` (`t + h` and `x₁`, status `success`,
`steps = 1`; on failure `t` and `x` unchanged, status `newtonFailed` or `oracleFailed`,
`steps = 0`, `newtonFailures = 1`; `rejected = 0`: there is no error test here), and `η` the last
Newton rate estimate, to pass as `eta` to the next step (`eta = 1` for a first step).

`M` is applied only through `oracle.applyMass`: in the Newton residual, in the recovery of the
`gᵢ` and in the error filter. The oracle is an argument, not a field of `cfg`; Phase 5 marks the
Impl definition `@[specialize oracle]`. The stages, the update, the oracle calls, the simplified
Newton iteration, its tests and the counts are those of `ODE/Implicit.lean` (`stepImplicit`),
except that the Newton norm is `errNorm.eval cfg.rtol cfg.atol x x v` (section docstring, *Error
control*): the Newton stopping tests `ηₖ ‖Δₖ‖ ≤ cfg.kappa` and the rate `Θₖ = ‖Δₖ‖ / ‖Δₖ₋₁‖`
use it, and test 1, `‖Δₖ‖ ≤ machinePrec · ‖x + zₖ₊₁‖`, uses the same norm of the stage value. -/
def stepImplicit {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] {σ : Type} (f : R → X → X) (t h : R) (x : X) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {}) (eta : R := 1)
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) :
    ImplicitFinalResult R X × R :=
  sorry

/-- One variable-step BDF2 step from `x` at `t` with step `h`, ratio `ω = h / hₙ₋₁` and previous
value `xp` at `t - h / ω`: the stage `M z = γ h f (t + h) (x + z) + ω²/(1 + 2ω) M (x - xp)`,
`γ = (1 + ω)/(1 + 2ω)`, `M` applied only through `oracle.applyMass` (as in `stepImplicit`), by the
simplified Newton iteration of `stepImplicit` (its norm `errNorm`, rates, tests, failures and
counts) started from the predictor, `z⁰ = xpred - x`; `jacobian st t x` once and `factor st (h γ)`
once. Returns `(res, η)` as `stepImplicit`, with `res.x = x + z` on success. -/
def stepBDF2 {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    {σ : Type} (f : R → X → X) (t h ω : R) (xp x xpred : X) (oracle : StageSolver R X σ)
    (cfg : ImplicitConfig R := {}) (eta : R := 1)
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) :
    ImplicitFinalResult R X × R :=
  sorry

/-! ### Solvers -/

/-- Adaptive final-state solve of `M x' = f t x`, `x t0 = x0` from `t0` to `t1` (`t1 < t0`
integrates backwards), in place: `f t x dst` returns `f t x` written into the solver-owned buffer
`dst` (`CopyInto.copyInto`). `M` is applied only through `oracle.applyMass`, in the Newton
residual, in the recovery of the `gᵢ` and in the error filter. The buffers (the state, from the
consumed `x0`; per stage `zᵢ` and `gᵢ`; the Newton residual and increment; the error estimate; the
BDF history or the step-doubling results) are allocated once: memory `O(s · n)` plus the oracle's
state, whatever the number of steps. Steps, error estimates (step doubling for `theta`,
`backwardEuler`, `crankNicolson`; the filtered embedded estimate for `sdirk2`, `esdirk32`,
`esdirk43`, `customDIRK` with `bHat`; the predictor–corrector difference for `bdf`), step-size
control, initial step, Rannacher startup, Newton failures, Jacobian reuse, statuses and counts: the
module docstring of `ODE/Implicit.lean`, *Algorithms*, with the error test, the Newton norm and the
initial step in the error norm `errNorm` (section docstring). The oracle is an argument; the Impl
definition is `@[specialize oracle]` (Phase 5). -/
def solveImplicitFinalInPlace {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X]
    [SMul R X] [Axpy R X] [CopyInto X] {σ : Type} (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : ImplicitMethod R) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  sorry

/-- `steps` equal steps of `h = (t1 - t0) / steps` in place, buffers as in
`solveImplicitFinalInPlace`; no error estimate, so no error test, but the Newton norm is
`errNorm`. Each step is `stepImplicit` with the oracle reuse rules, `bdf` is BDF1 for the first
step and BDF2 with `ω = 1` after (if `maxOrder ≥ 2`), and Rannacher startup keeps the grid. A
Newton or oracle failure, after one retry with a fresh Jacobian if it was reused, stops at the last
node with `newtonFailed` or `oracleFailed`; otherwise the status is `success`. `steps = 0` returns
`x0` at `t0`. -/
def solveImplicitFixedFinalInPlace {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X]
    [SMul R X] [Axpy R X] [CopyInto X] {σ : Type} (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (steps : ℕ) (method : ImplicitMethod R) (oracle : StageSolver R X σ)
    (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  sorry

/-- Final-state adaptive solve for a pure `f`, defined from `solveImplicitFinalInPlace`
(which then ignores its buffers), so that their equality is definitional. -/
def solveImplicitFinal {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [CopyInto X] {σ : Type} (f : R → X → X) (t0 t1 : R) (x0 : X)
    (method : ImplicitMethod R) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  solveImplicitFinalInPlace (fun t x _ => f t x) t0 t1 x0 method oracle cfg errNorm

/-- Final-state fixed-step solve for a pure `f`, defined from
`solveImplicitFixedFinalInPlace`. `M` comes from `oracle.applyMass` (its `dst` is the buffer the
in-place solver passes). -/
def solveImplicitFixedFinal {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X]
    [SMul R X] [Axpy R X] [CopyInto X] {σ : Type} (f : R → X → X) (t0 t1 : R) (x0 : X)
    (steps : ℕ) (method : ImplicitMethod R) (oracle : StageSolver R X σ)
    (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  solveImplicitFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method oracle cfg errNorm

/-- Adaptive solve storing the accepted points: the same steps, status and counts as
`solveImplicitFinal`, with `ts` (`t0` first, `t1` last on success) and `xs` the states there.
There is no dense output in this plan (`x' = M⁻¹ f t x` would need an oracle solve per
evaluation). -/
def solveImplicit {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] {σ : Type} (f : R → X → X) (t0 t1 : R) (x0 : X) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitResult R X :=
  sorry

/-- Fixed-step solve storing every grid node `tₙ = t0 + n h` in `ts` and `xs` (not the Rannacher
half-step points): the same steps as `solveImplicitFixedFinal`; no dense output. -/
def solveImplicitFixed {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] {σ : Type} (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : ImplicitMethod R) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitResult R X :=
  sorry

/-! ### Oracle adapters -/

/-- The **dense** stage solver, on any state with flat storage `[HasFlatRepr X Rs n]` (section
docstring: the choice and its price). `jac t x` is the Jacobian `∂f/∂x (t, x)` in the flat
components, `R^[n, n]`; `mass v dst` writes `M v` into `dst` (in place, default: the identity),
which is also the oracle's `applyMass`, so `M` has one source of truth. The dense `M` is assembled
by applying `mass` to the unit vectors (`HasFlatRepr.fromVector`) once, at the first `factor`.
State: the last Jacobian, the assembled `M` and the factorization of the last `factor`.
`jacobian st t x` stores `jac t x` and drops the factorization. `factor st hγ` assembles
`W = M - hγ J` and factors it once by `LinearAlgebra.LU.factor` on `Fin n`: `converged` with the
factorization stored, or `breakdown` when `LU.factor` returns `none`, a zero pivot (exactly singular
`W` at `ℝ`, an exact `0` at `Float`; GAP(N18): the test should be `|pivot| ≤ machinePrec · ‖W‖`).
`solve st r tol dst` is `LinearAlgebra.LU.solve` on the stored factorization, between the flat
vector `HasFlatRepr.toVector r` and the result written back into `dst`, status `converged`; `tol`
is ignored (the solve is direct); without a factorization it returns `dst` unchanged with
`breakdown`. The factorization is reused by every stage and Newton iteration until the next
`jacobian` or `factor`. -/
def StageSolver.dense {R Rs : Type} [RealModelOps R Rs] {X : Type} {n : ℕ} [HasFlatRepr X Rs n]
    (jac : R → X → R^[n, n]) (mass : X → X → X := fun v _ => v) :
    StageSolver R X (R^[n, n] × Option (SciLeanReborn.LinearAlgebra.LU R (Fin n))) :=
  sorry

/-- The **Krylov** (matrix-free) stage solver, in place, on any `X` with the binders of GMRES
(`[Inner R X]`: the Krylov scalar is the real `R`). `jvp t x v dst` writes `J(t, x) v` into `dst`,
`mass v dst` writes `M v` (default: the identity; it is also the oracle's `applyMass`), and the
right preconditioner `prec t x hγ r z` writes `P r ≈ W⁻¹ r` into `z` (default: none). State: the
frozen point `(t, x)` (a copy of `x`, by `CopyInto.copyInto`) and the last `hγ`; `jacobian st t x`
records the point, `factor st hγ` records `hγ` and returns `converged` (nothing is factored; a
preconditioner that factors would do so here). `solve st r tol dst` is
`LinearAlgebra.gmresInPlace` with right preconditioning for `W δ = r`, `W v = M v - hγ J(t, x) v`
(one scratch vector), zero initial guess, `restart`, the iteration limit `maxIter` (explicit, no
default: Q4) and the **tolerance mapping** `rtol := tol`, `atol := 0`: GMRES stops at
`‖r - W δ‖ ≤ tol ‖r‖` in the Hilbert norm of `Inner R X`, which is the contract of
`StageSolver.solve` when it agrees with `rnorm` (section docstring). The forcing is therefore the
solver's `tol ≤ cfg.linearRtol`; an Eisenstat–Walker choice per Newton iteration would be a smaller
`tol` passed by the solver (a review question). GMRES's status (`converged`, `maxIter`,
`breakdown`) is returned as is. At `R^[I]`, `maxIter := 10 * nI` is the former default. -/
def StageSolver.krylov {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [Inner R X] [CopyInto X] (jvp : R → X → X → X → X) (maxIter : ℕ)
    (mass : X → X → X := fun v _ => v) (prec : R → X → R → X → X → X := fun _ _ _ r _ => r)
    (restart : ℕ := 20) : StageSolver R X (R × X × R) :=
  sorry

section Calls

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! `Float^[n]` with `.dense` and `.krylov`: the heat equation `u' = L u` (mass identity). -/

example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitFinalResult Float (Float^[3]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitResult Float (Float^[3]) :=
  solveImplicit f 0 1 x0 .sdirk2 (StageSolver.dense jac) { rtol := 1e-6, atol := 1e-9 }
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitResult Float (Float^[3]) :=
  solveImplicitFixed f 0 1 x0 100 .crankNicolson (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) : ImplicitFinalResult Float (Float^[3]) :=
  solveImplicitFixedFinal f 0 1 x0 100 (.bdf 2) (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (mass : Float^[3] → Float^[3] → Float^[3]) (x0 : Float^[3]) :
    ImplicitFinalResult Float (Float^[3]) :=
  solveImplicitFinal f 0 1 x0 .esdirk43 (StageSolver.dense jac mass)
    { rtol := 1e-8, atol := 1e-10 } ErrorNorm.normwise
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (x0 : Float^[3]) :
    ImplicitFinalResult Float (Float^[3]) × Float :=
  stepImplicit f 0 0.1 x0 .backwardEuler (StageSolver.dense jac)
example (f : Float → Float^[3] → Float^[3]) (jac : Float → Float^[3] → Float^[3, 3])
    (xp x xpred : Float^[3]) : ImplicitFinalResult Float (Float^[3]) × Float :=
  stepBDF2 f 0 0.1 1 xp x xpred (StageSolver.dense jac)
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n])
    (jvp : Float → Float^[n] → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    ImplicitFinalResult Float (Float^[n]) :=
  solveImplicitFinalInPlace rhs 0 1 u0 .sdirk2 (StageSolver.krylov jvp (10 * n))
example (n : ℕ) (f : Float → Float^[n] → Float^[n])
    (jvp : Float → Float^[n] → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    ImplicitResult Float (Float^[n]) :=
  solveImplicit f 0 1 u0 .sdirk2 (StageSolver.krylov jvp (10 * n) (restart := 30))
    { rtol := 1e-6, atol := 1e-9 }
example (n : ℕ) (rhs : Float → Float^[n] → Float^[n] → Float^[n])
    (jvp : Float → Float^[n] → Float^[n] → Float^[n] → Float^[n])
    (prec : Float → Float^[n] → Float → Float^[n] → Float^[n] → Float^[n]) (u0 : Float^[n]) :
    ImplicitFinalResult Float (Float^[n]) :=
  solveImplicitFixedFinalInPlace rhs 0 1 u0 100 .backwardEuler
    (StageSolver.krylov jvp (10 * n) (prec := prec))

/-! The oracle's types at a generic `I`: the flat length of `Float^[I]` is `nI * 1`, so the dense
Jacobian is typed `Float^[nI * 1, nI * 1]`. -/

example (f : Float → Float^[I] → Float^[I]) (jac : Float → Float^[I] → Float^[nI * 1, nI * 1])
    (x0 : Float^[I]) : ImplicitFinalResult Float (Float^[I]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.dense jac)
example (f : Float → Float^[I] → Float^[I])
    (jvp : Float → Float^[I] → Float^[I] → Float^[I] → Float^[I]) (x0 : Float^[I]) :
    ImplicitFinalResult Float (Float^[I]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.krylov jvp (10 * nI))

/-! `Float^[I] × Float^[J]`: a coupled system, `.krylov` (and `.dense`, whose flat length is
`nI * 1 + nJ * 1`). -/

example (f : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jvp : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J] →
      Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    ImplicitFinalResult Float (Float^[I] × Float^[J]) :=
  solveImplicitFinal f 0 1 x0 .sdirk2 (StageSolver.krylov jvp (10 * (nI + nJ)))
example (f : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jvp : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J] →
      Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    ImplicitResult Float (Float^[I] × Float^[J]) :=
  solveImplicit f 0 1 x0 .esdirk32 (StageSolver.krylov jvp (10 * (nI + nJ)))
example (f : Float → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jac : Float → Float^[I] × Float^[J] → Float^[nI * 1 + nJ * 1, nI * 1 + nJ * 1])
    (x0 : Float^[I] × Float^[J]) : ImplicitFinalResult Float (Float^[I] × Float^[J]) :=
  solveImplicitFinal f 0 1 x0 .backwardEuler (StageSolver.dense jac)

/-! `Complex64^[I]` over `Float`: `.krylov` only (no flat storage, so no `.dense`); the default
error norm is `normwise`. -/

example (f : Float → Complex64^[I] → Complex64^[I])
    (jvp : Float → Complex64^[I] → Complex64^[I] → Complex64^[I] → Complex64^[I])
    (x0 : Complex64^[I]) : ImplicitFinalResult Float (Complex64^[I]) :=
  solveImplicitFinal f 0 1 x0 .sdirk2 (StageSolver.krylov jvp (10 * nI))

end Calls

end ODE.Implicit

namespace RootFinding

/-! ## RootFinding: Newton–Krylov on a general `X` (Phase 5 replaces this section)

The generalized signatures of `newtonKrylovInPlace` and `newtonKrylov`
(`RootFinding/NewtonKrylov.lean`), with the contract of the library adapted to `X`. The library's
`NewtonKrylov.Config`, `NewtonKrylov.Status` and `NewtonKrylov.Result R X` are reused (the result is
already generic in `X`).

### Binders

`{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]`: the
Newton iteration needs `axpy` (`x⁺ = xₖ + λ s`, the residual `Fₖ + J s`) and the norm `rnorm` of `X`
for the residuals, the step tests and the line search; the inner solve is `gmresInPlace` with the
Krylov scalar the real `R` (`K := R`, so `[Inner R X]`, as `StageSolver.krylov`). The in-place
solver also takes `[CopyInto X]` (s6) for its buffers, and so does the pure `newtonKrylov`, which
is defined from it. As for `StageSolver.krylov`, the norm of the contract is `rnorm` while GMRES
stops in the Hilbert norm of `Inner R X`; they agree at `R^[I]`, products and `Complex64^[I]` over
`Float` (a review question: whether the two should be tied by a hypothesis).

### Iteration limit (Q4)

The rule "`innerMaxIter = 0` selects `gmres`'s default `10 * n`" of the library's
`NewtonKrylov.Config` needs a dimension, which a general `X` does not have. Following the Krylov
section: the rule is dropped (the inner limit is taken as given, `innerMaxIter = 0` makes the inner
solve fail with `innerSolveFailed`), the default `100` stays (it needs no dimension), and
`NewtonKrylov.Config.ofDim n` gives `{ innerMaxIter := 10 * n }`, the former `0`. Phase 5 changes
the `NewtonKrylov.Config` docstring and field accordingly.

### What stays at `R^[I]`

`newtonSystem` (`RootFinding/Basic.lean`): its Jacobian is a dense matrix `R^[I, I]` factored by
LU, which is coordinate-based by nature (the same reason as the dense stage solver); it stays
`R^[I]`, as do the scalar solvers (`R → R`). Nothing else of the RootFinding area depends on
`ValueSpace` or on a vector space structure.
-/

open SciLeanReborn.Roots
open SciLeanReborn.Skeleton.ODE (CopyInto)

/-- The configuration of today's default inner limit at dimension `n`: `innerMaxIter := 10 * n`
(the former rule `innerMaxIter = 0`). -/
def NewtonKrylov.Config.ofDim {R Rs : Type} [RealModelOps R Rs] (n : ℕ) :
    SciLeanReborn.Roots.NewtonKrylov.Config R :=
  { innerMaxIter := 10 * n }

/-- Newton–Krylov for `F x = 0`, in place, from `x0` (Brown–Saad inexact Newton with a
line search; Eisenstat–Walker, *Choosing the forcing terms in an inexact Newton method*, SIAM J.
Sci. Comput. 17 (1996) — the formulas below are from memory and unchecked against the paper).
`F x dst` returns `F x` written into the buffer `dst`, `jvp x v dst` returns `J(x) v` written
into `dst`, and the preconditioner `M r z` returns `M r` written into `z`, as for `gmresInPlace`;
the solver owns all buffers and allocates them once. `‖·‖` is `rnorm` of `X`, `ε` is
`machinePrec`, and `thr = max cfg.ftol (cfg.rtol * ‖F x0‖)`.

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
def newtonKrylovInPlace {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X] (F : X → X → X) (x0 : X)
    (jvp : Option (X → X → X → X) := none) (cfg : NewtonKrylov.Config R := {})
    (M : X → X → X := fun r _ => r) : NewtonKrylov.Result R X :=
  sorry

/-- Newton–Krylov for a pure `F`, `jvp x v = J(x) v` and preconditioner `M`, defined from
`newtonKrylovInPlace` (which then ignores its buffers), so that their equality is definitional
(`newtonKrylovInPlace_eq`). The algorithm, the counts and the finite-difference product for
`jvp = none` are those of `newtonKrylovInPlace`. -/
def newtonKrylov {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X] (F : X → X) (x0 : X)
    (jvp : Option (X → X → X) := none) (cfg : NewtonKrylov.Config R := {})
    (M : X → X := fun r => r) : NewtonKrylov.Result R X :=
  newtonKrylovInPlace (fun x _ => F x) x0 (jvp.map fun J x v _ => J x v) cfg (fun r _ => M r)

section Calls

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! `newtonSystem` stays at `R^[I]`. -/

example (fjac : Float^[2] → Float^[2] × Float^[2, 2]) (x0 : Float^[2]) :
    SciLeanReborn.Roots.Result (Float^[2]) :=
  SciLeanReborn.Roots.newtonSystem fjac x0

/-! `Float^[n]`: the shapes of the library docstring (the tests do not call `newtonKrylov`):
with a `jvp` or the finite-difference product, a configuration and a preconditioner, in place. -/

example (F : Float^[20] → Float^[20]) (x0 : Float^[20]) : NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylov F x0
example (F : Float^[20] → Float^[20]) (J : Float^[20] → Float^[20] → Float^[20])
    (x0 : Float^[20]) : NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylov F x0 (some J) { ftol := 1e-10, innerMaxIter := 200 }
example (F : Float^[20] → Float^[20]) (M : Float^[20] → Float^[20]) (x0 : Float^[20]) :
    NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylov F x0 none { NewtonKrylov.Config.ofDim 20 with ftol := 1e-10 } M
example (F : Float^[20] → Float^[20] → Float^[20])
    (jvp : Float^[20] → Float^[20] → Float^[20] → Float^[20]) (x0 : Float^[20]) :
    NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylovInPlace F x0 (some jvp) { rtol := 1e-8 } (fun r _ => r)
example (n : ℕ) (F : Float^[n] → Float^[n]) (x0 : Float^[n]) :
    NewtonKrylov.Result Float (Float^[n]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim n)

/-! `Float^[I] × Float^[J]`. -/

example (F : Float^[I] × Float^[J] → Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    NewtonKrylov.Result Float (Float^[I] × Float^[J]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim (nI + nJ))
example (F : Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jvp : Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J] →
      Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    NewtonKrylov.Result Float (Float^[I] × Float^[J]) :=
  newtonKrylovInPlace F x0 (some jvp) (NewtonKrylov.Config.ofDim (nI + nJ))

/-! `Float^[I, J]` and `Complex64^[I]` over `Float`. -/

example (F : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) :
    NewtonKrylov.Result Float (Float^[I, J]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim (nI * nJ))
example (F : Complex64^[I] → Complex64^[I]) (x0 : Complex64^[I]) :
    NewtonKrylov.Result Float (Complex64^[I]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim nI)

end Calls

end RootFinding

namespace FinDiff

/-! ## FinDiff: the Jacobian-vector product on general vector spaces (Phase 5 replaces this)

The generalized signatures of `Derivatives.jvp` and `Derivatives.jvpInPlace`
(`FiniteDifferences/Derivatives.lean`), for `f : X → Y` between two vector spaces; the contract is
rewritten in vector operations.

### Binders

`{R Rs} [RealModelOps R Rs]`, the domain `{X} [AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]`
(the shifted point `x + (oₗ h) • v` is `axpy`, and the automatic step needs `rnorm x` and
`rnorm v`) and the values `{Y} [AddGroupOps Y] [SMul R Y] [Axpy R Y]` (the quotient accumulates
`axpy wₗ (f xₗ)`). `jvpInPlace` also takes `[CopyInto X] [CopyInto Y]`: the shifted point `xs` is
`axpy (oₗ h) v (copyInto x xs)`, and the accumulator `dst` is started by `copyInto` of the first
term (a `0 • dst` would turn a `NaN` in `dst` into `NaN`). `Stencil R k` is unchanged.

### What stays at `R^[I]`

`gradient`, `jacobian`, `hessian`, the stencils (`Stencil`, `applyAt`), the grid operators
(`applyAxis`, `laplacian2D`, `toMatrix`, `tridiagonal`, `poisson1D`, `poisson2D`), the ENO/WENO
reconstruction (`wenoStep`), the scalar conservation laws (`advection`, `burgersMUSCL`, …) and the
compact schemes (`compactDerivative`) are component-wise by nature (they index entries `xᵢ`, grid
nodes or matrix entries) and stay as they are, at `R^[I]` and `R^[I, J]`. `derivative` is scalar.
`poisson1D` reaches `solveTridiagonal`, whose value type is the `Y^[n]` of Q5, unchanged.
-/

namespace Derivatives

open SciLeanReborn.FinDiff (Stencil)
open SciLeanReborn.Skeleton.ODE (CopyInto)

/-- The Jacobian-vector product `Df(x) v` of `f : X → Y`, by a directional difference with a
first-derivative stencil `s` (`s.derivative = 1`; default `forward1`): the derivative at `0` of
`t ↦ f (x + t v)` by `s`, `(∑ₗ wₗ f (x + (oₗ h) • v)) / h`, where `x + c • v` is `axpy c v x` and
the sum is accumulated by `axpy wₗ (f ·)` in the order of the offsets starting from `0`, then
scaled by `1 / h ^ s.derivative`. The step is `h = step`, or when that is `none` the automatic step
`machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖) / ‖v‖` with `‖·‖` the `rnorm` of `X` (for `forward1`
`√machinePrec · (1 + ‖x‖) / ‖v‖`), so that the argument moves by
`machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖)` whatever the length of `v`. `v = 0` (that is
`‖v‖ ≤ 0`) gives `0` without evaluating `f`. A zero offset reads `fx` when it is `some (f x)`, the
caller's known value of `f x`; with `none`, `f x` is evaluated once, and only if `0` is an offset.
So `forward1` costs one evaluation of `f` with `fx = some (f x)` and two without, and `central2`
two. The value is the same either way (bitwise at `Float`). -/
def jvp {R Rs : Type} [RealModelOps R Rs] {k : ℕ} {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [RNorm X R] {Y : Type} [AddGroupOps Y] [SMul R Y] [Axpy R Y] (f : X → Y)
    (x v : X) (s : Stencil R k := by exact SciLeanReborn.FinDiff.Stencil.forward1)
    (step : Option R := none) (fx : Option Y := none) : Y :=
  sorry

/-- `jvp` for an in-place `f`, destination-passing: `f y b` returns `f y` written into the buffer
`b`. The caller owns the buffers and passes them once: `xs` (the shifted point `x + (oₗ h) • v`,
`axpy (oₗ h) v (copyInto x xs)` at every offset), `fxb` (the destination of `f x`, used only if
`fx = none` and `0` is an offset), `w` (the destination of `f xs`) and `dst` (the accumulator, which
is returned as the result). Their contents on entry do not matter, and nothing is allocated but by
`f`, so that `newtonKrylovInPlace` allocates nothing per product. The value is that of `jvp`
(`jvpInPlace_eq`). -/
def jvpInPlace {R Rs : Type} [RealModelOps R Rs] {k : ℕ} {X : Type} [AddGroupOps X] [SMul R X]
    [Axpy R X] [RNorm X R] [CopyInto X] {Y : Type} [AddGroupOps Y] [SMul R Y] [Axpy R Y]
    [CopyInto Y] (f : X → Y → Y) (x v xs : X) (fxb w dst : Y)
    (s : Stencil R k := by exact SciLeanReborn.FinDiff.Stencil.forward1)
    (step : Option R := none) (fx : Option Y := none) : Y :=
  sorry

section Calls

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

open SciLeanReborn.FinDiff (Stencil)

/-! `Float^[n]`: `testJvp` (`jvpF : Float^[3] → Float^[2]`, its in-place form, the counted one). -/

example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] := jvp f x v
example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] :=
  jvp f x v Stencil.central2
example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] :=
  jvp f x v Stencil.forward1 (some 1e-6)
example (f : Float^[3] → Float^[2]) (x v : Float^[3]) : Float^[2] :=
  jvp f x v Stencil.forward1 none (some (f x))
example (f : Float^[3] → Float^[2] → Float^[2]) (x v xs : Float^[3]) (fxb w dst : Float^[2]) :
    Float^[2] :=
  jvpInPlace f x v xs fxb w dst Stencil.forward1 (some 1e-3)
example (f : Float^[3] → Float^[2] → Float^[2]) (x v xs : Float^[3]) (fxb w dst : Float^[2]) :
    Float^[2] :=
  jvpInPlace f x v xs fxb w dst

/-! `Float^[I] × Float^[J]`: the domain a product, the values in `Float^[J]` or a product. -/

example (f : Float^[I] × Float^[J] → Float^[J]) (x v : Float^[I] × Float^[J]) : Float^[J] :=
  jvp f x v
example (f : Float^[I] × Float^[J] → Float^[I] × Float^[J]) (x v : Float^[I] × Float^[J]) :
    Float^[I] × Float^[J] :=
  jvp f x v Stencil.central2
example (f : Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (x v xs : Float^[I] × Float^[J]) (fxb w dst : Float^[I] × Float^[J]) :
    Float^[I] × Float^[J] :=
  jvpInPlace f x v xs fxb w dst

/-! `Float^[I, J]` and `Complex64^[I]` over `Float` (a real directional derivative of a complex
function: the offsets and weights are real). -/

example (f : Float^[I, J] → Float^[I, J]) (x v : Float^[I, J]) : Float^[I, J] := jvp f x v
example (f : Complex64^[I] → Complex64^[I]) (x v : Complex64^[I]) : Complex64^[I] := jvp f x v
example (f : Complex64^[I] → Complex64^[I] → Complex64^[I]) (x v xs fxb w dst : Complex64^[I]) :
    Complex64^[I] :=
  jvpInPlace f x v xs fxb w dst Stencil.central2

end Calls

end Derivatives

end FinDiff

namespace Optim

/-! ## Optim: gradient descent and L-BFGS on a general `X` (Phase 6 replaces this section)

The generalized signature of `minimize` (`Optimization/Basic.lean`) for the two methods that need
only vector operations, and the split of the library's `Method`. `LineSearch R`, `Config R`,
`Status` and `Result R X` are reused unchanged (the result is already generic in `X`).

### Binders

`{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]`,
with the oracle `fg : X → R × X`, `fg x = (f x, ∇f x)`. The gradient `g` and the directions `d` live
in `X` (the Riesz representative of the derivative for the inner product of `Inner R X`); the line
search needs the slope `φ' 0 = ⟪g, d⟫` (`Inner R X`), the iterates are `axpy`s, and the tests use
the norm `rnorm` of `X`: `‖∇f‖ ≤ gtol` and `‖x' - x‖ ≤ xtol * (1 + ‖x'‖)` (the contract of
`minimize` below). There is no `CopyInto`: the oracle and the iterates are pure values. As for the
Krylov solvers, `rnorm` and the Hilbert norm of `Inner R X` are assumed to agree (at `R^[I]`,
products and
`Complex64^[I]` over `Float` they do), so that `‖g‖² = ⟪g, g⟫`.

### The split of `Method`

Today's `Method` has `gradientDescent`, `bfgs` and `lbfgs`. `bfgs` keeps a dense inverse-Hessian
approximation `H : R^[I, I]` (`O(n²)` memory, a matrix-vector product per step), which needs an
indexing of the components: it is coordinate-based by nature, like `newtonSystem`, and does not
generalize to a vector space `X` with only `axpy`, `inner` and `rnorm`. Recommended split:
* `Method R` of `minimize` on `X`: `gradientDescent ls | lbfgs memory ls` (below);
* `.bfgs` leaves `Method` and becomes its own entry point `minimizeBFGS` at `R^[I]`, with
  `ls := .strongWolfe` and the same `Config` and `Result`; its body is the library's `bfgs`.
Alternatives, for the questions:
* (b) keep `Method` with `.bfgs` and gate it by `[HasFlatRepr X Rs n]`: an inductive constructor
  cannot carry an instance condition, so either `minimize` takes `HasFlatRepr` for every method
  (which excludes `Complex64^[I]` and any state without flat storage, though it keeps one entry
  point) or `.bfgs` is rejected at run time on a state that cannot support it;
* (c) keep `minimize` as it is at `R^[I]` for all three methods and add a second `minimize` on `X`
  for the two (a twin, against the plan's no-twins rule).
The split changes existing call sites only for `.bfgs`: `Optim.minimize q x0 (.bfgs ls) cfg` becomes
`Optim.minimizeBFGS q x0 ls cfg` (`SciLeanRebornTests/Optimization.lean`: the `.bfgs` tests and
`Examples`); `.gradientDescent ls` and `.lbfgs memory ls` calls are unchanged.

### Unchanged

`minimizeNewton` (a dense Hessian `R^[I, I]` solved by LU), `nelderMead` (a simplex of coordinates,
the max norm of its diameter), `minimize1D` and `goldenSection` (scalar) stay at `R^[I]` and `R`;
examples below show them elaborating. `LineSearch`, `Config` and `Status` are unchanged.
-/

open SciLeanReborn.Optim (LineSearch Config Status Result)

/-- First-order methods for `minimize` on a general `X`: the library's `Method` without `bfgs`. -/
inductive Method (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Steepest descent. -/
  | gradientDescent (ls : LineSearch R := .backtracking)
  /-- Limited-memory BFGS keeping the last `memory` pairs (two-loop recursion). -/
  | lbfgs (memory : ℕ := 10) (ls : LineSearch R := .strongWolfe)

/-- The line search a method uses. -/
def Method.lineSearch {R Rs : Type} [RealModelOps R Rs] : Method R → LineSearch R
  | .gradientDescent ls | .lbfgs _ ls => ls

/-- Minimize `f` from `x0` with a first-order method. `fg x = (f x, ∇f x)`, `∇f x : X` the
gradient for the inner product of `Inner R X`. `‖·‖` is `rnorm` of `X`.

**Iteration.** At the iterate `x` with `(f, g) = fg x`: the direction is `d = -g` for
`gradientDescent`, and `d = -H g` by the L-BFGS two-loop recursion for `lbfgs`; the step `α` comes
from the line search on `φ α = f (x + α • d)` with the slope `φ' 0 = ⟪g, d⟫`, and the new point is
`x' = x + α • d` (`axpy`).
* *Line searches* (`LineSearch`), each trial computing `x + α • d` once and calling `fg` on it:
  `fixed α` accepts the step `α` without a test; `backtracking c₁ ρ` starts at `α = 1` and shrinks
  by `ρ` until the Armijo condition `φ α ≤ φ 0 + c₁ α φ' 0` (and `φ α ≤ φ 0`) holds; `strongWolfe c₁
  c₂` also asks `|φ' α| ≤ c₂ |φ' 0|`, `φ' α = ⟪∇f (x + α • d), d⟫` (bracketing and zoom,
  Nocedal–Wright 3.5, 3.6). If `φ' 0 ≥ 0` (not a descent direction) no trial is made and the
  search fails.
* *L-BFGS history.* A ring of `memory` slots of pairs `(s, y) = (x' - x, g' - g)`, held as
  `S Y : Array X` of size `memory` (slot `k` of each), with `ρ : Array R`, `ρₖ = 1 / ⟪sₖ, yₖ⟫`, the
  next slot to write `head`, the number of stored pairs `count ≤ memory`, and the scaling `γ`. After
  an accepted step with `sy = ⟪s, y⟫ > 0` the pair is stored in slot `head` (overwriting the oldest
  when full), `head ← (head + 1) % memory`, `count ← min (count + 1) memory`, `γ ← sy / ⟪y, y⟫`;
  a pair with `sy ≤ 0` is skipped (the memory is unchanged), which keeps `H` positive definite.
  The two-loop recursion is `q ← g`; from the newest pair to the oldest `αₖ ← ρₖ ⟪sₖ, q⟫`,
  `q ← q - αₖ yₖ`; `r ← γ q` (`γ = 1` before the first pair); from the oldest to the newest
  `β ← ρₖ ⟪yₖ, r⟫`, `r ← r + (αₖ - β) sₖ`; `d = -r`. With `memory = 0` (or before the first pair) it
  is steepest descent.

**Stopping.** Exit order of each pass: (1) `0 < gtol ∧ ‖g‖ ≤ gtol` gives `.converged`; (2) no
iteration left (`cfg.maxIter` accepted steps taken) gives `.maxIter`; (3) a failed line search
gives `.lineSearchFailed` and keeps the current point; (4) otherwise the step is accepted
(`iterations + 1`), and `.converged` follows if `0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or
`0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)`. The result is the current point with `f` from its stored
oracle output, `iterations` = accepted steps and `evals` = oracle calls (`1` plus all trials). -/
def minimize {R Rs : Type} [RealModelOps R Rs] {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
    [Inner R X] [RNorm X R] (fg : X → R × X) (x0 : X) (method : Method R := .lbfgs)
    (cfg : Config R := {}) : Result R X :=
  sorry

/-- BFGS with a dense inverse-Hessian approximation `H : R^[I, I]` (`O(n²)` memory) and the line
search `ls` (default strong Wolfe, which gives the positive curvature BFGS needs), at `R^[I]`: the
library's `Method.bfgs` as its own entry point (section docstring, *The split of `Method`*). The
direction is `d = -H g`; after an accepted step `H` gets the BFGS update with `s = x' - x`,
`y = g' - g`; the stopping rules, `Config` and `Result` are those of `minimize`. -/
def minimizeBFGS {R Rs : Type} [RealModelOps R Rs] {I : Type} {nI : ℕ} [IndexType I nI]
    (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (ls : LineSearch R := .strongWolfe)
    (cfg : Config R := {}) : Result R (R^[I]) :=
  SciLeanReborn.Impl.Optim.bfgs fg x0 ls cfg

section Calls

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! `Float^[n]`: the Rosenbrock calls of `Examples` and the tests (`testGradientDescent`,
`testBFGS`, `testLBFGS`). -/

example : Result Float (Float^[2]) := minimize Examples.rosenbrock ⊞[-1.2, 1.0]
example : Result Float (Float^[2]) :=
  minimize Examples.rosenbrock ⊞[-1.2, 1.0] (.gradientDescent (.backtracking (c₁ := 1e-4)))
    { gtol := 1e-6, maxIter := 10000 }
example (memory : ℕ) (ls : LineSearch Float) : Result Float (Float^[2]) :=
  minimize Examples.rosenbrock ⊞[-1.2, 1.0] (.lbfgs memory ls) { gtol := 1e-8 }
example (q : Float^[2] → Float × Float^[2]) (α : Float) : Result Float (Float^[2]) :=
  minimize q ⊞[-3.0, 4.0] (.gradientDescent (.fixed α)) { gtol := 0, maxIter := 25 }
example (q : Float^[2] → Float × Float^[2]) : Result Float (Float^[2]) :=
  minimize q ⊞[-3.0, 4.0] (.gradientDescent .backtracking) { gtol := 0, xtol := 1e-9 }
example (ls : LineSearch Float) : Result Float (Float^[2]) :=
  minimizeBFGS Examples.rosenbrock ⊞[-1.2, 1.0] ls { gtol := 1e-8 }
example (q : Float^[2] → Float × Float^[2]) : Result Float (Float^[2]) :=
  minimizeBFGS q ⊞[-3.0, 4.0] (.strongWolfe (c₂ := 1e-6)) { gtol := 1e-8 }
example (q : Float^[2] → Float × Float^[2]) : Result Float (Float^[2]) :=
  minimizeBFGS q ⊞[-3.0, 4.0]
/-- With the finite-difference gradient (`Examples.rosenbrockFD`). -/
example : Result Float (Float^[2]) :=
  minimize
    (fun x => ((Examples.rosenbrock x).1,
      SciLeanReborn.FinDiff.Derivatives.gradient (fun y => (Examples.rosenbrock y).1) x))
    ⊞[-1.2, 1.0] .lbfgs { gtol := 1e-5 }

/-! `Float^[I] × Float^[J]`: the quadratic `f (u, w) = ½ ‖u - a‖² + 2 ‖w - b‖²`. -/

section Quadratic

variable (a : Float^[I]) (b : Float^[J])

/-- The oracle `(f, ∇f)` of the quadratic at a product point. -/
def quadFG (p : Float^[I] × Float^[J]) : Float × (Float^[I] × Float^[J]) :=
  let u := p.1 - a
  let w := p.2 - b
  (0.5 * (RNorm.rnorm u * RNorm.rnorm u) + 2 * (RNorm.rnorm w * RNorm.rnorm w),
    (u, (4 : Float) • w))

example (x0 : Float^[I] × Float^[J]) : Result Float (Float^[I] × Float^[J]) :=
  minimize (quadFG a b) x0
example (x0 : Float^[I] × Float^[J]) : Result Float (Float^[I] × Float^[J]) :=
  minimize (quadFG a b) x0 (.gradientDescent (.fixed 0.2)) { gtol := 0, maxIter := 25 }
example (x0 : Float^[I] × Float^[J]) : Result Float (Float^[I] × Float^[J]) :=
  minimize (quadFG a b) x0 (.lbfgs 5 (.strongWolfe (c₂ := 0.5))) { gtol := 1e-10 }

end Quadratic

/-! `Float^[I, J]` and `Complex64^[I]` over `Float` (the real part of the Hermitian product). -/

example (fg : Float^[I, J] → Float × Float^[I, J]) (x0 : Float^[I, J]) :
    Result Float (Float^[I, J]) :=
  minimize fg x0 (.lbfgs 10)
example (fg : Complex64^[I] → Float × Complex64^[I]) (x0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  minimize fg x0 (.gradientDescent .backtracking)

/-! Unchanged: `minimizeNewton`, `nelderMead` at `R^[I]`; `minimize1D`, `goldenSection` at `R`. -/

example (fgh : Float^[2] → Float × Float^[2] × Float^[2, 2]) :
    Result Float (Float^[2]) :=
  SciLeanReborn.Optim.minimizeNewton fgh ⊞[-1.2, 1.0] .backtracking {}
example : Result Float (Float^[2]) :=
  SciLeanReborn.Optim.nelderMead (fun x => (Examples.rosenbrock x).1) ⊞[-1.2, 1.0]
example : Result Float Float :=
  SciLeanReborn.Optim.minimize1D (fun x : Float => (x - 1) * (x - 1) + Float.sin x) 0 3
example : Result Float Float :=
  SciLeanReborn.Optim.goldenSection (fun x : Float => (x - 1) * (x - 1)) 0 3

end Calls

end Optim

end SciLeanReborn.Skeleton
