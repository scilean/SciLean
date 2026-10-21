import SciLeanReborn

/-!
# Generalization review skeleton

The generalized public API of SciLeanReborn under review (generalization plan, Phase 1; owner's
decision (b), 2026-10-21): one section per area, with `sorry` bodies. The library keeps its working,
proved `R^[I]` entry points. Phases 2–6 replace each library entry point in place with the reviewed
signature (no twins) and delete its section from this module.

## Binder conventions

From NumLean's `Interfaces/Algebra/README.md` ("Vector spaces"); one mixin per operation used, no
bundle:
* ODE: `{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]`;
* Krylov: `{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`.

## The three classes of entry points

1. General `X`: only the mixins above (Quadrature values, ODE states, Krylov vectors).
2. `X` with `HasFlatRepr X Ks n`: needs flat storage (`Y^[n]` tables of interpolation and
   `solveTridiagonal`, the component-wise WRMS error norm, finite-difference Jacobians).
3. Stays `R^[I]`: genuinely coordinate-based (dense matrices, root finding in `R^[n]`, …).

## Map of the sections that later steps fill

* `Instances` and `Values` (this step; `Values` is generalized in the library by phase-1/s1, Phase 3
  does its Spec and tests);
* `LinearAlgebra` (Phase 2), `Values` Spec (Phase 3), `ODE` (Phase 4);
* `ODE.Implicit`, `RootFinding`, `FinDiff` (Phase 5), `Optim` (Phase 6).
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

end SciLeanReborn.Skeleton
