# SciLean: design

Written 2026-10-03. Status: the design reference of the library. §2.1 (layout) and §4 (core
abstractions) are superseded: there is no shared solver vocabulary, and the layout is the one in
`README.md`. §3 describes the built state and value types; the algorithm sections (§5), the
performance notes (§8) and the NumLean gaps (§12) are current.

SciLean is the "SciPy, but verified" layer of the vision in
`~/Documents/MyLeanBlog/Blog/Posts/VisionForSciLean.lean`: basic numerical algorithms
(quadrature, interpolation, ODE solvers, root finding, optimization, and the small amount of dense
linear algebra they need), each with a **mathematical specification** on Mathlib types and a
**fast implementation** on NumLean, connected by proved theorems. The five areas share one set of
core abstractions so that they compose: implicit ODE steps call the nonlinear solver, dense output
is an interpolant, quadrature integrates interpolants and ODE solutions, optimizers use line
searches built from interpolation and bracketing, and every solver reports its result the same
way.

Contents

1. Principles
2. Layering: math, algorithm spec, implementation, and the theorems between them
3. Scalars, states and values
4. Core abstractions (with signatures)
5. The areas (with signatures): linear solves, root finding, interpolation and domains,
   quadrature, ODEs, optimization
6. How the areas use each other
7. Automatic differentiation
8. Performance strategy
9. What is proved, what is tested, and why
10. Relation to Julia/SciPy libraries and to legacy SciLean
11. Open design questions (with recommendations)
12. NumLean gaps

---

## 1. Principles

From the vision post, made operational:

- **State the meaning first.** Every algorithm has a mathematical target (an integral, a root, a
  minimizer, the solution of an IVP, the function being interpolated) stated with Mathlib
  (`intervalIntegral`, `HasDerivAt`, `IsMinOn`, `Lagrange.interpolate`, …), and a clean
  algorithm specification. The implementation is proved to compute the algorithm
  specification, and the specification is proved to approximate the target.
- **Engineering does not change the mathematics.** Logging, early stopping, residual tracking,
  absolute/relative error estimates, buffers and callbacks live in the implementation. One
  generic driver theorem says that whatever the callbacks and stopping rules do, the returned
  state is an iterate of the specified step (§4.4). So the proofs about the mathematics are not
  obscured by the engineering, and the engineering needs to be proved only once.
- **Canonical domains plus transport.** Interpolation and quadrature are developed on canonical
  domains (reference interval, integer grid) and transported to physical domains by maps
  (affine, monotone piecewise linear, rational maps for infinite intervals) with change-of-variables
  theorems (§5.3).
- **One way to report results.** Shared `Tol`, `Retcode`, `Stats`, `Iteration`, callbacks and
  traces. A user who learned one solver knows the others.
- **Fast by construction, not by afterthought.** Allocation-free inner loops (`for_all_fast`),
  in-place updates of uniquely owned tensors, batched BLAS-level operations, constants hoisted
  out of loops; measured with compiled executables (§8). Lessons of the FMM project
  (`~/Documents/FastMultipoleMethod/PERFORMANCE.md`) are binding.
- **Ready for AD.** Generic scalars `{R : Type}`, derivatives as explicit oracles with stated
  laws, so NumLeanAD can later fill the oracles and differentiate through the solvers (§7).
- **Small scope per area, but complete vertical slices.** Each area ships few methods, each with
  spec, implementation, transfer theorem and tests, rather than many unverified methods.

## 2. Layering

Three layers per algorithm, following the decision recorded in
`PersonalManager/projects/NumLean.md` (2026-09-30): specs are hand-written on Mathlib types;
container-polymorphic programs are rejected; per-operation commuting lemmas make `impl = spec`
provable by `unfold; simp [transfer lemmas]`; imperative code needs a functional spec and `mvcgen`
proofs.

| Layer | What | Types | Example (backward Euler) |
|---|---|---|---|
| L1 math | the object approximated, and approximation theorems | Mathlib: `ℝ`, normed spaces `E`, `EuclideanSpace ℝ (Fin n)`, `Matrix` | `IsODESolution f t₀ x₀ x`; global error `O(h)` |
| L2 algorithm spec | the clean algorithm: pure step functions, fixed iteration counts, exact arithmetic | Mathlib types, noncomputable allowed | `backwardEulerStepSpec f t h x := the fixed point of y ↦ x + h • f (t+h) y` |
| L3 implementation | NumLean code: generic scalar `R`, tensors, buffers, tolerances, `Retcode`, `Stats`, callbacks | `{R : Type} [RealModelOps R Rs]`, `Tensor R I` | `ODE.solve prob (BackwardEuler.mk newton) opts` |

Theorems:

- **L3 → L2 (transfer).** The implementation instantiated at `R = ℝ` computes the L2 spec.
  Two kinds:
  - *structural*: the algorithm only uses `+`, `•`, `0`, norms on the state; at `ℝ`, NumLean's
    `Tensor ℝ I` carries Mathlib's `NormedAddCommGroup`/`NormedSpace ℝ` instances whose
    operations are NumLean's (checked: `x + y` via `AddCommGroup` is `rfl` to NumLean's `x + y`).
    Then the L2 spec, stated for an abstract normed space `E`, is instantiated at
    `E := Tensor ℝ I` directly; the proof is unfolding plus the lemmas for fused operations
    (`axpy`, `lincomb`). No coordinate equivalence is needed.
  - *coordinate*: the algorithm uses components, inner products, matrices (LU, gradients,
    Jacobians). Transport through `Tensor.euclideanEquiv : Tensor ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin nI)`
    and `Tensor.matrixEquiv`, with a `@[scilean_transfer]` simp set of per-operation commuting
    lemmas (`euclideanEquiv_matVecMul` exists in NumLean; `rnorm`, `dot`, `axpy`, `ofFn`,
    `getElem` lemmas are added here, see gap N2).
- **Driver theorem.** `Iteration.run`/`runM` return `step^[k] s₀` with `k` the reported iteration
  count, for every monad and callback (§4.4). With the transfer of `step`, the returned state is
  `stepSpec^[k] s₀` at `ℝ`.
- **L2 → L1 (mathematics).** Convergence orders, exactness degrees, bracket invariants, descent
  conditions, under stated hypotheses (smoothness, Lipschitz constants).
- Float behaviour (rounding, overflow) was out of scope until NumLean's rounding laws
  (`LawfulRoundingROps`, NumLean `5c09e15`); rounding error bounds are now a statement category of
  their own (§2.2), proved where feasible, tested otherwise.

**Two layers for imperative code.** Hot kernels written with `for_all_fast`, in-place `set`, or
tail recursion (LU, tridiagonal solve, RK stage combination) get a functional spec in L3 itself
(a fold or a `Tensor.ofFn` formula) proved by `mvcgen`/fold lemmas, and the functional spec is
transferred to L2. NumLean's `for_all_fast` loops have `_eq_foldl` lemmas
(`forAllInRcoNatLoop_eq_foldl`; gap N12 is closed).

### 2.1 Directory layout and naming

```
SciLean/
  Core/          Scalar, VecOps, Value, Tol, Retcode, Iteration, Algorithm, Oracle, Real, Transfer
  Core/Spec/     Tol, Iteration (driver theorems), Oracle (Lawful predicates)
  LinearAlgebra/ Dense LU, triangular, tridiagonal (+ Spec/, Transfer/)
  Domain/        reference domains and maps (+ Spec/)
  RootFinding/   Bracketing (bisection, Brent), Newton, secant, NewtonSystem (+ Spec/, Transfer/)
  Interpolation/ Linear, Hermite, Spline, Barycentric, Grid (tensor product) (+ Spec/, Transfer/)
  Quadrature/    Rule, Gauss–Legendre, Gauss–Kronrod, adaptive (+ Spec/, Transfer/)
  ODE/           Problem, Tableau, ExplicitRK, StepControl, DenseOutput, Implicit, Events,
                 Sensitivity (+ Spec/, Transfer/)
  Optimization/  LineSearch, Univariate, GradientDescent, BFGS, LBFGS, Newton, NelderMead
                 (+ Spec/, Transfer/)
  Examples/      end-to-end examples (parameter fitting)
SciLeanTests/   compile-time tests (one module per area), Main.lean (run-time), Bench.lean
```

- `…/Spec/*.lean` import only Mathlib and other `Spec` modules (no NumLean): the mathematics is
  independent of the implementation. `…/Transfer/*.lean` import both and hold the `impl = spec`
  theorems at `ℝ`.
- Implementation definitions: plain names in `SciLean.<Area>` (`ODE.rkStep`). L2 specs:
  same name with suffix `Spec` (`ODE.rkStepSpec`). Transfer theorems: `<impl>_eq_<spec>`
  (`rkStep_eq_rkStepSpec`). Math theorems: descriptive (`rkStepSpec_globalError_le`).
- Hard theorems not proved yet are stated as **named `Prop` definitions** (`def NewtonKantorovich
  : Prop := …`) with a docstring saying "stated, not proved"; never as `sorry`/`axiom`.
- Module system: library files start with `module`, `public import …`, `@[expose] public section`
  (NumLean's convention). Test files are ordinary (non-module) files, so `#eval`/`#guard_msgs`
  work without `meta import`.

### 2.2 Statement categories per topic (convention, 2026-10-22)

Agreed with the owner on 2026-10-22; the Quadrature `Composite` topic is laid out this way as the
pilot. The pilot is done (Phases 1–2 of the slice plan: all six categories plus the problem's
sensitivity, everything proved); its report is in `## Report` of `ai/notes/quadrature_slice_plan.md`.
The first use is a vertical slice on one topic, composite
fixed-rule quadrature (`composite` of a `Rule` on `m` subintervals, rules as data with an "exact up
to degree d" hypothesis; adaptive integration and Gauss–Legendre node computation are out of
scope). Other topics adopt the layout only after the slice has been reviewed, and then one topic at
a time, never as a repository-wide reorganization.

Established by the pilot:

- The problem's sensitivity is an area-level file (`Quadrature/IntegralSensitivity.lean`), cited by
  `CompositeStability`.
- The rounding proofs are in `Internal/Spec/<Topic>Rounding.lean`; in the pilot they were 1443 lines
  (+65 for the N28 class) against 187 public lines.
- Rounding statements need a finiteness hypothesis on intermediate values (`Rule.CompositeFinite`),
  because NumLean's model does not propagate finiteness through `/` or a user function, plus
  smallness hypotheses (`gamma` validity, `η ≤ u`).
- The exact-arithmetic corollary of the rounding bound (`Rule.composite_rounding_eq_of_exact`) needs
  hypotheses that the Spec statement does not, so the ℝ Spec is not subsumed.
- The cross-category headline (convergence + rule data + rounding) is in `<Topic>Rounding`.
- Category files also hold the definitions their statements use (`Rule.ExactToDegree`, `Rule.toReal`,
  `Rule.CompositeFinite`).

Entry points stay in `<Area>/Basic.lean` (or the topic pair of a large area, §2.1). Per topic, the
statements are split by kind into separate public files `<Topic>Spec.lean`, `<Topic>Consistency.lean`,
`<Topic>Stability.lean`, `<Topic>Convergence.lean`, `<Topic>Rounding.lean`, each created only when the
topic has such statements. A topic has no `<Topic>.lean` of its own: the Quadrature `Composite*` files
have `Rule.apply`/`Rule.composite` in `Quadrature/Basic.lean`, and `Adaptive*.lean` will follow for
`integrate` (owner, PR 17 review):

| File | Statements |
|---|---|
| `Basic.lean` (no `Topic.lean`) | entry points (`def`s calling `Internal/Impl/`) |
| `TopicSpec.lean` | exact semantics at `ℝ`: what the algorithm computes, termination, a-posteriori certificates. Kept even where `TopicRounding` at `u = η = 0` would imply it: it is the readable statement, and rounding proofs may lag behind for a long time |
| `TopicConsistency.lean` | local truncation error, order conditions, exactness degrees |
| `TopicStability.lean` | zero-/A-stability, growth of perturbations |
| `TopicConvergence.lean` | global error orders, iteration rates |
| `TopicRounding.lean` | error bounds generic over NumLean's `LawfulRounding*Ops` classes (`unitRoundoff`, `underflowBound`); `Float`/`Float32` through their instances, `ℝ` as `u = η = 0`; elementary functions through `ElementaryFnAccuracy` (or the evaluation error of a user function as a hypothesis) |

- **Sensitivity** (conditioning) is a property of the *problem*, not of a solver: it is stated once,
  in the problem's topic (e.g. the integral's sensitivity to `f`), and the solver files cite it.
- Proofs stay under `Internal/` as before (§2.1, README); the public files hold statements and
  one-line delegations.
- Statements in all categories follow the project's readability rules (named binders, shared
  binders in `variable`, `let`-named constants).
- Norms in these categories are Mathlib's `‖·‖` in the public statements, with the Theory stated for a
  continuous seminorm so that it can be generalized (for example to the L2 `rnorm` on products)
  later. `rnorm` appears only where the algorithm computes it.

## 3. Scalars, states and values

**Scalar.** Every implementation is generic in
`{R : Type} {Rs : Type} [RealModelOps R Rs]` (no universe polymorphism; required by
NumLeanAD and by `Nat`-indexed loops). It runs at `R = Float` (`RealModelOps Float64
Float64Vector`, `Float64 = Float`) and is proved at `R = ℝ`. NumLean provides the `ℝ` model
(`RealModelOps ℝ`, `LawfulRealModel ℝ`; gap N1, fixed upstream in NumLean `ad1570b`).

Scalar helpers (`LinearAlgebra/Impl/Scalar.lean`), written when NumLean lacked a fast generic
comparison (gap N3, fixed upstream in `ad1570b`) and for gaps N4–N6:

```lean
@[inline] def rle (a b : R) : Bool :=   -- fast `a ≤ b` (gap N3: generic `≤` costs ~200 ns)
  @decide (RCOps.le (R := R) (K := R) a b) (RCOps.decLe (R := R) (K := R) a b)
@[inline] def rlt (a b : R) : Bool := …
@[inline] def rabs (a : R) : R := if rlt a 0 then -a else a
@[inline] def rmax (a b : R) : R := if rlt a b then b else a
@[inline] def rmin (a b : R) : R := if rlt b a then b else a
@[inline] def rsign (a : R) : R := …                  -- -1, 0, 1
@[simp] theorem rle_eq (a b : R) : rle a b = decide (a ≤ b) := rfl
```

Literals (the mechanism is item 2 of `SciLean/Basic.lean`: NumLean scalars have `RatCast`,
and Mathlib's `NNRatCast.toOfScientific` serves generic scalars; `Float` and `ℝ` keep their own
`OfScientific`). The original analysis follows, kept for the reasons: `Float` constants (Gauss–Kronrod nodes, Butcher coefficients, default tolerances) must
be written generically. `OfScientific R` is missing (gap N4) and `RatCast Float` is not correctly
rounded (`num.toInt64.toFloat / den.toFloat`: 1 ulp off for 17-digit constants, wraps around for
numerators ≥ 2⁶³; probed). Decision: a scoped low-priority instance
`SciLean.Literals.instOfScientific [RatCast R] : OfScientific R` (via `ℚ`) so that `1e-8 : R`
works in generic code; constants are written with at most 17 significant digits and hoisted out of
loops (precomputed tables built once per solve). At `ℝ` a simp lemma rewrites the literal to
Mathlib's `OfScientific ℝ` value (both are the rational cast).

**States and values are general vector spaces.** ODE states, unknowns of nonlinear systems,
optimization variables, Krylov vectors, integrands and interpolated data live in a type `X` (`Y`
for values) that is only required to carry the operations the algorithm uses. NumLean's mixins
provide them, one per operation (Binding decision 2): `[AddGroupOps X]`, `[SMul R X]`,
`[Axpy R X]`, `[Inner K X]`, `[RNorm X R]` where a norm is taken, and the local `[CopyInto X]`
(`SciLean/Basic.lean`, gap N20) for the in-place forms. There is no bundle class: one
bundling a norm derived from a Mathlib structure would be a non-defeq diamond with the one derived
from the operations (gap N16). Instances: `R`, `R^[I]`, nested tensors, products (with the L2
`rnorm` and `Inner`, not Mathlib's max norm), and `Complex64^[I]` over `Float` with real time. The
scalar `K` of a Krylov inner product is not determined by `X`, so a call names it,
`cg (K := Float) A b x0 cfg` (settled 2). The error test of the adaptive ODE solvers is a trailing
argument `errNorm : ErrorNorm R X`: `ErrorNorm.wrms` (SciPy's, the default wherever `HasFlatRepr`
exists) or `ErrorNorm.normwise` (`rnorm`, any `X`; unscaled L2, `√n` times the RMS one). `wrms` is the
default only for flat storage: a state without it (`Complex64^[I]`) passes `errNorm := ErrorNorm.normwise`
explicitly, there is no fallback (settled 3, revised by settled 11).

**Component-wise escape hatches** (Binding decision 3). Algorithms that need components keep a
narrower type, and say so in the signature:
- stays at `R^[I]`: dense LU/QR/Schur/SVD, `newtonSystem`, `minimizeNewton`, `nelderMead`,
  `minimizeBFGS`, the finite-difference gradient, Jacobian and Hessian, stencils and grid
  operators;
- `X` with `[HasFlatRepr X Rs n]`: `ErrorNorm.wrms`, `StageSolver.dense`;
- `[HasDefaultFlatRepr Y Ks]` for the `Y^[n]` tables: interpolation and tridiagonal solves (a
  product value is passed as two tables; gaps N21, N22);
- user-supplied linear-solve oracles: `StageSolver` (`.krylov` is the matrix-free one).

The full list is the plan's Inventory table (`ai/notes/scilean_reborn_generalization_plan.md`).

**Specifications** are stated at `ℝ` on a generic `X` (settled 1) at one of three levels of instance
arguments, one `section` with `variable` each (the table is in the module docstring of
`SciLean/Basic.lean`): NumLean operations only; `AddCommGroup`/`Module ℝ`/`Axpy`/`LawfulAxpy`
with `[RNorm X ℝ] [LawfulRNorm X]` for error bounds; `NormedAddCommGroup`/`NormedSpace ℝ`/`Inner`/
`AdjointSpace`/`Axpy`/`LawfulAxpy` for the Krylov and optimization rates, with `norm₂`. The norm laws
are the instance arguments `LawfulRNorm X` and `LawfulRNormInner ℝ X` (N24), not hypotheses; never
Mathlib's `‖·‖`, which is the max norm on a product. `ℝ^[I]` is an instance of every
statement. `Theory/` stays Mathlib-only; it is reached through `WithLp 2 X` inside `Internal/Spec`
only.

**Storage of collections.** `Y^[n]` (`Tensor Y (Fin n)`): NumLean packs nested tensors flat
(`HasFlatRepr (Tensor X I) Ks (nI * nX)`), so scalar and vector data share one representation;
or `Array X` where the elements are general states: the Krylov bases and the L-BFGS history.

The earlier design had a local class `ValueOps Y R` for values (Q9, below); the mixins replaced it.

## 4. Core abstractions

### 4.1 Tolerances

One notion everywhere: accept an error `err` relative to a scale `s` when
`err ≤ abs + rel · s` (sum, as in Hairer–Nørsett–Wanner and DifferentialEquations.jl; QuadGK uses
`max(atol, rtol·s)`, which differs by at most a factor 2; open question Q7).

```lean
structure Tol (R : Type) where
  abs : R
  rel : R

namespace Tol
@[inline] def bound (t : Tol R) (scale : R) : R := t.abs + t.rel * scale
@[inline] def accepts (t : Tol R) (err scale : R) : Bool := rle err (t.bound scale)
/-- The meaning, over `ℝ`. -/
def Accepts (t : Tol ℝ) (err scale : ℝ) : Prop := err ≤ t.abs + t.rel * scale
theorem accepts_iff (t : Tol ℝ) (err scale : ℝ) : t.accepts err scale = true ↔ t.Accepts err scale
end Tol

/-- Weighted RMS norm of an error vector `e` for the states `u`, `v` (Hairer II.4):
`√(1/n · ∑ᵢ (eᵢ / (abs + rel · max |uᵢ| |vᵢ|))²)`. Used by ODE step control and by Newton inside
implicit ODE steps. -/
def wrmsNorm (t : Tol R) (e u v : Tensor R I) : R
noncomputable def wrmsNormSpec (t : Tol ℝ) (e u v : Fin n → ℝ) : ℝ
```

Per-area options name their tolerances by what they measure, all of type `Tol R`:
`QuadOptions.tol` (integral), `ZeroOptions.xtol`/`ftol`, `ODEOptions.tol` (local error per step),
`OptimOptions.xtol`/`ftol`/`gtol` (Optim.jl's `x_abstol/x_reltol`, … folded pairwise).

**Spec meaning of tolerances and error estimates.** A tolerance is a stopping rule on a
*computed estimate*; it is never a theorem about the true error. Three levels, kept apart in
names and docstrings:

1. `errEst` (computed, in every solution): heuristic; the only theorem is conditional, e.g.
   "if the estimator is reliable on every segment, the true error is ≤ `errEst`"
   (`Quadrature.integral_sub_le_of_reliable`).
2. `…Bound` (proved a priori bounds, L1): need hypotheses on derivatives
   (`|∫f − G_n f| ≤ c_n (b−a)^{2n+1} sup|f^{(2n)}|`, global ODE error `≤ C h^p`).
3. Certified a posteriori bounds (intervals): out of scope.

### 4.2 Return codes and statistics

One return code type shared by all areas (as SciML's `ReturnCode`):

```lean
inductive Retcode where
  | success            -- converged to the requested tolerance
  | finished           -- ran to completion without a convergence test (fixed-step ODE, fixed rule)
  | maxIters           -- iteration limit reached
  | maxEvals           -- function-evaluation limit reached
  | stalled            -- no progress (step or change below machine precision), tolerance not met
  | nonFinite          -- NaN/Inf detected (needs gap N5)
  | singular           -- singular matrix / zero derivative / zero pivot
  | noBracket          -- f(a), f(b) do not have opposite signs
  | lineSearchFailed
  | stepTooSmall       -- ODE: dt < dtMin
  | terminated         -- stopped by a callback
  | failure (msg : String)
  deriving Repr, BEq, Inhabited

def Retcode.isSuccess : Retcode → Bool   -- success or finished

structure Stats where
  iters : ℕ := 0
  fEvals : ℕ := 0        -- function / RHS evaluations
  gEvals : ℕ := 0        -- derivatives / gradients
  jEvals : ℕ := 0        -- Jacobians
  hEvals : ℕ := 0        -- Hessians or Hessian-vector products
  linSolves : ℕ := 0
  factorizations : ℕ := 0
  accepted : ℕ := 0      -- accepted steps / segments
  rejected : ℕ := 0
  deriving Repr, Inhabited
instance : Add Stats      -- inner solvers' stats are added to the outer ones
```

### 4.3 Function oracles (derivatives as explicit data)

Derivatives are explicit arguments, packaged with the function, with a law stated at `ℝ`. Methods
that need a derivative take the structure that has it, so the requirement is in the type.

```lean
/-- Scalar function with derivative: `fdf x = (f x, f' x)`. -/
structure DiffFn (R : Type) where
  f : R → R
  fdf : R → R × R

/-- `F : Tensor R I → Tensor R J`. -/
structure VecFn (R I J : Type) [IndexType I nI] [IndexType J nJ] where
  f : Tensor R I → Tensor R J
/-- With dense Jacobian `fjac x = (F x, ∂F x)`, `∂F x : Tensor R (J × I)`. -/
structure JacFn (R I J) extends VecFn R I J where
  fjac : Tensor R I → Tensor R J × Tensor R (J × I)

structure Objective (R I) where
  f : Tensor R I → R
structure DiffObjective (R I) extends Objective R I where
  fg : Tensor R I → R × Tensor R I               -- value and gradient
structure HessObjective (R I) extends DiffObjective R I where
  hess : Tensor R I → Tensor R (I × I)            -- dense Hessian (Newton)
```

Laws (`Core/Spec/Oracle.lean`, at `ℝ`, `toE := Tensor.euclideanEquiv`):

```lean
def DiffFn.Lawful (F : DiffFn ℝ) : Prop :=
  ∀ x, (F.fdf x).1 = F.f x ∧ HasDerivAt F.f (F.fdf x).2 x
def JacFn.Lawful (F : JacFn ℝ I J) : Prop :=
  ∀ x, (F.fjac x).1 = F.f x ∧
    HasFDerivAt (fun y => toE (F.f (toE.symm y)))
      (Matrix.toEuclideanLin (Tensor.matrixEquiv (F.fjac x).2)).toContinuousLinearMap (toE x)
def DiffObjective.Lawful (o : DiffObjective ℝ I) : Prop :=
  ∀ x, (o.fg x).1 = o.f x ∧ HasGradientAt (o.f ∘ toE.symm) (toE (o.fg x).2) (toE x)
```

Constructors without laws, for tests and for users without AD: `DiffFn.ofCentralDiff f h`,
`JacFn.ofForwardDiff F h`, `DiffObjective.ofCentralDiff f h` (documented as approximate; their
convergence theorems do not apply). NumLeanAD will provide constructors with a `Lawful` proof (§7).

### 4.4 Iterations, drivers, callbacks, traces

Every iterative method is a pure state machine; one driver runs all of them.

```lean
/-- An iterative method: a pure step and a stopping test (checked before every step). -/
structure Iteration (S : Type) where
  step : S → S
  stop : S → Option Retcode

inductive Control where
  | continue | halt
  deriving BEq, Inhabited

structure RunResult (S : Type) where
  state : S
  retcode : Retcode
  iters : ℕ

namespace Iteration
/-- Tail recursive on the fuel; compiles to a loop. -/
def run (it : Iteration S) (maxIters : ℕ) (s : S) : RunResult S
/-- With a callback after every step; `halt` ends with `.terminated`. -/
def runM {m : Type → Type} [Monad m] (it : Iteration S) (maxIters : ℕ)
    (cb : ℕ → S → m Control) (s : S) : m (RunResult S)

theorem run_state (it : Iteration S) (n : ℕ) (s : S) :
    (it.run n s).state = it.step^[(it.run n s).iters] s
theorem run_iters_le : (it.run n s).iters ≤ n
theorem run_stop : (it.run n s).retcode ≠ .maxIters → it.stop (it.run n s).state = some (it.run n s).retcode
theorem run_eq_runM : it.run n s = Id.run (it.runM n (fun _ _ => pure .continue) s)
/-- The driver theorem: callbacks and early stopping never change what is computed. -/
theorem runM_spec {m} [Monad m] [Std.Do.WPMonad m ps] (cb : ℕ → S → m Control) :
    ⦃⌜True⌝⦄ it.runM n cb s ⦃⇓ r => ⌜r.state = it.step^[r.iters] s ∧ r.iters ≤ n⌝⦄
/-- Invariants: if `P` is preserved by `step`, it holds for the result. -/
theorem run_invariant (P : S → Prop) (h0 : P s) (hstep : ∀ s, P s → it.stop s = none → P (it.step s)) :
    P (it.run n s).state
end Iteration
```

Callbacks are values `ℕ → S → m Control` with combinators in `Core/Trace.lean`:
`Callback.none`, `Callback.every k cb`, `Callback.andThen`, `Callback.record (proj : S → T) :
ℕ → S → StateM (Array T) Control` (the trace is the state of `StateM`, exactly the `LogM` of the
vision post's CG example), `Callback.print [ToString T] (proj) : … → IO Control`, and
`Callback.haltWhen (p : S → Bool)`. A trace is therefore user-chosen data (`proj`), not a fixed
record type; each area offers a `…State.summary` projection (iteration, value, residual, step) for
the common case.

### 4.5 Problems, algorithms, options, solutions

Pattern (CommonSolve.jl / SciML, Optim.jl): a **problem** value (what), an **algorithm** value
(how, with method parameters), **options** (shared per area: tolerances and limits), a
**solution** (result, `errEst`, `Retcode`, `Stats`). The algorithm is a type with a class
instance; composition is by type parameters (an implicit ODE method is parameterized by its
nonlinear solver, L-BFGS by its line search), so everything specializes at compile time (no
dynamic dispatch in loops).

```lean
structure SolveOptions where
  maxIters : ℕ := 10000
  maxEvals : ℕ := 1000000

/-- An algorithm `A` for problems `P`, with per-area options `O`, state `S`, solution `Sol`. -/
class Algorithm (A : Type) (P : Type) (O : outParam Type) (S : outParam Type) (Sol : outParam Type) where
  init : A → P → O → S
  iteration : A → P → O → Iteration S
  maxIters : O → ℕ
  finish : A → P → O → RunResult S → Sol

def solve [Algorithm A P O S Sol] (p : P) (alg : A) (opts : O) : Sol
def solveM [Monad m] [Algorithm A P O S Sol] (p : P) (alg : A) (opts : O)
    (cb : ℕ → S → m Control) : m Sol
theorem solveM_spec …     -- from `runM_spec`
```

Each area adds a named entry point with its options type fixed, so defaults work
(`opts := {}`):

| Area | Entry point | Default algorithm |
|---|---|---|
| Roots | `Roots.findZero (p : ZeroProblem R) (alg : A := Brent.mk) (opts : ZeroOptions R := {})` | Brent (bracket) |
| Systems | `Roots.solveSystem (p : SystemProblem R I) (alg : A := Newton.mk) (opts : SystemOptions R := {})` | damped Newton + LU |
| Interpolation | `Interp.fit (alg) (data) : T` + `Interp1D` class (§5.3) — not iterative | — |
| Quadrature | `Quad.integrate (p : IntegralProblem R Y) (alg : A := QuadGK.mk 7) (opts : QuadOptions R := {})` | adaptive G7K15 |
| ODE | `ODE.solve (p : ODEProblem R I) (alg : A) (opts : ODEOptions R := {})` | (explicit) DP5 |
| Optimization | `Optim.minimize (p : OptimProblem R I) (alg : A := LBFGS.mk) (opts : OptimOptions R := {})` | L-BFGS + strong Wolfe |

All entry points also have an `…M` version with a callback.

## 5. The areas

Signatures below are targets; the plan's planner may adjust binders, but not the structure.
Binders omitted below are always `{R : Type} {Rs : Type} [RealModelOps R Rs]` and
`{I : Type} {nI : ℕ} [IndexType I nI]`.

### 5.1 Dense linear solves (support)

Needed by Newton for systems, implicit ODE steps (`W = I − hγJ`), Newton/Gauss–Newton
optimization, cubic splines (tridiagonal). Not a full linear-algebra library (that is a later
SciLean area); kept minimal.

```lean
structure LU (R : Type) (n : ℕ) where
  lu : R^[n, n]            -- L (unit lower, strictly below diagonal) and U packed
  perm : Array (Fin n)     -- row permutation (partial pivoting)
def LU.factor (A : R^[n, n]) : Except Retcode (LU R n)       -- `.singular` on zero pivot
def LU.solve (f : LU R n) (b : R^[n]) : R^[n]
def Tridiag.solve (lower diag upper : R^[n]) (b : R^[n]) : Except Retcode R^[n]   -- Thomas
def solveTriangularLower / solveTriangularUpper
```

Spec (L2): `Matrix.mulVec`, `Matrix.det`, `Matrix.inv` on `Matrix (Fin n) (Fin n) ℝ`. Theorems:
`LU.factor_spec` (at `ℝ`: if `factor A = .ok f` then `P A = L U`), `LU.solve_spec`
(`matrixEquiv A *ᵥ toE (f.solve b) = toE b`), `LU.factor_ok_of_det_ne_zero` (pivoting succeeds
for nonsingular `A` at `ℝ`; with exact arithmetic any nonzero pivot works). Loops are
`for_all_fast` over flat indices (gap N11: no product-index access in loops); proofs by fold
lemmas. Performance target: within 3× of a naive C triple loop for `n ≤ 100` (no blocking);
native LAPACK-style kernels are gap N9.

*As built (linear algebra Phase 1 skeleton).* The dense linear solves are now a public area:
`SciLean/LinearAlgebra/Types.lean` and `SciLean/LinearAlgebra.lean` supersede the
sketch above, with `Theory/` (`Householder`, `Schur`, `SVD`, `Krylov`, Mathlib only), `Impl/` (LU
and tridiagonal, still shared with `RootFinding`, `Interpolation` and `Optimization`) and `Spec/`.
The packed `LU` structure moved to `Basic.lean` as `LinearAlgebra.LU`; `Impl.LinearAlgebra.LU` is
an alias, so the other areas did not change. Factorizations are structures with packed storage
(`LU`, `Cholesky`, `QR` in the `geqrf` form with an implicit `Q`, `Hessenberg`, `Schur`, `SVD`);
the Krylov decompositions are `Arnoldi`, `Lanczos` and the storage-free `LanczosCoeffs`; the
iterative methods share one `Config`, `Status` (`converged`, `maxIter`, `breakdown`) and
`Result R X`. Matrices are `R^[I, J]` with `nJ ≤ nI` for the tall factorizations, and `Fin`/`ℕ`
sizes appear only for counts such as the Krylov dimension. Failure of the direct factorizations
is an `Option` (`LU.factor`, `Cholesky.factor`, `lstsq`, the tridiagonal solves); the iterative
methods and the Schur and SVD sweeps report a `Status`. Entry points: `LU.factor`/`solve`/`lower`/
`upper`/`det`, `solveUpperTriangular`/`solveLowerTriangular`, `solveTridiagonal`,
`solveCyclicTridiagonal`, `Cholesky.factor`/`solve`, `QR.factor`/`applyQT`/`applyQ`/`q`/`r`,
`givens`, `lstsq`, `hessenberg`, `schur`, `Schur.eigenvalues`, `svd` (one-sided Jacobi),
`SVD.truncate`, `lstsqMinNorm`, `arnoldi`, `lanczos`, `lanczosCoeffs`, the `ritzValues`, and the
matrix-free `cg`/`gmres` with the in-place `cgInPlace`/`gmresInPlace` they are defined from. After
Phase 2 the LU (`factor`, `solve`, the accessors `lower`, `upper`, `rowPerm`, `det`), the upper and
lower triangular solves, `Cholesky.factor`/`solve` and the two tridiagonal solves have a body (they
delegate to `Impl`) and all their theorems are proved; the others are `sorry`. The theorems are at `ℝ` with a proof tag each; those that
exist in `Spec/` are one-term delegations, the Schur and SVD theorems have a backward-error form
that is exact only at `tol = 0`. Zero tests that guard a division or a breakdown are marked
`GAP(N18)`. The skeleton awaits the owner's review (`scilean_reborn_linalg_plan.md`, Phase 1);
the remaining phases are revised after it.

*As built (linear algebra Phase 2).* New modules: `Theory/LU.lean` (Gaussian elimination with
partial pivoting as a recurrence on Mathlib matrices, `P A = L U`, existence for invertible `A`,
determinant from the factors), `Theory/Cholesky.lean` (row formulas, positive definiteness,
uniqueness and existence for SPD matrices), `Impl/Cholesky.lean` (the row-oriented
Cholesky–Banachiewicz kernel on a flat copy of `A`, reading only the lower triangle, plus the
back substitution with `Lᵀ` in place on the flat `L`, without a transposed copy), `Spec/Triangular.lean`
(lower and upper triangular solves) and `Spec/Cholesky.lean`. `LU.lower`/`upper` are built with
`Tensor.ofFn` on the flat copy of the packed factor; `LU.det` is the diagonal product times the
permutation sign, computed by an `O(n²)` inversion count; the packed Spec theorem is
`Spec.LinearAlgebra.LU.factor_spec_packed`, the Spec LU loop now follows the Theory recurrence.
`LU.factor_isSome_iff` and `Cholesky.factor_isSome_iff` are proved (the latter is not hard after
all); the Cholesky pivot test `rle pivot 0` is a `GAP(N18)` site. All base theorems of Phase 2 are
one-line delegations, and `#print axioms` shows only the standard axioms.

*As built (linear algebra Phase 3).* New modules: `Theory/QR.lean` (the exact-arithmetic column
step of the Householder vector — `belowSq`, `houseBeta`, `houseTau`, `houseVec` — and the QR
recurrence on packed matrices `qrStep`/`qrLoop` with its invariant `A = Qₖ Rₖ`, `qAcc`, `qTail`,
orthogonality and existence of QR), `Theory/LeastSquares.lean` (normal equations, minimality,
uniqueness for full column rank, the rank test on the diagonal of `R`), `Impl/QR.lean`
(`factor`, `r`, `applyQT`, `applyQ`, `q`, `lstsq` on a flat row-major copy with `for_all_fast`
loops), `Impl/Givens.lean`, `Spec/QR.lean`, `Spec/Givens.lean` and `Spec/LeastSquares.lean`.
Conventions: the signs of LAPACK `dlarfg` (`β = -sign(α) √(α² + s)` with `sign 0 = +1`, so
`α = 0` gives `-√…`), `τⱼ = (β - α) / β` and `vⱼ = (1, a[j+1.., j] / (α - β))` with the leading `1`
implicit; `τⱼ = 0` for a column that is zero below the diagonal (the diagonal keeps its sign) and
for `j ≥ min nI nJ` (a wide matrix, or the empty last subcolumn of a square one), so `QR.factor`
accepts every shape and its `Q` is orthogonal for every shape; `applyQT`/`applyQ` never test `τ`
for zero. The thin `QR.q` forms column `c` as `applyQ` of the unit vector `e_c` (one kernel shared
with `applyQ`; not the `dorg2r` backward accumulation on an identity buffer), zero for `c ≥ nI`;
`QR.r` reads the upper part of the flat copy of `qr`; `lstsq` is `none` for `nI < nJ` and for an
exactly zero diagonal entry of `R`, otherwise back substitution (`LU.solveUpperTriangular`) with
`R` on the first `nJ` entries of `Qᵀ b`. The Spec loop proof follows the Theory recurrence
(`Spec.LinearAlgebra.QR.factor_inv`), as for LU. Collinear nonzero columns give a rounding-level
nonzero `R` diagonal at `Float`, so `lstsq` returns `some` there (`GAP(N18)`). All base theorems
of Phase 3 are one-line delegations, and `#print axioms` shows only the standard axioms.

*As built (linear algebra Phase 4).* New modules: `Theory/Hessenberg.lean` (the exact-arithmetic
column step `hessStep`, the recurrence `hessLoop` and its invariant `HessInv`: `A = Q H Qᵀ` with `Q`
orthogonal and `H` upper Hessenberg), `Theory/Rotation.lean` (plane rotations `rotAt`, the entries
of `Gᵀ T G`, Frobenius-norm invariance, the `2 × 2` standardization `lanv2T`),
`Theory/Francis.lean` (one Francis double-shift step as an orthogonal similarity with the bulge
invariant), `Theory/QRAlgorithm.lean` (the QR iteration as a recurrence `schurT` with the
structure theorem, the backward-error bound and the exact case), `Theory/Schur.lean` extended
(the block reading `blockEigs`, the characteristic polynomial as the product over the blocks),
`Impl/Hessenberg.lean`, `Impl/Schur.lean` (rotations, `lanv2`, `francisStep`, the window state and
the loops of `schur`, `Schur.eigenvalues`), `Spec/Hessenberg.lean` and `Spec/Schur.lean`.
Conventions: the `dlarfg` signs of Phase 3 for every reflector (`β = -sign(α) √(α² + s)`, `sign 0 =
+1`); `Hessenberg.reflectRows`/`reflectCols` act on full rows and columns (no skipped ranges), so
at `ℝ` each is exactly a matrix product with no zero-pattern hypothesis and the exact writes of the
reduced column are no-ops (`writeCol_noop`); the QR iteration works on the window `[lo, hi)` of the
unfinished rows (`Schur.State`, with `hi` the number of unfinished leading rows), tests the
deflation entries from the bottom (`negligible`, `c = 0 ∨ |c| ≤ tol (|a| + |d|)`, the entry is set
to exactly `0`), finishes `1 × 1` and `2 × 2` windows (`finishBlock`, `finishPair` with `lanv2`:
real eigenvalues split by one rotation, a complex pair standardized to `[[a, b], [c, a]]` with
`b c < 0`) and chases one Francis step through larger windows; an exceptional shift is used after
every `10` steps without deflation (`kdefl % 10 = 0`), `cfg.maxIter = 0` means `30 n` steps, the
status is `converged` or `maxIter`. `Schur.eigenvalues` reads the blocks greedily from the top with
a skip flag (an exact test `t[i+1, i] = 0`, since `schur` writes exact zeros), conjugate pairs
adjacent with the positive imaginary part first, a real `2 × 2` block with `+√δ` first. Control
flow is one function per event (`scan`, `finishBlock`, `finishPair`, `inner`, `qrStep`, `outer`),
so the Theory mirror (`QRState`, `scanT`, …, `schurT`) is matched line by line, and the Spec proof
is a loop induction on the fuel on top of the kernel lemmas (`mat_rotateRows`, `lanv2_real`,
`francisStep_real`). `schur_spec` bounds `‖Qᵀ A Q - T‖_F² ≤ 2 n² tol² ‖A‖_F²` for every status
(`schur_spec_exact`: `A = Q T Qᵀ` for `tol ≤ 0`), `schur_eigenvalues` follows from the product
formula for the characteristic polynomial. `schur_theorem` and `schur_theorem_real` remain `sorry`
(`Proof: hard`: Mathlib has no unitary triangularization of a matrix); every other base theorem of
Phase 4 is a one-line delegation and `#print axioms` shows only the standard axioms. At `Float`
the default `tol = 0` only deflates exact zeros, so a generic matrix runs to `maxIter` (GAP(N18));
the benchmark and the tests pass `tol = 2.220446049250313e-16`. Benchmark `linalg.eigen`
(`schur` and `Schur.eigenvalues` on a 100×100 matrix, 190 QR steps) is about 11 times slower than
LAPACK (`scipy.linalg.schur`), N9.

*As built (linear algebra Phase 5).* New modules: `Theory/Jacobi.lean` (`jacobiRot`, the kernels
`colDotsT`, `skipT`, `rotationT`, `rotateColsT`, `pairT`, `sweepT`, `maxSweepsT`, `iterateT` as a
recurrence on Mathlib matrices, `W = A V` with `V` orthogonal kept by every pair, and every pair
passing `skipT` on convergence), `Theory/JacobiFinish.lean` (`colNormsT`, the stable sort
`orderT`/`sortPerm`, `finishT`, `svdT`, and `svdT_spec` with the eight clauses of the base
`svd_spec`), `Theory/EckartYoung.lean` (the upper and the lower bound in the spectral norm),
`Theory/MinNorm.lean` (`pinvSolve`, the normal equations, the row space, minimum norm),
`Impl/SVD.lean` and `Spec/SVD.lean`; `Theory/SVD.lean` gained `exists_isSVD`,
`sigma_eq_singularValues` (the diagonal of an `IsSVD` is Mathlib's `singularValues`), and
`svdTruncate_apply`/`rank_svdTruncate_le`. `svd` is one-sided Jacobi (Hestenes; Demmel Alg. 5.11,
LAPACK `gesvj` without preconditioning) on flat row-major `W = A` and `V = 1`: the pairs
`(i, j)`, `i < j`, in the row-cyclic order, `skip` (`γ = 0 ∨ |γ| ≤ tol √(α β)`), else the
Rutishauser rotation `ζ = (β - α) / (2γ)`, `t = sign ζ / (|ζ| + √(1 + ζ²))`, `c = 1 / √(1 + t²)`,
`s = c t` applied to the columns of `W` and `V`; the loop stops after a sweep that rotates nothing
(`converged`) or after `30` sweeps (`cfg.maxIter = 0`; `maxIter`), and `iterations` counts the
final rotation-free sweep. The final step takes `σⱼ = ‖wⱼ‖`, a stable descending sort
(`List.mergeSort`, ties keep the column order) and `uⱼ = wⱼ / σⱼ` (`0` for `σⱼ = 0`).
`SVD.truncate` is `Σ_{l < min k nJ} σₗ uₗ vₗᵀ` in `O(m n k)`; `lstsqMinNorm` is
`x = V Σ⁺ Uᵀ b` over the singular values with `0 < σᵢ ∧ rcond σ₀ < σᵢ`, the residual norm
recomputed, `matvecs = 1`. The Spec proves each kernel equal to its Theory copy
(`colDots_real`, …, `iterate_real`, `finish_real`, `minNorm_real`), `matrixEquiv_svd`
reads `svd` as `svdT`, and every base theorem of the topic is a one-line delegation; none is
`Proof: hard` and `#print axioms` shows only the standard axioms. At `Float` the default `tol = 0`
stops only on exact zeros, so a generic matrix runs to `maxIter` (GAP(N18)); the benchmark and the
tests pass `tol = 2.220446049250313e-16`. Benchmark `linalg.svd` (`svd` on a 100×50 matrix, 10
sweeps) is about 6 to 7 times slower than LAPACK (`scipy.linalg.svd`, `gesdd`), N9.

*As built (linear algebra Phase 6).* New modules: `Theory/Arnoldi.lean` (`mgsT`, `stepT`, `loopT`,
`arnoldiT` as a recurrence on a real inner product space, the Gram–Schmidt pass equal to classical
Gram–Schmidt for orthonormal vectors, `arnoldiT_orthonormal`, `arnoldiT_relation`,
`arnoldiT_hessenberg`, `arnoldiT_span`, `arnoldiT_invariant`), `Theory/Lanczos.lean`
(`lanczosStepT`, `lanczosLoopT`, `lanczosCoeffsLoopT`, `lanczosT`, `lanczosCoeffsT`, and
`lanczosT_eq_arnoldiT` for symmetric `A`), `Theory/Ritz.lean` (`charpoly_dvd_of_invariant` by
`Basis.sumExtend` and `charpoly_fromBlocks_zero₂₁`; the real eigenvalues of a symmetric block),
`Impl/Arnoldi.lean`, `Impl/Lanczos.lean`, `Impl/Ritz.lean` and `Spec/Arnoldi.lean`,
`Spec/Lanczos.lean`, `Spec/Ritz.lean`; `Theory/Krylov.lean` gained `krylov_succ`,
`krylov_mono`, `map_mem_krylov_succ` and `krylov_eq_of_invariant`. `arnoldi` stores the basis as a
nested `Tensor (Tensor R I) (Fin (k + 1))` (returned as `R^[k + 1, I]` by `uncurry`) and `h`
flat; each step is `w = A vⱼ`, the Gram–Schmidt loop `hᵢⱼ = vᵢᵀ w`, `w ← w - hᵢⱼ vᵢ` for
`i ≤ j` (one pass, modified), `hⱼ₊₁ⱼ = ‖w‖` and the exact test; `lanczos` and `lanczosCoeffs`
share `Lanczos.step` (Paige's ordering), so their coefficients are equal bit for bit (proved at
`ℝ`, `lanczosCoeffs_eq`, tested at `Float`). The Ritz block is the leading block of `h` or the
symmetric tridiagonal of `α`, `β`, of size `min (steps + 1) k`; the Ritz values are
`Schur.eigenvalues (schur block cfg)` padded by zeros, and for Lanczos the real parts sorted
ascending by `SVD.perm` of the negated values (so Phase 5's `perm_real`, `sortPerm_antitone`
apply). All eleven base theorems are one-line delegations, none `Proof: hard`, and `#print axioms`
shows only the standard axioms. At `Float`, without reorthogonalization, Lanczos loses orthogonality
as Ritz values converge (a NumPy model of the recurrence on a symmetric 50×50 matrix:
`max |Vᵀ V - I|` `4e-16`, `6e-14`, `8e-10`, `5e-5`, `0.4` after 10, 20, 30, 40, 49 steps), while
the modified Gram–Schmidt Arnoldi keeps it at `8e-16` after 40 steps; the Arnoldi and Lanczos
relation residuals are `1e-15`. Benchmark `linalg.eigen-iterative` (60 Lanczos steps on the
matrix-free 1D Laplacian of size 2000 and the Ritz values with `tol = eps`) is about 7 times
slower than the same recurrence in NumPy with `eigh_tridiagonal` (SciPy has no fixed-`k` Lanczos),
N9 and N7. *Generalization plan, Phase 2, s3:* `arnoldi` (generic in `K` and `X`), `lanczos` and
`lanczosCoeffs` (real, generic in `X`) run on any state type with the Krylov mixins; the basis is a
`Vector X (k + 1)` returned as `Arnoldi.basis : Array X` (with `basis_size`), `h` a flat
`Vector K ((k + 1) * k)` read into `K^[k + 1, k]` at the end (N23), the projections are
`Axpy.axpy` (N7), the norm `innerNorm K = √(re ⟪v, v⟫)` and `hⱼ₊₁ⱼ` the real `K` `RCOps.make ‖w‖ 0`;
the Spec is re-proved at `ℝ^[I]` against the unchanged Theory, with no nested tensor (N19), and
the Float numbers and the benchmark are unchanged.

*As built (linear algebra Phase 7, `cgInPlace`).* `Impl/CG.lean`: preconditioned CG with in-place
operators, one function per event (`CG.threshold`, `CG.converged`, `CG.loop` with
fuel; `cgInPlace`) so that a `Theory` copy follows it formula by formula. The order of the tests is
the contract of the base docstring: the stopping test for `x₀` (`converged` with 0 iterations),
`z₀ = M r₀`, `ρ₀ ≤ 0` (`breakdown`, 0 iterations); then per iteration `q = A p`, `δ = pᵀ q`,
`δ ≤ 0` (`breakdown`, the iteration counted, `x` unchanged), `α = ρ / δ`, `x`, `r` updated, the
iteration counted, the stopping test (`converged`), the budget (`maxIter`, before any application
of `M`), `z = M r`, `ρ' ≤ 0` (`breakdown`), `p`. The stopping test always precedes a breakdown
test, so at `ℝ` a zero residual with a nonnegative threshold is `converged`. `residualNorm` is
recomputed with one more application of `A` into the `q` buffer, `matvecs = iterations + 2`. The
three breakdown tests are exact sign tests, `GAP(N18)`; the three vector updates per iteration are
`Axpy.axpy` (no temporary, N7 closed for CG). *Generalization Phase 2 (s2):* `cgInPlace`/`cg` are
generic in the state type `X` and the scalar `K` of its inner product, named at the call
(`cg (K := Float) …`), `ρ`, `δ`, `α` are in `K`, the breakdown tests are on `re ρ₀`, `re δ`,
`re ρ'`, the norm is `innerNorm K = √(re ⟪v, v⟫)`, and the limit is `cfg.maxIter` of a
`KrylovConfig` (no `0 ↦ 10 n` rule; `KrylovConfig.ofDim n` is `10 n`); the Spec is at `ℝ^[I]`
(`cg_real`), tests at `Float^[n]`, a product, `Float^[I, J]` and `Complex64^[I]`
(`LinearAlgebraGeneral`). `Examples.cgLaplacian` is computable (10 iterations, exact
integers). The base `cgInPlace` is a one-line delegation and `cgInPlace_eq` is proved by `rfl`
(`#print axioms` has no `sorryAx`).

*Phase 7, the CG Theory mirror.* `Theory/CG.lean` (Mathlib only; imports `Theory/Krylov.lean`):
`CGOutcome` (`converged`, `breakdown`, `maxIter`, the local copy of `Status`), `cgThresholdT`,
`cgLoopT` (the loop with fuel, without the buffers `z`, `q`: an in-place operator that ignores its
buffer is a function `E → E`) and `cgT A M b x₀ rtol atol maxIt`, definition by definition the
Impl `CG.threshold`, `CG.loop` and `cgInPlace`. `Spec/CG.lean`: `CG.loop_real` (induction on the
fuel) and `cg_real`: the iterate, the status (`CG.statusOf`), the iterations, `matvecs` and the
recomputed `residualNorm` of `cgInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r)` are those of
`cgT … (CG.maxIters nI cfg.maxIter)`, with no hypothesis on `A`, `M`, `b` or `x0` (GAP(N16):
`dot_eq_inner_tensor`, `rnorm_eq_norm_tensor`). Both proved, standard axioms only.

*Phase 7, the GMRES cycle Theory mirror.* `Theory/GMRES.lean` (Mathlib only; imports
`Theory/Arnoldi.lean`, `Theory/Rotation.lean` and `Theory/CG.lean` for `CGOutcome`): `GMRESStoreT`
(basis `ℕ → E`, Hessenberg `ℕ → ℕ → ℝ` by `setEntry`, `cs sn g : ℕ → ℝ` by `Function.update`),
`startT`, `applyRotationsT` (fold of `rotPassStepT`), `rotateT` (with `givensT`), `gmresStepT`
(`mgsT`, step operator `A (M v)`), `cycleT`, `backSolveT` (fold of `backStepT`) and `combineT`, one
per Impl kernel. `Spec/GMRES.lean`: the storage is read by `storeN` (`basisN`, `hN`, `vecN`) and
`zero_real`, `start_real`, `applyRotations_real`, `rotate_real`, `step_real`, `cycle_real`,
`backSolve_real`, `combine_real` hold for buffer-ignoring operators with no hypothesis on the data
(the loops through `LU.forAllIn'_rco_result` and a local `forAllIn'_range'_foldl`; the outcomes
through `CG.statusOf`). The driver is mirrored by `gmresOuterT` (the loop over the cycles: the
true residual, the tests `β ≤ thr`, `β = 0`, `maxIt ≤ its`, `startT` with `g` reset, `cycleT`,
`backSolveT` of `min c m` columns, `x ← x + M (V y)`) and `gmresT` (outcome, iterations and cycles);
`outer_real` (induction on the fuel, any storage) and `gmres_real` say that `gmresInPlace` at `ℝ`,
for buffer-ignoring operators, has the iterate, status, iterations, `matvecs = iterations + cycles
+ 1` and `residualNorm` of `gmresT`. The base theorem `gmres_minimizes` (Phase 7's next step)
builds on these. `Theory/GMRES.lean` also holds the algebra of the rotations for it: the
`givensT` facts (`c² + s² = 1`, `c a + s b = √(a² + b²)`, `-s a + c b = 0`), and a rotation as a
change of basis (`rotCoef`/`rotBasis` keep `Σ aₗ • Uₗ`, orthonormality and the span; the iterated
`rotBasisUpTo`, and `applyRotationsT` on a column is `rotCoefUpTo`).

*As built (linear algebra Phase 7, the GMRES cycle).* `Impl/GMRES.lean`: one cycle of restarted
GMRES with right preconditioning, one function per event. The storage `GMRES.Storage R I m` holds
the basis as a nested tensor `Tensor (Tensor R I) (Fin (m + 1))` (rows read and written whole,
`[Inhabited R]`, N19), the flat `(m + 1) × m` Hessenberg storage `h` at `QR.flatIdx (m + 1) m i j`
(N11), rotated in place (column `j` of `R̄` overwrites column `j` of `H̄`), the rotations `cs`, `sn`,
the right-hand side `g` and the operator buffers `w`, `z`. `GMRES.start` sets `v₀ = (1 / β) r₀` and
`g[0] = β` (a restart clears nothing else: every entry is written by its step before it is read);
`GMRES.applyRotations` applies rotations `0, …, j - 1` to column `j` as
`(a, b) ↦ (cᵢ a + sᵢ b, -sᵢ a + cᵢ b)` (the convention of `givens` and `givens_spec`);
`GMRES.rotate` computes `givens h[j, j] h[j + 1, j]` and updates `h[j, j] = rⱼⱼ`, `h[j + 1, j] = 0`,
`g[j + 1] = -s g[j]`, `g[j] = c g[j]`; `GMRES.step` is `z = M vⱼ`, `w = A z`, `Arnoldi.mgs` (reused
from Phase 6), `hⱼ₊₁ⱼ = ‖w‖`, the rotations and the lucky breakdown test (`converged` if
`rⱼⱼ ≠ 0`, `breakdown` if `rⱼⱼ = 0`, both exact, N18) or `vⱼ₊₁ = (1 / hⱼ₊₁ⱼ) w`; `GMRES.cycle`
loops with the caller's iteration budget as fuel and the stopping test `|gⱼ₊₁| ≤ thr` after a step
that continues, and returns the storage, the steps, the solution columns (one fewer after a
breakdown with `rⱼⱼ = 0`) and the outcome (`Option Status`, `none` for a full cycle);
`GMRES.backSolve` is the back substitution on the leading `c × c` block, `GMRES.combine` the sum
`Σ_{i < c} yᵢ vᵢ`. Tested against a NumPy model of the cycle (`gmres_cycle_model`) and SciPy's
`solve_triangular`.

*As built (linear algebra Phase 7, `gmresInPlace`).* The driver of `Impl/GMRES.lean`:
`GMRES.maxIters` (`10 n` for `cfg.maxIter = 0`), `GMRES.outer` (loop over the cycles, fuel
`maxIt + 1`: every cycle computes `w ← A x w`, `r = b - w`, `β = ‖r‖`, counts itself, then
`β ≤ thr` (`converged`), `β = 0` (`converged`, only with a negative threshold; exact, N18),
`maxIt ≤ its` (`maxIter`), otherwise `start` with `g` reset, `cycle` with the budget `maxIt - its`,
`backSolve`, `z ← M (V y) z`, `x ← x + z`; the run stops with the cycle's outcome and a full cycle
is followed by the next) and `gmresInPlace` (cycle length `m = restart`, `maxIt` for `0`, storage
allocated once for `m`; `residualNorm = ‖b - A x‖` with one more application of `A`;
`matvecs = iterations + cycles + 1`). At the end of a cycle that used the budget the status is
`maxIter` and no further cycle (nor residual) is started, so `cycles` counts only the started
ones. No new `GAP` sites: the start test `β = 0` is the one of the base docstring (N18), and the
`x + z` update is one more N7 temporary per cycle. Tested against `scipy.sparse.linalg.gmres`
(by `x`, unpreconditioned: SciPy's `maxiter` counts cycles and its `M` is a left preconditioner)
and a NumPy model of the driver (`gmres_model`): entries and sums agree to `3.6e-15`. The Jacobi
right preconditioner cuts the nonsymmetric 50×50 test from 27 to 12 iterations, and `restart = 5`
needs 32 (7 cycles); GMRES(2) stagnates on the cyclic shift (`x = 0` after every cycle), which the
budget ends at `10 n`. The base `gmresInPlace` is a one-line delegation and `gmresInPlace_eq`
holds by `rfl` (`#print axioms` has no `sorryAx`); `Examples.gmresConvection` is computable.
*Generalization plan, Phase 2, s6:* `gmres` and `gmresInPlace` run on any state type with the
Krylov mixins and a named scalar `K`, with a `KrylovConfig` (`GMRES.maxIters` is gone: the limit is
`cfg.maxIter`, and `restart = 0` means `m = cfg.maxIter`). `GMRES.Storage R K X m` has a
`Vector X (m + 1)` basis, `h`, `sn`, `g` as `Vector K _` and real cosines (N23); the step shares the
generic `Arnoldi.mgs`, stores `hⱼ₊₁ⱼ` as the real `K` `RCOps.make ‖w‖ 0`, rotates by `givensK`
(`(a, b) ↦ (c a + s b, -conj s · a + c b)`, `g[j + 1] = -conj s · g[j]`), tests `|gⱼ₊₁|` and
`|rⱼⱼ|` with `RCOps.cabs`, back-substitutes in `K` and combines by `axpy`. The Spec is re-proved at
`K := ℝ`, `X := ℝ^[I]` against the unchanged `gmresT` (`givensK_real`, `star = id`, `cabs = |·|`);
every Float number of the tests is unchanged, bit for bit where they compare bits.

*As built (linear algebra Phase 7).* The Krylov solvers are complete; no `Proof: hard` theorem is
left `sorry` in the phase. Files: `Impl/CG.lean` (`CG.maxIters`, `threshold`, `converged`, `loop`,
`cgInPlace`) and `Impl/GMRES.lean` (`Storage`, `start`, `applyRotations`, `rotate`, `step`, `cycle`,
`backSolve`, `combine`, `maxIters`, `outer`, `gmresInPlace`), both generic in `[RealModelOps R Rs]`
and comparing scalars only through `rle`/`req`/`rabs`/`rmax`; `Theory/CG.lean` (the mirror `cgT`,
the invariant `CGInv`/`CGResInv`, `cgT_galerkin`, `cgT_minimizes`, `cgT_finite_termination`),
`Theory/Chebyshev.lean` (`exists_poly_chebyshev_bound`, from Mathlib's `Chebyshev.T`),
`Theory/CGBound.lean` (the spectral reduction `energyNorm_aeval_le` and `cgT_error_le`),
`Theory/GMRES.lean` (the mirror of the cycle kernels and of the driver, `gmresT`; the rotation
algebra: a rotation keeps `Σ aₗ Uₗ`, orthonormality and span; the first-cycle invariant `GmresInv`
and post-state `GmresPost`, `cycleT_post`, `backSolveT_spec`, `gmresT_minimizes`), all Mathlib
only; `Spec/CG.lean` (`CG.loop_real`, `cg_real`, `cg_minimizes`, `cg_finite_termination`,
`cg_error_le`) and `Spec/GMRES.lean` (`zero_real`, `start_real`, `applyRotations_real`,
`rotate_real`, `step_real`, `cycle_real`, `backSolve_real`, `combine_real`, `outer_real`,
`gmres_real`, `gmres_minimizes`). The six theorems `cgInPlace_eq`, `gmresInPlace_eq`,
`cg_minimizes`, `cg_finite_termination`, `cg_error_le` and `gmres_minimizes` have `#print axioms`
with only `propext`, `Classical.choice` and `Quot.sound`. The convergence bound `cg_error_le`, which
the skeleton marked `Proof: hard`, is proved: the spectral reduction `‖p(A) e‖_A ≤ max_{[μ, L]} |p|
‖e‖_A` on the eigenvector basis, `x₀ + y - x⋆ = p(A)(x₀ - x⋆)` with `p(0) = 1` for
`y = -(divX p)(A) r₀ ∈ Kₖ`, and a Chebyshev polynomial `p` with `|p| ≤ 2 ((√κ - 1)/(√κ + 1))ᵏ` on
`[μ, L]`, whose lower bound `T_k((L + μ)/(L - μ)) = cosh (k θ) ≥ exp (k θ) / 2` avoids `arcosh`.
`gmres_minimizes` is for `M = id` and a run without restart (`restart = 0 ∨ iterations ≤
restart`); the minimizer over the first cycle is the iterate of the cycle that stopped, after a
lucky breakdown with `rⱼⱼ = 0` over the previous steps. The tests are `checkCGWith`/`checkCGPure`/
`checkGMRESWith`/`checkGMRESPure`/`checkGMRESCycle` (references: `scipy.sparse.linalg.cg` and
`gmres` by `x`, NumPy models `cg_model`, `gmres_cycle_model`, `gmres_model` for statuses and counts)
and the benchmark `linalg.iterative` (`cg` on the matrix-free 1D Laplacian of size 1000 with
`b = 1`, exact termination after 500 iterations, `matvecs = 502`): in the quiet runs Lean needs
`9.0` to `9.7 ms` and `scipy.sparse.linalg.cg` `6.1` to `6.7 ms`, so about 1.5 times slower; in
noisier runs both were `11` to `14 ms` (other plans were running; not final). Measured `Float`
behaviour: the tracked residual `‖r‖` of CG and the recomputed `‖b - A x‖` agree to `2e-15` at the
stop on the 50×50 tests and exactly on the benchmark, the recomputed one stagnates at `2e-14` to
`5e-14` when the iteration is continued past convergence while the tracked one goes to `1e-57`;
modified Gram–Schmidt GMRES on the diagonally dominant `gmresA50` loses orthogonality as the
residual converges (`max |Vᵀ V - I|` `6e-13`, `4e-9`, `6e-5`, `0.6` after 10, 20, 30, 40 steps) while
the residual `|g|` stays right; the iteration counts equal SciPy's (CG 8 and 21, GMRES 27 and 32).

### 5.2 Root finding

**Problems.**

```lean
/-- Scalar zero of `f` in a bracket or from a starting point. -/
structure ZeroProblem (R : Type) where
  f : R → R
  x0 : R                     -- starting point (open methods) / ignored by bracketing methods
  bracket : Option (R × R)   -- `some (a, b)` for bracketing methods
structure DiffZeroProblem (R) extends ZeroProblem R where
  fdf : R → R × R            -- for Newton/Halley; laws via `DiffFn.Lawful`

structure ZeroOptions (R : Type) extends SolveOptions where
  xtol : Tol R := ⟨0, 4 * ε⟩     -- on the bracket width / step, relative to |x|
  ftol : Tol R := ⟨0, 0⟩         -- on |f x|
  eps : R                        -- machine precision used by stall tests (see Q3)

structure ZeroSolution (R : Type) where
  x : R
  fx : R
  bracket : Option (R × R)       -- final bracket (bracketing methods)
  retcode : Retcode
  stats : Stats
```

**Methods.** `Bisection`, `Brent` (Brent–Dekker: inverse quadratic interpolation / secant /
bisection with Brent's safeguards; `Roots.jl` `Brent()`), `Newton`, `Secant`, `SafeNewton`
(Newton step inside a maintained bracket, falling back to bisection: robust default when a
derivative is available). Later: `ITP`, `Halley`.

**Systems.**

```lean
structure SystemProblem (R I) where
  F : JacFn R I I            -- or a matrix-free variant later
  x0 : Tensor R I
structure SystemOptions (R) extends SolveOptions where
  tol : Tol R                -- on ‖F x‖ (wrms) and on the Newton step
  maxDamping : ℕ := 10       -- backtracking halvings
structure Newton where       -- damped Newton with LU and Armijo-type backtracking on ‖F‖²
structure SimplifiedNewton where   -- Jacobian (and LU) frozen; used inside implicit ODE steps
  maxIters : ℕ := 7
  kappa : …                  -- Hairer's convergence-rate test θ_k = ‖Δ_k‖/‖Δ_{k-1}‖
```

`SimplifiedNewton` takes an externally owned factorization so the ODE solver can reuse it across
stages and steps (`init` receives `LU R nI`); its `Stats` (factorizations, solves) are added to
the ODE's.

**Spec and theorems.**

- L1: `IsRoot f x := f x = 0`; bracket `SignChange f a b := f a * f b ≤ 0`.
- Bisection: invariant `SignChange f aₖ bₖ ∧ bₖ − aₖ = (b₀ − a₀)/2ᵏ` (proved); with `f`
  continuous on `[a₀,b₀]` there is a root in `[aₖ,bₖ]` (IVT, `intermediate_value_Icc`), so the
  returned midpoint is within `(b₀−a₀)/2^{k+1}` of a root (proved).
- Brent: the bracket invariant (`SignChange`, nested intervals) is maintained by every step
  (proved), termination by fuel; the returned point lies in a bracket of width ≤ the tolerance
  when `retcode = success` (proved). No rate claimed.
- Newton (scalar): local quadratic convergence, `f ∈ C²`, `f' x* ≠ 0`:
  `|x_{k+1} − x*| ≤ (M/(2m)) |x_k − x*|²` near `x*` (proved via `taylor_mean_remainder_lagrange`;
  phase target).
- Newton (systems): exact Newton step `x − (DF x)⁻¹ F x` = impl step at `ℝ` (proved, via LU
  spec); Newton–Kantorovich as a named `Prop` (stated, not proved).
- Simplified Newton as a contraction (`ContractingWith`): if `‖I − J₀⁻¹ DF‖ ≤ θ < 1` on a ball, it
  converges to the unique zero in the ball, error ≤ `θᵏ/(1−θ)·‖Δ₀‖` (proved; this is the theorem
  the implicit ODE steps use).

*As built (stiff plan Phase 1 skeleton): Newton–Krylov.* `Roots.newtonKrylovInPlace` / `newtonKrylov`
(`RootFinding/NewtonKrylov.lean`; `NewtonKrylov.Config`, `Status`, `Result` in `Types.lean`) fix
the matrix-free inexact Newton method for `F x = 0` in the docstring; the bodies are `sorry`
until Phase 2 of the stiff plan. Each iteration solves `J(xₖ) s = −F xₖ` by `LinearAlgebra.gmresInPlace`
(right preconditioner `M`, zero guess, `rtol = ηₖ`), backtracks on `‖F‖` by halving with the
sufficient-decrease test `‖F(x + λ s)‖ ≤ (1 − c λ (1 − ηₖ)) ‖F x‖`, and takes the forcing term by
Eisenstat–Walker choice 2 with its safeguards, capped by `etaMax < 1` (formulas written from
memory, marked unchecked). The Jacobian-vector product is the user's, or `FinDiff.Derivatives.jvpInPlace`
(`forward1`, step `√machinePrec (1 + ‖x‖)/‖v‖`, the stored `F xₖ`: one evaluation per product).
Theory (`Internal/Theory/NewtonKrylov.lean`): the inexact Newton condition and the
Dembo–Eisenstat–Steihaug local convergence theorem (`Proof: hard`). The statements
(`NewtonKrylovSpec.lean`): the result carries `F x` and `‖F x‖`, a converged run passes the
residual test, the residual never increases, the first iterate is a damped inexact Newton step,
and local convergence to a regular root.

### 5.3 Interpolation, domains and grids

**Domains and maps** (`Domain/`), the vision's second layer:

```lean
/-- A monotone C¹ map from a reference interval to a physical one, with derivative. -/
structure IntervalMap (R : Type) where
  toFun : R → R
  deriv : R → R
  -- spec: `StrictMonoOn`, `HasDerivAt toFun (deriv t) t` (stated at ℝ, `IntervalMap.Lawful`)
def IntervalMap.affine (a b : R) : IntervalMap R              -- [-1,1] or [0,1] → [a,b]
def IntervalMap.ofGrid (xs : R^[n+1]) : IntervalMap R          -- monotone piecewise linear: integer coordinates → nonuniform grid
def IntervalMap.halfInfinite (a : R) : IntervalMap R           -- t ↦ a + t/(1−t),  [0,1) → [a,∞)
def IntervalMap.infinite : IntervalMap R                       -- t ↦ t/(1−t²),     (−1,1) → ℝ (QuadGK's)
```

Theorems: change of variables for integrals (`intervalIntegral.integral_comp_mul_deriv`, improper
versions via `MeasureTheory.integral_comp_…`), composition of interpolants with maps.

**Interpolant interface** (shared by all 1D interpolants and by ODE dense output):

```lean
class Interp1D (T : Type) (R : outParam Type) (Y : outParam Type) where
  domain : T → R × R
  eval : T → R → Y
  deriv : T → R → Y
  /-- Exact `∫ x in a..b, eval t x` (all our interpolants are piecewise polynomial). -/
  integral : T → R → R → Y

/-- At ℝ: `deriv` is the derivative, `integral` is the integral (on the domain). -/
class LawfulInterp1D (T Y) [Interp1D T ℝ Y] [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop where
  hasDerivAt : ∀ t x, x ∈ Set.Ioo (domain t).1 (domain t).2 → HasDerivAt (eval t) (deriv t x) x
  integral_eq : ∀ t a b, … → integral t a b = ∫ x in a..b, eval t x
```

**Methods** (1D, data values `Y` with `[ValueOps Y R]`; the built API uses the mixins of §3 plus
`HasDefaultFlatRepr Y` for the tables):

| Interpolant | Data | Notes |
|---|---|---|
| `PiecewiseLinear R Y n` | grid `R^[n+1]` (or uniform: integer coordinates + `IntervalMap`), values | extrapolation `.flat`/`.linear`/`.throw` |
| `CubicHermite R Y n` | grid, values, derivatives | dense output of ODEs; cubic step in line search |
| `CubicSpline R n` | grid, values; BC natural / clamped / not-a-knot | tridiagonal solve (§5.1); scalar data first |
| `Barycentric R n` | nodes (Chebyshev of 1st/2nd kind), values | barycentric formula of the 2nd kind |
| `GridLinear R d` | `Tensor R (Fin n₁ × … )` on integer grid + per-axis `IntervalMap` | 2D bilinear first (vision's `interpolate (data : R^[nθ,nφ]) (x : R×R)`) |

Interval lookup: uniform grids by `ROps.floor` (O(1)); nonuniform by binary search (`rlt`).
`fit` functions do the precomputation (spline moments, barycentric weights) once.

**Spec and theorems.**

- L1 via Mathlib `Lagrange.interpolate`/`Lagrange.basis`; piecewise objects as functions `ℝ → E`.
- All: interpolation conditions (`eval (fit xs ys) xs[i] = ys[i]`) proved at `ℝ`.
- Barycentric: `eval = (Lagrange.interpolate s v r).eval` at `ℝ` off the nodes (proved; algebraic).
- Hermite: values and derivatives at nodes (proved); `LawfulInterp1D` (proved).
- Piecewise linear: error `≤ h²/8 · sup|f''|` (proved target; Rolle/Taylor).
- Cubic spline: at `ℝ` the result is C² with the boundary conditions (proved from the tridiagonal
  spec); `O(h⁴)` error bound as a named `Prop`.
- `integral` of each interpolant equals the integral (proved; polynomial antiderivatives).

### 5.4 Quadrature

**Rules on the reference interval** `[-1, 1]`, transported by `IntervalMap`:

```lean
structure Rule (R : Type) (n : ℕ) where
  nodes : R^[n]
  weights : R^[n]
/-- Gauss–Kronrod pair: `2n+1` Kronrod nodes, the Gauss nodes are the odd-indexed ones. -/
structure KronrodRule (R : Type) (n : ℕ) where
  nodes : R^[2*n+1]
  kWeights : R^[2*n+1]
  gWeights : R^[n]
-- built API: the mixins of §3 (`[AddGroupOps Y] [SMul R Y]`) instead of `[ValueOps Y R]`
def Rule.apply [ValueOps Y R] (r : Rule R n) (f : R → Y) (a b : R) : Y      -- affine transport
def Rule.applyBatch (r : Rule R n) (fb : R^[n] → Tensor R (Fin n × J)) …    -- batched integrand
def gaussLegendre (n : ℕ) (opts : ZeroOptions R := {}) : Rule R n   -- nodes by Newton on the three-term recurrence
def gaussKronrod7 : KronrodRule R 7                                  -- tables (17 digits)
```

`gaussLegendre n` computes nodes as roots of `Pₙ` by Newton's method on the Legendre three-term
recurrence (`Roots` area, `SafeNewton` in the bracket between Chebyshev-like initial guesses), and
weights `2/((1−x²) Pₙ'(x)²)`; built once per solve. Gauss–Kronrod nodes have no simple recurrence:
tables of 17-digit constants (from QuadGK.jl's `kronrod(7)` output, cross-checked with SciPy/
mpmath; the test pins them).

**Problems, adaptivity.**

```lean
structure IntegralProblem (R Y : Type) where
  f : R → Y
  domain : Domain R          -- `.Icc a b | .Ici a | .Iic b | .univ` (infinite ends by `IntervalMap`)
structure QuadOptions (R) extends SolveOptions where
  tol : Tol R := ⟨0, √ε⟩     -- QuadGK default rtol = √eps, atol = 0
  maxSegments : ℕ := 10000
structure QuadSolution (R Y) where
  value : Y
  errEst : R
  segments : ℕ
  retcode : Retcode
  stats : Stats
structure QuadGK where order : ℕ := 7      -- adaptive Gauss–Kronrod, global error queue
structure FixedRule (n : ℕ) where …        -- non-adaptive composite rule (fast path, also for tests)
```

QuadGK algorithm: segment store as an array-backed binary max-heap on the error estimate (Lean
`Array` of small structures; segments are few), repeatedly bisect the worst segment, stop when
`errEst ≤ tol.bound ‖value‖`. Vector-valued integrands use `Y = Tensor R J` and the norm of the
error vector (QuadGK). `integrate` of an `Interp1D` value uses its exact `integral`.

**Spec and theorems.**

- `Rule.applySpec r f a b := ((b−a)/2) • ∑ᵢ wᵢ • f (a + (b−a)(xᵢ+1)/2)` over normed spaces.
- `Rule.ExactFor r d : Prop` (exact on polynomials of degree ≤ d on `[-1,1]`); proved for
  midpoint, trapezoid, Simpson, Gauss 2 and 3 point (explicit nodes with `√`) at `ℝ`; the
  general **Gauss theorem**: an interpolatory rule whose nodes are the roots of a degree-`n`
  polynomial orthogonal to all polynomials of degree `< n` is exact for degree `≤ 2n−1` (proved
  abstractly, via `Lagrange.interpolate` and polynomial division). Legendre orthogonality for all
  `n` (to apply it to `gaussLegendre n`) as a named `Prop` if it is too long.
- Interpolatory weights: `wᵢ = ∫ Lagrange.basis s v i` (ties quadrature to interpolation).
- Error bounds: trapezoid from Mathlib (`trapezoidal_error_le`); Gauss `n`-point Peano-kernel bound
  as named `Prop`.
- Adaptive: `QuadGK` result is `∑_{segments} Kronrod rule` and the segments partition `[a,b]`
  (proved invariant: the heap stores disjoint segments covering the domain);
  `integral_sub_le_of_reliable`: if on every final segment `|∫ − K| ≤ est`, then
  `|∫ₐᵇ f − value| ≤ errEst` (proved). Transport: integrals over `[a,∞)` equal integrals of the
  transformed integrand over `[0,1)` (proved from change of variables, integrability assumed).

### 5.5 ODE solvers

**Problems.**

```lean
structure ODEProblem (R I : Type) [IndexType I nI] where
  f : R → Tensor R I → Tensor R I     -- out-of-place RHS (see Q6)
  t0 : R
  t1 : R
  x0 : Tensor R I
structure JacODEProblem (R I) extends ODEProblem R I where
  jac : R → Tensor R I → Tensor R (I × I)        -- ∂ₓ f (implicit methods; else finite differences)
/-- Parameterized, for sensitivities and fitting. -/
structure ParamODEProblem (R I P : Type) where
  f : R → Tensor R I → Tensor R P → Tensor R I
  jacX : R → Tensor R I → Tensor R P → Tensor R (I × I)
  jacP : R → Tensor R I → Tensor R P → Tensor R (I × P)
  t0 t1 : R
  x0 : Tensor R P → Tensor R I

structure ODEOptions (R : Type) extends SolveOptions where
  tol : Tol R := ⟨1e-6, 1e-3⟩     -- DifferentialEquations.jl defaults
  dt : Option R := none           -- fixed step for fixed-step methods; initial step otherwise
  dtMin : R := 0
  dtMax : Option R := none
  dense : Bool := true            -- keep stage data for dense output
  saveAt : Array R := #[]         -- extra output times (filled from dense output)
  safety : R := 0.9
  facMin : R := 0.2
  facMax : R := 10

structure ODESolution (R I : Type) [IndexType I nI] where
  ts : Array R
  xs : Array (Tensor R I)
  dxs : Array (Tensor R I)        -- f(tᵢ, xᵢ): cubic Hermite dense output
  extra : Array (Tensor R (Fin k × I))   -- method-specific dense-output stages (DP5: 4th-order continuous extension)
  retcode : Retcode
  stats : Stats
instance : Interp1D (ODESolution R I) R (Tensor R I)     -- dense output, derivative, integral
```

**Methods.**

```lean
/-- Butcher tableau; coefficients as rationals (spec, order conditions by `decide`/`norm_num`),
converted once to `R` for the implementation. -/
structure Tableau (s : ℕ) where
  a : Fin s → Fin s → ℚ
  b : Fin s → ℚ
  c : Fin s → ℚ
  bHat : Option (Fin s → ℚ)       -- embedded method (error estimate)
  fsal : Bool
```

Fixed step: `Euler`, `Heun`, `RK4`, `ExplicitRK tab`. Adaptive embedded pairs: `BS3`
(Bogacki–Shampine 3(2)), `DP5` (Dormand–Prince 5(4) with its 4th-order dense output); `Tsit5`
later (its coefficients need 17-digit literals, N4). Stiff/implicit: `BackwardEuler NL`,
`ImplicitMidpoint NL`, `Trapezoid NL`, `SDIRK2 NL` (L-stable, γ = 1 − 1/√2, embedded estimate),
where `NL` is the nonlinear solver (`SimplifiedNewton` by default) solving
`(I − hγJ) Δ = …` with one LU per step (reused across stages). Step control: PI controller
(Hairer–Wanner IV.2 / Söderlind), initial step by Hairer's algorithm (II.4), error norm
`wrmsNorm opts.tol`. Events: `ContinuousEvent g` located by `Brent` on the dense output.

Performance: stages stored as one `Tensor R (Fin s × I)`; stage combinations
`x + h • ∑ⱼ aᵢⱼ kⱼ` as one GEMV (`aᵢ *ᵥ K`, row vector times stage matrix) plus one `axpy`; FSAL
reuse; no allocation in the step beyond the RHS output (out-of-place `f`).

**Spec and theorems.**

- L1: `IsODESolution f t₀ x₀ x : Prop := x t₀ = x₀ ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (f t (x t)) (Icc t₀ t₁) t`;
  existence/uniqueness from Mathlib (`IsPicardLindelof`, `ODE_solution_unique`).
- L2 (over any normed space `E`): `rkStepSpec (tab) (f : ℝ → E → E) (t h : ℝ) (x : E) : E`,
  `backwardEulerStepSpec` as the fixed point of a contraction when `h·L < 1`
  (`ContractingWith.fixedPoint`), likewise for the SDIRK stages.
- `Tableau.HasOrder tab p : Prop` (the order conditions up to `p`, as rational identities); proved
  by `decide`/`norm_num` for Euler (1), Heun (2), RK4 (4), BS3 (3/2), DP5 (5/4).
- **Convergence of one-step methods**: if the increment is Lipschitz and the local error is
  `≤ C h^{p+1}`, the global error is `≤ C' hᵖ` on `[t₀,t₁]` (proved, from Mathlib's
  `discrete_gronwall`; variable steps included). Local error order from `HasOrder` and
  smoothness of `f`: proved for Euler and Heun, a named `Prop` in general (needs Butcher series).
- Adaptive solver: every accepted step of the result is a spec step:
  `∀ i, sol.xs[i+1] = rkStepSpec tab f sol.ts[i] (sol.ts[i+1] − sol.ts[i]) sol.xs[i]` at `ℝ`
  (proved: driver invariant + transfer); so the convergence theorem applies on the actual mesh.
- Implicit: an accepted step `y` satisfies the stage equation up to the Newton residual `r`, and
  then `‖y − backwardEulerStepSpec f t h x‖ ≤ r / (1 − hL)` (proved; this is where the
  root-finding tolerance meets the ODE tolerance).
- Dense output: Hermite dense output interpolates `(tᵢ, xᵢ, f(tᵢ,xᵢ))` (from §5.3).

*As built (Phase 5 skeleton).* The base files `SciLean/ODE/Types.lean` and
`SciLean/ODE.lean` supersede `ODEProblem`, `ODEOptions`, `ODESolution`, `Retcode` and the
`Interp1D` instance: the problem is passed as plain arguments `(f, t0, t1, x0)`, there is one
`Config`/`Status`/`Result`, dense output is the cubic-Hermite `Result.eval`, and `Tableau` has
data in the scalar type, like `Quad.Rule`: `Tableau R s` has `a : R^[s, s]`, `b c : R^[s]` and
`bHat : Option (R^[s])`, built once per method from literals (exact ℚ coefficients appear only in
a future Theory statement of the order conditions). `Method R` is explicit only: `euler`,
`midpoint`, `heun`, `ralston`, `heunEuler` (Heun–Euler 2(1), embedded pair), `rk4`, `dopri5`,
`tsit5`, and `custom (tableau : Tableau R s) (order : ℕ)` for a user-supplied tableau (`step` reads
only `aᵢⱼ` with `j < i`). Implicit methods are decided to get a separate entry point with a
Jacobian oracle later. `solve` estimates the error by the embedded pair when `bHat` is present
(controller exponent `-1/p`) and by step doubling otherwise (factor `2ᵖ/(2ᵖ − 1)`, exponent
`-1/(p + 1)`). The specification (all at ℝ, `sorry`) has the one-step formulas,
`Method.incrementLipschitz` (the Grönwall rate `Λ`, not the Lipschitz constant of `f`), the global
error of `solveFixed` and `solve`, convergence of `solve`, the dense output error, and the
structure of the results (`ts`, `xs`, `dxs`). Storage-free solvers return a `FinalResult` (no
arrays, memory `O(state)`): the in-place `solveFinalInPlace`, `solveFixedFinalInPlace`,
`solveUntilFinalInPlace` take `f t x dx` that writes `f t x` into a solver-owned buffer (only these
get an implementation), and `solveFinal`, `solveFixedFinal`, `solveUntilFinal` are defined from
them, so the equality is definitional; `solveFinal_eq` etc. relate them to the storing solvers,
which needs `evals` to count only the calls the integration needs (not the ones that fill the last
`dxs` entry). All bodies and proofs not yet implemented are `sorry` until the
area is implemented.

*As built (Phase 2: fixed-step solvers).* `solveFixed`, `solveFixedFinal` and
`solveFixedFinalInPlace` are implemented in `ODE/Impl/Fixed.lean`.
- One in-place `fixedLoop` with a `record` observer: the unit observer for the final-state solver
  and the storing one (`fixedStore`) for `solveFixed`; the state path is independent of the
  observer, which is what `solveFixedFinal_eq` and `solveFixed_eq_iterate` use.
- Buffers: one per stage, the stage argument, and `x0` as the state, updated in place by
  `addCombination` (`combine` without the leading `copyInto`, same axpys in the same order);
  allocated once.
- Grid: node `tₙ = t0 + n h` computed from `n`, so the last node is exactly `t1` (`t` is `t0` for
  `steps = 0`).
- `dxs` rule: the first stage when `c₀ = 0` (first-stage-is-derivative), otherwise one extra call
  of `f`; the extra calls are not counted in `evals = steps * stages`.
- Grönwall route for `solveFixed_error_le`: `rkStep` is `(1 + hΛ)`-Lipschitz
  (`rkStep_lipschitz`, with the constant `rkIncrementLipschitz`, `Theory/Lipschitz.lean`), the local error is `C h^(p+1)`, and
  `iterate_error_le` (`Theory/Gronwall.lean`, a direct induction) gives the global bound.
No new NumLean gap came up in this phase.

*As built (Phase 3: adaptive solver).* `solve`, `solveFinal` and `solveFinalInPlace` are implemented
in `ODE/Impl/Adaptive.lean` on one in-place `adaptiveLoop` with an observer (unit for the
final-state solvers, `fixedStore` for `solve`); the result does not depend on the observer.
- Attempt kernels (`Impl/Attempt.lean`): the embedded pair, and step doubling for methods without
  `bHat` (one scratch buffer more than the embedded path). Stage 0 is shared across retries and by
  the first half step. FSAL (`dopri5`, `tsit5`) is behind a run-time check `fsalReady`.
- Control (`Impl/Control.lean`): SciPy's controller (0.9, 0.2, 10, exponent `−1/q`), the initial
  step of `select_initial_step`, `minStep` checked on the controller's `|h|` before shortening,
  `maxStep` capping every step. Two exact zero tests are marked GAP(N18).
- `evals` as in the module docstring (`dopri5`: SciPy's `nfev`); `dxs` from the first stage, else
  one uncounted `f` call.
- Spec: `solve_accepted`, `solve_ts_strictMono` (via induction principles over the loop),
  `solve_error_le` (the variable-step Grönwall lemma `chain_error_le`). `solve_tendsto` stays
  `sorry` (`Proof: hard`).
No new NumLean gap came up in this phase.

*As built (Phase 4: dense output and events).* `Result.eval` is the cubic Hermite interpolant of
the accepted points and `dxs` (`ODE/Impl/Dense.lean`), with a direction-aware binary search for the
piece (`findStep`); outside the nodes the end pieces extend. Its error on an accepted step is
the sum of the remainder `M₄/24 (t − a)²(b − t)²` and a term for the data error: the stored
derivatives are `f` at the stored points (`solve_dxs`), so the data error is `L` times the state
error (`norm_hermite_error_le`, in a continuous seminorm such as `rnorm`), proved by Cauchy's
remainder with Rolle and a Hahn–Banach functional dominated by the seminorm, not an integral Peano
kernel.
Events are one more argument of the single adaptive loop (`EventStep`, `noEvent`, `solveWith`,
`solveFinalInPlaceWith`): the check runs in the acceptance branch, after the observer.
`solveUntil` and `solveUntilFinalInPlace` (`ODE/Impl/Event.lean`) test `g` for a sign change between
accepted points and locate the root by Brent (default `Roots.Config`) on `g` along the step's Hermite
interpolant; the stages give the end derivatives, otherwise one counted `f` call each. The located
point is the last entry. The exact bracket test is marked GAP(N18). Event times are third order in
the step (the interpolant), so a coarse step locates worse than a method with a higher-order
continuous extension (SciPy RK45's is order 4). Spec: `solve_eval_node`, `solve_eval_error_le`,
`solveUntilFinalInPlace_eq`, `solveUntilFinal_eq`. No new NumLean gap came up in this phase.

*As built (Phase 5: large states, examples and benchmarks).* No change to the implementation: the
final-state in-place path was already `O(state)`, and the tests now measure it. The method-of-lines
heat equation in 1D (`Examples.heatRhs`, `heatInit`, `heat`, `heatFixed`, `heatUntil`) is the large
state: `n = 2001` unknowns, an in-place right-hand side that writes `du` element by element, and
an exact semi-discrete solution (two eigenvectors of the discrete Laplacian) as the reference.
Findings:
- The in-place solvers agree bitwise with the out-of-place and storing ones on all five fields, and
  `dopri5` reproduces SciPy RK45's accepted count, rejected count and `nfev` on this state too.
- Memory is independent of the step count (`2048 kB` of peak growth for 10³ and 10⁴ RK4 steps at
  `n = 4000`, against `65544 kB` for the storing solver), and no state-sized buffer is allocated per
  step (`0` per RK4 step and per accepted or rejected attempt; `5` per storing step). Small objects
  remain: `99` per RK4 step, `6` per `axpy`/`copyInto` (a `Layout` constructor and NumLean's shape
  and stride objects). Method: §8.
- The problem is stiff (`4/Δx² = 1.6e7`): explicit steps are limited by stability, `~5000` steps for
  `t1 = 1e-3`, which is why the tests use `t1 = 1e-5` and `heatUntil` is tested at `n = 51`.
- Benchmarks (`bench/problems/ode.explicit*.json`, Lean and SciPy RK45 runners): same steps and
  `evals` as RK45 on all four problems; the storing `solve` is about 4 times faster than `solve_ivp`
  on the three small ones and equal on the heat equation (timings in the ODE plan note, taken under
  load, not final).
The pure examples (`lotkaVolterraFinal`, `lotkaVolterraRK4Final`, `lotkaVolterraEventFinal`,
`lotkaVolterraStep`, `lotkaVolterraStepError`, `lotkaVolterraErrorNorm`) cover the entry points that
had none. No new NumLean gap came up in this phase.

*As built (generalization plan, Phase 4).* The explicit solvers are generic in the state:
`{X} [AddGroupOps X] [SMul R X] [Axpy R X]`, `[CopyInto X]` (`SciLean.CopyInto` in `Basic.lean`, with
`LawfulCopyInto`) only on the in-place and final-state entry points, and a trailing `errNorm : ErrorNorm R X`
(`ODE/ErrorNorm.lean`: `wrms` over `HasFlatRepr`, the default at `R^[I]`, and `normwise` over `RNorm`) on the
adaptive and event ones, tested by `errNorm.eval rtol atol x xNew e ≤ 1` and used by `initialStep`. The pure
`step`, `stepError`, `solveFixed`, `solve` and `solveUntil` take no `CopyInto`: they run the in-place kernels
with `Impl.ODE.copyByValue`, so the state is shared and the first write copies (`s - 1` more state-sized buffers
per step than in place; the in-place solvers are unchanged, `testHeatMemory`). Numbers at `R^[I]` are unchanged.
The Spec is at a generic `X` (`AddCommGroup`, `Module ℝ`, `Axpy ℝ` with `LawfulAxpy`), the error bounds in
`rnorm` with `[LawfulRNorm X]` (N24) and a seminorm in the Theory, error control for any
`errNorm`; `solve_tendsto` stays at `ℝ^[I]`. Tests: a product state, a nested tensor and a complex
Schrödinger model with real time (`Complex64^[I]`, `normwise`).

*As built (stiff plan Phase 1 skeleton): implicit methods.* `ODE/Implicit.lean` and the
types in `ODE/Types.lean` add the mass-matrix problem `M x' = f t x` (constant linear `M`, assumed invertible and applied through `StageSolver.applyMass`; singular
`M`, i.e. DAEs, is left to a later plan) with the methods `ImplicitMethod` (`theta`, `backwardEuler`,
`crankNicolson`, `sdirk2`, `esdirk32`, `esdirk43`, `bdf`, `customDIRK`; tableaus as data, the θ
family as a two-stage ESDIRK) and a stage-solver oracle `StageSolver R I σ` with the split
`applyMass` / `jacobian` / `factor` / `solve` (`M` lives only in the oracle: no solver takes a mass
argument): the nonlinear stage equations `M z − h aᵢᵢ f(t + cᵢ h, x + z) =
rhs` are solved by simplified Newton (rate `Θ = ‖Δₖ‖/‖Δₖ₋₁‖`, the divergence and slow-convergence
tests of `stepImplicit`'s docstring), the oracle solves `W δ = r` with `W = M − hγ J` frozen
per step. The adapters are `StageSolver.dense` (LU of `M − hγ J`, `M` assembled once from the mass operator; once per `(hγ, J)`) and
`StageSolver.krylov` (GMRES with right preconditioning, `tol ↦ rtol`). Solvers: `solveImplicit`,
`solveImplicitFixed`, the final-state `solveImplicitFinal`, `solveImplicitFixedFinal` and their
in-place forms; error estimates by step doubling (θ family), the filtered embedded pair
(`W⁻¹ ∑ (bᵢ − b̂ᵢ) gᵢ`, SDIRK/ESDIRK) and the predictor–corrector difference (BDF); the
elementary step controller of the explicit solver with a `keepStep` dead zone for factorization
reuse. The bodies are `sorry` until Phases 2–6. Theory (Mathlib only,
`Internal/Theory/{Implicit,ImplicitStability,BDF}.lean`): the DIRK and θ step relations, the
order conditions and stiff accuracy as real identities, the stability function, variable-step
BDF2 and its zero stability. Statements
(`ImplicitMethodsSpec.lean`, `ImplicitSpec.lean`): closed forms of the one-step relations, orders,
stability functions and `R(∞)`, the stage residual bound `‖z − zs‖ ≤ ‖M⁻¹‖ r/(1 − |hγ| L ‖M⁻¹‖)`
(proved), global errors, the accepted-step characterization.
`Proof: hard`: BDF2 zero stability, the DIRK order theorem.

### 5.6 Optimization

Optim.jl's architecture, as ported to SciLean (`SciLean/Numerics/Optimization/Optimjl/`), kept;
its representation changed (§10).

```lean
structure OptimProblem (R I) where
  obj : DiffObjective R I         -- `Objective` for derivative-free methods
  x0 : Tensor R I
structure OptimOptions (R : Type) extends SolveOptions where
  xtol : Tol R := ⟨0, 0⟩          -- ‖xₖ₊₁ − xₖ‖ ≤ abs + rel ‖xₖ‖
  ftol : Tol R := ⟨0, 0⟩          -- |fₖ₊₁ − fₖ| ≤ abs + rel |fₖ|
  gtol : Tol R := ⟨1e-8, 0⟩       -- ‖∇f‖∞ ≤ abs   (Optim.jl g_abstol = 1e-8)
  allowFIncrease : Bool := false
  successiveFTol : ℕ := 1
structure OptimSolution (R I) where
  x : Tensor R I
  f : R
  gNorm : R
  xConverged fConverged gConverged : Bool
  retcode : Retcode
  stats : Stats

/-- Line search on `φ(α) = f(x + α d)`, given `φ(0)`, `φ'(0) < 0` and an initial step. -/
class LineSearch (LS : Type) (R : Type) where
  search : LS → (φdφ : R → R × R) → (φ0 dφ0 α0 : R) → LineSearchResult R
structure LineSearchResult (R) where
  α : R
  φα : R
  dφα : R
  evals : ℕ
  ok : Bool
structure BackTracking (R) where c₁ : R := 1e-4; ρHi : R := 0.5; ρLo : R := 0.1; maxIters : ℕ := 1000; order : ℕ := 3
structure StrongWolfe (R) where c₁ : R := 1e-4; c₂ : R := 0.9; αMax : R := 65536; maxIters : ℕ := 30  -- Nocedal–Wright 3.5/3.6, cubic zoom

structure GradientDescent (LS : Type) where linesearch : LS
structure BFGS (LS : Type) where linesearch : LS              -- dense inverse Hessian
structure LBFGS (LS : Type) where m : ℕ := 10; linesearch : LS  -- two-loop recursion, ring buffers `R^[m, n]`
structure NewtonOpt (LS : Type) where linesearch : LS          -- `HessObjective`, LU (Cholesky later)
structure NelderMead where …                                    -- `Objective` only
structure BrentMin where …                                      -- univariate minimization (golden section + parabolic)
```

Univariate: `Optim.minimize1D (f : R → R) (a b : R)` with `BrentMin` (shares the bracketing
skeleton and `Retcode`s with `Roots.Brent`), golden section.

**Spec and theorems.**

- L1: `IsMinOn`, `IsLocalMin`, stationarity `‖∇f x‖ ≤ g`.
- Line search: on `ok = true` the result satisfies Armijo (`φ(α) ≤ φ(0) + c₁ α φ'(0)`) and, for
  `StrongWolfe`, `|φ'(α)| ≤ c₂ |φ'(0)|` (proved: they are the acceptance tests).
- Gradient descent with Armijo backtracking on an `L`-smooth function bounded below:
  `∑ₖ ‖∇f xₖ‖² < ∞`, hence `liminf ‖∇f xₖ‖ = 0` (proved target; descent lemma from the mean
  value theorem).
- BFGS: the inverse-Hessian update preserves positive definiteness when `yᵀs > 0` (proved
  target, `Matrix.PosDef`); with strong Wolfe `yᵀs > 0` holds (proved). L-BFGS two-loop
  recursion equals applying the recursively defined `Hₖ` (named `Prop` or proved); descent
  direction (follows).
- Newton step equals `−(∇²f)⁻¹ ∇f` at `ℝ` (proved, via LU spec).
- Driver theorem gives: the result is an iterate of the specified step (all methods).
- Nelder–Mead: tested only.

*As built (Phase 4).* The sketch above is superseded by the base file `SciLean/Optimization.lean`:
a `Method`/`LineSearch`/`Config` interface, one generic descent loop (`Impl/Descent.lean`) for
`gradientDescent`, `bfgs`, `lbfgs` and Newton, and no `OptimProblem`/`Retcode` records. The line-search
parameters differ from the sketch: backtracking is pure halving-type trial steps `1, ρ, ρ², …` (at most
1000 trials, accepted by `armijoOk`: Armijo and `φα ≤ φ0`, no `ρHi/ρLo/order` interpolation); strong
Wolfe has `αMax = 65536` and at most 30 trials in each of the bracketing and zoom phases; `Config`
tolerances are plain scalars. The proved statements are those of the Spec files (`gdStep_rate`
and `minimize1D_converged` ended up `Proof: routine`).

*As built (generalization plan, Phase 6).* `Optim.minimize` is on a general `X`
(`[AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]`, `fg : X → R × X`, `Result R X`).
`Method` is split: `gradientDescent ls | lbfgs memory ls`; BFGS is the entry point
`Optim.minimizeBFGS fg x0 ls cfg` at `R^[I]`, and Newton, Nelder–Mead and the 1D methods stay `R^[I]`.
The line-search trials are `Axpy.axpy α d x`, the slopes `Inner.inner`. The L-BFGS history is a ring
`S Y : Array X`, `ρ : Array R` (grown by `push` up to `memory`, then `Array.set`), the two-loop
recursion uses `Inner.inner`, `Axpy.axpy`, `•` and `Neg`. The Spec theorems are at a generic `X`
(`gdStep_rate` through `WithLp 2 X`; `minimize_converged` with `rnorm = norm₂` as a hypothesis).

### 5.7 Finite differences, ENO/WENO and conservation laws

Not an area of the first fill plan. `ai/notes/scilean_reborn_findiff_plan.md` adds the area
`FiniteDifferences` (namespace `FinDiff`): Fornberg stencils, numerical differentiation of
functions (fills `diff.finite`), grid operators with Dirichlet, Neumann, periodic and one-sided
boundaries, ENO/WENO reconstruction, scalar conservation laws by the method of lines (the ODE
area is the only time integrator; the SSP tableaus are `ODE.Method.custom` data) and compact
schemes. Its algorithms, conventions (grids, boundaries, ghost cells), the proved and measured
statements and the phases are in the plan; this section is only the pointer.

*As built (Phase 2).* `fornberg` fills the flat table `C[j][d]` of the Lagrange basis
derivatives node by node (`nodeStep`: the new row first, then the old rows with `d` descending),
`O(k² m)`, with `k ≤ m` returning `0`. `Stencil.apply` / `applyInPlace` is one loop over the
nodes that writes each entry once and divides by `h ^ derivative`, computed once. A node whose
stencil fits reads `u` directly for every `Boundary`; otherwise the boundary reads are ghost
values (periodic: index modulo `n`; Dirichlet: linear extrapolation; Neumann: mirror, clamped to
the nearest node when beyond the grid). `oneSided` uses the window of the `w = min (max k (order + derivative)) n` nearest nodes
(`Stencil.windowWidth`; decided 2026-10-16, so that the boundary rows keep the formal order: `k`
for the one-sided and non-symmetric stencils, one more for a centred one with odd `k - derivative`;
`0 … w-1` at the left, `n-w … n-1` at the right) with Fornberg weights precomputed once per
boundary node; for `n < w` the window is the whole grid. The area uses
`LinearAlgebra.solveTridiagonal`, `solveCyclicTridiagonal` and `cg`, and `ODE.solveFixed`.

*As built (Phase 3).* `derivative` is a loop recursing structurally on the levels left (so a
run with fewer levels is a prefix of a longer one) that keeps one row of the Richardson table
(`levels + 1` entries, updated in place, the value the last diagonal entry). The first step is
`machinePrec ^ (1 / (order + derivative)) · max 1 |x|`, divided by `factor` at each level. The
stopping rules are `|hⱼ| ≤ machinePrec · max 1 |x|` or a non-finite quotient (`stepTooSmall`),
`error ≤ atol + rtol · |value|` (`converged`) and the last level (`maxLevels`); an increasing
estimate does not stop the loop. Every point is evaluated once: a flat cache of `(levels + 2) · k`
values holds the value of each nonzero-offset point, and a point whose offset is an earlier
offset times `factor ^ d` (only for `1 < factor`) reads it instead of calling `f`; a zero offset
is `f x`, computed once. `gradient` and `jacobian` loop over the coordinates with one working
copy of `x` (set the coordinate, call `f`, restore: no copy per evaluation, `O(n)` besides `f`),
each coordinate with its own automatic step; `jacobian` accumulates all components of one
evaluation into a flat array, so it costs one gradient's evaluations. `hessian` computes each
pair `i < j` once from four points, `/ (4 hᵢ hⱼ)`, and writes both `[i, j]` and `[j, i]`
(`1 + 2 n²` evaluations, symmetric bitwise).

*Added for the stiff ODE plan (owner's decision, 2026-10-19).* `jvp` / `jvpInPlace` are the public
directional difference `Df(x) v ≈ (∑ₗ wₗ f (x + (oₗ h) v)) / h ^ s.derivative` (default `forward1`,
automatic step `machinePrec ^ (1/(order+1)) (1 + ‖x‖)/‖v‖`, `0` for `v = 0` without calling `f`,
a known `f x` passed as `fx`, so `forward1` costs one evaluation); `jvpInPlace` takes an in-place
`f` and the buffers (shifted point, `f x`, `f` output, result) from the caller, one pass per update
(`updateInto`), and `jvp` is defined from it, so `newtonKrylovInPlace` allocates nothing per product.

*As built (Phase 4).* The node sums of Phase 2 exist in a reader-generic form (`nodeSumBy`, a reader
`get : ℤ → R` in place of `getIn u`; `nodeSum = nodeSumBy … (getIn u)` by `rfl`), so one kernel serves
a vector, a column and a row. The axis operators read the flat row-major copy of `R^[n, m]` (`(i, j)`
at `i * m + j`, as `QR.flatIdx`): `applyAxis` along an axis applies the 1D node sum to every line, and
`laplacian2D` is the one-pass kernel `applyAxisSumInPlace` that writes `axis0Value + axis1Value` per
node, with no grid temporary (an interior node is summed by a tail loop over natural-number flat
indices, the boundary nodes by `nodeSumBy`). `toMatrix` applies the operator with `Boundary.homogeneous bc`
(boundary values 0) to the unit readers `eⱼ`, `O(n² k)`, and `apply` is `toMatrix *ᵥ u + apply 0`.
`tridiagonal` has two rules: for `periodic` it sums the weights by offset class `−1, 0, 1` on every row
(repeated offsets add up, entries wrap into the corners), otherwise it reads the entries `(i, i−1)`,
`(i, i)`, `(i, i+1)` of the same `matEntry` as `toMatrix` (so the band equals the matrix bitwise) with
`lower[0] = 0`, `upper[n−1] = 0`. `poisson1D h f left right` solves `−laplacian1D = f` by
`solveTridiagonal` on the negated band, with the boundary values moved to the right-hand side.

*As built (Phase 5).* The five window formulas (`eno2Window`, `eno3Window`, `weno3Window`, `weno5Window`,
`wenoZ5Window`) give the value at the right interface of the centre cell of five cell averages `v0 … v4`: the
substencil values `qₖ` are the coefficient tables `c_{rj}` (ENO picks the shift by the undivided differences, ties
to the left; WENO computes `βₖ` of Jiang–Shu, `αₖ`, and `(∑ αₖ qₖ)/∑ αₖ`), with `x ^ 2` as `sq` and `(ε + β) ^ p` as
`powNat` to avoid libm `pow` at `Float`. `interfaceValues method get i` is generic in the reader `get : ℤ → R` and
returns `(u⁻, u⁺)`, the second one the same formula on the mirrored window `get (i+3) … get (i-1)`, so Phase 6 can
reuse it on split fluxes. The ghost reads are `Stencil.read bc 1` (periodic modulo `n`; Dirichlet linear
extrapolation; Neumann at unit spacing; `oneSided` the nearest cell), used only where the window leaves
`2 ≤ i`, `i + 3 < n`; the interior reads `ū` directly. `reconstructInPlace` is a single `for_all_fast` loop that
writes each entry of both buffers once and never reads them.

*As built (Phase 6).* `rhsInPlace` computes the global speed `α = maxᵢ |f' uᵢ|` once, then runs one loop
over the interfaces `i + 1/2` that carries `F_{i-1/2}` in its state and writes `-(F_{i+1/2} - F_{i-1/2}) / h`
(each interface flux is computed once, `dst` is never read). `interfaceFlux` takes the six cells `i-2 … i+3`;
`.weno` evaluates `law.flux` once per cell of the window (six calls per interface, not shared between
interfaces), splits `f^± = (f ± α c) / 2` and adds `windowValue` of `f^+` and of the mirrored `f^-`; `.muscl`
evaluates the flux of the two limited states. Where `2 ≤ i` and `i + 3 < n` (the interior fast path) the cells
are read directly, elsewhere through `Stencil.read bc h u` at the real spacing `h` (periodic, Dirichlet linear
extrapolation, Neumann with a derivative at spacing `h`, `oneSided` the nearest node). The MUSCL slope
`φ(r) (c - b)` with `r = (b - a) / (c - b)` tests `c - b = 0` exactly (slope `0`; no epsilon).
`sspRK2` has the arrays of Heun's method; `sspRK3` has `a = [[0,0,0],[1,0,0],[1/4,1/4,0]]`,
`b = (1/6, 1/6, 2/3)`, `c = (0, 1, 1/2)` (the Shu–Osher form in Butcher form), so an `ODE.Method.custom` step is
the convex combination of Euler steps (`sspRK2_step`, `sspRK3_step`). Performance: `@[specialize law]` on
`rhsInPlace` and `globalSpeed` removes the closure calls and boxing of `law.flux` (§8); the benchmark
`pde.conservation` (Burgers, WENO5 + SSP-RK3, `n = 10⁴`, `t = 1`) runs at `≈ 52 ns` per interface, about 2×
faster than vectorized NumPy.

*As built (Phase 7).* `Impl.FinDiff.Compact.bands c periodic n` writes the arrays `(lower, diag, upper)` in one
`for_all_fast` loop (`diag = 1`; periodic: `lower = upper = α`; closed: the coupling `narrowCoupling c` in rows `1` and
`n - 2`, `cl.α₀` at the ends, `α` elsewhere), and `rightSide` is `Stencil.applyInPlace c.rhs .periodic` for the periodic
case and, for the closed one, one loop that writes each row once: the closure reads `u[0] … u[3]` (`u[n-1] … u[n-4]`
mirrored with the sign `(-1) ^ m`), rows `1` and `n - 2` use the narrow scheme (`first4` / `second4`, nearest
neighbours), the others the interior stencil with the reads through `Stencil.read` at the real spacing. `applyPeriodic` is
`solveCyclicTridiagonal`, `applyClosed` is `solveTridiagonal` (and `none` for `n < 4` or without a closure). At ℝ the
solve is the unique solution of the Theory matrix (`cyclicMatrix`, `closedMatrix`), strictly diagonally dominant for
`|α| < 1/2`, `|α₁| < 1/2`, `|α₀| < 1`; Lele's closures `α₀ = 2` and `α₀ = 11` are not, and their solvability is proved
by an invariant on the pivots of the Thomas sweep (`second4` needs `n ≥ 5`: at `n = 4` its system is singular).
Performance: building the bands by `Tensor.ofFn` with a lambda boxed every entry (11.5 of 34 ms at `n = 10⁵`); the loop
makes it 1.3–1.8 ms. The benchmark `pde.compact` (`first6`, `n = 10⁵`) is about 1.3–1.7× SciPy (`solve_banded` with
Sherman–Morrison); the cyclic solve of `LinearAlgebra` (closures in its `Tensor.ofFn` copies) dominates the rest.

## 6. How the areas use each other

| User | Uses | How |
|---|---|---|
| Quadrature | Root finding | Gauss–Legendre nodes = roots of `Pₙ` by `SafeNewton` |
| Quadrature | Interpolation | interpolatory weights spec (`∫ Lagrange.basis`); exact `integral` of `Interp1D` values |
| Quadrature | Domain | affine/infinite transports of rules |
| Interpolation | Linear solves | spline moments by `Tridiag.solve` |
| Interpolation | Root finding | inverse evaluation / crossing of an interpolant (events) |
| Root finding | Interpolation | Brent's inverse quadratic interpolation is Lagrange interpolation of the inverse (spec) |
| Root finding | Linear solves | Newton systems |
| ODE | Root finding | implicit stages (`SimplifiedNewton`), event location (`Brent` on dense output) |
| ODE | Linear solves | `W = I − hγJ` factorized once per step |
| ODE (implicit, stiff plan) | Linear solves | `StageSolver.dense`: LU of `M − hγ J` through `LinearAlgebra.LU.factor` / `solve`; `StageSolver.krylov`: `gmresInPlace` on `v ↦ M v − hγ J v` |
| Root finding (Newton–Krylov) | Linear solves, Finite differences | inner solves by `gmresInPlace`; the fallback Jacobian-vector product `FinDiff.Derivatives.jvpInPlace` (imports only `FiniteDifferences.Derivatives`) |
| ODE | Interpolation | dense output (`CubicHermite`, DP5 continuous extension) → `ODESolution` is an `Interp1D` |
| ODE | Quadrature | integrals of the solution via `Interp1D.integral` or `Quad.integrate` on dense output |
| Optimization | Interpolation | cubic/quadratic interpolation steps in line searches (`CubicHermite` minimizer) |
| Optimization | Root finding | `BrentMin` shares Brent's bracketing machinery; Newton via LU |
| Optimization | ODE + Quadrature | objectives (parameter fitting, final phase) |
| all | Core | `Tol`, `Retcode`, `Stats` (inner stats added to outer), `Iteration` driver, callbacks |

Nested solvers report into the outer `Stats` (`stats := stats + inner.stats`) and translate inner
failures into outer return codes (Newton `singular` inside an ODE step → step rejected with
smaller `h`; repeated → `.singular`).

## 7. Automatic differentiation

NumLeanAD (being rebuilt on `SymM` data synthesis, `~/Documents/NumLeanAD/ai/notes/data_synth_symm_plan.md`)
is not a dependency now. The design prepares three plug-in points:

1. **Oracles.** `DiffFn`, `JacFn`, `DiffObjective`, `HessObjective`, `ParamODEProblem.jacX/jacP`
   are plain fields. NumLeanAD will provide constructors such as
   `DiffObjective.ofAD (f) (h : HasRevFDeriv … := by data_synth)` with a bridge theorem
   `HasRevFDeriv … → DiffObjective.Lawful`; all convergence theorems take `Lawful` hypotheses, so
   they apply to AD-generated oracles unchanged. Until then: hand-written derivatives (tests,
   final example) or finite differences (no theorem).
2. **Differentiating through solvers.** All implementations are generic in `R`, written as pure
   code (no `IO`, no `ST` in the math), with comparisons only through `rle`/`rlt` and loops that
   have fold specifications. So forward mode by a dual-number scalar (a `RealModelOps` instance for
   duals, NumLeanAD's job) and source transformation both see ordinary Lean functions.
   Adaptive control flow (step rejection, line-search branches) is piecewise; derivatives are
   those of the executed branch, which is the standard (and documented) semantics.
3. **Derivative rules of solution maps** (implicit differentiation instead of differentiating
   iterations), stated in the spec layer so NumLeanAD can register them as rules later:
   - root: `x*(θ)` with `F(x*(θ), θ) = 0`: `Dx* = −(∂ₓF)⁻¹ ∂_θF` (Mathlib's implicit function
     theorem, `HasStrictFDerivAt.implicitFunction`);
   - ODE: forward sensitivities `S' = ∂ₓf S + ∂ₚf`, `S(t₀) = ∂ₚx₀` (implemented in Phase 14 as an
     augmented ODE using `ParamODEProblem`; adjoint method later);
   - quadrature: differentiation under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`);
   - optimization: `∇ₚ min = ∂ₚf(x*, p)` (envelope theorem) and `Dx* = −(∇²ₓf)⁻¹ ∂ₚ∇ₓf`.
   Phase 14 states them as named `Prop`s or theorems, with the forward-sensitivity ODE proved
   against its spec.

## 8. Performance strategy

Binding rules (from FMM `PERFORMANCE.md`, measured there):

- Hot loops: `for_all_fast i in a...b do` with ≤ 6 `let mut` scalars, or tail recursion with
  scalar arguments; never core `for` with mutable tuples in hot code. `for_all_fast` is `Id`-only
  and has no `break`: early exit loops (Newton, line search, step control) are outer loops over
  BLAS-level operations, where per-iteration overhead does not matter, written as `Iteration`s.
- Vector work through NumLean's tensor operations (`+`, `•`, `dot`, `*ᵥ` = GEMV/GEMM), which
  mutate their left operand in place when it is unique (`x + y` writes into `x`). Local fused
  helpers in `Core/VecOps.lean`: `axpy a x y` (= `y + a • x` without a temporary), `axpby`,
  `lincomb` (GEMV over a stage matrix), `maxAbs`, `wrmsNorm` (one pass), with lemmas at lawful `R`
  (gap N7: belong in NumLean).
- Uniqueness: one owner per buffer; read sizes/values before passing a tensor on (FMM: reading
  after passing forced copies); state structures updated with `{ s with … }` in tail position.
- No product-index access `A[(i, j)]` in loops (gap N11): flat `Fin (m*n)` index and
  `Tensor.reindex`.
- Comparisons only via `rle`/`rlt` (gap N3). Literals hoisted (gap N4): constants in tables built at
  `init`.
- Batching: integrands may be given batched (`R^[k] → Tensor R (Fin k × J)`), evaluated once per
  segment (15 nodes); ensembles of ODEs as one state `Tensor R (Fin m × I)`; Jacobians as dense
  GEMM-friendly matrices; L-BFGS memory as `R^[m, n]` ring buffers (two GEMVs per two-loop instead
  of `m` dots).
- Allocation budget per step, stated per phase and checked by reading the generated C
  (`.lake/build/ir/**.c`: `lean_alloc_ctor`, `lean_box_float`, `Float_ofScientific`,
  `lean_apply_*` in the specialized copy).
- Closures in structure arguments (measured, finite differences Phase 6, `pde.conservation`): the
  compiler specializes on instances and on function-typed arguments, not on a structure whose fields
  are functions (`ConservationLaw.flux`/`speed`), so the generic `Float` copy calls such a field by
  `lean_apply_1` with a boxed argument and result. `@[specialize law]` on the Impl definition
  (`Impl.FinDiff.rhsInPlace`, `globalSpeed`) gives each call site with a known law (a constructor or
  an `@[inline]` constant) its own copy with direct unboxed calls: `4.3×` faster there. Do not
  specialize on arguments that carry literals (a `Scheme` with `ε = 1e-6`): the copy rebuilt the
  literal by `Rat.ofScientific` on every pass of the loop, which was slower than the closures.
- Counting allocations at run time (measured, ODE Phase 5, `testHeatMemory`):
  `IO.getNumHeartbeats` counts only the small objects that compiled code allocates inline
  (constructors, closures, boxed scalars). Arrays and `FloatArray`s of any size come from
  `lean_alloc_object`, a plain `mi_malloc` without a heartbeat. So buffer allocations are counted
  as minor page faults (`/proc/self/stat`) in a child process with
  `MIMALLOC_DISALLOW_ARENA_ALLOC=1 MIMALLOC_ALLOW_THP=0`: there, a buffer of `1 MiB` or more gets
  fresh pages on every allocation. Peak memory is `VmHWM` after `5` is written to
  `/proc/self/clear_refs`, measured in a fresh process, because memory freed earlier in the same
  process hides growth.
- Measured (ODE Phase 5, heat equation `n = 2001`, `t1 = 1e-3`, `dopri5`, ≈ 33 µs per evaluation of
  `f` including all solver work, 33776 evaluations): the in-place right-hand side is 1.6–3.7 times
  faster than the `Tensor.ofFn` one at the same `evals`, and it is as fast as SciPy RK45 with a
  vectorized numpy right-hand side (taken under load; not final). Memory and allocations: above.
- Measurement: `lake exe scileanbench` (compiled; `#eval` cannot call NumLean's native kernels at
  full speed), minimum of ≥ 3 runs, results forced, machine load checked (`uptime`). Reference
  points: SciPy/NumPy on the same machine (available: SciPy 1.16.2) for the same problem, and
  a hand-written Lean `Float` loop as the floor.

## 9. What is proved, what is tested, and why

| Kind of statement | Proved | Tested only | Why |
|---|---|---|---|
| impl at `ℝ` = L2 spec (steps, rules, factorizations) | ✓ | | the point of the project; finite per-op lemmas |
| driver: result = iterate of step, invariants | ✓ (once) | | generic, cheap, reused everywhere |
| invariants (brackets, partitions, accepted ODE steps, Armijo on success) | ✓ | | direct from the code's own checks |
| exactness (quadrature degrees), interpolation conditions, order conditions | ✓ | | algebra (`norm_num`, `decide` at `ℚ`) |
| convergence theorems (bisection, one-step methods via Gronwall, scalar Newton, contraction, GD) | ✓ (targets) | | Mathlib has the tools (IVT, Taylor, discrete Gronwall, Banach) |
| hard analysis (Kantorovich, Butcher series in general, spline O(h⁴), Gauss error, L-BFGS superlinear) | named `Prop` | ✓ | long proofs; not needed to use the library |
| Float rounding, overflow, NaN | | ✓ | out of scope (as FMM) |
| heuristics (step control, line-search efficiency, error-estimate reliability) | | ✓ | not theorems; checked on standard test sets |
| performance | | ✓ (bench) | measured, with allocation checks |
| reference values | | ✓ | closed forms, DLMF/Abramowitz–Stegun tables, SciPy/Julia outputs, Hairer's test set |

Tests state where each reference value comes from. Run-time tests are in
`SciLeanTests/<Area>.lean` as `run : IO Unit` (throws on failure) and are called from
`SciLeanTests/Main.lean`; compile-time checks (`example`, `#guard`) also live there.

## 10. Relation to other libraries

| Library | Kept | Changed / dropped |
|---|---|---|
| **Optim.jl** (and SciLean's port) | Method / Options / State / Result split; x/f/g convergence flags and counters; line searches as a separate abstraction (LineSearches.jl: BackTracking with quadratic/cubic interpolation, StrongWolfe); L-BFGS two-loop, BFGS; `successive_f_tol`, `allow_f_increases` | 30 option fields → `Tol` pairs + `SolveOptions`; `g!`-style mutation → pure functions on unique tensors; tracing/printing inside the algorithm → callbacks; `Except LineSearchError`/`panic!` → `Retcode`; SciLean's `AbstractOptimizer` class with 20 methods → `Iteration` + `Algorithm` |
| **DifferentialEquations.jl** | Problem / Algorithm / Solution, `solve(prob, alg; opts)`; integrator interface (`init`/`step`) ≈ `Iteration`; `ReturnCode`; dense output as interpolation; abstol + reltol·max(|u|,|uprev|), RMS norm; PI control; FSAL; events by root finding on dense output | out-of-place RHS first (in-place later if measured); no ensemble/GPU machinery (ensembles are a bigger state tensor); Tsit5 later |
| **QuadGK.jl** | adaptive Gauss–Kronrod (G7K15), global error heap, bisect the worst segment, rtol = √eps default, vector-valued integrands with norms, infinite intervals by `t/(1−t²)`, batched evaluation | segment buffer reuse is automatic (unique arrays); arbitrary precision rule generation later |
| **Roots.jl** | `ZeroProblem` + `solve`, bracketing default, Bisection/Brent/Newton/Secant, xatol/xrtol/atol/rtol | Roots.jl's bit-level bisection for Float (later); A42/ITP later |
| **Interpolations.jl** | integer-coordinate core (BSpline on `1…n`) + `scale` to physical coordinates = the vision's canonical domain + transport; extrapolation modes; `Gridded` nonuniform | B-splines of higher degree later; we start with linear, Hermite, natural/clamped spline, barycentric |
| **SciPy** | breadth roadmap (integrate, interpolate, optimize, linalg) as in the vision | — |
| **SciLean** (legacy, dormant) | ODE steppers `R → R → X → X` and `odeSolveFixedStep`; `IsOdeStepper` (consistency) idea; `odeSolve` as a noncomputable spec; `linearInterpolate1D (f : ℤ → X) (x : ℝ)` on integer coordinates; Newton with the inverse Jacobian as an argument; `solve x, f x = y` / `argmin` notation for specs | `sorry_proof` everywhere, `limit`-filter statements (replaced by explicit rates), container-polymorphic `VectorType X`, `RealScalar`/`AdjointSpace` hierarchy, `HasRevFDeriv` inside `ObjectiveFunction` (replaced by oracle + `Lawful`), `Axpby` simp-based fusion (fused helpers are explicit) |

## 11. Open design questions (with recommendations)

**Q1. Spec scalar: `ℝ` only, or any lawful `R`?** Power iteration (`NumLean/Power3.lean`) states
specs over a lawful `R` with `inferRCLike`. Any lawful `R` is isomorphic to `ℝ` (`requiv`), and
Mathlib's theorems are stated over `ℝ`. *Recommendation:* specs over `ℝ`; transfer theorems at
`R = ℝ`. Generalize later only if a use appears.

**Q2. State type.** *Recommendation:* `Tensor R I` with any `[IndexType I nI]`; tests mostly
`R^[n]`. Not abstract vector types (rejected), not only `R^[n]` (ensembles and structured states
need product indices).

**Q3. Machine epsilon.** `MachinePrecision` has deliberately no `ℝ` instance. *Recommendation:*
`eps` is an options field (default from `[MachinePrecision R]` through a `default` constructor at
`Float`; at `ℝ` theorems take `eps` as a parameter, often `0`). Stall tests then make sense at
both.

**Q4. One generic `solve` or per-area entry points?** *Recommendation:* both: the generic
`Algorithm` class with `solve`/`solveM` (for generic tooling and theorems), and per-area entry
points with fixed options types (so `opts := {}` and default algorithms work).

**Q5. Callbacks.** *Recommendation:* `ℕ → S → m Control` for any monad `m`; tracing with
`StateM`, printing with `IO`, user-level only. Pure `solve` is `solveM` at `Id` (proved).

**Q6. Out-of-place or in-place RHS.** In-place (`f! du u p t`) matters in Julia; in Lean an
out-of-place `f` returning a fresh tensor costs one allocation of `n` floats per evaluation.
*Recommendation:* out-of-place only, measure in the ODE benchmark (Lorenz `n = 3`, a heat
equation `n = 1000`); add `fInto : R → X → X → X` (destination passing, law `fInto t x out = f t x`)
only if the allocation dominates.
*Measured (ODE Phase 5).* The in-place entry points are part of the base API, and the heat benchmark
(`n = 2001`) shows the allocation does dominate on a large state: 1.6–3.7 times slower out of place
(0.60–1.54 s against 2.02–4.30 s per call under load, same steps and `evals`), and the storing
out-of-place solver allocates 5 state-sized buffers per RK4 step (4 right-hand side results and the
stored state) against 0 for the in-place final-state solver. For small states (`n = 2`, the
Lotka–Volterra rows) the out-of-place right-hand side is fast (about 4 times faster than
`solve_ivp`), so the pure entry points stay the default and the in-place ones are for large states.

**Q7. Tolerance combination.** *Recommendation:* `abs + rel·scale` everywhere (smooth,
standard in ODEs); document the factor-2 difference from QuadGK's `max`.

**Q8. Derivative oracles as `Option` fields or separate structures?** *Recommendation:*
separate structures (`DiffObjective extends Objective`): the requirement is in the type, no run-time
"gradient missing" failure, and `Lawful` predicates attach to exactly what exists.

**Q9. Value types for quadrature/interpolation.** *Superseded: `ValueOps` was replaced by NumLean's
mixins, see §3.* Integrands and interpolated data are `R` or
`Tensor R J`. Options: (a) everything over `Tensor R J` (scalar = `J := Unit`, rank-0 tensors exist
since NumLean's FMM-gaps Phase 3) – one code path, but an allocation per scalar evaluation;
(b) a tiny `ValueOps Y R` class with two instances and a lawful class at `ℝ`.
*Recommendation:* (b). It is not container polymorphism of the rejected kind: no component access,
only linear combinations, two fixed instances, and the spec is over Mathlib normed spaces.

**Q10. Module system.** *Recommendation:* library files use `module` + `public import` +
`@[expose] public section` (NumLean's convention, NumLeanAD's new code); test files are plain
files (no `meta import` needed for `#eval`).

**Q11. Where dense linear algebra lives.** *Recommendation:* the minimal dense LU / triangular /
tridiagonal solves live here (`LinearAlgebra/`), in Lean loops; native LAPACK-style kernels are a
NumLean gap (N9). *Update:* the full area (QR, Cholesky, Schur, SVD, Krylov methods, CG, GMRES) is
now planned in `scilean_reborn_linalg_plan.md`, and its public API skeleton is in place (see the
*As built* note at the end of §5.1).

**Q12. Gauss nodes: spec vs computed.** Computed nodes are not exact roots, so "impl = spec" for
`gaussLegendre n` cannot hold exactly at `ℝ` (finite Newton). *Recommendation:* theorems about
quadrature algorithms are parametric in the rule (`Rule ℝ n`); exactness is proved for spec rules
(explicit small rules, and the abstract Gauss theorem); for computed rules the test checks
residuals `|Pₙ(xᵢ)|` and weights against tables; a perturbation bound (`|Δx|, |Δw| ≤ δ ⇒ error
≤ …`) is a named `Prop`.

**Q13. ODE solution storage.** *Recommendation:* `Array (Tensor R I)` per accepted step (one
allocation per step, simple proofs); a packed growable buffer later if the benchmark shows the
arrays matter (NumLean has no growable tensor; `DynTensor` idea, gap N15).

**Q14. Error estimates in specs.** *Recommendation:* never call an estimate a bound; theorems about
estimates are conditional on reliability (`integral_sub_le_of_reliable`) or a priori with
hypotheses (§4.1).

**Q15. Default algorithms.** *Recommendation:* roots: `Brent` for brackets, `SafeNewton` with a
derivative; systems: damped `Newton`; quadrature: `QuadGK 7`; ODE: `DP5` (non-stiff), `SDIRK2`
(stiff, user choice; no automatic stiffness detection); optimization: `LBFGS (StrongWolfe)`.

**Q16. Forward sensitivities vs AD through the solver for fitting.** *Recommendation:* the final
example uses forward sensitivities (augmented `ParamODEProblem`, hand-written `jacX`/`jacP`), which
is AD-independent, provable against its spec, and the standard method for few parameters.

## 12. NumLean gaps

Found while designing (not worked around silently: each local workaround is marked
`-- GAP(N<k>)` in the code and listed here; nothing in NumLean is edited from this project).

| # | Gap | Why needed | Proposed API (in NumLean) | Local workaround |
|---|---|---|---|---|
| N1 — **fixed upstream in NumLean `ad1570b`**: `RealModelOps ℝ`/`LawfulRealModel ℝ` instances now in NumLean | No `RealModelOps ℝ (Vector ℝ)` / `LawfulRealModel ℝ` instance (the blog post uses `omitted`) | instantiate implementations at `ℝ` for every transfer theorem | `noncomputable instance : RealModelOps ℝ (Vector ℝ) where` and `noncomputable instance : LawfulRealModel ℝ := {}` in `NumLean/Data/Scalars/Real/RealModel.lean` (probed: all fields are inferred) | the same two lines in `SciLean/Core/Real.lean`, plus diamond checks (`RingOps ℝ` from `ROps ℝ` vs from `Field ℝ`) |
| N2 | No `@[numlean_transfer]` simp set; per-op lemmas missing for `RNorm.rnorm` (vs `‖euclideanEquiv x‖`), `Tensor.dot` (vs `inner`), `+`/`-`/`•`/`ofFn`/`getElem` under `euclideanEquiv`; `ofReal_norm`, `ofReal_inv` are `sorry` in `Power3.lean` | `impl = spec` by `simp` | `register_simp_attr numlean_transfer` + lemmas next to `euclideanEquiv_matVecMul` in `Data/Tensor/Algebra/Lawful.lean` | local `scilean_transfer` simp set in `Core/Transfer.lean`, lemmas proved here (to be upstreamed) |
| N3 — **closed**: NumLean's generic `≤`/`<` on `R` are fast (`ROps.instDecidableLE/LT` are `macro_inline`, since `ad1570b`); SciLean's `rle`/`rlt` are removed (2026-11-02) | Generic `≤`/`<` on `R` boxed floats and called the generic instance (FMM P1, ~200 ns vs 10 ns) | every comparison (brackets, step control, line search) | none | none. `req` (`LinearAlgebra/Internal/Impl/Scalar.lean`) stays only as the exact test of the `GAP(N18)` sites |
| N4 — **fixed upstream in NumLean `ad1570b`**: `RatCast Float` correctly rounded, Mathlib's `NNRatCast.toOfScientific` serves generic scalars, no local `OfScientific` needed | No `OfScientific R` for generic scalars; `RatCast Float` = `num.toInt64.toFloat / den.toFloat` is not correctly rounded (1 ulp off for 17-digit constants) and wraps around for numerators ≥ 2⁶³ (a 35-digit Gauss–Kronrod node gives `0.0`) | default tolerances, Butcher and Kronrod tables (the `tsit5` table `Impl/ODE/Tableau.lean` is a user: 17-digit decimals), step-control constants in generic code | `ROps.ofScientific` (or `OfScientific R` in `RealModelOps`) with law `= ((OfScientific.ofScientific m s e : ℚ) : ℝ)` via `ofReal`; correctly rounded `Rat → Float` (`Float.ofScientific` on the decimal) | scoped low-priority `OfScientific R` via `ℚ` in `Core/Scalar.lean`; constants with ≤ 17 significant digits, tested bitwise against Float literals; the exceptional-shift literals `0.75` and `0.4375` of `Schur.francisStep` (`Impl/Schur.lean`; `ofScientific_real` in `Spec/Schur.lean` identifies them at `ℝ`) |
| N5 — **fixed upstream in NumLean `ad1570b`**: `ROps.isNaN/isFinite/isInf` | No `isFinite`/`isNaN` on `ROps` | divergence detection (`Retcode.nonFinite`) | `ROps.isFinite : R → Bool`, law at `ℝ`: `isFinite x = true` | explicit check `x == x && rabs x < big` with `big` an option; documented |
| N6 | `MachinePrecision` has no `ℝ` instance (deliberate) and is separate from `RealModelOps` | stall tests in generic code | none needed; design choice Q3 | `eps` in options |
| N7 — **fixed upstream in NumLean `ad1570b`**: `Axpy`/`LawfulAxpy` (local `axpy` now redundant) | No user-level fused `axpy`/`axpby`/linear combination on `Tensor` (only via `+` and `•`, which allocate the scaled temporary) | RK stage sums, line-search updates, L-BFGS | `Tensor.axpy (a : K) (x y : Tensor X I) : Tensor X I` (mutates `y`), `Tensor.axpby`, lemmas `axpy_eq : axpy a x y = y + a • x` at lawful `K` | local defs in `Core/VecOps.lean` on `TensorRingOps.tensorAxpy` with `Layout.id` (the same code as `instAdd`), lemmas proved here; the ODE kernels use `Axpy.axpy` and `CopyInto.copyInto` (generalization plan, Phase 4: `ODE/Internal/Impl/Vec.lean` is gone; `copyInto` is the `CopyInto` of `Basic.lean`, see N20), lemmas `Spec.ODE.axpy_eq` (at `ℝ^[I]`) and `Spec.ODE.axpy_eq_add_smul` (at a generic `X`) in `ODE/Internal/Spec/Vec.lean`; `LinearAlgebra/Impl/Arnoldi.lean` and `Impl/Lanczos.lean` project with `Axpy.axpy` (`w ← axpy (-hᵢⱼ) vᵢ w` in `Arnoldi.mgs`, `w = axpy (-βⱼ₋₁) vⱼ₋₁ (A vⱼ)` and `w ← axpy (-αⱼ) vⱼ w` in `Lanczos.step`): the temporary per projection is gone, only the normalization `(1 / β) • w` allocates the new basis vector (generalization plan, Phase 2, s3); the line-search trials (`Axpy.axpy α d x`) and the L-BFGS two-loop recursion (`Optimization/Impl/LineSearch.lean`, `LBFGS.lean`; generalization plan, Phase 6) use `Axpy.axpy` on a general `X`; `LinearAlgebra/Impl/CG.lean` updates with `Axpy.axpy` (`x ← α p + x`, `r ← (-α) q + r`, `p ← β p + z`, the old `p` buffer being the next `z` buffer): its three temporaries per iteration are gone (generalization plan, Phase 2, s2); `LinearAlgebra/Impl/GMRES.lean` (generalization plan, Phase 2, s6) projects with the shared generic `Arnoldi.mgs` (`axpy`) and combines `V y` by `axpy yᵢ vᵢ u` in `GMRES.combine`: the temporaries per projection and per term are gone (the `linalg.iterative.gmres` bench went from 9.55 to 5.27 ms); only the new basis vector `(1 / hⱼ₊₁ⱼ) • w` (`GMRES.step`, kept besides the buffer `w`), `v₀ = (1 / β) • r₀` (`GMRES.start`) and `x + z` of the driver allocate |
| N8 | No `Tensor.map`/`zipWith`/`maxAbs` reductions on `Tensor` (only `Tensor.ofFn` and folds) | elementwise error norms, componentwise max | `Tensor.map`, `Tensor.zipWith`, `Tensor.foldl` with `for_all_fast` loops and `getElem` lemmas | local `for_all_fast` loops (`wrmsNorm` in `ODE/Internal/Impl/Error.lean`, the generic WRMS error norm: one pass over `HasFlatRepr.getComp` of the flat vectors, marked `GAP(N8)`; generalization plan, Phase 4) |
| N9 | No dense factorizations / triangular solves (LAPACK `getrf/getrs/trsv/potrf`) as native kernels | Newton, implicit ODEs, Newton optimization | `TensorLinAlgOps` class (factor, solve) with `Vector` model laws, native `Float64` kernels | Lean loops in `LinearAlgebra/Impl/LU.lean`, `Cholesky.lean`, `QR.lean` (Householder `geqrf`) and `Hessenberg.lean` (Householder `gehrd`), `Schur.lean` (Francis double-shift QR, `lanv2`, block eigenvalues), `SVD.lean` (one-sided Jacobi: sweeps, sort, truncation, minimum-norm solve) and `Arnoldi.lean` (modified Gram–Schmidt on a `Vector X (k + 1)` basis), `Lanczos.lean` (the three-term recurrence with and without the basis) and `Ritz.lean` (the Ritz blocks and values through `schur`), `CG.lean` (preconditioned CG: vector updates and dots as Lean loops, no Krylov kernels), `GMRES.lean` (the GMRES cycle: rotations, back substitution, basis combination, and the restart driver; no Krylov kernels), `Tridiagonal.lean` (Thomas `solve` and the cyclic `solveCyclic` used by the splines) (fine for `n ≲ 100`; failure by `Option`) |
| N10 — **closed**: SciLean uses `ROps.abs/max/min`; `rabs`/`rmax`/`rmin` are removed (2026-11-02) | No `abs`/`max`/`min` on `ROps` (only `rnorm`, generic `≤`) | everywhere | none | none. `ROps.max/min` propagate a `NaN` in either operand, where `rmax 1 NaN` returned `1` |
| N11 — **fixed upstream in NumLean `ad1570b`**: product indices without `finProdFinEquiv` closures (`flatIdx` workarounds now removable) | Product-index access `A[(i, j)]` goes through Mathlib's `finProdFinEquiv` at run time (FMM P2, ~60 ns per access) | LU, Jacobians, stage matrices | `@[inline]` `IndexType` for products with `i * n + j` / `divMod` | flat indices + `Tensor.reindex` (`LinearAlgebra/Impl/LU.lean`, `Cholesky.lean`, `QR.lean`, `Hessenberg.lean`, `Schur.lean`, `SVD.lean`, `Arnoldi.lean` (the Hessenberg storage `h`, a flat `Vector K ((k + 1) * k)` read into `K^[k + 1, k]` by one `Tensor.ofFn`), `GMRES.lean` (the rotated Hessenberg storage `h` of `GMRES.Storage`, a flat `Vector K ((m + 1) * m)`), `Optimization/Impl/BFGS.lean`, `NelderMead.lean` (`Optimization/Impl/LBFGS.lean` no longer: since the generalization plan, Phase 6, its history is `Array X` and it uses `Inner`/`Axpy`), `ODE/Impl/Step.lean` (the tableau matrix `a`), marked `GAP(N11)`: `Tensor.get`/`set` on the flat copy, since `a[(i, j)]` and, inside nested `for_all_fast` loops, `a[idx]` with a `Fin`-index obligation are slow to elaborate) |
| N12 | Closed: NumLean now provides the `for_all_fast` reasoning lemmas over `Nat` ranges (`forAllInRcoNatLoop_eq_foldl`, its `MProd` variants and the `LawfulForAllIn'` instances in `NumLean/Meta/ForAll/RcoNat.lean`), so FMM's `forAllIn'_eq_foldl_range'` is not needed | `mvcgen`/fold proofs of every loop | done upstream | no copy: `LinearAlgebra/Spec/LU.lean` proves an invariant principle `forAllIn'_rco_induction` directly on `forAllInRcoNatLoop` |
| N13 | No growable tensor along a leading axis (`DynTensor` idea, `NDArray` is untyped), and no sort or priority queue | ODE solution storage, quadrature segment store, traces | `DynTensor` / `push` on `NDArray` with typed views; a binary heap keyed by an `R` field (`rlt`) | `Array (Tensor R I)` (Q13); the segments of `integrate` are an `Array (Segment R Y)` used as a binary max-heap on the error estimate, with local `siftUp`/`siftDown` built only from `Array.swap`, `push` and `pop` (`Quadrature/Impl/Adaptive.lean`, `SegmentHeap`) |
| N14 — **fixed upstream in NumLean `ad1570b`**: `tbounds` fast path, nested `xs[i]` statements ~50x cheaper; the local `Nodes`/`Vals`/`Tensor.get` workarounds are still in the code (a trial in `Interpolation/Spec/Piecewise.lean` broke the proofs, which unfold to `.get`) | Elaboration of a statement at `ℝ` mixing `GetElem` on nested tensors with `+` and `•` hits the deterministic whnf timeout (200 000 heartbeats). Minimal failing statement, with `xs : ℝ^[n]`, `ys : (ℝ^[J])^[n]`, `i j : Fin n`, `x : ℝ`: `p.eval x = ys[i] + ((x - xs[i]) / (xs[j] - xs[i])) • (ys[j] - ys[i])`; also componentwise `ys[i][k] + (x - xs[i]) / (xs[j] - xs[i]) * (ys[j][k] - ys[i][k])` with `k : J`. `x • c` with `c : ℝ^[J]` a bound variable elaborates fine, so does `‖f x - p.eval x‖`. Suspects: the `binop%` max-type search over leaves whose types come from `GetElem` (`UntypedIndex` instance), or unifying two `Tensor ℝ J` whose instance arguments come from different paths (`RealModelOps ℝ` vs the Mathlib `NormedSpace` route). Not pinned down. | theorem statements about tensor-valued interpolation and quadrature (`Interpolation.lean`, `Interp1D.eval_linear`); the stage argument of `ODE/Spec/Step.lean` (`stageArg_eq_theory`, coefficients as a plain function `a`) | a NumLean test reproducing it, then either reducible `IndexType`/`UntypedIndex` instances or `@[default_instance]`/priority so that only one `SMul ℝ (ℝ^[J])` path is tried at `ℝ` | state through plain functions: `Nodes xs i := xs[i]`, `Vals ys i k := ys[i][k]`, no `GetElem` leaves inside the arithmetic |
| N16 — **fixed upstream in NumLean `ad1570b`**: `‖x‖ = requiv (rnorm x)`, `inner = dot`; `rnorm_eq_norm_tensor`/`dot_eq_inner_tensor` are `rfl` | The Mathlib norm on `Tensor ℝ I` (`NormedAddCommGroup` instance in `Data/Tensor/Algebra/Lawful.lean`) is `Real.sqrt (∑ i, ‖xs[i]‖²)`, not definitionally `RNorm.rnorm`; `+`, `-`, `-x`, `0`, `•` *are* definitionally the ops. So any instance that bundles a norm (here `ValueSpace Y R extends … RNorm Y R`) derived from the Mathlib structure forms a non-defeq diamond with the ops-derived one on `ℝ^[J]` (checked by `rfl` on 2026-10-06: all ops `rfl`, `rnorm` not). | stating specs for an abstract real normed space `Y` and applying them to `ℝ^[J]` | define the tensor `norm` as `requiv (rnorm xs)` (as for scalars, `rnorm_eq_norm := rfl`) and prove the sqrt-of-sum formula as a lemma | the relation is proved locally as `Spec.LinearAlgebra.rnorm_eq_norm_tensor : RNorm.rnorm x = ‖x‖` for `x : ℝ^[J]` (`LinearAlgebra/Spec/Norm.lean`, marked `GAP(N16)`), used by the Optimization specs (only `Internal/Spec/Minimize.lean`, `minimize_converged` at `ℝ^[I]`; the descent-loop Spec is in `rnorm` at a generic `X`) and, in the tests, to derive the former `ℝ^[J]` quadrature statements; the Quadrature specs are no longer stated for `Y := ℝ^[J]` (generalization plan, Phase 3): only `integrate_converged` and `integrate_value_eq` are at a generic `Y` in `RNorm.rnorm`, with the law `hneg` as a hypothesis; the composite bounds are in `‖·‖` (PR 17 review). The same diamond on the inner product (2026-10-10): for `x y : ℝ^[J]`, `inner ℝ x y` elaborates to NumLean's `Tensor.instInner` (`Tensor.dot`), not to the `InnerProductSpace ℝ ℝ^[J]` inner `∑ j, ⟪x[j], y[j]⟫` used by `Orthonormal` and the Mathlib-only Theory files; proved locally as `Spec.LinearAlgebra.dot_eq_inner_tensor : Tensor.dot x y = @inner ℝ _ InnerProductSpace.toInner x y` (same file, marked `GAP(N16)`), formerly used by the Arnoldi, CG and GMRES Specs (`Spec/Arnoldi.lean`, `mgs_real`; `Spec/CG.lean`, `CG.loop_real`, `cg_real`; `Spec/GMRES.lean`, `step_real`; since the generalization plan, Phase 2, s8–s10, these Specs are at a generic `X` through `WithLp 2 X` and no longer use it): the base theorems (`cg_minimizes`, `cg_finite_termination`, `cg_error_le`) now state `hpos : ∀ x ≠ 0, 0 < inner ℝ x (A x)` and the symmetry `∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫` with the one `Inner ℝ X` of the generic `X`, so no conversion is left in the library (`dot_eq_inner_tensor` is kept in `Spec/Norm.lean`, unused by the Krylov Specs). A third piece of the same kind: `ℝ^[I]` had no `Module.Finite` instance, and the finite-dimensional theorems of CG took a local one; since the generalization plan, Phase 2, s8, the instance `instFiniteDimensionalTensorReal` and `finrank_tensor_real` live in `LinearAlgebra/Internal/Spec/Norm.lean` (N26), and the CG theorems are stated at a generic `[FiniteDimensional ℝ X]`. The NumLean fix is the same: define the `InnerProductSpace` inner as `Tensor.dot` and prove the sum formula as a lemma |
| N15 — **fixed upstream in NumLean `ad1570b`**: `CompleteSpace (Tensor ℝ I)` instance | No `CompleteSpace (Tensor ℝ I)` instance (needed by Mathlib's `gradient` and the Bochner integral) | optimization and quadrature specs on `ℝ^[I]` | `instance : CompleteSpace (Tensor ℝ I)` from `euclideanEquiv`, next to the normed-space instances | `instCompleteSpaceTensorReal` in `SciLean/Basic.lean` |
| N17 — **fixed upstream in NumLean `ad1570b`**: `ROps.acos/asin/atan/atan2/pi/...` (local `rcosPi` now removable) | `ROps`/`RCOps` have no `acos`/`atan`/`atan2`, hence no exact `π` in generic code (the only trigonometric function is `ROps.cos`, and `Real.pi` is not reachable from a generic `R`). **High priority.** | exact `π` and arc functions: `chebyshevNodes` needs `cos ((2i + 1) π / 2n)` at both `Float` and `ℝ`, and Phase 5 (angles, `atan2`-based tests) will need them too | `ROps.acos`, `ROps.atan` (and `ROps.atan2`) with laws such as `acos_eq_ofReal : acos x = ofReal (Real.arccos (toReal x))` (as `pow_eq_ofReal`), so `π = 2 * acos 0` and `cos (t * π)` are exact at `ℝ` | `rcosPi t = cos (t π)` in `LinearAlgebra/Impl/Scalar.lean` (marked `GAP(N17)`): `c := ROps.pow (-1) t` and `c` if `rle c c`, else `ROps.cos (t * 3.141592653589793)`. At `ℝ`, `ROps.pow` is `Real.rpow` and `(-1) ^ t = cos (t π)` exactly (`Spec.LinearAlgebra.rcosPi_real`, `Real.rpow_def_of_neg`); at `Float`, C `pow` of a negative base is `NaN` for non-integer `t` (`NaN ≤ NaN` is `false`) and `±1` for integer `t`, so the hoisted literal `π` is used exactly when needed. Used by `Impl.Interp.chebyshevNodes` |
| N18 — **fixed upstream in NumLean `ad1570b`**: `RCOps.machinePrec` (the `GAP(N18)` scaled tests are still to be written) | No machine precision reachable from generic code, and no scale-aware zero tests. `NumLean.MachinePrecision` exists (Float `2.22e-16`, Float32 `1.19e-7`; its docstring wrongly says `1e-12`/`1e-6`) but is not part of `ROps`/`RCOps`/`RealModelOps` and has no `ℝ` instance, so code generic in `[RealModelOps R Rs]` cannot use it. Exact tests `x = 0` are not robust, and a bare `|x| ≤ machinePrec` is wrong too: the threshold must be relative to the quantity's natural scale. **High priority** (owner, 2026-10-08). | every test before a division or a breakdown: LU and tridiagonal pivots (`req pv 0`, `req beta 0`, `req s 0`, `req alpha 0`), the Cholesky pivot (`rle pivot 0` in `Impl/Cholesky.lean`), the QR zero-column test (`req s 0` in `QR.step`), the Hessenberg zero-column test (`req s 0` in `Hessenberg.step`, `Impl/Hessenberg.lean`, tested with a zero column), the QR algorithm kernels in `Impl/Schur.lean`: the bulge reflector test `s₂ = y² + z² = 0` (`req s2 0` in `Schur.chase`, should be `‖(y, z)‖ ≤ machinePrec · ‖T‖`) and the real-eigenvalue test of `Schur.lanv2` (`rlt delta 0`, `δ ≥ 0` should be `δ ≥ machinePrec · scale²`, `scale` the largest entry of the block; LAPACK `dlanv2` uses `δ / scale ≥ 4 eps`), the deflation test of the QR iteration (`Schur.negligible`, `req c 0 || rle |c| (tol (|a| + |d|))`: with the default `cfg.tol = 0` only exact zeros deflate, which at `Float` does not end in `converged` on a generic matrix; should be `|c| ≤ max (tol, machinePrec) (|a| + |d|)`, or `≤ machinePrec · ‖A‖` when both diagonal entries are zero; the base `schur` carries the mark), the Givens `max(|a|, |b|) = 0` test (`req m 0` in `Impl/Givens.lean`), the `lstsq` diagonal test (`hasZeroDiag`, exact zero in `QR.lstsq`), the one-sided Jacobi stopping test (`SVD.skip`, `req γ 0 || rle |γ| (tol √(α β))` in `Impl/SVD.lean`: with the default `cfg.tol = 0` it stops only on exact zeros, so a generic matrix runs to `maxIter`, and the wide 2×3 test matrix `[[1,2,3],[4,5,6]]` does not reach it even with `tol = 2.22e-16`: its dependent column (a zero singular value) is driven into the denormal range, `α = ‖wᵢ‖²` underflows to `0` and then `|γ| ≤ tol √(α β) = 0` fails (the rank-deficient 4×3 test converges with `tol = 2.22e-16` in 6 sweeps, and the exact trigger was not established beyond the wide case); should be `|γ| ≤ max (tol, machinePrec · √nI) · √(α β)` as in LAPACK `gesvj`, with an absolute floor for a column that is negligible against the largest one), the `σⱼ = 0` guard of `SVD.finish` (`req σⱼ 0` before `uⱼ = wⱼ / σⱼ`; should be `σⱼ ≤ machinePrec · σ₀`, `σ₀` the largest singular value) and the `rcond` rank test of `lstsqMinNorm` (`SVD.minNorm`, `0 < σᵢ ∧ rcond σ₀ < σᵢ`: at `Float` `rcond = 0` keeps the rounding-level `σ₂ ≈ 2e-16` of the rank-deficient 4×3 test matrix and returns `x ≈ 3e15`; the threshold should be at least `machinePrec · max nI nJ · σ₀`, the NumPy default `rcond`), Newton `f′ = 0`, secant `f(x) = f(x_prev)`, BFGS/L-BFGS curvature `0 < sᵀy`, Brent's interpolation choice; the Arnoldi breakdown test (`req beta 0` on `hⱼ₊₁ⱼ = ‖w‖` in `Arnoldi.step`, `Impl/Arnoldi.lean`; should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A vⱼ‖`) and the Lanczos one (`req beta 0` on `βⱼ = ‖w‖` in `Lanczos.step`, `Impl/Lanczos.lean`, shared by `lanczos` and `lanczosCoeffs`; the same scale): both exact, so a mathematical breakdown of a generic matrix is not detected at `Float` (`h[steps + 1, steps]` stays at the rounding level, about `1e-15`, and the recurrence continues with a meaningless vector; tested only for exact cases such as the cyclic shift or dyadic data); the three CG breakdown tests (`Impl/CG.lean`: `rle delta 0` for `δ = pᵀ q` and `rle rho' 0` for `ρ' = rᵀ z` in `CG.loop`, `rle rho 0` for `ρ₀` in `cgInPlace`; they are exact sign tests and should be `δ ≤ machinePrec · ‖p‖ ‖q‖` and `ρ ≤ machinePrec · ‖r‖ ‖z‖`: at `Float` a rounding-level `δ` or `ρ` of the wrong sign, as at a stagnated residual with a negative stopping threshold or a nearly singular `A`, is a breakdown, while one of the right sign at the rounding level divides by a meaningless value; tested only on dyadic data where the quantity is exactly `≤ 0`); the two GMRES lucky breakdown tests in `GMRES.step` (`Impl/GMRES.lean`: `req beta 0` on `hⱼ₊₁ⱼ = ‖w‖`, should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A (M vⱼ)‖`, and `req rjj 0` on the rotated diagonal `rⱼⱼ`, which decides `converged` against `breakdown` and drops the last solution column, should be `|rⱼⱼ| ≤ machinePrec · ‖H̄‖`; both exact, so at `Float` a mathematical breakdown of a generic matrix continues with a rounding-level `hⱼ₊₁ⱼ` as in `Arnoldi.step`; tested only on the exact cyclic and nilpotent shifts; the back substitution `GMRES.backSolve` divides by the `rᵢᵢ` of the solution columns without a test, they are positive at `ℝ` for a nonzero `hⱼ₊₁ⱼ`, and at `Float` `rⱼⱼ = c a + s b` is a sum of two nonnegative products, one of them at least `max(|a|, |b|) / √2`, so it is not a site; and the start test `req beta 0` of `GMRES.outer` on `β = ‖b - A x‖`, which can pass only with a negative stopping threshold and is `converged` at `β = 0`, should be `β ≤ machinePrec · ‖b‖`, tested on the exact start). The CG and GMRES stopping tests and the budget tests are not sites. The `b = 0` test (`req ‖b‖ 0`, exact by design: any nonzero `b` normalizes) is not a site; the Ritz values inherit the `schur` deflation site (N18 above: with the default `cfg.tol = 0` the Ritz values of a generic block are estimates at `Float`, and `Examples.ritzValues` needs 150 iterations, `maxIter`, to return values right to `4e-15`); and the LU/Cholesky/QR breakdown tests of the linear algebra plan | `machinePrec : R` as a field of `RCOps R K` (real-valued, so complex `K` works; inherited by `ROps` and `RealModelOps`), law `0 ≤ machinePrec` in the lawful class; instances Float `2.22e-16`, Float32 `1.19e-7`, `ℝ` **`0`** (so `|x| ≤ machinePrec · scale` is exactly `x = 0` at `ℝ` and the Spec proofs keep working); the `MachinePrecision` class removed (owner, 2026-10-08: proofs in the limit `prec → 0₊` were not a good idea; `0` at `ℝ` replaces them; nothing uses the class); documented rule: compare with `machinePrec · scale`, e.g. `|pivot| ≤ machinePrec · ‖A‖`, `sᵀy ≤ machinePrec · ‖s‖ ‖y‖`, `|f′(x)| ≤ machinePrec · |f(x)| / tol`-style scales per algorithm | none yet: the exact tests stay (`req`, which is the `ℝ` behaviour of the fix); each such site is marked `-- GAP(N18): <the scale it should use>` so the fix is mechanical; exact tests that are correct as exact (point identity in Brent's minimizer, the empty interval `a = b`, the barycentric node hit, Brent's `f = 0` stop) are not marked |
| N19 | No reasoning lemmas for `Tensor.curry` / `Tensor.uncurry` (`NumLean/Data/Tensor/Reshape.lean`): not `x.uncurry.curry = x`, not `(0 : X^[I × J]).curry = 0`, not `x.curry[i][j] = x[(i, j)]`. Both are casts of the storage along `nI * (nJ * nX) = (nI * nJ) * nX`, so `simp [Tensor.curry, Tensor.uncurry]` alone does not close them (a cast argument on the data is needed). Also no `HasFlatRepr.LawfulZero` instance for `Tensor X J`, so `Tensor.getElem_zero` does not apply to a tensor of tensors | reading a nested-tensor basis returned as `R^[k + 1, I]` by `uncurry` through `curry` (the former `Arnoldi.vec`, `Lanczos.vec`; since the generalization plan, Phase 2, s3, Arnoldi and Lanczos store the basis as a `Vector X (k + 1)` and return its `Array X`, so they have no nested-tensor basis and no curry/uncurry left) | `curry_uncurry`, `uncurry_curry`, `curry_zero`, `getElem_curry : x.curry[i][j] = x[(i, j)]` in NumLean | none left: since the generalization plan, Phase 2, s6, the basis of `GMRES.Storage` is a `Vector X (m + 1)` as in Arnoldi and Lanczos, so no Krylov method uses a nested-tensor basis; the temporary `GMRES.mgs` and its Spec helpers (`basisN`, `hN`, `curry_zero`, `get_zero_nested`, `mgs_real` for it) are deleted, and `Spec/GMRES.lean` reads the storage through `Arnoldi.basisV`/`hV`; `curry_uncurry`/`uncurry_curry` were deleted in s3 (unused). The gap stays open for any future nested-tensor storage |
| N20 | No in-place copy mixin: `copyInto x dst` (the value of `x` written into `dst`, whose old contents are never read, reusing the buffer of `dst` when unique) exists only as the `R^[I]`-only `Impl.ODE.copyInto`; `Axpy` cannot replace it (`axpy 1 x (0 • dst)` turns a `NaN` in `dst` into `NaN`, and costs a pass) | the in-place ODE solvers, `newtonKrylovInPlace` and `jvpInPlace` on a general `X` (buffers `k₁ … kₛ`, the stage argument, the accumulator of the stencil sum), without a buffer per step (`testHeatMemory`) | `class CopyInto (X : Type) where copyInto : X → X → X` with instances for tensors (any element storage, `TensorType.copySlice`), products (componentwise) and a lawful `copyInto x dst = x` | `SciLean.CopyInto` in `SciLean/Basic.lean` (marked `GAP(N20)`; generalization plan, Phase 4): the class with the tensor instance (for any storage) and the componentwise product instance, and `LawfulCopyInto` (`copyInto_eq : copyInto x dst = x`, a separate class so that only the Spec takes it; its instance at `ℝ^[I]` is in `ODE/Internal/Spec/Vec.lean`); the pure ODE solvers use `Impl.ODE.copyByValue` instead (§5.5); `jvpInPlace` (`[CopyInto X] [CopyInto Y]`, generalization plan Phase 5) and `newtonKrylovInPlace` (`[CopyInto X]`) take it too, and so do the in-place implicit solvers and `StageSolver.krylov`, while the pure `jvp` has a local by-value instance (no `ODE` import) |
| N21 | No `HasDefaultFlatRepr` on products: `HasFlatRepr (Float^[I] × Float^[J]) (Buffer Float) n` exists (flat length `nI * 1 + nJ * 1`), `HasDefaultFlatRepr (Float^[I] × Float^[J]) (Buffer Float)` and the `ℝ` analogue do not (checked in `SciLeanTests/Generalization/Instances.lean`) | tables `Y^[n]` of values in a product (interpolation, the right-hand side of `solveTridiagonal`) | `instance [HasDefaultFlatRepr X Ks] [HasDefaultFlatRepr Y Ks] : HasDefaultFlatRepr (X × Y) Ks`, consistent with the existing `HasFlatRepr` of products | none: interpolation and tridiagonal solves take values in `Float`, `Float^[J]`, `Float^[I, J]` only (Q5); a product value is passed as two separate tables, by the idiom `interpPair` (`SciLeanTests/ValuesGeneral.lean`, tested against the scalar interpolants) |
| N22 | Complex tensors have no flat storage over a real buffer: no `HasFlatRepr` and no `HasDefaultFlatRepr` at `Complex64^[I]` over `Buffer Float` or `ℂ^[I]` over `Array ℝ` (the instances `AddGroupOps`, `SMul`, `Axpy`, `Inner`, `RNorm` over `Float` and `Complex64` exist). Also NumLean deliberately has no `Axpy ℝ (ℂ^[I])` and no `Inner ℝ (ℂ^[I])`; `ℂ^[I]` has a real inner product only through the local `InnerProductSpace.complexToReal` | complex states with a real time variable (Schrödinger): `ErrorNorm.wrms`, `StageSolver.dense`, `Y^[n]` tables of complex values | `HasFlatRepr (Complex64^[I]) (Buffer Float) (2 * nI)` (interleaved real and imaginary part) with a `HasDefaultFlatRepr`, and `Axpy ℝ (ℂ^[I])` as the restriction of the complex one | none: complex states use the general-`X` entry points and pass `errNorm := ErrorNorm.normwise` explicitly (no default: the low-priority fallback instance was deleted, PR 16 review) and `StageSolver.krylov`; `.dense`, `wrms` and tables are real only; `ℂ^[I]` at `ℝ` goes through `Complex64^[I]` over `Float`. Phase 4: `Complex64^[I]` states run through the explicit solvers with `normwise` (tested, `testSchrodinger`), and no ODE theorem applies at `ℂ^[I]` with real time, because there is no `Axpy ℝ (ℂ^[I])` |
| N23 | No complex scalar bundle with storage: `RealModelOps R Rs` bundles the real scalar with its tensor storage `Rs`, but `RCOps R K` carries no storage for `K`, so `K^[m, n]` for a generic complex `K` needs the three binders `{Ks Kc nK} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]` (they resolve at `Float` and `Complex64`), and no complex Schur form exists in `LinearAlgebra` (the Ritz values of `Arnoldi` are real only) | the Hessenberg matrix `Arnoldi.h : K^[k + 1, k]` and the rotation storage of GMRES for `K := Complex64` (Q2) | a `ComplexModelOps R K Ks` (or a `Ks` field of `RCOps`) bundling the storage, with `RealModelOps` as the case `K = R` | the three storage binders on `Arnoldi` and `arnoldi` (`LinearAlgebra/Types.lean`, `LinearAlgebra/Krylov.lean`, since Phase 2, s3), only for the result `h : K^[k + 1, k]`; the recurrence keeps the Hessenberg matrix as a flat `Vector K ((k + 1) * k)` (`Impl/Arnoldi.lean`, entry `(i, j)` at `QR.flatIdx`), which needs no storage binders and is read into `K^[k + 1, k]` by one `Tensor.ofFn` at the end, and which GMRES shares (Phase 2, s6): `GMRES.Storage R K X m` keeps the rotated Hessenberg `h`, the sines `sn` and the right-hand side `g` as `Vector K _` and the real cosines as `Vector R m`, with no storage binders on `gmres`/`gmresInPlace` at all (marked `GAP(N23)` in `Impl/GMRES.lean`); complex Ritz values are not offered |
| N24 | No module law for the norm, in its stronger form: a lawful mixin `rnorm x = √⟪x, x⟫` (at `ℝ`: `requiv (rnorm x) = norm₂ ℝ x`) wherever both `RNorm X R` and `Inner K X` exist. It implies the scaling law `rnorm (a • v) = |a| * rnorm v`, which NumLean also lacks (no `LawfulNormedModule`-style class relating `SMul` and `RNorm`); Mathlib's `NormedSpace ℝ X` is not derived from the NumLean mixins on a general `X`, and the Mathlib norm on a product is the max norm while `rnorm` is the L2 norm (Q1 probe) | statements in `rnorm` at a general `X` (Q1 route 2): the Lipschitz and error-ratio theorems, the explicit-Euler and RK theorems at a product, and the agreement of the `RNorm` and `Inner` norms that `newtonKrylov`, `minimize` and `StageSolver.krylov` assume | the law as a class (lawful `RNorm`/`Inner` pair, with the scaling law and the triangle inequality as consequences), proved at tensors and products; as instance arguments it would replace the hypotheses below | as built (PR 16 review): the local Prop classes `LawfulRNorm X` (continuous seminorm: `rnorm_add_le`, `rnorm_smul`, `continuous_rnorm`) and `LawfulRNormInner 𝕜 X` (`rnorm_eq_norm₂`: `rnorm v = norm₂ 𝕜 v`) in `SciLean/Basic.lean` (marked `GAP(N24)`, next to `CopyInto`; `Lawful*` because rounded norms violate the laws, as for `LawfulAxpy`), with instances in `LinearAlgebra/Internal/Spec/Norm.lean` at `ℝ^[J]` (so `ℝ^[I, J]`), nested tensors, products of lawful components and `ℂ^[J]` (`LawfulRNorm` only). The theorems take them as instance arguments instead of `hadd`/`hsmul`/`hcont`/`hnorm`: `LawfulRNorm` in the ODE error bounds (`solveFixed_error_le`, `solve_error_le`, `solve_eval_error_le`; the quadrature composite error bounds no longer take it, since the PR 17 review they are in `‖·‖`); `LawfulRNormInner ℝ X` in `newtonKrylov_*` (`RootFinding/NewtonKrylovSpec.lean`) and `minimize_converged`. The docstrings of `newtonKrylov`, `minimize` and `StageSolver.krylov` name `LawfulRNormInner` as the assumption on `X`. The classes move to NumLean in the next gap sweep (owner, 2026-10-22) |
| N25 | The flat length of a product is not normalized: `HasFlatRepr` at `Float^[I]` has `n = nI * 1` and at `Float^[I] × Float^[J]` has `n = nI * 1 + nJ * 1`, so at a generic index type the dense Jacobian of `StageSolver.dense` is typed `Float^[nI * 1, nI * 1]`, while `Float^[3, 3]` works at a numeral | `StageSolver.dense` and `ErrorNorm.wrms` at a generic `I`, the user's Jacobian oracle | `HasFlatRepr` with `n = nI` (the `* 1` simplified away by the instance), or an `IndexType` for the flat index | the library's `StageSolver.dense` (`ODE/ImplicitAdapters.lean`, generalization plan Phase 5) is typed by the flat length, `jac : R → X → R^[n, n]` with `[HasFlatRepr X Rs n]`; examples type the Jacobian at `nI * 1` at a generic `I` (`ODEGeneral.lean`, `section Implicit`); `ErrorNorm.wrms` (Phase 4) divides by the flat length, `(nI * 1 : R)` at `R^[I]`, equal to `nI` |
| N26 | No `Module.Finite ℝ (ℝ^[I])` (nor `FiniteDimensional`) instance on real tensors, and no `finrank` lemma: the dimension is reached only through `Tensor.finvecEquiv` | the CG theorems on a finite dimensional `X` (`cg_finite_termination`, `cg_error_le`, generalization plan, Phase 2, s8) and the Arnoldi and Lanczos theorems with `LinearMap.charpoly A` (`arnoldi_breakdown`, the two `ritzValues_exact_of_breakdown`, s9) instantiated at `ℝ^[I]`, `ℝ^[I, J]` and products of them; the dimension `finrank ℝ (ℝ^[I]) = nI` and the characteristic polynomial in the coordinates of `finvecEquiv` (`LinearEquiv.charpoly_conj`) of the former statements | `instance : Module.Finite K (K^[I])` (from the flat storage) and `finrank_tensor : Module.finrank K (K^[I]) = nI` next to `finvecEquiv` | the global instance `Spec.LinearAlgebra.instFiniteDimensionalTensorReal` by `Module.Finite.equiv finvecEquiv.symm` and `finrank_tensor_real` in `LinearAlgebra/Internal/Spec/Norm.lean` (marked `GAP(N26)`); products are Mathlib's `Module.Finite` of `×` and `Module.finrank_prod` |
| N27 | The fixed cost of a `Tensor` BLAS-1 call (`dot`, `axpy`, `•`, `-`, `+`) is high at small `n`: each call rebuilds the shape and stride vectors (`loopShape`, `loopStrides`, `HTuple.toVector`: several small allocations) before a loop of `n` iterations | L-BFGS on a general `X` (generalization plan, Phase 6, s5): `optim.lbfgs` at `Float^[2]` takes 0.19 ms after Phase 6 (0.265 ms in s5, 0.25–0.55 on busy runs) against 0.137 ms with the old flat loops (about 4 generic calls per stored pair and iteration), while `optim.lbfgs.large` at `n = 200` is 2.4 times faster | tensor ops with the layout fixed at compile time for the identity layout (no per-call shape or stride vectors), or a rank-1 fast path | none: the generic recursion calls `Inner.inner` and `Axpy.axpy` (marked `GAP(N27)` at `lbfgsDirection`, `Optimization/Internal/Impl/LBFGS.lean`). Owner, 2026-10-22: the regression is accepted (a flat twin would be a twin of `minimize`, against Binding decision 4); N27 goes to the next NumLean gap sweep |
| N28 | `LawfulRoundingROps` has no rounding law for `Nat.cast`, nor finiteness of small casts | the Quadrature rounding specs (quadrature plan, Phase 2): `Rule.composite` casts the grid indices `(k : R)` and `(m : R)`, and the literal `2` of `Rule.apply` and `composite` is `Nat.cast 2` (`instOfNatAtLeastTwo`), so the computed grid and the midpoint rules need `\|toReal (n : R) - n\| ≤ u n + η` | a field `natCast_error_le` of `LawfulRoundingROps` (or exactness of `(n : R)` for `n u < 1`), plus finiteness of small casts | the class `SciLean.LawfulRoundingNatCast` (`Quadrature/Internal/Spec/RoundingNatCast.lean`, marked `GAP(N28)`), with instances at `Float` and `Float32` (from `ofScientific_error_le`, since `(n : Float)` is `OfScientific.ofScientific n false 0` by `rfl`) and a low-priority one for every `LawfulROps` (exact); finiteness of `(n : R)` is a hypothesis of the rounding statements |

Severity: N1, N2, N4 block proofs or correctness of constants (workarounds needed in Phases 1–2);
N7, N11 are performance; N9 limits problem size; N5 is robustness; N14 shapes how theorem
statements must be written (2026-10-06). N17 is high priority (owner, 2026-10-07): without
`acos`/`atan` there is no exact `π` in generic code, so every use of `π` needs the `rcosPi`-style
workaround; it should be fixed in NumLean first.
N18 is high priority (owner, 2026-10-08): zero tests need machine precision **times a scale**;
`machinePrec` should be a field of `RCOps` with the value `0` at `ℝ`, and the rule "compare with
`machinePrec · scale`, never with `0` or with bare `machinePrec`" belongs in the NumLean manual.
**Downstream refactor of SciLean** once NumLean has the field: every `GAP(N18)` site gets its
scaled test; `Config`s whose stopping or breakdown tests depend on it gain no new fields (the scale
comes from the data); the Spec proofs carry over because `machinePrec = 0` at `ℝ`; tests at Float
check near-singular inputs (tiny pivots, flat derivatives) that the exact tests let through.

N20–N25 come from the generalization plan (`scilean_reborn_generalization_plan.md`, Phase 1). They
are future NumLean requests, not requested now (settled 9); none blocks the library, each has the
local workaround in its row. N21, N22, N23 and N25 limit which values and states reach the
flat-storage entry points (tables, `wrms`, `StageSolver.dense`); N24 is a convenience for
statements in `rnorm`. The workarounds the generalization added: the `CopyInto` mixin and
`copyByValue` (N20), `interpPair` (N21), `normwise` (passed explicitly) and `.krylov` for complex states (N22), the
storage binders and `Vector K` in Arnoldi and GMRES (N23), the classes `LawfulRNorm` and `LawfulRNormInner` (N24),
the flat-length typing (N25), the finite dimension instance (N26), and the generic L-BFGS loop (N27), and the `Nat.cast` rounding law (N28, class `LawfulRoundingNatCast`).
N26 was added by Phase 2 (s8), when the CG theorems moved to a generic finite dimensional `X` (the
Arnoldi and Lanczos theorems followed in s9); N27 by Phase 6 (s5), the L-BFGS history on a general `X`; N28 by the quadrature plan, Phase 2 (s2), for the grid and the literal `2` of `Rule.composite`.
Owner, 2026-10-22 (PR 16 review): N20, N23, N25 and N27 are deferred to the next NumLean gap sweep, and so are the N24 classes (they move to NumLean).
