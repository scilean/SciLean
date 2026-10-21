module

public import SciLeanReborn.LinearAlgebra.Iterative
public import SciLeanReborn.LinearAlgebra.Internal.Spec.CG
public import SciLeanReborn.LinearAlgebra.Internal.Spec.GMRES
public import SciLeanReborn.LinearAlgebra.Internal.Theory.CG
public import SciLeanReborn.LinearAlgebra.Internal.Theory.CGBound
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Chebyshev
public import SciLeanReborn.LinearAlgebra.Internal.Theory.GMRES
public import SciLeanReborn.LinearAlgebra.Internal.Theory.Krylov
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Linear algebra: Iterative, specification

All statements are at `R := ℝ`, except where a statement says otherwise: the CG statements are at
`K := ℝ` on a generic state type `X` with an `AdjointSpace ℝ X` inner product and norms `norm₂`,
the GMRES statement at `K := ℝ` on `ℝ^[I]`, and `cgInPlace_eq` and `gmresInPlace_eq` at any `R`,
`K` and `X`. Matrices go through
`Tensor.matrixEquiv (K := ℝ)`, which reads a `ℝ^[I, I]` as a `Matrix (Fin nI) (Fin nI) ℝ`, and
through Mathlib's predicates.

Each statement delegates to `LinearAlgebra/Internal/Spec` or `LinearAlgebra/Internal/Theory`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ### Krylov solvers

The in-place solvers with buffer-ignoring operators are the pure ones, at a general `R`, `K`, `X`. The
other statements are at `ℝ` in exact arithmetic, for a linear `A`, with `M` the identity, and
about the iterate that the run actually returns (the stopping test may stop it early):
`iterations` is the dimension of the Krylov space it is optimal over. `energyNorm A x` is
`√⟪x, A x⟫` (`Internal/Theory/Krylov.lean`). -/

/-- An in-place operator and preconditioner that ignore their buffers and compute `Ap` and `Mp`
give `cg Ap b x0 cfg Mp`, at any scalar `K` and state type `X`.
Proof: routine (`funext`, then `rfl`). -/
theorem cgInPlace_eq {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X]
    [Inner K X] (A : X → X → X) (Ap : X → X) (hA : ∀ x y, A x y = Ap x) (M : X → X → X)
    (Mp : X → X) (hM : ∀ r z, M r z = Mp r) (b x0 : X) (cfg : KrylovConfig R) :
    cgInPlace (K := K) A b x0 cfg M = cg (K := K) Ap b x0 cfg Mp := by
  obtain rfl : A = fun x _ => Ap x := funext fun x => funext (hA x)
  obtain rfl : M = fun r _ => Mp r := funext fun r => funext (hM r)
  rfl

/-- As `cgInPlace_eq`, for `gmresInPlace`.
Proof: routine (`funext`, then `rfl`). -/
theorem gmresInPlace_eq {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X]
    [Inner K X] (A : X → X → X) (Ap : X → X) (hA : ∀ x y, A x y = Ap x) (M : X → X → X)
    (Mp : X → X) (hM : ∀ r z, M r z = Mp r) (b x0 : X) (cfg : KrylovConfig R) (restart : ℕ) :
    gmresInPlace (K := K) A b x0 cfg M restart = gmres (K := K) Ap b x0 cfg Mp restart := by
  obtain rfl : A = fun x _ => Ap x := funext fun x => funext (hA x)
  obtain rfl : M = fun r _ => Mp r := funext fun r => funext (hM r)
  rfl

/-! The CG statements are at a state type `X` with NumLean's law class of an inner product
(generalization plan, settled 1): `[NormedAddCommGroup X] [NormedSpace ℝ X]` (the topology),
`[Inner ℝ X] [AdjointSpace ℝ X]` (the inner product `⟪·, ·⟫` and its laws) and
`[Axpy ℝ X] [LawfulAxpy ℝ X]` (the fused update of the Impl). Norms are the L2 norm
`norm₂ ℝ x = √⟪x, x⟫`, never `‖·‖` (the Mathlib norm of a product is the max norm). `ℝ^[I]`,
`ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` are instances; at `ℝ^[I]`, `norm₂ ℝ x = ‖x‖` (`norm₂_eq_norm`),
`hA` is `A.IsSymmetric` and `Module.finrank ℝ (ℝ^[I]) = nI`. -/

section CGOnX

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

/-- CG is optimal in the energy norm: for a symmetric (`⟪A u, v⟫ = ⟪u, A v⟫`) positive definite
`A` with `A x⋆ = b`, the returned `x` lies in `x₀ + K_k(A, r₀)` with `k = iterations` and
`r₀ = b - A x₀`, and minimizes `‖y - x⋆‖_A = √⟪y - x⋆, A (y - x⋆)⟫` over it. For every status: a
breakdown happens only at `r = 0` here.
Proof: medium (`Spec.LinearAlgebra.cg_minimizes`: `cg` at `ℝ` is the Mathlib-only recurrence
`cgT` on `WithLp 2 X` (`cg_real`); its residuals are orthogonal and its directions `A`-conjugate,
by induction on the steps (`CGInv`), so `x - x⋆` is `A`-orthogonal to `K_k(A, r₀)`, the Galerkin
condition (`cgT_galerkin`), and `cgT_minimizes` expands `⟪e + d, A (e + d)⟫`). -/
theorem cg_minimizes (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 xstar : X) (hstar : A xstar = b)
    (cfg : KrylovConfig ℝ) (r : Result ℝ X) (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations,
        energyNorm A (r.x - xstar) ≤ energyNorm A (x0 + y - xstar) :=
  Spec.LinearAlgebra.cg_minimizes A hA hpos b x0 xstar hstar cfg r hr

/-- Finite termination of CG: for a symmetric positive definite `A` on a finite dimensional `X`,
with `rtol = atol = 0` and an iteration limit of at least `n = finrank ℝ X`, the run converges in
at most `n` iterations to the exact solution.
Proof: medium (`Spec.LinearAlgebra.cg_finite_termination`: `cg` at `ℝ` is the Mathlib-only
recurrence `cgT` on `WithLp 2 X` (`cg_real`); while the loop runs the residual is nonzero and
orthogonal to `Kⱼ` (`CGInv`), so the Krylov spaces grow strictly and `Kₙ = ⊤`, where the residual
is `0` and the stopping test `‖r‖₂ ≤ 0` passes; no breakdown before, by `hpos`
(`cgT_finite_termination`)). -/
theorem cg_finite_termination [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x))
    (b x0 : X) (cfg : KrylovConfig ℝ) (hrtol : cfg.rtol = 0) (hatol : cfg.atol = 0)
    (hmax : Module.finrank ℝ X ≤ cfg.maxIter) (r : Result ℝ X)
    (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.status = .converged ∧ r.iterations ≤ Module.finrank ℝ X ∧ A r.x = b :=
  Spec.LinearAlgebra.cg_finite_termination A hA hpos b x0 cfg hrtol hatol hmax r hr

/-- The condition-number bound of CG: on a finite dimensional `X`, if
`μ ‖x‖₂² ≤ ⟪x, A x⟫ ≤ L ‖x‖₂²` (`‖x‖₂ = norm₂ ℝ x`) with `0 < μ` and `A` symmetric, `A x⋆ = b` and
`κ = L / μ`, then the returned `x` after `k = iterations` steps has
`‖x - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ ‖x₀ - x⋆‖_A`.
Proof: medium (`Spec.LinearAlgebra.cg_error_le`: `cg` at `ℝ` is `cgT` on `WithLp 2 X`
(`cg_real`); from `cgT_minimizes`, `x₀ + y - x⋆ = p(A) (x₀ - x⋆)` for `y = q(A) r₀ ∈ Kₖ` and the
shifted Chebyshev polynomial `p = 1 + X q` of degree `≤ k` with
`max_{[μ, L]} |p| ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ` (`exists_poly_chebyshev_bound`, from
`T_k(cosh θ) = cosh (k θ)`); the spectral theorem for `A` reduces `‖p(A) e‖_A` to `max |p|` on
`[μ, L]` (`energyNorm_aeval_le`); `cgT_error_le`). -/
theorem cg_error_le [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * norm₂ ℝ x ^ 2 ≤ inner ℝ x (A x))
    (hup : ∀ x, inner ℝ x (A x) ≤ L * norm₂ ℝ x ^ 2) (b x0 xstar : X) (hstar : A xstar = b)
    (cfg : KrylovConfig ℝ) (r : Result ℝ X) (hr : cg (K := ℝ) A b x0 cfg = r) :
    energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        energyNorm A (x0 - xstar) :=
  Spec.LinearAlgebra.cg_error_le A hA μ L hμ hlow hup b x0 xstar hstar cfg r hr

end CGOnX

/-- GMRES minimizes the residual: for a linear `A`, without preconditioning and without a
restart within the run (`restart = 0` or `iterations ≤ restart`), the returned `x` lies in
`x₀ + K_k(A, r₀)` with `k = iterations` and `r₀ = b - A x₀`, and minimizes `‖b - A y‖` over it.
For every status (after a breakdown `x` minimizes over the smaller space, which gives the same
minimum).
Proof: medium (`Spec.LinearAlgebra.gmres_minimizes`: `gmres` at `ℝ` is the Mathlib-only
recurrence `gmresT` (`gmres_real`); without a restart within the run its result is that of the
first cycle (`gmresT_minimizes`), whose invariant (`GmresInv`, `cycleT_post`) holds the Arnoldi
relation in the basis `U` rotated by the Givens rotations, `A vₗ = Σ_{i ≤ l} Rᵢₗ Uᵢ` with `R`
upper triangular, and `r₀ = Σᵢ gᵢ Uᵢ`; back substitution solves `R y = g` (`backSolveT_spec`), so
the residual is one term `gₜ Uₜ` of the last basis vector (`0` after a lucky breakdown with
`rⱼⱼ ≠ 0`), orthogonal to `A K_k`, and Pythagoras gives the minimum (`GmresPost.minimizes`)). -/
theorem gmres_minimizes (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b x0 : ℝ^[I]) (cfg : KrylovConfig ℝ)
    (restart : ℕ) (r : Result ℝ (ℝ^[I])) (hr : gmres (K := ℝ) A b x0 cfg (fun v => v) restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations, ‖b - A r.x‖ ≤ ‖b - A (x0 + y)‖ :=
  Spec.LinearAlgebra.gmres_minimizes A b x0 cfg restart r hr hrestart

end SciLeanReborn.LinearAlgebra
