/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Iterative
public import SciLean.LinearAlgebra.Internal.Spec.CG
public import SciLean.LinearAlgebra.Internal.Spec.GMRES
public import SciLean.LinearAlgebra.Internal.Theory.CG
public import SciLean.LinearAlgebra.Internal.Theory.CGBound
public import SciLean.LinearAlgebra.Internal.Theory.Chebyshev
public import SciLean.LinearAlgebra.Internal.Theory.GMRES
public import SciLean.LinearAlgebra.Internal.Theory.Krylov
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
# Linear algebra: guarantees of the iterative solvers

What the functions of `SciLean.LinearAlgebra.Iterative` are proved to do.

* **In-place and pure forms agree:** `cgInPlace_eq`, `gmresInPlace_eq`.
* **Conjugate gradients:** `cg_minimizes`, `cg_finite_termination`, `cg_error_le`.
* **GMRES:** `gmres_minimizes`.

The statements about convergence are in exact arithmetic at `ℝ`, for a linear operator without a
preconditioner. At `Float` the same methods lose these properties gradually.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ### In-place and pure forms -/

section NumLeanOpsInPlace

variable {K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]
  [RNorm X R]

/-- `SciLean.LinearAlgebra.cgInPlace` with operators that ignore their buffers is
`SciLean.LinearAlgebra.cg`, at any scalar and state type. -/
theorem cgInPlace_eq (A : X → X → X) (Ap : X → X) (hA : ∀ x y, A x y = Ap x) (M : X → X → X)
    (Mp : X → X) (hM : ∀ r z, M r z = Mp r) (b x0 : X) (cfg : KrylovConfig R) :
    cgInPlace (K := K) A b x0 cfg M = cg (K := K) Ap b x0 cfg Mp := by
  obtain rfl : A = fun x _ => Ap x := funext fun x => funext (hA x)
  obtain rfl : M = fun r _ => Mp r := funext fun r => funext (hM r)
  rfl

/-- `SciLean.LinearAlgebra.gmresInPlace` with operators that ignore their buffers is
`SciLean.LinearAlgebra.gmres`, at any scalar and state type. -/
theorem gmresInPlace_eq (A : X → X → X) (Ap : X → X) (hA : ∀ x y, A x y = Ap x)
    (M : X → X → X) (Mp : X → X) (hM : ∀ r z, M r z = Mp r) (b x0 : X) (cfg : KrylovConfig R) (restart : ℕ) :
    gmresInPlace (K := K) A b x0 cfg M restart = gmres (K := K) Ap b x0 cfg Mp restart := by
  obtain rfl : A = fun x _ => Ap x := funext fun x => funext (hA x)
  obtain rfl : M = fun r _ => Mp r := funext fun r => funext (hM r)
  rfl

end NumLeanOpsInPlace

/-! ### Convergence

These statements are about the iterate that a run actually returns, so a stopping test may have
stopped it early: `iterations` is the dimension of the Krylov space it is optimal over.
`SciLean.LinearAlgebra.krylov A b k` is $span \{b, A b, …, A^{k-1} b\}$, and
`SciLean.LinearAlgebra.energyNorm A x` is $√⟪x, A x⟫$.

The state type `X` is at the level `Krylov` of `SciLean/Basic.lean`. Sizes are measured in
$‖x‖_2 = √⟪x, x⟫$ (`‖x‖₂`, with `[LawfulRNormInner ℝ X]`), not in $‖·‖$, because Mathlib's norm on a
product is the max norm. `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` are instances. At `ℝ^[I]`,
$‖x‖_2 = ‖x‖$ (`NumLean.LawfulRNormInner.rnorm_eq_norm₂`, `NumLean.norm₂_eq_norm`). -/

section Krylov

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- CG is optimal in the energy norm: for a symmetric positive definite operator with $A x⋆ = b$,
the returned `x` lies in $x_0 + K_k(A, r_0)$, for `k = iterations` and $r_0 = b - A x_0$, and
minimizes
the energy norm of the error over that space. This holds for every status, since here a breakdown
happens only at a zero residual. -/
-- Proof: `cg` at `ℝ` is the Mathlib-only recurrence `cgT` on `WithLp 2 X` (`cg_real`); its
-- residuals are orthogonal and its directions `A`-conjugate, by induction on the steps (`CGInv`),
-- so `x - x⋆` is `A`-orthogonal to `K_k(A, r₀)`, the Galerkin condition (`cgT_galerkin`), and
-- `cgT_minimizes` expands `⟪e + d, A (e + d)⟫`.
theorem cg_minimizes (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 xstar : X) (hstar : A xstar = b)
    (cfg : KrylovConfig ℝ) (r : Result ℝ X) (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations,
        energyNorm A (r.x - xstar) ≤ energyNorm A (x0 + y - xstar) :=
  Spec.LinearAlgebra.cg_minimizes A hA hpos b x0 xstar hstar cfg r hr

/-- CG terminates: for a symmetric positive definite operator on a space of finite dimension $n$,
with `rtol = atol = 0` and an iteration limit of at least $n$, the run reports `.converged` after at
most $n$ iterations, with the exact solution. -/
-- Proof: `cg` at `ℝ` is the Mathlib-only recurrence `cgT` on `WithLp 2 X` (`cg_real`); while the
-- loop runs the residual is nonzero and orthogonal to `Kⱼ` (`CGInv`), so the Krylov spaces grow
-- strictly and `Kₙ = ⊤`, where the residual is `0` and the stopping test `‖r‖₂ ≤ 0` passes; no
-- breakdown before, by `hpos` (`cgT_finite_termination`).
theorem cg_finite_termination [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x))
    (b x0 : X) (cfg : KrylovConfig ℝ) (hrtol : cfg.rtol = 0) (hatol : cfg.atol = 0)
    (hmax : Module.finrank ℝ X ≤ cfg.maxIter) (r : Result ℝ X)
    (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.status = .converged ∧ r.iterations ≤ Module.finrank ℝ X ∧ A r.x = b :=
  Spec.LinearAlgebra.cg_finite_termination A hA hpos b x0 cfg hrtol hatol hmax r hr

/-- The convergence rate of CG in terms of the condition number. On a finite dimensional space, if
the operator is symmetric with $μ ‖x‖_2^2 ≤ ⟪x, A x⟫ ≤ L ‖x‖_2^2$ and $0 < μ$, then with
$κ = L / μ$, after `k = iterations` steps, the energy norm of the error is at most
$2 ((√κ - 1) / (√κ + 1))^k$ times its initial value. -/
-- Proof: `cg` at `ℝ` is `cgT` on `WithLp 2 X` (`cg_real`); from `cgT_minimizes`, `x₀ + y - x⋆ =
-- p(A) (x₀ - x⋆)` for `y = q(A) r₀ ∈ Kₖ` and the shifted Chebyshev polynomial `p = 1 + X q` of
-- degree `≤ k` with `max_{[μ, L]} |p| ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ` (`exists_poly_chebyshev_bound`,
-- from `T_k(cosh θ) = cosh (k θ)`); the spectral theorem for `A` reduces `‖p(A) e‖_A` to `max |p|`
-- on `[μ, L]` (`energyNorm_aeval_le`); `cgT_error_le`.
theorem cg_error_le [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * ‖x‖₂² ≤ inner ℝ x (A x))
    (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖₂²) (b x0 xstar : X) (hstar : A xstar = b)
    (cfg : KrylovConfig ℝ) (r : Result ℝ X) (hr : cg (K := ℝ) A b x0 cfg = r) :
    energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        energyNorm A (x0 - xstar) :=
  Spec.LinearAlgebra.cg_error_le A hA μ L hμ hlow hup b x0 xstar hstar cfg r hr

/-- GMRES minimizes the residual: for a linear operator, without a preconditioner and without a
restart within the run (`restart = 0` or `iterations ≤ restart`), the returned `x` lies in $x_0 +
K_k(A, r_0)$, for `k = iterations` and $r_0 = b - A x_0$, and minimizes $‖b - A
y‖_2$ over that space.
This holds for every status: after a breakdown `x` minimizes over a smaller space, which gives the
same minimum. -/
-- Proof: `gmres` at `ℝ` is the Mathlib-only recurrence `gmresT` on `WithLp 2 X` (`gmres_real`);
-- without a restart within the run its result is that of the first cycle (`gmresT_minimizes`),
-- whose invariant (`GmresInv`, `cycleT_post`) holds the Arnoldi relation in the basis `U` rotated
-- by the Givens rotations, `A vₗ = Σ_{i ≤ l} Rᵢₗ Uᵢ` with `R` upper triangular, and `r₀ = Σᵢ gᵢ
-- Uᵢ`; back substitution solves `R y = g` (`backSolveT_spec`), so the residual is one term `gₜ Uₜ`
-- of the last basis vector (`0` after a lucky breakdown with `rⱼⱼ ≠ 0`), orthogonal to `A K_k`, and
-- Pythagoras gives the minimum (`GmresPost.minimizes`).
theorem gmres_minimizes (A : X →ₗ[ℝ] X) (b x0 : X) (cfg : KrylovConfig ℝ) (restart : ℕ)
    (r : Result ℝ X) (hr : gmres (K := ℝ) A b x0 cfg (fun v => v) restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations, ‖b - A r.x‖₂ ≤ ‖b - A (x0 + y)‖₂ :=
  Spec.LinearAlgebra.gmres_minimizes A b x0 cfg restart r hr hrestart

end Krylov

end SciLean.LinearAlgebra
