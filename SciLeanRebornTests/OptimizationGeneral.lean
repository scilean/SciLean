import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# Optimization on a general point type `X` (generalization plan, Phase 6)

Call shapes of `Optim.minimize`, which takes `{X} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]
[RNorm X R]` and the oracle `fg : X → R × X`, and of `Optim.minimizeBFGS`, which stays at `R^[I]`.
The `example`s only have to elaborate; the iterates at `Float^[n]` are tested in
`Optimization.lean`.

* `Float^[2]`: the Rosenbrock calls of `Examples` and of the tests (`testGradientDescent`,
  `testBFGS`, `testLBFGS`) with `.gradientDescent` (`.fixed`, `.backtracking`) and `.lbfgs`, the
  `minimizeBFGS` calls that replace the former `.bfgs`, and the finite-difference gradient;
* the product `Float^[I] × Float^[J]`, with the quadratic `f (u, w) = ½ ‖u - a‖² + 2 ‖w - b‖²`;
* `Float^[I, J]` and `Complex64^[I]` over `Float` (the real part of the Hermitian product);
* unchanged: `minimizeNewton` and `nelderMead` at `R^[I]`, `minimize1D` and `goldenSection` at `R`.

The `minimize` statements and `gdStep_rate` of `Optimization/Spec.lean` are at a generic `X`; the
section `Spec` derives the former `ℝ^[I]` statements from them and applies them at `ℝ^[I] × ℝ^[J]`
and `ℝ^[I, J]`.

`run` (called from `Main.lean`) tests `minimize` at states that are not `Float^[n]`. The methods are
gradient descent and L-BFGS with memory 0, 1, 5 and 10, each with the line searches `.fixed 0.1`,
`.backtracking` and `.strongWolfe` (15 methods), from the origin, with `gtol = 1e-10`:

* **A product state `Float^[3] × Float^[2]`** against its flat twin at `Float^[5]` (components
  `u₀ u₁ u₂ w₀ w₁`, the order of the flat representation). Two quadratics `½ (v - c)ᵀ Q (v - c)`:
  the uncoupled one of the skeleton (`Q = diag (1, 1, 1, 4, 4)`, gradient `(u - a, 4 (w - b))`) and
  a coupled one (`Q` symmetric, diagonally dominant, with entries between `u` and `w`, so that the
  L-BFGS pairs are not those of the coordinates). The product oracle calls the flat one on `flat p`,
  so both oracles are bitwise the same function. Asserted: same `status` (`.converged`),
  `iterations` and `evals`; `x` within `1e-9` and `f` within `1e-12` of the flat run;
  convergence to the closed-form minimizer `c` within `1e-8`; `lbfgs 0` equals `gradientDescent`
  bitwise (`x`, `f`, `status`, `iterations`, `evals`) for each line search; the default `minimize`
  (`.lbfgs 10 .strongWolfe`, `gtol = 1e-8`) converges to `c` within `1e-6`. **Bitwise or not:** the
  product's `inner` is `⟪u, u⟫ + ⟪w, w⟫` and its `rnorm` is `√(‖u‖² + ‖w‖²)`, while the flat ones
  sum all five components in one pass, so the two differ in the last bit in general (the test
  records `(1e8, 1, 1, 1, 1)`: `10000000000000002` against `10000000000000000`). On these 30 runs
  all iterates nevertheless agree bitwise (measured: 30 of 30 bitwise equal in `x` and `f`), because
  no decision of the line searches or of the stopping tests falls within the rounding difference;
  the asserted tolerances are those a different sum order could use.
* **A nested tensor `Float^[2, 3]`**, `f X = ½ ‖A X - B‖²_F`, `∇f X = Aᵀ (A X - B)` with
  `A = [[2, 1], [-1, 3]]` (smallest eigenvalue of `Aᵀ A` about `4.8`) and `B = A X*`, against
  `Float^[6]` (component `3 i + j`): the same assertions as above (counts, `x`, `f`, the minimizer
  `X*` within `1e-8`); measured: 15 of 15 runs bitwise equal.
* **`Complex64^[3]` over `Float`**, the real inner product `Re⟪·, ·⟫` of the Hermitian one:
  `f z = ½ Re⟪z, H z⟫ - Re⟪b, z⟫` for a Hermitian positive definite `H` with `b = H z*`, gradient
  `H z - b`. Asserted: all 15 methods converge with `gtol = 1e-6` to `z*` within `1e-6` (the
  smallest eigenvalue of `H` is `≥ 1.5`), `f` within `1e-10` of `f z*`, and `f = f x`. The value
  `f z* ≈ -9` limits the progress of a line search to decreases of `f` of order `1e-15`, so `gtol`
  cannot be much below `1e-7` (`cfgC`): with the default `gtol = 1e-8` the default `minimize`
  reaches `z*` to printing precision but stops with `.lineSearchFailed`, which the test accepts
  (as well as `.converged`) and records.
-/

namespace SciLeanRebornTests.OptimizationGeneral

open NumLean SciLeanReborn SciLeanReborn.Optim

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
      FinDiff.Derivatives.gradient (fun y => (Examples.rosenbrock y).1) x))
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
  minimizeNewton fgh ⊞[-1.2, 1.0] .backtracking {}
example : Result Float (Float^[2]) :=
  nelderMead (fun x => (Examples.rosenbrock x).1) ⊞[-1.2, 1.0]
example : Result Float Float :=
  minimize1D (fun x : Float => (x - 1) * (x - 1) + Float.sin x) 0 3
example : Result Float Float :=
  goldenSection (fun x : Float => (x - 1) * (x - 1)) 0 3


/-! ## The statements of `Optimization/Spec.lean` at a general `X`

`minimize_f`, `_antitone`, `_gradientDescent_fixed_eq` and `_converged` are stated at a general `X`
in the recipe `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X] [RNorm X ℝ]`,
`_converged` in `norm₂ ℝ` with the hypothesis `hnorm : ∀ v, RNorm.rnorm v = norm₂ ℝ v`. Here the
former `ℝ^[I]` statements (oracle `fun x => (f x, gradient f x)`, `‖gradient f x‖`, `gdStep`) are
derived from them, and the four are applied at `ℝ^[I] × ℝ^[J]` (`hnorm` is NumLean's
`requiv_rnorm_prod_eq_norm₂`) and at `ℝ^[I, J]`. The rate `gdStep_rate` is stated at an
`AdjointSpace` `X` in `norm₂ ℝ`, with a gradient oracle `g` given by its line derivatives:
`gdStep_rate_tensor` derives the former `ℝ^[I]` statement (`hasDerivAt_line` of the Theory for the
line derivatives of `gradient f`, `norm₂_eq_norm` for the norms), `gdStep_rate_prod` and
`gdStep_rate_nested` apply it, and `minimize_rate_tensor`, `minimize_rate_prod` compose it with
`minimize_gradientDescent_fixed_eq`: the rate of the library's gradient descent with a fixed step.
The axioms are checked at the end (the standard three only). -/

section Spec

open SciLeanReborn.Spec.LinearAlgebra (rnorm_eq_norm_tensor)
open SciLeanReborn.Spec.Optim (gdStep_eq_add_neg)

theorem hnorm_tensor {K : Type} {nK : ℕ} [IndexType K nK] (v : ℝ^[K]) :
    RNorm.rnorm v = norm₂ ℝ v := by
  rw [rnorm_eq_norm_tensor, norm₂_eq_norm]

theorem hnorm_prod (v : ℝ^[I] × ℝ^[J]) : RNorm.rnorm v = norm₂ ℝ v :=
  requiv_rnorm_prod_eq_norm₂ (𝕜 := ℝ)
    (fun a => by rw [← norm₂_sq_eq_re_inner, Tensor.requiv_rnorm_eq_norm₂ (K := ℝ)])
    (fun b => by rw [← norm₂_sq_eq_re_inner, Tensor.requiv_rnorm_eq_norm₂ (K := ℝ)]) v

/-! The former `ℝ^[I]` statements. -/

theorem converged_tensor (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ)
    (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimize (fun x => (f x, gradient f x)) x0 method cfg).status = .converged) :
    ‖gradient f (minimize (fun x => (f x, gradient f x)) x0 method cfg).x‖ ≤ cfg.gtol := by
  have := minimize_converged hnorm_tensor (fun x => (f x, gradient f x)) x0 method cfg hf hx h
  rwa [norm₂_eq_norm] at this

theorem f_tensor (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ) (cfg : Config ℝ) :
    (minimize fg x0 method cfg).f = (fg (minimize fg x0 method cfg).x).1 :=
  minimize_f fg x0 method cfg

theorem antitone_tensor (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimize fg x0 method cfg).x = xs (minimize fg x0 method cfg).iterations :=
  minimize_antitone fg x0 method cfg hls

theorem fixed_eq_tensor (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (minimize (fun x => (f x, gradient f x)) x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (gdStep f α) cfg.maxIter x0 := by
  rw [minimize_gradientDescent_fixed_eq (fun x => (f x, gradient f x)) x0 α cfg hg hf hx]
  refine congrArg (fun F => Nat.iterate F cfg.maxIter x0) (funext fun x => ?_)
  show x - α • gradient f x = gdStep f α x
  rw [gdStep_eq_add_neg, smul_neg, sub_eq_add_neg]

/-! The product `ℝ^[I] × ℝ^[J]` and the nested tensor `ℝ^[I, J]`. -/

theorem converged_prod (fg : ℝ^[I] × ℝ^[J] → ℝ × (ℝ^[I] × ℝ^[J])) (x0 : ℝ^[I] × ℝ^[J])
    (method : Method ℝ) (cfg : Config ℝ) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimize fg x0 method cfg).status = .converged) :
    norm₂ ℝ (fg (minimize fg x0 method cfg).x).2 ≤ cfg.gtol :=
  minimize_converged hnorm_prod fg x0 method cfg hf hx h

theorem f_prod (fg : ℝ^[I] × ℝ^[J] → ℝ × (ℝ^[I] × ℝ^[J])) (x0 : ℝ^[I] × ℝ^[J])
    (method : Method ℝ) (cfg : Config ℝ) :
    (minimize fg x0 method cfg).f = (fg (minimize fg x0 method cfg).x).1 :=
  minimize_f fg x0 method cfg

theorem antitone_prod (fg : ℝ^[I] × ℝ^[J] → ℝ × (ℝ^[I] × ℝ^[J])) (x0 : ℝ^[I] × ℝ^[J])
    (method : Method ℝ) (cfg : Config ℝ) (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → ℝ^[I] × ℝ^[J], xs 0 = x0 ∧
      (∀ k < (minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimize fg x0 method cfg).x = xs (minimize fg x0 method cfg).iterations :=
  minimize_antitone fg x0 method cfg hls

theorem fixed_eq_prod (fg : ℝ^[I] × ℝ^[J] → ℝ × (ℝ^[I] × ℝ^[J])) (x0 : ℝ^[I] × ℝ^[J]) (α : ℝ)
    (cfg : Config ℝ) (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (minimize fg x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (fun x => x - α • (fg x).2) cfg.maxIter x0 :=
  minimize_gradientDescent_fixed_eq fg x0 α cfg hg hf hx

theorem converged_nested (fg : ℝ^[I, J] → ℝ × ℝ^[I, J]) (x0 : ℝ^[I, J]) (method : Method ℝ)
    (cfg : Config ℝ) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (minimize fg x0 method cfg).status = .converged) :
    norm₂ ℝ (fg (minimize fg x0 method cfg).x).2 ≤ cfg.gtol :=
  minimize_converged hnorm_tensor fg x0 method cfg hf hx h

theorem f_nested (fg : ℝ^[I, J] → ℝ × ℝ^[I, J]) (x0 : ℝ^[I, J]) (method : Method ℝ)
    (cfg : Config ℝ) :
    (minimize fg x0 method cfg).f = (fg (minimize fg x0 method cfg).x).1 :=
  minimize_f fg x0 method cfg

theorem antitone_nested (fg : ℝ^[I, J] → ℝ × ℝ^[I, J]) (x0 : ℝ^[I, J]) (method : Method ℝ)
    (cfg : Config ℝ) (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → ℝ^[I, J], xs 0 = x0 ∧
      (∀ k < (minimize fg x0 method cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (minimize fg x0 method cfg).x = xs (minimize fg x0 method cfg).iterations :=
  minimize_antitone fg x0 method cfg hls

theorem fixed_eq_nested (fg : ℝ^[I, J] → ℝ × ℝ^[I, J]) (x0 : ℝ^[I, J]) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (minimize fg x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (fun x => x - α • (fg x).2) cfg.maxIter x0 :=
  minimize_gradientDescent_fixed_eq fg x0 α cfg hg hf hx

/-! The rate `gdStep_rate` at a generic `AdjointSpace` `X`: the former `ℝ^[I]` statement (Mathlib's
`gradient f`, `Differentiable ℝ f`, `LipschitzWith L (gradient f)`, `‖x0 - z‖`, `gdStep`) and the
product and nested tensor. -/

theorem gdStep_rate_tensor (f : ℝ^[I] → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (L : NNReal) (hL : LipschitzWith L (gradient f)) (α : ℝ)
    (hα₀ : 0 < α) (hα : α ≤ 1 / L) (z : ℝ^[I]) (hz : ∀ x, f z ≤ f x) (x0 : ℝ^[I]) (k : ℕ)
    (hk : 0 < k) :
    f (Nat.iterate (gdStep f α) k x0) - f z ≤ ‖x0 - z‖ ^ 2 / (2 * α * k) := by
  have hg : ∀ x v : ℝ^[I],
      HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (gradient f x) v) 0 := fun x v => by
    simpa using Theory.Optim.hasDerivAt_line f hdiff x v 0
  have hL' : ∀ x y : ℝ^[I],
      norm₂ ℝ (gradient f x - gradient f y) ≤ L * norm₂ ℝ (x - y) := fun x y => by
    rw [norm₂_eq_norm, norm₂_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact hL.dist_le_mul x y
  have h := gdStep_rate f (gradient f) hg hconv L hL' α hα₀ hα z hz x0 k hk
  rwa [norm₂_eq_norm] at h

theorem gdStep_rate_prod (f : ℝ^[I] × ℝ^[J] → ℝ) (g : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J])
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
    (hL : ∀ x y, norm₂ ℝ (g x - g y) ≤ L * norm₂ ℝ (x - y)) (α : ℝ) (hα₀ : 0 < α)
    (hα : α ≤ 1 / L) (z : ℝ^[I] × ℝ^[J]) (hz : ∀ x, f z ≤ f x) (x0 : ℝ^[I] × ℝ^[J]) (k : ℕ)
    (hk : 0 < k) :
    f (Nat.iterate (fun x => x - α • g x) k x0) - f z ≤ norm₂ ℝ (x0 - z) ^ 2 / (2 * α * k) :=
  gdStep_rate f g hg hconv L hL α hα₀ hα z hz x0 k hk

theorem gdStep_rate_nested (f : ℝ^[I, J] → ℝ) (g : ℝ^[I, J] → ℝ^[I, J])
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
    (hL : ∀ x y, norm₂ ℝ (g x - g y) ≤ L * norm₂ ℝ (x - y)) (α : ℝ) (hα₀ : 0 < α)
    (hα : α ≤ 1 / L) (z : ℝ^[I, J]) (hz : ∀ x, f z ≤ f x) (x0 : ℝ^[I, J]) (k : ℕ)
    (hk : 0 < k) :
    f (Nat.iterate (fun x => x - α • g x) k x0) - f z ≤ norm₂ ℝ (x0 - z) ^ 2 / (2 * α * k) :=
  gdStep_rate f g hg hconv L hL α hα₀ hα z hz x0 k hk

/-! The rate of the library's gradient descent with a fixed step:
`minimize_gradientDescent_fixed_eq` composed with `gdStep_rate`, at `ℝ^[I]` and at the product. -/

theorem minimize_rate_tensor (f : ℝ^[I] → ℝ) (g : ℝ^[I] → ℝ^[I])
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
    (hL : ∀ x y, norm₂ ℝ (g x - g y) ≤ L * norm₂ ℝ (x - y)) (α : ℝ) (hα₀ : 0 < α)
    (hα : α ≤ 1 / L) (z : ℝ^[I]) (hz : ∀ x, f z ≤ f x) (x0 : ℝ^[I]) (cfg : Config ℝ)
    (hgt : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) (hk : 0 < cfg.maxIter) :
    f (minimize (fun x => (f x, g x)) x0 (.gradientDescent (.fixed α)) cfg).x - f z ≤
      norm₂ ℝ (x0 - z) ^ 2 / (2 * α * cfg.maxIter) := by
  rw [minimize_gradientDescent_fixed_eq (fun x => (f x, g x)) x0 α cfg hgt hf hx]
  exact gdStep_rate f g hg hconv L hL α hα₀ hα z hz x0 cfg.maxIter hk

theorem minimize_rate_prod (f : ℝ^[I] × ℝ^[J] → ℝ) (g : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J])
    (hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0)
    (hconv : ConvexOn ℝ Set.univ f) (L : NNReal)
    (hL : ∀ x y, norm₂ ℝ (g x - g y) ≤ L * norm₂ ℝ (x - y)) (α : ℝ) (hα₀ : 0 < α)
    (hα : α ≤ 1 / L) (z : ℝ^[I] × ℝ^[J]) (hz : ∀ x, f z ≤ f x) (x0 : ℝ^[I] × ℝ^[J])
    (cfg : Config ℝ) (hgt : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (hk : 0 < cfg.maxIter) :
    f (minimize (fun x => (f x, g x)) x0 (.gradientDescent (.fixed α)) cfg).x - f z ≤
      norm₂ ℝ (x0 - z) ^ 2 / (2 * α * cfg.maxIter) := by
  rw [minimize_gradientDescent_fixed_eq (fun x => (f x, g x)) x0 α cfg hgt hf hx]
  exact gdStep_rate f g hg hconv L hL α hα₀ hα z hz x0 cfg.maxIter hk

/-! The axioms: the standard three only. -/

/--
info: 'SciLeanReborn.Optim.minimize_converged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Optim.minimize_converged

/--
info: 'SciLeanReborn.Optim.minimize_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Optim.minimize_f

/--
info: 'SciLeanReborn.Optim.minimize_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Optim.minimize_antitone

/--
info: 'SciLeanReborn.Optim.minimize_gradientDescent_fixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Optim.minimize_gradientDescent_fixed_eq

/--
info: 'SciLeanRebornTests.OptimizationGeneral.converged_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.converged_tensor

/--
info: 'SciLeanRebornTests.OptimizationGeneral.f_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.f_tensor

/--
info: 'SciLeanRebornTests.OptimizationGeneral.antitone_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.antitone_tensor

/--
info: 'SciLeanRebornTests.OptimizationGeneral.fixed_eq_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.fixed_eq_tensor

/--
info: 'SciLeanRebornTests.OptimizationGeneral.converged_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.converged_prod

/--
info: 'SciLeanRebornTests.OptimizationGeneral.f_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.f_prod

/--
info: 'SciLeanRebornTests.OptimizationGeneral.antitone_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.antitone_prod

/--
info: 'SciLeanRebornTests.OptimizationGeneral.fixed_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.fixed_eq_prod

/--
info: 'SciLeanRebornTests.OptimizationGeneral.converged_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.converged_nested

/--
info: 'SciLeanRebornTests.OptimizationGeneral.f_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.f_nested

/--
info: 'SciLeanRebornTests.OptimizationGeneral.antitone_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.antitone_nested

/--
info: 'SciLeanRebornTests.OptimizationGeneral.fixed_eq_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.fixed_eq_nested

/--
info: 'SciLeanReborn.Optim.gdStep_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Optim.gdStep_rate

/--
info: 'SciLeanRebornTests.OptimizationGeneral.gdStep_rate_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.gdStep_rate_tensor

/--
info: 'SciLeanRebornTests.OptimizationGeneral.gdStep_rate_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.gdStep_rate_prod

/--
info: 'SciLeanRebornTests.OptimizationGeneral.gdStep_rate_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.gdStep_rate_nested

/--
info: 'SciLeanRebornTests.OptimizationGeneral.minimize_rate_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.minimize_rate_tensor

/--
info: 'SciLeanRebornTests.OptimizationGeneral.minimize_rate_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanRebornTests.OptimizationGeneral.minimize_rate_prod

end Spec

/-! ## Run-time tests -/

section Run

/-- The product state: `u : Float^[3]` and `w : Float^[2]`. -/
abbrev PState := Float^[3] × Float^[2]

/-- Its flat twin, components `u₀ u₁ u₂ w₀ w₁` (the order of the flat representation of the
product). -/
abbrev FState := Float^[5]

/-- The flat form of a product state. -/
def flat (x : PState) : FState :=
  Tensor.ofFn fun i : Fin 5 =>
    if h : i.val < 3 then x.1[(⟨i.val, h⟩ : Fin 3)] else x.2[(⟨i.val - 3, by omega⟩ : Fin 2)]

/-- The product form of a flat state. -/
def unflat (u : FState) : PState :=
  (Tensor.ofFn fun k : Fin 3 => u[(⟨k.val, by omega⟩ : Fin 5)],
    Tensor.ofFn fun k : Fin 2 => u[(⟨k.val + 3, by omega⟩ : Fin 5)])

/-- The Hessian of the uncoupled quadratic `½ ‖u - a‖² + 2 ‖w - b‖²` (the one of `quadFG`; the
gradient of the second part is `4 (w - b)`): `diag (1, 1, 1, 4, 4)`. -/
def qDiag (i j : Fin 5) : Float :=
  if i == j then (if i.val < 3 then 1 else 4) else 0

/-- The Hessian of the coupled quadratic: a symmetric, diagonally dominant (so positive definite)
matrix with the diagonal `2 + i`, `0.5` on the two neighbouring diagonals (which couples `u₂` with
`w₀`) and `0.3` between `u₀` and `w₁`. -/
def qCoupled (i j : Fin 5) : Float :=
  if i == j then 2 + i.val.toFloat
  else if i.val + 1 == j.val || j.val + 1 == i.val then 0.5
  else if (i.val == 0 && j.val == 4) || (i.val == 4 && j.val == 0) then 0.3 else 0

/-- The minimizer of the quadratics (`u = a`, `w = b`), flat. -/
def cStar : FState := ⊞[1.0, -2.0, 0.5, 3.0, -1.0]

/-- The oracle `(f, ∇f)` of `½ (v - c)ᵀ Q (v - c)` at the flat state. -/
def quadF (Q : Fin 5 → Fin 5 → Float) (v : FState) : Float × FState :=
  let r : FState := Tensor.ofFn fun i : Fin 5 => v[i] - cStar[i]
  let g : FState := Tensor.ofFn fun i : Fin 5 =>
    (List.finRange 5).foldl (fun acc j => acc + Q i j * r[j]) 0
  (0.5 * Inner.inner Float r g, g)

/-- The same at the product state: the same arithmetic on the same components, so the oracles agree
bitwise and the runs can differ only through `inner`, `rnorm` (which sum `u` and `w` separately) and
the line searches' decisions that depend on them. -/
def quadP (Q : Fin 5 → Fin 5 → Float) (p : PState) : Float × PState :=
  let r := quadF Q (flat p)
  (r.1, unflat r.2)

/-- The largest absolute difference of a product state and a flat state. -/
def distPF (a : PState) (b : FState) : Float :=
  (List.finRange 5).foldl (fun m i => max m ((flat a)[i] - b[i]).abs) 0

/-- The line searches of the tests (`fixed` with a step small enough for the quadratics). -/
def lineSearches : List (String × LineSearch Float) :=
  [("fixed 0.1", .fixed 0.1), ("backtracking", .backtracking), ("strongWolfe", .strongWolfe)]

/-- Gradient descent and L-BFGS with memory 0, 1, 5, 10, each with the three line searches. -/
def methods : List (String × Method Float) :=
  lineSearches.map (fun (n, ls) => (s!"gd {n}", Method.gradientDescent ls)) ++
  lineSearches.flatMap fun (n, ls) =>
    [0, 1, 5, 10].map fun m => (s!"lbfgs {m} {n}", Method.lbfgs m ls)

/-- The tolerances of the quadratic runs. -/
def cfgQ : Config Float := { gtol := 1e-10, maxIter := 5000 }

/-- The product runs against the flat twin. -/
def testProduct : IO Unit := do
  let mut bitwise := 0
  let mut total := 0
  let mut worst : Float := 0
  let x0F : FState := 0
  let x0P : PState := unflat x0F
  for (qname, Q) in [("uncoupled", qDiag), ("coupled", qCoupled)] do
    for (name, m) in methods do
      let rp := minimize (quadP Q) x0P m cfgQ
      let rf := minimize (quadF Q) x0F m cfgQ
      let tag := s!"product {qname} {name}"
      expect s!"{tag} status" (rp.status == rf.status && rp.status == .converged)
      expect s!"{tag} iterations" (rp.iterations == rf.iterations)
        s!"{rp.iterations} vs {rf.iterations}"
      expect s!"{tag} evals" (rp.evals == rf.evals) s!"{rp.evals} vs {rf.evals}"
      let dx := distPF rp.x rf.x
      expect s!"{tag} x vs flat" (dx ≤ 1e-9) s!"{dx}"
      expect s!"{tag} f vs flat" ((rp.f - rf.f).abs ≤ 1e-12) s!"{rp.f} vs {rf.f}"
      -- the closed-form minimizer: `‖g‖ ≤ 1e-10` and the smallest eigenvalue of `Q` is `≥ 1`
      expect s!"{tag} minimizer" (distPF rp.x cStar ≤ 1e-8) s!"{distPF rp.x cStar}"
      total := total + 1
      worst := max worst dx
      if dx == 0 && rp.f == rf.f then bitwise := bitwise + 1
  IO.println s!"product vs flat: {total} runs, same counts; {bitwise} bitwise equal in x and f, \
    largest difference in x {worst}"
  -- the two summation orders: the product's `inner` is `⟪u, u⟫ + ⟪w, w⟫`, the flat one a single sum
  let sample : FState := ⊞[1.0e8, 1.0, 1.0, 1.0, 1.0]
  let ip := Inner.inner Float (unflat sample) (unflat sample)
  let ifl := Inner.inner Float sample sample
  expect "product inner = inner u + inner w"
    (ip == Inner.inner Float (unflat sample).1 (unflat sample).1 +
      Inner.inner Float (unflat sample).2 (unflat sample).2)
  expect "product inner vs flat" ((ip - ifl).abs ≤ 4) s!"{ip} vs {ifl}"
  IO.println s!"product inner vs flat on a sample: {ip} vs {ifl}, bitwise equal {ip == ifl}"
  -- memory 0 is gradient descent, bitwise
  for (qname, Q) in [("uncoupled", qDiag), ("coupled", qCoupled)] do
    for (n, ls) in lineSearches do
      let a := minimize (quadP Q) x0P (.lbfgs 0 ls) cfgQ
      let b := minimize (quadP Q) x0P (.gradientDescent ls) cfgQ
      expect s!"product {qname} lbfgs 0 {n} = gradient descent"
        (distPF a.x (flat b.x) == 0 && a.f == b.f && a.status == b.status &&
          a.iterations == b.iterations && a.evals == b.evals)
  -- the defaults (`.lbfgs 10 .strongWolfe`, `gtol = 1e-8`)
  for (qname, Q) in [("uncoupled", qDiag), ("coupled", qCoupled)] do
    let r := minimize (quadP Q) x0P
    expect s!"product {qname} default status" (r.status == .converged)
    expect s!"product {qname} default minimizer" (distPF r.x cStar ≤ 1e-6) s!"{distPF r.x cStar}"
    IO.println s!"product {qname} default: {r.iterations} iterations, {r.evals} evals"

/-- The nested state `X : Float^[2, 3]` and its flat twin, component `3 i + j`. -/
abbrev NState := Float^[2, 3]

/-- The matrix `A = [[2, 1], [-1, 3]]` of `½ ‖A X - B‖²_F`. -/
def nA (i k : Fin 2) : Float :=
  if i.val == 0 then (if k.val == 0 then 2 else 1) else (if k.val == 0 then -1 else 3)

/-- The minimizer `X*`. -/
def nStar : NState :=
  Tensor.ofFn fun ij : Fin 2 × Fin 3 => 1.0 + 0.5 * ij.1.val.toFloat - 0.25 * ij.2.val.toFloat

/-- The flat form of a nested state. -/
def flatN (x : NState) : Float^[6] :=
  Tensor.ofFn fun c : Fin 6 =>
    x[((⟨c.val / 3, by omega⟩ : Fin 2), (⟨c.val % 3, by omega⟩ : Fin 3))]

/-- The nested state of a flat one. -/
def unflatN (u : Float^[6]) : NState :=
  Tensor.ofFn fun ij : Fin 2 × Fin 3 => u[(⟨3 * ij.1.val + ij.2.val, by omega⟩ : Fin 6)]

/-- `B = A X*`. -/
def nB : NState :=
  Tensor.ofFn fun ij : Fin 2 × Fin 3 =>
    nA ij.1 0 * nStar[((0 : Fin 2), ij.2)] + nA ij.1 1 * nStar[((1 : Fin 2), ij.2)]

/-- The oracle of `f X = ½ ‖A X - B‖²_F`, `∇f X = Aᵀ (A X - B)`. -/
def nFG (x : NState) : Float × NState :=
  let r : NState := Tensor.ofFn fun ij : Fin 2 × Fin 3 =>
    nA ij.1 0 * x[((0 : Fin 2), ij.2)] + nA ij.1 1 * x[((1 : Fin 2), ij.2)] - nB[ij]
  let g : NState := Tensor.ofFn fun ij : Fin 2 × Fin 3 =>
    nA 0 ij.1 * r[((0 : Fin 2), ij.2)] + nA 1 ij.1 * r[((1 : Fin 2), ij.2)]
  (0.5 * Inner.inner Float r r, g)

/-- The flat twin, the same arithmetic on the component `3 i + j`. -/
def nFGF (u : Float^[6]) : Float × Float^[6] :=
  let at_ (c : Fin 6) (k : Fin 2) : Fin 6 := ⟨3 * k.val + c.val % 3, by omega⟩
  let row (c : Fin 6) : Fin 2 := ⟨c.val / 3, by omega⟩
  let r : Float^[6] := Tensor.ofFn fun c : Fin 6 =>
    nA (row c) 0 * u[at_ c 0] + nA (row c) 1 * u[at_ c 1] - (flatN nB)[c]
  let g : Float^[6] := Tensor.ofFn fun c : Fin 6 =>
    nA 0 (row c) * r[at_ c 0] + nA 1 (row c) * r[at_ c 1]
  (0.5 * Inner.inner Float r r, g)

/-- The largest absolute difference of a nested state and a flat state. -/
def distNF (a : NState) (b : Float^[6]) : Float :=
  (List.finRange 6).foldl (fun m i => max m ((flatN a)[i] - b[i]).abs) 0

/-- The nested runs against the flat twin, and against the closed-form minimizer `X*`. -/
def testNested : IO Unit := do
  let mut bitwise := 0
  let mut total := 0
  let mut worst : Float := 0
  let x0F : Float^[6] := 0
  let x0N : NState := unflatN x0F
  for (name, m) in methods do
    let rn := minimize nFG x0N m cfgQ
    let rf := minimize nFGF x0F m cfgQ
    let tag := s!"nested {name}"
    expect s!"{tag} status" (rn.status == rf.status && rn.status == .converged)
    expect s!"{tag} iterations" (rn.iterations == rf.iterations)
      s!"{rn.iterations} vs {rf.iterations}"
    expect s!"{tag} evals" (rn.evals == rf.evals) s!"{rn.evals} vs {rf.evals}"
    let dx := distNF rn.x rf.x
    expect s!"{tag} x vs flat" (dx ≤ 1e-9) s!"{dx}"
    expect s!"{tag} f vs flat" ((rn.f - rf.f).abs ≤ 1e-12) s!"{rn.f} vs {rf.f}"
    -- the Hessian `Aᵀ A` has the smallest eigenvalue `≈ 4.8`
    expect s!"{tag} minimizer" (distNF rn.x (flatN nStar) ≤ 1e-8) s!"{distNF rn.x (flatN nStar)}"
    total := total + 1
    worst := max worst dx
    if dx == 0 && rn.f == rf.f then bitwise := bitwise + 1
  IO.println s!"nested vs flat: {total} runs, same counts; {bitwise} bitwise equal in x and f, \
    largest difference in x {worst}"

/-- The complex state `z : Complex64^[3]`. -/
abbrev CState := Complex64^[3]

/-- The real and imaginary part of the entry `Hᵢⱼ` of the Hermitian matrix `H` (diagonal `3, 4, 5`,
`H₀₁ = 1 + 0.5 i`, `H₀₂ = 0.2 - 0.3 i`, `H₁₂ = -0.5 + 0.25 i`; diagonally dominant, so positive
definite). -/
def hEntry (i j : Fin 3) : Float × Float :=
  let up (i j : Fin 3) : Float × Float :=
    match i.val, j.val with
    | 0, 1 => (1, 0.5)
    | 0, 2 => (0.2, -0.3)
    | _, _ => (-0.5, 0.25)
  if i == j then (3 + i.val.toFloat, 0)
  else if i.val < j.val then up i j
  else ((up j i).1, -(up j i).2)

/-- `H z`. -/
def hMul (z : CState) : CState :=
  Tensor.ofFn fun i : Fin 3 =>
    (⟨(List.finRange 3).foldl
        (fun acc j => acc + (hEntry i j).1 * z[j].re - (hEntry i j).2 * z[j].im) 0,
      (List.finRange 3).foldl
        (fun acc j => acc + (hEntry i j).1 * z[j].im + (hEntry i j).2 * z[j].re) 0⟩ : Complex64)

/-- The minimizer `z*`. -/
def zStar : CState :=
  Tensor.ofFn fun k : Fin 3 =>
    (⟨1.0 - 0.5 * k.val.toFloat, 0.25 + 0.75 * k.val.toFloat⟩ : Complex64)

/-- `b = H z*`. -/
def bVec : CState := hMul zStar

/-- The oracle of `f z = ½ Re⟪z, H z⟫ - Re⟪b, z⟫` for the real inner product of `Complex64^[3]` over
`Float` (`Re` of the Hermitian one): the gradient is `H z - b` since `H` is Hermitian. -/
def cFG (z : CState) : Float × CState :=
  let hz := hMul z
  (0.5 * Inner.inner Float z hz - Inner.inner Float bVec z,
    Tensor.ofFn fun k : Fin 3 => (⟨hz[k].re - bVec[k].re, hz[k].im - bVec[k].im⟩ : Complex64))

/-- The largest absolute difference of the real and imaginary parts of two complex states. -/
def distC (a b : CState) : Float :=
  (List.finRange 3).foldl (fun m k => max m (max (a[k].re - b[k].re).abs (a[k].im - b[k].im).abs)) 0

/-- The tolerances of the complex runs. The value at the minimizer is `f* = -½ Re⟪b, z*⟫ ≈ -9`, so
a decrease of `f` below `1e-15` is not visible and a line search cannot make progress once
`‖∇f‖² / λ` is of that order (`‖∇f‖ ≈ 1e-7`): `gtol` is `1e-6`. -/
def cfgC : Config Float := { gtol := 1e-6, maxIter := 5000 }

/-- The complex runs against the closed-form minimizer. -/
def testComplex : IO Unit := do
  let z0 : CState := 0
  let fStar := cFG zStar
  expect "complex gradient at z* is zero" (distC (cFG zStar).2 0 ≤ 1e-14)
  for (name, m) in methods do
    let r := minimize cFG z0 m cfgC
    let tag := s!"complex {name}"
    expect s!"{tag} status" (r.status == .converged)
    -- `‖∇f‖ ≤ 1e-6` and the smallest eigenvalue of `H` is `≥ 1.5`
    expect s!"{tag} minimizer" (distC r.x zStar ≤ 1e-6) s!"{distC r.x zStar}"
    expect s!"{tag} f" ((r.f - fStar.1).abs ≤ 1e-10) s!"{r.f} vs {fStar.1}"
    expect s!"{tag} f = f x" (r.f == (cFG r.x).1)
  let r := minimize cFG z0
  -- the default `gtol = 1e-8` is below the floor `f*` imposes (see `cfgC`): the line search can
  -- fail at the minimizer
  expect "complex default status" (r.status == .converged || r.status == .lineSearchFailed)
    s!"{repr r.status}"
  expect "complex default minimizer" (distC r.x zStar ≤ 1e-6) s!"{distC r.x zStar}"
  IO.println s!"complex default: {r.iterations} iterations, {r.evals} evals, \
    status {repr r.status}, |x - z*| {distC r.x zStar}, f - f* {r.f - fStar.1}"

/-- All run-time tests of this module. -/
def run : IO Unit := do
  testProduct
  testNested
  testComplex

end Run

end SciLeanRebornTests.OptimizationGeneral
