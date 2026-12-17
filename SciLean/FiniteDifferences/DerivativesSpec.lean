/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Derivatives
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import SciLean.FiniteDifferences.Internal.Theory.Derivatives
public import SciLean.FiniteDifferences.Internal.Spec.Derivatives
public import SciLean.FiniteDifferences.Internal.Spec.Gradient
public import SciLean.FiniteDifferences.Internal.Spec.Jvp
public import SciLean.FiniteDifferences.StencilsSpec

/-!
# Finite differences: numerical differentiation, guarantees

What the functions of `SciLean.FiniteDifferences.Derivatives` are proved to do.

* **The derivative:** `derivative_levels_zero`, `derivative_central2_richardson`,
  `derivative_forward1_richardson`.
* **Its accuracy:** `derivative_central2_error`, `derivative_central2_richardson_error`.
* **Its error estimate and cost:** `derivative_error_eq`, `derivative_central2_evals`.
* **Gradient, Jacobian, Hessian:** `gradient_eq_applyAt`, `jacobian_eq_applyAt`, `hessian_diag`,
  `hessian_offDiag`, `hessian_symm`.
* **Jacobian-vector product:** `jvp_eq_sum`, `jvp_forward1`, `jvp_zero`, `jvp_forward1_tendsto`.

All statements are at `R := ℝ`, and most use an explicit nonzero step: the automatic step depends on
`machinePrec`, which is `0` at `ℝ`. It is tested, but no theorem covers it, nor rounding error. At
`ℝ` the status `stepTooSmall` occurs only when a step reaches `0`.
-/

@[expose] public section

namespace SciLean.FinDiff.Derivatives

open NumLean

variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The coordinate vector $e_i$: `1` at `i`, `0` elsewhere. -/
def unitVec [DecidableEq I] (i : I) : ℝ^[I] :=
  Tensor.ofFn fun j : I => if j = i then (1 : ℝ) else 0

/-- `f` restricted to the line through `x` along the coordinate `i`, as a function of the value of
that coordinate. These are the one-variable functions that `SciLean.FinDiff.Derivatives.gradient`
differentiates. -/
noncomputable def alongCoord [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (i : I) : ℝ → ℝ :=
  fun t => f (x + (t - x[i]) • unitVec i)

/-! ### The scalar derivative -/

/-- With `levels = 0` and an explicit nonzero step, `SciLean.FinDiff.Derivatives.derivative` returns
the plain difference quotient: no extrapolation happens. -/
theorem derivative_levels_zero {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k)
    (cfg : Config ℝ) (hl : cfg.levels = 0) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x s cfg).value = s.applyAt f x h :=
  Spec.FinDiff.Derivatives.derivative_levels_zero f x h s cfg hl hs hh

/-- With `SciLean.FinDiff.Stencil.central2`, `levels = 0` and an explicit nonzero step, the value is
the textbook central difference. -/
theorem derivative_central2_levels_zero (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 0) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.central2 cfg).value = (f (x + h) - f (x - h)) / (2 * h) :=
  (derivative_levels_zero f x h _ cfg hl hs hh).trans (Stencil.central2_applyAt f x h hh)

/-- The central quotient is second order: if the third derivative is at most `M` on
$[x - h, x + h]$, the value with `levels = 0` is within $h^2 M / 6$ of the derivative. -/
-- Proof: `taylor_mean_remainder_bound`.
theorem derivative_central2_error (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x h M : ℝ)
    (cfg : Config ℝ) (hl : cfg.levels = 0) (hs : cfg.step = some h) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 3 f y| ≤ M) :
    |(derivative f x Stencil.central2 cfg).value - deriv f x| ≤ h ^ 2 * M / 6 :=
  Spec.FinDiff.Derivatives.derivative_central2_error f hf x h M cfg hl hs hh hM

/-- One Richardson level of `SciLean.FinDiff.Stencil.central2` with ratio `2` is the textbook
combination $(4 D(h/2) - D(h)) / 3$ of two quotients. -/
theorem derivative_central2_richardson (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 1) (hf : cfg.factor = 2) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.central2 cfg).value =
      (4 * Stencil.central2.applyAt f x (h / 2) - Stencil.central2.applyAt f x h) / 3 :=
  Spec.FinDiff.Derivatives.derivative_central2_richardson f x h cfg hl hf hs hh

/-- One Richardson level makes the central quotient fourth order: there is a universal constant `C`
such that, if the fifth derivative is at most `M` on $[x - h, x + h]$, the value is within
$C h^4 M$ of the derivative. -/
-- Proof: the Taylor expansion of `f` to order 5 at `x`, as in `derivative_central2_error`.
theorem derivative_central2_richardson_error :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 5 f) (x h M : ℝ) (cfg : Config ℝ),
      cfg.levels = 1 → cfg.factor = 2 → cfg.step = some h → 0 < h →
      (∀ y, |y - x| ≤ h → |iteratedDeriv 5 f y| ≤ M) →
      |(derivative f x Stencil.central2 cfg).value - deriv f x| ≤ C * h ^ 4 * M :=
  ⟨1 / 288, fun f hf x h M cfg hl hf2 hs hh hM =>
    Spec.FinDiff.Derivatives.derivative_central2_richardson_error f hf x h M cfg hl hf2 hs hh hM⟩

/-- A stencil that is not symmetric removes one power per level: one level of
`SciLean.FinDiff.Stencil.forward1` with ratio `2` is $2 D(h/2) - D(h)$. -/
theorem derivative_forward1_richardson (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 1) (hf : cfg.factor = 2) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.forward1 cfg).value =
      2 * Stencil.forward1.applyAt f x (h / 2) - Stencil.forward1.applyAt f x h :=
  Spec.FinDiff.Derivatives.derivative_forward1_richardson f x h cfg hl hf hs hh

/-- If a run used at least one level, its `Result.error` is the distance of its value from the value
of the same run with one level fewer. -/
-- Proof: the table is computed level by level, and a level does not depend on the levels after it.
theorem derivative_error_eq {k : ℕ} (f : ℝ → ℝ) (x : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hl : 0 < (derivative f x s cfg).levels) :
    (derivative f x s cfg).error =
      |(derivative f x s cfg).value -
        (derivative f x s { cfg with levels := (derivative f x s cfg).levels - 1 }).value| :=
  Spec.FinDiff.Derivatives.derivative_error_eq f x s cfg hl

/-- A run of `SciLean.FinDiff.Stencil.central2` that ends in `Status.maxLevels` with `L > 0` levels
calls the function `2 (L + 1)` times. With `levels = 0` the count is `4`, because the estimate needs
a second quotient; no theorem states that case. -/
theorem derivative_central2_evals (f : ℝ → ℝ) (x : ℝ) (cfg : Config ℝ)
    (hL0 : 0 < cfg.levels) (hL : (derivative f x Stencil.central2 cfg).status = .maxLevels) :
    (derivative f x Stencil.central2 cfg).evals = 2 * (cfg.levels + 1) :=
  Spec.FinDiff.Derivatives.derivative_central2_evals f x cfg hL0 hL

/-! ### Gradient, Jacobian, Hessian -/

/-- Each entry of `SciLean.FinDiff.Derivatives.gradient` with an explicit nonzero step is the
stencil applied to the function along that coordinate. -/
theorem gradient_eq_applyAt [DecidableEq I] {k : ℕ} (f : ℝ^[I] → ℝ) (x : ℝ^[I])
    (s : Stencil ℝ k) (h : ℝ) (hh : h ≠ 0) (i : I) :
    (gradient f x s (some h))[i] = s.applyAt (alongCoord f x i) x[i] h :=
  Spec.FinDiff.Derivatives.gradient_eq_applyAt f x s h hh i

/-- The gradient by `SciLean.FinDiff.Stencil.central2` is the textbook central difference in each
coordinate. -/
theorem gradient_central2 [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0)
    (i : I) :
    (gradient f x Stencil.central2 (some h))[i] =
      (f (x + h • unitVec i) - f (x - h • unitVec i)) / (2 * h) :=
  Spec.FinDiff.Derivatives.gradient_central2 f x h hh i

/-- Each entry `[j, i]` of `SciLean.FinDiff.Derivatives.jacobian` with an explicit nonzero step is
the stencil applied to output `j` along coordinate `i`. -/
theorem jacobian_eq_applyAt [DecidableEq I] {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I])
    (s : Stencil ℝ k) (h : ℝ) (hh : h ≠ 0) (j : J) (i : I) :
    (jacobian f x s (some h))[j, i] =
      s.applyAt (fun t => (f (x + (t - x[i]) • unitVec i))[j]) x[i] h :=
  Spec.FinDiff.Derivatives.jacobian_eq_applyAt f x s h hh j i

/-- The Jacobian of a function with one output is its gradient, for every step and stencil. -/
theorem jacobian_eq_gradient {k : ℕ} (g : ℝ^[I] → ℝ) (x : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (i : I) :
    (jacobian (fun y => (Tensor.ofFn fun _ : Unit => g y : ℝ^[Unit])) x s step)[(), i] =
      (gradient g x s step)[i] :=
  Spec.FinDiff.Derivatives.jacobian_eq_gradient g x s step i

/-- The diagonal of `SciLean.FinDiff.Derivatives.hessian` with an explicit nonzero step is the
second difference `SciLean.FinDiff.Stencil.secondCentral2` along the coordinate. -/
theorem hessian_diag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0) (i : I) :
    (hessian f x (some h))[i, i] = Stencil.secondCentral2.applyAt (alongCoord f x i) x[i] h :=
  Spec.FinDiff.Derivatives.hessian_diag f x h hh i

/-- An entry off the diagonal of `SciLean.FinDiff.Derivatives.hessian` with an explicit nonzero step
is the textbook mixed difference of four values. -/
theorem hessian_offDiag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0)
    (i j : I) (hij : i ≠ j) :
    (hessian f x (some h))[i, j] =
      (f (x + h • unitVec i + h • unitVec j) - f (x + h • unitVec i - h • unitVec j) -
        f (x - h • unitVec i + h • unitVec j) + f (x - h • unitVec i - h • unitVec j)) /
        (4 * h ^ 2) :=
  Spec.FinDiff.Derivatives.hessian_offDiag f x h hh i j hij

/-- `SciLean.FinDiff.Derivatives.hessian` is exactly symmetric, for every function and step. -/
theorem hessian_symm [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (step : Option ℝ) (i j : I) :
    (hessian f x step)[i, j] = (hessian f x step)[j, i] :=
  Spec.FinDiff.Derivatives.hessian_symm f x step i j

/-! ### The Jacobian-vector product

These statements hold for lawful vector spaces `X` and `Y`, in the sense of the level `Lawful` of
`SciLean/Basic.lean`: `ℝ^[I]`, products and `ℝ^[I, J]` are instances. The norm in the step and the
zero test is `‖·‖₂`, whose laws are hypotheses: `hz` says the norm of `0` is `0`, and `hdef` says
that only `0` has norm at most `0`. -/

section Jvp

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ]
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Axpy ℝ Y] [LawfulAxpy ℝ Y]

/-- For a nonzero direction and an explicit step, `SciLean.FinDiff.Derivatives.jvp` is the stencil
sum along the line through `x` in the direction `v`. A zero offset reads the given `fx`, or else
`f x`. -/
theorem jvp_eq_sum {k : ℕ} (f : X → Y) (x v : X) (hv : 0 < ‖v‖₂) (s : Stencil ℝ k)
    (h : ℝ) (fx : Option Y) :
    jvp f x v s (some h) fx = (h ^ s.derivative)⁻¹ • ∑ l : Fin k, s.weights.get l •
      (if s.offsets[l] = 0 then fx.getD (f x) else
        f (x + (((s.offsets[l] : ℤ) : ℝ) * h) • v)) :=
  Spec.FinDiff.Derivatives.jvp_eq_sum f x v hv s h fx

/-- For a nonzero direction and an explicit step, each linear functional of
`SciLean.FinDiff.Derivatives.jvp`, such as a component of `ℝ^[J]`, is the stencil applied to that
functional of the function along the line. -/
theorem jvp_eq_applyAt {k : ℕ} (f : X → Y) (x v : X) (hv : 0 < ‖v‖₂)
    (s : Stencil ℝ k) (h : ℝ) (φ : Y →ₗ[ℝ] ℝ) :
    φ (jvp f x v s (some h)) = s.applyAt (fun t => φ (f (x + t • v))) 0 h :=
  Spec.FinDiff.Derivatives.jvp_eq_applyAt f x v hv s h φ

/-- With `SciLean.FinDiff.Stencil.forward1` and a nonzero step, the product is the difference
quotient of the function along `v`. -/
theorem jvp_forward1 (hdef : ∀ v : X, ‖v‖₂ ≤ 0 → v = 0) (f : X → Y) (x v : X) (h : ℝ)
    (hh : h ≠ 0) :
    jvp f x v Stencil.forward1 (some h) = h⁻¹ • (f (x + h • v) - f x) :=
  Spec.FinDiff.Derivatives.jvp_forward1 hdef f x v h hh

/-- Passing the correct `fx` does not change the result, for every step and stencil. -/
theorem jvp_fx {k : ℕ} (f : X → Y) (x v : X) (s : Stencil ℝ k) (step : Option ℝ) :
    jvp f x v s step (some (f x)) = jvp f x v s step :=
  Spec.FinDiff.Derivatives.jvp_fx f x v s step

/-- A zero direction gives `0`, for every stencil, step and `fx`. -/
theorem jvp_zero (hz : ‖(0 : X)‖₂ = 0) {k : ℕ} (f : X → Y) (x : X) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option Y) : jvp f x 0 s step fx = 0 :=
  Spec.FinDiff.Derivatives.jvp_zero hz f x s step fx

section CopyInto

variable [CopyInto X] [CopyInto Y]

/-- `SciLean.FinDiff.Derivatives.jvpInPlace` gives the value of `SciLean.FinDiff.Derivatives.jvp`,
with any buffers, as long as the in-place function computes the pure one whatever its buffer holds.
-/
theorem jvpInPlace_eq {k : ℕ}
    (f : X → Y → Y) (fp : X → Y) (hf : ∀ y b, f y b = fp y) (x v xs : X) (fxb w dst : Y)
    (s : Stencil ℝ k) (step : Option ℝ) (fx : Option Y) :
    jvpInPlace f x v xs fxb w dst s step fx = jvp fp x v s step fx :=
  Spec.FinDiff.Derivatives.jvpInPlace_eq_jvp f fp hf x v xs fxb w dst s step fx

end CopyInto

end Jvp

section JvpNormed

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axpy ℝ Y] [LawfulAxpy ℝ Y]

open Filter Topology in
/-- Consistency: for a function differentiable at `x`, the forward Jacobian-vector product with an
explicit step tends to the true directional derivative as the step goes to `0`. -/
-- Proof: `jvp_forward1` and the slope characterization of `HasDerivAt` for the line
-- `t ↦ f (x + t v)`.
theorem jvp_forward1_tendsto (hdef : ∀ v : X, ‖v‖₂ ≤ 0 → v = 0) (f : X → Y)
    (x v : X) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => jvp f x v Stencil.forward1 (some h)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ f x v)) :=
  Spec.FinDiff.Derivatives.jvp_forward1_tendsto hdef f x v hf

end JvpNormed

end SciLean.FinDiff.Derivatives
