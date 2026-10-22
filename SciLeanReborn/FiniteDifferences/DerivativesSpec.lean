module

public import SciLeanReborn.FiniteDifferences.Derivatives
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Derivatives
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Derivatives
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Gradient
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Jvp
public import SciLeanReborn.FiniteDifferences.StencilsSpec

/-!
# Finite differences: numerical differentiation, specification

What the functions of `SciLeanReborn.FiniteDifferences.Derivatives` compute and what they
guarantee. All statements are at `R := ℝ`, with the step given explicitly
(`step = some h`, `h ≠ 0`):
the automatic step is `Float` behaviour (it uses `machinePrec`, which is `0` at `ℝ`) and is
documented and tested, not a theorem's subject. At `ℝ` the status `stepTooSmall` does not occur
for `h ≠ 0`.

The proofs are one-line delegations to `Internal/Spec/Derivatives.lean` (the scalar derivative)
and `Internal/Spec/Gradient.lean` (the entries of `gradient`, `jacobian`, `hessian`) and
`Internal/Spec/Jvp.lean` (the directional difference `jvp`, `jvpInPlace`).
-/

@[expose] public section

namespace SciLeanReborn.FinDiff.Derivatives

open NumLean

variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The coordinate vector `eᵢ`: `1` at `i`, `0` elsewhere. -/
def unitVec [DecidableEq I] (i : I) : ℝ^[I] :=
  Tensor.ofFn fun j : I => if j = i then (1 : ℝ) else 0

/-- The restriction of `f` to the line through `x` along the coordinate `i`:
`t ↦ f (x + (t - xᵢ) eᵢ)`, the function of one variable the stencils of `gradient` and
`jacobian` are applied to. -/
noncomputable def alongCoord [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (i : I) : ℝ → ℝ :=
  fun t => f (x + (t - x[i]) • unitVec i)

/-! ### The scalar derivative -/

/-- With no extrapolation (`levels = 0`) and an explicit step `h`, `derivative` is the stencil
applied at `x`: `value = s.applyAt f x h`.
Proof: routine. -/
theorem derivative_levels_zero {k : ℕ} (f : ℝ → ℝ) (x h : ℝ) (s : Stencil ℝ k)
    (cfg : Config ℝ) (hl : cfg.levels = 0) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x s cfg).value = s.applyAt f x h :=
  Spec.FinDiff.Derivatives.derivative_levels_zero f x h s cfg hl hs hh

/-- The central difference quotient: for `Stencil.central2` with no extrapolation,
`value = (f (x + h) - f (x - h)) / (2 h)`.
Proof: routine (`derivative_levels_zero` and `Stencil.central2_applyAt`). -/
theorem derivative_central2_levels_zero (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 0) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.central2 cfg).value = (f (x + h) - f (x - h)) / (2 * h) :=
  (derivative_levels_zero f x h _ cfg hl hs hh).trans (Stencil.central2_applyAt f x h hh)

/-- The truncation error of the central quotient: if `|f'''| ≤ M` on `[x - h, x + h]`, then
`|value - f' x| ≤ h² M / 6`.
Proof: medium (`taylor_mean_remainder_bound`). -/
theorem derivative_central2_error (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x h M : ℝ)
    (cfg : Config ℝ) (hl : cfg.levels = 0) (hs : cfg.step = some h) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 3 f y| ≤ M) :
    |(derivative f x Stencil.central2 cfg).value - deriv f x| ≤ h ^ 2 * M / 6 :=
  Spec.FinDiff.Derivatives.derivative_central2_error f hf x h M cfg hl hs hh hM

/-- One Richardson level with the ratio `2` is `(4 D(h/2) - D(h)) / 3` for the central
quotient `D = Stencil.central2.applyAt f x`: the exponent of the first level is
`central2.order = 2`.
Proof: routine. -/
theorem derivative_central2_richardson (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 1) (hf : cfg.factor = 2) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.central2 cfg).value =
      (4 * Stencil.central2.applyAt f x (h / 2) - Stencil.central2.applyAt f x h) / 3 :=
  Spec.FinDiff.Derivatives.derivative_central2_richardson f x h cfg hl hf hs hh

/-- One Richardson level of the `O(h²)` central quotient is `O(h⁴)` for `C⁵` functions: there
is a constant `C` such that, if `|f⁽⁵⁾| ≤ M` on `[x - h, x + h]`, then
`|value - f' x| ≤ C h⁴ M`.
Proof: medium (the Taylor expansion of `f` to order 5 at `x`, as in
`derivative_central2_error`). -/
theorem derivative_central2_richardson_error :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 5 f) (x h M : ℝ) (cfg : Config ℝ),
      cfg.levels = 1 → cfg.factor = 2 → cfg.step = some h → 0 < h →
      (∀ y, |y - x| ≤ h → |iteratedDeriv 5 f y| ≤ M) →
      |(derivative f x Stencil.central2 cfg).value - deriv f x| ≤ C * h ^ 4 * M :=
  ⟨1 / 288, fun f hf x h M cfg hl hf2 hs hh hM =>
    Spec.FinDiff.Derivatives.derivative_central2_richardson_error f hf x h M cfg hl hf2 hs hh hM⟩

/-- The Richardson exponents follow from the stencil: one level of the one-sided quotient
`D = Stencil.forward1.applyAt f x` is `2 D(h/2) - D(h)` (the exponent `1`, as `forward1` is not
symmetric).
Proof: routine. -/
theorem derivative_forward1_richardson (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hl : cfg.levels = 1) (hf : cfg.factor = 2) (hs : cfg.step = some h) (hh : h ≠ 0) :
    (derivative f x Stencil.forward1 cfg).value =
      2 * Stencil.forward1.applyAt f x (h / 2) - Stencil.forward1.applyAt f x h :=
  Spec.FinDiff.Derivatives.derivative_forward1_richardson f x h cfg hl hf hs hh

/-- The error estimate is the difference of the last two Richardson levels: if the computation
used `r.levels > 0` levels, `error` is the distance of its value from that of the same
computation with one level fewer.
Proof: routine (the table is computed level by level, and a level does not depend on the
levels after it). -/
theorem derivative_error_eq {k : ℕ} (f : ℝ → ℝ) (x : ℝ) (s : Stencil ℝ k) (cfg : Config ℝ)
    (hl : 0 < (derivative f x s cfg).levels) :
    (derivative f x s cfg).error =
      |(derivative f x s cfg).value -
        (derivative f x s { cfg with levels := (derivative f x s cfg).levels - 1 }).value| :=
  Spec.FinDiff.Derivatives.derivative_error_eq f x s cfg hl

/-- The evaluation count of the central quotient: a computation that used all `L = cfg.levels`
levels (`maxLevels`, `L > 0`) evaluated `f` at the `2 (L + 1)` points `x ± h₀ / factor ʲ`,
`j = 0, …, L`. (For `levels = 0` the estimate needs a second quotient, so the count is `4`.)
Proof: routine. -/
theorem derivative_central2_evals (f : ℝ → ℝ) (x : ℝ) (cfg : Config ℝ)
    (hL0 : 0 < cfg.levels) (hL : (derivative f x Stencil.central2 cfg).status = .maxLevels) :
    (derivative f x Stencil.central2 cfg).evals = 2 * (cfg.levels + 1) :=
  Spec.FinDiff.Derivatives.derivative_central2_evals f x cfg hL0 hL

/-! ### Gradient, Jacobian, Hessian -/

/-- The gradient is the stencil applied along each coordinate: for `step = some h`, `h ≠ 0`,
`(gradient f x s step)[i] = s.applyAt (alongCoord f x i) xᵢ h`.
Proof: routine. -/
theorem gradient_eq_applyAt [DecidableEq I] {k : ℕ} (f : ℝ^[I] → ℝ) (x : ℝ^[I])
    (s : Stencil ℝ k) (h : ℝ) (hh : h ≠ 0) (i : I) :
    (gradient f x s (some h))[i] = s.applyAt (alongCoord f x i) x[i] h :=
  Spec.FinDiff.Derivatives.gradient_eq_applyAt f x s h hh i

/-- The central gradient: `(gradient f x Stencil.central2 (some h))[i] =
(f (x + h eᵢ) - f (x - h eᵢ)) / (2 h)`.
Proof: routine (`gradient_eq_applyAt` and `Stencil.central2_applyAt`). -/
theorem gradient_central2 [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0)
    (i : I) :
    (gradient f x Stencil.central2 (some h))[i] =
      (f (x + h • unitVec i) - f (x - h • unitVec i)) / (2 * h) :=
  Spec.FinDiff.Derivatives.gradient_central2 f x h hh i

/-- Each Jacobian column is the stencil applied to `f` along the coordinate, in each component:
`(jacobian f x s (some h))[j, i] = s.applyAt (fun t => (f (x + (t - xᵢ) eᵢ))[j]) xᵢ h`, `h ≠ 0`.
Proof: routine. -/
theorem jacobian_eq_applyAt [DecidableEq I] {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I])
    (s : Stencil ℝ k) (h : ℝ) (hh : h ≠ 0) (j : J) (i : I) :
    (jacobian f x s (some h))[j, i] =
      s.applyAt (fun t => (f (x + (t - x[i]) • unitVec i))[j]) x[i] h :=
  Spec.FinDiff.Derivatives.jacobian_eq_applyAt f x s h hh j i

/-- The Jacobian of a scalar function is its gradient: for `f : ℝ^[I] → ℝ^[Unit]` carrying
the scalar `g` as its only entry, the row of the Jacobian is `gradient g`.
Proof: routine (both read the same quotients). -/
theorem jacobian_eq_gradient {k : ℕ} (g : ℝ^[I] → ℝ) (x : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (i : I) :
    (jacobian (fun y => (Tensor.ofFn fun _ : Unit => g y : ℝ^[Unit])) x s step)[(), i] =
      (gradient g x s step)[i] :=
  Spec.FinDiff.Derivatives.jacobian_eq_gradient g x s step i

/-- The Hessian diagonal is the second difference along the coordinate, for `h ≠ 0`:
`(hessian f x (some h))[i, i] = Stencil.secondCentral2.applyAt (alongCoord f x i) xᵢ h`,
which is `(f (x + h eᵢ) - 2 f x + f (x - h eᵢ)) / h²`.
Proof: routine (`Stencil.secondCentral2_applyAt`). -/
theorem hessian_diag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0) (i : I) :
    (hessian f x (some h))[i, i] = Stencil.secondCentral2.applyAt (alongCoord f x i) x[i] h :=
  Spec.FinDiff.Derivatives.hessian_diag f x h hh i

/-- The Hessian off the diagonal (`i ≠ j`): `(f (x + h eᵢ + h eⱼ) - f (x + h eᵢ - h eⱼ) -
f (x - h eᵢ + h eⱼ) + f (x - h eᵢ - h eⱼ)) / (4 h²)`.
Proof: routine. -/
theorem hessian_offDiag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (h : ℝ) (hh : h ≠ 0)
    (i j : I) (hij : i ≠ j) :
    (hessian f x (some h))[i, j] =
      (f (x + h • unitVec i + h • unitVec j) - f (x + h • unitVec i - h • unitVec j) -
        f (x - h • unitVec i + h • unitVec j) + f (x - h • unitVec i - h • unitVec j)) /
        (4 * h ^ 2) :=
  Spec.FinDiff.Derivatives.hessian_offDiag f x h hh i j hij

/-- The Hessian is symmetric: `[i, j] = [j, i]`.
Proof: routine (the off-diagonal formula is symmetric in `i`, `j`). -/
theorem hessian_symm [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (step : Option ℝ) (i j : I) :
    (hessian f x step)[i, j] = (hessian f x step)[j, i] :=
  Spec.FinDiff.Derivatives.hessian_symm f x step i j

/-! ### The Jacobian-vector product

For `f : X → Y` between vector spaces `X`, `Y` in the level `Lawful` of `SciLeanReborn/Basic.lean`
(`[AddCommGroup _] [Module ℝ _] [Axpy ℝ _] [LawfulAxpy ℝ _]`; `ℝ^[I]`, the products and `ℝ^[I, J]`
are instances; the section `Jvp`), `[RNorm X ℝ]` the library's norm of `X` (`‖·‖` below) and, for
`jvpInPlace`, `[CopyInto _] [LawfulCopyInto _]` (the nested section `CopyInto`). The statements with
a limit (`JvpNormed`) add `[NormedAddCommGroup _] [NormedSpace ℝ _]`, the topology. The laws of
`rnorm` are hypotheses: `hz : ‖0‖ = 0` and definiteness `hdef : ‖v‖ ≤ 0 → v = 0`. -/

section Jvp

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ]
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Axpy ℝ Y] [LawfulAxpy ℝ Y]

/-- The JVP is the stencil sum along the line through `x` in the direction `v`: for a nonzero
direction (`0 < ‖v‖`) and `step = some h`, it is
`(h ^ s.derivative)⁻¹ • ∑ₗ wₗ • tₗ`, where `tₗ = f (x + (oₗ h) • v)`, and for a zero offset
`tₗ` is the given `fx` or else `f x`.
Proof: routine. -/
theorem jvp_eq_sum {k : ℕ} (f : X → Y) (x v : X) (hv : 0 < RNorm.rnorm v) (s : Stencil ℝ k)
    (h : ℝ) (fx : Option Y) :
    jvp f x v s (some h) fx = (h ^ s.derivative)⁻¹ • ∑ l : Fin k, s.weights.get l •
      (if s.offsets[l] = 0 then fx.getD (f x) else
        f (x + (((s.offsets[l] : ℤ) : ℝ) * h) • v)) :=
  Spec.FinDiff.Derivatives.jvp_eq_sum f x v hv s h fx

/-- The JVP is the stencil applied to the line through `x` along `v`: for a nonzero direction,
`step = some h` and no given `f x`, every linear functional `φ` of the value is
`s.applyAt (fun t => φ (f (x + t • v))) 0 h` (the components of `ℝ^[J]` are the coordinate
functionals).
Proof: routine. -/
theorem jvp_eq_applyAt {k : ℕ} (f : X → Y) (x v : X) (hv : 0 < RNorm.rnorm v)
    (s : Stencil ℝ k) (h : ℝ) (φ : Y →ₗ[ℝ] ℝ) :
    φ (jvp f x v s (some h)) = s.applyAt (fun t => φ (f (x + t • v))) 0 h :=
  Spec.FinDiff.Derivatives.jvp_eq_applyAt f x v hv s h φ

/-- The forward JVP is the difference quotient of `f` along `v`, for `h ≠ 0`:
`jvp f x v forward1 (some h) = h⁻¹ • (f (x + h v) - f x)`; it is `0` for `‖v‖ ≤ 0` (`v = 0` by
definiteness), as then both sides are.
Proof: routine (`jvp_eq_applyAt` for every linear functional and `Stencil.forward1_applyAt`). -/
theorem jvp_forward1 (hdef : ∀ v : X, RNorm.rnorm v ≤ 0 → v = 0) (f : X → Y) (x v : X) (h : ℝ)
    (hh : h ≠ 0) :
    jvp f x v Stencil.forward1 (some h) = h⁻¹ • (f (x + h • v) - f x) :=
  Spec.FinDiff.Derivatives.jvp_forward1 hdef f x v h hh

/-- Passing the known value `f x` does not change the result: `fx = some (f x)` gives the value
of `fx = none`, for every step and stencil.
Proof: routine (both read the same sum). -/
theorem jvp_fx {k : ℕ} (f : X → Y) (x v : X) (s : Stencil ℝ k) (step : Option ℝ) :
    jvp f x v s step (some (f x)) = jvp f x v s step :=
  Spec.FinDiff.Derivatives.jvp_fx f x v s step

/-- A zero direction gives `0` for every stencil, step and `fx`, without evaluating `f`.
Proof: routine. -/
theorem jvp_zero (hz : RNorm.rnorm (0 : X) = 0) {k : ℕ} (f : X → Y) (x : X) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option Y) : jvp f x 0 s step fx = 0 :=
  Spec.FinDiff.Derivatives.jvp_zero hz f x s step fx

section CopyInto

variable [CopyInto X] [LawfulCopyInto X] [CopyInto Y] [LawfulCopyInto Y]

/-- The in-place JVP is the pure one: if the in-place `f y b` is `fp y` for every buffer `b`
(it computes `fp y` into `b`), then `jvpInPlace f` with any buffers is `jvp fp`.
Proof: routine (both are the same stencil sum, and a zero offset reads the same `f x`). -/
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
/-- Consistency: for `f` differentiable at `x`, the forward JVP with the explicit step `h`
tends to the derivative `fderiv ℝ f x v` as `h → 0`, `h ≠ 0` (`hdef`: `‖v‖ ≤ 0 → v = 0`).
Proof: routine (`jvp_forward1` and the slope characterization of `HasDerivAt` for the line
`t ↦ f (x + t v)`). -/
theorem jvp_forward1_tendsto (hdef : ∀ v : X, RNorm.rnorm v ≤ 0 → v = 0) (f : X → Y)
    (x v : X) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => jvp f x v Stencil.forward1 (some h)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ f x v)) :=
  Spec.FinDiff.Derivatives.jvp_forward1_tendsto hdef f x v hf

end JvpNormed

end SciLeanReborn.FinDiff.Derivatives
