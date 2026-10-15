module

public import SciLeanReborn.FiniteDifferences.Derivatives
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Finite differences: numerical differentiation, specification

What the functions of `SciLeanReborn.FiniteDifferences.Derivatives` compute and what they
guarantee. All statements are at `R := ℝ`, with the step given explicitly (`cfg.step = h ≠ 0`):
the automatic step is `Float` behaviour (it uses `machinePrec`, which is `0` at `ℝ`) and is
documented and tested, not a theorem's subject. At `ℝ` the status `stepTooSmall` does not occur
for `h ≠ 0`.

The statements are the contract of the skeleton: their proofs are `sorry` until the phase that
fills the topic in.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff.Derivatives

open NumLean

variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The coordinate vector `eᵢ`: `1` at `i`, `0` elsewhere. -/
def unitVec [DecidableEq I] (i : I) : ℝ^[I] :=
  Tensor.ofFn fun j : I => if j = i then (1 : ℝ) else 0

/-! ### The scalar derivative -/

/-- With no extrapolation (`levels = 0`) and an explicit step `h`, the central `derivative` is
the difference quotient: `value = (f (x + h) - f (x - h)) / (2 h)`.
Proof: routine. -/
theorem derivative_central_levels_zero (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hk : cfg.kind = .central) (hl : cfg.levels = 0) (hs : cfg.step = h) (hh : h ≠ 0) :
    (derivative f x cfg).value = (f (x + h) - f (x - h)) / (2 * h) :=
  sorry

/-- The one-sided quotients: `(f (x + h) - f x) / h` (`forward`) and `(f x - f (x - h)) / h`
(`backward`).
Proof: routine. -/
theorem derivative_forward_levels_zero (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hk : cfg.kind = .forward) (hl : cfg.levels = 0) (hs : cfg.step = h) (hh : h ≠ 0) :
    (derivative f x cfg).value = (f (x + h) - f x) / h :=
  sorry

/-- The backward quotient `(f x - f (x - h)) / h` without extrapolation.
Proof: routine. -/
theorem derivative_backward_levels_zero (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hk : cfg.kind = .backward) (hl : cfg.levels = 0) (hs : cfg.step = h) (hh : h ≠ 0) :
    (derivative f x cfg).value = (f x - f (x - h)) / h :=
  sorry

/-- The truncation error of the central quotient: if `|f'''| ≤ M` on `[x - h, x + h]`, then
`|value - f' x| ≤ h² M / 6`.
Proof: medium (`taylor_mean_remainder_bound`). -/
theorem derivative_central_error (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x h M : ℝ) (cfg : Config ℝ)
    (hk : cfg.kind = .central) (hl : cfg.levels = 0) (hs : cfg.step = h) (hh : 0 < h)
    (hM : ∀ y, |y - x| ≤ h → |iteratedDeriv 3 f y| ≤ M) :
    |(derivative f x cfg).value - deriv f x| ≤ h ^ 2 * M / 6 :=
  sorry

/-- One Richardson level with the ratio `2` is `(4 D(h/2) - D(h)) / 3` for the central
quotient `D`.
Proof: routine. -/
theorem derivative_central_richardson (f : ℝ → ℝ) (x h : ℝ) (cfg : Config ℝ)
    (hk : cfg.kind = .central) (hl : cfg.levels = 1) (hf : cfg.factor = 2) (hs : cfg.step = h)
    (hh : h ≠ 0) :
    (derivative f x cfg).value =
      (4 * ((f (x + h / 2) - f (x - h / 2)) / h) - (f (x + h) - f (x - h)) / (2 * h)) / 3 :=
  sorry

/-- One Richardson level of the `O(h²)` central quotient is `O(h⁴)` for `C⁵` functions: there
is a constant `C` such that, if `|f⁽⁵⁾| ≤ M` on `[x - h, x + h]`, then
`|value - f' x| ≤ C h⁴ M`.
Proof: medium (the Taylor expansion of `f` to order 5 at `x`, as in `derivative_central_error`). -/
theorem derivative_central_richardson_error :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 5 f) (x h M : ℝ) (cfg : Config ℝ),
      cfg.kind = .central → cfg.levels = 1 → cfg.factor = 2 → cfg.step = h → 0 < h →
      (∀ y, |y - x| ≤ h → |iteratedDeriv 5 f y| ≤ M) →
      |(derivative f x cfg).value - deriv f x| ≤ C * h ^ 4 * M :=
  sorry

/-- The error estimate is the difference of the last two Richardson levels: if the computation
used `r.levels > 0` levels, `error` is the distance of its value from that of the same
computation with one level fewer.
Proof: routine (the table is computed level by level, and a level does not depend on the
levels after it). -/
theorem derivative_error_eq (f : ℝ → ℝ) (x : ℝ) (cfg : Config ℝ)
    (hl : 0 < (derivative f x cfg).levels) :
    (derivative f x cfg).error =
      |(derivative f x cfg).value -
        (derivative f x { cfg with levels := (derivative f x cfg).levels - 1 }).value| :=
  sorry

/-- The evaluation count of the central quotient: a computation that used all `L = cfg.levels`
levels (`maxLevels`, `L > 0`) evaluated `f` at the `2 (L + 1)` points `x ± h₀ / factor ʲ`,
`j = 0, …, L`. (For `levels = 0` the estimate needs a second quotient, so the count is `4`.)
Proof: routine. -/
theorem derivative_evals_central (f : ℝ → ℝ) (x : ℝ) (cfg : Config ℝ) (hk : cfg.kind = .central)
    (hL0 : 0 < cfg.levels) (hL : (derivative f x cfg).status = .maxLevels) :
    (derivative f x cfg).evals = 2 * (cfg.levels + 1) :=
  sorry

/-! ### Gradient, Jacobian, Hessian -/

/-- The central gradient is the quotient along each coordinate: for `cfg.kind = .central` and
`cfg.step = h ≠ 0`, `(gradient f x cfg)[i] = (f (x + h eᵢ) - f (x - h eᵢ)) / (2 h)`.
Proof: routine. -/
theorem gradient_central [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (cfg : Config ℝ)
    (hk : cfg.kind = .central) (h : ℝ) (hs : cfg.step = h) (hh : h ≠ 0) (i : I) :
    (gradient f x cfg)[i] = (f (x + h • unitVec i) - f (x - h • unitVec i)) / (2 * h) :=
  sorry

/-- The forward gradient: `(gradient f x cfg)[i] = (f (x + h eᵢ) - f x) / h`.
Proof: routine. -/
theorem gradient_forward [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (cfg : Config ℝ)
    (hk : cfg.kind = .forward) (h : ℝ) (hs : cfg.step = h) (hh : h ≠ 0) (i : I) :
    (gradient f x cfg)[i] = (f (x + h • unitVec i) - f x) / h :=
  sorry

/-- Each Jacobian column is the quotient of `f` along the coordinate: for
`cfg.kind = .central` and `cfg.step = h ≠ 0`,
`(jacobian f x cfg)[j, i] = (f (x + h eᵢ) - f (x - h eᵢ))[j] / (2 h)`.
Proof: routine. -/
theorem jacobian_central [DecidableEq I] (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I]) (cfg : Config ℝ)
    (hk : cfg.kind = .central) (h : ℝ) (hs : cfg.step = h) (hh : h ≠ 0) (j : J) (i : I) :
    (jacobian f x cfg)[j, i] = (f (x + h • unitVec i) - f (x - h • unitVec i))[j] / (2 * h) :=
  sorry

/-- The Jacobian of a scalar function is its gradient: for `f : ℝ^[I] → ℝ^[Unit]` carrying
the scalar `g` as its only entry, the row of the Jacobian is `gradient g`.
Proof: routine (both read the same quotients). -/
theorem jacobian_eq_gradient (g : ℝ^[I] → ℝ) (x : ℝ^[I]) (cfg : Config ℝ) (i : I) :
    (jacobian (fun y => (Tensor.ofFn fun _ : Unit => g y : ℝ^[Unit])) x cfg)[(), i] =
      (gradient g x cfg)[i] :=
  sorry

/-- The Hessian diagonal: `(hessian f x cfg)[i, i] = (f (x + h eᵢ) - 2 f x + f (x - h eᵢ)) /
h²` for `cfg.step = h ≠ 0`.
Proof: routine. -/
theorem hessian_diag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (cfg : Config ℝ) (h : ℝ)
    (hs : cfg.step = h) (hh : h ≠ 0) (i : I) :
    (hessian f x cfg)[i, i] =
      (f (x + h • unitVec i) - 2 * f x + f (x - h • unitVec i)) / h ^ 2 :=
  sorry

/-- The Hessian off the diagonal (`i ≠ j`): `(f (x + h eᵢ + h eⱼ) - f (x + h eᵢ - h eⱼ) -
f (x - h eᵢ + h eⱼ) + f (x - h eᵢ - h eⱼ)) / (4 h²)`.
Proof: routine. -/
theorem hessian_offDiag [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (cfg : Config ℝ) (h : ℝ)
    (hs : cfg.step = h) (hh : h ≠ 0) (i j : I) (hij : i ≠ j) :
    (hessian f x cfg)[i, j] =
      (f (x + h • unitVec i + h • unitVec j) - f (x + h • unitVec i - h • unitVec j) -
        f (x - h • unitVec i + h • unitVec j) + f (x - h • unitVec i - h • unitVec j)) /
        (4 * h ^ 2) :=
  sorry

/-- The Hessian is symmetric: `[i, j] = [j, i]`.
Proof: routine (the off-diagonal formula is symmetric in `i`, `j`). -/
theorem hessian_symm [DecidableEq I] (f : ℝ^[I] → ℝ) (x : ℝ^[I]) (cfg : Config ℝ) (i j : I) :
    (hessian f x cfg)[i, j] = (hessian f x cfg)[j, i] :=
  sorry

end SciLeanReborn.FinDiff.Derivatives
