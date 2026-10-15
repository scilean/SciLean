module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Theory: finite difference stencils

Mathlib-only definitions (no NumLean), the reference for `fornberg` and the stencil truncation
error of `SciLeanReborn.FiniteDifferences.Stencils`. Theorems come with the stencils phase.

* `fornbergWeights`: the weights of the `m`-th derivative on distinct nodes, as the solution of
  the Vandermonde system `∑ⱼ wⱼ (xⱼ - x₀)^q = m! δ_{qm}` (`Matrix.vandermonde`), so that
  uniqueness is the invertibility of the Vandermonde matrix of distinct nodes.
* `taylorRemainder`: the remainder of the Taylor polynomial of order `k` in the form that the
  truncation bounds use.
* `truncationError`: the error of a stencil on a function.
-/

@[expose] public section

namespace SciLeanReborn.Theory.FinDiff

open Finset Matrix

/-- The weights of the finite difference formula for the `m`-th derivative at `x₀` on the nodes
`x`: the solution `w` of the Vandermonde system `∑ⱼ wⱼ (xⱼ - x₀)^q = m!` for `q = m` and `0` for
the other `q < k`, namely `w = (Vᵀ)⁻¹ c` with `V = Matrix.vandermonde (x - x₀)` and
`c q = if q = m then m! else 0`. For distinct nodes `V` is invertible and `w` is unique; `m ≥ k`
gives `c = 0` and `w = 0`. -/
noncomputable def fornbergWeights {k : ℕ} (x : Fin k → ℝ) (x₀ : ℝ) (m : ℕ) : Fin k → ℝ :=
  ((Matrix.vandermonde fun j => x j - x₀)ᵀ)⁻¹ *ᵥ
    fun q => if (q : ℕ) = m then (m.factorial : ℝ) else 0

/-- The Taylor remainder of order `k` of `f` at `x` with increment `t`:
`f (x + t) - ∑_{q < k} f⁽ᵠ⁾ x · t^q / q!`. By Lagrange, it is `f⁽ᵏ⁾ ξ · t^k / k!` for a `ξ`
between `x` and `x + t` (`taylor_mean_remainder_lagrange`). -/
noncomputable def taylorRemainder (f : ℝ → ℝ) (x t : ℝ) (k : ℕ) : ℝ :=
  f (x + t) - ∑ q ∈ range k, iteratedDeriv q f x * t ^ q / (q.factorial : ℝ)

/-- The truncation error at `x` with spacing `h` of the stencil with integer offsets `o` and
unit-spacing weights `w` for the `m`-th derivative:
`(∑ⱼ wⱼ f (x + oⱼ h)) / h^m - f⁽ᵐ⁾ x`. -/
noncomputable def truncationError {k : ℕ} (o : Fin k → ℤ) (w : Fin k → ℝ) (m : ℕ)
    (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (∑ j, w j * f (x + (o j : ℝ) * h)) / h ^ m - iteratedDeriv m f x

end SciLeanReborn.Theory.FinDiff
