module

public import SciLeanReborn.FiniteDifferences.Compact
public import SciLeanReborn.FiniteDifferences.StencilsSpec
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Compact
public import SciLeanReborn.FiniteDifferences.Internal.Spec.CompactSolve
public import SciLeanReborn.FiniteDifferences.Internal.Spec.CompactLele
public import SciLeanReborn.LinearAlgebra.DirectSpec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Finite differences: compact schemes, specification

What the functions of `SciLeanReborn.FiniteDifferences.Compact` compute and what they guarantee.
All statements are at `R := ℝ`. The right side of a scheme is a `Stencil`, so its closed form is
`Stencil.applyAt`, and the truncation error of a scheme is the residual of its equation on a
function: `Compact.residual`.

Every statement is proved (one-line delegations to `Internal/Spec/Compact*.lean`): the closed
forms of the right sides, exactness on polynomials and the Taylor bounds of the interior schemes,
the assembled system and its solution, strict diagonal dominance and solvability, including the
solvability of Lele's closures, which are not diagonally dominant.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

/-- The residual of the interior equation of `c` on the function `f` at `x` with spacing `h`:
the left side minus the right side of
`α f⁽ᵐ⁾(x - h) + f⁽ᵐ⁾(x) + α f⁽ᵐ⁾(x + h) = c.rhs.applyAt f x h`, `m = c.rhs.derivative`. -/
noncomputable def Compact.residual {k : ℕ} (c : Compact ℝ k) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  c.α * iteratedDeriv c.rhs.derivative f (x - h) + iteratedDeriv c.rhs.derivative f x +
      c.α * iteratedDeriv c.rhs.derivative f (x + h) - c.rhs.applyAt f x h

/-- The residual of a closure row `v₀ + α₀ v₁ = cl.rhs.applyAt f x h` on the function `f` at the
end node `x`: `f⁽ᵐ⁾(x) + α₀ f⁽ᵐ⁾(x + h) - cl.rhs.applyAt f x h`, `m = cl.rhs.derivative`. -/
noncomputable def Compact.Closure.residual (cl : Compact.Closure ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    ℝ :=
  iteratedDeriv cl.rhs.derivative f x + cl.α₀ * iteratedDeriv cl.rhs.derivative f (x + h) -
    cl.rhs.applyAt f x h

/-! ### The named schemes -/

/-- The right side of the fourth-order first derivative:
`3/2 (f(x + h) - f(x - h)) / (2 h)`.
Proof: routine (the stencil data evaluated). -/
theorem Compact.first4_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.first4 : Compact ℝ 2).rhs.applyAt f x h = 3 / 2 * (f (x + h) - f (x - h)) / (2 * h) :=
  Spec.FinDiff.Compact.first4_rhs_applyAt f x h hh

/-- The right side of the sixth-order first derivative:
`14/9 (f(x + h) - f(x - h)) / (2 h) + 1/9 (f(x + 2h) - f(x - 2h)) / (4 h)`.
Proof: routine. -/
theorem Compact.first6_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ 4).rhs.applyAt f x h =
      14 / 9 * (f (x + h) - f (x - h)) / (2 * h) +
        1 / 9 * (f (x + 2 * h) - f (x - 2 * h)) / (4 * h) :=
  Spec.FinDiff.Compact.first6_rhs_applyAt f x h hh

/-- The right side of the fourth-order second derivative: `6/5 (f(x + h) - 2 f(x) + f(x - h)) /
h²`.
Proof: routine. -/
theorem Compact.second4_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ 3).rhs.applyAt f x h =
      6 / 5 * (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 :=
  Spec.FinDiff.Compact.second4_rhs_applyAt f x h hh

/-- The right side of the first-derivative closure: `(-5/2 f(x) + 2 f(x + h) + 1/2 f(x + 2h)) / h`.
Proof: routine. -/
theorem Compact.Closure.first3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.first3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (-5 / 2 * f x + 2 * f (x + h) + 1 / 2 * f (x + 2 * h)) / h :=
  Spec.FinDiff.Compact.Closure.first3_rhs_applyAt f x h hh

/-- The right side of the second-derivative closure:
`(13 f(x) - 27 f(x + h) + 15 f(x + 2h) - f(x + 3h)) / h²`.
Proof: routine. -/
theorem Compact.Closure.second3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (13 * f x - 27 * f (x + h) + 15 * f (x + 2 * h) - f (x + 3 * h)) / h ^ 2 :=
  Spec.FinDiff.Compact.Closure.second3_rhs_applyAt f x h hh

/-! ### Exactness and truncation error -/

/-- The fourth-order first derivative is exact on polynomials of degree `≤ 4`: the residual of
the interior equation vanishes.
Proof: routine (a polynomial identity: `ring` on the monomials `1, x, …, x⁴`, in
`Theory.FinDiff.Compact`). -/
theorem Compact.first4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first4 : Compact ℝ 2).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.first4_residual_poly p hp x h hh

/-- The sixth-order first derivative is exact on polynomials of degree `≤ 6`.
Proof: routine. -/
theorem Compact.first6_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 6) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ 4).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.first6_residual_poly p hp x h hh

/-- The fourth-order second derivative is exact on polynomials of degree `≤ 5`.
Proof: routine. -/
theorem Compact.second4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 5) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ 3).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.second4_residual_poly p hp x h hh

/-- The first-derivative closure is exact on polynomials of degree `≤ 3`.
Proof: routine. -/
theorem Compact.Closure.first3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.first3 : Compact.Closure ℝ).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.Closure.first3_residual_poly p hp x h hh

/-- The second-derivative closure is exact on polynomials of degree `≤ 3`.
Proof: routine (a polynomial identity on the monomials `1, x, x², x³`). -/
theorem Compact.Closure.second3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.second3 : Compact.Closure ℝ).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.Closure.second3_residual_poly p hp x h hh

/-- The Taylor bound of the interior scheme: there is `C` with `|residual| ≤ C h⁴ M` for the
fourth-order first derivative, `|f⁽⁵⁾| ≤ M` on `[x - 2h, x + 2h]`, `h > 0`.
Proof: medium (Taylor expansion with the Lagrange remainder at `x`, as in
`Stencil.uniform_applyAt_error`; the left side involves `f'` at three points). -/
theorem Compact.first4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 6 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 5 f y| ≤ M) →
      |(Compact.first4 : Compact ℝ 2).residual f x h| ≤ C * h ^ 4 * M :=
  Spec.FinDiff.Compact.first4_residual_bound

/-- The sixth-order first derivative: `|residual| ≤ C h⁶ M` with `|f⁽⁷⁾| ≤ M` on
`[x - 2h, x + 2h]`.
Proof: medium. -/
theorem Compact.first6_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 8 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 7 f y| ≤ M) →
      |(Compact.first6 : Compact ℝ 4).residual f x h| ≤ C * h ^ 6 * M :=
  Spec.FinDiff.Compact.first6_residual_bound

/-- The fourth-order second derivative: `|residual| ≤ C h⁴ M` with `|f⁽⁶⁾| ≤ M` on
`[x - 2h, x + 2h]`.
Proof: medium. -/
theorem Compact.second4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 7 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 6 f y| ≤ M) →
      |(Compact.second4 : Compact ℝ 3).residual f x h| ≤ C * h ^ 4 * M :=
  Spec.FinDiff.Compact.second4_residual_bound

/-! ### The system -/

/-- A result `some v` of `applyPeriodic` solves the equations of the scheme, for the periodic
extension `w` of the data (`w (i + n) = w i`): `α v_{i-1} + vᵢ + α v_{i+1} =
(∑ⱼ rhs.weights[j] · w (i + rhs.offsets[j])) / h ^ m`, `m = rhs.derivative`.
Proof: routine (`LinearAlgebra.solveCyclicTridiagonal_spec_real`). -/
theorem Compact.applyPeriodic_spec {k n : ℕ} [NeZero n] (c : Compact ℝ k) (h : ℝ)
    (u v : ℝ^[n]) (w : ℤ → ℝ) (hw : ∀ i : ℤ, w (i + n) = w i)
    (hu : ∀ i : Fin n, u[i] = w i) (hv : c.applyPeriodic h u = some v) (i : Fin n) :
    c.α * v[(finRotate n).symm i] + v[i] + c.α * v[finRotate n i] =
      (∑ j : Fin k, c.rhs.weights[j] * w ((i : ℤ) + c.rhs.offsets[j])) / h ^ c.rhs.derivative :=
  Spec.FinDiff.Compact.applyPeriodic_spec c h u v w hw hu hv i

/-- A result `some v` of `applyClosed` satisfies the interior equation in the rows
`2, …, n - 3` (for a stencil that reaches two nodes), for the data `w` extending `u`.
Proof: routine (`LinearAlgebra.solveTridiagonal_spec_real`). -/
theorem Compact.applyClosed_interior {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u v : ℝ^[n])
    (w : ℤ → ℝ) (hu : ∀ i : Fin n, u[i] = w i) (hv : c.applyClosed h u = some v)
    (hoff : ∀ j : Fin k, |c.rhs.offsets[j]| ≤ 2) (i : Fin n) (hi : 2 ≤ (i : ℕ))
    (hi' : (i : ℕ) + 3 ≤ n) :
    c.α * v[(⟨(i : ℕ) - 1, by omega⟩ : Fin n)] + v[i] +
        c.α * v[(⟨(i : ℕ) + 1, by omega⟩ : Fin n)] =
      (∑ j : Fin k, c.rhs.weights[j] * w ((i : ℤ) + c.rhs.offsets[j])) / h ^ c.rhs.derivative :=
  Spec.FinDiff.Compact.applyClosed_interior c h u v w hu hv hoff i hi hi'

/-- A result `some v` of `applyClosed` satisfies the closure rows at both ends, for the data `w`
extending `u`: `v₀ + α₀ v₁ = (∑ⱼ wⱼ w (oⱼ)) / h ^ m` and the mirror image
`v_{n-1} + α₀ v_{n-2} = (-1) ^ m (∑ⱼ wⱼ w (n - 1 - oⱼ)) / h ^ m` with `m = cl.rhs.derivative`.
The hypothesis `hoff` says that the closure reads the nodes `0 … 3` (the docstring of
`Compact.Closure.rhs`); without it the statement is false.
Proof: routine (`LinearAlgebra.solveTridiagonal_spec_real`). -/
theorem Compact.applyClosed_closure {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (h : ℝ) (u v : ℝ^[n]) (w : ℤ → ℝ) (hu : ∀ i : Fin n, u[i] = w i)
    (hv : c.applyClosed h u = some v) (hn : 4 ≤ n)
    (hoff : ∀ j : Fin 4, 0 ≤ cl.rhs.offsets[j] ∧ cl.rhs.offsets[j] ≤ 3) :
    v[(⟨0, by omega⟩ : Fin n)] + cl.α₀ * v[(⟨1, by omega⟩ : Fin n)] =
        (∑ j : Fin 4, cl.rhs.weights[j] * w (cl.rhs.offsets[j])) / h ^ cl.rhs.derivative ∧
      v[(⟨n - 1, by omega⟩ : Fin n)] + cl.α₀ * v[(⟨n - 2, by omega⟩ : Fin n)] =
        (-1) ^ cl.rhs.derivative *
          (∑ j : Fin 4, cl.rhs.weights[j] * w ((n : ℤ) - 1 - cl.rhs.offsets[j])) /
            h ^ cl.rhs.derivative :=
  Spec.FinDiff.Compact.applyClosed_closure c cl hc h u v w hu hv hn hoff

/-- For `|α| < 1/2` the periodic system is strictly diagonally dominant, so `applyPeriodic`
returns `some` (`LinearAlgebra.solveCyclicTridiagonal_isSome_of_dominant`).
Proof: routine (`diag = 1`, `lower = upper = α`). -/
theorem Compact.applyPeriodic_isSome {k n : ℕ} (c : Compact ℝ k) (hα : |c.α| < 1 / 2) (h : ℝ)
    (u : ℝ^[n]) : (c.applyPeriodic h u).isSome :=
  Spec.FinDiff.Compact.applyPeriodic_isSome c hα h u

/-- With a closure `|α₀| < 1` and `|α| < 1/2` (and the coupling of the narrowest scheme of rows
`1` and `n - 2`, which is below `1/2`), the non-periodic system is strictly diagonally dominant,
so `applyClosed` returns `some` for `n ≥ 4` (`LinearAlgebra.solveTridiagonal_isSome_of_dominant`).
Proof: routine. -/
theorem Compact.applyClosed_isSome {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (hα : |c.α| < 1 / 2) (hα₀ : |cl.α₀| < 1) (hn : 4 ≤ n) (h : ℝ)
    (u : ℝ^[n]) : (c.applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_isSome c cl hc hα hα₀ hn h u

/-- Lele's closure `α₀ = 2` of `first4` is not diagonally dominant, but the Thomas sweep of the
system of `first4` (`α = 1/4`) with this closure has no zero pivot, so `applyClosed` returns `some`
for `n ≥ 4`.
Proof: medium (a pivot invariant of the Thomas sweep; Lele's closures α₀ = 2 and α₀ = 11 are not diagonally dominant) -/
theorem Compact.applyClosed_first4_isSome {n : ℕ} (hn : 4 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.first4 : Compact ℝ 2).applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_first4_isSome hn h u

/-- Lele's closure of `first6` (`α = 1/3`, `α₀ = 2`) is not diagonally dominant, but the Thomas
sweep has no zero pivot, so `applyClosed` returns `some` for `n ≥ 4`.
Proof: medium (a pivot invariant of the Thomas sweep; Lele's closures α₀ = 2 and α₀ = 11 are not diagonally dominant) -/
theorem Compact.applyClosed_first6_isSome {n : ℕ} (hn : 4 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.first6 : Compact ℝ 4).applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_first6_isSome hn h u

/-- Lele's closure of `second4` (`α = 1/10`, `α₀ = 11`) is not diagonally dominant, and for
`n = 4` the system is singular (see `Compact.second4`); for `n ≥ 5` the Thomas sweep has no zero
pivot, so `applyClosed` returns `some`.
Proof: medium (a pivot invariant of the Thomas sweep; Lele's closures α₀ = 2 and α₀ = 11 are not diagonally dominant) -/
theorem Compact.applyClosed_second4_isSome {n : ℕ} (hn : 5 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.second4 : Compact ℝ 3).applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_second4_isSome hn h u

end SciLeanReborn.FinDiff
