/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Compact
public import SciLean.FiniteDifferences.StencilsSpec
public import SciLean.FiniteDifferences.Internal.Spec.Compact
public import SciLean.FiniteDifferences.Internal.Spec.CompactSolve
public import SciLean.FiniteDifferences.Internal.Spec.CompactLele
public import SciLean.LinearAlgebra.DirectSpec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Finite differences: compact schemes, guarantees

What the functions of `SciLean.FiniteDifferences.Compact` are proved to do.

* **The right sides:** a closed form for each scheme, such as `Compact.first4_rhs_applyAt`.
* **Accuracy:** `Compact.first4_residual_poly` and `Compact.first4_residual_bound`, and likewise
  for the other schemes and closures. The error of a scheme is measured by `Compact.residual`, how
  far the exact derivative is from satisfying its equation.
* **The solution:** `Compact.applyPeriodic_spec`, `Compact.applyClosed_interior`,
  `Compact.applyClosed_closure`.
* **When the solve succeeds:** `Compact.applyPeriodic_isSome`, `Compact.applyClosed_isSome`,
  `Compact.applyClosed_first4_isSome`, `Compact.applyClosed_first6_isSome`,
  `Compact.applyClosed_second4_isSome`.

All statements are at `R := ℝ`. They bound the error of each equation, not the error of the solution
of the whole system.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

/-- How far the exact derivative is from satisfying the equation of the scheme `c` at `x`: the left
side minus the right side, with the exact $m$-th derivative of the function as the unknown. -/
noncomputable def Compact.residual {k : ℕ} (c : Compact ℝ k) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  c.α * iteratedDeriv c.rhs.derivative f (x - h) + iteratedDeriv c.rhs.derivative f x +
      c.α * iteratedDeriv c.rhs.derivative f (x + h) - c.rhs.applyAt f x h

/-- How far the exact derivative is from satisfying the closure row at the end node `x`: the left
side minus the right side. -/
noncomputable def Compact.Closure.residual (cl : Compact.Closure ℝ) (f : ℝ → ℝ) (x h : ℝ) :
    ℝ :=
  iteratedDeriv cl.rhs.derivative f x + cl.α₀ * iteratedDeriv cl.rhs.derivative f (x + h) -
    cl.rhs.applyAt f x h

/-! ### The named schemes -/

/-- The right side of `SciLean.FinDiff.Compact.first4` in closed form. -/
theorem Compact.first4_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.first4 : Compact ℝ 2).rhs.applyAt f x h = 3 / 2 * (f (x + h) - f (x - h)) / (2 * h) :=
  Spec.FinDiff.Compact.first4_rhs_applyAt f x h hh

/-- The right side of `SciLean.FinDiff.Compact.first6` in closed form. -/
theorem Compact.first6_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ 4).rhs.applyAt f x h =
      14 / 9 * (f (x + h) - f (x - h)) / (2 * h) +
        1 / 9 * (f (x + 2 * h) - f (x - 2 * h)) / (4 * h) :=
  Spec.FinDiff.Compact.first6_rhs_applyAt f x h hh

/-- The right side of `SciLean.FinDiff.Compact.second4` in closed form. -/
theorem Compact.second4_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ 3).rhs.applyAt f x h =
      6 / 5 * (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 :=
  Spec.FinDiff.Compact.second4_rhs_applyAt f x h hh

/-- The right side of `SciLean.FinDiff.Compact.Closure.first3` in closed form. -/
theorem Compact.Closure.first3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.first3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (-5 / 2 * f x + 2 * f (x + h) + 1 / 2 * f (x + 2 * h)) / h :=
  Spec.FinDiff.Compact.Closure.first3_rhs_applyAt f x h hh

/-- The right side of `SciLean.FinDiff.Compact.Closure.second3` in closed form. -/
theorem Compact.Closure.second3_rhs_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.second3 : Compact.Closure ℝ).rhs.applyAt f x h =
      (13 * f x - 27 * f (x + h) + 15 * f (x + 2 * h) - f (x + 3 * h)) / h ^ 2 :=
  Spec.FinDiff.Compact.Closure.second3_rhs_applyAt f x h hh

/-! ### Exactness and truncation error -/

/-- The equation of `SciLean.FinDiff.Compact.first4` holds exactly on polynomials of degree at most
`4`. -/
-- Proof: a polynomial identity, by `ring` on the monomials `1, x, …, x⁴`.
theorem Compact.first4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first4 : Compact ℝ 2).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.first4_residual_poly p hp x h hh

/-- The equation of `SciLean.FinDiff.Compact.first6` holds exactly on polynomials of degree at most
`6`. -/
theorem Compact.first6_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 6) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ 4).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.first6_residual_poly p hp x h hh

/-- The equation of `SciLean.FinDiff.Compact.second4` holds exactly on polynomials of degree at most
`5`. -/
theorem Compact.second4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 5) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ 3).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.second4_residual_poly p hp x h hh

/-- The closure `SciLean.FinDiff.Compact.Closure.first3` holds exactly on polynomials of degree at
most `3`. -/
theorem Compact.Closure.first3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.first3 : Compact.Closure ℝ).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.Closure.first3_residual_poly p hp x h hh

/-- The closure `SciLean.FinDiff.Compact.Closure.second3` holds exactly on polynomials of degree at
most `3`. -/
-- Proof: a polynomial identity on the monomials `1, x, x², x³`.
theorem Compact.Closure.second3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.second3 : Compact.Closure ℝ).residual (fun y => p.eval y) x h = 0 :=
  Spec.FinDiff.Compact.Closure.second3_residual_poly p hp x h hh

/-- `SciLean.FinDiff.Compact.first4` is fourth order: there is a universal constant `C` with
$|\mathrm{residual}| ≤ C h^4 M$, where `M` bounds the fifth derivative on $[x - 2h, x + 2h]$. -/
-- Proof: Taylor expansion with the Lagrange remainder at `x`, as in
-- `Stencil.uniform_applyAt_error`; the left side involves `f'` at three points.
theorem Compact.first4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 6 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 5 f y| ≤ M) →
      |(Compact.first4 : Compact ℝ 2).residual f x h| ≤ C * h ^ 4 * M :=
  Spec.FinDiff.Compact.first4_residual_bound

/-- `SciLean.FinDiff.Compact.first6` is sixth order: $|\mathrm{residual}| ≤ C h^6 M$, where `M`
bounds the seventh derivative on $[x - 2h, x + 2h]$. -/
theorem Compact.first6_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 8 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 7 f y| ≤ M) →
      |(Compact.first6 : Compact ℝ 4).residual f x h| ≤ C * h ^ 6 * M :=
  Spec.FinDiff.Compact.first6_residual_bound

/-- `SciLean.FinDiff.Compact.second4` is fourth order: $|\mathrm{residual}| ≤ C h^4 M$, where `M`
bounds the sixth derivative on $[x - 2h, x + 2h]$. -/
theorem Compact.second4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 7 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 6 f y| ≤ M) →
      |(Compact.second4 : Compact ℝ 3).residual f x h| ≤ C * h ^ 4 * M :=
  Spec.FinDiff.Compact.second4_residual_bound

/-! ### The system -/

/-- A result `some v` of `SciLean.FinDiff.Compact.applyPeriodic` solves the equations of the scheme
exactly, on the periodic extension of the data. -/
theorem Compact.applyPeriodic_spec {k n : ℕ} [NeZero n] (c : Compact ℝ k) (h : ℝ)
    (u v : ℝ^[n]) (w : ℤ → ℝ) (hw : ∀ i : ℤ, w (i + n) = w i)
    (hu : ∀ i : Fin n, u[i] = w i) (hv : c.applyPeriodic h u = some v) (i : Fin n) :
    c.α * v[(finRotate n).symm i] + v[i] + c.α * v[finRotate n i] =
      (∑ j : Fin k, c.rhs.weights[j] * w ((i : ℤ) + c.rhs.offsets[j])) / h ^ c.rhs.derivative :=
  Spec.FinDiff.Compact.applyPeriodic_spec c h u v w hw hu hv i

/-- A result `some v` of `SciLean.FinDiff.Compact.applyClosed` satisfies the equation of the scheme
in the rows `2, …, n - 3`, for a stencil that reaches at most two nodes. -/
theorem Compact.applyClosed_interior {k n : ℕ} (c : Compact ℝ k) (h : ℝ) (u v : ℝ^[n])
    (w : ℤ → ℝ) (hu : ∀ i : Fin n, u[i] = w i) (hv : c.applyClosed h u = some v)
    (hoff : ∀ j : Fin k, |c.rhs.offsets[j]| ≤ 2) (i : Fin n) (hi : 2 ≤ (i : ℕ))
    (hi' : (i : ℕ) + 3 ≤ n) :
    c.α * v[(⟨(i : ℕ) - 1, by omega⟩ : Fin n)] + v[i] +
        c.α * v[(⟨(i : ℕ) + 1, by omega⟩ : Fin n)] =
      (∑ j : Fin k, c.rhs.weights[j] * w ((i : ℤ) + c.rhs.offsets[j])) / h ^ c.rhs.derivative :=
  Spec.FinDiff.Compact.applyClosed_interior c h u v w hu hv hoff i hi hi'

/-- A result `some v` of `SciLean.FinDiff.Compact.applyClosed` satisfies the closure at the first
row and its mirror image at the last, with the sign $(-1)^m$. The closure must read only the nodes
`0, …, 3`: the statement is false otherwise. -/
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

/-- For $|α| < 1/2$, `SciLean.FinDiff.Compact.applyPeriodic` returns `some`: the system is strictly
diagonally dominant. -/
theorem Compact.applyPeriodic_isSome {k n : ℕ} (c : Compact ℝ k) (hα : |c.α| < 1 / 2) (h : ℝ)
    (u : ℝ^[n]) : (c.applyPeriodic h u).isSome :=
  Spec.FinDiff.Compact.applyPeriodic_isSome c hα h u

/-- For $|α| < 1/2$, a closure with $|α_0| < 1$ and `n ≥ 4`, `SciLean.FinDiff.Compact.applyClosed`
returns `some`: the system is strictly diagonally dominant. -/
theorem Compact.applyClosed_isSome {k n : ℕ} (c : Compact ℝ k) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (hα : |c.α| < 1 / 2) (hα₀ : |cl.α₀| < 1) (hn : 4 ≤ n) (h : ℝ)
    (u : ℝ^[n]) : (c.applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_isSome c cl hc hα hα₀ hn h u

/-- `SciLean.FinDiff.Compact.applyClosed` of `SciLean.FinDiff.Compact.first4` returns `some` for
`n ≥ 4`, although its closure is not diagonally dominant. -/
-- Proof: a pivot invariant of the Thomas sweep.
theorem Compact.applyClosed_first4_isSome {n : ℕ} (hn : 4 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.first4 : Compact ℝ 2).applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_first4_isSome hn h u

/-- `SciLean.FinDiff.Compact.applyClosed` of `SciLean.FinDiff.Compact.first6` returns `some` for
`n ≥ 4`, although its closure is not diagonally dominant. -/
-- Proof: a pivot invariant of the Thomas sweep.
theorem Compact.applyClosed_first6_isSome {n : ℕ} (hn : 4 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.first6 : Compact ℝ 4).applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_first6_isSome hn h u

/-- `SciLean.FinDiff.Compact.applyClosed` of `SciLean.FinDiff.Compact.second4` returns `some` for
`n ≥ 5`, although its closure is not diagonally dominant. On `n = 4` the system is singular. -/
-- Proof: a pivot invariant of the Thomas sweep.
theorem Compact.applyClosed_second4_isSome {n : ℕ} (hn : 5 ≤ n) (h : ℝ) (u : ℝ^[n]) :
    ((Compact.second4 : Compact ℝ 3).applyClosed h u).isSome :=
  Spec.FinDiff.Compact.applyClosed_second4_isSome hn h u

end SciLean.FinDiff
