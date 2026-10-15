module

public import SciLeanReborn.FiniteDifferences.Compact
public import SciLeanReborn.LinearAlgebra.DirectSpec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Finite differences: compact schemes, specification

What the functions of `SciLeanReborn.FiniteDifferences.Compact` compute and what they guarantee.
All statements are at `R := ℝ`. The truncation error of a scheme is the residual of its
equation on a function: `Compact.residual`.

The statements are the contract of the skeleton: their proofs are `sorry` until the phase that
fills the topic in.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

/-- The residual of the interior equation of `c` on the function `f` at `x` with spacing `h`:
the left side minus the right side of
`α f⁽ᵐ⁾(x - h) + f⁽ᵐ⁾(x) + α f⁽ᵐ⁾(x + h) = a (f(x + h) - f(x - h)) / (2 h) + b (f(x + 2h) -
f(x - 2h)) / (4 h)` for `m = c.derivative = 1`, and of the second-difference form
`a (f(x + h) - 2 f(x) + f(x - h)) / h² + b (f(x + 2h) - 2 f(x) + f(x - 2h)) / (4 h²)` for
`m = 2`. -/
noncomputable def Compact.residual (c : Compact ℝ) (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  c.α * iteratedDeriv c.derivative f (x - h) + iteratedDeriv c.derivative f x +
      c.α * iteratedDeriv c.derivative f (x + h) -
    if c.derivative = 1 then
      c.a * (f (x + h) - f (x - h)) / (2 * h) + c.b * (f (x + 2 * h) - f (x - 2 * h)) / (4 * h)
    else
      c.a * (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 +
        c.b * (f (x + 2 * h) - 2 * f x + f (x - 2 * h)) / (4 * h ^ 2)

/-- The residual of a closure row `v₀ + α₀ v₁ = (∑ wⱼ uⱼ) / h ^ m` on the function `f` at the
end node `x`: `f⁽ᵐ⁾(x) + α₀ f⁽ᵐ⁾(x + h) - (∑ⱼ wⱼ f(x + j h)) / h ^ m`. -/
noncomputable def Compact.Closure.residual (cl : Compact.Closure ℝ) (m : ℕ) (f : ℝ → ℝ)
    (x h : ℝ) : ℝ :=
  iteratedDeriv m f x + cl.α₀ * iteratedDeriv m f (x + h) -
    (∑ j : Fin 4, cl.w[j] * f (x + ((j : ℕ) : ℝ) * h)) / h ^ m

/-! ### Exactness and truncation error -/

/-- The fourth-order first derivative is exact on polynomials of degree `≤ 4`: the residual of
the interior equation vanishes.
Proof: routine (a polynomial identity: `ring` on the monomials `1, x, …, x⁴`). -/
theorem Compact.first4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first4 : Compact ℝ).residual (fun y => p.eval y) x h = 0 :=
  sorry

/-- The sixth-order first derivative is exact on polynomials of degree `≤ 6`.
Proof: routine. -/
theorem Compact.first6_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 6) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.first6 : Compact ℝ).residual (fun y => p.eval y) x h = 0 :=
  sorry

/-- The fourth-order second derivative is exact on polynomials of degree `≤ 5`.
Proof: routine. -/
theorem Compact.second4_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 5) (x h : ℝ)
    (hh : h ≠ 0) :
    (Compact.second4 : Compact ℝ).residual (fun y => p.eval y) x h = 0 :=
  sorry

/-- The closures are exact on polynomials of degree `≤ 3`.
Proof: routine. -/
theorem Compact.Closure.first3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.first3 : Compact.Closure ℝ).residual 1 (fun y => p.eval y) x h = 0 :=
  sorry

/-- The second-derivative closure is exact on polynomials of degree `≤ 3`.
Proof: routine (a polynomial identity on the monomials `1, x, x², x³`). -/
theorem Compact.Closure.second3_residual_poly (p : Polynomial ℝ) (hp : p.natDegree ≤ 3)
    (x h : ℝ) (hh : h ≠ 0) :
    (Compact.Closure.second3 : Compact.Closure ℝ).residual 2 (fun y => p.eval y) x h = 0 :=
  sorry

/-- The Taylor bound of the interior scheme: there is `C` with `|residual| ≤ C h⁴ M` for the
fourth-order first derivative, `|f⁽⁵⁾| ≤ M` on `[x - 2h, x + 2h]`, `h > 0`.
Proof: medium (Taylor expansion with the Lagrange remainder at `x`, as in
`Stencil.uniform_applyAt_error`; the left side involves `f'` at three points). -/
theorem Compact.first4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 6 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 5 f y| ≤ M) →
      |(Compact.first4 : Compact ℝ).residual f x h| ≤ C * h ^ 4 * M :=
  sorry

/-- The sixth-order first derivative: `|residual| ≤ C h⁶ M` with `|f⁽⁷⁾| ≤ M` on
`[x - 2h, x + 2h]`.
Proof: medium. -/
theorem Compact.first6_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 8 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 7 f y| ≤ M) →
      |(Compact.first6 : Compact ℝ).residual f x h| ≤ C * h ^ 6 * M :=
  sorry

/-- The fourth-order second derivative: `|residual| ≤ C h⁴ M` with `|f⁽⁶⁾| ≤ M` on
`[x - 2h, x + 2h]`.
Proof: medium. -/
theorem Compact.second4_residual_bound :
    ∃ C : ℝ, ∀ (f : ℝ → ℝ) (_ : ContDiff ℝ 7 f) (x h M : ℝ), 0 < h →
      (∀ y, |y - x| ≤ 2 * h → |iteratedDeriv 6 f y| ≤ M) →
      |(Compact.second4 : Compact ℝ).residual f x h| ≤ C * h ^ 4 * M :=
  sorry

/-! ### The system -/

/-- The band data of the left side: `diag = 1` in every row.
Proof: routine. -/
theorem Compact.bands_diag {n : ℕ} (c : Compact ℝ) (bc : Boundary ℝ) (i : Fin n) :
    (c.bands bc n).2.1[i] = 1 :=
  sorry

/-- Periodic band data: `lower = upper = α` in every row (cyclic format).
Proof: routine. -/
theorem Compact.bands_periodic {n : ℕ} (c : Compact ℝ) (i : Fin n) :
    (c.bands .periodic n).1[i] = c.α ∧ (c.bands .periodic n).2.2[i] = c.α :=
  sorry

/-- Non-periodic band data of a scheme with closure `cl`: the first row couples `v₁` with `α₀`
and the last row `v_{n-2}` with `α₀`, the rows `2, …, n - 3` have `α`.
Proof: routine. -/
theorem Compact.bands_closure {n : ℕ} (c : Compact ℝ) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (bc : Boundary ℝ) (hbc : bc ≠ .periodic) (i : Fin n) :
    ((i : ℕ) = 0 → (c.bands bc n).2.2[i] = cl.α₀) ∧
      ((i : ℕ) + 1 = n → (c.bands bc n).1[i] = cl.α₀) ∧
      (2 ≤ (i : ℕ) → (i : ℕ) + 3 ≤ n →
        (c.bands bc n).1[i] = c.α ∧ (c.bands bc n).2.2[i] = c.α) :=
  sorry

/-- A result `some v` of the periodic `apply` solves the equations of the scheme, for the
periodic extension `w` of the data (`w (i + n) = w i`) and `c.derivative = 1`:
`α v_{i-1} + vᵢ + α v_{i+1} = (a (w_{i+1} - w_{i-1}) / 2 + b (w_{i+2} - w_{i-2}) / 4) / h`.
Proof: routine (`LinearAlgebra.solveCyclicTridiagonal_spec_real` and `bands_periodic`). -/
theorem Compact.apply_periodic_first {n : ℕ} [NeZero n] (c : Compact ℝ) (h : ℝ)
    (hd : c.derivative = 1) (u v : ℝ^[n]) (w : ℤ → ℝ) (hw : ∀ i : ℤ, w (i + n) = w i)
    (hu : ∀ i : Fin n, u[i] = w i) (hv : c.apply .periodic h u = some v) (i : Fin n) :
    c.α * v[(finRotate n).symm i] + v[i] + c.α * v[finRotate n i] =
      (c.a * (w ((i : ℤ) + 1) - w ((i : ℤ) - 1)) / 2 +
        c.b * (w ((i : ℤ) + 2) - w ((i : ℤ) - 2)) / 4) / h :=
  sorry

/-- The same for `c.derivative = 2`:
`α v_{i-1} + vᵢ + α v_{i+1} =
(a (w_{i+1} - 2 wᵢ + w_{i-1}) + b (w_{i+2} - 2 wᵢ + w_{i-2}) / 4) / h²`.
Proof: routine. -/
theorem Compact.apply_periodic_second {n : ℕ} [NeZero n] (c : Compact ℝ) (h : ℝ)
    (hd : c.derivative = 2) (u v : ℝ^[n]) (w : ℤ → ℝ) (hw : ∀ i : ℤ, w (i + n) = w i)
    (hu : ∀ i : Fin n, u[i] = w i) (hv : c.apply .periodic h u = some v) (i : Fin n) :
    c.α * v[(finRotate n).symm i] + v[i] + c.α * v[finRotate n i] =
      (c.a * (w ((i : ℤ) + 1) - 2 * w i + w ((i : ℤ) - 1)) +
        c.b * (w ((i : ℤ) + 2) - 2 * w i + w ((i : ℤ) - 2)) / 4) / h ^ 2 :=
  sorry

/-- For `|α| < 1/2` the periodic system is strictly diagonally dominant, so `apply` returns
`some` (`LinearAlgebra.solveCyclicTridiagonal_isSome_of_dominant`).
Proof: routine (`bands_diag`, `bands_periodic`). -/
theorem Compact.apply_periodic_isSome {n : ℕ} (c : Compact ℝ) (hα : |c.α| < 1 / 2) (h : ℝ)
    (u : ℝ^[n]) : (c.apply .periodic h u).isSome :=
  sorry

/-- With a closure `|α₀| < 1` and `|α| < 1/2` (and the fourth-order `α` of the rows `1`, `n - 2`,
which is below `1/2`), the non-periodic system is strictly diagonally dominant, so `apply`
returns `some` for `n ≥ 4` (`LinearAlgebra.solveTridiagonal_isSome_of_dominant`).
Proof: routine. -/
theorem Compact.apply_closure_isSome {n : ℕ} (c : Compact ℝ) (cl : Compact.Closure ℝ)
    (hc : c.closure = some cl) (hα : |c.α| < 1 / 2) (hα₀ : |cl.α₀| < 1) (hn : 4 ≤ n)
    (bc : Boundary ℝ) (hbc : bc ≠ .periodic) (h : ℝ) (u : ℝ^[n]) :
    (c.apply bc h u).isSome :=
  sorry

end SciLeanReborn.FinDiff
