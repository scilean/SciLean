/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Reconstruction
public import SciLean.FiniteDifferences.Internal.Theory.Reconstruction
public import SciLean.FiniteDifferences.Internal.Theory.Substencil
public import SciLean.FiniteDifferences.Internal.Theory.Weno
public import SciLean.FiniteDifferences.Internal.Theory.WenoSmooth
public import SciLean.FiniteDifferences.Internal.Spec.Reconstruction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite differences: ENO and WENO reconstruction, guarantees

What `SciLean.FinDiff.reconstruct` is proved to do.

* **What it computes:** `reconstruct_periodic`, in terms of `windowValue`.
* **Exactness:** `windowValue_poly`, `windowValue_const`, `substencilWeights_exact`.
* **Order on smooth data:** `windowValue_weno5_order`, `windowValue_wenoZ5_order`.
* **The nonlinear weights:** `wenoWeights_pos`, `wenoWeights_sum`, `windowValue_weno5_bounds`,
  `wenoWeights_smooth`, and their WENO-Z versions.
* **The ENO choice:** `enoShift_lt`, `enoShift_two`.

All statements are at `R := ℝ`. They are stated on a window `v : Fin 5 → ℝ`, which holds the cell
averages $ū_{i-2}, …, ū_{i+2}$ around a cell $[a, a + h]$, the cell itself being at position `2`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean SciLean.Theory.FinDiff

/-- The value of `method` at the right interface of the middle cell of a window, reconstructed from
the left. This is what `SciLean.FinDiff.reconstruct` computes at each interface. -/
noncomputable def windowValue : Reconstruction ℝ → (Fin 5 → ℝ) → ℝ
  | .eno2, v => enoValue 2 v
  | .eno3, v => enoValue 3 v
  | .weno3 ε p, v => weno3Value ε p v
  | .weno5 ε p, v => weno5Value ε p v
  | .wenoZ5 ε p, v => wenoZ5Value ε p v

/-- The average of a function over the cell $[a, a + h]$. -/
noncomputable def cellAverage (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (1 / h) * ∫ y in a..(a + h), f y

/-- Says that `v` holds the cell averages of `f` around the cell $[a, a + h]$: position `j` is the
cell starting at $a + (j - 2) h$. -/
def IsWindow (v : Fin 5 → ℝ) (f : ℝ → ℝ) (a h : ℝ) : Prop :=
  ∀ j : Fin 5, v j = cellAverage f (a + (((j : ℕ) : ℝ) - 2) * h) h

/-! ### The substencil reconstructions -/

-- `hl` is part of the contract; the Theory theorem holds for every `l`, so the proof does not use
-- it.
set_option linter.unusedVariables false in
/-- Reconstructing from `r` cells, `l` of them to the left of the cell, is exact on polynomials of
degree below `r`: the cell averages of a polynomial give its value at the right interface. -/
-- Proof: the moment matrix is invertible, so the weights solve the moment equations; then the
-- substitution `y = a + h t` and the monomial expansion of `p`.
theorem substencilWeights_exact (r l : ℕ) (hl : l < r) (p : Polynomial ℝ) (hp : p.natDegree < r)
    (a h : ℝ) (hh : h ≠ 0) :
    ∑ j : Fin r, substencilWeights r l j *
        cellAverage (fun y => p.eval y) (a + (((j : ℕ) : ℝ) - l) * h) h =
      p.eval (a + h) :=
  Theory.FinDiff.substencilWeights_exact r l p hp a h hh

/-- The linear weights $(1/10, 3/5, 3/10)$ combine the three 3-cell reconstructions into the 5-cell
reconstruction, which is why WENO5 reaches fifth order on smooth data. -/
-- Proof: the explicit weights `substencilWeights_five_two`, … by the uniqueness lemma
-- `substencilWeights_eq_of_moments`, then `ring`.
theorem substencilWeights_linear_combination (w : Fin 5 → ℝ) :
    ∑ j : Fin 5, substencilWeights 5 2 j * w j =
      (1 / 10 : ℝ) * ∑ j : Fin 3, substencilWeights 3 2 j *
          w ⟨j.1, by have := j.2; omega⟩ +
      (3 / 5 : ℝ) * ∑ j : Fin 3, substencilWeights 3 1 j *
          w ⟨j.1 + 1, by have := j.2; omega⟩ +
      (3 / 10 : ℝ) * ∑ j : Fin 3, substencilWeights 3 0 j *
          w ⟨j.1 + 2, by have := j.2; omega⟩ :=
  Theory.FinDiff.substencilWeights_linear_combination w

/-- `substencilValue` is the 3-cell reconstruction on the substencil `k`. -/
theorem substencilValue_eq (v : Fin 5 → ℝ) (k : Fin 3) :
    substencilValue k v =
      ∑ j : Fin 3, substencilWeights 3 (2 - k) j *
        v ⟨j.1 + k.1, by have := j.2; have := k.2; omega⟩ :=
  Theory.FinDiff.substencilValue_eq v k

/-! ### The nonlinear weights -/

/-- The smoothness indicators are nonnegative. -/
theorem smoothnessIndicator_nonneg (v : Fin 5 → ℝ) (k : Fin 3) : 0 ≤ smoothnessIndicator k v :=
  Theory.FinDiff.smoothnessIndicator_nonneg v k

/-- The Jiang–Shu weights are positive for $ε > 0$. -/
theorem wenoWeights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoWeights ε p v k :=
  Theory.FinDiff.wenoWeights_pos ε hε p v k

/-- The Jiang–Shu weights sum to `1` for $ε > 0$. -/
theorem wenoWeights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoWeights ε p v k = 1 :=
  Theory.FinDiff.wenoWeights_sum ε hε p v

/-- The WENO-Z weights are positive for $ε > 0$. -/
theorem wenoZWeights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoZWeights ε p v k :=
  Theory.FinDiff.wenoZWeights_pos ε hε p v k

/-- The WENO-Z weights sum to `1` for $ε > 0$. -/
theorem wenoZWeights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoZWeights ε p v k = 1 :=
  Theory.FinDiff.wenoZWeights_sum ε hε p v

/-- For $ε > 0$, the WENO5 value lies between the smallest and largest of the three substencil
values, since it is a convex combination of them. -/
theorem windowValue_weno5_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ substencilValue k v ∧ substencilValue k v ≤ b) :
    a ≤ windowValue (.weno5 ε p) v ∧ windowValue (.weno5 ε p) v ≤ b :=
  Theory.FinDiff.weno5Value_bounds ε hε p v a b hab

/-- For $ε > 0$, the WENO-Z value lies between the smallest and largest of the three substencil
values, since it is a convex combination of them. -/
theorem windowValue_wenoZ5_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ substencilValue k v ∧ substencilValue k v ≤ b) :
    a ≤ windowValue (.wenoZ5 ε p) v ∧ windowValue (.wenoZ5 ε p) v ≤ b :=
  Theory.FinDiff.wenoZ5Value_bounds ε hε p v a b hab

/-! ### Exactness and constants -/

/-- Every method reproduces polynomials of degree below its substencil width
`SciLean.FinDiff.Reconstruction.ghostCells`, given $ε > 0$ for the WENO methods: the cell averages
of a polynomial give its value at the interface. -/
-- Proof: `substencilWeights_exact` and the convexity of the weights; for ENO the chosen stencil is
-- a `substencilWeights r l` with `l < r`. One theorem per method.
theorem windowValue_poly (method : Reconstruction ℝ)
    (hε : ∀ ε p, method = .weno3 ε p ∨ method = .weno5 ε p ∨ method = .wenoZ5 ε p → 0 < ε)
    (p : Polynomial ℝ) (hp : p.natDegree < method.ghostCells) (v : Fin 5 → ℝ) (a h : ℝ)
    (hh : h ≠ 0) (hv : IsWindow v (fun y => p.eval y) a h) :
    windowValue method v = p.eval (a + h) := by
  cases method with
  | eno2 => exact Theory.FinDiff.enoValue_poly 2 (Or.inl rfl) p hp a h hh v hv
  | eno3 => exact Theory.FinDiff.enoValue_poly 3 (Or.inr rfl) p hp a h hh v hv
  | weno3 ε m => exact Theory.FinDiff.weno3Value_poly ε (hε ε m (Or.inl rfl)) m p hp a h hh v hv
  | weno5 ε m =>
    exact Theory.FinDiff.weno5Value_poly ε (hε ε m (Or.inr (Or.inl rfl))) m p hp a h hh v hv
  | wenoZ5 ε m =>
    exact Theory.FinDiff.wenoZ5Value_poly ε (hε ε m (Or.inr (Or.inr rfl))) m p hp a h hh v hv

/-- A constant window gives that constant, for every method, given $ε > 0$ for the WENO methods. -/
theorem windowValue_const (method : Reconstruction ℝ)
    (hε : ∀ ε p, method = .weno3 ε p ∨ method = .weno5 ε p ∨ method = .wenoZ5 ε p → 0 < ε)
    (c : ℝ) (v : Fin 5 → ℝ) (hv : ∀ j : Fin 5, v j = c) :
    windowValue method v = c := by
  cases method with
  | eno2 => exact Theory.FinDiff.enoValue_const 2 (Or.inl rfl) c v hv
  | eno3 => exact Theory.FinDiff.enoValue_const 3 (Or.inr rfl) c v hv
  | weno3 ε m => exact Theory.FinDiff.weno3Value_const ε (hε ε m (Or.inl rfl)) m c v hv
  | weno5 ε m => exact Theory.FinDiff.weno5Value_const ε (hε ε m (Or.inr (Or.inl rfl))) m c v hv
  | wenoZ5 ε m =>
    exact Theory.FinDiff.wenoZ5Value_const ε (hε ε m (Or.inr (Or.inr rfl))) m c v hv

/-! ### ENO -/

/-- The stencil ENO chooses always contains the cell. -/
theorem enoShift_lt (r : ℕ) (hr : r = 2 ∨ r = 3) (v : Fin 5 → ℝ) : enoShift r v < r :=
  Theory.FinDiff.enoShift_lt r hr v

/-- ENO of order 2 chooses the stencil with the smaller difference, the left one on a tie. -/
theorem enoShift_two (v : Fin 5 → ℝ) :
    enoShift 2 v = if |v 2 - v 1| ≤ |v 3 - v 2| then 1 else 0 :=
  Theory.FinDiff.enoShift_two v

/-! ### The entry points -/

/-- With periodic boundaries, `SciLean.FinDiff.reconstruct` computes `windowValue` on the window
around each cell of the periodic extension for the left value, and on the mirrored window around the
next cell for the right value. -/
theorem reconstruct_periodic {n : ℕ} (method : Reconstruction ℝ) (ū : ℝ^[n]) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, ū[i] = v i) (i : Fin n) :
    (reconstruct method .periodic ū).1[i] =
        windowValue method (fun j : Fin 5 => v ((i : ℤ) + ((j : ℕ) : ℤ) - 2)) ∧
      (reconstruct method .periodic ū).2[i] =
        windowValue method (fun j : Fin 5 => v ((i : ℤ) + 3 - ((j : ℕ) : ℤ))) :=
  Spec.FinDiff.reconstruct_periodic method ū v hv hu i

/-- `SciLean.FinDiff.reconstructInPlace` gives the same result as `SciLean.FinDiff.reconstruct`,
whatever the buffers hold. -/
theorem reconstructInPlace_eq {n : ℕ} (method : Reconstruction ℝ) (bc : Boundary ℝ) (ū : ℝ^[n])
    (dstMinus dstPlus : ℝ^[n]) :
    reconstructInPlace method bc ū dstMinus dstPlus = reconstruct method bc ū :=
  Spec.FinDiff.reconstructInPlace_eq method bc ū dstMinus dstPlus

/-! ### Smooth data -/

/-- On smooth data the Jiang–Shu weights approach the linear weights: for a `C⁵` function and
$ε > 0$, they differ by $O(h^2)$ at small $h$. -/
-- Proof: for fixed `ε`, with `h₀ = 1` and the explicit constant
-- `p (1 + 300 M₁²/ε)^p (300 M₁²/ε)`, `M₁` a bound of `|f'|` on `[a - 3, a + 3]`: every
-- `βⱼ ≤ 300 M₁² h²` by Taylor bounds of the cell-average differences, then the perturbation of the
-- normalized weights. Only `C¹` is used; the smoothness assumption is a conservative choice.
theorem wenoWeights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      ∀ k : Fin 3, |wenoWeights ε p v k - linearWeights k| ≤ C * h ^ 2 :=
  Theory.FinDiff.wenoWeights_smooth ε hε p f hf a

/-- On smooth data the WENO-Z weights approach the linear weights faster: for a `C⁶` function and
$ε > 0$, they differ by $O(h^4)$ at small $h$. The rate follows Borges et al. (2008), whose
statement is not yet checked against the paper; the bound itself is proved here. -/
-- Proof: for fixed `ε`, with `h₀ = 1` and the explicit constant
-- `((1053 M₂ M₃ + 405 M₁ M₄)/ε)^p`, `M_q` bounds of `|f⁽ᵠ⁾|` on `[a - 3, a + 3]`:
-- `τ ≤ (1053 M₂ M₃ + 405 M₁ M₄) h⁵` from the factorization of `β₀ - β₂` and Taylor bounds of the
-- cell-average differences, then `|ωₖ - dₖ| ≤ dₖ (τ/ε)^p`. Only `C⁴` is used.
theorem wenoZWeights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      ∀ k : Fin 3, |wenoZWeights ε p v k - linearWeights k| ≤ C * h ^ 4 :=
  Theory.FinDiff.wenoZWeights_smooth ε hε p f hf a

/-- WENO5 is fifth order on smooth data: for a `C⁶` function and a fixed $ε > 0$, the value at the
interface has an error of $O(h^5)$ at small $h$. -/
-- Proof: for fixed `ε`, with `h₀ = 1` and the explicit constant
-- `513/100 M₅ + 3 C_ω · 39/2 M₃`, `C_ω` the constant of `wenoWeights_smooth` and `M_q` bounds of
-- `|f⁽ᵠ⁾|` on `[a - 3, a + 3]`:
-- `value - f(a + h) = (∑ dₖ qₖ - f(a + h)) + ∑ (ωₖ - dₖ)(qₖ - f(a + h))`, the five-cell
-- reconstruction `∑ dₖ qₖ` is fifth order, each `qₖ` third order and the weights deviate by
-- `O(h²)`. Only `C⁵` is used.
theorem windowValue_weno5_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 6 f) (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      |windowValue (.weno5 ε p) v - f (a + h)| ≤ C * h ^ 5 :=
  Theory.FinDiff.weno5Value_order ε hε p f hf a

/-- WENO-Z is fifth order on smooth data: for a `C⁶` function and a fixed $ε > 0$, the value at the
interface has an error of $O(h^5)$ at small $h$. -/
-- Proof: as for `weno5`, with `C_ω` the constant of `wenoZWeights_smooth`: the weights deviate by
-- `O(h⁴)`, so the nonlinear part is `O(h⁷) ≤ O(h⁵)` for `h ≤ 1`. Only `C⁵` is used.
theorem windowValue_wenoZ5_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 6 f) (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      |windowValue (.wenoZ5 ε p) v - f (a + h)| ≤ C * h ^ 5 :=
  Theory.FinDiff.wenoZ5Value_order ε hε p f hf a

end SciLean.FinDiff
