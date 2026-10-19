module

public import SciLeanReborn.FiniteDifferences.Reconstruction
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Reconstruction
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Substencil
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Weno
public import SciLeanReborn.FiniteDifferences.Internal.Theory.WenoSmooth
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Reconstruction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite differences: ENO and WENO reconstruction, specification

What `reconstruct` and `reconstructInPlace` of `SciLeanReborn.FiniteDifferences.Reconstruction`
compute and what they guarantee, stated against the Theory definitions of
`Internal/Theory/Reconstruction.lean` (`substencilWeights`, `smoothnessIndicator`,
`wenoWeights`, `enoShift`, …). All statements are at `R := ℝ`. A window `v : Fin 5 → ℝ` holds
the cell averages `ū_{i-2}, …, ū_{i+2}` around the cell `i = [a, a + h]` (position `2`), whose
right interface is `a + h`; `windowValue method v` is the left-biased value there.

The statements are the contract of the topic; all of them are proved (axioms only `propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean SciLeanReborn.Theory.FinDiff

/-- The left-biased reconstruction `u⁻` at the right interface of the centre cell of the window
`v` by `method`: the Theory formula of the method (`enoValue 2`, `enoValue 3`, `weno3Value`,
`weno5Value`, `wenoZ5Value`). This is what `reconstruct` computes at every interface. -/
noncomputable def windowValue : Reconstruction ℝ → (Fin 5 → ℝ) → ℝ
  | .eno2, v => enoValue 2 v
  | .eno3, v => enoValue 3 v
  | .weno3 ε p, v => weno3Value ε p v
  | .weno5 ε p, v => weno5Value ε p v
  | .wenoZ5 ε p, v => wenoZ5Value ε p v

/-- The average `(1 / h) ∫ₐ^{a+h} f` of `f` over the cell `[a, a + h]`. -/
noncomputable def cellAverage (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (1 / h) * ∫ y in a..(a + h), f y

/-- `v` is the window of the cell averages of `f` around the cell `[a, a + h]`: position `j` is
the cell `[a + (j - 2) h, a + (j - 1) h]`. -/
def IsWindow (v : Fin 5 → ℝ) (f : ℝ → ℝ) (a h : ℝ) : Prop :=
  ∀ j : Fin 5, v j = cellAverage f (a + (((j : ℕ) : ℝ) - 2) * h) h

/-! ### The substencil reconstructions -/

-- `hl` is part of the contract; the Theory theorem holds for every `l`, so the proof does not use it.
set_option linter.unusedVariables false in
/-- The reconstruction from the `r` cells with `l` cells to the left of the cell is exact on
polynomials of degree `< r`: `∑ⱼ cⱼ ū_{i-l+j} = p(a + h)` for the cell averages of `p`.
Proof: medium (the moment matrix is invertible, so the weights solve the moment equations;
the substitution `y = a + h t` and the monomial expansion of `p`). -/
theorem substencilWeights_exact (r l : ℕ) (hl : l < r) (p : Polynomial ℝ) (hp : p.natDegree < r)
    (a h : ℝ) (hh : h ≠ 0) :
    ∑ j : Fin r, substencilWeights r l j *
        cellAverage (fun y => p.eval y) (a + (((j : ℕ) : ℝ) - l) * h) h =
      p.eval (a + h) :=
  Theory.FinDiff.substencilWeights_exact r l p hp a h hh

/-- The combination of the three 3-cell reconstructions with the linear weights
`d = (1/10, 3/5, 3/10)` is the 5-cell reconstruction: for every window `w`,
`∑ c⁽⁵⁾ⱼ wⱼ = 1/10 ∑ c⁽³'²⁾ⱼ wⱼ + 3/5 ∑ c⁽³'¹⁾ⱼ w_{j+1} + 3/10 ∑ c⁽³'⁰⁾ⱼ w_{j+2}`.
Proof: routine (the explicit weights `substencilWeights_five_two`, … by the uniqueness lemma
`substencilWeights_eq_of_moments`, then `ring`). -/
theorem substencilWeights_linear_combination (w : Fin 5 → ℝ) :
    ∑ j : Fin 5, substencilWeights 5 2 j * w j =
      (1 / 10 : ℝ) * ∑ j : Fin 3, substencilWeights 3 2 j *
          w ⟨j.1, by have := j.2; omega⟩ +
      (3 / 5 : ℝ) * ∑ j : Fin 3, substencilWeights 3 1 j *
          w ⟨j.1 + 1, by have := j.2; omega⟩ +
      (3 / 10 : ℝ) * ∑ j : Fin 3, substencilWeights 3 0 j *
          w ⟨j.1 + 2, by have := j.2; omega⟩ :=
  Theory.FinDiff.substencilWeights_linear_combination w

/-- `substencilValue` is the three-cell reconstruction on the substencil `Sₖ`:
`qₖ = ∑ⱼ c_{3, 2-k, j} v_{j+k}`.
Proof: routine (the explicit weights and `ring`). -/
theorem substencilValue_eq (v : Fin 5 → ℝ) (k : Fin 3) :
    substencilValue k v =
      ∑ j : Fin 3, substencilWeights 3 (2 - k) j *
        v ⟨j.1 + k.1, by have := j.2; have := k.2; omega⟩ :=
  Theory.FinDiff.substencilValue_eq v k

/-! ### The nonlinear weights -/

/-- The smoothness indicators are nonnegative (sums of squares).
Proof: routine. -/
theorem smoothnessIndicator_nonneg (v : Fin 5 → ℝ) (k : Fin 3) : 0 ≤ smoothnessIndicator k v :=
  Theory.FinDiff.smoothnessIndicator_nonneg v k

/-- The WENO-JS weights are positive for `ε > 0`.
Proof: routine (`βₖ ≥ 0`, so every `αₖ > 0`). -/
theorem wenoWeights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoWeights ε p v k :=
  Theory.FinDiff.wenoWeights_pos ε hε p v k

/-- The WENO-JS weights sum to `1` for `ε > 0`.
Proof: routine (normalization of `αₖ / ∑ αⱼ`, with `∑ αⱼ > 0`). -/
theorem wenoWeights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoWeights ε p v k = 1 :=
  Theory.FinDiff.wenoWeights_sum ε hε p v

/-- The WENO-Z weights are positive for `ε > 0`.
Proof: routine (`τ ≥ 0`, so every `αₖ ≥ dₖ > 0`). -/
theorem wenoZWeights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoZWeights ε p v k :=
  Theory.FinDiff.wenoZWeights_pos ε hε p v k

/-- The WENO-Z weights sum to `1` for `ε > 0`.
Proof: routine (normalization of `αₖ / ∑ αⱼ`, with `∑ αⱼ > 0`). -/
theorem wenoZWeights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoZWeights ε p v k = 1 :=
  Theory.FinDiff.wenoZWeights_sum ε hε p v

/-- The WENO5 value lies between the minimum and the maximum of the substencil values: if
`a ≤ qₖ ≤ b` for all `k`, then `a ≤ value ≤ b`.
Proof: routine (a convex combination, `wenoWeights_pos` and `wenoWeights_sum`). -/
theorem windowValue_weno5_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ substencilValue k v ∧ substencilValue k v ≤ b) :
    a ≤ windowValue (.weno5 ε p) v ∧ windowValue (.weno5 ε p) v ≤ b :=
  Theory.FinDiff.weno5Value_bounds ε hε p v a b hab

/-- The WENO-Z value lies between the minimum and the maximum of the substencil values.
Proof: routine (a convex combination, `wenoZWeights_pos` and `wenoZWeights_sum`). -/
theorem windowValue_wenoZ5_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : Fin 5 → ℝ) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ substencilValue k v ∧ substencilValue k v ≤ b) :
    a ≤ windowValue (.wenoZ5 ε p) v ∧ windowValue (.wenoZ5 ε p) v ≤ b :=
  Theory.FinDiff.wenoZ5Value_bounds ε hε p v a b hab

/-! ### Exactness and constants -/

/-- Every method reproduces polynomials of degree below its substencil width
(`method.ghostCells`): for the window of the cell averages of `p`, the value is `p(a + h)`.
The weights of the WENO methods are convex, so every choice of weights is exact there; the ENO
stencil is a polynomial reconstruction. For the WENO methods `ε > 0`.
Proof: routine (`substencilWeights_exact`, the convexity of the weights; for ENO the chosen
stencil is a `substencilWeights r l` with `l < r`; one Theory theorem per method). -/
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

/-- Constants are reproduced: a constant window gives the constant.
Proof: routine (`windowValue_poly` with a constant polynomial). -/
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

/-- The ENO choice is a stencil containing the cell: `enoShift r v < r`.
Proof: routine. -/
theorem enoShift_lt (r : ℕ) (hr : r = 2 ∨ r = 3) (v : Fin 5 → ℝ) : enoShift r v < r :=
  Theory.FinDiff.enoShift_lt r hr v

/-- ENO of order 2 chooses the stencil with the smaller undivided difference, the left one on a
tie: `{i-1, i}` (shift `1`) if `|vᵢ - v_{i-1}| ≤ |v_{i+1} - vᵢ|`, else `{i, i+1}` (shift `0`).
Proof: routine (unfold `enoStencil`). -/
theorem enoShift_two (v : Fin 5 → ℝ) :
    enoShift 2 v = if |v 2 - v 1| ≤ |v 3 - v 2| then 1 else 0 :=
  Theory.FinDiff.enoShift_two v

/-! ### The entry points -/

/-- The periodic reconstruction is `windowValue` on the window around each cell, for the
periodic extension `v` of the data: `u⁻ᵢ₊₁/₂` reads `v (i - 2), …, v (i + 2)` and `u⁺ᵢ₊₁/₂` the
mirrored window `v (i + 3), …, v (i - 1)`.
Proof: routine (unfold `reconstructInPlace` for `periodic`). -/
theorem reconstruct_periodic {n : ℕ} (method : Reconstruction ℝ) (ū : ℝ^[n]) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, ū[i] = v i) (i : Fin n) :
    (reconstruct method .periodic ū).1[i] =
        windowValue method (fun j : Fin 5 => v ((i : ℤ) + ((j : ℕ) : ℤ) - 2)) ∧
      (reconstruct method .periodic ū).2[i] =
        windowValue method (fun j : Fin 5 => v ((i : ℤ) + 3 - ((j : ℕ) : ℤ))) :=
  Spec.FinDiff.reconstruct_periodic method ū v hv hu i

/-- The in-place variant ignores the contents of the buffers.
Proof: routine. -/
theorem reconstructInPlace_eq {n : ℕ} (method : Reconstruction ℝ) (bc : Boundary ℝ) (ū : ℝ^[n])
    (dstMinus dstPlus : ℝ^[n]) :
    reconstructInPlace method bc ū dstMinus dstPlus = reconstruct method bc ū :=
  Spec.FinDiff.reconstructInPlace_eq method bc ū dstMinus dstPlus

/-! ### Smooth data -/

/-- On smooth data the WENO-JS weights are the linear weights up to `O(h²)`: for `f ∈ C⁵`
and `ε > 0` there are `C` and `h₀` with `|ωₖ - dₖ| ≤ C h²` for the cell averages of `f` on
the window around `[a, a + h]`, `0 < h ≤ h₀`; `d = (1/10, 3/5, 3/10)`.
Proof: medium (for fixed `ε`, with `h₀ = 1` and the explicit constant
`p (1 + 300 M₁²/ε)^p (300 M₁²/ε)`, `M₁` a bound of `|f'|` on `[a - 3, a + 3]`: every
`βⱼ ≤ 300 M₁² h²` by Taylor bounds of the cell-average differences, then the perturbation of the
normalized weights; only `C¹` is used, the smoothness assumption is a conservative choice). -/
theorem wenoWeights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      ∀ k : Fin 3, |wenoWeights ε p v k - linearWeights k| ≤ C * h ^ 2 :=
  Theory.FinDiff.wenoWeights_smooth ε hε p f hf a

/-- On smooth data the WENO-Z weights are the linear weights up to `O(h⁴)`, as `|ωₖ - dₖ| ≤
C h⁴` (`τ = |β₀ - β₂| = O(h⁵)`; Borges et al. 2008, Sec. 3; unchecked).
Proof: medium (for fixed `ε`, with `h₀ = 1` and the explicit constant
`((1053 M₂ M₃ + 405 M₁ M₄)/ε)^p`, `M_q` bounds of `|f⁽ᵠ⁾|` on `[a - 3, a + 3]`:
`τ ≤ (1053 M₂ M₃ + 405 M₁ M₄) h⁵` from the factorization of `β₀ - β₂` and Taylor bounds of the
cell-average differences, then `|ωₖ - dₖ| ≤ dₖ (τ/ε)^p`; only `C⁴` is used). -/
theorem wenoZWeights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      ∀ k : Fin 3, |wenoZWeights ε p v k - linearWeights k| ≤ C * h ^ 4 :=
  Theory.FinDiff.wenoZWeights_smooth ε hε p f hf a

/-- WENO5 is fifth order on smooth data: `|value - f(a + h)| ≤ C h⁵` for the cell averages of
`f ∈ C⁶`, `0 < h ≤ h₀`, with `ε > 0` fixed.
Proof: medium (for fixed `ε`, with `h₀ = 1` and the explicit constant
`513/100 M₅ + 3 C_ω · 39/2 M₃`, `C_ω` the constant of `wenoWeights_smooth` and `M_q` bounds of
`|f⁽ᵠ⁾|` on `[a - 3, a + 3]`:
`value - f(a + h) = (∑ dₖ qₖ - f(a + h)) + ∑ (ωₖ - dₖ)(qₖ - f(a + h))`, the five-cell
reconstruction `∑ dₖ qₖ` is fifth order, each `qₖ` third order and the weights deviate by
`O(h²)`; only `C⁵` is used). -/
theorem windowValue_weno5_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 6 f) (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      |windowValue (.weno5 ε p) v - f (a + h)| ≤ C * h ^ 5 :=
  Theory.FinDiff.weno5Value_order ε hε p f hf a

/-- WENO-Z is fifth order on smooth data: `|value - f(a + h)| ≤ C h⁵`, as for `weno5`.
Proof: medium (as for `weno5`, with `C_ω` the constant of `wenoZWeights_smooth`: the weights
deviate by `O(h⁴)`, so the nonlinear part is `O(h⁷) ≤ O(h⁵)` for `h ≤ 1`; only `C⁵` is used). -/
theorem windowValue_wenoZ5_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 6 f) (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : Fin 5 → ℝ), 0 < h → h ≤ h₀ → IsWindow v f a h →
      |windowValue (.wenoZ5 ε p) v - f (a + h)| ≤ C * h ^ 5 :=
  Theory.FinDiff.wenoZ5Value_order ε hε p f hf a

end SciLeanReborn.FinDiff
