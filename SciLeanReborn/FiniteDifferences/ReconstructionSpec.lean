module

public import SciLeanReborn.FiniteDifferences.Reconstruction
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Reconstruction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite differences: ENO and WENO reconstruction, specification

What the functions of `SciLeanReborn.FiniteDifferences.Reconstruction` compute and what they
guarantee. All statements are at `R := ℝ`. A window `v : ℝ^[5]` holds the cell averages
`ū_{i-2}, …, ū_{i+2}` around the cell `i = [a, a + h]` (position `2`), whose right interface is
`a + h`.

The statements are the contract of the skeleton: their proofs are `sorry` until the phase that
fills the topic in.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

/-- The average `(1 / h) ∫ₐ^{a+h} f` of `f` over the cell `[a, a + h]`. -/
noncomputable def cellAverage (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (1 / h) * ∫ y in a..(a + h), f y

/-- `v` is the window of the cell averages of `f` around the cell `[a, a + h]`: position `j` is
the cell `[a + (j - 2) h, a + (j - 1) h]`. -/
def IsWindow (v : ℝ^[5]) (f : ℝ → ℝ) (a h : ℝ) : Prop :=
  ∀ j : Fin 5, v[j] = cellAverage f (a + (((j : ℕ) : ℝ) - 2) * h) h

/-! ### The substencil reconstructions -/

/-- The reconstruction from the `r` cells with `l` cells to the left of the cell is exact on
polynomials of degree `< r`: `∑ⱼ cⱼ ū_{i-l+j} = p(a + h)` for the cell averages of `p`.
Proof: medium (the weights solve the Vandermonde system of the primitive of `p`; Fornberg on
the cell boundaries). -/
theorem substencilWeights_exact (r l : ℕ) (hl : l < r) (p : Polynomial ℝ) (hp : p.natDegree < r)
    (a h : ℝ) (hh : h ≠ 0) :
    ∑ j : Fin r, (substencilWeights r l : ℝ^[r])[j] *
        cellAverage (fun y => p.eval y) (a + (((j : ℕ) : ℝ) - l) * h) h =
      p.eval (a + h) :=
  sorry

/-- The combination of the three 3-cell reconstructions with the linear weights
`d = (1/10, 3/5, 3/10)` is the 5-cell reconstruction: for every window `w`,
`∑ c⁽⁵⁾ⱼ wⱼ = 1/10 ∑ c⁽³'²⁾ⱼ wⱼ + 3/5 ∑ c⁽³'¹⁾ⱼ w_{j+1} + 3/10 ∑ c⁽³'⁰⁾ⱼ w_{j+2}`.
Proof: routine (twelve rational identities, `norm_num`). -/
theorem substencilWeights_linear_combination (w : ℝ^[5]) :
    ∑ j : Fin 5, (substencilWeights 5 2 : ℝ^[5])[j] * w[j] =
      (1 / 10 : ℝ) * ∑ j : Fin 3, (substencilWeights 3 2 : ℝ^[3])[j] *
          w[(⟨j.1, by have := j.2; omega⟩ : Fin 5)] +
      (3 / 5 : ℝ) * ∑ j : Fin 3, (substencilWeights 3 1 : ℝ^[3])[j] *
          w[(⟨j.1 + 1, by have := j.2; omega⟩ : Fin 5)] +
      (3 / 10 : ℝ) * ∑ j : Fin 3, (substencilWeights 3 0 : ℝ^[3])[j] *
          w[(⟨j.1 + 2, by have := j.2; omega⟩ : Fin 5)] :=
  sorry

/-- `substencilValues5` is the three-cell reconstruction on the substencil `Sₖ`:
`qₖ = ∑ⱼ c_{3, 2-k, j} v_{j+k}`.
Proof: routine (the formulas of the docstring and `substencilWeights`). -/
theorem substencilValues5_eq (v : ℝ^[5]) (k : Fin 3) :
    (substencilValues5 v : ℝ^[3])[k] =
      ∑ j : Fin 3, (substencilWeights 3 (2 - k) : ℝ^[3])[j] *
        v[(⟨j.1 + k.1, by have := j.2; have := k.2; omega⟩ : Fin 5)] :=
  sorry

/-! ### The nonlinear weights -/

/-- The smoothness indicators are nonnegative (sums of squares).
Proof: routine. -/
theorem smoothnessIndicators5_nonneg (v : ℝ^[5]) (k : Fin 3) :
    0 ≤ (smoothnessIndicators5 v : ℝ^[3])[k] :=
  sorry

/-- The WENO-JS weights are convex: `ωₖ > 0` and `∑ ωₖ = 1` for `ε > 0`.
Proof: routine (`βₖ ≥ 0`, so every `αₖ > 0`). -/
theorem weno5Weights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : ℝ^[5]) (k : Fin 3) :
    0 < (weno5Weights ε p v : ℝ^[3])[k] :=
  sorry

/-- The WENO-JS weights sum to `1` for `ε > 0`.
Proof: routine (normalization of `αₖ / ∑ αⱼ`, with `∑ αⱼ > 0`). -/
theorem weno5Weights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : ℝ^[5]) :
    ∑ k : Fin 3, (weno5Weights ε p v : ℝ^[3])[k] = 1 :=
  sorry

/-- The WENO-Z weights are convex for `ε > 0`.
Proof: routine (`τ ≥ 0`, so every `αₖ ≥ dₖ > 0`). -/
theorem wenoZ5Weights_pos (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : ℝ^[5]) (k : Fin 3) :
    0 < (wenoZ5Weights ε p v : ℝ^[3])[k] :=
  sorry

/-- The WENO-Z weights sum to `1` for `ε > 0`.
Proof: routine (normalization of `αₖ / ∑ αⱼ`, with `∑ αⱼ > 0`). -/
theorem wenoZ5Weights_sum (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : ℝ^[5]) :
    ∑ k : Fin 3, (wenoZ5Weights ε p v : ℝ^[3])[k] = 1 :=
  sorry

/-- The WENO5 value is the weighted sum of the substencil reconstructions.
Proof: definitional (`reconstructWindow`). -/
theorem reconstructWindow_weno5 (ε : ℝ) (p : ℕ) (v : ℝ^[5]) :
    reconstructWindow (.weno5 ε p : Reconstruction ℝ) v =
      ∑ k : Fin 3, (weno5Weights ε p v : ℝ^[3])[k] * (substencilValues5 v : ℝ^[3])[k] :=
  sorry

/-- The WENO-Z value is the weighted sum of the substencil reconstructions.
Proof: definitional (`reconstructWindow`). -/
theorem reconstructWindow_wenoZ5 (ε : ℝ) (p : ℕ) (v : ℝ^[5]) :
    reconstructWindow (.wenoZ5 ε p : Reconstruction ℝ) v =
      ∑ k : Fin 3, (wenoZ5Weights ε p v : ℝ^[3])[k] * (substencilValues5 v : ℝ^[3])[k] :=
  sorry

/-- The WENO5 value lies between the minimum and the maximum of the substencil values: if
`a ≤ qₖ ≤ b` for all `k`, then `a ≤ value ≤ b`.
Proof: routine (a convex combination). -/
theorem reconstructWindow_weno5_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : ℝ^[5]) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ (substencilValues5 v : ℝ^[3])[k] ∧
      (substencilValues5 v : ℝ^[3])[k] ≤ b) :
    a ≤ reconstructWindow (.weno5 ε p : Reconstruction ℝ) v ∧
      reconstructWindow (.weno5 ε p : Reconstruction ℝ) v ≤ b :=
  sorry

/-- The WENO-Z value lies between the minimum and the maximum of the substencil values.
Proof: routine (a convex combination, `wenoZ5Weights_pos` and `wenoZ5Weights_sum`). -/
theorem reconstructWindow_wenoZ5_bounds (ε : ℝ) (hε : 0 < ε) (p : ℕ) (v : ℝ^[5]) (a b : ℝ)
    (hab : ∀ k : Fin 3, a ≤ (substencilValues5 v : ℝ^[3])[k] ∧
      (substencilValues5 v : ℝ^[3])[k] ≤ b) :
    a ≤ reconstructWindow (.wenoZ5 ε p : Reconstruction ℝ) v ∧
      reconstructWindow (.wenoZ5 ε p : Reconstruction ℝ) v ≤ b :=
  sorry

/-! ### Exactness and constants -/

/-- Every method reproduces polynomials of degree below its substencil width
(`method.ghostCells`): for the window of the cell averages of `p`, the value is `p(a + h)`.
The weights of the WENO methods are convex, so every choice of weights is exact there; the ENO
stencil is a polynomial reconstruction. For the WENO methods `ε > 0`.
Proof: routine (`substencilWeights_exact`, the convexity of the weights; for ENO the chosen
stencil is a `substencilWeights r l` with `l < r`). -/
theorem reconstructWindow_poly (method : Reconstruction ℝ)
    (hε : ∀ ε p, method = .weno3 ε p ∨ method = .weno5 ε p ∨ method = .wenoZ5 ε p → 0 < ε)
    (p : Polynomial ℝ) (hp : p.natDegree < method.ghostCells) (v : ℝ^[5]) (a h : ℝ)
    (hh : h ≠ 0) (hv : IsWindow v (fun y => p.eval y) a h) :
    reconstructWindow method v = p.eval (a + h) :=
  sorry

/-- Constants are reproduced: a constant window gives the constant.
Proof: routine (`reconstructWindow_poly` with a constant polynomial). -/
theorem reconstructWindow_const (method : Reconstruction ℝ)
    (hε : ∀ ε p, method = .weno3 ε p ∨ method = .weno5 ε p ∨ method = .wenoZ5 ε p → 0 < ε)
    (c : ℝ) (v : ℝ^[5]) (hv : ∀ j : Fin 5, v[j] = c) :
    reconstructWindow method v = c :=
  sorry

/-! ### ENO -/

/-- The ENO choice is a stencil containing the cell: `enoShift r v < r`.
Proof: routine. -/
theorem enoShift_lt (r : ℕ) (hr : r = 2 ∨ r = 3) (v : ℝ^[5]) : enoShift r v < r :=
  sorry

/-- ENO of order 2 chooses the stencil with the smaller undivided difference, the left one on a
tie: `{i-1, i}` (shift `1`) if `|vᵢ - v_{i-1}| ≤ |v_{i+1} - vᵢ|`, else `{i, i+1}` (shift `0`).
Proof: definitional. -/
theorem enoShift_two (v : ℝ^[5]) :
    enoShift 2 v = if |v[(2 : Fin 5)] - v[(1 : Fin 5)]| ≤ |v[(3 : Fin 5)] - v[(2 : Fin 5)]|
      then 1 else 0 :=
  sorry

/-! ### The entry points -/

/-- The periodic reconstruction is `reconstructWindow` on the window around each cell, for the
periodic extension `v` of the data: `u⁻ᵢ₊₁/₂` reads `v (i - 2), …, v (i + 2)` and `u⁺ᵢ₊₁/₂` the
mirrored window `v (i + 3), …, v (i - 1)`.
Proof: routine (unfold `reconstructInPlace` for `periodic`). -/
theorem reconstruct_periodic {n : ℕ} (method : Reconstruction ℝ) (ū : ℝ^[n]) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, ū[i] = v i) (i : Fin n) :
    (reconstruct method .periodic ū).1[i] =
        reconstructWindow method
          (Tensor.ofFn fun j : Fin 5 => v ((i : ℤ) + ((j : ℕ) : ℤ) - 2)) ∧
      (reconstruct method .periodic ū).2[i] =
        reconstructWindow method
          (Tensor.ofFn fun j : Fin 5 => v ((i : ℤ) + 3 - ((j : ℕ) : ℤ))) :=
  sorry

/-- The in-place variant ignores the contents of the buffers.
Proof: routine. -/
theorem reconstructInPlace_eq {n : ℕ} (method : Reconstruction ℝ) (bc : Boundary ℝ) (ū : ℝ^[n])
    (dstMinus dstPlus : ℝ^[n]) :
    reconstructInPlace method bc ū dstMinus dstPlus = reconstruct method bc ū :=
  sorry

/-! ### Smooth data -/

/-- On smooth data the WENO-JS weights are the linear weights up to `O(h²)`: for `f ∈ C⁵`
and `ε > 0` there are `C` and `h₀` with `|ωₖ - dₖ| ≤ C h²` for the cell averages of `f` on
the window around `[a, a + h]`, `0 < h ≤ h₀`; `d = (1/10, 3/5, 3/10)`.
Proof: hard (Taylor expansion of the smoothness indicators, Jiang and Shu 1996, Sec. 2; the
smoothness assumption is a conservative choice). -/
theorem weno5Weights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 5 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : ℝ^[5]), 0 < h → h ≤ h₀ → IsWindow v f a h →
      ∀ k : Fin 3, |(weno5Weights ε p v : ℝ^[3])[k] -
        (if k = 0 then 1 / 10 else if k = 1 then 3 / 5 else 3 / 10)| ≤ C * h ^ 2 :=
  sorry

/-- On smooth data the WENO-Z weights are the linear weights up to `O(h⁴)`, as `|ωₖ - dₖ| ≤
C h⁴` (`τ = |β₀ - β₂| = O(h⁵)`; Borges et al. 2008, Sec. 3; unchecked).
Proof: hard. -/
theorem wenoZ5Weights_smooth (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ 6 f)
    (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : ℝ^[5]), 0 < h → h ≤ h₀ → IsWindow v f a h →
      ∀ k : Fin 3, |(wenoZ5Weights ε p v : ℝ^[3])[k] -
        (if k = 0 then 1 / 10 else if k = 1 then 3 / 5 else 3 / 10)| ≤ C * h ^ 4 :=
  sorry

/-- WENO5 is fifth order on smooth data: `|value - f(a + h)| ≤ C h⁵` for the cell averages of
`f ∈ C⁶`, `0 < h ≤ h₀`, with `ε > 0` fixed.
Proof: hard (`weno5Weights_smooth` and the third-order accuracy of each `qₖ`: the weights'
deviation `O(h²)` times the deviation `O(h³)` of `qₖ` from `q`). -/
theorem reconstructWindow_weno5_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 6 f) (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : ℝ^[5]), 0 < h → h ≤ h₀ → IsWindow v f a h →
      |reconstructWindow (.weno5 ε p : Reconstruction ℝ) v - f (a + h)| ≤ C * h ^ 5 :=
  sorry

/-- WENO-Z is fifth order on smooth data: `|value - f(a + h)| ≤ C h⁵`, as for `weno5`.
Proof: hard (`wenoZ5Weights_smooth` and the third-order accuracy of each `qₖ`). -/
theorem reconstructWindow_wenoZ5_order (ε : ℝ) (hε : 0 < ε) (p : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 6 f) (a : ℝ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (v : ℝ^[5]), 0 < h → h ≤ h₀ → IsWindow v f a h →
      |reconstructWindow (.wenoZ5 ε p : Reconstruction ℝ) v - f (a + h)| ≤ C * h ^ 5 :=
  sorry

end SciLeanReborn.FinDiff
