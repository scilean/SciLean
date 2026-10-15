module

public import SciLeanReborn.FiniteDifferences.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Fornberg
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Finite differences: stencils, specification

What the functions of `SciLeanReborn.FiniteDifferences.Stencils` compute and what they
guarantee. All statements are at `R := ℝ`; `ℝ^[n]` is a vector of grid values and a node `i` of
the grid is `x₀ + i h`.

The statements are the contract; their proofs are one-line delegations to
`SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

/-! ### Fornberg weights -/

/-- `fornberg` solves the Vandermonde system: for distinct `nodes` and `m < k`, the weights
satisfy the moment equations `∑ⱼ wⱼ (xⱼ - x₀) ^ q = m!` for `q = m` and `0` for the other
`q < k`.
Proof: medium (Fornberg's recursion preserves the moments by induction on the nodes). -/
theorem fornberg_moments {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (hm : m < k)
    (hnodes : ∀ i j : Fin k, nodes[i] = nodes[j] → i = j) (q : Fin k) :
    ∑ j : Fin k, (fornberg nodes x₀ m)[j] * (nodes[j] - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0 :=
  Spec.FinDiff.fornberg_moments nodes x₀ m hm hnodes q

/-- The weights are unique: any `w` satisfying the moment equations of `fornberg_moments` is
`fornberg nodes x₀ m` (the Vandermonde matrix of distinct nodes is invertible).
Proof: medium (`Matrix.det_vandermonde_ne_zero_iff`). -/
theorem fornberg_unique {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (hm : m < k)
    (hnodes : ∀ i j : Fin k, nodes[i] = nodes[j] → i = j) (w : ℝ^[k])
    (hw : ∀ q : Fin k, ∑ j : Fin k, w[j] * (nodes[j] - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0) :
    w = fornberg nodes x₀ m :=
  Spec.FinDiff.fornberg_unique nodes x₀ m hm hnodes w hw

/-! ### Exactness and truncation error -/

/-- A stencil on distinct integer offsets is exact on polynomials of degree `< k`: it returns
the `m`-th derivative of `p` at `x`.
Proof: medium (`fornberg_moments` and the Taylor expansion of the polynomial). -/
theorem Stencil.uniform_applyAt_poly {k : ℕ} (offsets : Vector ℤ k) (m : ℕ)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (p : Polynomial ℝ)
    (hp : p.natDegree < k) (x h : ℝ) (hh : h ≠ 0) :
    (Stencil.uniform offsets m).applyAt (fun y => p.eval y) x h =
      iteratedDeriv m (fun y => p.eval y) x :=
  Spec.FinDiff.Stencil.uniform_applyAt_poly offsets m hoff p hp x h hh

/-- The Taylor bound: for `m < k` and `f` that is `C ᵏ` with `|f⁽ᵏ⁾| ≤ M` on the points
`x + t` with `|t| ≤ r h` the stencil reaches (`|oⱼ| ≤ r`), the error of `Stencil.uniform` is
`|applyAt f x h - f⁽ᵐ⁾ x| ≤ (∑ⱼ |wⱼ| |oⱼ| ^ k / k!) h ^ (k - m) M`, for `h > 0`.
Proof: medium (`taylor_mean_remainder_bound` for each node, and `uniform_applyAt_poly` for the
Taylor polynomial). -/
theorem Stencil.uniform_applyAt_error {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) (hmk : m < k)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (f : ℝ → ℝ)
    (hf : ContDiff ℝ k f) (x h r M : ℝ) (hh : 0 < h)
    (hr : ∀ j : Fin k, |(offsets[j] : ℝ)| ≤ r)
    (hM : ∀ y, |y - x| ≤ r * h → |iteratedDeriv k f y| ≤ M) :
    |(Stencil.uniform offsets m).applyAt f x h - iteratedDeriv m f x| ≤
      (∑ j : Fin k, |(Stencil.uniform offsets m : Stencil ℝ k).weights[j]| *
          |(offsets[j] : ℝ)| ^ k / (k.factorial : ℝ)) * h ^ (k - m) * M :=
  Spec.FinDiff.Stencil.uniform_applyAt_error offsets m hmk hoff f hf x h r M hh hr hM

/-! ### The named stencils -/

/-- The closed forms of the first-derivative stencils.
Proof: routine (the Fornberg weights of the offsets, evaluated). -/
theorem Stencil.forward1_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.forward1.applyAt f x h = (f (x + h) - f x) / h :=
  Spec.FinDiff.Stencil.forward1_applyAt f x h hh

/-- Closed form of the backward difference.
Proof: routine (the Fornberg weights of the offsets `-1, 0`). -/
theorem Stencil.backward1_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.backward1.applyAt f x h = (f x - f (x - h)) / h :=
  Spec.FinDiff.Stencil.backward1_applyAt f x h hh

/-- Closed form of the three-point forward difference.
Proof: routine (the Fornberg weights of the offsets `0, 1, 2`). -/
theorem Stencil.forward2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.forward2.applyAt f x h = (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h) :=
  Spec.FinDiff.Stencil.forward2_applyAt f x h hh

/-- Closed form of the three-point backward difference.
Proof: routine (the Fornberg weights of the offsets `-2, -1, 0`). -/
theorem Stencil.backward2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.backward2.applyAt f x h = (3 * f x - 4 * f (x - h) + f (x - 2 * h)) / (2 * h) :=
  Spec.FinDiff.Stencil.backward2_applyAt f x h hh

/-- Closed form of the central difference.
Proof: routine (the Fornberg weights of the offsets `-1, 1`). -/
theorem Stencil.central2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.central2.applyAt f x h = (f (x + h) - f (x - h)) / (2 * h) :=
  Spec.FinDiff.Stencil.central2_applyAt f x h hh

/-- Closed form of the five-point central difference.
Proof: routine (the Fornberg weights of the offsets `-2, -1, 1, 2`). -/
theorem Stencil.central4_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.central4.applyAt f x h =
      (f (x - 2 * h) - 8 * f (x - h) + 8 * f (x + h) - f (x + 2 * h)) / (12 * h) :=
  Spec.FinDiff.Stencil.central4_applyAt f x h hh

/-- The closed forms of the second-derivative stencils.
Proof: routine. -/
theorem Stencil.secondCentral2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.secondCentral2.applyAt f x h = (f (x - h) - 2 * f x + f (x + h)) / h ^ 2 :=
  Spec.FinDiff.Stencil.secondCentral2_applyAt f x h hh

/-- Closed form of the five-point second difference.
Proof: routine (the Fornberg weights of the offsets `-2, …, 2`). -/
theorem Stencil.secondCentral4_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.secondCentral4.applyAt f x h =
      (-f (x - 2 * h) + 16 * f (x - h) - 30 * f x + 16 * f (x + h) - f (x + 2 * h)) /
        (12 * h ^ 2) :=
  Spec.FinDiff.Stencil.secondCentral4_applyAt f x h hh

/-! ### Grid data -/

/-- With the periodic boundary, `apply` is the convolution sum on the periodic extension `v` of
`u` (`v (i + n) = v i`): `(apply s .periodic h u)[i] = (∑ⱼ wⱼ v (i + oⱼ)) / h ^ derivative`.
Proof: routine (unfold `applyInPlace` for `periodic`). -/
theorem Stencil.apply_periodic {k n : ℕ} (s : Stencil ℝ k) (h : ℝ) (u : ℝ^[n]) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, u[i] = v i) (i : Fin n) :
    (s.apply .periodic h u)[i] =
      (∑ j : Fin k, s.weights[j] * v ((i : ℤ) + s.offsets[j])) / h ^ s.derivative :=
  Spec.FinDiff.Stencil.apply_periodic s h u v hv hu i

/-- The pure variant is the in-place one run into a fresh buffer: the result does not depend on
the buffer `dst`.
Proof: routine (`applyInPlace` never reads `dst`). -/
theorem Stencil.applyInPlace_eq_apply {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u dst : ℝ^[n]) : s.applyInPlace bc h u dst = s.apply bc h u :=
  Spec.FinDiff.Stencil.applyInPlace_eq_apply s bc h u dst

/-- At an interior node (all `i + oⱼ` inside `0, …, n - 1`) `apply` reads only grid values, for
every boundary treatment: `(apply s bc h u)[i] = (∑ⱼ wⱼ u_{i + oⱼ}) / h ^ derivative`.
Proof: routine. -/
theorem Stencil.apply_interior {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n]) (i : Fin n) (j : Fin k → Fin n)
    (hj : ∀ l, ((j l : Fin n) : ℤ) = (i : ℤ) + s.offsets[l]) :
    (s.apply bc h u)[i] = (∑ l, s.weights[l] * u[j l]) / h ^ s.derivative :=
  Spec.FinDiff.Stencil.apply_interior s bc h u i j hj

end SciLeanReborn.FinDiff
