/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Stencils
public import SciLean.FiniteDifferences.Internal.Theory.Stencils
public import SciLean.FiniteDifferences.Internal.Theory.Fornberg
public import SciLean.FiniteDifferences.Internal.Spec.Stencils
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Finite differences: stencils, guarantees

What the functions of `SciLean.FiniteDifferences.Stencils` are proved to do. All statements are at
`R := ℝ`.

* **The weights:** `fornberg_moments`, `fornberg_unique`.
* **Accuracy:** `Stencil.uniform_applyAt_poly`, `Stencil.uniform_applyAt_error`.
* **The named stencils:** a closed form for each, such as `Stencil.central2_applyAt`.
* **Grid data:** `Stencil.apply_periodic`, `Stencil.apply_interior`,
  `Stencil.applyInPlace_eq_apply`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

/-! ### Fornberg weights -/

/-- For distinct `nodes` and `m < k`, the weights of `SciLean.FinDiff.fornberg` satisfy the moment
equations that define a formula for the `m`-th derivative: the moment of order `m` is `m!`, and the
other moments below `k` are `0`. -/
-- Proof: Fornberg's recursion preserves the moments, by induction on the nodes.
theorem fornberg_moments {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (hm : m < k)
    (hnodes : ∀ i j : Fin k, nodes[i] = nodes[j] → i = j) (q : Fin k) :
    ∑ j : Fin k, (fornberg nodes x₀ m)[j] * (nodes[j] - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0 :=
  Spec.FinDiff.fornberg_moments nodes x₀ m hm hnodes q

/-- The weights are unique: for distinct nodes, any weights satisfying the moment equations of
`fornberg_moments` are those of `SciLean.FinDiff.fornberg`. -/
-- Proof: the Vandermonde matrix of distinct nodes is invertible
-- (`Matrix.det_vandermonde_ne_zero_iff`).
theorem fornberg_unique {k : ℕ} (nodes : ℝ^[k]) (x₀ : ℝ) (m : ℕ) (hm : m < k)
    (hnodes : ∀ i j : Fin k, nodes[i] = nodes[j] → i = j) (w : ℝ^[k])
    (hw : ∀ q : Fin k, ∑ j : Fin k, w[j] * (nodes[j] - x₀) ^ (q : ℕ) =
      if (q : ℕ) = m then (m.factorial : ℝ) else 0) :
    w = fornberg nodes x₀ m :=
  Spec.FinDiff.fornberg_unique nodes x₀ m hm hnodes w hw

/-! ### Exactness and truncation error -/

/-- A stencil from `SciLean.FinDiff.Stencil.uniform` on distinct offsets is exact on polynomials of
degree less than `k`, for any nonzero step. -/
-- Proof: `fornberg_moments` and the Taylor expansion of the polynomial.
theorem Stencil.uniform_applyAt_poly {k : ℕ} (offsets : Vector ℤ k) (m : ℕ)
    (hoff : ∀ i j : Fin k, offsets[i] = offsets[j] → i = j) (p : Polynomial ℝ)
    (hp : p.natDegree < k) (x h : ℝ) (hh : h ≠ 0) :
    (Stencil.uniform offsets m).applyAt (fun y => p.eval y) x h =
      iteratedDeriv m (fun y => p.eval y) x :=
  Spec.FinDiff.Stencil.uniform_applyAt_poly offsets m hoff p hp x h hh

/-- The error bound of a stencil from `SciLean.FinDiff.Stencil.uniform`: for `m < k`, $h > 0$ and a
`C ᵏ` function whose `k`-th derivative is at most `M` on the whole interval the stencil reaches, the
error is at most $(∑_j |w_j| |o_j|^k / k!) h^{k - m} M$. -/
-- Proof: `taylor_mean_remainder_bound` for each node, and `uniform_applyAt_poly` for the Taylor
-- polynomial.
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

/-- `SciLean.FinDiff.Stencil.forward1` is the textbook forward difference. -/
theorem Stencil.forward1_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.forward1.applyAt f x h = (f (x + h) - f x) / h :=
  Spec.FinDiff.Stencil.forward1_applyAt f x h hh

/-- `SciLean.FinDiff.Stencil.backward1` is the textbook backward difference. -/
theorem Stencil.backward1_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.backward1.applyAt f x h = (f x - f (x - h)) / h :=
  Spec.FinDiff.Stencil.backward1_applyAt f x h hh

/-- `SciLean.FinDiff.Stencil.forward2` is the textbook three-point forward difference. -/
theorem Stencil.forward2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.forward2.applyAt f x h = (-3 * f x + 4 * f (x + h) - f (x + 2 * h)) / (2 * h) :=
  Spec.FinDiff.Stencil.forward2_applyAt f x h hh

/-- `SciLean.FinDiff.Stencil.backward2` is the textbook three-point backward difference. -/
theorem Stencil.backward2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.backward2.applyAt f x h = (3 * f x - 4 * f (x - h) + f (x - 2 * h)) / (2 * h) :=
  Spec.FinDiff.Stencil.backward2_applyAt f x h hh

/-- `SciLean.FinDiff.Stencil.central2` is the textbook central difference. -/
theorem Stencil.central2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.central2.applyAt f x h = (f (x + h) - f (x - h)) / (2 * h) :=
  Spec.FinDiff.Stencil.central2_applyAt f x h hh

/-- `SciLean.FinDiff.Stencil.central4` is the textbook fourth-order central difference. -/
theorem Stencil.central4_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.central4.applyAt f x h =
      (f (x - 2 * h) - 8 * f (x - h) + 8 * f (x + h) - f (x + 2 * h)) / (12 * h) :=
  Spec.FinDiff.Stencil.central4_applyAt f x h hh

/-- `SciLean.FinDiff.Stencil.secondCentral2` is the textbook second difference. -/
theorem Stencil.secondCentral2_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.secondCentral2.applyAt f x h = (f (x - h) - 2 * f x + f (x + h)) / h ^ 2 :=
  Spec.FinDiff.Stencil.secondCentral2_applyAt f x h hh

/-- `SciLean.FinDiff.Stencil.secondCentral4` is the textbook fourth-order second difference. -/
theorem Stencil.secondCentral4_applyAt (f : ℝ → ℝ) (x h : ℝ) (hh : h ≠ 0) :
    Stencil.secondCentral4.applyAt f x h =
      (-f (x - 2 * h) + 16 * f (x - h) - 30 * f x + 16 * f (x + h) - f (x + 2 * h)) /
        (12 * h ^ 2) :=
  Spec.FinDiff.Stencil.secondCentral4_applyAt f x h hh

/-! ### Grid data -/

/-- With periodic boundaries, `SciLean.FinDiff.Stencil.apply` is the stencil sum on the periodic
extension of the data, for any stencil and grid size. -/
theorem Stencil.apply_periodic {k n : ℕ} (s : Stencil ℝ k) (h : ℝ) (u : ℝ^[n]) (v : ℤ → ℝ)
    (hv : ∀ i : ℤ, v (i + n) = v i) (hu : ∀ i : Fin n, u[i] = v i) (i : Fin n) :
    (s.apply .periodic h u)[i] =
      (∑ j : Fin k, s.weights[j] * v ((i : ℤ) + s.offsets[j])) / h ^ s.derivative :=
  Spec.FinDiff.Stencil.apply_periodic s h u v hv hu i

/-- `SciLean.FinDiff.Stencil.applyInPlace` gives the same result as
`SciLean.FinDiff.Stencil.apply`, whatever the buffer holds. -/
theorem Stencil.applyInPlace_eq_apply {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u dst : ℝ^[n]) : s.applyInPlace bc h u dst = s.apply bc h u :=
  Spec.FinDiff.Stencil.applyInPlace_eq_apply s bc h u dst

/-- At a node whose whole stencil lies on the grid, `SciLean.FinDiff.Stencil.apply` is the plain
stencil sum, for every boundary treatment. -/
theorem Stencil.apply_interior {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n]) (i : Fin n) (j : Fin k → Fin n)
    (hj : ∀ l, ((j l : Fin n) : ℤ) = (i : ℤ) + s.offsets[l]) :
    (s.apply bc h u)[i] = (∑ l, s.weights[l] * u[j l]) / h ^ s.derivative :=
  Spec.FinDiff.Stencil.apply_interior s bc h u i j hj

end SciLean.FinDiff
