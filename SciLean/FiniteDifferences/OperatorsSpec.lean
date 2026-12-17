/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.FiniteDifferences.Operators
public import SciLean.FiniteDifferences.StencilsSpec
public import SciLean.FiniteDifferences.Internal.Theory.Operators
public import SciLean.FiniteDifferences.Internal.Spec.Operators
public import SciLean.FiniteDifferences.Internal.Spec.Axis
public import SciLean.FiniteDifferences.Internal.Spec.Laplacian
public import SciLean.FiniteDifferences.Internal.Spec.Poisson
public import SciLean.FiniteDifferences.Internal.Spec.Periodic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite differences: grid operators, guarantees

What the functions of `SciLean.FiniteDifferences.Operators` are proved to do.

* **Matrix and band data:** `Stencil.apply_eq_toMatrix_mulVec`, `Stencil.tridiagonal_eq_toMatrix`,
  `Stencil.tridiagonal_eq_toMatrix_periodic`.
* **The Laplacians:** `laplacian1D_neg_posDef`, `laplacian1D_eigen`, `laplacian2D_eq`,
  `laplacian1D_consistent`.
* **Axes:** `Stencil.applyAxis_zero`, `Stencil.applyAxis_one`.
* **Constants:** `Stencil.apply_const`.
* **The Poisson problem:** `poisson1D_spec`, `poisson1D_isSome`.
* **Periodic grids:** `laplacian1D_periodic_symm`, `laplacian1D_consistent_periodic`,
  `laplacian1D_periodic_ground_state_transform`, `laplacian1D_periodic_form_ge`,
  `laplacian1D_periodic_form_le`.

All statements are at `R := ℝ`. Matrices go through `Tensor.matrixEquiv (K := ℝ)`, which reads a
`ℝ^[n, n]` as a Mathlib `Matrix`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

/-! ### The matrix and the band data -/

/-- `SciLean.FinDiff.Stencil.toMatrix` is the linear part of the operator: applying the stencil is
multiplying by the matrix, plus the operator's value at `0`, which comes from the boundary values
and is `0` for `periodic`, `oneSided`, `dirichlet 0 0` and `neumann 0 0`. -/
-- Proof: the ghost values are affine in `u`.
theorem Stencil.apply_eq_toMatrix_mulVec {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n]) :
    s.apply bc h u = s.toMatrix bc h n *ᵥ u + s.apply bc h (0 : ℝ^[n]) :=
  Spec.FinDiff.Stencil.apply_eq_toMatrix_mulVec s bc h u

/-- The bands of `SciLean.FinDiff.Stencil.tridiagonal` are exactly the matrix of
`SciLean.FinDiff.Stencil.toMatrix`, for a stencil with offsets in `-1, 0, 1`. This excludes
`oneSided`, whose first and last rows may leave the band, and `periodic`, which has the next
theorem. -/
theorem Stencil.tridiagonal_eq_toMatrix {n : ℕ} (s : Stencil ℝ 3) (bc : Boundary ℝ) (h : ℝ)
    (hbc : bc ≠ .oneSided) (hper : bc ≠ .periodic)
    (hs : ∀ j : Fin 3, -1 ≤ s.offsets[j] ∧ s.offsets[j] ≤ 1) :
    Tensor.matrixEquiv (K := ℝ) (s.toMatrix bc h n) =
      Matrix.of fun i j : Fin n =>
        (if i = j then (s.tridiagonal bc h n).2.1[i] else 0) +
        (if (j : ℕ) + 1 = i then (s.tridiagonal bc h n).1[i] else 0) +
        (if (i : ℕ) + 1 = j then (s.tridiagonal bc h n).2.2[i] else 0) :=
  Spec.FinDiff.Stencil.tridiagonal_eq_toMatrix s bc h hbc hper hs

/-- With `periodic`, the bands of `SciLean.FinDiff.Stencil.tridiagonal` are exactly the matrix, in
the cyclic format of `SciLean.LinearAlgebra.solveCyclicTridiagonal`. Entries that fall on the same
column, as on a small grid, add up. -/
theorem Stencil.tridiagonal_eq_toMatrix_periodic {n : ℕ} [NeZero n] (s : Stencil ℝ 3) (h : ℝ)
    (hs : ∀ j : Fin 3, -1 ≤ s.offsets[j] ∧ s.offsets[j] ≤ 1) :
    Tensor.matrixEquiv (K := ℝ) (s.toMatrix .periodic h n) =
      Matrix.of fun i j : Fin n =>
        (if i = j then (s.tridiagonal .periodic h n).2.1[i] else 0) +
        (if j = (finRotate n).symm i then (s.tridiagonal .periodic h n).1[i] else 0) +
        (if j = finRotate n i then (s.tridiagonal .periodic h n).2.2[i] else 0) :=
  Spec.FinDiff.Stencil.tridiagonal_eq_toMatrix_periodic s h hs

/-! ### The Laplacians -/

/-- The negative of the 1D Dirichlet Laplacian is symmetric positive definite, for $h > 0$. So
`SciLean.LinearAlgebra.cg` applies to it. -/
-- Proof: `-∑ᵢ uᵢ (u_{i-1} - 2 uᵢ + u_{i+1}) = ∑ (uᵢ - u_{i-1})²` with the boundary terms, by
-- summation by parts.
theorem laplacian1D_neg_posDef (n : ℕ) (h : ℝ) (hh : 0 < h) :
    (-(Tensor.matrixEquiv (K := ℝ)
      (Stencil.toMatrix (Stencil.secondCentral2 : Stencil ℝ 3) (.dirichlet 0 0) h n))).PosDef :=
  Spec.FinDiff.laplacian1D_neg_posDef n h hh

/-- For each $k = 1, …, n$, the 1D Dirichlet negative Laplacian has the eigenvalue
$(4 / h^2) \sin^2(k π / (2 (n + 1)))$. The statement only claims that an eigenvector exists; its
entry $j = 0, …, n - 1$ is $\sin((j + 1) k π / (n + 1))$. -/
-- Proof: the eigenvector identity is a trigonometric sum identity. That these are all the
-- eigenvalues would follow by dimension.
theorem laplacian1D_eigen (n : ℕ) (h : ℝ) (hh : 0 < h) (k : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (-(Tensor.matrixEquiv (K := ℝ)
        (Stencil.toMatrix (Stencil.secondCentral2 : Stencil ℝ 3) (.dirichlet 0 0) h n))).mulVec v =
        (4 / h ^ 2 * Real.sin (((k : ℕ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2) • v :=
  Spec.FinDiff.laplacian1D_eigen n h hh k

/-- `SciLean.FinDiff.laplacian2D` is the sum of the second differences along the two axes. -/
theorem laplacian2D_eq {n m : ℕ} (bc : Boundary ℝ) (hx hy : ℝ) (u : ℝ^[n, m]) :
    laplacian2D bc hx hy u =
      (Stencil.secondCentral2 : Stencil ℝ 3).applyAxis 0 bc hx u +
        (Stencil.secondCentral2 : Stencil ℝ 3).applyAxis 1 bc hy u :=
  Spec.FinDiff.laplacian2D_eq bc hx hy u

/-- `SciLean.FinDiff.Stencil.applyAxis` along the axis `0` applies the stencil to each column. -/
theorem Stencil.applyAxis_zero {k n m : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (s.applyAxis 0 bc h u)[i, j] =
      (s.apply bc h (Tensor.ofFn fun i' : Fin n => u[i', j]))[i] :=
  Spec.FinDiff.Stencil.applyAxis_zero s bc h u i j

/-- `SciLean.FinDiff.Stencil.applyAxis` along the axis `1` applies the stencil to each row. -/
theorem Stencil.applyAxis_one {k n m : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (s.applyAxis 1 bc h u)[i, j] =
      (s.apply bc h (Tensor.ofFn fun j' : Fin m => u[i, j']))[j] :=
  Spec.FinDiff.Stencil.applyAxis_one s bc h u i j

/-- `SciLean.FinDiff.Stencil.applyAxisInPlace` gives the same result as
`SciLean.FinDiff.Stencil.applyAxis`, whatever the buffer holds. -/
theorem Stencil.applyAxisInPlace_eq {k n m : ℕ} (s : Stencil ℝ k) (axis : Fin 2)
    (bc : Boundary ℝ) (h : ℝ) (u dst : ℝ^[n, m]) :
    s.applyAxisInPlace axis bc h u dst = s.applyAxis axis bc h u :=
  Spec.FinDiff.Stencil.applyAxisInPlace_eq s axis bc h u dst

/-- `SciLean.FinDiff.laplacian2DInPlace` gives the same result as `SciLean.FinDiff.laplacian2D`,
whatever the buffer holds. -/
theorem laplacian2DInPlace_eq {n m : ℕ} (bc : Boundary ℝ) (hx hy : ℝ) (u dst : ℝ^[n, m]) :
    laplacian2DInPlace bc hx hy u dst = laplacian2D bc hx hy u :=
  Spec.FinDiff.laplacian2DInPlace_eq bc hx hy u dst

/-! ### Constants and consistency -/

/-- If the weights sum to `0`, the operator gives `0` on constant data, for `periodic` and
`neumann 0 0`, and for `oneSided` with a derivative of order at least `1` and a stencil that fits
the grid. -/
theorem Stencil.apply_const {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (hw : ∑ j : Fin k, s.weights[j] = 0) (c : ℝ) (u : ℝ^[n]) (hu : ∀ i : Fin n, u[i] = c)
    (hbc : bc = .periodic ∨ bc = .neumann 0 0 ∨ (bc = .oneSided ∧ 1 ≤ s.derivative ∧ k ≤ n))
    (i : Fin n) :
    (s.apply bc h u)[i] = 0 :=
  Spec.FinDiff.Stencil.apply_const s bc h hw c u hu hbc i

/-- `SciLean.FinDiff.laplacian1D` is second order: on samples of a `C⁴` function whose fourth
derivative is at most `M`, the error at a node with both neighbours on the grid is at most
$h^2 M / 12$. Nothing is claimed at the end nodes. -/
-- Proof: `Stencil.secondCentral2_applyAt` and the Taylor bound of `Stencils`.
theorem laplacian1D_consistent {n : ℕ} (bc : Boundary ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (x₀ h M : ℝ) (hh : 0 < h) (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = f (x₀ + (i : ℕ) * h)) (i : Fin n) (hi₀ : 1 ≤ (i : ℕ))
    (hi₁ : (i : ℕ) + 1 < n) :
    |(laplacian1D bc h u)[i] - iteratedDeriv 2 f (x₀ + (i : ℕ) * h)| ≤ h ^ 2 * M / 12 :=
  Spec.FinDiff.laplacian1D_consistent bc f hf x₀ h M hh hM u hu i hi₀ hi₁

/-! ### The Poisson problem -/

/-- A result `some u` of `SciLean.FinDiff.poisson1D` solves the discrete problem exactly:
`-laplacian1D (.dirichlet left right) h u = f`. -/
theorem poisson1D_spec {n : ℕ} (h : ℝ) (f u : ℝ^[n]) (left right : ℝ)
    (hu : poisson1D h f left right = some u) :
    -laplacian1D (.dirichlet left right) h u = f :=
  Spec.FinDiff.poisson1D_spec h f u left right hu

/-- `SciLean.FinDiff.poisson1D` returns `some` for every $h ≠ 0$. -/
-- Proof: induction on the Thomas sweep; the pivots are `(i + 2) / ((i + 1) h²)`, which are nonzero.
theorem poisson1D_isSome {n : ℕ} (h : ℝ) (hh : h ≠ 0) (f : ℝ^[n]) (left right : ℝ) :
    (poisson1D h f left right).isSome :=
  Spec.FinDiff.poisson1D_isSome h hh f left right

/-! ### Periodic grids -/

/-- With periodic boundaries, `SciLean.FinDiff.laplacian1D` is symmetric: moving it from one grid
function to the other in a sum over the nodes leaves the sum unchanged (summation by parts), for
every grid size and spacing. -/
-- Proof: reindex the sum modulo `n` with `Stencil.apply_periodic`; the two neighbour terms swap.
theorem laplacian1D_periodic_symm {n : ℕ} (h : ℝ) (u v : ℝ^[n]) :
    ∑ i : Fin n, v[i] * (laplacian1D .periodic h u)[i] =
      ∑ i : Fin n, (laplacian1D .periodic h v)[i] * u[i] :=
  Spec.FinDiff.laplacian1D_periodic_symm h u v

/-- With periodic boundaries, the bound of `laplacian1D_consistent` holds at every node, the end
nodes included, for samples of a `C⁴` function whose period is the grid length $n h$. -/
-- Proof: reindex modulo `n` with `Stencil.apply_periodic`, then the Taylor bound behind
-- `laplacian1D_consistent`.
theorem laplacian1D_consistent_periodic {n : ℕ} (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (x₀ h M : ℝ) (hh : 0 < h) (hfp : Function.Periodic f (n * h))
    (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = f (x₀ + (i : ℕ) * h)) (i : Fin n) :
    |(laplacian1D .periodic h u)[i] - iteratedDeriv 2 f (x₀ + (i : ℕ) * h)| ≤
      h ^ 2 * M / 12 :=
  Spec.FinDiff.laplacian1D_consistent_periodic f hf x₀ h M hh hfp hM u hu i

/-- The ground-state transform. For a grid function $φ$ with positive entries, the quadratic form of
the negative periodic second difference $A = -Δ_h$ on any grid function $u$ is the form weighted by
the local energy $(Aφ)_i / φ_i$, plus a sum of squares of the jumps of $w = u / φ$ between
neighbouring nodes. The nodes are taken modulo `n` (the next node of the last one is the first).
It holds for every grid size $n ≥ 1$ and every spacing; see `SciLean.FinDiff.laplacian1D`. -/
-- Proof: expand both sides with `Stencil.apply_periodic`. The left side is
-- `(2 * ∑ u[i] ^ 2 - 2 * ∑ u[i] * u[i+1]) / h ^ 2` after reindexing modulo `n`. On the right,
-- `φ[i] * φ[i+1] * (w (i+1) - w i) ^ 2 =
--   u[i+1] ^ 2 * φ[i] / φ[i+1] - 2 * u[i] * u[i+1] + u[i] ^ 2 * φ[i+1] / φ[i]`;
-- summed over `i`, the first term is `∑ u[i] ^ 2 * φ[i-1] / φ[i]` (reindex), so with the third the
-- right side is `(2 * ∑ u[i] ^ 2 - 2 * ∑ u[i] * u[i+1]) / h ^ 2` again (`φ[i] > 0`).
theorem laplacian1D_periodic_ground_state_transform {n : ℕ} [NeZero n] (h : ℝ) (φ u : ℝ^[n])
    (hφ : ∀ i : Fin n, 0 < φ[i]) :
    let w : Fin n → ℝ := fun i => u[i] / φ[i]
    ∑ i : Fin n, u[i] * -(laplacian1D .periodic h u)[i] =
      ∑ i : Fin n, -(laplacian1D .periodic h φ)[i] / φ[i] * u[i] ^ 2 +
        1 / h ^ 2 * ∑ i : Fin n, φ[i] * φ[i + 1] * (w (i + 1) - w i) ^ 2 :=
  Spec.FinDiff.laplacian1D_periodic_ground_state_transform h φ u hφ

/-- A lower bound for the form of $H = -Δ_h / 2 + \mathrm{diag}(d)$ with periodic boundaries
(`SciLean.FinDiff.laplacian1D`): if some grid function $φ$ with positive entries has local energy
$(Hφ)_i / φ_i$ at least $c$ at every node, then $⟨u, Hu⟩ ≥ c ⟨u, u⟩$ for every grid function $u$.
The bound `c` can be the least local energy of $φ$. -/
-- Proof: `laplacian1D_periodic_ground_state_transform`, halved, with the added diagonal term
-- `d[i] * u[i] ^ 2` on both sides; the sum of squared jumps is nonnegative since `φ[i] > 0`.
theorem laplacian1D_periodic_form_ge {n : ℕ} (h : ℝ) (d φ u : ℝ^[n]) (c : ℝ)
    (hφ : ∀ i : Fin n, 0 < φ[i])
    (hc : ∀ i : Fin n, c ≤ (-(laplacian1D .periodic h φ)[i] / 2 + d[i] * φ[i]) / φ[i]) :
    c * ∑ i : Fin n, u[i] ^ 2 ≤
      ∑ i : Fin n, u[i] * (-(laplacian1D .periodic h u)[i] / 2 + d[i] * u[i]) :=
  Spec.FinDiff.laplacian1D_periodic_form_ge h d φ u c hφ hc

/-- An upper bound for the form of $H = -Δ_h / 2 + \mathrm{diag}(d)$ on its own positive grid
function: if the local energy $(Hφ)_i / φ_i$ is at most $c$ at every node, then
$⟨φ, Hφ⟩ ≤ c ⟨φ, φ⟩$. -/
-- Proof: `φ[i] * (H φ)[i] = φ[i] ^ 2 * ((H φ)[i] / φ[i])` since `φ[i] > 0`; sum the node bounds.
theorem laplacian1D_periodic_form_le {n : ℕ} (h : ℝ) (d φ : ℝ^[n]) (c : ℝ)
    (hφ : ∀ i : Fin n, 0 < φ[i])
    (hc : ∀ i : Fin n, (-(laplacian1D .periodic h φ)[i] / 2 + d[i] * φ[i]) / φ[i] ≤ c) :
    ∑ i : Fin n, φ[i] * (-(laplacian1D .periodic h φ)[i] / 2 + d[i] * φ[i]) ≤
      c * ∑ i : Fin n, φ[i] ^ 2 :=
  Spec.FinDiff.laplacian1D_periodic_form_le h d φ c hφ hc

end SciLean.FinDiff
