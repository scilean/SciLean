module

public import SciLeanReborn.FiniteDifferences.Operators
public import SciLeanReborn.FiniteDifferences.StencilsSpec
public import SciLeanReborn.FiniteDifferences.Internal.Theory.Operators
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Operators
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Axis
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Laplacian
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Poisson
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite differences: grid operators, specification

What the functions of `SciLeanReborn.FiniteDifferences.Operators` compute and what they
guarantee. All statements are at `R := ℝ`. Matrices go through `Tensor.matrixEquiv (K := ℝ)`,
which reads a `ℝ^[n, n]` as a `Matrix (Fin n) (Fin n) ℝ`.

Every statement is proved by a one-line delegation: to `Internal/Theory/Operators.lean` (Mathlib
only) and to `Internal/Spec/Operators.lean`, `Axis.lean`, `Laplacian.lean` and `Poisson.lean`
(the Impl at `ℝ`).
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

/-! ### The matrix and the band data -/

/-- The matrix form is the operator up to the boundary values: `apply s bc h u =
toMatrix s bc h n *ᵥ u + apply s bc h 0`. For `periodic`, `oneSided`, `dirichlet 0 0` and
`neumann 0 0` the second term is `0`.
Proof: routine (the ghost values are affine in `u`). -/
theorem Stencil.apply_eq_toMatrix_mulVec {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n]) :
    s.apply bc h u = s.toMatrix bc h n *ᵥ u + s.apply bc h (0 : ℝ^[n]) :=
  Spec.FinDiff.Stencil.apply_eq_toMatrix_mulVec s bc h u

/-- The band data of a three-point stencil is the matrix (non-periodic, offsets in
`{-1, 0, 1}`): row `i` of `toMatrix` has `lower[i]` at `i - 1`, `diag[i]` at `i`, `upper[i]` at
`i + 1` and zeros elsewhere. Not for `oneSided`, whose shifted rows leave the band.
Proof: routine (read off `toMatrix` and `tridiagonal` from the same coefficients). -/
theorem Stencil.tridiagonal_eq_toMatrix {n : ℕ} (s : Stencil ℝ 3) (bc : Boundary ℝ) (h : ℝ)
    (hbc : bc ≠ .oneSided) (hper : bc ≠ .periodic)
    (hs : ∀ j : Fin 3, -1 ≤ s.offsets[j] ∧ s.offsets[j] ≤ 1) :
    Tensor.matrixEquiv (K := ℝ) (s.toMatrix bc h n) =
      Matrix.of fun i j : Fin n =>
        (if i = j then (s.tridiagonal bc h n).2.1[i] else 0) +
        (if (j : ℕ) + 1 = i then (s.tridiagonal bc h n).1[i] else 0) +
        (if (i : ℕ) + 1 = j then (s.tridiagonal bc h n).2.2[i] else 0) :=
  Spec.FinDiff.Stencil.tridiagonal_eq_toMatrix s bc h hbc hper hs

/-- The periodic band data in the cyclic format of `solveCyclicTridiagonal`: `lower[i]` is added
at the column `i - 1 mod n` and `upper[i]` at `i + 1 mod n`.
Proof: routine. -/
theorem Stencil.tridiagonal_eq_toMatrix_periodic {n : ℕ} [NeZero n] (s : Stencil ℝ 3) (h : ℝ)
    (hs : ∀ j : Fin 3, -1 ≤ s.offsets[j] ∧ s.offsets[j] ≤ 1) :
    Tensor.matrixEquiv (K := ℝ) (s.toMatrix .periodic h n) =
      Matrix.of fun i j : Fin n =>
        (if i = j then (s.tridiagonal .periodic h n).2.1[i] else 0) +
        (if j = (finRotate n).symm i then (s.tridiagonal .periodic h n).1[i] else 0) +
        (if j = finRotate n i then (s.tridiagonal .periodic h n).2.2[i] else 0) :=
  Spec.FinDiff.Stencil.tridiagonal_eq_toMatrix_periodic s h hs

/-! ### The Laplacians -/

/-- The 1D Dirichlet negative Laplacian is symmetric positive definite (`Matrix.PosDef`).
Proof: medium (`-∑ᵢ uᵢ (u_{i-1} - 2 uᵢ + u_{i+1}) = ∑ (uᵢ - u_{i-1})²` with the boundary
terms, summation by parts). -/
theorem laplacian1D_neg_posDef (n : ℕ) (h : ℝ) (hh : 0 < h) :
    (-(Tensor.matrixEquiv (K := ℝ)
      (Stencil.toMatrix (Stencil.secondCentral2 : Stencil ℝ 3) (.dirichlet 0 0) h n))).PosDef :=
  Spec.FinDiff.laplacian1D_neg_posDef n h hh

/-- The eigenvalues of the 1D Dirichlet negative Laplacian are `(4 / h²) sin²(k π / (2 (n + 1)))`
for `k = 1, …, n`, with the eigenvectors `vⱼ = sin(j k π / (n + 1))`.
Proof: medium (the eigenvector identity is a trigonometric sum identity, proved in
`Internal/Theory/Operators.lean`; that these are all eigenvalues would follow by dimension). -/
theorem laplacian1D_eigen (n : ℕ) (h : ℝ) (hh : 0 < h) (k : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (-(Tensor.matrixEquiv (K := ℝ)
        (Stencil.toMatrix (Stencil.secondCentral2 : Stencil ℝ 3) (.dirichlet 0 0) h n))).mulVec v =
        (4 / h ^ 2 * Real.sin (((k : ℕ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) ^ 2) • v :=
  Spec.FinDiff.laplacian1D_eigen n h hh k

/-- The 2D five-point Laplacian is the sum of the two axis operators.
Proof: routine (`laplacian2D` is defined as this sum). -/
theorem laplacian2D_eq {n m : ℕ} (bc : Boundary ℝ) (hx hy : ℝ) (u : ℝ^[n, m]) :
    laplacian2D bc hx hy u =
      (Stencil.secondCentral2 : Stencil ℝ 3).applyAxis 0 bc hx u +
        (Stencil.secondCentral2 : Stencil ℝ 3).applyAxis 1 bc hy u :=
  Spec.FinDiff.laplacian2D_eq bc hx hy u

/-- Along an axis the stencil is applied to each line: for the axis `0` and a column `j`,
`(applyAxis s 0 bc h u)[i, j] = (apply s bc h (u[·, j]))[i]`.
Proof: routine. -/
theorem Stencil.applyAxis_zero {k n m : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (s.applyAxis 0 bc h u)[i, j] =
      (s.apply bc h (Tensor.ofFn fun i' : Fin n => u[i', j]))[i] :=
  Spec.FinDiff.Stencil.applyAxis_zero s bc h u i j

/-- For the axis `1` and a row `i`, `(applyAxis s 1 bc h u)[i, j] = (apply s bc h (u[i, ·]))[j]`.
Proof: routine. -/
theorem Stencil.applyAxis_one {k n m : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (u : ℝ^[n, m]) (i : Fin n) (j : Fin m) :
    (s.applyAxis 1 bc h u)[i, j] =
      (s.apply bc h (Tensor.ofFn fun j' : Fin m => u[i, j']))[j] :=
  Spec.FinDiff.Stencil.applyAxis_one s bc h u i j

/-- The in-place variants ignore the contents of the destination.
Proof: routine. -/
theorem Stencil.applyAxisInPlace_eq {k n m : ℕ} (s : Stencil ℝ k) (axis : Fin 2)
    (bc : Boundary ℝ) (h : ℝ) (u dst : ℝ^[n, m]) :
    s.applyAxisInPlace axis bc h u dst = s.applyAxis axis bc h u :=
  Spec.FinDiff.Stencil.applyAxisInPlace_eq s axis bc h u dst

/-- The in-place 2D Laplacian ignores the contents of the destination.
Proof: routine. -/
theorem laplacian2DInPlace_eq {n m : ℕ} (bc : Boundary ℝ) (hx hy : ℝ) (u dst : ℝ^[n, m]) :
    laplacian2DInPlace bc hx hy u dst = laplacian2D bc hx hy u :=
  Spec.FinDiff.laplacian2DInPlace_eq bc hx hy u dst

/-! ### Constants and consistency -/

/-- Periodic and Neumann operators annihilate constants (and so do the one-sided ones, for a
derivative of order `≥ 1` and `k ≤ n`, so that the stencil fits): if the weights sum to `0` and
`u` is constant, `apply` is `0`.
Proof: routine (every node reads the same value, `∑ wⱼ = 0`). -/
theorem Stencil.apply_const {k n : ℕ} (s : Stencil ℝ k) (bc : Boundary ℝ) (h : ℝ)
    (hw : ∑ j : Fin k, s.weights[j] = 0) (c : ℝ) (u : ℝ^[n]) (hu : ∀ i : Fin n, u[i] = c)
    (hbc : bc = .periodic ∨ bc = .neumann 0 0 ∨ (bc = .oneSided ∧ 1 ≤ s.derivative ∧ k ≤ n))
    (i : Fin n) :
    (s.apply bc h u)[i] = 0 :=
  Spec.FinDiff.Stencil.apply_const s bc h hw c u hu hbc i

/-- The second difference is consistent of order two: for the samples `uᵢ = f (x₀ + i h)` of a
`C⁴` function with `|f⁗| ≤ M`, at every node whose neighbours are grid nodes,
`|laplacian1D bc h u [i] - f'' (x₀ + i h)| ≤ h² M / 12`.
Proof: routine (`Stencil.secondCentral2_applyAt` and the Taylor bound of `Stencils`). -/
theorem laplacian1D_consistent {n : ℕ} (bc : Boundary ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (x₀ h M : ℝ) (hh : 0 < h) (hM : ∀ y, |iteratedDeriv 4 f y| ≤ M) (u : ℝ^[n])
    (hu : ∀ i : Fin n, u[i] = f (x₀ + (i : ℕ) * h)) (i : Fin n) (hi₀ : 1 ≤ (i : ℕ))
    (hi₁ : (i : ℕ) + 1 < n) :
    |(laplacian1D bc h u)[i] - iteratedDeriv 2 f (x₀ + (i : ℕ) * h)| ≤ h ^ 2 * M / 12 :=
  Spec.FinDiff.laplacian1D_consistent bc f hf x₀ h M hh hM u hu i hi₀ hi₁

/-! ### The Poisson problem -/

/-- A result `some u` of `poisson1D` solves `-u'' = f` with the Dirichlet values at the ghost
nodes: `-laplacian1D (.dirichlet left right) h u = f`.
Proof: routine (the band data is the matrix, `toMatrix_mulVec`, and
`LinearAlgebra.solveTridiagonal_spec_real`). -/
theorem poisson1D_spec {n : ℕ} (h : ℝ) (f u : ℝ^[n]) (left right : ℝ)
    (hu : poisson1D h f left right = some u) :
    -laplacian1D (.dirichlet left right) h u = f :=
  Spec.FinDiff.poisson1D_spec h f u left right hu

/-- `poisson1D` succeeds for `h ≠ 0`: the pivots `(i + 2) / ((i + 1) h²)` are nonzero.
Proof: medium (induction on the Thomas sweep). -/
theorem poisson1D_isSome {n : ℕ} (h : ℝ) (hh : h ≠ 0) (f : ℝ^[n]) (left right : ℝ) :
    (poisson1D h f left right).isSome :=
  Spec.FinDiff.poisson1D_isSome h hh f left right

end SciLeanReborn.FinDiff
