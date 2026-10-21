import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check
import SciLeanReborn.LinearAlgebra.Internal.Spec.Tridiagonal
import SciLeanReborn.LinearAlgebra.Internal.Impl.SVD

/-!
# LinearAlgebra tests

`LU.factor`, `LU.solve`, `Cholesky.factor`, `Cholesky.solve` (and `solveLower`, `solveUpper`
through it), `Tridiagonal.solve`, `Tridiagonal.solveCyclic`, the Householder QR (`QR.factor`,
`QR.r`, `QR.applyQT`, `QR.applyQ`, `QR.q`), `QR.lstsq`, `givens`, `hessenberg`, `Schur.eigenvalues`,
`schur`, the QR algorithm kernels `Schur.lanv2`, `Schur.francisStep`, the kernels of one-sided
Jacobi `SVD.colDots`, `SVD.skip`, `SVD.rotation`, `SVD.rotateCols`, `SVD.pair`, `SVD.sweep`,
`SVD.iterate` and `svd` itself, the Arnoldi process `arnoldi` and the Lanczos recurrence `lanczos`
and `lanczosCoeffs`, and the Ritz blocks and values (`Arnoldi.ritzBlock`, `LanczosCoeffs.ritzBlock`,
`Arnoldi.ritzValues`, `LanczosCoeffs.ritzValues`) of `SciLeanReborn.Impl.LinearAlgebra` at `Float`.

The base entry points `LinearAlgebra.LU.factor`, `LU.solve`, `LU.lower`, `LU.upper`, `LU.det`,
`LU.rowPerm`, `solveUpperTriangular`, `solveLowerTriangular`, `Cholesky.factor`, `Cholesky.solve`,
`solveTridiagonal`, `solveCyclicTridiagonal`, `QR.factor`, `QR.r`, `QR.applyQT`, `QR.applyQ`,
`QR.q`, `lstsq`, `givens`, `hessenberg`, `schur`, `Schur.eigenvalues`, `svd`, `SVD.truncate` and
`lstsqMinNorm`, `arnoldi`, `lanczos` and `lanczosCoeffs` (which delegate to the above) are tested
on the same systems by `runBase`, which
also checks `Examples.luSolve`, `Examples.tridiagonal`, `Examples.cholesky`, `Examples.qr`,
`Examples.lineFit`, `Examples.schur`, `Examples.schurEigenvalues`, `Examples.svd` and
`Examples.lineFitMinNorm`, `Examples.ritzValues`. Phases 2 to 6 are fully tested: LU, Cholesky,
triangular and tridiagonal solves; Householder QR, Givens rotations and full-rank least squares;
the Hessenberg reduction, `schur` (with its kernels) and `Schur.eigenvalues`; Phase 5: `svd` (with
its kernels), `SVD.truncate` and `lstsqMinNorm`; Phase 6: `arnoldi`, `lanczos`, `lanczosCoeffs`,
the Ritz blocks and the Ritz values (`checkArnoldiWith`, `checkLanczosWith`, `checkRitzWith`). The
theorems of the base entry points have no runtime content. Phase 7 is fully tested: the
preconditioned conjugate gradients `cgInPlace` and `cg` on the Impl and the base names
(`checkCGWith`, `checkCGPure`, `Examples.cgLaplacian`), against `scipy.sparse.linalg.cg` (SciPy
1.16.2) and the NumPy model `cg_model` of exactly this recurrence in `reference/plan_values.py`
(statuses, `iterations`, `matvecs = iterations + 2`); the kernels of one GMRES cycle
(`GMRES.start`, `GMRES.cycle` with `GMRES.step`, `GMRES.applyRotations` and `GMRES.rotate`,
`GMRES.backSolve`, `GMRES.combine`; `checkGMRESCycle`) against the NumPy model `gmres_cycle_model`;
and restarted GMRES `gmresInPlace` and `gmres` (`checkGMRESWith`, `checkGMRESPure`,
`Examples.gmresConvection`) against `scipy.sparse.linalg.gmres` (compared by `x` only,
unpreconditioned: SciPy's `maxiter` counts restart cycles and its `M` is a left preconditioner) and
the NumPy model `gmres_model` (statuses, `iterations`, cycles, `matvecs = iterations + cycles +
1`). SciPy reports no iteration count for `cg` and `gmres` (the callback counts them: 8 and 21 for
the two 50×50 CG cases, 27 and 32 for the two GMRES ones, as in the models). No test may call an
entry point whose body is still `sorry`: compiled `sorry` panics.

Reference: `numpy.linalg.solve`, `numpy.linalg.det` and `numpy.linalg.lstsq` (NumPy 2.3.3) and
`scipy.linalg.lu`, `scipy.linalg.solve_triangular`, `scipy.linalg.cholesky`,
`scipy.linalg.cho_solve` and `scipy.linalg.qr` (`mode='raw'`, full and `'economic'`) (SciPy
1.16.2), `numpy.linalg.eigvals` and `scipy.linalg.hessenberg`, `scipy.linalg.schur`,
`reference/plan_values.py`. SciPy has no fixed-`k` Arnoldi or Lanczos (`scipy.sparse.linalg.eigs`
and `eigsh` call ARPACK, which restarts and reorthogonalizes), so the Phase 6 references are the
NumPy 2.3.3 models of the same recurrences in `reference/plan_values.py` (`arnoldi_model`,
`lanczos_model`) and `numpy.linalg.eigvals`/`eigvalsh` of the Ritz blocks. The `linalg.lu`,
`linalg.qr`, `linalg.eigen`, `linalg.svd`, `linalg.eigen-iterative` and `linalg.iterative`
benchmarks (`bench/problems/linalg.lu.json`, `linalg.qr.json`, `linalg.eigen.json`,
`linalg.svd.json`, `linalg.eigen-iterative.json`, `linalg.iterative.json`) use NumPy 2.3.3 and SciPy
1.16.2 as well; the last two run 60 Lanczos steps and the Ritz values on the 1D Laplacian of size
2000, and conjugate gradients (`rtol = 1e-10`, 500 iterations to the exact solution) on the 1D
Laplacian of size 1000 with `b = 1`.

* `[[0,2,1],[1,1,1],[2,1,3]] x = [1,2,3]` needs pivoting (zero leading entry); NumPy gives
  `[1.6666666666666667, 0.6666666666666666, -0.3333333333333333]`.
* `[[0,1],[1,0]] x = [3,5]` gives `[5, 3]`.

* `scipy.linalg.cholesky(A, lower=True)` (SciPy 1.16.2) of `[[4,2,2],[2,5,3],[2,3,6]]` (`Examples.cholesky`)
  gives `L = [[2,0,0],[1,2,0],[1,1,2]]` (exact in `Float`, tolerance `1e-15`). For the symmetric
  strictly diagonally dominant 50×50 matrix (60 on the diagonal, `(((7 (i + j) + i j) % 11) - 5) / 10`
  off it) the sum of `L` is `388.75966547384655` and its trace `387.1805807010493` (relative `1e-10`),
  and `max |L Lᵀ - A|` is checked at `1e-12` (SciPy: `1.4e-14`). The indefinite `[[1,2],[2,1]]`, the
  zero matrix and `[[-1,0],[0,1]]` raise `LinAlgError`; ours give `none`.
  `scipy.linalg.cho_solve` with `b = [1,2,3]` gives `x = [-3/64, 5/32, 7/16]` (exact in `Float`,
  tolerance `1e-14`) for the 3×3 matrix; for the 50×50 matrix with `b_i = i - 20` the sum of `x` is
  `3.717165360356095` (relative `1e-10`) and the residual is checked at `1e-12` (SciPy: `1.1e-14`).

* `scipy.linalg.lu` of the first matrix gives `A = P L U` with `L = [[1,0,0],[0,1,0],[.5,.25,1]]`
  and `U = [[2,1,3],[0,2,1],[0,0,-.75]]`; our row map is `perm = [2, 0, 1]` (`P_ours = Pᵀ`), so
  `LU.lower f` and `LU.upper f` are compared entry by entry with these `L` and `U`.

* `numpy.linalg.det` gives `-2.9999999999999996` (exact `-3`) for the first matrix, `-1` for
  `[[0,1],[1,0]]`, `4` for `[[4]]` and `8.092699806830437e88` for the 50×50 matrix (`slogdet`:
  sign `1`, `log |det| = 204.71845058036087`); `LU.det` is compared with relative tolerance
  `1e-12` (`1e-10` for the 50×50 matrix, whose `det` is a product of 50 pivots).

* `scipy.linalg.solve_triangular(L, b, lower=True)` (with and without `unit_diagonal=True`) on a 3×3
  and a 4×4 system gives the values quoted at the tests in `runBase`; the entries above the
  diagonal (and on it for the unit variant) of the matrices passed to `solveLowerTriangular` are
  garbage (`99`), which must not be read. A 50×50 lower triangular system is checked by its
  residual and by the sum of the solution.

* Householder QR: `scipy.linalg.qr(A, mode='raw')` (SciPy 1.16.2) gives the LAPACK `geqrf` output
  (`qr` with `R` on and above the diagonal and `v` below, `tau`), `mode='economic'` gives `R`. The
  `dlarfg` convention (`β = -sign(α) ‖·‖`, `τ = 0` for a column that is zero below the diagonal) is
  the one of `QR.factor`, so the signs agree. Cases: `Examples.qr` (4×3: `tau = [1.5, 1,
  1.227431845914922]`), the classical 3×3 `[[12,-51,4],[6,167,-68],[-4,24,-41]]` (`tau = [1.857…,
  1.994…, 0]`: the last column has an empty subcolumn), the wide 2×3 `[[1,2,3],[4,5,6]]` (`tau =
  [1.2425…, 0]` and `τ₂ = 0` in ours, `R` upper trapezoidal), `[[2,1],[0,3],[0,4]]` (`τ₀ = 0`,
  `R₀₀ = 2`, `τ₁ = 1.6`, `R₁₁ = -5`, `qr[2,1] = 0.5`), and the 50×30 matrix `((37 i + 91 j + 17 i j
  + 5 i² j) % 101 - 50) / 50` (full rank, condition number 7.44): sum of `qr` `-5.737688341863776`,
  sum of `|qr|` `432.26498620839163`, sum of `tau` `33.94569283158793`, sum of `R`
  `0.7237394572413329`, sum of `|R|` `304.8515239472807`, trace of `R` `-10.692194350037456`,
  `‖R‖_F = ‖A‖_F = 22.265875235435953`, and some entries. The small cases are compared entry by
  entry at absolute tolerance `1e-14` (`1e-12` for the 3×3, entries up to 175), the 50×30 values
  at relative `1e-10` (`1e-9` for the small entries `qr[49,29]` and `qr[10,3]`; absolute `4.3e-8` and
  `3.1e-8` for the two sums that cancel to `O(1)` against terms summing to `≈ 400`).

* The implicit `Q`: `Q_full.T @ b` and `Q_full @ b` for the full `Q` of `scipy.linalg.qr(A)` (SciPy
  1.16.2) and the thin `Q` of `mode='economic'`, on `Examples.qr` with `b = [1, 2, 3, 4]` (`Qᵀ b =
  [-5, -2.236…, -6.7e-16, -4.4e-16]`), the wide 2×3 matrix with `b = [1, -2]`, `[[2,1],[0,3],[0,4]]`
  with `b = [1, 2, 3]` (`Qᵀ b = [1, -3.6, 0.2]`) and the 50×30 matrix with `b_i = i - 20`
  (`‖b‖ = 106.88779163215975`; sums and entries of `Qᵀ b`, `Q b` and the thin `Q`). The values are
  compared at absolute `1e-13` (the small cases) or relative `1e-10` (the 50×30 sums; absolute
  `1.8e-8` for the sum of the thin `Q`, which is 1.51 against `Σ|Q| = 172.9`). The identities
  `max |Q R - A|`, `max |Qᵀ Q - I|`, the two round trips and `|‖Qᵀ b‖ - ‖b‖|` are checked at
  `1e-12` (the small cases) and `1e-13` (`Q R - A`, `Qᵀ Q - I`) or `1e-12` (round trips, norm) for
  the 50×30 case. The wide matrix has a zero third column in our thin `Q`, checked exactly.

* Givens rotations: closed forms (`(3, 4) → (0.6, 0.8)`, `(-3, 4) → (-0.6, 0.8)`, `(0, 0) → (1, 0)`,
  `(0, -2) → (0, -1)`, `(-5, 0) → (-1, 0)`, `(±1e300, 1e300)` and `(1e-300, 1e-300)` →
  `(±√½, √½)` with `a² + b²` over- or underflowing), at absolute `1e-15`; and on Pythagorean pairs
  `c² + s² = 1` (`1e-15`), `c a + s b` equal to the hypotenuse (relative `2e-15`),
  `-s a + c b = 0` (`1e-15` times the hypotenuse).

* Least squares by QR: `numpy.linalg.lstsq` (NumPy 2.3.3) on a line fit (`Examples.lineFit`, exact
  answer `(0.9, 0.9)`, absolute `1e-14`), on a 50×10 problem (`A[i, j] = (((13 i + 29 j + 7 i j + 3
  i²) % 31) - 15) / 15`, `b_i = (((5 i + 3) % 17) - 8) / 4`, condition number 2.62: `x` entry by
  entry at absolute `1e-12`, its sum at relative `1e-10`, `‖A x - b‖ = 8.106089974653637` at
  relative `1e-12`, and `max |Aᵀ (A x - b)| ≤ 1e-12`, NumPy gets `9.7e-15`) and on the pivoting 3×3
  system (agreeing with `LU.solve` at `1e-13`). A wide matrix, a zero column and the zero matrix
  give `none`. **Finding (GAP(N18)):** `lstsq` is not tested for collinear nonzero columns: at
  `Float` the computed diagonal of `R` is a rounding-level nonzero there, so the exact test
  `rⱼⱼ = 0` does not fire and `lstsq` returns `some` of a meaningless solution; the numerical rank
  test `|rⱼⱼ| ≤ machinePrec · ‖A‖` needs the machine precision of NumLean (GAP(N18)).

* Hessenberg reduction: `scipy.linalg.hessenberg(A, calc_q=True)` (SciPy 1.16.2, LAPACK `dgehrd`
  and `dorghr`) uses the `dlarfg` convention of `Hessenberg.step`, so `H` and `Q` agree entry by
  entry. Cases: a generic 5×5 matrix (absolute `1e-13`); a 5×5 matrix whose first column is zero
  below the subdiagonal (`P₀ = 1`; `Q` has the first two columns of the identity; marked
  `GAP(N18)`, the exact test `s = 0`); the 1×1 and 2×2 matrices (`H = A`, `Q = 1`, exactly); and
  the 50×50 matrix `((37 i + 91 j + 17 i j + 5 i² j) % 101 - 50) / 50` (nonsymmetric, condition
  number 1589): `max |Q H Qᵀ - A|` and `max |Qᵀ Q - I|` at `1e-12` (SciPy: `1.8e-15`, `7.8e-16`),
  exact zeros below the subdiagonal, sums of `|H|` (`723.6`) and `|Q|` (`275.7`) at relative
  `1e-10`, the sums of `H` (`-34.38`) and `Q` (`2.68`) at absolute `1e-10 · Σ|·|`, the trace of `H` and a few entries. `reference/plan_values.py`.

* `Schur.eigenvalues`: `numpy.linalg.eigvals` (NumPy 2.3.3) of the quasi-triangular matrices, which
  are given to `eigenvalues` as hand-made `Schur` values (`q` and `t` the same matrix, `status`
  and `iterations` arbitrary). Cases: an upper triangular 3×3 (the diagonal, imaginary parts
  exactly `0`), the standardized block `[[1, -5], [2, 1]]` (`1 ± i √10`, positive imaginary part
  first, absolute `1e-15`), a 4×4 with a complex block between two 1×1 blocks, a real 2×2 block
  `[[1, 2], [3, 4]]` (`δ = 8.25`, `2.5 ± √8.25`; ours has `+√δ` first, NumPy the smaller one
  first) and the 1×1 and 0×0 cases.

* The kernels of the QR algorithm (`Schur.lanv2`, `Schur.francisStep`, Impl only,
  `checkSchurKernels`): `lanv2` on 2×2 blocks against `scipy.linalg.schur(B, output='real')` (SciPy
  1.16.2; for `n = 2` LAPACK computes the form by `dlanv2` alone), `T` and `Z` at absolute `1e-14`,
  `t[1,0] = 0` exactly in the real case and an equal diagonal with `b c < 0` in the complex case;
  an already standard block is unchanged; two 4×4 cases (the block at rows 1, 2) check that the
  rest of `T` and `Q` is rotated (references `G4ᵀ T4 G4` and `Q4 G4` from SciPy's `Z`). Francis
  steps on two 6×6 upper Hessenberg matrices, on the full window: after every step
  `max |Qᵀ A Q - T| ≤ 1e-12`, `max |Qᵀ Q - I| ≤ 1e-13` and exact zeros below the subdiagonal (also
  with exceptional shifts); the bottom deflates within 10 steps, to the complex pair
  `0.926 ± 0.691 i` and to the real eigenvalue `-5.0213` of `numpy.linalg.eigvals` (`1e-12`).

* `schur` (`checkSchurWith`, Impl and base) with `tol = 2.220446049250313e-16` given explicitly.
  `T` and `Q` are not compared with `scipy.linalg.schur`: `dhseqr` takes other shifts, so its
  blocks come in another order. Each case checks status `converged`, the iteration count,
  `max |Q T Qᵀ - A| ≤ 1e-12 · max |A|`, `max |Qᵀ Q - I| ≤ 1e-13`, `T` exactly quasi-upper-triangular
  (zeros below the subdiagonal, no two consecutive nonzero subdiagonal entries, each `2 × 2` block
  with an equal diagonal and `b c < 0`), and the eigenvalues (`Schur.eigenvalues`), sorted by
  `(re, im)`, against `numpy.linalg.eigvals` (NumPy 2.3.3) sorted the same way, at `1e-10` times the
  largest `|λ|`. Measured iteration counts (QR steps), equal to a NumPy model of the same control
  flow: `Examples.schur`'s matrix 0, a real 3×3 1, a complex 4×4 (two pairs) 4, a repeated
  eigenvalue `S diag(2, 2, -1, 3) S⁻¹` 2, the repeated symmetric `[[2,1,1],[1,2,1],[1,1,2]]` 0 (the
  Hessenberg reduction already splits it), the defective `[[3, 1], [-1, 1]]` 0 (`lanv2` gives `2, 2`
  exactly; NumPy has `2 ± 2.1e-8`, so the reference is exact), a symmetric 5×5 7, the cyclic
  permutation 15 (zero shifts: the standard step stalls; the exceptional shift after 10 steps
  without deflation makes it converge, and without it the model does not converge in 90 steps),
  the 50×50 matrix of the Hessenberg tests 100 (2 steps per eigenvalue; 22 complex pairs), and
  the 100×100 matrix of the `linalg.eigen` benchmark 190 (`max |Q T Qᵀ - A| ≤ 1e-11`,
  `max |Qᵀ Q - I| ≤ 1e-12`, and the checksum `Σ re + Σ |im|` against `scipy.linalg.eigvals`,
  `249.9637704578003`, at `1e-9`).
  `maxIter := 1` on the symmetric 5×5 gives `maxIter` with 1 iteration, `Q` orthogonal and `T`
  upper Hessenberg. `Examples.schur` (default config) is `converged` in 0 steps with `T = A` and
  eigenvalues `(0, ±1)`, `(2, 0)`.

  The default `tol = 0` at `Float` (GAP(N18)): only exact zeros deflate. That is enough for
  `Examples.schur` (its zeros are exact), but on a generic matrix the converged subdiagonal entries
  keep shrinking and deflate only if they underflow to an exact `0`. Whether and when that happens
  depends on rounding: in Lean the real 3×3 matrix converges after 11 steps instead of 1 (Impl
  test; `Q` orthogonal, `Q T Qᵀ = A` to `1e-13`), while a NumPy model of the same iteration (whose
  Hessenberg reduction rounds differently) runs to the limit `30 n = 90` with status `maxIter`.
  **Finding:** on larger matrices the long run without deflation drives subdiagonal entries into
  the underflow range (`≈ 1e-160` and below), where the unscaled norm `√(x² + y² + z²)` of the bulge
  reflector (`Schur.chase`) loses its precision and every step is slow (subnormal arithmetic):
  measured once in Lean, the 50×50 matrix with `tol = 0` gives `maxIter` after 1500 steps with
  `max |Qᵀ Q - I| = 0.12`, in about 4.5 minutes (not kept as a test); the NumPy model of the same
  iteration gives `0.025` there and `0.11` for the symmetric 5×5 (150 steps). A positive `tol`
  (the N18 fix) deflates long before.

* `svd` (one-sided Jacobi): `scipy.linalg.svdvals` (SciPy 1.16.2) and `numpy.linalg.svd(A,
  full_matrices=False)` (NumPy 2.3.3), `reference/plan_values.py`; the explicit
  `tol = 2.220446049250313e-16` (the default `tol = 0` stops only on exact zeros at `Float`,
  GAP(N18)). Checks per case: `σ` nonnegative and nonincreasing, `σ` against SciPy at relative
  `1e-12` (plus an absolute `1e-14` for the rounding-level ones), `max |U Σ Vᵀ - A| ≤ 1e-13 ‖A‖∞`,
  `max |Vᵀ V - I| ≤ 1e-14`, unit columns of `U` and `|uᵢᵀ uⱼ| ≤ tol` (`+ 1e-15`) for `i ≠ j` with
  both `σ > 0`, and the singular vectors against NumPy at `1e-12` up to the sign of each pair
  `(uₖ, vₖ)` (simple singular values only). Measured (the sweep count includes the final
  rotation-free sweep): the generic 5×3 `A` (`svdA53`; `σ = [4.652…, 4.399…, 2.373…]`) 3 sweeps
  (`max |U Σ Vᵀ - A| = 9e-16`, `max |Vᵀ V - I| = 4e-16`); the rank-deficient 4×3
  `[[1,2,3],[0,1,1],[2,-1,1],[1,1,2]]` (column 2 = column 0 + column 1; `σ = [4.748…, 2.336…,
  4.1e-16]`, ours `2.1e-16`) 6 sweeps; the 4×3 matrix with the zero column 1 (`σ₂ = 0` exactly, its
  column of `U` exactly `0`, `v₂ = e₁` exactly) 2 sweeps; the ties `diag(2, 1, 2)` 1 sweep with
  `σ = [2, 2, 1]` and the stable order `π = (0, 2, 1)` (NumPy has other equally valid vectors), `U`
  and `V` exact; the 1×1 `[[-4]]` 1 sweep, `σ = 4`, `u = -1`, `v = 1` exactly (NumPy has the signs
  the other way); the 50×30 `qrA50` (`Σσ = 111.45731116114659`, `σ₀ = 6.626993734593848`,
  `σ₂₉ = 0.8903052161486511`, `Σσ² = ‖A‖_F² = 495.7692`, condition number 7.44) 9 sweeps
  (`max |U Σ Vᵀ - A| = 8e-15`, `max |Vᵀ V - I| = 8e-15`); the 100×50 matrix `svdA100` of the
  `linalg.svd` benchmark (`Σσ = 275.5999045529858` from `scipy.linalg.svdvals`, condition number
  4.06) 10 sweeps (`max |U Σ Vᵀ - A| = 1.3e-14`, `max |Vᵀ V - I| = 1.2e-14`). `Examples.svd`
  (default config) is
  `converged` in 1 sweep with `σ = [3, 2]`, `U = [[1,0],[0,1],[0,0]]` and `V = 1`, exact.
  `maxIter := 1` gives status `maxIter` after one sweep with `A = U Σ Vᵀ` still. At the default
  `tol = 0` the generic 5×3 runs the 30 sweeps to `maxIter` (a rotation with `γ` at the rounding
  level every time), with `A = U Σ Vᵀ` and `V` orthogonal to rounding.
  **Finding (GAP(N18)):** the wide 2×3 `[[1,2,3],[4,5,6]]` ends in `maxIter` after the 30 sweeps,
  for every `tol` tried (`1`, `√2`, `2`, `4`, `10` and `100` times `eps`): three columns in `ℝ²`
  have `σ₂ = 0`, the third column shrinks by `eps` per rotation until `‖wⱼ‖² = α` underflows to `0`,
  and then `|γ| ≤ tol √(α β) = 0` fails for the nonzero `γ` of its denormal entries, while the
  rotation (`ζ² = ∞` makes `t = 0`) does nothing and also never clears them; an overflow-safe `t`
  does not help either (the entries stay at the denormal floor). Everything else is right
  (`σ₂ = 0` exactly, its column of `U` `0`, `A = U Σ Vᵀ`, `V` orthogonal, `σ₀`, `σ₁`, the first
  two singular vectors as NumPy). The test checks `maxIter`; the fix is an absolute floor in the
  Jacobi test (N18, as in `gesvj`).

* `SVD.truncate`: `U[:, :k] @ diag(s[:k]) @ Vh[:k]` of `numpy.linalg.svd` (NumPy 2.3.3), entry by
  entry at `1e-12`, for `k = 0` (exactly zero), `1`, `2`, and `k ≥ nJ` (`≈ A` at `1e-13`, and equal
  to `k = nJ` exactly), on the generic 5×3, the wide 2×3 and the rank-deficient 4×3.
* `lstsqMinNorm`: `numpy.linalg.lstsq(A, b, rcond=…)` and `scipy.linalg.pinv(A, rtol=…) @ b`
  (NumPy 2.3.3, SciPy 1.16.2; both rules keep `σᵢ > rcond σ₀`, as `lstsqMinNorm` does; the script
  asserts that they agree), `x` entry by entry at `1e-12`, `‖b - A x‖` at relative `1e-12`, and
  `status`, the sweep count, `matvecs = 1`. Cases (explicit `tol = 2.220446049250313e-16`, sweeps
  measured): the line fit of `Examples.lineFit` and `Examples.lineFitMinNorm` with the default
  config (`tol = 0`: `converged` after 2 sweeps, `x = (0.9, 0.9)`, so the default threshold is not
  the problem here); the 50×10 problem of the QR least squares tests (8 sweeps); the generic 5×3
  with `b = [1, -1, 2, 0.5, 3]` (3 sweeps), at `rcond = 0` and at `rcond = 0.6`, which cuts
  `σ₂ = 2.37 < 0.6 σ₀` (rank 2); the rank-deficient 4×3 with `b = [1, 2, 3, 4]` at NumPy's default
  `rcond = 4 eps` (6 sweeps; `x` orthogonal to the null vector `(1, 1, -1)`); the same 4×3 at
  `rcond = 0`, where the rounding-level `σ₂ = 2.1e-16` is kept (GAP(N18)) and `x ≈ 3e15 (1, 1, -1)`;
  the 4×3 with the zero column (`x₁ = 0` exactly, 2 sweeps, kept out by `0 < σ₂` alone); and the
  wide 2×3 with `b = [1, -2]` at `rcond = 3 eps` (`maxIter`, see the finding above, but with `σ₂ = 0`
  exactly, so `x = [-1.833…, -0.333…, 1.167…]` is the minimum-norm solution).

* `arnoldi` (modified Gram–Schmidt, one pass, exact breakdown test; `checkArnoldiWith`, Impl and
  base). SciPy has no fixed-`k` Arnoldi (`scipy.sparse.linalg.eigs` calls ARPACK, which restarts and
  reorthogonalizes), so the references are the NumPy 2.3.3 model of the same recurrence in
  `reference/plan_values.py`: `h` and `v₀, …, v₄` of the generic nonsymmetric 6×6 `arnoldiA6` with
  `k = 4` entry by entry at `1e-12`; on the 50×50 `hessA50` with `k = 20` the Arnoldi relation
  `max |A Vₖ - Vₖ₊₁ H̄ₖ|` and the orthogonality `max |Vᵀ V - I|` at `1e-12` (the model: `8.9e-16`,
  `4.4e-16`) and a few entries and the sum of `h` against the model at relative `1e-10`. The exact
  breakdowns at `Float` are exact: the cyclic shift of size 3 with `b = e₀`, `k = 4` gives `steps =
  2` with `h[3, 2] = 0`, and a diagonal `A` with `b = e₀` gives `steps = 0`, with the rows of the
  basis and the columns of `h` after `steps` exactly zero. `b = 0` and `k = 0` apply no `A` (the
  operator of those tests returns `NaN`). A mathematical breakdown from a generic matrix (`k` above
  the dimension of the Krylov space) is not tested: at `Float` the residual norm is at the rounding
  level, not exactly zero, so the exact test does not fire (GAP(N18)); the NumPy model on the
  generic 3×3 `[[4,1,2],[1,3,0],[2,-1,1]]` with `b = [1,2,3]` and `k = 4` has `steps = 4` and
  `h[3, 2] = 1.0e-15`.

* `lanczos` and `lanczosCoeffs` (three-term recurrence in Paige's ordering, exact breakdown test;
  `checkLanczosWith`, Impl and base). SciPy has no fixed-`k` Lanczos (`scipy.sparse.linalg.eigsh`
  calls ARPACK), so the references are the NumPy 2.3.3 model of the same recurrence in
  `reference/plan_values.py`: `α`, `β` and `v₀, …, v₅` of the symmetric 8×8 `lanczosSym 8 11 5 4`
  with `k = 5` entry by entry at `1e-12`; on the symmetric 50×50 `lanczosSym 50 101 50 50` with
  `k = 20` the Lanczos relation `max |A Vₖ - Vₖ₊₁ T̄ₖ|` at `1e-12` (the model: `1.3e-15`), the
  orthogonality `max |Vᵀ V - I|` at `1e-11` (the model: `5.7e-14`), a few values and the sums of
  `α` and `β` against the model, and agreement with `arnoldi` (`α = diag H`, `β = subdiag H`, `H`
  tridiagonal) at `1e-11` (the model: `3.1e-15`). `lanczosCoeffs` is exactly (bit for bit) the
  coefficients of `lanczos` in every case. The exact breakdown is dyadic: `diag(1, 1, 3, 3)` with
  `b = (1, 1, 1, 1)` and `k = 4` gives `steps = 1`, `α = [2, 2, 0, 0]`, `β = [1, 0, 0, 0]`; a
  diagonal `A` with `b = e₀` gives `steps = 0`. `b = 0` and `k = 0` apply no `A`. A mathematical
  breakdown from a generic matrix is not tested (GAP(N18), as for `arnoldi`).

* Ritz blocks and Ritz values (`checkRitzWith`, Impl and base): `schur` of the leading block of
  `H̄ₖ` or `Tₖ` with the explicit `tol = 2.220446049250313e-16` (default `tol = 0` runs `schur` to
  `maxIter` on generic blocks, GAP(N18)). Arnoldi: `numpy.linalg.eigvals` of `H₄` of the 6×6 case
  (a complex pair and two real values), sorted by `(re, im)`, at `1e-10`. Lanczos:
  `numpy.linalg.eigvalsh` of `Tₖ` of the 8×8 (`k = 5`) and 50×50 (`k = 20`) cases, at `1e-10`, with
  the ascending order checked; the smallest 50×50 Ritz value is within `3e-9` of `λ_min(A)`.
  Breakdowns give eigenvalues of `A`: the cyclic shift (cube roots of unity from `m = 3` of
  `k = 4`), `diag(1, 1, 3, 3)` with `b = (1, 1, 1, 1)` (`1` and `3` from `m = 2`), `diag(2, 3, 5)`
  with `b = e₀` (`2`, `m = 1`); the entries after `m` are exactly `0`. The blocks are compared with
  `h` and with `α`, `β` exactly. **`Examples.ritzValues`** (the default config) is computable and
  its values equal `eigvalsh(T₅)` of the Laplacian run to `4e-15`, although `schur` of the 5×5 block
  stops at `maxIter` (150 iterations; the status is not returned by `ritzValues`); with
  `tol = 2.22e-16` it converges in 7 iterations.

* `cgInPlace` and `cg` (preconditioned conjugate gradients, `checkCGWith` and `checkCGPure`, Impl
  and base): `scipy.sparse.linalg.cg` (SciPy 1.16.2: stops on `‖r‖ < max (atol, rtol ‖b‖)`, tests
  at the start of the next iteration, reports no iteration count) for `x`, and the NumPy 2.3.3
  model `cg_model` of exactly this recurrence in `reference/plan_values.py` for the status,
  `iterations` and `matvecs = iterations + 2`. Cases: the 1D Laplacian of size 20 (10 iterations,
  the integers `xᵢ = (i + 1)(20 - i)/2`; also `Examples.cgLaplacian`, and `maxIter` 3, 7, 9 and
  10), the 50×50 `choleskyD50` and `cgScaled50` with and without the Jacobi preconditioner
  (8 and 21 iterations unpreconditioned, 8 with Jacobi on `cgScaled50`; entries and sums at
  `1e-13`), `x₀` exact, `b = 0`, `n = 0`, the three breakdowns on dyadic data, and in-place
  operators that write into their buffer (identical to the pure ones). The tolerance of each check
  is stated in the docstrings of `checkCGWith` and `checkCG50`. Measured against the model: the
  Laplacian is exact (`x` equal to the integers, `residualNorm = 0`); the 50×50 cases end with
  true residuals `3.4e-10`, `4.9e-9` and `3.8e-10` (threshold `1.07e-8`) and entries and sums
  within `1.3e-15` of the model.
* one GMRES cycle (`checkGMRESCycle`, Impl only): on `arnoldiA6`
  with `m = 4` the rotated `h`, `g`, the rotations and the basis against the NumPy model
  `gmres_cycle_model` at `1e-12`, `|g[4]|` against `numpy.linalg.lstsq`, `backSolve` against
  `scipy.linalg.solve_triangular`, `combine` against the model and the direct sum, the stopping
  test and the budget; the exact lucky breakdowns of the cyclic shift (`converged`) and of the
  nilpotent shift (`breakdown`, one solution column fewer), GAP(N18).
* `gmresInPlace` and `gmres` (restarted GMRES with right preconditioning, `checkGMRESWith` and
  `checkGMRESPure`, Impl and base): `scipy.sparse.linalg.gmres` (SciPy 1.16.2: `maxiter` counts
  restart cycles, `M` is a left preconditioner, so it is compared by `x`, unpreconditioned) for
  `x`, and the NumPy 2.3.3 model `gmres_model` of exactly this driver for the status, `iterations`
  and `matvecs = iterations + cycles + 1`. Cases: `Examples.gmresConvection`'s stencil (10
  iterations, 1 cycle; `restart = 4`: 56 iterations, 14 cycles), the nonsymmetric 50×50
  `gmresA50` with and without the Jacobi right preconditioner for `restart = 0` (27 / 12
  iterations, 1 cycle) and `restart = 5` (32 iterations in 7 cycles / 13 in 3), the budget
  (`maxIter` 5, 12, 10 and the Jacobi runs at 12 and 11), `x₀` exact (also with a negative
  threshold), `b = 0`, `n = 0`, the exact lucky breakdowns (cyclic shift `converged`, nilpotent
  shift `breakdown`), the stagnating GMRES(2) on the cyclic shift (`maxIter`, 15 cycles), and
  in-place operators that write into their buffer (identical to the pure ones). Entries and sums
  agree with the model to `3.6e-15` (tolerance `1e-13`), `residualNorm` to `1.1e-14`.

Tridiagonal systems: `d_i = 4 + i % 3`, `l_i = -1 + 0.1 (i % 4)`, `u_i = -1.5 + 0.2 (i % 3)`,
`b_i = i + 1` (diagonally dominant). They are checked against `numpy.linalg.solve` of the dense
matrix (`reference/plan_values.py`) and by residuals `‖A x - b‖∞ ≤ 1e-13` (sizes 1, 2, 5, 50 with
scalar and `Float^[3]` values; cyclic sizes 1, 2, 3, 10, 50). A zero pivot gives `none`.

Every residual is the maximum absolute entry of `A x - b`; the tolerance of each test is stated
at the test. Conventions checked: `(P A)[i, j] = A[perm[i], j]` and `P A = L U` with `L` unit lower
triangular and `U` upper triangular, both packed in `lu`.
-/

open NumLean SciLeanReborn SciLeanReborn.Impl.LinearAlgebra SciLeanRebornTests

/-- The maximum absolute entry of `A x - b`. -/
def SciLeanRebornTests.LinearAlgebra.residual {n : ℕ} (A : Float^[n, n]) (x b : Float^[n]) :
    Float :=
  (List.finRange n).foldl (fun m i =>
    let r := (List.finRange n).foldl (fun s j => s + A[(i, j)] * x[j]) 0 - b[i]
    max m r.abs) 0

/-- The maximum absolute entry of `L U - P A`, where `L`, `U` are unpacked from `f.lu` and
`(P A)[i, j] = A[f.perm[i], j]`. -/
def SciLeanRebornTests.LinearAlgebra.reconstructionError {n : ℕ} (A : Float^[n, n])
    (f : LU Float (Fin n)) : Float :=
  (List.finRange n).foldl (fun m i =>
    (List.finRange n).foldl (fun m j =>
      let s := (List.finRange n).foldl (fun s k =>
        let l : Float := if k < i then f.lu[(i, k)] else if k = i then 1 else 0
        let u : Float := if k ≤ j then f.lu[(k, j)] else 0
        s + l * u) 0
      max m (s - A[(f.perm[i], j)]).abs) m) 0

namespace SciLeanRebornTests.LinearAlgebra

/-- The maximum absolute entry of `L U - P A`, for the unpacked factors `L`, `U` and
`(P A)[i, j] = A[perm[i], j]`. -/
def unpackedError {n : ℕ} (A : Float^[n, n]) (f : LU Float (Fin n)) (L U : Float^[n, n]) :
    Float :=
  (List.finRange n).foldl (fun m i =>
    (List.finRange n).foldl (fun m j =>
      let s := (List.finRange n).foldl (fun s k => s + L[(i, k)] * U[(k, j)]) (0 : Float)
      max m (s - A[(f.perm[i], j)]).abs) m) 0

/-- Whether `L` has exactly `1` on the diagonal and `0` above it, and `U` has exactly `0` below the
diagonal. -/
def unpackedShape {n : ℕ} (L U : Float^[n, n]) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (if i = j then L[(i, j)] == 1 else if i < j then L[(i, j)] == 0 else true) &&
    (if j < i then U[(i, j)] == 0 else true)

/-- Checks `|got - want| ≤ rtol · |want|` (relative error); throws naming the test and the values. -/
def expectRel (name : String) (got want rtol : Float) : IO Unit :=
  expect name ((got - want).abs ≤ rtol * want.abs) s!"got {got}, want {want} (rel {rtol})"

/-- The maximum absolute entry of `L Lᵀ - A`. -/
def choleskyError {n : ℕ} (A L : Float^[n, n]) : Float :=
  (List.finRange n).foldl (fun m i =>
    (List.finRange n).foldl (fun m j =>
      let s := (List.finRange n).foldl (fun s k => s + L[(i, k)] * L[(j, k)]) (0 : Float)
      max m (s - A[(i, j)]).abs) m) 0

/-- Whether `L` has exactly `0` above the diagonal and a positive diagonal. -/
def choleskyShape {n : ℕ} (L : Float^[n, n]) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (if i < j then L[(i, j)] == 0 else true) && (if i = j then 0 < L[(i, j)] else true)

/-- The symmetric strictly diagonally dominant 50×50 matrix of the Cholesky tests: 60 on the
diagonal and `(((7 (i + j) + i j) % 11) - 5) / 10` off it (each row's off-diagonal sum is at most
`49 / 2 < 60`, so it is positive definite). -/
def choleskyD50 : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
  if ij.1 = ij.2 then 60.0
  else (((7 * (ij.1.val + ij.2.val) + ij.1.val * ij.2.val) % 11 : ℕ).toFloat - 5.0) / 10.0

/-- Checks a Cholesky factorization `c` (of `Examples.cholesky`'s matrix, with any entries above
the diagonal) against `scipy.linalg.cholesky(A, lower=True)`; `pre` prefixes the test names. -/
def checkCholesky3 (pre : String) (c : SciLeanReborn.LinearAlgebra.Cholesky Float (Fin 3)) :
    IO Unit := do
  let Lref : List (List Float) := [[2, 0, 0], [1, 2, 0], [1, 1, 2]]
  for i in List.finRange 3 do
    for j in List.finRange 3 do
      expectNear s!"{pre} L[{i},{j}] (scipy)" c.l[(i, j)] (Lref[i.val]!)[j.val]! 1e-15

/-- Cholesky tests of one entry point `fac` (the Impl or the base one); throws on failure. -/
def checkCholeskyWith (pre : String)
    (fac : {n : ℕ} → Float^[Fin n, Fin n] → Option (SciLeanReborn.LinearAlgebra.Cholesky Float (Fin n)))
    (slv : {n : ℕ} → SciLeanReborn.LinearAlgebra.Cholesky Float (Fin n) → Float^[n] → Float^[n]) :
    IO Unit := do
  -- `Examples.cholesky`'s matrix, and the same with garbage above the diagonal (not read)
  let A : Float^[3, 3] := ⊞[[4.0, 2.0, 2.0], [2.0, 5.0, 3.0], [2.0, 3.0, 6.0]]
  match fac A with
  | none => throw <| IO.userError s!"test failed: {pre} 3×3 reported not positive definite"
  | some c =>
    checkCholesky3 s!"{pre} 3×3" c
    expect s!"{pre} 3×3 zeros above the diagonal" (choleskyShape c.l)
    -- tolerance `1e-14`: a few ulps of entries at most 6
    expect s!"{pre} 3×3 max |L Lᵀ - A|" (choleskyError A c.l ≤ 1e-14) s!"{choleskyError A c.l}"
    -- `scipy.linalg.cho_solve` for `b = [1, 2, 3]` gives `[-3/64, 5/32, 7/16]` (dyadic, exact in
    -- `Float`); tolerance `1e-14`
    let x := slv c ⊞[1.0, 2.0, 3.0]
    expectNear s!"{pre} solve 3×3 x[0] (scipy)" x[(0 : Fin 3)] (-0.046875) 1e-14
    expectNear s!"{pre} solve 3×3 x[1] (scipy)" x[(1 : Fin 3)] 0.15625 1e-14
    expectNear s!"{pre} solve 3×3 x[2] (scipy)" x[(2 : Fin 3)] 0.4375 1e-14
    expect s!"{pre} solve 3×3 residual" (residual A x ⊞[1.0, 2.0, 3.0] ≤ 1e-14)
      s!"{residual A x ⊞[1.0, 2.0, 3.0]}"
  let G : Float^[3, 3] := ⊞[[4.0, 99.0, -7.0], [2.0, 5.0, 99.0], [2.0, 3.0, 6.0]]
  match fac G with
  | none => throw <| IO.userError s!"test failed: {pre} 3×3 with garbage reported failure"
  | some c => checkCholesky3 s!"{pre} 3×3 garbage above" c
  -- not positive definite: `[[1, 2], [2, 1]]` (pivot `1 - 4 < 0`), the zero matrix (pivot `0`),
  -- a negative diagonal entry
  expect s!"{pre} indefinite" (fac (⊞[[1.0, 2.0], [2.0, 1.0]] : Float^[2, 2])).isNone
  expect s!"{pre} zero matrix" (fac (⊞[[0.0, 0.0], [0.0, 0.0]] : Float^[2, 2])).isNone
  expect s!"{pre} negative diagonal" (fac (⊞[[-1.0, 0.0], [0.0, 1.0]] : Float^[2, 2])).isNone
  expect s!"{pre} negative last diagonal" (fac (⊞[[1.0, 0.0], [0.0, -1.0]] : Float^[2, 2])).isNone
  -- n = 0 (an empty factor) and n = 1 (`√4 = 2`)
  let e : Float^[0, 0] := Tensor.ofFn fun ij : Fin 0 × Fin 0 => ij.1.elim0
  expect s!"{pre} n=0" (fac e).isSome
  match fac (⊞[[4.0]] : Float^[1, 1]) with
  | none => throw <| IO.userError s!"test failed: {pre} 1×1 reported not positive definite"
  | some c => expectNear s!"{pre} n=1 (scipy)" c.l[((0 : Fin 1), (0 : Fin 1))] 2 1e-15
  expect s!"{pre} n=1 negative" (fac (⊞[[-4.0]] : Float^[1, 1])).isNone
  expect s!"{pre} n=1 zero" (fac (⊞[[0.0]] : Float^[1, 1])).isNone
  -- the 50×50 symmetric strictly diagonally dominant matrix
  match fac choleskyD50 with
  | none => throw <| IO.userError s!"test failed: {pre} 50×50 reported not positive definite"
  | some c =>
    expect s!"{pre} 50×50 zeros above the diagonal" (choleskyShape c.l)
    -- `max |L Lᵀ - A|` over 50 terms with entries of size at most 8: tolerance `1e-12` (SciPy
    -- gets `1.4e-14`)
    expect s!"{pre} 50×50 max |L Lᵀ - A|" (choleskyError choleskyD50 c.l ≤ 1e-12)
      s!"{choleskyError choleskyD50 c.l}"
    let sumL := (List.finRange 50).foldl (fun s i =>
      (List.finRange 50).foldl (fun s j => s + c.l[(i, j)]) s) (0 : Float)
    let trL := (List.finRange 50).foldl (fun s i => s + c.l[(i, i)]) (0 : Float)
    expectRel s!"{pre} 50×50 sum L (scipy)" sumL 388.75966547384655 1e-10
    expectRel s!"{pre} 50×50 trace L (scipy)" trL 387.1805807010493 1e-10
    -- `cho_solve` with `b_i = i - 20`: residual `‖A x - b‖∞ ≤ 1e-12` (entries of size at most 60;
    -- SciPy gets `1.1e-14`) and the sum of `x` against SciPy at relative `1e-10`
    let d50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
    let x50 := slv c d50
    expect s!"{pre} solve 50×50 residual" (residual choleskyD50 x50 d50 ≤ 1e-12)
      s!"{residual choleskyD50 x50 d50}"
    let sumx := (List.finRange 50).foldl (fun s i => s + x50[i]) (0 : Float)
    expectRel s!"{pre} solve 50×50 sum x (scipy)" sumx 3.717165360356095 1e-10

/-- The bands `l`, `d`, `u` and right-hand side `b` of the test systems. -/
def triBands (n : ℕ) : Float^[n] × Float^[n] × Float^[n] × Float^[n] :=
  (Tensor.ofFn fun i : Fin n => -1.0 + 0.1 * (i.val % 4 : ℕ).toFloat,
   Tensor.ofFn fun i : Fin n => 4.0 + (i.val % 3 : ℕ).toFloat,
   Tensor.ofFn fun i : Fin n => -1.5 + 0.2 * (i.val % 3 : ℕ).toFloat,
   Tensor.ofFn fun i : Fin n => i.val.toFloat + 1.0)

/-- Row `i` of `A x`, for the (cyclic if `cyclic`) tridiagonal matrix with bands `l`, `d`, `u`,
for values in a type with `+` and scalar multiplication by `Float`. -/
def triRow {n : ℕ} {Y : Type} {Rs : Type} {nY : ℕ} [RealModelOps Float Rs]
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul Float Y] (cyclic : Bool) (l d u :
        Float^[n]) (x : Y^[n]) (i : Fin n) : Y :=
  letI : Inhabited Y := ⟨0⟩
  let prev : Y :=
    if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)]
    else if cyclic then x[(⟨n - 1, by omega⟩ : Fin n)] else 0
  let next : Y :=
    if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)]
    else if cyclic then x[(⟨0, by omega⟩ : Fin n)] else 0
  d[i] • x[i] + l[i] • prev + u[i] • next

/-- The maximum absolute entry of `A x - b` (scalar values). -/
def triResidual {n : ℕ} (cyclic : Bool) (l d u : Float^[n]) (x b : Float^[n]) : Float :=
  (List.finRange n).foldl (fun m i => max m (triRow cyclic l d u x i - b[i]).abs) 0

/-- The maximum absolute entry of `A x - b` (values in `Float^[3]`). -/
def triResidual3 {n : ℕ} (cyclic : Bool) (l d u : Float^[n]) (x b : (Float^[3])^[n]) : Float :=
  (List.finRange n).foldl (fun m i =>
    (List.finRange 3).foldl (fun m j =>
      max m ((triRow cyclic l d u x i)[j] - (b[i])[j]).abs) m) 0

/-- Right-hand sides with values in `Float^[3]`. -/
def triVec (n : ℕ) : (Float^[3])^[n] :=
  Tensor.ofFn fun i : Fin n => Tensor.ofFn fun j : Fin 3 =>
    (i.val.toFloat + 1.0) * (j.val.toFloat + 1.0) - 0.5 * j.val.toFloat

/-- Residual checks of the (cyclic) tridiagonal solve of size `n`, scalar and `Float^[3]` values. -/
def checkTri (cyclic : Bool) (n : ℕ) : IO Unit := do
  let name := s!"{if cyclic then "cyclic" else "tridiagonal"} n={n}"
  let (l, d, u, b) := triBands n
  match (if cyclic then Tridiagonal.solveCyclic l d u b else Tridiagonal.solve l d u b) with
  | none => throw <| IO.userError s!"test failed: {name} reported failure"
  | some x =>
    let r := triResidual cyclic l d u x b
    expect s!"{name} residual" (r ≤ 1e-13) s!"{r}"
  let bv := triVec n
  match (if cyclic then Tridiagonal.solveCyclic l d u bv else Tridiagonal.solve l d u bv) with
  | none => throw <| IO.userError s!"test failed: {name} (Float^[3]) reported failure"
  | some x =>
    let r := triResidual3 cyclic l d u x bv
    expect s!"{name} Float^[3] residual" (r ≤ 1e-13) s!"{r}"

/-- Compares the solution `x` with the `numpy.linalg.solve` reference `ref`. -/
def checkRef {n : ℕ} (name : String) (x : Float^[n]) (ref : List Float) : IO Unit :=
  for h : i in 0...n do
    expectNear s!"{name} x[{i}] (numpy)" x[(⟨i, (Std.Rco.mem_iff.mp h).2⟩ : Fin n)] ref[i]! 1e-14

/-- Tridiagonal and cyclic tridiagonal tests; throws on failure. -/
def runTridiagonal : IO Unit := do
  -- references from `numpy.linalg.solve`
  let (l, d, u, b) := triBands 5
  match Tridiagonal.solve l d u b with
  | none => throw <| IO.userError "test failed: tridiagonal n=5 reported a zero pivot"
  | some x => checkRef "tridiagonal n=5" x [0.5231492866483206, 0.7283980977288549,
      0.9008893312775273, 1.6569250086200726, 1.3313850017240143]
  let (l, d, u, b) := triBands 2
  match Tridiagonal.solve l d u b with
  | none => throw <| IO.userError "test failed: tridiagonal n=2 reported a zero pivot"
  | some x => checkRef "tridiagonal n=2" x [0.4289544235924933, 0.47721179624664883]
  let (l, d, u, b) := triBands 3
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=3 failed"
  | some x => checkRef "cyclic m=3" x [0.6984654088050315, 0.7137610062893083, 0.7232201257861635]
  let (l, d, u, b) := triBands 2
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=2 failed"
  | some x => checkRef "cyclic m=2" x [0.6896551724137931, 0.7034482758620689]
  let (l, d, u, b) := triBands 10
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=10 failed"
  | some x => checkRef "cyclic m=10" x [1.510196323389203, 0.9226951190385896,
      0.9648453108789732, 1.864468881857243, 1.8549892065424605, 1.854213192965432,
      3.141626247185797, 2.722089622913896, 2.624084416568786, 3.6567426149989277]
  -- n = 1 is one division (`b_0 / d_0 = 1/4`); the cyclic m = 1 matrix is `d + l + u = 1.5`
  let (l, d, u, b) := triBands 1
  match Tridiagonal.solve l d u b with
  | none => throw <| IO.userError "test failed: tridiagonal n=1 reported a zero pivot"
  | some x => expectNear "tridiagonal n=1" x[(0 : Fin 1)] 0.25 1e-15
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=1 failed"
  | some x => expectNear "cyclic m=1" x[(0 : Fin 1)] (2.0 / 3.0) 1e-15
  -- n = 0
  let e : Float^[0] := Tensor.ofFn fun i : Fin 0 => i.elim0
  expect "tridiagonal n=0" (Tridiagonal.solve e e e e).isSome
  expect "cyclic m=0" (Tridiagonal.solveCyclic e e e e).isSome
  -- residuals, scalar and `Float^[3]` values
  for n in [1, 2, 5, 50] do checkTri false n
  for n in [1, 2, 3, 10, 50] do checkTri true n
  -- a zero pivot gives `none`: `d = [1, 1, 1]`, `l = [0, 1, 1]`, `u = [1, 1, 0]` has `β₁ = 1 - 1 =
  -- 0`
  let ones : Float^[3] := ⊞[1.0, 1.0, 1.0]
  let l0 : Float^[3] := ⊞[0.0, 1.0, 1.0]
  let u0 : Float^[3] := ⊞[1.0, 1.0, 0.0]
  let b3 : Float^[3] := ⊞[1.0, 2.0, 3.0]
  expect "tridiagonal zero pivot" (Tridiagonal.solve l0 ones u0 b3).isNone
  expect "tridiagonal zero pivot (Float^[3] values)" (Tridiagonal.solve l0 ones u0 (triVec
      3)).isNone
  expect "tridiagonal zero first pivot" (Tridiagonal.solve l0 (0 : Float^[3]) u0 b3).isNone
  -- cyclic: the singular matrix `[[1, 1], [1, 1]]` (`m = 2`, `d = 0`, `l = u = 1/2`), `m = 1` with
  -- `d + l + u = 0`
  let half : Float^[2] := ⊞[0.5, 0.5]
  expect "cyclic singular m=2" (Tridiagonal.solveCyclic half (0 : Float^[2]) half ⊞[1.0,
      2.0]).isNone
  expect "cyclic singular m=1"
    (Tridiagonal.solveCyclic (⊞[-1.0] : Float^[1]) ⊞[3.0] ⊞[-2.0] ⊞[1.0]).isNone

/-- Compares a QR factorization `f` and its factor `R` with the `geqrf` output
(`scipy.linalg.qr(A, mode='raw')`) and `R` of `scipy.linalg.qr(A, mode='economic')`, entry by entry
at the absolute tolerance `tol`. `tauRef` and `Rref` may have fewer entries than `tau` and than the
rows of `R` (a wide matrix): the rest must be exactly `0`, and `R` must be exactly upper
triangular. -/
def checkQRResult {m n : ℕ} (pre : String) (f : SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n))
    (R : Float^[Fin n, Fin n]) (qrRef : List (List Float)) (tauRef : List Float)
    (Rref : List (List Float)) (tol : Float) : IO Unit := do
  for i in List.finRange m do
    for j in List.finRange n do
      expectNear s!"{pre} qr[{i},{j}] (scipy)" f.qr[(i, j)] (qrRef[i.val]!)[j.val]! tol
  for j in List.finRange n do
    if j.val < tauRef.length then
      expectNear s!"{pre} tau[{j}] (scipy)" f.tau[j] tauRef[j.val]! tol
    else expect s!"{pre} tau[{j}] = 0" (f.tau[j] == 0) s!"{f.tau[j]}"
  for i in List.finRange n do
    for j in List.finRange n do
      if i.val < Rref.length then
        expectNear s!"{pre} R[{i},{j}] (scipy)" R[(i, j)] (Rref[i.val]!)[j.val]! tol
      else expect s!"{pre} R[{i},{j}] = 0" (R[(i, j)] == 0) s!"{R[(i, j)]}"
      if j < i then expect s!"{pre} R[{i},{j}] = 0 below the diagonal" (R[(i, j)] == 0)

/-- `checkQRResult` for `fac A` and `rr (fac A)`, the Impl or the base entry points. -/
def checkQRCase {m n : ℕ} (pre : String)
    (fac : {m n : ℕ} → Float^[Fin m, Fin n] → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n))
    (rr : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[Fin n, Fin n])
    (A : Float^[m, n]) (qrRef : List (List Float)) (tauRef : List Float) (Rref : List (List Float))
    (tol : Float) : IO Unit :=
  checkQRResult pre (fac A) (rr (fac A)) qrRef tauRef Rref tol

/-- The 50×30 matrix of the QR tests, `((37 i + 91 j + 17 i j + 5 i² j) % 101 - 50) / 50` (full
rank, condition number 7.44). -/
def qrA50 : Float^[50, 30] := Tensor.ofFn fun ij : Fin 50 × Fin 30 =>
  let i := ij.1.val
  let j := ij.2.val
  (((37 * i + 91 * j + 17 * i * j + 5 * i * i * j) % 101 : ℕ).toFloat - 50.0) / 50.0

/-- Householder QR tests of one pair of entry points (the Impl or the base ones); throws on
failure. The references are `scipy.linalg.qr` (SciPy 1.16.2) `mode='raw'` and `'economic'`, computed
by `reference/plan_values.py`; `geqrf` and `QR.factor` use the same `dlarfg` convention, so the
signs agree. -/
def checkQRWith (pre : String)
    (fac : {m n : ℕ} → Float^[Fin m, Fin n] → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n))
    (rr : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[Fin n, Fin n]) :
    IO Unit := do
  -- `Examples.qr`'s 4×3 matrix: entries of size at most 3, tolerance `1e-14`
  checkQRCase s!"{pre} 4×3" fac rr
    (⊞[[1.0, 0.0, 1.0], [1.0, 1.0, 0.0], [1.0, 2.0, 1.0], [1.0, 3.0, 3.0]] : Float^[4, 3])
    [[-2.0, -3.0, -2.4999999999999996],
      [0.3333333333333333, -2.23606797749979, -1.5652475842498528],
      [0.3333333333333333, 0.4472135954999579, 1.5165750888103098],
      [0.3333333333333333, 0.8944271909999159, -0.7933589174573134]]
    [1.5, 1.0, 1.227431845914922]
    [[-2.0, -3.0, -2.4999999999999996], [0.0, -2.23606797749979, -1.5652475842498528],
      [0.0, 0.0, 1.5165750888103098]] 1e-14
  -- a 3×3 matrix (the classical example) with entries up to 175: tolerance `1e-12`; the last
  -- column has an empty subcolumn, so `τ₂ = 0`
  checkQRCase s!"{pre} 3×3" fac rr
    (⊞[[12.0, -51.0, 4.0], [6.0, 167.0, -68.0], [-4.0, 24.0, -41.0]] : Float^[3, 3])
    [[-14.0, -21.0, 14.000000000000002],
      [0.23076923076923078, -175.00000000000003, 70.00000000000001],
      [-0.15384615384615385, 0.055555555555555546, -35.0]]
    [1.8571428571428572, 1.9938461538461538, 0.0]
    [[-14.0, -21.0, 14.000000000000002], [0.0, -175.00000000000003, 70.00000000000001],
      [0.0, 0.0, -35.0]] 1e-12
  -- a wide 2×3 matrix: `τ₀` from `geqrf`, `τ₁ = τ₂ = 0`, `R` upper trapezoidal (our `R` is 3×3
  -- with the last row zero); tolerance `1e-14`
  checkQRCase s!"{pre} wide 2×3" fac rr (⊞[[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] : Float^[2, 3])
    [[-4.123105625617661, -5.335783750799326, -6.5484618759809905],
      [0.7807764064044151, -0.7276068751089992, -1.4552137502179985]]
    [1.242535625036333, 0.0]
    [[-4.123105625617661, -5.335783750799326, -6.5484618759809905],
      [0.0, -0.7276068751089992, -1.4552137502179985]] 1e-14
  -- a column that is zero below the diagonal: `τ₀ = 0`, `R₀₀ = 2` keeps its sign, `v₁ = (1, 1/2)`,
  -- `τ₁ = 1.6`, `R₁₁ = -5`; tolerance `1e-14`
  checkQRCase s!"{pre} zero subcolumn" fac rr (⊞[[2.0, 1.0], [0.0, 3.0], [0.0, 4.0]] :
      Float^[3, 2])
    [[2.0, 1.0], [0.0, -5.0], [0.0, 0.5]] [0.0, 1.6] [[2.0, 1.0], [0.0, -5.0]] 1e-14
  -- the 50×30 matrix: `qr`, `tau` and `R` are checked by sums and a few entries
  let f := fac qrA50
  let R := rr f
  let mut sumQR : Float := 0
  let mut sumAbsQR : Float := 0
  for i in List.finRange 50 do
    for j in List.finRange 30 do
      sumQR := sumQR + f.qr[(i, j)]
      sumAbsQR := sumAbsQR + f.qr[(i, j)].abs
  let sumTau := (List.finRange 30).foldl (fun s j => s + f.tau[j]) (0 : Float)
  -- sums of 1500 entries of size at most 4 with condition number 7.44: relative tolerance
  -- `1e-10` (the sum of `qr` is 5.74 against `Σ|qr| = 432`, so cancellation is accounted for by
  -- comparing at the scale of `Σ|qr|`: absolute `1e-10 · 432`, which is still far below the
  -- values)
  expectNear s!"{pre} 50×30 sum qr (scipy)" sumQR (-5.737688341863776) 4.3e-8
  expectRel s!"{pre} 50×30 sum |qr| (scipy)" sumAbsQR 432.26498620839163 1e-10
  expectRel s!"{pre} 50×30 sum tau (scipy)" sumTau 33.94569283158793 1e-10
  expectRel s!"{pre} 50×30 qr[0,0] (scipy)" f.qr[((0 : Fin 50), (0 : Fin 30))] 4.188508087613059
    1e-10
  expectRel s!"{pre} 50×30 qr[29,29] (scipy)" f.qr[((29 : Fin 50), (29 : Fin 30))]
    (-3.0831736940350134) 1e-10
  expectRel s!"{pre} 50×30 qr[49,29] (scipy)" f.qr[((49 : Fin 50), (29 : Fin 30))]
    (-0.06090845634239607) 1e-9
  expectRel s!"{pre} 50×30 qr[10,3] (scipy)" f.qr[((10 : Fin 50), (3 : Fin 30))]
    (-0.05727896677340801) 1e-9
  expectRel s!"{pre} 50×30 tau[0] (scipy)" f.tau[(0 : Fin 30)] 1.2387484944716625 1e-10
  expectRel s!"{pre} 50×30 tau[29] (scipy)" f.tau[(29 : Fin 30)] 1.0413366871646919 1e-10
  let mut sumR : Float := 0
  let mut sumAbsR : Float := 0
  let mut normR : Float := 0
  for i in List.finRange 30 do
    for j in List.finRange 30 do
      sumR := sumR + R[(i, j)]
      sumAbsR := sumAbsR + R[(i, j)].abs
      normR := normR + R[(i, j)] * R[(i, j)]
      if j < i then expect s!"{pre} 50×30 R[{i},{j}] = 0 below the diagonal" (R[(i, j)] == 0)
  let trR := (List.finRange 30).foldl (fun s i => s + R[(i, i)]) (0 : Float)
  expectNear s!"{pre} 50×30 sum R (scipy)" sumR 0.7237394572413329 3.1e-8
  expectRel s!"{pre} 50×30 sum |R| (scipy)" sumAbsR 304.8515239472807 1e-10
  expectRel s!"{pre} 50×30 trace R (scipy)" trR (-10.692194350037456) 1e-10
  -- `Q` is orthogonal, so `‖R‖_F = ‖A‖_F = 22.265875235435953`
  expectRel s!"{pre} 50×30 ‖R‖_F (scipy)" normR.sqrt 22.265875235435953 1e-12

/-- Checks the vector `v` against the reference `ref` entry by entry at the absolute tolerance
`tol`. -/
def checkVecNear {n : ℕ} (name : String) (v : Float^[n]) (ref : List Float) (tol : Float) :
    IO Unit :=
  for i in List.finRange n do
    expectNear s!"{name}[{i}] (scipy)" v[i] ref[i.val]! tol

/-- The Euclidean norm of a vector. -/
def vecNorm {n : ℕ} (v : Float^[n]) : Float :=
  ((List.finRange n).foldl (fun s i => s + v[i] * v[i]) (0 : Float)).sqrt

/-- The maximum absolute entry of `u - v`. -/
def vecDiff {n : ℕ} (u v : Float^[n]) : Float :=
  (List.finRange n).foldl (fun m i => max m (u[i] - v[i]).abs) 0

/-- The maximum absolute entry of `Q R - A` for the thin `Q : m × n` and `R : n × n`. -/
def qrReconError {m n : ℕ} (Q : Float^[Fin m, Fin n]) (R : Float^[Fin n, Fin n])
    (A : Float^[Fin m, Fin n]) : Float :=
  (List.finRange m).foldl (fun e i =>
    (List.finRange n).foldl (fun e j =>
      let s := (List.finRange n).foldl (fun s k => s + Q[(i, k)] * R[(k, j)]) (0 : Float)
      max e (s - A[(i, j)]).abs) e) 0

/-- The maximum absolute entry of `Qᵀ Q - I` over the first `min m n` columns of the thin `Q`
(the other columns of a wide `Q` are zero). -/
def qOrthError {m n : ℕ} (Q : Float^[Fin m, Fin n]) : Float :=
  (List.finRange n).foldl (fun e c =>
    (List.finRange n).foldl (fun e d =>
      if c.val < m ∧ d.val < m then
        let s := (List.finRange m).foldl (fun s i => s + Q[(i, c)] * Q[(i, d)]) (0 : Float)
        max e (s - if c = d then 1 else 0).abs
      else e) e) 0

/-- Implicit-`Q` tests of one case, for the entry points `fac`, `apQT`, `apQ`, `qq`, `rr` (the Impl
or the base ones): `Qᵀ b` and `Q b` against the references (`Q_full.T @ b`, `Q_full @ b` for
`scipy.linalg.qr(A)`), the thin `Q` against `scipy.linalg.qr(A, mode='economic')` (the columns
`c ≥ qRef[0].length` of a wide `Q` must be exactly `0`), and the reconstruction, orthogonality,
round-trip and norm checks, all at the absolute tolerance `tol` (`tol` is for the references; the
identities are checked at `10 · tol`). -/
def checkQCase {m n : ℕ} (pre : String)
    (fac : {m n : ℕ} → Float^[Fin m, Fin n] → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n))
    (apQT apQ : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[m] →
      Float^[m])
    (qq : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[Fin m, Fin n])
    (rr : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[Fin n, Fin n])
    (A : Float^[m, n]) (b : Float^[m]) (qtbRef qbRef : List Float) (qRef : List (List Float))
    (tol : Float) : IO Unit := do
  let f := fac A
  let qtb := apQT f b
  let qb := apQ f b
  checkVecNear s!"{pre} Qᵀ b" qtb qtbRef tol
  checkVecNear s!"{pre} Q b" qb qbRef tol
  let Q := qq f
  for i in List.finRange m do
    for c in List.finRange n do
      if c.val < (qRef[0]!).length then
        expectNear s!"{pre} thin Q[{i},{c}] (scipy)" Q[(i, c)] (qRef[i.val]!)[c.val]! tol
      else expect s!"{pre} thin Q[{i},{c}] = 0" (Q[(i, c)] == 0) s!"{Q[(i, c)]}"
  let rec_ := qrReconError Q (rr f) A
  expect s!"{pre} max |Q R - A|" (rec_ ≤ 10 * tol) s!"{rec_}"
  let orth := qOrthError Q
  expect s!"{pre} max |Qᵀ Q - I|" (orth ≤ 10 * tol) s!"{orth}"
  let rt1 := vecDiff (apQ f qtb) b
  let rt2 := vecDiff (apQT f qb) b
  expect s!"{pre} max |Q (Qᵀ b) - b|" (rt1 ≤ 10 * tol) s!"{rt1}"
  expect s!"{pre} max |Qᵀ (Q b) - b|" (rt2 ≤ 10 * tol) s!"{rt2}"
  let dn := (vecNorm qtb - vecNorm b).abs
  expect s!"{pre} |‖Qᵀ b‖ - ‖b‖|" (dn ≤ 10 * tol) s!"{dn}"

/-- The vector `b_i = i - 20` of the 50×30 implicit-`Q` tests. -/
def qrB50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0

/-- Implicit-`Q` tests of one set of entry points (the Impl or the base ones); throws on failure.
References: `scipy.linalg.qr(A)` (full `Q`) and `mode='economic'` (SciPy 1.16.2), computed by
`reference/plan_values.py`. -/
def checkQWith (pre : String)
    (fac : {m n : ℕ} → Float^[Fin m, Fin n] → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n))
    (apQT apQ : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[m] →
      Float^[m])
    (qq : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[Fin m, Fin n])
    (rr : {m n : ℕ} → SciLeanReborn.LinearAlgebra.QR Float (Fin m) (Fin n) → Float^[Fin n, Fin n]) :
    IO Unit := do
  -- `Examples.qr`'s 4×3 matrix and `b = [1, 2, 3, 4]`; entries of size at most 5, references
  -- compared at `1e-13` (`Qᵀ b` has two entries at the `1e-16` level, which SciPy computes as
  -- `-6.7e-16` and `-4.4e-16`), the identities at `1e-12`
  checkQCase s!"{pre} 4×3" fac apQT apQ qq rr
    (⊞[[1.0, 0.0, 1.0], [1.0, 1.0, 0.0], [1.0, 2.0, 1.0], [1.0, 3.0, 3.0]] : Float^[4, 3])
    ⊞[1.0, 2.0, 3.0, 4.0]
    [-5.0, -2.23606797749979, -6.661338147750939e-16, -4.440892098500626e-16]
    [3.0139217472693502, -4.1921849811470215, 0.8147406754855684, -1.6364774416078987]
    [[-0.5, 0.6708203932499368, 0.5275043787166296],
      [-0.5, 0.22360679774997894, -0.5934424260562084],
      [-0.5, -0.223606797749979, -0.3956282840374722],
      [-0.5, -0.6708203932499369, 0.46156633137705083]] 1e-13
  -- the wide 2×3 matrix, `b = [1, -2]`: `Q` is 2×2 (our thin `Q` has a zero third column)
  checkQCase s!"{pre} wide 2×3" fac apQT apQ qq rr (⊞[[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] :
      Float^[2, 3]) ⊞[1.0, -2.0]
    [1.697749375254331, -1.4552137502179976] [1.697749375254331, -1.4552137502179976]
    [[-0.24253562503633308, -0.970142500145332], [-0.970142500145332, 0.24253562503633286]] 1e-13
  -- `[[2,1],[0,3],[0,4]]` (`τ₀ = 0`, so `H₀ = 1`), `b = [1, 2, 3]`
  checkQCase s!"{pre} zero subcolumn" fac apQT apQ qq rr (⊞[[2.0, 1.0], [0.0, 3.0], [0.0, 4.0]] :
      Float^[3, 2]) ⊞[1.0, 2.0, 3.0]
    [1.0, -3.6000000000000005, 0.19999999999999984]
    [1.0, -3.6000000000000005, 0.19999999999999973]
    [[1.0, 0.0], [0.0, -0.6000000000000001], [0.0, -0.8]] 1e-13
  -- the 50×30 matrix with `b_i = i - 20` (`‖b‖ = 106.88779163215975`): sums and some entries
  let f := fac qrA50
  let qtb := apQT f qrB50
  let qb := apQ f qrB50
  let Q := qq f
  let sumv {k : ℕ} (v : Float^[k]) := (List.finRange k).foldl (fun s i => s + v[i]) (0 : Float)
  let sumabsv {k : ℕ} (v : Float^[k]) :=
    (List.finRange k).foldl (fun s i => s + v[i].abs) (0 : Float)
  -- entries of size up to 35, sums of 50 of them, condition number 7.44: relative `1e-10`
  expectRel s!"{pre} 50×30 sum Qᵀ b (scipy)" (sumv qtb) 255.72834385037834 1e-10
  expectRel s!"{pre} 50×30 sum |Qᵀ b| (scipy)" (sumabsv qtb) 648.7462988279635 1e-10
  expectRel s!"{pre} 50×30 sum Q b (scipy)" (sumv qb) 148.3402970972415 1e-10
  expectRel s!"{pre} 50×30 sum |Q b| (scipy)" (sumabsv qb) 557.9440266246785 1e-10
  for (k, want) in [((0 : Fin 50), 11.345328457293402), (10, 30.189898185092204),
      (29, 33.33335731661997), (30, -17.000660681048274), (49, 23.997641920267707)] do
    expectRel s!"{pre} 50×30 (Qᵀ b)[{k}] (scipy)" qtb[k] want 1e-10
  for (k, want) in [((0 : Fin 50), 9.400060861202963), (10, 9.946726578360064),
      (29, 8.512236807240463), (30, -2.706910233316849), (49, 2.2430380105462726)] do
    expectRel s!"{pre} 50×30 (Q b)[{k}] (scipy)" qb[k] want 1e-10
  -- the thin `Q`: entries at absolute `1e-12`; the sum (1.51, against `Σ|Q| = 172.9`) at the scale
  -- of `Σ|Q|`, absolute `1e-10 · 172.9`
  let mut sumQ : Float := 0
  let mut sumAbsQ : Float := 0
  for i in List.finRange 50 do
    for c in List.finRange 30 do
      sumQ := sumQ + Q[(i, c)]
      sumAbsQ := sumAbsQ + Q[(i, c)].abs
  expectNear s!"{pre} 50×30 sum thin Q (scipy)" sumQ 1.5085855564898316 1.8e-8
  expectRel s!"{pre} 50×30 sum |thin Q| (scipy)" sumAbsQ 172.8854745535868 1e-10
  expectNear s!"{pre} 50×30 Q[0,0] (scipy)" Q[((0 : Fin 50), (0 : Fin 30))]
    (-0.23874849447166246) 1e-12
  expectNear s!"{pre} 50×30 Q[49,29] (scipy)" Q[((49 : Fin 50), (29 : Fin 30))]
    (-0.01697987355674338) 1e-12
  expectNear s!"{pre} 50×30 Q[10,3] (scipy)" Q[((10 : Fin 50), (3 : Fin 30))]
    0.06918678456864581 1e-12
  expectNear s!"{pre} 50×30 Q[25,17] (scipy)" Q[((25 : Fin 50), (17 : Fin 30))]
    (-0.30932413928975727) 1e-12
  -- identities: `Q R - A` and `Qᵀ Q - I` are sums of 30 terms of size at most 1 (tolerance
  -- `1e-13`); the round trips and the norm involve entries of size up to 35 (`1e-12`)
  let rec_ := qrReconError Q (rr f) qrA50
  expect s!"{pre} 50×30 max |Q R - A|" (rec_ ≤ 1e-13) s!"{rec_}"
  let orth := qOrthError Q
  expect s!"{pre} 50×30 max |Qᵀ Q - I|" (orth ≤ 1e-13) s!"{orth}"
  let rt1 := vecDiff (apQ f qtb) qrB50
  let rt2 := vecDiff (apQT f qb) qrB50
  expect s!"{pre} 50×30 max |Q (Qᵀ b) - b|" (rt1 ≤ 1e-12) s!"{rt1}"
  expect s!"{pre} 50×30 max |Qᵀ (Q b) - b|" (rt2 ≤ 1e-12) s!"{rt2}"
  let dn := (vecNorm qtb - vecNorm qrB50).abs
  expect s!"{pre} 50×30 |‖Qᵀ b‖ - ‖b‖|" (dn ≤ 1e-12) s!"{dn}"
  -- column 2 of the thin `Q` is `Q e₂` (exactly the same kernel: tolerance `1e-15`)
  let e2 : Float^[50] := Tensor.ofFn fun i : Fin 50 => if i.val = 2 then 1.0 else 0.0
  let qe2 := apQ f e2
  for i in List.finRange 50 do
    expectNear s!"{pre} 50×30 Q e₂ = thin Q column 2, entry {i}" qe2[i] Q[(i, (2 : Fin 30))] 1e-15

/-- Givens rotation tests of one entry point `g` (the Impl or the base one); throws on failure.
The values are closed forms. -/
def checkGivensWith (pre : String) (g : Float → Float → Float × Float) : IO Unit := do
  -- exact cases: `3 / 5` and `4 / 5` are correctly rounded, so tolerance `1e-15`
  let cs (name : String) (a b c s : Float) (tol : Float) : IO Unit := do
    let (c', s') := g a b
    expectNear s!"{pre} givens {name} c" c' c tol
    expectNear s!"{pre} givens {name} s" s' s tol
  cs "(3, 4)" 3 4 0.6 0.8 1e-15
  cs "(-3, 4)" (-3) 4 (-0.6) 0.8 1e-15
  cs "(-3, -4)" (-3) (-4) (-0.6) (-0.8) 1e-15
  -- `(0, 0)` gives exactly `(1, 0)`; `(0, -2)` and `(-5, 0)` are exact (`r ≥ 0` keeps the signs)
  expect s!"{pre} givens (0, 0)" (g 0 0 == (1, 0))
  expect s!"{pre} givens (0, -2)" (g 0 (-2) == (0, -1)) s!"{g 0 (-2)}"
  expect s!"{pre} givens (-5, 0)" (g (-5) 0 == (-1, 0)) s!"{g (-5) 0}"
  -- `a² + b²` would overflow (`2e600`) or underflow (`2e-600`): `(√½, √½)` to `1e-15`
  cs "(1e300, 1e300)" 1e300 1e300 0.7071067811865476 0.7071067811865476 1e-15
  cs "(1e-300, 1e-300)" 1e-300 1e-300 0.7071067811865476 0.7071067811865476 1e-15
  cs "(-1e300, 1e300)" (-1e300) 1e300 (-0.7071067811865476) 0.7071067811865476 1e-15
  -- `c² + s² = 1` (`1e-15`), `c a + s b` = the hypotenuse (relative `2e-15`) and
  -- `-s a + c b = 0` (`1e-15` times the hypotenuse), for pairs with a known hypotenuse
  for (a, b, h) in [(5.0, 12.0, 13.0), (-8.0, 15.0, 17.0), (20.0, -21.0, 29.0), (0.0, 5.0, 5.0),
      (3e150, 4e150, 5e150), (-3e-150, 4e-150, 5e-150), (1.0, 2.0, Float.sqrt 5.0),
      (1e-5, 1e-5, 1e-5 * Float.sqrt 2.0)] do
    let (c, s) := g a b
    expect s!"{pre} givens ({a}, {b}) c² + s² = 1" ((c * c + s * s - 1).abs ≤ 1e-15)
      s!"{c * c + s * s - 1}"
    expectRel s!"{pre} givens ({a}, {b}) c a + s b" (c * a + s * b) h 2e-15
    expect s!"{pre} givens ({a}, {b}) -s a + c b = 0" ((-s * a + c * b).abs ≤ 1e-15 * h)
      s!"{-s * a + c * b}"
    expect s!"{pre} givens ({a}, {b}) c a + s b ≥ 0" (0 ≤ c * a + s * b)

/-- The 50×10 least squares matrix `(((13 i + 29 j + 7 i j + 3 i²) % 31) - 15) / 15` (full rank,
condition number 2.62). -/
def lstsqA50 : Float^[50, 10] := Tensor.ofFn fun ij : Fin 50 × Fin 10 =>
  let i := ij.1.val
  let j := ij.2.val
  (((13 * i + 29 * j + 7 * i * j + 3 * i * i) % 31 : ℕ).toFloat - 15.0) / 15.0

/-- The right-hand side `(((5 i + 3) % 17) - 8) / 4` of the 50×10 least squares problem. -/
def lstsqB50 : Float^[50] := Tensor.ofFn fun i : Fin 50 =>
  (((5 * i.val + 3) % 17 : ℕ).toFloat - 8.0) / 4.0

/-- The maximum absolute entry of the normal-equation residual `Aᵀ (A x - b)`. -/
def normalResidual {m n : ℕ} (A : Float^[m, n]) (x : Float^[n]) (b : Float^[m]) : Float :=
  let r : List Float := (List.finRange m).map fun i =>
    (List.finRange n).foldl (fun s j => s + A[(i, j)] * x[j]) (0 : Float) - b[i]
  (List.finRange n).foldl (fun e j =>
    max e ((List.finRange m).foldl (fun s i => s + A[(i, j)] * r[i.val]!) (0 : Float)).abs) 0

/-- Least squares tests of one entry point `ls` (the Impl or the base one); throws on failure.
References: `numpy.linalg.lstsq` (NumPy 2.3.3), computed by `reference/plan_values.py`. -/
def checkLstsqWith (pre : String)
    (ls : {m n : ℕ} → Float^[Fin m, Fin n] → Float^[m] → Option (Float^[n])) : IO Unit := do
  -- a line through (0, 1), (1, 2), (2, 2), (3, 4): the exact answer is (0.9, 0.9); tolerance
  -- `1e-14` (entries of size 4)
  let L : Float^[4, 2] := ⊞[[1.0, 0.0], [1.0, 1.0], [1.0, 2.0], [1.0, 3.0]]
  match ls L ⊞[1.0, 2.0, 2.0, 4.0] with
  | none => throw <| IO.userError s!"test failed: {pre} lstsq line fit returned none"
  | some x => checkVecNear s!"{pre} lstsq line fit x" x [0.9, 0.9] 1e-14
  -- the 50×10 problem: `x` entry by entry at absolute `1e-12` (condition number 2.62, `x` of size
  -- below 0.6), the sum at relative `1e-10`, `‖A x - b‖` at relative `1e-12`, and the
  -- normal-equation residual `max |Aᵀ (A x - b)|` at `1e-12` (NumPy gets `9.7e-15`; sums of 50
  -- terms of size at most 8)
  match ls lstsqA50 lstsqB50 with
  | none => throw <| IO.userError s!"test failed: {pre} lstsq 50×10 returned none"
  | some x =>
    checkVecNear s!"{pre} lstsq 50×10 x" x [0.01635556150606756, -0.24070867096883342,
      -0.07188259273690653, -0.15759868566143467, 0.014595605580144944, 0.07953209797660891,
      0.08095168774447396, 0.5298601996107511, -0.23618751292266868, 0.24013973783434883] 1e-12
    expectRel s!"{pre} lstsq 50×10 sum x (numpy)"
      ((List.finRange 10).foldl (fun s j => s + x[j]) (0 : Float)) 0.25505742796255193 1e-10
    let res := (List.finRange 50).foldl (fun s i =>
      let r := (List.finRange 10).foldl (fun s j => s + lstsqA50[(i, j)] * x[j]) (0 : Float) -
        lstsqB50[i]
      s + r * r) (0 : Float)
    expectRel s!"{pre} lstsq 50×10 ‖A x - b‖ (numpy)" res.sqrt 8.106089974653637 1e-12
    let nr := normalResidual lstsqA50 x lstsqB50
    expect s!"{pre} lstsq 50×10 max |Aᵀ (A x - b)|" (nr ≤ 1e-12) s!"{nr}"
  -- a square nonsingular system (the pivoting 3×3 matrix of the LU tests): numpy gives
  -- `[1.6667, 0.6667, -0.3333]` with rounding errors of `1e-15`; it must agree with `LU.solve`
  let S : Float^[3, 3] := ⊞[[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]]
  let sb : Float^[3] := ⊞[1.0, 2.0, 3.0]
  match ls S sb, LU.factor S with
  | some x, some f =>
    checkVecNear s!"{pre} lstsq 3×3 x" x [1.6666666666666667, 0.6666666666666661,
      -0.333333333333334] 1e-13
    let y := LU.solve f sb
    expect s!"{pre} lstsq 3×3 agrees with LU.solve" (vecDiff x y ≤ 1e-13) s!"{vecDiff x y}"
  | _, _ => throw <| IO.userError s!"test failed: {pre} lstsq 3×3 returned none"
  -- a wide matrix gives `none`
  expect s!"{pre} lstsq wide 2×3" (ls (⊞[[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] : Float^[2, 3])
    ⊞[1.0, 2.0]).isNone
  -- a zero column gives an exactly zero `R` diagonal entry, so `none` (also the zero matrix)
  expect s!"{pre} lstsq zero column" (ls (⊞[[1.0, 0.0], [2.0, 0.0], [3.0, 0.0]] : Float^[3, 2])
    ⊞[1.0, 2.0, 3.0]).isNone
  expect s!"{pre} lstsq zero first column" (ls (⊞[[0.0, 1.0], [0.0, 2.0], [0.0, 4.0]] :
    Float^[3, 2]) ⊞[1.0, 2.0, 3.0]).isNone
  expect s!"{pre} lstsq zero matrix" (ls (⊞[[0.0, 0.0], [0.0, 0.0]] : Float^[2, 2])
    ⊞[1.0, 2.0]).isNone
  -- GAP(N18): collinear nonzero columns are not tested for `none`: the computed `R` diagonal is a
  -- rounding-level nonzero at `Float`, so `lstsq` returns `some` (garbage), not `none`

/-- Compares a Hessenberg reduction `h` with `scipy.linalg.hessenberg(A, calc_q=True)`, entry by
entry at the absolute tolerance `tol`; the entries below the first subdiagonal of `H` must be
exactly `0`. -/
def checkHessResult {n : ℕ} (pre : String)
    (h : SciLeanReborn.LinearAlgebra.Hessenberg Float (Fin n)) (Href Qref : List (List Float))
    (tol : Float) : IO Unit := do
  for i in List.finRange n do
    for j in List.finRange n do
      expectNear s!"{pre} H[{i},{j}] (scipy)" h.h[(i, j)] (Href[i.val]!)[j.val]! tol
      expectNear s!"{pre} Q[{i},{j}] (scipy)" h.q[(i, j)] (Qref[i.val]!)[j.val]! tol
      if i.val > j.val + 1 then
        expect s!"{pre} H[{i},{j}] = 0 below the subdiagonal" (h.h[(i, j)] == 0) s!"{h.h[(i, j)]}"

/-- The maximum absolute entry of `Q H Qᵀ - A`. -/
def hessReconError {n : ℕ} (Q H A : Float^[Fin n, Fin n]) : Float :=
  let qh : Fin n → Fin n → Float := fun i j =>
    (List.finRange n).foldl (fun s k => s + Q[(i, k)] * H[(k, j)]) 0
  (List.finRange n).foldl (fun e i =>
    (List.finRange n).foldl (fun e j =>
      let s := (List.finRange n).foldl (fun s k => s + qh i k * Q[(j, k)]) (0 : Float)
      max e (s - A[(i, j)]).abs) e) 0

/-- The maximum absolute entry of `Qᵀ Q - I`. -/
def hessOrthError {n : ℕ} (Q : Float^[Fin n, Fin n]) : Float :=
  (List.finRange n).foldl (fun e c =>
    (List.finRange n).foldl (fun e d =>
      let s := (List.finRange n).foldl (fun s i => s + Q[(i, c)] * Q[(i, d)]) (0 : Float)
      max e (s - if c = d then 1 else 0).abs) e) 0

/-- The 50×50 matrix of the Hessenberg tests, `((37 i + 91 j + 17 i j + 5 i² j) % 101 - 50) / 50`
(nonsymmetric, full rank, condition number 1589). -/
def hessA50 : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
  let i := ij.1.val
  let j := ij.2.val
  (((37 * i + 91 * j + 17 * i * j + 5 * i * i * j) % 101 : ℕ).toFloat - 50.0) / 50.0

/-- Hessenberg reduction tests of one entry point (the Impl or the base one); throws on failure.
The references are `scipy.linalg.hessenberg(A, calc_q=True)` (SciPy 1.16.2), computed by
`reference/plan_values.py`; `dgehrd` and `hessenberg` use the same `dlarfg` convention, so the
signs agree. -/
def checkHessenbergWith (pre : String)
    (hess : {n : ℕ} → Float^[Fin n, Fin n] → SciLeanReborn.LinearAlgebra.Hessenberg Float (Fin n)) :
    IO Unit := do
  -- a generic 5×5 matrix: entries of size at most 6, tolerance `1e-13`
  checkHessResult s!"{pre} 5×5" (hess (⊞[[1.0, 2.0, 3.0, 4.0, 5.0], [2.0, -1.0, 0.0, 3.0, 1.0],
      [4.0, 1.0, 2.0, -2.0, 0.0], [0.5, 3.0, -1.0, 1.0, 2.0], [3.0, 0.0, 2.0, 1.0, -4.0]] :
      Float^[5, 5]))
    [[1.0, -6.101702158477519, -0.8137575728259553, -3.549792534733593, 1.872432199640037],
      [-5.408326913195984, 1.1880341880341876, 2.1564752607409714, -1.6067438506660574,
        0.9231954895618864],
      [0.0, 2.1119587211536155, -3.2484357734120266, 2.6516513086812847, 0.823452724854919],
      [0.0, 0.0, 1.8319638555126345, 3.017145221757015, -0.19869795298867796],
      [0.0, 0.0, 0.0, 1.5941045049384255, -2.9567436363791764]]
    [[1.0, 0.0, 0.0, 0.0, 0.0],
      [0.0, -0.3698001308168193, -0.010850100971012596, -0.37389384361400363, -0.8504901717623369],
      [0.0, -0.7396002616336387, -0.371896564316782, 0.5548840705494765, 0.08238972442768755],
      [0.0, -0.09245003270420483, -0.6921616136680546, -0.6359187581697429, 0.32859188216582363],
      [0.0, -0.554700196225229, 0.6184557553477269, -0.38459640529500905, 0.40237516824367053]]
    1e-13
  -- GAP(N18): a column that is zero below the subdiagonal (`Pⱼ = 1`, here `j = 0`), tested by
  -- the exact test `s = 0`; `Q` keeps its first two columns (SciPy has `-0` entries, equal to `0`)
  checkHessResult s!"{pre} 5×5 zero column" (hess (⊞[[1.0, 2.0, 3.0, 4.0, 5.0],
      [2.0, -1.0, 0.0, 3.0, 1.0], [0.0, 1.0, 2.0, -2.0, 0.0], [0.0, 3.0, -1.0, 1.0, 2.0],
      [0.0, 0.0, 2.0, 1.0, -4.0]] : Float^[5, 5]))
    [[1.0, 2.0, -4.743416490252569, -2.6952873670596595, 4.498380376198594],
      [2.0, -1.0, -2.846049894151541, -1.3775913209416033, -0.047351372381037704],
      [0.0, -3.1622776601683795, 0.19999999999999996, 1.6857088567649465, -0.9583243971767681],
      [0.0, 0.0, 2.1118712081942874, -1.4825112107623322, 2.210758238655831],
      [0.0, 0.0, 0.0, 4.424352600773697, 0.28251121076233177]]
    [[1.0, 0.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0, 0.0],
      [0.0, 0.0, -0.316227766016838, 0.6289003856472537, 0.7102705857155676],
      [0.0, 0.0, -0.9486832980505138, -0.209633461882418, -0.2367568619051892],
      [0.0, 0.0, 0.0, -0.7486909352943497, 0.6629192133345297]]
    1e-13
  -- 1×1 and 2×2: no reflector, `H = A` and `Q = 1` exactly
  checkHessResult s!"{pre} 1×1" (hess (⊞[[3.0]] : Float^[1, 1])) [[3.0]] [[1.0]] 0
  checkHessResult s!"{pre} 2×2" (hess (⊞[[1.0, 2.0], [3.0, 4.0]] : Float^[2, 2]))
    [[1.0, 2.0], [3.0, 4.0]] [[1.0, 0.0], [0.0, 1.0]] 0
  -- the 50×50 matrix: identities at `1e-12` (SciPy: `1.8e-15` and `7.8e-16`), sums at relative
  -- `1e-10` (the sums of `H` and `Q` cancel to `-34.4` and `2.68` against `Σ|·| = 724` and `276`,
  -- so they are compared at absolute `1e-10 · Σ|·|`), a few entries
  let hs := hess hessA50
  let mut sumH : Float := 0
  let mut sumAbsH : Float := 0
  let mut sumQ : Float := 0
  let mut sumAbsQ : Float := 0
  for i in List.finRange 50 do
    for j in List.finRange 50 do
      sumH := sumH + hs.h[(i, j)]
      sumAbsH := sumAbsH + hs.h[(i, j)].abs
      sumQ := sumQ + hs.q[(i, j)]
      sumAbsQ := sumAbsQ + hs.q[(i, j)].abs
      if i.val > j.val + 1 then
        expect s!"{pre} 50×50 H[{i},{j}] = 0 below the subdiagonal" (hs.h[(i, j)] == 0)
          s!"{hs.h[(i, j)]}"
  let recon := hessReconError hs.q hs.h hessA50
  let orth := hessOrthError hs.q
  expect s!"{pre} 50×50 max |Q H Qᵀ - A|" (recon ≤ 1e-12) s!"{recon}"
  expect s!"{pre} 50×50 max |Qᵀ Q - I|" (orth ≤ 1e-12) s!"{orth}"
  expectNear s!"{pre} 50×50 sum H (scipy)" sumH (-34.37921508977087) 7.3e-8
  expectRel s!"{pre} 50×50 sum |H| (scipy)" sumAbsH 723.6065706735003 1e-10
  expectNear s!"{pre} 50×50 sum Q (scipy)" sumQ 2.6764414174599125 2.8e-8
  expectRel s!"{pre} 50×50 sum |Q| (scipy)" sumAbsQ 275.6713510836668 1e-10
  let trH := (List.finRange 50).foldl (fun s i => s + hs.h[(i, i)]) (0 : Float)
  expectNear s!"{pre} 50×50 trace H (scipy)" trH (-5.4599999999999955) 1e-12
  expectNear s!"{pre} 50×50 H[1,0] (scipy)" hs.h[((1 : Fin 50), (0 : Fin 50))] 4.067382450667751
    1e-12
  expectNear s!"{pre} 50×50 H[10,9] (scipy)" hs.h[((10 : Fin 50), (9 : Fin 50))]
    (-3.061098671074922) 1e-11
  expectNear s!"{pre} 50×50 H[49,49] (scipy)" hs.h[((49 : Fin 50), (49 : Fin 50))]
    (-0.607045227081644) 1e-11
  expectNear s!"{pre} 50×50 H[0,49] (scipy)" hs.h[((0 : Fin 50), (49 : Fin 50))]
    0.18362084494795017 1e-11
  expectNear s!"{pre} 50×50 H[49,48] (scipy)" hs.h[((49 : Fin 50), (48 : Fin 50))]
    0.14207135795492917 1e-11
  expectNear s!"{pre} 50×50 Q[1,1] (scipy)" hs.q[((1 : Fin 50), (1 : Fin 50))]
    (-0.06392317495427924) 1e-12
  expectNear s!"{pre} 50×50 Q[25,10] (scipy)" hs.q[((25 : Fin 50), (10 : Fin 50))]
    (-0.03559662495420661) 1e-12
  expectNear s!"{pre} 50×50 Q[49,49] (scipy)" hs.q[((49 : Fin 50), (49 : Fin 50))]
    (-0.03054211325760335) 1e-12

/-- A `Schur` value built by hand from `t` (the other fields are arbitrary). -/
def handSchur {n : ℕ} (t : Float^[Fin n, Fin n]) (st : SciLeanReborn.LinearAlgebra.Status) :
    SciLeanReborn.LinearAlgebra.Schur Float (Fin n) :=
  { q := t, t := t, status := st, iterations := 7 }

/-- Compares the eigenvalues `(re, im)` read by `eig` from the hand-made factor `t` with the
reference lists, at the absolute tolerance `tol`. -/
def checkEigs {n : ℕ} (pre : String)
    (eig : {n : ℕ} → SciLeanReborn.LinearAlgebra.Schur Float (Fin n) → Float^[Fin n] × Float^[Fin n])
    (t : Float^[Fin n, Fin n]) (st : SciLeanReborn.LinearAlgebra.Status) (re im : List Float)
    (tol : Float) : IO Unit := do
  let e := eig (handSchur t st)
  checkVecNear s!"{pre} re" e.1 re tol
  checkVecNear s!"{pre} im" e.2 im tol

/-- `Schur.eigenvalues` tests of one entry point (the Impl or the base one); throws on failure. The
references are `numpy.linalg.eigvals` (NumPy 2.3.3) of the same matrices, `reference/plan_values.py`;
the factors are built by hand, with `status` and `iterations` arbitrary. For a real `2 × 2` block
NumPy lists the smaller eigenvalue first, ours is `mid + √δ` first. -/
def checkEigenvaluesWith (pre : String)
    (eig : {n : ℕ} → SciLeanReborn.LinearAlgebra.Schur Float (Fin n) → Float^[Fin n] × Float^[Fin n]) :
    IO Unit := do
  -- an upper triangular 3×3: the diagonal, imaginary parts exactly `0`
  checkEigs s!"{pre} eigenvalues triangular 3×3" eig
    (⊞[[2.0, 1.0, 3.0], [0.0, -1.0, 4.0], [0.0, 0.0, 5.0]] : Float^[3, 3]) .converged
    [2.0, -1.0, 5.0] [0.0, 0.0, 0.0] 0
  -- the standardized complex block: `1 ± i √10`, positive imaginary part first
  checkEigs s!"{pre} eigenvalues complex block" eig
    (⊞[[1.0, -5.0], [2.0, 1.0]] : Float^[2, 2]) .converged
    [1.0, 1.0] [3.1622776601683795, -3.1622776601683795] 1e-15
  -- a 4×4 with a complex block between two 1×1 blocks (the entries above the blocks and the
  -- zero below the first subdiagonal entries are not read)
  checkEigs s!"{pre} eigenvalues 4×4" eig
    (⊞[[3.0, 1.0, 2.0, 1.0], [0.0, 1.0, -5.0, 2.0], [0.0, 2.0, 1.0, 0.5], [0.0, 0.0, 0.0, -2.0]] :
      Float^[4, 4]) .maxIter
    [3.0, 1.0, 1.0, -2.0] [0.0, 3.1622776601683795, -3.1622776601683795, 0.0] 1e-15
  -- a 2×2 block with `δ = 8.25 ≥ 0`: `2.5 ± √8.25`, the larger first (NumPy has the other order)
  checkEigs s!"{pre} eigenvalues real 2×2 block" eig
    (⊞[[1.0, 2.0], [3.0, 4.0]] : Float^[2, 2]) .converged
    [5.372281323269014, -0.3722813232690143] [0.0, 0.0] 1e-14
  -- the 1×1 and 0×0 cases
  checkEigs s!"{pre} eigenvalues 1×1" eig (⊞[[7.0]] : Float^[1, 1]) .converged [7.0] [0.0] 0
  let e0 := eig (handSchur (0 : Float^[Fin 0, Fin 0]) .converged)
  expect s!"{pre} eigenvalues 0×0" ((List.finRange 0).all fun i => e0.1[i] == 0 && e0.2[i] == 0)

/-- The entry `(i, j)` of the flat row-major `n × n` matrix `a` (`0` out of range). -/
def fent {n : ℕ} (a : Float^[n * n]) (i j : ℕ) : Float :=
  if h : i < n ∧ j < n then a.get (QR.flatIdx n n i j h.1 h.2) else 0

/-- The flat row-major copy of `A`. -/
def flatOf {n : ℕ} (A : Float^[Fin n, Fin n]) : Float^[n * n] := A.reindex (J := Fin (n * n))

/-- The maximum absolute entry of `Qᵀ A Q - T`, for flat `n × n` matrices. -/
def flatSimError (n : ℕ) (a t q : Float^[n * n]) : Float :=
  let aq : ℕ → ℕ → Float := fun i j =>
    (List.range n).foldl (fun s k => s + fent a i k * fent q k j) 0
  (List.range n).foldl (fun e i =>
    (List.range n).foldl (fun e j =>
      let s := (List.range n).foldl (fun s k => s + fent q k i * aq k j) (0 : Float)
      max e (s - fent t i j).abs) e) 0

/-- The maximum absolute entry of `Qᵀ Q - I`, for a flat `n × n` matrix. -/
def flatOrthError (n : ℕ) (q : Float^[n * n]) : Float :=
  (List.range n).foldl (fun e c =>
    (List.range n).foldl (fun e d =>
      let s := (List.range n).foldl (fun s i => s + fent q i c * fent q i d) (0 : Float)
      max e (s - if c = d then 1 else 0).abs) e) 0

/-- Whether the entries below the first subdiagonal of the flat `n × n` matrix `t` are exactly `0`. -/
def flatBelowZero (n : ℕ) (t : Float^[n * n]) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => i ≤ j + 1 || fent t i j == 0

/-- Compares the flat `n × n` matrix `a` with `ref` entry by entry at the absolute tolerance `tol`. -/
def checkFlat (pre : String) (n : ℕ) (a : Float^[n * n]) (ref : List (List Float)) (tol : Float) :
    IO Unit := do
  for i in List.range n do
    for j in List.range n do
      expectNear s!"{pre}[{i},{j}]" (fent a i j) ((ref[i]!)[j]!) tol

/-- `lanv2` on the `2 × 2` matrix `B` against `scipy.linalg.schur(B, output='real')` (`T` and `Z`,
absolute `tol`); `real` says which branch: `t[1,0] = 0` exactly, or an equal diagonal with
`b c < 0`. -/
def checkLanv2 (pre : String) (B : Float^[2, 2]) (Tref Zref : List (List Float)) (real : Bool)
    (tol : Float) : IO Unit := do
  let r := Schur.lanv2 2 0 (by decide) (flatOf B) (Hessenberg.identity 2)
  checkFlat s!"{pre} T (scipy)" 2 r.1 Tref tol
  checkFlat s!"{pre} Z (scipy)" 2 r.2 Zref tol
  if real then
    expect s!"{pre} t[1,0] = 0" (fent r.1 1 0 == 0) s!"{fent r.1 1 0}"
  else
    expect s!"{pre} t[0,0] = t[1,1]" (fent r.1 0 0 == fent r.1 1 1)
      s!"{fent r.1 0 0}, {fent r.1 1 1}"
    expect s!"{pre} b c < 0" (fent r.1 0 1 * fent r.1 1 0 < 0)

/-- Runs `steps` Francis steps on the full window of the 6×6 upper Hessenberg matrix `A` from
`Q = 1` (`exc it` chooses the exceptional shift at step `it`), checking after every step
`max |Qᵀ A Q - T| ≤ 1e-12`, `max |Qᵀ Q - I| ≤ 1e-13` and exact zeros below the subdiagonal.
Returns the final `T` and the first step after which `|t[5,4]|` or `|t[4,3]|` is below `1e-12`. -/
def runFrancis (pre : String) (A : Float^[6, 6]) (exc : ℕ → Bool) (steps : ℕ) :
    IO (Float^[6 * 6] × Option ℕ) := do
  let a := flatOf A
  let mut t := a
  let mut q : Float^[6 * 6] := Hessenberg.identity 6
  let mut v : Float^[6] := 0
  let mut first : Option ℕ := none
  for it in List.range steps do
    let r := Schur.francisStep 6 0 6 ⟨by decide, by decide⟩ (exc it) t q v
    t := r.1
    q := r.2.1
    v := r.2.2
    let sim := flatSimError 6 a t q
    let orth := flatOrthError 6 q
    expect s!"{pre} step {it + 1} max |Qᵀ A Q - T|" (sim ≤ 1e-12) s!"{sim}"
    expect s!"{pre} step {it + 1} max |Qᵀ Q - I|" (orth ≤ 1e-13) s!"{orth}"
    expect s!"{pre} step {it + 1} zeros below the subdiagonal" (flatBelowZero 6 t)
    if first.isNone && ((fent t 5 4).abs < 1e-12 || (fent t 4 3).abs < 1e-12) then
      first := some (it + 1)
  return (t, first)

/-- The upper Hessenberg 6×6 matrix `F1` of the Francis tests: its trailing entries converge to a
complex pair (`0.926 ± 0.691 i`). -/
def francisF1 : Float^[6, 6] := ⊞[[4.0, 1.0, -2.0, 3.0, 0.5, 1.0], [3.0, 2.0, 1.0, -1.0, 2.0, 0.0],
  [0.0, -1.0, 3.0, 2.0, 1.0, 1.0], [0.0, 0.0, 2.0, -2.0, 1.0, 3.0], [0.0, 0.0, 0.0, 1.5, 1.0, -1.0],
  [0.0, 0.0, 0.0, 0.0, 2.0, -3.0]]

/-- The upper Hessenberg 6×6 matrix `F2` of the Francis tests: real eigenvalues, `t[5,5]` converges
to `-5.0213`. -/
def francisF2 : Float^[6, 6] := ⊞[[2.0, 1.0, 0.5, -1.0, 0.25, 1.0], [1.0, 3.0, 1.0, 0.5, -1.0, 2.0],
  [0.0, 1.0, -1.0, 2.0, 1.0, 0.5], [0.0, 0.0, 1.0, 4.0, -1.0, 1.0], [0.0, 0.0, 0.0, 0.5, 6.0, 1.0],
  [0.0, 0.0, 0.0, 0.0, 0.25, -5.0]]

/-- The 4×4 orthogonal `Q` of the `lanv2` 4×4 tests (`0.6`, `0.8` rotations). -/
def lanv2Q4 : Float^[4, 4] := ⊞[[0.6, 0.0, 0.8, 0.0], [0.0, 0.6, 0.0, -0.8], [-0.8, 0.0, 0.6, 0.0],
  [0.0, 0.8, 0.0, 0.6]]

/-- Tests of the kernels of the QR algorithm (`Schur.lanv2`, `Schur.francisStep`, Impl only);
throws on failure. The `lanv2` references are `scipy.linalg.schur(B, output='real')` (SciPy 1.16.2),
which computes `n = 2` by `dlanv2`; the Francis steps are checked by their identities, and the
converged trailing entries against `numpy.linalg.eigvals` (NumPy 2.3.3), `reference/plan_values.py`. -/
def checkSchurKernels : IO Unit := do
  -- `lanv2` on 2×2 blocks, both signs of `p` (real) and of `σ` (complex), at `1e-14`
  checkLanv2 "lanv2 real p<0" ⊞[[1.0, 2.0], [3.0, 4.0]]
    [[-0.3722813232690143, -1.0], [0.0, 5.372281323269014]]
    [[-0.8245648401323938, -0.5657674649689923], [0.5657674649689923, -0.8245648401323938]] true 1e-14
  checkLanv2 "lanv2 real p>0" ⊞[[4.0, 1.0], [-0.5, -1.0]]
    [[3.8979157616563596, 1.5], [0.0, -0.8979157616563598]]
    [[0.9948297791265112, 0.10155644028370174], [-0.10155644028370174, 0.9948297791265112]] true 1e-14
  checkLanv2 "lanv2 complex σ<0" ⊞[[4.0, -5.0], [2.0, 1.5]]
    [[2.75, -5.452562418976663], [1.5474375810233363, 2.75]]
    [[0.9402715776831116, -0.3404252637530183], [0.3404252637530183, 0.9402715776831116]] false 1e-14
  checkLanv2 "lanv2 complex σ>0" ⊞[[-2.0, 3.0], [-1.0, 0.5]]
    [[-0.75, 3.6007810593582126], [-0.3992189406417878, -0.75]]
    [[0.9013032363068559, -0.4331887304891343], [0.4331887304891343, 0.9013032363068559]] false 1e-14
  -- an already standard complex block (`a = d`, `b c < 0`): unchanged, exactly
  checkLanv2 "lanv2 standard" ⊞[[0.5, -1.25], [3.0, 0.5]] [[0.5, -1.25], [3.0, 0.5]]
    [[1.0, 0.0], [0.0, 1.0]] false 0
  -- 4×4 with the block at rows 1, 2: the rest of `T` (`G4ᵀ T4 G4`) and `Q` (`Q4 G4`) is rotated too
  let r := Schur.lanv2 4 1 (by decide) (flatOf (⊞[[2.0, 1.0, -1.0, 0.5], [1.5, 1.0, 2.0, 1.0],
    [0.0, 3.0, 4.0, -2.0], [0.0, 0.0, 0.75, -1.0]] : Float^[4, 4])) (flatOf lanv2Q4)
  checkFlat "lanv2 4×4 real T (scipy)" 4 r.1
    [[2.0, -1.3903323051013863, 0.2587973751634015, 0.5],
      [-1.2368472601985907, -0.3722813232690143, -1.0, -1.9560997700703786],
      [-0.8486511974534885, 0.0, 5.372281323269014, 1.0833622152957953],
      [0.0, 0.42432559872674425, -0.6184236300992954, -1.0]] 1e-14
  checkFlat "lanv2 4×4 real Q (scipy)" 4 r.2
    [[0.6, 0.4526139719751939, -0.6596518721059151, 0.0],
      [0.0, -0.49473890407943627, -0.33946047898139536, -0.8],
      [-0.8, 0.33946047898139536, -0.49473890407943627, 0.0],
      [0.0, -0.6596518721059151, -0.4526139719751939, 0.6]] 1e-14
  expect "lanv2 4×4 real t[2,1] = 0" (fent r.1 2 1 == 0) s!"{fent r.1 2 1}"
  let r := Schur.lanv2 4 1 (by decide) (flatOf (⊞[[2.0, 1.0, -1.0, 0.5], [1.5, 4.0, -5.0, 1.0],
    [0.0, 2.0, 1.5, -2.0], [0.0, 0.0, 0.75, -1.0]] : Float^[4, 4])) (flatOf lanv2Q4)
  checkFlat "lanv2 4×4 complex T (scipy)" 4 r.1
    [[2.0, 0.5998463139300934, -1.28069684143613, 0.5],
      [1.4104073665246675, 2.75, -5.452562418976663, 0.25942105017707506],
      [-0.5106378956295274, 1.5474375810233363, 2.75, -2.2209684191192416],
      [0.0, 0.2553189478147637, 0.7052036832623337, -1.0]] 1e-14
  checkFlat "lanv2 4×4 complex Q (scipy)" 4 r.2
    [[0.6, 0.2723402110024146, 0.7522172621464893, 0.0],
      [0.0, 0.564162946609867, -0.20425515825181098, -0.8],
      [-0.8, 0.20425515825181098, 0.564162946609867, 0.0],
      [0.0, 0.7522172621464893, -0.2723402110024146, 0.6]] 1e-14
  expect "lanv2 4×4 complex t[1,1] = t[2,2]" (fent r.1 1 1 == fent r.1 2 2)
  -- Francis steps on the full window: `F1` converges to a complex pair at the bottom (`t[4,3] → 0`)
  let (t1, first1) ← runFrancis "francis F1" francisF1 (fun _ => false) 12
  expect "francis F1 deflates within 10 steps" (first1.any (· ≤ 10)) s!"{first1}"
  let a := fent t1 4 4
  let d := fent t1 5 5
  let p := (a - d) / 2
  let delta := p * p + fent t1 4 5 * fent t1 5 4
  expect "francis F1 trailing block complex" (delta < 0) s!"{delta}"
  expectNear "francis F1 trailing pair re (numpy)" ((a + d) / 2) 0.9263299397232154 1e-12
  expectNear "francis F1 trailing pair im (numpy)" (Float.sqrt (-delta)) 0.6914872041433828 1e-12
  -- `F2` converges to a real eigenvalue at the bottom (`t[5,4] → 0`)
  let (t2, first2) ← runFrancis "francis F2" francisF2 (fun _ => false) 10
  expect "francis F2 deflates within 10 steps" (first2.any (· ≤ 10)) s!"{first2}"
  expect "francis F2 t[5,4] → 0" ((fent t2 5 4).abs < 1e-12) s!"{fent t2 5 4}"
  expectNear "francis F2 t[5,5] (numpy)" (fent t2 5 5) (-5.021297604305184) 1e-12
  -- the exceptional shift (at steps 1 and 6) keeps the similarity too
  let _ ← runFrancis "francis F1 exc" francisF1 (fun it => it == 0 || it == 5) 10
  let _ ← runFrancis "francis F2 exc" francisF2 (fun it => it == 0) 6

/-- Whether the `n × n` matrix `T` is exactly upper Hessenberg and quasi-upper-triangular in the
standard form of `schur`: no two consecutive nonzero subdiagonal entries, and every `2 × 2` block
(`t[i+1, i] ≠ 0`) has an equal diagonal and `t[i, i+1] t[i+1, i] < 0`. -/
def quasiTriangular {n : ℕ} (T : Float^[Fin n, Fin n]) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    if i.val > j.val + 1 then T[(i, j)] == 0
    else if i.val = j.val + 1 && T[(i, j)] != 0 then
      T[(j, j)] == T[(i, i)] && T[(j, i)] * T[(i, j)] < 0 &&
        (List.finRange n).all fun k => !(k.val = i.val + 1 && T[(k, i)] != 0)
    else true

/-- The eigenvalues `(re, im)` sorted by `re`, then `im`. -/
def sortedEigs {n : ℕ} (e : Float^[n] × Float^[n]) : List (Float × Float) :=
  ((List.finRange n).map fun i => (e.1[i], e.2[i])).mergeSort
    fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Runs `sch` on `A` with `cfg` and checks: status `converged`, `iterations = its` (measured),
`max |Q T Qᵀ - A| ≤ 1e-12 · max |A|`, `max |Qᵀ Q - I| ≤ 1e-13`, `T` exactly upper Hessenberg and
quasi-upper-triangular, and the eigenvalues read by `eig`, sorted by `(re, im)`, against `re`, `im`
(`numpy.linalg.eigvals`, sorted the same way) at `etol` times the largest `|λ|`. -/
def checkSchurCase {n : ℕ} (pre : String)
    (sch : {n : ℕ} → Float^[Fin n, Fin n] → SciLeanReborn.LinearAlgebra.Config Float →
      SciLeanReborn.LinearAlgebra.Schur Float (Fin n))
    (eig : {n : ℕ} → SciLeanReborn.LinearAlgebra.Schur Float (Fin n) → Float^[Fin n] × Float^[Fin n])
    (A : Float^[Fin n, Fin n]) (cfg : SciLeanReborn.LinearAlgebra.Config Float) (its : ℕ)
    (re im : List Float) (etol : Float) : IO Unit := do
  let s := sch A cfg
  expect s!"{pre} converged" (s.status == .converged) s!"{repr s.status}"
  expect s!"{pre} iterations" (s.iterations == its) s!"{s.iterations}, want {its}"
  let scale := (List.finRange n).foldl (fun m i =>
    (List.finRange n).foldl (fun m j => max m A[(i, j)].abs) m) (0 : Float)
  let recon := hessReconError s.q s.t A
  let orth := hessOrthError s.q
  expect s!"{pre} max |Q T Qᵀ - A|" (recon ≤ 1e-12 * scale) s!"{recon}"
  expect s!"{pre} max |Qᵀ Q - I|" (orth ≤ 1e-13) s!"{orth}"
  expect s!"{pre} T quasi-upper-triangular" (quasiTriangular s.t)
  let e := sortedEigs (eig s)
  let lmax := re.zip im |>.foldl (fun m (a, b) => max m (Float.sqrt (a * a + b * b))) (0 : Float)
  for k in List.range n do
    let (a, b) := e[k]!
    expectNear s!"{pre} sorted eigenvalue {k} re (numpy)" a re[k]! (etol * lmax)
    expectNear s!"{pre} sorted eigenvalue {k} im (numpy)" b im[k]! (etol * lmax)

/-- The symmetric 5×5 matrix of the `schur` tests. -/
def schurSym5 : Float^[5, 5] := ⊞[[4.0, 1.0, 0.0, 2.0, 1.0], [1.0, 3.0, 1.0, 0.0, 0.0],
  [0.0, 1.0, 2.0, 1.0, 0.0], [2.0, 0.0, 1.0, 5.0, 1.0], [1.0, 0.0, 0.0, 1.0, 1.0]]

/-- `max |Q T Qᵀ - A|` in `O(n³)` (the product `Q T` is formed once). -/
def hessReconError3 {n : ℕ} (Q T A : Float^[Fin n, Fin n]) : Float :=
  let QT : Float^[Fin n, Fin n] := Tensor.ofFn fun ij : Fin n × Fin n =>
    (List.finRange n).foldl (fun s k => s + Q[(ij.1, k)] * T[(k, ij.2)]) (0 : Float)
  (List.finRange n).foldl (fun e i => (List.finRange n).foldl (fun e j =>
    max e (((List.finRange n).foldl (fun s k => s + QT[(i, k)] * Q[(j, k)]) (0 : Float)) -
      A[(i, j)]).abs) e) 0

/-- The 100×100 matrix of the `linalg.eigen` benchmark,
`(((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51` (full rank, condition number 1034). -/
def schurA100 : Float^[100, 100] := Tensor.ofFn fun ij : Fin 100 × Fin 100 =>
  let i := ij.1.val
  let j := ij.2.val
  (((13 * i + 29 * j + 7 * i * j + 3 * i * i + 11 * j * j) % 103 : ℕ).toFloat - 51.0) / 51.0

/-- `schur` tests of one entry point (the Impl or the base one, with the matching `eig`); throws on
failure. The tolerance `tol = 2.220446049250313e-16` (the `Float` machine precision) is given
explicitly: the default `tol = 0` deflates only exact zeros, see the module docstring. The
iteration counts are the measured ones. -/
def checkSchurWith (pre : String)
    (sch : {n : ℕ} → Float^[Fin n, Fin n] → SciLeanReborn.LinearAlgebra.Config Float →
      SciLeanReborn.LinearAlgebra.Schur Float (Fin n))
    (eig : {n : ℕ} → SciLeanReborn.LinearAlgebra.Schur Float (Fin n) → Float^[Fin n] × Float^[Fin n]) :
    IO Unit := do
  let cfg : SciLeanReborn.LinearAlgebra.Config Float := { tol := 2.220446049250313e-16 }
  -- `Examples.schur`'s matrix with the default config: already upper Hessenberg with `t[2,1] = 0`
  -- exactly and a standard block, so `converged` with 0 steps and `T = A` exactly
  let E : Float^[3, 3] := ⊞[[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 2.0]]
  let se := sch E {}
  expect s!"{pre} schur Examples default converged" (se.status == .converged)
  expect s!"{pre} schur Examples default 0 iterations" (se.iterations == 0) s!"{se.iterations}"
  expect s!"{pre} schur Examples default T = A"
    ((List.finRange 3).all fun i => (List.finRange 3).all fun j => se.t[(i, j)] == E[(i, j)])
  checkSchurCase s!"{pre} schur Examples" sch eig E cfg 0 [0.0, 0.0, 2.0]
    [-1.0, 1.0, 0.0] 1e-15
  -- real, complex and repeated eigenvalues
  checkSchurCase s!"{pre} schur real 3×3" sch eig
    (⊞[[4.0, 1.0, 2.0], [1.0, 3.0, 0.0], [2.0, -1.0, 1.0]] : Float^[3, 3]) cfg 1
    [-0.19258240356725276, 3.0, 5.192582403567252] [0.0, 0.0, 0.0] 1e-10
  checkSchurCase s!"{pre} schur complex 4×4" sch eig
    (⊞[[1.0, 2.0, 0.0, -1.0], [-3.0, 1.0, 1.0, 2.0], [0.0, 1.0, 2.0, 1.0], [1.0, 0.0, -1.0, 3.0]] :
      Float^[4, 4]) cfg 4
    [0.8877629364651186, 0.8877629364651186, 2.6122370635348804, 2.6122370635348804]
    [-2.4757223161207187, 2.4757223161207187, -0.9913145418727516, 0.9913145418727516] 1e-10
  checkSchurCase s!"{pre} schur repeated 4×4" sch eig
    (⊞[[2.25, -0.5, -0.25, 0.75], [0.75, 0.5, -0.75, -0.75], [0.75, -1.5, 1.25, -0.75],
      [1.0, -2.0, -1.0, 2.0]] : Float^[4, 4]) cfg 2
    [-1.0000000000000004, 1.9999999999999998, 2.0, 3.0000000000000004] [0.0, 0.0, 0.0, 0.0] 1e-10
  checkSchurCase s!"{pre} schur repeated symmetric 3×3" sch eig
    (⊞[[2.0, 1.0, 1.0], [1.0, 2.0, 1.0], [1.0, 1.0, 2.0]] : Float^[3, 3]) cfg 0
    [0.9999999999999993, 0.9999999999999998, 3.999999999999999] [0.0, 0.0, 0.0] 1e-10
  -- a defective double eigenvalue `2` (a Jordan block): `lanv2` gives `δ = 0` and `2, 2` exactly;
  -- numpy has `2 ± 2.1e-8` (the `√eps` sensitivity of a defective eigenvalue), so the reference is
  -- the exact value
  checkSchurCase s!"{pre} schur defective 2×2" sch eig (⊞[[3.0, 1.0], [-1.0, 1.0]] : Float^[2, 2])
    cfg 0 [2.0, 2.0] [0.0, 0.0] 1e-15
  -- a symmetric matrix: real eigenvalues, `T` diagonal
  checkSchurCase s!"{pre} schur symmetric 5×5" sch eig schurSym5 cfg 7
    [0.626700928868278, 0.8154135918178672, 2.8366164078863685, 3.5685479413257517,
      7.152721130101742]
    [0.0, 0.0, 0.0, 0.0, 0.0] 1e-10
  -- the cyclic permutation: zero shifts, the standard step stalls; the exceptional shift (after 10
  -- steps) makes it converge
  checkSchurCase s!"{pre} schur cyclic 3×3" sch eig
    (⊞[[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]] : Float^[3, 3]) cfg 15
    [-0.5, -0.5, 0.9999999999999998] [-0.8660254037844389, 0.8660254037844389, 0.0] 1e-10
  -- the 50×50 matrix of the Hessenberg tests (`max |A| = 1`)
  checkSchurCase s!"{pre} schur 50×50" sch eig hessA50 cfg 100
    [-3.4423282324927484, -3.4423282324927484, -3.0711695441760796, -3.0711695441760796,
      -2.8842381722046877, -2.4688236186199166, -2.4688236186199166, -2.389478668960804,
      -2.198134922112569, -2.198134922112569, -1.8898854841278472, -1.8262460848032473,
      -1.8262460848032473, -1.7036323282362704, -1.7036323282362704, -1.5737290700946345,
      -1.5737290700946345, -1.0200018436416132, -1.0200018436416132, -0.9848187054467399,
      -0.9848187054467399, -0.7115069918833834, -0.7115069918833834, -0.3989312379846702,
      -0.3989312379846702, -0.18743658763256793, -0.18743658763256793, -0.04113039352097476,
      0.30896246945843325, 0.30896246945843325, 0.6050524054438178, 0.6050524054438178,
      0.7804149973055999, 0.7804149973055999, 0.878910810060071, 0.878910810060071,
      1.1203878753391672, 1.1203878753391672, 1.6265239538851386, 1.6265239538851386,
      2.6538115640443585, 2.6538115640443585, 2.7221772502363084, 2.7221772502363084,
      2.8546708798936398, 2.8546708798936398, 3.1728643705271544, 3.389449489309978,
      3.627056390946488, 3.627056390946488]
    [-1.1223200518986927, 1.1223200518986927, -2.068387162050016, 2.068387162050016, 0.0,
      -1.1463755199188979, 1.1463755199188979, 0.0, -3.0072129017218896, 3.0072129017218896,
      0.0, -1.9186624685541798, 1.9186624685541798, -3.016976290697861, 3.016976290697861,
      -2.675200801107558, 2.675200801107558, -0.4744948951041932, 0.4744948951041932,
      -1.8213527865114403, 1.8213527865114403, -3.5515952981158114, 3.5515952981158114,
      -0.14928047186057009, 0.14928047186057009, -1.1618710481398562, 1.1618710481398562, 0.0,
      -3.810772731424084, 3.810772731424084, -3.0636411725051667, 3.0636411725051667,
      -0.17212684783413768, 0.17212684783413768, -3.61145650693939, 3.61145650693939,
      -2.008486601707287, 2.008486601707287, -2.469525374829067, 2.469525374829067,
      -1.1793670946524768, 1.1793670946524768, -0.7428172075743983, 0.7428172075743983,
      -2.150827278124405, 2.150827278124405, 0.0, 0.0, -0.8020702904996501, 0.8020702904996501] 1e-10
  -- the 100×100 matrix of the `linalg.eigen` benchmark: the checksum `Σ re + Σ |im|` against
  -- `scipy.linalg.eigvals` (`249.9637704578003`), and the identities (checked in `O(n³)`)
  let s100 := sch schurA100 cfg
  expect s!"{pre} schur 100×100 converged" (s100.status == .converged) s!"{repr s100.status}"
  expect s!"{pre} schur 100×100 iterations" (s100.iterations == 190) s!"{s100.iterations}, want 190"
  let rec100 := hessReconError3 s100.q s100.t schurA100
  let orth100 := hessOrthError s100.q
  expect s!"{pre} schur 100×100 max |Q T Qᵀ - A|" (rec100 ≤ 1e-11) s!"{rec100}"
  expect s!"{pre} schur 100×100 max |Qᵀ Q - I|" (orth100 ≤ 1e-12) s!"{orth100}"
  expect s!"{pre} schur 100×100 T quasi-upper-triangular" (quasiTriangular s100.t)
  let e100 := eig s100
  let chk100 := (List.finRange 100).foldl (fun a i => a + e100.1[i] + e100.2[i].abs) (0 : Float)
  expectNear s!"{pre} schur 100×100 eigenvalue checksum (scipy)" chk100 249.9637704578003 1e-9
  -- `maxIter := 1` on the symmetric 5×5 matrix, which needs 7 steps: status `maxIter` after one
  -- step, `Q` orthogonal, `T` upper Hessenberg, `Q T Qᵀ = A`
  let s1 := sch schurSym5 { cfg with maxIter := 1 }
  expect s!"{pre} schur maxIter 1 status" (s1.status == .maxIter) s!"{repr s1.status}"
  expect s!"{pre} schur maxIter 1 iterations" (s1.iterations == 1) s!"{s1.iterations}"
  expect s!"{pre} schur maxIter 1 max |Qᵀ Q - I|" (hessOrthError s1.q ≤ 1e-13)
    s!"{hessOrthError s1.q}"
  expect s!"{pre} schur maxIter 1 max |Q T Qᵀ - A|" (hessReconError s1.q s1.t schurSym5 ≤ 5e-12)
    s!"{hessReconError s1.q s1.t schurSym5}"
  expect s!"{pre} schur maxIter 1 T upper Hessenberg"
    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      i.val ≤ j.val + 1 || s1.t[(i, j)] == 0)

/-- The flat row-major copy of the `m × n` matrix `A`. -/
def rectFlat {m n : ℕ} (A : Float^[Fin m, Fin n]) : Float^[m * n] := A.reindex (J := Fin (m * n))

/-- The entry `(i, j)` of the flat row-major `m × n` matrix `a` (`0` out of range). -/
def fentM {m n : ℕ} (a : Float^[m * n]) (i j : ℕ) : Float :=
  if h : i < m ∧ j < n then a.get (QR.flatIdx m n i j h.1 h.2) else 0

/-- The inner product `wᵢᵀ wⱼ` of the columns `i, j` of the flat `m × n` matrix `w`. -/
def colInner {m n : ℕ} (w : Float^[m * n]) (i j : ℕ) : Float :=
  (List.range m).foldl (fun s r => s + fentM w r i * fentM w r j) 0

/-- The maximum absolute entry of `W - A V`, for the flat `m × n` matrices `a`, `w` and the flat
`n × n` matrix `v`. -/
def svdFactorError {m n : ℕ} (a w : Float^[m * n]) (v : Float^[n * n]) : Float :=
  (List.range m).foldl (fun e r =>
    (List.range n).foldl (fun e c =>
      let s := (List.range n).foldl (fun s k => s + fentM a r k * fentM v k c) (0 : Float)
      max e (fentM w r c - s).abs) e) 0

/-- Whether `|wᵢᵀ wⱼ| ≤ tol ‖wᵢ‖ ‖wⱼ‖` for every pair `i < j` of columns of the flat `m × n`
matrix `w`. -/
def pairsOrthogonal {m n : ℕ} (w : Float^[m * n]) (tol : Float) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    j ≤ i || (colInner w i j).abs ≤
      tol * (Float.sqrt (colInner w i i) * Float.sqrt (colInner w j j))

/-- The 100×50 matrix of the `linalg.svd` benchmark,
`(((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51` (full column rank, condition number
4.06). -/
def svdA100 : Float^[100, 50] := Tensor.ofFn fun ij : Fin 100 × Fin 50 =>
  let i := ij.1.val
  let j := ij.2.val
  (((13 * i + 29 * j + 7 * i * j + 3 * i * i + 11 * j * j) % 103 : ℕ).toFloat - 51.0) / 51.0

/-- The generic 5×3 matrix of the Jacobi kernel tests (full rank). -/
def svdA53 : Float^[5, 3] :=
  ⊞[[1.0, 2.0, 0.5], [0.3, -1.0, 4.0], [2.5, 1.5, -0.5], [-1.0, 0.7, 2.0], [0.2, 3.0, 1.0]]

/-- Tests of the kernels of one-sided Jacobi (`SVD.colDots`, `skip`, `rotation`, `rotateCols`,
`pair`, `sweep`, `maxSweeps`, `iterate`; Impl only); throws on failure.

The identities `W = A V` (`max |W - A V| ≤ 1e-13`) and `Vᵀ V = 1` (`max |Vᵀ V - I| ≤ 1e-14`) are
checked after one `sweep` and after `iterate` from `W = A`, `V = 1` on a generic 5×3 matrix. The
stopping tolerance is `tol = 2.220446049250313e-16`, the plan's recommendation; the measured
sweep count at that `tol` (3, the final rotation-free sweep included) is stated at the test. -/
def checkSVDKernels : IO Unit := do
  -- `colDots` on the 3×2 matrix `[[1, 2], [3, 4], [5, 6]]`: `(35, 56, 44)`, exact in `Float`
  let w32 : Float^[3 * 2] := rectFlat (⊞[[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]] : Float^[3, 2])
  let (al, be, ga) := SVD.colDots 3 2 0 1 (by decide) (by decide) w32
  expect "svd colDots (α, β, γ)" (al == 35 && be == 56 && ga == 44) s!"{al}, {be}, {ga}"
  -- `rotation` then `rotateCols` makes `wᵢᵀ wⱼ` zero (relative `1e-15`), the other data are intact
  let (c, s) := SVD.rotation al be ga
  expectNear "svd rotation c² + s²" (c * c + s * s) 1 1e-15
  let wr := SVD.rotateCols 3 2 0 1 (by decide) (by decide) c s w32
  let (al', be', ga') := SVD.colDots 3 2 0 1 (by decide) (by decide) wr
  expect "svd rotation makes wᵢᵀ wⱼ zero" (ga'.abs ≤ 1e-15 * Float.sqrt (al' * be'))
    s!"{ga'}, {Float.sqrt (al' * be')}"
  expectNear "svd rotation keeps α + β" (al' + be') (al + be) 1e-13
  -- `α = β`: `ζ = 0`, `sign 0 = 1`, `t = 1`, `c = s = √½`; `γ < 0` gives the same rotation
  let (c1, s1) := SVD.rotation 2.0 2.0 (-3.0)
  expectNear "svd rotation α = β c" c1 0.7071067811865476 1e-15
  expectNear "svd rotation α = β s" s1 0.7071067811865476 1e-15
  -- `rotateCols` on a matrix with other columns: only the columns `0` and `2` change
  let w33 : Float^[3 * 3] := rectFlat
    (⊞[[1.0, 7.0, 2.0], [3.0, 8.0, 4.0], [5.0, 9.0, 6.0]] : Float^[3, 3])
  let r33 := SVD.rotateCols 3 3 0 2 (by decide) (by decide) 0.6 0.8 w33
  expect "svd rotateCols other column intact"
    ((List.range 3).all fun r => fentM r33 r 1 == fentM w33 r 1)
  expectNear "svd rotateCols [1,0]" (fentM r33 1 0) (0.6 * 3.0 - 0.8 * 4.0) 1e-15
  expectNear "svd rotateCols [1,2]" (fentM r33 1 2) (0.8 * 3.0 + 0.6 * 4.0) 1e-15
  -- `skip`: `γ = 0` always, and `|γ| ≤ tol √(α β)` otherwise (`√(4 · 9) = 6`)
  expect "svd skip γ = 0 (tol = 0)" (SVD.skip (0 : Float) 4 9 0)
  expect "svd skip γ ≠ 0 (tol = 0)" (!SVD.skip (0 : Float) 4 9 1e-300)
  expect "svd skip below" (SVD.skip (1e-3 : Float) 4 9 0.005)
  expect "svd skip above" (!SVD.skip (1e-3 : Float) 4 9 0.01)
  expect "svd skip zero column" (SVD.skip (0 : Float) 0 9 0)
  expect "svd maxSweeps 0" (SVD.maxSweeps 0 == 30)
  expect "svd maxSweeps 7" (SVD.maxSweeps 7 == 7)
  -- one sweep on the generic 5×3 matrix, from `W = A`, `V = 1`
  let tol : Float := 2.220446049250313e-16
  let a53 : Float^[5 * 3] := rectFlat svdA53
  let (w1, v1, rot1) := SVD.sweep 5 3 tol a53 (Hessenberg.identity 3)
  expect "svd sweep rotated" rot1
  let e1 := svdFactorError a53 w1 v1
  let o1 := flatOrthError 3 v1
  expect "svd sweep max |W - A V|" (e1 ≤ 1e-13) s!"{e1}"
  expect "svd sweep max |Vᵀ V - I|" (o1 ≤ 1e-14) s!"{o1}"
  -- `iterate`, with `tol = eps` (the plan's recommendation; it converges here, so `√nI · eps` is
  -- not needed): converged after 3 sweeps (measured: 2 rotating sweeps and the final
  -- rotation-free one, which is counted), and every pair passes the test at the final `W`
  let (w, v, its, conv) := SVD.iterate 5 3 tol (SVD.maxSweeps 0) 0 a53 (Hessenberg.identity 3)
  expect "svd iterate converged" conv s!"{its}"
  expect "svd iterate sweeps (measured)" (its == 3) s!"{its}"
  let e := svdFactorError a53 w v
  let o := flatOrthError 3 v
  expect "svd iterate max |W - A V|" (e ≤ 1e-13) s!"{e}"
  expect "svd iterate max |Vᵀ V - I|" (o ≤ 1e-14) s!"{o}"
  expect "svd iterate |wᵢᵀ wⱼ| ≤ tol ‖wᵢ‖ ‖wⱼ‖" (pairsOrthogonal w tol)
  -- the sweep limit: one sweep from `W = A` rotates, so fuel `1` ends in `maxIter` with `its = 1`
  let (_, _, its1, conv1) := SVD.iterate 5 3 tol 1 0 a53 (Hessenberg.identity 3)
  expect "svd iterate fuel 1 status" (!conv1 && its1 == 1) s!"{its1}, {conv1}"
  let (_, _, its0, conv0) := SVD.iterate 5 3 tol 0 0 a53 (Hessenberg.identity 3)
  expect "svd iterate fuel 0" (!conv0 && its0 == 0)
  -- an already orthogonal `W`: one (rotation-free) sweep, `V = 1` and `W` unchanged, exactly
  let wo : Float^[3 * 2] := rectFlat (⊞[[3.0, 0.0], [0.0, 2.0], [0.0, 0.0]] : Float^[3, 2])
  let (wo', vo, itso, convo) := SVD.iterate 3 2 tol (SVD.maxSweeps 0) 0 wo (Hessenberg.identity 2)
  expect "svd iterate orthogonal W converges in 1 sweep" (convo && itso == 1) s!"{itso}, {convo}"
  expect "svd iterate orthogonal W V = 1"
    ((List.range 2).all fun i => (List.range 2).all fun j =>
      fentM vo i j == if i = j then 1 else 0)
  expect "svd iterate orthogonal W unchanged"
    ((List.range 3).all fun i => (List.range 2).all fun j => fentM wo' i j == fentM wo i j)
  -- `n = 1` (no pair) and `m = 0` (empty columns, `γ = 0`): one rotation-free sweep
  let (w11, v11, its11, conv11) := SVD.iterate 3 1 tol 30 0
    (rectFlat (⊞[[1.0], [2.0], [3.0]] : Float^[3, 1])) (Hessenberg.identity 1)
  expect "svd iterate n = 1" (conv11 && its11 == 1 && fentM v11 0 0 == 1 && fentM w11 2 0 == 3)
  let (_, v00, its00, conv00) := SVD.iterate 0 2 tol 30 0 (0 : Float^[0 * 2])
    (Hessenberg.identity 2)
  expect "svd iterate m = 0" (conv00 && its00 == 1 && fentM v00 1 1 == 1 && fentM v00 0 1 == 0)

/-- `max |U Σ Vᵀ - A|`. -/
def svdReconError {m n : ℕ} (s : SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n))
    (A : Float^[Fin m, Fin n]) : Float :=
  (List.finRange m).foldl (fun e r =>
    (List.finRange n).foldl (fun e c =>
      let t := (List.finRange n).foldl
        (fun acc k => acc + s.u[(r, k)] * s.sigma[k] * s.v[(c, k)]) (0 : Float)
      max e (t - A[(r, c)]).abs) e) 0

/-- The measures of the columns of `U` with `σₖ > 0`: the largest `|‖uₖ‖² - 1|` and the largest
`|uᵢᵀ uⱼ|`, `i ≠ j`. -/
def svdUDefect {m n : ℕ} (s : SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n)) :
    Float × Float :=
  let pos := (List.finRange n).filter fun k => s.sigma[k] > 0
  let dot : Fin n → Fin n → Float := fun i j =>
    (List.finRange m).foldl (fun acc r => acc + s.u[(r, i)] * s.u[(r, j)]) 0
  (pos.foldl (fun e k => max e (dot k k - 1).abs) 0,
    pos.foldl (fun e i => pos.foldl (fun e j => if i = j then e else max e (dot i j).abs) e) 0)

/-- The singular values of `s` as a list. -/
def svdSigmas {m n : ℕ} (s : SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n)) : List Float :=
  (List.finRange n).map fun k => s.sigma[k]

/-- Checks the singular vectors `k ∈ ks` of `s` (simple singular values) against `numpy.linalg.svd`
(`Uref`, `Vref` as lists of rows) entry by entry at absolute `tol`, up to the sign of the pair
`(uₖ, vₖ)`, which is fixed by the sign of `uₖ · Uref[:, k]`. -/
def checkSVDVectors {m n : ℕ} (pre : String)
    (s : SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n))
    (Uref Vref : List (List Float)) (ks : List ℕ) (tol : Float) : IO Unit := do
  for k in ks do
    if hk : k < n then
      let kf : Fin n := ⟨k, hk⟩
      let dot := (List.finRange m).foldl
        (fun acc r => acc + s.u[(r, kf)] * (Uref[r.val]!)[k]!) (0 : Float)
      let sg : Float := if dot < 0 then -1 else 1
      for r in List.finRange m do
        expectNear s!"{pre} u[{r},{k}] (numpy, up to sign)" s.u[(r, kf)]
          (sg * (Uref[r.val]!)[k]!) tol
      for r in List.finRange n do
        expectNear s!"{pre} v[{r},{k}] (numpy, up to sign)" s.v[(r, kf)]
          (sg * (Vref[r.val]!)[k]!) tol

/-- Runs `svd` on `A` with `cfg` and checks: the status `converged` and the sweep count `its`
(measured), `σ` nonnegative and nonincreasing, the first `sigmaRef.length` singular values against
`scipy.linalg.svdvals` (`sigmaRef`) at relative `1e-12` plus the absolute `atol`,
`max |U Σ Vᵀ - A| ≤ rtol · max |A|`, `max |Vᵀ V - I| ≤ vtol`, and for the columns of `U` with
`σₖ > 0` unit norm (`‖uₖ‖² - 1 ≤ 1e-14`) and pairwise `|uᵢᵀ uⱼ| ≤ cfg.tol` (plus `1e-15`, the
rounding of the dot product). The status is `converged` unless `status` says otherwise. Returns the
result. -/
def checkSVDCase {m n : ℕ} (pre : String)
    (svd : {m n : ℕ} → Float^[Fin m, Fin n] → SciLeanReborn.LinearAlgebra.Config Float →
      SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n))
    (A : Float^[Fin m, Fin n]) (cfg : SciLeanReborn.LinearAlgebra.Config Float)
    (sigmaRef : List Float) (atol : Float) (its : ℕ)
    (status : SciLeanReborn.LinearAlgebra.Status := .converged) (rtol : Float := 1e-13)
    (vtol : Float := 1e-14) :
    IO (SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n)) := do
  let s := svd A cfg
  expect s!"{pre} status" (s.status == status) s!"{repr s.status}"
  expect s!"{pre} sweeps" (s.iterations == its) s!"{s.iterations}, want {its}"
  let sig := svdSigmas s
  expect s!"{pre} σ nonnegative" (sig.all (0 ≤ ·)) s!"{sig}"
  expect s!"{pre} σ nonincreasing" ((sig.zip sig.tail).all fun (a, b) => b ≤ a) s!"{sig}"
  for k in List.range sigmaRef.length do
    expectNear s!"{pre} σ[{k}] (scipy)" sig[k]! sigmaRef[k]! (1e-12 * sigmaRef[k]!.abs + atol)
  let scale := (List.finRange m).foldl (fun e i =>
    (List.finRange n).foldl (fun e j => max e A[(i, j)].abs) e) (0 : Float)
  let recon := svdReconError s A
  expect s!"{pre} max |U Σ Vᵀ - A|" (recon ≤ rtol * scale) s!"{recon}"
  let vo := hessOrthError s.v
  expect s!"{pre} max |Vᵀ V - I|" (vo ≤ vtol) s!"{vo}"
  let (unit, ortho) := svdUDefect s
  expect s!"{pre} unit columns of U" (unit ≤ 1e-14) s!"{unit}"
  expect s!"{pre} |uᵢᵀ uⱼ| ≤ tol" (ortho ≤ cfg.tol + 1e-15) s!"{ortho}"
  return s

/-- The 4×3 rank-deficient matrix of the `svd` tests (column 2 is column 0 plus column 1). -/
def svdRank43 : Float^[4, 3] :=
  ⊞[[1.0, 2.0, 3.0], [0.0, 1.0, 1.0], [2.0, -1.0, 1.0], [1.0, 1.0, 2.0]]

/-- The 4×3 matrix of the `svd` tests with the exactly zero column 1. -/
def svdZcol43 : Float^[4, 3] :=
  ⊞[[1.0, 0.0, 2.0], [2.0, 0.0, -1.0], [0.0, 0.0, 3.0], [1.0, 0.0, 1.0]]

/-- `svd` tests of one entry point (the Impl or the base one); throws on failure. The references
are `scipy.linalg.svdvals` and `numpy.linalg.svd(full_matrices=False)` (SciPy 1.16.2, NumPy
2.3.3), computed by `reference/plan_values.py`. The tolerance `tol = 2.220446049250313e-16` is
given explicitly (the default `tol = 0` stops only on exact zeros at `Float`, GAP(N18)), the
sweep counts are the measured ones, the final rotation-free sweep included. -/
def checkSVDWith (pre : String)
    (svd : {m n : ℕ} → Float^[Fin m, Fin n] → SciLeanReborn.LinearAlgebra.Config Float →
      SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n)) : IO Unit := do
  let cfg : SciLeanReborn.LinearAlgebra.Config Float := { tol := 2.220446049250313e-16 }
  -- generic 5×3: singular values at relative `1e-12`, vectors at `1e-12`
  let s53 ← checkSVDCase s!"{pre} svd 5×3" svd svdA53 cfg
    [4.652040001233575, 4.398783664649178, 2.3725990176467366] 0 3
  checkSVDVectors s!"{pre} svd 5×3" s53
    [[0.1049763001271132, 0.5086802107842507, -0.029115955819088813],
     [0.8422651987398673, -0.1715150441554798, -0.4555285716384648],
     [-0.14084448593986768, 0.5551274831277704, -0.6471981889685333],
     [0.45223718794989803, 0.044959700658218416, 0.4266743266927792],
     [0.23497588816475773, 0.6337500576550542, 0.4367258919217813]]
    [[-0.08591872926964407, 0.4380380721413582, -0.8948411140059288],
     [0.038244376363183286, 0.898950472518162, 0.43637760670772774],
     [0.9955678478322207, 0.003270369100763476, -0.09398917516748395]] [0, 1, 2] 1e-12
  -- rank-deficient 4×3: `σ₂` is rounding-level (NumPy `4.1e-16`), checked absolutely
  let s43 ← checkSVDCase s!"{pre} svd rank-deficient 4×3" svd svdRank43 cfg
    [4.748052626637319, 2.3358074095872, 4.102320397618271e-16] 1e-14 6
  checkSVDVectors s!"{pre} svd rank-deficient 4×3" s43
    [[-0.7804006542174002, -0.22251158231181467], [-0.2651717737252255, -0.27572702775399427],
     [-0.23494243980867324, 0.9336119741463424], [-0.5152288804921746, 0.05321544544217974]]
    [[-0.3718396894807166, 0.7269125889634538], [-0.443604923632708, -0.6854789117073447],
     [-0.8154446131134248, 0.041433677256109025]] [0, 1] 1e-12
  -- exactly zero column: `σ₂ = 0` and its column of `U` are exactly `0`, `v₂ = e₁` exactly
  let sz ← checkSVDCase s!"{pre} svd zero column 4×3" svd svdZcol43 cfg
    [3.887129047079147, 2.426979145224275, 0.0] 0 2
  expect s!"{pre} svd zero column σ₂ = 0" (sz.sigma[(2 : Fin 3)] == 0)
  expect s!"{pre} svd zero column U[:, 2] = 0"
    ((List.finRange 4).all fun r => sz.u[(r, (2 : Fin 3))] == 0)
  expect s!"{pre} svd zero column V[:, 2] = e₁"
    ((List.finRange 3).all fun r => sz.v[(r, (2 : Fin 3))] == if r.val = 1 then 1 else 0)
  checkSVDVectors s!"{pre} svd zero column 4×3" sz
    [[0.5395176293364884, 0.3196547428107829], [-0.19958056063426677, 0.8641090520006697],
     [0.7671694915843459, -0.13487973982746226], [0.2837944654750396, 0.3646146560866037]]
    [[0.109116771891509, 0.9940289382568177], [0.0, 0.0], [0.9940289382568177, -0.109116771891509]]
    [0, 1] 1e-12
  -- wide 2×3: three columns in `ℝ²`, so `σ₂ = 0`. **Finding (GAP(N18)):** the status is `maxIter`
  -- after the 30 sweeps, also for `tol` up to `100 eps`: the third (smallest) column is driven to
  -- the denormal range, `α = ‖wᵢ‖²` underflows to `0` and the test `|γ| ≤ tol √(α β)` can no longer
  -- hold while `γ ≠ 0`. Every other output is right: `σ₂` is exactly `0` (so is its column of `U`),
  -- `A = U Σ Vᵀ` and `V` is orthogonal to rounding, the first two singular vectors agree with NumPy
  let sw ← checkSVDCase s!"{pre} svd wide 2×3" svd
    (⊞[[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] : Float^[2, 3]) cfg
    [9.508032000695724, 0.7728696356734843, 0.0] 1e-14 30 .maxIter
  expect s!"{pre} svd wide σ₂ = 0" (sw.sigma[(2 : Fin 3)] == 0)
  expect s!"{pre} svd wide U[:, 2] = 0" ((List.finRange 2).all fun r => sw.u[(r, (2 : Fin 3))] == 0)
  checkSVDVectors s!"{pre} svd wide 2×3" sw
    [[-0.38631770311861147, -0.9223657800770585], [-0.9223657800770585, 0.38631770311861147]]
    [[-0.4286671335486261, 0.8059639085892976], [-0.5663069188480352, 0.11238241409659372],
     [-0.7039467041474442, -0.58119908039611]] [0, 1] 1e-12
  -- ties `σ = (2, 1, 2)`: the stable order keeps the column order of equal values, so
  -- `σ = (2, 2, 1)` and `π = (0, 2, 1)`, exactly (NumPy has other, equally valid, vectors)
  let st ← checkSVDCase s!"{pre} svd ties 3×3" svd
    (⊞[[2.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 2.0]] : Float^[3, 3]) cfg
    [2.0, 2.0, 1.0] 0 1
  let P : List (List Float) := [[1.0, 0.0, 0.0], [0.0, 0.0, 1.0], [0.0, 1.0, 0.0]]
  expect s!"{pre} svd ties σ exact" (svdSigmas st == [2.0, 2.0, 1.0])
  expect s!"{pre} svd ties U exact" ((List.finRange 3).all fun r => (List.finRange 3).all fun k =>
    st.u[(r, k)] == (P[r.val]!)[k.val]!)
  expect s!"{pre} svd ties V exact" ((List.finRange 3).all fun r => (List.finRange 3).all fun k =>
    st.v[(r, k)] == (P[r.val]!)[k.val]!)
  -- 1×1: `σ = 4`, `u = -1`, `v = 1` (NumPy has the signs the other way), exactly
  let s11 ← checkSVDCase s!"{pre} svd 1×1" svd (⊞[[-4.0]] : Float^[1, 1]) cfg [4.0] 0 1
  expect s!"{pre} svd 1×1 exact" (s11.sigma[(0 : Fin 1)] == 4 && s11.u[((0 : Fin 1), (0 : Fin 1))] == -1
    && s11.v[((0 : Fin 1), (0 : Fin 1))] == 1)
  -- 50×30 (`qrA50`, full rank, condition number 7.44): `Σσ`, `Σσ² = ‖A‖_F²` and some values
  let s50 ← checkSVDCase s!"{pre} svd 50×30" svd qrA50 cfg
    [6.626993734593848, 6.599653271083626, 6.235728922840563, 5.963893173078054,
      5.717187706496199] 0 9 .converged 1e-13 1e-13
  let sig50 := svdSigmas s50
  expectNear s!"{pre} svd 50×30 Σσ (scipy)" (sig50.foldl (· + ·) 0) 111.45731116114659
    (1e-12 * 111.45731116114659)
  expectNear s!"{pre} svd 50×30 σ₂₉ (scipy)" sig50[29]! 0.8903052161486511 (1e-12 * 0.89)
  expectNear s!"{pre} svd 50×30 σ₂₈ (scipy)" sig50[28]! 1.2281961247638888 (1e-12 * 1.23)
  expectNear s!"{pre} svd 50×30 σ₂₇ (scipy)" sig50[27]! 1.3209056555118968 (1e-12 * 1.32)
  expectNear s!"{pre} svd 50×30 Σσ² = ‖A‖_F²" (sig50.foldl (fun a x => a + x * x) 0) 495.7692 1e-10
  -- the 100×50 matrix of the `linalg.svd` benchmark (`svdA100`, full column rank, condition number
  -- 4.06): `Σσ = 275.5999045529858` and the extreme values from `scipy.linalg.svdvals`; 10 sweeps
  -- (measured), `max |U Σ Vᵀ - A| = 1.3e-14` and `max |Vᵀ V - I| = 1.2e-14`
  let s100 ← checkSVDCase s!"{pre} svd 100×50" svd svdA100 cfg
    [8.933952449677768, 8.624358405704813, 8.532666712479802] 0 10 .converged 1e-13 1e-13
  let sig100 := svdSigmas s100
  expectNear s!"{pre} svd 100×50 Σσ (scipy)" (sig100.foldl (· + ·) 0) 275.5999045529858
    (1e-12 * 275.6)
  expectNear s!"{pre} svd 100×50 σ₄₉ (scipy)" sig100[49]! 2.2018771607722485 (1e-12 * 2.2)
  expectNear s!"{pre} svd 100×50 Σσ² = ‖A‖_F²" (sig100.foldl (fun a x => a + x * x) 0)
    1701.4698193002691 1e-9
  -- `maxIter := 1` on the generic 5×3: one rotating sweep, status `maxIter`, `A = U Σ Vᵀ` still
  let s1 := svd svdA53 { cfg with maxIter := 1 }
  expect s!"{pre} svd maxIter 1 status" (s1.status == .maxIter) s!"{repr s1.status}"
  expect s!"{pre} svd maxIter 1 sweeps" (s1.iterations == 1) s!"{s1.iterations}"
  expect s!"{pre} svd maxIter 1 max |U Σ Vᵀ - A|" (svdReconError s1 svdA53 ≤ 1e-13)
    s!"{svdReconError s1 svdA53}"
  expect s!"{pre} svd maxIter 1 max |Vᵀ V - I|" (hessOrthError s1.v ≤ 1e-14)
    s!"{hessOrthError s1.v}"
  expect s!"{pre} svd maxIter 1 σ nonincreasing"
    (((svdSigmas s1).zip (svdSigmas s1).tail).all fun (a, b) => b ≤ a)
  -- the default `tol = 0` (GAP(N18)) on the generic 5×3: only exact zeros stop the sweeps, so
  -- `maxIter` after the 30 sweeps; `A = U Σ Vᵀ` and the orthogonality of `V` still hold
  let s0 := svd svdA53 {}
  expect s!"{pre} svd default tol status" (s0.status == .maxIter) s!"{repr s0.status}"
  expect s!"{pre} svd default tol sweeps" (s0.iterations == 30) s!"{s0.iterations}"
  expect s!"{pre} svd default tol max |U Σ Vᵀ - A|" (svdReconError s0 svdA53 ≤ 1e-13)
    s!"{svdReconError s0 svdA53}"
  expect s!"{pre} svd default tol max |Vᵀ V - I|" (hessOrthError s0.v ≤ 1e-14)
    s!"{hessOrthError s0.v}"
  expectNear s!"{pre} svd default tol σ₀ (scipy)" (svdSigmas s0)[0]! 4.652040001233575 1e-12

/-- Compares the `m × n` matrix `T` with `ref` (a list of rows) entry by entry at the absolute
tolerance `tol`. -/
def checkMatNear {m n : ℕ} (name : String) (T : Float^[Fin m, Fin n]) (ref : List (List Float))
    (tol : Float) : IO Unit := do
  for i in List.finRange m do
    for j in List.finRange n do
      expectNear s!"{name}[{i},{j}]" T[(i, j)] ((ref[i.val]!)[j.val]!) tol

/-- `SVD.truncate` tests of one pair of entry points (the Impl or the base ones); throws on failure.
The references are `U[:, :k] @ diag(s[:k]) @ Vh[:k]` of `numpy.linalg.svd` (NumPy 2.3.3), computed
by `reference/plan_values.py`, at absolute `1e-12` (entries of size at most 4): the truncation is
independent of the signs of the singular vectors. `k = 0` is exactly zero, and `k ≥ nJ` is `U Σ Vᵀ`
(equal to `A` at `1e-13`, and exactly equal to the result for any larger `k`). -/
def checkTruncateWith (pre : String)
    (svd : {m n : ℕ} → Float^[Fin m, Fin n] → SciLeanReborn.LinearAlgebra.Config Float →
      SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n))
    (tr : {m n : ℕ} → SciLeanReborn.LinearAlgebra.SVD Float (Fin m) (Fin n) → ℕ →
      Float^[Fin m, Fin n]) : IO Unit := do
  let cfg : SciLeanReborn.LinearAlgebra.Config Float := { tol := 2.220446049250313e-16 }
  -- generic 5×3
  let s53 := svd svdA53 cfg
  checkMatNear s!"{pre} truncate 5×3 k=0" (tr s53 0) (List.replicate 5 [0.0, 0.0, 0.0]) 0
  checkMatNear s!"{pre} truncate 5×3 k=1 (numpy)" (tr s53 1)
    [[-0.04195875059208836, 0.01867679216177279, 0.48618948836633996],
     [-0.3366511809192076, 0.14985108108126027, 3.900885109765306],
     [0.05629516996375319, -0.025058257795763452, -0.6523101735859159],
     [-0.18075801256741214, 0.08045949378038052, 2.094501013689323],
     [-0.09391924343610074, 0.04180558679403927, 1.0882723691625262]] 1e-12
  checkMatNear s!"{pre} truncate 5×3 k=2 (numpy)" (tr s53 2)
    [[0.9381839390061107, 2.0301451780996635, 0.4935071818963369],
     [-0.6671323223536773, -0.528368911985886, 3.8984177550259136],
     [1.125934076387627, 2.1700760501719953, -0.6443243060300606],
     [-0.09412810050785601, 0.2582431279732861, 2.0951477880352525],
     [1.1272123690663105, 2.5478362491508486, 1.0973892732571198]] 1e-12
  let a53 : List (List Float) := [[1.0, 2.0, 0.5], [0.3, -1.0, 4.0], [2.5, 1.5, -0.5],
    [-1.0, 0.7, 2.0], [0.2, 3.0, 1.0]]
  checkMatNear s!"{pre} truncate 5×3 k=3 = A (numpy)" (tr s53 3) a53 1e-13
  checkMatNear s!"{pre} truncate 5×3 k=8 = A" (tr s53 8) a53 1e-13
  expect s!"{pre} truncate 5×3 k=8 equals k=3"
    ((List.finRange 5).all fun i => (List.finRange 3).all fun j => (tr s53 8)[(i, j)] == (tr s53 3)[(i, j)])
  -- wide 2×3 (`σ₂ = 0`, status `maxIter` at `Float`, see `checkSVDWith`)
  let sw := svd (⊞[[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] : Float^[2, 3]) cfg
  checkMatNear s!"{pre} truncate wide k=0" (tr sw 0) (List.replicate 2 [0.0, 0.0, 0.0]) 0
  checkMatNear s!"{pre} truncate wide k=1 (numpy)" (tr sw 1)
    [[1.5745462861211417, 2.080113883458557, 2.585681480795972],
     [3.7593607586232176, 4.966445620474954, 6.17353048232669]] 1e-12
  checkMatNear s!"{pre} truncate wide k=2 = A (numpy)" (tr sw 2)
    [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] 1e-13
  checkMatNear s!"{pre} truncate wide k=3 = A" (tr sw 3) [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] 1e-13
  -- rank-deficient 4×3: `k = 1` against NumPy, `k = 2` already reproduces `A`
  let sr := svd svdRank43 cfg
  checkMatNear s!"{pre} truncate rank-deficient k=1 (numpy)" (tr sr 1)
    [[1.3778086039709798, 1.6437263095787173, 3.0215349135496976],
     [0.4681645887845225, 0.5585205735980651, 1.0266851623825877],
     [0.41479426401934777, 0.49484975116711005, 0.909644015186458],
     [0.9096440151864572, 1.0852057359806522, 1.9948497511671097]] 1e-12
  checkMatNear s!"{pre} truncate rank-deficient k=2 = A (numpy)" (tr sr 2)
    [[1.0, 2.0, 3.0], [0.0, 1.0, 1.0], [2.0, -1.0, 1.0], [1.0, 1.0, 2.0]] 1e-13

/-- Runs `ls A b rcond cfg` and checks: the status and the sweep count `its` (measured),
`matvecs = 1`, `x` entry by entry against `xRef` (`numpy.linalg.lstsq(A, b, rcond)`, which agrees
with `scipy.linalg.pinv(A, rtol=rcond) @ b` to `1e-13`, `reference/plan_values.py`) at absolute
`1e-12`, `‖b - A x‖` at relative `1e-12` plus absolute `1e-14` against `resRef`, and
`residualNorm` against the residual recomputed here at `1e-13`. -/
def checkMinNormCase {m n : ℕ} (pre : String)
    (ls : {m n : ℕ} → Float^[Fin m, Fin n] → Float^[Fin m] → Float →
      SciLeanReborn.LinearAlgebra.Config Float →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[Fin n]))
    (A : Float^[Fin m, Fin n]) (b : Float^[Fin m]) (rcond : Float)
    (cfg : SciLeanReborn.LinearAlgebra.Config Float) (xRef : List Float) (resRef : Float)
    (status : SciLeanReborn.LinearAlgebra.Status) (its : ℕ) :
    IO (SciLeanReborn.LinearAlgebra.Result Float (Float^[Fin n])) := do
  let r := ls A b rcond cfg
  expect s!"{pre} status" (r.status == status) s!"{repr r.status}"
  expect s!"{pre} iterations" (r.iterations == its) s!"{r.iterations}, want {its}"
  expect s!"{pre} matvecs" (r.matvecs == 1) s!"{r.matvecs}"
  for j in List.finRange n do
    expectNear s!"{pre} x[{j}] (numpy)" r.x[j] (xRef[j.val]!) 1e-12
  expectNear s!"{pre} ‖b - A x‖ (numpy)" r.residualNorm resRef (1e-12 * resRef + 1e-14)
  let res := Float.sqrt ((List.finRange m).foldl (fun acc i =>
    let t := (List.finRange n).foldl (fun s j => s + A[(i, j)] * r.x[j]) (0 : Float) - b[i]
    acc + t * t) 0)
  expectNear s!"{pre} residualNorm recomputed" r.residualNorm res 1e-13
  return r

/-- `lstsqMinNorm` tests of one entry point (the Impl or the base one); throws on failure. The
references are `numpy.linalg.lstsq(A, b, rcond=…)` and `scipy.linalg.pinv(A, rtol=…) @ b` (NumPy
2.3.3, SciPy 1.16.2). The explicit `tol = 2.220446049250313e-16` is used for the SVD, as in
`checkSVDWith`; the sweep counts are the measured ones.

**Rank decisions at `Float` (GAP(N18)):** the zero singular values of the rank-deficient 4×3 (and
of the wide 2×3, where the sweeps do not converge, see `checkSVDWith`) are rounding-level
nonzeros, so `σᵢ > 0` does not fire there; the tests pass NumPy's default
`rcond = max(m, n) · eps`. With `rcond = 0` the 4×3 gives `x ≈ 3 · 10¹⁵ (1, 1, -1)`, checked here. -/
def checkMinNormWith (pre : String)
    (ls : {m n : ℕ} → Float^[Fin m, Fin n] → Float^[Fin m] → Float →
      SciLeanReborn.LinearAlgebra.Config Float →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[Fin n])) : IO Unit := do
  let eps : Float := 2.220446049250313e-16
  let cfg : SciLeanReborn.LinearAlgebra.Config Float := { tol := eps }
  -- the line fit of `Examples.lineFit`, `rcond = 0`, with the default config (`tol = 0`): the
  -- single column pair is orthogonalized by one rotation, so `converged` after 2 sweeps (the
  -- rotating one and the final rotation-free one); `x = (0.9, 0.9)`
  let L : Float^[4, 2] := ⊞[[1.0, 0.0], [1.0, 1.0], [1.0, 2.0], [1.0, 3.0]]
  let _ ← checkMinNormCase s!"{pre} lstsqMinNorm line fit" ls L ⊞[1.0, 2.0, 2.0, 4.0] 0 {}
    [0.9000000000000001, 0.9000000000000001] 0.8366600265340753 .converged 2
  -- the 50×10 problem of the QR least squares tests (condition number 2.62): same `x` as `lstsq`
  let r50 ← checkMinNormCase s!"{pre} lstsqMinNorm 50×10" ls lstsqA50 lstsqB50 0 cfg
    [0.01635556150606756, -0.24070867096883342, -0.07188259273690653, -0.15759868566143467,
      0.014595605580144944, 0.07953209797660891, 0.08095168774447396, 0.5298601996107511,
      -0.23618751292266868, 0.24013973783434883] 8.106089974653637 .converged 8
  let nr := normalResidual lstsqA50 r50.x lstsqB50
  expect s!"{pre} lstsqMinNorm 50×10 max |Aᵀ (A x - b)|" (nr ≤ 1e-12) s!"{nr}"
  -- the generic 5×3, full rank, `rcond = 0`
  let b53 : Float^[5] := ⊞[1.0, -1.0, 2.0, 0.5, 3.0]
  let _ ← checkMinNormCase s!"{pre} lstsqMinNorm 5×3" ls svdA53 b53 0 cfg
    [0.12425035749684932, 0.8788875077442779, -0.0420250649959551] 1.0086685035955176 .converged 3
  -- `rcond = 0.6` cuts `σ₂ = 2.37 < 0.6 σ₀ = 2.79` (`σ₁ = 4.40` is kept): NumPy's rank is 2
  let _ ← checkMinNormCase s!"{pre} lstsqMinNorm 5×3 rcond 0.6" ls svdA53 b53 0.6 cfg
    [0.371488156568633, 0.7583196914493329, -0.016056570208145104] 1.2029684713451985 .converged 3
  -- rank-deficient 4×3 (column 2 = column 0 + column 1), NumPy's default `rcond = 4 eps`: the
  -- rounding-level `σ₂ = 2.1e-16` is cut, and `x` is the minimum-norm solution, orthogonal to the
  -- null vector `(1, 1, -1)`
  let b4 : Float^[4] := ⊞[1.0, 2.0, 3.0, 4.0]
  let rr ← checkMinNormCase s!"{pre} lstsqMinNorm rank-deficient 4×3" ls svdRank43 b4 (4 * eps) cfg
    [1.0162601626016259, -0.27642276422764245, 0.7398373983739835] 2.8923785468946805 .converged 6
  expectNear s!"{pre} lstsqMinNorm rank-deficient x ⟂ null vector"
    (rr.x[(0 : Fin 3)] + rr.x[(1 : Fin 3)] - rr.x[(2 : Fin 3)]) 0 1e-12
  -- `rcond = 0` keeps that `σ₂` (GAP(N18)): `u₂ᵀ b / σ₂` is a rounding-level quotient
  let rg := ls svdRank43 b4 0 cfg
  expect s!"{pre} lstsqMinNorm rank-deficient rcond 0 blows up" (rg.x[(0 : Fin 3)].abs > 1e12)
    s!"{rg.x[(0 : Fin 3)]}"
  -- exactly zero column: `σ₂ = 0` exactly is guarded by `0 < σ₂` already at `rcond = 0`, and
  -- `x₁ = 0` exactly
  let rz ← checkMinNormCase s!"{pre} lstsqMinNorm zero column 4×3" ls svdZcol43 b4 0 cfg
    [1.3707865168539333, 0.0, 0.7752808988764045] 2.7539552761294708 .converged 2
  expect s!"{pre} lstsqMinNorm zero column x₁ = 0" (rz.x[(1 : Fin 3)] == 0)
  -- wide 2×3: the minimum-norm solution of an underdetermined system, `NumPy rcond = 3 eps`;
  -- the sweeps end in `maxIter` (see `checkSVDWith`) with `σ₂ = 0` exactly, so the solution is
  -- right while the status reports the unconverged sweeps
  let _ ← checkMinNormCase s!"{pre} lstsqMinNorm wide 2×3" ls
    (⊞[[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]] : Float^[2, 3]) ⊞[1.0, -2.0] (3 * eps) cfg
    [-1.8333333333333333, -0.33333333333333315, 1.166666666666666] 0 .maxIter 30
  -- `maxIter := 1`: status `maxIter`, `matvecs = 1`, the residual is still recomputed
  let r1 := ls svdA53 b53 0 { cfg with maxIter := 1 }
  expect s!"{pre} lstsqMinNorm maxIter 1 status" (r1.status == .maxIter && r1.iterations == 1)
    s!"{repr r1.status}, {r1.iterations}"
  expect s!"{pre} lstsqMinNorm maxIter 1 matvecs" (r1.matvecs == 1)

/-- The matrix-vector product `A x` of a dense matrix (the operator of the Arnoldi tests). -/
def matVec {n : ℕ} (A : Float^[n, n]) (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i : Fin n => (List.finRange n).foldl (fun s j => s + A[(i, j)] * x[j]) (0 : Float)

/-- The generic nonsymmetric 6×6 matrix of the Arnoldi tests,
`(((5 i + 11 j + 3 i j + 2 i²) % 13) - 6) / 4` (`reference/plan_values.py`). -/
def arnoldiA6 : Float^[6, 6] := Tensor.ofFn fun ij : Fin 6 × Fin 6 =>
  let i := ij.1.val
  let j := ij.2.val
  (((5 * i + 11 * j + 3 * i * j + 2 * i * i) % 13 : ℕ).toFloat - 6.0) / 4.0

/-- The Arnoldi relation residual `max |A Vₖ - Vₖ₊₁ H̄ₖ|`: over the columns `j < k` with
`j ≤ steps` (the others are zero), the largest entry of `A vⱼ - Σᵢ h[i, j] vᵢ`. -/
def arnoldiRelErr {n k : ℕ} (A : Float^[n] → Float^[n])
    (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : Float :=
  (List.finRange k).foldl (fun e j =>
    if j.val ≤ a.steps then
      let w : Float^[n] := A (a.vec ⟨j.val, by omega⟩)
      (List.finRange n).foldl (fun e r =>
        let s := (List.finRange (k + 1)).foldl (fun s i => s + a.h[(i, j)] * (a.vec i)[r]) (0 : Float)
        max e (w[r] - s).abs) e
    else e) 0

/-- The orthogonality defect `max |Vᵀ V - I|` over the vectors `v₀, …, v_steps` that exist. -/
def arnoldiOrthErr {n k : ℕ} (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : Float :=
  (List.finRange (k + 1)).foldl (fun e i =>
    (List.finRange (k + 1)).foldl (fun e j =>
      if i.val ≤ a.steps && j.val ≤ a.steps then
        let s := (List.finRange n).foldl (fun s r => s + (a.vec i)[r] * (a.vec j)[r]) (0 : Float)
        max e (s - if i = j then 1 else 0).abs
      else e) e) 0

/-- Whether the layout of `Arnoldi` holds exactly: the vectors of the basis after `steps` are zero, the
columns of `h` after `steps` are zero, and `h` is upper Hessenberg (zero below the subdiagonal). -/
def arnoldiLayout {n k : ℕ} (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : Bool :=
  (List.finRange (k + 1)).all (fun i => i.val ≤ a.steps ||
    (List.finRange n).all fun r => (a.vec i)[r] == 0) &&
  (List.finRange (k + 1)).all fun i => (List.finRange k).all fun j =>
    (j.val ≤ a.steps || a.h[(i, j)] == 0) && (i.val ≤ j.val + 1 || a.h[(i, j)] == 0)

/-- Compares `a.h` (`(k + 1) × k`) and the vectors `v₀, …, vₖ` of `a` with the reference lists
(`H` by rows, `V` one vector per row) entry by entry at the absolute tolerance `tol`. -/
def checkArnoldiRef {n k : ℕ} (pre : String)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) (Href Vref : List (List Float))
    (tol : Float) : IO Unit := do
  for i in List.finRange (k + 1) do
    for j in List.finRange k do
      expectNear s!"{pre} h[{i},{j}] (numpy model)" a.h[(i, j)] ((Href[i.val]!)[j.val]!) tol
  for i in List.finRange (k + 1) do
    for r in List.finRange n do
      expectNear s!"{pre} v{i}[{r}] (numpy model)" (a.vec i)[r] ((Vref[i.val]!)[r.val]!) tol

/-- `arnoldi` tests of one entry point `arn` (the Impl or the base one); throws on failure.

SciPy has no fixed-`k` Arnoldi (`scipy.sparse.linalg.eigs` calls ARPACK, which restarts and
reorthogonalizes), so the references are the NumPy 2.3.3 model of the same recurrence in
`reference/plan_values.py` (modified Gram–Schmidt, one pass, exact breakdown test).

* the generic nonsymmetric 6×6 `arnoldiA6` with `b = [1, -2, 0.5, 3, -1, 2]` and `k = 4`: `steps =
  4`, `h` and `v₀, …, v₄` against the model at absolute `1e-12` (entries at most 3; the two agree to
  a few ulps), the relation and the orthogonality at `1e-13` (the model: `4.4e-16`, `2.2e-16`);
* the 50×50 matrix `hessA50` (nonsymmetric, condition number 1589) with `b_i = i - 20` and
  `k = 20`: `steps = 20`, `max |A Vₖ - Vₖ₊₁ H̄ₖ| ≤ 1e-12` and `max |Vᵀ V - I| ≤ 1e-12` (the model:
  `8.9e-16` and `4.4e-16`; one pass without reorthogonalization loses orthogonality only slowly on
  20 vectors), and `h` against the model at relative `1e-10` for a few entries and the sum;
* the exact breakdown at `Float`: the cyclic shift of size 3 with `b = e₀` and `k = 4` gives
  `steps = 2`, the shift as `H̄` (`h[3, 2] = 0`, `h[0, 2] = 1`), `v₀, v₁, v₂ = e₀, e₁, e₂` and zero
  rows and columns after, all exactly (the entries are `0` and `1`); the diagonal `diag(2, 3, 5)`
  with `b = e₀` breaks down at once (`steps = 0`, `h[0, 0] = 2`, `h[1, 0] = 0`) exactly;
* `b = 0` gives the all-zero result with `steps = 0`, and `A` is not applied (the operator in this
  test returns `NaN`, which would show in `h`); `k = 0` gives `v₀ = b / ‖b‖` and `steps = 0`
  without applying `A` either. -/
def checkArnoldiWith (pre : String)
    (arn : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : IO Unit := do
  -- the generic 6×6 matrix against the NumPy model
  let b6 : Float^[6] := ⊞[1.0, -2.0, 0.5, 3.0, -1.0, 2.0]
  let A6 : Float^[6] → Float^[6] := matVec arnoldiA6
  let a6 := arn A6 b6 4
  expect s!"{pre} 6×6 steps" (a6.steps == 4) s!"{a6.steps}"
  checkArnoldiRef s!"{pre} 6×6" a6
    [[-0.6363636363636364, -1.36434431691433, 0.3490251411577814, -0.2770546587739289],
      [1.5985207521459712, -0.7618214108511261, 2.153006029957691, 1.0236718172842556],
      [0.0, 2.929809066848024, 0.8628144427359236, 0.8417061368614431],
      [0.0, 0.0, 1.1979506538878986, -0.055888815351047644],
      [0.0, 0.0, 0.0, 1.5408513428004311]]
    [[0.2279211529192759, -0.4558423058385518, 0.11396057645963795, 0.6837634587578276,
        -0.2279211529192759, 0.4558423058385518],
      [-0.4974186422344934, 0.44232993267106413, -0.1685066410175483, -0.04860768490890808,
        -0.25113970536269214, 0.6805075887247141],
      [0.22012747423517218, 0.1173147934337989, 0.5650426032972309, -0.17604893589306814,
        0.6256065223574132, 0.44286707051021384],
      [0.4250058409128989, 0.762361581716071, 0.07179965652977104, 0.435671341733727,
        -0.10980622942339338, -0.17650138018510836],
      [0.6806943970999485, -0.039126122414930145, -0.290221920277581, -0.509278119000296,
        -0.3226642498907213, 0.29566721265957385]] 1e-12
  expect s!"{pre} 6×6 layout" (arnoldiLayout a6)
  expect s!"{pre} 6×6 max |A Vₖ - Vₖ₊₁ H̄ₖ|" (arnoldiRelErr A6 a6 ≤ 1e-13) s!"{arnoldiRelErr A6 a6}"
  expect s!"{pre} 6×6 max |Vᵀ V - I|" (arnoldiOrthErr a6 ≤ 1e-13) s!"{arnoldiOrthErr a6}"
  -- the 50×50 matrix, `k = 20`
  let b50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let A50 : Float^[50] → Float^[50] := matVec hessA50
  let a50 := arn A50 b50 20
  expect s!"{pre} 50×50 steps" (a50.steps == 20) s!"{a50.steps}"
  expect s!"{pre} 50×50 layout" (arnoldiLayout a50)
  expect s!"{pre} 50×50 max |A Vₖ - Vₖ₊₁ H̄ₖ|" (arnoldiRelErr A50 a50 ≤ 1e-12)
    s!"{arnoldiRelErr A50 a50}"
  expect s!"{pre} 50×50 max |Vᵀ V - I|" (arnoldiOrthErr a50 ≤ 1e-12) s!"{arnoldiOrthErr a50}"
  -- numpy model: `h[1,0]`, `h[20,19]`, `h[0,0]`, `h[19,19]` and the sum of `h`
  expectRel s!"{pre} 50×50 h[1,0] (numpy model)" a50.h[((1 : Fin 21), (0 : Fin 20))]
    4.669021441840743 1e-10
  expectRel s!"{pre} 50×50 h[20,19] (numpy model)" a50.h[((20 : Fin 21), (19 : Fin 20))]
    2.779198755676346 1e-10
  expectRel s!"{pre} 50×50 h[0,0] (numpy model)" a50.h[((0 : Fin 21), (0 : Fin 20))]
    0.6745575492341356 1e-10
  expectRel s!"{pre} 50×50 h[19,19] (numpy model)" a50.h[((19 : Fin 21), (19 : Fin 20))]
    (-0.33452483003801065) 1e-10
  let sumH := (List.finRange 21).foldl (fun s i =>
    (List.finRange 20).foldl (fun s j => s + a50.h[(i, j)]) s) (0 : Float)
  expectRel s!"{pre} 50×50 Σ h (numpy model)" sumH 64.83272683891605 1e-9
  -- the exact breakdown: the cyclic shift of size 3, `b = e₀`, `k = 4`
  let shift3 : Float^[3, 3] := ⊞[[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]]
  let e0 : Float^[3] := ⊞[1.0, 0.0, 0.0]
  let ash := arn (matVec shift3) e0 4
  expect s!"{pre} shift steps" (ash.steps == 2) s!"{ash.steps}"
  expect s!"{pre} shift h[3,2] = 0" (ash.h[((3 : Fin 5), (2 : Fin 4))] == 0)
  expect s!"{pre} shift h[0,2] = 1" (ash.h[((0 : Fin 5), (2 : Fin 4))] == 1)
  expect s!"{pre} shift layout" (arnoldiLayout ash)
  checkArnoldiRef s!"{pre} shift" ash
    [[0.0, 0.0, 1.0, 0.0], [1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0],
      [0.0, 0.0, 0.0, 0.0]]
    [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]] 0
  expect s!"{pre} shift relation" (arnoldiRelErr (matVec shift3) ash == 0)
  -- a diagonal matrix with `b = e₀`: breakdown at step 0
  let diag3 : Float^[3, 3] := ⊞[[2.0, 0.0, 0.0], [0.0, 3.0, 0.0], [0.0, 0.0, 5.0]]
  let adg := arn (matVec diag3) e0 3
  expect s!"{pre} diagonal steps" (adg.steps == 0) s!"{adg.steps}"
  expect s!"{pre} diagonal layout" (arnoldiLayout adg)
  checkArnoldiRef s!"{pre} diagonal" adg
    [[2.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
    [[1.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]] 0
  -- `b = 0` and `k = 0`, with an operator that would show if it were applied
  let nan : Float := 0.0 / 0.0
  let bad : Float^[3] → Float^[3] := fun _ => ⊞[nan, nan, nan]
  let a0 := arn bad (0 : Float^[3]) 3
  expect s!"{pre} b = 0 steps" (a0.steps == 0) s!"{a0.steps}"
  expect s!"{pre} b = 0 zero" ((List.finRange 4).all fun i => (List.finRange 3).all fun r =>
    (a0.vec i)[r] == 0 && (List.finRange 3).all fun j => a0.h[(i, j)] == 0)
  let ak := arn bad ⊞[3.0, 0.0, 4.0] 0
  expect s!"{pre} k = 0 steps" (ak.steps == 0) s!"{ak.steps}"
  -- `v₀ = b / ‖b‖ = [0.6, 0, 0.8]` (the scaling is by `1 / ‖b‖`: a rounding error of an ulp)
  expectNear s!"{pre} k = 0 v₀[0]" (ak.vec 0)[(0 : Fin 3)] 0.6 1e-15
  expect s!"{pre} k = 0 v₀[1]" ((ak.vec 0)[(1 : Fin 3)] == 0)
  expectNear s!"{pre} k = 0 v₀[2]" (ak.vec 0)[(2 : Fin 3)] 0.8 1e-15

/-- The symmetric matrix `(((7 (i + j) + 3 i j + (i + j)²) % m) - c) / d` of the Lanczos tests
(`reference/plan_values.py`, `lan_sym`). -/
def lanczosSym (n m : ℕ) (c d : Float) : Float^[n, n] := Tensor.ofFn fun ij : Fin n × Fin n =>
  let i := ij.1.val
  let j := ij.2.val
  (((7 * (i + j) + 3 * i * j + (i + j) * (i + j)) % m : ℕ).toFloat - c) / d

/-- The Lanczos relation residual `max |A Vₖ - Vₖ₊₁ T̄ₖ|`: over the columns `j < k` with
`j ≤ steps`, the largest entry of `A vⱼ - βⱼ₋₁ vⱼ₋₁ - αⱼ vⱼ - βⱼ vⱼ₊₁` (no `vⱼ₋₁` term for
`j = 0`). -/
def lanczosRelErr {n k : ℕ} (A : Float^[n] → Float^[n])
    (l : SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k) : Float :=
  (List.finRange k).foldl (fun e j =>
    if j.val ≤ l.steps then
      let w : Float^[n] := A (l.vec ⟨j.val, by omega⟩)
      (List.finRange n).foldl (fun e r =>
        let prev : Float :=
          if 0 < j.val then l.beta[(⟨j.val - 1, by omega⟩ : Fin k)] *
            (l.vec ⟨j.val - 1, by omega⟩)[r] else 0
        let s := prev + l.alpha[j] * (l.vec ⟨j.val, by omega⟩)[r] +
          l.beta[j] * (l.vec ⟨j.val + 1, by omega⟩)[r]
        max e (w[r] - s).abs) e
    else e) 0

/-- The orthogonality defect `max |Vᵀ V - I|` over the vectors `v₀, …, v_steps` that exist. -/
def lanczosOrthErr {n k : ℕ} (l : SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k) : Float :=
  (List.finRange (k + 1)).foldl (fun e i =>
    (List.finRange (k + 1)).foldl (fun e j =>
      if i.val ≤ l.steps && j.val ≤ l.steps then
        let s := (List.finRange n).foldl (fun s r => s + (l.vec i)[r] * (l.vec j)[r]) (0 : Float)
        max e (s - if i = j then 1 else 0).abs
      else e) e) 0

/-- Whether the layout of `Lanczos` holds exactly: the vectors of the basis after `steps` are zero,
`α` is zero after index `steps` and `β` from index `steps` on. -/
def lanczosLayout {n k : ℕ} (l : SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k) : Bool :=
  (List.finRange (k + 1)).all (fun i => i.val ≤ l.steps ||
    (List.finRange n).all fun r => (l.vec i)[r] == 0) &&
  (List.finRange k).all fun j =>
    (j.val ≤ l.steps || l.alpha[j] == 0) && (j.val < l.steps || l.beta[j] == 0)

/-- Whether `c` is exactly the coefficients of `l`: the same `steps`, `α` and `β`, entry by entry
(bit for bit; no entry is `NaN` in the tests). -/
def lanczosCoeffsEq {k : ℕ} (c l : SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k) : Bool :=
  c.steps == l.steps && (List.finRange k).all fun j => c.alpha[j] == l.alpha[j] &&
    c.beta[j] == l.beta[j]

/-- The largest deviation of the Lanczos result `l` from the Arnoldi result `a` of the same
operator and `b`: `|αⱼ - h[j, j]|`, `|βⱼ - h[j + 1, j]|`, `|βⱼ₋₁ - h[j - 1, j]|` (symmetry) and
`|h[i, j]|` for `i + 1 < j` (`H` is tridiagonal). -/
def lanczosArnoldiDiff {n k : ℕ} (l : SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : Float :=
  (List.finRange k).foldl (fun e j =>
    let e := max e (l.alpha[j] - a.h[((⟨j.val, by omega⟩ : Fin (k + 1)), j)]).abs
    let e := max e (l.beta[j] - a.h[((⟨j.val + 1, by omega⟩ : Fin (k + 1)), j)]).abs
    let e := if 0 < j.val then
      max e (l.beta[(⟨j.val - 1, by omega⟩ : Fin k)] - a.h[((⟨j.val - 1, by omega⟩ : Fin (k + 1)), j)]).abs
      else e
    (List.finRange (k + 1)).foldl (fun e i =>
      if i.val + 1 < j.val then max e (a.h[(i, j)]).abs else e) e) 0

/-- The largest entry of `Vₗ - Vₐ` over the vectors `0, …, k` of the Lanczos and Arnoldi bases. -/
def lanczosBasisDiff {n k : ℕ} (l : SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : Float :=
  (List.finRange (k + 1)).foldl (fun e i =>
    (List.finRange n).foldl (fun e r => max e ((l.vec i)[r] - (a.vec i)[r]).abs) e) 0

/-- The 8×8 case of `checkLanczosWith`. -/
def checkLanczos8 (pre : String)
    (lan : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (lanC : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k) : IO Unit := do
  -- the symmetric 8×8 matrix against the NumPy model
  let b8 : Float^[8] := ⊞[1.0, -1.0, 2.0, 0.5, -2.0, 1.0, 3.0, -0.5]
  let A8 : Float^[8] → Float^[8] := matVec (lanczosSym 8 11 5.0 4.0)
  let l8 := lan A8 b8 5
  expect s!"{pre} 8×8 steps" (l8.steps == 5) s!"{l8.steps}"
  let alphaRef : List Float := [-0.027439024390243892, -1.4793735156715238, 1.237355295308586,
    -0.8772138719338611, 0.09416014042091173]
  let betaRef : List Float := [1.9969512195121952, 1.802571602242141, 1.2647428833382532,
    1.3107599938477499, 1.5795170933868192]
  checkVecNear s!"{pre} 8×8 α" l8.alpha alphaRef 1e-12
  checkVecNear s!"{pre} 8×8 β" l8.beta betaRef 1e-12
  let Vref : List (List Float) :=
    [[0.22086305214969307, -0.22086305214969307, 0.44172610429938614, 0.11043152607484653,
        -0.44172610429938614, 0.22086305214969307, 0.6625891564490792, -0.11043152607484653],
      [-0.1905154571978269, -0.14128491427591053, -0.31190583700529173, -0.579133270331447,
        -0.6281952155036309, -0.2872905655443336, -0.032370767948657314, -0.18124258096253437],
      [-0.32728627070462135, -0.4754416314668705, -0.2823353624750484, -0.10411501331924068,
        0.5203750114649887, -0.10906822248218473, 0.5080826441953015, -0.18828636734745158],
      [-0.6422250338678557, 0.08624706900156089, 0.34866237466210376, -0.03137221488856688,
        -0.014802691225039404, 0.4265713725960166, -0.21614475521772317, -0.4781819431931292],
      [0.38584758915283424, -0.3345491188687097, -0.17815994605563082, -0.4127859815540168,
        0.1125678818382295, 0.6941753049466564, -0.20444109491351256, 0.026800163325857333],
      [-0.14509999335026372, -0.33568669375841864, 0.6258507085025495, -0.3842341087103289,
        0.14418166002081678, -0.23843285651275717, -0.1624357857839791, 0.4721350583035336]]
  for i in List.finRange 6 do
    for r in List.finRange 8 do
      expectNear s!"{pre} 8×8 v{i}[{r}] (numpy model)" (l8.vec i)[r] ((Vref[i.val]!)[r.val]!) 1e-12
  expect s!"{pre} 8×8 layout" (lanczosLayout l8)
  expect s!"{pre} 8×8 max |A Vₖ - Vₖ₊₁ T̄ₖ|" (lanczosRelErr A8 l8 ≤ 1e-13) s!"{lanczosRelErr A8 l8}"
  expect s!"{pre} 8×8 max |Vᵀ V - I|" (lanczosOrthErr l8 ≤ 1e-13) s!"{lanczosOrthErr l8}"
  expect s!"{pre} 8×8 lanczosCoeffs = lanczos" (lanczosCoeffsEq (lanC A8 b8 5) l8.toLanczosCoeffs)

/-- The 50×50 case of `checkLanczosWith`. -/
def checkLanczos50 (pre : String)
    (lan : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (lanC : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k)
    (arn : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : IO Unit := do
  -- the symmetric 50×50 matrix, `k = 20`
  let b50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let A50 : Float^[50] → Float^[50] := matVec (lanczosSym 50 101 50.0 50.0)
  let l50 := lan A50 b50 20
  expect s!"{pre} 50×50 steps" (l50.steps == 20) s!"{l50.steps}"
  expect s!"{pre} 50×50 layout" (lanczosLayout l50)
  expect s!"{pre} 50×50 max |A Vₖ - Vₖ₊₁ T̄ₖ|" (lanczosRelErr A50 l50 ≤ 1e-12)
    s!"{lanczosRelErr A50 l50}"
  expect s!"{pre} 50×50 max |Vᵀ V - I|" (lanczosOrthErr l50 ≤ 1e-11) s!"{lanczosOrthErr l50}"
  let sumA := (List.finRange 20).foldl (fun s j => s + l50.alpha[j]) (0 : Float)
  let sumB := (List.finRange 20).foldl (fun s j => s + l50.beta[j]) (0 : Float)
  -- the sum of `α` is a cancellation (`-1.56` against `Σ|α| ≈ 10`): absolute `1e-11`
  expectNear s!"{pre} 50×50 Σ α (numpy model)" sumA (-1.5554891932159776) 1e-11
  expectRel s!"{pre} 50×50 Σ β (numpy model)" sumB 71.81371295623393 1e-10
  expectRel s!"{pre} 50×50 α[0] (numpy model)" l50.alpha[(0 : Fin 20)] (-1.2429286652078777) 1e-10
  expectRel s!"{pre} 50×50 α[19] (numpy model)" l50.alpha[(19 : Fin 20)] 0.1406651949211706 1e-9
  expectRel s!"{pre} 50×50 β[0] (numpy model)" l50.beta[(0 : Fin 20)] 4.566884890420512 1e-10
  expectRel s!"{pre} 50×50 β[19] (numpy model)" l50.beta[(19 : Fin 20)] 2.7953530267514854 1e-10
  expect s!"{pre} 50×50 lanczosCoeffs = lanczos"
    (lanczosCoeffsEq (lanC A50 b50 20) l50.toLanczosCoeffs)
  let a50 := arn A50 b50 20
  expect s!"{pre} 50×50 same steps as arnoldi" (l50.steps == a50.steps)
  expect s!"{pre} 50×50 α, β, T against arnoldi" (lanczosArnoldiDiff l50 a50 ≤ 1e-11)
    s!"{lanczosArnoldiDiff l50 a50}"
  expect s!"{pre} 50×50 basis against arnoldi" (lanczosBasisDiff l50 a50 ≤ 1e-10)
    s!"{lanczosBasisDiff l50 a50}"

/-- The exact breakdown cases of `checkLanczosWith`. -/
def checkLanczosBreakdown (pre : String)
    (lan : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (lanC : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k) : IO Unit := do
  -- the exact breakdown: `diag(1, 1, 3, 3)`, `b = (1, 1, 1, 1)`, `k = 4`
  let D4 : Float^[4, 4] := ⊞[[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 3.0, 0.0],
    [0.0, 0.0, 0.0, 3.0]]
  let ones4 : Float^[4] := ⊞[1.0, 1.0, 1.0, 1.0]
  let lb := lan (matVec D4) ones4 4
  expect s!"{pre} breakdown steps" (lb.steps == 1) s!"{lb.steps}"
  let alphaB : List Float := [2.0, 2.0, 0.0, 0.0]
  let betaB : List Float := [1.0, 0.0, 0.0, 0.0]
  expect s!"{pre} breakdown α" ((List.finRange 4).all fun j => lb.alpha[j] == alphaB[j.val]!)
  expect s!"{pre} breakdown β" ((List.finRange 4).all fun j => lb.beta[j] == betaB[j.val]!)
  expect s!"{pre} breakdown layout" (lanczosLayout lb)
  expect s!"{pre} breakdown v₀, v₁" ((List.finRange 4).all fun r =>
    (lb.vec 0)[r] == 0.5 && (lb.vec 1)[r] == if r.val < 2 then -0.5 else 0.5)
  expect s!"{pre} breakdown relation" (lanczosRelErr (matVec D4) lb == 0)
  expect s!"{pre} breakdown lanczosCoeffs = lanczos"
    (lanczosCoeffsEq (lanC (matVec D4) ones4 4) lb.toLanczosCoeffs)
  -- `diag(2, 3, 5)` with `b = e₀`: breakdown at step 0
  let D3 : Float^[3, 3] := ⊞[[2.0, 0.0, 0.0], [0.0, 3.0, 0.0], [0.0, 0.0, 5.0]]
  let e0 : Float^[3] := ⊞[1.0, 0.0, 0.0]
  let ld := lan (matVec D3) e0 3
  expect s!"{pre} diagonal steps" (ld.steps == 0) s!"{ld.steps}"
  expect s!"{pre} diagonal α" (ld.alpha[(0 : Fin 3)] == 2 && ld.alpha[(1 : Fin 3)] == 0 &&
    ld.alpha[(2 : Fin 3)] == 0)
  expect s!"{pre} diagonal β" ((List.finRange 3).all fun j => ld.beta[j] == 0)
  expect s!"{pre} diagonal layout" (lanczosLayout ld)
  expect s!"{pre} diagonal v₀" ((List.finRange 3).all fun r => (ld.vec 0)[r] == e0[r])
  expect s!"{pre} diagonal lanczosCoeffs = lanczos"
    (lanczosCoeffsEq (lanC (matVec D3) e0 3) ld.toLanczosCoeffs)

/-- The `b = 0` and `k = 0` cases of `checkLanczosWith`. -/
def checkLanczosDegenerate (pre : String)
    (lan : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (lanC : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k) : IO Unit := do
  -- `b = 0` and `k = 0`, with an operator that would show if it were applied
  let nan : Float := 0.0 / 0.0
  let bad : Float^[3] → Float^[3] := fun _ => ⊞[nan, nan, nan]
  let l0 := lan bad (0 : Float^[3]) 3
  expect s!"{pre} b = 0 steps" (l0.steps == 0) s!"{l0.steps}"
  expect s!"{pre} b = 0 zero" (((List.finRange 4).all fun i => (List.finRange 3).all fun r =>
    (l0.vec i)[r] == 0) && (List.finRange 3).all fun j => l0.alpha[j] == 0 && l0.beta[j] == 0)
  let c0 := lanC bad (0 : Float^[3]) 3
  expect s!"{pre} b = 0 lanczosCoeffs" (c0.steps == 0 && (List.finRange 3).all fun j =>
    c0.alpha[j] == 0 && c0.beta[j] == 0)
  let b34 : Float^[3] := ⊞[3.0, 0.0, 4.0]
  let lk := lan bad b34 0
  expect s!"{pre} k = 0 steps" (lk.steps == 0) s!"{lk.steps}"
  -- `v₀ = b / ‖b‖ = [0.6, 0, 0.8]` (the scaling is by `1 / ‖b‖`: a rounding error of an ulp)
  expectNear s!"{pre} k = 0 v₀[0]" (lk.vec 0)[(0 : Fin 3)] 0.6 1e-15
  expect s!"{pre} k = 0 v₀[1]" ((lk.vec 0)[(1 : Fin 3)] == 0)
  expectNear s!"{pre} k = 0 v₀[2]" (lk.vec 0)[(2 : Fin 3)] 0.8 1e-15
  expect s!"{pre} k = 0 lanczosCoeffs" ((lanC bad b34 0).steps == 0)

/-- `lanczos` and `lanczosCoeffs` tests of one pair of entry points (the Impl or the base ones;
`arn` is the matching `arnoldi`); throws on failure.

SciPy has no fixed-`k` Lanczos (`scipy.sparse.linalg.eigsh` calls ARPACK, which restarts and
reorthogonalizes), so the references are the NumPy 2.3.3 model of the same recurrence in
`reference/plan_values.py` (Paige's ordering, exact breakdown test, no reorthogonalization).

* the symmetric 8×8 matrix `lanczosSym 8 11 5 4` with `b = [1, -1, 2, 0.5, -2, 1, 3, -0.5]` and
  `k = 5`: `steps = 5`, `α`, `β` and `v₀, …, v₅` against the model entry by entry at absolute
  `1e-12` (entries at most 2; the model: relation `4.4e-16`, orthogonality `2.7e-15`), the relation
  at `1e-13` and the orthogonality at `1e-13`, and the layout; `lanczosCoeffs` gives exactly the
  coefficients of `lanczos` (bit for bit);
* the symmetric 50×50 matrix `lanczosSym 50 101 50 50` with `b_i = i - 20` and `k = 20`: the
  relation at `1e-12` (the model `1.3e-15`) and the orthogonality at `1e-11` (the model `5.7e-14`:
  without reorthogonalization it is lost only slowly on 20 vectors), `α` and `β` against the model
  at relative `1e-10` for the sums and four entries, `lanczosCoeffs` equal to the coefficients of
  `lanczos`, and agreement with `arnoldi` on the same operator: `steps`, `α = diag H`,
  `β = subdiag H`, `H` tridiagonal and symmetric (`|h[j - 1, j] - βⱼ₋₁|`) at `1e-11` and the bases at
  `1e-10` (the model: `3.1e-15`, `3.4e-14`; the two recurrences differ by rounding, which the loss of
  orthogonality grows, so the tolerance holds only for moderate `k`);
* the exact breakdown at `Float`: `A = diag(1, 1, 3, 3)` with `b = (1, 1, 1, 1)` and `k = 4` (all
  arithmetic is dyadic: `v₀ = ½ (1, 1, 1, 1)`, `α₀ = 2`, `β₀ = 1`, `v₁ = ½ (-1, -1, 1, 1)`, `α₁ = 2`,
  `β₁ = 0`) gives `steps = 1`, `α = [2, 2, 0, 0]`, `β = [1, 0, 0, 0]`, the two vectors and zero rows
  after, exactly; `diag(2, 3, 5)` with `b = e₀` breaks down at once (`steps = 0`, `α₀ = 2`,
  `β₀ = 0`), also exactly; `lanczosCoeffs` gives the same;
* `b = 0` gives the all-zero result with `steps = 0`, and `A` is not applied (the operator in this
  test returns `NaN`, which would show in `α`); `k = 0` gives `v₀ = b / ‖b‖` and `steps = 0`
  without applying `A` either, for both forms. -/
def checkLanczosWith (pre : String)
    (lan : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (lanC : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k)
    (arn : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) : IO Unit := do
  checkLanczos8 pre lan lanC
  checkLanczos50 pre lan lanC arn
  checkLanczosBreakdown pre lan lanC
  checkLanczosDegenerate pre lan lanC

/-- The first `m` entries of the eigenvalue pair `(re, im)` (length `k`) sorted by `re`, then
`im`. -/
def sortedEigsPrefix {k : ℕ} (e : Float^[k] × Float^[k]) (m : ℕ) : List (Float × Float) :=
  (((List.finRange k).filter fun i => i.val < m).map fun i => (e.1[i], e.2[i])).mergeSort
    fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Whether the entries `0, …, m - 1` of `x` are nondecreasing. -/
def ascendingPrefix {k : ℕ} (x : Float^[k]) (m : ℕ) : Bool :=
  (List.finRange k).all fun i => (List.finRange k).all fun j =>
    !(i.val < j.val && j.val < m) || x[i] ≤ x[j]

/-- Whether the entries of `x` from index `m` on are exactly `0`. -/
def zeroFrom {k : ℕ} (x : Float^[k]) (m : ℕ) : Bool :=
  (List.finRange k).all fun i => i.val < m || x[i] == 0

/-- Whether the Ritz block `B` of the Arnoldi decomposition `a` is the leading block of `a.h`. -/
def arnoldiBlockIsLeading {n k : ℕ} (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k)
    (B : Float^[a.ritzSize, a.ritzSize]) : Bool :=
  have hm : a.ritzSize ≤ k := Nat.min_le_right _ _
  (List.finRange a.ritzSize).all fun i => (List.finRange a.ritzSize).all fun j =>
    B[(i, j)] == a.h[((⟨i.val, by omega⟩ : Fin (k + 1)), (⟨j.val, by omega⟩ : Fin k))]

/-- Whether the Ritz block `B` of the coefficients `c` is the symmetric tridiagonal matrix of
`α` and `β` (zero outside the three diagonals). -/
def lanczosBlockIsTridiag {k : ℕ} (c : SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k)
    (B : Float^[c.ritzSize, c.ritzSize]) : Bool :=
  have hm : c.ritzSize ≤ k := Nat.min_le_right _ _
  (List.finRange c.ritzSize).all fun i => (List.finRange c.ritzSize).all fun j =>
    B[(i, j)] == (if i.val = j.val then c.alpha[(⟨i.val, by omega⟩ : Fin k)]
      else if i.val + 1 = j.val then c.beta[(⟨i.val, by omega⟩ : Fin k)]
      else if j.val + 1 = i.val then c.beta[(⟨j.val, by omega⟩ : Fin k)] else 0)

/-- Checks the first `m` eigenvalues `(re, im)` of the Ritz values, sorted, against `ref` entry by
entry at the absolute tolerance `tol`, and that the entries from `m` on are exactly `0`. -/
def checkRitzEigs {k : ℕ} (name : String) (e : Float^[k] × Float^[k]) (m : ℕ)
    (ref : List (Float × Float)) (tol : Float) : IO Unit := do
  let got := sortedEigsPrefix e m
  expect s!"{name} count" (got.length == ref.length) s!"{got.length}, want {ref.length}"
  for i in List.range ref.length do
    expectNear s!"{name} re[{i}] (numpy)" (got[i]!).1 (ref[i]!).1 tol
    expectNear s!"{name} im[{i}] (numpy)" (got[i]!).2 (ref[i]!).2 tol
  expect s!"{name} zero padding" (zeroFrom e.1 m && zeroFrom e.2 m)

/-- Checks the Lanczos Ritz values `x` (length `k`): the first `m` ascending and equal to `ref` at
the absolute tolerance `tol`, the others exactly `0`. -/
def checkRitzReal {k : ℕ} (name : String) (x : Float^[k]) (m : ℕ) (ref : List Float)
    (tol : Float) : IO Unit := do
  expect s!"{name} ascending" (ascendingPrefix x m)
  expect s!"{name} zero padding" (zeroFrom x m)
  for i in List.finRange k do
    if i.val < m then expectNear s!"{name}[{i}] (numpy)" x[i] (ref[i.val]!) tol

/-- Ritz block and Ritz value tests of the Arnoldi decomposition (`checkRitzWith`). -/
def checkRitzArnoldi (pre : String)
    (arn : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k)
    (arnBlock : {n k : ℕ} → (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) →
      Float^[a.ritzSize, a.ritzSize])
    (arnRitz : {n k : ℕ} → SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k →
      SciLeanReborn.LinearAlgebra.Config Float → Float^[k] × Float^[k]) : IO Unit := do
  let cfg : SciLeanReborn.LinearAlgebra.Config Float := { tol := 2.220446049250313e-16 }
  -- the generic 6×6 matrix, `k = 4`: the eigenvalues of `H₄` (a complex pair and two real ones)
  let b6 : Float^[6] := ⊞[1.0, -2.0, 0.5, 3.0, -1.0, 2.0]
  let a6 := arn (matVec arnoldiA6) b6 4
  expect s!"{pre} Arnoldi 6×6 ritzSize" (a6.ritzSize == 4) s!"{a6.ritzSize}"
  expect s!"{pre} Arnoldi 6×6 ritzBlock" (arnoldiBlockIsLeading a6 (arnBlock a6))
  checkRitzEigs s!"{pre} Arnoldi 6×6 ritz" (arnRitz a6 cfg) 4
    [(-1.616204411563977, -1.0633157983514725), (-1.616204411563977, 1.0633157983514725),
      (-0.3456617690683657, 0.0), (2.9868111723664357, 0.0)] 1e-10
  -- the cyclic shift of size 3, `b = e₀`, `k = 4`: breakdown at `steps = 2`, `m = 3`, and the Ritz
  -- values are the cube roots of unity; the fourth entry is the zero padding
  let shift3 : Float^[3, 3] := ⊞[[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]]
  let e0 : Float^[3] := ⊞[1.0, 0.0, 0.0]
  let ash := arn (matVec shift3) e0 4
  expect s!"{pre} Arnoldi shift ritzSize" (ash.ritzSize == 3) s!"{ash.ritzSize}"
  expect s!"{pre} Arnoldi shift ritzBlock" (arnoldiBlockIsLeading ash (arnBlock ash))
  checkRitzEigs s!"{pre} Arnoldi shift ritz" (arnRitz ash cfg) 3
    [(-0.5, -0.8660254037844389), (-0.5, 0.8660254037844389), (1.0, 0.0)] 1e-10
  -- a diagonal matrix with `b = e₀`: `steps = 0`, `m = 1`, the Ritz value is `d₀ = 2`
  let diag3 : Float^[3, 3] := ⊞[[2.0, 0.0, 0.0], [0.0, 3.0, 0.0], [0.0, 0.0, 5.0]]
  let adg := arn (matVec diag3) e0 3
  expect s!"{pre} Arnoldi diagonal ritzSize" (adg.ritzSize == 1) s!"{adg.ritzSize}"
  checkRitzEigs s!"{pre} Arnoldi diagonal ritz" (arnRitz adg cfg) 1 [(2.0, 0.0)] 1e-14
  -- `k = 0`: `m = 0`, everything is empty
  let ak := arn (matVec diag3) e0 0
  expect s!"{pre} Arnoldi k = 0 ritzSize" (ak.ritzSize == 0) s!"{ak.ritzSize}"

/-- Ritz block and Ritz value tests of the Lanczos coefficients (`checkRitzWith`). -/
def checkRitzLanczos (pre : String)
    (lan : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (lanBlock : {k : ℕ} → (c : SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k) →
      Float^[c.ritzSize, c.ritzSize])
    (lanRitz : {n k : ℕ} → SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k →
      SciLeanReborn.LinearAlgebra.Config Float → Float^[k])
    (lanCRitz : {k : ℕ} → SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k →
      SciLeanReborn.LinearAlgebra.Config Float → Float^[k]) : IO Unit := do
  let cfg : SciLeanReborn.LinearAlgebra.Config Float := { tol := 2.220446049250313e-16 }
  -- the symmetric 8×8 matrix, `k = 5`: the eigenvalues of `T₅` (`numpy.linalg.eigvalsh`)
  let b8 : Float^[8] := ⊞[1.0, -1.0, 2.0, 0.5, -2.0, 1.0, 3.0, -0.5]
  let l8 := lan (matVec (lanczosSym 8 11 5.0 4.0)) b8 5
  expect s!"{pre} Lanczos 8×8 ritzSize" (l8.toLanczosCoeffs.ritzSize == 5)
  expect s!"{pre} Lanczos 8×8 ritzBlock" (lanczosBlockIsTridiag l8.toLanczosCoeffs
    (lanBlock l8.toLanczosCoeffs))
  let ref8 : List Float := [-3.464149086853038, -1.9961044083583392, 0.40815588220890464,
    1.1458297574253207, 2.8537568793110197]
  checkRitzReal s!"{pre} Lanczos 8×8 ritz" (lanCRitz l8.toLanczosCoeffs cfg) 5 ref8 1e-10
  checkRitzReal s!"{pre} Lanczos 8×8 ritz of l" (lanRitz l8 cfg) 5 ref8 1e-10
  -- the symmetric 50×50 matrix, `k = 20`: `T₂₀` (the smallest value is within `3e-9` of the
  -- smallest eigenvalue `-8.276403240803667` of `A`)
  let b50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let l50 := lan (matVec (lanczosSym 50 101 50.0 50.0)) b50 20
  let r50 := lanCRitz l50.toLanczosCoeffs cfg
  checkRitzReal s!"{pre} Lanczos 50×50 ritz" r50 20
    [-8.276403237876067, -7.086761684313454, -6.833540423626103, -6.028339092170064,
      -5.077597005141186, -4.670367113129978, -3.6140397294758224, -2.5499080615183756,
      -1.6945795321799717, -1.0260461051017142, 0.4836310171643933, 1.919588686532195,
      2.604326770078838, 3.6285537692894754, 4.430956299988038, 5.214680742731802,
      6.096859144571051, 6.459763900309572, 6.741780372892191, 7.721952087759205] 1e-10
  expectNear s!"{pre} Lanczos 50×50 smallest ritz vs λ_min(A)" r50[(0 : Fin 20)]
    (-8.276403240803667) 1e-8
  -- the exact breakdown `diag(1, 1, 3, 3)`, `b = (1, 1, 1, 1)`, `k = 4`: `steps = 1`, `m = 2`,
  -- `T₂ = [[2, 1], [1, 2]]` with the eigenvalues `1` and `3` of `A`; zero padding after
  let D4 : Float^[4, 4] := ⊞[[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 3.0, 0.0],
    [0.0, 0.0, 0.0, 3.0]]
  let lb := lan (matVec D4) ⊞[1.0, 1.0, 1.0, 1.0] 4
  expect s!"{pre} Lanczos breakdown ritzSize" (lb.toLanczosCoeffs.ritzSize == 2)
  expect s!"{pre} Lanczos breakdown ritzBlock" (lanczosBlockIsTridiag lb.toLanczosCoeffs
    (lanBlock lb.toLanczosCoeffs))
  checkRitzReal s!"{pre} Lanczos breakdown ritz" (lanCRitz lb.toLanczosCoeffs cfg) 2 [1.0, 3.0]
    1e-14
  -- `diag(2, 3, 5)`, `b = e₀`: `m = 1`, the Ritz value is `2`
  let D3 : Float^[3, 3] := ⊞[[2.0, 0.0, 0.0], [0.0, 3.0, 0.0], [0.0, 0.0, 5.0]]
  let ld := lan (matVec D3) ⊞[1.0, 0.0, 0.0] 3
  checkRitzReal s!"{pre} Lanczos diagonal ritz" (lanCRitz ld.toLanczosCoeffs cfg) 1 [2.0] 1e-14
  -- `k = 0`
  let lk := lan (matVec D3) ⊞[1.0, 0.0, 0.0] 0
  expect s!"{pre} Lanczos k = 0 ritzSize" (lk.toLanczosCoeffs.ritzSize == 0)

/-- Ritz block and Ritz value tests of one set of entry points (the Impl or the base ones); throws
on failure. The Ritz values are `schur` of the block with `tol = 2.220446049250313e-16` (the default
`tol = 0` runs `schur` to its iteration limit on generic blocks, see the Phase 4 findings), read
by `Schur.eigenvalues`:

* the Arnoldi Ritz values of the 6×6 case of `checkArnoldiWith` (`k = 4`: a complex pair and two
  real values) against `numpy.linalg.eigvals` of `H₄` (NumPy 2.3.3, `reference/plan_values.py`)
  sorted by `(re, im)`, at absolute `1e-10`;
* the Lanczos Ritz values of the symmetric 8×8 (`k = 5`) and 50×50 (`k = 20`) cases of
  `checkLanczosWith` against `numpy.linalg.eigvalsh` of `T_k`, at absolute `1e-10`, with the
  ascending order checked (the 50×50 smallest value also against `λ_min(A)` at `1e-8`);
* breakdowns, where the Ritz values are eigenvalues of `A`: the cyclic shift of size 3 (the cube
  roots of unity, from `m = 3` of `k = 4`), `diag(1, 1, 3, 3)` with `b = (1, 1, 1, 1)` (the
  eigenvalues `1` and `3` from `m = 2` of `k = 4`) and `diag(2, 3, 5)` with `b = e₀` (`2`, `m = 1`);
* the Ritz blocks themselves (the leading block of `h`; the tridiagonal block of `α`, `β`), the
  sizes `m`, exact zeros after `m`, and `k = 0` (`m = 0`). -/
def checkRitzWith (pre : String)
    (lan : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k)
    (arn : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → (k : ℕ) →
      SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k)
    (arnBlock : {n k : ℕ} → (a : SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k) →
      Float^[a.ritzSize, a.ritzSize])
    (lanBlock : {k : ℕ} → (c : SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k) →
      Float^[c.ritzSize, c.ritzSize])
    (arnRitz : {n k : ℕ} → SciLeanReborn.LinearAlgebra.Arnoldi Float (Float^[n]) k →
      SciLeanReborn.LinearAlgebra.Config Float → Float^[k] × Float^[k])
    (lanRitz : {n k : ℕ} → SciLeanReborn.LinearAlgebra.Lanczos Float (Float^[n]) k →
      SciLeanReborn.LinearAlgebra.Config Float → Float^[k])
    (lanCRitz : {k : ℕ} → SciLeanReborn.LinearAlgebra.LanczosCoeffs Float k →
      SciLeanReborn.LinearAlgebra.Config Float → Float^[k]) : IO Unit := do
  checkRitzArnoldi pre arn arnBlock arnRitz
  checkRitzLanczos pre lan lanBlock lanRitz lanCRitz

/-- The 50×50 matrix `S A S` of the CG tests, `A = choleskyD50` and `S = diag(1 + (i % 4) / 2)`:
symmetric positive definite (a congruence of `A`; smallest eigenvalue `58.28`, condition number
`6.61`) with a diagonal that varies by a factor `6.25`, so that the Jacobi preconditioner is not a
scalar (`reference/plan_values.py`). -/
def cgScaled50 : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
  let s : Fin 50 → Float := fun i => 1.0 + (i.val % 4 : ℕ).toFloat / 2.0
  s ij.1 * choleskyD50[(ij.1, ij.2)] * s ij.2

/-- The dense operator `x ↦ A x`, in place and ignoring its buffer. -/
def cgDense {n : ℕ} (A : Float^[n, n]) : Float^[n] → Float^[n] → Float^[n] := fun x _ => matVec A x

/-- The Jacobi preconditioner `r ↦ r / diag A`, ignoring its buffer. -/
def cgJacobi {n : ℕ} (A : Float^[n, n]) : Float^[n] → Float^[n] → Float^[n] :=
  fun r _ => Tensor.ofFn fun i : Fin n => r[i] / A[(i, i)]

/-- The Jacobi preconditioner written into its buffer entry by entry (`z.set`). -/
def cgJacobiInPlace {n : ℕ} (A : Float^[n, n]) (r z : Float^[n]) : Float^[n] := Id.run do
  let mut z := z
  for i in List.finRange n do
    z := z.set i (r[i] / A[(i, i)])
  return z

/-- The 1D Laplacian `tridiag(-1, 2, -1)` written into its buffer entry by entry (`y.set`), with
the same arithmetic as `Examples.laplacian1D`. -/
def cgLaplacianInPlace (n : ℕ) (x y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for i in List.finRange n do
    y := y.set i (2 * x[i] - (if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0)
      - (if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)] else 0))
  return y

/-- The configuration of the CG tests: `maxIter := 10 n` (the former default at dimension `n`) with
the given tolerances. -/
def kcfg (n : ℕ) (rtol : Float := 1e-5) (atol : Float := 0) :
    SciLeanReborn.LinearAlgebra.KrylovConfig Float :=
  let c : SciLeanReborn.LinearAlgebra.KrylovConfig Float := .ofDim n
  { c with rtol := rtol, atol := atol }

/-- The statistics of a CG result: the status and `iterations`, `matvecs = iterations + 2`, and
`residualNorm` equal to the recomputed `‖b - A x‖` (the same operator and norm, so equal to
rounding: absolute tolerance `1e-15`). -/
def checkCGStats {n : ℕ} (name : String) (A : Float^[n] → Float^[n] → Float^[n]) (b : Float^[n])
    (r : SciLeanReborn.LinearAlgebra.Result Float (Float^[n]))
    (status : SciLeanReborn.LinearAlgebra.Status) (its : ℕ) : IO Unit := do
  expect s!"{name} status" (r.status == status) s!"{repr r.status}"
  expect s!"{name} iterations" (r.iterations == its) s!"{r.iterations}"
  expect s!"{name} matvecs = iterations + 2" (r.matvecs == r.iterations + 2) s!"{r.matvecs}"
  let res : Float := RNorm.rnorm (b - A r.x 0)
  expectNear s!"{name} residualNorm = ‖b - A x‖" r.residualNorm res 1e-15

/-- Whether two CG results are identical (`x` and `residualNorm` bit for bit). -/
def cgSame {n : ℕ} (u v : SciLeanReborn.LinearAlgebra.Result Float (Float^[n])) : Bool :=
  vecDiff u.x v.x == 0 && u.residualNorm == v.residualNorm && u.status == v.status &&
    u.iterations == v.iterations && u.matvecs == v.matvecs

/-- One 50×50 CG case: `checkCGStats` with the model's iteration count, the
residual within a factor `2` of the threshold `1e-10 ‖b‖` (`‖b‖ = 106.89`; the recurrence residual
and the true one agree to rounding, the margin is for the stopping iteration), entries `0, 17, 49`
and the sums of `x` and `|x|` against the NumPy model of `reference/plan_values.py` at the given
absolute tolerances (the model and the Lean code differ in the order of summation of the dot
products only). -/
def checkCG50 (pre : String)
    (cgIn : {n : ℕ} → (Float^[n] → Float^[n] → Float^[n]) → Float^[n] → Float^[n] →
      SciLeanReborn.LinearAlgebra.KrylovConfig Float → (Float^[n] → Float^[n] → Float^[n]) →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[n]))
    (A : Float^[50, 50]) (M : Float^[50] → Float^[50] → Float^[50]) (x0 : Float^[50])
    (its : ℕ) (e0 e17 e49 sx sax : Float) (tolE tolS : Float) : IO Unit := do
  let b : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let r := cgIn (cgDense A) b x0 (kcfg 50 1e-10) M
  checkCGStats pre (cgDense A) b r .converged its
  expect s!"{pre} residual within 2 × threshold" (r.residualNorm ≤ 2 * 1e-10 * 106.88779163215975)
    s!"{r.residualNorm}"
  expectNear s!"{pre} x[0] (numpy model)" r.x[(0 : Fin 50)] e0 tolE
  expectNear s!"{pre} x[17] (numpy model)" r.x[(17 : Fin 50)] e17 tolE
  expectNear s!"{pre} x[49] (numpy model)" r.x[(49 : Fin 50)] e49 tolE
  let sum := (List.finRange 50).foldl (fun s i => s + r.x[i]) (0 : Float)
  let sumAbs := (List.finRange 50).foldl (fun s i => s + r.x[i].abs) (0 : Float)
  expectNear s!"{pre} sum x (numpy model)" sum sx tolS
  expectNear s!"{pre} sum |x| (numpy model)" sumAbs sax tolS

/-- Conjugate gradients tests of one in-place entry point `cgIn` (the Impl or the base one); throws
on failure. The references are `scipy.sparse.linalg.cg` (SciPy 1.16.2, which stops on
`‖r‖ < max (atol, rtol ‖b‖)`, tests at the start of the next iteration and does not report the
iteration count) and the NumPy 2.3.3 model `cg_model` of exactly this recurrence in
`reference/plan_values.py`, whose iteration counts and statuses are compared.

* the 1D Laplacian of size 20 (`Examples.laplacian1D`), `b = 1`, `x₀ = 0`, `rtol = 1e-10` (the case
  of `Examples.cgLaplacian`): `converged` after 10 iterations (the Krylov space of `b` has dimension
  10 by symmetry, and the residual of the model is exactly `0`), `matvecs = 12`, `x` against the
  exact solution `xᵢ = (i + 1)(20 - i)/2` (SciPy gets exactly these integers) at absolute `1e-12`
  (entries up to 55; measured: exactly equal); `residualNorm` equal to the recomputed `‖b - A x‖` and at most the threshold
  `1e-10 ‖b‖ = 4.47e-10`. The in-place operator `cgLaplacianInPlace`, which writes into its buffer
  entry by entry, gives the identical result (same arithmetic). `maxIter = 10` is still
  `converged` (the stopping test comes before the budget test), `maxIter = 9` is `maxIter` with 9
  iterations;
* `maxIter = 3` and `7`: status `maxIter`, that many iterations, `matvecs = iterations + 2`, `x`
  against SciPy with `maxiter` the same (exact integers `27` and `49` in the middle) at `1e-12`
  (measured: exactly equal),
  `residualNorm` against the model (`10.583…`, `4.899…`, relative `1e-10`);
* the 50×50 matrices `choleskyD50` (8 iterations) and `cgScaled50` (21 iterations), `b_i = i - 20`,
  `rtol = 1e-10`, without and with the Jacobi preconditioner `M r = r / diag A` (`choleskyD50`: a
  constant diagonal, so 8 iterations again; `cgScaled50`: 8 instead of 21) and the in-place
  Jacobi, entries and sums against the model at `1e-13` (measured: at most `1.3e-15`, a few ulps
  from the order of summation of the dot products; model and SciPy agree to `0.0` in the model
  script) and `choleskyD50` from a generic `x₀`: `checkCG50`;
* `x₀` exact (the exact Laplacian solution, dyadic): `converged`, 0 iterations, `matvecs = 2`, `x`
  returned unchanged, `residualNorm = 0`; with the negative threshold `rtol = atol = -1` the
  same `x₀` is a `ρ₀ = 0` breakdown (0 iterations, `matvecs = 2`);
* `b = 0`, `x₀ = 0`: `converged`, 0 iterations, `matvecs = 2`, `x = 0`; `b = 0`, `x₀ = 1` with
  `atol = 1e-8` (the threshold `rtol ‖b‖` is `0`): 10 iterations, `residualNorm ≤ 1e-8`; `n = 0`;
* the three breakdowns (dyadic data, exact in `Float`): `δ ≤ 0` for `A = diag(1, -2)`, `b = (1, 1)`
  (status `breakdown` with `1` iteration, `matvecs = 3`, `x = x₀ = 0` unchanged, `residualNorm =
  √2`); `ρ₀ ≤ 0` for `M = -I`, `A = diag(2, 3)`, `b = (1, 2)` (0 iterations, `matvecs = 2`,
  `x = 0`, `residualNorm = √5`); `ρ' ≤ 0` for `A = 2 I`, `b = (1, 2)` with the negative threshold
  `rtol = atol = -1`: after one iteration `r = 0` exactly, the stopping test `0 ≤ -1` fails, then
  `z = 0` and `ρ' = 0` (`x = (0.5, 1)`, 1 iteration, `matvecs = 3`, `residualNorm = 0`); the same
  system with the default config is `converged` after one iteration (the stopping test comes
  before the breakdown test). -/
def checkCGWith (pre : String)
    (cgIn : {n : ℕ} → (Float^[n] → Float^[n] → Float^[n]) → Float^[n] → Float^[n] →
      SciLeanReborn.LinearAlgebra.KrylovConfig Float → (Float^[n] → Float^[n] → Float^[n]) →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[n])) : IO Unit := do
  let idM {n : ℕ} : Float^[n] → Float^[n] → Float^[n] := fun r _ => r
  -- the Laplacian
  let ones20 : Float^[20] := Tensor.ofFn fun _ : Fin 20 => 1
  let lap : Float^[20] → Float^[20] → Float^[20] := fun x _ => Examples.laplacian1D 20 x
  let zero20 : Float^[20] := 0
  let xex : Float^[20] := Tensor.ofFn fun i : Fin 20 =>
    ((i.val + 1 : ℕ).toFloat * (20 - i.val : ℕ).toFloat) / 2
  let r := cgIn lap ones20 zero20 (kcfg 20 1e-10) idM
  checkCGStats s!"{pre} Laplacian" lap ones20 r .converged 10
  expect s!"{pre} Laplacian matvecs" (r.matvecs == 12) s!"{r.matvecs}"
  let ex := vecDiff r.x xex
  expect s!"{pre} Laplacian |x - exact| ≤ 1e-12" (ex ≤ 1e-12) s!"{ex}"
  expect s!"{pre} Laplacian residual ≤ threshold" (r.residualNorm ≤ 1e-10 * vecNorm ones20)
    s!"{r.residualNorm}"
  let rIn := cgIn (cgLaplacianInPlace 20) ones20 zero20 (kcfg 20 1e-10) (cgJacobiInPlace
    (Tensor.ofFn fun ij : Fin 20 × Fin 20 => if ij.1 = ij.2 then 1 else 0))
  expect s!"{pre} Laplacian in-place operator and preconditioner (identity matrix) = pure"
    (cgSame r rIn)
  let rIn2 := cgIn (cgLaplacianInPlace 20) ones20 zero20 (kcfg 20 1e-10) idM
  expect s!"{pre} Laplacian in-place operator = pure" (cgSame r rIn2)
  -- budget
  checkCGStats s!"{pre} Laplacian maxIter 10" lap ones20
    (cgIn lap ones20 zero20 { rtol := 1e-10, maxIter := 10 } idM) .converged 10
  checkCGStats s!"{pre} Laplacian maxIter 9" lap ones20
    (cgIn lap ones20 zero20 { rtol := 1e-10, maxIter := 9 } idM) .maxIter 9
  let r3 := cgIn lap ones20 zero20 { rtol := 1e-10, maxIter := 3 } idM
  checkCGStats s!"{pre} Laplacian maxIter 3" lap ones20 r3 .maxIter 3
  expectRel s!"{pre} Laplacian maxIter 3 residualNorm (numpy model)" r3.residualNorm
    10.583005244258363 1e-10
  checkVecNear s!"{pre} Laplacian maxIter 3 x" r3.x
    [10, 19, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 19, 10] 1e-12
  let r7 := cgIn lap ones20 zero20 { rtol := 1e-10, maxIter := 7 } idM
  checkCGStats s!"{pre} Laplacian maxIter 7" lap ones20 r7 .maxIter 7
  expectRel s!"{pre} Laplacian maxIter 7 residualNorm (numpy model)" r7.residualNorm
    4.898979485566356 1e-10
  checkVecNear s!"{pre} Laplacian maxIter 7 x" r7.x
    [10, 19, 27, 34, 40, 45, 49, 49, 49, 49, 49, 49, 49, 49, 45, 40, 34, 27, 19, 10] 1e-12
  -- the 50×50 matrices, plain, Jacobi, in-place Jacobi
  let zero50 : Float^[50] := 0
  checkCG50 s!"{pre} choleskyD50" cgIn choleskyD50 idM zero50 8
    (-0.33074235633430477) (-0.051334092731025495) 0.4858915340046507
    3.7171653603578214 10.772447032472316 1e-13 1e-13
  checkCG50 s!"{pre} choleskyD50 Jacobi" cgIn choleskyD50 (cgJacobi choleskyD50) zero50 8
    (-0.33074235633430477) (-0.051334092731025495) 0.4858915340046507
    3.7171653603578214 10.772447032472316 1e-13 1e-13
  checkCG50 s!"{pre} cgScaled50" cgIn cgScaled50 idM zero50 21
    (-0.33121022231885533) (-0.022883370132173092) 0.2149852637433998
    1.6863012497943386 5.185415868823869 1e-13 1e-13
  checkCG50 s!"{pre} cgScaled50 Jacobi" cgIn cgScaled50 (cgJacobi cgScaled50) zero50 8
    (-0.3312102223171047) (-0.02288337013811903) 0.21498526373647772
    1.6863012497990881 5.185415868837029 1e-13 1e-13
  checkCG50 s!"{pre} cgScaled50 in-place Jacobi" cgIn cgScaled50 (cgJacobiInPlace cgScaled50)
    zero50 8 (-0.3312102223171047) (-0.02288337013811903) 0.21498526373647772
    1.6863012497990881 5.185415868837029 1e-13 1e-13
  -- a generic starting point: `x₀ᵢ = ((3 i) % 7) - 3`
  let x0g : Float^[50] := Tensor.ofFn fun i : Fin 50 => (((3 * i.val) % 7 : ℕ).toFloat) - 3.0
  let bg : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let rg := cgIn (cgDense choleskyD50) bg x0g (kcfg 50 1e-10) idM
  checkCGStats s!"{pre} choleskyD50 generic x0" (cgDense choleskyD50) bg rg .converged 8
  let sg := (List.finRange 50).foldl (fun s i => s + rg.x[i]) (0 : Float)
  expectNear s!"{pre} choleskyD50 generic x0 sum x (numpy model)" sg 3.717165360253982 1e-13
  -- `x₀` exact: no iteration
  let re := cgIn lap ones20 xex (kcfg 20 1e-10) idM
  checkCGStats s!"{pre} exact x0" lap ones20 re .converged 0
  expect s!"{pre} exact x0 returns x0" (vecDiff re.x xex == 0)
  expect s!"{pre} exact x0 residualNorm" (re.residualNorm == 0) s!"{re.residualNorm}"
  let reNeg := cgIn lap ones20 xex (kcfg 20 (-1) (-1)) idM
  checkCGStats s!"{pre} exact x0, negative threshold (ρ₀ = 0)" lap ones20 reNeg .breakdown 0
  expect s!"{pre} exact x0, negative threshold returns x0" (vecDiff reNeg.x xex == 0)
  -- `b = 0`
  let rz := cgIn lap zero20 zero20 (kcfg 20 1e-10) idM
  checkCGStats s!"{pre} b = 0" lap zero20 rz .converged 0
  expect s!"{pre} b = 0 x = 0" (vecNorm rz.x == 0)
  let rz1 := cgIn lap zero20 ones20 (kcfg 20 1e-10 1e-8) idM
  checkCGStats s!"{pre} b = 0, x0 = 1, atol 1e-8" lap zero20 rz1 .converged 10
  expect s!"{pre} b = 0, x0 = 1, atol 1e-8 residualNorm" (rz1.residualNorm ≤ 1e-8)
    s!"{rz1.residualNorm}"
  -- `n = 0`
  let e : Float^[0] := Tensor.ofFn fun i : Fin 0 => i.elim0
  let r0 := cgIn (fun x _ => x) e e (kcfg 0) idM
  expect s!"{pre} n = 0" (r0.status == .converged && r0.iterations == 0 && r0.matvecs == 2)
    s!"{repr r0.status}, {r0.iterations}, {r0.matvecs}"
  -- breakdowns
  let ind : Float^[2] → Float^[2] → Float^[2] := fun x _ => ⊞[x[(0 : Fin 2)], -2 * x[(1 : Fin 2)]]
  let b11 : Float^[2] := ⊞[1.0, 1.0]
  let rd := cgIn ind b11 0 (kcfg 2) idM
  checkCGStats s!"{pre} breakdown δ ≤ 0" ind b11 rd .breakdown 1
  expect s!"{pre} breakdown δ ≤ 0 x = x0" (vecNorm rd.x == 0)
  expectNear s!"{pre} breakdown δ ≤ 0 residualNorm" rd.residualNorm 1.4142135623730951 1e-15
  let diag23 : Float^[2] → Float^[2] → Float^[2] :=
    fun x _ => ⊞[2 * x[(0 : Fin 2)], 3 * x[(1 : Fin 2)]]
  let b12 : Float^[2] := ⊞[1.0, 2.0]
  let r0b := cgIn diag23 b12 0 (kcfg 2) (fun r _ => -r)
  checkCGStats s!"{pre} breakdown ρ₀ ≤ 0" diag23 b12 r0b .breakdown 0
  expect s!"{pre} breakdown ρ₀ ≤ 0 x = x0" (vecNorm r0b.x == 0)
  expectNear s!"{pre} breakdown ρ₀ ≤ 0 residualNorm" r0b.residualNorm 2.23606797749979 1e-15
  let two : Float^[2] → Float^[2] → Float^[2] := fun x _ => (2.0 : Float) • x
  let rp := cgIn two b12 0 (kcfg 2 (-1) (-1)) idM
  checkCGStats s!"{pre} breakdown ρ' ≤ 0" two b12 rp .breakdown 1
  checkVecNear s!"{pre} breakdown ρ' ≤ 0 x" rp.x [0.5, 1.0] 0
  expect s!"{pre} breakdown ρ' ≤ 0 residualNorm" (rp.residualNorm == 0) s!"{rp.residualNorm}"
  let rpc := cgIn two b12 0 (kcfg 2) idM
  checkCGStats s!"{pre} stopping test before breakdown" two b12 rpc .converged 1
  checkVecNear s!"{pre} stopping test before breakdown x" rpc.x [0.5, 1.0] 0

/-- The base `cg` (pure operators) is `cgInPlace` with buffer-ignoring operators: bit for bit the
same results on the Laplacian, `cgScaled50` with and without Jacobi, a maxIter run and a
breakdown; throws on failure. -/
def checkCGPure (pre : String)
    (cgIn : {n : ℕ} → (Float^[n] → Float^[n] → Float^[n]) → Float^[n] → Float^[n] →
      SciLeanReborn.LinearAlgebra.KrylovConfig Float → (Float^[n] → Float^[n] → Float^[n]) →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[n]))
    (cgPure : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → Float^[n] →
      SciLeanReborn.LinearAlgebra.KrylovConfig Float → (Float^[n] → Float^[n]) →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[n])) : IO Unit := do
  let ones20 : Float^[20] := Tensor.ofFn fun _ : Fin 20 => 1
  let a1 : Float^[20] → Float^[20] := fun x => Examples.laplacian1D 20 x
  expect s!"{pre} Laplacian"
    (cgSame (cgPure a1 ones20 0 (kcfg 20 1e-10) (fun r => r))
      (cgIn (fun x _ => a1 x) ones20 0 (kcfg 20 1e-10) (fun r _ => r)))
  expect s!"{pre} Laplacian maxIter 3"
    (cgSame (cgPure a1 ones20 0 { rtol := 1e-10, maxIter := 3 } (fun r => r))
      (cgIn (fun x _ => a1 x) ones20 0 { rtol := 1e-10, maxIter := 3 } (fun r _ => r)))
  let b50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let a50 : Float^[50] → Float^[50] := matVec cgScaled50
  let j50 : Float^[50] → Float^[50] := fun r => cgJacobi cgScaled50 r 0
  let rj := cgPure a50 b50 0 (kcfg 50 1e-10) j50
  expect s!"{pre} cgScaled50 Jacobi"
    (cgSame rj (cgIn (fun x _ => a50 x) b50 0 (kcfg 50 1e-10) (fun r _ => j50 r)))
  expect s!"{pre} cgScaled50 Jacobi 8 iterations" (rj.status == .converged && rj.iterations == 8)
    s!"{repr rj.status}, {rj.iterations}"
  let ind : Float^[2] → Float^[2] := fun x => ⊞[x[(0 : Fin 2)], -2 * x[(1 : Fin 2)]]
  let rb := cgPure ind ⊞[1.0, 1.0] 0 (kcfg 2) (fun r => r)
  expect s!"{pre} breakdown" (rb.status == .breakdown && rb.iterations == 1 && rb.matvecs == 3)
    s!"{repr rb.status}, {rb.iterations}, {rb.matvecs}"

/-- The dense operator `x ↦ A x` written into its buffer entry by entry (`y.set`), with the
arithmetic of `matVec`. -/
def matVecInPlace {n : ℕ} (A : Float^[n, n]) (x y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for i in List.finRange n do
    y := y.set i ((List.finRange n).foldl (fun s j => s + A[(i, j)] * x[j]) (0 : Float))
  return y

/-- The entry `(i, j)` of a flat row-major `m × n` matrix stored as a `Vector` (the Hessenberg
storage of `GMRES.Storage`), `0` outside. -/
def fentV {m n : ℕ} (a : Vector Float (m * n)) (i j : ℕ) : Float :=
  if h : i < m ∧ j < n then a[QR.flatIdx m n i j h.1 h.2] else 0

/-- The maximum absolute entry of `u - v` for two `Vector`s. -/
def vecDiffV {n : ℕ} (u v : Vector Float n) : Float :=
  (List.finRange n).foldl (fun m i => max m (u[i] - v[i]).abs) 0

/-- `checkVecNear` for a `Vector`. -/
def checkVecNearV {n : ℕ} (name : String) (v : Vector Float n) (ref : List Float) (tol : Float) :
    IO Unit :=
  for i in List.finRange n do
    expectNear s!"{name}[{i}] (scipy)" v[i] ref[i.val]! tol

/-- One GMRES cycle of length `m` on the in-place operator `A` without preconditioner (`M` returns
its argument), from the residual `r₀`: `GMRES.start` on the zero storage with
`β = ‖r₀‖`, then `GMRES.cycle` from `j = 0` with the threshold `thr` and the budget `fuel`. -/
def gmresCycleOf {n : ℕ} (A : Float^[n] → Float^[n] → Float^[n]) (r0 : Float^[n]) (m : ℕ)
    (thr : Float) (fuel : ℕ) :
    GMRES.Storage Float Float (Float^[n]) m × ℕ × ℕ × Option SciLeanReborn.LinearAlgebra.Status :=
  let s := GMRES.start (GMRES.Storage.zero (R := Float) (K := Float) (X := Float^[n]) m) r0
    (RNorm.rnorm r0)
  GMRES.cycle A (fun r _ => r) thr fuel 0 s

/-- Compares the storage of a cycle with the reference lists of the NumPy model (`h` by rows, `g`,
`cs`, `sn`, and the basis one vector per row) entry by entry at the absolute tolerance `tol`. -/
def checkGMRESStorage {n m : ℕ} (pre : String) (s : GMRES.Storage Float Float (Float^[n]) m)
    (Href : List (List Float)) (gRef csRef snRef : List Float) (Vref : List (List Float))
    (tol : Float) : IO Unit := do
  for i in List.finRange (m + 1) do
    for j in List.finRange m do
      expectNear s!"{pre} rotated h[{i},{j}] (numpy model)" (fentV s.h i.val j.val)
        ((Href[i.val]!)[j.val]!) tol
  for i in List.finRange (m + 1) do
    expectNear s!"{pre} g[{i}] (numpy model)" s.g[i] gRef[i.val]! tol
  for j in List.finRange m do
    expectNear s!"{pre} cs[{j}] (numpy model)" s.cs[j] csRef[j.val]! tol
    expectNear s!"{pre} sn[{j}] (numpy model)" s.sn[j] snRef[j.val]! tol
  for i in List.finRange (m + 1) do
    for r in List.finRange n do
      expectNear s!"{pre} v{i}[{r}] (numpy model)" (s.basis.get i)[r] ((Vref[i.val]!)[r.val]!) tol

/-- The kernels of one GMRES cycle (`Impl/GMRES.lean`); throws on failure.

The reference is the NumPy 2.3.3 model `gmres_cycle_model` of `reference/plan_values.py`: the same
cycle (modified Gram–Schmidt Arnoldi on `A M`, the earlier rotations, the new rotation by the scaled
`givens` formula, the lucky breakdown test and the stopping test `|gⱼ₊₁| ≤ thr`), with the same
arithmetic up to the order of summation of the dot products and norms.

* the generic nonsymmetric 6×6 `arnoldiA6`, `r₀ = [1, -2, 0.5, 3, -1, 2]` (the `b` of the Arnoldi
  test, so `v₀` is the same), `m = 4`, no preconditioner and the threshold `-1`: a full cycle
  (`steps = 4`, `4` solution columns, outcome `none`); the rotated `h`, `g`, the rotations `cs`,
  `sn` and the basis against the model at absolute `1e-12` (entries at most `3.4`; the model's
  unrotated `H̄` equals that of `arnoldi_model` to `1.2e-15`). `|g[4]|` against
  `min_y ‖β e₀ - H̄ y‖ = 2.284179941403655` of `numpy.linalg.lstsq` (relative `1e-12`), `backSolve`
  against `scipy.linalg.solve_triangular` of the leading `4 × 4` block of the rotated `h` with
  `g[0..4)` (SciPy 1.16.2, `1e-12`; it agrees with the `lstsq` solution to `6.7e-16`), and
  `combine` against the model's `V₄ᵀ y` (`1e-12`) and against the direct sum `Σᵢ yᵢ vᵢ` of the
  Lean values (bit for bit: the same order of summation); the operator written into its buffer
  gives the bit-identical cycle;
* the stopping test in the middle of the cycle: with `thr = 3` the residuals `4.08, 3.60, 2.35`
  after the steps `0, 1, 2` stop it after step `2` (`steps = 3`, outcome `converged`, `|g[3]| =
  2.348657597006919`); the budget: with `fuel = 2` it stops after step `1` with outcome `maxIter`
  and `steps = 2` (`g[2] = 3.6034962558220425`), with `fuel = 0` without a step;
* `backSolve` with `c < m` leaves the entries after `c` zero (`c = 2` of the full 6×6 cycle);
* two exact lucky breakdowns at `Float` (entries `0` and `±1`, all exact; GAP(N18): the tests are
  the exact `hⱼ₊₁ⱼ = 0` and `rⱼⱼ = 0`): the cyclic shift of size 3 (`e₀ → e₁ → e₂ → e₀`) with
  `r₀ = e₀`, `m = 4`: `h[3, 2] = ‖w‖ = 0` at step `2` and `r₂₂ = 1`, so the outcome is `converged`
  with `steps = 3` and `3` solution columns, `g = [0, -0, 1, -0, 0]`, `y = [0, -0, 1]`, `V y = e₂`
  and `A (V y) = e₀`; the nilpotent shift `e₀ → e₁ → e₂ → 0` with `r₀ = e₀`: `w = 0` at step `2`, so
  column `2` is zero and `r₂₂ = 0`, the outcome is `breakdown` with `steps = 3` and `2` solution
  columns, and `y = 0` (the minimizer over `span(e₀, e₁)`, residual `|g[2]| = 1`). -/
def checkGMRESCycle : IO Unit := do
  let b6 : Float^[6] := ⊞[1.0, -2.0, 0.5, 3.0, -1.0, 2.0]
  let A6 : Float^[6] → Float^[6] → Float^[6] := fun x _ => matVec arnoldiA6 x
  let (s, steps, cols, out) := gmresCycleOf A6 b6 4 (-1) 10
  expect "GMRES cycle 6×6 steps" (steps == 4 && cols == 4) s!"{steps}, {cols}"
  expect "GMRES cycle 6×6 outcome" (out == none) s!"{repr out}"
  checkGMRESStorage "GMRES cycle 6×6" s
    [[1.720531101935467, -0.20317460318952985, 1.871234938299906, 1.0535515175550225],
      [0.0, 3.314258367407602, 0.23886865371502508, 0.6874044722651151],
      [0.0, 0.0, 1.8379906468468912, 0.343263407645361],
      [0.0, 0.0, 0.0, 1.584346375926351], [0.0, 0.0, 0.0, 0.0]]
    [-1.6227745724098237, -1.9056278286739643, 2.73294580219681, 0.5465478051072088,
      2.2841799414036554]
    [-0.369864651471732, 0.46748423368297776, 0.7584150525427313, -0.23270646423885633]
    [0.9290856470701151, 0.8840014090813653, 0.6517718988086293, 0.9725470176302274]
    [[0.2279211529192759, -0.4558423058385518, 0.11396057645963795, 0.6837634587578276,
        -0.2279211529192759, 0.4558423058385518],
      [-0.49741864223449345, 0.44232993267106413, -0.1685066410175483, -0.04860768490890808,
        -0.2511397053626922, 0.6805075887247142],
      [0.22012747423517212, 0.11731479343379889, 0.5650426032972308, -0.1760489358930681,
        0.6256065223574132, 0.4428670705102139],
      [0.425005840912899, 0.7623615817160708, 0.07179965652977142, 0.4356713417337269,
        -0.10980622942339324, -0.17650138018510866],
      [0.6806943970999486, -0.039126122414930097, -0.29022192027758104, -0.5092781190002957,
        -0.32266424989072096, 0.29566721265957374]] 1e-12
  -- the rotated entries below the diagonal are exact zeros
  expect "GMRES cycle 6×6 R̄ upper triangular" ((List.range 5).all fun i =>
    (List.range 4).all fun j => j ≥ i || fentV s.h i j == 0)
  expectRel "GMRES cycle 6×6 |g[4]| = min ‖β e₀ - H̄ y‖ (numpy lstsq)" s.g[(4 : Fin 5)].abs
    2.284179941403655 1e-12
  -- the rotations are rotations: `c² + s² = 1`
  for j in List.finRange 4 do
    expectNear s!"GMRES cycle 6×6 c{j}² + s{j}² = 1" (s.cs[j] * s.cs[j] + s.sn[j] * s.sn[j]) 1 1e-15
  let y := GMRES.backSolve 4 (by omega) s.h s.g
  checkVecNearV "GMRES cycle 6×6 backSolve y (solve_triangular)" y
    [-2.789966764748442, -0.7490512066187442, 1.42249424998901, 0.3449673716630607] 1e-12
  let x := GMRES.combine 4 (by omega) s.basis y
  checkVecNear "GMRES cycle 6×6 combine V y (numpy model)" x
    [0.19644280677778558, 1.3703266036647197, 0.6368122749520204, -1.97140388120959,
      1.6760510554123498, -1.2124312696104165] 1e-12
  let direct : Float^[6] := (List.finRange 4).foldl (fun u i =>
    u + y[i] • s.basis.get i.castSucc) 0
  expect "GMRES cycle 6×6 combine = Σ yᵢ vᵢ" (vecDiff x direct == 0) s!"{vecDiff x direct}"
  -- the residual of `V y` is `|g[4]|`
  expectNear "GMRES cycle 6×6 ‖b - A V y‖ = |g[4]|" (RNorm.rnorm (b6 - matVec arnoldiA6 x))
    s.g[(4 : Fin 5)].abs 1e-13
  -- the operator written into its buffer gives the same cycle
  let (s', steps', _, out') := gmresCycleOf (matVecInPlace arnoldiA6) b6 4 (-1) 10
  expect "GMRES cycle 6×6 in place" (steps' == 4 && out' == none &&
    vecDiffV s'.h s.h == 0
    && vecDiffV s'.g s.g == 0 && vecDiffV s'.cs s.cs == 0 && vecDiffV s'.sn s.sn == 0 &&
    (List.finRange 5).all fun i => vecDiff (s'.basis.get i) (s.basis.get i) == 0)
  -- `backSolve` with `c = 2 < m`: the entries after `c` are zero
  let y2 := GMRES.backSolve 2 (by omega) s.h s.g
  expect "GMRES cycle 6×6 backSolve c = 2 zeros" (y2[(2 : Fin 4)] == 0 && y2[(3 : Fin 4)] == 0)
  expectNear "GMRES cycle 6×6 backSolve c = 2 y[1]" y2[(1 : Fin 4)]
    (s.g[(1 : Fin 5)] / fentV s.h 1 1) 0
  -- the stopping test in the middle of the cycle
  let (st, stepsT, colsT, outT) := gmresCycleOf A6 b6 4 3 10
  expect "GMRES cycle 6×6 thr = 3" (stepsT == 3 && colsT == 3 && outT == some .converged)
    s!"{stepsT}, {colsT}, {repr outT}"
  expectRel "GMRES cycle 6×6 thr = 3 |g[3]| (numpy model)" st.g[(3 : Fin 5)].abs
    2.348657597006919 1e-12
  -- the budget
  let (sf, stepsF, colsF, outF) := gmresCycleOf A6 b6 4 (-1) 2
  expect "GMRES cycle 6×6 fuel 2" (stepsF == 2 && colsF == 2 && outF == some .maxIter)
    s!"{stepsF}, {colsF}, {repr outF}"
  expectNear "GMRES cycle 6×6 fuel 2 g[2] (numpy model)" sf.g[(2 : Fin 5)] 3.6034962558220425 1e-12
  let (_, steps0, cols0, out0) := gmresCycleOf A6 b6 4 (-1) 0
  expect "GMRES cycle 6×6 fuel 0" (steps0 == 0 && cols0 == 0 && out0 == some .maxIter)
    s!"{steps0}, {cols0}, {repr out0}"
  -- GAP(N18): exact lucky breakdown, `hⱼ₊₁ⱼ = 0` with `rⱼⱼ ≠ 0`: the cyclic shift of size 3
  let shift3 : Float^[3, 3] := ⊞[[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]]
  let e0 : Float^[3] := ⊞[1.0, 0.0, 0.0]
  let (sc, stepsC, colsC, outC) := gmresCycleOf (fun x _ => matVec shift3 x) e0 4 (-1) 10
  expect "GMRES cycle shift outcome" (stepsC == 3 && colsC == 3 && outC == some .converged)
    s!"{stepsC}, {colsC}, {repr outC}"
  expect "GMRES cycle shift r₂₂ = 1" (fentV sc.h 2 2 == 1)
  checkGMRESStorage "GMRES cycle shift" sc
    [[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0], [0.0, 0.0, 0.0, 0.0],
      [0.0, 0.0, 0.0, 0.0]]
    [0.0, 0.0, 1.0, 0.0, 0.0] [0.0, 0.0, 1.0, 0.0] [1.0, 1.0, 0.0, 0.0]
    [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]] 0
  let yc := GMRES.backSolve 3 (by omega) sc.h sc.g
  let xc := GMRES.combine 3 (by omega) sc.basis yc
  checkVecNear "GMRES cycle shift V y" xc [0.0, 0.0, 1.0] 0
  checkVecNear "GMRES cycle shift A V y = b" (matVec shift3 xc) [1.0, 0.0, 0.0] 0
  -- GAP(N18): exact lucky breakdown with `rⱼⱼ = 0`: the nilpotent shift `e₀ → e₁ → e₂ → 0`
  let nil3 : Float^[3, 3] := ⊞[[0.0, 0.0, 0.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]]
  let (sz, stepsN, colsN, outN) := gmresCycleOf (fun x _ => matVec nil3 x) e0 4 (-1) 10
  expect "GMRES cycle nilpotent outcome" (stepsN == 3 && colsN == 2 && outN == some .breakdown)
    s!"{stepsN}, {colsN}, {repr outN}"
  expect "GMRES cycle nilpotent column 2 zero" ((List.range 5).all fun i => fentV sz.h i 2 == 0)
  checkGMRESStorage "GMRES cycle nilpotent" sz
    [[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0],
      [0.0, 0.0, 0.0, 0.0]]
    [0.0, 0.0, 1.0, 0.0, 0.0] [0.0, 0.0, 1.0, 0.0] [1.0, 1.0, 0.0, 0.0]
    [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]] 0
  let yn := GMRES.backSolve 2 (by omega) sz.h sz.g
  checkVecNearV "GMRES cycle nilpotent y" yn [0.0, 0.0, 0.0, 0.0] 0
  expect "GMRES cycle nilpotent residual |g[2]| = 1" (sz.g[(2 : Fin 5)].abs == 1)

/-- The nonsymmetric 50×50 matrix of the GMRES tests: `30 sᵢ²` on the diagonal plus
`(((5 i + 11 j + 3 i j + 2 i²) % 13) - 6) / 4` (the entries of `arnoldiA6`), `sᵢ = 1 + (i % 4) / 2`.
Well conditioned (condition number `7.6`, smallest `|λ|` `26.2`, asymmetry `2.75`), with a diagonal
that varies by a factor `6.25`, so that the Jacobi preconditioner helps (`reference/plan_values.py`). -/
def gmresA50 : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
  let i := ij.1.val
  let j := ij.2.val
  let s : Float := 1.0 + (i % 4 : ℕ).toFloat / 2.0
  (if i = j then 30.0 * s * s else 0.0) +
    (((5 * i + 11 * j + 3 * i * j + 2 * i * i) % 13 : ℕ).toFloat - 6.0) / 4.0

/-- The operator of `Examples.gmresConvection`: the stencil `tridiag(-1.5, 2, -0.5)` of size 10. -/
def convection10 (x : Float^[10]) : Float^[10] :=
  Tensor.ofFn fun i : Fin 10 =>
    2 * x[i] - 1.5 * (if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin 10)] else 0)
      - 0.5 * (if h : i.val + 1 < 10 then x[(⟨i.val + 1, h⟩ : Fin 10)] else 0)

/-- The statistics of a GMRES result: the status, `iterations`, `matvecs = iterations + cycles + 1`
for the given number of started `cycles`, and `residualNorm` equal to the recomputed `‖b - A x‖`
(the same operator and norm, so equal to rounding: absolute tolerance `1e-15`). -/
def checkGMRESStats {n : ℕ} (name : String) (A : Float^[n] → Float^[n] → Float^[n])
    (b : Float^[n]) (r : SciLeanReborn.LinearAlgebra.Result Float (Float^[n]))
    (status : SciLeanReborn.LinearAlgebra.Status) (its cycles : ℕ) : IO Unit := do
  expect s!"{name} status" (r.status == status) s!"{repr r.status}"
  expect s!"{name} iterations" (r.iterations == its) s!"{r.iterations}"
  expect s!"{name} matvecs = iterations + cycles + 1" (r.matvecs == its + cycles + 1)
    s!"{r.matvecs}, want {its + cycles + 1}"
  let res : Float := RNorm.rnorm (b - A r.x 0)
  expectNear s!"{name} residualNorm = ‖b - A x‖" r.residualNorm res 1e-15

/-- Entries `0, 17, 49` and the sum of `x : Float^[50]` against the references at the absolute
tolerance `tol`. -/
def checkGMRES50Entries (name : String) (x : Float^[50]) (e0 e17 e49 sx : Float) (tol : Float) :
    IO Unit := do
  expectNear s!"{name} x[0]" x[(0 : Fin 50)] e0 tol
  expectNear s!"{name} x[17]" x[(17 : Fin 50)] e17 tol
  expectNear s!"{name} x[49]" x[(49 : Fin 50)] e49 tol
  let sum := (List.finRange 50).foldl (fun s i => s + x[i]) (0 : Float)
  expectNear s!"{name} sum x" sum sx tol

/-- Restarted GMRES tests of one in-place entry point `gmIn` (the Impl or the base one); throws on
failure. The references are `scipy.sparse.linalg.gmres` (SciPy 1.16.2: its `maxiter` counts restart
cycles and `M` is a left preconditioner, so it is compared by `x` only, unpreconditioned) and the
NumPy 2.3.3 model `gmres_model` of exactly this algorithm in `reference/plan_values.py`
(`gmres_cycle_model` per cycle), whose statuses, iterations and cycles are compared; the model and
SciPy agree to `2e-16` unpreconditioned.

* `Examples.gmresConvection`'s operator (`convection10`, `b = 1`, `rtol = 1e-10`, the default
  `restart = 20`): `converged` after 10 iterations in 1 cycle (`matvecs = 12`), `x` against
  `numpy.linalg.solve` (and SciPy, which agrees with it to `3e-15`) at absolute `1e-13` (entries up to
  7.8; measured `1.8e-15`); `restart = 4`: 56 iterations in 14 cycles (`matvecs = 71`), `x` against
  the solve at `1e-9` (measured `1.9e-10`, the residual of the run);
* the nonsymmetric 50×50 `gmresA50`, `b_i = i - 20`, `rtol = 1e-10` (threshold `1.07e-8`), without
  and with the Jacobi right preconditioner `M r = r / diag A`, with `restart = 0` (one cycle of up to
  `10 n` steps: 27 iterations, 12 with Jacobi) and `restart = 5` (7 cycles and 32 iterations, 3
  cycles and 13 iterations with Jacobi): the counts and `matvecs` against the model; entries `0, 17,
  49` and the sum against the model at `1e-13` (measured: at most `3.6e-15`, the order of
  summation of the dot products), against SciPy (unpreconditioned; `‖b - A x‖ = 7.8e-9` and
  `9.5e-9`) at `1e-13` and against `numpy.linalg.solve` at `1e-9` (measured `1.4e-10`: the
  residual is about `1e-8` and `‖A⁻¹‖ ≈ 1/26`); the residual within a factor `2` of the threshold.
  The in-place operator and preconditioner that write into their buffers give the identical
  result;
* the budget: `maxIter = 5` with `restart = 0` (one cycle of length 5, `maxIter` after 5
  iterations, `matvecs = 7`), `maxIter = 12` with `restart = 5` (cycles of 5, 5 and 2: `maxIter`,
  3 cycles, `matvecs = 16`), `maxIter = 10` with `restart = 5` (the budget ends at the end of the
  second cycle: 2 cycles, `matvecs = 13`, no third cycle is started), and with Jacobi `maxIter = 12`
  is still `converged` (the stopping test comes before the budget test) and `maxIter = 11` is
  `maxIter`; `x` against the model at `1e-13` and `residualNorm` at absolute `1e-12` (measured:
  `1.1e-14`, the rounding of `b - A x`, entries of size 100);
* `x₀` exact (the exact Laplacian solution, dyadic): `converged`, 0 iterations, 1 cycle,
  `matvecs = 2`, `x` unchanged, `residualNorm = 0`; with the negative threshold `rtol = atol = -1`
  the same (`β = 0` exactly: the start test); `b = 0`, `x₀ = 0`: `converged`, 0 iterations; `b = 0`,
  `x₀ = 1` with `atol = 1e-8`: `converged`, `residualNorm ≤ 1e-8`; `n = 0`;
* the exact lucky breakdowns (entries `0`, `±1`, exact at `Float`; GAP(N18)): the cyclic shift of
  size 3 with `b = e₀` (`converged` after 3 iterations in 1 cycle, `x = e₂`, `residualNorm = 0`; the
  same with `restart = 3`), the nilpotent shift (`breakdown` after 3 iterations, `x = 0` since the
  minimizer over the previous steps is `0`, `residualNorm = 1`), and `restart = 2` on the cyclic
  shift, which stagnates (`x = 0` after every cycle) until the budget `10 n = 30`: `maxIter`, 30
  iterations in 15 cycles, `matvecs = 46`. -/
def checkGMRESWith (pre : String)
    (gmIn : {n : ℕ} → (Float^[n] → Float^[n] → Float^[n]) → Float^[n] → Float^[n] →
      SciLeanReborn.LinearAlgebra.KrylovConfig Float → (Float^[n] → Float^[n] → Float^[n]) →
      (restart : ℕ) →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[n])) : IO Unit := do
  let idM {n : ℕ} : Float^[n] → Float^[n] → Float^[n] := fun r _ => r
  -- the convection stencil of `Examples.gmresConvection`
  let ones10 : Float^[10] := Tensor.ofFn fun _ : Fin 10 => 1
  let conv : Float^[10] → Float^[10] → Float^[10] := fun x _ => convection10 x
  let solve10 : List Float := [0.9998758086550078, 1.9995032346200312, 2.9983855125151013,
    3.99503234620031, 4.9849728472559365, 5.954794350422816, 6.864258859923455, 7.592652388425369,
    7.77783297393111, 6.333374730448333]
  let rc := gmIn conv ones10 0 (kcfg 10 1e-10) idM 20
  checkGMRESStats s!"{pre} convection10" conv ones10 rc .converged 10 1
  checkVecNear s!"{pre} convection10 x" rc.x solve10 1e-13
  let rc4 := gmIn conv ones10 0 (kcfg 10 1e-10) idM 4
  checkGMRESStats s!"{pre} convection10 restart 4" conv ones10 rc4 .converged 56 14
  checkVecNear s!"{pre} convection10 restart 4 x" rc4.x solve10 1e-9
  -- the nonsymmetric 50×50
  let b50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let thr50 : Float := 1e-10 * 106.88779163215975
  let a50 : Float^[50] → Float^[50] → Float^[50] := fun x _ => matVec gmresA50 x
  let jac : Float^[50] → Float^[50] → Float^[50] := cgJacobi gmresA50
  let zero50 : Float^[50] := 0
  let case50 (name : String) (M : Float^[50] → Float^[50] → Float^[50]) (restart its cycles : ℕ)
      (e0 e17 e49 sx : Float) :
      IO (SciLeanReborn.LinearAlgebra.Result Float (Float^[50])) := do
    let r := gmIn a50 b50 zero50 (kcfg 50 1e-10) M restart
    checkGMRESStats s!"{pre} gmresA50 {name}" a50 b50 r .converged its cycles
    expect s!"{pre} gmresA50 {name} residual within 2 × threshold" (r.residualNorm ≤ 2 * thr50)
      s!"{r.residualNorm}"
    checkGMRES50Entries s!"{pre} gmresA50 {name} (numpy model)" r.x e0 e17 e49 sx 1e-13
    checkGMRES50Entries s!"{pre} gmresA50 {name} (numpy.linalg.solve)" r.x
      (-0.724555056500606) (-0.12852724946393468) 0.4270427061970483 3.4601476251666705 1e-9
    pure r
  let rPlain0 ← case50 "plain restart 0" idM 0 27 1
    (-0.7245550565082258) (-0.12852724947680189) 0.42704270619539675 3.460147624818412
  checkGMRES50Entries s!"{pre} gmresA50 plain restart 0 (scipy gmres)" rPlain0.x
    (-0.7245550565082257) (-0.12852724947680186) 0.4270427061953965 3.460147624818412 1e-13
  let rJac0 ← case50 "Jacobi restart 0" jac 0 12 1
    (-0.724555056476986) (-0.12852724947986047) 0.4270427062388893 3.460147624956648
  let rPlain5 ← case50 "plain restart 5" idM 5 32 7
    (-0.7245550565480905) (-0.128527249466681) 0.42704270622014123 3.460147624869162
  checkGMRES50Entries s!"{pre} gmresA50 plain restart 5 (scipy gmres)" rPlain5.x
    (-0.7245550565480905) (-0.128527249466681) 0.42704270622014123 3.460147624869162 1e-13
  let rJac5 ← case50 "Jacobi restart 5" jac 5 13 3
    (-0.7245550564711146) (-0.12852724944819593) 0.4270427062117612 3.460147625354094
  let _ := rJac0
  -- in-place operator and preconditioner (written entry by entry into their buffers)
  let rIn := gmIn (matVecInPlace gmresA50) b50 zero50 (kcfg 50 1e-10) (cgJacobiInPlace gmresA50) 5
  expect s!"{pre} gmresA50 in-place operator and preconditioner = pure" (cgSame rJac5 rIn)
  let rIn0 := gmIn (matVecInPlace gmresA50) b50 zero50 (kcfg 50 1e-10) idM 0
  expect s!"{pre} gmresA50 in-place operator, restart 0 = pure" (cgSame rPlain0 rIn0)
  -- the budget
  let bud (name : String) (M : Float^[50] → Float^[50] → Float^[50]) (restart maxIter : ℕ)
      (status : SciLeanReborn.LinearAlgebra.Status) (its cycles : ℕ) (res : Float)
      (e0 e17 e49 sx : Float) : IO Unit := do
    let r := gmIn a50 b50 zero50 { rtol := 1e-10, maxIter := maxIter } M restart
    checkGMRESStats s!"{pre} gmresA50 {name}" a50 b50 r status its cycles
    expectNear s!"{pre} gmresA50 {name} residualNorm (numpy model)" r.residualNorm res 1e-12
    checkGMRES50Entries s!"{pre} gmresA50 {name} (numpy model)" r.x e0 e17 e49 sx 1e-13
  bud "restart 0 maxIter 5" idM 0 5 .maxIter 5 1 2.637931146979133
    (-0.7195278406865462) (-0.12723493159998928) 0.42091434163287267 3.4685928395526595
  bud "restart 5 maxIter 12" idM 5 12 .maxIter 12 3 0.015207558943073431
    (-0.724457565230458) (-0.12852600860994023) 0.4271166657663136 3.4602816645739147
  bud "restart 5 maxIter 10" idM 5 10 .maxIter 10 2 0.05983299152191201
    (-0.7241363618648092) (-0.12841573194298903) 0.4269296053215089 3.4595139937729456
  bud "Jacobi restart 0 maxIter 12" jac 0 12 .converged 12 1 1.0083752656146557e-08
    (-0.724555056476986) (-0.12852724947986047) 0.4270427062388893 3.460147624956648
  bud "Jacobi restart 0 maxIter 11" jac 0 11 .maxIter 11 1 9.337321271309242e-08
    (-0.7245550570698159) (-0.12852724953636285) 0.42704270620257784 3.4601476234373316
  -- `x₀` exact, `b = 0`, `n = 0`
  let ones20 : Float^[20] := Tensor.ofFn fun _ : Fin 20 => 1
  let lap : Float^[20] → Float^[20] → Float^[20] := fun x _ => Examples.laplacian1D 20 x
  let zero20 : Float^[20] := 0
  let xex : Float^[20] := Tensor.ofFn fun i : Fin 20 =>
    ((i.val + 1 : ℕ).toFloat * (20 - i.val : ℕ).toFloat) / 2
  let re := gmIn lap ones20 xex (kcfg 20 1e-10) idM 20
  checkGMRESStats s!"{pre} exact x0" lap ones20 re .converged 0 1
  expect s!"{pre} exact x0 returns x0" (vecDiff re.x xex == 0)
  expect s!"{pre} exact x0 residualNorm" (re.residualNorm == 0) s!"{re.residualNorm}"
  let reNeg := gmIn lap ones20 xex (kcfg 20 (-1) (-1)) idM 20
  checkGMRESStats s!"{pre} exact x0, negative threshold" lap ones20 reNeg .converged 0 1
  expect s!"{pre} exact x0, negative threshold returns x0" (vecDiff reNeg.x xex == 0)
  let rz := gmIn lap zero20 zero20 (kcfg 20 1e-10) idM 20
  checkGMRESStats s!"{pre} b = 0" lap zero20 rz .converged 0 1
  expect s!"{pre} b = 0 x = 0" (vecNorm rz.x == 0)
  let rz1 := gmIn lap zero20 ones20 (kcfg 20 1e-10 1e-8) idM 20
  checkGMRESStats s!"{pre} b = 0, x0 = 1, atol 1e-8" lap zero20 rz1 .converged 10 1
  expect s!"{pre} b = 0, x0 = 1, atol 1e-8 residualNorm" (rz1.residualNorm ≤ 1e-8)
    s!"{rz1.residualNorm}"
  let e : Float^[0] := Tensor.ofFn fun i : Fin 0 => i.elim0
  let r0 := gmIn (fun x _ => x) e e (kcfg 0) idM 20
  expect s!"{pre} n = 0" (r0.status == .converged && r0.iterations == 0 && r0.matvecs == 2)
    s!"{repr r0.status}, {r0.iterations}, {r0.matvecs}"
  -- exact lucky breakdowns and the stagnation of GMRES(2)
  let shift : Float^[3] → Float^[3] → Float^[3] := fun x _ => ⊞[x[(2 : Fin 3)], x[(0 : Fin 3)], x[(1 : Fin 3)]]
  let nil : Float^[3] → Float^[3] → Float^[3] := fun x _ => ⊞[0.0, x[(0 : Fin 3)], x[(1 : Fin 3)]]
  let e0 : Float^[3] := ⊞[1.0, 0.0, 0.0]
  let rs := gmIn shift e0 0 (kcfg 3) idM 20
  checkGMRESStats s!"{pre} cyclic shift" shift e0 rs .converged 3 1
  checkVecNear s!"{pre} cyclic shift x" rs.x [0.0, 0.0, 1.0] 0
  expect s!"{pre} cyclic shift residualNorm" (rs.residualNorm == 0) s!"{rs.residualNorm}"
  let rs3 := gmIn shift e0 0 (kcfg 3) idM 3
  checkGMRESStats s!"{pre} cyclic shift restart 3" shift e0 rs3 .converged 3 1
  checkVecNear s!"{pre} cyclic shift restart 3 x" rs3.x [0.0, 0.0, 1.0] 0
  let rn := gmIn nil e0 0 (kcfg 3) idM 20
  checkGMRESStats s!"{pre} nilpotent shift" nil e0 rn .breakdown 3 1
  checkVecNear s!"{pre} nilpotent shift x" rn.x [0.0, 0.0, 0.0] 0
  expect s!"{pre} nilpotent shift residualNorm" (rn.residualNorm == 1) s!"{rn.residualNorm}"
  let rs2 := gmIn shift e0 0 (kcfg 3) idM 2
  checkGMRESStats s!"{pre} cyclic shift restart 2 (stagnates)" shift e0 rs2 .maxIter 30 15
  checkVecNear s!"{pre} cyclic shift restart 2 x" rs2.x [0.0, 0.0, 0.0] 0
  expect s!"{pre} cyclic shift restart 2 residualNorm" (rs2.residualNorm == 1) s!"{rs2.residualNorm}"

/-- The base `gmres` (pure operators) is `gmresInPlace` with buffer-ignoring operators: bit for bit
the same results on the convection stencil, `gmresA50` with Jacobi and `restart = 5`, a `maxIter`
run and the nilpotent breakdown; throws on failure. -/
def checkGMRESPure (pre : String)
    (gmIn : {n : ℕ} → (Float^[n] → Float^[n] → Float^[n]) → Float^[n] → Float^[n] →
      SciLeanReborn.LinearAlgebra.KrylovConfig Float → (Float^[n] → Float^[n] → Float^[n]) →
      (restart : ℕ) →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[n]))
    (gmPure : {n : ℕ} → (Float^[n] → Float^[n]) → Float^[n] → Float^[n] →
      SciLeanReborn.LinearAlgebra.KrylovConfig Float → (Float^[n] → Float^[n]) → (restart : ℕ) →
      SciLeanReborn.LinearAlgebra.Result Float (Float^[n])) : IO Unit := do
  let ones10 : Float^[10] := Tensor.ofFn fun _ : Fin 10 => 1
  expect s!"{pre} convection10"
    (cgSame (gmPure convection10 ones10 0 (kcfg 10 1e-10) (fun r => r) 20)
      (gmIn (fun x _ => convection10 x) ones10 0 (kcfg 10 1e-10) (fun r _ => r) 20))
  let b50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let a50 : Float^[50] → Float^[50] := matVec gmresA50
  let j50 : Float^[50] → Float^[50] := fun r => cgJacobi gmresA50 r 0
  let rj := gmPure a50 b50 0 (kcfg 50 1e-10) j50 5
  expect s!"{pre} gmresA50 Jacobi restart 5"
    (cgSame rj (gmIn (fun x _ => a50 x) b50 0 (kcfg 50 1e-10) (fun r _ => j50 r) 5))
  expect s!"{pre} gmresA50 Jacobi restart 5: 13 iterations, 3 cycles"
    (rj.status == .converged && rj.iterations == 13 && rj.matvecs == 17)
    s!"{repr rj.status}, {rj.iterations}, {rj.matvecs}"
  expect s!"{pre} gmresA50 maxIter 10"
    (cgSame (gmPure a50 b50 0 { rtol := 1e-10, maxIter := 10 } (fun r => r) 5)
      (gmIn (fun x _ => a50 x) b50 0 { rtol := 1e-10, maxIter := 10 } (fun r _ => r) 5))
  let nil : Float^[3] → Float^[3] := fun x => ⊞[0.0, x[(0 : Fin 3)], x[(1 : Fin 3)]]
  let rb := gmPure nil ⊞[1.0, 0.0, 0.0] 0 (kcfg 3) (fun r => r) 20
  expect s!"{pre} nilpotent breakdown"
    (rb.status == .breakdown && rb.iterations == 3 && rb.matvecs == 5)
    s!"{repr rb.status}, {rb.iterations}, {rb.matvecs}"

end SciLeanRebornTests.LinearAlgebra

/-- LU tests at `Float`; throws on failure. -/
def SciLeanRebornTests.LinearAlgebra.run : IO Unit := do
  -- 3×3 system that needs pivoting
  let A : Float^[3, 3] := ⊞[[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]]
  let b : Float^[3] := ⊞[1.0, 2.0, 3.0]
  match LU.factor A with
  | none => throw <| IO.userError "test failed: LU 3×3 factor reported singular"
  | some f =>
    let x := LU.solve f b
    expectNear "LU 3×3 x[0] (numpy)" x[(0 : Fin 3)] 1.6666666666666667 1e-14
    expectNear "LU 3×3 x[1] (numpy)" x[(1 : Fin 3)] 0.6666666666666666 1e-14
    expectNear "LU 3×3 x[2] (numpy)" x[(2 : Fin 3)] (-0.3333333333333333) 1e-14
    expect "LU 3×3 residual" (residual A x b ≤ 1e-14) s!"{residual A x b}"
    expect "LU 3×3 P A = L U" (reconstructionError A f ≤ 1e-14) s!"{reconstructionError A f}"
    -- the first pivot is the largest entry of the first column: row 2
    expect "LU 3×3 perm[0]" (f.perm[(0 : Fin 3)] == 2)
  -- 2×2 permutation matrix
  let P : Float^[2, 2] := ⊞[[0.0, 1.0], [1.0, 0.0]]
  match LU.factor P with
  | none => throw <| IO.userError "test failed: LU permutation factor reported singular"
  | some f =>
    let c : Float^[2] := ⊞[3.0, 5.0]
    let y := LU.solve f c
    expectNear "LU permutation y[0] (numpy)" y[(0 : Fin 2)] 5 1e-14
    expectNear "LU permutation y[1] (numpy)" y[(1 : Fin 2)] 3 1e-14
    expect "LU permutation perm" (f.perm[(0 : Fin 2)] == 1 && f.perm[(1 : Fin 2)] == 0)
    expect "LU permutation P A = L U" (reconstructionError P f ≤ 1e-14)
  -- 1×1 system
  let one : Float^[1, 1] := ⊞[[4.0]]
  match LU.factor one with
  | none => throw <| IO.userError "test failed: LU 1×1 factor reported singular"
  | some f =>
    let z := LU.solve f ⊞[8.0]
    expectNear "LU 1×1" z[(0 : Fin 1)] 2 1e-15
  -- singular matrices
  let S : Float^[2, 2] := ⊞[[1.0, 2.0], [2.0, 4.0]]
  expect "LU singular 2×2" (LU.factor S).isNone
  let Z : Float^[2, 2] := ⊞[[0.0, 0.0], [0.0, 0.0]]
  expect "LU zero matrix" (LU.factor Z).isNone
  -- a diagonally dominant 50×50 system, residual only
  let n := 50
  let D : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0
    else (((ij.1.val * 7 + ij.2.val * 13) % 11 : ℕ).toFloat - 5.0) / 10.0
  let d : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  match LU.factor D with
  | none => throw <| IO.userError "test failed: LU 50×50 factor reported singular"
  | some f =>
    let w := LU.solve f d
    expect "LU 50×50 residual" (residual D w d ≤ 1e-12) s!"{residual D w d}"
    expect "LU 50×50 P A = L U" (reconstructionError D f ≤ 1e-12) s!"{reconstructionError D f}"
  let _ := n
  checkCholeskyWith "Cholesky" (fun A => Cholesky.factor A) (fun c b => Cholesky.solve c b)
  runTridiagonal
  checkGivensWith "Impl" (fun a b => givens a b)
  checkLstsqWith "Impl" (fun A b => QR.lstsq A b)
  checkQRWith "QR" (fun A => QR.factor A) (fun f => QR.r f)
  checkQWith "QR" (fun A => QR.factor A) (fun f b => QR.applyQT f b) (fun f b => QR.applyQ f b)
    (fun f => QR.q f) (fun f => QR.r f)
  checkHessenbergWith "Impl" (fun A => hessenberg A)
  checkEigenvaluesWith "Impl" (fun s => Schur.eigenvalues s)
  checkSchurKernels
  checkSVDKernels
  checkSVDWith "Impl" (fun A cfg => SciLeanReborn.Impl.LinearAlgebra.svd A cfg)
  checkTruncateWith "Impl" (fun A cfg => SciLeanReborn.Impl.LinearAlgebra.svd A cfg)
    (fun s k => SciLeanReborn.Impl.LinearAlgebra.SVD.truncate s k)
  checkMinNormWith "Impl" (fun A b rcond cfg =>
    SciLeanReborn.Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg)
  checkSchurWith "Impl" (fun A cfg => SciLeanReborn.Impl.LinearAlgebra.schur A cfg)
    (fun s => Schur.eigenvalues s)
  checkArnoldiWith "Impl" (fun A b k => SciLeanReborn.Impl.LinearAlgebra.arnoldi A b k)
  checkLanczosWith "Impl" (fun A b k => SciLeanReborn.Impl.LinearAlgebra.lanczos A b k)
    (fun A b k => SciLeanReborn.Impl.LinearAlgebra.lanczosCoeffs A b k)
    (fun A b k => SciLeanReborn.Impl.LinearAlgebra.arnoldi A b k)
  checkRitzWith "Impl" (fun A b k => SciLeanReborn.Impl.LinearAlgebra.lanczos A b k)
    (fun A b k => SciLeanReborn.Impl.LinearAlgebra.arnoldi A b k)
    (fun a => SciLeanReborn.Impl.LinearAlgebra.Arnoldi.ritzBlock a)
    (fun c => SciLeanReborn.Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c)
    (fun a cfg => SciLeanReborn.Impl.LinearAlgebra.Arnoldi.ritzValues a cfg)
    (fun l cfg => SciLeanReborn.Impl.LinearAlgebra.LanczosCoeffs.ritzValues l.toLanczosCoeffs cfg)
    (fun c cfg => SciLeanReborn.Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
  checkCGWith "Impl" (fun A b x0 cfg M =>
    SciLeanReborn.Impl.LinearAlgebra.cgInPlace (K := Float) A b x0 cfg M)
  checkGMRESCycle
  checkGMRESWith "Impl" (fun A b x0 cfg M restart =>
    SciLeanReborn.Impl.LinearAlgebra.gmresInPlace (K := Float) A b x0 cfg M restart)
  -- the default `tol = 0` at `Float` (GAP(N18)): only exact zeros deflate. The real 3×3 matrix
  -- (1 step with `tol = eps`) converges only when its converged subdiagonal entry underflows to an
  -- exact `0`, after 11 steps; `Q` stays orthogonal and `Q T Qᵀ = A` holds (see the module
  -- docstring for larger matrices)
  let R3 : Float^[3, 3] := ⊞[[4.0, 1.0, 2.0], [1.0, 3.0, 0.0], [2.0, -1.0, 1.0]]
  let s0 := SciLeanReborn.Impl.LinearAlgebra.schur R3
  expect "schur real 3×3 tol = 0 status" (s0.status == .converged) s!"{repr s0.status}"
  expect "schur real 3×3 tol = 0 iterations" (s0.iterations == 11) s!"{s0.iterations}"
  expect "schur real 3×3 tol = 0 max |Qᵀ Q - I|" (hessOrthError s0.q ≤ 1e-13) s!"{hessOrthError s0.q}"
  expect "schur real 3×3 tol = 0 max |Q T Qᵀ - A|" (hessReconError s0.q s0.t R3 ≤ 1e-13)
    s!"{hessReconError s0.q s0.t R3}"

/-- Tests of the base entry points that delegate to `Impl`; throws on failure. The values are the
NumPy references of `run` and `runTridiagonal`. -/
def SciLeanRebornTests.LinearAlgebra.runBase : IO Unit := do
  let A : Float^[3, 3] := ⊞[[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]]
  let b : Float^[3] := ⊞[1.0, 2.0, 3.0]
  match SciLeanReborn.LinearAlgebra.LU.factor A with
  | none => throw <| IO.userError "test failed: base LU 3×3 factor reported singular"
  | some f =>
    let x := SciLeanReborn.LinearAlgebra.LU.solve f b
    expectNear "base LU 3×3 x[0] (numpy)" x[(0 : Fin 3)] 1.6666666666666667 1e-14
    expectNear "base LU 3×3 x[1] (numpy)" x[(1 : Fin 3)] 0.6666666666666666 1e-14
    expectNear "base LU 3×3 x[2] (numpy)" x[(2 : Fin 3)] (-0.3333333333333333) 1e-14
    expect "base LU 3×3 residual" (residual A x b ≤ 1e-14) s!"{residual A x b}"
    expect "base LU 3×3 rowPerm[0]" (SciLeanReborn.LinearAlgebra.LU.rowPerm f 0 == 2)
    -- unpacked factors against `L` and `U` of `scipy.linalg.lu(A)` (SciPy 1.16.2); the entries are
    -- dyadic rationals, exact in `Float`, so the tolerance is `1e-15`
    let L := SciLeanReborn.LinearAlgebra.LU.lower f
    let U := SciLeanReborn.LinearAlgebra.LU.upper f
    let Lref : List (List Float) := [[1, 0, 0], [0, 1, 0], [0.5, 0.25, 1]]
    let Uref : List (List Float) := [[2, 1, 3], [0, 2, 1], [0, 0, -0.75]]
    for i in List.finRange 3 do
      for j in List.finRange 3 do
        expectNear s!"base LU 3×3 L[{i},{j}] (scipy)" L[(i, j)] (Lref[i.val]!)[j.val]! 1e-15
        expectNear s!"base LU 3×3 U[{i},{j}] (scipy)" U[(i, j)] (Uref[i.val]!)[j.val]! 1e-15
    expect "base LU 3×3 unit diagonal, zeros above L and below U" (unpackedShape L U)
    -- `max |L U - P A|` of `L U` against the permuted `A`: tolerance `1e-14` (a few ulps of the
    -- entries, which are at most 3)
    expect "base LU 3×3 max |L U - P A|" (unpackedError A f L U ≤ 1e-14)
      s!"{unpackedError A f L U}"
    -- `numpy.linalg.det` gives -2.9999999999999996; relative tolerance 1e-12
    expectRel "base LU 3×3 det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f) (-3) 1e-12
  let P : Float^[2, 2] := ⊞[[0.0, 1.0], [1.0, 0.0]]
  match SciLeanReborn.LinearAlgebra.LU.factor P with
  | none => throw <| IO.userError "test failed: base LU permutation factor reported singular"
  | some f =>
    let y := SciLeanReborn.LinearAlgebra.LU.solve f ⊞[3.0, 5.0]
    expectNear "base LU permutation y[0] (numpy)" y[(0 : Fin 2)] 5 1e-14
    expectNear "base LU permutation y[1] (numpy)" y[(1 : Fin 2)] 3 1e-14
    -- one transposition: `numpy.linalg.det` gives -1
    expectRel "base LU permutation det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f) (-1) 1e-12
  expect "base LU singular 2×2"
    (SciLeanReborn.LinearAlgebra.LU.factor (⊞[[1.0, 2.0], [2.0, 4.0]] : Float^[2, 2])).isNone
  -- 1×1: `numpy.linalg.det` gives 4
  match SciLeanReborn.LinearAlgebra.LU.factor (⊞[[4.0]] : Float^[1, 1]) with
  | none => throw <| IO.userError "test failed: base LU 1×1 factor reported singular"
  | some f => expectRel "base LU 1×1 det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f) 4 1e-12
  -- `U x = c` for the upper triangle `[[2, 1], [0, 4]]` (the lower entry is not read): `x = [1, 2]`
  let U : Float^[2, 2] := ⊞[[2.0, 1.0], [99.0, 4.0]]
  let z := SciLeanReborn.LinearAlgebra.solveUpperTriangular U ⊞[4.0, 8.0]
  expectNear "base solveUpperTriangular z[0]" z[(0 : Fin 2)] 1 1e-15
  expectNear "base solveUpperTriangular z[1]" z[(1 : Fin 2)] 2 1e-15
  -- tridiagonal and cyclic, numpy references of `runTridiagonal`
  let (l, d, u, b) := triBands 5
  match SciLeanReborn.LinearAlgebra.solveTridiagonal l d u b with
  | none => throw <| IO.userError "test failed: base tridiagonal n=5 reported a zero pivot"
  | some x => checkRef "base tridiagonal n=5" x [0.5231492866483206, 0.7283980977288549,
      0.9008893312775273, 1.6569250086200726, 1.3313850017240143]
  let (l, d, u, b) := triBands 3
  match SciLeanReborn.LinearAlgebra.solveCyclicTridiagonal l d u b with
  | none => throw <| IO.userError "test failed: base cyclic m=3 failed"
  | some x => checkRef "base cyclic m=3" x [0.6984654088050315, 0.7137610062893083,
      0.7232201257861635]
  let ones : Float^[3] := ⊞[1.0, 1.0, 1.0]
  expect "base tridiagonal zero pivot"
    (SciLeanReborn.LinearAlgebra.solveTridiagonal (⊞[0.0, 1.0, 1.0] : Float^[3]) ones
      ⊞[1.0, 1.0, 0.0] ⊞[1.0, 2.0, 3.0]).isNone
  -- the 50×50 diagonally dominant matrix of `run`
  let D : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0
    else (((ij.1.val * 7 + ij.2.val * 13) % 11 : ℕ).toFloat - 5.0) / 10.0
  match SciLeanReborn.LinearAlgebra.LU.factor D with
  | none => throw <| IO.userError "test failed: base LU 50×50 factor reported singular"
  | some f =>
    let L := SciLeanReborn.LinearAlgebra.LU.lower f
    let U := SciLeanReborn.LinearAlgebra.LU.upper f
    expect "base LU 50×50 unit diagonal, zeros above L and below U" (unpackedShape L U)
    -- `max |L U - P A|` over 50 terms of size at most 60 with `|L| ≤ 1`: tolerance `1e-12`
    expect "base LU 50×50 max |L U - P A|" (unpackedError D f L U ≤ 1e-12)
      s!"{unpackedError D f L U}"
    -- `numpy.linalg.det` gives 8.092699806830437e88; relative tolerance 1e-10
    expectRel "base LU 50×50 det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f)
      8.092699806830437e88 1e-10
  checkCholeskyWith "base Cholesky" (fun A => SciLeanReborn.LinearAlgebra.Cholesky.factor A)
    (fun c b => SciLeanReborn.LinearAlgebra.Cholesky.solve c b)
  checkGivensWith "base" (fun a b => SciLeanReborn.LinearAlgebra.givens a b)
  checkLstsqWith "base" (fun A b => SciLeanReborn.LinearAlgebra.lstsq A b)
  -- `Examples.lineFit` is the line fit above: the exact answer is `(0.9, 0.9)`
  match Examples.lineFit with
  | none => throw <| IO.userError "test failed: Examples.lineFit returned none"
  | some x => checkVecNear "Examples.lineFit x" x [0.9, 0.9] 1e-14
  checkQRWith "base QR" (fun A => SciLeanReborn.LinearAlgebra.QR.factor A)
    (fun f => SciLeanReborn.LinearAlgebra.QR.r f)
  checkQWith "base QR" (fun A => SciLeanReborn.LinearAlgebra.QR.factor A)
    (fun f b => SciLeanReborn.LinearAlgebra.QR.applyQT f b)
    (fun f b => SciLeanReborn.LinearAlgebra.QR.applyQ f b)
    (fun f => SciLeanReborn.LinearAlgebra.QR.q f) (fun f => SciLeanReborn.LinearAlgebra.QR.r f)
  checkHessenbergWith "base" (fun A => SciLeanReborn.LinearAlgebra.hessenberg A)
  checkEigenvaluesWith "base" (fun s => SciLeanReborn.LinearAlgebra.Schur.eigenvalues s)
  checkSVDWith "base" (fun A cfg => SciLeanReborn.LinearAlgebra.svd A cfg)
  checkTruncateWith "base" (fun A cfg => SciLeanReborn.LinearAlgebra.svd A cfg)
    (fun s k => SciLeanReborn.LinearAlgebra.SVD.truncate s k)
  checkMinNormWith "base" (fun A b rcond cfg =>
    SciLeanReborn.LinearAlgebra.lstsqMinNorm A b rcond cfg)
  -- `Examples.lineFitMinNorm` (the default config, `tol = 0`): `converged` after 2 sweeps, `x` is
  -- the line of `Examples.lineFit` and NumPy (`0.9000000000000001` twice), `‖b - A x‖ = 0.83666…`
  expect "Examples.lineFitMinNorm status"
    (Examples.lineFitMinNorm.status == .converged && Examples.lineFitMinNorm.iterations == 2)
    s!"{repr Examples.lineFitMinNorm.status}, {Examples.lineFitMinNorm.iterations}"
  expect "Examples.lineFitMinNorm matvecs" (Examples.lineFitMinNorm.matvecs == 1)
  checkVecNear "Examples.lineFitMinNorm x" Examples.lineFitMinNorm.x
    [0.9000000000000001, 0.9000000000000001] 1e-14
  match Examples.lineFit with
  | none => throw <| IO.userError "test failed: Examples.lineFit returned none"
  | some xq =>
    let d := vecDiff Examples.lineFitMinNorm.x xq
    expect "Examples.lineFitMinNorm agrees with Examples.lineFit" (d ≤ 1e-14) s!"{d}"
  expectNear "Examples.lineFitMinNorm ‖b - A x‖ (numpy)" Examples.lineFitMinNorm.residualNorm
    0.8366600265340753 1e-14
  -- `Examples.svd` (the default config): `converged` in 1 (rotation-free) sweep, exactly
  -- `σ = (3, 2)`, `U = [[1, 0], [0, 1], [0, 0]]` and `V = 1`
  expect "Examples.svd converged" (Examples.svd.status == .converged)
  expect "Examples.svd 1 sweep" (Examples.svd.iterations == 1) s!"{Examples.svd.iterations}"
  expect "Examples.svd σ" (svdSigmas Examples.svd == [3.0, 2.0]) s!"{svdSigmas Examples.svd}"
  expect "Examples.svd U" ((List.finRange 3).all fun r => (List.finRange 2).all fun k =>
    Examples.svd.u[(r, k)] == if r.val = k.val then 1 else 0)
  expect "Examples.svd V" ((List.finRange 2).all fun r => (List.finRange 2).all fun k =>
    Examples.svd.v[(r, k)] == if r = k then 1 else 0)
  checkSchurWith "base" (fun A cfg => SciLeanReborn.LinearAlgebra.schur A cfg)
    (fun s => SciLeanReborn.LinearAlgebra.Schur.eigenvalues s)
  checkArnoldiWith "base" (fun A b k => SciLeanReborn.LinearAlgebra.arnoldi A b k)
  checkLanczosWith "base" (fun A b k => SciLeanReborn.LinearAlgebra.lanczos A b k)
    (fun A b k => SciLeanReborn.LinearAlgebra.lanczosCoeffs A b k)
    (fun A b k => SciLeanReborn.LinearAlgebra.arnoldi A b k)
  checkRitzWith "base" (fun A b k => SciLeanReborn.LinearAlgebra.lanczos A b k)
    (fun A b k => SciLeanReborn.LinearAlgebra.arnoldi A b k)
    (fun a => SciLeanReborn.LinearAlgebra.Arnoldi.ritzBlock a)
    (fun c => SciLeanReborn.LinearAlgebra.LanczosCoeffs.ritzBlock c)
    (fun a cfg => SciLeanReborn.LinearAlgebra.Arnoldi.ritzValues a cfg)
    (fun l cfg => SciLeanReborn.LinearAlgebra.Lanczos.ritzValues l cfg)
    (fun c cfg => SciLeanReborn.LinearAlgebra.LanczosCoeffs.ritzValues c cfg)
  checkCGWith "base cgInPlace" (fun A b x0 cfg M =>
    SciLeanReborn.LinearAlgebra.cgInPlace (K := Float) A b x0 cfg M)
  checkGMRESWith "base gmresInPlace" (fun A b x0 cfg M restart =>
    SciLeanReborn.LinearAlgebra.gmresInPlace (K := Float) A b x0 cfg M restart)
  checkGMRESPure "base gmres"
    (fun A b x0 cfg M restart =>
      SciLeanReborn.LinearAlgebra.gmresInPlace (K := Float) A b x0 cfg M restart)
    (fun A b x0 cfg M restart => SciLeanReborn.LinearAlgebra.gmres (K := Float) A b x0 cfg M restart)
  -- `Examples.gmresConvection` (computable): tridiag(-1.5, 2, -0.5) of size 10, `b = 1`,
  -- `rtol = 1e-10`, default restart 20: `converged` after 10 iterations in 1 cycle
  -- (`matvecs = 12`), `x` against `numpy.linalg.solve` and SciPy at `1e-12` (the model: `4.4e-15`)
  let gmC := Examples.gmresConvection
  expect "Examples.gmresConvection status"
    (gmC.status == .converged && gmC.iterations == 10 && gmC.matvecs == 12)
    s!"{repr gmC.status}, {gmC.iterations}, {gmC.matvecs}"
  checkVecNear "Examples.gmresConvection x (numpy.linalg.solve)" gmC.x
    [0.9998758086550078, 1.9995032346200312, 2.9983855125151013, 3.99503234620031,
      4.9849728472559365, 5.954794350422816, 6.864258859923455, 7.592652388425369,
      7.77783297393111, 6.333374730448333] 1e-12
  expect "Examples.gmresConvection residualNorm ≤ threshold"
    (gmC.residualNorm ≤ 1e-10 * 3.1622776601683795) s!"{gmC.residualNorm}"
  checkCGPure "base cg"
    (fun A b x0 cfg M => SciLeanReborn.LinearAlgebra.cgInPlace (K := Float) A b x0 cfg M)
    (fun A b x0 cfg M => SciLeanReborn.LinearAlgebra.cg (K := Float) A b x0 cfg M)
  -- `Examples.cgLaplacian` (computable): the 1D Laplacian of size 20 with `b = 1`, `x₀ = 0` and
  -- `rtol = 1e-10`: `converged` after 10 iterations, `matvecs = 12`, `x` the exact solution
  -- `xᵢ = (i + 1)(20 - i)/2` (SciPy gets these integers) at absolute `1e-12` (measured: equal)
  let cgL := Examples.cgLaplacian
  expect "Examples.cgLaplacian status"
    (cgL.status == .converged && cgL.iterations == 10 && cgL.matvecs == 12)
    s!"{repr cgL.status}, {cgL.iterations}, {cgL.matvecs}"
  let cgLx : Float^[20] := Tensor.ofFn fun i : Fin 20 =>
    ((i.val + 1 : ℕ).toFloat * (20 - i.val : ℕ).toFloat) / 2
  expect "Examples.cgLaplacian |x - exact| ≤ 1e-12" (vecDiff cgL.x cgLx ≤ 1e-12)
    s!"{vecDiff cgL.x cgLx}"
  expect "Examples.cgLaplacian residualNorm ≤ threshold"
    (cgL.residualNorm ≤ 1e-10 * 4.47213595499958) s!"{cgL.residualNorm}"
  -- `Examples.ritzValues`: Lanczos on the 1D Laplacian of size 20 with `b = ones`, `k = 5`, with
  -- the default config (`tol = 0`, `Examples.ritzValues` is computable). The `T₅` it is run on has
  -- `numpy.linalg.eigvalsh` eigenvalues `[0.0274804…, 0.4432547…, 1.4283209…, 2.6427305…,
  -- 3.6248801…]` (`reference/plan_values.py`). **Measured:** with `tol = 0` the Schur iteration of
  -- the 5×5 block runs to its limit (status `maxIter`, 150 iterations = `30 n`; the status is not
  -- returned by `ritzValues`, GAP(N18), Phase 4 findings), but the values are right to `4e-15`
  -- (largest of `5.2e-17, 1.1e-16, 1.1e-15, 4.0e-15, 4.0e-15`); with `tol = 2.22e-16` it is
  -- `converged` after 7 iterations and the error is `2.2e-15`. The test tolerance is `1e-12`,
  -- about 250 times the measurement. The values are ascending, inside the spectrum of the
  -- Laplacian (`2 - 2 cos(j π / 21)`: `0.0223383…` to `3.9776616…`) and the extremes have already
  -- moved to the interior (`0.0275 > 0.0223`, `3.6249 < 3.9777`).
  let refL : List Float := [0.027480401441745014, 0.44325470325235417, 1.4283209155431449,
    2.6427305013715174, 3.624880145057905]
  checkRitzReal "Examples.ritzValues" Examples.ritzValues 5 refL 1e-12
  expect "Examples.ritzValues inside the spectrum of the Laplacian"
    (0.02233834754974316 < Examples.ritzValues[(0 : Fin 5)] &&
      Examples.ritzValues[(4 : Fin 5)] < 3.9776616524502573)
  let lapT := SciLeanReborn.LinearAlgebra.lanczosCoeffs (Examples.laplacian1D 20)
    (Tensor.ofFn fun _ : Fin 20 => 1) 5
  let lapBlock := SciLeanReborn.Impl.LinearAlgebra.LanczosCoeffs.ritzBlock lapT
  let sch0 := SciLeanReborn.Impl.LinearAlgebra.schur lapBlock
  expect "Examples.ritzValues block: schur default tol runs to maxIter"
    (sch0.status == .maxIter && sch0.iterations == 150) s!"{repr sch0.status}, {sch0.iterations}"
  let schEps := SciLeanReborn.Impl.LinearAlgebra.schur lapBlock { tol := 2.220446049250313e-16 }
  expect "Examples.ritzValues block: schur tol = eps converges"
    (schEps.status == .converged && schEps.iterations == 7)
    s!"{repr schEps.status}, {schEps.iterations}"
  checkRitzReal "Examples.ritzValues tol = eps"
    (SciLeanReborn.LinearAlgebra.LanczosCoeffs.ritzValues lapT { tol := 2.220446049250313e-16 }) 5
    refL 1e-12
  -- `Examples.schur` (the default config) and `Examples.schurEigenvalues`: `converged` with 0 steps,
  -- `T = A` exactly, eigenvalues `(0, 1)`, `(0, -1)` (positive imaginary part first) and `(2, 0)`
  expect "Examples.schur converged" (Examples.schur.status == .converged)
  expect "Examples.schur 0 iterations" (Examples.schur.iterations == 0)
  let EA : Float^[3, 3] := ⊞[[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 2.0]]
  expect "Examples.schur T = A" ((List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    Examples.schur.t[(i, j)] == EA[(i, j)])
  checkVecNear "Examples.schurEigenvalues re" Examples.schurEigenvalues.1 [0.0, 0.0, 2.0] 0
  checkVecNear "Examples.schurEigenvalues im" Examples.schurEigenvalues.2 [1.0, -1.0, 0.0] 0
  -- `Examples.qr` is the 4×3 matrix above (`geqrf` output of `scipy.linalg.qr(A, mode='raw')`)
  checkQRResult "Examples.qr" Examples.qr (SciLeanReborn.LinearAlgebra.QR.r Examples.qr)
    [[-2.0, -3.0, -2.4999999999999996],
      [0.3333333333333333, -2.23606797749979, -1.5652475842498528],
      [0.3333333333333333, 0.4472135954999579, 1.5165750888103098],
      [0.3333333333333333, 0.8944271909999159, -0.7933589174573134]]
    [1.5, 1.0, 1.227431845914922]
    [[-2.0, -3.0, -2.4999999999999996], [0.0, -2.23606797749979, -1.5652475842498528],
      [0.0, 0.0, 1.5165750888103098]] 1e-14
  -- `Examples.luSolve` is the pivoting 3×3 system above (numpy), `Examples.tridiagonal` has the
  -- solution `[1, 1, 1, 1]` (exact: `[[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]] x = [1,0,0,1]`)
  match Examples.luSolve with
  | none => throw <| IO.userError "test failed: Examples.luSolve reported singular"
  | some x => checkRef "Examples.luSolve" x [1.6666666666666667, 0.6666666666666666,
      -0.3333333333333333]
  match Examples.tridiagonal with
  | none => throw <| IO.userError "test failed: Examples.tridiagonal reported a zero pivot"
  | some x => checkRef "Examples.tridiagonal" x [1.0, 1.0, 1.0, 1.0]
  -- `Examples.cholesky` is the 3×3 matrix above
  match Examples.cholesky with
  | none => throw <| IO.userError "test failed: Examples.cholesky reported not positive definite"
  | some c => checkCholesky3 "Examples.cholesky" c
  -- lower triangular solves against `scipy.linalg.solve_triangular(L, b, lower=True)`; the entries
  -- above the diagonal are garbage (99) and, for `unitDiagonal`, so is the diagonal
  let L3 : Float^[3, 3] := ⊞[[2.0, 99.0, 99.0], [1.0, 3.0, 99.0], [-1.0, 2.0, 4.0]]
  let b3 : Float^[3] := ⊞[2.0, 7.0, 3.0]
  let x3 := SciLeanReborn.LinearAlgebra.solveLowerTriangular L3 b3
  checkRef "base solveLowerTriangular 3×3" x3 [1.0, 2.0, 0.0]
  let L3u : Float^[3, 3] := ⊞[[99.0, 99.0, 99.0], [1.0, 99.0, 99.0], [-1.0, 2.0, 99.0]]
  checkRef "base solveLowerTriangular unit 3×3"
    (SciLeanReborn.LinearAlgebra.solveLowerTriangular L3u b3 true) [2.0, 5.0, -5.0]
  let L4 : Float^[4, 4] := ⊞[[4.0, 99.0, 99.0, 99.0], [1.0, -2.0, 99.0, 99.0],
    [0.5, 3.0, 5.0, 99.0], [2.0, -1.0, 1.0, 0.5]]
  let b4 : Float^[4] := ⊞[8.0, 1.0, 4.0, 3.0]
  checkRef "base solveLowerTriangular 4×4" (SciLeanReborn.LinearAlgebra.solveLowerTriangular L4 b4)
    [2.0, 0.5, 0.3, -1.5999999999999996]
  let L4u : Float^[4, 4] := ⊞[[99.0, 99.0, 99.0, 99.0], [1.0, 99.0, 99.0, 99.0],
    [0.5, 3.0, 99.0, 99.0], [2.0, -1.0, 1.0, 99.0]]
  checkRef "base solveLowerTriangular unit 4×4"
    (SciLeanReborn.LinearAlgebra.solveLowerTriangular L4u b4 true) [8.0, -7.0, 21.0, -41.0]
  -- 50×50: strict lower part of `D`, diagonal 60 (`Lc`; `Lg` has garbage above the diagonal)
  let strictLower : Fin 50 × Fin 50 → Float := fun ij =>
    (((ij.1.val * 7 + ij.2.val * 13) % 11 : ℕ).toFloat - 5.0) / 10.0
  let Lc : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0 else if ij.2 < ij.1 then strictLower ij else 0.0
  let Lg : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0 else if ij.2 < ij.1 then strictLower ij else 99.0
  let d50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let x50 := SciLeanReborn.LinearAlgebra.solveLowerTriangular Lg d50
  -- residual of a well-conditioned system with entries of size at most 60: tolerance `1e-12`
  expect "base solveLowerTriangular 50×50 residual" (residual Lc x50 d50 ≤ 1e-12)
    s!"{residual Lc x50 d50}"
  let sum50 := (List.finRange 50).foldl (fun s i => s + x50[i]) (0 : Float)
  expectRel "base solveLowerTriangular 50×50 sum (scipy)" sum50 3.7481788339354525 1e-10
  -- unit diagonal: the matrix is the strict lower part of `D` with ones on the diagonal; the
  -- solution grows (sum about 282), so the residual is compared with `1e-9`
  let Lcu : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 1.0 else if ij.2 < ij.1 then strictLower ij else 0.0
  let Lgu : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 99.0 else if ij.2 < ij.1 then strictLower ij else 99.0
  let x50u := SciLeanReborn.LinearAlgebra.solveLowerTriangular Lgu d50 true
  expect "base solveLowerTriangular unit 50×50 residual" (residual Lcu x50u d50 ≤ 1e-9)
    s!"{residual Lcu x50u d50}"
  let sum50u := (List.finRange 50).foldl (fun s i => s + x50u[i]) (0 : Float)
  expectRel "base solveLowerTriangular unit 50×50 sum (scipy)" sum50u 281.64748293106396 1e-8
