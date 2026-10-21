import SciLeanReborn
import SciLeanRebornTests.Check

/-!
# Krylov methods on a general state type `X` (generalization plan, Phase 2)

`LinearAlgebra.cg`, `cgInPlace`, `arnoldi`, `lanczos` and `lanczosCoeffs` take any `X` with
`[AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]` and the scalar `K` of the inner product named at
the call (`cg (K := Float) …`; Lanczos is real, `K = R`), and CG a `KrylovConfig` with an explicit
`maxIter`. `SciLeanRebornTests/LinearAlgebra.lean` has the CG tests
at `Float^[n]` (iteration counts, SciPy, breakdowns); this module has the call shapes at the other
state types and the run-time tests.

* The call shapes (`example`s) at `Float^[n]`, `Float^[I] × Float^[J]`, `Float^[I, J]`,
  `Complex64^[I]` over `K := Complex64` and over `K := Float`, and `ℝ^[I]`.
* `Float^[I] × Float^[J]`, a block-diagonal SPD operator (`tridiag(-1, 2, -1)` on `Float^[5]` and
  `tridiag(-0.5, 3, -0.5)` on `Float^[7]`), against the same operator on the concatenated
  `Float^[12]`: the same status and iterations (the data are not borderline: one iteration less leaves
  the residual above `1000` times the threshold for the product and `5` times for the Sylvester
  operator) and `x` within `1e-12`.
* `Float^[I, J]`, the SPD Sylvester operator `X ↦ A X + X A` for `A = tridiag(-1, 2.5, -1)` of size
  `6`, against the flattened `Float^[36]`.
* `Complex64^[I]`, `K := Complex64`: a Hermitian positive definite tridiagonal operator of size `8`
  with non-real off-diagonals (diagonal `3`, superdiagonal `uᵢ = (-1 + 0.1 i) + (0.5 - 0.05 i) j`,
  subdiagonal `conj uᵢ`). It converges, the recomputed residual `‖b - H x‖` is within the threshold
  (a factor `2` for the recomputation) and `x` matches `numpy.linalg.solve` (`reference/plan_values.py`,
  `CG_C_X`) at `1e-10`. The same operator with `K := Float` is the real-symmetric form on `ℝ^{2n}`
  (the real part of the Hermitian product): it converges to the same `x`.
* The in-place and pure forms agree bit for bit, and a `noncomputable` call at `ℝ^[I]` elaborates.
* `arnoldi`, `lanczos`, `lanczosCoeffs` and the Ritz values: the call shapes at the same state types
  (`K` named or fixed by the expected type; `lanczos` real only; every entry point at `ℝ^[I]`), and
  at run time (`k = 6`; the residuals are computed on the state type through `inner`, `axpy` and
  `innerNorm`):
  * the product `Float^[5] × Float^[7]` (a nonsymmetric block-diagonal operator for Arnoldi, a
    symmetric one for Lanczos) and the nested `Float^[6, 6]` (the Sylvester-type operators
    `X ↦ A X + X A`, `A` tridiagonal nonsymmetric and symmetric) against the same operators on the
    flattened `Float^[12]` and `Float^[36]`: the same `steps`, `h` (`α`, `β`) and vectors to
    `1e-12`, the same Ritz values to `1e-10`, orthonormality and relation residuals `≤ 1e-12`,
    `lanczosCoeffs` bit for bit the coefficients of `lanczos`;
  * `arnoldi (K := Complex64)` on the Hermitian operator (`k = 5`) and on a non-Hermitian complex
    tridiagonal one (`k = 6`): orthonormality for the Hermitian product and the relation
    `A vⱼ = Σ hᵢⱼ vᵢ` to `1e-12` (both fail if `Inner` were not conjugate-linear in the first
    argument), a real positive subdiagonal (`im = 0`), `h` against the NumPy model of complex
    modified Gram–Schmidt Arnoldi (`reference/plan_values.py`, `arnoldi_model`) to `1e-12`, the exact
    breakdown on a complex cyclic shift and `b = 0`;
  * `lanczos (R := Float)` on the Hermitian `Complex64^[8]` operator (the real form): the Ritz
    values are the eigenvalues, each once (the real Krylov space has dimension `8`).
* `gmres`, `gmresInPlace`: the nonsymmetric block-diagonal product and the nonsymmetric Sylvester
  operator against the flattened systems, without restart and with `restart = 5` (same status,
  iterations and `matvecs`, `x` to `1e-12`); `K := Complex64` on a non-Hermitian operator (`x`
  against `numpy.linalg.solve` to `1e-10`, with restart, with a diagonal right preconditioner,
  `K := Float` on the real form); the rotated storage of one cycle (upper triangular, `|g[k]|` =
  the recomputed residual of the iterate to `1e-12`, conjugation-sensitive); an exact lucky
  breakdown on a complex cyclic shift.
* `givensK`, the complex Givens rotation of the generalized GMRES: equal to `givens` bit for bit at
  `Float` (`±0`, tiny and huge inputs), unitary and zeroing at `Complex64`, without overflow at
  `1e300`.
* The CG theorems (`cg_minimizes`, `cg_finite_termination`, `cg_error_le`) are stated at a generic
  `AdjointSpace` `X` with `norm₂`: `example`s derive the former `ℝ^[I]` statements from them and
  apply them at `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`, and `#guard_msgs` checks their axioms (only
  `propext`, `Classical.choice`, `Quot.sound`).
* The Arnoldi, Lanczos and Ritz theorems of `KrylovSpec.lean` are stated at the same generic `X`
  (orthonormality entry by entry for `inner ℝ`, the symmetry `⟪A u, v⟫ = ⟪u, A v⟫`,
  `LinearMap.charpoly A` on a finite dimensional `X`): `example`s derive every former `ℝ^[I]`
  statement (`Orthonormal` through `orthonormal_iff_ite`, `A.IsSymmetric`, the characteristic
  polynomial of `finvecEquiv.conj A` through the `GAP(N26)` instance and
  `LinearEquiv.charpoly_conj`) and apply them at `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`, and
  `#guard_msgs` checks the axioms of all eleven.
* `gmres_minimizes` is stated at the same generic `X` with `norm₂`: an `example` derives the former
  `ℝ^[I]` statement with `‖·‖` (`norm₂_eq_norm`), others apply it at `ℝ^[I] × ℝ^[J]` and
  `ℝ^[I, J]`, and `#guard_msgs` checks its axioms.
-/

namespace SciLeanRebornTests.LinearAlgebraGeneral

open NumLean SciLeanReborn SciLeanReborn.LinearAlgebra

/-! ### The single `RCOps Float Float` path

The direct `instRCOpsFloat` is `ROps.toRCOps` of the `RealModelOps` model, at instance
transparency. -/

example : (inferInstance : RCOps Float Float) =
    @ROps.toRCOps Float (RealModelOps.toROps (Rs := Buffer Float)) := by
  with_reducible_and_instances rfl

/-! ### Call shapes

The calls of `SciLeanRebornTests/LinearAlgebra.lean` and `Examples.lean` at `Float^[n]`, then the
same entry points at a product (a block-diagonal operator), at a matrix-valued `Float^[I, J]`, at
`Complex64^[I]` over `K := Complex64` and `K := Float`, and at `ℝ^[I]`. -/

section Calls

/-! `Float^[n]`: `checkCGWith`, `checkCGPure`, `Examples.cgLaplacian`. -/

example (lap : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg (K := Float) lap ones20 0 { KrylovConfig.ofDim 20 with rtol := 1e-10 }
example (lap jac : Float^[20] → Float^[20] → Float^[20]) (ones20 x0 : Float^[20]) :
    Result Float (Float^[20]) :=
  cgInPlace (K := Float) lap ones20 x0 { rtol := 1e-10, maxIter := 9 } jac
example (a1 : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg (K := Float) a1 ones20 0 { rtol := 1e-10, maxIter := 3 } (fun r => r)

/- Without `K` the call is stuck (`typeclass instance problem is stuck: Inner ?K (Float^[20])`),
and `{}` is not a `KrylovConfig` (`maxIter` has no default):

example (lap : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg lap ones20 0 { rtol := 1e-10, maxIter := 200 }
example (lap : Float^[20] → Float^[20]) (ones20 : Float^[20]) : Result Float (Float^[20]) :=
  cg (K := Float) lap ones20 0 {}
-/

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! `Float^[I] × Float^[J]`, a block-diagonal operator. -/

example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  cg (K := Float) (fun x => (A1 x.1, A2 x.2)) b 0 (.ofDim (nI + nJ))

/-! `Float^[I, J]`, a matrix-valued unknown (e.g. a Sylvester operator `X ↦ A X + X B`). -/

example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Result Float (Float^[I, J]) :=
  cg (K := Float) S b 0 (.ofDim (nI * nJ))

/-! `Complex64^[I]` over `K := Complex64`, the residual norms and tolerances in `Float`. -/

example (H : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Result Float (Complex64^[I]) :=
  cg (K := Complex64) H b 0 (.ofDim nI)
example (H : Complex64^[I] → Complex64^[I] → Complex64^[I]) (b x0 : Complex64^[I]) :
    Result Float (Complex64^[I]) :=
  cgInPlace (K := Complex64) H b x0 { rtol := 1e-10, maxIter := 100 }
/-- The real scalar on complex vectors also elaborates (`Inner Float (Complex64^[I])` is the real
part of the Hermitian product): CG for the real-symmetric form. -/
example (H : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Result Float (Complex64^[I]) :=
  cg (K := Float) H b 0 (.ofDim (2 * nI))

/-! `ℝ^[I]`. -/

noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  cg (K := ℝ) A b 0 (.ofDim nI)
noncomputable example (A : ℝ^[I] → ℝ^[I] → ℝ^[I]) (b x0 : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  cgInPlace (K := ℝ) A b x0 { rtol := 1e-10, maxIter := 5 * nI }

/-! #### GMRES

`Float^[n]`: `checkGMRESWith`, `checkGMRESPure`, `Examples.gmresConvection`; then the other state
types. `K` is named, the configuration is a `KrylovConfig`. -/

example (a50 M : Float^[50] → Float^[50]) (b50 : Float^[50]) : Result Float (Float^[50]) :=
  gmres (K := Float) a50 b50 0 { rtol := 1e-10, maxIter := 10 } M 5
example (a50 M : Float^[50] → Float^[50] → Float^[50]) (b50 x0 : Float^[50]) (maxIter : ℕ) :
    Result Float (Float^[50]) :=
  gmresInPlace (K := Float) a50 b50 x0 { rtol := 1e-10, maxIter := maxIter } M 0
example (conv : Float^[10] → Float^[10]) : Result Float (Float^[10]) :=
  gmres (K := Float) conv (Tensor.ofFn fun _ : Fin 10 => 1) 0
    { KrylovConfig.ofDim 10 with rtol := 1e-10 }
example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Result Float (Float^[I] × Float^[J]) :=
  gmres (K := Float) (fun x => (A1 x.1, A2 x.2)) b 0 (.ofDim (nI + nJ)) (fun r => r) 10
example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Result Float (Float^[I, J]) :=
  gmres (K := Float) S b 0 (.ofDim (nI * nJ))
example (A M : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Result Float (Complex64^[I]) :=
  gmres (K := Complex64) A b 0 (.ofDim nI) M 20
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  gmres (K := ℝ) A b 0 (.ofDim nI)
noncomputable example (A M : ℝ^[I] → ℝ^[I] → ℝ^[I]) (b x0 : ℝ^[I]) : Result ℝ (ℝ^[I]) :=
  gmresInPlace (K := ℝ) A b x0 { rtol := 1e-10, maxIter := 5 * nI } M 0

/-! #### Arnoldi, Lanczos and the Ritz values

`Float^[n]`: `checkArnoldiWith`, `checkLanczosWith`, `checkRitzWith`, `Examples.ritzValues`. `K`
(Arnoldi) and `R` (Lanczos) are fixed by the expected type or named. -/

example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) : Arnoldi Float (Float^[6]) 4 := arnoldi A6 b 4
example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) : Float^[6] :=
  (arnoldi (K := Float) A6 b 4).vec 2
example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) : Float^[4] × Float^[4] :=
  (arnoldi (K := Float) A6 b 4).ritzValues
example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) :
    Float^[(arnoldi (K := Float) A6 b 4).ritzSize, (arnoldi (K := Float) A6 b 4).ritzSize] :=
  (arnoldi (K := Float) A6 b 4).ritzBlock
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : Lanczos Float (Float^[8]) 5 := lanczos A8 b 5
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : Float^[8] :=
  (lanczos (R := Float) A8 b 5).vec 0
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : LanczosCoeffs Float 5 := lanczosCoeffs A8 b 5
example (lap : Float^[20] → Float^[20]) : Float^[5] :=
  (lanczos lap (Tensor.ofFn fun _ : Fin 20 => 1) 5).ritzValues
example (A8 : Float^[8] → Float^[8]) (b : Float^[8]) : Float^[5] :=
  (lanczosCoeffs A8 b 5).ritzValues { maxIter := 150 }

/- Without `K` (and without an expected type) the call is stuck, as for `cg`:

example (A6 : Float^[6] → Float^[6]) (b : Float^[6]) : Float^[6] := (arnoldi A6 b 4).vec 2
-/

example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Arnoldi Float (Float^[I] × Float^[J]) 3 :=
  arnoldi (fun x => (A1 x.1, A2 x.2)) b 3
example (A1 : Float^[I] → Float^[I]) (A2 : Float^[J] → Float^[J]) (b : Float^[I] × Float^[J]) :
    Float^[3] :=
  (lanczos (fun x => (A1 x.1, A2 x.2)) b 3).ritzValues
example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Arnoldi Float (Float^[I, J]) 3 :=
  arnoldi S b 3
example (S : Float^[I, J] → Float^[I, J]) (b : Float^[I, J]) : Lanczos Float (Float^[I, J]) 3 :=
  lanczos S b 3
example (A : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) :
    Arnoldi Complex64 (Complex64^[I]) 4 :=
  arnoldi A b 4
example (A : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Complex64^[5, 4] :=
  (arnoldi (K := Complex64) A b 4).h
example (A : Complex64^[I] → Complex64^[I]) (b : Complex64^[I]) : Complex64^[I] :=
  (arnoldi (K := Complex64) A b 4).vec 1
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : Arnoldi ℝ (ℝ^[I]) 3 := arnoldi A b 3
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : ℝ^[3] := (lanczos A b 3).ritzValues
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : ℝ^[I] := (arnoldi (K := ℝ) A b 3).vec 1
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : ℝ^[I] := (lanczos (R := ℝ) A b 3).vec 2
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : LanczosCoeffs ℝ 3 := lanczosCoeffs A b 3
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : ℝ^[3] × ℝ^[3] :=
  (arnoldi (K := ℝ) A b 3).ritzValues { tol := 0 }
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) :
    ℝ^[(arnoldi (K := ℝ) A b 3).ritzSize, (arnoldi (K := ℝ) A b 3).ritzSize] :=
  (arnoldi (K := ℝ) A b 3).ritzBlock
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : ℕ := (arnoldi (K := ℝ) A b 3).ritzSize
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) : ℝ^[3] :=
  (lanczosCoeffs (R := ℝ) A b 3).ritzValues
noncomputable example (A : ℝ^[I] → ℝ^[I]) (b : ℝ^[I]) :
    ℝ^[(lanczosCoeffs (R := ℝ) A b 3).ritzSize, (lanczosCoeffs (R := ℝ) A b 3).ritzSize] :=
  (lanczosCoeffs (R := ℝ) A b 3).ritzBlock

end Calls

/-! ### The CG theorems at a generic `X`

`cg_minimizes`, `cg_finite_termination` and `cg_error_le` are stated at a state type with
`[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X]` and norms `norm₂ ℝ`. The former `ℝ^[I]` statements follow from them
(`A.IsSymmetric` is the symmetry hypothesis, `norm₂ ℝ x = ‖x‖` by `norm₂_eq_norm`, and
`Module.finrank ℝ (ℝ^[I]) = nI` by `finrank_tensor_real`), and they apply at a product
`ℝ^[I] × ℝ^[J]` (the max norm as topology, NumLean's product `Inner`, `AdjointSpace` and `Axpy`)
and at a nested `ℝ^[I, J]`. -/

section CGSpec

open SciLeanReborn.Spec.LinearAlgebra (finrank_tensor_real)

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The former `ℝ^[I]` statement of `cg_minimizes`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 xstar : ℝ^[I]) (hstar : A xstar = b)
    (cfg : KrylovConfig ℝ) (r : Result ℝ (ℝ^[I])) (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations,
        energyNorm A (r.x - xstar) ≤ energyNorm A (x0 + y - xstar) :=
  cg_minimizes A hA hpos b x0 xstar hstar cfg r hr

/-- The former `ℝ^[I]` statement of `cg_finite_termination` (`nI ≤ maxIter`, at most `nI`
iterations). -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 : ℝ^[I]) (cfg : KrylovConfig ℝ)
    (hrtol : cfg.rtol = 0) (hatol : cfg.atol = 0) (hmax : nI ≤ cfg.maxIter)
    (r : Result ℝ (ℝ^[I])) (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.status = .converged ∧ r.iterations ≤ nI ∧ A r.x = b := by
  have h := cg_finite_termination A hA hpos b x0 cfg hrtol hatol
    (by rw [finrank_tensor_real]; exact hmax) r hr
  rwa [finrank_tensor_real] at h

/-- The former `ℝ^[I]` statement of `cg_error_le`, with the Mathlib norm of `ℝ^[I]`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2)
    (b x0 xstar : ℝ^[I]) (hstar : A xstar = b) (cfg : KrylovConfig ℝ) (r : Result ℝ (ℝ^[I]))
    (hr : cg (K := ℝ) A b x0 cfg = r) :
    energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        energyNorm A (x0 - xstar) :=
  cg_error_le A hA μ L hμ (fun x => by rw [norm₂_eq_norm]; exact hlow x)
    (fun x => by rw [norm₂_eq_norm]; exact hup x) b x0 xstar hstar cfg r hr

/-- `cg_minimizes` at the product `ℝ^[I] × ℝ^[J]`. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J]))
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x))
    (b x0 xstar : ℝ^[I] × ℝ^[J]) (hstar : A xstar = b) (cfg : KrylovConfig ℝ)
    (r : Result ℝ (ℝ^[I] × ℝ^[J])) (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations,
        energyNorm A (r.x - xstar) ≤ energyNorm A (x0 + y - xstar) :=
  cg_minimizes A hA hpos b x0 xstar hstar cfg r hr

/-- `cg_finite_termination` at the product: at most `nI + nJ` iterations. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J]))
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x))
    (b x0 : ℝ^[I] × ℝ^[J]) (cfg : KrylovConfig ℝ) (hrtol : cfg.rtol = 0) (hatol : cfg.atol = 0)
    (hmax : nI + nJ ≤ cfg.maxIter) (r : Result ℝ (ℝ^[I] × ℝ^[J]))
    (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.status = .converged ∧ r.iterations ≤ nI + nJ ∧ A r.x = b := by
  have hd : Module.finrank ℝ (ℝ^[I] × ℝ^[J]) = nI + nJ := by
    rw [Module.finrank_prod, finrank_tensor_real, finrank_tensor_real]
  have h := cg_finite_termination A hA hpos b x0 cfg hrtol hatol (hd ▸ hmax) r hr
  rwa [hd] at h

/-- `cg_error_le` at the product, with the L2 norm `norm₂ ℝ` of the product (not its max norm). -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J]))
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * norm₂ ℝ x ^ 2 ≤ inner ℝ x (A x))
    (hup : ∀ x, inner ℝ x (A x) ≤ L * norm₂ ℝ x ^ 2) (b x0 xstar : ℝ^[I] × ℝ^[J])
    (hstar : A xstar = b) (cfg : KrylovConfig ℝ) (r : Result ℝ (ℝ^[I] × ℝ^[J]))
    (hr : cg (K := ℝ) A b x0 cfg = r) :
    energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        energyNorm A (x0 - xstar) :=
  cg_error_le A hA μ L hμ hlow hup b x0 xstar hstar cfg r hr

/-- `cg_minimizes` at the nested `ℝ^[I, J]`. -/
example (A : ℝ^[I, J] →ₗ[ℝ] ℝ^[I, J]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 xstar : ℝ^[I, J]) (hstar : A xstar = b)
    (cfg : KrylovConfig ℝ) (r : Result ℝ (ℝ^[I, J])) (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations,
        energyNorm A (r.x - xstar) ≤ energyNorm A (x0 + y - xstar) :=
  cg_minimizes A hA hpos b x0 xstar hstar cfg r hr

/-- `cg_finite_termination` at the nested `ℝ^[I, J]`: at most `nI * nJ` iterations. -/
example (A : ℝ^[I, J] →ₗ[ℝ] ℝ^[I, J]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 : ℝ^[I, J]) (cfg : KrylovConfig ℝ)
    (hrtol : cfg.rtol = 0) (hatol : cfg.atol = 0) (hmax : nI * nJ ≤ cfg.maxIter)
    (r : Result ℝ (ℝ^[I, J])) (hr : cg (K := ℝ) A b x0 cfg = r) :
    r.status = .converged ∧ r.iterations ≤ nI * nJ ∧ A r.x = b := by
  have h := cg_finite_termination A hA hpos b x0 cfg hrtol hatol
    (by rw [finrank_tensor_real]; exact hmax) r hr
  rwa [finrank_tensor_real] at h

/-- `cg_error_le` at the nested `ℝ^[I, J]`, with its Mathlib norm. -/
example (A : ℝ^[I, J] →ₗ[ℝ] ℝ^[I, J]) (hA : A.IsSymmetric) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2)
    (b x0 xstar : ℝ^[I, J]) (hstar : A xstar = b) (cfg : KrylovConfig ℝ) (r : Result ℝ (ℝ^[I, J]))
    (hr : cg (K := ℝ) A b x0 cfg = r) :
    energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        energyNorm A (x0 - xstar) :=
  cg_error_le A hA μ L hμ (fun x => by rw [norm₂_eq_norm]; exact hlow x)
    (fun x => by rw [norm₂_eq_norm]; exact hup x) b x0 xstar hstar cfg r hr

end CGSpec

/-! The three CG theorems depend only on the standard axioms (no `sorryAx`). -/

/--
info: 'SciLeanReborn.LinearAlgebra.cg_minimizes' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.cg_minimizes

/--
info: 'SciLeanReborn.LinearAlgebra.cg_finite_termination' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.cg_finite_termination

/--
info: 'SciLeanReborn.LinearAlgebra.cg_error_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.cg_error_le

/-! ### The GMRES statement on `X`

`gmres_minimizes` is stated on the same generic `AdjointSpace` `X`, with `norm₂ ℝ`. The `example`s
derive the former `ℝ^[I]` statement with the Mathlib norm (`norm₂_eq_norm`) and apply the theorem
at `ℝ^[I] × ℝ^[J]` (the L2 norm of the product, not its max norm) and `ℝ^[I, J]`. -/

section GMRESSpec

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The former `ℝ^[I]` statement of `gmres_minimizes`, with the Mathlib norm of `ℝ^[I]`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b x0 : ℝ^[I]) (cfg : KrylovConfig ℝ) (restart : ℕ)
    (r : Result ℝ (ℝ^[I])) (hr : gmres (K := ℝ) A b x0 cfg (fun v => v) restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations, ‖b - A r.x‖ ≤ ‖b - A (x0 + y)‖ := by
  obtain ⟨h1, h2⟩ := gmres_minimizes A b x0 cfg restart r hr hrestart
  refine ⟨h1, fun y hy => ?_⟩
  have h := h2 y hy
  rwa [norm₂_eq_norm, norm₂_eq_norm] at h

/-- `gmres_minimizes` at the product `ℝ^[I] × ℝ^[J]`, in the L2 norm `norm₂ ℝ` of the product. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J])) (b x0 : ℝ^[I] × ℝ^[J])
    (cfg : KrylovConfig ℝ) (restart : ℕ) (r : Result ℝ (ℝ^[I] × ℝ^[J]))
    (hr : gmres (K := ℝ) A b x0 cfg (fun v => v) restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations,
        norm₂ ℝ (b - A r.x) ≤ norm₂ ℝ (b - A (x0 + y)) :=
  gmres_minimizes A b x0 cfg restart r hr hrestart

/-- `gmres_minimizes` at the nested `ℝ^[I, J]`, with its Mathlib norm. -/
example (A : ℝ^[I, J] →ₗ[ℝ] ℝ^[I, J]) (b x0 : ℝ^[I, J]) (cfg : KrylovConfig ℝ) (restart : ℕ)
    (r : Result ℝ (ℝ^[I, J])) (hr : gmres (K := ℝ) A b x0 cfg (fun v => v) restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations, ‖b - A r.x‖ ≤ ‖b - A (x0 + y)‖ := by
  obtain ⟨h1, h2⟩ := gmres_minimizes A b x0 cfg restart r hr hrestart
  refine ⟨h1, fun y hy => ?_⟩
  have h := h2 y hy
  rwa [norm₂_eq_norm, norm₂_eq_norm] at h

end GMRESSpec

/-! `gmres_minimizes` depends only on the standard axioms (no `sorryAx`). -/

/--
info: 'SciLeanReborn.LinearAlgebra.gmres_minimizes' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.gmres_minimizes

/-! ### The Arnoldi, Lanczos and Ritz statements on `X`

The `KrylovSpec` theorems are stated on a generic `AdjointSpace` `X`, with entry-by-entry
orthonormality for the inner product of `X`, the symmetry `⟪A u, v⟫ = ⟪u, A v⟫` and
`LinearMap.charpoly A` on a finite dimensional `X`. The `example`s derive the former `ℝ^[I]`
statements (`Orthonormal` through `orthonormal_iff_ite`, `A.IsSymmetric`, and the characteristic
polynomial in the coordinates of `Tensor.finvecEquiv` through the `GAP(N26)` instance and
`LinearEquiv.charpoly_conj`) and apply the theorems at `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`. -/

section KrylovSpec

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The former `ℝ^[I]` statement of `arnoldi_orthonormal`, with Mathlib's `Orthonormal`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ (ℝ^[I]) k) (ha : arnoldi A b k = a) :
    a.steps ≤ k ∧
      Orthonormal ℝ (fun j : {j : Fin (k + 1) // (j : ℕ) ≤ a.steps} => a.vec j) ∧
      ∀ j : Fin (k + 1), a.steps < (j : ℕ) → a.vec j = 0 := by
  obtain ⟨h1, h2, h3⟩ := arnoldi_orthonormal A b hb k a ha
  refine ⟨h1, orthonormal_iff_ite.mpr fun i j => ?_, h3⟩
  refine (h2 i j i.2 j.2).trans ?_
  congr 1
  exact propext ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

/-- The former `ℝ^[I]` statement of `arnoldi_span`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ) (a : Arnoldi ℝ (ℝ^[I]) k)
    (ha : arnoldi A b k = a) (j : Fin (k + 1)) (hj : (j : ℕ) ≤ a.steps) :
    Submodule.span ℝ (a.vec '' Set.Iic j) = krylov A b ((j : ℕ) + 1) :=
  arnoldi_span A b k a ha j hj

/-- The former `ℝ^[I]` statement of `arnoldi_relation`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ) (a : Arnoldi ℝ (ℝ^[I]) k)
    (ha : arnoldi A b k = a) :
    (∀ j : Fin k, A (a.vec j.castSucc) =
        ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • a.vec i) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → Tensor.matrixEquiv (K := ℝ) a.h i j = 0) ∧
      ∀ j : Fin k, (j : ℕ) < a.steps → 0 < Tensor.matrixEquiv (K := ℝ) a.h j.succ j :=
  arnoldi_relation A b k a ha

/-- The former `ℝ^[I]` statement of `arnoldi_breakdown`, with the characteristic polynomial of `A`
in the coordinates of `Tensor.finvecEquiv`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ (ℝ^[I]) k) (ha : arnoldi A b k = a) (hs : a.steps < k) :
    Tensor.matrixEquiv (K := ℝ) a.h (Fin.succ ⟨a.steps, hs⟩) ⟨a.steps, hs⟩ = 0 ∧
      (∀ x ∈ krylov A b (a.steps + 1), A x ∈ krylov A b (a.steps + 1)) ∧
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣
        ((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly := by
  rw [LinearEquiv.charpoly_conj]
  exact arnoldi_breakdown A b hb k a ha hs

/-- The former `ℝ^[I]` statement of `lanczos_eq_arnoldi`, with `A.IsSymmetric`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric) (b : ℝ^[I]) (k : ℕ)
    (l : Lanczos ℝ (ℝ^[I]) k) (hl : lanczos A b k = l) (a : Arnoldi ℝ (ℝ^[I]) k)
    (ha : arnoldi A b k = a) :
    l.steps = a.steps ∧ l.basis = a.basis ∧
      (∀ j : Fin k, Tensor.finvecEquiv (K := ℝ) l.alpha j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc j) ∧
      (∀ j : Fin k, Tensor.finvecEquiv (K := ℝ) l.beta j =
        Tensor.matrixEquiv (K := ℝ) a.h j.succ j) ∧
      (∀ i j : Fin k, Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc i) ∧
      (∀ i j : Fin k, (i : ℕ) + 1 < j → Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j = 0) ∧
      lanczosCoeffs A b k = l.toLanczosCoeffs :=
  lanczos_eq_arnoldi A hA b k l hl a ha

/-- The former `ℝ^[I]` statement of `Arnoldi.ritzValues_spec`. -/
example {k : ℕ} (a : Arnoldi ℝ (ℝ^[I]) k) (cfg : Config ℝ) :
    (∀ i : Fin a.ritzSize,
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.1 i ∧
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.2 i) ∧
    ∀ i : Fin k, a.ritzSize ≤ i →
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 i = 0 ∧
        Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 i = 0 :=
  Arnoldi.ritzValues_spec a cfg

/-- The former `ℝ^[I]` statement of `Arnoldi.ritzValues_charpoly`. -/
example {k : ℕ} (a : Arnoldi ℝ (ℝ^[I]) k) (cfg : Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (schur a.ritzBlock cfg).status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) a.ritzBlock).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin a.ritzSize, (Polynomial.X - Polynomial.C
        (⟨Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩
          : ℂ)) :=
  Arnoldi.ritzValues_charpoly a cfg htol hc

/-- The former `ℝ^[I]` statement of `Arnoldi.ritzValues_exact_of_breakdown`, with the
characteristic polynomial of `A` in the coordinates of `Tensor.finvecEquiv`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ) (a : Arnoldi ℝ (ℝ^[I]) k)
    (ha : arnoldi A b k = a) (hs : a.steps < k) (cfg : Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (schur a.ritzBlock cfg).status = .converged) (i : Fin a.ritzSize) :
    (((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot
        ⟨Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩ := by
  rw [LinearEquiv.charpoly_conj]
  exact Arnoldi.ritzValues_exact_of_breakdown A b hb k a ha hs cfg htol hc i

/-- The former `ℝ^[I]` statement of `Lanczos.ritzValues_exact_of_breakdown`, with
`A.IsSymmetric` and the characteristic polynomial in the coordinates of `Tensor.finvecEquiv`. -/
example (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (l : Lanczos ℝ (ℝ^[I]) k) (hl : lanczos A b k = l) (hs : l.steps < k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur l.toLanczosCoeffs.ritzBlock cfg).status = .converged)
    (i : Fin l.toLanczosCoeffs.ritzSize) :
    ((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly.IsRoot
      (Tensor.finvecEquiv (K := ℝ) (l.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)) := by
  rw [LinearEquiv.charpoly_conj]
  exact Lanczos.ritzValues_exact_of_breakdown A hA b hb k l hl hs cfg htol hc i

/-- `arnoldi_orthonormal` at the product `ℝ^[I] × ℝ^[J]`: orthonormal for the sum of the inner
products of the blocks. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J])) (b : ℝ^[I] × ℝ^[J]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ (ℝ^[I] × ℝ^[J]) k) (ha : arnoldi A b k = a) (i j : Fin (k + 1))
    (hi : (i : ℕ) ≤ a.steps) (hj : (j : ℕ) ≤ a.steps) :
    inner ℝ (a.vec i).1 (a.vec j).1 + inner ℝ (a.vec i).2 (a.vec j).2 =
      if i = j then 1 else 0 :=
  (arnoldi_orthonormal A b hb k a ha).2.1 i j hi hj

/-- `arnoldi_span` and `arnoldi_relation` at the product. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J])) (b : ℝ^[I] × ℝ^[J]) (k : ℕ)
    (a : Arnoldi ℝ (ℝ^[I] × ℝ^[J]) k) (ha : arnoldi A b k = a) :
    (∀ j : Fin (k + 1), (j : ℕ) ≤ a.steps →
      Submodule.span ℝ (a.vec '' Set.Iic j) = krylov A b ((j : ℕ) + 1)) ∧
    ∀ j : Fin k, A (a.vec j.castSucc) =
      ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • a.vec i :=
  ⟨fun j hj => arnoldi_span A b k a ha j hj, (arnoldi_relation A b k a ha).1⟩

/-- `arnoldi_breakdown` at the product, with the characteristic polynomial of `A` on the finite
dimensional `ℝ^[I] × ℝ^[J]`. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J])) (b : ℝ^[I] × ℝ^[J]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ (ℝ^[I] × ℝ^[J]) k) (ha : arnoldi A b k = a) (hs : a.steps < k) :
    (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
        (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣ A.charpoly :=
  (arnoldi_breakdown A b hb k a ha hs).2.2

/-- `lanczos_eq_arnoldi` at the product, for an operator symmetric for the sum of the block inner
products. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J]))
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (b : ℝ^[I] × ℝ^[J]) (k : ℕ)
    (l : Lanczos ℝ (ℝ^[I] × ℝ^[J]) k) (hl : lanczos A b k = l)
    (a : Arnoldi ℝ (ℝ^[I] × ℝ^[J]) k) (ha : arnoldi A b k = a) :
    l.steps = a.steps ∧ l.basis = a.basis ∧ lanczosCoeffs A b k = l.toLanczosCoeffs :=
  have h := lanczos_eq_arnoldi A hA b k l hl a ha
  ⟨h.1, h.2.1, h.2.2.2.2.2.2⟩

/-- The two `ritzValues_exact_of_breakdown` at the product. -/
example (A : (ℝ^[I] × ℝ^[J]) →ₗ[ℝ] (ℝ^[I] × ℝ^[J]))
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (b : ℝ^[I] × ℝ^[J]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ (ℝ^[I] × ℝ^[J]) k) (ha : arnoldi A b k = a) (hs : a.steps < k)
    (l : Lanczos ℝ (ℝ^[I] × ℝ^[J]) k) (hl : lanczos A b k = l) (hs' : l.steps < k)
    (cfg : Config ℝ) (htol : cfg.tol ≤ 0) (hc : (schur a.ritzBlock cfg).status = .converged)
    (hc' : (schur l.toLanczosCoeffs.ritzBlock cfg).status = .converged) (i : Fin a.ritzSize)
    (i' : Fin l.toLanczosCoeffs.ritzSize) :
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot
        ⟨Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩ ∧
      A.charpoly.IsRoot
        (Tensor.finvecEquiv (K := ℝ) (l.ritzValues cfg) (Fin.castLE (min_le_right _ _) i')) :=
  ⟨Arnoldi.ritzValues_exact_of_breakdown A b hb k a ha hs cfg htol hc i,
    Lanczos.ritzValues_exact_of_breakdown A hA b hb k l hl hs' cfg htol hc' i'⟩

/-- `arnoldi_breakdown` and `lanczos_eq_arnoldi` at the nested `ℝ^[I, J]`, with `A.IsSymmetric`
(the inner product of `ℝ^[I, J]` is that of its `InnerProductSpace`). -/
example (A : ℝ^[I, J] →ₗ[ℝ] ℝ^[I, J]) (hA : A.IsSymmetric) (b : ℝ^[I, J]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ (ℝ^[I, J]) k) (ha : arnoldi A b k = a) (hs : a.steps < k)
    (l : Lanczos ℝ (ℝ^[I, J]) k) (hl : lanczos A b k = l) :
    (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
        (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣ A.charpoly ∧ l.basis = a.basis :=
  ⟨(arnoldi_breakdown A b hb k a ha hs).2.2, (lanczos_eq_arnoldi A hA b k l hl a ha).2.1⟩

end KrylovSpec

/-! The Arnoldi, Lanczos and Ritz theorems depend only on the standard axioms (no `sorryAx`). -/

/--
info: 'SciLeanReborn.LinearAlgebra.arnoldi_orthonormal' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.arnoldi_orthonormal

/--
info: 'SciLeanReborn.LinearAlgebra.arnoldi_span' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.arnoldi_span

/--
info: 'SciLeanReborn.LinearAlgebra.arnoldi_relation' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.arnoldi_relation

/--
info: 'SciLeanReborn.LinearAlgebra.arnoldi_breakdown' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.arnoldi_breakdown

/--
info: 'SciLeanReborn.LinearAlgebra.lanczos_eq_arnoldi' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.lanczos_eq_arnoldi

/--
info: 'SciLeanReborn.LinearAlgebra.Arnoldi.ritzValues_spec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.Arnoldi.ritzValues_spec

/--
info: 'SciLeanReborn.LinearAlgebra.Arnoldi.ritzValues_charpoly' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.Arnoldi.ritzValues_charpoly

/--
info: 'SciLeanReborn.LinearAlgebra.LanczosCoeffs.ritzValues_spec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.LanczosCoeffs.ritzValues_spec

/--
info: 'SciLeanReborn.LinearAlgebra.LanczosCoeffs.ritzValues_charpoly' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.LanczosCoeffs.ritzValues_charpoly

/--
info: 'SciLeanReborn.LinearAlgebra.Arnoldi.ritzValues_exact_of_breakdown' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.Arnoldi.ritzValues_exact_of_breakdown

/--
info: 'SciLeanReborn.LinearAlgebra.Lanczos.ritzValues_exact_of_breakdown' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.LinearAlgebra.Lanczos.ritzValues_exact_of_breakdown

/-! ### Run-time tests -/

/-- The tridiagonal operator `x ↦ d x_i + o x_{i-1} + o x_{i+1}` on `Float^[n]`. -/
def triOp {n : ℕ} (d o : Float) (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    d * x[i] + (if h : 0 < i.val then o * x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0)
      + (if h : i.val + 1 < n then o * x[(⟨i.val + 1, h⟩ : Fin n)] else 0)

/-- The nonsymmetric tridiagonal operator `x ↦ d x_i + lo x_{i-1} + up x_{i+1}` on `Float^[n]`. -/
def triOp3 {n : ℕ} (d lo up : Float) (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    d * x[i] + (if h : 0 < i.val then lo * x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0)
      + (if h : i.val + 1 < n then up * x[(⟨i.val + 1, h⟩ : Fin n)] else 0)

/-- The largest absolute entry of a vector. -/
def maxAbs {n : ℕ} (x : Float^[n]) : Float :=
  (List.finRange n).foldl (fun m i => if m < x[i].abs then x[i].abs else m) 0

/-- Whether two results of a solver are the same bit for bit in the status, `iterations` and
`matvecs`. -/
def sameStats {X : Type} (u v : Result Float X) : Bool :=
  u.status == v.status && u.iterations == v.iterations && u.matvecs == v.matvecs &&
    u.residualNorm == v.residualNorm

/-! #### `Float^[I] × Float^[J]` -/

/-- The block-diagonal operator on the product `Float^[5] × Float^[7]`. -/
def blockProd (x : Float^[5] × Float^[7]) : Float^[5] × Float^[7] :=
  (triOp 2 (-1) x.1, triOp 3 (-0.5) x.2)

/-- A block-diagonal operator `(f₁, f₂)` on the concatenation `Float^[12]`: the first five entries
are the first block. -/
def blockFlatOf (f1 : Float^[5] → Float^[5]) (f2 : Float^[7] → Float^[7]) (x : Float^[12]) :
    Float^[12] :=
  let x1 : Float^[5] := Tensor.ofFn fun i : Fin 5 => x[(⟨i.val, by omega⟩ : Fin 12)]
  let x2 : Float^[7] := Tensor.ofFn fun j : Fin 7 => x[(⟨5 + j.val, by omega⟩ : Fin 12)]
  let y1 := f1 x1
  let y2 := f2 x2
  Tensor.ofFn fun k : Fin 12 =>
    if h : k.val < 5 then y1[(⟨k.val, h⟩ : Fin 5)] else y2[(⟨k.val - 5, by omega⟩ : Fin 7)]

/-- The same operator as `blockProd` on the concatenation `Float^[12]`. -/
def blockFlat (x : Float^[12]) : Float^[12] :=
  blockFlatOf (triOp 2 (-1)) (triOp 3 (-0.5)) x

/-- The right-hand side `b₁ᵢ = i + 1` and `b₂ⱼ = 1 - 0.3 j`, as a pair and concatenated. -/
def bEntry (k : ℕ) : Float := if k < 5 then k.toFloat + 1 else 1 - 0.3 * (k - 5).toFloat

def checkProduct : IO Unit := do
  let b : Float^[5] × Float^[7] :=
    (Tensor.ofFn fun i : Fin 5 => bEntry i.val, Tensor.ofFn fun j : Fin 7 => bEntry (5 + j.val))
  let bf : Float^[12] := Tensor.ofFn fun k : Fin 12 => bEntry k.val
  let rp := cg (K := Float) blockProd b 0 { KrylovConfig.ofDim (5 + 7) with rtol := 1e-10 }
  let rf := cg (K := Float) blockFlat bf 0 { KrylovConfig.ofDim 12 with rtol := 1e-10 }
  IO.println s!"cg product: status {repr rp.status}, iterations {rp.iterations} \
    (flat {rf.iterations})"
  expect "cg product converged" (rp.status == .converged) s!"{repr rp.status}"
  expect "cg product = flat: status" (rp.status == rf.status)
  expect "cg product = flat: iterations" (rp.iterations == rf.iterations)
    s!"{rp.iterations} vs {rf.iterations}"
  expect "cg product matvecs = iterations + 2" (rp.matvecs == rp.iterations + 2) s!"{rp.matvecs}"
  let d1 := maxAbs (Tensor.ofFn fun i : Fin 5 => rp.x.1[i] - rf.x[(⟨i.val, by omega⟩ : Fin 12)])
  let d2 := maxAbs (Tensor.ofFn fun j : Fin 7 => rp.x.2[j] - rf.x[(⟨5 + j.val, by omega⟩ : Fin 12)])
  expect "cg product = flat: x within 1e-12" (d1 ≤ 1e-12 && d2 ≤ 1e-12) s!"{d1}, {d2}"
  let res := RNorm.rnorm (b - blockProd rp.x)
  expect "cg product residual within the threshold" (res ≤ 2 * 1e-10 * RNorm.rnorm b)
    s!"{res}"
  expectNear "cg product residualNorm" rp.residualNorm res 1e-15
  -- not borderline: one iteration less leaves the residual far above the threshold
  let rprev := cg (K := Float) blockProd b 0 { rtol := 1e-10, maxIter := rp.iterations - 1 }
  IO.println s!"cg product: residual after {rp.iterations - 1} iterations / threshold \
    {rprev.residualNorm / (1e-10 * RNorm.rnorm b)}"
  expect "cg product not borderline" (rprev.status == .maxIter &&
    rprev.residualNorm > 1e3 * 1e-10 * RNorm.rnorm b) s!"{rprev.residualNorm}"
  -- the in-place and the pure forms
  let rin := cgInPlace (K := Float) (fun x _ => blockProd x) b 0
    { KrylovConfig.ofDim (5 + 7) with rtol := 1e-10 }
  expect "cg product: in-place = pure" (sameStats rin rp && RNorm.rnorm (rin.x - rp.x) == 0)

/-! #### `Float^[I, J]` -/

/-- The entries of `A = tridiag(-1, 2.5, -1)` of size `6`. -/
def aEnt (i j : ℕ) : Float :=
  if i = j then 2.5 else if i + 1 = j || j + 1 = i then -1 else 0

/-- The Sylvester operator `X ↦ A X + X A` on `Float^[6, 6]` for the matrix with entries `a`. -/
def sylvesterWith (a : ℕ → ℕ → Float) (X : Float^[6, 6]) : Float^[6, 6] :=
  Tensor.ofFn fun ij : Fin 6 × Fin 6 =>
    (List.finRange 6).foldl
      (fun s m => s + a ij.1.val m.val * X[(m, ij.2)] + X[(ij.1, m)] * a m.val ij.2.val) 0

/-- The same operator on the flattened `Float^[36]`, `k = 6 i + j`. -/
def sylvesterFlatWith (a : ℕ → ℕ → Float) (v : Float^[36]) : Float^[36] :=
  Tensor.ofFn fun k : Fin 36 =>
    (List.finRange 6).foldl
      (fun s m =>
        s + a (k.val / 6) m.val * v[(⟨6 * m.val + k.val % 6, by omega⟩ : Fin 36)] +
          v[(⟨6 * (k.val / 6) + m.val, by omega⟩ : Fin 36)] * a m.val (k.val % 6)) 0

/-- The SPD Sylvester operator of `A = tridiag(-1, 2.5, -1)`. -/
def sylvester (X : Float^[6, 6]) : Float^[6, 6] := sylvesterWith aEnt X

/-- The same operator on the flattened `Float^[36]`. -/
def sylvesterFlat (v : Float^[36]) : Float^[36] := sylvesterFlatWith aEnt v

/-- The right-hand side `Bᵢⱼ = (i + 1) - 0.5 j + (i * j) % 3`. -/
def sylvB (k : ℕ) : Float := (k / 6 + 1).toFloat - 0.5 * (k % 6).toFloat + ((k / 6) * (k % 6) % 3).toFloat

def checkMatrix : IO Unit := do
  let B : Float^[6, 6] := Tensor.ofFn fun ij : Fin 6 × Fin 6 => sylvB (6 * ij.1.val + ij.2.val)
  let bf : Float^[36] := Tensor.ofFn fun k : Fin 36 => sylvB k.val
  let rm := cg (K := Float) sylvester B 0 { KrylovConfig.ofDim 36 with rtol := 1e-10 }
  let rf := cg (K := Float) sylvesterFlat bf 0 { KrylovConfig.ofDim 36 with rtol := 1e-10 }
  IO.println s!"cg Sylvester: status {repr rm.status}, iterations {rm.iterations} \
    (flat {rf.iterations})"
  expect "cg Sylvester converged" (rm.status == .converged) s!"{repr rm.status}"
  expect "cg Sylvester = flat: status" (rm.status == rf.status)
  expect "cg Sylvester = flat: iterations" (rm.iterations == rf.iterations)
    s!"{rm.iterations} vs {rf.iterations}"
  expect "cg Sylvester matvecs = iterations + 2" (rm.matvecs == rm.iterations + 2)
    s!"{rm.matvecs}"
  let d := maxAbs (Tensor.ofFn fun k : Fin 36 =>
    rm.x[((⟨k.val / 6, by omega⟩, ⟨k.val % 6, by omega⟩) : Fin 6 × Fin 6)] - rf.x[k])
  expect "cg Sylvester = flat: x within 1e-12" (d ≤ 1e-12) s!"{d}"
  let res := RNorm.rnorm (B - sylvester rm.x)
  expect "cg Sylvester residual within the threshold" (res ≤ 2 * 1e-10 * RNorm.rnorm B) s!"{res}"
  let rprev := cg (K := Float) sylvester B 0 { rtol := 1e-10, maxIter := rm.iterations - 1 }
  IO.println s!"cg Sylvester: residual after {rm.iterations - 1} iterations / threshold \
    {rprev.residualNorm / (1e-10 * RNorm.rnorm B)}"
  expect "cg Sylvester not borderline" (rprev.status == .maxIter &&
    rprev.residualNorm > 5 * 1e-10 * RNorm.rnorm B) s!"{rprev.residualNorm}"
  let rin := cgInPlace (K := Float) (fun X _ => sylvester X) B 0
    { KrylovConfig.ofDim 36 with rtol := 1e-10 }
  expect "cg Sylvester: in-place = pure" (sameStats rin rm && RNorm.rnorm (rin.x - rm.x) == 0)

/-! #### `Complex64^[I]` -/

/-- The superdiagonal entry `uᵢ = (-1 + 0.1 i) + (0.5 - 0.05 i) j` of the Hermitian operator. -/
def uEnt (i : ℕ) : Complex64 := ⟨-1.0 + 0.1 * i.toFloat, 0.5 - 0.05 * i.toFloat⟩

/-- The conjugate of a complex number. -/
def cconj (z : Complex64) : Complex64 := ⟨z.re, -z.im⟩

/-- The Hermitian positive definite tridiagonal operator on `Complex64^[8]`: `H x` at `i` is
`3 xᵢ + uᵢ xᵢ₊₁ + conj uᵢ₋₁ xᵢ₋₁`. -/
def hermitian (x : Complex64^[8]) : Complex64^[8] :=
  Tensor.ofFn fun i : Fin 8 =>
    (⟨3.0, 0⟩ : Complex64) * x[i] +
      (if h : i.val + 1 < 8 then uEnt i.val * x[(⟨i.val + 1, h⟩ : Fin 8)] else ⟨0, 0⟩) +
      (if h : 0 < i.val then cconj (uEnt (i.val - 1)) * x[(⟨i.val - 1, by omega⟩ : Fin 8)]
        else ⟨0, 0⟩)

/-- The right-hand side `bᵢ = (i + 1) + (0.5 i - 1) j`. -/
def cB : Complex64^[8] := Tensor.ofFn fun i : Fin 8 => (⟨i.val.toFloat + 1, 0.5 * i.val.toFloat - 1⟩ : Complex64)

/-- `numpy.linalg.solve(H, b)`: `reference/plan_values.py`, `CG_C_X`. -/
def cXre : List Float := [0.7889869403492522, 1.7566993171786105, 2.4103386824143254,
  2.7809310866501518, 3.0104213581602144, 3.1794632169226955, 3.279993194255796,
  3.0358543437450303]

/-- The imaginary parts of `numpy.linalg.solve(H, b)`. -/
def cXim : List Float := [-0.8859422169503377, -0.7794769922617079, -0.29147758102551713,
  0.1861928648608396, 0.5446752311332534, 0.8070062879107135, 1.0221712323361467,
  1.1882890439285394]

/-- The largest deviation of `x` from the NumPy solution. -/
def cDev (x : Complex64^[8]) : Float :=
  (List.finRange 8).foldl (fun m i =>
    let e := max (x[i].re - cXre[i.val]!).abs (x[i].im - cXim[i.val]!).abs
    if m < e then e else m) 0

/-- The largest deviation between two vectors. -/
def cDiff (x y : Complex64^[8]) : Float :=
  (List.finRange 8).foldl (fun m i =>
    let e := max (x[i].re - y[i].re).abs (x[i].im - y[i].im).abs
    if m < e then e else m) 0

def checkComplex : IO Unit := do
  let thr := 1e-12 * RNorm.rnorm cB
  let rc := cg (K := Complex64) hermitian cB 0 { KrylovConfig.ofDim 8 with rtol := 1e-12 }
  IO.println s!"cg Complex64 (K := Complex64): status {repr rc.status}, iterations {rc.iterations}, \
    residualNorm {rc.residualNorm}, |x - numpy| {cDev rc.x}"
  expect "cg Complex64 converged" (rc.status == .converged) s!"{repr rc.status}"
  expect "cg Complex64 matvecs = iterations + 2" (rc.matvecs == rc.iterations + 2)
    s!"{rc.matvecs}"
  let res := RNorm.rnorm (cB - hermitian rc.x)
  expect "cg Complex64 recomputed residual within the threshold" (res ≤ 2 * thr) s!"{res}"
  expectNear "cg Complex64 residualNorm = ‖b - H x‖" rc.residualNorm res 1e-15
  expect "cg Complex64 x = numpy.linalg.solve to 1e-10" (cDev rc.x ≤ 1e-10) s!"{cDev rc.x}"
  -- the same operator, real-symmetric form (`K := Float`)
  let rr := cg (K := Float) hermitian cB 0 { KrylovConfig.ofDim 16 with rtol := 1e-12 }
  IO.println s!"cg Complex64 (K := Float): status {repr rr.status}, iterations {rr.iterations}, \
    |x - numpy| {cDev rr.x}"
  expect "cg Complex64 real form converged" (rr.status == .converged) s!"{repr rr.status}"
  expect "cg Complex64 real form: x = numpy.linalg.solve to 1e-10" (cDev rr.x ≤ 1e-10)
    s!"{cDev rr.x}"
  let dev := cDiff rc.x rr.x
  expect "cg Complex64: K := Complex64 and K := Float give the same x to 1e-10" (dev ≤ 1e-10)
    s!"{dev}"
  -- the in-place and the pure forms
  let rin := cgInPlace (K := Complex64) (fun x _ => hermitian x) cB 0
    { KrylovConfig.ofDim 8 with rtol := 1e-12 }
  expect "cg Complex64: in-place = pure" (sameStats rin rc && RNorm.rnorm (rin.x - rc.x) == 0)
  -- a preconditioner (the inverse diagonal, `1 / 3`): the same solution
  let rpre := cg (K := Complex64) hermitian cB 0 { KrylovConfig.ofDim 8 with rtol := 1e-12 }
    (fun r => (⟨1.0 / 3.0, 0⟩ : Complex64) • r)
  expect "cg Complex64 preconditioned converged" (rpre.status == .converged)
    s!"{repr rpre.status}"
  expect "cg Complex64 preconditioned: x = numpy.linalg.solve to 1e-10" (cDev rpre.x ≤ 1e-10)
    s!"{cDev rpre.x}"


/-! #### Arnoldi, Lanczos and the Ritz values at the four state types

The residuals are computed on the state type, through `inner`, `axpy` and the Hilbert norm
`innerNorm`, never through coordinates. -/

open SciLeanReborn.Impl.LinearAlgebra (innerNorm)

/-- A residual in units of `1e-15`, for printing. -/
def e15 (x : Float) : Float := x * 1e15

/-- The orthonormality residual `max |⟪vᵢ, vⱼ⟫ - δᵢⱼ|` of a list of vectors. -/
def orthRes (K : Type) {X : Type} [RCOps Float K] [Inner K X] (vs : List X) : Float :=
  (List.finRange vs.length).foldl (fun e i => (List.finRange vs.length).foldl (fun e j =>
    let z : K := inner K vs[i] vs[j]
    max e (RCOps.cabs (z - if i = j then (1 : K) else 0))) e) 0

/-- The Arnoldi relation residual `max ‖A vⱼ - Σᵢ hᵢⱼ vᵢ‖` over the columns `j < k`, `j ≤ steps`. -/
def arnoldiRes (K : Type) {k : ℕ} {Ks Kc : Type} {nK : ℕ} [RCOps Float K]
    [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK] {X : Type}
    [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] (A : X → X) (a : Arnoldi K X k) : Float :=
  (List.finRange k).foldl (fun e j =>
    if j.val ≤ a.steps then
      let s : X := (List.finRange (k + 1)).foldl (fun s i => Axpy.axpy (a.h[(i, j)]) (a.vec i) s) 0
      max e (innerNorm K (A (a.vec ⟨j.val, by omega⟩) - s))
    else e) 0

/-- The orthonormality residual of the vectors `v₀, …, v_steps` of `a`. -/
def arnoldiOrth (K : Type) {k : ℕ} {Ks Kc : Type} {nK : ℕ} [RCOps Float K]
    [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK] {X : Type} [Inner K X]
    (a : Arnoldi K X k) : Float :=
  orthRes K (((List.finRange (k + 1)).filter fun i => i.val ≤ a.steps).map a.vec)

/-- The Lanczos relation residual `max ‖A vⱼ - βⱼ₋₁ vⱼ₋₁ - αⱼ vⱼ - βⱼ vⱼ₊₁‖`, `j < k`, `j ≤ steps`. -/
def lanczosRes {k : ℕ} {X : Type} [AddGroupOps X] [SMul Float X] [Axpy Float X] [Inner Float X]
    (A : X → X) (l : Lanczos Float X k) : Float :=
  (List.finRange k).foldl (fun e j =>
    if j.val ≤ l.steps then
      let s : X := Axpy.axpy l.alpha[j] (l.vec ⟨j.val, by omega⟩) 0
      let s : X := Axpy.axpy l.beta[j] (l.vec ⟨j.val + 1, by omega⟩) s
      let s : X := if h : 0 < j.val then
          Axpy.axpy l.beta[(⟨j.val - 1, by omega⟩ : Fin k)] (l.vec ⟨j.val - 1, by omega⟩) s
        else s
      max e (innerNorm Float (A (l.vec ⟨j.val, by omega⟩) - s))
    else e) 0

/-- The orthonormality residual of the vectors `v₀, …, v_steps` of `l`. -/
def lanczosOrth {k : ℕ} {X : Type} [Inner Float X] (l : Lanczos Float X k) : Float :=
  orthRes Float (((List.finRange (k + 1)).filter fun i => i.val ≤ l.steps).map l.vec)

/-- The Ritz values `(re, im)` of a (nonsymmetric) Arnoldi decomposition as two sorted lists, the
real parts ascending and the moduli of the imaginary parts ascending: independent of the order in
which `schur` lists the eigenvalues. -/
def ritzSorted {k : ℕ} (p : Float^[k] × Float^[k]) : List Float × List Float :=
  ((((List.finRange k).map fun i => p.1[i]).mergeSort (fun a b => a ≤ b)),
    (((List.finRange k).map fun i => p.2[i].abs).mergeSort (fun a b => a ≤ b)))

/-- The largest deviation between two lists of the same length. -/
def listDev (u v : List Float) : Float :=
  (u.zip v).foldl (fun m p => max m (p.1 - p.2).abs) (if u.length = v.length then 0 else 1e300)

/-- The `schur` configuration of the Ritz values (`tol = eps`, see `checkRitzWith`). -/
def ritzCfg : Config Float := { tol := 2.220446049250313e-16 }

/-- `arnoldi`, `lanczos`, `lanczosCoeffs` and the Ritz values at a state type `X` against the same
operator on a flat `Float^[n]` (`k = 6`): the same `steps`, `h` (`α`, `β`) and vectors to `1e-12`
(`vdiff` compares a vector of `X` with its flat version), the same Ritz values to `1e-10`,
and the orthonormality and relation residuals `≤ 1e-12` at both; `lanczosCoeffs` equal to the
coefficients of `lanczos` bit for bit. `A` is nonsymmetric (Arnoldi), `S` symmetric (Lanczos). -/
def checkKrylovAgainstFlat {X : Type} {n : ℕ} (name : String)
    [AddGroupOps X] [SMul Float X] [Axpy Float X] [Inner Float X]
    (vdiff : X → Float^[n] → Float) (A S : X → X) (b : X)
    (Af Sf : Float^[n] → Float^[n]) (bf : Float^[n]) : IO Unit := do
  let ax := arnoldi (K := Float) A b 6
  let af := arnoldi (K := Float) Af bf 6
  expect s!"arnoldi {name}: steps" (ax.steps == 6 && af.steps == 6) s!"{ax.steps}, {af.steps}"
  let dh := (List.finRange 7).foldl (fun m i => (List.finRange 6).foldl (fun m j =>
    max m (ax.h[(i, j)] - af.h[(i, j)]).abs) m) 0
  let dv := (List.finRange 7).foldl (fun m i => max m (vdiff (ax.vec i) (af.vec i))) 0
  expect s!"arnoldi {name} = flat: h, V within 1e-12" (dh ≤ 1e-12 && dv ≤ 1e-12) s!"{dh}, {dv}"
  let o := arnoldiOrth Float ax
  let r := arnoldiRes Float A ax
  IO.println s!"arnoldi {name}: |h - flat| {e15 dh}, |V - flat| {e15 dv}, orthonormality {e15 o}, \
    relation {e15 r} (units of 1e-15)"
  expect s!"arnoldi {name}: orthonormality and relation ≤ 1e-12" (o ≤ 1e-12 && r ≤ 1e-12)
    s!"{o}, {r}"
  let rx := ritzSorted (ax.ritzValues ritzCfg)
  let rf := ritzSorted (af.ritzValues ritzCfg)
  let dr := max (listDev rx.1 rf.1) (listDev rx.2 rf.2)
  expect s!"arnoldi {name} = flat: Ritz values within 1e-10" (dr ≤ 1e-10) s!"{dr}"
  -- Lanczos
  let lx := lanczos (R := Float) S b 6
  let lf := lanczos (R := Float) Sf bf 6
  expect s!"lanczos {name}: steps" (lx.steps == 6 && lf.steps == 6) s!"{lx.steps}, {lf.steps}"
  let dc := (List.finRange 6).foldl (fun m j =>
    max m (max (lx.alpha[j] - lf.alpha[j]).abs (lx.beta[j] - lf.beta[j]).abs)) 0
  let dl := (List.finRange 7).foldl (fun m i => max m (vdiff (lx.vec i) (lf.vec i))) 0
  expect s!"lanczos {name} = flat: α, β, V within 1e-12" (dc ≤ 1e-12 && dl ≤ 1e-12) s!"{dc}, {dl}"
  let lo := lanczosOrth lx
  let lr := lanczosRes S lx
  IO.println s!"lanczos {name}: |(α, β) - flat| {e15 dc}, |V - flat| {e15 dl}, orthonormality \
    {e15 lo}, relation {e15 lr} (units of 1e-15)"
  expect s!"lanczos {name}: orthonormality and relation ≤ 1e-12" (lo ≤ 1e-12 && lr ≤ 1e-12)
    s!"{lo}, {lr}"
  let ex := lx.ritzValues ritzCfg
  let ef := lf.ritzValues ritzCfg
  let der := listDev ((List.finRange 6).map fun i => ex[i]) ((List.finRange 6).map fun i => ef[i])
  expect s!"lanczos {name} = flat: Ritz values within 1e-10" (der ≤ 1e-10) s!"{der}"
  let cx := lanczosCoeffs (R := Float) S b 6
  expect s!"lanczosCoeffs {name} = lanczos (bit for bit)" (cx.steps == lx.steps &&
    (List.finRange 6).all fun j => cx.alpha[j] == lx.alpha[j] && cx.beta[j] == lx.beta[j])
  let cr := cx.ritzValues ritzCfg
  expect s!"lanczosCoeffs {name}: Ritz values = lanczos" ((List.finRange 6).all fun i => cr[i] == ex[i])

/-- The largest deviation between a product vector and its concatenation. -/
def prodDiff (x : Float^[5] × Float^[7]) (y : Float^[12]) : Float :=
  max (maxAbs (Tensor.ofFn fun i : Fin 5 => x.1[i] - y[(⟨i.val, by omega⟩ : Fin 12)]))
    (maxAbs (Tensor.ofFn fun j : Fin 7 => x.2[j] - y[(⟨5 + j.val, by omega⟩ : Fin 12)]))

/-- The largest deviation between a matrix and its row-major flattening. -/
def nestDiff (x : Float^[6, 6]) (y : Float^[36]) : Float :=
  maxAbs (Tensor.ofFn fun k : Fin 36 =>
    x[((⟨k.val / 6, by omega⟩, ⟨k.val % 6, by omega⟩) : Fin 6 × Fin 6)] - y[k])

/-- The nonsymmetric block-diagonal operator on `Float^[5] × Float^[7]`. -/
def blockNSProd (x : Float^[5] × Float^[7]) : Float^[5] × Float^[7] :=
  (triOp3 2 (-1.5) (-0.5) x.1, triOp3 1.5 0.4 (-0.8) x.2)

/-- The same operator on the concatenation. -/
def blockNSFlat (x : Float^[12]) : Float^[12] :=
  blockFlatOf (triOp3 2 (-1.5) (-0.5)) (triOp3 1.5 0.4 (-0.8)) x

/-- The entries of the nonsymmetric `tridiag(-0.4, 2.5, -1.2)`. -/
def aEntNS (i j : ℕ) : Float :=
  if i = j then 2.5 else if i + 1 = j then -1.2 else if j + 1 = i then -0.4 else 0

def checkKrylovProduct : IO Unit :=
  let b : Float^[5] × Float^[7] :=
    (Tensor.ofFn fun i : Fin 5 => bEntry i.val, Tensor.ofFn fun j : Fin 7 => bEntry (5 + j.val))
  checkKrylovAgainstFlat "product" prodDiff blockNSProd blockProd b blockNSFlat blockFlat
    (Tensor.ofFn fun k : Fin 12 => bEntry k.val)

def checkKrylovNested : IO Unit :=
  let B : Float^[6, 6] := Tensor.ofFn fun ij : Fin 6 × Fin 6 => sylvB (6 * ij.1.val + ij.2.val)
  checkKrylovAgainstFlat "nested" nestDiff (sylvesterWith aEntNS) sylvester B
    (sylvesterFlatWith aEntNS) sylvesterFlat (Tensor.ofFn fun k : Fin 36 => sylvB k.val)

/-! #### `Complex64^[I]` -/

/-- The diagonal entry `dᵢ = (2 + 0.1 i) + (0.3 (i % 3) - 0.3) j` of the non-Hermitian operator. -/
def dEnt (i : ℕ) : Complex64 := ⟨2.0 + 0.1 * i.toFloat, 0.3 * (i % 3).toFloat - 0.3⟩

/-- The subdiagonal entry `lᵢ = (-0.5 + 0.05 i) + (-0.2 + 0.1 i) j` (`G[i + 1, i]`). -/
def lEnt (i : ℕ) : Complex64 := ⟨-0.5 + 0.05 * i.toFloat, -0.2 + 0.1 * i.toFloat⟩

/-- The non-Hermitian tridiagonal operator `G` of `reference/plan_values.py` (`AR_C_G`). -/
def nonHerm (x : Complex64^[8]) : Complex64^[8] :=
  Tensor.ofFn fun i : Fin 8 =>
    dEnt i.val * x[i] +
      (if h : i.val + 1 < 8 then uEnt i.val * x[(⟨i.val + 1, h⟩ : Fin 8)] else ⟨0, 0⟩) +
      (if h : 0 < i.val then lEnt (i.val - 1) * x[(⟨i.val - 1, by omega⟩ : Fin 8)] else ⟨0, 0⟩)

/-- `h.re` of `arnoldi_model(AR_C_G, CG_C_B, 6)` (row-major `7 × 6`; `reference/plan_values.py`). -/
def arHre : List Float := [1.8561643835616437, 0.3283270890959864, -0.07238595659571484,
  0.09482444245013187, 0.2096096765005048, -0.010393076823602895, 0.626347268729256,
  1.8830316641908276, 0.4993432378336293, -0.21486699699430736, -0.1869045495569432,
  0.15330257630681227, 0.0, 0.8655672174172804, 2.1019180876751995, 0.2593078838165018,
  -0.025803216459111274, -0.0748049626937547, 0.0, 0.0, 0.8131024811962015, 2.1751781502341085,
  0.12066005890814634, -0.01229968823909769, 0.0, 0.0, 0.0, 0.6162262877172859,
  2.2982932334288306, 0.31949268343806936, 0.0, 0.0, 0.0, 0.0, 0.5840101486191647,
  2.863476011320727, 0.0, 0.0, 0.0, 0.0, 0.0, 0.5358046585464213]

/-- `h.im` of the same model. -/
def arHim : List Float := [0.37945205479452054, -0.08756572871263879, -0.11726129482391892,
  0.14328649500310478, 0.024147453918516554, -0.02962345845633367, 0.0, 0.14076896366298014,
  -0.30417290721041723, -0.2477155592427774, 0.16419913413057796, -0.04477530963413308, 0.0, 0.0,
  -0.10637197641917107, -0.43333182528664393, -0.4138629867399797, 0.12191014519393462, 0.0, 0.0,
  0.0, -0.07336291237942949, 0.04435896462734762, -0.2759802206696242, 0.0, 0.0, 0.0, 0.0,
  0.09629977787202448, 0.03199768059244394, 0.0, 0.0, 0.0, 0.0, 0.0, -0.38225412785946533, 0.0,
  0.0, 0.0, 0.0, 0.0, 0.0]

/-- The eigenvalues of the Hermitian operator `hermitian` (`numpy.linalg.eigvalsh`). -/
def hermEigs : List Float := [1.3051584367794822, 1.881102218061938, 2.3228770861415353,
  2.766366978613598, 3.2336330213864013, 3.6771229138584656, 4.118897781938062, 4.694841563220519]

/-- The cyclic shift on `Complex64^[4]` with phases: `A eⱼ = i eⱼ₊₁` for `j < 3` and
`A e₃ = (0.6 + 0.8 i) e₀`. -/
def cyclic (x : Complex64^[4]) : Complex64^[4] :=
  Tensor.ofFn fun i : Fin 4 =>
    if i.val = 0 then (⟨0.6, 0.8⟩ : Complex64) * x[(3 : Fin 4)]
    else (⟨0, 1⟩ : Complex64) * x[(⟨i.val - 1, by omega⟩ : Fin 4)]

/-- Complex Arnoldi: `arnoldi (K := Complex64)` on the non-Hermitian operator `nonHerm`
(`k = 6`) is orthonormal for the Hermitian product, satisfies `G vⱼ = Σᵢ hᵢⱼ vᵢ` (both to `1e-12`;
both fail if `Inner` were not conjugate-linear in the first argument), has a real positive
subdiagonal (`im = 0` exactly), and its `h` matches the NumPy model of complex modified
Gram–Schmidt Arnoldi to `1e-12`. Then an exact breakdown on a complex cyclic shift, and `b = 0`. -/
def checkArnoldiNonHermitian : IO Unit := do
  let a := arnoldi (K := Complex64) nonHerm cB 6
  expect "arnoldi Complex64 non-Hermitian: steps" (a.steps == 6) s!"{a.steps}"
  let o := arnoldiOrth Complex64 a
  let r := arnoldiRes Complex64 nonHerm a
  IO.println s!"arnoldi Complex64 non-Hermitian: orthonormality {e15 o}, relation {e15 r} \
    (units of 1e-15)"
  expect "arnoldi Complex64 non-Hermitian: orthonormality ≤ 1e-12" (o ≤ 1e-12) s!"{o}"
  expect "arnoldi Complex64 non-Hermitian: relation ≤ 1e-12" (r ≤ 1e-12) s!"{r}"
  expect "arnoldi Complex64 non-Hermitian: subdiagonal real and positive"
    ((List.finRange 6).all fun j =>
      let z := a.h[((⟨j.val + 1, by omega⟩ : Fin 7), j)]
      z.im == 0 && 0 < z.re)
  let dm := (List.finRange 7).foldl (fun m i => (List.finRange 6).foldl (fun m j =>
    let z := a.h[(i, j)]
    max m (max (z.re - arHre[i.val * 6 + j.val]!).abs (z.im - arHim[i.val * 6 + j.val]!).abs)) m) 0
  IO.println s!"arnoldi Complex64 non-Hermitian: |h - numpy model| {e15 dm} (units of 1e-15)"
  expect "arnoldi Complex64 non-Hermitian: h = NumPy model to 1e-12" (dm ≤ 1e-12) s!"{dm}"
  -- an exact breakdown on a complex cyclic shift
  let e0 : Complex64^[4] := Tensor.ofFn fun i : Fin 4 => if i.val = 0 then (⟨1, 0⟩ : Complex64) else ⟨0, 0⟩
  let c := arnoldi (K := Complex64) cyclic e0 5
  expect "arnoldi cyclic shift: exact breakdown at step 3" (c.steps == 3) s!"{c.steps}"
  expect "arnoldi cyclic shift: h[j + 1, j] = 1 (j < 3)" ((List.finRange 3).all fun j =>
    let z := c.h[((⟨j.val + 1, by omega⟩ : Fin 6), (⟨j.val, by omega⟩ : Fin 5))]
    z.re == 1 && z.im == 0)
  let h03 := c.h[((0 : Fin 6), (3 : Fin 5))]
  expect "arnoldi cyclic shift: h[0, 3] = (0.8 - 0.6 i)" ((h03.re - 0.8).abs ≤ 1e-14 &&
    (h03.im + 0.6).abs ≤ 1e-14) s!"{h03.re} + {h03.im} i"
  expect "arnoldi cyclic shift: the rest of column 3 and column 4 are zero"
    (((List.finRange 6).all fun i => i.val = 0 ||
        (c.h[(i, (3 : Fin 5))].re == 0 && c.h[(i, (3 : Fin 5))].im == 0)) &&
      (List.finRange 6).all fun i => c.h[(i, (4 : Fin 5))].re == 0 && c.h[(i, (4 : Fin 5))].im == 0)
  expect "arnoldi cyclic shift: vectors after steps are zero"
    (innerNorm Complex64 (c.vec 4) == 0 && innerNorm Complex64 (c.vec 5) == 0)
  let co := arnoldiOrth Complex64 c
  let cr := arnoldiRes Complex64 cyclic c
  expect "arnoldi cyclic shift: orthonormality and relation ≤ 1e-14" (co ≤ 1e-14 && cr ≤ 1e-14)
    s!"{co}, {cr}"
  -- `b = 0`
  let z := arnoldi (K := Complex64) nonHerm 0 6
  expect "arnoldi b = 0: steps = 0, h = 0, V = 0" (z.steps == 0 &&
    (List.finRange 7).all fun i => innerNorm Complex64 (z.vec i) == 0 &&
      (List.finRange 6).all fun j => z.h[(i, j)].re == 0 && z.h[(i, j)].im == 0)

/-- `arnoldi (K := Complex64)` on the Hermitian operator, `k = 5`: no breakdown, the vectors are
orthonormal for the Hermitian product, the relation holds to `1e-13`, and the subdiagonal is real
and positive. Then `lanczos (R := Float)` on the same operator, the real form: the real Krylov space
of `b` has dimension `8` (the minimal polynomial of the Hermitian matrix has degree `8`), so the
`8 × 8` Ritz block has the eigenvalues of the matrix (`numpy.linalg.eigvalsh`) once each, to
`1e-9`, and the relation residual is `≤ 1e-12`. -/
def checkArnoldiComplex : IO Unit := do
  let a := arnoldi (K := Complex64) hermitian cB 5
  expect "arnoldi Complex64 steps" (a.steps == 5) s!"{a.steps}"
  let o := arnoldiOrth Complex64 a
  expect "arnoldi Complex64 max |⟪vᵢ, vⱼ⟫ - δᵢⱼ|" (o ≤ 1e-13) s!"{o}"
  let rel := arnoldiRes Complex64 hermitian a
  expect "arnoldi Complex64 max ‖H vⱼ - Σ hᵢⱼ vᵢ‖" (rel ≤ 1e-13) s!"{rel}"
  let sub := (List.finRange 5).all fun j =>
    let z := a.h[((⟨j.val + 1, by omega⟩ : Fin 6), j)]
    z.im == 0 && 0 < z.re
  expect "arnoldi Complex64 subdiagonal real and positive" sub
  let l := lanczos (R := Float) hermitian cB 8
  let lr := lanczosRes hermitian l
  let rv := l.ritzValues ritzCfg
  let dev := listDev ((List.finRange 8).map fun i => rv[i]) hermEigs
  IO.println s!"lanczos (R := Float) on Complex64: steps {l.steps}, relation {e15 lr}, \
    |Ritz - eigvalsh| {e15 dev} (units of 1e-15)"
  expect "lanczos Complex64: relation ≤ 1e-12" (lr ≤ 1e-12) s!"{lr}"
  expect "lanczos Complex64: Ritz values = eigenvalues to 1e-9" (l.steps ≥ 7 && dev ≤ 1e-9)
    s!"{l.steps}, {dev}"

/-! #### GMRES on a product, a nested tensor and `Complex64^[I]` -/

/-- `gmres (K := Float)` without restart and with `restart = 5` on the nonsymmetric block-diagonal
product operator and on the nonsymmetric Sylvester operator, each against the same operator on the
flattened vector: the same status, `iterations` and `matvecs` (so the same number of cycles), and
`x` within `1e-12`. The data are not borderline: with one iteration less the run stops with
`maxIter` and a residual above `1.001` times the threshold (printed: `236733` and `3.2` without
restart, `1.02` with restart `5`, far above the rounding differences of `1e-15`), and the final
residual is below `0.999` times the threshold. -/
def checkGMRESAgainstFlat : IO Unit := do
  let b : Float^[5] × Float^[7] :=
    (Tensor.ofFn fun i : Fin 5 => bEntry i.val, Tensor.ofFn fun j : Fin 7 => bEntry (5 + j.val))
  let bf : Float^[12] := Tensor.ofFn fun k : Fin 12 => bEntry k.val
  let B : Float^[6, 6] := Tensor.ofFn fun ij : Fin 6 × Fin 6 => sylvB (6 * ij.1.val + ij.2.val)
  let Bf : Float^[36] := Tensor.ofFn fun k : Fin 36 => sylvB k.val
  for restart in [0, 5] do
    let rp := gmres (K := Float) blockNSProd b 0 { KrylovConfig.ofDim 12 with rtol := 1e-10 }
      (fun r => r) restart
    let rf := gmres (K := Float) blockNSFlat bf 0 { KrylovConfig.ofDim 12 with rtol := 1e-10 }
      (fun r => r) restart
    IO.println s!"gmres product restart {restart}: status {repr rp.status}, iterations \
      {rp.iterations}, matvecs {rp.matvecs} (flat {rf.iterations}, {rf.matvecs}), \
      |x - x_flat| {prodDiff rp.x rf.x}"
    expect s!"gmres product restart {restart} converged" (rp.status == .converged)
      s!"{repr rp.status}"
    expect s!"gmres product restart {restart} = flat: status, iterations, matvecs"
      (rp.status == rf.status && rp.iterations == rf.iterations && rp.matvecs == rf.matvecs)
      s!"{rp.iterations}, {rp.matvecs} vs {rf.iterations}, {rf.matvecs}"
    expect s!"gmres product restart {restart} = flat: x within 1e-12" (prodDiff rp.x rf.x ≤ 1e-12)
      s!"{prodDiff rp.x rf.x}"
    let rprev := gmres (K := Float) blockNSProd b 0
      { rtol := 1e-10, maxIter := rp.iterations - 1 } (fun r => r) restart
    IO.println s!"gmres product restart {restart}: residual after {rp.iterations - 1} iterations / \
      threshold {rprev.residualNorm / (1e-10 * RNorm.rnorm b)}"
    expect s!"gmres product restart {restart} not borderline" (rprev.status == .maxIter &&
      rprev.residualNorm > 1.001 * 1e-10 * RNorm.rnorm b &&
      rp.residualNorm < 0.999 * 1e-10 * RNorm.rnorm b) s!"{rprev.residualNorm}"
    let rm := gmres (K := Float) (sylvesterWith aEntNS) B 0
      { KrylovConfig.ofDim 36 with rtol := 1e-10 } (fun r => r) restart
    let rmf := gmres (K := Float) (sylvesterFlatWith aEntNS) Bf 0
      { KrylovConfig.ofDim 36 with rtol := 1e-10 } (fun r => r) restart
    IO.println s!"gmres nested restart {restart}: status {repr rm.status}, iterations \
      {rm.iterations}, matvecs {rm.matvecs} (flat {rmf.iterations}, {rmf.matvecs}), \
      |x - x_flat| {nestDiff rm.x rmf.x}"
    expect s!"gmres nested restart {restart} converged" (rm.status == .converged)
      s!"{repr rm.status}"
    expect s!"gmres nested restart {restart} = flat: status, iterations, matvecs"
      (rm.status == rmf.status && rm.iterations == rmf.iterations && rm.matvecs == rmf.matvecs)
      s!"{rm.iterations}, {rm.matvecs} vs {rmf.iterations}, {rmf.matvecs}"
    expect s!"gmres nested restart {restart} = flat: x within 1e-12" (nestDiff rm.x rmf.x ≤ 1e-12)
      s!"{nestDiff rm.x rmf.x}"
    let rmprev := gmres (K := Float) (sylvesterWith aEntNS) B 0
      { rtol := 1e-10, maxIter := rm.iterations - 1 } (fun r => r) restart
    IO.println s!"gmres nested restart {restart}: residual after {rm.iterations - 1} iterations / \
      threshold {rmprev.residualNorm / (1e-10 * RNorm.rnorm B)}"
    expect s!"gmres nested restart {restart} not borderline" (rmprev.status == .maxIter &&
      rmprev.residualNorm > 1.001 * 1e-10 * RNorm.rnorm B &&
      rm.residualNorm < 0.999 * 1e-10 * RNorm.rnorm B) s!"{rmprev.residualNorm}"

/-- `gmres (K := Complex64)` on the Hermitian operator of `checkComplex` (complex rotations):
without restart and with `restart = 3`, it converges to `numpy.linalg.solve` (`CG_C_X`) within
`1e-10`, the recomputed residual is within twice the threshold, and the in-place form is the pure
one bit for bit. -/
def checkGMRESComplex : IO Unit := do
  let thr := 1e-12 * RNorm.rnorm cB
  for restart in [0, 3] do
    let r := gmres (K := Complex64) hermitian cB 0 { KrylovConfig.ofDim 8 with rtol := 1e-12 }
      (fun r => r) restart
    IO.println s!"gmres Complex64 restart {restart}: status {repr r.status}, iterations \
      {r.iterations}, |x - numpy| {cDev r.x}"
    expect s!"gmres Complex64 restart {restart} converged" (r.status == .converged)
      s!"{repr r.status}"
    expect s!"gmres Complex64 restart {restart} x = numpy.linalg.solve to 1e-10" (cDev r.x ≤ 1e-10)
      s!"{cDev r.x}"
    let res := RNorm.rnorm (cB - hermitian r.x)
    expect s!"gmres Complex64 restart {restart} residual within the threshold" (res ≤ 2 * thr)
      s!"{res}"
    let rin := gmresInPlace (K := Complex64) (fun x _ => hermitian x) cB 0
      { KrylovConfig.ofDim 8 with rtol := 1e-12 } (fun r _ => r) restart
    expect s!"gmres Complex64 restart {restart}: in-place = pure"
      (sameStats rin r && RNorm.rnorm (rin.x - r.x) == 0)

/-- The solution `numpy.linalg.solve(G, b)` of the non-Hermitian system `nonHerm x = cB`
(`reference/plan_values.py`, `AR_C_X`). -/
def gXre : List Float := [1.5725590399480458, 2.4668742558923107, 2.921189286103572,
  3.2573524030471033, 3.378332791788966, 3.488703513242727, 3.465860992232984, 3.300866983706995]

/-- The imaginary parts of `numpy.linalg.solve(G, b)`. -/
def gXim : List Float := [-1.717986977110129, -1.674304538258516, -1.2855807455898014,
  -0.17778784577568663, -0.2706699869087877, -0.3583932138034527, 0.5479216439057237,
  0.45305182662516696]

/-- The largest deviation of `x` from `numpy.linalg.solve(G, b)`. -/
def gDev (x : Complex64^[8]) : Float :=
  (List.finRange 8).foldl (fun m i =>
    max m (max (x[i].re - gXre[i.val]!).abs (x[i].im - gXim[i.val]!).abs)) 0

/-- The diagonal right preconditioner `M r = r / diag G` of `nonHerm`. -/
def diagPre (r : Complex64^[8]) : Complex64^[8] :=
  Tensor.ofFn fun i : Fin 8 => r[i] / dEnt i.val

/-- The entry `(i, j)` of the flat Hessenberg storage of `Impl.LinearAlgebra.GMRES.Storage` (`0` outside). -/
def hEntC {m : ℕ} (a : Vector Complex64 ((m + 1) * m)) (i j : ℕ) : Complex64 :=
  if h : i < m + 1 ∧ j < m then a[Impl.LinearAlgebra.QR.flatIdx (m + 1) m i j h.1 h.2]
  else ⟨0, 0⟩

/-- One GMRES cycle of length `m = 6` of `nonHerm` from `r₀ = b` (`Impl.LinearAlgebra.GMRES.start`, then `Impl.LinearAlgebra.GMRES.cycle`
with the threshold `-1` and `fuel` steps), `K := Complex64`. -/
def gmresCycleC (fuel : ℕ) :
    Impl.LinearAlgebra.GMRES.Storage Float Complex64 (Complex64^[8]) 6 × ℕ × ℕ × Option Status :=
  let s := Impl.LinearAlgebra.GMRES.start (Impl.LinearAlgebra.GMRES.Storage.zero (R := Float) (K := Complex64) (X := Complex64^[8]) 6) cB
    (RNorm.rnorm cB)
  Impl.LinearAlgebra.GMRES.cycle (fun x _ => nonHerm x) (fun r _ => r) (-1) fuel 0 s

/-- `gmres (K := Complex64)` on the non-Hermitian operator `nonHerm`:
* it converges to `numpy.linalg.solve` (`AR_C_X`) within `1e-10` without restart, with `restart =
  3`, with the diagonal right preconditioner `diagPre`, and with `K := Float` (the real form on
  `ℝ^{16}`), the recomputed residual within twice the threshold; the in-place form is the pure one
  bit for bit;
* the rotated storage of a cycle without restart (`GMRES.cycle` from `GMRES.start`, length `6`,
  no stopping): `H̄` is upper triangular, `h[j + 1, j] = 0` exactly (the entries below the
  diagonal too), and after `k` steps `|g[k]|` is the recomputed `‖b - A xₖ‖` of the iterate
  `xₖ = V y` (`y` the back substitution of the rotated block) to `1e-12`; this fails under a wrong
  conjugation convention (of the rotation or of the inner product);
* an exact lucky breakdown on a complex cyclic shift: `A eⱼ = i eⱼ₊₁` (`j < 3`),
  `A e₃ = (0.6 + 0.8 i) e₀`, `b = e₀`: after `4` iterations the status is `converged` and
  `x = (0.6 - 0.8 i) e₃` to `1e-14`. -/
def checkGMRESNonHermitian : IO Unit := do
  let thr := 1e-12 * RNorm.rnorm cB
  let cfg : KrylovConfig Float := { KrylovConfig.ofDim 8 with rtol := 1e-12 }
  for restart in [0, 3] do
    let r := gmres (K := Complex64) nonHerm cB 0 cfg (fun r => r) restart
    IO.println s!"gmres Complex64 non-Hermitian restart {restart}: status {repr r.status}, \
      iterations {r.iterations}, matvecs {r.matvecs}, |x - numpy| {e15 (gDev r.x)} (units of 1e-15)"
    expect s!"gmres Complex64 non-Hermitian restart {restart} converged" (r.status == .converged)
      s!"{repr r.status}"
    expect s!"gmres Complex64 non-Hermitian restart {restart}: x = numpy.linalg.solve to 1e-10"
      (gDev r.x ≤ 1e-10) s!"{gDev r.x}"
    let res := RNorm.rnorm (cB - nonHerm r.x)
    expect s!"gmres Complex64 non-Hermitian restart {restart}: residual within the threshold"
      (res ≤ 2 * thr) s!"{res}"
    let rin := gmresInPlace (K := Complex64) (fun x _ => nonHerm x) cB 0 cfg (fun r _ => r) restart
    expect s!"gmres Complex64 non-Hermitian restart {restart}: in-place = pure"
      (sameStats rin r && RNorm.rnorm (rin.x - r.x) == 0)
  -- the diagonal right preconditioner
  let rp := gmres (K := Complex64) nonHerm cB 0 cfg diagPre 0
  IO.println s!"gmres Complex64 non-Hermitian preconditioned: status {repr rp.status}, iterations \
    {rp.iterations}, |x - numpy| {e15 (gDev rp.x)} (units of 1e-15)"
  expect "gmres Complex64 non-Hermitian preconditioned converged" (rp.status == .converged)
    s!"{repr rp.status}"
  expect "gmres Complex64 non-Hermitian preconditioned: x = numpy.linalg.solve to 1e-10"
    (gDev rp.x ≤ 1e-10) s!"{gDev rp.x}"
  expect "gmres Complex64 non-Hermitian preconditioned: residual within the threshold"
    (RNorm.rnorm (cB - nonHerm rp.x) ≤ 2 * thr) s!"{RNorm.rnorm (cB - nonHerm rp.x)}"
  let r0 := gmres (K := Complex64) nonHerm cB 0 cfg (fun r => r) 0
  expect "gmres Complex64 non-Hermitian: the preconditioner changes the iteration"
    (rp.iterations ≠ r0.iterations || RNorm.rnorm (rp.x - r0.x) ≠ 0)
  -- the real form `K := Float`
  let rr := gmres (K := Float) nonHerm cB 0 { KrylovConfig.ofDim 16 with rtol := 1e-12 }
    (fun r => r) 0
  IO.println s!"gmres Complex64 (K := Float): status {repr rr.status}, iterations {rr.iterations}, \
    |x - numpy| {e15 (gDev rr.x)} (units of 1e-15)"
  expect "gmres Complex64 (K := Float) converged" (rr.status == .converged) s!"{repr rr.status}"
  expect "gmres Complex64 (K := Float): x = numpy.linalg.solve to 1e-10" (gDev rr.x ≤ 1e-10)
    s!"{gDev rr.x}"
  expect "gmres Complex64: K := Complex64 and K := Float give the same x to 1e-10"
    (cDiff r0.x rr.x ≤ 1e-10) s!"{cDiff r0.x rr.x}"
  -- the rotated storage of one cycle
  let (s6, steps, cols, out) := gmresCycleC 6
  expect "gmres cycle Complex64: 6 steps, 6 columns, budget used up"
    (steps == 6 && cols == 6 && out == some .maxIter) s!"{steps}, {cols}, {repr out}"
  let lower := (List.finRange 7).all fun i => (List.finRange 6).all fun j =>
    i.val ≤ j.val || ((hEntC s6.h i.val j.val).re == 0 && (hEntC s6.h i.val j.val).im == 0)
  expect "gmres cycle Complex64: rotated H̄ is upper triangular, h[j + 1, j] = 0" lower
  for kf in List.finRange 6 do
    have hk := kf.isLt
    let k := kf.val + 1
    let (sk, stepsk, colsk, _) := gmresCycleC k
    let y := Impl.LinearAlgebra.GMRES.backSolve (min colsk 6) (Nat.min_le_right _ _) sk.h sk.g
    let xk : Complex64^[8] := Impl.LinearAlgebra.GMRES.combine (min colsk 6) (Nat.min_le_right _ _) sk.basis y
    let res := RNorm.rnorm (cB - nonHerm xk)
    let gk : Float := RCOps.cabs (sk.g[(⟨k, by omega⟩ : Fin 7)])
    IO.println s!"gmres cycle Complex64 step {k}: |g[{k}]| {gk}, ‖b - A x_{k}‖ {res}"
    expect s!"gmres cycle Complex64 step {k}: |g[{k}]| = ‖b - A xₖ‖ to 1e-12"
      (stepsk == k && (gk - res).abs ≤ 1e-12) s!"{gk} vs {res}"
  -- an exact lucky breakdown on the complex cyclic shift
  let e0 : Complex64^[4] := Tensor.ofFn fun i : Fin 4 =>
    if i.val = 0 then (⟨1, 0⟩ : Complex64) else ⟨0, 0⟩
  let rc := gmres (K := Complex64) cyclic e0 0 { rtol := 1e-12, maxIter := 10 } (fun r => r) 0
  IO.println s!"gmres cyclic shift: status {repr rc.status}, iterations {rc.iterations}, \
    matvecs {rc.matvecs}, residualNorm {rc.residualNorm}"
  expect "gmres cyclic shift: lucky breakdown at the 4th step, converged"
    (rc.status == .converged && rc.iterations == 4 && rc.matvecs == 6)
    s!"{repr rc.status}, {rc.iterations}, {rc.matvecs}"
  expect "gmres cyclic shift: x = (0.6 - 0.8 i) e₃ to 1e-14"
    ((List.finRange 4).all fun i =>
      let want : Complex64 := if i.val = 3 then ⟨0.6, -0.8⟩ else ⟨0, 0⟩
      (rc.x[i].re - want.re).abs ≤ 1e-14 && (rc.x[i].im - want.im).abs ≤ 1e-14)
  expect "gmres cyclic shift: residualNorm ≤ 1e-14" (rc.residualNorm ≤ 1e-14) s!"{rc.residualNorm}"

/-! #### The complex Givens rotation `givensK`

At `K = Float` it is `givens` bit for bit (signed zeros included); at `Complex64` it is unitary
(`c² + |s|² = 1`), zeroes the second component (`-conj s · a + c b = 0`), maps `(a, b)` to a number
of modulus `r = √(|a|² + |b|²)`, and cannot overflow. -/

open SciLeanReborn.Impl.LinearAlgebra (givensK)

/-- Whether two floats have the same bits (so `-0.0` differs from `0.0`; NaNs compare by payload). -/
def sameBits (x y : Float) : Bool := x.toBits == y.toBits

/-- Inputs of the bitwise comparison: `±1`, `±0`, a few ordinary values, tiny and huge ones. -/
def givensInputs : List Float :=
  [1, -1, 0, -0.0, 3, -4, 0.5, 1e-300, -1e-300, 1e300, -1e300, 5e-324, 1.7e308, -2.5e-310]

/-- `givensK (K := Float) a b = givens a b` bit for bit on all pairs of `givensInputs`. -/
def checkGivensKFloat : IO Unit := do
  for a in givensInputs do
    for b in givensInputs do
      let u := givensK (K := Float) a b
      let v := Impl.LinearAlgebra.givens a b
      expect s!"givensK (K := Float) {a} {b} = givens" (sameBits u.1 v.1 && sameBits u.2 v.2)
        s!"({u.1}, {u.2}) vs ({v.1}, {v.2})"

/-- The unitarity, zeroing and modulus of `givensK (K := Complex64)` at `(a, b)`, relative to
`m = max (|a|, |b|)`; the outputs are finite. -/
def checkGivensKComplex (name : String) (a b : Complex64) : IO Unit := do
  let (c, s) := givensK (K := Complex64) a b
  let aa : Float := RCOps.cabs a
  let bb : Float := RCOps.cabs b
  let m := max aa bb
  let x := aa / m
  let y := bb / m
  let r := m * Float.sqrt (x * x + y * y)
  let sa : Float := RCOps.cabs s
  expect s!"givensK {name}: finite" (c.isFinite && s.re.isFinite && s.im.isFinite)
    s!"{c}, {s.re} + {s.im} i"
  let unit := (c * c + sa * sa - 1).abs
  expect s!"givensK {name}: c² + |s|² = 1 to 1e-15" (unit ≤ 1e-15) s!"{unit}"
  let cc : Complex64 := ⟨c, 0⟩
  let zero : Complex64 := star s * a * ⟨-1, 0⟩ + cc * b
  expect s!"givensK {name}: -conj s · a + c b = 0 to rounding" (RCOps.cabs zero ≤ 4e-16 * m)
    s!"{RCOps.cabs zero} (m = {m})"
  let rho : Complex64 := cc * a + s * b
  expect s!"givensK {name}: |c a + s b| = r" ((RCOps.cabs rho - r).abs ≤ 4e-16 * r)
    s!"{RCOps.cabs rho} vs {r}"

def checkGivensK : IO Unit := do
  checkGivensKFloat
  -- the generic `Complex64` pairs: negative real part, pure imaginary, zero `a` or `b`, huge, tiny
  let z (x y : Float) : Complex64 := ⟨x, y⟩
  checkGivensKComplex "(1+2i, 3-i)" (z 1 2) (z 3 (-1))
  checkGivensKComplex "(-1+2i, 0.5+0.5i)" (z (-1) 2) (z 0.5 0.5)
  checkGivensKComplex "(i, 1)" (z 0 1) (z 1 0)
  checkGivensKComplex "(-i, -2i)" (z 0 (-1)) (z 0 (-2))
  checkGivensKComplex "(0, 3+4i)" (z 0 0) (z 3 4)
  checkGivensKComplex "(2-3i, 0)" (z 2 (-3)) (z 0 0)
  checkGivensKComplex "(1e300+1e300i, -1e300+2e300i)" (z 1e300 1e300) (z (-1e300) 2e300)
  checkGivensKComplex "(-1e300i, 1e300)" (z 0 (-1e300)) (z 1e300 0)
  checkGivensKComplex "(1e-300+2e-300i, 3e-300-1e-300i)" (z 1e-300 2e-300) (z 3e-300 (-1e-300))
  checkGivensKComplex "(1e-300, 1e300)" (z 1e-300 0) (z 1e300 0)
  -- zero input
  let (c0, s0) := givensK (K := Complex64) (z 0 0) (z 0 0)
  expect "givensK (0, 0) = (1, 0)" (c0 == 1 && s0.re == 0 && s0.im == 0) s!"{c0}, {s0.re}, {s0.im}"

/-- Runs the tests of this module; throws on failure. -/
def run : IO Unit := do
  checkProduct
  checkMatrix
  checkComplex
  checkKrylovProduct
  checkKrylovNested
  checkArnoldiComplex
  checkArnoldiNonHermitian
  checkGivensK
  checkGMRESAgainstFlat
  checkGMRESComplex
  checkGMRESNonHermitian

end SciLeanRebornTests.LinearAlgebraGeneral
