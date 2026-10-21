module

public import SciLeanReborn.LinearAlgebra.Internal.Impl.CG
public import SciLeanReborn.LinearAlgebra.Internal.Theory.CG
public import SciLeanReborn.LinearAlgebra.Internal.Theory.CGBound
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: conjugate gradients at `ℝ` is the Theory recurrence

`Impl.LinearAlgebra.cgInPlace` at `K := ℝ` on `X := ℝ^[I]`, with operators that ignore their
buffers (the base `cg`), computes `cgT` of `Theory/CG.lean` on `E := ℝ^[I]`, with no hypothesis on
`A`, `M` or the data:

* `CG.loop_real`: `CG.loop` is `cgLoopT` (induction on the fuel; `inner_eq_inner_tensor`,
  `innerNorm_eq_norm_tensor`, `rle_real`, `LawfulAxpy.axpy_eq`; GAP(N16));
* `cg_real`: the iterate, the status (through `CG.statusOf`), the iterations, `matvecs` and the
  recomputed `residualNorm` of `cgInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r)` are those
  of `cgT A M b x0 cfg.rtol cfg.atol cfg.maxIter`.

The base theorems at `ℝ^[I]` follow from `cg_real` with `M = id` and the Theory results:
`cg_minimizes` (`cgT_minimizes`), `cg_finite_termination` (`cgT_finite_termination`) and
`cg_error_le` (`cgT_error_le` of `Theory/CGBound.lean`). The generic `X` is not specified here.

-- GAP(N16): `Tensor.dot` and `RNorm.rnorm` of a real tensor are not definitionally the
-- `InnerProductSpace` inner product and norm of `ℝ^[I]`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.LinearAlgebra.CG

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The `Status` of the base file for an outcome of the Theory recurrence.
Proof: not applicable (definition). -/
def statusOf : CGOutcome → SciLeanReborn.LinearAlgebra.Status
  | .converged => .converged
  | .breakdown => .breakdown
  | .maxIter => .maxIter

/-- The vector update of the loop at `ℝ^[I]`: `axpy a x y` is `y + a • x` (`LawfulAxpy.axpy_eq`
and the commutativity of the sum).
Proof: routine. -/
theorem axpy_eq_add_smul (a : ℝ) (x y : ℝ^[I]) : Axpy.axpy a x y = y + a • x := by
  rw [LawfulAxpy.axpy_eq, add_comm]

/-- The loop at `ℝ` is `cgLoopT`, for every operator, preconditioner, threshold, fuel and state (the
buffers `z` and `q` are ignored by the operators): the iterate, the status and the iterations.
Proof: routine (induction on the fuel; `inner_eq_inner_tensor`, `innerNorm_eq_norm_tensor`,
`rle_real`, `axpy_eq_add_smul`; `by_cases` on the three tests and on `fuel = 0`). -/
theorem loop_real (A M : ℝ^[I] → ℝ^[I]) (thr : ℝ) :
    ∀ (fuel its : ℕ) (x r z p q : ℝ^[I]) (rho : ℝ),
      ((Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r) thr fuel its x r z
            p q rho).1,
          (Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r) thr fuel its x r
            z p q rho).2.2.1,
          (Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r) thr fuel its x r
            z p q rho).2.2.2) =
        ((cgLoopT A M thr fuel its x r p rho).1, statusOf (cgLoopT A M thr fuel its x r p rho).2.1,
          (cgLoopT A M thr fuel its x r p rho).2.2)
  | 0, its, x, r, z, p, q, rho => rfl
  | fuel + 1, its, x, r, z, p, q, rho => by
    unfold Impl.LinearAlgebra.CG.loop cgLoopT
    simp only [inner_eq_inner_tensor, re_real, SciLeanReborn.Spec.LinearAlgebra.rle_real,
      Impl.LinearAlgebra.CG.converged, innerNorm_eq_norm_tensor, axpy_eq_add_smul, neg_smul,
      ← sub_eq_add_neg]
    by_cases hd : @inner ℝ _ InnerProductSpace.toInner p (A p) ≤ 0
    · simp only [hd, decide_true, ↓reduceIte, statusOf]
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : ‖r - (rho / @inner ℝ _ InnerProductSpace.toInner p (A p)) • A p‖ ≤ thr
      · simp only [hc, decide_true, ↓reduceIte, statusOf]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hf : fuel = 0
        · simp only [hf, ↓reduceIte, statusOf]
        · simp only [hf, ↓reduceIte]
          by_cases hr : @inner ℝ _ InnerProductSpace.toInner
              (r - (rho / @inner ℝ _ InnerProductSpace.toInner p (A p)) • A p)
              (M (r - (rho / @inner ℝ _ InnerProductSpace.toInner p (A p)) • A p)) ≤ 0
          · simp only [hr, decide_true, ↓reduceIte, statusOf]
          · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact loop_real A M thr fuel _ _ _ _ _ _ _

end SciLeanReborn.Spec.LinearAlgebra.CG

namespace SciLeanReborn.Spec.LinearAlgebra

open NumLean SciLeanReborn.Theory.LinearAlgebra.Krylov

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Conjugate gradients at `ℝ` is `cgT`: for operators that ignore their buffers (the base `cg`),
`cgInPlace` has the iterate, the status, the iterations of `cgT A M b x0 cfg.rtol cfg.atol
cfg.maxIter`, `matvecs` is the iterations plus `2` and `residualNorm` is
`‖b - A x‖` of that iterate, for every operator, preconditioner and data.
Proof: routine (`CG.loop_real`; `inner_eq_inner_tensor`, `innerNorm_eq_norm_tensor`, `rle_real`,
`rmax_real`; `by_cases` on the stopping test and on `ρ₀ ≤ 0`). -/
theorem cg_real (A M : ℝ^[I] → ℝ^[I]) (b x0 : ℝ^[I])
    (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig ℝ) :
    let r := Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => M r)
    let t := cgT A M b x0 cfg.rtol cfg.atol cfg.maxIter
    r.x = t.1 ∧ r.status = CG.statusOf t.2.1 ∧ r.iterations = t.2.2 ∧ r.matvecs = t.2.2 + 2 ∧
      r.residualNorm = ‖b - A t.1‖ := by
  intro r t
  simp only [r, t, Impl.LinearAlgebra.cgInPlace, cgT, Impl.LinearAlgebra.CG.threshold,
    cgThresholdT, Impl.LinearAlgebra.CG.converged, innerNorm_eq_norm_tensor, rle_real, rmax_real]
  by_cases h0 : ‖b - A x0‖ ≤ max (cfg.rtol * ‖b‖) cfg.atol
  · simp [h0, CG.statusOf]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, inner_eq_inner_tensor, re_real]
    by_cases hr : @inner ℝ _ InnerProductSpace.toInner (b - A x0) (M (b - A x0)) ≤ 0
    · simp [hr, CG.statusOf]
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h := CG.loop_real A M (max (cfg.rtol * ‖b‖) cfg.atol)
        cfg.maxIter 0 x0 (b - A x0) (M (b - A x0))
        (M (b - A x0)) (A x0)
        (@inner ℝ _ InnerProductSpace.toInner (b - A x0) (M (b - A x0)))
      generalize Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r)
        (max (cfg.rtol * ‖b‖) cfg.atol) cfg.maxIter 0 x0
        (b - A x0) (M (b - A x0)) (M (b - A x0)) (A x0)
        (@inner ℝ _ InnerProductSpace.toInner (b - A x0) (M (b - A x0))) = a at h ⊢
      generalize cgLoopT A M (max (cfg.rtol * ‖b‖) cfg.atol)
        cfg.maxIter 0 x0 (b - A x0)
        (M (b - A x0)) (@inner ℝ _ InnerProductSpace.toInner (b - A x0) (M (b - A x0))) = t at h ⊢
      obtain ⟨a1, a2, a3, a4⟩ := a
      obtain ⟨t1, t2, t3⟩ := t
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      simp [CG.statusOf]

/-- **CG is optimal in the energy norm** at `ℝ` (the statement of the base `cg_minimizes`, with
`cg (K := ℝ) A b x0 cfg` unfolded to
`cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r)`): for a symmetric
positive definite `A` with `A x⋆ = b`, the returned `x` lies in `x₀ + K_k(A, r₀)` with
`k = iterations` and `r₀ = b - A x₀`, and minimizes `‖y - x⋆‖_A` over it. GAP(N16): `hpos` is stated
with NumLean's `Tensor.dot` as the inner product, `IsSymmetric` and `energyNorm` use that of
`InnerProductSpace`.
Proof: routine (`cg_real` with `M = id`: the result is `cgT`; `dot_eq_inner_tensor` turns `hpos`
into the `InnerProductSpace` form; then `cgT_galerkin` and `cgT_minimizes`). -/
theorem cg_minimizes (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 xstar : ℝ^[I]) (hstar : A xstar = b)
    (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig ℝ) (r : SciLeanReborn.LinearAlgebra.Result ℝ (ℝ^[I]))
    (hr : Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r) = r) :
    r.x - x0 ∈ SciLeanReborn.LinearAlgebra.krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ SciLeanReborn.LinearAlgebra.krylov A (b - A x0) r.iterations,
        SciLeanReborn.LinearAlgebra.energyNorm A (r.x - xstar) ≤
          SciLeanReborn.LinearAlgebra.energyNorm A (x0 + y - xstar) := by
  have hpos' : ∀ x : ℝ^[I], x ≠ 0 → 0 < @inner ℝ _ InnerProductSpace.toInner x (A x) :=
    fun x hx => by rw [← dot_eq_inner_tensor]; exact hpos x hx
  have h := cg_real (⇑A) id b x0 cfg
  simp only [id] at h
  rw [hr] at h
  obtain ⟨hx, -, hi, -, -⟩ := h
  rw [hx, hi]
  exact ⟨(cgT_galerkin hA hpos' _ _ _).1, cgT_minimizes hA hpos' xstar hstar _ _ _⟩

/-- `ℝ^[I]` is finite dimensional of dimension `nI`, through `Tensor.finvecEquiv` (NumLean has no
global `Module.Finite` instance for tensors). A local instance of the proofs below.
Proof: routine (`Module.Finite.equiv`, `LinearEquiv.finrank_eq`). -/
theorem finrank_tensor_real : Module.finrank ℝ (ℝ^[I]) = nI := by
  rw [LinearEquiv.finrank_eq (Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ))]
  simp

/-- **Finite termination of CG** at `ℝ` (the statement of the base `cg_finite_termination`, with
`cg (K := ℝ) A b x0 cfg` unfolded to
`cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r)`): for a symmetric
positive definite `A`, with `rtol = atol = 0` and an iteration limit of at least `n = nI`
the run converges in at most `n` iterations to the exact
solution. GAP(N16): `hpos` is stated with NumLean's `Tensor.dot` as the inner product.
Proof: routine (`cg_real` with `M = id`; `dot_eq_inner_tensor` turns `hpos` into the
`InnerProductSpace` form; `FiniteDimensional ℝ ℝ^[I]` with `finrank = nI` through
`Tensor.finvecEquiv`; then `cgT_finite_termination`). -/
theorem cg_finite_termination (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 : ℝ^[I])
    (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig ℝ)
    (hrtol : cfg.rtol = 0) (hatol : cfg.atol = 0) (hmax : nI ≤ cfg.maxIter)
    (r : SciLeanReborn.LinearAlgebra.Result ℝ (ℝ^[I]))
    (hr : Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r) = r) :
    r.status = .converged ∧ r.iterations ≤ nI ∧ A r.x = b := by
  have : FiniteDimensional ℝ (ℝ^[I]) :=
    Module.Finite.equiv (Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).symm
  have hpos' : ∀ x : ℝ^[I], x ≠ 0 → 0 < @inner ℝ _ InnerProductSpace.toInner x (A x) :=
    fun x hx => by rw [← dot_eq_inner_tensor]; exact hpos x hx
  have hn : Module.finrank ℝ (ℝ^[I]) ≤ cfg.maxIter := by
    rw [finrank_tensor_real]
    exact hmax
  have h := cg_real (⇑A) id b x0 cfg
  simp only [id] at h
  rw [hr] at h
  obtain ⟨hx, hs, hi, -, -⟩ := h
  rw [hrtol, hatol] at hi hs hx
  have hf := cgT_finite_termination (A := A) (b := b) (x₀ := x0) hA hpos' _ hn
  rw [hs, hi, hx]
  refine ⟨?_, ?_, hf.2.2⟩
  · rw [hf.1]; rfl
  · exact hf.2.1.trans finrank_tensor_real.le

/-- **The condition-number bound of CG** at `ℝ` (the statement of the base `cg_error_le`, with
`cg (K := ℝ) A b x0 cfg` unfolded to
`cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r)`): if
`μ ‖x‖² ≤ ⟪x, A x⟫ ≤ L ‖x‖²` with `0 < μ` and `A` symmetric, `A x⋆ = b` and `κ = L / μ`, then
`‖x - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ ‖x₀ - x⋆‖_A` for `k = iterations`. GAP(N16): `hlow` and
`hup` are stated with NumLean's `Tensor.dot` as the inner product.
Proof: routine (`cg_real` with `M = id`; `dot_eq_inner_tensor` turns `hlow`, `hup` into the
`InnerProductSpace` form; `FiniteDimensional ℝ ℝ^[I]` through `Tensor.finvecEquiv`; then
`cgT_error_le`). -/
theorem cg_error_le (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2)
    (b x0 xstar : ℝ^[I]) (hstar : A xstar = b) (cfg : SciLeanReborn.LinearAlgebra.KrylovConfig ℝ)
    (r : SciLeanReborn.LinearAlgebra.Result ℝ (ℝ^[I]))
    (hr : Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r) = r) :
    SciLeanReborn.LinearAlgebra.energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        SciLeanReborn.LinearAlgebra.energyNorm A (x0 - xstar) := by
  have : FiniteDimensional ℝ (ℝ^[I]) :=
    Module.Finite.equiv (Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).symm
  have hlow' : ∀ x : ℝ^[I], μ * ‖x‖ ^ 2 ≤ @inner ℝ _ InnerProductSpace.toInner x (A x) :=
    fun x => by rw [← dot_eq_inner_tensor]; exact hlow x
  have hup' : ∀ x : ℝ^[I], @inner ℝ _ InnerProductSpace.toInner x (A x) ≤ L * ‖x‖ ^ 2 :=
    fun x => by rw [← dot_eq_inner_tensor]; exact hup x
  have h := cg_real (⇑A) id b x0 cfg
  simp only [id] at h
  rw [hr] at h
  obtain ⟨hx, -, hi, -, -⟩ := h
  rw [hx, hi]
  exact cgT_error_le hA hμ hlow' hup' b x0 xstar hstar _ _ _

end SciLeanReborn.Spec.LinearAlgebra
