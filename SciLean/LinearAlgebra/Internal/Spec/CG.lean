/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Impl.CG
public import SciLean.LinearAlgebra.Internal.Theory.CG
public import SciLean.LinearAlgebra.Internal.Theory.CGBound
public import SciLean.LinearAlgebra.Internal.Spec.L2
public import SciLean.LinearAlgebra.Internal.Spec.Norm
public import SciLean.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: conjugate gradients at `ℝ` is the Theory recurrence, on a generic state type

`Impl.LinearAlgebra.cgInPlace` at `K := ℝ` on a state type `{X} [NormedAddCommGroup X] [NormedSpace
ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]`,
with operators that ignore their buffers (the base `cg`), computes `cgT` of `Theory/CG.lean` on the
inner product space `E := WithLp 2 X` (the scoped instances of `NumLean.AdjointSpace`; the transport
lemmas are in `Spec/L2.lean`), for the operators `L2.lift A` and `L2.lift M`, with no hypothesis on
`A`, `M` or the data:

* `CG.loop_real`: `CG.loop` read through `WithLp.toLp` is `cgLoopT` (induction on the fuel;
  `inner_toLp`, `norm_toLp`, `rnorm_eq_norm₂`, `LawfulAxpy.axpy_eq`);
* `cg_real`: the iterate (through `WithLp.ofLp`), the status (through `CG.statusOf`), the
  iterations and `matvecs` of `cgInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r)` are those of
  `cgT (lift A) (lift M) (toLp b) (toLp x0) cfg.rtol cfg.atol cfg.maxIter`, and `residualNorm` is
  `norm₂ ℝ (b - A x)`.

The base theorems at `X` follow from `cg_real` with `M = fun v => v` and the Theory results at
`WithLp 2 X` for `L2.liftLin A` (symmetric by `L2.liftLin_isSymmetric`), read back on `X` by
`L2.mem_krylov_lift` and `L2.energyNorm_lift` (definitional): `cg_minimizes` (`cgT_galerkin`,
`cgT_minimizes`), `cg_finite_termination` (`cgT_finite_termination`, `L2.finrank_withLp`) and
`cg_error_le` (`cgT_error_le` of `Theory/CGBound.lean`). `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`
are instances (`SciLeanTests/LinearAlgebraGeneral.lean`).
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.CG

open NumLean SciLean.Theory.LinearAlgebra.Krylov SciLean.Spec.LinearAlgebra.L2
open scoped NumLean.AdjointSpace

/-- The `Status` of the base file for an outcome of the Theory recurrence.
Proof: not applicable (definition). -/
def statusOf : CGOutcome → SciLean.LinearAlgebra.Status
  | .converged => .converged
  | .breakdown => .breakdown
  | .maxIter => .maxIter

section Tensor

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The vector update at `ℝ^[I]`: `axpy a x y` is `y + a • x` (`LawfulAxpy.axpy_eq` and the
commutativity of the sum). Used by the Arnoldi, Lanczos and GMRES Specs.
Proof: routine. -/
theorem axpy_eq_add_smul (a : ℝ) (x y : ℝ^[I]) : Axpy.axpy a x y = y + a • x := by
  rw [LawfulAxpy.axpy_eq, add_comm]

end Tensor

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

omit [Inner ℝ X] [AdjointSpace ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] in
/-- The vector update at a generic `X`: `axpy a x y` is `y + a • x`.
Proof: routine (`LawfulAxpy.axpy_eq`, `add_comm`). -/
theorem axpy_eq_add_smul' (a : ℝ) (x y : X) : Axpy.axpy a x y = y + a • x := by
  rw [LawfulAxpy.axpy_eq, add_comm]

/-- The loop at `ℝ` on `X` is `cgLoopT` on `WithLp 2 X`, for every operator, preconditioner,
threshold, fuel and state (the buffers `z` and `q` are ignored by the operators): the iterate
(through `toLp`), the status and the iterations.
Proof: routine (induction on the fuel; the Theory side read on `X` by `lift_toLp`, `inner_toLp`,
`norm_toLp` and `WithLp.toLp_add`/`toLp_sub`/`toLp_smul`, the Impl side by
`rnorm_eq_norm₂`, `re_real`, `axpy_eq_add_smul'`; `by_cases` on the three tests
and on `fuel = 0`). -/
theorem loop_real (A M : X → X) (thr : ℝ) :
    ∀ (fuel its : ℕ) (x r z p q : X) (rho rn curv : ℝ),
      (WithLp.toLp 2 (Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r) thr
            fuel its x r z p q rho rn curv).1,
          (Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r) thr fuel its x r
            z p q rho rn curv).2.2.1,
          (Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r) thr fuel its x r
            z p q rho rn curv).2.2.2) =
        ((cgLoopT (lift A) (lift M) thr fuel its (WithLp.toLp 2 x) (WithLp.toLp 2 r)
            (WithLp.toLp 2 p) rho).1,
          statusOf (cgLoopT (lift A) (lift M) thr fuel its (WithLp.toLp 2 x) (WithLp.toLp 2 r)
            (WithLp.toLp 2 p) rho).2.1,
          (cgLoopT (lift A) (lift M) thr fuel its (WithLp.toLp 2 x) (WithLp.toLp 2 r)
            (WithLp.toLp 2 p) rho).2.2)
  | 0, its, x, r, z, p, q, rho, rn, curv => rfl
  | fuel + 1, its, x, r, z, p, q, rho, rn, curv => by
    unfold Impl.LinearAlgebra.CG.loop cgLoopT
    simp only [lift_toLp, inner_toLp, ← WithLp.toLp_smul, ← WithLp.toLp_add, ← WithLp.toLp_sub,
      norm_toLp, re_real, machineEps_real, zero_mul,
      Impl.LinearAlgebra.CG.converged, LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ),
      axpy_eq_add_smul', neg_smul,
      ← sub_eq_add_neg]
    by_cases hd : inner ℝ p (A p) ≤ 0
    · simp only [hd, ↓reduceIte, statusOf]
    · simp only [hd, ↓reduceIte]
      by_cases hc : norm₂ ℝ (r - (rho / inner ℝ p (A p)) • A p) ≤ thr
      · simp only [hc, decide_true, ↓reduceIte, statusOf]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hf : fuel = 0
        · simp only [hf, ↓reduceIte, statusOf]
        · simp only [hf, ↓reduceIte]
          by_cases hr : inner ℝ (r - (rho / inner ℝ p (A p)) • A p)
              (M (r - (rho / inner ℝ p (A p)) • A p)) ≤ 0
          · simp only [hr, ↓reduceIte, statusOf]
          · simp only [hr, ↓reduceIte]
            exact loop_real A M thr fuel _ _ _ _ _ _ _ _ _

end SciLean.Spec.LinearAlgebra.CG

namespace SciLean.Spec.LinearAlgebra

open NumLean SciLean.Theory.LinearAlgebra.Krylov SciLean.Spec.LinearAlgebra.L2
open scoped NumLean.AdjointSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X]

/-- Conjugate gradients at `ℝ` on `X` is `cgT` on `WithLp 2 X`: for operators that ignore their
buffers (the base `cg`), `cgInPlace` has the iterate (through `WithLp.ofLp`), the status, the
iterations of `cgT (lift A) (lift M) (toLp b) (toLp x0) cfg.rtol cfg.atol cfg.maxIter`,
`matvecs` is the iterations plus `2` and `residualNorm` is `norm₂ ℝ (b - A x)` of that iterate,
for every operator, preconditioner and data.
Proof: routine (`CG.loop_real`; `lift_toLp`, `inner_toLp`, `norm_toLp`, `rnorm_eq_norm₂`,
`max_real`; `by_cases` on the stopping test and on `ρ₀ ≤ 0`). -/
theorem cg_real (A M : X → X) (b x0 : X) (cfg : SciLean.LinearAlgebra.KrylovConfig ℝ) :
    let r := Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => M r)
    let t := cgT (lift A) (lift M) (WithLp.toLp 2 b) (WithLp.toLp 2 x0) cfg.rtol cfg.atol
      cfg.maxIter
    r.x = WithLp.ofLp t.1 ∧ r.status = CG.statusOf t.2.1 ∧ r.iterations = t.2.2 ∧
      r.matvecs = t.2.2 + 2 ∧ r.residualNorm = norm₂ ℝ (b - A (WithLp.ofLp t.1)) := by
  intro r t
  simp only [r, t, Impl.LinearAlgebra.cgInPlace, cgT, Impl.LinearAlgebra.CG.threshold,
    cgThresholdT, Impl.LinearAlgebra.CG.converged,
    LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ), max_real,
    lift_toLp, inner_toLp, ← WithLp.toLp_sub, norm_toLp, re_real, machineEps_real, zero_mul]
  by_cases h0 : norm₂ ℝ (b - A x0) ≤ max (cfg.rtol * norm₂ ℝ b) cfg.atol
  · simp [h0, CG.statusOf]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : inner ℝ (b - A x0) (M (b - A x0)) ≤ 0
    · simp [hr, CG.statusOf]
    · simp only [hr, ↓reduceIte]
      have h := CG.loop_real A M (max (cfg.rtol * norm₂ ℝ b) cfg.atol)
        cfg.maxIter 0 x0 (b - A x0) (M (b - A x0)) (M (b - A x0)) (A x0)
        (inner ℝ (b - A x0) (M (b - A x0))) (norm₂ ℝ (b - A x0)) 0
      generalize Impl.LinearAlgebra.CG.loop (K := ℝ) (fun x _ => A x) (fun r _ => M r)
        (max (cfg.rtol * norm₂ ℝ b) cfg.atol) cfg.maxIter 0 x0
        (b - A x0) (M (b - A x0)) (M (b - A x0)) (A x0)
        (inner ℝ (b - A x0) (M (b - A x0))) (norm₂ ℝ (b - A x0)) 0 = a at h ⊢
      generalize cgLoopT (lift A) (lift M) (max (cfg.rtol * norm₂ ℝ b) cfg.atol)
        cfg.maxIter 0 (WithLp.toLp 2 x0) (WithLp.toLp 2 (b - A x0))
        (WithLp.toLp 2 (M (b - A x0))) (inner ℝ (b - A x0) (M (b - A x0))) = t at h ⊢
      obtain ⟨a1, a2, a3, a4⟩ := a
      obtain ⟨t1, t2, t3⟩ := t
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      simp [CG.statusOf]

omit [Axpy ℝ X] [LawfulAxpy ℝ X]
  [RNorm X ℝ] [LawfulRNormInner ℝ X] in
/-- The facts of the Theory at `WithLp 2 X` that the base theorems need, for a symmetric positive
definite `A` on `X`: `liftLin A` is symmetric and positive definite, and `A x⋆ = b` lifts.
Proof: routine (`liftLin_isSymmetric`; `inner_toLp` and `WithLp.ofLp_eq_zero` are definitional
readings). -/
theorem cg_lift_facts (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) :
    (liftLin A).IsSymmetric ∧
      ∀ y : WithLp 2 X, y ≠ 0 → 0 < inner ℝ y (liftLin A y) := by
  refine ⟨liftLin_isSymmetric A hA, fun y hy => hpos (WithLp.ofLp y) ?_⟩
  intro h0
  apply hy
  rw [← WithLp.toLp_ofLp 2 y, h0]
  rfl

/-- **CG is optimal in the energy norm** at `ℝ` on `X` (the statement of the base `cg_minimizes`,
with `cg (K := ℝ) A b x0 cfg` unfolded to
`cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r)`): for a symmetric positive
definite `A` with `A x⋆ = b`, the returned `x` lies in `x₀ + K_k(A, r₀)` with `k = iterations` and
`r₀ = b - A x₀`, and minimizes `‖y - x⋆‖_A` over it.
Proof: routine (`cg_real` with `M = fun v => v`: the result is `cgT` on `WithLp 2 X`; there
`cgT_galerkin` and `cgT_minimizes` for `liftLin A` (`cg_lift_facts`), read back on `X` by
`mem_krylov_lift` and `energyNorm_lift`). -/
theorem cg_minimizes (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v))
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 xstar : X) (hstar : A xstar = b)
    (cfg : SciLean.LinearAlgebra.KrylovConfig ℝ)
    (r : SciLean.LinearAlgebra.Result ℝ X)
    (hr : Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r) = r) :
    r.x - x0 ∈ SciLean.LinearAlgebra.krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ SciLean.LinearAlgebra.krylov A (b - A x0) r.iterations,
        SciLean.LinearAlgebra.energyNorm A (r.x - xstar) ≤
          SciLean.LinearAlgebra.energyNorm A (x0 + y - xstar) := by
  obtain ⟨hsym, hposW⟩ := cg_lift_facts A hA hpos
  have hxs : liftLin A (WithLp.toLp 2 xstar) = WithLp.toLp 2 b := by
    show WithLp.toLp 2 (A xstar) = WithLp.toLp 2 b
    rw [hstar]
  have h := cg_real (⇑A) (fun v => v) b x0 cfg
  simp only [lift_id, ← coe_liftLin] at h
  rw [hr] at h
  obtain ⟨hx, -, hi, -, -⟩ := h
  rw [hx, hi]
  obtain ⟨hmem, -⟩ := cgT_galerkin (A := liftLin A) (b := WithLp.toLp 2 b)
    (x₀ := WithLp.toLp 2 x0) hsym hposW cfg.rtol cfg.atol cfg.maxIter
  have hmin := cgT_minimizes (A := liftLin A) (b := WithLp.toLp 2 b) (x₀ := WithLp.toLp 2 x0)
    hsym hposW (WithLp.toLp 2 xstar) hxs cfg.rtol cfg.atol cfg.maxIter
  refine ⟨(mem_krylov_lift (⇑A) (b - A x0) _ _).mp hmem, fun y hy => ?_⟩
  exact hmin (WithLp.toLp 2 y) ((mem_krylov_lift (⇑A) (b - A x0) y _).mpr hy)

/-- **Finite termination of CG** at `ℝ` on a finite dimensional `X` (the statement of the base
`cg_finite_termination`, with `cg (K := ℝ) A b x0 cfg` unfolded to
`cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r)`): for a symmetric positive definite
`A`, with `rtol = atol = 0` and an iteration limit of at least `n = finrank ℝ X`, the run converges
in at most `n` iterations to the exact solution.
Proof: routine (`cg_real` with `M = fun v => v`; `cgT_finite_termination` for `liftLin A` on
`WithLp 2 X`, of dimension `finrank ℝ X` (`finrank_withLp`); `A x = b` read back by `ofLp`). -/
theorem cg_finite_termination [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x))
    (b x0 : X) (cfg : SciLean.LinearAlgebra.KrylovConfig ℝ) (hrtol : cfg.rtol = 0)
    (hatol : cfg.atol = 0) (hmax : Module.finrank ℝ X ≤ cfg.maxIter)
    (r : SciLean.LinearAlgebra.Result ℝ X)
    (hr : Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r) = r) :
    r.status = .converged ∧ r.iterations ≤ Module.finrank ℝ X ∧ A r.x = b := by
  obtain ⟨hsym, hposW⟩ := cg_lift_facts A hA hpos
  have hn : Module.finrank ℝ (WithLp 2 X) ≤ cfg.maxIter := by
    rw [finrank_withLp]
    exact hmax
  have h := cg_real (⇑A) (fun v => v) b x0 cfg
  simp only [lift_id, ← coe_liftLin] at h
  rw [hr] at h
  obtain ⟨hx, hs, hi, -, -⟩ := h
  rw [hrtol, hatol] at hi hs hx
  have hf := cgT_finite_termination (A := liftLin A) (b := WithLp.toLp 2 b)
    (x₀ := WithLp.toLp 2 x0) hsym hposW _ hn
  rw [hs, hi, hx]
  refine ⟨?_, ?_, congrArg WithLp.ofLp hf.2.2⟩
  · rw [hf.1]; rfl
  · exact hf.2.1.trans finrank_withLp.le

/-- **The condition-number bound of CG** at `ℝ` on a finite dimensional `X` (the statement of the
base `cg_error_le`, with `cg (K := ℝ) A b x0 cfg` unfolded to
`cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r)`): if
`μ ‖x‖₂² ≤ ⟪x, A x⟫ ≤ L ‖x‖₂²` with `0 < μ` and `A` symmetric, `A x⋆ = b` and `κ = L / μ`, then
`‖x - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ ‖x₀ - x⋆‖_A` for `k = iterations`.
Proof: routine (`cg_real` with `M = fun v => v`; `cgT_error_le` for `liftLin A` on `WithLp 2 X`,
whose squared norm is `‖·‖₂²` (`norm_toLp_sq_eq_rnormSq`), read back by `energyNorm_lift`). -/
theorem cg_error_le [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X)
    (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * ‖x‖₂² ≤ inner ℝ x (A x))
    (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖₂²) (b x0 xstar : X) (hstar : A xstar = b)
    (cfg : SciLean.LinearAlgebra.KrylovConfig ℝ)
    (r : SciLean.LinearAlgebra.Result ℝ X)
    (hr : Impl.LinearAlgebra.cgInPlace (K := ℝ) (fun x _ => A x) b x0 cfg (fun r _ => r) = r) :
    SciLean.LinearAlgebra.energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        SciLean.LinearAlgebra.energyNorm A (x0 - xstar) := by
  have hsym := liftLin_isSymmetric A hA
  have hxs : liftLin A (WithLp.toLp 2 xstar) = WithLp.toLp 2 b := by
    show WithLp.toLp 2 (A xstar) = WithLp.toLp 2 b
    rw [hstar]
  have hlowW : ∀ w : WithLp 2 X, μ * ‖w‖ ^ 2 ≤ inner ℝ w (liftLin A w) :=
    fun w => (norm_toLp_sq_eq_rnormSq (WithLp.ofLp w)).symm ▸ hlow (WithLp.ofLp w)
  have hupW : ∀ w : WithLp 2 X, inner ℝ w (liftLin A w) ≤ L * ‖w‖ ^ 2 :=
    fun w => (norm_toLp_sq_eq_rnormSq (WithLp.ofLp w)).symm ▸ hup (WithLp.ofLp w)
  have h := cg_real (⇑A) (fun v => v) b x0 cfg
  simp only [lift_id, ← coe_liftLin] at h
  rw [hr] at h
  obtain ⟨hx, -, hi, -, -⟩ := h
  rw [hx, hi]
  exact cgT_error_le hsym hμ hlowW hupW (WithLp.toLp 2 b) (WithLp.toLp 2 x0) (WithLp.toLp 2 xstar)
    hxs _ _ _

end SciLean.Spec.LinearAlgebra
