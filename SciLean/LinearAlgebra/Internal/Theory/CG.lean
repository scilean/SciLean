/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.LinearAlgebra.Internal.Theory.Krylov
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Theory: preconditioned conjugate gradients as a recurrence

Mathlib only: no NumLean, no `Impl`. The functions of `Impl/CG.lean` (`CG.threshold`, `CG.loop`,
`cgInPlace`) mirrored on an abstract real inner product space `E` with an operator and a
preconditioner `A M : E → E`, formula by formula: `inner ℝ` where the Impl has `Tensor.dot`, `‖·‖`
for `‖·‖₂`, `max` for `ROps.max`, and the decisions of Mathlib's `≤`. The buffers (`z`, `q`) do not
exist here: an in-place operator that ignores its buffer is a function `E → E`, which is the case
of the base `cg`.

* `CGOutcome` is the status of the run, as `Status` of the base file (which lives over NumLean):
  `converged`, `breakdown`, `maxIter`.
* `cgLoopT A M thr fuel its x r p ρ` is the loop over the iterations, with `fuel` iterations left:
  `q = A p`, `δ = ⟪p, q⟫`, breakdown if `δ ≤ 0` (the iteration is counted, `x` is unchanged),
  `α = ρ / δ`, `x ← x + α p`, `r ← r - α q`, the iteration is counted, the stopping test
  `‖r‖ ≤ thr` (`converged`), the budget (`maxIter`, before any application of `M`), `z = M r`,
  `ρ' = ⟪r, z⟫`, breakdown if `ρ' ≤ 0`, `p ← z + (ρ' / ρ) p`. Returns `x`, the outcome and the
  number of iterations.
* `cgT A M b x₀ rtol atol maxIt` is `r₀ = b - A x₀`, the stopping test for `x₀`, `z₀ = M r₀`,
  `ρ₀ = ⟪r₀, z₀⟫`, breakdown if `ρ₀ ≤ 0`, `p₀ = z₀` and the loop with `maxIt` iterations.

The stopping test always comes before a breakdown test, for `x₀` and after each update.

For a linear, symmetric, positive definite `A` and `M = id`, the section on the CG invariant
proves the Galerkin condition for every outcome (`CGInv`, `cgInv_init`, `CGInv.update`,
`CGInv.step`, `cgLoopT_galerkin`, `cgT_galerkin`), that there is no breakdown with a nonnegative
threshold (`CGInv.delta_pos`, `cgT_ne_breakdown`) and that the Krylov spaces grow strictly while
the residual is nonzero (`CGResInv.krylov_lt`), and that the result minimizes the energy norm of
the error over `x₀ + Kₖ` (`energyNorm_le_add_of_orth`, `cgT_minimizes`), and, in finite dimension
`n` with the threshold `0` and `n ≤ maxIt`, converges in at most `n` iterations to a solution
(`cgLoopT_finite`, `cgT_finite_termination`).
-/

@[expose] public section

namespace SciLean.Theory.LinearAlgebra.Krylov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The outcome of a CG run: the stopping test passed (`converged`), a denominator `δ`, `ρ₀` or
`ρ'` was not positive (`breakdown`), or the iteration budget ran out (`maxIter`). It is `Status` of
the base file, which Theory cannot use.
Proof: not applicable (definition). -/
inductive CGOutcome where
  /-- The stopping test passed. -/
  | converged
  /-- One of `δ`, `ρ₀`, `ρ'` was `≤ 0`. -/
  | breakdown
  /-- The budget of iterations was used up without passing the stopping test. -/
  | maxIter
  deriving DecidableEq

/-- The mirror of `Impl.LinearAlgebra.CG.threshold`: `max (rtol * ‖b‖) atol`.
Proof: not applicable (definition). -/
noncomputable def cgThresholdT (b : E) (rtol atol : ℝ) : ℝ := max (rtol * ‖b‖) atol

/-- The mirror of `Impl.LinearAlgebra.CG.loop`, with `fuel` iterations left, the iteration count
`its`, the iterate `x`, the residual `r`, the direction `p` and `ρ = ⟪r, z⟫`. Returns `x`, the
outcome and the number of iterations, the one that broke down included; with no fuel left the
outcome is `maxIter`.
Proof: not applicable (definition). -/
noncomputable def cgLoopT (A M : E → E) (thr : ℝ) :
    (fuel its : ℕ) → E → E → E → ℝ → E × CGOutcome × ℕ
  | 0, its, x, _, _, _ => (x, .maxIter, its)
  | fuel + 1, its, x, r, p, rho =>
    let q : E := A p
    let delta : ℝ := inner ℝ p q
    if delta ≤ 0 then (x, .breakdown, its + 1)
    else
      let alpha : ℝ := rho / delta
      let x : E := x + alpha • p
      let r : E := r - alpha • q
      let its := its + 1
      if ‖r‖ ≤ thr then (x, .converged, its)
      else if fuel = 0 then (x, .maxIter, its)
      else
        let z : E := M r
        let rho' : ℝ := inner ℝ r z
        if rho' ≤ 0 then (x, .breakdown, its)
        else cgLoopT A M thr fuel its x r (z + (rho' / rho) • p) rho'

/-- The mirror of `Impl.LinearAlgebra.cgInPlace` for operators that ignore their buffers:
`r₀ = b - A x₀`; `converged` with `0` iterations if `‖r₀‖ ≤ thr`; otherwise `z₀ = M r₀`,
`ρ₀ = ⟪r₀, z₀⟫` (`breakdown` with `0` iterations if `ρ₀ ≤ 0`), `p₀ = z₀` and `cgLoopT` with `maxIt`
iterations. Returns `x`, the outcome and the number of iterations.
Proof: not applicable (definition). -/
noncomputable def cgT (A M : E → E) (b x₀ : E) (rtol atol : ℝ) (maxIt : ℕ) :
    E × CGOutcome × ℕ :=
  let thr : ℝ := cgThresholdT b rtol atol
  let r : E := b - A x₀
  if ‖r‖ ≤ thr then (x₀, .converged, 0)
  else
    let z : E := M r
    let rho : ℝ := inner ℝ r z
    if rho ≤ 0 then (x₀, .breakdown, 0)
    else cgLoopT A M thr maxIt 0 x₀ r z rho

/-! ## The CG invariant without preconditioner

For a linear, symmetric and positive definite `A` (`A.IsSymmetric` and `0 < ⟪x, A x⟫` for
`x ≠ 0`) and `M = id`, with `r₀ = b - A x₀` and `Kⱼ = krylov A r₀ j`. The state after `j`
iterations satisfies `CGInv`: the residual is `r = b - A x`, `x - x₀ ∈ Kⱼ`, `r ∈ Kⱼ₊₁` is
orthogonal to `Kⱼ` (the Galerkin condition), `Kⱼ₊₁ ≤ Kⱼ ⊔ span {r}`, the direction `p ∈ Kⱼ₊₁` has
`p - r ∈ Kⱼ` and is `A`-conjugate to `Kⱼ`, and `ρ = ⟪r, r⟫`. Only subspaces are used: the state
holds the current vectors only. `CGResInv` is the part about `x` and `r`, which holds already after
the update `x + α p`, `r - α A p` of an iteration (`CGInv.update`), before the new direction;
`CGInv.step` adds the direction `p' = r' + (ρ' / ρ) p`.

`cgT_galerkin`: every outcome of `cgT A id` returns an `x` with `x - x₀ ∈ Kₖ` and
`b - A x ⊥ Kₖ`, for its iteration count `k`. `cgT_ne_breakdown`: with a nonnegative threshold
there is no breakdown. `CGResInv.krylov_lt`: the Krylov spaces grow strictly while `r ≠ 0`. -/

open SciLean.LinearAlgebra (krylov krylov_zero krylov_mono krylov_succ mem_krylov_self
  mem_krylov_iterate map_mem_krylov_succ energyNorm)

/-- An inner product `⟪v, ·⟫` that vanishes on `K` and at `w` vanishes on `K ⊔ span {w}`.
Proof: routine (`Submodule.mem_sup`, `Submodule.mem_span_singleton`). -/
theorem inner_eq_zero_of_mem_sup_span {K : Submodule ℝ E} {v w y : E}
    (hK : ∀ u ∈ K, inner ℝ v u = 0) (hw : inner ℝ v w = 0)
    (hy : y ∈ K ⊔ Submodule.span ℝ {w}) : inner ℝ v y = 0 := by
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [inner_add_right, real_inner_smul_right, hK u hu, hw]
  ring

/-- If `p - r ∈ K`, then `K ⊔ span {r} ≤ K ⊔ span {p}`.
Proof: routine (`r = p - (p - r)`). -/
theorem sup_span_le_of_sub_mem {K : Submodule ℝ E} {r p : E} (h : p - r ∈ K) :
    K ⊔ Submodule.span ℝ {r} ≤ K ⊔ Submodule.span ℝ {p} := by
  refine sup_le le_sup_left ?_
  rw [Submodule.span_singleton_le_iff_mem]
  have hp : p ∈ K ⊔ Submodule.span ℝ {p} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
  have hr : r = p - (p - r) := by abel
  rw [hr]
  exact Submodule.sub_mem _ hp (Submodule.mem_sup_left h)

variable (A : E →ₗ[ℝ] E) (b x₀ : E)

/-- The Galerkin condition after `k` iterations: `x - x₀ ∈ Kₖ` and `b - A x ⊥ Kₖ`, for
`Kₖ = krylov A (b - A x₀) k`.
Proof: not applicable (definition). -/
def CGGalerkin (k : ℕ) (x : E) : Prop :=
  x - x₀ ∈ krylov (⇑A) (b - A x₀) k ∧ ∀ y ∈ krylov (⇑A) (b - A x₀) k, inner ℝ (b - A x) y = 0

/-- The part of the CG invariant about the iterate `x` and the residual `r` after `j` iterations
(`Kⱼ = krylov A (b - A x₀) j`): `r = b - A x`, `x - x₀ ∈ Kⱼ`, `r ∈ Kⱼ₊₁`,
`Kⱼ₊₁ ≤ Kⱼ ⊔ span {r}` and `r ⊥ Kⱼ`.
Proof: not applicable (definition). -/
structure CGResInv (j : ℕ) (x r : E) : Prop where
  /-- The recurrence residual is the true residual. -/
  res : r = b - A x
  /-- `x - x₀ ∈ Kⱼ`. -/
  sol_mem : x - x₀ ∈ krylov (⇑A) (b - A x₀) j
  /-- `r ∈ Kⱼ₊₁`. -/
  res_mem : r ∈ krylov (⇑A) (b - A x₀) (j + 1)
  /-- `Kⱼ₊₁ ≤ Kⱼ ⊔ span {r}`. -/
  krylov_le : krylov (⇑A) (b - A x₀) (j + 1) ≤
    krylov (⇑A) (b - A x₀) j ⊔ Submodule.span ℝ {r}
  /-- The Galerkin condition `r ⊥ Kⱼ`. -/
  res_orth : ∀ y ∈ krylov (⇑A) (b - A x₀) j, inner ℝ r y = 0

/-- The CG invariant of the state `(x, r, p, ρ)` after `j` iterations without preconditioner:
`CGResInv`, and the direction `p ∈ Kⱼ₊₁` with `p - r ∈ Kⱼ` and `⟪p, A y⟫ = 0` on `Kⱼ`, and
`ρ = ⟪r, r⟫`.
Proof: not applicable (definition). -/
structure CGInv (j : ℕ) (x r p : E) (ρ : ℝ) : Prop extends CGResInv A b x₀ j x r where
  /-- `p ∈ Kⱼ₊₁`. -/
  dir_mem : p ∈ krylov (⇑A) (b - A x₀) (j + 1)
  /-- `p - r ∈ Kⱼ`. -/
  dir_sub_mem : p - r ∈ krylov (⇑A) (b - A x₀) j
  /-- `p` is `A`-conjugate to `Kⱼ`. -/
  dir_conj : ∀ y ∈ krylov (⇑A) (b - A x₀) j, inner ℝ p (A y) = 0
  /-- `ρ = ⟪r, r⟫` (`M = id`). -/
  rho_eq : ρ = inner ℝ r r

variable {A b x₀}

/-- `CGResInv` gives the Galerkin condition.
Proof: routine (`r = b - A x`). -/
theorem CGResInv.galerkin {j : ℕ} {x r : E} (h : CGResInv A b x₀ j x r) :
    CGGalerkin A b x₀ j x :=
  ⟨h.sol_mem, fun y hy => h.res ▸ h.res_orth y hy⟩

/-- The Galerkin condition at `0` holds for `x₀`.
Proof: routine (`K₀ = ⊥`). -/
theorem cgGalerkin_zero : CGGalerkin A b x₀ 0 x₀ := by
  refine ⟨by simp [krylov_zero], fun y hy => ?_⟩
  rw [krylov_zero, Submodule.mem_bot] at hy
  rw [hy, inner_zero_right]

/-- The Krylov spaces grow strictly while the residual is nonzero: `Kⱼ < Kⱼ₊₁` if `r ≠ 0`
(`r ∈ Kⱼ₊₁` is orthogonal to `Kⱼ`, so not in it).
Proof: routine (`lt_iff_le_and_exists_mem_notMem`, `inner_self_eq_zero`). -/
theorem CGResInv.krylov_lt {j : ℕ} {x r : E} (h : CGResInv A b x₀ j x r) (hr : r ≠ 0) :
    krylov (⇑A) (b - A x₀) j < krylov (⇑A) (b - A x₀) (j + 1) := by
  refine lt_iff_le_and_exists_mem_notMem.mpr ⟨krylov_mono (Nat.le_succ j), r, h.res_mem, ?_⟩
  intro hrj
  exact hr (inner_self_eq_zero.mp (h.res_orth r hrj))

/-- The initial state `x = x₀`, `p = r = r₀ = b - A x₀`, `ρ = ⟪r₀, r₀⟫` satisfies the invariant
at `j = 0`.
Proof: routine (`K₀ = ⊥`, `K₁ = span {r₀}` by `krylov_succ`). -/
theorem cgInv_init :
    CGInv A b x₀ 0 x₀ (b - A x₀) (b - A x₀) (inner ℝ (b - A x₀) (b - A x₀)) where
  res := rfl
  sol_mem := by simp [krylov_zero]
  res_mem := mem_krylov_self 0
  krylov_le := by rw [krylov_succ 0]; rfl
  res_orth y hy := by
    rw [krylov_zero, Submodule.mem_bot] at hy
    rw [hy, inner_zero_right]
  dir_mem := mem_krylov_self 0
  dir_sub_mem := by simp
  dir_conj y hy := by
    rw [krylov_zero, Submodule.mem_bot] at hy
    rw [hy, map_zero, inner_zero_right]
  rho_eq := rfl

section Step

variable {j : ℕ} {x r p : E} {ρ : ℝ}

/-- `⟪r, p⟫ = ρ`, since `p - r ∈ Kⱼ ⊥ r`.
Proof: routine. -/
theorem CGInv.inner_res_dir (h : CGInv A b x₀ j x r p ρ) : inner ℝ r p = ρ := by
  have h0 : inner ℝ r (p - r) = 0 := h.res_orth _ h.dir_sub_mem
  rw [inner_sub_right] at h0
  rw [h.rho_eq]
  linarith

/-- No `δ`-breakdown: for a continuing state (`ρ > 0`), `δ = ⟪p, A p⟫ > 0`, since `⟪r, p⟫ = ρ`
makes `p ≠ 0` and `A` is positive definite.
Proof: routine (`CGInv.inner_res_dir`). -/
theorem CGInv.delta_pos (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y))
    (h : CGInv A b x₀ j x r p ρ) (hρ : 0 < ρ) : 0 < inner ℝ p (A p) := by
  apply hpos
  rintro rfl
  have h1 := h.inner_res_dir
  rw [inner_zero_right] at h1
  linarith

/-- `Kⱼ₊₁ ≤ Kⱼ ⊔ span {p}`, from `Kⱼ₊₁ ≤ Kⱼ ⊔ span {r}` and `p - r ∈ Kⱼ`.
Proof: routine (`sup_span_le_of_sub_mem`). -/
theorem CGInv.krylov_le_dir (h : CGInv A b x₀ j x r p ρ) :
    krylov (⇑A) (b - A x₀) (j + 1) ≤ krylov (⇑A) (b - A x₀) j ⊔ Submodule.span ℝ {p} :=
  h.krylov_le.trans (sup_span_le_of_sub_mem h.dir_sub_mem)

/-- The update of an iteration from a continuing state (`ρ > 0`), with `δ = ⟪p, A p⟫` and
`α = ρ / δ`: `x + α p` and `r - α A p` satisfy `CGResInv` at `j + 1`.
Proof: medium. `r' ⊥ Kⱼ` since `⟪r', y⟫ = ⟪r, y⟫ - α ⟪p, A y⟫ = 0` by symmetry, and
`⟪r', p⟫ = ρ - α δ = 0`, so `r' ⊥ Kⱼ ⊔ span {p} ≥ Kⱼ₊₁`; `Kⱼ₊₂ = Kⱼ₊₁ ⊔ span {A (Aʲ r₀)}` and `A`
maps `Kⱼ₊₁ ≤ Kⱼ ⊔ span {p}` into `Kⱼ₊₁ ⊔ span {r'}`, since `A Kⱼ ≤ Kⱼ₊₁` and
`A p = α⁻¹ (r - r')`. -/
theorem CGInv.update (hsym : A.IsSymmetric) (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y))
    (h : CGInv A b x₀ j x r p ρ) (hρ : 0 < ρ) :
    CGResInv A b x₀ (j + 1) (x + (ρ / inner ℝ p (A p)) • p) (r - (ρ / inner ℝ p (A p)) • A p) := by
  have hδ : 0 < inner ℝ p (A p) := h.delta_pos hpos hρ
  have hα : ρ / inner ℝ p (A p) ≠ 0 := (div_pos hρ hδ).ne'
  -- `A p = α⁻¹ (r - r')`
  have hAp : A p = (ρ / inner ℝ p (A p))⁻¹ • (r - (r - (ρ / inner ℝ p (A p)) • A p)) := by
    rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hle := h.krylov_le_dir
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.res, map_add, map_smul]
    abel
  · have e : x + (ρ / inner ℝ p (A p)) • p - x₀ = (x - x₀) + (ρ / inner ℝ p (A p)) • p := by abel
    rw [e]
    exact add_mem (krylov_mono (Nat.le_succ j) h.sol_mem) (Submodule.smul_mem _ _ h.dir_mem)
  · exact Submodule.sub_mem _ (krylov_mono (Nat.le_succ _) h.res_mem)
      (Submodule.smul_mem _ _ (map_mem_krylov_succ A _ h.dir_mem))
  · rw [krylov_succ (j + 1)]
    refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem, Function.iterate_succ_apply']
    have hy : (⇑A)^[j] (b - A x₀) ∈ krylov (⇑A) (b - A x₀) j ⊔ Submodule.span ℝ {p} :=
      hle (mem_krylov_iterate (Nat.lt_succ_self j))
    obtain ⟨u, hu, z, hz, hyz⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [← hyz, map_add, map_smul]
    refine add_mem (Submodule.mem_sup_left (map_mem_krylov_succ A _ hu))
      (Submodule.smul_mem _ _ ?_)
    have hmem := Submodule.smul_mem (krylov (⇑A) (b - A x₀) (j + 1) ⊔
        Submodule.span ℝ {r - (ρ / inner ℝ p (A p)) • A p}) (ρ / inner ℝ p (A p))⁻¹
      (Submodule.sub_mem _ (Submodule.mem_sup_left h.res_mem)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    rwa [← hAp] at hmem
  · intro y hy
    refine inner_eq_zero_of_mem_sup_span (fun u hu => ?_) ?_ (hle hy)
    · rw [inner_sub_left, real_inner_smul_left, h.res_orth u hu, hsym p u, h.dir_conj u hu]
      ring
    · rw [inner_sub_left, real_inner_smul_left, h.inner_res_dir, real_inner_comm p (A p)]
      field_simp
      ring

/-- The step of the invariant: from a continuing state (`ρ > 0`), with `δ = ⟪p, A p⟫`,
`α = ρ / δ`, `x' = x + α p`, `r' = r - α A p` and `ρ' = ⟪r', r'⟫`, the state
`(x', r', r' + (ρ' / ρ) p, ρ')` satisfies the invariant at `j + 1`.
Proof: medium. `CGInv.update`; then `p' - r' = (ρ' / ρ) p ∈ Kⱼ₊₁`, and `⟪A p', y⟫ = 0` on
`Kⱼ ⊔ span {p} ≥ Kⱼ₊₁`: on `Kⱼ` from `A Kⱼ ≤ Kⱼ₊₁ ⊥ r'` and the conjugacy of `p`, and at `p` from
`⟪r', A p⟫ = α⁻¹ (⟪r', r⟫ - ρ') = -ρ' / α` and `(ρ' / ρ) δ = ρ' / α`. -/
theorem CGInv.step (hsym : A.IsSymmetric) (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y))
    (h : CGInv A b x₀ j x r p ρ) (hρ : 0 < ρ) :
    CGInv A b x₀ (j + 1) (x + (ρ / inner ℝ p (A p)) • p) (r - (ρ / inner ℝ p (A p)) • A p)
      ((r - (ρ / inner ℝ p (A p)) • A p) +
        (inner ℝ (r - (ρ / inner ℝ p (A p)) • A p) (r - (ρ / inner ℝ p (A p)) • A p) / ρ) • p)
      (inner ℝ (r - (ρ / inner ℝ p (A p)) • A p) (r - (ρ / inner ℝ p (A p)) • A p)) := by
  have hu := h.update hsym hpos hρ
  have hδ : 0 < inner ℝ p (A p) := h.delta_pos hpos hρ
  have hle := h.krylov_le_dir
  -- abbreviations for the update
  generalize hα : ρ / inner ℝ p (A p) = α at hu ⊢
  generalize hr' : r - α • A p = r' at hu ⊢
  have hαpos : 0 < α := hα ▸ div_pos hρ hδ
  have hAp : A p = α⁻¹ • (r - r') := by
    rw [← hr', sub_sub_cancel, smul_smul, inv_mul_cancel₀ hαpos.ne', one_smul]
  -- `⟪r', A p⟫ = -ρ' / α`
  have hr'Ap : inner ℝ r' (A p) = -(inner ℝ r' r' / α) := by
    rw [hAp, real_inner_smul_right, inner_sub_right, hu.res_orth r h.res_mem]
    field_simp
    ring
  refine { hu with dir_mem := ?_, dir_sub_mem := ?_, dir_conj := ?_, rho_eq := rfl }
  · exact add_mem hu.res_mem (Submodule.smul_mem _ _ (krylov_mono (Nat.le_succ _) h.dir_mem))
  · rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ h.dir_mem
  · intro y hy
    rw [← hsym]
    refine inner_eq_zero_of_mem_sup_span (fun u hu' => ?_) ?_ (hle hy)
    · rw [hsym, inner_add_left, real_inner_smul_left, hu.res_orth _ (map_mem_krylov_succ A _ hu'),
        h.dir_conj u hu']
      ring
    · rw [hsym, inner_add_left, real_inner_smul_left, hr'Ap, ← hα]
      field_simp
      ring

end Step

/-- The loop `cgLoopT A id thr` from a state that satisfies the invariant after `j` iterations
(and the iteration count `j`) with `ρ > 0`: every outcome returns an `x` that satisfies the
Galerkin condition for its iteration count `k`, and with `0 ≤ thr` the outcome is not
`breakdown`.
Proof: medium. Induction on the fuel. The `δ`-breakdown cannot happen (`CGInv.delta_pos`); the
stops after the update (stopping test, budget, `ρ' ≤ 0`) are at a state with `CGResInv`
(`CGInv.update`), and `ρ' = ‖r'‖² ≤ 0` means `r' = 0`, which with `0 ≤ thr` passes the stopping
test first; a continuing state has the invariant at `j + 1` (`CGInv.step`). -/
theorem cgLoopT_galerkin (hsym : A.IsSymmetric) (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y))
    (thr : ℝ) : ∀ (fuel j : ℕ) (x r p : E) (ρ : ℝ), CGInv A b x₀ j x r p ρ → 0 < ρ →
      CGGalerkin A b x₀ (cgLoopT (⇑A) id thr fuel j x r p ρ).2.2
        (cgLoopT (⇑A) id thr fuel j x r p ρ).1 ∧
      (0 ≤ thr → (cgLoopT (⇑A) id thr fuel j x r p ρ).2.1 ≠ .breakdown) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j x r p ρ h _
    exact ⟨h.galerkin, fun _ => by simp [cgLoopT]⟩
  | succ fuel ih =>
    intro j x r p ρ h hρ
    have hδ := h.delta_pos hpos hρ
    have hu := h.update hsym hpos hρ
    have hs := h.step hsym hpos hρ
    simp only [cgLoopT, id]
    split_ifs with h0 h1 h2 h3
    · exact absurd h0 (not_le.mpr hδ)
    · exact ⟨hu.galerkin, fun _ => by simp⟩
    · exact ⟨hu.galerkin, fun _ => by simp⟩
    · refine ⟨hu.galerkin, fun hthr => absurd ?_ h1⟩
      rw [real_inner_self_nonpos.mp h3, norm_zero]
      exact hthr
    · exact ih _ _ _ _ _ hs (lt_of_not_ge h3)

/-- **The Galerkin condition for every outcome** of CG without preconditioner, for a linear,
symmetric, positive definite `A`: the result `x` and the iteration count `k` of
`cgT A id b x₀ rtol atol maxIt` satisfy `x - x₀ ∈ Kₖ` and `⟪b - A x, y⟫ = 0` for all `y ∈ Kₖ`,
with `Kₖ = krylov A (b - A x₀) k`, whatever the outcome (`converged`, `breakdown`, `maxIter`).
Proof: medium. The stops at `x₀` (stopping test, `ρ₀`-breakdown) have `k = 0` and `K₀ = ⊥`;
otherwise `cgInv_init` and `cgLoopT_galerkin`. -/
theorem cgT_galerkin (hsym : A.IsSymmetric) (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y))
    (rtol atol : ℝ) (maxIt : ℕ) :
    (cgT (⇑A) id b x₀ rtol atol maxIt).1 - x₀ ∈
        krylov (⇑A) (b - A x₀) (cgT (⇑A) id b x₀ rtol atol maxIt).2.2 ∧
      ∀ y ∈ krylov (⇑A) (b - A x₀) (cgT (⇑A) id b x₀ rtol atol maxIt).2.2,
        inner ℝ (b - A (cgT (⇑A) id b x₀ rtol atol maxIt).1) y = 0 := by
  show CGGalerkin A b x₀ _ _
  simp only [cgT, id]
  split_ifs with h1 h2
  · exact cgGalerkin_zero
  · exact cgGalerkin_zero
  · exact (cgLoopT_galerkin hsym hpos _ maxIt 0 x₀ _ _ _ cgInv_init (lt_of_not_ge h2)).1

/-- **No breakdown** with a nonnegative threshold: for a linear, symmetric, positive definite `A`
and `M = id`, if `0 ≤ max (rtol ‖b‖) atol`, the outcome of `cgT A id b x₀ rtol atol maxIt` is
not `breakdown`. A `δ`-breakdown cannot happen (`CGInv.delta_pos`), and `ρ₀ ≤ 0` or `ρ' ≤ 0`
means a zero residual, which passes the stopping test first.
Proof: medium (`cgLoopT_galerkin`; `real_inner_self_nonpos` at `ρ₀`). -/
theorem cgT_ne_breakdown (hsym : A.IsSymmetric) (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y))
    (rtol atol : ℝ) (maxIt : ℕ) (hthr : 0 ≤ cgThresholdT b rtol atol) :
    (cgT (⇑A) id b x₀ rtol atol maxIt).2.1 ≠ .breakdown := by
  simp only [cgT, id]
  split_ifs with h1 h2
  · simp
  · refine absurd ?_ h1
    rw [real_inner_self_nonpos.mp h2, norm_zero]
    exact hthr
  · exact (cgLoopT_galerkin hsym hpos _ maxIt 0 x₀ _ _ _ cgInv_init (lt_of_not_ge h2)).2 hthr

/-! ### Optimality in the energy norm -/

/-- The Galerkin step of a minimization in the energy norm: for a symmetric `A` with
`⟪d, A d⟫ ≥ 0`, if `A e ⊥ d` then `‖e‖_A ≤ ‖e + d‖_A` (the Pythagorean identity
`⟪e + d, A (e + d)⟫ = ⟪e, A e⟫ + ⟪d, A d⟫`).
Proof: routine (expand `⟪e + d, A (e + d)⟫`; the cross terms `⟪e, A d⟫ = ⟪A e, d⟫` and
`⟪d, A e⟫` vanish by symmetry and `horth`; `Real.sqrt_le_sqrt`). -/
theorem energyNorm_le_add_of_orth (A : E →ₗ[ℝ] E) (hsym : A.IsSymmetric)
    (hnn : ∀ d, 0 ≤ inner ℝ d (A d)) (e d : E) (horth : inner ℝ (A e) d = 0) :
    energyNorm A e ≤ energyNorm A (e + d) := by
  unfold energyNorm
  refine Real.sqrt_le_sqrt ?_
  have h1 : inner ℝ e (A d) = 0 := by rw [← hsym e d]; exact horth
  have h2 : inner ℝ d (A e) = 0 := by rw [real_inner_comm]; exact horth
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]
  linarith [hnn d]

/-- **CG minimizes the energy norm of the error** over the Krylov space: for a linear, symmetric,
positive definite `A` with `A x⋆ = b` and `M = id`, the result `x` and the iteration count `k` of
`cgT A id b x₀ rtol atol maxIt` satisfy `‖x - x⋆‖_A ≤ ‖x₀ + y - x⋆‖_A` for every
`y ∈ Kₖ = krylov A (b - A x₀) k`, whatever the outcome. The membership `x - x₀ ∈ Kₖ` is
`cgT_galerkin`.
Proof: medium. With `e = x - x⋆`, `d = x₀ + y - x ∈ Kₖ` (`cgT_galerkin`): `A e = -(b - A x)` is
orthogonal to `Kₖ`, so `energyNorm_le_add_of_orth` (positive definiteness gives `⟪d, A d⟫ ≥ 0`). -/
theorem cgT_minimizes (hsym : A.IsSymmetric) (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y))
    (xs : E) (hxs : A xs = b) (rtol atol : ℝ) (maxIt : ℕ) :
    ∀ y ∈ krylov (⇑A) (b - A x₀) (cgT (⇑A) id b x₀ rtol atol maxIt).2.2,
      energyNorm A ((cgT (⇑A) id b x₀ rtol atol maxIt).1 - xs) ≤
        energyNorm A (x₀ + y - xs) := by
  intro y hy
  obtain ⟨hmem, horth⟩ := cgT_galerkin (A := A) (b := b) (x₀ := x₀) hsym hpos rtol atol maxIt
  generalize (cgT (⇑A) id b x₀ rtol atol maxIt).1 = x at hmem horth ⊢
  have hd : x₀ + y - x ∈ krylov (⇑A) (b - A x₀) (cgT (⇑A) id b x₀ rtol atol maxIt).2.2 := by
    have : x₀ + y - x = y - (x - x₀) := by abel
    rw [this]
    exact Submodule.sub_mem _ hy hmem
  have hnn : ∀ d : E, 0 ≤ inner ℝ d (A d) := fun d => by
    by_cases hd0 : d = 0
    · simp [hd0]
    · exact (hpos d hd0).le
  have he : A (x - xs) = -(b - A x) := by rw [map_sub, hxs]; abel
  have hz : x₀ + y - xs = (x - xs) + (x₀ + y - x) := by abel
  rw [hz]
  refine energyNorm_le_add_of_orth A hsym hnn _ _ ?_
  rw [he, inner_neg_left, horth _ hd, neg_zero]

/-! ### Finite termination -/

section FiniteTermination

variable [FiniteDimensional ℝ E] {j : ℕ} {x r p : E} {ρ : ℝ}

/-- The dimension count of the Krylov spaces of a CG run: at a state with `CGResInv` after `j`
iterations and a nonzero residual, `j ≤ dim Kⱼ` gives `j + 1 ≤ dim Kⱼ₊₁`, since the spaces grow
strictly (`CGResInv.krylov_lt`).
Proof: routine (`Submodule.finrank_lt_finrank_of_lt`). -/
theorem CGResInv.succ_le_finrank (h : CGResInv A b x₀ j x r) (hr : r ≠ 0)
    (hj : j ≤ Module.finrank ℝ (krylov (⇑A) (b - A x₀) j)) :
    j + 1 ≤ Module.finrank ℝ (krylov (⇑A) (b - A x₀) (j + 1)) :=
  Nat.succ_le_of_lt (lt_of_le_of_lt hj (Submodule.finrank_lt_finrank_of_lt (h.krylov_lt hr)))

/-- The dimension count at a continuing state (`ρ > 0`, so `r ≠ 0`): `j + 1 ≤ dim Kⱼ₊₁`, hence
`j + 1 ≤ n = finrank E`.
Proof: routine (`CGResInv.succ_le_finrank`, `Submodule.finrank_le`). -/
theorem CGInv.succ_le_finrank (h : CGInv A b x₀ j x r p ρ) (hρ : 0 < ρ)
    (hj : j ≤ Module.finrank ℝ (krylov (⇑A) (b - A x₀) j)) :
    j + 1 ≤ Module.finrank ℝ (krylov (⇑A) (b - A x₀) (j + 1)) := by
  refine h.toCGResInv.succ_le_finrank (fun hr => ?_) hj
  rw [h.rho_eq, hr, inner_zero_left] at hρ
  exact lt_irrefl _ hρ

/-- The loop `cgLoopT A id 0` (zero threshold) from a state that satisfies the invariant after
`j` iterations with `ρ > 0`, `j ≤ dim Kⱼ` and at least `n - j` iterations of fuel left, where
`n = finrank E`, converges in at most `n` iterations to a solution of `A x = b`.
Proof: medium. Induction on the fuel. A continuing state has `j + 1 ≤ dim Kⱼ₊₁ ≤ n`
(`CGInv.succ_le_finrank`), so there is fuel for the step and the count `j + 1` is at most `n`; the
update has `CGResInv` (`CGInv.update`): `r' = 0` passes the stopping test `‖r'‖ ≤ 0` and gives
`A x' = b`; `r' ≠ 0` has `j + 2 ≤ dim Kⱼ₊₂ ≤ n`, so the budget is not used up, `ρ' = ‖r'‖² > 0`
and the invariant continues (`CGInv.step`). -/
theorem cgLoopT_finite (hsym : A.IsSymmetric) (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y)) :
    ∀ (fuel j : ℕ) (x r p : E) (ρ : ℝ), CGInv A b x₀ j x r p ρ → 0 < ρ →
      j ≤ Module.finrank ℝ (krylov (⇑A) (b - A x₀) j) → Module.finrank ℝ E ≤ j + fuel →
      (cgLoopT (⇑A) id 0 fuel j x r p ρ).2.1 = .converged ∧
        (cgLoopT (⇑A) id 0 fuel j x r p ρ).2.2 ≤ Module.finrank ℝ E ∧
        A (cgLoopT (⇑A) id 0 fuel j x r p ρ).1 = b := by
  intro fuel
  induction fuel with
  | zero =>
    intro j x r p ρ h hρ hj hn
    have h1 := (h.succ_le_finrank hρ hj).trans (Submodule.finrank_le _)
    omega
  | succ fuel ih =>
    intro j x r p ρ h hρ hj hn
    have hδ := h.delta_pos hpos hρ
    have hu := h.update hsym hpos hρ
    have hs := h.step hsym hpos hρ
    have hj1 := h.succ_le_finrank hρ hj
    have hjn : j + 1 ≤ Module.finrank ℝ E := hj1.trans (Submodule.finrank_le _)
    simp only [cgLoopT, id]
    split_ifs with h0 h1 h2 h3
    · exact absurd h0 (not_le.mpr hδ)
    · refine ⟨rfl, hjn, ?_⟩
      have hr0 : r - (ρ / inner ℝ p (A p)) • A p = 0 := norm_le_zero_iff.mp h1
      have := hu.res
      rw [hr0] at this
      exact (sub_eq_zero.mp this.symm).symm
    · exfalso
      have hr' : r - (ρ / inner ℝ p (A p)) • A p ≠ 0 := fun h0 => h1 (by rw [h0, norm_zero])
      have := (hu.succ_le_finrank hr' hj1).trans (Submodule.finrank_le _)
      omega
    · exfalso
      exact h1 (by rw [real_inner_self_nonpos.mp h3, norm_zero])
    · exact ih _ _ _ _ _ hs (lt_of_not_ge h3) hj1 (by omega)

/-- **Finite termination of CG**: for a linear, symmetric, positive definite `A` on a
finite-dimensional `E` of dimension `n`, with `M = id`, the threshold `0` (`rtol = atol = 0`) and
`n ≤ maxIt`, the run `cgT A id b x₀ 0 0 maxIt` converges in at most `n` iterations to a solution
of `A x = b`.
Proof: medium. The stops at `x₀` (`r₀ = 0`, which passes the stopping test; `ρ₀ ≤ 0` means
`r₀ = 0`) have `0` iterations; otherwise `cgInv_init` and `cgLoopT_finite` (the nonzero residuals
are orthogonal to the Krylov spaces, which grow strictly until they fill `E`). -/
theorem cgT_finite_termination (hsym : A.IsSymmetric)
    (hpos : ∀ y, y ≠ 0 → 0 < inner ℝ y (A y)) (maxIt : ℕ)
    (hn : Module.finrank ℝ E ≤ maxIt) :
    (cgT (⇑A) id b x₀ 0 0 maxIt).2.1 = .converged ∧
      (cgT (⇑A) id b x₀ 0 0 maxIt).2.2 ≤ Module.finrank ℝ E ∧
      A (cgT (⇑A) id b x₀ 0 0 maxIt).1 = b := by
  simp only [cgT, id, cgThresholdT, zero_mul, max_self]
  split_ifs with h1 h2
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    have hr0 : b - A x₀ = 0 := norm_le_zero_iff.mp h1
    exact (sub_eq_zero.mp hr0).symm
  · exact absurd (by rw [real_inner_self_nonpos.mp h2, norm_zero]) h1
  · exact cgLoopT_finite hsym hpos maxIt 0 x₀ _ _ _ cgInv_init (lt_of_not_ge h2)
      (Nat.zero_le _) (by omega)

end FiniteTermination

end SciLean.Theory.LinearAlgebra.Krylov
