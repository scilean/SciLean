module

public import SciLeanReborn.FiniteDifferences.Internal.Impl.Jvp
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Tridiagonal
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Spec: the directional difference `jvp` at `ℝ`, for general vector spaces

What `Impl.FinDiff.Derivatives.jvpInPlace` and `jvp` compute at `ℝ`, for `f : X → Y` between
vector spaces `X`, `Y` with `[AddCommGroup _] [Module ℝ _] [Axpy ℝ _] [LawfulAxpy ℝ _]` (NumLean's
priority-50 bridge gives the library's `AddGroupOps`, `Module ℝ` its `SMul ℝ`), an explicit
`[RNorm X ℝ]` (the library's norm of `X`, not a norm of a Mathlib structure on `X`), and
`[CopyInto _] [LawfulCopyInto _]` for the in-place kernel. `ℝ^[I]`, the products and `ℝ^[I, J]`
are instances.

* `shift_eq`, `jvpTerms_acc`: the shifted point is `x + c • v`; the offsets loop leaves the
  weighted sum `∑ₗ wₗ • tₗ` in the accumulator (for `0 < k`, whatever the buffers hold).
* `jvpInPlace_eq_ite` and `jvp_eq_ite`: the closed form, `0` for `‖v‖ ≤ 0`, else the sum scaled by
  `(h ^ s.derivative)⁻¹`, with the term of a zero offset `fx.getD (f x)`.
* `jvp_eq_sum`, `jvp_eq_applyAt` (through the linear functionals `φ : Y →ₗ[ℝ] ℝ`), `jvp_forward1`,
  `jvp_fx`, `jvp_zero`, `jvp_forward1_tendsto` and `jvpInPlace_eq_jvp`. The statements of
  `DerivativesSpec.lean` delegate here.

The `rnorm` laws are hypotheses, the minimal ones: `hz : rnorm 0 = 0` (`jvp_zero`) and definiteness
`hdef : rnorm v ≤ 0 → v = 0` (`jvp_forward1`, `jvp_forward1_tendsto`). Both hold for the library's
instances at `ℝ^[I]`, the products (`ℝ^[I] × ℝ^[J]`, L2) and `ℝ^[I, J]`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff.Derivatives

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff.Derivatives
open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (forAllIn'_rco_result₃)

open SciLeanReborn.Spec.LinearAlgebra (rle_real)

/-- The zero offset reads `fx.getD (f x)`: the given `fx`, or else `f x` (evaluated if `0` is an
offset). Proof: routine (case split on `fx`). -/
theorem jvpFx_eq {X Y : Type} {k : ℕ} (f : X → Y → Y) (fp : X → Y) (hf : ∀ y b, f y b = fp y) (x : X)
    (s : Stencil ℝ k) (fxb : Y) (fx : Option Y) (l : Fin k) (hl : s.offsets[l] = 0) :
    jvpFx f x s fxb fx = fx.getD (fp x) := by
  unfold jvpFx
  cases fx with
  | some y => rfl
  | none =>
    have hc : s.offsets.toArray.contains 0 = true := by
      simp only [Array.contains_iff_mem, ← hl]
      exact Array.getElem_mem _
    simp only [hc, ↓reduceIte, hf, Option.getD_none]

section Algebraic

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Axpy ℝ Y] [LawfulAxpy ℝ Y]

/-- The copy by value is lawful: `copyInto x _ = x` by `rfl`. -/
theorem copyByValue_lawful (Z : Type) : @LawfulCopyInto Z copyByValue :=
  @LawfulCopyInto.mk Z copyByValue fun _ _ => rfl

/-- The shifted point written by `jvpTerms` is `x + c • v`, whatever the buffer holds.
Proof: routine (`LawfulAxpy.axpy_eq`, `LawfulCopyInto.copyInto_eq`). -/
theorem shift_eq [CopyInto X] [LawfulCopyInto X] (x v xs : X) (c : ℝ) :
    jvpShift x v xs c = x + c • v := by
  unfold jvpShift
  rw [LawfulAxpy.axpy_eq, LawfulCopyInto.copyInto_eq, add_comm]

/-- The term of the offset `l` in the sum of `jvpTerms`: `fx` for a zero offset, otherwise
`f` at `x + (oₗ h) v`. -/
noncomputable def jvpTerm {k : ℕ} (fp : X → Y) (x v : X) (s : Stencil ℝ k) (fx : Y) (h : ℝ)
    (l : Fin k) : Y :=
  if s.offsets[l] = 0 then fx else fp (x + (((s.offsets[l] : ℤ) : ℝ) * h) • v)

/-- The offsets loop of `jvpTerms` leaves the weighted sum in the accumulator, whatever the
buffers held (the loop starts the accumulator from the first term), for a stencil with an offset.
Proof: routine (`forAllIn'_rco_result₃`; the invariant is the partial sum, `shift_eq`). -/
theorem jvpTerms_acc [CopyInto X] [LawfulCopyInto X] [CopyInto Y] [LawfulCopyInto Y] {k : ℕ}
    (f : X → Y → Y) (fp : X → Y) (hf : ∀ y b, f y b = fp y) (x v : X) (s : Stencil ℝ k)
    (fx : Y) (h : ℝ) (xs : X) (w acc : Y) (hk : 0 < k) :
    (jvpTerms f x v s fx h xs w acc).2.2 =
      ∑ l : Fin k, s.weights.get l • jvpTerm fp x v s fx h l := by
  unfold jvpTerms
  simp only [Id.run, bind, pure]
  refine forAllIn'_rco_result₃ (Q := fun st : MProd X (MProd Y Y) =>
      st.snd.snd = ∑ l : Fin k, s.weights.get l • jvpTerm fp x v s fx h l)
    0 k (Nat.zero_le _) _ _
    (fun m st => st.snd.snd = if m = 0 then acc else ∑ l ∈ Finset.range m,
      if hl : l < k then s.weights.get ⟨l, hl⟩ • jvpTerm fp x v s fx h ⟨l, hl⟩ else 0)
    (by simp) ?_ ?_
  · intro m hm st hst
    have hm' : m < k := (Std.Rco.mem_iff.mp hm).2
    have key : ∀ t : Y, t = jvpTerm fp x v s fx h ⟨m, hm'⟩ →
        (if m = 0 then s.weights.get ⟨m, hm'⟩ • CopyInto.copyInto t st.snd.snd
          else Axpy.axpy (s.weights.get ⟨m, hm'⟩) t st.snd.snd) =
        if m + 1 = 0 then acc else ∑ l ∈ Finset.range (m + 1),
          if hl : l < k then s.weights.get ⟨l, hl⟩ • jvpTerm fp x v s fx h ⟨l, hl⟩ else 0 := by
      intro t ht
      rw [Finset.sum_range_succ]
      simp only [hm', ↓reduceDIte, ← ht]
      by_cases hm0 : m = 0
      · subst hm0
        simp [LawfulCopyInto.copyInto_eq]
      · simp only [hm0, show m + 1 ≠ 0 by omega, ↓reduceIte]
        rw [LawfulAxpy.axpy_eq, hst]
        simp only [hm0, ↓reduceIte]
        rw [add_comm]
    by_cases ho : s.offsets[m] = 0
    · have hne : (s.offsets[m] != 0) = false := by simp [ho]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact key fx (by simp [jvpTerm, ho])
    · have hne : (s.offsets[m] != 0) = true := by simpa using ho
      simp only [hne, ↓reduceIte]
      refine key _ ?_
      rw [shift_eq, hf]
      have ho' : ¬ s.offsets[(⟨m, hm'⟩ : Fin k)] = 0 := ho
      simp only [jvpTerm, ho', ↓reduceIte]
      rfl
  · intro st hst
    rw [hst]
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true]

/-- The step `h` of `jvpInPlace` at `ℝ`. -/
noncomputable def jvpH {k : ℕ} [RNorm X ℝ] (s : Stencil ℝ k) (step : Option ℝ) (x v : X) : ℝ :=
  jvpStep s step (RNorm.rnorm x) (RNorm.rnorm v)

/-- The value of `jvpInPlace` at `ℝ`: `0` for `‖v‖ ≤ 0`, otherwise the stencil sum over the points
`x + (oₗ h) v` (the term `fx.getD (fp x)` at a zero offset), scaled by `(h ^ s.derivative)⁻¹`;
whatever the buffers hold.
Proof: routine (`jvpTerms_acc`, `jvpFx_eq`; the cases `‖v‖ ≤ 0` and `k = 0` give `0`). -/
theorem jvpInPlace_eq_ite [RNorm X ℝ] [CopyInto X] [LawfulCopyInto X] [CopyInto Y]
    [LawfulCopyInto Y] {k : ℕ} (f : X → Y → Y) (fp : X → Y) (hf : ∀ y b, f y b = fp y)
    (x v xs : X) (fxb w dst : Y) (s : Stencil ℝ k) (step : Option ℝ) (fx : Option Y) :
    jvpInPlace f x v xs fxb w dst s step fx =
      if RNorm.rnorm v ≤ 0 then 0 else
        (jvpH s step x v ^ s.derivative)⁻¹ • ∑ l : Fin k, s.weights.get l •
          (if s.offsets[l] = 0 then fx.getD (fp x) else
            fp (x + (((s.offsets[l] : ℤ) : ℝ) * jvpH s step x v) • v)) := by
  unfold jvpInPlace
  by_cases hv : RNorm.rnorm v ≤ 0
  · simp [rle_real, hv]
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp [rle_real, hv]
    · simp only [rle_real, hv, decide_false, Bool.false_or, show k ≠ 0 by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [jvpTerms_acc f fp hf x v s _ _ xs w dst hk, one_div]
      change (jvpH s step x v ^ s.derivative)⁻¹ • _ = _
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      unfold jvpTerm
      by_cases ho : s.offsets[l] = 0
      · simp only [ho, ↓reduceIte, jvpFx_eq f fp hf x s fxb fx l ho]
      · simp only [ho, ↓reduceIte]
        rfl

/-- The value of the pure `jvp` at `ℝ`: the closed form of `jvpInPlace_eq_ite` with `f` as `fp`.
Proof: routine (`jvpInPlace_eq_ite` with the copy by value, which is lawful). -/
theorem jvp_eq_ite [RNorm X ℝ] {k : ℕ} (f : X → Y) (x v : X) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option Y) :
    jvp f x v s step fx =
      if RNorm.rnorm v ≤ 0 then 0 else
        (jvpH s step x v ^ s.derivative)⁻¹ • ∑ l : Fin k, s.weights.get l •
          (if s.offsets[l] = 0 then fx.getD (f x) else
            f (x + (((s.offsets[l] : ℤ) : ℝ) * jvpH s step x v) • v)) := by
  let _ : CopyInto X := copyByValue
  let _ : CopyInto Y := copyByValue
  have := copyByValue_lawful X
  have := copyByValue_lawful Y
  exact jvpInPlace_eq_ite (fun y _ => f y) f (fun _ _ => rfl) x v x 0 0 0 s step fx

/-- The pure `jvp` for a nonzero direction (`0 < ‖v‖`) and `step = some h`: the stencil sum
`(h ^ s.derivative)⁻¹ • ∑ₗ wₗ • tₗ`, where `tₗ` is `fx.getD (f x)` for a zero offset and
`f (x + (oₗ h) • v)` otherwise. Proof: routine (`jvp_eq_ite`). -/
theorem jvp_eq_sum [RNorm X ℝ] {k : ℕ} (f : X → Y) (x v : X) (hv : 0 < RNorm.rnorm v)
    (s : Stencil ℝ k) (h : ℝ) (fx : Option Y) :
    jvp f x v s (some h) fx =
      (h ^ s.derivative)⁻¹ • ∑ l : Fin k, s.weights.get l •
        (if s.offsets[l] = 0 then fx.getD (f x) else
          f (x + (((s.offsets[l] : ℤ) : ℝ) * h) • v)) := by
  rw [jvp_eq_ite]
  simp only [not_le.mpr hv, ↓reduceIte]
  rfl

/-- A zero direction gives `0`, for every step, stencil and `fx`, if `‖0‖ = 0`.
Proof: routine (`jvp_eq_ite`). -/
theorem jvp_zero [RNorm X ℝ] (hz : RNorm.rnorm (0 : X) = 0) {k : ℕ} (f : X → Y) (x : X)
    (s : Stencil ℝ k) (step : Option ℝ) (fx : Option Y) : jvp f x 0 s step fx = 0 := by
  rw [jvp_eq_ite]
  simp [hz]

/-- The `fx` argument does not change the value when it is `f x`.
Proof: routine (`jvp_eq_ite` twice: `(some (f x)).getD (f x) = none.getD (f x)`). -/
theorem jvp_fx [RNorm X ℝ] {k : ℕ} (f : X → Y) (x v : X) (s : Stencil ℝ k)
    (step : Option ℝ) : jvp f x v s step (some (f x)) = jvp f x v s step none := by
  rw [jvp_eq_ite, jvp_eq_ite]
  simp only [Option.getD_some, Option.getD_none]

/-- The pure `jvp` is the stencil applied to `t ↦ φ (f (x + t • v))` at `0`, for every linear
functional `φ` of the values, for a nonzero direction and `step = some h`.
Proof: routine (`jvp_eq_sum`, `Stencil.applyAt_eq`, linearity of `φ`). -/
theorem jvp_eq_applyAt [RNorm X ℝ] {k : ℕ} (f : X → Y) (x v : X) (hv : 0 < RNorm.rnorm v)
    (s : Stencil ℝ k) (h : ℝ) (φ : Y →ₗ[ℝ] ℝ) :
    φ (jvp f x v s (some h) none) =
      Impl.FinDiff.Stencil.applyAt s (fun t => φ (f (x + t • v))) 0 h := by
  rw [jvp_eq_sum f x v hv s h none, Stencil.applyAt_eq, map_smul, map_sum, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  by_cases ho : s.offsets[(l : ℕ)] = 0
  · simp [ho]
  · simp [ho]

/-- The forward JVP is the difference quotient of `f` along `v`, for `h ≠ 0`, if `‖v‖ ≤ 0` implies
`v = 0`. Proof: routine (`jvp_eq_applyAt` for every linear functional, `Stencil.forward1_applyAt`;
the dual separates points; `jvp_eq_ite` for `‖v‖ ≤ 0`). -/
theorem jvp_forward1 [RNorm X ℝ] (hdef : ∀ v : X, RNorm.rnorm v ≤ 0 → v = 0) (f : X → Y)
    (x v : X) (h : ℝ) (hh : h ≠ 0) :
    jvp f x v Stencil.forward1 (some h) none = h⁻¹ • (f (x + h • v) - f x) := by
  by_cases hv : RNorm.rnorm v ≤ 0
  · rw [jvp_eq_ite]
    simp only [hv, ↓reduceIte]
    rw [hdef v hv]
    simp
  · rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun φ => ?_
    rw [map_sub, jvp_eq_applyAt f x v (not_le.mp hv) _ h φ, map_smul, map_sub, smul_eq_mul,
      sub_eq_zero]
    refine Eq.trans (Stencil.forward1_applyAt _ 0 h hh) ?_
    simp [div_eq_inv_mul]

/-- An in-place `f` that computes `fp y` into its buffer gives the pure `jvp` of `fp`, whatever
the buffers. Proof: routine (`jvpInPlace_eq_ite` and `jvp_eq_ite` are the same expression). -/
theorem jvpInPlace_eq_jvp [RNorm X ℝ] [CopyInto X] [LawfulCopyInto X] [CopyInto Y]
    [LawfulCopyInto Y] {k : ℕ} (f : X → Y → Y) (fp : X → Y) (hf : ∀ y b, f y b = fp y)
    (x v xs : X) (fxb w dst : Y) (s : Stencil ℝ k) (step : Option ℝ) (fx : Option Y) :
    jvpInPlace f x v xs fxb w dst s step fx = jvp fp x v s step fx := by
  rw [jvpInPlace_eq_ite f fp hf, jvp_eq_ite]

end Algebraic

section Normed

open Filter Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axpy ℝ Y] [LawfulAxpy ℝ Y]

/-- Consistency: for `f` differentiable at `x`, the forward JVP tends to `Df(x) v` as `h → 0`.
Proof: routine (`jvp_forward1`, `hasDerivAt_iff_tendsto_slope_zero` for `t ↦ f (x + t v)`). -/
theorem jvp_forward1_tendsto [RNorm X ℝ] (hdef : ∀ v : X, RNorm.rnorm v ≤ 0 → v = 0) (f : X → Y)
    (x v : X) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ => jvp f x v Stencil.forward1 (some h) none)
      (𝓝[≠] 0) (𝓝 (fderiv ℝ f x v)) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have hd := hf'.comp_hasDerivAt (0 : ℝ) hl
  have := (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [jvp_forward1 hdef f x v h hh]
  simp

end Normed

end SciLeanReborn.Spec.FinDiff.Derivatives
