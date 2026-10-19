module

public import SciLeanReborn.FiniteDifferences.Internal.Impl.Jvp
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Gradient
public import SciLeanReborn.FiniteDifferences.Internal.Spec.Stencils
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the directional difference `jvp` at `ℝ`

What `Impl.FinDiff.Derivatives.jvpInPlace` and `jvp` compute at `ℝ`: `updateInto_get` (one pass
over the entries), `jvpTerms_get` (the offsets loop), `jvpInPlace_entry` and `jvp_entry` (the
entry formula for a nonzero direction), `jvp_zero`, `jvp_eq_applyAt`, `jvp_forward1`, `jvp_fx`,
`jvp_forward1_tendsto` and `jvpInPlace_eq_jvp`. The statements of `DerivativesSpec.lean` delegate
here.
-/

@[expose] public section

namespace SciLeanReborn.Spec.FinDiff.Derivatives

open NumLean SciLeanReborn.FinDiff SciLeanReborn.Impl.FinDiff.Derivatives

variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

open SciLeanReborn.Spec.LinearAlgebra.LU (forAllIn'_inv forAllIn'_rco_result forAllIn'_rco_mprod)

/-- Entry `i` of `updateInto g dst` is `g i dst[i]`.
Proof: routine (`forAllIn'_rco_result`: the entries below the counter are updated, the rest kept).
-/
theorem updateInto_get (g : I → ℝ → ℝ) (dst : ℝ^[I]) (i : I) :
    (updateInto g dst).get i = g i (dst.get i) := by
  unfold updateInto
  simp only [Id.run, bind, pure]
  refine forAllIn'_rco_result (Q := fun st : ℝ^[I] => st.get i = g i (dst.get i)) 0 nI
    (Nat.zero_le _) _ _
    (fun m st => ∀ i' : I, st.get i' = if (toFin i').1 < m then g i' (dst.get i') else dst.get i')
    (fun i' => by simp) ?_ ?_
  · intro m hm st hst i'
    have hm' : m < nI := (Std.Rco.mem_iff.mp hm).2
    by_cases he : i' = fromFin ⟨m, hm'⟩
    · subst he
      have := Tensor.getElem_set_eq st (fromFin ⟨m, hm'⟩)
        (g (fromFin ⟨m, hm'⟩) (st.get (fromFin ⟨m, hm'⟩))) trivial
      simp only [Tensor.setElem_eq_set, Tensor.getElem_eq_get] at this
      rw [this, hst]
      simp
    · have := Tensor.getElem_set_ne st (fromFin ⟨m, hm'⟩) i'
        (g (fromFin ⟨m, hm'⟩) (st.get (fromFin ⟨m, hm'⟩))) trivial trivial (Ne.symm he)
      simp only [Tensor.setElem_eq_set, Tensor.getElem_eq_get] at this
      rw [this, hst]
      have hne : (toFin i').1 ≠ m := by
        intro h
        apply he
        have : toFin i' = ⟨m, hm'⟩ := Fin.ext h
        rw [← this]; simp
      have : ((toFin i').1 < m + 1) ↔ ((toFin i').1 < m) := by omega
      simp only [this]
  · intro st hst
    rw [hst i]
    simp

open SciLeanReborn.Spec.LinearAlgebra.Tridiagonal (forAllIn'_rco_result₃)

/-- The shifted point written by `jvpTerms` is `x + c v`.
Proof: routine (`updateInto_get` and `Tensor.getElem_add`). -/
theorem shift_eq (x v xs : ℝ^[I]) (c : ℝ) :
    updateInto (fun i _ => x.get i + c * v.get i) xs = x + c • v := by
  apply Tensor.ext
  intro i
  rw [Tensor.getElem_add, Tensor.getElem_smul, Tensor.getElem_eq_get, updateInto_get]
  simp only [Tensor.getElem_eq_get, smul_eq_mul]

/-- The term of the offset `l` in the sum of `jvpTerms`: `fx` for a zero offset, otherwise
`f` at `x + (oₗ h) v`. -/
noncomputable def jvpVal {k : ℕ} (fp : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (s : Stencil ℝ k)
    (fx : ℝ^[J]) (h : ℝ) (l : Fin k) (j : J) : ℝ :=
  if s.offsets[l] = 0 then fx.get j else (fp (x + (((s.offsets[l] : ℤ) : ℝ) * h) • v)).get j

/-- The offsets loop of `jvpTerms` adds the weighted sum to the accumulator.
Proof: routine (`forAllIn'_rco_result₃`, `updateInto_get`, `shift_eq`). -/
theorem jvpTerms_get {k : ℕ} (f : ℝ^[I] → ℝ^[J] → ℝ^[J]) (fp : ℝ^[I] → ℝ^[J])
    (hf : ∀ y b, f y b = fp y) (x v : ℝ^[I]) (s : Stencil ℝ k) (fx : ℝ^[J]) (h : ℝ)
    (xs : ℝ^[I]) (w acc : ℝ^[J]) (j : J) :
    (jvpTerms f x v s fx h xs w acc).2.2.get j =
      acc.get j + ∑ l : Fin k, s.weights.get l * jvpVal fp x v s fx h l j := by
  unfold jvpTerms
  simp only [Id.run, bind, pure]
  refine forAllIn'_rco_result₃ (Q := fun st : MProd (ℝ^[I]) (MProd (ℝ^[J]) (ℝ^[J])) =>
      st.snd.snd.get j = acc.get j + ∑ l : Fin k, s.weights.get l * jvpVal fp x v s fx h l j)
    0 k (Nat.zero_le _) _ _
    (fun m st => ∀ j', st.snd.snd.get j' = acc.get j' + ∑ l ∈ Finset.range m,
      if hl : l < k then s.weights.get ⟨l, hl⟩ * jvpVal fp x v s fx h ⟨l, hl⟩ j' else 0)
    (fun j' => by simp) ?_ ?_
  · intro m hm st hst j'
    have hm' : m < k := (Std.Rco.mem_iff.mp hm).2
    by_cases ho : s.offsets[m] = 0
    · have hne : (s.offsets[m] != 0) = false := by simp [ho]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [updateInto_get, hst j', Finset.sum_range_succ]
      simp only [hm', ↓reduceDIte]
      rw [show jvpVal fp x v s fx h ⟨m, hm'⟩ j' = fx.get j' by simp [jvpVal, ho]]
      ring
    · have hne : (s.offsets[m] != 0) = true := by simpa using ho
      simp only [hne, ↓reduceIte]
      rw [updateInto_get, hst j', Finset.sum_range_succ]
      simp only [hm', ↓reduceDIte]
      rw [show jvpVal fp x v s fx h ⟨m, hm'⟩ j' =
          (fp (x + (((s.offsets[m] : ℤ) : ℝ) * h) • v)).get j' by
        unfold jvpVal; exact ite_of_neg' ho]
      rw [shift_eq, hf]
      ring
  · intro st hst
    rw [hst j, Finset.sum_range]
    simp only [Fin.is_lt, dite_true]

/-- `‖v‖ ≤ 0` is false for a nonzero direction (at `ℝ`, NumLean's `rnorm` is the norm).
Proof: routine (`rnorm_eq_norm_tensor`, `norm_pos_iff`). -/
theorem rle_rnorm_zero_false {v : ℝ^[I]} (hv : v ≠ 0) :
    SciLeanReborn.Impl.LinearAlgebra.rle (RNorm.rnorm v) (0 : ℝ) = false := by
  rw [SciLeanReborn.Spec.LinearAlgebra.rnorm_eq_norm_tensor]
  simp [SciLeanReborn.Spec.LinearAlgebra.rle_real, hv]

/-- `rle (‖v‖) 0` holds for `v = 0`. Proof: routine (`rnorm_eq_norm_tensor`, `norm_zero`). -/
theorem rle_rnorm_zero_true : SciLeanReborn.Impl.LinearAlgebra.rle
    (RNorm.rnorm (0 : ℝ^[I])) (0 : ℝ) = true := by
  rw [SciLeanReborn.Spec.LinearAlgebra.rnorm_eq_norm_tensor]
  simp [SciLeanReborn.Spec.LinearAlgebra.rle_real]

/-- The step `h` of `jvpInPlace` at `ℝ`. -/
noncomputable def jvpH {k : ℕ} (s : Stencil ℝ k) (step : Option ℝ) (x v : ℝ^[I]) : ℝ :=
  jvpStep s step (RNorm.rnorm x) (RNorm.rnorm v)

/-- The entry `j` of the directional difference at `ℝ`, for a nonzero direction: the stencil sum
over the points `x + (oₗ h) v` (`fx0` at a zero offset, `fx0 = f x` if `0` is an offset and `f x`
is given or evaluated), divided by `h ^ s.derivative`.
Proof: routine (`jvpTerms_get`, `updateInto_get`). -/
theorem jvpInPlace_entry {k : ℕ} (f : ℝ^[I] → ℝ^[J] → ℝ^[J]) (fp : ℝ^[I] → ℝ^[J])
    (hf : ∀ y b, f y b = fp y) (x v xs : ℝ^[I]) (fxb w dst : ℝ^[J]) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option (ℝ^[J])) (hv : v ≠ 0) (j : J) :
    (jvpInPlace f x v xs fxb w dst s step fx).get j =
      (∑ l : Fin k, s.weights.get l *
        jvpVal fp x v s (jvpFx f x s fxb fx) (jvpH s step x v) l j) /
        jvpH s step x v ^ s.derivative := by
  unfold jvpInPlace
  simp only [rle_rnorm_zero_false hv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [updateInto_get]
  have hz : (updateInto (fun _ _ => (0 : ℝ)) dst).get j = 0 := by rw [updateInto_get]
  have := jvpTerms_get f fp hf x v s (jvpFx f x s fxb fx) (jvpH s step x v) xs w
    (updateInto (fun _ _ => (0 : ℝ)) dst) j
  rw [hz, zero_add] at this
  unfold jvpH at this ⊢
  rw [this]

/-- A given `f x` is read at the zero offsets: if `fx = some (f x)`, or `fx = none` and `0` is an
offset, the zero offset reads `fp x`. Proof: routine (case split on `fx`). -/
theorem jvpFx_eq {k : ℕ} (f : ℝ^[I] → ℝ^[J] → ℝ^[J]) (fp : ℝ^[I] → ℝ^[J])
    (hf : ∀ y b, f y b = fp y) (x : ℝ^[I]) (s : Stencil ℝ k) (fxb : ℝ^[J])
    (fx : Option (ℝ^[J])) (hfx : ∀ y, fx = some y → y = fp x) (l : Fin k)
    (hl : s.offsets[l] = 0) : jvpFx f x s fxb fx = fp x := by
  unfold jvpFx
  cases hfxc : fx with
  | some y => exact hfx y hfxc
  | none =>
    have hc : s.offsets.toArray.contains 0 = true := by
      simp only [Array.contains_iff_mem, ← hl]
      exact Array.getElem_mem _
    simp only [hc, ↓reduceIte, hf]

/-- `jvpVal` with a correct `f x` is the point formula.
Proof: routine (case split on the offset). -/
theorem jvpVal_eq {k : ℕ} (fp : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (s : Stencil ℝ k)
    (fx : ℝ^[J]) (h : ℝ) (l : Fin k) (j : J) (hfx : s.offsets[l] = 0 → fx = fp x) :
    jvpVal fp x v s fx h l j = (fp (x + (((s.offsets[l] : ℤ) : ℝ) * h) • v)).get j := by
  unfold jvpVal
  by_cases ho : s.offsets[l] = 0
  · simp [ho, hfx ho]
  · exact ite_of_neg' ho

/-- A zero direction gives `0`, for every step and stencil. Proof: routine (`updateInto_get`). -/
theorem jvpInPlace_zero {k : ℕ} (f : ℝ^[I] → ℝ^[J] → ℝ^[J]) (x xs : ℝ^[I]) (fxb w dst : ℝ^[J])
    (s : Stencil ℝ k) (step : Option ℝ) (fx : Option (ℝ^[J])) (j : J) :
    (jvpInPlace f x 0 xs fxb w dst s step fx).get j = 0 := by
  unfold jvpInPlace
  simp only [rle_rnorm_zero_true, ↓reduceIte]
  rw [updateInto_get]


/-- The pure `jvp` at `ℝ`, entry by entry, for a nonzero direction.
Proof: routine (`jvpInPlace_entry`, `jvpVal_eq`, `jvpFx_eq`). -/
theorem jvp_entry {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option (ℝ^[J])) (hfx : ∀ y, fx = some y → y = f x) (hv : v ≠ 0)
    (j : J) :
    (Impl.FinDiff.Derivatives.jvp f x v s step fx).get j =
      (∑ l : Fin k, s.weights.get l *
        (f (x + (((s.offsets[l] : ℤ) : ℝ) * jvpH s step x v) • v)).get j) /
        jvpH s step x v ^ s.derivative := by
  unfold Impl.FinDiff.Derivatives.jvp
  rw [jvpInPlace_entry _ f (fun _ _ => rfl) _ _ _ _ _ _ _ _ _ hv]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [jvpVal_eq _ _ _ _ _ _ _ _ (fun ho => jvpFx_eq _ f (fun _ _ => rfl) _ _ _ _ hfx l ho)]

/-- A zero direction gives `0`: the pure `jvp`. Proof: routine (`jvpInPlace_zero`). -/
theorem jvp_zero {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x : ℝ^[I]) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option (ℝ^[J])) : Impl.FinDiff.Derivatives.jvp f x 0 s step fx = 0 := by
  apply Tensor.ext
  intro j
  rw [Tensor.getElem_zero, Tensor.getElem_eq_get]
  exact jvpInPlace_zero _ _ _ _ _ _ _ _ _ j

/-- The pure `jvp` is the stencil applied to `t ↦ f (x + t v)` at `0`, in each component
(`jvp_eq_applyAt`).
Proof: routine (`jvp_entry`, `Stencil.applyAt_eq`). -/
theorem jvp_eq_applyAt {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (hv : v ≠ 0)
    (s : Stencil ℝ k) (h : ℝ) (j : J) :
    (Impl.FinDiff.Derivatives.jvp f x v s (some h) none)[j] =
      Impl.FinDiff.Stencil.applyAt s (fun t => (f (x + t • v))[j]) 0 h := by
  rw [Tensor.getElem_eq_get, jvp_entry f x v s (some h) none (fun y hy => by cases hy) hv,
    Stencil.applyAt_eq]
  simp only [jvpH, jvpStep, zero_add, Tensor.getElem_eq_get]

/-- The `fx` argument does not change the value when it is `f x` (`jvp_fx`).
Proof: routine (`jvp_entry` twice; a zero direction is `jvp_zero`). -/
theorem jvp_fx {k : ℕ} (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (s : Stencil ℝ k) (step : Option ℝ) :
    Impl.FinDiff.Derivatives.jvp f x v s step (some (f x)) =
      Impl.FinDiff.Derivatives.jvp f x v s step none := by
  by_cases hv : v = 0
  · subst hv
    rw [jvp_zero, jvp_zero]
  · apply Tensor.ext
    intro j
    rw [Tensor.getElem_eq_get, Tensor.getElem_eq_get,
      jvp_entry f x v s step _ (fun y hy => by simpa using hy.symm) hv,
      jvp_entry f x v s step none (fun y hy => by cases hy) hv]


/-- The forward JVP is the difference quotient of `f` along `v`, for `h ≠ 0`.
Proof: routine (`jvp_eq_applyAt`, `Stencil.forward1_applyAt`; `jvp_zero` for `v = 0`). -/
theorem jvp_forward1 (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (h : ℝ) (hh : h ≠ 0) :
    Impl.FinDiff.Derivatives.jvp f x v SciLeanReborn.FinDiff.Stencil.forward1 (some h) none =
      h⁻¹ • (f (x + h • v) - f x) := by
  by_cases hv : v = 0
  · subst hv
    rw [jvp_zero]
    simp
  · apply Tensor.ext
    intro j
    rw [jvp_eq_applyAt f x v hv _ h j]
    refine Eq.trans (Stencil.forward1_applyAt _ 0 h hh) ?_
    rw [Tensor.getElem_smul, Tensor.getElem_sub]
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]

open Filter Topology in
/-- Consistency: for `f` differentiable at `x`, the forward JVP tends to `Df(x) v` as `h → 0`.
Proof: routine (`jvp_forward1`, `hasDerivAt_iff_tendsto_slope_zero` for `t ↦ f (x + t v)`). -/
theorem jvp_forward1_tendsto (f : ℝ^[I] → ℝ^[J]) (x v : ℝ^[I]) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun h : ℝ =>
      Impl.FinDiff.Derivatives.jvp f x v SciLeanReborn.FinDiff.Stencil.forward1 (some h) none)
      (𝓝[≠] 0) (𝓝 (fderiv ℝ f x v)) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have hd := hf'.comp_hasDerivAt (0 : ℝ) hl
  have := (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [jvp_forward1 f x v h hh]
  simp


/-- The zero offset reads the same `f x` whatever the buffers and the form of `f`.
Proof: routine (case split on `fx`). -/
theorem jvpFx_congr {k : ℕ} (f : ℝ^[I] → ℝ^[J] → ℝ^[J]) (fp : ℝ^[I] → ℝ^[J])
    (hf : ∀ y b, f y b = fp y) (x : ℝ^[I]) (s : Stencil ℝ k) (fxb fxb' : ℝ^[J])
    (fx : Option (ℝ^[J])) (l : Fin k) (hl : s.offsets[l] = 0) :
    jvpFx f x s fxb fx = jvpFx (fun y _ => fp y) x s fxb' fx := by
  unfold jvpFx
  cases fx with
  | some y => rfl
  | none =>
    have hc : s.offsets.toArray.contains 0 = true := by
      simp only [Array.contains_iff_mem, ← hl]
      exact Array.getElem_mem _
    simp only [hc, ↓reduceIte, hf]

/-- An in-place `f` that computes `fp y` into its buffer gives the pure `jvp` of `fp`, whatever
the buffers (`jvpInPlace_eq`).
Proof: routine (`jvpInPlace_entry` for both, `jvpFx_congr`). -/
theorem jvpInPlace_eq_jvp {k : ℕ} (f : ℝ^[I] → ℝ^[J] → ℝ^[J]) (fp : ℝ^[I] → ℝ^[J])
    (hf : ∀ y b, f y b = fp y) (x v xs : ℝ^[I]) (fxb w dst : ℝ^[J]) (s : Stencil ℝ k)
    (step : Option ℝ) (fx : Option (ℝ^[J])) :
    Impl.FinDiff.Derivatives.jvpInPlace f x v xs fxb w dst s step fx =
      Impl.FinDiff.Derivatives.jvp fp x v s step fx := by
  apply Tensor.ext
  intro j
  rw [Tensor.getElem_eq_get, Tensor.getElem_eq_get]
  by_cases hv : v = 0
  · subst hv
    rw [jvpInPlace_zero]
    unfold Impl.FinDiff.Derivatives.jvp
    rw [jvpInPlace_zero]
  · unfold Impl.FinDiff.Derivatives.jvp
    rw [jvpInPlace_entry f fp hf _ _ _ _ _ _ _ _ _ hv,
      jvpInPlace_entry _ fp (fun _ _ => rfl) _ _ _ _ _ _ _ _ _ hv]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    unfold jvpVal
    by_cases ho : s.offsets[l] = 0
    · rw [ite_of_pos' ho, ite_of_pos' ho, jvpFx_congr f fp hf x s fxb 0 fx l ho]
    · rw [ite_of_neg' ho, ite_of_neg' ho]

end SciLeanReborn.Spec.FinDiff.Derivatives
