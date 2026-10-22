module

public import SciLeanReborn.ODE.Internal.Impl.Attempt
public import SciLeanReborn.ODE.Internal.Impl.Control
public import SciLeanReborn.ODE.Internal.Spec.Step
public import SciLeanReborn.ODE.Internal.Spec.Vec
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the attempt kernels at `ℝ`, for a general state `X`

The state is a general `X` with `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` and the
kernels' `[CopyInto X] [LawfulCopyInto X]` (the Phase 4 recipe); the adaptive Spec instantiates the
lemmas at `ℝ^[I]`.

The in-place kernels of `Impl/Attempt.lean` compute the Theory step and its error estimate.

* `fsalReady_spec`, `firstStageIsDerivative_spec`: what the run-time tests of the tableau shape
  say (`c_{s-1} = 1`, `b_{s-1} = 0`, the last row of `a` below the diagonal equal to `b`, and
  `c₀ = 0`), read off the `req` checks with `req_real`. No theorem about the coefficients of a
  method is needed: the shape is checked at run time.
* `thStages`, `thStep`: the Theory stages and step at the coefficients of a tableau;
  `thStages_zero`: with `c₀ = 0` the first Theory stage is `fp t x`, whatever the step;
  `thStages_last`: with the FSAL shape the last Theory stage is `fp (t + h)` of the Theory step.
* `embeddedEstimate_eq`, `attemptEmbedded_eq`: the embedded kernel returns the Theory step and the
  estimate `h • ∑ᵢ eᵢ • kᵢ`; `attemptEmbedded_fsal` is the FSAL post-condition,
  `stepErrorEmbedded_eq` the Theory form of the one-shot estimate and `attemptEmbedded_contract`
  is what the adaptive loop needs, for `Impl.ODE.step` and `Impl.ODE.stepError` of a method with an
  embedded solution.
* `swapFirst_eq`, `attemptDoubling_eq`, `attemptDoubling_contract`: the step doubling kernel
  returns the Theory step and `fac • (two half steps − the full step)`, with and without reuse of
  stage 0, and keeps stage 0 in `ks[0]`; `attemptDoubling_fsal` is its FSAL post-condition.
* `rcoNatLoop_add_sum_from`, `forAllIn'_add_sum_from`, `rcoNatLoop_and`, `forAllIn'_and`: the loop
  lemmas the above need for ranges `a...m` and for `&&` accumulators.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean SciLeanReborn.ODE

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-! ### Loops over `a...m` -/

/-- The loop of `forAllInRcoNatLoop (a...m)` from `i`, with a body that adds `c j` to the
accumulator, returns the accumulator plus `∑ j ∈ [i, m), c j` (`rcoNatLoop_add_sum` for a range that
does not start at `0`).
Proof: routine (induction on `m - i`). -/
theorem rcoNatLoop_add_sum_from {β : Type} [AddCommMonoid β] (a m : ℕ) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (a...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    ∀ (k i : ℕ) (hlo : a ≤ i), m - i = k → ∀ acc,
      Meta.ForAll.forAllInRcoNatLoop (a...m : Std.Rco ℕ) i hlo acc g =
        acc + ∑ j ∈ Finset.Ico i m, c j := by
  intro k
  induction k with
  | zero =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rename_i h
      change i < m at h
      omega
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero]
  | succ k ih =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rw [ih (i + 1) _ (by omega), hg, Finset.sum_eq_sum_Ico_succ_bot (by omega : i < m),
        add_assoc]
    · rename_i h
      change ¬ i < m at h
      omega

/-- A `for_all_fast` loop over `a...m` whose body adds `c j` to the accumulator returns the
initial value plus `∑ j ∈ [a, m), c j`. Proof: routine (`rcoNatLoop_add_sum_from`). -/
theorem forAllIn'_add_sum_from {β : Type} [AddCommMonoid β] (a m : ℕ) (init : β) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (a...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    Meta.ForAll.ForAllIn'.forAllIn' (a...m : Std.Rco ℕ) init g =
      init + ∑ j ∈ Finset.Ico a m, c j :=
  rcoNatLoop_add_sum_from a m c g hg (m - a) a (Nat.le_refl a) rfl init

/-- The loop of `forAllInRcoNatLoop (0...m)` from `i` with a body `acc && q j` is `true` iff the
accumulator is and `q j` holds for `i ≤ j < m`. Proof: routine (induction on `m - i`). -/
theorem rcoNatLoop_and (m : ℕ) (q : ℕ → Bool) (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → Bool → Bool)
    (hg : ∀ j hj acc, g j hj acc = (acc && q j)) :
    ∀ (k i : ℕ) (hlo : 0 ≤ i), m - i = k → ∀ acc,
      Meta.ForAll.forAllInRcoNatLoop (0...m : Std.Rco ℕ) i hlo acc g = true ↔
        acc = true ∧ ∀ j, i ≤ j → j < m → q j = true := by
  intro k
  induction k with
  | zero =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rename_i h
      change i < m at h
      omega
    · exact ⟨fun h => ⟨h, fun j hj hjm => by omega⟩, fun h => h.1⟩
  | succ k ih =>
    intro i hlo hk acc
    unfold Meta.ForAll.forAllInRcoNatLoop
    split
    · rw [ih (i + 1) _ (by omega), hg]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(Bool.and_eq_true _ _ |>.mp h1).1, fun j hj hjm => ?_⟩
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact (Bool.and_eq_true _ _ |>.mp h1).2
        · exact h2 j hlt hjm
      · rintro ⟨h1, h2⟩
        exact ⟨(Bool.and_eq_true _ _).mpr ⟨h1, h2 i le_rfl ‹_›⟩, fun j hj hjm => h2 j (by omega) hjm⟩
    · rename_i h
      change ¬ i < m at h
      omega

/-- A `for_all_fast` loop over `0...m` with a body `acc && q j` is `true` iff the initial value is
and `q j` holds for all `j < m`. Proof: routine (`rcoNatLoop_and`). -/
theorem forAllIn'_and (m : ℕ) (init : Bool) (q : ℕ → Bool)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → Bool → Bool)
    (hg : ∀ j hj acc, g j hj acc = (acc && q j)) :
    Meta.ForAll.ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) init g = true ↔
      init = true ∧ ∀ j, j < m → q j = true := by
  have := rcoNatLoop_and m q g hg (m - 0) 0 (Nat.le_refl 0) rfl init
  change Meta.ForAll.forAllInRcoNatLoop (0...m : Std.Rco ℕ) 0 (Nat.le_refl 0) init g = true ↔ _
  simpa using this

/-! ### The shape tests of the tableau -/

/-- The first-stage test `firstStageIsDerivative` says `c₀ = 0` (and `0 < s`).
Proof: routine (`req_real`). -/
theorem firstStageIsDerivative_spec {s : ℕ} (tab : Tableau ℝ s)
    (h : Impl.ODE.firstStageIsDerivative tab = true) :
    ∃ hs : 0 < s, tab.c[(⟨0, hs⟩ : Fin s)] = 0 := by
  unfold Impl.ODE.firstStageIsDerivative at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    simpa [Spec.LinearAlgebra.req_real, Tensor.getElem_eq_get] using h
  · exact absurd h (by simp)

/-- The tableau shape test `fsalReady` says `c_{s-1} = 1`, `b_{s-1} = 0` and `a_{s-1,j} = b_j` for
`j < s - 1` (and `0 < s`). Proof: routine (`forAllIn'_and`, `req_real`,
`get_reindex_flatIndex`). -/
theorem fsalReady_spec {s : ℕ} (tab : Tableau ℝ s) (h : Impl.ODE.fsalReady tab = true) :
    ∃ hs : 0 < s, tab.c[(⟨s - 1, by omega⟩ : Fin s)] = 1 ∧ tab.b[(⟨s - 1, by omega⟩ : Fin s)] = 0 ∧
      ∀ j : Fin s, j.val < s - 1 → tab.a[(⟨s - 1, by omega⟩ : Fin s), j] = tab.b[j] := by
  unfold Impl.ODE.fsalReady at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    simp only [Id.run, pure, bind] at h
    obtain ⟨hhead, hall⟩ := (forAllIn'_and (s - 1) _
      (fun j => if hj : j < s then Impl.LinearAlgebra.req
        ((tab.a.reindex (J := Fin (s * s))).get (Impl.ODE.flatIndex s (s - 1) j (by omega) hj))
        (tab.b.get ⟨j, hj⟩) else true) _ (fun j hj acc => by
          have h1 : j < s - 1 := (Std.Rco.mem_iff.mp hj).2
          have hj' : j < s := by omega
          simp [hj'])).mp h
    simp only [Bool.and_eq_true, Spec.LinearAlgebra.req_real, decide_eq_true_eq] at hhead
    obtain ⟨⟨-, hc⟩, hb⟩ := hhead
    refine ⟨by simpa [Tensor.getElem_eq_get] using hc, by simpa [Tensor.getElem_eq_get] using hb,
      fun j hj => ?_⟩
    have := hall j.val hj
    simp only [j.isLt, dite_true, Spec.LinearAlgebra.req_real, decide_eq_true_eq,
      get_reindex_flatIndex] at this
    simpa [Tensor.getElem_eq_get] using this
  · exact absurd h (by simp)

/-! ### The Theory stages and step of a tableau -/

/-- The Theory stages `rkStages` at the coefficients of the tableau `tab` (the coefficients enter
as plain functions, GAP(N14)). -/
noncomputable abbrev thStages {s : ℕ} (tab : Tableau ℝ s) (fp : ℝ → X → X) (t h : ℝ)
    (x : X) (j : Fin s) : X :=
  Theory.ODE.rkStages (fun i j => tab.a[i, j]) (fun i => tab.c[i]) fp t h x j

/-- The Theory step `rkStep` at the coefficients of the tableau `tab`. -/
noncomputable abbrev thStep {s : ℕ} (tab : Tableau ℝ s) (fp : ℝ → X → X) (t h : ℝ)
    (x : X) : X :=
  Theory.ODE.rkStep (fun i j : Fin s => tab.a[i, j]) (fun i : Fin s => tab.b[i])
    (fun i : Fin s => tab.c[i]) fp t h x

omit [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- With `c₀ = 0` the first Theory stage is `fp t x`, whatever the step `h`: the reused stage 0 of
an attempt is the right one for the full step and for the half steps.
Proof: routine (`rkStages_eq`; the sum over the stages before stage `0` is empty). -/
theorem thStages_zero {s : ℕ} (tab : Tableau ℝ s) (fp : ℝ → X → X) (hs : 0 < s)
    (hc : tab.c[(⟨0, hs⟩ : Fin s)] = 0) (t h : ℝ) (x : X) :
    thStages tab fp t h x ⟨0, hs⟩ = fp t x := by
  have hempty : Finset.univ.filter (· < (⟨0, hs⟩ : Fin s)) = ∅ := by
    ext j; simp [Fin.lt_def]
  unfold thStages
  rw [Theory.ODE.rkStages_eq]
  simp only [hempty, Finset.sum_empty, smul_zero, add_zero, hc, zero_mul]

omit [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- With the FSAL shape (`c_{s-1} = 1`, `b_{s-1} = 0`, last row of `a` below the diagonal equal to
`b`) the last Theory stage is `fp (t + h)` of the Theory step.
Proof: routine (`rkStages_eq`, `Finset.sum_filter_add_sum_filter_not`). -/
theorem thStages_last {s : ℕ} (tab : Tableau ℝ s) (fp : ℝ → X → X) (hs : 0 < s)
    (hc : tab.c[(⟨s - 1, by omega⟩ : Fin s)] = 1) (hb : tab.b[(⟨s - 1, by omega⟩ : Fin s)] = 0)
    (ha : ∀ j : Fin s, j.val < s - 1 → tab.a[(⟨s - 1, by omega⟩ : Fin s), j] = tab.b[j])
    (t h : ℝ) (x : X) :
    thStages tab fp t h x ⟨s - 1, by omega⟩ = fp (t + h) (thStep tab fp t h x) := by
  have key : ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < (⟨s - 1, by omega⟩ : Fin s)),
      tab.a[(⟨s - 1, by omega⟩ : Fin s), j] • thStages tab fp t h x j =
      ∑ i, tab.b[i] • thStages tab fp t h x i := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin s => j < (⟨s - 1, by omega⟩ : Fin s))
      (fun j => tab.b[j] • thStages tab fp t h x j)
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin s => ¬ j < (⟨s - 1, by omega⟩ : Fin s)),
        tab.b[j] • thStages tab fp t h x j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j = ⟨s - 1, by omega⟩ := by
        have h1 := (Finset.mem_filter.mp hj).2
        rw [Fin.lt_def, not_lt] at h1
        have h2 : s - 1 ≤ j.val := h1
        exact Fin.ext (by have := j.isLt; show j.val = s - 1; omega)
      rw [hj', hb, zero_smul]
    rw [hrest, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := (Finset.mem_filter.mp hj).2
    rw [Fin.lt_def] at h1
    rw [ha j h1]
  unfold thStages
  rw [Theory.ODE.rkStages_eq]
  simp only [hc, one_mul]
  exact congrArg (fun v => fp (t + h) (x + h • v)) key

/-! ### The embedded kernel -/

/-- The embedded estimate buffer holds `h • ∑ᵢ eᵢ • ksᵢ`, whatever `err` held (for `s = 0` it is
`x - x = 0`). Proof: routine (`LawfulCopyInto.copyInto_eq`, `axpy_eq_add_smul`, `forAllIn'_add_sum_from` over `1...s`,
`Finset.sum_eq_sum_Ico_succ_bot`). -/
theorem embeddedEstimate_eq [CopyInto X] [LawfulCopyInto X] {s : ℕ} (e : ℝ^[s]) (h : ℝ) (ks : Vector X s) (x err : X) :
    Impl.ODE.embeddedEstimate e h ks x err = h • ∑ i : Fin s, e[i] • ks[i] := by
  unfold Impl.ODE.embeddedEstimate
  split
  · rename_i hs
    simp only [Id.run, pure, bind]
    rw [LawfulCopyInto.copyInto_eq]
    refine (forAllIn'_add_sum_from 1 s ((h * e.get ⟨0, hs⟩) • ks[0])
      (fun j => if hj : j < s then (h * e.get ⟨j, hj⟩) • ks[j] else 0) _ ?_).trans ?_
    · intro j hj acc
      have hj' : j < s := (Std.Rco.mem_iff.mp hj).2
      simp only [hj', dite_true, axpy_eq_add_smul]
    have hsum : ∑ j ∈ Finset.range s, (if hj : j < s then (h * e.get ⟨j, hj⟩) • ks[j] else 0) =
        h • ∑ i : Fin s, e[i] • ks[i] := by
      rw [Finset.sum_range, Finset.smul_sum]
      simp only [Fin.is_lt, dite_true, smul_smul, Tensor.getElem_eq_get, Fin.getElem_fin]
    rw [← hsum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hs]
    simp [hs]
  · rename_i hs
    have h0 : s = 0 := by omega
    subst h0
    rw [axpy_eq_add_smul, LawfulCopyInto.copyInto_eq]
    simp

/-- The embedded kernel computes the Theory stages, the Theory step and the estimate
`h • ∑ᵢ eᵢ • kᵢ`: if the stages below `i0` in `ks` are the Theory stages, then the returned stages
all are, the candidate is `rkStep` at the coefficients of `tab`, and the estimate is
`h • ∑ᵢ eᵢ • rkStages … i`, for an in-place `f` that computes `fp`.
Proof: routine (`stages_eq`, `combine_eq`, `embeddedEstimate_eq`, as `stepWith_eq_rkStep`). -/
theorem attemptEmbedded_eq [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (e : ℝ^[s])
    (f : ℝ → X → X → X) (fp : ℝ → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X) (i0 : ℕ)
    (ks : Vector X s) (arg err : X)
    (hks : ∀ j : Fin s, j.val < i0 → ks[(j : ℕ)] = thStages tab fp t h x j) :
    let r := Impl.ODE.attemptEmbedded tab e f t h x i0 ks arg err
    (∀ j : Fin s, r.1[(j : ℕ)] = thStages tab fp t h x j) ∧ r.2.1 = thStep tab fp t h x ∧
      r.2.2 = h • ∑ i : Fin s, e[i] • thStages tab fp t h x i := by
  have hk := stages_eq tab f fp hf t h x i0 ks arg hks
  unfold Impl.ODE.attemptEmbedded
  rcases hst : Impl.ODE.stages tab f t h x i0 ks arg with ⟨ks', arg'⟩
  rw [hst] at hk
  simp only []
  refine ⟨hk, ?_, ?_⟩
  · rw [combine_eq]
    simp only [thStep, Theory.ODE.rkStep, Theory.ODE.rkIncrement]
    congr 3
    funext i
    rw [Fin.getElem_fin, ← hk i]
  · rw [embeddedEstimate_eq]
    congr 2
    funext i
    rw [Fin.getElem_fin, show ks'[(i : ℕ)] = thStages tab fp t h x i from hk i]

/-- The FSAL post-condition of the embedded kernel: when `fsalReady tab`, the last returned stage
is `fp (t + h)` of the candidate `x'`, because its stage argument is `x'` (`a_{s-1,j} = b_j`,
`b_{s-1} = 0`, `c_{s-1} = 1`, read off the run-time test by `fsalReady_spec`; nothing is assumed
about the coefficients of any method).
Proof: routine (`attemptEmbedded_eq`, `thStages_last`). -/
theorem attemptEmbedded_fsal [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (e : ℝ^[s])
    (f : ℝ → X → X → X) (fp : ℝ → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X) (i0 : ℕ)
    (ks : Vector X s) (arg err : X)
    (hks : ∀ j : Fin s, j.val < i0 → ks[(j : ℕ)] = thStages tab fp t h x j)
    (hfsal : Impl.ODE.fsalReady tab = true) (hs : 0 < s) :
    let r := Impl.ODE.attemptEmbedded tab e f t h x i0 ks arg err
    (r.1)[s - 1]' (by omega) = fp (t + h) r.2.1 := by
  obtain ⟨hs', hc, hb, ha⟩ := fsalReady_spec tab hfsal
  obtain ⟨hk, hx, -⟩ := attemptEmbedded_eq tab e f fp hf t h x i0 ks arg err hks
  show (Impl.ODE.attemptEmbedded tab e f t h x i0 ks arg err).1[(⟨s - 1, by omega⟩ : Fin s).val] = _
  rw [hk ⟨s - 1, by omega⟩, hx]
  exact thStages_last tab fp hs hc hb ha t h x

/-- The embedded error estimate of the one-shot `stepErrorEmbedded` is `h • ∑ᵢ (b − b̂)ᵢ • kᵢ` of
the Theory stages. Proof: routine (`stages_eq` from `i0 = 0`, `combine_eq`). -/
theorem stepErrorEmbedded_eq [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (bh : ℝ^[s])
    (f : ℝ → X → X → X) (fp : ℝ → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X) :
    Impl.ODE.stepErrorEmbedded tab bh f t h x =
      h • ∑ i : Fin s, (tab.b - bh)[i] • thStages tab fp t h x i := by
  have hk := stages_eq tab f fp hf t h x 0 (Vector.replicate s 0) 0
    (fun j hj => absurd hj (Nat.not_lt_zero _))
  unfold Impl.ODE.stepErrorEmbedded
  rcases hst : Impl.ODE.stages tab f t h x 0 (Vector.replicate s 0) 0 with ⟨ks, arg⟩
  rw [hst] at hk
  change Impl.ODE.combine (tab.b - bh) h ks 0 arg = _
  rw [combine_eq, zero_add]
  congr 2
  funext i
  rw [Fin.getElem_fin, show ks[(i : ℕ)] = thStages tab fp t h x i from hk i]

/-- What the adaptive loop needs of `attemptEmbedded`, for a method with an embedded solution
`bh`, `e = b − b̂` and `i0 = 1` iff the first stage is reused (`reuse` is `firstStageIsDerivative`,
and then `ks[0] = fp t x`): the candidate is `Impl.ODE.step`, the estimate is
`Impl.ODE.stepError`, stage 0 is again `fp t x` afterwards, and when `fsalReady` the last stage is
`fp (t + h)` of the candidate.
Proof: routine (`attemptEmbedded_eq`, `step_eq_rkStep`, `stepErrorEmbedded_eq`, `thStages_zero`,
`attemptEmbedded_fsal`). -/
theorem attemptEmbedded_contract [CopyInto X] [LawfulCopyInto X] (method : Method ℝ) (bh : ℝ^[method.stages])
    (hbh : method.tableau.bHat = some bh) (e : ℝ^[method.stages])
    (he : e = method.tableau.b - bh) (f : ℝ → X → X → X)
    (fp : ℝ → X → X) (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X)
    (ks : Vector X method.stages) (arg err : X) (reuse : Bool)
    (hreuse : Impl.ODE.firstStageIsDerivative method.tableau = reuse)
    (hks0 : reuse = true → ∀ hs : 0 < method.stages, ks[0]'hs = fp t x) :
    let r := Impl.ODE.attemptEmbedded method.tableau e f t h x (if reuse then 1 else 0) ks arg err
    r.2.1 = Impl.ODE.step method fp t h x ∧ r.2.2 = Impl.ODE.stepError method fp t h x ∧
      (reuse = true → ∀ hs : 0 < method.stages, (r.1)[0]'hs = fp t x) ∧
      (Impl.ODE.fsalReady method.tableau = true → ∀ hs : 0 < method.stages,
        (r.1)[method.stages - 1]' (by omega) = fp (t + h) r.2.1) := by
  have hks : ∀ j : Fin method.stages, j.val < (if reuse then 1 else 0) →
      ks[(j : ℕ)] = thStages method.tableau fp t h x j := by
    intro j hj
    by_cases hr : reuse = true
    · have hj0 : j.val = 0 := by simpa [hr] using hj
      have hs : 0 < method.stages := by have := j.isLt; omega
      obtain ⟨_, hc⟩ := firstStageIsDerivative_spec method.tableau (hreuse.trans hr)
      have hj' : j = ⟨0, hs⟩ := Fin.ext hj0
      subst hj'
      rw [thStages_zero method.tableau fp hs hc t h x]
      exact hks0 hr hs
    · simp [hr] at hj
  obtain ⟨hk, hx, hee⟩ := attemptEmbedded_eq method.tableau e f fp hf t h x (if reuse then 1 else 0)
    ks arg err hks
  refine ⟨hx.trans (step_eq_rkStep method fp t h x).symm, ?_, ?_, ?_⟩
  · rw [hee, he]
    simp only [Impl.ODE.stepError, hbh]
    let : CopyInto X := Impl.ODE.copyByValue
    have : LawfulCopyInto (X) := copyByValue_lawful _
    exact (stepErrorEmbedded_eq method.tableau bh _ fp (fun _ _ _ => rfl) t h x).symm
  · intro hr hs
    obtain ⟨_, hc⟩ := firstStageIsDerivative_spec method.tableau (hreuse.trans hr)
    have := hk ⟨0, hs⟩
    rw [thStages_zero method.tableau fp hs hc t h x] at this
    exact this
  · intro hfsal hs
    exact attemptEmbedded_fsal method.tableau e f fp hf t h x _ ks arg err hks hfsal hs

/-! ### The step doubling kernel -/

omit [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- `swapFirst` returns the old first buffer and the vector with the new one in its place (for
`s = 0` the vector is unchanged). Proof: routine (`vector_swapAt_eq`). -/
theorem swapFirst_eq {s : ℕ} (ks : Vector X s) (v : X) :
    Impl.ODE.swapFirst ks v =
      if hs : 0 < s then (ks[0]'hs, ks.set 0 v hs) else (v, ks) := by
  unfold Impl.ODE.swapFirst
  split
  · rename_i hs
    simp only [vector_swapAt_eq]
  · rename_i hs
    simp only []

/-- The step doubling kernel computes the Theory stages of the full step, the Theory step and the
estimate `fac • (two half steps − the full step)`, with and without reuse of stage 0: if `reuse`
then stage 0 is `fp t x` (and `c₀ = 0`, so it is the first stage of the full step and of the first
half step). The returned stages are the stages of the full step, so with `reuse` the returned
`ks[0]` is `fp t x` again.
Proof: routine (the five `stages`/`combine`/`addCombination` calls one after the other by
`stages_eq`, `combine_eq`, `addCombination_eq`; the swaps of `ks[0]` with `aux` only park stage 0
and are undone). -/
theorem attemptDoubling_eq [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (fac : ℝ)
    (f : ℝ → X → X → X) (fp : ℝ → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X) (reuse : Bool)
    (ks : Vector X s) (arg err aux : X)
    (hreuse : reuse = true → ∀ hs : 0 < s, tab.c[(⟨0, hs⟩ : Fin s)] = 0 ∧ ks[0]'hs = fp t x) :
    let r := Impl.ODE.attemptDoubling tab fac f t h x reuse ks arg err aux
    (∀ j : Fin s, r.1[(j : ℕ)] = thStages tab fp t h x j) ∧ r.2.1 = thStep tab fp t h x ∧
      r.2.2.1 = fac • (thStep tab fp (t + h / 2) (h / 2) (thStep tab fp t (h / 2) x) +
        (-1 : ℝ) • thStep tab fp t h x) := by
  unfold Impl.ODE.attemptDoubling
  simp only []
  -- stage 0 of every step is `fp t x` when it is reused
  have hzero : reuse = true → ∀ (hs : 0 < s) (h' : ℝ), thStages tab fp t h' x ⟨0, hs⟩ = fp t x :=
    fun hr hs h' => thStages_zero tab fp hs (hreuse hr hs).1 t h' x
  generalize hi0 : (if reuse = true then 1 else 0 : ℕ) = i0
  have hks1 : ∀ j : Fin s, j.val < i0 → ks[(j : ℕ)] = thStages tab fp t (h / 2) x j := by
    intro j hj
    by_cases hr : reuse = true
    · have hj0 : j.val = 0 := by simp only [hr, ite_true] at hi0; omega
      have hs : 0 < s := by have := j.isLt; omega
      have hj' : j = ⟨0, hs⟩ := Fin.ext hj0
      subst hj'
      rw [hzero hr hs]
      exact (hreuse hr hs).2
    · simp [hr] at hi0
      omega
  have f1 := stages_eq tab f fp hf t (h / 2) x i0 ks arg hks1
  generalize hS1 : Impl.ODE.stages tab f t (h / 2) x i0 ks arg = S1 at f1 ⊢
  have f2 : Impl.ODE.combine tab.b (h / 2) S1.1 x err = thStep tab fp t (h / 2) x := by
    rw [combine_eq]
    simp only [thStep, Theory.ODE.rkStep, Theory.ODE.rkIncrement]
    congr 3
    funext i
    rw [Fin.getElem_fin, show S1.1[(i : ℕ)] = thStages tab fp t (h / 2) x i from f1 i]
  generalize hE1 : Impl.ODE.combine tab.b (h / 2) S1.1 x err = E1 at f2 ⊢
  generalize hP : (if reuse = true then Impl.ODE.swapFirst S1.1 aux else (aux, S1.1)) = P
  have f4 := stages_eq tab f fp hf (t + h / 2) (h / 2) E1 0 P.2 S1.2
    (fun j hj => absurd hj (Nat.not_lt_zero _))
  generalize hS3 : Impl.ODE.stages tab f (t + h / 2) (h / 2) E1 0 P.2 S1.2 = S3 at f4 ⊢
  have f5 : Impl.ODE.addCombination tab.b (h / 2) S3.1 E1 =
      thStep tab fp (t + h / 2) (h / 2) E1 := by
    rw [addCombination_eq]
    simp only [thStep, Theory.ODE.rkStep, Theory.ODE.rkIncrement]
    congr 3
    funext i
    rw [Fin.getElem_fin, show S3.1[(i : ℕ)] = thStages tab fp (t + h / 2) (h / 2) E1 i from f4 i]
  generalize hE2 : Impl.ODE.addCombination tab.b (h / 2) S3.1 E1 = E2 at f5 ⊢
  generalize hQ : (if reuse = true then Impl.ODE.swapFirst S3.1 P.1 else (P.1, S3.1)) = Q
  have hks5 : ∀ j : Fin s, j.val < i0 → Q.2[(j : ℕ)] = thStages tab fp t h x j := by
    intro j hj
    by_cases hr : reuse = true
    · have hj0 : j.val = 0 := by simp only [hr, ite_true] at hi0; omega
      have hs : 0 < s := by have := j.isLt; omega
      have hj' : j = ⟨0, hs⟩ := Fin.ext hj0
      subst hj'
      rw [hzero hr hs]
      simp only [hr, ite_true, swapFirst_eq, hs, dite_true] at hQ hP
      subst hQ
      simp only []
      rw [Vector.getElem_set_self]
      subst hP
      simp only []
      exact (f1 ⟨0, hs⟩).trans (hzero hr hs (h / 2))
    · simp [hr] at hi0
      omega
  have f6 := stages_eq tab f fp hf t h x i0 Q.2 S3.2 hks5
  generalize hS5 : Impl.ODE.stages tab f t h x i0 Q.2 S3.2 = S5 at f6 ⊢
  have f7 : Impl.ODE.combine tab.b h S5.1 x S5.2 = thStep tab fp t h x := by
    rw [combine_eq]
    simp only [thStep, Theory.ODE.rkStep, Theory.ODE.rkIncrement]
    congr 3
    funext i
    rw [Fin.getElem_fin, show S5.1[(i : ℕ)] = thStages tab fp t h x i from f6 i]
  generalize hX : Impl.ODE.combine tab.b h S5.1 x S5.2 = Xc at f7 ⊢
  refine ⟨f6, f7, ?_⟩
  simp only [axpy_eq_add_smul]
  rw [f7, f5, f2]

/-- The FSAL post-condition of the step doubling kernel: when `fsalReady tab`, the last returned
stage is `fp (t + h)` of the candidate, because the returned stages are those of the full step
(read off the run-time test by `fsalReady_spec`, as for `attemptEmbedded_fsal`).
Proof: routine (`attemptDoubling_eq`, `thStages_last`). -/
theorem attemptDoubling_fsal [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (fac : ℝ)
    (f : ℝ → X → X → X) (fp : ℝ → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X) (reuse : Bool)
    (ks : Vector X s) (arg err aux : X)
    (hreuse : reuse = true → ∀ hs : 0 < s, tab.c[(⟨0, hs⟩ : Fin s)] = 0 ∧ ks[0]'hs = fp t x)
    (hfsal : Impl.ODE.fsalReady tab = true) (hs : 0 < s) :
    let r := Impl.ODE.attemptDoubling tab fac f t h x reuse ks arg err aux
    (r.1)[s - 1]' (by omega) = fp (t + h) r.2.1 := by
  obtain ⟨hs', hc, hb, ha⟩ := fsalReady_spec tab hfsal
  obtain ⟨hk, hx, -⟩ := attemptDoubling_eq tab fac f fp hf t h x reuse ks arg err aux hreuse
  show (Impl.ODE.attemptDoubling tab fac f t h x reuse ks arg err aux).1[
    (⟨s - 1, by omega⟩ : Fin s).val] = _
  rw [hk ⟨s - 1, by omega⟩, hx]
  exact thStages_last tab fp hs hc hb ha t h x

/-- What the adaptive loop needs of `attemptDoubling`, for a method without an embedded solution
(`method.tableau.bHat = none`), `fac = 2ᵖ / (2ᵖ − 1)` as `stepErrorDoubling` computes it, and
`reuse` the first-stage test `firstStageIsDerivative` (then `ks[0] = fp t x`): the candidate is
`Impl.ODE.step`, the estimate is `Impl.ODE.stepError`, and with `reuse` the returned `ks[0]` is
`fp t x` again. Without `reuse` all stages are recomputed.
Proof: routine (`attemptDoubling_eq`, `step_eq_rkStep`, `axpy_eq_add_smul`). -/
theorem attemptDoubling_contract [CopyInto X] [LawfulCopyInto X] (method : Method ℝ) (hbh : method.tableau.bHat = none) (fac : ℝ)
    (hfac : fac = (((2 : ℕ) ^ method.order : ℕ) : ℝ) / ((((2 : ℕ) ^ method.order : ℕ) : ℝ) - 1))
    (f : ℝ → X → X → X) (fp : ℝ → X → X)
    (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X)
    (ks : Vector X method.stages) (arg err aux : X) (reuse : Bool)
    (hreuse : Impl.ODE.firstStageIsDerivative method.tableau = reuse)
    (hks0 : reuse = true → ∀ hs : 0 < method.stages, ks[0]'hs = fp t x) :
    let r := Impl.ODE.attemptDoubling method.tableau fac f t h x reuse ks arg err aux
    r.2.1 = Impl.ODE.step method fp t h x ∧ r.2.2.1 = Impl.ODE.stepError method fp t h x ∧
      (reuse = true → ∀ hs : 0 < method.stages, (r.1)[0]'hs = fp t x) := by
  have hr0 : reuse = true → ∀ hs : 0 < method.stages,
      method.tableau.c[(⟨0, hs⟩ : Fin method.stages)] = 0 ∧ ks[0]'hs = fp t x := by
    intro hr hs
    obtain ⟨_, hc⟩ := firstStageIsDerivative_spec method.tableau (hreuse.trans hr)
    exact ⟨hc, hks0 hr hs⟩
  obtain ⟨hk, hx, hee⟩ := attemptDoubling_eq method.tableau fac f fp hf t h x reuse ks arg err aux hr0
  refine ⟨hx.trans (step_eq_rkStep method fp t h x).symm, ?_, ?_⟩
  · rw [hee, hfac]
    simp only [Impl.ODE.stepError, hbh, Impl.ODE.stepErrorDoubling, axpy_eq_add_smul, step_eq_rkStep]
  · intro hr hs
    obtain ⟨_, hc⟩ := firstStageIsDerivative_spec method.tableau (hreuse.trans hr)
    have := hk ⟨0, hs⟩
    rw [thStages_zero method.tableau fp hs hc t h x] at this
    exact this

end SciLeanReborn.Spec.ODE
