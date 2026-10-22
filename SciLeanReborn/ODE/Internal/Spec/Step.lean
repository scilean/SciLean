module

public import SciLeanReborn.ODE.Internal.Impl.Step
public import SciLeanReborn.ODE.Internal.Spec.Tableau
public import SciLeanReborn.ODE.Internal.Spec.Vec
public import SciLeanReborn.ODE.Internal.Theory.Polynomial
public import SciLeanReborn.ODE.Internal.Theory.RungeKutta

/-!
# Spec: the single Runge–Kutta step at `ℝ`, for a general state `X`

The states are a general `X` with `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`
(NumLean's priority-50 bridge gives the library's `AddGroupOps X`, `Module ℝ X` its `SMul ℝ X`), and
`[CopyInto X] [LawfulCopyInto X]` for the in-place kernels. `ℝ^[I]`, the product and `ℝ^[I, J]` are
instances.

The in-place stage kernel `Impl.ODE.stages` computes the stages of the Theory recurrence
`Theory.ODE.rkStages`, and `Impl.ODE.step` is `Theory.ODE.rkStep` at the coefficients of the
tableau; `step_eq` is the base statement.

* `stageArg_eq`, `combine_eq`: the two loops at `ℝ` (`axpy_eq_add_smul`, `LawfulCopyInto.copyInto_eq`).
* `stages_eq`: the invariant form, stages below `i0` given (Phase 3 uses it with `i0 = 1`).
* `stepWith_eq_rkStep`, `step_eq_rkStep`, `step_eq`, and the formulas `step_euler`, `step_midpoint`,
  `step_heun`, `step_ralston`, `step_heunEuler` (coefficients in `Spec/Tableau.lean`).

The loop lemmas `rcoNatLoop_add_sum` and `forAllIn'_add_sum` are those of `Spec.Quad`, restated
here so that the ODE area does not import the quadrature specs.
-/

@[expose] public section

namespace SciLeanReborn.Spec.ODE

open NumLean SciLeanReborn.ODE

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

/-! ### `for_all_fast` loops over `0...m` -/

/-- The loop of `forAllInRcoNatLoop (0...m)` from `i`, with a body that adds `c j` to the
accumulator, returns the accumulator plus `∑ j ∈ [i, m), c j` (as `Spec.Quad.rcoNatLoop_add_sum`).
Proof: routine (induction on `m - i`). -/
theorem rcoNatLoop_add_sum {β : Type} [AddCommMonoid β] (m : ℕ) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    ∀ (k i : ℕ) (hlo : 0 ≤ i), m - i = k → ∀ acc,
      Meta.ForAll.forAllInRcoNatLoop (0...m : Std.Rco ℕ) i hlo acc g =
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

/-- A `for_all_fast` loop over `0...m` whose body adds `c j` to the accumulator returns the
initial value plus `∑ j < m, c j`.
Proof: routine (`rcoNatLoop_add_sum`). -/
theorem forAllIn'_add_sum {β : Type} [AddCommMonoid β] (m : ℕ) (init : β) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    Meta.ForAll.ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) init g =
      init + ∑ j ∈ Finset.range m, c j := by
  rw [Finset.range_eq_Ico]
  exact rcoNatLoop_add_sum m c g hg m 0 (Nat.zero_le _) (by omega) init

/-! ### Kernels at `ℝ` -/

/-- Reading the flat row-major copy of `a` at `flatIndex s i j` reads the entry `(i, j)`.
Proof: routine (both read the storage at offset `i * s + j`). -/
theorem get_reindex_flatIndex {s : ℕ} (a : ℝ^[s, s]) (i j : ℕ) (hi : i < s) (hj : j < s) :
    (a.reindex (J := Fin (s * s))).get (Impl.ODE.flatIndex s i j hi hj) =
      a[(⟨i, hi⟩ : Fin s), (⟨j, hj⟩ : Fin s)] := by
  simp [Tensor.reindex, Tensor.get, Tensor.getElem_eq_get]
  congr 1
  simp [Tensor.offset, Impl.ODE.flatIndex, toFin]
  ring

/-- A sum over `j < i` of a function on `Fin s`, written over `Finset.range i` (as the loops
produce it) and over `Fin s` filtered by `· < i` (as `Theory.ODE.rkStages` reads it).
Proof: routine (`Finset.sum_bij'` with `Fin.val`). -/
theorem sum_range_dite_eq_sum_filter {E : Type} [AddCommMonoid E] {s i : ℕ} (hi : i < s)
    (g : Fin s → E) :
    ∑ j ∈ Finset.range i, (if hj : j < s then g ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (· < (⟨i, hi⟩ : Fin s)), g j := by
  refine Finset.sum_bij' (fun j hj => ⟨j, by have := Finset.mem_range.mp hj; omega⟩)
    (fun j _ => j.val) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simpa [Fin.lt_def] using Finset.mem_range.mp hj
  · intro j hj
    simpa [Fin.lt_def] using hj
  · intro j hj
    rfl
  · intro j hj
    rfl
  · intro j hj
    have : j < s := by have := Finset.mem_range.mp hj; omega
    simp [this]

/-- The stage argument `x + ∑ⱼ<ᵢ (h * aᵢⱼ) • ksⱼ` at `ℝ`, read from the flat copy `a`.
Proof: routine (`LawfulCopyInto.copyInto_eq`, `axpy_eq_add_smul`, `forAllIn'_add_sum`). -/
theorem stageArg_eq
    [CopyInto X] [LawfulCopyInto X] {s : ℕ} (a : ℝ^[s * s]) (h : ℝ) (ks : Vector X s) (x : X)
    (i : ℕ) (hi : i < s) (arg : X) :
    Impl.ODE.stageArg a h ks x i hi arg =
      x + ∑ j ∈ Finset.range i,
        (if hj : j < s then (h * a.get (Impl.ODE.flatIndex s i j hi hj)) • ks[j] else 0) := by
  unfold Impl.ODE.stageArg
  simp only [Id.run, pure, bind]
  rw [LawfulCopyInto.copyInto_eq]
  refine forAllIn'_add_sum i x _ _ ?_
  intro j hj acc
  have hj' : j < s := Nat.lt_trans (Std.Rco.mem_iff.mp hj).2 hi
  simp only [hj', dite_true, axpy_eq_add_smul]

/-- `combine w h ks x dst` is `x + h • ∑ᵢ wᵢ • ksᵢ`, whatever `dst` holds.
Proof: routine (`LawfulCopyInto.copyInto_eq`, `axpy_eq_add_smul`, `forAllIn'_add_sum`, `Finset.smul_sum`). -/
theorem combine_eq
    [CopyInto X] [LawfulCopyInto X] {s : ℕ} (w : ℝ^[s]) (h : ℝ) (ks : Vector X s) (x dst : X) :
    Impl.ODE.combine w h ks x dst = x + h • ∑ i : Fin s, w[i] • ks[i] := by
  unfold Impl.ODE.combine
  simp only [Id.run, pure, bind]
  rw [LawfulCopyInto.copyInto_eq]
  refine (forAllIn'_add_sum s x
    (fun j => if hj : j < s then (h * w.get ⟨j, hj⟩) • ks[j] else 0) _ ?_).trans ?_
  · intro j hj acc
    have hj' : j < s := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true, axpy_eq_add_smul]
  · rw [Finset.sum_range, Finset.smul_sum]
    simp only [Fin.is_lt, dite_true, smul_smul, Tensor.getElem_eq_get, Fin.getElem_fin]

/-- `addCombination w h ks x` is `x + h • ∑ᵢ wᵢ • ksᵢ`.
Proof: routine (`axpy_eq_add_smul`, `forAllIn'_add_sum`, `Finset.smul_sum`; as `combine_eq` without the
`copyInto`). -/
theorem addCombination_eq {s : ℕ} (w : ℝ^[s]) (h : ℝ) (ks : Vector X s) (x : X) :
    Impl.ODE.addCombination w h ks x = x + h • ∑ i : Fin s, w[i] • ks[i] := by
  unfold Impl.ODE.addCombination
  simp only [Id.run, pure, bind]
  refine (forAllIn'_add_sum s x
    (fun j => if hj : j < s then (h * w.get ⟨j, hj⟩) • ks[j] else 0) _ ?_).trans ?_
  · intro j hj acc
    have hj' : j < s := (Std.Rco.mem_iff.mp hj).2
    simp only [hj', dite_true, axpy_eq_add_smul]
  · rw [Finset.sum_range, Finset.smul_sum]
    simp only [Fin.is_lt, dite_true, smul_smul, Tensor.getElem_eq_get, Fin.getElem_fin]

/-! ### The stages -/

/-- `swapAt` returns the old entry and the vector with the new one in its place.
Proof: routine. -/
theorem vector_swapAt_eq {α : Type} {s : ℕ} (ks : Vector α s) (i : ℕ) (y : α) (hi : i < s) :
    ks.swapAt i y hi = (ks[i], ks.set i y hi) := by
  rcases ks with ⟨ks, rfl⟩
  simp [Vector.set]

/-- The argument of stage `i` is the Theory one, `x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ`, when the stages below
`i` are the Theory stages. The coefficients enter as a plain function `a` with
`ha : a = fun i j => tab.a[i, j]` (GAP(N14): `tab.a[i, j] • …` in the statement times out).
Proof: routine (`stageArg_eq`, `get_reindex_flatIndex`, `sum_range_dite_eq_sum_filter`). -/
theorem stageArg_eq_theory
    [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (a : Fin s → Fin s → ℝ)
    (ha : a = fun i j => tab.a[i, j]) (c : Fin s → ℝ) (fp : ℝ → X → X) (t h : ℝ)
    (x : X) (i : ℕ) (hi : i < s) (ks : Vector X s) (arg : X)
    (hks : ∀ j : Fin s, j.val < i → ks[(j : ℕ)] = Theory.ODE.rkStages a c fp t h x j) :
    Impl.ODE.stageArg (tab.a.reindex (J := Fin (s * s))) h ks x i hi arg =
      x + h • ∑ j ∈ Finset.univ.filter (· < (⟨i, hi⟩ : Fin s)),
        a ⟨i, hi⟩ j • Theory.ODE.rkStages a c fp t h x j := by
  subst ha
  rw [stageArg_eq, Finset.smul_sum, ← sum_range_dite_eq_sum_filter hi]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j < i := Finset.mem_range.mp hj
  have hjs : j < s := by omega
  simp only [hjs, dite_true, get_reindex_flatIndex, smul_smul]
  rw [← hks ⟨j, hjs⟩ hji]

/-- The stage loop from stage `i` with at least `s - i` stages of fuel computes the Theory
stages, when the stages below `i` are already the Theory stages.
Proof: routine (induction on the fuel, `stageArg_eq_theory`, `Theory.ODE.rkStages_eq`). -/
theorem stagesLoop_eq
    [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (f : ℝ → X → X → X)
    (fp : ℝ → X → X) (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X)
    (fuel i : ℕ) (hfuel : s ≤ i + fuel) (ks : Vector X s) (arg : X)
    (hks : ∀ j : Fin s, j.val < i → ks[(j : ℕ)] =
      Theory.ODE.rkStages (fun i j => tab.a[i, j]) (fun i => tab.c[i]) fp t h x j)
    (j : Fin s) :
    (Impl.ODE.stagesLoop (tab.a.reindex (J := Fin (s * s))) tab.c f t h x fuel i ks arg).1[
        (j : ℕ)] =
      Theory.ODE.rkStages (fun i j => tab.a[i, j]) (fun i => tab.c[i]) fp t h x j := by
  induction fuel generalizing i ks arg with
  | zero =>
    exact hks j (by omega)
  | succ fuel ih =>
    unfold Impl.ODE.stagesLoop
    split_ifs with hi
    · simp only [vector_swapAt_eq]
      refine ih (i + 1) (by omega) _ _ fun k hk => ?_
      by_cases hki : k.val = i
      · obtain ⟨k, hk'⟩ := k
        simp only at hki
        subst hki
        rw [Vector.getElem_set_self, hf, stageArg_eq_theory tab _ rfl _ fp t h x k hi ks arg hks,
          Theory.ODE.rkStages_eq]
        rfl
      · rw [Vector.getElem_set_ne _ _ (Ne.symm hki), Vector.getElem_set_ne _ _ (Ne.symm hki)]
        exact hks k (by omega)
    · exact hks j (by omega)

/-- The in-place stage kernel computes the Theory stages: if the stages below `i0` are given as
the Theory stages (none for `i0 = 0`, the first one for an FSAL step at `i0 = 1`), every stage
returned by `stages` is the Theory stage, for an in-place `f` that computes `fp`.
Proof: routine (`stagesLoop_eq`). -/
theorem stages_eq
    [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (f : ℝ → X → X → X)
    (fp : ℝ → X → X) (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X)
    (i0 : ℕ) (ks : Vector X s) (arg : X)
    (hks : ∀ j : Fin s, j.val < i0 → ks[(j : ℕ)] =
      Theory.ODE.rkStages (fun i j => tab.a[i, j]) (fun i => tab.c[i]) fp t h x j)
    (j : Fin s) :
    (Impl.ODE.stages tab f t h x i0 ks arg).1[(j : ℕ)] =
      Theory.ODE.rkStages (fun i j => tab.a[i, j]) (fun i => tab.c[i]) fp t h x j :=
  stagesLoop_eq tab f fp hf t h x (s - i0) i0 (by omega) ks arg hks j

/-! ### The step -/

/-- `stepWith` is the Theory step `rkStep` at the coefficients of the tableau, for an in-place
`f` that computes `fp`. Proof: routine (`stages_eq` from `i0 = 0`, `combine_eq`). -/
theorem stepWith_eq_rkStep
    [CopyInto X] [LawfulCopyInto X] {s : ℕ} (tab : Tableau ℝ s) (f : ℝ → X → X → X)
    (fp : ℝ → X → X) (hf : ∀ t x dx, f t x dx = fp t x) (t h : ℝ) (x : X) :
    Impl.ODE.stepWith tab f t h x =
      Theory.ODE.rkStep (fun i j : Fin s => tab.a[i, j]) (fun i : Fin s => tab.b[i])
        (fun i : Fin s => tab.c[i]) fp t h x := by
  have hk := stages_eq tab f fp hf t h x 0 (Vector.replicate s 0) 0
    (fun j hj => absurd hj (Nat.not_lt_zero _))
  unfold Impl.ODE.stepWith
  rcases hst : Impl.ODE.stages tab f t h x 0 (Vector.replicate s 0) 0 with ⟨ks, arg⟩
  rw [hst] at hk
  change Impl.ODE.combine tab.b h ks x arg = _
  rw [combine_eq]
  simp only [Theory.ODE.rkStep, Theory.ODE.rkIncrement]
  congr 3
  funext i
  rw [Fin.getElem_fin, ← hk i]

/-- `Impl.ODE.step` is the Theory step `rkStep` at the coefficients of `method.tableau`.
Proof: routine (`stepWith_eq_rkStep`). -/
theorem step_eq_rkStep (method : Method ℝ) (f : ℝ → X → X) (t h : ℝ) (x : X) :
    Impl.ODE.step method f t h x =
      Theory.ODE.rkStep (fun i j : Fin method.stages => method.tableau.a[i, j])
        (fun i : Fin method.stages => method.tableau.b[i])
        (fun i : Fin method.stages => method.tableau.c[i]) f t h x :=
  letI : CopyInto X := Impl.ODE.copyByValue
  haveI : LawfulCopyInto X := copyByValue_lawful _
  stepWith_eq_rkStep method.tableau (fun t x _ => f t x) f (fun _ _ _ => rfl) t h x

/-- The base `ODE.step_eq` (stated for `Impl.ODE.step`, which `ODE.step` is): the step is the
Butcher formula with the stages `rkStages`, which satisfy the recurrence. Proof: routine (`step_eq_rkStep`, `Theory.ODE.rkStages_eq`). -/
theorem step_eq (method : Method ℝ) (f : ℝ → X → X) (t h : ℝ) (x : X) :
    ∃ k : Fin method.stages → X,
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      Impl.ODE.step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i :=
  ⟨Theory.ODE.rkStages (fun i j : Fin method.stages => method.tableau.a[i, j])
      (fun i : Fin method.stages => method.tableau.c[i]) f t h x,
    fun i => Theory.ODE.rkStages_eq _ _ f t h x i, step_eq_rkStep method f t h x⟩

/-- The one-step formula of Euler's method. Proof: routine (`step_eq_rkStep`, `rkStep_one`, the
coefficients `euler_b`, `euler_c`). -/
theorem step_euler (f : ℝ → X → X) (t h : ℝ) (x : X) :
    Impl.ODE.step (.euler : Method ℝ) f t h x = x + h • f t x := by
  rw [step_eq_rkStep, euler_b, euler_c]
  refine Eq.trans (Theory.ODE.rkStep_one _ _ _ f t h x) ?_
  simp

/-- The one-step formula of the midpoint method. Proof: routine (`step_eq_rkStep`, `rkStep_two`,
the coefficients `midpoint_b`, `midpoint_c`, `midpoint_a`). -/
theorem step_midpoint (f : ℝ → X → X) (t h : ℝ) (x : X) :
    Impl.ODE.step (.midpoint : Method ℝ) f t h x =
      x + h • f (t + h / 2) (x + (h / 2) • f t x) := by
  rw [step_eq_rkStep, midpoint_b, midpoint_c]
  refine Eq.trans (Theory.ODE.rkStep_two _ _ _ f t h x) ?_
  erw [midpoint_a _ _ rfl rfl]
  simp [smul_smul]
  rw [show t + 2⁻¹ * h = t + h / 2 by ring, show h * 2⁻¹ = h / 2 by ring]

/-- The one-step formula of Heun's method. Proof: routine (`step_eq_rkStep`, `rkStep_two`, the
coefficients `heun_b`, `heun_c`, `heun_a`). -/
theorem step_heun (f : ℝ → X → X) (t h : ℝ) (x : X) :
    Impl.ODE.step (.heun : Method ℝ) f t h x =
      x + (h / 2) • (f t x + f (t + h) (x + h • f t x)) := by
  rw [step_eq_rkStep, heun_b, heun_c]
  refine Eq.trans (Theory.ODE.rkStep_two _ _ _ f t h x) ?_
  erw [heun_a _ _ rfl rfl]
  simp [smul_smul]
  rw [show h * 2⁻¹ = h / 2 by ring]

/-- The one-step formula of Ralston's method. Proof: routine (`step_eq_rkStep`, `rkStep_two`, the
coefficients `ralston_b`, `ralston_c`, `ralston_a`). -/
theorem step_ralston (f : ℝ → X → X) (t h : ℝ) (x : X) :
    Impl.ODE.step (.ralston : Method ℝ) f t h x =
      x + h • ((1 / 4 : ℝ) • f t x +
        (3 / 4 : ℝ) • f (t + 2 * h / 3) (x + (2 * h / 3) • f t x)) := by
  rw [step_eq_rkStep, ralston_b, ralston_c]
  refine Eq.trans (Theory.ODE.rkStep_two _ _ _ f t h x) ?_
  erw [ralston_a _ _ rfl rfl]
  simp [smul_smul]
  rw [show t + 2 / 3 * h = t + 2 * h / 3 by ring, show h * (2 / 3) = 2 * h / 3 by ring]

omit [Module ℝ X] [LawfulAxpy ℝ X] in
/-- Heun–Euler takes the same step as Heun's method: the step reads only `a`, `b`, `c`, which
`heunEuler_tableau` shows equal (only `bHat` differs). Proof: routine (`rfl` after unfolding the
step: both are `stepWith` of tableaux with the same `a`, `b`, `c`). -/
theorem step_heunEuler (f : ℝ → X → X) (t h : ℝ) (x : X) :
    Impl.ODE.step (.heunEuler : Method ℝ) f t h x = Impl.ODE.step (.heun : Method ℝ) f t h x :=
  rfl

/-- Transport of a sum `∑ᵢ Bᵢ Cᵢ^e` along equalities of the coefficient functions. -/
theorem quad_sum_congr {n : ℕ} (B C b c : Fin n → ℝ) (hb : B = b) (hc : C = c) (e : ℕ) :
    ∑ i, B i * C i ^ e = ∑ i, b i * c i ^ e := by
  subst hb hc; rfl

/-- The base `ODE.step_polynomial` (for `Impl.ODE.step`): a method with the quadrature conditions
integrates a polynomial right-hand side of degree `< order` exactly. Proof: routine
(`step_eq_rkStep`, `Theory.ODE.rkStep_polynomial`). -/
theorem step_polynomial (method : Method ℝ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ method.order →
      ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k)
    (a : Fin method.order → X) (t h : ℝ) :
    Impl.ODE.step method (fun s _ => ∑ k : Fin method.order, s ^ (k : ℕ) • a k) t h
        (∑ k : Fin method.order, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k) =
      ∑ k : Fin method.order, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k := by
  rw [step_eq_rkStep]
  exact Theory.ODE.rkStep_polynomial _ _ _ method.order hord a t h

/-- The base `ODE.Method.quadrature_conditions`: the named methods with rational coefficients
satisfy `∑ᵢ bᵢ cᵢ^(k-1) = 1/k` up to their order. Proof: routine (the coefficient lemmas of
`Spec/Tableau.lean`, `interval_cases k`, `Fin.sum_univ_succ`, `norm_num`; `heunEuler` has heun's
`b` and `c`). -/
theorem quadrature_conditions (method : Method ℝ)
    (hm : method = .euler ∨ method = .midpoint ∨ method = .heun ∨ method = .ralston ∨
      method = .heunEuler ∨ method = .rk4 ∨ method = .dopri5) (k : ℕ) (hk : 1 ≤ k)
    (hkp : k ≤ method.order) :
    ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (quad_sum_congr _ _ _ _ euler_b euler_c (k - 1)).trans ?_
    show ∑ i : Fin 1, _ = _
    have hk' : k ≤ 1 := hkp
    interval_cases k
    simp
  · refine (quad_sum_congr _ _ _ _ midpoint_b midpoint_c (k - 1)).trans ?_
    show ∑ i : Fin 2, _ = _
    have hk' : k ≤ 2 := hkp
    interval_cases k <;> simp [Fin.sum_univ_succ]
  · refine (quad_sum_congr _ _ _ _ heun_b heun_c (k - 1)).trans ?_
    show ∑ i : Fin 2, _ = _
    have hk' : k ≤ 2 := hkp
    interval_cases k <;> simp [Fin.sum_univ_succ]
    all_goals norm_num
  · refine (quad_sum_congr _ _ _ _ ralston_b ralston_c (k - 1)).trans ?_
    show ∑ i : Fin 2, _ = _
    have hk' : k ≤ 2 := hkp
    interval_cases k <;> simp [Fin.sum_univ_succ] <;> norm_num
  · refine (quad_sum_congr _ _ _ _ heun_b heun_c (k - 1)).trans ?_
    show ∑ i : Fin 2, _ = _
    have hk' : k ≤ 2 := hkp
    interval_cases k <;> simp [Fin.sum_univ_succ]
    all_goals norm_num
  · refine (quad_sum_congr _ _ _ _ rk4_b rk4_c (k - 1)).trans ?_
    show ∑ i : Fin 4, _ = _
    have hk' : k ≤ 4 := hkp
    interval_cases k <;> simp [Fin.sum_univ_succ] <;> norm_num
  · refine (quad_sum_congr _ _ _ _ dopri5_b dopri5_c (k - 1)).trans ?_
    show ∑ i : Fin 7, _ = _
    have hk' : k ≤ 5 := hkp
    interval_cases k <;> simp [Fin.sum_univ_succ] <;> norm_num

end SciLeanReborn.Spec.ODE
