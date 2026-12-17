/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.Optimization.Internal.Impl.LineSearch
public import SciLean.Optimization.Internal.Theory.LineSearch
public import SciLean.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the line searches at `ℝ`

The point type is a general `X`: the statements that use no law (`LSGood` and the loop lemmas) take
the mixins `Axpy ℝ X` and `Inner ℝ X` of the Impl, and speak of the fused trial `Axpy.axpy α d x`;
the statements about the point `x + α • d` assume `[AddCommGroup X] [Module ℝ X] [LawfulAxpy ℝ X]`
(`axpy_trial`: `Axpy.axpy α d x = x + α • d`).

Every result of `Impl.Optim.lineSearch` is a point `x' = x + α • d` on the search line with the
oracle output `o' = oracle x'` there (`lineSearch_point`), provided the given starting output is
`oracle x`; the fixed step is `x + α • d` and always accepted (`lineSearch_fixed`). With an Armijo
line search (`backtracking`, `strongWolfe`) an accepted result passed `armijoOk`, so it satisfies
the Armijo condition of `Theory.Optim.Armijo` (`lineSearch_backtracking_armijo`,
`lineSearch_strongWolfe_armijo`) and does not increase the value (`lineSearch_le`).
-/

@[expose] public section

namespace SciLean.Spec.Optim

open NumLean SciLean.Optim SciLean.Impl.Optim SciLean.Impl.LinearAlgebra
  SciLean.Spec.LinearAlgebra

variable {X : Type} [Axpy ℝ X] [Inner ℝ X] {O : Type}

/-- A line-search result lies on the search line from `x` along `d` (its point is the fused update
`Axpy.axpy α d x` of the Impl) with the oracle output of its point, and, if it is accepted, passed
the Armijo test `armijoOk c₁ φ0 dφ0`. -/
def LSGood (oracle : X → O) (val : O → ℝ) (c₁ φ0 dφ0 : ℝ) (x d : X)
    (r : LSResult ℝ X O) : Prop :=
  r.x' = Axpy.axpy r.α d x ∧ r.o' = oracle r.x' ∧
    (r.ok = true → armijoOk c₁ φ0 dφ0 r.α (val r.o') = true)

omit [Inner ℝ X] in
/-- One trial `x' = Axpy.axpy α d x` with `o' = oracle x'` satisfies `LSGood` when it is accepted only
after `armijoOk`.
Proof: routine. -/
theorem lsGood_trial (oracle : X → O) (val : O → ℝ) (c₁ φ0 dφ0 α : ℝ) (x d : X)
    (calls : ℕ) (ok : Bool)
    (h : ok = true → armijoOk c₁ φ0 dφ0 α (val (oracle (Axpy.axpy α d x))) = true) :
    LSGood oracle val c₁ φ0 dφ0 x d
      { α, x' := Axpy.axpy α d x, o' := oracle (Axpy.axpy α d x), calls, ok } :=
  ⟨rfl, rfl, h⟩

omit [Inner ℝ X] in
/-- Every result of the backtracking loop satisfies `LSGood`.
Proof: routine (induction on the fuel; every exit is a trial, accepted only after `armijoOk`). -/
theorem lsBacktrackLoop_good (oracle : X → O) (val : O → ℝ) (c₁ ρ φ0 dφ0 : ℝ)
    (x d : X) :
    ∀ (fuel : ℕ) (α : ℝ) (calls : ℕ),
      LSGood oracle val c₁ φ0 dφ0 x d (lsBacktrackLoop oracle val c₁ ρ φ0 dφ0 x d fuel α calls)
  | fuel, α, calls => by
    rw [lsBacktrackLoop.eq_def]
    dsimp only
    split
    · exact lsGood_trial _ _ _ _ _ _ _ _ _ _ fun _ => by assumption
    · split
      · exact lsGood_trial _ _ _ _ _ _ _ _ _ _ fun h => by simp at h
      · exact lsBacktrackLoop_good oracle val c₁ ρ φ0 dφ0 x d _ _ _

/-- Every result of the zoom loop satisfies `LSGood`.
Proof: routine (induction on the fuel; the only accepted exit follows a passed `armijoOk`). -/
theorem lsZoomLoop_good (oracle : X → O) (val : O → ℝ) (grad : O → X)
    (c₁ c₂ margin φ0 dφ0 : ℝ) (x d : X) :
    ∀ (fuel : ℕ) (αlo φlo dφlo αhi φhi dφhi : ℝ) (calls : ℕ),
      LSGood oracle val c₁ φ0 dφ0 x d
        (lsZoomLoop oracle val grad c₁ c₂ margin φ0 dφ0 x d fuel αlo φlo dφlo αhi φhi dφhi calls)
  | fuel, αlo, φlo, dφlo, αhi, φhi, dφhi, calls => by
    rw [lsZoomLoop.eq_def]
    dsimp only
    split
    · split
      · exact lsGood_trial _ _ _ _ _ _ _ _ _ _ fun h => by simp at h
      · exact lsZoomLoop_good oracle val grad c₁ c₂ margin φ0 dφ0 x d _ _ _ _ _ _ _ _
    · rename_i hA
      split
      · refine lsGood_trial _ _ _ _ _ _ _ _ _ _ fun _ => ?_
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hA
        simpa using hA.1
      · split
        · exact lsGood_trial _ _ _ _ _ _ _ _ _ _ fun h => by simp at h
        · exact lsZoomLoop_good oracle val grad c₁ c₂ margin φ0 dφ0 x d _ _ _ _ _ _ _ _

/-- Every result of the bracketing loop (and of the zooms it starts) satisfies `LSGood`.
Proof: routine (induction on the fuel; `lsZoomLoop_good` for the zooms; the only accepted exit
follows a passed `armijoOk`). -/
theorem lsBracketLoop_good (oracle : X → O) (val : O → ℝ) (grad : O → X)
    (c₁ c₂ αmax margin φ0 dφ0 : ℝ) (zoomFuel : ℕ) (x d : X) :
    ∀ (fuel : ℕ) (first : Bool) (αp φp dφp α : ℝ) (calls : ℕ),
      LSGood oracle val c₁ φ0 dφ0 x d
        (lsBracketLoop oracle val grad c₁ c₂ αmax margin φ0 dφ0 zoomFuel x d fuel first αp φp dφp
          α calls)
  | fuel, first, αp, φp, dφp, α, calls => by
    rw [lsBracketLoop.eq_def]
    dsimp only
    split
    · exact lsZoomLoop_good oracle val grad c₁ c₂ margin φ0 dφ0 x d _ _ _ _ _ _ _ _
    · rename_i hA
      split
      · refine lsGood_trial _ _ _ _ _ _ _ _ _ _ fun _ => ?_
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hA
        simpa using hA.1
      · split
        · exact lsZoomLoop_good oracle val grad c₁ c₂ margin φ0 dφ0 x d _ _ _ _ _ _ _ _
        · split
          · exact lsGood_trial _ _ _ _ _ _ _ _ _ _ fun h => by simp at h
          · split
            · exact lsGood_trial _ _ _ _ _ _ _ _ _ _ fun h => by simp at h
            · exact lsBracketLoop_good oracle val grad c₁ c₂ αmax margin φ0 dφ0 zoomFuel x d
                _ _ _ _ _ _ _

/-- At `ℝ`, the Impl's acceptance test `armijoOk` is the Armijo condition of `Theory.Optim.Armijo`
together with `φα ≤ φ0`.
Proof: routine . -/
theorem armijoOk_real (c₁ φ0 dφ0 α φα : ℝ) :
    armijoOk c₁ φ0 dφ0 α φα = true ↔ Theory.Optim.Armijo c₁ φ0 dφ0 α φα ∧ φα ≤ φ0 := by
  simp [armijoOk, Theory.Optim.Armijo]

section Laws

variable [AddCommGroup X] [Module ℝ X] [LawfulAxpy ℝ X]

omit [Inner ℝ X] in
/-- The fused trial is `x + α • d`.
Proof: routine (`LawfulAxpy.axpy_eq`, `add_comm`). -/
theorem axpy_trial (α : ℝ) (d x : X) : Axpy.axpy α d x = x + α • d := by
  rw [LawfulAxpy.axpy_eq, add_comm]

omit [Inner ℝ X] in
/-- The no-trial result (`α = 0`, `x' = x`, `o' = o0`, `ok = false`) satisfies `LSGood` when
`o0 = oracle x`.
Proof: routine (`axpy_trial`, `zero_smul`). -/
theorem lsGood_none (oracle : X → O) (val : O → ℝ) (c₁ φ0 dφ0 : ℝ) (x d : X) (o0 : O)
    (ho : o0 = oracle x) :
    LSGood oracle val c₁ φ0 dφ0 x d { α := 0, x' := x, o' := o0, calls := 0, ok := false } :=
  ⟨by simp, ho, by simp⟩

omit [Inner ℝ X] in
/-- Every result of the backtracking search satisfies `LSGood` with its `c₁`, when the starting
output is `o0 = oracle x`.
Proof: routine (`lsBacktrackLoop_good`, `lsGood_none`). -/
theorem lsBacktracking_good (oracle : X → O) (val : O → ℝ) (c₁ ρ : ℝ) (x d : X) (o0 : O)
    (φ0 dφ0 : ℝ) (ho : o0 = oracle x) :
    LSGood oracle val c₁ φ0 dφ0 x d (lsBacktracking oracle val c₁ ρ x d o0 φ0 dφ0) := by
  unfold lsBacktracking
  split
  · exact lsBacktrackLoop_good oracle val c₁ ρ φ0 dφ0 x d _ _ _
  · exact lsGood_none oracle val c₁ φ0 dφ0 x d o0 ho

/-- Every result of the strong Wolfe search satisfies `LSGood` with its `c₁`, when the starting
output is `o0 = oracle x`.
Proof: routine (`lsBracketLoop_good`, `lsGood_none`). -/
theorem lsStrongWolfe_good (oracle : X → O) (val : O → ℝ) (grad : O → X) (c₁ c₂ : ℝ)
    (x d : X) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x) :
    LSGood oracle val c₁ φ0 dφ0 x d (lsStrongWolfe oracle val grad c₁ c₂ x d o0 φ0 dφ0) := by
  unfold lsStrongWolfe
  split
  · exact lsBracketLoop_good oracle val grad c₁ c₂ _ _ φ0 dφ0 _ x d _ _ _ _ _ _ _
  · exact lsGood_none oracle val c₁ φ0 dφ0 x d o0 ho

/-- Every line-search result is a point `x' = x + α • d` on the search line, with the oracle output
`o' = oracle x'` there, when the starting output is `o0 = oracle x`.
Proof: routine (`lsFixed` by `axpy_trial`; `lsBacktracking_good`, `lsStrongWolfe_good`). -/
theorem lineSearch_point (oracle : X → O) (val : O → ℝ) (grad : O → X)
    (ls : LineSearch ℝ) (x d : X) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x) :
    (lineSearch oracle val grad ls x d o0 φ0 dφ0).x' =
        x + (lineSearch oracle val grad ls x d o0 φ0 dφ0).α • d ∧
      (lineSearch oracle val grad ls x d o0 φ0 dφ0).o' =
        oracle (lineSearch oracle val grad ls x d o0 φ0 dφ0).x' := by
  cases ls with
  | fixed α => exact ⟨axpy_trial _ _ _, rfl⟩
  | backtracking c₁ ρ =>
    obtain ⟨h1, h2, -⟩ := lsBacktracking_good oracle val c₁ ρ x d o0 φ0 dφ0 ho
    exact ⟨h1.trans (axpy_trial _ _ _), h2⟩
  | strongWolfe c₁ c₂ =>
    obtain ⟨h1, h2, -⟩ := lsStrongWolfe_good oracle val grad c₁ c₂ x d o0 φ0 dφ0 ho
    exact ⟨h1.trans (axpy_trial _ _ _), h2⟩

/-- The fixed step is `x' = x + α • d`, always accepted.
Proof: routine (`axpy_trial`). -/
theorem lineSearch_fixed (oracle : X → O) (val : O → ℝ) (grad : O → X) (α : ℝ)
    (x d : X) (o0 : O) (φ0 dφ0 : ℝ) :
    (lineSearch oracle val grad (.fixed α) x d o0 φ0 dφ0).α = α ∧
      (lineSearch oracle val grad (.fixed α) x d o0 φ0 dφ0).x' = x + α • d ∧
      (lineSearch oracle val grad (.fixed α) x d o0 φ0 dφ0).ok = true :=
  ⟨rfl, axpy_trial _ _ _, rfl⟩

/-- An accepted backtracking step satisfies the Armijo condition `Theory.Optim.Armijo` with its `c₁`
and does not increase the value: `val o' ≤ φ0`.
Proof: routine (`lsBacktracking_good`, `armijoOk_real`). -/
theorem lineSearch_backtracking_armijo (oracle : X → O) (val : O → ℝ) (grad : O → X)
    (c₁ ρ : ℝ) (x d : X) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x)
    (hok : (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).ok = true) :
    Theory.Optim.Armijo c₁ φ0 dφ0 (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).α
        (val (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).o') ∧
      val (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).o' ≤ φ0 :=
  (armijoOk_real _ _ _ _ _).1 ((lsBacktracking_good oracle val c₁ ρ x d o0 φ0 dφ0 ho).2.2 hok)

/-- An accepted strong Wolfe step satisfies the Armijo condition `Theory.Optim.Armijo` with its
`c₁` and does not increase the value: `val o' ≤ φ0`.
Proof: routine (`lsStrongWolfe_good`, `armijoOk_real`). -/
theorem lineSearch_strongWolfe_armijo (oracle : X → O) (val : O → ℝ) (grad : O → X)
    (c₁ c₂ : ℝ) (x d : X) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x)
    (hok : (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).ok = true) :
    Theory.Optim.Armijo c₁ φ0 dφ0 (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).α
        (val (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).o') ∧
      val (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).o' ≤ φ0 :=
  (armijoOk_real _ _ _ _ _).1 ((lsStrongWolfe_good oracle val grad c₁ c₂ x d o0 φ0 dφ0 ho).2.2 hok)

/-- With an Armijo line search (`ls.Armijo`: `backtracking` or `strongWolfe`), an accepted step does
not increase the value: `val o' ≤ φ0`.
Proof: routine (`lineSearch_backtracking_armijo`, `lineSearch_strongWolfe_armijo`). -/
theorem lineSearch_le (oracle : X → O) (val : O → ℝ) (grad : O → X)
    (ls : LineSearch ℝ) (hls : ls.Armijo) (x d : X) (o0 : O) (φ0 dφ0 : ℝ)
    (ho : o0 = oracle x) (hok : (lineSearch oracle val grad ls x d o0 φ0 dφ0).ok = true) :
    val (lineSearch oracle val grad ls x d o0 φ0 dφ0).o' ≤ φ0 := by
  cases ls with
  | fixed α => exact hls.elim
  | backtracking c₁ ρ =>
    exact (lineSearch_backtracking_armijo oracle val grad c₁ ρ x d o0 φ0 dφ0 ho hok).2
  | strongWolfe c₁ c₂ =>
    exact (lineSearch_strongWolfe_armijo oracle val grad c₁ c₂ x d o0 φ0 dφ0 ho hok).2

end Laws

end SciLean.Spec.Optim
