module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.LineSearch
public import SciLeanReborn.Optimization.Internal.Theory.LineSearch
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: the line searches at `ℝ`

Every result of `Impl.Optim.lineSearch` is a point `x' = x + α • d` on the search line with the
oracle output `o' = oracle x'` there (`lineSearch_point`), provided the given starting output is
`oracle x`; the fixed step is `x + α • d` and always accepted (`lineSearch_fixed`). With an Armijo
line search (`backtracking`, `strongWolfe`) an accepted result passed `armijoOk`, so it satisfies
the Armijo condition of `Theory.Optim.Armijo` (`lineSearch_backtracking_armijo`,
`lineSearch_strongWolfe_armijo`) and does not increase the value (`lineSearch_le`).
-/

@[expose] public section

namespace SciLeanReborn.Spec.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Impl.Optim SciLeanReborn.Impl.LinearAlgebra
  SciLeanReborn.Spec.LinearAlgebra

variable {I : Type} {nI : ℕ} [IndexType I nI] {O : Type}

/-- A line-search result lies on the search line from `x` along `d` with the oracle output of its
point, and, if it is accepted, passed the Armijo test `armijoOk c₁ φ0 dφ0`. -/
def LSGood (oracle : ℝ^[I] → O) (val : O → ℝ) (c₁ φ0 dφ0 : ℝ) (x d : ℝ^[I])
    (r : LSResult ℝ I O) : Prop :=
  r.x' = x + r.α • d ∧ r.o' = oracle r.x' ∧
    (r.ok = true → armijoOk c₁ φ0 dφ0 r.α (val r.o') = true)

/-- One trial `x' = x + α • d` with `o' = oracle x'` satisfies `LSGood` when it is accepted only
after `armijoOk`.
Proof: routine. -/
theorem lsGood_trial (oracle : ℝ^[I] → O) (val : O → ℝ) (c₁ φ0 dφ0 α : ℝ) (x d : ℝ^[I])
    (calls : ℕ) (ok : Bool)
    (h : ok = true → armijoOk c₁ φ0 dφ0 α (val (oracle (x + α • d))) = true) :
    LSGood oracle val c₁ φ0 dφ0 x d
      { α, x' := x + α • d, o' := oracle (x + α • d), calls, ok } :=
  ⟨rfl, rfl, h⟩

/-- The no-trial result (`α = 0`, `x' = x`, `o' = o0`, `ok = false`) satisfies `LSGood` when
`o0 = oracle x`.
Proof: routine (`x + 0 • d = x`). -/
theorem lsGood_none (oracle : ℝ^[I] → O) (val : O → ℝ) (c₁ φ0 dφ0 : ℝ) (x d : ℝ^[I]) (o0 : O)
    (ho : o0 = oracle x) :
    LSGood oracle val c₁ φ0 dφ0 x d { α := 0, x' := x, o' := o0, calls := 0, ok := false } :=
  ⟨by simp, ho, by simp⟩

/-- Every result of the backtracking loop satisfies `LSGood`.
Proof: routine (induction on the fuel; every exit is a trial, accepted only after `armijoOk`). -/
theorem lsBacktrackLoop_good (oracle : ℝ^[I] → O) (val : O → ℝ) (c₁ ρ φ0 dφ0 : ℝ)
    (x d : ℝ^[I]) :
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
theorem lsZoomLoop_good (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I])
    (c₁ c₂ margin φ0 dφ0 : ℝ) (x d : ℝ^[I]) :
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
theorem lsBracketLoop_good (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I])
    (c₁ c₂ αmax margin φ0 dφ0 : ℝ) (zoomFuel : ℕ) (x d : ℝ^[I]) :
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
Proof: routine (`rle_real`). -/
theorem armijoOk_real (c₁ φ0 dφ0 α φα : ℝ) :
    armijoOk c₁ φ0 dφ0 α φα = true ↔ Theory.Optim.Armijo c₁ φ0 dφ0 α φα ∧ φα ≤ φ0 := by
  simp [armijoOk, Theory.Optim.Armijo]

/-- Every result of the backtracking search satisfies `LSGood` with its `c₁`, when the starting
output is `o0 = oracle x`.
Proof: routine (`lsBacktrackLoop_good`, `lsGood_none`). -/
theorem lsBacktracking_good (oracle : ℝ^[I] → O) (val : O → ℝ) (c₁ ρ : ℝ) (x d : ℝ^[I]) (o0 : O)
    (φ0 dφ0 : ℝ) (ho : o0 = oracle x) :
    LSGood oracle val c₁ φ0 dφ0 x d (lsBacktracking oracle val c₁ ρ x d o0 φ0 dφ0) := by
  unfold lsBacktracking
  split
  · exact lsBacktrackLoop_good oracle val c₁ ρ φ0 dφ0 x d _ _ _
  · exact lsGood_none oracle val c₁ φ0 dφ0 x d o0 ho

/-- Every result of the strong Wolfe search satisfies `LSGood` with its `c₁`, when the starting
output is `o0 = oracle x`.
Proof: routine (`lsBracketLoop_good`, `lsGood_none`). -/
theorem lsStrongWolfe_good (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I]) (c₁ c₂ : ℝ)
    (x d : ℝ^[I]) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x) :
    LSGood oracle val c₁ φ0 dφ0 x d (lsStrongWolfe oracle val grad c₁ c₂ x d o0 φ0 dφ0) := by
  unfold lsStrongWolfe
  split
  · exact lsBracketLoop_good oracle val grad c₁ c₂ _ _ φ0 dφ0 _ x d _ _ _ _ _ _ _
  · exact lsGood_none oracle val c₁ φ0 dφ0 x d o0 ho

/-- Every line-search result is a point `x' = x + α • d` on the search line, with the oracle output
`o' = oracle x'` there, when the starting output is `o0 = oracle x`.
Proof: routine (`lsFixed` by definition; `lsBacktracking_good`, `lsStrongWolfe_good`). -/
theorem lineSearch_point (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I])
    (ls : LineSearch ℝ) (x d : ℝ^[I]) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x) :
    (lineSearch oracle val grad ls x d o0 φ0 dφ0).x' =
        x + (lineSearch oracle val grad ls x d o0 φ0 dφ0).α • d ∧
      (lineSearch oracle val grad ls x d o0 φ0 dφ0).o' =
        oracle (lineSearch oracle val grad ls x d o0 φ0 dφ0).x' := by
  cases ls with
  | fixed α => exact ⟨rfl, rfl⟩
  | backtracking c₁ ρ =>
    obtain ⟨h1, h2, -⟩ := lsBacktracking_good oracle val c₁ ρ x d o0 φ0 dφ0 ho
    exact ⟨h1, h2⟩
  | strongWolfe c₁ c₂ =>
    obtain ⟨h1, h2, -⟩ := lsStrongWolfe_good oracle val grad c₁ c₂ x d o0 φ0 dφ0 ho
    exact ⟨h1, h2⟩

/-- The fixed step is `x' = x + α • d`, always accepted.
Proof: routine (by definition). -/
theorem lineSearch_fixed (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I]) (α : ℝ)
    (x d : ℝ^[I]) (o0 : O) (φ0 dφ0 : ℝ) :
    (lineSearch oracle val grad (.fixed α) x d o0 φ0 dφ0).α = α ∧
      (lineSearch oracle val grad (.fixed α) x d o0 φ0 dφ0).x' = x + α • d ∧
      (lineSearch oracle val grad (.fixed α) x d o0 φ0 dφ0).ok = true :=
  ⟨rfl, rfl, rfl⟩

/-- An accepted backtracking step satisfies the Armijo condition `Theory.Optim.Armijo` with its `c₁`
and does not increase the value: `val o' ≤ φ0`.
Proof: routine (`lsBacktracking_good`, `armijoOk_real`). -/
theorem lineSearch_backtracking_armijo (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I])
    (c₁ ρ : ℝ) (x d : ℝ^[I]) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x)
    (hok : (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).ok = true) :
    Theory.Optim.Armijo c₁ φ0 dφ0 (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).α
        (val (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).o') ∧
      val (lineSearch oracle val grad (.backtracking c₁ ρ) x d o0 φ0 dφ0).o' ≤ φ0 :=
  (armijoOk_real _ _ _ _ _).1 ((lsBacktracking_good oracle val c₁ ρ x d o0 φ0 dφ0 ho).2.2 hok)

/-- An accepted strong Wolfe step satisfies the Armijo condition `Theory.Optim.Armijo` with its
`c₁` and does not increase the value: `val o' ≤ φ0`.
Proof: routine (`lsStrongWolfe_good`, `armijoOk_real`). -/
theorem lineSearch_strongWolfe_armijo (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I])
    (c₁ c₂ : ℝ) (x d : ℝ^[I]) (o0 : O) (φ0 dφ0 : ℝ) (ho : o0 = oracle x)
    (hok : (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).ok = true) :
    Theory.Optim.Armijo c₁ φ0 dφ0 (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).α
        (val (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).o') ∧
      val (lineSearch oracle val grad (.strongWolfe c₁ c₂) x d o0 φ0 dφ0).o' ≤ φ0 :=
  (armijoOk_real _ _ _ _ _).1 ((lsStrongWolfe_good oracle val grad c₁ c₂ x d o0 φ0 dφ0 ho).2.2 hok)

/-- With an Armijo line search (`ls.Armijo`: `backtracking` or `strongWolfe`), an accepted step does
not increase the value: `val o' ≤ φ0`.
Proof: routine (`lineSearch_backtracking_armijo`, `lineSearch_strongWolfe_armijo`). -/
theorem lineSearch_le (oracle : ℝ^[I] → O) (val : O → ℝ) (grad : O → ℝ^[I])
    (ls : LineSearch ℝ) (hls : ls.Armijo) (x d : ℝ^[I]) (o0 : O) (φ0 dφ0 : ℝ)
    (ho : o0 = oracle x) (hok : (lineSearch oracle val grad ls x d o0 φ0 dφ0).ok = true) :
    val (lineSearch oracle val grad ls x d o0 φ0 dφ0).o' ≤ φ0 := by
  cases ls with
  | fixed α => exact hls.elim
  | backtracking c₁ ρ =>
    exact (lineSearch_backtracking_armijo oracle val grad c₁ ρ x d o0 φ0 dφ0 ho hok).2
  | strongWolfe c₁ c₂ =>
    exact (lineSearch_strongWolfe_armijo oracle val grad c₁ c₂ x d o0 φ0 dφ0 ho hok).2

end SciLeanReborn.Spec.Optim
