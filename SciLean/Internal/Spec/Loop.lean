/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop
public import Mathlib.Algebra.BigOperators.Intervals

-- GAP(N31): the `MProd` loops of `for_all_fast` and the entries of a `ℕ` range are reached
-- through NumLean's internal names (`instForAllIn'RcoNativeMProd2`,
-- `forAllInRcoNativeMProd{2,3}Loop_eq_foldRcoNativeLoop`, `rcoNativeEntries_nat_map_val`, all in
-- `NumLean.Loop.Internal`), so this file imports the whole `NumLean.Loop`.

/-!
# Spec: `for_all_fast` loops over `lo...hi`

Reasoning principles for the loops of the `Impl` modules, shared by all areas. They go through
NumLean's law `LawfulForAllIn'.forAllIn'_eq_foldl` and the enumeration lemma
`rcoNativeEntries_nat_map_val`, never through the loop itself.
-/

@[expose] public section

namespace SciLean.Spec

open NumLean

/-- A property kept by every pass of a lawful `for_all_fast` loop holds for its result (through
`LawfulForAllIn'.forAllIn'_eq_foldl`, so it also covers the `MProd` states of several mutable
variables).
Proof: routine (induction on the list of entries). -/
theorem forAllIn'_inv {ρ α β : Type} {d : Membership α ρ} [ForAllIn' ρ α β d]
    [LawfulForAllIn' ρ α β d] (xs : ρ) (init : β) (f : (a : α) → a ∈ xs → β → β)
    (P : β → Prop) (h0 : P init) (hs : ∀ a (ha : a ∈ xs) s, P s → P (f a ha s)) :
    P (ForAllIn'.forAllIn' xs init f) := by
  rw [LawfulForAllIn'.forAllIn'_eq_foldl]
  generalize LawfulForAllIn'.entries β xs = l
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih _ (hs _ _ _ h0)

/-- A `for_all_fast` loop over `lo...hi` whose pass `a` is `F a` is the fold of `F` over
`List.range' lo (hi - lo)`.
Proof: routine (`forAllIn'_eq_foldl`, `rcoNativeEntries_nat_map_val`). -/
theorem forAllIn'_range'_foldl {β : Type} (lo hi : ℕ) (init : β) (F : ℕ → β → β)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → β → β) (hf : ∀ a ha s, f a ha s = F a s) :
    ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f =
      (List.range' lo (hi - lo)).foldl (fun s a => F a s) init := by
  rw [LawfulForAllIn'.forAllIn'_eq_foldl]
  have hl : (LawfulForAllIn'.entries β (lo...hi : Std.Rco ℕ)).map Subtype.val =
      List.range' lo (hi - lo) := rcoNativeEntries_nat_map_val _
  rw [← hl, List.foldl_map]
  simp only [hf]

/-- Invariant principle for a `for_all_fast` loop over `lo...hi`: if `P lo init` and each pass
`k ∈ lo...hi` takes `P k` to `P (k + 1)`, then the result satisfies `P hi`.
Proof: routine (`forAllIn'_eq_foldl`; induction on the entries, which enumerate `[lo, hi)` by
`rcoNativeEntries_nat_map_val`). -/
theorem forAllIn'_rco_induction {β : Type} (lo hi : ℕ) (hle : lo ≤ hi) (init : β)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → β → β) (P : ℕ → β → Prop)
    (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s)) :
    P hi (ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) := by
  rw [LawfulForAllIn'.forAllIn'_eq_foldl]
  have hl : (LawfulForAllIn'.entries β (lo...hi : Std.Rco ℕ)).map Subtype.val =
      List.range' lo (hi - lo) := rcoNativeEntries_nat_map_val _
  suffices H : ∀ (l : List {a : ℕ // a ∈ (lo...hi : Std.Rco ℕ)}) (k : ℕ) (s : β),
      l.map Subtype.val = List.range' k (hi - k) → k ≤ hi → P k s →
        P hi (l.foldl (fun acc a => f a.1 a.2 acc) s) from H _ lo init hl hle h0
  intro l
  induction l with
  | nil =>
    intro k s hl hk hP
    have hk' : hi - k = 0 := by simpa using hl.symm
    have e : k = hi := by omega
    exact e ▸ hP
  | cons x l ih =>
    intro k s hl hk hP
    obtain ⟨a, ha⟩ := x
    have hn : hi - k = (hi - (k + 1)) + 1 := by
      rcases Nat.eq_zero_or_pos (hi - k) with h0 | h0
      · simp [h0] at hl
      · omega
    rw [hn, List.range'_succ, List.map_cons, List.cons.injEq] at hl
    obtain ⟨hx, hl⟩ := hl
    have hx' : a = k := hx
    subst hx'
    exact ih (a + 1) _ hl (by omega) (hstep a ha s hP)

/-- `forAllIn'_rco_induction` with a conclusion about the result: a property `Q` implied by
`P hi` holds for the result. Stated so that `refine` can find the loop in the goal.
Proof: routine. -/
theorem forAllIn'_rco_result {β : Type} (lo hi : ℕ) (hle : lo ≤ hi) (init : β)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → β → β) (P : ℕ → β → Prop) (Q : β → Prop)
    (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s))
    (hQ : ∀ s, P hi s → Q s) :
    Q (ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) :=
  hQ _ (forAllIn'_rco_induction lo hi hle init f P h0 hstep)

/-- A `for_all_fast` loop over `lo...hi` with two mutable variables (NumLean's `MProd` instance)
is the plain loop on the `MProd` state, so `forAllIn'_rco_induction` applies to it.
Proof: `forAllInRcoNativeMProd2Loop_eq_foldRcoNativeLoop`. -/
theorem forAllIn'_rco_mprod {β γ : Type} (xs : Std.Rco ℕ) (init : MProd β γ)
    (f : (a : ℕ) → a ∈ xs → MProd β γ → MProd β γ) :
    @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNativeMProd2 xs init f =
      @ForAllIn'.forAllIn' _ _ _ _ instForAllIn'RcoNative xs init f :=
  forAllInRcoNativeMProd2Loop_eq_foldRcoNativeLoop xs xs.upper rfl xs.lower
    (RcoNativeStep.le_refl xs.lower) init.fst init.snd f

/-- `forAllIn'_rco_result` for a loop whose state is two mutable variables (an `MProd`;
`for_all_fast` then uses its own `ForAllIn'` instance, which is the same fold).
Proof: `forAllIn'_rco_mprod`. -/
theorem forAllIn'_rco_result₂ {β γ : Type} (lo hi : ℕ) (hle : lo ≤ hi) (init : MProd β γ)
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → MProd β γ → MProd β γ)
    (P : ℕ → MProd β γ → Prop) (Q : MProd β γ → Prop) (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s))
    (hQ : ∀ s, P hi s → Q s) :
    Q (ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) := by
  rw [forAllIn'_rco_mprod]
  exact forAllIn'_rco_result lo hi hle init f P Q h0 hstep hQ

/-- `forAllIn'_rco_result` for a loop whose state is three mutable variables (a nested `MProd`;
`for_all_fast` then uses its own `ForAllIn'` instance, which is the same fold).
Proof: `forAllInRcoNativeMProd3Loop_eq_foldRcoNativeLoop`. -/
theorem forAllIn'_rco_result₃ {β γ δ : Type} (lo hi : ℕ) (hle : lo ≤ hi)
    (init : MProd β (MProd γ δ))
    (f : (a : ℕ) → a ∈ (lo...hi : Std.Rco ℕ) → MProd β (MProd γ δ) → MProd β (MProd γ δ))
    (P : ℕ → MProd β (MProd γ δ) → Prop) (Q : MProd β (MProd γ δ) → Prop) (h0 : P lo init)
    (hstep : ∀ k (hk : k ∈ (lo...hi : Std.Rco ℕ)) s, P k s → P (k + 1) (f k hk s))
    (hQ : ∀ s, P hi s → Q s) :
    Q (ForAllIn'.forAllIn' (lo...hi : Std.Rco ℕ) init f) := by
  have e := forAllInRcoNativeMProd3Loop_eq_foldRcoNativeLoop (lo...hi : Std.Rco ℕ) hi rfl lo
    (RcoNativeStep.le_refl lo) init.fst init.snd.fst init.snd.snd f
  change Q (forAllInRcoNativeMProd3Loop (lo...hi : Std.Rco ℕ) hi rfl lo
    (RcoNativeStep.le_refl lo) init.fst init.snd.fst init.snd.snd f)
  rw [e]
  exact forAllIn'_rco_result lo hi hle init f P Q h0 hstep hQ

/-- A `for_all_fast` loop over `a...m` whose body adds `c j` to the accumulator returns the
initial value plus `∑ j ∈ [a, m), c j`.
Proof: routine (`forAllIn'_rco_induction`; the range is empty for `m < a`). -/
theorem forAllIn'_add_sum_from {β : Type} [AddCommMonoid β] (a m : ℕ) (init : β) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (a...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    ForAllIn'.forAllIn' (a...m : Std.Rco ℕ) init g = init + ∑ j ∈ Finset.Ico a m, c j := by
  rcases le_or_gt a m with hle | hlt
  · refine forAllIn'_rco_induction a m hle init g
      (fun k s => s = init + ∑ j ∈ Finset.Ico a k, c j) (by simp) ?_
    intro k hk s hs
    have hk' : a ≤ k := (Std.Rco.mem_iff.mp hk).1
    rw [hg, hs, add_assoc, Finset.sum_Ico_succ_top hk']
  · rw [forAllIn'_range'_foldl a m init (fun j s => s + c j) g hg, Nat.sub_eq_zero_of_le hlt.le,
      Finset.Ico_eq_empty_of_le hlt.le]
    simp

/-- A `for_all_fast` loop over `0...m` whose body adds `c j` to the accumulator returns the
initial value plus `∑ j < m, c j`.
Proof: routine (`forAllIn'_add_sum_from`). -/
theorem forAllIn'_add_sum {β : Type} [AddCommMonoid β] (m : ℕ) (init : β) (c : ℕ → β)
    (g : (j : ℕ) → j ∈ (0...m : Std.Rco ℕ) → β → β) (hg : ∀ j hj acc, g j hj acc = acc + c j) :
    ForAllIn'.forAllIn' (0...m : Std.Rco ℕ) init g = init + ∑ j ∈ Finset.range m, c j := by
  rw [Finset.range_eq_Ico]
  exact forAllIn'_add_sum_from 0 m init c g hg

end SciLean.Spec
