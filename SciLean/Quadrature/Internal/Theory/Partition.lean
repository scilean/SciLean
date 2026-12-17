/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Fin.Basic

/-!
# Quadrature: partitions of an interval

The invariant of adaptive integration: a multiset of subintervals `(l, r)` that partitions `[a, b]`,
that is, consecutive intervals `[tᵢ, tᵢ₊₁]` of a strictly increasing sequence from `a` to `b`. It
holds for the empty partition of `[a, a]` and for `{(a, b)}` with `a < b`, and it is kept by the
bisection step. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open scoped BigOperators

/-- `S` is a partition of `[a, b]`: it consists of the consecutive intervals `[tᵢ, tᵢ₊₁]` of a
strictly increasing sequence `t₀ = a < t₁ < … < tₖ = b`. -/
def IsPartition (S : Multiset (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ t 0 = a ∧ t (Fin.last k) = b ∧
    S = (Finset.univ : Finset (Fin k)).val.map (fun i => (t i.castSucc, t i.succ))

/-- The empty partition of `[a, a]`. Proof: routine. -/
theorem isPartition_zero (a : ℝ) : IsPartition 0 a a :=
  ⟨0, fun _ => a, fun i j hij => by
    have := i.2
    have := j.2
    exact absurd (Fin.lt_def.mp hij) (by omega), rfl, rfl, by simp⟩

/-- `{(a, b)}` is a partition of `[a, b]` when `a < b`. Proof: routine. -/
theorem isPartition_singleton {a b : ℝ} (h : a < b) : IsPartition {(a, b)} a b := by
  refine ⟨1, ![a, b], ?_, rfl, rfl, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa using h
  · rw [Fin.univ_val_map, List.ofFn_succ]
    simp

/-- The consecutive pairs of `k + 2` points are the first pair followed by the pairs of the points
from the second one on. Proof: routine. -/
theorem pairs_succ {k : ℕ} (t : Fin (k + 2) → ℝ) :
    (Finset.univ : Finset (Fin (k + 1))).val.map (fun i => (t i.castSucc, t i.succ)) =
      (t 0, t 1) ::ₘ (Finset.univ : Finset (Fin k)).val.map
        (fun i => (t i.succ.castSucc, t i.succ.succ)) := by
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ]
  rfl

/-- Prepending the interval `[a, c]` to a partition of `[c, b]` with `a < c` gives a partition of
`[a, b]`. Proof: routine (`Fin.cons`). -/
theorem IsPartition.cons {S : Multiset (ℝ × ℝ)} {a b c : ℝ} (h : IsPartition S c b)
    (hac : a < c) : IsPartition ((a, c) ::ₘ S) a b := by
  obtain ⟨k, t, hmono, h0, hk, rfl⟩ := h
  refine ⟨k + 1, Fin.cons a t, ?_, by simp, by simpa using hk, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [h0] using hac
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hmono (Fin.castSucc_lt_succ (i := j))
  · rw [pairs_succ]
    have e1 : ∀ i : Fin k, (Fin.cons a t : Fin (k + 2) → ℝ) i.succ.castSucc = t i.castSucc :=
      fun i => by rw [← Fin.succ_castSucc, Fin.cons_succ]
    have e3 : (Fin.cons a t : Fin (k + 2) → ℝ) 1 = c := by
      rw [← Fin.succ_zero_eq_one, Fin.cons_succ, h0]
    simp only [Fin.cons_zero, e3, e1, Fin.cons_succ]

/-- A partition of `[a, b]` is empty with `a = b`, or it starts with an interval `[a, c]`, `a < c`,
followed by a partition of `[c, b]`. Proof: routine (`Fin.succ`). -/
theorem IsPartition.cases {S : Multiset (ℝ × ℝ)} {a b : ℝ} (h : IsPartition S a b) :
    (S = 0 ∧ a = b) ∨ ∃ (c : ℝ) (S' : Multiset (ℝ × ℝ)),
      a < c ∧ IsPartition S' c b ∧ S = (a, c) ::ₘ S' := by
  obtain ⟨k, t, hmono, h0, hk, rfl⟩ := h
  cases k with
  | zero =>
    left
    refine ⟨by simp, ?_⟩
    rw [← h0, ← hk]
    rfl
  | succ k =>
    right
    refine ⟨t 1, (Finset.univ : Finset (Fin k)).val.map
      (fun i => (t i.succ.castSucc, t i.succ.succ)), ?_,
      ⟨k, fun i => t i.succ, fun i j hij => hmono (Fin.succ_lt_succ_iff.mpr hij), rfl, ?_, ?_⟩,
      ?_⟩
    · rw [← h0]
      exact hmono (by simp)
    · simpa using hk
    · simp only [Fin.succ_castSucc]
    · rw [pairs_succ, h0]

/-- The bisection step on a partition with `n` intervals. -/
private theorem split_aux {b l r c : ℝ} (hc : l < c ∧ c < r) :
    ∀ (n : ℕ) (S : Multiset (ℝ × ℝ)) (a : ℝ), Multiset.card S = n → IsPartition S a b →
      (l, r) ∈ S → IsPartition ((S.erase (l, r)) + {(l, c), (c, r)}) a b := by
  intro n
  induction n with
  | zero =>
    intro S a hn _ hm
    rw [Multiset.card_eq_zero.mp hn] at hm
    simp at hm
  | succ n ih =>
    intro S a hn h hm
    rcases h.cases with ⟨rfl, -⟩ | ⟨c0, S', hac, hS', rfl⟩
    · simp at hm
    · by_cases hhead : (l, r) = (a, c0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
        rw [Multiset.erase_cons_head]
        have : S' + {(l, c), (c, r)} = (l, c) ::ₘ (c, r) ::ₘ S' := by
          rw [Multiset.add_comm]
          simp
        rw [this]
        exact (hS'.cons hc.2).cons hc.1
      · have hm' : (l, r) ∈ S' := (Multiset.mem_cons.mp hm).resolve_left hhead
        rw [Multiset.erase_cons_tail _ (Ne.symm hhead), Multiset.cons_add]
        exact (ih S' c0 (by simpa using hn) hS' hm').cons hac

/-- The bisection step: splitting an interval `(l, r)` of a partition at `l < c < r` gives a
partition. Proof: routine (induction on the number of intervals with `IsPartition.cases`). -/
theorem IsPartition.split {S : Multiset (ℝ × ℝ)} {a b l r c : ℝ} (h : IsPartition S a b)
    (hm : (l, r) ∈ S) (hc : l < c ∧ c < r) :
    IsPartition ((S.erase (l, r)) + {(l, c), (c, r)}) a b :=
  split_aux hc _ S a rfl h hm

/-- A sum over a partition is the sum over the consecutive intervals of a strictly increasing
sequence `t` from `a` to `b` with `card S` intervals. This is the form of the value of `integrate`.
Proof: routine. -/
theorem IsPartition.exists_sum {E : Type*} [AddCommMonoid E] {S : Multiset (ℝ × ℝ)} {a b : ℝ}
    (h : IsPartition S a b) (g : ℝ × ℝ → E) :
    ∃ t : Fin (Multiset.card S + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last _) = b ∧
      (S.map g).sum = ∑ k : Fin (Multiset.card S), g (t k.castSucc, t k.succ) := by
  obtain ⟨k, t, hmono, h0, hk, hS⟩ := h
  have hc : Multiset.card S = k := by rw [hS]; simp
  have hsum : (S.map g).sum = ∑ i : Fin k, g (t i.castSucc, t i.succ) := by
    rw [hS, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  rw [hc]
  exact ⟨t, hmono, h0, hk, hsum⟩

end SciLean.Theory.Quad
