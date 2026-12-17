/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Interpolation: the mesh of a node set

The interval spanned by strictly increasing nodes and their largest spacing, for nodes given as a
function `Fin n → ℝ`, and the index `pieceIndex x t` of the piece `[xᵢ, xᵢ₊₁]` that contains `t`
(the last node belongs to the last piece, and the first and last pieces are extended outside the
span). Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Interp

/-- The interval `[x₀, xₙ₋₁]` spanned by the nodes. -/
def span {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) : Set ℝ :=
  Set.Icc (x ⟨0, hn⟩) (x ⟨n - 1, by omega⟩)

/-- The largest node spacing. -/
noncomputable def meshSize {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, ⨆ j : Fin n, (if i.val + 1 = j.val then x j - x i else 0)

open Classical in
/-- The piece of `t`: the largest `i ≤ n - 2` with `x i ≤ t`, and `0` if there is none. For
strictly increasing `x` and `2 ≤ n` the piece `[x i, x (i + 1)]` contains `t` when `t` is in the
span; interior nodes belong to the piece on their right and the last node to the last piece. -/
noncomputable def pieceIndex {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℕ :=
  Nat.findGreatest (fun i => ∃ h : i < n, x ⟨i, h⟩ ≤ t) (n - 2)

variable {n : ℕ} {x : Fin n → ℝ} {t : ℝ}

/-- Every node spacing is at most the mesh size.
Proof: routine (`le_ciSup` for the two suprema over finite index types). -/
theorem sub_le_meshSize (x : Fin n → ℝ) {i j : Fin n} (hij : i.val + 1 = j.val) :
    x j - x i ≤ meshSize x := by
  have hb : ∀ i : Fin n, BddAbove (Set.range fun j : Fin n =>
      (if i.val + 1 = j.val then x j - x i else 0)) := fun i => Set.Finite.bddAbove
          (Set.finite_range _)
  have hb' : BddAbove (Set.range fun i : Fin n => ⨆ j : Fin n,
      (if i.val + 1 = j.val then x j - x i else 0)) := Set.Finite.bddAbove (Set.finite_range _)
  unfold meshSize
  refine le_trans ?_ (le_ciSup hb' i)
  refine le_trans ?_ (le_ciSup (hb i) j)
  simp [hij]

/-- The piece index is at most `n - 2`.
Proof: routine (`Nat.findGreatest_le`). -/
theorem pieceIndex_le (x : Fin n → ℝ) (t : ℝ) : pieceIndex x t ≤ n - 2 :=
  Nat.findGreatest_le _

/-- For `2 ≤ n` the piece index is a node index.
Proof: routine. -/
theorem pieceIndex_lt (hn : 2 ≤ n) (x : Fin n → ℝ) (t : ℝ) : pieceIndex x t < n := by
  have := pieceIndex_le x t
  omega

/-- The left node of the piece is at most `t`, unless it is the first node.
Proof: routine (`Nat.findGreatest_of_ne_zero`). -/
theorem pieceIndex_le_of_ne_zero (hn : 2 ≤ n) (h : pieceIndex x t ≠ 0) :
    x ⟨pieceIndex x t, pieceIndex_lt hn x t⟩ ≤ t := by
  obtain ⟨_, hx⟩ := Nat.findGreatest_of_ne_zero (P := fun i => ∃ h : i < n, x ⟨i, h⟩ ≤ t) rfl h
  exact hx

/-- The right node of the piece is above `t`, unless the piece is the last one.
Proof: routine (`Nat.findGreatest_is_greatest`). -/
theorem lt_pieceIndex_succ (hn : 2 ≤ n) (h : pieceIndex x t ≠ n - 2) :
    t < x ⟨pieceIndex x t + 1, by have := pieceIndex_le x t; omega⟩ := by
  have hle := pieceIndex_le x t
  have := Nat.findGreatest_is_greatest (P := fun i => ∃ h : i < n, x ⟨i, h⟩ ≤ t) (n := n - 2)
    (k := pieceIndex x t + 1) (by unfold pieceIndex at h ⊢; omega) (by omega)
  by_contra hc
  exact this ⟨by omega, not_lt.mp hc⟩

/-- The piece index is the unique `i ≤ n - 2` with `x i ≤ t` (or `i = 0`) and `t < x (i + 1)`
(or `i = n - 2`), for strictly increasing `x`.
Proof: routine (`Nat.findGreatest_eq_iff`, and `x (i + 1) ≤ x k` for `i < k`). -/
theorem pieceIndex_eq_of (hx : StrictMono x) {i : ℕ} (hi : i + 2 ≤ n)
    (h0 : i = 0 ∨ x ⟨i, by omega⟩ ≤ t) (h1 : i + 2 = n ∨ t < x ⟨i + 1, by omega⟩) :
    pieceIndex x t = i := by
  unfold pieceIndex
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun h => ?_, fun k hik hk => ?_⟩
  · rcases h0 with h0 | h0
    · exact absurd h0 h
    · exact ⟨by omega, h0⟩
  · rintro ⟨hkn, hkt⟩
    rcases h1 with h1 | h1
    · omega
    · have : x ⟨i + 1, by omega⟩ ≤ x ⟨k, hkn⟩ := hx.monotone (by simp only [Fin.mk_le_mk]; omega)
      linarith

end SciLean.Theory.Interp
