/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Impl.Search
public import SciLean.Interpolation.Internal.Spec.Defs
public import SciLean.LinearAlgebra.Internal.Spec.Scalar

/-!
# Spec: interval search at `ℝ`

`Impl.Interp.findInterval` is `Theory.Interp.pieceIndex` of the nodes, for strictly increasing
nodes and `2 ≤ n`: the binary search keeps the window `lo ≤ r < hi` around the target `r`
(`findIntervalLoop_eq`), and the window shrinks at every step, so the fuel `n` suffices.
`findInterval_eq_of` is the usable form: the search returns `i` as soon as `i ≤ n - 2`,
`xᵢ ≤ x` (or `i = 0`) and `x < xᵢ₊₁` (or `i = n - 2`).
-/

@[expose] public section

namespace SciLean.Spec.Interp

open NumLean SciLean.Interp SciLean.Theory.Interp

variable {n : ℕ}

/-- The binary search loop returns the target `pieceIndex` once the window `lo ≤ r < hi ≤ n - 1`
fits in the fuel.
Proof: routine (induction on the fuel; the midpoint `mid` has `lo < mid < hi`, `x_mid ≤ x` gives
`mid ≤ r` and `x < x_mid` gives `r < mid`). -/
theorem findIntervalLoop_eq (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) (x : ℝ) :
    ∀ (fuel lo hi : ℕ), hi - lo ≤ fuel + 1 → lo ≤ pieceIndex (Nodes xs) x →
      pieceIndex (Nodes xs) x < hi → hi ≤ n - 1 →
      Impl.Interp.findIntervalLoop xs x fuel lo hi = pieceIndex (Nodes xs) x := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hw hlo hhi _
    simp only [Impl.Interp.findIntervalLoop]
    omega
  | succ fuel ih =>
    intro lo hi hw hlo hhi hn1
    unfold Impl.Interp.findIntervalLoop
    by_cases h : hi ≤ lo + 1
    · simp only [h, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]
      have hmid : (lo + hi) / 2 < n := by omega
      simp only [hmid, ↓reduceDIte]
      by_cases hc : xs.get ⟨(lo + hi) / 2, hmid⟩ ≤ x
      · simp only [hc, ↓reduceIte]
        refine ih _ _ (by omega) ?_ hhi hn1
        have := Nat.le_findGreatest (P := fun i => ∃ h : i < n, Nodes xs ⟨i, h⟩ ≤ x)
          (m := (lo + hi) / 2) (n := n - 2) (by omega) ⟨hmid, by simpa [Nodes,
              Tensor.Lemmas.getElem_eq_get] using hc⟩
        exact this
      · simp only [hc, ↓reduceIte]
        refine ih _ _ (by omega) hlo ?_ (by omega)
        by_contra hge
        rw [not_lt] at hge
        have hr0 : pieceIndex (Nodes xs) x ≠ 0 := by omega
        have h1 := pieceIndex_le_of_ne_zero (x := Nodes xs) hn hr0
        have h2 : Nodes xs ⟨(lo + hi) / 2, hmid⟩ ≤ Nodes xs ⟨pieceIndex (Nodes xs) x, pieceIndex_lt
            hn _ _⟩ :=
          hx.monotone (by simp only [Fin.mk_le_mk]; omega)
        exact hc (by simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using h2.trans h1)

/-- For strictly increasing nodes and `2 ≤ n`, the binary search is `pieceIndex`.
Proof: routine (`findIntervalLoop_eq` with the window `[0, n - 1]` and the fuel `n`). -/
theorem findInterval_eq_pieceIndex (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n)
    (x : ℝ) : Impl.Interp.findInterval xs x = pieceIndex (Nodes xs) x := by
  unfold Impl.Interp.findInterval
  simp only [show ¬n < 2 by omega, ↓reduceIte]
  have := pieceIndex_le (Nodes xs) x
  exact findIntervalLoop_eq xs hx hn x n 0 (n - 1) (by omega) (Nat.zero_le _) (by omega) le_rfl

/-- The search returns `i` when `xᵢ ≤ x < xᵢ₊₁`, where the conditions on `xᵢ` (resp. `xᵢ₊₁`) are
dropped for the first (resp. last) piece.
Proof: routine (`findInterval_eq_pieceIndex`, `Theory.Interp.pieceIndex_eq_of`). -/
theorem findInterval_eq_of (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) (x : ℝ)
    {i : ℕ} (hi : i + 2 ≤ n) (h0 : i = 0 ∨ Nodes xs ⟨i, by omega⟩ ≤ x)
    (h1 : i + 2 = n ∨ x < Nodes xs ⟨i + 1, by omega⟩) : Impl.Interp.findInterval xs x = i := by
  rw [findInterval_eq_pieceIndex xs hx hn]
  exact pieceIndex_eq_of hx hi h0 h1

end SciLean.Spec.Interp
