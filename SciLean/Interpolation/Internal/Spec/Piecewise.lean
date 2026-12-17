/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Impl.Piecewise
public import SciLean.Interpolation.Internal.Impl.Interp1D
public import SciLean.Interpolation.Internal.Spec.Search

/-!
# Spec: `nearest` and `linear` at `ℝ`

For strictly increasing nodes, the pieces of `Impl.Interp.Interp1D.eval` for `linear` and
`nearest` are the pieces of `Theory.Interp.pieceIndex` (`Spec/Search.lean`), and the formulas
unfold at the found piece. `eval_linear_vec` is the vector form of the base theorem `eval_linear`
(values in `ℝ^[J]`); `eval_node_linear` and `eval_node_nearest` are the `linear` and
`nearest` cases of `eval_node`.
-/

@[expose] public section

namespace SciLean.Spec.Interp

open NumLean SciLean.Interp SciLean.Theory.Interp

variable {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ}

/-- The `piece` of `x` is `(i, i + 1)` when the search returns `i` (`i + 2 ≤ n`).
Proof: routine. -/
theorem piece_eq_some (xs : ℝ^[n]) (x : ℝ) {i : ℕ} (hi : i + 2 ≤ n)
    (h : Impl.Interp.findInterval xs x = i) :
    Impl.Interp.piece xs x = some (⟨i, by omega⟩, ⟨i + 1, by omega⟩) := by
  unfold Impl.Interp.piece
  simp only [h, show i + 1 < n by omega, ↓reduceDIte]

/-- `linear` at a node pair: the value at `x` on the piece `(a, b)`, as a plain function of the
data. Proof: routine (unfolding `eval`). -/
theorem eval_linear_of_piece (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (x : ℝ) (hn : 2 ≤ n) (a b : Fin n)
    (hp : Impl.Interp.piece xs x = some (a, b)) :
    Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs ys) x =
      ys.get a + ((x - xs.get a) / (xs.get b - xs.get a)) • (ys.get b - ys.get a) := by
  unfold Impl.Interp.Interp1D.eval
  simp only [Impl.Interp.interp1D, show ¬n < 2 by omega, ↓reduceIte]
  unfold Impl.Interp.linearEval
  rw [hp]

/-- What `linear` computes between two consecutive nodes, as a vector: for `xᵢ ≤ x ≤ xᵢ₊₁`,
`yᵢ + ((x − xᵢ)/(xᵢ₊₁ − xᵢ)) • (yᵢ₊₁ − yᵢ)`. The nodes and values are read with `GetElem`.
Proof: routine (the search returns `i`, or `i + 1` when `x = xᵢ₊₁` and that is not the last node;
at `x = xᵢ₊₁` both pieces give `yᵢ₊₁`). -/
theorem Interp1D.eval_linear_vec (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (i j : Fin n) (hij : i.val + 1 = j.val) (x : ℝ) (hxi : xs[i] ≤ x) (hxj : x ≤ xs[j]) :
    Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs ys) x =
      ys[i] + ((x - xs[i]) / (xs[j] - xs[i])) • (ys[j] - ys[i]) := by
  change _ = ys.get i + ((x - xs.get i) / (xs.get j - xs.get i)) • (ys.get j - ys.get i)
  replace hxi : xs.get i ≤ x := hxi
  replace hxj : x ≤ xs.get j := hxj
  obtain ⟨jv, hjv⟩ := j
  simp only at hij
  subst hij
  have hn : 2 ≤ n := by omega
  have hij' : xs.get i < xs.get ⟨i.1 + 1, hjv⟩ := by
    have := hx (show i < ⟨i.1 + 1, hjv⟩ from by simp only [Fin.lt_def]; omega)
    simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using this
  have hne : xs.get ⟨i.1 + 1, hjv⟩ - xs.get i ≠ 0 := by linarith
  rcases lt_or_ge x (xs.get ⟨i.1 + 1, hjv⟩) with hlt | hge
  · -- the piece of `x` is `(i, i + 1)`
    have hs : Impl.Interp.findInterval xs x = i.1 :=
      findInterval_eq_of xs hx hn x (by omega)
        (Or.inr (by simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using hxi))
        (Or.inr (by simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using hlt))
    rw [eval_linear_of_piece xs ys x hn _ _ (piece_eq_some xs x (by omega) hs)]
  · have hxe : x = xs.get ⟨i.1 + 1, hjv⟩ := le_antisymm hxj hge
    by_cases hlast : i.1 + 2 = n
    · -- `x` is the last node: the last piece is `(i, i + 1)`
      have hs : Impl.Interp.findInterval xs x = i.1 :=
        findInterval_eq_of xs hx hn x (by omega)
          (Or.inr (by simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using hxi)) (Or.inl hlast)
      rw [eval_linear_of_piece xs ys x hn _ _ (piece_eq_some xs x (by omega) hs)]
    · -- `x` is the interior node `xᵢ₊₁`: the piece is `(i + 1, i + 2)`, with value `yᵢ₊₁`
      have hs : Impl.Interp.findInterval xs x = i.1 + 1 :=
        findInterval_eq_of xs hx hn x (by omega)
          (Or.inr (by simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using hxe.ge))
          (Or.inr (by
            have := hx (show (⟨i.1 + 1, hjv⟩ : Fin n) < ⟨i.1 + 2, by omega⟩ from by
              simp only [Fin.lt_def]; omega)
            simpa [Nodes, Tensor.Lemmas.getElem_eq_get, hxe] using this))
      rw [eval_linear_of_piece xs ys x hn _ _ (piece_eq_some xs x (by omega) hs)]
      subst hxe
      rw [sub_self, zero_div, zero_smul, add_zero, div_self hne, one_smul, add_sub_cancel]


/-- `nearest` on the piece `(a, b)`: the left value up to the midpoint (included), else the right
one. Proof: routine (unfolding `eval`). -/
theorem eval_nearest_of_piece (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (x : ℝ) (hn : 2 ≤ n) (a b : Fin n)
    (hp : Impl.Interp.piece xs x = some (a, b)) :
    Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .nearest xs ys) x =
      if x ≤ (xs.get a + xs.get b) / 2 then ys.get a else ys.get b := by
  unfold Impl.Interp.Interp1D.eval
  simp only [Impl.Interp.interp1D, show ¬n < 2 by omega, ↓reduceIte]
  unfold Impl.Interp.nearestEval
  rw [hp]

/-- For `n < 2` every method is the constant `y₀` (`0` for no nodes).
Proof: routine (unfolding `eval`; the cases `n < 2` precede the dispatch on the method). -/
theorem eval_of_lt_two (p : Interp1D ℝ (ℝ^[J]) n) (hn : n < 2) (x : ℝ) :
    Impl.Interp.Interp1D.eval p x = Impl.Interp.firstValue p.values := by
  unfold Impl.Interp.Interp1D.eval
  simp only [hn, ↓reduceIte]

/-- The `linear` case of `eval_node`: the interpolant reproduces the data at the nodes.
Proof: routine (`eval_linear_vec` with the piece `(i, i + 1)`, or `(i - 1, i)` at the last node;
`n = 1` is `y₀`). -/
theorem eval_node_linear (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (hm : p.method = .linear) (i : Fin n) : Impl.Interp.Interp1D.eval p p.nodes[i] = p.values[i] :=
        by
  obtain ⟨m, xs, ys⟩ := p
  simp only at hm hx ⊢
  subst hm
  simp only [Tensor.Lemmas.getElem_eq_get]
  change Impl.Interp.Interp1D.eval (Impl.Interp.interp1D _ xs ys) _ = _
  have hn0 : 0 < n := i.pos
  by_cases hn : n < 2
  · rw [eval_of_lt_two _ hn]
    have : i = ⟨0, hn0⟩ := Fin.ext (by have := i.2; omega)
    subst this
    simp [Impl.Interp.firstValue, Impl.Interp.interp1D, hn0]
  · by_cases hi : i.1 + 1 < n
    · have : Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs ys) (xs.get i) =
          ys.get i + ((xs.get i - xs.get i) / (xs.get ⟨i.1 + 1, hi⟩ - xs.get i)) •
            (ys.get ⟨i.1 + 1, hi⟩ - ys.get i) :=
        Interp1D.eval_linear_vec xs ys hx i ⟨i.1 + 1, hi⟩ rfl (xs.get i) le_rfl
        (by
          have := hx (show i < ⟨i.1 + 1, hi⟩ from by simp only [Fin.lt_def]; omega)
          simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using this.le)
      rw [this, sub_self, zero_div, zero_smul, add_zero]
    · have hi1 : 1 ≤ i.1 := by omega
      have hne : xs.get i - xs.get ⟨i.1 - 1, by omega⟩ ≠ 0 := by
        have := hx (show (⟨i.1 - 1, by omega⟩ : Fin n) < i from by simp only [Fin.lt_def]; omega)
        simp only [Nodes, Tensor.Lemmas.getElem_eq_get] at this
        linarith
      have : Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs ys) (xs.get i) =
          ys.get ⟨i.1 - 1, by omega⟩ + ((xs.get i - xs.get ⟨i.1 - 1, by omega⟩) /
            (xs.get i - xs.get ⟨i.1 - 1, by omega⟩)) • (ys.get i - ys.get ⟨i.1 - 1, by omega⟩) :=
        Interp1D.eval_linear_vec xs ys hx ⟨i.1 - 1, by omega⟩ i (by simp; omega) (xs.get i)
        (by
          have := hx (show (⟨i.1 - 1, by omega⟩ : Fin n) < i from by simp only [Fin.lt_def]; omega)
          simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using this.le) le_rfl
      rw [this, div_self hne, one_smul, add_sub_cancel]

/-- The `nearest` case of `eval_node`: the interpolant reproduces the data at the nodes.
Proof: routine (the search returns `i` (resp. `n - 2` at the last node), and the node `xᵢ` is at
or left of (resp. right of) the midpoint of the piece; `n = 1` is `y₀`). -/
theorem eval_node_nearest (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (hm : p.method = .nearest) (i : Fin n) :
    Impl.Interp.Interp1D.eval p p.nodes[i] = p.values[i] := by
  obtain ⟨m, xs, ys⟩ := p
  simp only at hm hx ⊢
  subst hm
  simp only [Tensor.Lemmas.getElem_eq_get]
  change Impl.Interp.Interp1D.eval (Impl.Interp.interp1D _ xs ys) _ = _
  have hn0 : 0 < n := i.pos
  by_cases hn : n < 2
  · rw [eval_of_lt_two _ hn]
    have : i = ⟨0, hn0⟩ := Fin.ext (by have := i.2; omega)
    subst this
    simp [Impl.Interp.firstValue, Impl.Interp.interp1D, hn0]
  · have hn2 : 2 ≤ n := by omega
    by_cases hi : i.1 + 1 < n
    · have hlt : xs.get i < xs.get ⟨i.1 + 1, hi⟩ := by
        have := hx (show i < ⟨i.1 + 1, hi⟩ from by simp only [Fin.lt_def]; omega)
        simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using this
      have hs : Impl.Interp.findInterval xs (xs.get i) = i.1 :=
        findInterval_eq_of xs hx hn2 _ (by omega)
          (Or.inr (by simp [Nodes, Tensor.Lemmas.getElem_eq_get]))
          (Or.inr (by simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using hlt))
      rw [eval_nearest_of_piece xs ys _ hn2 _ _ (piece_eq_some xs _ (by omega) hs)]
      have hc : xs.get i ≤ (xs.get i + xs.get ⟨i.1 + 1, hi⟩) / 2 := by linarith
      simp only [hc, ↓reduceIte]
    · have hlt : xs.get ⟨i.1 - 1, by omega⟩ < xs.get i := by
        have := hx (show (⟨i.1 - 1, by omega⟩ : Fin n) < i from by simp only [Fin.lt_def]; omega)
        simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using this
      have hs : Impl.Interp.findInterval xs (xs.get i) = i.1 - 1 :=
        findInterval_eq_of xs hx hn2 _ (by omega)
          (by
            by_cases h0 : i.1 - 1 = 0
            · exact Or.inl h0
            · exact Or.inr (by simpa [Nodes, Tensor.Lemmas.getElem_eq_get] using hlt.le))
          (Or.inl (by omega))
      rw [eval_nearest_of_piece xs ys _ hn2 _ _ (piece_eq_some xs _ (by omega) hs)]
      have hi' : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      simp only [hi']
      have hc : ¬xs.get i ≤ (xs.get ⟨i.1 - 1, by omega⟩ + xs.get i) / 2 := by linarith
      simp only [hc, ↓reduceIte]

end SciLean.Spec.Interp
