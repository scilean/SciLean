module

public import SciLeanReborn.Interpolation.Types
public import SciLeanReborn.Interpolation.Internal.Impl.Interp1D
public import SciLeanReborn.Interpolation.Internal.Impl.Chebyshev
public import SciLeanReborn.Interpolation.Internal.Spec.Chebyshev
public import SciLeanReborn.Interpolation.Internal.Spec.Defs
public import SciLeanReborn.Interpolation.Internal.Spec.Piecewise
public import SciLeanReborn.Interpolation.Internal.Theory.Linear
public import SciLeanReborn.Interpolation.Internal.Theory.Spline
public import SciLeanReborn.Interpolation.Internal.Theory.SplineError
public import SciLeanReborn.Interpolation.Internal.Spec.Spline
public import SciLeanReborn.Interpolation.Internal.Spec.Lagrange
public import SciLeanReborn.Interpolation.Internal.Theory.Lagrange
public import SciLeanReborn.Interpolation.Internal.Theory.Chebyshev
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Spec: one-dimensional interpolation

`Impl.Interp.interp1D` and `Impl.Interp.Interp1D.eval` satisfy the theorems of
`SciLeanReborn.Interpolation`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Interp

open NumLean SciLeanReborn.Interp

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- Every method interpolates the data.
Proof: routine (case on the method: `eval_node_nearest`, `eval_node_linear`, `eval_node_cubicSpline`
and `eval_node_lagrange`, each including `n ≤ 1`). -/
theorem Interp1D.eval_node {n : ℕ} (p : Interp1D ℝ (ℝ^[J]) n) (hx : StrictMono (Nodes p.nodes))
    (i : Fin n) : Impl.Interp.Interp1D.eval p p.nodes[i] = p.values[i] := by
  cases hm : p.method with
  | nearest => exact eval_node_nearest p hx hm i
  | linear => exact eval_node_linear p hx hm i
  | cubicSpline bc => exact eval_node_cubicSpline p hx bc hm i
  | lagrange => exact eval_node_lagrange p hx hm i

/-- What `linear` computes between two consecutive nodes, componentwise.
Proof: routine (`eval_linear_vec`, then the components of `+`, `-` and `•`). -/
theorem Interp1D.eval_linear {n : ℕ} (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs))
    (i j : Fin n) (hij : i.val + 1 = j.val) (x : ℝ) (hxi : xs[i] ≤ x) (hxj : x ≤ xs[j]) (k : J) :
    (Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs ys) x)[k] =
      Vals ys i k + (x - Nodes xs i) / (Nodes xs j - Nodes xs i) * (Vals ys j k - Vals ys i k) := by
  rw [Interp1D.eval_linear_vec xs ys hx i j hij x hxi hxj]
  simp only [Tensor.getElem_add, Tensor.getElem_sub, Tensor.getElem_smul, smul_eq_mul]
  simp [Vals, Nodes, Tensor.getElem_eq_get]

/-- Piecewise linear interpolation error: `h² / 8 * M` for `‖f''‖ ≤ M`.
Proof: routine (the piece of `x` from `findInterval`; `eval_linear_vec` on `sample f xs`;
`Theory.Interp.norm_sub_linear_le` on the piece, whose length is at most `meshSize`). -/
theorem Interp1D.linear_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 2 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 2 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - Impl.Interp.Interp1D.eval (Impl.Interp.interp1D .linear xs (sample f xs)) x‖ ≤
      meshSize xs ^ 2 / 8 * M := by
  have hx0 : Nodes xs ⟨0, by omega⟩ ≤ x := hxx.1
  have hx1 : x ≤ Nodes xs ⟨n - 1, by omega⟩ := hxx.2
  have hple := Theory.Interp.pieceIndex_le (Nodes xs) x
  set p := Theory.Interp.pieceIndex (Nodes xs) x with hp
  have hpn : p + 1 < n := by omega
  have hxi : Nodes xs ⟨p, by omega⟩ ≤ x := by
    by_cases h0 : p = 0
    · simpa [h0] using hx0
    · exact Theory.Interp.pieceIndex_le_of_ne_zero hn h0
  have hxj : x ≤ Nodes xs ⟨p + 1, hpn⟩ := by
    by_cases h1 : p = n - 2
    · have : (⟨p + 1, hpn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]
      exact hx1
    · exact (Theory.Interp.lt_pieceIndex_succ hn h1).le
  have hlt : Nodes xs ⟨p, by omega⟩ < Nodes xs ⟨p + 1, hpn⟩ :=
    hx (show (⟨p, by omega⟩ : Fin n) < ⟨p + 1, hpn⟩ from by simp [Fin.lt_def])
  have hev := Interp1D.eval_linear_vec xs (sample f xs) hx ⟨p, by omega⟩ ⟨p + 1, hpn⟩ rfl x
    (by simpa [Nodes, Tensor.getElem_eq_get] using hxi)
    (by simpa [Nodes, Tensor.getElem_eq_get] using hxj)
  have hs : ∀ i : Fin n, (sample f xs).get i = f (xs.get i) := fun i => by
    simp [sample, ← Tensor.getElem_eq_get, Tensor.getElem_ofFn]
  rw [hev, hs, hs]
  have hmono : ∀ i j : Fin n, i ≤ j → Nodes xs i ≤ Nodes xs j := fun i j h => hx.monotone h
  have hsub : Set.Icc (Nodes xs ⟨p, by omega⟩) (Nodes xs ⟨p + 1, hpn⟩) ⊆ span xs (by omega) := by
    intro t ht
    exact ⟨(hmono _ _ (by simp [Fin.le_def])).trans ht.1,
      ht.2.trans (hmono _ _ (by simp [Fin.le_def]; omega))⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hxx)
  have key := Theory.Interp.norm_sub_linear_le (E := ℝ^[J]) hlt (f := f) (hf.mono hsub)
    (M := M) (fun t ht => hM t (hsub ⟨ht.1.le, ht.2.le⟩)) (x := x) ⟨hxi, hxj⟩
  have hmesh := Theory.Interp.sub_le_meshSize (Nodes xs) (i := ⟨p, by omega⟩) (j := ⟨p + 1, hpn⟩)
      rfl
  have hd : 0 ≤ Nodes xs ⟨p + 1, hpn⟩ - Nodes xs ⟨p, by omega⟩ := by linarith
  have hsq : (Nodes xs ⟨p + 1, hpn⟩ - Nodes xs ⟨p, by omega⟩) ^ 2 ≤ meshSize xs ^ 2 :=
    pow_le_pow_left₀ hd hmesh 2
  refine key.trans ?_
  nlinarith

/-- The cubic spline is `C²` on `[x₀, xₙ₋₁]` and a cubic polynomial on every piece.
Proof: the moments solve the tridiagonal continuity system (`splineMoments_momentEq`), so `eval` is
the moment-form spline (`eval_cubicSpline_eq_splineEval`), which is `C²` on the span
(`Theory.Interp.splineEval_contDiffOn`) and, on `[xᵢ, xᵢ₊₁]`, the piece `i` in its monomial form
(`splineEval_eq_piece`, `splinePiece_eq_poly`). -/
theorem Interp1D.cubicSpline_smooth {n : ℕ} (bc : BoundaryCondition (ℝ^[J])) (xs : ℝ^[n])
    (ys : (ℝ^[J])^[n]) (hx : StrictMono (Nodes xs)) (hn : 2 ≤ n) :
    ContDiffOn ℝ 2 (Impl.Interp.Interp1D.eval (Impl.Interp.interp1D (.cubicSpline bc) xs ys))
      (span xs (by omega)) ∧
    ∀ i j : Fin n, i.val + 1 = j.val → ∃ c₀ c₁ c₂ c₃ : ℝ^[J],
      ∀ x ∈ Set.Icc xs[i] xs[j],
        Impl.Interp.Interp1D.eval (Impl.Interp.interp1D (.cubicSpline bc) xs ys) x =
          c₀ + x • c₁ + x ^ 2 • c₂ + x ^ 3 • c₃ := by
  have hmom := splineMoments_momentEq bc xs ys hx hn
  refine ⟨(Theory.Interp.splineEval_contDiffOn hx hn hmom).congr fun x _ =>
    eval_cubicSpline_eq_splineEval bc xs ys hx hn x, ?_⟩
  intro i j hij
  obtain ⟨iv, hiv⟩ := i
  obtain ⟨jv, hjv⟩ := j
  simp only at hij
  subst hij
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := Theory.Interp.exists_splineEval_poly (x := Nodes xs)
    (y := fun i => ys[i]) (M := fun i => (Impl.Interp.Spline.splineMoments bc xs ys)[i]) hx hjv
  exact ⟨c₀, c₁, c₂, c₃, fun x hxx => (eval_cubicSpline_eq_splineEval bc xs ys hx hn x).trans
    (hc x hxx)⟩

/-- Clamped cubic spline error with exact end slopes (one-sided end slopes within `[x₀, xₙ₋₁]`):
`5/384 * h⁴ * M` for `‖f⁗‖ ≤ M` (Hall–Meyer 1976).
Proof: composition: the computed clamped moments solve the clamped moment equations
(`splineMoments_clamped_eq` for the data `sample f xs`), `eval` is the moment-form spline
(`eval_cubicSpline_eq_splineEval`), and the bound is `Theory.Interp.cubicSpline_clamped_error_le`,
the one `Proof: hard` theorem of the phase. -/
theorem Interp1D.cubicSpline_clamped_error_le {n : ℕ} (xs : ℝ^[n]) (hx : StrictMono (Nodes xs))
    (hn : 2 ≤ n) (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ 4 f (span xs (by omega))) (M : ℝ)
    (hM : ∀ x ∈ span xs (by omega), ‖iteratedDeriv 4 f x‖ ≤ M) (x : ℝ)
    (hxx : x ∈ span xs (by omega)) :
    ‖f x - Impl.Interp.Interp1D.eval
        (Impl.Interp.interp1D (.cubicSpline (.clamped (derivWithin f (span xs (by omega)) xs[(⟨0, by
            omega⟩ : Fin n)])
          (derivWithin f (span xs (by omega)) xs[(⟨n - 1, by omega⟩ : Fin n)]))) xs (sample f xs))
              x‖ ≤
      5 / 384 * meshSize xs ^ 4 * M := by
  exact clamped_error_of_slopes xs hx hn f _ _ hf M hM rfl rfl x hxx

/-- Polynomial interpolation error at Chebyshev nodes:
`(b - a)ⁿ / (2^(2n - 1) * n!) * M` for `‖f⁽ⁿ⁾‖ ≤ M` on `[a, b]`.
Proof: routine (`eval_lagrange_vec` and the Chebyshev nodes as `Theory.Interp.chebyshevNode`
(`chebyshevNodes_eq`); then `Theory.Interp.lagrange_chebyshev_error_le`, Cauchy's interpolation
error with the nodal bound `|∏ (x - xᵢ)| ≤ 2 ((b-a)/4)ⁿ`). -/
theorem Interp1D.lagrange_chebyshev_error_le (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ^[J]) (hf : ContDiffOn ℝ n f (Set.Icc a b)) (M : ℝ)
    (hM : ∀ x ∈ Set.Icc a b, ‖iteratedDeriv n f x‖ ≤ M) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    ‖f x - Impl.Interp.Interp1D.eval
        (Impl.Interp.interp1D .lagrange (Impl.Interp.chebyshevNodes n a b)
          (sample f (Impl.Interp.chebyshevNodes n a b))) x‖ ≤
      (b - a) ^ n / (2 ^ (2 * n - 1) * n.factorial) * M := by
  have hnodes : Nodes (Impl.Interp.chebyshevNodes n a b) = Theory.Interp.chebyshevNode n a b := by
    funext i
    unfold Nodes Theory.Interp.chebyshevNode
    exact chebyshevNodes_eq n a b i
  have hy : (fun i => (sample f (Impl.Interp.chebyshevNodes n a b))[i]) =
      f ∘ Theory.Interp.chebyshevNode n a b := by
    funext i
    simp only [sample, Tensor.getElem_ofFn, Function.comp]
    rw [← hnodes]
    rfl
  rw [eval_lagrange_vec _ _ (chebyshevNodes_strictMono hab), hnodes, hy]
  exact Theory.Interp.lagrange_chebyshev_error_le hn hab hf
    (fun t ht => hM t ⟨ht.1.le, ht.2.le⟩) hx

end SciLeanReborn.Spec.Interp
