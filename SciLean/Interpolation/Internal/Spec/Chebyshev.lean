/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Types
public import SciLean.Interpolation.Internal.Impl.Chebyshev
public import SciLean.Interpolation.Internal.Spec.Defs
public import SciLean.LinearAlgebra.Internal.Spec.Scalar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spec: Chebyshev nodes

`Impl.Interp.chebyshevNodes` satisfies the theorem of `SciLean.Interpolation`, at `ℝ`, where
`ROps.cos` and `ROps.pi` are `Real.cos` and `Real.pi`.
-/

@[expose] public section

namespace SciLean.Spec.Interp

open NumLean SciLean.Interp

/-- The Chebyshev nodes, explicitly. Proof: routine. -/
theorem chebyshevNodes_eq (n : ℕ) (a b : ℝ) (i : Fin n) :
    (Impl.Interp.chebyshevNodes n a b)[i] =
      (a + b) / 2 - (b - a) / 2 * Real.cos ((2 * i + 1) * Real.pi / (2 * n)) := by
  unfold Impl.Interp.chebyshevNodes
  rw [Tensor.Lemmas.getElem_ofFn]
  change _ - _ * Real.cos ((2 * ((i : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) * Real.pi) = _
  rw [div_mul_eq_mul_div (2 * ((i : ℕ) : ℝ) + 1) (2 * (n : ℝ)) Real.pi]

/-- The Chebyshev nodes increase with the index for `a < b`.
Proof: routine (`Real.strictAntiOn_cos` on `[0, π]`, and `b - a > 0`). -/
theorem chebyshevNodes_strictMono {n : ℕ} {a b : ℝ} (hab : a < b) :
    StrictMono (Nodes (Impl.Interp.chebyshevNodes n a b)) := by
  intro i j hij
  unfold Nodes
  rw [chebyshevNodes_eq, chebyshevNodes_eq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by have := i.2; omega : 0 < n)
  have hn : (0 : ℝ) < 2 * n := by linarith
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hcos : Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * n)) <
      Real.cos ((2 * (i : ℝ) + 1) * Real.pi / (2 * n)) := by
    refine Real.strictAntiOn_cos ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
    · positivity
    · rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
    · have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      positivity
    · rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff_of_pos_right hn]; nlinarith [Real.pi_pos]
  nlinarith

end SciLean.Spec.Interp
