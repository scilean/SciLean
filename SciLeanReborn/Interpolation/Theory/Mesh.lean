module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Interpolation: the mesh of a node set

The interval spanned by strictly increasing nodes and their largest spacing, for nodes given as a
function `Fin n → ℝ`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Interp

/-- The interval `[x₀, xₙ₋₁]` spanned by the nodes. -/
def span {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) : Set ℝ :=
  Set.Icc (x ⟨0, hn⟩) (x ⟨n - 1, by omega⟩)

/-- The largest node spacing. -/
noncomputable def meshSize {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ⨆ i : Fin n, ⨆ j : Fin n, (if i.val + 1 = j.val then x j - x i else 0)

end SciLeanReborn.Theory.Interp
