module

public import SciLeanReborn.Interpolation.Types
public import SciLeanReborn.Interpolation.Internal.Theory.Mesh

/-!
# Interpolation: vocabulary of the specification

The statements of `SciLeanReborn.Interpolation` talk about nodes, values and samples of tensors
through these functions; `span` and `meshSize` are the Mathlib-only notions of
`Theory/Mesh.lean` applied to the nodes as a function.
-/

@[expose] public section

namespace SciLeanReborn.Interp

open NumLean

variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The nodes as a function. -/
def Nodes {n : ℕ} (xs : ℝ^[n]) : Fin n → ℝ := fun i => xs[i]

/-- The interval `[x₀, xₙ₋₁]` spanned by the nodes. -/
def span {n : ℕ} (xs : ℝ^[n]) (hn : 0 < n) : Set ℝ :=
  Theory.Interp.span (Nodes xs) hn

/-- The largest node spacing. -/
noncomputable def meshSize {n : ℕ} (xs : ℝ^[n]) : ℝ :=
  Theory.Interp.meshSize (Nodes xs)

/-- The values as a function of node and component. -/
-- GAP(N14): `Nodes`/`Vals` keep `GetElem` out of the arithmetic of statements, see design.md §12.
def Vals {n : ℕ} (ys : (ℝ^[J])^[n]) (i : Fin n) (k : J) : ℝ := ys[i][k]

/-- The data `f xᵢ` sampled at the nodes. -/
noncomputable def sample {n : ℕ} (f : ℝ → ℝ^[J]) (xs : ℝ^[n]) : (ℝ^[J])^[n] :=
  Tensor.ofFn fun i : Fin n => f xs[i]

end SciLeanReborn.Interp
