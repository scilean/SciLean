module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types

/-!
# Finite differences: ENO and WENO reconstruction

Reconstruction of the interface values from cell averages (Shu, ICASE 97-65, 1998).

* `reconstruct`, `reconstructInPlace`: both interface values `u⁻ᵢ₊₁/₂`, `u⁺ᵢ₊₁/₂` of every cell.
* `reconstructWindow`: the left-biased value at the right interface of a cell from a window of
  five cell averages (the building block of `reconstruct`).
* `substencilWeights`, `substencilValues5`, `smoothnessIndicators5`, `weno5Weights`,
  `wenoZ5Weights`, `enoShift`: the pieces of the WENO5 and ENO formulas, exposed so that the
  statements can speak about them.

Cell averages `ū : R^[n]` are on the cells `[x₀ + i h, x₀ + (i + 1) h]`, the interface `i + 1/2`
is the point `x₀ + (i + 1) h`. The finite-difference WENO of `ConservationLaws` reconstructs the
split fluxes `f^±` with the same functions (point values stand in for the cell averages). The
statements about these functions are in `SciLeanReborn.FiniteDifferences.ReconstructionSpec`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The weights `cⱼ`, `j = 0, …, r - 1`, of the reconstruction of the interface value at the
right end of a cell from the `r` cell averages of the stencil whose cells are `l` to the left of
the cell, up to `r - 1 - l` to its right: `u(x_{i+1/2}) ≈ ∑ⱼ cⱼ ū_{i - l + j}` (Shu 1998,
Eq. 2.21, `c_{r,l}`, unchecked). Requires `l < r`; the formula is exact on polynomials of degree
`< r`. E.g. `r = 2`, `l = 1` is `(-1/2, 3/2)` and `r = 3`, `l = 1` is `(-1/6, 5/6, 1/3)`. -/
def substencilWeights (r l : ℕ) : R^[r] :=
  sorry

/-- The three third-order reconstructions `qₖ` of the right interface value of the centre cell
(position `2`) of the window `v = (ū_{i-2}, …, ū_{i+2})` from the three-cell substencils
`S₀ = {i-2, i-1, i}`, `S₁ = {i-1, i, i+1}`, `S₂ = {i, i+1, i+2}`:
`q₀ = (2 v₀ - 7 v₁ + 11 v₂) / 6`, `q₁ = (-v₁ + 5 v₂ + 2 v₃) / 6`, `q₂ = (2 v₂ + 5 v₃ - v₄) / 6`
(Jiang and Shu 1996, Eq. 2.11; unchecked). -/
def substencilValues5 (v : R^[5]) : R^[3] :=
  sorry

/-- The smoothness indicators `βₖ` of the three substencils of the window `v`
(Jiang and Shu 1996, Eq. 2.17, unchecked):
`β₀ = 13/12 (v₀ - 2 v₁ + v₂)² + 1/4 (v₀ - 4 v₁ + 3 v₂)²`,
`β₁ = 13/12 (v₁ - 2 v₂ + v₃)² + 1/4 (v₁ - v₃)²`,
`β₂ = 13/12 (v₂ - 2 v₃ + v₄)² + 1/4 (3 v₂ - 4 v₃ + v₄)²`. They are `≥ 0`. -/
def smoothnessIndicators5 (v : R^[5]) : R^[3] :=
  sorry

/-- The nonlinear weights of WENO-JS for the window `v`: with the linear weights
`d = (1/10, 3/5, 3/10)`, `αₖ = dₖ / (ε + βₖ) ^ p` and `ωₖ = αₖ / ∑ⱼ αⱼ`. For `ε > 0` they are
positive and sum to `1`. -/
def weno5Weights (ε : R) (p : ℕ) (v : R^[5]) : R^[3] :=
  sorry

/-- The nonlinear weights of WENO-Z for the window `v` (Borges et al. 2008): with
`τ = |β₀ - β₂|`, `αₖ = dₖ (1 + (τ / (ε + βₖ)) ^ p)` and `ωₖ = αₖ / ∑ⱼ αⱼ`. For `ε > 0` they are
positive and sum to `1`. -/
def wenoZ5Weights (ε : R) (p : ℕ) (v : R^[5]) : R^[3] :=
  sorry

/-- The ENO choice of the `r`-cell stencil (`r ∈ {2, 3}`) for the centre cell (position `2`) of
the window `v`: the number of cells of the stencil to the left of the centre cell. The stencil
is grown from the centre cell, adding at each step the neighbour (left or right) with the
smaller absolute undivided difference, the left one on a tie. The result is `< r`. -/
def enoShift (r : ℕ) (v : R^[5]) : ℕ :=
  sorry

/-- The left-biased reconstruction `u⁻` at the right interface of the centre cell of the
window `v = (ū_{i-2}, …, ū_{i+2})` by `method`: `eno2` and `eno3` the polynomial through the
`enoShift` stencil (`substencilWeights r (enoShift r v)`), `weno3` the combination of the two
two-cell reconstructions with the linear weights `(1/3, 2/3)` and nonlinear weights of
Jiang–Shu type on `(ū_{i-1}, ū_i)`, `(ū_i, ū_{i+1})`, `weno5` and `wenoZ5` the combination
`∑ₖ ωₖ qₖ` with `weno5Weights` resp. `wenoZ5Weights`. Methods narrower than the window ignore
the outer cells. -/
def reconstructWindow (method : Reconstruction R) (v : R^[5]) : R :=
  sorry

/-- The two interface values of every cell of `ū : R^[n]`, written into the buffers
`dstMinus` and `dstPlus`: the first result at `i` is `u⁻ᵢ₊₁/₂`, the value at the interface
`x₀ + (i + 1) h` reconstructed from the left (`reconstructWindow` on `ū_{i-2}, …, ū_{i+2}`), the
second is `u⁺ᵢ₊₁/₂`, reconstructed from the right (the mirror image: `reconstructWindow` on
`ū_{i+3}, …, ū_{i-1}`). Cells outside `0, …, n - 1` are read from the ghost values of `bc`
(`Boundary`; `method.ghostCells` per side), so with `periodic` there are `n` interfaces and with
the other boundaries the interface `n - 1/2` is the right end of the domain. `ū` is only read. -/
def reconstructInPlace {n : ℕ} (method : Reconstruction R) (bc : Boundary R) (ū : R^[n])
    (dstMinus dstPlus : R^[n]) : R^[n] × R^[n] :=
  sorry

/-- The two interface values of every cell of `ū : R^[n]`, see `reconstructInPlace` (the pure
variant, defined from it): `(u⁻, u⁺)` with `u⁻ᵢ = u⁻ᵢ₊₁/₂` and `u⁺ᵢ = u⁺ᵢ₊₁/₂`. -/
def reconstruct {n : ℕ} (method : Reconstruction R) (bc : Boundary R) (ū : R^[n]) :
    R^[n] × R^[n] :=
  reconstructInPlace method bc ū 0 0

end SciLeanReborn.FinDiff
