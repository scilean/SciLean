module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Reconstruction

/-!
# Finite differences: ENO and WENO reconstruction

Reconstruction of the interface values from cell averages (Shu, ICASE 97-65, 1998).

* `reconstruct`, `reconstructInPlace`: both interface values `u⁻ᵢ₊₁/₂`, `u⁺ᵢ₊₁/₂` of every cell
  by a `Reconstruction` method (`eno2`, `eno3`, `weno3`, `weno5`, `wenoZ5`).

Cell averages `ū : R^[n]` are on the cells `[x₀ + i h, x₀ + (i + 1) h]`, the interface `i + 1/2`
is the point `x₀ + (i + 1) h`. The finite-difference WENO of `ConservationLaws` reconstructs the
split fluxes `f^±` with the same functions (point values stand in for the cell averages). The
formulas of the methods (substencil weights, smoothness indicators, nonlinear weights, the ENO
choice) are the Theory definitions in `Internal/Theory/Reconstruction.lean`, which the
statements in `SciLeanReborn.FiniteDifferences.ReconstructionSpec` use.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The two interface values of every cell of `ū : R^[n]`, written into the buffers
`dstMinus` and `dstPlus`: the first result at `i` is `u⁻ᵢ₊₁/₂`, the value at the interface
`x₀ + (i + 1) h` reconstructed from the left (by `method` from the window `ū_{i-2}, …, ū_{i+2}`,
the cells to the left of the interface weighted by the method: the polynomial through the
`method`'s stencil for `eno2`/`eno3`, the nonlinear combination of its substencil values for
`weno3`/`weno5`/`wenoZ5`), the second is `u⁺ᵢ₊₁/₂`, reconstructed from the right (the same on
the mirrored window `ū_{i+3}, …, ū_{i-1}`). Cells outside `0, …, n - 1` are read from the ghost
values of `bc`
(`Boundary`; `method.ghostCells` per side), so with `periodic` there are `n` interfaces and with
the other boundaries the interface `n - 1/2` is the right end of the domain. `ū` is only read. -/
def reconstructInPlace {n : ℕ} (method : Reconstruction R) (bc : Boundary R) (ū : R^[n])
    (dstMinus dstPlus : R^[n]) : R^[n] × R^[n] :=
  Impl.FinDiff.reconstructInPlace method bc ū dstMinus dstPlus

/-- The two interface values of every cell of `ū : R^[n]`, see `reconstructInPlace` (the pure
variant, defined from it): `(u⁻, u⁺)` with `u⁻ᵢ = u⁻ᵢ₊₁/₂` and `u⁺ᵢ = u⁺ᵢ₊₁/₂`. -/
def reconstruct {n : ℕ} (method : Reconstruction R) (bc : Boundary R) (ū : R^[n]) :
    R^[n] × R^[n] :=
  reconstructInPlace method bc ū 0 0

end SciLeanReborn.FinDiff
