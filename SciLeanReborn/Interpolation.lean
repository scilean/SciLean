module

public import SciLeanReborn.Basic
public import SciLeanReborn.Interpolation.Types
public import SciLeanReborn.Interpolation.Basic
public import SciLeanReborn.Interpolation.Spec

/-!
# Interpolation

Data `(xᵢ, yᵢ)` on strictly increasing nodes, with values `Y` with `HasDefaultFlatRepr Y` (`R`, `R^[J]`, nested tensors); a product value is
passed as two tables.

* `Interp1D R Y n` is **data**: nodes, values, the method. `eval`, `deriv` and `integral` are
  functions of that data; nothing is precomputed or hidden in closures, so the theorems are
  about plain functions of the inputs.
* Methods: `nearest`, `linear`, `cubicSpline` (with a boundary condition), `lagrange`
  (one polynomial through all nodes, evaluated by the barycentric formula; use it with
  `chebyshevNodes`).
* Uniform grids are the special case `Interp1D.uniform lo hi values`.
* `Interp2D` is the tensor product on a rectangular grid `xs × ys`.

Scattered data, radial basis functions and non-uniform multidimensional grids are out of scope
for this proposal.
-/
