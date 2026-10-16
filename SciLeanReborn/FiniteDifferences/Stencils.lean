module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils

/-!
# Finite differences: stencils

* `fornberg`: the weights of the `m`-th derivative on arbitrary nodes (Fornberg's recursion).
* `Stencil.uniform`: the Fornberg stencil on integer offsets (unit spacing).
* `Stencil.forward1`, `backward1`, `forward2`, `backward2`, `central2`, `central4`,
  `secondCentral2`, `secondCentral4`: the named stencils, built by `Stencil.uniform`.
* `Stencil.applyAt`: a stencil applied to a function at a point.
* `Stencil.apply`, `Stencil.applyInPlace`: a stencil applied to grid data `R^[n]` with a
  `Boundary`.

The statements about these functions are in `SciLeanReborn.FiniteDifferences.StencilsSpec`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The weights `wⱼ` of the finite difference formula for the `m`-th derivative at the point
`x₀` on the pairwise distinct `nodes`, by Fornberg's recursion (Math. Comp. 51, 1988): the unique
weights with `∑ⱼ wⱼ p(xⱼ) = p⁽ᵐ⁾(x₀)` for every polynomial `p` of degree `< k`. For `m ≥ k`
the derivative of such a polynomial vanishes, and the weights are `0`. Repeated nodes give a
division by zero (at `Float`, `inf` or `nan`). -/
def fornberg {k : ℕ} (nodes : R^[k]) (x₀ : R) (m : ℕ) : R^[k] :=
  Impl.FinDiff.fornberg nodes x₀ m

/-- The stencil of the `m`-th derivative on the integer `offsets` (grid units, pairwise
distinct): the weights are `fornberg` on the nodes `oⱼ` at `0` (unit spacing), so the value at
the node `i` of a grid of spacing `h` is `(∑ⱼ wⱼ u_{i + oⱼ}) / h ^ m`. The formal order is
`k - m` (the exactness on polynomials of degree `< k`), and one more when `offsets` are symmetric
and `k - m` is odd (the leading error term of a symmetric stencil has the parity of its
`derivative`, so it cancels): `order` is the exponent of the leading error term, which is what
the Richardson extrapolation of `Derivatives.derivative` needs. -/
def Stencil.uniform {k : ℕ} (offsets : Vector ℤ k) (m : ℕ) : Stencil R k :=
  Impl.FinDiff.Stencil.uniform offsets m

namespace Stencil

/-- Forward difference `(u_{i+1} - uᵢ) / h`, first derivative, order 1. -/
def forward1 : Stencil R 2 := { Stencil.uniform #v[0, 1] 1 with order := 1 }

/-- Backward difference `(uᵢ - u_{i-1}) / h`, first derivative, order 1. -/
def backward1 : Stencil R 2 := { Stencil.uniform #v[-1, 0] 1 with order := 1 }

/-- One-sided three-point forward difference `(-3 uᵢ + 4 u_{i+1} - u_{i+2}) / (2 h)`, first
derivative, order 2. -/
def forward2 : Stencil R 3 := { Stencil.uniform #v[0, 1, 2] 1 with order := 2 }

/-- One-sided three-point backward difference `(3 uᵢ - 4 u_{i-1} + u_{i-2}) / (2 h)`, first
derivative, order 2. -/
def backward2 : Stencil R 3 := { Stencil.uniform #v[-2, -1, 0] 1 with order := 2 }

/-- Central difference `(u_{i+1} - u_{i-1}) / (2 h)`, first derivative, order 2. -/
def central2 : Stencil R 2 := { Stencil.uniform #v[-1, 1] 1 with order := 2 }

/-- Five-point central difference `(u_{i-2} - 8 u_{i-1} + 8 u_{i+1} - u_{i+2}) / (12 h)`, first
derivative, order 4. -/
def central4 : Stencil R 4 := { Stencil.uniform #v[-2, -1, 1, 2] 1 with order := 4 }

/-- Second difference `(u_{i-1} - 2 uᵢ + u_{i+1}) / h²`, second derivative, order 2. -/
def secondCentral2 : Stencil R 3 := { Stencil.uniform #v[-1, 0, 1] 2 with order := 2 }

/-- Five-point second difference
`(-u_{i-2} + 16 u_{i-1} - 30 uᵢ + 16 u_{i+1} - u_{i+2}) / (12 h²)`, second derivative, order 4. -/
def secondCentral4 : Stencil R 5 := { Stencil.uniform #v[-2, -1, 0, 1, 2] 2 with order := 4 }

/-- The stencil applied to a function at `x` with spacing `h`:
`(∑ⱼ wⱼ f (x + oⱼ h)) / h ^ derivative`. The approximation of `f⁽ᵐ⁾ x`. -/
def applyAt {k : ℕ} (s : Stencil R k) (f : R → R) (x h : R) : R :=
  Impl.FinDiff.Stencil.applyAt s f x h

/-- The stencil applied to the grid data `u : R^[n]` with the boundary treatment `bc`, written
into the buffer `dst`: `dst[i] = (∑ⱼ wⱼ u_{i + oⱼ}) / h ^ derivative`, where a node outside
`0, …, n - 1` is read from the ghost values of `bc` (`Boundary`); `oneSided` needs
`n ≥ max k (order + derivative)` (otherwise the stencil does not fit and the result is
unspecified). `u` is only read. The old contents of `dst` are never read, and `dst` is reused when
it is unique. -/
def applyInPlace {k n : ℕ} (s : Stencil R k) (bc : Boundary R) (h : R) (u : R^[n])
    (dst : R^[n]) : R^[n] :=
  Impl.FinDiff.Stencil.applyInPlace s bc h u dst

/-- The stencil applied to the grid data `u : R^[n]`, see `applyInPlace` (the pure variant,
defined from it). -/
def apply {k n : ℕ} (s : Stencil R k) (bc : Boundary R) (h : R) (u : R^[n]) : R^[n] :=
  s.applyInPlace bc h u 0

end Stencil

end SciLeanReborn.FinDiff
