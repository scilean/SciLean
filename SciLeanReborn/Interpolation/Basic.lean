module

public import SciLeanReborn.Basic
public import SciLeanReborn.Interpolation.Types
public import SciLeanReborn.Interpolation.Internal.Impl.Interp1D
public import SciLeanReborn.Interpolation.Internal.Impl.Chebyshev
public import SciLeanReborn.Interpolation.Internal.Impl.Interp2D

/-!
# Interpolation: entry points

The functions of `SciLeanReborn.Interpolation`; the statements about them are in
`SciLeanReborn.Interpolation.Spec`. The bodies delegate to `Interpolation/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Interp

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

/-- Interpolate the data `(xs[i], ys[i])` with `method`. -/
@[inline] def interp1D {n : ℕ} (method : Method Y) (xs : R^[n]) (ys : Y^[n]) :
    Interp1D R Y n :=
  Impl.Interp.interp1D method xs ys

namespace Interp1D

variable {n : ℕ}

/-- Data on the uniform grid `xᵢ = lo + i * (hi - lo) / (n - 1)`. -/
def uniform (method : Method Y) (lo hi : R) (ys : Y^[n]) : Interp1D R Y n :=
  Impl.Interp.Interp1D.uniform method lo hi ys

/-- Evaluate the interpolant at `x`. Outside `[x₀, xₙ₋₁]` the first or last piece is extended
(`lagrange`: the polynomial is evaluated as is). -/
def eval (p : Interp1D R Y n) (x : R) : Y :=
  Impl.Interp.Interp1D.eval p x

/-- Derivative of the interpolant at `x` (one-sided at the nodes for `linear`; `nearest`
gives `0`). -/
def deriv (p : Interp1D R Y n) (x : R) : Y :=
  Impl.Interp.Interp1D.deriv p x

/-- `∫ t in a..b, p.eval t`, computed exactly from the piecewise polynomial. -/
def integral (p : Interp1D R Y n) (a b : R) : Y :=
  Impl.Interp.Interp1D.integral p a b

end Interp1D

/-- Chebyshev nodes of the first kind on `[a, b]`: `(a + b)/2 + (b - a)/2 * cos ((2i + 1)π / 2n)`,
sorted increasingly. The right nodes for `Method.lagrange`. -/
def chebyshevNodes (n : ℕ) (a b : R) : R^[n] :=
  Impl.Interp.chebyshevNodes n a b

namespace Interp2D

variable {n m : ℕ}

/-- Evaluate at `(x, y)`: interpolate every column in `x`, then the results in `y`. -/
def eval (p : Interp2D R Y n m) (x y : R) : Y :=
  Impl.Interp.Interp2D.eval p x y

end Interp2D

end SciLeanReborn.Interp
