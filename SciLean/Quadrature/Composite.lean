module

public import SciLean.Basic
public import SciLean.Quadrature.Types
public import SciLean.Quadrature.Internal.Impl.Rule

/-!
# Quadrature: applying a rule

`Rule.apply` (a rule on `[a, b]`) and `Rule.composite` (on `m` equal subintervals). The
statements are in the other `Composite*` files.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Rule

variable {n : ℕ}

section Apply

variable {Y : Type} [AddGroupOps Y] [SMul R Y]

/-- Apply the rule on `[a, b]`: `(b - a)/2 • ∑ i, wᵢ • f ((a + b)/2 + (b - a)/2 * xᵢ)`. -/
def apply (r : Rule R n) (f : R → Y) (a b : R) : Y := Impl.Quad.Rule.apply r f a b

/-- Composite rule: `[a, b]` split into `m` equal subintervals, the rule applied on each. -/
def composite (r : Rule R n) (m : ℕ) (f : R → Y) (a b : R) : Y :=
  Impl.Quad.Rule.composite r m f a b

end Apply

end Rule

end SciLean.Quad
