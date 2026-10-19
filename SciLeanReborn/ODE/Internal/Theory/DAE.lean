module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Theory: semi-explicit index-1 DAEs

The semi-explicit DAE `y' = f(y, z)`, `0 = g(y, z)` on `E₁ × E₂` is the mass-matrix problem
`M x' = F x` with `x = (y, z)`, `M = diag(1, 0)` and `F (y, z) = (f(y, z), g(y, z))`. It has index
1 when `∂g/∂z` is invertible along the solution manifold `g(y, z) = 0`; then `z = G y` with
`g(y, G y) = 0` (implicit function theorem), and `y` solves the underlying ODE `y' = f(y, G y)`.
For index 1 the stiffly accurate methods applied to the DAE are the methods applied to the
underlying ODE with `z` given by the algebraic equations (Hairer–Wanner VI.1, VI.3;
Brenan–Campbell–Petzold; unchecked); the convergence theorem is `Proof: hard` in
`ODE.ImplicitSpec`. Definitions only. Mathlib only: no NumLean.

* `semiExplicitMass`: `M = diag(1, 0)`.
* `semiExplicitRHS`: `F (y, z) = (f(y, z), g(y, z))`, as a time-independent right-hand side.
* `IsIndexOne`: `g(y, G y) = 0` and `∂g/∂z` invertible at `(y, G y)`.
* `underlyingODE`: `y' = f(y, G y)`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.ODE

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂]

variable (E₁ E₂) in
/-- The mass operator `diag(1, 0)` of a semi-explicit DAE on `E₁ × E₂`: `(y, z) ↦ (y, 0)`; its
kernel `0 × E₂` holds the algebraic components. -/
noncomputable def semiExplicitMass : (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
  (ContinuousLinearMap.inl ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ E₁ E₂)

/-- The right-hand side `F (y, z) = (f(y, z), g(y, z))` of the semi-explicit DAE as a
time-independent `ℝ → E₁ × E₂ → E₁ × E₂`, so that `semiExplicitMass` and it form the
mass-matrix problem `M x' = F t x` of the solvers. -/
def semiExplicitRHS (f : E₁ → E₂ → E₁) (g : E₁ → E₂ → E₂) : ℝ → E₁ × E₂ → E₁ × E₂ :=
  fun _ x => (f x.1 x.2, g x.1 x.2)

/-- `G` solves the algebraic equations and the DAE has index 1 along it: `g(y, G y) = 0` for
every `y`, and the partial derivative `∂g/∂z` at `(y, G y)` is an invertible continuous linear
map (`L y`). -/
structure IsIndexOne (g : E₁ → E₂ → E₂) (G : E₁ → E₂) : Prop where
  /-- `G y` solves the algebraic equations. -/
  root : ∀ y, g y (G y) = 0
  /-- `∂g/∂z` at `(y, G y)` is invertible. -/
  invertible : ∀ y, ∃ L : E₂ ≃L[ℝ] E₂, HasFDerivAt (g y) (L : E₂ →L[ℝ] E₂) (G y)

/-- The underlying ODE `y' = f(y, G y)` of an index-1 semi-explicit DAE with `IsIndexOne g G`,
as a time-independent right-hand side on `E₁`. -/
def underlyingODE (f : E₁ → E₂ → E₁) (G : E₁ → E₂) : ℝ → E₁ → E₁ :=
  fun _ y => f y (G y)

end SciLeanReborn.Theory.ODE
