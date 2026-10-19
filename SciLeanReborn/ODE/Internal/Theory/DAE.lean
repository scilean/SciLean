module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import SciLeanReborn.ODE.Internal.Theory.Implicit

/-!
# Theory: semi-explicit index-1 DAEs

The semi-explicit DAE `y' = f(y, z)`, `0 = g(y, z)` on `E₁ × E₂` is the mass-matrix problem
`M x' = F x` with `x = (y, z)`, `M = diag(1, 0)` and `F (y, z) = (f(y, z), g(y, z))`. It has index
1 when `∂g/∂z` is invertible along the solution manifold `g(y, z) = 0`; then `z = G y` with
`g(y, G y) = 0` (implicit function theorem), and `y` solves the underlying ODE `y' = f(y, G y)`.
For index 1 the stiffly accurate methods applied to the DAE are the methods applied to the
underlying ODE with `z` given by the algebraic equations (Hairer–Wanner VI.1, VI.3;
Brenan–Campbell–Petzold; unchecked). Definitions, and the convergence theorem
`dirk_indexOne_error_le` (`Proof: hard`). Mathlib only (and `Theory/Implicit.lean`): no NumLean.

* `semiExplicitMass`: `M = diag(1, 0)`.
* `semiExplicitRHS`: `F (y, z) = (f(y, z), g(y, z))`, as a time-independent right-hand side.
* `IsIndexOne`: `g(y, G y) = 0` and `∂g/∂z` invertible at `(y, G y)`.
* `underlyingODE`: `y' = f(y, G y)`.
* `dirk_indexOne_error_le`: a stiffly accurate DIRK of order `p` converges with order `p` in both
  components (`Proof: hard`).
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

/-- **Index-1 convergence of stiffly accurate DIRK methods.** Let the semi-explicit DAE
`y' = f(y, z)`, `0 = g(y, z)` have index 1 along `z = G y` (`IsIndexOne g G`, and `G y` the only
root of `g y`), with `f`, `g`, `G` of class `C^(p+1)`, `y ↦ f(y, G y)` `L`-Lipschitz and `G`
`LG`-Lipschitz, and let `(y, z)` be a solution. Take a stiffly accurate tableau of order `p ≤ 4`
(`HasOrder`, `cᵢ = ∑ⱼ aᵢⱼ`) whose only explicit stage is the first (`aᵢᵢ = 0 → i = 0`). Then the
steps of the solvers (Z-form stages for `M = diag(1, 0)` with `z₀ = 0` at an explicit stage, and
`x₁ = x + z_last`) from `(y t0, z t0)` on the grid `tₙ = t0 + n h` satisfy
`‖yₙ - y t1‖ ≤ C hᵖ` and `‖zₙ - z t1‖ ≤ C hᵖ` at `n = steps`, for all small enough `h`
(Hairer–Wanner VI.1, Theorem 1.1, and VI.3; unchecked).
Proof: hard (the reduction to the underlying ODE, which is the statement
`dirk_indexOne_reduction` of `ODE.ImplicitSpec`: every stage satisfies `g = 0`, so the `y`-part is
the DIRK applied to `y' = f(y, G y)` and `zₙ = G yₙ`; then `dirk_error_le` with `M = 1` and the
Lipschitz bound of `G`). -/
theorem dirk_indexOne_error_le {s p : ℕ} (f : E₁ → E₂ → E₁) (g : E₁ → E₂ → E₂) (G : E₁ → E₂)
    (hG : IsIndexOne g G) (huniq : ∀ y z, g y z = 0 → z = G y)
    (hf : ContDiff ℝ (p + 1) fun q : E₁ × E₂ => f q.1 q.2)
    (hg : ContDiff ℝ (p + 1) fun q : E₁ × E₂ => g q.1 q.2) (hGs : ContDiff ℝ (p + 1) G)
    (L LG : NNReal) (hL : LipschitzWith L fun y => f y (G y)) (hLG : LipschitzWith LG G)
    (a : Fin s → Fin s → ℝ) (b c : Fin s → ℝ) (hs : 0 < s) (hp : p ≤ 4) (hord : HasOrder a b p)
    (hc : ∀ i, c i = rowSum a i) (hsa : IsStifflyAccurate a b)
    (hdiag : ∀ i : Fin s, a i i = 0 → (i : ℕ) = 0) (y : ℝ → E₁) (z : ℝ → E₂) (t0 t1 : ℝ)
    (ht : t0 ≤ t1) (hy : ∀ t, HasDerivAt y (f (y t) (z t)) t) (hz : ∀ t, g (y t) (z t) = 0) :
    ∃ C h0 : ℝ, 0 < h0 ∧ ∀ steps : ℕ, 0 < steps → (t1 - t0) / steps ≤ h0 →
      ∀ x : ℕ → E₁ × E₂, x 0 = (y t0, z t0) →
        (∀ n < steps, ∃ zs : Fin s → E₁ × E₂,
          IsDIRKStages (semiExplicitMass E₁ E₂) a c (semiExplicitRHS f g)
            (t0 + n * ((t1 - t0) / steps)) ((t1 - t0) / steps) (x n) zs ∧
          (∀ i, a i i = 0 → zs i = 0) ∧ x (n + 1) = x n + zs ⟨s - 1, Nat.sub_lt hs one_pos⟩) →
        ‖(x steps).1 - y t1‖ ≤ C * ((t1 - t0) / steps) ^ p ∧
          ‖(x steps).2 - z t1‖ ≤ C * ((t1 - t0) / steps) ^ p := by
  sorry

end SciLeanReborn.Theory.ODE
