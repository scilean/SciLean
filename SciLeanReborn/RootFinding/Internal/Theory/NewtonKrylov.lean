module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Inexact Newton methods: the condition and the local convergence theorem

The mathematics under `Roots.newtonKrylov`: an *inexact Newton step* from `x` to `x'` solves the
Newton equation `F'(x) (x' - x) = -F x` up to the relative residual `η`,
`‖F x + F'(x) (x' - x)‖ ≤ η ‖F x‖`; an inexact Newton sequence uses one forcing term `ηₖ` per
step. Dembo, Eisenstat and Steihaug (*Inexact Newton methods*, SIAM J. Numer. Anal. 19 (1982),
Thm 2.3) prove that such sequences converge linearly to a regular root if the forcing terms stay
below a bound `< 1` and the start is close enough. Mathlib only: no NumLean, no `Impl`.

* `IsInexactNewtonStep`, `IsInexactNewtonSeq`: the condition, for one step and for a sequence.
* `inexactNewton_local_convergence`: the local convergence theorem (`Proof: hard`, `sorry`).
-/

@[expose] public section

namespace SciLeanReborn.Theory.Roots

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x'` is an inexact Newton step from `x` for `F` (derivative `F'`) with forcing term `η`:
`‖F x + F'(x) (x' - x)‖ ≤ η ‖F x‖`. With `η = 0` it is the exact Newton step. -/
def IsInexactNewtonStep (F : E → E) (F' : E → E →L[ℝ] E) (η : ℝ) (x x' : E) : Prop :=
  ‖F x + F' x (x' - x)‖ ≤ η * ‖F x‖

/-- `xs` is an inexact Newton sequence with forcing terms `η`: step `k` from `xs k` to
`xs (k + 1)` is an inexact Newton step with forcing term `η k`. -/
def IsInexactNewtonSeq (F : E → E) (F' : E → E →L[ℝ] E) (η : ℕ → ℝ) (xs : ℕ → E) : Prop :=
  ∀ k, IsInexactNewtonStep F F' (η k) (xs k) (xs (k + 1))

/-- Local convergence of inexact Newton methods (Dembo–Eisenstat–Steihaug 1982, Thm 2.3): let `F`
be differentiable with derivative `F'` continuous at a root `x⋆` where `F' x⋆` is invertible (the
equivalence `A`), and let `0 ≤ ηmax < t < 1`. Then there is `ε > 0` such that every inexact Newton
sequence with forcing terms `ηₖ ∈ [0, ηmax]` and `‖x₀ - x⋆‖ < ε` converges to `x⋆`, linearly with
rate `t` in the norm `‖F'(x⋆) ·‖`: `‖F'(x⋆) (xₖ₊₁ - x⋆)‖ ≤ t ‖F'(x⋆) (xₖ - x⋆)‖`.
Proof: hard (write `F'(x⋆) (x' - x⋆) = (F'(x⋆) F'(x)⁻¹) (r - (F x - F x⋆ - F'(x) (x - x⋆)))` with
`r = F x + F'(x) (x' - x)` the residual of the step, `‖r‖ ≤ η ‖F x‖`, and use the continuity of
`F'` at `x⋆` and the differentiability of `F` there to make `‖F'(x⋆) F'(x)⁻¹ - 1‖`, the Taylor
remainder and `‖F x‖ ≤ ‖F'(x⋆) (x - x⋆)‖ (1 + small)` as small as needed in a ball; induction
along the sequence). -/
theorem inexactNewton_local_convergence (F : E → E) (F' : E → E →L[ℝ] E) (xs : E)
    (A : E ≃L[ℝ] E) (hF : ∀ x, HasFDerivAt F (F' x) x) (hF' : ContinuousAt F' xs)
    (hA : (A : E →L[ℝ] E) = F' xs) (h0 : F xs = 0) (ηmax t : ℝ) (hη : 0 ≤ ηmax)
    (hηt : ηmax < t) (ht : t < 1) :
    ∃ ε > 0, ∀ (η : ℕ → ℝ) (x : ℕ → E), (∀ k, 0 ≤ η k ∧ η k ≤ ηmax) →
      IsInexactNewtonSeq F F' η x → ‖x 0 - xs‖ < ε →
      (∀ k, ‖F' xs (x (k + 1) - xs)‖ ≤ t * ‖F' xs (x k - xs)‖) ∧
        Tendsto x atTop (𝓝 xs) := by
  sorry

end SciLeanReborn.Theory.Roots
