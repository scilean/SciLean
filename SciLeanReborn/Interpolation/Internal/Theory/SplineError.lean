module

public import SciLeanReborn.Interpolation.Internal.Theory.Spline
public import SciLeanReborn.Interpolation.Internal.Theory.Mesh
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Interpolation: the clamped cubic spline error

`cubicSpline_clamped_error_le` is the classical bound of Hall and Meyer (1976) for the complete
(clamped) cubic spline: for `f` that is `C⁴` on the span with `‖f⁗‖ ≤ M` and the exact end slopes,
the moment-form spline through the data `f ∘ x` whose moments solve the clamped moment equations
has `‖f t − s(t)‖ ≤ (5/384) h⁴ M`, `h` the largest node spacing. It is stated for the moments `Ms`
of a `ClampedMomentEq` (so that the base theorem is the composition of the moment system of the
implementation with this statement); its proof is the one hard theorem of the phase. Mathlib only:
no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Error of the clamped cubic spline: for strictly increasing nodes `x`, `f` that is `C⁴` on the
span `[x₀, xₙ₋₁]` with `‖f⁗‖ ≤ M` inside, moments `Ms` solving the clamped moment equations for the
data `f ∘ x` and the exact end slopes (one-sided, within the span), and `t` in the span,
`‖f t − splineEval x (f ∘ x) Ms t‖ ≤ 5/384 · meshSize x ^ 4 · M`.
Proof: hard (Hall–Meyer 1976: needs the sharp bound on the clamped spline's second-derivative
error; stated so that the base theorem is a composition). -/
theorem cubicSpline_clamped_error_le {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (hn : 2 ≤ n)
    {f : ℝ → E} (hf : ContDiffOn ℝ 4 f (span x (by omega))) {M : ℝ}
    (hM : ∀ t ∈ Set.Ioo (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩), ‖iteratedDeriv 4 f t‖ ≤ M)
    {Ms : Fin n → E}
    (hMs : ClampedMomentEq hn x (f ∘ x) (derivWithin f (span x (by omega)) (x ⟨0, by omega⟩))
      (derivWithin f (span x (by omega)) (x ⟨n - 1, by omega⟩)) Ms)
    {t : ℝ} (ht : t ∈ span x (by omega)) :
    ‖f t - splineEval x (f ∘ x) Ms t‖ ≤ 5 / 384 * meshSize x ^ 4 * M := by
  sorry

end SciLeanReborn.Theory.Interp
