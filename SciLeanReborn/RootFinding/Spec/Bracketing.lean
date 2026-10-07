module

public import SciLeanReborn.RootFinding.Basic
public import SciLeanReborn.RootFinding.Impl.Bracketing
public import SciLeanReborn.RootFinding.Theory.Newton
public import SciLeanReborn.RootFinding.Theory.Bracketing

/-!
# Spec: bracketing root finders

`Impl.Roots.bisection` and `Impl.Roots.brent` satisfy the bracketing theorems of
`SciLeanReborn.RootFinding`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Roots

open NumLean SciLeanReborn.Roots

/-- Bisection always returns the midpoint of a bracket that has been halved `iterations` times,
so a root is within `(b - a) / 2 ^ (iterations + 1)` of the result, whatever the status.
Proof: planned (bracket invariant `f aₖ * f bₖ ≤ 0`, exact width, then the intermediate value
theorem). -/
theorem bisection_error_le (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(Impl.Roots.bisection f a b cfg).x - x| ≤
        (b - a) / 2 ^ ((Impl.Roots.bisection f a b cfg).iterations + 1) := by
  sorry

/-- When bisection reports `converged`, the result is within the requested tolerance of a root.
Proof: routine. -/
theorem bisection_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (Impl.Roots.bisection f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(Impl.Roots.bisection f a b cfg).x - x| ≤
        cfg.xtol + cfg.rtol * |(Impl.Roots.bisection f a b cfg).x| := by
  sorry

/-- Brent maintains a sign-changing bracket inside `[a, b]`, so a converged result is within the
requested tolerance of a root.
Proof: planned (bracket invariant of every Brent step: interpolation, secant and bisection all
land inside the current bracket; then the intermediate value theorem). -/
theorem brent_converged (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) (hab : a ≤ b)
    (hs : f a * f b ≤ 0) (hc : ContinuousOn f (Set.Icc a b))
    (h : (Impl.Roots.brent f a b cfg).status = .converged) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      |(Impl.Roots.brent f a b cfg).x - x| ≤
        cfg.xtol + cfg.rtol * |(Impl.Roots.brent f a b cfg).x| := by
  sorry

/-- Bracketing methods report `noBracket` exactly when the endpoint values have the same strict
sign. Proof: routine. -/
theorem brent_noBracket_iff (f : ℝ → ℝ) (a b : ℝ) (cfg : Config ℝ) :
    (Impl.Roots.brent f a b cfg).status = .noBracket ↔ 0 < f a * f b := by
  sorry

end SciLeanReborn.Spec.Roots
