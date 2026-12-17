/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic

/-!
# Spec: a rounding law for `Nat.cast`

`LawfulRoundingNatCast`, the missing rounding law of `Nat.cast` (`GAP(N28)`), with instances at
`Float`, `Float32` and every exact model.
-/

@[expose] public section

namespace SciLean

open NumLean

-- GAP(N28)
/-- The rounding law of `Nat.cast : ℕ → R` (through `ROps R`): a finite cast is within the standard
model of `n`.

NumLean's `LawfulRoundingROps` has no such law, and `Rule.composite` and `Rule.apply` need it: the
grid points `(k : R)` and `(m : R)` of `composite` and the literal `2` of `apply` (which is
`Nat.cast 2`, by `instOfNatAtLeastTwo`) are casts.

Finiteness of `(n : R)` is not part of the law (at `Float` it would need NumLean's IEEE model), so
the rounding statements that use this class take it as a hypothesis.

The class goes away when NumLean has the law (NumLean gap N28). -/
class LawfulRoundingNatCast (R : Type) [ROps R] [ToReal R] : Prop where
  natCast_error_le {n : ℕ} : ROps.IsFinite (n : R) →
    |toReal (n : R) - n| ≤ unitRoundoff R * n + underflowBound R

instance : LawfulRoundingNatCast Float where
  natCast_error_le {n} h := by
    have e : (n : Float) = OfScientific.ofScientific n false 0 := rfl
    rw [e] at h ⊢
    have := NumLean.Float64.Lemmas.ofScientific_error_le (m := n) (s := false) (e := 0) h
    simp only [scientificValue] at this
    simpa using this

instance : LawfulRoundingNatCast Float32 where
  natCast_error_le {n} h := by
    have e : (n : Float32) = OfScientific.ofScientific n false 0 := rfl
    rw [e] at h ⊢
    have := NumLean.Float32.Lemmas.ofScientific_error_le (m := n) (s := false) (e := 0) h
    simp only [scientificValue] at this
    simpa using this

theorem toReal_natCast_of_lawful {R : Type} [ROps R] [ToReal R] [LawfulROps R] (n : ℕ) :
    toReal (n : R) = n := by
  induction n with
  | zero => rw [LawfulSemiringOps.natCast_zero (K := R), LawfulRCOps.toReal_zero (K := R)]; simp
  | succ n ih =>
    rw [LawfulSemiringOps.natCast_succ (K := R), LawfulRCOps.toReal_add (K := R),
      LawfulRoundingROps.toReal_one, ih]; simp

/-- The exact models: no rounding. -/
instance (priority := low) {R : Type} [ROps R] [ToReal R] [LawfulROps R] :
    LawfulRoundingNatCast R where
  natCast_error_le {n} _ := by
    rw [toReal_natCast_of_lawful, LawfulROps.unitRoundoff_eq_zero]
    simpa using LawfulRoundingROps.underflowBound_nonneg (R := R)

end SciLean
