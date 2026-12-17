/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Schrodinger
public import SciLeanExamples.Schrodinger.Internal.Spec.GroundState

/-!
# Schrödinger example: the facts about `groundState` itself

The statements of `SciLeanExamples/Schrodinger/Internal/Spec/GroundState.lean` about the
result of `groundState` and about `GroundState.expect`, from the facts about the underlying Impl
objects.
-/

@[expose] public section

namespace SciLean.Spec.Examples.Schrodinger

open NumLean SciLean

variable (V : ℝ → ℝ) (L : ℝ) (n : ℕ) (iterations : ℕ)

/-- The entries of the computed state are positive. -/
theorem groundState_state_pos (hL : 0 < L) (hn : 3 ≤ n) (i : Fin n) :
    0 < (Examples.Schrodinger.groundState V L n iterations).state[i] :=
  iterate_pos V L n iterations hL hn i

/-- The computed state is normalized: `h * ∑ i, u[i] ^ 2 = 1` with `h = L / n`. -/
theorem groundState_normalized (hL : 0 < L) (hn : 3 ≤ n) :
    L / (n : ℝ) * ∑ i : Fin n, (Examples.Schrodinger.groundState V L n iterations).state[i] ^ 2
      = 1 :=
  iterate_normalized V L n iterations hL hn

/-- The reported energy is `h * ∑ i, u[i] * (H u)[i]` for the returned state `u`, where
`H = -laplacian1D .periodic h / 2 + diag (V xᵢ)`. -/
theorem groundState_energy_eq :
    (Examples.Schrodinger.groundState V L n iterations).energy =
      L / (n : ℝ) * ∑ i : Fin n,
        (Examples.Schrodinger.groundState V L n iterations).state[i] *
          (-(FinDiff.laplacian1D .periodic (L / (n : ℝ))
              (Examples.Schrodinger.groundState V L n iterations).state)[i] / 2 +
            V ((i.1 : ℝ) * L / (n : ℝ)) *
              (Examples.Schrodinger.groundState V L n iterations).state[i]) :=
  energy_eq V L n _

/-- The expectation value is `h * ∑ i, f xᵢ * u[i] ^ 2`. -/
theorem GroundState.expect_eq (s : Examples.Schrodinger.GroundState ℝ n) (f : ℝ → ℝ) :
    s.expect f L = L / (n : ℝ) * ∑ i : Fin n, f ((i.1 : ℝ) * L / (n : ℝ)) * s.state[i] ^ 2 :=
  SciLean.Spec.Examples.Schrodinger.expect_eq L n s.state f

end SciLean.Spec.Examples.Schrodinger
