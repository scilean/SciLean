/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLeanExamples.Usage
public import SciLeanExamples.UsageGeneral
public import SciLeanExamples.Schrodinger
public import SciLeanExamples.SchrodingerSpec
public import SciLeanExamples.Schrodinger.Internal.Spec.Result
public import SciLeanExamples.Schrodinger.Internal.Theory.Problem
public import SciLeanExamples.Schrodinger.Internal.Theory.RealParts
public import SciLeanExamples.Schrodinger.Internal.Theory.PeriodicCalculus
public import SciLeanExamples.Schrodinger.Internal.Theory.EulerLagrange
public import SciLeanExamples.Schrodinger.Internal.Theory.GroundStateEquation
public import SciLeanExamples.Schrodinger.Internal.Theory.PositiveGroundState
public import SciLeanExamples.Schrodinger.Internal.Theory.HellmannFeynman
public import SciLeanExamples.Schrodinger.Internal.Theory.Bounds
public import SciLeanExamples.Schrodinger.Internal.Spec.Discretization
public import SciLeanExamples.Schrodinger.Internal.Spec.EnergyError
public import SciLeanExamples.Schrodinger.Internal.Theory.GridSums
public import SciLeanExamples.Schrodinger.Internal.Theory.InverseIteration
public import SciLeanExamples.Schrodinger.Internal.Theory.DiscreteHamiltonian
public import SciLeanExamples.Schrodinger.Internal.Theory.DiscreteGroundState
public import SciLeanExamples.Schrodinger.Internal.Theory.SpectralGap
public import SciLeanExamples.Schrodinger.Internal.Spec.InverseIteration
public import SciLeanExamples.Schrodinger.Internal.Spec.DiscreteGroundState
public import SciLeanExamples.Schrodinger.Internal.Spec.IterationBound
public import SciLeanExamples.Schrodinger.Internal.Spec.EnergyBound
public import SciLeanExamples.Schrodinger.Internal.Spec.Convergence
public import SciLeanExamples.Schrodinger.Internal.Spec.StateConvergence
public import SciLeanExamples.Schrodinger.Internal.Spec.Derivative

/-!
# SciLean examples

Worked examples that call the library. Start with `SciLeanExamples.Usage`.

* `SciLeanExamples.Usage`: what calling every area looks like at `Float`.
* `SciLeanExamples.UsageGeneral`: the same on product and complex states.
* `SciLeanExamples.Schrodinger`: the ground-state energy of an electron in a 1D crystal and its
  derivative in a parameter of the potential, as a program.
* `SciLeanExamples.SchrodingerSpec`: the theorems that the program converges to the ground-state
  energy and to its derivative.

The library `SciLean` does not import the examples; build them with `lake build SciLeanExamples`.
-/
