/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLeanTests

/-! Run-time tests: `lake exe scileantests`. Each test module provides `run : IO Unit`, which
throws on failure; `main` calls them all. With the arguments of `ODE.heatMemoryProbe` it runs
memory measurements instead: `ODE.testHeatMemory` starts this executable as child processes for
them. -/

open NumLean SciLean

def main (args : List String) : IO UInt32 := do
  -- `ODE.testHeatMemory` measures memory in child processes of this executable, started with
  -- `ODE.heatMemoryFlag`.
  if let some code ← SciLeanTests.ODE.heatMemoryProbe args then
    return code
  let x : Float^[3] := ⊞[1.0, 2, 3]
  let s := Inner.inner Float x x
  unless s == 14.0 do
    IO.eprintln s!"smoke: expected 14, got {s}"
    return 1
  SciLeanTests.LinearAlgebra.run
  SciLeanTests.LinearAlgebra.runBase
  SciLeanTests.LinearAlgebraGeneral.run
  SciLeanTests.ValuesGeneral.run
  SciLeanTests.Roots.run
  SciLeanTests.Quad.run
  SciLeanTests.QuadRounding.run
  SciLeanTests.Interp.run
  SciLeanTests.Optim.run
  SciLeanTests.ODE.run
  SciLeanTests.OptimizationGeneral.run
  SciLeanTests.ODEGeneral.run
  SciLeanTests.ExamplesGeneral.run
  SciLeanTests.Schrodinger.run
  SciLeanTests.FinDiff.run
  SciLeanTests.NearSingular.run
  SciLeanTests.NonFinite.run
  IO.println "scileantests: all tests passed"
  return 0
