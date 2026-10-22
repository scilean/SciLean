import SciLeanRebornTests

/-! Run-time tests: `lake exe scileantests`. Each test module provides `run : IO Unit`, which
throws on failure; `main` calls them all. With the arguments of `ODE.heatMemoryProbe` it runs
memory measurements instead: `ODE.testHeatMemory` starts this executable as child processes for
them. -/

open NumLean SciLeanReborn

def main (args : List String) : IO UInt32 := do
  -- `ODE.testHeatMemory` measures memory in child processes of this executable, started with
  -- `ODE.heatMemoryFlag`.
  if let some code ← SciLeanRebornTests.ODE.heatMemoryProbe args then
    return code
  let x : Float^[3] := ⊞[1.0, 2, 3]
  let s := Inner.inner Float x x
  unless s == 14.0 do
    IO.eprintln s!"smoke: expected 14, got {s}"
    return 1
  SciLeanRebornTests.LinearAlgebra.run
  SciLeanRebornTests.LinearAlgebra.runBase
  SciLeanRebornTests.LinearAlgebraGeneral.run
  SciLeanRebornTests.ValuesGeneral.run
  SciLeanRebornTests.Roots.run
  SciLeanRebornTests.Quad.run
  SciLeanRebornTests.Interp.run
  SciLeanRebornTests.Optim.run
  SciLeanRebornTests.ODE.run
  SciLeanRebornTests.OptimizationGeneral.run
  SciLeanRebornTests.ODEGeneral.run
  SciLeanRebornTests.ExamplesGeneral.run
  SciLeanRebornTests.FinDiff.run
  IO.println "scileantests: all tests passed"
  return 0
