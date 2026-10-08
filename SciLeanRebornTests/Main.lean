import SciLeanRebornTests

/-! Run-time tests: `lake exe scileantests`. Each test module provides `run : IO Unit`, which
throws on failure; `main` calls them all. -/

open NumLean SciLeanReborn

def main : IO UInt32 := do
  let x : Float^[3] := ⊞[1.0, 2, 3]
  let s := Inner.inner Float x x
  unless s == 14.0 do
    IO.eprintln s!"smoke: expected 14, got {s}"
    return 1
  SciLeanRebornTests.LinearAlgebra.run
  SciLeanRebornTests.LinearAlgebra.runBase
  SciLeanRebornTests.Roots.run
  SciLeanRebornTests.Quad.run
  SciLeanRebornTests.Interp.run
  SciLeanRebornTests.Optim.run
  SciLeanRebornTests.ODE.run
  IO.println "scileantests: all tests passed"
  return 0
