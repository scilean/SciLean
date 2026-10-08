import SciLeanReborn
import SciLeanReborn.Examples

/-! Compile-time smoke test: the examples elaborate and the result types are what the docs say. -/

open NumLean SciLeanReborn

noncomputable section

example : Roots.Result Float := Examples.sqrt2
example : Quad.Result Float (Float^[2]) := Examples.moments
example : Optim.Result Float (Float^[2]) := Examples.rosenbrockMin
example : ODE.Result Float (Float^[2]) := Examples.lotkaVolterra

end
