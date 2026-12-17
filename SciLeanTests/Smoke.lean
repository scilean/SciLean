/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLean
import SciLeanExamples

/-! Compile-time smoke test: the examples elaborate and the result types are what the docs say. -/

open NumLean SciLean

noncomputable section

example : Roots.Result Float := Examples.sqrt2
example : Quad.Result Float (Float^[2]) := Examples.moments
example : Optim.Result Float (Float^[2]) := Examples.rosenbrockMin
example : Optim.Result Float (Float^[2]) := Examples.rosenbrockFD
example : Roots.Result (Float^[2]) := Examples.circleLineFD
example : FinDiff.Derivatives.Result Float := Examples.sinDerivative
example : Float^[2, 2] := Examples.jacobianExample
example : Option (Float^[99]) := Examples.poisson
example : LinearAlgebra.Result Float (Float^[16, 16]) := Examples.poisson2D 16
example : ODE.Result Float (Float^[2]) := Examples.lotkaVolterra
example : Float^[2] := Examples.lotkaVolterraAt
example : ODE.Result Float (Float^[2]) := Examples.lotkaVolterraEvent
example : ODE.FinalResult Float (Float^[2]) := Examples.lotkaVolterraFinal
example : ODE.FinalResult Float (Float^[2]) := Examples.lotkaVolterraRK4Final
example : ODE.FinalResult Float (Float^[2]) := Examples.lotkaVolterraEventFinal
example : Float^[2] := Examples.lotkaVolterraStep
example : Float^[2] := Examples.lotkaVolterraStepError
example : Float := Examples.lotkaVolterraErrorNorm
example : Float^[5] := Examples.heatRhs 5 0 (Examples.heatInit 5) (Examples.heatInit 5)
example : Float^[5] := Examples.heatInit 5
example : ODE.FinalResult Float (Float^[5]) := Examples.heat 5 1e-3
example : ODE.FinalResult Float (Float^[5]) := Examples.heatFixed 5 1e-3 100
example : ODE.FinalResult Float (Float^[7]) := Examples.heatUntil 3 1
example : Option (Float^[3]) := Examples.luSolve
example : Option (Float^[4]) := Examples.tridiagonal
example : Option (LinearAlgebra.Cholesky Float (Fin 3)) := Examples.cholesky
example : LinearAlgebra.QR Float (Fin 4) (Fin 3) := Examples.qr
example : Option (Float^[2]) := Examples.lineFit
example : LinearAlgebra.Result Float (Float^[2]) := Examples.lineFitMinNorm
example : LinearAlgebra.Schur Float (Fin 3) := Examples.schur
example : Float^[3] × Float^[3] := Examples.schurEigenvalues
example : LinearAlgebra.SVD Float (Fin 3) (Fin 2) := Examples.svd
example : Float^[5] := Examples.ritzValues
example : LinearAlgebra.Result Float (Float^[20]) := Examples.cgLaplacian
example : LinearAlgebra.Result Float (Float^[10]) := Examples.gmresConvection
example : Float^[31] × Float^[32] := Examples.acousticOp 31 0.01 1 (Examples.acousticInit 31)
example : Float^[31] × Float^[32] := Examples.acousticPulse 31
example : ODE.Result Float (Float^[31] × Float^[32]) := Examples.acoustic 31 0.01 1 2
example : LinearAlgebra.Result Float (Float^[31] × Float^[32]) := Examples.acousticStep 31 0.01 1 0.005
example : Complex64^[16] := Examples.schrodingerInit
example : Complex64^[16] := Examples.schrodingerRhs 0 Examples.schrodingerInit
example : ODE.Result Float (Complex64^[16]) := Examples.schrodinger 10
example : LinearAlgebra.Result Float (Complex64^[16]) := Examples.schrodingerCN 1

end

example : Examples.Schrodinger.GroundState Float 8 := Examples.Schrodinger.groundState (fun x => x) 1 8
example : Float := (Examples.Schrodinger.groundState (fun x => x) 1 8).expect (fun x => x) 1
