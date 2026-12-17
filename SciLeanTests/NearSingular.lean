/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLean
import SciLeanTests.Check

/-!
# Near-singular inputs at `Float`

The zero tests of the library compare with `machinePrec · scale` (`LinearAlgebra/Internal/Impl/Scalar.lean`,
`isTiny`). Each case below is a rounding-level pivot, derivative or residual: it is not exactly zero,
so an exact test lets it through.
-/

open NumLean SciLean SciLeanTests SciLean.LinearAlgebra

namespace SciLeanTests.NearSingular

/-- The next `Float` above `1 / 3` minus `1 / 3`, and `2⁻⁵⁶`, the spacing of `Float` near `1 / 9`. -/
def ulpThird : Float := 5.551115123125783e-17
def ulpNinth : Float := 1.3877787807814457e-17

def testDirect : IO Unit := do
  -- the third pivot of this singular matrix is `1.1e-16`, not `0`
  let a : Float^[3, 3] := ⊞[[1, 2, 3], [4, 5, 6], [7, 8, 9]]
  expect "LU tiny pivot" (LU.factor a).isNone
  -- the second pivot of `v vᵀ` with `v = (1, 1/3)` plus one ulp is `1.4e-17`, not `0`
  let l : Float := 1.0 / 3.0
  let c : Float^[2, 2] := ⊞[[1, l], [l, l ^ 2 + ulpNinth]]
  expect "Cholesky tiny pivot" (Cholesky.factor c).isNone
  -- the second pivot is `d₁ - l c'₀ = 5.6e-17`
  let lo : Float^[2] := ⊞[0, 1]
  let di : Float^[2] := ⊞[3, l + ulpThird]
  let up : Float^[2] := ⊞[1, 0]
  let b : Float^[2] := ⊞[1, 1]
  expect "tridiagonal tiny pivot" (solveTridiagonal lo di up b).isNone
  -- `m = 1`: `s = d₀ + l₀ + u₀ = 1.1e-16` against `|d₀| + |l₀| + |u₀| = 2`
  let lo1 : Float^[1] := ⊞[-1]
  let di1 : Float^[1] := ⊞[1]
  let up1 : Float^[1] := ⊞[1.1102230246251565e-16]
  let b1 : Float^[1] := ⊞[1]
  expect "cyclic tiny sum" (solveCyclicTridiagonal lo1 di1 up1 b1).isNone

def testLeastSquares : IO Unit := do
  -- the second column is `3 ×` the first, and `r₁₁` is at the rounding level
  let a : Float^[3, 2] := ⊞[[0.1, 0.1 * 3], [0.2, 0.2 * 3], [0.3, 0.3 * 3]]
  let b : Float^[3] := ⊞[1, 2, 3]
  expect "lstsq rank test" (lstsq a b).isNone
  -- `|a₁₀| = 1e-30` against `‖A‖ = 1`: no reflector, so `τ₀ = 0`
  let q : Float^[3, 2] := ⊞[[1, 2], [1e-30, 1], [0, 1]]
  expect "QR tiny column" ((QR.factor q).tau[(0 : Fin 2)] == 0)

def testEigen : IO Unit := do
  -- `A[2, 0] = 1e-30` against `‖A‖ = 7`: no reflector, so `Q = 1`
  let h : Float^[3, 3] := ⊞[[1, 2, 3], [1, 4, 5], [1e-30, 6, 7]]
  expect "Hessenberg tiny column" ((hessenberg h).q[(1 : Fin 3), (1 : Fin 3)] == 1)
  -- the default `cfg.tol = 0` ends in `converged` on generic matrices
  let a : Float^[4, 4] :=
    ⊞[[4, 1, 2, 0.5], [1, 3, 0.25, 1], [0.5, 2, 1, 3], [1.5, 0.75, 2, 5]]
  expect "schur default tol" ((schur a).status == .converged)
  let w : Float^[2, 3] := ⊞[[1, 2, 3], [4, 5, 6]]
  expect "svd default tol, wide" ((svd w).status == .converged)
  -- `rcond = 0` drops the rounding-level singular value of a rank-2 matrix
  let d : Float^[4, 3] := ⊞[[1, 2, 3], [4, 5, 6], [7, 8, 9], [10, 11, 12]]
  let g : Float^[4] := ⊞[1, 1, 1, 2]
  let x := (lstsqMinNorm d g 0).x
  let big := (List.finRange 3).any fun i => 1e3 < x[i].abs
  expect "lstsqMinNorm rcond = 0 keeps x bounded" (!big)

def testKrylov : IO Unit := do
  -- `A` has the invariant plane of `b`: the second step is a breakdown at the rounding level
  let A (v : Float^[3]) : Float^[3] :=
    ⊞[0.3 * v[(0 : Fin 3)], 0.7 * v[(1 : Fin 3)], 0.1 * v[(2 : Fin 3)]]
  let b : Float^[3] := ⊞[1, 1, 0]
  let a := arnoldi (K := Float) A b 3
  expect "arnoldi breakdown" (a.steps == 1) s!"{a.steps}"
  let l := lanczos (R := Float) A b 3
  expect "lanczos breakdown" (l.steps == 1) s!"{l.steps}"
  let g := gmres (K := Float) A b 0 { rtol := 0, atol := 0, maxIter := 3 }
  expect "gmres lucky breakdown" (g.iterations == 2 && g.status == .converged)
    s!"{g.iterations} {repr g.status}"

def testCG : IO Unit := do
  -- `A = diag(1, -1)` and `b = (1 + eps, 1)`: `δ₀ = 4.4e-16` against `‖p‖ ‖q‖ = 2`, so `α` would be
  -- `4.5e15`
  let flip (v : Float^[2]) : Float^[2] := ⊞[v[(0 : Fin 2)], -v[(1 : Fin 2)]]
  let b : Float^[2] := ⊞[1 + 2.220446049250313e-16, 1]
  let cfg : KrylovConfig Float := { rtol := 0, atol := 0, maxIter := 5 }
  let d := cg (K := Float) flip b 0 cfg
  expect "cg tiny δ" (d.status == .breakdown && d.iterations == 1)
    s!"{repr d.status} {d.iterations}"
  -- the same with `M = diag(1, -1)` and `A = 1`: `ρ₀ = 4.4e-16` against `‖r‖ ‖z‖ = 2`
  let p := cg (K := Float) (fun v => v) b 0 cfg flip
  expect "cg tiny ρ₀" (p.status == .breakdown && p.iterations == 0)
    s!"{repr p.status} {p.iterations}"

def testRoots : IO Unit := do
  -- `f' (π) = -sin π = -1.2e-16` with `f (π) = -3`: the step would be `2.4e16`
  let x0 : Float := 3.141592653589793
  let n := Roots.newton (fun x => (Float.cos x - 2, -Float.sin x)) x0
  expect "newton flat derivative" (n.status == .singular) s!"{repr n.status}"
  -- `f` differs by one ulp between the two points
  let s := Roots.secant (fun x => 1 + 1.1102230246251565e-16 * x) 0 2
  expect "secant flat secant" (s.status == .singular) s!"{repr s.status}"

def run : IO Unit := do
  testDirect
  testLeastSquares
  testEigen
  testKrylov
  testCG
  testRoots

end SciLeanTests.NearSingular
