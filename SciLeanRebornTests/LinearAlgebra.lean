import SciLeanReborn
import SciLeanRebornTests.Check

/-!
# LinearAlgebra tests

`LU.factor`, `LU.solve` (and `solveLower`, `solveUpper` through it) of
`SciLeanReborn.Impl.LinearAlgebra` at `Float`.

Reference: `numpy.linalg.solve` (NumPy 2.3.3, `reference/plan_values.py`).

* `[[0,2,1],[1,1,1],[2,1,3]] x = [1,2,3]` needs pivoting (zero leading entry); NumPy gives
  `[1.6666666666666667, 0.6666666666666666, -0.3333333333333333]`.
* `[[0,1],[1,0]] x = [3,5]` gives `[5, 3]`.

Every residual is the maximum absolute entry of `A x - b`; the tolerance of each test is stated
at the test. Conventions checked: `(P A)[i, j] = A[perm[i], j]` and `P A = L U` with `L` unit lower
triangular and `U` upper triangular, both packed in `lu`.
-/

open NumLean SciLeanReborn SciLeanReborn.Impl.LinearAlgebra SciLeanRebornTests

/-- The maximum absolute entry of `A x - b`. -/
def SciLeanRebornTests.LinearAlgebra.residual {n : ℕ} (A : Float^[n, n]) (x b : Float^[n]) :
    Float :=
  (List.finRange n).foldl (fun m i =>
    let r := (List.finRange n).foldl (fun s j => s + A[(i, j)] * x[j]) 0 - b[i]
    max m r.abs) 0

/-- The maximum absolute entry of `L U - P A`, where `L`, `U` are unpacked from `f.lu` and
`(P A)[i, j] = A[f.perm[i], j]`. -/
def SciLeanRebornTests.LinearAlgebra.reconstructionError {n : ℕ} (A : Float^[n, n])
    (f : LU Float (Fin n)) : Float :=
  (List.finRange n).foldl (fun m i =>
    (List.finRange n).foldl (fun m j =>
      let s := (List.finRange n).foldl (fun s k =>
        let l : Float := if k < i then f.lu[(i, k)] else if k = i then 1 else 0
        let u : Float := if k ≤ j then f.lu[(k, j)] else 0
        s + l * u) 0
      max m (s - A[(f.perm[i], j)]).abs) m) 0

/-- LU tests at `Float`; throws on failure. -/
def SciLeanRebornTests.LinearAlgebra.run : IO Unit := do
  -- 3×3 system that needs pivoting
  let A : Float^[3, 3] := ⊞[[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]]
  let b : Float^[3] := ⊞[1.0, 2.0, 3.0]
  match LU.factor A with
  | none => throw <| IO.userError "test failed: LU 3×3 factor reported singular"
  | some f =>
    let x := LU.solve f b
    expectNear "LU 3×3 x[0] (numpy)" x[(0 : Fin 3)] 1.6666666666666667 1e-14
    expectNear "LU 3×3 x[1] (numpy)" x[(1 : Fin 3)] 0.6666666666666666 1e-14
    expectNear "LU 3×3 x[2] (numpy)" x[(2 : Fin 3)] (-0.3333333333333333) 1e-14
    expect "LU 3×3 residual" (residual A x b ≤ 1e-14) s!"{residual A x b}"
    expect "LU 3×3 P A = L U" (reconstructionError A f ≤ 1e-14) s!"{reconstructionError A f}"
    -- the first pivot is the largest entry of the first column: row 2
    expect "LU 3×3 perm[0]" (f.perm[(0 : Fin 3)] == 2)
  -- 2×2 permutation matrix
  let P : Float^[2, 2] := ⊞[[0.0, 1.0], [1.0, 0.0]]
  match LU.factor P with
  | none => throw <| IO.userError "test failed: LU permutation factor reported singular"
  | some f =>
    let c : Float^[2] := ⊞[3.0, 5.0]
    let y := LU.solve f c
    expectNear "LU permutation y[0] (numpy)" y[(0 : Fin 2)] 5 1e-14
    expectNear "LU permutation y[1] (numpy)" y[(1 : Fin 2)] 3 1e-14
    expect "LU permutation perm" (f.perm[(0 : Fin 2)] == 1 && f.perm[(1 : Fin 2)] == 0)
    expect "LU permutation P A = L U" (reconstructionError P f ≤ 1e-14)
  -- 1×1 system
  let one : Float^[1, 1] := ⊞[[4.0]]
  match LU.factor one with
  | none => throw <| IO.userError "test failed: LU 1×1 factor reported singular"
  | some f =>
    let z := LU.solve f ⊞[8.0]
    expectNear "LU 1×1" z[(0 : Fin 1)] 2 1e-15
  -- singular matrices
  let S : Float^[2, 2] := ⊞[[1.0, 2.0], [2.0, 4.0]]
  expect "LU singular 2×2" (LU.factor S).isNone
  let Z : Float^[2, 2] := ⊞[[0.0, 0.0], [0.0, 0.0]]
  expect "LU zero matrix" (LU.factor Z).isNone
  -- a diagonally dominant 50×50 system, residual only
  let n := 50
  let D : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0
    else (((ij.1.val * 7 + ij.2.val * 13) % 11 : ℕ).toFloat - 5.0) / 10.0
  let d : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  match LU.factor D with
  | none => throw <| IO.userError "test failed: LU 50×50 factor reported singular"
  | some f =>
    let w := LU.solve f d
    expect "LU 50×50 residual" (residual D w d ≤ 1e-12) s!"{residual D w d}"
    expect "LU 50×50 P A = L U" (reconstructionError D f ≤ 1e-12) s!"{reconstructionError D f}"
  let _ := n
