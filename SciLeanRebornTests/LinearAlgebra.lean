import SciLeanReborn
import SciLeanRebornTests.Check
import SciLeanReborn.LinearAlgebra.Spec.Tridiagonal

/-!
# LinearAlgebra tests

`LU.factor`, `LU.solve` (and `solveLower`, `solveUpper` through it), `Tridiagonal.solve` and
`Tridiagonal.solveCyclic` of `SciLeanReborn.Impl.LinearAlgebra` at `Float`.

The base entry points `LinearAlgebra.LU.factor`, `LU.solve`, `solveUpperTriangular`,
`solveTridiagonal` and `solveCyclicTridiagonal` (which delegate to the above) are tested on the
same systems by `runBase`. Still to be tested, when implemented, against SciPy:
`scipy.linalg.lu_factor` (LU, `det`), `cho_factor` (Cholesky), `qr` (Householder QR, `givens`),
`lstsq` (least squares by QR, and minimum-norm by SVD), `schur` (with `hessenberg`, eigenvalues),
`svd` (and truncation), `scipy.sparse.linalg.cg`, `gmres` and `eigsh` (Arnoldi, Lanczos, Ritz
values). No test may call an entry point whose body is still `sorry`: compiled `sorry` panics.

Reference: `numpy.linalg.solve` and `numpy.linalg.det` (NumPy 2.3.3) and `scipy.linalg.lu` and `scipy.linalg.solve_triangular` (SciPy 1.16.2),
`reference/plan_values.py`.

* `[[0,2,1],[1,1,1],[2,1,3]] x = [1,2,3]` needs pivoting (zero leading entry); NumPy gives
  `[1.6666666666666667, 0.6666666666666666, -0.3333333333333333]`.
* `[[0,1],[1,0]] x = [3,5]` gives `[5, 3]`.

* `scipy.linalg.lu` of the first matrix gives `A = P L U` with `L = [[1,0,0],[0,1,0],[.5,.25,1]]`
  and `U = [[2,1,3],[0,2,1],[0,0,-.75]]`; our row map is `perm = [2, 0, 1]` (`P_ours = Pᵀ`), so
  `LU.lower f` and `LU.upper f` are compared entry by entry with these `L` and `U`.

* `numpy.linalg.det` gives `-2.9999999999999996` (exact `-3`) for the first matrix, `-1` for
  `[[0,1],[1,0]]`, `4` for `[[4]]` and `8.092699806830437e88` for the 50×50 matrix (`slogdet`:
  sign `1`, `log |det| = 204.71845058036087`); `LU.det` is compared with relative tolerance
  `1e-12` (`1e-10` for the 50×50 matrix, whose `det` is a product of 50 pivots).

* `scipy.linalg.solve_triangular(L, b, lower=True)` (with and without `unit_diagonal=True`) on a 3×3
  and a 4×4 system gives the values quoted at the tests in `runBase`; the entries above the
  diagonal (and on it for the unit variant) of the matrices passed to `solveLowerTriangular` are
  garbage (`99`), which must not be read. A 50×50 lower triangular system is checked by its
  residual and by the sum of the solution.

Tridiagonal systems: `d_i = 4 + i % 3`, `l_i = -1 + 0.1 (i % 4)`, `u_i = -1.5 + 0.2 (i % 3)`,
`b_i = i + 1` (diagonally dominant). They are checked against `numpy.linalg.solve` of the dense
matrix (`reference/plan_values.py`) and by residuals `‖A x - b‖∞ ≤ 1e-13` (sizes 1, 2, 5, 50 with
scalar and `Float^[3]` values; cyclic sizes 1, 2, 3, 10, 50). A zero pivot gives `none`.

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

namespace SciLeanRebornTests.LinearAlgebra

/-- The maximum absolute entry of `L U - P A`, for the unpacked factors `L`, `U` and
`(P A)[i, j] = A[perm[i], j]`. -/
def unpackedError {n : ℕ} (A : Float^[n, n]) (f : LU Float (Fin n)) (L U : Float^[n, n]) :
    Float :=
  (List.finRange n).foldl (fun m i =>
    (List.finRange n).foldl (fun m j =>
      let s := (List.finRange n).foldl (fun s k => s + L[(i, k)] * U[(k, j)]) (0 : Float)
      max m (s - A[(f.perm[i], j)]).abs) m) 0

/-- Whether `L` has exactly `1` on the diagonal and `0` above it, and `U` has exactly `0` below the
diagonal. -/
def unpackedShape {n : ℕ} (L U : Float^[n, n]) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (if i = j then L[(i, j)] == 1 else if i < j then L[(i, j)] == 0 else true) &&
    (if j < i then U[(i, j)] == 0 else true)

/-- Checks `|got - want| ≤ rtol · |want|` (relative error); throws naming the test and the values. -/
def expectRel (name : String) (got want rtol : Float) : IO Unit :=
  expect name ((got - want).abs ≤ rtol * want.abs) s!"got {got}, want {want} (rel {rtol})"

/-- The bands `l`, `d`, `u` and right-hand side `b` of the test systems. -/
def triBands (n : ℕ) : Float^[n] × Float^[n] × Float^[n] × Float^[n] :=
  (Tensor.ofFn fun i : Fin n => -1.0 + 0.1 * (i.val % 4 : ℕ).toFloat,
   Tensor.ofFn fun i : Fin n => 4.0 + (i.val % 3 : ℕ).toFloat,
   Tensor.ofFn fun i : Fin n => -1.5 + 0.2 * (i.val % 3 : ℕ).toFloat,
   Tensor.ofFn fun i : Fin n => i.val.toFloat + 1.0)

/-- Row `i` of `A x`, for the (cyclic if `cyclic`) tridiagonal matrix with bands `l`, `d`, `u`,
for values in a type with `+` and scalar multiplication by `Float`. -/
def triRow {n : ℕ} {Y : Type} {Rs : ℕ → Type} {nY : ℕ} [RealModelOps Float Rs]
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [ValueSpace Y Float] (cyclic : Bool) (l d u :
        Float^[n]) (x : Y^[n]) (i : Fin n) : Y :=
  letI : Inhabited Y := ⟨0⟩
  let prev : Y :=
    if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)]
    else if cyclic then x[(⟨n - 1, by omega⟩ : Fin n)] else 0
  let next : Y :=
    if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)]
    else if cyclic then x[(⟨0, by omega⟩ : Fin n)] else 0
  d[i] • x[i] + l[i] • prev + u[i] • next

/-- The maximum absolute entry of `A x - b` (scalar values). -/
def triResidual {n : ℕ} (cyclic : Bool) (l d u : Float^[n]) (x b : Float^[n]) : Float :=
  (List.finRange n).foldl (fun m i => max m (triRow cyclic l d u x i - b[i]).abs) 0

/-- The maximum absolute entry of `A x - b` (values in `Float^[3]`). -/
def triResidual3 {n : ℕ} (cyclic : Bool) (l d u : Float^[n]) (x b : (Float^[3])^[n]) : Float :=
  (List.finRange n).foldl (fun m i =>
    (List.finRange 3).foldl (fun m j =>
      max m ((triRow cyclic l d u x i)[j] - (b[i])[j]).abs) m) 0

/-- Right-hand sides with values in `Float^[3]`. -/
def triVec (n : ℕ) : (Float^[3])^[n] :=
  Tensor.ofFn fun i : Fin n => Tensor.ofFn fun j : Fin 3 =>
    (i.val.toFloat + 1.0) * (j.val.toFloat + 1.0) - 0.5 * j.val.toFloat

/-- Residual checks of the (cyclic) tridiagonal solve of size `n`, scalar and `Float^[3]` values. -/
def checkTri (cyclic : Bool) (n : ℕ) : IO Unit := do
  let name := s!"{if cyclic then "cyclic" else "tridiagonal"} n={n}"
  let (l, d, u, b) := triBands n
  match (if cyclic then Tridiagonal.solveCyclic l d u b else Tridiagonal.solve l d u b) with
  | none => throw <| IO.userError s!"test failed: {name} reported failure"
  | some x =>
    let r := triResidual cyclic l d u x b
    expect s!"{name} residual" (r ≤ 1e-13) s!"{r}"
  let bv := triVec n
  match (if cyclic then Tridiagonal.solveCyclic l d u bv else Tridiagonal.solve l d u bv) with
  | none => throw <| IO.userError s!"test failed: {name} (Float^[3]) reported failure"
  | some x =>
    let r := triResidual3 cyclic l d u x bv
    expect s!"{name} Float^[3] residual" (r ≤ 1e-13) s!"{r}"

/-- Compares the solution `x` with the `numpy.linalg.solve` reference `ref`. -/
def checkRef {n : ℕ} (name : String) (x : Float^[n]) (ref : List Float) : IO Unit :=
  for h : i in 0...n do
    expectNear s!"{name} x[{i}] (numpy)" x[(⟨i, (Std.Rco.mem_iff.mp h).2⟩ : Fin n)] ref[i]! 1e-14

/-- Tridiagonal and cyclic tridiagonal tests; throws on failure. -/
def runTridiagonal : IO Unit := do
  -- references from `numpy.linalg.solve`
  let (l, d, u, b) := triBands 5
  match Tridiagonal.solve l d u b with
  | none => throw <| IO.userError "test failed: tridiagonal n=5 reported a zero pivot"
  | some x => checkRef "tridiagonal n=5" x [0.5231492866483206, 0.7283980977288549,
      0.9008893312775273, 1.6569250086200726, 1.3313850017240143]
  let (l, d, u, b) := triBands 2
  match Tridiagonal.solve l d u b with
  | none => throw <| IO.userError "test failed: tridiagonal n=2 reported a zero pivot"
  | some x => checkRef "tridiagonal n=2" x [0.4289544235924933, 0.47721179624664883]
  let (l, d, u, b) := triBands 3
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=3 failed"
  | some x => checkRef "cyclic m=3" x [0.6984654088050315, 0.7137610062893083, 0.7232201257861635]
  let (l, d, u, b) := triBands 2
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=2 failed"
  | some x => checkRef "cyclic m=2" x [0.6896551724137931, 0.7034482758620689]
  let (l, d, u, b) := triBands 10
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=10 failed"
  | some x => checkRef "cyclic m=10" x [1.510196323389203, 0.9226951190385896,
      0.9648453108789732, 1.864468881857243, 1.8549892065424605, 1.854213192965432,
      3.141626247185797, 2.722089622913896, 2.624084416568786, 3.6567426149989277]
  -- n = 1 is one division (`b_0 / d_0 = 1/4`); the cyclic m = 1 matrix is `d + l + u = 1.5`
  let (l, d, u, b) := triBands 1
  match Tridiagonal.solve l d u b with
  | none => throw <| IO.userError "test failed: tridiagonal n=1 reported a zero pivot"
  | some x => expectNear "tridiagonal n=1" x[(0 : Fin 1)] 0.25 1e-15
  match Tridiagonal.solveCyclic l d u b with
  | none => throw <| IO.userError "test failed: cyclic m=1 failed"
  | some x => expectNear "cyclic m=1" x[(0 : Fin 1)] (2.0 / 3.0) 1e-15
  -- n = 0
  let e : Float^[0] := Tensor.ofFn fun i : Fin 0 => i.elim0
  expect "tridiagonal n=0" (Tridiagonal.solve e e e e).isSome
  expect "cyclic m=0" (Tridiagonal.solveCyclic e e e e).isSome
  -- residuals, scalar and `Float^[3]` values
  for n in [1, 2, 5, 50] do checkTri false n
  for n in [1, 2, 3, 10, 50] do checkTri true n
  -- a zero pivot gives `none`: `d = [1, 1, 1]`, `l = [0, 1, 1]`, `u = [1, 1, 0]` has `β₁ = 1 - 1 =
  -- 0`
  let ones : Float^[3] := ⊞[1.0, 1.0, 1.0]
  let l0 : Float^[3] := ⊞[0.0, 1.0, 1.0]
  let u0 : Float^[3] := ⊞[1.0, 1.0, 0.0]
  let b3 : Float^[3] := ⊞[1.0, 2.0, 3.0]
  expect "tridiagonal zero pivot" (Tridiagonal.solve l0 ones u0 b3).isNone
  expect "tridiagonal zero pivot (Float^[3] values)" (Tridiagonal.solve l0 ones u0 (triVec
      3)).isNone
  expect "tridiagonal zero first pivot" (Tridiagonal.solve l0 (0 : Float^[3]) u0 b3).isNone
  -- cyclic: the singular matrix `[[1, 1], [1, 1]]` (`m = 2`, `d = 0`, `l = u = 1/2`), `m = 1` with
  -- `d + l + u = 0`
  let half : Float^[2] := ⊞[0.5, 0.5]
  expect "cyclic singular m=2" (Tridiagonal.solveCyclic half (0 : Float^[2]) half ⊞[1.0,
      2.0]).isNone
  expect "cyclic singular m=1"
    (Tridiagonal.solveCyclic (⊞[-1.0] : Float^[1]) ⊞[3.0] ⊞[-2.0] ⊞[1.0]).isNone

end SciLeanRebornTests.LinearAlgebra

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
  runTridiagonal

/-- Tests of the base entry points that delegate to `Impl`; throws on failure. The values are the
NumPy references of `run` and `runTridiagonal`. -/
def SciLeanRebornTests.LinearAlgebra.runBase : IO Unit := do
  let A : Float^[3, 3] := ⊞[[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]]
  let b : Float^[3] := ⊞[1.0, 2.0, 3.0]
  match SciLeanReborn.LinearAlgebra.LU.factor A with
  | none => throw <| IO.userError "test failed: base LU 3×3 factor reported singular"
  | some f =>
    let x := SciLeanReborn.LinearAlgebra.LU.solve f b
    expectNear "base LU 3×3 x[0] (numpy)" x[(0 : Fin 3)] 1.6666666666666667 1e-14
    expectNear "base LU 3×3 x[1] (numpy)" x[(1 : Fin 3)] 0.6666666666666666 1e-14
    expectNear "base LU 3×3 x[2] (numpy)" x[(2 : Fin 3)] (-0.3333333333333333) 1e-14
    expect "base LU 3×3 residual" (residual A x b ≤ 1e-14) s!"{residual A x b}"
    expect "base LU 3×3 rowPerm[0]" (SciLeanReborn.LinearAlgebra.LU.rowPerm f 0 == 2)
    -- unpacked factors against `L` and `U` of `scipy.linalg.lu(A)` (SciPy 1.16.2); the entries are
    -- dyadic rationals, exact in `Float`, so the tolerance is `1e-15`
    let L := SciLeanReborn.LinearAlgebra.LU.lower f
    let U := SciLeanReborn.LinearAlgebra.LU.upper f
    let Lref : List (List Float) := [[1, 0, 0], [0, 1, 0], [0.5, 0.25, 1]]
    let Uref : List (List Float) := [[2, 1, 3], [0, 2, 1], [0, 0, -0.75]]
    for i in List.finRange 3 do
      for j in List.finRange 3 do
        expectNear s!"base LU 3×3 L[{i},{j}] (scipy)" L[(i, j)] (Lref[i.val]!)[j.val]! 1e-15
        expectNear s!"base LU 3×3 U[{i},{j}] (scipy)" U[(i, j)] (Uref[i.val]!)[j.val]! 1e-15
    expect "base LU 3×3 unit diagonal, zeros above L and below U" (unpackedShape L U)
    -- `max |L U - P A|` of `L U` against the permuted `A`: tolerance `1e-14` (a few ulps of the
    -- entries, which are at most 3)
    expect "base LU 3×3 max |L U - P A|" (unpackedError A f L U ≤ 1e-14)
      s!"{unpackedError A f L U}"
    -- `numpy.linalg.det` gives -2.9999999999999996; relative tolerance 1e-12
    expectRel "base LU 3×3 det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f) (-3) 1e-12
  let P : Float^[2, 2] := ⊞[[0.0, 1.0], [1.0, 0.0]]
  match SciLeanReborn.LinearAlgebra.LU.factor P with
  | none => throw <| IO.userError "test failed: base LU permutation factor reported singular"
  | some f =>
    let y := SciLeanReborn.LinearAlgebra.LU.solve f ⊞[3.0, 5.0]
    expectNear "base LU permutation y[0] (numpy)" y[(0 : Fin 2)] 5 1e-14
    expectNear "base LU permutation y[1] (numpy)" y[(1 : Fin 2)] 3 1e-14
    -- one transposition: `numpy.linalg.det` gives -1
    expectRel "base LU permutation det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f) (-1) 1e-12
  expect "base LU singular 2×2"
    (SciLeanReborn.LinearAlgebra.LU.factor (⊞[[1.0, 2.0], [2.0, 4.0]] : Float^[2, 2])).isNone
  -- 1×1: `numpy.linalg.det` gives 4
  match SciLeanReborn.LinearAlgebra.LU.factor (⊞[[4.0]] : Float^[1, 1]) with
  | none => throw <| IO.userError "test failed: base LU 1×1 factor reported singular"
  | some f => expectRel "base LU 1×1 det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f) 4 1e-12
  -- `U x = c` for the upper triangle `[[2, 1], [0, 4]]` (the lower entry is not read): `x = [1, 2]`
  let U : Float^[2, 2] := ⊞[[2.0, 1.0], [99.0, 4.0]]
  let z := SciLeanReborn.LinearAlgebra.solveUpperTriangular U ⊞[4.0, 8.0]
  expectNear "base solveUpperTriangular z[0]" z[(0 : Fin 2)] 1 1e-15
  expectNear "base solveUpperTriangular z[1]" z[(1 : Fin 2)] 2 1e-15
  -- tridiagonal and cyclic, numpy references of `runTridiagonal`
  let (l, d, u, b) := triBands 5
  match SciLeanReborn.LinearAlgebra.solveTridiagonal l d u b with
  | none => throw <| IO.userError "test failed: base tridiagonal n=5 reported a zero pivot"
  | some x => checkRef "base tridiagonal n=5" x [0.5231492866483206, 0.7283980977288549,
      0.9008893312775273, 1.6569250086200726, 1.3313850017240143]
  let (l, d, u, b) := triBands 3
  match SciLeanReborn.LinearAlgebra.solveCyclicTridiagonal l d u b with
  | none => throw <| IO.userError "test failed: base cyclic m=3 failed"
  | some x => checkRef "base cyclic m=3" x [0.6984654088050315, 0.7137610062893083,
      0.7232201257861635]
  let ones : Float^[3] := ⊞[1.0, 1.0, 1.0]
  expect "base tridiagonal zero pivot"
    (SciLeanReborn.LinearAlgebra.solveTridiagonal (⊞[0.0, 1.0, 1.0] : Float^[3]) ones
      ⊞[1.0, 1.0, 0.0] ⊞[1.0, 2.0, 3.0]).isNone
  -- the 50×50 diagonally dominant matrix of `run`
  let D : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0
    else (((ij.1.val * 7 + ij.2.val * 13) % 11 : ℕ).toFloat - 5.0) / 10.0
  match SciLeanReborn.LinearAlgebra.LU.factor D with
  | none => throw <| IO.userError "test failed: base LU 50×50 factor reported singular"
  | some f =>
    let L := SciLeanReborn.LinearAlgebra.LU.lower f
    let U := SciLeanReborn.LinearAlgebra.LU.upper f
    expect "base LU 50×50 unit diagonal, zeros above L and below U" (unpackedShape L U)
    -- `max |L U - P A|` over 50 terms of size at most 60 with `|L| ≤ 1`: tolerance `1e-12`
    expect "base LU 50×50 max |L U - P A|" (unpackedError D f L U ≤ 1e-12)
      s!"{unpackedError D f L U}"
    -- `numpy.linalg.det` gives 8.092699806830437e88; relative tolerance 1e-10
    expectRel "base LU 50×50 det (numpy)" (SciLeanReborn.LinearAlgebra.LU.det f)
      8.092699806830437e88 1e-10
  -- lower triangular solves against `scipy.linalg.solve_triangular(L, b, lower=True)`; the entries
  -- above the diagonal are garbage (99) and, for `unitDiagonal`, so is the diagonal
  let L3 : Float^[3, 3] := ⊞[[2.0, 99.0, 99.0], [1.0, 3.0, 99.0], [-1.0, 2.0, 4.0]]
  let b3 : Float^[3] := ⊞[2.0, 7.0, 3.0]
  let x3 := SciLeanReborn.LinearAlgebra.solveLowerTriangular L3 b3
  checkRef "base solveLowerTriangular 3×3" x3 [1.0, 2.0, 0.0]
  let L3u : Float^[3, 3] := ⊞[[99.0, 99.0, 99.0], [1.0, 99.0, 99.0], [-1.0, 2.0, 99.0]]
  checkRef "base solveLowerTriangular unit 3×3"
    (SciLeanReborn.LinearAlgebra.solveLowerTriangular L3u b3 true) [2.0, 5.0, -5.0]
  let L4 : Float^[4, 4] := ⊞[[4.0, 99.0, 99.0, 99.0], [1.0, -2.0, 99.0, 99.0],
    [0.5, 3.0, 5.0, 99.0], [2.0, -1.0, 1.0, 0.5]]
  let b4 : Float^[4] := ⊞[8.0, 1.0, 4.0, 3.0]
  checkRef "base solveLowerTriangular 4×4" (SciLeanReborn.LinearAlgebra.solveLowerTriangular L4 b4)
    [2.0, 0.5, 0.3, -1.5999999999999996]
  let L4u : Float^[4, 4] := ⊞[[99.0, 99.0, 99.0, 99.0], [1.0, 99.0, 99.0, 99.0],
    [0.5, 3.0, 99.0, 99.0], [2.0, -1.0, 1.0, 99.0]]
  checkRef "base solveLowerTriangular unit 4×4"
    (SciLeanReborn.LinearAlgebra.solveLowerTriangular L4u b4 true) [8.0, -7.0, 21.0, -41.0]
  -- 50×50: strict lower part of `D`, diagonal 60 (`Lc`; `Lg` has garbage above the diagonal)
  let strictLower : Fin 50 × Fin 50 → Float := fun ij =>
    (((ij.1.val * 7 + ij.2.val * 13) % 11 : ℕ).toFloat - 5.0) / 10.0
  let Lc : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0 else if ij.2 < ij.1 then strictLower ij else 0.0
  let Lg : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 60.0 else if ij.2 < ij.1 then strictLower ij else 99.0
  let d50 : Float^[50] := Tensor.ofFn fun i : Fin 50 => i.val.toFloat - 20.0
  let x50 := SciLeanReborn.LinearAlgebra.solveLowerTriangular Lg d50
  -- residual of a well-conditioned system with entries of size at most 60: tolerance `1e-12`
  expect "base solveLowerTriangular 50×50 residual" (residual Lc x50 d50 ≤ 1e-12)
    s!"{residual Lc x50 d50}"
  let sum50 := (List.finRange 50).foldl (fun s i => s + x50[i]) (0 : Float)
  expectRel "base solveLowerTriangular 50×50 sum (scipy)" sum50 3.7481788339354525 1e-10
  -- unit diagonal: the matrix is the strict lower part of `D` with ones on the diagonal; the
  -- solution grows (sum about 282), so the residual is compared with `1e-9`
  let Lcu : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 1.0 else if ij.2 < ij.1 then strictLower ij else 0.0
  let Lgu : Float^[50, 50] := Tensor.ofFn fun ij : Fin 50 × Fin 50 =>
    if ij.1 = ij.2 then 99.0 else if ij.2 < ij.1 then strictLower ij else 99.0
  let x50u := SciLeanReborn.LinearAlgebra.solveLowerTriangular Lgu d50 true
  expect "base solveLowerTriangular unit 50×50 residual" (residual Lcu x50u d50 ≤ 1e-9)
    s!"{residual Lcu x50u d50}"
  let sum50u := (List.finRange 50).foldl (fun s i => s + x50u[i]) (0 : Float)
  expectRel "base solveLowerTriangular unit 50×50 sum (scipy)" sum50u 281.64748293106396 1e-8
