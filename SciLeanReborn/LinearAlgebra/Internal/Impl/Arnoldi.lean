module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.QR
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# The Arnoldi process

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 6.2). The operator
is a function `A : R^[I] → R^[I]`, applied once per step; the process is matrix-free.

The basis is stored as a nested tensor `Tensor (Tensor R I) (Fin (k + 1))` (row `j` is `vⱼ`, read and
written as a whole vector, with the instance `Inhabited R := ⟨0⟩` of `Arnoldi.vec`) and returned
as `R^[k + 1, I]` by `uncurry`, so that `Arnoldi.vec` of the result is the row by a `curry` /
`uncurry` round trip. The Hessenberg matrix `h` is the flat row-major `R^[(k + 1) * k]`, entry
`(i, j)` at `QR.flatIdx (k + 1) k i j`, reindexed to `R^[k + 1, k]` at the end.

Every event of a step is its own function, so that the `Theory` copy follows it formula by
formula:

* `Arnoldi.mgs` is the Gram–Schmidt loop of step `j`: for `i = 0, …, j`, `hᵢⱼ = vᵢᵀ w` and
  `w ← w - hᵢⱼ vᵢ` (modified Gram–Schmidt: the next `hᵢⱼ` is taken from the already updated `w`).
* `Arnoldi.step` is step `j`: `w = A vⱼ`, `mgs`, `hⱼ₊₁ⱼ = ‖w‖`, and the breakdown test or the new
  vector `vⱼ₊₁ = w / hⱼ₊₁ⱼ` (as the product with `1 / hⱼ₊₁ⱼ`).
* `Arnoldi.loop` is the loop over the steps with fuel (structural recursion on the remaining
  steps), stopping at a breakdown.
* `arnoldi` starts from `v₀ = b / ‖b‖` (as the product with `1 / ‖b‖`) and returns the layout of
  `Arnoldi`.

Comparisons go only through `req` (`Impl/Scalar.lean`).

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage.

-- GAP(N11): product-index access `A[(i, j)]` is slow at run time, so `h` is kept flat.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The public type `SciLeanReborn.LinearAlgebra.Arnoldi`, declared in
`SciLeanReborn/LinearAlgebra/Types.lean`. -/
abbrev Arnoldi (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] (k : ℕ) := SciLeanReborn.LinearAlgebra.Arnoldi R I k

namespace Arnoldi

variable {I : Type} {nI : ℕ} [IndexType I nI] [Inhabited R]

/-- The Gram–Schmidt loop of step `j` (`j < k`) on `w = A vⱼ`, with the basis `basis` (rows
`0, …, j` are `v₀, …, vⱼ`) and the flat `(k + 1) × k` storage `h`: for `i = 0, …, j`,
`hᵢⱼ = vᵢᵀ w` is stored at `(i, j)` and `w ← w - hᵢⱼ vᵢ`. Returns `(w, h)`; `h` changes only in
the entries `(0, j), …, (j, j)`. -/
def mgs {k : ℕ} (j : ℕ) (hj : j < k) (basis : Tensor (Tensor R I) (Fin (k + 1)))
    (w : R^[I]) (h : R^[(k + 1) * k]) : R^[I] × R^[(k + 1) * k] := Id.run do
  let mut w := w
  let mut h := h
  for_all_fast hi : i in 0...(j + 1) do
    have hi' : i < j + 1 := (Std.Rco.mem_iff.mp hi).2
    have hik : i < k + 1 := by omega
    let v : R^[I] := basis.get ⟨i, hik⟩
    let hij : R := Tensor.dot v w
    h := h.set (QR.flatIdx (k + 1) k i j hik hj) hij
    w := w - hij • v
  return (w, h)

/-- Step `j` (`j < k`): `w = A vⱼ`, then `mgs`, then `hⱼ₊₁ⱼ = ‖w‖` stored at `(j + 1, j)`. If
`hⱼ₊₁ⱼ = 0` (exactly) the step is a breakdown and returns `(basis, h, false)` with the basis
unchanged; otherwise row `j + 1` of the basis is set to `vⱼ₊₁ = (1 / hⱼ₊₁ⱼ) w` and the result is
`(basis, h, true)`. -/
def step {k : ℕ} (A : R^[I] → R^[I]) (j : ℕ) (hj : j < k)
    (basis : Tensor (Tensor R I) (Fin (k + 1))) (h : R^[(k + 1) * k]) :
    Tensor (Tensor R I) (Fin (k + 1)) × R^[(k + 1) * k] × Bool :=
  let vj : R^[I] := basis.get ⟨j, by omega⟩
  let (w, h) := mgs j hj basis (A vj) h
  let beta : R := RNorm.rnorm w
  let h := h.set (QR.flatIdx (k + 1) k (j + 1) j (by omega) hj) beta
  -- GAP(N18): the breakdown test `hⱼ₊₁ⱼ = 0` should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A vⱼ‖`.
  if req beta 0 then (basis, h, false)
  else (basis.set ⟨j + 1, by omega⟩ ((1 / beta) • w), h, true)

/-- The loop over the steps `j, j + 1, …`, with `fuel` steps left (called with `fuel = k` and
`j = 0`; `step` is applied only while `j < k`). Returns the basis, the storage `h` and the number
of steps that produced a new vector: `j` where the loop stopped, because `step` broke down or
`j = k`. -/
def loop {k : ℕ} (A : R^[I] → R^[I]) :
    (fuel j : ℕ) → Tensor (Tensor R I) (Fin (k + 1)) → R^[(k + 1) * k] →
      Tensor (Tensor R I) (Fin (k + 1)) × R^[(k + 1) * k] × ℕ
  | 0, j, basis, h => (basis, h, j)
  | fuel + 1, j, basis, h =>
    if hj : j < k then
      let (basis, h, cont) := step A j hj basis h
      if cont then loop A fuel (j + 1) basis h else (basis, h, j)
    else (basis, h, j)

end Arnoldi

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The Arnoldi process with modified Gram–Schmidt (see the module docstring and the base
`SciLeanReborn.LinearAlgebra.arnoldi`): `v₀ = b / ‖b‖`, then `Arnoldi.loop` with `k` steps from
`j = 0`. A zero `b` (`req ‖b‖ 0`) gives the zero result with `steps = 0`, without applying `A`.
The result has the layout of `Arnoldi`: the rows of `basis` after `steps` and the columns of `h`
after `steps` are zero (the storage starts at zero and the loop stops at the breakdown), and
column `steps` keeps its coefficients at a breakdown. -/
def arnoldi (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : Arnoldi R I k :=
  letI : Inhabited R := ⟨0⟩
  let nb : R := RNorm.rnorm b
  -- exact by design (not a `GAP(N18)` site): any nonzero `b` normalizes, only `b = 0` is excluded
  if req nb 0 then { basis := 0, h := 0, steps := 0 }
  else
    let basis0 : Tensor (Tensor R I) (Fin (k + 1)) :=
      ((0 : R^[k + 1, I]).curry).set 0 ((1 / nb) • b)
    let (basis, h, steps) := Arnoldi.loop A k 0 basis0 (0 : R^[(k + 1) * k])
    { basis := basis.uncurry, h := h.reindex (J := Fin (k + 1) × Fin k), steps := steps }

end SciLeanReborn.Impl.LinearAlgebra
