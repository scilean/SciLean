/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.QR
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# The Arnoldi process

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 6.2), on a general
state type `X` with the scalar `K` of its inner product: `{R Rs} [RealModelOps R Rs] {K} [RCOps R K]
{X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] [RNorm X R]`, plus the storage binders
`{Ks Kc nK} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]` of the result
`h : K^[k + 1, k]` (GAP(N23)). The operator is a function `A : X → X`, applied once per step; the
process is matrix-free. The norm is `‖v‖₂` (`RNorm X R`), which the methods assume is
`√(re ⟪v, v⟫)`.

The basis is a `Vector X (k + 1)` (entry `j` is `vⱼ`, read and written as a whole vector) and is
returned as its `Array X`. The Hessenberg matrix is a flat row-major `Vector K ((k + 1) * k)`,
entry `(i, j)` at `Arnoldi.flatIdx (k + 1) k i j`, read into `K^[k + 1, k]` by one `Tensor.ofFn`
at the end. The `Vector K` is the storage of a generic `K` without tensor storage binders
(GAP(N23)); GMRES shares it.

Every event of a step is its own function, so that the `Theory` copy follows it formula by
formula:

* `Arnoldi.mgs` is the Gram–Schmidt loop of step `j`: for `i = 0, …, j`, `hᵢⱼ = ⟪vᵢ, w⟫` and
  `w ← axpy (-hᵢⱼ) vᵢ w` (modified Gram–Schmidt: the next `hᵢⱼ` is taken from the already updated
  `w`, which is updated in place).
* `Arnoldi.step` is step `j`: `w = A vⱼ`, `mgs`, `hⱼ₊₁ⱼ = ‖w‖` stored as the real `K`
  `RCOps.make ‖w‖ 0`, and the breakdown test or the new vector `vⱼ₊₁ = w / hⱼ₊₁ⱼ` (as the product
  with the real `1 / hⱼ₊₁ⱼ`).
* `Arnoldi.loop` is the loop over the steps with fuel (structural recursion on the remaining
  steps), stopping at a breakdown.
* `arnoldi` starts from `v₀ = b / ‖b‖` (as the product with the real `1 / ‖b‖`) and returns the
  layout of `Arnoldi`.

Comparisons go only through `req` (`Impl/Scalar.lean`).

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops over flat storage.

-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

/-- The public type `SciLean.LinearAlgebra.Arnoldi`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev Arnoldi (K X : Type) {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks]
    [ArrayType Ks Kc] [HasFlatRepr K Ks nK] (k : ℕ) := SciLean.LinearAlgebra.Arnoldi K X k

variable {R : Type} {Rs : Type} [RealModelOps R Rs] {K : Type} [RCOps R K]
  {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X] [RNorm X R]
  {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]

namespace Arnoldi

/-- The flat row-major index `i * n + j` of the entry `(i, j)` of an `m × n` matrix stored as a
`Vector K (m * n)`: the Hessenberg storage of `mgs`, `step` and GMRES. -/
-- GAP(N23): a generic `K` has no tensor storage, so the Hessenberg matrix is a flat `Vector K` and
-- needs its own flat index (with tensor storage it would be `K^[m, n]` read at pairs).
@[inline] def flatIdx (m n i j : ℕ) (hi : i < m) (hj : j < n) : Fin (m * n) :=
  ⟨i * n + j, calc
    i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by rw [Nat.succ_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n hi⟩

/-- The Gram–Schmidt loop of step `j` (`j < k`) on `w = A vⱼ`, with the basis `basis` (entries
`0, …, j` are `v₀, …, vⱼ`) and the flat `(k + 1) × k` storage `h`: for `i = 0, …, j`,
`hᵢⱼ = ⟪vᵢ, w⟫` is stored at `(i, j)` and `w ← axpy (-hᵢⱼ) vᵢ w`. Returns `(w, h)`; `h` changes
only in the entries `(0, j), …, (j, j)`. -/
def mgs {k : ℕ} (j : ℕ) (hj : j < k) (basis : Vector X (k + 1)) (w : X)
    (h : Vector K ((k + 1) * k)) : X × Vector K ((k + 1) * k) := Id.run do
  let mut w := w
  let mut h := h
  for_all_fast hi : i in 0...(j + 1) do
    have hi' : i < j + 1 := (Std.Rco.mem_iff.mp hi).2
    have hik : i < k + 1 := by omega
    let v : X := basis[i]
    let hij : K := inner K v w
    let idx := flatIdx (k + 1) k i j (by omega) hj
    h := h.set idx hij idx.2
    w := Axpy.axpy (-hij) v w
  return (w, h)

/-- Step `j` (`j < k`): `w = A vⱼ`, then `mgs`, then `hⱼ₊₁ⱼ = ‖w‖` stored at `(j + 1, j)` as the
real `K` `RCOps.make ‖w‖ 0`. If `‖w‖ = 0` (exactly) the step is a breakdown and returns
`(basis, h, false)` with the basis unchanged; otherwise entry `j + 1` of the basis is set to
`vⱼ₊₁ = (1 / ‖w‖) w` and the result is `(basis, h, true)`. -/
def step {k : ℕ} (A : X → X) (j : ℕ) (hj : j < k) (basis : Vector X (k + 1))
    (h : Vector K ((k + 1) * k)) : Vector X (k + 1) × Vector K ((k + 1) * k) × Bool :=
  let vj : X := basis[j]
  let Avj : X := A vj
  let scale : R := ‖Avj‖₂
  let (w, h) := mgs j hj basis Avj h
  let beta : R := ‖w‖₂
  let idx := flatIdx (k + 1) k (j + 1) j (by omega) hj
  let h := h.set idx (RCOps.make beta 0) idx.2
  if isTiny beta scale then (basis, h, false)
  else (basis.set (j + 1) ((RCOps.make (1 / beta) 0 : K) • w), h, true)

/-- The loop over the steps `j, j + 1, …`, with `fuel` steps left (called with `fuel = k` and
`j = 0`; `step` is applied only while `j < k`). Returns the basis, the storage `h` and the number
of steps that produced a new vector: `j` where the loop stopped, because `step` broke down or
`j = k`. -/
def loop {k : ℕ} (A : X → X) :
    (fuel j : ℕ) → Vector X (k + 1) → Vector K ((k + 1) * k) →
      Vector X (k + 1) × Vector K ((k + 1) * k) × ℕ
  | 0, j, basis, h => (basis, h, j)
  | fuel + 1, j, basis, h =>
    if hj : j < k then
      let (basis, h, cont) := step (R := R) A j hj basis h
      if cont then loop A fuel (j + 1) basis h else (basis, h, j)
    else (basis, h, j)

/-- The flat `(k + 1) × k` storage read as the matrix `K^[k + 1, k]`, by one `Tensor.ofFn`. -/
def hMatrix {k : ℕ} (h : Vector K ((k + 1) * k)) : K^[k + 1, k] :=
  Tensor.ofFn fun ij : Fin (k + 1) × Fin k => h[flatIdx (k + 1) k ij.1 ij.2 ij.1.2 ij.2.2]

/-- The vector `vⱼ` of `a`, `a.basis[j]` (the body of the base `Arnoldi.vec`). -/
def vec {k : ℕ} (a : Arnoldi K X k) (j : Fin (k + 1)) : X :=
  have hj : j.1 < a.basis.size := by rw [a.basis_size]; exact j.2
  a.basis[j.1]

end Arnoldi

/-- The Arnoldi process with modified Gram–Schmidt (see the module docstring and the base
`SciLean.LinearAlgebra.arnoldi`): `v₀ = b / ‖b‖`, then `Arnoldi.loop` with `k` steps from
`j = 0`. A zero `b` (`req ‖b‖ 0`) gives the zero result with `steps = 0`, without applying `A`.
The result has the layout of `Arnoldi`: the vectors of `basis` after `steps` and the columns of `h`
after `steps` are zero (the storage starts at zero and the loop stops at the breakdown), and
column `steps` keeps its coefficients at a breakdown.

`v₀ = b / ‖b‖`; for `j = 0, …, k - 1`: `w = A vⱼ`, then for `i = 0, …, j` `hᵢⱼ = ⟪vᵢ, w⟫`
(conjugate-linear in `vᵢ`) and `w ← w - hᵢⱼ vᵢ`, then `hⱼ₊₁ⱼ = ‖w‖ = √(re ⟪w, w⟫)` (real). The breakdown
test is `hⱼ₊₁ⱼ ≤ machinePrec · ‖A vⱼ‖`; then `steps = j` and the process stops, otherwise
`vⱼ₊₁ = w / hⱼ₊₁ⱼ`. No reorthogonalization: one Gram–Schmidt pass per step (a second pass, "twice is
enough", would be an option). -/
def arnoldi (A : X → X) (b : X) (k : ℕ) : Arnoldi K X k :=
  let nb : R := ‖b‖₂
  let zero : Vector X (k + 1) := Vector.replicate (k + 1) 0
  -- exact by design: any nonzero `b` normalizes, only `b = 0` is excluded
  if req nb 0 then
    { basis := zero.toArray, basis_size := zero.size_toArray,
      h := Arnoldi.hMatrix (Vector.replicate ((k + 1) * k) 0), steps := 0 }
  else
    let basis0 : Vector X (k + 1) := zero.set 0 ((RCOps.make (1 / nb) 0 : K) • b)
    let r := Arnoldi.loop (R := R) A k 0 basis0 (Vector.replicate ((k + 1) * k) 0)
    { basis := r.1.toArray, basis_size := r.1.size_toArray, h := Arnoldi.hMatrix r.2.1,
      steps := r.2.2 }

end SciLean.Impl.LinearAlgebra
