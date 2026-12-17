/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# The Lanczos recurrence

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 6.15, in Paige's
ordering), on a general state type `X` with a real inner product: `{R Rs} [RealModelOps R Rs] {X}
[AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]` (real only). The operator is a
function `A : X → X`, applied once per step; the process is matrix-free. The norm is `‖v‖₂`
(`RNorm X R`), which the method assumes is `√⟪v, v⟫`. There is no reorthogonalization and `A` is
not checked to be symmetric.

One step is one function, shared by both loops, so that the `Theory` copy follows it formula by
formula and the two forms compute the same numbers:

* `Lanczos.step` is step `j`, from `(vⱼ₋₁, vⱼ, βⱼ₋₁)`: `w = axpy (-βⱼ₋₁) vⱼ₋₁ (A vⱼ)`,
  `αⱼ = ⟪vⱼ, w⟫`, `w ← axpy (-αⱼ) vⱼ w` (in place), `βⱼ = ‖w‖`, and the breakdown test or the new
  vector `vⱼ₊₁ = w / βⱼ` (as the product with `1 / βⱼ`).
* `Lanczos.loop` is the loop of `lanczos`, with fuel (structural recursion on the remaining
  steps): the basis is a `Vector X (k + 1)` (entry `j` is `vⱼ`), returned as its `Array X`, and
  `vⱼ₋₁`, `vⱼ`, `βⱼ₋₁` are read from it and from `β`.
* `Lanczos.coeffsLoop` is the loop of `lanczosCoeffs`: the same `step`, but only `vⱼ₋₁`, `vⱼ`,
  `βⱼ₋₁` and the vectors `α`, `β` are kept (memory `O(n + k)`).
* `lanczos` and `lanczosCoeffs` start from `v₀ = b / ‖b‖` (as the product with `1 / ‖b‖`),
  `v₋₁ = 0` and `β₋₁ = 0`, and return the layouts of `Lanczos` and `LanczosCoeffs`.

Since both loops apply `step` to the same arguments in the same order, `lanczosCoeffs A b k` is
`(lanczos A b k).toLanczosCoeffs` bit for bit (tested at `Float`; proved at `ℝ` in `Spec`).

Comparisons go only through `req` (`Impl/Scalar.lean`).

-- GAP(N9): NumLean has no factorization kernels, so these are Lean loops.
-/

@[expose] public section

namespace SciLean.Impl.LinearAlgebra

open NumLean

/-- The public type `SciLean.LinearAlgebra.Lanczos`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev Lanczos (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (k : ℕ) :=
  SciLean.LinearAlgebra.Lanczos R X k

/-- The public type `SciLean.LinearAlgebra.LanczosCoeffs`, declared in
`SciLean/LinearAlgebra/Types.lean`. -/
abbrev LanczosCoeffs (R : Type) {Rs : Type} [RealModelOps R Rs] (k : ℕ) :=
  SciLean.LinearAlgebra.LanczosCoeffs R k

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
  {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]

namespace Lanczos

/-- Step `j` from `(vPrev, v, betaPrev) = (vⱼ₋₁, vⱼ, βⱼ₋₁)`: `w = axpy (-βⱼ₋₁) vⱼ₋₁ (A v)`,
`αⱼ = ⟪v, w⟫`, `w ← axpy (-αⱼ) v w`, `βⱼ = ‖w‖`. Returns `(αⱼ, βⱼ, v', cont)`: if `βⱼ = 0`
(exactly) the step is a breakdown, `cont = false` and `v'` is the residual `w` (not a basis
vector); otherwise `cont = true` and `v' = vⱼ₊₁ = (1 / βⱼ) w`. -/
def step (A : X → X) (vPrev v : X) (betaPrev : R) : R × R × X × Bool :=
  let Av : X := A v
  let scale : R := ‖Av‖₂
  let w : X := Axpy.axpy (-betaPrev) vPrev Av
  let alpha : R := inner R v w
  let w : X := Axpy.axpy (-alpha) v w
  let beta : R := ‖w‖₂
  if isTiny beta scale then (alpha, beta, w, false) else (alpha, beta, (1 / beta) • w, true)

/-- The loop of `lanczos`, with `fuel` steps left (called with `fuel = k` and `j = 0`; `step` is
applied only while `j < k`), on the basis `basis` (entries `0, …, j` are `v₀, …, vⱼ`) and the
vectors `alpha`, `beta` (entries `0, …, j - 1` are set). `vⱼ₋₁` is the entry `j - 1` of `basis` and
`βⱼ₋₁` the entry `j - 1` of `beta` (`0` for `j = 0`). Each step stores `αⱼ` and `βⱼ` (also at a
breakdown) and, unless it broke down, `vⱼ₊₁` in entry `j + 1`. Returns the basis, `alpha`, `beta`
and the number of steps that produced a new vector: `j` where the loop stopped, because `step`
broke down or `j = k`. -/
def loop {k : ℕ} (A : X → X) :
    (fuel j : ℕ) → Vector X (k + 1) → R^[k] → R^[k] → Vector X (k + 1) × R^[k] × R^[k] × ℕ
  | 0, j, basis, alpha, beta => (basis, alpha, beta, j)
  | fuel + 1, j, basis, alpha, beta =>
    if hj : j < k then
      let v : X := basis[j]
      let vPrev : X := if h : 0 < j then basis[j - 1] else 0
      let betaPrev : R := if h : 0 < j then beta.get ⟨j - 1, by omega⟩ else 0
      let (a, b, v', cont) := step A vPrev v betaPrev
      let alpha := alpha.set ⟨j, hj⟩ a
      let beta := beta.set ⟨j, hj⟩ b
      if cont then loop A fuel (j + 1) (basis.set (j + 1) v') alpha beta
      else (basis, alpha, beta, j)
    else (basis, alpha, beta, j)

/-- The loop of `lanczosCoeffs`, with `fuel` steps left (called with `fuel = k`, `j = 0`,
`vPrev = 0`, `betaPrev = 0`): the same `step` as `loop`, keeping only `vPrev = vⱼ₋₁`, `v = vⱼ`,
`betaPrev = βⱼ₋₁` and the vectors `alpha`, `beta`. Returns `alpha`, `beta` and the number of
steps that produced a new vector. -/
def coeffsLoop {k : ℕ} (A : X → X) :
    (fuel j : ℕ) → X → X → R → R^[k] → R^[k] → R^[k] × R^[k] × ℕ
  | 0, j, _, _, _, alpha, beta => (alpha, beta, j)
  | fuel + 1, j, vPrev, v, betaPrev, alpha, beta =>
    if hj : j < k then
      let (a, b, v', cont) := step A vPrev v betaPrev
      let alpha := alpha.set ⟨j, hj⟩ a
      let beta := beta.set ⟨j, hj⟩ b
      if cont then coeffsLoop A fuel (j + 1) v v' b alpha beta else (alpha, beta, j)
    else (alpha, beta, j)

/-- The vector `vⱼ` of `l`, `l.basis[j]` (the body of the base `Lanczos.vec`). -/
def vec {k : ℕ} (l : Lanczos R X k) (j : Fin (k + 1)) : X :=
  have hj : j.1 < l.basis.size := by rw [l.basis_size]; exact j.2
  l.basis[j.1]

end Lanczos

/-- The Lanczos three-term recurrence with the basis (see the module docstring and the base
`SciLean.LinearAlgebra.lanczos`): `v₀ = b / ‖b‖`, then `Lanczos.loop` with `k` steps from
`j = 0`. A zero `b` (`req ‖b‖ 0`) gives the zero result with `steps = 0`, without applying `A`.
The result has the layout of `Lanczos`: the vectors of `basis` after `steps` are zero, `α` is zero
after index `steps` (`α_steps` is stored also at a breakdown) and `β` from index `steps` on (the
storage starts at zero and the loop stops at the breakdown).

`v₀ = b / ‖b‖`, `v₋₁ = 0`, `β₋₁ = 0`; for `j = 0, …, k - 1`: `w = A vⱼ - βⱼ₋₁ vⱼ₋₁`, `αⱼ = ⟪vⱼ, w⟫`,
`w ← w - αⱼ vⱼ`, `βⱼ = ‖w‖`. The breakdown test is `βⱼ ≤ machinePrec · ‖A vⱼ‖`; then `steps = j` and
the process stops, otherwise `vⱼ₊₁ = w / βⱼ`. Full or selective reorthogonalization against the
stored basis would be an option of `lanczos` only. -/
def lanczos (A : X → X) (b : X) (k : ℕ) : Lanczos R X k :=
  let nb : R := ‖b‖₂
  let zero : Vector X (k + 1) := Vector.replicate (k + 1) 0
  -- exact by design: any nonzero `b` normalizes, only `b = 0` is excluded
  if req nb 0 then
    { alpha := 0, beta := 0, steps := 0, basis := zero.toArray, basis_size := zero.size_toArray }
  else
    let basis0 : Vector X (k + 1) := zero.set 0 ((1 / nb) • b)
    let r := Lanczos.loop A k 0 basis0 (0 : R^[k]) (0 : R^[k])
    { alpha := r.2.1, beta := r.2.2.1, steps := r.2.2.2, basis := r.1.toArray,
      basis_size := r.1.size_toArray }

/-- The storage-free Lanczos recurrence (see the module docstring and the base
`SciLean.LinearAlgebra.lanczosCoeffs`): `Lanczos.coeffsLoop` with `k` steps from `v₀ = b / ‖b‖`,
`v₋₁ = 0`, `β₋₁ = 0`, keeping `O(n)` memory besides the result. A zero `b` gives the zero result
with `steps = 0`, without applying `A`. -/
def lanczosCoeffs (A : X → X) (b : X) (k : ℕ) : LanczosCoeffs R k :=
  let nb : R := ‖b‖₂
  -- exact by design, as for `lanczos`
  if req nb 0 then { alpha := 0, beta := 0, steps := 0 }
  else
    let (alpha, beta, steps) :=
      Lanczos.coeffsLoop A k 0 (0 : X) ((1 / nb) • b) 0 (0 : R^[k]) (0 : R^[k])
    { alpha := alpha, beta := beta, steps := steps }

end SciLean.Impl.LinearAlgebra
