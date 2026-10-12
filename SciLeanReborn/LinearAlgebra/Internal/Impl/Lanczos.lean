module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# The Lanczos recurrence

Design §5.1 and §8 (Saad, *Iterative Methods for Sparse Linear Systems*, Alg. 6.15, in Paige's
ordering). The operator is a function `A : R^[I] → R^[I]`, applied once per step; the process is
matrix-free. There is no reorthogonalization and `A` is not checked to be symmetric.

One step is one function, shared by both loops, so that the `Theory` copy follows it formula by
formula and the two forms compute the same numbers:

* `Lanczos.step` is step `j`, from `(vⱼ₋₁, vⱼ, βⱼ₋₁)`: `w = A vⱼ - βⱼ₋₁ vⱼ₋₁`, `αⱼ = vⱼᵀ w`,
  `w ← w - αⱼ vⱼ`, `βⱼ = ‖w‖`, and the breakdown test or the new vector `vⱼ₊₁ = w / βⱼ` (as the
  product with `1 / βⱼ`).
* `Lanczos.loop` is the loop of `lanczos`, with fuel (structural recursion on the remaining
  steps): the basis is a nested tensor `Tensor (Tensor R I) (Fin (k + 1))` (row `j` is `vⱼ`, with the
  instance `Inhabited R := ⟨0⟩` of `Lanczos.vec`), returned as `R^[k + 1, I]` by `uncurry`, and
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

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- The public type `SciLeanReborn.LinearAlgebra.Lanczos`, declared in
`SciLeanReborn/LinearAlgebra/Types.lean`. -/
abbrev Lanczos (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] (k : ℕ) := SciLeanReborn.LinearAlgebra.Lanczos R I k

/-- The public type `SciLeanReborn.LinearAlgebra.LanczosCoeffs`, declared in
`SciLeanReborn/LinearAlgebra/Types.lean`. -/
abbrev LanczosCoeffs (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (k : ℕ) :=
  SciLeanReborn.LinearAlgebra.LanczosCoeffs R k

namespace Lanczos

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- Step `j` from `(vPrev, v, betaPrev) = (vⱼ₋₁, vⱼ, βⱼ₋₁)`: `w = A v - βⱼ₋₁ vⱼ₋₁`,
`αⱼ = vᵀ w`, `w ← w - αⱼ v`, `βⱼ = ‖w‖`. Returns `(αⱼ, βⱼ, v', cont)`: if `βⱼ = 0` (exactly) the
step is a breakdown, `cont = false` and `v'` is the residual `w` (not a basis vector); otherwise
`cont = true` and `v' = vⱼ₊₁ = (1 / βⱼ) w`. -/
def step (A : R^[I] → R^[I]) (vPrev v : R^[I]) (betaPrev : R) : R × R × R^[I] × Bool :=
  let w : R^[I] := A v - betaPrev • vPrev
  let alpha : R := Tensor.dot v w
  let w : R^[I] := w - alpha • v
  let beta : R := RNorm.rnorm w
  -- GAP(N18): the breakdown test `βⱼ = 0` should be `βⱼ ≤ machinePrec · ‖A vⱼ‖`.
  if req beta 0 then (alpha, beta, w, false) else (alpha, beta, (1 / beta) • w, true)

variable [Inhabited R]

/-- The loop of `lanczos`, with `fuel` steps left (called with `fuel = k` and `j = 0`; `step` is
applied only while `j < k`), on the basis `basis` (rows `0, …, j` are `v₀, …, vⱼ`) and the vectors
`alpha`, `beta` (entries `0, …, j - 1` are set). `vⱼ₋₁` is the row `j - 1` of `basis` and `βⱼ₋₁`
the entry `j - 1` of `beta` (`0` for `j = 0`). Each step stores `αⱼ` and `βⱼ` (also at a
breakdown) and, unless it broke down, `vⱼ₊₁` in row `j + 1`. Returns the basis, `alpha`, `beta`
and the number of steps that produced a new vector: `j` where the loop stopped, because `step`
broke down or `j = k`. -/
def loop {k : ℕ} (A : R^[I] → R^[I]) :
    (fuel j : ℕ) → Tensor (Tensor R I) (Fin (k + 1)) → R^[k] → R^[k] →
      Tensor (Tensor R I) (Fin (k + 1)) × R^[k] × R^[k] × ℕ
  | 0, j, basis, alpha, beta => (basis, alpha, beta, j)
  | fuel + 1, j, basis, alpha, beta =>
    if hj : j < k then
      let v : R^[I] := basis.get ⟨j, by omega⟩
      let vPrev : R^[I] := if h : 0 < j then basis.get ⟨j - 1, by omega⟩ else 0
      let betaPrev : R := if h : 0 < j then beta.get ⟨j - 1, by omega⟩ else 0
      let (a, b, v', cont) := step A vPrev v betaPrev
      let alpha := alpha.set ⟨j, hj⟩ a
      let beta := beta.set ⟨j, hj⟩ b
      if cont then loop A fuel (j + 1) (basis.set ⟨j + 1, by omega⟩ v') alpha beta
      else (basis, alpha, beta, j)
    else (basis, alpha, beta, j)

/-- The loop of `lanczosCoeffs`, with `fuel` steps left (called with `fuel = k`, `j = 0`,
`vPrev = 0`, `betaPrev = 0`): the same `step` as `loop`, keeping only `vPrev = vⱼ₋₁`, `v = vⱼ`,
`betaPrev = βⱼ₋₁` and the vectors `alpha`, `beta`. Returns `alpha`, `beta` and the number of
steps that produced a new vector. -/
def coeffsLoop {k : ℕ} (A : R^[I] → R^[I]) :
    (fuel j : ℕ) → R^[I] → R^[I] → R → R^[k] → R^[k] → R^[k] × R^[k] × ℕ
  | 0, j, _, _, _, alpha, beta => (alpha, beta, j)
  | fuel + 1, j, vPrev, v, betaPrev, alpha, beta =>
    if hj : j < k then
      let (a, b, v', cont) := step A vPrev v betaPrev
      let alpha := alpha.set ⟨j, hj⟩ a
      let beta := beta.set ⟨j, hj⟩ b
      if cont then coeffsLoop A fuel (j + 1) v v' b alpha beta else (alpha, beta, j)
    else (alpha, beta, j)

end Lanczos

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The Lanczos three-term recurrence with the basis (see the module docstring and the base
`SciLeanReborn.LinearAlgebra.lanczos`): `v₀ = b / ‖b‖`, then `Lanczos.loop` with `k` steps from
`j = 0`. A zero `b` (`req ‖b‖ 0`) gives the zero result with `steps = 0`, without applying `A`.
The result has the layout of `Lanczos`: the rows of `basis` after `steps` are zero, `α` is zero
after index `steps` (`α_steps` is stored also at a breakdown) and `β` from index `steps` on (the
storage starts at zero and the loop stops at the breakdown). -/
def lanczos (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : Lanczos R I k :=
  letI : Inhabited R := ⟨0⟩
  let nb : R := RNorm.rnorm b
  -- exact by design (not a `GAP(N18)` site): any nonzero `b` normalizes, only `b = 0` is excluded
  if req nb 0 then { alpha := 0, beta := 0, steps := 0, basis := 0 }
  else
    let basis0 : Tensor (Tensor R I) (Fin (k + 1)) :=
      ((0 : R^[k + 1, I]).curry).set 0 ((1 / nb) • b)
    let (basis, alpha, beta, steps) :=
      Lanczos.loop A k 0 basis0 (0 : R^[k]) (0 : R^[k])
    { alpha := alpha, beta := beta, steps := steps, basis := basis.uncurry }

/-- The storage-free Lanczos recurrence (see the module docstring and the base
`SciLeanReborn.LinearAlgebra.lanczosCoeffs`): `Lanczos.coeffsLoop` with `k` steps from `v₀ = b / ‖b‖`,
`v₋₁ = 0`, `β₋₁ = 0`, keeping `O(n)` memory besides the result. A zero `b` gives the zero result
with `steps = 0`, without applying `A`. -/
def lanczosCoeffs (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : LanczosCoeffs R k :=
  let nb : R := RNorm.rnorm b
  -- exact by design, as for `lanczos`
  if req nb 0 then { alpha := 0, beta := 0, steps := 0 }
  else
    let (alpha, beta, steps) :=
      Lanczos.coeffsLoop A k 0 (0 : R^[I]) ((1 / nb) • b) 0 (0 : R^[k]) (0 : R^[k])
    { alpha := alpha, beta := beta, steps := steps }

end SciLeanReborn.Impl.LinearAlgebra
