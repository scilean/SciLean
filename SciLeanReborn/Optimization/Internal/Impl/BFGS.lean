module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.Descent
public import SciLeanReborn.LinearAlgebra.Internal.Impl.LU

/-!
# BFGS

The BFGS method with a dense inverse-Hessian approximation `H` (`O(n²)` memory), on the generic
descent loop of `Impl/Descent.lean`. The direction is `d = -H g`; after an accepted step the memory
is updated by `bfgsUpdate`.

-- GAP(N11): product-index access `H[(i, j)]` is slow at run time, so the rank-2 update indexes the
flat row-major copy of `H` directly (`LU.flatIdx`), in place on the uniquely owned `H`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Impl.LinearAlgebra

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The memory of BFGS: the inverse-Hessian approximation `H`, and whether the first update (which
scales `H` first) is still to come. -/
structure BFGSMem (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The inverse-Hessian approximation. -/
  H : R^[I, I]
  /-- `true` until the first update has been applied. -/
  fresh : Bool

/-- The matrix `c • 1`, with `1` the identity (a flat zero matrix with `c` on the diagonal). -/
def scaledIdentity (c : R) : R^[I, I] :=
  let a : R^[nI * nI] := Id.run do
    let mut a : R^[nI * nI] := 0
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      a := a.set (LU.flatIdx nI i i hi' hi') c
    return a
  a.reindex (J := I × I)

/-- The BFGS inverse update of `H` for `s`, `y` with `sy = ⟪s, y⟫ > 0`:
`(1 - ρ s yᵀ) H (1 - ρ y sᵀ) + ρ s sᵀ` with `ρ = 1 / sy`, as the rank-2 update
`H - ρ (s (H y)ᵀ + (H y) sᵀ) + (ρ + ρ² yᵀ H y) s sᵀ`, in `O(n²)` on the flat copy of `H` with
`H y` computed once (entry `(i, j)` is symmetric in `i` and `j` bitwise, so a symmetric `H` stays
symmetric). -/
def bfgsRank2 (H : R^[I, I]) (s y : R^[I]) : R^[I, I] :=
  let ρ : R := 1 / Tensor.dot s y
  let hy : R^[I] := H *ᵥ y
  let κ : R := ρ + ρ * ρ * Tensor.dot y hy
  let a : R^[nI * nI] := H.reindex (J := Fin (nI * nI))
  let sf : R^[nI] := s.reindex (J := Fin nI)
  let hf : R^[nI] := hy.reindex (J := Fin nI)
  let a' : R^[nI * nI] := Id.run do
    let mut a := a
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      let si : R := sf.get ⟨i, hi'⟩
      let hi_ : R := hf.get ⟨i, hi'⟩
      for_all_fast hj : j in 0...nI do
        have hj' : j < nI := (Std.Rco.mem_iff.mp hj).2
        let sj : R := sf.get ⟨j, hj'⟩
        let hj_ : R := hf.get ⟨j, hj'⟩
        let aij : R := a.get (LU.flatIdx nI i j hi' hj')
        a := a.set (LU.flatIdx nI i j hi' hj') (aij - ρ * (si * hj_ + hi_ * sj) + κ * si * sj)
    return a
  a'.reindex (J := I × I)

/-- The BFGS memory update after the accepted step `x → x'` with gradients `g → g'`
(`s = x' - x`, `y = g' - g`, `sy = ⟪s, y⟫`). If `sy > 0` it applies `bfgsRank2`, after scaling `H`
to `(sy / ⟪y, y⟫) 1` on the first update (Nocedal–Wright (6.20)); if `sy ≤ 0` it skips the update
(and the scaling stays pending), which keeps `H` positive definite. -/
def bfgsUpdate (m : BFGSMem R I) (x : R^[I]) (g : R^[I]) (x' : R^[I]) (g' : R^[I]) :
    BFGSMem R I :=
  let s := x' - x
  let y := g' - g
  let sy : R := Tensor.dot s y
  if rlt 0 sy then
    let H₀ : R^[I, I] := if m.fresh then scaledIdentity (sy / Tensor.dot y y) else m.H
    { H := bfgsRank2 H₀ s y, fresh := false }
  else m

/-- BFGS with a dense inverse Hessian and the line search `ls`: the descent loop (`descentLoop`)
with
the memory `BFGSMem` (`H₀ = 1`) and the direction `d = -H g`, where `(f, g) = fg x`. After each
accepted step `x → x'` with `s = x' - x`, `y = g' - g`, `sy = ⟪s, y⟫`:
* if `sy > 0`, `H ← (1 - ρ s yᵀ) H (1 - ρ y sᵀ) + ρ s sᵀ` with `ρ = 1 / sy`, computed as a rank-2
  update with `H y` in `O(n²)`; on the first update `H` is first scaled to `(sy / ⟪y, y⟫) 1`
  (Nocedal–Wright (6.20));
* if `sy ≤ 0`, the update is skipped (the scaling stays pending). This keeps `H` positive
  definite, so `d` is a descent direction.

The exit order, the tests and the counts are those of the descent loop: (1) `0 < gtol ∧ ‖g‖ ≤ gtol`
gives `.converged`; (2) no iteration left gives `.maxIter`; (3) a failed line search gives
`.lineSearchFailed`; (4) an accepted step (`iterations + 1`) gives `.converged` if the f-test
`0 < ftol ∧ |f' - f| ≤ ftol * (1 + |f'|)` or the x-test `0 < xtol ∧ ‖x' - x‖ ≤ xtol * (1 + ‖x'‖)`
passes. `evals` is `1` plus all line-search trials. -/
def bfgs (fg : R^[I] → R × R^[I]) (x0 : R^[I]) (ls : LineSearch R) (cfg : Config R) :
    Result R (R^[I]) :=
  descentLoop fg Prod.fst Prod.snd (fun (m : BFGSMem R I) _ o => some (-(m.H *ᵥ o.2)))
    (fun m x o x' o' => bfgsUpdate m x o.2 x' o'.2) ls cfg cfg.maxIter
    { x := x0, o := fg x0, mem := { H := scaledIdentity 1, fresh := true }, iterations := 0,
      evals := 1 }

end SciLeanReborn.Impl.Optim
