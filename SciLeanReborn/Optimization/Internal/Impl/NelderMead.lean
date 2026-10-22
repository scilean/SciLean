module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# Nelder–Mead

The Nelder–Mead simplex method (Lagarias et al. 1998, the standard non-adaptive coefficients, as in
SciPy). The `nI + 1` vertices are rows of one flat `R^[(nI + 1) * nI]` array and their values an
`R^[nI + 1]`; the simplex is updated in place.

-- GAP(N11): product-index access is slow at run time, so the rows are addressed by flat indices
(`ringIdx`).
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim SciLeanReborn.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The flat row-major index `i * n + j` of the entry `(i, j)` of an `m × n` matrix. -/
@[inline] def ringIdx (m n i j : ℕ) (hi : i < m) (hj : j < n) : Fin (m * n) :=
  ⟨i * n + j, calc
    i * n + j < i * n + n := Nat.add_lt_add_left hj _
    _ = (i + 1) * n := by rw [Nat.succ_mul]
    _ ≤ m * n := Nat.mul_le_mul_right n hi⟩

/-- Row `i` (a vertex) of the flat simplex `V`. -/
def nmRow (V : R^[(nI + 1) * nI]) (i : ℕ) (hi : i < nI + 1) : R^[nI] := Id.run do
  let mut x : R^[nI] := 0
  for_all_fast hl : l in 0...nI do
    have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
    x := x.set ⟨l, hl'⟩ (V.get (ringIdx (nI + 1) nI i l hi hl'))
  return x

/-- `V` with row `i` replaced by `x`, in place when `V` is uniquely owned. -/
def nmSetRow (V : R^[(nI + 1) * nI]) (i : ℕ) (hi : i < nI + 1) (x : R^[nI]) :
    R^[(nI + 1) * nI] := Id.run do
  let mut V := V
  for_all_fast hl : l in 0...nI do
    have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
    V := V.set (ringIdx (nI + 1) nI i l hi hl') (x.get ⟨l, hl'⟩)
  return V

/-- The simplex diameter in the max norm: `maxₖ (maxᵢ vᵢ[k] - minᵢ vᵢ[k])`. -/
def nmDiameter (V : R^[(nI + 1) * nI]) : R := Id.run do
  let mut d : R := 0
  for_all_fast hl : l in 0...nI do
    have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
    let v0 : R := V.get (ringIdx (nI + 1) nI 0 l (Nat.succ_pos nI) hl')
    let mut lo := v0
    let mut up := v0
    for_all_fast hi : i in 1...(nI + 1) do
      have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
      let v : R := V.get (ringIdx (nI + 1) nI i l hi' hl')
      lo := rmin lo v
      up := rmax up v
    d := rmax d (up - lo)
  return d

/-- The spread of the values: `maxᵢ fᵢ - minᵢ fᵢ`. -/
def nmSpread (fv : R^[nI + 1]) : R := Id.run do
  let v0 : R := fv.get ⟨0, Nat.succ_pos nI⟩
  let mut lo := v0
  let mut up := v0
  for_all_fast hi : i in 1...(nI + 1) do
    have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
    let v : R := fv.get ⟨i, hi'⟩
    lo := rmin lo v
    up := rmax up v
  return up - lo

/-- The indices of the best vertex (the first minimum), the worst (the last maximum) and the
second worst (the first maximum among the others) in the values `fv`. -/
def nmIndices (fv : R^[nI + 1]) : Fin (nI + 1) × Fin (nI + 1) × Fin (nI + 1) := Id.run do
  let z : Fin (nI + 1) := ⟨0, Nat.succ_pos nI⟩
  let mut ib := z
  let mut iw := z
  for_all_fast hi : i in 1...(nI + 1) do
    have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
    if rlt (fv.get ⟨i, hi'⟩) (fv.get ib) then ib := ⟨i, hi'⟩
    if rle (fv.get iw) (fv.get ⟨i, hi'⟩) then iw := ⟨i, hi'⟩
  let mut i2 : Option (Fin (nI + 1)) := none
  for_all_fast hi : i in 0...(nI + 1) do
    have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
    if i ≠ iw.1 then
      match i2 with
      | none => i2 := some ⟨i, hi'⟩
      | some j => if rlt (fv.get j) (fv.get ⟨i, hi'⟩) then i2 := some ⟨i, hi'⟩
  return (ib, iw, i2.getD ib)

/-- The centroid of all vertices but the worst `iw`. -/
def nmCentroid (V : R^[(nI + 1) * nI]) (iw : Fin (nI + 1)) : R^[nI] := Id.run do
  let mut c : R^[nI] := 0
  for_all_fast hi : i in 0...(nI + 1) do
    have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
    if i ≠ iw.1 then
      for_all_fast hl : l in 0...nI do
        have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
        c := c.set ⟨l, hl'⟩ (c.get ⟨l, hl'⟩ + V.get (ringIdx (nI + 1) nI i l hi' hl'))
  let s : R := 1 / (nI : R)
  for_all_fast hl : l in 0...nI do
    have hl' : l < nI := (Std.Rco.mem_iff.mp hl).2
    c := c.set ⟨l, hl'⟩ (s * c.get ⟨l, hl'⟩)
  return c

/-- The shrink step: every vertex but the best `ib` moves halfway to it,
`vⱼ ← v_b + (vⱼ - v_b) / 2`, and `f` is evaluated there (`nI` calls). -/
def nmShrink (f : R^[I] → R) (V : R^[(nI + 1) * nI]) (fv : R^[nI + 1]) (ib : Fin (nI + 1)) :
    R^[(nI + 1) * nI] × R^[nI + 1] := Id.run do
  let xb := nmRow V ib.1 ib.2
  let mut V := V
  let mut fv := fv
  for_all_fast hi : i in 0...(nI + 1) do
    have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
    if i ≠ ib.1 then
      let xj := nmRow V i hi'
      let xn : R^[nI] := xb + (1 / 2 : R) • (xj - xb)
      V := nmSetRow V i hi' xn
      fv := fv.set ⟨i, hi'⟩ (f (xn.reindex (J := I)))
  return (V, fv)

/-- One Nelder–Mead iteration on the simplex `(V, fv)`, returning the new simplex and the number of
calls of `f`. With the best, worst and second-worst vertices `xb`, `xw`, `x₂` (values `fb`, `fw`,
`f₂`), the centroid `c` of all vertices but `xw`, the reflection `xr = c + (c - xw)`
(value `fr`):
* `fr < fb`: expansion `xe = c + 2 (xr - c)`; the worst vertex becomes `xe` if `fe < fr`, else `xr`
  (2 calls);
* else `fr < f₂`: the worst vertex becomes `xr` (1 call);
* else `fr < fw`: outside contraction `xc = c + (xr - c) / 2`; it replaces the worst vertex if
  `fc ≤ fr`, else shrink (2 calls, or `2 + nI` on a shrink);
* else: inside contraction `xcc = c + (xw - c) / 2`; it replaces the worst vertex if `fcc < fw`,
  else
  shrink (2 calls, or `2 + nI`). -/
def nmStep (f : R^[I] → R) (V : R^[(nI + 1) * nI]) (fv : R^[nI + 1]) :
    R^[(nI + 1) * nI] × R^[nI + 1] × ℕ :=
  let idx := nmIndices fv
  let ib := idx.1
  let iw := idx.2.1
  let fb : R := fv.get ib
  let f2 : R := fv.get idx.2.2
  let fw : R := fv.get iw
  let xw := nmRow V iw.1 iw.2
  let c := nmCentroid V iw
  let ev : R^[nI] → R := fun x => f (x.reindex (J := I))
  let accept : R^[nI] → R → ℕ → R^[(nI + 1) * nI] × R^[nI + 1] × ℕ := fun x fx n =>
    (nmSetRow V iw.1 iw.2 x, fv.set iw fx, n)
  let shrink : ℕ → R^[(nI + 1) * nI] × R^[nI + 1] × ℕ := fun n =>
    let p := nmShrink f V fv ib
    (p.1, p.2, n + nI)
  let xr : R^[nI] := c + (c - xw)
  let fr := ev xr
  if rlt fr fb then
    let xe : R^[nI] := c + (2 : R) • (xr - c)
    let fe := ev xe
    if rlt fe fr then accept xe fe 2 else accept xr fr 2
  else if rlt fr f2 then accept xr fr 1
  else if rlt fr fw then
    let xc : R^[nI] := c + (1 / 2 : R) • (xr - c)
    let fc := ev xc
    if rle fc fr then accept xc fc 2 else shrink 2
  else
    let xcc : R^[nI] := c + (1 / 2 : R) • (xw - c)
    let fcc := ev xcc
    if rlt fcc fw then accept xcc fcc 2 else shrink 2

/-- The Nelder–Mead loop on the simplex `(V, fv)` after `k` iterations and `evals` calls of `f`,
with
`fuel = maxIter - k` iterations left (structural recursion on `fuel`). Each pass: if the diameter
`nmDiameter V ≤ cfg.xtol` and the spread `nmSpread fv ≤ cfg.ftol`, stop with `.converged`; else if
`fuel = 0`, stop with `.maxIter`; else take an iteration (`nmStep`). The result is the best vertex
and its value. -/
def nmLoop (f : R^[I] → R) (cfg : Config R) :
    ℕ → ℕ → ℕ → R^[(nI + 1) * nI] → R^[nI + 1] → Result R (R^[I])
  | fuel, k, evals, V, fv =>
    let ib := (nmIndices fv).1
    if rle (nmDiameter V) cfg.xtol && rle (nmSpread fv) cfg.ftol then
      { x := (nmRow V ib.1 ib.2).reindex (J := I), f := fv.get ib, status := .converged,
        iterations := k, evals }
    else
      match fuel with
      | 0 => { x := (nmRow V ib.1 ib.2).reindex (J := I), f := fv.get ib, status := .maxIter,
               iterations := k, evals }
      | fuel + 1 =>
        let p := nmStep f V fv
        nmLoop f cfg fuel (k + 1) (evals + p.2.2) p.1 p.2.1

/-- Nelder–Mead simplex method (derivative-free). Implements `Optim.nelderMead`; its docstring is
the contract.

The initial simplex has the `nI + 1` vertices `x0` and `x0 + step • eₖ` for each coordinate `k`,
and `f` is evaluated at each (`nI + 1` calls). The coefficients are the standard ones (Lagarias et
al. 1998, SciPy's non-adaptive variant): reflection `1`, expansion `2`, contraction `1/2` (outside
and inside), shrink `1/2` (`nmStep`). Each pass first tests the simplex: if its diameter in the max
norm, `maxₖ (maxᵢ vᵢ[k] - minᵢ vᵢ[k])`, is `≤ cfg.xtol` and the spread of the values,
`maxᵢ f vᵢ - minᵢ f vᵢ`, is `≤ cfg.ftol` (literal `≤`), it stops with `.converged`; else if no
iteration is left (`iterations = cfg.maxIter`) it stops with `.maxIter`; else it takes one
Nelder–Mead iteration. `cfg.gtol` is unused. The result is the best vertex and its value;
`iterations` counts Nelder–Mead iterations and `evals` counts all calls of `f`: `nI + 1` initially,
`1` or `2` per iteration, and `nI` more on a shrink. The work per pass is `O(n²)` (the diameter and
the centroid) besides the evaluations. The default tolerances are SciPy's `xatol = fatol = 1e-4`.
Comparisons go only through `rle`/`rlt`. -/
def nelderMead (f : R^[I] → R) (x0 : R^[I]) (step : R := 0.1)
    (cfg : Config R := { xtol := 1e-4, ftol := 1e-4 }) :
    Result R (R^[I]) :=
  let x0f : R^[nI] := x0.reindex (J := Fin nI)
  let V : R^[(nI + 1) * nI] := Id.run do
    let mut V : R^[(nI + 1) * nI] := 0
    for_all_fast hi : i in 0...(nI + 1) do
      have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
      if h0 : i = 0 then V := nmSetRow V i hi' x0f
      else
        have hk : i - 1 < nI := by omega
        V := nmSetRow V i hi'
          (x0f.set ⟨i - 1, hk⟩ (x0f.get ⟨i - 1, hk⟩ + step))
    return V
  let fv : R^[nI + 1] := Id.run do
    let mut fv : R^[nI + 1] := 0
    for_all_fast hi : i in 0...(nI + 1) do
      have hi' : i < nI + 1 := (Std.Rco.mem_iff.mp hi).2
      fv := fv.set ⟨i, hi'⟩ (f ((nmRow V i hi').reindex (J := I)))
    return fv
  nmLoop f cfg cfg.maxIter 0 (nI + 1) V fv

end SciLeanReborn.Impl.Optim
