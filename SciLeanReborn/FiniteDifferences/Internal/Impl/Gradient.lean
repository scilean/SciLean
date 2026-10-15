module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Derivatives

/-!
# Gradient, Jacobian and Hessian by finite differences

One fixed difference formula per entry, no extrapolation and no error estimate
(`SciPy`'s `approx_fprime`).

**Steps.** The step of the coordinate `i` is `h` for `step = some h`. For `step = none` it is
`autoStep s xᵢ` (`machinePrec ^ (1 / (p + m)) * max 1 |xᵢ|`) for `gradient` and `jacobian`, and
`machinePrec ^ (1 / 4) * max 1 |xᵢ|` for `hessian` (`coordStep`, `hessianStep`).

**Gradient.** Entry `i` is `(∑ₗ wₗ vₗ) / hᵢ ^ s.derivative`, the sum in the order of the offsets
starting from `0`, where `vₗ` is `f` at `x` with the coordinate `i` replaced by
`xᵢ + (oₗ : R) * hᵢ` (the point formula of `Stencil.applyAt`), and `f x` for the offset `0`,
evaluated once before the loop and only if `0` is an offset. One working copy `xw` of `x` per
call: the coordinate is set, `f` is called, and the coordinate is restored (`Tensor.set`).

**Jacobian.** The same points with `f` returning `R^[J]`; column `i` accumulates
`wₗ (f pointₗ)[j]` into the entries `[j, i]` of the flat matrix in the same order and divides by
`hᵢ ^ s.derivative` at the end, so for a one-component `f` it is bitwise the gradient and the
evaluations are those of one gradient.

**Hessian.** The diagonal is `(f (x + hᵢ eᵢ) - 2 f x + f (x - hᵢ eᵢ)) / hᵢ ^ 2`; for `i < j`,
`(f (x + hᵢ eᵢ + hⱼ eⱼ) - f (x + hᵢ eᵢ - hⱼ eⱼ) - f (x - hᵢ eᵢ + hⱼ eⱼ) + f (x - hᵢ eᵢ - hⱼ eⱼ))
/ (4 hᵢ hⱼ)` is computed once and written to `[i, j]` and `[j, i]` (bitwise symmetric). The cost
is `1 + 2 nI²` evaluations: `f x` once, `2` per diagonal entry and `4` per pair.

Matrices are flat row-major `R^[nJ * nI]` (`[j, i]` at `j * nI + i`), reindexed to `R^[J, I]`.

The loops over the offsets and the pairs are named functions, so that the Spec states one
lemma for each: `coordSum` (a gradient entry), `addScaled` and `coordColumn` (a Jacobian column),
`storeColumn`, `diagValue`, `mixedValue` and `hessianRow` (the Hessian).
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff.Derivatives

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The step of a coordinate with value `xi`: `h` for `step = some h`, otherwise
`autoStep s xi`. -/
def coordStep {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (step : Option R) (xi : R) : R :=
  step.getD (autoStep s xi)

/-- The step of a coordinate with value `xi` for the Hessian: `h` for `step = some h`, otherwise
`machinePrec ^ (1 / 4) * max 1 |xi|`. -/
def hessianStep (step : Option R) (xi : R) : R :=
  step.getD (ROps.pow (RCOps.machinePrec (R := R) (K := R)) (1 / (4 : R)) *
    ROps.max 1 (ROps.abs xi))

/-- The flat row-major index `j * nI + i` of the entry `[j, i]` of an `nJ × nI` matrix. -/
@[inline] def flatIdx2 (nJ nI j i : ℕ) (hj : j < nJ) (hi : i < nI) : Fin (nJ * nI) :=
  ⟨j * nI + i, calc
    j * nI + i < j * nI + nI := Nat.add_lt_add_left hi _
    _ = (j + 1) * nI := by rw [Nat.succ_mul]
    _ ≤ nJ * nI := Nat.mul_le_mul_right nI hj⟩

/-- The weighted sum `∑ₗ wₗ vₗ` (before the division by `h ^ s.derivative`) of the coordinate
`ii` with value `xi`: `vₗ` is `fx` for a zero offset, otherwise `f` at the working copy `xw` with
the coordinate set to `xi + oₗ h` (set, call, restore). Returns the working copy, restored, and
the sum. -/
def coordSum {k : ℕ} (f : R^[I] → R) (s : SciLeanReborn.FinDiff.Stencil R k) (fx : R) (ii : I)
    (xi h : R) (xw : R^[I]) : R^[I] × R := Id.run do
  let mut xw := xw
  let mut acc : R := 0
  for_all_fast hl : l in 0...k do
    have hl' : l < k := (Std.Rco.mem_iff.mp hl).2
    let o : ℤ := s.offsets[l]'hl'
    let mut v : R := fx
    if o != 0 then
      xw := xw.set ii (xi + (o : R) * h)
      v := f xw
      xw := xw.set ii xi
    acc := acc + s.weights.get ⟨l, hl'⟩ * v
  return (xw, acc)

/-- `acc[j] + w * v[j]` for every `j`, in place. -/
def addScaled (acc : R^[nJ]) (w : R) (v : R^[J]) : R^[nJ] := Id.run do
  let mut acc := acc
  for_all_fast hj : j in 0...nJ do
    have hj' : j < nJ := (Std.Rco.mem_iff.mp hj).2
    acc := acc.set ⟨j, hj'⟩ (acc.get ⟨j, hj'⟩ + w * v.get (IndexType.fromFin ⟨j, hj'⟩))
  return acc

/-- The sums `∑ₗ wₗ (f pointₗ)[j]`, `j < nJ`, of the coordinate `ii` (the points of `coordSum`),
a flat vector, accumulated offset by offset in the order of `coordSum`. Returns the working copy,
restored, and the vector. -/
def coordColumn {k : ℕ} (f : R^[I] → R^[J]) (s : SciLeanReborn.FinDiff.Stencil R k)
    (fx : R^[J]) (ii : I) (xi h : R) (xw : R^[I]) : R^[I] × R^[nJ] :=
  letI : Inhabited R := ⟨0⟩
  Id.run do
    let mut xw := xw
    let mut acc : R^[nJ] := 0
    for_all_fast hl : l in 0...k do
      have hl' : l < k := (Std.Rco.mem_iff.mp hl).2
      let o : ℤ := s.offsets[l]'hl'
      let mut v : R^[J] := fx
      if o != 0 then
        xw := xw.set ii (xi + (o : R) * h)
        v := f xw
        xw := xw.set ii xi
      acc := addScaled acc (s.weights.get ⟨l, hl'⟩) v
    return (xw, acc)

/-- Writes the column `i` of the flat `nJ × nI` matrix `a`: `col[j] / hm`. -/
def storeColumn (a : R^[nJ * nI]) (i : ℕ) (hi : i < nI) (col : R^[nJ]) (hm : R) :
    R^[nJ * nI] := Id.run do
  let mut a := a
  for_all_fast hj : j in 0...nJ do
    have hj' : j < nJ := (Std.Rco.mem_iff.mp hj).2
    a := a.set (flatIdx2 nJ nI j i hj' hi) (col.get ⟨j, hj'⟩ / hm)
  return a

/-- The gradient of `f : R^[I] → R` at `x` by the stencil `s`: see the module docstring. -/
def gradient {k : ℕ} (f : R^[I] → R) (x : R^[I]) (s : SciLeanReborn.FinDiff.Stencil R k)
    (step : Option R) : R^[I] :=
  letI : Inhabited R := ⟨0⟩
  let hasZero : Bool := s.offsets.toArray.contains 0
  let fx : R := if hasZero then f x else 0
  let g : R^[nI] := Id.run do
    let mut xw : R^[I] := x
    let mut g : R^[nI] := 0
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      let ii : I := IndexType.fromFin ⟨i, hi'⟩
      let xi : R := x.get ii
      let h : R := coordStep s step xi
      let (xw', acc) := coordSum f s fx ii xi h xw
      xw := xw'
      g := g.set ⟨i, hi'⟩ (acc / h ^ s.derivative)
    return g
  g.reindex (J := I)

/-- The Jacobian of `f : R^[I] → R^[J]` at `x` by the stencil `s`: see the module docstring. -/
def jacobian {k : ℕ} (f : R^[I] → R^[J]) (x : R^[I]) (s : SciLeanReborn.FinDiff.Stencil R k)
    (step : Option R) : R^[J, I] :=
  letI : Inhabited R := ⟨0⟩
  let hasZero : Bool := s.offsets.toArray.contains 0
  let fx : R^[J] := if hasZero then f x else 0
  let a : R^[nJ * nI] := Id.run do
    let mut xw : R^[I] := x
    let mut a : R^[nJ * nI] := 0
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      let ii : I := IndexType.fromFin ⟨i, hi'⟩
      let xi : R := x.get ii
      let h : R := coordStep s step xi
      let (xw', col) := coordColumn f s fx ii xi h xw
      xw := xw'
      a := storeColumn a i hi' col (h ^ s.derivative)
    return a
  a.reindex (J := J × I)

/-- The second difference `(f (x + hᵢ eᵢ) - 2 f x + f (x - hᵢ eᵢ)) / hᵢ ^ 2` of the coordinate
`ii` with value `xi` (working copy `xw`, restored). -/
def diagValue (f : R^[I] → R) (fx : R) (ii : I) (xi hi : R) (xw : R^[I]) : R^[I] × R :=
  let xw : R^[I] := xw.set ii (xi + hi)
  let fp : R := f xw
  let xw : R^[I] := xw.set ii (xi - hi)
  let fm : R := f xw
  let xw : R^[I] := xw.set ii xi
  (xw, (fp - 2 * fx + fm) / hi ^ 2)

/-- The mixed difference `(f (++) - f (+-) - f (-+) + f (--)) / (4 hᵢ hⱼ)` of the coordinates
`ii` and `jj` (values `xi`, `xj`, steps `hi`, `hj`) on the working copy `xw`, restored. -/
def mixedValue (f : R^[I] → R) (ii jj : I) (xi xj hi hj : R) (xw : R^[I]) : R^[I] × R :=
  let xw : R^[I] := (xw.set ii (xi + hi)).set jj (xj + hj)
  let fpp : R := f xw
  let xw : R^[I] := xw.set jj (xj - hj)
  let fpm : R := f xw
  let xw : R^[I] := xw.set ii (xi - hi)
  let fmm : R := f xw
  let xw : R^[I] := xw.set jj (xj + hj)
  let fmp : R := f xw
  let xw : R^[I] := (xw.set ii xi).set jj xj
  (xw, (fpp - fpm - fmp + fmm) / (4 * hi * hj))

/-- The off-diagonal entries of the row `i` of the Hessian (`ii` with value `xi` and step `hi`):
for `j > i`, `mixedValue` is written to the flat matrix `a` at `[i, j]` and `[j, i]`. Returns the
working copy, restored, and the matrix. -/
def hessianRow (f : R^[I] → R) (step : Option R) (x : R^[I]) (i : ℕ) (hi : i < nI) (ii : I)
    (xi hi_ : R) (xw : R^[I]) (a : R^[nI * nI]) : R^[I] × R^[nI * nI] := Id.run do
  let mut xw := xw
  let mut a := a
  for_all_fast hj : j in (i + 1)...nI do
    have hj' : j < nI := (Std.Rco.mem_iff.mp hj).2
    let jj : I := IndexType.fromFin ⟨j, hj'⟩
    let xj : R := x.get jj
    let hj_ : R := hessianStep step xj
    let (xw', v) := mixedValue f ii jj xi xj hi_ hj_ xw
    xw := xw'
    a := a.set (flatIdx2 nI nI i j hi hj') v
    a := a.set (flatIdx2 nI nI j i hj' hi) v
  return (xw, a)

/-- The Hessian of `f : R^[I] → R` at `x` by central second differences: see the module
docstring. -/
def hessian (f : R^[I] → R) (x : R^[I]) (step : Option R) : R^[I, I] :=
  letI : Inhabited R := ⟨0⟩
  let fx : R := f x
  let a : R^[nI * nI] := Id.run do
    let mut xw : R^[I] := x
    let mut a : R^[nI * nI] := 0
    for_all_fast hi : i in 0...nI do
      have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
      let ii : I := IndexType.fromFin ⟨i, hi'⟩
      let xi : R := x.get ii
      let hi_ : R := hessianStep step xi
      let (xw', d) := diagValue f fx ii xi hi_ xw
      a := a.set (flatIdx2 nI nI i i hi' hi') d
      let (xw'', a') := hessianRow f step x i hi' ii xi hi_ xw' a
      xw := xw''
      a := a'
    return a
  a.reindex (J := I × I)

end SciLeanReborn.Impl.FinDiff.Derivatives
