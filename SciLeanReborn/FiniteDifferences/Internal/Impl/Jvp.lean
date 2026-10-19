module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# The Jacobian-vector product by a directional difference

The algorithm of `FinDiff.Derivatives.jvpInPlace` (and `jvp`, which is `jvpInPlace` for a pure
`f` with throwaway buffers): the directional derivative `D f(x) v` is the derivative at `0` of
`t ↦ f (x + t v)`, so the first-derivative stencil `s` is applied to this function of one
variable, exactly as `Stencil.applyAt` does: `(∑ₗ wₗ f (x + (oₗ h) v)) / h ^ s.derivative`, the
sum in the order of the offsets starting from `0`.

**Step.** `h` for `step = some h`; otherwise `machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖) / ‖v‖`
with the Euclidean norms (`jvpStep`), so that the displacement `h ‖v‖` of the argument is
`machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖)`, whatever the length of `v`.

**Zero direction.** If `‖v‖ ≤ 0` (that is `v = 0`) the result is `0` and `f` is not called.

**The value `f x`.** A zero offset reads `fx`: the given `some y`, or else `f x`, evaluated once
before the loop and only if `0` is an offset. So `forward1` costs one evaluation of `f` when `f x`
is known, two otherwise; no other offset is evaluated twice.

**Buffers.** `f` is in place, `f y b` returns `f y` written into `b`. The caller owns the
buffers: `xs` (the shifted point `x + (oₗ h) v`, overwritten at every offset), `fxb` (the
destination of `f x`), `w` (the destination of `f xs`) and `dst` (the accumulator, which is the
result). Nothing is allocated per call but what `f` allocates; the contents of the buffers on
entry do not matter. Every vector update is `updateInto`, one pass over the entries.
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff.Derivatives

open NumLean
open SciLeanReborn.Impl.LinearAlgebra (rle)

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-- The in-place update of every entry: `dst[i] ← g i dst[i]`, one pass over the entries. -/
@[inline] def updateInto (g : I → R → R) (dst : R^[I]) : R^[I] := Id.run do
  let mut dst := dst
  for_all_fast hi : i in 0...nI do
    have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
    let ii : I := IndexType.fromFin ⟨i, hi'⟩
    dst := dst.set ii (g ii (dst.get ii))
  return dst

/-- The step of `jvp`: `h` for `step = some h`, otherwise
`machinePrec ^ (1 / (s.order + 1)) * (1 + nx) / nv` with `nx = ‖x‖` and `nv = ‖v‖`. -/
def jvpStep {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (step : Option R) (nx nv : R) : R :=
  match step with
  | some h => h
  | none =>
    ROps.pow (RCOps.machinePrec (R := R) (K := R)) (1 / ((s.order + 1 : ℕ) : R)) * (1 + nx) / nv

/-- The weighted sum `∑ₗ wₗ vₗ` added to `acc`, in the order of the offsets, where `vₗ` is `fx`
for a zero offset and otherwise `f` at `x + (oₗ h) v`, written into the buffer `xs` and evaluated
into `w`. Returns the three buffers. -/
def jvpTerms {k : ℕ} (f : R^[I] → R^[J] → R^[J]) (x v : R^[I])
    (s : SciLeanReborn.FinDiff.Stencil R k) (fx : R^[J]) (h : R) (xs : R^[I]) (w acc : R^[J]) :
    R^[I] × R^[J] × R^[J] := Id.run do
  let mut xs := xs
  let mut w := w
  let mut acc := acc
  for_all_fast hl : l in 0...k do
    have hl' : l < k := (Std.Rco.mem_iff.mp hl).2
    let o : ℤ := s.offsets[l]'hl'
    let wl : R := s.weights.get ⟨l, hl'⟩
    if o != 0 then
      let c : R := (o : R) * h
      xs := updateInto (fun i _ => x.get i + c * v.get i) xs
      w := f xs w
      acc := updateInto (fun j a => a + wl * w.get j) acc
    else
      acc := updateInto (fun j a => a + wl * fx.get j) acc
  return (xs, w, acc)

/-- The value `f x` read by a zero offset: the given `some y`, or else `f x` evaluated into `fxb`
if `0` is an offset (otherwise unused, and `fxb` itself). -/
def jvpFx {k : ℕ} (f : R^[I] → R^[J] → R^[J]) (x : R^[I])
    (s : SciLeanReborn.FinDiff.Stencil R k) (fxb : R^[J]) (fx : Option (R^[J])) : R^[J] :=
  match fx with
  | some y => y
  | none => if s.offsets.toArray.contains 0 then f x fxb else fxb

/-- The finite-difference Jacobian-vector product `D f(x) v` by the stencil `s`, in place: see the
module docstring. -/
def jvpInPlace {k : ℕ} (f : R^[I] → R^[J] → R^[J]) (x v xs : R^[I]) (fxb w dst : R^[J])
    (s : SciLeanReborn.FinDiff.Stencil R k) (step : Option R) (fx : Option (R^[J])) : R^[J] :=
  let nv : R := RNorm.rnorm v
  let acc : R^[J] := updateInto (fun _ _ => 0) dst
  if rle nv 0 then acc
  else
    let h : R := jvpStep s step (RNorm.rnorm x) nv
    let (_, _, acc) := jvpTerms f x v s (jvpFx f x s fxb fx) h xs w acc
    updateInto (fun _ a => a / h ^ s.derivative) acc

/-- The finite-difference Jacobian-vector product `D f(x) v` of a pure `f`: `jvpInPlace` for the
in-place function that ignores its buffer, with throwaway buffers. -/
def jvp {k : ℕ} (f : R^[I] → R^[J]) (x v : R^[I]) (s : SciLeanReborn.FinDiff.Stencil R k)
    (step : Option R) (fx : Option (R^[J])) : R^[J] :=
  letI : Inhabited R := ⟨0⟩
  jvpInPlace (fun y _ => f y) x v x 0 0 0 s step fx

end SciLeanReborn.Impl.FinDiff.Derivatives
