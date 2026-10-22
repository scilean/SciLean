module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Stencils
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# The Jacobian-vector product by a directional difference

The algorithm of `FinDiff.Derivatives.jvpInPlace` (and `jvp`, which is `jvpInPlace` for a pure
`f` with the copy by value), for `f : X → Y` between two vector spaces given by the NumLean
mixins `[AddGroupOps _] [SMul R _] [Axpy R _]`: the directional derivative `D f(x) v` is the
derivative at `0` of `t ↦ f (x + t v)`, so the first-derivative stencil `s` is applied to this
function of one variable, exactly as `Stencil.applyAt` does: `(∑ₗ wₗ f (x + (oₗ h) v)) / h ^
s.derivative`, the sum in the order of the offsets.

**Step.** `h` for `step = some h`; otherwise `machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖) / ‖v‖`
with `‖·‖` the `rnorm` of `X` (`jvpStep`), so that the displacement `h ‖v‖` of the argument is
`machinePrec ^ (1 / (s.order + 1)) · (1 + ‖x‖)`, whatever the length of `v`.

**Zero direction.** If `‖v‖ ≤ 0` (that is `v = 0`) the result is `0` and `f` is not called.

**The value `f x`.** A zero offset reads `fx`: the given `some y`, or else `f x`, evaluated once
before the loop and only if `0` is an offset. So `forward1` costs one evaluation of `f` when `f x`
is known, two otherwise; no other offset is evaluated twice.

**Buffers.** `f` is in place, `f y b` returns `f y` written into `b`. The caller owns the
buffers: `xs` (the shifted point `x + (oₗ h) v`, overwritten at every offset), `fxb` (the
destination of `f x`), `w` (the destination of `f xs`) and `dst` (the accumulator, which is the
result). Nothing is allocated per call but what `f` allocates; the contents of the buffers on
entry do not matter. There is no loop over the entries: the shifted point is
`axpy (oₗ h) v (copyInto x xs)`, and the accumulator starts from the first term, `wₗ • copyInto
term dst`, then adds `axpy wₗ term acc` (never `0 • dst`, which would turn a `NaN` in `dst` into
`NaN`, `GAP(N20)`), and is scaled by `1 / h ^ s.derivative` at the end.
-/

@[expose] public section

namespace SciLeanReborn.Impl.FinDiff.Derivatives

open NumLean
open SciLeanReborn.Impl.LinearAlgebra (rle)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]
variable {Y : Type} [AddGroupOps Y] [SMul R Y] [Axpy R Y]

/-- The copy by value `copyInto x _ = x`, lawful by `rfl`: the pure `jvp` runs `jvpInPlace` with
it, so it needs no `CopyInto` (as `Impl.ODE.copyByValue`; the area does not import ODE). -/
@[instance_reducible] def copyByValue {Z : Type} : CopyInto Z := ⟨fun x _ => x⟩

/-- The step of `jvp`: `h` for `step = some h`, otherwise
`machinePrec ^ (1 / (s.order + 1)) * (1 + nx) / nv` with `nx = ‖x‖` and `nv = ‖v‖`. -/
def jvpStep {k : ℕ} (s : SciLeanReborn.FinDiff.Stencil R k) (step : Option R) (nx nv : R) : R :=
  match step with
  | some h => h
  | none =>
    ROps.pow (RCOps.machinePrec (R := R) (K := R)) (1 / ((s.order + 1 : ℕ) : R)) * (1 + nx) / nv

/-- The shifted point `x + c v`, written into the buffer `xs`: `axpy c v (copyInto x xs)`. -/
@[inline] def jvpShift [CopyInto X] (x v xs : X) (c : R) : X :=
  Axpy.axpy c v (CopyInto.copyInto x xs)

/-- The weighted sum `∑ₗ wₗ tₗ` in the order of the offsets, where `tₗ` is `fx` for a zero offset
and otherwise `f` at `x + (oₗ h) v`, written into the buffer `xs` and evaluated into `w`. The
accumulator starts from the first term, `wₗ • copyInto tₗ acc` (the old contents of `acc` are not
read), and then adds `axpy wₗ tₗ acc`. Returns the three buffers; for `k = 0` the accumulator is
unchanged. -/
def jvpTerms [CopyInto X] [CopyInto Y] {k : ℕ} (f : X → Y → Y) (x v : X)
    (s : SciLeanReborn.FinDiff.Stencil R k) (fx : Y) (h : R) (xs : X) (w acc : Y) :
    X × Y × Y := Id.run do
  let mut xs := xs
  let mut w := w
  let mut acc := acc
  for_all_fast hl : l in 0...k do
    have hl' : l < k := (Std.Rco.mem_iff.mp hl).2
    let o : ℤ := s.offsets[l]'hl'
    let wl : R := s.weights.get ⟨l, hl'⟩
    if o != 0 then
      xs := jvpShift x v xs ((o : R) * h)
      w := f xs w
      acc := if l = 0 then wl • CopyInto.copyInto w acc else Axpy.axpy wl w acc
    else
      acc := if l = 0 then wl • CopyInto.copyInto fx acc else Axpy.axpy wl fx acc
  return (xs, w, acc)

/-- The value `f x` read by a zero offset: the given `some y`, or else `f x` evaluated into `fxb`
if `0` is an offset (otherwise unused, and `fxb` itself). -/
def jvpFx {k : ℕ} (f : X → Y → Y) (x : X) (s : SciLeanReborn.FinDiff.Stencil R k) (fxb : Y)
    (fx : Option Y) : Y :=
  match fx with
  | some y => y
  | none => if s.offsets.toArray.contains 0 then f x fxb else fxb

/-- The finite-difference Jacobian-vector product `D f(x) v` by the stencil `s`, in place: see the
module docstring. -/
def jvpInPlace [RNorm X R] [CopyInto X] [CopyInto Y] {k : ℕ} (f : X → Y → Y) (x v xs : X)
    (fxb w dst : Y) (s : SciLeanReborn.FinDiff.Stencil R k) (step : Option R) (fx : Option Y) :
    Y :=
  let nv : R := RNorm.rnorm v
  if rle nv 0 || decide (k = 0) then 0
  else
    let h : R := jvpStep s step (RNorm.rnorm x) nv
    let (_, _, acc) := jvpTerms f x v s (jvpFx f x s fxb fx) h xs w dst
    (1 / h ^ s.derivative) • acc

/-- The finite-difference Jacobian-vector product `D f(x) v` of a pure `f`: `jvpInPlace` for the
in-place function that ignores its buffer, with the copy by value and throwaway buffers. -/
def jvp [RNorm X R] {k : ℕ} (f : X → Y) (x v : X) (s : SciLeanReborn.FinDiff.Stencil R k)
    (step : Option R) (fx : Option Y) : Y :=
  letI : CopyInto X := copyByValue
  letI : CopyInto Y := copyByValue
  jvpInPlace (fun y _ => f y) x v x 0 0 0 s step fx

end SciLeanReborn.Impl.FinDiff.Derivatives
