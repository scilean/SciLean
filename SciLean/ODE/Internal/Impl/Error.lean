/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.ODE.Internal.Impl.Step
public import SciLean.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: the error estimate of a step and the error norm

`stepError` is the local error estimate of a step: the embedded pair of the tableau when it has
one, step doubling otherwise. `wrmsNorm` is the weighted RMS norm that the step size controller
compares with `1`, the loop of `ErrorNorm.wrms`. The contracts are the docstrings of `ODE.stepError`
and `ErrorNorm.wrms`.

-- GAP(N8): NumLean's kernel maps (`Tensor.zipWith`, `Tensor.mapSum`) take tensors and at most
two operands, while `wrmsNorm` reads three states of a general `X`; it is one fused loop over their
flat components (`HasFlatRepr.getComp`), with no allocation.
-/

@[expose] public section

namespace SciLean.Impl.ODE

open NumLean
open SciLean.ODE (Tableau Method)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- The embedded error estimate `h • ∑ᵢ (bᵢ − b̂ᵢ) • kᵢ` of the tableau `tab` with embedded
weights `bHat`, for an in-place right-hand side `f t x dx`: the stages (`stages`) and then
`combine` of the weights `b − b̂` onto `0`. The buffers (one per stage and one scratch, reused for
the result) are allocated once, by this call. -/
def stepErrorEmbedded [CopyInto X] {s : ℕ} (tab : Tableau R s) (bHat : R^[s])
    (f : R → X → X → X) (t h : R) (x : X) : X :=
  let (ks, arg) := stages tab f t h x 0 (Vector.replicate s (0 : X)) (0 : X)
  combine (tab.b - bHat) h ks (0 : X) arg

/-- The step doubling estimate `(2ᵖ / (2ᵖ − 1)) • (two steps of h/2 − one step of h)` of order `p`
for `method`, with the two half steps from `x` and the full step as in `step`. -/
def stepErrorDoubling (method : Method R) (f : R → X → X) (t h : R) (x : X) :
    X :=
  let p2 : R := (((2 : ℕ) ^ method.order : ℕ) : R)
  let half : R := h / 2
  let twoHalves := step method f (t + half) half (step method f t half x)
  let full := step method f t h x
  (p2 / (p2 - 1)) • Axpy.axpy (-1 : R) full twoHalves

/-- Local error estimate of `step method f t h x`: the implementation of `ODE.stepError`, whose
docstring is the contract. With an embedded solution (`bHat` of the tableau) it is
`stepErrorEmbedded`, otherwise `stepErrorDoubling`.

Local error estimate of `step method f t h x`, `p = method.order`. With an embedded solution
(`bHat` of the tableau: `heunEuler`, `dopri5`, `tsit5`, a `custom` tableau with `bHat`) it is
`h • ∑ᵢ (bᵢ - b̂ᵢ) • kᵢ`, which assumes embedded order `p - 1`. Without (`euler`, `midpoint`,
`heun`, `ralston`, `rk4`, a `custom` tableau without `bHat`) it is step doubling,
`2ᵖ/(2ᵖ − 1) · (two steps of h/2 − one step of h)`, `16/15` for `rk4` (extrapolation: the error of
the one full step, which is the accepted state `step`; the two half steps only measure it). -/
def stepError (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  match method.tableau.bHat with
  | some bHat =>
    letI : CopyInto X := CopyInto.byValue X
    stepErrorEmbedded method.tableau bHat (fun t x _ => f t x) t h x
  | none => stepErrorDoubling method f t h x

/-- Component-wise weighted RMS norm of the error `e` of a step from `x` to `xNew`: the
implementation of `ErrorNorm.wrms`, whose docstring is the contract (`0` for `n = 0`). One pass
over the `n` flat components, accumulating `(eᵢ / (atol + rtol * max |xᵢ| |xNewᵢ|))²`. -/
def wrmsNorm {X : Type} {n : ℕ} [HasFlatRepr X Rs n] (rtol atol : R) (x xNew e : X) : R :=
  Id.run do
    if n = 0 then return 0
    let mut acc : R := 0
    for_all_fast hi : i in 0...n do
      have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
      let big : R := ROps.max (ROps.abs (HasFlatRepr.getComp (Ks := Rs) x i hi'))
        (ROps.abs (HasFlatRepr.getComp (Ks := Rs) xNew i hi'))
      let d : R := HasFlatRepr.getComp (Ks := Rs) e i hi' / (atol + rtol * big)
      acc := acc + d ^ 2
    return ROps.sqrt (acc / (n : R))

end SciLean.Impl.ODE
