module

public import SciLeanReborn.ODE.Internal.Impl.Step
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: the error estimate of a step and the error norm

`stepError` is the local error estimate of a step: the embedded pair of the tableau when it has
one, step doubling otherwise. `wrmsNorm` is the weighted RMS norm that the step size controller
compares with `1`, the loop of `ErrorNorm.wrms`. The contracts are the docstrings of `ODE.stepError`
and `ErrorNorm.wrms`.

-- GAP(N8): NumLean has no `Tensor.map`/`zipWith`/reductions, so `wrmsNorm` is one loop over the
flat components of the three states (`HasFlatRepr.getComp`). At `R^[I]` the flat length is
`nI * 1` (GAP(N25)).
-/

@[expose] public section

namespace SciLeanReborn.Impl.ODE

open NumLean
open SciLeanReborn.ODE (Tableau Method)
open SciLeanReborn.Impl.LinearAlgebra (rabs rmax)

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
`stepErrorEmbedded`, otherwise `stepErrorDoubling`. -/
def stepError (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  match method.tableau.bHat with
  | some bHat =>
    letI : CopyInto X := copyByValue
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
      let big : R := rmax (rabs (HasFlatRepr.getComp (Ks := Rs) x i hi'))
        (rabs (HasFlatRepr.getComp (Ks := Rs) xNew i hi'))
      let d : R := HasFlatRepr.getComp (Ks := Rs) e i hi' / (atol + rtol * big)
      acc := acc + d * d
    return ROps.sqrt (acc / (n : R))

end SciLeanReborn.Impl.ODE
