module

public import SciLeanReborn.ODE.Internal.Impl.Step
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# ODE: the error estimate of a step and the error norm

`stepError` is the local error estimate of a step: the embedded pair of the tableau when it has
one, step doubling otherwise. `errorNorm` is the weighted RMS norm that the step size controller
compares with `1`. The contracts are the docstrings of `ODE.stepError` and `ODE.errorNorm`.

-- GAP(N8): NumLean has no `Tensor.map`/`zipWith`/reductions, so `errorNorm` is one loop over the
flat copy of the three vectors (`reindex` to `R^[nI]`, no copy).
-/

@[expose] public section

namespace SciLeanReborn.Impl.ODE

open NumLean
open SciLeanReborn.ODE (Tableau Method Config)
open SciLeanReborn.Impl.LinearAlgebra (rabs rmax)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- The embedded error estimate `h • ∑ᵢ (bᵢ − b̂ᵢ) • kᵢ` of the tableau `tab` with embedded
weights `bHat`, for an in-place right-hand side `f t x dx`: the stages (`stages`) and then
`combine` of the weights `b − b̂` onto `0`. The buffers (one per stage and one scratch, reused for
the result) are allocated once, by this call. -/
def stepErrorEmbedded {s : ℕ} (tab : Tableau R s) (bHat : R^[s])
    (f : R → R^[I] → R^[I] → R^[I]) (t h : R) (x : R^[I]) : R^[I] :=
  let (ks, arg) := stages tab f t h x 0 (Vector.replicate s (0 : R^[I])) (0 : R^[I])
  combine (tab.b - bHat) h ks (0 : R^[I]) arg

/-- The step doubling estimate `(2ᵖ / (2ᵖ − 1)) • (two steps of h/2 − one step of h)` of order `p`
for `method`, with the two half steps from `x` and the full step as in `step`. -/
def stepErrorDoubling (method : Method R) (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I]) :
    R^[I] :=
  let p2 : R := (((2 : ℕ) ^ method.order : ℕ) : R)
  let half : R := h / 2
  let twoHalves := step method f (t + half) half (step method f t half x)
  let full := step method f t h x
  (p2 / (p2 - 1)) • Axpy.axpy (-1 : R) full twoHalves

/-- Local error estimate of `step method f t h x`: the implementation of `ODE.stepError`, whose
docstring is the contract. With an embedded solution (`bHat` of the tableau) it is
`stepErrorEmbedded`, otherwise `stepErrorDoubling`. -/
def stepError (method : Method R) (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I]) : R^[I] :=
  match method.tableau.bHat with
  | some bHat => stepErrorEmbedded method.tableau bHat (fun t x _ => f t x) t h x
  | none => stepErrorDoubling method f t h x

/-- Weighted RMS norm of the error `err` of a step from `x` to `x'`: the implementation of
`ODE.errorNorm`, whose docstring is the contract (`0` for `nI = 0`). One pass over the flat
components, accumulating `(errᵢ / (atol + rtol * max |xᵢ| |x'ᵢ|))²`. -/
def errorNorm (cfg : Config R) (x x' err : R^[I]) : R :=
  if nI = 0 then 0 else
    let xf : R^[nI] := x.reindex (J := Fin nI)
    let x'f : R^[nI] := x'.reindex (J := Fin nI)
    let ef : R^[nI] := err.reindex (J := Fin nI)
    let sumSq : R := Id.run do
      let mut acc : R := 0
      for_all_fast hi : i in 0...nI do
        have hi' : i < nI := (Std.Rco.mem_iff.mp hi).2
        let big : R := rmax (rabs (xf.get ⟨i, hi'⟩)) (rabs (x'f.get ⟨i, hi'⟩))
        let sc : R := cfg.atol + cfg.rtol * big
        let d : R := ef.get ⟨i, hi'⟩ / sc
        acc := acc + d * d
      return acc
    ROps.sqrt (sumSq / (nI : R))

end SciLeanReborn.Impl.ODE
