import SciLeanReborn

/-!
# Generalization review skeleton

The generalized public API of SciLeanReborn under review (generalization plan, Phase 1; owner's
decision (b), 2026-10-21): one section per area, with `sorry` bodies. The library keeps its working,
proved `R^[I]` entry points. Phases 2–6 replace each library entry point in place with the reviewed
signature (no twins) and delete its section from this module.

## Binder conventions

From NumLean's `Interfaces/Algebra/README.md` ("Vector spaces"); one mixin per operation used, no
bundle:
* ODE: `{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]`;
* Krylov: `{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`.

## The three classes of entry points

1. General `X`: only the mixins above (Quadrature values, ODE states, Krylov vectors).
2. `X` with `HasFlatRepr X Ks n`: needs flat storage (`Y^[n]` tables of interpolation and
   `solveTridiagonal`, the component-wise WRMS error norm, finite-difference Jacobians).
3. Stays `R^[I]`: genuinely coordinate-based (dense matrices, root finding in `R^[n]`, …).

## Map of the sections that later steps fill

* `Instances` and `Values` (this step; `Values` is generalized in the library by phase-1/s1, Phase 3
  does its Spec and tests);
* `LinearAlgebra` (Phase 2), `Values` Spec (Phase 3), `ODE` (Phase 4);
* `ODE.Implicit`, `RootFinding`, `FinDiff` (Phase 5), `Optim` (Phase 6).
-/

namespace SciLeanReborn.Skeleton

open NumLean

noncomputable section Instances

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-! ### `Float^[I]`, `Float^[I] × Float^[J]`, `Float^[I, J]` -/

example : AddGroupOps (Float^[I]) := inferInstance
example : SMul Float (Float^[I]) := inferInstance
example : Axpy Float (Float^[I]) := inferInstance
example : Inner Float (Float^[I]) := inferInstance
example : RNorm (Float^[I]) Float := inferInstance

example : AddGroupOps (Float^[I] × Float^[J]) := inferInstance
example : SMul Float (Float^[I] × Float^[J]) := inferInstance
example : Axpy Float (Float^[I] × Float^[J]) := inferInstance
example : Inner Float (Float^[I] × Float^[J]) := inferInstance
example : RNorm (Float^[I] × Float^[J]) Float := inferInstance

example : AddGroupOps (Float^[I, J]) := inferInstance
example : SMul Float (Float^[I, J]) := inferInstance
example : Axpy Float (Float^[I, J]) := inferInstance
example : Inner Float (Float^[I, J]) := inferInstance
example : RNorm (Float^[I, J]) Float := inferInstance

/-! ### `Complex64^[I]` over `Float` and over `Complex64` -/

example : AddGroupOps (Complex64^[I]) := inferInstance
example : SMul Float (Complex64^[I]) := inferInstance
example : Axpy Float (Complex64^[I]) := inferInstance
example : Inner Float (Complex64^[I]) := inferInstance
example : RNorm (Complex64^[I]) Float := inferInstance

example : RCOps Float Complex64 := inferInstance
example : SMul Complex64 (Complex64^[I]) := inferInstance
example : Axpy Complex64 (Complex64^[I]) := inferInstance
example : Inner Complex64 (Complex64^[I]) := inferInstance

/-! ### At `ℝ` -/

example : AddGroupOps (ℝ^[I]) := inferInstance
example : SMul ℝ (ℝ^[I]) := inferInstance
example : Axpy ℝ (ℝ^[I]) := inferInstance
example : Inner ℝ (ℝ^[I]) := inferInstance
example : RNorm (ℝ^[I]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I] × ℝ^[J]) := inferInstance
example : SMul ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Axpy ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : Inner ℝ (ℝ^[I] × ℝ^[J]) := inferInstance
example : RNorm (ℝ^[I] × ℝ^[J]) ℝ := inferInstance

example : AddGroupOps (ℝ^[I, J]) := inferInstance
example : SMul ℝ (ℝ^[I, J]) := inferInstance
example : Axpy ℝ (ℝ^[I, J]) := inferInstance
example : Inner ℝ (ℝ^[I, J]) := inferInstance
example : RNorm (ℝ^[I, J]) ℝ := inferInstance

example : AddGroupOps (ℂ^[I]) := inferInstance
example : SMul ℝ (ℂ^[I]) := inferInstance
example : RNorm (ℂ^[I]) ℝ := inferInstance
example : Inner ℂ (ℂ^[I]) := inferInstance
-- NumLean deliberately has no `Inner ℝ (ℂ^[I])` (the real part of the Hermitian inner product is
-- not a `Inner` mixin of the complex tensor), and no `Axpy ℝ (ℂ^[I])`: both fail to synthesize
-- as of NumLean 2be7e9c. Real-scalar algorithms on complex vectors go through `Complex64^[I]` over
-- `Float` (where `Axpy Float` and `Inner Float` exist) or through `Inner ℂ`.

/-! ### Flat representations

`HasFlatRepr` resolves at every type below except the complex tensors. `HasDefaultFlatRepr`
(needed for `Y^[n]` storage of the values) is missing, as of NumLean 2be7e9c, at
* `Float^[I] × Float^[J]` over `Buffer Float` and `ℝ^[I] × ℝ^[J]` over `Array ℝ` (no product
  instance; the `HasFlatRepr` of the product exists),
* `Complex64^[I]`, `Complex64` over `Buffer Float`, `ℂ^[I]` over `Array ℝ` (no `HasFlatRepr` either).
Consequence: tables `Y^[n]` (interpolation, `solveTridiagonal`) exist for `Y := Float`,
`Float^[J]`, `Float^[I, J]` and the real analogues only. -/

example : ∃ n, Nonempty (HasFlatRepr (Float^[I]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I] × Float^[J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (Float^[I, J]) (Buffer Float) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩
example : ∃ n, Nonempty (HasFlatRepr (ℝ^[I, J]) (Array ℝ) n) := ⟨_, ⟨inferInstance⟩⟩

example : HasDefaultFlatRepr (Float^[I]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (Float^[I, J]) (Buffer Float) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I]) (Array ℝ) := inferInstance
example : HasDefaultFlatRepr (ℝ^[I, J]) (Array ℝ) := inferInstance

-- Missing (the checks are commented out; each fails to synthesize):
-- example : HasDefaultFlatRepr (Float^[I] × Float^[J]) (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (ℝ^[I] × ℝ^[J]) (Array ℝ) := inferInstance
-- example : HasDefaultFlatRepr Complex64 (Buffer Float) := inferInstance
-- example : HasDefaultFlatRepr (Complex64^[I]) (Buffer Float) := inferInstance
-- example : HasFlatRepr (Complex64^[I]) (Buffer Float) _ := inferInstance
-- example : HasFlatRepr (ℂ^[I]) (Array ℝ) _ := inferInstance

end Instances

section Values

open SciLeanReborn

variable {J : Type} {nJ : ℕ} [IndexType J nJ] {I : Type} {nI : ℕ} [IndexType I nI]

/-! `Quad.Rule.apply` and `Quad.integrate` take values in any `[AddGroupOps Y] [SMul R Y]`
(`[RNorm Y R]` for `integrate`). -/

example : Float → Float := fun a => Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3)
  (fun x : Float => x) a 1
example (f : Float → Float^[J]) : Float^[J] := Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3) f 0 1
example (f : Float → Float^[I] × Float^[J]) : Float^[I] × Float^[J] :=
  Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3) f 0 1
example (f : Float → Complex64^[J]) : Complex64^[J] :=
  Quad.Rule.apply (Quad.Rule.simpson : Quad.Rule Float 3) f 0 1

example : Quad.Result Float Float := Quad.integrate (fun x : Float => x) 0 1
example (f : Float → Float^[J]) : Quad.Result Float (Float^[J]) := Quad.integrate f 0 1
example (f : Float → Float^[I] × Float^[J]) : Quad.Result Float (Float^[I] × Float^[J]) :=
  Quad.integrate f 0 1
example (f : Float → Complex64^[J]) : Quad.Result Float (Complex64^[J]) := Quad.integrate f 0 1

/-! Interpolation and `solveTridiagonal` take `Y^[n]` tables, so they need `HasDefaultFlatRepr Y`
and `HasFlatRepr Y`. They elaborate for `Y := Float`, `Float^[J]` and `Float^[I, J]`. They do not
elaborate for `Float^[I] × Float^[J]` and `Complex64^[J]`: NumLean has no `HasDefaultFlatRepr` there
(see `Instances`). Generalizing past these needs a NumLean instance (or Phase 3 dropping the table
type for an `Array Y`-valued variant); recorded for the review. -/

example (xs : Float^[3]) (ys : Float^[3]) : Float :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
example (xs : Float^[3]) (ys : (Float^[J])^[3]) : Float^[J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
example (xs : Float^[3]) (ys : (Float^[I, J])^[3]) : Float^[I, J] :=
  (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5

example (l d u : Float^[3]) (b : Float^[3]) : Option (Float^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
example (l d u : Float^[3]) (b : (Float^[J])^[3]) : Option ((Float^[J])^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b
example (l d u : Float^[3]) (b : (Float^[I, J])^[3]) : Option ((Float^[I, J])^[3]) :=
  LinearAlgebra.solveTridiagonal l d u b

-- Missing: `Y := Float^[I] × Float^[J]` and `Y := Complex64^[J]`, no `HasDefaultFlatRepr Y`.
-- example (xs : Float^[3]) (ys : (Float^[I] × Float^[J])^[3]) :=
--   (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5
-- example (xs : Float^[3]) (ys : (Complex64^[J])^[3]) :=
--   (Interp.interp1D (Interp.Method.linear) xs ys).eval 0.5

end Values

end SciLeanReborn.Skeleton
