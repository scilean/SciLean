import SciLeanReborn

/-!
# Q1 probe: specifications at a generic `X`

Generalization plan, Phase 1. The owner's answer to Q1 (2026-10-21) fixes the setting:

* the Spec/Theory theorems are stated over a Mathlib normed space,
  `[NormedAddCommGroup X] [NormedSpace ℝ X]`, and `[InnerProductSpace ℝ X]` only where an inner
  product is needed (Krylov, CG/GMRES bounds, gradient methods);
* the Impl is generic in NumLean's mixins (`Interfaces/Algebra/README.md`, "Vector spaces");
* at `R := ℝ` and such an `X`, the NumLean operations come from NumLean's Mathlib→Ops instances;
* a mixin that Mathlib has no instance for (`Axpy ℝ X`, `RNorm X ℝ`, `Inner ℝ X` on a merely normed
  space) is obtained by a hypothesis or a local instance, and reported at the review;
* `ℝ^[I]` must remain an instance of every statement.

This module probes the setting on one Krylov theorem (section `CG`) and states, with code, which
instances the statements use, where they instantiate, and where they do not. Nothing here is
library code: the Impl and the theorems are copies of the shape Phase 2 will give the library.
-/

namespace SciLeanReborn.Probe

open NumLean
open NumLean.Interfaces.Algebra (instAddGroupOpsProd instAxpyProd)
open scoped InnerProductSpace

section CG

section Impl

/-! ## Impl, generic in the Krylov mixins

The binders are the Krylov ones of the skeleton,
`{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`. Nothing more is needed
to elaborate. A definition only takes the section instances it uses: `cgInit` takes
`AddGroupOps X` (for `b - A x₀`) and `Inner K X` (not even `RCOps R K`); `cgIter` takes only
`RCOps R K`, `Axpy K X` and `Inner K X`, because every vector update of an iteration is an
`axpy`. Neither uses `SMul K X`: it is needed only for the laws (`LawfulAxpy`), not for the code. -/

/-- The state of unpreconditioned CG: iterate `x`, residual `r`, direction `p`, `rho = ⟪r, r⟫`. -/
structure CGState (K X : Type) where
  x : X
  r : X
  p : X
  rho : K

variable {R K : Type} [RCOps R K] {X : Type} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]

/-- The initial state: `r₀ = b - A x₀`, `p₀ = r₀`, `rho₀ = ⟪r₀, r₀⟫`. -/
def cgInit (A : X → X) (b x0 : X) : CGState K X :=
  let r := b - A x0
  { x := x0, r := r, p := r, rho := inner K r r }

/-- One unpreconditioned CG iteration: `q = A p`, `α = rho / ⟪p, q⟫`, `x ← x + α p`,
`r ← r - α q`, `rho' = ⟪r, r⟫`, `p ← r + (rho' / rho) p`. -/
def cgIter (A : X → X) (s : CGState K X) : CGState K X :=
  let q := A s.p
  let alpha := s.rho / inner K s.p q
  let x := Axpy.axpy alpha s.p s.x
  let r := Axpy.axpy (-alpha) q s.r
  let rho' := inner K r r
  let p := Axpy.axpy (rho' / s.rho) s.p r
  { x := x, r := r, p := p, rho := rho' }

end Impl

/-! ## Spec at a Mathlib inner product space

`K := ℝ`, `X` a real `InnerProductSpace`. Mathlib has no `Axpy`, so `[Axpy ℝ X]` is a hypothesis
and `[LawfulAxpy ℝ X]` says that it computes `a • x + y` (with Mathlib's `•` and `+`). -/

section CGMathlib

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]

omit [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- The initial state satisfies the CG invariant of `cgIter_spec`. -/
theorem cgInit_spec (A : X →L[ℝ] X) (b x0 : X) :
    (cgInit (K := ℝ) A b x0).r = b - A (cgInit (K := ℝ) A b x0).x ∧
      (cgInit (K := ℝ) A b x0).rho =
        ⟪(cgInit (K := ℝ) A b x0).r, (cgInit (K := ℝ) A b x0).r⟫_ℝ ∧
      ⟪(cgInit (K := ℝ) A b x0).r, (cgInit (K := ℝ) A b x0).p⟫_ℝ = (cgInit (K := ℝ) A b x0).rho :=
  ⟨rfl, rfl, rfl⟩

/-- One CG iteration for a self-adjoint `A`, from a state with `r = b - A x`, `rho = ⟪r, r⟫`,
`⟪r, p⟫ = rho` and `⟪p, A p⟫ ≠ 0`: the new state satisfies the same invariant
(`r' = b - A x'`, `rho' = ⟪r', r'⟫`, `⟪r', p'⟫ = rho'`), the new residual is orthogonal to the old
direction, and the step is the exact line search of the energy `E y = ½ ⟪y, A y⟫ - ⟪b, y⟫`:
`E x' = E x - ⟪r, r⟫² / (2 ⟪p, A p⟫)`. -/
theorem cgIter_spec (A : X →L[ℝ] X) (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : X)
    (s : CGState ℝ X) (hr : s.r = b - A s.x) (hrho : s.rho = ⟪s.r, s.r⟫_ℝ)
    (hrp : ⟪s.r, s.p⟫_ℝ = s.rho) (hpAp : ⟪s.p, A s.p⟫_ℝ ≠ 0) :
    (cgIter A s).r = b - A (cgIter A s).x ∧ ⟪(cgIter A s).r, s.p⟫_ℝ = 0 ∧
      (cgIter A s).rho = ⟪(cgIter A s).r, (cgIter A s).r⟫_ℝ ∧
      ⟪(cgIter A s).r, (cgIter A s).p⟫_ℝ = (cgIter A s).rho ∧
      (1 / 2 * ⟪(cgIter A s).x, A (cgIter A s).x⟫_ℝ - ⟪b, (cgIter A s).x⟫_ℝ) =
        (1 / 2 * ⟪s.x, A s.x⟫_ℝ - ⟪b, s.x⟫_ℝ) - ⟪s.r, s.r⟫_ℝ ^ 2 / (2 * ⟪s.p, A s.p⟫_ℝ) := by
  have horth : ⟪(cgIter A s).r, s.p⟫_ℝ = 0 := by
    simp only [cgIter, LawfulAxpy.axpy_eq, inner_add_left, inner_smul_left, hrp]
    rw [real_inner_comm s.p (A s.p), conj_trivial, neg_mul, div_mul_cancel₀ _ hpAp,
      neg_add_cancel]
  refine ⟨?_, horth, rfl, ?_, ?_⟩
  · simp only [cgIter, LawfulAxpy.axpy_eq, hr, map_add, map_smul, neg_smul]
    abel
  · have hp : (cgIter A s).p = ((cgIter A s).rho / s.rho) • s.p + (cgIter A s).r := by
      simp only [cgIter, LawfulAxpy.axpy_eq]
    rw [hp, inner_add_right, inner_smul_right, horth, mul_zero, zero_add]
    rfl
  · have hb : ⟪b, s.p⟫_ℝ = s.rho + ⟪s.p, A s.x⟫_ℝ := by
      rw [← hrp, hr, inner_sub_left, real_inner_comm (A s.x)]
      ring
    have hxp : ⟪s.x, A s.p⟫_ℝ = ⟪s.p, A s.x⟫_ℝ := by rw [← hA, real_inner_comm]
    simp only [cgIter, LawfulAxpy.axpy_eq, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, conj_trivial, hb, hxp, ← hrho]
    field_simp
    ring

/-! ### What each mixin of the statements resolves to

* `RCOps ℝ ℝ`: `ROps.toRCOps` of `instRealModelOpsReal` (NumLean's model of `ℝ`). Its `/`, `*`,
  `-` (negation) are Mathlib's at instance transparency (checked below), which is why `ring`,
  `field_simp` and `div_mul_cancel₀` apply to `alpha` and `rho' / rho`.
* `AddGroupOps X` (in `cgInit`): the Mathlib→Ops bridge
  `instNormedAddGroupOpsOfNormedAddCommGroup` (priority 50); its `-` is Mathlib's.
* `SMul ℝ X`: Mathlib's, from `InnerProductSpace ℝ X` (used only by `LawfulAxpy`).
* `Inner ℝ X`: `InnerProductSpace.toInner`, Mathlib's.
* `Axpy ℝ X`, `LawfulAxpy ℝ X`: the hypotheses (Mathlib has no `Axpy`; NumLean has no global
  default, `Axpy.ofSMulAdd` is an opt-in `def`). -/

example : (inferInstance : RCOps ℝ ℝ) = @ROps.toRCOps ℝ instRealModelOpsReal.toROps := by
  with_reducible_and_instances rfl
example : (RCOps.toNormedFieldOps (R := ℝ) (K := ℝ)).toDiv = (DivInvMonoid.toDiv : Div ℝ) := by
  with_reducible_and_instances rfl
example : (RCOps.toNormedFieldOps (R := ℝ) (K := ℝ)).toMul = (Real.instMul : Mul ℝ) := by
  with_reducible_and_instances rfl
example : (RCOps.toNormedFieldOps (R := ℝ) (K := ℝ)).toNeg = (Real.instNeg : Neg ℝ) := by
  with_reducible_and_instances rfl

example : (inferInstance : AddGroupOps X) =
    (instNormedAddGroupOpsOfNormedAddCommGroup (E := X)).toAddGroupOps := by
  with_reducible_and_instances rfl
example : (inferInstance : AddGroupOps X).toSub = SubNegMonoid.toSub := by
  with_reducible_and_instances rfl
example : (inferInstance : SMul ℝ X) =
    (InnerProductSpace.toNormedSpace.toModule : Module ℝ X).toDistribMulAction.toMulAction.toSMul :=
  by with_reducible_and_instances rfl
example : (inferInstance : Inner ℝ X) = InnerProductSpace.toInner := by
  with_reducible_and_instances rfl

end CGMathlib

/-! ## (a) Instance at `ℝ^[I]`

`ℝ^[I]` carries Mathlib's `NormedAddCommGroup`/`InnerProductSpace ℝ`
(`Tensor.instNormedAddCommGroup`, `Tensor.instInnerProductSpaceRCLike`, built from the tensor
operations), so `cgIter_spec` applies. The `cgIter` of the examples is elaborated at `ℝ^[I]` with
the default instances, i.e. the call the library makes (`Tensor.instAxpy`,
`Tensor.instInnerTensor`, `Tensor.instAddGroupOps`), and the generic theorem covers it: the
instances the theorem picks through Mathlib are the tensor ones at instance transparency (round
trips below). -/

section CGTensor

variable {I : Type} {nI : ℕ} [IndexType I nI]

example : (inferInstance : Axpy ℝ (ℝ^[I])) = Tensor.instAxpy := by
  with_reducible_and_instances rfl
example : (inferInstance : Inner ℝ (ℝ^[I])) = Tensor.instInnerTensor := by
  with_reducible_and_instances rfl
example : (inferInstance : AddGroupOps (ℝ^[I])) = Tensor.instAddGroupOps := by
  with_reducible_and_instances rfl

/-! Round trips: the Mathlib-derived `AddGroupOps`, `Inner`, `SMul` and `Sub` against the tensor
ones. -/

example : (instNormedAddGroupOpsOfNormedAddCommGroup (E := ℝ^[I])).toAddGroupOps =
    Tensor.instAddGroupOps := by
  with_reducible_and_instances rfl
example : (InnerProductSpace.toInner : Inner ℝ (ℝ^[I])) = Tensor.instInnerTensor := by
  with_reducible_and_instances rfl
example :
    (InnerProductSpace.toNormedSpace.toModule :
      Module ℝ (ℝ^[I])).toDistribMulAction.toMulAction.toSMul = Tensor.instSMul := by
  with_reducible_and_instances rfl
example : (SubNegMonoid.toSub : Sub (ℝ^[I])) = Tensor.instAddGroupOps.toSub := by
  with_reducible_and_instances rfl

example (A : ℝ^[I] →L[ℝ] ℝ^[I]) (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : ℝ^[I])
    (s : CGState ℝ (ℝ^[I])) (hr : s.r = b - A s.x) (hrho : s.rho = ⟪s.r, s.r⟫_ℝ)
    (hrp : ⟪s.r, s.p⟫_ℝ = s.rho) (hpAp : ⟪s.p, A s.p⟫_ℝ ≠ 0) :
    (cgIter A s).r = b - A (cgIter A s).x ∧ ⟪(cgIter A s).r, s.p⟫_ℝ = 0 ∧
      (cgIter A s).rho = ⟪(cgIter A s).r, (cgIter A s).r⟫_ℝ ∧
      ⟪(cgIter A s).r, (cgIter A s).p⟫_ℝ = (cgIter A s).rho ∧
      (1 / 2 * ⟪(cgIter A s).x, A (cgIter A s).x⟫_ℝ - ⟪b, (cgIter A s).x⟫_ℝ) =
        (1 / 2 * ⟪s.x, A s.x⟫_ℝ - ⟪b, s.x⟫_ℝ) - ⟪s.r, s.r⟫_ℝ ^ 2 / (2 * ⟪s.p, A s.p⟫_ℝ) :=
  cgIter_spec A hA b s hr hrho hrp hpAp

/-- The same with the library's instances spelled out: `@cgIter` at `Tensor.instAxpy` and
`Tensor.instInnerTensor`, and `@cgInit` at `Tensor.instAddGroupOps`. -/
example (A : ℝ^[I] →L[ℝ] ℝ^[I]) (b x0 : ℝ^[I]) :
    (@cgInit ℝ (ℝ^[I]) Tensor.instAddGroupOps Tensor.instInnerTensor A b x0).r =
      b - A x0 :=
  (cgInit_spec A b x0).1
example (A : ℝ^[I] →L[ℝ] ℝ^[I]) (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : ℝ^[I])
    (s : CGState ℝ (ℝ^[I])) (hr : s.r = b - A s.x) (hrho : s.rho = ⟪s.r, s.r⟫_ℝ)
    (hrp : ⟪s.r, s.p⟫_ℝ = s.rho) (hpAp : ⟪s.p, A s.p⟫_ℝ ≠ 0) :
    (@cgIter ℝ ℝ _ (ℝ^[I]) Tensor.instAxpy Tensor.instInnerTensor A s).r =
      b - A (@cgIter ℝ ℝ _ (ℝ^[I]) Tensor.instAxpy Tensor.instInnerTensor A s).x :=
  (cgIter_spec A hA b s hr hrho hrp hpAp).1

end CGTensor

/-! ## (b) The product `ℝ^[I] × ℝ^[J]`

Mathlib's `E × F` carries the max norm and no inner product, so `cgIter_spec` does not instantiate
at `ℝ^[I] × ℝ^[J]`: -/

section CGProd

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

-- The failure: no `InnerProductSpace ℝ (ℝ^[I] × ℝ^[J])` (the `#synth` fails and its error is
-- dropped; a success would print the instance and fail `#guard_msgs`).
#guard_msgs (drop error) in
#synth InnerProductSpace ℝ (ℝ^[I] × ℝ^[J])

/- So the theorem cannot be applied at the product. Uncommented, the minimal example fails with
`failed to synthesize instance of type class InnerProductSpace ℝ (ℝ^[I] × ℝ^[J])`:

example := cgIter_spec (X := ℝ^[I] × ℝ^[J])

and the full application to a state of the library call, `(cgIter_spec A hA b s hr hrho hrp hpAp).1`
at `A : (ℝ^[I] × ℝ^[J]) →L[ℝ] (ℝ^[I] × ℝ^[J])`, `s : CGState ℝ (ℝ^[I] × ℝ^[J])`, does not even get
to that error: it ends in a `(deterministic) timeout at whnf` (200000 heartbeats) while unifying
the instance arguments. -/

/-! The library call at the product uses NumLean's product instances: -/

example : (inferInstance : Inner ℝ (ℝ^[I] × ℝ^[J])) = instInnerProd := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy ℝ (ℝ^[I] × ℝ^[J])) = instAxpyProd := by
  with_reducible_and_instances rfl
example : (inferInstance : AddGroupOps (ℝ^[I] × ℝ^[J])) = instAddGroupOpsProd := by
  with_reducible_and_instances rfl

end CGProd

/-! ### Route (i): `WithLp 2 (ℝ^[I] × ℝ^[J])`

`WithLp 2 (E × F)` has Mathlib's `InnerProductSpace ℝ` (`WithLp.instProdInnerProductSpace`), so the
statement instantiates there, but only with an `Axpy` supplied by hand (Mathlib has none and NumLean
has no default), and about a different call: `WithLp` is a structure, not the type of the library
call, and its `axpy` is the unfused `a • x + y` of `Axpy.ofSMulAdd`, not `instAxpyProd`. What the
library computes at `E × F` is reached only through a transport lemma (`cgIter_toLp`), one per Impl
function. -/

section CGWithLp

/-- Map the vectors of a CG state. -/
def CGState.map {K X Y : Type} (f : X → Y) (s : CGState K X) : CGState K Y :=
  { x := f s.x, r := f s.r, p := f s.p, rho := s.rho }

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Axpy ℝ E] [LawfulAxpy ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Axpy ℝ F] [LawfulAxpy ℝ F]

/-- Transport of `cgIter` from `E × F` (the library call: `instAxpyProd`, `instInnerProd`) to
`WithLp 2 (E × F)` (Mathlib's inner product, the opt-in `Axpy.ofSMulAdd`). -/
theorem cgIter_toLp (A : E × F → E × F) (s : CGState ℝ (E × F)) :
    @cgIter ℝ ℝ _ (WithLp 2 (E × F)) (Axpy.ofSMulAdd ℝ _) _
        (fun w => WithLp.toLp 2 (A (WithLp.ofLp w))) (s.map (WithLp.toLp 2)) =
      (cgIter A s).map (WithLp.toLp 2) := by
  have := Axpy.lawfulAxpy_ofSMulAdd ℝ (WithLp 2 (E × F))
  simp only [cgIter, CGState.map, LawfulAxpy.axpy_eq, WithLp.ofLp_toLp, WithLp.prod_inner_apply,
    inner_prod_def, WithLp.toLp_add, WithLp.toLp_smul, WithLp.ofLp_add, WithLp.ofLp_smul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

-- No `Axpy` on `WithLp 2 (ℝ^[I] × ℝ^[J])` (checked as above).
#guard_msgs (drop error) in
#synth Axpy ℝ (WithLp 2 (ℝ^[I] × ℝ^[J]))

/-- The statement instantiates at `WithLp 2 (ℝ^[I] × ℝ^[J])` with the opt-in `axpy` as a local
instance. -/
example (A : WithLp 2 (ℝ^[I] × ℝ^[J]) →L[ℝ] WithLp 2 (ℝ^[I] × ℝ^[J]))
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : WithLp 2 (ℝ^[I] × ℝ^[J]))
    (s : CGState ℝ (WithLp 2 (ℝ^[I] × ℝ^[J]))) (hr : s.r = b - A s.x)
    (hrho : s.rho = ⟪s.r, s.r⟫_ℝ) (hrp : ⟪s.r, s.p⟫_ℝ = s.rho) (hpAp : ⟪s.p, A s.p⟫_ℝ ≠ 0) :
    letI : Axpy ℝ (WithLp 2 (ℝ^[I] × ℝ^[J])) := Axpy.ofSMulAdd ℝ _
    (cgIter A s).r = b - A (cgIter A s).x :=
  letI : Axpy ℝ (WithLp 2 (ℝ^[I] × ℝ^[J])) := Axpy.ofSMulAdd ℝ _
  haveI : LawfulAxpy ℝ (WithLp 2 (ℝ^[I] × ℝ^[J])) := Axpy.lawfulAxpy_ofSMulAdd ℝ _
  (cgIter_spec A hA b s hr hrho hrp hpAp).1

/- But `WithLp 2 P` is not `P`: the statement at `WithLp 2 (ℝ^[I] × ℝ^[J])` does not apply to a
state of the library call. Uncommented, this fails with a type mismatch between
`CGState ℝ (ℝ^[I] × ℝ^[J])` and `CGState ℝ (WithLp 2 (ℝ^[I] × ℝ^[J]))` (and between the operators);
the bridge is `cgIter_toLp`, plus `WithLp.prod_inner_apply` to read the inner products back:

example (A : WithLp 2 (ℝ^[I] × ℝ^[J]) →L[ℝ] WithLp 2 (ℝ^[I] × ℝ^[J]))
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : WithLp 2 (ℝ^[I] × ℝ^[J]))
    (s : CGState ℝ (ℝ^[I] × ℝ^[J])) :
    letI : Axpy ℝ (WithLp 2 (ℝ^[I] × ℝ^[J])) := Axpy.ofSMulAdd ℝ _
    haveI : LawfulAxpy ℝ (WithLp 2 (ℝ^[I] × ℝ^[J])) := Axpy.lawfulAxpy_ofSMulAdd ℝ _
    (cgIter A s).r = b - A (cgIter A s).x :=
  (cgIter_spec A hA b s _ _ _ _).1
-/

end CGWithLp

/-! ### Route (ii): NumLean's law class `AdjointSpace`

The same theorem over `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]`:
the norm is only the topology, the inner product is a separate `Inner` with the laws of
`AdjointSpace` (NumLean's primed lemmas `inner_add_left'`, `real_inner_comm'`, …). `ℝ^[I]` is an
instance (`instAdjointSpaceOfInnerProductSpace`), and so is `ℝ^[I] × ℝ^[J]` with exactly the
library's operations (`instInnerProd`, `instAdjointSpaceProd`, `instAxpyProd`). -/

section CGAdjoint

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X]

omit [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] in
/-- `cgInit_spec` over a normed space with an `Inner` (no law is needed). -/
theorem cgInit_spec_adjoint (A : X →L[ℝ] X) (b x0 : X) :
    (cgInit (K := ℝ) A b x0).r = b - A (cgInit (K := ℝ) A b x0).x ∧
      (cgInit (K := ℝ) A b x0).rho =
        ⟪(cgInit (K := ℝ) A b x0).r, (cgInit (K := ℝ) A b x0).r⟫_ℝ ∧
      ⟪(cgInit (K := ℝ) A b x0).r, (cgInit (K := ℝ) A b x0).p⟫_ℝ = (cgInit (K := ℝ) A b x0).rho :=
  ⟨rfl, rfl, rfl⟩

/-- `cgIter_spec` with the inner product given by `AdjointSpace` instead of
`InnerProductSpace`. -/
theorem cgIter_spec_adjoint (A : X →L[ℝ] X) (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : X)
    (s : CGState ℝ X) (hr : s.r = b - A s.x) (hrho : s.rho = ⟪s.r, s.r⟫_ℝ)
    (hrp : ⟪s.r, s.p⟫_ℝ = s.rho) (hpAp : ⟪s.p, A s.p⟫_ℝ ≠ 0) :
    (cgIter A s).r = b - A (cgIter A s).x ∧ ⟪(cgIter A s).r, s.p⟫_ℝ = 0 ∧
      (cgIter A s).rho = ⟪(cgIter A s).r, (cgIter A s).r⟫_ℝ ∧
      ⟪(cgIter A s).r, (cgIter A s).p⟫_ℝ = (cgIter A s).rho ∧
      (1 / 2 * ⟪(cgIter A s).x, A (cgIter A s).x⟫_ℝ - ⟪b, (cgIter A s).x⟫_ℝ) =
        (1 / 2 * ⟪s.x, A s.x⟫_ℝ - ⟪b, s.x⟫_ℝ) - ⟪s.r, s.r⟫_ℝ ^ 2 / (2 * ⟪s.p, A s.p⟫_ℝ) := by
  have horth : ⟪(cgIter A s).r, s.p⟫_ℝ = 0 := by
    simp only [cgIter, LawfulAxpy.axpy_eq, inner_add_left', inner_smul_left', hrp]
    rw [real_inner_comm' s.p (A s.p), conj_trivial, neg_mul, div_mul_cancel₀ _ hpAp,
      neg_add_cancel]
  refine ⟨?_, horth, rfl, ?_, ?_⟩
  · simp only [cgIter, LawfulAxpy.axpy_eq, hr, map_add, map_smul, neg_smul]
    abel
  · have hp : (cgIter A s).p = ((cgIter A s).rho / s.rho) • s.p + (cgIter A s).r := by
      simp only [cgIter, LawfulAxpy.axpy_eq]
    rw [hp, inner_add_right', inner_smul_right', horth, mul_zero, zero_add]
    rfl
  · have hb : ⟪b, s.p⟫_ℝ = s.rho + ⟪s.p, A s.x⟫_ℝ := by
      rw [← hrp, hr, inner_sub_left', real_inner_comm' (A s.x)]
      ring
    have hxp : ⟪s.x, A s.p⟫_ℝ = ⟪s.p, A s.x⟫_ℝ := by rw [← hA, real_inner_comm']
    simp only [cgIter, LawfulAxpy.axpy_eq, map_add, map_smul, inner_add_left', inner_add_right',
      inner_smul_left', inner_smul_right', conj_trivial, hb, hxp, ← hrho]
    field_simp
    ring

end CGAdjoint

section CGAdjointInstances

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- At `ℝ^[I]`, with the default instances (the library call). -/
example (A : ℝ^[I] →L[ℝ] ℝ^[I]) (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ) (b : ℝ^[I])
    (s : CGState ℝ (ℝ^[I])) (hr : s.r = b - A s.x) (hrho : s.rho = ⟪s.r, s.r⟫_ℝ)
    (hrp : ⟪s.r, s.p⟫_ℝ = s.rho) (hpAp : ⟪s.p, A s.p⟫_ℝ ≠ 0) :
    (@cgIter ℝ ℝ _ (ℝ^[I]) Tensor.instAxpy Tensor.instInnerTensor A s).r =
      b - A (cgIter A s).x ∧ ⟪(cgIter A s).r, s.p⟫_ℝ = 0 :=
  have h := cgIter_spec_adjoint A hA b s hr hrho hrp hpAp
  ⟨h.1, h.2.1⟩

example : (inferInstance : AdjointSpace ℝ (ℝ^[I])) = instAdjointSpaceOfInnerProductSpace := rfl

/-- At `ℝ^[I] × ℝ^[J]`, with the library's instances spelled out. -/
example (A : (ℝ^[I] × ℝ^[J]) →L[ℝ] (ℝ^[I] × ℝ^[J])) (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (b : ℝ^[I] × ℝ^[J]) (s : CGState ℝ (ℝ^[I] × ℝ^[J])) (hr : s.r = b - A s.x)
    (hrho : s.rho = ⟪s.r, s.r⟫_ℝ) (hrp : ⟪s.r, s.p⟫_ℝ = s.rho) (hpAp : ⟪s.p, A s.p⟫_ℝ ≠ 0) :
    (@cgIter ℝ ℝ _ (ℝ^[I] × ℝ^[J]) instAxpyProd instInnerProd A s).r =
        b - A (cgIter A s).x ∧ ⟪(cgIter A s).r, s.p⟫_ℝ = 0 ∧
      (cgIter A s).rho = ⟪(cgIter A s).r, (cgIter A s).r⟫_ℝ ∧
      ⟪(cgIter A s).r, (cgIter A s).p⟫_ℝ = (cgIter A s).rho ∧
      (1 / 2 * ⟪(cgIter A s).x, A (cgIter A s).x⟫_ℝ - ⟪b, (cgIter A s).x⟫_ℝ) =
        (1 / 2 * ⟪s.x, A s.x⟫_ℝ - ⟪b, s.x⟫_ℝ) - ⟪s.r, s.r⟫_ℝ ^ 2 / (2 * ⟪s.p, A s.p⟫_ℝ) :=
  cgIter_spec_adjoint A hA b s hr hrho hrp hpAp

example (A : (ℝ^[I] × ℝ^[J]) →L[ℝ] (ℝ^[I] × ℝ^[J])) (b x0 : ℝ^[I] × ℝ^[J]) :
    (@cgInit ℝ (ℝ^[I] × ℝ^[J]) instAddGroupOpsProd instInnerProd A b x0).r =
      b - A x0 :=
  (cgInit_spec_adjoint A b x0).1

/-! Round trips at the product: the Mathlib→Ops `AddGroupOps` of `Prod.normedAddCommGroup` against
NumLean's product one, and the `AdjointSpace` the theorem finds. -/

example : (instNormedAddGroupOpsOfNormedAddCommGroup (E := ℝ^[I] × ℝ^[J])).toAddGroupOps =
    instAddGroupOpsProd := by
  with_reducible_and_instances rfl
example : (inferInstance : AdjointSpace ℝ (ℝ^[I] × ℝ^[J])) = instAdjointSpaceProd := rfl

end CGAdjointInstances

/-! ## Axiom audit

The probe theorems depend only on the three standard axioms (no `sorryAx`). -/

/--
info: 'SciLeanReborn.Probe.cgInit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cgInit_spec

/--
info: 'SciLeanReborn.Probe.cgIter_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cgIter_spec

/--
info: 'SciLeanReborn.Probe.cgIter_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cgIter_toLp

/--
info: 'SciLeanReborn.Probe.cgInit_spec_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cgInit_spec_adjoint

/--
info: 'SciLeanReborn.Probe.cgIter_spec_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cgIter_spec_adjoint

/-! ## Summary: the binder recipe for the Krylov Spec theorems

**What works.**

* *Impl* (Phase 2 as written): `{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X]
  [Inner K X]` elaborates with nothing added. A CG iteration uses only `Axpy K X` and `Inner K X`;
  the initialization adds `AddGroupOps X`; no code uses `SMul K X`.
* *Spec over a Mathlib inner product space* (the owner's Q1 answer):
  `{X} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`,
  `A : X →L[ℝ] X` (`cgIter_spec`, proved with Mathlib's inner product lemmas, `ring`,
  `field_simp`). It covers `ℝ^[I]` with the library's instances (`Tensor.instAxpy`,
  `Tensor.instInnerTensor`, `Tensor.instAddGroupOps`, `Tensor.instSMul`: the Mathlib-derived
  instances are these at instance transparency) and every Mathlib inner product space, `WithLp 2 _`
  included. It does **not** cover `ℝ^[I] × ℝ^[J]`: Mathlib's product has the max norm and no
  `InnerProductSpace`.
* *Spec over NumLean's law class* (route (ii)):
  `{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X]
  [LawfulAxpy ℝ X]`, `A : X →L[ℝ] X` (`cgIter_spec_adjoint`, the same proof with NumLean's primed
  lemmas `inner_add_left'`, `inner_smul_left'`, `real_inner_comm'`, …). It covers every
  `InnerProductSpace` (`instAdjointSpaceOfInnerProductSpace`), so `ℝ^[I]`, **and** `ℝ^[I] × ℝ^[J]`
  with exactly the library's operations (`instInnerProd`, `instAdjointSpaceProd`, `instAxpyProd`,
  `instAddGroupOpsProd`, Mathlib's `Prod` `SMul`/`Sub`). This is the recipe that works at all the
  probed types.
* *Route (i)*, `WithLp 2 (ℝ^[I] × ℝ^[J])`: the statement instantiates only with an opt-in
  `Axpy.ofSMulAdd` local instance (the unfused `a • x + y`, not the library's `instAxpyProd`), on
  a type that is not the library's; reaching the library call needs a transport lemma per Impl
  function (`cgIter_toLp`). Possible, but not a recipe for Phase 2.

**The mixins at `R := ℝ`.** `RCOps ℝ ℝ` is `ROps.toRCOps instRealModelOpsReal.toROps`, whose `/`,
`*` and `-` are Mathlib's at instance transparency. `AddGroupOps X` is the Mathlib→Ops bridge
`instNormedAddGroupOpsOfNormedAddCommGroup`, equal to the tensor and product instances at instance
transparency. `SMul ℝ X` and `Inner ℝ X` are Mathlib's (resp. the given `Inner`). Only `Axpy ℝ X`
has no Mathlib source: it is a hypothesis with `[LawfulAxpy ℝ X]`; no other compatibility
hypothesis is needed.

**What Phase 2 needs (for the review questions).**

1. Q1 amended for Krylov: the owner's `[InnerProductSpace ℝ X]` excludes products. Recommendation:
   state the Krylov Spec theorems over `[NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]`
   (strictly more general: every `InnerProductSpace` is an instance), with
   `[Axpy ℝ X] [LawfulAxpy ℝ X]`.
2. Norms in those statements (residual bounds, `residualNorm`, convergence rates) must be the
   Hilbert norm `norm₂ ℝ x = √⟪x, x⟫` (`= requiv (rnorm x)` on tensors and products,
   `requiv_rnorm_prod_eq_norm₂`), not Mathlib's `‖x‖`, which is the max norm on products.
3. The `Theory/` files are over a Mathlib `InnerProductSpace E`. Under the recommendation they are
   either restated over `AdjointSpace` (the primed lemmas suffice for one CG step), or applied at
   `WithLp 2 X` through the scoped `NumLean.AdjointSpace.toInnerProductSpaceWithL2` and transported
   back, as `cgIter_toLp` does.
4. An application of the `InnerProductSpace` theorem at the product does not fail cleanly: it times
   out at `whnf` while unifying the instance arguments (see the comment in section `CGProd`).
5. Not probed: the complex scalar `K := ℂ` of Q2 (the same recipe with `RCLike`-style lemmas is
   expected), and `RNorm` (not used by CG; the explicit-ODE probe covers it). -/

end CG

end SciLeanReborn.Probe
