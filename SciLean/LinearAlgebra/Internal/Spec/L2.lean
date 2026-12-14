module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Internal.Impl.InnerNorm
public import SciLean.LinearAlgebra.Internal.Theory.Krylov
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Spec: transport from an `AdjointSpace` state type to `WithLp 2 X`

The Krylov Spec theorems are stated at a state type
`{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X]` with norms `norm₂ ℝ x = √⟪x, x⟫` (generalization plan, settled 1), while the
Mathlib-only Theory is about an `InnerProductSpace ℝ E`. The norm of `X` is only its topology (the
max norm at a product): `X` itself is not an inner product space. The bridge is `WithLp 2 X` with
NumLean's scoped instances (`open scoped NumLean.AdjointSpace`): there the inner product is that of
`X` read through `WithLp.ofLp`, and the norm is `norm₂ ℝ ∘ WithLp.ofLp`, both by definition. The
Theory is applied at `E := WithLp 2 X` to the operator `lift A` (`A` read through `toLp`/`ofLp`),
and its results are read back on `X` by the lemmas of this file.

`WithLp` appears only inside the `Internal/Spec` proofs, never in a statement of the public layer
or in an Impl.

* `toLp_axpy`: `toLp (axpy a x y) = toLp y + a • toLp x`, by `LawfulAxpy`;
* `inner_toLp`, `norm_toLp`: the inner product and the norm of `toLp`s are `inner ℝ` and
  `norm₂ ℝ` on `X` (definitional); `innerNorm_eq_norm₂`: the Krylov norm of the Impl,
  `innerNorm ℝ x`, is `norm₂ ℝ x`;
* `lift`, `liftLin`: the operator `A : X → X` (`A : X →ₗ[ℝ] X`) on `WithLp 2 X`, conjugated by
  `WithLp.linearEquiv`; `liftLin_isSymmetric`: it is `IsSymmetric` when
  `⟪A u, v⟫ = ⟪u, A v⟫` on `X`;
* `mem_krylov_lift`: the Krylov spaces correspond (`krylov_lift` as a `Submodule.map` by the
  inverse of `WithLp.linearEquiv`), and `energyNorm_lift`: so do the energy norms;
* `finrank_withLp`: `WithLp 2 X` has the dimension of `X` (`Module.Finite` of `WithLp` is Mathlib's
  instance).
-/

@[expose] public section

namespace SciLean.Spec.LinearAlgebra.L2

open NumLean
open scoped NumLean.AdjointSpace

variable {X : Type}

/-! ### Vectors -/

/-- The fused update of the Impl read on `WithLp 2 X`: `toLp (axpy a x y) = toLp y + a • toLp x`.
Proof: routine (`LawfulAxpy.axpy_eq`, `WithLp.toLp_add`, `WithLp.toLp_smul`, `add_comm`). -/
theorem toLp_axpy [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] (a : ℝ) (x y : X) :
    WithLp.toLp 2 (Axpy.axpy a x y) = WithLp.toLp 2 y + a • WithLp.toLp 2 x := by
  rw [LawfulAxpy.axpy_eq, WithLp.toLp_add, WithLp.toLp_smul, add_comm]

/-- The inner product of `WithLp 2 X` on `toLp`s is that of `X`.
Proof: definitional (the scoped `Inner` of `WithLp 2 X`). -/
theorem inner_toLp [Inner ℝ X] (x y : X) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = inner ℝ x y := rfl

/-- The norm of `WithLp 2 X` on a `toLp` is the L2 norm `norm₂ ℝ` of `X`.
Proof: definitional (the scoped `Norm` of `WithLp 2 X`). -/
theorem norm_toLp [Inner ℝ X] (x : X) : ‖WithLp.toLp 2 x‖ = norm₂ ℝ x := rfl

/-- The norm of `WithLp 2 X` on a `toLp` is the computable norm `‖x‖₂` of `X`, if that is the
Hilbert norm (`LawfulRNormInner`).
Proof: routine (`norm_toLp`, `LawfulRNormInner.rnorm_eq_norm₂`). -/
theorem norm_toLp_eq_rnorm [Inner ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] (x : X) :
    ‖WithLp.toLp 2 x‖ = ‖x‖₂ := (LawfulRNormInner.rnorm_eq_norm₂ (𝕜 := ℝ) x).symm

/-- The squared form of `norm_toLp_eq_rnorm`.
Proof: routine (`norm₂_sq_eq_re_inner`, `LawfulRNormInner.rnormSq_eq_re_inner`). -/
theorem norm_toLp_sq_eq_rnormSq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
    [AdjointSpace ℝ X] [RNorm X ℝ] [LawfulRNormInner ℝ X] (x : X) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ‖x‖₂² := by
  rw [norm_toLp, norm₂_sq_eq_re_inner, LawfulRNormInner.rnormSq_eq_re_inner (𝕜 := ℝ)]

/-- The Krylov norm of the Impl at `K := ℝ`, `innerNorm ℝ x = √(re ⟪x, x⟫)`, is `norm₂ ℝ x`.
Proof: routine (`re` is the identity on `ℝ` in both, `RCLike.re_to_real`). -/
theorem innerNorm_eq_norm₂ [Inner ℝ X] (x : X) : Impl.LinearAlgebra.innerNorm ℝ x = norm₂ ℝ x := by
  simp [Impl.LinearAlgebra.innerNorm, norm₂]
  rfl

/-! ### Operators -/

/-- An operator `A : X → X` read on `WithLp 2 X`.
Proof: not applicable (definition). -/
noncomputable def lift (A : X → X) : WithLp 2 X → WithLp 2 X := fun w => WithLp.toLp 2 (A (WithLp.ofLp w))

/-- `lift A` on a `toLp` is `toLp` of `A`.
Proof: definitional. -/
theorem lift_toLp (A : X → X) (x : X) : lift A (WithLp.toLp 2 x) = WithLp.toLp 2 (A x) := rfl

/-- The lifted identity is the identity.
Proof: definitional (`toLp (ofLp w) = w`). -/
theorem lift_id : lift (fun v : X => v) = id := rfl

/-- A linear operator `A : X →ₗ[ℝ] X` read on `WithLp 2 X`: the conjugate of `A` by
`WithLp.linearEquiv`.
Proof: not applicable (definition). -/
noncomputable def liftLin [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X →ₗ[ℝ] X) : WithLp 2 X →ₗ[ℝ] WithLp 2 X :=
  (WithLp.linearEquiv 2 ℝ X).symm.conj A

/-- The coercion of `liftLin A` is `lift A`.
Proof: definitional. -/
theorem coe_liftLin [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X →ₗ[ℝ] X) : ⇑(liftLin A) = lift ⇑A := rfl

/-- `liftLin A` is symmetric when `A` is symmetric for the inner product of `X`.
Proof: definitional (`inner_toLp`). -/
theorem liftLin_isSymmetric [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
    [AdjointSpace ℝ X] (A : X →ₗ[ℝ] X) (hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)) :
    (liftLin A).IsSymmetric :=
  fun u v => hA (WithLp.ofLp u) (WithLp.ofLp v)

/-! ### Krylov spaces, energy norms, dimension -/

/-- The iterates of `lift A` on a `toLp` are `toLp` of the iterates of `A`.
Proof: routine (induction on `n`, `Function.iterate_succ_apply'`). -/
theorem iterate_lift (A : X → X) (n : ℕ) (x : X) :
    Nat.iterate (lift A) n (WithLp.toLp 2 x) = WithLp.toLp 2 (Nat.iterate A n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

/-- The Krylov spaces of `lift A` are those of `A` mapped by the inverse of `WithLp.linearEquiv`.
Proof: routine (`Submodule.map_span`, `Set.range_comp`, `iterate_lift`). -/
theorem krylov_lift [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X → X) (b : X) (k : ℕ) :
    SciLean.LinearAlgebra.krylov (lift A) (WithLp.toLp 2 b) k =
      (SciLean.LinearAlgebra.krylov A b k).map
        (WithLp.linearEquiv 2 ℝ X).symm.toLinearMap := by
  unfold SciLean.LinearAlgebra.krylov
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact iterate_lift A i b

/-- A vector is in a Krylov space of `A` iff its `toLp` is in that of `lift A`.
Proof: routine (`krylov_lift`, `Submodule.mem_map_equiv`). -/
theorem mem_krylov_lift [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X → X) (b x : X) (k : ℕ) :
    WithLp.toLp 2 x ∈ SciLean.LinearAlgebra.krylov (lift A) (WithLp.toLp 2 b) k ↔
      x ∈ SciLean.LinearAlgebra.krylov A b k := by
  rw [krylov_lift]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := by
      have := congrArg WithLp.ofLp hxy
      simpa using this
    exact this ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The energy norm of `liftLin A` on a `toLp` is that of `A`.
Proof: definitional (`inner_toLp`). -/
theorem energyNorm_lift [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
    (A : X →ₗ[ℝ] X) (x : X) :
    SciLean.LinearAlgebra.energyNorm (liftLin A) (WithLp.toLp 2 x) =
      SciLean.LinearAlgebra.energyNorm A x := rfl

/-- `WithLp 2 X` has the dimension of `X`.
Proof: routine (`LinearEquiv.finrank_eq` for `WithLp.linearEquiv`). -/
theorem finrank_withLp [NormedAddCommGroup X] [NormedSpace ℝ X] : Module.finrank ℝ (WithLp 2 X) = Module.finrank ℝ X :=
  LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ X)

end SciLean.Spec.LinearAlgebra.L2
