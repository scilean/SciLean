module

public import SciLeanReborn.Optimization.Types
public import SciLeanReborn.Optimization.Internal.Impl.BFGS
public import SciLeanReborn.Optimization.Internal.Impl.Minimize
public import SciLeanReborn.Optimization.Internal.Spec.Defs
public import SciLeanReborn.Optimization.Internal.Theory.LineSearch
public import SciLeanReborn.Optimization.Internal.Spec.Descent
public import SciLeanReborn.LinearAlgebra.Internal.Spec.Norm
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Spec: first-order minimization

`Impl.Optim.minimize` satisfies the theorems of `SciLeanReborn.Optimization`, at `ℝ`.

The statements about `minimize` are at a general point type `X`, in the recipe of the descent-loop
Spec (`Spec/Descent.lean`, section `Laws`): `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X] [Inner ℝ X] [RNorm X ℝ]`, with no `AddGroupOps` and `SMul` binder (NumLean's
bridge supplies the mixins of `minimize`). The norm of the gradient in `minimize_converged` is
`norm₂ ℝ`, the Hilbert norm of `Inner ℝ X`, and `[LawfulRNormInner ℝ X]` says that
it is the `rnorm` of the stopping test. The BFGS statements and `gdStep_eq_add_neg` stay at
`ℝ^[I]`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Optim

open NumLean SciLeanReborn.Optim

section General

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X]
  [RNorm X ℝ]

omit [LawfulAxpy ℝ X] in
/-- `Impl.Optim.minimize` with `.gradientDescent ls` is the descent loop with no memory and the
direction `-g`.
Proof: routine (unfold). -/
theorem minimize_gradientDescent_eq (fg : X → ℝ × X) (x0 : X) (ls : LineSearch ℝ)
    (cfg : Config ℝ) :
    Impl.Optim.minimize fg x0 (.gradientDescent ls) cfg =
      Impl.Optim.descentLoop fg Prod.fst Prod.snd (fun (_ : Unit) _ o => some (-o.2))
        (fun m _ _ _ _ => m) ls cfg cfg.maxIter
        { x := x0, o := fg x0, mem := (), iterations := 0, evals := 1 } := by
  simp only [Impl.Optim.minimize, Impl.Optim.gradientDescent]

omit [LawfulAxpy ℝ X] in
/-- `Impl.Optim.minimize` with `.lbfgs memory ls` is the descent loop with the L-BFGS memory.
Proof: routine (unfold). -/
theorem minimize_lbfgs_eq (fg : X → ℝ × X) (x0 : X) (memory : ℕ) (ls : LineSearch ℝ)
    (cfg : Config ℝ) :
    Impl.Optim.minimize fg x0 (.lbfgs memory ls) cfg =
      Impl.Optim.descentLoop fg Prod.fst Prod.snd
        (fun (m : Impl.Optim.LBFGSMem ℝ X memory) _ o =>
          some (Impl.Optim.lbfgsDirection m o.2))
        (fun m x o x' o' => Impl.Optim.lbfgsUpdate m x o.2 x' o'.2) ls cfg cfg.maxIter
        { x := x0, o := fg x0, mem := Impl.Optim.LBFGSMem.empty ℝ X memory, iterations := 0,
          evals := 1 } := by
  simp only [Impl.Optim.minimize, Impl.Optim.lbfgs]

omit [LawfulAxpy ℝ X] in
/-- Every method of `Impl.Optim.minimize` (BFGS, `Impl.Optim.bfgs`, is not a `Method`) is the
generic descent loop `descentLoop` on the oracle `fg` with the value `Prod.fst` and the gradient
`Prod.snd`, for some memory type, direction function, memory update and starting state, which
stores `fg x0` and has no steps yet; the line search is that of the method.
Proof: routine (by cases on the method; every branch is `rfl`). -/
theorem minimize_eq_descentLoop (fg : X → ℝ × X) (x0 : X) (method : Method ℝ) (cfg : Config ℝ) :
    ∃ (M : Type) (dir : M → X → ℝ × X → Option X)
      (upd : M → X → ℝ × X → X → ℝ × X → M)
      (s0 : Impl.Optim.DescentState ℝ X (ℝ × X) M),
      s0.x = x0 ∧ s0.o = fg s0.x ∧ s0.iterations = 0 ∧
      Impl.Optim.minimize fg x0 method cfg =
        Impl.Optim.descentLoop fg Prod.fst Prod.snd dir upd method.lineSearch cfg cfg.maxIter
          s0 := by
  cases method with
  | gradientDescent ls =>
    exact ⟨Unit, fun _ _ o => some (-o.2), fun m _ _ _ _ => m,
      { x := x0, o := fg x0, mem := (), iterations := 0, evals := 1 }, rfl, rfl, rfl,
      minimize_gradientDescent_eq fg x0 ls cfg⟩
  | lbfgs memory ls =>
    exact ⟨Impl.Optim.LBFGSMem ℝ X memory,
      fun (m : Impl.Optim.LBFGSMem ℝ X memory) _ o => some (Impl.Optim.lbfgsDirection m o.2),
      fun m x o x' o' => Impl.Optim.lbfgsUpdate m x o.2 x' o'.2,
      { x := x0, o := fg x0, mem := Impl.Optim.LBFGSMem.empty ℝ X memory, iterations := 0,
        evals := 1 }, rfl, rfl, rfl, minimize_lbfgs_eq fg x0 memory ls cfg⟩

/-- A converged `minimize` with the `f`/`x` tests off has a small gradient in `norm₂ ℝ`, the
Hilbert norm of `Inner ℝ X`, if `rnorm` agrees with it (`LawfulRNormInner ℝ X`). Proof: routine (every method is
`descentLoop`, `minimize_eq_descentLoop`; then `descentLoop_converged`, whose `rnorm` is `norm₂`
by `LawfulRNormInner`). -/
theorem minimize_converged [LawfulRNormInner ℝ X] (fg : X → ℝ × X) (x0 : X)
    (method : Method ℝ) (cfg : Config ℝ) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (Impl.Optim.minimize fg x0 method cfg).status = .converged) :
    norm₂ ℝ (fg (Impl.Optim.minimize fg x0 method cfg).x).2 ≤ cfg.gtol := by
  obtain ⟨M, dir, upd, s0, -, ho, -, he⟩ := minimize_eq_descentLoop fg x0 method cfg
  rw [he] at h ⊢
  rw [← LawfulRNormInner.rnorm_eq_norm₂]
  exact descentLoop_converged fg Prod.fst Prod.snd dir upd method.lineSearch cfg hf hx cfg.maxIter
    s0 ho h

/-- `f` is reported at the returned point. Proof: routine (every method is `descentLoop`,
`minimize_eq_descentLoop`; then `descentLoop_f`). -/
theorem minimize_f (fg : X → ℝ × X) (x0 : X) (method : Method ℝ) (cfg : Config ℝ) :
    (Impl.Optim.minimize fg x0 method cfg).f =
      (fg (Impl.Optim.minimize fg x0 method cfg).x).1 := by
  obtain ⟨M, dir, upd, s0, -, ho, -, he⟩ := minimize_eq_descentLoop fg x0 method cfg
  rw [he]
  exact descentLoop_f fg Prod.fst Prod.snd dir upd method.lineSearch cfg cfg.maxIter s0 ho

/-- With an Armijo line search (`backtracking`, `strongWolfe`), `f` decreases monotonically along
the iterates, whatever the method, and the returned point is the last iterate. Proof: routine
(every method is `descentLoop`, `minimize_eq_descentLoop`; then `descentLoop_antitone`, whose
hypothesis `hls` rules out `.fixed`: every accepted step satisfies the Armijo condition). -/
theorem minimize_antitone (fg : X → ℝ × X) (x0 : X) (method : Method ℝ) (cfg : Config ℝ)
    (hls : method.lineSearch.Armijo) :
    ∃ xs : ℕ → X, xs 0 = x0 ∧
      (∀ k < (Impl.Optim.minimize fg x0 method cfg).iterations,
        (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (Impl.Optim.minimize fg x0 method cfg).x =
        xs (Impl.Optim.minimize fg x0 method cfg).iterations := by
  obtain ⟨M, dir, upd, s0, hx0, ho, h0, he⟩ := minimize_eq_descentLoop fg x0 method cfg
  rw [he]
  obtain ⟨xs, h0', hmono, hlast⟩ := descentLoop_antitone fg Prod.fst Prod.snd dir upd
    method.lineSearch cfg hls cfg.maxIter s0 ho h0
  exact ⟨xs, h0'.trans hx0, hmono, hlast⟩

/-- Plain gradient descent computes the textbook recurrence: with the tolerances off, the result
after `maxIter` iterations is `x ↦ x - α • ∇f x` applied `maxIter` times to `x0`. Proof: routine
(`descentLoop_fixed` gives the points `xs` with `xs (k + 1) = xs k + α • (-∇f (xs k))`;
`descentLoop_fixed_iterations` gives `iterations = maxIter`). -/
theorem minimize_gradientDescent_fixed_eq (fg : X → ℝ × X) (x0 : X) (α : ℝ) (cfg : Config ℝ)
    (hg : cfg.gtol = 0) (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    (Impl.Optim.minimize fg x0 (.gradientDescent (.fixed α)) cfg).x =
      Nat.iterate (fun x => x - α • (fg x).2) cfg.maxIter x0 := by
  let dir : Unit → X → ℝ × X → Option X := fun _ _ o => some (-o.2)
  let upd : Unit → X → ℝ × X → X → ℝ × X → Unit := fun m _ _ _ _ => m
  let s0 : Impl.Optim.DescentState ℝ X (ℝ × X) Unit :=
    { x := x0, o := fg x0, mem := (), iterations := 0, evals := 1 }
  have he := minimize_gradientDescent_eq fg x0 (.fixed α) cfg
  rw [he]
  obtain ⟨xs, ms, h0, -, hstep, hlast⟩ := descentLoop_fixed fg Prod.fst Prod.snd dir upd cfg α
    cfg.maxIter s0 rfl rfl
  have hit := descentLoop_fixed_iterations fg Prod.fst Prod.snd dir upd cfg α hg hf hx
    (fun _ _ _ => by simp [dir]) cfg.maxIter s0
  have hit' : (Impl.Optim.descentLoop fg Prod.fst Prod.snd dir upd (.fixed α) cfg cfg.maxIter
      s0).iterations = cfg.maxIter := by
    rw [hit]; simp [s0]
  rw [hit'] at hlast hstep
  rw [hlast]
  have key : ∀ k ≤ cfg.maxIter, xs k = Nat.iterate (fun x => x - α • (fg x).2) k x0 := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      obtain ⟨d, hd, hxs⟩ := hstep k (by omega)
      simp only [dir, Option.some.injEq] at hd
      rw [hxs, ← hd, ih (by omega), Function.iterate_succ_apply', smul_neg, sub_eq_add_neg]
  exact key _ le_rfl

end General

section Tensor

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- `Impl.Optim.bfgs` (the body of `minimizeBFGS`) is the descent loop with the BFGS memory.
Proof: routine (unfold). -/
theorem minimize_bfgs_eq (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) :
    Impl.Optim.bfgs fg x0 ls cfg =
      Impl.Optim.descentLoop fg Prod.fst Prod.snd
        (fun (m : Impl.Optim.BFGSMem ℝ I) _ o => some (-(m.H *ᵥ o.2)))
        (fun m x o x' o' => Impl.Optim.bfgsUpdate m x o.2 x' o'.2) ls cfg cfg.maxIter
        { x := x0, o := fg x0, mem := { H := Impl.Optim.scaledIdentity 1, fresh := true },
          iterations := 0, evals := 1 } := by
  simp only [Impl.Optim.bfgs]

/-- `Impl.Optim.bfgs` is the generic descent loop `descentLoop` on the oracle `fg`, in the form of
`minimize_eq_descentLoop`: for some memory type, direction function, memory update and starting
state, which stores `fg x0` and has no steps yet.
Proof: routine (`minimize_bfgs_eq`). -/
theorem bfgs_eq_descentLoop (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) :
    ∃ (M : Type) (dir : M → ℝ^[I] → ℝ × ℝ^[I] → Option (ℝ^[I]))
      (upd : M → ℝ^[I] → ℝ × ℝ^[I] → ℝ^[I] → ℝ × ℝ^[I] → M)
      (s0 : Impl.Optim.DescentState ℝ (ℝ^[I]) (ℝ × ℝ^[I]) M),
      s0.x = x0 ∧ s0.o = fg s0.x ∧ s0.iterations = 0 ∧
      Impl.Optim.bfgs fg x0 ls cfg =
        Impl.Optim.descentLoop fg Prod.fst Prod.snd dir upd ls cfg cfg.maxIter s0 :=
  ⟨Impl.Optim.BFGSMem ℝ I, fun (m : Impl.Optim.BFGSMem ℝ I) _ o => some (-(m.H *ᵥ o.2)),
    fun m x o x' o' => Impl.Optim.bfgsUpdate m x o.2 x' o'.2,
    { x := x0, o := fg x0, mem := { H := Impl.Optim.scaledIdentity 1, fresh := true },
      iterations := 0, evals := 1 }, rfl, rfl, rfl, minimize_bfgs_eq fg x0 ls cfg⟩

/-- A converged `minimizeBFGS` with the `f`/`x` tests off has a small gradient. Proof: routine
(`bfgs_eq_descentLoop`; then `descentLoop_converged`, whose `rnorm` is the norm by
`rnorm_eq_norm_tensor`). -/
theorem minimizeBFGS_converged (f : ℝ^[I] → ℝ) (x0 : ℝ^[I]) (ls : LineSearch ℝ) (cfg : Config ℝ)
    (hf : cfg.ftol = 0) (hx : cfg.xtol = 0)
    (h : (Impl.Optim.bfgs (fun x => (f x, gradient f x)) x0 ls cfg).status = .converged) :
    ‖gradient f (Impl.Optim.bfgs (fun x => (f x, gradient f x)) x0 ls cfg).x‖ ≤ cfg.gtol := by
  obtain ⟨M, dir, upd, s0, -, ho, -, he⟩ :=
    bfgs_eq_descentLoop (fun x => (f x, gradient f x)) x0 ls cfg
  rw [he] at h ⊢
  rw [← Spec.LinearAlgebra.rnorm_eq_norm_tensor]
  exact descentLoop_converged (fun x => (f x, gradient f x)) Prod.fst Prod.snd dir upd
    ls cfg hf hx cfg.maxIter s0 ho h

/-- `f` is reported at the point returned by `minimizeBFGS`. Proof: routine
(`bfgs_eq_descentLoop`; then `descentLoop_f`). -/
theorem minimizeBFGS_f (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) :
    (Impl.Optim.bfgs fg x0 ls cfg).f = (fg (Impl.Optim.bfgs fg x0 ls cfg).x).1 := by
  obtain ⟨M, dir, upd, s0, -, ho, -, he⟩ := bfgs_eq_descentLoop fg x0 ls cfg
  rw [he]
  exact descentLoop_f fg Prod.fst Prod.snd dir upd ls cfg cfg.maxIter s0 ho

/-- With an Armijo line search (`backtracking`, `strongWolfe`), `f` decreases monotonically along
the iterates of `minimizeBFGS`, and the returned point is the last iterate. Proof: routine
(`bfgs_eq_descentLoop`; then `descentLoop_antitone`, whose hypothesis `hls` rules out `.fixed`). -/
theorem minimizeBFGS_antitone (fg : ℝ^[I] → ℝ × ℝ^[I]) (x0 : ℝ^[I]) (ls : LineSearch ℝ)
    (cfg : Config ℝ) (hls : ls.Armijo) :
    ∃ xs : ℕ → ℝ^[I], xs 0 = x0 ∧
      (∀ k < (Impl.Optim.bfgs fg x0 ls cfg).iterations, (fg (xs (k + 1))).1 ≤ (fg (xs k)).1) ∧
      (Impl.Optim.bfgs fg x0 ls cfg).x = xs (Impl.Optim.bfgs fg x0 ls cfg).iterations := by
  obtain ⟨M, dir, upd, s0, hx0, ho, h0, he⟩ := bfgs_eq_descentLoop fg x0 ls cfg
  rw [he]
  obtain ⟨xs, h0', hmono, hlast⟩ := descentLoop_antitone fg Prod.fst Prod.snd dir upd
    ls cfg hls cfg.maxIter s0 ho h0
  exact ⟨xs, h0'.trans hx0, hmono, hlast⟩

/-- The gradient-descent step of `Optim.gdStep` is `x + α • (-∇f x)`.
Proof: routine (unfold; `sub_eq_add_neg`, `smul_neg`). -/
theorem gdStep_eq_add_neg (f : ℝ^[I] → ℝ) (α : ℝ) (x : ℝ^[I]) :
    gdStep f α x = x + α • (-(gradient f x)) := by
  simp [gdStep, Theory.Optim.gdStep, sub_eq_add_neg]

end Tensor

end SciLeanReborn.Spec.Optim
