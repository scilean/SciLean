/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Optimization.Types
public import SciLean.Optimization.Internal.Impl.Descent
public import SciLean.Optimization.Internal.Spec.LineSearch

/-!
# Spec: the generic descent loop at `ℝ` on a point type `X`

Facts about `Impl.Optim.descentLoop` for any oracle, direction function and memory update, from
which the base theorems of `minimize` and `minimizeNewton` follow by instantiation:

* `descentSeq` is the sequence of loop states, the iterates of the step function `descentStep`;
  `descentLoop_seq` shows that the loop returns its state number `iterations` and that every step
  before it was accepted by the line search (`DescentAccepted`);
* the stored oracle output is always `oracle x` (`descentSeq_o`), so `result.f` is the value of
  `oracle result.x` (`descentLoop_f`);
* a `.converged` exit with the `f`- and `x`-tests off has a small gradient in `‖·‖₂`
  (`descentLoop_converged`);
* with an Armijo line search the values decrease along the accepted points
  (`descentLoop_antitone`); with `.fixed α` every step is `x + α • d` (`descentLoop_fixed`);
* with `.fixed α`, all tolerances `0` and a direction that is never `none`, the loop runs to the end
  (`descentLoop_fixed_iterations`).

The point type `X` is bound in two sections, never with both kinds of binders at once (that would
give two `+` and `-` on `X`):
* the lawless lemmas (the state sequence, `descentLoop_seq`, `gradTest_real`, `stepTest_zero`) take
  the library mixins the loop uses, `[AddGroupOps X] [Axpy ℝ X] [Inner ℝ X] [RNorm X ℝ]`;
* the section `Laws` takes `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` (plus
  `[Inner ℝ X] [RNorm X ℝ]`) and no `AddGroupOps` binder: NumLean's `AddCommGroup` bridge supplies
  the `AddGroupOps X` of the loop, and `axpy_trial` of `Spec/LineSearch.lean` turns the fused trial
  into `x + α • d`. Its lemmas are the ones that go through the line-search `Laws` lemmas.

The tests are in `‖·‖₂`; at `ℝ^[I]` the callers convert with `rnorm_eq_norm_tensor`.
-/

@[expose] public section

namespace SciLean.Spec.Optim

open NumLean SciLean.Optim SciLean.Impl.Optim SciLean.Impl.LinearAlgebra

section Lawless

variable {X : Type} [AddGroupOps X] [Axpy ℝ X] [Inner ℝ X] [RNorm X ℝ] {O M : Type}

variable (oracle : X → O) (val : O → ℝ) (grad : O → X)
  (dir : M → X → O → Option X) (upd : M → X → O → X → O → M)
  (ls : LineSearch ℝ) (cfg : Config ℝ)

/-- The line search that `descentStep` runs from the state `s` along the direction `d`. -/
noncomputable def stepLS (s : DescentState ℝ X O M) (d : X) : LSResult ℝ X O :=
  lineSearch oracle val grad ls s.x d s.o (val s.o) (Inner.inner ℝ (grad s.o) d)

/-- The step from `s` to `s'` was accepted: the direction function gave some `d`, the line search
along `d` succeeded, and `s'` holds its point and oracle output and the updated memory. -/
def DescentAccepted (s s' : DescentState ℝ X O M) : Prop :=
  ∃ d, dir s.mem s.x s.o = some d ∧ (stepLS oracle val grad ls s d).ok = true ∧
    s'.x = (stepLS oracle val grad ls s d).x' ∧ s'.o = (stepLS oracle val grad ls s d).o' ∧
    s'.mem = upd s.mem s.x s.o (stepLS oracle val grad ls s d).x' (stepLS oracle val grad ls s d).o'

/-- The sequence of states of the descent loop from `s0`: the iterates of `descentStep` (the
witness sequence of `descentLoop_seq`, as `Spec.Roots.newtonSystemSeq` for `newtonSystem`). -/
noncomputable def descentSeq (s0 : DescentState ℝ X O M) : ℕ → DescentState ℝ X O M
  | 0 => s0
  | k + 1 => (descentStep oracle val grad dir upd ls cfg (descentSeq s0 k)).1

/-- The sequence starts at `s0`.
Proof: routine (by definition). -/
@[simp] theorem descentSeq_zero (s0 : DescentState ℝ X O M) :
    descentSeq oracle val grad dir upd ls cfg s0 0 = s0 := rfl

/-- One step of the loop: it stops with `.singular` and the state unchanged, or with
`.lineSearchFailed` keeping the point, the oracle output and the iteration count, or it accepts the
step (`DescentAccepted`), counts it, and stops with `.converged` only if `stepTest` passed.
Proof: routine (unfold `descentStep`). -/
theorem descentStep_cases (s : DescentState ℝ X O M) :
    ((descentStep oracle val grad dir upd ls cfg s).2 = some .singular ∧
        (descentStep oracle val grad dir upd ls cfg s).1 = s) ∨
      ((descentStep oracle val grad dir upd ls cfg s).2 = some .lineSearchFailed ∧
        (descentStep oracle val grad dir upd ls cfg s).1.x = s.x ∧
        (descentStep oracle val grad dir upd ls cfg s).1.o = s.o ∧
        (descentStep oracle val grad dir upd ls cfg s).1.iterations = s.iterations) ∨
      (DescentAccepted oracle val grad dir upd ls s
          (descentStep oracle val grad dir upd ls cfg s).1 ∧
        (descentStep oracle val grad dir upd ls cfg s).1.iterations = s.iterations + 1 ∧
        ((descentStep oracle val grad dir upd ls cfg s).2 = none ∨
          ((descentStep oracle val grad dir upd ls cfg s).2 = some .converged ∧
            stepTest cfg.ftol cfg.xtol (val s.o)
              (val (descentStep oracle val grad dir upd ls cfg s).1.o)
              s.x (descentStep oracle val grad dir upd ls cfg s).1.x = true))) := by
  unfold descentStep
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · rename_i d hd
    dsimp only
    split
    · rename_i hok
      refine Or.inr (Or.inr ⟨⟨d, hd, hok, rfl, rfl, rfl⟩, rfl, ?_⟩)
      split
      · exact Or.inr ⟨rfl, by assumption⟩
      · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

/-- A loop exit at the state `descentSeq s0 k` whose iteration count is `s0.iterations + k`
satisfies the conclusion of `descentLoop_seq` with `n = k`.
Proof: routine. -/
theorem descentLoop_seq_of_stop (s0 : DescentState ℝ X O M) (k : ℕ) (r : Result ℝ X)
    (hx : r.x = (descentSeq oracle val grad dir upd ls cfg s0 k).x)
    (hf : r.f = val (descentSeq oracle val grad dir upd ls cfg s0 k).o)
    (hi : r.iterations = s0.iterations + k) :
    ∃ n, k ≤ n ∧ r.iterations = s0.iterations + n ∧
      r.x = (descentSeq oracle val grad dir upd ls cfg s0 n).x ∧
      r.f = val (descentSeq oracle val grad dir upd ls cfg s0 n).o ∧
      ∀ j, k ≤ j → j < n → DescentAccepted oracle val grad dir upd ls
        (descentSeq oracle val grad dir upd ls cfg s0 j)
        (descentSeq oracle val grad dir upd ls cfg s0 (j + 1)) :=
  ⟨k, le_rfl, hi, hx, hf, fun _ h1 h2 => absurd h2 (by omega)⟩

/-- The descent loop started at the state `descentSeq s0 k` (with `s0.iterations + k` accepted
steps) returns the state number `n` of `descentSeq` for some `n ≥ k`: its point and value, and
`iterations = s0.iterations + n`; every step `j` with `k ≤ j < n` was accepted by the line search.
Proof: routine (induction on the fuel; `descentStep_cases`). -/
theorem descentLoop_seq (s0 : DescentState ℝ X O M) :
    ∀ (fuel k : ℕ),
      (descentSeq oracle val grad dir upd ls cfg s0 k).iterations = s0.iterations + k →
      ∃ n, k ≤ n ∧
        (descentLoop oracle val grad dir upd ls cfg fuel
          (descentSeq oracle val grad dir upd ls cfg s0 k)).iterations = s0.iterations + n ∧
        (descentLoop oracle val grad dir upd ls cfg fuel
          (descentSeq oracle val grad dir upd ls cfg s0 k)).x =
          (descentSeq oracle val grad dir upd ls cfg s0 n).x ∧
        (descentLoop oracle val grad dir upd ls cfg fuel
          (descentSeq oracle val grad dir upd ls cfg s0 k)).f =
          val (descentSeq oracle val grad dir upd ls cfg s0 n).o ∧
        ∀ j, k ≤ j → j < n → DescentAccepted oracle val grad dir upd ls
          (descentSeq oracle val grad dir upd ls cfg s0 j)
          (descentSeq oracle val grad dir upd ls cfg s0 (j + 1))
  | fuel, k, hk => by
    rw [descentLoop.eq_def]
    dsimp only
    split
    · exact descentLoop_seq_of_stop oracle val grad dir upd ls cfg s0 k _ rfl rfl hk
    · split
      · exact descentLoop_seq_of_stop oracle val grad dir upd ls cfg s0 k _ rfl rfl hk
      · rename_i fuel
        have hseq : descentSeq oracle val grad dir upd ls cfg s0 (k + 1) =
            (descentStep oracle val grad dir upd ls cfg
              (descentSeq oracle val grad dir upd ls cfg s0 k)).1 := rfl
        rcases descentStep_cases oracle val grad dir upd ls cfg
            (descentSeq oracle val grad dir upd ls cfg s0 k) with
          ⟨h2, h1⟩ | ⟨h2, hx, ho, hi⟩ | ⟨hacc, hi, h2 | ⟨h2, -⟩⟩
        · rw [h2]
          dsimp only
          rw [h1]
          exact ⟨k, le_rfl, hk, rfl, rfl, fun _ h1 h2 => absurd h2 (by omega)⟩
        · rw [h2]
          dsimp only
          rw [hx, ho, hi]
          exact ⟨k, le_rfl, hk, rfl, rfl, fun _ h1 h2 => absurd h2 (by omega)⟩
        · rw [h2]
          dsimp only
          rw [← hseq]
          obtain ⟨n, hn, h1, h2, h3, h4⟩ :=
            descentLoop_seq s0 fuel (k + 1) (by rw [hseq, hi, hk]; rfl)
          refine ⟨n, by omega, h1, h2, h3, fun j hj1 hj2 => ?_⟩
          rcases Nat.lt_or_ge j (k + 1) with hj | hj
          · obtain rfl : j = k := by omega
            rw [hseq]
            exact hacc
          · exact h4 j hj hj2
        · rw [h2]
          dsimp only
          rw [← hseq]
          refine ⟨k + 1, by omega, by rw [hseq, hi, hk]; rfl, rfl, rfl, fun j hj1 hj2 => ?_⟩
          obtain rfl : j = k := by omega
          rw [hseq]
          exact hacc

/-- The descent loop from `s0` with no accepted steps yet returns the state number `iterations` of
`descentSeq s0`, and every step before it was accepted by the line search.
Proof: routine (`descentLoop_seq` with `k = 0`). -/
theorem descentLoop_eq_seq (fuel : ℕ) (s0 : DescentState ℝ X O M) (h0 : s0.iterations = 0) :
    (descentLoop oracle val grad dir upd ls cfg fuel s0).x =
        (descentSeq oracle val grad dir upd ls cfg s0
          (descentLoop oracle val grad dir upd ls cfg fuel s0).iterations).x ∧
      (descentLoop oracle val grad dir upd ls cfg fuel s0).f =
        val (descentSeq oracle val grad dir upd ls cfg s0
          (descentLoop oracle val grad dir upd ls cfg fuel s0).iterations).o ∧
      ∀ j < (descentLoop oracle val grad dir upd ls cfg fuel s0).iterations,
        DescentAccepted oracle val grad dir upd ls
          (descentSeq oracle val grad dir upd ls cfg s0 j)
          (descentSeq oracle val grad dir upd ls cfg s0 (j + 1)) := by
  obtain ⟨n, -, hi, hx, hf, hacc⟩ := descentLoop_seq oracle val grad dir upd ls cfg s0 fuel 0 rfl
  rw [descentSeq_zero] at hi hx hf
  rw [h0, zero_add] at hi
  rw [hi]
  exact ⟨hx, hf, fun j hj => hacc j (Nat.zero_le j) hj⟩

omit [AddGroupOps X] [Axpy ℝ X] [Inner ℝ X] in
/-- At `ℝ`, `gradTest` is `0 < gtol ∧ ‖g‖₂ ≤ gtol`.
Proof: routine . -/
theorem gradTest_real (gtol : ℝ) (o : O) :
    gradTest grad gtol o = true ↔ 0 < gtol ∧ ‖grad o‖₂ ≤ gtol := by
  simp [gradTest]

omit [Axpy ℝ X] [Inner ℝ X] in
/-- With the `f`- and `x`-tests off (`ftol = 0`, `xtol = 0`), `stepTest` never passes.
Proof: routine . -/
theorem stepTest_zero (f f' : ℝ) (x x' : X) : stepTest 0 0 f f' x x' = false := by
  simp [stepTest]

end Lawless

section Laws

variable {X : Type} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X]
  [RNorm X ℝ] {O M : Type}

variable (oracle : X → O) (val : O → ℝ) (grad : O → X)
  (dir : M → X → O → Option X) (upd : M → X → O → X → O → M)
  (ls : LineSearch ℝ) (cfg : Config ℝ)

omit [RNorm X ℝ] in
/-- An accepted step keeps the stored oracle output equal to `oracle x`.
Proof: routine (`lineSearch_point`). -/
theorem descentAccepted_o {s s' : DescentState ℝ X O M}
    (h : DescentAccepted oracle val grad dir upd ls s s') (ho : s.o = oracle s.x) :
    s'.o = oracle s'.x := by
  obtain ⟨d, -, -, hx, ho', -⟩ := h
  rw [hx, ho']
  exact (lineSearch_point oracle val grad ls s.x d s.o _ _ ho).2

/-- A step keeps the stored oracle output equal to `oracle x`.
Proof: routine (`descentStep_cases`, `descentAccepted_o`). -/
theorem descentStep_o (s : DescentState ℝ X O M) (ho : s.o = oracle s.x) :
    (descentStep oracle val grad dir upd ls cfg s).1.o =
      oracle (descentStep oracle val grad dir upd ls cfg s).1.x := by
  rcases descentStep_cases oracle val grad dir upd ls cfg s with ⟨-, h⟩ | ⟨-, hx, ho', -⟩ | ⟨h, -⟩
  · rw [h]; exact ho
  · rw [hx, ho']; exact ho
  · exact descentAccepted_o oracle val grad dir upd ls h ho

/-- Every state of `descentSeq` stores the oracle output of its point, if the first one does.
Proof: routine (induction; `descentStep_o`). -/
theorem descentSeq_o (s0 : DescentState ℝ X O M) (ho : s0.o = oracle s0.x) :
    ∀ k, (descentSeq oracle val grad dir upd ls cfg s0 k).o =
      oracle (descentSeq oracle val grad dir upd ls cfg s0 k).x
  | 0 => ho
  | k + 1 => descentStep_o oracle val grad dir upd ls cfg _ (descentSeq_o s0 ho k)

/-- The reported value is the value of the oracle at the returned point: `result.f =
val (oracle result.x)`, if the starting state stores `oracle x`. This gives `minimize_f`.
Proof: routine (`descentLoop_seq` with `k = 0`, `descentSeq_o`). -/
theorem descentLoop_f (fuel : ℕ) (s0 : DescentState ℝ X O M) (ho : s0.o = oracle s0.x) :
    (descentLoop oracle val grad dir upd ls cfg fuel s0).f =
      val (oracle (descentLoop oracle val grad dir upd ls cfg fuel s0).x) := by
  obtain ⟨n, -, -, hx, hf, -⟩ := descentLoop_seq oracle val grad dir upd ls cfg s0 fuel 0 rfl
  rw [descentSeq_zero] at hx hf
  rw [hf, hx, descentSeq_o oracle val grad dir upd ls cfg s0 ho n]

/-- A `.converged` exit with the `f`- and `x`-tests off (`ftol = 0`, `xtol = 0`) passed the gradient
test at the returned point: `‖grad (oracle result.x)‖₂ ≤ gtol`, if the starting state stores
`oracle x`. This gives `minimize_converged`.
Proof: routine (induction on the fuel; `descentStep_cases`, `stepTest_zero`, `gradTest_real`). -/
theorem descentLoop_converged (hf : cfg.ftol = 0) (hx : cfg.xtol = 0) :
    ∀ (fuel : ℕ) (s : DescentState ℝ X O M), s.o = oracle s.x →
      (descentLoop oracle val grad dir upd ls cfg fuel s).status = .converged →
      ‖grad (oracle (descentLoop oracle val grad dir upd ls cfg fuel s).x)‖₂ ≤
        cfg.gtol
  | fuel, s, ho, hc => by
    rw [descentLoop.eq_def] at hc ⊢
    dsimp only at hc ⊢
    by_cases hg : gradTest grad cfg.gtol s.o = true
    · simp only [hg, ↓reduceIte]
      rw [← ho]
      exact ((gradTest_real grad cfg.gtol s.o).1 hg).2
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      cases fuel with
      | zero => simp at hc
      | succ fuel =>
        rcases descentStep_cases oracle val grad dir upd ls cfg s with
          ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨-, -, h2 | ⟨-, hst⟩⟩
        · rw [h2] at hc ⊢; simp at hc
        · rw [h2] at hc ⊢; simp at hc
        · rw [h2] at hc ⊢
          exact descentLoop_converged hf hx fuel _
            (descentStep_o oracle val grad dir upd ls cfg s ho) hc
        · rw [hf, hx, stepTest_zero] at hst
          exact absurd hst (by decide)

omit [RNorm X ℝ] in
/-- An accepted step with an Armijo line search (`backtracking`, `strongWolfe`) does not increase
the value: `val (oracle s'.x) ≤ val (oracle s.x)`, if `s` stores `oracle s.x`.
Proof: routine (`lineSearch_le`, `lineSearch_point`). -/
theorem descentAccepted_le (hls : ls.Armijo) {s s' : DescentState ℝ X O M}
    (h : DescentAccepted oracle val grad dir upd ls s s') (ho : s.o = oracle s.x) :
    val (oracle s'.x) ≤ val (oracle s.x) := by
  rw [← descentAccepted_o oracle val grad dir upd ls h ho, ← ho]
  obtain ⟨d, -, hok, -, ho', -⟩ := h
  rw [ho']
  exact lineSearch_le oracle val grad ls hls s.x d s.o _ _ ho hok

omit [RNorm X ℝ] in
/-- An accepted step with the fixed step `α` is `s'.x = s.x + α • d`, where `d` is the direction
the direction function gave at `s`.
Proof: routine (`axpy_trial`). -/
theorem descentAccepted_fixed (α : ℝ) {s s' : DescentState ℝ X O M}
    (h : DescentAccepted oracle val grad dir upd (.fixed α) s s') :
    ∃ d, dir s.mem s.x s.o = some d ∧ s'.x = s.x + α • d := by
  obtain ⟨d, hd, -, hx, -⟩ := h
  exact ⟨d, hd, hx.trans (axpy_trial α d s.x)⟩

/-- With an Armijo line search (`backtracking`, `strongWolfe`), the points `xs k` of `descentSeq`
start at `x0`, the value does not increase along them up to the returned point, and the returned
point is `xs iterations`, if the starting state stores `oracle x0` and has no steps yet. This gives
`minimize_antitone`.
Proof: routine (`descentLoop_eq_seq`, `descentAccepted_le`, `descentSeq_o`). -/
theorem descentLoop_antitone (hls : ls.Armijo) (fuel : ℕ) (s0 : DescentState ℝ X O M)
    (ho : s0.o = oracle s0.x) (h0 : s0.iterations = 0) :
    ∃ xs : ℕ → X, xs 0 = s0.x ∧
      (∀ k < (descentLoop oracle val grad dir upd ls cfg fuel s0).iterations,
        val (oracle (xs (k + 1))) ≤ val (oracle (xs k))) ∧
      (descentLoop oracle val grad dir upd ls cfg fuel s0).x =
        xs (descentLoop oracle val grad dir upd ls cfg fuel s0).iterations := by
  obtain ⟨hx, -, hacc⟩ := descentLoop_eq_seq oracle val grad dir upd ls cfg fuel s0 h0
  refine ⟨fun k => (descentSeq oracle val grad dir upd ls cfg s0 k).x, rfl, fun k hk => ?_, hx⟩
  exact descentAccepted_le oracle val grad dir upd ls hls (hacc k hk)
    (descentSeq_o oracle val grad dir upd ls cfg s0 ho k)

/-- With the fixed step `α`, the points `xs k` and memories `ms k` of `descentSeq` start at `x0`,
every step up to the returned point is `xs (k + 1) = xs k + α • d` where the direction function
gave `some d` at step `k`, and the returned point is `xs iterations`, if the starting state stores
`oracle x0` and has no steps yet. This gives `minimize_gradientDescent_fixed_eq` and
`minimizeNewton_step`.
Proof: routine (`descentLoop_eq_seq`, `descentAccepted_fixed`, `descentSeq_o`). -/
theorem descentLoop_fixed (α : ℝ) (fuel : ℕ) (s0 : DescentState ℝ X O M)
    (ho : s0.o = oracle s0.x) (h0 : s0.iterations = 0) :
    ∃ (xs : ℕ → X) (ms : ℕ → M), xs 0 = s0.x ∧ ms 0 = s0.mem ∧
      (∀ k < (descentLoop oracle val grad dir upd (.fixed α) cfg fuel s0).iterations,
        ∃ d, dir (ms k) (xs k) (oracle (xs k)) = some d ∧ xs (k + 1) = xs k + α • d) ∧
      (descentLoop oracle val grad dir upd (.fixed α) cfg fuel s0).x =
        xs (descentLoop oracle val grad dir upd (.fixed α) cfg fuel s0).iterations := by
  obtain ⟨hx, -, hacc⟩ := descentLoop_eq_seq oracle val grad dir upd (.fixed α) cfg fuel s0 h0
  refine ⟨fun k => (descentSeq oracle val grad dir upd (.fixed α) cfg s0 k).x,
    fun k => (descentSeq oracle val grad dir upd (.fixed α) cfg s0 k).mem, rfl, rfl,
    fun k hk => ?_, hx⟩
  rw [← descentSeq_o oracle val grad dir upd (.fixed α) cfg s0 ho k]
  exact descentAccepted_fixed oracle val grad dir upd α (hacc k hk)

/-- With the fixed step `α`, all tolerances `0` and a direction function that never returns
`none`, the loop takes all `fuel` steps: `iterations = s.iterations + fuel`.
Proof: routine (induction on the fuel; `gradTest_real`, `stepTest_zero`). -/
theorem descentLoop_fixed_iterations (α : ℝ) (hg : cfg.gtol = 0) (hf : cfg.ftol = 0)
    (hx : cfg.xtol = 0) (hdir : ∀ m x o, dir m x o ≠ none) :
    ∀ (fuel : ℕ) (s : DescentState ℝ X O M),
      (descentLoop oracle val grad dir upd (.fixed α) cfg fuel s).iterations = s.iterations + fuel
  | fuel, s => by
    have hgt : gradTest grad cfg.gtol s.o = false := by
      rw [hg]; simp [gradTest]
    rw [descentLoop.eq_def]
    dsimp only
    simp only [hgt, Bool.false_eq_true, ↓reduceIte]
    cases fuel with
    | zero => rfl
    | succ fuel =>
      dsimp only
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hdir s.mem s.x s.o)
      have hstep : descentStep oracle val grad dir upd (.fixed α) cfg s =
          ({ x := s.x + α • d, o := oracle (s.x + α • d),
             mem := upd s.mem s.x s.o (s.x + α • d) (oracle (s.x + α • d)),
             iterations := s.iterations + 1, evals := s.evals + 1 }, none) := by
        unfold descentStep
        rw [hd]
        dsimp only [lineSearch, lsFixed]
        rw [hf, hx, stepTest_zero]
        simp only [axpy_trial]
        rfl
      rw [hstep]
      dsimp only
      rw [descentLoop_fixed_iterations α hg hf hx hdir fuel _]
      change s.iterations + 1 + fuel = _
      omega

end Laws

end SciLean.Spec.Optim
