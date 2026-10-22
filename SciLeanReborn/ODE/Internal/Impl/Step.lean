module

public import SciLeanReborn.ODE.Types
public import SciLeanReborn.Basic

/-!
# ODE: the single Runge–Kutta step

The explicit Runge–Kutta step with a Butcher tableau on the in-place path: the stages are
`kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)` with the right-hand side `f t x dx` writing its result
into the scratch buffer `dx`, and the result is `x + h • ∑ᵢ bᵢ • kᵢ`.

The kernels `stages` and `combine` work on caller-owned buffers: one buffer per stage, one for the
stage argument. Each stage argument is built in place by `copyInto` and `axpy`, so a step makes
no allocation besides the buffers (`stepWith` allocates them once per call; the adaptive and
fixed-step solvers of the later phases allocate them once per solve).

-- GAP(N11): product-index access `a[(i, j)]` is slow at run time, so `stages` reads the matrix
`a` through the flat row-major copy `a.reindex` (the entry `(i, j)` at `i * s + j`).
-/

@[expose] public section

namespace SciLeanReborn.Impl.ODE

open NumLean
open SciLeanReborn.ODE (Tableau Method)

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- The copy by value, `copyInto x dst = x`: the result shares `x`, and the next in-place write
copies it. It is lawful (`LawfulCopyInto`, by `rfl`). The pure entry points (`step`, `stepError`,
`solveFixed`) run the in-place kernels with it, so they need no `CopyInto` of the state (settled 8);
they allocate a fresh buffer after each copy, but compute bitwise the same values. -/
@[instance_reducible] def copyByValue {X : Type} : CopyInto X := ⟨fun x _ => x⟩

/-- The flat row-major index `i * s + j` of the entry `(i, j)` of an `s × s` matrix. -/
@[inline] def flatIndex (s i j : ℕ) (hi : i < s) (hj : j < s) : Fin (s * s) :=
  ⟨i * s + j, calc
    i * s + j < i * s + s := Nat.add_lt_add_left hj _
    _ = (i + 1) * s := by rw [Nat.succ_mul]
    _ ≤ s * s := Nat.mul_le_mul_right s hi⟩

/-- The argument of stage `i`: `x + ∑ⱼ<ᵢ (h * aᵢⱼ) • kⱼ`, written into the buffer `arg` (the old
contents of `arg` are not read; `arg` is reused when it is unique). `a` is the flat row-major
copy of the matrix `aᵢⱼ`, and only the entries `j < i` are read. -/
def stageArg [CopyInto X] {s : ℕ} (a : R^[s * s]) (h : R) (ks : Vector X s) (x : X)
    (i : ℕ) (hi : i < s) (arg : X) : X := Id.run do
  let mut arg := CopyInto.copyInto x arg
  for_all_fast hj : j in 0...i do
    have hj' : j < s := Nat.lt_trans (Std.Rco.mem_iff.mp hj).2 hi
    arg := Axpy.axpy (h * a.get (flatIndex s i j hi hj')) (ks[j]'hj') arg
  return arg

/-- The stage loop of `stages`, `fuel` stages left from stage `i` (structural recursion on
`fuel`). -/
def stagesLoop [CopyInto X] {s : ℕ} (a : R^[s * s]) (c : R^[s]) (f : R → X → X → X) (t h : R)
    (x : X) : (fuel i : ℕ) → Vector X s → X → Vector X s × X
  | 0, _, ks, arg => (ks, arg)
  | fuel + 1, i, ks, arg =>
    if hi : i < s then
      let arg := stageArg a h ks x i hi arg
      -- The buffer of stage `i` is taken out of `ks` (the stage argument takes its place, `f`
      -- only reads it) so that it stays unique while `f` writes into it.
      let (ki, ks) := ks.swapAt i arg hi
      let ki := f (t + c.get ⟨i, hi⟩ * h) arg ki
      stagesLoop a c f t h x fuel (i + 1) (ks.set i ki hi) arg
    else (ks, arg)

/-- The stages `i0, …, s - 1` of the step of `tab` from `(t, x)` with step `h`, in order, for an
in-place right-hand side `f t x dx` (it returns `f t x` written into the buffer `dx`). The vector
`ks` holds one buffer per stage and `arg` is the buffer of the stage argument; the stages below
`i0` are taken as given in `ks` (an FSAL method starts at `i0 = 1` with its first stage already
there). Returns the updated `ks` and the scratch buffer `arg`, which the caller can reuse. The
buffers are updated in place when they are unique. -/
def stages [CopyInto X] {s : ℕ} (tab : Tableau R s) (f : R → X → X → X) (t h : R) (x : X)
    (i0 : ℕ) (ks : Vector X s) (arg : X) : Vector X s × X :=
  stagesLoop (tab.a.reindex (J := Fin (s * s))) tab.c f t h x (s - i0) i0 ks arg

/-- `x + h • ∑ᵢ wᵢ • ksᵢ`, written into the buffer `dst` (`copyInto` of `x`, then one `axpy` with
`h * wᵢ` per stage). The old contents of `dst` are not read; `dst` is reused when it is unique. -/
def combine [CopyInto X] {s : ℕ} (w : R^[s]) (h : R) (ks : Vector X s) (x dst : X) : X :=
  Id.run do
    let mut dst := CopyInto.copyInto x dst
    for_all_fast hi : i in 0...s do
      have hi' : i < s := (Std.Rco.mem_iff.mp hi).2
      dst := Axpy.axpy (h * w.get ⟨i, hi'⟩) (ks[i]'hi') dst
    return dst

/-- `x + h • ∑ᵢ wᵢ • ksᵢ`, written into the buffer of `x` itself: `combine` without the leading
`copyInto` (one `axpy` with `h * wᵢ` per stage, in the same order), so a step that ends with
`addCombination tab.b h ks x` gives bitwise the state of `step`. `x` is reused when it is unique. -/
def addCombination {s : ℕ} (w : R^[s]) (h : R) (ks : Vector X s) (x : X) : X :=
  Id.run do
    let mut x := x
    for_all_fast hi : i in 0...s do
      have hi' : i < s := (Std.Rco.mem_iff.mp hi).2
      x := Axpy.axpy (h * w.get ⟨i, hi'⟩) (ks[i]'hi') x
    return x

/-- One step of the tableau `tab` from `(t, x)` with step `h` for an in-place right-hand side
`f t x dx`: the stages (`stages`) and the result `x + h • ∑ᵢ bᵢ • kᵢ` (`combine`). The buffers (one
per stage and one scratch, reused for the result) are allocated once, by this call. -/
def stepWith [CopyInto X] {s : ℕ} (tab : Tableau R s) (f : R → X → X → X) (t h : R) (x : X) :
    X :=
  let (ks, arg) := stages tab f t h x 0 (Vector.replicate s (0 : X)) (0 : X)
  combine tab.b h ks x arg

/-- One step of `method` from `(t, x)` with step `h`, by the Butcher formula of `method.tableau`:
the implementation of `ODE.step`, whose docstring is the contract. The right-hand side is wrapped
as an in-place one that ignores the scratch buffer (`stepWith`). -/
def step (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  letI : CopyInto X := copyByValue
  stepWith method.tableau (fun t x _ => f t x) t h x

end SciLeanReborn.Impl.ODE
