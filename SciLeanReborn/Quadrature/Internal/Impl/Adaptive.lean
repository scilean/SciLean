module

public import SciLeanReborn.Quadrature.Types
public import SciLeanReborn.Quadrature.Internal.Impl.Rule
public import SciLeanReborn.Quadrature.Internal.Impl.Gauss
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Scalar

/-!
# Adaptive and improper integration

Implementations of `integrate` and `integrateOn`; see their docstrings for the contract.

-- GAP(N13): NumLean has no growable tensor or priority queue, so the subintervals of `integrate`
are a Lean `Array (Segment R Y)` used as a binary max-heap on the error estimate, with local
`siftUp`/`siftDown` built only from `Array.swap`, `Array.push` and `Array.pop`.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Quad

open NumLean SciLeanReborn.Quad SciLeanReborn.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- A subinterval `[l, r]` of `integrate` with its Kronrod value `K` and its error estimate
`err = ‖K - G‖` (`G` the Gauss value). -/
structure Segment (R Y : Type) where
  /-- Left endpoint. -/
  l : R
  /-- Right endpoint. -/
  r : R
  /-- The Kronrod rule on `[l, r]`. -/
  K : Y
  /-- `‖K - G‖`, the Gauss rule `G` on `[l, r]`. -/
  err : R

namespace SegmentHeap

variable {Y : Type}

/-- Restores the max-heap order on `err` after the element at `i` grew (or was pushed): swaps it
with its parent `(i - 1)/2` while the parent's `err` is smaller. GAP(N13). -/
def siftUp (a : Array (Segment R Y)) (i : ℕ) (hi : i < a.size) : Array (Segment R Y) :=
  if h0 : i = 0 then a
  else
    have hp : (i - 1) / 2 < a.size := by omega
    if rlt a[(i - 1) / 2].err a[i].err then
      siftUp (a.swap ((i - 1) / 2) i) ((i - 1) / 2) (by simp [Array.size_swap]; omega)
    else a
termination_by i
decreasing_by omega

/-- Restores the max-heap order on `err` after the element at `i` shrank (or was moved to the
root): swaps it with its larger child while that child's `err` is larger. GAP(N13). -/
def siftDown (a : Array (Segment R Y)) (i : ℕ) : Array (Segment R Y) :=
  if hl : 2 * i + 1 < a.size then
    have hi : i < a.size := by omega
    let c : {c : ℕ // i < c ∧ c < a.size} :=
      if hr : 2 * i + 2 < a.size then
        if rlt a[2 * i + 1].err a[2 * i + 2].err then ⟨2 * i + 2, by omega, hr⟩
        else ⟨2 * i + 1, by omega, hl⟩
      else ⟨2 * i + 1, by omega, hl⟩
    match c with
    | ⟨c, hic, hc⟩ =>
      if rlt a[i].err a[c].err then siftDown (a.swap i c hi hc) c
      else a
  else a
termination_by a.size - i
decreasing_by simp only [Array.size_swap]; omega

/-- Adds a segment to the heap. GAP(N13). -/
def push (a : Array (Segment R Y)) (s : Segment R Y) : Array (Segment R Y) :=
  siftUp (a.push s) a.size (by simp)

/-- Removes the segment with the largest `err`: the root is swapped with the last element, popped,
and the new root sifted down. GAP(N13). -/
def popMax (a : Array (Segment R Y)) (h : 0 < a.size) : Segment R Y × Array (Segment R Y) :=
  let top := a[0]
  (top, siftDown (a.swap 0 (a.size - 1) h (by omega)).pop 0)

end SegmentHeap

variable {Y : Type} [AddGroupOps Y] [SMul R Y] [RNorm Y R]

/-- The segment `[l, r]` with its Kronrod value `K = Rule.apply k f l r` and Gauss value
`G = Rule.apply g f l r`, `err = ‖K - G‖`. When `shared` (the Gauss nodes are the odd-indexed
Kronrod nodes), `f` is evaluated once per Kronrod node, `2n + 1` evaluations, and the Gauss sum
reuses the odd-indexed values (in the same order as `Rule.apply`); otherwise both rules are
applied, `3n + 1` evaluations. -/
def evalSegment {n : ℕ} (g : Quad.Rule R n) (k : Quad.Rule R (2 * n + 1)) (shared : Bool)
    (f : R → Y) (l r : R) : Segment R Y :=
  if shared then
    let mid : R := (l + r) / 2
    let half : R := (r - l) / 2
    let acc : Y × Y := Id.run do
      let mut accK : Y := 0
      let mut accG : Y := 0
      for_all_fast hj : j in 0...(2 * n + 1) do
        have hj' : j < 2 * n + 1 := (Std.Rco.mem_iff.mp hj).2
        let fx := f (mid + half * k.nodes.get ⟨j, hj'⟩)
        accK := accK + k.weights.get ⟨j, hj'⟩ • fx
        if hodd : j % 2 = 1 then
          accG := accG + g.weights.get ⟨j / 2, by omega⟩ • fx
      return (accK, accG)
    let K : Y := half • acc.1
    let G : Y := half • acc.2
    { l, r, K, err := RNorm.rnorm (K - G) }
  else
    let K : Y := Rule.apply k f l r
    let G : Y := Rule.apply g f l r
    { l, r, K, err := RNorm.rnorm (K - G) }

/-- The sums `(∑ K, ∑ err)` over the segments, in array order (a re-summation pass). -/
def sumSegments (a : Array (Segment R Y)) : Y × R := Id.run do
  let mut v : Y := 0
  let mut e : R := 0
  for_all_fast hi : i in 0...a.size do
    have hi' : i < a.size := (Std.Rco.mem_iff.mp hi).2
    let s := a[i]
    v := v + s.K
    e := e + s.err
  return (v, e)

/-- The bisection loop of `integrate` with `fuel` bisections left (structural recursion on `fuel`,
so that `Spec` can unfold it). Each pass re-sums the heap into `(value, err)`, then: (i) stops
with `.converged` if `err ≤ atol + rtol * ‖value‖`; (ii) else stops with `.maxSubintervals` if
`maxSub ≤ heap.size`; (iii) else (fuel left, heap nonempty) pops the segment with the largest
`err`, bisects it at its midpoint, pushes both halves and continues. The returned `value` and
`errorEstimate` are those of the last test, and `subintervals = heap.size`. -/
def integrateLoop {n : ℕ} (g : Quad.Rule R n) (k : Quad.Rule R (2 * n + 1)) (shared : Bool)
    (f : R → Y) (atol rtol : R) (maxSub perSeg : ℕ) (fuel : ℕ) (heap : Array (Segment R Y))
    (evals : ℕ) : Result R Y :=
  let sums := sumSegments heap
  let value := sums.1
  let err := sums.2
  if rle err (atol + rtol * RNorm.rnorm value) then
    { value, errorEstimate := err, status := .converged, subintervals := heap.size, evals }
  else if maxSub ≤ heap.size then
    { value, errorEstimate := err, status := .maxSubintervals, subintervals := heap.size, evals }
  else
    match fuel with
    | 0 =>
      { value, errorEstimate := err, status := .maxSubintervals, subintervals := heap.size,
        evals }
    | fuel + 1 =>
      if h : 0 < heap.size then
        let p := SegmentHeap.popMax heap h
        let s := p.1
        let m : R := (s.l + s.r) / 2
        let heap := SegmentHeap.push p.2 (evalSegment g k shared f s.l m)
        let heap := SegmentHeap.push heap (evalSegment g k shared f m s.r)
        integrateLoop g k shared f atol rtol maxSub perSeg fuel heap (evals + 2 * perSeg)
      else
        { value, errorEstimate := err, status := .maxSubintervals, subintervals := heap.size,
          evals }

/-- `integrate` for `a ≠ b` in the given orientation: the pair `gaussKronrod cfg.order` is built
once, one segment `[a, b]`, then `integrateLoop` with `fuel = cfg.maxSubintervals` (enough: each
bisection adds one segment, and the loop stops at `cfg.maxSubintervals` of them). -/
def integrateOriented (f : R → Y) (a b : R) (cfg : Config R) : Result R Y :=
  let n := cfg.order
  let gk : Quad.Rule R n × Quad.Rule R (2 * n + 1) := Rule.gaussKronrod n
  let g := gk.1
  let k := gk.2
  let shared : Bool :=
    Nat.all n fun j hj => req (g.nodes.get ⟨j, hj⟩) (k.nodes.get ⟨2 * j + 1, by omega⟩)
  let perSeg : ℕ := if shared then 2 * n + 1 else 3 * n + 1
  let s0 := evalSegment g k shared f a b
  integrateLoop g k shared f cfg.atol cfg.rtol cfg.maxSubintervals perSeg cfg.maxSubintervals
    #[s0] perSeg

/-- Adaptive Gauss–Kronrod integration over `[a, b]`. Implements `Quad.integrate`; its docstring is
the contract.

* `a = b` (`req`): value `0`, error estimate `0`, `0` subintervals, `0` evaluations; the status is
  the stopping test below on these numbers, so `.converged` unless the tolerance
  `cfg.atol + cfg.rtol * ‖0‖ = cfg.atol` is negative (then `.maxSubintervals`: it cannot be met).
* `b < a`: `integrate f b a cfg` with the value negated.
* Otherwise the pair `(G, K) := gaussKronrod cfg.order` is built once and `[a, b]` is the first
  segment. Every segment stores `K` and `‖K - G‖` on it. When the Gauss nodes are the odd-indexed
  Kronrod nodes (checked once, true for the default `order = 7`), a segment costs `2n + 1`
  evaluations of `f`, otherwise `3n + 1`; `evals` counts them.
* Loop: the heap is re-summed into `value = ∑ K` and `errorEstimate = ∑ ‖K - G‖` (a fresh pass
  each time, so the sums never drift by subtracting the removed segment); stop with `.converged`
  if `errorEstimate ≤ cfg.atol + cfg.rtol * ‖value‖`, else with `.maxSubintervals` if there are
  `≥ cfg.maxSubintervals` segments, else bisect the segment with the largest estimate at its
  midpoint and repeat. The result is that of the last test. The re-summation costs `O(m)`
  additions per bisection with `m ≤ cfg.maxSubintervals` segments.
* The segments are a binary max-heap on the estimate in an `Array` (GAP(N13)). -/
def integrate (f : R → Y) (a b : R) (cfg : Config R := {}) : Result R Y :=
  if req a b then
    let value : Y := 0
    let err : R := 0
    { value, errorEstimate := err,
      status := if rle err (cfg.atol + cfg.rtol * RNorm.rnorm value) then .converged
        else .maxSubintervals,
      subintervals := 0, evals := 0 }
  else if rlt b a then
    let res := integrateOriented f b a cfg
    { res with value := -res.value }
  else integrateOriented f a b cfg

/-- Integration over a possibly unbounded interval. Implements `Quad.integrateOn`; its docstring is
the contract.

Every domain is mapped onto a bounded interval and handed to `integrate f' lo hi cfg` with the same
`cfg`, so the result is that of `integrate`:
* `.Icc a b`: `f` on `[a, b]`;
* `.Ici a`: `x = a + t / (1 - t)`, `t ∈ [0, 1)`, with `f'(t) = (1 / (1 - t)²) • f x`;
* `.Iic b`: `x = b - t / (1 - t)`, `t ∈ [0, 1)`, with `f'(t) = (1 / (1 - t)²) • f x`;
* `.univ`: `x = t / (1 - t²)`, `t ∈ (-1, 1)`, with `f'(t) = ((1 + t²) / (1 - t²)²) • f x`.
Squares are written as products. The endpoints `t = 1` and `t = ±1`, where the substitution is
singular, are never evaluated: the Kronrod nodes are interior. -/
def integrateOn (f : R → Y) (d : Interval R) (cfg : Config R := {}) : Result R Y :=
  match d with
  | .Icc a b => integrate f a b cfg
  | .Ici a => integrate (fun t => (1 / ((1 - t) * (1 - t))) • f (a + t / (1 - t))) 0 1 cfg
  | .Iic b => integrate (fun t => (1 / ((1 - t) * (1 - t))) • f (b - t / (1 - t))) 0 1 cfg
  | .univ =>
    integrate (fun t => ((1 + t * t) / ((1 - t * t) * (1 - t * t))) • f (t / (1 - t * t)))
      (-1) 1 cfg

end SciLeanReborn.Impl.Quad
