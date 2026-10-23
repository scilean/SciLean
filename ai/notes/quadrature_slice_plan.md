# Quadrature vertical slice: statement categories for composite rules (2026-10-22)

Owner decision of 2026-10-22 (Tomáš): the statement categories of `design.md` §2.2 are tried on one
topic before anything else adopts them: **composite fixed-rule quadrature** (`Rule.apply`,
`Rule.composite` of a `Rule R n` on `m` equal subintervals). Rules are data with an "exact up to
degree `d`" property; adaptive integration (`integrate`) and the computation of Gauss–Legendre
nodes are out of scope. The slice is a pilot: its last phase reports whether the convention is
worth rolling out, and how.

Read first: `ai/notes/design.md` §2.2 (the categories) and §2.1, `README.md` (public layer vs
`Internal/`), `SciLean/Quadrature.lean` and its files, NumLean's `NumLean/Interfaces/Rounding/ROps.lean`
and `NumLean/Mathlib/Rounding/` (the standard-model toolkit: `IsRoundingModel`, `gamma`,
`foldl_add_error_le`). NumLean is pinned at `5c09e15`: never change the pin.

## Design rules (fixed)

1. **One topic, five files plus the entry points in `Basic.lean`.** The topic is `Composite` in the
   Quadrature area. (Changed in the PR 17 review, round 2: first there was a sixth file
   `Quadrature/Composite.lean` with `Rule.apply`, `Rule.composite`; they are back in
   `Quadrature/Basic.lean`, and a topic needs no `Topic.lean`.) The files are `CompositeSpec.lean` (exact semantics at `ℝ`: `Rule.apply_eq`, `composite_eq`,
   moved from `Spec.lean`), `CompositeConsistency.lean`, `CompositeStability.lean`,
   `CompositeConvergence.lean`, `CompositeRounding.lean`. The problem's sensitivity (of `∫ x in a..b,
   g x` to `g`) is one statement in `Quadrature/IntegralSensitivity.lean`, cited by the stability
   file, not repeated. Everything else in the area (`integrate`, `integrateOn`, the rule
   constructors, Gauss–Legendre certificates) stays where it is: **no other topic is reorganized.**
2. **Public files hold statements only** (one-line delegations into `Internal/`, at most 300 lines,
   docstring per theorem saying what it means and how it is proved: `Proof: routine/hard/by
   definition`). Proofs go to `Quadrature/Internal/{Theory,Spec}/` as today; the rounding proofs to
   `Internal/Spec/CompositeRounding.lean` (they relate the implementation to the mathematics).
3. **Spec at `ℝ` is kept** even where the rounding bound at `u = η = 0` implies it (design §2.2).
4. **Rounding is generic** over NumLean's laws: `[LawfulRoundingROps R]` (and the exact laws it
   needs), constants `unitRoundoff R`, `underflowBound R`; `Float`/`Float32` only through their
   instances, never by name in a statement. The integrand's evaluation error is a **hypothesis**
   (no special functions, no `ElementaryFnAccuracy` in this slice). Bounds are conditional on a
   finite result (`ROps.IsFinite`), as NumLean's are.
5. **Only order-independent float facts** (project rule, NumLean rounding plan rule 1): error
   bounds and finiteness; no identities that pin an evaluation order. A bound may use the loop
   structure of `composite` (sequential sums), not a particular association of `+` inside a rule.
6. **Statements readable** (project rules): `let`-named constants (`h`, `W := ∑ |wᵢ|`), named
   binders before the colon, shared binders in `variable`, `R^[n]` with `x[i]`, no hand-flattened
   indices.
7. Renames and moves are recorded in the `### Moved and renamed` table below (old → new) for
   downstream users (SciLeanFEM imports `Quadrature`).

## Phase 1: Layout, Spec, Consistency, Stability, Convergence at ℝ [done]

- Create the topic files of rule 1; move `apply`/`composite` and their `_eq` statements; update the
  umbrella `SciLean/Quadrature.lean` (map of the area, now naming the topic files) and imports.
  *Done (s1):* the seven files existed and were imported by the umbrella; `Spec` imported `Composite` (since removed, PR 17 review round 2);
  `CompositeRounding` is still a declaration-free stub (Phase 2).
- **Consistency.** `Rule.ExactToDegree (r : Rule ℝ n) (d : ℕ) : Prop` (`r.apply p (-1) 1 = ∫ x in
  -1..1, p x` for every polynomial of degree `≤ d`), with the instances that already follow from
  the area: trapezoid (`d = 1`), Simpson (`d = 3`), the exact Gauss–Legendre rule (`2n - 1`, from
  `Theory.Quad.gaussLegendre_exact`); the one-panel (local) error of a rule exact to degree `d`:
  `O(h^{d+2})` with the `(d+1)`-th derivative bound (Peano kernel or Taylor with remainder).
  *Done (s3):* `Rule.ExactToDegree` is the unfolded predicate on `Rule ℝ n`; the three instances are
  `Rule.trapezoid_exactToDegree`, `Rule.simpson_exactToDegree`, `Rule.exactToDegree_of_gaussLegendre`
  (the proofs are in `Internal/Theory/Exactness.lean`; `Spec.Quad.exactToDegree_iff` relates the
  predicate to `Theory.Quad.ExactToDegree` at the rule's nodes and weights).
  *Done (s4):* `Rule.apply_error_le` (Taylor with remainder at `a`) has the constant
  `(W / 2 + 1) / d!`: `‖r.apply f a b - ∫ₐᵇ f‖ ≤ (W / 2 + 1) / d! * (b - a)^(d+2) * M`
  (not sharp; for Simpson, `W = 2`, it is `(b - a)⁵ / 3 * M` against the sharp `/ 2880`).
- **Stability.** Perturbation of the integrand: `‖composite r m f a b - composite r m g a b‖ ≤
  (b - a) / 2 * W * sup ‖f - g‖` with `W = ∑ |wᵢ|` (`= 2` for positive weights summing to 2),
  and of the rule data (nodes, weights within `δ`); the statement cites
  `IntegralSensitivity` for the exact problem.
  *Done (s2, s5, s6):* `integral_sub_integral_le` (stated in `‖·‖`),
  `Rule.composite_sub_composite_le` (+ `_of_nonneg`), `Rule.composite_perturb_le`; the proofs are in
  `Internal/Theory/{Sensitivity,Stability}.lean`, stated for any seminorm and instantiated at
  `normSeminorm ℝ Y` by the public statements. For `m = 0` the bounds hold as `≤` (left side `0`).
- **Convergence.** The generic composite theorem: a rule exact to degree `d` with weight sum `W`
  gives `‖composite r m f a b - ∫ x in a..b, f x‖ ≤ C(d, W) * (b - a) * h^{d+1} * M` for
  `‖f^{(d+1)}‖ ≤ M`, `h = (b - a) / m`. The existing `Rule.trapezoid_composite_error_le` and
  `Rule.gaussLegendre_composite_error_le` move here and are kept (their sharper constants), stated
  as instances of the pattern where possible.
  *Done (s7):* `Rule.composite_error_le` with `C(d, W) = (W / 2 + 1) / d!` and `h = (b - a) / m`
  (`Internal/Theory/CompositeError.lean`: split into panels, apply the s4 local bound). The two moved
  bounds keep their constants (their statements changed to `‖·‖` in the PR 17 review, see below); their docstrings present them as the instances `d = 1` and
  `d = 2n - 1` with their sharper constants.
- Tests: the existing quadrature tests keep passing; one test per new public statement that
  instantiates it at `ℝ` and at `ℝ^[J]`.
  *Done:* `SciLeanTests/QuadratureComposite.lean` (Simpson as the test rule, `#print axioms` guards).

Workflow-step-build: changed

**Exit criterion:** library and tests build with zero warnings beyond the allowed `Proof: hard`
sorries; the six topic files and `IntegralSensitivity.lean` exist, each under 300 lines, with
statements only; no other topic of the area changed; the moved-names table is complete. Stop for
the owner's review of the layout before Phase 2.

## Phase 2: Rounding [done]

- `CompositeRounding.lean`: for `[LawfulRoundingROps R]`, `r : Rule R n`, `f : R → R`, an exact
  `g : ℝ → ℝ` with the evaluation hypothesis `∀ x, |toReal (f x) - g (toReal x)| ≤ εf` (and `g`
  Lipschitz with constant `L`, for the rounded evaluation points), and a finite result:
  `|toReal (r.composite m f a b) - compositeℝ (toReal r) m g (toReal a) (toReal b)| ≤ bound`,
  where `compositeℝ` is the same rule with the real nodes and weights (`toReal` of each), and
  `bound` is explicit in `u = unitRoundoff R`, `η = underflowBound R`, `n`, `m`, `W`, `εf`, `L`,
  `(b - a)` and `sup |g|` (`gamma u k` notation from NumLean). At `u = η = εf = 0` it gives
  `CompositeSpec` (a corollary stating this).
- The headline statement: computed value vs `∫ x in a..b, g x` ≤ Convergence term + Rounding term +
  rule-data term (the distance of the rule's real nodes and weights to an exact rule, as the
  Gauss–Legendre certificate provides).
- Proofs in `Internal/Spec/CompositeRounding.lean` from NumLean's toolkit (standard model,
  `foldl_add_error_le`), no `sorry`: this is the part that is expected to take long; if a step is
  out of reach, state it as a named `Prop` with "stated, not proved" (design §2.1) and say so in
  the plan note, never `sorry`.
- Tests at `Float`: composite trapezoid and 5-point Gauss–Legendre on `exp` and on a polynomial of
  degree `≤ d`; the observed error against a reference (exact for the polynomial, a high-order
  `ℝ`-free reference for `exp`) is below the bound evaluated in `Float` with a safety factor.

**Exit criterion:** library and tests build with zero warnings beyond the allowed ones; the bound and
the headline statement are proved, or named `Prop`s with a recorded reason; the `Float` tests pass.

*Done (s1–s8):* the `composite` bound, its exact-arithmetic corollary and the headline statement are
proved outright, with no named `Prop`. Public (`CompositeRounding.lean`, namespace
`SciLean.Quad`): `Rule.toReal` (a `protected` `abbrev` of `Spec.Quad.Rule.toReal`, the rule with the real image of
nodes and weights), `Rule.CompositeFinite`, `Rule.composite_rounding_le`,
`Rule.composite_rounding_eq_of_exact` and `Rule.composite_rounding_integral_le`. With `u, η`,
`H = b̂ - â`, `A = |â| + |b̂|`, `W = ∑ |ŵᵢ|`, `h = H/m`, `ρ = H/(2m)` the constants (crude, not tight)
are
`E₀ = γ_20 (A + H) + 3 m η`, `Ex = 3 E₀ + 4u(2A + H) + 4η` (evaluation points), `Eh = 6/5 E₀ + 2uH + η`
(half-width), `S = (1+u) W (εf + L Ex) + u W G + n η`, `Es = γ_{n-1} (W G + S) + S`,
`Ep = (1+u)(Eh (W G + Es) + ρ Es) + u ρ W G + η` and
`bound = γ_{m-1} (H W G / 2 + m Ep) + m Ep`. The headline is
`|toReal (r.composite m f a b) - ∫ x in â..b̂, g x| ≤ convergence + ruleData + rounding` with
`convergence = (W₀/2 + 1)/d! · H h^{d+1} M` (`Rule.composite_error_le`),
`ruleData = H/2 (n G + W L h/2) δ` (`Rule.composite_perturb_le`) and `rounding = bound`.
Proofs: `Internal/Spec/CompositeRounding.lean` (the loop structure `Rule.apply_eq_foldl`,
`Rule.composite_eq_foldl`; the grid `panelStep/Left/Right/Mid/Half`, `Rule.evalPoint` with the
error lemmas `panelStep_error_le`, `panelLeft_error_le`, `panelRight_error_le`, `panelMid_error_le`,
`panelHalf_error_le`, `Rule.compositeEvalPoint_error_le`, `compositeHalf_error_le`; one panel
`Rule.apply_rounding_le`; the whole rule `Rule.composite_rounding_le_of_grid`), from NumLean's
`Rounding.foldl_zero_add_error_le_of_approx` and the `*_of_approx` standard-model lemmas.
The three public statements depend only on the standard foundations (`propext`, `Classical.choice`, `Quot.sound`).

*Done (s9, s10):* tests, see the Phase 2 status.

*Deviations from the phase text (with reasons):*
- `Rule.CompositeFinite` next to the finite result: finiteness does not propagate through `/` in
  NumLean's model, nor through `f`, so the finiteness of `b - a`, `(m : R)`, `2` and, for every
  panel, of the sum and difference of the endpoints and of each evaluation point is a hypothesis
  (checkable at run time; the `Float` test does it).
- The extra parameter `A = |â| + |b̂|`: the errors of the evaluation points are relative to the
  absolute positions, not only to `b - a`.
- Smallness hypotheses: `20 u < 1`, `η ≤ u`, `(n-1) u < 1`, `(m-1) u < 1` (`GammaValid`), and `0 ≤ L`.
- The evaluation hypothesis is on finite arguments with finite values only
  (`IsFinite x → IsFinite (f x) → …`), and `g` is Lipschitz only near the exact points
  (`∀ x ∈ [â, b̂], ∀ y, |y - x| ≤ Ex → …`); in the headline the Lipschitz bound is asked on
  `[â - Ex, b̂ + Ex]`, since the rule-data term needs it between any two points of `[â, b̂]`.
- The local class `LawfulRoundingNatCast` (`GAP(N28)`, `Internal/Spec/RoundingNatCast.lean`): NumLean
  has no `Nat.cast` rounding law, yet the grid `(k : R)`, `(m : R)` and the literal `2` are casts.
  The law has the error form `|toReal (n : R) - n| ≤ u n + η` for a finite cast, because finiteness
  or exactness of casts at `Float` needs the IEEE model; finiteness is a hypothesis. Instances at
  `Float`, `Float32` (from `ofScientific_error_le`) and every `LawfulROps` (exact). Design §12, N28.
- The exact-arithmetic corollary `Rule.composite_rounding_eq_of_exact` keeps `0 < m`, `â ≤ b̂`, the
  node bound, finiteness (`CompositeFinite`, the result) and `∃ G, |g| ≤ G` on `[â, b̂]` (the rounding
  bound asks for it); it needs no Lipschitz constant (`Ex = 0`). It states equality with the real
  composite rule, i.e. `CompositeSpec` for the computed value.
- No statement is left as a named `Prop`: everything is proved.

### Phase 2 status

All Phase 2 items are done. Public file `CompositeRounding.lean`: 187 lines; Internal
`Internal/Spec/CompositeRounding.lean`: 1443 lines, plus `Internal/Spec/RoundingNatCast.lean`: 65.
New public names: `Rule.toReal`, `Rule.CompositeFinite`, `Rule.composite_rounding_le`,
`Rule.composite_rounding_eq_of_exact`, `Rule.composite_rounding_integral_le`, and the class
`LawfulRoundingNatCast` (local, `GAP(N28)`). Tests: `SciLeanTests/QuadratureComposite.lean`
(instances of the class at `ℝ`, `Float`, `Float32`; the statements instantiated at `Float` with
`m = 100`, whose smallness hypotheses are discharged from the exact `unitRoundoff`/`underflowBound`,
and at `ℝ`; guards on the foundations used) and `SciLeanTests/QuadratureRounding.lean` (run time, composite trapezoid
and 5-point Gauss–Legendre on `exp` and a polynomial, `m = 1…1000`: observed ≤ 2 · bound, grid
finiteness checked, non-vacuity caps). Observed vs bound: trapezoid on `3 + 2x` at `m = 100`
`9e-16` vs `2.9e-11`; Gauss–Legendre 5 on a degree-9 polynomial `1.4e-14` vs `1.3e-9`; Gauss–Legendre
5 on `exp` at `m = 100` `8.9e-16` vs `7.5e-12`; trapezoid on `exp` at `m = 100` `2.4e-5` vs `9.0e-4`
(dominated by the generic convergence term). The bounds are crude by design (the constants are those
of the proof).

Settled in the proofs (for later phases and the report): the public `Rule.composite_rounding_le`
has the `let`s after the colon and delegates to `Spec.Quad.Rule.composite_rounding_le_of_grid` (grid
finiteness as one conjunction); its Lipschitz hypothesis is the local form
`∀ x ∈ [â, b̂], ∀ y, |y - x| ≤ Ex → |g y - g x| ≤ L |y - x|` (it implies nothing about `g` away from
the grid, and holds with `L = 0` at `Ex = 0`). The `Float` tests take `u = 2^-53` and `η = 2^-1074`
(an upper bound on `2^-1075`); `εf` for `exp` is the assumed libm accuracy `2 u eˣ`, a test
assumption; the Gauss–Legendre 5 rule data `δ` is measured against the NumPy values plus a margin.
The non-vacuity caps are `1e-10` (trapezoid polynomial) and `1e-8` (Gauss–Legendre polynomial), for
`m ≤ 100` only, since the bound grows linearly in `m`; the module docstring of
`SciLeanTests/QuadratureRounding.lean` now names both caps (fixed in Phase 3).
For the Phase 3 report: the rounding proofs are 1443 lines against 187 public lines; at `u = η = 0`
the bound again gives `CompositeSpec` (`Rule.composite_rounding_eq_of_exact`), so that corollary
and `Rule.composite_eq` duplicate each other by design (rule 3); the one NumLean gap found is N28.

## Phase 3: Report [done]

- A section `## Report` in this note: files and line counts per category, what went well and what
  did not (statements that did not fit a category, duplication between Spec and Rounding at
  `u = 0`, import structure, review effort), and a recommendation for the rollout (which topics
  next, in which order, what to change in design §2.2). Update design §2.2 only with facts the
  slice established (the owner decides the rollout).

**Exit criterion:** the report is written; design §2.2 changes, if any, are factual.

### Moved and renamed

| Name | Old module | New module |
|---|---|---|
| `Rule.apply_eq` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeSpec` |
| `Rule.composite_eq` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeSpec` |
| `Rule.trapezoid_composite_error_le` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeConvergence` |
| `Rule.gaussLegendre_composite_error_le` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeConvergence` |

`Rule.apply` and `Rule.composite` are back in `SciLean.Quadrature.Basic` (they were in a file
`Composite.lean` for a while), so direct importers of `Basic` are unaffected for them. Names are unchanged, but the statements of the two moved bounds changed in the PR 17 review: `‖·‖`
instead of `RNorm.rnorm`, and the `[RNorm Y ℝ] [LawfulRNorm Y]` binders dropped. Downstream callers
(SciLeanFEM) at `ℝ^[J]` get the same statement up to `rnorm_eq_norm_tensor`, which is `rfl`; at a
product they get the sup norm instead of the L2 norm. Importers of the umbrella `SciLean.Quadrature` are unaffected; direct
importers of `SciLean.Quadrature.Basic` or `SciLean.Quadrature.Spec` must add the new modules.

### PR 17 review

- The Theory states each bound for a continuous seminorm; the public statements are its instance at
  `normSeminorm` (owner, PR 17 review), so that it can be generalized later.
- All public Consistency, Stability, Convergence and IntegralSensitivity statements are in Mathlib's
  `‖·‖` at `[NormedAddCommGroup Y] [NormedSpace ℝ Y]`, without `[RNorm Y ℝ] [LawfulRNorm Y]`. At a
  product this is the sup norm.
- `rnorm` stays only where the computation uses it: `integrate_converged` and the Kronrod estimate
  (`integrate_value_eq`) in `Spec.lean`.
- The local `LawfulRNorm ℝ` test instance is removed, which answers question (4).

Round 2:

- `Composite.lean` is folded back into `Basic.lean` (`Rule.apply`, `Rule.composite`): `Topic*.lean`
  files need no `Topic.lean`; likewise `Adaptive*.lean` later. Design §2.2 and the README say so.
- `Rule.toReal` is renamed `Rule.real`, so that the statements use the bare `toReal` exported by
  NumLean (`export ToReal (toReal)`) instead of `ToReal.toReal`. It cannot be a `ToReal` instance,
  since its value is a `Rule ℝ n`, not a real number. (Reverted in round 3.)

Round 3:

- The owner asked to keep the name `Rule.toReal` and make it `protected`, in both `Spec.Quad` and
  `SciLean.Quad`. A protected name is not found by its short name even inside `Rule.*`
  declarations, so the public statements keep the bare `toReal` exported by NumLean, and the rule
  map is written `r.toReal`. The simp lemmas are again `Rule.toReal_nodes_getElem` and
  `Rule.toReal_weights_getElem`.

### Deferred

Decided by the owner in the PR 17 review, no change in this PR: a follow-up plan on approximate
exactness of the computed rule (`|r.apply p − ∫p| ≤ C(n,p)·δ` for a rule within `δ` of an exact
one, in the style of `Rule.ExactToDegree`) and an explicit `C` in the composite Gauss–Legendre bound.

### Phase 1 status

All Phase 1 items are done; the next step is the owner's layout review (questions below). Public
files (lines): `Composite` 41 (file since removed, round 2), `CompositeSpec` 39, `CompositeConsistency` 70, `CompositeStability`
73, `CompositeConvergence` 88, `CompositeRounding` 9 (stub), `IntegralSensitivity` 32. Proofs:
`Internal/Theory/{Sensitivity,Exactness,LocalError,Stability,CompositeError}.lean` (Mathlib only) and
`Internal/Spec/Composite.lean` (Impl at `ℝ` against Theory); no new `sorry` (the only one in
Quadrature is the existing `Proof: hard` in `Theory/Gauss.lean`). Statements are stated on
`Impl.Quad.Rule.apply`/`composite` with the unfolded exactness hypothesis in `Spec`.

New public statements: `integral_sub_integral_le` (`IntegralSensitivity`); `Rule.ExactToDegree`,
`Rule.trapezoid_exactToDegree`, `Rule.simpson_exactToDegree`, `Rule.exactToDegree_of_gaussLegendre`,
`Rule.apply_error_le` (`CompositeConsistency`); `Rule.composite_sub_composite_le`,
`Rule.composite_sub_composite_le_of_nonneg`, `Rule.composite_perturb_le` (`CompositeStability`);
`Rule.composite_error_le` (`CompositeConvergence`, next to the two moved bounds). Each has a test in
`SciLeanTests/QuadratureComposite.lean` at `ℝ` and
`ℝ^[J]`, except `Rule.ExactToDegree`, `Rule.trapezoid_exactToDegree`, `Rule.simpson_exactToDegree`
and `Rule.exactToDegree_of_gaussLegendre`: these are scalar statements about `Rule ℝ n`, tested at
`ℝ` only (a deviation from the phase text). Constants: `C(d, W) = (W / 2 + 1) / d!` (Taylor with
remainder, not sharp; the moved trapezoid and Gauss–Legendre bounds keep their sharper constants); rule data: `(b - a) / 2 *
(n * B + W * L * (h / 2)) * δ` for nodes and weights within `δ`, with `B` a bound and `L` a
Lipschitz constant of `f` in `‖·‖`. Added hypotheses: nodes in `[-1, 1]` for all of them, `0 < m` for
the convergence statements. `CompositeRounding.lean` is still a stub (Phase 2).

Questions for the owner's layout review: (1) is the split into Spec/Consistency/Stability/Convergence
files the right granularity, or should consistency and convergence be merged? (2) Keep the
non-sharp generic constant, or require a Peano-kernel constant before Phase 2? (3) Should
`hnodes : nodes ∈ [-1, 1]` become a field or a predicate on `Rule` instead of a hypothesis?
(4) Resolved in the PR 17 review: the local `LawfulRNorm ℝ` test instance is removed (the statements
no longer need it).


## Report

### Files and line counts

Counts are `wc -l` at the Phase 2 gate commit (`12c33fc`) and agree with `git diff --stat fef4de4..HEAD`
(`fef4de4` added the slice plan). Public files are `SciLean/Quadrature/<name>.lean`, Internal files are
`SciLean/Quadrature/Internal/<Theory|Spec>/<name>.lean`.

| Category | Public file (lines) | Internal proof files (lines) | Test module(s) |
|---|---|---|---|
| API | `Basic` (`Rule.apply`, `Rule.composite`: 16 of its 94 lines; was `Composite`, 41) | none of its own (`Impl` definitions are older) | `QuadratureComposite` |
| Spec | `CompositeSpec` (39) | `Spec/Composite` (181, shared bridge, see below) | `QuadratureComposite` |
| Consistency | `CompositeConsistency` (69) | `Theory/Exactness` (116), `Theory/LocalError` (166): 282 | `QuadratureComposite` |
| Stability | `CompositeStability` (73) | `Theory/Stability` (196) | `QuadratureComposite` |
| Convergence | `CompositeConvergence` (85) | `Theory/CompositeError` (71) | `QuadratureComposite` |
| Rounding | `CompositeRounding` (187) | `Spec/CompositeRounding` (1443), `Spec/RoundingNatCast` (65): 1508 | `QuadratureComposite` (compile time), `QuadratureRounding` (run time at `Float`) |
| Sensitivity | `IntegralSensitivity` (29) | `Theory/Sensitivity` (47) | `QuadratureComposite` |

Test modules: `SciLeanTests/QuadratureComposite.lean` (314 lines, compile time, all categories) and
`SciLeanTests/QuadratureRounding.lean` (214 lines, run time at `Float`); 528 in total.

Notes on the table:

- `Internal/Spec/Composite.lean` (181) is the Impl-at-ℝ bridge for Spec, Consistency, Stability, Convergence
  and Sensitivity, not for Spec alone: it relates `Impl.Quad.Rule.apply`/`composite` to the Theory
  statements once, and the four Theory-based categories use it. It is listed under Spec only because
  Spec is its first user. It is not counted in the per-category ratios below.
- The two moved sharp bounds (`Rule.trapezoid_composite_error_le`, `Rule.gaussLegendre_composite_error_le`)
  are proved by the older `Theory/Trapezoid.lean` (106) and `Theory/Gauss.lean` (736), which the slice did
  not write.
- Existing files the slice only changed: `Basic.lean` (18 changed lines), `Spec.lean` (66),
  `Internal/Spec/Rule.lean` (18), `Internal/Spec/Gauss.lean` (23), `Internal/Theory/Seminorm.lean` (10),
  `SciLeanTests/ValuesGeneral.lean` (55), plus the umbrella `Quadrature.lean` (25 added), `SciLean/Basic.lean`,
  `SciLeanTests.lean`, `SciLeanTests/Main.lean`, `README.md` and `ai/notes/design.md`.
- The Phase 1 status above gives older counts for `CompositeConsistency` 70, `CompositeConvergence` 88 and
  `IntegralSensitivity` 32; they are from before the PR 17 restatement. The counts here are the current ones.

Totals (new files only): public 523 lines (41 + 39 + 69 + 73 + 85 + 187 + 29); Internal proof 2285 lines
(181 + 1443 + 65 + 116 + 166 + 196 + 71 + 47); tests 528. Overall `git diff --stat fef4de4..HEAD`: 30 files,
3600 insertions, 155 deletions (this includes the plan note and design edits).

Ratio of Internal proof lines to public lines, per category (without the shared bridge):

| Category | Internal / public |
|---|---|
| Spec | 0 (bridge only: 181 / 39 ≈ 4.6 if counted) |
| Consistency | 282 / 69 ≈ 4.1 |
| Stability | 196 / 73 ≈ 2.7 |
| Convergence | 71 / 85 ≈ 0.8 |
| Rounding | 1508 / 187 ≈ 8.1 |
| Sensitivity | 47 / 29 ≈ 1.6 |
| All, with the bridge | 2285 / 523 ≈ 4.4 |

Rounding stands out: 1443 + 65 lines of proof against 187 public lines, and it alone is 66% of the Internal
proof lines of the slice (1508 of 2285).

### Review effort

Steps per phase: Phase 1 had 8 steps (s1–s8), Phase 2 had 11 (s1–s11). Both gate reviews passed in the first
round (commits `3af255b` and `12c33fc`). The owner's PR 17 review led to three fix steps (review-1/r1–r3,
commits `e285356`, `819ce23`, `cd2d8bb`): the restatement from `rnorm` to `‖·‖` with a seminorm Theory. This
was the only rework of public statements. `git log fef4de4..HEAD` shows 22 step and fix commits plus the two
gate commits.

Aggregated from the run log `usage.jsonl` (outside the repository, read only; one record per agent call;
the phase 3 row is only the planner call made before this step):

| Run | Steps | Implementer calls | Reviewer calls | Planner / gate / plan-updater | Wall time | Cost (USD) |
|---|---|---|---|---|---|---|
| Phase 1 | 8 | 10 | 10 | 1 / 1 / 1 | 40 min | 14.38 |
| PR 17 review | 3 | 3 | 3 | 1 (review planner) / 0 / 0 | 31 min | 3.34 |
| Phase 2 | 11 | 13 | 12 | 1 / 1 / 1 | 149 min | 36.31 |
| Phase 3 (planner only) | – | 0 | 0 | 1 / 0 / 0 | 4 min | 1.06 |
| Total | 22 | 26 | 25 | 4 / 2 / 2 | 3.75 h | 55.09 |

Implementer calls beyond the number of steps: 2 in Phase 1 (10 calls for 8 steps) and 2 in Phase 2 (13 for
11), none in the PR 17 review. These are retries or escalations. By model and effort: Phase 1 had 4 calls at
sonnet medium, 5 at sonnet high and 1 at opus high; Phase 2 had 4 at sonnet medium, 7 at sonnet high and 2 at
opus high; the review fix steps had 2 at sonnet medium and 1 at sonnet high. The numbers in the answer file
names (`implementer_<model>_<effort>__quadrature-slice-plan-phase-N.K.answer.md`) count calls of that model
within the phase and do not identify the step, so the escalated steps are not named. Wall times are the sum of
call durations, so they are an upper bound on elapsed time if calls overlapped and a lower bound otherwise.

### What went well

- **All six categories plus Sensitivity are filled, and every statement of them is proved.** The only
  placeholder in Quadrature is still the old `Proof: hard` one in `Internal/Theory/Gauss.lean` (the exact
  Peano-kernel constant); no slice file adds one, and the named-`Prop` fallback of Phase 2 was never used.
- **Public files are short:** at most 187 lines (`CompositeRounding.lean`), the others 29 to 85, against the
  300-line limit of rule 2; the statements are one-line delegations into `Internal/`, with docstrings that carry a `Proof:` tag.
- **The Theory stayed Mathlib-only** (`Internal/Theory/{Sensitivity,Exactness,LocalError,Stability,CompositeError}.lean`
  import no NumLean), and it is stated for a continuous seminorm. That made the PR 17 switch to `‖·‖`
  cheap: three fix steps (`e285356`, `819ce23`, `cd2d8bb`), 3.34 USD, only the Spec bridge
  (`Internal/Spec/Composite.lean`) and the public statements changed, not the Theory proofs.
- **The rounding bound is proved outright, with no named `Prop`,** and not only for `ℝ`: the three public
  statements depend on the standard foundations only (guards in `SciLeanTests/QuadratureComposite.lean`), and
  they are instantiated at `Float` and `Float32`. At `Float` with `m = 100` the observed error is far below
  the bound with real margins (Phase 2 status: trapezoid on `3 + 2x` `9e-16` against `2.9e-11`;
  Gauss–Legendre 5 on a degree-9 polynomial `1.4e-14` against `1.3e-9`; on `exp` `8.9e-16` against
  `7.5e-12`), and `SciLeanTests/QuadratureRounding.lean` checks it for `m = 1…1000` with non-vacuity caps.
- **Exactly one NumLean gap was found: N28** (no rounding law for `Nat.cast`), closed locally by the class
  `LawfulRoundingNatCast` with instances at `ℝ`, `Float`, `Float32` (`Internal/Spec/RoundingNatCast.lean`, 65
  lines, design §12). The standard-model toolkit (`gamma`, `foldl_zero_add_error_le_of_approx`, the
  `*_of_approx` lemmas) otherwise sufficed.
- **No other topic of the area was reorganized** (rule 1): the moves are four names (table above; `Rule.apply`/`composite` are back in `Basic`), and
  `Spec.lean` changed by 66 lines, `Basic.lean` by none (round 2).
- **The category split gave most statements a clear address:** a statement of one kind sits in the file named
  for it (see (a) for those that do not), and each public statement has a test at `ℝ` (and at `ℝ^[J]` where it
  applies).

### What did not go well, or did not fit

**(a) Statements that did not fit one category.**

- The headline `Rule.composite_rounding_integral_le` combines Convergence (`Rule.composite_error_le`),
  Stability (the rule-data term `Rule.composite_perturb_le`) and Rounding. It sits in `CompositeRounding.lean`
  only because it is the last in the import chain; there is no file for a cross-category statement.
- **Definitions sit in statement files:** `Rule.ExactToDegree` in `CompositeConsistency`, `Rule.toReal` and
  `Rule.CompositeFinite` in `CompositeRounding`. The entry-point/`TopicSpec.lean` split has no home for
  predicates, so they went to the first category that needed them, and later categories import that file
  (see (c)).
- `Rule.composite_perturb_le` is in `CompositeStability`, but it is stability under perturbation of the *rule
  data* (nodes and weights within `δ`), a different notion from stability of the problem or of the algorithm
  with respect to the integrand (`Rule.composite_sub_composite_le`).
- The problem-level sensitivity `IntegralSensitivity.lean` (`integral_sub_integral_le`) is outside the
  `Composite*` prefix by design (the problem is not the solver's), so it is not found by the naming scheme of
  the topic; the topic's stability file cites it and imports it.
- The moved sharp bounds `Rule.trapezoid_composite_error_le` and `Rule.gaussLegendre_composite_error_le` are
  not proved through the generic pattern `Rule.composite_error_le`: they keep their older proofs
  (`Internal/Theory/Trapezoid.lean`, `Theory/Gauss.lean`) and their sharper constants; the docstrings call
  them instances, but the proofs do not derive them. The slice has two parallel routes to a composite bound.
- The scalar exactness statements (`Rule.ExactToDegree`, `Rule.trapezoid_exactToDegree`,
  `Rule.simpson_exactToDegree`, `Rule.exactToDegree_of_gaussLegendre`) are about `Rule ℝ n` and are tested at `ℝ`
  only; the "`ℝ` and `ℝ^[J]`" test rule of Phase 1 does not apply to them.
- The rounding statements are for a scalar integrand `f : R → R` only. A vector-valued integrand (the `ℝ^[J]`
  case of the other categories) is not covered by Rounding, and the slice has no statement about it.
- The local class `LawfulRoundingNatCast` (`GAP(N28)`) is a hypothesis of the rounding statements that does
  not come from NumLean; downstream users at a new scalar must supply an instance.

**(b) Duplication between Spec and Rounding at `u = 0`.** `Rule.composite_rounding_eq_of_exact`
(`CompositeRounding`) restates `Rule.composite_eq` (`CompositeSpec`) for the computed value. It is not
literally subsumed by `Rule.composite_eq`, because the corollary carries extra hypotheses that the readable
Spec does not: `0 < m`, `â ≤ b̂`, the node bound `ToReal.toReal r.nodes[i] ∈ [-1, 1]`, `Rule.CompositeFinite`
(finiteness of the grid), finiteness of the result, and `∃ G, |g| ≤ G` on `[â, b̂]` (the rounding bound asks for
it even at `εf = 0`), besides `unitRoundoff R = 0`, `underflowBound R = 0` and the exactness of `f` on finite
points. `Rule.composite_eq` has none of them, holds for every `m` and every module `Y`, and its proof is a
definition unfolding. So the duplication is real but the two are different statements, which supports rule 3
and design §2.2 (Spec is kept: it is the readable statement, and Rounding is not a replacement for it). The
cost of keeping both is small (39 public lines).

**(c) Import structure** (from the `public import` lines of the files):

- `CompositeConsistency` and `CompositeConvergence` import `SciLean.Quadrature.Basic`, for the rule
  constructors (`Rule.trapezoid`, `simpson`, `gaussLegendre`) that their instance statements name. So the
  topic is not independent of the rest of the area: it pulls in `Basic` and with it `Impl/Gauss`,
  `Impl/ClenshawCurtis` and `Impl/Adaptive`. `CompositeStability` imports `Basic`, `IntegralSensitivity`
  and `Internal/Spec/Composite`; `CompositeSpec` imports `Basic` and `Internal/Spec/Rule`;
  `CompositeRounding` imports `Basic` and `CompositeConsistency`. (Before round 2 these imported a file
  `Composite`, which held `Rule.apply`/`composite` and imported `Types` and `Internal/Impl/Rule`.)
- `IntegralSensitivity` imports the whole `Internal/Spec/Composite.lean`, although its problem statement needs
  only `Internal/Theory/Sensitivity`; `Internal/Spec/Composite.lean` imports five Theory files
  (`CompositeError`, `Exactness`, `LocalError`, `Sensitivity`, `Stability`). A change in any of them rebuilds
  the problem-level statement.
- The chain is `CompositeStability → IntegralSensitivity`, `CompositeRounding → CompositeConsistency`
  (for `Rule.ExactToDegree` in the headline), `CompositeConvergence → CompositeConsistency`, and `Spec.lean`
  no longer depends on the topic (round 2). The umbrella
  `SciLean/Quadrature.lean` imports `Basic`, `Spec` and the six topic files (`CompositeSpec`, `CompositeConsistency`,
  `CompositeStability`, `CompositeConvergence`, `CompositeRounding`, `IntegralSensitivity`).
- `Internal/Spec/Composite.lean` (181 lines) is a single bridge for five categories (see the notes under the
  table of files). It is convenient (the Impl-to-Theory step is done once) but couples the categories at the
  build level.
- **Did any of this cause trouble?** The commit messages of `git log fef4de4..HEAD` record no import cycle, no
  build failure from the import structure and no step blocked by it. The cost is a build-granularity risk, not an
  observed problem: touching `Internal/Theory/Exactness.lean` rebuilds every public file of the topic.

**(d) Review effort** (numbers of the table in `### Review effort`).

- **The cost went to Rounding.** Phase 2 took 36.31 of the 55.09 USD (66%) and 149 of 225 minutes (66%), for 11
  steps and 13 implementer calls; the proofs of Rounding are 1508 of the 2285 Internal proof lines (66%), 8.1
  times the 187 public lines, against 0.8 to 4.1 for the other categories. The grid (`panelStep`, `panelLeft`,
  `panelRight`, `panelMid`, `panelHalf`, `Rule.evalPoint`), the loop structure (`Rule.apply_eq_foldl`,
  `Rule.composite_eq_foldl`), the `Nat.cast` gap and the crude constants (`E₀`, `Ex`, `Eh`, `S`, `Es`, `Ep`) are
  what the 1443 lines are made of. Phase 1 (five categories and the layout) took 14.38 USD and 40 minutes.
- **Rework from the norm convention.** The convention (`‖·‖` in the public statements, Theory for a seminorm,
  `rnorm` only where computed) was settled only in the owner's PR 17 review, after Phase 1 had stated
  everything in `RNorm.rnorm` with `[LawfulRNorm Y]`. The rework was three steps (3.34 USD, 31 minutes, 6% of
  the cost and 14% of the time), touching the public statements of all categories, the two moved bounds, the
  Spec bridge, the tests (`SciLeanTests/ValuesGeneral.lean`, the removed local `LawfulRNorm ℝ` instance) and
  design §2.2/§12. It was cheap only because the Theory was already parametrized by a seminorm. It was the
  only rework of public statements; both gate reviews passed in the first round.
- Retries: 2 extra implementer calls in each of Phases 1 and 2, none in the review; the opus calls at high effort
  (1 in Phase 1, 2 in Phase 2) are the escalations, but the answer files do not say which steps.

**Other deviations and limits worth recording.**

- The generic constant `(W / 2 + 1) / d!` of `Rule.apply_error_le` and `Rule.composite_error_le` is not sharp
  (Taylor with remainder, not Peano kernel): for Simpson it gives `(b - a)⁵ / 3 · M` where the sharp
  constant is `/ 2880`. The two sharp constants exist only for the trapezoid and the Gauss–Legendre rules.
- Added hypotheses not in the first phase text: nodes in `[-1, 1]` for every Consistency, Stability and
  Convergence statement; `0 < m` for the convergence statements; for Rounding the smallness conditions
  `20 u < 1`, `η ≤ u`, `(n - 1) u < 1`, `(m - 1) u < 1` (`GammaValid`), `0 ≤ L`, finiteness of the grid and of
  the result, and a Lipschitz constant of `g` in the local form near the exact points.
- The rounding constants are crude by design (`E₀ = γ_20 (A + H) + 3 m η` and its descendants), the bound
  grows linearly in `m`, and the non-vacuity caps of the `Float` tests hold for `m ≤ 100` only. The module
  docstring of `SciLeanTests/QuadratureRounding.lean` named `1e-10` for both caps; fixed in Phase 3 (the
  Gauss–Legendre polynomial case uses `1e-8`).
- The evaluation error of the integrand is a hypothesis (`εf`), as intended; the bound has no statement for
  elementary functions (`ElementaryFnAccuracy` was out of scope).

**Still open.** The layout-review questions (1)–(3) of `### Phase 1 status` have no recorded answer in the
notes or the commits: (1) the granularity of the Spec/Consistency/Stability/Convergence files (the
owner's PR 17 review changed norms only, so the split stayed); (2) the non-sharp generic constant (kept; Phase
2 proceeded with it); (3) `hnodes : nodes ∈ [-1, 1]` as a hypothesis, not a field or a predicate on `Rule`
(kept, and repeated in every Rounding statement as `hnode`). Question (4) is resolved (PR 17 review). The
`### Deferred` items stay open: the follow-up plan on approximate exactness of the computed rule
(`|r.apply p − ∫p| ≤ C(n,p)·δ`) and an explicit `C` in the composite Gauss–Legendre bound, together with the
old `Proof: hard` placeholder in `Theory/Gauss.lean`.

### Recommendation for the rollout

This is a recommendation for the owner, not a decision. It is based on the code of the areas as of the
`README.md` Status, design §5 and the `*Spec.lean` files; theorem counts are `theorem` lines of the public
Spec files.

**Which topics, in which order** (topics that already have proved theorems of several categories):

1. **FinDiff `Stencils`** (`FiniteDifferences/StencilsSpec.lean`, 15 theorems, all proved, 157 lines). The
   closest analogue of the slice: exactness on polynomials (`Stencil.uniform_applyAt_poly`, Consistency) and the
   Taylor bound (`Stencil.uniform_applyAt_error`, with `(∑ |wⱼ| |oⱼ|ᵏ / k!) hᵏ⁻ᵐ M`, Convergence in `h`), the closed
   forms (Spec), scalar `ℝ → ℝ` statements (no norm question), and a Rounding statement that is one weighted
   sum of `k` evaluations, i.e. `Rule.apply` without the grid. Its Stability category would be the noise
   amplification `∑ |wⱼ| ε / hᵐ`, a statement the slice did not need. It tests the convention in a second
   area at low cost and says whether a topic without a composite loop needs all six files.
2. **ODE fixed-step explicit Runge–Kutta** (`ODE/Spec.lean`: `Method.quadrature_conditions`, `step_polynomial`
   and the one-step theorems for Consistency, `incrementLipschitz` for Stability, `solveFixed_error_le` with the
   discrete Grönwall bound for Convergence). It has the richest category structure and is the real test of
   cross-category headlines. Before it starts, fix the norm convention: `solveFixed_error_le` is stated in
   `RNorm.rnorm` with `LawfulRNorm` (N24), which is exactly what the PR 17 review removed in Quadrature. Do its
   Rounding as a separate, later phase: the error propagates through the stages and through the steps, so
   expect more than the 1.5k lines of the quadrature (see the proposals below).
3. **Interpolation** (`Interpolation/Spec.lean`, 9 theorems: `Interp1D.linear_error_le`,
   `Interp1D.cubicSpline_clamped_error_le`, `Interp1D.lagrange_chebyshev_error_le`). Its public Spec has error bounds
   (Convergence) and evaluation identities but no stability or rounding statements, and the spline error bound still carries a `Proof:
   hard` placeholder (the clamped `5/384 h⁴`). Rounding of the linear interpolant is easy; for the spline it
   goes through the tridiagonal solve and so depends on item 4.
4. **LinearAlgebra triangular and LU solves** (`LinearAlgebra/DirectSpec.lean`, 16 theorems: `LU.factor_spec`,
   `LU.mulVec_solve`, `solveUpperTriangular_spec`, …). Only Spec exists; the categories to add are Rounding
   (the classical backward-error analyses) and the problem-level Sensitivity (conditioning), which would test
   the "problem file" convention of `IntegralSensitivity.lean` better than Quadrature did. The proofs are the
   largest of the candidates (nested sums, divisions, pivoting), so do it after the rounding proof size is
   known from items 1 and 2. I did not check which division and dot-product laws NumLean already provides.
5. **Root finding** (`RootFinding/Spec.lean`, 9 theorems: `bisection_error_le`, `newton_converged`,
   `newtonStep_quadratic`). The natural categories are Convergence and the sensitivity of a root to the function.
   Rounding is not an error bound for these algorithms: their decisions are floating-point comparisons (gap
   N18, `machinePrec`), so a bound conditional on a finite result has little to say. Last.

**Proposals for design §2.2 (the owner's decision):**

- *Where definitions and cross-category headlines go.* The slice put predicates in the first category file
  that needs them and the headline in the last file of the import chain. Either state this as the rule
  ("a predicate lives in the file of the first category that uses it; a statement combining several categories
  lives in the last of them, and its docstring names the categories it combines"), or add a fixed place for
  predicates and headlines (for example `TopicSpec.lean` for the predicates and a `TopicSummary.lean` for the
  headline). I recommend the first for a pilot-sized topic and the second as soon as two topics repeat the pattern.
- *Naming and placement of problem-level sensitivity files.* Name it `<Problem>Sensitivity.lean` (as
  `IntegralSensitivity.lean`), list it in the area umbrella, and import only the Theory statement it needs, not the
  topic's whole Spec bridge. Say in §2.2 that it is deliberately outside the topic prefix.
- *Finiteness predicates and smallness hypotheses in Rounding.* Convention: one written-out predicate
  `Topic.XFinite` for the finiteness of intermediate values (finiteness does not propagate through `/` or through
  the user's `f` in NumLean's model), documented as checkable at run time and checked by the `Float` test; the
  smallness conditions as explicit `GammaValid`-style hypotheses named `hγ…`, listed in the docstring, not
  bundled. Bundling them in a structure is an alternative the owner may prefer once a second topic repeats them.
- *Proof size of Rounding.* State the expectation in §2.2: Rounding costs about two thirds of a topic, about
  8 Internal lines per public line in the quadrature (1508 for 187), and should be planned as its own phase of
  about ten steps, with the grid or loop-structure lemmas first and the headline last; list the NumLean gaps
  (here N28) in the phase, not on the way. A proof-size estimate before the phase would let the owner decide
  whether a topic gets Rounding at all.
- *Norm convention before a topic starts.* Yes: record in §2.2 (it is there since the PR 17 review) and check
  each new topic's statements against it before Phase 1, because the quadrature rework (three steps, touching
  every category) was caused only by settling it in the review. The ODE statements (`RNorm.rnorm`) are the
  known case.
- *Keep Spec at `ℝ` next to Rounding at `u = 0`.* Add to §2.2 that the Rounding corollary at `u = η = 0` is not a
  replacement because it needs finiteness and bound hypotheses, as `Rule.composite_rounding_eq_of_exact` shows.
- *Tests.* The rule "every statement is tested at `ℝ` and at `ℝ^[J]`" does not apply to scalar-only statements
  (exactness predicates, Rounding at a scalar `R`); state the exception, with the scalar types the test uses
  (`ℝ`, `Float`, `Float32`).
