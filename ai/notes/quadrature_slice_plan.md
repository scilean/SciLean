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

1. **One topic, six files.** The topic is `Composite` in the Quadrature area:
   `Quadrature/Composite.lean` (entry points `Rule.apply`, `Rule.composite`, moved verbatim from
   `Basic.lean`), `CompositeSpec.lean` (exact semantics at `ℝ`: `Rule.apply_eq`, `composite_eq`,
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
  *Done (s1):* the seven files exist and are imported by the umbrella; `Spec` imports `Composite`;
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
`SciLean.Quad`): `Rule.toReal` (the rule with the real image of nodes and weights, an `abbrev` of
`Spec.Quad.Rule.toReal`), `Rule.CompositeFinite`, `Rule.composite_rounding_le`,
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
`SciLeanTests/QuadratureRounding.lean` still says `1e-10` for both (to fix).
For the Phase 3 report: the rounding proofs are 1443 lines against 187 public lines; at `u = η = 0`
the bound again gives `CompositeSpec` (`Rule.composite_rounding_eq_of_exact`), so that corollary
and `Rule.composite_eq` duplicate each other by design (rule 3); the one NumLean gap found is N28.

## Phase 3: Report

- A section `## Report` in this note: files and line counts per category, what went well and what
  did not (statements that did not fit a category, duplication between Spec and Rounding at
  `u = 0`, import structure, review effort), and a recommendation for the rollout (which topics
  next, in which order, what to change in design §2.2). Update design §2.2 only with facts the
  slice established (the owner decides the rollout).

**Exit criterion:** the report is written; design §2.2 changes, if any, are factual.

### Moved and renamed

| Name | Old module | New module |
|---|---|---|
| `Rule.apply` | `SciLean.Quadrature.Basic` | `SciLean.Quadrature.Composite` |
| `Rule.composite` | `SciLean.Quadrature.Basic` | `SciLean.Quadrature.Composite` |
| `Rule.apply_eq` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeSpec` |
| `Rule.composite_eq` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeSpec` |
| `Rule.trapezoid_composite_error_le` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeConvergence` |
| `Rule.gaussLegendre_composite_error_le` | `SciLean.Quadrature.Spec` | `SciLean.Quadrature.CompositeConvergence` |

Names are unchanged, but the statements of the two moved bounds changed in the PR 17 review: `‖·‖`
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

### Deferred

Decided by the owner in the PR 17 review, no change in this PR: a follow-up plan on approximate
exactness of the computed rule (`|r.apply p − ∫p| ≤ C(n,p)·δ` for a rule within `δ` of an exact
one, in the style of `Rule.ExactToDegree`) and an explicit `C` in the composite Gauss–Legendre bound.

### Phase 1 status

All Phase 1 items are done; the next step is the owner's layout review (questions below). Public
files (lines): `Composite` 41, `CompositeSpec` 39, `CompositeConsistency` 70, `CompositeStability`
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
| API | `Composite` (41) | none of its own (`Impl` definitions are older) | `QuadratureComposite` |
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
