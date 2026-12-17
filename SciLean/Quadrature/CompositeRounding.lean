/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Basic
public import SciLean.Quadrature.CompositeConsistency
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import SciLean.Quadrature.Internal.Spec.CompositeRounding

/-!
# Quadrature: rounding of composite rules

The floating-point error of `SciLean.Quad.Rule.composite`, for a scalar `R` with the standard model
of arithmetic (`NumLean.LawfulRoundingROps`). The constants are
`u = unitRoundoff R`, the relative error of one rounded operation, and `η = underflowBound R`, the
absolute error of `*` and `/` in the underflow range.

* `Rule.composite_rounding_integral_le`: start here. Bounds the computed value against the exact
  integral.
* `Rule.composite_rounding_le`: bounds the computed value against the same rule in exact arithmetic.
* `Rule.composite_rounding_eq_of_exact`: the case of no rounding.

The statements also assume `SciLean.LawfulRoundingNatCast`, the rounding of the casts from `ℕ` that
appear in the subinterval ends and in the literal `2`. It holds at `Float`, `Float32` and every
exact model.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRoundingROps R]
  [SciLean.LawfulRoundingNatCast R]

/-- The same rule with `toReal` applied to each node and weight. It is the exact-arithmetic rule the
rounding bounds compare against. -/
-- It is `protected`, so that a bare `toReal` in the `Rule.*` statements means NumLean's exported
-- `toReal` and this map is written `r.toReal`.
protected noncomputable abbrev Rule.toReal {n : ℕ} (r : Rule R n) : Rule ℝ n :=
  Spec.Quad.Rule.toReal r

omit [ToReal R] [LawfulRoundingROps R] [SciLean.LawfulRoundingNatCast R] in
/-- A hypothesis of the rounding bounds: the operands `SciLean.Quad.Rule.composite` computes with
are all finite. Specifically `b - a`, `(m : R)` and `(2 : R)` are finite, and on every subinterval
`k < m`, with ends `a_k := a + k * h` and `b_k := a + (k + 1) * h` where `h := (b - a) / m`, so are
`a_k + b_k`, `b_k - a_k` and every evaluation point
`(a_k + b_k) / 2 + (b_k - a_k) / 2 * r.nodes[i]`.

The bounds need it stated separately, because a finite result does not imply these: a finite
quotient does not make its operands finite, and `f` may hide an infinite argument. -/
def Rule.CompositeFinite {n : ℕ} (r : Rule R n) (m : ℕ) (a b : R) : Prop :=
  let h := (b - a) / (m : R)
  let ak := fun k : ℕ => a + (k : R) * h
  let bk := fun k : ℕ => a + ((k : R) + 1) * h
  ROps.IsFinite (b - a) ∧ ROps.IsFinite (m : R) ∧ ROps.IsFinite (2 : R) ∧
    ∀ k < m, ROps.IsFinite (ak k + bk k) ∧ ROps.IsFinite (bk k - ak k) ∧
      ∀ i : Fin n, ROps.IsFinite ((ak k + bk k) / 2 + (bk k - ak k) / 2 * r.nodes[i])

/-- The rounding error of a composite rule: the computed value is within `bound` of the same rule in
exact arithmetic, `r.toReal.composite m g (toReal a) (toReal b)`, where `g` is the exact function
that `f` approximates.

Write `â = toReal a` and `b̂ = toReal b`. The conditions are:
* `0 < m` and `â ≤ b̂`, and the real nodes lie in $[-1, 1]$;
* `u` is small: `20 u < 1`, `η ≤ u`, and `(n - 1) u < 1`, `(m - 1) u < 1`;
* `f` is within `εf` of `g` wherever both its argument and its value are finite;
* $|g| ≤ G$ on $[â, b̂]$, and `g` is `L`-Lipschitz (`L ≥ 0`) at the points of $[â, b̂]$, up to the
  error `Ex` of the computed evaluation points;
* the grid is finite (`Rule.CompositeFinite`) and the result is finite.

The constants, with $H = b̂ - â$, $A = |â| + |b̂|$, $W = ∑_i |w_i|$ and $γ_k$ =
`NumLean.Rounding.gamma u k`:
* `E₀`: the error of the computed subinterval ends;
* `Ex`: the error of a computed evaluation point, and `Eh`: the error of a computed half-width;
* `S`: the summed errors of the terms $w_i f(x_i)$ of one subinterval, `Es`: the error of their sum,
  `Ep`: the error of one subinterval, whose result has size at most $ρ W G$ with $ρ = H / (2 m)$;
* `bound`: the error of the sum over the `m` subintervals.

Roughly, the subinterval ends contribute `O(m u A W G)`, the evaluation of `f` contributes
$H W (εf + L Ex) / 2$, and the two sums contribute $γ_{n-1}$ and $γ_{m-1}$ times $H W G / 2$ plus
the
errors of the subintervals. The constants are crude, not tight. -/
theorem Rule.composite_rounding_le {n : ℕ} (r : Rule R n) (m : ℕ) (f : R → R) (g : ℝ → ℝ)
    (a b : R) {εf L G : ℝ} (hm : 0 < m) (hab : toReal a ≤ toReal b)
    (hnode : ∀ i : Fin n, toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hγn : Rounding.GammaValid (unitRoundoff R) (n - 1))
    (hγm : Rounding.GammaValid (unitRoundoff R) (m - 1)) (hL0 : 0 ≤ L)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      |toReal (f x) - g (toReal x)| ≤ εf)
    (hG : ∀ x ∈ Set.Icc (toReal a) (toReal b), |g x| ≤ G) :
    let u := unitRoundoff R
    let η := underflowBound R
    let H := toReal b - toReal a
    let A := |toReal a| + |toReal b|
    let W := ∑ i : Fin n, |toReal r.weights[i]|
    let E₀ := Rounding.gamma u 20 * (A + H) + 3 * (m * η)
    let Ex := 3 * E₀ + 4 * u * (2 * A + H) + 4 * η
    let Eh := 6 / 5 * E₀ + 2 * u * H + η
    let ρ := H / (2 * m)
    let S := (1 + u) * W * (εf + L * Ex) + u * (W * G) + n * η
    let Es := Rounding.gamma u (n - 1) * (W * G + S) + S
    let Ep := (1 + u) * (Eh * (W * G + Es) + ρ * Es) + u * (ρ * (W * G)) + η
    let bound := Rounding.gamma u (m - 1) * (H * W * G / 2 + m * Ep) + m * Ep
    (∀ x ∈ Set.Icc (toReal a) (toReal b), ∀ y : ℝ,
      |y - x| ≤ Ex → |g y - g x| ≤ L * |y - x|) →
    r.CompositeFinite m a b → ROps.IsFinite (r.composite m f a b) →
    |toReal (r.composite m f a b) -
        r.toReal.composite m g (toReal a) (toReal b)| ≤ bound :=
  fun hLip hgrid hfin =>
    Spec.Quad.Rule.composite_rounding_le_of_grid r m f g a b hm hab hnode hγ hηu hγn hγm hL0 hf hG
      hLip hgrid hfin

/-- With no rounding (`unitRoundoff R = 0` and `underflowBound R = 0`) and `f` computing `g`
exactly, the composite rule equals the same rule in exact arithmetic. The conditions on the
interval, `m`, nodes and finiteness are those of `Rule.composite_rounding_le`. `g` must be bounded
on the interval, though the bound does not enter the result, and no Lipschitz constant is needed. -/
theorem Rule.composite_rounding_eq_of_exact {n : ℕ} (r : Rule R n) (m : ℕ) (f : R → R)
    (g : ℝ → ℝ) (a b : R) (hm : 0 < m) (hab : toReal a ≤ toReal b)
    (hnode : ∀ i : Fin n, toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hu : unitRoundoff R = 0) (hη : underflowBound R = 0)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      toReal (f x) = g (toReal x))
    (hG : ∃ G, ∀ x ∈ Set.Icc (toReal a) (toReal b), |g x| ≤ G)
    (hgrid : r.CompositeFinite m a b) (hfin : ROps.IsFinite (r.composite m f a b)) :
    toReal (r.composite m f a b) =
      r.toReal.composite m g (toReal a) (toReal b) :=
  Spec.Quad.Rule.composite_rounding_eq_of_exact r m f g a b hm hab hnode hu hη hf hG hgrid hfin

/-- The total error of a computed composite rule against the exact integral of `g` over $[â, b̂]$,
where `â = toReal a` and `b̂ = toReal b`. It is at most the sum of three terms, with
$H = b̂ - â$, $h = H/m$, $W_0 = ∑_i |r_0.w_i|$ and $W = ∑_i |w_i|$:
* `convergence`: the discretization error of an exact rule `r₀`,
  $(W_0/2 + 1) H h^{d+1} M / d!$, which is `O(h^(d+1))` (`SciLean.Quad.Rule.composite_error_le`);
* `ruleData`: the distance `δ` of the nodes and weights of `r` from those of `r₀`,
  $H/2 · (n G + W L h/2) δ$ (`SciLean.Quad.Rule.composite_perturb_le`);
* `rounding`: the floating-point error, as in `Rule.composite_rounding_le`.

The conditions are those of `Rule.composite_rounding_le`, and also:
* `r₀` is exact to degree `d` (`SciLean.Quad.Rule.ExactToDegree`), with nodes in $[-1, 1]$;
* the real nodes and weights of `r` are within `δ` of those of `r₀`;
* `g` has $d + 1$ continuous derivatives on $[â, b̂]$, with $|g^{(d+1)}| ≤ M$;
* the Lipschitz bound holds between any two points of the wider interval $[â - Ex, b̂ + Ex]$.

For rule data that is exactly representable, such as the trapezoid rule, `δ = 0` and `ruleData`
vanishes. For a computed Gauss–Legendre rule, `δ` is the distance to the exact nodes and weights: at
`ℝ` the check of `SciLean.Quad.Rule.gaussLegendre` bounds it for nodes, and at `Float` you must
supply it. This bound does not rely on the unproved constant of
`SciLean.Quad.Rule.gaussLegendre_composite_error_le`. -/
theorem Rule.composite_rounding_integral_le {n d : ℕ} (r : Rule R n) (r₀ : Rule ℝ n) (m : ℕ)
    (f : R → R) (g : ℝ → ℝ) (a b : R) {εf L G M δ : ℝ} (hr : r₀.ExactToDegree d)
    (hnode₀ : ∀ i : Fin n, r₀.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hδx : ∀ i : Fin n, |toReal r.nodes[i] - r₀.nodes[i]| ≤ δ)
    (hδw : ∀ i : Fin n, |toReal r.weights[i] - r₀.weights[i]| ≤ δ)
    (hgd : ContDiffOn ℝ (d + 1) g (Set.Icc (toReal a) (toReal b)))
    (hM : ∀ x ∈ Set.Icc (toReal a) (toReal b), |iteratedDeriv (d + 1) g x| ≤ M)
    (hm : 0 < m) (hab : toReal a ≤ toReal b)
    (hnode : ∀ i : Fin n, toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hγn : Rounding.GammaValid (unitRoundoff R) (n - 1))
    (hγm : Rounding.GammaValid (unitRoundoff R) (m - 1)) (hL0 : 0 ≤ L)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      |toReal (f x) - g (toReal x)| ≤ εf)
    (hG : ∀ x ∈ Set.Icc (toReal a) (toReal b), |g x| ≤ G) :
    let u := unitRoundoff R
    let η := underflowBound R
    let H := toReal b - toReal a
    let A := |toReal a| + |toReal b|
    let W₀ := ∑ i : Fin n, |r₀.weights[i]|
    let W := ∑ i : Fin n, |toReal r.weights[i]|
    let h := H / m
    let E₀ := Rounding.gamma u 20 * (A + H) + 3 * (m * η)
    let Ex := 3 * E₀ + 4 * u * (2 * A + H) + 4 * η
    let Eh := 6 / 5 * E₀ + 2 * u * H + η
    let ρ := H / (2 * m)
    let S := (1 + u) * W * (εf + L * Ex) + u * (W * G) + n * η
    let Es := Rounding.gamma u (n - 1) * (W * G + S) + S
    let Ep := (1 + u) * (Eh * (W * G + Es) + ρ * Es) + u * (ρ * (W * G)) + η
    let convergence := (W₀ / 2 + 1) / d.factorial * H * h ^ (d + 1) * M
    let ruleData := H / 2 * (n * G + W * L * (h / 2)) * δ
    let rounding := Rounding.gamma u (m - 1) * (H * W * G / 2 + m * Ep) + m * Ep
    (∀ x ∈ Set.Icc (toReal a - Ex) (toReal b + Ex),
      ∀ y ∈ Set.Icc (toReal a - Ex) (toReal b + Ex), |g x - g y| ≤ L * |x - y|) →
    r.CompositeFinite m a b → ROps.IsFinite (r.composite m f a b) →
    |toReal (r.composite m f a b) - ∫ x in toReal a..toReal b, g x| ≤
      convergence + ruleData + rounding :=
  fun hLip hgrid hfin =>
    Spec.Quad.Rule.composite_rounding_integral_le r r₀ m f g a b hr hnode₀ hδx hδw hgd hM hm hab
      hnode hγ hηu hγn hγm hL0 hf hG hLip hgrid hfin

end SciLean.Quad
