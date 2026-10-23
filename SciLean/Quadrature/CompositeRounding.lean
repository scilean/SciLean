module

public import SciLean.Quadrature.Composite
public import SciLean.Quadrature.Internal.Spec.CompositeRounding

/-!
# Quadrature: rounding of composite rules

Statement category: rounding (design §2.2). The floating-point rounding error of `Rule.composite`
at a scalar `R` with the standard model of arithmetic (`LawfulRoundingROps`): `u = unitRoundoff R`
is the relative error of one rounded operation and `η = underflowBound R` the absolute error of
`*` and `/` in the underflow range. `Rule.composite_rounding_le` bounds the computed value against
the composite rule with the real rule data (`Rule.toReal`) applied to an exact integrand `g`;
`Rule.composite_rounding_eq_of_exact` is the case `u = η = 0`, which is `CompositeSpec`.

`SciLean.LawfulRoundingNatCast` is the missing rounding law of `Nat.cast` (`GAP(N28)`, design §12):
the grid points `(k : R)` and the literal `2` of the rule are casts.
-/

@[expose] public section

namespace SciLean.Quad

open NumLean

variable {R Rs : Type} [RealModelOps R Rs] [ToReal R] [LawfulRoundingROps R]
  [SciLean.LawfulRoundingNatCast R]

/-- The same rule with `toReal` of each node and weight: the rule of the exact side of the rounding
bounds. Proof: by definition. -/
noncomputable abbrev Rule.toReal {n : ℕ} (r : Rule R n) : Rule ℝ n := Spec.Quad.Rule.toReal r

omit [ToReal R] [LawfulRoundingROps R] [SciLean.LawfulRoundingNatCast R] in
/-- The finiteness of the operands that `Rule.composite r m f a b` computes with, besides the
finiteness of its result: `b - a`, `(m : R)` and `(2 : R)` are finite, and for every panel `k < m`,
with `h := (b - a) / m`, `a_k := a + k * h` and `b_k := a + (k + 1) * h`, the operands `a_k + b_k`
and `b_k - a_k` of the two divisions by `2` and every evaluation point
`(a_k + b_k) / 2 + (b_k - a_k) / 2 * r.nodes[i]` are finite.

It is a hypothesis because finiteness does not propagate through `/` in NumLean's model (a finite
quotient does not make its operands finite), nor through the user's `f`, so the finiteness of the
result alone does not give it. Proof: by definition. -/
def Rule.CompositeFinite {n : ℕ} (r : Rule R n) (m : ℕ) (a b : R) : Prop :=
  let h := (b - a) / (m : R)
  let ak := fun k : ℕ => a + (k : R) * h
  let bk := fun k : ℕ => a + ((k : R) + 1) * h
  ROps.IsFinite (b - a) ∧ ROps.IsFinite (m : R) ∧ ROps.IsFinite (2 : R) ∧
    ∀ k < m, ROps.IsFinite (ak k + bk k) ∧ ROps.IsFinite (bk k - ak k) ∧
      ∀ i : Fin n, ROps.IsFinite ((ak k + bk k) / 2 + (bk k - ak k) / 2 * r.nodes[i])

/-- **Rounding error of the composite rule.** Let `â = toReal a ≤ b̂ = toReal b`, `u = unitRoundoff R`,
`η = underflowBound R`, `H = b̂ - â`, `A = |â| + |b̂|` and `W = ∑ |toReal r.weights[i]|`.
Assume `0 < m`, the real nodes lie in `[-1, 1]`, `20 u < 1`, `η ≤ u`, `γ_{n-1}` and `γ_{m-1}` are
valid, `f` is within `εf` of the exact integrand `g` (`|toReal (f x) - g (toReal x)| ≤ εf` at finite
`x` with finite `f x`), `|g| ≤ G` on `[â, b̂]`, and `g` is `L`-Lipschitz (`L ≥ 0`) at the points of
`[â, b̂]` up to the error `Ex` of the computed evaluation points. If the grid is finite
(`Rule.CompositeFinite`) and the result is finite, then the computed value is within `bound` of
`r.toReal.composite m g â b̂`, with these constants (`γ_k = Rounding.gamma u k`):
* `E₀`, the error of the computed panel ends `a_k`, `b_k`: `γ₂₀ (A + H) + 3 m η`;
* `Ex`, the error of a computed evaluation point (`Rule.evalPoint`), and `Eh`, the error of the
  computed half-width of a panel (`H / (2 m)`), both from `E₀`;
* `S`, the summed errors of the `n` leaves `wᵢ f(xᵢ)` of a panel, `Es`, the error of the sum over
  the nodes, `Ep`, the error of one panel, which has size at most `ρ W G`, `ρ = H / (2 m)`;
* `bound`, the error of the sum of the `m` panels.

Order of the bound: the panel widths contribute `O(m u A W G)` (through `E₀`, `Ex`, `Eh`), the
evaluation of `f` contributes `(b - a) W (εf + L Ex) / 2`, and the two sums contribute `γ_{n-1}` and
`γ_{m-1}` times the magnitudes `H W G / 2` plus the panel errors. The constants are crude, not
tight. Proof: routine. -/
theorem Rule.composite_rounding_le {n : ℕ} (r : Rule R n) (m : ℕ) (f : R → R) (g : ℝ → ℝ)
    (a b : R) {εf L G : ℝ} (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b)
    (hnode : ∀ i : Fin n, ToReal.toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hγ : Rounding.GammaValid (unitRoundoff R) 20) (hηu : underflowBound R ≤ unitRoundoff R)
    (hγn : Rounding.GammaValid (unitRoundoff R) (n - 1))
    (hγm : Rounding.GammaValid (unitRoundoff R) (m - 1)) (hL0 : 0 ≤ L)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      |ToReal.toReal (f x) - g (ToReal.toReal x)| ≤ εf)
    (hG : ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), |g x| ≤ G) :
    let u := unitRoundoff R
    let η := underflowBound R
    let H := ToReal.toReal b - ToReal.toReal a
    let A := |ToReal.toReal a| + |ToReal.toReal b|
    let W := ∑ i : Fin n, |ToReal.toReal r.weights[i]|
    let E₀ := Rounding.gamma u 20 * (A + H) + 3 * (m * η)
    let Ex := 3 * E₀ + 4 * u * (2 * A + H) + 4 * η
    let Eh := 6 / 5 * E₀ + 2 * u * H + η
    let ρ := H / (2 * m)
    let S := (1 + u) * W * (εf + L * Ex) + u * (W * G) + n * η
    let Es := Rounding.gamma u (n - 1) * (W * G + S) + S
    let Ep := (1 + u) * (Eh * (W * G + Es) + ρ * Es) + u * (ρ * (W * G)) + η
    let bound := Rounding.gamma u (m - 1) * (H * W * G / 2 + m * Ep) + m * Ep
    (∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), ∀ y : ℝ,
      |y - x| ≤ Ex → |g y - g x| ≤ L * |y - x|) →
    r.CompositeFinite m a b → ROps.IsFinite (r.composite m f a b) →
    |ToReal.toReal (r.composite m f a b) -
        r.toReal.composite m g (ToReal.toReal a) (ToReal.toReal b)| ≤ bound :=
  fun hLip hgrid hfin =>
    Spec.Quad.Rule.composite_rounding_le_of_grid r m f g a b hm hab hnode hγ hηu hγn hγm hL0 hf hG
      hLip hgrid hfin

/-- **Exact arithmetic**: the case `u = η = εf = 0` of `Rule.composite_rounding_le`, i.e.
`CompositeSpec` for the computed value. If `unitRoundoff R = 0`, `underflowBound R = 0`, `f` computes
`g` exactly at finite points with finite values, the real nodes lie in `[-1, 1]`, `g` is bounded on
`[â, b̂]`, and the grid and the result are finite, then
`toReal (r.composite m f a b) = r.toReal.composite m g (toReal a) (toReal b)`.
The Lipschitz constant is not needed (the computed evaluation points are exact); the bound on `g`
cannot be dropped, because the rounding bound asks for it, but it does not enter the result.
Proof: routine. -/
theorem Rule.composite_rounding_eq_of_exact {n : ℕ} (r : Rule R n) (m : ℕ) (f : R → R)
    (g : ℝ → ℝ) (a b : R) (hm : 0 < m) (hab : ToReal.toReal a ≤ ToReal.toReal b)
    (hnode : ∀ i : Fin n, ToReal.toReal r.nodes[i] ∈ Set.Icc (-1 : ℝ) 1)
    (hu : unitRoundoff R = 0) (hη : underflowBound R = 0)
    (hf : ∀ x : R, ROps.IsFinite x → ROps.IsFinite (f x) →
      ToReal.toReal (f x) = g (ToReal.toReal x))
    (hG : ∃ G, ∀ x ∈ Set.Icc (ToReal.toReal a) (ToReal.toReal b), |g x| ≤ G)
    (hgrid : r.CompositeFinite m a b) (hfin : ROps.IsFinite (r.composite m f a b)) :
    ToReal.toReal (r.composite m f a b) =
      r.toReal.composite m g (ToReal.toReal a) (ToReal.toReal b) :=
  Spec.Quad.Rule.composite_rounding_eq_of_exact r m f g a b hm hab hnode hu hη hf hG hgrid hfin

end SciLean.Quad
