/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Maps.Proper.Basic

/-!
# A taxonomy of business strategies

Tirole, §8.3 (pp. 323–328: §8.3.1 deterrence, §8.3.2 accommodation, §8.3.3 inducement of exit)
and the Answer to Exercise 8.7 (p. 355).

* The two-period model: second-stage profits `Π¹(K₁, x₁, x₂)`, `Π²(K₁, x₁, x₂)`, second-stage
  Nash equilibria `x₁*(K₁), x₂*(K₁)` (`TaxSecondStageNash`, built on Ch 5's `IsNashPair`),
  the entrant's and incumbent's reduced profits `taxEntrant`, `taxIncumbent`; deterrence and
  accommodation (`claim_8_3_a`); the stability notion (`IsStableAdjustment`), its exact
  characterisation for linear reaction functions (`tax_affine_stable_iff`), footnote 37
  (`footnote_8_37`, `footnote_8_37_stable`, `footnote_8_37_counterexample`), figure 8.8.
* Deterrence: just deterring (`claim_8_3_b`), footnote 38 (theorem of the maximum via a closed
  graph, `footnote_8_38_continuous`; the blockade argument `footnote_8_38`), the envelope
  decomposition into direct and strategic effects (`claim_8_3_c`), tough/soft and the animal
  taxonomy (`claim_8_3_d`), the open-loop comparison (`footnote_8_40`, `footnote_8_40_deriv`),
  the reaction-curve shift (`footnote_8_42`, `claim_8_3_e`).
* Accommodation: the decomposition (`claim_8_3_f`), the open-loop comparison under strict
  concavity (`footnote_8_44`), the sign rule (`claim_8_3_g`, `footnote_8_45`), the four cases
  (`claim_8_3_h`), figure 8.10 as a total function `taxTable` with `figure_8_10` and its
  derivation from the sign rule `figure_8_10_correct`; inducement of exit (`claim_8_3_i`).
* The modified Spence–Dixit game, linear instances in quantities (`tsdQ₁`, `tsdQ₂`) and in prices
  (`tsdP₁`, `tsdP₂`): global second-stage Nash equilibria, toughness, top dog / puppy dog, and
  Exercise 8.7 (`exercise_8_7`, `exercise_8_7_instance`); the clientele example.
* §8.5 (prices versus quantities) is in `TIOEntryAccommodationExit.PricesVersusQuantities`.

Departures (see the corrections file): footnote 37's condition is the local stability condition
only when the reaction curves slope the same way; footnote 40's informal comparison is pinned to
"entry would occur at the open-loop level"; footnote 38's theorem of the maximum is proved for
compact action spaces via a closed graph.
-/

namespace TIO.EntryAccommodationExit

/-! ## The two-period model (p. 323) -/

/-- The entrant's reduced-form second-period profit `Π²(K₁, x₁*(K₁), x₂*(K₁))` (Tirole, §8.3,
p. 324); `P₂ K x₁ x₂` is `Π²(K₁, x₁, x₂)`, entry cost included. -/
def taxEntrant (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : ℝ := P₂ K (x₁ K) (x₂ K)

/-- The incumbent's reduced-form profit under entry `Π¹(K₁, x₁*(K₁), x₂*(K₁))` (Tirole, §8.3.2,
p. 326). -/
def taxIncumbent (P₁ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : ℝ := P₁ K (x₁ K) (x₂ K)

/-- **Model** (Tirole, §8.3, p. 323): for every first-period choice `K₁`, the post-entry
choices `x₁*(K₁)`, `x₂*(K₁)` form a Nash equilibrium (Ch 5's `IsNashPair`, global best
responses) of the simultaneous second-period game with profits `Π¹(K₁, ·, ·)`, `Π²(K₁, ·, ·)`. -/
def TaxSecondStageNash (P₁ P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∀ K, ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b) (fun b a => P₂ K a b) (x₁ K)
    (x₂ K)

/-- **Model** (Tirole, §8.3, p. 323): the post-entry Nash equilibrium is unique. -/
def TaxUniqueSecondStage (P₁ P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  TaxSecondStageNash P₁ P₂ x₁ x₂ ∧ ∀ K a b,
    ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b) (fun b a => P₂ K a b) a b →
      a = x₁ K ∧ b = x₂ K

/-- Entry is **deterred** by `K₁` (Tirole, §8.3, p. 324): `Π²(K₁, x₁*(K₁), x₂*(K₁)) ≤ 0`. -/
def IsEntryDeterred (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  taxEntrant P₂ x₁ x₂ K ≤ 0

/-- Entry is **accommodated** at `K₁` (Tirole, §8.3, p. 324): `Π²(K₁, x₁*(K₁), x₂*(K₁)) > 0`. -/
def IsEntryAccommodated (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  0 < taxEntrant P₂ x₁ x₂ K

/-- Entry is **blockaded** (Tirole, §8.3, p. 324): some monopoly choice of `K₁` (a global
maximiser of the reduced monopoly profit `M(K₁) = Π¹ᵐ(K₁, x₁ᵐ(K₁))`) deters entry. -/
def IsEntryBlockaded (M : ℝ → ℝ) (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∃ K, (∀ K', M K' ≤ M K) ∧ IsEntryDeterred P₂ x₁ x₂ K

/-- **Claim** (Tirole, §8.3, p. 324): every `K₁` either deters or accommodates entry, never both;
the blockaded case is a case of deterrence. -/
theorem claim_8_3_a (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (M : ℝ → ℝ) :
    (∀ K, IsEntryDeterred P₂ x₁ x₂ K ↔ ¬ IsEntryAccommodated P₂ x₁ x₂ K) ∧
      (IsEntryBlockaded M P₂ x₁ x₂ → ∃ K, IsEntryDeterred P₂ x₁ x₂ K) := by
  refine ⟨fun K => ?_, fun ⟨K, _, hK⟩ => ⟨K, hK⟩⟩
  unfold IsEntryDeterred IsEntryAccommodated
  exact not_lt.symm

/-! ## Stability of the second-period equilibrium (pp. 323–324, footnote 37, figure 8.8) -/

open Filter Topology in
/-- **Stability** (Tirole, §8.3, pp. 323–324). Firm 1 picks an arbitrary `x₁`, firm 2 reacts
with `R₂(x₁)`, firm 1 reacts with `R₁(R₂(x₁))`, and so forth (myopic adjustment, or rational
firms with `δ = 0`). The equilibrium `(a₁, a₂)` is stable if this process converges to it from
any initial position: firm 1's choices `(R₁ ∘ R₂)ⁿ(x₁)` tend to `a₁` and firm 2's replies tend
to `a₂`. -/
def IsStableAdjustment (R₁ R₂ : ℝ → ℝ) (a₁ a₂ : ℝ) : Prop :=
  ∀ x₀ : ℝ, Tendsto (fun n : ℕ => (R₁ ∘ R₂)^[n] x₀) atTop (𝓝 a₁) ∧
    Tendsto (fun n : ℕ => R₂ ((R₁ ∘ R₂)^[n] x₀)) atTop (𝓝 a₂)

/-- A linear reaction function through the equilibrium: `R(x) = a + r (x − b)`, slope `r`. -/
def taxAffine (a b r x : ℝ) : ℝ := a + r * (x - b)

theorem taxAffine_iterate (a₁ a₂ r₁ r₂ x : ℝ) (n : ℕ) :
    (taxAffine a₁ a₂ r₁ ∘ taxAffine a₂ a₁ r₂)^[n] x = a₁ + (r₁ * r₂) ^ n * (x - a₁) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Function.comp_apply, taxAffine]
    ring

open Filter Topology in
/-- Linear reaction functions with slopes `r₁ = R₁'`, `r₂ = R₂'`: the adjustment process is
stable iff `|r₁ r₂| < 1`. -/
theorem tax_affine_stable_iff (a₁ a₂ r₁ r₂ : ℝ) :
    IsStableAdjustment (taxAffine a₁ a₂ r₁) (taxAffine a₂ a₁ r₂) a₁ a₂ ↔ |r₁ * r₂| < 1 := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have h1 := (h (a₁ + 1)).1
    simp only [taxAffine_iterate, add_sub_cancel_left, mul_one] at h1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 1 one_pos
    have hd := hN N le_rfl
    rw [Real.dist_eq, add_sub_cancel_left, abs_pow] at hd
    linarith [one_le_pow₀ (n := N) hge]
  · intro hlt x₀
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt
    have h1 : Tendsto (fun n : ℕ => a₁ + (r₁ * r₂) ^ n * (x₀ - a₁)) atTop (𝓝 a₁) := by
      simpa using (hp.mul_const (x₀ - a₁)).const_add a₁
    refine ⟨by simpa only [taxAffine_iterate] using h1, ?_⟩
    have h2 : Tendsto (fun n : ℕ => taxAffine a₂ a₁ r₂ (a₁ + (r₁ * r₂) ^ n * (x₀ - a₁))) atTop
        (𝓝 (taxAffine a₂ a₁ r₂ a₁)) :=
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto
        a₁).comp h1
    simpa only [taxAffine_iterate, taxAffine, sub_self, mul_zero, add_zero] using h2

/-- **Footnote 37** (Tirole, §8.3, p. 324). With `Π¹₁₁ < 0` and `Π²₂₂ < 0`, the reaction slopes
are `R₁' = Π¹₁₂/(−Π¹₁₁)` and `R₂' = Π²₁₂/(−Π²₂₂)` (Ch 5's equation (5), `introII_eq_5`), and
Tirole's condition `Π¹₁₁Π²₂₂ > Π¹₁₂Π²₁₂` is exactly `R₁'R₂' < 1` (the slope comparison of the
hint). -/
theorem footnote_8_37 {d₁₁ d₁₂ e₂₂ e₁₂ : ℝ} (h₁ : d₁₁ < 0) (h₂ : e₂₂ < 0) :
    d₁₂ * e₁₂ < d₁₁ * e₂₂ ↔ d₁₂ / -d₁₁ * (e₁₂ / -e₂₂) < 1 := by
  have hp : 0 < -d₁₁ * -e₂₂ := mul_pos (neg_pos.2 h₁) (neg_pos.2 h₂)
  rw [div_mul_div_comm, div_lt_one hp, neg_mul_neg]

/-- **Footnote 37** (Tirole, §8.3, p. 324), local stability. For linear reaction functions that
slope the same way (`r₁ r₂ ≥ 0`, strategic substitutes for both or complements for both), the
adjustment process is stable iff `r₁ r₂ < 1`, i.e. iff `Π¹₁₁Π²₂₂ > Π¹₁₂Π²₁₂`. -/
theorem footnote_8_37_stable (a₁ a₂ : ℝ) {r₁ r₂ : ℝ} (h : 0 ≤ r₁ * r₂) :
    IsStableAdjustment (taxAffine a₁ a₂ r₁) (taxAffine a₂ a₁ r₂) a₁ a₂ ↔ r₁ * r₂ < 1 := by
  rw [tax_affine_stable_iff, abs_of_nonneg h]

/-- **Footnote 37** (Tirole, §8.3, p. 324), counterexample: when the reaction curves slope in
opposite directions the printed condition is not sufficient. With `Π¹₁₁ = Π²₂₂ = −1`,
`Π¹₁₂ = 2`, `Π²₁₂ = −1` (so `R₁' = 2`, `R₂' = −1`) the condition `Π¹₁₁Π²₂₂ > Π¹₁₂Π²₁₂` holds but
the adjustment process is not stable. -/
theorem footnote_8_37_counterexample (a₁ a₂ : ℝ) :
    (2 : ℝ) * (-1) < (-1) * (-1) ∧
      ¬ IsStableAdjustment (taxAffine a₁ a₂ 2) (taxAffine a₂ a₁ (-1)) a₁ a₂ := by
  refine ⟨by norm_num, ?_⟩
  rw [tax_affine_stable_iff]
  norm_num

/-- **Figure 8.8** (Tirole, §8.3, p. 324): stable second-period equilibria with strategic
substitutes (both reaction curves downward sloping, `R₁' = R₂' = −1/2`, `R₁` steeper in the
`(x₁, x₂)` plane) and with strategic complements (`R₁' = R₂' = 1/2`). -/
theorem figure_8_8 (a₁ a₂ : ℝ) :
    IsStableAdjustment (taxAffine a₁ a₂ (-1 / 2)) (taxAffine a₂ a₁ (-1 / 2)) a₁ a₂ ∧
      IsStableAdjustment (taxAffine a₁ a₂ (1 / 2)) (taxAffine a₂ a₁ (1 / 2)) a₁ a₂ := by
  constructor <;> rw [tax_affine_stable_iff] <;> norm_num [abs_of_pos]

/-! ## Partial derivatives in `(K₁, x₁, x₂)` and the envelope theorem -/

/-- The linear form `(k, u, v) ↦ g_K k + g₁ u + g₂ v`: the total derivative of a function of
`(K₁, x₁, x₂)` with partial derivatives `g_K`, `g₁`, `g₂`. -/
noncomputable def taxLin (gK g₁ g₂ : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  gK • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    g₁ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    g₂ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem taxLin_apply (gK g₁ g₂ : ℝ) (v : ℝ × ℝ × ℝ) :
    taxLin gK g₁ g₂ v = gK * v.1 + g₁ * v.2.1 + g₂ * v.2.2 := by
  simp [taxLin]

/-- `F(K₁, x₁, x₂)` is (Fréchet) differentiable at `(K, a, b)` with partial derivatives
`∂F/∂K₁ = g_K`, `∂F/∂x₁ = g₁`, `∂F/∂x₂ = g₂` (Tirole's "these functions are assumed to be
differentiable", p. 323). -/
def HasTaxPartials (F : ℝ → ℝ → ℝ → ℝ) (gK g₁ g₂ K a b : ℝ) : Prop :=
  HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂) (K, a, b)

/-- The chain rule along the equilibrium path `K ↦ (K, y₁(K), y₂(K))`. -/
theorem tax_chain {F : ℝ → ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ} {K gK g₁ g₂ d₁ d₂ : ℝ}
    (hF : HasTaxPartials F gK g₁ g₂ K (y₁ K) (y₂ K)) (h₁ : HasDerivAt y₁ d₁ K)
    (h₂ : HasDerivAt y₂ d₂ K) :
    HasDerivAt (fun k => F k (y₁ k) (y₂ k)) (gK + g₁ * d₁ + g₂ * d₂) K := by
  have hp : HasDerivAt (fun k => (k, y₁ k, y₂ k)) ((1 : ℝ), d₁, d₂) K :=
    (hasDerivAt_id' K).prodMk (h₁.prodMk h₂)
  have hF' : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂)
      (K, y₁ K, y₂ K) := hF
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun k => (k, y₁ k, y₂ k)) K hF' hp
  rw [taxLin_apply, mul_one] at hc
  exact hc

/-- The partial derivative in `x₁`. -/
theorem tax_partial₁ {F : ℝ → ℝ → ℝ → ℝ} {gK g₁ g₂ K a b : ℝ}
    (hF : HasTaxPartials F gK g₁ g₂ K a b) : HasDerivAt (fun x => F K x b) g₁ a := by
  have hp : HasDerivAt (fun x : ℝ => (K, x, b)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) a :=
    (hasDerivAt_const a K).prodMk ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
  have hF' : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂)
      (K, a, b) := hF
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (K, x, b)) a hF' hp
  rw [taxLin_apply] at hc
  simp only [mul_zero, mul_one, add_zero, zero_add] at hc
  exact hc

/-- The partial derivative in `x₂`. -/
theorem tax_partial₂ {F : ℝ → ℝ → ℝ → ℝ} {gK g₁ g₂ K a b : ℝ}
    (hF : HasTaxPartials F gK g₁ g₂ K a b) : HasDerivAt (fun x => F K a x) g₂ b := by
  have hp : HasDerivAt (fun x : ℝ => (K, a, x)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) b :=
    (hasDerivAt_const b K).prodMk ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
  have hF' : HasFDerivAt (fun v : ℝ × ℝ × ℝ => F v.1 v.2.1 v.2.2) (taxLin gK g₁ g₂)
      (K, a, b) := hF
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (K, a, x)) b hF' hp
  rw [taxLin_apply] at hc
  simp only [mul_zero, mul_one, add_zero, zero_add] at hc
  exact hc

/-! ## §8.3.1 Deterrence of entry (pp. 324–326) -/

/-- The incumbent's optimal deterring choice (Tirole, §8.3.1, p. 324): `K` maximises the reduced
monopoly profit `M(K₁) = Π¹ᵐ(K₁, x₁ᵐ(K₁))` among the choices with `D(K₁) ≤ 0`, where `D` is the
entrant's reduced profit `Π²(K₁, x₁*(K₁), x₂*(K₁))`. -/
def IsOptimalDeterrence (D M : ℝ → ℝ) (K : ℝ) : Prop :=
  D K ≤ 0 ∧ ∀ K', D K' ≤ 0 → M K' ≤ M K

open Topology in
/-- **Footnote 38** (Tirole, §8.3.1, p. 324), the theorem of the maximum. Mathlib has no Berge
maximum theorem; the property needed is proved via closed graphs (`continuous_of_isClosed_graph`).
If the second-period actions lie in a compact Hausdorff space `X`, `Π¹` and `Π²` are jointly
continuous, and for every `K₁` the second-period Nash equilibrium `x*(K₁)` is unique, then
`K₁ ↦ x*(K₁)` is continuous, and hence so is `K₁ ↦ Π²(K₁, x₁*(K₁), x₂*(K₁))`. -/
theorem footnote_8_38_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {P₁ P₂ : ℝ → X → X → ℝ} {x : ℝ → X × X}
    (hP₁ : Continuous fun v : ℝ × X × X => P₁ v.1 v.2.1 v.2.2)
    (hP₂ : Continuous fun v : ℝ × X × X => P₂ v.1 v.2.1 v.2.2)
    (hN : ∀ K, ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b) (fun b a => P₂ K a b)
      (x K).1 (x K).2)
    (hU : ∀ K a b, ShortRunPriceCompetition.IsNashPair (fun a b => P₁ K a b)
      (fun b a => P₂ K a b) a b → (a, b) = x K) :
    Continuous x ∧ Continuous fun K => P₂ K (x K).1 (x K).2 := by
  have hgraph : Function.graph x = (⋂ b : X, {p : ℝ × X × X | P₁ p.1 b p.2.2 ≤ P₁ p.1 p.2.1 p.2.2})
      ∩ ⋂ b : X, {p : ℝ × X × X | P₂ p.1 p.2.1 b ≤ P₂ p.1 p.2.1 p.2.2} := by
    ext ⟨K, y⟩
    simp only [Function.graph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro rfl
      exact ⟨(hN K).1, (hN K).2⟩
    · rintro ⟨h1, h2⟩
      exact (hU K y.1 y.2 ⟨h1, h2⟩).symm
  have hx : Continuous x := by
    refine continuous_of_isClosed_graph ?_
    rw [hgraph]
    refine (isClosed_iInter fun b => isClosed_le ?_ ?_).inter
      (isClosed_iInter fun b => isClosed_le ?_ ?_)
    · exact hP₁.comp (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_snd.comp continuous_snd)))
    · exact hP₁
    · exact hP₂.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        continuous_const))
    · exact hP₂
  exact ⟨hx, hP₂.comp (continuous_id.prodMk hx)⟩

/-- An instance of footnote 38's hypotheses: actions in `[0, 1]`, `Π¹ = −x₁²`, `Π² = −x₂² + K₁`,
with the unique second-period equilibrium `(0, 0)`. -/
theorem footnote_8_38_instance :
    let z : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    (∀ K, ShortRunPriceCompetition.IsNashPair
      (fun a b : Set.Icc (0 : ℝ) 1 => (fun _ (a _ : Set.Icc (0 : ℝ) 1) => -(a : ℝ) ^ 2) K a b)
      (fun b a => (fun K (_ b : Set.Icc (0 : ℝ) 1) => -(b : ℝ) ^ 2 + K) K a b) z z) ∧
    ∀ K a b, ShortRunPriceCompetition.IsNashPair
      (fun a b : Set.Icc (0 : ℝ) 1 => (fun _ (a _ : Set.Icc (0 : ℝ) 1) => -(a : ℝ) ^ 2) K a b)
      (fun b a => (fun K (_ b : Set.Icc (0 : ℝ) 1) => -(b : ℝ) ^ 2 + K) K a b) a b →
      (a, b) = (z, z) := by
  intro z
  refine ⟨fun K => ⟨fun b => ?_, fun b => ?_⟩, fun K a b h => ?_⟩
  · simp only [z]; nlinarith [sq_nonneg (b : ℝ)]
  · simp only [z]; nlinarith [sq_nonneg (b : ℝ)]
  · have h1 := h.1 z
    have h2 := h.2 z
    simp only [z] at h1 h2
    have ha : (a : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ)]
    have hb : (b : ℝ) = 0 := by nlinarith [sq_nonneg (b : ℝ)]
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

open Topology in
/-- **Footnote 38** (Tirole, §8.3.1, p. 324), the blockade argument. If `D` is continuous, the
reduced monopoly profit `M` is concave, and the optimal deterring choice `K` satisfies
`D(K) < 0`, then `K` is a global maximiser of `M`: the monopoly choice deters, entry is
blockaded. -/
theorem footnote_8_38 {D M : ℝ → ℝ} {K : ℝ} (hD : Continuous D)
    (hM : ConcaveOn ℝ Set.univ M) (hopt : IsOptimalDeterrence D M K) (hneg : D K < 0) :
    ∀ K', M K' ≤ M K := by
  have hev : ∀ᶠ y in 𝓝 K, D y < 0 :=
    hD.continuousAt.eventually_lt continuousAt_const hneg
  have hloc : IsLocalMax M K := hev.mono fun y hy => hopt.2 y hy.le
  exact IsMaxOn.of_isLocalMax_of_convex_univ hloc hM

/-- **Claim** (Tirole, §8.3.1, p. 324): ignoring blockade, the incumbent chooses `K₁` so as to
**just** deter entry, `Π²(K₁, x₁*(K₁), x₂*(K₁)) = 0`. Hypotheses: `D` continuous (footnote 38),
`M` concave, and entry not blockaded (every global maximiser of `M` accommodates entry). -/
theorem claim_8_3_b {D M : ℝ → ℝ} {K : ℝ} (hD : Continuous D) (hM : ConcaveOn ℝ Set.univ M)
    (hopt : IsOptimalDeterrence D M K) (hnb : ∀ K', (∀ K'', M K'' ≤ M K') → 0 < D K') :
    D K = 0 := by
  rcases hopt.1.lt_or_eq with hlt | heq
  · exact absurd (hnb K (footnote_8_38 hD hM hopt hlt)) (not_lt.2 hopt.1)
  · exact heq

/-- An instance of `claim_8_3_b`: `M(K) = −K²`, `D(K) = 1 − K`; the monopoly choice `0`
accommodates entry and the optimal deterring choice is `K = 1`, where `D(1) = 0`. -/
theorem claim_8_3_b_instance :
    IsOptimalDeterrence (fun K => 1 - K) (fun K => -K ^ 2) 1 ∧
      (∀ K', (∀ K'', -K'' ^ 2 ≤ -K' ^ 2) → 0 < 1 - K') := by
  refine ⟨⟨by norm_num, fun K' h => by nlinarith⟩, fun K' h => ?_⟩
  have := h 0
  nlinarith

/-- **Claim** (Tirole, §8.3.1, p. 324), the envelope decomposition. At a second-period Nash
equilibrium firm 2's first-order condition `∂Π²/∂x₂ = 0` holds, so the total derivative of the
entrant's reduced profit is the **direct effect** `∂Π²/∂K₁` plus the **strategic effect**
`(∂Π²/∂x₁)(dx₁*/dK₁)`. -/
theorem claim_8_3_c {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K gK g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ gK g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    g₂ = 0 ∧ HasDerivAt (taxEntrant P₂ x₁ x₂) (gK + g₁ * d₁) K := by
  have hg : g₂ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun b => (hN K).2 b)
      (tax_partial₂ hF)
  refine ⟨hg, ?_⟩
  have hc := tax_chain hF h₁ h₂
  rw [hg, zero_mul, add_zero] at hc
  exact hc

/-- **Claim** (Tirole, §8.3.1, p. 324): when `∂Π²/∂K₁ = 0` (`K₁` affects only firm 1's
technology), the total effect of `K₁` on `Π²` is the strategic effect alone. -/
theorem claim_8_3_c_noDirect {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    HasDerivAt (taxEntrant P₂ x₁ x₂) (g₁ * d₁) K := by
  simpa using (claim_8_3_c hN hF h₁ h₂).2

/-- Investment makes firm 1 **tough** at `K₁` (Tirole, §8.3.1, p. 325): `dΠ²/dK₁ < 0`. -/
def IsInvestmentTough (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ d, HasDerivAt (taxEntrant P₂ x₁ x₂) d K ∧ d < 0

/-- Investment makes firm 1 **soft** at `K₁` (Tirole, §8.3.1, p. 325): `dΠ²/dK₁ > 0`. -/
def IsInvestmentSoft (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ d, HasDerivAt (taxEntrant P₂ x₁ x₂) d K ∧ 0 < d

/-- A business strategy (Tirole, §8.3.1, p. 325), recorded as `(big, looksTough)`: whether
firm 1 is big/strong (over-invests) and whether it thereby looks tough/aggressive. -/
abbrev TaxStrategy : Type := Bool × Bool

/-- **Top dog**: be big or strong to look tough or aggressive. -/
def taxTopDog : TaxStrategy := (true, true)

/-- **Puppy dog**: be small or weak to look soft or inoffensive. -/
def taxPuppyDog : TaxStrategy := (false, false)

/-- **Lean and hungry look**: be small or weak to look tough or aggressive. -/
def taxLeanHungry : TaxStrategy := (false, true)

/-- **Fat cat**: be big or strong to look soft or inoffensive. -/
def taxFatCat : TaxStrategy := (true, false)

/-- **Claim** (Tirole, §8.3.1, p. 325). (i) Tough and soft exclude each other. (ii) The four
animals are distinct and exhaust the strategies. (iii) If investment makes firm 1 tough at every
`K₁`, more investment always helps deter (the set of deterring `K₁` is an upper set: "overinvest",
top dog); if it makes firm 1 soft everywhere, less investment helps (a lower set: "stay lean and
hungry"). -/
theorem claim_8_3_d (P₂ : ℝ → ℝ → ℝ → ℝ) (x₁ x₂ : ℝ → ℝ) :
    (∀ K, ¬ (IsInvestmentTough P₂ x₁ x₂ K ∧ IsInvestmentSoft P₂ x₁ x₂ K)) ∧
    (taxTopDog ≠ taxPuppyDog ∧ taxTopDog ≠ taxLeanHungry ∧ taxTopDog ≠ taxFatCat ∧
      taxPuppyDog ≠ taxLeanHungry ∧ taxPuppyDog ≠ taxFatCat ∧ taxLeanHungry ≠ taxFatCat ∧
      ∀ s : TaxStrategy, s = taxTopDog ∨ s = taxPuppyDog ∨ s = taxLeanHungry ∨ s = taxFatCat) ∧
    ((∀ K, IsInvestmentTough P₂ x₁ x₂ K) → ∀ K K', K ≤ K' → IsEntryDeterred P₂ x₁ x₂ K →
      IsEntryDeterred P₂ x₁ x₂ K') ∧
    ((∀ K, IsInvestmentSoft P₂ x₁ x₂ K) → ∀ K K', K' ≤ K → IsEntryDeterred P₂ x₁ x₂ K →
      IsEntryDeterred P₂ x₁ x₂ K') := by
  refine ⟨fun K ⟨⟨d, hd, hneg⟩, ⟨d', hd', hpos⟩⟩ => ?_, by decide, fun h K K' hKK' hK => ?_,
    fun h K K' hKK' hK => ?_⟩
  · rw [hd.unique hd'] at hneg
    exact absurd hpos (not_lt.2 hneg.le)
  · have hanti : StrictAnti (taxEntrant P₂ x₁ x₂) := strictAnti_of_deriv_neg fun k => by
      obtain ⟨d, hd, hneg⟩ := h k
      rw [hd.deriv]; exact hneg
    exact (hanti.antitone hKK').trans hK
  · have hmono : StrictMono (taxEntrant P₂ x₁ x₂) := strictMono_of_deriv_pos fun k => by
      obtain ⟨d, hd, hpos⟩ := h k
      rw [hd.deriv]; exact hpos
    exact (hmono.monotone hKK').trans hK

/-- **Footnote 40** (Tirole, §8.3.1, p. 325), pinned down. Compare the entry-deterring level `K_d`
(`D(K_d) ≤ 0`) with the open-loop level `K̄` at which entry would occur (`D(K̄) > 0`, the
non-blockaded case). If investment makes firm 1 tough on a set containing both (`D` strictly
decreasing), then `K_d > K̄` (overinvestment); if soft (`D` strictly increasing), `K_d < K̄`. -/
theorem footnote_8_40 {D : ℝ → ℝ} {S : Set ℝ} {Kd Kb : ℝ} (hKd : Kd ∈ S) (hKb : Kb ∈ S)
    (hdet : D Kd ≤ 0) (hacc : 0 < D Kb) :
    (StrictAntiOn D S → Kb < Kd) ∧ (StrictMonoOn D S → Kd < Kb) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    push Not at hc
    linarith [h.antitoneOn hKd hKb hc]
  · by_contra hc
    push Not at hc
    linarith [h.monotoneOn hKb hKd hc]

/-- **Footnote 40** (Tirole, §8.3.1, p. 325), derivative form: if investment makes firm 1 tough
at every `K₁` (`dΠ²/dK₁ < 0`), the entry-deterring level exceeds any level at which entry occurs,
in particular the open-loop level. -/
theorem footnote_8_40_deriv {P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {Kd Kb : ℝ}
    (htough : ∀ K, IsInvestmentTough P₂ x₁ x₂ K) (hdet : IsEntryDeterred P₂ x₁ x₂ Kd)
    (hacc : IsEntryAccommodated P₂ x₁ x₂ Kb) : Kb < Kd := by
  have hanti : StrictAnti (taxEntrant P₂ x₁ x₂) := strictAnti_of_deriv_neg fun k => by
    obtain ⟨d, hd, hneg⟩ := htough k
    rw [hd.deriv]; exact hneg
  exact (footnote_8_40 (S := Set.univ) (Set.mem_univ Kd) (Set.mem_univ Kb) hdet hacc).1
    (hanti.strictAntiOn _)

/-- **Footnote 42** (Tirole, §8.3.1, p. 325): the reaction curve shifts with marginal cost, by the
same revealed-preference argument as for a monopoly's price (Ch 1, `claim_1_1_1_1_f`). If `q`
maximises `x(P(x + q₂) − c)` and `q'` maximises `x(P(x + q₂) − c')` with `c < c'`, then
`q' ≤ q`: a lower marginal cost (higher `K₁`) moves firm 1's best reply out. -/
theorem footnote_8_42 {P : ℝ → ℝ} {q₂ c c' q q' : ℝ} (hc : c < c')
    (hq : ∀ x, x * (P (x + q₂) - c) ≤ q * (P (q + q₂) - c))
    (hq' : ∀ x, x * (P (x + q₂) - c') ≤ q' * (P (q' + q₂) - c')) : q' ≤ q := by
  have h1 := hq q'
  have h2 := hq' q
  nlinarith

/-- The comparative statics of a stable second-period equilibrium (Tirole, §8.3.1, p. 325, and
the Answer to Exercise 8.7, p. 355). Along the equilibrium path `y₁ = R₁(K, y₂)`,
`y₂ = R₂(y₁)`, if `R₁` shifts at rate `ρ_K` with slope `ρ₁` in `y₂`, `R₂` has slope `ρ₂`, and
`ρ₁ρ₂ < 1` (footnote 37's stability condition), then
`dy₁/dK = ρ_K/(1 − ρ₁ρ₂)` and `dy₂/dK = ρ₂ dy₁/dK`. -/
theorem tax_eqm_shift {R₁ : ℝ → ℝ → ℝ} {R₂ y₁ y₂ : ℝ → ℝ} {K ρK ρ₁ ρ₂ d₁ d₂ : ℝ}
    (he₁ : ∀ k, y₁ k = R₁ k (y₂ k)) (he₂ : ∀ k, y₂ k = R₂ (y₁ k))
    (hR₁ : HasFDerivAt (fun z : ℝ × ℝ => R₁ z.1 z.2)
      (ρK • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (K, y₂ K))
    (hR₂ : HasDerivAt R₂ ρ₂ (y₁ K)) (hy₁ : HasDerivAt y₁ d₁ K) (hy₂ : HasDerivAt y₂ d₂ K)
    (hst : ρ₁ * ρ₂ < 1) : d₁ = ρK / (1 - ρ₁ * ρ₂) ∧ d₂ = ρ₂ * d₁ := by
  have hfy₂ : y₂ = R₂ ∘ y₁ := funext he₂
  have hfy₁ : y₁ = (fun z : ℝ × ℝ => R₁ z.1 z.2) ∘ fun k => (k, y₂ k) := funext he₁
  have h2 : d₂ = ρ₂ * d₁ := by
    have := hR₂.comp K hy₁
    rw [← hfy₂] at this
    rw [hy₂.unique this, mul_comm]
  have h1 : d₁ = ρK + ρ₁ * d₂ := by
    have hp : HasDerivAt (fun k => (k, y₂ k)) ((1 : ℝ), d₂) K := (hasDerivAt_id' K).prodMk hy₂
    have := HasFDerivAt.comp_hasDerivAt (f := fun k => (k, y₂ k)) K hR₁ hp
    rw [← hfy₁] at this
    rw [hy₁.unique this]
    simp
  refine ⟨?_, h2⟩
  have hne : 1 - ρ₁ * ρ₂ ≠ 0 := by linarith
  field_simp
  rw [h2] at h1
  linarith

/-- **Claim** (Tirole, §8.3.1, p. 325), general sign form of the modified Spence–Dixit example:
when `K₁` shifts firm 1's reaction curve out (`ρ_K > 0`), quantities are strategic substitutes for
firm 2 (`R₂' = ρ₂ < 0`), the equilibrium is stable (`ρ₁ρ₂ < 1`), `∂Π²/∂K₁ = 0` and
`∂Π²/∂q₁ < 0`, the new equilibrium has a higher `q₁*` and a lower `q₂*`, and investment makes
firm 1 tough: top dog. -/
theorem claim_8_3_e {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ} {x₁ x₂ R₂ : ℝ → ℝ}
    {K ρK ρ₁ ρ₂ d₁ d₂ g₁ g₂ : ℝ} (hN : TaxSecondStageNash P₁ P₂ x₁ x₂)
    (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K)) (hg₁ : g₁ < 0)
    (he₁ : ∀ k, x₁ k = R₁ k (x₂ k)) (he₂ : ∀ k, x₂ k = R₂ (x₁ k))
    (hR₁ : HasFDerivAt (fun z : ℝ × ℝ => R₁ z.1 z.2)
      (ρK • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (K, x₂ K))
    (hR₂ : HasDerivAt R₂ ρ₂ (x₁ K)) (hy₁ : HasDerivAt x₁ d₁ K) (hy₂ : HasDerivAt x₂ d₂ K)
    (hρK : 0 < ρK) (hρ₂ : ρ₂ < 0) (hst : ρ₁ * ρ₂ < 1) :
    0 < d₁ ∧ d₂ < 0 ∧ IsInvestmentTough P₂ x₁ x₂ K := by
  obtain ⟨h1, h2⟩ := tax_eqm_shift he₁ he₂ hR₁ hR₂ hy₁ hy₂ hst
  have hd₁ : 0 < d₁ := by rw [h1]; exact div_pos hρK (by linarith)
  refine ⟨hd₁, by rw [h2]; exact mul_neg_of_neg_of_pos hρ₂ hd₁, g₁ * d₁,
    claim_8_3_c_noDirect hN hF hy₁ hy₂, mul_neg_of_neg_of_pos hg₁ hd₁⟩

/-- **Exercise 8.7** (Tirole, p. 325; Answer p. 355), general sign form. Second-period price
competition with differentiated substitutes: a lower marginal cost (higher `K₁`) shifts firm 1's
reaction curve to the left (`ρ_K < 0`), prices are strategic complements (`R₂' = ρ₂ > 0`), the
equilibrium is stable (`ρ₁ρ₂ < 1`), `∂Π²/∂K₁ = 0` and `∂Π²/∂p₁ > 0` (substitutes). Then both
equilibrium prices fall and investment makes firm 1 tough. -/
theorem exercise_8_7 {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {R₁ : ℝ → ℝ → ℝ} {x₁ x₂ R₂ : ℝ → ℝ}
    {K ρK ρ₁ ρ₂ d₁ d₂ g₁ g₂ : ℝ} (hN : TaxSecondStageNash P₁ P₂ x₁ x₂)
    (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K)) (hg₁ : 0 < g₁)
    (he₁ : ∀ k, x₁ k = R₁ k (x₂ k)) (he₂ : ∀ k, x₂ k = R₂ (x₁ k))
    (hR₁ : HasFDerivAt (fun z : ℝ × ℝ => R₁ z.1 z.2)
      (ρK • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (K, x₂ K))
    (hR₂ : HasDerivAt R₂ ρ₂ (x₁ K)) (hy₁ : HasDerivAt x₁ d₁ K) (hy₂ : HasDerivAt x₂ d₂ K)
    (hρK : ρK < 0) (hρ₂ : 0 < ρ₂) (hst : ρ₁ * ρ₂ < 1) :
    d₁ < 0 ∧ d₂ < 0 ∧ IsInvestmentTough P₂ x₁ x₂ K := by
  obtain ⟨h1, h2⟩ := tax_eqm_shift he₁ he₂ hR₁ hR₂ hy₁ hy₂ hst
  have hd₁ : d₁ < 0 := by rw [h1]; exact div_neg_of_neg_of_pos hρK (by linarith)
  refine ⟨hd₁, by rw [h2]; exact mul_neg_of_pos_of_neg hρ₂ hd₁, g₁ * d₁,
    claim_8_3_c_noDirect hN hF hy₁ hy₂, mul_neg_of_pos_of_neg hg₁ hd₁⟩

/-- **Example** (Tirole, §8.3.1, pp. 325–326), clientele. With a negative direct effect
(`∂Π²/∂K₁ < 0`, a captive clientele shrinks firm 2's market) and a positive strategic effect
(`(∂Π²/∂x₁)(dx₁*/dK₁) > 0`, the fat-cat effect without price discrimination), investment makes
firm 1 tough iff the strategic effect is smaller than the direct effect in absolute value, and soft
iff larger: the overall sign is ambiguous. -/
theorem tax_clientele {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K gK g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ gK g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    (IsInvestmentTough P₂ x₁ x₂ K ↔ g₁ * d₁ < -gK) ∧
      (IsInvestmentSoft P₂ x₁ x₂ K ↔ -gK < g₁ * d₁) := by
  have hd := (claim_8_3_c hN hF h₁ h₂).2
  constructor
  · constructor
    · rintro ⟨d, hd', hneg⟩
      rw [hd'.unique hd] at hneg
      linarith
    · intro h
      exact ⟨_, hd, by linarith⟩
  · constructor
    · rintro ⟨d, hd', hpos⟩
      rw [hd'.unique hd] at hpos
      linarith
    · intro h
      exact ⟨_, hd, by linarith⟩

/-! ## §8.3.2 Accommodation of entry (pp. 326–328) -/

/-- **Claim** (Tirole, §8.3.2, p. 326), the accommodation decomposition. By firm 1's own
first-order condition `∂Π¹/∂x₁ = 0`, `dΠ¹/dK₁` is the **direct** ("cost-minimising") effect
`∂Π¹/∂K₁` plus the **strategic** effect `(∂Π¹/∂x₂)(dx₂*/dK₁)`. -/
theorem claim_8_3_f {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K hK h₁ h₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₁ hK h₁ h₂ K (x₁ K) (x₂ K))
    (hd₁ : HasDerivAt x₁ d₁ K) (hd₂ : HasDerivAt x₂ d₂ K) :
    h₁ = 0 ∧ HasDerivAt (taxIncumbent P₁ x₁ x₂) (hK + h₂ * d₂) K := by
  have hg : h₁ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun b => (hN K).1 b)
      (tax_partial₁ hF)
  refine ⟨hg, ?_⟩
  have hc := tax_chain hF hd₁ hd₂
  rw [hg, zero_mul, add_zero] at hc
  exact hc

/-- For a strictly concave differentiable `V` with global maximiser `K*`, the derivative at `K̄`
has the sign of `K* − K̄`. -/
theorem tax_concave_compare {V : ℝ → ℝ} {Kb Ks v : ℝ} (hV : StrictConcaveOn ℝ Set.univ V)
    (hv : HasDerivAt V v Kb) (hmax : ∀ K, V K ≤ V Ks) :
    (Kb < Ks ↔ 0 < v) ∧ (Ks < Kb ↔ v < 0) := by
  have A : Kb < Ks → 0 < v := fun h => by
    have hs := hV.slope_lt_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hv
    rw [slope_def_field] at hs
    have : 0 ≤ (V Ks - V Kb) / (Ks - Kb) :=
      div_nonneg (by linarith [hmax Kb]) (by linarith)
    linarith
  have B : Ks < Kb → v < 0 := fun h => by
    have hs := hV.lt_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hv
    rw [slope_def_field] at hs
    have : (V Kb - V Ks) / (Kb - Ks) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hmax Kb]) (by linarith)
    linarith
  have C : Ks = Kb → v = 0 := fun h => by
    subst h
    exact IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hv
  refine ⟨⟨A, fun hv0 => ?_⟩, ⟨B, fun hv0 => ?_⟩⟩
  · rcases lt_trichotomy Kb Ks with h | h | h
    · exact h
    · linarith [C h.symm]
    · linarith [B h]
  · rcases lt_trichotomy Ks Kb with h | h | h
    · exact h
    · linarith [C h]
    · linarith [A h]

/-- **Footnote 44** (Tirole, §8.3.2, p. 326). The open-loop level `K̄` solves
`∂Π¹/∂K₁(K̄, x₁*(K̄), x₂*(K̄)) = 0`. If `Π¹(K₁, x₁*(K₁), x₂*(K₁))` is strictly concave with
maximiser `K*`, then `K* > K̄` iff the strategic effect `(∂Π¹/∂x₂)(dx₂*/dK₁)` at `K̄` is positive,
and `K* < K̄` iff it is negative: firm 1 over-invests (under-invests) to accommodate entry iff the
strategic effect is positive (negative). -/
theorem footnote_8_44 {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {Kb Ks h₁ h₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₁ 0 h₁ h₂ Kb (x₁ Kb) (x₂ Kb))
    (hd₁ : HasDerivAt x₁ d₁ Kb) (hd₂ : HasDerivAt x₂ d₂ Kb)
    (hconc : StrictConcaveOn ℝ Set.univ (taxIncumbent P₁ x₁ x₂))
    (hmax : ∀ K, taxIncumbent P₁ x₁ x₂ K ≤ taxIncumbent P₁ x₁ x₂ Ks) :
    (Kb < Ks ↔ 0 < h₂ * d₂) ∧ (Ks < Kb ↔ h₂ * d₂ < 0) := by
  have hd := (claim_8_3_f hN hF hd₁ hd₂).2
  rw [zero_add] at hd
  exact tax_concave_compare hconc hd hmax

/-- With `Π²(K₁, x₁, x₂) = Q(x₁, x₂) + h(K₁)` (any direct effect enters additively) and a unique
best reply `R₂` of firm 2, the second-period equilibrium satisfies `x₂*(K₁) = R₂(x₁*(K₁))`. -/
theorem tax_x₂_eq_R₂ {P₁ : ℝ → ℝ → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {x₁ x₂ R₂ : ℝ → ℝ}
    (hN : TaxSecondStageNash P₁ (fun K a b => Q a b + h K) x₁ x₂)
    (hR : ∀ a b, (∀ b', Q a b' ≤ Q a b) → b = R₂ a) (K : ℝ) : x₂ K = R₂ (x₁ K) :=
  hR _ _ fun b' => by have := (hN K).2 b'; simp only at this; linarith

/-- **Claim** (Tirole, §8.3.2, p. 326), the sign rule. If `x₂* = R₂ ∘ x₁*` (`tax_x₂_eq_R₂`), then
`dx₂*/dK₁ = R₂'(x₁*) dx₁*/dK₁`, and if the second-period actions have the same nature
(`∂Π¹/∂x₂` and `∂Π²/∂x₁` of the same sign), then
`sign((∂Π¹/∂x₂)(dx₂*/dK₁)) = sign((∂Π²/∂x₁)(dx₁*/dK₁)) × sign(R₂')`. -/
theorem claim_8_3_g {x₁ x₂ R₂ : ℝ → ℝ} {K d₁ r g₂₁ g₁₂ : ℝ} (hR : ∀ k, x₂ k = R₂ (x₁ k))
    (hx₁ : HasDerivAt x₁ d₁ K) (hR₂ : HasDerivAt R₂ r (x₁ K))
    (hsame : SignType.sign g₂₁ = SignType.sign g₁₂) :
    HasDerivAt x₂ (r * d₁) K ∧
      SignType.sign (g₂₁ * (r * d₁)) = SignType.sign (g₁₂ * d₁) * SignType.sign r := by
  have hf : x₂ = R₂ ∘ x₁ := funext hR
  refine ⟨by rw [hf]; exact hR₂.comp K hx₁, ?_⟩
  rw [sign_mul, sign_mul, sign_mul, hsame, mul_assoc, mul_comm (SignType.sign r)]

/-- **Footnote 45** (Tirole, §8.3.2, p. 327). When `∂Π²/∂K₁ = 0`, toughness (softness) is the
sign of the strategic effect in the entry-deterrence case: investment makes firm 1 tough iff
`(∂Π²/∂x₁)(dx₁*/dK₁) < 0`, soft iff `> 0`. -/
theorem footnote_8_45 {P₁ P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} {K g₁ g₂ d₁ d₂ : ℝ}
    (hN : TaxSecondStageNash P₁ P₂ x₁ x₂) (hF : HasTaxPartials P₂ 0 g₁ g₂ K (x₁ K) (x₂ K))
    (h₁ : HasDerivAt x₁ d₁ K) (h₂ : HasDerivAt x₂ d₂ K) :
    (IsInvestmentTough P₂ x₁ x₂ K ↔ g₁ * d₁ < 0) ∧ (IsInvestmentSoft P₂ x₁ x₂ K ↔ 0 < g₁ * d₁) :=
  by simpa using tax_clientele hN hF h₁ h₂

/-- **Claim** (Tirole, §8.3.2, p. 327), the four cases. Let `T = (∂Π²/∂x₁)(dx₁*/dK₁)` (the
deterrence strategic effect: `T < 0` tough, `T > 0` soft), `r = R₂'`, and `S` the accommodation
strategic effect with `sign S = sign T × sign r` (`claim_8_3_g`). Tough with `R' < 0`: `S > 0`,
over-invest (top dog); tough with `R' > 0`: `S < 0`, under-invest (puppy dog); soft with
`R' < 0`: `S < 0` (lean and hungry); soft with `R' > 0`: `S > 0`, over-invest (fat cat). -/
theorem claim_8_3_h {T r S : ℝ}
    (hsign : SignType.sign S = SignType.sign T * SignType.sign r) :
    (T < 0 → r < 0 → 0 < S) ∧ (T < 0 → 0 < r → S < 0) ∧ (0 < T → r < 0 → S < 0) ∧
      (0 < T → 0 < r → 0 < S) := by
  refine ⟨fun hT hr => ?_, fun hT hr => ?_, fun hT hr => ?_, fun hT hr => ?_⟩
  · rw [sign_neg hT, sign_neg hr] at hsign
    exact sign_eq_one_iff.1 (by rw [hsign]; decide)
  · rw [sign_neg hT, sign_pos hr] at hsign
    exact sign_eq_neg_one_iff.1 (by rw [hsign]; decide)
  · rw [sign_pos hT, sign_neg hr] at hsign
    exact sign_eq_neg_one_iff.1 (by rw [hsign]; decide)
  · rw [sign_pos hT, sign_pos hr] at hsign
    exact sign_eq_one_iff.1 (by rw [hsign]; decide)

/-- **Figure 8.10** as a total function (Tirole, §8.3.2, p. 327). Inputs: whether investment makes
firm 1 tough, whether actions are strategic substitutes (`R' < 0`), and whether firm 1 deters
(`true`, "D", or "D or E" by §8.3.3) or accommodates (`false`, "A"). Output: the strategy
`(big, looksTough)`. Deterrence: over-invest iff tough. Accommodation: over-invest iff the
strategic effect is positive, i.e. iff tough and substitutes, or soft and complements. Firm 1
looks tough iff it over-invests exactly when investment makes it tough. -/
def taxTable (tough subst deter : Bool) : TaxStrategy :=
  ((if deter then tough else decide (tough = subst)),
    decide ((if deter then tough else decide (tough = subst)) = tough))

/-- **Figure 8.10** (Tirole, §8.3.2, p. 327), the table's eight cells. Strategic complements:
tough gives A = puppy dog, D = top dog; soft gives A = fat cat, D = lean and hungry. Strategic
substitutes: tough gives top dog for A and D; soft gives lean and hungry for A and D. -/
theorem figure_8_10 :
    taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog ∧
    taxTable false false false = taxFatCat ∧ taxTable false false true = taxLeanHungry ∧
    taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog ∧
    taxTable false true false = taxLeanHungry ∧ taxTable false true true = taxLeanHungry := by
  decide

/-- **Figure 8.10** (Tirole, §8.3.2, p. 327), correctness from the sign rule. With `T ≠ 0` the
deterrence strategic effect (tough iff `T < 0`), `r = R₂' ≠ 0` and the accommodation strategic
effect `S` related by `sign S = sign T × sign r` (`claim_8_3_g`), the table's investment
prescription is "over-invest iff `S > 0`" under accommodation (footnote 44) and "over-invest iff
tough" under deterrence (footnote 40). -/
theorem figure_8_10_correct {T r S : ℝ} (hT : T ≠ 0) (hr : r ≠ 0)
    (hsign : SignType.sign S = SignType.sign T * SignType.sign r) :
    (taxTable (decide (T < 0)) (decide (r < 0)) false).1 = decide (0 < S) ∧
      (taxTable (decide (T < 0)) (decide (r < 0)) true).1 = decide (T < 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := claim_8_3_h hsign
  refine ⟨?_, by simp [taxTable]⟩
  rcases hT.lt_or_gt with hT' | hT' <;> rcases hr.lt_or_gt with hr' | hr'
  · simp [taxTable, hT', hr', h1 hT' hr']
  · simp [taxTable, hT', not_lt.2 hr'.le, not_lt.2 (h2 hT' hr').le]
  · simp [taxTable, hr', not_lt.2 hT'.le, not_lt.2 (h3 hT' hr').le]
  · simp [taxTable, not_lt.2 hT'.le, not_lt.2 hr'.le, h4 hT' hr']

/-! ## §8.3.3 Inducement of exit (p. 328) -/

/-- **Claim** (Tirole, §8.3.3, p. 328). Firm 2 is in the market and stays iff its second-period
profit `V(K₁)` exceeds its exit value `e`; with `Π² = V − e` (exit costs included), exit is
induced iff `Π² ≤ 0`, the deterrence condition, and `dΠ²/dK₁ = dV/dK₁`, so toughness and
softness, hence the whole taxonomy (`taxTable` with "D or E"), are unchanged. -/
theorem claim_8_3_i {P₂ : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ} (e K d : ℝ) :
    (IsEntryDeterred (fun K a b => P₂ K a b - e) x₁ x₂ K ↔ taxEntrant P₂ x₁ x₂ K ≤ e) ∧
      (HasDerivAt (taxEntrant (fun K a b => P₂ K a b - e) x₁ x₂) d K ↔
        HasDerivAt (taxEntrant P₂ x₁ x₂) d K) := by
  refine ⟨by simp [IsEntryDeterred, taxEntrant], ?_⟩
  have hf : taxEntrant (fun K a b => P₂ K a b - e) x₁ x₂ = fun k => taxEntrant P₂ x₁ x₂ k - e :=
    rfl
  rw [hf]
  exact hasDerivAt_sub_const_iff e

/-! ## The modified Spence–Dixit game: quantity competition (pp. 325, 327) -/

/-- An affine function `k ↦ α + β k` has derivative `β`. -/
theorem tax_affine_hasDerivAt (α β K : ℝ) : HasDerivAt (fun k => α + β * k) β K := by
  simpa using ((hasDerivAt_id' K).const_mul β).const_add α

/-- A concave quadratic `α x² + β x + γ` with `α < 0` is strictly concave. -/
theorem tax_quad_strictConcave {α : ℝ} (β γ : ℝ) (hα : α < 0) :
    StrictConcaveOn ℝ Set.univ fun x => α * x ^ 2 + β * x + γ := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hsq : 0 < (x - y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hxy)))
  have hpos : 0 < -α * a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos (neg_pos.2 hα) ha) hb) hsq
  nlinarith

/-- Firm 1's profit in the quantity game (Tirole, §8.3.1, p. 325): inverse demand `a − Q`,
second-period marginal cost `c₁(K) = c − K` (so `c₁' < 0`), investment cost `gK²/2`. -/
noncomputable def tsdQ₁ (a c g K q₁ q₂ : ℝ) : ℝ := q₁ * (a - q₁ - q₂ - (c - K)) - g * K ^ 2 / 2

/-- The entrant's profit in the quantity game: marginal cost `c`, entry cost `f`. -/
def tsdQ₂ (a c f _K q₁ q₂ : ℝ) : ℝ := q₂ * (a - q₁ - q₂ - c) - f

/-- Firm 1's Cournot output `q₁*(K) = (a − c + 2K)/3`. -/
noncomputable def tsdq₁ (a c K : ℝ) : ℝ := (a - c + 2 * K) / 3

/-- Firm 2's Cournot output `q₂*(K) = (a − c − K)/3`. -/
noncomputable def tsdq₂ (a c K : ℝ) : ℝ := (a - c - K) / 3

/-- Firm 1's reaction function in the quantity game, `R₁(K, q₂) = (a − q₂ − c + K)/2`. -/
noncomputable def tsdR₁q (a c K q₂ : ℝ) : ℝ := (a - q₂ - c + K) / 2

/-- Firm 2's reaction function in the quantity game, `R₂(q₁) = (a − q₁ − c)/2`. -/
noncomputable def tsdR₂q (a c q₁ : ℝ) : ℝ := (a - q₁ - c) / 2

/-- The quantity game's second-period equilibrium: `(q₁*(K), q₂*(K))` is the unique Nash
equilibrium for every `K` (global best responses over all real outputs), and the reaction
functions are the global best replies. -/
theorem tsd_quantity_nash (a c g f : ℝ) :
    TaxUniqueSecondStage (tsdQ₁ a c g) (tsdQ₂ a c f) (tsdq₁ a c) (tsdq₂ a c) ∧
      (∀ K q₂ x, tsdQ₁ a c g K x q₂ ≤ tsdQ₁ a c g K (tsdR₁q a c K q₂) q₂) ∧
      ∀ K q₁ x, tsdQ₂ a c f K q₁ x ≤ tsdQ₂ a c f K q₁ (tsdR₂q a c q₁) := by
  refine ⟨⟨fun K => ⟨fun b => ?_, fun b => ?_⟩, fun K u v h => ?_⟩, fun K q₂ x => ?_,
    fun K q₁ x => ?_⟩
  · simp only [tsdQ₁, tsdq₁, tsdq₂]; nlinarith [sq_nonneg (b - (a - c + 2 * K) / 3)]
  · simp only [tsdQ₂, tsdq₁, tsdq₂]; nlinarith [sq_nonneg (b - (a - c - K) / 3)]
  · have h1 := h.1 ((a - v - c + K) / 2)
    have h2 := h.2 ((a - u - c) / 2)
    simp only [tsdQ₁, tsdQ₂] at h1 h2
    have e1 : (u - (a - v - c + K) / 2) ^ 2 ≤ 0 := by nlinarith
    have e2 : (v - (a - u - c) / 2) ^ 2 ≤ 0 := by nlinarith
    have f1 : u - (a - v - c + K) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm e1 (sq_nonneg _))
    have f2 : v - (a - u - c) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm e2 (sq_nonneg _))
    simp only [tsdq₁, tsdq₂]
    constructor <;> linarith
  · simp only [tsdQ₁, tsdR₁q]; nlinarith [sq_nonneg (x - (a - q₂ - c + K) / 2)]
  · simp only [tsdQ₂, tsdR₂q]; nlinarith [sq_nonneg (x - (a - q₁ - c) / 2)]

/-- Stability of the quantity game's equilibrium: the reaction curves are linear with slopes
`−1/2`, and the adjustment process converges (figure 8.8, strategic substitutes). -/
theorem tsd_quantity_stable (a c K : ℝ) :
    IsStableAdjustment (tsdR₁q a c K) (tsdR₂q a c) (tsdq₁ a c K) (tsdq₂ a c K) := by
  have h1 : tsdR₁q a c K = taxAffine (tsdq₁ a c K) (tsdq₂ a c K) (-1 / 2) := by
    funext x; simp only [tsdR₁q, taxAffine, tsdq₁, tsdq₂]; ring
  have h2 : tsdR₂q a c = taxAffine (tsdq₂ a c K) (tsdq₁ a c K) (-1 / 2) := by
    funext x; simp only [tsdR₂q, taxAffine, tsdq₁, tsdq₂]; ring
  rw [h1, h2, tax_affine_stable_iff]
  norm_num [abs_of_pos]

/-- The partial derivatives of the entrant's quantity-game profit: `∂Π²/∂K = 0`,
`∂Π²/∂q₁ = −q₂`, `∂Π²/∂q₂ = a − q₁ − 2q₂ − c`. -/
theorem tsd_quantity_partials₂ (a c f K q₁ q₂ : ℝ) :
    HasTaxPartials (tsdQ₂ a c f) 0 (-q₂) (a - q₁ - 2 * q₂ - c) K q₁ q₂ := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.snd
  have h := (h2.mul (((h1.const_sub a).sub h2).sub_const c)).sub_const f
  unfold HasTaxPartials tsdQ₂
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp [taxLin_apply]
  ring

/-- The partial derivatives of firm 1's quantity-game profit: `∂Π¹/∂K = q₁ − gK`,
`∂Π¹/∂q₁ = a − 2q₁ − q₂ − c + K`, `∂Π¹/∂q₂ = −q₁`. -/
theorem tsd_quantity_partials₁ (a c g K q₁ q₂ : ℝ) :
    HasTaxPartials (tsdQ₁ a c g) (q₁ - g * K) (a - 2 * q₁ - q₂ - c + K) (-q₁) K q₁ q₂ := by
  have hK : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (K, q₁, q₂) := hasFDerivAt_fst
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, q₁, q₂) :=
    hasFDerivAt_snd.snd
  have h := (h1.mul (((h1.const_sub a).sub h2).sub (hK.const_sub c))).sub
    ((hK.mul hK).const_mul (g / 2))
  unfold HasTaxPartials tsdQ₁
  convert h using 1
  · funext v; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [taxLin_apply]
    ring

theorem tsdq₁_hasDerivAt (a c K : ℝ) : HasDerivAt (tsdq₁ a c) (2 / 3) K := by
  have h : tsdq₁ a c = fun k => (a - c) / 3 + 2 / 3 * k := by
    funext k; simp only [tsdq₁]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

theorem tsdq₂_hasDerivAt (a c K : ℝ) : HasDerivAt (tsdq₂ a c) (-1 / 3) K := by
  have h : tsdq₂ a c = fun k => (a - c) / 3 + -1 / 3 * k := by
    funext k; simp only [tsdq₂]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

/-- The entrant's reduced profit in the quantity game is `q₂*(K)² − f`. -/
theorem tsd_quantity_entrant (a c f K : ℝ) :
    taxEntrant (tsdQ₂ a c f) (tsdq₁ a c) (tsdq₂ a c) K = tsdq₂ a c K ^ 2 - f := by
  simp only [taxEntrant, tsdQ₂, tsdq₁, tsdq₂]; ring

/-- **Claim** (Tirole, §8.3.1, p. 325; figure 8.9), the linear instance: a higher `K₁` (lower
marginal cost `c − K₁`) shifts firm 1's reaction curve out, raises `q₁*` and lowers `q₂*`, and
investment makes firm 1 tough wherever firm 2 is active (`K < a − c`): top dog to deter. Proved by
applying the general `claim_8_3_e`. -/
theorem claim_8_3_e_instance (a c g f K : ℝ) (hK : K < a - c) :
    0 < (2 / 3 : ℝ) ∧ (-1 / 3 : ℝ) < 0 ∧
      IsInvestmentTough (tsdQ₂ a c f) (tsdq₁ a c) (tsdq₂ a c) K := by
  have hR₁ : HasFDerivAt (fun z : ℝ × ℝ => tsdR₁q a c z.1 z.2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (K, tsdq₂ a c K) := by
    have := ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_add ((a - c) / 2)
      (x := (K, tsdq₂ a c K))
    convert this using 1
    funext z
    simp only [tsdR₁q]
    simp
    ring
  have hR₂ : HasDerivAt (tsdR₂q a c) (-1 / 2) (tsdq₁ a c K) := by
    have h : tsdR₂q a c = fun k => (a - c) / 2 + -1 / 2 * k := by
      funext k; simp only [tsdR₂q]; ring
    rw [h]; exact tax_affine_hasDerivAt _ _ _
  have hg : -tsdq₂ a c K < 0 := by simp only [tsdq₂]; linarith
  exact claim_8_3_e (tsd_quantity_nash a c g f).1.1 (tsd_quantity_partials₂ a c f K _ _) hg
    (fun k => by simp only [tsdq₁, tsdR₁q, tsdq₂]; ring)
    (fun k => by simp only [tsdq₂, tsdR₂q, tsdq₁]; ring) hR₁ hR₂ (tsdq₁_hasDerivAt a c K)
    (tsdq₂_hasDerivAt a c K) (by norm_num) (by norm_num) (by norm_num)

/-- **Example** (Tirole, §8.3.2, p. 327), the quantity game under accommodation. With
`q₁*, q₂* > 0`: the actions have the same nature (`∂Π¹/∂q₂ = −q₁ < 0`,
`∂Π²/∂q₁ = −q₂ < 0`); firm 1's accommodation strategic effect `(∂Π¹/∂q₂)(dq₂*/dK) = q₁/3` is
positive and `dΠ¹/dK = (q₁ − gK) + q₁/3`; investment makes firm 1 tough; so firm 1 is a top
dog whether it deters or accommodates (figure 8.10, strategic substitutes, tough). -/
theorem tsd_quantity_topDog (a c g f K : ℝ) (h₁ : 0 < tsdq₁ a c K) (h₂ : 0 < tsdq₂ a c K) :
    SignType.sign (-tsdq₁ a c K) = SignType.sign (-tsdq₂ a c K) ∧
      0 < -tsdq₁ a c K * (-1 / 3) ∧
      HasDerivAt (taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c))
        (tsdq₁ a c K - g * K + -tsdq₁ a c K * (-1 / 3)) K ∧
      -tsdq₂ a c K * (2 / 3) < 0 ∧
      taxTable true true false = taxTopDog ∧ taxTable true true true = taxTopDog := by
  refine ⟨by rw [sign_neg (neg_neg_iff_pos.2 h₁), sign_neg (neg_neg_iff_pos.2 h₂)],
    by nlinarith, ?_, by nlinarith, by decide, by decide⟩
  exact (claim_8_3_f (tsd_quantity_nash a c g f).1.1 (tsd_quantity_partials₁ a c g K _ _)
    (tsdq₁_hasDerivAt a c K) (tsdq₂_hasDerivAt a c K)).2

/-- **Footnote 44** (Tirole, p. 326), the quantity-game instance. For `a > c` and `g > 8/9` the
incumbent's reduced profit `(a − c + 2K)²/9 − gK²/2` is strictly concave, the open-loop level is
`K̄ = (a − c)/(3g − 2)` (`∂Π¹/∂K = q₁* − gK = 0`), the optimum is `K* = 4(a − c)/(9g − 8)`, and
`K̄ < K*`: firm 1 over-invests to accommodate (derived from `footnote_8_44`). -/
theorem tsd_quantity_overinvest {a c g f : ℝ} (hac : c < a) (hg : 8 / 9 < g) :
    StrictConcaveOn ℝ Set.univ (taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c)) ∧
    (∀ K, taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) K ≤
      taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) (4 * (a - c) / (9 * g - 8))) ∧
    tsdq₁ a c ((a - c) / (3 * g - 2)) - g * ((a - c) / (3 * g - 2)) = 0 ∧
    (a - c) / (3 * g - 2) < 4 * (a - c) / (9 * g - 8) := by
  set Kb := (a - c) / (3 * g - 2) with hKb
  set Ks := 4 * (a - c) / (9 * g - 8) with hKs
  have hV : taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) =
      fun K => (4 / 9 - g / 2) * K ^ 2 + 4 * (a - c) / 9 * K + (a - c) ^ 2 / 9 := by
    funext K; simp only [taxIncumbent, tsdQ₁, tsdq₁, tsdq₂]; ring
  have hconc : StrictConcaveOn ℝ Set.univ (taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c)) :=
    by rw [hV]; exact tax_quad_strictConcave _ _ (by linarith)
  have h9 : 9 * g - 8 ≠ 0 := by linarith
  have h3 : 3 * g - 2 ≠ 0 := by linarith
  have hk : 2 * (4 / 9 - g / 2) * Ks + 4 * (a - c) / 9 = 0 := by
    rw [hKs]; field_simp; ring
  have hmax : ∀ K, taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) K ≤
      taxIncumbent (tsdQ₁ a c g) (tsdq₁ a c) (tsdq₂ a c) Ks := by
    intro K
    rw [hV]
    have e : ((4 / 9 - g / 2) * Ks ^ 2 + 4 * (a - c) / 9 * Ks + (a - c) ^ 2 / 9) -
        ((4 / 9 - g / 2) * K ^ 2 + 4 * (a - c) / 9 * K + (a - c) ^ 2 / 9) =
        -(4 / 9 - g / 2) * (K - Ks) ^ 2 := by linear_combination (Ks - K) * hk
    nlinarith [sq_nonneg (K - Ks)]
  have hopen : tsdq₁ a c Kb - g * Kb = 0 := by
    simp only [tsdq₁]; rw [hKb]; field_simp; ring
  have hF : HasTaxPartials (tsdQ₁ a c g) 0 (a - 2 * tsdq₁ a c Kb - tsdq₂ a c Kb - c + Kb)
      (-tsdq₁ a c Kb) Kb (tsdq₁ a c Kb) (tsdq₂ a c Kb) := by
    have := tsd_quantity_partials₁ a c g Kb (tsdq₁ a c Kb) (tsdq₂ a c Kb)
    rwa [hopen] at this
  have h44 := footnote_8_44 (tsd_quantity_nash a c g f).1.1 hF (tsdq₁_hasDerivAt a c Kb)
    (tsdq₂_hasDerivAt a c Kb) hconc hmax
  have hq₁ : 0 < tsdq₁ a c Kb := by
    have hKb0 : 0 < Kb := by rw [hKb]; exact div_pos (by linarith) (by linarith)
    have : tsdq₁ a c Kb = g * Kb := by linarith
    rw [this]; exact mul_pos (by linarith) hKb0
  exact ⟨hconc, hmax, hopen, h44.1.2 (by nlinarith)⟩

/-- The sign rule (`tax_x₂_eq_R₂`, `claim_8_3_g`) in the quantity game. Firm 2's profit is
`Q(q₁, q₂) + h(K)` with `h ≡ −f`, its unique best reply is `R₂(q₁) = (a − q₁ − c)/2`, so
`q₂* = R₂ ∘ q₁*`, `dq₂*/dK = R₂'·dq₁*/dK = −1/3`, and with `q₁*, q₂* > 0` (same nature)
`sign((∂Π¹/∂q₂)(dq₂*/dK)) = sign((∂Π²/∂q₁)(dq₁*/dK)) × sign(R₂') = (−1)(−1) = +1`. -/
theorem tsd_quantity_signRule (a c g f K : ℝ) (h₁ : 0 < tsdq₁ a c K) (h₂ : 0 < tsdq₂ a c K) :
    HasDerivAt (tsdq₂ a c) (-1 / 2 * (2 / 3)) K ∧
      SignType.sign (-tsdq₁ a c K * (-1 / 2 * (2 / 3))) =
        SignType.sign (-tsdq₂ a c K * (2 / 3)) * SignType.sign (-1 / 2 : ℝ) := by
  have hQ : tsdQ₂ a c f = fun _ u v => v * (a - u - v - c) + (fun _ => -f) (0 : ℝ) := by
    funext K u v; simp only [tsdQ₂]; ring
  have hN := (tsd_quantity_nash a c g f).1.1
  rw [hQ] at hN
  have hR : ∀ k, tsdq₂ a c k = tsdR₂q a c (tsdq₁ a c k) :=
    tax_x₂_eq_R₂ (Q := fun u v => v * (a - u - v - c)) (h := fun _ => -f) hN
      (fun u v hv => by
        have := hv ((a - u - c) / 2)
        have e : (v - (a - u - c) / 2) ^ 2 ≤ 0 := by nlinarith
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm e (sq_nonneg _))
        simp only [tsdR₂q]; linarith)
  have hR₂ : HasDerivAt (tsdR₂q a c) (-1 / 2) (tsdq₁ a c K) := by
    have h : tsdR₂q a c = fun k => (a - c) / 2 + -1 / 2 * k := by
      funext k; simp only [tsdR₂q]; ring
    rw [h]; exact tax_affine_hasDerivAt _ _ _
  exact claim_8_3_g hR (tsdq₁_hasDerivAt a c K) hR₂
    (by rw [sign_neg (neg_neg_iff_pos.2 h₁), sign_neg (neg_neg_iff_pos.2 h₂)])

/-! ## The modified Spence–Dixit game: price competition (Exercise 8.7, p. 327 example) -/

/-- Firm 1's profit in the price game (Tirole, Exercise 8.7, p. 325): linear differentiated
demand `D₁ = a − p₁ + d p₂` (substitutes for `d > 0`), marginal cost `c − K`, investment cost
`gK²/2`. -/
noncomputable def tsdP₁ (a d c g K p₁ p₂ : ℝ) : ℝ :=
  (p₁ - (c - K)) * (a - p₁ + d * p₂) - g * K ^ 2 / 2

/-- The entrant's profit in the price game: demand `a − p₂ + d p₁`, marginal cost `c`, entry
cost `f`. -/
def tsdP₂ (a d c f _K p₁ p₂ : ℝ) : ℝ := (p₂ - c) * (a - p₂ + d * p₁) - f

/-- Firm 1's Bertrand price `p₁*(K) = (2(a + c − K) + d(a + c))/(4 − d²)`. -/
noncomputable def tsdp₁ (a d c K : ℝ) : ℝ := (2 * (a + c - K) + d * (a + c)) / (4 - d ^ 2)

/-- Firm 2's Bertrand price `p₂*(K) = (2(a + c) + d(a + c − K))/(4 − d²)`. -/
noncomputable def tsdp₂ (a d c K : ℝ) : ℝ := (2 * (a + c) + d * (a + c - K)) / (4 - d ^ 2)

/-- A firm with profit `(x − c₀)(A − x)` maximises it at `p` with `2p = A + c₀`. -/
theorem tax_linear_br {A c₀ p : ℝ} (h : 2 * p = A + c₀) (x : ℝ) :
    (x - c₀) * (A - x) ≤ (p - c₀) * (A - p) := by
  have e : (p - c₀) * (A - p) - (x - c₀) * (A - x) = (x - p) ^ 2 := by
    linear_combination (x - p) * h
  nlinarith [sq_nonneg (x - p)]

theorem tsdp_foc {a d c : ℝ} (hd : d ^ 2 < 4) (K : ℝ) :
    2 * tsdp₁ a d c K = a + d * tsdp₂ a d c K + (c - K) ∧
      2 * tsdp₂ a d c K = a + d * tsdp₁ a d c K + c := by
  have hne : 4 - d ^ 2 ≠ 0 := by linarith
  constructor <;> (simp only [tsdp₁, tsdp₂]; field_simp; ring)

/-- The price game's second-period equilibrium (`d² < 4`): `(p₁*(K), p₂*(K))` is a Nash
equilibrium for every `K` (global best responses). -/
theorem tsd_price_nash {a d c g f : ℝ} (hd : d ^ 2 < 4) :
    TaxSecondStageNash (tsdP₁ a d c g) (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) := by
  intro K
  obtain ⟨h1, h2⟩ := tsdp_foc (a := a) (c := c) hd K
  refine ⟨fun b => ?_, fun b => ?_⟩
  · simp only [tsdP₁]
    have := tax_linear_br (A := a + d * tsdp₂ a d c K) (c₀ := c - K) (p := tsdp₁ a d c K)
      (by linarith) b
    linarith
  · simp only [tsdP₂]
    have := tax_linear_br (A := a + d * tsdp₁ a d c K) (c₀ := c) (p := tsdp₂ a d c K)
      (by linarith) b
    linarith

/-- The partial derivatives of the entrant's price-game profit: `∂Π²/∂K = 0`,
`∂Π²/∂p₁ = d(p₂ − c)`, `∂Π²/∂p₂ = a − 2p₂ + d p₁ + c`. -/
theorem tsd_price_partials₂ (a d c f K p₁ p₂ : ℝ) :
    HasTaxPartials (tsdP₂ a d c f) 0 ((p₂ - c) * d) (a - 2 * p₂ + d * p₁ + c) K p₁ p₂ := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.snd
  have h := ((h2.sub_const c).mul ((h2.const_sub a).add (h1.const_mul d))).sub_const f
  unfold HasTaxPartials tsdP₂
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp [taxLin_apply]
  ring

/-- The partial derivatives of firm 1's price-game profit: `∂Π¹/∂K = D₁ − gK`,
`∂Π¹/∂p₁ = a − 2p₁ + d p₂ + c − K`, `∂Π¹/∂p₂ = d(p₁ − c + K)`. -/
theorem tsd_price_partials₁ (a d c g K p₁ p₂ : ℝ) :
    HasTaxPartials (tsdP₁ a d c g) (a - p₁ + d * p₂ - g * K) (a - 2 * p₁ + d * p₂ + c - K)
      ((p₁ - c + K) * d) K p₁ p₂ := by
  have hK : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
      (K, p₁, p₂) := hasFDerivAt_fst
  have h1 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (K, p₁, p₂) :=
    hasFDerivAt_snd.snd
  have h := ((h1.sub (hK.const_sub c)).mul ((h1.const_sub a).add (h2.const_mul d))).sub
    ((hK.mul hK).const_mul (g / 2))
  unfold HasTaxPartials tsdP₁
  convert h using 1
  · funext v; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]; ring
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [taxLin_apply]
    ring

theorem tsdp₁_hasDerivAt (a d c K : ℝ) : HasDerivAt (tsdp₁ a d c) (-2 / (4 - d ^ 2)) K := by
  have h : tsdp₁ a d c = fun k => (2 * (a + c) + d * (a + c)) / (4 - d ^ 2) +
      -2 / (4 - d ^ 2) * k := by
    funext k; simp only [tsdp₁]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

theorem tsdp₂_hasDerivAt (a d c K : ℝ) : HasDerivAt (tsdp₂ a d c) (-d / (4 - d ^ 2)) K := by
  have h : tsdp₂ a d c = fun k => (2 * (a + c) + d * (a + c)) / (4 - d ^ 2) +
      -d / (4 - d ^ 2) * k := by
    funext k; simp only [tsdp₂]; ring
  rw [h]; exact tax_affine_hasDerivAt _ _ K

/-- The entrant's reduced profit in the price game is `(p₂*(K) − c)² − f`. -/
theorem tsd_price_entrant {a d c f : ℝ} (hd : d ^ 2 < 4) (K : ℝ) :
    taxEntrant (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) K = (tsdp₂ a d c K - c) ^ 2 - f := by
  have h2 := (tsdp_foc (a := a) (c := c) hd K).2
  simp only [taxEntrant, tsdP₂]
  have : a - tsdp₂ a d c K + d * tsdp₁ a d c K = tsdp₂ a d c K - c := by linarith
  rw [this]; ring

/-- **Exercise 8.7** (Tirole, p. 325; Answer p. 355, figure 8.22), the linear instance. With
`0 < d < 2`: a lower marginal cost shifts `R₁` to the left, both prices fall
(`dp₁*/dK = −2/(4 − d²) < 0`, `dp₂*/dK = −d/(4 − d²) < 0`), investment makes firm 1 tough
wherever firm 2 prices above cost, and the entry-deterring `K_d` exceeds any level `K̄` at which
entry occurs (in particular the open-loop level, when entry is not blockaded there): firm 1
over-invests to deter. Derived from the general `exercise_8_7` and `footnote_8_40`. -/
theorem exercise_8_7_instance {a d c g f : ℝ} (hd0 : 0 < d) (hd2 : d < 2) :
    (∀ K, c < tsdp₂ a d c K → -2 / (4 - d ^ 2) < 0 ∧ -d / (4 - d ^ 2) < 0 ∧
      IsInvestmentTough (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) K) ∧
    ∀ Kd Kb, c < tsdp₂ a d c Kd → c < tsdp₂ a d c Kb →
      IsEntryDeterred (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) Kd →
      IsEntryAccommodated (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c) Kb → Kb < Kd := by
  have hd : d ^ 2 < 4 := by nlinarith
  have h4 : 0 < 4 - d ^ 2 := by linarith
  refine ⟨fun K hK => ?_, fun Kd Kb hKd hKb hdet hacc => ?_⟩
  · have hR₁ : HasFDerivAt (fun z : ℝ × ℝ => (a + d * z.2 + (c - z.1)) / 2)
        ((-1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (K, tsdp₂ a d c K) := by
      have := ((-1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_add ((a + c) / 2)
        (x := (K, tsdp₂ a d c K))
      convert this using 1
      funext z
      simp
      ring
    have hR₂ : HasDerivAt (fun x => (a + d * x + c) / 2) (d / 2) (tsdp₁ a d c K) := by
      have h : (fun x => (a + d * x + c) / 2) = fun x => (a + c) / 2 + d / 2 * x := by
        funext x; ring
      rw [h]; exact tax_affine_hasDerivAt _ _ _
    have hg : 0 < (tsdp₂ a d c K - c) * d := mul_pos (by linarith) hd0
    have hex := exercise_8_7 (R₁ := fun k p => (a + d * p + (c - k)) / 2)
      (R₂ := fun x => (a + d * x + c) / 2) (tsd_price_nash (g := g) hd)
      (tsd_price_partials₂ a d c f K _ _) hg
      (fun k => by have := (tsdp_foc (a := a) (c := c) hd k).1; linarith)
      (fun k => by have := (tsdp_foc (a := a) (c := c) hd k).2; linarith)
      hR₁ hR₂ (tsdp₁_hasDerivAt a d c K) (tsdp₂_hasDerivAt a d c K) (by norm_num)
      (by linarith) (by nlinarith)
    exact ⟨hex.1, hex.2.1, hex.2.2⟩
  · have hanti : StrictAntiOn (taxEntrant (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c))
        {K | c < tsdp₂ a d c K} := by
      intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq] at hx hy
      rw [tsd_price_entrant hd, tsd_price_entrant hd]
      have hlt : tsdp₂ a d c y < tsdp₂ a d c x := by
        simp only [tsdp₂]
        rw [div_lt_div_iff_of_pos_right h4]
        nlinarith
      nlinarith
    exact (footnote_8_40 (D := taxEntrant (tsdP₂ a d c f) (tsdp₁ a d c) (tsdp₂ a d c))
      (S := {K | c < tsdp₂ a d c K}) hKd hKb hdet hacc).1 hanti

/-- **Example** (Tirole, §8.3.2, p. 327), the price game under accommodation. With
`0 < d < 2` and `p₁* > c − K`: firm 1's strategic effect `(∂Π¹/∂p₂)(dp₂*/dK)
= d(p₁ − c + K)·(−d/(4 − d²))` is negative, so firm 1 under-invests to accommodate (puppy dog),
while deterrence calls for the top dog (tough, strategic complements). -/
theorem tsd_price_puppyDog {a d c g : ℝ} (hd0 : 0 < d) (hd2 : d < 2) (K : ℝ)
    (h₁ : c - K < tsdp₁ a d c K) :
    (tsdp₁ a d c K - c + K) * d * (-d / (4 - d ^ 2)) < 0 ∧
      HasDerivAt (taxIncumbent (tsdP₁ a d c g) (tsdp₁ a d c) (tsdp₂ a d c))
        (a - tsdp₁ a d c K + d * tsdp₂ a d c K - g * K +
          (tsdp₁ a d c K - c + K) * d * (-d / (4 - d ^ 2))) K ∧
      taxTable true false false = taxPuppyDog ∧ taxTable true false true = taxTopDog := by
  have hd : d ^ 2 < 4 := by nlinarith
  have h4 : 0 < 4 - d ^ 2 := by linarith
  refine ⟨mul_neg_of_pos_of_neg (mul_pos (by linarith) hd0)
    (div_neg_of_neg_of_pos (by linarith) h4), ?_, by decide, by decide⟩
  exact (claim_8_3_f (tsd_price_nash (f := 0) hd) (tsd_price_partials₁ a d c g K _ _)
    (tsdp₁_hasDerivAt a d c K) (tsdp₂_hasDerivAt a d c K)).2

end TIO.EntryAccommodationExit
