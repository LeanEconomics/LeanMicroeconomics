import MWGMarketPower.BertrandCosts
import MWGSimultaneousMoveGames.MixedStrategies
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MWGMarketPower.CapacityConstraints
import Mathlib.Analysis.Convex.Deriv
import MWGMarketPower.LinearCityCosts
import MWGMarketPower.CournotCosts
import TIOMonopoly.Pricing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Probability.CDF
import MWGMarketPower.MixedBertrand
import Mathlib.Analysis.Calculus.Deriv.Shift
import MWGMarketPower.Entry
import MWGMarketPower.RepeatedBertrand
import MWGMarketPower.EntryDeterrence
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strategic interaction: Nash equilibrium and reaction functions

Tirole, *The Theory of Industrial Organization*, Introduction to Part II, pp. 205-208.

A reusable two-firm API for the later modules of Part II. Firm `i` earns `Πⁱ(aᵢ, aⱼ)` (own action
first, as in the book).

* `IsNashPair` is Nash equilibrium (1); `introII_eq_1` identifies it with Chapter 8's
  `IsNashEquilibrium` of MWG's two-player game `bcGame` (MWG Ch 12). `IsBestResp`,
  `IsEpsNashPair` (an `ε`-equilibrium, used for Bertrand with asymmetric costs).
* `claim_introII_a`: the indifference principle for mixed strategies, for an arbitrary
  probability measure on the actions: if the mixed strategy `σ` is a best response then almost
  every action in its support earns the equilibrium (expected) profit, which is optimal among all
  feasible actions and all mixed strategies. `claim_introII_a_finite`: the same for finite games,
  from MWG's `isBestResponse_iff_support`.
* `claim_introII_b`: in a two-stage game with observed first-stage actions, a profile is a
  subgame-perfect equilibrium iff it induces a Nash equilibrium in every second-stage subgame and
  the first-stage actions are a Nash equilibrium of the reduced first-stage game.
* `introII_eq_2`, `introII_eq_3`: the first- and second-order conditions at a Nash equilibrium
  in real actions; `claim_introII_c`: if `Πⁱᵢᵢ < 0` everywhere the second-order condition holds
  and the first-order conditions characterise Nash equilibrium.
* `introII_eq_4`: the reaction function defined by `Πⁱᵢ(Rᵢ(aⱼ), aⱼ) = 0` is the unique best
  response; `footnote_introII_2`: its existence is a genuine assumption (a strictly concave
  profit without a best response); `claim_introII_d`: Nash iff `a₁* = R₁(a₂*)`, `a₂* = R₂(a₁*)`.
* `introII_eq_5`: the slope `Rᵢ' = Πⁱᵢⱼ / (−Πⁱᵢᵢ)`, from the chain rule applied to (4);
  `claim_introII_e`: `sign Rᵢ' = sign Πⁱᵢⱼ`; `StrategicComplements`, `StrategicSubstitutes`;
  `footnote_introII_4`: with strategic complements (substitutes) the reaction function is
  strictly increasing (decreasing). `si_quad_*`: a quadratic instance of every hypothesis bundle.

Departure: the book's "twice continuously differentiable" is replaced by the derivative facts
actually used (`HasDerivAt` hypotheses, and a joint derivative of `Πⁱᵢ` for (5)).
-/

namespace TIO.ShortRunPriceCompetition

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames MWG.MarketPower

/-! ### Nash equilibrium (p. 206) -/

/-- **Nash equilibrium** (Tirole, Introduction to Part II, p. 206, (1)). Firm `i` earns
`Πⁱ(aᵢ, aⱼ)`, its feasible actions forming the type `Aᵢ`. The pair `(a₁*, a₂*)` is a Nash
equilibrium iff `Πⁱ(aᵢ*, aⱼ*) ≥ Πⁱ(aᵢ, aⱼ*)` for both firms and every feasible `aᵢ`. -/
def IsNashPair {A₁ A₂ : Type*} (P₁ : A₁ → A₂ → ℝ) (P₂ : A₂ → A₁ → ℝ) (a₁ : A₁) (a₂ : A₂) :
    Prop :=
  (∀ b, P₁ b a₂ ≤ P₁ a₁ a₂) ∧ ∀ b, P₂ b a₁ ≤ P₂ a₂ a₁

/-- `a` is a best response, for a firm with profit `P(own, rival)`, to the rival action `b`. -/
def IsBestResp {A B : Type*} (P : A → B → ℝ) (b : B) (a : A) : Prop :=
  ∀ a', P a' b ≤ P a b

/-- An `ε`-Nash equilibrium: no firm gains more than `ε` by deviating. -/
def IsEpsNashPair {A₁ A₂ : Type*} (P₁ : A₁ → A₂ → ℝ) (P₂ : A₂ → A₁ → ℝ) (ε : ℝ) (a₁ : A₁)
    (a₂ : A₂) : Prop :=
  (∀ b, P₁ b a₂ ≤ P₁ a₁ a₂ + ε) ∧ ∀ b, P₂ b a₁ ≤ P₂ a₂ a₁ + ε

/-- A Nash equilibrium is a pair of mutual best responses (Tirole, p. 207). -/
theorem isNashPair_iff_bestResp {A₁ A₂ : Type*} (P₁ : A₁ → A₂ → ℝ) (P₂ : A₂ → A₁ → ℝ)
    (a₁ : A₁) (a₂ : A₂) :
    IsNashPair P₁ P₂ a₁ a₂ ↔ IsBestResp P₁ a₂ a₁ ∧ IsBestResp P₂ a₁ a₂ :=
  Iff.rfl

/-- A `0`-equilibrium is a Nash equilibrium. -/
theorem isEpsNashPair_zero {A₁ A₂ : Type*} (P₁ : A₁ → A₂ → ℝ) (P₂ : A₂ → A₁ → ℝ)
    (a₁ : A₁) (a₂ : A₂) : IsEpsNashPair P₁ P₂ 0 a₁ a₂ ↔ IsNashPair P₁ P₂ a₁ a₂ := by
  simp [IsEpsNashPair, IsNashPair]

/-- A Nash equilibrium is an `ε`-equilibrium for every `ε ≥ 0`. -/
theorem IsNashPair.isEpsNashPair {A₁ A₂ : Type*} {P₁ : A₁ → A₂ → ℝ} {P₂ : A₂ → A₁ → ℝ}
    {a₁ : A₁} {a₂ : A₂} (h : IsNashPair P₁ P₂ a₁ a₂) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsNashPair P₁ P₂ ε a₁ a₂ :=
  ⟨fun b => by linarith [h.1 b], fun b => by linarith [h.2 b]⟩

/-- **Equation (1)** (Tirole, Introduction to Part II, p. 206), bridge to MWG. When both firms
have the action set `S`, Tirole's Nash equilibrium (1) is Chapter 8's `IsNashEquilibrium` of
the two-player game `bcGame S Π¹ Π²` of MWG Ch 12. -/
theorem introII_eq_1 {S : Type*} (u₀ u₁ : S → S → ℝ) (a b : S) :
    IsNashPair u₀ u₁ a b ↔ IsNashEquilibrium (bcGame S u₀ u₁) ![a, b] :=
  (bcGame_nash_iff u₀ u₁ a b).symm

/-! ### Mixed strategies (p. 206) -/

open MeasureTheory in
/-- **Claim** (Tirole, Introduction to Part II, p. 206): the indifference principle. Let `U(a)`
be firm `i`'s (expected) profit from action `a` against the rival's (possibly mixed) strategy,
and let firm `i` mix according to the probability measure `σ`, so that its profit is
`∫ U dσ`. If `σ` is a best response (no feasible action earns more than `∫ U dσ`), then
`σ`-almost every action in the support earns exactly `∫ U dσ`, and this profit is optimal against
every mixed strategy `σ'`. -/
theorem claim_introII_a {A : Type*} [MeasurableSpace A] (σ : Measure A) [IsProbabilityMeasure σ]
    {U : A → ℝ} (hU : Integrable U σ) (hbr : ∀ a', U a' ≤ ∫ a, U a ∂σ) :
    (∀ᵐ a ∂σ, U a = ∫ a, U a ∂σ) ∧
      ∀ σ' : Measure A, IsProbabilityMeasure σ' → Integrable U σ' →
        ∫ a, U a ∂σ' ≤ ∫ a, U a ∂σ := by
  set V := ∫ a, U a ∂σ with hV
  constructor
  · have hnn : 0 ≤ fun a => V - U a := fun a => sub_nonneg.2 (hbr a)
    have hint : Integrable (fun a => V - U a) σ := (integrable_const V).sub hU
    have hzero : ∫ a, (V - U a) ∂σ = 0 := by
      rw [integral_sub (integrable_const V) hU, integral_const]
      simp [hV]
    have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 hzero
    filter_upwards [hae] with a ha
    have : V - U a = 0 := ha
    linarith
  · intro σ' _ hU'
    calc ∫ a, U a ∂σ' ≤ ∫ _a, V ∂σ' := integral_mono hU' (integrable_const V) hbr
      _ = V := by simp

/-- **Claim** (Tirole, Introduction to Part II, p. 206), finite games, from MWG's
`isBestResponse_iff_support`. In a mixed-strategy Nash equilibrium `σ` of a finite game, any two
pure actions that player `i` plays with positive probability earn the same expected payoff
against `σ₋ᵢ`, and that payoff is optimal among all of player `i`'s pure actions. -/
theorem claim_introII_a_finite {I : Type*} {S : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (N : NormalForm I S)
    {σ : (i : I) → S i → ℝ} (h : IsMixedNash N σ) (i : I) {a a' : S i} (ha : 0 < σ i a)
    (ha' : 0 < σ i a') :
    N.mixedPayoff (Function.update σ i (pureMixed a)) i =
        N.mixedPayoff (Function.update σ i (pureMixed a')) i ∧
      ∀ b, N.mixedPayoff (Function.update σ i (pureMixed b)) i ≤
        N.mixedPayoff (Function.update σ i (pureMixed a)) i := by
  have hbr := ((isMixedNash_iff_bestResponse N σ).1 h).2 i
  have hs := (isBestResponse_iff_support N i (h.1 i) σ).1 hbr
  exact ⟨le_antisymm (hs a' ha' a) (hs a ha a'), hs a ha⟩

/-! ### Two-stage games (p. 206) -/

/-- A subgame-perfect equilibrium of a two-stage game (Tirole, p. 206). In stage 1 the firms
choose `x₁ ∈ X₁`, `x₂ ∈ X₂` simultaneously; these are observed; in stage 2 they choose
`a₁ ∈ A₁`, `a₂ ∈ A₂` simultaneously. Firm `i`'s payoff is `Uᵢ(x, aᵢ, aⱼ)`. A strategy of firm
`i` is a first-stage action `xᵢ` and a second-stage policy `sᵢ : X₁ × X₂ → Aᵢ`. The profile is
subgame perfect iff it is a Nash equilibrium in every second-stage subgame and no firm gains
by any deviation of its whole strategy. -/
def IsTwoStageSPE {X₁ X₂ A₁ A₂ : Type*} (U₁ : X₁ × X₂ → A₁ → A₂ → ℝ)
    (U₂ : X₁ × X₂ → A₂ → A₁ → ℝ) (x₁ : X₁) (x₂ : X₂) (s₁ : X₁ × X₂ → A₁)
    (s₂ : X₁ × X₂ → A₂) : Prop :=
  (∀ h, IsNashPair (U₁ h) (U₂ h) (s₁ h) (s₂ h)) ∧
    (∀ (y : X₁) (t : X₁ × X₂ → A₁),
      U₁ (y, x₂) (t (y, x₂)) (s₂ (y, x₂)) ≤ U₁ (x₁, x₂) (s₁ (x₁, x₂)) (s₂ (x₁, x₂))) ∧
    ∀ (y : X₂) (t : X₁ × X₂ → A₂),
      U₂ (x₁, y) (t (x₁, y)) (s₁ (x₁, y)) ≤ U₂ (x₁, x₂) (s₂ (x₁, x₂)) (s₁ (x₁, x₂))

/-- **Claim** (Tirole, Introduction to Part II, p. 206): backward induction. A profile of a
two-stage game is subgame perfect iff (i) it induces a Nash equilibrium of every second-stage
subgame, and (ii) the first-stage actions form a Nash equilibrium of the reduced first-stage
game whose payoffs are the second-stage equilibrium payoffs `Vᵢ(x) = Uᵢ(x, sᵢ(x), sⱼ(x))`. -/
theorem claim_introII_b {X₁ X₂ A₁ A₂ : Type*} (U₁ : X₁ × X₂ → A₁ → A₂ → ℝ)
    (U₂ : X₁ × X₂ → A₂ → A₁ → ℝ) (x₁ : X₁) (x₂ : X₂) (s₁ : X₁ × X₂ → A₁)
    (s₂ : X₁ × X₂ → A₂) :
    IsTwoStageSPE U₁ U₂ x₁ x₂ s₁ s₂ ↔
      (∀ h, IsNashPair (U₁ h) (U₂ h) (s₁ h) (s₂ h)) ∧
        IsNashPair (fun y z => U₁ (y, z) (s₁ (y, z)) (s₂ (y, z)))
          (fun z y => U₂ (y, z) (s₂ (y, z)) (s₁ (y, z))) x₁ x₂ := by
  constructor
  · rintro ⟨hsub, h1, h2⟩
    exact ⟨hsub, fun y => h1 y s₁, fun y => h2 y s₂⟩
  · rintro ⟨hsub, h1, h2⟩
    refine ⟨hsub, fun y t => ?_, fun y t => ?_⟩
    · exact ((hsub (y, x₂)).1 (t (y, x₂))).trans (h1 y)
    · exact ((hsub (x₁, y)).2 (t (x₁, y))).trans (h2 y)

/-! ### First- and second-order conditions (p. 207) -/

/-- **Equation (2)** (Tirole, Introduction to Part II, p. 207): the first-order conditions. At a
Nash equilibrium in real actions, each firm's marginal profit in its own action vanishes:
`Πⁱᵢ(aᵢ*, aⱼ*) = 0`. -/
theorem introII_eq_2 {P₁ P₂ : ℝ → ℝ → ℝ} {a₁ a₂ d₁ d₂ : ℝ} (h : IsNashPair P₁ P₂ a₁ a₂)
    (h₁ : HasDerivAt (fun x => P₁ x a₂) d₁ a₁) (h₂ : HasDerivAt (fun x => P₂ x a₁) d₂ a₂) :
    d₁ = 0 ∧ d₂ = 0 :=
  ⟨IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall h.1) h₁,
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall h.2) h₂⟩

open Filter Topology in
/-- The second-order necessary condition for a local maximum: if `f` has derivative `f'`
everywhere, `f'` has derivative `f''` at `a`, and `a` is a local maximum of `f`, then
`f'' ≤ 0`. -/
theorem si_second_order {f f' : ℝ → ℝ} {f'' a : ℝ} (hmax : IsLocalMax f a)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : HasDerivAt f' f'' a) : f'' ≤ 0 := by
  by_contra hpos
  have hpos : 0 < f'' := lt_of_not_ge hpos
  have hf0 : f' a = 0 := hmax.hasDerivAt_eq_zero (hf a)
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hf').eventually (lt_mem_nhds hpos)
  have hgt : ∀ᶠ y in 𝓝[>] a, 0 < f' y := by
    have hsub : Set.Ioi a ⊆ {a}ᶜ := fun y hy => ne_of_gt hy
    filter_upwards [nhdsWithin_mono a hsub hsl, self_mem_nhdsWithin] with y hy hya
    rw [slope_def_field, hf0, sub_zero] at hy
    have hya' : 0 < y - a := sub_pos.2 hya
    exact (div_pos_iff_of_pos_right hya').1 hy
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgt
  have hloc : ∀ᶠ y in 𝓝[>] a, f y ≤ f a := nhdsWithin_le_nhds hmax
  obtain ⟨y, hy, hyI⟩ := (hloc.and (Ioo_mem_nhdsGT hu)).exists
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope f f' hyI.1
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hcpos : 0 < f' c := hsub ⟨hc.1, hc.2.trans hyI.2⟩
  have hya : 0 < y - a := sub_pos.2 hyI.1
  rw [hcs] at hcpos
  have : 0 < f y - f a := (div_pos_iff_of_pos_right hya).1 hcpos
  linarith

/-- **Equation (3)** (Tirole, Introduction to Part II, p. 207): the second-order conditions. If
each firm's marginal profit `Πⁱᵢ(·, aⱼ*)` is differentiable at `aᵢ*` with derivative `Πⁱᵢᵢ`, a
Nash equilibrium satisfies `Πⁱᵢᵢ(aᵢ*, aⱼ*) ≤ 0`. -/
theorem introII_eq_3 {P₁ P₂ : ℝ → ℝ → ℝ} {D₁ D₂ : ℝ → ℝ} {a₁ a₂ d₁₁ d₂₂ : ℝ}
    (h : IsNashPair P₁ P₂ a₁ a₂) (h₁ : ∀ x, HasDerivAt (fun y => P₁ y a₂) (D₁ x) x)
    (h₁₁ : HasDerivAt D₁ d₁₁ a₁) (h₂ : ∀ x, HasDerivAt (fun y => P₂ y a₁) (D₂ x) x)
    (h₂₂ : HasDerivAt D₂ d₂₂ a₂) : d₁₁ ≤ 0 ∧ d₂₂ ≤ 0 :=
  ⟨si_second_order (Filter.Eventually.of_forall h.1) h₁ h₁₁,
    si_second_order (Filter.Eventually.of_forall h.2) h₂ h₂₂⟩

/-- Under `f'' < 0` everywhere, a critical point is a global maximum. -/
theorem si_foc_sufficient {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hneg : ∀ x, f'' x < 0) {a : ℝ} (h0 : f' a = 0) :
    ∀ x, f x ≤ f a := by
  have hanti : StrictAnti f' := strictAnti_of_deriv_neg fun x => by rw [(hf' x).deriv]; exact hneg x
  intro x
  rcases lt_trichotomy x a with hxa | rfl | hxa
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope f f' hxa
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
    have hpos : 0 < f' c := h0 ▸ hanti hc.2
    rw [hcs] at hpos
    have := (div_pos_iff_of_pos_right (sub_pos.2 hxa)).1 hpos
    linarith
  · exact le_rfl
  · obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope f f' hxa
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
    have hneg' : f' c < 0 := h0 ▸ hanti hc.1
    rw [hcs] at hneg'
    have := (div_lt_iff₀ (sub_pos.2 hxa)).1 hneg'
    rw [zero_mul] at this
    linarith

/-- Under `f'' < 0` everywhere, `f'` has at most one zero. -/
theorem si_crit_unique {f' f'' : ℝ → ℝ} (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hneg : ∀ x, f'' x < 0) {a b : ℝ} (ha : f' a = 0) (hb : f' b = 0) : a = b := by
  have hanti : StrictAnti f' := strictAnti_of_deriv_neg fun x => by rw [(hf' x).deriv]; exact hneg x
  exact hanti.injective (ha.trans hb.symm)

/-- **Claim** (Tirole, Introduction to Part II, p. 207). If each firm's profit is strictly
concave in its own action everywhere (`Πⁱᵢᵢ < 0`), the second-order condition holds, and the
first-order conditions (2) are sufficient: a Nash equilibrium is exactly a solution of the two
equations `Π¹₁(a₁, a₂) = 0`, `Π²₂(a₂, a₁) = 0` in the two unknowns. -/
theorem claim_introII_c {P₁ P₂ D₁ D₂ D₁₁ D₂₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ x b, HasDerivAt (fun y => P₁ y b) (D₁ x b) x)
    (h₁₁ : ∀ x b, HasDerivAt (fun y => D₁ y b) (D₁₁ x b) x)
    (h₂ : ∀ x b, HasDerivAt (fun y => P₂ y b) (D₂ x b) x)
    (h₂₂ : ∀ x b, HasDerivAt (fun y => D₂ y b) (D₂₂ x b) x)
    (hc₁ : ∀ x b, D₁₁ x b < 0) (hc₂ : ∀ x b, D₂₂ x b < 0) (a₁ a₂ : ℝ) :
    (D₁₁ a₁ a₂ ≤ 0 ∧ D₂₂ a₂ a₁ ≤ 0) ∧
      (IsNashPair P₁ P₂ a₁ a₂ ↔ D₁ a₁ a₂ = 0 ∧ D₂ a₂ a₁ = 0) := by
  refine ⟨⟨(hc₁ _ _).le, (hc₂ _ _).le⟩, ⟨fun h => introII_eq_2 h (h₁ a₁ a₂) (h₂ a₂ a₁), ?_⟩⟩
  rintro ⟨e₁, e₂⟩
  exact ⟨si_foc_sufficient (fun x => h₁ x a₂) (fun x => h₁₁ x a₂) (fun x => hc₁ x a₂) e₁,
    si_foc_sufficient (fun x => h₂ x a₁) (fun x => h₂₂ x a₁) (fun x => hc₂ x a₁) e₂⟩

/-! ### Reaction functions (pp. 207-208) -/

/-- **Equation (4)** (Tirole, Introduction to Part II, p. 207). With `Πⁱᵢᵢ < 0` everywhere, a
function `Rᵢ` with `Πⁱᵢ(Rᵢ(aⱼ), aⱼ) = 0` for all `aⱼ` is firm `i`'s reaction function: `Rᵢ(aⱼ)` is
a best response to `aⱼ`, and it is the unique one. -/
theorem introII_eq_4 {P D D₁₁ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (h₁ : ∀ x b, HasDerivAt (fun y => P y b) (D x b) x)
    (h₁₁ : ∀ x b, HasDerivAt (fun y => D y b) (D₁₁ x b) x) (hc : ∀ x b, D₁₁ x b < 0)
    (hR : ∀ b, D (R b) b = 0) (b : ℝ) :
    IsBestResp P b (R b) ∧ ∀ a, IsBestResp P b a → a = R b := by
  refine ⟨si_foc_sufficient (fun x => h₁ x b) (fun x => h₁₁ x b) (fun x => hc x b) (hR b),
    fun a ha => ?_⟩
  have h0 : D a b = 0 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall ha) (h₁ a b)
  exact si_crit_unique (fun x => h₁₁ x b) (fun x => hc x b) h0 (hR b)

/-- **Footnote 2** (Tirole, Introduction to Part II, p. 207). The existence of an interior best
response is an assumption, not a consequence of strict concavity: the profit `−e^{−a}` is
strictly concave in `a` (`Π₁₁ = −e^{−a} < 0`) but no action is a best response, since going to
`+∞` is "optimal". -/
theorem footnote_introII_2 :
    (∀ x : ℝ, HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x ∧
      HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x ∧ -Real.exp (-x) < 0) ∧
    ∀ b a : ℝ, ¬ IsBestResp (fun y (_ : ℝ) => -Real.exp (-y)) b a := by
  refine ⟨fun x => ⟨?_, ?_, neg_lt_zero.2 (Real.exp_pos _)⟩, fun b a h => ?_⟩
  · simpa using ((hasDerivAt_neg x).exp).const_mul (-1)
  · have := (hasDerivAt_neg x).exp
    simpa using this
  · have := h (a + 1)
    have hlt : Real.exp (-(a + 1)) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
    simp only at this
    linarith

/-- **Claim** (Tirole, Introduction to Part II, p. 207). With `Πⁱᵢᵢ < 0` everywhere and reaction
functions `R₁`, `R₂` given by (4), `(a₁*, a₂*)` is a Nash equilibrium iff `a₁* = R₁(a₂*)` and
`a₂* = R₂(a₁*)`: each firm reacts optimally to the other's anticipated action. -/
theorem claim_introII_d {P₁ P₂ D₁ D₂ D₁₁ D₂₂ : ℝ → ℝ → ℝ} {R₁ R₂ : ℝ → ℝ}
    (h₁ : ∀ x b, HasDerivAt (fun y => P₁ y b) (D₁ x b) x)
    (h₁₁ : ∀ x b, HasDerivAt (fun y => D₁ y b) (D₁₁ x b) x)
    (h₂ : ∀ x b, HasDerivAt (fun y => P₂ y b) (D₂ x b) x)
    (h₂₂ : ∀ x b, HasDerivAt (fun y => D₂ y b) (D₂₂ x b) x)
    (hc₁ : ∀ x b, D₁₁ x b < 0) (hc₂ : ∀ x b, D₂₂ x b < 0)
    (hR₁ : ∀ b, D₁ (R₁ b) b = 0) (hR₂ : ∀ b, D₂ (R₂ b) b = 0) (a₁ a₂ : ℝ) :
    IsNashPair P₁ P₂ a₁ a₂ ↔ a₁ = R₁ a₂ ∧ a₂ = R₂ a₁ := by
  have e₁ := introII_eq_4 h₁ h₁₁ hc₁ hR₁ a₂
  have e₂ := introII_eq_4 h₂ h₂₂ hc₂ hR₂ a₁
  constructor
  · rintro ⟨n₁, n₂⟩
    exact ⟨e₁.2 a₁ n₁, e₂.2 a₂ n₂⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1]; exact e₁.1, by rw [h2]; exact e₂.1⟩

/-- **Equation (5)** (Tirole, Introduction to Part II, p. 207). Differentiating (4): if the
marginal profit `Πⁱᵢ` is jointly differentiable at `(Rᵢ(aⱼ), aⱼ)` with partial derivatives
`Πⁱᵢᵢ ≠ 0` and `Πⁱᵢⱼ`, and the reaction function is differentiable at `aⱼ`, then
`Rᵢ'(aⱼ) = Πⁱᵢⱼ(Rᵢ(aⱼ), aⱼ) / (−Πⁱᵢᵢ(Rᵢ(aⱼ), aⱼ))`. -/
theorem introII_eq_5 {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' b : ℝ}
    (hR4 : ∀ b, D (R b) b = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R b) b • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R b) b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R b, b))
    (hR : HasDerivAt R R' b) (hne : D₁₁ (R b) b ≠ 0) :
    R' = D₁₂ (R b) b / (-D₁₁ (R b) b) := by
  have hc : HasDerivAt ((fun z : ℝ × ℝ => D z.1 z.2) ∘ fun x => (R x, x)) _ b :=
    HasFDerivAt.comp_hasDerivAt (f := fun x => (R x, x)) b hD (hR.prodMk (hasDerivAt_id' b))
  have hfun : ((fun z : ℝ × ℝ => D z.1 z.2) ∘ fun x => (R x, x)) = fun _ => (0 : ℝ) :=
    funext fun x => hR4 x
  rw [hfun] at hc
  have h0 := hc.unique (hasDerivAt_const b (0 : ℝ))
  simp at h0
  field_simp
  linarith

/-- **Claim** (Tirole, Introduction to Part II, p. 208). Under the hypotheses of (5) and
`Πⁱᵢᵢ < 0`, `sign(Rᵢ') = sign(Πⁱᵢⱼ)`: the reaction curve slopes upward iff `Πⁱᵢⱼ > 0` and
downward iff `Πⁱᵢⱼ < 0`. -/
theorem claim_introII_e {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' b : ℝ}
    (hR4 : ∀ b, D (R b) b = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R b) b • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R b) b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R b, b))
    (hR : HasDerivAt R R' b) (hneg : D₁₁ (R b) b < 0) :
    SignType.sign R' = SignType.sign (D₁₂ (R b) b) ∧ (0 < R' ↔ 0 < D₁₂ (R b) b) ∧
      (R' < 0 ↔ D₁₂ (R b) b < 0) := by
  have h5 := introII_eq_5 hR4 hD hR hneg.ne
  have hp : 0 < -D₁₁ (R b) b := neg_pos.2 hneg
  refine ⟨?_, ?_, ?_⟩
  · rw [h5, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 hp), mul_one]
  · rw [h5]; exact div_pos_iff_of_pos_right hp
  · rw [h5, div_lt_iff₀ hp, zero_mul]

/-- **Strategic complements** (Tirole, Introduction to Part II, p. 208, after Bulow,
Geanakoplos and Klemperer): `Πⁱᵢⱼ > 0` everywhere. -/
def StrategicComplements (D₁₂ : ℝ → ℝ → ℝ) : Prop := ∀ a b, 0 < D₁₂ a b

/-- **Strategic substitutes** (Tirole, Introduction to Part II, p. 208): `Πⁱᵢⱼ < 0`
everywhere. -/
def StrategicSubstitutes (D₁₂ : ℝ → ℝ → ℝ) : Prop := ∀ a b, D₁₂ a b < 0

/-- **Footnote 4** (Tirole, Introduction to Part II, p. 208). If the actions are strategic
complements, a decrease in `aⱼ` induces a decrease in `aᵢ = Rᵢ(aⱼ)` (the reaction function is
strictly increasing); for strategic substitutes it induces an increase (strictly decreasing
reaction function). Hypotheses: those of (5) at every `aⱼ`, and `Πⁱᵢᵢ < 0`. -/
theorem footnote_introII_4 {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R R' : ℝ → ℝ}
    (hR4 : ∀ b, D (R b) b = 0)
    (hD : ∀ b, HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R b) b • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R b) b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R b, b))
    (hR : ∀ b, HasDerivAt R (R' b) b) (hneg : ∀ a b, D₁₁ a b < 0) :
    (StrategicComplements D₁₂ → StrictMono R) ∧ (StrategicSubstitutes D₁₂ → StrictAnti R) := by
  have hs := fun b => claim_introII_e hR4 (hD b) (hR b) (hneg _ _)
  refine ⟨fun hc => strictMono_of_deriv_pos fun b => ?_,
    fun hs' => strictAnti_of_deriv_neg fun b => ?_⟩
  · rw [(hR b).deriv]; exact (hs b).2.1.2 (hc _ _)
  · rw [(hR b).deriv]; exact (hs b).2.2.2 (hs' _ _)

/-! ### A quadratic instance of the hypothesis bundles -/

/-- The quadratic profit `Π(a, b) = −a² + k a b`. -/
def siQuad (k a b : ℝ) : ℝ := -a ^ 2 + k * a * b

/-- Its marginal profit `Π₁(a, b) = −2a + k b`. -/
def siQuadD (k a b : ℝ) : ℝ := -2 * a + k * b

/-- The quadratic profit satisfies the hypotheses of `claim_introII_c`, `introII_eq_4`
(with `R(b) = k b / 2`) and `introII_eq_5` (with `Π₁₁ = −2`, `Π₁₂ = k`). -/
theorem si_quad_hyps (k : ℝ) :
    (∀ x b, HasDerivAt (fun y => siQuad k y b) (siQuadD k x b) x) ∧
      (∀ x b, HasDerivAt (fun y => siQuadD k y b) ((fun _ _ => (-2 : ℝ)) x b) x) ∧
      (∀ x b : ℝ, (fun _ _ => (-2 : ℝ)) x b < 0) ∧ (∀ b, siQuadD k (k * b / 2) b = 0) ∧
      ∀ b, HasFDerivAt (fun z : ℝ × ℝ => siQuadD k z.1 z.2)
        ((fun _ _ => (-2 : ℝ)) (k * b / 2) b • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (fun _ _ => k) (k * b / 2) b • ContinuousLinearMap.snd ℝ ℝ ℝ) (k * b / 2, b) := by
  refine ⟨fun x b => ?_, fun x b => ?_, fun _ _ => by norm_num, fun b => ?_, fun b => ?_⟩
  · have h := ((hasDerivAt_pow 2 x).neg).add ((hasDerivAt_id' x).const_mul k |>.mul_const b)
    unfold siQuad siQuadD
    convert h using 1
    simp
  · have h := ((hasDerivAt_id' x).const_mul (-2 : ℝ)).add_const (k * b)
    unfold siQuadD
    convert h using 1
    ring
  · unfold siQuadD; ring
  · set L : ℝ × ℝ →L[ℝ] ℝ :=
      (-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ with hL
    have hfun : (fun z : ℝ × ℝ => siQuadD k z.1 z.2) = L := by
      funext z
      simp [hL, siQuadD, smul_eq_mul]
    rw [hfun]
    exact L.hasFDerivAt

/-- **Equation (5), instance**: for `Π = −a² + k a b` the reaction function `R(b) = k b / 2` has
slope `k / 2 = Π₁₂ / (−Π₁₁)`, and with `k > 0` the actions are strategic complements and `R` is
strictly increasing. -/
theorem si_quad_slope (k b : ℝ) :
    k / 2 = (fun _ _ => k) (k * b / 2) b / (-(fun _ _ => (-2 : ℝ)) (k * b / 2) b) ∧
      (0 < k → StrategicComplements (fun _ _ => k) ∧ StrictMono fun b : ℝ => k * b / 2) := by
  obtain ⟨_, _, hc, hR4, hD⟩ := si_quad_hyps k
  have hR : ∀ b : ℝ, HasDerivAt (fun b => k * b / 2) (k / 2) b := fun b => by
    simpa using ((hasDerivAt_id' b).const_mul k).div_const 2
  refine ⟨introII_eq_5 (D₁₁ := fun _ _ => (-2 : ℝ)) (D₁₂ := fun _ _ => k) hR4 (hD b) (hR b)
    (by norm_num), fun hk => ⟨fun _ _ => hk, ?_⟩⟩
  exact (footnote_introII_4 (R' := fun _ => k / 2) hR4 hD hR hc).1 fun _ _ => hk

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Bertrand paradox

Tirole, *The Theory of Industrial Organization*, §5.1-§5.2, pp. 209-212, Exercise 5.1 (p. 211)
and its Answer (p. 234).

Two firms sell perfect substitutes; demand is `D`; firm `i` has unit cost `cᵢ`; consumers buy
from the cheaper firm and split equally at a tie. Firm `i`'s profit (5.1) is MWG's `mbProfit`
(MWG Ch 12), reused here: `eq_5_1` shows it is Tirole's `(pᵢ − c)Dᵢ(pᵢ, pⱼ)`. A Bertrand
equilibrium (`IsBertrandEqm`) is a Nash equilibrium (`IsNashPair`) in prices; with a common cost it
is MWG's `IsNashEquilibrium` of `bertrandGame` (`isBertrandEqm_iff_mwg`). Demand hypotheses
(`IsTiroleDemand`): `D` continuous, nonnegative and nonincreasing; MWG's `IsBertrandDemand`
implies them (`isTiroleDemand_of_mwg`).

* `claim_5_1_a`, `claim_5_1_b`: aggregate profit is the profit at the lower price, so
  `Π¹ + Π² ≤ Πᵐ`; each firm guarantees `0`, so `0 ≤ Π¹ + Π² ≤ Πᵐ` in equilibrium.
* `claim_5_1_c` (`bertrand_paradox`): if moreover `D(c) > 0`, the unique Bertrand equilibrium is
  `p₁ = p₂ = c`, with zero profits. `claim_5_1_c_needs_demand`: without `D(c) > 0` it fails.
* `footnote_5_1`: with an entry cost `F > 0`, if one firm enters the other stays out.
* Asymmetric costs `c₁ < c₂` (conclusions iii and iv, Exercise 5.1):
  `exercise_5_1_iii_no_eqm`: if `c₂ < pᵐ(c₁)` there is no Nash equilibrium under (5.1);
  `exercise_5_1_iii_tie`: if ties go to the low-cost firm, `(c₂, c₂)` is the unique equilibrium in
  which firm 2 does not price below cost, with profits `(c₂ − c₁)D(c₂)` and `0`;
  `exercise_5_1_iii_eps`: under (5.1), `(c₂ − δ, c₂)` is an `ε`-equilibrium for small `δ`, with
  profits within `ε` of `(c₂ − c₁)D(c₂)` and `0`; `exercise_5_1_iv_drastic`: if
  `pᵐ(c₁) ≤ c₂` firm 1 charges `pᵐ(c₁)`. The Answer's steps are `exercise_5_1_answer_a` ... `_e`;
  `footnote_5_37` (prices below `c₂` are weakly dominated) and `footnote_5_38` (firms free to
  supply less than demand).
* `claim_5_2_a`: Edgeworth: if firm 1's capacity is below `D(c)`, `(c, c)` is not an
  equilibrium.

Departures (see the corrections file): conclusions (iii)-(iv) hold only in the precise forms
above (no exact equilibrium under (5.1) when `c₂ < pᵐ(c₁)`); "`c₂ ≤ pᵐ(c₁)`" is read as
"`c₂` maximises `(p − c₁)D(p)` over `p ≤ c₂`" (strictly increasing on `[c₁, pᵐ]` for the strict
form); footnote 38 is read with the supply rule "serve demand only at a price above cost" and no
spill-over of unserved consumers.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames MWG.MarketPower

/-! ### The model (pp. 209-210) -/

/-- Tirole's demand assumptions for §5.1: `D` is continuous, nonnegative and nonincreasing. -/
structure IsTiroleDemand (D : ℝ → ℝ) : Prop where
  cont : Continuous D
  nonneg : ∀ p, 0 ≤ D p
  anti : Antitone D

/-- MWG's Bertrand demand assumptions imply Tirole's. -/
theorem isTiroleDemand_of_mwg {x : ℝ → ℝ} {pbar : ℝ} (hx : IsBertrandDemand x pbar) :
    IsTiroleDemand x :=
  ⟨hx.cont, hx.nonneg, fun _ _ h => mb_x_anti hx h⟩

/-- Linear demand `max{0, a − p}` satisfies Tirole's demand assumptions. -/
theorem isTiroleDemand_bcLinDemand (a : ℝ) : IsTiroleDemand (bcLinDemand a) :=
  isTiroleDemand_of_mwg (bcLinDemand_isBertrand a)

/-- The demand facing firm `i` (Tirole, p. 210): `D(pᵢ)` if `pᵢ < pⱼ`, `D(pᵢ)/2` if `pᵢ = pⱼ`,
`0` if `pᵢ > pⱼ`. -/
noncomputable def tieDemand (D : ℝ → ℝ) (p q : ℝ) : ℝ :=
  if p < q then D p else if p = q then D p / 2 else 0

theorem tieDemand_nonneg {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (p q : ℝ) : 0 ≤ tieDemand D p q := by
  unfold tieDemand
  split_ifs
  · exact hnn p
  · exact div_nonneg (hnn p) (by norm_num)
  · exact le_rfl

/-- **Equation (5.1)** (Tirole, §5.1, p. 210). Firm `i`'s profit `Πⁱ(pᵢ, pⱼ) = (pᵢ − c)Dᵢ(pᵢ, pⱼ)`
is MWG's `mbProfit`, which is MWG's two-firm `bertrandProfit`. -/
theorem eq_5_1 (D : ℝ → ℝ) (c p q : ℝ) :
    mbProfit D c p q = (p - c) * tieDemand D p q ∧
      bertrandProfit D c ![p, q] 0 = mbProfit D c p q :=
  ⟨rfl, mbProfit_fst D c p q⟩

/-- A Bertrand equilibrium (Tirole, p. 210): a Nash equilibrium in prices of the duopoly with
unit costs `c₁`, `c₂` and profits (5.1). -/
def IsBertrandEqm (D : ℝ → ℝ) (c₁ c₂ p₁ p₂ : ℝ) : Prop :=
  IsNashPair (mbProfit D c₁) (mbProfit D c₂) p₁ p₂

/-- Bridge to MWG: with a common cost, a Bertrand equilibrium is a Nash equilibrium of MWG's
`bertrandGame` with two firms. -/
theorem isBertrandEqm_iff_mwg (D : ℝ → ℝ) (c p₁ p₂ : ℝ) :
    IsBertrandEqm D c c p₁ p₂ ↔ IsNashEquilibrium (bertrandGame (Fin 2) D c) ![p₁, p₂] := by
  have u0 : ∀ t, Function.update ![p₁, p₂] 0 t = ![t, p₂] := fun t => by
    funext k; fin_cases k <;> simp
  have u1 : ∀ t, Function.update ![p₁, p₂] 1 t = ![p₁, t] := fun t => by
    funext k; fin_cases k <;> simp
  constructor
  · intro h i t
    fin_cases i
    · change bertrandProfit D c (Function.update ![p₁, p₂] 0 t) 0 ≤ bertrandProfit D c ![p₁, p₂] 0
      rw [u0, mbProfit_fst, mbProfit_fst]
      exact h.1 t
    · change bertrandProfit D c (Function.update ![p₁, p₂] 1 t) 1 ≤ bertrandProfit D c ![p₁, p₂] 1
      rw [u1, mbProfit_snd, mbProfit_snd]
      exact h.2 t
  · intro h
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have := h 0 t
      change bertrandProfit D c (Function.update ![p₁, p₂] 0 t) 0 ≤
        bertrandProfit D c ![p₁, p₂] 0 at this
      rwa [u0, mbProfit_fst, mbProfit_fst] at this
    · have := h 1 t
      change bertrandProfit D c (Function.update ![p₁, p₂] 1 t) 1 ≤
        bertrandProfit D c ![p₁, p₂] 1 at this
      rwa [u1, mbProfit_snd, mbProfit_snd] at this

/-- In any Bertrand equilibrium each firm's profit is nonnegative (it can price out of the
market). -/
theorem bp_eqm_nonneg {D : ℝ → ℝ} {c₁ c₂ p₁ p₂ : ℝ} (h : IsBertrandEqm D c₁ c₂ p₁ p₂) :
    0 ≤ mbProfit D c₁ p₁ p₂ ∧ 0 ≤ mbProfit D c₂ p₂ p₁ := by
  have h1 := h.1 (|p₂| + 1)
  have h2 := h.2 (|p₁| + 1)
  rw [mbProfit_high] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Aggregate profit (p. 210) -/

/-- **Claim** (Tirole, §5.1, p. 210). Aggregate profit is the profit `(p − c)D(p)` at the lower
price `p = min(p₁, p₂)`, so it cannot exceed the monopoly profit `Πᵐ = max_p (p − c)D(p)`. -/
theorem claim_5_1_a (D : ℝ → ℝ) (c p₁ p₂ : ℝ) :
    mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ = (min p₁ p₂ - c) * D (min p₁ p₂) ∧
      ∀ Pm, (∀ p, (p - c) * D p ≤ Pm) → mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ ≤ Pm := by
  have hsum : mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ = (min p₁ p₂ - c) * D (min p₁ p₂) := by
    rcases lt_trichotomy p₁ p₂ with h | rfl | h
    · rw [mbProfit_of_lt D h, mbProfit_of_gt D h, min_eq_left h.le]; ring
    · rw [mbProfit_self, min_self]; ring
    · rw [mbProfit_of_gt D h, mbProfit_of_lt D h, min_eq_right h.le]; ring
  exact ⟨hsum, fun Pm hPm => hsum ▸ hPm _⟩

/-- **Claim** (Tirole, §5.1, p. 210). Each firm can guarantee itself a nonnegative profit by
charging a price at least `c`; hence in every Bertrand equilibrium `0 ≤ Π¹ + Π² ≤ Πᵐ`. -/
theorem claim_5_1_b {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (c : ℝ) :
    (∀ p q, c ≤ p → 0 ≤ mbProfit D c p q) ∧
      ∀ Pm, (∀ p, (p - c) * D p ≤ Pm) → ∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ →
        0 ≤ mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ ∧
          mbProfit D c p₁ p₂ + mbProfit D c p₂ p₁ ≤ Pm := by
  refine ⟨fun p q hp => mbProfit_nonneg hnn hp q, fun Pm hPm p₁ p₂ h => ?_⟩
  have h0 := bp_eqm_nonneg h
  exact ⟨by linarith [h0.1, h0.2], (claim_5_1_a D c p₁ p₂).2 Pm hPm⟩

/-! ### The Bertrand paradox (p. 210) -/

open Filter Topology in
/-- If `D(c) > 0` and `D` is continuous, some price in `(c, m)` earns a positive margin. -/
theorem bp_positive_near {D : ℝ → ℝ} (hcont : Continuous D) {c m : ℝ} (hDc : 0 < D c)
    (hm : c < m) : ∃ p, c < p ∧ p < m ∧ 0 < (p - c) * D p := by
  have hev : ∀ᶠ p in 𝓝 c, 0 < D p := (hcont.tendsto c).eventually (lt_mem_nhds hDc)
  have hev' : ∀ᶠ p in 𝓝[>] c, 0 < D p := nhdsWithin_le_nhds hev
  obtain ⟨p, hp, hpI⟩ := (hev'.and (Ioo_mem_nhdsGT hm)).exists
  exact ⟨p, hpI.1, hpI.2, mul_pos (sub_pos.2 hpI.1) hp⟩

open Filter Topology in
/-- The undercutting deviation (Tirole, p. 210): if `m > c` and `D(c) > 0`, some price
`p ∈ (c, m)` earns `(p − c)D(p) > (m − c)D(m)/2`, the profit of sharing the market at `m`. -/
theorem bp_deviation {D : ℝ → ℝ} (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c m : ℝ}
    (hDc : 0 < D c) (hm : c < m) : ∃ p, c < p ∧ p < m ∧ (m - c) * D m / 2 < (p - c) * D p := by
  by_cases hg : 0 < (m - c) * D m
  · have hcg : Continuous fun p => (p - c) * D p :=
      (continuous_id.sub continuous_const).mul hcont
    have hev : ∀ᶠ p in 𝓝 m, (m - c) * D m / 2 < (p - c) * D p :=
      (hcg.tendsto m).eventually (lt_mem_nhds (by linarith))
    have hev' : ∀ᶠ p in 𝓝[<] m, (m - c) * D m / 2 < (p - c) * D p := nhdsWithin_le_nhds hev
    obtain ⟨p, hp, hpI⟩ := (hev'.and (Ioo_mem_nhdsLT hm)).exists
    exact ⟨p, hpI.1, hpI.2, hp⟩
  · have h0 : (m - c) * D m = 0 :=
      le_antisymm (not_lt.1 hg) (mul_nonneg (by linarith) (hnn m))
    obtain ⟨p, h1, h2, h3⟩ := bp_positive_near hcont hDc hm
    exact ⟨p, h1, h2, by rw [h0]; linarith⟩

/-- With a common cost, a pair with `c ≤ p₁ < p₂` is not a Bertrand equilibrium. -/
theorem bp_lt_not_eqm {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c p₁ p₂ : ℝ} (hDc : 0 < D c)
    (h1 : c ≤ p₁) (h12 : p₁ < p₂) : ¬ IsBertrandEqm D c c p₁ p₂ := by
  intro h
  rcases h1.lt_or_eq with h1 | h1
  · -- firm 2 sells nothing; it undercuts firm 1
    obtain ⟨p, hp1, hp2, hp3⟩ := bp_positive_near hT.cont hDc h1
    have := h.2 p
    rw [mbProfit_of_lt D hp2, mbProfit_of_gt D h12] at this
    linarith
  · -- firm 1 prices at cost; it raises its price
    subst h1
    obtain ⟨p, hp1, hp2, hp3⟩ := bp_positive_near hT.cont hDc h12
    have := h.1 p
    rw [mbProfit_of_lt D hp2, mbProfit_of_lt D h12] at this
    simp only [sub_self, zero_mul] at this
    linarith

/-- The lower-priced firm does not price below cost in a Bertrand equilibrium. -/
theorem bp_low_ge_cost {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c p₁ p₂ : ℝ} (hDc : 0 < D c)
    (h : IsBertrandEqm D c c p₁ p₂) (h12 : p₁ ≤ p₂) : c ≤ p₁ := by
  by_contra hlt
  have hlt : p₁ < c := lt_of_not_ge hlt
  have hD : 0 < D p₁ := lt_of_lt_of_le hDc (hT.anti hlt.le)
  have h0 := (bp_eqm_nonneg h).1
  rcases h12.lt_or_eq with h12 | rfl
  · rw [mbProfit_of_lt D h12] at h0
    nlinarith
  · rw [mbProfit_self] at h0
    nlinarith

/-- **Claim, the Bertrand paradox** (Tirole, §5.1, p. 210). If demand is continuous,
nonnegative, nonincreasing and `D(c) > 0`, the unique Bertrand equilibrium is `p₁* = p₂* = c`:
(i) firms price at marginal cost and (ii) make no profit. -/
theorem claim_5_1_c {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c : ℝ} (hDc : 0 < D c) :
    IsBertrandEqm D c c c c ∧ (∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ → p₁ = c ∧ p₂ = c) ∧
      mbProfit D c c c = 0 := by
  have h00 : mbProfit D c c c = 0 := by rw [mbProfit_self]; ring
  have hdev : ∀ b, mbProfit D c b c ≤ mbProfit D c c c := fun b => by
    rw [h00]
    rcases le_or_gt b c with hb | hb
    · exact mbProfit_nonpos hT.nonneg hb c
    · rw [mbProfit_of_gt D hb]
  refine ⟨⟨hdev, hdev⟩, fun p₁ p₂ h => ?_, h00⟩
  rcases lt_trichotomy p₁ p₂ with h12 | rfl | h12
  · exact absurd h (bp_lt_not_eqm hT hDc (bp_low_ge_cost hT hDc h h12.le) h12)
  · have hc := bp_low_ge_cost hT hDc h le_rfl
    rcases hc.lt_or_eq with hc | hc
    · obtain ⟨p, hp1, hp2, hp3⟩ := bp_deviation hT.cont hT.nonneg hDc hc
      have := h.1 p
      rw [mbProfit_of_lt D hp2, mbProfit_self] at this
      linarith
    · exact ⟨hc.symm, hc.symm⟩
  · have h' : IsBertrandEqm D c c p₂ p₁ := ⟨h.2, h.1⟩
    exact absurd h' (bp_lt_not_eqm hT hDc (bp_low_ge_cost hT hDc h' h12.le) h12)

/-- **The Bertrand paradox**: alias of `claim_5_1_c`. -/
theorem bertrand_paradox {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c : ℝ} (hDc : 0 < D c) :
    IsBertrandEqm D c c c c ∧ (∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ → p₁ = c ∧ p₂ = c) ∧
      mbProfit D c c c = 0 :=
  claim_5_1_c hT hDc

/-- **Claim, the Bertrand paradox: the hypothesis `D(c) > 0` is needed** (Tirole, §5.1,
p. 210). With `D(p) = max{0, 1 − p}` and `c = 1` (so `D(c) = 0`), `(2, 2)` is also a Bertrand
equilibrium. -/
theorem claim_5_1_c_needs_demand : IsBertrandEqm (bcLinDemand 1) 1 1 2 2 := by
  have hle : ∀ b q, mbProfit (bcLinDemand 1) 1 b q ≤ 0 := fun b q => by
    have hg : (b - 1) * bcLinDemand 1 b ≤ 0 := by
      unfold bcLinDemand
      rcases le_total b 1 with hb | hb
      · rw [max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_left (by linarith)]; ring_nf; exact le_rfl
    rcases lt_trichotomy b q with h | rfl | h
    · rw [mbProfit_of_lt _ h]; exact hg
    · rw [mbProfit_self]; linarith
    · rw [mbProfit_of_gt _ h]
  have h22 : mbProfit (bcLinDemand 1) 1 2 2 = 0 := by
    rw [mbProfit_self]; simp [bcLinDemand]
  exact ⟨fun b => h22 ▸ hle b 2, fun b => h22 ▸ hle b 2⟩

/-! ### Footnote 1: entry (p. 211) -/

/-- The reduced entry game of footnote 1 (Tirole, p. 211): each firm decides whether to enter
(`true`) at cost `F`; an entrant alone earns the monopoly profit `Πᵐ`, two entrants earn the
Bertrand profit `0` (`claim_5_1_c`); a firm that stays out earns `0`. -/
noncomputable def entryPayoff (F Pm : ℝ) (e o : Bool) : ℝ :=
  if e then (if o then 0 else Pm) - F else 0

/-- **Footnote 1** (Tirole, §5.1, p. 211). With a fixed entry cost `F > 0`: (a) if both firms
enter, in every Bertrand equilibrium each earns `0 − F < 0`; (b) in the reduced entry game the
unique best response to entry is to stay out; (c) if `F < Πᵐ`, the pure Nash equilibria of the
entry game are exactly those where one firm enters: the market is a monopoly. -/
theorem footnote_5_1 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c F Pm : ℝ} (hDc : 0 < D c)
    (hF : 0 < F) :
    (∀ p₁ p₂, IsBertrandEqm D c c p₁ p₂ →
        mbProfit D c p₁ p₂ - F < 0 ∧ mbProfit D c p₂ p₁ - F < 0) ∧
      (IsBestResp (entryPayoff F Pm) true false ∧ ¬ IsBestResp (entryPayoff F Pm) true true) ∧
      (F < Pm → ∀ e₁ e₂, IsNashPair (entryPayoff F Pm) (entryPayoff F Pm) e₁ e₂ ↔
        (e₁ = true ∧ e₂ = false) ∨ (e₁ = false ∧ e₂ = true)) := by
  refine ⟨fun p₁ p₂ h => ?_, ⟨fun b => ?_, fun h => ?_⟩, fun hFP e₁ e₂ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := (claim_5_1_c hT hDc).2.1 p₁ p₂ h
    rw [(claim_5_1_c hT hDc).2.2]
    exact ⟨by linarith, by linarith⟩
  · cases b <;> simp [entryPayoff, hF.le]
  · have := h false
    simp [entryPayoff] at this
    linarith
  · cases e₁ <;> cases e₂ <;>
      simp [IsNashPair, entryPayoff, Bool.forall_bool, hF, hF.le, hFP, hFP.le]

/-! ### Asymmetric costs (p. 211) and Exercise 5.1 -/

/-- From the strict form of `c₂ < pᵐ(c₁)` (firm 1's monopoly profit `(p − c₁)D(p)` strictly
increasing on `[c₁, pᵐ]` with `pᵐ > c₂`) follows the weak form: `c₂` strictly beats every lower
price, and `(c₂ − c₁)D(c₂) > 0`. -/
theorem bp_weak_of_strict {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hpm : c₂ < pm) (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) :
    (∀ p, p < c₂ → (p - c₁) * D p < (c₂ - c₁) * D c₂) ∧ 0 < (c₂ - c₁) * D c₂ := by
  have hc2 : (c₁ - c₁) * D c₁ < (c₂ - c₁) * D c₂ :=
    hmono ⟨le_rfl, by linarith⟩ ⟨h12.le, hpm.le⟩ h12
  rw [sub_self, zero_mul] at hc2
  refine ⟨fun p hp => ?_, hc2⟩
  rcases le_or_gt c₁ p with h1 | h1
  · exact hmono ⟨h1, by linarith⟩ ⟨h12.le, hpm.le⟩ hp
  · have : (p - c₁) * D p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnn p)
    linarith

/-- **Answer to Exercise 5.1, first step** (Tirole, p. 234). With `D(c₂) > 0` there is no
Bertrand equilibrium in which both prices strictly exceed `c₂`. -/
theorem exercise_5_1_answer_a {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (p₁ p₂ : ℝ) (h1 : c₂ < p₁) (h2 : c₂ < p₂) :
    ¬ IsBertrandEqm D c₁ c₂ p₁ p₂ := by
  intro h
  rcases lt_trichotomy p₁ p₂ with h12' | rfl | h12'
  · obtain ⟨p, hp1, hp2, hp3⟩ := bp_positive_near hT.cont hD2 h1
    have := h.2 p
    rw [mbProfit_of_lt D hp2, mbProfit_of_gt D h12'] at this
    linarith
  · obtain ⟨p, hp1, hp2, hp3⟩ := bp_deviation hT.cont hT.nonneg hD2 h1
    have := h.2 p
    rw [mbProfit_of_lt D hp2, mbProfit_self] at this
    linarith
  · have := h.1 c₂
    rw [mbProfit_of_lt D h2, mbProfit_of_gt D h12'] at this
    have : 0 < (c₂ - c₁) * D c₂ := mul_pos (by linarith) hD2
    linarith

/-- **Footnote 37** (Tirole, p. 234). Under (5.1), every price `p₂ < c₂` is weakly dominated
for firm 2 (by the price `c₂`): it never earns more and earns strictly less when firm 2 sells.
So a firm 2 that does not play weakly dominated strategies does not charge less than `c₂`. -/
theorem footnote_5_37 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (hD2 : 0 < D c₂)
    {p₂ : ℝ} (hp : p₂ < c₂) :
    WeaklyDominated (bcGame ℝ (mbProfit D c₁) (mbProfit D c₂)) 1 p₂ := by
  rw [bcGame_weaklyDominated_one]
  have hc : ∀ r, mbProfit D c₂ c₂ r = 0 := fun r => by unfold mbProfit; ring
  refine ⟨c₂, fun r => (hc r).symm ▸ mbProfit_nonpos hT.nonneg hp.le r, p₂ + 1, ?_⟩
  rw [hc, mbProfit_of_lt D (by linarith)]
  exact mul_neg_of_neg_of_pos (by linarith) (lt_of_lt_of_le hD2 (hT.anti hp.le))

/-- **Footnote 37, the price `c₂` itself** (Tirole, p. 234). Under (5.1) the price `c₂` is
also weakly dominated for firm 2 (by a price slightly above `c₂`), so the refinement excludes
exactly the prices `p₂ ≤ c₂`, not only those below `c₂`. -/
theorem footnote_5_37_c2 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (hD2 : 0 < D c₂) :
    WeaklyDominated (bcGame ℝ (mbProfit D c₁) (mbProfit D c₂)) 1 c₂ := by
  rw [bcGame_weaklyDominated_one]
  obtain ⟨p, hp1, -, hp3⟩ := bp_positive_near hT.cont hD2 (lt_add_one c₂)
  have hc : ∀ r, mbProfit D c₂ c₂ r = 0 := fun r => by unfold mbProfit; ring
  refine ⟨p, fun r => (hc r).symm ▸ mbProfit_nonneg hT.nonneg hp1.le r, p + 1, ?_⟩
  rw [hc, mbProfit_of_lt D (by linarith)]
  exact hp3

open Filter Topology in
/-- **Answer to Exercise 5.1, third step** (Tirole, p. 234). Firm 1 can guarantee itself a
profit arbitrarily close to `(c₂ − c₁)D(c₂)` by charging `c₂ − ε`: for every `ε > 0` some price
`p₁ < c₂` earns at least `(c₂ − c₁)D(c₂) − ε` against every `p₂ ≥ c₂`. Conversely, if
`(p − c₁)D(p) ≤ (c₂ − c₁)D(c₂)` for `p ≤ c₂`, firm 1 earns at most `(c₂ − c₁)D(c₂)` whenever the
market price `min(p₁, p₂)` does not exceed `c₂`. -/
theorem exercise_5_1_answer_b {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂) :
    (∀ ε, 0 < ε → ∀ η, 0 < η → ∃ p₁, c₂ - η < p₁ ∧ p₁ < c₂ ∧
      (c₂ - c₁) * D c₂ - ε < (p₁ - c₁) * D p₁ ∧
      ∀ p₂, c₂ ≤ p₂ → mbProfit D c₁ p₁ p₂ = (p₁ - c₁) * D p₁) ∧
    ((∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂) →
      ∀ p₁ p₂, min p₁ p₂ ≤ c₂ → mbProfit D c₁ p₁ p₂ ≤ (c₂ - c₁) * D c₂) := by
  constructor
  · intro ε hε η hη
    have hcg : Continuous fun p => (p - c₁) * D p :=
      (continuous_id.sub continuous_const).mul hT.cont
    have hev : ∀ᶠ p in 𝓝 c₂, (c₂ - c₁) * D c₂ - ε < (p - c₁) * D p :=
      (hcg.tendsto c₂).eventually (lt_mem_nhds (by linarith))
    have hev' : ∀ᶠ p in 𝓝[<] c₂, (c₂ - c₁) * D c₂ - ε < (p - c₁) * D p := nhdsWithin_le_nhds hev
    obtain ⟨p, hp, hpI⟩ := (hev'.and (Ioo_mem_nhdsLT (show c₂ - η < c₂ by linarith))).exists
    exact ⟨p, hpI.1, hpI.2, hp, fun p₂ hp₂ => mbProfit_of_lt D (by linarith [hpI.2])⟩
  · intro hweak p₁ p₂ hmin
    have hg : 0 ≤ (c₂ - c₁) * D c₂ := mul_nonneg (by linarith) (hT.nonneg _)
    rcases lt_trichotomy p₁ p₂ with h | rfl | h
    · rw [mbProfit_of_lt D h]
      exact hweak p₁ (by rwa [min_eq_left h.le] at hmin)
    · rw [mbProfit_self]
      have := hweak p₁ (by rwa [min_self] at hmin)
      rcases le_or_gt 0 ((p₁ - c₁) * D p₁) with h0 | h0 <;> linarith
    · rw [mbProfit_of_gt D h]; exact hg

/-- **Answer to Exercise 5.1, the "openness problem"** (Tirole, p. 234). If firm 1's profit
`(p − c₁)D(p)` is strictly below `(c₂ − c₁)D(c₂) > 0` at every `p < c₂`, then against `p₂ = c₂`
firm 1 earns strictly less than `(c₂ − c₁)D(c₂)` at every price, gets arbitrarily close to it,
and so has no best response: there is no equilibrium stricto sensu with `p₂ = c₂`. -/
theorem exercise_5_1_answer_c {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hstrict : ∀ p, p < c₂ → (p - c₁) * D p < (c₂ - c₁) * D c₂) :
    (∀ p₁, mbProfit D c₁ p₁ c₂ < (c₂ - c₁) * D c₂) ∧
      (∀ ε, 0 < ε → ∃ p₁, (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ p₁ c₂) ∧
      ∀ p₁, ¬ IsBestResp (mbProfit D c₁) c₂ p₁ := by
  have hg : 0 < (c₂ - c₁) * D c₂ := mul_pos (by linarith) hD2
  have hlt : ∀ p₁, mbProfit D c₁ p₁ c₂ < (c₂ - c₁) * D c₂ := fun p₁ => by
    rcases lt_trichotomy p₁ c₂ with h | rfl | h
    · rw [mbProfit_of_lt D h]; exact hstrict p₁ h
    · rw [mbProfit_self]; linarith
    · rw [mbProfit_of_gt D h]; exact hg
  have happ : ∀ ε, 0 < ε → ∃ p₁, (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ p₁ c₂ := fun ε hε => by
    obtain ⟨p, -, hp2, hp3, hp4⟩ := (exercise_5_1_answer_b hT h12).1 ε hε 1 one_pos
    exact ⟨p, by rw [hp4 c₂ le_rfl]; exact hp3⟩
  refine ⟨hlt, happ, fun p₁ hbr => ?_⟩
  obtain ⟨p, hp⟩ := happ ((c₂ - c₁) * D c₂ - mbProfit D c₁ p₁ c₂) (sub_pos.2 (hlt p₁))
  have := hbr p
  linarith

/-- **Exercise 5.1, conclusion (iii): no exact equilibrium** (Tirole, p. 211). If `c₂ < pᵐ(c₁)`,
in the sense that firm 1's profit `(p − c₁)D(p)` is strictly increasing on `[c₁, pᵐ]` with
`pᵐ > c₂`, then under the tie-splitting rule (5.1) the duopoly has no Bertrand (Nash)
equilibrium at all: "both charge `c₂`" holds only up to the technical considerations below. -/
theorem exercise_5_1_iii_no_eqm {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ}
    (h12 : c₁ < c₂) (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) (p₁ p₂ : ℝ) :
    ¬ IsBertrandEqm D c₁ c₂ p₁ p₂ := by
  intro h
  have hpos : ∀ p, p ≤ c₂ → 0 < D p := fun p hp => lt_of_lt_of_le hD2 (hT.anti hp)
  have hD1 : 0 < D c₁ := hpos c₁ h12.le
  obtain ⟨n1, n2⟩ := bp_eqm_nonneg h
  rcases le_or_gt p₂ c₁ with hp2 | hp2
  · have hDp2 := hpos p₂ (by linarith)
    rcases lt_trichotomy p₂ p₁ with h21 | rfl | h21
    · rw [mbProfit_of_lt D h21] at n2
      nlinarith
    · rw [mbProfit_self] at n2
      nlinarith
    · rw [mbProfit_of_lt D h21] at n1
      have := hpos p₁ (by linarith)
      nlinarith
  · rcases lt_trichotomy p₁ p₂ with h12' | rfl | h12'
    · rw [mbProfit_of_lt D h12'] at n1
      rcases lt_or_ge p₁ c₁ with hp1 | hp1
      · have := hpos p₁ (by linarith)
        nlinarith
      rcases lt_or_ge p₁ pm with hp1m | hp1m
      · set q := (p₁ + min p₂ pm) / 2 with hq
        have hm1 : p₁ < min p₂ pm := lt_min h12' hp1m
        have hq1 : p₁ < q := by rw [hq]; linarith
        have hq2 : q < p₂ := by rw [hq]; linarith [min_le_left p₂ pm]
        have hq3 : q ≤ pm := by rw [hq]; linarith [min_le_right p₂ pm]
        have hinc := hmono ⟨hp1, by linarith⟩ ⟨by linarith, hq3⟩ hq1
        have := h.1 q
        rw [mbProfit_of_lt D hq2, mbProfit_of_lt D h12'] at this
        simp only at hinc
        linarith
      · obtain ⟨p, hp1', hp2', hp3'⟩ := bp_positive_near hT.cont hD2 (show c₂ < p₁ by linarith)
        have := h.2 p
        rw [mbProfit_of_lt D hp2', mbProfit_of_gt D h12'] at this
        linarith
    · obtain ⟨p, hp1, hp2', hp3⟩ := bp_deviation hT.cont hT.nonneg hD1 hp2
      have := h.1 p
      rw [mbProfit_of_lt D hp2', mbProfit_self] at this
      linarith
    · obtain ⟨p, hp1, hp2', hp3⟩ := bp_positive_near hT.cont hD1 hp2
      have := h.1 p
      rw [mbProfit_of_lt D hp2', mbProfit_of_gt D h12'] at this
      linarith

/-- **Exercise 5.1, conclusions (iii)-(iv) with ties to the low-cost firm** (Tirole, p. 211 and
the Answer, p. 234: "unless one assumes that at common price `c₂` firm 1 gets all the demand").
If a tie gives the whole market to firm 1 (MWG's `bcTieProfit₁`, `bcTieProfit₂`) and `c₂`
maximises `(p − c₁)D(p)` over `p ≤ c₂` (`c₂ ≤ pᵐ(c₁)`), then `(c₂, c₂)` is a Nash equilibrium
with profits `(c₂ − c₁)D(c₂)` for firm 1 and `0` for firm 2. If moreover `c₂ < pᵐ(c₁)` in the
strict sense of `exercise_5_1_iii_no_eqm`, it is the unique equilibrium in which firm 2 does not
price below its cost. -/
theorem exercise_5_1_iii_tie {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂) :
    IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) c₂ c₂ ∧
      bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ ∧ bcTieProfit₂ D c₂ c₂ c₂ = 0 ∧
      ∀ pm, c₂ < pm → StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm) → 0 < D c₂ →
        ∀ p₁ p₂, c₂ ≤ p₂ → IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) p₁ p₂ →
          p₁ = c₂ ∧ p₂ = c₂ := by
  have hv1 : bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ := by simp [bcTieProfit₁]
  have hv2 : bcTieProfit₂ D c₂ c₂ c₂ = 0 := by simp [bcTieProfit₂]
  have hg : 0 ≤ (c₂ - c₁) * D c₂ := mul_nonneg (by linarith) (hT.nonneg _)
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, hv1, hv2, fun pm hpm hmono hD2 p₁ p₂ hp₂ h => ?_⟩
  · rw [hv1]; unfold bcTieProfit₁
    split_ifs with hb
    · exact hweak b hb
    · rw [mul_zero]; exact hg
  · rw [hv2]; unfold bcTieProfit₂
    split_ifs with hb
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hT.nonneg b)
    · rw [mul_zero]
  · obtain ⟨hstrict, hgpos⟩ := bp_weak_of_strict hT.nonneg h12 hpm hmono
    have hdev1 : (c₂ - c₁) * D c₂ ≤ bcTieProfit₁ D c₁ p₁ p₂ := by
      have := h.1 c₂; unfold bcTieProfit₁ at this ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp₂)] at this; exact this
    -- firm 1 wins the market
    have hle : p₁ ≤ p₂ := by
      by_contra hgt
      unfold bcTieProfit₁ at hdev1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt), mul_zero] at hdev1
      linarith
    have hv : bcTieProfit₁ D c₁ p₁ p₂ = (p₁ - c₁) * D p₁ := by
      unfold bcTieProfit₁; rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
    rw [hv] at hdev1
    -- firm 1's price is at most c₂
    have hp1c : p₁ ≤ c₂ := by
      by_contra hgt
      have hgt : c₂ < p₁ := lt_of_not_ge hgt
      obtain ⟨p, hp1, hp2', hp3⟩ := bp_positive_near hT.cont hD2 hgt
      have := h.2 p
      unfold bcTieProfit₂ at this
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp2'),
        ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hle)),
        mul_zero] at this
      linarith
    have hp1c' : p₁ = c₂ := by
      by_contra hne
      have := hstrict p₁ (lt_of_le_of_ne hp1c hne)
      linarith
    refine ⟨hp1c', ?_⟩
    by_contra hne
    have hgt : c₂ < p₂ := lt_of_le_of_ne hp₂ (Ne.symm hne)
    set q := (c₂ + min p₂ pm) / 2 with hq
    have hm : c₂ < min p₂ pm := lt_min hgt hpm
    have hq1 : c₂ < q := by rw [hq]; linarith
    have hq2 : q ≤ p₂ := by rw [hq]; linarith [min_le_left p₂ pm]
    have hq3 : q ≤ pm := by rw [hq]; linarith [min_le_right p₂ pm]
    have hinc := hmono ⟨h12.le, hpm.le⟩ ⟨by linarith, hq3⟩ hq1
    have := h.1 q
    rw [hv, hp1c'] at this
    unfold bcTieProfit₁ at this
    rw [ite_eq_left_of_eq_true _ _ (eq_true hq2)] at this
    simp only at hinc
    linarith

/-- **Exercise 5.1, conclusions (iii)-(iv) as a limit** (Tirole, p. 211, and the Answer,
p. 234: "one can define the equilibrium as the limit"). Under the tie-splitting rule (5.1), if
`c₂` maximises `(p − c₁)D(p)` over `p ≤ c₂`, then for every `ε > 0` and every `η > 0` there is
`δ ∈ (0, η)` such that `(c₂ − δ, c₂)` is an `ε`-Nash equilibrium in which firm 1 earns within `ε`
of `(c₂ − c₁)D(c₂)` (and at most that) and firm 2 earns `0`. -/
theorem exercise_5_1_iii_eps {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} (h12 : c₁ < c₂)
    (hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂) (ε : ℝ) (hε : 0 < ε) (η : ℝ)
    (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < η ∧ IsEpsNashPair (mbProfit D c₁) (mbProfit D c₂) ε (c₂ - δ) c₂ ∧
      (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ (c₂ - δ) c₂ ∧
      mbProfit D c₁ (c₂ - δ) c₂ ≤ (c₂ - c₁) * D c₂ ∧ mbProfit D c₂ c₂ (c₂ - δ) = 0 := by
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := (exercise_5_1_answer_b hT h12).1 ε hε η hη
  have hup := (exercise_5_1_answer_b hT h12).2 hweak
  have hpr1 : mbProfit D c₁ p c₂ = (p - c₁) * D p := hp4 c₂ le_rfl
  have hpr2 : mbProfit D c₂ c₂ p = 0 := mbProfit_of_gt D hp2
  refine ⟨c₂ - p, by linarith, by linarith, ?_⟩
  rw [show c₂ - (c₂ - p) = p by ring]
  refine ⟨⟨fun b => ?_, fun b => ?_⟩, by rw [hpr1]; exact hp3,
    hup p c₂ (min_le_right _ _), hpr2⟩
  · have := hup b c₂ (min_le_right _ _)
    rw [hpr1]; linarith
  · rw [hpr2]
    have : mbProfit D c₂ b p ≤ 0 := by
      rcases le_or_gt b p with hb | hb
      · exact mbProfit_nonpos hT.nonneg (by linarith) p
      · rw [mbProfit_of_gt D hb]
    linarith

/-- **Answer to Exercise 5.1, the limit** (Tirole, p. 234). Defining the equilibrium as the
limit `δ → 0` of the `ε`-equilibria `(c₂ − δ, c₂)` of `exercise_5_1_iii_eps`: firm 1's price
tends to `c₂` and its profit `(p₁ − c₁)D(p₁)` tends to `(c₂ − c₁)D(c₂)`. -/
theorem exercise_5_1_answer_d {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ : ℝ} :
    Filter.Tendsto (fun p₁ => (p₁, mbProfit D c₁ p₁ c₂)) (nhdsWithin c₂ (Set.Iio c₂))
      (nhds (c₂, (c₂ - c₁) * D c₂)) := by
  have hcg : Continuous fun p => (p - c₁) * D p :=
    (continuous_id.sub continuous_const).mul hT.cont
  have h1 : Filter.Tendsto (fun p₁ => (p₁ - c₁) * D p₁) (nhdsWithin c₂ (Set.Iio c₂))
      (nhds ((c₂ - c₁) * D c₂)) := (hcg.tendsto c₂).mono_left nhdsWithin_le_nhds
  have h2 : (fun p₁ => mbProfit D c₁ p₁ c₂) =ᶠ[nhdsWithin c₂ (Set.Iio c₂)]
      fun p₁ => (p₁ - c₁) * D p₁ := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact mbProfit_of_lt D hp
  exact (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).prodMk_nhds (h1.congr' h2.symm)

/-- **Exercise 5.1, conclusion (iv), the drastic case** (Tirole, p. 211, and the Answer,
p. 234). If `pᵐ` maximises firm 1's profit `(p − c₁)D(p)` and `pᵐ ≤ c₂`, firm 1 charges its
monopoly price "without worrying about firm 2's threat": `(pᵐ, p₂)` is a Bertrand equilibrium
under (5.1) for every `p₂ > pᵐ` with `p₂ ≥ c₂`, with profits `Πᵐ(c₁)` and `0`. If `pᵐ < c₂` is
the unique maximiser, `c₁ < c₂` and `D(c₂) > 0`, every Bertrand equilibrium in which firm 2 does
not price below its cost has `p₁ = pᵐ`, with these profits. -/
theorem exercise_5_1_iv_drastic {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ}
    (hmax : ∀ p, (p - c₁) * D p ≤ (pm - c₁) * D pm) (hpmc : pm ≤ c₂) :
    (∀ p₂, pm < p₂ → c₂ ≤ p₂ → IsBertrandEqm D c₁ c₂ pm p₂ ∧
      mbProfit D c₁ pm p₂ = (pm - c₁) * D pm ∧ mbProfit D c₂ p₂ pm = 0) ∧
    ((∀ p, p ≠ pm → (p - c₁) * D p < (pm - c₁) * D pm) → pm < c₂ → c₁ < c₂ → 0 < D c₂ →
      ∀ p₁ p₂, c₂ ≤ p₂ → IsBertrandEqm D c₁ c₂ p₁ p₂ →
        p₁ = pm ∧ mbProfit D c₁ p₁ p₂ = (pm - c₁) * D pm ∧ mbProfit D c₂ p₂ p₁ = 0) := by
  have hg0 : 0 ≤ (pm - c₁) * D pm := by have := hmax c₁; rwa [sub_self, zero_mul] at this
  constructor
  · intro p₂ hp₂ hc₂
    have hpr1 : mbProfit D c₁ pm p₂ = (pm - c₁) * D pm := mbProfit_of_lt D hp₂
    have hpr2 : mbProfit D c₂ p₂ pm = 0 := mbProfit_of_gt D hp₂
    refine ⟨⟨fun b => ?_, fun b => ?_⟩, hpr1, hpr2⟩
    · rw [hpr1]
      rcases lt_trichotomy b p₂ with hb | rfl | hb
      · rw [mbProfit_of_lt D hb]; exact hmax b
      · rw [mbProfit_self]
        have := hmax b
        rcases le_or_gt 0 ((b - c₁) * D b) with h0 | h0 <;> linarith
      · rw [mbProfit_of_gt D hb]; exact hg0
    · rw [hpr2]
      rcases le_or_gt b pm with hb | hb
      · exact mbProfit_nonpos hT.nonneg (by linarith) pm
      · rw [mbProfit_of_gt D hb]
  · intro huniq hpmc' h12 hD2 p₁ p₂ hc₂ h
    have hgpos : 0 < (pm - c₁) * D pm := by
      have := hmax c₂
      have : 0 < (c₂ - c₁) * D c₂ := mul_pos (by linarith) hD2
      linarith
    have hdev := h.1 pm
    rw [mbProfit_of_lt D (lt_of_lt_of_le hpmc' hc₂)] at hdev
    rcases lt_trichotomy p₁ p₂ with h12' | rfl | h12'
    · rw [mbProfit_of_lt D h12'] at hdev ⊢
      have hp : p₁ = pm := by
        by_contra hne
        have := huniq p₁ hne
        linarith
      subst hp
      exact ⟨rfl, rfl, mbProfit_of_gt D h12'⟩
    · rw [mbProfit_self] at hdev
      have := hmax p₁
      linarith
    · rw [mbProfit_of_gt D h12'] at hdev
      linarith

/-- **Answer to Exercise 5.1, the monopoly-price case** (Tirole, p. 234): when `pᵐ(c₁) < c₂`,
firm 1 charges its monopoly price; this is `exercise_5_1_iv_drastic`, here for the linear demand
`D(p) = max{0, 10 − p}` with `c₁ = 1`, `c₂ = 8`, `pᵐ(c₁) = 11/2`: every Bertrand equilibrium in
which firm 2 does not price below cost has `p₁ = 11/2`, and `(11/2, 9)` is one. -/
theorem exercise_5_1_answer_e :
    IsBertrandEqm (bcLinDemand 10) 1 8 (11 / 2) 9 ∧
      ∀ p₁ p₂, 8 ≤ p₂ → IsBertrandEqm (bcLinDemand 10) 1 8 p₁ p₂ → p₁ = 11 / 2 := by
  have hval : ((11 : ℝ) / 2 - 1) * bcLinDemand 10 (11 / 2) = 81 / 4 := by
    simp only [bcLinDemand]; rw [max_eq_right (by norm_num)]; norm_num
  have hlt : ∀ p : ℝ, p ≠ 11 / 2 →
      (p - 1) * bcLinDemand 10 p < (11 / 2 - 1) * bcLinDemand 10 (11 / 2) := by
    intro p hp
    rw [hval]; simp only [bcLinDemand]
    have hsq : 0 < (p - 11 / 2) ^ 2 := by positivity
    rcases le_total (10 - p) 0 with h | h
    · rw [max_eq_left h]; norm_num
    · rw [max_eq_right h]; nlinarith
  have hmax : ∀ p : ℝ, (p - 1) * bcLinDemand 10 p ≤ (11 / 2 - 1) * bcLinDemand 10 (11 / 2) :=
    fun p => by
      rcases eq_or_ne p (11 / 2) with rfl | hp
      · exact le_rfl
      · exact (hlt p hp).le
  have hT := isTiroleDemand_bcLinDemand 10
  obtain ⟨hex, huniq⟩ := exercise_5_1_iv_drastic hT hmax (by norm_num : (11 : ℝ) / 2 ≤ 8)
  refine ⟨(hex 9 (by norm_num) (by norm_num)).1, fun p₁ p₂ hp₂ h => ?_⟩
  exact (huniq hlt (by norm_num) (by norm_num) (by simp [bcLinDemand]; norm_num) p₁ p₂ hp₂ h).1

/-- **Exercise 5.1, the strict hypotheses have an instance** (Tirole, p. 211). For
`D(p) = max{0, 10 − p}`, `c₁ = 1`, `c₂ = 2`, firm 1's profit is strictly increasing on
`[1, 11/2]` with `11/2 > c₂`, so `exercise_5_1_iii_no_eqm` applies: there is no Bertrand
equilibrium, and with ties to firm 1 the unique equilibrium with `p₂ ≥ c₂` is `(2, 2)`. -/
theorem exercise_5_1_iii_instance :
    (∀ p₁ p₂, ¬ IsBertrandEqm (bcLinDemand 10) 1 2 p₁ p₂) ∧
      IsNashPair (bcTieProfit₁ (bcLinDemand 10) 1) (bcTieProfit₂ (bcLinDemand 10) 2) 2 2 := by
  have hT := isTiroleDemand_bcLinDemand 10
  have hmono : StrictMonoOn (fun p => (p - 1) * bcLinDemand 10 p) (Set.Icc 1 (11 / 2)) := by
    intro p hp q hq hpq
    simp only [bcLinDemand]
    rw [max_eq_right (by linarith [hp.2]), max_eq_right (by linarith [hq.2])]
    nlinarith [hp.1, hq.2]
  have hD2 : 0 < bcLinDemand 10 2 := by simp [bcLinDemand]; norm_num
  refine ⟨exercise_5_1_iii_no_eqm (pm := 11 / 2) hT (by norm_num) hD2 (by norm_num) hmono, ?_⟩
  obtain ⟨hstrict, -⟩ :=
    bp_weak_of_strict (c₂ := 2) (pm := 11 / 2) hT.nonneg (by norm_num) (by norm_num) hmono
  refine (exercise_5_1_iii_tie hT (by norm_num) fun p hp => ?_).1
  rcases hp.lt_or_eq with hp | rfl
  · exact (hstrict p hp).le
  · exact le_rfl

/-- **Exercise 5.1, conclusions (iii)-(iv)** (Tirole, p. 211), summary in the non-drastic case
`c₂ < pᵐ(c₁)` (strict form). (a) Under (5.1) there is no exact Bertrand equilibrium. (b) With
ties to firm 1, both firms charge `c₂` in the unique equilibrium in which firm 2 does not price
below cost; firm 1 earns `(c₂ − c₁)D(c₂)`, firm 2 nothing. (c) Under (5.1), firm 1 "an `ε` below
`c₂`" and firm 2 at `c₂` form an `ε`-equilibrium with the same profits up to `ε`. -/
theorem exercise_5_1 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) :
    (∀ p₁ p₂, ¬ IsBertrandEqm D c₁ c₂ p₁ p₂) ∧
      (∀ p₁ p₂, c₂ ≤ p₂ → (IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) p₁ p₂ ↔
        p₁ = c₂ ∧ p₂ = c₂)) ∧
      bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ ∧ bcTieProfit₂ D c₂ c₂ c₂ = 0 ∧
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ IsEpsNashPair (mbProfit D c₁) (mbProfit D c₂) ε (c₂ - δ) c₂ ∧
        (c₂ - c₁) * D c₂ - ε < mbProfit D c₁ (c₂ - δ) c₂ ∧ mbProfit D c₂ c₂ (c₂ - δ) = 0 := by
  obtain ⟨hstrict, -⟩ := bp_weak_of_strict hT.nonneg h12 hpm hmono
  have hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂ := fun p hp => by
    rcases hp.lt_or_eq with hp | rfl
    · exact (hstrict p hp).le
    · exact le_rfl
  obtain ⟨hne, hv1, hv2, huniq⟩ := exercise_5_1_iii_tie hT h12 hweak
  refine ⟨exercise_5_1_iii_no_eqm hT h12 hD2 hpm hmono, fun p₁ p₂ hp₂ => ⟨fun h =>
    huniq pm hpm hmono hD2 p₁ p₂ hp₂ h, ?_⟩, hv1, hv2, fun ε hε => ?_⟩
  · rintro ⟨rfl, rfl⟩; exact hne
  · obtain ⟨δ, hδ, -, h1, h2, -, h3⟩ := exercise_5_1_iii_eps hT h12 hweak ε hε 1 one_pos
    exact ⟨δ, hδ, h1, h2, h3⟩

/-! ### Footnote 38: firms free to supply whatever demand they face -/

/-- Footnote 38's model (Tirole, p. 234): a firm facing demand `Dᵢ(pᵢ, pⱼ)` may serve any
quantity in `[0, Dᵢ]`; it serves all of it if `pᵢ ≥ cᵢ` and nothing otherwise, so its profit is
`max(pᵢ − cᵢ, 0)Dᵢ(pᵢ, pⱼ)` (unserved consumers do not turn to the rival). -/
noncomputable def freeProfit (D : ℝ → ℝ) (c p q : ℝ) : ℝ :=
  max (p - c) 0 * tieDemand D p q

/-- `freeProfit` is the optimal profit over the quantities the firm may supply. -/
theorem freeProfit_isGreatest {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (c p q : ℝ) :
    IsGreatest ((fun s => (p - c) * s) '' Set.Icc 0 (tieDemand D p q)) (freeProfit D c p q) := by
  have ht := tieDemand_nonneg hnn p q
  unfold freeProfit
  constructor
  · rcases le_total 0 (p - c) with h | h
    · exact ⟨tieDemand D p q, ⟨ht, le_rfl⟩, by rw [max_eq_left h]⟩
    · exact ⟨0, ⟨le_rfl, ht⟩, by rw [max_eq_right h]; ring⟩
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases le_total 0 (p - c) with h | h
    · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_left hs1 h
    · rw [max_eq_right h, zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg h hs0

theorem freeProfit_of_le {D : ℝ → ℝ} {c p : ℝ} (h : c ≤ p) (q : ℝ) :
    freeProfit D c p q = mbProfit D c p q := by
  unfold freeProfit mbProfit tieDemand; rw [max_eq_left (by linarith)]

theorem freeProfit_of_ge {D : ℝ → ℝ} {c p : ℝ} (h : p ≤ c) (q : ℝ) : freeProfit D c p q = 0 := by
  unfold freeProfit; rw [max_eq_right (by linarith), zero_mul]

theorem freeProfit_nonneg {D : ℝ → ℝ} (hnn : ∀ p, 0 ≤ D p) (c p q : ℝ) :
    0 ≤ freeProfit D c p q :=
  mul_nonneg (le_max_right _ _) (tieDemand_nonneg hnn p q)

/-- **Footnote 38** (Tirole, p. 234). When firms are free to supply whatever demand they face
(`freeProfit`), the same result obtains under the assumption that firm 2 does not play a weakly
dominated strategy: (a) every price `p₂ ≤ c₂` is weakly dominated for firm 2; (b) if
`c₂ < pᵐ(c₁)` (strict form) there is no Nash equilibrium in which firm 2 prices above `c₂`;
(c) firm 1 guarantees a profit within any `ε` of `(c₂ − c₁)D(c₂)` against every `p₂ ≥ c₂`, and
earns at most `(c₂ − c₁)D(c₂)` whenever the market price is at most `c₂`. (d) Without the
refinement, `(c₁, c₁)` is a Nash equilibrium (firm 2 posting `c₁ < c₂` and supplying nothing), so
the assumption is needed. -/
theorem footnote_5_38 {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) :
    (∀ p₂, p₂ ≤ c₂ → WeaklyDominated (bcGame ℝ (freeProfit D c₁) (freeProfit D c₂)) 1 p₂) ∧
      (∀ p₁ p₂, c₂ < p₂ → ¬ IsNashPair (freeProfit D c₁) (freeProfit D c₂) p₁ p₂) ∧
      (∀ ε, 0 < ε → ∃ p₁, ∀ p₂, c₂ ≤ p₂ → (c₂ - c₁) * D c₂ - ε < freeProfit D c₁ p₁ p₂) ∧
      (∀ p₁ p₂, min p₁ p₂ ≤ c₂ → freeProfit D c₁ p₁ p₂ ≤ (c₂ - c₁) * D c₂) ∧
      IsNashPair (freeProfit D c₁) (freeProfit D c₂) c₁ c₁ := by
  obtain ⟨hstrict, hgpos⟩ := bp_weak_of_strict hT.nonneg h12 hpm hmono
  have hweak : ∀ p, p ≤ c₂ → (p - c₁) * D p ≤ (c₂ - c₁) * D c₂ := fun p hp => by
    rcases hp.lt_or_eq with hp | rfl
    · exact (hstrict p hp).le
    · exact le_rfl
  have hD1 : 0 < D c₁ := lt_of_lt_of_le hD2 (hT.anti h12.le)
  refine ⟨fun p₂ hp₂ => ?_, fun p₁ p₂ hp₂ h => ?_, fun ε hε => ?_, fun p₁ p₂ hmin => ?_, ?_⟩
  · -- (a) dominated by a price slightly above c₂
    rw [bcGame_weaklyDominated_one]
    obtain ⟨p, hp1, -, hp3⟩ := bp_positive_near hT.cont hD2 (lt_add_one c₂)
    refine ⟨p, fun r => ?_, p + 1, ?_⟩
    · rw [freeProfit_of_ge hp₂]; exact freeProfit_nonneg hT.nonneg _ _ _
    · rw [freeProfit_of_ge hp₂, freeProfit_of_le hp1.le, mbProfit_of_lt D (by linarith)]
      exact hp3
  · -- (b) no equilibrium with p₂ > c₂
    have hdev1 : (c₂ - c₁) * D c₂ ≤ freeProfit D c₁ p₁ p₂ := by
      have := h.1 c₂
      rwa [freeProfit_of_le h12.le, mbProfit_of_lt D hp₂] at this
    have hle : p₁ ≤ p₂ := by
      by_contra hgt
      have hgt : p₂ < p₁ := lt_of_not_ge hgt
      have : freeProfit D c₁ p₁ p₂ = 0 := by
        unfold freeProfit tieDemand
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hgt.le)),
          ite_eq_right_of_eq_false _ _ (eq_false hgt.ne'), mul_zero]
      linarith
    rcases le_or_gt p₁ c₁ with hp1 | hp1
    · rw [freeProfit_of_ge hp1] at hdev1; linarith
    rw [freeProfit_of_le hp1.le] at hdev1
    rcases hle.lt_or_eq with hlt | rfl
    · rw [mbProfit_of_lt D hlt] at hdev1
      rcases le_or_gt p₁ c₂ with hp1c | hp1c
      · set q := (p₁ + min p₂ pm) / 2 with hq
        have hm1 : p₁ < min p₂ pm := lt_min hlt (by linarith)
        have hq1 : p₁ < q := by rw [hq]; linarith
        have hq2 : q < p₂ := by rw [hq]; linarith [min_le_left p₂ pm]
        have hq3 : q ≤ pm := by rw [hq]; linarith [min_le_right p₂ pm]
        have hinc := hmono ⟨hp1.le, by linarith⟩ ⟨by linarith, hq3⟩ hq1
        have := h.1 q
        rw [freeProfit_of_le (by linarith), freeProfit_of_le hp1.le, mbProfit_of_lt D hq2,
          mbProfit_of_lt D hlt] at this
        simp only at hinc
        linarith
      · obtain ⟨p, hp1', hp2', hp3'⟩ := bp_positive_near hT.cont hD2 hp1c
        have := h.2 p
        rw [freeProfit_of_le hp1'.le, freeProfit_of_le hp₂.le, mbProfit_of_lt D hp2',
          mbProfit_of_gt D hlt] at this
        linarith
    · obtain ⟨p, hp1', hp2', hp3'⟩ := bp_deviation hT.cont hT.nonneg hD1 hp1
      have := h.1 p
      rw [freeProfit_of_le hp1'.le, freeProfit_of_le hp1.le, mbProfit_of_lt D hp2',
        mbProfit_self] at this
      linarith
  · -- (c) the guarantee
    obtain ⟨p, hp1, -, hp3, hp4⟩ := (exercise_5_1_answer_b hT h12).1 ε hε (c₂ - c₁) (by linarith)
    refine ⟨p, fun p₂ hp₂ => ?_⟩
    have hpc : c₁ ≤ p := by linarith
    rw [freeProfit_of_le hpc, hp4 p₂ hp₂]
    exact hp3
  · -- (c') the upper bound
    rcases le_total c₁ p₁ with hp1 | hp1
    · rw [freeProfit_of_le hp1]
      exact (exercise_5_1_answer_b hT h12).2 hweak p₁ p₂ hmin
    · rw [freeProfit_of_ge hp1]; exact hgpos.le
  · -- (d) the equilibrium (c₁, c₁) in weakly dominated strategies
    refine ⟨fun b => ?_, fun b => ?_⟩
    · rw [freeProfit_of_ge le_rfl]
      rcases le_or_gt b c₁ with hb | hb
      · rw [freeProfit_of_ge hb]
      · unfold freeProfit tieDemand
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hb.le)),
          ite_eq_right_of_eq_false _ _ (eq_false hb.ne'), mul_zero]
    · rw [freeProfit_of_ge h12.le]
      rcases le_or_gt b c₁ with hb | hb
      · rw [freeProfit_of_ge (by linarith)]
      · unfold freeProfit tieDemand
        rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hb.le)),
          ite_eq_right_of_eq_false _ _ (eq_false hb.ne'), mul_zero]

/-! ### §5.2.1 The Edgeworth solution (pp. 211-212) -/

/-- **Claim, the Edgeworth solution** (Tirole, §5.2.1, p. 211). Suppose firm 1's capacity `k₁`
is smaller than `D(c)` and demand is continuous. At `(c, c)` both firms earn `0`. If firm 2
raises its price slightly to `p > c`, rationing sends some consumers to it: under any rationing
rule giving firm 2 at least `min{k₂, D(p) − k₁}` (efficient rationing gives exactly this), with
capacity `k₂ > 0`, firm 2 has a nonzero residual demand at a price above cost and a positive
profit. Hence `(c, c)` is not an equilibrium; in MWG's capacity-constrained pricing game
(`capProfit`, efficient rationing) this is `¬ IsCapNE`. -/
theorem claim_5_2_a {D : ℝ → ℝ} (hcont : Continuous D) {c k₁ k₂ : ℝ} (hk : k₁ < D c)
    (hk₂ : 0 < k₂) :
    (∀ s : ℝ → ℝ, (∀ p, c < p → min k₂ (D p - k₁) ≤ s p) → ∃ p, c < p ∧ 0 < (p - c) * s p) ∧
      capProfit D c k₂ k₁ c c = 0 ∧ ¬ IsCapNE D c k₁ k₂ c c := by
  have hev : ∀ᶠ p in nhds c, k₁ < D p := (hcont.tendsto c).eventually (lt_mem_nhds hk)
  have hev' : ∀ᶠ p in nhdsWithin c (Set.Ioi c), k₁ < D p := nhdsWithin_le_nhds hev
  obtain ⟨p, hp, hpc⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hpc : c < p := hpc
  have hmin : 0 < min k₂ (D p - k₁) := lt_min hk₂ (by linarith)
  refine ⟨fun s hs => ⟨p, hpc, mul_pos (sub_pos.2 hpc) (lt_of_lt_of_le hmin (hs p hpc))⟩,
    by unfold capProfit; ring, fun hne => ?_⟩
  have h2 := hne.2 p
  have h0 : capProfit D c k₂ k₁ c c = 0 := by unfold capProfit; ring
  rw [h0] at h2
  unfold capProfit at h2
  rw [capSales_gt hpc] at h2
  have : 0 < min k₂ (max (D p - k₁) 0) :=
    lt_min hk₂ (lt_max_of_lt_left (by linarith))
  have : 0 < (p - c) * min k₂ (max (D p - k₁) 0) := mul_pos (sub_pos.2 hpc) this
  linarith

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Decreasing returns, rationing rules and price competition

Tirole, *The Theory of Industrial Organization*, §5.3.1-§5.3.2, pp. 212-215 (up to the
capacity-constrained example, which is in `CapacityExample`).

* Competitive supply (p. 212): `IsCompSupply C S` says `S(p) ≥ 0` maximises the price-taking
  profit `pq − C(q)`; `claim_5_3_a`: with `C` convex, `p = C'(s)` makes `s` a maximiser;
  `figure_5_1`: under a capacity constraint the competitive supply is the capacity above cost.
* Rationing rules (pp. 213-214): `effResid` (efficient rationing, `max{D(p₂) − q̄₁, 0}`),
  `propResid` (proportional rationing, `D(p₂)(D(p₁) − q̄₁)/D(p₁)`). With finitely many unit-demand
  consumers (`unitDemand`, `consSurplus`): `claim_5_3_b`: an allocation of firm 1's units to the
  highest-valuation buyers (`IsEffAlloc`, which is exactly the absence of gains from resale
  between a served and an unserved consumer) maximises consumer surplus;
  `claim_5_3_b_resid`: the residual demand it leaves to firm 2 is `effResid`. `claim_5_3_c`:
  identical downward-sloping individual demands rationed fairly give `effResid` (parallel
  rationing). `claim_5_3_d`: proportional rationing sends strictly more of firm 1's units to
  consumers with valuation below `p₂`. `claim_5_3_e`: firm 2's residual demand (and revenue) is
  higher under proportional rationing. `footnote_5_4`: buying firm 1's whole capacity pays.
* Price competition with decreasing returns (pp. 214-215): the game `drSales`/`drProfit` (firms
  supply at most their competitive supply; efficient rationing), the competitive price
  `IsCompPrice`. `footnote_5_5`: the deviation profit `p[D(p) − q*] − C[D(p) − q*]` has derivative
  `q* > 0` at `p*`; `claim_5_3_f`: `(p*, p*)` is not a Nash equilibrium; `footnote_5_5_b`: the same
  for any residual demand right-differentiable at `p*` (instance: proportional rationing);
  `footnote_5_7`: a firm charging the lowest price below `p*` gains by raising it;
  `claim_5_3_g`: in a pure-strategy equilibrium (with positive supplies) both prices are at least
  `p*` and not both equal to `p*`. Mixed strategies: below `p*` a firm sells its competitive
  supply whatever the rival does (`rr_sales_below`), so such prices are strictly dominated
  (`rr_below_dominated`) and a best-responding mixed strategy puts no mass on them
  (`claim_5_3_g_mixed`). `rr_quad_*`: a concrete instance of every hypothesis bundle.

Departures: the identical-consumer claim takes each consumer's purchase `max{d(p₂) − q̄₁/n, 0}` at
`p₂` as given (no income effects); the "both prices exceed `p*`" property is proved for pure
strategies, and for mixed strategies as "no mass below `p*`" (existence of the mixed equilibrium
is cited); the game's supply rule (each firm serves at most its competitive supply, ties as in
MWG) is our choice, the book leaves it open.
-/

namespace TIO.ShortRunPriceCompetition

/-! ### §5.3.1 Competitive supply (p. 212) -/

/-- **Competitive supply** (Tirole, §5.3.1, p. 212). `S(p)` is a competitive supply for the cost
function `C` if, at every price `p`, `S(p) ≥ 0` maximises the price-taking profit `pq − C(q)` over
outputs `q ≥ 0`: a firm "is not willing to supply more than its competitive supply". -/
def IsCompSupply (C S : ℝ → ℝ) : Prop :=
  ∀ p, 0 ≤ S p ∧ ∀ q, 0 ≤ q → p * q - C q ≤ p * S p - C (S p)

/-- **Claim** (Tirole, §5.3.1, p. 212). The competitive supply is defined by `p ≡ C'(S(p))`. If the
cost `C` is convex on `[0, ∞)` (`C'' ≥ 0`) and `C'(s) = p` at `s ≥ 0`, then `s` maximises the
price-taking profit `pq − C(q)` over `q ≥ 0`. -/
theorem claim_5_3_a {C : ℝ → ℝ} (hC : ConvexOn ℝ (Set.Ici 0) C) {p s : ℝ} (hs : 0 ≤ s)
    (hd : HasDerivAt C p s) : ∀ q, 0 ≤ q → p * q - C q ≤ p * s - C s := by
  intro q hq
  rcases lt_trichotomy q s with h | h | h
  · have := hC.slope_le_of_hasDerivAt (Set.mem_Ici.2 hq) (Set.mem_Ici.2 hs) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith
  · rw [h]
  · have := hC.le_slope_of_hasDerivAt (Set.mem_Ici.2 hs) (Set.mem_Ici.2 hq) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith

/-- **Figure 5.1** (Tirole, p. 212), the capacity constraint. With marginal cost `c` up to the
capacity `q̄` (and infinite beyond), the competitive supply at a price `p > c` is the capacity:
`q̄` maximises `(p − c)q` over `0 ≤ q ≤ q̄`; at a price `p < c` it is `0`. -/
theorem figure_5_1 {c k p : ℝ} :
    (c < p → ∀ q, q ≤ k → (p - c) * q ≤ (p - c) * k) ∧
      (p < c → ∀ q, 0 ≤ q → (p - c) * q ≤ (p - c) * 0) := by
  refine ⟨fun h q hq => mul_le_mul_of_nonneg_left hq (by linarith), fun h q hq => ?_⟩
  rw [mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hq

/-- The quadratic cost `C(q) = q²/2` (marginal cost `C'(q) = q`). -/
noncomputable def rrQuadCost (q : ℝ) : ℝ := q ^ 2 / 2

/-- Its competitive supply `S(p) = max{p, 0}`. -/
noncomputable def rrQuadSupply (p : ℝ) : ℝ := max p 0

/-- `IsCompSupply` has an instance: `S(p) = max{p, 0}` for `C(q) = q²/2`; `S` is monotone. -/
theorem rr_quad_compSupply : IsCompSupply rrQuadCost rrQuadSupply ∧ Monotone rrQuadSupply := by
  refine ⟨fun p => ⟨le_max_right _ _, fun q hq => ?_⟩, fun a b h => max_le_max h le_rfl⟩
  unfold rrQuadCost rrQuadSupply
  rcases le_total 0 p with hp | hp
  · rw [max_eq_left hp]; nlinarith [sq_nonneg (p - q)]
  · rw [max_eq_right hp]; nlinarith [sq_nonneg q]

/-- `claim_5_3_a` applies to `C(q) = q²/2`: it is convex, and `C'(p) = p`. -/
theorem rr_quad_convex : ConvexOn ℝ (Set.Ici 0) rrQuadCost ∧
    ∀ p, HasDerivAt rrQuadCost p p := by
  refine ⟨⟨convex_Ici 0, fun a _ b _ u v hu hv huv => ?_⟩, fun p => ?_⟩
  · simp only [rrQuadCost, smul_eq_mul]
    have hv' : v = 1 - u := by linarith
    subst hv'
    nlinarith [sq_nonneg (a - b), mul_nonneg hu hv]
  · unfold rrQuadCost
    convert (hasDerivAt_pow 2 p).div_const 2 using 1
    ring

/-! ### §5.3.1.1-§5.3.1.2 Rationing rules (pp. 213-214) -/

/-- **Efficient (parallel) rationing** (Tirole, §5.3.1.1, p. 213): firm 2's residual demand when
firm 1 charges less and supplies `q̄₁`: `D̃₂(p₂) = max{D(p₂) − q̄₁, 0}`. -/
noncomputable def effResid (D : ℝ → ℝ) (qbar p : ℝ) : ℝ := max (D p - qbar) 0

/-- The printed piecewise form: `D̃₂(p₂) = D(p₂) − q̄₁` if `D(p₂) > q̄₁`, `0` otherwise. -/
theorem effResid_eq_ite (D : ℝ → ℝ) (qbar p : ℝ) :
    effResid D qbar p = if qbar < D p then D p - qbar else 0 := by
  unfold effResid
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith [not_lt.1 h])

/-- **Proportional (randomized) rationing** (Tirole, §5.3.1.2, pp. 213-214): every consumer is
rationed at firm 1 with probability `(D(p₁) − q̄₁)/D(p₁)`, so firm 2's residual demand is
`D̃₂(p₂) = D(p₂)(D(p₁) − q̄₁)/D(p₁)`. -/
noncomputable def propResid (D : ℝ → ℝ) (p₁ qbar p : ℝ) : ℝ := D p * ((D p₁ - qbar) / D p₁)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The demand of a finite population of unit-demand consumers with valuations `v`: the number of
consumers with valuation at least `p`. -/
noncomputable def unitDemand (v : ι → ℝ) (p : ℝ) : ℝ :=
  ((Finset.univ.filter fun k => p ≤ v k).card : ℝ)

/-- Consumer surplus when the consumers in `A` buy firm 1's units at `p₁` and every other consumer
buys from firm 2 at `p₂` iff its valuation is at least `p₂`. -/
noncomputable def consSurplus (v : ι → ℝ) (p₁ p₂ : ℝ) (A : Finset ι) : ℝ :=
  ∑ k ∈ A, (v k - p₁) + ∑ l ∈ Aᶜ, max (v l - p₂) 0

/-- The allocation `A` of firm 1's units is efficient: no unserved consumer values the good more
than a served one. Equivalently, no pair (served, unserved) has gains from resale. -/
def IsEffAlloc (v : ι → ℝ) (A : Finset ι) : Prop := ∀ k ∈ A, ∀ l, l ∉ A → v l ≤ v k

omit [Fintype ι] [DecidableEq ι] in
/-- Exchange lemma: if every element of `E` scores (under `g ≥ 0`) at least as much as every
element of `A` outside `E`, and `#A ≤ #E`, then `∑_A g ≤ ∑_E g`. -/
theorem rr_sum_le_of_top (g : ι → ℝ) {A E : Finset ι} (hcard : A.card ≤ E.card)
    (hA : ∀ a ∈ A, 0 ≤ g a) (hE : ∀ k ∈ E, 0 ≤ g k)
    (htop : ∀ k ∈ E, ∀ a ∈ A, a ∉ E → g a ≤ g k) : ∑ a ∈ A, g a ≤ ∑ k ∈ E, g k := by
  classical
  rw [← Finset.sum_inter_add_sum_sdiff A E g, ← Finset.sum_inter_add_sum_sdiff E A g,
    Finset.inter_comm E A]
  have hc : (A \ E).card ≤ (E \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A E
    have h2 := Finset.card_sdiff_add_card_inter E A
    rw [Finset.inter_comm E A] at h2
    omega
  have key : ∑ a ∈ A \ E, g a ≤ ∑ k ∈ E \ A, g k := by
    rcases (A \ E).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]
      exact Finset.sum_nonneg fun k hk => hE k (Finset.mem_sdiff.1 hk).1
    · set t := (A \ E).sup' h g with ht
      have ht0 : 0 ≤ t := by
        obtain ⟨a, ha⟩ := h
        exact (hA a (Finset.mem_sdiff.1 ha).1).trans (Finset.le_sup' g ha)
      have h1 : ∑ a ∈ A \ E, g a ≤ (A \ E).card • t :=
        Finset.sum_le_card_nsmul _ _ _ fun a ha => Finset.le_sup' g ha
      have h2 : (E \ A).card • t ≤ ∑ k ∈ E \ A, g k := by
        apply Finset.card_nsmul_le_sum
        intro k hk
        obtain ⟨a, ha, hat⟩ := Finset.exists_mem_eq_sup' h g
        rw [ht, hat]
        have ha' := Finset.mem_sdiff.1 ha
        exact htop k (Finset.mem_sdiff.1 hk).1 a ha'.1 ha'.2
      have h3 : (A \ E).card • t ≤ (E \ A).card • t := nsmul_le_nsmul_left ht0 hc
      linarith
  linarith

/-- Consumer surplus as a sum over the served consumers plus a constant. -/
theorem consSurplus_eq (v : ι → ℝ) (p₁ p₂ : ℝ) (A : Finset ι) :
    consSurplus v p₁ p₂ A =
      ∑ k ∈ A, (v k - p₁ - max (v k - p₂) 0) + ∑ l, max (v l - p₂) 0 := by
  unfold consSurplus
  have h := Finset.sum_add_sum_compl A fun l => max (v l - p₂) 0
  rw [Finset.sum_sub_distrib (s := A) (f := fun k => v k - p₁)
    (g := fun k => max (v k - p₂) 0)]
  linarith [h]

/-- **Claim** (Tirole, §5.3.1.1, p. 213): efficient rationing maximises consumer surplus. With
finitely many unit-demand consumers, `p₁ ≤ p₂`, let firm 1's units go to the consumers in `E`, all
willing to buy at `p₁`, with no unserved consumer valuing the good more than a served one
(`IsEffAlloc`: the most eager consumers buy from firm 1, as costless resale would ensure). Then
`E` gives at least the consumer surplus of any other allocation `A` of at most as many units to
consumers willing to buy at `p₁`. -/
theorem claim_5_3_b (v : ι → ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) {A E : Finset ι}
    (hE : IsEffAlloc v E) (hE1 : ∀ k ∈ E, p₁ ≤ v k) (hA1 : ∀ k ∈ A, p₁ ≤ v k)
    (hcard : A.card ≤ E.card) : consSurplus v p₁ p₂ A ≤ consSurplus v p₁ p₂ E := by
  rw [consSurplus_eq, consSurplus_eq]
  have hg0 : ∀ k, p₁ ≤ v k → 0 ≤ v k - p₁ - max (v k - p₂) 0 := fun k hk => by
    have : max (v k - p₂) 0 ≤ v k - p₁ := max_le (by linarith) (by linarith)
    linarith
  have hmono : ∀ a k, v a ≤ v k →
      v a - p₁ - max (v a - p₂) 0 ≤ v k - p₁ - max (v k - p₂) 0 := fun a k h => by
    have : max (v k - p₂) 0 ≤ max (v a - p₂) 0 + (v k - v a) :=
      max_le (by linarith [le_max_left (v a - p₂) 0]) (by linarith [le_max_right (v a - p₂) 0])
    linarith
  have := rr_sum_le_of_top (fun k => v k - p₁ - max (v k - p₂) 0) hcard
    (fun a ha => hg0 a (hA1 a ha)) (fun k hk => hg0 k (hE1 k hk))
    (fun k hk a _ haE => hmono a k (hE k hk a haE))
  linarith

theorem rr_natCast_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (by simpa using h)]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by simpa using h), Nat.cast_zero]

/-- **Claim** (Tirole, §5.3.1.1, p. 213): the residual demand under efficient rationing. If firm
1's units go to the most eager consumers (`IsEffAlloc`, the outcome of costless resale), the
number of unserved consumers willing to buy at `p₂` is `max{D(p₂) − q̄₁, 0}` with `q̄₁ = #E`:
firm 2 faces the translated demand curve `effResid`. -/
theorem claim_5_3_b_resid (v : ι → ℝ) {E : Finset ι} (hE : IsEffAlloc v E) (p₂ : ℝ) :
    (((Finset.univ.filter fun k => p₂ ≤ v k) \ E).card : ℝ) =
      effResid (unitDemand v) E.card p₂ := by
  set F := Finset.univ.filter fun k => p₂ ≤ v k with hF
  have hcard : (F \ E).card = F.card - E.card := by
    by_cases hsub : E ⊆ F
    · have h := Finset.card_sdiff_add_card_inter F E
      rw [Finset.inter_eq_right.2 hsub] at h
      omega
    · obtain ⟨k, hk, hkF⟩ := Finset.not_subset.1 hsub
      have hk' : v k < p₂ := by
        rw [hF, Finset.mem_filter] at hkF
        push Not at hkF
        exact hkF (Finset.mem_univ k)
      have hFE : F ⊆ E := by
        intro l hl
        by_contra hlE
        have h1 := hE k hk l hlE
        rw [hF, Finset.mem_filter] at hl
        linarith [hl.2]
      rw [Finset.sdiff_eq_empty_iff_subset.2 hFE, Finset.card_empty]
      have := Finset.card_le_card hFE
      omega
  rw [hcard, rr_natCast_sub]
  rfl

/-- **Claim** (Tirole, §5.3.1.1, p. 213): parallel rationing with identical consumers. If each of
`n` consumers has the individual demand `d(p) = D(p)/n`, all are rationed fairly (each gets `q̄₁/n`
at `p₁`) and each then buys `max{d(p₂) − q̄₁/n, 0}` from firm 2, total residual demand is
`max{D(p₂) − q̄₁, 0}`: the efficient-rationing rule. -/
theorem claim_5_3_c {n : ℕ} (hn : 0 < n) (D : ℝ → ℝ) (qbar p₂ : ℝ) :
    ∑ _k : Fin n, max (D p₂ / n - qbar / n) 0 = effResid D qbar p₂ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_max_of_nonneg _ _ hn'.le, mul_zero]
  unfold effResid
  congr 1
  field_simp

/-- **Claim** (Tirole, §5.3.1.2, p. 214): proportional rationing is not efficient for consumers.
With unit demands, `D(p₁)` consumers want to buy at `p₁` and `D(p₂)` of them value the good at
least `p₂`. Under proportional rationing each is served with probability `q̄₁/D(p₁)`, so firm 1's
units going to consumers with valuation below `p₂` number `q̄₁(D(p₁) − D(p₂))/D(p₁)`; under
efficient rationing they number `max{q̄₁ − D(p₂), 0}`. If `0 < q̄₁ < D(p₁)` and `0 < D(p₂) < D(p₁)`,
the former is strictly larger. -/
theorem claim_5_3_d {D₁ D₂ qbar : ℝ} (h0 : 0 < D₂) (h12 : D₂ < D₁) (hq : 0 < qbar)
    (hq1 : qbar < D₁) : max (qbar - D₂) 0 < qbar * ((D₁ - D₂) / D₁) := by
  have hD1 : 0 < D₁ := by linarith
  have e : qbar * ((D₁ - D₂) / D₁) = qbar - qbar * D₂ / D₁ := by field_simp
  rw [e]
  have h1 : qbar * D₂ / D₁ < D₂ := by
    rw [div_lt_iff₀ hD1]; nlinarith
  have h2 : qbar * D₂ / D₁ < qbar := by
    rw [div_lt_iff₀ hD1]; nlinarith
  exact max_lt (by linarith) (by linarith)

/-- **Claim** (Tirole, §5.3.1.2, p. 214): firm 2 prefers proportional to efficient rationing,
because its residual demand is higher at each price `p₂ ≥ p₁`:
`max{D(p₂) − q̄₁, 0} ≤ D(p₂)(D(p₁) − q̄₁)/D(p₁)` for nonincreasing `D ≥ 0`, `0 ≤ q̄₁ ≤ D(p₁)`; so is
its revenue at any `p₂ ≥ 0`. -/
theorem claim_5_3_e {D : ℝ → ℝ} (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {p₁ p₂ qbar : ℝ}
    (hp : p₁ ≤ p₂) (hD : 0 < D p₁) (hq : 0 ≤ qbar) (hq1 : qbar ≤ D p₁) :
    effResid D qbar p₂ ≤ propResid D p₁ qbar p₂ ∧
      (0 ≤ p₂ → p₂ * effResid D qbar p₂ ≤ p₂ * propResid D p₁ qbar p₂) := by
  have h : effResid D qbar p₂ ≤ propResid D p₁ qbar p₂ := by
    unfold effResid propResid
    have e : D p₂ * ((D p₁ - qbar) / D p₁) = D p₂ - D p₂ * qbar / D p₁ := by field_simp
    have h21 : D p₂ ≤ D p₁ := hanti hp
    have h1 : D p₂ * qbar / D p₁ ≤ qbar := by
      rw [div_le_iff₀ hD]; nlinarith [hnn p₂]
    have h2 : 0 ≤ D p₂ * ((D p₁ - qbar) / D p₁) :=
      mul_nonneg (hnn p₂) (div_nonneg (by linarith) hD.le)
    rw [e] at h2 ⊢
    exact max_le (by linarith) h2
  exact ⟨h, fun h0 => mul_le_mul_of_nonneg_left h h0⟩

/-- **Footnote 4** (Tirole, p. 214). Under efficient rationing firm 2 would like to buy all of
firm 1's capacity `q̄₁ > 0` at `p₁ < p₂`: it then faces the whole demand and earns
`p₂D(p₂) − p₁q̄₁ − c[D(p₂) − q̄₁]`, strictly more than `(p₂ − c)[D(p₂) − q̄₁]` (linear costs). -/
theorem footnote_5_4 (D : ℝ → ℝ) {c p₁ p₂ qbar : ℝ} (hp : p₁ < p₂) (hq : 0 < qbar) :
    (p₂ - c) * (D p₂ - qbar) < p₂ * D p₂ - p₁ * qbar - c * (D p₂ - qbar) := by
  nlinarith

/-! ### §5.3.2 Price competition with decreasing returns (pp. 214-215) -/

/-- Sales of firm `i` in the price game with decreasing returns and efficient rationing
(Tirole, §5.3.2). Each firm supplies at most its competitive supply `Sᵢ(pᵢ)`. The low-price firm
sells `min{D(pᵢ), Sᵢ(pᵢ)}`; the high-price firm sells `min{D̃ᵢ(pᵢ), Sᵢ(pᵢ)}` where `D̃ᵢ` is the
efficient residual demand left by its rival's sales; at a tie firm `i` sells
`min{Sᵢ(p), max{D(p)/2, D(p) − min{D(p), Sⱼ(p)}}}` (as MWG's `capSales`). -/
noncomputable def drSales (D Si Sj : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a < b then min (D a) (Si a)
  else if b < a then min (effResid D (min (D b) (Sj b)) a) (Si a)
  else min (Si a) (max (D a / 2) (D a - min (D a) (Sj a)))

/-- Firm `i`'s profit `pᵢqᵢ − Cᵢ(qᵢ)` in the price game with decreasing returns. -/
noncomputable def drProfit (D C Si Sj : ℝ → ℝ) (a b : ℝ) : ℝ :=
  a * drSales D Si Sj a b - C (drSales D Si Sj a b)

/-- **The competitive price** (Tirole, §5.3.2, p. 214): `S₁(p*) + S₂(p*) = D(p*)`, i.e.
`p* = C₁'(q₁) = C₂'(q₂)` with the market clearing. -/
def IsCompPrice (D S₁ S₂ : ℝ → ℝ) (p : ℝ) : Prop := S₁ p + S₂ p = D p

theorem drSales_lt {D Si Sj : ℝ → ℝ} {a b : ℝ} (h : a < b) :
    drSales D Si Sj a b = min (D a) (Si a) := by
  unfold drSales; simp only [h, ↓reduceIte]

theorem drSales_gt {D Si Sj : ℝ → ℝ} {a b : ℝ} (h : b < a) :
    drSales D Si Sj a b = min (effResid D (min (D b) (Sj b)) a) (Si a) := by
  unfold drSales; simp only [not_lt.2 h.le, h, ↓reduceIte]

theorem drSales_eq {D Si Sj : ℝ → ℝ} {a : ℝ} :
    drSales D Si Sj a a = min (Si a) (max (D a / 2) (D a - min (D a) (Sj a))) := by
  unfold drSales; simp only [lt_irrefl, ↓reduceIte]

/-- **Footnote 5** (Tirole, p. 214). When the rival charges the competitive price `p*` and sells
`q* = S(p*)`, with `D(p*) = 2q*` and `C'(q*) = p*`, the profit `p[D(p) − q*] − C[D(p) − q*]` from
a price `p ≥ p*` has derivative `D(p*) − q* + {p* − C'[D(p*) − q*]}D'(p*) = q*` at `p = p*`. -/
theorem footnote_5_5 {D C : ℝ → ℝ} {D' ps qs : ℝ} (hD : HasDerivAt D D' ps)
    (h2 : D ps = 2 * qs) (hC : HasDerivAt C ps qs) :
    HasDerivAt (fun p => p * (D p - qs) - C (D p - qs)) qs ps := by
  have hR : HasDerivAt (fun p => D p - qs) D' ps := hD.sub_const qs
  have hC' : HasDerivAt C ps (D ps - qs) := by rw [h2]; convert hC using 2; ring
  have hCR : HasDerivAt (fun p => C (D p - qs)) (ps * D') ps := hC'.comp ps hR
  convert ((hasDerivAt_id' ps).mul hR).sub hCR using 1
  rw [h2]
  ring

open Filter Topology in
/-- A function with a positive right derivative at `x` is eventually larger to the right. -/
theorem rr_eventually_gt {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivWithinAt f d (Set.Ici x) x)
    (hd : 0 < d) : ∀ᶠ p in 𝓝[>] x, f x < f p := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
    (hf.mono Set.Ioi_subset_Ici_self)
  filter_upwards [h.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with p hp hpx
  have hpx : x < p := hpx
  rw [slope_def_field] at hp
  have := (div_pos_iff_of_pos_right (sub_pos.2 hpx)).1 hp
  linarith

open Filter Topology in
/-- **Claim** (Tirole, §5.3.2, p. 214). Symmetric firms with increasing marginal cost and efficient
rationing: at the competitive price `p*` (`2S(p*) = D(p*)`, `q* = S(p*) > 0`, `C'(q*) = p*`,
demand nonincreasing and differentiable at `p*`, supply nondecreasing), `p₁ = p₂ = p*` is not a
Nash equilibrium: some `p > p*` earns more against `p*` (footnote 5). -/
theorem claim_5_3_f {D C S : ℝ → ℝ} {D' ps : ℝ} (hanti : Antitone D) (hD : HasDerivAt D D' ps)
    (hS : Monotone S) (hcp : IsCompPrice D S S ps) (hq : 0 < S ps) (hC : HasDerivAt C ps (S ps)) :
    ¬ IsNashPair (drProfit D C S S) (drProfit D C S S) ps ps := by
  intro hne
  set qs := S ps with hqs
  have h2 : D ps = 2 * qs := by rw [← hcp]; ring
  have hf := rr_eventually_gt (footnote_5_5 hD h2 hC).hasDerivWithinAt hq
  have hev : ∀ᶠ p in 𝓝[>] ps, qs < D p :=
    nhdsWithin_le_nhds (hD.continuousAt.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨p, ⟨hfp, hDp⟩, hpp⟩ := ((hf.and hev).and self_mem_nhdsWithin).exists
  have hpp : ps < p := hpp
  have hmin : min (D ps) (S ps) = qs := by rw [h2]; exact min_eq_right (by linarith)
  have hsp : drSales D S S p ps = D p - qs := by
    rw [drSales_gt hpp, hmin]
    unfold effResid
    rw [max_eq_left (by linarith)]
    exact min_eq_left (by linarith [hanti hpp.le, hS hpp.le])
  have hss : drSales D S S ps ps = qs := by
    rw [drSales_eq, h2, ← hqs, min_eq_right (by linarith : qs ≤ 2 * qs)]
    rw [max_eq_left (by linarith)]
    exact min_eq_left (by linarith)
  have hdev := hne.1 p
  unfold drProfit at hdev
  rw [hsp, hss] at hdev
  have hfp' : ps * (D ps - qs) - C (D ps - qs) < p * (D p - qs) - C (D p - qs) := hfp
  rw [h2, show 2 * qs - qs = qs by ring] at hfp'
  linarith

/-- **Footnote 5, general rationing** (Tirole, p. 214). For any rationing rule giving a residual
demand `D̃(p, p*)` with `D̃(p*, p*) = q*` that is right-differentiable at `p = p*`, and
`C'(q*) = p*`,
the profit `pD̃(p, p*) − C(D̃(p, p*))` has right derivative `q* > 0` at `p*`, so it is locally
increasing in one's own price: some `p > p*` earns strictly more. -/
theorem footnote_5_5_b {R C : ℝ → ℝ} {R' ps qs : ℝ}
    (hR : HasDerivWithinAt R R' (Set.Ici ps) ps) (hR0 : R ps = qs) (hC : HasDerivAt C ps qs)
    (hq : 0 < qs) :
    HasDerivWithinAt (fun p => p * R p - C (R p)) qs (Set.Ici ps) ps ∧
      ∃ p, ps < p ∧ ps * R ps - C (R ps) < p * R p - C (R p) := by
  have hC' : HasDerivAt C ps (R ps) := by rw [hR0]; exact hC
  have hCR : HasDerivWithinAt (fun p => C (R p)) (ps * R') (Set.Ici ps) ps :=
    hC'.comp_hasDerivWithinAt ps hR
  have hf : HasDerivWithinAt (fun p => p * R p - C (R p)) qs (Set.Ici ps) ps := by
    convert (((hasDerivAt_id' ps).hasDerivWithinAt).mul hR).sub hCR using 1
    rw [hR0]
    ring
  refine ⟨hf, ?_⟩
  obtain ⟨p, hp, hpp⟩ := ((rr_eventually_gt hf hq).and self_mem_nhdsWithin).exists
  exact ⟨p, hpp, hp⟩

/-- A firm whose sales are its competitive supply at both prices gains from a higher price. -/
theorem rr_supply_gain {C S : ℝ → ℝ} (hcs : IsCompSupply C S) {a a' : ℝ} (ha : a < a')
    (hpos : 0 < S a) : a * S a - C (S a) < a' * S a' - C (S a') := by
  have h := (hcs a').2 (S a) (hcs a).1
  nlinarith

/-- **Footnote 7** (Tirole, p. 215), the pure-strategy intuition. Symmetric firms, efficient
rationing, competitive price `p*` (`2S(p*) = D(p*)`), nonincreasing demand, nondecreasing
competitive supply. If firm `i` charges the lowest price `pᵢ ≤ pⱼ` and `pᵢ < p*`, with
`S(pᵢ) > 0`, it sells its competitive supply (it is a local monopolist on that range) and gains by
raising its price slightly; for `pᵢ = pⱼ < p*` this is the reasoning of footnote 5. -/
theorem footnote_5_7 {D C S : ℝ → ℝ} {ps : ℝ} (hanti : Antitone D) (hcs : IsCompSupply C S)
    (hS : Monotone S) (hcp : IsCompPrice D S S ps) {a b : ℝ} (hab : a ≤ b) (has : a < ps)
    (hpos : 0 < S a) : ∃ a', drProfit D C S S a b < drProfit D C S S a' b := by
  have hq0 : 0 ≤ S ps := (hcs ps).1
  have h2 : D ps = 2 * S ps := by rw [← hcp]; ring
  have hSa : S a ≤ S ps := hS has.le
  have hDa : D ps ≤ D a := hanti has.le
  rcases lt_or_eq_of_le hab with hlt | heq
  · -- firm `i` strictly undercuts: raise the price within `(a, min b p*)`
    set a' := (a + min b ps) / 2 with ha'
    have hm : a < min b ps := lt_min hlt has
    have h1 : a < a' := by rw [ha']; linarith
    have h2' : a' < b := by rw [ha']; linarith [min_le_left b ps]
    have h3 : a' < ps := by rw [ha']; linarith [min_le_right b ps]
    refine ⟨a', ?_⟩
    have hs : drSales D S S a b = S a := by
      rw [drSales_lt hlt]; exact min_eq_right (by linarith)
    have hs' : drSales D S S a' b = S a' := by
      rw [drSales_lt h2']; exact min_eq_right (by linarith [hS h3.le, hanti h3.le])
    unfold drProfit
    rw [hs, hs']
    exact rr_supply_gain hcs h1 hpos
  · -- a tie below `p*`
    subst heq
    set a' := (a + ps) / 2 with ha'
    have h1 : a < a' := by rw [ha']; linarith
    have h3 : a' < ps := by rw [ha']; linarith
    refine ⟨a', ?_⟩
    have hmin : min (D a) (S a) = S a := min_eq_right (by linarith)
    have hs : drSales D S S a a = S a := by
      rw [drSales_eq, hmin, max_eq_right (by linarith)]
      exact min_eq_left (by linarith)
    have hs' : drSales D S S a' a = S a' := by
      rw [drSales_gt h1, hmin]
      unfold effResid
      have : S a' ≤ D a' - S a := by linarith [hS h3.le, hanti h3.le]
      rw [max_eq_left (by linarith [(hcs a').1])]
      exact min_eq_right this
    unfold drProfit
    rw [hs, hs']
    exact rr_supply_gain hcs h1 hpos

/-- **Claim** (Tirole, §5.3.2, p. 215), pure-strategy version: "both firms' prices exceed the
competitive price". Under the hypotheses of `claim_5_3_f` and footnote 7, in any pure-strategy
Nash equilibrium `(p₁, p₂)` in which both firms' competitive supplies at their prices are positive,
`p₁ ≥ p*` and `p₂ ≥ p*`, and the prices are not both equal to `p*`. -/
theorem claim_5_3_g {D C S : ℝ → ℝ} {D' ps : ℝ} (hanti : Antitone D) (hD : HasDerivAt D D' ps)
    (hcs : IsCompSupply C S) (hS : Monotone S) (hcp : IsCompPrice D S S ps) (hq : 0 < S ps)
    (hC : HasDerivAt C ps (S ps)) {p₁ p₂ : ℝ}
    (hne : IsNashPair (drProfit D C S S) (drProfit D C S S) p₁ p₂) (h1 : 0 < S p₁)
    (h2 : 0 < S p₂) : ps ≤ p₁ ∧ ps ≤ p₂ ∧ ¬ (p₁ = ps ∧ p₂ = ps) := by
  have low : ∀ a b, IsNashPair (drProfit D C S S) (drProfit D C S S) a b → 0 < S a →
      a ≤ b → ps ≤ a := by
    intro a b h ha hab
    by_contra hlt
    push Not at hlt
    obtain ⟨a', ha'⟩ := footnote_5_7 hanti hcs hS hcp hab hlt ha
    linarith [h.1 a']
  have hswap : IsNashPair (drProfit D C S S) (drProfit D C S S) p₂ p₁ := ⟨hne.2, hne.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total p₁ p₂ with h | h
    · exact low p₁ p₂ hne h1 h
    · linarith [low p₂ p₁ hswap h2 h]
  · rcases le_total p₁ p₂ with h | h
    · linarith [low p₁ p₂ hne h1 h]
    · exact low p₂ p₁ hswap h2 h
  · rintro ⟨rfl, rfl⟩
    exact claim_5_3_f hanti hD hS hcp hq hC hne

/-! ### Mixed strategies: no mass below the competitive price (p. 215) -/

/-- Below the competitive price a firm sells exactly its competitive supply, whatever its
rival's price (symmetric firms, efficient rationing). -/
theorem rr_sales_below {D S : ℝ → ℝ} {ps a b : ℝ} (hanti : Antitone D) (hS : Monotone S)
    (hS0 : ∀ p, 0 ≤ S p) (hcp : IsCompPrice D S S ps) (has : a < ps) :
    drSales D S S a b = S a := by
  have hSa : S a ≤ S ps := hS has.le
  have hDa : D ps ≤ D a := hanti has.le
  have h2 : D ps = 2 * S ps := by rw [← hcp]; ring
  have hps := hS0 ps
  rcases lt_trichotomy a b with h | rfl | h
  · rw [drSales_lt h]; exact min_eq_right (by linarith)
  · rw [drSales_eq, min_eq_right (by linarith : S a ≤ D a), max_eq_right (by linarith)]
    exact min_eq_left (by linarith)
  · rw [drSales_gt h]
    have hSb : S b ≤ S a := hS h.le
    have hm : min (D b) (S b) ≤ S b := min_le_right _ _
    unfold effResid
    refine min_eq_right ((le_max_left _ _).trans' ?_)
    linarith

open MeasureTheory in
/-- Against any mixed strategy `μ` of the rival, a price `a < p*` with `S(a) > 0` earns the
competitive profit `aS(a) − C(S(a))`, and the price `(a + p*)/2` earns strictly more: prices below
the competitive price are strictly dominated. -/
theorem rr_below_dominated {D C S : ℝ → ℝ} {ps a : ℝ} (hanti : Antitone D)
    (hcs : IsCompSupply C S) (hS : Monotone S) (hcp : IsCompPrice D S S ps) (has : a < ps)
    (hpos : 0 < S a) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ b, drProfit D C S S a b ∂μ < ∫ b, drProfit D C S S ((a + ps) / 2) b ∂μ := by
  have hS0 : ∀ p, 0 ≤ S p := fun p => (hcs p).1
  have e : ∀ x, x < ps → ∫ b, drProfit D C S S x b ∂μ = x * S x - C (S x) := fun x hx => by
    have : (fun b => drProfit D C S S x b) = fun _ => x * S x - C (S x) := by
      funext b; unfold drProfit; rw [rr_sales_below hanti hS hS0 hcp hx]
    rw [this, integral_const, probReal_univ, one_smul]
  rw [e a has, e _ (by linarith)]
  exact rr_supply_gain hcs (by linarith) hpos

open MeasureTheory in
/-- **Claim** (Tirole, §5.3.2, p. 215), mixed-strategy version of "both firms' prices exceed the
competitive price" (the existence of the mixed equilibrium is cited, not formalised). Symmetric
firms with competitive supply `S` (nondecreasing), nonincreasing demand, efficient rationing,
competitive price `p*`. If firm 1's mixed strategy `μ₁` is a best response to any mixed
strategy `μ₂` of firm 2 (no price earns more than `V₁`, almost every price drawn earns `V₁`),
then `μ₁` puts no mass on prices below `p*` at which its competitive supply is positive. -/
theorem claim_5_3_g_mixed {D C S : ℝ → ℝ} {ps : ℝ} (hanti : Antitone D)
    (hcs : IsCompSupply C S) (hS : Monotone S) (hcp : IsCompPrice D S S ps)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₂] {V₁ : ℝ}
    (hle : ∀ a, ∫ b, drProfit D C S S a b ∂μ₂ ≤ V₁)
    (hae : ∀ᵐ a ∂μ₁, ∫ b, drProfit D C S S a b ∂μ₂ = V₁) :
    μ₁ {a | a < ps ∧ 0 < S a} = 0 := by
  refine measure_mono_null (fun a ha => ?_) (ae_iff.1 hae)
  have h := rr_below_dominated hanti hcs hS hcp ha.1 ha.2 μ₂
  intro heq
  have := hle ((a + ps) / 2)
  linarith

/-! ### A concrete instance -/

/-- The hypotheses of `claim_5_3_f`, footnote 7 and `claim_5_3_g` hold for `D(p) = 3 − p`,
`C(q) = q²/2` (so `S(p) = max{p, 0}`): the competitive price is `p* = 1`, `q* = 1`, and `(1, 1)`
is not a Nash equilibrium. -/
theorem rr_quad_instance :
    Antitone (fun p : ℝ => 3 - p) ∧ HasDerivAt (fun p : ℝ => 3 - p) (-1) 1 ∧
      IsCompPrice (fun p => 3 - p) rrQuadSupply rrQuadSupply 1 ∧ 0 < rrQuadSupply 1 ∧
      HasDerivAt rrQuadCost 1 (rrQuadSupply 1) ∧
      ¬ IsNashPair (drProfit (fun p => 3 - p) rrQuadCost rrQuadSupply rrQuadSupply)
        (drProfit (fun p => 3 - p) rrQuadCost rrQuadSupply rrQuadSupply) 1 1 := by
  have hanti : Antitone (fun p : ℝ => 3 - p) := fun a b h => by simp only; linarith
  have hD : HasDerivAt (fun p : ℝ => 3 - p) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_sub 3
  have h1 : rrQuadSupply 1 = 1 := by unfold rrQuadSupply; norm_num
  have hcp : IsCompPrice (fun p => 3 - p) rrQuadSupply rrQuadSupply 1 := by
    unfold IsCompPrice; rw [h1]; norm_num
  have hC : HasDerivAt rrQuadCost 1 (rrQuadSupply 1) := by
    rw [h1]; exact rr_quad_convex.2 1
  exact ⟨hanti, hD, hcp, by rw [h1]; norm_num, hC,
    claim_5_3_f hanti hD rr_quad_compSupply.2 hcp (by rw [h1]; norm_num) hC⟩

/-- **Footnote 5, general rationing, instance** (Tirole, p. 214): proportional rationing. With
`D(p) = 3 − p`, `p* = 1`, `q* = 1` and `C(q) = q²/2`, the proportional residual demand
`D(p)(D(p*) − q*)/D(p*) = (3 − p)/2` equals `q*` at `p*` and is differentiable, so a price above
`p*` earns strictly more. -/
theorem footnote_5_5_b_instance :
    propResid (fun p => 3 - p) 1 1 1 = 1 ∧
      ∃ p, 1 < p ∧ 1 * propResid (fun p => 3 - p) 1 1 1 -
        rrQuadCost (propResid (fun p => 3 - p) 1 1 1) <
        p * propResid (fun p => 3 - p) 1 1 p - rrQuadCost (propResid (fun p => 3 - p) 1 1 p) := by
  have hR0 : propResid (fun p => 3 - p) 1 1 1 = 1 := by unfold propResid; norm_num
  have hR : HasDerivWithinAt (propResid (fun p => 3 - p) 1 1) (-1 / 2) (Set.Ici 1) 1 := by
    have h := (((hasDerivAt_id (1 : ℝ)).const_sub 3).mul_const ((3 - 1 - 1) / (3 - 1) : ℝ))
    unfold propResid
    convert h.hasDerivWithinAt using 1
    all_goals norm_num
  have hC : HasDerivAt rrQuadCost 1 1 := rr_quad_convex.2 1
  exact ⟨hR0, (footnote_5_5_b hR hR0 hC one_pos).2⟩

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A capacity-constrained example, two-stage games and the Cournot reduced form

Tirole, *The Theory of Industrial Organization*, §5.3.2.1-§5.3.4, pp. 215-218, Exercise 5.2
(p. 216) and its Answer (p. 234).

The example: demand `D(p) = 1 − p` (MWG's `capDemandEx = max{0, 1 − p}`), capacities `q̄ᵢ`
installed at unit cost `c₀ ∈ [3/4, 1]`, zero marginal cost up to capacity. Under efficient
rationing the price game is MWG's capacity game (`capSales`, `capProfit`, `IsCapNE`, MWG Ch 12),
whose high-price sales are `min{q̄ᵢ, effResid}` (`ce_capSales_gt_eff`).

* `claim_5_3_h`: `max p(1 − p) = 1/4`, gross profit never exceeds `1/4`, and net profit is
  negative for any capacity `q̄ᵢ ≥ 1/3` (whatever the prices), while `q̄ᵢ = 0` earns `0`.
* `claim_5_3_i`: for `q̄₁, q̄₂ ∈ [0, 1/3]`, `p₁ = p₂ = p* = 1 − (q̄₁ + q̄₂)` is an equilibrium (more
  generally whenever `2q̄ᵢ + q̄ⱼ ≤ 1`); `claim_5_3_i_unique`: it is the only one when both
  capacities are positive; `claim_5_3_i_zero_capacity`: with a zero capacity it is not unique;
  `claim_5_3_i_cournot`: above `p*` the profit is the Cournot profit `(1 − q − q̄ⱼ)q`.
* `eq_5_2`, `eq_5_3`: the reduced-form profits, gross and net of investment;
  `ce_eqm_payoff`: every equilibrium of every price subgame with capacities in `[0, 1/3]` yields
  the gross profit (5.2) (the exact Cournot reduced form).
* `exercise_5_2_i`, `exercise_5_2_ii` (proportional rationing, `propCapSales`): for capacities
  below `1/4` (more generally `q̄₁ + q̄₂ ≤ 1/2`), `(p*, p*)` is an equilibrium with gross profit
  `q̄ᵢ(1 − q̄ᵢ − q̄ⱼ)`; `exercise_5_2_needs_small`: at `q̄₁ = q̄₂ = 1/3` it is not.
* `claim_5_3_j`: larger capacities: no pure-strategy equilibrium if `q̄₁ > (1 − q̄₂)/2 > 0`,
  `q̄₂ > 0` (from MWG's Exercise 12.C.11(b)); `(0, 0)` is an equilibrium if both capacities cover
  demand at the competitive price `0`.
* `claim_5_3_m`: an exact Cournot reduced form implies the Cournot outcome in the two-stage game
  (built on `claim_introII_b`); `claim_5_3_k`: in the example (capacities in `[0, 1/3]`) the
  subgame-perfect equilibria of the two-stage game have the Cournot capacities `(1 − c₀)/3` and,
  for `c₀ < 1`, the Cournot price `(1 + 2c₀)/3`; such an equilibrium exists.
* `claim_5_3_n`: the cross-partial `P' + P''q̄ᵢ` of the Cournot profit, negative for decreasing
  concave inverse demand (strategic substitutes).
* `claim_5_3_o`: the Hotelling reduced form `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/(2t)`, from the
  equilibrium of MWG's linear city with costs (`exercise_12_C_17`); `claim_5_3_p`,
  `claim_5_3_p_invest`: `∂²Πⁱ/∂cᵢ∂cⱼ = −1/(9t) < 0` and `∂²Πⁱ/∂Iᵢ∂Iⱼ < 0`.

Departures: uniqueness of `(p*, p*)` needs positive capacities; the two-stage game of
`claim_5_3_k` restricts capacities to `[0, 1/3]`, justified by `claim_5_3_h` (larger capacities
are strictly dominated by `0` whatever the prices); the Hotelling model is MWG's linear city
(linear transport cost, firms at the ends, unit mass); the Kreps-Scheinkman theorem is proved in
a later module.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower

/-! ### The example (p. 215) -/

theorem ce_D_of_le {p : ℝ} (h : p ≤ 1) : capDemandEx p = 1 - p := max_eq_right (by linarith)

theorem ce_D_of_ge {p : ℝ} (h : 1 ≤ p) : capDemandEx p = 0 := max_eq_left (by linarith)

/-- Bridge: in MWG's capacity game the high-price firm sells `min{q̄ᵢ, D̃ᵢ(pᵢ)}`, where `D̃ᵢ` is
Tirole's efficient-rationing residual demand. -/
theorem ce_capSales_gt_eff {x : ℝ → ℝ} {qi qj a b : ℝ} (h : b < a) :
    capSales x qi qj a b = min qi (effResid x qj a) :=
  capSales_gt h

/-- Sales never exceed capacity or demand. -/
theorem ce_sales_le {qi qj a b : ℝ} (hj : 0 ≤ qj) :
    capSales capDemandEx qi qj a b ≤ min qi (capDemandEx a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [capSales_lt h]
  · rw [capSales_eq]
    exact min_le_min le_rfl (max_le (by linarith [capDemandEx_nonneg a]) (by linarith))
  · rw [capSales_gt h]
    exact min_le_min le_rfl (max_le (by linarith) (capDemandEx_nonneg a))

/-- A firm without capacity sells nothing. -/
theorem ce_sales_zero {qj a b : ℝ} (hj : 0 ≤ qj) : capSales capDemandEx 0 qj a b = 0 :=
  le_antisymm ((ce_sales_le hj).trans (min_le_left _ _)) (capSales_nonneg capDemandEx_nonneg le_rfl)

/-- Gross profit is bounded by any `M` bounding `p s` over feasible sales `0 ≤ s ≤ q̄ᵢ, D(p)`. -/
theorem ce_profit_le {qi qj a b M : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj)
    (hM : ∀ s, 0 ≤ s → s ≤ qi → s ≤ capDemandEx a → a * s ≤ M) :
    capProfit capDemandEx 0 qi qj a b ≤ M := by
  unfold capProfit
  rw [sub_zero]
  have h := ce_sales_le (qi := qi) (a := a) (b := b) hj
  exact hM _ (capSales_nonneg capDemandEx_nonneg hi) (h.trans (min_le_left _ _))
    (h.trans (min_le_right _ _))

/-- The monopoly bound: gross profit is at most `1/4`. -/
theorem ce_profit_le_quarter {qi qj a b : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) :
    capProfit capDemandEx 0 qi qj a b ≤ 1 / 4 := by
  refine ce_profit_le hi hj fun s hs0 _ hsD => ?_
  rcases le_total a 0 with ha | ha
  · nlinarith
  rcases le_total 1 a with h1 | h1
  · rw [ce_D_of_ge h1] at hsD
    have : s = 0 := le_antisymm hsD hs0
    rw [this]; norm_num
  · rw [ce_D_of_le h1] at hsD
    nlinarith [mul_le_mul_of_nonneg_left hsD ha, sq_nonneg (a - 1 / 2)]

/-- The capacity-constrained monopoly bound: with `q̄ᵢ ≤ 1/2`, gross profit is at most
`(1 − q̄ᵢ)q̄ᵢ`. -/
theorem ce_profit_le_cournot {qi qj a b : ℝ} (hi : 0 ≤ qi) (hi' : qi ≤ 1 / 2) (hj : 0 ≤ qj) :
    capProfit capDemandEx 0 qi qj a b ≤ (1 - qi) * qi := by
  refine ce_profit_le hi hj fun s hs0 hsq hsD => ?_
  rcases le_total a 0 with ha | ha
  · nlinarith
  rcases le_total a (1 - qi) with hu | hu
  · nlinarith [mul_le_mul_of_nonneg_left hsq ha]
  rcases le_total 1 a with h1 | h1
  · rw [ce_D_of_ge h1] at hsD
    have : s = 0 := le_antisymm hsD hs0
    rw [this]; nlinarith
  · rw [ce_D_of_le h1] at hsD
    nlinarith [mul_le_mul_of_nonneg_left hsD ha,
      mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ a - qi)]

/-- **Claim** (Tirole, §5.3.2.1, p. 215). `max_p p(1 − p) = 1/4`; a firm's gross profit in the
price game never exceeds this monopoly profit; with `c₀ ≥ 3/4` its net profit is strictly negative
for any capacity `q̄ᵢ ≥ 1/3` whatever the prices, whereas `q̄ᵢ = 0` earns `0`: firms do not invest
more than `1/3`. -/
theorem claim_5_3_h :
    IsGreatest (Set.range fun p : ℝ => p * (1 - p)) (1 / 4) ∧
      (∀ qi qj a b : ℝ, 0 ≤ qi → 0 ≤ qj → capProfit capDemandEx 0 qi qj a b ≤ 1 / 4) ∧
      ∀ c₀ qi qj a b : ℝ, 3 / 4 ≤ c₀ → 1 / 3 ≤ qi → 0 ≤ qj →
        capProfit capDemandEx 0 qi qj a b - c₀ * qi < 0 ∧
          capProfit capDemandEx 0 0 qj a b - c₀ * 0 = 0 := by
  refine ⟨⟨⟨1 / 2, by norm_num⟩, ?_⟩, fun qi qj a b hi hj => ce_profit_le_quarter hi hj,
    fun c₀ qi qj a b hc hi hj => ⟨?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    nlinarith [sq_nonneg (p - 1 / 2)]
  · have hs0 : 0 ≤ capSales capDemandEx qi qj a b :=
      capSales_nonneg capDemandEx_nonneg (by linarith)
    have hsle := ce_sales_le (qi := qi) (a := a) (b := b) hj
    have hsq := hsle.trans (min_le_left _ _)
    have hsD := hsle.trans (min_le_right _ _)
    unfold capProfit
    rw [sub_zero]
    set s := capSales capDemandEx qi qj a b
    have h : a * s < 3 / 4 * qi := by
      rcases le_or_gt a 0 with ha | ha
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hs0]
      rcases lt_or_ge a (3 / 4) with h34 | h34
      · nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
      rcases le_total 1 a with h1 | h1
      · rw [ce_D_of_ge h1] at hsD
        have : s = 0 := le_antisymm hsD hs0
        rw [this]; nlinarith
      · rw [ce_D_of_le h1] at hsD
        nlinarith [mul_le_mul_of_nonneg_left hsD ha.le,
          mul_nonneg (show (0 : ℝ) ≤ a - 3 / 4 by linarith) (show (0 : ℝ) ≤ a - 1 / 4 by linarith)]
    nlinarith
  · unfold capProfit
    rw [ce_sales_zero hj]
    ring

/-- At `p* = 1 − (q̄ᵢ + q̄ⱼ)` a firm sells its whole capacity, whatever its rival charges. -/
theorem ce_guarantee {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (b : ℝ) :
    capSales capDemandEx qi qj (1 - (qi + qj)) b = qi := by
  have hD : capDemandEx (1 - (qi + qj)) = qi + qj := by
    rw [ce_D_of_le (by linarith)]; ring
  rcases lt_trichotomy (1 - (qi + qj)) b with hb | rfl | hb
  · rw [capSales_lt hb, hD]; exact min_eq_left (by linarith)
  · rw [capSales_eq, hD]; exact min_eq_left (le_max_of_le_right (by linarith))
  · rw [capSales_gt hb, hD, max_eq_left (by linarith)]; exact min_eq_left (by linarith)

/-- **Equation (5.2)** (Tirole, p. 215). At `p₁ = p₂ = p* = 1 − (q̄ᵢ + q̄ⱼ)` both firms dump their
capacities and firm `i`'s gross profit is `Πⁱᵍ(q̄ᵢ, q̄ⱼ) = [1 − (q̄ᵢ + q̄ⱼ)]q̄ᵢ`. -/
theorem eq_5_2 {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) :
    capProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) = (1 - (qi + qj)) * qi := by
  unfold capProfit
  rw [ce_guarantee hi hj, sub_zero]

/-- **Equation (5.3)** (Tirole, p. 216). Net of the investment cost `c₀q̄ᵢ`, the reduced-form
profit is `Πⁱⁿ(q̄ᵢ, q̄ⱼ) = {[1 − (q̄ᵢ + q̄ⱼ)] − c₀}q̄ᵢ`: the exact Cournot reduced form. -/
theorem eq_5_3 {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (c₀ : ℝ) :
    capProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) - c₀ * qi =
      ((1 - (qi + qj)) - c₀) * qi := by
  rw [eq_5_2 hi hj]; ring

/-- Firm `i` cannot gain by deviating from `p*` when `2q̄ᵢ + q̄ⱼ ≤ 1`. -/
theorem ce_side {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (h : 2 * qi + qj ≤ 1) (p : ℝ) :
    capProfit capDemandEx 0 qi qj p (1 - (qi + qj)) ≤
      capProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) := by
  rw [eq_5_2 hi hj]
  have hs0 : 0 ≤ capSales capDemandEx qi qj p (1 - (qi + qj)) :=
    capSales_nonneg capDemandEx_nonneg hi
  have hsle := ce_sales_le (qi := qi) (a := p) (b := 1 - (qi + qj)) hj
  unfold capProfit
  rw [sub_zero]
  set s := capSales capDemandEx qi qj p (1 - (qi + qj)) with hs
  have hsq : s ≤ qi := hsle.trans (min_le_left _ _)
  have hP0 : 0 ≤ (1 - (qi + qj)) * qi := mul_nonneg (by linarith) hi
  rcases le_or_gt p (1 - (qi + qj)) with hp | hp
  · rcases le_total 0 p with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hs0]
  · have hgt : s ≤ max (capDemandEx p - qj) 0 := by
      rw [hs, capSales_gt hp]; exact min_le_right _ _
    rcases le_total 1 p with h1 | h1
    · rw [ce_D_of_ge h1] at hgt
      have : s = 0 := le_antisymm (hgt.trans (max_le (by linarith) le_rfl)) hs0
      rw [this, mul_zero]; exact hP0
    · rw [ce_D_of_le h1] at hgt
      rcases le_total (1 - p - qj) 0 with hu | hu
      · have : s = 0 := le_antisymm (hgt.trans (max_le hu le_rfl)) hs0
        rw [this, mul_zero]; exact hP0
      · rw [max_eq_left hu] at hgt
        have hp0 : 0 ≤ p := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hgt hp0,
          mul_nonneg (show 0 ≤ qi - (1 - p - qj) by linarith) (show 0 ≤ p - qi by linarith)]

/-- `(p*, p*)` is an equilibrium of the capacity game whenever `2q̄₁ + q̄₂ ≤ 1` and
`q̄₁ + 2q̄₂ ≤ 1`. -/
theorem ce_eqm {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h2 : 0 ≤ q₂) (h12 : 2 * q₁ + q₂ ≤ 1)
    (h21 : q₁ + 2 * q₂ ≤ 1) :
    IsCapNE capDemandEx 0 q₁ q₂ (1 - (q₁ + q₂)) (1 - (q₁ + q₂)) := by
  refine ⟨ce_side h1 h2 h12, fun p => ?_⟩
  have := ce_side h2 h1 (by linarith) p
  rwa [add_comm q₂ q₁] at this

/-- **Claim** (Tirole, §5.3.2.1, p. 215). If `q̄₁, q̄₂ ∈ [0, 1/3]`, both firms charging
`p* = 1 − (q̄₁ + q̄₂)` is a Nash equilibrium of the price game with efficient rationing, in which
each firm earns (5.2). -/
theorem claim_5_3_i {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ ≤ 1 / 3) (h2 : 0 ≤ q₂) (h2' : q₂ ≤ 1 / 3) :
    IsNashPair (capProfit capDemandEx 0 q₁ q₂) (capProfit capDemandEx 0 q₂ q₁)
      (1 - (q₁ + q₂)) (1 - (q₁ + q₂)) :=
  ce_eqm h1 h2 (by linarith) (by linarith)

/-- **Claim** (Tirole, §5.3.2.1, p. 215: "This equilibrium is unique"). With positive capacities
and `q̄₁ + q̄₂ < 1`, every Nash equilibrium of the price game has `p₁ = p₂ = p*`. -/
theorem claim_5_3_i_unique {q₁ q₂ p₁ p₂ : ℝ} (h1 : 0 < q₁) (h2 : 0 < q₂) (hQ : q₁ + q₂ < 1)
    (hne : IsCapNE capDemandEx 0 q₁ q₂ p₁ p₂) :
    p₁ = 1 - (q₁ + q₂) ∧ p₂ = 1 - (q₁ + q₂) := by
  have hg : capProfit capDemandEx 0 q₁ q₂ (1 - (q₁ + q₂)) p₂ = (1 - (q₁ + q₂)) * q₁ := by
    unfold capProfit; rw [ce_guarantee h1.le h2.le, sub_zero]
  have hpos : 0 < capProfit capDemandEx 0 q₁ q₂ p₁ p₂ := by
    have := hne.1 (1 - (q₁ + q₂))
    rw [hg] at this
    nlinarith [mul_pos (sub_pos.2 hQ) h1]
  obtain ⟨h12, hx⟩ := capNE_eq capDemandEx_cont capDemandEx_nonneg capDemandEx_anti h1 h2 hne hpos
  have e : 1 - p₁ = q₁ + q₂ := by
    unfold capDemandEx at hx
    rcases le_total 0 (1 - p₁) with h | h
    · rw [max_eq_right h] at hx; exact hx
    · rw [max_eq_left h] at hx; linarith
  exact ⟨by linarith, by rw [← h12]; linarith⟩

/-- A firm whose rival has no capacity earns, in any best response, the capacity-constrained
monopoly profit `(1 − q̄ᵢ)q̄ᵢ` (for `q̄ᵢ ≤ 1/2`). -/
theorem ce_payoff_alone {qi a b : ℝ} (hi : 0 ≤ qi) (hi' : qi ≤ 1 / 2)
    (hbr : ∀ p, capProfit capDemandEx 0 qi 0 p a ≤ capProfit capDemandEx 0 qi 0 b a) :
    capProfit capDemandEx 0 qi 0 b a = (1 - qi) * qi := by
  refine le_antisymm (ce_profit_le_cournot hi hi' le_rfl) ?_
  have h := hbr (1 - (qi + 0))
  unfold capProfit at h ⊢
  rw [ce_guarantee hi le_rfl, add_zero] at h
  linarith

/-- **Claim, correction** (Tirole, §5.3.2.1, p. 215): uniqueness fails when a capacity is zero.
With `q̄₁ = 0`, `q̄₂ = 1/3`, the prices `p₁ = 0`, `p₂ = 2/3 = p*` form an equilibrium (firm 1's
price is arbitrary), different from `p₁ = p₂ = p*`. -/
theorem claim_5_3_i_zero_capacity :
    IsCapNE capDemandEx 0 0 (1 / 3) 0 (2 / 3) ∧ (0 : ℝ) ≠ 1 - (0 + 1 / 3) := by
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, by norm_num⟩
  · unfold capProfit
    rw [ce_sales_zero (by norm_num), ce_sales_zero (by norm_num)]
    norm_num
  · have hv : capProfit capDemandEx 0 (1 / 3) 0 (2 / 3) 0 = 2 / 9 := by
      unfold capProfit
      rw [capSales_gt (by norm_num), ce_D_of_le (by norm_num)]
      norm_num
    rw [hv]
    have := ce_profit_le_cournot (qi := 1 / 3) (qj := 0) (a := p) (b := 0) (by norm_num)
      (by norm_num) le_rfl
    linarith

/-- **Claim** (Tirole, §5.3.2.1, p. 215): the Cournot profit. For a price `p` between `p*` and
`1 − q̄ⱼ`, when the rival charges `p*`, firm `i` sells `q = 1 − p − q̄ⱼ ∈ [0, q̄ᵢ)` and earns
`p(1 − p − q̄ⱼ) = (1 − q − q̄ⱼ)q`. This is concave in `q` with derivative `1 − 2q − q̄ⱼ`, which at
`q = q̄ᵢ` is `1 − 2q̄ᵢ − q̄ⱼ ≥ 0` for `q̄ᵢ, q̄ⱼ ≤ 1/3` (`> 0` below `1/3`). -/
theorem claim_5_3_i_cournot {qi qj p : ℝ} (hj : 0 ≤ qj)
    (hp : 1 - (qi + qj) < p) (hp' : p ≤ 1 - qj) :
    capProfit capDemandEx 0 qi qj p (1 - (qi + qj)) = (1 - (1 - p - qj) - qj) * (1 - p - qj) ∧
      0 ≤ 1 - p - qj ∧ 1 - p - qj < qi ∧
      HasDerivAt (fun q => (1 - q - qj) * q) (1 - 2 * qi - qj) qi ∧
      (qi ≤ 1 / 3 → qj ≤ 1 / 3 → 0 ≤ 1 - 2 * qi - qj) ∧
      (qi < 1 / 3 → qj < 1 / 3 → 0 < 1 - 2 * qi - qj) := by
  refine ⟨?_, by linarith, by linarith, ?_, fun h1 h2 => by linarith, fun h1 h2 => by linarith⟩
  · unfold capProfit
    rw [capSales_gt hp, ce_D_of_le (by linarith), max_eq_left (by linarith),
      min_eq_right (by linarith)]
    ring
  · have h := ((hasDerivAt_id' qi).const_sub (1 - qj) |>.mul (hasDerivAt_id' qi))
    convert h using 1
    · funext q; simp only [Pi.mul_apply]; ring
    · ring

/-! ### Exercise 5.2: proportional rationing (pp. 216, 234) -/

/-- Sales in the capacity game under **proportional rationing** (Tirole, Exercise 5.2): as
`capSales`, except that the high-price firm faces the proportional residual demand
`D(pᵢ)(D(pⱼ) − sⱼ)/D(pⱼ)` left by its rival's sales `sⱼ = min{q̄ⱼ, D(pⱼ)}`. -/
noncomputable def propCapSales (x : ℝ → ℝ) (qi qj a b : ℝ) : ℝ :=
  if a < b then min qi (x a)
  else if b < a then min qi (propResid x b (min qj (x b)) a)
  else min qi (max (x a / 2) (x a - qj))

/-- The profit `(pᵢ − c)sᵢ` under proportional rationing. -/
noncomputable def propCapProfit (x : ℝ → ℝ) (c qi qj a b : ℝ) : ℝ :=
  (a - c) * propCapSales x qi qj a b

theorem propCapSales_lt {x : ℝ → ℝ} {qi qj a b : ℝ} (h : a < b) :
    propCapSales x qi qj a b = min qi (x a) := by
  unfold propCapSales; simp only [h, ↓reduceIte]

theorem propCapSales_gt {x : ℝ → ℝ} {qi qj a b : ℝ} (h : b < a) :
    propCapSales x qi qj a b = min qi (propResid x b (min qj (x b)) a) := by
  unfold propCapSales; simp only [not_lt.2 h.le, h, ↓reduceIte]

theorem propCapSales_eq {x : ℝ → ℝ} {qi qj a : ℝ} :
    propCapSales x qi qj a a = min qi (max (x a / 2) (x a - qj)) := by
  unfold propCapSales; simp only [lt_irrefl, ↓reduceIte]

/-- **Exercise 5.2, gross profit** (Tirole, p. 216): under proportional rationing, at
`p₁ = p₂ = p* = 1 − (q̄₁ + q̄₂)` firm `i` sells its capacity and earns
`Πⁱᵍ(q̄ᵢ, q̄ⱼ) = q̄ᵢ(1 − q̄ᵢ − q̄ⱼ)`. -/
theorem exercise_5_2_ii {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) :
    propCapProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) = qi * (1 - qi - qj) := by
  unfold propCapProfit
  rw [propCapSales_eq, ce_D_of_le (by linarith), min_eq_left (le_max_of_le_right (by linarith))]
  ring

/-- Firm `i` cannot gain by deviating from `p*` under proportional rationing when
`q̄ᵢ + q̄ⱼ ≤ 1/2` (so `p* ≥ 1/2`). -/
theorem exercise_5_2_side {qi qj : ℝ} (hi : 0 ≤ qi) (hj : 0 ≤ qj) (h : qi + qj ≤ 1 / 2) (p : ℝ) :
    propCapProfit capDemandEx 0 qi qj p (1 - (qi + qj)) ≤
      propCapProfit capDemandEx 0 qi qj (1 - (qi + qj)) (1 - (qi + qj)) := by
  rw [exercise_5_2_ii hi hj]
  unfold propCapProfit
  rw [sub_zero]
  have hP0 : 0 ≤ qi * (1 - qi - qj) := mul_nonneg hi (by linarith)
  rcases lt_trichotomy p (1 - (qi + qj)) with hp | hp | hp
  · rw [propCapSales_lt hp]
    have hs0 : 0 ≤ min qi (capDemandEx p) := le_min hi (capDemandEx_nonneg p)
    have hsq : min qi (capDemandEx p) ≤ qi := min_le_left _ _
    rcases le_total 0 p with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_left hsq h0]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hs0]
  · rw [hp, propCapSales_eq, ce_D_of_le (by linarith),
      min_eq_left (le_max_of_le_right (by linarith))]
    linarith
  · rw [propCapSales_gt hp]
    have hD : capDemandEx (1 - (qi + qj)) = qi + qj := by rw [ce_D_of_le (by linarith)]; ring
    have hp0 : 0 < p := by linarith
    have hle : min qi (propResid capDemandEx (1 - (qi + qj))
        (min qj (capDemandEx (1 - (qi + qj)))) p) ≤ capDemandEx p * (qi / (qi + qj)) := by
      refine (min_le_right _ _).trans (le_of_eq ?_)
      unfold propResid
      rw [hD, min_eq_left (by linarith)]
      ring_nf
    have hr : 0 ≤ qi / (qi + qj) := div_nonneg hi (by linarith)
    refine (mul_le_mul_of_nonneg_left hle hp0.le).trans ?_
    rcases le_total 1 p with h1 | h1
    · rw [ce_D_of_ge h1]; nlinarith
    · rw [ce_D_of_le h1]
      rcases eq_or_lt_of_le (add_nonneg hi hj) with hQ | hQ
      · rw [← hQ, div_zero]; nlinarith
      · have hrQ : qi / (qi + qj) * (qi + qj) = qi := div_mul_cancel₀ qi hQ.ne'
        have hpp : p * (1 - p) ≤ (1 - (qi + qj)) * (qi + qj) := by
          nlinarith [mul_nonneg (show 0 ≤ p - (1 - (qi + qj)) by linarith)
            (show 0 ≤ p + (1 - (qi + qj)) - 1 by linarith)]
        nlinarith [mul_le_mul_of_nonneg_right hpp hr]

/-- **Exercise 5.2** (Tirole, p. 216, Answer p. 234). Demand `1 − p`, zero marginal cost up to
capacity, proportional rationing, capacities `q̄₁, q̄₂ < 1/4`: both firms charging
`p* = 1 − (q̄₁ + q̄₂)` is a Nash equilibrium of the price game. -/
theorem exercise_5_2_i {q₁ q₂ : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ < 1 / 4) (h2 : 0 ≤ q₂)
    (h2' : q₂ < 1 / 4) :
    IsNashPair (propCapProfit capDemandEx 0 q₁ q₂) (propCapProfit capDemandEx 0 q₂ q₁)
      (1 - (q₁ + q₂)) (1 - (q₁ + q₂)) := by
  refine ⟨exercise_5_2_side h1 h2 (by linarith), fun p => ?_⟩
  have := exercise_5_2_side h2 h1 (by linarith) p
  rwa [add_comm q₂ q₁] at this

/-- Exercise 5.2 needs small capacities: under proportional rationing with
`q̄₁ = q̄₂ = 1/3`, `(p*, p*) = (1/3, 1/3)` is not an equilibrium (firm 1 earns `1/8 > 1/9` at
`p = 1/2`), whereas under efficient rationing it is (`claim_5_3_i`). -/
theorem exercise_5_2_needs_small :
    ¬ IsNashPair (propCapProfit capDemandEx 0 (1 / 3) (1 / 3))
      (propCapProfit capDemandEx 0 (1 / 3) (1 / 3)) (1 / 3) (1 / 3) := by
  intro h
  have hd := h.1 (1 / 2)
  unfold propCapProfit at hd
  rw [propCapSales_gt (by norm_num), propCapSales_eq] at hd
  unfold propResid at hd
  rw [ce_D_of_le (by norm_num), ce_D_of_le (by norm_num)] at hd
  norm_num at hd

/-! ### Larger capacities (p. 216) -/

/-- **Claim** (Tirole, §5.3.2.1, p. 216), in the example: for larger capacities there is no
pure-strategy equilibrium, unless capacities allow each firm to supply the whole demand at the
competitive price. If `q̄₂ > 0` and `q̄₁ > (1 − q̄₂)/2 > 0` (firm 1's capacity exceeds its Cournot
best response) there is no pure-strategy equilibrium (MWG, Exercise 12.C.11(b)); if
`q̄₁, q̄₂ ≥ D(0) = 1`, the Bertrand prices `p₁ = p₂ = 0` form an equilibrium. -/
theorem claim_5_3_j :
    (∀ q₁ q₂ : ℝ, 0 < q₂ → q₂ < 1 → (1 - q₂) / 2 < q₁ →
      ¬ ∃ p₁ p₂, IsCapNE capDemandEx 0 q₁ q₂ p₁ p₂) ∧
    ∀ q₁ q₂ : ℝ, 1 ≤ q₁ → 1 ≤ q₂ → IsCapNE capDemandEx 0 q₁ q₂ 0 0 := by
  refine ⟨fun q₁ q₂ h2 h2' h1 => ?_, fun q₁ q₂ h1 h2 => ?_⟩
  · have hbr : IsCournotBRc (fun Q => 1 - Q) 0 q₂ ((1 - q₂) / 2) :=
      ⟨by linarith, fun y _ => by nlinarith [sq_nonneg (y - (1 - q₂) / 2)]⟩
    exact exercise_12_C_11b capDemandEx_cont capDemandEx_nonneg capDemandEx_anti
      capDemandEx_concave capDemandEx_inv (by linarith) h2
      (Or.inl ⟨(1 - q₂) / 2, hbr, by linarith, h1⟩)
  · have side : ∀ qi qj : ℝ, 1 ≤ qi → 1 ≤ qj → ∀ p,
        capProfit capDemandEx 0 qi qj p 0 ≤ capProfit capDemandEx 0 qi qj 0 0 := by
      intro qi qj hi hj p
      have h0 : capProfit capDemandEx 0 qi qj 0 0 = 0 := by unfold capProfit; ring
      rw [h0]
      unfold capProfit
      rcases le_or_gt p 0 with hp | hp
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (capSales_nonneg capDemandEx_nonneg (by linarith))
      · rw [capSales_gt hp]
        have hD : capDemandEx p ≤ 1 := max_le (by norm_num) (by linarith)
        rw [max_eq_right (by linarith), min_eq_right (by linarith), mul_zero]
    exact ⟨side q₁ q₂ h1 h2, side q₂ q₁ h2 h1⟩

/-! ### §5.3.3-§5.3.4 Two-stage games and the Cournot reduced form (pp. 216-217) -/

/-- **Claim** (Tirole, §5.3.4, p. 217): the exact Cournot reduced form implies the Cournot
outcome in the two-stage game. Suppose every equilibrium of every second-stage (price) subgame
`h = (x₁, x₂)` gives the firms the Cournot payoffs `K₁(x₁, x₂)`, `K₂(x₂, x₁)` (an exact Cournot
reduced form). Then a profile is a subgame-perfect equilibrium of the two-stage game iff it
induces an equilibrium in every price subgame and the capacities `(x₁, x₂)` are a Cournot
equilibrium (a Nash equilibrium of the game with payoffs `K₁`, `K₂`). -/
theorem claim_5_3_m {X₁ X₂ A₁ A₂ : Type*} (U₁ : X₁ × X₂ → A₁ → A₂ → ℝ)
    (U₂ : X₁ × X₂ → A₂ → A₁ → ℝ) (K₁ : X₁ → X₂ → ℝ) (K₂ : X₂ → X₁ → ℝ)
    (hred : ∀ h a b, IsNashPair (U₁ h) (U₂ h) a b → U₁ h a b = K₁ h.1 h.2 ∧ U₂ h b a = K₂ h.2 h.1)
    (x₁ : X₁) (x₂ : X₂) (s₁ : X₁ × X₂ → A₁) (s₂ : X₁ × X₂ → A₂) :
    IsTwoStageSPE U₁ U₂ x₁ x₂ s₁ s₂ ↔
      (∀ h, IsNashPair (U₁ h) (U₂ h) (s₁ h) (s₂ h)) ∧ IsNashPair K₁ K₂ x₁ x₂ := by
  rw [claim_introII_b]
  refine and_congr_right fun hs => ?_
  have e1 : (fun y z => U₁ (y, z) (s₁ (y, z)) (s₂ (y, z))) = K₁ :=
    funext fun y => funext fun z => (hred (y, z) _ _ (hs (y, z))).1
  have e2 : (fun z y => U₂ (y, z) (s₂ (y, z)) (s₁ (y, z))) = K₂ :=
    funext fun z => funext fun y => (hred (y, z) _ _ (hs (y, z))).2
  rw [e1, e2]

/-- Capacities in `[0, 1/3]`, the relevant range by `claim_5_3_h`. -/
abbrev CapSet : Type := {q : ℝ // 0 ≤ q ∧ q ≤ 1 / 3}

/-- Firm 1's payoff in the two-stage game of the example: gross profit of the price game minus
the investment cost `c₀q̄₁`. -/
noncomputable def ceU₁ (c₀ : ℝ) (h : CapSet × CapSet) (a b : ℝ) : ℝ :=
  capProfit capDemandEx 0 h.1.1 h.2.1 a b - c₀ * h.1.1

/-- Firm 2's payoff in the two-stage game of the example (own price first). -/
noncomputable def ceU₂ (c₀ : ℝ) (h : CapSet × CapSet) (a b : ℝ) : ℝ :=
  capProfit capDemandEx 0 h.2.1 h.1.1 a b - c₀ * h.2.1

/-- The Cournot profit (5.3) with inverse demand `1 − Q` and unit cost `c₀`. -/
def ceK (c₀ : ℝ) (x y : CapSet) : ℝ := (1 - (x.1 + y.1) - c₀) * x.1

/-- The second-stage policy `p* = 1 − (q̄₁ + q̄₂)`. -/
def cePolicy (h : CapSet × CapSet) : ℝ := 1 - (h.1.1 + h.2.1)

/-- **Exact Cournot reduced form** in the example (Tirole, pp. 215-216): with capacities in
`[0, 1/3]`, every Nash equilibrium of the price subgame gives each firm the gross profit (5.2),
`[1 − (q̄₁ + q̄₂)]q̄ᵢ`. -/
theorem ce_eqm_payoff {q₁ q₂ a b : ℝ} (h1 : 0 ≤ q₁) (h1' : q₁ ≤ 1 / 3) (h2 : 0 ≤ q₂)
    (h2' : q₂ ≤ 1 / 3) (hne : IsCapNE capDemandEx 0 q₁ q₂ a b) :
    capProfit capDemandEx 0 q₁ q₂ a b = (1 - (q₁ + q₂)) * q₁ ∧
      capProfit capDemandEx 0 q₂ q₁ b a = (1 - (q₁ + q₂)) * q₂ := by
  have zero : ∀ qj c d : ℝ, 0 ≤ qj → capProfit capDemandEx 0 0 qj c d = 0 := fun qj c d hj => by
    unfold capProfit; rw [ce_sales_zero hj, mul_zero]
  rcases eq_or_lt_of_le h1 with e1 | p1
  · subst e1
    refine ⟨by rw [zero q₂ a b h2]; ring, ?_⟩
    rw [ce_payoff_alone h2 (by linarith) hne.2]
    ring
  rcases eq_or_lt_of_le h2 with e2 | p2
  · subst e2
    refine ⟨?_, by rw [zero q₁ b a h1]; ring⟩
    rw [ce_payoff_alone h1 (by linarith) hne.1]
    ring
  obtain ⟨ha, hb⟩ := claim_5_3_i_unique p1 p2 (by linarith) hne
  subst ha hb
  refine ⟨eq_5_2 h1 h2, ?_⟩
  rw [add_comm q₁ q₂]
  exact eq_5_2 h2 h1

/-- The best response in the Cournot game of the example (capacities in `[0, 1/3]`, cost
`c₀ ∈ [3/4, 1]`): `x = max{(1 − c₀ − y)/2, 0}`. -/
theorem ce_br {c₀ x y : ℝ} (hc : 3 / 4 ≤ c₀) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hbr : ∀ z, 0 ≤ z → z ≤ 1 / 3 → (1 - (z + y) - c₀) * z ≤ (1 - (x + y) - c₀) * x) :
    x = max ((1 - c₀ - y) / 2) 0 := by
  rcases le_total 0 (1 - c₀ - y) with h | h
  · rw [max_eq_left (by linarith)]
    have hd := hbr ((1 - c₀ - y) / 2) (by linarith) (by linarith)
    have hsq : (x - (1 - c₀ - y) / 2) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    linarith
  · rw [max_eq_right (by linarith)]
    have hd := hbr 0 le_rfl (by norm_num)
    have : x ≤ 0 := by nlinarith
    linarith

/-- The Cournot game of the example has the unique equilibrium `q̄₁ = q̄₂ = (1 − c₀)/3`. -/
theorem ce_cournot_nash {c₀ : ℝ} (hc : 3 / 4 ≤ c₀) (hc1 : c₀ ≤ 1) (x y : CapSet) :
    IsNashPair (ceK c₀) (ceK c₀) x y ↔ x.1 = (1 - c₀) / 3 ∧ y.1 = (1 - c₀) / 3 := by
  constructor
  · rintro ⟨h1, h2⟩
    have bx := ce_br hc y.2.1 x.2.1 fun z hz hz' => h1 ⟨z, hz, hz'⟩
    have by' := ce_br hc x.2.1 y.2.1 fun z hz hz' => by
      have := h2 ⟨z, hz, hz'⟩
      unfold ceK at this
      simp only at this
      linarith
    rcases le_total 0 (1 - c₀ - y.1) with hy | hy <;>
      rcases le_total 0 (1 - c₀ - x.1) with hx | hx
    · rw [max_eq_left (by linarith)] at bx by'
      constructor <;> linarith
    · rw [max_eq_left (by linarith)] at bx
      rw [max_eq_right (by linarith)] at by'
      constructor <;> linarith
    · rw [max_eq_right (by linarith)] at bx
      rw [max_eq_left (by linarith)] at by'
      constructor <;> linarith
    · rw [max_eq_right (by linarith)] at bx by'
      constructor <;> linarith
  · rintro ⟨hx, hy⟩
    refine ⟨fun z => ?_, fun z => ?_⟩
    · unfold ceK; rw [hx, hy]; nlinarith [sq_nonneg (z.1 - (1 - c₀) / 3)]
    · unfold ceK; rw [hx, hy]; nlinarith [sq_nonneg (z.1 - (1 - c₀) / 3)]

/-- The exact Cournot reduced form of the two-stage game of the example, in the form used by
`claim_5_3_m`. -/
theorem ce_hred (c₀ : ℝ) (h : CapSet × CapSet) (a b : ℝ)
    (hne : IsNashPair (ceU₁ c₀ h) (ceU₂ c₀ h) a b) :
    ceU₁ c₀ h a b = ceK c₀ h.1 h.2 ∧ ceU₂ c₀ h b a = ceK c₀ h.2 h.1 := by
  have hcap : IsCapNE capDemandEx 0 h.1.1 h.2.1 a b :=
    ⟨fun p => by have := hne.1 p; unfold ceU₁ at this; linarith,
      fun p => by have := hne.2 p; unfold ceU₂ at this; linarith⟩
  obtain ⟨e1, e2⟩ := ce_eqm_payoff h.1.2.1 h.1.2.2 h.2.2.1 h.2.2.2 hcap
  unfold ceU₁ ceU₂ ceK
  rw [e1, e2]
  constructor <;> ring

/-- The policy `p*` is a Nash equilibrium of every price subgame with capacities in `[0, 1/3]`. -/
theorem ce_policy_nash (c₀ : ℝ) (h : CapSet × CapSet) :
    IsNashPair (ceU₁ c₀ h) (ceU₂ c₀ h) (cePolicy h) (cePolicy h) := by
  have hne := claim_5_3_i h.1.2.1 h.1.2.2 h.2.2.1 h.2.2.2
  refine ⟨fun p => ?_, fun p => ?_⟩
  · unfold ceU₁ cePolicy; linarith [hne.1 p]
  · unfold ceU₂ cePolicy; linarith [hne.2 p]

/-- **Claim** (Tirole, §5.3.3, p. 216): in the example the two-stage game (capacities, observed,
then prices) is equivalent to the one-stage Cournot game. With capacities in `[0, 1/3]` and
`c₀ ∈ [3/4, 1]`: every subgame-perfect equilibrium has the Cournot capacities
`q̄₁ = q̄₂ = (1 − c₀)/3`; the profile with these capacities and second-stage prices `p*` is
subgame perfect; and for `c₀ < 1` every subgame-perfect equilibrium charges the Cournot price
`p = P(q̄₁ + q̄₂) = (1 + 2c₀)/3`. -/
theorem claim_5_3_k {c₀ : ℝ} (hc : 3 / 4 ≤ c₀) (hc1 : c₀ ≤ 1) :
    (∀ (x₁ x₂ : CapSet) (s₁ s₂ : CapSet × CapSet → ℝ),
      IsTwoStageSPE (ceU₁ c₀) (ceU₂ c₀) x₁ x₂ s₁ s₂ →
        x₁.1 = (1 - c₀) / 3 ∧ x₂.1 = (1 - c₀) / 3) ∧
    IsTwoStageSPE (ceU₁ c₀) (ceU₂ c₀) ⟨(1 - c₀) / 3, by constructor <;> linarith⟩
      ⟨(1 - c₀) / 3, by constructor <;> linarith⟩ cePolicy cePolicy ∧
    (c₀ < 1 → ∀ (x₁ x₂ : CapSet) (s₁ s₂ : CapSet × CapSet → ℝ),
      IsTwoStageSPE (ceU₁ c₀) (ceU₂ c₀) x₁ x₂ s₁ s₂ →
        s₁ (x₁, x₂) = (1 + 2 * c₀) / 3 ∧ s₂ (x₁, x₂) = (1 + 2 * c₀) / 3) := by
  have hm := claim_5_3_m (ceU₁ c₀) (ceU₂ c₀) (ceK c₀) (ceK c₀) (ce_hred c₀)
  refine ⟨fun x₁ x₂ s₁ s₂ h => ?_, ?_, fun hlt x₁ x₂ s₁ s₂ h => ?_⟩
  · exact (ce_cournot_nash hc hc1 x₁ x₂).1 ((hm x₁ x₂ s₁ s₂).1 h).2
  · exact (hm _ _ _ _).2 ⟨ce_policy_nash c₀, (ce_cournot_nash hc hc1 _ _).2 ⟨rfl, rfl⟩⟩
  · obtain ⟨hs, hn⟩ := (hm x₁ x₂ s₁ s₂).1 h
    obtain ⟨e1, e2⟩ := (ce_cournot_nash hc hc1 x₁ x₂).1 hn
    have hne := hs (x₁, x₂)
    have hcap : IsCapNE capDemandEx 0 x₁.1 x₂.1 (s₁ (x₁, x₂)) (s₂ (x₁, x₂)) :=
      ⟨fun p => by have := hne.1 p; unfold ceU₁ at this; linarith,
        fun p => by have := hne.2 p; unfold ceU₂ at this; linarith⟩
    obtain ⟨p1, p2⟩ := claim_5_3_i_unique (by rw [e1]; linarith) (by rw [e2]; linarith)
      (by rw [e1, e2]; linarith) hcap
    rw [p1, p2, e1, e2]
    constructor <;> ring

/-! ### §5.3.4 Strategic substitutes and the Hotelling reduced form (p. 218) -/

/-- **Claim** (Tirole, §5.3.4, p. 218). For the Cournot profit `Πⁱ = [P(q̄ᵢ + q̄ⱼ) − c]q̄ᵢ`, the
marginal profit is `P'q̄ᵢ + P − c` and the cross-partial derivative is
`∂²Πⁱ/∂q̄ᵢ∂q̄ⱼ = P' + P''q̄ᵢ`; it is negative (strategic substitutes) when `P' < 0`, `P'' ≤ 0`
(concave inverse demand) and `q̄ᵢ ≥ 0`. -/
theorem claim_5_3_n {P P' P'' : ℝ → ℝ} (c : ℝ) (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (qi qj : ℝ) :
    HasDerivAt (fun x => (P (x + qj) - c) * x) (P' (qi + qj) * qi + (P (qi + qj) - c)) qi ∧
      HasDerivAt (fun y => P' (qi + y) * qi + (P (qi + y) - c))
        (P' (qi + qj) + P'' (qi + qj) * qi) qj ∧
      (P' (qi + qj) < 0 → P'' (qi + qj) ≤ 0 → 0 ≤ qi →
        P' (qi + qj) + P'' (qi + qj) * qi < 0) := by
  have hx : HasDerivAt (fun x => x + qj) 1 qi := (hasDerivAt_id' qi).add_const qj
  have hy : HasDerivAt (fun y => qi + y) 1 qj := (hasDerivAt_id' qj).const_add qi
  refine ⟨?_, ?_, fun h1 h2 h3 => by nlinarith⟩
  · have h := (((hP (qi + qj)).comp qi hx).sub_const c).mul (hasDerivAt_id' qi)
    exact h.congr_deriv (by simp only [Function.comp_apply]; ring)
  · have h := (((hP' (qi + qj)).comp qj hy).mul_const qi).add
      (((hP (qi + qj)).comp qj hy).sub_const c)
    exact h.congr_deriv (by ring)

/-- `claim_5_3_n` applies to linear inverse demand `P(Q) = 1 − Q`: `P' = −1`, `P'' = 0`, and the
quantities are strategic substitutes. -/
theorem claim_5_3_n_instance :
    (∀ Q : ℝ, HasDerivAt (fun Q => 1 - Q) (-1) Q) ∧ (∀ Q : ℝ, HasDerivAt (fun _ => (-1 : ℝ)) 0 Q) ∧
      StrategicSubstitutes (fun qi qj : ℝ =>
        (fun _ : ℝ => (-1 : ℝ)) (qi + qj) + (fun _ : ℝ => (0 : ℝ)) (qi + qj) * qi) := by
  refine ⟨fun Q => ?_, fun Q => hasDerivAt_const Q _, fun a b => by norm_num⟩
  simpa using (hasDerivAt_id' Q).const_sub 1

/-- Tirole's reduced-form Hotelling profit `Πⁱ(cᵢ, cⱼ) = (t + (cⱼ − cᵢ)/3)²/(2t)` (p. 218). -/
noncomputable def hotReduced (t ci cj : ℝ) : ℝ := (t + (cj - ci) / 3) ^ 2 / (2 * t)

theorem ce_hotelling_ordered {t c₁ c₂ : ℝ} (ht : 0 < t) (h12 : c₁ ≤ c₂) (hlt : c₂ - c₁ < 3 * t) :
    (∀ p₁ p₂, IsNashPair (lcProfit t 1 c₁) (lcProfit t 1 c₂) p₁ p₂ ↔
      p₁ = t + (2 * c₁ + c₂) / 3 ∧ p₂ = t + (2 * c₂ + c₁) / 3) ∧
    lcProfit t 1 c₁ (t + (2 * c₁ + c₂) / 3) (t + (2 * c₂ + c₁) / 3) = hotReduced t c₁ c₂ ∧
    lcProfit t 1 c₂ (t + (2 * c₂ + c₁) / 3) (t + (2 * c₁ + c₂) / 3) = hotReduced t c₂ c₁ := by
  obtain ⟨hiff, -⟩ := (exercise_12_C_17 (M := 1) ht one_pos h12).1 hlt
  obtain ⟨e1, e2, -⟩ := exercise_12_C_17_statics (M := 1) ht one_pos c₁ h12 hlt
  have e : t + (2 * c₂ + c₁) / 3 = t + (c₁ + 2 * c₂) / 3 := by ring
  refine ⟨fun p₁ p₂ => ?_, ?_, ?_⟩
  · change IsLCNash2 t 1 c₁ c₂ p₁ p₂ ↔ _
    rw [hiff p₁ p₂, e]
  · rw [e, e1]; unfold hotReduced; ring
  · rw [e, e2]; unfold hotReduced; ring

/-- **Claim** (Tirole, §5.3.4, p. 218): the Hotelling reduced form. Two firms at the ends of a
linear city of length 1 (unit mass of consumers, transport cost `t` per unit distance) with unit
costs `c₁, c₂`, `|c₂ − c₁| < 3t`. The price game has the unique equilibrium
`pᵢ = t + (2cᵢ + cⱼ)/3`, and firm `i`'s equilibrium profit is `(t + (cⱼ − cᵢ)/3)²/(2t)`. -/
theorem claim_5_3_o {t c₁ c₂ : ℝ} (ht : 0 < t) (hc : |c₂ - c₁| < 3 * t) :
    (∀ p₁ p₂, IsNashPair (lcProfit t 1 c₁) (lcProfit t 1 c₂) p₁ p₂ ↔
      p₁ = t + (2 * c₁ + c₂) / 3 ∧ p₂ = t + (2 * c₂ + c₁) / 3) ∧
    lcProfit t 1 c₁ (t + (2 * c₁ + c₂) / 3) (t + (2 * c₂ + c₁) / 3) = hotReduced t c₁ c₂ ∧
    lcProfit t 1 c₂ (t + (2 * c₂ + c₁) / 3) (t + (2 * c₁ + c₂) / 3) = hotReduced t c₂ c₁ := by
  obtain ⟨hl, hr⟩ := abs_lt.1 hc
  rcases le_total c₁ c₂ with h12 | h21
  · exact ce_hotelling_ordered ht h12 hr
  · obtain ⟨hiff, e1, e2⟩ := ce_hotelling_ordered ht h21 (by linarith)
    refine ⟨fun p₁ p₂ => ?_, e2, e1⟩
    have hs : IsNashPair (lcProfit t 1 c₁) (lcProfit t 1 c₂) p₁ p₂ ↔
        IsNashPair (lcProfit t 1 c₂) (lcProfit t 1 c₁) p₂ p₁ := And.comm
    rw [hs, hiff, and_comm]

/-- **Claim** (Tirole, §5.3.4, p. 218): costs are strategic substitutes in the Hotelling reduced
form. `∂Πⁱ/∂cᵢ = −(t + (cⱼ − cᵢ)/3)/(3t)` and `∂²Πⁱ/∂cᵢ∂cⱼ = −1/(9t) < 0`. -/
theorem claim_5_3_p {t : ℝ} (ht : 0 < t) (ci cj : ℝ) :
    HasDerivAt (fun x => hotReduced t x cj) (-(t + (cj - ci) / 3) / (3 * t)) ci ∧
      HasDerivAt (fun y => -(t + (y - ci) / 3) / (3 * t)) (-1 / (9 * t)) cj ∧
      StrategicSubstitutes (fun _ _ : ℝ => -1 / (9 * t)) := by
  refine ⟨?_, ?_, fun _ _ => div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  · have hg : HasDerivAt (fun x => t + (cj - x) / 3) (-1 / 3) ci := by
      convert (((hasDerivAt_id' ci).const_sub cj).div_const 3).const_add t using 1
    unfold hotReduced
    convert (hg.pow 2).div_const (2 * t) using 1
    field_simp
    ring
  · convert ((((hasDerivAt_id' cj).sub_const ci).div_const 3).const_add t).neg.div_const
      (3 * t) using 1
    field_simp
    ring

/-- **Claim** (Tirole, §5.3.4, p. 218): investments are strategic substitutes. If investment
`Iᵢ` determines the unit cost `cᵢ(Iᵢ)` with `cᵢ' < 0`, the reduced form `Πⁱ(cᵢ(Iᵢ), cⱼ(Iⱼ))` has
`∂Πⁱ/∂Iᵢ = (∂Πⁱ/∂cᵢ)cᵢ'(Iᵢ)` and `∂²Πⁱ/∂Iᵢ∂Iⱼ = −cᵢ'(Iᵢ)cⱼ'(Iⱼ)/(9t) < 0`. -/
theorem claim_5_3_p_invest {t : ℝ} (ht : 0 < t) {cI cJ : ℝ → ℝ} {I J dI dJ : ℝ}
    (hI : HasDerivAt cI dI I) (hJ : HasDerivAt cJ dJ J) (hdI : dI < 0) (hdJ : dJ < 0) :
    HasDerivAt (fun x => hotReduced t (cI x) (cJ J)) (-(t + (cJ J - cI I) / 3) / (3 * t) * dI) I ∧
      HasDerivAt (fun y => -(t + (cJ y - cI I) / 3) / (3 * t) * dI) (-1 / (9 * t) * dJ * dI) J ∧
      -1 / (9 * t) * dJ * dI < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((claim_5_3_p ht (cI I) (cJ J)).1).comp I hI
  · convert ((((hJ.sub_const (cI I)).div_const 3).const_add t).neg.div_const (3 * t)).mul_const
      dI using 1
    field_simp
    ring
  · have h9 : -1 / (9 * t) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h9 hdJ) hdI

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Traditional Cournot analysis

Tirole, *The Theory of Industrial Organization*, §5.4, pp. 218-221.

Two firms choose quantities `qᵢ ≥ 0` simultaneously. Firm `i` earns the exact Cournot form
`Πⁱ(qᵢ, qⱼ) = qᵢ P(qᵢ + qⱼ) − Cᵢ(qᵢ)` (`courProfit`); `IsCourBR` is a best response among
nonnegative quantities and `IsCourEqm` a Cournot (Nash) equilibrium. Bridges:
`courEqm_iff_genNE` identifies `IsCourEqm` with MWG's `IsCournotGenNE` for two firms,
`courEqm_iff_NE` with MWG's `IsCournotNE` under a common constant marginal cost, and
`courBR_iff_residualMonopoly` identifies a best response with MWG's `IsMonopolyOptimum` on the
residual demand `P(· + qⱼ)`.

* Marginal profit `Πⁱᵢ` (`courMarg`), first-order condition `eq_5_5`, second derivatives
  `eq_5_7`, `eq_5_8` (and jointly `cour_hasFDerivAt_marg`); reaction curve `eq_5_4`;
  `claim_5_4_a`: with strategic substitutes the reaction curve slopes downward.
* `claim_5_4_b`, `footnote_5_14`: the negative externality (industry-optimal first-order
  condition); `claim_5_4_c` (price below the monopoly price; symmetric constant cost via MWG's
  Proposition 12.C.2, and `claim_5_4_c_linear` for the asymmetric linear model);
  `claim_5_4_d`, `claim_5_4_d_symmetric`: aggregate profit below the monopoly profit.
* `claim_5_4_e`, `claim_5_4_f`: marginal costs are not equalised (except when `q₁ = q₂`) and
  industry cost is not minimised; `eq_5_6` the Lerner formula, `claim_5_4_g`: positive Lerner
  index and social inefficiency; `claim_5_4_h`: sufficient conditions for concavity and
  strategic substitutes.
* The linear model `P(Q) = 1 − Q`, `Cᵢ = cᵢqᵢ`: reaction functions `claim_5_4_i`, the unique
  Cournot equilibrium and profits `claim_5_4_j`, comparative statics `claim_5_4_k`.
* General comparative statics: `claim_5_4_l` (downward-sloping reaction curves plus the
  stability condition), `footnote_5_15`, `claim_5_4_m` (a higher marginal cost shifts the
  reaction curve down: a monopoly on residual demand, via `TIO.Monopoly.costDiff_strictMonoOn`),
  `figure_5_6`.
* `n` firms: `eq_5_9`, `claim_5_4_n` (Lerner), the symmetric linear model `eq_5_10`-`eq_5_13`
  (MWG's Exercise 12.C.7), `claim_5_4_o` (price, profit and aggregate profit fall with `n`; the
  price tends to `c`).

Departures (see `docs/corrections.md`): the elasticity in (5.6) is printed as `−(P'/P)Q`, which is
its inverse; `eq_5_6` uses `ε = −P/(P'Q)` (TIOMonopoly's `elasticity` of the demand `P⁻¹`) and
`eq_5_6_printed_false` refutes the printed form. The italic claims of p. 219 are proved in the
precise forms stated in the docstrings.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower Filter Topology

/-! ### The model (p. 218) -/

/-- **The exact Cournot form** (Tirole, §5.4, p. 218): `Πⁱ(qᵢ, qⱼ) = qᵢP(qᵢ + qⱼ) − Cᵢ(qᵢ)`. -/
def courProfit (P C : ℝ → ℝ) (qi qj : ℝ) : ℝ := qi * P (qi + qj) - C qi

/-- `qi ≥ 0` is a best response, among nonnegative quantities, to the rival quantity `qj`. -/
def IsCourBR (P C : ℝ → ℝ) (qj qi : ℝ) : Prop :=
  0 ≤ qi ∧ ∀ y, 0 ≤ y → courProfit P C y qj ≤ courProfit P C qi qj

/-- **Cournot equilibrium** (Tirole, §5.4, p. 218): each quantity is a best response to the
other. -/
def IsCourEqm (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) : Prop :=
  IsCourBR P C₁ q₂ q₁ ∧ IsCourBR P C₂ q₁ q₂

/-- The marginal profit `Πⁱᵢ = P(qᵢ + qⱼ) − Cᵢ'(qᵢ) + qᵢP'(qᵢ + qⱼ)` (Tirole, (5.5)). -/
def courMarg (P P' C' : ℝ → ℝ) (qi qj : ℝ) : ℝ := P (qi + qj) - C' qi + qi * P' (qi + qj)

/-- Industry (joint) profit `Π¹ + Π²`. -/
def courIndustry (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) : ℝ :=
  courProfit P C₁ q₁ q₂ + courProfit P C₂ q₂ q₁

/-- Total surplus: gross consumer utility `∫₀^Q P` (TIOMonopoly's `grossUtility`) minus the
production costs. -/
noncomputable def courWelfare (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) : ℝ :=
  TIO.Monopoly.grossUtility P (q₁ + q₂) - C₁ q₁ - C₂ q₂

/-- Bridge to MWG: firm `i`'s best response to `qⱼ` is a monopoly optimum (MWG's
`IsMonopolyOptimum`) on the residual inverse demand `P(· + qⱼ)` (Tirole, p. 220). -/
theorem courBR_iff_residualMonopoly (P C : ℝ → ℝ) (qj qi : ℝ) :
    IsCourBR P C qj qi ↔ IsMonopolyOptimum (fun q => P (q + qj)) C qi := by
  have h : ∀ y, courProfit P C y qj = monopolyProfit (fun q => P (q + qj)) C y := fun y => by
    simp only [courProfit, monopolyProfit]; ring
  simp only [IsCourBR, IsMonopolyOptimum, h]

/-- Bridge to MWG: a Cournot equilibrium of the two-firm exact form is a Nash equilibrium
`IsCournotGenNE` of MWG's Cournot game with cost functions `![C₁, C₂]`. -/
theorem courEqm_iff_genNE (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) :
    IsCourEqm P C₁ C₂ q₁ q₂ ↔ IsCournotGenNE P ![C₁, C₂] ![q₁, q₂] := by
  have e0 : ∀ y, cournotGenProfit P ![C₁, C₂] (Function.update ![q₁, q₂] 0 y) 0 =
      courProfit P C₁ y q₂ := fun y => by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two]; ring
  have e1 : ∀ y, cournotGenProfit P ![C₁, C₂] (Function.update ![q₁, q₂] 1 y) 1 =
      courProfit P C₂ y q₁ := fun y => by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  have f0 : cournotGenProfit P ![C₁, C₂] ![q₁, q₂] 0 = courProfit P C₁ q₁ q₂ := by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two]; ring
  have f1 : cournotGenProfit P ![C₁, C₂] ![q₁, q₂] 1 = courProfit P C₂ q₂ q₁ := by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  constructor
  · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    refine ⟨fun j => by fin_cases j <;> simp [h1, h2], fun j y hy => ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta]; rw [e0, f0]; exact h1' y hy
    · simp only [Fin.mk_one]; rw [e1, f1]; exact h2' y hy
  · rintro ⟨hnn, hbr⟩
    refine ⟨⟨by simpa using hnn 0, fun y hy => ?_⟩, ⟨by simpa using hnn 1, fun y hy => ?_⟩⟩
    · rw [← e0, ← f0]; exact hbr 0 y hy
    · rw [← e1, ← f1]; exact hbr 1 y hy

/-- Bridge to MWG: with a common constant marginal cost `c`, a Cournot equilibrium is MWG's
`IsCournotNE` for two firms. -/
theorem courEqm_iff_NE (P : ℝ → ℝ) (c q₁ q₂ : ℝ) :
    IsCourEqm P (fun z => c * z) (fun z => c * z) q₁ q₂ ↔ IsCournotNE P c ![q₁, q₂] := by
  have e0 : ∀ y, cournotProfit P c (Function.update ![q₁, q₂] 0 y) 0 =
      courProfit P (fun z => c * z) y q₂ := fun y => by
    simp [cournotProfit, courProfit, Fin.sum_univ_two]; ring
  have e1 : ∀ y, cournotProfit P c (Function.update ![q₁, q₂] 1 y) 1 =
      courProfit P (fun z => c * z) y q₁ := fun y => by
    simp [cournotProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  have f0 : cournotProfit P c ![q₁, q₂] 0 = courProfit P (fun z => c * z) q₁ q₂ := by
    simp [cournotProfit, courProfit, Fin.sum_univ_two]; ring
  have f1 : cournotProfit P c ![q₁, q₂] 1 = courProfit P (fun z => c * z) q₂ q₁ := by
    simp [cournotProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  constructor
  · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    refine ⟨fun j => by fin_cases j <;> simp [h1, h2], fun j y hy => ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta]; rw [e0, f0]; exact h1' y hy
    · simp only [Fin.mk_one]; rw [e1, f1]; exact h2' y hy
  · rintro ⟨hnn, hbr⟩
    refine ⟨⟨by simpa using hnn 0, fun y hy => ?_⟩, ⟨by simpa using hnn 1, fun y hy => ?_⟩⟩
    · rw [← e0, ← f0]; exact hbr 0 y hy
    · rw [← e1, ← f1]; exact hbr 1 y hy

/-! ### Derivatives: (5.5), (5.7), (5.8) -/

/-- The derivative of the exact Cournot profit in the own quantity is `courMarg`. -/
theorem cour_hasDerivAt_profit {P P' C C' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ y, HasDerivAt C (C' y) y) (y b : ℝ) :
    HasDerivAt (fun x => courProfit P C x b) (courMarg P P' C' y b) y := by
  have h2 := (hP (y + b)).comp y ((hasDerivAt_id y).add_const b)
  exact (((hasDerivAt_id y).mul h2).sub (hC y)).congr_deriv (by simp [courMarg]; ring)

/-- **Equation (5.7)** (Tirole, §5.4, p. 219): `Πⁱᵢᵢ = 2P' + qᵢP'' − Cᵢ''`. -/
theorem eq_5_7 {P P' P'' C' C'' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC' : ∀ y, HasDerivAt C' (C'' y) y) (y b : ℝ) :
    HasDerivAt (fun x => courMarg P P' C' x b) (2 * P' (y + b) + y * P'' (y + b) - C'' y) y := by
  have hs := (hasDerivAt_id y).add_const b
  have h1 := (hP (y + b)).comp y hs
  have h2 := (hP' (y + b)).comp y hs
  exact ((h1.sub (hC' y)).add ((hasDerivAt_id y).mul h2)).congr_deriv (by simp; ring)

/-- **Equation (5.8)** (Tirole, §5.4, p. 219): `Πⁱᵢⱼ = P' + qᵢP''`. -/
theorem eq_5_8 {P P' P'' C' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (q b : ℝ) :
    HasDerivAt (fun x => courMarg P P' C' q x) (P' (q + b) + q * P'' (q + b)) b := by
  have hs := (hasDerivAt_id b).const_add q
  have h1 := (hP (q + b)).comp b hs
  have h2 := ((hP' (q + b)).comp b hs).const_mul q
  exact ((h1.sub_const (C' q)).add h2).congr_deriv (by simp)

/-- The joint derivative of the marginal profit `Πⁱᵢ(qᵢ, qⱼ)`, with partials (5.7) and (5.8). -/
theorem cour_hasFDerivAt_marg {P P' P'' C' C'' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC' : ∀ y, HasDerivAt C' (C'' y) y) (q b : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => courMarg P P' C' z.1 z.2)
      ((2 * P' (q + b) + q * P'' (q + b) - C'' q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (P' (q + b) + q * P'' (q + b)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, b) := by
  have hs : HasFDerivAt (fun z : ℝ × ℝ => z.1 + z.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (q, b) :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have h1 := (hP (q + b)).comp_hasFDerivAt (q, b) hs
  have h2 := (hC' q).comp_hasFDerivAt (q, b) (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, b)))
  have h3 := (hP' (q + b)).comp_hasFDerivAt (q, b) hs
  have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, b))).mul h3
  refine ((h1.sub h2).add h4).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z => ?_
  simp [smul_eq_mul]
  ring

/-! ### The reaction curve (5.4) and the first-order condition (5.5) (p. 218) -/

/-- **Equation (5.5)** (Tirole, §5.4, p. 218): the first-order condition for the exact Cournot
form. In a Cournot equilibrium a producing firm (`qᵢ > 0`) satisfies
`Πⁱᵢ = P(qᵢ + qⱼ) − Cᵢ'(qᵢ) + qᵢP'(qᵢ + qⱼ) = 0`. -/
theorem eq_5_5 {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) :
    (0 < q₁ → courMarg P P' C₁' q₁ q₂ = 0) ∧ (0 < q₂ → courMarg P P' C₂' q₂ q₁ = 0) := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have hmax : IsLocalMax (fun x => courProfit P C₁ x q₂) q₁ := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact h.1.2 y (le_of_lt hy)
    exact hmax.hasDerivAt_eq_zero (cour_hasDerivAt_profit hP hC₁ q₁ q₂)
  · have hmax : IsLocalMax (fun x => courProfit P C₂ x q₁) q₂ := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact h.2.2 y (le_of_lt hy)
    exact hmax.hasDerivAt_eq_zero (cour_hasDerivAt_profit hP hC₂ q₂ q₁)

/-- **Equation (5.4)** (Tirole, §5.4, p. 218), via `introII_eq_4`. If `Πⁱ` is strictly concave in
`qᵢ` (`Πⁱᵢᵢ = 2P' + qᵢP'' − Cᵢ'' < 0` everywhere) and `Rᵢ` solves `Πⁱᵢ(Rᵢ(qⱼ), qⱼ) = 0`, then
`Rᵢ(qⱼ)` is the unique maximiser of `Πⁱ(·, qⱼ)` over all quantities; when `Rᵢ(qⱼ) ≥ 0` it is the
unique best response among nonnegative quantities. -/
theorem eq_5_4 {P P' P'' C C' C'' R : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC : ∀ y, HasDerivAt C (C' y) y)
    (hC' : ∀ y, HasDerivAt C' (C'' y) y)
    (hconc : ∀ x b, 2 * P' (x + b) + x * P'' (x + b) - C'' x < 0)
    (hR : ∀ b, courMarg P P' C' (R b) b = 0) (b : ℝ) :
    (∀ y, courProfit P C y b ≤ courProfit P C (R b) b) ∧
      (∀ a, (∀ y, courProfit P C y b ≤ courProfit P C a b) → a = R b) ∧
      (0 ≤ R b → IsCourBR P C b (R b) ∧ ∀ a, IsCourBR P C b a → a = R b) := by
  obtain ⟨h1, h2⟩ := introII_eq_4 (P := fun y b => courProfit P C y b)
    (D := fun x b => courMarg P P' C' x b)
    (D₁₁ := fun x b => 2 * P' (x + b) + x * P'' (x + b) - C'' x)
    (fun x b => cour_hasDerivAt_profit hP hC x b) (fun x b => eq_5_7 hP hP' hC' x b) hconc hR b
  refine ⟨h1, h2, fun h0 => ⟨⟨h0, fun y _ => h1 y⟩, fun a ha => h2 a fun y => ?_⟩⟩
  rcases le_total 0 y with hy | hy
  · exact ha.2 y hy
  · exact (h1 y).trans (ha.2 (R b) h0)

/-- **Claim** (Tirole, §5.4, p. 218): if firm `i`'s marginal profit decreases with the rival's
quantity (strategic substitutes, `Πⁱᵢⱼ = P' + qᵢP'' < 0`), the reaction function is downward
sloping. Hypotheses: those of `eq_5_4` and a differentiable reaction function; the proof is
`footnote_introII_4` with the joint derivative `cour_hasFDerivAt_marg`. -/
theorem claim_5_4_a {P P' P'' C' C'' R R' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC' : ∀ y, HasDerivAt C' (C'' y) y)
    (hconc : ∀ x b, 2 * P' (x + b) + x * P'' (x + b) - C'' x < 0)
    (hR4 : ∀ b, courMarg P P' C' (R b) b = 0) (hR : ∀ b, HasDerivAt R (R' b) b)
    (hsub : StrategicSubstitutes fun x b => P' (x + b) + x * P'' (x + b)) : StrictAnti R :=
  (footnote_introII_4 (D := fun x b => courMarg P P' C' x b)
    (D₁₁ := fun x b => 2 * P' (x + b) + x * P'' (x + b) - C'' x)
    (D₁₂ := fun x b => P' (x + b) + x * P'' (x + b)) hR4
    (fun b => cour_hasFDerivAt_marg hP hP' hC' (R b) b) hR hconc).2 hsub

/-- The linear model `P(Q) = 1 − Q`, `C(q) = cq` satisfies every hypothesis of `eq_5_4` and
`claim_5_4_a`, with `R(b) = (1 − b − c)/2`. -/
theorem claim_5_4_a_instance (c : ℝ) :
    (∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q) ∧
    (∀ Q, HasDerivAt (fun _ : ℝ => (-1 : ℝ)) ((fun _ => (0 : ℝ)) Q) Q) ∧
    (∀ y, HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) y) y) ∧
    (∀ y, HasDerivAt (fun _ : ℝ => c) ((fun _ => (0 : ℝ)) y) y) ∧
    (∀ x b : ℝ, 2 * (fun _ => (-1 : ℝ)) (x + b) + x * (fun _ => (0 : ℝ)) (x + b) -
      (fun _ => (0 : ℝ)) x < 0) ∧
    (∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0) ∧
    StrictAnti fun b : ℝ => (1 - b - c) / 2 := by
  have hP : ∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q := fun Q => by
    simpa using (hasDerivAt_id Q).const_sub 1
  have hP' : ∀ Q, HasDerivAt (fun _ : ℝ => (-1 : ℝ)) ((fun _ => (0 : ℝ)) Q) Q :=
    fun Q => hasDerivAt_const Q _
  have hC : ∀ y, HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) y) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul c
  have hC' : ∀ y, HasDerivAt (fun _ : ℝ => c) ((fun _ => (0 : ℝ)) y) y :=
    fun y => hasDerivAt_const y _
  have hconc : ∀ x b : ℝ, 2 * (fun _ => (-1 : ℝ)) (x + b) + x * (fun _ => (0 : ℝ)) (x + b) -
      (fun _ => (0 : ℝ)) x < 0 := fun _ _ => by norm_num
  have hR4 : ∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0 :=
    fun b => by simp only [courMarg]; ring
  refine ⟨hP, hP', hC, hC', hconc, hR4, ?_⟩
  have hR : ∀ b : ℝ, HasDerivAt (fun b : ℝ => (1 - b - c) / 2) ((fun _ => (-1 / 2 : ℝ)) b) b :=
    fun b => by
      have := (((hasDerivAt_id b).const_sub 1).sub_const c).div_const 2
      simpa using this
  exact claim_5_4_a hP hP' hC' hconc hR4 hR fun _ _ => by norm_num

/-! ### The negative externality and its consequences (p. 219) -/

/-- If `f'(x) = d < 0`, then within `δ` to the left of `x` there is a point with a strictly
larger value. -/
theorem cour_exists_left {f : ℝ → ℝ} {d x δ : ℝ} (hf : HasDerivAt f d x) (hd : d < 0)
    (hδ : 0 < δ) : ∃ y, x - δ < y ∧ y < x ∧ f x < f y := by
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds hd)
  have hsub : Set.Iio x ⊆ {x}ᶜ := fun y hy => ne_of_lt hy
  have hl : ∀ᶠ y in 𝓝[<] x, slope f x y < 0 := nhdsWithin_mono x hsub hsl
  obtain ⟨y, hy, hyI⟩ := (hl.and (Ioo_mem_nhdsLT (show x - δ < x by linarith))).exists
  rw [slope_def_field] at hy
  have hneg : y - x < 0 := by linarith [hyI.2]
  have := (div_neg_iff.1 hy)
  refine ⟨y, hyI.1, hyI.2, ?_⟩
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-- If `f'(x) = d > 0`, then within `δ` to the right of `x` there is a point with a strictly
larger value. -/
theorem cour_exists_right {f : ℝ → ℝ} {d x δ : ℝ} (hf : HasDerivAt f d x) (hd : 0 < d)
    (hδ : 0 < δ) : ∃ y, x < y ∧ y < x + δ ∧ f x < f y := by
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
  have hsub : Set.Ioi x ⊆ {x}ᶜ := fun y hy => ne_of_gt hy
  have hl : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y := nhdsWithin_mono x hsub hsl
  obtain ⟨y, hy, hyI⟩ := (hl.and (Ioo_mem_nhdsGT (show x < x + δ by linarith))).exists
  rw [slope_def_field] at hy
  have hpos : 0 < y - x := by linarith [hyI.1]
  refine ⟨y, hyI.1, hyI.2, ?_⟩
  have := (div_pos_iff_of_pos_right hpos).1 hy
  linarith

/-- The derivative of industry profit in firm 1's quantity:
`P(Q) − C₁'(q₁) + (q₁ + q₂)P'(Q)`. -/
theorem cour_hasDerivAt_industry {P P' C₁ C₁' : ℝ → ℝ} (C₂ : ℝ → ℝ)
    (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (y q₂ : ℝ) :
    HasDerivAt (fun x => courIndustry P C₁ C₂ x q₂)
      (P (y + q₂) - C₁' y + (y + q₂) * P' (y + q₂)) y := by
  have h1 := cour_hasDerivAt_profit hP hC₁ y q₂
  have h2 := ((hP (q₂ + y)).comp y ((hasDerivAt_id y).const_add q₂)).const_mul q₂
  refine (h1.add (h2.sub_const (C₂ q₂))).congr_deriv ?_
  simp only [courMarg]
  rw [add_comm q₂ y]
  ring

/-- **Footnote 14** (Tirole, §5.4, p. 219). The industry-optimal first-order condition is (5.5)
with `qᵢP'` replaced by `(qᵢ + qⱼ)P'`: if `q₁ > 0` maximises industry profit `Π¹ + Π²` given `q₂`
(over `q₁ ≥ 0`), then `P(Q) − C₁'(q₁) + (q₁ + q₂)P'(Q) = 0`. -/
theorem footnote_5_14 {P P' C₁ C₁' : ℝ → ℝ} (C₂ : ℝ → ℝ) (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) {q₁ q₂ : ℝ} (hq : 0 < q₁)
    (hopt : ∀ y, 0 ≤ y → courIndustry P C₁ C₂ y q₂ ≤ courIndustry P C₁ C₂ q₁ q₂) :
    P (q₁ + q₂) - C₁' q₁ + (q₁ + q₂) * P' (q₁ + q₂) = 0 := by
  have hmax : IsLocalMax (fun x => courIndustry P C₁ C₂ x q₂) q₁ := by
    filter_upwards [Ioi_mem_nhds hq] with y hy
    exact hopt y (le_of_lt hy)
  exact hmax.hasDerivAt_eq_zero (cour_hasDerivAt_industry C₂ hP hC₁ q₁ q₂)

/-- **Claim** (Tirole, §5.4, p. 219): the negative externality. At a Cournot equilibrium with
`q₁, q₂ > 0` and `P'(Q) < 0`, the derivative of industry profit in `q₁` is `q₂P'(Q) < 0`: firm 1
ignores the effect of its output on its rival's revenue, so it produces more than is optimal
from the industry's point of view; a small reduction of `q₁` strictly raises industry
profit. -/
theorem claim_5_4_b {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hP' : P' (q₁ + q₂) < 0) :
    HasDerivAt (fun x => courIndustry P C₁ C₂ x q₂) (q₂ * P' (q₁ + q₂)) q₁ ∧
      q₂ * P' (q₁ + q₂) < 0 ∧
      ∃ y, 0 < y ∧ y < q₁ ∧ courIndustry P C₁ C₂ q₁ q₂ < courIndustry P C₁ C₂ y q₂ := by
  have h5 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  have hd := cour_hasDerivAt_industry C₂ hP hC₁ q₁ q₂
  have heq : P (q₁ + q₂) - C₁' q₁ + (q₁ + q₂) * P' (q₁ + q₂) = q₂ * P' (q₁ + q₂) := by
    simp only [courMarg] at h5; linarith
  rw [heq] at hd
  have hneg : q₂ * P' (q₁ + q₂) < 0 := mul_neg_of_pos_of_neg hq₂ hP'
  obtain ⟨y, hy1, hy2, hy3⟩ := cour_exists_left hd hneg hq₁
  exact ⟨hd, hneg, y, by linarith, hy2, hy3⟩

/-- **Claim** (Tirole, §5.4, p. 219, italic): the aggregate profit is lower than the monopoly
profit. At a Cournot equilibrium with `q₁, q₂ > 0` and `P'(Q) < 0`, the Cournot industry profit
is strictly below the industry profit of any joint (multi-plant monopoly) optimum `(m₁, m₂)`. -/
theorem claim_5_4_d {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hP' : P' (q₁ + q₂) < 0)
    {m₁ m₂ : ℝ}
    (hm : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → courIndustry P C₁ C₂ y₁ y₂ ≤ courIndustry P C₁ C₂ m₁ m₂) :
    courIndustry P C₁ C₂ q₁ q₂ < courIndustry P C₁ C₂ m₁ m₂ := by
  obtain ⟨-, -, y, hy, -, hlt⟩ := claim_5_4_b hP hC₁ hC₂ h hq₁ hq₂ hP'
  exact hlt.trans_le (hm y q₂ hy.le hq₂.le)

/-- **Claim** (Tirole, §5.4, p. 219, italic), with a common constant marginal cost `c`: the
Cournot industry profit is strictly below the monopoly profit `P(qᵐ)qᵐ − cqᵐ` of any monopoly
optimum `qᵐ` in MWG's sense (`IsMonopolyOptimum`). -/
theorem claim_5_4_d_symmetric {P P' : ℝ → ℝ} {c : ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    {q₁ q₂ : ℝ} (h : IsCourEqm P (fun z => c * z) (fun z => c * z) q₁ q₂) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hP' : P' (q₁ + q₂) < 0) {qm : ℝ}
    (hqm : IsMonopolyOptimum P (fun z => c * z) qm) :
    courIndustry P (fun z => c * z) (fun z => c * z) q₁ q₂ <
      monopolyProfit P (fun z => c * z) qm := by
  have hC : ∀ y, HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) y) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul c
  have hj : ∀ y₁ y₂, courIndustry P (fun z => c * z) (fun z => c * z) y₁ y₂ =
      monopolyProfit P (fun z => c * z) (y₁ + y₂) := fun y₁ y₂ => by
    simp only [courIndustry, courProfit, monopolyProfit]; rw [add_comm y₂ y₁]; ring
  obtain ⟨-, -, y, hy, -, hlt⟩ := claim_5_4_b hP hC hC h hq₁ hq₂ hP'
  simp only [hj] at hlt ⊢
  exact hlt.trans_le (hqm.2 _ (by linarith))

/-- **Claim** (Tirole, §5.4, p. 219, italic): the market price is lower than the monopoly
price. With a common constant marginal cost `c`, `P' < 0` on `[0, ∞)` and `P(0) > c`, the Cournot
price lies strictly between `c` and the monopoly price `P(qᵐ)`, for every monopoly optimum
`qᵐ`. This is MWG's Proposition 12.C.2 (`proposition_12_C_2`), through `courEqm_iff_NE`. -/
theorem claim_5_4_c {P P' : ℝ → ℝ} {c : ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ z, 0 ≤ z → P' z < 0) (hP0 : c < P 0) {q₁ q₂ : ℝ}
    (h : IsCourEqm P (fun z => c * z) (fun z => c * z) q₁ q₂) {qm : ℝ}
    (hqm : IsMonopolyOptimum P (fun z => c * z) qm) :
    c < P (q₁ + q₂) ∧ P (q₁ + q₂) < P qm := by
  have := proposition_12_C_2 (fun z _ => (hP z).hasDerivWithinAt) hP' hP0
    ((courEqm_iff_NE P c q₁ q₂).1 h) hqm
  simpa using this

/-- **Claim** (Tirole, §5.4, p. 219): marginal costs are not equalised. At a Cournot
equilibrium with `q₁, q₂ > 0`, (5.5) gives `C₁'(q₁) − C₂'(q₂) = (q₁ − q₂)P'(Q)`; hence, if
`P'(Q) ≠ 0`, marginal costs are equal iff `q₁ = q₂` (the symmetric case). -/
theorem claim_5_4_e {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    C₁' q₁ - C₂' q₂ = (q₁ - q₂) * P' (q₁ + q₂) ∧
      (P' (q₁ + q₂) ≠ 0 → (C₁' q₁ = C₂' q₂ ↔ q₁ = q₂)) := by
  have h1 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  have h2 := (eq_5_5 hP hC₁ hC₂ h).2 hq₂
  simp only [courMarg] at h1 h2
  rw [add_comm q₂ q₁] at h2
  have key : C₁' q₁ - C₂' q₂ = (q₁ - q₂) * P' (q₁ + q₂) := by linarith
  refine ⟨key, fun hne => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have : (q₁ - q₂) * P' (q₁ + q₂) = 0 := by rw [← key, he, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hne
  · have : (q₁ - q₂) * P' (q₁ + q₂) = 0 := by rw [he, sub_self, zero_mul]
    linarith

/-- **Claim** (Tirole, §5.4, p. 219, italic): the industry's cost of production is not
minimised. At a Cournot equilibrium with `q₁, q₂ > 0`, `q₁ ≠ q₂` and `P'(Q) ≠ 0`, some
reallocation `(q₁ + t, q₂ − t)` of the same total output (with both quantities nonnegative) has a
strictly lower total cost. -/
theorem claim_5_4_f {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hne : q₁ ≠ q₂)
    (hP' : P' (q₁ + q₂) ≠ 0) :
    ∃ t, 0 ≤ q₁ + t ∧ 0 ≤ q₂ - t ∧ C₁ (q₁ + t) + C₂ (q₂ - t) < C₁ q₁ + C₂ q₂ := by
  obtain ⟨key, hiff⟩ := claim_5_4_e hP hC₁ hC₂ h hq₁ hq₂
  have hd0 : C₁' q₁ - C₂' q₂ ≠ 0 := fun h0 => hne ((hiff hP').1 (by linarith))
  set g : ℝ → ℝ := fun t => -(C₁ (q₁ + t) + C₂ (q₂ - t)) with hg
  have hg' : HasDerivAt g (-(C₁' q₁ - C₂' q₂)) 0 := by
    have a1 := (hC₁ (q₁ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add q₁)
    have a2 := (hC₂ (q₂ - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub q₂)
    exact (a1.add a2).neg.congr_deriv (by simp; ring)
  have hδ : 0 < min q₁ q₂ := lt_min hq₁ hq₂
  rcases lt_or_gt_of_ne hd0 with hlt | hgt
  · obtain ⟨t, ht1, ht2, ht3⟩ := cour_exists_right hg' (by linarith) hδ
    have := min_le_left q₁ q₂
    have := min_le_right q₁ q₂
    refine ⟨t, by linarith, by linarith, ?_⟩
    simp only [hg, add_zero, sub_zero] at ht3
    linarith
  · obtain ⟨t, ht1, ht2, ht3⟩ := cour_exists_left hg' (by linarith) hδ
    have := min_le_left q₁ q₂
    have := min_le_right q₁ q₂
    refine ⟨t, by linarith, by linarith, ?_⟩
    simp only [hg, add_zero, sub_zero] at ht3
    linarith

/-! ### The Lerner index (5.6) and inefficiency (p. 219) -/

/-- **Equation (5.6)** (Tirole, §5.4, p. 219), with the elasticity corrected. At a Cournot
equilibrium with `q₁ > 0`, `P(Q) ≠ 0` and `P'(Q) ≠ 0`, the Lerner index
`L₁ = (P − C₁')/P` equals the market share `α₁ = q₁/Q` over the price elasticity of demand
`ε = −P/(P'Q)`, which is TIOMonopoly's `elasticity` of the demand function `P⁻¹` at the price
`P(Q)` (demand slope `1/P'`). -/
theorem eq_5_6 {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hPne : P (q₁ + q₂) ≠ 0)
    (hP' : P' (q₁ + q₂) ≠ 0) :
    (P (q₁ + q₂) - C₁' q₁) / P (q₁ + q₂) =
      (q₁ / (q₁ + q₂)) /
        TIO.Monopoly.elasticity (1 / P' (q₁ + q₂)) (q₁ + q₂) (P (q₁ + q₂)) := by
  have h5 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  simp only [courMarg] at h5
  have hQ : q₁ + q₂ ≠ 0 := by linarith [h.2.1]
  have hfoc : P (q₁ + q₂) - C₁' q₁ = -(q₁ * P' (q₁ + q₂)) := by linarith
  unfold TIO.Monopoly.elasticity
  rw [hfoc]
  field_simp

/-- **Claim** (Tirole, §5.4, p. 219): the Lerner index is positive, so the Cournot equilibrium is
not socially efficient. At a Cournot equilibrium with `q₁ > 0`, `P'(Q) < 0` and `P(Q) > 0`:
`L₁ = (P − C₁')/P > 0`, and a small increase in `q₁` strictly raises total surplus
`∫₀^Q P − C₁(q₁) − C₂(q₂)` (`courWelfare`). -/
theorem claim_5_4_g {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hP' : P' (q₁ + q₂) < 0)
    (hPpos : 0 < P (q₁ + q₂)) :
    0 < (P (q₁ + q₂) - C₁' q₁) / P (q₁ + q₂) ∧
      ∃ y, q₁ < y ∧ courWelfare P C₁ C₂ q₁ q₂ < courWelfare P C₁ C₂ y q₂ := by
  have h5 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  simp only [courMarg] at h5
  have hgap : 0 < P (q₁ + q₂) - C₁' q₁ := by nlinarith [mul_neg_of_pos_of_neg hq₁ hP']
  refine ⟨div_pos hgap hPpos, ?_⟩
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun x => (hP x).continuousAt
  have hG := (hPc.integral_hasStrictDerivAt 0 (q₁ + q₂)).hasDerivAt.comp q₁
    ((hasDerivAt_id q₁).add_const q₂)
  have hW : HasDerivAt (fun x => courWelfare P C₁ C₂ x q₂) (P (q₁ + q₂) - C₁' q₁) q₁ :=
    ((hG.sub (hC₁ q₁)).sub_const (C₂ q₂)).congr_deriv (by simp)
  obtain ⟨y, hy, -, hlt⟩ := cour_exists_right hW hgap one_pos
  exact ⟨y, hy, hlt⟩

/-- **Claim** (Tirole, §5.4, p. 219): sufficient conditions for concavity and strategic
substitutes. If `P' < 0`, `C'' ≥ 0`, `P'' ≤ 0` and `qᵢ ≥ 0`, then `Πⁱᵢᵢ = 2P' + qᵢP'' − Cᵢ'' < 0`;
`P'' ≤ 0` (with `P' < 0`, `qᵢ ≥ 0`) alone gives `Πⁱᵢⱼ = P' + qᵢP'' < 0`. Both hold for linear
demand (`P'' = 0`) and constant returns (`C'' = 0`). -/
theorem claim_5_4_h {P' P'' C'' q : ℝ} (hP' : P' < 0) (hP'' : P'' ≤ 0) (hq : 0 ≤ q) :
    (0 ≤ C'' → 2 * P' + q * P'' - C'' < 0) ∧ P' + q * P'' < 0 ∧
      (2 * (-1 : ℝ) + q * 0 - 0 < 0 ∧ (-1 : ℝ) + q * 0 < 0) := by
  have : q * P'' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hP''
  exact ⟨fun hC => by linarith, by linarith, by norm_num, by norm_num⟩

/-! ### The linear model (pp. 219-220) -/

/-- **Claim** (Tirole, §5.4, p. 219): reaction functions in the linear model `P(Q) = 1 − Q`,
`Cᵢ(qᵢ) = cᵢqᵢ`. For `qⱼ ≥ 0` the unique best response is `max{0, (1 − qⱼ − cᵢ)/2}`, which is
`Rᵢ(qⱼ) = (1 − qⱼ − cᵢ)/2` whenever this is nonnegative. From MWG's `example_12_C_1_br`. -/
theorem claim_5_4_i (c : ℝ) {qj : ℝ} (hqj : 0 ≤ qj) :
    IsCourBR (fun Q => 1 - Q) (fun z => c * z) qj (max 0 ((1 - qj - c) / 2)) ∧
      (∀ y, IsCourBR (fun Q => 1 - Q) (fun z => c * z) qj y → y = max 0 ((1 - qj - c) / 2)) ∧
      (0 ≤ 1 - qj - c → max 0 ((1 - qj - c) / 2) = (1 - qj - c) / 2) := by
  obtain ⟨h0, hu⟩ := example_12_C_1_br (a := 1) (b := 1) (c := c) one_pos hqj
  have e : (1 - c - 1 * qj) / (2 * 1) = (1 - qj - c) / 2 := by ring
  rw [e] at h0 hu
  have hprof : ∀ y, courProfit (fun Q => 1 - Q) (fun z => c * z) y qj =
      (1 - 1 * (y + qj)) * y - c * y := fun y => by simp only [courProfit]; ring
  refine ⟨⟨h0, fun y hy => ?_⟩, fun y hy => ?_, fun h => max_eq_right (by linarith)⟩
  · rw [hprof, hprof]
    by_cases hyeq : y = max 0 ((1 - qj - c) / 2)
    · rw [hyeq]
    · exact (hu y hy hyeq).le
  · by_contra hne
    have h1 := hu y hy.1 hne
    have h2 := hy.2 _ h0
    rw [hprof, hprof] at h2
    linarith

/-- **Claim** (Tirole, §5.4, pp. 219-220): the Cournot equilibrium of the linear model. If
`1 − 2c₁ + c₂ > 0` and `1 − 2c₂ + c₁ > 0` (both firms produce), the unique Cournot equilibrium
is `qᵢ = (1 − 2cᵢ + cⱼ)/3`, with profits `Πⁱ = (1 − 2cᵢ + cⱼ)²/9`. -/
theorem claim_5_4_j {c₁ c₂ : ℝ} (h1 : 0 < 1 - 2 * c₁ + c₂) (h2 : 0 < 1 - 2 * c₂ + c₁) :
    IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 - 2 * c₁ + c₂) / 3) ((1 - 2 * c₂ + c₁) / 3) ∧
      (∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) q₁ q₂ →
        q₁ = (1 - 2 * c₁ + c₂) / 3 ∧ q₂ = (1 - 2 * c₂ + c₁) / 3) ∧
      courProfit (fun Q => 1 - Q) (fun z => c₁ * z) ((1 - 2 * c₁ + c₂) / 3)
        ((1 - 2 * c₂ + c₁) / 3) = (1 - 2 * c₁ + c₂) ^ 2 / 9 ∧
      courProfit (fun Q => 1 - Q) (fun z => c₂ * z) ((1 - 2 * c₂ + c₁) / 3)
        ((1 - 2 * c₁ + c₂) / 3) = (1 - 2 * c₂ + c₁) ^ 2 / 9 := by
  refine ⟨⟨?_, ?_⟩, fun q₁ q₂ h => ?_, by simp only [courProfit]; ring,
    by simp only [courProfit]; ring⟩
  · have hb := (claim_5_4_i c₁ (qj := (1 - 2 * c₂ + c₁) / 3) (by positivity)).1
    have e : (1 - (1 - 2 * c₂ + c₁) / 3 - c₁) / 2 = (1 - 2 * c₁ + c₂) / 3 := by ring
    rwa [e, max_eq_right (by positivity)] at hb
  · have hb := (claim_5_4_i c₂ (qj := (1 - 2 * c₁ + c₂) / 3) (by positivity)).1
    have e : (1 - (1 - 2 * c₁ + c₂) / 3 - c₂) / 2 = (1 - 2 * c₂ + c₁) / 3 := by ring
    rwa [e, max_eq_right (by positivity)] at hb
  · have e1 := (claim_5_4_i c₁ h.2.1).2.1 q₁ h.1
    have e2 := (claim_5_4_i c₂ h.1.1).2.1 q₂ h.2
    rcases le_total ((1 - q₂ - c₁) / 2) 0 with a | a <;>
      rcases le_total ((1 - q₁ - c₂) / 2) 0 with b | b
    · rw [max_eq_left a] at e1; rw [max_eq_left b] at e2
      constructor <;> linarith
    · rw [max_eq_left a] at e1; rw [max_eq_right b] at e2
      constructor <;> linarith
    · rw [max_eq_right a] at e1; rw [max_eq_left b] at e2
      constructor <;> linarith
    · rw [max_eq_right a] at e1; rw [max_eq_right b] at e2
      constructor <;> linarith

/-- **Claim** (Tirole, §5.4, p. 220): in the linear model a firm's equilibrium output decreases
with its own marginal cost (slope `−2/3`) and increases with its rival's (slope `1/3`); on the
region where both firms produce, firm 1's profit `(1 − 2c₁ + c₂)²/9` falls and firm 2's profit
`(1 − 2c₂ + c₁)²/9` rises with `c₁`. -/
theorem claim_5_4_k (c₂ : ℝ) :
    StrictAnti (fun c₁ : ℝ => (1 - 2 * c₁ + c₂) / 3) ∧
      StrictMono (fun c₁ : ℝ => (1 - 2 * c₂ + c₁) / 3) ∧
      (∀ c₁, HasDerivAt (fun c : ℝ => (1 - 2 * c + c₂) / 3) (-2 / 3) c₁ ∧
        HasDerivAt (fun c : ℝ => (1 - 2 * c₂ + c) / 3) (1 / 3) c₁) ∧
      StrictAntiOn (fun c₁ : ℝ => (1 - 2 * c₁ + c₂) ^ 2 / 9) {c₁ | 0 < 1 - 2 * c₁ + c₂} ∧
      StrictMonoOn (fun c₁ : ℝ => (1 - 2 * c₂ + c₁) ^ 2 / 9) {c₁ | 0 < 1 - 2 * c₂ + c₁} := by
  refine ⟨fun a b hab => by simp only; linarith, fun a b hab => by simp only; linarith,
    fun c₁ => ⟨?_, ?_⟩, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · have := ((((hasDerivAt_id c₁).const_mul 2).const_sub 1).add_const c₂).div_const 3
    exact this.congr_deriv (by norm_num)
  · have := ((hasDerivAt_id c₁).const_add (1 - 2 * c₂)).div_const 3
    exact this.congr_deriv (by norm_num)
  · have ha' : 0 < 1 - 2 * a + c₂ := ha
    have hb' : 0 < 1 - 2 * b + c₂ := hb
    have : (1 - 2 * b + c₂) ^ 2 < (1 - 2 * a + c₂) ^ 2 := by nlinarith
    simp only
    linarith
  · have ha' : 0 < 1 - 2 * c₂ + a := ha
    have : (1 - 2 * c₂ + a) ^ 2 < (1 - 2 * c₂ + b) ^ 2 := by nlinarith
    simp only
    linarith

/-- **Claim** (Tirole, §5.4, p. 219, italic), the price comparison in the asymmetric linear
model. Let `c₁ ≤ c₂` and both firms produce in the Cournot equilibrium. Every joint
(multi-plant monopoly) optimum `(m₁, m₂) ≥ 0` charges `1 − (m₁ + m₂) = (1 + c₁)/2`, strictly above
the Cournot price `(1 + c₁ + c₂)/3`. -/
theorem claim_5_4_c_linear {c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂) (h1 : 0 < 1 - 2 * c₁ + c₂)
    (h2 : 0 < 1 - 2 * c₂ + c₁) {m₁ m₂ : ℝ} (hm₂ : 0 ≤ m₂)
    (hm : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ →
      courIndustry (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) y₁ y₂ ≤
        courIndustry (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) m₁ m₂) :
    1 - (m₁ + m₂) = (1 + c₁) / 2 ∧
      1 - ((1 - 2 * c₁ + c₂) / 3 + (1 - 2 * c₂ + c₁) / 3) < (1 + c₁) / 2 := by
  have hval := hm ((1 - c₁) / 2) 0 (by linarith) le_rfl
  simp only [courIndustry, courProfit] at hval
  have hsq : (m₁ + m₂ - (1 - c₁) / 2) ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right h12 hm₂]
  have h0 : m₁ + m₂ - (1 - c₁) / 2 = 0 :=
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  refine ⟨by linarith, by linarith⟩

/-- **Equation (5.6), printed form refuted** (Tirole, §5.4, p. 219). With the printed
elasticity `ε = −(P'/P)Q`, (5.6) fails: in the linear duopoly `P = 1 − Q` with zero costs the
unique Cournot equilibrium is `(1/3, 1/3)`; there `L₁ = 1`, while `α₁/(−(P'/P)Q) = 1/4`. With
the elasticity `−P/(P'Q)` of `eq_5_6`, `α₁/ε = 1 = L₁`. -/
theorem eq_5_6_printed_false :
    IsCourEqm (fun Q => 1 - Q) (fun z => 0 * z) (fun z => 0 * z) (1 / 3) (1 / 3) ∧
      (1 - (1 / 3 + 1 / 3 : ℝ) - 0) / (1 - (1 / 3 + 1 / 3)) = 1 ∧
      ((1 / 3 : ℝ) / (1 / 3 + 1 / 3)) / (-((-1) / (1 - (1 / 3 + 1 / 3))) * (1 / 3 + 1 / 3)) =
        1 / 4 ∧
      ((1 / 3 : ℝ) / (1 / 3 + 1 / 3)) /
        TIO.Monopoly.elasticity (1 / (-1)) (1 / 3 + 1 / 3) (1 - (1 / 3 + 1 / 3)) = 1 := by
  have h := (claim_5_4_j (c₁ := 0) (c₂ := 0) (by norm_num) (by norm_num)).1
  refine ⟨by norm_num at h ⊢; exact h, by norm_num, by norm_num, ?_⟩
  unfold TIO.Monopoly.elasticity
  norm_num

/-! ### General comparative statics (p. 220) -/

/-- **Claim** (Tirole, §5.4, p. 220): comparative statics under (a) downward-sloping reaction
curves and (b) the stability condition. Let `R₁`, `R₂` be reaction functions on quantities `≥ 0`
with `|R₁(a) − R₁(b)| ≤ k₁|a − b|`, `|R₂(a) − R₂(b)| ≤ k₂|a − b|` and `k₁k₂ < 1` (in the
`(q₁, q₂)` plane `R₂` is flatter than `R₁`), and `R₂` nonincreasing. If `(x, y)` is the
equilibrium (`x = R₁(y)`, `y = R₂(x)`) and after a change firm 1's response lies weakly below
`R₁` at the new equilibrium (`x' ≤ R₁(y')`, `y' = R₂(x')`), then firm 1's output falls weakly
(`x' ≤ x`) and firm 2's rises weakly (`y ≤ y'`). -/
theorem claim_5_4_l {R₁ R₂ : ℝ → ℝ} {k₁ k₂ x y x' y' : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ * k₂ < 1)
    (hL₁ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₁ a - R₁ b| ≤ k₁ * |a - b|)
    (hL₂ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₂ a - R₂ b| ≤ k₂ * |a - b|)
    (hanti : AntitoneOn R₂ (Set.Ici 0)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (he₁ : x = R₁ y) (he₂ : y = R₂ x) (he₁' : x' ≤ R₁ y') (he₂' : y' = R₂ x') :
    x' ≤ x ∧ y ≤ y' := by
  have hxx : x' ≤ x := by
    by_contra hc
    have hc : x < x' := not_le.1 hc
    have a1 : x' - x ≤ |R₁ y' - R₁ y| := by
      rw [he₁]; exact le_trans (by linarith) (le_abs_self _)
    have a2 := hL₁ y' y hy' hy
    have a3 : |y' - y| ≤ k₂ * |x' - x| := by rw [he₂', he₂]; exact hL₂ x' x hx' hx
    rw [abs_of_pos (by linarith : (0 : ℝ) < x' - x)] at a3
    nlinarith [mul_le_mul_of_nonneg_left a3 hk₁, mul_pos (sub_pos.2 hk) (sub_pos.2 hc)]
  refine ⟨hxx, ?_⟩
  rw [he₂, he₂']
  exact hanti (Set.mem_Ici.2 hx') (Set.mem_Ici.2 hx) hxx

/-- **Footnote 15** (Tirole, §5.4, p. 220): a sufficient condition for stability. If `Rᵢ` is
differentiable with `|Rᵢ'| ≤ kᵢ` then `Rᵢ` is `kᵢ`-Lipschitz (mean value theorem), and
`k₁, k₂ ∈ [0, 1)` gives `k₁k₂ < 1`, the condition of `claim_5_4_l`. -/
theorem footnote_5_15 {R R' : ℝ → ℝ} {k : ℝ} (hR : ∀ x, HasDerivAt R (R' x) x)
    (hb : ∀ x, |R' x| ≤ k) :
    (∀ a b, |R a - R b| ≤ k * |a - b|) ∧
      ∀ k₁ k₂ : ℝ, 0 ≤ k₁ → k₁ < 1 → 0 ≤ k₂ → k₂ < 1 → k₁ * k₂ < 1 := by
  refine ⟨fun a b => ?_, fun k₁ k₂ h1 h1' h2 h2' => by nlinarith⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := R) (f' := R')
    (s := Set.univ) (fun x _ => (hR x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_eq_abs]; exact hb x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- **Footnote 15** (Tirole, §5.4, p. 220): with `|Rⱼ'| < 1` (here: `Rⱼ` is `k`-Lipschitz, `k < 1`),
a decrease in firm `i`'s output decreases aggregate output even after firm `j`'s optimal reaction:
`q' < q` implies `q' + Rⱼ(q') < q + Rⱼ(q)`. -/
theorem footnote_5_15_aggregate {R : ℝ → ℝ} {k q q' : ℝ} (hk : k < 1)
    (hL : |R q' - R q| ≤ k * |q' - q|) (hq : q' < q) : q' + R q' < q + R q := by
  rw [abs_of_neg (by linarith : q' - q < 0)] at hL
  have := le_abs_self (R q' - R q)
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hq)]

/-- **Footnote 15** (Tirole, §5.4, p. 220): for linear demand, `|Rᵢ'| = 1/2`: the reaction
function `Rᵢ(qⱼ) = (1 − qⱼ − cᵢ)/2` has derivative `−1/2`. -/
theorem footnote_5_15_linear (c b : ℝ) :
    HasDerivAt (fun b : ℝ => (1 - b - c) / 2) (-1 / 2) b ∧ |(-1 / 2 : ℝ)| = 1 / 2 := by
  refine ⟨?_, by norm_num [abs_of_neg]⟩
  have := (((hasDerivAt_id b).const_sub 1).sub_const c).div_const 2
  exact this.congr_deriv (by norm_num)

/-- **Claim** (Tirole, §5.4, p. 220): an increase in a firm's marginal cost shifts its reaction
curve down, with no further assumption on demand. Given `qⱼ`, firm `i` is a monopolist on the
residual demand `P(· + qⱼ)` (`courBR_iff_residualMonopoly`), and the revealed-preference argument
of Chapter 1 (`TIO.Monopoly.costDiff_strictMonoOn`, as in `claim_1_1_1_1_f`) applies: if
`C₁' < C₂'` on `(0, ∞)`, every best response under `C₂` is at most every best response under
`C₁`. -/
theorem claim_5_4_m {P C₁ C₂ C₁' C₂' : ℝ → ℝ} (hc₁ : ContinuousOn C₁ (Set.Ici 0))
    (hc₂ : ContinuousOn C₂ (Set.Ici 0)) (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q)
    (hd₂ : ∀ q, 0 < q → HasDerivAt C₂ (C₂' q) q) (hlt : ∀ q, 0 < q → C₁' q < C₂' q)
    {qj y₁ y₂ : ℝ} (h₁ : IsCourBR P C₁ qj y₁) (h₂ : IsCourBR P C₂ qj y₂) : y₂ ≤ y₁ := by
  by_contra hc
  have hm := TIO.Monopoly.costDiff_strictMonoOn hc₁ hc₂ hd₁ hd₂ hlt
  have := hm (Set.mem_Ici.2 h₁.1) (Set.mem_Ici.2 h₂.1) (not_le.1 hc)
  have a := h₁.2 y₂ h₂.1
  have b := h₂.2 y₁ h₁.1
  simp only [courProfit] at a b this
  linarith

/-- **Figure 5.6** (Tirole, §5.4, p. 220): the effect of an increase in firm 1's marginal cost.
Let firm 1's cost rise from `C₁` to `C₁h` (`C₁' < C₁h'` on `(0, ∞)`), let `R₁`, `R₂` be the
(unique) reaction functions under `C₁`, `C₂`, satisfying (a) and (b) of `claim_5_4_l`. Then
firm 1's equilibrium output falls weakly and firm 2's rises weakly. -/
theorem figure_5_6 {P C₁ C₁h C₂ C₁' C₁h' R₁ R₂ : ℝ → ℝ} {k₁ k₂ : ℝ}
    (hc₁ : ContinuousOn C₁ (Set.Ici 0)) (hc₁h : ContinuousOn C₁h (Set.Ici 0))
    (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q) (hd₁h : ∀ q, 0 < q → HasDerivAt C₁h (C₁h' q) q)
    (hlt : ∀ q, 0 < q → C₁' q < C₁h' q) (hR₁ : ∀ y, 0 ≤ y → IsCourBR P C₁ y (R₁ y))
    (hR₁u : ∀ y a, 0 ≤ y → IsCourBR P C₁ y a → a = R₁ y)
    (hR₂u : ∀ x a, 0 ≤ x → IsCourBR P C₂ x a → a = R₂ x) (hk₁ : 0 ≤ k₁) (hk : k₁ * k₂ < 1)
    (hL₁ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₁ a - R₁ b| ≤ k₁ * |a - b|)
    (hL₂ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₂ a - R₂ b| ≤ k₂ * |a - b|)
    (hanti : AntitoneOn R₂ (Set.Ici 0)) {x y x' y' : ℝ} (he : IsCourEqm P C₁ C₂ x y)
    (he' : IsCourEqm P C₁h C₂ x' y') : x' ≤ x ∧ y ≤ y' :=
  claim_5_4_l hk₁ hk hL₁ hL₂ hanti he.1.1 he.2.1 he'.1.1 he'.2.1 (hR₁u y x he.2.1 he.1)
    (hR₂u x y he.1.1 he.2) (claim_5_4_m hc₁ hc₁h hd₁ hd₁h hlt (hR₁ y' he'.2.1) he'.1)
    (hR₂u x' y' he'.1.1 he'.2)

/-- **Figure 5.6, instance**: the linear model `P = 1 − Q` with unit costs `c₁ < c₁h` and `c₂`
satisfies every hypothesis of `figure_5_6` (reaction functions `max{0, (1 − qⱼ − cᵢ)/2}`,
`k₁ = k₂ = 1/2`), so any equilibrium after the cost increase has weakly lower `q₁` and weakly
higher `q₂`. -/
theorem figure_5_6_instance {c₁ c₁h c₂ : ℝ} (hc : c₁ < c₁h) {x y x' y' : ℝ}
    (he : IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) x y)
    (he' : IsCourEqm (fun Q => 1 - Q) (fun z => c₁h * z) (fun z => c₂ * z) x' y') :
    x' ≤ x ∧ y ≤ y' := by
  have hlip : ∀ c a b : ℝ, |max 0 ((1 - a - c) / 2) - max 0 ((1 - b - c) / 2)| ≤
      1 / 2 * |a - b| := fun c a b => by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [show (1 - a - c) / 2 - (1 - b - c) / 2 = -(1 / 2) * (a - b) by ring, abs_mul]
    norm_num
  have hcont : ∀ c : ℝ, ContinuousOn (fun z : ℝ => c * z) (Set.Ici 0) := fun c =>
    (continuous_const.mul continuous_id).continuousOn
  have hder : ∀ c : ℝ, ∀ q, 0 < q → HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) q) q :=
    fun c q _ => by simpa using (hasDerivAt_id q).const_mul c
  refine figure_5_6 (R₁ := fun y => max 0 ((1 - y - c₁) / 2))
    (R₂ := fun x => max 0 ((1 - x - c₂) / 2)) (k₁ := 1 / 2) (k₂ := 1 / 2) (hcont c₁) (hcont c₁h)
    (hder c₁) (hder c₁h) (fun _ _ => hc) (fun y hy => (claim_5_4_i c₁ hy).1)
    (fun y a hy ha => (claim_5_4_i c₁ hy).2.1 a ha) (fun x a hx ha => (claim_5_4_i c₂ hx).2.1 a ha)
    (by norm_num) (by norm_num) (fun a b _ _ => hlip c₁ a b) (fun a b _ _ => hlip c₂ a b)
    (fun a _ b _ hab => ?_) he he'
  exact max_le_max le_rfl (by linarith)

/-! ### `n` firms (pp. 220-221) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equation (5.9)** (Tirole, §5.4, p. 220): with `n` firms and `Q = Σ qᵢ`, a producing firm
in a Cournot equilibrium (MWG's `IsCournotGenNE`) satisfies `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0`.
From MWG's `cc_foc`. -/
theorem eq_5_9 {P P' : ℝ → ℝ} {C C' : ι → ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ k y, HasDerivAt (C k) (C' k y) y) {q : ι → ℝ} (hq : IsCournotGenNE P C q) {k : ι}
    (hk : 0 < q k) : P (∑ j, q j) - C' k (q k) + q k * P' (∑ j, q j) = 0 := by
  have := cc_foc hP hC hq hk
  linarith

/-- **Claim** (Tirole, §5.4, p. 220): with `n` firms the Lerner index of a producing firm is its
market share over the elasticity: `(P − Cᵢ')/P = (qᵢ/Q)/ε`, `ε = −P/(P'Q)` (as in `eq_5_6`). -/
theorem claim_5_4_n {P P' : ℝ → ℝ} {C C' : ι → ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ k y, HasDerivAt (C k) (C' k y) y) {q : ι → ℝ} (hq : IsCournotGenNE P C q) {k : ι}
    (hk : 0 < q k) (hPne : P (∑ j, q j) ≠ 0) (hP' : P' (∑ j, q j) ≠ 0) :
    (P (∑ j, q j) - C' k (q k)) / P (∑ j, q j) =
      (q k / ∑ j, q j) /
        TIO.Monopoly.elasticity (1 / P' (∑ j, q j)) (∑ j, q j) (P (∑ j, q j)) := by
  have h9 := eq_5_9 hP hC hq hk
  have hQ : q k ≤ ∑ j, q j :=
    Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ k)
  have hQ0 : (∑ j, q j) ≠ 0 := by linarith
  have hfoc : P (∑ j, q j) - C' k (q k) = -(q k * P' (∑ j, q j)) := by linarith
  unfold TIO.Monopoly.elasticity
  rw [hfoc]
  field_simp

/-- Bridge: the symmetric linear model `P(Q) = 1 − Q`, `Cᵢ(q) = cq` in MWG's general form is
MWG's `IsCournotNE` with inverse demand `1 − Q` and unit cost `c`. -/
theorem cour_genNE_linear_iff (c : ℝ) (q : ι → ℝ) :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z) q ↔ IsCournotNE (fun Q => 1 - Q) c q :=
  Iff.rfl

/-- **Equation (5.11)** (Tirole, §5.4, p. 220): in the symmetric linear model with `n ≥ 1` firms
and `c < 1`, the unique Cournot equilibrium is symmetric, `q = (1 − c)/(n + 1)` (MWG's Exercise
12.C.7, `exercise_12_C_7`). -/
theorem eq_5_11 [Nonempty ι] {c : ℝ} (hc : c < 1) :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z)
        (fun _ : ι => (1 - c) / ((Fintype.card ι : ℝ) + 1)) ∧
      ∀ q, IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z) q →
        q = fun _ : ι => (1 - c) / ((Fintype.card ι : ℝ) + 1) := by
  have h := exercise_12_C_7 (ι := ι) (a := 1) (b := 1) hc one_pos
  simp only [one_mul] at h
  exact ⟨h.1, h.2.1⟩

/-- **Equation (5.10)** (Tirole, §5.4, p. 220): in the symmetric linear model, (5.9) becomes
`1 − Q − c − qᵢ = 0` for every firm in every Cournot equilibrium (all firms produce, by MWG's
`footnote_12_12`). -/
theorem eq_5_10 {c : ℝ} (hc : c < 1) {q : ι → ℝ}
    (hq : IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z) q) (i : ι) :
    1 - (∑ j, q j) - c - q i = 0 := by
  have hp : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun Q : ℝ => 1 - Q) ((fun _ => -1) z)
      (Set.Ici 0) z := fun z _ => by
    simpa using ((hasDerivAt_id z).const_sub 1).hasDerivWithinAt
  have hpos := footnote_12_12 (p' := fun _ => (-1 : ℝ)) hp (fun _ _ => by norm_num)
    (by norm_num [hc]) ((cour_genNE_linear_iff c q).1 hq) i
  have hP : ∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q := fun Q => by
    simpa using (hasDerivAt_id Q).const_sub 1
  have hC : ∀ (k : ι) y, HasDerivAt ((fun _ z => c * z) k) ((fun _ _ => c) k y) y :=
    fun _ y => by simpa using (hasDerivAt_id y).const_mul c
  have := eq_5_9 hP hC hq hpos
  linarith

omit [DecidableEq ι] in
/-- **Equation (5.12)** (Tirole, §5.4, p. 220): the market price at the equilibrium (5.11) is
`p = 1 − nq = c + (1 − c)/(n + 1)`. -/
theorem eq_5_12 (c : ℝ) :
    1 - ∑ _j : ι, (1 - c) / ((Fintype.card ι : ℝ) + 1) =
        1 - (Fintype.card ι : ℝ) * ((1 - c) / ((Fintype.card ι : ℝ) + 1)) ∧
      1 - (Fintype.card ι : ℝ) * ((1 - c) / ((Fintype.card ι : ℝ) + 1)) =
        c + (1 - c) / ((Fintype.card ι : ℝ) + 1) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  refine ⟨by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul], ?_⟩
  field_simp
  ring

omit [DecidableEq ι] in
/-- **Equation (5.13)** (Tirole, §5.4, p. 220): each firm's equilibrium profit is
`Π = (1 − c)²/(n + 1)²`. -/
theorem eq_5_13 (c : ℝ) (i : ι) :
    cournotGenProfit (fun Q => 1 - Q) (fun _ z => c * z)
        (fun _ : ι => (1 - c) / ((Fintype.card ι : ℝ) + 1)) i =
      (1 - c) ^ 2 / ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  simp only [cournotGenProfit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **Claim** (Tirole, §5.4, pp. 220-221): in the symmetric linear model with `c < 1`, the
market price `c + (1 − c)/(n + 1)` and each firm's profit `(1 − c)²/(n + 1)²` strictly decrease
with the number of firms `n`, so does the aggregate profit `n(1 − c)²/(n + 1)²` for `n ≥ 1`, and
as `n → ∞` the price tends to the competitive price `c`. -/
theorem claim_5_4_o {c : ℝ} (hc : c < 1) :
    StrictAnti (fun n : ℕ => c + (1 - c) / ((n : ℝ) + 1)) ∧
      StrictAnti (fun n : ℕ => (1 - c) ^ 2 / ((n : ℝ) + 1) ^ 2) ∧
      StrictAntiOn (fun n : ℕ => (n : ℝ) * ((1 - c) ^ 2 / ((n : ℝ) + 1) ^ 2)) {n | 1 ≤ n} ∧
      Tendsto (fun n : ℕ => c + (1 - c) / ((n : ℝ) + 1)) atTop (𝓝 c) := by
  have h1c : 0 < 1 - c := by linarith
  have hA : 0 < (1 - c) ^ 2 := by positivity
  refine ⟨fun m n hmn => ?_, fun m n hmn => ?_, fun m hm n hn hmn => ?_, ?_⟩
  · have : (m : ℝ) < n := by exact_mod_cast hmn
    have := div_lt_div_of_pos_left h1c (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by linarith : (m : ℝ) + 1 < (n : ℝ) + 1)
    simp only
    linarith
  · have : (m : ℝ) < n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) ≤ m := by positivity
    exact div_lt_div_of_pos_left hA (by positivity) (by nlinarith)
  · have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have key : (n : ℝ) * ((m : ℝ) + 1) ^ 2 < m * ((n : ℝ) + 1) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hmn') (show (0 : ℝ) < m * n - 1 by nlinarith)]
    simp only
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left key hA]
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 - c)).const_add c
    rw [mul_zero, add_zero] at h
    exact Tendsto.congr (fun n => by ring) h

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercises 5.3-5.5: mergers, input prices and multimarket contact under Cournot competition

Tirole, *The Theory of Industrial Organization*, §5.4, p. 221 (Exercises 5.3, 5.4, 5.5), with the
Answers and Hints on p. 235.

* `exercise_5_3_i`-`exercise_5_3_iii`: three identical firms with demand `1 − Q` and zero cost
  (MWG's Exercise 12.C.7 via `eq_5_11`); a two-firm merger lowers the merging firms' profit
  (`1/9 < 2 · 1/16`), a three-firm merger (monopoly, MWG's Example 12.B.1) raises it.
  `exercise_5_3_iv`: a precise instance of the verbal part (iv), differentiated Bertrand
  competition with demands `Dᵢ = 1 − pᵢ + (pⱼ + pₖ)/4` (strategic complements): the two-firm merger
  is profitable, the merged firm and the outsider raise their prices.
* `exercise_5_4_i`, `exercise_5_4_ii`: firm 1's equilibrium profit `(1 − r)²/9` does not depend on
  the wage `w` on the interior range, with the envelope decomposition `q₁(−∂q₂/∂w − 1) = 0`.
* `exercise_5_5_i`, `exercise_5_5_ii`, `exercise_5_5_ii_corner`, `exercise_5_5_iii`: the
  multimarket firm. For `1/4 ≤ a ≤ 2` the unique equilibrium is `q₁ = (2 − a)/7`,
  `x₁ = (8a − 2)/21`, `q₂ = (5 + a)/21`; for `a ≤ 1/4` it is `(1/4, 0, 1/4)`. Firm 1's equilibrium
  profit is not differentiable at `a = 1/4`: its left derivative is `0` and its right
  derivative is `−1/84 = −q₁/21 < 0` (envelope theorem), so a small increase of `a` above `1/4`
  hurts firm 1 (on `(1/4, 71/228)`).

Departure: in Exercise 5.5(iii) "a small increase in `a` hurts firm 1" is proved for the right
derivative and for all `a ∈ (1/4, 71/228)`; the two-sided derivative at `1/4` does not exist.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower Filter Topology

/-- One-dimensional Kuhn-Tucker conditions from a quadratic deviation bound: if
`t g − k t² ≤ 0` for every `t ≥ −z` (with `k > 0`, `z ≥ 0`), then `g ≤ 0` and `z = 0 ∨ g = 0`. -/
theorem cx_kkt {g k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z)
    (h : ∀ t, -z ≤ t → t * g - k * t ^ 2 ≤ 0) : g ≤ 0 ∧ (z = 0 ∨ g = 0) := by
  have hg : g ≤ 0 := by
    by_contra hc
    have hc : 0 < g := not_le.1 hc
    have ht : 0 < g / (2 * k) := by positivity
    have e : k * (g / (2 * k)) ^ 2 = g / 2 * (g / (2 * k)) := by field_simp
    have := h (g / (2 * k)) (by linarith)
    rw [e] at this
    nlinarith [mul_pos ht hc]
  refine ⟨hg, ?_⟩
  rcases hz.lt_or_eq with hz | hz
  · right
    by_contra hne
    have hgl : g < 0 := lt_of_le_of_ne hg hne
    set s := min z (-g / (2 * k)) with hs
    have hs0 : 0 < s := lt_min hz (by apply div_pos <;> linarith)
    have hs1 : s ≤ z := min_le_left _ _
    have hs2 : s ≤ -g / (2 * k) := min_le_right _ _
    have e : k * (-g / (2 * k)) = -g / 2 := by field_simp
    have hks : k * s ≤ -g / 2 := (mul_le_mul_of_nonneg_left hs2 hk.le).trans e.le
    have := h (-s) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hks hs0.le, mul_neg_of_pos_of_neg hs0 hgl]
  · exact Or.inl hz.symm

/-! ### Exercise 5.3 -/

/-- **Exercise 5.3(i)** (Tirole, p. 221; answer p. 235). Three identical firms, demand
`P(Q) = 1 − Q`, zero marginal cost: the unique Cournot equilibrium is `qᵢ = 1/4`, with price
`1/4` and profit `Πⁱ = 1/16`. -/
theorem exercise_5_3_i :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 3 => (1 : ℝ) / 4) ∧
      (∀ q, IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) q →
        q = fun _ : Fin 3 => (1 : ℝ) / 4) ∧
      1 - ∑ _j : Fin 3, (1 : ℝ) / 4 = 1 / 4 ∧
      ∀ i, cournotGenProfit (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 3 => (1 : ℝ) / 4) i =
        1 / 16 := by
  have h := eq_5_11 (ι := Fin 3) (c := 0) (by norm_num)
  have hp := eq_5_13 (ι := Fin 3) 0
  have e : (1 - 0) / ((Fintype.card (Fin 3) : ℝ) + 1) = 1 / 4 := by norm_num
  rw [e] at h hp
  refine ⟨h.1, h.2, by norm_num, fun i => ?_⟩
  rw [hp i]
  norm_num

/-- **Exercise 5.3(ii)** (Tirole, p. 221; answer p. 235). If two of the three firms merge, the
industry is a duopoly whose unique equilibrium is `qᵢ = 1/3` with profit `1/9` per firm; the
merged firm earns `1/9 < 2 · 1/16`, less than the two merging firms earned before. -/
theorem exercise_5_3_ii :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) ∧
      (∀ q, IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) q →
        q = fun _ : Fin 2 => (1 : ℝ) / 3) ∧
      cournotGenProfit (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) 0 =
        1 / 9 ∧ (1 : ℝ) / 9 < 2 * (1 / 16) := by
  have h := eq_5_11 (ι := Fin 2) (c := 0) (by norm_num)
  have hp := eq_5_13 (ι := Fin 2) 0 0
  have e : (1 - 0) / ((Fintype.card (Fin 2) : ℝ) + 1) = 1 / 3 := by norm_num
  rw [e] at h hp
  refine ⟨h.1, h.2, by rw [hp]; norm_num, by norm_num⟩

/-- **Exercise 5.3(iii)** (Tirole, p. 221; answer p. 235). If all three firms merge, the monopoly
optimum (MWG's `example_12_B_1`) is the unique `qᵐ = 1/2`, with profit `1/4`, which exceeds the
three firms' Cournot profits `3 · 1/16`: this merger is profitable. -/
theorem exercise_5_3_iii :
    IsMonopolyOptimum (fun q => 1 - 1 * q) (fun q => 0 * q) (1 / 2) ∧
      (∀ q, IsMonopolyOptimum (fun q => 1 - 1 * q) (fun q => 0 * q) q → q = 1 / 2) ∧
      monopolyProfit (fun q => 1 - 1 * q) (fun q => 0 * q) (1 / 2) = 1 / 4 ∧
      3 * ((1 : ℝ) / 16) < 1 / 4 := by
  obtain ⟨-, h1, h2, -, -⟩ := example_12_B_1 (a := 1) (b := 1) (c := 0) one_pos one_pos
  have e : ((1 : ℝ) - 0) / (2 * 1) = 1 / 2 := by norm_num
  rw [e] at h1 h2
  exact ⟨h1, h2, by simp only [monopolyProfit]; norm_num, by norm_num⟩

/-- Differentiated demand for Exercise 5.3(iv): `Dᵢ = 1 − pᵢ + (pⱼ + pₖ)/4`. -/
noncomputable def cxDemand (pi pj pk : ℝ) : ℝ := 1 - pi + (pj + pk) / 4

/-- Three independent price-setting firms (zero cost): a Nash equilibrium in prices. -/
def IsCx3Eqm (p₁ p₂ p₃ : ℝ) : Prop :=
  (∀ x, x * cxDemand x p₂ p₃ ≤ p₁ * cxDemand p₁ p₂ p₃) ∧
    (∀ x, x * cxDemand x p₁ p₃ ≤ p₂ * cxDemand p₂ p₁ p₃) ∧
    ∀ x, x * cxDemand x p₁ p₂ ≤ p₃ * cxDemand p₃ p₁ p₂

/-- The merged firm's profit, selling products 1 and 2 at prices `a = (a₁, a₂)`. -/
noncomputable def cxMerged (a : ℝ × ℝ) (p₃ : ℝ) : ℝ :=
  a.1 * cxDemand a.1 a.2 p₃ + a.2 * cxDemand a.2 a.1 p₃

/-- The outsider's profit. -/
noncomputable def cxOutsider (p₃ : ℝ) (a : ℝ × ℝ) : ℝ := p₃ * cxDemand p₃ a.1 a.2

/-- A concave quadratic is maximised only at its vertex. -/
theorem cx_vertex {a k : ℝ} (h : ∀ x, -x ^ 2 + k * x ≤ -a ^ 2 + k * a) : a = k / 2 := by
  have := h (k / 2)
  have hsq : (a - k / 2) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  linarith

/-- **Exercise 5.3(iv)** (Tirole, p. 221; answer p. 235), a precise instance of the verbal
question. With differentiated products, zero costs and demands `Dᵢ = 1 − pᵢ + (pⱼ + pₖ)/4`
(prices are strategic complements: each best response `(1 + (pⱼ + pₖ)/4)/2` increases in the
rivals' prices), the unique pre-merger equilibrium is `pᵢ = 2/3` with profits `4/9`. After firms
1 and 2 merge, the unique equilibrium (`IsNashPair` of the merged firm and the outsider) is
`p₁ = p₂ = 18/23`, `p₃ = 16/23`: all prices rise, and the merger is profitable,
`2 · (18/23)(27/46) > 2 · 4/9`. -/
theorem exercise_5_3_iv :
    (IsCx3Eqm (2 / 3) (2 / 3) (2 / 3) ∧
      (∀ p₁ p₂ p₃, IsCx3Eqm p₁ p₂ p₃ → p₁ = 2 / 3 ∧ p₂ = 2 / 3 ∧ p₃ = 2 / 3) ∧
      (2 / 3 : ℝ) * cxDemand (2 / 3) (2 / 3) (2 / 3) = 4 / 9) ∧
    (IsNashPair cxMerged cxOutsider (18 / 23, 18 / 23) (16 / 23) ∧
      (∀ a p₃, IsNashPair cxMerged cxOutsider a p₃ → a = (18 / 23, 18 / 23) ∧ p₃ = 16 / 23) ∧
      cxMerged (18 / 23, 18 / 23) (16 / 23) = 2 * ((18 / 23) * (27 / 46))) ∧
    2 * (4 / 9 : ℝ) < 2 * ((18 / 23) * (27 / 46)) ∧ (2 / 3 : ℝ) < 18 / 23 ∧
      (2 / 3 : ℝ) < 16 / 23 := by
  refine ⟨⟨⟨fun x => ?_, fun x => ?_, fun x => ?_⟩, fun p₁ p₂ p₃ h => ?_, by
    simp only [cxDemand]; norm_num⟩, ⟨⟨fun b => ?_, fun x => ?_⟩, fun a p₃ h => ?_, by
    simp only [cxMerged, cxDemand]; norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · simp only [cxDemand]; nlinarith [sq_nonneg (x - 2 / 3)]
  · simp only [cxDemand]; nlinarith [sq_nonneg (x - 2 / 3)]
  · simp only [cxDemand]; nlinarith [sq_nonneg (x - 2 / 3)]
  · obtain ⟨h1, h2, h3⟩ := h
    have e1 := cx_vertex (a := p₁) (k := 1 + (p₂ + p₃) / 4) fun x => by
      have := h1 x; simp only [cxDemand] at this; nlinarith
    have e2 := cx_vertex (a := p₂) (k := 1 + (p₁ + p₃) / 4) fun x => by
      have := h2 x; simp only [cxDemand] at this; nlinarith
    have e3 := cx_vertex (a := p₃) (k := 1 + (p₁ + p₂) / 4) fun x => by
      have := h3 x; simp only [cxDemand] at this; nlinarith
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp only [cxMerged, cxDemand]
    nlinarith [sq_nonneg (b.1 + b.2 - 36 / 23), sq_nonneg (b.1 - b.2)]
  · simp only [cxOutsider, cxDemand]; nlinarith [sq_nonneg (x - 16 / 23)]
  · obtain ⟨h1, h2⟩ := h
    have e1 := cx_vertex (a := a.1) (k := 1 + a.2 / 2 + p₃ / 4) fun x => by
      have := h1 (x, a.2); simp only [cxMerged, cxDemand] at this; nlinarith
    have e2 := cx_vertex (a := a.2) (k := 1 + a.1 / 2 + p₃ / 4) fun x => by
      have := h1 (a.1, x); simp only [cxMerged, cxDemand] at this; nlinarith
    have e3 := cx_vertex (a := p₃) (k := 1 + (a.1 + a.2) / 4) fun x => by
      have := h2 x; simp only [cxOutsider, cxDemand] at this; nlinarith
    refine ⟨Prod.ext (by simp only; linarith) (by simp only; linarith), by linarith⟩

/-! ### Exercise 5.4 -/

/-- **Exercise 5.4(i)** (Tirole, p. 221; answer p. 235). Firm 1 uses one unit of labour and one
of raw material per unit of output (`c₁ = w + r`), firm 2 two units of labour and one of raw
material (`c₂ = 2w + r`); demand `p = 1 − q₁ − q₂`. If `1 − r > 0` and `1 − r − 3w > 0`, the
unique Cournot equilibrium is `q₁ = (1 − r)/3`, `q₂ = (1 − r − 3w)/3` (from `claim_5_4_j`). -/
theorem exercise_5_4_i {w r : ℝ} (h1 : 0 < 1 - r) (h2 : 0 < 1 - r - 3 * w) :
    IsCourEqm (fun Q => 1 - Q) (fun z => (w + r) * z) (fun z => (2 * w + r) * z)
        ((1 - r) / 3) ((1 - r - 3 * w) / 3) ∧
      ∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => (w + r) * z) (fun z => (2 * w + r) * z)
        q₁ q₂ → q₁ = (1 - r) / 3 ∧ q₂ = (1 - r - 3 * w) / 3 := by
  have hj := claim_5_4_j (c₁ := w + r) (c₂ := 2 * w + r) (by linarith) (by linarith)
  have e1 : (1 - 2 * (w + r) + (2 * w + r)) / 3 = (1 - r) / 3 := by ring
  have e2 : (1 - 2 * (2 * w + r) + (w + r)) / 3 = (1 - r - 3 * w) / 3 := by ring
  rw [e1, e2] at hj
  exact ⟨hj.1, hj.2.1⟩

/-- **Exercise 5.4(ii)** (Tirole, p. 221; answer p. 235). On the interior range firm 1's
equilibrium profit is `(1 − r)²/9`, independent of the wage `w`: its derivative in `w` is `0`.
The envelope theorem: with `Π¹ = max_{q₁} q₁[1 − q₁ − q₂(w) − (r + w)]`, the first-order term
vanishes (`1 − 2q₁ − q₂ − r − w = 0`), `∂q₂/∂w = −1`, and `∂Π¹/∂w = q₁(−∂q₂/∂w − 1) = 0`: the
direct cost effect is exactly offset by the weakening of the labour-intensive rival. -/
theorem exercise_5_4_ii {r : ℝ} (w : ℝ) (h1 : 0 < 1 - r) (h2 : 0 < 1 - r - 3 * w) :
    courProfit (fun Q => 1 - Q) (fun z => (w + r) * z) ((1 - r) / 3) ((1 - r - 3 * w) / 3) =
        (1 - r) ^ 2 / 9 ∧
      HasDerivAt (fun v => courProfit (fun Q => 1 - Q) (fun z => (v + r) * z) ((1 - r) / 3)
        ((1 - r - 3 * v) / 3)) 0 w ∧
      1 - 2 * ((1 - r) / 3) - (1 - r - 3 * w) / 3 - (r + w) = 0 ∧
      HasDerivAt (fun v => (1 - r - 3 * v) / 3) (-1) w ∧
      (1 - r) / 3 * (-(-1) - 1) = 0 := by
  have _ := h1
  have _ := h2
  have hc : ∀ v, courProfit (fun Q => 1 - Q) (fun z => (v + r) * z) ((1 - r) / 3)
      ((1 - r - 3 * v) / 3) = (1 - r) ^ 2 / 9 := fun v => by simp only [courProfit]; ring
  refine ⟨hc w, ?_, by ring, ?_, by ring⟩
  · simp only [hc]; exact hasDerivAt_const w _
  · have := (((hasDerivAt_id w).const_mul 3).const_sub (1 - r)).div_const 3
    exact this.congr_deriv (by norm_num)

/-! ### Exercise 5.5 -/

/-- **Exercise 5.5(i)** (Tirole, p. 221; answer p. 235). Two firms with cost `q²/2` and demand
`p = 1 − (q₁ + q₂)`: the unique Cournot equilibrium is `q₁ = q₂ = 1/4`, each profit is `3/32`,
and the marginal cost there is `1/4`. -/
theorem exercise_5_5_i :
    IsCourEqm (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (fun z => z ^ 2 / 2) (1 / 4) (1 / 4) ∧
      (∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (fun z => z ^ 2 / 2) q₁ q₂ →
        q₁ = 1 / 4 ∧ q₂ = 1 / 4) ∧
      courProfit (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (1 / 4) (1 / 4) = 3 / 32 ∧
      HasDerivAt (fun z : ℝ => z ^ 2 / 2) (1 / 4) (1 / 4) := by
  refine ⟨⟨⟨by norm_num, fun y _ => ?_⟩, ⟨by norm_num, fun y _ => ?_⟩⟩, fun q₁ q₂ h => ?_,
    by simp only [courProfit]; norm_num, ?_⟩
  · simp only [courProfit]; nlinarith [sq_nonneg (y - 1 / 4)]
  · simp only [courProfit]; nlinarith [sq_nonneg (y - 1 / 4)]
  · have k1 := cx_kkt (k := 3 / 2) (g := 1 - 3 * q₁ - q₂) (z := q₁) (by norm_num) h.1.1
      fun t ht => by
        have := h.1.2 (q₁ + t) (by linarith); simp only [courProfit] at this; nlinarith
    have k2 := cx_kkt (k := 3 / 2) (g := 1 - 3 * q₂ - q₁) (z := q₂) (by norm_num) h.2.1
      fun t ht => by
        have := h.2.2 (q₂ + t) (by linarith); simp only [courProfit] at this; nlinarith
    rcases k1 with ⟨a1, b1 | b1⟩ <;> rcases k2 with ⟨a2, b2 | b2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  · have := (hasDerivAt_pow 2 (1 / 4 : ℝ)).div_const 2
    exact this.congr_deriv (by norm_num)

/-- Firm 1's profit in Exercise 5.5(ii): `q₁(1 − q₁ − q₂) + x₁(a − x₁) − (q₁ + x₁)²/2`. -/
noncomputable def cxMM1 (a q₁ x₁ q₂ : ℝ) : ℝ :=
  q₁ * (1 - q₁ - q₂) + x₁ * (a - x₁) - (q₁ + x₁) ^ 2 / 2

/-- Firm 2's profit in Exercise 5.5(ii): `q₂(1 − q₁ − q₂) − q₂²/2`. -/
noncomputable def cxMM2 (q₂ q₁ : ℝ) : ℝ := q₂ * (1 - q₁ - q₂) - q₂ ^ 2 / 2

/-- The simultaneous-move game of Exercise 5.5(ii): firm 1 chooses `(q₁, x₁) ≥ 0`, firm 2
chooses `q₂ ≥ 0`; a Nash equilibrium. -/
def IsCxMMEqm (a q₁ x₁ q₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ x₁ ∧ 0 ≤ q₂ ∧ (∀ q x, 0 ≤ q → 0 ≤ x → cxMM1 a q x q₂ ≤ cxMM1 a q₁ x₁ q₂) ∧
    ∀ y, 0 ≤ y → cxMM2 y q₁ ≤ cxMM2 q₂ q₁

/-- Firm 2's profit is the exact Cournot form with cost `q²/2`. -/
theorem cxMM2_eq (q₂ q₁ : ℝ) :
    cxMM2 q₂ q₁ = courProfit (fun Q => 1 - Q) (fun z => z ^ 2 / 2) q₂ q₁ := by
  simp only [cxMM2, courProfit]; ring

/-- The Kuhn-Tucker conditions of every equilibrium of Exercise 5.5(ii). -/
theorem cx_mm_kkt {a q₁ x₁ q₂ : ℝ} (h : IsCxMMEqm a q₁ x₁ q₂) :
    (1 - 3 * q₁ - q₂ - x₁ ≤ 0 ∧ (q₁ = 0 ∨ 1 - 3 * q₁ - q₂ - x₁ = 0)) ∧
      (a - 3 * x₁ - q₁ ≤ 0 ∧ (x₁ = 0 ∨ a - 3 * x₁ - q₁ = 0)) ∧
      (1 - q₁ - 3 * q₂ ≤ 0 ∧ (q₂ = 0 ∨ 1 - q₁ - 3 * q₂ = 0)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨cx_kkt (k := 3 / 2) (by norm_num) h1 fun t ht => ?_,
    cx_kkt (k := 3 / 2) (by norm_num) h2 fun t ht => ?_,
    cx_kkt (k := 3 / 2) (by norm_num) h3 fun t ht => ?_⟩
  · have := h4 (q₁ + t) x₁ (by linarith) h2; simp only [cxMM1] at this; nlinarith
  · have := h4 q₁ (x₁ + t) h1 (by linarith); simp only [cxMM1] at this; nlinarith
  · have := h5 (q₂ + t) (by linarith); simp only [cxMM2] at this; nlinarith

/-- **Exercise 5.5(ii)** (Tirole, p. 221; answer p. 235). Firm 1 also sells `x₁` on a second
market with demand `p = a − x₁`, its cost becoming `(q₁ + x₁)²/2`. On the relevant range
`1/4 ≤ a ≤ 2` (where `x₁ ≥ 0` and `q₁ ≥ 0`) the unique equilibrium is `q₁ = (2 − a)/7`,
`x₁ = (8a − 2)/21`, `q₂ = (5 + a)/21`. -/
theorem exercise_5_5_ii {a : ℝ} (ha : 1 / 4 ≤ a) (ha' : a ≤ 2) :
    IsCxMMEqm a ((2 - a) / 7) ((8 * a - 2) / 21) ((5 + a) / 21) ∧
      ∀ q₁ x₁ q₂, IsCxMMEqm a q₁ x₁ q₂ →
        q₁ = (2 - a) / 7 ∧ x₁ = (8 * a - 2) / 21 ∧ q₂ = (5 + a) / 21 := by
  refine ⟨⟨by linarith, by linarith, by linarith, fun q x _ _ => ?_, fun y _ => ?_⟩,
    fun q₁ x₁ q₂ h => ?_⟩
  · simp only [cxMM1]
    nlinarith [sq_nonneg (q - (2 - a) / 7 + (x - (8 * a - 2) / 21)),
      sq_nonneg (q - (2 - a) / 7), sq_nonneg (x - (8 * a - 2) / 21)]
  · simp only [cxMM2]; nlinarith [sq_nonneg (y - (5 + a) / 21)]
  · have hn := h
    obtain ⟨h1, h2, h3, -, -⟩ := hn
    obtain ⟨⟨a1, b1 | b1⟩, ⟨a2, b2 | b2⟩, ⟨a3, b3 | b3⟩⟩ := cx_mm_kkt h <;>
      exact ⟨by linarith, by linarith, by linarith⟩

/-- **Exercise 5.5(ii), below the relevant range** (Tirole, p. 221). For `a ≤ 1/4` firm 1 does
not sell on the second market: the unique equilibrium is `q₁ = 1/4`, `x₁ = 0`, `q₂ = 1/4`, the
equilibrium of Exercise 5.5(i). -/
theorem exercise_5_5_ii_corner {a : ℝ} (ha : a ≤ 1 / 4) :
    IsCxMMEqm a (1 / 4) 0 (1 / 4) ∧
      ∀ q₁ x₁ q₂, IsCxMMEqm a q₁ x₁ q₂ → q₁ = 1 / 4 ∧ x₁ = 0 ∧ q₂ = 1 / 4 := by
  refine ⟨⟨by norm_num, le_rfl, by norm_num, fun q x _ hx => ?_, fun y _ => ?_⟩,
    fun q₁ x₁ q₂ h => ?_⟩
  · simp only [cxMM1]
    nlinarith [sq_nonneg (q - 1 / 4 + x), sq_nonneg (q - 1 / 4), sq_nonneg x,
      mul_nonneg hx (by linarith : (0 : ℝ) ≤ 1 / 4 - a)]
  · simp only [cxMM2]; nlinarith [sq_nonneg (y - 1 / 4)]
  · have hn := h
    obtain ⟨h1, h2, h3, -, -⟩ := hn
    obtain ⟨⟨a1, b1 | b1⟩, ⟨a2, b2 | b2⟩, ⟨a3, b3 | b3⟩⟩ := cx_mm_kkt h <;>
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Firm 1's equilibrium profit in Exercise 5.5 as a function of `a` (for `a ≤ 2`): the profit at
the unique equilibrium of `exercise_5_5_ii` (`a ≥ 1/4`) and `exercise_5_5_ii_corner`
(`a ≤ 1/4`), written with `ā = max a (1/4)`. -/
noncomputable def cxValue (a : ℝ) : ℝ :=
  cxMM1 a ((2 - max a (1 / 4)) / 7) ((8 * max a (1 / 4) - 2) / 21) ((5 + max a (1 / 4)) / 21)

/-- For `a ≥ 1/4`, `V(a) = (171a² − 96a + 96)/882`. -/
theorem cxValue_of_ge {a : ℝ} (ha : 1 / 4 ≤ a) :
    cxValue a = (171 * a ^ 2 - 96 * a + 96) / 882 := by
  simp only [cxValue, cxMM1, max_eq_left ha]; ring

/-- For `a ≤ 1/4`, `V(a) = 3/32`. -/
theorem cxValue_of_le {a : ℝ} (ha : a ≤ 1 / 4) : cxValue a = 3 / 32 := by
  simp only [cxValue, cxMM1, max_eq_right ha]; ring

/-- **Exercise 5.5(iii)** (Tirole, p. 221; answer p. 235). Firm 1's equilibrium profit `V(a)`
(`cxValue`) is `3/32` for `a ≤ 1/4` and `(171a² − 96a + 96)/882` for `1/4 ≤ a ≤ 2`. At
`a = 1/4` its left derivative is `0` and its right derivative is `−1/84`, so `V` is not
differentiable there; a small increase of `a` above `1/4` hurts firm 1: `V(a) < V(1/4) = 3/32`
(the profit firm 1 would earn by committing to stay out of market 2) for `1/4 < a < 71/228`.
The envelope theorem: for `1/4 < a < 2`, `V'(a) = x₁ − q₁ ∂q₂/∂a = (8a − 2)/21 − ((2 − a)/7)/21`
with `∂q₂/∂a = 1/21`; at `a = 1/4`, `x₁ = 0` and the right derivative is `−q₁/21 < 0`. -/
theorem exercise_5_5_iii :
    HasDerivWithinAt cxValue (-1 / 84) (Set.Ici (1 / 4)) (1 / 4) ∧
      HasDerivWithinAt cxValue 0 (Set.Iic (1 / 4)) (1 / 4) ∧
      ¬ DifferentiableAt ℝ cxValue (1 / 4) ∧
      (∀ a, 1 / 4 < a → a < 71 / 228 → cxValue a < cxValue (1 / 4)) ∧
      cxValue (1 / 4) = courProfit (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (1 / 4) (1 / 4) ∧
      (∀ a, 1 / 4 < a → a < 2 →
        HasDerivAt cxValue ((8 * a - 2) / 21 - (2 - a) / 7 * (1 / 21)) a ∧
        HasDerivAt (fun b : ℝ => (5 + b) / 21) (1 / 21) a) ∧
      -1 / 84 = (8 * (1 / 4) - 2) / 21 - (2 - 1 / 4) / 7 * (1 / 21) ∧ (-1 / 84 : ℝ) < 0 := by
  have hpoly : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (171 * a ^ 2 - 96 * a + 96) / 882)
      ((342 * a - 96) / 882) a := fun a => by
    have := ((((hasDerivAt_pow 2 a).const_mul 171).sub
      ((hasDerivAt_id a).const_mul 96)).add_const 96).div_const 882
    exact this.congr_deriv (by simp; ring)
  have hR : HasDerivWithinAt cxValue (-1 / 84) (Set.Ici (1 / 4)) (1 / 4) := by
    have := (hpoly (1 / 4)).hasDerivWithinAt (s := Set.Ici (1 / 4))
    refine (this.congr (fun a ha => cxValue_of_ge ha) (cxValue_of_ge le_rfl)).congr_deriv ?_
    norm_num
  have hL : HasDerivWithinAt cxValue 0 (Set.Iic (1 / 4)) (1 / 4) :=
    (hasDerivWithinAt_const (1 / 4 : ℝ) (Set.Iic (1 / 4)) (3 / 32 : ℝ)).congr
      (fun a ha => cxValue_of_le ha) (cxValue_of_le le_rfl)
  refine ⟨hR, hL, fun hd => ?_, fun a ha1 ha2 => ?_, ?_, fun a ha1 _ => ⟨?_, ?_⟩, by norm_num,
    by norm_num⟩
  · have e1 := (uniqueDiffWithinAt_Ici (1 / 4 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
    have e2 := (uniqueDiffWithinAt_Iic (1 / 4 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
    rw [e1] at e2
    norm_num at e2
  · rw [cxValue_of_ge ha1.le, cxValue_of_ge le_rfl]
    nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 ha2)]
  · rw [cxValue_of_le le_rfl]; simp only [courProfit]; norm_num
  · have hev : cxValue =ᶠ[𝓝 a] fun a : ℝ => (171 * a ^ 2 - 96 * a + 96) / 882 := by
      filter_upwards [Ioi_mem_nhds ha1] with b hb
      exact cxValue_of_ge (le_of_lt hb)
    exact ((hpoly a).congr_of_eventuallyEq hev).congr_deriv (by ring)
  · have := ((hasDerivAt_id a).const_add 5).div_const 21
    exact this.congr_deriv (by norm_num)

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Concentration indices and industry profitability

Tirole, *The Theory of Industrial Organization*, §5.5, pp. 221-223, with Exercises 5.6-5.8 and
their answers (pp. 235-236); §5.6 (pp. 223-224) is verbal.

Shares `αᵢ = qᵢ/Q` (`marketShare`, `IsShares`); the `m`-firm concentration ratio `Rₘ`
(`concRatio`, the largest total share of at most `m` firms; `concRatio_antitone` identifies it
with Tirole's sum of the `m` largest shares), the Herfindahl index `R_H` (`herfindahl`), the
entropy index `R_e` (`entropyIndex`) and the Encaoua–Jacquemin family `Σ αᵢ h(αᵢ)` (`ejIndex`).

* The Encaoua–Jacquemin properties: (a) `EJSymmetric`, (b) the Lorenz condition in footnote 17's
  majorization form `EJLorenz` (with `Majorizes`: `Rₘ ≥ R̃ₘ` for all `m`) and the transfer principle
  `EJTransfer`, (c) `EJEntry`. `claim_5_5_a`: the family with `h` nondecreasing and `α h(α)`
  convex (`IsEJFamily`) is symmetric, satisfies the Lorenz condition (b) in majorization form
  (Hardy–Littlewood–Pólya–Karamata), the transfer principle and (c);
  `claim_5_5_a_extremes`: it is minimal at equal shares and maximal at monopoly. `claim_5_5_b`:
  Herfindahl and entropy belong to the family. `claim_5_5_c`: `Rₘ` satisfies (a), (b), the
  transfer principle and (c); `claim_5_5_d`: for `m ≥ 1`, `Rₘ` is not of the form
  `Σ αᵢ h(αᵢ)` for any `h`. `footnote_5_17_a`, `footnote_5_17_b`: the Lorenz criterion implies
  the transfer principle and gives the minimum at equal shares, the maximum at monopoly;
  `footnote_5_17_c`: conversely, a symmetric index with the transfer principle satisfies the
  Lorenz criterion (Muirhead's lemma, `ci_muirhead_sorted`), and symmetry is needed
  (`footnote_5_17_c_needs_symmetry`).
* Symmetric firms `claim_5_5_e`; Bertrand with `n ≥ 2` firms (`claim_5_5_f`, MWG's
  `exercise_12_C_1`); Cournot profitability falls with `n` (`claim_5_5_g`, from `claim_5_4_o`).
* Cowling–Waterson `eq_5_14` (with `eq_5_14_printed_false`), `eq_5_15` (with
  `eq_5_15_instance`), `exercise_5_6_i`, `exercise_5_6_ii`; Demsetz's Bertrand argument
  `claim_5_5_h` (from `exercise_5_1`); `exercise_5_7`, `exercise_5_7_spread`,
  `exercise_5_7_lorenz`; Cournot welfare rises with `n` (`claim_5_5_i`); `exercise_5_8_i`
  (`ciWelfare`, first-order change as a directional derivative), `exercise_5_8_ii`
  (Cauchy–Schwarz bound `(p√k/ε)√R_H`, attained).

Departures (see the corrections file): the elasticity in (5.14), Exercise 5.6 and Exercise 5.8 is
the true elasticity `ε = −P/(P'Q)` (as in `eq_5_6`); with the printed `ε ≡ −(P'/P)Q`, (5.14) is
false (`eq_5_14_printed_false`). Footnote 17's "transfer principle implies the Lorenz criterion"
holds for symmetric indices (property (a)) and fails without symmetry.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower MWG.NoncooperativeGames MWG.SimultaneousMoveGames

/-! ### Market shares and the three indices (pp. 221-222) -/

/-- Firm `i`'s market share `αᵢ = qᵢ/Q`, `Q = Σⱼ qⱼ` (Tirole, p. 221). -/
noncomputable def marketShare {ι : Type*} [Fintype ι] (q : ι → ℝ) (i : ι) : ℝ :=
  q i / ∑ j, q j

/-- A vector of market shares: nonnegative, summing to one. -/
def IsShares {ι : Type*} [Fintype ι] (α : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

/-- Market shares of nonnegative outputs with positive total output are shares. -/
theorem marketShare_isShares {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hQ : 0 < ∑ j, q j) : IsShares (marketShare q) := by
  refine ⟨fun i => div_nonneg (hq i) hQ.le, ?_⟩
  simp only [marketShare, ← Finset.sum_div]
  exact div_self hQ.ne'

/-- The **`m`-firm concentration ratio** `Rₘ` (Tirole, p. 221): the largest total share of at
most `m` firms. For shares ordered `α₁ ≥ ⋯ ≥ αₙ` this is `α₁ + ⋯ + αₘ` (`concRatio_antitone`);
this form needs no ordering and is invariant under relabelling. -/
noncomputable def concRatio {ι : Type*} [Fintype ι] (α : ι → ℝ) (m : ℕ) : ℝ :=
  (Finset.univ.filter (fun s : Finset ι => s.card ≤ m)).sup' ⟨∅, by simp⟩
    (fun s => ∑ i ∈ s, α i)

/-- The **Herfindahl index** `R_H = Σ αᵢ²` (Tirole, p. 221). -/
def herfindahl {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ := ∑ i, α i ^ 2

/-- The **entropy index** `R_e = Σ αᵢ ln αᵢ` (Tirole, p. 222). -/
noncomputable def entropyIndex {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  ∑ i, α i * Real.log (α i)

/-- The Encaoua–Jacquemin family `R(α) = Σ αᵢ h(αᵢ)` (Tirole, p. 222). -/
def ejIndex {ι : Type*} [Fintype ι] (h : ℝ → ℝ) (α : ι → ℝ) : ℝ := ∑ i, α i * h (α i)

variable {ι : Type*} [Fintype ι]

theorem ci_sum_le_concRatio (α : ι → ℝ) {m : ℕ} {s : Finset ι} (hs : s.card ≤ m) :
    ∑ i ∈ s, α i ≤ concRatio α m :=
  Finset.le_sup' (fun s : Finset ι => ∑ i ∈ s, α i)
    (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)

theorem ci_concRatio_le (α : ι → ℝ) {m : ℕ} {b : ℝ}
    (h : ∀ s : Finset ι, s.card ≤ m → ∑ i ∈ s, α i ≤ b) : concRatio α m ≤ b :=
  Finset.sup'_le _ _ fun s hs => h s (Finset.mem_filter.1 hs).2

theorem ci_concRatio_nonneg (α : ι → ℝ) (m : ℕ) : 0 ≤ concRatio α m := by
  have := ci_sum_le_concRatio α (m := m) (s := ∅) (by simp)
  simpa using this

theorem ci_concRatio_le_one {α : ι → ℝ} (hα : IsShares α) (m : ℕ) : concRatio α m ≤ 1 :=
  ci_concRatio_le α fun s _ => hα.2 ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hα.1 i

/-- Relabelling the firms does not change `Rₘ`. -/
theorem ci_concRatio_comp (α : ι → ℝ) (σ : Equiv.Perm ι) (m : ℕ) :
    concRatio (α ∘ σ) m = concRatio α m := by
  have key : ∀ (β : ι → ℝ) (τ : Equiv.Perm ι), concRatio β m ≤ concRatio (β ∘ τ) m := by
    intro β τ
    refine ci_concRatio_le β fun s hs => ?_
    have e : ∑ i ∈ s.map τ.symm.toEmbedding, (β ∘ τ) i = ∑ i ∈ s, β i := by
      rw [Finset.sum_map]
      simp
    rw [← e]
    exact ci_sum_le_concRatio _ (by rwa [Finset.card_map])
  refine le_antisymm ?_ (key α σ)
  have := key (α ∘ σ) σ.symm
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

/-- **Bridge** (Tirole, p. 221): for nonnegative shares ordered `α₀ ≥ α₁ ≥ ⋯`, `Rₘ` is the sum
of the first `m` shares, Tirole's `Σᵢ₌₁ᵐ αᵢ`. -/
theorem concRatio_antitone {n : ℕ} {α : Fin n → ℝ} (hα : Antitone α) (hnn : ∀ i, 0 ≤ α i)
    (m : ℕ) : concRatio α m = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), α i := by
  set s0 := Finset.univ.filter (fun i : Fin n => (i : ℕ) < m) with hs0
  have hcard : s0.card = min n m := Fin.card_filter_val_lt
  refine le_antisymm (ci_concRatio_le α fun s hs => ?_)
    (ci_sum_le_concRatio α (by rw [hcard]; exact min_le_right _ _))
  rw [← Finset.sum_inter_add_sum_sdiff s s0, ← Finset.sum_inter_add_sum_sdiff s0 s,
    Finset.inter_comm s0 s]
  refine add_le_add le_rfl ?_
  rcases (s \ s0).eq_empty_or_nonempty with he | ⟨j, hj⟩
  · rw [he, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => hnn i
  have hj' := Finset.mem_sdiff.1 hj
  have hjm : m ≤ (j : ℕ) := by
    by_contra hc
    exact hj'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
  have hmn : m < n := lt_of_le_of_lt hjm j.2
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
      simp [this] at hj
    · exact h0
  set i0 : Fin n := ⟨m - 1, by omega⟩ with hi0
  have hup : ∀ k ∈ s \ s0, α k ≤ α i0 := fun k hk => by
    have hk' := Finset.mem_sdiff.1 hk
    have : m ≤ (k : ℕ) := by
      by_contra hc
      exact hk'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
    exact hα (Fin.le_def.2 (by simp only [hi0]; omega))
  have hlow : ∀ k ∈ s0 \ s, α i0 ≤ α k := fun k hk => by
    have hk' := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hk).1).2
    exact hα (Fin.le_def.2 (by simp only [hi0]; omega))
  have hc1 := Finset.card_sdiff_add_card_inter s s0
  have hc2 := Finset.card_sdiff_add_card_inter s0 s
  rw [Finset.inter_comm s0 s, hcard, min_eq_right hmn.le] at hc2
  have hcc : (s \ s0).card ≤ (s0 \ s).card := by omega
  calc ∑ i ∈ s \ s0, α i ≤ (s \ s0).card • α i0 := Finset.sum_le_card_nsmul _ _ _ hup
    _ ≤ (s0 \ s).card • α i0 := by
        simp only [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) (hnn i0)
    _ ≤ ∑ i ∈ s0 \ s, α i := Finset.card_nsmul_le_sum _ _ _ hlow

/-- `Rₘ` of `N` equal shares `c ≥ 0` is `min(N, m)·c`. -/
theorem ci_concRatio_const {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    concRatio (fun _ : Fin N => c) m = (min N m : ℕ) * c := by
  rw [concRatio_antitone (fun _ _ _ => le_rfl) (fun _ => hc), Finset.sum_const,
    Fin.card_filter_val_lt, nsmul_eq_mul]

/-- `N ≥ 1` equal shares `1/N` are shares. -/
theorem ci_isShares_equal {N : ℕ} (hN : 1 ≤ N) : IsShares (fun _ : Fin N => 1 / (N : ℝ)) := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun _ => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The single-firm (monopoly) share vector: firm `i₀` has the whole market. -/
def monoShares [DecidableEq ι] (i₀ : ι) : ι → ℝ := fun k => if k = i₀ then 1 else 0

theorem ci_isShares_mono [DecidableEq ι] (i₀ : ι) : IsShares (monoShares i₀) := by
  refine ⟨fun k => by unfold monoShares; split_ifs <;> norm_num, ?_⟩
  simp [monoShares]

/-! ### The Encaoua–Jacquemin properties (p. 222 and footnote 17) -/

/-- Property (a): the index is symmetric (invariant to permutations of the shares). -/
def EJSymmetric (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), R n (α ∘ σ) = R n α

/-- Footnote 17's ordering: `α` majorizes `β` when every `m`-firm ratio of `α` is at least that
of `β` (`Rₘ ≥ R̃ₘ` for all `m`). -/
def Majorizes (α β : ι → ℝ) : Prop := ∀ m, concRatio β m ≤ concRatio α m

/-- Property (b), the Lorenz condition in footnote 17's form: if the shares `α` majorize `β`
(industries of equal size), the index is at least as high for `α`. -/
def EJLorenz (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (α β : Fin n → ℝ), IsShares α → IsShares β → Majorizes α β → R n β ≤ R n α

/-- Transfer of `δ` of the share of firm `j` to firm `i`. -/
def transferShare [DecidableEq ι] (α : ι → ℝ) (i j : ι) (δ : ℝ) : ι → ℝ :=
  fun k => α k + (if k = i then δ else 0) - (if k = j then δ else 0)

/-- The transfer principle (footnote 17): transferring part of a firm's share to a bigger firm
does not decrease the index. -/
def EJTransfer (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (α : Fin n → ℝ) (i j : Fin n) (δ : ℝ), IsShares α → i ≠ j → α j ≤ α i → 0 ≤ δ →
    δ ≤ α j → R n α ≤ R n (transferShare α i j δ)

/-- Property (c): `R(1/n, …, 1/n) ≥ R(1/(n+1), …, 1/(n+1))`. -/
def EJEntry (R : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → R (n + 1) (fun _ => 1 / ((n : ℝ) + 1)) ≤ R n (fun _ => 1 / (n : ℝ))

/-- The Encaoua–Jacquemin family's conditions on `h` (Tirole, p. 222): `h` nondecreasing (on the
possible positive shares `(0, 1]`) and `α h(α)` convex (on `[0, 1]`). -/
structure IsEJFamily (h : ℝ → ℝ) : Prop where
  mono : MonotoneOn h (Set.Ioc 0 1)
  convex : ConvexOn ℝ (Set.Icc 0 1) (fun a => a * h a)

omit [Fintype ι] in
theorem ci_sum_transferShare [DecidableEq ι] (α : ι → ℝ) (i j : ι) (δ : ℝ) (s : Finset ι) :
    ∑ k ∈ s, transferShare α i j δ k =
      ∑ k ∈ s, α k + (if i ∈ s then δ else 0) - (if j ∈ s then δ else 0) := by
  simp only [transferShare, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem ci_transferShare_isShares [DecidableEq ι] {α : ι → ℝ} (hα : IsShares α) {i j : ι}
    (hij : i ≠ j) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ α j) : IsShares (transferShare α i j δ) := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold transferShare
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, hij, ite_false]
      linarith [hα.1 k]
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ite_true, ite_false]; linarith
      · simp only [hki, hkj, ite_false]; linarith [hα.1 k]
  · rw [ci_sum_transferShare]
    simp [hα.2]

/-- A transfer from a smaller firm `j` to a bigger firm `i` raises every `Rₘ` (weakly). -/
theorem ci_concRatio_transfer [DecidableEq ι] (α : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hji : α j ≤ α i) {δ : ℝ} (hδ0 : 0 ≤ δ) (m : ℕ) :
    concRatio α m ≤ concRatio (transferShare α i j δ) m := by
  refine ci_concRatio_le α fun s hs => ?_
  by_cases hjs : j ∈ s
  · by_cases his : i ∈ s
    · have := ci_sum_le_concRatio (transferShare α i j δ) hs
      rw [ci_sum_transferShare] at this
      simp only [his, hjs, ite_true] at this
      linarith
    · set s' := insert i (s.erase j) with hs'
      have hie : i ∉ s.erase j := fun h => his (Finset.mem_of_mem_erase h)
      have hc : s'.card ≤ m := by
        rw [hs', Finset.card_insert_of_notMem hie, Finset.card_erase_of_mem hjs]
        have := Finset.card_pos.2 ⟨j, hjs⟩
        omega
      have h1 := ci_sum_le_concRatio (transferShare α i j δ) hc
      rw [ci_sum_transferShare, hs', Finset.sum_insert hie] at h1
      have hjs' : j ∉ insert i (s.erase j) := by
        simp [hij.symm]
      simp only [Finset.mem_insert_self, ite_true, hjs', ite_false] at h1
      have h2 := Finset.add_sum_erase s α hjs
      linarith
  · have := ci_sum_le_concRatio (transferShare α i j δ) hs
    rw [ci_sum_transferShare] at this
    simp only [hjs, ite_false, sub_zero] at this
    split_ifs at this <;> linarith

/-- Two-point form of convexity: moving `δ` from the smaller value `b` to the larger `a` does not
decrease `φ(a) + φ(b)`. -/
theorem ci_convex_spread {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc 0 1) φ) {a b δ : ℝ}
    (hb : δ ≤ b) (hba : b ≤ a) (hδ : 0 ≤ δ) (ha : a + δ ≤ 1) :
    φ a + φ b ≤ φ (a + δ) + φ (b - δ) := by
  rcases hδ.lt_or_eq with hδ | rfl
  · set u := a + δ
    set v := b - δ
    have huv : 0 < u - v := by simp only [u, v]; linarith
    set t := (a - v) / (u - v) with ht
    have ht0 : 0 ≤ t := div_nonneg (by simp only [v]; linarith) huv.le
    have ht1 : t ≤ 1 := (div_le_one huv).2 (by simp only [u]; linarith)
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by simp only [u]; linarith, ha⟩
    have hv : v ∈ Set.Icc (0 : ℝ) 1 := ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩
    have e1 : t • u + (1 - t) • v = a := by
      simp only [smul_eq_mul, ht]; field_simp; ring
    have e2 : (1 - t) • u + t • v = b := by
      simp only [smul_eq_mul, ht]; field_simp; simp only [u, v]; ring
    have c1 : φ (t • u + (1 - t) • v) ≤ t • φ u + (1 - t) • φ v :=
      hφ.2 hu hv ht0 (by linarith) (by ring)
    have c2 : φ ((1 - t) • u + t • v) ≤ (1 - t) • φ u + t • φ v :=
      hφ.2 hu hv (by linarith) ht0 (by ring)
    rw [e1] at c1
    rw [e2] at c2
    simp only [smul_eq_mul] at c1 c2
    linarith
  · simp

/-- `Σ_k φ(α'_k)` after a transfer between two distinct firms changes only two terms. -/
theorem ci_sum_transfer_diff [DecidableEq ι] (φ : ℝ → ℝ) (α : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (δ : ℝ) :
    ∑ k, φ (transferShare α i j δ k) - ∑ k, φ (α k) =
      (φ (α i + δ) - φ (α i)) + (φ (α j - δ) - φ (α j)) := by
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add i j hij]
  · simp [transferShare, hij, hij.symm]
  · rintro k ⟨hki, hkj⟩
    simp [transferShare, hki, hkj]

/-! ### Footnote 17: the transfer principle implies the Lorenz criterion (Muirhead's lemma) -/

/-- The sum of the first `m` coordinates of `v` (for ordered shares, `Rₘ`). -/
def ciPartial {n : ℕ} (v : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), v i

theorem ci_partial_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    ciPartial v ((i : ℕ) + 1) = ciPartial v i + v i := by
  unfold ciPartial
  have e : Finset.univ.filter (fun x : Fin n => (x : ℕ) < i + 1) =
      insert i (Finset.univ.filter (fun x : Fin n => (x : ℕ) < i)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [e, Finset.sum_insert (by simp), add_comm]

/-- Sorting a vector decreasingly. -/
theorem ci_sort_antitone {n : ℕ} (α : Fin n → ℝ) :
    Antitone (α ∘ (Fin.revPerm.trans (Tuple.sort α))) := by
  intro i j hij
  have := Tuple.monotone_sort α (Fin.rev_le_rev.2 hij)
  simpa using this

/-- One Robin Hood step (Muirhead's lemma, Hardy–Littlewood–Pólya): for decreasingly ordered
shares with `α` majorizing `β` and `α ≠ β`, a transfer `δ > 0` from a firm `j` to a smaller
firm `k > j` keeps the order and the majorization, and makes one more coordinate agree. -/
theorem ci_muirhead_sorted {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hT : EJTransfer R) {n : ℕ} :
    ∀ (N : ℕ) (α β : Fin n → ℝ), (Finset.univ.filter (fun i => α i ≠ β i)).card ≤ N →
      IsShares α → IsShares β → Antitone α → Antitone β →
      (∀ m, ciPartial β m ≤ ciPartial α m) → R n β ≤ R n α := by
  intro N
  induction N with
  | zero =>
    intro α β hc _ _ _ _ _
    have hab : α = β := funext fun i => by
      by_contra h
      have hi : i ∈ Finset.univ.filter (fun i => α i ≠ β i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
    rw [hab]
  | succ N ih =>
    intro α β hc hα hβ haα haβ hP
    by_cases hab : α = β
    · rw [hab]
    have hex : ∃ i, β i < α i := by
      by_contra hne
      push Not at hne
      apply hab
      have hs : ∑ i, (β i - α i) = 0 := by
        rw [Finset.sum_sub_distrib, hα.2, hβ.2, sub_self]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hne i))).1 hs
      funext i
      linarith [this i (Finset.mem_univ _)]
    set Sj := Finset.univ.filter (fun i => β i < α i) with hSj
    have hSjne : Sj.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, by simp [hSj, hi]⟩
    set j := Sj.max' hSjne with hj
    have hjlt : β j < α j := (Finset.mem_filter.1 (Finset.max'_mem Sj hSjne)).2
    have hjmax : ∀ i, j < i → α i ≤ β i := fun i hi => by
      by_contra h
      push Not at h
      have : i ≤ j := Finset.le_max' Sj i (by simp [hSj, h])
      exact absurd hi (not_lt.2 this)
    -- some later coordinate where `α` is below `β`
    have hP1 : ciPartial β ((j : ℕ) + 1) < ciPartial α ((j : ℕ) + 1) := by
      rw [ci_partial_succ, ci_partial_succ]
      linarith [hP j]
    have hsa := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) < (j : ℕ) + 1) α
    have hsb := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) < (j : ℕ) + 1) β
    have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < (j : ℕ) + 1), α i <
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < (j : ℕ) + 1), β i := by
      unfold ciPartial at hP1
      linarith [hα.2, hβ.2]
    obtain ⟨k0, hk0, hk0'⟩ := Finset.exists_lt_of_sum_lt hlt
    set Sk := Finset.univ.filter (fun i => j < i ∧ α i < β i) with hSk
    have hk0j : j < k0 := by
      have := (Finset.mem_filter.1 hk0).2
      exact Fin.lt_def.2 (by omega)
    have hSkne : Sk.Nonempty := ⟨k0, by simp [hSk, hk0j, hk0']⟩
    set k := Sk.min' hSkne with hk
    have hkmem := (Finset.mem_filter.1 (Finset.min'_mem Sk hSkne)).2
    have hjk : j < k := hkmem.1
    have hklt : α k < β k := hkmem.2
    have hmid : ∀ i, j < i → i < k → α i = β i := fun i h1 h2 => by
      refine le_antisymm (hjmax i h1) ?_
      by_contra h
      push Not at h
      have : k ≤ i := Finset.min'_le Sk i (by simp [hSk, h1, h])
      exact absurd h2 (not_lt.2 this)
    -- the transfer
    set δ := min (α j - β j) (β k - α k) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ α j - β j := min_le_left _ _
    have hδ2 : δ ≤ β k - α k := min_le_right _ _
    have hjk' : j ≠ k := hjk.ne
    set α' := transferShare α k j δ with hα'
    have ej : α' j = α j - δ := by simp [hα', transferShare, hjk']
    have ek : α' k = α k + δ := by simp [hα', transferShare, hjk'.symm]
    have eo : ∀ x, x ≠ j → x ≠ k → α' x = α x := fun x h1 h2 => by
      simp [hα', transferShare, h1, h2]
    have hβ0 := hβ.1 j
    have hα'S : IsShares α' := ci_transferShare_isShares hα hjk'.symm hδ0.le (by linarith)
    have hback : transferShare α' j k δ = α := by
      funext x
      simp only [hα', transferShare]
      ring
    have hCkj : α' k ≤ α' j := by
      have := haβ hjk.le
      rw [ej, ek]
      linarith
    have hstep : R n α' ≤ R n α := by
      have := hT n α' j k δ hα'S hjk' hCkj hδ0.le (by rw [ek]; linarith [hα.1 k])
      rwa [hback] at this
    -- `α'` is ordered
    have hanti : Antitone α' := by
      intro a b hab'
      by_cases haj : a = j
      · rw [haj] at hab' ⊢
        by_cases hbj : b = j
        · rw [hbj]
        by_cases hbk : b = k
        · rw [hbk]; exact hCkj
        have hab2 : j < b := lt_of_le_of_ne hab' (Ne.symm hbj)
        rw [eo b hbj hbk]
        rcases lt_or_gt_of_ne hbk with hbk' | hbk'
        · rw [hmid b hab2 hbk', ej]
          linarith [haβ hab']
        · have := haα hbk'.le
          linarith [hCkj, ek]
      by_cases hak : a = k
      · rw [hak] at hab' ⊢
        by_cases hbk : b = k
        · rw [hbk]
        have hbj : b ≠ j := fun h => by
          rw [h] at hab'
          exact absurd hjk (not_lt.2 hab')
        rw [eo b hbj hbk, ek]
        linarith [haα hab']
      rw [eo a haj hak]
      by_cases hbj : b = j
      · rw [hbj, ej]
        rw [hbj] at hab'
        linarith [haα hab']
      by_cases hbk : b = k
      · rw [hbk]
        rw [hbk] at hab'
        rcases lt_or_gt_of_ne haj with haj' | haj'
        · linarith [haα haj'.le, hCkj, ej]
        · have hak' : a < k := lt_of_le_of_ne hab' hak
          rw [hmid a haj' hak', ek]
          linarith [haβ hab']
      rw [eo b hbj hbk]
      exact haα hab'
    -- the majorization is kept
    have hdiff : ∀ m, ciPartial α m - ciPartial β m =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), (α i - β i) := fun m => by
      unfold ciPartial
      rw [Finset.sum_sub_distrib]
    have hP' : ∀ m, ciPartial β m ≤ ciPartial α' m := by
      intro m
      have e := ci_sum_transferShare α k j δ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m))
      have e' : ciPartial α' m = ciPartial α m +
          (if (k : ℕ) < m then δ else 0) - (if (j : ℕ) < m then δ else 0) := by
        unfold ciPartial
        rw [hα', e]
        simp
      rw [e']
      have hjk2 : (j : ℕ) < k := hjk
      by_cases hjm : (j : ℕ) < m
      · by_cases hkm : (k : ℕ) < m
        · simp only [hjm, hkm, ↓reduceIte]
          linarith [hP m]
        · simp only [hjm, hkm, ↓reduceIte]
          have h1 : ciPartial α m - ciPartial β m =
              ciPartial α ((j : ℕ) + 1) - ciPartial β ((j : ℕ) + 1) := by
            rw [hdiff, hdiff]
            refine (Finset.sum_subset (fun x hx => ?_) (fun x hx hx' => ?_)).symm
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              omega
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
              rw [hmid x (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega)), sub_self]
          rw [ci_partial_succ, ci_partial_succ] at h1
          linarith [hP j]
      · have hkm : ¬ (k : ℕ) < m := by omega
        simp only [hjm, hkm, ↓reduceIte]
        linarith [hP m]
    -- fewer disagreements
    have hcard : (Finset.univ.filter (fun i => α' i ≠ β i)).card <
        (Finset.univ.filter (fun i => α i ≠ β i)).card := by
      have hsub : Finset.univ.filter (fun i => α' i ≠ β i) ⊆
          Finset.univ.filter (fun i => α i ≠ β i) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hxj : x = j
        · rw [hxj]; exact hjlt.ne'
        by_cases hxk : x = k
        · rw [hxk]; exact hklt.ne
        rwa [eo x hxj hxk] at hx
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2 ?_)
      rcases le_total (α j - β j) (β k - α k) with hm | hm
      · refine ⟨j, by simp [hjlt.ne'], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [ej, hδ, min_eq_left hm]
        ring
      · refine ⟨k, by simp [hklt.ne], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [ek, hδ, min_eq_right hm]
        ring
    exact (ih α' β (by omega) hα'S hβ hanti haβ hP').trans hstep

/-- Sorting decreasingly turns `Rₘ` into the sum of the first `m` coordinates. -/
theorem ci_concRatio_sorted {n : ℕ} {α : Fin n → ℝ} (hα : IsShares α) (m : ℕ) :
    ciPartial (α ∘ (Fin.revPerm.trans (Tuple.sort α))) m = concRatio α m := by
  rw [← ci_concRatio_comp α (Fin.revPerm.trans (Tuple.sort α)) m,
    concRatio_antitone (ci_sort_antitone α) (fun i => hα.1 _)]
  rfl

theorem ci_isShares_comp {n : ℕ} {α : Fin n → ℝ} (hα : IsShares α) (σ : Equiv.Perm (Fin n)) :
    IsShares (α ∘ σ) :=
  ⟨fun i => hα.1 _, by rw [← hα.2]; exact Equiv.sum_comp σ α⟩

/-- **Footnote 17** (Tirole, p. 222), the converse ("transfer principle ⇒ Lorenz criterion"),
for symmetric indices (property (a)): a symmetric index satisfying the transfer principle
satisfies the Lorenz criterion. Muirhead's lemma: if `α` majorizes `β`, then `α` is reached from
`β` by finitely many transfers from smaller to bigger firms (`ci_muirhead_sorted`). -/
theorem footnote_5_17_c {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hS : EJSymmetric R)
    (hT : EJTransfer R) : EJLorenz R := by
  intro n α β hα hβ hmaj
  set σ := Fin.revPerm.trans (Tuple.sort α)
  set τ := Fin.revPerm.trans (Tuple.sort β)
  rw [← hS n α σ, ← hS n β τ]
  refine ci_muirhead_sorted hT _ (α ∘ σ) (β ∘ τ) le_rfl (ci_isShares_comp hα σ)
    (ci_isShares_comp hβ τ) (ci_sort_antitone α) (ci_sort_antitone β) fun m => ?_
  rw [ci_concRatio_sorted hα, ci_concRatio_sorted hβ]
  exact hmaj m

/-- A non-symmetric index used to show that footnote 17's converse needs symmetry: the
two-firm ratio `R₁` plus one when the first of two firms is strictly bigger. -/
noncomputable def ciAsymIndex (n : ℕ) (α : Fin n → ℝ) : ℝ :=
  concRatio α 1 + if h : n = 2 then
    (if α (Fin.cast h.symm 1) < α (Fin.cast h.symm 0) then 1 else 0) else 0

/-- **Footnote 17** (Tirole, p. 222), as printed the converse fails without symmetry: the index
`ciAsymIndex` satisfies the transfer principle but not the Lorenz criterion (the shares
`(0.6, 0.4)` and `(0.4, 0.6)` majorize each other but get different values). -/
theorem footnote_5_17_c_needs_symmetry :
    EJTransfer ciAsymIndex ∧ ¬ EJLorenz ciAsymIndex := by
  refine ⟨fun n α i j δ hα hij hji hδ0 hδ => ?_, fun hL => ?_⟩
  · have h1 := ci_concRatio_transfer α hij hji hδ0 1
    unfold ciAsymIndex
    by_cases hn : n = 2
    · subst hn
      simp only [↓reduceDIte]
      have key : (if α 1 < α 0 then (1 : ℝ) else 0) ≤
          if transferShare α i j δ 1 < transferShare α i j δ 0 then 1 else 0 := by
        have hc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
          fin_cases i <;> fin_cases j <;> simp_all
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have e0 : transferShare α 0 1 δ 0 = α 0 + δ := by simp [transferShare]
          have e1 : transferShare α 0 1 δ 1 = α 1 - δ := by simp [transferShare]
          rw [e0, e1]
          split_ifs with ha hb
          · exact le_rfl
          · exact absurd (by linarith) hb
          · exact zero_le_one
          · exact le_rfl
        · have e0 : transferShare α 1 0 δ 0 = α 0 - δ := by simp [transferShare]
          have e1 : transferShare α 1 0 δ 1 = α 1 + δ := by simp [transferShare]
          rw [e0, e1]
          split_ifs with ha hb
          · exact le_rfl
          · linarith
          · exact zero_le_one
          · exact le_rfl
      simpa using add_le_add h1 key
    · simp only [hn, ↓reduceDIte, add_zero]
      exact h1
  · set α : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    have hα : IsShares α := ⟨fun i => by fin_cases i <;> norm_num [α], by
      simp [α, Fin.sum_univ_two]; norm_num⟩
    have hβc : α ∘ Equiv.swap 0 1 = ![2 / 5, 3 / 5] := by
      funext i; fin_cases i <;> simp [α]
    have hβ : IsShares (![2 / 5, 3 / 5] : Fin 2 → ℝ) := hβc ▸ ci_isShares_comp hα _
    have hmaj : Majorizes (![2 / 5, 3 / 5] : Fin 2 → ℝ) α := fun m => by
      rw [← hβc, ci_concRatio_comp]
    have := hL 2 _ α hβ hα hmaj
    have hc : concRatio (![2 / 5, 3 / 5] : Fin 2 → ℝ) 1 = concRatio α 1 := by
      rw [← hβc, ci_concRatio_comp]
    unfold ciAsymIndex at this
    simp only [↓reduceDIte, hc, α] at this
    norm_num at this

/-! ### The family `Σ αᵢ h(αᵢ)` satisfies the properties (p. 222) -/

/-- **Claim** (Tirole, §5.5, p. 222), Encaoua and Jacquemin: every index
`R(α) = Σ αᵢ h(αᵢ)` with `h` nondecreasing and `α h(α)` convex is (a) symmetric, (b) satisfies
the Lorenz condition in footnote 17's majorization form (if `α` majorizes `α̃`, then
`Σ αᵢ h(αᵢ) ≥ Σ α̃ᵢ h(α̃ᵢ)`: the Hardy–Littlewood–Pólya–Karamata inequality, here via Muirhead's
lemma `footnote_5_17_c`) and the transfer principle, and (c) decreases from `n` to `n + 1`
symmetric firms. -/
theorem claim_5_5_a {h : ℝ → ℝ} (hh : IsEJFamily h) :
    EJSymmetric (fun _ α => ejIndex h α) ∧ EJLorenz (fun _ α => ejIndex h α) ∧
      EJTransfer (fun _ α => ejIndex h α) ∧ EJEntry (fun _ α => ejIndex h α) := by
  have hS : EJSymmetric (fun _ α => ejIndex h α) := fun n α σ =>
    Equiv.sum_comp σ (fun k => α k * h (α k))
  have hT : EJTransfer (fun _ α => ejIndex h α) := by
    intro n α i j δ hα hij hji hδ0 hδ
    have hpair : α i + α j ≤ 1 := by
      rw [← hα.2, ← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => hα.1 k
    have key := ci_convex_spread hh.convex hδ hji hδ0 (by linarith)
    have hd := ci_sum_transfer_diff (fun a => a * h a) α hij δ
    simp only [ejIndex] at hd ⊢
    linarith
  refine ⟨hS, footnote_5_17_c hS hT, hT, fun n hn => ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [ejIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : h (1 / ((n : ℝ) + 1)) ≤ h (1 / (n : ℝ)) :=
      hh.mono ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
        ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hn)⟩
        (one_div_le_one_div_of_le hn' (by linarith))
    push_cast
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel (by positivity),
      mul_one_div_cancel hn'.ne', one_mul, one_mul]
    exact hm

/-- **Claim** (Tirole, §5.5, p. 222 with footnote 17), for the family `Σ αᵢ h(αᵢ)`: with `N ≥ 1`
firms the index is minimal at equal shares and maximal when a single firm has the whole
market (Jensen's inequality and convexity of `α h(α)` with `0·h(0) = 0`). -/
theorem claim_5_5_a_extremes [DecidableEq ι] {h : ℝ → ℝ} (hh : IsEJFamily h)
    (hN : 1 ≤ Fintype.card ι) {α : ι → ℝ} (hα : IsShares α) (i₀ : ι) :
    ejIndex h (fun _ : ι => 1 / (Fintype.card ι : ℝ)) ≤ ejIndex h α ∧
      ejIndex h α ≤ ejIndex h (monoShares i₀) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN' : (0 : ℝ) < N := by simp only [hNdef]; exact_mod_cast hN
  have hmem : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨hα.1 i, by
    rw [← hα.2]
    exact Finset.single_le_sum (fun k _ => hα.1 k) (Finset.mem_univ i)⟩
  refine ⟨?_, ?_⟩
  · have hj := hh.convex.map_sum_le (t := Finset.univ) (w := fun _ => 1 / N) (p := α)
      (fun _ _ => by positivity) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]; field_simp)
      (fun i _ => hmem i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hα.2, mul_one] at hj
    simp only [ejIndex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]
    rw [← mul_assoc, mul_one_div_cancel hN'.ne', one_mul]
    exact le_of_mul_le_mul_left hj (by positivity)
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hle : ∀ i, α i * h (α i) ≤ α i * (1 * h 1) := fun i => by
      have c : (fun a => a * h a) ((1 - α i) • 0 + α i • 1) ≤
          (1 - α i) • (fun a => a * h a) 0 + α i • (fun a => a * h a) 1 :=
        hh.convex.2 h0 h1 (by linarith [(hmem i).2]) (hα.1 i) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_mul] at c
      simpa using c
    have hmono : ejIndex h (monoShares i₀) = 1 * h 1 := by
      simp only [ejIndex]
      rw [Fintype.sum_eq_single i₀ fun k hk => by simp [monoShares, hk]]
      simp [monoShares]
    rw [hmono]
    calc ejIndex h α ≤ ∑ i, α i * (1 * h 1) := Finset.sum_le_sum fun i _ => hle i
      _ = 1 * h 1 := by rw [← Finset.sum_mul, hα.2, one_mul]

/-- **Claim** (Tirole, §5.5, p. 222): the Herfindahl index (`h(α) = α`) and the entropy index
(`h(α) = ln α`) belong to the Encaoua–Jacquemin family. -/
theorem claim_5_5_b :
    IsEJFamily id ∧ IsEJFamily Real.log ∧ (∀ α : ι → ℝ, herfindahl α = ejIndex id α) ∧
      ∀ α : ι → ℝ, entropyIndex α = ejIndex Real.log α := by
  refine ⟨⟨fun _ _ _ _ h => h, ?_⟩, ⟨?_, ?_⟩, fun α => ?_, fun α => rfl⟩
  · have e : (fun a : ℝ => a * id a) = fun a => a ^ 2 := by funext a; simp [sq]
    rw [e]
    exact (convexOn_pow 2).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  · exact Real.strictMonoOn_log.monotoneOn.mono fun x hx => hx.1
  · exact Real.convexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  · simp [herfindahl, ejIndex, sq]

/-! ### The `m`-firm ratio satisfies the properties but is not in the family (p. 222) -/

/-- **Claim** (Tirole, §5.5, p. 222): for every `m`, the `m`-firm concentration ratio `Rₘ`
satisfies the Encaoua–Jacquemin properties: (a) symmetry, (b) the Lorenz condition (footnote
17), the transfer principle, and (c) `Rₘ(1/n, …) ≥ Rₘ(1/(n+1), …)`. -/
theorem claim_5_5_c (m : ℕ) :
    EJSymmetric (fun _ α => concRatio α m) ∧ EJLorenz (fun _ α => concRatio α m) ∧
      EJTransfer (fun _ α => concRatio α m) ∧ EJEntry (fun _ α => concRatio α m) := by
  refine ⟨fun n α σ => ci_concRatio_comp α σ m, fun n α β _ _ hmaj => hmaj m,
    fun n α i j δ _ hij hji hδ0 _ => ci_concRatio_transfer α hij hji hδ0 m, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only
  rw [ci_concRatio_const (by positivity), ci_concRatio_const (by positivity)]
  rcases le_or_gt m n with hmn | hmn
  · rw [min_eq_right (by omega : m ≤ n + 1), min_eq_right hmn]
    rw [← div_eq_mul_one_div, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) hn' (by linarith)
  · rw [min_eq_left (by omega : n + 1 ≤ m), min_eq_left hmn.le]
    push_cast
    rw [mul_one_div_cancel (by positivity), mul_one_div_cancel hn'.ne']

/-- **Claim** (Tirole, §5.5, p. 222): for `m ≥ 1` the `m`-firm concentration ratio does not
belong to the family: there is no function `h` at all (monotone or not) with
`Rₘ(α) = Σ αᵢ h(αᵢ)` for all share vectors and all numbers of firms. Three share vectors give
a contradiction: `m + 1` equal shares, `m` shares `1/(m+1)` with two shares `1/(2(m+1))`, and
`2(m+1)` equal shares. -/
theorem claim_5_5_d {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ h : ℝ → ℝ, ∀ n (α : Fin n → ℝ), IsShares α → concRatio α m = ejIndex h α := by
  rintro ⟨h, hh⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set a : ℝ := 1 / ((m : ℝ) + 1) with ha
  set b : ℝ := 1 / (2 * ((m : ℝ) + 1)) with hb
  have hconst : ∀ N : ℕ, 1 ≤ N → concRatio (fun _ : Fin N => 1 / (N : ℝ)) m =
      ejIndex h (fun _ : Fin N => 1 / (N : ℝ)) := fun N hN => hh N _ (ci_isShares_equal hN)
  have hej : ∀ (N : ℕ) (c : ℝ), ejIndex h (fun _ : Fin N => c) = N * (c * h c) := by
    intro N c
    simp [ejIndex]
  -- vector 1: m + 1 equal shares
  have E1 := hconst (m + 1) (by omega)
  rw [ci_concRatio_const (by positivity), hej, min_eq_right (by omega)] at E1
  push_cast at E1
  -- vector 3: 2(m+1) equal shares
  have E3 := hconst (2 * (m + 1)) (by omega)
  rw [ci_concRatio_const (by positivity), hej, min_eq_right (by omega)] at E3
  push_cast at E3
  -- vector 2
  set v : Fin (m + 2) → ℝ := fun i => if (i : ℕ) < m then a else b with hv
  have hab : b ≤ a := by
    rw [ha, hb]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hvnn : ∀ i, 0 ≤ v i := fun i => by
    simp only [hv]; split_ifs <;> positivity
  have hcardp : (Finset.univ.filter (fun i : Fin (m + 2) => (i : ℕ) < m)).card = m := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hcardn : (Finset.univ.filter (fun i : Fin (m + 2) => ¬ (i : ℕ) < m)).card = 2 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m + 2)))) (fun i : Fin (m + 2) => (i : ℕ) < m)
    rw [hcardp, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsumv : ∀ g : ℝ → ℝ, ∑ i, g (v i) = m * g a + 2 * g b := by
    intro g
    have e : ∀ i, g (v i) = if (i : ℕ) < m then g a else g b := fun i => by
      simp only [hv]; split_ifs <;> rfl
    simp only [e]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcardp, hcardn]
    simp
  have hvs : IsShares v := by
    refine ⟨hvnn, ?_⟩
    have := hsumv id
    simp only [id] at this
    rw [this, ha, hb]
    field_simp
  have hanti : Antitone v := by
    intro i j hij
    simp only [hv]
    have : (i : ℕ) ≤ j := hij
    split_ifs <;> first | exact le_rfl | exact hab | omega
  have E2 := hh (m + 2) v hvs
  rw [concRatio_antitone hanti hvnn] at E2
  have hs0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => (i : ℕ) < m), v i = m * a := by
    rw [Finset.sum_congr rfl (g := fun _ => a) fun i hi => by
      simp only [hv, (Finset.mem_filter.1 hi).2, ite_true]]
    rw [Finset.sum_const, hcardp, nsmul_eq_mul]
  rw [hs0] at E2
  have E2' : (m : ℝ) * a = m * (a * h a) + 2 * (b * h b) := by
    rw [E2]; exact hsumv (fun x => x * h x)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hx : h a = m / ((m : ℝ) + 1) := by
    rw [ha]; field_simp at E1 ⊢; linarith
  have hy : h b = m / (2 * ((m : ℝ) + 1)) := by
    rw [hb]; field_simp at E3 ⊢; linarith
  rw [hx, hy, ha, hb] at E2'
  field_simp at E2'
  nlinarith

/-! ### Footnote 17: consequences of the Lorenz condition -/

/-- Sorting: equal shares are majorized by any share vector (the `m` biggest shares make up at
least the fraction `min(n, m)/n` of the market). -/
theorem ci_concRatio_equal_le {n : ℕ} (hn : 1 ≤ n) {α : Fin n → ℝ} (hα : IsShares α) (m : ℕ) :
    concRatio (fun _ : Fin n => 1 / (n : ℝ)) m ≤ concRatio α m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort α) with hσ
  set β := α ∘ σ with hβ
  have hβa : Antitone β := by
    intro i j hij
    have := Tuple.monotone_sort α (Fin.rev_le_rev.2 hij)
    simpa [hβ, hσ] using this
  have hβn : ∀ i, 0 ≤ β i := fun i => hα.1 _
  have hβs : ∑ i, β i = 1 := by rw [hβ, ← hα.2]; exact Equiv.sum_comp σ α
  rw [← ci_concRatio_comp α σ m, ci_concRatio_const (by positivity), concRatio_antitone hβa hβn]
  set s0 := Finset.univ.filter (fun i : Fin n => (i : ℕ) < m) with hs0
  have hcard : s0.card = min n m := Fin.card_filter_val_lt
  have hsplit := Finset.sum_add_sum_compl s0 β
  rw [hβs] at hsplit
  have hA0 : 0 ≤ ∑ i ∈ s0, β i := Finset.sum_nonneg fun i _ => hβn i
  have hB0 : 0 ≤ ∑ i ∈ s0ᶜ, β i := Finset.sum_nonneg fun i _ => hβn i
  rcases le_or_gt n m with hnm | hmn
  · have hc : s0ᶜ.card = 0 := by
      rw [Finset.card_compl, hcard, Fintype.card_fin, min_eq_left hnm, Nat.sub_self]
    rw [Finset.card_eq_zero.1 hc, Finset.sum_empty] at hsplit
    have hA1 : ∑ i ∈ s0, β i = 1 := by linarith
    rw [min_eq_left hnm, hA1, mul_one_div_cancel hn'.ne']
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simpa using hA0
  set i0 : Fin n := ⟨m - 1, by omega⟩ with hi0
  have hlow : ∀ k ∈ s0, β i0 ≤ β k := fun k hk => by
    have := (Finset.mem_filter.1 hk).2
    exact hβa (Fin.le_def.2 (by simp only [hi0]; omega))
  have hup : ∀ k ∈ s0ᶜ, β k ≤ β i0 := fun k hk => by
    have : ¬ (k : ℕ) < m := fun h => (Finset.mem_compl.1 hk) (Finset.mem_filter.2 ⟨by simp, h⟩)
    exact hβa (Fin.le_def.2 (by simp only [hi0]; omega))
  have hA := Finset.card_nsmul_le_sum s0 β (β i0) hlow
  have hB := Finset.sum_le_card_nsmul s0ᶜ β (β i0) hup
  have hcc : s0ᶜ.card = n - m := by
    rw [Finset.card_compl, hcard, Fintype.card_fin, min_eq_right hmn.le]
  rw [hcard, min_eq_right hmn.le, nsmul_eq_mul] at hA
  rw [hcc, nsmul_eq_mul, Nat.cast_sub hmn.le] at hB
  rw [min_eq_right hmn.le]
  have hm' : (m : ℝ) < n := by exact_mod_cast hmn
  have key : (m : ℝ) ≤ n * ∑ i ∈ s0, β i := by
    nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ n - m),
      mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ m)]
  rw [← div_eq_mul_one_div, div_le_iff₀ hn']
  linarith

/-- Any share vector is majorized by the single-firm vector. -/
theorem ci_concRatio_le_mono [DecidableEq ι] {α : ι → ℝ} (hα : IsShares α) (i₀ : ι) (m : ℕ) :
    concRatio α m ≤ concRatio (monoShares i₀) m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    refine (ci_concRatio_le α fun s hs => ?_).trans (ci_concRatio_nonneg _ 0)
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hs), Finset.sum_empty]
  · refine (ci_concRatio_le_one hα m).trans ?_
    have := ci_sum_le_concRatio (monoShares i₀) (m := m) (s := {i₀})
      (by rw [Finset.card_singleton]; exact h0)
    simpa [monoShares] using this

/-- **Footnote 17** (Tirole, p. 222), first consequence: the Lorenz criterion implies the transfer
principle (a transfer of part of a firm's share to a bigger firm does not decrease the index). -/
theorem footnote_5_17_a {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hR : EJLorenz R) : EJTransfer R :=
  fun n α _ _ _ hα hij hji hδ0 hδ =>
    hR n _ α (ci_transferShare_isShares hα hij hδ0 hδ) hα
      fun m => ci_concRatio_transfer α hij hji hδ0 m

/-- **Footnote 17** (Tirole, p. 222), second consequence: for a given number `n ≥ 1` of firms, an
index satisfying the Lorenz criterion takes its minimum at equal shares and its maximum when a
single firm captures the whole market. -/
theorem footnote_5_17_b {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hR : EJLorenz R) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → ℝ} (hα : IsShares α) (i₀ : Fin n) :
    R n (fun _ => 1 / (n : ℝ)) ≤ R n α ∧ R n α ≤ R n (monoShares i₀) :=
  ⟨hR n α _ hα (ci_isShares_equal hn) (ci_concRatio_equal_le hn hα),
    hR n _ α (ci_isShares_mono i₀) hα (ci_concRatio_le_mono hα i₀)⟩

/-! ### Symmetric firms (p. 222) -/

/-- **Claim** (Tirole, §5.5, p. 222): with `n ≥ 1` symmetric firms (equal shares `1/n`),
`Rₘ = m/n` for `m ≤ n`, `R_H = 1/n` and `R_e = ln(1/n)`; all three decrease strictly with the
number of firms (`Rₘ` for `1 ≤ m ≤ n`). -/
theorem claim_5_5_e {n : ℕ} (hn : 1 ≤ n) :
    (∀ m, m ≤ n → concRatio (fun _ : Fin n => 1 / (n : ℝ)) m = m / n) ∧
      herfindahl (fun _ : Fin n => 1 / (n : ℝ)) = 1 / n ∧
      entropyIndex (fun _ : Fin n => 1 / (n : ℝ)) = Real.log (1 / n) ∧
      (∀ m, 1 ≤ m → m ≤ n → (m : ℝ) / (n + 1) < m / n) ∧ 1 / ((n : ℝ) + 1) < 1 / n ∧
      Real.log (1 / ((n : ℝ) + 1)) < Real.log (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun m hm => ?_, ?_, ?_, fun m hm _ => ?_, ?_, ?_⟩
  · rw [ci_concRatio_const (by positivity), min_eq_right hm, ← div_eq_mul_one_div]
  · simp only [herfindahl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [entropyIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
  · exact div_lt_div_of_pos_left (by exact_mod_cast hm) hn' (by linarith)
  · exact one_div_lt_one_div_of_lt hn' (by linarith)
  · exact Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt hn' (by linarith))

/-- **Claim** (Tirole, §5.5, p. 222): in the Bertrand model the market price and industry profits
are independent of the number of firms. For every `n ≥ 2` symmetric firms (MWG's `bertrandGame`,
unit cost `c > 0`, `x(c) > 0`), all firms pricing at `c` is a Nash equilibrium, and in every Nash
equilibrium the lowest price is `c` and every firm earns zero (via MWG's `exercise_12_C_1`). -/
theorem claim_5_5_f [DecidableEq ι] {x : ℝ → ℝ} {pbar c : ℝ} (hx : IsBertrandDemand x pbar)
    (hc : 0 < c) (hxc : 0 < x c) (h2 : 2 ≤ Fintype.card ι) :
    IsNashEquilibrium (bertrandGame ι x c) (fun _ => c) ∧
      ∀ p, IsNashEquilibrium (bertrandGame ι x c) p →
        (∃ j, (∀ k, p j ≤ p k) ∧ p j = c) ∧ ∀ k, bertrandProfit x c p k = 0 := by
  refine ⟨fun j t => ?_, fun p hp => ?_⟩
  · change bertrandProfit x c (Function.update (fun _ => c) j t) j ≤
      bertrandProfit x c (fun _ => c) j
    have h0 : bertrandProfit x c (fun _ : ι => c) j = 0 := by simp [bertrandProfit]
    rw [h0]
    rcases le_or_gt t c with ht | ht
    · exact bertrandProfit_le_zero hx.nonneg (by simpa using ht)
    · obtain ⟨k, hk⟩ : ∃ k, k ≠ j := by
        by_contra hcon
        push Not at hcon
        have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.2 fun a b => by
          rw [hcon a, hcon b]
        omega
      have hs : bertrandSales x (Function.update (fun _ => c) j t) j = 0 :=
        bertrandSales_of_gt (k := k) (by simpa [hk] using ht)
      simp [bertrandProfit, hs]
  · obtain ⟨j, hjmin, hjc⟩ := exercise_12_C_1 hx hc hxc h2 hp
    refine ⟨⟨j, hjmin, hjc⟩, fun k => ?_⟩
    rcases (hjmin k).lt_or_eq with hlt | heq
    · simp [bertrandProfit, bertrandSales_of_gt hlt]
    · simp [bertrandProfit, ← heq, hjc]

/-- **Claim** (Tirole, §5.5, p. 222, referring to §5.4): in the symmetric linear Cournot model
(`P = 1 − Q`, unit cost `c < 1`), the number of firms and profitability are negatively
correlated: from `n` to `n' > n ≥ 1` firms the Herfindahl index `1/n` falls and the aggregate
profit `n(1 − c)²/(n + 1)²` (from `eq_5_13`) falls too (`claim_5_4_o`). -/
theorem claim_5_5_g {c : ℝ} (hc : c < 1) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n < n') :
    herfindahl (fun _ : Fin n' => 1 / (n' : ℝ)) < herfindahl (fun _ : Fin n => 1 / (n : ℝ)) ∧
      (n' : ℝ) * ((1 - c) ^ 2 / ((n' : ℝ) + 1) ^ 2) <
        (n : ℝ) * ((1 - c) ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, (claim_5_4_o hc).2.2.1 hn (le_trans hn hnn.le) hnn⟩
  rw [(claim_5_5_e hn).2.1, (claim_5_5_e (by omega : 1 ≤ n')).2.1]
  exact one_div_lt_one_div_of_lt hn' (by exact_mod_cast hnn)

/-! ### Cowling–Waterson (p. 222-223) and Exercise 5.6 -/

/-- First-order condition of a producing firm in an `n`-firm Cournot equilibrium (MWG's
`IsCournotGenNE`), needing differentiability only at the equilibrium (as in MWG's `cc_foc`). -/
theorem ci_foc [DecidableEq ι] {P : ℝ → ℝ} {C : ι → ℝ → ℝ} {q : ι → ℝ}
    (hq : IsCournotGenNE P C q) {k : ι} (hk : 0 < q k) {Pd Cd : ℝ}
    (hP : HasDerivAt P Pd (∑ j, q j)) (hC : HasDerivAt (C k) Cd (q k)) :
    Pd * q k + P (∑ j, q j) = Cd := by
  set R := ∑ j, q j - q k with hR
  have hQ : q k + R = ∑ j, q j := by rw [hR]; ring
  set f : ℝ → ℝ := fun y => P (y + R) * y - C k y with hf
  have hfeq : ∀ y, cournotGenProfit P C (Function.update q k y) k = f y := by
    intro y
    simp only [cournotGenProfit, Function.update_self, sum_update_eq, hf]
    rfl
  have hP2 : HasDerivAt P Pd (q k + R) := by rw [hQ]; exact hP
  have hd : HasDerivAt f (Pd * 1 * q k + P (q k + R) * 1 - Cd) (q k) := by
    have h1 : HasDerivAt (fun y => y + R) 1 (q k) := (hasDerivAt_id _).add_const R
    exact ((hP2.comp (q k) h1).mul (hasDerivAt_id _)).sub hC
  have hmax : IsLocalMax f (q k) := by
    filter_upwards [Ioi_mem_nhds hk] with y hy
    rw [← hfeq, ← hfeq, Function.update_eq_self]
    exact hq.2 k y (le_of_lt hy)
  have := hmax.hasDerivAt_eq_zero hd
  rw [hQ] at this
  linarith

/-- The Lerner index of every firm with positive output, written with shares (as in
`claim_5_4_n`, local differentiability): `P − Cₖ' = P αₖ/ε`. -/
theorem ci_lerner [DecidableEq ι] {P : ℝ → ℝ} {C : ι → ℝ → ℝ} {q : ι → ℝ}
    (hq : IsCournotGenNE P C q) {k : ι} (hk : 0 < q k) {Pd Cd : ℝ}
    (hP : HasDerivAt P Pd (∑ j, q j)) (hC : HasDerivAt (C k) Cd (q k))
    (hPQ : P (∑ j, q j) ≠ 0) :
    P (∑ j, q j) - Cd = P (∑ j, q j) * marketShare q k /
      TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) := by
  have hf := ci_foc hq hk hP hC
  have hQ : q k ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ k)
  have hQ0 : (∑ j, q j) ≠ 0 := by linarith
  unfold TIO.Monopoly.elasticity marketShare
  rw [← hf]
  field_simp
  ring

/-- **Equation (5.14)** (Tirole, §5.5, p. 222), Cowling and Waterson. In an `n`-firm Cournot
equilibrium with constant marginal costs `Cᵢ(qᵢ) = cᵢqᵢ`, total output `Q > 0`, `P(Q) ≠ 0`,
industry profit is `Π = Σ (p − cᵢ)qᵢ = Σ p αᵢ qᵢ/ε = (pQ/ε) Σ αᵢ²`, with the true
elasticity `ε = −P/(P'Q)` (see `eq_5_6`). Firms with zero output contribute zero to each sum. -/
theorem eq_5_14 [DecidableEq ι] {P : ℝ → ℝ} {Pd : ℝ} {c q : ι → ℝ}
    (hq : IsCournotGenNE P (fun i z => c i * z) q) (hQ : 0 < ∑ j, q j)
    (hP : HasDerivAt P Pd (∑ j, q j)) (hPQ : P (∑ j, q j) ≠ 0) :
    ∑ i, cournotGenProfit P (fun i z => c i * z) q i = ∑ i, (P (∑ j, q j) - c i) * q i ∧
      ∑ i, (P (∑ j, q j) - c i) * q i = ∑ i, P (∑ j, q j) * marketShare q i * q i /
        TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) ∧
      ∑ i, P (∑ j, q j) * marketShare q i * q i /
          TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) =
        P (∑ j, q j) * (∑ j, q j) /
          TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) *
          herfindahl (marketShare q) := by
  refine ⟨Finset.sum_congr rfl fun i _ => by simp only [cournotGenProfit]; ring,
    Finset.sum_congr rfl fun i _ => ?_, ?_⟩
  · rcases (hq.1 i).lt_or_eq with hi | hi
    · have hd : HasDerivAt (fun z => c i * z) (c i) (q i) := by
        simpa using (hasDerivAt_id (q i)).const_mul (c i)
      rw [ci_lerner hq hi hP hd hPQ]
      ring
    · simp [marketShare, ← hi]
  · rw [herfindahl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [marketShare]
    field_simp

/-- **Equation (5.14) with the printed elasticity is false** (Tirole, p. 222). In the linear
duopoly `P = 1 − Q` with zero cost, the Cournot equilibrium `q₁ = q₂ = 1/3` has industry profit
`2/9`, but `(pQ/ε)R_H` with the printed `ε ≡ −(P'/P)Q = 2` is `1/18`. -/
theorem eq_5_14_printed_false :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) ∧
      ∑ i, cournotGenProfit (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) i ≠
        (1 - ∑ _j : Fin 2, (1 : ℝ) / 3) * (∑ _j : Fin 2, (1 : ℝ) / 3) /
          (-(-1 / (1 - ∑ _j : Fin 2, (1 : ℝ) / 3)) * ∑ _j : Fin 2, (1 : ℝ) / 3) *
          herfindahl (marketShare (fun _ : Fin 2 => (1 : ℝ) / 3)) := by
  refine ⟨?_, ?_⟩
  · have h := (eq_5_11 (ι := Fin 2) (c := 0) (by norm_num)).1
    have e : (fun _ : Fin 2 => (1 - (0 : ℝ)) / ((Fintype.card (Fin 2) : ℝ) + 1)) =
        fun _ => (1 : ℝ) / 3 := by
      funext; norm_num
    rwa [e] at h
  · simp [cournotGenProfit, herfindahl, marketShare]
    norm_num

/-- **Equation (5.15)** (Tirole, §5.5, p. 223). With unit-elastic demand `Q = k/p` (inverse
demand `P(Q) = k/Q` for `Q > 0`, `k > 0`) the elasticity is `1` and industry profit at a Cournot
equilibrium with constant marginal costs and `Q > 0` is `Π = k Σ αᵢ² = k R_H`. -/
theorem eq_5_15 [DecidableEq ι] {P : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hPk : ∀ x, 0 < x → P x = k / x)
    {c q : ι → ℝ} (hq : IsCournotGenNE P (fun i z => c i * z) q) (hQ : 0 < ∑ j, q j) :
    TIO.Monopoly.elasticity (1 / (-(k / (∑ j, q j) ^ 2))) (∑ j, q j) (P (∑ j, q j)) = 1 ∧
      ∑ i, cournotGenProfit P (fun i z => c i * z) q i = k * herfindahl (marketShare q) := by
  set Q := ∑ j, q j with hQdef
  have hd : HasDerivAt P (-(k / Q ^ 2)) Q := by
    have h1 := (hasDerivAt_inv hQ.ne').const_mul k
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by field_simp)
    filter_upwards [Ioi_mem_nhds hQ] with y hy
    rw [hPk y hy, div_eq_mul_inv]
  have hPQ : P Q = k / Q := hPk Q hQ
  have heps : TIO.Monopoly.elasticity (1 / (-(k / Q ^ 2))) Q (P Q) = 1 := by
    unfold TIO.Monopoly.elasticity
    rw [hPQ]
    field_simp
  obtain ⟨e1, e2, e3⟩ := eq_5_14 hq hQ hd (by rw [hPQ]; positivity)
  refine ⟨heps, ?_⟩
  rw [e1, e2, e3, heps, hPQ, ← hQdef]
  field_simp

/-- An instance of (5.15)'s hypotheses: with `P(Q) = 1/Q` and unit cost `1`, both firms producing
`1/4` is a Cournot equilibrium (profit `y/(y + 1/4) − y ≤ 1/4` for every `y ≥ 0`). -/
theorem eq_5_15_instance :
    IsCournotGenNE (fun x : ℝ => 1 / x) (fun (_ : Fin 2) z => 1 * z) (fun _ => (1 : ℝ) / 4) := by
  refine ⟨fun _ => by norm_num, fun j y hy => ?_⟩
  simp only [cournotGenProfit, sum_update_eq, Function.update_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have key : y / (y + 1 / 4) ≤ 1 / 4 + y := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y - 1 / 4)]
  norm_num
  rw [← div_eq_inv_mul]
  linarith

/-- **Exercise 5.6 (i)** (Tirole, p. 223). Under constant returns to scale and Cournot competition,
total industry profit over total industry revenue `pQ` is the Herfindahl index over the
elasticity: `Σ Πⁱ/(pQ) = R_H/ε` (`ε` the true elasticity, as in `eq_5_14`). -/
theorem exercise_5_6_i [DecidableEq ι] {P : ℝ → ℝ} {Pd : ℝ} {c q : ι → ℝ}
    (hq : IsCournotGenNE P (fun i z => c i * z) q) (hQ : 0 < ∑ j, q j)
    (hP : HasDerivAt P Pd (∑ j, q j)) (hPQ : P (∑ j, q j) ≠ 0) :
    (∑ i, cournotGenProfit P (fun i z => c i * z) q i) / (P (∑ j, q j) * ∑ j, q j) =
      herfindahl (marketShare q) / TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) := by
  obtain ⟨e1, e2, e3⟩ := eq_5_14 hq hQ hP hPQ
  rw [e1, e2, e3]
  have : P (∑ j, q j) * ∑ j, q j ≠ 0 := mul_ne_zero hPQ hQ.ne'
  field_simp

/-- **Exercise 5.6 (ii)** (Tirole, p. 223). Under Cournot competition (any differentiable costs),
the average Lerner index `Σᵢ αᵢLᵢ`, `Lᵢ = (p − Cᵢ')/p`, equals `R_H/ε` (`ε` the true
elasticity). Firms with zero output have zero share, so only producing firms' first-order
conditions are used. -/
theorem exercise_5_6_ii [DecidableEq ι] {P : ℝ → ℝ} {Pd : ℝ} {C : ι → ℝ → ℝ} {Cd q : ι → ℝ}
    (hq : IsCournotGenNE P C q) (hP : HasDerivAt P Pd (∑ j, q j))
    (hC : ∀ i, HasDerivAt (C i) (Cd i) (q i)) (hPQ : P (∑ j, q j) ≠ 0) :
    ∑ i, marketShare q i * ((P (∑ j, q j) - Cd i) / P (∑ j, q j)) =
      herfindahl (marketShare q) / TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) := by
  simp only [herfindahl, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hq.1 i).lt_or_eq with hi | hi
  · rw [ci_lerner hq hi hP (hC i) hPQ]
    field_simp
  · simp [marketShare, ← hi]

/-! ### Demsetz: asymmetric Bertrand competition (p. 223) -/

/-- **Claim** (Tirole, §5.5, p. 223), Demsetz's argument in the Bertrand model with constant
marginal costs `c₁ < c₂` (non-drastic case of Exercise 5.1, ties to the low-cost firm): the
lowest-cost firm charges the second-lowest cost `c₂` (the unique equilibrium in which firm 2
does not price below cost), takes the whole market (quantities `D(c₂)` and `0`, shares `(1, 0)`),
which gives the highest value of every index satisfying the Lorenz criterion (footnote 17), and
makes a positive profit; with symmetric firms (cost `c`, `D(c) > 0`) profits are zero
(`claim_5_1_c`). -/
theorem claim_5_5_h {D : ℝ → ℝ} (hT : IsTiroleDemand D) {c₁ c₂ pm : ℝ} (h12 : c₁ < c₂)
    (hD2 : 0 < D c₂) (hpm : c₂ < pm)
    (hmono : StrictMonoOn (fun p => (p - c₁) * D p) (Set.Icc c₁ pm)) {c : ℝ} (hDc : 0 < D c) :
    IsNashPair (bcTieProfit₁ D c₁) (bcTieProfit₂ D c₂) c₂ c₂ ∧
      bcTieProfit₁ D c₁ c₂ c₂ = (c₂ - c₁) * D c₂ ∧ bcTieProfit₂ D c₂ c₂ c₂ = 0 ∧
      marketShare ![D c₂, 0] = monoShares 0 ∧
      (∀ R : (n : ℕ) → (Fin n → ℝ) → ℝ, EJLorenz R → ∀ β : Fin 2 → ℝ, IsShares β →
        R 2 β ≤ R 2 (marketShare ![D c₂, 0])) ∧
      0 < bcTieProfit₁ D c₁ c₂ c₂ ∧ mbProfit D c c c = 0 := by
  obtain ⟨-, hne, hv1, hv2, -⟩ := exercise_5_1 hT h12 hD2 hpm hmono
  have hsh : marketShare ![D c₂, 0] = monoShares 0 := by
    funext i
    fin_cases i <;> simp [marketShare, monoShares, Fin.sum_univ_two, hD2.ne']
  refine ⟨(hne c₂ c₂ le_rfl).2 ⟨rfl, rfl⟩, hv1, hv2, hsh, fun R hR β hβ => ?_, ?_,
    (claim_5_1_c hT hDc).2.2⟩
  · rw [hsh]
    exact (footnote_5_17_b hR (by norm_num) hβ 0).2
  · rw [hv1]
    exact mul_pos (by linarith) hD2

/-! ### Exercise 5.7 (p. 223, answer pp. 235-236) -/

/-- With two firms, a share vector `(x', 1 − x')` majorizes `(x, 1 − x)` when
`1/2 ≤ x ≤ x' ≤ 1`. -/
theorem ci_two_majorizes {x x' : ℝ} (h0 : 1 / 2 ≤ x) (hxx : x ≤ x') (h1 : x' ≤ 1) :
    Majorizes (![x', 1 - x'] : Fin 2 → ℝ) ![x, 1 - x] := by
  have hcr : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 → ∀ m,
      concRatio (![y, 1 - y] : Fin 2 → ℝ) m =
        (if 0 < m then y else 0) + (if 1 < m then 1 - y else 0) := by
    intro y hy0 hy1 m
    have hanti : Antitone (![y, 1 - y] : Fin 2 → ℝ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> (simp at hij ⊢; try linarith)
    have hnn : ∀ i, 0 ≤ (![y, 1 - y] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> simp <;> linarith
    rw [concRatio_antitone hanti hnn, Finset.sum_filter, Fin.sum_univ_two]
    simp
  intro m
  rw [hcr x h0 (hxx.trans h1), hcr x' (h0.trans hxx) h1]
  split_ifs <;> linarith

/-- Market shares of two firms. -/
theorem ci_marketShare_two (x y : ℝ) :
    marketShare (![x, y] : Fin 2 → ℝ) = ![x / (x + y), y / (x + y)] := by
  funext i
  fin_cases i <;> simp [marketShare, Fin.sum_univ_two]

/-- **Exercise 5.7** (Tirole, p. 223; answer pp. 235-236). Linear demand `Q = 1 − p`, two firms with
constant marginal costs `c₁ = c − d`, `c₂ = c + d` (so `c₁ + c₂ = 2c`), `c < 1`, both firms
producing (`|d| < (1 − c)/3`). (i) The unique Cournot equilibrium is
`q₁ = (1 − c + 3d)/3`, `q₂ = (1 − c − 3d)/3`, with total output `2(1 − c)/3` independent of `d`;
the shares are `(1 − c ± 3d)/(2(1 − c))`. (ii) The Herfindahl index is
`1/2 + 9d²/(2(1 − c)²)` and industry profit is `(1/9)[18c₁(c₁ − 2c) + (2 − 4c + 20c²)]
= 2(1 − c)²/9 + 2d²`; both rise strictly as the firms become more asymmetric (`|d| < |d'|`).
(iii) For `0 ≤ d ≤ d'` (firm 1 the low-cost firm) the shares at `d'` majorize those at `d`, so
every index satisfying the Lorenz criterion is at least as high. -/
theorem exercise_5_7 {c d : ℝ} (hc : c < 1) (hd : |d| < (1 - c) / 3) :
    IsCourEqm (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z)
        ((1 - c + 3 * d) / 3) ((1 - c - 3 * d) / 3) ∧
      (∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z) q₁ q₂ →
        q₁ = (1 - c + 3 * d) / 3 ∧ q₂ = (1 - c - 3 * d) / 3) ∧
      (1 - c + 3 * d) / 3 + (1 - c - 3 * d) / 3 = 2 * (1 - c) / 3 ∧
      marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3] =
        ![(1 - c + 3 * d) / (2 * (1 - c)), (1 - c - 3 * d) / (2 * (1 - c))] ∧
      herfindahl (marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3]) =
        1 / 2 + 9 * d ^ 2 / (2 * (1 - c) ^ 2) ∧
      courIndustry (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z)
          ((1 - c + 3 * d) / 3) ((1 - c - 3 * d) / 3) =
        1 / 9 * (18 * (c - d) * ((c - d) - 2 * c) + (2 - 4 * c + 20 * c ^ 2)) ∧
      1 / 9 * (18 * (c - d) * ((c - d) - 2 * c) + (2 - 4 * c + 20 * c ^ 2)) =
        2 * (1 - c) ^ 2 / 9 + 2 * d ^ 2 := by
  have h1c : 0 < 1 - c := by linarith
  obtain ⟨hdl, hdr⟩ := abs_lt.1 hd
  have e1 : 1 - 2 * (c - d) + (c + d) = 1 - c + 3 * d := by ring
  have e2 : 1 - 2 * (c + d) + (c - d) = 1 - c - 3 * d := by ring
  obtain ⟨hE, hU, hP1, hP2⟩ := claim_5_4_j (c₁ := c - d) (c₂ := c + d) (by linarith)
    (by linarith)
  rw [e1, e2] at hE hU hP1 hP2
  have hsh : marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3] =
      ![(1 - c + 3 * d) / (2 * (1 - c)), (1 - c - 3 * d) / (2 * (1 - c))] := by
    have hS : (1 - c + 3 * d) / 3 + (1 - c - 3 * d) / 3 = 2 * (1 - c) / 3 := by ring
    rw [ci_marketShare_two, hS]
    have e3 : (1 - c + 3 * d) / 3 / (2 * (1 - c) / 3) = (1 - c + 3 * d) / (2 * (1 - c)) := by
      field_simp
    have e4 : (1 - c - 3 * d) / 3 / (2 * (1 - c) / 3) = (1 - c - 3 * d) / (2 * (1 - c)) := by
      field_simp
    rw [e3, e4]
  refine ⟨hE, hU, by ring, hsh, ?_, ?_, by ring⟩
  · rw [hsh]
    simp only [herfindahl, Fin.sum_univ_two]
    simp
    field_simp
    ring
  · simp only [courIndustry]
    rw [hP1, hP2]
    ring

/-- **Exercise 5.7, comparative statics** (Tirole, p. 223): as the costs spread (`|d| < |d'|`,
both firms producing), the Herfindahl index and industry profit rise strictly; for
`0 ≤ d ≤ d'` every index satisfying the Lorenz criterion (footnote 17) rises weakly. -/
theorem exercise_5_7_spread {c d d' : ℝ} (hc : c < 1) (hdd : |d| < |d'|)
    (hd' : |d'| < (1 - c) / 3) :
    herfindahl (marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3]) <
        herfindahl (marketShare ![(1 - c + 3 * d') / 3, (1 - c - 3 * d') / 3]) ∧
      courIndustry (fun Q => 1 - Q) (fun z => (c - d) * z) (fun z => (c + d) * z)
          ((1 - c + 3 * d) / 3) ((1 - c - 3 * d) / 3) <
        courIndustry (fun Q => 1 - Q) (fun z => (c - d') * z) (fun z => (c + d') * z)
          ((1 - c + 3 * d') / 3) ((1 - c - 3 * d') / 3) := by
  have h1c : 0 < 1 - c := by linarith
  have hd : |d| < (1 - c) / 3 := hdd.trans hd'
  obtain ⟨-, -, -, -, hH, hI, hI'⟩ := exercise_5_7 hc hd
  obtain ⟨-, -, -, -, hH', hI2, hI2'⟩ := exercise_5_7 hc hd'
  have hsq : d ^ 2 < d' ^ 2 := sq_lt_sq.2 hdd
  rw [hH, hH', hI, hI', hI2, hI2']
  refine ⟨?_, by linarith⟩
  have : 9 * d ^ 2 / (2 * (1 - c) ^ 2) < 9 * d' ^ 2 / (2 * (1 - c) ^ 2) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

/-- **Exercise 5.7, any Lorenz index** (Tirole, answer p. 236): with firm 1 the low-cost firm
(`0 ≤ d ≤ d'`, both producing), the shares at `d'` majorize those at `d`, so every concentration
index satisfying the Lorenz criterion (like the three in the text) is at least as high at `d'`. -/
theorem exercise_5_7_lorenz {c d d' : ℝ} (hc : c < 1) (hd : 0 ≤ d) (hdd : d ≤ d')
    (hd' : d' < (1 - c) / 3) {R : (n : ℕ) → (Fin n → ℝ) → ℝ} (hR : EJLorenz R) :
    R 2 (marketShare ![(1 - c + 3 * d) / 3, (1 - c - 3 * d) / 3]) ≤
      R 2 (marketShare ![(1 - c + 3 * d') / 3, (1 - c - 3 * d') / 3]) := by
  have h1c : 0 < 1 - c := by linarith
  have hsh := (exercise_5_7 hc (d := d) (by rw [abs_of_nonneg hd]; linarith)).2.2.2.1
  have hsh' := (exercise_5_7 hc (d := d') (by rw [abs_of_nonneg (hd.trans hdd)]; linarith)).2.2.2.1
  rw [hsh, hsh']
  have hv : ∀ y : ℝ, (![(1 - c + 3 * y) / (2 * (1 - c)), (1 - c - 3 * y) / (2 * (1 - c))] :
      Fin 2 → ℝ) = ![(1 - c + 3 * y) / (2 * (1 - c)), 1 - (1 - c + 3 * y) / (2 * (1 - c))] := by
    intro y
    funext i
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      ring
  rw [hv d, hv d']
  have hsharesv : ∀ y : ℝ, 0 ≤ y → y < (1 - c) / 3 →
      IsShares (![(1 - c + 3 * y) / (2 * (1 - c)), 1 - (1 - c + 3 * y) / (2 * (1 - c))] :
        Fin 2 → ℝ) := by
    intro y hy0 hy1
    have hle : (1 - c + 3 * y) / (2 * (1 - c)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  refine hR 2 _ _ (hsharesv d' (hd.trans hdd) hd') (hsharesv d hd (hdd.trans_lt hd'))
    (ci_two_majorizes ?_ ?_ ?_)
  · rw [le_div_iff₀ (by positivity)]; linarith
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_le_one (by positivity)]; linarith

/-! ### Concentration and welfare (p. 223) -/

/-- Gross consumer surplus for the linear inverse demand `1 − x`: `∫₀^Q (1 − x) dx = Q − Q²/2`. -/
theorem ci_grossUtility_linear (Q : ℝ) :
    TIO.Monopoly.grossUtility (fun x => 1 - x) Q = Q - Q ^ 2 / 2 := by
  unfold TIO.Monopoly.grossUtility
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]
  simp

/-- **Claim** (Tirole, §5.5, p. 223): in the symmetric case the number of firms is positively
related to welfare under Cournot competition. In the symmetric linear model (`P = 1 − Q`, unit
cost `c < 1`, total output `n(1 − c)/(n + 1)` from `eq_5_11`), total surplus
`W(n) = ∫₀^Q (1 − x) dx − cQ = ((1 − c)²/2)(1 − 1/(n + 1)²)` strictly increases with `n`. -/
theorem claim_5_5_i {c : ℝ} (hc : c < 1) :
    (∀ n : ℕ, TIO.Monopoly.grossUtility (fun x => 1 - x) ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) -
        c * ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) =
        (1 - c) ^ 2 / 2 * (1 - 1 / ((n : ℝ) + 1) ^ 2)) ∧
      StrictMono (fun n : ℕ =>
        TIO.Monopoly.grossUtility (fun x => 1 - x) ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) -
          c * ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1)))) := by
  have hW : ∀ n : ℕ, TIO.Monopoly.grossUtility (fun x => 1 - x)
      ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) - c * ((n : ℝ) * ((1 - c) / ((n : ℝ) + 1))) =
      (1 - c) ^ 2 / 2 * (1 - 1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    rw [ci_grossUtility_linear]
    have : (0 : ℝ) < n + 1 := by positivity
    field_simp
    ring
  refine ⟨hW, fun m n hmn => ?_⟩
  simp only [hW]
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have h1c : 0 < (1 - c) ^ 2 / 2 := div_pos (pow_pos (by linarith) 2) two_pos
  have : 1 / ((n : ℝ) + 1) ^ 2 < 1 / ((m : ℝ) + 1) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact mul_lt_mul_of_pos_left (by linarith) h1c

/-! ### Exercise 5.8 (p. 223, answer p. 236), Dansby and Willig -/

/-- Aggregate surplus: consumer surplus plus industry profit, at outputs `q`. -/
noncomputable def ciWelfare (P : ℝ → ℝ) (C : ι → ℝ → ℝ) (q : ι → ℝ) : ℝ :=
  TIO.Monopoly.consumerSurplus P (∑ j, q j) + ∑ i, cournotGenProfit P C q i

/-- **Exercise 5.8 (i)** (Tirole, p. 223; answer p. 236). Aggregate surplus `W` (consumer surplus
plus industry profit) equals gross consumer surplus minus total cost, and when outputs move from
`qᵢ` to `qᵢ + t δqᵢ`, the first-order change is `δW = Σ (p − Cᵢ')δqᵢ`: the derivative of
`t ↦ W(q + t δq)` at `t = 0` (inverse demand continuous, costs differentiable at `qᵢ`). -/
theorem exercise_5_8_i {P : ℝ → ℝ} (hP : Continuous P) {C : ι → ℝ → ℝ} {Cd q δq : ι → ℝ}
    (hC : ∀ i, HasDerivAt (C i) (Cd i) (q i)) :
    (∀ r : ι → ℝ, ciWelfare P C r = TIO.Monopoly.grossUtility P (∑ j, r j) - ∑ i, C i (r i)) ∧
      HasDerivAt (fun t => ciWelfare P C (fun i => q i + t * δq i))
        (∑ i, (P (∑ j, q j) - Cd i) * δq i) 0 := by
  have hW : ∀ r : ι → ℝ, ciWelfare P C r =
      TIO.Monopoly.grossUtility P (∑ j, r j) - ∑ i, C i (r i) := by
    intro r
    simp only [ciWelfare, TIO.Monopoly.consumerSurplus, cournotGenProfit,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  refine ⟨hW, ?_⟩
  simp only [hW]
  have hlin : ∀ j, HasDerivAt (fun t : ℝ => q j + t * δq j) (δq j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δq j)).const_add (q j)
  have hin : HasDerivAt (fun t : ℝ => ∑ j, (q j + t * δq j)) (∑ j, δq j) 0 :=
    HasDerivAt.fun_sum fun j _ => hlin j
  have hout : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, P x) (P (∑ j, q j)) (∑ j, q j) :=
    intervalIntegral.integral_hasDerivAt_right (hP.intervalIntegrable _ _)
      hP.aestronglyMeasurable.stronglyMeasurableAtFilter hP.continuousAt
  have hg := hout.comp_of_eq 0 hin (by simp)
  have hc : HasDerivAt (fun t : ℝ => ∑ i, C i (q i + t * δq i)) (∑ i, Cd i * δq i) 0 :=
    HasDerivAt.fun_sum fun i _ => (hC i).comp_of_eq 0 (hlin i) (by simp)
  refine (hg.sub hc).congr_deriv ?_
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Exercise 5.8 (ii)** (Tirole, p. 223; answer p. 236). At a Cournot equilibrium in which every
firm produces (`qᵢ > 0`), with `P'(Q) < 0` and `p = P(Q) > 0`, the largest first-order welfare
change `δW = Σ (p − Cᵢ')δqᵢ` over changes with `Σ (δqᵢ)² ≤ k` is `(p√k/ε)√R_H` (the true
elasticity `ε = −P/(P'Q)`), attained at `δq ∝ α`: the bound is proportional to the square root
of the Herfindahl index (Cauchy–Schwarz). -/
theorem exercise_5_8_ii [DecidableEq ι] [Nonempty ι] {P : ℝ → ℝ} {Pd : ℝ} {C : ι → ℝ → ℝ}
    {Cd q : ι → ℝ} (hq : IsCournotGenNE P C q) (hpos : ∀ i, 0 < q i)
    (hP : HasDerivAt P Pd (∑ j, q j)) (hC : ∀ i, HasDerivAt (C i) (Cd i) (q i)) (hPd : Pd < 0)
    (hPQ : 0 < P (∑ j, q j)) {k : ℝ} (hk : 0 ≤ k) :
    IsGreatest {w | ∃ δq : ι → ℝ, ∑ i, δq i ^ 2 ≤ k ∧ w = ∑ i, (P (∑ j, q j) - Cd i) * δq i}
      (P (∑ j, q j) * √k / TIO.Monopoly.elasticity (1 / Pd) (∑ j, q j) (P (∑ j, q j)) *
        √(herfindahl (marketShare q))) := by
  set Q := ∑ j, q j with hQdef
  set ε := TIO.Monopoly.elasticity (1 / Pd) Q (P Q) with hε
  set α := marketShare q with hα
  set H := herfindahl α with hH
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  have hεpos : 0 < ε := by
    simp only [hε, TIO.Monopoly.elasticity]
    have : 0 < -(1 / Pd) := by rw [neg_pos]; exact one_div_neg.2 hPd
    positivity
  set r := P Q / ε with hr
  have hrpos : 0 < r := div_pos hPQ hεpos
  have ha : ∀ i, P Q - Cd i = r * α i := fun i => by
    rw [ci_lerner hq (hpos i) hP (hC i) hPQ.ne', hr]
    ring
  have hαpos : ∀ i, 0 < α i := fun i => div_pos (hpos i) hQ
  have hHpos : 0 < H := Finset.sum_pos (fun i _ => by have := hαpos i; positivity)
    Finset.univ_nonempty
  have hsa : √(∑ i, (P Q - Cd i) ^ 2) = r * √H := by
    simp only [ha, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hrpos.le]
    rfl
  have hgoal : P Q * √k / ε * √H = r * √H * √k := by rw [hr]; ring
  rw [hgoal]
  refine ⟨⟨fun i => √k * α i / √H, ?_, ?_⟩, ?_⟩
  · have hsH : √H ^ 2 = H := Real.sq_sqrt hHpos.le
    have hsk : √k ^ 2 = k := Real.sq_sqrt hk
    have hsH0 : 0 < √H := Real.sqrt_pos.2 hHpos
    have e : ∑ i, (√k * α i / √H) ^ 2 = k := by
      simp only [div_pow, mul_pow, hsH, hsk, ← Finset.sum_div, ← Finset.mul_sum]
      have hHs : ∑ i, α i ^ 2 = H := rfl
      rw [hHs]
      field_simp
    rw [e]
  · simp only [ha]
    have hsH0 : 0 < √H := Real.sqrt_pos.2 hHpos
    have e : ∑ i, r * α i * (√k * α i / √H) = r * √k / √H * H := by
      rw [hH, herfindahl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    have hsH : √H * √H = H := Real.mul_self_sqrt hHpos.le
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hsH0.ne']
    linear_combination (-(r * √k)) * hsH
  · rintro w ⟨δq, hδ, rfl⟩
    calc ∑ i, (P Q - Cd i) * δq i ≤ √(∑ i, (P Q - Cd i) ^ 2) * √(∑ i, δq i ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ r * √H * √k := by
          rw [hsa]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (by positivity)

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cournot equilibrium: existence and uniqueness

Tirole, *The Theory of Industrial Organization*, §5.7.1.1-§5.7.1.2, pp. 224-226.

Two firms play the exact Cournot game of §5.4 (`courProfit`, `IsCourBR`, `IsCourEqm`).

**Existence, first approach (Szidarovszky–Yakowitz).**
* `footnote_5_20`: `Πⁱᵢᵢ < 0` makes the profit strictly concave in own output, so the reaction
  function is single-valued.
* `claim_5_7_a`: with continuous demand and costs and strictly concave profits, the reaction
  function is continuous; compactness comes from `P(Q) ≤ 0` for `Q ≥ Q̄` and nondecreasing
  costs, which also bound best responses by `Q̄` (generic `ce_argmax_continuousOn`).
* `claim_5_7_b`: `P(0) > Cᵢ'(0)` makes the monopoly output `Rᵢ(0)` positive.
* `figure_5_7`: continuous reaction curves with `Rⱼ⁻¹(0) > Rᵢ(0)` intersect (intermediate value
  theorem); `claim_5_7_c` the resulting existence of a Cournot equilibrium; `claim_5_7_d` the
  linear-demand, constant-marginal-cost instance.
* `footnote_5_21`, `footnote_5_21_mono`, `footnote_5_21_eqm`, `footnote_5_21_instance`: the
  aggregate approach — the responses `qᵢ(Q)` defined by `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0` (or `0`)
  are nonincreasing (strictly while positive), Cournot equilibria of the `n`-firm game (MWG's
  `IsCournotGenNE`) are exactly the profiles of aggregate responses to their own total, and
  `Q = Σᵢ qᵢ(Q)` has exactly one solution.
* `claim_5_7_e`: the large-`n` remark (eventual strict concavity at the relevant outputs).

**Existence, second approach (McManus, Roberts–Sonnenschein).** `claim_5_7_f` (convex costs:
`q + R(q)` is nondecreasing, so the common reaction function jumps only up, bridged from MWG's
Exercise 12.C.8(c)), `figure_5_8` (a downward jump across the diagonal and no fixed point),
`claim_5_7_g` (a symmetric equilibrium exists, from MWG's Exercise 12.C.8(d) plus a bound
argument). `footnote_5_23`: the footnote's own setting implies a contradiction, but only after
adding the first-order conditions; `footnote_5_23_gap` shows the added inequalities alone are
consistent when `P'' ≥ 0`.

**Uniqueness.** `figure_5_9` (a continuum of equilibria, from MWG's Exercise 12.C.8(e)),
`claim_5_7_h` (`|Rᵢ'| = |Πⁱᵢⱼ/Πⁱᵢᵢ|`), `claim_5_7_i` (`R₁` steeper than `R₂` at every
intersection ⇒ at most one intersection), `claim_5_7_j` (`|Πⁱᵢᵢ| > |Πⁱᵢⱼ|` ⇒ `|Rᵢ'| < 1`),
`claim_5_7_k` (`|Rᵢ'| < 1` ⇒ uniqueness), `claim_5_7_l` (linear demand, constant returns),
`footnote_5_24` (`n` firms, row diagonal dominance `Σ_{j≠i} |Πⁱᵢⱼ| < |Πⁱᵢᵢ|`),
`footnote_5_24_printed_false` (the printed `|Σ_{j≠i} Πⁱᵢⱼ| < |Πⁱᵢᵢ|` does not suffice without
perfect substitutes), `footnote_5_24_cournot` (with perfect substitutes the two coincide).

Departures are listed in `docs/corrections.md`.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower Filter Topology

/-! ### Single-valued and continuous reaction functions (p. 224) -/

/-- Two maximizers of a strictly concave function on `[0, ∞)` coincide. -/
theorem ce_max_unique {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ (Set.Ici 0) g) {z w : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzm : ∀ y, 0 ≤ y → g y ≤ g z)
    (hwm : ∀ y, 0 ≤ y → g y ≤ g w) : z = w := by
  by_contra hne
  have h := hg.2 (Set.mem_Ici.2 hz) (Set.mem_Ici.2 hw) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have h1 := hzm (1 / 2 * z + 1 / 2 * w) (by linarith)
  have h2 := hwm z hz
  have h3 := hzm w hw
  linarith

/-- **Footnote 20** (Tirole, §5.7.1.1, p. 224): if `Πⁱᵢᵢ < 0`, reaction functions are
single-valued. If the own-output profit `g` has second derivative `g'' < 0` on `(0, ∞)`, it is
strictly concave on `[0, ∞)`, and two best responses (maximizers on `[0, ∞)`) coincide. -/
theorem footnote_5_20 {g g' g'' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) (hneg : ∀ y, 0 < y → g'' y < 0) :
    StrictConcaveOn ℝ (Set.Ici 0) g ∧ ∀ z w : ℝ, 0 ≤ z → 0 ≤ w →
      (∀ y, 0 ≤ y → g y ≤ g z) → (∀ y, 0 ≤ y → g y ≤ g w) → z = w := by
  have hd : deriv g = g' := funext fun y => (hg y).deriv
  have hanti : StrictAntiOn g' (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun y _ => (hg' y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hg' y).deriv]
    exact hneg y hy
  have hc : StrictConcaveOn ℝ (Set.Ici 0) g := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
      (fun y _ => (hg y).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici, hd]
    exact hanti
  exact ⟨hc, fun z w hz hw hzm hwm => ce_max_unique hc hz hw hzm hwm⟩

/-- A unique maximizer `R(x)` of `f(·, x)` over `[0, ∞)`, lying in `[0, B]`, depends
continuously on `x ≥ 0` when `f` is jointly continuous (a closed-graph argument). -/
theorem ce_argmax_continuousOn {f : ℝ → ℝ → ℝ} (hf : Continuous fun w : ℝ × ℝ => f w.1 w.2)
    {R : ℝ → ℝ} {B : ℝ} (hRB : ∀ x, 0 ≤ x → R x ∈ Set.Icc 0 B)
    (hRmax : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → f y x ≤ f (R x) x)
    (huniq : ∀ x, 0 ≤ x → ∀ z, 0 ≤ z → (∀ y, 0 ≤ y → f y x ≤ f z x) → z = R x) :
    ContinuousOn R (Set.Ici 0) := by
  set S : ℝ → ℝ := fun x => R (max x 0) with hS
  have hSc : Continuous S := by
    rw [continuous_iff_seqContinuous]
    intro u p hu
    apply tendsto_of_subseq_tendsto
    intro ns hns
    have hv : Tendsto (fun n => max (u (ns n)) 0) atTop (𝓝 (max p 0)) :=
      (hu.comp hns).max tendsto_const_nhds
    obtain ⟨z, hz, φ, hφ, hzlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).tendsto_subseq
      (x := fun n => S (u (ns n))) (fun n => hRB _ (le_max_right _ _))
    have hvφ : Tendsto (fun n => max (u (ns (φ n))) 0) atTop (𝓝 (max p 0)) :=
      hv.comp hφ.tendsto_atTop
    have hzmax : ∀ y, 0 ≤ y → f y (max p 0) ≤ f z (max p 0) := by
      intro y hy
      have h1 : Tendsto (fun n => f y (max (u (ns (φ n))) 0)) atTop (𝓝 (f y (max p 0))) :=
        (hf.tendsto (y, max p 0)).comp (tendsto_const_nhds.prodMk_nhds hvφ)
      have h2 : Tendsto (fun n => f (S (u (ns (φ n)))) (max (u (ns (φ n))) 0)) atTop
          (𝓝 (f z (max p 0))) :=
        (hf.tendsto (z, max p 0)).comp (hzlim.prodMk_nhds hvφ)
      exact le_of_tendsto_of_tendsto' h1 h2 fun n => hRmax _ (le_max_right _ _) y hy
    have hzR := huniq _ (le_max_right p 0) z hz.1 hzmax
    refine ⟨φ, ?_⟩
    rw [show S p = z from hzR.symm]
    exact hzlim
  exact hSc.continuousOn.congr fun x hx => by simp [hS, max_eq_left (Set.mem_Ici.1 hx)]

/-- **Claim** (Tirole, §5.7.1.1, p. 224): "with concave profit functions, one can define
continuous reaction functions `Rᵢ(qⱼ)`". If `P` and `C` are continuous, the profit is strictly
concave in own output (footnote 20), `R(qⱼ)` is a best response to every `qⱼ ≥ 0`, and (for
compactness) `P(Q) ≤ 0` for `Q ≥ Q̄` and `C` is nondecreasing, then `R` is continuous on
`[0, ∞)` and `R(qⱼ) ≤ Q̄`. -/
theorem claim_5_7_a {P C R : ℝ → ℝ} {Qbar : ℝ} (hP : Continuous P) (hC : Continuous C)
    (hconc : ∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit P C y qj)
    (hR : ∀ qj, 0 ≤ qj → IsCourBR P C qj (R qj)) (hQ : 0 ≤ Qbar)
    (hPneg : ∀ Q, Qbar ≤ Q → P Q ≤ 0) (hCm : MonotoneOn C (Set.Ici 0)) :
    ContinuousOn R (Set.Ici 0) ∧ ∀ qj, 0 ≤ qj → R qj ≤ Qbar := by
  have huniq : ∀ x, 0 ≤ x → ∀ z, 0 ≤ z → (∀ y, 0 ≤ y → courProfit P C y x ≤
      courProfit P C z x) → z = R x := fun x hx z hz hzm =>
    ce_max_unique (hconc x hx) hz (hR x hx).1 hzm (hR x hx).2
  have hbound : ∀ qj, 0 ≤ qj → R qj ≤ Qbar := by
    intro qj hqj
    by_contra hlt
    push Not at hlt
    have hR0 : 0 ≤ R qj := (hR qj hqj).1
    have hneg : P (R qj + qj) ≤ 0 := hPneg _ (by linarith)
    have hc : C 0 ≤ C (R qj) := hCm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hR0) hR0
    have hle : courProfit P C (R qj) qj ≤ courProfit P C 0 qj := by
      simp only [courProfit, zero_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hR0 hneg]
    have h0 : (0 : ℝ) = R qj := huniq qj hqj 0 le_rfl fun y hy => ((hR qj hqj).2 y hy).trans hle
    linarith
  refine ⟨ce_argmax_continuousOn (f := fun y x => courProfit P C y x) (B := Qbar)
    (by unfold courProfit; fun_prop) (fun x hx => ⟨(hR x hx).1, hbound x hx⟩)
    (fun x hx => (hR x hx).2) huniq, hbound⟩

/-- **Claim** (Tirole, §5.7.1.1, p. 224): if `P(0) > Cᵢ'(0)`, "each firm would like to produce
at least a small quantity if it were a monopoly": every best response to `qⱼ = 0` is positive. -/
theorem claim_5_7_b {P P' C C' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ y, HasDerivAt C (C' y) y) (h0 : C' 0 < P 0) {q : ℝ} (hq : IsCourBR P C 0 q) :
    0 < q := by
  have hd := cour_hasDerivAt_profit hP hC 0 0
  have he : courMarg P P' C' 0 0 = P 0 - C' 0 := by simp [courMarg]
  obtain ⟨y, hy, -, hlt⟩ := cour_exists_right hd (by rw [he]; linarith) one_pos
  have hlt' : courProfit P C 0 0 < courProfit P C y 0 := hlt
  rcases hq.1.lt_or_eq with h | h
  · exact h
  · have := hq.2 y hy.le
    rw [← h] at this
    linarith

/-- **Figure 5.7** (Tirole, §5.7.1.1, p. 225): the reaction curves intersect. If `R₁`, `R₂` are
continuous and nonnegative on `[0, ∞)` and firm 2 produces nothing in reaction to some
`a = R₂⁻¹(0)` exceeding firm 1's monopoly output `R₁(0)`, then there is `(q₁, q₂)` with
`q₁ = R₁(q₂)` and `q₂ = R₂(q₁)`. (Intermediate value theorem for `q₁ ↦ q₁ − R₁(R₂(q₁))` on
`[0, a]`; the symmetric condition `R₁⁻¹(0) > R₂(0)` is not needed for existence.) -/
theorem figure_5_7 {R₁ R₂ : ℝ → ℝ} (h₁ : ContinuousOn R₁ (Set.Ici 0))
    (h₂ : ContinuousOn R₂ (Set.Ici 0)) (h₁0 : ∀ x, 0 ≤ x → 0 ≤ R₁ x)
    (h₂0 : ∀ x, 0 ≤ x → 0 ≤ R₂ x) {a : ℝ} (ha : R₁ 0 < a) (hRa : R₂ a = 0) :
    ∃ q₁ q₂, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ = R₁ q₂ ∧ q₂ = R₂ q₁ := by
  have ha0 : 0 ≤ a := le_trans (h₁0 0 le_rfl) ha.le
  have hmaps : Set.MapsTo R₂ (Set.Icc 0 a) (Set.Ici 0) := fun x hx => Set.mem_Ici.2 (h₂0 x hx.1)
  have hcont : ContinuousOn (fun x => x - R₁ (R₂ x)) (Set.Icc 0 a) :=
    continuousOn_id.sub (h₁.comp (h₂.mono Set.Icc_subset_Ici_self) hmaps)
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x => x - R₁ (R₂ x)) 0) ((fun x => x - R₁ (R₂ x)) a) := by
    simp only [Set.mem_Icc, hRa]
    exact ⟨by linarith [h₁0 (R₂ 0) (h₂0 0 le_rfl)], by linarith⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc ha0 hcont hmem
  have hx0' : x - R₁ (R₂ x) = 0 := hx0
  exact ⟨x, R₂ x, hx.1, h₂0 x hx.1, by linarith, rfl⟩

/-- **Claim** (Tirole, §5.7.1.1, pp. 224-225): existence of a pure-strategy Cournot equilibrium
(Szidarovszky–Yakowitz). With continuous demand and costs, profits strictly concave in own output,
reaction functions `Rᵢ`, the compactness conditions of `claim_5_7_a`, and `R₂⁻¹(0) > R₁(0)`
(`R₂(a) = 0` for some `a > R₁(0)`), a Cournot equilibrium exists. -/
theorem claim_5_7_c {P C₁ C₂ R₁ R₂ : ℝ → ℝ} {Qbar a : ℝ} (hP : Continuous P)
    (hC₁ : Continuous C₁) (hC₂ : Continuous C₂)
    (hconc₁ : ∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit P C₁ y qj)
    (hconc₂ : ∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit P C₂ y qj)
    (hR₁ : ∀ qj, 0 ≤ qj → IsCourBR P C₁ qj (R₁ qj))
    (hR₂ : ∀ qj, 0 ≤ qj → IsCourBR P C₂ qj (R₂ qj)) (hQ : 0 ≤ Qbar)
    (hPneg : ∀ Q, Qbar ≤ Q → P Q ≤ 0) (hm₁ : MonotoneOn C₁ (Set.Ici 0))
    (hm₂ : MonotoneOn C₂ (Set.Ici 0)) (ha : R₁ 0 < a) (hRa : R₂ a = 0) :
    ∃ q₁ q₂, IsCourEqm P C₁ C₂ q₁ q₂ := by
  obtain ⟨c₁, -⟩ := claim_5_7_a hP hC₁ hconc₁ hR₁ hQ hPneg hm₁
  obtain ⟨c₂, -⟩ := claim_5_7_a hP hC₂ hconc₂ hR₂ hQ hPneg hm₂
  obtain ⟨q₁, q₂, h1, h2, e1, e2⟩ := figure_5_7 c₁ c₂ (fun x hx => (hR₁ x hx).1)
    (fun x hx => (hR₂ x hx).1) ha hRa
  refine ⟨q₁, q₂, ?_, ?_⟩
  · rw [e1]; exact hR₁ q₂ h2
  · rw [e2]; exact hR₂ q₁ h1

/-- The linear Cournot profit `qᵢ(1 − qᵢ − qⱼ) − cqᵢ` is strictly concave in own output. -/
theorem ce_strictConcave_linear (c qj : ℝ) :
    StrictConcaveOn ℝ (Set.Ici 0) fun y => courProfit (fun Q => 1 - Q) (fun z => c * z) y qj := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [courProfit, smul_eq_mul]
  have hxy2 : 0 < (x - y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hxy)))
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_pos (mul_pos ha hb) hxy2]

/-- **Claim** (Tirole, §5.7.1.1, p. 225): the conditions "are satisfied for linear demand and
constant marginal costs as long as the latter are not too high". For `P(Q) = 1 − Q`,
`Cᵢ(q) = cᵢq` with `0 ≤ cᵢ < 1` (so `P(0) > Cᵢ'(0)`) and `1 − 2c₂ + c₁ > 0`: the profits are
strictly concave in own output, the reaction functions are `Rᵢ(qⱼ) = max{0, (1 − qⱼ − cᵢ)/2}`,
`R₂⁻¹(0) = 1 − c₂ > R₁(0)`, and a Cournot equilibrium exists by `claim_5_7_c`. -/
theorem claim_5_7_d {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₁' : c₁ < 1) (h₂' : c₂ < 1)
    (h : 0 < 1 - 2 * c₂ + c₁) :
    (∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0)
      fun y => courProfit (fun Q => 1 - Q) (fun z => c₁ * z) y qj) ∧
    (∀ qj, 0 ≤ qj → StrictConcaveOn ℝ (Set.Ici 0)
      fun y => courProfit (fun Q => 1 - Q) (fun z => c₂ * z) y qj) ∧
    (fun Q : ℝ => 1 - Q) 0 > c₁ ∧ (fun Q : ℝ => 1 - Q) 0 > c₂ ∧
    max 0 ((1 - (1 - c₂) - c₂) / 2) = 0 ∧ max 0 ((1 - 0 - c₁) / 2) < 1 - c₂ ∧
    ∃ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) q₁ q₂ := by
  have hRa : max 0 ((1 - (1 - c₂) - c₂) / 2) = (0 : ℝ) := by
    rw [show (1 - (1 - c₂) - c₂) / 2 = (0 : ℝ) by ring, max_self]
  have hR0 : max 0 ((1 - 0 - c₁) / 2) < 1 - c₂ := max_lt (by linarith) (by linarith)
  refine ⟨fun qj _ => ce_strictConcave_linear c₁ qj, fun qj _ => ce_strictConcave_linear c₂ qj,
    show (1 : ℝ) - 0 > c₁ by linarith, show (1 : ℝ) - 0 > c₂ by linarith, hRa, hR0, ?_⟩
  exact claim_5_7_c (R₁ := fun qj => max 0 ((1 - qj - c₁) / 2))
    (R₂ := fun qj => max 0 ((1 - qj - c₂) / 2)) (Qbar := 1) (a := 1 - c₂)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun qj _ => ce_strictConcave_linear c₁ qj) (fun qj _ => ce_strictConcave_linear c₂ qj)
    (fun qj hqj => (claim_5_4_i c₁ hqj).1) (fun qj hqj => (claim_5_4_i c₂ hqj).1) zero_le_one
    (fun Q hQ => show 1 - Q ≤ 0 by linarith)
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy h₁)
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy h₂) hR0 hRa


/-! ### Footnote 21: the aggregate approach (p. 225) -/

/-- The first-order condition of footnote 21, `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q)`, as a function of total
output `Q` and own output `qᵢ`. -/
def ceAggFOC (P P' C' : ℝ → ℝ) (Q y : ℝ) : ℝ := P Q - C' y + y * P' Q

/-- `y` is firm `i`'s output `qᵢ(Q)` in footnote 21 at total output `Q`: a positive solution of
`P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0`, or `0` when there is none (in the Kuhn–Tucker form
`P(Q) − Cᵢ'(0) ≤ 0`). -/
def IsAggResponse (P P' C' : ℝ → ℝ) (Q y : ℝ) : Prop :=
  (0 < y ∧ ceAggFOC P P' C' Q y = 0) ∨ (y = 0 ∧ ceAggFOC P P' C' Q 0 ≤ 0)

theorem IsAggResponse.nonneg {P P' C' : ℝ → ℝ} {Q y : ℝ} (h : IsAggResponse P P' C' Q y) :
    0 ≤ y := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.le
  · exact h.ge

/-- **Footnote 21** (Tirole, §5.7.1.1, p. 225): "`qᵢ(Q)` is continuous and nonincreasing", and
strictly decreasing where positive. With `P` strictly decreasing, `P' ≤ 0` nonincreasing
(`P'' ≤ 0`) and `Cᵢ'` nondecreasing (`Cᵢ'' ≥ 0`), on `[0, ∞)`: if `Q < Q'` then
`qᵢ(Q') ≤ qᵢ(Q)`, strictly if `qᵢ(Q) > 0`. -/
theorem footnote_5_21_mono {P P' C' : ℝ → ℝ} (hP : StrictAntiOn P (Set.Ici 0))
    (hP'neg : ∀ Q, 0 ≤ Q → P' Q ≤ 0) (hP'anti : AntitoneOn P' (Set.Ici 0))
    (hC' : MonotoneOn C' (Set.Ici 0)) {Q Q' y y' : ℝ} (hQ : 0 ≤ Q) (hQQ : Q < Q')
    (hy : IsAggResponse P P' C' Q y) (hy' : IsAggResponse P P' C' Q' y') :
    y' ≤ y ∧ (0 < y → y' < y) := by
  have hy0 := hy.nonneg
  have hQ' : 0 ≤ Q' := by linarith
  have hPlt : P Q' < P Q := hP (Set.mem_Ici.2 hQ) (Set.mem_Ici.2 hQ') hQQ
  rcases hy' with ⟨hpos', hfoc'⟩ | ⟨h0', -⟩
  · unfold ceAggFOC at hfoc'
    have hneg' := hP'neg Q' hQ'
    rcases hy with ⟨hpos, hfoc⟩ | ⟨h0, hcorner⟩
    · unfold ceAggFOC at hfoc
      have hlt : y' < y := by
        by_contra hle
        push Not at hle
        have h1 : C' y ≤ C' y' := hC' (Set.mem_Ici.2 hy0) (Set.mem_Ici.2 hpos'.le) hle
        have h2 : P' Q' ≤ P' Q := hP'anti (Set.mem_Ici.2 hQ) (Set.mem_Ici.2 hQ') hQQ.le
        have h3 : y' * P' Q' ≤ y' * P' Q := mul_le_mul_of_nonneg_left h2 hpos'.le
        have h4 : y' * P' Q ≤ y * P' Q :=
          mul_le_mul_of_nonpos_right hle (hP'neg Q hQ)
        linarith
      exact ⟨hlt.le, fun _ => hlt⟩
    · exfalso
      unfold ceAggFOC at hcorner
      have h1 : C' 0 ≤ C' y' := hC' (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hpos'.le) hpos'.le
      have h3 : y' * P' Q' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos'.le hneg'
      linarith
  · rw [h0']
    exact ⟨hy0, id⟩

/-- At a given total output the aggregate response is unique when `P'(Q) < 0` and `Cᵢ'` is
nondecreasing. -/
theorem footnote_5_21_response_unique {P P' C' : ℝ → ℝ} (hC' : MonotoneOn C' (Set.Ici 0))
    {Q y y' : ℝ} (hP' : P' Q < 0) (hy : IsAggResponse P P' C' Q y)
    (hy' : IsAggResponse P P' C' Q y') : y = y' := by
  have key : ∀ a b, IsAggResponse P P' C' Q a → IsAggResponse P P' C' Q b → a < b → False := by
    intro a b ha hb hab
    have ha0 := ha.nonneg
    rcases hb with ⟨hb0, hbf⟩ | ⟨hb0, -⟩
    · have h1 : C' a ≤ C' b := hC' (Set.mem_Ici.2 ha0) (Set.mem_Ici.2 hb0.le) hab.le
      have h2 : b * P' Q < a * P' Q := mul_lt_mul_of_neg_right hab hP'
      unfold ceAggFOC at hbf
      rcases ha with ⟨-, haf⟩ | ⟨ha0', hac⟩
      · unfold ceAggFOC at haf; linarith
      · rw [ha0'] at h1 h2
        unfold ceAggFOC at hac
        linarith
    · linarith
  rcases lt_trichotomy y y' with h | h | h
  · exact (key y y' hy hy' h).elim
  · exact h
  · exact (key y' y hy' hy h).elim

/-- **Footnote 21** (Tirole, §5.7.1.1, p. 225): "a pure-strategy Cournot equilibrium is obtained
by finding an aggregate output such that `Q = Σᵢ qᵢ(Q)`". For `n` firms (MWG's
`IsCournotGenNE`, quantities in `[0, ∞)`), with `P` strictly decreasing, `P' ≤ 0` nonincreasing
and each `Cᵢ'` nondecreasing on `[0, ∞)`: `q` is a Cournot equilibrium iff every `qᵢ` is firm
`i`'s aggregate response to the total `Q = Σⱼ qⱼ`. -/
theorem footnote_5_21_eqm {ι : Type*} [Fintype ι] [DecidableEq ι] {P P' : ℝ → ℝ}
    {C C' : ι → ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hC : ∀ k y, HasDerivAt (C k) (C' k y) y)
    (hanti : StrictAntiOn P (Set.Ici 0)) (hP'neg : ∀ Q, 0 ≤ Q → P' Q ≤ 0)
    (hP'anti : AntitoneOn P' (Set.Ici 0)) (hC' : ∀ k, MonotoneOn (C' k) (Set.Ici 0))
    (q : ι → ℝ) :
    IsCournotGenNE P C q ↔ ∀ k, IsAggResponse P P' (C' k) (∑ j, q j) (q k) := by
  -- the profit of firm `k` as a function of its own output
  have hprof : ∀ k y, cournotGenProfit P C (Function.update q k y) k =
      P (y + (∑ j, q j - q k)) * y - C k y := by
    intro k y
    simp only [cournotGenProfit, Function.update_self, sum_update_eq]
  have hderiv : ∀ k R y, HasDerivAt (fun y => P (y + R) * y - C k y)
      (P' (y + R) * y + P (y + R) - C' k y) y := by
    intro k R y
    have h1 : HasDerivAt (fun y => y + R) 1 y := (hasDerivAt_id' y).add_const R
    have h2 := (hP (y + R)).comp y h1
    exact ((h2.mul (hasDerivAt_id' y)).sub (hC k y)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have hown : ∀ k, cournotGenProfit P C q k = P (q k + (∑ j, q j - q k)) * q k - C k (q k) := by
    intro k
    rw [← hprof, Function.update_eq_self]
  constructor
  · intro hq k
    rcases (hq.1 k).lt_or_eq with hk | hk
    · left
      refine ⟨hk, ?_⟩
      have := cc_foc hP hC hq hk
      unfold ceAggFOC
      linarith
    · right
      refine ⟨hk.symm, ?_⟩
      by_contra hpos
      push Not at hpos
      set R := ∑ j, q j - q k with hR
      have hQ : 0 + R = ∑ j, q j := by rw [hR, ← hk]; ring
      have hd := hderiv k R 0
      unfold ceAggFOC at hpos
      rw [← hQ] at hpos
      obtain ⟨y, hy, -, hlt⟩ := cour_exists_right hd (by linarith) one_pos
      have hle := hq.2 k y hy.le
      rw [hprof, hown, ← hR, ← hk] at hle
      linarith
  · intro hresp
    refine ⟨fun k => (hresp k).nonneg, fun k y hy => ?_⟩
    have hq0 : ∀ j, 0 ≤ q j := fun j => (hresp j).nonneg
    set R := ∑ j, q j - q k with hR
    have hR0 : 0 ≤ R := by
      rw [hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [add_sub_cancel_left]
      exact Finset.sum_nonneg fun j _ => hq0 j
    set f : ℝ → ℝ := fun y => P (y + R) * y - C k y with hf
    set g : ℝ → ℝ := fun y => P' (y + R) * y + P (y + R) - C' k y with hg
    have hfd : ∀ y, HasDerivAt f (g y) y := hderiv k R
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hfd y).continuousAt
    have hganti : ∀ a b, 0 ≤ a → a ≤ b → g b ≤ g a := by
      intro a b ha hab
      have hPab : P (b + R) ≤ P (a + R) :=
        hanti.antitoneOn (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
          (by linarith)
      have h1 : P' (b + R) * b ≤ P' (b + R) * a :=
        mul_le_mul_of_nonpos_left hab (hP'neg _ (by linarith))
      have h2 : P' (b + R) * a ≤ P' (a + R) * a :=
        mul_le_mul_of_nonneg_right
          (hP'anti (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)) ha
      have h3 : C' k a ≤ C' k b := hC' k (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith)) hab
      simp only [hg]
      linarith
    have hQ : q k + R = ∑ j, q j := by rw [hR]; ring
    have hgk : g (q k) ≤ 0 ∧ (0 < q k → g (q k) = 0) := by
      rcases hresp k with ⟨hpos, hfoc⟩ | ⟨h0, hcorner⟩
      · unfold ceAggFOC at hfoc
        rw [← hQ] at hfoc
        have : g (q k) = 0 := by simp only [hg]; linarith
        exact ⟨this.le, fun _ => this⟩
      · unfold ceAggFOC at hcorner
        rw [← hQ, h0] at hcorner
        refine ⟨?_, fun h => by rw [h0] at h; exact absurd h (lt_irrefl 0)⟩
        simp only [hg, h0]
        linarith
    have hval : ∀ z, cournotGenProfit P C (Function.update q k z) k = f z := fun z => by
      rw [hprof]
    rw [hval, hown]
    change f y ≤ f (q k)
    rcases lt_trichotomy y (q k) with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f g hlt hfc.continuousOn
        fun x _ => hfd x
      have hpos : 0 < q k := by linarith
      have hgξ : g (q k) ≤ g ξ := hganti ξ (q k) (by linarith [hξ.1]) hξ.2.le
      have hg0 := hgk.2 hpos
      rw [eq_div_iff (by linarith)] at hξe
      nlinarith [mul_le_mul_of_nonneg_right hgξ (sub_nonneg.2 hlt.le)]
    · rw [heq]
    · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f g hgt hfc.continuousOn
        fun x _ => hfd x
      have hgξ : g ξ ≤ g (q k) := hganti (q k) ξ (hq0 k) hξ.1.le
      rw [eq_div_iff (by linarith)] at hξe
      nlinarith [mul_le_mul_of_nonneg_right (hgξ.trans hgk.1) (sub_nonneg.2 hgt.le)]

/-- **Footnote 21** (Tirole, §5.7.1.1, p. 225): `Q = Σᵢ qᵢ(Q)` has a solution, and only one. If
each `qᵢ(Q)` is continuous on `[0, Q̄]` and nonincreasing on `[0, ∞)`, `Σᵢ qᵢ(0) ≥ 0` and
`Σᵢ qᵢ(Q̄) < Q̄` (Tirole: for `Q̄` with `P(Q̄) = 0`), there is exactly one `Q ≥ 0` with
`Q = Σᵢ qᵢ(Q)`, and it lies in `[0, Q̄]`. The problem is one-dimensional, so the intermediate
value theorem replaces Brouwer's theorem. -/
theorem footnote_5_21 {ι : Type*} [Fintype ι] {qf : ι → ℝ → ℝ} {Qbar : ℝ} (hQbar : 0 ≤ Qbar)
    (hc : ∀ i, ContinuousOn (qf i) (Set.Icc 0 Qbar)) (hanti : ∀ i, AntitoneOn (qf i) (Set.Ici 0))
    (h0 : 0 ≤ ∑ i, qf i 0) (hbar : ∑ i, qf i Qbar < Qbar) :
    ∃ Q ∈ Set.Icc 0 Qbar, Q = ∑ i, qf i Q ∧ ∀ Q', 0 ≤ Q' → Q' = ∑ i, qf i Q' → Q' = Q := by
  have hcont : ContinuousOn (fun Q => Q - ∑ i, qf i Q) (Set.Icc 0 Qbar) :=
    continuousOn_id.sub (continuousOn_finsetSum _ fun i _ => hc i)
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun Q => Q - ∑ i, qf i Q) 0)
      ((fun Q => Q - ∑ i, qf i Q) Qbar) := by
    simp only [Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Q, hQ, hQ0⟩ := intermediate_value_Icc hQbar hcont hmem
  have hQ0' : Q - ∑ i, qf i Q = 0 := hQ0
  have hmono : ∀ a b, 0 ≤ a → a < b → ∑ i, qf i b ≤ ∑ i, qf i a := fun a b ha hab =>
    Finset.sum_le_sum fun i _ =>
      hanti i (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (by linarith)) hab.le
  refine ⟨Q, hQ, by linarith, fun Q' hQ' hfix => ?_⟩
  rcases lt_trichotomy Q' Q with h | h | h
  · have := hmono Q' Q hQ' h; linarith
  · exact h
  · have := hmono Q Q' hQ.1 h; linarith

/-- **Footnote 21, instance** (Tirole, p. 225). `n` firms, `P(Q) = 1 − Q` and
`Cᵢ(q) = cᵢq + q²/2` with `cᵢ ≥ 0`: `qᵢ(Q) = max{0, (1 − Q − cᵢ)/2}` is the aggregate
response, every hypothesis of `footnote_5_21_mono`, `footnote_5_21_eqm` and `footnote_5_21` holds
(with `Q̄ = 1`), and the unique fixed point gives a Cournot equilibrium. -/
theorem footnote_5_21_instance {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) :
    StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) ∧
    (∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q) ∧
    (∀ k y, HasDerivAt (fun y => c k * y + y ^ 2 / 2) (c k + y) y) ∧
    (∀ i Q, 0 ≤ Q → IsAggResponse (fun Q => 1 - Q) (fun _ => -1) (fun y => c i + y) Q
      (max 0 ((1 - Q - c i) / 2))) ∧
    (∃ Q ∈ Set.Icc (0 : ℝ) 1, Q = ∑ i, max 0 ((1 - Q - c i) / 2) ∧
      ∀ Q', 0 ≤ Q' → Q' = ∑ i, max 0 ((1 - Q' - c i) / 2) → Q' = Q) ∧
    ∃ q : ι → ℝ, IsCournotGenNE (fun Q => 1 - Q) (fun k y => c k * y + y ^ 2 / 2) q := by
  have hP : StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) := fun x _ y _ h =>
    show 1 - y < 1 - x by linarith
  have hPd : ∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q := fun Q => by
    simpa using (hasDerivAt_id' Q).const_sub 1
  have hCd : ∀ k y, HasDerivAt (fun y => c k * y + y ^ 2 / 2) (c k + y) y := fun k y => by
    have := ((hasDerivAt_id' y).const_mul (c k)).add ((hasDerivAt_pow 2 y).div_const 2)
    exact this.congr_deriv (by ring)
  have hresp : ∀ i Q, 0 ≤ Q → IsAggResponse (fun Q => 1 - Q) (fun _ => -1) (fun y => c i + y)
      Q (max 0 ((1 - Q - c i) / 2)) := by
    intro i Q _
    unfold IsAggResponse ceAggFOC
    rcases lt_or_ge 0 ((1 - Q - c i) / 2) with h | h
    · left
      rw [max_eq_right h.le]
      exact ⟨h, by ring⟩
    · right
      rw [max_eq_left h]
      exact ⟨rfl, by linarith⟩
  have hfix := footnote_5_21 (qf := fun i Q => max 0 ((1 - Q - c i) / 2)) zero_le_one
    (fun i => by fun_prop)
    (fun i x _ y _ hxy => max_le_max le_rfl (by linarith))
    (Finset.sum_nonneg fun i _ => le_max_left _ _)
    (by
      have : ∀ i, max 0 ((1 - 1 - c i) / 2) = (0 : ℝ) := fun i =>
        max_eq_left (by linarith [hc0 i])
      simp only [this, Finset.sum_const_zero]
      norm_num)
  refine ⟨hP, hPd, hCd, hresp, hfix, ?_⟩
  obtain ⟨Q, hQ, hQe, -⟩ := hfix
  refine ⟨fun i => max 0 ((1 - Q - c i) / 2), ?_⟩
  rw [footnote_5_21_eqm hPd (fun k y => hCd k y) hP (fun _ _ => by norm_num)
    (fun _ _ _ _ _ => le_rfl) (fun k x _ y _ hxy => show c k + x ≤ c k + y by linarith)]
  intro k
  rw [← hQe]
  exact hresp k Q hQ.1

/-! ### The large-`n` remark (p. 225) -/

/-- **Claim** (Tirole, §5.7.1.1, p. 225, Remark): with many firms the profit is eventually
strictly concave. The second derivative of `Πⁱ` is `qᵢP''(Q) + 2P'(Q) − Cᵢ''(qᵢ)` (`eq_5_7`).
Along a sequence of markets (firms `n → ∞`, demand fixed) with `Cᵢ'' ≥ 0`, `P'(Qₙ)` converging
to a strictly negative constant, `P''(Qₙ)` bounded and `qᵢ,ₙ → 0`, the second derivative is
eventually strictly negative. (Precise form: the sign at the relevant outputs.) -/
theorem claim_5_7_e {q P' P'' C'' : ℕ → ℝ} {L M : ℝ} (hL : L < 0)
    (hP' : Tendsto P' atTop (𝓝 L)) (hq : Tendsto q atTop (𝓝 0))
    (hM : ∀ n, |P'' n| ≤ M) (hC : ∀ n, 0 ≤ C'' n) :
    ∀ᶠ n in atTop, q n * P'' n + 2 * P' n - C'' n < 0 := by
  have hqa : Tendsto (fun n => |q n| * M) atTop (𝓝 0) := by
    simpa using hq.abs.mul_const M
  have h1 : Tendsto (fun n => q n * P'' n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hqa
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg _)
  have h2 : Tendsto (fun n => q n * P'' n + 2 * P' n) atTop (𝓝 (0 + 2 * L)) :=
    h1.add (hP'.const_mul 2)
  have h3 := h2.eventually (gt_mem_nhds (by linarith : 0 + 2 * L < 0))
  filter_upwards [h3] with n hn
  linarith [hC n]

/-- **Claim 5.7.e, instance**: `P'(Qₙ) = −1`, `P''(Qₙ) = 0`, `Cᵢ'' = 0`, `qᵢ,ₙ = 1/(n + 1)`. -/
theorem claim_5_7_e_instance :
    ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1)) * 0 + 2 * (-1) - 0 < (0 : ℝ) :=
  claim_5_7_e (q := fun n => 1 / ((n : ℝ) + 1)) (P' := fun _ => -1) (P'' := fun _ => 0)
    (C'' := fun _ => 0) (M := 0) (by norm_num) tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => by simp) (fun _ => le_rfl)

/-! ### The second approach: symmetric firms, convex costs (pp. 225-226) -/

/-- Bridge to MWG: a best response in the exact Cournot form is MWG's `IsBROn` on `[0, ∞)` with
rivals' aggregate output `qⱼ`. -/
theorem ce_courBR_iff_isBROn (P C : ℝ → ℝ) (qj y : ℝ) :
    IsCourBR P C qj y ↔ IsBROn P C (Set.Ici 0) qj y := by
  have h : ∀ z, courProfit P C z qj = cbrProfit P C qj z := fun z => by
    simp only [courProfit, cbrProfit]; rw [add_comm]; ring
  simp only [IsCourBR, IsBROn, Set.mem_Ici, h]

/-- **Claim** (Tirole, §5.7.1.1, p. 225; McManus, Roberts–Sonnenschein): "the convex-cost
assumption implies that jumps in the reaction function (which is the same for all firms) are
jumps up". If `P` is strictly decreasing and `C` convex on `[0, ∞)`, and `R(q)` is a best
response to every `q ≥ 0`, then `q ↦ q + R(q)` is nondecreasing, and wherever `R` has left and
right limits `L`, `U` at `q₀ > 0`, `L ≤ U`. No assumption on `P''`. From MWG's
Exercise 12.C.8(c). -/
theorem claim_5_7_f {P C R : ℝ → ℝ} (hP : StrictAntiOn P (Set.Ici 0))
    (hC : ConvexOn ℝ (Set.Ici 0) C) (hR : ∀ q, 0 ≤ q → IsCourBR P C q (R q)) :
    MonotoneOn (fun q => R q + q) (Set.Ici 0) ∧
      ∀ q₀ L U : ℝ, 0 < q₀ → Tendsto R (𝓝[<] q₀) (𝓝 L) → Tendsto R (𝓝[>] q₀) (𝓝 U) →
        L ≤ U := by
  have hb : ∀ q, 0 ≤ q → IsBROn P C (Set.Ici 0) q (R q) := fun q hq =>
    (ce_courBR_iff_isBROn P C q (R q)).1 (hR q hq)
  exact ⟨exercise_12_C_8c_monotone hP hC Set.ordConnected_Ici subset_rfl hb,
    fun q₀ L U hq₀ hL hU =>
      exercise_12_C_8c_jump hP hC Set.ordConnected_Ici subset_rfl hb hq₀ hL hU⟩

/-- **Claim 5.7.f, instance**: `P(Q) = 2 − Q`, `C(q) = q²`, `R(q) = max{0, (2 − q)/4}` (MWG's
`cbrSelLinear`). -/
theorem claim_5_7_f_instance :
    StrictAntiOn (fun Q : ℝ => 2 - Q) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun y : ℝ => y ^ 2) ∧
      ∀ q : ℝ, 0 ≤ q → IsCourBR (fun Q => 2 - Q) (fun y => y ^ 2) q (cbrSelLinear q) := by
  obtain ⟨h1, h2, -, h4, -⟩ := exercise_12_C_8c_instance
  exact ⟨h1, h2, fun q hq => (ce_courBR_iff_isBROn _ _ q _).2 (h4 q hq)⟩

/-- A reaction function jumping down across the diagonal (Figure 5.8, left panel). -/
noncomputable def ceJumpDown (q : ℝ) : ℝ := if q < 1 / 2 then 1 - q / 2 else (1 - q) / 2

/-- **Figure 5.8, left panel** (Tirole, §5.7.1.1, p. 226): "jumps down and nonexistence". The
function `R(q) = 1 − q/2` for `q < 1/2`, `(1 − q)/2` for `q ≥ 1/2`, is decreasing, jumps down from
values `≥ 3/4` to values `≤ 1/4` at `q = 1/2`, and crosses the 45° line nowhere: no `q` is an
optimal reaction to itself. (The right panel, "jumps up and existence", is `claim_5_7_g`.) -/
theorem figure_5_8 :
    (∀ q, q < 1 / 2 → 3 / 4 < ceJumpDown q) ∧ (∀ q, 1 / 2 ≤ q → ceJumpDown q ≤ 1 / 4) ∧
      ∀ q, ceJumpDown q ≠ q := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q => ?_⟩
  · simp only [ceJumpDown, hq, ↓reduceIte]; linarith
  · simp only [ceJumpDown, not_lt.2 hq, ↓reduceIte]; linarith
  · unfold ceJumpDown
    split_ifs with h
    · intro e; linarith
    · intro e; push Not at h; linarith

/-- **Claim** (Tirole, §5.7.1.1, p. 225; McManus, Roberts–Sonnenschein, Vives): existence for
symmetric firms with a convex cost. With `P` continuous and strictly decreasing on `[0, ∞)`,
`P(Q) ≤ 0` for `Q ≥ Q̄`, and `C` continuous, convex and nondecreasing on `[0, ∞)`, the duopoly has
a symmetric pure-strategy Cournot equilibrium `(x, x)` on quantities `[0, ∞)`. Proof: MWG's
fixed-point step for Exercise 12.C.8(d) on `[0, Q̄]` (part (c) plus a supremum argument), and
outputs above `Q̄` earn at most the profit of producing nothing. -/
theorem claim_5_7_g {P C : ℝ → ℝ} {Qbar : ℝ} (hQ : 0 ≤ Qbar) (hPc : Continuous P)
    (hCc : Continuous C) (hP : StrictAntiOn P (Set.Ici 0)) (hC : ConvexOn ℝ (Set.Ici 0) C)
    (hPneg : ∀ Q, Qbar ≤ Q → P Q ≤ 0) (hCm : MonotoneOn C (Set.Ici 0)) :
    ∃ x, 0 ≤ x ∧ IsCourEqm P C C x x := by
  obtain ⟨x, hx, hbr⟩ := cbr_symmetric_fixed_point (m := 1) hQ zero_le_one hPc hCc hP hC
  have hconv : ∀ y, cbrProfit P C (1 * x) y = courProfit P C y x := fun y => by
    simp only [cbrProfit, courProfit]; rw [one_mul, add_comm x y]; ring
  have hbr' : IsCourBR P C x x := by
    refine ⟨hx.1, fun y hy => ?_⟩
    rcases le_or_gt y Qbar with hyQ | hyQ
    · have := hbr.2 y ⟨hy, hyQ⟩
      rwa [hconv, hconv] at this
    · have h0 := hbr.2 0 ⟨le_rfl, hQ⟩
      rw [hconv, hconv] at h0
      have hneg : P (y + x) ≤ 0 := hPneg _ (by linarith [hx.1])
      have hc : C 0 ≤ C y := hCm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
      have : courProfit P C y x ≤ courProfit P C 0 x := by
        simp only [courProfit, zero_mul]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hy hneg]
      linarith
  exact ⟨x, hx.1, hbr', hbr'⟩

/-- **Claim 5.7.g, instance**: `P(Q) = 2 − Q`, `C(q) = q²`, `Q̄ = 2`. -/
theorem claim_5_7_g_instance :
    ∃ x, 0 ≤ x ∧ IsCourEqm (fun Q : ℝ => 2 - Q) (fun y => y ^ 2) (fun y => y ^ 2) x x :=
  claim_5_7_g (Qbar := 2) (by norm_num) (by fun_prop) (by fun_prop)
    (fun x _ y _ h => show 2 - y < 2 - x by linarith) (convexOn_pow 2)
    (fun Q hQ => show 2 - Q ≤ 0 by linarith)
    (fun a ha b _ h => pow_le_pow_left₀ (Set.mem_Ici.1 ha) h 2)

/-! ### Footnote 23 (p. 225) -/

/-- The symmetric difference quotient `(f(x − ε) − f(x + ε))/ε` tends to `−2f'(x)` as
`ε → 0⁺`. -/
theorem ce_symm_quot {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    Tendsto (fun ε => (f (x - ε) - f (x + ε)) / ε) (𝓝[>] 0) (𝓝 (-2 * d)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 hf
  have h1 : Tendsto (fun t => t⁻¹ • (f (x + t) - f x)) (𝓝[>] 0) (𝓝 d) :=
    h.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_neg.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.2 (ne_of_gt ht)
  have h2 := h.comp hneg
  have h3 := (h2.add h1).const_mul (-1)
  rw [show -1 * (d + d) = -2 * d by ring] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  simp only [Function.comp, smul_eq_mul, ← sub_eq_add_neg]
  field_simp
  ring

/-- **Footnote 23** (Tirole, §5.7.1.1, p. 225), in the footnote's own setting: zero costs; for
`q₁ − ε` the optimal reaction is `q₂` and for `q₁ + ε` it is `q₂' < q₂`, for all small `ε > 0`.
This is impossible: there is no jump down. The proof adds the two optimality inequalities and
expands to first order in `ε` (`−q₂P'(q₁ + q₂) ≥ −q₂'P'(q₁ + q₂')`), as in the footnote; it then
needs the first-order conditions `P + qP' = 0` at `q₂` and `q₂'` (which hold in the limit), which
the footnote omits. `P'' ≥ 0` is not used. Assumes `q₂' > 0`. -/
theorem footnote_5_23 {P P' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hanti : StrictAntiOn P (Set.Ici 0)) {q₁ q₂ q₂' ε₀ : ℝ} (hq₁ : 0 < q₁) (hε₀ : 0 < ε₀)
    (h0 : 0 < q₂') (hlt : q₂' < q₂)
    (hopt : ∀ ε, 0 < ε → ε < ε₀ →
      (∀ y, 0 ≤ y → y * P (q₁ - ε + y) ≤ q₂ * P (q₁ - ε + q₂)) ∧
      (∀ y, 0 ≤ y → y * P (q₁ + ε + y) ≤ q₂' * P (q₁ + ε + q₂'))) : False := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun Q => (hP Q).continuousAt
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  -- both are optimal reactions to `q₁` (limit `ε → 0⁺`)
  have hlim : ∀ (s : ℝ) (z : ℝ), (∀ ε, 0 < ε → ε < ε₀ →
      ∀ y, 0 ≤ y → y * P (q₁ + s * ε + y) ≤ z * P (q₁ + s * ε + z)) →
      ∀ y, 0 ≤ y → y * P (q₁ + y) ≤ z * P (q₁ + z) := by
    intro s z hs y hy
    have hc : Continuous fun ε : ℝ => z * P (q₁ + s * ε + z) - y * P (q₁ + s * ε + y) := by
      fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have : 0 ≤ z * P (q₁ + s * 0 + z) - y * P (q₁ + s * 0 + y) := by
      refine ge_of_tendsto ht ?_
      filter_upwards [hev] with ε hε
      have := hs ε hε.1 hε.2 y hy
      linarith
    simp only [mul_zero, add_zero] at this
    linarith
  have hopt₂ := hlim (-1) q₂ fun ε h1 h2 y hy => by
    have := (hopt ε h1 h2).1 y hy
    rwa [show q₁ + -1 * ε = q₁ - ε by ring]
  have hopt₂' := hlim 1 q₂' fun ε h1 h2 y hy => by
    have := (hopt ε h1 h2).2 y hy
    rwa [show q₁ + 1 * ε = q₁ + ε by ring]
  -- first-order conditions at `q₂` and `q₂'`
  have hfoc : ∀ z, 0 < z → (∀ y, 0 ≤ y → y * P (q₁ + y) ≤ z * P (q₁ + z)) →
      P (q₁ + z) + z * P' (q₁ + z) = 0 := by
    intro z hz hmax
    have hd : HasDerivAt (fun y => y * P (q₁ + y)) (P (q₁ + z) + z * P' (q₁ + z)) z := by
      have h1 : HasDerivAt (fun y => q₁ + y) 1 z := (hasDerivAt_id' z).const_add q₁
      exact ((hasDerivAt_id' z).mul ((hP (q₁ + z)).comp z h1)).congr_deriv
        (by simp only [Function.comp_apply]; ring)
    have hloc : IsLocalMax (fun y => y * P (q₁ + y)) z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy => hmax y (le_of_lt hy)
    exact hloc.hasDerivAt_eq_zero hd
  have f₂ := hfoc q₂ (by linarith) hopt₂
  have f₂' := hfoc q₂' h0 hopt₂'
  -- adding the two inequalities and the first-order expansion in `ε`
  have hT := (ce_symm_quot (hP (q₁ + q₂))).const_mul q₂
  have hT' := (ce_symm_quot (hP (q₁ + q₂'))).const_mul q₂'
  have hle : q₂' * (-2 * P' (q₁ + q₂')) ≤ q₂ * (-2 * P' (q₁ + q₂)) := by
    refine le_of_tendsto_of_tendsto hT' hT ?_
    filter_upwards [hev] with ε hε
    have a1 := (hopt ε hε.1 hε.2).1 q₂' h0.le
    have a2 := (hopt ε hε.1 hε.2).2 q₂ (by linarith)
    rw [show q₁ - ε + q₂' = q₁ + q₂' - ε by ring, show q₁ - ε + q₂ = q₁ + q₂ - ε by ring] at a1
    rw [show q₁ + ε + q₂ = q₁ + q₂ + ε by ring, show q₁ + ε + q₂' = q₁ + q₂' + ε by ring] at a2
    have key : q₂' * (P (q₁ + q₂' - ε) - P (q₁ + q₂' + ε)) ≤
        q₂ * (P (q₁ + q₂ - ε) - P (q₁ + q₂ + ε)) := by linarith
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hε.1).2 key
  have hPlt : P (q₁ + q₂) < P (q₁ + q₂') :=
    hanti (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)
  linarith

/-- **Footnote 23, the gap** (Tirole, p. 225): the two added inequalities alone give no
contradiction when `P'' ≥ 0`. For the linear demand `P(Q) = 1 − Q` (`P'' = 0`), every
`q₂' < q₂` and every `ε`, the sum `q₂[P(q₁ − ε + q₂) − P(q₁ + ε + q₂)] ≥
q₂'[P(q₁ − ε + q₂') − P(q₁ + ε + q₂')]` holds (it reads `2εq₂ ≥ 2εq₂'`), and so does its
first-order form `−q₂P' ≥ −q₂'P'`; the contradiction in `footnote_5_23` comes from the
first-order conditions. -/
theorem footnote_5_23_gap {q₁ q₂ q₂' ε : ℝ} (hlt : q₂' < q₂) (hε : 0 ≤ ε) :
    q₂' * ((1 - (q₁ - ε + q₂')) - (1 - (q₁ + ε + q₂'))) ≤
      q₂ * ((1 - (q₁ - ε + q₂)) - (1 - (q₁ + ε + q₂))) ∧
    -q₂' * (-1 : ℝ) ≤ -q₂ * (-1) := by
  constructor
  · nlinarith
  · linarith

/-- **Footnote 23, instance**: zero costs, `P(Q) = 1 − Q` is differentiable and strictly
decreasing (the hypotheses of `footnote_5_23` other than the optimality family, which the theorem
shows to be contradictory), and with zero cost the reaction function `R(q) = max{0, (1 − q)/2}`
satisfies `claim_5_7_f` (no downward jump). -/
theorem footnote_5_23_instance :
    (∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q) ∧
      StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (fun _ : ℝ => (0 : ℝ))
      ∧ ∀ q : ℝ, 0 ≤ q → IsCourBR (fun Q => 1 - Q) (fun _ => 0) q (max 0 ((1 - q - 0) / 2)) := by
  refine ⟨fun Q => by simpa using (hasDerivAt_id' Q).const_sub 1,
    fun x _ y _ h => show 1 - y < 1 - x by linarith, convexOn_const 0 (convex_Ici 0),
    fun q hq => ?_⟩
  have h := (claim_5_4_i 0 hq).1
  simpa using h


/-! ### Uniqueness (pp. 225-226) -/

/-- **Figure 5.9** (Tirole, §5.7.1.2, p. 226): "even if it exists, a pure-strategy Cournot
equilibrium need not be unique". With MWG's concave, strictly decreasing kinked demand
`P(Q) = 1 + min(2 − Q/2, 9 − 4Q)` (`cbrDemandE`) and costs `C(q) = q`, every `(t, 2 − t)` with
`t ∈ [1/2, 3/2]` is a Cournot equilibrium (from MWG's Exercise 12.C.8(e)). -/
theorem figure_5_9 :
    (∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      IsCourEqm cbrDemandE (fun y => y) (fun y => y) t (2 - t)) ∧
    IsCourEqm cbrDemandE (fun y => y) (fun y => y) 1 1 ∧
    IsCourEqm cbrDemandE (fun y => y) (fun y => y) (1 / 2) (3 / 2) := by
  have h : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      IsCourEqm cbrDemandE (fun y => y) (fun y => y) t (2 - t) := by
    intro t ht
    exact ⟨(ce_courBR_iff_isBROn _ _ _ _).2 (cbrDemandE_br (by linarith [ht.1])
        (by linarith [ht.2]) (by ring)),
      (ce_courBR_iff_isBROn _ _ _ _).2 (cbrDemandE_br (by linarith [ht.2])
        (by linarith [ht.1]) (by ring))⟩
  refine ⟨h, ?_, ?_⟩
  · have := h 1 ⟨by norm_num, by norm_num⟩
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at this
  · have := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rwa [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at this

/-- **Claim** (Tirole, §5.7.1.2, p. 226): differentiating `Πⁱᵢ(Rᵢ(qⱼ), qⱼ) = 0` gives the slope
of the reaction curve, `|Rᵢ'(qⱼ)| = |Πⁱᵢⱼ/Πⁱᵢᵢ|` (from `introII_eq_5`). -/
theorem claim_5_7_h {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' b : ℝ}
    (hR4 : ∀ b, D (R b) b = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R b) b • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R b) b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R b, b))
    (hR : HasDerivAt R R' b) (hne : D₁₁ (R b) b ≠ 0) :
    |R'| = |D₁₂ (R b) b / D₁₁ (R b) b| := by
  rw [introII_eq_5 hR4 hD hR hne, div_neg, abs_neg]

/-- Under `h' > 0` at every zero of a continuous `h`, `h` has no two distinct zeros. -/
theorem ce_two_zeros_false {h h' : ℝ → ℝ} (hc : Continuous h)
    (hd : ∀ z, h z = 0 → HasDerivAt h (h' z) z) (hpos : ∀ z, h z = 0 → 0 < h' z)
    {z₁ z₂ : ℝ} (h₁ : h z₁ = 0) (h₂ : h z₂ = 0) (hlt : z₁ < z₂) : False := by
  have hneg : HasDerivAt (fun x => -h x) (-h' z₂) z₂ := (hd z₂ h₂).neg
  obtain ⟨y, hy1, hy2, hyv⟩ :=
    cour_exists_left hneg (by linarith [hpos z₂ h₂]) (sub_pos.2 hlt)
  have hy : h y < 0 := by
    have : -h z₂ < -h y := hyv
    linarith
  set S : Set ℝ := Set.Icc z₁ y ∩ {x | h x = 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_eq hc continuous_const)
  have hSne : S.Nonempty := ⟨z₁, ⟨le_rfl, by linarith⟩, h₁⟩
  have hSb : BddAbove S := ⟨y, fun x hx => hx.1.2⟩
  have hs := hSc.csSup_mem hSne hSb
  have hs0 : h (sSup S) = 0 := hs.2
  have hsy : sSup S < y := lt_of_le_of_ne hs.1.2 fun e => by rw [e] at hs0; linarith
  obtain ⟨x, hx1, hx2, hxv⟩ :=
    cour_exists_right (hd _ hs0) (hpos _ hs0) (sub_pos.2 hsy)
  have hx0 : 0 < h x := by linarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' (by linarith : x ≤ y) hc.continuousOn
    (⟨hy.le, hx0.le⟩ : (0 : ℝ) ∈ Set.Icc (h y) (h x))
  have hwS : w ∈ S := ⟨⟨by linarith [hs.1.1, hw.1], hw.2⟩, hw0⟩
  have := le_csSup hSb hwS
  linarith [hw.1]

/-- **Claim** (Tirole, §5.7.1.2, p. 226): "a sufficient condition for reaction curves to
intersect only once is that whenever they intersect, `R₁` is steeper than `R₂`". In the
`(q₁, q₂)` plane the curve `q₁ = R₁(q₂)` has slope `1/R₁'` and `q₂ = R₂(q₁)` slope `R₂'`; for
downward-sloping curves "`R₁` steeper" is `R₁'(q₂)R₂'(q₁) < 1`. If this holds at every
intersection, there is at most one. -/
theorem claim_5_7_i {R₁ R₂ R₁' R₂' : ℝ → ℝ} (hR₁ : ∀ x, HasDerivAt R₁ (R₁' x) x)
    (hR₂ : ∀ x, HasDerivAt R₂ (R₂' x) x)
    (hsteep : ∀ q₁ q₂, q₁ = R₁ q₂ → q₂ = R₂ q₁ → R₁' q₂ * R₂' q₁ < 1)
    {q₁ q₂ q₁' q₂' : ℝ} (e₁ : q₁ = R₁ q₂) (e₂ : q₂ = R₂ q₁) (e₁' : q₁' = R₁ q₂')
    (e₂' : q₂' = R₂ q₁') : q₁ = q₁' ∧ q₂ = q₂' := by
  have hd : ∀ x, HasDerivAt (fun x => x - R₁ (R₂ x)) (1 - R₁' (R₂ x) * R₂' x) x := fun x =>
    (hasDerivAt_id' x).sub ((hR₁ (R₂ x)).comp x (hR₂ x))
  have hc : Continuous fun x => x - R₁ (R₂ x) :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hpos : ∀ z, z - R₁ (R₂ z) = 0 → 0 < 1 - R₁' (R₂ z) * R₂' z := fun z hz => by
    have := hsteep z (R₂ z) (by linarith) rfl
    linarith
  have z₁ : q₁ - R₁ (R₂ q₁) = 0 := by rw [← e₂]; linarith
  have z₂ : q₁' - R₁ (R₂ q₁') = 0 := by rw [← e₂']; linarith
  have heq : q₁ = q₁' := by
    rcases lt_trichotomy q₁ q₁' with h | h | h
    · exact (ce_two_zeros_false hc (fun z _ => hd z) hpos z₁ z₂ h).elim
    · exact h
    · exact (ce_two_zeros_false hc (fun z _ => hd z) hpos z₂ z₁ h).elim
  exact ⟨heq, by rw [e₂, e₂', heq]⟩

/-- **Claim** (Tirole, §5.7.1.2, p. 226): `|Πⁱᵢᵢ| > |Πⁱᵢⱼ|` gives `|Rᵢ'| < 1` (via the slope
formula `claim_5_7_h`). -/
theorem claim_5_7_j {D D₁₁ D₁₂ : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {R' b : ℝ}
    (hR4 : ∀ b, D (R b) b = 0)
    (hD : HasFDerivAt (fun z : ℝ × ℝ => D z.1 z.2)
      (D₁₁ (R b) b • ContinuousLinearMap.fst ℝ ℝ ℝ + D₁₂ (R b) b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (R b, b))
    (hR : HasDerivAt R R' b) (hne : D₁₁ (R b) b ≠ 0)
    (hdom : |D₁₂ (R b) b| < |D₁₁ (R b) b|) : |R'| < 1 := by
  rw [claim_5_7_h hR4 hD hR hne, abs_div]
  exact (div_lt_one (abs_pos.2 hne)).2 hdom

/-- **Claim** (Tirole, §5.7.1.2, p. 226): "a sufficient condition for this to hold is that the
derivatives of the reaction functions be less than 1 in absolute value": with `|R₁'| < 1` and
`|R₂'| < 1` everywhere, `R₁'R₂' < 1`, so the reaction curves intersect at most once
(`claim_5_7_i`). -/
theorem claim_5_7_k {R₁ R₂ R₁' R₂' : ℝ → ℝ} (hR₁ : ∀ x, HasDerivAt R₁ (R₁' x) x)
    (hR₂ : ∀ x, HasDerivAt R₂ (R₂' x) x) (h₁ : ∀ x, |R₁' x| < 1) (h₂ : ∀ x, |R₂' x| < 1)
    {q₁ q₂ q₁' q₂' : ℝ} (e₁ : q₁ = R₁ q₂) (e₂ : q₂ = R₂ q₁) (e₁' : q₁' = R₁ q₂')
    (e₂' : q₂' = R₂ q₁') : q₁ = q₁' ∧ q₂ = q₂' := by
  refine claim_5_7_i hR₁ hR₂ (fun a b _ _ => ?_) e₁ e₂ e₁' e₂'
  have := le_abs_self (R₁' b * R₂' a)
  rw [abs_mul] at this
  nlinarith [h₁ b, h₂ a, abs_nonneg (R₁' b), abs_nonneg (R₂' a)]

/-- **Claim** (Tirole, §5.7.1.2, p. 226): "this condition is satisfied for linear demand and
constant returns to scale, for which the slope of the reaction functions is `1/2`". For
`P(Q) = 1 − Q`, `C(q) = cq`: `Πⁱᵢᵢ = −2`, `Πⁱᵢⱼ = −1` (from `cour_hasFDerivAt_marg`), the
interior reaction function `R(b) = (1 − b − c)/2` solves `Πⁱᵢ(R(b), b) = 0`, the slope formula
gives `|R'| = |−1/−2| = 1/2 < 1`, and the two interior reaction curves meet at most once. -/
theorem claim_5_7_l (c c₂ : ℝ) :
    (∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0) ∧
    (∀ q b, HasFDerivAt (fun z : ℝ × ℝ =>
        courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) z.1 z.2)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, b)) ∧
    |(-1 / 2 : ℝ)| = |(-1 : ℝ) / -2| ∧ |(-1 : ℝ)| < |(-2 : ℝ)| ∧
    |(-1 / 2 : ℝ)| = 1 / 2 ∧ |(-1 / 2 : ℝ)| < 1 ∧
    ∀ q₁ q₂ q₁' q₂' : ℝ, q₁ = (1 - q₂ - c) / 2 → q₂ = (1 - q₁ - c₂) / 2 →
      q₁' = (1 - q₂' - c) / 2 → q₂' = (1 - q₁' - c₂) / 2 → q₁ = q₁' ∧ q₂ = q₂' := by
  have hR4 : ∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0 :=
    fun b => by simp only [courMarg]; ring
  have hD : ∀ q b, HasFDerivAt (fun z : ℝ × ℝ =>
      courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) z.1 z.2)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, b) := by
    intro q b
    have h := cour_hasFDerivAt_marg (P := fun Q => 1 - Q) (P' := fun _ => -1)
      (P'' := fun _ => 0) (C' := fun _ => c) (C'' := fun _ => 0)
      (fun Q => by simpa using (hasDerivAt_id' Q).const_sub 1)
      (fun Q => hasDerivAt_const Q (-1)) (fun y => hasDerivAt_const y c) q b
    beta_reduce at h
    rw [show (2 * (-1 : ℝ) + q * 0 - 0) = -2 by ring, show (-1 + q * 0 : ℝ) = -1 by ring] at h
    exact h
  have hRd : ∀ c' b : ℝ, HasDerivAt (fun b : ℝ => (1 - b - c') / 2) (-1 / 2) b := fun c' b =>
    ((((hasDerivAt_id' b).const_sub 1).sub_const c').div_const 2).congr_deriv (by ring)
  refine ⟨hR4, hD, ?_, by norm_num, by norm_num [abs_of_neg], ?_,
    fun q₁ q₂ q₁' q₂' e₁ e₂ e₁' e₂' => ?_⟩
  · exact claim_5_7_h (D₁₁ := fun _ _ => -2) (D₁₂ := fun _ _ => -1)
      (R := fun b => (1 - b - c) / 2) hR4 (hD _ 0) (hRd c 0) (by norm_num)
  · exact claim_5_7_j (D₁₁ := fun _ _ => -2) (D₁₂ := fun _ _ => -1)
      (R := fun b => (1 - b - c) / 2) hR4 (hD _ 0) (hRd c 0) (by norm_num) (by norm_num)
  · exact claim_5_7_k (R₁' := fun _ => -1 / 2) (R₂' := fun _ => -1 / 2) (hRd c) (hRd c₂)
      (fun _ => by norm_num [abs_of_neg]) (fun _ => by norm_num [abs_of_neg]) e₁ e₂ e₁' e₂'

/-! ### Footnote 24: `n` firms (p. 226) -/

/-- **Footnote 24** (Tirole, §5.7.1.2, p. 226), corrected form. `n` firms with marginal-profit
functions `Fᵢ(q) = Πⁱᵢ(q)` whose partial derivatives `Gᵢⱼ = Πⁱᵢⱼ` (directional derivatives along
lines) satisfy row diagonal dominance `Σ_{j≠i} |Πⁱᵢⱼ| < |Πⁱᵢᵢ|` everywhere: the system
`Πⁱᵢ(q) = 0` (all `i`) has at most one solution, so there is at most one interior equilibrium.
Proof: for two solutions, the mean value theorem along the segment in the row of the largest
`|qᵢ − qᵢ'|`. -/
theorem footnote_5_24 {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → (ι → ℝ) → ℝ}
    {G : ι → ι → (ι → ℝ) → ℝ}
    (hF : ∀ i x d t, HasDerivAt (fun s : ℝ => F i (x + s • d)) (∑ j, G i j (x + t • d) * d j) t)
    (hdom : ∀ i x, ∑ j ∈ Finset.univ.erase i, |G i j x| < |G i i x|)
    {q q' : ι → ℝ} (hq : ∀ i, F i q = 0) (hq' : ∀ i, F i q' = 0) : q = q' := by
  by_contra hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, q j ≠ q' j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  set d : ι → ℝ := q - q' with hd
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |d j|) ⟨j₀, Finset.mem_univ _⟩
  have hdj : 0 < |d j₀| := abs_pos.2 (by simp only [hd, Pi.sub_apply]; exact sub_ne_zero.2 hj₀)
  have hdi : 0 < |d i| := lt_of_lt_of_le hdj (hi j₀ (Finset.mem_univ _))
  have hg1 : F i (q' + (1 : ℝ) • d) = 0 := by
    rw [show q' + (1 : ℝ) • d = q by funext j; simp [hd]]
    exact hq i
  have hg0 : F i (q' + (0 : ℝ) • d) = 0 := by rw [zero_smul, add_zero]; exact hq' i
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => F i (q' + s • d))
    (fun t => ∑ j, G i j (q' + t • d) * d j) zero_lt_one
    (fun s _ => (hF i q' d s).continuousAt.continuousWithinAt) fun s _ => hF i q' d s
  rw [hg1, hg0, sub_zero, zero_div] at ht
  set ξ := q' + t • d
  have hsum : G i i ξ * d i + ∑ j ∈ Finset.univ.erase i, G i j ξ * d j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => G i j ξ * d j) (Finset.mem_univ i)]
    exact ht
  have h1 : |G i i ξ| * |d i| = |∑ j ∈ Finset.univ.erase i, G i j ξ * d j| := by
    rw [← abs_mul, show G i i ξ * d i = -∑ j ∈ Finset.univ.erase i, G i j ξ * d j by linarith,
      abs_neg]
  have h2 : |∑ j ∈ Finset.univ.erase i, G i j ξ * d j| ≤
      ∑ j ∈ Finset.univ.erase i, |G i j ξ| * |d j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
  have h3 : ∑ j ∈ Finset.univ.erase i, |G i j ξ| * |d j| ≤
      (∑ j ∈ Finset.univ.erase i, |G i j ξ|) * |d i| := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (abs_nonneg _)
  have h4 := mul_lt_mul_of_pos_right (hdom i ξ) hdi
  linarith

/-- **Footnote 24, perfect substitutes** (Tirole, p. 226): in the exact Cournot form every cross
partial `Πⁱᵢⱼ = P'(Q) + qᵢP''(Q)` (`eq_5_8`) is the same for all `j ≠ i`, so the printed
condition `|Σ_{j≠i} Πⁱᵢⱼ| < |Πⁱᵢᵢ|` and the row-dominance condition of `footnote_5_24` coincide:
`|Σ_{j ∈ s} a| = Σ_{j ∈ s} |a|`. -/
theorem footnote_5_24_cournot {ι : Type*} (s : Finset ι) (a : ℝ) :
    |∑ _j ∈ s, a| = ∑ _j ∈ s, |a| := by
  simp [Finset.sum_const]

/-- The cross-partial matrix `(Πⁱᵢⱼ)` of the three-good counterexample to the printed
footnote 24. -/
def ceG3 : Fin 3 → Fin 3 → ℝ := ![![-1, -1, 1], ![-1, -1, 1], ![0, 0, -1]]

/-- Marginal profit `Πⁱᵢ(x) = 1 + Σⱼ Gᵢⱼxⱼ` in the counterexample. -/
def ceF3 (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := 1 + ∑ j, ceG3 i j * x j

/-- Profit `xᵢpᵢ(x)` with zero costs and the linear inverse demands of differentiated goods
`pᵢ(x) = Πⁱᵢ(x) + xᵢ/2`: `p₀ = 1 − x₀/2 − x₁ + x₂`, `p₁ = 1 − x₀ − x₁/2 + x₂`, `p₂ = 1 − x₂/2`. -/
noncomputable def ceProf3 (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := x i * (ceF3 i x + x i / 2)

/-- A pure-strategy Nash equilibrium of the three-firm quantity game `ceProf3`. -/
def IsCeNE3 (x : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i y, 0 ≤ y → ceProf3 i (Function.update x i y) ≤ ceProf3 i x

/-- **Footnote 24, the printed condition is not sufficient** (Tirole, p. 226). Without perfect
substitutes `|Σ_{j≠i} Πⁱᵢⱼ| < |Πⁱᵢᵢ|` does not give uniqueness. Three differentiated goods,
zero costs, inverse demands `p₀ = 1 − x₀/2 − x₁ + x₂`, `p₁ = 1 − x₀ − x₁/2 + x₂`,
`p₂ = 1 − x₂/2`: firm `i`'s profit along its own output is `−y²/2 + (Πⁱᵢ(x) + xᵢ)y` (so
`Πⁱᵢᵢ = −1`), the marginal profits `Πⁱᵢ = ceF3 i` have partials `Πⁱᵢⱼ = ceG3 i j`, and
`|Σ_{j≠i} Πⁱᵢⱼ| = 0 < 1 = |Πⁱᵢᵢ|` everywhere. Yet `(1, 1, 1)` and `(3/2, 1/2, 1)` are both Nash
equilibria with prices `≥ 0 = Cᵢ'`. Row dominance (`footnote_5_24`) fails: `Σ_{j≠0} |Π⁰₀ⱼ| = 2`. -/
theorem footnote_5_24_printed_false :
    (∀ i, |∑ j ∈ Finset.univ.erase i, ceG3 i j| < |ceG3 i i|) ∧
    (∀ i x d t, HasDerivAt (fun s : ℝ => ceF3 i (x + s • d)) (∑ j, ceG3 i j * d j) t) ∧
    (∀ i x t, HasDerivAt (fun y => ceProf3 i (Function.update x i y)) (ceF3 i x + x i - t) t) ∧
    (∀ i, ceF3 i ![1, 1, 1] = 0) ∧ (∀ i, ceF3 i ![3 / 2, 1 / 2, 1] = 0) ∧
    IsCeNE3 ![1, 1, 1] ∧ IsCeNE3 ![3 / 2, 1 / 2, 1] ∧
    (∀ i, 0 ≤ ceF3 i ![1, 1, 1] + ![1, 1, 1] i / 2) ∧
    (∀ i, 0 ≤ ceF3 i ![3 / 2, 1 / 2, 1] + ![3 / 2, 1 / 2, 1] i / 2) ∧
    (![1, 1, 1] : Fin 3 → ℝ) ≠ ![3 / 2, 1 / 2, 1] ∧
    ¬ ∑ j ∈ Finset.univ.erase 0, |ceG3 0 j| < |ceG3 0 0| := by
  have hprof : ∀ i x, (fun y => ceProf3 i (Function.update x i y)) =
      fun y => -1 / 2 * y ^ 2 + (ceF3 i x + x i) * y := by
    intro i x
    funext y
    fin_cases i <;>
      simp [ceProf3, ceF3, ceG3, Fin.sum_univ_three, Function.update_apply] <;> ring
  refine ⟨fun i => ?_, fun i x d t => ?_, fun i x t => ?_, fun i => ?_, fun i => ?_, ?_, ?_,
    fun i => ?_, fun i => ?_, fun h => ?_, ?_⟩
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
    fin_cases i <;> norm_num [ceG3]
  · have e : (fun s : ℝ => ceF3 i (x + s • d)) =
        fun s => ceF3 i x + s * ∑ j, ceG3 i j * d j := by
      funext s
      have hm : ∀ j, ceG3 i j * (s * d j) = s * (ceG3 i j * d j) := fun j => by ring
      simp only [ceF3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, hm]
      ring
    rw [e]
    exact ((hasDerivAt_id' t).mul_const _).const_add _ |>.congr_deriv (by ring)
  · rw [hprof]
    have := ((hasDerivAt_pow 2 t).const_mul (-1 / 2)).add
      ((hasDerivAt_id' t).const_mul (ceF3 i x + x i))
    exact this.congr_deriv (by push_cast; ring)
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · refine ⟨fun i => by fin_cases i <;> norm_num, fun i y hy => ?_⟩
    have := congrFun (hprof i ![1, 1, 1]) y
    rw [this, show ceProf3 i ![1, 1, 1] =
      -1 / 2 * (![1, 1, 1] i) ^ 2 + (ceF3 i ![1, 1, 1] + ![1, 1, 1] i) * ![1, 1, 1] i by
        have := congrFun (hprof i ![1, 1, 1]) (![1, 1, 1] i)
        simp only [Function.update_eq_self] at this
        exact this]
    fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three] <;> nlinarith [sq_nonneg (y - 1)]
  · refine ⟨fun i => by fin_cases i <;> norm_num, fun i y hy => ?_⟩
    have := congrFun (hprof i ![3 / 2, 1 / 2, 1]) y
    rw [this, show ceProf3 i ![3 / 2, 1 / 2, 1] =
      -1 / 2 * (![3 / 2, 1 / 2, 1] i) ^ 2 +
        (ceF3 i ![3 / 2, 1 / 2, 1] + ![3 / 2, 1 / 2, 1] i) * ![3 / 2, 1 / 2, 1] i by
        have := congrFun (hprof i ![3 / 2, 1 / 2, 1]) (![3 / 2, 1 / 2, 1] i)
        simp only [Function.update_eq_self] at this
        exact this]
    fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three] <;>
      nlinarith [sq_nonneg (y - 3 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (y - 1)]
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [ceF3, ceG3, Fin.sum_univ_three]
  · have := congrFun h 0
    norm_num at this
  · rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), Fin.sum_univ_three]
    norm_num [ceG3]

/-- The matrix `(Πⁱᵢⱼ)` of the linear duopoly `P(Q) = 1 − Q` with zero costs, whose marginal
profits are `Πⁱᵢ = 1 − 2qᵢ − qⱼ`. -/
def ceG2 : Fin 2 → Fin 2 → ℝ := ![![-2, -1], ![-1, -2]]

/-- Marginal profit `1 + Σⱼ Gᵢⱼqⱼ` of the linear duopoly. -/
def ceF2 (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := 1 + ∑ j, ceG2 i j * x j

/-- **Footnote 24, instance** (Tirole, p. 226): the hypotheses of `footnote_5_24` hold for the
linear duopoly and its first-order conditions have exactly one solution `(1/3, 1/3)`. -/
theorem footnote_5_24_instance :
    (∀ i x d t, HasDerivAt (fun s : ℝ => ceF2 i (x + s • d)) (∑ j, ceG2 i j * d j) t) ∧
    (∀ i, ∑ j ∈ Finset.univ.erase i, |ceG2 i j| < |ceG2 i i|) ∧
    (∀ i, ceF2 i ![1 / 3, 1 / 3] = 0) ∧
    ∀ q : Fin 2 → ℝ, (∀ i, ceF2 i q = 0) → q = ![1 / 3, 1 / 3] := by
  have hF : ∀ i x d t, HasDerivAt (fun s : ℝ => ceF2 i (x + s • d)) (∑ j, ceG2 i j * d j) t := by
    intro i x d t
    have e : (fun s : ℝ => ceF2 i (x + s • d)) =
        fun s => ceF2 i x + s * ∑ j, ceG2 i j * d j := by
      funext s
      have hm : ∀ j, ceG2 i j * (s * d j) = s * (ceG2 i j * d j) := fun j => by ring
      simp only [ceF2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, hm]
      ring
    rw [e]
    exact ((hasDerivAt_id' t).mul_const _).const_add _ |>.congr_deriv (by ring)
  have hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |ceG2 i j| < |ceG2 i i| := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
    fin_cases i <;> norm_num [ceG2]
  have hsol : ∀ i, ceF2 i ![1 / 3, 1 / 3] = 0 := by
    intro i
    fin_cases i <;> norm_num [ceF2, ceG2, Fin.sum_univ_two]
  exact ⟨hF, hdom, hsol, fun q hq =>
    footnote_5_24 (G := fun i j _ => ceG2 i j) hF (fun i _ => hdom i) hq hsol⟩

/-- **Footnote 20, instance**: `g(y) = y(1 − y)` (the linear Cournot profit with `qⱼ = c = 0`),
`g' = 1 − 2y`, `g'' = −2 < 0`; `g` is strictly concave on `[0, ∞)`. -/
theorem footnote_5_20_instance :
    (∀ y : ℝ, HasDerivAt (fun y => y * (1 - y)) (1 - 2 * y) y) ∧
    (∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) y) ∧
    StrictConcaveOn ℝ (Set.Ici 0) (fun y : ℝ => y * (1 - y)) := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun y => y * (1 - y)) (1 - 2 * y) y := fun y =>
    ((hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_sub 1)).congr_deriv (by ring)
  have h2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) y := fun y =>
    (((hasDerivAt_id' y).const_mul 2).const_sub 1).congr_deriv (by ring)
  exact ⟨h1, h2, (footnote_5_20 (g'' := fun _ => -2) h1 h2 fun _ _ => by norm_num).1⟩

/-- **Claim 5.7.b, instance**: `P(Q) = 1 − Q`, `C(q) = cq` with `c < 1`: the monopoly output
`max{0, (1 − c)/2}` is positive. -/
theorem claim_5_7_b_instance {c : ℝ} (hc : c < 1) : 0 < max 0 ((1 - 0 - c) / 2) :=
  claim_5_7_b (P' := fun _ => -1) (C' := fun _ => c)
    (fun Q => by simpa using (hasDerivAt_id' Q).const_sub 1)
    (fun y => by simpa using (hasDerivAt_id' y).const_mul c) (show c < 1 - 0 by linarith)
    (claim_5_4_i c le_rfl).1

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cournot equilibrium: convergence to the competitive equilibrium

Tirole, *The Theory of Industrial Organization*, §5.7.1.3, pp. 226-228.

**Novshek–Sonnenschein (1978).** Each firm has a U-shaped average cost `C(q)/q` with minimum
`c` at the minimum efficient scale `1`, and `C(0) = 0`; the family `C_α(q) = αC(q/α)`
(`clScaledCost`) has minimum efficient scale `α` (`claim_5_7_m`) and the same minimum average
cost `c` (`footnote_5_27`). With free entry from infinitely many potential firms
(`IsFreeEntryCournot`), the total output of any Cournot equilibrium lies in `[Q* − α, Q*]`,
`P(Q*) = c` (`claim_5_7_n`, with an equilibrium instance `claim_5_7_n_instance`), so it
converges to the competitive output as `α → 0` (`claim_5_7_o`).

**Hart's island example.** A monopolist with ten units (marginal cost `0` up to capacity `10`)
facing `K` islands, each with ten unit-demand consumers of valuations `1, …, 10` (`hartSales`,
`hartRevenue`, uniform price `p`): with one island the maximal revenue is `30`, attained by
selling five units (price `6`) or six units (price `5`) (`claim_5_7_p`); the printed claim that
it sells "only the monopoly quantity 5" is imprecise (`claim_5_7_p_printed`). With at least ten
islands it sells all ten units at price `10` (`claim_5_7_q`). The continuous version:
per-island price and cost `C̃_K(q̃) = C(Kq̃)/K` with marginal cost `C'(Kq̃)` (`claim_5_7_r`).

Cited and not formalised: the existence results of Novshek–Sonnenschein; Allen–Hellwig (1986)
and Vives (1986) (footnote 28).
-/

namespace TIO.ShortRunPriceCompetition

open Filter Topology

/-! ### The Novshek–Sonnenschein example (pp. 226-227) -/

/-- The scaled cost `C_α(q) = αC(q/α)` (Tirole, p. 227). -/
noncomputable def clScaledCost (C : ℝ → ℝ) (α q : ℝ) : ℝ := α * C (q / α)

/-- Average cost of `C_α` at `q` is the average cost of `C` at `q/α`. -/
theorem cl_avg {C : ℝ → ℝ} {α q : ℝ} (hα : α ≠ 0) (hq : q ≠ 0) :
    clScaledCost C α q / q = C (q / α) / (q / α) := by
  unfold clScaledCost
  field_simp

/-- **Footnote 27** (Tirole, §5.7.1.3, p. 227): `min_q C_α(q)/q = min_q C(q/α)/(q/α)`, reached
for `q/α = 1` and equal to `c`. If `C(x)/x ≥ c` for `x > 0` and `C(1) = c`, then for `α > 0`:
`C_α(q)/q = C(q/α)/(q/α)`, `C_α(q)/q ≥ c` for `q > 0`, and `C_α(α)/α = c`. -/
theorem footnote_5_27 {C : ℝ → ℝ} {c α : ℝ} (hα : 0 < α) (hmin : ∀ x, 0 < x → c ≤ C x / x)
    (hC1 : C 1 = c) :
    (∀ q, 0 < q → clScaledCost C α q / q = C (q / α) / (q / α)) ∧
    (∀ q, 0 < q → c ≤ clScaledCost C α q / q) ∧ clScaledCost C α α / α = c := by
  refine ⟨fun q hq => cl_avg hα.ne' hq.ne', fun q hq => ?_, ?_⟩
  · rw [cl_avg hα.ne' hq.ne']
    exact hmin _ (div_pos hq hα)
  · rw [cl_avg hα.ne' hα.ne', div_self hα.ne', hC1, div_one]

/-- **Claim** (Tirole, §5.7.1.3, p. 227): "the MES of `C_α` is `α`". If `1` is the unique
minimum efficient scale of `C` (`C(x)/x > c` for `x > 0`, `x ≠ 1`, and `C(1) = c`), then `α` is
the unique minimum efficient scale of `C_α`. -/
theorem claim_5_7_m {C : ℝ → ℝ} {c α : ℝ} (hα : 0 < α)
    (hstrict : ∀ x, 0 < x → x ≠ 1 → c < C x / x) (hC1 : C 1 = c) :
    clScaledCost C α α / α = c ∧ ∀ q, 0 < q → q ≠ α → c < clScaledCost C α q / q := by
  refine ⟨?_, fun q hq hqα => ?_⟩
  · rw [cl_avg hα.ne' hα.ne', div_self hα.ne', hC1, div_one]
  · rw [cl_avg hα.ne' hq.ne']
    refine hstrict _ (div_pos hq hα) fun h => hqα ?_
    rwa [div_eq_one_iff_eq hα.ne'] at h

/-- A **free-entry Cournot equilibrium** (Tirole, p. 227) with infinitely many potential firms
`i ∈ ℕ`, a common cost `Cf`, and the finite set `E` of firms that may produce (outputs `q i`,
all others produce `0`): no firm in `E` gains by changing its output, and no firm outside `E`
gains by entering with any output (its current profit is `−Cf 0`). -/
def IsFreeEntryCournot (P Cf : ℝ → ℝ) (E : Finset ℕ) (q : ℕ → ℝ) : Prop :=
  (∀ i ∈ E, 0 ≤ q i ∧ ∀ y, 0 ≤ y →
      y * P (∑ k ∈ E, q k - q i + y) - Cf y ≤ q i * P (∑ k ∈ E, q k) - Cf (q i)) ∧
    ∀ j ∉ E, ∀ y, 0 ≤ y → y * P (∑ k ∈ E, q k + y) - Cf y ≤ -Cf 0

/-- **Claim** (Tirole, §5.7.1.3, p. 227): in any free-entry Cournot equilibrium of the economy
with costs `C_α`, total output `Q` lies in `[Q* − α, Q*]`, where `Q* = D(c)` (`P(Q*) = c`) is the
Walrasian output of the limit economy. (Operating firms would lose money if `Q > Q*`; a
nonoperating firm entering at scale `α` would earn `αP(Q + α) − C_α(α) > αc − C_α(α) = 0` if
`Q < Q* − α`.) -/
theorem claim_5_7_n {P C : ℝ → ℝ} {c α Qs : ℝ} (hα : 0 < α) (hP : StrictAntiOn P (Set.Ici 0))
    (hC0 : C 0 = 0) (hmin : ∀ x, 0 < x → c ≤ C x / x) (hC1 : C 1 = c) (hQs : 0 ≤ Qs)
    (hPQs : P Qs = c) {E : Finset ℕ} {q : ℕ → ℝ}
    (heq : IsFreeEntryCournot P (clScaledCost C α) E q) :
    Qs - α ≤ ∑ k ∈ E, q k ∧ ∑ k ∈ E, q k ≤ Qs := by
  have hCf0 : clScaledCost C α 0 = 0 := by simp [clScaledCost, hC0]
  have hQ0 : 0 ≤ ∑ k ∈ E, q k := Finset.sum_nonneg fun i hi => (heq.1 i hi).1
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset E
    have hent := heq.2 j hj α hα.le
    have hCα : clScaledCost C α α = α * c := by
      simp only [clScaledCost, div_self hα.ne', hC1]
    have hPlt : P Qs < P (∑ k ∈ E, q k + α) :=
      hP (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hQs) (by linarith)
    rw [hCα, hCf0] at hent
    rw [hPQs] at hPlt
    nlinarith [mul_lt_mul_of_pos_left hPlt hα]
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, hi, hqi⟩ : ∃ i ∈ E, 0 < q i := by
      by_contra hall
      push Not at hall
      have : ∑ k ∈ E, q k ≤ 0 := Finset.sum_nonpos hall
      linarith
    have hdev := (heq.1 i hi).2 0 le_rfl
    rw [zero_mul, hCf0, sub_zero] at hdev
    have hcost : c * q i ≤ clScaledCost C α (q i) := by
      have h := hmin (q i / α) (div_pos hqi hα)
      rw [le_div_iff₀ (div_pos hqi hα)] at h
      unfold clScaledCost
      have : c * q i = α * (c * (q i / α)) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h hα.le
    have hPlt : P (∑ k ∈ E, q k) < P Qs :=
      hP (Set.mem_Ici.2 hQs) (Set.mem_Ici.2 hQ0) hlt
    rw [hPQs] at hPlt
    nlinarith [mul_lt_mul_of_pos_left hPlt hqi]

/-- A U-shaped average cost: `C(0) = 0` and `C(q) = (q² + 1)/2` for `q ≠ 0` (average cost
`(q + 1/q)/2`, minimum `1` at `q = 1`). -/
noncomputable def clCostU (q : ℝ) : ℝ := if q = 0 then 0 else (q ^ 2 + 1) / 2

/-- **Claim 5.7.n, instance**: `P(Q) = 2 − Q`, `C = clCostU` (so `c = 1`, `Q* = 1`), `α = 1`:
a single firm producing `2/3` is a free-entry Cournot equilibrium, and `2/3 ∈ [0, 1]`. -/
theorem claim_5_7_n_instance :
    StrictAntiOn (fun Q : ℝ => 2 - Q) (Set.Ici 0) ∧ clCostU 0 = 0 ∧
    (∀ x, 0 < x → 1 ≤ clCostU x / x) ∧ (∀ x, 0 < x → x ≠ 1 → 1 < clCostU x / x) ∧
    clCostU 1 = 1 ∧ (fun Q : ℝ => 2 - Q) 1 = 1 ∧
    IsFreeEntryCournot (fun Q => 2 - Q) (clScaledCost clCostU 1) {0} (fun _ => 2 / 3) ∧
    (1 : ℝ) - 1 ≤ ∑ k ∈ ({0} : Finset ℕ), (fun _ => (2 / 3 : ℝ)) k ∧
    ∑ k ∈ ({0} : Finset ℕ), (fun _ => (2 / 3 : ℝ)) k ≤ 1 := by
  have hCf : ∀ y, clScaledCost clCostU 1 y = clCostU y := fun y => by simp [clScaledCost]
  refine ⟨fun x _ y _ h => show 2 - y < 2 - x by linarith, by simp [clCostU], fun x hx => ?_,
    fun x hx hx1 => ?_, by norm_num [clCostU], by norm_num,
    ⟨fun i hi => ⟨by norm_num, fun y hy => ?_⟩,
      fun j _ y hy => ?_⟩, by norm_num, by norm_num⟩
  · rw [le_div_iff₀ hx]
    simp only [clCostU, hx.ne', ↓reduceIte]
    nlinarith [sq_nonneg (x - 1)]
  · rw [lt_div_iff₀ hx]
    simp only [clCostU, hx.ne', ↓reduceIte]
    have := lt_of_le_of_ne (sq_nonneg (x - 1)) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hx1)))
    nlinarith
  · rw [hCf, hCf]
    simp only [Finset.sum_singleton]
    by_cases h0 : y = 0
    · subst h0; norm_num [clCostU]
    · norm_num [clCostU, h0]
      nlinarith [sq_nonneg (y - 2 / 3)]
  · rw [hCf, hCf]
    simp only [Finset.sum_singleton]
    by_cases h0 : y = 0
    · subst h0; norm_num [clCostU]
    · norm_num [clCostU, h0]
      nlinarith [sq_nonneg (y - 4 / 9)]

/-- **Claim** (Tirole, §5.7.1.3, p. 227): "one indeed gets a competitive equilibrium in the
limit when `α` converges to zero". If, for every `α > 0`, total output `Q(α)` lies in
`[Q* − α, Q*]` (as `claim_5_7_n` shows for every free-entry equilibrium), then `Q(α) → Q*` and,
for `P` continuous at `Q*`, the price tends to `P(Q*) = c`. -/
theorem claim_5_7_o {P Q : ℝ → ℝ} {Qs : ℝ} (hQ : ∀ α, 0 < α → Qs - α ≤ Q α ∧ Q α ≤ Qs)
    (hPc : ContinuousAt P Qs) :
    Tendsto Q (𝓝[>] 0) (𝓝 Qs) ∧ Tendsto (fun α => P (Q α)) (𝓝[>] 0) (𝓝 (P Qs)) := by
  have hlow : Tendsto (fun α : ℝ => Qs - α) (𝓝[>] 0) (𝓝 Qs) := by
    have : Tendsto (fun α : ℝ => Qs - α) (𝓝 0) (𝓝 (Qs - 0)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto Q (𝓝[>] 0) (𝓝 Qs) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact (hQ α hα).1
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact (hQ α hα).2
  exact ⟨h1, hPc.tendsto.comp h1⟩

/-- **Claim 5.7.o, instance**: `Q(α) = Q* − α/2`, `P(Q) = 2 − Q`. -/
theorem claim_5_7_o_instance :
    Tendsto (fun α : ℝ => 1 - α / 2) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α : ℝ => 2 - (1 - α / 2)) (𝓝[>] 0) (𝓝 (2 - 1)) :=
  claim_5_7_o (P := fun Q => 2 - Q) (Q := fun α => 1 - α / 2) (Qs := 1)
    (fun α hα => ⟨by linarith, by linarith⟩) (by fun_prop)

/-! ### Hart's island example (pp. 227-228) -/

/-- Number of consumers, over `K` islands each with ten unit-demand consumers of valuations
`1, …, 10`, willing to buy at price `p`. -/
noncomputable def hartDemand (K : ℕ) (p : ℝ) : ℕ :=
  K * ((Finset.Icc 1 10).filter fun v : ℕ => p ≤ (v : ℝ)).card

/-- Units sold at the uniform price `p` by the monopolist with ten units (capacity `10`). -/
noncomputable def hartSales (K : ℕ) (p : ℝ) : ℕ := min 10 (hartDemand K p)

/-- Revenue (= profit, marginal cost `0` up to capacity) at the uniform price `p`. -/
noncomputable def hartRevenue (K : ℕ) (p : ℝ) : ℝ := p * hartSales K p

/-- For `k − 1 < p ≤ k` (`k ≥ 1`) the consumers buying are those with valuation `≥ k`. -/
theorem hart_sales_of (K k : ℕ) {p : ℝ} (hk : 1 ≤ k) (h1 : (k : ℝ) - 1 < p) (h2 : p ≤ k) :
    hartSales K p = min 10 (K * (10 + 1 - k)) := by
  have hf : ((Finset.Icc 1 10).filter fun v : ℕ => p ≤ (v : ℝ)) = Finset.Icc k 10 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨-, hv10⟩, hpv⟩
      refine ⟨?_, hv10⟩
      by_contra hlt
      push Not at hlt
      have : (v : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · rintro ⟨hkv, hv10⟩
      exact ⟨⟨le_trans hk hkv, hv10⟩, h2.trans (by exact_mod_cast hkv)⟩
  rw [hartSales, hartDemand, hf, Nat.card_Icc]

/-- Above the highest valuation nothing is sold. -/
theorem hart_sales_gt (K : ℕ) {p : ℝ} (hp : 10 < p) : hartSales K p = 0 := by
  have hf : ((Finset.Icc 1 10).filter fun v : ℕ => p ≤ (v : ℝ)) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun v hv => ?_
    have : (v : ℝ) ≤ 10 := by exact_mod_cast (Finset.mem_Icc.1 hv).2
    linarith
  rw [hartSales, hartDemand, hf, Finset.card_empty, mul_zero, min_eq_right (Nat.zero_le _)]

/-- Ceiling bookkeeping for a price in `(0, 10]`. -/
theorem hart_ceil {p : ℝ} (hp : 0 < p) (hp10 : p ≤ 10) :
    1 ≤ ⌈p⌉₊ ∧ ⌈p⌉₊ ≤ 10 ∧ (⌈p⌉₊ : ℝ) - 1 < p ∧ p ≤ ⌈p⌉₊ := by
  refine ⟨Nat.ceil_pos.2 hp, Nat.ceil_le.2 (by exact_mod_cast hp10), ?_, Nat.le_ceil p⟩
  have := Nat.ceil_lt_add_one hp.le
  linarith

/-- **Claim** (Tirole, §5.7.1.3, p. 227), corrected: Hart's monopolist with ten units facing ten
unit-demand consumers with valuations `10, 9, …, 1` earns at most `30`, and earns `30` exactly by
selling five units (price `6`) or six units (price `5`): the monopoly quantity is `5` or `6`. -/
theorem claim_5_7_p :
    (∀ p : ℝ, hartRevenue 1 p ≤ 30) ∧ hartSales 1 6 = 5 ∧ hartRevenue 1 6 = 30 ∧
    hartSales 1 5 = 6 ∧ hartRevenue 1 5 = 30 ∧
    ∀ p : ℝ, hartRevenue 1 p = 30 → hartSales 1 p = 5 ∨ hartSales 1 p = 6 := by
  have h6 : hartSales 1 6 = 5 := by
    rw [hart_sales_of 1 6 (by norm_num) (by norm_num) (by norm_num)]; decide
  have h5 : hartSales 1 5 = 6 := by
    rw [hart_sales_of 1 5 (by norm_num) (by norm_num) (by norm_num)]; decide
  -- revenue in the three price ranges
  have key : ∀ p : ℝ, 0 < p → p ≤ 10 →
      hartRevenue 1 p ≤ 30 ∧ (hartRevenue 1 p = 30 → hartSales 1 p = 5 ∨ hartSales 1 p = 6) := by
    intro p hp hp10
    obtain ⟨hk1, hk10, hkl, hku⟩ := hart_ceil hp hp10
    have hs := hart_sales_of 1 ⌈p⌉₊ hk1 hkl hku
    unfold hartRevenue
    generalize ⌈p⌉₊ = k at *
    constructor
    · interval_cases k <;> norm_num [hs] at hkl hku ⊢ <;> linarith
    · intro h
      rw [hs] at h ⊢
      interval_cases k <;> norm_num at hkl hku h ⊢ <;> linarith
  refine ⟨fun p => ?_, h6, ?_, h5, ?_, fun p hp => ?_⟩
  · rcases le_or_gt p 0 with h0 | h0
    · unfold hartRevenue
      nlinarith [(Nat.cast_nonneg (hartSales 1 p) : (0 : ℝ) ≤ hartSales 1 p)]
    · rcases le_or_gt p 10 with h10 | h10
      · exact (key p h0 h10).1
      · rw [hartRevenue, hart_sales_gt 1 h10]; norm_num
  · rw [hartRevenue, h6]; norm_num
  · rw [hartRevenue, h5]; norm_num
  · rcases le_or_gt p 0 with h0 | h0
    · unfold hartRevenue at hp
      nlinarith [(Nat.cast_nonneg (hartSales 1 p) : (0 : ℝ) ≤ hartSales 1 p)]
    · rcases le_or_gt p 10 with h10 | h10
      · exact (key p h0 h10).2 hp
      · rw [hartRevenue, hart_sales_gt 1 h10] at hp; norm_num at hp

/-- **Claim** (Tirole, §5.7.1.3, p. 227), as printed: "the monopolist will sell only the monopoly
quantity 5". This is imprecise: selling six units (at price `5`) is equally profitable, so `5` is
not the unique profit-maximizing quantity. -/
theorem claim_5_7_p_printed :
    ¬ ∀ p : ℝ, hartRevenue 1 p = 30 → hartSales 1 p = 5 := by
  intro h
  have := h 5 claim_5_7_p.2.2.2.2.1
  rw [claim_5_7_p.2.2.2.1] at this
  norm_num at this

/-- **Claim** (Tirole, §5.7.1.3, p. 227): "if the consumption side is replicated at least ten
times ..., the monopolist can sell his ten units at price `10`". With `K ≥ 10` islands, price
`10` sells all ten units (to consumers of valuation `10`), for revenue `100`, the maximum
possible: no distortion. -/
theorem claim_5_7_q (K : ℕ) (hK : 10 ≤ K) :
    hartSales K 10 = 10 ∧ hartRevenue K 10 = 100 ∧ ∀ p : ℝ, hartRevenue K p ≤ 100 := by
  have h10 : hartSales K 10 = 10 := by
    rw [hart_sales_of K 10 (by norm_num) (by norm_num) (by norm_num)]
    exact min_eq_left (by omega)
  refine ⟨h10, by rw [hartRevenue, h10]; norm_num, fun p => ?_⟩
  have hs : (hartSales K p : ℝ) ≤ 10 := by exact_mod_cast min_le_left _ _
  have hs0 : (0 : ℝ) ≤ hartSales K p := Nat.cast_nonneg _
  unfold hartRevenue
  rcases le_or_gt p 10 with hp | hp
  · rcases le_or_gt p 0 with h0 | h0
    · nlinarith
    · nlinarith
  · rw [hart_sales_gt K hp]; norm_num

/-- **Claim** (Tirole, §5.7.1.3, pp. 227-228): the continuous island version. With `K > 0`
islands, demand `q = KD(p)` and `P` inverse to `D`, the market price for output `q` is
`P(q/K) = P(q̃)`, `q̃ = q/K`; the per-island cost is `C̃_K(q̃) = C(Kq̃)/K` with marginal cost
`C̃_K'(q̃) = C'(Kq̃)`, which for `K ≥ 1` and nondecreasing `C'` lies above `C'` ("shifts to the
northwest"); `C̃₁ = C`. -/
theorem claim_5_7_r {P D C C' : ℝ → ℝ} {K : ℝ} (hK : 0 < K) (hPD : ∀ p, P (D p) = p)
    (hC : ∀ q, HasDerivAt C (C' q) q) :
    (∀ p, P (K * D p / K) = p) ∧
    (∀ x, HasDerivAt (fun x => C (K * x) / K) (C' (K * x)) x) ∧
    (1 ≤ K → MonotoneOn C' (Set.Ici 0) → ∀ x, 0 ≤ x → C' x ≤ C' (K * x)) ∧
    (fun x => C (1 * x) / 1) = C := by
  refine ⟨fun p => by rw [mul_div_cancel_left₀ _ hK.ne', hPD], fun x => ?_,
    fun hK1 hm x hx => hm (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (by positivity))
      (le_mul_of_one_le_left hx hK1), by funext x; simp⟩
  have := ((hC (K * x)).comp x ((hasDerivAt_id' x).const_mul K)).div_const K
  exact this.congr_deriv (by field_simp)

/-- **Claim 5.7.r, instance**: `D(p) = 1 − p`, `P(Q) = 1 − Q`, `C(q) = q²/2` (`C' = q`), `K = 2`. -/
theorem claim_5_7_r_instance :
    (∀ p : ℝ, 1 - 2 * (1 - p) / 2 = p) ∧
      ∀ x : ℝ, HasDerivAt (fun x => (2 * x) ^ 2 / 2 / 2) (2 * x) x := by
  have h := claim_5_7_r (P := fun Q => 1 - Q) (D := fun p => 1 - p) (C := fun q => q ^ 2 / 2)
    (C' := fun q => q) (K := 2) (by norm_num) (fun p => by ring)
    (fun q => ((hasDerivAt_pow 2 q).div_const 2).congr_deriv (by push_cast; ring))
  exact ⟨h.1, h.2.1⟩

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The capacity-constrained price game (Kreps–Scheinkman), pure strategies

Tirole, *The Theory of Industrial Organization*, §5.7.2.1, pp. 228-230 (pure strategies and
footnote 30).

Two firms with rigid capacities `q̄₁, q̄₂`, production cost `c = 0`, efficient rationing and
simultaneous prices. The price game is MWG's capacity game (`capSales`, `capProfit`, `IsCapNE`,
MWG Ch 12, with `c = 0`), whose high-price firm faces the efficient residual demand
`max{D(p) − q̄ⱼ, 0}`. Demand (`KSDemand`): `D` continuous, nonnegative, strictly decreasing where
positive, with inverse `P` (`D(P(Q)) = Q` for `Q > 0`, `D = 0` above the choke price `P(0)`),
and `P` concave on `[0, ∞)` (Tirole's `P'' ≤ 0`). `R(q̄ⱼ)` is the Cournot best response without
capacity cost (MWG's `IsCournotBRc P 0`).

* `ks_demand_concave`: `P` concave implies `D` concave where positive (MWG's hypothesis).
* `claim_5_7_s` (Lemma 1): in a pure equilibrium, `p₁ = p₂ = P(q̄₁ + q̄₂)` and both firms sell
  their capacities; `claim_5_7_s_needs_positive_price`: this needs `P(q̄₁ + q̄₂) > 0`.
* `claim_5_7_t`, `claim_5_7_t_anti`: `R` is single-valued and nonincreasing.
* `claim_5_7_u` (Lemma 2): in a pure equilibrium `pᵢ ≥ P(q̄ⱼ + R(q̄ⱼ))`.
* `claim_5_7_v`: a pure equilibrium exists only if `q̄ᵢ ≤ R(q̄ⱼ)` for both `i`;
  `claim_5_7_v_printed_false`: false as printed for very large capacities.
* `claim_5_7_w`: conversely, below both reaction curves `(P(q̄₁ + q̄₂), P(q̄₁ + q̄₂))` is an
  equilibrium (weak inequalities); `figure_5_12`: the pure-strategy region.
* `claim_5_7_x`, `claim_5_7_x_general`: at the Cournot capacities the equilibrium price is
  `P(q₁* + q₂*)`; in the pure region the reduced-form profits are exactly Cournot.
* `claim_5_7_y`, `claim_5_7_y_not_eqm`, `claim_5_7_y_instance`: under proportional rationing
  firm 1's profit above `p*` is `[pD(p)]q₁*/(q₁* + q₂*)`, so it deviates to the monopoly price.
* `footnote_5_30`: the cdf of a mixed strategy is nondecreasing and right-continuous, with an
  atom at `p` iff it jumps at `p`.

Departures: Lemma 1, Lemma 2 and the "only if" need positive capacities and
`P(q̄₁ + q̄₂) > 0` (with capacities each covering demand at price `0`, `(0, 0)` is an
equilibrium); the tie rule is MWG's `min{q̄ᵢ, max{D/2, D − q̄ⱼ}}` (Tirole leaves it open).
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower

/-! ### The model (p. 228) -/

/-- Tirole's demand assumptions for the capacity-constrained price game (§5.7.2.1, p. 228):
demand `D` is continuous, nonnegative and strictly decreasing where positive; `P` is its inverse
on positive quantities, `D` vanishes above the choke price `P(0)`, and `P` is concave
(`P'' ≤ 0`). -/
structure KSDemand (D P : ℝ → ℝ) : Prop where
  cont : Continuous D
  nonneg : ∀ p, 0 ≤ D p
  anti : ∀ p p', p < p' → 0 < D p' → D p' < D p
  inv : ∀ Q, 0 < Q → D (P Q) = Q
  choke : ∀ p, P 0 ≤ p → D p = 0
  concP : ConcaveOn ℝ (Set.Ici 0) P

/-- The linear demand `D(p) = max{0, 1 − p}`, `P(Q) = 1 − Q` satisfies `KSDemand`. -/
theorem ks_linear : KSDemand capDemandEx (fun Q => 1 - Q) where
  cont := capDemandEx_cont
  nonneg := capDemandEx_nonneg
  anti := capDemandEx_anti
  inv := capDemandEx_inv
  choke := fun p hp => ce_D_of_ge (by change 1 - 0 ≤ p at hp; linarith)
  concP := ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination hab)⟩

variable {D P : ℝ → ℝ}

theorem ks_D_antitone (H : KSDemand D P) : Antitone D := by
  intro p p' h
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · rcases eq_or_lt_of_le (H.nonneg p') with h0 | h0
    · rw [← h0]; exact H.nonneg p
    · exact (H.anti _ _ h h0).le

theorem ks_P_x (H : KSDemand D P) {p : ℝ} (hp : 0 < D p) : P (D p) = p :=
  cap_P_x H.anti H.inv hp

/-- `P` is strictly decreasing on `[0, ∞)`. -/
theorem ks_P_anti (H : KSDemand D P) {Q1 Q2 : ℝ} (h1 : 0 ≤ Q1) (h12 : Q1 < Q2) :
    P Q2 < P Q1 := by
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    by_contra hc
    push Not at hc
    have := H.choke _ hc
    rw [H.inv Q2 h12] at this
    linarith
  · exact cap_P_anti H.anti H.inv h h12

theorem ks_P_le (H : KSDemand D P) {Q1 Q2 : ℝ} (h1 : 0 ≤ Q1) (h12 : Q1 ≤ Q2) :
    P Q2 ≤ P Q1 := by
  rcases eq_or_lt_of_le h12 with h | h
  · rw [h]
  · exact (ks_P_anti H h1 h).le

/-- Bridge: concavity of the inverse demand `P` (Tirole) implies concavity of `D` where it is
positive (MWG's hypothesis in Exercise 12.C.11). -/
theorem ks_demand_concave (H : KSDemand D P) : ConcaveOn ℝ {p | 0 < D p} D := by
  have hconv : Convex ℝ {p | 0 < D p} := by
    intro p1 h1 p2 h2 a b ha hb hab
    change 0 < D p1 at h1
    change 0 < D p2 at h2
    change 0 < D (a • p1 + b • p2)
    simp only [smul_eq_mul]
    rcases le_total p1 p2 with h | h
    · exact lt_of_lt_of_le h2 (ks_D_antitone H (by
        rw [show a = 1 - b by linarith]; nlinarith [mul_nonneg hb (sub_nonneg.2 h)]))
    · exact lt_of_lt_of_le h1 (ks_D_antitone H (by
        rw [show b = 1 - a by linarith]; nlinarith [mul_nonneg ha (sub_nonneg.2 h)]))
  refine ⟨hconv, fun p1 h1 p2 h2 a b ha hb hab => ?_⟩
  have hpD : 0 < D (a • p1 + b • p2) := hconv h1 h2 ha hb hab
  change 0 < D p1 at h1
  change 0 < D p2 at h2
  have hc := H.concP.2 (Set.mem_Ici.2 (H.nonneg p1)) (Set.mem_Ici.2 (H.nonneg p2)) ha hb hab
  rw [smul_eq_mul, smul_eq_mul, ks_P_x H h1, ks_P_x H h2] at hc
  by_contra hlt
  push Not at hlt
  have := ks_P_anti H (H.nonneg _) hlt
  rw [ks_P_x H hpD] at this
  simp only [smul_eq_mul] at this hc
  linarith

/-- Concavity of `P` in increments: for `0 ≤ a ≤ a'` and `h ≥ 0`,
`P(a' + h) − P(a') ≤ P(a + h) − P(a)`. -/
theorem ks_P_incr (H : KSDemand D P) {a a' h : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hh : 0 ≤ h) :
    P (a' + h) + P a ≤ P (a + h) + P a' := by
  rcases eq_or_lt_of_le (show 0 ≤ a' - a + h by linarith) with e | e
  · obtain rfl : a' = a := by linarith
    obtain rfl : h = 0 := by linarith
    exact le_rfl
  · have hd : a' - a + h ≠ 0 := e.ne'
    have hl0 : 0 ≤ h / (a' - a + h) := div_nonneg hh e.le
    have hl1 : 0 ≤ (a' - a) / (a' - a + h) := div_nonneg (by linarith) e.le
    have hsum : h / (a' - a + h) + (a' - a) / (a' - a + h) = 1 := by field_simp; ring
    have hsum' : (a' - a) / (a' - a + h) + h / (a' - a + h) = 1 := by linarith
    have m1 : a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 ha
    have m2 : a' + h ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
    have c1 := H.concP.2 m1 m2 hl0 hl1 hsum
    have c2 := H.concP.2 m1 m2 hl1 hl0 hsum'
    simp only [smul_eq_mul] at c1 c2
    have e1 : h / (a' - a + h) * a + (a' - a) / (a' - a + h) * (a' + h) = a' := by
      field_simp; ring
    have e2 : (a' - a) / (a' - a + h) * a + h / (a' - a + h) * (a' + h) = a + h := by
      field_simp; ring
    rw [e1] at c1
    rw [e2] at c2
    have e3 : h / (a' - a + h) * P a + (a' - a) / (a' - a + h) * P (a' + h) +
        ((a' - a) / (a' - a + h) * P a + h / (a' - a + h) * P (a' + h)) = P a + P (a' + h) := by
      field_simp; ring
    linarith

/-! ### The reaction function `R` (p. 229) -/

theorem ks_br {r b : ℝ} (hb : IsCournotBRc P 0 r b) {y : ℝ} (hy : 0 ≤ y) :
    y * P (y + r) ≤ b * P (b + r) := by
  have := hb.2 y hy
  rw [sub_zero, sub_zero] at this
  linarith [mul_comm (P (y + r)) y, mul_comm (P (b + r)) b]

theorem ks_br_nonneg {r b : ℝ} (hb : IsCournotBRc P 0 r b) : 0 ≤ b * P (b + r) := by
  have := ks_br hb le_rfl
  rw [zero_mul] at this
  exact this

/-- A positive best response is made at a strictly positive price. -/
theorem ks_br_pos_price (H : KSDemand D P) {r b : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hb0 : 0 < b) : 0 < P (b + r) := by
  have h0 := ks_br_nonneg hb
  have hP : 0 ≤ P (b + r) := by
    by_contra h
    push Not at h
    nlinarith
  rcases eq_or_lt_of_le hP with e | e
  · have hm : P (b + r) < P (b / 2 + r) := ks_P_anti H (by positivity) (by linarith)
    have := ks_br hb (show 0 ≤ b / 2 by positivity)
    rw [← e, mul_zero] at this
    have : 0 < b / 2 * P (b / 2 + r) := mul_pos (by positivity) (by linarith)
    linarith
  · exact e

/-- The Cournot profit `y ↦ yP(y + r)` is nondecreasing up to a best response `b`. -/
theorem ks_below_peak (H : KSDemand D P) {r b : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    {y w : ℝ} (hy : 0 ≤ y) (hyw : y ≤ w) (hwb : w ≤ b) : y * P (y + r) ≤ w * P (w + r) := by
  rcases eq_or_lt_of_le hyw with h | h
  · rw [h]
  rcases eq_or_lt_of_le hy with h0 | h0
  · rw [← h0, zero_mul]
    have hb0 : 0 < b := by linarith
    have hPb := (ks_br_pos_price H hr hb hb0).le
    have hPw : P (b + r) ≤ P (w + r) := ks_P_le H (by linarith) (by linarith)
    nlinarith
  · rcases eq_or_lt_of_le hwb with e | e
    · rw [e]; exact ks_br hb hy
    · have h3 := cap_pi_three H.anti (ks_demand_concave H) H.inv (c := 0) hr h0 h e
      have hbr := ks_br hb hy
      simp only [sub_zero] at h3
      have key : (b - y) * (y * P (y + r)) < (b - y) * (w * P (w + r)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hbr)]
      exact (lt_of_mul_lt_mul_left key (by linarith)).le

/-- The efficient-rationing profit of a firm with capacity `K ≤ w ≤ b` (`b` a best response to
the rival's capacity `r`) is at most `wP(w + r)`, at every price. -/
theorem ks_res_le (H : KSDemand D P) {r b K w : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hK : 0 ≤ K) (hKw : K ≤ w) (hwb : w ≤ b) (p : ℝ) :
    p * min K (max (D p - r) 0) ≤ w * P (w + r) := by
  have hw0 : 0 ≤ w * P (w + r) := by
    have := ks_below_peak H hr hb le_rfl (hK.trans hKw) hwb
    rw [zero_mul] at this
    exact this
  by_cases hD : D p ≤ r
  · rw [max_eq_right (by linarith), min_eq_right hK, mul_zero]
    exact hw0
  · push Not at hD
    rw [max_eq_left (by linarith)]
    have hy0 : 0 ≤ min K (D p - r) := le_min hK (by linarith)
    have hyK : min K (D p - r) ≤ K := min_le_left _ _
    have hyD : min K (D p - r) + r ≤ D p := by
      have := min_le_right K (D p - r); linarith
    have hpP : p ≤ P (min K (D p - r) + r) := by
      have := ks_P_le H (by linarith) hyD
      rw [ks_P_x H (by linarith)] at this
      exact this
    calc p * min K (D p - r) ≤ P (min K (D p - r) + r) * min K (D p - r) :=
          mul_le_mul_of_nonneg_right hpP hy0
      _ = min K (D p - r) * P (min K (D p - r) + r) := mul_comm _ _
      _ ≤ w * P (w + r) := ks_below_peak H hr hb hy0 (hyK.trans hKw) hwb

/-- The efficient-rationing profit of a firm with any capacity `K ≥ 0` is at most the follower
profit `bP(b + r)` against the rival capacity `r`, at every price. -/
theorem ks_res_le_br (H : KSDemand D P) {r b K : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hK : 0 ≤ K) (p : ℝ) : p * min K (max (D p - r) 0) ≤ b * P (b + r) := by
  by_cases hD : D p ≤ r
  · rw [max_eq_right (by linarith), min_eq_right hK, mul_zero]
    exact ks_br_nonneg hb
  · push Not at hD
    rw [max_eq_left (by linarith)]
    have hy0 : 0 ≤ min K (D p - r) := le_min hK (by linarith)
    have hyD : min K (D p - r) + r ≤ D p := by
      have := min_le_right K (D p - r); linarith
    have hpP : p ≤ P (min K (D p - r) + r) := by
      have := ks_P_le H (by linarith) hyD
      rw [ks_P_x H (by linarith)] at this
      exact this
    calc p * min K (D p - r) ≤ P (min K (D p - r) + r) * min K (D p - r) :=
          mul_le_mul_of_nonneg_right hpP hy0
      _ = min K (D p - r) * P (min K (D p - r) + r) := mul_comm _ _
      _ ≤ b * P (b + r) := ks_br hb hy0

theorem ks_br_not_lt (H : KSDemand D P) {r b b' : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hb' : IsCournotBRc P 0 r b') : ¬ b < b' := by
  intro hlt
  have e1 := ks_br hb hb'.1
  have e2 := ks_br hb' hb.1
  rcases eq_or_lt_of_le hb.1 with h0 | h0
  · rw [← h0, zero_mul] at e1 e2
    have hb'0 : 0 < b' := by linarith
    have hP0 : P (b' + r) = 0 := by
      have : b' * P (b' + r) = 0 := le_antisymm e1 e2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hm : P (b' + r) < P (b' / 2 + r) := ks_P_anti H (by positivity) (by linarith)
    have h3 := ks_br hb' (show 0 ≤ b' / 2 by positivity)
    rw [hP0, mul_zero] at h3
    have : 0 < b' / 2 * P (b' / 2 + r) := mul_pos (by positivity) (by linarith)
    linarith
  · have h3 := cap_pi_three H.anti (ks_demand_concave H) H.inv (c := 0) hr h0
      (show b < (b + b') / 2 by linarith) (show (b + b') / 2 < b' by linarith)
    have e3 := ks_br hb (show 0 ≤ (b + b') / 2 by linarith)
    simp only [sub_zero] at h3
    have hM : P (b' + r) * b' = P (b + r) * b := by
      linarith [mul_comm (P (b' + r)) b', mul_comm (P (b + r)) b]
    rw [hM] at h3
    have e3' : P ((b + b') / 2 + r) * ((b + b') / 2) ≤ P (b + r) * b := by
      have := mul_comm (P ((b + b') / 2 + r)) ((b + b') / 2)
      have := mul_comm (P (b + r)) b
      linarith
    nlinarith [mul_le_mul_of_nonneg_left e3' (show 0 ≤ b' - b by linarith)]

/-- **Claim** (Tirole, §5.7.2.1, p. 229): "because the demand is concave, `Rᵢ` is single-valued".
With `P` concave and strictly decreasing, the Cournot best response (without capacity cost) to
any `r ≥ 0` is unique. -/
theorem claim_5_7_t (H : KSDemand D P) {r b b' : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hb' : IsCournotBRc P 0 r b') : b = b' :=
  le_antisymm (not_lt.1 (ks_br_not_lt H hr hb' hb)) (not_lt.1 (ks_br_not_lt H hr hb hb'))

/-- **Claim** (Tirole, §5.7.2.1, p. 229): `Rᵢ` is decreasing (nonincreasing): if `r ≤ r'` then
the best response to `r'` is at most the best response to `r` (decreasing differences of
`yP(y + r)`, from the concavity of `P`). -/
theorem claim_5_7_t_anti (H : KSDemand D P) {r r' b b' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r')
    (hb : IsCournotBRc P 0 r b) (hb' : IsCournotBRc P 0 r' b') : b' ≤ b := by
  by_contra hlt
  push Not at hlt
  have hb0 := hb.1
  have hX := ks_P_incr H (a := b + r) (a' := b' + r) (h := r' - r) (by linarith) (by linarith)
    (by linarith)
  have hY : P (b + r') ≤ P (b + r) := ks_P_le H (by linarith) (by linarith)
  have e1 := ks_br hb' hb0
  have e2 := ks_br hb hb'.1
  rw [show b' + r + (r' - r) = b' + r' by ring, show b + r + (r' - r) = b + r' by ring] at hX
  have k1 : (b' - b) * (P (b' + r') - P (b' + r)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have k2 : b * (P (b' + r') - P (b' + r)) ≤ b * (P (b + r') - P (b + r)) :=
    mul_le_mul_of_nonneg_left (by linarith) hb0
  have heq : b' * P (b' + r) = b * P (b + r) := by nlinarith
  have hbr : IsCournotBRc P 0 r b' := by
    refine ⟨hb'.1, fun y hy => ?_⟩
    have := ks_br hb hy
    rw [sub_zero, sub_zero]
    linarith [mul_comm (P (y + r)) y, mul_comm (P (b' + r)) b']
  have := claim_5_7_t H hr hb hbr
  linarith

/-! ### Lemmas 1 and 2 (p. 229) -/

/-- At `P(q̄₁ + q̄₂)` firm 1 sells its capacity whatever its rival charges. -/
theorem ks_guarantee (H : KSDemand D P) {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hs : 0 < q1 + q2) (p2 : ℝ) : capSales D q1 q2 (P (q1 + q2)) p2 = q1 := by
  have hxs : D (P (q1 + q2)) = q1 + q2 := H.inv _ hs
  rcases lt_trichotomy (P (q1 + q2)) p2 with h | h | h
  · rw [capSales_lt h, hxs, min_eq_left (by linarith)]
  · rw [← h, capSales_eq, hxs, min_eq_left (le_max_of_le_right (by linarith))]
  · rw [capSales_gt h, hxs, max_eq_left (by linarith), min_eq_left (by linarith)]

/-- **Lemma 1** (Tirole, §5.7.2.1, p. 229). In a pure-strategy equilibrium of the
capacity-constrained price game, `p₁ = p₂ = P(q̄₁ + q̄₂)` and both firms sell up to capacity.
(Positive capacities and `P(q̄₁ + q̄₂) > 0` are needed: `claim_5_7_s_needs_positive_price`.) -/
theorem claim_5_7_s (H : KSDemand D P) {q1 q2 p1 p2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hpos : 0 < P (q1 + q2)) (hne : IsCapNE D 0 q1 q2 p1 p2) :
    p1 = P (q1 + q2) ∧ p2 = P (q1 + q2) ∧ capSales D q1 q2 p1 p2 = q1 ∧
      capSales D q2 q1 p2 p1 = q2 := by
  have hguar : capProfit D 0 q1 q2 (P (q1 + q2)) p2 = P (q1 + q2) * q1 := by
    unfold capProfit
    rw [ks_guarantee H hq1.le hq2.le (by linarith), sub_zero]
  have hprof : 0 < capProfit D 0 q1 q2 p1 p2 :=
    lt_of_lt_of_le (by rw [hguar]; exact mul_pos hpos hq1) (hne.1 _)
  obtain ⟨h12, hx⟩ := capNE_eq H.cont H.nonneg H.anti hq1 hq2 hne hprof
  have hp1 : p1 = P (q1 + q2) := by
    rw [← hx]; exact (ks_P_x H (by rw [hx]; linarith)).symm
  refine ⟨hp1, by rw [← h12]; exact hp1, ?_, ?_⟩
  · rw [← h12, capSales_eq, hx, min_eq_left (le_max_of_le_right (by linarith))]
  · rw [← h12, capSales_eq, hx, min_eq_left (le_max_of_le_right (by linarith))]

/-- With capacities `q̄₁ = q̄₂ = 1` and demand `max{0, 1 − p}`, `p₁ = p₂ = 0` is a pure
equilibrium of the price game. -/
theorem ks_big_capacity_eqm : IsCapNE capDemandEx 0 1 1 0 0 := by
  have side : ∀ p, capProfit capDemandEx 0 1 1 p 0 ≤ capProfit capDemandEx 0 1 1 0 0 := by
    intro p
    have h0 : capProfit capDemandEx 0 1 1 0 0 = 0 := by unfold capProfit; ring
    rw [h0]
    unfold capProfit
    rcases le_or_gt p 0 with hp | hp
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (capSales_nonneg capDemandEx_nonneg zero_le_one)
    · rw [capSales_gt hp]
      have hD : capDemandEx p ≤ 1 := max_le (by norm_num) (by linarith)
      rw [max_eq_right (by linarith), min_eq_right (by norm_num), mul_zero]
  exact ⟨side, side⟩

/-- Lemma 1 needs `P(q̄₁ + q̄₂) > 0` (Tirole's tacit assumption): with `D(p) = max{0, 1 − p}` and
`q̄₁ = q̄₂ = 1`, `p₁ = p₂ = 0` is an equilibrium although `P(q̄₁ + q̄₂) = −1 ≠ 0`. -/
theorem claim_5_7_s_needs_positive_price :
    IsCapNE capDemandEx 0 1 1 0 0 ∧ (fun Q : ℝ => 1 - Q) (1 + 1) ≠ 0 :=
  ⟨ks_big_capacity_eqm, by norm_num⟩

/-- **Lemma 2** (Tirole, §5.7.2.1, p. 229). In a pure-strategy equilibrium, firm 1 never charges
less than `P(q̄₂ + R₁(q̄₂))`, where `b = R₁(q̄₂)` is its Cournot best response (positive
capacities, `P(q̄₁ + q̄₂) > 0`). -/
theorem claim_5_7_u (H : KSDemand D P) {q1 q2 p1 p2 b : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hpos : 0 < P (q1 + q2)) (hb : IsCournotBRc P 0 q2 b) (hne : IsCapNE D 0 q1 q2 p1 p2) :
    P (q2 + b) ≤ p1 := by
  obtain ⟨hp1, hp2, hs1, _⟩ := claim_5_7_s H hq1 hq2 hpos hne
  by_contra hlt
  push Not at hlt
  have hbq : b < q1 := by
    by_contra h
    push Not at h
    have : P (q2 + b) ≤ P (q1 + q2) := ks_P_le H (by linarith) (by linarith)
    linarith
  have hdev := hne.1 (P (q2 + b))
  have hxb : D (P (q2 + b)) = q2 + b := H.inv _ (by linarith [hb.1])
  unfold capProfit at hdev
  rw [capSales_gt (show p2 < P (q2 + b) by linarith), hxb, hs1, show q2 + b - q2 = b by ring,
    max_eq_left hb.1, min_eq_right hbq.le, sub_zero, sub_zero] at hdev
  have hnot : q1 * P (q1 + q2) < b * P (b + q2) := by
    by_contra h'
    push Not at h'
    have hq1br : IsCournotBRc P 0 q2 q1 := by
      refine ⟨hq1.le, fun y hy => ?_⟩
      have := ks_br hb hy
      rw [sub_zero, sub_zero]
      linarith [mul_comm (P (y + q2)) y, mul_comm (P (q1 + q2)) q1]
    have := claim_5_7_t H hq2.le hb hq1br
    linarith
  rw [hp1] at hdev
  rw [add_comm b q2] at hnot
  linarith [mul_comm (P (q2 + b)) b, mul_comm (P (q1 + q2)) q1]

/-- **Claim** (Tirole, §5.7.2.1, p. 229): Lemmas 1 and 2 imply that a pure-strategy equilibrium
exists only if `q̄ᵢ ≤ Rᵢ(q̄ⱼ)` for both `i` (positive capacities, `P(q̄₁ + q̄₂) > 0`). -/
theorem claim_5_7_v (H : KSDemand D P) {q1 q2 p1 p2 b1 b2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hpos : 0 < P (q1 + q2)) (hb1 : IsCournotBRc P 0 q2 b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hne : IsCapNE D 0 q1 q2 p1 p2) : q1 ≤ b1 ∧ q2 ≤ b2 := by
  have hp1 := (claim_5_7_s H hq1 hq2 hpos hne).1
  have hl1 := claim_5_7_u H hq1 hq2 hpos hb1 hne
  have hne' : IsCapNE D 0 q2 q1 p2 p1 := ⟨hne.2, hne.1⟩
  have hpos' : 0 < P (q2 + q1) := by rw [add_comm]; exact hpos
  have hp2 := (claim_5_7_s H hq2 hq1 hpos' hne').1
  have hl2 := claim_5_7_u H hq2 hq1 hpos' hb2 hne'
  constructor
  · by_contra h
    push Not at h
    have := ks_P_anti H (by linarith [hb1.1]) (show b1 + q2 < q1 + q2 by linarith)
    rw [add_comm b1 q2] at this
    linarith
  · by_contra h
    push Not at h
    have := ks_P_anti H (by linarith [hb2.1]) (show b2 + q1 < q2 + q1 by linarith)
    rw [add_comm b2 q1] at this
    linarith

/-- The "only if" of `claim_5_7_v` is false as printed when capacities are very large: with
`D(p) = max{0, 1 − p}` and `q̄₁ = q̄₂ = 1`, `(0, 0)` is a pure equilibrium although
`q̄₁ = 1 > R(q̄₂) = 0`. -/
theorem claim_5_7_v_printed_false :
    IsCapNE capDemandEx 0 1 1 0 0 ∧ IsCournotBRc (fun Q => 1 - Q) 0 1 0 ∧ (0 : ℝ) < 1 := by
  refine ⟨ks_big_capacity_eqm, ⟨le_rfl, fun y hy => ?_⟩, one_pos⟩
  change (1 - (y + 1) - 0) * y ≤ (1 - (0 + 1) - 0) * 0
  nlinarith

/-! ### The converse and Figure 5.12 (pp. 229-230) -/

/-- One firm's half of the converse: if `q̄₁ ≤ b` for a best response `b` to `q̄₂`, firm 1 cannot
gain by deviating from `P(q̄₁ + q̄₂)` when firm 2 charges `P(q̄₁ + q̄₂)`. -/
theorem ks_eqm_side (H : KSDemand D P) {q1 q2 b : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hs : 0 < q1 + q2) (hb : IsCournotBRc P 0 q2 b) (hqb : q1 ≤ b) (p : ℝ) :
    capProfit D 0 q1 q2 p (P (q1 + q2)) ≤ capProfit D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) := by
  have hxs : D (P (q1 + q2)) = q1 + q2 := H.inv _ hs
  have hcur : capProfit D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) = q1 * P (q1 + q2) := by
    unfold capProfit
    rw [ks_guarantee H hq1 hq2 hs, sub_zero, mul_comm]
  rw [hcur]
  unfold capProfit
  rw [sub_zero]
  rcases lt_trichotomy p (P (q1 + q2)) with h | h | h
  · rw [capSales_lt h]
    have := H.anti _ _ h (by rw [hxs]; exact hs)
    rw [hxs] at this
    rw [min_eq_left (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_left h.le hq1
  · rw [h, ks_guarantee H hq1 hq2 hs, mul_comm]
  · rw [capSales_gt h]
    exact ks_res_le H hq2 hb hq1 le_rfl hqb p

/-- **Claim** (Tirole, §5.7.2.1, p. 229): conversely, if the capacities lie under both reaction
curves (`q̄₁ ≤ R₁(q̄₂)`, `q̄₂ ≤ R₂(q̄₁)`, weak inequalities), then `p₁ = p₂ = P(q̄₁ + q̄₂)` is an
equilibrium of the price game. -/
theorem claim_5_7_w (H : KSDemand D P) {q1 q2 b1 b2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hs : 0 < q1 + q2) (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1)
    (hb2 : IsCournotBRc P 0 q1 b2) (hqb2 : q2 ≤ b2) :
    IsCapNE D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) := by
  refine ⟨ks_eqm_side H hq1 hq2 hs hb1 hqb1, fun p => ?_⟩
  have := ks_eqm_side H hq2 hq1 (by linarith) hb2 hqb2 p
  rwa [add_comm q2 q1] at this

/-- **Figure 5.12** (Tirole, p. 230): the pure-strategy region `{q̄ ≥ 0 : q̄₁ ≤ R(q̄₂),
q̄₂ ≤ R(q̄₁)}` lies under both reaction curves and has its corner at the Cournot capacities
`(q₁*, q₂*)` (mutual best responses); on it `(P(q̄₁ + q̄₂), P(q̄₁ + q̄₂))` is an equilibrium, and
(positive capacities, `P(q̄₁ + q̄₂) > 0`) a pure equilibrium exists only on it. -/
theorem figure_5_12 (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {q1s q2s : ℝ}
    (hc1 : q1s = R q2s) (hc2 : q2s = R q1s) :
    (q1s ≤ R q2s ∧ q2s ≤ R q1s) ∧
      (∀ q1 q2, 0 ≤ q1 → 0 ≤ q2 → 0 < q1 + q2 → q1 ≤ R q2 → q2 ≤ R q1 →
        IsCapNE D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2))) ∧
      ∀ q1 q2 p1 p2, 0 < q1 → 0 < q2 → 0 < P (q1 + q2) → IsCapNE D 0 q1 q2 p1 p2 →
        q1 ≤ R q2 ∧ q2 ≤ R q1 := by
  refine ⟨⟨hc1.le, hc2.le⟩, fun q1 q2 h1 h2 hs hr1 hr2 =>
    claim_5_7_w H h1 h2 hs (hR q2 h2) hr1 (hR q1 h1) hr2, fun q1 q2 p1 p2 h1 h2 hpos hne =>
    claim_5_7_v H h1 h2 hpos (hR q2 h2.le) (hR q1 h1.le) hne⟩

/-- **Claim** (Tirole, §5.7.2.1, p. 230), general form: in the pure-strategy region (positive
capacities under both reaction curves) the price game has a pure equilibrium, every pure
equilibrium has `p₁ = p₂ = P(q̄₁ + q̄₂)`, and the reduced-form profits have the exact Cournot
form `Πⁱ = q̄ᵢP(q̄₁ + q̄₂)` (`courProfit` with zero cost). Mixed equilibria: `claim_5_7_x_mixed`. -/
theorem claim_5_7_x_general (H : KSDemand D P) {q1 q2 b1 b2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hqb2 : q2 ≤ b2) :
    IsCapNE D 0 q1 q2 (P (q1 + q2)) (P (q1 + q2)) ∧
      ∀ p1 p2, IsCapNE D 0 q1 q2 p1 p2 → p1 = P (q1 + q2) ∧ p2 = P (q1 + q2) ∧
        capProfit D 0 q1 q2 p1 p2 = courProfit P (fun _ => 0) q1 q2 ∧
        capProfit D 0 q2 q1 p2 p1 = courProfit P (fun _ => 0) q2 q1 := by
  have hpos : 0 < P (q1 + q2) := by
    have := ks_br_pos_price H hq2.le hb1 (by linarith)
    have := ks_P_le H (by linarith) (show q1 + q2 ≤ b1 + q2 by linarith)
    linarith
  refine ⟨claim_5_7_w H hq1.le hq2.le (by linarith) hb1 hqb1 hb2 hqb2, fun p1 p2 hne => ?_⟩
  obtain ⟨hp1, hp2, hs1, hs2⟩ := claim_5_7_s H hq1 hq2 hpos hne
  refine ⟨hp1, hp2, ?_, ?_⟩
  · unfold capProfit courProfit
    rw [hs1, hp1]; ring
  · unfold capProfit courProfit
    rw [hs2, hp2, add_comm q2 q1]; ring

/-- **Claim** (Tirole, §5.7.2.1, p. 230): if the capacities are the Cournot capacities
`(q₁*, q₂*)` (mutual best responses, cost `c = 0`), the equilibrium price is `P(q₁* + q₂*)`:
it is an equilibrium, and the only pure one. -/
theorem claim_5_7_x (H : KSDemand D P) {q1s q2s : ℝ} (h1 : 0 < q1s) (h2 : 0 < q2s)
    (hb1 : IsCournotBRc P 0 q2s q1s) (hb2 : IsCournotBRc P 0 q1s q2s) :
    IsCapNE D 0 q1s q2s (P (q1s + q2s)) (P (q1s + q2s)) ∧
      ∀ p1 p2, IsCapNE D 0 q1s q2s p1 p2 → p1 = P (q1s + q2s) ∧ p2 = P (q1s + q2s) := by
  obtain ⟨h, hu⟩ := claim_5_7_x_general H h1 h2 hb1 le_rfl hb2 le_rfl
  exact ⟨h, fun p1 p2 hne => ⟨(hu p1 p2 hne).1, (hu p1 p2 hne).2.1⟩⟩

/-! ### Proportional rationing (p. 230) -/

/-- **Claim** (Tirole, §5.7.2.1, p. 230): under proportional rationing, with capacities
`q̄₁, q̄₂ > 0` that the market clears at `p*` (`D(p*) = q̄₁ + q̄₂`), firm 1's profit at
`p > p*` (firm 2 charging `p*`) is `p[D(p)(D(p*) − q̄₂)/D(p*)] = [pD(p)](q̄₁/(q̄₁ + q̄₂))`. -/
theorem claim_5_7_y {q1 q2 ps p : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2) (hps : D ps = q1 + q2)
    (hp : ps < p) (hDp : D p ≤ D ps) :
    propCapProfit D 0 q1 q2 p ps = p * D p * (q1 / (q1 + q2)) := by
  unfold propCapProfit
  rw [propCapSales_gt hp, min_eq_left (show q2 ≤ D ps by linarith)]
  unfold propResid
  rw [hps, show q1 + q2 - q2 = q1 by ring]
  have hle : D p * (q1 / (q1 + q2)) ≤ q1 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  rw [min_eq_right hle, sub_zero]
  ring

/-- **Claim** (Tirole, §5.7.2.1, p. 230): proportional rationing breaks the Cournot reduced form.
At capacities clearing the market at `p*`, if some `pᵐ > p*` earns more revenue,
`pᵐD(pᵐ) > p*D(p*)` (as the monopoly price does, §5.4), firm 1 strictly gains by deviating
from `(p*, p*)` to `pᵐ`: `(p*, p*)` is not an equilibrium. -/
theorem claim_5_7_y_not_eqm {q1 q2 ps pm : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hps : D ps = q1 + q2) (hpm : ps < pm) (hDpm : D pm ≤ D ps)
    (hrev : ps * D ps < pm * D pm) :
    propCapProfit D 0 q1 q2 ps ps < propCapProfit D 0 q1 q2 pm ps := by
  rw [claim_5_7_y hq1 hq2 hps hpm hDpm]
  unfold propCapProfit
  rw [propCapSales_eq, hps, min_eq_left (le_max_of_le_right (by linarith)), sub_zero]
  rw [hps] at hrev
  have hQ : 0 < q1 + q2 := by linarith
  rw [show pm * D pm * (q1 / (q1 + q2)) = pm * D pm * q1 / (q1 + q2) by ring,
    lt_div_iff₀ hQ]
  nlinarith

/-- The proportional-rationing failure in the linear example: `D(p) = max{0, 1 − p}`, Cournot
capacities `q₁* = q₂* = 1/3` (cost `0`), `p* = 1/3`; the monopoly price `1/2` earns firm 1
`(1/2)(1/2)(1/2) = 1/8 > 1/9 = p*q₁*`. -/
theorem claim_5_7_y_instance :
    IsCournotBRc (fun Q => 1 - Q) 0 (1 / 3) (1 / 3) ∧
      propCapProfit capDemandEx 0 (1 / 3) (1 / 3) (1 / 3) (1 / 3) = 1 / 9 ∧
      propCapProfit capDemandEx 0 (1 / 3) (1 / 3) (1 / 2) (1 / 3) = 1 / 8 := by
  have h3 : capDemandEx (1 / 3) = 1 / 3 + 1 / 3 := by rw [ce_D_of_le (by norm_num)]; norm_num
  have h2 : capDemandEx (1 / 2) = 1 / 2 := by rw [ce_D_of_le (by norm_num)]; norm_num
  refine ⟨⟨by norm_num, fun y _ => ?_⟩, ?_, ?_⟩
  · change (1 - (y + 1 / 3) - 0) * y ≤ (1 - (1 / 3 + 1 / 3) - 0) * (1 / 3)
    nlinarith [sq_nonneg (y - 1 / 3)]
  · unfold propCapProfit
    rw [propCapSales_eq, h3, min_eq_left (le_max_of_le_right (by norm_num))]
    norm_num
  · rw [claim_5_7_y (by norm_num) (by norm_num) h3 (by norm_num) (by rw [h2, h3]; norm_num), h2]
    norm_num

/-! ### Footnote 30: mixed strategies as distribution functions (p. 230) -/

open MeasureTheory ProbabilityTheory in
/-- **Footnote 30** (Tirole, p. 230). A mixed strategy is a distribution of prices with
cumulative distribution function `F`; `F` is nondecreasing and right-continuous,
`F(p) = lim_{p' ↓ p} F(p')`, and there is an atom at `p` iff `F(p) > lim_{p' ↑ p} F(p')`. -/
theorem footnote_5_30 (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    Monotone (cdf μ) ∧ ContinuousWithinAt (cdf μ) (Set.Ici p) p ∧
      (μ {p} ≠ 0 ↔ Function.leftLim (cdf μ) p < cdf μ p) := by
  refine ⟨(cdf μ).mono, (cdf μ).right_continuous' p, ?_⟩
  have h := (cdf μ).measure_singleton p
  rw [measure_cdf] at h
  rw [h, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Kreps–Scheinkman: mixed strategies and the choice of capacities

Tirole, *The Theory of Industrial Organization*, §5.7.2.1-§5.7.2.2, pp. 230-232.

A mixed strategy is a probability measure on prices (its cdf is `footnote_5_30`). Against the
rival's mixed strategy `τ`, a firm charging `p` sells `min{q̄ᵢ, D(p)}` when the rival's price is
higher, the tie quantity when it is equal, and the efficient residual `min{q̄ᵢ, (D(p) − q̄ⱼ)⁺}`
when it is lower; `ksExpSales` is the expectation (`ksExpSales_eq_integral`), `ksPay` the
expected profit. Following Tirole (p. 230: "only prices that maximize firm i's expected profit
are chosen"), `IsKSMixedEqm` says that no price earns more than the equilibrium value and that
almost every price charged earns exactly that value. Pure equilibria are mixed equilibria in Dirac
measures (`ks_mixed_of_pure`).

* `claim_5_7_z` (Lemma 3): in the mixed-strategy region, the firm with the larger capacity
  earns exactly its Stackelberg follower profit `Π^F(q̄ⱼ) = R(q̄ⱼ)P(q̄ⱼ + R(q̄ⱼ))`; `ks_lemma3_le`:
  whenever `q̄ᵢ ≥ q̄ⱼ > 0` it never earns more; `claim_5_7_z_instance`: a genuinely mixed
  equilibrium in the linear example. The proof follows Tirole's steps:
  `claim_5_7_z_step1` (the lower end of the supports), `eq_5_16` (the firm with the higher
  prices earns at most its follower profit), `claim_5_7_z_step3` (no common atom at the top),
  `eq_5_17` (the guarantee `Π^F(q̄ⱼ)`), `footnote_5_32`, `footnote_5_33`, `footnote_5_34`.
* `claim_5_7_x_mixed`: in the pure-strategy region every (mixed) equilibrium pays
  `q̄ᵢP(q̄₁ + q̄₂)`: the reduced form is exactly Cournot.
* `figure_5_13`, `claim_5_7_aa`: `R(q**) ≥ q**` (strictly with a differentiable `P`) and
  `q** ≤ q*`.
* `claim_5_7_ab` = `kreps_scheinkman` (Tirole's §5.7.2.2 result, cited in §5.3): with Cournot
  capacities `q**` (cost `c₀ > 0`), `(P(2q**), P(2q**))` is a price equilibrium, every price
  equilibrium at `(q**, q**)` pays `q**P(2q**)`, and no capacity deviation followed by any price
  equilibrium pays more than `q**[P(2q**) − c₀]`; `claim_5_7_ac`: hence `(q**, q**)` is a Nash
  equilibrium of the reduced capacity game for every selection of price equilibria.
* `claim_5_7_ab_printed`: p. 232's "gets exactly `R(q**){P[R(q**) + q**] − c₀}`" is false: the
  deviator's gross profit is exactly `Π^F(q**)`, so its net profit is strictly less.

Departures: Lemma 3 is proved by a different route from Tirole's sketch (bounds at the bottom and
top of the supports, without the densities he cites); (5.16) and (5.17) are proved as the
inequalities the argument needs; `footnote_5_34` needs `R(q̄ⱼ) ≤ q̄ᵢ`, which Tirole draws from
footnote 32. Existence of mixed equilibria (Dasgupta–Maskin) and uniqueness of the capacity
equilibrium (Kreps–Scheinkman 1983) are cited and not formalised; `claim_5_7_ac` is stated for any
selection of price equilibria.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower MeasureTheory Filter Topology

variable {D P : ℝ → ℝ}

/-! ### Mixed strategies in the price game (p. 230) -/

/-- Expected sales of a firm with capacity `qi` charging `p` when its rival (capacity `qj`) plays
the mixed strategy `τ` (efficient rationing, MWG's tie rule). -/
noncomputable def ksExpSales (D : ℝ → ℝ) (qi qj : ℝ) (τ : Measure ℝ) (p : ℝ) : ℝ :=
  τ.real (Set.Ioi p) * min qi (D p) + τ.real {p} * min qi (max (D p / 2) (D p - qj)) +
    τ.real (Set.Iio p) * min qi (max (D p - qj) 0)

/-- Expected profit (`c = 0`) of charging `p` against the mixed strategy `τ`. -/
noncomputable def ksPay (D : ℝ → ℝ) (qi qj : ℝ) (τ : Measure ℝ) (p : ℝ) : ℝ :=
  p * ksExpSales D qi qj τ p

/-- A mixed-strategy equilibrium of the price game with capacities `q̄₁, q̄₂` (Tirole, p. 230):
`σ₁, σ₂` are probability measures on prices with values `V₁, V₂`; no price earns firm `i` more
than `Vᵢ`, and almost every price that firm `i` charges earns exactly `Vᵢ`. -/
def IsKSMixedEqm (D : ℝ → ℝ) (q1 q2 : ℝ) (σ1 σ2 : Measure ℝ) (V1 V2 : ℝ) : Prop :=
  IsProbabilityMeasure σ1 ∧ IsProbabilityMeasure σ2 ∧
    (∀ p, ksPay D q1 q2 σ2 p ≤ V1) ∧ (∀ᵐ p ∂σ1, ksPay D q1 q2 σ2 p = V1) ∧
    (∀ p, ksPay D q2 q1 σ1 p ≤ V2) ∧ ∀ᵐ p ∂σ2, ksPay D q2 q1 σ1 p = V2

theorem IsKSMixedEqm.symm {q1 q2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) : IsKSMixedEqm D q2 q1 σ2 σ1 V2 V1 :=
  ⟨E.2.1, E.1, E.2.2.2.2.1, E.2.2.2.2.2, E.2.2.1, E.2.2.2.1⟩

/-- Expected sales are the integral of the sales against the rival's mixed strategy. -/
theorem ksExpSales_eq_integral (D : ℝ → ℝ) (qi qj : ℝ) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (p : ℝ) : ksExpSales D qi qj τ p = ∫ p', capSales D qi qj p p' ∂τ := by
  have hfun : (fun p' => capSales D qi qj p p') = fun p' =>
      (Set.Ioi p).indicator (fun _ => min qi (D p)) p' +
        ({p} : Set ℝ).indicator (fun _ => min qi (max (D p / 2) (D p - qj))) p' +
        (Set.Iio p).indicator (fun _ => min qi (max (D p - qj) 0)) p' := by
    funext p'
    rcases lt_trichotomy p p' with h | h | h
    · rw [capSales_lt h, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_notMem (by simp [h.ne']),
        Set.indicator_of_notMem (by simp [h.le])]
      ring
    · rw [← h, capSales_eq, Set.indicator_of_notMem (by simp),
        Set.indicator_of_mem (Set.mem_singleton p), Set.indicator_of_notMem (by simp)]
      ring
    · rw [capSales_gt h, Set.indicator_of_notMem (by simp [h.le]),
        Set.indicator_of_notMem (by simp [h.ne]), Set.indicator_of_mem (Set.mem_Iio.2 h)]
      ring
  rw [hfun, integral_add, integral_add, integral_indicator_const _ measurableSet_Ioi,
    integral_indicator_const _ (measurableSet_singleton p),
    integral_indicator_const _ measurableSet_Iio]
  · simp only [smul_eq_mul]
    rfl
  · exact (integrable_const _).indicator measurableSet_Ioi
  · exact (integrable_const _).indicator (measurableSet_singleton p)
  · exact ((integrable_const _).indicator measurableSet_Ioi).add
      ((integrable_const _).indicator (measurableSet_singleton p))
  · exact (integrable_const _).indicator measurableSet_Iio

/-- Against a pure strategy `p'` (a Dirac measure) expected sales are MWG's `capSales`. -/
theorem ksExpSales_dirac (D : ℝ → ℝ) (qi qj p p' : ℝ) :
    ksExpSales D qi qj (Measure.dirac p') p = capSales D qi qj p p' := by
  rw [ksExpSales_eq_integral, integral_dirac]

/-- A pure-strategy equilibrium (`IsCapNE` with `c = 0`) is a mixed-strategy equilibrium in
Dirac measures. -/
theorem ks_mixed_of_pure {q1 q2 p1 p2 : ℝ} (hne : IsCapNE D 0 q1 q2 p1 p2) :
    IsKSMixedEqm D q1 q2 (Measure.dirac p1) (Measure.dirac p2) (capProfit D 0 q1 q2 p1 p2)
      (capProfit D 0 q2 q1 p2 p1) := by
  have e : ∀ qi qj p p', ksPay D qi qj (Measure.dirac p') p = capProfit D 0 qi qj p p' := by
    intro qi qj p p'
    unfold ksPay capProfit
    rw [ksExpSales_dirac, sub_zero]
  refine ⟨inferInstance, inferInstance, fun p => ?_, ?_, fun p => ?_, ?_⟩
  · rw [e]; exact hne.1 p
  · rw [ae_dirac_eq, Filter.eventually_pure, e]
  · rw [e]; exact hne.2 p
  · rw [ae_dirac_eq, Filter.eventually_pure, e]

/-! ### Elementary bounds on expected sales -/

theorem ks_real_sum (τ : Measure ℝ) [IsProbabilityMeasure τ] (p : ℝ) :
    τ.real (Set.Ioi p) + τ.real {p} + τ.real (Set.Iio p) = 1 := by
  have h1 : τ.real (Set.Ici p) = τ.real {p} + τ.real (Set.Ioi p) := by
    rw [← Set.Ioi_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Ioi]
  have h2 : τ.real (Set.Iio p) = 1 - τ.real (Set.Ici p) := by
    rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
  linarith

theorem ks_real_Ici (τ : Measure ℝ) [IsProbabilityMeasure τ] (p : ℝ) :
    τ.real (Set.Ici p) = τ.real {p} + τ.real (Set.Ioi p) := by
  rw [← Set.Ioi_insert, Set.insert_eq, measureReal_union (by simp) measurableSet_Ioi]

/-- The three possible sales: residual `≤` tie `≤` full demand `≤` residual `+ q̄ⱼ`. -/
theorem ks_sales_order {q1 q2 d : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hd : 0 ≤ d) :
    min q1 (max (d - q2) 0) ≤ min q1 (max (d / 2) (d - q2)) ∧
      min q1 (max (d / 2) (d - q2)) ≤ min q1 d ∧ 0 ≤ min q1 (max (d - q2) 0) ∧
      min q1 d ≤ min q1 (max (d - q2) 0) + q2 := by
  refine ⟨min_le_min le_rfl (max_le (le_max_right _ _) (le_max_of_le_left (by linarith))),
    min_le_min le_rfl (max_le (by linarith) (by linarith)), le_min hq1 (le_max_right _ _), ?_⟩
  rcases le_total q1 (max (d - q2) 0) with h | h
  · rw [min_eq_left h]; linarith [min_le_left q1 d]
  · rw [min_eq_right h]; linarith [min_le_right q1 d, le_max_left (d - q2) 0]

variable (τ : Measure ℝ) [IsProbabilityMeasure τ]

theorem ks_es_le_res {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    ksExpSales D q1 q2 τ p ≤ min q1 (max (D p - q2) 0) + q2 * τ.real (Set.Ici p) := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have hs := ks_real_sum τ p
  have hI := ks_real_Ici τ p
  have w1 : 0 ≤ τ.real (Set.Ioi p) := measureReal_nonneg
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  unfold ksExpSales
  rw [hI]
  nlinarith [mul_le_mul_of_nonneg_left o4 w1, mul_le_mul_of_nonneg_left (o2.trans o4) w2]

theorem ks_es_le_cap {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    ksExpSales D q1 q2 τ p ≤ min q1 (D p) := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have hs := ks_real_sum τ p
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  have w3 : 0 ≤ τ.real (Set.Iio p) := measureReal_nonneg
  unfold ksExpSales
  nlinarith [mul_le_mul_of_nonneg_left o2 w2, mul_le_mul_of_nonneg_left (o1.trans o2) w3]

theorem ks_es_ge {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    τ.real (Set.Ioi p) * min q1 (D p) + (1 - τ.real (Set.Ioi p)) * min q1 (max (D p - q2) 0) ≤
      ksExpSales D q1 q2 τ p := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have hs := ks_real_sum τ p
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  unfold ksExpSales
  nlinarith [mul_le_mul_of_nonneg_left o1 w2]

theorem ks_es_ge_res {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    min q1 (max (D p - q2) 0) ≤ ksExpSales D q1 q2 τ p := by
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hq1 hq2 hD
  have h := ks_es_ge τ (D := D) (p := p) hq1 hq2 hD
  have w1 : 0 ≤ τ.real (Set.Ioi p) := measureReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left (o1.trans o2) w1]

theorem ks_es_nonneg {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hD : 0 ≤ D p) :
    0 ≤ ksExpSales D q1 q2 τ p :=
  (ks_sales_order hq1 hq2 hD).2.2.1.trans (ks_es_ge_res τ hq1 hq2 hD)

/-- If the rival charges more than `p` almost surely, the firm sells `min{q̄ᵢ, D(p)}`. -/
theorem ks_es_of_null {q1 q2 p : ℝ} (h : τ (Set.Iic p) = 0) :
    ksExpSales D q1 q2 τ p = min q1 (D p) := by
  have h1 : τ.real {p} = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h)
  have h2 : τ.real (Set.Iio p) = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null Set.Iio_subset_Iic_self h)
  have hs := ks_real_sum τ p
  unfold ksExpSales
  rw [h1, h2] at *
  rw [show τ.real (Set.Ioi p) = 1 by linarith]
  ring

omit [IsProbabilityMeasure τ] in
theorem ks_pay_zero (D : ℝ → ℝ) (q1 q2 : ℝ) : ksPay D q1 q2 τ 0 = 0 := by
  unfold ksPay; ring

/-! ### Lemma 3: the steps of the proof (pp. 230-231) -/

/-- **Step (3) of the proof of Lemma 3** (Tirole, p. 231): both firms cannot have an atom at the
top price `t` of the supports when `t > P(q̄₁ + q̄₂)` (i.e. `D(t) < q̄ᵢ + q̄ⱼ`): the firm with the
larger capacity (`D(t) < 2q̄ᵢ`) fails to sell its demand at the tie with positive probability and
gains by charging slightly less than `t`. Stated for that firm: if its rival has an atom at `t`
and charges more than `t` with probability `0`, `t` is not an optimal price. -/
theorem claim_5_7_z_step3 (H : KSDemand D P) {qi qj V t : ℝ} (hqi : 0 ≤ qi) (hqj : 0 < qj)
    (ht : 0 < t) (hD0 : 0 < D t) (hDq : D t < qi + qj) (hD2 : D t < 2 * qi)
    (ha : 0 < τ.real {t}) (hup : τ.real (Set.Ioi t) = 0) (hV : ksPay D qi qj τ t = V)
    (hbr : ∀ p, ksPay D qi qj τ p ≤ V) : False := by
  have hs := ks_real_sum τ t
  have hIio : τ.real (Set.Iio t) = 1 - τ.real {t} := by linarith
  obtain ⟨o1, o2, o3, o4⟩ := ks_sales_order hqi hqj.le (H.nonneg t)
  set a := τ.real {t} with ha_def
  set A := min qi (D t) with hA_def
  set T := min qi (max (D t / 2) (D t - qj)) with hT_def
  set Rs := min qi (max (D t - qj) 0) with hRs_def
  have hM : max (D t / 2) (D t - qj) < qi := max_lt (by linarith) (by linarith)
  have hTA : T < A := by
    rw [hT_def, min_eq_right hM.le]
    exact lt_min hM (max_lt (by linarith) (by linarith))
  have ha1 : a ≤ 1 := measureReal_le_one
  have hpayt : ksPay D qi qj τ t = t * (a * T + (1 - a) * Rs) := by
    unfold ksPay ksExpSales
    rw [hup, hIio]
    ring
  set X := a * A + (1 - a) * Rs with hX
  set Y := a * T + (1 - a) * Rs with hY
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ T := o3.trans o1
    have : 0 ≤ (1 - a) * Rs := mul_nonneg (by linarith) o3
    have : 0 ≤ a * T := mul_nonneg ha.le (o3.trans o1)
    linarith
  have hXY : Y < X := by
    have : a * T < a * A := mul_lt_mul_of_pos_left hTA ha
    linarith
  have hX0 : 0 < X := lt_of_le_of_lt hY0 hXY
  set p' := t * (X + Y) / (2 * X) with hp'
  have hp'0 : 0 ≤ p' := by positivity
  have hp't : p' < t := by
    rw [hp', div_lt_iff₀ (by positivity)]
    nlinarith
  -- the deviation `p'` earns at least `p'X`
  have hDp : D t ≤ D p' := ks_D_antitone H hp't.le
  have hA' : A ≤ min qi (D p') := min_le_min le_rfl hDp
  have hRs' : Rs ≤ min qi (max (D p' - qj) 0) :=
    min_le_min le_rfl (max_le_max (by linarith) le_rfl)
  have hw : a ≤ τ.real (Set.Ioi p') :=
    measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hp't))
  have hw1 : τ.real (Set.Ioi p') ≤ 1 := measureReal_le_one
  have hge := ks_es_ge τ (D := D) (p := p') hqi hqj.le (H.nonneg p')
  have hES : X ≤ ksExpSales D qi qj τ p' := by
    have hAR : Rs ≤ A := o1.trans o2
    nlinarith [mul_le_mul_of_nonneg_left hA' (show 0 ≤ τ.real (Set.Ioi p') by linarith),
      mul_le_mul_of_nonneg_left hRs' (show 0 ≤ 1 - τ.real (Set.Ioi p') by linarith),
      mul_le_mul_of_nonneg_right hw (show 0 ≤ A - Rs by linarith)]
  have hdev : p' * X ≤ ksPay D qi qj τ p' := mul_le_mul_of_nonneg_left hES hp'0
  have hval : p' * X = t * (X + Y) / 2 := by rw [hp']; field_simp
  have := hbr p'
  rw [← hV, hpayt] at this
  nlinarith [mul_pos ht (sub_pos.2 hXY)]

/-- A null set and its complement cannot both be null for a probability measure. -/
theorem ks_not_both_null {s t : Set ℝ} (hs : τ s = 0) (ht : τ t = 0)
    (hst : s ∪ t = Set.univ) : False := by
  have := measure_union_null hs ht
  rw [hst, measure_univ] at this
  exact one_ne_zero this

theorem ks_Ioi_iUnion (t : ℝ) :
    Set.Ioi t = ⋃ n : ℕ, Set.Ioi (t + 1 / ((n : ℝ) + 1)) := by
  ext p
  simp only [Set.mem_Ioi, Set.mem_iUnion]
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem ks_Iio_iUnion (t : ℝ) :
    Set.Iio t = ⋃ n : ℕ, Set.Iio (t - 1 / ((n : ℝ) + 1)) := by
  ext p
  simp only [Set.mem_Iio, Set.mem_iUnion]
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **Step (1) of the proof of Lemma 3** (Tirole, p. 230), with footnote 31. Let `p̲` be the lower
bound of the support of firm 1's strategy. If firm 1 earns `V₁ > 0`, then
`V₁ ≤ p̲·min{q̄₁, D(p̲)}` (at prices `p ≥ p̲` firm 1 sells at most `min{q̄₁, D(p)}`; by continuity,
footnote 31, when `p̲` is an infimum), while at every `p ∈ [0, p̲)` firm 2 undercuts firm 1 with
probability one and so earns at least `p·min{q̄₂, D(p)}`. -/
theorem claim_5_7_z_step1 (H : KSDemand D P) {q1 q2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hV1 : 0 < V1) :
    ∃ b, 0 ≤ b ∧ V1 ≤ b * min q1 (D b) ∧ ∀ p, 0 ≤ p → p < b → p * min q2 (D p) ≤ V2 := by
  obtain ⟨hσ1, hσ2, hbr1, hae1, hbr2, hae2⟩ := E
  have hA : ∀ᵐ p ∂σ1, 0 < p ∧ 0 < D p ∧ ksPay D q1 q2 σ2 p = V1 := by
    filter_upwards [hae1] with p hp
    have hES0 := ks_es_nonneg σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
    have hcap := ks_es_le_cap σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
    have hp0 : 0 < p := by
      by_contra h
      push Not at h
      have : ksPay D q1 q2 σ2 p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hES0
      linarith
    refine ⟨hp0, ?_, hp⟩
    by_contra h
    push Not at h
    have : ksExpSales D q1 q2 σ2 p ≤ 0 := hcap.trans ((min_le_right _ _).trans h)
    have : ksPay D q1 q2 σ2 p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le this
    linarith
  have h0S : σ1 (Set.Iio 0) = 0 := by
    have hsub : Set.Iio (0 : ℝ) ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q1 q2 σ2 p = V1)} := by
      intro p hp hc
      linarith [hc.1, Set.mem_Iio.1 hp]
    exact measure_mono_null hsub (ae_iff.1 hA)
  have hP0 : σ1 (Set.Ici (P 0)) = 0 := by
    have hsub : Set.Ici (P 0) ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q1 q2 σ2 p = V1)} := by
      intro p hp hc
      have := H.choke p hp
      linarith [hc.2.1]
    exact measure_mono_null hsub (ae_iff.1 hA)
  have hbdd : BddAbove {a : ℝ | σ1 (Set.Iio a) = 0} := by
    refine ⟨P 0, fun a ha => ?_⟩
    by_contra h
    push Not at h
    refine ks_not_both_null σ1 ha hP0 (Set.eq_univ_of_forall fun x => ?_)
    rcases lt_or_ge x a with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Set.mem_Ici.2 (h.le.trans h'))
  have hne : ({a : ℝ | σ1 (Set.Iio a) = 0}).Nonempty := ⟨0, h0S⟩
  set b := sSup {a : ℝ | σ1 (Set.Iio a) = 0} with hbdef
  have hb0 : 0 ≤ b := le_csSup hbdd h0S
  have hIio : σ1 (Set.Iio b) = 0 := by
    rw [ks_Iio_iUnion b]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha, hab⟩ := exists_lt_of_lt_csSup hne
      (show b - 1 / ((n : ℝ) + 1) < b by linarith)
    exact measure_mono_null (Set.Iio_subset_Iio hab.le) ha
  refine ⟨b, hb0, ?_, fun p hp0 hpb => ?_⟩
  · have hup : ∀ ε, 0 < ε → V1 ≤ (b + ε) * min q1 (D b) := by
      intro ε hε
      have hne' : σ1 (Set.Ico b (b + ε)) ≠ 0 := by
        intro h0
        have hm : b + ε ∈ {a : ℝ | σ1 (Set.Iio a) = 0} := by
          change σ1 (Set.Iio (b + ε)) = 0
          rw [← Set.Iio_union_Ico_eq_Iio (show b ≤ b + ε by linarith)]
          exact measure_union_null hIio h0
        have := le_csSup hbdd hm
        linarith
      obtain ⟨p, ⟨hpl, hpu⟩, -, -, hpay⟩ := mb_exists_mem hne' hA
      have hcap := ks_es_le_cap σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
      have hm : min q1 (D p) ≤ min q1 (D b) := min_le_min le_rfl (ks_D_antitone H hpl)
      have hm0 : 0 ≤ min q1 (D p) := le_min hq1 (H.nonneg p)
      calc V1 = p * ksExpSales D q1 q2 σ2 p := hpay.symm
        _ ≤ p * min q1 (D p) := mul_le_mul_of_nonneg_left hcap (by linarith)
        _ ≤ (b + ε) * min q1 (D b) := mul_le_mul hpu.le hm hm0 (by linarith)
    have hm0 : 0 ≤ min q1 (D b) := le_min hq1 (H.nonneg b)
    by_contra hlt
    push Not at hlt
    have hε : 0 < (V1 - b * min q1 (D b)) / (min q1 (D b) + 1) :=
      div_pos (by linarith) (by linarith)
    have h := hup _ hε
    have : (V1 - b * min q1 (D b)) / (min q1 (D b) + 1) * min q1 (D b) <
        V1 - b * min q1 (D b) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  · have hnull : σ1 (Set.Iic p) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 hpb) hIio
    have := hbr2 p
    unfold ksPay at this
    rwa [ks_es_of_null σ1 hnull] at this

/-- **Equation (5.16)** (Tirole, p. 231), in the form the proof of Lemma 3 uses. Suppose firm 1
earns more than `C₁`, a bound on its undercut profit `p·min{q̄₁, (D(p) − q̄₂)⁺}`. Then almost every
price of firm 1 is matched or undercut by firm 2 with positive probability, so firm 2 names the
highest prices: at the top `p̄` of its support firm 1 has no atom (step (3)) and firm 2 is undercut
almost surely, so firm 2 earns at most any bound `C₂` on its undercut profit
`p·min{q̄₂, (D(p) − q̄₁)⁺}`; with `C₂ = Π^F(q̄₁)` this is "the top firm earns `Π^F`". -/
theorem eq_5_16 (H : KSDemand D P) {q1 q2 V1 V2 C1 C2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (h1 : ∀ p, p * min q1 (max (D p - q2) 0) ≤ C1)
    (h2 : ∀ p, p * min q2 (max (D p - q1) 0) ≤ C2) (hV : C1 < V1) : V2 ≤ C2 := by
  obtain ⟨hσ1, hσ2, hbr1, hae1, hbr2, hae2⟩ := E
  have hC1 : 0 ≤ C1 := by have := h1 0; rwa [zero_mul] at this
  have hC2 : 0 ≤ C2 := by have := h2 0; rwa [zero_mul] at this
  by_contra hV2
  push Not at hV2
  have hA : ∀ᵐ p ∂σ1, 0 < p ∧ 0 < σ2.real (Set.Ici p) ∧ D p < q1 + q2 ∧
      ksPay D q1 q2 σ2 p = V1 := by
    filter_upwards [hae1] with p hp
    have hES0 := ks_es_nonneg σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
    have hp0 : 0 < p := by
      by_contra h
      push Not at h
      have : ksPay D q1 q2 σ2 p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hES0
      linarith
    refine ⟨hp0, ?_, ?_, hp⟩
    · by_contra h
      push Not at h
      have hz : σ2.real (Set.Ici p) = 0 := le_antisymm h measureReal_nonneg
      have hle := ks_es_le_res σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
      rw [hz, mul_zero, add_zero] at hle
      have : ksPay D q1 q2 σ2 p ≤ p * min q1 (max (D p - q2) 0) :=
        mul_le_mul_of_nonneg_left hle hp0.le
      linarith [h1 p]
    · by_contra h
      push Not at h
      have hRs : min q1 (max (D p - q2) 0) = q1 := by
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have hcap := ks_es_le_cap σ2 (D := D) (p := p) hq1 hq2 (H.nonneg p)
      have : ksPay D q1 q2 σ2 p ≤ p * min q1 (max (D p - q2) 0) := by
        rw [hRs]
        exact mul_le_mul_of_nonneg_left (hcap.trans (min_le_left _ _)) hp0.le
      linarith [h1 p]
  have hB : ∀ᵐ p ∂σ2, 0 < p ∧ 0 < D p ∧ ksPay D q2 q1 σ1 p = V2 := by
    filter_upwards [hae2] with p hp
    have hES0 := ks_es_nonneg σ1 (D := D) (p := p) hq2 hq1 (H.nonneg p)
    have hcap := ks_es_le_cap σ1 (D := D) (p := p) hq2 hq1 (H.nonneg p)
    have hp0 : 0 < p := by
      by_contra h
      push Not at h
      have : ksPay D q2 q1 σ1 p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hES0
      linarith
    refine ⟨hp0, ?_, hp⟩
    by_contra h
    push Not at h
    have : ksExpSales D q2 q1 σ1 p ≤ 0 := hcap.trans ((min_le_right _ _).trans h)
    have : ksPay D q2 q1 σ1 p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le this
    linarith
  -- the top `t` of firm 2's support
  have hT0 : ∀ a, σ2 (Set.Ioi a) = 0 → 0 ≤ a := by
    intro a ha
    by_contra h
    push Not at h
    have hsub : Set.Iic a ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q2 q1 σ1 p = V2)} := by
      intro p hp hc
      linarith [hc.1, Set.mem_Iic.1 hp]
    exact ks_not_both_null σ2 (measure_mono_null hsub (ae_iff.1 hB)) ha Set.Iic_union_Ioi
  have hP0T : σ2 (Set.Ioi (P 0)) = 0 := by
    have hsub : Set.Ioi (P 0) ⊆ {p | ¬(0 < p ∧ 0 < D p ∧ ksPay D q2 q1 σ1 p = V2)} := by
      intro p hp hc
      have := H.choke p (le_of_lt hp)
      linarith [hc.2.1]
    exact measure_mono_null hsub (ae_iff.1 hB)
  have hTne : ({a : ℝ | σ2 (Set.Ioi a) = 0}).Nonempty := ⟨P 0, hP0T⟩
  have hbdd : BddBelow {a : ℝ | σ2 (Set.Ioi a) = 0} := ⟨0, fun a ha => hT0 a ha⟩
  set t := sInf {a : ℝ | σ2 (Set.Ioi a) = 0} with htdef
  have ht0 : 0 ≤ t := le_csInf hTne fun a ha => hT0 a ha
  have hσ2t : σ2 (Set.Ioi t) = 0 := by
    rw [ks_Ioi_iUnion t]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt hTne
      (show t < t + 1 / ((n : ℝ) + 1) by linarith)
    exact measure_mono_null (Set.Ioi_subset_Ioi hat.le) ha
  have htpos : ∀ ε, 0 < ε → σ2 (Set.Ioi (t - ε)) ≠ 0 := by
    intro ε hε h
    have := csInf_le hbdd (show t - ε ∈ {a : ℝ | σ2 (Set.Ioi a) = 0} from h)
    linarith
  have hσ1t : σ1 (Set.Ioi t) = 0 := by
    have hsub : Set.Ioi t ⊆ {p | ¬(0 < p ∧ 0 < σ2.real (Set.Ici p) ∧ D p < q1 + q2 ∧
        ksPay D q1 q2 σ2 p = V1)} := by
      intro p hp hc
      have h0 : σ2 (Set.Ici p) = 0 := measure_mono_null (Set.Ici_subset_Ioi.2 hp) hσ2t
      have : σ2.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2 h0
      linarith [hc.2.1]
    exact measure_mono_null hsub (ae_iff.1 hA)
  have hσ2tR : σ2.real (Set.Ioi t) = 0 := (measureReal_eq_zero_iff).2 hσ2t
  have hσ1tR : σ1.real (Set.Ioi t) = 0 := (measureReal_eq_zero_iff).2 hσ1t
  -- step (3): firm 1 has no atom at `t`
  have hatom : σ1 {t} = 0 := by
    by_contra hne
    obtain ⟨p, hp, htp, hIci, hDq, hpay1⟩ := mb_exists_mem hne hA
    rw [Set.mem_singleton_iff] at hp
    rw [hp] at htp hIci hDq hpay1
    have ha2 : 0 < σ2.real {t} := by have := ks_real_Ici σ2 t; linarith
    have ha1 : 0 < σ1.real {t} :=
      lt_of_le_of_ne measureReal_nonneg fun h => hne ((measureReal_eq_zero_iff).1 h.symm)
    have hne2 : σ2 {t} ≠ 0 := fun h => by
      rw [(measureReal_eq_zero_iff).2 h] at ha2
      exact lt_irrefl 0 ha2
    obtain ⟨p2, hp2, -, -, hpay2⟩ := mb_exists_mem hne2 hB
    rw [Set.mem_singleton_iff] at hp2
    rw [hp2] at hpay2
    have hES1 := ks_es_le_cap σ2 (D := D) (p := t) hq1 hq2 (H.nonneg t)
    have hES2 := ks_es_le_cap σ1 (D := D) (p := t) hq2 hq1 (H.nonneg t)
    have hpos1 : 0 < ksExpSales D q1 q2 σ2 t := by
      by_contra h
      push Not at h
      have : ksPay D q1 q2 σ2 t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htp.le h
      linarith
    have hpos2 : 0 < ksExpSales D q2 q1 σ1 t := by
      by_contra h
      push Not at h
      have : ksPay D q2 q1 σ1 t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htp.le h
      linarith
    have hD0 : 0 < D t := lt_of_lt_of_le hpos1 (hES1.trans (min_le_right _ _))
    have hq1p : 0 < q1 := lt_of_lt_of_le hpos1 (hES1.trans (min_le_left _ _))
    have hq2p : 0 < q2 := lt_of_lt_of_le hpos2 (hES2.trans (min_le_left _ _))
    rcases le_total q2 q1 with h | h
    · exact claim_5_7_z_step3 σ2 H hq1 hq2p htp hD0 hDq (by linarith) ha2 hσ2tR hpay1 hbr1
    · exact claim_5_7_z_step3 σ1 H hq2 hq1p htp hD0 (by linarith) (by linarith) ha1 hσ1tR
        hpay2 hbr2
  -- firm 1's mass just below `t` vanishes
  have hanti : Antitone fun n : ℕ => Set.Ico (t - 1 / ((n : ℝ) + 1)) t := by
    intro m n hmn
    refine Set.Ico_subset_Ico ?_ le_rfl
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hinter : (⋂ n : ℕ, Set.Ico (t - 1 / ((n : ℝ) + 1)) t) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    rw [Set.mem_iInter] at hp
    by_cases hpt : p < t
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hpt)
      have := (hp n).1
      linarith
    · exact hpt (hp 0).2
  have hlim : Tendsto (fun n : ℕ => σ1 (Set.Ico (t - 1 / ((n : ℝ) + 1)) t)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := σ1)
      (s := fun n : ℕ => Set.Ico (t - 1 / ((n : ℝ) + 1)) t)
      (fun _ => measurableSet_Ico.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter, measure_empty] at this
    exact this
  have key : ∀ η, 0 < η → V2 ≤ C2 + t * q1 * η := by
    intro η hη
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hlim (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.2 hη)
    have hsN := hN N le_rfl
    have hδ : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hne : σ2 (Set.Ioc (t - 1 / ((N : ℝ) + 1)) t) ≠ 0 := by
      intro h0
      apply htpos _ hδ
      rw [← Set.Ioc_union_Ioi_eq_Ioi (show t - 1 / ((N : ℝ) + 1) ≤ t by linarith)]
      exact measure_union_null h0 hσ2t
    obtain ⟨p, ⟨hpl, hpu⟩, hp0, -, hpay⟩ := mb_exists_mem hne hB
    have hES := ks_es_le_res σ1 (D := D) (p := p) hq2 hq1 (H.nonneg p)
    have hIci : σ1.real (Set.Ici p) ≤ η := by
      have hsub : Set.Ici p ⊆ Set.Ico (t - 1 / ((N : ℝ) + 1)) t ∪ ({t} ∪ Set.Ioi t) := by
        intro x hx
        rw [Set.mem_Ici] at hx
        rcases lt_trichotomy x t with h | h | h
        · exact Or.inl ⟨by linarith, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have h0 : σ1 ({t} ∪ Set.Ioi t) = 0 := measure_union_null hatom hσ1t
      have hle : σ1 (Set.Ici p) ≤ σ1 (Set.Ico (t - 1 / ((N : ℝ) + 1)) t) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
      rw [measureReal_def]
      have e1 := ENNReal.toReal_mono (measure_ne_top _ _) hle
      have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsN
      rw [ENNReal.toReal_ofReal hη.le] at e2
      linarith
    have hq1σ : q1 * σ1.real (Set.Ici p) ≤ q1 * η := mul_le_mul_of_nonneg_left hIci hq1
    have hm : p * (q1 * σ1.real (Set.Ici p)) ≤ t * (q1 * η) :=
      mul_le_mul hpu hq1σ (mul_nonneg hq1 measureReal_nonneg) ht0
    have hle2 : ksPay D q2 q1 σ1 p ≤
        p * (min q2 (max (D p - q1) 0) + q1 * σ1.real (Set.Ici p)) :=
      mul_le_mul_of_nonneg_left hES hp0.le
    have := h2 p
    rw [hpay] at hle2
    nlinarith
  have htq : 0 ≤ t * q1 := mul_nonneg ht0 hq1
  have hη : 0 < (V2 - C2) / (2 * (t * q1 + 1)) := div_pos (by linarith) (by linarith)
  have h := key _ hη
  have : t * q1 * ((V2 - C2) / (2 * (t * q1 + 1))) < V2 - C2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith [mul_nonneg htq (sub_nonneg.2 hV2.le)]
  linarith

/-- **Equation (5.17)** (Tirole, p. 231): a firm whose capacity is at least its follower output
`R(q̄ⱼ)` can guarantee itself `Π^F(q̄ⱼ) = R(q̄ⱼ)P(q̄ⱼ + R(q̄ⱼ))` by charging `P(q̄ⱼ + R(q̄ⱼ))`,
so its equilibrium profit is at least `Π^F(q̄ⱼ)` (Tirole: `p̲q̄ⱼ ≥ Π^F(q̄ᵢ)`). -/
theorem eq_5_17 (H : KSDemand D P) {q1 q2 V1 V2 b : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hb : IsCournotBRc P 0 q2 b) (hbq : b ≤ q1) : b * P (q2 + b) ≤ V1 := by
  have := E.2.1
  rcases eq_or_lt_of_le hb.1 with h0 | h0
  · rw [← h0, zero_mul]
    have := E.2.2.1 0
    rwa [ks_pay_zero] at this
  · have hpos := ks_br_pos_price H hq2 hb h0
    rw [add_comm] at hpos
    have hxD : D (P (q2 + b)) = q2 + b := H.inv _ (by linarith)
    have hres := ks_es_ge_res σ2 (D := D) (p := P (q2 + b)) hq1 hq2 (H.nonneg _)
    rw [hxD, show q2 + b - q2 = b by ring, max_eq_left hb.1, min_eq_right hbq] at hres
    have := E.2.2.1 (P (q2 + b))
    unfold ksPay at this
    nlinarith [mul_le_mul_of_nonneg_left hres hpos.le]

/-- **Footnote 32** (Tirole, p. 231). If the firm charging the highest price sells
`q ≠ R(q̄ⱼ)` along its residual demand (`p̄ = P(q + q̄ⱼ)`), it earns strictly less than the follower
profit; if `q > R(q̄ⱼ)` it does better by raising its price to `P(q̄ⱼ + R(q̄ⱼ)) > p̄`. -/
theorem footnote_5_32 (H : KSDemand D P) {r b q : ℝ} (hr : 0 ≤ r) (hb : IsCournotBRc P 0 r b)
    (hq : 0 ≤ q) (hqb : q ≠ b) :
    q * P (q + r) < b * P (b + r) ∧ (b < q → P (q + r) < P (b + r)) := by
  refine ⟨?_, fun h => ks_P_anti H (by linarith [hb.1]) (by linarith)⟩
  by_contra h
  push Not at h
  have hqbr : IsCournotBRc P 0 r q := by
    refine ⟨hq, fun y hy => ?_⟩
    have := ks_br hb hy
    rw [sub_zero, sub_zero]
    linarith [mul_comm (P (y + r)) y, mul_comm (P (q + r)) q]
  exact hqb (claim_5_7_t H hr hqbr hb)

/-- **Footnote 33** (Tirole, p. 231). Total output `x + R(x)` along the reaction function is
nondecreasing (the reaction curve has slope `≥ −1`), so `q̄ᵢ ≤ q̄ⱼ` implies
`P[q̄ⱼ + R(q̄ⱼ)] ≤ P[q̄ᵢ + R(q̄ᵢ)]`. (Monotone comparative statics; no derivatives needed. The
strict version is `footnote_5_33_strict`.) -/
theorem footnote_5_33 (H : KSDemand D P) {x x' b b' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x')
    (hb : IsCournotBRc P 0 x b) (hb' : IsCournotBRc P 0 x' b') :
    x + b ≤ x' + b' ∧ P (x' + b') ≤ P (x + b) := by
  have key : x + b ≤ x' + b' := by
    by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le hxx with e | e
    · rw [← e] at hb' hlt
      have := claim_5_7_t H hx hb hb'
      linarith
    · have h1 := ks_br hb' (y := x + b - x') (by linarith [hb'.1])
      have h2 := ks_br hb (y := x' + b' - x) (by linarith [hb'.1])
      rw [show x + b - x' + x' = x + b by ring] at h1
      rw [show x' + b' - x + x = x' + b' by ring] at h2
      have hP := ks_P_anti H (by linarith [hb'.1]) hlt
      rw [add_comm b' x'] at h1
      rw [add_comm b x] at h2
      nlinarith [mul_lt_mul_of_pos_left hP (show 0 < x' - x by linarith)]
  exact ⟨key, ks_P_le H (by linarith [hb.1]) key⟩

/-- The first-order condition at an interior maximum of `y ↦ y(P(y + x) − c)`. -/
theorem ks_foc {P' : ℝ → ℝ} (hP' : ∀ Q, HasDerivAt P (P' Q) Q) {x b c : ℝ} (hb0 : 0 < b)
    (hmax : ∀ y, 0 ≤ y → y * (P (y + x) - c) ≤ b * (P (b + x) - c)) :
    P (b + x) - c + b * P' (b + x) = 0 := by
  have h1 : HasDerivAt (fun y => P (y + x)) (P' (b + x)) b := (hP' (b + x)).comp_add_const b x
  have hd : HasDerivAt (fun y => y * (P (y + x) - c))
      (1 * (P (b + x) - c) + b * P' (b + x)) b :=
    (hasDerivAt_id' b).mul (h1.sub_const c)
  have hloc : IsLocalMax (fun y => y * (P (y + x) - c)) b :=
    Filter.mem_of_superset (lt_mem_nhds hb0) fun y hy => hmax y (le_of_lt hy)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **Footnote 33**, strict form (Tirole, p. 231: "reaction curves ... have slope `> −1`, as can
easily be shown by differentiating the first-order conditions"). With `P` differentiable, if
`0 ≤ x < x'` and `P(x') > 0`, then `x + R(x) < x' + R(x')` and
`P[x' + R(x')] < P[x + R(x)]`. -/
theorem footnote_5_33_strict (H : KSDemand D P) {P' : ℝ → ℝ}
    (hP' : ∀ Q, HasDerivAt P (P' Q) Q) {x x' b b' : ℝ} (hx : 0 ≤ x) (hxx : x < x')
    (hpos : 0 < P x') (hb : IsCournotBRc P 0 x b) (hb' : IsCournotBRc P 0 x' b') :
    x + b < x' + b' ∧ P (x' + b') < P (x + b) := by
  have hle := (footnote_5_33 H hx hxx.le hb hb').1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hP' x').continuousAt.eventually (lt_mem_nhds hpos))
  have hy : 0 < P (x' + ε / 2) := hball (by
    rw [Real.dist_eq, show x' + ε / 2 - x' = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith)
  have hprof' : 0 < b' * P (b' + x') := by
    have := ks_br hb' (y := ε / 2) (by positivity)
    rw [add_comm (ε / 2) x'] at this
    have : 0 < ε / 2 * P (x' + ε / 2) := mul_pos (by positivity) hy
    linarith
  have hb'0 : 0 < b' := by
    rcases eq_or_lt_of_le hb'.1 with h | h
    · rw [← h, zero_mul] at hprof'; exact absurd hprof' (lt_irrefl 0)
    · exact h
  have hprof : 0 < b * P (b + x) := by
    have := ks_br hb (y := x' - x + ε / 2) (by linarith)
    rw [show x' - x + ε / 2 + x = x' + ε / 2 by ring] at this
    have : 0 < (x' - x + ε / 2) * P (x' + ε / 2) := mul_pos (by linarith) hy
    linarith
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le hb.1 with h | h
    · rw [← h, zero_mul] at hprof; exact absurd hprof (lt_irrefl 0)
    · exact h
  have key : x + b < x' + b' := by
    rcases eq_or_lt_of_le hle with e | e
    · exfalso
      have f1 := ks_foc hP' (x := x) (b := b) (c := 0) hb0 fun y hy => by
        have := ks_br hb hy
        rw [sub_zero, sub_zero]
        exact this
      have f2 := ks_foc hP' (x := x') (b := b') (c := 0) hb'0 fun y hy => by
        have := ks_br hb' hy
        rw [sub_zero, sub_zero]
        exact this
      rw [show b' + x' = b + x by linarith] at f2 hprof'
      have hd : (b - b') * P' (b + x) = 0 := by linarith
      have hP'0 : P' (b + x) = 0 := by
        rcases mul_eq_zero.1 hd with h | h
        · linarith
        · exact h
      rw [hP'0] at f1
      have : P (b + x) = 0 := by linarith
      rw [this, mul_zero] at hprof'
      exact lt_irrefl 0 hprof'
    · exact e
  exact ⟨key, ks_P_anti H (by linarith) key⟩

/-- **Footnote 34** (Tirole, p. 231). If `q̄ᵢ ≤ q̄ⱼ` and `R(q̄ⱼ) ≤ q̄ᵢ` (which Tirole obtains from
footnote 32), then `Δ ≡ Π^F(q̄ⱼ)q̄ⱼ − Π^F(q̄ᵢ)q̄ᵢ ≤ 0`, where `Π^F(x) = R(x)P(x + R(x))`.
(Proved without the integral: at total output `Q = q̄ⱼ + R(q̄ⱼ)`, the rival output `Q − q̄ᵢ` is
available to the follower of `q̄ᵢ`, and `q̄ᵢ(Q − q̄ᵢ) ≥ q̄ⱼ(Q − q̄ⱼ)`.) -/
theorem footnote_5_34 (H : KSDemand D P) {k K bk bK : ℝ} (hk : 0 ≤ k) (hkK : k ≤ K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) (hRK : bK ≤ k) :
    K * (bK * P (K + bK)) ≤ k * (bk * P (k + bk)) := by
  have hy : 0 ≤ K + bK - k := by linarith [hbK.1]
  have h1 := ks_br hbk hy
  rw [show K + bK - k + k = K + bK by ring, add_comm bk k] at h1
  rcases eq_or_lt_of_le hbK.1 with h0 | h0
  · rw [← h0, zero_mul, mul_zero]
    have := ks_br_nonneg hbk
    rw [add_comm] at this
    exact mul_nonneg hk this
  · have hP := (ks_br_pos_price H (by linarith) hbK h0).le
    rw [add_comm] at hP
    nlinarith [mul_le_mul_of_nonneg_left h1 hk,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hkK) (sub_nonneg.2 hRK)) hP]

/-- **Footnote 34**, strict form (Tirole, p. 231: `Δ < 0`): if `q̄ᵢ < q̄ⱼ`, `R(q̄ⱼ) < q̄ᵢ` and
`P(q̄ⱼ + R(q̄ⱼ)) > 0`, then `Π^F(q̄ⱼ)q̄ⱼ < Π^F(q̄ᵢ)q̄ᵢ`. -/
theorem footnote_5_34_strict {k K bk bK : ℝ} (hk : 0 ≤ k) (hkK : k < K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) (hRK : bK < k)
    (hP : 0 < P (K + bK)) : K * (bK * P (K + bK)) < k * (bk * P (k + bk)) := by
  have hy : 0 ≤ K + bK - k := by linarith [hbK.1]
  have h1 := ks_br hbk hy
  rw [show K + bK - k + k = K + bK by ring, add_comm bk k] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 hk,
    mul_pos (mul_pos (sub_pos.2 hkK) (sub_pos.2 hRK)) hP]

/-- The link between the two firms' profits at the lower end `p̲` of firm 1's support (from
`claim_5_7_z_step1`): if firm 1 has the larger capacity, `V₁q̄₂ ≤ V₂q̄₁`. -/
theorem ks_link (H : KSDemand D P) {k K b V1 V2 : ℝ} (hk : 0 ≤ k) (hkK : k ≤ K) (hb : 0 ≤ b)
    (hV2 : 0 ≤ V2) (h1 : V1 ≤ b * min K (D b))
    (h2 : ∀ p, 0 ≤ p → p < b → p * min k (D p) ≤ V2) : V1 * k ≤ V2 * K := by
  have hm0 : 0 ≤ min k (D b) := le_min hk (H.nonneg b)
  have hlow : b * min k (D b) ≤ V2 := by
    by_contra hlt
    push Not at hlt
    have hmpos : 0 < min k (D b) := by
      rcases eq_or_lt_of_le hm0 with e | e
      · rw [← e, mul_zero] at hlt; linarith
      · exact e
    have hVb : V2 / min k (D b) < b := by rw [div_lt_iff₀ hmpos]; linarith
    have hVm : 0 ≤ V2 / min k (D b) := div_nonneg hV2 hm0
    have hp0 : 0 ≤ (V2 / min k (D b) + b) / 2 := by linarith
    have hpb : (V2 / min k (D b) + b) / 2 < b := by linarith
    have h3 := h2 _ hp0 hpb
    have hmm : min k (D b) ≤ min k (D ((V2 / min k (D b) + b) / 2)) :=
      min_le_min le_rfl (ks_D_antitone H hpb.le)
    have h4 := (mul_le_mul_of_nonneg_left hmm hp0).trans h3
    have h5 : V2 / min k (D b) < (V2 / min k (D b) + b) / 2 := by linarith
    rw [div_lt_iff₀ hmpos] at h5
    linarith
  have hmin : min K (D b) * k ≤ min k (D b) * K := by
    rcases le_total (D b) k with h | h
    · rw [min_eq_right (h.trans hkK), min_eq_right h]
      exact mul_le_mul_of_nonneg_left hkK (H.nonneg b)
    · rw [min_eq_left h, mul_comm k K]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hk
  calc V1 * k ≤ b * min K (D b) * k := mul_le_mul_of_nonneg_right h1 hk
    _ = b * (min K (D b) * k) := by ring
    _ ≤ b * (min k (D b) * K) := mul_le_mul_of_nonneg_left hmin hb
    _ = b * min k (D b) * K := by ring
    _ ≤ V2 * K := mul_le_mul_of_nonneg_right hlow (hk.trans hkK)

/-- The upper half of Lemma 3, for any capacities: in any mixed-strategy equilibrium, a firm whose
capacity `q̄ᵢ` is at least its rival's `q̄ⱼ > 0` earns at most its follower profit
`Π^F(q̄ⱼ) = R(q̄ⱼ)P(q̄ⱼ + R(q̄ⱼ))`. -/
theorem ks_lemma3_le (H : KSDemand D P) {k K bk bK V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D K k σ1 σ2 V1 V2) (hk : 0 < k) (hkK : k ≤ K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) : V1 ≤ bk * P (k + bk) := by
  have hK : 0 ≤ K := by linarith
  by_contra hV
  push Not at hV
  have h1 : ∀ p, p * min K (max (D p - k) 0) ≤ bk * P (k + bk) := fun p => by
    have := ks_res_le_br H hk.le hbk hK p
    rwa [add_comm bk k] at this
  have hF : 0 ≤ bk * P (k + bk) := by
    have := ks_br_nonneg hbk
    rwa [add_comm] at this
  obtain ⟨b, hb0, hb1, hb2⟩ := claim_5_7_z_step1 H E hK hk.le (by linarith)
  have hV2 : 0 ≤ V2 := by
    have := E.1
    have := E.2.2.2.2.1 0
    rwa [ks_pay_zero] at this
  have hlink := ks_link H hk.le hkK hb0 hV2 hb1 hb2
  rcases le_total k bK with hc | hc
  · have h2 : ∀ p, p * min k (max (D p - K) 0) ≤ k * P (k + K) := fun p =>
      ks_res_le H hK hbK hk.le le_rfl hc p
    have hV2' := eq_5_16 H E hK hk.le h1 h2 hV
    have hKk : K * P (K + k) ≤ bk * P (bk + k) := ks_br hbk hK
    rw [add_comm bk k, add_comm K k] at hKk
    have : V1 * k ≤ K * P (k + K) * k := by
      nlinarith [mul_le_mul_of_nonneg_right hV2' hK]
    have := le_of_mul_le_mul_right this hk
    linarith
  · have h2 : ∀ p, p * min k (max (D p - K) 0) ≤ bK * P (bK + K) := fun p =>
      ks_res_le_br H hK hbK hk.le p
    have hV2' := eq_5_16 H E hK hk.le h1 h2 hV
    have h34 := footnote_5_34 H hk.le hkK hbk hbK hc
    rw [add_comm bK K] at hV2'
    have : V1 * k ≤ bk * P (k + bk) * k := by
      nlinarith [mul_le_mul_of_nonneg_right hV2' hK]
    have := le_of_mul_le_mul_right this hk
    linarith

/-- **Lemma 3** (Tirole, §5.7.2.1, p. 230). In the mixed-strategy region (`q̄ᵢ > R(q̄ⱼ)` for at
least one firm), in any (mixed-strategy) equilibrium of the price game the firm with the highest
capacity (here firm 1, capacity `q̄₁ = K ≥ q̄₂ = k > 0`) earns exactly its Stackelberg follower
profit `Π¹ = Π^F(q̄₂) = R(q̄₂)P(q̄₂ + R(q̄₂))`. -/
theorem claim_5_7_z (H : KSDemand D P) {k K bk bK V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D K k σ1 σ2 V1 V2) (hk : 0 < k) (hkK : k ≤ K)
    (hbk : IsCournotBRc P 0 k bk) (hbK : IsCournotBRc P 0 K bK) (hmix : bk < K ∨ bK < k) :
    V1 = bk * P (k + bk) := by
  have hbkK : bk ≤ K := by
    rcases hmix with h | h
    · exact h.le
    · have := (footnote_5_33 H hk.le hkK hbk hbK).1
      linarith
  exact le_antisymm (ks_lemma3_le H E hk hkK hbk hbK) (eq_5_17 H E (by linarith) hk.le hbk hbkK)

/-- In the pure-strategy region no (mixed) equilibrium pays firm 1 more than `q̄₁P(q̄₁ + q̄₂)`. -/
theorem ks_pure_region_le (H : KSDemand D P) {q1 q2 b1 b2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hqb2 : q2 ≤ b2) : V1 ≤ q1 * P (q1 + q2) := by
  have hpos : 0 < P (q1 + q2) := by
    have := ks_br_pos_price H hq2.le hb1 (by linarith)
    have := ks_P_le H (by linarith) (show q1 + q2 ≤ b1 + q2 by linarith)
    linarith
  have hDps : D (P (q1 + q2)) = q1 + q2 := H.inv _ (by linarith)
  by_contra hV
  push Not at hV
  have h1 : ∀ p, p * min q1 (max (D p - q2) 0) ≤ q1 * P (q1 + q2) := fun p =>
    ks_res_le H hq2.le hb1 hq1.le le_rfl hqb1 p
  have h2 : ∀ p, p * min q2 (max (D p - q1) 0) ≤ q2 * P (q1 + q2) := fun p => by
    have := ks_res_le H hq1.le hb2 hq2.le le_rfl hqb2 p
    rwa [add_comm q2 q1] at this
  have hV2 := eq_5_16 H E hq1.le hq2.le h1 h2 hV
  have hV1 : 0 < V1 := by have := mul_pos hq1 hpos; linarith
  obtain ⟨b, hb0, hbo1, hbo2⟩ := claim_5_7_z_step1 H E hq1.le hq2.le hV1
  have hbps : P (q1 + q2) < b := by
    by_contra h
    push Not at h
    have : b * min q1 (D b) ≤ P (q1 + q2) * q1 :=
      mul_le_mul h (min_le_left _ _) (le_min hq1.le (H.nonneg b)) hpos.le
    linarith
  have hgt : q2 < D (P (q1 + q2)) := by rw [hDps]; linarith
  have hev : ∀ᶠ p in 𝓝[>] P (q1 + q2), q2 < D p ∧ p < b :=
    nhdsWithin_le_nhds ((H.cont.continuousAt.eventually (lt_mem_nhds hgt)).and
      (Iio_mem_nhds hbps))
  obtain ⟨p, ⟨hDp, hpb⟩, hpp⟩ := (hev.and self_mem_nhdsWithin).exists
  have hpp' : P (q1 + q2) < p := hpp
  have := hbo2 p (by linarith) hpb
  rw [min_eq_left hDp.le] at this
  nlinarith [mul_lt_mul_of_pos_right hpp' hq2]

/-- **Claim** (Tirole, §5.7.2.1, p. 230), for mixed strategies: in the pure-strategy region
(positive capacities under both reaction curves) every equilibrium of the price game, pure or
mixed, pays `Πⁱ = q̄ᵢP(q̄₁ + q̄₂)`: the reduced-form profits have the exact Cournot form. -/
theorem claim_5_7_x_mixed (H : KSDemand D P) {q1 q2 b1 b2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ}
    (E : IsKSMixedEqm D q1 q2 σ1 σ2 V1 V2) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hb1 : IsCournotBRc P 0 q2 b1) (hqb1 : q1 ≤ b1) (hb2 : IsCournotBRc P 0 q1 b2)
    (hqb2 : q2 ≤ b2) : V1 = q1 * P (q1 + q2) ∧ V2 = q2 * P (q1 + q2) := by
  have hpos : 0 < P (q1 + q2) := by
    have := ks_br_pos_price H hq2.le hb1 (by linarith)
    have := ks_P_le H (by linarith) (show q1 + q2 ≤ b1 + q2 by linarith)
    linarith
  have hDps : D (P (q1 + q2)) = q1 + q2 := H.inv _ (by linarith)
  have := E.1
  have := E.2.1
  have lo1 : q1 * P (q1 + q2) ≤ V1 := by
    have hres := ks_es_ge_res σ2 (D := D) (p := P (q1 + q2)) hq1.le hq2.le (H.nonneg _)
    rw [hDps, show q1 + q2 - q2 = q1 by ring, max_eq_left hq1.le, min_self] at hres
    have := E.2.2.1 (P (q1 + q2))
    unfold ksPay at this
    nlinarith [mul_le_mul_of_nonneg_left hres hpos.le]
  have lo2 : q2 * P (q1 + q2) ≤ V2 := by
    have hres := ks_es_ge_res σ1 (D := D) (p := P (q1 + q2)) hq2.le hq1.le (H.nonneg _)
    rw [hDps, show q1 + q2 - q1 = q2 by ring, max_eq_left hq2.le, min_self] at hres
    have := E.2.2.2.2.1 (P (q1 + q2))
    unfold ksPay at this
    nlinarith [mul_le_mul_of_nonneg_left hres hpos.le]
  have up2 := ks_pure_region_le H E.symm hq2 hq1 hb2 hqb2 hb1 hqb1
  rw [add_comm q2 q1] at up2
  exact ⟨le_antisymm (ks_pure_region_le H E hq1 hq2 hb1 hqb1 hb2 hqb2) lo1,
    le_antisymm up2 lo2⟩

/-! ### §5.7.2.2 Choice of capacities (pp. 231-232) -/

/-- **Figure 5.13** (Tirole, p. 232). Let `q**` maximise `q[P(q + q**) − c₀]` (Cournot capacities
with installation cost `c₀ > 0`), and `R` the second-period reaction function (capacity cost
sunk). Then `R(q**) ≥ q**` (the reaction curves move out once the capacity cost is sunk), and
`q** ≤ q*` for any Cournot capacity `q* = R(q*)` with cost sunk. -/
theorem figure_5_13 (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 ≤ qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    qs ≤ R qs ∧ ∀ qc, 0 ≤ qc → R qc = qc → qs ≤ qc := by
  have h1 : qs ≤ R qs := by
    by_contra h
    push Not at h
    have e1 := ks_br (hR qs hqs0) hqs0
    have e2 := hqs (R qs) (hR qs hqs0).1
    nlinarith [mul_pos hc0 (sub_pos.2 h)]
  refine ⟨h1, fun qc hqc hfix => ?_⟩
  by_contra h
  push Not at h
  have := claim_5_7_t_anti H hqc h.le (hR qc hqc) (hR qs hqs0)
  linarith

/-- **Claim** (Tirole, §5.7.2.2, p. 231): `R(q**) > q**` (strictly), when `P` is
differentiable. -/
theorem claim_5_7_aa (H : KSDemand D P) {P' : ℝ → ℝ} (hP' : ∀ Q, HasDerivAt P (P' Q) Q)
    {R : ℝ → ℝ} (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0)
    (hqs0 : 0 < qs) (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    qs < R qs := by
  rcases eq_or_lt_of_le (figure_5_13 H hR hc0 hqs0.le hqs).1 with e | e
  · exfalso
    have f1 := ks_foc hP' (x := qs) (b := qs) (c := 0) hqs0 fun y hy => by
      have := ks_br (hR qs hqs0.le) hy
      rw [← e] at this
      rw [sub_zero, sub_zero]
      exact this
    have f2 := ks_foc hP' (x := qs) (b := qs) (c := c0) hqs0 hqs
    linarith
  · exact e

/-- **Claim** (Tirole, §5.7.2.2, pp. 231-232: the Kreps–Scheinkman result). Let capacities be
installed at unit cost `c₀ > 0` before the price game (`c = 0`), and let `q**` maximise
`q[P(q + q**) − c₀]` (the Cournot capacities). Then
* `(P(2q**), P(2q**))` is an equilibrium of the price game at `(q**, q**)`;
* every equilibrium (pure or mixed) of that price game pays each firm `q**P(2q**)`;
* after any capacity `q ≥ 0` of firm `j` (rival `q**`), every equilibrium (pure or mixed) of the
  price game pays `j` at most `q**[P(2q**) − c₀]` net of its capacity cost: for
  `q ≤ R(q**)` the reduced form is Cournot (`claim_5_7_x_mixed`), for `q > R(q**)` firm `j` has
  the larger capacity and earns `Π^F(q**)` gross (Lemma 3), at most
  `R(q**)[P(R(q**) + q**) − c₀] ≤ q**[P(2q**) − c₀]` net.
So the Cournot outcome is the outcome of the two-stage game (`claim_5_7_ac`), with second-stage
price `P(2q**)`. -/
theorem claim_5_7_ab (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    IsCapNE D 0 qs qs (P (qs + qs)) (P (qs + qs)) ∧
      (∀ σ1 σ2 V1 V2, IsKSMixedEqm D qs qs σ1 σ2 V1 V2 →
        V1 = qs * P (qs + qs) ∧ V2 = qs * P (qs + qs)) ∧
      ∀ q, 0 ≤ q → ∀ σ1 σ2 V1 V2, IsKSMixedEqm D q qs σ1 σ2 V1 V2 →
        V1 - c0 * q ≤ qs * P (qs + qs) - c0 * qs := by
  have hb := hR qs hqs0.le
  have hRqs := (figure_5_13 H hR hc0 hqs0.le hqs).1
  refine ⟨claim_5_7_w H hqs0.le hqs0.le (by linarith) hb hRqs hb hRqs,
    fun σ1 σ2 V1 V2 E => claim_5_7_x_mixed H E hqs0 hqs0 hb hRqs hb hRqs,
    fun q hq σ1 σ2 V1 V2 E => ?_⟩
  rcases eq_or_lt_of_le hq with h0 | h0
  · have hV : V1 = 0 := by
      have := E.1
      have := E.2.1
      obtain ⟨p, hp⟩ := E.2.2.2.1.exists
      have hES := ks_es_le_cap σ2 (D := D) (p := p) hq hqs0.le (H.nonneg p)
      have hES0 := ks_es_nonneg σ2 (D := D) (p := p) hq hqs0.le (H.nonneg p)
      rw [← h0] at hES hES0
      have : ksExpSales D 0 qs σ2 p = 0 := le_antisymm (hES.trans (min_le_left _ _)) hES0
      rw [← hp]
      unfold ksPay
      rw [← h0, this, mul_zero]
    have := hqs 0 le_rfl
    rw [hV, ← h0]
    linarith
  · rcases le_or_gt q (R qs) with hc | hc
    · have hb' := hR q hq
      have hRR : qs ≤ R (R qs) := by
        have := (footnote_5_33 H hqs0.le hRqs hb (hR (R qs) (by linarith))).1
        linarith
      have hqsRq : qs ≤ R q :=
        hRR.trans (claim_5_7_t_anti H hq hc hb' (hR (R qs) (by linarith)))
      have hV := (claim_5_7_x_mixed H E h0 hqs0 hb hc hb' hqsRq).1
      have h2 := hqs q hq
      rw [hV]
      linarith
    · have hle := ks_lemma3_le H E hqs0 (by linarith) hb (hR q hq)
      have h2 := hqs (R qs) hb.1
      rw [add_comm (R qs) qs] at h2
      nlinarith [mul_lt_mul_of_pos_left hc hc0]

/-- **The Kreps–Scheinkman theorem** (Tirole, §5.7.2.2, pp. 231-232; cited in §5.3, p. 216:
with concave demand and efficient rationing the two-stage capacity-then-price game has the
Cournot outcome). Alias of `claim_5_7_ab`. -/
theorem kreps_scheinkman (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) :
    IsCapNE D 0 qs qs (P (qs + qs)) (P (qs + qs)) ∧
      (∀ σ1 σ2 V1 V2, IsKSMixedEqm D qs qs σ1 σ2 V1 V2 →
        V1 = qs * P (qs + qs) ∧ V2 = qs * P (qs + qs)) ∧
      ∀ q, 0 ≤ q → ∀ σ1 σ2 V1 V2, IsKSMixedEqm D q qs σ1 σ2 V1 V2 →
        V1 - c0 * q ≤ qs * P (qs + qs) - c0 * qs :=
  claim_5_7_ab H hR hc0 hqs0 hqs

/-- **Correction** (Tirole, §5.7.2.2, p. 232). Tirole writes that a firm deviating to
`q > R(q**)` "gets exactly `Π^F(q**) = R(q**){P[R(q**) + q**] − c₀}`". By Lemma 3 its gross
profit is exactly `Π^F(q**) = R(q**)P(q** + R(q**))`, so its net profit
`Π^F(q**) − c₀q` is strictly less than the printed `R(q**){P[R(q**) + q**] − c₀}`: "exactly"
should read "at most". -/
theorem claim_5_7_ab_printed (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0)) {q V1 V2 : ℝ}
    {σ1 σ2 : Measure ℝ} (hq : R qs < q) (E : IsKSMixedEqm D q qs σ1 σ2 V1 V2) :
    V1 = R qs * P (qs + R qs) ∧ V1 - c0 * q < R qs * (P (R qs + qs) - c0) := by
  have hRqs := (figure_5_13 H hR hc0 hqs0.le hqs).1
  have hV := claim_5_7_z H E hqs0 (by linarith) (hR qs hqs0.le) (hR q (by linarith))
    (Or.inl hq)
  refine ⟨hV, ?_⟩
  rw [hV, add_comm qs (R qs)]
  nlinarith [mul_lt_mul_of_pos_left hq hc0]

/-- **Claim** (Tirole, §5.7.2.2, p. 232: "the Cournot equilibrium with cost `c₀` is the
equilibrium in the first-stage capacity game"). For every selection of price-game equilibria
(pure or mixed) after every pair of capacities, the Cournot capacities `(q**, q**)` form a Nash
equilibrium of the reduced capacity game with payoffs `Vᵢ − c₀q̄ᵢ` (by backward induction,
`claim_introII_b`, a subgame-perfect equilibrium). Existence of a price equilibrium in every
subgame (Dasgupta–Maskin) is cited by Tirole and not formalised. -/
theorem claim_5_7_ac (H : KSDemand D P) {R : ℝ → ℝ}
    (hR : ∀ x, 0 ≤ x → IsCournotBRc P 0 x (R x)) {c0 qs : ℝ} (hc0 : 0 < c0) (hqs0 : 0 < qs)
    (hqs : ∀ q, 0 ≤ q → q * (P (q + qs) - c0) ≤ qs * (P (qs + qs) - c0))
    (sel : ℝ → ℝ → Measure ℝ × Measure ℝ × ℝ × ℝ)
    (hsel : ∀ q1 q2, 0 ≤ q1 → 0 ≤ q2 → IsKSMixedEqm D q1 q2 (sel q1 q2).1 (sel q1 q2).2.1
      (sel q1 q2).2.2.1 (sel q1 q2).2.2.2) :
    IsNashPair (fun x y : {q : ℝ // 0 ≤ q} => (sel x.1 y.1).2.2.1 - c0 * x.1)
      (fun y x : {q : ℝ // 0 ≤ q} => (sel x.1 y.1).2.2.2 - c0 * y.1) ⟨qs, hqs0.le⟩
      ⟨qs, hqs0.le⟩ := by
  obtain ⟨-, hon, hdev⟩ := claim_5_7_ab H hR hc0 hqs0 hqs
  have e := hon _ _ _ _ (hsel qs qs hqs0.le hqs0.le)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have := hdev x.1 x.2 _ _ _ _ (hsel x.1 qs x.2 hqs0.le)
    dsimp only
    rw [e.1]
    linarith
  · have := hdev y.1 y.2 _ _ _ _ (hsel qs y.1 hqs0.le y.2).symm
    dsimp only
    rw [e.2]
    linarith

/-! ### A mixed-strategy equilibrium in the linear example (Lemma 3 is not vacuous) -/

/-- The equilibrium price distribution of the linear example with `q̄₁ = q̄₂ = 1/2`:
`F(p) = (8p − 1)/(16p²)` on `[1/8, 1/4]`, `0` below and `1` above. -/
noncomputable def ksMixCdf (p : ℝ) : ℝ :=
  (8 * max (1 / 8) (min p (1 / 4)) - 1) / (16 * max (1 / 8) (min p (1 / 4)) ^ 2)

theorem ksMixCdf_clamp (p : ℝ) :
    1 / 8 ≤ max (1 / 8 : ℝ) (min p (1 / 4)) ∧ max (1 / 8 : ℝ) (min p (1 / 4)) ≤ 1 / 4 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem ksMixCdf_cont : Continuous ksMixCdf := by
  have hc : Continuous fun p : ℝ => max (1 / 8 : ℝ) (min p (1 / 4)) :=
    continuous_const.max (continuous_id.min continuous_const)
  refine ((continuous_const.mul hc).sub continuous_const).div
    (continuous_const.mul (hc.pow 2)) fun p => ?_
  have := (ksMixCdf_clamp p).1
  positivity

theorem ksMixCdf_mono : Monotone ksMixCdf := by
  intro p p' h
  obtain ⟨h1, h2⟩ := ksMixCdf_clamp p
  obtain ⟨h1', h2'⟩ := ksMixCdf_clamp p'
  have hm : max (1 / 8 : ℝ) (min p (1 / 4)) ≤ max (1 / 8) (min p' (1 / 4)) :=
    max_le_max le_rfl (min_le_min h le_rfl)
  unfold ksMixCdf
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hxy : 0 ≤ max (1 / 8 : ℝ) (min p (1 / 4)) + max (1 / 8 : ℝ) (min p' (1 / 4)) -
      8 * max (1 / 8 : ℝ) (min p (1 / 4)) * max (1 / 8 : ℝ) (min p' (1 / 4)) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ max (1 / 8 : ℝ) (min p (1 / 4)) by linarith)
      (show 0 ≤ 2 - 8 * max (1 / 8 : ℝ) (min p' (1 / 4)) by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) hxy]

theorem ksMixCdf_of_le {p : ℝ} (h : p ≤ 1 / 8) : ksMixCdf p = 0 := by
  unfold ksMixCdf
  rw [max_eq_left ((min_le_left _ _).trans h)]
  norm_num

theorem ksMixCdf_of_ge {p : ℝ} (h : 1 / 4 ≤ p) : ksMixCdf p = 1 := by
  unfold ksMixCdf
  rw [min_eq_right h, max_eq_right (by norm_num)]
  norm_num

theorem ksMixCdf_mid {p : ℝ} (h1 : 1 / 8 ≤ p) (h2 : p ≤ 1 / 4) :
    ksMixCdf p = (8 * p - 1) / (16 * p ^ 2) := by
  unfold ksMixCdf
  rw [min_eq_left h2, max_eq_right h1]

/-- `F` as a Stieltjes function. -/
noncomputable def ksMixF : StieltjesFunction ℝ :=
  ⟨ksMixCdf, ksMixCdf_mono, fun _ => ksMixCdf_cont.continuousWithinAt⟩

theorem ksMixF_bot : Tendsto ksMixF atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (1 / 8 : ℝ)] with p hp
  exact (ksMixCdf_of_le hp).symm

theorem ksMixF_top : Tendsto ksMixF atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / 4 : ℝ)] with p hp
  exact (ksMixCdf_of_ge hp).symm

/-- The mixed strategy: the price distribution with cdf `F`. -/
noncomputable def ksMixMeasure : Measure ℝ := ksMixF.measure

theorem ksMix_prob : IsProbabilityMeasure ksMixMeasure :=
  ksMixF.isProbabilityMeasure ksMixF_bot ksMixF_top

theorem ksMix_Ioi (p : ℝ) : ksMixMeasure.real (Set.Ioi p) = 1 - ksMixCdf p := by
  have hle : ksMixCdf p ≤ 1 :=
    (ksMixCdf_mono (le_max_left p (1 / 4))).trans (ksMixCdf_of_ge (le_max_right _ _)).le
  have e : ksMixMeasure (Set.Ioi p) = ENNReal.ofReal (1 - ksMixCdf p) :=
    ksMixF.measure_Ioi ksMixF_top p
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith)]

theorem ksMix_single_null (p : ℝ) : ksMixMeasure {p} = 0 := by
  have hl : Function.leftLim ksMixF p = ksMixF p :=
    leftLim_eq_of_tendsto ((ksMixCdf_cont.tendsto p).mono_left nhdsWithin_le_nhds)
  change ksMixF.measure {p} = 0
  rw [ksMixF.measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

theorem ksMix_Iio (p : ℝ) : ksMixMeasure.real (Set.Iio p) = ksMixCdf p := by
  have := ksMix_prob
  have hs := ks_real_sum ksMixMeasure p
  rw [ksMix_Ioi, measureReal_def, ksMix_single_null, ENNReal.toReal_zero] at hs
  linarith

theorem ksMix_pay (p : ℝ) : ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p =
    p * ((1 - ksMixCdf p) * min (1 / 2) (capDemandEx p) +
      ksMixCdf p * min (1 / 2) (max (capDemandEx p - 1 / 2) 0)) := by
  unfold ksPay ksExpSales
  rw [ksMix_Ioi, ksMix_Iio, measureReal_def, ksMix_single_null, ENNReal.toReal_zero]
  ring

theorem ksMix_pay_mid {p : ℝ} (h1 : 1 / 8 ≤ p) (h2 : p ≤ 1 / 4) :
    ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p = 1 / 16 := by
  rw [ksMix_pay, ksMixCdf_mid h1 h2, ce_D_of_le (by linarith), min_eq_left (by linarith),
    max_eq_left (by linarith), min_eq_right (by linarith)]
  have hp : p ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

theorem ksMix_pay_le (p : ℝ) : ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p ≤ 1 / 16 := by
  rcases le_total p (1 / 8) with h | h
  · rw [ksMix_pay, ksMixCdf_of_le h, ce_D_of_le (by linarith), min_eq_left (by linarith)]
    nlinarith
  · rcases le_total p (1 / 4) with h' | h'
    · exact (ksMix_pay_mid h h').le
    · rw [ksMix_pay, ksMixCdf_of_ge h']
      rcases le_or_gt (capDemandEx p - 1 / 2) 0 with hD | hD
      · rw [max_eq_right hD, min_eq_right (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
        nlinarith
      · have hDp : capDemandEx p = 1 - p := by
          unfold capDemandEx at hD ⊢
          rcases le_total 0 (1 - p) with h0 | h0
          · rw [max_eq_right h0]
          · rw [max_eq_left h0] at hD
            linarith
        rw [max_eq_left hD.le, hDp, min_eq_right (show 1 - p - 1 / 2 ≤ (1 : ℝ) / 2 by linarith)]
        nlinarith [sq_nonneg (p - 1 / 4)]

/-- **Lemma 3 is not vacuous** (Tirole, p. 230): a genuinely mixed equilibrium in the
mixed-strategy region. With `D(p) = max{0, 1 − p}` and `q̄₁ = q̄₂ = 1/2 > R(1/2) = 1/4`, both
firms drawing their prices from `F(p) = (8p − 1)/(16p²)` on `[1/8, 1/4]` (no atoms) is an
equilibrium of the price game; each earns `1/16 = Π^F(1/2) = R(1/2)P(1/2 + R(1/2))`, as
Lemma 3 (`claim_5_7_z`) requires. -/
theorem claim_5_7_z_instance :
    IsKSMixedEqm capDemandEx (1 / 2) (1 / 2) ksMixMeasure ksMixMeasure (1 / 16) (1 / 16) ∧
      IsCournotBRc (fun Q => 1 - Q) 0 (1 / 2) (1 / 4) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (1 / 4 : ℝ) * (1 - (1 / 2 + 1 / 4)) = 1 / 16 ∧ ∀ p, ksMixMeasure {p} = 0 := by
  have hP := ksMix_prob
  have hnull : ksMixMeasure (Set.Iio (1 / 8) ∪ Set.Ioi (1 / 4)) = 0 := by
    refine measure_union_null ((measureReal_eq_zero_iff).1 ?_) ((measureReal_eq_zero_iff).1 ?_)
    · rw [ksMix_Iio, ksMixCdf_of_le le_rfl]
    · rw [ksMix_Ioi, ksMixCdf_of_ge le_rfl, sub_self]
  have hae : ∀ᵐ p ∂ksMixMeasure, ksPay capDemandEx (1 / 2) (1 / 2) ksMixMeasure p = 1 / 16 := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) hnull
    by_contra hc
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hc
    exact hp (ksMix_pay_mid hc.1 hc.2)
  refine ⟨⟨hP, hP, ksMix_pay_le, hae, ksMix_pay_le, hae⟩, ⟨by norm_num, fun y _ => ?_⟩,
    by norm_num, by norm_num, ksMix_single_null⟩
  change (1 - (y + 1 / 2) - 0) * y ≤ (1 - (1 / 4 + 1 / 2) - 0) * (1 / 4)
  nlinarith [sq_nonneg (y - 1 / 4)]

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The rationing rule, the timing, and the simultaneous quantity–price game

Tirole, *The Theory of Industrial Organization*, §5.7.2.3-§5.7.2.5, pp. 232-234, and the Answer
to Exercise 5.9 (p. 236).

* §5.7.2.3 (Davidson–Deneckere). `claim_5_7_ad`: firm 2's Cournot first-order condition
  `P'(2q**)q** + P(2q**) − c − c₀ = 0`. `claim_5_7_ae`: with capacity sunk, firm 2's profit
  `(p − c)D(p|p**)` has right derivative `A = D(p**|p**) + (p** − c)D'(p**|p**)` at `p**`.
  `claim_5_7_af`: efficient rationing yields the lowest residual demand (any allocation of
  firm 1's units leaves at least `D(p₂) − q₁` willing buyers). `claim_5_7_ag`: a residual demand
  above the efficient one has right slope `≥ D'(p**)`, so `D'(p**|p**) > D'(p**)` is "slightly
  stronger". `claim_5_7_ah`: `D'(p**) = 1/P'(2q**)`. `claim_5_7_ai`: `A > c₀/P'(2q**)`.
  `claim_5_7_aj`: with `c₀ = 0`, `A > 0` and firm 2 strictly gains by raising its price above
  `p**`: the Cournot outcome is not an equilibrium of the two-stage game. `claim_5_7_ak`: the
  general condition `A > 0 ⟺ (p** − c)(D'(p**|p**) − 1/P') > −c₀/P'`. `dd_instance`: linear
  demand with proportional rationing satisfies every hypothesis.
* §5.7.2.4 (Gertner). The simultaneous quantity–price game (`gSales`, `gProfit`, `IsGertnerNE`)
  for any rationing rule in the class `GertnerRule` (residual demand between the efficient one
  and the demand left unserved at the lower price; ties split without exceeding demand), which
  contains efficient (`gertnerRule_eff`) and proportional (`gertnerRule_prop`) rationing.
  `claim_5_7_al`: no pure-strategy equilibrium when `c > 0`; `claim_5_7_al_c_zero`: with
  `c = 0` there is one (Tirole's "the firms would lose money" needs `c > 0`).
  `claim_5_7_am`: in the equilibrium of Exercise 5.9 the expected price exceeds `c`;
  `claim_5_7_an`: the lower-price firm earns a positive profit, the higher-price one a negative
  profit.
* Exercise 5.9. Mixed strategies in which each firm draws its price from `μᵢ` and produces
  `D(p)` at price `p` (`IsGertnerMixedEqm`). `exercise_5_9_i`: in every such equilibrium both
  firms earn zero (for every rule in `GertnerRule`); `exercise_5_9_ii`: if the rival produces to
  meet demand at its price and has no atom at `p`, producing `D(p)` (or `0`) is optimal at `p`;
  `exercise_5_9_iii`: `F(p) = 1 − c/p` on `[c, p̄)`, `F(p̄) = 1` (`gtMeasure`) is a symmetric
  equilibrium, and `exercise_5_9_iii_rationing`: payoffs against it do not depend on the
  rationing rule.

Departures: the two-stage claim of §5.7.2.3 is proved as "firm 2 has a profitable price
deviation at the Cournot capacities and prices"; the no-pure-equilibrium claim needs `c > 0`
(counterexample at `c = 0`); Exercise 5.9 is proved for strategies that produce `D(p)` at the
price charged (the class of parts (ii)-(iii)), against all pure deviations `(q, p)`; the
equilibrium of (iii) has an atom `c/p̄` at `p̄`, so it is not "continuous" as (ii) supposes.
Gertner's uniqueness of the mixed equilibrium and footnote 36 (decreasing returns) are cited.
-/

namespace TIO.ShortRunPriceCompetition

open MeasureTheory Filter Topology

/-! ### §5.7.2.3 Discussion of the rationing rule (pp. 232-233) -/

/-- **Claim** (Tirole, §5.7.2.3, p. 232), firm 2's Cournot first-order condition. If `q** > 0`
maximises `q[P(q + q**) − c − c₀]` over `q ≥ 0` and `P` has derivative `P'` at `2q**`, then
`P'(q₁ + q₂)q₂ + P(q₁ + q₂) − c − c₀ = 0` at `q₁ = q₂ = q**`. -/
theorem claim_5_7_ad {P : ℝ → ℝ} {P' c c₀ qs : ℝ} (hqs : 0 < qs)
    (hmax : ∀ q, 0 ≤ q → q * (P (q + qs) - c - c₀) ≤ qs * (P (qs + qs) - c - c₀))
    (hP : HasDerivAt P P' (qs + qs)) : P' * qs + P (qs + qs) - c - c₀ = 0 := by
  have hd : HasDerivAt (fun q => q * (P (q + qs) - c - c₀))
      (1 * (P (qs + qs) - c - c₀) + qs * P') qs :=
    (hasDerivAt_id qs).mul (((HasDerivAt.comp_add_const qs qs hP).sub_const c).sub_const c₀)
  have hloc : IsLocalMax (fun q => q * (P (q + qs) - c - c₀)) qs :=
    Filter.eventually_of_mem (Ici_mem_nhds hqs) fun q hq => hmax q hq
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Tirole's `A = D(p**|p**) + (p** − c)D'(p**|p**)` (p. 232), for a residual demand `R` with
right derivative `R'` at `p**`. -/
def ddA (R : ℝ → ℝ) (ps c R' : ℝ) : ℝ := R ps + (ps - c) * R'

/-- **Claim** (Tirole, §5.7.2.3, p. 232). With the capacity cost sunk, firm 2's profit from a
price `p ≥ p**` (residual demand `R(p) = D(p|p**)`) is `(p − c)R(p)`; its right derivative at
`p**` is `A`: the increase in profit from a slight price increase is proportional to `A`. -/
theorem claim_5_7_ae {R : ℝ → ℝ} {R' ps c : ℝ} (hR : HasDerivWithinAt R R' (Set.Ici ps) ps) :
    HasDerivWithinAt (fun p => (p - c) * R p) (ddA R ps c R') (Set.Ici ps) ps := by
  have h : HasDerivWithinAt (fun p => (p - c) * R p) (1 * R ps + (ps - c) * R') (Set.Ici ps)
      ps := (((hasDerivAt_id' ps).sub_const c).hasDerivWithinAt).mul hR
  convert h using 1
  unfold ddA
  ring

/-- **Claim** (Tirole, §5.7.2.3, p. 232): "efficient rationing yields the lowest residual-demand
curve". With unit-demand consumers (valuations `v`), whichever set `A` of consumers firm 1
serves, the unserved consumers willing to pay `p₂` number at least `max{D(p₂) − q̄₁, 0}`
(`q̄₁ = #A`), with equality for the efficient allocation (`claim_5_3_b_resid`); proportional
rationing is also above it (`claim_5_3_e`). -/
theorem claim_5_7_af {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (A : Finset ι)
    (p₂ : ℝ) :
    effResid (unitDemand v) A.card p₂ ≤
      (((Finset.univ.filter fun k => p₂ ≤ v k) \ A).card : ℝ) := by
  unfold effResid unitDemand
  have h := Finset.le_card_sdiff A (Finset.univ.filter fun k => p₂ ≤ v k)
  have h' : ((((Finset.univ.filter fun k => p₂ ≤ v k).card - A.card : ℕ)) : ℝ) ≤
      (((Finset.univ.filter fun k => p₂ ≤ v k) \ A).card : ℝ) := by exact_mod_cast h
  rw [rr_natCast_sub] at h'
  exact h'

/-- **Claim** (Tirole, §5.7.2.3, p. 232). If the residual demand exceeds the efficient-rationing
one just above `p**` (`D(p₂|p**) > D(p₂) − q**`) and the two agree at `p**`, the right slope of
the residual demand is at least `D'(p**)`: so the assumption `D'(p**|p**) > D'(p**)` is only
"slightly stronger". -/
theorem claim_5_7_ag {R D : ℝ → ℝ} {R' D' ps qs : ℝ}
    (hR : HasDerivWithinAt R R' (Set.Ici ps) ps) (hD : HasDerivAt D D' ps)
    (h0 : R ps = D ps - qs) (habove : ∀ᶠ p in 𝓝[>] ps, D p - qs < R p) : D' ≤ R' := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
    (hR.mono Set.Ioi_subset_Ici_self)
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
    (hD.hasDerivWithinAt (s := Set.Ioi ps))
  refine le_of_tendsto_of_tendsto h2 h1 ?_
  filter_upwards [habove, self_mem_nhdsWithin] with p hp hpp
  have hpp : ps < p := hpp
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **Claim** (Tirole, §5.7.2.3, p. 232): `D'(p**) = 1/P'(2q**)`. If `D(P(Q)) = Q` near
`Q = 2q**`, `P` has derivative `P'` at `2q**` and `D` has derivative `D'` at `P(2q**)`, then
`D' = 1/P'`. -/
theorem claim_5_7_ah {P D : ℝ → ℝ} {P' D' Q : ℝ} (hP : HasDerivAt P P' Q)
    (hD : HasDerivAt D D' (P Q)) (hinv : ∀ᶠ x in 𝓝 Q, D (P x) = x) : D' = 1 / P' := by
  have h1 : HasDerivAt (fun x => D (P x)) (D' * P') Q := hD.comp Q hP
  have h2 : HasDerivAt (fun x => D (P x)) 1 Q :=
    (hasDerivAt_id Q).congr_of_eventuallyEq (by simpa [Filter.EventuallyEq, eq_comm] using hinv)
  have h3 : D' * P' = 1 := h1.unique h2
  have hP0 : P' ≠ 0 := by
    rintro rfl
    simp at h3
  field_simp
  exact h3

/-- **Claim** (Tirole, §5.7.2.3, p. 232). Using the Cournot first-order condition
`P'q** + p** − c − c₀ = 0` (`P' = P'(2q**) < 0`, `q** > 0`, `c₀ ≥ 0`), `D(p**|p**) = q**` and
the stronger assumption `D'(p**|p**) > 1/P'(2q**)`: `A > c₀/P'(2q**)`. -/
theorem claim_5_7_ai {R : ℝ → ℝ} {R' P' ps qs c c₀ : ℝ} (hP' : P' < 0) (hqs : 0 < qs)
    (hc₀ : 0 ≤ c₀) (hfoc : P' * qs + ps - c - c₀ = 0) (hR0 : R ps = qs) (hR' : 1 / P' < R') :
    c₀ / P' < ddA R ps c R' := by
  unfold ddA
  have hpc : 0 < ps - c := by nlinarith
  have e : c₀ / P' = qs + (ps - c) * (1 / P') := by
    have hP0 : P' ≠ 0 := hP'.ne
    rw [show ps - c = c₀ - P' * qs by linarith]
    field_simp
    ring
  rw [e, hR0]
  nlinarith [mul_lt_mul_of_pos_left hR' hpc]

/-- A positive `A` gives firm 2 a profitable upward price deviation at `p** > c`: with capacity
`q** > 0` sunk, some `p > p**` earns `(p − c)min{q**, D(p|p**)} > (p** − c)q**`. -/
theorem dd_deviation {R : ℝ → ℝ} {R' ps qs c : ℝ} (hR : HasDerivWithinAt R R' (Set.Ici ps) ps)
    (hR0 : R ps = qs) (hqs : 0 < qs) (hpc : c < ps) (hA : 0 < ddA R ps c R') :
    ∃ p, ps < p ∧ (ps - c) * qs < (p - c) * min qs (R p) := by
  have hf := rr_eventually_gt (claim_5_7_ae (c := c) hR) hA
  obtain ⟨p, hp, hpp⟩ := (hf.and self_mem_nhdsWithin).exists
  have hpp : ps < p := hpp
  refine ⟨p, hpp, ?_⟩
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ p - c)]
  rw [hR0] at hp
  exact lt_min (mul_lt_mul_of_pos_right (by linarith) hqs) hp

/-- **Claim** (Tirole, §5.7.2.3, p. 233), Davidson–Deneckere. Suppose `c₀ = 0`. Then `A > 0`,
so firm 2 has an incentive to raise its price above the market-clearing price `p**` at the
Cournot capacities: some `p > p**` earns strictly more than `(p** − c)q**`. Hence the Cournot
outcome (capacities `q**`, prices `p**`) is not an equilibrium of the two-stage game. -/
theorem claim_5_7_aj {R : ℝ → ℝ} {R' P' ps qs c : ℝ} (hP' : P' < 0) (hqs : 0 < qs)
    (hfoc : P' * qs + ps - c - 0 = 0) (hR : HasDerivWithinAt R R' (Set.Ici ps) ps)
    (hR0 : R ps = qs) (hR' : 1 / P' < R') :
    0 < ddA R ps c R' ∧ ∃ p, ps < p ∧ (ps - c) * qs < (p - c) * min qs (R p) := by
  have hA : 0 < ddA R ps c R' := by
    have := claim_5_7_ai hP' hqs le_rfl hfoc hR0 hR'
    rwa [zero_div] at this
  exact ⟨hA, dd_deviation hR hR0 hqs (by nlinarith) hA⟩

/-- **Claim** (Tirole, §5.7.2.3, p. 233), "more generally, the same holds if `c₀` is small and
the residual-demand curve is sufficiently above the one obtained for the efficient rationing
rule". Given the first-order condition, `A = c₀/P' + (p** − c)(D'(p**|p**) − 1/P')`, so
`A > 0` (and firm 2 gains by raising its price, `dd_deviation`) iff
`(p** − c)(D'(p**|p**) − 1/P') > −c₀/P'`. -/
theorem claim_5_7_ak {R : ℝ → ℝ} {R' P' ps qs c c₀ : ℝ} (hP' : P' < 0)
    (hfoc : P' * qs + ps - c - c₀ = 0) (hR0 : R ps = qs) :
    ddA R ps c R' = c₀ / P' + (ps - c) * (R' - 1 / P') ∧
      (0 < ddA R ps c R' ↔ -(c₀ / P') < (ps - c) * (R' - 1 / P')) := by
  have e : ddA R ps c R' = c₀ / P' + (ps - c) * (R' - 1 / P') := by
    unfold ddA
    rw [hR0]
    have hP0 : P' ≠ 0 := hP'.ne
    field_simp
    linarith
  refine ⟨e, ?_⟩
  rw [e]
  constructor <;> intro h <;> linarith

/-- The Davidson–Deneckere hypotheses are consistent: linear demand `D(p) = 1 − p`
(`P(Q) = 1 − Q`, `P' = −1`), `c = c₀ = 0`, Cournot capacities `q** = 1/3`, `p** = 1/3`, and
proportional rationing `D(p|p**) = D(p)(D(p**) − q**)/D(p**) = (1 − p)/2`. Then `q**` maximises
`q[P(q + q**)]`, the first-order condition holds, the residual demand exceeds the efficient one
just above `p**`, `D'(p**|p**) = −1/2 > −1 = 1/P'`, and `A = 1/6 > 0`. -/
theorem dd_instance :
    let D : ℝ → ℝ := fun p => 1 - p
    let R : ℝ → ℝ := propResid D (1 / 3) (1 / 3)
    (∀ q : ℝ, 0 ≤ q → q * ((1 - (q + 1 / 3)) - 0 - 0) ≤ 1 / 3 * ((1 - (1 / 3 + 1 / 3)) - 0 - 0)) ∧
      (-1 : ℝ) * (1 / 3) + 1 / 3 - 0 - 0 = 0 ∧ R (1 / 3) = 1 / 3 ∧
      HasDerivWithinAt R (-1 / 2) (Set.Ici (1 / 3)) (1 / 3) ∧
      (∀ p, 1 / 3 < p → D p - 1 / 3 < R p) ∧ 1 / (-1 : ℝ) < -1 / 2 ∧
      ddA R (1 / 3) 0 (-1 / 2) = 1 / 6 := by
  intro D R
  have hR : ∀ p, R p = (1 - p) / 2 := by
    intro p
    change (1 - p) * (((1 - 1 / 3) - 1 / 3) / (1 - 1 / 3)) = _
    ring
  refine ⟨fun q _ => by nlinarith [sq_nonneg (q - 1 / 3)], by norm_num, by rw [hR]; norm_num,
    ?_, fun p hp => by rw [hR]; change 1 - p - 1 / 3 < _; linarith, by norm_num, ?_⟩
  · have : HasDerivAt (fun p : ℝ => (1 - p) / 2) (-1 / 2) (1 / 3) := by
      convert ((hasDerivAt_id (1 / 3 : ℝ)).const_sub 1).div_const 2 using 1
      norm_num
    exact (this.congr_of_eventuallyEq (Filter.Eventually.of_forall hR)).hasDerivWithinAt
  · unfold ddA
    rw [hR]
    norm_num

/-! ### §5.7.2.4 The simultaneous quantity–price game (Gertner, p. 233) -/

/-- The rationing rules allowed in the simultaneous quantity–price game. `res pₗ s pₕ` is the
residual demand at the higher price `pₕ` when the lower-price firm (price `pₗ`) sells `s`; it is
at least the efficient one, `max{D(pₕ) − s, 0}` ("efficient rationing yields the lowest
residual-demand curve", p. 232) and at most the demand left unserved at `pₗ`. `tie p qᵢ qⱼ` is
firm `i`'s sales at a common price: between `0` and its output, with total sales at most
`D(p)`. -/
structure GertnerRule (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) : Prop where
  resid_ge : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → max (D ph - s) 0 ≤ res pl s ph
  resid_le : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ max (D pl - s) 0
  tie_nonneg : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → 0 ≤ tie p qi qj
  tie_le : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ qi
  tie_sum : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj + tie p qj qi ≤ D p

/-- Sales of firm `i` choosing quantity `qᵢ` and price `a` when the rival chooses `(qⱼ, b)`
(Tirole, §5.7.2.4, p. 233): the lower-price firm sells `min{qᵢ, D(a)}`; the higher-price firm
sells at most its output out of the residual demand left by the rival's sales. -/
noncomputable def gSales (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (qi a qj b : ℝ) : ℝ :=
  if a < b then min qi (D a) else if b < a then min qi (res b (min qj (D b)) a) else tie a qi qj

/-- Profit in the quantity–price game: production costs `c qᵢ` are paid whether or not the
output is sold. -/
noncomputable def gProfit (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c qi a qj b : ℝ) : ℝ :=
  a * gSales D res tie qi a qj b - c * qi

/-- A pure-strategy equilibrium `((q₁, p₁), (q₂, p₂))` of the simultaneous quantity–price game:
outputs are nonnegative and no firm gains by any deviation `(q, p)` with `q ≥ 0`. -/
def IsGertnerNE (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c q1 p1 q2 p2 : ℝ) : Prop :=
  0 ≤ q1 ∧ 0 ≤ q2 ∧
    (∀ q p, 0 ≤ q → gProfit D res tie c q p q2 p2 ≤ gProfit D res tie c q1 p1 q2 p2) ∧
    ∀ q p, 0 ≤ q → gProfit D res tie c q p q1 p1 ≤ gProfit D res tie c q2 p2 q1 p1

variable {D : ℝ → ℝ} {res tie : ℝ → ℝ → ℝ → ℝ}

theorem gSales_lt {qi a qj b : ℝ} (h : a < b) : gSales D res tie qi a qj b = min qi (D a) := by
  simp only [gSales, h, ↓reduceIte]

theorem gSales_gt {qi a qj b : ℝ} (h : b < a) :
    gSales D res tie qi a qj b = min qi (res b (min qj (D b)) a) := by
  simp only [gSales, not_lt.2 h.le, h, ↓reduceIte]

theorem gSales_eq {qi a qj : ℝ} : gSales D res tie qi a qj a = tie a qi qj := by
  simp only [gSales, lt_irrefl, ↓reduceIte]

/-- Sales are between `0` and the firm's output. -/
theorem gSales_bounds (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {qi a qj b : ℝ}
    (hqi : 0 ≤ qi) (hqj : 0 ≤ qj) :
    0 ≤ gSales D res tie qi a qj b ∧ gSales D res tie qi a qj b ≤ qi := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [gSales_lt h]
    exact ⟨le_min hqi (hnn a), min_le_left _ _⟩
  · rw [gSales_eq]
    exact ⟨R.tie_nonneg a qi qj hqi hqj, R.tie_le a qi qj hqi hqj⟩
  · rw [gSales_gt h]
    have h1 := R.resid_ge b (min qj (D b)) a h (le_min hqj (hnn b)) (min_le_right _ _)
    exact ⟨le_min hqi ((le_max_right _ _).trans h1), min_le_left _ _⟩

/-- Producing nothing earns exactly zero. -/
theorem gProfit_zero (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c a qj b : ℝ}
    (hqj : 0 ≤ qj) : gProfit D res tie c 0 a qj b = 0 := by
  obtain ⟨h1, h2⟩ := gSales_bounds (a := a) (b := b) R hnn le_rfl hqj
  unfold gProfit
  rw [le_antisymm h2 h1]
  ring

/-- Profit is at most the margin times sales (unsold output is a pure cost). -/
theorem gProfit_le (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c qi a qj b : ℝ}
    (hc : 0 ≤ c) (hqi : 0 ≤ qi) (hqj : 0 ≤ qj) :
    gProfit D res tie c qi a qj b ≤ (a - c) * gSales D res tie qi a qj b := by
  obtain ⟨h1, h2⟩ := gSales_bounds (a := a) (b := b) R hnn hqi hqj
  unfold gProfit
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

/-- Undercutting and producing the whole demand `D(a)` earns `(a − c)D(a)`. -/
theorem gProfit_undercut {c a qj b : ℝ} (h : a < b) :
    gProfit D res tie c (D a) a qj b = (a - c) * D a := by
  unfold gProfit
  rw [gSales_lt h, min_self]
  ring

/-- Against a rival producing nothing, charging `a` above the rival and producing `D(a)` earns
`(a − c)D(a)`: the residual demand is the whole demand. -/
theorem gProfit_vs_zero (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c a b : ℝ}
    (h : b < a) : gProfit D res tie c (D a) a 0 b = (a - c) * D a := by
  have h0 : min 0 (D b) = 0 := min_eq_left (hnn b)
  have h1 := R.resid_ge b 0 a h le_rfl (hnn b)
  rw [sub_zero, max_eq_left (hnn a)] at h1
  unfold gProfit
  rw [gSales_gt h, h0, min_eq_left h1]
  ring

/-- A firm with a nonnegative profit at a price below `c > 0` produces nothing. -/
theorem g_zero_q {a c q s : ℝ} (hac : a < c) (hc : 0 < c) (hs0 : 0 ≤ s) (hsq : s ≤ q)
    (h : 0 ≤ a * s - c * q) : q = 0 := by
  by_contra hq
  have hq' : 0 < q := lt_of_le_of_ne (hs0.trans hsq) (Ne.symm hq)
  rcases le_or_gt 0 a with ha | ha
  · nlinarith [mul_le_mul_of_nonneg_left hsq ha]
  · nlinarith [mul_nonneg (neg_nonneg.2 ha.le) hs0]

/-- Continuity: above `c`, there are prices arbitrarily close to `c` with demand above any
level `L < D(c)`. -/
theorem g_exists_near (hcont : Continuous D) {L c x : ℝ} (hL : L < D c) (hx : c < x) :
    ∃ p, c < p ∧ p < x ∧ L < D p := by
  have h1 : ∀ᶠ p in 𝓝[>] c, L < D p :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds hL))
  obtain ⟨p, hp, hp1, hp2⟩ := (h1.and (Ioo_mem_nhdsGT hx)).exists
  exact ⟨p, hp1, hp2, hp⟩

/-- No pure equilibrium with different prices (the Bertrand–Edgeworth step of p. 233). -/
theorem g_no_ne_lt (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) {qi pi qj pj : ℝ} (hqi : 0 ≤ qi) (hqj : 0 ≤ qj)
    (hi : ∀ q p, 0 ≤ q → gProfit D res tie c q p qj pj ≤ gProfit D res tie c qi pi qj pj)
    (hj : ∀ q p, 0 ≤ q → gProfit D res tie c q p qi pi ≤ gProfit D res tie c qj pj qi pi)
    (hlt : pi < pj) : False := by
  have hsi : gSales D res tie qi pi qj pj = min qi (D pi) := gSales_lt hlt
  rcases lt_or_ge c pi with hcp | hcp
  · -- `pᵢ > c`: firm `j` could undercut, so it sells; then firm `i` left demand unserved.
    obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hcp
    have hPj : 0 < gProfit D res tie c qj pj qi pi := by
      have := hj (D p') p' (hnn p')
      rw [gProfit_undercut hp2] at this
      nlinarith [mul_pos (sub_pos.2 hp1) hp3]
    set s := min qi (D pi) with hs
    have hsj : 0 < gSales D res tie qj pj qi pi := by
      by_contra hneg
      have h0 : gSales D res tie qj pj qi pi = 0 :=
        le_antisymm (not_lt.1 hneg) (gSales_bounds R hnn hqj hqi).1
      unfold gProfit at hPj
      rw [h0] at hPj
      nlinarith
    rw [gSales_gt hlt, ← hs] at hsj
    have hr : 0 < res pi s pj := lt_of_lt_of_le hsj (min_le_right _ _)
    have hr2 := R.resid_le pi s pj hlt (le_min hqi (hnn pi)) (min_le_right _ _)
    have hsD : s < D pi := by
      by_contra h'
      rw [max_eq_right (by linarith)] at hr2
      linarith
    have hqD : qi < D pi := by
      rcases min_lt_iff.1 (hs ▸ hsD) with h | h
      · exact h
      · exact absurd h (lt_irrefl _)
    have hdev := hi (D pi) pi (hnn pi)
    rw [gProfit_undercut hlt] at hdev
    have hseq : s = qi := by rw [hs]; exact min_eq_left hqD.le
    unfold gProfit at hdev
    rw [hsi, hseq] at hdev
    nlinarith [mul_lt_mul_of_pos_left hqD (sub_pos.2 hcp)]
  · have hPi : gProfit D res tie c qi pi qj pj ≤ 0 := by
      have := gProfit_le (a := pi) (b := pj) R hnn hc.le hqi hqj
      nlinarith [(gSales_bounds (a := pi) (b := pj) R hnn hqi hqj).1]
    rcases lt_or_ge c pj with hcj | hcj
    · obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hcj
      have := hi (D p') p' (hnn p')
      rw [gProfit_undercut hp2] at this
      nlinarith [mul_pos (sub_pos.2 hp1) hp3]
    · have hpic : pi < c := lt_of_lt_of_le hlt hcj
      have h0 := hi 0 pi le_rfl
      rw [gProfit_zero R hnn hqj] at h0
      have hb := gSales_bounds (a := pi) (b := pj) R hnn hqi hqj
      have hq0 : qi = 0 := g_zero_q hpic hc hb.1 hb.2 h0
      subst hq0
      have hPj : gProfit D res tie c qj pj 0 pi ≤ 0 := by
        have := gProfit_le (a := pj) (b := pi) R hnn hc.le hqj le_rfl
        nlinarith [(gSales_bounds (a := pj) (b := pi) R hnn hqj le_rfl).1]
      obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hDc (lt_add_one c)
      have := hj (D p') p' (hnn p')
      rw [gProfit_vs_zero R hnn (by linarith)] at this
      nlinarith [mul_pos (sub_pos.2 hp1) hp3]

/-- At a common price `c`, the other firm raising its price slightly faces the residual demand
`D(p') − sⱼ` left by a rival producing `sⱼ ≤ D(c)`. -/
theorem g_tie_dev (R : GertnerRule D res tie) {c p' qj : ℝ} (hcp : c < p') (hqj : 0 ≤ qj)
    (hqjD : qj ≤ D c) (hlt : qj < D p') :
    gProfit D res tie c (D p' - qj) p' qj c = (p' - c) * (D p' - qj) := by
  have h1 := R.resid_ge c qj p' hcp hqj hqjD
  rw [max_eq_left (by linarith)] at h1
  unfold gProfit
  rw [gSales_gt hcp, min_eq_left hqjD, min_eq_left h1]
  ring

/-- No pure equilibrium with a common price (p. 233): above `c` a firm undercuts; at `c` at
least one firm supplies less than `D(c)` and the other raises its price. -/
theorem g_no_ne_eq (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) {q1 q2 p : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (h1 : ∀ q p', 0 ≤ q → gProfit D res tie c q p' q2 p ≤ gProfit D res tie c q1 p q2 p)
    (h2 : ∀ q p', 0 ≤ q → gProfit D res tie c q p' q1 p ≤ gProfit D res tie c q2 p q1 p) :
    False := by
  have e1 : gProfit D res tie c q1 p q2 p = p * tie p q1 q2 - c * q1 := by
    unfold gProfit; rw [gSales_eq]
  have e2 : gProfit D res tie c q2 p q1 p = p * tie p q2 q1 - c * q2 := by
    unfold gProfit; rw [gSales_eq]
  have t1 := R.tie_nonneg p q1 q2 hq1 hq2
  have t2 := R.tie_nonneg p q2 q1 hq2 hq1
  have u1 := R.tie_le p q1 q2 hq1 hq2
  have u2 := R.tie_le p q2 q1 hq2 hq1
  have hsum := R.tie_sum p q1 q2 hq1 hq2
  have z1 := h1 0 p le_rfl
  have z2 := h2 0 p le_rfl
  rw [gProfit_zero R hnn hq2] at z1
  rw [gProfit_zero R hnn hq1] at z2
  rcases lt_trichotomy c p with hcp | rfl | hpc
  · have hlim : Tendsto (fun x => (x - c) * D x) (𝓝[<] p) (𝓝 ((p - c) * D p)) :=
      (((continuous_id.sub continuous_const).mul hcont).tendsto p).mono_left nhdsWithin_le_nhds
    have b1 : (p - c) * D p ≤ gProfit D res tie c q1 p q2 p := by
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have := h1 (D x) x (hnn x)
      rwa [gProfit_undercut hx] at this
    obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hcp
    have b2 := h2 (D p') p' (hnn p')
    rw [gProfit_undercut hp2] at b2
    rw [e1] at b1
    rw [e2] at b2
    nlinarith [mul_pos (sub_pos.2 hp1) hp3, mul_le_mul_of_nonneg_left u1 hc.le,
      mul_le_mul_of_nonneg_left u2 hc.le, mul_le_mul_of_nonneg_left hsum (sub_pos.2 hcp).le]
  · have hs1 : q1 = tie c q1 q2 := by rw [e1] at z1; nlinarith
    have hs2 : q2 = tie c q2 q1 := by rw [e2] at z2; nlinarith
    rcases lt_or_ge q2 (D c) with hlt | hge
    · obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hlt (lt_add_one c)
      have := h1 (D p' - q2) p' (by linarith)
      rw [g_tie_dev R hp1 hq2 hlt.le hp3, e1] at this
      nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hp3)]
    · have hlt : q1 < D c := by linarith
      obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hlt (lt_add_one c)
      have := h2 (D p' - q1) p' (by linarith)
      rw [g_tie_dev R hp1 hq1 hlt.le hp3, e2] at this
      nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hp3)]
  · have hq20 : q2 = 0 := g_zero_q hpc hc t2 u2 (by rw [← e2]; exact z2)
    subst hq20
    obtain ⟨p', hp1, -, hp3⟩ := g_exists_near hcont hDc (lt_add_one c)
    have := h1 (D p') p' (hnn p')
    rw [gProfit_vs_zero R hnn (by linarith), e1] at this
    nlinarith [mul_pos (sub_pos.2 hp1) hp3, mul_le_mul_of_nonneg_left u1 hc.le,
      mul_nonneg (sub_nonneg.2 hpc.le) t1]

/-- **Claim** (Tirole, §5.7.2.4, p. 233), Gertner: "no pure-strategy equilibrium exists" in the
simultaneous quantity–price game with constant marginal cost `c > 0`, for any rationing rule in
`GertnerRule`, when demand is continuous, nonnegative and `D(c) > 0`. -/
theorem claim_5_7_al (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) (q1 p1 q2 p2 : ℝ) :
    ¬ IsGertnerNE D res tie c q1 p1 q2 p2 := by
  rintro ⟨hq1, hq2, h1, h2⟩
  rcases lt_trichotomy p1 p2 with h | rfl | h
  · exact g_no_ne_lt R hcont hnn hc hDc hq1 hq2 h1 h2 h
  · exact g_no_ne_eq R hcont hnn hc hDc hq1 hq2 h1 h2
  · exact g_no_ne_lt R hcont hnn hc hDc hq2 hq1 h2 h1 h

/-- Efficient rationing as a residual-demand rule. -/
noncomputable def gEffRes (D : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ s ph => max (D ph - s) 0

/-- Equal sharing of demand at a common price (each firm sells at most its output). -/
noncomputable def gHalfTie (D : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun p qi _ => min qi (D p / 2)

/-- Efficient rationing with equal sharing at ties is in `GertnerRule`. -/
theorem gertnerRule_eff (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) :
    GertnerRule D (gEffRes D) (gHalfTie D) where
  resid_ge _ _ _ _ _ _ := le_rfl
  resid_le pl s ph h _ _ := max_le_max (by linarith [hanti h.le]) le_rfl
  tie_nonneg p _ _ hqi _ := le_min hqi (by linarith [hnn p])
  tie_le _ _ _ _ _ := min_le_left _ _
  tie_sum p qi qj _ _ := by
    unfold gHalfTie
    linarith [min_le_right qi (D p / 2), min_le_right qj (D p / 2)]

/-- Proportional rationing (`propResid`) with equal sharing at ties is in `GertnerRule`. -/
theorem gertnerRule_prop (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) :
    GertnerRule D (fun pl s ph => propResid D pl s ph) (gHalfTie D) where
  resid_ge pl s ph h hs hsD := by
    rcases (hnn pl).lt_or_eq with hD | hD
    · exact (claim_5_3_e hanti hnn h.le hD hs hsD).1
    · have hs0 : s = 0 := le_antisymm (hD ▸ hsD) hs
      have hph : D ph = 0 := le_antisymm (hD ▸ hanti h.le) (hnn ph)
      simp [propResid, hs0, hph]
  resid_le pl s ph h hs hsD := by
    rcases (hnn pl).lt_or_eq with hD | hD
    · unfold propResid
      have ht : 0 ≤ (D pl - s) / D pl := div_nonneg (by linarith) hD.le
      have e : D pl * ((D pl - s) / D pl) = D pl - s := by field_simp
      have := mul_le_mul_of_nonneg_right (hanti h.le) ht
      exact le_max_of_le_left (by linarith)
    · simp [propResid, ← hD]
  tie_nonneg p _ _ hqi _ := le_min hqi (by linarith [hnn p])
  tie_le _ _ _ _ _ := min_le_left _ _
  tie_sum p qi qj _ _ := by
    unfold gHalfTie
    linarith [min_le_right qi (D p / 2), min_le_right qj (D p / 2)]

/-- The demand `D(p) = max{1 − p, 0}` used in the examples. -/
noncomputable def gLinD (p : ℝ) : ℝ := max (1 - p) 0

theorem gLinD_anti : Antitone gLinD := fun _ _ h => max_le_max (by linarith) le_rfl

theorem gLinD_nonneg (p : ℝ) : 0 ≤ gLinD p := le_max_right _ _

/-- **Claim** (Tirole, §5.7.2.4, p. 233), the role of `c > 0`. Tirole's step "at least one firm
would supply strictly less than `D(c)` (otherwise, the firms would lose money)" needs `c > 0`:
with `c = 0`, `D(p) = max{1 − p, 0}` and efficient rationing, both firms charging `0` and
producing `D(0) = 1` is a pure-strategy equilibrium. -/
theorem claim_5_7_al_c_zero : IsGertnerNE gLinD (gEffRes gLinD) (gHalfTie gLinD) 0 1 0 1 0 := by
  have R := gertnerRule_eff gLinD_anti gLinD_nonneg
  have hv : gProfit gLinD (gEffRes gLinD) (gHalfTie gLinD) 0 1 0 1 0 = 0 := by
    unfold gProfit; ring
  have key : ∀ q p, 0 ≤ q → gProfit gLinD (gEffRes gLinD) (gHalfTie gLinD) 0 q p 1 0 ≤ 0 := by
    intro q p hq
    rcases lt_trichotomy p 0 with h | rfl | h
    · unfold gProfit
      rw [gSales_lt h]
      nlinarith [le_min hq (gLinD_nonneg p)]
    · unfold gProfit; ring_nf; exact le_rfl
    · unfold gProfit
      rw [gSales_gt h]
      have h1 : min 1 (gLinD 0) = 1 := by unfold gLinD; norm_num
      have h2 : gEffRes gLinD 0 1 p = 0 := by
        unfold gEffRes gLinD
        exact max_eq_right (by rw [sub_nonpos]; exact max_le (by linarith) zero_le_one)
      rw [h1, h2, min_eq_right hq]
      ring_nf
      exact le_rfl
  refine ⟨zero_le_one, zero_le_one, fun q p hq => ?_, fun q p hq => ?_⟩ <;>
    · rw [hv]; exact key q p hq

/-! ### Exercise 5.9: mixed strategies in the quantity–price game (pp. 233, 236) -/

/-- Expected profit of the pure choice `(q, p)` when the rival draws its price `p'` from `μ` and
produces `Q(p')` at that price. -/
noncomputable def gExpProfit (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (μ : Measure ℝ)
    (Q : ℝ → ℝ) (q p : ℝ) : ℝ :=
  p * ∫ p', gSales D res tie q p (Q p') p' ∂μ - c * q

/-- The expected profit against a rival that produces `D(p')` at its price `p'`: the firm sells
`min{q, D(p)}` when the rival's price is higher, the tie quantity when it is equal, and nothing
when the rival undercuts (the rival then serves everyone willing to pay `p`). -/
noncomputable def gPay (D : ℝ → ℝ) (tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (μ : Measure ℝ) (q p : ℝ) : ℝ :=
  p * (μ.real (Set.Ioi p) * min q (D p) + μ.real {p} * tie p q (D p)) - c * q

/-- Exercise 5.9 (ii), the key step: if the rival produces `D(p')` at its price `p'`, consumers
are never rationed by it, so the expected profit is `gPay`, whatever the residual-demand rule. -/
theorem gExpProfit_eq (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {c q p : ℝ} (hq : 0 ≤ q) :
    gExpProfit D res tie c μ D q p = gPay D tie c μ q p := by
  have hfun : (fun p' => gSales D res tie q p (D p') p') = fun p' =>
      (Set.Ioi p).indicator (fun _ => min q (D p)) p' +
        ({p} : Set ℝ).indicator (fun _ => tie p q (D p)) p' := by
    funext p'
    rcases lt_trichotomy p p' with h | rfl | h
    · rw [gSales_lt h, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_notMem (by simp [h.ne']), add_zero]
    · rw [gSales_eq, Set.indicator_of_notMem (by simp),
        Set.indicator_of_mem (Set.mem_singleton p), zero_add]
    · have h1 := R.resid_le p' (D p') p h (hnn p') le_rfl
      have h2 := R.resid_ge p' (D p') p h (hnn p') le_rfl
      rw [sub_self, max_self] at h1
      have h0 : res p' (D p') p = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
      rw [gSales_gt h, min_self, h0, min_eq_right hq, Set.indicator_of_notMem (by simp [h.le]),
        Set.indicator_of_notMem (by simp [h.ne]), add_zero]
  unfold gExpProfit gPay
  rw [hfun, integral_add, integral_indicator_const _ measurableSet_Ioi,
    integral_indicator_const _ (measurableSet_singleton p)]
  · simp only [smul_eq_mul]
  · exact (integrable_const _).indicator measurableSet_Ioi
  · exact (integrable_const _).indicator (measurableSet_singleton p)

/-- A mixed-strategy equilibrium of the quantity–price game in the class of Exercise 5.9 (ii):
firm `i` draws its price from `μᵢ` and produces `D(p)` at price `p`. No pure deviation `(q, p)`
earns more than the value `Vᵢ`, and almost every price drawn earns exactly `Vᵢ`. -/
def IsGertnerMixedEqm (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (μ1 μ2 : Measure ℝ)
    (V1 V2 : ℝ) : Prop :=
  IsProbabilityMeasure μ1 ∧ IsProbabilityMeasure μ2 ∧
    (∀ q p, 0 ≤ q → gExpProfit D res tie c μ2 D q p ≤ V1) ∧
    (∀ᵐ p ∂μ1, gExpProfit D res tie c μ2 D (D p) p = V1) ∧
    (∀ q p, 0 ≤ q → gExpProfit D res tie c μ1 D q p ≤ V2) ∧
    ∀ᵐ p ∂μ2, gExpProfit D res tie c μ1 D (D p) p = V2

theorem gPay_zero (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    {c p : ℝ} : gPay D tie c μ 0 p = 0 := by
  have h1 := R.tie_nonneg p 0 (D p) le_rfl (hnn p)
  have h2 := R.tie_le p 0 (D p) le_rfl (hnn p)
  unfold gPay
  rw [le_antisymm h2 h1, min_eq_left (hnn p)]
  ring

/-- The payoff of `(D(p), p)` is at most `(p·Pr{p' ≥ p} − c)D(p)` for `p ≥ 0`. -/
theorem gPay_le_H (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c p : ℝ} (hp : 0 ≤ p) :
    gPay D tie c μ (D p) p ≤ (p * μ.real (Set.Ici p) - c) * D p := by
  have t := R.tie_le p (D p) (D p) (hnn p) (hnn p)
  have w2 : 0 ≤ μ.real {p} := measureReal_nonneg
  have hI := ks_real_Ici μ p
  unfold gPay
  rw [min_self, hI]
  nlinarith [mul_le_mul_of_nonneg_left t (mul_nonneg hp w2)]

/-- A positive payoff from `(D(p), p)` needs `p > c`, `D(p) > 0` and `p·Pr{p' ≥ p} > c`. -/
theorem gPay_pos (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 < c) (h : 0 < gPay D tie c μ (D p) p) :
    c < p ∧ 0 < D p ∧ c < p * μ.real (Set.Ici p) := by
  have t0 := R.tie_nonneg p (D p) (D p) (hnn p) (hnn p)
  have w1 : 0 ≤ μ.real (Set.Ioi p) := measureReal_nonneg
  have w2 : 0 ≤ μ.real {p} := measureReal_nonneg
  have hD := hnn p
  have hp : 0 < p := by
    by_contra hp
    unfold gPay at h
    rw [min_self] at h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hp))
      (add_nonneg (mul_nonneg w1 hD) (mul_nonneg w2 t0))]
  have hle := gPay_le_H R hnn μ (c := c) hp.le
  have hH : μ.real (Set.Ici p) ≤ 1 := measureReal_le_one
  have hDp : 0 < D p := by
    rcases hD.lt_or_eq with h' | h'
    · exact h'
    · have : (p * μ.real (Set.Ici p) - c) * D p = 0 := by rw [← h']; ring
      linarith
  have hpH : c < p * μ.real (Set.Ici p) := by
    by_contra h'
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h')) hDp.le]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hH hp.le], hDp, hpH⟩

/-- Against a rival that never charges `p'` or less, `(D(p'), p')` earns `(p' − c)D(p')`. -/
theorem gPay_undercut (μ : Measure ℝ) [IsProbabilityMeasure μ] {c p' : ℝ}
    (h : μ (Set.Iic p') = 0) : gPay D tie c μ (D p') p' = (p' - c) * D p' := by
  have h1 : μ.real {p'} = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h)
  have h2 : μ.real (Set.Iio p') = 0 := (measureReal_eq_zero_iff).2
    (measure_mono_null Set.Iio_subset_Iic_self h)
  have hs := ks_real_sum μ p'
  unfold gPay
  rw [h1, show μ.real (Set.Ioi p') = 1 by linarith, min_self]
  ring

/-- If a property holds `μ`-almost everywhere and `μ(s) ≠ 0`, it holds at some point of `s`. -/
theorem g9_exists_of_ae {μ : Measure ℝ} {P : ℝ → Prop} (h : ∀ᵐ p ∂μ, P p) {s : Set ℝ}
    (hs : μ s ≠ 0) : ∃ p ∈ s, P p := by
  by_contra hne
  push Not at hne
  exact hs (measure_mono_null (fun p hp => hne p hp) (ae_iff.1 h))

/-- Exercise 5.9 (i), the lowest prices: if firm 1 earns `V₁ > 0`, firm 2 earns a positive
profit (it can undercut firm 1's lowest price, or else firm 1's lowest prices are close to `c`
and earn almost nothing). -/
theorem g9_bottom (R : GertnerRule D res tie) (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c : ℝ} (hc : 0 < c) (hDc : 0 < D c) {μ1 μ2 : Measure ℝ}
    [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] {V1 V2 : ℝ}
    (hle2 : ∀ q p, 0 ≤ q → gPay D tie c μ1 q p ≤ V2)
    (hae1 : ∀ᵐ p ∂μ1, gPay D tie c μ2 (D p) p = V1) (hV1 : 0 < V1) : 0 < V2 := by
  by_cases hA : ∃ p', c < p' ∧ 0 < D p' ∧ μ1 (Set.Iic p') = 0
  · obtain ⟨p', h1, h2, h3⟩ := hA
    have := hle2 (D p') p' (hnn p')
    rw [gPay_undercut μ1 h3] at this
    nlinarith [mul_pos (sub_pos.2 h1) h2]
  · push Not at hA
    have hx : c < c + V1 / D c := by have := div_pos hV1 hDc; linarith
    obtain ⟨p', hp1, hp2, hp3⟩ := g_exists_near hcont hDc hx
    obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae1 (hA p' hp1 hp3)
    have hp : p ≤ p' := hp
    obtain ⟨hcp, -, -⟩ := gPay_pos R hnn μ2 hc (hpv ▸ hV1)
    have hle := gPay_le_H R hnn μ2 (c := c) (by linarith : (0 : ℝ) ≤ p)
    have hH : μ2.real (Set.Ici p) ≤ 1 := measureReal_le_one
    have hDp : D p ≤ D c := hanti hcp.le
    have hq : (p' - c) * D c < V1 := by
      have := (lt_div_iff₀ hDc).1 (by linarith : p' - c < V1 / D c)
      linarith
    rw [hpv] at hle
    nlinarith [mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ p), hnn p,
      mul_le_mul (by linarith : p - c ≤ p' - c) hDp (hnn p) (by linarith)]

/-- The top of the support: `u = sup{p : Pr{p' ≥ p} > 0}`; every `p < u` has
`Pr{p' ≥ p} > 0` and `Pr{p' > u} = 0`. If the firm earns `V > 0` and `D(p̄) = 0`, then
`c ≤ u` (and `u` is finite). -/
theorem g9_top_facts (R : GertnerRule D res tie) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0) {μ μ' : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {V : ℝ} (hae : ∀ᵐ p ∂μ, gPay D tie c μ' (D p) p = V)
    (hV : 0 < V) :
    ∃ u, c ≤ u ∧ (∀ p, p < u → 0 < μ.real (Set.Ici p)) ∧ μ (Set.Ioi u) = 0 := by
  set S := {p | 0 < μ.real (Set.Ici p)} with hS
  have hgood : ∀ᵐ p ∂μ, c < p ∧ 0 < D p := by
    filter_upwards [hae] with p hp
    have := gPay_pos R hnn μ' hc (hp ▸ hV)
    exact ⟨this.1, this.2.1⟩
  have hcS : c ∈ S := by
    have h0 : μ (Set.Iic c) = 0 := by
      refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hgood)
      exact fun h => absurd h.1 (not_lt.2 hp)
    have hs := ks_real_sum μ c
    have h1 : μ.real {c} = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h0)
    have h2 : μ.real (Set.Iio c) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null Set.Iio_subset_Iic_self h0)
    change 0 < μ.real (Set.Ici c)
    rw [ks_real_Ici]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨pb, fun p hp => ?_⟩
    by_contra hlt
    have h0 : μ (Set.Ici p) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hgood)
      intro h
      have : D x ≤ D pb := hanti ((not_le.1 hlt).le.trans hx)
      linarith [h.2]
    have : μ.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2 h0
    change 0 < μ.real (Set.Ici p) at hp
    linarith
  refine ⟨sSup S, le_csSup hbdd hcS, fun p hp => ?_, ?_⟩
  · obtain ⟨a, ha, hpa⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact lt_of_lt_of_le ha (measureReal_mono (Set.Ici_subset_Ici.2 hpa.le))
  · rw [ks_Ioi_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : sSup S + 1 / ((n : ℝ) + 1) ∉ S := fun h => by
      have := le_csSup hbdd h
      linarith
    have h0 : μ.real (Set.Ici (sSup S + 1 / ((n : ℝ) + 1))) = 0 :=
      le_antisymm (not_lt.1 hnot) measureReal_nonneg
    exact measure_mono_null Set.Ioi_subset_Ici_self ((measureReal_eq_zero_iff).1 h0)

theorem g9_Ici_iInter (u : ℝ) : ⋂ n : ℕ, Set.Ici (u - 1 / ((n : ℝ) + 1)) = Set.Ici u := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Ici]
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
    linarith [h n]
  · intro h n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Exercise 5.9 (i), the highest prices: if both firms earn positive profits and firm 1's
support reaches at least as high (`u`) as firm 2's, there is a contradiction. Either firm 2 has
no atom at `u` (then firm 1's prices near `u` almost never sell), or both have atoms at `u` with
`D(u) > 0` (then a firm gains by undercutting `u` slightly). -/
theorem g9_top (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c : ℝ}
    (hc : 0 < c) {μ1 μ2 : Measure ℝ} [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2]
    {V1 V2 u : ℝ} (hle1 : ∀ q p, 0 ≤ q → gPay D tie c μ2 q p ≤ V1)
    (hae1 : ∀ᵐ p ∂μ1, gPay D tie c μ2 (D p) p = V1)
    (hae2 : ∀ᵐ p ∂μ2, gPay D tie c μ1 (D p) p = V2) (hV1 : 0 < V1) (hV2 : 0 < V2)
    (hcu : c ≤ u) (hu1 : ∀ p, p < u → 0 < μ1.real (Set.Ici p)) (hu1' : μ1 (Set.Ioi u) = 0)
    (hu2 : μ2 (Set.Ioi u) = 0) : False := by
  have hu : 0 < u := by linarith
  have hIoi2 : μ2.real (Set.Ioi u) = 0 := (measureReal_eq_zero_iff).2 hu2
  rcases (measureReal_nonneg : 0 ≤ μ2.real {u}).lt_or_eq with hm | hm
  · -- both firms have an atom at `u`
    have hpay2 : gPay D tie c μ1 (D u) u = V2 := by
      obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae2 (s := {u})
        (fun h => by rw [measureReal_def, h, ENNReal.toReal_zero] at hm; exact lt_irrefl _ hm)
      rw [Set.mem_singleton_iff.1 hp] at hpv
      exact hpv
    obtain ⟨-, hDu, hH⟩ := gPay_pos R hnn μ1 hc (hpay2 ▸ hV2)
    have hm1 : 0 < μ1.real {u} := by
      have := ks_real_Ici μ1 u
      rw [(measureReal_eq_zero_iff).2 hu1', add_zero] at this
      rw [← this]
      by_contra h0
      nlinarith [measureReal_nonneg (μ := μ1) (s := Set.Ici u)]
    have hpay1 : gPay D tie c μ2 (D u) u = V1 := by
      obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae1 (s := {u})
        (fun h => by rw [measureReal_def, h, ENNReal.toReal_zero] at hm1; exact lt_irrefl _ hm1)
      rw [Set.mem_singleton_iff.1 hp] at hpv
      exact hpv
    set m := μ2.real {u} with hmdef
    set t := tie u (D u) (D u) with ht
    have hts := R.tie_sum u (D u) (D u) (hnn u) (hnn u)
    have hV : V1 = u * m * t - c * D u := by
      rw [← hpay1]
      unfold gPay
      rw [hIoi2]
      ring
    have hlim : Tendsto (fun x => (x * m - c) * D x) (𝓝[<] u) (𝓝 ((u * m - c) * D u)) :=
      ((((continuous_id.mul continuous_const).sub continuous_const).mul hcont).tendsto u).mono_left
        nhdsWithin_le_nhds
    have hgt : V1 < (u * m - c) * D u := by
      rw [hV]
      nlinarith [mul_pos (mul_pos hu hm) hDu]
    have hev : ∀ᶠ x in 𝓝[<] u, V1 < (x * m - c) * D x ∧ 0 < x :=
      (hlim.eventually (lt_mem_nhds hgt)).and
        (nhdsWithin_le_nhds (lt_mem_nhds hu))
    obtain ⟨x, ⟨hx1, hx0⟩, hxu⟩ := (hev.and self_mem_nhdsWithin).exists
    have hxu : x < u := hxu
    have hdev := hle1 (D x) x (hnn x)
    have hmx : m ≤ μ2.real (Set.Ioi x) :=
      measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hxu))
    have t0 := R.tie_nonneg x (D x) (D x) (hnn x) (hnn x)
    unfold gPay at hdev
    rw [min_self] at hdev
    nlinarith [mul_le_mul_of_nonneg_left hmx (mul_nonneg hx0.le (hnn x)),
      mul_nonneg (mul_nonneg hx0.le (measureReal_nonneg (μ := μ2) (s := {x}))) t0]
  · -- firm 2 has no atom at `u`: firm 1's prices near `u` sell with small probability
    have hIci : μ2 (Set.Ici u) = 0 := by
      rw [← Set.Ioi_insert, Set.insert_eq]
      exact measure_union_null ((measureReal_eq_zero_iff).1 hm.symm) hu2
    have hT := tendsto_measure_iInter_atTop (μ := μ2)
      (s := fun n : ℕ => Set.Ici (u - 1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_Ici.nullMeasurableSet)
      (fun n k hnk => Set.Ici_subset_Ici.2 (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        linarith)) ⟨0, measure_ne_top _ _⟩
    rw [g9_Ici_iInter, hIci] at hT
    have hcu' : 0 < c / u := div_pos hc hu
    obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hcu'))).exists
    set p0 := u - 1 / ((n : ℝ) + 1) with hp0
    have hn' : μ2.real (Set.Ici p0) < c / u := ENNReal.toReal_lt_of_lt_ofReal hn
    have hp0u : p0 < u := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hnull : μ1 (Set.Ici p0) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae1)
      intro hxv
      have hx : p0 ≤ x := hx
      obtain ⟨hcx, -, hH⟩ := gPay_pos R hnn μ2 hc (hxv ▸ hV1)
      rcases le_or_gt x u with hxu | hxu
      · have h1 : μ2.real (Set.Ici x) ≤ μ2.real (Set.Ici p0) :=
          measureReal_mono (Set.Ici_subset_Ici.2 hx)
        have h2 : u * μ2.real (Set.Ici p0) < c := by
          rwa [lt_div_iff₀ hu, mul_comm] at hn'
        nlinarith [mul_le_mul hxu h1 measureReal_nonneg hu.le]
      · have h0 : μ2.real (Set.Ici x) = 0 := (measureReal_eq_zero_iff).2
          (measure_mono_null (Set.Ici_subset_Ioi.2 hxu) hu2)
        rw [h0, mul_zero] at hH
        linarith
    have := hu1 p0 hp0u
    rw [(measureReal_eq_zero_iff).2 hnull] at this
    exact lt_irrefl _ this

/-- **Exercise 5.9 (i)** (Tirole, pp. 233, 236). In the simultaneous quantity–price game with
constant marginal cost `c > 0`, continuous nonincreasing demand with `D(c) > 0` and a choke
price `D(p̄) = 0`, for any rationing rule in `GertnerRule`: in every mixed-strategy equilibrium
in which each firm produces `D(p)` at the price `p` it charges, both firms make zero profit. -/
theorem exercise_5_9_i (R : GertnerRule D res tie) (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hDc : 0 < D c) (hpb : D pb = 0)
    {μ1 μ2 : Measure ℝ} {V1 V2 : ℝ} (E : IsGertnerMixedEqm D res tie c μ1 μ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 := by
  obtain ⟨hP1, hP2, hle1', hae1', hle2', hae2'⟩ := E
  have hle1 : ∀ q p, 0 ≤ q → gPay D tie c μ2 q p ≤ V1 := fun q p hq => by
    rw [← gExpProfit_eq R hnn μ2 hq]; exact hle1' q p hq
  have hle2 : ∀ q p, 0 ≤ q → gPay D tie c μ1 q p ≤ V2 := fun q p hq => by
    rw [← gExpProfit_eq R hnn μ1 hq]; exact hle2' q p hq
  have hae1 : ∀ᵐ p ∂μ1, gPay D tie c μ2 (D p) p = V1 := by
    filter_upwards [hae1'] with p hp
    rw [← gExpProfit_eq R hnn μ2 (hnn p)]; exact hp
  have hae2 : ∀ᵐ p ∂μ2, gPay D tie c μ1 (D p) p = V2 := by
    filter_upwards [hae2'] with p hp
    rw [← gExpProfit_eq R hnn μ1 (hnn p)]; exact hp
  have h01 : 0 ≤ V1 := by have := hle1 0 0 le_rfl; rwa [gPay_zero R hnn] at this
  have h02 : 0 ≤ V2 := by have := hle2 0 0 le_rfl; rwa [gPay_zero R hnn] at this
  have both : 0 < V1 → 0 < V2 → False := by
    intro hV1 hV2
    obtain ⟨u1, hc1, hu1, hu1'⟩ := g9_top_facts R hanti hnn hc hpb hae1 hV1
    obtain ⟨u2, hc2, hu2, hu2'⟩ := g9_top_facts R hanti hnn hc hpb hae2 hV2
    rcases le_total u2 u1 with h | h
    · exact g9_top R hcont hnn hc hle1 hae1 hae2 hV1 hV2 hc1 hu1 hu1'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu2')
    · exact g9_top R hcont hnn hc hle2 hae2 hae1 hV2 hV1 hc2 hu2 hu2'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu1')
  rcases h01.lt_or_eq with hV1 | hV1
  · exact absurd (both hV1 (g9_bottom R hcont hanti hnn hc hDc hle2 hae1 hV1)) id
  · rcases h02.lt_or_eq with hV2 | hV2
    · exact absurd (both (g9_bottom R hcont hanti hnn hc hDc hle1 hae2 hV2) hV2) id
    · exact ⟨hV1.symm, hV2.symm⟩

/-- **Exercise 5.9 (ii)** (Tirole, pp. 233, 236). Suppose the rival draws its price from `μ`
with no atom at `p` (a continuous distribution `F`, `1 − F(p) = Pr{p' > p}`) and produces to
meet demand at its price. Then charging `p` and producing `q` earns `{[1 − F(p)]p − c}q` for
`0 ≤ q ≤ D(p)` and `[1 − F(p)]pD(p) − cq` for `q > D(p)`, whatever the rationing rule; hence
the optimal quantity at price `p` is `D(p)` (or zero). -/
theorem exercise_5_9_ii (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c p : ℝ} (hc : 0 ≤ c) (hat : μ {p} = 0) :
    (∀ q, 0 ≤ q → q ≤ D p →
      gExpProfit D res tie c μ D q p = (μ.real (Set.Ioi p) * p - c) * q) ∧
    (∀ q, D p < q → gExpProfit D res tie c μ D q p = μ.real (Set.Ioi p) * p * D p - c * q) ∧
    ∀ q, 0 ≤ q → gExpProfit D res tie c μ D q p ≤
      max (gExpProfit D res tie c μ D 0 p) (gExpProfit D res tie c μ D (D p) p) := by
  have h0 : μ.real {p} = 0 := (measureReal_eq_zero_iff).2 hat
  have e : ∀ q, 0 ≤ q → gExpProfit D res tie c μ D q p =
      μ.real (Set.Ioi p) * p * min q (D p) - c * q := by
    intro q hq
    rw [gExpProfit_eq R hnn μ hq]
    unfold gPay
    rw [h0]
    ring
  have hlow : ∀ q, 0 ≤ q → q ≤ D p →
      gExpProfit D res tie c μ D q p = (μ.real (Set.Ioi p) * p - c) * q := by
    intro q hq hqD
    rw [e q hq, min_eq_left hqD]
    ring
  have hhigh : ∀ q, D p < q →
      gExpProfit D res tie c μ D q p = μ.real (Set.Ioi p) * p * D p - c * q := by
    intro q hq
    rw [e q ((hnn p).trans hq.le), min_eq_right hq.le]
  refine ⟨hlow, hhigh, fun q hq => ?_⟩
  rw [hlow 0 le_rfl (hnn p), hlow (D p) (hnn p) le_rfl, mul_zero]
  rcases le_or_gt q (D p) with hqD | hqD
  · rw [hlow q hq hqD]
    rcases le_total 0 (μ.real (Set.Ioi p) * p - c) with hk | hk
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hqD hk)
    · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg hk hq)
  · rw [hhigh q hqD]
    refine le_max_of_le_right ?_
    nlinarith [mul_le_mul_of_nonneg_left hqD.le hc]

/-- The equilibrium price distribution of Exercise 5.9 (iii): `F(p) = 1 − c/p` for
`c ≤ p < p̄`, `0` below `c`, and `F(p̄) = 1` (written `1 − c/max{p, c}` below `p̄`). -/
noncomputable def gtCdf (c pb p : ℝ) : ℝ := if p < pb then 1 - c / max p c else 1

theorem gtCdf_of_lt {c pb p : ℝ} (h : p < pb) : gtCdf c pb p = 1 - c / max p c := by
  simp only [gtCdf, h, ↓reduceIte]

theorem gtCdf_of_ge {c pb p : ℝ} (h : pb ≤ p) : gtCdf c pb p = 1 := by
  simp only [gtCdf, not_lt.2 h, ↓reduceIte]

/-- Tirole's formula: `F(p) = 1 − c/p` on `[c, p̄)`, `F = 0` below `c`, `F(p̄) = 1`. -/
theorem gtCdf_formula {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    (∀ p, c ≤ p → p < pb → gtCdf c pb p = 1 - c / p) ∧ (∀ p, p < c → gtCdf c pb p = 0) ∧
      gtCdf c pb pb = 1 := by
  refine ⟨fun p h1 h2 => by rw [gtCdf_of_lt h2, max_eq_left h1], fun p h => ?_,
    gtCdf_of_ge le_rfl⟩
  rw [gtCdf_of_lt (by linarith), max_eq_right h.le, div_self hc.ne']
  ring

theorem gt_cont_below {c : ℝ} (hc : 0 < c) : Continuous fun p : ℝ => 1 - c / max p c :=
  continuous_const.sub (continuous_const.div (continuous_id.max continuous_const)
    fun p => (lt_of_lt_of_le hc (le_max_right p c)).ne')

theorem gtCdf_le_one {c pb : ℝ} (hc : 0 < c) (p : ℝ) : gtCdf c pb p ≤ 1 := by
  unfold gtCdf
  split_ifs
  · have : 0 ≤ c / max p c := div_nonneg hc.le (hc.le.trans (le_max_right p c))
    linarith
  · exact le_rfl

theorem gtCdf_mono {c pb : ℝ} (hc : 0 < c) : Monotone (gtCdf c pb) := by
  intro x y hxy
  rcases lt_or_ge y pb with hy | hy
  · rw [gtCdf_of_lt (lt_of_le_of_lt hxy hy), gtCdf_of_lt hy]
    have hm : max x c ≤ max y c := max_le_max hxy le_rfl
    have : c / max y c ≤ c / max x c :=
      div_le_div_of_nonneg_left hc.le (lt_of_lt_of_le hc (le_max_right x c)) hm
    linarith
  · rw [gtCdf_of_ge hy]
    exact gtCdf_le_one hc x

theorem gtCdf_contAt {c pb p : ℝ} (hc : 0 < c) (hp : p ≠ pb) : ContinuousAt (gtCdf c pb) p := by
  rcases lt_or_gt_of_ne hp with h | h
  · refine ((gt_cont_below hc).continuousAt (x := p)).congr ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [gtCdf_of_lt hx]
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [gtCdf_of_ge (le_of_lt hx)]

theorem gtCdf_rc {c pb : ℝ} (hc : 0 < c) (x : ℝ) :
    ContinuousWithinAt (gtCdf c pb) (Set.Ici x) x := by
  by_cases hx : x = pb
  · subst hx
    exact (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun y hy => gtCdf_of_ge hy) (gtCdf_of_ge le_rfl)
  · exact (gtCdf_contAt hc hx).continuousWithinAt

/-- `F` as a Stieltjes function. -/
noncomputable def gtF {c pb : ℝ} (hc : 0 < c) : StieltjesFunction ℝ :=
  ⟨gtCdf c pb, gtCdf_mono hc, gtCdf_rc hc⟩

theorem gtF_bot {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    Tendsto (gtF (pb := pb) hc) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot c] with p hp
  exact ((gtCdf_formula hc hcp).2.1 p hp).symm

theorem gtF_top {c pb : ℝ} (hc : 0 < c) : Tendsto (gtF (pb := pb) hc) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop pb] with p hp
  exact (gtCdf_of_ge hp).symm

/-- The equilibrium mixed strategy of Exercise 5.9 (iii): the price distribution with cdf `F`. -/
noncomputable def gtMeasure {c pb : ℝ} (hc : 0 < c) : Measure ℝ := (gtF (pb := pb) hc).measure

theorem gt_prob {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    IsProbabilityMeasure (gtMeasure (pb := pb) hc) :=
  (gtF hc).isProbabilityMeasure (gtF_bot hc hcp) (gtF_top hc)

theorem gt_Ioi {c pb : ℝ} (hc : 0 < c) (p : ℝ) :
    (gtMeasure (pb := pb) hc).real (Set.Ioi p) = 1 - gtCdf c pb p := by
  have e : (gtMeasure (pb := pb) hc) (Set.Ioi p) = ENNReal.ofReal (1 - gtCdf c pb p) :=
    (gtF hc).measure_Ioi (gtF_top hc) p
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith [gtCdf_le_one (pb := pb) hc p])]

theorem gt_single_ne {c pb p : ℝ} (hc : 0 < c) (hp : p ≠ pb) :
    (gtMeasure (pb := pb) hc) {p} = 0 := by
  have hl : Function.leftLim (gtF (pb := pb) hc) p = gtF (pb := pb) hc p :=
    leftLim_eq_of_tendsto ((gtCdf_contAt hc hp).tendsto.mono_left nhdsWithin_le_nhds)
  change (gtF hc).measure {p} = 0
  rw [(gtF hc).measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

/-- The atom `c/p̄` at `p̄`. -/
theorem gt_single_pb {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    (gtMeasure (pb := pb) hc).real {pb} = c / pb := by
  have hlim : Tendsto (gtF (pb := pb) hc) (𝓝[<] pb) (𝓝 (1 - c / pb)) := by
    have h1 := ((gt_cont_below hc).tendsto pb).mono_left (nhdsWithin_le_nhds (s := Set.Iio pb))
    rw [max_eq_left hcp.le] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (gtCdf_of_lt hx).symm
  have hl : Function.leftLim (gtF (pb := pb) hc) pb = 1 - c / pb := leftLim_eq_of_tendsto hlim
  have hv : gtF (pb := pb) hc pb = 1 := gtCdf_of_ge le_rfl
  have hpos : 0 ≤ c / pb := div_nonneg hc.le (by linarith)
  rw [measureReal_def]
  change ((gtF hc).measure {pb}).toReal = _
  rw [(gtF hc).measure_singleton pb, hl, hv, sub_sub_cancel, ENNReal.toReal_ofReal hpos]

/-- The payoff of any `(q, p)` against `F` (the rival producing `D` at its price), for any
rule in `GertnerRule`: `p(1 − F(p))min{q, D(p)} − cq` away from `p̄`, and `−cq` at `p̄`. -/
theorem gt_pay {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) (R : GertnerRule D res tie)
    (hnn : ∀ p, 0 ≤ D p) (hpb : D pb = 0) {q p : ℝ} (hq : 0 ≤ q) :
    gPay D tie c (gtMeasure (pb := pb) hc) q p =
      p * ((1 - gtCdf c pb p) * min q (D p)) - c * q := by
  have hP := gt_prob hc hcp
  unfold gPay
  rw [gt_Ioi]
  by_cases hp : p = pb
  · subst hp
    have t0 := R.tie_nonneg p q (D p) hq (hnn p)
    have t1 := R.tie_nonneg p (D p) q (hnn p) hq
    have ts := R.tie_sum p q (D p) hq (hnn p)
    rw [hpb] at t0 t1 ts
    rw [hpb, show tie p q 0 = 0 by linarith]
    ring
  · rw [(measureReal_eq_zero_iff).2 (gt_single_ne hc hp)]
    ring

/-- Under `F`, no `(q, p)` earns a positive expected profit, and every price in `[c, p̄]`
with output `D(p)` earns exactly zero. -/
theorem gt_pay_le {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) (R : GertnerRule D res tie)
    (hnn : ∀ p, 0 ≤ D p) (hpb : D pb = 0) {q p : ℝ} (hq : 0 ≤ q) :
    gPay D tie c (gtMeasure (pb := pb) hc) q p ≤ 0 := by
  rw [gt_pay hc hcp R hnn hpb hq]
  have hm0 : 0 ≤ min q (D p) := le_min hq (hnn p)
  have hmq : min q (D p) ≤ q := min_le_left _ _
  rcases lt_or_ge p pb with hp | hp
  · rw [gtCdf_of_lt hp]
    rcases lt_or_ge p c with hpc | hpc
    · rw [max_eq_right hpc.le, div_self hc.ne', sub_self, sub_zero, one_mul]
      rcases le_or_gt 0 p with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_left hmq h0]
      · nlinarith [mul_nonneg (neg_nonneg.2 h0.le) hm0]
    · rw [max_eq_left hpc, sub_sub_cancel]
      have hp0 : p ≠ 0 := by linarith
      rw [show p * (c / p * min q (D p)) = c * min q (D p) by field_simp]
      nlinarith [mul_le_mul_of_nonneg_left hmq hc.le]
  · rw [gtCdf_of_ge hp, sub_self, zero_mul, mul_zero, zero_sub]
    nlinarith

theorem gt_pay_supp {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) (R : GertnerRule D res tie)
    (hnn : ∀ p, 0 ≤ D p) (hpb : D pb = 0) {p : ℝ} (h1 : c ≤ p) (h2 : p ≤ pb) :
    gPay D tie c (gtMeasure (pb := pb) hc) (D p) p = 0 := by
  rcases h2.lt_or_eq with h2 | rfl
  · rw [gt_pay hc hcp R hnn hpb (hnn p), gtCdf_of_lt h2, max_eq_left h1, sub_sub_cancel,
      min_self]
    have hp0 : p ≠ 0 := by linarith
    field_simp
    ring
  · rw [hpb]
    exact gPay_zero R hnn _

/-- Under `F` the price lies in `[c, p̄]` almost surely. -/
theorem gt_ae_supp {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    ∀ᵐ p ∂(gtMeasure (pb := pb) hc), c ≤ p ∧ p ≤ pb := by
  have hP := gt_prob hc hcp
  have hs := ks_real_sum (gtMeasure (pb := pb) hc) c
  rw [gt_Ioi, (gtCdf_formula hc hcp).1 c le_rfl hcp, div_self hc.ne',
    (measureReal_eq_zero_iff).2 (gt_single_ne hc hcp.ne)] at hs
  have hlow : (gtMeasure (pb := pb) hc) (Set.Iio c) = 0 :=
    (measureReal_eq_zero_iff).1 (by linarith)
  have hhigh : (gtMeasure (pb := pb) hc) (Set.Ioi pb) = 0 := by
    have := gt_Ioi (pb := pb) hc pb
    rw [gtCdf_of_ge le_rfl, sub_self] at this
    exact (measureReal_eq_zero_iff).1 this
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_union_null hlow hhigh)
  have hp' : ¬(c ≤ p ∧ p ≤ pb) := hp
  rcases not_and_or.1 hp' with h | h
  · exact Or.inl (not_le.1 h)
  · exact Or.inr (not_le.1 h)

/-- **Exercise 5.9 (iii)** (Tirole, pp. 233, 236). With `0 < c < p̄` and `D(p̄) = 0`, both firms
drawing their prices from `F(p) = 1 − c/p` on `[c, p̄)`, `F(p̄) = 1` (`gtMeasure`), and producing
`D(p)` at price `p`, is a symmetric mixed-strategy equilibrium with zero profits, for any
rationing rule in `GertnerRule`: `{[1 − F(p)]p − c}D(p) = 0` on `[c, p̄)`, no `(q, p)` earns more
than zero, and each firm plays an atom `c/p̄ > 0` at `p̄`. -/
theorem exercise_5_9_iii (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ}
    (hc : 0 < c) (hcp : c < pb) (hpb : D pb = 0) :
    IsGertnerMixedEqm D res tie c (gtMeasure (pb := pb) hc) (gtMeasure (pb := pb) hc) 0 0 ∧
      (∀ p, c ≤ p → p < pb → ((1 - gtCdf c pb p) * p - c) * D p = 0) ∧
      (gtMeasure (pb := pb) hc).real {pb} = c / pb ∧ 0 < c / pb := by
  have hP := gt_prob hc hcp
  have hle : ∀ q p, 0 ≤ q → gExpProfit D res tie c (gtMeasure (pb := pb) hc) D q p ≤ 0 :=
    fun q p hq => by rw [gExpProfit_eq R hnn _ hq]; exact gt_pay_le hc hcp R hnn hpb hq
  have hae : ∀ᵐ p ∂(gtMeasure (pb := pb) hc),
      gExpProfit D res tie c (gtMeasure (pb := pb) hc) D (D p) p = 0 := by
    filter_upwards [gt_ae_supp hc hcp] with p hp
    rw [gExpProfit_eq R hnn _ (hnn p)]
    exact gt_pay_supp hc hcp R hnn hpb hp.1 hp.2
  refine ⟨⟨hP, hP, hle, hae, hle, hae⟩, fun p h1 h2 => ?_, gt_single_pb hc hcp,
    div_pos hc (by linarith)⟩
  rw [(gtCdf_formula hc hcp).1 p h1 h2, sub_sub_cancel]
  have hp0 : p ≠ 0 := by linarith
  field_simp
  ring

/-- **Exercise 5.9 (iii)**, "do these results depend on the rationing rule?" (Tirole, p. 233):
no. Against `F` (the rival producing to meet demand at its price), the expected profit of every
`(q, p)` is the same for any two rules in `GertnerRule`: a firm that is undercut sells nothing,
because the rival serves everyone willing to pay its price, and the only common price with
positive probability is `p̄`, where demand is zero. -/
theorem exercise_5_9_iii_rationing {res' tie' : ℝ → ℝ → ℝ → ℝ} (R : GertnerRule D res tie)
    (R' : GertnerRule D res' tie') (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hcp : c < pb) (hpb : D pb = 0) {q p : ℝ} (hq : 0 ≤ q) :
    gExpProfit D res tie c (gtMeasure (pb := pb) hc) D q p =
      gExpProfit D res' tie' c (gtMeasure (pb := pb) hc) D q p := by
  have hP := gt_prob hc hcp
  rw [gExpProfit_eq R hnn _ hq, gExpProfit_eq R' hnn _ hq, gt_pay hc hcp R hnn hpb hq,
    gt_pay hc hcp R' hnn hpb hq]

/-- **Claim** (Tirole, §5.7.2.4, p. 233), "the expected price exceeds the competitive price
`c`", for the equilibrium of Exercise 5.9 (iii): `∫ p dF(p) > c`. (Gertner's uniqueness of the
mixed equilibrium is cited, not formalised.) -/
theorem claim_5_7_am {c pb : ℝ} (hc : 0 < c) (hcp : c < pb) :
    c < ∫ p, p ∂(gtMeasure (pb := pb) hc) := by
  have hP := gt_prob hc hcp
  have hsupp := gt_ae_supp hc hcp
  have hint : Integrable (fun p : ℝ => p) (gtMeasure (pb := pb) hc) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable pb ?_
    filter_upwards [hsupp] with p hp
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hp.1, hp.2]
  have hpos : 0 < ∫ p, (p - c) ∂(gtMeasure (pb := pb) hc) := by
    have hint2 : Integrable (fun p : ℝ => p - c) (gtMeasure (pb := pb) hc) :=
      hint.sub (integrable_const c)
    rw [integral_pos_iff_support_of_nonneg_ae _ hint2]
    · have hsub : ({pb} : Set ℝ) ⊆ Function.support fun p => p - c := by
        intro x hx
        rw [Set.mem_singleton_iff.1 hx, Function.mem_support]
        exact sub_ne_zero.2 hcp.ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      have h1 := gt_single_pb hc hcp
      rw [measureReal_def] at h1
      have h2 : 0 < c / pb := div_pos hc (by linarith)
      rw [← h1] at h2
      exact ENNReal.toReal_pos_iff.1 h2 |>.1
    · filter_upwards [hsupp] with p hp
      exact sub_nonneg.2 hp.1
  rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- **Claim** (Tirole, §5.7.2.4, p. 233): when both firms produce to meet demand at their own
prices `c < p₁ < p₂` (with `D(p₂) > 0`), the firm with the lower price supplies the whole market
and makes a positive profit, and the firm with the higher price makes a negative profit (it
produces and does not sell). -/
theorem claim_5_7_an (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c p1 p2 : ℝ}
    (hc : 0 < c) (hc1 : c < p1) (h12 : p1 < p2) (hD1 : 0 < D p1) (hD2 : 0 < D p2) :
    0 < gProfit D res tie c (D p1) p1 (D p2) p2 ∧
      gProfit D res tie c (D p2) p2 (D p1) p1 = -(c * D p2) ∧
      gProfit D res tie c (D p2) p2 (D p1) p1 < 0 := by
  have h1 := R.resid_le p1 (D p1) p2 h12 (hnn p1) le_rfl
  have h2 := R.resid_ge p1 (D p1) p2 h12 (hnn p1) le_rfl
  rw [sub_self, max_self] at h1
  have h0 : res p1 (D p1) p2 = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
  have e : gProfit D res tie c (D p2) p2 (D p1) p1 = -(c * D p2) := by
    unfold gProfit
    rw [gSales_gt h12, min_self, h0, min_eq_right (hnn p2)]
    ring
  refine ⟨?_, e, ?_⟩
  · rw [gProfit_undercut h12]
    exact mul_pos (sub_pos.2 hc1) hD1
  · rw [e]
    nlinarith [mul_pos hc hD2]

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Exercise 5.9 (i) for joint mixed strategies over `(q, p)`

Tirole, *The Theory of Industrial Organization*, §5.7.2.4, Exercise 5.9 (i), p. 233, and its
Answer, p. 236. In Gertner's simultaneous quantity–price game a mixed strategy is a probability
measure `σᵢ` on pairs `(q, p)`: output and price may be randomised jointly. `IsGertnerJointEqm`
is a mixed equilibrium in this strategy space (expected sales `gjSales`, payoff `gjProfit`);
the strategies of `IsGertnerMixedEqm` (price drawn from `μᵢ`, output `D(p)`) are the special case
`gjLift D μᵢ` (`isGertnerJointEqm_lift_iff`), and `exercise_5_9_i_mixed_of_joint` recovers
`exercise_5_9_i` from the general theorem.

* `gertnerJoint_values_eq`: in every joint equilibrium both firms earn the same payoff `V ≥ 0`
  (the Answer's "lowest prices" step), when the residual demand at the higher price is at most
  the demand at that price (`res pₗ s pₕ ≤ D(pₕ)`).
* `exercise_5_9_i_joint`: both firms make zero profit in every joint equilibrium in which neither
  firm produces less than the demand at its price with positive probability (`D(p) ≤ q` almost
  surely; output may be random and may exceed demand). The proof is the Answer's: lowest prices
  (`gj_bottom`), highest prices without a common atom (`gj_top_noatom`), and a common atom at the
  top (`gj_atom_point`: each firm then produces exactly `D(u)` and would have to win every tie).
* `exercise_5_9_i_joint_noCommonAtom`: zero profit in every joint equilibrium whose two price
  distributions have no common atom (output may then fall short of demand), when
  `res pₗ s pₕ ≤ D(pₕ)`. At the lowest price at which some firm under-produces, an
  under-producing pair earns only from residual demand left by rival under-production at still
  lower prices (`gj_under_point`), of which there is almost none (`gj_no_underproduction`).
* `exercise_5_9_i_joint_general`: zero profit in every joint equilibrium, under-production and
  common atoms allowed, for rules whose tie sales never exceed half the demand
  (`tie ≤ D(p)/2`; implied when tie sales do not depend on the rival's output,
  `gj_tie_half_of_indep`) and whose residual demand is at most the demand at the higher price
  and does not fall as that price falls. `gj_under_point_tie`: at any price, an under-producing
  pair earns only from rival under-production at lower prices. Efficient and proportional
  rationing with equal sharing at ties qualify (`exercise_5_9_i_joint_eff`,
  `exercise_5_9_i_joint_prop`).
* `exercise_5_9_i_joint_all_rules`: zero profit in every joint equilibrium for every rule in
  `GertnerRule` with `res pₗ s pₕ ≤ D(pₕ)`, with no restriction on ties or on how the residual
  varies with the price. Any under-producing pair earns at most
  `(p·Pr{pⱼ ≥ p} − c)q + p·(unserved rival demand below p)` (`gj_under_point_all`), while
  undercutting earns `(p·Pr{pⱼ ≥ p} − c)D(p)`. So under-production is bounded by a multiple of
  the rival's unserved demand below (`gj_under_bound_all`), and a descent on unserved demand
  (`gjUnserved`, `gj_no_underproduction_all`) shows that nobody under-produces.
* `gertnerJoint_pos_needs_underproduction`: a positive-profit joint equilibrium must have
  under-production (`q < D(p)`) with positive probability.

Departures: a joint strategy must give every pure deviation well-defined (integrable) expected
sales (`IsGertnerBR.integrable`; automatic for the lifted strategies), and the payoff-equality
and no-common-atom results assume `res pₗ s pₕ ≤ D(pₕ)` (consumers do not buy above their
valuation), which `GertnerRule` does not impose but efficient and proportional rationing satisfy.
-/

namespace TIO.ShortRunPriceCompetition

open MeasureTheory Filter Topology

variable {D : ℝ → ℝ} {res tie : ℝ → ℝ → ℝ → ℝ}

/-! ### Joint strategies -/

/-- Expected sales of the pure choice `(q, p)` when the rival plays the joint mixed strategy `σ`
over pairs `(qⱼ, pⱼ)`. -/
noncomputable def gjSales (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (σ : Measure (ℝ × ℝ))
    (q p : ℝ) : ℝ :=
  ∫ y, gSales D res tie q p y.1 y.2 ∂σ

/-- Expected profit of `(q, p)` against the joint mixed strategy `σ`: cost `cq` is paid whether
or not the output is sold. -/
noncomputable def gjProfit (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (σ : Measure (ℝ × ℝ))
    (q p : ℝ) : ℝ :=
  p * gjSales D res tie σ q p - c * q

variable (D res tie) in
/-- Firm `i`'s side of a joint mixed equilibrium: `σ` is a probability measure on pairs
`(q, p)` with `q ≥ 0` almost surely; against the rival's `σ'` every pure deviation `(q, p)` with
`q ≥ 0` has well-defined expected sales and earns at most `V`, and almost every pair drawn from
`σ` earns exactly `V`. -/
structure IsGertnerBR (c : ℝ) (σ σ' : Measure (ℝ × ℝ)) (V : ℝ) : Prop where
  /-- The strategy is a probability measure. -/
  prob : IsProbabilityMeasure σ
  /-- Outputs are nonnegative almost surely. -/
  nonneg : ∀ᵐ x ∂σ, 0 ≤ x.1
  /-- Expected sales against the rival are well defined. -/
  integrable : ∀ q p, 0 ≤ q → Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ'
  /-- No pure deviation earns more than `V`. -/
  le : ∀ q p, 0 ≤ q → gjProfit D res tie c σ' q p ≤ V
  /-- Almost every pair played earns `V`. -/
  ae_eq : ∀ᵐ x ∂σ, gjProfit D res tie c σ' x.1 x.2 = V

/-- A mixed-strategy equilibrium of Gertner's quantity–price game with joint strategies
`σ₁, σ₂` over `(q, p)` and equilibrium payoffs `V₁, V₂`. -/
def IsGertnerJointEqm (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (σ1 σ2 : Measure (ℝ × ℝ))
    (V1 V2 : ℝ) : Prop :=
  IsGertnerBR D res tie c σ1 σ2 V1 ∧ IsGertnerBR D res tie c σ2 σ1 V2

/-! ### Pointwise sales bounds -/

/-- Against a rival `(qⱼ, b)` that produces at least the demand `D(b)` at its price, a firm
choosing `(q, p)` sells at most `D(p)`, and nothing when undercut (no residual demand is left). -/
theorem gj_sales_full (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {q p qj b : ℝ}
    (hq : 0 ≤ q) (hf : D b ≤ qj) :
    gSales D res tie q p qj b ≤ D p ∧ (b < p → gSales D res tie q p qj b = 0) := by
  have hqj : 0 ≤ qj := (hnn b).trans hf
  have hlow : b < p → gSales D res tie q p qj b = 0 := by
    intro h
    have h1 := R.resid_le b (min qj (D b)) p h (le_min hqj (hnn b)) (min_le_right _ _)
    have h2 := R.resid_ge b (min qj (D b)) p h (le_min hqj (hnn b)) (min_le_right _ _)
    rw [min_eq_right hf] at h1 h2
    rw [sub_self, max_self] at h1
    have h0 : res b (D b) p = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
    rw [gSales_gt h, min_eq_right hf, h0, min_eq_right hq]
  refine ⟨?_, hlow⟩
  rcases lt_trichotomy p b with h | rfl | h
  · rw [gSales_lt h]; exact min_le_right _ _
  · rw [gSales_eq]
    have := R.tie_sum p q qj hq hqj
    have := R.tie_nonneg p qj q hqj hq
    linarith
  · rw [hlow h]; exact hnn p

/-- If the residual demand at the higher price never exceeds the demand at that price, sales
at price `p` never exceed `D(p)`. -/
theorem gj_sales_resD (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph) {q p qj b : ℝ}
    (hq : 0 ≤ q) (hqj : 0 ≤ qj) : gSales D res tie q p qj b ≤ D p := by
  rcases lt_trichotomy p b with h | rfl | h
  · rw [gSales_lt h]; exact min_le_right _ _
  · rw [gSales_eq]
    have := R.tie_sum p q qj hq hqj
    have := R.tie_nonneg p qj q hqj hq
    linarith
  · rw [gSales_gt h]
    exact (min_le_right _ _).trans (hresD b _ p h (le_min hqj (hnn b)) (min_le_right _ _))

/-- Efficient rationing never leaves more residual demand than the demand at the higher
price. -/
theorem gEffRes_le_D (hnn : ∀ p, 0 ≤ D p) (pl s ph : ℝ) (_ : pl < ph) (hs : 0 ≤ s)
    (_ : s ≤ D pl) : gEffRes D pl s ph ≤ D ph :=
  max_le (by linarith) (hnn ph)

/-- Proportional rationing never leaves more residual demand than the demand at the higher
price. -/
theorem propResid_le_D (hnn : ∀ p, 0 ≤ D p) (pl s ph : ℝ) (_ : pl < ph) (hs : 0 ≤ s)
    (_ : s ≤ D pl) : propResid D pl s ph ≤ D ph := by
  unfold propResid
  rcases (hnn pl).lt_or_eq with hD | hD
  · exact mul_le_of_le_one_right (hnn ph) (div_le_one_of_le₀ (by linarith) hD.le)
  · rw [← hD, div_zero, mul_zero]
    exact hnn ph

/-- Against a rival producing at least the demand at its price, sales at price `p` are at most
`q` when the rival's price is `≥ p` and zero otherwise. -/
theorem gj_sales_full_ind (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {q p qj b : ℝ}
    (hq : 0 ≤ q) (hf : D b ≤ qj) :
    gSales D res tie q p qj b ≤ (Set.Ici p).indicator (fun _ => q) b := by
  by_cases hb : p ≤ b
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hb)]
    exact (gSales_bounds R hnn hq ((hnn b).trans hf)).2
  · rw [Set.indicator_of_notMem (by simpa using hb), (gj_sales_full R hnn hq hf).2 (not_le.1 hb)]

/-- Undercutting pays in full: producing `D(x)` at price `x` sells `D(x)` whenever the rival's
price is above `x`. -/
theorem gj_sales_undercut (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {x qj b : ℝ}
    (hqj : 0 ≤ qj) : (Set.Ioi x).indicator (fun _ => D x) b ≤ gSales D res tie (D x) x qj b := by
  by_cases hb : x < b
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hb), gSales_lt hb, min_self]
  · rw [Set.indicator_of_notMem (by simpa using hb)]
    exact (gSales_bounds R hnn (hnn x) hqj).1

/-! ### Expected sales -/

/-- The price marginal `σ ∘ snd⁻¹` of a joint strategy gives the probability of a price set. -/
theorem gj_marg_real (σ : Measure (ℝ × ℝ)) {s : Set ℝ} (hs : MeasurableSet s) :
    (σ.map Prod.snd).real s = σ.real (Prod.snd ⁻¹' s) :=
  map_measureReal_apply measurable_snd hs

/-- Expected sales are between `0` and the output. -/
theorem gjSales_bounds (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {σ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure σ] (hσ : ∀ᵐ y ∂σ, 0 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ) :
    0 ≤ gjSales D res tie σ q p ∧ gjSales D res tie σ q p ≤ q := by
  have hb : ∀ᵐ y ∂σ, 0 ≤ gSales D res tie q p y.1 y.2 ∧ gSales D res tie q p y.1 y.2 ≤ q := by
    filter_upwards [hσ] with y hy using gSales_bounds R hnn hq hy
  refine ⟨integral_nonneg_of_ae (hb.mono fun y hy => hy.1), ?_⟩
  have := integral_mono_ae hi (integrable_const q) (hb.mono fun y hy => hy.2)
  simpa [gjSales] using this

/-- Expected sales are at most `D(p)` when sales are almost surely at most `D(p)`. -/
theorem gjSales_le_D {σ : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ] {q p : ℝ}
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ)
    (h : ∀ᵐ y ∂σ, gSales D res tie q p y.1 y.2 ≤ D p) : gjSales D res tie σ q p ≤ D p := by
  have := integral_mono_ae hi (integrable_const (D p)) h
  simpa [gjSales] using this

/-- Against a rival producing at least demand, expected sales at price `p` are at most
`q·Pr{pⱼ ≥ p}`. -/
theorem gjSales_le_Ici (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {σ : Measure (ℝ × ℝ)}
    (hf : ∀ᵐ y ∂σ, D y.2 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ) [IsFiniteMeasure σ] :
    gjSales D res tie σ q p ≤ q * (σ.map Prod.snd).real (Set.Ici p) := by
  have hm : MeasurableSet (Prod.snd ⁻¹' Set.Ici p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ici
  have hle : ∀ᵐ y ∂σ, gSales D res tie q p y.1 y.2 ≤
      (Prod.snd ⁻¹' Set.Ici p).indicator (fun _ => q) y := by
    filter_upwards [hf] with y hy
    have := gj_sales_full_ind R hnn (p := p) hq hy
    simpa [Set.indicator, Set.mem_preimage] using this
  have := integral_mono_ae hi ((integrable_const q).indicator hm) hle
  rw [integral_indicator_const _ hm, smul_eq_mul] at this
  rw [gj_marg_real σ measurableSet_Ici, mul_comm]
  exact this

/-- Expected sales of the undercutting choice `(D(x), x)` are at least `D(x)·Pr{pⱼ > x}`. -/
theorem gjSales_ge_Ioi (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {σ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure σ] (hσ : ∀ᵐ y ∂σ, 0 ≤ y.1) {x : ℝ}
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie (D x) x y.1 y.2) σ) :
    D x * (σ.map Prod.snd).real (Set.Ioi x) ≤ gjSales D res tie σ (D x) x := by
  have hm : MeasurableSet (Prod.snd ⁻¹' Set.Ioi x : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioi
  have hle : ∀ᵐ y ∂σ, (Prod.snd ⁻¹' Set.Ioi x).indicator (fun _ => D x) y ≤
      gSales D res tie (D x) x y.1 y.2 := by
    filter_upwards [hσ] with y hy
    have := gj_sales_undercut R hnn (x := x) (b := y.2) hy
    simpa [Set.indicator, Set.mem_preimage] using this
  have := integral_mono_ae ((integrable_const (D x)).indicator hm) hi hle
  rw [integral_indicator_const _ hm, smul_eq_mul] at this
  rw [gj_marg_real σ measurableSet_Ioi, mul_comm]
  exact this

/-! ### Payoff facts -/

/-- Producing nothing earns zero, so equilibrium payoffs are nonnegative. -/
theorem gj_value_nonneg (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p)
    {c V : ℝ} {σ σ' : Measure (ℝ × ℝ)} (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) : 0 ≤ V := by
  have h0 : gjSales D res tie σ' 0 0 = 0 := by
    unfold gjSales
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h'] with y hy
    have := gSales_bounds (a := 0) (b := y.2) R hnn le_rfl hy
    exact le_antisymm this.2 this.1
  have := E.le 0 0 le_rfl
  unfold gjProfit at this
  rw [h0] at this
  linarith

/-- Arithmetic of a positive payoff `ps − cq = V > 0` with sales `0 ≤ s ≤ q`, `s ≤ d`: the
price exceeds `c`, demand `d` is positive and `V ≤ (p − c)d`. -/
theorem gj_arith {c p q s d V : ℝ} (hc : 0 < c) (h0 : 0 ≤ s) (hq : s ≤ q) (hd : s ≤ d)
    (hV : 0 < V) (he : p * s - c * q = V) : c < p ∧ 0 < d ∧ V ≤ (p - c) * d := by
  have hp : 0 < p := by
    by_contra hp
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hp)) h0]
  have h1 : V ≤ (p - c) * s := by nlinarith
  have hcp : c < p := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) h0]
  refine ⟨hcp, ?_, h1.trans (mul_le_mul_of_nonneg_left hd (by linarith))⟩
  by_contra h
  have : s ≤ 0 := hd.trans (not_lt.1 h)
  nlinarith

/-- At almost every pair played with a positive payoff `V`, if sales never exceed demand,
the price exceeds `c`, demand is positive and `V ≤ (p − c)D(p)`. -/
theorem gj_point_pos (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ} (hc : 0 < c)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1)
    (hS : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤ D p) (hV : 0 < V) :
    ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2 := by
  filter_upwards [E.ae_eq, E.nonneg] with x hx hx0
  obtain ⟨b0, b1⟩ := gjSales_bounds R hnn h' hx0 (E.integrable x.1 x.2 hx0)
  exact gj_arith hc b0 b1 (gjSales_le_D (E.integrable x.1 x.2 hx0) (hS x.1 x.2 hx0)) hV hx

/-- Against a rival producing at least demand, almost every pair `(q, p)` played with a
positive payoff has `p·Pr{pⱼ ≥ p} > c`. -/
theorem gj_point_top (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ} (hc : 0 < c)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (hf' : ∀ᵐ y ∂σ', D y.2 ≤ y.1) (hV : 0 < V) :
    ∀ᵐ x ∂σ, c < x.2 * (σ'.map Prod.snd).real (Set.Ici x.2) := by
  have h' : ∀ᵐ y ∂σ', 0 ≤ y.1 := hf'.mono fun y hy => (hnn y.2).trans hy
  have hS : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    hf'.mono fun y hy => (gj_sales_full R hnn hq hy).1
  filter_upwards [E.ae_eq, E.nonneg, gj_point_pos R hnn hc E h' hS hV] with x hx hx0 hpos
  have hi := E.integrable x.1 x.2 hx0
  have hle := gjSales_le_Ici R hnn hf' hx0 hi
  obtain ⟨b0, b1⟩ := gjSales_bounds R hnn h' hx0 hi
  unfold gjProfit at hx
  have hp : 0 < x.2 := hc.trans hpos.1
  have hH : 0 ≤ (σ'.map Prod.snd).real (Set.Ici x.2) := measureReal_nonneg
  by_contra hcon
  nlinarith [mul_le_mul_of_nonneg_left hle hp.le, mul_nonneg hx0 (sub_nonneg.2 (not_lt.1 hcon))]

/-- The undercutting bound: for every `x ≥ 0`, `(x·Pr{pⱼ > x} − c)D(x) ≤ V`. -/
theorem gj_undercut (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ}
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) {x : ℝ} (hx : 0 ≤ x) :
    (x * (σ'.map Prod.snd).real (Set.Ioi x) - c) * D x ≤ V := by
  have hge := gjSales_ge_Ioi R hnn h' (E.integrable (D x) x (hnn x))
  have := E.le (D x) x (hnn x)
  unfold gjProfit at this
  nlinarith [mul_le_mul_of_nonneg_left hge hx]

/-! ### Lowest prices: equal payoffs -/

/-- If a property holds almost everywhere and `μ(s) ≠ 0`, it holds at some point of `s`. -/
theorem gj_exists_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂μ, P x) {s : Set α} (hs : μ s ≠ 0) : ∃ x ∈ s, P x := by
  by_contra hne
  push Not at hne
  exact hs (measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h))

/-- An almost-sure property of the price transfers to the price marginal. -/
theorem gj_ae_marg {σ : Measure (ℝ × ℝ)} {P : ℝ → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ x ∂σ, P x.2) : ∀ᵐ p ∂σ.map Prod.snd, P p :=
  (ae_map_iff measurable_snd.aemeasurable hP).2 h

/-- The lowest-price argument on a price distribution `ν`. Let `ℓ` be the bottom of the
support of `ν` (`ν(−∞, c] = 0` for some `c`). If `V ≤ g(p)` for `ν`-almost every `p` and
`g(p) ≤ W` at every price `p` below the support (`ν(−∞, p] = 0`), with `g` continuous, then
`V ≤ g(ℓ) ≤ W`. -/
theorem gj_bottom {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : Continuous g)
    {V W c : ℝ} (hc : ν (Set.Iic c) = 0) (hae : ∀ᵐ p ∂ν, V ≤ g p)
    (hW : ∀ p, ν (Set.Iic p) = 0 → g p ≤ W) : V ≤ W := by
  set S := {p | ν (Set.Iic p) = 0} with hS
  have hcS : c ∈ S := hc
  have hbdd : BddAbove S := by
    by_contra h
    have hall : ∀ p, ν (Set.Iic p) = 0 := fun p => by
      obtain ⟨s, hs, hps⟩ := not_bddAbove_iff.1 h p
      exact measure_mono_null (Set.Iic_subset_Iic.2 hps.le) hs
    have hT := tendsto_measure_Iic_atTop ν
    simp only [hall, measure_univ] at hT
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hT)
  have hbelow : ∀ p, p < sSup S → ν (Set.Iic p) = 0 := fun p hp => by
    obtain ⟨s, hs, hps⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact measure_mono_null (Set.Iic_subset_Iic.2 hps.le) hs
  have h1 : V ≤ g (sSup S) := by
    by_contra h1
    push Not at h1
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.1 ((hg.tendsto (sSup S)).eventually (gt_mem_nhds h1))
    have hne : ν (Set.Iic (sSup S + ε / 2)) ≠ 0 := fun h0 => by
      have := le_csSup hbdd (show sSup S + ε / 2 ∈ S from h0)
      linarith
    have hlow : ∀ᵐ p ∂ν, sSup S - ε / 2 < p :=
      ae_iff.2 (measure_mono_null (fun p hp => not_lt.1 hp) (hbelow _ (by linarith)))
    obtain ⟨p, hp, hpv, hpl⟩ := gj_exists_of_ae (hae.and hlow) hne
    have hp : p ≤ sSup S + ε / 2 := hp
    have : g p < V := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith
  have h2 : g (sSup S) ≤ W := by
    by_contra h2
    push Not at h2
    have hev : ∀ᶠ x in 𝓝[<] (sSup S), W < g x :=
      nhdsWithin_le_nhds ((hg.tendsto (sSup S)).eventually (lt_mem_nhds h2))
    obtain ⟨x, hx1, hx2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd (hW x (hbelow x hx2)) (not_le.2 hx1)
  linarith

/-- Exercise 5.9 (i), the lowest prices, for joint strategies: if firm 2 earns `V₂ > 0` and
its sales never exceed demand, then `V₂ ≤ V₁`: firm 1 can undercut firm 2's lowest prices,
where firm 2 earns at most `(p − c)D(p)`. -/
theorem gj_le_of_pos (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c V1 V2 : ℝ} (hc : 0 < c) {σ1 σ2 : Measure (ℝ × ℝ)}
    (E1 : IsGertnerBR D res tie c σ1 σ2 V1) (E2 : IsGertnerBR D res tie c σ2 σ1 V2)
    (hS : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p) (hV2 : 0 < V2) :
    V2 ≤ V1 := by
  have := E1.prob
  have := E2.prob
  have hpt := gj_point_pos R hnn hc E2 E1.nonneg hS hV2
  have hg : Continuous fun p => (p - c) * D p := (continuous_id.sub continuous_const).mul hcont
  refine gj_bottom (ν := σ2.map Prod.snd) hg (c := c) ?_ ?_ ?_
  · have := gj_ae_marg (σ := σ2) (P := fun p => c < p) measurableSet_Ioi
      (hpt.mono fun x hx => hx.1)
    exact measure_mono_null (fun p hp => not_lt.2 hp) (ae_iff.1 this)
  · exact gj_ae_marg (P := fun p => V2 ≤ (p - c) * D p)
      (measurableSet_le measurable_const hg.measurable) (hpt.mono fun x hx => hx.2.2)
  · intro p hp
    rw [Measure.map_apply measurable_snd measurableSet_Iic] at hp
    have hae : ∀ᵐ y ∂σ2, p < y.2 := ae_iff.2 (measure_mono_null (fun y hy => not_lt.1 hy) hp)
    have hES : gjSales D res tie σ2 (D p) p = D p := by
      unfold gjSales
      rw [integral_congr_ae (g := fun _ => D p)
        (hae.mono fun y hy => by simp only [gSales_lt hy, min_self])]
      simp
    have := E1.le (D p) p (hnn p)
    unfold gjProfit at this
    rw [hES] at this
    linarith

/-- **Exercise 5.9 (i), equal payoffs** (Tirole, pp. 233, 236), for joint mixed strategies over
`(q, p)`. If the residual demand at the higher price never exceeds the demand at that price
(`res pₗ s pₕ ≤ D(pₕ)`, true for efficient and proportional rationing), then in every joint
mixed equilibrium both firms earn the same payoff, and it is nonnegative. -/
theorem gertnerJoint_values_eq (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c : ℝ} (hc : 0 < c)
    {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ} (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) :
    V1 = V2 ∧ 0 ≤ V1 := by
  obtain ⟨E1, E2⟩ := E
  have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have h01 := gj_value_nonneg R hnn E1 E2.nonneg
  have h02 := gj_value_nonneg R hnn E2 E1.nonneg
  have a : 0 < V1 → V1 ≤ V2 := gj_le_of_pos R hcont hnn hc E2 E1 hS2
  have b : 0 < V2 → V2 ≤ V1 := gj_le_of_pos R hcont hnn hc E1 E2 hS1
  rcases h01.lt_or_eq with h | h
  · exact ⟨le_antisymm (a h) (b (h.trans_le (a h))), h01⟩
  · rcases h02.lt_or_eq with h' | h'
    · exact absurd (b h') (by linarith)
    · exact ⟨h.symm.trans h', h01⟩

/-! ### Highest prices -/

/-- The top of the support of a price distribution `ν` all of whose prices satisfy `c < p` and
`D(p) > 0`, with `D(p̄) = 0`: there is `u ≥ c` with `Pr{p ≥ x} > 0` for `x < u` and
`Pr{p > u} = 0`. -/
theorem gj_top_facts (hanti : Antitone D) {c pb : ℝ} (hpb : D pb = 0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hgood : ∀ᵐ p ∂ν, c < p ∧ 0 < D p) :
    ∃ u, c ≤ u ∧ (∀ p, p < u → 0 < ν.real (Set.Ici p)) ∧ ν (Set.Ioi u) = 0 := by
  set S := {p | 0 < ν.real (Set.Ici p)} with hS
  have hcS : c ∈ S := by
    have h0 : ν (Set.Iic c) = 0 := by
      refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hgood)
      exact fun h => absurd h.1 (not_lt.2 hp)
    have hs := ks_real_sum ν c
    have h1 : ν.real {c} = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h0)
    have h2 : ν.real (Set.Iio c) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null Set.Iio_subset_Iic_self h0)
    change 0 < ν.real (Set.Ici c)
    rw [ks_real_Ici]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨pb, fun p hp => ?_⟩
    by_contra hlt
    have h0 : ν (Set.Ici p) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hgood)
      intro h
      have : D x ≤ D pb := hanti ((not_le.1 hlt).le.trans hx)
      linarith [h.2]
    have : ν.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2 h0
    change 0 < ν.real (Set.Ici p) at hp
    linarith
  refine ⟨sSup S, le_csSup hbdd hcS, fun p hp => ?_, ?_⟩
  · obtain ⟨a, ha, hpa⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact lt_of_lt_of_le ha (measureReal_mono (Set.Ici_subset_Ici.2 hpa.le))
  · rw [ks_Ioi_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : sSup S + 1 / ((n : ℝ) + 1) ∉ S := fun h => by
      have := le_csSup hbdd h
      linarith
    have h0 : ν.real (Set.Ici (sSup S + 1 / ((n : ℝ) + 1))) = 0 :=
      le_antisymm (not_lt.1 hnot) measureReal_nonneg
    exact measure_mono_null Set.Ioi_subset_Ici_self ((measureReal_eq_zero_iff).1 h0)

/-- Exercise 5.9 (i), the highest prices without a rival atom: if firm 1's support reaches `u`,
the rival never charges `u` or more, and almost every price `p` firm 1 charges has
`p·Pr{pⱼ ≥ p} > c`, there is a contradiction (firm 1's prices near `u` almost never sell). -/
theorem gj_top_noatom {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) {ν1 ν2 : Measure ℝ}
    [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2]
    (hu1 : ∀ p, p < u → 0 < ν1.real (Set.Ici p)) (hIci : ν2 (Set.Ici u) = 0)
    (hpt : ∀ᵐ p ∂ν1, c < p * ν2.real (Set.Ici p)) : False := by
  have hu : 0 < u := by linarith
  have hT := tendsto_measure_iInter_atTop (μ := ν2)
    (s := fun n : ℕ => Set.Ici (u - 1 / ((n : ℝ) + 1)))
    (fun n => measurableSet_Ici.nullMeasurableSet)
    (fun n k hnk => Set.Ici_subset_Ici.2 (by
      have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
      linarith)) ⟨0, measure_ne_top _ _⟩
  rw [g9_Ici_iInter, hIci] at hT
  have hcu' : 0 < c / u := div_pos hc hu
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hcu'))).exists
  set p0 := u - 1 / ((n : ℝ) + 1) with hp0
  have hn' : ν2.real (Set.Ici p0) < c / u := ENNReal.toReal_lt_of_lt_ofReal hn
  have hp0u : p0 < u := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hnull : ν1 (Set.Ici p0) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hpt)
    intro hxv
    have hx : p0 ≤ x := hx
    have h1 : ν2.real (Set.Ici x) ≤ ν2.real (Set.Ici p0) :=
      measureReal_mono (Set.Ici_subset_Ici.2 hx)
    rcases le_or_gt x u with hxu | hxu
    · have h2 : u * ν2.real (Set.Ici p0) < c := by
        rwa [lt_div_iff₀ hu, mul_comm] at hn'
      nlinarith [mul_le_mul hxu h1 measureReal_nonneg hu.le]
    · have h0 : ν2.real (Set.Ici x) = 0 := (measureReal_eq_zero_iff).2
        (measure_mono_null (Set.Ici_subset_Ici.2 hxu.le) hIci)
      rw [h0, mul_zero] at hxv
      linarith
  have := hu1 p0 hp0u
  rw [(measureReal_eq_zero_iff).2 hnull] at this
  exact lt_irrefl _ this

/-- The undercutting bound in the limit: if `(x·Pr{pⱼ > x} − c)D(x) ≤ V` for all `x ≥ 0`, then
`(u·Pr{pⱼ = u} − c)D(u) ≤ V` for `u > 0` (undercut an atom at `u` slightly). -/
theorem gj_undercut_limit (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c V u : ℝ} (hu : 0 < u)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ x, 0 ≤ x → (x * ν.real (Set.Ioi x) - c) * D x ≤ V) :
    (u * ν.real {u} - c) * D u ≤ V := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun x => (x * ν.real {u} - c) * D x) (𝓝[<] u)
      (𝓝 ((u * ν.real {u} - c) * D u)) :=
    ((((continuous_id.mul continuous_const).sub continuous_const).mul hcont).tendsto u).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[<] u, V < (x * ν.real {u} - c) * D x ∧ 0 < x :=
    (hlim.eventually (lt_mem_nhds hlt)).and (nhdsWithin_le_nhds (lt_mem_nhds hu))
  obtain ⟨x, ⟨hx1, hx0⟩, hxu⟩ := (hev.and self_mem_nhdsWithin).exists
  have hxu : x < u := hxu
  have hmx : ν.real {u} ≤ ν.real (Set.Ioi x) :=
    measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hxu))
  have := h x hx0.le
  nlinarith [mul_le_mul_of_nonneg_left hmx (mul_nonneg hx0.le (hnn x))]

/-- A common atom at the top price `u`, against a rival producing at least demand. A pair
`(q, u)` earning `V > 0` when the rival never charges more than `u` must produce exactly
`q = D(u) > 0` and win every tie: almost every rival pair at price `u` leaves it the whole demand
`D(u)`. -/
theorem gj_atom_point (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V u q : ℝ}
    (hc : 0 < c) (hcu : c ≤ u) {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ']
    (E : IsGertnerBR D res tie c σ σ' V) (hf' : ∀ᵐ y ∂σ', D y.2 ≤ y.1) (hV : 0 < V)
    (hu' : σ'.map Prod.snd (Set.Ioi u) = 0)
    (hund : (u * (σ'.map Prod.snd).real {u} - c) * D u ≤ V) (hq : 0 ≤ q)
    (hqv : gjProfit D res tie c σ' q u = V) :
    q = D u ∧ 0 < D u ∧ ∀ᵐ y ∂σ', y.2 = u → gSales D res tie (D u) u y.1 y.2 = D u := by
  have hu : 0 < u := by linarith
  set A : Set (ℝ × ℝ) := Prod.snd ⁻¹' {u} with hA
  have hAm : MeasurableSet A := measurable_snd (measurableSet_singleton u)
  have hm : (σ'.map Prod.snd).real {u} = σ'.real A :=
    gj_marg_real σ' (measurableSet_singleton u)
  have hle_u : ∀ᵐ y ∂σ', y.2 ≤ u := by
    rw [Measure.map_apply measurable_snd measurableSet_Ioi] at hu'
    exact ae_iff.2 (measure_mono_null (fun y hy => not_le.1 hy) hu')
  have hbd : ∀ q', 0 ≤ q' → ∀ᵐ y ∂σ', gSales D res tie q' u y.1 y.2 ≤
      A.indicator (fun _ => min q' (D u)) y := by
    intro q' hq'
    filter_upwards [hf', hle_u] with y hy hyu
    rcases hyu.lt_or_eq with h | h
    · rw [(gj_sales_full R hnn hq' hy).2 h, Set.indicator_of_notMem (by simp [A, h.ne])]
    · rw [Set.indicator_of_mem (by simp [A, h])]
      exact le_min (gSales_bounds R hnn hq' ((hnn _).trans hy)).2 (gj_sales_full R hnn hq' hy).1
  have hES : ∀ q', 0 ≤ q' → gjSales D res tie σ' q' u ≤ σ'.real A * min q' (D u) := by
    intro q' hq'
    have := integral_mono_ae (E.integrable q' u hq') ((integrable_const _).indicator hAm)
      (hbd q' hq')
    rwa [integral_indicator_const _ hAm, smul_eq_mul] at this
  rw [hm] at hund
  have hm0 : 0 ≤ σ'.real A := measureReal_nonneg
  have hE := hES q hq
  unfold gjProfit at hqv
  have hDu0 := hnn u
  have hqD : q = D u := by
    rcases le_total q (D u) with h | h
    · rw [min_eq_left h] at hE
      have hk1 : V ≤ (u * σ'.real A - c) * q := by
        nlinarith [mul_le_mul_of_nonneg_left hE hu.le]
      have hk : 0 < u * σ'.real A - c := by
        by_contra hk
        nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hk)) hq]
      exact le_antisymm h (le_of_mul_le_mul_left (hund.trans hk1) hk)
    · rw [min_eq_right h] at hE
      have : c * q ≤ c * D u := by nlinarith [mul_le_mul_of_nonneg_left hE hu.le]
      exact le_antisymm (le_of_mul_le_mul_left this hc) h
  subst hqD
  rw [min_self] at hE
  have hge : σ'.real A * D u ≤ gjSales D res tie σ' (D u) u := by
    have : u * (σ'.real A * D u) ≤ u * gjSales D res tie σ' (D u) u := by nlinarith
    exact le_of_mul_le_mul_left this hu
  refine ⟨rfl, ?_, ?_⟩
  · by_contra h0
    have h0 : D u = 0 := le_antisymm (not_lt.1 h0) hDu0
    have e1 : σ'.real A * D u = 0 := by rw [h0, mul_zero]
    have e2 : c * D u = 0 := by rw [h0, mul_zero]
    nlinarith
  have hint := E.integrable (D u) u hDu0
  have hint1 : Integrable (A.indicator fun _ => D u) σ' := (integrable_const _).indicator hAm
  have hf0 : ∀ᵐ y ∂σ', (0 : ℝ × ℝ → ℝ) y ≤
      (fun y : ℝ × ℝ => A.indicator (fun _ => D u) y - gSales D res tie (D u) u y.1 y.2) y := by
    filter_upwards [hbd (D u) hDu0] with y hy
    rw [min_self] at hy
    simp only [Pi.zero_apply]
    linarith
  have hzero : ∫ y, (A.indicator (fun _ => D u) y - gSales D res tie (D u) u y.1 y.2) ∂σ' = 0 := by
    rw [integral_sub hint1 hint, integral_indicator_const _ hAm, smul_eq_mul]
    change σ'.real A * D u - gjSales D res tie σ' (D u) u = 0
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hf0 (hint1.sub hint)).1 hzero
  filter_upwards [hae] with y hy hyu
  have hyA : y ∈ A := by simp [A, hyu]
  simp only [Pi.zero_apply, Set.indicator_of_mem hyA] at hy
  linarith

/-- Exercise 5.9 (i), the highest prices, for joint strategies in which neither firm produces
less than demand: if both firms earn positive profits and firm 1's support reaches at least as
high (`u`) as firm 2's, there is a contradiction. Either firm 2 has no atom at `u` (firm 1's
prices near `u` almost never sell), or both have atoms at `u`; then each firm produces `D(u)`
there and would have to win every tie, which `tie(u, D(u), D(u)) ≤ D(u)/2` rules out. -/
theorem gj_top_contra (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c u V1 V2 : ℝ} (hc : 0 < c) {σ1 σ2 : Measure (ℝ × ℝ)}
    (E1 : IsGertnerBR D res tie c σ1 σ2 V1) (E2 : IsGertnerBR D res tie c σ2 σ1 V2)
    (hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1) (hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1) (hV1 : 0 < V1) (hV2 : 0 < V2)
    (hcu : c ≤ u) (hu1 : ∀ p, p < u → 0 < (σ1.map Prod.snd).real (Set.Ici p))
    (hu1' : σ1.map Prod.snd (Set.Ioi u) = 0) (hu2 : σ2.map Prod.snd (Set.Ioi u) = 0) :
    False := by
  have := E1.prob
  have := E2.prob
  have hu : 0 < u := by linarith
  have hmeas : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
      MeasurableSet {p : ℝ | c < p * ν.real (Set.Ici p)} := fun ν _ => by
    have hanti : Antitone fun p : ℝ => ν.real (Set.Ici p) := fun a b hab =>
      measureReal_mono (Set.Ici_subset_Ici.2 hab)
    exact measurableSet_lt measurable_const (measurable_id.mul hanti.measurable)
  have hpt1 : ∀ᵐ p ∂σ1.map Prod.snd, c < p * (σ2.map Prod.snd).real (Set.Ici p) :=
    gj_ae_marg (hmeas _ inferInstance) (gj_point_top R hnn hc E1 hf2 hV1)
  have hpt2 : ∀ᵐ p ∂σ2.map Prod.snd, c < p * (σ1.map Prod.snd).real (Set.Ici p) :=
    gj_ae_marg (hmeas _ inferInstance) (gj_point_top R hnn hc E2 hf1 hV2)
  rcases (measureReal_nonneg : 0 ≤ (σ2.map Prod.snd).real {u}).lt_or_eq with hm | hm
  · -- both firms have an atom at `u`
    have hm2 : σ2.map Prod.snd {u} ≠ 0 := fun h => by
      rw [measureReal_def, h, ENNReal.toReal_zero] at hm
      exact lt_irrefl _ hm
    obtain ⟨p, hp, hpv⟩ := gj_exists_of_ae hpt2 hm2
    rw [Set.mem_singleton_iff.1 hp] at hpv
    have hm1 : 0 < (σ1.map Prod.snd).real {u} := by
      have := ks_real_Ici (σ1.map Prod.snd) u
      rw [(measureReal_eq_zero_iff).2 hu1', add_zero] at this
      rw [← this]
      by_contra h0
      nlinarith [measureReal_nonneg (μ := σ1.map Prod.snd) (s := Set.Ici u)]
    have hund1 := gj_undercut_limit hcont hnn hu (fun x hx => gj_undercut R hnn E1 E2.nonneg hx)
    have hund2 := gj_undercut_limit hcont hnn hu (fun x hx => gj_undercut R hnn E2 E1.nonneg hx)
    have hA1 : σ1 (Prod.snd ⁻¹' {u}) ≠ 0 := by
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton u)]
      exact fun h => by
        rw [measureReal_def, h, ENNReal.toReal_zero] at hm1
        exact lt_irrefl _ hm1
    have hA2 : σ2 (Prod.snd ⁻¹' {u}) ≠ 0 := by
      rwa [← Measure.map_apply measurable_snd (measurableSet_singleton u)]
    obtain ⟨x, hx, hxv, hx0⟩ := gj_exists_of_ae (E1.ae_eq.and E1.nonneg) hA1
    have hx : x.2 = u := hx
    rw [hx] at hxv
    obtain ⟨-, hDu, hA⟩ := gj_atom_point R hnn hc hcu E1 hf2 hV1 hu2 hund1 hx0 hxv
    have hq2 : ∀ᵐ y ∂σ2, y.2 = u → y.1 = D u := by
      filter_upwards [E2.ae_eq, E2.nonneg] with y hy hy0 hyu
      rw [hyu] at hy
      exact (gj_atom_point R hnn hc hcu E2 hf1 hV2 hu1' hund2 hy0 hy).1
    obtain ⟨y, hy, hyA, hyq⟩ := gj_exists_of_ae (hA.and hq2) hA2
    have hy : y.2 = u := hy
    have h1 := hyA hy
    rw [hyq hy, hy, gSales_eq] at h1
    have := R.tie_sum u (D u) (D u) (hnn u) (hnn u)
    linarith
  · -- firm 2 has no atom at `u`
    have hIci : σ2.map Prod.snd (Set.Ici u) = 0 := by
      rw [← Set.Ioi_insert, Set.insert_eq]
      exact measure_union_null ((measureReal_eq_zero_iff).1 hm.symm) hu2
    exact gj_top_noatom hc hcu hu1 hIci hpt1

/-! ### Zero profit -/

/-- **Exercise 5.9 (i)** (Tirole, pp. 233, 236), for joint mixed strategies over `(q, p)`. In
the simultaneous quantity–price game with constant marginal cost `c > 0`, continuous
nonincreasing demand `D ≥ 0` with a choke price `D(p̄) = 0`, and any rationing rule in
`GertnerRule`: in every joint mixed equilibrium in which each firm almost surely produces at
least the demand at the price it charges (`D(p) ≤ q`; output may be random and may exceed
demand), both firms make zero profit. -/
theorem exercise_5_9_i_joint (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0)
    {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ} (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2)
    (hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1) (hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨E1, E2⟩ := E
  have := E1.prob
  have := E2.prob
  have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    hf1.mono fun y hy => (gj_sales_full R hnn hq hy).1
  have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    hf2.mono fun y hy => (gj_sales_full R hnn hq hy).1
  have h01 := gj_value_nonneg R hnn E1 E2.nonneg
  have h02 := gj_value_nonneg R hnn E2 E1.nonneg
  have a : 0 < V1 → V1 ≤ V2 := gj_le_of_pos R hcont hnn hc E2 E1 hS2
  have b : 0 < V2 → V2 ≤ V1 := gj_le_of_pos R hcont hnn hc E1 E2 hS1
  have hgm : MeasurableSet {p : ℝ | c < p ∧ 0 < D p} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const hcont.measurable)
  have both : 0 < V1 → 0 < V2 → False := by
    intro hV1 hV2
    have hg1 : ∀ᵐ p ∂σ1.map Prod.snd, c < p ∧ 0 < D p := gj_ae_marg hgm
      ((gj_point_pos R hnn hc E1 E2.nonneg hS2 hV1).mono fun x hx => ⟨hx.1, hx.2.1⟩)
    have hg2 : ∀ᵐ p ∂σ2.map Prod.snd, c < p ∧ 0 < D p := gj_ae_marg hgm
      ((gj_point_pos R hnn hc E2 E1.nonneg hS1 hV2).mono fun x hx => ⟨hx.1, hx.2.1⟩)
    obtain ⟨u1, hc1, hu1, hu1'⟩ := gj_top_facts hanti hpb hg1
    obtain ⟨u2, hc2, hu2, hu2'⟩ := gj_top_facts hanti hpb hg2
    rcases le_total u2 u1 with h | h
    · exact gj_top_contra R hcont hnn hc E1 E2 hf1 hf2 hV1 hV2 hc1 hu1 hu1'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu2')
    · exact gj_top_contra R hcont hnn hc E2 E1 hf2 hf1 hV2 hV1 hc2 hu2 hu2'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu1')
  rcases h01.lt_or_eq with hV1 | hV1
  · exact (both hV1 (hV1.trans_le (a hV1))).elim
  · rcases h02.lt_or_eq with hV2 | hV2
    · exact (both (hV2.trans_le (b hV2)) hV2).elim
    · exact ⟨hV1.symm, hV2.symm⟩

/-- A joint mixed equilibrium with a positive payoff must have under-production: some firm
produces less than the demand at its price (`q < D(p)`) with positive probability. -/
theorem gertnerJoint_pos_needs_underproduction (R : GertnerRule D res tie)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) (hV : V1 ≠ 0 ∨ V2 ≠ 0) :
    0 < σ1 {x | x.1 < D x.2} ∨ 0 < σ2 {x | x.1 < D x.2} := by
  by_contra h
  simp only [not_or, not_lt, nonpos_iff_eq_zero] at h
  have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h.1)
  have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h.2)
  obtain ⟨h1, h2⟩ := exercise_5_9_i_joint R hcont hanti hnn hc hpb E hf1 hf2
  rcases hV with hV | hV <;> contradiction

/-! ### Under-production without common atoms -/

/-- Under-production at a price where the rival has no atom. If `(q, p)` with `0 ≤ q < D(p)`
and `p > 0` earns `V`, and the rival charges `p` with probability zero, then raising output to
`D(p)` at the same price shows `p·Pr{pⱼ > p} ≤ c`, so the pair earns only from residual demand
left by rival under-production at lower prices:
`V ≤ p·q·Pr{qⱼ < D(pⱼ), pⱼ < p}`. -/
theorem gj_under_point (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (hD : Measurable D)
    {c V : ℝ} {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ']
    (E : IsGertnerBR D res tie c σ σ' V) (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q)
    (hqD : q < D p) (hp : 0 < p) (hat : σ'.map Prod.snd {p} = 0)
    (hqv : gjProfit D res tie c σ' q p = V) :
    V ≤ p * q * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) := by
  set U : Set (ℝ × ℝ) := {y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p with hU
  have hUm : MeasurableSet U :=
    (measurableSet_lt measurable_fst (hD.comp measurable_snd)).inter
      (measurable_snd measurableSet_Iio)
  set B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Set.Ioi p with hB
  have hBm : MeasurableSet B := measurable_snd measurableSet_Ioi
  have hne : ∀ᵐ y ∂σ', y.2 ≠ p := by
    rw [Measure.map_apply measurable_snd (measurableSet_singleton p)] at hat
    exact ae_iff.2 (measure_mono_null (fun y hy => not_not.1 hy) hat)
  have hD0 : 0 ≤ D p := hnn p
  have hup : ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤
      B.indicator (fun _ => q) y + U.indicator (fun _ => q) y := by
    filter_upwards [h', hne] with y hy hyp
    rcases lt_or_gt_of_ne hyp with h | h
    · have hBy : y ∉ B := fun hm => absurd (hm : p < y.2) (not_lt.2 h.le)
      rw [Set.indicator_of_notMem hBy, zero_add]
      by_cases hUy : y.1 < D y.2
      · rw [Set.indicator_of_mem (show y ∈ U from ⟨hUy, h⟩)]
        exact (gSales_bounds R hnn hq hy).2
      · rw [Set.indicator_of_notMem (fun hm => hUy hm.1),
          (gj_sales_full R hnn hq (not_lt.1 hUy)).2 h]
    · rw [Set.indicator_of_mem (show y ∈ B from h), gSales_lt h]
      have : 0 ≤ U.indicator (fun _ => q) y := Set.indicator_nonneg (fun _ _ => hq) y
      linarith [min_le_left q (D p)]
  have hgain : ∀ᵐ y ∂σ', B.indicator (fun _ => D p - q) y ≤
      gSales D res tie (D p) p y.1 y.2 - gSales D res tie q p y.1 y.2 := by
    filter_upwards [hne] with y hyp
    rcases lt_or_gt_of_ne hyp with h | h
    · have hBy : y ∉ B := fun hm => absurd (hm : p < y.2) (not_lt.2 h.le)
      rw [Set.indicator_of_notMem hBy, gSales_gt h, gSales_gt h, sub_nonneg]
      exact min_le_min_right _ hqD.le
    · rw [Set.indicator_of_mem (show y ∈ B from h), gSales_lt h, gSales_lt h, min_self,
        min_eq_left hqD.le]
  have hiq := E.integrable q p hq
  have hiD := E.integrable (D p) p hD0
  have hI1 : gjSales D res tie σ' q p ≤ σ'.real B * q + σ'.real U * q := by
    have := integral_mono_ae hiq
      (((integrable_const q).indicator hBm).add ((integrable_const q).indicator hUm)) hup
    rwa [integral_add' ((integrable_const q).indicator hBm) ((integrable_const q).indicator hUm),
      integral_indicator_const _ hBm, integral_indicator_const _ hUm, smul_eq_mul,
      smul_eq_mul] at this
  have hI2 : σ'.real B * (D p - q) ≤
      gjSales D res tie σ' (D p) p - gjSales D res tie σ' q p := by
    have := integral_mono_ae ((integrable_const (D p - q)).indicator hBm) (hiD.sub hiq) hgain
    rwa [integral_indicator_const _ hBm, smul_eq_mul, integral_sub' hiD hiq] at this
  have hdev := E.le (D p) p hD0
  unfold gjProfit at hdev hqv
  have hk : p * σ'.real B ≤ c := by
    have h1 : p * σ'.real B * (D p - q) ≤ c * (D p - q) := by
      nlinarith [mul_le_mul_of_nonneg_left hI2 hp.le]
    exact le_of_mul_le_mul_right h1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hI1 hp.le, mul_le_mul_of_nonneg_left hk hq]

/-- If the two price distributions have no common atom, almost every price firm `i` charges is
charged by the rival with probability zero (the rival's atoms are countable). -/
theorem gj_ae_not_atom {σ σ' : Measure (ℝ × ℝ)} [IsFiniteMeasure σ']
    (hna : ∀ p, σ.map Prod.snd {p} = 0 ∨ σ'.map Prod.snd {p} = 0) :
    ∀ᵐ x ∂σ, σ'.map Prod.snd {x.2} = 0 := by
  have hA : {p : ℝ | 0 < σ'.map Prod.snd {p}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun p => measurableSet_singleton p)
      (fun a b hab => Set.disjoint_singleton.2 hab)
  have h0 : σ.map Prod.snd {p : ℝ | 0 < σ'.map Prod.snd {p}} = 0 := by
    rw [← Set.biUnion_of_singleton {p : ℝ | 0 < σ'.map Prod.snd {p}}, measure_biUnion_null_iff hA]
    intro p hp
    exact (hna p).resolve_right (ne_of_gt hp)
  rw [Measure.map_apply measurable_snd hA.measurableSet] at h0
  exact ae_iff.2 (measure_mono_null (fun x hx => pos_iff_ne_zero.2 hx) h0)

/-- Almost every under-producing pair of firm `i` earns at most `p̄·D(c)` times the
probability that the rival under-produces at a lower price (when the rival has no atom at the
pair's price). -/
theorem gj_under_bound (R : GertnerRule D res tie) (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ} (hc : 0 < c) (hpb : D pb = 0)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) (hpos : ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)
    (hat : ∀ᵐ x ∂σ, σ'.map Prod.snd {x.2} = 0) :
    ∀ᵐ x ∂σ, x.1 < D x.2 →
      V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2) := by
  filter_upwards [E.ae_eq, E.nonneg, hpos, hat] with x hx hx0 hxp hxa hxU
  have hp : 0 < x.2 := hc.trans hxp.1
  have h1 := gj_under_point R hnn hcont.measurable E h' hx0 hxU hp hxa hx
  have hxpb : x.2 ≤ pb := by
    by_contra h
    have : D x.2 ≤ D pb := hanti (not_le.1 h).le
    linarith [hxp.2.1]
  have hxDc : x.1 ≤ D c := hxU.le.trans (hanti hxp.1.le)
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hxpb hxDc hx0 (by linarith))
    measureReal_nonneg)

/-- `(−∞, m) = ⋃ₙ (−∞, m − 1/(n + 1))`. -/
theorem gj_Iio_iUnion (m : ℝ) : Set.Iio m = ⋃ n : ℕ, Set.Iio (m - 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [Set.mem_Iio, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- `⋂ₙ (−∞, m + 1/(n + 1)) = (−∞, m]`. -/
theorem gj_Iio_iInter (m : ℝ) : ⋂ n : ℕ, Set.Iio (m + 1 / ((n : ℝ) + 1)) = Set.Iic m := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
    linarith [h n]
  · intro h n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **The descent: no under-production.** Suppose the residual demand at the higher price is
at most the demand there, both firms earn `V > 0`, and almost every under-producing pair of each
firm earns at most `p̄·D(c)` times the probability that the rival under-produces at a lower
price (`gj_under_bound` without common atoms, `gj_under_bound_tie` under the tie and residual
restrictions). Then neither firm under-produces with positive probability: just above the lowest
price `m` at which some firm under-produces, there is almost no rival under-production below. -/
theorem gj_no_underproduction (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} (E1 : IsGertnerBR D res tie c σ1 σ2 V)
    (E2 : IsGertnerBR D res tie c σ2 σ1 V) (hV : 0 < V)
    (hk1 : ∀ᵐ x ∂σ1, x.1 < D x.2 →
      V ≤ pb * D c * σ2.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2))
    (hk2 : ∀ᵐ x ∂σ2, x.1 < D x.2 →
      V ≤ pb * D c * σ1.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2)) :
    σ1 {x | x.1 < D x.2} = 0 ∧ σ2 {x | x.1 < D x.2} = 0 := by
  have := E1.prob
  have := E2.prob
  set U : Set (ℝ × ℝ) := {x | x.1 < D x.2} with hU
  have hUm : MeasurableSet U :=
    measurableSet_lt measurable_fst (hcont.measurable.comp measurable_snd)
  have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have hp1 := gj_point_pos R hnn hc E1 E2.nonneg hS2 hV
  have hp2 := gj_point_pos R hnn hc E2 E1.nonneg hS1 hV
  -- the constant `K = p̄·D(c)` is positive
  obtain ⟨x0, -, hx0⟩ := gj_exists_of_ae hp1 (s := Set.univ) (by simp)
  have hK : 0 < pb * D c := by
    have hDc : 0 < D c := hx0.2.1.trans_le (hanti hx0.1.le)
    have hpbc : c < pb := by
      by_contra h
      have : D x0.2 ≤ D pb := hanti ((not_lt.1 h).trans hx0.1.le)
      linarith [hx0.2.1]
    exact mul_pos (hc.trans hpbc) hDc
  -- prices are almost surely in `(c, p̄)`
  have hlo : ∀ {σ : Measure (ℝ × ℝ)}, (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) →
      σ (U ∩ Prod.snd ⁻¹' Set.Iio c) = 0 := fun h =>
    measure_mono_null (t := {x | ¬(c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)})
      (fun x hx h' => absurd h'.1 (not_lt.2 (hx.2 : x.2 < c).le)) (ae_iff.1 h)
  have hhi : ∀ {σ : Measure (ℝ × ℝ)}, (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) →
      σ U ≤ σ (U ∩ Prod.snd ⁻¹' Set.Iio pb) := fun {σ} h => by
    have h0 : σ (U \ Prod.snd ⁻¹' Set.Iio pb) = 0 :=
      measure_mono_null (t := {x | ¬(c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)})
        (fun x hx h' => hx.2 (show x.2 < pb by
          by_contra hp
          have : D x.2 ≤ D pb := hanti (not_lt.1 hp)
          linarith [h'.2.1])) (ae_iff.1 h)
    calc σ U ≤ σ (U ∩ Prod.snd ⁻¹' Set.Iio pb) + σ (U \ Prod.snd ⁻¹' Set.Iio pb) :=
          measure_le_inter_add_sdiff _ _ _
      _ = σ (U ∩ Prod.snd ⁻¹' Set.Iio pb) := by rw [h0, add_zero]
  by_contra hcon
  set W : ℝ → ENNReal := fun p => σ1 (U ∩ Prod.snd ⁻¹' Set.Iio p) +
    σ2 (U ∩ Prod.snd ⁻¹' Set.Iio p) with hW
  have hWmono : Monotone W := fun a b hab => add_le_add
    (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.Iio_subset_Iio hab))))
    (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.Iio_subset_Iio hab))))
  set S := {p | W p = 0} with hS
  have hcS : c ∈ S := by
    change W c = 0
    rw [hW]
    simp only [hlo hp1, hlo hp2, add_zero]
  have hpbS : W pb ≠ 0 := by
    intro h
    rw [hW, add_eq_zero] at h
    exact hcon ⟨le_antisymm ((hhi hp1).trans h.1.le) zero_le,
      le_antisymm ((hhi hp2).trans h.2.le) zero_le⟩
  have hbdd : BddAbove S := ⟨pb, fun s hs => by
    by_contra h
    exact hpbS (le_antisymm ((hWmono (not_le.1 h).le).trans_eq hs) zero_le)⟩
  set m := sSup S with hm
  have hbelow : ∀ p, p < m → W p = 0 := fun p hp => by
    obtain ⟨s, hs, hps⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact le_antisymm ((hWmono hps.le).trans_eq hs) zero_le
  have hWm : W m = 0 := by
    have hset : U ∩ Prod.snd ⁻¹' Set.Iio m =
        ⋃ n : ℕ, U ∩ Prod.snd ⁻¹' Set.Iio (m - 1 / ((n : ℝ) + 1)) := by
      rw [gj_Iio_iUnion m, Set.preimage_iUnion, Set.inter_iUnion]
    have hn : ∀ n : ℕ, W (m - 1 / ((n : ℝ) + 1)) = 0 := fun n =>
      hbelow _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := (by positivity); linarith)
    rw [hW]
    simp only
    rw [hset, measure_iUnion_null fun n => (add_eq_zero.1 (hn n)).1,
      measure_iUnion_null fun n => (add_eq_zero.1 (hn n)).2, add_zero]
  have hWm1 : σ1 (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 := (add_eq_zero.1 hWm).1
  have hWm2 : σ2 (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 := (add_eq_zero.1 hWm).2
  -- no under-production atom at `m`
  have hatom : ∀ {σ σ' : Measure (ℝ × ℝ)}, σ' (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 →
      (∀ᵐ x ∂σ, x.1 < D x.2 →
        V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2)) →
      σ (U ∩ Prod.snd ⁻¹' {m}) = 0 := fun h0 hk => by
    by_contra hne
    obtain ⟨x, hx, hxv⟩ := gj_exists_of_ae hk hne
    have hxm : x.2 = m := hx.2
    have := hxv hx.1
    rw [hxm, measureReal_def, h0, ENNReal.toReal_zero, mul_zero] at this
    linarith
  have hIic : ∀ {σ : Measure (ℝ × ℝ)}, σ (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 →
      σ (U ∩ Prod.snd ⁻¹' {m}) = 0 → σ (U ∩ Prod.snd ⁻¹' Set.Iic m) = 0 := fun h1 h2 => by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h2)
    rcases (show x.2 ≤ m from hx.2).lt_or_eq with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  have hI1 := hIic hWm1 (hatom hWm2 hk1)
  have hI2 := hIic hWm2 (hatom hWm1 hk2)
  -- continuity from above
  have hT : ∀ σ : Measure (ℝ × ℝ), IsFiniteMeasure σ → σ (U ∩ Prod.snd ⁻¹' Set.Iic m) = 0 →
      Tendsto (fun n : ℕ => σ (U ∩ Prod.snd ⁻¹' Set.Iio (m + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 0) := fun σ _ h0 => by
    have := tendsto_measure_iInter_atTop (μ := σ)
      (s := fun n : ℕ => U ∩ Prod.snd ⁻¹' Set.Iio (m + 1 / ((n : ℝ) + 1)))
      (fun n => (hUm.inter (measurable_snd measurableSet_Iio)).nullMeasurableSet)
      (fun n k hnk => Set.inter_subset_inter_right _ (Set.preimage_mono (Set.Iio_subset_Iio (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        linarith)))) ⟨0, measure_ne_top _ _⟩
    rwa [← Set.inter_iInter, ← Set.preimage_iInter, gj_Iio_iInter, h0] at this
  have hε : (0 : ENNReal) < ENNReal.ofReal (V / (pb * D c)) := ENNReal.ofReal_pos.2 (div_pos hV hK)
  obtain ⟨n, hn1, hn2⟩ := (((hT σ1 inferInstance hI1).eventually (gt_mem_nhds hε)).and
    ((hT σ2 inferInstance hI2).eventually (gt_mem_nhds hε))).exists
  set p1 := m + 1 / ((n : ℝ) + 1) with hp1def
  have hmp1 : m < p1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hp1S : W p1 ≠ 0 := fun h => by
    have := le_csSup hbdd (show p1 ∈ S from h)
    linarith
  have hlt : ∀ σ' : Measure (ℝ × ℝ), IsFiniteMeasure σ' →
      σ' (U ∩ Prod.snd ⁻¹' Set.Iio p1) < ENNReal.ofReal (V / (pb * D c)) →
      ∀ σ : Measure (ℝ × ℝ), σ (U ∩ Prod.snd ⁻¹' Set.Iio p1) ≠ 0 →
      (∀ᵐ x ∂σ, x.1 < D x.2 →
        V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2)) → False :=
    fun σ' _ hsmall σ hne hk => by
    obtain ⟨x, hx, hxv⟩ := gj_exists_of_ae hk hne
    have h1 := hxv hx.1
    have h2 : σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2) ≤
        σ'.real (U ∩ Prod.snd ⁻¹' Set.Iio p1) :=
      measureReal_mono (Set.inter_subset_inter_right _
        (Set.preimage_mono (Set.Iio_subset_Iio (show x.2 < p1 from hx.2).le)))
    have h3 : σ'.real (U ∩ Prod.snd ⁻¹' Set.Iio p1) < V / (pb * D c) :=
      ENNReal.toReal_lt_of_lt_ofReal hsmall
    rw [lt_div_iff₀ hK] at h3
    nlinarith [mul_le_mul_of_nonneg_left h2 hK.le]
  have hor : σ1 (U ∩ Prod.snd ⁻¹' Set.Iio p1) ≠ 0 ∨ σ2 (U ∩ Prod.snd ⁻¹' Set.Iio p1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hp1S
    change σ1 (U ∩ Prod.snd ⁻¹' Set.Iio p1) + σ2 (U ∩ Prod.snd ⁻¹' Set.Iio p1) = 0
    rw [h.1, h.2, add_zero]
  rcases hor with h | h
  · exact hlt σ2 inferInstance hn2 σ1 h hk1
  · exact hlt σ1 inferInstance hn1 σ2 h hk2

/-- **Exercise 5.9 (i) without common atoms** (Tirole, pp. 233, 236), for joint mixed
strategies over `(q, p)`. With `c > 0`, continuous nonincreasing demand `D ≥ 0`, a choke price
`D(p̄) = 0`, any rationing rule in `GertnerRule` whose residual demand at the higher price is at
most the demand there: in every joint mixed equilibrium whose two price distributions have no
common atom, both firms make zero profit. Output may be random and may fall short of demand. -/
theorem exercise_5_9_i_joint_noCommonAtom (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2)
    (hna : ∀ p, σ1.map Prod.snd {p} = 0 ∨ σ2.map Prod.snd {p} = 0) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨heq, h0⟩ := gertnerJoint_values_eq R hresD hcont hnn hc E
  rcases h0.lt_or_eq with hV | hV
  · exfalso
    obtain ⟨E1, E2⟩ := E
    rw [← heq] at E2
    have := E1.prob
    have := E2.prob
    have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hk1 := gj_under_bound R hcont hanti hnn hc hpb E1 E2.nonneg
      (gj_point_pos R hnn hc E1 E2.nonneg hS2 hV) (gj_ae_not_atom hna)
    have hk2 := gj_under_bound R hcont hanti hnn hc hpb E2 E1.nonneg
      (gj_point_pos R hnn hc E2 E1.nonneg hS1 hV) (gj_ae_not_atom fun p => (hna p).symm)
    obtain ⟨h1, h2⟩ := gj_no_underproduction R hresD hcont hanti hnn hc hpb E1 E2 hV hk1 hk2
    have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h1)
    have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h2)
    have := (exercise_5_9_i_joint R hcont hanti hnn hc hpb ⟨E1, E2⟩ hf1 hf2).1
    linarith
  · exact ⟨hV.symm, heq ▸ hV.symm⟩

/-! ### Full generality under the tie and residual restrictions -/

/-- The arithmetic of an under-producing pair `0 ≤ q < d` at a price `p > 0` that the rival
charges with probability `a` and exceeds with probability `b`, when tie sales are at most
`min(q, d/2)`: if `(p(a + b) − c)d + pZ ≤ V` (undercutting) and
`V ≤ p(bq + a·min(q, d/2) + Z) − cq` (the pair's payoff), then `V ≤ pZ`. -/
theorem gj_tie_arith {p a b c q d Z V : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hq : 0 ≤ q) (hqd : q < d)
    (hlow : (p * (a + b) - c) * d + p * Z ≤ V)
    (hup : V ≤ p * (b * q + a * min q (d / 2) + Z) - c * q) : V ≤ p * Z := by
  rcases le_total q (d / 2) with h | h
  · rw [min_eq_left h] at hup
    by_cases hk : p * (a + b) - c ≤ 0
    · nlinarith [mul_nonneg (neg_nonneg.2 hk) hq]
    · push Not at hk
      nlinarith [mul_lt_mul_of_pos_left hqd hk]
  · rw [min_eq_right h] at hup
    rcases le_or_gt 0 (p * b - c) with hk | hk
    · have h1 : 0 ≤ (p * b - c) * (d - q) := mul_nonneg hk (by linarith)
      have h2 : 0 ≤ p * a * d := mul_nonneg (mul_nonneg hp.le ha) (by linarith)
      have hpad : p * a * d = 0 := by nlinarith
      have hpb : (p * b - c) * (d - q) = 0 := by nlinarith
      have hpb' : p * b - c = 0 := by
        rcases mul_eq_zero.1 hpb with h3 | h3
        · exact h3
        · exact absurd h3 (by linarith)
      have e : p * (b * q + a * (d / 2) + Z) - c * q = (p * b - c) * q + p * a * d / 2 + p * Z := by
        ring
      rw [e, hpb', hpad] at hup
      linarith
    · have h3 : (p * b - c) * (q - d / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hk.le (by linarith)
      nlinarith

/-- Sales bound at an under-producing price `p` (`q ≤ D(p)`): at most `q` when the rival is
above, at most `min(q, D(p)/2)` at a tie (under the half-share cap on ties), and the actual
sales when the rival is below. -/
theorem gj_sales_tie_up (R : GertnerRule D res tie)
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2) {q p qj b : ℝ} (hq : 0 ≤ q)
    (hqj : 0 ≤ qj) :
    gSales D res tie q p qj b ≤ (Set.Ioi p).indicator (fun _ => q) b +
      ({p} : Set ℝ).indicator (fun _ => min q (D p / 2)) b +
      (Set.Iio p).indicator (fun b' => gSales D res tie q p qj b') b := by
  rcases lt_trichotomy b p with h | rfl | h
  · rw [Set.indicator_of_notMem (by simp [h.le]), Set.indicator_of_notMem (by simp [h.ne]),
      Set.indicator_of_mem (Set.mem_Iio.2 h)]
    simp
  · rw [Set.indicator_of_notMem (by simp), Set.indicator_of_mem (Set.mem_singleton b),
      Set.indicator_of_notMem (by simp), gSales_eq]
    simp only [zero_add, add_zero]
    exact le_min (R.tie_le b q qj hq hqj) (htie b q qj hq hqj)
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), Set.indicator_of_notMem (by simp [h.ne']),
      Set.indicator_of_notMem (by simp [h.le]), gSales_lt h]
    simp only [add_zero]
    exact min_le_left _ _

/-- Undercutting an under-producing pair: if `0 ≤ q ≤ D(p)`, `p' < p` and the residual demand
does not fall as the higher price falls, producing `D(p')` at `p'` sells `D(p')` when the rival
is above `p'`, and at least what `(q, p)` sells when the rival is below `p'`; the rival's prices
in `[p', p)` cost at most `q`. -/
theorem gj_sales_tie_low (R : GertnerRule D res tie) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    {q p p' qj b : ℝ} (hq : 0 ≤ q) (hqD : q ≤ D p) (hp' : p' < p) (hqj : 0 ≤ qj) :
    (Set.Ioi p').indicator (fun _ => D p') b +
        (Set.Iio p).indicator (fun b' => gSales D res tie q p qj b') b -
        (Set.Ico p' p).indicator (fun _ => q) b ≤ gSales D res tie (D p') p' qj b := by
  have hb := gSales_bounds (a := p) (b := b) R hnn hq hqj
  have hb' := gSales_bounds (a := p') (b := b) R hnn (hnn p') hqj
  rcases lt_trichotomy b p' with h | rfl | h
  · rw [Set.indicator_of_notMem (by simp [h.le]),
      Set.indicator_of_mem (Set.mem_Iio.2 (h.trans hp')),
      Set.indicator_of_notMem (by simp [h]), gSales_gt h, gSales_gt (h.trans hp')]
    simp only [zero_add, sub_zero]
    exact min_le_min (hqD.trans (hanti hp'.le))
      (hresmono b _ p' p h hp'.le (le_min hqj (hnn b)) (min_le_right _ _))
  · rw [Set.indicator_of_notMem (by simp), Set.indicator_of_mem (Set.mem_Iio.2 hp'),
      Set.indicator_of_mem (Set.mem_Ico.2 ⟨le_rfl, hp'⟩)]
    linarith [hb.2, hb'.1]
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), gSales_lt h, min_self]
    by_cases hbp : b < p
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hbp),
        Set.indicator_of_mem (Set.mem_Ico.2 ⟨h.le, hbp⟩)]
      linarith [hb.2]
    · rw [Set.indicator_of_notMem (by simpa using hbp), Set.indicator_of_notMem (by simp [hbp])]
      simp

/-- **Under-production at any price, under the tie and residual restrictions.** Suppose tie
sales never exceed half the demand (`tie(p, qᵢ, qⱼ) ≤ D(p)/2`) and the residual demand does not
fall as the higher price falls. If `(q, p)` with `0 ≤ q < D(p)` and `p > 0` earns `V`, then
`V ≤ p·q·Pr{qⱼ < D(pⱼ), pⱼ < p}`, whether or not the rival has an atom at `p`: undercutting `p`
slightly earns `(p·Pr{pⱼ ≥ p} − c)D(p)` plus at least the pair's residual sales, while at a tie
the pair sells at most `min(q, D(p)/2)`. -/
theorem gj_under_point_tie (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2) {c V : ℝ}
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q) (hqD : q < D p) (hp : 0 < p)
    (hqv : gjProfit D res tie c σ' q p = V) :
    V ≤ p * q * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) := by
  have hLm : MeasurableSet (Prod.snd ⁻¹' Set.Iio p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Iio
  have hUm : MeasurableSet ({y : ℝ × ℝ | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) :=
    (measurableSet_lt measurable_fst (hcont.measurable.comp measurable_snd)).inter hLm
  have hAm : MeasurableSet (Prod.snd ⁻¹' {p} : Set (ℝ × ℝ)) :=
    measurable_snd (measurableSet_singleton p)
  have hBm : MeasurableSet (Prod.snd ⁻¹' Set.Ioi p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioi
  have hiq := E.integrable q p hq
  have hiL : Integrable ((Prod.snd ⁻¹' Set.Iio p).indicator
      fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ' := hiq.indicator hLm
  set Z := ∫ y, (Prod.snd ⁻¹' Set.Iio p).indicator
    (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y ∂σ' with hZ
  set a := (σ'.map Prod.snd).real {p} with ha
  set b := (σ'.map Prod.snd).real (Set.Ioi p) with hb
  have ha0 : 0 ≤ a := measureReal_nonneg
  -- the pair's payoff
  have hup : ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤
      (Prod.snd ⁻¹' Set.Ioi p).indicator (fun _ => q) y +
      (Prod.snd ⁻¹' {p}).indicator (fun _ => min q (D p / 2)) y +
      (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y := by
    filter_upwards [h'] with y hy
    have := gj_sales_tie_up R htie (p := p) (b := y.2) hq hy
    simpa [Set.indicator, Set.mem_preimage] using this
  have hI1 : gjSales D res tie σ' q p ≤ b * q + a * min q (D p / 2) + Z := by
    have hi1 := (integrable_const (μ := σ') q).indicator hBm
    have hi2 := (integrable_const (μ := σ') (min q (D p / 2))).indicator hAm
    have := integral_mono_ae hiq ((hi1.add hi2).add hiL) hup
    rw [integral_add' (hi1.add hi2) hiL, integral_add' hi1 hi2, integral_indicator_const _ hBm,
      integral_indicator_const _ hAm, smul_eq_mul, smul_eq_mul, ← gj_marg_real σ' measurableSet_Ioi,
      ← gj_marg_real σ' (measurableSet_singleton p), ← ha, ← hb, ← hZ] at this
    unfold gjSales
    linarith
  -- only rival under-production leaves residual demand
  have hZw : Z ≤ q * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) := by
    have hpt : ∀ᵐ y ∂σ', (Prod.snd ⁻¹' Set.Iio p).indicator
        (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y ≤
        ({y : ℝ × ℝ | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p).indicator (fun _ => q) y := by
      filter_upwards [h'] with y hy
      by_cases hL : y.2 < p
      · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hL)]
        by_cases hU : y.1 < D y.2
        · rw [Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p
            from ⟨hU, hL⟩)]
          exact (gSales_bounds R hnn hq hy).2
        · rw [Set.indicator_of_notMem (fun hm => hU hm.1),
            (gj_sales_full R hnn hq (not_lt.1 hU)).2 hL]
      · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hL),
          Set.indicator_of_notMem (fun hm => hL hm.2)]
    have := integral_mono_ae hiL ((integrable_const q).indicator hUm) hpt
    rwa [integral_indicator_const _ hUm, smul_eq_mul, mul_comm] at this
  -- undercutting `p` slightly
  have hlow : ∀ p', 0 < p' → p' < p →
      (p' * (a + b) - c) * D p' + p' * (Z - q * σ'.real (Prod.snd ⁻¹' Set.Ico p' p)) ≤ V := by
    intro p' hp' hp'p
    have hGm : MeasurableSet (Prod.snd ⁻¹' Set.Ioi p' : Set (ℝ × ℝ)) :=
      measurable_snd measurableSet_Ioi
    have hCm : MeasurableSet (Prod.snd ⁻¹' Set.Ico p' p : Set (ℝ × ℝ)) :=
      measurable_snd measurableSet_Ico
    have hpt : ∀ᵐ y ∂σ', (Prod.snd ⁻¹' Set.Ioi p').indicator (fun _ => D p') y +
        (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y -
        (Prod.snd ⁻¹' Set.Ico p' p).indicator (fun _ => q) y ≤
        gSales D res tie (D p') p' y.1 y.2 := by
      filter_upwards [h'] with y hy
      have := gj_sales_tie_low R hanti hnn hresmono (b := y.2) hq hqD.le hp'p hy
      simpa [Set.indicator, Set.mem_preimage] using this
    have hiG := (integrable_const (μ := σ') (D p')).indicator hGm
    have hiC := (integrable_const (μ := σ') q).indicator hCm
    have := integral_mono_ae ((hiG.add hiL).sub hiC) (E.integrable (D p') p' (hnn p')) hpt
    rw [integral_sub' (hiG.add hiL) hiC, integral_add' hiG hiL, integral_indicator_const _ hGm,
      integral_indicator_const _ hCm, smul_eq_mul, smul_eq_mul,
      ← gj_marg_real σ' measurableSet_Ioi, ← hZ] at this
    have hdev := E.le (D p') p' (hnn p')
    unfold gjProfit at hdev
    have hab : a + b ≤ (σ'.map Prod.snd).real (Set.Ioi p') := by
      rw [ha, hb, ← ks_real_Ici]
      exact measureReal_mono (Set.Ici_subset_Ioi.2 hp'p)
    unfold gjSales at hdev
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (hnn p')) hp'.le
    have h3 := mul_le_mul_of_nonneg_left this hp'.le
    nlinarith
  -- pass to the limit `p' ↑ p`
  set pn : ℕ → ℝ := fun n => p - 1 / ((n : ℝ) + 1) with hpn_def
  have hpn : Tendsto pn atTop (𝓝 p) := by
    have := (tendsto_const_nhds (x := p)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at this
    exact this
  have hI : ⋂ n : ℕ, (Prod.snd ⁻¹' Set.Ico (pn n) p : Set (ℝ × ℝ)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    rw [Set.mem_iInter] at hy
    have h1 : y.2 ∈ ⋂ n : ℕ, Set.Ici (p - 1 / ((n : ℝ) + 1)) :=
      Set.mem_iInter.2 fun n => (hy n).1
    rw [g9_Ici_iInter] at h1
    exact absurd (hy 0).2 (not_lt.2 h1)
  have hT := tendsto_measure_iInter_atTop (μ := σ')
    (s := fun n : ℕ => (Prod.snd ⁻¹' Set.Ico (pn n) p : Set (ℝ × ℝ)))
    (fun n => (measurable_snd measurableSet_Ico).nullMeasurableSet)
    (fun n k hnk => Set.preimage_mono (Set.Ico_subset_Ico_left (by
      have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
      simp only [hpn_def]
      linarith))) ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at hT
  have hδ : Tendsto (fun n => σ'.real (Prod.snd ⁻¹' Set.Ico (pn n) p)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
    rw [ENNReal.toReal_zero] at this
    exact this.congr fun n => rfl
  have hlim : Tendsto (fun n => (pn n * (a + b) - c) * D (pn n) +
      pn n * (Z - q * σ'.real (Prod.snd ⁻¹' Set.Ico (pn n) p))) atTop
      (𝓝 ((p * (a + b) - c) * D p + p * (Z - q * 0))) :=
    (((hpn.mul_const _).sub_const c).mul ((hcont.tendsto p).comp hpn)).add
      (hpn.mul (tendsto_const_nhds.sub (hδ.const_mul q)))
  have hK : (p * (a + b) - c) * D p + p * (Z - q * 0) ≤ V := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hpn.eventually (lt_mem_nhds hp)] with n hn
    refine hlow (pn n) hn ?_
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hpn_def]
    linarith
  rw [mul_zero, sub_zero] at hK
  unfold gjProfit at hqv
  have hV : V ≤ p * (b * q + a * min q (D p / 2) + Z) - c * q := by
    nlinarith [mul_le_mul_of_nonneg_left hI1 hp.le]
  have := gj_tie_arith hp ha0 hq hqD hK hV
  nlinarith [mul_le_mul_of_nonneg_left hZw hp.le]

/-- Under the tie and residual restrictions, almost every under-producing pair of firm `i`
earns at most `p̄·D(c)` times the probability that the rival under-produces at a lower price. -/
theorem gj_under_bound_tie (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2) {c pb V : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ']
    (E : IsGertnerBR D res tie c σ σ' V) (h' : ∀ᵐ y ∂σ', 0 ≤ y.1)
    (hpos : ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) :
    ∀ᵐ x ∂σ, x.1 < D x.2 →
      V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2) := by
  filter_upwards [E.ae_eq, E.nonneg, hpos] with x hx hx0 hxp hxU
  have hp : 0 < x.2 := hc.trans hxp.1
  have h1 := gj_under_point_tie R hcont hanti hnn hresmono htie E h' hx0 hxU hp hx
  have hxpb : x.2 ≤ pb := by
    by_contra h
    have : D x.2 ≤ D pb := hanti (not_le.1 h).le
    linarith [hxp.2.1]
  have hxDc : x.1 ≤ D c := hxU.le.trans (hanti hxp.1.le)
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hxpb hxDc hx0 (by linarith))
    measureReal_nonneg)

/-- **Exercise 5.9 (i) in full generality** (Tirole, pp. 233, 236), for joint mixed strategies
over `(q, p)`, with under-production and common atoms allowed. With `c > 0`, continuous
nonincreasing demand `D ≥ 0` and a choke price `D(p̄) = 0`, for every rule in `GertnerRule`
whose residual demand at the higher price is at most the demand there and does not fall as the
higher price falls, and whose tie sales never exceed half the demand: in every joint mixed
equilibrium both firms make zero profit. Efficient and proportional rationing with equal
sharing at ties satisfy these restrictions (`exercise_5_9_i_joint_eff`,
`exercise_5_9_i_joint_prop`). -/
theorem exercise_5_9_i_joint_general (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨heq, h0⟩ := gertnerJoint_values_eq R hresD hcont hnn hc E
  rcases h0.lt_or_eq with hV | hV
  · exfalso
    obtain ⟨E1, E2⟩ := E
    rw [← heq] at E2
    have := E1.prob
    have := E2.prob
    have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hk1 := gj_under_bound_tie R hcont hanti hnn hresmono htie hc hpb E1 E2.nonneg
      (gj_point_pos R hnn hc E1 E2.nonneg hS2 hV)
    have hk2 := gj_under_bound_tie R hcont hanti hnn hresmono htie hc hpb E2 E1.nonneg
      (gj_point_pos R hnn hc E2 E1.nonneg hS1 hV)
    obtain ⟨h1, h2⟩ := gj_no_underproduction R hresD hcont hanti hnn hc hpb E1 E2 hV hk1 hk2
    have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h1)
    have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h2)
    have := (exercise_5_9_i_joint R hcont hanti hnn hc hpb ⟨E1, E2⟩ hf1 hf2).1
    linarith
  · exact ⟨hV.symm, heq ▸ hV.symm⟩

/-- A tie rule under which a firm's tie sales do not depend on the rival's output gives each
firm at most half the demand. -/
theorem gj_tie_half_of_indep (R : GertnerRule D res tie)
    (hind : ∀ p qi qj qj', tie p qi qj = tie p qi qj') :
    ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2 := fun p qi qj hqi _ => by
  have := R.tie_sum p qi qi hqi hqi
  rw [hind p qi qj qi]
  linarith

/-- Equal sharing at ties (`gHalfTie`) gives each firm at most half the demand. -/
theorem gHalfTie_le_half (p qi qj : ℝ) : gHalfTie D p qi qj ≤ D p / 2 := min_le_right _ _

/-- Efficient rationing: the residual demand does not fall as the higher price falls. -/
theorem gEffRes_mono (hanti : Antitone D) (pl s p' ph : ℝ) (_ : pl < p') (h : p' ≤ ph)
    (_ : 0 ≤ s) (_ : s ≤ D pl) : gEffRes D pl s ph ≤ gEffRes D pl s p' :=
  max_le_max (by linarith [hanti h]) le_rfl

/-- Proportional rationing: the residual demand does not fall as the higher price falls. -/
theorem propResid_mono (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) (pl s p' ph : ℝ) (_ : pl < p')
    (h : p' ≤ ph) (_ : 0 ≤ s) (hs : s ≤ D pl) : propResid D pl s ph ≤ propResid D pl s p' :=
  mul_le_mul_of_nonneg_right (hanti h) (div_nonneg (by linarith) (hnn pl))

/-- **Exercise 5.9 (i), efficient rationing**: with efficient rationing and equal sharing at
ties, both firms make zero profit in every joint mixed equilibrium over `(q, p)`. -/
theorem exercise_5_9_i_joint_eff (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)}
    {V1 V2 : ℝ} (E : IsGertnerJointEqm D (gEffRes D) (gHalfTie D) c σ1 σ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 :=
  exercise_5_9_i_joint_general (gertnerRule_eff hanti hnn) (gEffRes_le_D hnn)
    (gEffRes_mono hanti) (fun p qi qj _ _ => gHalfTie_le_half p qi qj) hcont hanti hnn hc hpb E

/-- **Exercise 5.9 (i), proportional rationing**: with proportional rationing and equal sharing
at ties, both firms make zero profit in every joint mixed equilibrium over `(q, p)`. -/
theorem exercise_5_9_i_joint_prop (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)}
    {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D (fun pl s ph => propResid D pl s ph) (gHalfTie D) c σ1 σ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 :=
  exercise_5_9_i_joint_general (gertnerRule_prop hanti hnn) (propResid_le_D hnn)
    (propResid_mono hanti hnn) (fun p qi qj _ _ => gHalfTie_le_half p qi qj) hcont hanti hnn hc
    hpb E

/-! ### Every rule in `GertnerRule`: descent on unserved demand -/

/-- The expected demand left unserved by a firm playing `σ` at prices below `p`:
`E[max(D(pⱼ) − qⱼ, 0); pⱼ < p]`. It bounds the residual demand a firm charging `p` can face. -/
noncomputable def gjUnserved (D : ℝ → ℝ) (σ : Measure (ℝ × ℝ)) (p : ℝ) : ℝ :=
  ∫ y, (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) y ∂σ

/-- The unserved demand `max(D(pⱼ) − qⱼ, 0)` is integrable when prices exceed `c` and outputs
are nonnegative almost surely (it is then at most `D(c)`). -/
theorem gj_unserved_integrable (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} {σ : Measure (ℝ × ℝ)} [IsFiniteMeasure σ] (hlo : ∀ᵐ x ∂σ, c < x.2)
    (hn : ∀ᵐ x ∂σ, 0 ≤ x.1) : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ := by
  refine (integrable_const (D c)).mono'
    ((((hcont.measurable.comp measurable_snd).sub measurable_fst).max
      measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hlo, hn] with y hy hy0
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [hanti hy.le]) (hnn c)

/-- The undercutting bound at an atom, in the form `(u·Pr{pⱼ ≥ u} − c)D(u) ≤ V`. -/
theorem gj_undercut_limit_Ici (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c V u : ℝ}
    (hu : 0 < u) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ x, 0 ≤ x → (x * ν.real (Set.Ioi x) - c) * D x ≤ V) :
    (u * ν.real (Set.Ici u) - c) * D u ≤ V := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun x => (x * ν.real (Set.Ici u) - c) * D x) (𝓝[<] u)
      (𝓝 ((u * ν.real (Set.Ici u) - c) * D u)) :=
    ((((continuous_id.mul continuous_const).sub continuous_const).mul hcont).tendsto u).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[<] u, V < (x * ν.real (Set.Ici u) - c) * D x ∧ 0 < x :=
    (hlim.eventually (lt_mem_nhds hlt)).and (nhdsWithin_le_nhds (lt_mem_nhds hu))
  obtain ⟨x, ⟨hx1, hx0⟩, hxu⟩ := (hev.and self_mem_nhdsWithin).exists
  have hxu : x < u := hxu
  have hmx : ν.real (Set.Ici u) ≤ ν.real (Set.Ioi x) :=
    measureReal_mono (Set.Ici_subset_Ioi.2 hxu)
  have := h x hx0.le
  nlinarith [mul_le_mul_of_nonneg_left hmx (mul_nonneg hx0.le (hnn x))]

/-- For every rule in `GertnerRule`, a firm undercut by a rival `(qⱼ, b)` sells at most the
demand the rival leaves unserved, `max(D(b) − qⱼ, 0)`. -/
theorem gj_sales_le_unserved (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {q p qj b : ℝ}
    (hqj : 0 ≤ qj) (h : b < p) : gSales D res tie q p qj b ≤ max (D b - qj) 0 := by
  rw [gSales_gt h]
  refine (min_le_right _ _).trans ((R.resid_le b _ p h (le_min hqj (hnn b))
    (min_le_right _ _)).trans ?_)
  rcases le_total qj (D b) with h' | h'
  · rw [min_eq_left h']
  · rw [min_eq_right h', sub_self, max_self]
    exact le_max_right _ _

/-- For every rule in `GertnerRule`, a pair `(q, p)` earning `V` earns at most
`(p·Pr{pⱼ ≥ p} − c)q` plus `p` times the demand the rival leaves unserved below `p` (tie sales are
at most `q`, and an undercut firm sells at most the unserved demand). -/
theorem gj_under_point_all (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ}
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) (hLi : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ')
    {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hqv : gjProfit D res tie c σ' q p = V) :
    V ≤ (p * (σ'.map Prod.snd).real (Set.Ici p) - c) * q + p * gjUnserved D σ' p := by
  have hIm : MeasurableSet (Prod.snd ⁻¹' Set.Ici p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ici
  have hLm : MeasurableSet (Prod.snd ⁻¹' Set.Iio p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Iio
  have hpt : ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤
      (Prod.snd ⁻¹' Set.Ici p).indicator (fun _ => q) y +
      (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) y := by
    filter_upwards [h'] with y hy
    by_cases hyp : y.2 < p
    · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Ici p from not_le.2 hyp),
        Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyp), zero_add]
      exact gj_sales_le_unserved R hnn (q := q) hy hyp
    · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Ici p from not_lt.1 hyp),
        Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyp), add_zero]
      exact (gSales_bounds R hnn hq hy).2
  have hi1 := (integrable_const (μ := σ') q).indicator hIm
  have hi2 := hLi.indicator hLm
  have := integral_mono_ae (E.integrable q p hq) (hi1.add hi2) hpt
  rw [integral_add' hi1 hi2, integral_indicator_const _ hIm, smul_eq_mul,
    ← gj_marg_real σ' measurableSet_Ici] at this
  unfold gjProfit gjSales at hqv
  unfold gjUnserved
  nlinarith [mul_le_mul_of_nonneg_left this hp.le]

/-- The arithmetic of the descent: if `kd ≤ V ≤ kq + pΛ` with `0 ≤ q < d ≤ d_c`,
`0 < p ≤ p̄` and `2p̄Λ ≤ V`, then the under-production `d − q` is at most `2p̄d_cΛ/V`. -/
theorem gj_all_arith {p pb k q d dc Λ V : ℝ} (hp : 0 < p) (hppb : p ≤ pb) (hq : 0 ≤ q)
    (hqd : q < d) (hd : d ≤ dc) (hΛ : 0 ≤ Λ) (hV : 0 < V) (hprem : 2 * pb * Λ ≤ V)
    (hlow : k * d ≤ V) (hup : V ≤ k * q + p * Λ) : V * (d - q) ≤ 2 * pb * dc * Λ := by
  have h1 : p * Λ ≤ pb * Λ := mul_le_mul_of_nonneg_right hppb hΛ
  have hk : 0 < k := by
    by_contra hk
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hk)) hq]
  have h2 : k * (d - q) ≤ p * Λ := by linarith
  have h3 : V ≤ 2 * k * d := by nlinarith [mul_le_mul_of_nonneg_left hqd.le hk.le]
  have h4 : V * (d - q) ≤ 2 * k * d * (d - q) := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : 2 * d * (k * (d - q)) ≤ 2 * d * (p * Λ) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : d * (p * Λ) ≤ dc * (pb * Λ) :=
    mul_le_mul hd h1 (mul_nonneg hp.le hΛ) (by linarith)
  nlinarith

/-- For every rule in `GertnerRule`: almost every pair `(q, p)` of a firm earning `V > 0`
under-produces by at most `2p̄D(c)/V` times the demand the rival leaves unserved below `p`,
whenever that unserved demand is at most `V/(2p̄)`. -/
theorem gj_under_bound_all (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ} (hpb : D pb = 0)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) (hLi : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ')
    (hpos : ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) (hV : 0 < V) (hc : 0 < c) :
    ∀ᵐ x ∂σ, 2 * pb * gjUnserved D σ' x.2 ≤ V →
      V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ' x.2 := by
  filter_upwards [E.ae_eq, E.nonneg, hpos] with x hx hx0 hxp hprem
  have hΛ0 : 0 ≤ gjUnserved D σ' x.2 :=
    integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => le_max_right _ _) y
  have hp : 0 < x.2 := hc.trans hxp.1
  have hxpb : x.2 < pb := by
    by_contra h
    have : D x.2 ≤ D pb := hanti (not_lt.1 h)
    linarith [hxp.2.1]
  have hDc : D x.2 ≤ D c := hanti hxp.1.le
  by_cases hU : x.1 < D x.2
  · rw [max_eq_left (by linarith)]
    have hup := gj_under_point_all R hnn E h' hLi hx0 hp hx
    have hund := gj_undercut_limit_Ici hcont hnn hp (fun y hy => gj_undercut R hnn E h' hy)
    exact gj_all_arith hp hxpb.le hx0 hU hDc hΛ0 hV hprem hund hup
  · rw [max_eq_right (by linarith), mul_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (hnn c)) hΛ0

/-- **The descent on unserved demand, for every rule in `GertnerRule`.** Both firms earn
`V > 0`, prices lie in `(c, p̄)` almost surely, and each firm's under-production is bounded by
`2p̄D(c)/V` times the rival's unserved demand below its price whenever that is at most
`V/(2p̄)` (`gj_under_bound_all`). Then neither firm under-produces with positive probability.
Let `m` be the highest price below which nobody under-produces. Just above `m`, each firm's
unserved demand is at most a factor `2p̄D(c)/V · Pr{m < pᵢ < p} < 1` times the rival's, so
both vanish, contradicting the choice of `m`. -/
theorem gj_no_underproduction_all (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ}
    (hc : 0 < c) (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ1]
    [IsProbabilityMeasure σ2] (hV : 0 < V)
    (hpos1 : ∀ᵐ x ∂σ1, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)
    (hpos2 : ∀ᵐ x ∂σ2, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)
    (hq1 : ∀ᵐ x ∂σ1, 0 ≤ x.1) (hq2 : ∀ᵐ x ∂σ2, 0 ≤ x.1)
    (hL1 : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ1)
    (hL2 : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ2)
    (hk1 : ∀ᵐ x ∂σ1, 2 * pb * gjUnserved D σ2 x.2 ≤ V →
      V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ2 x.2)
    (hk2 : ∀ᵐ x ∂σ2, 2 * pb * gjUnserved D σ1 x.2 ≤ V →
      V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ1 x.2) :
    σ1 {x | x.1 < D x.2} = 0 ∧ σ2 {x | x.1 < D x.2} = 0 := by
  set L : ℝ × ℝ → ℝ := fun y => max (D y.2 - y.1) 0 with hLdef
  have hL0 : ∀ y, 0 ≤ L y := fun y => le_max_right _ _
  obtain ⟨x0, -, hx0⟩ := gj_exists_of_ae hpos1 (s := Set.univ) (by simp)
  have hDc : 0 < D c := hx0.2.1.trans_le (hanti hx0.1.le)
  have hpbc : c < pb := by
    by_contra h
    have : D x0.2 ≤ D pb := hanti ((not_lt.1 h).trans hx0.1.le)
    linarith [hx0.2.1]
  have hpb0 : 0 < pb := hc.trans hpbc
  set K := 2 * pb * D c with hKdef
  have hK : 0 < K := by positivity
  have hΛnn : ∀ (σ : Measure (ℝ × ℝ)) p, 0 ≤ gjUnserved D σ p := fun σ p =>
    integral_nonneg fun y => Set.indicator_nonneg (fun y _ => hL0 y) y
  have hΛmono : ∀ σ : Measure (ℝ × ℝ), Integrable L σ → Monotone (gjUnserved D σ) :=
    fun σ hL a b hab => integral_mono (hL.indicator (measurable_snd measurableSet_Iio))
      (hL.indicator (measurable_snd measurableSet_Iio)) fun y =>
        Set.indicator_le_indicator_of_subset
          (Set.preimage_mono (Set.Iio_subset_Iio hab)) (fun y => hL0 y) y
  have hzero : ∀ σ : Measure (ℝ × ℝ), Integrable L σ → ∀ p, gjUnserved D σ p = 0 →
      ∀ᵐ y ∂σ, y.2 < p → L y = 0 := fun σ hL p h => by
    have := (integral_eq_zero_iff_of_nonneg
      (fun y => Set.indicator_nonneg (fun y _ => hL0 y) y)
      (hL.indicator (measurable_snd measurableSet_Iio))).1 h
    filter_upwards [this] with y hy hyp
    rw [Pi.zero_apply, Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyp)] at hy
    exact hy
  have hzero' : ∀ (σ : Measure (ℝ × ℝ)) p, (∀ᵐ y ∂σ, y.2 < p → L y = 0) →
      gjUnserved D σ p = 0 := fun σ p h => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with y hy
    rw [Pi.zero_apply]
    by_cases hyp : y.2 < p
    · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyp)]
      exact hy hyp
    · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyp)]
  have hfull : ∀ σ : Measure (ℝ × ℝ), (∀ᵐ y ∂σ, y.2 < pb → L y = 0) →
      (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) → σ {x | x.1 < D x.2} = 0 :=
    fun σ h hp => by
    have : ∀ᵐ y ∂σ, ¬ y.1 < D y.2 := by
      filter_upwards [h, hp] with y h1 h2 hU
      have hy : y.2 < pb := by
        by_contra hy
        have : D y.2 ≤ D pb := hanti (not_lt.1 hy)
        linarith [h2.2.1]
      have h3 := h1 hy
      simp only [hLdef] at h3
      have := max_eq_right_iff.1 h3
      linarith
    exact measure_mono_null (fun y hy => not_not.2 hy) (ae_iff.1 this)
  by_contra hcon
  set T : ℝ → Prop := fun p =>
    (∀ᵐ y ∂σ1, y.2 < p → L y = 0) ∧ (∀ᵐ y ∂σ2, y.2 < p → L y = 0) with hTdef
  have hTmono : ∀ p p', p ≤ p' → T p' → T p := fun p p' h hT =>
    ⟨hT.1.mono fun y hy hyp => hy (hyp.trans_le h), hT.2.mono fun y hy hyp => hy (hyp.trans_le h)⟩
  set S := {p | T p} with hS
  have hcS : c ∈ S := ⟨hpos1.mono fun y hy h => absurd hy.1 (not_lt.2 h.le),
    hpos2.mono fun y hy h => absurd hy.1 (not_lt.2 h.le)⟩
  have hpbS : ¬ T pb := fun hT => hcon ⟨hfull σ1 hT.1 hpos1, hfull σ2 hT.2 hpos2⟩
  have hbdd : BddAbove S := ⟨pb, fun s hs => by
    by_contra h
    exact hpbS (hTmono pb s (not_le.1 h).le hs)⟩
  set m := sSup S with hm
  have hbelow : ∀ p, p < m → T p := fun p hp => by
    obtain ⟨s, hs, hps⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact hTmono p s hps.le hs
  have hTm : T m := by
    have key : ∀ σ : Measure (ℝ × ℝ), (∀ n : ℕ, ∀ᵐ y ∂σ, y.2 < m - 1 / ((n : ℝ) + 1) → L y = 0) →
        ∀ᵐ y ∂σ, y.2 < m → L y = 0 := fun σ h => by
      filter_upwards [ae_all_iff.2 h] with y hy hym
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hym)
      exact hy n (by linarith)
    have hb : ∀ n : ℕ, T (m - 1 / ((n : ℝ) + 1)) := fun n =>
      hbelow _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := (by positivity); linarith)
    exact ⟨key σ1 fun n => (hb n).1, key σ2 fun n => (hb n).2⟩
  have hΛm1 : gjUnserved D σ1 m = 0 := hzero' σ1 m hTm.1
  have hΛm2 : gjUnserved D σ2 m = 0 := hzero' σ2 m hTm.2
  have hat : ∀ σ σ' : Measure (ℝ × ℝ), (∀ᵐ y ∂σ, y.2 < m → L y = 0) →
      gjUnserved D σ' m = 0 →
      (∀ᵐ x ∂σ, 2 * pb * gjUnserved D σ' x.2 ≤ V →
        V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ' x.2) →
      ∀ᵐ y ∂σ, y.2 ≤ m → L y = 0 := fun σ σ' h1 h0 hk => by
    filter_upwards [h1, hk] with y hy hky hym
    rcases hym.lt_or_eq with h | h
    · exact hy h
    · have e : gjUnserved D σ' y.2 = 0 := by rw [h]; exact h0
      rw [e, mul_zero, mul_zero] at hky
      have h3 := hky hV.le
      have h4 := hL0 y
      simp only [hLdef] at h4 ⊢
      nlinarith
  have hTm1 := hat σ1 σ2 hTm.1 hΛm2 hk1
  have hTm2 := hat σ2 σ1 hTm.2 hΛm1 hk2
  -- the probability of prices in `(m, m + 1/(n+1))` tends to zero
  set pn : ℕ → ℝ := fun n => m + 1 / ((n : ℝ) + 1) with hpn
  have hs : ∀ σ : Measure (ℝ × ℝ), IsFiniteMeasure σ →
      Tendsto (fun n => σ.real (Prod.snd ⁻¹' Set.Ioo m (pn n))) atTop (𝓝 0) := fun σ _ => by
    have hI : ⋂ n : ℕ, (Prod.snd ⁻¹' Set.Ioo m (pn n) : Set (ℝ × ℝ)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
      rw [Set.mem_iInter] at hy
      have h1 : y.2 ∈ ⋂ n : ℕ, Set.Iio (m + 1 / ((n : ℝ) + 1)) :=
        Set.mem_iInter.2 fun n => (hy n).2
      rw [gj_Iio_iInter] at h1
      exact absurd (hy 0).1 (not_lt.2 h1)
    have hT := tendsto_measure_iInter_atTop (μ := σ)
      (s := fun n : ℕ => (Prod.snd ⁻¹' Set.Ioo m (pn n) : Set (ℝ × ℝ)))
      (fun n => (measurable_snd measurableSet_Ioo).nullMeasurableSet)
      (fun n k hnk => Set.preimage_mono (Set.Ioo_subset_Ioo_right (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        simp only [hpn]
        linarith))) ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at hT
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
    rw [ENNReal.toReal_zero] at this
    exact this.congr fun n => rfl
  have hε : 0 < V / K := div_pos hV hK
  obtain ⟨n, hn1, hn2⟩ := (((hs σ1 inferInstance).eventually (gt_mem_nhds hε)).and
    ((hs σ2 inferInstance).eventually (gt_mem_nhds hε))).exists
  set p := pn n with hpdef
  have hmp : m < p := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hpdef, hpn]
    linarith
  set s1 := σ1.real (Prod.snd ⁻¹' Set.Ioo m p) with hs1
  set s2 := σ2.real (Prod.snd ⁻¹' Set.Ioo m p) with hs2
  have hs10 : 0 ≤ s1 := measureReal_nonneg
  have hs20 : 0 ≤ s2 := measureReal_nonneg
  have hIoo : MeasurableSet (Prod.snd ⁻¹' Set.Ioo m p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioo
  -- unserved demand below `p` is at most `D(c)` times the probability of `(m, p)`
  have hsmall : ∀ σ : Measure (ℝ × ℝ), IsFiniteMeasure σ → Integrable L σ →
      (∀ᵐ y ∂σ, y.2 ≤ m → L y = 0) →
      (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) → (∀ᵐ x ∂σ, 0 ≤ x.1) →
      gjUnserved D σ p ≤ D c * σ.real (Prod.snd ⁻¹' Set.Ioo m p) := fun σ _ hL h0 hp hn => by
    have hpt : ∀ᵐ y ∂σ, (Prod.snd ⁻¹' Set.Iio p).indicator L y ≤
        (Prod.snd ⁻¹' Set.Ioo m p).indicator (fun _ => D c) y := by
      filter_upwards [h0, hp, hn] with y hy hyp hy0
      by_cases hyl : y.2 < p
      · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyl)]
        by_cases hym : y.2 ≤ m
        · rw [hy hym]
          exact Set.indicator_nonneg (fun _ _ => (hnn c)) y
        · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Ioo m p from ⟨not_le.1 hym, hyl⟩)]
          exact max_le (by linarith [hanti hyp.1.le]) (hnn c)
      · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyl)]
        exact Set.indicator_nonneg (fun _ _ => (hnn c)) y
    have := integral_mono_ae (hL.indicator (measurable_snd measurableSet_Iio))
      ((integrable_const (D c)).indicator hIoo) hpt
    rw [integral_indicator_const _ hIoo, smul_eq_mul, mul_comm] at this
    exact this
  have hΛ1 := hsmall σ1 inferInstance hL1 hTm1 hpos1 hq1
  have hΛ2 := hsmall σ2 inferInstance hL2 hTm2 hpos2 hq2
  -- each firm's unserved demand is a small multiple of the rival's
  have hstep : ∀ σ σ' : Measure (ℝ × ℝ), IsFiniteMeasure σ → Integrable L σ →
      (∀ᵐ y ∂σ, y.2 ≤ m → L y = 0) →
      (∀ᵐ x ∂σ, 2 * pb * gjUnserved D σ' x.2 ≤ V →
        V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ' x.2) →
      Integrable L σ' → 2 * pb * gjUnserved D σ' p ≤ V →
      gjUnserved D σ p ≤ σ.real (Prod.snd ⁻¹' Set.Ioo m p) * (K * gjUnserved D σ' p / V) :=
    fun σ σ' _ hL h0 hk hL' hprem => by
    have hpt : ∀ᵐ y ∂σ, (Prod.snd ⁻¹' Set.Iio p).indicator L y ≤
        (Prod.snd ⁻¹' Set.Ioo m p).indicator (fun _ => K * gjUnserved D σ' p / V) y := by
      filter_upwards [h0, hk] with y hy hky
      have hc0 : 0 ≤ K * gjUnserved D σ' p / V := div_nonneg (mul_nonneg hK.le (hΛnn σ' p)) hV.le
      by_cases hyl : y.2 < p
      · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyl)]
        by_cases hym : y.2 ≤ m
        · rw [hy hym]
          exact Set.indicator_nonneg (fun _ _ => hc0) y
        · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Ioo m p from ⟨not_le.1 hym, hyl⟩)]
          have hmo : gjUnserved D σ' y.2 ≤ gjUnserved D σ' p := hΛmono σ' hL' hyl.le
          have h1 := hky (by nlinarith)
          rw [le_div_iff₀ hV]
          simp only [hLdef]
          nlinarith [mul_le_mul_of_nonneg_left hmo hK.le]
      · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyl)]
        exact Set.indicator_nonneg (fun _ _ => hc0) y
    have := integral_mono_ae (hL.indicator (measurable_snd measurableSet_Iio))
      ((integrable_const _).indicator hIoo) hpt
    rw [integral_indicator_const _ hIoo, smul_eq_mul] at this
    exact this
  have hp1 : 2 * pb * gjUnserved D σ1 p ≤ V := by
    have : s1 * K < V := by rwa [lt_div_iff₀ hK] at hn1
    nlinarith [mul_le_mul_of_nonneg_left hΛ1 (by positivity : (0 : ℝ) ≤ 2 * pb)]
  have hp2 : 2 * pb * gjUnserved D σ2 p ≤ V := by
    have : s2 * K < V := by rwa [lt_div_iff₀ hK] at hn2
    nlinarith [mul_le_mul_of_nonneg_left hΛ2 (by positivity : (0 : ℝ) ≤ 2 * pb)]
  have hA := hstep σ1 σ2 inferInstance hL1 hTm1 hk1 hL2 hp2
  have hB := hstep σ2 σ1 inferInstance hL2 hTm2 hk2 hL1 hp1
  set A := gjUnserved D σ1 p with hAdef
  set B := gjUnserved D σ2 p with hBdef
  have hA0 : 0 ≤ A := hΛnn σ1 p
  have hB0 : 0 ≤ B := hΛnn σ2 p
  set t1 := s1 * K / V with ht1
  set t2 := s2 * K / V with ht2
  have et1 : s1 * (K * B / V) = t1 * B := by rw [ht1]; ring
  have et2 : s2 * (K * A / V) = t2 * A := by rw [ht2]; ring
  rw [et1] at hA
  rw [et2] at hB
  have ht10 : 0 ≤ t1 := div_nonneg (mul_nonneg hs10 hK.le) hV.le
  have ht20 : 0 ≤ t2 := div_nonneg (mul_nonneg hs20 hK.le) hV.le
  have ht11 : t1 < 1 := by rw [ht1, div_lt_one hV]; rwa [lt_div_iff₀ hK] at hn1
  have ht21 : t2 < 1 := by rw [ht2, div_lt_one hV]; rwa [lt_div_iff₀ hK] at hn2
  have hAA : A ≤ t1 * (t2 * A) := hA.trans (mul_le_mul_of_nonneg_left hB ht10)
  have htt : t1 * t2 < 1 := (mul_le_of_le_one_left ht20 ht11.le).trans_lt ht21
  have hA00 : A = 0 := by
    by_contra hne
    have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
    have := mul_lt_of_lt_one_left hApos htt
    rw [mul_assoc] at this
    linarith
  have hB00 : B = 0 := by
    rw [hA00, mul_zero] at hB
    exact le_antisymm hB hB0
  have hTp : T p := ⟨hzero σ1 hL1 p hA00, hzero σ2 hL2 p hB00⟩
  have := le_csSup hbdd (show p ∈ S from hTp)
  linarith

/-- **Exercise 5.9 (i) for every rationing rule** (Tirole, pp. 233, 236), for joint mixed
strategies over `(q, p)`, with under-production and common atoms allowed. With `c > 0`,
continuous nonincreasing demand `D ≥ 0` and a choke price `D(p̄) = 0`, for every rule in
`GertnerRule` whose residual demand at the higher price is at most the demand there
(`res pₗ s pₕ ≤ D(pₕ)`; no restriction on ties or on how the residual varies with the price):
in every joint mixed equilibrium both firms make zero profit. -/
theorem exercise_5_9_i_joint_all_rules (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨heq, h0⟩ := gertnerJoint_values_eq R hresD hcont hnn hc E
  rcases h0.lt_or_eq with hV | hV
  · exfalso
    obtain ⟨E1, E2⟩ := E
    rw [← heq] at E2
    have := E1.prob
    have := E2.prob
    have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hp1 := gj_point_pos R hnn hc E1 E2.nonneg hS2 hV
    have hp2 := gj_point_pos R hnn hc E2 E1.nonneg hS1 hV
    have hL1 := gj_unserved_integrable hcont hanti hnn (hp1.mono fun x hx => hx.1) E1.nonneg
    have hL2 := gj_unserved_integrable hcont hanti hnn (hp2.mono fun x hx => hx.1) E2.nonneg
    have hk1 := gj_under_bound_all R hcont hanti hnn hpb E1 E2.nonneg hL2 hp1 hV hc
    have hk2 := gj_under_bound_all R hcont hanti hnn hpb E2 E1.nonneg hL1 hp2 hV hc
    obtain ⟨h1, h2⟩ := gj_no_underproduction_all hanti hnn hc hpb hV hp1 hp2 E1.nonneg E2.nonneg
      hL1 hL2 hk1 hk2
    have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h1)
    have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h2)
    have := (exercise_5_9_i_joint R hcont hanti hnn hc hpb ⟨E1, E2⟩ hf1 hf2).1
    linarith
  · exact ⟨hV.symm, heq ▸ hV.symm⟩

/-! ### The strategies of `IsGertnerMixedEqm` as a special case -/

/-- The joint strategy of a firm that draws its price `p` from `μ` and produces `D(p)`: the
image of `μ` under `p ↦ (D(p), p)`. -/
noncomputable def gjLift (D : ℝ → ℝ) (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.map fun p => (D p, p)

/-- A property of `(D(p), p)` holding for `μ`-almost every `p` holds `gjLift D μ`-almost
surely (no measurability of the property is needed: the lift lives on the graph of `D`). -/
theorem gj_ae_lift (hD : Measurable D) {μ : Measure ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ p ∂μ, P (D p, p)) : ∀ᵐ x ∂gjLift D μ, P x := by
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hf : Measurable fun p : ℝ => (D p, p) := hD.prodMk measurable_id
  have hset : MeasurableSet {x : ℝ × ℝ | x.2 ∉ M ∧ x.1 = D x.2} :=
    (measurable_snd hMm).compl.inter (measurableSet_eq_fun measurable_fst (hD.comp measurable_snd))
  have hgood : ∀ᵐ x ∂gjLift D μ, x.2 ∉ M ∧ x.1 = D x.2 := by
    unfold gjLift
    rw [ae_map_iff hf.aemeasurable hset]
    have : ∀ᵐ p ∂μ, p ∉ M := ae_iff.2 (by simpa using hM0)
    filter_upwards [this] with p hp using ⟨hp, rfl⟩
  filter_upwards [hgood] with x hx
  have hx' : x = (D x.2, x.2) := Prod.ext hx.2 rfl
  rw [hx']
  by_contra hn
  exact hx.1 (hM hn)

/-- Against a lifted strategy, expected sales are well defined and equal the expected sales
`∫ gSales(q, p, D(p'), p') dμ(p')` of `gExpProfit`. -/
theorem gj_lift_sales (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (hD : Measurable D)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {q p : ℝ} (hq : 0 ≤ q) :
    Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) (gjLift D μ) ∧
      gjSales D res tie (gjLift D μ) q p = ∫ p', gSales D res tie q p (D p') p' ∂μ := by
  set G : ℝ → ℝ := fun p' => gSales D res tie q p (D p') p' with hGdef
  have hG : G = fun p' => (Set.Ioi p).indicator (fun _ => min q (D p)) p' +
      ({p} : Set ℝ).indicator (fun _ => tie p q (D p)) p' := by
    funext p'
    rw [hGdef]
    beta_reduce
    rcases lt_trichotomy p p' with h | rfl | h
    · rw [gSales_lt h, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_notMem (by simp [h.ne']), add_zero]
    · rw [gSales_eq, Set.indicator_of_notMem (by simp),
        Set.indicator_of_mem (Set.mem_singleton p), zero_add]
    · have h1 := R.resid_le p' (D p') p h (hnn p') le_rfl
      have h2 := R.resid_ge p' (D p') p h (hnn p') le_rfl
      rw [sub_self, max_self] at h1
      have h0 : res p' (D p') p = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
      rw [gSales_gt h, min_self, h0, min_eq_right hq,
        Set.indicator_of_notMem (by simp [h.le]), Set.indicator_of_notMem (by simp [h.ne]),
        add_zero]
  have hGm : Measurable G := by
    rw [hG]
    exact (measurable_const.indicator measurableSet_Ioi).add
      (measurable_const.indicator (measurableSet_singleton p))
  have hf : Measurable fun p : ℝ => (D p, p) := hD.prodMk measurable_id
  have hae : (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) =ᵐ[gjLift D μ] fun y => G y.2 :=
    gj_ae_lift hD (P := fun y => gSales D res tie q p y.1 y.2 = G y.2) (ae_of_all _ fun _ => rfl)
  have hbound : ∀ p', ‖G p'‖ ≤ q := fun p' => by
    have := gSales_bounds (a := p) (b := p') R hnn hq (hnn p')
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  have : IsFiniteMeasure (gjLift D μ) := by unfold gjLift; infer_instance
  have hint : Integrable (fun y : ℝ × ℝ => G y.2) (gjLift D μ) :=
    (integrable_const q).mono' (hGm.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun y => hbound y.2)
  refine ⟨hint.congr hae.symm, ?_⟩
  unfold gjSales
  rw [integral_congr_ae hae]
  unfold gjLift
  exact integral_map (f := fun y : ℝ × ℝ => G y.2) hf.aemeasurable
    (hGm.comp measurable_snd).aestronglyMeasurable

/-- Against a lifted strategy, `gjProfit` is `gExpProfit` with output `D(p')` at price `p'`. -/
theorem gj_lift_profit (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (hD : Measurable D)
    {c : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {q p : ℝ} (hq : 0 ≤ q) :
    gjProfit D res tie c (gjLift D μ) q p = gExpProfit D res tie c μ D q p := by
  unfold gjProfit gExpProfit
  rw [(gj_lift_sales R hnn hD hq).2]

/-- A lifted strategy produces exactly the demand at its price. -/
theorem gj_lift_full (hD : Measurable D) {μ : Measure ℝ} : ∀ᵐ x ∂gjLift D μ, D x.2 ≤ x.1 :=
  gj_ae_lift hD (P := fun x => D x.2 ≤ x.1) (ae_of_all _ fun _ => le_rfl)

/-- **The strategy space of `IsGertnerMixedEqm` is a special case.** Price distributions
`μ₁, μ₂` with output `D(p)` at price `p` form an equilibrium of `IsGertnerMixedEqm` exactly
when their lifts `gjLift D μᵢ` (joint strategies on the graph of `D`) form a joint mixed
equilibrium, with the same payoffs. -/
theorem isGertnerJointEqm_lift_iff (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p)
    (hD : Measurable D) {c : ℝ} {μ1 μ2 : Measure ℝ} [IsProbabilityMeasure μ1]
    [IsProbabilityMeasure μ2] {V1 V2 : ℝ} :
    IsGertnerJointEqm D res tie c (gjLift D μ1) (gjLift D μ2) V1 V2 ↔
      IsGertnerMixedEqm D res tie c μ1 μ2 V1 V2 := by
  have hf : Measurable fun p : ℝ => (D p, p) := hD.prodMk measurable_id
  constructor
  · rintro ⟨E1, E2⟩
    refine ⟨inferInstance, inferInstance, fun q p hq => ?_, ?_, fun q p hq => ?_, ?_⟩
    · rw [← gj_lift_profit R hnn hD hq]; exact E1.le q p hq
    · filter_upwards [ae_of_ae_map hf.aemeasurable E1.ae_eq] with p hp
      rwa [← gj_lift_profit R hnn hD (hnn p)]
    · rw [← gj_lift_profit R hnn hD hq]; exact E2.le q p hq
    · filter_upwards [ae_of_ae_map hf.aemeasurable E2.ae_eq] with p hp
      rwa [← gj_lift_profit R hnn hD (hnn p)]
  · rintro ⟨-, -, hle1, hae1, hle2, hae2⟩
    refine ⟨⟨by unfold gjLift; infer_instance, ?_, fun q p hq => (gj_lift_sales R hnn hD hq).1,
      fun q p hq => ?_, ?_⟩, ⟨by unfold gjLift; infer_instance, ?_,
      fun q p hq => (gj_lift_sales R hnn hD hq).1, fun q p hq => ?_, ?_⟩⟩
    · exact gj_ae_lift hD (P := fun x => 0 ≤ x.1) (ae_of_all _ hnn)
    · rw [gj_lift_profit R hnn hD hq]; exact hle1 q p hq
    · refine gj_ae_lift hD (P := fun x => gjProfit D res tie c (gjLift D μ2) x.1 x.2 = V1) ?_
      filter_upwards [hae1] with p hp
      rwa [gj_lift_profit R hnn hD (hnn p)]
    · exact gj_ae_lift hD (P := fun x => 0 ≤ x.1) (ae_of_all _ hnn)
    · rw [gj_lift_profit R hnn hD hq]; exact hle2 q p hq
    · refine gj_ae_lift hD (P := fun x => gjProfit D res tie c (gjLift D μ1) x.1 x.2 = V2) ?_
      filter_upwards [hae2] with p hp
      rwa [gj_lift_profit R hnn hD (hnn p)]

/-- `exercise_5_9_i` recovered from the joint theorem: equilibria of `IsGertnerMixedEqm` are
joint equilibria without under-production, so both firms make zero profit (here without the
hypothesis `D(c) > 0`). -/
theorem exercise_5_9_i_mixed_of_joint (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0)
    {μ1 μ2 : Measure ℝ} {V1 V2 : ℝ} (E : IsGertnerMixedEqm D res tie c μ1 μ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 := by
  have := E.1
  have := E.2.1
  exact exercise_5_9_i_joint R hcont hanti hnn hc hpb
    ((isGertnerJointEqm_lift_iff R hnn hcont.measurable).2 E) (gj_lift_full hcont.measurable)
    (gj_lift_full hcont.measurable)

end TIO.ShortRunPriceCompetition

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercises 20-26 (first tag [5])

Tirole, *The Theory of Industrial Organization*, Review Exercises, pp. 466-467.

* Review Exercise 20: with a concave, strictly decreasing inverse demand and convex costs, every
  Cournot best-response selection `Rᵢ` is nonincreasing and `qⱼ ↦ Rᵢ(qⱼ) + qⱼ` nondecreasing, so
  the slope of `Rᵢ` lies in `[−1, 0]` (`review_exercise_20`; no differentiability needed).
* Review Exercise 22: `P(Q) = Q^{−1/ε}`, `ε > 1`, `n` firms with cost `c > 0`. (i) the symmetric
  profile `q = Q/n`, `Q = P^{−ε}`, `P = cnε/(nε − 1)`, is a Cournot equilibrium (best responses
  verified globally by the mean value theorem) and the only symmetric one; (ii) equilibrium
  profit `cQ/(n(nε − 1))` is strictly decreasing in `c`; (iii) for `n = 2`, `Π¹₁₂ > 0` iff
  `q₂ < q₁/ε` (`Π¹₁₂ = 0` at `q₂ = q₁/ε`: correction).
* Review Exercise 23: (i) Bertrand: price `c` (`claim_5_5_f`); (ii) Nash-reversion collusion
  (MWG's `exercise_12_D_2_corrected`).
* Review Exercise 24: (i) linear Cournot with free entry (real `n`): `q(n) = (a − c)/((n + 1)b)`,
  `(n^c + 1)² = (n* + 1)³ = (a − c)²/(bf)`, too much entry when `(a − c)²/(bf) > 1`;
  (ii) Mankiw–Whinston (real `n`): profit per firm decreasing, `W'(n^c) < 0`, `n* < n^c`;
  (iii) integer version `n^c ≥ n* − 1` (MWG's `proposition_12_E_1`) and a homogeneous-good
  (Bertrand) industry with `n^c = 1 < 2 = n*`.
* Review Exercise 25: Kreps–Scheinkman with the unit step demand `D(p) = 1` for `p ≤ 1`
  (`reStepD`): the reduced-form gross profits `reKSGross` for all capacities, each achieved by an
  explicit price equilibrium (`review_exercise_25_reduced`; the mixed one is
  `review_exercise_25_mixed`), unique payoffs in the pure region (`review_exercise_25_pure`)
  and in every region (`review_exercise_25_unique` for the mixed region, a Lemma 3 analogue via
  `re25_bottom` and `re25_top`; `review_exercise_25_payoffs` for all capacities);
  for a capacity cost `c₀ ∈ (0, 1)` the capacity equilibria are exactly the pairs with
  `q̄₁ + q̄₂ = 1` and `(1 − c₀)q̄ⱼ ≤ q̄ᵢ` (`review_exercise_25_capacity`), a subset of the Cournot
  equilibria `q̄₁ + q̄₂ = 1` (`review_exercise_25_cournot`, `review_exercise_25`); the same
  holds for any selection of price equilibria (`review_exercise_25_capacity_all`).
* Review Exercises 21, 26 and 23(ii) are verbal (rows in the source map).

Departures: `P` strictly decreasing in 20; strict inequality in 22(iii); `c₀ ∈ (0, 1)` in 25,
where the capacity equilibria are a proper subset of the Cournot equilibria.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower MeasureTheory Filter Topology

/-! ### Review Exercise 20 (p. 466) -/

/-- Strictly decreasing differences: with `P` concave and strictly decreasing on `[0, ∞)`,
for `0 ≤ y < y'` and `0 ≤ b < b'`, `Π(y', b') − Π(y, b') < Π(y', b) − Π(y, b)`. -/
theorem re_decreasing_differences {P C : ℝ → ℝ} (hPc : ConcaveOn ℝ (Set.Ici 0) P)
    (hPd : StrictAntiOn P (Set.Ici 0)) {y y' b b' : ℝ} (hy : 0 ≤ y) (hyy : y < y')
    (hb : 0 ≤ b) (hbb : b < b') :
    courProfit P C y' b' - courProfit P C y b' < courProfit P C y' b - courProfit P C y b := by
  have hinc := appendixB_concave_increment hPc (show 0 ≤ y + b by linarith)
    (show y + b ≤ y' + b by linarith) (show 0 ≤ b' - b by linarith)
  have e1 : y' + b + (b' - b) = y' + b' := by ring
  have e2 : y + b + (b' - b) = y + b' := by ring
  rw [e1, e2] at hinc
  have hneg : P (y' + b') < P (y' + b) :=
    hPd (show (0 : ℝ) ≤ y' + b by linarith) (show (0 : ℝ) ≤ y' + b' by linarith) (by linarith)
  unfold courProfit
  nlinarith [mul_le_mul_of_nonneg_left hinc hy]

/-- With `P` concave and strictly decreasing on `[0, ∞)`, every best-response selection is
nonincreasing on `[0, ∞)` (no assumption on costs). -/
theorem re_br_antitone {P C R : ℝ → ℝ} (hPc : ConcaveOn ℝ (Set.Ici 0) P)
    (hPd : StrictAntiOn P (Set.Ici 0)) (hR : ∀ q, 0 ≤ q → IsCourBR P C q (R q)) :
    AntitoneOn R (Set.Ici 0) := by
  intro b hb b' hb' hbb'
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hbb' with h | h
  · subst h; exact lt_irrefl _ hlt
  have h1 := (hR b hb).2 (R b') (hR b' hb').1
  have h2 := (hR b' hb').2 (R b) (hR b hb).1
  have := re_decreasing_differences (C := C) hPc hPd (hR b hb).1 hlt hb h
  linarith

/-- **Review Exercise 20** (Tirole, p. 466). Duopoly with a concave (and strictly decreasing)
inverse demand `P` and convex costs `C`, static Cournot game. Every best-response selection
`Rᵢ(qⱼ)` (a best response for each `qⱼ ≥ 0`) is monotonic (nonincreasing) in `qⱼ`, and its slope
is between `−1` and `0`: for `0 ≤ q ≤ q'`, `−(q' − q) ≤ R(q') − R(q) ≤ 0`, and wherever `R` is
differentiable at `q ≥ 0`, `−1 ≤ R'(q) ≤ 0`. The lower bound is `claim_5_7_f` (convex costs);
the upper bound is `re_br_antitone` (concave demand). -/
theorem review_exercise_20 {P C R : ℝ → ℝ} (hPc : ConcaveOn ℝ (Set.Ici 0) P)
    (hPd : StrictAntiOn P (Set.Ici 0)) (hC : ConvexOn ℝ (Set.Ici 0) C)
    (hR : ∀ q, 0 ≤ q → IsCourBR P C q (R q)) :
    AntitoneOn R (Set.Ici 0) ∧ MonotoneOn (fun q => R q + q) (Set.Ici 0) ∧
      (∀ q q', 0 ≤ q → q ≤ q' → -(q' - q) ≤ R q' - R q ∧ R q' - R q ≤ 0) ∧
      ∀ q R', 0 ≤ q → HasDerivAt R R' q → -1 ≤ R' ∧ R' ≤ 0 := by
  have hA := re_br_antitone hPc hPd hR
  have hM := (claim_5_7_f hPd hC hR).1
  refine ⟨hA, hM, fun q q' hq hqq => ⟨?_, ?_⟩, fun q R' hq hd => ?_⟩
  · have := hM (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (hq.trans hqq)) hqq
    simp only at this
    linarith
  · have := hA (Set.mem_Ici.2 hq) (Set.mem_Ici.2 (hq.trans hqq)) hqq
    linarith
  · have hacc : AccPt q (𝓟 (Set.Ioi q)) := by
      rw [accPt_principal_iff_nhdsWithin,
        Set.sdiff_singleton_eq_self (show q ∉ Set.Ioi q from lt_irrefl q)]
      infer_instance
    have hsub : Set.Ioi q ⊆ Set.Ici 0 := fun x hx => hq.trans (le_of_lt hx)
    have h1 := (hd.add (hasDerivAt_id q)).hasDerivWithinAt.nonneg_of_monotoneOn hacc
      (hM.mono hsub)
    have h2 := hd.hasDerivWithinAt.nonpos_of_antitoneOn hacc (hA.mono hsub)
    exact ⟨by linarith, h2⟩

/-- **Review Exercise 20, instance**: `P(Q) = 1 − Q` (concave, strictly decreasing), `C(q) = cq`
(convex), and the best response `R(q) = max{0, (1 − q − c)/2}` (`claim_5_4_i`) satisfy every
hypothesis of `review_exercise_20`. -/
theorem review_exercise_20_instance (c : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun Q : ℝ => 1 - Q) ∧ StrictAntiOn (fun Q : ℝ => 1 - Q) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun z : ℝ => c * z) ∧
      ∀ q, 0 ≤ q → IsCourBR (fun Q => 1 - Q) (fun z => c * z) q (max 0 ((1 - q - c) / 2)) := by
  refine ⟨?_, fun x _ y _ h => by simp only; linarith, ?_, fun q hq => (claim_5_4_i c hq).1⟩
  · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination hab)
  · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)

/-! ### Review Exercise 22 (p. 466) -/

/-- The constant-elasticity inverse demand `P(Q) = Q^{−1/ε}` (Review Exercise 22). -/
noncomputable def reIsoP (ε Q : ℝ) : ℝ := Q ^ (-(1 / ε))

/-- The Cournot price `P = cnε/(nε − 1)` with `n` firms. -/
noncomputable def reIsoPrice (ε c : ℝ) (n : ℕ) : ℝ := c * n * ε / (n * ε - 1)

/-- The Cournot aggregate output `Q = P^{−ε}`. -/
noncomputable def reIsoQ (ε c : ℝ) (n : ℕ) : ℝ := reIsoPrice ε c n ^ (-ε)

/-- The derivative of `h(s) = s^{−a}(s − B) − c(s − B)` (profit of a firm whose rivals produce
`B`, as a function of aggregate output `s`). -/
theorem re22_hasDeriv {a B c s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s : ℝ => s ^ (-a) * (s - B) - c * (s - B))
      ((1 - a) * s ^ (-a) + a * B * (s ^ (-a) / s) - c) s := by
  have h1 := Real.hasDerivAt_rpow_const (p := -a) (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => s - B) 1 s := (hasDerivAt_id s).sub_const B
  refine ((h1.mul h2).sub (h2.const_mul c)).congr_deriv ?_
  rw [Real.rpow_sub_one hs.ne']
  field_simp
  ring

/-- `d(s) = (1 − a)s^{−a} + aBs^{−a}/s − c` is nonincreasing on `(0, ∞)`. -/
theorem re22_deriv_anti {a B c x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hB : 0 ≤ B) (hx : 0 < x)
    (hxy : x ≤ y) :
    (1 - a) * y ^ (-a) + a * B * (y ^ (-a) / y) - c ≤
      (1 - a) * x ^ (-a) + a * B * (x ^ (-a) / x) - c := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have e1 : y ^ (-a) ≤ x ^ (-a) := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have e2 : y ^ (-a) / y ≤ x ^ (-a) / x :=
    div_le_div₀ (Real.rpow_nonneg hx.le _) e1 hx hxy
  have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 - a by linarith)
  have := mul_le_mul_of_nonneg_left e2 (mul_nonneg ha0 hB)
  linarith

/-- The best response in the constant-elasticity model: if `Q > 0` satisfies the first-order
condition `d(Q) = 0` (rivals' output `B ≥ 0`, `0 < a = 1/ε < 1`), then `y = Q − B` maximises
`P(y + B)y − cy` over all `y ≥ 0`. Proved by the mean value theorem (the derivative is
decreasing); no global concavity assumption is used. -/
theorem re22_br {a B c Q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hB : 0 ≤ B) (hQ : 0 < Q)
    (hfoc : (1 - a) * Q ^ (-a) + a * B * (Q ^ (-a) / Q) - c = 0) {y : ℝ} (hy : 0 ≤ y) :
    (y + B) ^ (-a) * y - c * y ≤ Q ^ (-a) * (Q - B) - c * (Q - B) := by
  set h : ℝ → ℝ := fun s => s ^ (-a) * (s - B) - c * (s - B) with hh
  set d : ℝ → ℝ := fun s => (1 - a) * s ^ (-a) + a * B * (s ^ (-a) / s) - c with hd
  have hder : ∀ s, 0 < s → HasDerivAt h (d s) s := fun s hs => re22_hasDeriv hs
  have hdQ : d Q = 0 := hfoc
  have hlhs : (y + B) ^ (-a) * y - c * y = h (y + B) := by simp only [hh]; ring
  have hrhs : Q ^ (-a) * (Q - B) - c * (Q - B) = h Q := rfl
  rw [hlhs, hrhs]
  rcases eq_or_lt_of_le (add_nonneg hy hB) with h0 | hpos
  · -- `y = B = 0`
    have hy0 : y = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rw [← h0]
    simp only [hh, hB0, sub_zero, mul_zero, zero_mul, mul_zero] at hfoc ⊢
    have hQa : 0 < Q ^ (-a) := Real.rpow_pos_of_pos hQ _
    have hc : c = (1 - a) * Q ^ (-a) := by linarith
    rw [hc]
    nlinarith [mul_pos ha0 (mul_pos hQa hQ)]
  set s := y + B
  have hcont : ∀ u v : ℝ, 0 < u → ContinuousOn h (Set.Icc u v) := fun u v hu x hx =>
    (hder x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
  rcases lt_trichotomy s Q with hsQ | hsQ | hsQ
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope h d hsQ (hcont s Q hpos)
      (fun x hx => hder x (hpos.trans hx.1))
    have hdξ : 0 ≤ d ξ := by
      rw [← hdQ]; exact re22_deriv_anti ha0.le ha1.le hB (hpos.trans hξ.1) hξ.2.le
    rw [hξd] at hdξ
    have := (div_nonneg_iff.1 hdξ)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · rw [hsQ]
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope h d hsQ (hcont Q s hQ)
      (fun x hx => hder x (hQ.trans hx.1))
    have hdξ : d ξ ≤ 0 := by
      rw [← hdQ]; exact re22_deriv_anti ha0.le ha1.le hB hQ hξ.1.le
    rw [hξd, div_nonpos_iff] at hdξ
    rcases hdξ with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · linarith

theorem re22_price_pos {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    0 < reIsoPrice ε c n ∧ 0 < (n : ℝ) * ε - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) * ε - 1 := by nlinarith
  exact ⟨div_pos (by positivity) h1, h1⟩

/-- `P(Q) = Q^{−1/ε}` at `Q = P^{−ε}` is `P`. -/
theorem re22_P_Q {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) : reIsoP ε (p ^ (-ε)) = p := by
  unfold reIsoP
  rw [← Real.rpow_mul hp.le, show -ε * -(1 / ε) = 1 by field_simp, Real.rpow_one]

/-- **Review Exercise 22 (i)** (Tirole, p. 466). With `P(Q) = Q^{−1/ε}` (`ε > 1`), `n ≥ 1`
firms and constant marginal cost `c > 0`, the symmetric profile in which each firm produces
`q = Q/n`, with `Q = P^{−ε}` and `P = cnε/(nε − 1)`, is a Cournot equilibrium (MWG's
`IsCournotNE`: every firm's quantity is a best response among all `y ≥ 0`, verified globally by
`re22_br`), the market price is `P(Q) = cnε/(nε − 1)`, and it is the only symmetric Cournot
equilibrium. -/
theorem review_exercise_22_i {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    reIsoP ε (reIsoQ ε c n) = reIsoPrice ε c n ∧
      IsCournotNE (reIsoP ε) c (fun _ : Fin n => reIsoQ ε c n / n) ∧
      ∀ x, IsCournotNE (reIsoP ε) c (fun _ : Fin n => x) → x = reIsoQ ε c n / n := by
  obtain ⟨hp, hnε⟩ := re22_price_pos hε hc hn
  have hε0 : 0 < ε := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set p := reIsoPrice ε c n with hpdef
  set Q := reIsoQ ε c n with hQdef
  have hQ : 0 < Q := Real.rpow_pos_of_pos hp _
  have hPQ : reIsoP ε Q = p := re22_P_Q hε0 hp
  have ha0 : 0 < 1 / ε := by positivity
  have ha1 : 1 / ε < 1 := by rw [div_lt_one hε0]; exact hε
  have hsum : ∀ x : ℝ, ∑ _k : Fin n, x = n * x := fun x => by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hPQ, ⟨fun _ => div_nonneg hQ.le hn0.le, fun j y hy => ?_⟩, fun x hx => ?_⟩
  · unfold cournotProfit
    rw [sum_update_eq, Function.update_self, hsum, mul_div_cancel₀ _ hn0.ne']
    have hB : 0 ≤ Q - Q / n := by
      rw [sub_nonneg]; exact div_le_self hQ.le (by exact_mod_cast hn)
    have hfoc : (1 - 1 / ε) * Q ^ (-(1 / ε)) + 1 / ε * (Q - Q / n) * (Q ^ (-(1 / ε)) / Q) - c
        = 0 := by
      have : Q ^ (-(1 / ε)) = p := hPQ
      have key : p * (n * ε - 1) = c * n * ε := by
        rw [hpdef, reIsoPrice]; field_simp
      rw [this]
      field_simp
      linear_combination key
    have := re22_br ha0 ha1 hB hQ hfoc hy
    have e : Q - (Q - Q / n) = Q / n := by ring
    rw [e] at this
    unfold reIsoP
    linarith
  · obtain ⟨hx0, hbr⟩ := hx
    have hx0' : 0 ≤ x := hx0 ⟨0, hn⟩
    set j : Fin n := ⟨0, hn⟩
    have hdev : ∀ y, 0 ≤ y →
        reIsoP ε (y + (n * x - x)) * y - c * y ≤ reIsoP ε (x + (n * x - x)) * x - c * x := by
      intro y hy
      have := hbr j y hy
      unfold cournotProfit at this
      rw [sum_update_eq, Function.update_self, hsum] at this
      simpa [show x + (n * x - x) = n * x by ring] using this
    rcases eq_or_lt_of_le hx0' with h0 | hxpos
    · -- `x = 0` is not an equilibrium: a small output earns a positive profit
      exfalso
      subst h0
      have hy : 0 < (2 * c) ^ (-ε) := Real.rpow_pos_of_pos (by linarith) _
      have := hdev _ hy.le
      rw [show (2 * c) ^ (-ε) + ((n : ℝ) * 0 - 0) = (2 * c) ^ (-ε) by ring,
        re22_P_Q hε0 (by linarith)] at this
      nlinarith
    · set B := (n : ℝ) * x - x with hBdef
      have hB : 0 ≤ B := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have hs : 0 < x + B := by linarith
      have hderiv : HasDerivAt (fun y => reIsoP ε (y + B) * y - c * y)
          ((1 - 1 / ε) * (x + B) ^ (-(1 / ε)) + 1 / ε * B * ((x + B) ^ (-(1 / ε)) / (x + B)) - c)
          x := by
        have := (re22_hasDeriv (a := 1 / ε) (B := B) (c := c) hs).comp_add_const x B
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp only [reIsoP]
        ring
      have hmax : IsLocalMax (fun y => reIsoP ε (y + B) * y - c * y) x := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        exact hdev y (le_of_lt hy)
      have hfoc := hmax.hasDerivAt_eq_zero hderiv
      have hsn : x + B = n * x := by rw [hBdef]; ring
      rw [hsn] at hfoc
      have hnx : 0 < (n : ℝ) * x := by positivity
      set t := ((n : ℝ) * x) ^ (-(1 / ε)) with ht
      have htp : t = p := by
        rw [hBdef] at hfoc
        rw [hpdef, reIsoPrice, eq_div_iff hnε.ne']
        field_simp at hfoc
        linear_combination hfoc
      have hsQ : (n : ℝ) * x = Q := by
        rw [hQdef, reIsoQ, ← hpdef, ← htp, ht, ← Real.rpow_mul hnx.le,
          show -(1 / ε) * -ε = 1 by field_simp, Real.rpow_one]
      rw [← hsQ]
      field_simp

/-- Each firm's profit in the Cournot equilibrium of Review Exercise 22. -/
noncomputable def reIsoProfit (ε c : ℝ) (n : ℕ) : ℝ :=
  reIsoP ε (reIsoQ ε c n) * (reIsoQ ε c n / n) - c * (reIsoQ ε c n / n)

/-- **Review Exercise 22 (ii)** (Tirole, p. 466). Each firm's equilibrium profit is
`cQ/(n(nε − 1)) = K c^{1−ε}` with `K = (k − 1)k^{−ε}/n > 0`, `k = nε/(nε − 1)`; since `ε > 1` it
strictly decreases when `c` goes up. -/
theorem review_exercise_22_ii {ε : ℝ} (hε : 1 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (∀ c, 0 < c → reIsoProfit ε c n = c * reIsoQ ε c n / (n * (n * ε - 1))) ∧
      (∀ c, 0 < c → reIsoProfit ε c n =
        (n * ε / (n * ε - 1) - 1) * (n * ε / (n * ε - 1)) ^ (-ε) / n * c ^ (1 - ε)) ∧
      StrictAntiOn (fun c => reIsoProfit ε c n) (Set.Ioi 0) := by
  have hε0 : 0 < ε := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnε : 0 < (n : ℝ) * ε - 1 := (re22_price_pos hε one_pos hn).2
  set k := (n : ℝ) * ε / (n * ε - 1) with hk
  have hk1 : 1 < k := by rw [hk, one_lt_div hnε]; linarith
  have hpk : ∀ c, reIsoPrice ε c n = k * c := fun c => by
    rw [reIsoPrice, hk]; field_simp
  have hform1 : ∀ c, 0 < c → reIsoProfit ε c n = c * reIsoQ ε c n / (n * (n * ε - 1)) := by
    intro c hc
    have hp := (re22_price_pos hε hc hn).1
    unfold reIsoProfit
    rw [reIsoQ, re22_P_Q hε0 hp, reIsoPrice]
    field_simp
    ring
  have hform : ∀ c, 0 < c → reIsoProfit ε c n = (k - 1) * k ^ (-ε) / n * c ^ (1 - ε) := by
    intro c hc
    have hp := (re22_price_pos hε hc hn).1
    unfold reIsoProfit
    rw [reIsoQ, re22_P_Q hε0 hp, hpk, Real.mul_rpow (by linarith) hc.le,
      show (1 : ℝ) - ε = 1 + -ε by ring, Real.rpow_add hc, Real.rpow_one]
    field_simp
  refine ⟨hform1, hform, fun c hc c' hc' hcc => ?_⟩
  simp only
  rw [hform c hc, hform c' hc']
  have hK : 0 < (k - 1) * k ^ (-ε) / n :=
    div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)) hn0
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hc hcc (by linarith)) hK

/-- `P'(Q) = −(1/ε)Q^{−1/ε − 1}`. -/
noncomputable def reIsoP' (ε Q : ℝ) : ℝ := -(1 / ε) * Q ^ (-(1 / ε) - 1)

/-- `P''(Q) = (1/ε)(1/ε + 1)Q^{−1/ε − 2}`. -/
noncomputable def reIsoP'' (ε Q : ℝ) : ℝ := -(1 / ε) * ((-(1 / ε) - 1) * Q ^ (-(1 / ε) - 1 - 1))

/-- **Review Exercise 22 (iii)** (Tirole, p. 466). Take `n = 2`. On `Q > 0`, `P'` and `P''` are
the derivatives of `P(Q) = Q^{−1/ε}`; the cross partial `Π¹₁₂ = P'(q₁ + q₂) + q₁P''(q₁ + q₂)`
is the derivative in `q₂` of firm 1's marginal profit `Π¹₁ = P − c + q₁P'` (`courMarg`). For
`q₁ > 0`, `q₂ ≥ 0`: `q₂` is a strategic complement for `q₁` (`Π¹₁₂ > 0`) iff `q₂ < q₁/ε`;
`Π¹₁₂ = 0` iff `q₂ = q₁/ε`, and `Π¹₁₂ ≥ 0` iff `0 ≤ q₂ ≤ q₁/ε` (the printed weak inequality
gives `Π¹₁₂ ≥ 0`, not `> 0`; see `review_exercise_22_iii_printed`). -/
theorem review_exercise_22_iii {ε c q₁ q₂ : ℝ} (hε : 1 < ε) (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    (∀ Q, 0 < Q → HasDerivAt (reIsoP ε) (reIsoP' ε Q) Q) ∧
      (∀ Q, 0 < Q → HasDerivAt (reIsoP' ε) (reIsoP'' ε Q) Q) ∧
      HasDerivAt (fun x => courMarg (reIsoP ε) (reIsoP' ε) (fun _ => c) q₁ x)
        (reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂)) q₂ ∧
      (0 < reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂) ↔ q₂ < q₁ / ε) ∧
      (reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂) = 0 ↔ q₂ = q₁ / ε) ∧
      (0 ≤ reIsoP' ε (q₁ + q₂) + q₁ * reIsoP'' ε (q₁ + q₂) ↔ q₂ ≤ q₁ / ε) := by
  have hε0 : 0 < ε := by linarith
  have hd1 : ∀ Q, 0 < Q → HasDerivAt (reIsoP ε) (reIsoP' ε Q) Q := fun Q hQ =>
    Real.hasDerivAt_rpow_const (Or.inl hQ.ne')
  have hd2 : ∀ Q, 0 < Q → HasDerivAt (reIsoP' ε) (reIsoP'' ε Q) Q := fun Q hQ =>
    (Real.hasDerivAt_rpow_const (Or.inl hQ.ne')).const_mul _
  have hQ : 0 < q₁ + q₂ := by linarith
  refine ⟨hd1, hd2, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => q₁ + x) 1 q₂ := (hasDerivAt_id q₂).const_add q₁
    have hP := (hd1 _ hQ).comp q₂ h1
    have hP' := ((hd2 _ hQ).comp q₂ h1).const_mul q₁
    refine ((hP.sub_const c).add hP').congr_deriv (by ring)
  -- the sign: `Π¹₁₂ = (a t/Q)((a + 1)q₁ − Q)` with `a = 1/ε`, `t = Q^{−a−1} > 0`
  set Q := q₁ + q₂ with hQdef
  have ht : 0 < Q ^ (-(1 / ε) - 1) := Real.rpow_pos_of_pos hQ _
  have e : reIsoP' ε Q + q₁ * reIsoP'' ε Q =
      (1 / ε) * Q ^ (-(1 / ε) - 1) / Q * (q₁ / ε - q₂) := by
    unfold reIsoP' reIsoP''
    rw [Real.rpow_sub_one hQ.ne' (-(1 / ε) - 1), hQdef]
    field_simp
    ring
  have hpos : 0 < (1 / ε) * Q ^ (-(1 / ε) - 1) / Q := by positivity
  rw [e]
  refine ⟨⟨fun h => ?_, fun h => mul_pos hpos (by linarith)⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => mul_nonneg hpos.le (by linarith)⟩⟩
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (show q₁ / ε - q₂ ≤ 0 by linarith)]
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h hpos.ne'
    · linarith
  · rw [h, sub_self, mul_zero]
  · by_contra hc
    push Not at hc
    nlinarith [mul_neg_of_pos_of_neg hpos (show q₁ / ε - q₂ < 0 by linarith)]

/-- **Review Exercise 22 (iii), the printed boundary** (Tirole, p. 466): at `q₂ = q₁/ε`, which
the printed condition `0 ≤ q₂ ≤ (1/ε)q₁` allows, `Π¹₁₂ = 0`, so `q₂` is not a strategic
complement in the strict sense `Π¹₁₂ > 0` (`StrategicComplements`); e.g. `ε = 2`, `q₁ = 2`,
`q₂ = 1`. -/
theorem review_exercise_22_iii_printed :
    reIsoP' 2 (2 + 1) + 2 * reIsoP'' 2 (2 + 1) = 0 :=
  (review_exercise_22_iii (c := 0) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1.2
    (by norm_num)

/-! ### Review Exercise 23 (p. 466) -/

/-- **Review Exercise 23 (i)** (Tirole, p. 466). Homogeneous good, `n ≥ 2` firms with constant
marginal cost `c`, simultaneous one-shot pricing: the price that prevails is `c` (the Bertrand
paradox): all firms pricing at `c` is a Nash equilibrium, in every Nash equilibrium the lowest
price is `c` and every firm earns zero. This is `claim_5_5_f` (for two firms also
`bertrand_paradox`). -/
theorem review_exercise_23_i {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar c : ℝ}
    (hx : IsBertrandDemand x pbar) (hc : 0 < c) (hxc : 0 < x c) (h2 : 2 ≤ Fintype.card ι) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (bertrandGame ι x c) (fun _ => c) ∧
      ∀ p, MWG.SimultaneousMoveGames.IsNashEquilibrium (bertrandGame ι x c) p →
        (∃ j, (∀ k, p j ≤ p k) ∧ p j = c) ∧ ∀ k, bertrandProfit x c p k = 0 :=
  claim_5_5_f hx hc hxc h2

/-- **Review Exercise 23 (ii)** (Tirole, p. 466), one precise theory of tacit collusion: when the
firms meet infinitely often with discount factor `δ`, repeated choice of a price `p ∈ (c, pᵐ]`
(with `(a − c)x(a)` nondecreasing on `[0, p]`) is sustained by Nash-reversion (grim-trigger)
strategies iff `δ ≥ (n − 1)/n`, a threshold increasing in `n`. MWG's
`exercise_12_D_2_corrected`; the rest of the question (theories of repeated interaction, the
stylised facts) is verbal and belongs to Chapter 6. -/
theorem review_exercise_23_ii {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ℝ → ℝ} {pbar δ : ℝ}
    (hx : IsBertrandDemand x pbar) (cc p : Set.Ici (0 : ℝ)) (hpbar : 0 ≤ pbar) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (h2 : 2 ≤ Fintype.card ι) (hpc : (cc : ℝ) < p) (hxp : 0 < x p)
    (hmono : MonotoneOn (fun a : ℝ => (a - cc) * x a) (Set.Icc 0 p)) :
    (IsRepeatedSPNE (bertrandStage (ι := ι) x cc) δ
        (nashReversion (fun _ => constPrice ι p) (constPrice ι cc)) ↔
      ((Fintype.card ι : ℝ) - 1) / Fintype.card ι ≤ δ) ∧
    StrictMono (fun J : ℕ => ((J : ℝ) + 1 - 1) / ((J : ℝ) + 1)) :=
  exercise_12_D_2_corrected hx cc p hpbar hδ0 hδ1 h2 hpc hxp hmono

/-! ### Review Exercise 24 (pp. 466-467) -/

/-- Per-firm Cournot output with `n` (real) firms, `P(Q) = a − bQ`, `C(q) = cq`. -/
noncomputable def reCQ (a b c n : ℝ) : ℝ := (a - c) / ((n + 1) * b)

/-- Social welfare with `n` (real) firms: `∫₀^{nq(n)} P − nC(q(n)) − nf`. -/
noncomputable def reCW (a b c f n : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..n * reCQ a b c n, (a - b * x)) - n * (c * reCQ a b c n) - n * f

/-- **Review Exercise 24 (i), the Cournot output** (Tirole, p. 466). With `P(Q) = a − bQ`,
`C(q) = cq`: for every real `n ≥ 0`, the symmetric first-order condition
`P(nq) − c + qP'(nq) = 0` holds iff `q = q(n) = (a − c)/((n + 1)b)`; for every integer `n ≥ 1`
this symmetric profile is the (unique) Cournot equilibrium (MWG's `exercise_12_C_7`). -/
theorem review_exercise_24_i {a b c : ℝ} (hac : c < a) (hb : 0 < b) :
    (∀ n q : ℝ, 0 ≤ n → (a - b * (n * q) - c + q * (-b) = 0 ↔ q = reCQ a b c n)) ∧
      ∀ n : ℕ, 1 ≤ n → IsCournotNE (fun z => a - b * z) c (fun _ : Fin n => reCQ a b c n) ∧
        ∀ q, IsCournotNE (fun z => a - b * z) c q → q = fun _ : Fin n => reCQ a b c n := by
  refine ⟨fun n q hn => ?_, fun n hn => ?_⟩
  · have hpos : 0 < (n + 1) * b := by positivity
    rw [reCQ, eq_div_iff hpos.ne']
    constructor <;> intro h <;> linarith
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have e : (fun _ : Fin n => (a - c) / (b * (Fintype.card (Fin n) + 1))) =
        fun _ : Fin n => reCQ a b c n := by
      funext; rw [Fintype.card_fin, reCQ, mul_comm]
    obtain ⟨h1, h2, -⟩ := exercise_12_C_7 (ι := Fin n) hac hb
    rw [e] at h1 h2
    exact ⟨h1, h2⟩

/-- **Review Exercise 24 (i), free entry** (Tirole, p. 466). Per-firm Cournot profit with `n`
firms is `(P(nq(n)) − c)q(n) = (a − c)²/(b(n + 1)²)`, so the free-entry number `n^c ≥ 0`
(profit equal to the entry cost `f`) satisfies `(n^c + 1)² = (a − c)²/(bf)`. -/
theorem review_exercise_24_i_entry {a b c f : ℝ} (hb : 0 < b) (hf : 0 < f) {n : ℝ}
    (hn : 0 ≤ n) :
    (a - b * (n * reCQ a b c n) - c) * reCQ a b c n = (a - c) ^ 2 / (b * (n + 1) ^ 2) ∧
      ((a - b * (n * reCQ a b c n) - c) * reCQ a b c n = f ↔
        (n + 1) ^ 2 = (a - c) ^ 2 / (b * f)) := by
  have hn1 : 0 < n + 1 := by linarith
  have e : (a - b * (n * reCQ a b c n) - c) * reCQ a b c n = (a - c) ^ 2 / (b * (n + 1) ^ 2) := by
    unfold reCQ; field_simp; ring
  refine ⟨e, ?_⟩
  rw [e, div_eq_iff (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The welfare function of the linear Cournot model with `n > −1` real firms:
`W(n) = ((a − c)²/(2b))(1 − 1/(n + 1)²) − nf`. -/
theorem re24_welfare {a b c f n : ℝ} (hb : 0 < b) (hn : -1 < n) :
    reCW a b c f n = (a - c) ^ 2 / (2 * b) * (1 - 1 / (n + 1) ^ 2) - n * f := by
  have hn1 : n + 1 ≠ 0 := by linarith
  unfold reCW
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun s : ℝ => b * s).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul, reCQ]
  field_simp
  ring

/-- **Review Exercise 24 (i), the constrained optimum** (Tirole, p. 466). For `n > −1`,
`W'(n) = (a − c)²/(b(n + 1)³) − f`, which vanishes iff `(n + 1)³ = (a − c)²/(bf)`; and if
`(n* + 1)³ = (a − c)²/(bf)` with `n* > 0`, then `n*` maximises `W` over all real `n ≥ 0`
(via MWG's `example_12_E_3_aux`). -/
theorem review_exercise_24_i_optimum {a b c f : ℝ} (hb : 0 < b) (hf : 0 < f) :
    (∀ n, -1 < n → HasDerivAt (reCW a b c f) ((a - c) ^ 2 / (b * (n + 1) ^ 3) - f) n) ∧
      (∀ n, -1 < n → ((a - c) ^ 2 / (b * (n + 1) ^ 3) - f = 0 ↔
        (n + 1) ^ 3 = (a - c) ^ 2 / (b * f))) ∧
      ∀ ns, 0 < ns → (ns + 1) ^ 3 = (a - c) ^ 2 / (b * f) →
        ∀ n, 0 ≤ n → reCW a b c f n ≤ reCW a b c f ns := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun ns hns hK n hn => ?_⟩
  · have hn1 : n + 1 ≠ 0 := by linarith
    have hd : HasDerivAt (fun n : ℝ => (a - c) ^ 2 / (2 * b) * (1 - 1 / (n + 1) ^ 2) - n * f)
        ((a - c) ^ 2 / (b * (n + 1) ^ 3) - f) n := by
      have h1 : HasDerivAt (fun m : ℝ => (m + 1) ^ 2) (2 * (n + 1)) n := by
        have := ((hasDerivAt_id n).add_const 1).fun_pow 2
        simpa using this
      have h2 : HasDerivAt (fun m : ℝ => 1 / (m + 1) ^ 2) (-(2 * (n + 1)) / ((n + 1) ^ 2) ^ 2)
          n := by
        simpa [one_div] using h1.fun_inv (pow_ne_zero 2 hn1)
      have h3 := ((h2.const_sub 1).const_mul ((a - c) ^ 2 / (2 * b))).sub
        ((hasDerivAt_id n).mul_const f)
      refine h3.congr_deriv ?_
      field_simp
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hn] with m hm
    exact re24_welfare hb hm
  · have hn1 : 0 < n + 1 := by linarith
    rw [sub_eq_zero, div_eq_iff (by positivity), eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [re24_welfare hb (by linarith), re24_welfare hb (by linarith)]
    have hA : (a - c) ^ 2 / b = (ns + 1) ^ 3 * f := by
      rw [hK]; field_simp
    have aux := example_12_E_3_aux ((ns + 1) ^ 3) n hn ns hns rfl
    have e : ∀ m : ℝ, -1 < m → (a - c) ^ 2 / (2 * b) * (1 - 1 / (m + 1) ^ 2) - m * f =
        f * ((ns + 1) ^ 3 * ((m ^ 2 + 2 * m) / (2 * (m + 1) ^ 2)) - m) := by
      intro m hm
      have hm1 : m + 1 ≠ 0 := by linarith
      rw [show (a - c) ^ 2 / (2 * b) = (a - c) ^ 2 / b / 2 by ring, hA]
      field_simp
      ring
    rw [e n (by linarith), e ns (by linarith)]
    exact mul_le_mul_of_nonneg_left aux hf.le

/-- **Review Exercise 24 (i), too much entry** (Tirole, p. 467). If `(n^c + 1)² = (n* + 1)³ =
(a − c)²/(bf) > 1` (with `n^c, n* > −1`), then `n^c > n*`: free entry yields socially too much
entry. -/
theorem review_exercise_24_i_excess {a b c f nc ns : ℝ} (hnc : -1 < nc) (hns : -1 < ns)
    (hc : (nc + 1) ^ 2 = (a - c) ^ 2 / (b * f)) (hs : (ns + 1) ^ 3 = (a - c) ^ 2 / (b * f))
    (hK : 1 < (a - c) ^ 2 / (b * f)) : ns < nc := by
  set x := nc + 1
  set y := ns + 1
  have hx : 0 < x := by simp only [x]; linarith
  have hy : 0 < y := by simp only [y]; linarith
  have hy1 : 1 < y := by
    by_contra h
    push Not at h
    have : y ^ 3 ≤ 1 := pow_le_one₀ hy.le h
    linarith
  have hxy : y ^ 2 < x ^ 2 := by nlinarith [pow_pos hy 2]
  have : y < x := by nlinarith
  simp only [x, y] at this
  linarith

/-- Per-firm profit `π(n) = P(nq(n))q(n) − C(q(n))` with `n` (real) firms. -/
noncomputable def reMWProfit (P C q : ℝ → ℝ) (n : ℝ) : ℝ := P (n * q n) * q n - C (q n)

/-- Social welfare `W(n) = ∫₀^{Q(n)} P(x)dx − nC(q(n)) − nf`, `Q(n) = nq(n)`. -/
noncomputable def reMWWelfare (P C q : ℝ → ℝ) (f n : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..n * q n, P x) - n * C (q n) - n * f

/-- **Review Exercise 24 (ii)** (Tirole, p. 467; Mankiw–Whinston). Real numbers of firms
`n > 0`; `P` differentiable and nonincreasing (`P' ≤ 0`), `C` differentiable, the symmetric
per-firm output `q(n) ≥ 0` differentiable, with A1 `Q'(n) = q + nq' > 0`, A2 `q' < 0`
(business stealing) and A3 `P(Q(n)) − C'(q(n)) > 0` (market power). Then (a) profit per firm
strictly decreases with `n`; (b) `W'(n) = [π(n) − f] + n(P − C')q'(n)`; (c) at the free-entry
number `n^c` (`π(n^c) = f`), `W'(n^c) < 0`; (d) every maximiser `n*` of `W` over `n > 0`
satisfies `n* < n^c`. -/
theorem review_exercise_24_ii {P P' C C' q q' : ℝ → ℝ} {f : ℝ}
    (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hP'0 : ∀ Q, P' Q ≤ 0) (hC : ∀ y, HasDerivAt C (C' y) y)
    (hq : ∀ n, 0 < n → HasDerivAt q (q' n) n) (hq0 : ∀ n, 0 < n → 0 ≤ q n)
    (hA1 : ∀ n, 0 < n → 0 < q n + n * q' n) (hA2 : ∀ n, 0 < n → q' n < 0)
    (hA3 : ∀ n, 0 < n → C' (q n) < P (n * q n)) :
    StrictAntiOn (reMWProfit P C q) (Set.Ioi 0) ∧
      (∀ n, 0 < n → HasDerivAt (reMWWelfare P C q f)
        (reMWProfit P C q n - f + n * (P (n * q n) - C' (q n)) * q' n) n) ∧
      ∀ nc, 0 < nc → reMWProfit P C q nc = f →
        reMWProfit P C q nc - f + nc * (P (nc * q nc) - C' (q nc)) * q' nc < 0 ∧
        ∀ ns, 0 < ns → (∀ n, 0 < n → reMWWelfare P C q f n ≤ reMWWelfare P C q f ns) →
          ns < nc := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun Q => (hP Q).continuousAt
  have hQ : ∀ n, 0 < n → HasDerivAt (fun n => n * q n) (q n + n * q' n) n := fun n hn => by
    exact ((hasDerivAt_id' n).fun_mul (hq n hn)).congr_deriv (by ring)
  -- (a) the derivative of profit per firm
  have hπ : ∀ n, 0 < n → HasDerivAt (reMWProfit P C q)
      (P' (n * q n) * (q n + n * q' n) * q n + (P (n * q n) - C' (q n)) * q' n) n := by
    intro n hn
    have h1 := ((hP (n * q n)).comp n (hQ n hn)).mul (hq n hn)
    have h2 := (hC (q n)).comp n (hq n hn)
    exact (h1.sub h2).congr_deriv (by simp only [Function.comp_def]; ring)
  have hπneg : ∀ n, 0 < n →
      P' (n * q n) * (q n + n * q' n) * q n + (P (n * q n) - C' (q n)) * q' n < 0 := by
    intro n hn
    have e1 : P' (n * q n) * (q n + n * q' n) * q n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hP'0 _) (hA1 n hn).le) (hq0 n hn)
    have e2 : (P (n * q n) - C' (q n)) * q' n < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hA3 n hn]) (hA2 n hn)
    linarith
  have hanti : StrictAntiOn (reMWProfit P C q) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun n hn => (hπ n hn).continuousAt.continuousWithinAt) fun n hn => ?_
    rw [interior_Ioi] at hn
    rw [(hπ n hn).deriv]
    exact hπneg n hn
  -- (b) the derivative of welfare
  have hW : ∀ n, 0 < n → HasDerivAt (reMWWelfare P C q f)
      (reMWProfit P C q n - f + n * (P (n * q n) - C' (q n)) * q' n) n := by
    intro n hn
    have hI := ((hPc.integral_hasStrictDerivAt 0 (n * q n)).hasDerivAt).comp n (hQ n hn)
    have h2 := (hasDerivAt_id n).mul ((hC (q n)).comp n (hq n hn))
    have h3 := (hasDerivAt_id n).mul_const f
    refine ((hI.sub h2).sub h3).congr_deriv ?_
    simp only [reMWProfit, Function.comp_def, id]
    ring
  refine ⟨hanti, hW, fun nc hnc hfe => ?_⟩
  have hWneg : ∀ n, nc ≤ n →
      reMWProfit P C q n - f + n * (P (n * q n) - C' (q n)) * q' n < 0 := by
    intro n hn
    have hn0 : 0 < n := lt_of_lt_of_le hnc hn
    have h1 : reMWProfit P C q n ≤ f := by
      rw [← hfe]; exact hanti.antitoneOn hnc hn0 hn
    have h2 : n * (P (n * q n) - C' (q n)) * q' n < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hn0 (by linarith [hA3 n hn0])) (hA2 n hn0)
    linarith
  refine ⟨hWneg nc le_rfl, fun ns hns hmax => ?_⟩
  have hWanti : StrictAntiOn (reMWWelfare P C q f) (Set.Ici nc) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici nc)
      (fun n hn => (hW n (lt_of_lt_of_le hnc hn)).continuousAt.continuousWithinAt)
      fun n hn => ?_
    rw [interior_Ici] at hn
    rw [(hW n (hnc.trans hn)).deriv]
    exact hWneg n hn.le
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h | h
  · subst h
    obtain ⟨y, hy1, -, hy⟩ := cour_exists_left (hW nc hnc) (hWneg nc le_rfl) (half_pos hnc)
    have := hmax y (by linarith)
    linarith
  · have := hWanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h
    have := hmax nc hnc
    linarith

/-- **Review Exercise 24 (ii), instance**: the linear Cournot model of part (i)
(`P = a − bQ`, `C = cq`, `q(n) = (a − c)/((n + 1)b)`, `c < a`, `b > 0`) satisfies every
hypothesis of `review_exercise_24_ii`. -/
theorem review_exercise_24_ii_instance {a b c : ℝ} (hac : c < a) (hb : 0 < b) :
    (∀ Q, HasDerivAt (fun Q : ℝ => a - b * Q) ((fun _ => -b) Q) Q) ∧
      (∀ Q : ℝ, (fun _ : ℝ => -b) Q ≤ (0 : ℝ)) ∧
      (∀ y, HasDerivAt (fun y : ℝ => c * y) ((fun _ => c) y) y) ∧
      (∀ n : ℝ, 0 < n →
        HasDerivAt (reCQ a b c) (-(a - c) / ((n + 1) ^ 2 * b)) n) ∧
      (∀ n : ℝ, 0 < n → 0 ≤ reCQ a b c n) ∧
      (∀ n : ℝ, 0 < n → 0 < reCQ a b c n + n * (-(a - c) / ((n + 1) ^ 2 * b))) ∧
      (∀ n : ℝ, 0 < n → -(a - c) / ((n + 1) ^ 2 * b) < 0) ∧
      ∀ n : ℝ, 0 < n → c < a - b * (n * reCQ a b c n) := by
  have hA : 0 < a - c := by linarith
  refine ⟨fun Q => ?_, fun _ => by linarith, fun y => ?_, fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · simpa using ((hasDerivAt_id Q).const_mul b).const_sub a
  · simpa using (hasDerivAt_id y).const_mul c
  · have hn1 : (n + 1) * b ≠ 0 := by positivity
    have h := (((hasDerivAt_id' n).add_const 1).mul_const b).fun_inv hn1
    have h2 := h.const_mul (a - c)
    unfold reCQ
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun m => ?_)
    · field_simp
    · simp [div_eq_mul_inv]
  · unfold reCQ; positivity
  · unfold reCQ
    have e : (a - c) / ((n + 1) * b) + n * (-(a - c) / ((n + 1) ^ 2 * b)) =
        (a - c) / ((n + 1) ^ 2 * b) := by
      field_simp; ring
    rw [e]; positivity
  · have : 0 < (n + 1) ^ 2 * b := by positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  · unfold reCQ
    have e : a - b * (n * ((a - c) / ((n + 1) * b))) - c = (a - c) / (n + 1) := by
      field_simp; ring
    have : 0 < (a - c) / (n + 1) := by positivity
    linarith

/-- **Review Exercise 24 (iii)** (Tirole, p. 467; Mankiw–Whinston). With the integer
constraint, under (A1)-(A3) (MWG's weak form of A3), `P` nonincreasing and continuous and `C`
convex with derivative `C'`, every equilibrium number of entrants is at least `n* − 1`, for
every maximiser `n* ≥ 1` of welfare: MWG's `proposition_12_E_1`. -/
theorem review_exercise_24_iii {p c c' : ℝ → ℝ} {q : ℕ → ℝ} {K : ℝ} (hp : Antitone p)
    (hpc : Continuous p)
    (hc : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt c (c' x) (Set.Ici 0) x)
    (hc' : MonotoneOn c' (Set.Ici 0)) (hq0 : ∀ J, 0 ≤ q J)
    (hA1 : ∀ J J' : ℕ, J' ≤ J → J' * q J' ≤ J * q J) (hA2 : ∀ J J' : ℕ, J' ≤ J → q J ≤ q J')
    (hA3 : ∀ J : ℕ, c' (q J) ≤ p (J * q J)) {Jo : ℕ} (hJo : 1 ≤ Jo)
    (hmax : ∀ J, 1 ≤ J → entryWelfare p c q K J ≤ entryWelfare p c q K Jo) :
    ∀ J, IsEntryEquilibrium (fun J : ℕ => p (J * q J) * q J - c (q J)) K J → Jo - 1 ≤ J :=
  (proposition_12_E_1 hp hpc hc hc' hq0 hA1 hA2 hA3 hJo hmax).2

/-- Outputs in the Bertrand entry example: the monopolist produces `1/2`; with `J ≥ 2` firms
the price is `c = 0` and demand `1` is shared equally. -/
noncomputable def reBq (J : ℕ) : ℝ := if J = 1 then 1 / 2 else 1 / J

theorem re24_int (x : ℝ) : ∫ s in (0 : ℝ)..x, (1 - s) = x - x ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- **Review Exercise 24 (iii), an industry with `n^c < n*`** (Tirole, p. 467). Homogeneous good,
demand `D(p) = 1 − p`, zero marginal cost, Bertrand competition after entry, entry cost
`f = 1/16`. The monopolist produces `1/2` and earns `1/4` (the maximum of `(1 − y)y`); with
`J ≥ 2` firms the price is `c = 0` (`claim_5_5_f`) and each earns `0`. Hence exactly one firm
enters (`n^c = 1`), while welfare is maximised at `n* = 2`: `W(1) = 5/16 < W(2) = 3/8` and
`W(J) ≤ W(2)` for all `J ≥ 1`. -/
theorem review_exercise_24_iii_example :
    (∀ y : ℝ, (1 - y) * y ≤ (1 - 1 / 2) * (1 / 2)) ∧
      IsEntryEquilibrium (fun J : ℕ => (1 - J * reBq J) * reBq J - 0) (1 / 16) 1 ∧
      (∀ J, IsEntryEquilibrium (fun J : ℕ => (1 - J * reBq J) * reBq J - 0) (1 / 16) J →
        J = 1) ∧
      (∀ J, 1 ≤ J → entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) J ≤
        entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 2) ∧
      entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 1 <
        entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 2 := by
  have hq1 : reBq 1 = 1 / 2 := by simp [reBq]
  have hqJ : ∀ J : ℕ, 2 ≤ J → (J : ℝ) * reBq J = 1 := fun J hJ => by
    have hJ0 : (J : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
                                 linarith
    simp only [reBq, show J ≠ 1 by omega, ↓reduceIte]
    field_simp
  have hW1 : entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) 1 = 5 / 16 := by
    unfold entryWelfare
    rw [hq1, re24_int]; norm_num
  have hWJ : ∀ J : ℕ, 2 ≤ J →
      entryWelfare (fun s => 1 - s) (fun _ => 0) reBq (1 / 16) J = 1 / 2 - J / 16 := by
    intro J hJ
    unfold entryWelfare
    rw [hqJ J hJ, re24_int]; ring
  have hprof : ∀ J : ℕ, J ≠ 1 → (1 - J * reBq J) * reBq J - 0 = 0 := by
    intro J hJ
    rcases Nat.lt_or_ge J 2 with h | h
    · have : J = 0 := by omega
      subst this; simp [reBq]
    · rw [hqJ J h]; ring
  refine ⟨fun y => by nlinarith [sq_nonneg (y - 1 / 2)], ⟨le_rfl, ?_, ?_⟩, fun J hJ => ?_,
    fun J hJ => ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul, hq1]; norm_num
  · change (1 - ((2 : ℕ) : ℝ) * reBq 2) * reBq 2 - 0 < 1 / 16
    rw [hprof 2 (by norm_num)]; norm_num
  · by_contra h
    have := hJ.2.1
    simp only at this
    rw [hprof J h] at this
    norm_num at this
  · rcases Nat.lt_or_ge J 2 with h | h
    · have : J = 1 := by omega
      subst this; rw [hW1, hWJ 2 le_rfl]; norm_num
    · rw [hWJ J h, hWJ 2 le_rfl]
      have : (2 : ℝ) ≤ J := by exact_mod_cast h
      push_cast; linarith
  · rw [hW1, hWJ 2 le_rfl]; norm_num

/-! ### Review Exercise 25 (p. 467) -/

/-- The demand of Review Exercise 25: a unit mass of consumers with valuation `1`,
`D(p) = 1` for `p ≤ 1` and `0` for `p > 1`. -/
noncomputable def reStepD (p : ℝ) : ℝ := if p ≤ 1 then 1 else 0

theorem reStepD_of_le {p : ℝ} (h : p ≤ 1) : reStepD p = 1 := by simp [reStepD, h]

theorem reStepD_of_gt {p : ℝ} (h : 1 < p) : reStepD p = 0 := by simp [reStepD, not_le.2 h]

theorem reStepD_nonneg (p : ℝ) : 0 ≤ reStepD p := by
  unfold reStepD; split_ifs <;> norm_num

/-- **The reduced-form gross profit** of Review Exercise 25 (capacity `kᵢ`, rival capacity
`kⱼ`): `kᵢ` if `kᵢ + kⱼ ≤ 1` (both charge `1`); otherwise the larger firm earns its residual
monopoly profit `(1 − kⱼ)⁺` and the smaller one `kᵢ(1 − kᵢ)⁺/min{kⱼ, 1}`. -/
noncomputable def reKSGross (ki kj : ℝ) : ℝ :=
  if ki + kj ≤ 1 then ki else if kj ≤ ki then max (1 - kj) 0 else ki * max (1 - ki) 0 / min kj 1

/-- Above the valuation nothing is sold. -/
theorem re25_pay_gt (τ : Measure ℝ) {ki kj p : ℝ} (hki : 0 ≤ ki) (hkj : 0 ≤ kj) (hp : 1 < p) :
    ksPay reStepD ki kj τ p = 0 := by
  unfold ksPay ksExpSales
  rw [reStepD_of_gt hp, min_eq_right hki, zero_div, zero_sub,
    max_eq_left (neg_nonpos.2 hkj), max_eq_right (neg_nonpos.2 hkj), min_eq_right hki]
  ring

/-- Against any mixed strategy a firm earns at most `min{kᵢ, 1}`. -/
theorem re25_pay_le (τ : Measure ℝ) [IsProbabilityMeasure τ] {ki kj : ℝ} (hki : 0 ≤ ki)
    (hkj : 0 ≤ kj) (p : ℝ) : ksPay reStepD ki kj τ p ≤ min ki 1 := by
  have hm : 0 ≤ min ki 1 := le_min hki zero_le_one
  rcases lt_or_ge 1 p with hp | hp
  · rw [re25_pay_gt τ hki hkj hp]; exact hm
  · have hD := reStepD_of_le hp
    have h1 := ks_es_le_cap τ (D := reStepD) (p := p) hki hkj (reStepD_nonneg p)
    have h0 := ks_es_nonneg τ (D := reStepD) (p := p) hki hkj (reStepD_nonneg p)
    rw [hD] at h1
    unfold ksPay
    rcases le_total 0 p with hp0 | hp0
    · nlinarith [mul_le_mul_of_nonneg_left h1 hp0]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hp0 h0]

/-- Charging the valuation `1` guarantees the residual demand `min{kᵢ, (1 − kⱼ)⁺}`. -/
theorem re25_pay_one (τ : Measure ℝ) [IsProbabilityMeasure τ] {ki kj : ℝ} (hki : 0 ≤ ki)
    (hkj : 0 ≤ kj) : min ki (max (1 - kj) 0) ≤ ksPay reStepD ki kj τ 1 := by
  have h := ks_es_ge_res τ (D := reStepD) (p := 1) hki hkj (reStepD_nonneg 1)
  rw [reStepD_of_le le_rfl] at h
  unfold ksPay
  linarith

/-- In any price equilibrium, each firm earns at least `min{kᵢ, (1 − kⱼ)⁺}` and at most
`min{kᵢ, 1}`. -/
theorem re25_bounds {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    min k1 (max (1 - k2) 0) ≤ V1 ∧ V1 ≤ min k1 1 ∧ min k2 (max (1 - k1) 0) ≤ V2 ∧
      V2 ≤ min k2 1 := by
  have h1 := E.1
  have h2 := E.2.1
  obtain ⟨p1, hp1⟩ := E.2.2.2.1.exists
  obtain ⟨p2, hp2⟩ := E.2.2.2.2.2.exists
  refine ⟨(re25_pay_one σ2 hk1 hk2).trans (E.2.2.1 1), ?_,
    (re25_pay_one σ1 hk2 hk1).trans (E.2.2.2.2.1 1), ?_⟩
  · rw [← hp1]; exact re25_pay_le σ2 hk1 hk2 p1
  · rw [← hp2]; exact re25_pay_le σ1 hk2 hk1 p2

/-- At a rival price `1` in the pure-strategy region, firm `i` earns at most `kᵢ`, exactly `kᵢ`
when it also charges `1`. -/
theorem re25_pure_side {ki kj : ℝ} (hki : 0 ≤ ki) (hkj : 0 ≤ kj) (hs : ki + kj ≤ 1) :
    (∀ p, capProfit reStepD 0 ki kj p 1 ≤ ki) ∧ capProfit reStepD 0 ki kj 1 1 = ki := by
  have hki1 : ki ≤ 1 := by linarith
  have htie : min ki (max (reStepD 1 / 2) (reStepD 1 - kj)) = ki := by
    rw [reStepD_of_le le_rfl]
    exact min_eq_left (le_max_of_le_right (by linarith))
  refine ⟨fun p => ?_, ?_⟩
  · unfold capProfit
    rcases lt_trichotomy p 1 with h | h | h
    · rw [capSales_lt h, reStepD_of_le h.le, min_eq_left hki1]
      nlinarith
    · rw [h, capSales_eq, htie]; ring_nf; exact le_rfl
    · rw [capSales_gt h, reStepD_of_gt h, zero_sub, max_eq_right (neg_nonpos.2 hkj),
        min_eq_right hki]
      linarith
  · unfold capProfit
    rw [capSales_eq, htie]
    ring

/-- **Review Exercise 25, the pure-strategy region** (Tirole, p. 467). If `q̄₁ + q̄₂ ≤ 1`, both
firms charging `1` is a price equilibrium paying `q̄ᵢ`, and every (mixed) price equilibrium pays
exactly `q̄ᵢ`: the reduced form is `Πⁱ = q̄ᵢ = q̄ᵢP(q̄₁ + q̄₂)`, the Cournot revenue. -/
theorem review_exercise_25_pure {k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hs : k1 + k2 ≤ 1) :
    IsKSMixedEqm reStepD k1 k2 (Measure.dirac 1) (Measure.dirac 1) k1 k2 ∧
      ∀ σ1 σ2 V1 V2, IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2 → V1 = k1 ∧ V2 = k2 := by
  obtain ⟨a1, b1⟩ := re25_pure_side hk1 hk2 hs
  obtain ⟨a2, b2⟩ := re25_pure_side hk2 hk1 (by linarith)
  have hne : IsCapNE reStepD 0 k1 k2 1 1 :=
    ⟨fun p => by rw [b1]; exact a1 p, fun p => by rw [b2]; exact a2 p⟩
  have E := ks_mixed_of_pure hne
  rw [b1, b2] at E
  refine ⟨E, fun σ1 σ2 V1 V2 E' => ?_⟩
  obtain ⟨l1, u1, l2, u2⟩ := re25_bounds hk1 hk2 E'
  have e1 : min k1 (max (1 - k2) 0) = k1 :=
    min_eq_left (le_max_of_le_left (by linarith))
  have e2 : min k2 (max (1 - k1) 0) = k2 :=
    min_eq_left (le_max_of_le_left (by linarith))
  have f1 : min k1 1 = k1 := min_eq_left (by linarith)
  have f2 : min k2 1 = k2 := min_eq_left (by linarith)
  rw [e1] at l1
  rw [f1] at u1
  rw [e2] at l2
  rw [f2] at u2
  exact ⟨le_antisymm u1 l1, le_antisymm u2 l2⟩

/-- The mixed-strategy region of Review Exercise 25 with firm 1 the (weakly) larger firm:
`0 < q̄₂ ≤ q̄₁`, `q̄₂ < 1`, `q̄₁ + q̄₂ > 1`. -/
structure ReMixPar (k1 k2 : ℝ) : Prop where
  pos : 0 < k2
  le : k2 ≤ k1
  lt_one : k2 < 1
  sum : 1 < k1 + k2

/-- The lower end `p̲ = (1 − q̄₂)/min{q̄₁, 1}` of the supports. -/
noncomputable def reLow (k1 k2 : ℝ) : ℝ := (1 - k2) / min k1 1

/-- `p` clamped to `[p̲, 1]`. -/
noncomputable def reClamp (k1 k2 p : ℝ) : ℝ := max (reLow k1 k2) (min p 1)

/-- Firm 2's equilibrium cdf `G(p) = (m − s/p)/(m − s)` on `[p̲, 1]` (`m = min{q̄₁, 1}`,
`s = 1 − q̄₂`), which makes firm 1 indifferent. -/
noncomputable def reG (k1 k2 p : ℝ) : ℝ :=
  (min k1 1 - (1 - k2) / reClamp k1 k2 p) / (min k1 1 - (1 - k2))

/-- Firm 1's equilibrium cdf `F(p) = (q̄₂/m)G(p)` below `1`, with an atom `1 − q̄₂/m` at `1`;
it makes firm 2 indifferent. -/
noncomputable def reF1 (k1 k2 p : ℝ) : ℝ := if p < 1 then k2 / min k1 1 * reG k1 k2 p else 1

theorem ReMixPar.consts {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    0 < min k1 1 ∧ 0 < 1 - k2 ∧ 1 - k2 < min k1 1 ∧ k2 ≤ min k1 1 ∧
      min k2 (max (1 - k1) 0) = 1 - min k1 1 := by
  have h1 := H.pos; have h2 := H.le; have h3 := H.lt_one; have h4 := H.sum
  refine ⟨lt_min (by linarith) one_pos, by linarith, lt_min (by linarith) (by linarith),
    le_min h2 h3.le, ?_⟩
  rcases le_total k1 1 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), min_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith), min_eq_right h1.le]; ring

theorem ReMixPar.low {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    0 < reLow k1 k2 ∧ reLow k1 k2 < 1 := by
  obtain ⟨hm, hs, hsm, -, -⟩ := H.consts
  exact ⟨div_pos hs hm, (div_lt_one hm).2 hsm⟩

theorem ReMixPar.clamp {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    reLow k1 k2 ≤ reClamp k1 k2 p ∧ reClamp k1 k2 p ≤ 1 ∧ 0 < reClamp k1 k2 p ∧
      (p ≤ 1 → p ≤ reClamp k1 k2 p) := by
  have hl := H.low
  refine ⟨le_max_left _ _, max_le hl.2.le (min_le_right _ _),
    lt_of_lt_of_le hl.1 (le_max_left _ _), fun hp => ?_⟩
  exact (min_eq_left hp).symm.le.trans (le_max_right _ _)

theorem reClamp_mid {k1 k2 p : ℝ} (h1 : reLow k1 k2 ≤ p) (h2 : p ≤ 1) : reClamp k1 k2 p = p := by
  rw [reClamp, min_eq_left h2, max_eq_right h1]

theorem reClamp_cont (k1 k2 : ℝ) : Continuous (reClamp k1 k2) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem ReMixPar.G_cont {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Continuous (reG k1 k2) :=
  (continuous_const.sub (continuous_const.div (reClamp_cont k1 k2)
    fun p => (H.clamp p).2.2.1.ne')).div_const _

theorem ReMixPar.G_mono {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Monotone (reG k1 k2) := by
  obtain ⟨-, hs, hsm, -, -⟩ := H.consts
  intro x y hxy
  have hc : reClamp k1 k2 x ≤ reClamp k1 k2 y := max_le_max le_rfl (min_le_min hxy le_rfl)
  have : (1 - k2) / reClamp k1 k2 y ≤ (1 - k2) / reClamp k1 k2 x :=
    div_le_div_of_nonneg_left hs.le (H.clamp x).2.2.1 hc
  unfold reG
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem ReMixPar.G_low {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p ≤ reLow k1 k2) :
    reG k1 k2 p = 0 := by
  obtain ⟨hm, hs, hsm, -, -⟩ := H.consts
  have hl := H.low
  unfold reG
  rw [reClamp, min_eq_left (hp.trans hl.2.le), max_eq_left hp, reLow,
    div_div_cancel₀ hs.ne', sub_self, zero_div]

theorem ReMixPar.G_top {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : 1 ≤ p) : reG k1 k2 p = 1 := by
  obtain ⟨-, -, hsm, -, -⟩ := H.consts
  unfold reG
  rw [reClamp, min_eq_right hp, max_eq_right H.low.2.le, div_one, div_self (by linarith)]

/-- The indifference identity: `(1 − G)m + Gs = s/clamp(p)`. -/
theorem ReMixPar.G_key {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    reG k1 k2 p * (min k1 1 - (1 - k2)) = min k1 1 - (1 - k2) / reClamp k1 k2 p := by
  obtain ⟨-, -, hsm, -, -⟩ := H.consts
  unfold reG
  rw [div_mul_cancel₀ _ (by linarith)]

theorem ReMixPar.G_bounds {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    0 ≤ reG k1 k2 p ∧ reG k1 k2 p ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [← H.G_low (min_le_right p (reLow k1 k2))]
    exact H.G_mono (min_le_left _ _)
  · rw [← H.G_top (le_max_right p 1)]
    exact H.G_mono (le_max_left _ _)

theorem reF1_of_lt {k1 k2 p : ℝ} (h : p < 1) : reF1 k1 k2 p = k2 / min k1 1 * reG k1 k2 p := by
  simp only [reF1, h, ↓reduceIte]

theorem reF1_of_ge {k1 k2 p : ℝ} (h : 1 ≤ p) : reF1 k1 k2 p = 1 := by
  simp only [reF1, not_lt.2 h, ↓reduceIte]

theorem ReMixPar.ratio {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    0 ≤ k2 / min k1 1 ∧ k2 / min k1 1 ≤ 1 := by
  obtain ⟨hm, -, -, hkm, -⟩ := H.consts
  exact ⟨div_nonneg H.pos.le hm.le, (div_le_one hm).2 hkm⟩

theorem ReMixPar.F1_mono {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Monotone (reF1 k1 k2) := by
  have hr := H.ratio
  intro x y hxy
  rcases lt_or_ge y 1 with hy | hy
  · rw [reF1_of_lt (lt_of_le_of_lt hxy hy), reF1_of_lt hy]
    exact mul_le_mul_of_nonneg_left (H.G_mono hxy) hr.1
  · rw [reF1_of_ge hy]
    rcases lt_or_ge x 1 with hx | hx
    · rw [reF1_of_lt hx]
      have := H.G_bounds x
      nlinarith
    · rw [reF1_of_ge hx]

theorem ReMixPar.F1_contAt {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    ContinuousAt (reF1 k1 k2) p := by
  have hc : Continuous fun p => k2 / min k1 1 * reG k1 k2 p := continuous_const.mul H.G_cont
  refine (hc.continuousAt (x := p)).congr ?_
  filter_upwards [Iio_mem_nhds hp] with x hx
  rw [reF1_of_lt hx]

theorem ReMixPar.F1_rc {k1 k2 : ℝ} (H : ReMixPar k1 k2) (x : ℝ) :
    ContinuousWithinAt (reF1 k1 k2) (Set.Ici x) x := by
  rcases lt_or_ge x 1 with hx | hx
  · exact (H.F1_contAt hx).continuousWithinAt
  · exact (continuousWithinAt_const (b := (1 : ℝ))).congr
      (fun y hy => reF1_of_ge (hx.trans hy)) (reF1_of_ge hx)

/-- Firm 2's cdf as a Stieltjes function. -/
noncomputable def reGF {k1 k2 : ℝ} (H : ReMixPar k1 k2) : StieltjesFunction ℝ :=
  ⟨reG k1 k2, H.G_mono, fun _ => H.G_cont.continuousWithinAt⟩

/-- Firm 1's cdf as a Stieltjes function. -/
noncomputable def reF1F {k1 k2 : ℝ} (H : ReMixPar k1 k2) : StieltjesFunction ℝ :=
  ⟨reF1 k1 k2, H.F1_mono, H.F1_rc⟩

/-- Firm 2's mixed strategy (no atoms, support `[p̲, 1]`). -/
noncomputable def reSigma2 {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Measure ℝ := (reGF H).measure

/-- Firm 1's mixed strategy (support `[p̲, 1]`, atom `1 − q̄₂/min{q̄₁, 1}` at `1`). -/
noncomputable def reSigma1 {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Measure ℝ := (reF1F H).measure

theorem ReMixPar.G_bot {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reGF H) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (reLow k1 k2)] with p hp
  exact (H.G_low hp).symm

theorem ReMixPar.G_attop {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reGF H) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  exact (H.G_top hp).symm

theorem ReMixPar.F1_bot {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reF1F H) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (reLow k1 k2)] with p hp
  change 0 = reF1 k1 k2 p
  rw [reF1_of_lt (hp.trans_lt H.low.2), H.G_low hp, mul_zero]

theorem ReMixPar.F1_attop {k1 k2 : ℝ} (H : ReMixPar k1 k2) : Tendsto (reF1F H) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  exact (reF1_of_ge hp).symm

theorem ReMixPar.sigma2_prob {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    IsProbabilityMeasure (reSigma2 H) :=
  (reGF H).isProbabilityMeasure H.G_bot H.G_attop

theorem ReMixPar.sigma1_prob {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    IsProbabilityMeasure (reSigma1 H) :=
  (reF1F H).isProbabilityMeasure H.F1_bot H.F1_attop

theorem ReMixPar.sigma2_Ioi {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma2 H).real (Set.Ioi p) = 1 - reG k1 k2 p := by
  have e : (reSigma2 H) (Set.Ioi p) = ENNReal.ofReal (1 - reG k1 k2 p) :=
    (reGF H).measure_Ioi H.G_attop p
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith [(H.G_bounds p).2])]

theorem ReMixPar.sigma2_single {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma2 H) {p} = 0 := by
  have hl : Function.leftLim (reGF H) p = reGF H p :=
    leftLim_eq_of_tendsto ((H.G_cont.tendsto p).mono_left nhdsWithin_le_nhds)
  change (reGF H).measure {p} = 0
  rw [(reGF H).measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

theorem ReMixPar.sigma2_Iio {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma2 H).real (Set.Iio p) = reG k1 k2 p := by
  have := H.sigma2_prob
  have hs := ks_real_sum (reSigma2 H) p
  rw [H.sigma2_Ioi, measureReal_def, H.sigma2_single, ENNReal.toReal_zero] at hs
  linarith

theorem ReMixPar.sigma1_Ioi {k1 k2 : ℝ} (H : ReMixPar k1 k2) (p : ℝ) :
    (reSigma1 H).real (Set.Ioi p) = 1 - reF1 k1 k2 p := by
  have e : (reSigma1 H) (Set.Ioi p) = ENNReal.ofReal (1 - reF1 k1 k2 p) :=
    (reF1F H).measure_Ioi H.F1_attop p
  have hle : reF1 k1 k2 p ≤ 1 := by
    have := H.F1_mono (le_max_left p 1)
    rwa [reF1_of_ge (le_max_right p 1)] at this
  rw [measureReal_def, e, ENNReal.toReal_ofReal (by linarith)]

theorem ReMixPar.sigma1_single {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    (reSigma1 H) {p} = 0 := by
  have hl : Function.leftLim (reF1F H) p = reF1F H p :=
    leftLim_eq_of_tendsto ((H.F1_contAt hp).tendsto.mono_left nhdsWithin_le_nhds)
  change (reF1F H).measure {p} = 0
  rw [(reF1F H).measure_singleton p, hl, sub_self, ENNReal.ofReal_zero]

/-- The atom of firm 1's strategy at `1`. -/
theorem ReMixPar.sigma1_atom {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    (reSigma1 H).real {1} = 1 - k2 / min k1 1 := by
  have hlim : Tendsto (reF1F H) (𝓝[<] 1) (𝓝 (k2 / min k1 1)) := by
    have hc : Continuous fun p => k2 / min k1 1 * reG k1 k2 p :=
      continuous_const.mul H.G_cont
    have h1 := (hc.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rw [H.G_top le_rfl, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (reF1_of_lt hx).symm
  have hl : Function.leftLim (reF1F H) 1 = k2 / min k1 1 := leftLim_eq_of_tendsto hlim
  have hv : reF1F H 1 = 1 := reF1_of_ge le_rfl
  rw [measureReal_def]
  change ((reF1F H).measure {1}).toReal = _
  rw [(reF1F H).measure_singleton 1, hl, hv, ENNReal.toReal_ofReal (by linarith [H.ratio.2])]

theorem ReMixPar.sigma1_Iio {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    (reSigma1 H).real (Set.Iio p) = k2 / min k1 1 * reG k1 k2 p := by
  have := H.sigma1_prob
  have hs := ks_real_sum (reSigma1 H) p
  rw [H.sigma1_Ioi, measureReal_def, H.sigma1_single hp, ENNReal.toReal_zero,
    reF1_of_lt hp] at hs
  linarith

theorem ReMixPar.sigma1_Iio_one {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    (reSigma1 H).real (Set.Iio 1) = k2 / min k1 1 := by
  have := H.sigma1_prob
  have hs := ks_real_sum (reSigma1 H) 1
  rw [H.sigma1_Ioi, H.sigma1_atom, reF1_of_ge le_rfl] at hs
  linarith

/-- Firm 1's expected profit against firm 2's strategy at `p ≤ 1`: `p(1 − q̄₂)/clamp(p)`. -/
theorem ReMixPar.pay1 {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p ≤ 1) :
    ksPay reStepD k1 k2 (reSigma2 H) p = p * ((1 - k2) / reClamp k1 k2 p) := by
  obtain ⟨-, hs, hsm, -, -⟩ := H.consts
  have hk1 : 1 - k2 ≤ k1 := hsm.le.trans (min_le_left _ _)
  unfold ksPay ksExpSales
  rw [H.sigma2_Ioi, measureReal_def, H.sigma2_single, ENNReal.toReal_zero, H.sigma2_Iio,
    reStepD_of_le hp, max_eq_left hs.le, min_eq_right hk1]
  linear_combination (-p) * H.G_key p

/-- Firm 2's expected profit against firm 1's strategy at `p < 1`:
`p q̄₂(1 − q̄₂)/(min{q̄₁, 1} clamp(p))`. -/
theorem ReMixPar.pay2 {k1 k2 p : ℝ} (H : ReMixPar k1 k2) (hp : p < 1) :
    ksPay reStepD k2 k1 (reSigma1 H) p =
      p * (k2 * (1 - k2) / (min k1 1 * reClamp k1 k2 p)) := by
  obtain ⟨hm, -, -, hkm, hres⟩ := H.consts
  unfold ksPay ksExpSales
  rw [H.sigma1_Ioi, measureReal_def, H.sigma1_single hp, ENNReal.toReal_zero, H.sigma1_Iio hp,
    reF1_of_lt hp, reStepD_of_le hp.le, hres, min_eq_left H.lt_one.le]
  have hc := (H.clamp p).2.2.1
  obtain ⟨-, -, hsm, -, -⟩ := H.consts
  have hms : min k1 1 - (1 - k2) ≠ 0 := by linarith
  have hc' := hc.ne'
  have hm' := hm.ne'
  unfold reG
  field_simp
  ring

theorem ReMixPar.pay2_one {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    ksPay reStepD k2 k1 (reSigma1 H) 1 ≤ k2 * (1 - k2) / min k1 1 := by
  obtain ⟨hm, -, -, hkm, hres⟩ := H.consts
  have hr := H.ratio
  have htie : min k2 (max (reStepD 1 / 2) (reStepD 1 - k1)) ≤ k2 := min_le_left _ _
  unfold ksPay ksExpSales
  rw [H.sigma1_Ioi, reF1_of_ge le_rfl, H.sigma1_atom, H.sigma1_Iio_one, reStepD_of_le le_rfl,
    hres]
  rw [reStepD_of_le le_rfl] at htie
  have e : k2 * (1 - k2) / min k1 1 =
      (1 - k2 / min k1 1) * k2 + k2 / min k1 1 * (1 - min k1 1) := by
    field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left htie (show 0 ≤ 1 - k2 / min k1 1 by linarith)]

/-- **Review Exercise 25, the mixed-strategy region** (Tirole, p. 467). Let `0 < q̄₂ ≤ q̄₁`,
`q̄₂ < 1 < q̄₁ + q̄₂`, `m = min{q̄₁, 1}`, `p̲ = (1 − q̄₂)/m`. Firm 2 draws its price from
`G(p) = (m − (1 − q̄₂)/p)/(m − (1 − q̄₂))` on `[p̲, 1]` (no atoms), firm 1 from
`F(p) = (q̄₂/m)G(p)` on `[p̲, 1)` with an atom `1 − q̄₂/m` at `1`. This is a price equilibrium
(`IsKSMixedEqm`, efficient rationing, zero production cost) in which the larger firm earns its
residual monopoly profit `1 − q̄₂` and the smaller one `p̲q̄₂ = q̄₂(1 − q̄₂)/m`. -/
theorem review_exercise_25_mixed {k1 k2 : ℝ} (H : ReMixPar k1 k2) :
    IsKSMixedEqm reStepD k1 k2 (reSigma1 H) (reSigma2 H) (1 - k2) (k2 * (1 - k2) / min k1 1) ∧
      reLow k1 k2 = (1 - k2) / min k1 1 ∧
      (∀ p, reLow k1 k2 ≤ p → p ≤ 1 →
        reG k1 k2 p = (min k1 1 - (1 - k2) / p) / (min k1 1 - (1 - k2))) ∧
      (∀ p, (reSigma2 H) {p} = 0) ∧ (reSigma1 H).real {1} = 1 - k2 / min k1 1 ∧
      (reSigma1 H) (Set.Iio (reLow k1 k2) ∪ Set.Ioi 1) = 0 ∧
      (reSigma2 H) (Set.Iio (reLow k1 k2) ∪ Set.Ioi 1) = 0 := by
  obtain ⟨hm, hs, hsm, hkm, -⟩ := H.consts
  have hl := H.low
  have P1 := H.sigma1_prob
  have P2 := H.sigma2_prob
  have hk1 : 0 ≤ k1 := H.pos.le.trans H.le
  -- the payoff bounds
  have le1 : ∀ p, ksPay reStepD k1 k2 (reSigma2 H) p ≤ 1 - k2 := by
    intro p
    rcases le_or_gt p 1 with hp | hp
    · rw [H.pay1 hp]
      have hc := (H.clamp p).2.2.1
      have := mul_le_mul_of_nonneg_right ((H.clamp p).2.2.2 hp)
        (div_nonneg hs.le hc.le)
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    · rw [re25_pay_gt _ hk1 H.pos.le hp]; exact hs.le
  have eq1 : ∀ p, reLow k1 k2 ≤ p → p ≤ 1 → ksPay reStepD k1 k2 (reSigma2 H) p = 1 - k2 := by
    intro p h1 h2
    rw [H.pay1 h2, reClamp_mid h1 h2, mul_div_cancel₀ _ (hl.1.trans_le h1).ne']
  have le2 : ∀ p, ksPay reStepD k2 k1 (reSigma1 H) p ≤ k2 * (1 - k2) / min k1 1 := by
    intro p
    rcases lt_trichotomy p 1 with hp | hp | hp
    · rw [H.pay2 hp]
      have hc := (H.clamp p).2.2.1
      have h0 : 0 ≤ k2 * (1 - k2) / (min k1 1 * reClamp k1 k2 p) :=
        div_nonneg (mul_nonneg H.pos.le hs.le) (mul_pos hm hc).le
      have := mul_le_mul_of_nonneg_right ((H.clamp p).2.2.2 hp.le) h0
      rw [show reClamp k1 k2 p * (k2 * (1 - k2) / (min k1 1 * reClamp k1 k2 p)) =
        k2 * (1 - k2) / min k1 1 by field_simp] at this
      exact this
    · rw [hp]; exact H.pay2_one
    · rw [re25_pay_gt _ H.pos.le hk1 hp]
      exact div_nonneg (mul_nonneg H.pos.le hs.le) hm.le
  have eq2 : ∀ p, reLow k1 k2 ≤ p → p < 1 →
      ksPay reStepD k2 k1 (reSigma1 H) p = k2 * (1 - k2) / min k1 1 := by
    intro p h1 h2
    have hp0 : 0 < p := hl.1.trans_le h1
    rw [H.pay2 h2, reClamp_mid h1 h2.le]
    field_simp
  -- the supports
  have n1low : (reSigma1 H) (Set.Iio (reLow k1 k2)) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma1_Iio hl.2, H.G_low le_rfl, mul_zero]
  have n1top : (reSigma1 H) (Set.Ioi 1) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma1_Ioi, reF1_of_ge le_rfl, sub_self]
  have n2low : (reSigma2 H) (Set.Iio (reLow k1 k2)) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma2_Iio, H.G_low le_rfl]
  have n2top : (reSigma2 H) (Set.Ioi 1) = 0 := by
    rw [← measureReal_eq_zero_iff, H.sigma2_Ioi, H.G_top le_rfl, sub_self]
  have N1 := measure_union_null n1low n1top
  have N2 := measure_union_null n2low n2top
  have N2' := measure_union_null N2 (H.sigma2_single 1)
  refine ⟨⟨P1, P2, le1, ?_, le2, ?_⟩, rfl, fun p h1 h2 => by rw [reG, reClamp_mid h1 h2],
    H.sigma2_single, H.sigma1_atom, N1, N2⟩
  · rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) N1
    by_contra hc
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at hc
    exact hp (eq1 p hc.1 hc.2)
  · rw [ae_iff]
    refine measure_mono_null (fun p hp => ?_) N2'
    by_contra hc
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff, not_or,
      not_lt] at hc
    exact hp (eq2 p hc.1.1 (lt_of_le_of_ne hc.1.2 hc.2))

theorem re25_capSales_zero {kj p p' : ℝ} : capSales reStepD 0 kj p p' = 0 := by
  have h0 := reStepD_nonneg p
  unfold capSales
  split_ifs
  · exact min_eq_left h0
  · exact min_eq_left (le_max_right _ _)
  · exact min_eq_left ((div_nonneg h0 zero_le_two).trans (le_max_left _ _))

/-- With the rival at price `0` and capacity `kⱼ ≥ 1`, no price earns a positive profit. -/
theorem re25_zero_side {ki kj : ℝ} (hki : 0 ≤ ki) (hkj : 1 ≤ kj) (p : ℝ) :
    capProfit reStepD 0 ki kj p 0 ≤ capProfit reStepD 0 ki kj 0 0 := by
  have h0 : capProfit reStepD 0 ki kj 0 0 = 0 := by unfold capProfit; ring
  rw [h0]
  unfold capProfit
  rcases lt_trichotomy p 0 with h | h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (capSales_nonneg reStepD_nonneg hki)
  · rw [h]; ring_nf; exact le_rfl
  · have hD : reStepD p ≤ 1 := by unfold reStepD; split_ifs <;> norm_num
    rw [capSales_gt h, max_eq_right (by linarith), min_eq_right hki]
    ring_nf; exact le_rfl

/-- The price equilibrium achieving the reduced form when `q̄₂ ≤ q̄₁` and `q̄₁ + q̄₂ > 1`. -/
theorem re25_exists_le {k1 k2 : ℝ} (hk2 : 0 ≤ k2) (h21 : k2 ≤ k1) (hsum : 1 < k1 + k2) :
    ∃ σ1 σ2, IsKSMixedEqm reStepD k1 k2 σ1 σ2 (reKSGross k1 k2) (reKSGross k2 k1) := by
  have hk1 : 0 ≤ k1 := hk2.trans h21
  have g1 : reKSGross k1 k2 = max (1 - k2) 0 := by
    simp only [reKSGross, not_le.2 hsum, h21, ↓reduceIte]
  have hsum' : ¬ k2 + k1 ≤ 1 := by linarith
  rcases eq_or_lt_of_le hk2 with h0 | hpos
  · -- `q̄₂ = 0`: firm 1 is a monopolist and charges `1`
    subst h0
    have hk1' : 1 < k1 := by linarith
    have g2 : reKSGross 0 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte, not_le.2 (show (0 : ℝ) < k1 by linarith),
        zero_mul, zero_div]
    have r1 : capProfit reStepD 0 k1 0 1 1 = 1 := by
      unfold capProfit
      rw [capSales_eq, reStepD_of_le le_rfl, sub_zero,
        max_eq_right (by norm_num : (1 : ℝ) / 2 ≤ 1), min_eq_right hk1'.le, one_mul]
    have hne : IsCapNE reStepD 0 k1 0 1 1 := by
      refine ⟨fun p => ?_, fun p => ?_⟩
      · rw [r1]
        unfold capProfit
        rcases lt_trichotomy p 1 with h | h | h
        · rw [capSales_lt h, reStepD_of_le h.le, min_eq_right hk1'.le]; linarith
        · rw [h]; have := r1.le; unfold capProfit at this; exact this
        · rw [capSales_gt h, reStepD_of_gt h, zero_sub, max_eq_right (by norm_num),
            min_eq_right hk1]
          linarith
      · unfold capProfit
        rw [re25_capSales_zero, re25_capSales_zero]
        simp
    have E := ks_mixed_of_pure hne
    have v1 : capProfit reStepD 0 k1 0 1 1 = reKSGross k1 0 := by
      rw [g1, r1]; norm_num
    have v2 : capProfit reStepD 0 0 k1 1 1 = reKSGross 0 k1 := by
      rw [g2, capProfit, re25_capSales_zero, mul_zero]
    rw [v1, v2] at E
    exact ⟨_, _, E⟩
  rcases le_or_gt 1 k2 with hk21 | hk21
  · -- both capacities cover demand: Bertrand, price `0`
    have g2 : reKSGross k2 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs
      · exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith), mul_zero, zero_div]
    have hne : IsCapNE reStepD 0 k1 k2 0 0 :=
      ⟨re25_zero_side hk1 hk21, re25_zero_side hk2 (hk21.trans h21)⟩
    have E := ks_mixed_of_pure hne
    have v1 : capProfit reStepD 0 k1 k2 0 0 = reKSGross k1 k2 := by
      rw [g1, max_eq_right (by linarith)]; unfold capProfit; ring
    have v2 : capProfit reStepD 0 k2 k1 0 0 = reKSGross k2 k1 := by
      rw [g2]; unfold capProfit; ring
    rw [v1, v2] at E
    exact ⟨_, _, E⟩
  · -- the mixed-strategy region
    have H : ReMixPar k1 k2 := ⟨hpos, h21, hk21, hsum⟩
    have g2 : reKSGross k2 k1 = k2 * (1 - k2) / min k1 1 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs with h
      · have he : k1 = k2 := le_antisymm h h21
        rw [he, min_eq_left hk21.le, max_eq_left (by linarith)]
        field_simp
      · rw [max_eq_left (by linarith)]
    have E := (review_exercise_25_mixed H).1
    rw [g1, max_eq_left (by linarith), g2]
    exact ⟨_, _, E⟩

/-- **Review Exercise 25, the reduced form** (Tirole, p. 467). For all capacities
`q̄₁, q̄₂ ≥ 0` the price game with demand `D(p) = 1` (`p ≤ 1`), efficient rationing and zero
production cost has an equilibrium (pure if `q̄₁ + q̄₂ ≤ 1` or `min{q̄₁, q̄₂} ∈ {0} ∪ [1, ∞)`,
mixed otherwise, `review_exercise_25_mixed`) paying the reduced-form gross profits
`reKSGross q̄₁ q̄₂` and `reKSGross q̄₂ q̄₁`. -/
theorem review_exercise_25_reduced {k1 k2 : ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) :
    ∃ σ1 σ2, IsKSMixedEqm reStepD k1 k2 σ1 σ2 (reKSGross k1 k2) (reKSGross k2 k1) := by
  rcases le_or_gt (k1 + k2) 1 with hs | hs
  · have g1 : reKSGross k1 k2 = k1 := by simp only [reKSGross, hs, ↓reduceIte]
    have g2 : reKSGross k2 k1 = k2 := by
      simp only [reKSGross, show k2 + k1 ≤ 1 by linarith, ↓reduceIte]
    rw [g1, g2]
    exact ⟨_, _, (review_exercise_25_pure hk1 hk2 hs).1⟩
  · rcases le_total k2 k1 with h | h
    · exact re25_exists_le hk2 h hs
    · obtain ⟨σ2, σ1, E⟩ := re25_exists_le hk1 h (by linarith)
      exact ⟨σ1, σ2, E.symm⟩

/-- Net reduced-form profit with capacity cost `c₀` per unit. -/
noncomputable def reKSNet (c0 ki kj : ℝ) : ℝ := reKSGross ki kj - c0 * ki

/-- A Nash equilibrium of the reduced-form capacity game (capacities `≥ 0`). -/
def IsReCapEqm (c0 k1 k2 : ℝ) : Prop :=
  0 ≤ k1 ∧ 0 ≤ k2 ∧ (∀ k, 0 ≤ k → reKSNet c0 k k2 ≤ reKSNet c0 k1 k2) ∧
    ∀ k, 0 ≤ k → reKSNet c0 k k1 ≤ reKSNet c0 k2 k1

theorem re25_gross_pure {ki kj : ℝ} (h : ki + kj ≤ 1) : reKSGross ki kj = ki := by
  simp only [reKSGross, h, ↓reduceIte]

/-- At `kᵢ + kⱼ = 1`, firm `i` has no profitable capacity deviation iff `(1 − c₀)kⱼ ≤ kᵢ`: the
"if" direction. -/
theorem re25_side_ok {c0 ki kj : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) (hki : 0 ≤ ki)
    (hsum : ki + kj = 1) (hcond : (1 - c0) * kj ≤ ki) :
    ∀ k, 0 ≤ k → reKSNet c0 k kj ≤ reKSNet c0 ki kj := by
  intro k hk
  unfold reKSNet
  rw [re25_gross_pure hsum.le]
  rcases le_or_gt (k + kj) 1 with h | h
  · rw [re25_gross_pure h]; nlinarith
  · by_cases hjk : kj ≤ k
    · simp only [reKSGross, not_le.2 h, hjk, ↓reduceIte]
      rw [max_eq_left (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (show ki ≤ k by linarith) hc0.le]
    · push Not at hjk
      have hkj1 : kj ≤ 1 := by linarith
      have hkj0 : 0 < kj := lt_of_le_of_lt hk hjk
      simp only [reKSGross, not_le.2 h, not_le.2 hjk, ↓reduceIte]
      rw [max_eq_left (by linarith), min_eq_left hkj1]
      have key : k * (1 - k) ≤ (ki - c0 * ki + c0 * k) * kj := by
        have hki' : ki = 1 - kj := by linarith
        subst hki'
        nlinarith [mul_nonneg (show 0 ≤ k - (1 - kj) by linarith)
          (show 0 ≤ k - (1 - c0) * kj by linarith)]
      have := (div_le_iff₀ hkj0).2 key
      linarith

/-- The "only if" direction: if `kᵢ < (1 − c₀)kⱼ`, a slightly larger capacity pays more. -/
theorem re25_side_bad {c0 ki kj : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) (hki : 0 ≤ ki)
    (hsum : ki + kj = 1) (hbad : ki < (1 - c0) * kj) :
    ∃ k, 0 ≤ k ∧ reKSNet c0 ki kj < reKSNet c0 k kj := by
  have hkj : 0 < kj := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - c0 by linarith) hc]
  have hkj1 : kj ≤ 1 := by linarith
  set t := ((1 - c0) * kj - ki) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have htk : ki + t < kj := by rw [ht]; nlinarith
  refine ⟨ki + t, by linarith, ?_⟩
  unfold reKSNet
  rw [re25_gross_pure hsum.le]
  simp only [reKSGross, not_le.2 (show 1 < ki + t + kj by linarith),
    not_le.2 htk, ↓reduceIte]
  rw [max_eq_left (by linarith), min_eq_left hkj1]
  have e : (ki + t) * (1 - (ki + t)) / kj - c0 * (ki + t) - (ki - c0 * ki) = t ^ 2 / kj := by
    have hki' : ki = 1 - kj := by linarith
    rw [hki'] at ht ⊢
    field_simp
    rw [ht]
    ring
  have : 0 < t ^ 2 / kj := by positivity
  linarith

/-- With `kᵢ ≥ kⱼ` and `kᵢ + kⱼ > 1`, firm `i` gains by cutting its capacity. -/
theorem re25_sum_gt_bad {c0 ki kj : ℝ} (hc0 : 0 < c0) (hji : kj ≤ ki)
    (hs : 1 < ki + kj) : ∃ k, 0 ≤ k ∧ reKSNet c0 ki kj < reKSNet c0 k kj := by
  have g : reKSGross ki kj = max (1 - kj) 0 := by
    simp only [reKSGross, not_le.2 hs, hji, ↓reduceIte]
  rcases lt_or_ge kj 1 with h | h
  · refine ⟨1 - kj, by linarith, ?_⟩
    unfold reKSNet
    rw [g, re25_gross_pure (by linarith), max_eq_left (by linarith)]
    nlinarith
  · refine ⟨0, le_rfl, ?_⟩
    have g0 : reKSGross 0 kj = 0 := by
      unfold reKSGross
      split_ifs with h1 h2
      · rfl
      · linarith
      · simp
    unfold reKSNet
    rw [g, g0, max_eq_right (by linarith)]
    nlinarith

/-- **Review Exercise 25, the capacity game** (Tirole, p. 467). With capacity cost
`c₀ ∈ (0, 1)` (Tirole leaves `c₀` implicit; `c₀ < 1` makes capacity worth building), `(q̄₁, q̄₂)`
is a Nash equilibrium of the reduced-form capacity game iff `q̄₁ + q̄₂ = 1` and
`(1 − c₀)q̄ⱼ ≤ q̄ᵢ` for both firms: total capacity equals demand (market price `1`), and the
smaller capacity is at least `1 − c₀` times the larger one. -/
theorem review_exercise_25_capacity {c0 k1 k2 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) :
    IsReCapEqm c0 k1 k2 ↔
      0 ≤ k1 ∧ 0 ≤ k2 ∧ k1 + k2 = 1 ∧ (1 - c0) * k2 ≤ k1 ∧ (1 - c0) * k1 ≤ k2 := by
  constructor
  · rintro ⟨hk1, hk2, d1, d2⟩
    have hsum : k1 + k2 = 1 := by
      rcases lt_trichotomy (k1 + k2) 1 with h | h | h
      · exfalso
        have := d1 (1 - k2) (by linarith)
        unfold reKSNet at this
        rw [re25_gross_pure (by linarith), re25_gross_pure h.le] at this
        nlinarith
      · exact h
      · exfalso
        rcases le_total k2 k1 with h21 | h12
        · obtain ⟨k, hk, hlt⟩ := re25_sum_gt_bad hc0 h21 h
          linarith [d1 k hk]
        · obtain ⟨k, hk, hlt⟩ := re25_sum_gt_bad hc0 h12 (by linarith)
          linarith [d2 k hk]
    refine ⟨hk1, hk2, hsum, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      obtain ⟨k, hk, hlt⟩ := re25_side_bad hc0 hc1 hk1 hsum hc
      linarith [d1 k hk]
    · by_contra hc
      push Not at hc
      obtain ⟨k, hk, hlt⟩ := re25_side_bad hc0 hc1 hk2 (by linarith) hc
      linarith [d2 k hk]
  · rintro ⟨hk1, hk2, hsum, h1, h2⟩
    exact ⟨hk1, hk2, re25_side_ok hc0 hc1 hk1 hsum h1,
      re25_side_ok hc0 hc1 hk2 (by linarith) h2⟩

/-! ### Review Exercise 25: uniqueness of the price-equilibrium payoffs -/

/-- At prices `p ≤ 1` the step demand is `1`: the payoff against `τ` in terms of the three
sales levels (rival dearer, tie, rival cheaper). -/
theorem re25_pay_formula (τ : Measure ℝ) {ki kj p : ℝ} (hp : p ≤ 1) :
    ksPay reStepD ki kj τ p = p * (τ.real (Set.Ioi p) * min ki 1 +
      τ.real {p} * min ki (max (1 / 2) (1 - kj)) +
        τ.real (Set.Iio p) * min ki (max (1 - kj) 0)) := by
  unfold ksPay ksExpSales
  rw [reStepD_of_le hp]

/-- If firm `i` earns more than its residual profit `min{kᵢ, (1 − kⱼ)⁺}`, almost every price it
charges lies in `(0, 1]` and is matched or exceeded by the rival with positive probability. -/
theorem re25_ae_top (τ : Measure ℝ) [IsProbabilityMeasure τ] {σ : Measure ℝ} {ki kj V : ℝ}
    (hki : 0 ≤ ki) (hkj : 0 ≤ kj) (hae : ∀ᵐ p ∂σ, ksPay reStepD ki kj τ p = V)
    (hV : min ki (max (1 - kj) 0) < V) :
    ∀ᵐ p ∂σ, 0 < p ∧ p ≤ 1 ∧ 0 < τ.real (Set.Ici p) := by
  have hB0 : 0 ≤ min ki (max (1 - kj) 0) := le_min hki (le_max_right _ _)
  filter_upwards [hae] with p hp
  have hp1 : p ≤ 1 := by
    by_contra h
    rw [re25_pay_gt τ hki hkj (not_le.1 h)] at hp
    linarith
  have hES0 := ks_es_nonneg τ (D := reStepD) (p := p) hki hkj (reStepD_nonneg p)
  have hp0 : 0 < p := by
    by_contra h
    have : ksPay reStepD ki kj τ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hES0
    linarith
  refine ⟨hp0, hp1, ?_⟩
  by_contra h
  have h0 : τ.real (Set.Ici p) = 0 := le_antisymm (not_lt.1 h) measureReal_nonneg
  have hI := ks_real_Ici τ p
  have hs := ks_real_sum τ p
  have w1 : 0 ≤ τ.real (Set.Ioi p) := measureReal_nonneg
  have w2 : 0 ≤ τ.real {p} := measureReal_nonneg
  have e1 : τ.real (Set.Ioi p) = 0 := by linarith
  have e2 : τ.real {p} = 0 := by linarith
  have e3 : τ.real (Set.Iio p) = 1 := by linarith
  rw [re25_pay_formula τ hp1, e1, e2, e3] at hp
  nlinarith

/-- The top `u ≤ 1` of the support of a mixed strategy carried by `(0, 1]`: every `p < u` has
`Pr{p' ≥ p} > 0` and `Pr{p' > u} = 0`. -/
theorem re25_top_facts (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (h : ∀ᵐ p ∂τ, 0 < p ∧ p ≤ 1) :
    ∃ u, u ≤ 1 ∧ (∀ p, p < u → 0 < τ.real (Set.Ici p)) ∧ τ (Set.Ioi u) = 0 := by
  set S := {p | 0 < τ.real (Set.Ici p)} with hS
  have h0 : τ (Set.Iic 0) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro p hp hc
    exact absurd hc.1 (not_lt.2 hp)
  have h1 : τ (Set.Ioi 1) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro p hp hc
    exact absurd hc.2 (not_le.2 hp)
  have h0S : (0 : ℝ) ∈ S := by
    change 0 < τ.real (Set.Ici 0)
    have hs := ks_real_sum τ 0
    have e1 : τ.real {0} = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h0)
    have e2 : τ.real (Set.Iio 0) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null Set.Iio_subset_Iic_self h0)
    rw [ks_real_Ici]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨1, fun p hp => ?_⟩
    by_contra hlt
    have : τ.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 (not_le.1 hlt)) h1)
    change 0 < τ.real (Set.Ici p) at hp
    linarith
  refine ⟨sSup S, csSup_le ⟨0, h0S⟩ fun p hp => ?_, fun p hp => ?_, ?_⟩
  · by_contra hlt
    have : τ.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 (not_le.1 hlt)) h1)
    change 0 < τ.real (Set.Ici p) at hp
    linarith
  · obtain ⟨a, ha, hpa⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hp
    exact lt_of_lt_of_le ha (measureReal_mono (Set.Ici_subset_Ici.2 hpa.le))
  · rw [ks_Ioi_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : sSup S + 1 / ((n : ℝ) + 1) ∉ S := fun h => by
      have := le_csSup hbdd h
      linarith
    have h0 : τ.real (Set.Ici (sSup S + 1 / ((n : ℝ) + 1))) = 0 :=
      le_antisymm (not_lt.1 hnot) measureReal_nonneg
    exact measure_mono_null Set.Ioi_subset_Ici_self ((measureReal_eq_zero_iff).1 h0)

/-- Review Exercise 25, the top of the supports (Lemma 3's step (3) for the step demand). In a
price equilibrium both firms cannot earn more than their residual profits
`min{kᵢ, (1 − kⱼ)⁺}` if firm 1 strictly prefers undercutting to a tie at price `1`. -/
theorem re25_top {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2)
    (hT : min k1 (max (1 / 2) (1 - k2)) < min k1 1)
    (h1 : min k1 (max (1 - k2) 0) < V1) (h2 : min k2 (max (1 - k1) 0) < V2) : False := by
  obtain ⟨hP1, hP2, hbr1, hae1, hbr2, hae2⟩ := E
  set m := min k1 1 with hm
  set T1 := min k1 (max (1 / 2) (1 - k2)) with hT1
  set B1 := min k1 (max (1 - k2) 0) with hB1
  set B2 := min k2 (max (1 - k1) 0) with hB2
  set T2 := min k2 (max (1 / 2) (1 - k1)) with hT2
  have hB10 : 0 ≤ B1 := le_min hk1 (le_max_right _ _)
  have hB20 : 0 ≤ B2 := le_min hk2 (le_max_right _ _)
  have hBT1 : B1 ≤ T1 :=
    min_le_min le_rfl (max_le (le_max_right _ _) (le_max_of_le_left (by norm_num)))
  have hT20 : 0 ≤ T2 := le_min hk2 (le_max_of_le_left (by norm_num))
  have hT2k : T2 ≤ min k2 1 := min_le_min le_rfl (max_le (by norm_num) (by linarith))
  have A1 := re25_ae_top σ2 hk1 hk2 hae1 h1
  have A2 := re25_ae_top σ1 hk2 hk1 hae2 h2
  obtain ⟨u1, hu1, hu1p, hu1n⟩ := re25_top_facts σ1 (by
    filter_upwards [A1] with p hp using ⟨hp.1, hp.2.1⟩)
  obtain ⟨u2, hu2, hu2p, hu2n⟩ := re25_top_facts σ2 (by
    filter_upwards [A2] with p hp using ⟨hp.1, hp.2.1⟩)
  -- each firm's prices lie below the other's top
  have c12 : σ1 (Set.Ioi u2) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 A1)
    intro p hp hc
    have : σ2.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 hp) hu2n)
    linarith [hc.2.2]
  have c21 : σ2 (Set.Ioi u1) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 A2)
    intro p hp hc
    have : σ1.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.Ici_subset_Ioi.2 hp) hu1n)
    linarith [hc.2.2]
  have hu12 : u1 = u2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hp := hu2p ((u1 + u2) / 2) (by linarith)
      have : σ2.real (Set.Ici ((u1 + u2) / 2)) = 0 := (measureReal_eq_zero_iff).2
        (measure_mono_null (Set.Ici_subset_Ioi.2 (by linarith)) c21)
      linarith
    · have hp := hu1p ((u1 + u2) / 2) (by linarith)
      have : σ1.real (Set.Ici ((u1 + u2) / 2)) = 0 := (measureReal_eq_zero_iff).2
        (measure_mono_null (Set.Ici_subset_Ioi.2 (by linarith)) c12)
      linarith
  rw [← hu12] at hu2 hu2p hu2n c12
  set u := u1 with hu
  have hIoi2 : σ2.real (Set.Ioi u) = 0 := (measureReal_eq_zero_iff).2 hu2n
  have hIoi1 : σ1.real (Set.Ioi u) = 0 := (measureReal_eq_zero_iff).2 hu1n
  rcases (measureReal_nonneg : 0 ≤ σ2.real {u}).lt_or_eq with ha2 | ha2
  · -- firm 2 has an atom at `u`
    have hpay2 : ksPay reStepD k2 k1 σ1 u = V2 := by
      obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae2 (s := {u})
        (fun h => by rw [measureReal_def, h, ENNReal.toReal_zero] at ha2; exact lt_irrefl _ ha2)
      rw [Set.mem_singleton_iff.1 hp] at hpv
      exact hpv
    have hs1 := ks_real_sum σ1 u
    have hu0 : 0 < u := by
      by_contra h
      have hES0 := ks_es_nonneg σ1 (D := reStepD) (p := u) hk2 hk1 (reStepD_nonneg u)
      have : ksPay reStepD k2 k1 σ1 u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hES0
      linarith
    rcases (measureReal_nonneg : 0 ≤ σ1.real {u}).lt_or_eq with ha1 | ha1
    · -- both firms have an atom at `u`: firm 1 undercuts
      have hpay1 : ksPay reStepD k1 k2 σ2 u = V1 := by
        obtain ⟨p, hp, hpv⟩ := g9_exists_of_ae hae1 (s := {u})
          (fun h => by
            rw [measureReal_def, h, ENNReal.toReal_zero] at ha1; exact lt_irrefl _ ha1)
        rw [Set.mem_singleton_iff.1 hp] at hpv
        exact hpv
      have hs2 := ks_real_sum σ2 u
      set a := σ2.real {u} with ha
      rw [re25_pay_formula σ2 hu2, hIoi2] at hpay1
      have hIio : σ2.real (Set.Iio u) = 1 - a := by linarith
      rw [hIio] at hpay1
      set X := m * a + B1 * (1 - a) with hX
      set Y := T1 * a + B1 * (1 - a) with hY
      have ha1' : a ≤ 1 := measureReal_le_one
      have hY0 : 0 ≤ Y := by
        have : 0 ≤ T1 * a := mul_nonneg (hB10.trans hBT1) ha2.le
        have : 0 ≤ B1 * (1 - a) := mul_nonneg hB10 (by linarith)
        linarith
      have hXY : Y < X := by
        have : T1 * a < m * a := mul_lt_mul_of_pos_right hT ha2
        linarith
      have hX0 : 0 < X := lt_of_le_of_lt hY0 hXY
      set p' := u * (X + Y) / (2 * X) with hp'
      have hp'0 : 0 ≤ p' := by positivity
      have hp'u : p' < u := by
        rw [hp', div_lt_iff₀ (by positivity)]
        nlinarith
      have hdev := hbr1 p'
      rw [re25_pay_formula σ2 (hp'u.le.trans hu2)] at hdev
      have hs' := ks_real_sum σ2 p'
      have hw : a ≤ σ2.real (Set.Ioi p') :=
        measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hp'u))
      have w2 : 0 ≤ σ2.real {p'} := measureReal_nonneg
      have w3 : 0 ≤ σ2.real (Set.Iio p') := measureReal_nonneg
      have hmB : B1 ≤ m := hBT1.trans hT.le
      have hES : X ≤ σ2.real (Set.Ioi p') * m + σ2.real {p'} * T1 +
          σ2.real (Set.Iio p') * B1 := by
        nlinarith [mul_le_mul_of_nonneg_left hBT1 w2,
          mul_le_mul_of_nonneg_right hw (show 0 ≤ m - B1 by linarith)]
      have hval : p' * X = u * (X + Y) / 2 := by rw [hp']; field_simp
      have h3 : p' * X ≤ p' * (σ2.real (Set.Ioi p') * m + σ2.real {p'} * T1 +
          σ2.real (Set.Iio p') * B1) := mul_le_mul_of_nonneg_left hES hp'0
      linarith [mul_pos hu0 (sub_pos.2 hXY)]
    · -- only firm 2 has an atom at `u`: it is undercut almost surely there
      rw [re25_pay_formula σ1 hu2, hIoi1, ← ha1] at hpay2
      have w3 : σ1.real (Set.Iio u) ≤ 1 := measureReal_le_one
      have : u * (σ1.real (Set.Iio u) * B2) ≤ B2 := by
        nlinarith [mul_le_mul_of_nonneg_right w3 hB20, mul_nonneg hu0.le hB20]
      nlinarith
  · -- firm 2 has no atom at `u`: firm 1's prices near `u` almost never sell above `B1`
    have hIci : σ2 (Set.Ici u) = 0 := by
      rw [← Set.Ioi_insert, Set.insert_eq]
      exact measure_union_null ((measureReal_eq_zero_iff).1 ha2.symm) hu2n
    have hTt := tendsto_measure_iInter_atTop (μ := σ2)
      (s := fun n : ℕ => Set.Ici (u - 1 / ((n : ℝ) + 1)))
      (fun n => measurableSet_Ici.nullMeasurableSet)
      (fun n k hnk => Set.Ici_subset_Ici.2 (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        linarith)) ⟨0, measure_ne_top _ _⟩
    rw [g9_Ici_iInter, hIci] at hTt
    have hm0 : 0 < m := lt_of_le_of_lt (le_min hk1 (le_max_of_le_left (by norm_num))) hT
    have hε : 0 < (V1 - B1) / m := div_pos (by linarith) hm0
    obtain ⟨n, hn⟩ := (hTt.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    set p0 := u - 1 / ((n : ℝ) + 1) with hp0
    have hn' : σ2.real (Set.Ici p0) < (V1 - B1) / m := ENNReal.toReal_lt_of_lt_ofReal hn
    have hp0u : p0 < u := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hnull : σ1 (Set.Ici p0) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 (hae1.and A1))
      rintro x hx ⟨hxv, hx0, hx1, -⟩
      have hx : p0 ≤ x := hx
      rw [re25_pay_formula σ2 hx1] at hxv
      have hs := ks_real_sum σ2 x
      have hI := ks_real_Ici σ2 x
      have hmono : σ2.real (Set.Ici x) ≤ σ2.real (Set.Ici p0) :=
        measureReal_mono (Set.Ici_subset_Ici.2 hx)
      have w1 : 0 ≤ σ2.real (Set.Ioi x) := measureReal_nonneg
      have w2 : 0 ≤ σ2.real {x} := measureReal_nonneg
      have w3 : 0 ≤ σ2.real (Set.Iio x) := measureReal_nonneg
      have hTm : T1 ≤ m := hT.le
      have e1 : σ2.real {x} * T1 ≤ σ2.real {x} * m := mul_le_mul_of_nonneg_left hTm w2
      have e2 : σ2.real (Set.Iio x) * B1 ≤ B1 := mul_le_of_le_one_left hB10 measureReal_le_one
      have e3 : m * σ2.real (Set.Ici x) ≤ m * σ2.real (Set.Ici p0) :=
        mul_le_mul_of_nonneg_left hmono hm0.le
      rw [hI] at e3
      have hbd : m * σ2.real (Set.Ici p0) < V1 - B1 := by
        rwa [lt_div_iff₀ hm0, mul_comm] at hn'
      set S := σ2.real (Set.Ioi x) * m + σ2.real {x} * T1 + σ2.real (Set.Iio x) * B1 with hSdef
      have hS0 : 0 ≤ S := by
        have : 0 ≤ σ2.real {x} * T1 := mul_nonneg w2 (hB10.trans hBT1)
        have : 0 ≤ σ2.real (Set.Ioi x) * m := mul_nonneg w1 hm0.le
        have : 0 ≤ σ2.real (Set.Iio x) * B1 := mul_nonneg w3 hB10
        linarith
      have hxS : x * S ≤ S := mul_le_of_le_one_left hS0 hx1
      linarith
    have := hu1p p0 hp0u
    rw [(measureReal_eq_zero_iff).2 hnull] at this
    exact lt_irrefl _ this

/-- Review Exercise 25, the bottom of the supports: if firm 1 earns `V₁ > 0`, it never charges
below `V₁/min{k₁, 1}`, so firm 2 earns at least `min{k₂, 1}V₁/min{k₁, 1}` by undercutting. -/
theorem re25_bottom {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) (hV1 : 0 < V1) :
    min k2 1 * V1 / min k1 1 ≤ V2 := by
  obtain ⟨hP1, hP2, hbr1, hae1, hbr2, hae2⟩ := E
  have hVle : V1 ≤ min k1 1 := by
    obtain ⟨p, hp⟩ := hae1.exists
    rw [← hp]; exact re25_pay_le σ2 hk1 hk2 p
  have hm0 : 0 < min k1 1 := lt_of_lt_of_le hV1 hVle
  have hlow : σ1 (Set.Iio (V1 / min k1 1)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae1)
    intro p hp hc
    have hp : p < V1 / min k1 1 := hp
    have hES0 := ks_es_nonneg σ2 (D := reStepD) (p := p) hk1 hk2 (reStepD_nonneg p)
    have hcap := ks_es_le_cap σ2 (D := reStepD) (p := p) hk1 hk2 (reStepD_nonneg p)
    have hcap' : ksExpSales reStepD k1 k2 σ2 p ≤ min k1 1 :=
      hcap.trans (min_le_min le_rfl (by unfold reStepD; split_ifs <;> norm_num))
    unfold ksPay at hc
    rcases le_or_gt p 0 with h0 | h0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hES0]
    · have := (lt_div_iff₀ hm0).1 hp
      nlinarith [mul_le_mul_of_nonneg_left hcap' h0.le]
  have hund : ∀ p, 0 ≤ p → p < V1 / min k1 1 → p * min k2 1 ≤ V2 := by
    intro p hp0 hp
    have hnull : σ1 (Set.Iic p) = 0 := measure_mono_null (Set.Iic_subset_Iio.2 hp) hlow
    have hp1 : p ≤ 1 := by
      have : V1 / min k1 1 ≤ 1 := (div_le_one hm0).2 hVle
      linarith
    have := hbr2 p
    unfold ksPay at this
    rwa [ks_es_of_null σ1 hnull, reStepD_of_le hp1] at this
  have hV20 : 0 ≤ V2 := by have := hbr2 0; rwa [ks_pay_zero] at this
  set x := V1 / min k1 1 with hx
  have hx0 : 0 < x := div_pos hV1 hm0
  have hc0 : 0 ≤ min k2 1 := le_min hk2 zero_le_one
  have goal : x * min k2 1 ≤ V2 := by
    by_contra hlt
    push Not at hlt
    have hc : 0 < min k2 1 := by
      by_contra h
      have : min k2 1 = 0 := le_antisymm (not_lt.1 h) hc0
      rw [this, mul_zero] at hlt
      linarith
    set p := (max 0 (V2 / min k2 1) + x) / 2 with hp
    have hlt' : V2 / min k2 1 < x := (div_lt_iff₀ hc).2 hlt
    have hpx : p < x := by rw [hp]; linarith [max_lt hx0 hlt']
    have hp0 : 0 ≤ p := by rw [hp]; linarith [le_max_left 0 (V2 / min k2 1)]
    have hpV : V2 / min k2 1 < p := by rw [hp]; linarith [le_max_right 0 (V2 / min k2 1)]
    have := hund p hp0 hpx
    have := (div_lt_iff₀ hc).1 hpV
    linarith
  calc min k2 1 * V1 / min k1 1 = x * min k2 1 := by rw [hx]; ring
    _ ≤ V2 := goal

/-- **Review Exercise 25, uniqueness of the payoffs in the mixed region** (Tirole, p. 467), the
analogue of Lemma 3 for the step demand. Let `0 < q̄₂ ≤ q̄₁`, `q̄₂ < 1 < q̄₁ + q̄₂`,
`m = min{q̄₁, 1}`. In every price equilibrium the larger firm earns its residual monopoly profit
`1 − q̄₂` and the smaller one `q̄₂(1 − q̄₂)/m` (the payoffs of `review_exercise_25_mixed`). -/
theorem review_exercise_25_unique {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (H : ReMixPar k1 k2)
    (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    V1 = 1 - k2 ∧ V2 = k2 * (1 - k2) / min k1 1 := by
  obtain ⟨hm, hs, hsm, hkm, hB2⟩ := H.consts
  have hk2 := H.pos
  have hk1 : 0 ≤ k1 := H.pos.le.trans H.le
  have hsum := H.sum
  have hk21 := H.lt_one
  obtain ⟨l1, -, -, -⟩ := re25_bounds hk1 hk2.le E
  have e1 : min k1 (max (1 - k2) 0) = 1 - k2 := by
    rw [max_eq_left (by linarith)]; exact min_eq_right (by linarith)
  rw [e1] at l1
  have hV1 : 0 < V1 := by linarith
  have hk2m : min k2 1 = k2 := min_eq_left hk21.le
  have b1 := re25_bottom hk1 hk2.le E hV1
  rw [hk2m] at b1
  have hV2 : 0 < V2 := lt_of_lt_of_le (by positivity) b1
  have b2 := re25_bottom hk2.le hk1 E.symm hV2
  rw [hk2m] at b2
  have hV2eq : V2 = k2 * V1 / min k1 1 := by
    refine le_antisymm ?_ b1
    rw [le_div_iff₀ hm]
    have := (div_le_iff₀ hk2).1 b2
    linarith
  have hk1h : 1 / 2 < k1 := by linarith [H.le]
  have hT : min k1 (max (1 / 2) (1 - k2)) < min k1 1 :=
    lt_of_le_of_lt (min_le_right _ _)
      (max_lt (lt_min hk1h (by norm_num)) (lt_min (by linarith) (by linarith)))
  have hV1eq : V1 = 1 - k2 := by
    refine le_antisymm ?_ l1
    by_contra hgt
    push Not at hgt
    refine re25_top hk1 hk2.le E hT (by rw [e1]; exact hgt) ?_
    rw [hB2, hV2eq]
    have key : (1 - min k1 1) * min k1 1 ≤ k2 * (1 - k2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hkm) (show 0 ≤ min k1 1 + k2 - 1 by linarith)]
    rw [lt_div_iff₀ hm]
    nlinarith
  exact ⟨hV1eq, by rw [hV2eq, hV1eq]⟩

/-- Review Exercise 25: uniqueness of the payoffs when `q̄₂ ≤ q̄₁` and `q̄₁ + q̄₂ > 1`
(monopoly if `q̄₂ = 0`, Bertrand if `q̄₂ ≥ 1`, the mixed region otherwise). -/
theorem re25_unique_le {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk2 : 0 ≤ k2) (h21 : k2 ≤ k1)
    (hsum : 1 < k1 + k2) (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    V1 = reKSGross k1 k2 ∧ V2 = reKSGross k2 k1 := by
  have hk1 : 0 ≤ k1 := hk2.trans h21
  have g1 : reKSGross k1 k2 = max (1 - k2) 0 := by
    simp only [reKSGross, not_le.2 hsum, h21, ↓reduceIte]
  have hsum' : ¬ k2 + k1 ≤ 1 := by linarith
  obtain ⟨l1, u1, l2, u2⟩ := re25_bounds hk1 hk2 E
  rcases eq_or_lt_of_le hk2 with h0 | hpos
  · -- `q̄₂ = 0`: monopoly
    subst h0
    have hk1' : 1 < k1 := by linarith
    have g2 : reKSGross 0 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte, not_le.2 (show (0 : ℝ) < k1 by linarith),
        zero_mul, zero_div]
    rw [g1, g2, sub_zero, max_eq_left zero_le_one]
    rw [sub_zero, max_eq_left zero_le_one, min_eq_right hk1'.le] at l1
    rw [min_eq_right hk1'.le] at u1
    rw [min_eq_left (le_max_right _ _)] at l2
    rw [min_eq_left zero_le_one] at u2
    exact ⟨le_antisymm u1 l1, le_antisymm u2 l2⟩
  rcases le_or_gt 1 k2 with hk21 | hk21
  · -- both capacities cover the demand: Bertrand, zero profits
    have g2 : reKSGross k2 k1 = 0 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs
      · exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith), mul_zero, zero_div]
    have z1 : min k1 (max (1 - k2) 0) = 0 := by
      rw [max_eq_right (by linarith)]; exact min_eq_right hk1
    have z2 : min k2 (max (1 - k1) 0) = 0 := by
      rw [max_eq_right (by linarith)]; exact min_eq_right hk2
    have m1 : min k1 1 = 1 := min_eq_right (by linarith)
    have m2 : min k2 1 = 1 := min_eq_right hk21
    have hT : min k1 (max (1 / 2) (1 - k2)) < min k1 1 := by
      rw [max_eq_left (by linarith), m1]
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    rw [z1] at l1
    rw [z2] at l2
    have hpos1 : ¬ 0 < V1 := fun hV1 => by
      have b := re25_bottom hk1 hk2 E hV1
      rw [m1, m2] at b
      exact re25_top hk1 hk2 E hT (by rw [z1]; exact hV1) (by rw [z2]; linarith)
    have hpos2 : ¬ 0 < V2 := fun hV2 => by
      have b := re25_bottom hk2 hk1 E.symm hV2
      rw [m1, m2] at b
      exact re25_top hk1 hk2 E hT (by rw [z1]; linarith) (by rw [z2]; exact hV2)
    rw [g1, g2, max_eq_right (by linarith)]
    exact ⟨le_antisymm (not_lt.1 hpos1) l1, le_antisymm (not_lt.1 hpos2) l2⟩
  · -- the mixed-strategy region
    have H : ReMixPar k1 k2 := ⟨hpos, h21, hk21, hsum⟩
    have g2 : reKSGross k2 k1 = k2 * (1 - k2) / min k1 1 := by
      simp only [reKSGross, hsum', ↓reduceIte]
      split_ifs with h
      · have he : k1 = k2 := le_antisymm h h21
        rw [he, min_eq_left hk21.le, max_eq_left (by linarith)]
        field_simp
      · rw [max_eq_left (by linarith)]
    obtain ⟨v1, v2⟩ := review_exercise_25_unique H E
    rw [g1, g2, max_eq_left (by linarith)]
    exact ⟨v1, v2⟩

/-- **Review Exercise 25, the reduced form is the only one** (Tirole, p. 467). For all capacities
`q̄₁, q̄₂ ≥ 0`, every price equilibrium (`IsKSMixedEqm`) pays exactly the reduced-form gross
profits `reKSGross q̄₁ q̄₂` and `reKSGross q̄₂ q̄₁` (existence: `review_exercise_25_reduced`). -/
theorem review_exercise_25_payoffs {k1 k2 V1 V2 : ℝ} {σ1 σ2 : Measure ℝ} (hk1 : 0 ≤ k1)
    (hk2 : 0 ≤ k2) (E : IsKSMixedEqm reStepD k1 k2 σ1 σ2 V1 V2) :
    V1 = reKSGross k1 k2 ∧ V2 = reKSGross k2 k1 := by
  rcases le_or_gt (k1 + k2) 1 with hs | hs
  · rw [re25_gross_pure hs, re25_gross_pure (by linarith)]
    exact (review_exercise_25_pure hk1 hk2 hs).2 σ1 σ2 V1 V2 E
  · rcases le_total k2 k1 with h | h
    · exact re25_unique_le hk2 h hs E
    · obtain ⟨v2, v1⟩ := re25_unique_le hk1 h (by linarith) E.symm
      exact ⟨v1, v2⟩

/-- **Review Exercise 25, the capacity game for any selection of price equilibria** (Tirole,
p. 467). Let `W(kᵢ, kⱼ)` be firm `i`'s payoff in some price equilibrium after every pair of
capacities (for instance `W = reKSGross`, `review_exercise_25_reduced`). Then the capacity game
with payoffs `W(kᵢ, kⱼ) − c₀kᵢ` has exactly the equilibria of `review_exercise_25_capacity`:
`q̄₁ + q̄₂ = 1` and `(1 − c₀)q̄ⱼ ≤ q̄ᵢ` for both firms. -/
theorem review_exercise_25_capacity_all {c0 k1 k2 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1)
    {W : ℝ → ℝ → ℝ}
    (hW : ∀ ki kj, 0 ≤ ki → 0 ≤ kj →
      ∃ σ1 σ2, IsKSMixedEqm reStepD ki kj σ1 σ2 (W ki kj) (W kj ki)) :
    (0 ≤ k1 ∧ 0 ≤ k2 ∧ (∀ k, 0 ≤ k → W k k2 - c0 * k ≤ W k1 k2 - c0 * k1) ∧
      ∀ k, 0 ≤ k → W k k1 - c0 * k ≤ W k2 k1 - c0 * k2) ↔
      0 ≤ k1 ∧ 0 ≤ k2 ∧ k1 + k2 = 1 ∧ (1 - c0) * k2 ≤ k1 ∧ (1 - c0) * k1 ≤ k2 := by
  have hWeq : ∀ ki kj, 0 ≤ ki → 0 ≤ kj → W ki kj = reKSGross ki kj := fun ki kj hi hj => by
    obtain ⟨σ1, σ2, E⟩ := hW ki kj hi hj
    exact (review_exercise_25_payoffs hi hj E).1
  rw [← review_exercise_25_capacity hc0 hc1]
  constructor
  · rintro ⟨h1, h2, d1, d2⟩
    refine ⟨h1, h2, fun k hk => ?_, fun k hk => ?_⟩
    · have := d1 k hk
      rw [hWeq k k2 hk h2, hWeq k1 k2 h1 h2] at this
      exact this
    · have := d2 k hk
      rw [hWeq k k1 hk h1, hWeq k2 k1 h2 h1] at this
      exact this
  · rintro ⟨h1, h2, d1, d2⟩
    refine ⟨h1, h2, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hWeq k k2 hk h2, hWeq k1 k2 h1 h2]
      exact d1 k hk
    · rw [hWeq k k1 hk h1, hWeq k2 k1 h2 h1]
      exact d2 k hk

/-- The inverse demand of the step demand: `P(Q) = 1` for `Q ≤ 1`, `0` for `Q > 1`. -/
noncomputable def reStepP (Q : ℝ) : ℝ := if Q ≤ 1 then 1 else 0

/-- **Review Exercise 25, the Cournot outcome** (Tirole, p. 467). With `P(Q) = 1` for `Q ≤ 1`,
`0` above, and cost `c₀ ∈ (0, 1)`, the Cournot equilibria are exactly the pairs `q₁, q₂ ≥ 0`
with `q₁ + q₂ = 1`. -/
theorem review_exercise_25_cournot {c0 k1 k2 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) :
    IsCourEqm reStepP (fun z => c0 * z) (fun z => c0 * z) k1 k2 ↔
      0 ≤ k1 ∧ 0 ≤ k2 ∧ k1 + k2 = 1 := by
  have hP1 : ∀ Q, Q ≤ 1 → reStepP Q = 1 := fun Q h => by simp [reStepP, h]
  have hP0 : ∀ Q, 1 < Q → reStepP Q = 0 := fun Q h => by simp [reStepP, not_le.2 h]
  have br : ∀ qj, 0 ≤ qj → qj ≤ 1 → IsCourBR reStepP (fun z => c0 * z) qj (1 - qj) := by
    intro qj h0 h1
    refine ⟨by linarith, fun y hy => ?_⟩
    unfold courProfit
    rw [hP1 (1 - qj + qj) (by linarith)]
    beta_reduce
    rcases le_or_gt (y + qj) 1 with h | h
    · rw [hP1 _ h]; nlinarith
    · rw [hP0 _ h]; nlinarith
  constructor
  · rintro ⟨⟨hk1, d1⟩, ⟨hk2, d2⟩⟩
    refine ⟨hk1, hk2, ?_⟩
    rcases lt_trichotomy (k1 + k2) 1 with h | h | h
    · exfalso
      have := d1 (1 - k2) (by linarith)
      unfold courProfit at this
      rw [hP1 (1 - k2 + k2) (by linarith), hP1 _ h.le] at this
      beta_reduce at this
      nlinarith
    · exact h
    · exfalso
      rcases eq_or_lt_of_le hk1 with h0 | h0
      · have := d2 0 le_rfl
        unfold courProfit at this
        rw [hP0 (k2 + k1) (by linarith)] at this
        beta_reduce at this
        nlinarith
      · have := d1 0 le_rfl
        unfold courProfit at this
        rw [hP0 (k1 + k2) h] at this
        beta_reduce at this
        nlinarith
  · rintro ⟨hk1, hk2, hsum⟩
    have e1 : k1 = 1 - k2 := by linarith
    have e2 : k2 = 1 - k1 := by linarith
    refine ⟨?_, ?_⟩
    · rw [e1]; exact br k2 hk2 (by linarith)
    · rw [e2]; exact br k1 hk1 (by linarith)

/-- **Review Exercise 25** (Tirole, p. 467), the Kreps–Scheinkman conclusion for this demand.
For `c₀ ∈ (0, 1)`: every equilibrium of the reduced-form capacity game is a Cournot equilibrium
(total capacity `1`, price `1`); the symmetric Cournot pair `(1/2, 1/2)` is one; but not every
Cournot equilibrium is: with `c₀ = 1/2`, `(1/10, 9/10)` is a Cournot equilibrium and not an
equilibrium of the capacity game (firm 1 gains by expanding into the mixed-strategy region). -/
theorem review_exercise_25 {c0 : ℝ} (hc0 : 0 < c0) (hc1 : c0 < 1) :
    (∀ k1 k2, IsReCapEqm c0 k1 k2 →
      IsCourEqm reStepP (fun z => c0 * z) (fun z => c0 * z) k1 k2 ∧ reStepP (k1 + k2) = 1) ∧
      IsReCapEqm c0 (1 / 2) (1 / 2) ∧
      IsCourEqm reStepP (fun z => (1 / 2 : ℝ) * z) (fun z => (1 / 2 : ℝ) * z) (1 / 10) (9 / 10) ∧
      ¬ IsReCapEqm (1 / 2) (1 / 10) (9 / 10) := by
  refine ⟨fun k1 k2 h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hk1, hk2, hs, -, -⟩ := (review_exercise_25_capacity hc0 hc1).1 h
    refine ⟨(review_exercise_25_cournot hc0 hc1).2 ⟨hk1, hk2, hs⟩, ?_⟩
    simp [reStepP, hs]
  · refine (review_exercise_25_capacity hc0 hc1).2 ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    all_goals nlinarith
  · exact (review_exercise_25_cournot (by norm_num) (by norm_num)).2
      ⟨by norm_num, by norm_num, by norm_num⟩
  · rw [review_exercise_25_capacity (by norm_num) (by norm_num)]
    norm_num

/-- **Review Exercise 25, hypothesis bundle instance**: `ReMixPar` holds, e.g., at
`q̄₁ = q̄₂ = 3/4` (and at the asymmetric `q̄₁ = 2`, `q̄₂ = 1/2`). -/
theorem reMixPar_instance : ReMixPar (3 / 4) (3 / 4) ∧ ReMixPar 2 (1 / 2) :=
  ⟨⟨by norm_num, le_rfl, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num,
    by norm_num⟩⟩

end TIO.ShortRunPriceCompetition

set_option linter.style.longLine false
#print axioms TIO.ShortRunPriceCompetition.IsNashPair
#print axioms TIO.ShortRunPriceCompetition.IsBestResp
#print axioms TIO.ShortRunPriceCompetition.IsEpsNashPair
#print axioms TIO.ShortRunPriceCompetition.isNashPair_iff_bestResp
#print axioms TIO.ShortRunPriceCompetition.isEpsNashPair_zero
#print axioms TIO.ShortRunPriceCompetition.IsNashPair.isEpsNashPair
#print axioms TIO.ShortRunPriceCompetition.introII_eq_1
#print axioms TIO.ShortRunPriceCompetition.claim_introII_a
#print axioms TIO.ShortRunPriceCompetition.claim_introII_a_finite
#print axioms TIO.ShortRunPriceCompetition.IsTwoStageSPE
#print axioms TIO.ShortRunPriceCompetition.claim_introII_b
#print axioms TIO.ShortRunPriceCompetition.introII_eq_2
#print axioms TIO.ShortRunPriceCompetition.si_second_order
#print axioms TIO.ShortRunPriceCompetition.introII_eq_3
#print axioms TIO.ShortRunPriceCompetition.si_foc_sufficient
#print axioms TIO.ShortRunPriceCompetition.si_crit_unique
#print axioms TIO.ShortRunPriceCompetition.claim_introII_c
#print axioms TIO.ShortRunPriceCompetition.introII_eq_4
#print axioms TIO.ShortRunPriceCompetition.footnote_introII_2
#print axioms TIO.ShortRunPriceCompetition.claim_introII_d
#print axioms TIO.ShortRunPriceCompetition.introII_eq_5
#print axioms TIO.ShortRunPriceCompetition.claim_introII_e
#print axioms TIO.ShortRunPriceCompetition.StrategicComplements
#print axioms TIO.ShortRunPriceCompetition.StrategicSubstitutes
#print axioms TIO.ShortRunPriceCompetition.footnote_introII_4
#print axioms TIO.ShortRunPriceCompetition.siQuad
#print axioms TIO.ShortRunPriceCompetition.siQuadD
#print axioms TIO.ShortRunPriceCompetition.si_quad_hyps
#print axioms TIO.ShortRunPriceCompetition.si_quad_slope
#print axioms TIO.ShortRunPriceCompetition.IsTiroleDemand
#print axioms TIO.ShortRunPriceCompetition.IsTiroleDemand.mk
#print axioms TIO.ShortRunPriceCompetition.IsTiroleDemand.cont
#print axioms TIO.ShortRunPriceCompetition.IsTiroleDemand.nonneg
#print axioms TIO.ShortRunPriceCompetition.IsTiroleDemand.anti
#print axioms TIO.ShortRunPriceCompetition.isTiroleDemand_of_mwg
#print axioms TIO.ShortRunPriceCompetition.isTiroleDemand_bcLinDemand
#print axioms TIO.ShortRunPriceCompetition.tieDemand
#print axioms TIO.ShortRunPriceCompetition.tieDemand_nonneg
#print axioms TIO.ShortRunPriceCompetition.eq_5_1
#print axioms TIO.ShortRunPriceCompetition.IsBertrandEqm
#print axioms TIO.ShortRunPriceCompetition.isBertrandEqm_iff_mwg
#print axioms TIO.ShortRunPriceCompetition.bp_eqm_nonneg
#print axioms TIO.ShortRunPriceCompetition.claim_5_1_a
#print axioms TIO.ShortRunPriceCompetition.claim_5_1_b
#print axioms TIO.ShortRunPriceCompetition.bp_positive_near
#print axioms TIO.ShortRunPriceCompetition.bp_deviation
#print axioms TIO.ShortRunPriceCompetition.bp_lt_not_eqm
#print axioms TIO.ShortRunPriceCompetition.bp_low_ge_cost
#print axioms TIO.ShortRunPriceCompetition.claim_5_1_c
#print axioms TIO.ShortRunPriceCompetition.bertrand_paradox
#print axioms TIO.ShortRunPriceCompetition.claim_5_1_c_needs_demand
#print axioms TIO.ShortRunPriceCompetition.entryPayoff
#print axioms TIO.ShortRunPriceCompetition.footnote_5_1
#print axioms TIO.ShortRunPriceCompetition.bp_weak_of_strict
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_answer_a
#print axioms TIO.ShortRunPriceCompetition.footnote_5_37
#print axioms TIO.ShortRunPriceCompetition.footnote_5_37_c2
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_answer_b
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_answer_c
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_iii_no_eqm
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_iii_tie
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_iii_eps
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_answer_d
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_iv_drastic
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_answer_e
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1_iii_instance
#print axioms TIO.ShortRunPriceCompetition.exercise_5_1
#print axioms TIO.ShortRunPriceCompetition.freeProfit
#print axioms TIO.ShortRunPriceCompetition.freeProfit_isGreatest
#print axioms TIO.ShortRunPriceCompetition.freeProfit_of_le
#print axioms TIO.ShortRunPriceCompetition.freeProfit_of_ge
#print axioms TIO.ShortRunPriceCompetition.freeProfit_nonneg
#print axioms TIO.ShortRunPriceCompetition.footnote_5_38
#print axioms TIO.ShortRunPriceCompetition.claim_5_2_a
#print axioms TIO.ShortRunPriceCompetition.IsCompSupply
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_a
#print axioms TIO.ShortRunPriceCompetition.figure_5_1
#print axioms TIO.ShortRunPriceCompetition.rrQuadCost
#print axioms TIO.ShortRunPriceCompetition.rrQuadSupply
#print axioms TIO.ShortRunPriceCompetition.rr_quad_compSupply
#print axioms TIO.ShortRunPriceCompetition.rr_quad_convex
#print axioms TIO.ShortRunPriceCompetition.effResid
#print axioms TIO.ShortRunPriceCompetition.effResid_eq_ite
#print axioms TIO.ShortRunPriceCompetition.propResid
#print axioms TIO.ShortRunPriceCompetition.unitDemand
#print axioms TIO.ShortRunPriceCompetition.consSurplus
#print axioms TIO.ShortRunPriceCompetition.IsEffAlloc
#print axioms TIO.ShortRunPriceCompetition.rr_sum_le_of_top
#print axioms TIO.ShortRunPriceCompetition.consSurplus_eq
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_b
#print axioms TIO.ShortRunPriceCompetition.rr_natCast_sub
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_b_resid
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_c
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_d
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_e
#print axioms TIO.ShortRunPriceCompetition.footnote_5_4
#print axioms TIO.ShortRunPriceCompetition.drSales
#print axioms TIO.ShortRunPriceCompetition.drProfit
#print axioms TIO.ShortRunPriceCompetition.IsCompPrice
#print axioms TIO.ShortRunPriceCompetition.drSales_lt
#print axioms TIO.ShortRunPriceCompetition.drSales_gt
#print axioms TIO.ShortRunPriceCompetition.drSales_eq
#print axioms TIO.ShortRunPriceCompetition.footnote_5_5
#print axioms TIO.ShortRunPriceCompetition.rr_eventually_gt
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_f
#print axioms TIO.ShortRunPriceCompetition.footnote_5_5_b
#print axioms TIO.ShortRunPriceCompetition.rr_supply_gain
#print axioms TIO.ShortRunPriceCompetition.footnote_5_7
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_g
#print axioms TIO.ShortRunPriceCompetition.rr_sales_below
#print axioms TIO.ShortRunPriceCompetition.rr_below_dominated
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_g_mixed
#print axioms TIO.ShortRunPriceCompetition.rr_quad_instance
#print axioms TIO.ShortRunPriceCompetition.footnote_5_5_b_instance
#print axioms TIO.ShortRunPriceCompetition.ce_D_of_le
#print axioms TIO.ShortRunPriceCompetition.ce_D_of_ge
#print axioms TIO.ShortRunPriceCompetition.ce_capSales_gt_eff
#print axioms TIO.ShortRunPriceCompetition.ce_sales_le
#print axioms TIO.ShortRunPriceCompetition.ce_sales_zero
#print axioms TIO.ShortRunPriceCompetition.ce_profit_le
#print axioms TIO.ShortRunPriceCompetition.ce_profit_le_quarter
#print axioms TIO.ShortRunPriceCompetition.ce_profit_le_cournot
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_h
#print axioms TIO.ShortRunPriceCompetition.ce_guarantee
#print axioms TIO.ShortRunPriceCompetition.eq_5_2
#print axioms TIO.ShortRunPriceCompetition.eq_5_3
#print axioms TIO.ShortRunPriceCompetition.ce_side
#print axioms TIO.ShortRunPriceCompetition.ce_eqm
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_i
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_i_unique
#print axioms TIO.ShortRunPriceCompetition.ce_payoff_alone
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_i_zero_capacity
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_i_cournot
#print axioms TIO.ShortRunPriceCompetition.propCapSales
#print axioms TIO.ShortRunPriceCompetition.propCapProfit
#print axioms TIO.ShortRunPriceCompetition.propCapSales_lt
#print axioms TIO.ShortRunPriceCompetition.propCapSales_gt
#print axioms TIO.ShortRunPriceCompetition.propCapSales_eq
#print axioms TIO.ShortRunPriceCompetition.exercise_5_2_ii
#print axioms TIO.ShortRunPriceCompetition.exercise_5_2_side
#print axioms TIO.ShortRunPriceCompetition.exercise_5_2_i
#print axioms TIO.ShortRunPriceCompetition.exercise_5_2_needs_small
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_j
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_m
#print axioms TIO.ShortRunPriceCompetition.CapSet
#print axioms TIO.ShortRunPriceCompetition.ceU₁
#print axioms TIO.ShortRunPriceCompetition.ceU₂
#print axioms TIO.ShortRunPriceCompetition.ceK
#print axioms TIO.ShortRunPriceCompetition.cePolicy
#print axioms TIO.ShortRunPriceCompetition.ce_eqm_payoff
#print axioms TIO.ShortRunPriceCompetition.ce_br
#print axioms TIO.ShortRunPriceCompetition.ce_cournot_nash
#print axioms TIO.ShortRunPriceCompetition.ce_hred
#print axioms TIO.ShortRunPriceCompetition.ce_policy_nash
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_k
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_n
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_n_instance
#print axioms TIO.ShortRunPriceCompetition.hotReduced
#print axioms TIO.ShortRunPriceCompetition.ce_hotelling_ordered
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_o
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_p
#print axioms TIO.ShortRunPriceCompetition.claim_5_3_p_invest
#print axioms TIO.ShortRunPriceCompetition.courProfit
#print axioms TIO.ShortRunPriceCompetition.IsCourBR
#print axioms TIO.ShortRunPriceCompetition.IsCourEqm
#print axioms TIO.ShortRunPriceCompetition.courMarg
#print axioms TIO.ShortRunPriceCompetition.courIndustry
#print axioms TIO.ShortRunPriceCompetition.courWelfare
#print axioms TIO.ShortRunPriceCompetition.courBR_iff_residualMonopoly
#print axioms TIO.ShortRunPriceCompetition.courEqm_iff_genNE
#print axioms TIO.ShortRunPriceCompetition.courEqm_iff_NE
#print axioms TIO.ShortRunPriceCompetition.cour_hasDerivAt_profit
#print axioms TIO.ShortRunPriceCompetition.eq_5_7
#print axioms TIO.ShortRunPriceCompetition.eq_5_8
#print axioms TIO.ShortRunPriceCompetition.cour_hasFDerivAt_marg
#print axioms TIO.ShortRunPriceCompetition.eq_5_5
#print axioms TIO.ShortRunPriceCompetition.eq_5_4
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_a
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_a_instance
#print axioms TIO.ShortRunPriceCompetition.cour_exists_left
#print axioms TIO.ShortRunPriceCompetition.cour_exists_right
#print axioms TIO.ShortRunPriceCompetition.cour_hasDerivAt_industry
#print axioms TIO.ShortRunPriceCompetition.footnote_5_14
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_b
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_d
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_d_symmetric
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_c
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_e
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_f
#print axioms TIO.ShortRunPriceCompetition.eq_5_6
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_g
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_h
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_i
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_j
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_k
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_c_linear
#print axioms TIO.ShortRunPriceCompetition.eq_5_6_printed_false
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_l
#print axioms TIO.ShortRunPriceCompetition.footnote_5_15
#print axioms TIO.ShortRunPriceCompetition.footnote_5_15_aggregate
#print axioms TIO.ShortRunPriceCompetition.footnote_5_15_linear
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_m
#print axioms TIO.ShortRunPriceCompetition.figure_5_6
#print axioms TIO.ShortRunPriceCompetition.figure_5_6_instance
#print axioms TIO.ShortRunPriceCompetition.eq_5_9
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_n
#print axioms TIO.ShortRunPriceCompetition.cour_genNE_linear_iff
#print axioms TIO.ShortRunPriceCompetition.eq_5_11
#print axioms TIO.ShortRunPriceCompetition.eq_5_10
#print axioms TIO.ShortRunPriceCompetition.eq_5_12
#print axioms TIO.ShortRunPriceCompetition.eq_5_13
#print axioms TIO.ShortRunPriceCompetition.claim_5_4_o
#print axioms TIO.ShortRunPriceCompetition.cx_kkt
#print axioms TIO.ShortRunPriceCompetition.exercise_5_3_i
#print axioms TIO.ShortRunPriceCompetition.exercise_5_3_ii
#print axioms TIO.ShortRunPriceCompetition.exercise_5_3_iii
#print axioms TIO.ShortRunPriceCompetition.cxDemand
#print axioms TIO.ShortRunPriceCompetition.IsCx3Eqm
#print axioms TIO.ShortRunPriceCompetition.cxMerged
#print axioms TIO.ShortRunPriceCompetition.cxOutsider
#print axioms TIO.ShortRunPriceCompetition.cx_vertex
#print axioms TIO.ShortRunPriceCompetition.exercise_5_3_iv
#print axioms TIO.ShortRunPriceCompetition.exercise_5_4_i
#print axioms TIO.ShortRunPriceCompetition.exercise_5_4_ii
#print axioms TIO.ShortRunPriceCompetition.exercise_5_5_i
#print axioms TIO.ShortRunPriceCompetition.cxMM1
#print axioms TIO.ShortRunPriceCompetition.cxMM2
#print axioms TIO.ShortRunPriceCompetition.IsCxMMEqm
#print axioms TIO.ShortRunPriceCompetition.cxMM2_eq
#print axioms TIO.ShortRunPriceCompetition.cx_mm_kkt
#print axioms TIO.ShortRunPriceCompetition.exercise_5_5_ii
#print axioms TIO.ShortRunPriceCompetition.exercise_5_5_ii_corner
#print axioms TIO.ShortRunPriceCompetition.cxValue
#print axioms TIO.ShortRunPriceCompetition.cxValue_of_ge
#print axioms TIO.ShortRunPriceCompetition.cxValue_of_le
#print axioms TIO.ShortRunPriceCompetition.exercise_5_5_iii
#print axioms TIO.ShortRunPriceCompetition.marketShare
#print axioms TIO.ShortRunPriceCompetition.IsShares
#print axioms TIO.ShortRunPriceCompetition.marketShare_isShares
#print axioms TIO.ShortRunPriceCompetition.concRatio
#print axioms TIO.ShortRunPriceCompetition.herfindahl
#print axioms TIO.ShortRunPriceCompetition.entropyIndex
#print axioms TIO.ShortRunPriceCompetition.ejIndex
#print axioms TIO.ShortRunPriceCompetition.ci_sum_le_concRatio
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_le
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_nonneg
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_le_one
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_comp
#print axioms TIO.ShortRunPriceCompetition.concRatio_antitone
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_const
#print axioms TIO.ShortRunPriceCompetition.ci_isShares_equal
#print axioms TIO.ShortRunPriceCompetition.monoShares
#print axioms TIO.ShortRunPriceCompetition.ci_isShares_mono
#print axioms TIO.ShortRunPriceCompetition.EJSymmetric
#print axioms TIO.ShortRunPriceCompetition.Majorizes
#print axioms TIO.ShortRunPriceCompetition.EJLorenz
#print axioms TIO.ShortRunPriceCompetition.transferShare
#print axioms TIO.ShortRunPriceCompetition.EJTransfer
#print axioms TIO.ShortRunPriceCompetition.EJEntry
#print axioms TIO.ShortRunPriceCompetition.IsEJFamily
#print axioms TIO.ShortRunPriceCompetition.IsEJFamily.mk
#print axioms TIO.ShortRunPriceCompetition.IsEJFamily.mono
#print axioms TIO.ShortRunPriceCompetition.IsEJFamily.convex
#print axioms TIO.ShortRunPriceCompetition.ci_sum_transferShare
#print axioms TIO.ShortRunPriceCompetition.ci_transferShare_isShares
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_transfer
#print axioms TIO.ShortRunPriceCompetition.ci_convex_spread
#print axioms TIO.ShortRunPriceCompetition.ci_sum_transfer_diff
#print axioms TIO.ShortRunPriceCompetition.ciPartial
#print axioms TIO.ShortRunPriceCompetition.ci_partial_succ
#print axioms TIO.ShortRunPriceCompetition.ci_sort_antitone
#print axioms TIO.ShortRunPriceCompetition.ci_muirhead_sorted
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_sorted
#print axioms TIO.ShortRunPriceCompetition.ci_isShares_comp
#print axioms TIO.ShortRunPriceCompetition.footnote_5_17_c
#print axioms TIO.ShortRunPriceCompetition.ciAsymIndex
#print axioms TIO.ShortRunPriceCompetition.footnote_5_17_c_needs_symmetry
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_a
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_a_extremes
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_b
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_c
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_d
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_equal_le
#print axioms TIO.ShortRunPriceCompetition.ci_concRatio_le_mono
#print axioms TIO.ShortRunPriceCompetition.footnote_5_17_a
#print axioms TIO.ShortRunPriceCompetition.footnote_5_17_b
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_e
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_f
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_g
#print axioms TIO.ShortRunPriceCompetition.ci_foc
#print axioms TIO.ShortRunPriceCompetition.ci_lerner
#print axioms TIO.ShortRunPriceCompetition.eq_5_14
#print axioms TIO.ShortRunPriceCompetition.eq_5_14_printed_false
#print axioms TIO.ShortRunPriceCompetition.eq_5_15
#print axioms TIO.ShortRunPriceCompetition.eq_5_15_instance
#print axioms TIO.ShortRunPriceCompetition.exercise_5_6_i
#print axioms TIO.ShortRunPriceCompetition.exercise_5_6_ii
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_h
#print axioms TIO.ShortRunPriceCompetition.ci_two_majorizes
#print axioms TIO.ShortRunPriceCompetition.ci_marketShare_two
#print axioms TIO.ShortRunPriceCompetition.exercise_5_7
#print axioms TIO.ShortRunPriceCompetition.exercise_5_7_spread
#print axioms TIO.ShortRunPriceCompetition.exercise_5_7_lorenz
#print axioms TIO.ShortRunPriceCompetition.ci_grossUtility_linear
#print axioms TIO.ShortRunPriceCompetition.claim_5_5_i
#print axioms TIO.ShortRunPriceCompetition.ciWelfare
#print axioms TIO.ShortRunPriceCompetition.exercise_5_8_i
#print axioms TIO.ShortRunPriceCompetition.exercise_5_8_ii
#print axioms TIO.ShortRunPriceCompetition.ce_max_unique
#print axioms TIO.ShortRunPriceCompetition.footnote_5_20
#print axioms TIO.ShortRunPriceCompetition.ce_argmax_continuousOn
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_a
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_b
#print axioms TIO.ShortRunPriceCompetition.figure_5_7
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_c
#print axioms TIO.ShortRunPriceCompetition.ce_strictConcave_linear
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_d
#print axioms TIO.ShortRunPriceCompetition.ceAggFOC
#print axioms TIO.ShortRunPriceCompetition.IsAggResponse
#print axioms TIO.ShortRunPriceCompetition.IsAggResponse.nonneg
#print axioms TIO.ShortRunPriceCompetition.footnote_5_21_mono
#print axioms TIO.ShortRunPriceCompetition.footnote_5_21_response_unique
#print axioms TIO.ShortRunPriceCompetition.footnote_5_21_eqm
#print axioms TIO.ShortRunPriceCompetition.footnote_5_21
#print axioms TIO.ShortRunPriceCompetition.footnote_5_21_instance
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_e
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_e_instance
#print axioms TIO.ShortRunPriceCompetition.ce_courBR_iff_isBROn
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_f
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_f_instance
#print axioms TIO.ShortRunPriceCompetition.ceJumpDown
#print axioms TIO.ShortRunPriceCompetition.figure_5_8
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_g
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_g_instance
#print axioms TIO.ShortRunPriceCompetition.ce_symm_quot
#print axioms TIO.ShortRunPriceCompetition.footnote_5_23
#print axioms TIO.ShortRunPriceCompetition.footnote_5_23_gap
#print axioms TIO.ShortRunPriceCompetition.footnote_5_23_instance
#print axioms TIO.ShortRunPriceCompetition.figure_5_9
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_h
#print axioms TIO.ShortRunPriceCompetition.ce_two_zeros_false
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_i
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_j
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_k
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_l
#print axioms TIO.ShortRunPriceCompetition.footnote_5_24
#print axioms TIO.ShortRunPriceCompetition.footnote_5_24_cournot
#print axioms TIO.ShortRunPriceCompetition.ceG3
#print axioms TIO.ShortRunPriceCompetition.ceF3
#print axioms TIO.ShortRunPriceCompetition.ceProf3
#print axioms TIO.ShortRunPriceCompetition.IsCeNE3
#print axioms TIO.ShortRunPriceCompetition.footnote_5_24_printed_false
#print axioms TIO.ShortRunPriceCompetition.ceG2
#print axioms TIO.ShortRunPriceCompetition.ceF2
#print axioms TIO.ShortRunPriceCompetition.footnote_5_24_instance
#print axioms TIO.ShortRunPriceCompetition.footnote_5_20_instance
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_b_instance
#print axioms TIO.ShortRunPriceCompetition.clScaledCost
#print axioms TIO.ShortRunPriceCompetition.cl_avg
#print axioms TIO.ShortRunPriceCompetition.footnote_5_27
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_m
#print axioms TIO.ShortRunPriceCompetition.IsFreeEntryCournot
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_n
#print axioms TIO.ShortRunPriceCompetition.clCostU
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_n_instance
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_o
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_o_instance
#print axioms TIO.ShortRunPriceCompetition.hartDemand
#print axioms TIO.ShortRunPriceCompetition.hartSales
#print axioms TIO.ShortRunPriceCompetition.hartRevenue
#print axioms TIO.ShortRunPriceCompetition.hart_sales_of
#print axioms TIO.ShortRunPriceCompetition.hart_sales_gt
#print axioms TIO.ShortRunPriceCompetition.hart_ceil
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_p
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_p_printed
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_q
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_r
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_r_instance
#print axioms TIO.ShortRunPriceCompetition.KSDemand
#print axioms TIO.ShortRunPriceCompetition.KSDemand.mk
#print axioms TIO.ShortRunPriceCompetition.KSDemand.cont
#print axioms TIO.ShortRunPriceCompetition.KSDemand.nonneg
#print axioms TIO.ShortRunPriceCompetition.KSDemand.anti
#print axioms TIO.ShortRunPriceCompetition.KSDemand.inv
#print axioms TIO.ShortRunPriceCompetition.KSDemand.choke
#print axioms TIO.ShortRunPriceCompetition.KSDemand.concP
#print axioms TIO.ShortRunPriceCompetition.ks_linear
#print axioms TIO.ShortRunPriceCompetition.ks_D_antitone
#print axioms TIO.ShortRunPriceCompetition.ks_P_x
#print axioms TIO.ShortRunPriceCompetition.ks_P_anti
#print axioms TIO.ShortRunPriceCompetition.ks_P_le
#print axioms TIO.ShortRunPriceCompetition.ks_demand_concave
#print axioms TIO.ShortRunPriceCompetition.ks_P_incr
#print axioms TIO.ShortRunPriceCompetition.ks_br
#print axioms TIO.ShortRunPriceCompetition.ks_br_nonneg
#print axioms TIO.ShortRunPriceCompetition.ks_br_pos_price
#print axioms TIO.ShortRunPriceCompetition.ks_below_peak
#print axioms TIO.ShortRunPriceCompetition.ks_res_le
#print axioms TIO.ShortRunPriceCompetition.ks_res_le_br
#print axioms TIO.ShortRunPriceCompetition.ks_br_not_lt
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_t
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_t_anti
#print axioms TIO.ShortRunPriceCompetition.ks_guarantee
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_s
#print axioms TIO.ShortRunPriceCompetition.ks_big_capacity_eqm
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_s_needs_positive_price
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_u
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_v
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_v_printed_false
#print axioms TIO.ShortRunPriceCompetition.ks_eqm_side
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_w
#print axioms TIO.ShortRunPriceCompetition.figure_5_12
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_x_general
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_x
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_y
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_y_not_eqm
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_y_instance
#print axioms TIO.ShortRunPriceCompetition.footnote_5_30
#print axioms TIO.ShortRunPriceCompetition.ksExpSales
#print axioms TIO.ShortRunPriceCompetition.ksPay
#print axioms TIO.ShortRunPriceCompetition.IsKSMixedEqm
#print axioms TIO.ShortRunPriceCompetition.IsKSMixedEqm.symm
#print axioms TIO.ShortRunPriceCompetition.ksExpSales_eq_integral
#print axioms TIO.ShortRunPriceCompetition.ksExpSales_dirac
#print axioms TIO.ShortRunPriceCompetition.ks_mixed_of_pure
#print axioms TIO.ShortRunPriceCompetition.ks_real_sum
#print axioms TIO.ShortRunPriceCompetition.ks_real_Ici
#print axioms TIO.ShortRunPriceCompetition.ks_sales_order
#print axioms TIO.ShortRunPriceCompetition.ks_es_le_res
#print axioms TIO.ShortRunPriceCompetition.ks_es_le_cap
#print axioms TIO.ShortRunPriceCompetition.ks_es_ge
#print axioms TIO.ShortRunPriceCompetition.ks_es_ge_res
#print axioms TIO.ShortRunPriceCompetition.ks_es_nonneg
#print axioms TIO.ShortRunPriceCompetition.ks_es_of_null
#print axioms TIO.ShortRunPriceCompetition.ks_pay_zero
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_z_step3
#print axioms TIO.ShortRunPriceCompetition.ks_not_both_null
#print axioms TIO.ShortRunPriceCompetition.ks_Ioi_iUnion
#print axioms TIO.ShortRunPriceCompetition.ks_Iio_iUnion
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_z_step1
#print axioms TIO.ShortRunPriceCompetition.eq_5_16
#print axioms TIO.ShortRunPriceCompetition.eq_5_17
#print axioms TIO.ShortRunPriceCompetition.footnote_5_32
#print axioms TIO.ShortRunPriceCompetition.footnote_5_33
#print axioms TIO.ShortRunPriceCompetition.ks_foc
#print axioms TIO.ShortRunPriceCompetition.footnote_5_33_strict
#print axioms TIO.ShortRunPriceCompetition.footnote_5_34
#print axioms TIO.ShortRunPriceCompetition.footnote_5_34_strict
#print axioms TIO.ShortRunPriceCompetition.ks_link
#print axioms TIO.ShortRunPriceCompetition.ks_lemma3_le
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_z
#print axioms TIO.ShortRunPriceCompetition.ks_pure_region_le
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_x_mixed
#print axioms TIO.ShortRunPriceCompetition.figure_5_13
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_aa
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ab
#print axioms TIO.ShortRunPriceCompetition.kreps_scheinkman
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ab_printed
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ac
#print axioms TIO.ShortRunPriceCompetition.ksMixCdf
#print axioms TIO.ShortRunPriceCompetition.ksMixCdf_clamp
#print axioms TIO.ShortRunPriceCompetition.ksMixCdf_cont
#print axioms TIO.ShortRunPriceCompetition.ksMixCdf_mono
#print axioms TIO.ShortRunPriceCompetition.ksMixCdf_of_le
#print axioms TIO.ShortRunPriceCompetition.ksMixCdf_of_ge
#print axioms TIO.ShortRunPriceCompetition.ksMixCdf_mid
#print axioms TIO.ShortRunPriceCompetition.ksMixF
#print axioms TIO.ShortRunPriceCompetition.ksMixF_bot
#print axioms TIO.ShortRunPriceCompetition.ksMixF_top
#print axioms TIO.ShortRunPriceCompetition.ksMixMeasure
#print axioms TIO.ShortRunPriceCompetition.ksMix_prob
#print axioms TIO.ShortRunPriceCompetition.ksMix_Ioi
#print axioms TIO.ShortRunPriceCompetition.ksMix_single_null
#print axioms TIO.ShortRunPriceCompetition.ksMix_Iio
#print axioms TIO.ShortRunPriceCompetition.ksMix_pay
#print axioms TIO.ShortRunPriceCompetition.ksMix_pay_mid
#print axioms TIO.ShortRunPriceCompetition.ksMix_pay_le
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_z_instance
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ad
#print axioms TIO.ShortRunPriceCompetition.ddA
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ae
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_af
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ag
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ah
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ai
#print axioms TIO.ShortRunPriceCompetition.dd_deviation
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_aj
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_ak
#print axioms TIO.ShortRunPriceCompetition.dd_instance
#print axioms TIO.ShortRunPriceCompetition.GertnerRule
#print axioms TIO.ShortRunPriceCompetition.GertnerRule.mk
#print axioms TIO.ShortRunPriceCompetition.GertnerRule.resid_ge
#print axioms TIO.ShortRunPriceCompetition.GertnerRule.resid_le
#print axioms TIO.ShortRunPriceCompetition.GertnerRule.tie_nonneg
#print axioms TIO.ShortRunPriceCompetition.GertnerRule.tie_le
#print axioms TIO.ShortRunPriceCompetition.GertnerRule.tie_sum
#print axioms TIO.ShortRunPriceCompetition.gSales
#print axioms TIO.ShortRunPriceCompetition.gProfit
#print axioms TIO.ShortRunPriceCompetition.IsGertnerNE
#print axioms TIO.ShortRunPriceCompetition.gSales_lt
#print axioms TIO.ShortRunPriceCompetition.gSales_gt
#print axioms TIO.ShortRunPriceCompetition.gSales_eq
#print axioms TIO.ShortRunPriceCompetition.gSales_bounds
#print axioms TIO.ShortRunPriceCompetition.gProfit_zero
#print axioms TIO.ShortRunPriceCompetition.gProfit_le
#print axioms TIO.ShortRunPriceCompetition.gProfit_undercut
#print axioms TIO.ShortRunPriceCompetition.gProfit_vs_zero
#print axioms TIO.ShortRunPriceCompetition.g_zero_q
#print axioms TIO.ShortRunPriceCompetition.g_exists_near
#print axioms TIO.ShortRunPriceCompetition.g_no_ne_lt
#print axioms TIO.ShortRunPriceCompetition.g_tie_dev
#print axioms TIO.ShortRunPriceCompetition.g_no_ne_eq
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_al
#print axioms TIO.ShortRunPriceCompetition.gEffRes
#print axioms TIO.ShortRunPriceCompetition.gHalfTie
#print axioms TIO.ShortRunPriceCompetition.gertnerRule_eff
#print axioms TIO.ShortRunPriceCompetition.gertnerRule_prop
#print axioms TIO.ShortRunPriceCompetition.gLinD
#print axioms TIO.ShortRunPriceCompetition.gLinD_anti
#print axioms TIO.ShortRunPriceCompetition.gLinD_nonneg
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_al_c_zero
#print axioms TIO.ShortRunPriceCompetition.gExpProfit
#print axioms TIO.ShortRunPriceCompetition.gPay
#print axioms TIO.ShortRunPriceCompetition.gExpProfit_eq
#print axioms TIO.ShortRunPriceCompetition.IsGertnerMixedEqm
#print axioms TIO.ShortRunPriceCompetition.gPay_zero
#print axioms TIO.ShortRunPriceCompetition.gPay_le_H
#print axioms TIO.ShortRunPriceCompetition.gPay_pos
#print axioms TIO.ShortRunPriceCompetition.gPay_undercut
#print axioms TIO.ShortRunPriceCompetition.g9_exists_of_ae
#print axioms TIO.ShortRunPriceCompetition.g9_bottom
#print axioms TIO.ShortRunPriceCompetition.g9_top_facts
#print axioms TIO.ShortRunPriceCompetition.g9_Ici_iInter
#print axioms TIO.ShortRunPriceCompetition.g9_top
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_ii
#print axioms TIO.ShortRunPriceCompetition.gtCdf
#print axioms TIO.ShortRunPriceCompetition.gtCdf_of_lt
#print axioms TIO.ShortRunPriceCompetition.gtCdf_of_ge
#print axioms TIO.ShortRunPriceCompetition.gtCdf_formula
#print axioms TIO.ShortRunPriceCompetition.gt_cont_below
#print axioms TIO.ShortRunPriceCompetition.gtCdf_le_one
#print axioms TIO.ShortRunPriceCompetition.gtCdf_mono
#print axioms TIO.ShortRunPriceCompetition.gtCdf_contAt
#print axioms TIO.ShortRunPriceCompetition.gtCdf_rc
#print axioms TIO.ShortRunPriceCompetition.gtF
#print axioms TIO.ShortRunPriceCompetition.gtF_bot
#print axioms TIO.ShortRunPriceCompetition.gtF_top
#print axioms TIO.ShortRunPriceCompetition.gtMeasure
#print axioms TIO.ShortRunPriceCompetition.gt_prob
#print axioms TIO.ShortRunPriceCompetition.gt_Ioi
#print axioms TIO.ShortRunPriceCompetition.gt_single_ne
#print axioms TIO.ShortRunPriceCompetition.gt_single_pb
#print axioms TIO.ShortRunPriceCompetition.gt_pay
#print axioms TIO.ShortRunPriceCompetition.gt_pay_le
#print axioms TIO.ShortRunPriceCompetition.gt_pay_supp
#print axioms TIO.ShortRunPriceCompetition.gt_ae_supp
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_iii
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_iii_rationing
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_am
#print axioms TIO.ShortRunPriceCompetition.claim_5_7_an
#print axioms TIO.ShortRunPriceCompetition.gjSales
#print axioms TIO.ShortRunPriceCompetition.gjProfit
#print axioms TIO.ShortRunPriceCompetition.IsGertnerBR
#print axioms TIO.ShortRunPriceCompetition.IsGertnerBR.mk
#print axioms TIO.ShortRunPriceCompetition.IsGertnerBR.prob
#print axioms TIO.ShortRunPriceCompetition.IsGertnerBR.nonneg
#print axioms TIO.ShortRunPriceCompetition.IsGertnerBR.integrable
#print axioms TIO.ShortRunPriceCompetition.IsGertnerBR.le
#print axioms TIO.ShortRunPriceCompetition.IsGertnerBR.ae_eq
#print axioms TIO.ShortRunPriceCompetition.IsGertnerJointEqm
#print axioms TIO.ShortRunPriceCompetition.gj_sales_full
#print axioms TIO.ShortRunPriceCompetition.gj_sales_resD
#print axioms TIO.ShortRunPriceCompetition.gEffRes_le_D
#print axioms TIO.ShortRunPriceCompetition.propResid_le_D
#print axioms TIO.ShortRunPriceCompetition.gj_sales_full_ind
#print axioms TIO.ShortRunPriceCompetition.gj_sales_undercut
#print axioms TIO.ShortRunPriceCompetition.gj_marg_real
#print axioms TIO.ShortRunPriceCompetition.gjSales_bounds
#print axioms TIO.ShortRunPriceCompetition.gjSales_le_D
#print axioms TIO.ShortRunPriceCompetition.gjSales_le_Ici
#print axioms TIO.ShortRunPriceCompetition.gjSales_ge_Ioi
#print axioms TIO.ShortRunPriceCompetition.gj_value_nonneg
#print axioms TIO.ShortRunPriceCompetition.gj_arith
#print axioms TIO.ShortRunPriceCompetition.gj_point_pos
#print axioms TIO.ShortRunPriceCompetition.gj_point_top
#print axioms TIO.ShortRunPriceCompetition.gj_undercut
#print axioms TIO.ShortRunPriceCompetition.gj_exists_of_ae
#print axioms TIO.ShortRunPriceCompetition.gj_ae_marg
#print axioms TIO.ShortRunPriceCompetition.gj_bottom
#print axioms TIO.ShortRunPriceCompetition.gj_le_of_pos
#print axioms TIO.ShortRunPriceCompetition.gertnerJoint_values_eq
#print axioms TIO.ShortRunPriceCompetition.gj_top_facts
#print axioms TIO.ShortRunPriceCompetition.gj_top_noatom
#print axioms TIO.ShortRunPriceCompetition.gj_undercut_limit
#print axioms TIO.ShortRunPriceCompetition.gj_atom_point
#print axioms TIO.ShortRunPriceCompetition.gj_top_contra
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i_joint
#print axioms TIO.ShortRunPriceCompetition.gertnerJoint_pos_needs_underproduction
#print axioms TIO.ShortRunPriceCompetition.gj_under_point
#print axioms TIO.ShortRunPriceCompetition.gj_ae_not_atom
#print axioms TIO.ShortRunPriceCompetition.gj_under_bound
#print axioms TIO.ShortRunPriceCompetition.gj_Iio_iUnion
#print axioms TIO.ShortRunPriceCompetition.gj_Iio_iInter
#print axioms TIO.ShortRunPriceCompetition.gj_no_underproduction
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i_joint_noCommonAtom
#print axioms TIO.ShortRunPriceCompetition.gj_tie_arith
#print axioms TIO.ShortRunPriceCompetition.gj_sales_tie_up
#print axioms TIO.ShortRunPriceCompetition.gj_sales_tie_low
#print axioms TIO.ShortRunPriceCompetition.gj_under_point_tie
#print axioms TIO.ShortRunPriceCompetition.gj_under_bound_tie
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i_joint_general
#print axioms TIO.ShortRunPriceCompetition.gj_tie_half_of_indep
#print axioms TIO.ShortRunPriceCompetition.gHalfTie_le_half
#print axioms TIO.ShortRunPriceCompetition.gEffRes_mono
#print axioms TIO.ShortRunPriceCompetition.propResid_mono
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i_joint_eff
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i_joint_prop
#print axioms TIO.ShortRunPriceCompetition.gjUnserved
#print axioms TIO.ShortRunPriceCompetition.gj_unserved_integrable
#print axioms TIO.ShortRunPriceCompetition.gj_undercut_limit_Ici
#print axioms TIO.ShortRunPriceCompetition.gj_sales_le_unserved
#print axioms TIO.ShortRunPriceCompetition.gj_under_point_all
#print axioms TIO.ShortRunPriceCompetition.gj_all_arith
#print axioms TIO.ShortRunPriceCompetition.gj_under_bound_all
#print axioms TIO.ShortRunPriceCompetition.gj_no_underproduction_all
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i_joint_all_rules
#print axioms TIO.ShortRunPriceCompetition.gjLift
#print axioms TIO.ShortRunPriceCompetition.gj_ae_lift
#print axioms TIO.ShortRunPriceCompetition.gj_lift_sales
#print axioms TIO.ShortRunPriceCompetition.gj_lift_profit
#print axioms TIO.ShortRunPriceCompetition.gj_lift_full
#print axioms TIO.ShortRunPriceCompetition.isGertnerJointEqm_lift_iff
#print axioms TIO.ShortRunPriceCompetition.exercise_5_9_i_mixed_of_joint
#print axioms TIO.ShortRunPriceCompetition.re_decreasing_differences
#print axioms TIO.ShortRunPriceCompetition.re_br_antitone
#print axioms TIO.ShortRunPriceCompetition.review_exercise_20
#print axioms TIO.ShortRunPriceCompetition.review_exercise_20_instance
#print axioms TIO.ShortRunPriceCompetition.reIsoP
#print axioms TIO.ShortRunPriceCompetition.reIsoPrice
#print axioms TIO.ShortRunPriceCompetition.reIsoQ
#print axioms TIO.ShortRunPriceCompetition.re22_hasDeriv
#print axioms TIO.ShortRunPriceCompetition.re22_deriv_anti
#print axioms TIO.ShortRunPriceCompetition.re22_br
#print axioms TIO.ShortRunPriceCompetition.re22_price_pos
#print axioms TIO.ShortRunPriceCompetition.re22_P_Q
#print axioms TIO.ShortRunPriceCompetition.review_exercise_22_i
#print axioms TIO.ShortRunPriceCompetition.reIsoProfit
#print axioms TIO.ShortRunPriceCompetition.review_exercise_22_ii
#print axioms TIO.ShortRunPriceCompetition.reIsoP'
#print axioms TIO.ShortRunPriceCompetition.reIsoP''
#print axioms TIO.ShortRunPriceCompetition.review_exercise_22_iii
#print axioms TIO.ShortRunPriceCompetition.review_exercise_22_iii_printed
#print axioms TIO.ShortRunPriceCompetition.review_exercise_23_i
#print axioms TIO.ShortRunPriceCompetition.review_exercise_23_ii
#print axioms TIO.ShortRunPriceCompetition.reCQ
#print axioms TIO.ShortRunPriceCompetition.reCW
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_i
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_i_entry
#print axioms TIO.ShortRunPriceCompetition.re24_welfare
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_i_optimum
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_i_excess
#print axioms TIO.ShortRunPriceCompetition.reMWProfit
#print axioms TIO.ShortRunPriceCompetition.reMWWelfare
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_ii
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_ii_instance
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_iii
#print axioms TIO.ShortRunPriceCompetition.reBq
#print axioms TIO.ShortRunPriceCompetition.re24_int
#print axioms TIO.ShortRunPriceCompetition.review_exercise_24_iii_example
#print axioms TIO.ShortRunPriceCompetition.reStepD
#print axioms TIO.ShortRunPriceCompetition.reStepD_of_le
#print axioms TIO.ShortRunPriceCompetition.reStepD_of_gt
#print axioms TIO.ShortRunPriceCompetition.reStepD_nonneg
#print axioms TIO.ShortRunPriceCompetition.reKSGross
#print axioms TIO.ShortRunPriceCompetition.re25_pay_gt
#print axioms TIO.ShortRunPriceCompetition.re25_pay_le
#print axioms TIO.ShortRunPriceCompetition.re25_pay_one
#print axioms TIO.ShortRunPriceCompetition.re25_bounds
#print axioms TIO.ShortRunPriceCompetition.re25_pure_side
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_pure
#print axioms TIO.ShortRunPriceCompetition.ReMixPar
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.mk
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.pos
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.le
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.lt_one
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sum
#print axioms TIO.ShortRunPriceCompetition.reLow
#print axioms TIO.ShortRunPriceCompetition.reClamp
#print axioms TIO.ShortRunPriceCompetition.reG
#print axioms TIO.ShortRunPriceCompetition.reF1
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.consts
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.low
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.clamp
#print axioms TIO.ShortRunPriceCompetition.reClamp_mid
#print axioms TIO.ShortRunPriceCompetition.reClamp_cont
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_cont
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_mono
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_low
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_top
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_key
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_bounds
#print axioms TIO.ShortRunPriceCompetition.reF1_of_lt
#print axioms TIO.ShortRunPriceCompetition.reF1_of_ge
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.ratio
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.F1_mono
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.F1_contAt
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.F1_rc
#print axioms TIO.ShortRunPriceCompetition.reGF
#print axioms TIO.ShortRunPriceCompetition.reF1F
#print axioms TIO.ShortRunPriceCompetition.reSigma2
#print axioms TIO.ShortRunPriceCompetition.reSigma1
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_bot
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.G_attop
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.F1_bot
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.F1_attop
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma2_prob
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma1_prob
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma2_Ioi
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma2_single
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma2_Iio
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma1_Ioi
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma1_single
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma1_atom
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma1_Iio
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.sigma1_Iio_one
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.pay1
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.pay2
#print axioms TIO.ShortRunPriceCompetition.ReMixPar.pay2_one
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_mixed
#print axioms TIO.ShortRunPriceCompetition.re25_capSales_zero
#print axioms TIO.ShortRunPriceCompetition.re25_zero_side
#print axioms TIO.ShortRunPriceCompetition.re25_exists_le
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_reduced
#print axioms TIO.ShortRunPriceCompetition.reKSNet
#print axioms TIO.ShortRunPriceCompetition.IsReCapEqm
#print axioms TIO.ShortRunPriceCompetition.re25_gross_pure
#print axioms TIO.ShortRunPriceCompetition.re25_side_ok
#print axioms TIO.ShortRunPriceCompetition.re25_side_bad
#print axioms TIO.ShortRunPriceCompetition.re25_sum_gt_bad
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_capacity
#print axioms TIO.ShortRunPriceCompetition.re25_pay_formula
#print axioms TIO.ShortRunPriceCompetition.re25_ae_top
#print axioms TIO.ShortRunPriceCompetition.re25_top_facts
#print axioms TIO.ShortRunPriceCompetition.re25_top
#print axioms TIO.ShortRunPriceCompetition.re25_bottom
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_unique
#print axioms TIO.ShortRunPriceCompetition.re25_unique_le
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_payoffs
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_capacity_all
#print axioms TIO.ShortRunPriceCompetition.reStepP
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25_cournot
#print axioms TIO.ShortRunPriceCompetition.review_exercise_25
#print axioms TIO.ShortRunPriceCompetition.reMixPar_instance
