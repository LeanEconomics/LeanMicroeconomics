/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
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
