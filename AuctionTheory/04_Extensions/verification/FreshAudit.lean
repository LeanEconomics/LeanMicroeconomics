import KrishnaRevenueEquivalence.RevenueEquivalence
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Compactness.Compact
import KrishnaPrivateValues.RevenueComparison
import KrishnaFoundations.StochasticOrderExamples
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import KrishnaPrivateValues.EntryFees
import Mathlib.MeasureTheory.Integral.Layercake
import KrishnaRevenueEquivalence.Envelope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import KrishnaPrivateValues.SecondPrice
import KrishnaPrivateValues.FirstPrice
import KrishnaFoundations.StochasticOrders
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import KrishnaFoundations.DistributionExamples
import KrishnaPrivateValues.HighestRivalValue
import Mathlib.Probability.Kernel.CondDistrib
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions with risk-averse bidders

Krishna, *Auction Theory*, §4.1 (pp. 38-39): the auction as a game between bidders who maximize the
expected utility of their profit.

* `IsUtility u`, `IsRiskAverse u`: the utility functions of the text. The book's `u` is defined on
  `[0, ∞)`, with `u(0) = 0`, `u' > 0` and `u'' < 0` (`isRiskAverse_of_deriv`). A winner who bids
  more than his value has a negative profit, so utilities of losses are needed as well: any strictly
  increasing extension of `u` to `ℝ` is allowed (`lossExtension` is one).
* `utilityGame A u S`: the auction `A` played by bidders with utility `u`;
  `interimUtility`: the expected utility of a bid as an integral over the others' values.
* `claim_4_1_a`: bidding one's value is still a dominant strategy in the second-price auction, so
  its revenue is not affected.
* `IsUtilityEq u D γ`: an increasing symmetric equilibrium `γ` of the first-price auction, and
  `isUtilityEq_of_condition`, which reduces this to the maximization problem (4.1).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Utility functions -/

/-- A von Neumann-Morgenstern utility function of profits with `u(0) = 0`: strictly increasing, and
concave and continuous on `[0, ∞)`. Risk neutrality is included. Nothing is assumed about losses
except that larger losses are worse. -/
structure IsUtility (u : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  strictMono : StrictMono u
  concave : ConcaveOn ℝ (Set.Ici 0) u
  cont : ContinuousOn u (Set.Ici 0)

/-- **Risk aversion** (Krishna, p. 38): the utility function is strictly concave on `[0, ∞)`. -/
structure IsRiskAverse (u : ℝ → ℝ) : Prop where
  isUtility : IsUtility u
  strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u

/-- Risk neutrality is the utility function `u(z) = z`. -/
theorem isUtility_id : IsUtility fun z => z :=
  ⟨rfl, fun _ _ h => h, concaveOn_id (convex_Ici 0), continuousOn_id⟩

/-- The assumptions of the book on `u : ℝ₊ → ℝ` (Krishna, p. 38): `u(0) = 0`, `u' > 0` and `u'' < 0`
at positive profits, and continuity at `0`. `u'(0)` may be infinite, as for the CRRA utility
functions of Example 4.1. -/
theorem isRiskAverse_of_deriv {u u' u'' : ℝ → ℝ} (h0 : u 0 = 0)
    (hc : ContinuousOn u (Set.Ici 0)) (hu' : ∀ z, 0 < z → HasDerivAt u (u' z) z)
    (hpos : ∀ z, 0 < z → 0 < u' z) (hu'' : ∀ z, 0 < z → HasDerivAt u' (u'' z) z)
    (hneg : ∀ z, 0 < z → u'' z < 0) (hloss : StrictMonoOn u (Set.Iic 0)) : IsRiskAverse u := by
  have hint : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hm : StrictMonoOn u (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc fun z hz => ?_
    rw [hint] at hz
    rw [(hu' z hz).deriv]
    exact hpos z hz
  have hanti : StrictAntiOn u' (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun z hz => (hu'' z hz).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ioi] at hz
    rw [(hu'' z hz).deriv]
    exact hneg z hz
  have hs : StrictConcaveOn ℝ (Set.Ici 0) u := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hc ?_
    rw [hint]
    exact hanti.congr fun z hz => (hu' z hz).deriv.symm
  refine ⟨⟨h0, ?_, hs.concaveOn, hc⟩, hs⟩
  have := hloss.union hm (c := (0 : ℝ)) ⟨Set.mem_Iic.2 le_rfl, fun _ h => h⟩
    ⟨Set.mem_Ici.2 le_rfl, fun _ h => h⟩
  rwa [Set.Iic_union_Ici, strictMonoOn_univ] at this

/-- An extension of a utility function on `[0, ∞)` to losses. -/
noncomputable def lossExtension (u : ℝ → ℝ) (z : ℝ) : ℝ := if 0 ≤ z then u z else z

theorem lossExtension_of_nonneg (u : ℝ → ℝ) {z : ℝ} (hz : 0 ≤ z) : lossExtension u z = u z := by
  simp [lossExtension, hz]

theorem lossExtension_of_neg (u : ℝ → ℝ) {z : ℝ} (hz : z < 0) : lossExtension u z = z := by
  simp [lossExtension, not_le.2 hz]

/-- The extension is strictly increasing on the losses. -/
theorem lossExtension_loss {u : ℝ → ℝ} (h0 : u 0 = 0) :
    StrictMonoOn (lossExtension u) (Set.Iic 0) := by
  intro a ha b hb hab
  have hb' : lossExtension u b = b := by
    rcases (Set.mem_Iic.1 hb).eq_or_lt with h | h
    · rw [h, lossExtension_of_nonneg u le_rfl, h0]
    · exact lossExtension_of_neg u h
  rw [hb', lossExtension_of_neg u (hab.trans_le hb)]
  exact hab

theorem IsUtility.pos {u : ℝ → ℝ} (hu : IsUtility u) {z : ℝ} (hz : 0 < z) : 0 < u z := by
  have := hu.strictMono hz
  rwa [hu.zero] at this

theorem IsUtility.neg {u : ℝ → ℝ} (hu : IsUtility u) {z : ℝ} (hz : z < 0) : u z < 0 := by
  have := hu.strictMono hz
  rwa [hu.zero] at this

theorem IsUtility.nonneg {u : ℝ → ℝ} (hu : IsUtility u) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ u z := by
  have := hu.strictMono.monotone hz
  rwa [hu.zero] at this

theorem IsUtility.pos_iff {u : ℝ → ℝ} (hu : IsUtility u) {z : ℝ} : 0 < u z ↔ 0 < z := by
  have := hu.strictMono.lt_iff_lt (a := 0) (b := z)
  rwa [hu.zero] at this

theorem IsUtility.nonneg_iff {u : ℝ → ℝ} (hu : IsUtility u) {z : ℝ} : 0 ≤ u z ↔ 0 ≤ z := by
  have := hu.strictMono.le_iff_le (a := 0) (b := z)
  rwa [hu.zero] at this

/-! ### Interim payoffs with independent signals -/

omit [Fintype ι] in
/-- The actions of the others when bidder `i` bids `b`, as functions of the signals drawn according
to the beliefs of bidder `i`. -/
theorem aemeasurable_bids_post {X : Type*} [MeasurableSpace X] [Fintype ι] {μ : ι → Measure X}
    [∀ j, IsProbabilityMeasure (μ j)] {β : ι → X → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι)
    (x : X) (b : ℝ) :
    AEMeasurable (fun y : ι → X => Function.update (fun j => β j (y j)) i b)
      (indepPost μ i x) := by
  refine aemeasurable_pi_iff.2 fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact measurable_const.aemeasurable
  · simp only [Function.update_of_ne hj]
    have hp : MeasurePreserving (fun y : ι → X => y j) (indepPost μ i x) (μ j) := by
      refine ⟨measurable_pi_apply j, ?_⟩
      rw [indepPost_apply, Measure.map_map (measurable_pi_apply j) measurable_update_left]
      have : ((fun y : ι → X => y j) ∘ fun y => Function.update y i x) = fun y => y j := by
        funext y; exact Function.update_of_ne hj _ _
      rw [this]
      exact (measurePreserving_eval μ j).map_eq
    exact (hβ j).comp_quasiMeasurePreserving hp.quasiMeasurePreserving

/-- With independent signals the interim payoff is an integral over the others' signals with their
prior laws, for any payoffs `U i b t` that depend on the bids and on one's own signal. -/
theorem interim_eq_integral_prior {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : ι → Measure X} [∀ j, IsProbabilityMeasure (μ j)] {β : ι → X → ℝ}
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (U : ι → (ι → ℝ) → X → ℝ) {i : ι} {x : X}
    (hU : Measurable fun b => U i b x) (b : ℝ) :
    ∫ y, U i (Function.update (fun j => β j (y j)) i b) (y i) ∂(indepPost μ i x) =
      ∫ y, U i (Function.update (fun j => β j (y j)) i b) x ∂(Measure.pi μ) := by
  have h1 : ∫ y, U i (Function.update (fun j => β j (y j)) i b) (y i) ∂(indepPost μ i x) =
      ∫ y, U i (Function.update (fun j => β j (y j)) i b) x ∂(indepPost μ i x) := by
    refine integral_congr_ae ?_
    filter_upwards [(isPosterior_indepPost μ i).own x] with y hy
    rw [hy]
  have hm := (hU.comp_aemeasurable (aemeasurable_bids_post hβ i x b)).aestronglyMeasurable
  rw [h1]
  rw [indepPost_apply] at hm ⊢
  refine (integral_map measurable_update_left.aemeasurable hm).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change U i (Function.update (fun j => β j (Function.update y i x j)) i b) x = _
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-! ### The game -/

/-- The auction `A` with private values, played by bidders whose utility of a profit is `u`
(Krishna, p. 38). A tie is a lottery over the profits of winning and losing. -/
noncomputable def utilityGame (A : Format ι) (u : ℝ → ℝ) (S : SignalStructure fun _ : ι => ℝ) :
    IncompleteGame (fun _ : ι => ℝ) (fun _ : ι => ℝ) where
  signals := S
  payoff i b x := A.expUtility u b i (x i)

/-- The expected utility of bidder `i` with value `x` from the bid `b`, if the values are
independent with laws `μ_j` and the others follow `β_j`. -/
noncomputable def interimUtility (A : Format ι) (u : ℝ → ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ)
    (i : ι) (x b : ℝ) : ℝ :=
  ∫ y, A.expUtility u (Function.update (fun j => β j (y j)) i b) i x ∂(Measure.pi μ)

omit [DecidableEq ι] in
theorem measurable_expUtility {A : Format ι} (hA : A.IsMeasurable) {u : ℝ → ℝ}
    (hu : Measurable u) (i : ι) (x : ℝ) : Measurable fun b => A.expUtility u b i x :=
  ((measurable_winProb _ i).mul (hu.comp (measurable_const.sub (hA.win i)))).add
    ((measurable_const.sub (measurable_winProb _ i)).mul
      (hu.comp (measurable_const.sub (hA.lose i))))

/-- The interim payoff in the game is the expected utility as an integral over the others'
values. -/
theorem interim_eq_interimUtility {A : Format ι} (hA : A.IsMeasurable) {u : ℝ → ℝ}
    (hu : Measurable u) {μ : ι → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)] {β : ι → ℝ → ℝ}
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (x b : ℝ) :
    (utilityGame A u (SignalStructure.indep μ)).interim β i x b = interimUtility A u μ β i x b :=
  interim_eq_integral_prior hβ (fun i b x => A.expUtility u b i x)
    (measurable_expUtility hA hu i x) b

omit [DecidableEq ι] in
/-- With risk-neutral bidders the game is that of Chapter 2. -/
theorem utilityGame_id (A : Format ι) (S : SignalStructure fun _ : ι => ℝ) :
    utilityGame A (fun z => z) S = A.game S := rfl

/-! ### The second-price auction -/

/-- The expected utility in a second-price auction is the probability of winning times the utility
of value less price. -/
theorem secondPrice_expUtility {u : ℝ → ℝ} (h0 : u 0 = 0) (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (secondPrice ι r).expUtility u b i v = winProb r b i * u (v - max r (highestRival b i)) := by
  simp [Format.expUtility, secondPrice, h0]

/-- Bidding one's value yields the utility `max(u(v - p), 0)`, where `p` is the price. -/
theorem secondPrice_expUtility_self [Nontrivial ι] {u : ℝ → ℝ} (h0 : u 0 = 0) (hm : StrictMono u)
    (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (secondPrice ι r).expUtility u (Function.update b i v) i v =
      max (u (v - max r (highestRival b i))) 0 := by
  have h := secondPrice_payoff_self r b i v
  rw [secondPrice_payoff, highestRival_update] at h
  rw [secondPrice_expUtility h0, highestRival_update]
  set p := max r (highestRival b i)
  set q := winProb r (Function.update b i v) i
  rcases lt_trichotomy (v - p) 0 with h1 | h1 | h1
  · rw [max_eq_right h1.le] at h
    have h2 : q = 0 := (mul_eq_zero.1 h).resolve_right h1.ne
    have h3 : u (v - p) < 0 := h0 ▸ hm h1
    rw [h2, zero_mul, max_eq_right h3.le]
  · rw [h1, h0, mul_zero, max_self]
  · rw [max_eq_left h1.le] at h
    have h2 : q = 1 := mul_right_cancel₀ h1.ne' (h.trans (one_mul _).symm)
    have h3 : 0 < u (v - p) := h0 ▸ hm h1
    rw [h2, one_mul, max_eq_left h3.le]

/-- Whatever the competing bids, no bid gives a higher utility than bidding one's value. -/
theorem secondPrice_expUtility_le_self [Nontrivial ι] {u : ℝ → ℝ} (h0 : u 0 = 0)
    (hm : StrictMono u) (r : ℝ) (b : ι → ℝ) (i : ι) (v z : ℝ) :
    (secondPrice ι r).expUtility u (Function.update b i z) i v ≤
      (secondPrice ι r).expUtility u (Function.update b i v) i v := by
  rw [secondPrice_expUtility_self h0 hm, secondPrice_expUtility h0, highestRival_update]
  have h1 := winProb_nonneg r (Function.update b i z) i
  have h2 := winProb_le_one r (Function.update b i z) i
  rcases le_total (u (v - max r (highestRival b i))) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos h1 h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h h2).trans (le_max_left _ _)

/-- Every other nonnegative bid is strictly worse against some competing bids. -/
theorem secondPrice_expUtility_lt_self [Nontrivial ι] {u : ℝ → ℝ} (h0 : u 0 = 0)
    (hm : StrictMono u) {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) (hne : z ≠ v) (i : ι) :
    (secondPrice ι 0).expUtility u (Function.update (fun _ => (z + v) / 2) i z) i v <
      (secondPrice ι 0).expUtility u (Function.update (fun _ => (z + v) / 2) i v) i v := by
  have hp : highestRival (fun _ : ι => (z + v) / 2) i = (z + v) / 2 :=
    (exists_highestRival_eq (fun _ : ι => (z + v) / 2) i).elim fun _ h => h.2
  rw [secondPrice_expUtility_self h0 hm, secondPrice_expUtility h0, highestRival_update, hp,
    max_eq_right (by linarith)]
  obtain ⟨j, hj⟩ := exists_ne i
  rcases lt_or_gt_of_ne hne with h | h
  · rw [winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj]; linarith), zero_mul]
    exact lt_max_of_lt_left (h0 ▸ hm (by linarith : (0 : ℝ) < v - (z + v) / 2))
  · rw [winProb_of_forall_lt (by rwa [Function.update_self]) fun k hk => by
      rw [Function.update_self, Function.update_of_ne hk]; linarith, one_mul]
    exact lt_max_of_lt_right (h0 ▸ hm (by linarith : v - (z + v) / 2 < 0))

/-- The second-price auction without a reserve price between bidders with utility `u` whose values
lie in a set `V`, with nonnegative bids and any joint distribution of the values. -/
noncomputable def secondPriceUtilityGame (u : ℝ → ℝ) {V : Set ℝ}
    (S : SignalStructure fun _ : ι => V) :
    IncompleteGame (fun _ : ι => Set.Ici (0 : ℝ)) (fun _ : ι => V) where
  signals := S
  payoff i b x := (secondPrice ι 0).expUtility u (fun j => (b j : ℝ)) i (x i)

/-- **p. 38** (Krishna), the first step of the proof of Proposition 4.1: in a second-price auction
it is a (weakly) dominant strategy to bid one's value, whatever the increasing utility function. No
concavity is needed, and the values can have any joint distribution. -/
theorem claim_4_1_a [Nontrivial ι] {u : ℝ → ℝ} (h0 : u 0 = 0) (hm : StrictMono u) {V : Set ℝ}
    (hV : V ⊆ Set.Ici 0) (S : SignalStructure fun _ : ι => V) :
    (secondPriceUtilityGame u S).IsDominantEq fun _ x => ⟨x, hV x.2⟩ := by
  intro i
  rw [IncompleteGame.isDominant_iff]
  refine ⟨fun x a b => ?_, fun α' hα' => ?_⟩
  · simp only [secondPriceUtilityGame, coe_update]
    exact secondPrice_expUtility_le_self h0 hm 0 _ i _ _
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hα'
    have hv : (0 : ℝ) ≤ t := hV t.2
    have hz : (0 : ℝ) ≤ α' t := (α' t).2
    have hne : ((α' t : Set.Ici (0 : ℝ)) : ℝ) ≠ t := fun h => ht (Subtype.ext h)
    refine ⟨fun _ => t, fun _ => ⟨((α' t : ℝ) + t) / 2, ?_⟩, ?_⟩
    · simp only [Set.mem_Ici]; linarith
    · simp only [secondPriceUtilityGame, coe_update]
      exact (secondPrice_expUtility_lt_self h0 hm hv hz hne i).ne

/-- With real bids and any joint distribution of the values, bidding one's value is optimal for a
bidder with utility `u` at all values and all competing bids. -/
theorem claim_4_1_a_real [Nontrivial ι] {u : ℝ → ℝ} (h0 : u 0 = 0) (hm : StrictMono u) (r : ℝ)
    (S : SignalStructure fun _ : ι => ℝ) (i : ι) :
    (utilityGame (secondPrice ι r) u S).IsAlwaysOptimal i fun x => x :=
  fun x a b => secondPrice_expUtility_le_self h0 hm r a i (x i) b

/-! ### The first-price auction -/

omit [DecidableEq ι] in
/-- The expected utility in a first-price auction. -/
theorem firstPrice_expUtility {u : ℝ → ℝ} (h0 : u 0 = 0) (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (firstPrice ι r).expUtility u b i v = winProb r b i * u (v - b i) := by
  simp [Format.expUtility, firstPrice, h0]

/-- The expected utility from the bid `b` is `Prob[Win] u(x - b)`. -/
theorem firstPrice_interimUtility {u : ℝ → ℝ} (h0 : u 0 = 0) (r : ℝ) (μ : ι → Measure ℝ)
    (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) :
    interimUtility (firstPrice ι r) u μ β i x b = winChance r μ β i b * u (x - b) := by
  simp only [interimUtility, firstPrice_expUtility h0, Function.update_self]
  exact integral_mul_const _ _

variable (ι) in
/-- **Increasing symmetric equilibrium of the first-price auction with utility `u`** (Krishna,
p. 38). All bidders following `γ` is a Bayesian-Nash equilibrium: at every value `x ∈ [0, ω]` the
bid `γ(x)` is optimal against *all* bids. The strategy is strictly increasing with nonnegative bids.
The book's `γ` is also differentiable with `γ(0) = 0`; neither is assumed, see `utilityEq_zero` and
`equation_4_2`. -/
structure IsUtilityEq (u : ℝ → ℝ) (D : ValueDist) (γ : ℝ → ℝ) : Prop where
  isEq : (utilityGame (firstPrice ι 0) u (iidSignals ι D)).IsBNEOn (fun _ => closedSupport D.ω)
    fun _ => γ
  strictMono : StrictMonoOn γ (closedSupport D.ω)
  nonneg : ∀ x ∈ closedSupport D.ω, 0 ≤ γ x

/-- The interim payoff in terms of the winning probability. -/
theorem utilityGame_interim {u : ℝ → ℝ} (hu : IsUtility u) {D : ValueDist} {γ : ℝ → ℝ}
    (hγ : MonotoneOn γ (closedSupport D.ω)) (i : ι) (x b : ℝ) :
    (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x b =
      winChance 0 (fun _ => D.law) (fun _ => γ) i b * u (x - b) := by
  have := D.isProbabilityMeasure_law
  rw [← firstPrice_interimUtility hu.zero]
  exact interim_eq_interimUtility (firstPrice_isMeasurable 0) hu.strictMono.monotone.measurable
    (fun _ => aemeasurable_of_monotoneOn hγ) i x b

/-- **(4.1)** (Krishna, p. 38): in an increasing symmetric equilibrium `γ` the report `z = x`
maximizes `G(z) u(x - γ(z))` over `z ∈ [0, ω]`, for every value `x ∈ [0, ω]`. The objective is the
expected utility of the bid `γ(z)`. -/
theorem equation_4_1 [Nontrivial ι] {u : ℝ → ℝ} (hu : IsUtility u) {D : ValueDist} {γ : ℝ → ℝ}
    (h : IsUtilityEq ι u D γ) {x z : ℝ} (hx : x ∈ closedSupport D.ω) (hz : z ∈ closedSupport D.ω) :
    (∀ i, (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x (γ z) =
        D.F z ^ (Fintype.card ι - 1) * u (x - γ z)) ∧
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤
        D.F x ^ (Fintype.card ι - 1) * u (x - γ x) := by
  have key : ∀ i, ∀ z ∈ closedSupport D.ω,
      (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x (γ z) =
        D.F z ^ (Fintype.card ι - 1) * u (x - γ z) := fun i z hz => by
    rw [utilityGame_interim hu h.strictMono.monotoneOn,
      winChance_symmetric h.strictMono i hz (h.nonneg z hz)]
  refine ⟨fun i => key i z hz, ?_⟩
  have i : ι := Classical.arbitrary ι
  rw [← key i z hz, ← key i x hx]
  exact h.isEq i x hx (γ z)

/-- **p. 38** (Krishna): a bidder never wants to bid more than the highest equilibrium bid. If the
others' bids are at most `c < b`, a slightly lower bid also wins for sure. -/
theorem claim_4_1_b {u : ℝ → ℝ} (hu : IsUtility u) {D : ValueDist} {γ : ℝ → ℝ}
    (hγ : StrictMonoOn γ (closedSupport D.ω)) (i : ι) (x : ℝ) {b c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ y ∈ openSupport D.ω, γ y ≤ c) (hb : c < b) :
    ∃ b' < b, (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x b <
      (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x b' := by
  refine ⟨(b + c) / 2, by linarith, ?_⟩
  rw [utilityGame_interim hu hγ.monotoneOn, utilityGame_interim hu hγ.monotoneOn,
    winChance_of_forall_lt hγ i (hc.trans hb.le) fun y hy => (hbound y hy).trans_lt hb,
    winChance_of_forall_lt hγ i (by linarith) fun y hy => (hbound y hy).trans_lt (by linarith),
    one_mul, one_mul]
  exact hu.strictMono (by linarith)

/-- **Sufficiency of (4.1).** Let `γ` be strictly increasing and continuous on `[0, ω]`, with
`γ(0) = 0`. If every value `x ∈ [0, ω]` is its own best report, that is, `z = x` maximizes
`G(z) u(x - γ(z))` over `z ∈ [0, ω]`, then `γ` is an equilibrium against all bids. -/
theorem isUtilityEq_of_condition [Nontrivial ι] {u : ℝ → ℝ} (hu : IsUtility u) {D : ValueDist}
    {γ : ℝ → ℝ} (hγ : StrictMonoOn γ (closedSupport D.ω)) (h0 : γ 0 = 0)
    (hc : ContinuousOn γ (closedSupport D.ω))
    (h : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤
        D.F x ^ (Fintype.card ι - 1) * u (x - γ x)) : IsUtilityEq ι u D γ := by
  have hz0 : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have hnn : ∀ x ∈ closedSupport D.ω, 0 ≤ γ x := fun x hx =>
    h0.symm.trans_le (hγ.monotoneOn hz0 hx hx.1)
  refine ⟨fun i x hx b => ?_, hγ, hnn⟩
  rw [utilityGame_interim hu hγ.monotoneOn, utilityGame_interim hu hγ.monotoneOn,
    winChance_symmetric hγ i hx (hnn x hx)]
  have hprofit : 0 ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x) := by
    have := h x hx 0 hz0
    rwa [D.F_zero, zero_pow hN, zero_mul] at this
  rcases lt_or_ge b 0 with hb | hb
  · rwa [winChance_of_lt_reserve _ _ i hb, zero_mul]
  by_cases hcov : ∀ y ∈ openSupport D.ω, γ y < b
  · -- `b` is above all bids: compare with `γ(z)` as `z → ω`
    rw [winChance_of_forall_lt hγ i hb hcov, one_mul]
    have := upperEnd_neBot D.ω_pos
    have hlim : Tendsto (fun z => D.F z ^ (Fintype.card ι - 1) * u (x - b)) (upperEnd D.ω)
        (𝓝 (u (x - b))) := by
      simpa using (D.F_tendsto_upperEnd.pow (Fintype.card ι - 1)).mul_const (u (x - b))
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_upperEnd (x := 0) (by simpa using D.ω_pos)] with z hz
    refine le_trans (mul_le_mul_of_nonneg_left (hu.strictMono.monotone ?_)
      (pow_nonneg (D.F_nonneg z) _)) (h x hx z (openSupport_subset_closedSupport _ hz))
    linarith [hcov z hz]
  · push Not at hcov
    obtain ⟨y, hy, hle⟩ := hcov
    have hy' := openSupport_subset_closedSupport _ hy
    obtain ⟨z, hz, rfl⟩ := (closedSupport_convex D.ω).isPreconnected.intermediate_value hz0 hy' hc
      ⟨by rwa [h0], hle⟩
    rw [winChance_symmetric hγ i hz hb]
    exact h x hx z hz

/-- With `u(z) = z` the equilibria are the increasing symmetric equilibria of Chapter 2. -/
theorem isUtilityEq_id_iff {D : ValueDist} {γ : ℝ → ℝ} :
    IsUtilityEq ι (fun z => z) D γ ↔ (firstPrice ι 0).IsSymmetricEq D γ ∧
      StrictMonoOn γ (closedSupport D.ω) ∧ ∀ x ∈ closedSupport D.ω, 0 ≤ γ x :=
  ⟨fun h => ⟨h.isEq, h.strictMono, h.nonneg⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The risk-neutral strategy (2.4) is an equilibrium with `u(z) = z`. -/
theorem isUtilityEq_id [Nontrivial ι] (D : ValueDist) :
    IsUtilityEq ι (fun z => z) D (firstPriceBid D (Fintype.card ι)) :=
  isUtilityEq_id_iff.2 ⟨proposition_2_2 D, firstPriceBid_strictMonoOn D Fintype.one_lt_card,
    fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x⟩

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium bids and risk aversion

Krishna, *Auction Theory*, §4.1 (pp. 38-39) and Problem 4.2 (p. 58).

* Properties of every increasing symmetric equilibrium `γ` of the first-price auction with utility
  `u`: `γ(0) = 0`, `γ(x) < x` for `x > 0`, and `γ` is continuous (`utilityEq_zero`,
  `utilityEq_lt`, `utilityEq_continuousOn`).
* `equation_4_2`: `γ` is differentiable on `(0, ω)`, with the derivative (4.2). The book assumes
  differentiability; here it follows from the equilibrium conditions. The first-order condition
  that precedes (4.2) is `utilityEq_first_order`.
* `utilityEq_le`, `utilityEq_lt_of_strict`: if utility changes from `u` to `φ ∘ u` with `φ`
  increasing and concave, the equilibrium bids do not fall, and if `φ` is strictly concave
  they rise at every `x > 0`, including `x = ω`. This is `problem_4_2`, and Proposition 4.1 is the
  case `u(z) = z`.
* `utilityEq_unique`: there is at most one increasing symmetric equilibrium.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Preliminaries from calculus -/

/-- A function between two functions that have the same value and the same derivative at `x` has
that derivative too. -/
theorem hasDerivAt_of_between {L f U : ℝ → ℝ} {d x : ℝ} (hL : HasDerivAt L d x)
    (hU : HasDerivAt U d x) (h1 : ∀ᶠ z in 𝓝 x, L z ≤ f z) (h2 : ∀ᶠ z in 𝓝 x, f z ≤ U z)
    (e1 : L x = f x) (e2 : U x = f x) : HasDerivAt f d x := by
  rw [hasDerivAt_iff_isLittleO] at hL hU ⊢
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO (hL.norm_left.add hU.norm_left)
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [smul_eq_mul, one_mul, Real.norm_eq_abs]
  rw [e1, e2, abs_of_nonneg (add_nonneg (abs_nonneg (L z - f x - (z - x) * d))
    (abs_nonneg (U z - f x - (z - x) * d))), abs_le]
  have h3 := neg_abs_le (L z - f x - (z - x) * d)
  have h4 := le_abs_self (U z - f x - (z - x) * d)
  have h5 := abs_nonneg (L z - f x - (z - x) * d)
  have h6 := abs_nonneg (U z - f x - (z - x) * d)
  constructor <;> linarith

/-- A utility function has a local inverse at every positive profit, and it is continuous there. -/
theorem utility_inverse {u : ℝ → ℝ} (hu : IsUtility u) {y : ℝ} (hy : 0 < y) :
    (∀ᶠ s in 𝓝 (u y), u (Function.invFun u s) = s) ∧
      ContinuousAt (Function.invFun u) (u y) := by
  have hinv : ∀ t, Function.invFun u (u t) = t :=
    Function.leftInverse_invFun hu.strictMono.injective
  have hsub : Set.Icc (u (y / 2)) (u (y + 1)) ⊆ u '' Set.Icc (y / 2) (y + 1) :=
    intermediate_value_Icc (by linarith) (hu.cont.mono fun t ht => by
      have := ht.1; simp only [Set.mem_Ici]; linarith)
  have hnhds : Set.Icc (u (y / 2)) (u (y + 1)) ∈ 𝓝 (u y) :=
    Icc_mem_nhds (hu.strictMono (by linarith)) (hu.strictMono (by linarith))
  refine ⟨?_, ?_⟩
  · filter_upwards [hnhds] with s hs
    obtain ⟨t, -, rfl⟩ := hsub hs
    rw [hinv]
  · refine StrictMonoOn.continuousAt_of_image_mem_nhds (s := Set.Icc (u (y / 2)) (u (y + 1)))
      (fun a ha b hb hab => ?_) hnhds ?_
    · obtain ⟨t, -, rfl⟩ := hsub ha
      obtain ⟨t', -, rfl⟩ := hsub hb
      rw [hinv, hinv]
      exact hu.strictMono.lt_iff_lt.1 hab
    · rw [hinv]
      refine mem_of_superset (Icc_mem_nhds (show y / 2 < y by linarith)
        (show y < y + 1 by linarith)) fun t ht => ⟨u t, ⟨?_, ?_⟩, hinv t⟩
      · exact hu.strictMono.monotone ht.1
      · exact hu.strictMono.monotone ht.2

/-- Below the marginal utility: `u(b) - u(a) ≤ u'(a) (b - a)` for `0 < a`, `0 ≤ b`. -/
theorem utility_le_tangent {u u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    u b - u a ≤ u' a * (b - a) := by
  rcases lt_trichotomy a b with h | h | h
  · have := hu.concave.slope_le_of_hasDerivAt (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 hb) h (hd a ha)
    rwa [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
  · rw [h]; simp
  · have := hu.concave.le_slope_of_hasDerivAt (Set.mem_Ici.2 hb) (Set.mem_Ici.2 ha.le) h (hd a ha)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith

/-- Marginal utility is nonincreasing. -/
theorem utility_deriv_anti {u u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) : AntitoneOn u' (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · have h1 := utility_le_tangent hu hd ha (le_of_lt hb)
    have h2 := utility_le_tangent hu hd hb (le_of_lt ha)
    have : 0 ≤ (u' a - u' b) * (b - a) := by linarith
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this (sub_pos.2 h))

/-- The marginal utility of a differentiable utility function is continuous at positive profits. -/
theorem utility_deriv_continuousAt {u u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) {y : ℝ} (hy : 0 < y) : ContinuousAt u' y := by
  have hanti := utility_deriv_anti hu hd
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht, htb⟩ : ∃ t, y < t ∧ b < u' t := by
      by_contra hn
      push Not at hn
      have h1 := hn (y + 1) (by linarith)
      obtain ⟨m, hm1, hm2⟩ := exists_between hb
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (a := y) (b := y + 1)
        (by linarith) (fun x hx => (hd x (hy.trans_le hx.1)).hasDerivWithinAt) hm2
        (h1.trans_lt hm1)
      exact absurd (hn c hc.1) (not_le.2 (hcm ▸ hm1))
    filter_upwards [Ioo_mem_nhds hy ht] with s hs
    exact htb.trans_le (hanti hs.1 (hy.trans ht) hs.2.le)
  · obtain ⟨t, ht, hty, htb⟩ : ∃ t, 0 < t ∧ t < y ∧ u' t < b := by
      by_contra hn
      push Not at hn
      have h1 := hn (y / 2) (by linarith) (by linarith)
      obtain ⟨m, hm1, hm2⟩ := exists_between hb
      obtain ⟨c, hc, hcm⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (a := y / 2) (b := y)
        (by linarith) (fun x hx => (hd x (by linarith [hx.1])).hasDerivWithinAt)
        (hm2.trans_le h1) hm1
      exact absurd (hn c (by linarith [hc.1]) hc.2) (not_le.2 (hcm ▸ hm2))
    filter_upwards [Ioi_mem_nhds hty] with s hs
    exact (hanti ht (ht.trans hs) (le_of_lt hs)).trans_lt htb

/-! ### First properties of an equilibrium -/

variable {u v : ℝ → ℝ} {D : ValueDist} {γ γ' : ℝ → ℝ}

theorem utilityEq_mem_zero (D : ValueDist) : (0 : ℝ) ∈ closedSupport D.ω :=
  ⟨le_rfl, by simpa using D.ω_pos.le⟩

theorem utilityEq_mem_of_le {x z : ℝ} (hx : x ∈ closedSupport D.ω) (hz : 0 ≤ z) (h : z ≤ x) :
    z ∈ closedSupport D.ω := ⟨hz, (EReal.coe_le_coe_iff.2 h).trans hx.2⟩

omit [DecidableEq ι] in
/-- If every value is its own best report in (4.1), no report leads to a bid above the value. -/
theorem condition_le_self [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x ≤ x := by
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have h1 := hic x hx 0 (utilityEq_mem_zero D)
  rw [D.F_zero, zero_pow hN, zero_mul] at h1
  exact sub_nonneg.1 (hu.nonneg_iff.1 (nonneg_of_mul_nonneg_right h1 (pow_pos (D.F_pos hx0) _)))

omit [DecidableEq ι] in
/-- If every value is its own best report in (4.1), bids are below the values. -/
theorem condition_lt [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x < x := by
  have hz : x / 2 ∈ closedSupport D.ω := utilityEq_mem_of_le hx (by linarith) (by linarith)
  have h1 := condition_le_self hu hic hz (by linarith)
  have h3 : 0 < D.F (x / 2) ^ (Fintype.card ι - 1) * u (x - γ (x / 2)) :=
    mul_pos (pow_pos (D.F_pos (by linarith)) _) (hu.pos (by linarith))
  exact sub_pos.1 (hu.pos_iff.1 (pos_of_mul_pos_right (h3.trans_le (hic x hx _ hz))
    (pow_nonneg (D.F_nonneg x) _)))

/-- In equilibrium nobody bids more than his value. -/
theorem utilityEq_le_self [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x ≤ x :=
  condition_le_self hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) hx hx0

/-- In equilibrium a bidder with a positive value bids less than his value. -/
theorem utilityEq_lt [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : γ x < x :=
  condition_lt hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) hx hx0

/-- **(4.6)** for `γ` (Krishna, p. 39): `γ(0) = 0`. The book assumes this; it follows from the
optimality of the bids at small positive values. -/
theorem utilityEq_zero [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) : γ 0 = 0 := by
  have hz := utilityEq_mem_zero D
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (h.nonneg 0 hz)
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hpos : 0 < min ε c := lt_min hε hc.1
  have hm : min ε c ∈ closedSupport D.ω :=
    utilityEq_mem_of_le (openSupport_subset_closedSupport _ hc) hpos.le (min_le_right _ _)
  have h1 := h.strictMono hz hm hpos
  have h2 := utilityEq_le_self hu h hm hpos
  linarith [min_le_left ε c]

theorem utilityEq_le_self' [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) : γ x ≤ x := by
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, utilityEq_zero hu h]
  · exact utilityEq_le_self hu h hx h0

/-- **p. 38** (Krishna): "bidder 1 will never bid more than `γ(ω)`", for a finite `ω`. -/
theorem claim_4_1_b_top {w : ℝ} (hw : D.ω = w) (hu : IsUtility u) (h : IsUtilityEq ι u D γ)
    (i : ι) (x : ℝ) {b : ℝ} (hb : γ w < b) :
    ∃ b' < b, (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x b <
      (utilityGame (firstPrice ι 0) u (iidSignals ι D)).interim (fun _ => γ) i x b' := by
  have hw0 : (0 : ℝ) ≤ w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this.le
  have hwm : w ∈ closedSupport D.ω := ⟨hw0, hw ▸ le_rfl⟩
  refine claim_4_1_b hu h.strictMono i x (h.nonneg w hwm) (fun y hy => ?_) hb
  refine h.strictMono.monotoneOn (openSupport_subset_closedSupport _ hy) hwm ?_
  have := hy.2
  rw [hw] at this
  exact (EReal.coe_lt_coe_iff.1 this).le

/-! ### Bounds from the equilibrium conditions, and continuity -/

omit [DecidableEq ι] in
/-- The bound on `γ(z)` from the condition that a bidder with value `x` does not imitate `z`. -/
theorem utilityEq_lower_bound [Nontrivial ι] (hu : IsUtility u) {x c : ℝ} {η : ℝ → ℝ}
    {S : Set ℝ} (hx0 : 0 < x) (hc : c < x)
    (h : ∀ z ∈ S, D.F z ^ (Fintype.card ι - 1) * u (x - η z) ≤
      D.F x ^ (Fintype.card ι - 1) * u (x - c)) :
    ∀ᶠ z in 𝓝[S] x, x - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (x - c)) ≤ η z := by
  have hy : 0 < x - c := sub_pos.2 hc
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hcont : ContinuousAt (fun z => D.F x ^ (Fintype.card ι - 1) /
      D.F z ^ (Fintype.card ι - 1) * u (x - c)) x :=
    (continuousAt_const.div (D.F_continuous.pow _).continuousAt hG.ne').mul continuousAt_const
  have hval : D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - c) =
      u (x - c) := by rw [div_self hG.ne', one_mul]
  have hev := hcont.eventually (hval.symm ▸ (utility_inverse hu hy).1)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hx0)] with z hz hzS hz0
  have hGz : 0 < D.F z ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hz0) _
  have h1 : u (x - η z) ≤ D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) *
      u (x - c) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hGz]
    linarith [h z hzS]
  rw [← hz] at h1
  linarith [hu.strictMono.le_iff_le.1 h1]

omit [DecidableEq ι] in
/-- The bound on `γ(z)` from the condition that a bidder with value `z` does not imitate `x`. -/
theorem utilityEq_upper_bound [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) :
    ∀ᶠ z in 𝓝[closedSupport D.ω] x, γ z ≤ z - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (z - γ x)) := by
  have hy : 0 < x - γ x := sub_pos.2 (condition_lt hu hic hx hx0)
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hucont : ContinuousAt u (x - γ x) := hu.cont.continuousAt (Ici_mem_nhds hy)
  have hcont : ContinuousAt (fun z => D.F x ^ (Fintype.card ι - 1) /
      D.F z ^ (Fintype.card ι - 1) * u (z - γ x)) x :=
    (continuousAt_const.div (D.F_continuous.pow _).continuousAt hG.ne').mul
      (ContinuousAt.comp (f := fun z => z - γ x) hucont (by fun_prop))
  have hval : D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - γ x) =
      u (x - γ x) := by rw [div_self hG.ne', one_mul]
  have hev := hcont.eventually (hval.symm ▸ (utility_inverse hu hy).1)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hx0)] with z hz hzS hz0
  have hGz : 0 < D.F z ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hz0) _
  have h1 : D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (z - γ x) ≤
      u (z - γ z) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hGz]
    linarith [hic z hzS x hx]
  rw [← hz] at h1
  linarith [hu.strictMono.le_iff_le.1 h1]

omit [DecidableEq ι] in
/-- A nonnegative solution of (4.1) with `γ(0) = 0` is continuous. -/
theorem condition_continuousOn [Nontrivial ι] (hu : IsUtility u)
    (hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * u (x - γ z) ≤ D.F x ^ (Fintype.card ι - 1) * u (x - γ x))
    (hnn : ∀ x ∈ closedSupport D.ω, 0 ≤ γ x) (hzero : γ 0 = 0) :
    ContinuousOn γ (closedSupport D.ω) := by
  have hself : ∀ x ∈ closedSupport D.ω, γ x ≤ x := fun x hx => by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, hzero]
    · exact condition_le_self hu hic hx h0
  intro x hx
  rcases hx.1.eq_or_lt with h0 | hx0
  · rw [ContinuousWithinAt, ← h0, hzero]
    refine squeeze_zero' (g := fun z => z) ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz using hnn z hz
    · filter_upwards [self_mem_nhdsWithin] with z hz using hself z hz
  have hlt := condition_lt hu hic hx hx0
  have hy : 0 < x - γ x := sub_pos.2 hlt
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hinv : Function.invFun u (u (x - γ x)) = x - γ x :=
    Function.leftInverse_invFun hu.strictMono.injective _
  have hw := (utility_inverse hu hy).2
  have hucont : ContinuousAt u (x - γ x) := hu.cont.continuousAt (Ici_mem_nhds hy)
  have hratio : Tendsto (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1))
      (𝓝 x) (𝓝 1) := by
    have : ContinuousAt (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1)) x :=
      continuousAt_const.div (D.F_continuous.pow _).continuousAt hG.ne'
    rw [ContinuousAt, div_self hG.ne'] at this
    exact this
  have h1 : Tendsto (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) *
      u (x - γ x)) (𝓝 x) (𝓝 (u (x - γ x))) := by
    simpa using hratio.mul_const (u (x - γ x))
  have h2 : Tendsto (fun z => D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) *
      u (z - γ x)) (𝓝 x) (𝓝 (u (x - γ x))) := by
    have : ContinuousAt (fun z => u (z - γ x)) x :=
      ContinuousAt.comp (f := fun z => z - γ x) hucont (by fun_prop)
    simpa using hratio.mul this.tendsto
  have l1 := (hw.tendsto.comp h1).const_sub x
  have l2 := tendsto_id.sub (hw.tendsto.comp h2)
  rw [hinv, sub_sub_cancel] at l1
  rw [hinv, sub_sub_cancel] at l2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (l1.mono_left nhdsWithin_le_nhds)
    (l2.mono_left nhdsWithin_le_nhds)
    (utilityEq_lower_bound hu hx0 hlt fun z hz => hic x hx z hz)
    (utilityEq_upper_bound hu hic hx hx0)

/-- **An increasing symmetric equilibrium is continuous** on `[0, ω]`. No differentiability of the
utility function is needed. -/
theorem utilityEq_continuousOn [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) :
    ContinuousOn γ (closedSupport D.ω) :=
  condition_continuousOn hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) h.nonneg
    (utilityEq_zero hu h)

/-! ### The differential equation (4.2) -/

omit [DecidableEq ι] in
/-- The derivative at `x` of the bound of `utilityEq_lower_bound`. -/
theorem utilityEq_lower_deriv [Nontrivial ι] (hu : IsUtility u) {x c d : ℝ}
    (hx : x ∈ openSupport D.ω) (hc : c < x) (hd : HasDerivAt u d (x - c)) (hpos : 0 < d) :
    HasDerivAt (fun z => x - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (x - c)))
      (u (x - c) / d * (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1))) x := by
  have hy : 0 < x - c := sub_pos.2 hc
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx.1) _
  have hinv : Function.invFun u (u (x - c)) = x - c :=
    Function.leftInverse_invFun hu.strictMono.injective _
  have hw := utility_inverse hu hy
  have hwd : HasDerivAt (Function.invFun u) d⁻¹
      (D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - c)) := by
    rw [div_self hG.ne', one_mul]
    exact HasDerivAt.of_local_left_inverse hw.2 (by rwa [hinv]) hpos.ne' hw.1
  have h1 := (((hasDerivAt_const x (D.F x ^ (Fintype.card ι - 1))).div
    (hasDerivAt_F_pow D (Fintype.card ι - 1) hx) hG.ne').mul_const (u (x - c)))
  refine ((hwd.comp x h1).const_sub x).congr_deriv ?_
  field_simp
  ring

/-- **(4.2)** (Krishna, p. 39). Let `γ` be an increasing symmetric equilibrium of the first-price
auction with utility `u`, and `x ∈ (0, ω)`. If `u` is differentiable at the equilibrium profit
`x - γ(x)`, with a positive derivative, then `γ` is differentiable at `x`, and

`γ'(x) = u(x - γ(x)) / u'(x - γ(x)) × g(x) / G(x)`.

The book assumes that `γ` is differentiable. -/
theorem equation_4_2 [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) {x d : ℝ}
    (hx : x ∈ openSupport D.ω) (hd : HasDerivAt u d (x - γ x)) (hpos : 0 < d) :
    HasDerivAt γ (u (x - γ x) / d *
      (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1))) x := by
  have hx' := openSupport_subset_closedSupport _ hx
  have hlt := utilityEq_lt hu h hx' hx.1
  have hy : 0 < x - γ x := sub_pos.2 hlt
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx.1) _
  have hinv : Function.invFun u (u (x - γ x)) = x - γ x :=
    Function.leftInverse_invFun hu.strictMono.injective _
  have hnhds : 𝓝[closedSupport D.ω] x = 𝓝 x := nhdsWithin_eq_nhds.2
    (mem_of_superset ((isOpen_openSupport D.ω).mem_nhds hx) (openSupport_subset_closedSupport _))
  have hw := utility_inverse hu hy
  have hU : HasDerivAt (fun z => z - Function.invFun u
      (D.F x ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (z - γ x)))
      (u (x - γ x) / d *
        (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1))) x := by
    have hwd : HasDerivAt (Function.invFun u) d⁻¹
        (D.F x ^ (Fintype.card ι - 1) / D.F x ^ (Fintype.card ι - 1) * u (x - γ x)) := by
      rw [div_self hG.ne', one_mul]
      exact HasDerivAt.of_local_left_inverse hw.2 (by rwa [hinv]) hpos.ne' hw.1
    have h0 : HasDerivAt (fun z => u (z - γ x)) d x := by
      exact (HasDerivAt.comp (h := fun z => z - γ x) x hd
        ((hasDerivAt_id x).sub_const (γ x))).congr_deriv (mul_one d)
    have h1 := (((hasDerivAt_const x (D.F x ^ (Fintype.card ι - 1))).div
      (hasDerivAt_F_pow D (Fintype.card ι - 1) hx) hG.ne').mul h0)
    refine ((hasDerivAt_id x).sub (hwd.comp x h1)).congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  have h1 := utilityEq_lower_bound (ι := ι) (D := D) hu hx.1 hlt
    fun z hz => (equation_4_1 hu h hx' hz).2
  have h2 := utilityEq_upper_bound hu (fun _ hx _ hz => (equation_4_1 hu h hx hz).2) hx' hx.1
  rw [hnhds] at h1 h2
  refine hasDerivAt_of_between (utilityEq_lower_deriv hu hx hlt hd hpos) hU h1 h2 ?_ ?_ <;>
  · rw [div_self hG.ne', one_mul, hinv, sub_sub_cancel]

/-- **p. 38** (Krishna), the first-order condition of (4.1) and its form at `z = x`. The derivative
of the objective `G(z) u(x - γ(z))` at `z ∈ (0, ω)` is `g(z) u(x - γ(z)) - G(z) γ'(z) u'(x - γ(z))`
if `u` is differentiable at the profits involved, and it is zero at `z = x`. -/
theorem utilityEq_first_order [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ)
    {u' : ℝ → ℝ} (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z) :
    (∀ x, ∀ z ∈ openSupport D.ω, 0 < x - γ z →
        HasDerivAt (fun z => D.F z ^ (Fintype.card ι - 1) * u (x - γ z))
          (highestPDF D (Fintype.card ι - 1) z * u (x - γ z) -
            D.F z ^ (Fintype.card ι - 1) * deriv γ z * u' (x - γ z)) z) ∧
      ∀ x ∈ openSupport D.ω, highestPDF D (Fintype.card ι - 1) x * u (x - γ x) -
        D.F x ^ (Fintype.card ι - 1) * deriv γ x * u' (x - γ x) = 0 := by
  have key : ∀ z ∈ openSupport D.ω, HasDerivAt γ (u (z - γ z) / u' (z - γ z) *
      (highestPDF D (Fintype.card ι - 1) z / D.F z ^ (Fintype.card ι - 1))) z := fun z hz => by
    have hy := sub_pos.2 (utilityEq_lt hu h (openSupport_subset_closedSupport _ hz) hz.1)
    exact equation_4_2 hu h hz (hd _ hy) (hpos _ hy)
  refine ⟨fun x z hz hy => ?_, fun x hx => ?_⟩
  · have h1 := (key z hz).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun z => u (x - γ z)) (u' (x - γ z) * -deriv γ z) z :=
      HasDerivAt.comp z (hd _ hy) (h1.const_sub x)
    refine ((hasDerivAt_F_pow D (Fintype.card ι - 1) hz).mul h2).congr_deriv ?_
    ring
  · have hy := sub_pos.2 (utilityEq_lt hu h (openSupport_subset_closedSupport _ hx) hx.1)
    have h3 := (hpos _ hy).ne'
    have hG : D.F x ^ (Fintype.card ι - 1) ≠ 0 := (pow_pos (D.F_pos hx.1) _).ne'
    rw [(key x hx).deriv]
    field_simp
    ring

/-! ### The comparison of two utility functions -/

/-- Concavity and `φ(0) = 0`: `b φ(a) ≤ a φ(b)` for `0 < b ≤ a`. -/
theorem concave_ratio {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) {a b : ℝ}
    (hb : 0 < b) (hab : b ≤ a) : b * φ a ≤ a * φ b := by
  have ha := hb.trans_le hab
  have h := hφ.2 (Set.mem_Ici.2 ha.le) (Set.mem_Ici.2 le_rfl)
    (show 0 ≤ b / a by positivity) (show 0 ≤ 1 - b / a from sub_nonneg.2 ((div_le_one ha).2 hab))
    (by ring)
  simp only [smul_eq_mul, h0, mul_zero, add_zero] at h
  rw [div_mul_cancel₀ _ ha.ne', div_mul_eq_mul_div, div_le_iff₀ ha] at h
  linarith

/-- **p. 39** (Krishna): if `u` is strictly concave with `u(0) = 0`, then `u(y) / u'(y) > y` for
all `y > 0`. -/
theorem claim_4_1_c (hu : IsRiskAverse u) {y d : ℝ} (hy : 0 < y) (hd : HasDerivAt u d y)
    (hpos : 0 < d) : y < u y / d := by
  have := hu.strictConcave.lt_slope_of_hasDerivAt (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy hd
  rw [slope_def_field, hu.isUtility.zero, sub_zero, sub_zero, lt_div_iff₀ hy] at this
  rw [lt_div_iff₀ hpos]
  linarith

/-- An equilibrium with utility `φ ∘ u`, `φ` concave, satisfies the condition that a bidder with
value `z` does not imitate a higher value `x` also for the utility `u`. -/
theorem utilityEq_upward [Nontrivial ι] {φ : ℝ → ℝ} (hu : IsUtility u) (hv : IsUtility v)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) (hvu : ∀ z, 0 ≤ z → v z = φ (u z))
    (h' : IsUtilityEq ι v D γ') {x z : ℝ} (hx : x ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) (hzx : z ≤ x) :
    D.F x ^ (Fintype.card ι - 1) * u (z - γ' x) ≤
      D.F z ^ (Fintype.card ι - 1) * u (z - γ' z) := by
  have hGx := pow_nonneg (D.F_nonneg x) (Fintype.card ι - 1)
  have hGz := pow_nonneg (D.F_nonneg z) (Fintype.card ι - 1)
  have ha : 0 ≤ z - γ' z := sub_nonneg.2 (utilityEq_le_self' hv h' hz)
  have hba : z - γ' x ≤ z - γ' z := by linarith [h'.strictMono.monotoneOn hz hx hzx]
  rcases le_or_gt (z - γ' x) 0 with hb | hb
  · refine (mul_nonpos_of_nonneg_of_nonpos hGx ?_).trans (mul_nonneg hGz (hu.nonneg ha))
    rw [← hu.zero]
    exact hu.strictMono.monotone hb
  · have h1 := (equation_4_1 hv h' hz hx).2
    have hva := hv.pos (hb.trans_le hba)
    have h2 := concave_ratio hφ h0 (hu.pos hb) (hu.strictMono.monotone hba)
    rw [← hvu _ ha, ← hvu _ hb.le] at h2
    refine le_of_mul_le_mul_right ?_ hva
    calc D.F x ^ (Fintype.card ι - 1) * u (z - γ' x) * v (z - γ' z)
        ≤ D.F x ^ (Fintype.card ι - 1) * (u (z - γ' z) * v (z - γ' x)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hGx
      _ = u (z - γ' z) * (D.F x ^ (Fintype.card ι - 1) * v (z - γ' x)) := by ring
      _ ≤ u (z - γ' z) * (D.F z ^ (Fintype.card ι - 1) * v (z - γ' z)) :=
          mul_le_mul_of_nonneg_left h1 (hu.nonneg ha)
      _ = _ := by ring

/-- **Problem 4.2** (Krishna, p. 58), weak form. Let `γ` be an equilibrium with the utility `u` and
`γ'` one with `φ ∘ u`, where `φ` is concave with `φ(0) = 0`. Then `γ ≤ γ'` on `[0, ω]`. The utility
`u` is differentiable with `u' > 0` at positive profits; `φ` need not be differentiable. -/
theorem utilityEq_le [Nontrivial ι] {φ u' : ℝ → ℝ} (hu : IsUtility u) (hv : IsUtility v)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) (hvu : ∀ z, 0 ≤ z → v z = φ (u z))
    (h : IsUtilityEq ι u D γ) (h' : IsUtilityEq ι v D γ') {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    γ x ≤ γ' x := by
  by_contra hlt
  push Not at hlt
  have hsub : Set.Icc 0 x ⊆ closedSupport D.ω := fun t ht => utilityEq_mem_of_le hx ht.1 ht.2
  have hc : ContinuousOn (fun t => γ t - γ' t) (Set.Icc 0 x) :=
    ((utilityEq_continuousOn hu h).sub (utilityEq_continuousOn hv h')).mono hsub
  -- the last point before `x` at which `γ ≤ γ'`
  set P : Set ℝ := Set.Icc 0 x ∩ (fun t => γ t - γ' t) ⁻¹' Set.Iic 0 with hP
  have hPc : IsCompact P :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      Set.inter_subset_left
  have hP0 : (0 : ℝ) ∈ P := ⟨⟨le_rfl, hx.1⟩, by
    simp only [Set.mem_preimage, utilityEq_zero hu h, utilityEq_zero hv h', sub_self, Set.mem_Iic,
      le_rfl]⟩
  obtain ⟨⟨ha0, hax⟩, hda⟩ := hPc.sSup_mem ⟨0, hP0⟩
  have hmax : ∀ t ∈ P, t ≤ sSup P := fun t ht => le_csSup hPc.bddAbove ht
  set a := sSup P
  have hda' : γ a - γ' a ≤ 0 := hda
  have hax' : a < x := lt_of_le_of_ne hax fun e => by rw [e] at hda'; linarith
  have hgt : ∀ t, a < t → t ≤ x → 0 < γ t - γ' t := fun t hat htx => by
    by_contra hn
    exact absurd (hmax t ⟨⟨ha0.trans hat.le, htx⟩, not_lt.1 hn⟩) (not_le.2 hat)
  -- `γ - γ'` is nonincreasing on `(a, x]`
  have hdecr : ∀ b, a < b → b < x → γ x - γ' x ≤ γ b - γ' b := by
    intro b hab hbx
    have hopen : ∀ t ∈ Set.Ico b x, t ∈ openSupport D.ω := fun t ht =>
      ⟨ha0.trans_lt (hab.trans_le ht.1), (EReal.coe_lt_coe_iff.2 ht.2).trans_le hx.2⟩
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun t => γ t - γ' t)
      (f' := fun t => u (t - γ t) / u' (t - γ t) *
          (highestPDF D (Fintype.card ι - 1) t / D.F t ^ (Fintype.card ι - 1)) -
        u (t - γ' t) / u' (t - γ' t) *
          (highestPDF D (Fintype.card ι - 1) t / D.F t ^ (Fintype.card ι - 1)))
      (B := fun _ => γ b - γ' b) (B' := fun _ => 0)
      (hc.mono (Set.Icc_subset_Icc_left (ha0.trans hab.le))) ?_ le_rfl continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) ?_ (Set.right_mem_Icc.2 hbx.le)
    · intro t ht r hr
      have ht' := hopen t ht
      have htc := openSupport_subset_closedSupport _ ht'
      have hy := sub_pos.2 (utilityEq_lt hu h htc ht'.1)
      have hlt' := utilityEq_lt hv h' htc ht'.1
      have hy' := sub_pos.2 hlt'
      have hG : 0 < D.F t ^ (Fintype.card ι - 1) := pow_pos (D.F_pos ht'.1) _
      have hlow := utilityEq_lower_deriv (ι := ι) hu ht' hlt' (hd _ hy') (hpos _ hy')
      -- a lower bound for `γ'` to the right of `t`
      have hbd : ∀ᶠ z in 𝓝[>] t, t - Function.invFun u
          (D.F t ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) * u (t - γ' t)) ≤ γ' z := by
        have := utilityEq_lower_bound (ι := ι) (D := D) (S := Set.Ioi t ∩ closedSupport D.ω)
          (η := γ') hu ht'.1 hlt' fun z hz =>
            utilityEq_upward hu hv hφ h0 hvu h' hz.2 htc (le_of_lt hz.1)
        rwa [Set.inter_comm, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
          (mem_of_superset ((isOpen_openSupport D.ω).mem_nhds ht')
            (openSupport_subset_closedSupport _)))] at this
      have hder := (equation_4_2 hu h ht' (hd _ hy) (hpos _ hy)).sub hlow
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
        (nhdsWithin_mono t (show Set.Ioi t ⊆ {t}ᶜ from fun z hz => ne_of_gt hz))
      refine ((hslope.eventually (gt_mem_nhds hr)).and
        (hbd.and self_mem_nhdsWithin)).frequently.mono ?_
      rintro z ⟨h1, h2, h3⟩
      refine lt_of_le_of_lt ?_ h1
      have hinv : Function.invFun u (u (t - γ' t)) = t - γ' t :=
        Function.leftInverse_invFun hu.strictMono.injective _
      rw [slope_def_field, slope_def_field]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.2 h3).le
      simp only [Pi.sub_apply, div_self hG.ne', one_mul, hinv]
      linarith
    · intro t ht _
      have ht' := hopen t ht
      have htc := openSupport_subset_closedSupport _ ht'
      have hy := sub_pos.2 (utilityEq_lt hu h htc ht'.1)
      have hy' := sub_pos.2 (utilityEq_lt hv h' htc ht'.1)
      have hlt'' := hgt t (hab.trans_le ht.1) ht.2.le
      have hg : 0 < highestPDF D (Fintype.card ι - 1) t / D.F t ^ (Fintype.card ι - 1) := by
        have hN : 0 < Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
        exact div_pos (mul_pos (mul_pos (by exact_mod_cast hN) (pow_pos (D.F_pos ht'.1) _))
          (D.f_pos_of_mem ht')) (pow_pos (D.F_pos ht'.1) _)
      refine sub_neg.2 (mul_lt_mul_of_pos_right ?_ hg)
      rw [div_lt_div_iff₀ (hpos _ hy) (hpos _ hy')]
      have h1 : u (t - γ t) < u (t - γ' t) := hu.strictMono (by linarith)
      have h2 : u' (t - γ' t) ≤ u' (t - γ t) := utility_deriv_anti hu hd hy hy' (by linarith)
      calc u (t - γ t) * u' (t - γ' t) ≤ u (t - γ t) * u' (t - γ t) :=
            mul_le_mul_of_nonneg_left h2 (hu.nonneg hy.le)
        _ < _ := mul_lt_mul_of_pos_right h1 (hpos _ hy)
  -- let `b` tend to `a`
  have hlim : Tendsto (fun t => γ t - γ' t) (𝓝[>] a) (𝓝 (γ a - γ' a)) := by
    have := (hc a ⟨ha0, hax⟩).mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha0))
    rwa [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hax'] at this
  have := ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hax')
    fun b hb => hdecr b hb.1 hb.2)
  linarith

/-- **Problem 4.2** (Krishna, p. 58), strict form. If `φ` is strictly concave, the change from `u`
to `φ ∘ u` raises the equilibrium bid at every `x ∈ (0, ω]`. -/
theorem utilityEq_lt_of_strict [Nontrivial ι] {φ u' : ℝ → ℝ} (hu : IsUtility u) (hv : IsUtility v)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (hφ : StrictConcaveOn ℝ (Set.Ici 0) φ) (h0 : φ 0 = 0) (hvu : ∀ z, 0 ≤ z → v z = φ (u z))
    (h : IsUtilityEq ι u D γ) (h' : IsUtilityEq ι v D γ') {x : ℝ} (hx : x ∈ closedSupport D.ω)
    (hx0 : 0 < x) : γ x < γ' x := by
  refine lt_of_le_of_ne (utilityEq_le hu hv hd hpos hφ.concaveOn h0 hvu h h' hx) fun heq => ?_
  have hsub : Set.Icc 0 x ⊆ closedSupport D.ω := fun t ht => utilityEq_mem_of_le hx ht.1 ht.2
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have hy : 0 < x - γ x := sub_pos.2 (utilityEq_lt hu h hx hx0)
  set A₀ := u (x - γ x) with hA₀
  have hA : 0 < A₀ := hu.pos hy
  have hM : 0 < A₀ / 2 := half_pos hA
  have hG : 0 < D.F x ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hx0) _
  have hu0 := hpos _ hy
  -- limits as `z` rises to `x`
  have hle : 𝓝[<] x ≤ 𝓝[Set.Icc 0 x] x := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hx0]
    exact nhdsWithin_mono _ Set.Ico_subset_Icc_self
  have hid : Tendsto (fun z : ℝ => z) (𝓝[<] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lγ : Tendsto γ (𝓝[<] x) (𝓝 (γ x)) :=
    ((utilityEq_continuousOn hu h x hx).mono hsub).mono_left hle
  have lγ' : Tendsto γ' (𝓝[<] x) (𝓝 (γ x)) := by
    rw [heq]
    exact ((utilityEq_continuousOn hv h' x hx).mono hsub).mono_left hle
  have hucont : ContinuousAt u (x - γ x) := hu.cont.continuousAt (Ici_mem_nhds hy)
  have hvcont : ContinuousAt v (x - γ x) := hv.cont.continuousAt (Ici_mem_nhds hy)
  have hu'cont := utility_deriv_continuousAt hu hd hy
  have lG : Tendsto (fun z => D.F z ^ (Fintype.card ι - 1)) (𝓝[<] x)
      (𝓝 (D.F x ^ (Fintype.card ι - 1))) :=
    ((D.F_continuous.pow _).tendsto x).mono_left nhdsWithin_le_nhds
  have lA : Tendsto (fun z => u (z - γ' z)) (𝓝[<] x) (𝓝 A₀) :=
    hucont.tendsto.comp (hid.sub lγ')
  have lB : Tendsto (fun z => u (z - γ' x)) (𝓝[<] x) (𝓝 A₀) := by
    rw [← heq]; exact hucont.tendsto.comp (hid.sub_const _)
  have lφ : Tendsto (fun z => v (z - γ' z)) (𝓝[<] x) (𝓝 (φ A₀)) := by
    rw [hA₀, ← hvu _ hy.le]; exact hvcont.tendsto.comp (hid.sub lγ')
  have l1 : Tendsto (fun z => u' (x - γ z)) (𝓝[<] x) (𝓝 (u' (x - γ x))) :=
    hu'cont.tendsto.comp (lγ.const_sub x)
  have l2 : Tendsto (fun z => u' (z - γ x)) (𝓝[<] x) (𝓝 (u' (x - γ x))) :=
    hu'cont.tendsto.comp (hid.sub_const _)
  -- the slope of `φ` between `A₀ / 2` and `A`
  have lS : Tendsto (fun z => (v (z - γ' z) - φ (A₀ / 2)) / (u (z - γ' z) - A₀ / 2)) (𝓝[<] x)
      (𝓝 ((φ A₀ - φ (A₀ / 2)) / (A₀ - A₀ / 2))) :=
    (lφ.sub_const _).div (lA.sub_const _) (by linarith)
  have hslope : (φ A₀ - φ (A₀ / 2)) / (A₀ - A₀ / 2) * A₀ < φ A₀ := by
    have h1 := hφ.slope_anti_adjacent (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hA.le) hM
      (half_lt_self hA)
    rw [h0, sub_zero, sub_zero, div_lt_div_iff₀ (by linarith) hM] at h1
    have h2 : A₀ - A₀ / 2 = A₀ / 2 := by ring
    rw [h2, div_mul_eq_mul_div, div_lt_iff₀ hM]
    rw [h2] at h1
    nlinarith
  have key : ∀ᶠ z in 𝓝[<] x, v (z - γ' z) * (D.F z ^ (Fintype.card ι - 1) * u' (x - γ z)) ≤
      D.F x ^ (Fintype.card ι - 1) *
        ((v (z - γ' z) - φ (A₀ / 2)) / (u (z - γ' z) - A₀ / 2)) * u' (z - γ x) * A₀ := by
    filter_upwards [Ioo_mem_nhdsLT hx0, lA.eventually (lt_mem_nhds (half_lt_self hA)),
      lB.eventually (lt_mem_nhds (half_lt_self hA))] with z hz hzA hzB
    have hzc := hsub ⟨hz.1.le, hz.2.le⟩
    have hGz : 0 < D.F z ^ (Fintype.card ι - 1) := pow_pos (D.F_pos hz.1) _
    have hGlt : D.F z ^ (Fintype.card ι - 1) < D.F x ^ (Fintype.card ι - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hzc hx hz.2) (D.F_nonneg z) hN
    have hpA : 0 < z - γ' z := hu.pos_iff.1 (hM.trans hzA)
    have hpB : 0 < z - γ' x := hu.pos_iff.1 (hM.trans hzB)
    have hpB' : 0 < z - γ x := by rwa [heq]
    have hBA : u (z - γ' x) < u (z - γ' z) :=
      hu.strictMono (by linarith [h'.strictMono hzc hx hz.2])
    have hvA := hv.pos hpA
    set s := (v (z - γ' z) - φ (A₀ / 2)) / (u (z - γ' z) - A₀ / 2) with hs
    -- a bidder with value `z` does not imitate `x` in the second equilibrium
    have i1 := (equation_4_1 hv h' hzc hx).2
    -- a bidder with value `x` does not imitate `z` in the first equilibrium
    have i2 := (equation_4_1 hu h hx hzc).2
    have c1 : v (z - γ' z) - v (z - γ' x) ≤ s * (u (z - γ' z) - u (z - γ' x)) := by
      have h1 := hφ.concaveOn.slope_anti_adjacent (Set.mem_Ici.2 hM.le)
        (Set.mem_Ici.2 (hu.pos hpA).le) hzB hBA
      rw [← hvu _ hpA.le, ← hvu _ hpB.le, div_le_div_iff₀ (sub_pos.2 hBA) (sub_pos.2 hzB)] at h1
      rw [hs, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hzA)]
      nlinarith
    have hs0 : 0 ≤ s := by
      by_contra hn
      have h1 := mul_neg_of_neg_of_pos (not_le.1 hn) (sub_pos.2 hBA)
      have h2 := hv.strictMono (show z - γ' x < z - γ' z by
        linarith [h'.strictMono hzc hx hz.2])
      linarith
    have c2 : u (z - γ' z) - u (z - γ' x) ≤ u' (z - γ x) * (γ x - γ z) := by
      have h1 := utility_le_tangent hu hd hpB' (b := z - γ z)
        (sub_nonneg.2 (utilityEq_le_self' hu h hzc))
      have h2 := utilityEq_le hu hv hd hpos hφ.concaveOn h0 hvu h h' hzc
      have h3 : u (z - γ' z) ≤ u (z - γ z) := hu.strictMono.monotone (by linarith)
      rw [← heq]
      calc u (z - γ' z) - u (z - γ x) ≤ u (z - γ z) - u (z - γ x) := by linarith
        _ ≤ u' (z - γ x) * (z - γ z - (z - γ x)) := h1
        _ = _ := by ring
    have hγlt := h.strictMono hzc hx hz.2
    have hpz : 0 < x - γ z := by linarith
    have c3 : u' (x - γ z) * (γ x - γ z) ≤ u (x - γ z) - A₀ := by
      have h1 := utility_le_tangent hu hd hpz hy.le
      rw [← hA₀] at h1
      linarith
    set g₀ := D.F x ^ (Fintype.card ι - 1)
    set g₁ := D.F z ^ (Fintype.card ι - 1)
    have hu1 := hpos _ hpz
    have hu2 := hpos _ hpB'
    have e1 : (g₀ - g₁) * v (z - γ' z) ≤ g₀ * (s * (u' (z - γ x) * (γ x - γ z))) := by
      have h1 := mul_le_mul_of_nonneg_left (c1.trans (mul_le_mul_of_nonneg_left c2 hs0)) hG.le
      linarith
    have e2 : g₁ * (u' (x - γ z) * (γ x - γ z)) ≤ (g₀ - g₁) * A₀ := by
      have h1 := mul_le_mul_of_nonneg_left c3 hGz.le
      linarith
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 hGlt)
    calc (g₀ - g₁) * (v (z - γ' z) * (g₁ * u' (x - γ z)))
        = (g₀ - g₁) * v (z - γ' z) * (g₁ * u' (x - γ z)) := by ring
      _ ≤ g₀ * (s * (u' (z - γ x) * (γ x - γ z))) * (g₁ * u' (x - γ z)) :=
          mul_le_mul_of_nonneg_right e1 (mul_nonneg hGz.le hu1.le)
      _ = g₀ * s * u' (z - γ x) * (g₁ * (u' (x - γ z) * (γ x - γ z))) := by ring
      _ ≤ g₀ * s * u' (z - γ x) * ((g₀ - g₁) * A₀) :=
          mul_le_mul_of_nonneg_left e2 (mul_nonneg (mul_nonneg hG.le hs0) hu2.le)
      _ = _ := by ring
  have hlim := le_of_tendsto_of_tendsto (lφ.mul (lG.mul l1))
    (((lS.const_mul (D.F x ^ (Fintype.card ι - 1))).mul l2).mul_const A₀) key
  have hP := mul_pos hG hu0
  have := mul_lt_mul_of_pos_right hslope hP
  linarith

/-- **There is at most one increasing symmetric equilibrium** of the first-price auction for a
utility function that is differentiable at positive profits. The book speaks of "the" equilibrium
strategy `γ`. -/
theorem utilityEq_unique [Nontrivial ι] {u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (h : IsUtilityEq ι u D γ) (h' : IsUtilityEq ι u D γ') : Set.EqOn γ γ' (closedSupport D.ω) :=
  fun _ hx => le_antisymm
    (utilityEq_le hu hu hd hpos (concaveOn_id (convex_Ici 0)) rfl (fun _ _ => rfl) h h' hx)
    (utilityEq_le hu hu hd hpos (concaveOn_id (convex_Ici 0)) rfl (fun _ _ => rfl) h' h hx)

/-- The composition of a utility function with an increasing concave `φ`, `φ(0) = 0`, is a utility
function, and it is strictly concave if `φ` is. -/
theorem isUtility_comp {φ : ℝ → ℝ} (hu : IsUtility u) (h0 : φ 0 = 0) (hm : StrictMono φ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) (hc : ContinuousOn φ (Set.Ici 0)) :
    IsUtility (fun z => φ (u z)) ∧
      (StrictConcaveOn ℝ (Set.Ici 0) φ → IsRiskAverse fun z => φ (u z)) := by
  have hmaps : Set.MapsTo u (Set.Ici 0) (Set.Ici 0) := fun z hz => hu.nonneg hz
  have h1 : IsUtility fun z => φ (u z) := by
    refine ⟨by rw [hu.zero, h0], hm.comp hu.strictMono, ⟨convex_Ici 0, ?_⟩, hc.comp hu.cont hmaps⟩
    intro a ha b hb s t hs ht hst
    refine (hφ.2 (hmaps ha) (hmaps hb) hs ht hst).trans (hm.monotone ?_)
    exact hu.concave.2 ha hb hs ht hst
  refine ⟨h1, fun hs => ⟨h1, convex_Ici 0, ?_⟩⟩
  intro a ha b hb hab s t hs' ht hst
  refine (hs.2 (hmaps ha) (hmaps hb) (hu.strictMono.injective.ne hab) hs' ht hst).trans_le
    (hm.monotone ?_)
  exact hu.concave.2 ha hb hs'.le ht.le hst

/-- **Problem 4.2** (Krishna, p. 58). All bidders are risk averse with a utility function `u` that
satisfies `u(0) = 0` and `u' > 0`, and `γ` is the symmetric equilibrium of the first-price auction.
If the utility function changes to `φ(u(z))`, where `φ` is increasing and concave with `φ(0) = 0`,
the equilibrium strategy becomes higher. The bids do not fall at any `x ∈ [0, ω]`, and if `φ` is
strictly concave they are strictly higher at every `x ∈ (0, ω]`. (For a linear `φ` the strategy does
not change.) The number of bidders is arbitrary, and `ω` may be infinite. -/
theorem problem_4_2 [Nontrivial ι] {φ u' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (h0 : φ 0 = 0) (hm : StrictMono φ) (hφ : ConcaveOn ℝ (Set.Ici 0) φ)
    (hc : ContinuousOn φ (Set.Ici 0)) (h : IsUtilityEq ι u D γ)
    (h' : IsUtilityEq ι (fun z => φ (u z)) D γ') :
    (∀ x ∈ closedSupport D.ω, γ x ≤ γ' x) ∧
      (StrictConcaveOn ℝ (Set.Ici 0) φ → ∀ x ∈ closedSupport D.ω, 0 < x → γ x < γ' x) :=
  ⟨fun _ hx => utilityEq_le hu (isUtility_comp hu h0 hm hφ hc).1 hd hpos hφ h0 (fun _ _ => rfl)
      h h' hx,
    fun hs _ hx hx0 => utilityEq_lt_of_strict hu (isUtility_comp hu h0 hm hφ hc).1 hd hpos hs h0
      (fun _ _ => rfl) h h' hx hx0⟩

/-- **Problem 4.2** (Krishna, p. 58): `φ` must be strictly concave for higher bids. The function
`φ(y) = 2y` is increasing and concave with `φ(0) = 0`, and the change from `u` to `φ ∘ u` leaves
every equilibrium strategy unchanged. -/
theorem problem_4_2_linear (hu : IsUtility u) (h : IsUtilityEq ι u D γ) :
    IsUtilityEq ι (fun z => 2 * u z) D γ := by
  have h2 : IsUtility fun z => 2 * u z :=
    ⟨by simp only [hu.zero, mul_zero], fun a b hab => by linarith [hu.strictMono hab],
      hu.concave.smul (by norm_num : (0 : ℝ) ≤ 2), hu.cont.const_mul 2⟩
  refine ⟨fun i x hx b => ?_, h.strictMono, h.nonneg⟩
  have h1 := h.isEq i x hx b
  rw [utilityGame_interim hu h.strictMono.monotoneOn,
    utilityGame_interim hu h.strictMono.monotoneOn] at h1
  rw [utilityGame_interim h2 h.strictMono.monotoneOn,
    utilityGame_interim h2 h.strictMono.monotoneOn]
  linarith

/-! ### Comparison with risk-neutral bidders -/

/-- **p. 39** (Krishna), the conclusion from (4.5) and (4.6): with risk-averse bidders every
increasing symmetric equilibrium `γ` of the first-price auction is above the risk-neutral strategy
`β^I`, at every `x ∈ (0, ω]`. Neither `u` nor `γ` is assumed to be differentiable. -/
theorem riskAverse_bid_gt [Nontrivial ι] (hu : IsRiskAverse u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : firstPriceBid D (Fintype.card ι) x < γ x :=
  utilityEq_lt_of_strict (u' := fun _ => 1) isUtility_id hu.isUtility
    (fun z _ => hasDerivAt_id z) (fun _ _ => one_pos) hu.strictConcave hu.isUtility.zero
    (fun _ _ => rfl) (isUtilityEq_id D) h hx hx0

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of the equilibrium with risk-averse bidders

Krishna, *Auction Theory*, §4.1 (p. 38), supposes that the first-price auction with utility `u` has
an increasing symmetric equilibrium `γ`. This module proves it (`utilityEq_exists`), for every
utility function (`IsUtility`), every value distribution, `ω = ∞` included, and every number
`N ≥ 2` of bidders. So the results of §4.1 about equilibria are not empty.

The differential equation (4.2) is singular at `0`, where `G` vanishes, and is not used. For
finitely many values, bids that make each value indifferent to imitating the next lower one satisfy
all conditions (4.1) (`finite_reports`); this uses only that marginal utility is nonincreasing. The
conditions for all pairs of values are closed conditions on the bid function, so by compactness they
can be satisfied together. The solution is then continuous and strictly increasing, and is an
equilibrium against all bids by `isUtilityEq_of_condition`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {u : ℝ → ℝ}

/-! ### Single crossing -/

/-- An increase of the profit by `d` is worth less at a higher profit. -/
theorem utility_increment (hu : IsUtility u) {a b d : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hd : 0 ≤ d) :
    u (a + d) - u a ≤ u (b + d) - u b := by
  rcases (show b ≤ a + d by linarith).eq_or_lt with h | h
  · have h1 : a = b := by linarith
    rw [h1]
  · have hl : 0 < a + d - b := sub_pos.2 h
    set t := (a - b) / (a + d - b) with ht
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hab) hl.le
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, ht, div_le_one hl]; linarith
    have hmul : t * (a + d - b) = a - b := div_mul_cancel₀ _ hl.ne'
    have h1 := hu.concave.2 (Set.mem_Ici.2 hb) (Set.mem_Ici.2 (show 0 ≤ a + d by linarith))
      ht1 ht0 (by ring)
    have h2 := hu.concave.2 (Set.mem_Ici.2 hb) (Set.mem_Ici.2 (show 0 ≤ a + d by linarith))
      ht0 ht1 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [show (1 - t) * b + t * (a + d) = a by linarith] at h1
    rw [show t * b + (1 - t) * (a + d) = b + d by linarith] at h2
    linarith

/-- If value `s` prefers the higher winning probability `g₂` at the higher bid `c₂`, so does every
higher value. -/
theorem crossing_up (hu : IsUtility u) {g₁ g₂ c₁ c₂ s t : ℝ} (hg0 : 0 ≤ g₁) (hg : g₁ ≤ g₂)
    (hc : c₁ ≤ c₂) (hs : c₂ ≤ s) (hst : s ≤ t) (h : g₁ * u (s - c₁) ≤ g₂ * u (s - c₂)) :
    g₁ * u (t - c₁) ≤ g₂ * u (t - c₂) := by
  have h1 := utility_increment hu (sub_nonneg.2 hs) (show s - c₂ ≤ s - c₁ by linarith)
    (sub_nonneg.2 hst)
  rw [show s - c₁ + (t - s) = t - c₁ by ring, show s - c₂ + (t - s) = t - c₂ by ring] at h1
  have h2 : 0 ≤ u (t - c₂) - u (s - c₂) :=
    sub_nonneg.2 (hu.strictMono.monotone (by linarith))
  have h3 := mul_le_mul_of_nonneg_left h1 hg0
  have h4 := mul_le_mul_of_nonneg_right hg h2
  linarith

/-- If value `t` prefers the lower winning probability `g₁` at the lower bid `c₁`, so does every
lower value that is not below that bid. -/
theorem crossing_down (hu : IsUtility u) {g₁ g₂ c₁ c₂ s t : ℝ} (hg0 : 0 ≤ g₁) (hg : g₁ ≤ g₂)
    (hc : c₁ ≤ c₂) (hs : c₁ ≤ s) (hst : s ≤ t) (h : g₂ * u (t - c₂) ≤ g₁ * u (t - c₁)) :
    g₂ * u (s - c₂) ≤ g₁ * u (s - c₁) := by
  rcases le_or_gt s c₂ with h0 | h0
  · refine (mul_nonpos_of_nonneg_of_nonpos (hg0.trans hg) ?_).trans
      (mul_nonneg hg0 (hu.nonneg (sub_nonneg.2 hs)))
    rw [← hu.zero]
    exact hu.strictMono.monotone (by linarith)
  · have h1 := utility_increment hu (sub_nonneg.2 h0.le) (show s - c₂ ≤ s - c₁ by linarith)
      (sub_nonneg.2 hst)
    rw [show s - c₁ + (t - s) = t - c₁ by ring, show s - c₂ + (t - s) = t - c₂ by ring] at h1
    have h2 : 0 ≤ u (t - c₂) - u (s - c₂) :=
      sub_nonneg.2 (hu.strictMono.monotone (by linarith))
    have h3 := mul_le_mul_of_nonneg_left h1 hg0
    have h4 := mul_le_mul_of_nonneg_right hg h2
    linarith

/-! ### Finitely many values -/

/-- For finitely many values there are bids, between `0` and the value and nondecreasing, such that
each value is its own best report in (4.1). `P` is any nonnegative nondecreasing winning
probability. -/
theorem finite_reports (hu : IsUtility u) {P : ℝ → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP : Monotone P)
    (S : Finset ℝ) : (∀ x ∈ S, 0 ≤ x) → ∃ c : ℝ → ℝ, (∀ x ∈ S, 0 ≤ c x ∧ c x ≤ x) ∧
      (∀ x ∈ S, ∀ z ∈ S, z ≤ x → c z ≤ c x) ∧
      ∀ x ∈ S, ∀ z ∈ S, P z * u (x - c z) ≤ P x * u (x - c x) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact fun _ => ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert a S hmax ih =>
    intro hS
    obtain ⟨c, h1, h2, h3⟩ := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have ha0 : 0 ≤ a := hS a (Finset.mem_insert_self a S)
    have hne : ∀ x ∈ S, x ≠ a := fun x hx => (hmax x hx).ne
    rcases S.eq_empty_or_nonempty with rfl | hne'
    · exact ⟨fun _ => 0, by simpa using ha0, by simp, by simp⟩
    -- the previous value, and the bid of `a` that makes `a` indifferent
    obtain ⟨p, hp, hpmax⟩ := S.exists_max_image id hne'
    have hpa := hmax p hp
    have hcp := h1 p hp
    have hcont : ContinuousOn (fun t => P a * u (a - t)) (Set.Icc (c p) a) :=
      continuousOn_const.mul (hu.cont.comp (by fun_prop) fun t ht => sub_nonneg.2 ht.2)
    have hiv := intermediate_value_Icc' (hcp.2.trans hpa.le) hcont
    obtain ⟨e, he, hea⟩ := hiv (show P p * u (a - c p) ∈ _ from by
      refine ⟨?_, mul_le_mul_of_nonneg_right (hP hpa.le) (hu.nonneg (by linarith [hcp.2]))⟩
      simp only [sub_self, hu.zero, mul_zero]
      exact mul_nonneg (hP0 p) (hu.nonneg (by linarith [hcp.2])))
    simp only at hea
    refine ⟨Function.update c a e, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [Function.update_self]
        exact ⟨hcp.1.trans he.1, he.2⟩
      · rw [Function.update_of_ne (hne x hx)]
        exact h1 x hx
    · intro x hx z hz hzx
      rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hz with hz | hz
      · rw [hx, hz]
      · rw [hx, Function.update_self, Function.update_of_ne (hne z hz)]
        exact (h2 p hp z hz (hpmax z hz)).trans he.1
      · rw [hz] at hzx
        exact absurd (hmax x hx) (not_lt.2 hzx)
      · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne z hz)]
        exact h2 x hx z hz hzx
    · intro x hx z hz
      rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hz with hz | hz
      · rw [hx, hz]
      · rw [hx, Function.update_self, Function.update_of_ne (hne z hz), hea]
        exact crossing_up hu (hP0 z) (hP (hpmax z hz)) (h2 p hp z hz (hpmax z hz)) hcp.2 hpa.le
          (h3 p hp z hz)
      · rw [hz, Function.update_self, Function.update_of_ne (hne x hx)]
        rcases le_total (c p) x with hcx | hcx
        · exact (crossing_down hu (hP0 p) (hP hpa.le) he.1 hcx (hmax x hx).le hea.le).trans
            (h3 x hx p hp)
        · refine (mul_nonpos_of_nonneg_of_nonpos (hP0 a) ?_).trans
            (mul_nonneg (hP0 x) (hu.nonneg (sub_nonneg.2 (h1 x hx).2)))
          rw [← hu.zero]
          exact hu.strictMono.monotone (by linarith [he.1])
      · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne z hz)]
        exact h3 x hx z hz

/-! ### All values -/

/-- There is a nondecreasing bid function with `0 ≤ γ(x) ≤ x` for which every value in a set `V` of
nonnegative numbers is its own best report in (4.1). -/
theorem exists_reports (hu : IsUtility u) {P : ℝ → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP : Monotone P)
    {V : Set ℝ} (hV : ∀ x ∈ V, 0 ≤ x) : ∃ c : ℝ → ℝ, (∀ x ∈ V, 0 ≤ c x ∧ c x ≤ x) ∧
      MonotoneOn c V ∧ ∀ x ∈ V, ∀ z ∈ V, P z * u (x - c z) ≤ P x * u (x - c x) := by
  classical
  -- utility with losses replaced by `0` is continuous
  have hucont : Continuous fun t => u (max t 0) :=
    hu.cont.comp_continuous (by fun_prop) fun t => le_max_right t 0
  set K : Set (ℝ → ℝ) := Set.pi Set.univ fun x => Set.Icc 0 (max x 0) with hK
  set T : V × V → Set (ℝ → ℝ) := fun p => {c | ((p.2 : ℝ) ≤ p.1 → c p.2 ≤ c p.1) ∧
    P p.2 * u (max (p.1 - c p.2) 0) ≤ P p.1 * u (max (p.1 - c p.1) 0)} with hT
  have hKc : IsCompact K := isCompact_univ_pi fun x => isCompact_Icc
  have hTc : ∀ p, IsClosed (T p) := fun p => by
    refine IsClosed.inter ?_ ?_
    · by_cases hp : (p.2 : ℝ) ≤ p.1
      · simp only [hp, forall_const]
        exact isClosed_le (continuous_apply _) (continuous_apply _)
      · simp only [hp, IsEmpty.forall_iff]
        exact isClosed_univ
    · exact isClosed_le
        (continuous_const.mul (hucont.comp (continuous_const.sub (continuous_apply _))))
        (continuous_const.mul (hucont.comp (continuous_const.sub (continuous_apply _))))
  obtain ⟨c, hcK, hcT⟩ := hKc.inter_iInter_nonempty T hTc fun s => by
    set S : Finset ℝ := s.image (fun p => (p.1 : ℝ)) ∪ s.image (fun p => (p.2 : ℝ)) with hS
    have hSV : ∀ x ∈ S, x ∈ V := fun x hx => by
      rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      · exact p.1.2
      · exact p.2.2
    obtain ⟨c, h1, h2, h3⟩ := finite_reports hu hP0 hP S fun x hx => hV x (hSV x hx)
    refine ⟨fun x => if x ∈ S then c x else 0, ?_, ?_⟩
    · intro x _
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte]
        exact ⟨(h1 x hx).1, (h1 x hx).2.trans (le_max_left _ _)⟩
      · simp only [hx, ↓reduceIte]
        exact ⟨le_rfl, le_max_right _ _⟩
    · simp only [Set.mem_iInter]
      intro p hp
      have m1 : (p.1 : ℝ) ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      have m2 : (p.2 : ℝ) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p : V × V => (p.2 : ℝ)) hp)
      simp only [hT, Set.mem_ofPred_eq, m1, m2, ↓reduceIte]
      refine ⟨h2 _ m1 _ m2, ?_⟩
      have hx := sub_nonneg.2 (h1 _ m1).2
      rw [max_eq_left hx]
      rcases le_total 0 ((p.1 : ℝ) - c p.2) with h | h
      · rw [max_eq_left h]
        exact h3 _ m1 _ m2
      · rw [max_eq_right h, hu.zero, mul_zero]
        exact mul_nonneg (hP0 _) (hu.nonneg hx)
  rw [Set.mem_iInter] at hcT
  have hb : ∀ x ∈ V, 0 ≤ c x ∧ c x ≤ x := fun x hx => by
    have : c x ∈ Set.Icc 0 (max x 0) := hcK x (Set.mem_univ x)
    rwa [max_eq_left (hV x hx)] at this
  refine ⟨c, hb, fun z hz x hx hzx => (hcT (⟨x, hx⟩, ⟨z, hz⟩)).1 hzx, fun x hx z hz => ?_⟩
  have h := (hcT (⟨x, hx⟩, ⟨z, hz⟩)).2
  simp only at h
  rw [max_eq_left (sub_nonneg.2 (hb x hx).2)] at h
  exact (mul_le_mul_of_nonneg_left (hu.strictMono.monotone (le_max_left _ _)) (hP0 z)).trans h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Existence.** For every utility function `u` and every distribution of the values, the
first-price auction with `N ≥ 2` bidders has a strictly increasing symmetric equilibrium. The book
(p. 38) supposes this. -/
theorem utilityEq_exists [Nontrivial ι] (hu : IsUtility u) (D : ValueDist) :
    ∃ γ, IsUtilityEq ι u D γ := by
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  obtain ⟨γ, hb, hmono, hic⟩ := exists_reports hu
    (P := fun y => D.F y ^ (Fintype.card ι - 1)) (fun x => pow_nonneg (D.F_nonneg x) _)
    (F_pow_mono D _) (V := closedSupport D.ω) fun x hx => hx.1
  have h00 := hb 0 (utilityEq_mem_zero D)
  have hzero : γ 0 = 0 := le_antisymm h00.2 h00.1
  have hstep : ∀ z ∈ closedSupport D.ω, ∀ x ∈ closedSupport D.ω, 0 < z → z < x → γ z ≠ γ x := by
    intro z hz x hx hz0 hzx heq
    have h1 := hic z hz x hx
    have h2 := hu.pos (sub_pos.2 (condition_lt hu hic hz hz0))
    have h3 : D.F z ^ (Fintype.card ι - 1) < D.F x ^ (Fintype.card ι - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hz hx hzx) (D.F_nonneg z) hN
    rw [← heq] at h1
    exact absurd (mul_lt_mul_of_pos_right h3 h2) (not_lt.2 h1)
  have hstrict : StrictMonoOn γ (closedSupport D.ω) := by
    intro z hz x hx hzx
    refine lt_of_le_of_ne (hmono hz hx hzx.le) fun heq => ?_
    rcases hz.1.eq_or_lt with h0 | h0
    · -- `γ` would vanish on `[0, x]`
      rw [← h0, hzero] at heq
      have hx0 : 0 < x := by rw [h0]; exact hzx
      have hm : x / 2 ∈ closedSupport D.ω := utilityEq_mem_of_le hx (by linarith) (by linarith)
      refine hstep (x / 2) hm x hx (by linarith) (by linarith) ?_
      have := hmono hm hx (by linarith)
      exact le_antisymm this (heq ▸ (hb _ hm).1)
    · exact hstep z hz x hx h0 hzx heq
  exact ⟨γ, isUtilityEq_of_condition hu hstrict hzero
    (condition_continuousOn hu hic (fun x hx => (hb x hx).1) hzero) hic⟩

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Risk aversion and revenue

Krishna, *Auction Theory*, §4.1 (pp. 38-39): the chain (4.2)-(4.6) of the book, and Proposition 4.1.

* `equation_4_3`, `equation_4_4`, `equation_4_5`, `equation_4_6`, `claim_4_1_d`: the steps from the
  differential equation to `γ > β`. In the book (4.5) and (4.6) are said to imply `γ(x) > β(x)`; the
  proof here is `utilityEq_lt_of_strict`, which also covers `x = ω`.
* `lintegral_revenue_lt`: higher bids give a higher expected revenue.
* `proposition_4_1`: with risk-averse bidders the first-price auction has a greater expected revenue
  than the second-price auction. `proposition_4_1_lintegral` is the version in `[0, ∞]`, which needs
  only that the expected second-highest value is finite.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ℝ → ℝ} {D : ValueDist} {γ : ℝ → ℝ}

/-! ### The equations (4.3)-(4.6) -/

omit [DecidableEq ι] in
/-- **(4.3)** (Krishna, p. 39): with risk neutrality (4.2) becomes
`β'(x) = (x - β(x)) × g(x) / G(x)`. -/
theorem equation_4_3 [Nontrivial ι] (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (firstPriceBid D (Fintype.card ι))
      ((x - firstPriceBid D (Fintype.card ι) x) *
        (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1))) x := by
  classical
  have := equation_4_2 isUtility_id (isUtilityEq_id (ι := ι) D) hx (hasDerivAt_id _) one_pos
  rwa [div_one] at this

omit [DecidableEq ι] in
theorem hazard_pos [Nontrivial ι] (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    0 < highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1) := by
  have hN : 0 < Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  exact div_pos (mul_pos (mul_pos (by exact_mod_cast hN) (pow_pos (D.F_pos hx.1) _))
    (D.f_pos_of_mem hx)) (pow_pos (D.F_pos hx.1) _)

/-- **(4.4)** (Krishna, p. 39): with a strictly concave `u`,
`γ'(x) = u(x - γ(x)) / u'(x - γ(x)) × g(x) / G(x) > (x - γ(x)) × g(x) / G(x)`. -/
theorem equation_4_4 [Nontrivial ι] (hu : IsRiskAverse u) (h : IsUtilityEq ι u D γ) {x d : ℝ}
    (hx : x ∈ openSupport D.ω) (hd : HasDerivAt u d (x - γ x)) (hpos : 0 < d) :
    deriv γ x = u (x - γ x) / d *
        (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1)) ∧
      (x - γ x) * (highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1)) <
        deriv γ x := by
  have h1 := (equation_4_2 hu.isUtility h hx hd hpos).deriv
  have hy := sub_pos.2 (utilityEq_lt hu.isUtility h (openSupport_subset_closedSupport _ hx) hx.1)
  exact ⟨h1, h1 ▸ mul_lt_mul_of_pos_right (claim_4_1_c hu hy hd hpos) (hazard_pos D hx)⟩

/-- **(4.5)** (Krishna, p. 39): `β(x) > γ(x)` implies that `β'(x) < γ'(x)`. The implication holds
for `β(x) ≥ γ(x)` too. (By `claim_4_1_d` the hypothesis is never satisfied.) -/
theorem equation_4_5 [Nontrivial ι] (hu : IsRiskAverse u) (h : IsUtilityEq ι u D γ) {x d : ℝ}
    (hx : x ∈ openSupport D.ω) (hd : HasDerivAt u d (x - γ x)) (hpos : 0 < d)
    (hβ : γ x ≤ firstPriceBid D (Fintype.card ι) x) :
    deriv (firstPriceBid D (Fintype.card ι)) x < deriv γ x := by
  rw [(equation_4_3 D hx).deriv]
  refine lt_of_le_of_lt ?_ (equation_4_4 hu h hx hd hpos).2
  exact mul_le_mul_of_nonneg_right (by linarith) (hazard_pos D hx).le

/-- **(4.6)** (Krishna, p. 39): `β(0) = γ(0) = 0`. -/
theorem equation_4_6 [Nontrivial ι] (hu : IsUtility u) (h : IsUtilityEq ι u D γ) :
    firstPriceBid D (Fintype.card ι) 0 = 0 ∧ γ 0 = 0 :=
  ⟨utilityEq_zero isUtility_id (isUtilityEq_id D), utilityEq_zero hu h⟩

/-- **p. 39** (Krishna): "for all `x > 0`, `γ(x) > β(x)`". This holds at `x = ω` too. -/
theorem claim_4_1_d [Nontrivial ι] (hu : IsRiskAverse u) (h : IsUtilityEq ι u D γ) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (hx0 : 0 < x) : firstPriceBid D (Fintype.card ι) x < γ x :=
  riskAverse_bid_gt hu h hx hx0

/-! ### Higher bids give a higher revenue -/

omit [DecidableEq ι] in
/-- The expected revenue of a first-price auction as an integral in `[0, ∞]`. -/
theorem expRevenue_firstPrice_toReal [Nontrivial ι] {η : ℝ → ℝ}
    (hmo : MonotoneOn η (closedSupport D.ω)) (hnn : ∀ x ∈ closedSupport D.ω, 0 ≤ η x) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => η) =
      (∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt fun j => η (y j))
        ∂(Measure.pi fun _ : ι => D.law)).toReal := by
  refine integral_eq_lintegral_of_nonneg_ae ?_
    ((firstPrice_isMeasurable 0).revenueAt.comp_aemeasurable
      (aemeasurable_strategy (aemeasurable_of_monotoneOn hmo))).aestronglyMeasurable
  filter_upwards [ae_values_mem D] with y hy
  have hc := fun j => hnn _ (openSupport_subset_closedSupport _ (hy j))
  change 0 ≤ (firstPrice ι 0).revenueAt fun j => η (y j)
  rw [firstPrice_revenueAt _ hc]
  exact (hc (Classical.arbitrary ι)).trans (le_orderStat_one (fun j => η (y j)) _)

omit [DecidableEq ι] in
/-- If all bidders with positive values bid more, the expected revenue of the first-price auction
is higher, in `[0, ∞]`, provided that it was finite. -/
theorem lintegral_revenue_lt [Nontrivial ι] {β γ : ℝ → ℝ} (hγ : MonotoneOn γ (closedSupport D.ω))
    (hβ0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x) (hlt : ∀ x ∈ closedSupport D.ω, 0 < x → β x < γ x)
    (hfin : ∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt fun j => β (y j))
      ∂(Measure.pi fun _ : ι => D.law) ≠ ⊤) :
    ∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt fun j => β (y j))
        ∂(Measure.pi fun _ : ι => D.law) <
      ∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt fun j => γ (y j))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine lintegral_strict_mono (IsProbabilityMeasure.ne_zero _)
    ((firstPrice_isMeasurable 0).revenueAt.comp_aemeasurable
      (aemeasurable_strategy (aemeasurable_of_monotoneOn hγ))).ennreal_ofReal hfin ?_
  filter_upwards [ae_values_mem D] with y hy
  have hc := fun j => openSupport_subset_closedSupport _ (hy j)
  rw [firstPrice_revenueAt _ fun j => hβ0 _ (hc j),
    firstPrice_revenueAt _ fun j => (hβ0 _ (hc j)).trans (hlt _ (hc j) (hy j).1).le]
  obtain ⟨i, hi⟩ := exists_orderStat_eq le_rfl Fintype.card_pos fun j => β (y j)
  have h1 : orderStat 1 (fun j => β (y j)) < orderStat 1 fun j => γ (y j) := by
    rw [hi]
    exact (hlt _ (hc i) (hy i).1).trans_le (le_orderStat_one (fun j => γ (y j)) i)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hi ▸ hβ0 _ (hc i))).2 h1

/-- The expected revenue of an equilibrium of the first-price auction is finite if the values have
a finite mean. -/
theorem lintegral_utilityEq_ne_top [Nontrivial ι] (hD : Integrable (fun x => x) D.law)
    (hu : IsUtility u) (h : IsUtilityEq ι u D γ) :
    ∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt fun j => γ (y j))
      ∂(Measure.pi fun _ : ι => D.law) ≠ ⊤ := by
  have := D.isProbabilityMeasure_law
  refine ne_top_of_le_ne_top (integrable_orderStat (ι := ι) hD 1).lintegral_lt_top.ne ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_values_mem D] with y hy
  have hc := fun j => openSupport_subset_closedSupport _ (hy j)
  rw [firstPrice_revenueAt _ fun j => h.nonneg _ (hc j)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨i, hi⟩ := exists_orderStat_eq le_rfl Fintype.card_pos fun j => γ (y j)
  rw [hi]
  exact (utilityEq_lt hu h (hc i) (hy i).1).le.trans (le_orderStat_one y i)

/-- **Problem 4.2** (Krishna, p. 58), consequence: the change from `u` to `φ ∘ u` with a strictly
concave `φ` also raises the expected revenue of the first-price auction. -/
theorem problem_4_2_revenue [Nontrivial ι] {φ u' γ' : ℝ → ℝ} (hu : IsUtility u)
    (hd : ∀ z, 0 < z → HasDerivAt u (u' z) z) (hpos : ∀ z, 0 < z → 0 < u' z)
    (h0 : φ 0 = 0) (hm : StrictMono φ) (hφ : StrictConcaveOn ℝ (Set.Ici 0) φ)
    (hc : ContinuousOn φ (Set.Ici 0)) (h : IsUtilityEq ι u D γ)
    (h' : IsUtilityEq ι (fun z => φ (u z)) D γ') (hD : Integrable (fun x => x) D.law) :
    (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => γ) <
      (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => γ') := by
  have hu2 := (isUtility_comp hu h0 hm hφ.concaveOn hc).1
  rw [expRevenue_firstPrice_toReal h.strictMono.monotoneOn h.nonneg,
    expRevenue_firstPrice_toReal h'.strictMono.monotoneOn h'.nonneg]
  exact (ENNReal.toReal_lt_toReal (lintegral_utilityEq_ne_top hD hu h)
    (lintegral_utilityEq_ne_top hD hu2 h')).2 (lintegral_revenue_lt h'.strictMono.monotoneOn
      h.nonneg ((problem_4_2 hu hd hpos h0 hm hφ.concaveOn hc h h').2 hφ)
      (lintegral_utilityEq_ne_top hD hu h))

/-! ### Proposition 4.1 -/

/-- **Proposition 4.1** (Krishna, p. 38), in `[0, ∞]`. The mean of the values may be infinite; what
is needed is that the expected revenue of the second-price auction is finite. -/
theorem proposition_4_1_lintegral [Nontrivial ι] (hu : IsRiskAverse u) (h : IsUtilityEq ι u D γ)
    (hD : HasFiniteRevenue D (Fintype.card ι)) :
    ∫⁻ y, ENNReal.ofReal ((secondPrice ι 0).revenueAt y) ∂(Measure.pi fun _ : ι => D.law) <
      ∫⁻ y, ENNReal.ofReal ((firstPrice ι 0).revenueAt fun j => γ (y j))
        ∂(Measure.pi fun _ : ι => D.law) := by
  obtain ⟨h1, h2⟩ := proposition_2_3_lintegral (ι := ι) D
  have hfin := ((hasFiniteRevenue_iff D (N := Fintype.card ι) Fintype.one_lt_card).1
    hD).lintegral_lt_top.ne
  rw [h2, ← h1]
  exact lintegral_revenue_lt h.strictMono.monotoneOn
    (fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x)
    (fun x hx hx0 => claim_4_1_d hu h hx hx0) (h1 ▸ hfin)

/-- **Proposition 4.1** (Krishna, p. 38). Suppose that `N ≥ 2` bidders have independent values from
`D`, with a finite mean, and are risk averse with the same utility function `u`.

* In the second-price auction it is a dominant strategy to bid one's value.
* The first-price auction has an increasing symmetric equilibrium `γ`.
* For each such equilibrium the expected revenue of the first-price auction is greater than that of
  the second-price auction.

Neither `u` nor `γ` is assumed to be differentiable, and `γ(0) = 0` is not assumed. -/
theorem proposition_4_1 [Nontrivial ι] (hu : IsRiskAverse u) (D : ValueDist)
    (hD : Integrable (fun x => x) D.law) :
    (∀ S : SignalStructure fun _ : ι => closedSupport D.ω,
        (secondPriceUtilityGame u S).IsDominantEq fun _ x => ⟨x, x.2.1⟩) ∧
      (∃ γ, IsUtilityEq ι u D γ) ∧
      ∀ γ, IsUtilityEq ι u D γ →
        (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ y => y) <
          (firstPrice ι 0).expRevenue (fun _ => D.law) (fun _ => γ) := by
  refine ⟨fun S => claim_4_1_a hu.isUtility.zero hu.isUtility.strictMono (fun x hx => hx.1) S,
    utilityEq_exists hu.isUtility D, fun γ h => ?_⟩
  rw [expRevenue_firstPrice_toReal h.strictMono.monotoneOn h.nonneg,
    ← (proposition_2_3 (ι := ι) D).1,
    expRevenue_firstPrice_toReal ((firstPriceBid_monotone D Fintype.one_lt_card).monotoneOn _)
      fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x]
  have h1 := lintegral_utilityEq_ne_top hD isUtility_id (isUtilityEq_id (ι := ι) D)
  exact (ENNReal.toReal_lt_toReal h1 (lintegral_utilityEq_ne_top hD hu.isUtility h)).2
    (lintegral_revenue_lt h.strictMono.monotoneOn
      (fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x)
      (fun x hx hx0 => claim_4_1_d hu h hx hx0) h1)

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Constant relative risk aversion

Krishna, *Auction Theory*, Example 4.1 (p. 40) and Problem 4.1 (p. 58).

With `u(z) = z^α`, `0 < α < 1`, the equilibrium of the first-price auction between bidders with
values from `F` is the risk-neutral equilibrium for values from `F_α = F^{1/α}` (`powDist`). The
book treats two bidders; `example_4_1_general` holds for any number `N ≥ 2`, with the same `F_α`.
Problem 4.1 is the uniform distribution with `α = 1/2`: the unique increasing symmetric equilibrium
is `γ(x) = 2x/3`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The utility function -/

/-- **Example 4.1** (Krishna, p. 40): the CRRA utility function `u(z) = z^α` for `z ≥ 0`. A loss
`z < 0`, which can occur only out of equilibrium, has utility `z`. -/
noncomputable def crraUtility (α : ℝ) : ℝ → ℝ := lossExtension fun z => z ^ α

theorem crraUtility_of_nonneg (α : ℝ) {z : ℝ} (hz : 0 ≤ z) : crraUtility α z = z ^ α :=
  lossExtension_of_nonneg _ hz

/-- The first two derivatives of the CRRA utility function. -/
theorem crraUtility_deriv (α : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (crraUtility α) (α * z ^ (α - 1)) z ∧
      HasDerivAt (fun z => α * z ^ (α - 1)) (α * ((α - 1) * z ^ (α - 1 - 1))) z := by
  refine ⟨?_, (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul α⟩
  refine (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hz] with t ht
  exact crraUtility_of_nonneg α (le_of_lt ht)

/-- The CRRA utility functions with `0 < α < 1` satisfy the assumptions of §4.1. The marginal
utility at `0` is infinite. -/
theorem isRiskAverse_crra {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : IsRiskAverse (crraUtility α) := by
  have hz : (0 : ℝ) ^ α = 0 := Real.zero_rpow h0.ne'
  refine isRiskAverse_of_deriv (by rw [crraUtility_of_nonneg α le_rfl, hz])
    ((Real.continuous_rpow_const h0.le).continuousOn.congr
      fun z hz => crraUtility_of_nonneg α hz)
    (fun z hz => (crraUtility_deriv α hz).1) (fun z hz => mul_pos h0 (Real.rpow_pos_of_pos hz _))
    (fun z hz => (crraUtility_deriv α hz).2) (fun z hz => ?_) (lossExtension_loss hz)
  exact mul_neg_of_pos_of_neg h0
    (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hz _))

/-- **Example 4.1** (Krishna, p. 40): the coefficient of relative risk aversion `-z u''(z) / u'(z)`
of `u(z) = z^α` is `1 - α`. -/
theorem example_4_1_coefficient {α : ℝ} (h0 : 0 < α) {z : ℝ} (hz : 0 < z) :
    -z * deriv (deriv (crraUtility α)) z / deriv (crraUtility α) z = 1 - α := by
  have h1 : deriv (crraUtility α) =ᶠ[𝓝 z] fun z => α * z ^ (α - 1) := by
    filter_upwards [Ioi_mem_nhds hz] with t ht using (crraUtility_deriv α ht).1.deriv
  rw [h1.deriv_eq, (crraUtility_deriv α hz).2.deriv, h1.eq_of_nhds]
  have h2 := (Real.rpow_pos_of_pos hz (α - 1)).ne'
  rw [Real.rpow_sub_one hz.ne' (α - 1)]
  field_simp
  ring

/-! ### The distribution `F^{1/α}` -/

/-- **p. 40** (Krishna): for `a > 0`, `F^a` is a distribution function with the same support as `F`.
The book takes `a = 1/α`. -/
noncomputable def powDist (D : ValueDist) (a : ℝ) (ha : 0 < a) : ValueDist :=
  ValueDist.ofCDF D.ω D.ω_pos (fun x => D.F x ^ a) (fun x => a * D.F x ^ (a - 1) * D.f x)
    (fun x hx => by
      refine ((D.hasDerivAt_F hx).rpow_const (Or.inl (D.F_pos hx.1).ne')).congr_deriv ?_
      ring)
    (fun x hx => mul_pos (mul_pos ha (Real.rpow_pos_of_pos (D.F_pos hx.1) _)) (D.f_pos_of_mem hx))
    ((continuousOn_const.mul (D.F_continuous.continuousOn.rpow_const
      fun x hx => Or.inl (D.F_pos hx.1).ne')).mul D.f_cont)
    (by
      have := D.F_tendsto_zero.rpow_const (p := a) (Or.inr ha.le)
      rwa [Real.zero_rpow ha.ne'] at this)
    (by
      have := D.F_tendsto_upperEnd.rpow_const (p := a) (Or.inr ha.le)
      rwa [Real.one_rpow] at this)

theorem powDist_ω (D : ValueDist) {a : ℝ} (ha : 0 < a) : (powDist D a ha).ω = D.ω := rfl

theorem powDist_F (D : ValueDist) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (powDist D a ha).F x = D.F x ^ a := by
  rcases le_or_gt x 0 with h | h
  · rw [ValueDist.F_eq_zero _ h, D.F_eq_zero h, Real.zero_rpow ha.ne']
  rcases lt_or_ge (x : EReal) D.ω with h' | h'
  · exact ValueDist.ofCDF_F _ _ _ _ _ ⟨h, h'⟩
  · rw [ValueDist.F_eq_one (powDist D a ha) h', D.F_eq_one h', Real.one_rpow]

theorem powDist_f (D : ValueDist) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    (powDist D a ha).f x = a * D.F x ^ (a - 1) * D.f x :=
  ValueDist.ofCDF_f _ _ _ _ _ hx

/-- **p. 40** (Krishna): `F_α ≤ F`, for `a = 1/α ≥ 1`. -/
theorem powDist_F_le (D : ValueDist) {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    (powDist D a (one_pos.trans_le ha)).F x ≤ D.F x := by
  rw [powDist_F]
  rcases (D.F_nonneg x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]
  · simpa using Real.rpow_le_rpow_of_exponent_ge h (D.F_le_one x) ha

/-- The property of `F_α` that makes the bids higher. The inequality `F_α ≤ F` that the book quotes
is weaker, and is not sufficient for this in general (`dominance_not_higher_bids`): `F_α` has
the higher reverse hazard rate, `f_α / F_α = (1/α) f / F`, and so `F_α(y) / F_α(x) ≤ F(y) / F(x)`
for `y ≤ x`. -/
theorem powDist_reverse_hazard (D : ValueDist) {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    (powDist D a ha).f x / (powDist D a ha).F x = a * (D.f x / D.F x) := by
  have h := D.F_pos hx.1
  have h1 := (Real.rpow_pos_of_pos h a).ne'
  rw [powDist_F, powDist_f D ha hx, Real.rpow_sub_one h.ne']
  field_simp

/-- First-order dominance alone does not raise the bids of the first-price auction: there are values
on `[0, 1]` with a distribution function below that of the uniform distribution, for which the
risk-neutral equilibrium bid of two bidders is lower at some value. So "since `F_α ≤ F`" (p. 40) is
not a complete reason for the higher revenue. -/
theorem dominance_not_higher_bids : ∃ E : ValueDist, E.ω = (uniformDist 1 one_pos).ω ∧
    (∀ x, E.F x ≤ (uniformDist 1 one_pos).F x) ∧
    firstPriceBid E 2 (1 / 4) < firstPriceBid (uniformDist 1 one_pos) 2 (1 / 4) := by
  obtain ⟨h1, -, h2, -⟩ := figure_B_2_strict_hazard
  refine ⟨hazardOnlyDist, h1, h2, ?_⟩
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 4), hazardOnlyDist.F t = 1 - (1 - t) * (1 + t ^ 2 / 2) :=
    fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact ofUnitCDF_F ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hU : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 4), (uniformDist 1 one_pos).F t = t := fun t ht => by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [uniformDist_F one_pos ⟨ht.1, ht.2.trans (by norm_num)⟩, div_one]
  have e1 : ∫ t in (0 : ℝ)..1 / 4, hazardOnlyDist.F t = 179 / 6144 := by
    rw [intervalIntegral.integral_congr hF]
    have : ∀ t : ℝ, 1 - (1 - t) * (1 + t ^ 2 / 2) = t - 1 / 2 * t ^ 2 + 1 / 2 * t ^ 3 :=
      fun t => by ring
    simp only [this]
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, integral_pow]
    norm_num
  have e2 : ∫ t in (0 : ℝ)..1 / 4, (uniformDist 1 one_pos).F t = 1 / 32 := by
    rw [intervalIntegral.integral_congr hU, integral_id]
    norm_num
  rw [firstPriceBid_eq_sub _ le_rfl (by norm_num), firstPriceBid_eq_sub _ le_rfl (by norm_num)]
  simp only [Nat.add_one_sub_one, pow_one]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div, e1, e2,
    hF _ Set.right_mem_uIcc, hU _ Set.right_mem_uIcc]
  norm_num

/-! ### The equilibrium -/

/-- **Example 4.1** (Krishna, p. 40) for any number `N ≥ 2` of bidders. The equilibrium strategy of
the first-price auction with the CRRA utility function `z^α` and values from `F` is the risk-neutral
equilibrium strategy with `N` bidders and values from `F_α = F^{1/α}`. -/
theorem example_4_1_general [Nontrivial ι] (D : ValueDist) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsUtilityEq ι (crraUtility α) D
      (firstPriceBid (powDist D α⁻¹ (inv_pos.2 h0)) (Fintype.card ι)) := by
  set E := powDist D α⁻¹ (inv_pos.2 h0) with hE
  have hu := (isRiskAverse_crra h0 h1).isUtility
  have he := isUtilityEq_id (ι := ι) E
  have hz := utilityEq_zero isUtility_id he
  have hc := utilityEq_continuousOn isUtility_id he
  refine isUtilityEq_of_condition hu he.strictMono hz hc fun x hx z hz => ?_
  have hx' : 0 ≤ x - firstPriceBid E (Fintype.card ι) x :=
    sub_nonneg.2 (utilityEq_le_self' isUtility_id he hx)
  have hF := fun t => pow_nonneg (D.F_nonneg t) (Fintype.card ι - 1)
  have hEF := fun t => pow_nonneg (E.F_nonneg t) (Fintype.card ι - 1)
  have key : ∀ t, (E.F t ^ (Fintype.card ι - 1)) ^ α = D.F t ^ (Fintype.card ι - 1) := fun t => by
    rw [hE, powDist_F, Real.rpow_pow_comm (D.F_nonneg t), Real.rpow_inv_rpow (hF t) h0.ne']
  rcases le_or_gt 0 (x - firstPriceBid E (Fintype.card ι) z) with h | h
  · rw [crraUtility_of_nonneg α h, crraUtility_of_nonneg α hx', ← key, ← key,
      ← Real.mul_rpow (hEF z) h, ← Real.mul_rpow (hEF x) hx']
    exact Real.rpow_le_rpow (mul_nonneg (hEF z) h) (equation_4_1 isUtility_id he hx hz).2 h0.le
  · exact (mul_nonpos_of_nonneg_of_nonpos (hF z) (hu.neg h).le).trans
      (mul_nonneg (hF x) (hu.nonneg hx'))

/-- **Example 4.1** (Krishna, p. 40), the equilibrium with two bidders. Let `F_α = F^{1/α}` and
`f_α = F_α'`. The strategy `γ(x) = 1/F_α(x) ∫₀ˣ y f_α(y) dy` is an equilibrium of the first-price
auction between two CRRA bidders with values from `F`, and of the one between two risk-neutral
bidders with values from `F_α`. It is the only increasing symmetric equilibrium of either
auction. -/
theorem example_4_1 (D : ValueDist) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {E : ValueDist}
    (hE : E = powDist D α⁻¹ (inv_pos.2 h0)) :
    IsUtilityEq (Fin 2) (crraUtility α) D
        (fun x => 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y) ∧
      IsUtilityEq (Fin 2) (fun z => z) E (fun x => 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y) ∧
      ∀ γ, IsUtilityEq (Fin 2) (crraUtility α) D γ ∨ IsUtilityEq (Fin 2) (fun z => z) E γ →
        ∀ x ∈ closedSupport D.ω, γ x = 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y := by
  have hu := (isRiskAverse_crra h0 h1).isUtility
  have hb : firstPriceBid E (Fintype.card (Fin 2)) =
      fun x => 1 / E.F x * ∫ y in (0 : ℝ)..x, y * E.f y := by
    funext x
    rw [Fintype.card_fin, firstPriceBid_eq_integral E le_rfl]
    simp [highestPDF]
  have e1 : IsUtilityEq (Fin 2) (crraUtility α) D (firstPriceBid E (Fintype.card (Fin 2))) := by
    rw [hE]; exact example_4_1_general D h0 h1
  have e2 := isUtilityEq_id (ι := Fin 2) E
  rw [hb] at e1 e2
  refine ⟨e1, e2, fun γ hγ x hx => ?_⟩
  rcases hγ with hγ | hγ
  · exact utilityEq_unique hu (fun z hz => (crraUtility_deriv α hz).1)
      (fun z hz => mul_pos h0 (Real.rpow_pos_of_pos hz _)) hγ e1 hx
  · refine utilityEq_unique (u' := fun _ => 1) isUtility_id (fun z _ => hasDerivAt_id z)
      (fun _ _ => one_pos) hγ e2 (show x ∈ closedSupport E.ω from ?_)
    rw [hE]; exact hx

/-- **Example 4.1** (Krishna, p. 40): for `u(z) = z^α` and two bidders, (4.2) becomes
`γ'(x) F(x) + (1/α) γ(x) f(x) = (1/α) x f(x)`, with the boundary condition `γ(0) = 0`. -/
theorem example_4_1_equation (D : ValueDist) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {γ : ℝ → ℝ}
    (h : IsUtilityEq (Fin 2) (crraUtility α) D γ) :
    γ 0 = 0 ∧ ∀ x ∈ openSupport D.ω, DifferentiableAt ℝ γ x ∧
      deriv γ x * D.F x + 1 / α * γ x * D.f x = 1 / α * x * D.f x := by
  have hu := (isRiskAverse_crra h0 h1).isUtility
  refine ⟨utilityEq_zero hu h, fun x hx => ?_⟩
  have hy := sub_pos.2 (utilityEq_lt hu h (openSupport_subset_closedSupport _ hx) hx.1)
  have hp := Real.rpow_pos_of_pos hy α
  have hd := equation_4_2 hu h hx (crraUtility_deriv α hy).1
    (mul_pos h0 (Real.rpow_pos_of_pos hy _))
  refine ⟨hd.differentiableAt, ?_⟩
  have hF := (D.F_pos hx.1).ne'
  rw [hd.deriv, crraUtility_of_nonneg α hy.le, Real.rpow_sub_one hy.ne']
  simp only [highestPDF, Fintype.card_fin, Nat.add_one_sub_one, Nat.cast_one, tsub_self, pow_zero,
    pow_one, mul_one, one_mul]
  have hy' := hy.ne'
  field_simp
  ring

/-- **Example 4.1** (Krishna, p. 40), the conclusion on revenue: with two CRRA bidders the expected
revenue in the first-price auction is greater than with risk-neutral bidders, and the expected
revenue in the second-price auction, which is the same for all utility functions, equals the
latter. -/
theorem example_4_1_revenue (D : ValueDist) (hD : Integrable (fun x => x) D.law) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {γ : ℝ → ℝ} (h : IsUtilityEq (Fin 2) (crraUtility α) D γ) :
    (firstPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D 2) <
        (firstPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ => γ) ∧
      (secondPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ y => y) =
        (firstPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ => firstPriceBid D 2) := by
  have h2 := (proposition_2_3 (ι := Fin 2) D).1
  rw [Fintype.card_fin] at h2
  rw [h2]
  exact ⟨(proposition_4_1 (isRiskAverse_crra h0 h1) D hD).2.2 γ h, rfl⟩

/-! ### Problem 4.1 -/

/-- **Problem 4.1** (Krishna, p. 58). Two bidders have values from the uniform distribution on
`[0, 1]` and the utility function `u(z) = √z`. The strategy `γ(x) = 2x/3` is a symmetric equilibrium
of the first-price auction, and it is the only increasing one. -/
theorem problem_4_1 : IsUtilityEq (Fin 2) (lossExtension Real.sqrt) (uniformDist 1 one_pos)
      (fun x => 2 / 3 * x) ∧
    ∀ γ, IsUtilityEq (Fin 2) (lossExtension Real.sqrt) (uniformDist 1 one_pos) γ →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, γ x = 2 / 3 * x := by
  have hs : lossExtension Real.sqrt = crraUtility (1 / 2) := by
    rw [crraUtility]; congr 1; funext z; exact Real.sqrt_eq_rpow z
  have hr := isRiskAverse_crra (α := 1 / 2) (by norm_num) (by norm_num)
  have hS : closedSupport (uniformDist 1 one_pos).ω = Set.Icc (0 : ℝ) 1 := closedSupport_coe 1
  have e : IsUtilityEq (Fin 2) (lossExtension Real.sqrt) (uniformDist 1 one_pos)
      (fun x => 2 / 3 * x) := by
    have hu : IsUtility (lossExtension Real.sqrt) := hs ▸ hr.isUtility
    refine isUtilityEq_of_condition hu (fun a _ b _ hab => by linarith) (mul_zero _)
      (by fun_prop) fun x hx z hz => ?_
    rw [hS] at hx hz
    rw [uniformDist_F one_pos hx, uniformDist_F one_pos hz, Fintype.card_fin]
    simp only [Nat.add_one_sub_one, pow_one, div_one]
    rw [lossExtension_of_nonneg _ (show 0 ≤ x - 2 / 3 * x by linarith [hx.1])]
    rcases le_or_gt 0 (x - 2 / 3 * z) with h | h
    · rw [lossExtension_of_nonneg _ h]
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hx.1 (Real.sqrt_nonneg _)) |>.2
      rw [mul_pow, mul_pow, Real.sq_sqrt h, Real.sq_sqrt (by linarith [hx.1])]
      nlinarith [mul_nonneg (sq_nonneg (x - z)) (show 0 ≤ x + 2 * z by linarith [hx.1, hz.1])]
    · exact (mul_nonpos_of_nonneg_of_nonpos hz.1 (hu.neg h).le).trans
        (mul_nonneg hx.1 (Real.sqrt_nonneg _))
  refine ⟨e, fun γ hγ x hx => ?_⟩
  rw [hs] at e hγ
  exact utilityEq_unique hr.isUtility (fun z hz => (crraUtility_deriv _ hz).1)
    (fun z hz => mul_pos (by norm_num) (Real.rpow_pos_of_pos hz _)) hγ e (hS.symm ▸ hx)

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Constant absolute risk aversion

Krishna, *Auction Theory*, Example 4.2 (pp. 40-41).

With `u(z) = 1 - e^{-αz}` the bidder who wins the second-price auction with the bid `z` faces the
price gamble `Y₁` given `Y₁ < z`. The sure price `ρ` that he regards as equivalent, equation (4.7),
does not depend on his value (`equation_4_7`). The strategy `ρ` is the equilibrium of the
first-price auction (`example_4_2`), and the equilibrium expected utilities in the two auctions are
equal (`example_4_2_utility`).

The book calls `ρ` a risk premium. It is the certainty equivalent of the price; the risk premium in
the usual sense is `ρ(z) - E[Y₁ | Y₁ < z]`, which is positive (`example_4_2_premium`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

/-! ### The utility function -/

/-- **Example 4.2** (Krishna, p. 40): the CARA utility function `u(z) = 1 - e^{-αz}`. -/
noncomputable def caraUtility (α z : ℝ) : ℝ := 1 - Real.exp (-α * z)

theorem caraUtility_deriv (α z : ℝ) :
    HasDerivAt (caraUtility α) (α * Real.exp (-α * z)) z ∧
      HasDerivAt (fun z => α * Real.exp (-α * z)) (-(α ^ 2 * Real.exp (-α * z))) z := by
  have h : HasDerivAt (fun z => Real.exp (-α * z)) (Real.exp (-α * z) * (-α * 1)) z :=
    ((hasDerivAt_id z).const_mul (-α)).exp
  exact ⟨(h.const_sub 1).congr_deriv (by ring), (h.const_mul α).congr_deriv (by ring)⟩

theorem caraUtility_continuous (α : ℝ) : Continuous (caraUtility α) := by
  unfold caraUtility; fun_prop

theorem caraUtility_strictMono {α : ℝ} (h : 0 < α) : StrictMono (caraUtility α) := fun a b hab =>
  sub_lt_sub_left (Real.exp_lt_exp.2 (by nlinarith)) 1

/-- The CARA utility functions satisfy the assumptions of §4.1. -/
theorem isRiskAverse_cara {α : ℝ} (h : 0 < α) : IsRiskAverse (caraUtility α) :=
  isRiskAverse_of_deriv (by simp [caraUtility]) (caraUtility_continuous α).continuousOn
    (fun z _ => (caraUtility_deriv α z).1) (fun z _ => mul_pos h (Real.exp_pos _))
    (fun z _ => (caraUtility_deriv α z).2)
    (fun z _ => neg_neg_of_pos (mul_pos (pow_pos h 2) (Real.exp_pos _)))
    ((caraUtility_strictMono h).strictMonoOn _)

/-- **Example 4.2** (Krishna, p. 40): `α` is the coefficient of absolute risk aversion
`-u''(z) / u'(z)`. -/
theorem example_4_2_coefficient {α : ℝ} (h : 0 < α) (z : ℝ) :
    -deriv (deriv (caraUtility α)) z / deriv (caraUtility α) z = α := by
  have h1 : deriv (caraUtility α) = fun z => α * Real.exp (-α * z) :=
    funext fun z => (caraUtility_deriv α z).1.deriv
  rw [h1, (caraUtility_deriv α z).2.deriv]
  have := (Real.exp_pos (-α * z)).ne'
  field_simp

theorem caraUtility_sub (α x y : ℝ) :
    caraUtility α (x - y) = 1 - Real.exp (-α * x) * Real.exp (α * y) := by
  rw [caraUtility, ← Real.exp_add]; congr 2; ring

/-! ### The price gamble -/

/-- The sure price that a CARA bidder regards as equivalent to the price gamble `Y` given `Y < z`,
where `Y` has the distribution `H`: `ρ(z) = (1/α) log E[e^{αY} | Y < z]`. -/
noncomputable def gamblePrice (α : ℝ) (H : ValueDist) (z : ℝ) : ℝ :=
  α⁻¹ * Real.log (H.condBelow (fun y => Real.exp (α * y)) z)

theorem cara_integrable (H : ValueDist) {φ : ℝ → ℝ} (hφ : Continuous φ) (a b : ℝ) :
    IntervalIntegrable (fun y => φ y * H.f y) volume a b :=
  (H.f_int.intervalIntegrable).continuousOn_mul hφ.continuousOn

/-- Bounds for the exponential moment over an interval. -/
theorem cara_moment_bounds {α : ℝ} (h : 0 < α) (H : ValueDist) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ∈ closedSupport H.ω) (hab : a < b) :
    Real.exp (α * a) * (H.F b - H.F a) < ∫ y in a..b, Real.exp (α * y) * H.f y ∧
      ∫ y in a..b, Real.exp (α * y) * H.f y < Real.exp (α * b) * (H.F b - H.F a) := by
  have hc : Continuous fun y => Real.exp (α * y) := by fun_prop
  have hf : ∀ y ∈ Set.Ioo a b, 0 < H.f y := fun y hy =>
    H.f_pos_of_mem ⟨ha.trans_lt hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans_le hb.2⟩
  have hi := cara_integrable H hc a b
  have hk := fun k => cara_integrable H (continuous_const (y := k)) a b
  constructor
  · rw [H.F_sub_F, ← intervalIntegral.integral_const_mul, ← sub_pos,
      ← intervalIntegral.integral_sub hi (hk _)]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi.sub (hk _)) (fun y hy => ?_) hab
    rw [← sub_mul]
    exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hy.1 h))) (hf y hy)
  · rw [H.F_sub_F, ← intervalIntegral.integral_const_mul, ← sub_pos,
      ← intervalIntegral.integral_sub (hk _) hi]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hk _).sub hi) (fun y hy => ?_) hab
    rw [← sub_mul]
    exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hy.2 h))) (hf y hy)

/-- `1 < E[e^{αY} | Y < z] < e^{αz}`, and the conditional moment increases with `z`. -/
theorem cara_condBelow_strictMono {α : ℝ} (h : 0 < α) (H : ValueDist) {a b : ℝ} (ha : 0 < a)
    (hb : b ∈ closedSupport H.ω) (hab : a < b) :
    1 < H.condBelow (fun y => Real.exp (α * y)) a ∧
      H.condBelow (fun y => Real.exp (α * y)) a < H.condBelow (fun y => Real.exp (α * y)) b := by
  have ha' : a ∈ closedSupport H.ω := utilityEq_mem_of_le hb ha.le hab.le
  have hFa := H.F_pos ha
  have hFb := H.F_pos (ha.trans hab)
  have hc : Continuous fun y => Real.exp (α * y) := by fun_prop
  obtain ⟨h1, h2⟩ := cara_moment_bounds h H le_rfl ha' ha
  obtain ⟨h3, -⟩ := cara_moment_bounds h H ha.le hb hab
  rw [H.F_zero, sub_zero] at h1 h2
  rw [mul_zero, Real.exp_zero, one_mul] at h1
  have h4 : ∫ y in (0 : ℝ)..b, Real.exp (α * y) * H.f y =
      (∫ y in (0 : ℝ)..a, Real.exp (α * y) * H.f y) + ∫ y in a..b, Real.exp (α * y) * H.f y :=
    (intervalIntegral.integral_add_adjacent_intervals (cara_integrable H hc _ _)
      (cara_integrable H hc _ _)).symm
  unfold ValueDist.condBelow
  constructor
  · rw [one_div_mul_eq_div, one_lt_div hFa]
    exact h1
  · rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ hFa hFb, h4]
    have h5 := sub_pos.2 (H.F_strictMonoOn ha' hb hab)
    nlinarith [mul_lt_mul_of_pos_right h2 h5, mul_lt_mul_of_pos_right h3 hFa]

theorem cara_condBelow_pos (α : ℝ) (H : ValueDist) {z : ℝ} (hz : 0 < z) :
    0 < H.condBelow (fun y => Real.exp (α * y)) z := by
  have := H.isProbabilityMeasure_law
  have hF := H.F_pos hz
  refine mul_pos (one_div_pos.2 hF) ?_
  have hm : 0 < min 1 (Real.exp (α * z)) := lt_min one_pos (Real.exp_pos _)
  refine (mul_pos hm hF).trans_le ?_
  rw [H.F_eq_integral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hz.le (cara_integrable H continuous_const _ _)
    (cara_integrable H (by fun_prop) _ _) fun y hy => ?_
  refine mul_le_mul_of_nonneg_right ?_ (H.f_nonneg y)
  rcases le_total 0 α with h | h
  · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg h hy.1))
  · exact (min_le_right _ _).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hy.2 h))

/-- **(4.7)** (Krishna, p. 41): `u(x - ρ) = E[u(x - Y₁) | Y₁ < z]`. For CARA utility the solution
`ρ` exists, is unique, and is the same for all values `x`. Here `H` is any distribution of the
price; the book has the distribution of the highest of `N - 1` values. -/
theorem equation_4_7 {α : ℝ} (h : 0 < α) (H : ValueDist) {z : ℝ} (hz : 0 < z) (x r : ℝ) :
    caraUtility α (x - r) =
        ∫ y, caraUtility α (x - y) ∂(ProbabilityTheory.cond H.law (Set.Iio z)) ↔
      r = gamblePrice α H z := by
  have hF := (H.F_pos hz).ne'
  have hc : Continuous fun y => Real.exp (α * y) := by fun_prop
  have hC := cara_condBelow_pos α H hz
  have h1 : H.condBelow (fun y => caraUtility α (x - y)) z =
      1 - Real.exp (-α * x) * H.condBelow (fun y => Real.exp (α * y)) z := by
    unfold ValueDist.condBelow
    have : ∀ y, caraUtility α (x - y) * H.f y =
        H.f y - Real.exp (-α * x) * (Real.exp (α * y) * H.f y) := fun y => by
      rw [caraUtility_sub]; ring
    simp only [this]
    rw [intervalIntegral.integral_sub H.f_int.intervalIntegrable
      ((cara_integrable H hc _ _).const_mul _), intervalIntegral.integral_const_mul,
      ← H.F_eq_integral]
    field_simp
  rw [← H.condBelow_eq_cond _ hz.le, h1, caraUtility_sub, gamblePrice, sub_right_inj,
    mul_right_inj' (Real.exp_pos _).ne', eq_inv_mul_iff_mul_eq₀ h.ne']
  constructor
  · intro e
    rw [← e, Real.log_exp]
  · intro e
    rw [e, Real.exp_log hC]

theorem gamblePrice_zero (α : ℝ) (H : ValueDist) : gamblePrice α H 0 = 0 := by
  simp [gamblePrice, ValueDist.condBelow]

theorem gamblePrice_strictMonoOn {α : ℝ} (h : 0 < α) (H : ValueDist) :
    StrictMonoOn (gamblePrice α H) (closedSupport H.ω) := by
  have hpos : ∀ {a b : ℝ}, 0 < a → b ∈ closedSupport H.ω → a < b →
      0 < gamblePrice α H a ∧ gamblePrice α H a < gamblePrice α H b := fun {a b} ha hb hab => by
    obtain ⟨h1, h2⟩ := cara_condBelow_strictMono h H ha hb hab
    exact ⟨mul_pos (inv_pos.2 h) (Real.log_pos h1),
      mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) h2) (inv_pos.2 h)⟩
  intro a ha b hb hab
  rcases ha.1.eq_or_lt with h0 | h0
  · rw [← h0, gamblePrice_zero]
    have hb0 : 0 < b := by rw [h0]; exact hab
    obtain ⟨h1, h2⟩ := hpos (half_pos hb0) hb (half_lt_self hb0)
    exact h1.trans h2
  · exact (hpos h0 hb hab).2

/-! ### The two auctions -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **p. 41** (Krishna): in the second-price auction in which the others bid their values, the
expected utility of a bidder with value `x` who bids `z ∈ [0, ω]` is `∫₀ᶻ u(x - y) g(y) dy`, that is
`G(z) E[u(x - Y₁) | Y₁ < z]`, for any increasing `u`. -/
theorem secondPrice_utility_interim [Nontrivial ι] {u : ℝ → ℝ} (h0 : u 0 = 0) (hu : StrictMono u)
    (D : ValueDist) (hN : 1 ≤ Fintype.card ι - 1) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) :
    (utilityGame (secondPrice ι 0) u (iidSignals ι D)).interim (fun _ y => y) i x z =
        ∫ y in (0 : ℝ)..z, u (x - y) * highestPDF D (Fintype.card ι - 1) y ∧
      (utilityGame (secondPrice ι 0) u (iidSignals ι D)).interim (fun _ y => y) i x z =
        D.F z ^ (Fintype.card ι - 1) * ∫ y, u (x - y)
          ∂(ProbabilityTheory.cond (highestDist D (Fintype.card ι - 1) hN).law (Set.Iio z)) := by
  have := D.isProbabilityMeasure_law
  have hm := hu.monotone.measurable
  have e1 : (utilityGame (secondPrice ι 0) u (iidSignals ι D)).interim (fun _ y => y) i x z =
      ∫ y in (0 : ℝ)..z, u (x - y) * highestPDF D (Fintype.card ι - 1) y := by
    have h1 := interim_eq_interimUtility (μ := fun _ : ι => D.law) (β := fun _ y => y)
      (secondPrice_isMeasurable (ι := ι) 0) hm (fun _ => aemeasurable_id) i x z
    refine h1.trans ?_
    simp only [interimUtility, secondPrice_expUtility h0, highestRival_update]
    rw [integral_winProb_mul (β := fun y => y) (fun _ _ _ _ h => h) i hz hz.1
      (ψ := fun t => u (x - max 0 t)) (hm.comp (by fun_prop))]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hz.1] at hy
    simp only [max_eq_right hy.1]
  refine ⟨e1, e1.trans ?_⟩
  rw [← ValueDist.condBelow_eq_cond _ _ hz.1, ValueDist.condBelow, highestDist_F]
  rcases hz.1.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [← mul_assoc, mul_one_div_cancel (pow_pos (D.F_pos h) _).ne', one_mul]; rfl

/-- **p. 41** (Krishna): `x ∈ argmax_z G(z) E[u(x - Y₁) | Y₁ < z]`. -/
theorem example_4_2_argmax {u : ℝ → ℝ} (hu : IsUtility u) (hc : Continuous u) (H : ValueDist)
    (x z : ℝ) : ∫ y in (0 : ℝ)..z, u (x - y) * H.f y ≤ ∫ y in (0 : ℝ)..x, u (x - y) * H.f y := by
  have hi := fun a b => cara_integrable H (φ := fun y => u (x - y)) (by fun_prop) a b
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rcases le_total z x with h | h
  · exact intervalIntegral.integral_nonneg h fun y hy =>
      mul_nonneg (hu.nonneg (sub_nonneg.2 hy.2)) (H.f_nonneg y)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg h fun y hy =>
      neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg ?_ (H.f_nonneg y))
    rw [← hu.zero]
    exact hu.strictMono.monotone (sub_nonpos.2 hy.1)

omit [DecidableEq ι] in
/-- The rewriting of the maximand with (4.7) on p. 41:
`G(z) E[u(x - Y₁) | Y₁ < z] = G(z) u(x - ρ(z))`. -/
theorem example_4_2_rewrite {α : ℝ} (h : 0 < α) (D : ValueDist) (hN : 1 ≤ Fintype.card ι - 1)
    (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    D.F z ^ (Fintype.card ι - 1) *
        caraUtility α (x - gamblePrice α (highestDist D (Fintype.card ι - 1) hN) z) =
      ∫ y in (0 : ℝ)..z, caraUtility α (x - y) * highestPDF D (Fintype.card ι - 1) y := by
  rcases hz.eq_or_lt with h0 | h0
  · rw [← h0, D.F_zero, zero_pow (by omega), intervalIntegral.integral_same, zero_mul]
  · rw [(equation_4_7 h _ h0 x _).2 rfl, ← ValueDist.condBelow_eq_cond _ _ hz, ValueDist.condBelow,
      highestDist_F, ← mul_assoc, mul_one_div_cancel (pow_pos (D.F_pos h0) _).ne', one_mul]
    rfl

/-- **Example 4.2** (Krishna, p. 41). For bidders with CARA utility the strategy `ρ` of (4.7), the
sure equivalent of the price gamble in the second-price auction, is an equilibrium of the
first-price auction, and it is the only increasing symmetric equilibrium. -/
theorem example_4_2 [Nontrivial ι] {α : ℝ} (h : 0 < α) (D : ValueDist)
    (hN : 1 ≤ Fintype.card ι - 1) :
    IsUtilityEq ι (caraUtility α) D (gamblePrice α (highestDist D (Fintype.card ι - 1) hN)) ∧
      ∀ γ, IsUtilityEq ι (caraUtility α) D γ → ∀ x ∈ closedSupport D.ω,
        γ x = gamblePrice α (highestDist D (Fintype.card ι - 1) hN) x := by
  set H := highestDist D (Fintype.card ι - 1) hN with hH
  have hu := (isRiskAverse_cara h).isUtility
  have hmono : StrictMonoOn (gamblePrice α H) (closedSupport D.ω) := gamblePrice_strictMonoOn h H
  have h0 := gamblePrice_zero α H
  have hic : ∀ x ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      D.F z ^ (Fintype.card ι - 1) * caraUtility α (x - gamblePrice α H z) ≤
        D.F x ^ (Fintype.card ι - 1) * caraUtility α (x - gamblePrice α H x) := by
    intro x hx z hz
    rw [hH, example_4_2_rewrite h D hN x hz.1, example_4_2_rewrite h D hN x hx.1]
    exact example_4_2_argmax hu (caraUtility_continuous α) H x z
  have hnn : ∀ x ∈ closedSupport D.ω, 0 ≤ gamblePrice α H x := fun x hx =>
    h0.symm.trans_le (hmono.monotoneOn (utilityEq_mem_zero D) hx hx.1)
  have e := isUtilityEq_of_condition hu hmono h0 (condition_continuousOn hu hic hnn h0) hic
  exact ⟨e, fun γ hγ x hx => utilityEq_unique hu (fun z _ => (caraUtility_deriv α z).1)
    (fun z _ => mul_pos h (Real.exp_pos _)) hγ e hx⟩

/-- **Example 4.2** (Krishna, p. 41), the last conclusion: at every value `x` a CARA bidder has the
same equilibrium expected utility in the first-price auction, in any increasing symmetric
equilibrium `γ`, as in the second-price auction. -/
theorem example_4_2_utility [Nontrivial ι] {α : ℝ} (h : 0 < α) {D : ValueDist} {γ : ℝ → ℝ}
    (hγ : IsUtilityEq ι (caraUtility α) D γ) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    (utilityGame (firstPrice ι 0) (caraUtility α) (iidSignals ι D)).interim (fun _ => γ) i x
        (γ x) =
      (utilityGame (secondPrice ι 0) (caraUtility α) (iidSignals ι D)).interim (fun _ y => y) i x
        x := by
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  have hu := (isRiskAverse_cara h).isUtility
  rw [(equation_4_1 hu hγ hx hx).1 i, (example_4_2 h D hN).2 γ hγ x hx,
    example_4_2_rewrite h D hN x hx.1,
    (secondPrice_utility_interim hu.zero hu.strictMono D hN i x hx).1]

omit [DecidableEq ι] in
/-- **Example 4.2** (Krishna, p. 41), on the term "risk premium". The amount `ρ(z)` exceeds the
expected price `E[Y₁ | Y₁ < z]`, which is the risk-neutral bid `β(z)`. The difference is what a
winning bidder would pay to remove the uncertainty. -/
theorem example_4_2_premium [Nontrivial ι] {α : ℝ} (h : 0 < α) (D : ValueDist)
    (hN : 1 ≤ Fintype.card ι - 1) {z : ℝ} (hz : z ∈ closedSupport D.ω) (hz0 : 0 < z) :
    ∫ y, y ∂(ProbabilityTheory.cond (highestDist D (Fintype.card ι - 1) hN).law (Set.Iio z)) <
      gamblePrice α (highestDist D (Fintype.card ι - 1) hN) z := by
  classical
  have h1 := claim_4_1_d (isRiskAverse_cara h) (example_4_2 (ι := ι) h D hN).1 hz hz0
  rwa [firstPriceBid_eq_condMean D hN, ValueDist.condMeanBelow_eq_cond _ hz.1] at h1

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions with budget constraints

Krishna, *Auction Theory*, §4.2 and §4.2.1 (pp. 42-43): the model, and Proposition 4.2.

A type is a pair `(x, w)` of a value and a budget. `IsTypeLaw μ` says that `μ` is a probability law
on `[0, 1]²` with a density. If the price that a bidder has to pay on winning exceeds his budget he
defaults: he does not get the object, and he pays a penalty `δ > 0` (`budgetPayoff`). After a
default the object stays with the seller; it is not offered to the other bidders.

**Proposition 4.2** says that `B^II(x, w) = min{x, w}` is a dominant strategy in the second-price
auction. This is false if ties are broken at random, for types with `x > w`: if the highest
competing bid is exactly `w`, a bid above `w` wins for sure at the affordable price `w`, but the bid
`w` wins only with some probability. Such types have no dominant strategy
(`proposition_4_2_printed_false`). The statement is right except for this tie (`proposition_4_2`),
and it is right in full for types with `x ≤ w`. Under the distributional assumptions of the
section the tie has probability zero, so that `B^II` is optimal at every type and is a
symmetric equilibrium (`proposition_4_2_equilibrium`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Types -/

/-- **p. 42** (Krishna): the set `[0, 1] × [0, 1]` of value-budget pairs. -/
def typeSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

theorem measurableSet_typeSquare : MeasurableSet typeSquare :=
  measurableSet_Icc.prod measurableSet_Icc

/-- **p. 42** (Krishna): the law of the value-budget pair of a bidder is a probability law on
`[0, 1]²` with a density. Values and budgets of one bidder may be dependent (footnote 1). -/
structure IsTypeLaw (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  mem : ∀ᵐ t ∂μ, t ∈ typeSquare
  ac : μ ≪ volume

/-- The law with a density `f` on `[0, 1]²`, as in the book. -/
theorem isTypeLaw_of_density {f : ℝ × ℝ → ℝ}
    (hf : ∫⁻ t in typeSquare, ENNReal.ofReal (f t) = 1) :
    IsTypeLaw ((volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (f t)) := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf]
  · exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_typeSquare)
  · exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

variable {μ : Measure (ℝ × ℝ)}

/-- No single value has positive probability. -/
theorem IsTypeLaw.value_null (h : IsTypeLaw μ) (c : ℝ) : μ {t | t.1 = c} = 0 := by
  refine h.ac ?_
  have : {t : ℝ × ℝ | t.1 = c} = {c} ×ˢ Set.univ := by ext t; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- No single budget has positive probability. -/
theorem IsTypeLaw.budget_null (h : IsTypeLaw μ) (c : ℝ) : μ {t | t.2 = c} = 0 := by
  refine h.ac ?_
  have : {t : ℝ × ℝ | t.2 = c} = Set.univ ×ˢ {c} := by ext t; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The smaller of the value and the budget has no atoms. -/
theorem IsTypeLaw.min_null (h : IsTypeLaw μ) (c : ℝ) : μ {t | min t.1 t.2 = c} = 0 := by
  refine measure_mono_null (fun t ht => ?_)
    (measure_union_null (h.value_null c) (h.budget_null c))
  have ht' : min t.1 t.2 = c := ht
  rcases min_choice t.1 t.2 with e | e
  · exact Or.inl (e.symm.trans ht')
  · exact Or.inr (e.symm.trans ht')

/-! ### Payoffs with a budget constraint -/

variable {ι : Type*} [Fintype ι]

/-- **p. 42** (Krishna): the expected payoff of bidder `i` with the value-budget pair `t = (x, w)`
at the bids `b`. If he wins and the price is at most `w`, he gets the object and pays the price. If
the price exceeds `w` he defaults, "does not get the object, and pays the fine" `δ`. -/
noncomputable def budgetPayoff (A : Format ι) (δ : ℝ) (b : ι → ℝ) (i : ι) (t : ℝ × ℝ) : ℝ :=
  winProb A.reserve b i * (if A.payWin b i ≤ t.2 then t.1 - A.payWin b i else -δ) +
    (1 - winProb A.reserve b i) * (0 - A.payLose b i)

/-- If the budget covers the price, the payoff is that of the auction without budgets. -/
theorem budgetPayoff_of_le {A : Format ι} {δ : ℝ} {b : ι → ℝ} {i : ι} {t : ℝ × ℝ}
    (h : A.payWin b i ≤ t.2) : budgetPayoff A δ b i t = A.payoff b i t.1 := by
  simp only [budgetPayoff, Format.payoff, h, ↓reduceIte]

theorem measurable_budgetPayoff {A : Format ι} (hA : A.IsMeasurable) (δ : ℝ) (i : ι) (t : ℝ × ℝ) :
    Measurable fun b => budgetPayoff A δ b i t :=
  ((measurable_winProb _ i).mul (Measurable.ite (measurableSet_le (hA.win i) measurable_const)
    (measurable_const.sub (hA.win i)) measurable_const)).add
    ((measurable_const.sub (measurable_winProb _ i)).mul (measurable_const.sub (hA.lose i)))

variable [DecidableEq ι]

/-- **p. 42** (Krishna): the game in which each bidder knows his own value-budget pair. -/
noncomputable def budgetGame (A : Format ι) (δ : ℝ) (S : SignalStructure fun _ : ι => ℝ × ℝ) :
    IncompleteGame (fun _ : ι => ℝ) (fun _ : ι => ℝ × ℝ) where
  signals := S
  payoff i b t := budgetPayoff A δ b i (t i)

/-- The interim payoff as an integral over the others' types. -/
theorem budgetGame_interim [IsProbabilityMeasure μ] {A : Format ι} (hA : A.IsMeasurable) (δ : ℝ)
    {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ) (i : ι) (t : ℝ × ℝ) (b : ℝ) :
    (budgetGame A δ (SignalStructure.indep fun _ => μ)).interim (fun _ => B) i t b =
      ∫ y, budgetPayoff A δ (Function.update (fun j => B (y j)) i b) i t
        ∂(Measure.pi fun _ : ι => μ) :=
  interim_eq_integral_prior (fun _ => hB) (fun i b t => budgetPayoff A δ b i t)
    (measurable_budgetPayoff hA δ i t) b

/-! ### The second-price auction -/

theorem secondPrice_budgetPayoff (δ : ℝ) (b : ι → ℝ) (i : ι) (t : ℝ × ℝ) :
    budgetPayoff (secondPrice ι 0) δ b i t = winProb 0 b i *
      if max 0 (highestRival b i) ≤ t.2 then t.1 - max 0 (highestRival b i) else -δ := by
  simp [budgetPayoff, secondPrice]

theorem budget_winProb_one [Nontrivial ι] {b : ι → ℝ} {i : ι} {z : ℝ} (hz : 0 ≤ z)
    (h : highestRival b i < z) : winProb 0 (Function.update b i z) i = 1 :=
  winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
    rw [Function.update_self, Function.update_of_ne hj]
    exact (highestRival_lt_iff b i z).1 h j hj

theorem budget_winProb_zero [Nontrivial ι] {b : ι → ℝ} {i : ι} {z : ℝ}
    (h : z < highestRival b i) : winProb 0 (Function.update b i z) i = 0 := by
  obtain ⟨j, hj, hb⟩ := exists_highestRival_eq b i
  exact winProb_of_lt (j := j) (by rwa [Function.update_self, Function.update_of_ne hj, ← hb])

/-- With an affordable price the payoff is at most `max(x - p, 0)`; with a price above the budget
it is at most `0`. -/
theorem secondPrice_budget_le {δ : ℝ} (hδ : 0 ≤ δ) (b : ι → ℝ) (i : ι) (z x w : ℝ) :
    budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
      if max 0 (highestRival b i) ≤ w then max (x - max 0 (highestRival b i)) 0 else 0 := by
  rw [secondPrice_budgetPayoff, highestRival_update]
  have h0 := winProb_nonneg 0 (Function.update b i z) i
  have h1 := winProb_le_one 0 (Function.update b i z) i
  simp only
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) h0).trans
      (mul_le_of_le_one_left (le_max_right _ _) h1)
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (neg_nonpos.2 hδ)

/-- The payoff from the bid `min{x, w}`, except in a tie at the budget. -/
theorem secondPrice_budget_min [Nontrivial ι] (δ : ℝ) (b : ι → ℝ) (i : ι) {x w : ℝ} (hx : 0 ≤ x)
    (hw : 0 ≤ w) (h : x ≤ w ∨ highestRival b i ≠ w) :
    budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w) =
      if max 0 (highestRival b i) ≤ w then max (x - max 0 (highestRival b i)) 0 else 0 := by
  rw [secondPrice_budgetPayoff, highestRival_update]
  have hm : 0 ≤ min x w := le_min hx hw
  have hr := le_max_right 0 (highestRival b i)
  simp only
  rcases lt_trichotomy (highestRival b i) (min x w) with h1 | h1 | h1
  · have h2 : max 0 (highestRival b i) ≤ x := max_le hx (h1.le.trans (min_le_left x w))
    have h3 : max 0 (highestRival b i) ≤ w := max_le hw (h1.le.trans (min_le_right x w))
    rw [budget_winProb_one hm h1, one_mul]
    simp only [h3, ↓reduceIte]
    exact (max_eq_left (sub_nonneg.2 h2)).symm
  · have h2 : min x w = x := by
      rcases h with h | h
      · exact min_eq_left h
      · exact (min_choice x w).resolve_right fun e => h (h1.trans e)
    have h3 : max 0 (highestRival b i) = x := by rw [h1, h2, max_eq_right hx]
    have h4 : x ≤ w := h2 ▸ min_le_right x w
    simp [h3, h4]
  · rw [budget_winProb_zero h1, zero_mul]
    split_ifs with h2
    · have h3 : min x w = x := (min_choice x w).resolve_right fun e => by
        rw [e] at h1; linarith
      rw [h3] at h1
      exact (max_eq_right (by linarith)).symm
    · rfl

theorem highestRival_const [Nontrivial ι] (c : ℝ) (i : ι) :
    highestRival (fun _ : ι => c) i = c := by
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun _ : ι => c) i
  exact hj

/-- **Proposition 4.2** (Krishna, p. 42), corrected. Let `x, w ≥ 0`, and `δ > 0`.

* Against all competing bids whose highest is not exactly `w`, the bid `min{x, w}` is optimal among
  all bids. For types with `x ≤ w` it is optimal against all competing bids.
* If `x > w`, "bidding `w` dominates bidding less": it is at least as good as each lower bid,
  whatever the competing bids, the tie included.
* Each other bid `z ≥ 0` is strictly worse than `min{x, w}` against some competing bids, whose
  highest is not `w`. -/
theorem proposition_4_2 [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) (i : ι) {x w : ℝ} (hx : 0 ≤ x)
    (hw : 0 ≤ w) :
    (∀ (b : ι → ℝ) (z : ℝ), (x ≤ w ∨ highestRival b i ≠ w) →
        budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
          budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w)) ∧
      (∀ (b : ι → ℝ) (z : ℝ), w < x → z ≤ w →
        budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
          budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w)) ∧
      ∀ z, 0 ≤ z → z ≠ min x w → ∃ c, 0 ≤ c ∧ c ≠ w ∧
        budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i z) i (x, w) <
          budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i (min x w)) i
            (x, w) := by
  have h1 : ∀ (b : ι → ℝ) (z : ℝ), (x ≤ w ∨ highestRival b i ≠ w) →
      budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
        budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w) := fun b z h =>
    (secondPrice_budget_le hδ.le b i z x w).trans (secondPrice_budget_min δ b i hx hw h).ge
  refine ⟨h1, fun b z hwx hz => ?_, fun z hz hne => ?_⟩
  · by_cases h : highestRival b i = w
    · rcases hz.eq_or_lt with h2 | h2
      · rw [h2, min_eq_right hwx.le]
      · rw [secondPrice_budgetPayoff, secondPrice_budgetPayoff, highestRival_update,
          highestRival_update, budget_winProb_zero (h.symm ▸ h2), zero_mul, h, max_eq_right hw]
        simp only [le_refl, ↓reduceIte]
        exact mul_nonneg (winProb_nonneg _ _ _) (sub_nonneg.2 hwx.le)
    · exact h1 b z (Or.inr h)
  · have hm : 0 ≤ min x w := le_min hx hw
    rcases lt_or_gt_of_ne hne with h | h
    · -- a lower bid loses a profitable opportunity
      obtain ⟨c, hc1, hc2⟩ := exists_between h
      have hc0 : 0 ≤ c := hz.trans hc1.le
      have hcw : c < w := hc2.trans_le (min_le_right x w)
      have hcx : c < x := hc2.trans_le (min_le_left x w)
      have hr := highestRival_const c i
      refine ⟨c, hc0, hcw.ne, ?_⟩
      rw [secondPrice_budget_min δ _ i hx hw (Or.inr (hr.symm ▸ hcw.ne)),
        secondPrice_budgetPayoff, budget_winProb_zero (hr.symm ▸ hc1), zero_mul, hr,
        max_eq_right hc0]
      simp only [hcw.le, ↓reduceIte]
      exact lt_max_of_lt_left (sub_pos.2 hcx)
    · -- a higher bid wins at a price above the value or above the budget
      obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, min x w < c ∧ c < z ∧ c ≠ w := by
        obtain ⟨c, hc1, hc2⟩ := exists_between h
        by_cases e : c = w
        · obtain ⟨c', h3, h4⟩ := exists_between hc1
          exact ⟨c', h3, h4.trans hc2, (e ▸ h4).ne⟩
        · exact ⟨c, hc1, hc2, e⟩
      have hc0 : 0 ≤ c := hm.trans hc1.le
      have hr := highestRival_const c i
      refine ⟨c, hc0, hc3, ?_⟩
      rw [secondPrice_budgetPayoff δ (Function.update _ i (min x w)),
        budget_winProb_zero (hr.symm ▸ hc1), zero_mul, secondPrice_budgetPayoff,
        budget_winProb_one hz (hr.symm ▸ hc2), one_mul, highestRival_update, hr,
        max_eq_right hc0]
      simp only
      split_ifs with h2
      · refine sub_neg.2 (lt_of_not_ge fun h3 => ?_)
        exact absurd hc1 (not_lt.2 (le_min h3 h2))
      · linarith

/-- **p. 43** (Krishna): for types with `x ≤ w` "the budget constraint does not bind and the same
argument as in the unconstrained situation implies that it is a weakly dominant strategy to bid
`x`". -/
theorem claim_4_2_a [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) (i : ι) {x w : ℝ} (hx : 0 ≤ x)
    (hxw : x ≤ w) (b : ι → ℝ) (z : ℝ) :
    budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
      budgetPayoff (secondPrice ι 0) δ (Function.update b i x) i (x, w) := by
  have := (proposition_4_2 hδ i hx (hx.trans hxw)).1 b z (Or.inl hxw)
  rwa [min_eq_left hxw] at this

/-- The second-price auction as a game in which the types are the pairs in `[0, 1]²` and the bids
are nonnegative. -/
noncomputable def secondPriceBudgetGame (δ : ℝ) (S : SignalStructure fun _ : ι => typeSquare) :
    IncompleteGame (fun _ : ι => Set.Ici (0 : ℝ)) (fun _ : ι => typeSquare) where
  signals := S
  payoff i b t := budgetPayoff (secondPrice ι 0) δ (fun j => (b j : ℝ)) i (t i)

/-- **Proposition 4.2** (Krishna, p. 42) is false as printed, whatever the law of the types and the
penalty. No strategy is dominant, or even optimal against all bids at all types. For a type with
`x > w` the bid `w` is worse than a higher bid if the highest competing bid is exactly `w`: the
higher bid wins for sure, also at the price `w`. The step "he would have also won by bidding `w_i`"
fails in this case, in which the second-highest bid is not above the budget. -/
theorem proposition_4_2_printed_false [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ)
    (S : SignalStructure fun _ : ι => typeSquare) (i : ι) (α : typeSquare → Set.Ici (0 : ℝ)) :
    ¬ (secondPriceBudgetGame δ S).IsAlwaysOptimal i α ∧
      ¬ (secondPriceBudgetGame δ S).IsDominant i α := by
  have key : ¬ (secondPriceBudgetGame δ S).IsAlwaysOptimal i α := by
    intro h
    have hw : (0 : ℝ) ≤ 1 / 2 := by norm_num
    set t : typeSquare := ⟨((1 : ℝ), (1 / 2 : ℝ)), by constructor <;> constructor <;> norm_num⟩
      with ht
    have h' : ∀ c z : ℝ, 0 ≤ c → 0 ≤ z →
        budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i z) i (1, 1 / 2) ≤
          budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i (α t : ℝ)) i
            (1, 1 / 2) := fun c z hc hz => by
      have := h (fun _ => t) (fun _ => ⟨c, hc⟩) ⟨z, hz⟩
      simpa only [secondPriceBudgetGame, coe_update] using this
    have ha : (0 : ℝ) ≤ α t := (α t).2
    rcases eq_or_ne ((α t : Set.Ici (0 : ℝ)) : ℝ) (1 / 2) with e | e
    · -- in a tie at the budget the bid `1` is better
      have h2 := h' (1 / 2) 1 hw zero_le_one
      have hr := highestRival_const (1 / 2) i
      rw [e, Function.update_eq_self_iff.2 rfl, secondPrice_budgetPayoff, secondPrice_budgetPayoff,
        highestRival_update, hr, max_eq_right hw,
        budget_winProb_one zero_le_one (hr.symm ▸ by norm_num)] at h2
      simp only [le_refl, ↓reduceIte, one_mul] at h2
      obtain ⟨j, hj⟩ := exists_ne i
      have hsum := sum_winProb (r := 0) (b := fun _ : ι => (1 / 2 : ℝ)) ⟨i, hw⟩
      have hjpos : 0 < winProb 0 (fun _ : ι => (1 / 2 : ℝ)) j :=
        winProb_pos_iff.2 (mem_winners.2 ⟨hw, fun _ => le_rfl⟩)
      have h3 := Finset.add_le_sum (f := fun j => winProb 0 (fun _ : ι => (1 / 2 : ℝ)) j)
        (s := Finset.univ) (fun k _ => winProb_nonneg _ _ _) (Finset.mem_univ i)
        (Finset.mem_univ j) hj.symm
      linarith
    · obtain ⟨-, -, h3⟩ := proposition_4_2 hδ i (x := 1) zero_le_one hw
      rw [min_eq_right (by norm_num)] at h3
      obtain ⟨c, hc, -, h4⟩ := h3 _ ha e
      exact absurd (h' c (1 / 2) hc hw) (not_le.2 h4)
  exact ⟨key, fun h => key h.isAlwaysOptimal⟩

/-! ### Equilibrium of the second-price auction -/

/-- **Proposition 4.2** (Krishna, p. 42), under the assumptions of the section. If the value-budget
pairs are independent draws from a law on `[0, 1]²` with a density, all bidders following
`B^II(x, w) = min{x, w}` is a Bayesian-Nash equilibrium: at every type the bid is optimal against
all bids. -/
theorem proposition_4_2_equilibrium [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) [IsProbabilityMeasure μ]
    (h : IsTypeLaw μ) :
    (budgetGame (secondPrice ι 0) δ (SignalStructure.indep fun _ => μ)).IsBNEOn
      (fun _ => typeSquare) fun _ t => min t.1 t.2 := by
  intro i t ht z
  have hB : AEMeasurable (fun t : ℝ × ℝ => min t.1 t.2) μ :=
    (measurable_fst.min measurable_snd).aemeasurable
  rw [budgetGame_interim (secondPrice_isMeasurable 0) δ hB,
    budgetGame_interim (secondPrice_isMeasurable 0) δ hB]
  have hbids : ∀ z, AEMeasurable (fun y : ι → ℝ × ℝ =>
      Function.update (fun j => min (y j).1 (y j).2) i z) (Measure.pi fun _ : ι => μ) := fun z => by
    have : Measurable fun y : ι → ℝ × ℝ => fun j => min (y j).1 (y j).2 := by fun_prop
    exact (measurable_update_left.comp this).aemeasurable
  have hint : ∀ z, Integrable (fun y : ι → ℝ × ℝ => budgetPayoff (secondPrice ι 0) δ
      (Function.update (fun j => min (y j).1 (y j).2) i z) i t) (Measure.pi fun _ : ι => μ) :=
    fun z => by
      refine Integrable.of_bound (C := 1 + δ) ((measurable_budgetPayoff (secondPrice_isMeasurable 0)
        δ i t).comp_aemeasurable (hbids z)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [secondPrice_budgetPayoff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (winProb_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)).trans ?_
      split_ifs with h1
      · have h2 := le_max_left 0
          (highestRival (Function.update (fun j => min (y j).1 (y j).2) i z) i)
        have h3 := ht.1.1; have h4 := ht.1.2; have h5 := ht.2.2
        rw [abs_le]
        constructor <;> linarith
      · rw [abs_neg, abs_of_pos hδ]; linarith
  refine integral_mono_ae (hint z) (hint _) ?_
  have hne : ∀ᵐ y ∂(Measure.pi fun _ : ι => μ), ∀ j, min (y j).1 (y j).2 ≠ t.2 :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : ι => μ) j).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (h.min_null t.2))
  filter_upwards [hne] with y hy
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun j => min (y j).1 (y j).2) i
  exact (proposition_4_2 hδ i ht.1.1 ht.2.1).1 _ z (Or.inr (hj ▸ hy j))

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue in the second-price auction with budget constraints

Krishna, *Auction Theory*, §4.2.1 (pp. 43-44), (4.8)-(4.12), and the remark on p. 45 on the
hypothetical auction without budgets in which the values are `Z = min{X, W}`.

* `integral_bids`, `IsBidLaw.winChance_eq`, `IsBidLaw.payment_eq`: the auctions with independent
  bids from an atomless law on `[0, 1]`.
* `integral_second_eq`: the expectation of the second-highest of `N` draws from a law on `[0, 1]`
  with distribution function `F` is `∫₀¹ Φ(F(t)) dt`, where `Φ(p) = 1 - N p^{N-1} + (N - 1) p^N`
  (`secondTail`) is strictly decreasing.
* `equation_4_8`, `equation_4_9`, `equation_4_10`, `equation_4_11`, `equation_4_12`. The printed
  (4.12) lacks the factor `N`: the ex ante expected payment of one bidder is `E[Y₂] / N`
  (`equation_4_12_printed_false`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Laws on `[0, 1]` without atoms -/

/-- A probability law on `[0, 1]` without atoms. The equilibrium bids in this section have such
laws. -/
structure IsBidLaw (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  mem : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1
  atomless : ∀ c, ν {c} = 0

/-- The smaller of value and budget has such a law. -/
theorem IsTypeLaw.isBidLaw_min {μ : Measure (ℝ × ℝ)} (h : IsTypeLaw μ) :
    IsBidLaw (μ.map fun t => min t.1 t.2) := by
  have := h.prob
  have hm : Measurable fun t : ℝ × ℝ => min t.1 t.2 := measurable_fst.min measurable_snd
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, fun c => ?_⟩
  · refine (ae_map_iff hm.aemeasurable measurableSet_Icc).2 (h.mem.mono fun t ht => ?_)
    exact ⟨le_min ht.1.1 ht.2.1, (min_le_left _ _).trans ht.1.2⟩
  · rw [Measure.map_apply hm (measurableSet_singleton c)]
    exact h.min_null c

variable {ν : Measure ℝ}

theorem IsBidLaw.real_Iic (h : IsBidLaw ν) (c : ℝ) : ν.real (Set.Iic c) = ν.real (Set.Iio c) := by
  have : (Set.Iio c : Set ℝ) =ᵐ[ν] Set.Iic c := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.atomless c)] with b hb
    exact propext ⟨fun h => Set.mem_Iic.2 (le_of_lt h), fun h => lt_of_le_of_ne h hb⟩
  exact (measureReal_congr this).symm

variable {ι : Type*} [Fintype ι]

/-- Expectations over independent types of functions of the bids. -/
theorem integral_bids {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {B : ℝ × ℝ → ℝ}
    (hB : AEMeasurable B μ) {Φ : (ι → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ y, Φ (fun j => B (y j)) ∂(Measure.pi fun _ : ι => μ) =
      ∫ b, Φ b ∂(Measure.pi fun _ : ι => μ.map B) := by
  have := (Measure.isProbabilityMeasure_map_iff hB).2 ‹_›
  have hm : AEMeasurable (fun (y : ι → ℝ × ℝ) j => B (y j)) (Measure.pi fun _ : ι => μ) :=
    aemeasurable_pi_iff.2 fun j => hB.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : ι => μ) j).quasiMeasurePreserving
  rw [← Measure.pi_map_pi fun _ => hB]
  exact (integral_map hm hΦ.aestronglyMeasurable).symm

/-- Almost surely all bids are in `[0, 1]`. -/
theorem IsBidLaw.ae_mem (h : IsBidLaw ν) :
    ∀ᵐ b ∂(Measure.pi fun _ : ι => ν), ∀ j, b j ∈ Set.Icc (0 : ℝ) 1 := by
  have := h.prob
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν) h.mem

/-- Almost surely no bid is equal to `c`. -/
theorem IsBidLaw.ae_ne (h : IsBidLaw ν) (c : ℝ) :
    ∀ᵐ b ∂(Measure.pi fun _ : ι => ν), ∀ j, b j ≠ c := by
  have := h.prob
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν)
    (measure_eq_zero_iff_ae_notMem.1 (h.atomless c))

variable [DecidableEq ι]

/-- With independent bids from `ν` a bid `b ≥ 0` wins with probability `ν[0, b)^{N-1}`. -/
theorem IsBidLaw.winChance_eq (h : IsBidLaw ν) (i : ι) {b : ℝ} (hb : 0 ≤ b) :
    winChance 0 (fun _ : ι => ν) (fun _ y => y) i b =
      ν.real (Set.Iio b) ^ (Fintype.card ι - 1) := by
  have := h.prob
  rw [winChance_eq_prod (β := fun _ y => y) (fun _ => aemeasurable_id) hb
    fun _ _ => h.atomless b]
  have e : {y : ℝ | y < b} = Set.Iio b := rfl
  simp only [e, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- The highest of the rivals' bids has the law of the highest of `N - 1` draws. -/
theorem map_highestRival_bids [IsProbabilityMeasure ν] (i : ι) :
    (Measure.pi fun _ : ι => ν).map (fun y => highestRival y i) =
      orderStatLaw ν (Fintype.card ι - 1) 1 := by
  have h1 := (measurePreserving_own_others (fun _ : ι => ν) i).map_eq
  have h2 : Measurable fun y : ι → ℝ => (y i, fun j : {j // j ≠ i} => y j) :=
    (measurePreserving_own_others (fun _ : ι => ν) i).measurable
  have h3 : (Measure.pi fun _ : ι => ν).map (fun y => fun j : {j // j ≠ i} => y j) =
      Measure.pi fun _ : {j // j ≠ i} => ν := by
    have := congrArg (Measure.map Prod.snd) h1
    rwa [Measure.map_map measurable_snd h2, Measure.map_snd_prod, measure_univ, one_smul] at this
  have h4 : Measurable fun y : ι → ℝ => fun j : {j // j ≠ i} => y j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← map_orderStat_pi (ι := {j // j ≠ i}) ν (by simp) 1, ← h3,
    Measure.map_map (measurable_orderStat 1) h4]
  rfl

/-! ### The expected second-highest draw -/

/-- `Φ(p) = 1 - N p^{N-1} + (N - 1) p^N`: the probability that the second-highest of `N` draws
exceeds a number that each draw exceeds with probability `1 - p`. -/
def secondTail (N : ℕ) (p : ℝ) : ℝ := 1 - (N * p ^ (N - 1) - (N - 1) * p ^ N)

theorem secondTail_continuous (N : ℕ) : Continuous (secondTail N) := by
  unfold secondTail; fun_prop

theorem secondTail_strictAntiOn {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (secondTail N) (Set.Icc 0 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (secondTail_continuous _).continuousOn
    fun p hp => ?_
  rw [interior_Icc] at hp
  have hd : HasDerivAt (secondTail (m + 2))
      (-((m + 2) * (m + 1) * p ^ m * (1 - p))) p := by
    have h1 := (hasDerivAt_pow (m + 1) p).const_mul ((m : ℝ) + 2)
    have h2 := (hasDerivAt_pow (m + 2) p).const_mul ((m : ℝ) + 1)
    have h3 := (h1.sub h2).const_sub 1
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    · push_cast
      ring
    · simp only [secondTail, Pi.sub_apply]
      push_cast
      ring
  rw [hd.deriv, neg_neg_iff_pos]
  have := hp.1; have := sub_pos.2 hp.2
  positivity

theorem orderStat_ae_mem [IsProbabilityMeasure ν] (h : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1) {N k : ℕ}
    (hk : 1 ≤ k) (hkN : k ≤ N) : ∀ᵐ y ∂(orderStatLaw ν N k), y ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_map_iff (measurable_orderStat k).aemeasurable measurableSet_Icc).2 ?_
  have : ∀ᵐ b ∂(Measure.pi fun _ : Fin N => ν), ∀ j, b j ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν) h
  filter_upwards [this] with b hb
  obtain ⟨j, hj⟩ := exists_orderStat_eq hk (hkN.trans_eq (Fintype.card_fin N).symm) b
  exact hj ▸ hb j

theorem integrable_id_of_unit {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ y ∂ρ, y ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun y => y) ρ :=
  Integrable.of_bound measurable_id.aestronglyMeasurable 1 (h.mono fun y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)

/-- `E[Y] = ∫₀¹ (1 - F(t)) dt` for a law on `[0, 1]`. -/
theorem integral_unit_tail {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h : ∀ᵐ y ∂ρ, y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, y ∂ρ = ∫ t in (0 : ℝ)..1, (1 - ρ.real (Set.Iic t)) := by
  rw [Integrable.integral_eq_integral_meas_lt (integrable_id_of_unit h) (h.mono fun y hy => hy.1),
    intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ t, ρ.real {y | t < y} = 1 - ρ.real (Set.Iic t) := fun t => by
    rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]; rfl
  simp only [e]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_
  have ht1 : 1 < t := not_le.1 fun h => ht.2 ⟨ht.1, h⟩
  have : ρ.real (Set.Iic t) = 1 := by
    rw [← probReal_univ (μ := ρ)]
    exact measureReal_congr (h.mono fun y hy =>
      propext ⟨fun _ => trivial, fun _ => hy.2.trans ht1.le⟩)
  rw [this, sub_self]

/-- `E[Y₂] = ∫₀¹ Φ(F(t)) dt` for the second-highest of `N` draws from a law on `[0, 1]`. -/
theorem integral_second_eq [IsProbabilityMeasure ν] (h : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 2 ≤ N) : ∫ y, y ∂(orderStatLaw ν N 2) =
      ∫ t in (0 : ℝ)..1, secondTail N (ν.real (Set.Iic t)) := by
  have := isProbabilityMeasure_orderStatLaw ν N 2
  rw [integral_unit_tail (orderStat_ae_mem h (by norm_num) hN)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := orderStatCDF_two ν hN t
  rw [orderStatCDF] at this
  simp only [this, secondTail]

/-- `E[Y₁] = ∫₀¹ (1 - F(t)^N) dt` for the highest of `N` draws from a law on `[0, 1]`. -/
theorem integral_first_eq [IsProbabilityMeasure ν] (h : ∀ᵐ b ∂ν, b ∈ Set.Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) : ∫ y, y ∂(orderStatLaw ν N 1) =
      ∫ t in (0 : ℝ)..1, (1 - ν.real (Set.Iic t) ^ N) := by
  have := isProbabilityMeasure_orderStatLaw ν N 1
  rw [integral_unit_tail (orderStat_ae_mem h le_rfl hN)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := orderStatCDF_one ν hN t
  rw [orderStatCDF] at this
  simp only [this]

/-! ### The equations (4.8)-(4.11) -/

variable {μ : Measure (ℝ × ℝ)}

/-- **Proposition 4.2** (Krishna, p. 42): the strategy `B^II(x, w) = min{x, w}`. -/
noncomputable def secondBudgetBid (t : ℝ × ℝ) : ℝ := min t.1 t.2

theorem measurable_secondBudgetBid : Measurable secondBudgetBid :=
  measurable_fst.min measurable_snd

/-- **p. 43** (Krishna): the expected payment `m^A` of bidder `i` from the bid `b` in the auction
`A`, if the others follow `B`. In equilibrium nobody defaults (`budget_no_default`). -/
noncomputable def budgetPayment (A : Format ι) (μ : Measure (ℝ × ℝ)) (B : ℝ × ℝ → ℝ) (i : ι)
    (b : ℝ) : ℝ :=
  ∫ y, A.payment (Function.update (fun j => B (y j)) i b) i ∂(Measure.pi fun _ : ι => μ)

/-- **(4.9), (4.14)** (Krishna, pp. 43, 45): the set `L(z)` of types who bid less than type
`(z, 1)`. -/
def typesBelow (B : ℝ × ℝ → ℝ) (z : ℝ) : Set (ℝ × ℝ) := {t | B t < B (z, 1)}

/-- **(4.10)** (Krishna, p. 43): the probability `F^II(z)`, or `F^I(z)`, that type `(z, 1)` outbids
one other bidder. -/
noncomputable def outbidProb (μ : Measure (ℝ × ℝ)) (B : ℝ × ℝ → ℝ) (z : ℝ) : ℝ :=
  μ.real (typesBelow B z)

/-- If all bids are at most the budgets, no winner defaults in the first-price and the second-price
auction. -/
theorem budget_no_default [Nontrivial ι] {b : ι → ℝ} {i : ι} {w : ℝ} (hw : b i ≤ w)
    (hi : i ∈ winners 0 b) :
    (firstPrice ι 0).payWin b i ≤ w ∧ (secondPrice ι 0).payWin b i ≤ w :=
  ⟨hw, (max_le (mem_winners.1 hi).1 (highestRival_le_of_mem_winners hi)).trans hw⟩

/-- The expected payment in terms of the law of the bids. -/
theorem budgetPayment_eq [IsProbabilityMeasure μ] {A : Format ι} (hA : A.IsMeasurable)
    {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ) (i : ι) (b : ℝ) :
    budgetPayment A μ B i b = A.interimPayment (fun _ => μ.map B) (fun _ y => y) i b :=
  integral_bids hB (Φ := fun y => A.payment (Function.update y i b) i)
    ((hA.payment i).comp measurable_update_left)

/-- **(4.8)** (Krishna, p. 43): `m^II(x, w) = m^II(x'', 1)` for `x'' = min{x, w}`, since both types
make the same bid. -/
theorem equation_4_8 {t : ℝ × ℝ} (ht : t ∈ typeSquare) (i : ι) :
    secondBudgetBid t = secondBudgetBid (min t.1 t.2, 1) ∧
      budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) =
        budgetPayment (secondPrice ι 0) μ secondBudgetBid i
          (secondBudgetBid (min t.1 t.2, 1)) := by
  have : secondBudgetBid t = secondBudgetBid (min t.1 t.2, 1) :=
    (min_eq_left ((min_le_left _ _).trans ht.1.2)).symm
  exact ⟨this, by rw [← this]⟩

/-- **(4.9)** (Krishna, p. 43): the types who bid less than `(z, 1)` in the second-price auction are
those with `min{X, W} < z`. -/
theorem equation_4_9 {z : ℝ} (hz : z ≤ 1) :
    typesBelow secondBudgetBid z = {t | min t.1 t.2 < z} := by
  have : secondBudgetBid (z, 1) = z := min_eq_left hz
  simp only [typesBelow, this]
  rfl

/-- **(4.10)** (Krishna, p. 43): `F^II(z) = ∫_{L^II(z)} f(X, W) dX dW` if the types have the density
`f` on `[0, 1]²`. This holds for any strategy `B` in place of `B^II`. -/
theorem equation_4_10 {f : ℝ × ℝ → ℝ} (hf : Measurable f) (h0 : ∀ t, 0 ≤ f t) {B : ℝ × ℝ → ℝ}
    (hB : Measurable B) (z : ℝ) :
    outbidProb ((volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (f t)) B z =
      ∫ t in typesBelow B z ∩ typeSquare, f t := by
  have hm : MeasurableSet (typesBelow B z) := measurableSet_lt hB measurable_const
  rw [outbidProb, measureReal_def, withDensity_apply _ hm, Measure.restrict_restrict hm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable]

/-- **p. 43** (Krishna): `F^II` "is indeed the distribution function of the random variable
`X'' = min{X, W}`". -/
theorem claim_4_2_b (h : IsTypeLaw μ) {z : ℝ} (hz : z ≤ 1) :
    outbidProb μ secondBudgetBid z = (μ.map secondBudgetBid).real (Set.Iio z) ∧
      outbidProb μ secondBudgetBid z = μ.real {t | min t.1 t.2 ≤ z} := by
  have e1 : outbidProb μ secondBudgetBid z = (μ.map secondBudgetBid).real (Set.Iio z) := by
    rw [outbidProb, equation_4_9 hz, map_measureReal_apply measurable_secondBudgetBid
      measurableSet_Iio]
    rfl
  refine ⟨e1, ?_⟩
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  rw [e1, ← h2.real_Iic, map_measureReal_apply measurable_secondBudgetBid measurableSet_Iic]
  rfl

/-- **p. 43** (Krishna): "the probability that a type `(x'', 1)` will actually win the auction is
just `(F^II(x''))^{N-1} ≡ G^II(x'')`". -/
theorem claim_4_2_c (h : IsTypeLaw μ) (i : ι) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, winProb 0 (Function.update (fun j => secondBudgetBid (y j)) i (secondBudgetBid (z, 1))) i
        ∂(Measure.pi fun _ : ι => μ) = outbidProb μ secondBudgetBid z ^ (Fintype.card ι - 1) := by
  have := h.prob
  have e : secondBudgetBid (z, 1) = z := min_eq_left hz.2
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  rw [(claim_4_2_b h hz.2).1, ← h2.winChance_eq i hz.1, e, integral_bids
    measurable_secondBudgetBid.aemeasurable (Φ := fun y => winProb 0 (Function.update y i z) i)
    ((measurable_winProb 0 i).comp measurable_update_left)]
  rfl

/-- The expected payment in a second-price auction with independent bids from `ν` is
`∫_{Y₁ < b} Y₁`, where `Y₁` is the highest of `N - 1` draws. -/
theorem IsBidLaw.payment_eq [Nontrivial ι] (h : IsBidLaw ν) (i : ι) {b : ℝ}
    (hb : 0 ≤ b) : (secondPrice ι 0).interimPayment (fun _ => ν) (fun _ y => y) i b =
      ∫ y in Set.Iio b, y ∂(orderStatLaw ν (Fintype.card ι - 1) 1) := by
  have := h.prob
  have h1 : (fun y : ι → ℝ => (secondPrice ι 0).payment (Function.update (fun j => y j) i b) i)
      =ᵐ[Measure.pi fun _ : ι => ν]
        fun y => (Set.Iio b).indicator (fun t => t) (highestRival y i) := by
    filter_upwards [h.ae_mem, h.ae_ne b] with y hy hy1
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
    have h0 : max 0 (highestRival y i) = highestRival y i := max_eq_right (hj ▸ (hy j).1)
    rw [secondPrice_payment, highestRival_update, h0]
    rcases lt_or_gt_of_ne (hj ▸ hy1 j : highestRival y i ≠ b) with h2 | h2
    · rw [budget_winProb_one hb h2, Set.indicator_of_mem (Set.mem_Iio.2 h2), one_mul]
    · rw [budget_winProb_zero h2, Set.indicator_of_notMem
        (show highestRival y i ∉ Set.Iio b from not_lt.2 h2.le), zero_mul]
  unfold Format.interimPayment
  rw [integral_congr_ae h1,
    ← integral_map (f := (Set.Iio b).indicator fun t => t) (measurable_highestRival i).aemeasurable
      (measurable_id.indicator measurableSet_Iio).aestronglyMeasurable,
    map_highestRival_bids, integral_indicator measurableSet_Iio]

/-- **p. 43** (Krishna): "we can write the expected utility of a type `(x'', 1)` when bidding
`B^II(z, 1)` as `G^II(z) x'' - m^II(z, 1)`". -/
theorem claim_4_2_d [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ] (δ : ℝ) (i : ι)
    (x : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (budgetGame (secondPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
        (fun _ => secondBudgetBid) i (x, 1) (secondBudgetBid (z, 1)) =
      outbidProb μ secondBudgetBid z ^ (Fintype.card ι - 1) * x -
        budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid (z, 1)) := by
  have hB := measurable_secondBudgetBid.aemeasurable (μ := μ)
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have hA := secondPrice_isMeasurable (ι := ι) 0
  have e : secondBudgetBid (z, 1) = z := min_eq_left hz.2
  rw [budgetGame_interim hA δ hB, budgetPayment_eq hA hB, e, (claim_4_2_b h hz.2).1,
    ← h2.winChance_eq i hz.1, integral_bids hB
      (Φ := fun y => budgetPayoff (secondPrice ι 0) δ (Function.update y i z) i (x, 1))
      ((measurable_budgetPayoff hA δ i (x, 1)).comp measurable_update_left)]
  have hint := Format.integrable_payment hA (μ := fun _ : ι => μ.map secondBudgetBid)
    (β := fun _ y => y) (fun _ => aemeasurable_id) i z (C := |z|) fun a ha => by
      rw [abs_of_nonneg (payment_bounds a i).2.1, ← ha]; exact (payment_bounds a i).2.2
  refine Eq.trans ?_ (Format.interimPayoff_eq (A := secondPrice ι 0) (β := fun _ y => y)
    (fun _ => aemeasurable_id) hint x)
  refine integral_congr_ae ?_
  filter_upwards [h2.ae_mem] with y hy
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
  refine budgetPayoff_of_le ?_
  change max 0 (highestRival (Function.update y i z) i) ≤ 1
  rw [highestRival_update]
  exact max_le zero_le_one (hj ▸ (hy j).2)

/-- **(4.11)** (Krishna, p. 43): `G^II` has a density `g^II`, and
`m^II(x'', 1) = ∫₀^{x''} y g^II(y) dy`. -/
theorem equation_4_11 [Nontrivial ι] (h : IsTypeLaw μ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        outbidProb μ secondBudgetBid x ^ (Fintype.card ι - 1) = ∫ y in (0 : ℝ)..x, g y ∧
          ∀ i : ι, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid (x, 1)) =
            ∫ y in (0 : ℝ)..x, y * g y := by
  have := h.prob
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  set ν := μ.map secondBudgetBid with hν
  set ρ := orderStatLaw ν (Fintype.card ι - 1) 1 with hρ
  have hρp : IsProbabilityMeasure ρ := isProbabilityMeasure_orderStatLaw _ _ _
  -- the laws of `min{X, W}` and of the highest of `N - 1` draws are absolutely continuous
  have hac : ν ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [hν, Measure.map_apply measurable_secondBudgetBid hs]
    refine h.ac (measure_mono_null (t := (s ×ˢ Set.univ) ∪ (Set.univ ×ˢ s)) (fun t ht => ?_)
      (measure_union_null ?_ ?_))
    · have ht' : min t.1 t.2 ∈ s := ht
      rcases min_choice t.1 t.2 with e | e <;> rw [e] at ht'
      · exact Or.inl ⟨ht', trivial⟩
      · exact Or.inr ⟨trivial, ht'⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]
  have hρac : ρ ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [hρ, orderStatLaw, Measure.map_apply (measurable_orderStat 1) hs]
    have h3 : ∀ᵐ b ∂(Measure.pi fun _ : Fin (Fintype.card ι - 1) => ν), ∀ j, b j ∉ s :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => ν)
        (measure_eq_zero_iff_ae_notMem.1 (hac h0))
    refine measure_eq_zero_iff_ae_notMem.2 (h3.mono fun b hb hbs => ?_)
    have : Nonempty (Fin (Fintype.card ι - 1)) := ⟨⟨0, hN⟩⟩
    obtain ⟨j, hj⟩ := exists_orderStat_eq le_rfl Fintype.card_pos b
    exact hb j (hj ▸ hbs)
  have hmem : ∀ᵐ y ∂ρ, y ∈ Set.Icc (0 : ℝ) 1 := orderStat_ae_mem h2.mem le_rfl hN
  have key : ∀ (φ : ℝ → ℝ) {x : ℝ}, 0 ≤ x →
      ∫ y in Set.Iio x, φ y ∂ρ = ∫ y in (0 : ℝ)..x, φ y * (ρ.rnDeriv volume y).toReal := by
    intro φ x hx
    have h0 : ρ {0} = 0 := hρac Real.volume_singleton
    have h3 : ∫ y in Set.Iio x, φ y ∂ρ = ∫ y in Set.Ioo 0 x, φ y ∂ρ := by
      refine setIntegral_congr_set ?_
      filter_upwards [hmem, measure_eq_zero_iff_ae_notMem.1 h0] with y hy hy0
      exact propext ⟨fun h => ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), h⟩, fun h => h.2⟩
    rw [h3, ← setIntegral_rnDeriv_smul hρac measurableSet_Ioo, intervalIntegral.integral_of_le hx,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, mul_comm]
  refine ⟨fun y => (ρ.rnDeriv volume y).toReal, (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun y => ENNReal.toReal_nonneg, fun x hx => ⟨?_, fun i => ?_⟩⟩
  · have h3 := key (fun _ => 1) hx.1
    simp only [one_mul] at h3
    rw [← h3, setIntegral_const, smul_eq_mul, mul_one, (claim_4_2_b h hx.2).1, ← hν,
      ← h2.real_Iic, ← orderStatCDF_one ν hN, orderStatCDF, ← hρ]
    refine (measureReal_congr ?_).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hρac (Real.volume_singleton (a := x)))]
      with y hy
    exact propext ⟨fun h => Set.mem_Iic.2 (le_of_lt h), fun h => lt_of_le_of_ne h hy⟩
  · have e : secondBudgetBid (x, 1) = x := min_eq_left hx.2
    rw [budgetPayment_eq (secondPrice_isMeasurable 0) measurable_secondBudgetBid.aemeasurable, e,
      h2.payment_eq i hx.1]
    exact key (fun y => y) hx.1

/-! ### Expected revenue, (4.12) -/

/-- The expected revenue of the seller, if the bidders follow the strategy `B` and nobody
defaults. -/
noncomputable def budgetRevenue (A : Format ι) (μ : Measure (ℝ × ℝ)) (B : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y, A.revenueAt (fun j => B (y j)) ∂(Measure.pi fun _ : ι => μ)

omit [DecidableEq ι] in
theorem budgetRevenue_eq [IsProbabilityMeasure μ] {A : Format ι} (hA : A.IsMeasurable)
    {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ) :
    budgetRevenue A μ B = A.expRevenue (fun _ => μ.map B) (fun _ y => y) :=
  integral_bids hB hA.revenueAt

/-- The expected revenue is the sum of the ex ante expected payments of the bidders, in both
auctions. -/
theorem budgetRevenue_eq_sum [Nontrivial ι] [IsProbabilityMeasure μ] {A : Format ι}
    (hA : A = firstPrice ι 0 ∨ A = secondPrice ι 0) {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ)
    (hν : IsBidLaw (μ.map B)) :
    budgetRevenue A μ B = ∑ i, ∫ t, budgetPayment A μ B i (B t) ∂μ := by
  have := hν.prob
  have hAm : A.IsMeasurable := by
    rcases hA with rfl | rfl
    · exact firstPrice_isMeasurable 0
    · exact secondPrice_isMeasurable 0
  have hint : ∀ i, Integrable (fun y : ι → ℝ => A.payment (fun j => y j) i)
      (Measure.pi fun _ : ι => μ.map B) := fun i => by
    refine Integrable.of_bound (hAm.payment i).aestronglyMeasurable 1 ?_
    filter_upwards [hν.ae_mem] with y hy
    have h1 : 0 ≤ A.payment y i ∧ A.payment y i ≤ |y i| := by
      rcases hA with rfl | rfl
      · exact (payment_bounds y i).1
      · exact (payment_bounds y i).2
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
    exact h1.2.trans ((abs_of_nonneg (hy i).1).trans_le (hy i).2)
  rw [budgetRevenue_eq hAm hB, Format.expRevenue_eq_sum hAm (β := fun _ y => y)
    (fun _ => aemeasurable_id) hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (Format.integral_payment_eq hAm (β := fun _ y => y) (fun _ => aemeasurable_id) i
    (hint i)).1
  rw [integral_map hB h2.aestronglyMeasurable]
  simp only [budgetPayment_eq hAm hB]

/-- **(4.12)** (Krishna, p. 44), corrected. The expected revenue of the second-price auction is
`E[Y₂]`, where `Y₂` is the second-highest of `N` draws from `F^II`, the law of `min{X, W}`. The ex
ante expected payment `R` of each bidder satisfies `N R = E[Y₂]`. -/
theorem equation_4_12 [Nontrivial ι] (h : IsTypeLaw μ) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
        ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) ∧
      ∀ i : ι, Fintype.card ι *
          ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) ∂μ =
        ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
  have := h.prob
  have hA := secondPrice_isMeasurable (ι := ι) 0
  have hB := measurable_secondBudgetBid.aemeasurable (μ := μ)
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have e1 : budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
      ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
    rw [budgetRevenue_eq hA hB, ← map_orderStat_pi (ι := ι) _ rfl 2, integral_map (f := fun y => y)
      (measurable_orderStat 2).aemeasurable measurable_id.aestronglyMeasurable]
    exact integral_congr_ae (h2.ae_mem.mono fun y hy => secondPrice_revenueAt y fun j => (hy j).1)
  refine ⟨e1, fun i => ?_⟩
  rw [← e1, budgetRevenue_eq_sum (Or.inr rfl) hB h2]
  have h3 : ∀ k : ι, ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid k (secondBudgetBid t)
      ∂μ = ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) ∂μ :=
    fun k => integral_congr_ae (h.mem.mono fun t ht => by
      have h4 : 0 ≤ secondBudgetBid t := le_min ht.1.1 ht.2.1
      simp only [budgetPayment_eq hA hB, h2.payment_eq _ h4])
  simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **(4.12)** (Krishna, p. 44) is false as printed. There `R^II = ∫ m^II(x'', 1) f^II(x'') dx''` is
"the ex ante expected payment of a bidder", and is said to equal `E[Y₂]`. The two are never equal:
the factor `N` that (2.7) has is missing. -/
theorem equation_4_12_printed_false [Nontrivial ι] (h : IsTypeLaw μ) (i : ι) :
    ∫ t, budgetPayment (secondPrice ι 0) μ secondBudgetBid i (secondBudgetBid t) ∂μ <
      ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  have hN : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  have e := (equation_4_12 (ι := ι) h).2 i
  have := isProbabilityMeasure_orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2
  have hmem := orderStat_ae_mem h2.mem (k := 2) (by norm_num) (Fintype.one_lt_card (α := ι))
  have hpos : 0 < ∫ y, y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2) := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hmem.mono fun y hy => hy.1)) fun e0 => ?_
    have h3 := (integral_eq_zero_iff_of_nonneg_ae (hmem.mono fun y hy => hy.1)
      (integrable_id_of_unit hmem)).1 e0.symm
    have h4 : ∀ᵐ y ∂(orderStatLaw (μ.map secondBudgetBid) (Fintype.card ι) 2), y ≠ 0 := by
      refine (ae_map_iff (measurable_orderStat 2).aemeasurable
        (measurableSet_singleton 0).compl).2 ?_
      filter_upwards [h2.ae_ne 0] with b hb
      obtain ⟨j, hj⟩ := exists_orderStat_eq (k := 2) (by norm_num)
        ((Fintype.one_lt_card (α := ι)).trans_eq (Fintype.card_fin _).symm) b
      exact hj ▸ hb j
    obtain ⟨y, hy1, hy2⟩ := (h3.and h4).exists
    exact hy2 hy1
  nlinarith

/-- **p. 45** (Krishna): the hypothetical situation in which the value of each bidder is
`Z = min{X, W}` and there are no budgets.

* With truthful bids the second-price auction gives the seller the same expected revenue as the
  original second-price auction, because "bids in the two are identical for every realization".
* If `Z` has a distribution `D` of the kind considered in Chapter 2, the first-price auction
  without budgets has this expected revenue `R` too. -/
theorem claim_4_2_e [Nontrivial ι] (h : IsTypeLaw μ) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
        (secondPrice ι 0).expRevenue (fun _ => μ.map fun t => min t.1 t.2) (fun _ z => z) ∧
      ∀ D : ValueDist, D.law = μ.map (fun t => min t.1 t.2) →
        (firstPrice ι 0).expRevenue (fun _ => D.law)
            (fun _ => firstPriceBid D (Fintype.card ι)) =
          budgetRevenue (secondPrice ι 0) μ secondBudgetBid := by
  have := h.prob
  have e := budgetRevenue_eq (secondPrice_isMeasurable (ι := ι) 0)
    (measurable_secondBudgetBid.aemeasurable (μ := μ))
  refine ⟨e, fun D hD => ?_⟩
  rw [(proposition_2_3 (ι := ι) D).1, e, hD]
  rfl

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first-price auction with budget constraints

Krishna, *Auction Theory*, §4.2.2 (pp. 44-45), (4.13)-(4.15).

`IsBudgetEq ι δ μ β` says that `B^I(x, w) = min{β(x), w}`, with `β` strictly increasing, is a
symmetric equilibrium of the first-price auction. The book replaces the type `(x, w)` by the type
`(x', 1)` with `β(x') = min{β(x), w}`, and finds the expected revenue `E[Y₂]`, where `Y₂` is the
second-highest of `N` draws from `F^I`. It assumes that `x'` exists and that `F^I` has a density.

Neither is needed. `equalValue β b` is the largest value `z ∈ [0, 1]` at which `min{β(z), 1} ≤ b`.
It is `x'` if the latter exists (`equation_4_13_equal_type`), and in all cases the equilibrium
conditions imply that the bid `b = min{β(x), w}` gives type `(x', 1)` his equilibrium payoff
(`BudgetOptimal.payoff_equalValue`). With the envelope theorem of Chapter 3 this gives (4.15)
(`equation_4_15`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

/-! ### The equilibrium conditions -/

/-- The equilibrium conditions of the first-price auction in terms of the probability `P(b)` that
the bid `b` wins: each type `(x, w)` prefers `min{β(x), w}` to all bids `b ∈ [0, w]`. -/
structure BudgetOptimal (P β : ℝ → ℝ) : Prop where
  mono : Monotone P
  nonneg : ∀ b, 0 ≤ P b
  le_one : ∀ b, P b ≤ 1
  top : P 1 = 1
  strictMono : StrictMonoOn β (Set.Icc 0 1)
  bid_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x
  opt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc 0 w,
    P b * (x - b) ≤ P (min (β x) w) * (x - min (β x) w)

/-- The bid `min{β(x), 1}` of type `(x, 1)`. -/
noncomputable def richBid (β : ℝ → ℝ) (x : ℝ) : ℝ := min (β x) 1

/-- The value `x'` of a type `(x', 1)` whose bid is `b`: the largest value in `[0, 1]` at which the
bid of the unconstrained type is at most `b`. -/
noncomputable def equalValue (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  sSup {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ b}

theorem equalValue_bdd (β : ℝ → ℝ) (b : ℝ) :
    BddAbove {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ b} := ⟨1, fun _ hz => hz.1.2⟩

theorem equalValue_mem (β : ℝ → ℝ) (b : ℝ) : equalValue β b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sSup_nonneg fun _ hz => hz.1.1, Real.sSup_le (fun _ hz => hz.1.2) zero_le_one⟩

theorem le_equalValue {β : ℝ → ℝ} {b z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (h : richBid β z ≤ b) :
    z ≤ equalValue β b := le_csSup (equalValue_bdd β b) ⟨hz, h⟩

theorem equalValue_mono (β : ℝ → ℝ) : Monotone (equalValue β) := fun _ b hab =>
  Real.sSup_le (fun _ hz => le_equalValue hz.1 (hz.2.trans hab)) (equalValue_mem β b).1

namespace BudgetOptimal

variable {P β : ℝ → ℝ}

theorem rich_mem (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    richBid β x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (h.bid_nonneg x hx) zero_le_one, min_le_right _ _⟩

/-- The payoff of type `(x, 1)` is at least that from every bid in `[0, 1]`. -/
theorem rich_opt (h : BudgetOptimal P β) {x b : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    P b * (x - b) ≤ P (richBid β x) * (x - richBid β x) :=
  h.opt x hx 1 ⟨zero_le_one, le_rfl⟩ b hb

theorem payoff_nonneg (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ P (richBid β x) * (x - richBid β x) := by
  have := h.rich_opt hx ⟨le_rfl, zero_le_one⟩
  rw [sub_zero] at this
  exact (mul_nonneg (h.nonneg 0) hx.1).trans this

/-- **p. 44** (Krishna): a type that wins with positive probability does not bid more than his
value. -/
theorem rich_le (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hP : 0 < P (richBid β x)) : richBid β x ≤ x :=
  sub_nonneg.1 (nonneg_of_mul_nonneg_right (h.payoff_nonneg hx) hP)

theorem rich_strictMono (h : BudgetOptimal P β) : StrictMonoOn (richBid β) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases lt_or_ge (β x) 1 with h1 | h1
  · rw [richBid, min_eq_left h1.le]
    exact lt_min (h.strictMono hx hy hxy) h1
  · have h2 : richBid β x = 1 := min_eq_right h1
    have h3 := h.rich_le hx (by rw [h2, h.top]; exact one_pos)
    rw [h2] at h3
    linarith [hy.2]

/-- The increment of the equilibrium payoff of the unconstrained types. -/
theorem payoff_increment (h : BudgetOptimal P β) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    P (richBid β x) * (y - x) ≤ P (richBid β y) * (y - richBid β y) -
      P (richBid β x) * (x - richBid β x) := by
  have := h.rich_opt hy (h.rich_mem hx)
  linarith

theorem payoff_zero (h : BudgetOptimal P β) :
    P (richBid β 0) * (0 - richBid β 0) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine le_antisymm (mul_nonpos_of_nonneg_of_nonpos (h.nonneg _) ?_) (h.payoff_nonneg h0)
  linarith [(h.rich_mem h0).1]

/-- **The envelope formula**: the equilibrium payoff of type `(x, 1)` is `∫₀ˣ G^I`. -/
theorem payoff_eq_integral (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    P (richBid β x) * (x - richBid β x) = ∫ t in (0 : ℝ)..x, P (richBid β t) := by
  have hsub : Set.Icc 0 x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hx.2
  have := envelope_formula (P := fun t => P (richBid β t))
    (U := fun t => P (richBid β t) * (t - richBid β t)) hx.1
    fun s hs t ht => h.payoff_increment (hsub hs) (hsub ht)
  rw [← this]
  simp only [h.payoff_zero, sub_zero]

/-- A bid below that of type `(z, 1)` belongs to a value of at most `z`. -/
theorem equalValue_le (h : BudgetOptimal P β) {b z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hb : b < richBid β z) : equalValue β b ≤ z :=
  Real.sSup_le (fun _ hy => le_of_not_gt fun hzy =>
    absurd (h.rich_strictMono hz hy.1 hzy) (not_lt.2 (hy.2.trans hb.le))) hz.1

theorem equalValue_rich (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    equalValue β (richBid β x) = x :=
  le_antisymm (Real.sSup_le (fun _ hy => (h.rich_strictMono.le_iff_le hy.1 hx).1 hy.2) hx.1)
    (le_equalValue hx le_rfl)

/-- The bid `b = min{β(x), w}` gives the unconstrained type with the value `x' = equalValue β b` his
equilibrium payoff. This is what the book obtains from `β(x') = min{β(x), w}`. -/
theorem payoff_equalValue (h : BudgetOptimal P β) {x w : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    P (min (β x) w) * (equalValue β (min (β x) w) - min (β x) w) =
      P (richBid β (equalValue β (min (β x) w))) *
        (equalValue β (min (β x) w) - richBid β (equalValue β (min (β x) w))) := by
  rcases le_or_gt (richBid β x) w with hcw | hcw
  · have hb : min (β x) w = richBid β x := by
      refine le_antisymm (le_min (min_le_left _ _) ((min_le_right _ _).trans hw.2)) (le_min ?_ hcw)
      exact min_le_left _ _
    rw [hb, h.equalValue_rich hx]
  · have hβw : w < β x := hcw.trans_le (min_le_left _ _)
    rw [min_eq_right hβw.le]
    set s := equalValue β w with hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := equalValue_mem β w
    have hsx : s ≤ x := h.equalValue_le hx hcw
    refine le_antisymm (h.rich_opt hsI hw) ?_
    rcases Set.eq_empty_or_nonempty {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ w} with he | hne
    · -- no unconstrained type bids at most `w`
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hs0 : s = 0 := by rw [hs, equalValue, he, Real.sSup_empty]
      have h1 : w < richBid β 0 := not_le.1 fun hle => by
        have : (0 : ℝ) ∈ {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ w} := ⟨h0, hle⟩
        rw [he] at this; exact this
      have h2 : P (richBid β 0) = 0 := by
        refine (mul_eq_zero.1 h.payoff_zero).resolve_right fun e => ?_
        linarith [hw.1]
      have h3 : P w = 0 := le_antisymm (h2 ▸ h.mono h1.le) (h.nonneg w)
      rw [hs0, h2, h3, zero_mul, zero_mul]
    · -- the constrained types with values just above `s` prefer `w` to the lower bids
      have key : ∀ z ∈ Set.Icc (0 : ℝ) 1, richBid β z ≤ w →
          P (richBid β z) * (z - richBid β z) ≤ P w * (s - w) := by
        intro z hz hzw
        have h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, w < β y →
            P (richBid β z) * (y - richBid β z) - P w * (y - w) ≤ 0 := fun y hy hwy => by
          have := h.opt y hy w hw _ ⟨(h.rich_mem hz).1, hzw⟩
          rw [min_eq_right hwy.le] at this
          linarith
        have h2 : P (richBid β z) * (s - richBid β z) - P w * (s - w) ≤ 0 := by
          rcases hsx.eq_or_lt with e | hlt
          · rw [e]; exact h1 x hx hβw
          · have hc : Continuous fun y => P (richBid β z) * (y - richBid β z) - P w * (y - w) := by
              fun_prop
            refine le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi s) (x := s)) ?_
            filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
            have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hsI.1.trans hy.1.le, hy.2.le.trans hx.2⟩
            refine h1 y hyI (lt_of_not_ge fun hle => ?_)
            exact absurd (le_equalValue hyI ((min_le_left _ _).trans hle)) (not_le.2 hy.1)
        have h3 := mul_nonneg (h.nonneg (richBid β z)) (sub_nonneg.2 (le_equalValue hz hzw))
        linarith
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨z, hz, hzε⟩ := exists_lt_of_lt_csSup hne (sub_lt_self s hε)
      have h1 := key z hz.1 hz.2
      have h2 := h.payoff_increment hsI hz.1
      have h3 : P (richBid β s) * (s - z) ≤ s - z :=
        mul_le_of_le_one_left (sub_nonneg.2 (le_equalValue hz.1 hz.2)) (h.le_one _)
      linarith

end BudgetOptimal

/-! ### The equilibrium -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ℝ × ℝ)} {δ : ℝ} {β : ℝ → ℝ}

/-- **(4.13)** (Krishna, p. 44): the strategy `B^I(x, w) = min{β(x), w}`. -/
noncomputable def firstBudgetBid (β : ℝ → ℝ) (t : ℝ × ℝ) : ℝ := min (β t.1) t.2

variable (ι) in
/-- **p. 44** (Krishna): the first-price auction has an equilibrium in which all bidders follow
`B^I(x, w) = min{β(x), w}`, with a strictly increasing `β`. At every type in `[0, 1]²` the bid is
optimal against all bids. -/
structure IsBudgetEq (δ : ℝ) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (β : ℝ → ℝ) : Prop where
  isEq : (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).IsBNEOn
    (fun _ => typeSquare) fun _ => firstBudgetBid β
  strictMono : StrictMonoOn β (Set.Icc 0 1)
  nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x

theorem aemeasurable_firstBudgetBid (h : IsTypeLaw μ) (hβ : MonotoneOn β (Set.Icc 0 1)) :
    AEMeasurable (firstBudgetBid β) μ := by
  have hm : Monotone fun x => β (max 0 (min x 1)) := fun a b hab =>
    hβ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      (max_le_max le_rfl (min_le_min hab le_rfl))
  refine ⟨fun t => min (β (max 0 (min t.1 1))) t.2,
    (hm.measurable.comp measurable_fst).min measurable_snd, h.mem.mono fun t ht => ?_⟩
  simp only [firstBudgetBid, min_eq_left ht.1.2, max_eq_right ht.1.1]

/-- The bids have a law on `[0, 1]` without atoms. -/
theorem isBidLaw_firstBudgetBid (h : IsTypeLaw μ) (hβ : StrictMonoOn β (Set.Icc 0 1))
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) : IsBidLaw (μ.map (firstBudgetBid β)) := by
  have := h.prob
  have hB := aemeasurable_firstBudgetBid h hβ.monotoneOn
  refine ⟨(Measure.isProbabilityMeasure_map_iff hB).2 inferInstance, ?_, fun c => ?_⟩
  · refine (ae_map_iff hB measurableSet_Icc).2 (h.mem.mono fun t ht => ?_)
    exact ⟨le_min (h0 _ ht.1) ht.2.1, (min_le_right _ _).trans ht.2.2⟩
  · rw [Measure.map_apply_of_aemeasurable hB (measurableSet_singleton c)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    have h1 : ∀ᵐ t ∂μ, t.1 ∈ Set.Icc (0 : ℝ) 1 → β t.1 ≠ c := by
      by_cases hc : ∃ x ∈ Set.Icc (0 : ℝ) 1, β x = c
      · obtain ⟨x, hx, hxc⟩ := hc
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.value_null x)] with t ht htI he
        exact ht (hβ.injOn htI hx (he.trans hxc.symm))
      · exact Eventually.of_forall fun t ht he => hc ⟨t.1, ht, he⟩
    filter_upwards [h.mem, h1, measure_eq_zero_iff_ae_notMem.1 (h.budget_null c)]
      with t ht ht1 ht2 he
    have he' : min (β t.1) t.2 = c := he
    rcases min_choice (β t.1) t.2 with e | e
    · exact ht1 ht.1 (e.symm.trans he')
    · exact ht2 (e.symm.trans he')

/-- The interim payoff in the first-price auction. The bid `b` wins with probability
`Prob[B^I < b]^{N-1}`. If `b` exceeds the budget the winner defaults. -/
theorem firstPrice_budget_interim (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : StrictMonoOn β (Set.Icc 0 1)) (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) (i : ι)
    (t : ℝ × ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
        (fun _ => firstBudgetBid β) i t b =
      (μ.map (firstBudgetBid β)).real (Set.Iio b) ^ (Fintype.card ι - 1) *
        if b ≤ t.2 then t.1 - b else -δ := by
  have hB := aemeasurable_firstBudgetBid h hβ.monotoneOn
  have hν := isBidLaw_firstBudgetBid h hβ h0
  rw [budgetGame_interim (firstPrice_isMeasurable 0) δ hB, ← hν.winChance_eq i hb, integral_bids hB
    (Φ := fun y => budgetPayoff (firstPrice ι 0) δ (Function.update y i b) i t)
    ((measurable_budgetPayoff (firstPrice_isMeasurable 0) δ i t).comp measurable_update_left),
    winChance, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [budgetPayoff, firstPrice]

/-- An equilibrium satisfies the conditions `BudgetOptimal`. -/
theorem IsBudgetEq.budgetOptimal [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) :
    BudgetOptimal (fun b => (μ.map (firstBudgetBid β)).real (Set.Iio b) ^ (Fintype.card ι - 1))
      β := by
  have hν := isBidLaw_firstBudgetBid h hβ.strictMono hβ.nonneg
  have := hν.prob
  refine ⟨fun a b hab => ?_, fun b => pow_nonneg measureReal_nonneg _,
    fun b => pow_le_one₀ measureReal_nonneg measureReal_le_one, ?_, hβ.strictMono, hβ.nonneg, ?_⟩
  · exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Set.Iio_subset_Iio hab)) _
  · have : (μ.map (firstBudgetBid β)).real (Set.Iio 1) = 1 := by
      rw [← hν.real_Iic]
      exact (measureReal_congr (hν.mem.mono fun y hy =>
        propext ⟨fun _ => trivial, fun _ => Set.mem_Iic.2 hy.2⟩)).trans probReal_univ
    simp only [this, one_pow]
  · intro x hx w hw b hb
    have h1 := hβ.isEq (Classical.arbitrary ι) (x, w) ⟨hx, hw⟩ b
    have h2 : 0 ≤ min (β x) w := le_min (hβ.nonneg x hx) hw.1
    change _ ≤ (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
      (fun _ => firstBudgetBid β) _ (x, w) (min (β x) w) at h1
    rw [firstPrice_budget_interim h hβ.strictMono hβ.nonneg _ _ hb.1,
      firstPrice_budget_interim h hβ.strictMono hβ.nonneg _ _ h2] at h1
    simpa only [hb.2, min_le_right, ↓reduceIte] using h1

/-- Conversely, the conditions `BudgetOptimal` are sufficient. -/
theorem isBudgetEq_of_budgetOptimal (hδ : 0 ≤ δ) (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hP : BudgetOptimal
      (fun b => (μ.map (firstBudgetBid β)).real (Set.Iio b) ^ (Fintype.card ι - 1)) β) :
    IsBudgetEq ι δ μ β := by
  refine ⟨fun i t ht b => ?_, hP.strictMono, hP.bid_nonneg⟩
  have h2 : 0 ≤ min (β t.1) t.2 := le_min (hP.bid_nonneg _ ht.1) ht.2.1
  have hB := aemeasurable_firstBudgetBid h hP.strictMono.monotoneOn
  have h3 : 0 ≤ (μ.map (firstBudgetBid β)).real (Set.Iio (min (β t.1) t.2)) ^
      (Fintype.card ι - 1) * (t.1 - min (β t.1) t.2) := by
    refine le_trans ?_ (hP.opt _ ht.1 _ ht.2 0 ⟨le_rfl, ht.2.1⟩)
    exact mul_nonneg (hP.nonneg 0) (by linarith [ht.1.1])
  change _ ≤ (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
    (fun _ => firstBudgetBid β) i t (min (β t.1) t.2)
  rw [firstPrice_budget_interim h hP.strictMono hP.bid_nonneg i t h2]
  simp only [min_le_right, ↓reduceIte]
  rcases lt_or_ge b 0 with hb | hb
  · refine le_trans (le_of_eq ?_) h3
    rw [budgetGame_interim (firstPrice_isMeasurable 0) δ hB]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have : winProb 0 (Function.update (fun j => firstBudgetBid β (y j)) i b) i = 0 :=
      winProb_of_lt_reserve (by rwa [Function.update_self])
    simp [budgetPayoff, firstPrice, this]
  · rw [firstPrice_budget_interim h hP.strictMono hP.bid_nonneg i t hb]
    split_ifs with hbw
    · exact hP.opt _ ht.1 _ ht.2 b ⟨hb, hbw⟩
    · exact (mul_nonpos_of_nonneg_of_nonpos (hP.nonneg b) (neg_nonpos.2 hδ)).trans h3

/-! ### The type `(x', 1)` and `F^I` -/

/-- **p. 44** (Krishna): "for every type `(x, w)` define `x'` to be a value such that
`β(x') = min{β(x), w}`". If `β` is continuous such an `x'` exists for each type with `w ≥ β(0)`,
and it is `equalValue β (min{β(x), w})`; types `(x, w)` and `(x', 1)` make the same bid. -/
theorem equation_4_13_equal_type {P : ℝ → ℝ} (hP : BudgetOptimal P β)
    (hc : ContinuousOn β (Set.Icc 0 1)) {t : ℝ × ℝ} (ht : t ∈ typeSquare) (hw : β 0 ≤ t.2) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, β x' = min (β t.1) t.2 ∧
      x' = equalValue β (firstBudgetBid β t) ∧
      firstBudgetBid β (x', 1) = firstBudgetBid β t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨x', hx', he⟩ := intermediate_value_Icc ht.1.1
    (hc.mono (Set.Icc_subset_Icc_right ht.1.2))
    ⟨le_min (hP.strictMono.monotoneOn h0 ht.1 ht.1.1) hw, min_le_left (β t.1) t.2⟩
  have hI : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨hx'.1, hx'.2.trans ht.1.2⟩
  have h1 : richBid β x' = firstBudgetBid β t := by
    rw [richBid, he]
    exact min_eq_left ((min_le_right _ _).trans ht.2.2)
  exact ⟨x', hI, he, by rw [← h1, hP.equalValue_rich hI], h1⟩

/-- **(4.14)** and **p. 45** (Krishna): `F^I(z)`, the probability that type `(z, 1)` outbids one
other bidder, is the distribution function of `x'`, up to the convention at jumps:
`Prob[x' < z] ≤ F^I(z) ≤ Prob[x' ≤ z]`. -/
theorem equation_4_14 (h : IsTypeLaw μ) {P : ℝ → ℝ} (hP : BudgetOptimal P β) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    outbidProb μ (firstBudgetBid β) z =
        (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ∧
      μ.real {t | equalValue β (firstBudgetBid β t) < z} ≤ outbidProb μ (firstBudgetBid β) z ∧
      outbidProb μ (firstBudgetBid β) z ≤ μ.real {t | equalValue β (firstBudgetBid β t) ≤ z} := by
  have := h.prob
  have hB := aemeasurable_firstBudgetBid h hP.strictMono.monotoneOn
  refine ⟨?_, measureReal_mono fun t ht => ?_, measureReal_mono fun t ht => ?_⟩
  · rw [measureReal_def, Measure.map_apply_of_aemeasurable hB measurableSet_Iio]
    rfl
  · change firstBudgetBid β t < richBid β z
    exact not_le.1 fun hle => absurd (le_equalValue hz hle) (not_le.2 ht)
  · exact hP.equalValue_le hz ht

/-! ### Revenue, (4.15) -/

omit [DecidableEq ι] in
/-- The sum of the values `x'` of the winners is the highest `x'`. -/
theorem sum_winProb_equalValue [Nonempty ι] (β : ℝ → ℝ) {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∑ i, winProb 0 b i * equalValue β (b i) = orderStat 1 fun j => equalValue β (b j) := by
  have h : ∀ i, winProb 0 b i * equalValue β (b i) =
      winProb 0 b i * orderStat 1 fun j => equalValue β (b j) := fun i => by
    by_cases hi : i ∈ winners 0 b
    · rw [orderStat_one_eq_of_forall_le (i := i) fun j =>
        equalValue_mono β ((mem_winners.1 hi).2 j)]
    · rw [winProb_of_notMem hi, zero_mul, zero_mul]
  simp only [h]
  rw [← Finset.sum_mul, sum_winProb ⟨Classical.arbitrary ι, hb _⟩, one_mul]

/-- **(4.15)** (Krishna, p. 45): `E[R^I] = E[Y₂]`, where `Y₂` is the second-highest of `N` draws
from `F^I`, the law of `x'`. The second formula is in terms of the probabilities `F^I(t)`. -/
theorem equation_4_15 [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) :
    budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) =
        ∫ y, y ∂(orderStatLaw (μ.map fun t => equalValue β (firstBudgetBid β t))
          (Fintype.card ι) 2) ∧
      budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) =
        ∫ t in (0 : ℝ)..1, secondTail (Fintype.card ι) (outbidProb μ (firstBudgetBid β) t) := by
  have hP := hβ.budgetOptimal h
  have hB := aemeasurable_firstBudgetBid h hβ.strictMono.monotoneOn
  have hν := isBidLaw_firstBudgetBid h hβ.strictMono hβ.nonneg
  have hF : ∀ z ∈ Set.Icc (0 : ℝ) 1, outbidProb μ (firstBudgetBid β) z =
      (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) :=
    fun z hz => (equation_4_14 h hP hz).1
  set ν := μ.map (firstBudgetBid β) with hνdef
  have hνp := hν.prob
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set N := Fintype.card ι
  set s := equalValue β with hs
  have hsm : Measurable s := (equalValue_mono β).measurable
  have hsm' : AEMeasurable (fun t => s (firstBudgetBid β t)) μ := hsm.comp_aemeasurable hB
  set P : ℝ → ℝ := fun b => ν.real (Set.Iio b) ^ (N - 1) with hPdef
  have hlaw : μ.map (fun t => s (firstBudgetBid β t)) = ν.map s :=
    (AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hB).symm
  set ν' := ν.map s with hν'
  have hν'p : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have hν'mem : ∀ᵐ y ∂ν', y ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hsm.aemeasurable measurableSet_Icc).2
      (Eventually.of_forall fun b => equalValue_mem β b)
  -- integrability of bounded functions of the bids
  have hbdd : ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ᵐ b ∂ν, |φ b| ≤ 1) → Integrable φ ν :=
    fun hφ hb => Integrable.of_bound hφ.aestronglyMeasurable 1 hb
  have hPm : Measurable P := hP.mono.measurable
  have hPabs : ∀ b y : ℝ, |y| ≤ 1 → |P b * y| ≤ 1 := fun b y hy => by
    rw [abs_mul, abs_of_nonneg (hP.nonneg b)]
    exact (mul_le_of_le_one_left (abs_nonneg y) (hP.le_one b)).trans hy
  have habs : ∀ y ∈ Set.Icc (0 : ℝ) 1, |y| ≤ 1 := fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2
  have i1 : Integrable (fun b => P b * b) ν :=
    hbdd (hPm.mul measurable_id) (hν.mem.mono fun b hb => hPabs b b (habs b hb))
  have i2 : Integrable (fun b => P b * s b) ν :=
    hbdd (hPm.mul hsm) (Eventually.of_forall fun b => hPabs b _ (habs _ (equalValue_mem β b)))
  -- a payment rule under which the winner pays `x'`
  set A : Format ι := ⟨0, fun b i => s (b i), fun _ _ => 0⟩ with hA
  have hAm : A.IsMeasurable :=
    ⟨fun i => hsm.comp (measurable_pi_apply i), fun _ => measurable_const⟩
  have hApay : ∀ (b : ι → ℝ) i, A.payment b i = winProb 0 b i * s (b i) := fun b i => by
    simp [hA, Format.payment]
  have hwin : ∀ (b : ι → ℝ) (i : ι) (y : ℝ), |y| ≤ 1 → |winProb 0 b i * y| ≤ 1 :=
    fun b i y hy => by
      rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg y) (winProb_le_one _ _ _)).trans hy
  have r1 : (firstPrice ι 0).expRevenue (fun _ => ν) (fun _ y => y) = N * ∫ b, P b * b ∂ν := by
    rw [Format.expRevenue_eq_sum (firstPrice_isMeasurable 0) (β := fun _ y => y)
      (fun _ => aemeasurable_id) fun i => ?_]
    · have : ∀ i : ι, ∫ b, (firstPrice ι 0).interimPayment (fun _ => ν) (fun _ y => y) i b ∂ν =
          ∫ b, P b * b ∂ν := fun i => integral_congr_ae (hν.mem.mono fun b hb => by
        simp only [firstPrice_interimPayment, hν.winChance_eq i hb.1]; rfl)
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    · refine Integrable.of_bound
        ((firstPrice_isMeasurable 0).payment i).aestronglyMeasurable 1 ?_
      filter_upwards [hν.ae_mem] with y hy
      rw [firstPrice_payment]
      exact hwin _ i _ (habs _ (hy i))
  have r2 : A.expRevenue (fun _ => ν) (fun _ y => y) = N * ∫ b, P b * s b ∂ν := by
    rw [Format.expRevenue_eq_sum hAm (β := fun _ y => y) (fun _ => aemeasurable_id) fun i => ?_]
    · have : ∀ i : ι, ∫ b, A.interimPayment (fun _ => ν) (fun _ y => y) i b ∂ν =
          ∫ b, P b * s b ∂ν := fun i => integral_congr_ae (hν.mem.mono fun b hb => by
        simp only [Format.interimPayment, hApay, Function.update_self]
        rw [integral_mul_const]
        change winChance 0 (fun _ : ι => ν) (fun _ y => y) i b * s b = _
        rw [hν.winChance_eq i hb.1])
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    · refine Integrable.of_bound (hAm.payment i).aestronglyMeasurable 1
        (Eventually.of_forall fun y => ?_)
      rw [hApay]
      exact hwin _ i _ (habs _ (equalValue_mem β _))
  -- the highest `x'`
  have r3 : A.expRevenue (fun _ => ν) (fun _ y => y) = ∫ y, y ∂(orderStatLaw ν' N 1) := by
    have h1 : A.expRevenue (fun _ => ν) (fun _ y => y) =
        ∫ y : ι → ℝ, orderStat 1 (fun j => s (y j)) ∂(Measure.pi fun _ : ι => ν) := by
      refine integral_congr_ae (hν.ae_mem.mono fun y hy => ?_)
      simp only [Format.revenueAt, hApay]
      exact sum_winProb_equalValue β fun j => (hy j).1
    have hpi : Measurable fun (y : ι → ℝ) j => s (y j) :=
      measurable_pi_iff.2 fun j => hsm.comp (measurable_pi_apply j)
    rw [h1, ← map_orderStat_pi (ι := ι) ν' rfl 1, integral_map (f := fun y => y)
      (measurable_orderStat 1).aemeasurable measurable_id.aestronglyMeasurable, hν',
      ← Measure.pi_map_pi fun _ => hsm.aemeasurable]
    exact (integral_map hpi.aemeasurable (measurable_orderStat 1).aestronglyMeasurable).symm
  -- the probabilities `Q(u) = G^I(u)`, extended to a monotone function
  set Q : ℝ → ℝ := fun u => P (richBid β (max 0 (min u 1))) with hQ
  have hcl : ∀ u : ℝ, max 0 (min u 1) ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclI : ∀ u ∈ Set.Icc (0 : ℝ) 1, max 0 (min u 1) = u := fun u hu => by
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hQmono : Monotone Q := fun a b hab => hP.mono
    (hP.rich_strictMono.monotoneOn (hcl a) (hcl b) (max_le_max le_rfl (min_le_min hab le_rfl)))
  have hQ0 : ∀ u, 0 ≤ Q u := fun u => hP.nonneg _
  have hQ1 : ∀ u, Q u ≤ 1 := fun u => hP.le_one _
  set K : ℝ → ℝ := fun u => ν'.real (Set.Iic u) with hK
  have hKmono : Monotone K := fun a b hab => measureReal_mono (Set.Iic_subset_Iic.2 hab)
  have hKeq : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      outbidProb μ (firstBudgetBid β) u = K u := by
    filter_upwards [meas_le_ae_eq_meas_lt ν' (volume : Measure ℝ) fun y => y] with u hu huI
    obtain ⟨-, h1, h2⟩ := equation_4_14 h hP huI
    have e1 : ∀ S : Set ℝ, MeasurableSet S →
        μ.real {t | equalValue β (firstBudgetBid β t) ∈ S} = ν'.real S := fun S hS => by
      rw [← hlaw, measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hsm' hS]
      rfl
    have e2 := e1 (Set.Iio u) measurableSet_Iio
    have e3 := e1 (Set.Iic u) measurableSet_Iic
    have e4 : ν'.real (Set.Iio u) = ν'.real (Set.Iic u) := by
      have h3 : ν'.real (Set.Ici u) = ν'.real (Set.Ioi u) := congrArg ENNReal.toReal hu
      have h4 := probReal_compl_eq_one_sub (μ := ν') (measurableSet_Ici (a := u))
      have h5 := probReal_compl_eq_one_sub (μ := ν') (measurableSet_Ioi (a := u))
      rw [Set.compl_Ici] at h4
      rw [Set.compl_Ioi] at h5
      rw [h4, h5, h3]
    refine le_antisymm (h2.trans e3.le) ?_
    rw [hK]
    simp only
    rw [← e4, ← e2]
    exact h1
  have hQK : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.Icc (0 : ℝ) 1 → Q u = K u ^ (N - 1) := by
    filter_upwards [hKeq] with u hu huI
    rw [← hu huI, hF u huI]
    simp only [hQ, hPdef, hclI u huI]
  -- the expected payoff of a bidder
  have r4 : ∫ b, P b * s b ∂ν - ∫ b, P b * b ∂ν = ∫ u in (0 : ℝ)..1, Q u * (1 - K u) := by
    have hQi : ∀ a b, IntervalIntegrable Q volume a b := fun a b => hQmono.intervalIntegrable
    have hV : Continuous fun y => ∫ u in (0 : ℝ)..y, Q u :=
      intervalIntegral.continuous_primitive hQi 0
    have h1 : ∫ b, P b * s b ∂ν - ∫ b, P b * b ∂ν = ∫ y, (∫ u in (0 : ℝ)..y, Q u) ∂ν' := by
      rw [← integral_sub i2 i1, hν', integral_map hsm.aemeasurable hV.aestronglyMeasurable,
        hνdef, integral_map (f := fun b => P b * s b - P b * b) hB
          ((hPm.mul hsm).sub (hPm.mul measurable_id)).aestronglyMeasurable,
        integral_map hB (hV.comp_aestronglyMeasurable hsm.aestronglyMeasurable)]
      refine integral_congr_ae (h.mem.mono fun t ht => ?_)
      have h2 := hP.payoff_equalValue ht.1 ht.2
      have h3 := equalValue_mem β (min (β t.1) t.2)
      rw [hP.payoff_eq_integral h3] at h2
      have h4 : ∫ u in (0 : ℝ)..equalValue β (min (β t.1) t.2), Q u =
          ∫ u in (0 : ℝ)..equalValue β (min (β t.1) t.2), P (richBid β u) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le h3.1] at hu
        simp only [hQ, hclI u ⟨hu.1, hu.2.trans h3.2⟩]
      simp only [hs, firstBudgetBid]
      rw [h4, ← h2]
      ring
    have h2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..y, Q u =
        ∫ u in Set.Ioc (0 : ℝ) 1, (Set.Iio y).indicator Q u := fun y hy => by
      rw [setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hy.1,
        integral_Ioc_eq_integral_Ioo]
      congr 2
      ext u
      exact ⟨fun h => ⟨⟨h.1, h.2.le.trans hy.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hmS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hJ : (fun p : ℝ × ℝ => (Set.Iio p.1).indicator Q p.2) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator fun p => Q p.2 := by
      funext p
      by_cases hp : p.2 < p.1
      · rw [Set.indicator_of_mem (show p.2 ∈ Set.Iio p.1 from hp),
          Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < p.1} from hp)]
      · rw [Set.indicator_of_notMem (show p.2 ∉ Set.Iio p.1 from hp),
          Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < p.1} from hp)]
    have hint : Integrable (fun p : ℝ × ℝ => (Set.Iio p.1).indicator Q p.2)
        (ν'.prod (volume.restrict (Set.Ioc 0 1))) := by
      rw [hJ]
      refine Integrable.of_bound ((hQmono.measurable.comp
        measurable_snd).indicator hmS).aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun p _ => hQ0 p.2) p)]
      exact Set.indicator_le' (fun p _ => hQ1 p.2) (fun _ _ => zero_le_one) p
    rw [h1, integral_congr_ae (hν'mem.mono h2),
      integral_integral_swap (f := fun y u => (Set.Iio y).indicator Q u) hint,
      intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h3 : (fun y => (Set.Iio y).indicator Q u) = (Set.Ioi u).indicator fun _ => Q u := by
      funext y
      by_cases hy : u < y
      · rw [Set.indicator_of_mem (show u ∈ Set.Iio y from hy),
          Set.indicator_of_mem (show y ∈ Set.Ioi u from hy)]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Iio y from hy),
          Set.indicator_of_notMem (show y ∉ Set.Ioi u from hy)]
    simp only [h3]
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm,
      ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  -- the two formulas
  have r5 : (firstPrice ι 0).expRevenue (fun _ => ν) (fun _ y => y) =
      ∫ t in (0 : ℝ)..1, secondTail N (K t) := by
    have hKi : ∀ m : ℕ, IntervalIntegrable (fun u => K u ^ m) volume 0 1 := fun m =>
      Monotone.intervalIntegrable fun a b hab =>
        pow_le_pow_left₀ measureReal_nonneg (hKmono hab) m
    have e1 : ∫ u in (0 : ℝ)..1, Q u * (1 - K u) =
        ∫ u in (0 : ℝ)..1, (K u ^ (N - 1) - K u ^ N) := by
      refine intervalIntegral.integral_congr_ae (hQK.mono fun u hu huI => ?_)
      rw [Set.uIoc_of_le zero_le_one] at huI
      rw [hu ⟨huI.1.le, huI.2⟩]
      obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring
    have e2 : ∀ t, secondTail N (K t) =
        (1 - K t ^ N) - N * (K t ^ (N - 1) - K t ^ N) := fun t => by
      rw [secondTail]; ring
    simp only [e2]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (hKi N))
      (((hKi (N - 1)).sub (hKi N)).const_mul _), intervalIntegral.integral_const_mul, ← e1, ← r4,
      ← integral_first_eq hν'mem (show 1 ≤ N by omega), ← r3, r2, r1]
    ring
  have r6 := budgetRevenue_eq (firstPrice_isMeasurable (ι := ι) 0) hB
  constructor
  · rw [r6, ← hνdef, r5, hlaw, integral_second_eq hν'mem hN]
  · rw [r6, ← hνdef, r5]
    refine intervalIntegral.integral_congr_ae (hKeq.mono fun u hu huI => ?_)
    rw [Set.uIoc_of_le zero_le_one] at huI
    rw [hu ⟨huI.1.le, huI.2⟩]

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Budget constraints and the comparison of revenues

Krishna, *Auction Theory*, §4.2.3 (p. 45) and the claim `β(x) < x` on p. 44.

* `claim_4_2_f`: `β(x) < x` for `x > 0`, if low types have positive probability.
* `claim_4_2_g`: `L^I(x) ⊂ L^II(x)` and `F^I(x) ≤ F^II(x)`, so that `F^I` dominates `F^II`.
* `claim_4_2_h`: `F^I(x) < F^II(x)` for all `x ∈ (0, 1)`, if the types have full support.
* `proposition_4_3`: the first-price auction has the greater expected revenue, if budgets bind with
  positive probability, that is, `Prob[W < X] > 0`. This condition is necessary
  (`proposition_4_3_iff`); without it the two revenues are equal.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ℝ × ℝ)} {δ : ℝ} {β : ℝ → ℝ}

/-! ### The comparison of `F^I` and `F^II` -/

theorem firstBudgetBid_le_rich {t : ℝ × ℝ} (ht : t ∈ typeSquare) :
    firstBudgetBid β t ≤ richBid β t.1 := min_le_min le_rfl ht.2.2

/-- **p. 45** (Krishna): `L^I(z) ⊂ L^II(z)`, if the type `(z, 1)` does not bid more than his
value. -/
theorem typesBelow_subset {P : ℝ → ℝ} (hP : BudgetOptimal P β) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hle : richBid β z ≤ z) {t : ℝ × ℝ} (ht : t ∈ typeSquare)
    (h : t ∈ typesBelow (firstBudgetBid β) z) : t ∈ typesBelow secondBudgetBid z := by
  rw [equation_4_9 hz.2]
  have h' : min (β t.1) t.2 < richBid β z := h
  rcases min_lt_iff.1 h' with h1 | h1
  · refine (min_le_left t.1 t.2).trans_lt ((hP.rich_strictMono.lt_iff_lt ht.1 hz).1 ?_)
    exact (min_le_left _ _).trans_lt h1
  · exact (min_le_right t.1 t.2).trans_lt (h1.trans_le hle)

/-- The probability that the bid of type `(z, 1)` wins is `F^I(z)^{N-1}`. -/
theorem IsBudgetEq.prob_eq [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ^ (Fintype.card ι - 1) =
      outbidProb μ (firstBudgetBid β) z ^ (Fintype.card ι - 1) := by
  rw [(equation_4_14 h (hβ.budgetOptimal h) hz).1]

/-- If `F^I(z) > 0` the type `(z, 1)` bids at most `z`. -/
theorem IsBudgetEq.rich_le [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hF : 0 < outbidProb μ (firstBudgetBid β) z) : richBid β z ≤ z := by
  refine (hβ.budgetOptimal h).rich_le hz ?_
  simp only [hβ.prob_eq h hz]
  exact pow_pos hF _

/-- **p. 45** (Krishna): `L^I(z) ⊂ L^II(z)` up to a set of types of probability zero, and
`F^I(z) ≤ F^II(z)`, for all `z ∈ [0, 1]`: "`F^I` stochastically dominates `F^II`". -/
theorem claim_4_2_g [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∀ᵐ t ∂μ, t ∈ typesBelow (firstBudgetBid β) z → t ∈ typesBelow secondBudgetBid z) ∧
      outbidProb μ (firstBudgetBid β) z ≤ outbidProb μ secondBudgetBid z := by
  have h1 : ∀ᵐ t ∂μ, t ∈ typesBelow (firstBudgetBid β) z → t ∈ typesBelow secondBudgetBid z := by
    rcases (measureReal_nonneg : 0 ≤ outbidProb μ (firstBudgetBid β) z).eq_or_lt with h0 | h0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0.symm)]
        with t ht ht'
      exact absurd ht' ht
    · filter_upwards [h.mem] with t ht ht'
      exact typesBelow_subset (hβ.budgetOptimal h) hz (hβ.rich_le h hz h0) ht ht'
  exact ⟨h1, ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h1)⟩

/-- `F^II` is nondecreasing on `[0, 1]`. -/
theorem outbidProb_second_mono [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    outbidProb μ secondBudgetBid a ≤ outbidProb μ secondBudgetBid b := by
  rw [outbidProb, outbidProb, equation_4_9 (hab.trans hb), equation_4_9 hb]
  exact measureReal_mono fun t (ht : min t.1 t.2 < a) => ht.trans_le hab

/-- **p. 44** (Krishna): "it must be that `β(x) < x`, otherwise a bidder of type `x < w` would
deviate by bidding slightly less." This holds for all `x ∈ (0, 1]` if types with a small value or a
small budget have positive probability. In general a type that never wins can bid more than his
value, and at `x = 0` the inequality is an equality. -/
theorem claim_4_2_f [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) (hlow : ∀ z, 0 < z → μ {t | min t.1 t.2 < z} ≠ 0) :
    β 0 = 0 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < outbidProb μ (firstBudgetBid β) x ∧ β x < x := by
  have hP := hβ.budgetOptimal h
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < outbidProb μ (firstBudgetBid β) x := by
    intro x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    refine lt_of_le_of_ne measureReal_nonneg fun e => ?_
    have h1 := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 e.symm)
    have hr : 0 < richBid β x := (hP.rich_mem h0I).1.trans_lt (hP.rich_strictMono h0I hxI hx.1)
    refine hlow (min x (richBid β x)) (lt_min hx.1 hr) (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h.mem, h1] with t ht ht1 hmin
    have hmin' : min t.1 t.2 < min x (richBid β x) := hmin
    refine ht1 (show firstBudgetBid β t < richBid β x from ?_)
    rcases min_lt_iff.1 hmin' with h2 | h2
    · exact (firstBudgetBid_le_rich ht).trans_lt
        (hP.rich_strictMono ht.1 hxI (h2.trans_le (min_le_left _ _)))
    · exact (min_le_right _ _).trans_lt (h2.trans_le (min_le_right _ _))
  have hlt : ∀ x ∈ Set.Ioc (0 : ℝ) 1, β x < x := by
    intro x hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hyI : x / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
    have h1 := hP.payoff_increment hyI hxI
    have h2 := hP.payoff_nonneg hyI
    have h3 : 0 < (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β (x / 2))) ^
        (Fintype.card ι - 1) * (x - x / 2) := by
      rw [hβ.prob_eq h hyI]
      exact mul_pos (pow_pos (hF _ ⟨by linarith [hx.1], hyI.2⟩) _) (by linarith [hx.1])
    have h4 : richBid β x < x := sub_pos.1 (pos_of_mul_pos_right
      (lt_of_lt_of_le (by linarith) h1 |>.trans_le (sub_le_self _ h2)) (hP.nonneg _))
    exact (min_lt_iff.1 h4).resolve_right (not_lt.2 hx.2)
  refine ⟨le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hβ.nonneg 0 h0I),
    fun x hx => ⟨hF x hx, hlt x hx⟩⟩
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have h1 := hβ.strictMono h0I ⟨hm.le, min_le_right _ _⟩ hm
  linarith [hlt _ ⟨hm, min_le_right _ _⟩, min_le_left ε 1]

/-- The types have full support in `[0, 1]²`. -/
def FullSupport (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 ≤ c → c < d → d ≤ 1 →
    μ (Set.Ioo a b ×ˢ Set.Ioo c d) ≠ 0

/-- A law with a positive density on `(0, 1)²` has full support. -/
theorem fullSupport_of_density {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 0 < f t) :
    FullSupport ((volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (f t)) := by
  intro a b c d ha hab hb hc hcd hd
  have hm : MeasurableSet (Set.Ioo a b ×ˢ Set.Ioo c d) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ typeSquare := fun t ht =>
    ⟨⟨ha.trans ht.1.1.le, ht.1.2.le.trans hb⟩, ⟨hc.trans ht.2.1.le, ht.2.2.le.trans hd⟩⟩
  rw [withDensity_apply _ hm, Measure.restrict_restrict hm, Set.inter_eq_left.2 hsub]
  refine (setLIntegral_pos_iff hf.ennreal_ofReal).2 ?_ |>.ne'
  have : (Function.support fun t => ENNReal.ofReal (f t)) ∩ Set.Ioo a b ×ˢ Set.Ioo c d =
      Set.Ioo a b ×ˢ Set.Ioo c d := by
    refine Set.inter_eq_right.2 fun t ht => ?_
    exact (ENNReal.ofReal_pos.2 (hpos t ⟨⟨ha.trans_lt ht.1.1, ht.1.2.trans_le hb⟩,
      ⟨hc.trans_lt ht.2.1, ht.2.2.trans_le hd⟩⟩)).ne'
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
    (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne'

/-- **p. 45** (Krishna): `F^I(x) < F^II(x)` for all `x ∈ (0, 1)`. This needs types with full
support; in general the inequality is weak (`claim_4_2_g`). -/
theorem claim_4_2_h [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) (hfull : FullSupport μ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    β x < x ∧ outbidProb μ (firstBudgetBid β) x < outbidProb μ secondBudgetBid x := by
  have hP := hβ.budgetOptimal h
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hlow : ∀ z, 0 < z → μ {t | min t.1 t.2 < z} ≠ 0 := fun z hz h0 => by
    have hm : 0 < min z 1 := lt_min hz one_pos
    refine hfull 0 (min z 1) 0 1 le_rfl hm (min_le_right _ _) le_rfl one_pos le_rfl
      (measure_mono_null (fun t ht => ?_) h0)
    exact (min_le_left t.1 t.2).trans_lt (ht.1.2.trans_le (min_le_left _ _))
  have hlt := ((claim_4_2_f h hβ hlow).2 x ⟨hx.1, hx.2.le⟩).2
  have hr : richBid β x < x := (min_le_left _ _).trans_lt hlt
  refine ⟨hlt, ?_⟩
  set R := Set.Ioo x 1 ×ˢ Set.Ioo (richBid β x) x with hR
  have hRm : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hRpos : 0 < μ.real R := ENNReal.toReal_pos
    (hfull x 1 _ x hx.1.le hx.2 le_rfl (hP.rich_mem hxI).1 hr hx.2.le) (measure_ne_top _ _)
  have hdisj : Disjoint (typesBelow (firstBudgetBid β) x) R := by
    refine Set.disjoint_left.2 fun t ht htR => ?_
    have h1 : min (β t.1) t.2 < richBid β x := ht
    have h2 : richBid β x < richBid β t.1 :=
      hP.rich_strictMono hxI ⟨hx.1.le.trans htR.1.1.le, htR.1.2.le⟩ htR.1.1
    exact absurd h1 (not_lt.2 (le_min (h2.le.trans (min_le_left _ _)) htR.2.1.le))
  have hsub : ∀ᵐ t ∂μ, t ∈ typesBelow (firstBudgetBid β) x ∪ R →
      t ∈ typesBelow secondBudgetBid x := by
    filter_upwards [(claim_4_2_g h hβ hxI).1] with t ht htu
    rcases htu with h1 | h1
    · exact ht h1
    · rw [equation_4_9 hx.2.le]
      exact (min_le_right t.1 t.2).trans_lt h1.2.2
  have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have h2 := measureReal_union (μ := μ) hdisj hRm
  rw [measureReal_def] at h2
  rw [h2] at h1
  change outbidProb μ (firstBudgetBid β) x + μ.real R ≤ outbidProb μ secondBudgetBid x at h1
  linarith

/-! ### When the comparison is strict -/

/-- If `F^I = F^II` almost everywhere on `(0, 1)`, budgets are almost surely at least as large as
values. -/
theorem budget_not_binding [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β)
    (hae : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Set.Ioo (0 : ℝ) 1 →
      outbidProb μ (firstBudgetBid β) z = outbidProb μ secondBudgetBid z) :
    μ {t | t.2 < t.1} = 0 := by
  have hP := hβ.budgetOptimal h
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  -- a point of equality between any two rational numbers
  have hex : ∀ p q : ℚ, 0 ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) ≤ 1 → ∃ z ∈ Set.Ioo (p : ℝ) q,
      outbidProb μ (firstBudgetBid β) z = outbidProb μ secondBudgetBid z := by
    rintro p q ⟨hp, hpq, hq⟩
    by_contra hn
    push Not at hn
    have h0 : volume (Set.Ioo (p : ℝ) q) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun z hz hz' => ?_)
      exact hn z hz' (hz ⟨hp.trans_lt hz'.1, hz'.2.trans_le hq⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
    exact absurd hpq (not_lt.2 (by exact_mod_cast h0))
  choose τ hτ hτe using hex
  have hτI : ∀ p q hpq, τ p q hpq ∈ Set.Icc (0 : ℝ) 1 := fun p q hpq =>
    ⟨hpq.1.trans (hτ p q hpq).1.le, (hτ p q hpq).2.le.trans hpq.2.2⟩
  have hB := aemeasurable_firstBudgetBid h hβ.strictMono.monotoneOn
  -- there the two sets of types agree almost surely
  have h1 : ∀ᵐ t ∂μ, ∀ p q hpq, t ∈ typesBelow secondBudgetBid (τ p q hpq) →
      t ∈ typesBelow (firstBudgetBid β) (τ p q hpq) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ae_all_iff.2 fun hpq => ?_
    have h2 := (claim_4_2_g h hβ (hτI p q hpq)).1
    have h3 : μ (typesBelow secondBudgetBid (τ p q hpq)) ≤
        μ (typesBelow (firstBudgetBid β) (τ p q hpq)) :=
      ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        (hτe p q hpq)).ge
    have h4 : NullMeasurableSet (typesBelow (firstBudgetBid β) (τ p q hpq)) μ :=
      hB.nullMeasurableSet_preimage measurableSet_Iio
    filter_upwards [ae_eq_of_ae_subset_of_measure_ge (s := typesBelow (firstBudgetBid β) _)
      h2 h3 h4 (measure_ne_top _ _)] with t ht ht'
    exact ht.mpr ht'
  have h2 : ∀ᵐ t ∂μ, ∀ r : ℚ, (r : ℝ) ≤ 1 → outbidProb μ secondBudgetBid r = 0 →
      ¬ min t.1 t.2 < (r : ℝ) := by
    refine ae_all_iff.2 fun r => ae_all_iff.2 fun hr => ae_all_iff.2 fun h0 => ?_
    have := measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h0)
    rwa [equation_4_9 hr] at this
  -- all binding budgets are equal to one number
  set S : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ outbidProb μ secondBudgetBid s = 0} with hS
  have hSb : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h.mem, h1, h2, measure_eq_zero_iff_ae_notMem.1 (h.budget_null (sSup S))]
    with t ht ht1 ht2 ht3 hwx
  have hwx' : t.2 < t.1 := hwx
  have hmin : min t.1 t.2 = t.2 := min_eq_right hwx'.le
  -- the type `(w, 1)` has the payoff `0`
  have hU : (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β t.2)) ^ (Fintype.card ι - 1) *
      (t.2 - richBid β t.2) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (lt_min hwx' (show t.2 < t.2 + ε by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    have hpq : 0 ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) ≤ 1 :=
      ⟨ht.2.1.trans hp1.le, by exact_mod_cast hq1, (hq2.le.trans (min_le_left _ _)).trans ht.1.2⟩
    have hz := hτ p q hpq
    have hzI := hτI p q hpq
    set z := τ p q hpq
    have hwz : t.2 < z := hp1.trans hz.1
    have hzx : z < t.1 := hz.2.trans (hq2.trans_le (min_le_left _ _))
    have hzε : z < t.2 + ε := hz.2.trans (hq2.trans_le (min_le_right _ _))
    have h3 : min (β t.1) t.2 < richBid β z :=
      ht1 p q hpq (by rw [equation_4_9 hzI.2]; exact hmin.trans_lt hwz)
    have h4 : t.2 < richBid β z := (min_lt_iff.1 h3).resolve_left fun h5 =>
      absurd (hP.rich_strictMono hzI ht.1 hzx) (not_lt.2 ((min_le_left _ _).trans h5.le))
    have h5 := hP.payoff_increment ht.2 hzI
    have h6 := mul_nonneg (hP.nonneg (richBid β t.2)) (sub_nonneg.2 hwz.le)
    have h7 : (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ^ (Fintype.card ι - 1) *
        (z - richBid β z) ≤ ε := by
      rcases le_total 0 (z - richBid β z) with h8 | h8
      · exact (mul_le_of_le_one_left h8 (hP.le_one _)).trans (by linarith)
      · exact (mul_nonpos_of_nonneg_of_nonpos (hP.nonneg _) h8).trans hε.le
    linarith
  -- so no type has `min{X, W}` below `w`
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, s < t.2 → outbidProb μ secondBudgetBid s = 0 := by
    intro s hs hsw
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hsw
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    have hpq : 0 ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) ≤ 1 :=
      ⟨hs.1.trans hp1.le, by exact_mod_cast hq1, hq2.le.trans ht.2.2⟩
    have hz := hτ p q hpq
    have hzI := hτI p q hpq
    have hze := hτe p q hpq
    set z := τ p q hpq
    have h3 := hP.payoff_increment hzI ht.2
    have h4 := hP.payoff_nonneg hzI
    have h5 : (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ^ (Fintype.card ι - 1) =
        0 := by
      refine le_antisymm (nonpos_of_mul_nonpos_left (b := t.2 - z) (by linarith) ?_) (hP.nonneg _)
      exact sub_pos.2 (hz.2.trans hq2)
    rw [hβ.prob_eq h hzI, pow_eq_zero_iff hN, hze] at h5
    exact le_antisymm (h5 ▸ outbidProb_second_mono (hp1.trans hz.1).le hzI.2) measureReal_nonneg
  refine ht3 (le_antisymm ?_ ?_)
  · by_contra hn
    push Not at hn
    have h0 : 0 ≤ sSup S := Real.sSup_nonneg fun s hs => hs.1.1
    have hm : (sSup S + t.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    have := le_csSup hSb (show (sSup S + t.2) / 2 ∈ S from ⟨hm, hzero _ hm (by linarith)⟩)
    linarith
  · by_contra hn
    push Not at hn
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, Real.sSup_empty] at hn
      linarith [ht.2.1]
    · obtain ⟨s, hs, hws⟩ := exists_lt_of_lt_csSup hne hn
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hws
      refine ht2 r (hr2.le.trans hs.1.2) (le_antisymm ?_ measureReal_nonneg) (hmin.trans_lt hr1)
      exact hs.2 ▸ outbidProb_second_mono hr2.le hs.1.2

/-! ### Proposition 4.3 -/

/-- The expected revenue of the second-price auction in terms of `F^II`. -/
theorem secondPrice_budgetRevenue [Nontrivial ι] (h : IsTypeLaw μ) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid =
      ∫ t in (0 : ℝ)..1, secondTail (Fintype.card ι) (outbidProb μ secondBudgetBid t) := by
  have h2 : IsBidLaw (μ.map secondBudgetBid) := h.isBidLaw_min
  have := h2.prob
  rw [(equation_4_12 h).1, integral_second_eq h2.mem Fintype.one_lt_card]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [h2.real_Iic, (claim_4_2_b h ht.2).1]

/-- **Proposition 4.3** (Krishna, p. 45), with the exact condition for a strict inequality. If the
first-price auction has a symmetric equilibrium of the form `B^I(x, w) = min{β(x), w}`, its expected
revenue is at least that of the second-price auction. It is greater if and only if budgets are below
values with positive probability. -/
theorem proposition_4_3_iff [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid ≤
        budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) ∧
      (budgetRevenue (secondPrice ι 0) μ secondBudgetBid <
        budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) ↔ μ {t | t.2 < t.1} ≠ 0) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hP := hβ.budgetOptimal h
  have hF1 : ∀ z, outbidProb μ (firstBudgetBid β) z ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hF2 : ∀ z, outbidProb μ secondBudgetBid z ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hanti := secondTail_strictAntiOn hN
  have hm1 : MonotoneOn (outbidProb μ (firstBudgetBid β)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro a ha b hb hab
    exact measureReal_mono fun t (ht : _ < richBid β a) =>
      ht.trans_le (hP.rich_strictMono.monotoneOn ha hb hab)
  have hm2 : MonotoneOn (outbidProb μ secondBudgetBid) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun a _ b hb hab => outbidProb_second_mono hab hb.2
  have hi1 : IntervalIntegrable (fun t => secondTail (Fintype.card ι)
      (outbidProb μ (firstBudgetBid β) t)) volume 0 1 :=
    AntitoneOn.intervalIntegrable fun a ha b hb hab =>
      hanti.antitoneOn (hF1 a) (hF1 b) (hm1 ha hb hab)
  have hi2 : IntervalIntegrable (fun t => secondTail (Fintype.card ι)
      (outbidProb μ secondBudgetBid t)) volume 0 1 :=
    AntitoneOn.intervalIntegrable fun a ha b hb hab =>
      hanti.antitoneOn (hF2 a) (hF2 b) (hm2 ha hb hab)
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, secondTail (Fintype.card ι) (outbidProb μ secondBudgetBid t) ≤
      secondTail (Fintype.card ι) (outbidProb μ (firstBudgetBid β) t) := fun t ht =>
    hanti.antitoneOn (hF1 t) (hF2 t) (claim_4_2_g h hβ ht).2
  rw [secondPrice_budgetRevenue h, (equation_4_15 h hβ).2]
  have hle' := intervalIntegral.integral_mono_on zero_le_one hi2 hi1 hle
  refine ⟨hle', fun hlt h0 => ?_, fun h0 => lt_of_le_of_ne hle' fun e => h0 ?_⟩
  · -- without binding budgets the two distribution functions agree
    refine hlt.ne (intervalIntegral.integral_congr fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine congrArg (secondTail _) (le_antisymm ?_ (claim_4_2_g h hβ ht).2)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    change ∀ᵐ s ∂μ, s ∈ typesBelow secondBudgetBid t → s ∈ typesBelow (firstBudgetBid β) t
    filter_upwards [h.mem, measure_eq_zero_iff_ae_notMem.1 h0] with s hs hs0 hst
    rw [equation_4_9 ht.2] at hst
    have h1 : min s.1 s.2 = s.1 := min_eq_left (not_lt.1 hs0)
    have h2 : s.1 < t := h1 ▸ (show min s.1 s.2 < t from hst)
    exact (firstBudgetBid_le_rich hs).trans_lt (hP.rich_strictMono hs.1 ht h2)
  · refine budget_not_binding h hβ ?_
    have h1 : ∫ t in (0 : ℝ)..1, (secondTail (Fintype.card ι) (outbidProb μ (firstBudgetBid β) t) -
        secondTail (Fintype.card ι) (outbidProb μ secondBudgetBid t)) = 0 := by
      rw [intervalIntegral.integral_sub hi1 hi2, e, sub_self]
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
        sub_nonneg.2 (hle t ⟨ht.1.le, ht.2⟩))) (hi1.sub hi2).1).1 h1
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h2] with t ht htI
    have h3 := sub_eq_zero.1 (ht ⟨htI.1, htI.2.le⟩)
    exact hanti.injOn (hF1 t) (hF2 t) h3

/-- **Proposition 4.3** (Krishna, p. 45). Suppose that budgets bind with positive probability:
`Prob[W < X] > 0`. If the first-price auction has a symmetric equilibrium of the form
`B^I(x, w) = min{β(x), w}`, with an increasing `β`, then its expected revenue is greater than the
expected revenue of the second-price auction. The number of bidders, the law of the types on
`[0, 1]²` with a density, and the size of the penalty are arbitrary; `β` need not be continuous. -/
theorem proposition_4_3 [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) (hbind : μ {t | t.2 < t.1} ≠ 0) :
    budgetRevenue (secondPrice ι 0) μ secondBudgetBid <
      budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) :=
  (proposition_4_3_iff h hβ).2.2 hbind

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibria of the first-price auction with budget constraints

Krishna, *Auction Theory*, §4.2 (pp. 42-45) assumes that the first-price auction has an equilibrium
of the form `B^I(x, w) = min{β(x), w}`. The first two laws of types
below have one for every number `N ≥ 2` of bidders, with `β(x) = (N - 1) x / N`.

* `bindingLaw N`: values and budgets are independent, budgets are uniform, and all pairs in
  `(0, 1)²` have positive density. Budgets bind with positive probability and the first-price
  auction has the greater expected revenue (`proposition_4_3_example`).
* `slackLaw`: values are uniform and the budget always exceeds the value. The two auctions have the
  same expected revenue (`proposition_4_3_printed_false`).
* `highLaw`, for `N = 2`: types with small values never win, and bid more than their values
  (`claim_4_2_f_printed_false`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### A sufficient condition for a linear `β` -/

/-- The factor `(N - 1) / N`. -/
noncomputable def shade (N : ℕ) : ℝ := ((N : ℝ) - 1) / N

theorem shade_mem {N : ℕ} (hN : 2 ≤ N) : shade N ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem hasDerivAt_shade (m : ℕ) (x b : ℝ) : HasDerivAt (fun b : ℝ => b ^ (m + 1) * (x - b))
    (b ^ m * ((m + 1) * x - (m + 2) * b)) b := by
  have h := (hasDerivAt_pow (m + 1) b).mul ((hasDerivAt_id b).const_sub x)
  refine (h.congr_deriv ?_)
  simp only [Nat.add_sub_cancel, id]
  push_cast
  ring

/-- The function `b^{N-1} (x - b)` increases up to `b = (N - 1) x / N`. -/
theorem shade_monotoneOn {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    MonotoneOn (fun b : ℝ => b ^ (N - 1) * (x - b)) (Set.Icc 0 (shade N * x)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun b hb => ?_
  rw [interior_Icc] at hb
  change 0 ≤ deriv (fun b : ℝ => b ^ (m + 1) * (x - b)) b
  rw [(hasDerivAt_shade m x b).deriv]
  refine mul_nonneg (pow_nonneg hb.1.le _) ?_
  have h := hb.2
  rw [shade, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h
  push_cast at h
  linarith

/-- The function `b^{N-1} (x - b)` decreases from `b = (N - 1) x / N` on. -/
theorem shade_antitoneOn {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    AntitoneOn (fun b : ℝ => b ^ (N - 1) * (x - b)) (Set.Ici (shade N * x)) := by
  have h0 : 0 ≤ shade N * x := mul_nonneg (shade_mem hN).1.le hx
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop) fun b hb => ?_
  rw [interior_Ici] at hb
  change deriv (fun b : ℝ => b ^ (m + 1) * (x - b)) b ≤ 0
  rw [(hasDerivAt_shade m x b).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (h0.trans (Set.mem_Ioi.1 hb).le) _) ?_
  have h := Set.mem_Ioi.1 hb
  rw [shade, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h
  push_cast at h
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ℝ × ℝ)} {δ : ℝ}

/-- If the bids `min{c x, w}`, with `c = (N - 1) / N`, are uniformly distributed on `[0, c]`, they
are an equilibrium of the first-price auction. -/
theorem isBudgetEq_linear [Nontrivial ι] (hδ : 0 ≤ δ) (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hlaw : ∀ b ∈ Set.Icc (0 : ℝ) (shade (Fintype.card ι)),
      μ {t | b ≤ shade (Fintype.card ι) * t.1 ∧ b ≤ t.2} =
        ENNReal.ofReal (1 - b / shade (Fintype.card ι))) :
    IsBudgetEq ι δ μ fun x => shade (Fintype.card ι) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set N := Fintype.card ι
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade N with hc
  have hmono : StrictMonoOn (fun x : ℝ => c * x) (Set.Icc 0 1) := fun a _ b _ hab =>
    mul_lt_mul_of_pos_left hab hc0
  have hB := aemeasurable_firstBudgetBid h hmono.monotoneOn
  set ν := μ.map (firstBudgetBid fun x => c * x) with hν
  have hνp : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hB).2 inferInstance
  have hF : ∀ b ∈ Set.Icc (0 : ℝ) c, ν.real (Set.Iio b) = b / c := fun b hb => by
    have h1 : ν.real (Set.Ici b) = 1 - b / c := by
      rw [measureReal_def, hν, Measure.map_apply_of_aemeasurable hB measurableSet_Ici]
      have : firstBudgetBid (fun x => c * x) ⁻¹' Set.Ici b = {t | b ≤ c * t.1 ∧ b ≤ t.2} := by
        ext t; exact le_min_iff (a := c * t.1) (b := t.2) (c := b)
      rw [this, hlaw b hb, ENNReal.toReal_ofReal (sub_nonneg.2 ((div_le_one hc0).2 hb.2))]
    have h2 := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Ici (a := b))
    rw [Set.compl_Ici, h1] at h2
    linarith
  have hFle : ∀ b, 0 ≤ b → ν.real (Set.Iio b) ≤ b / c := fun b hb => by
    rcases le_total b c with h1 | h1
    · exact (hF b ⟨hb, h1⟩).le
    · exact measureReal_le_one.trans ((one_le_div hc0).2 h1)
  refine isBudgetEq_of_budgetOptimal hδ h ⟨fun a b hab => ?_, fun b => pow_nonneg
    measureReal_nonneg _, fun b => pow_le_one₀ measureReal_nonneg measureReal_le_one, ?_, hmono,
    fun x hx => mul_nonneg hc0.le hx.1, ?_⟩
  · exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Set.Iio_subset_Iio hab)) _
  · have h1 : ν.real (Set.Iio c) = 1 := by rw [hF c ⟨hc0.le, le_rfl⟩, div_self hc0.ne']
    have h2 : ν.real (Set.Iio 1) = 1 :=
      le_antisymm measureReal_le_one
        (h1.symm.trans_le (measureReal_mono (Set.Iio_subset_Iio hc1.le)))
    simp only [← hν, h2, one_pow]
  · intro x hx w hw b hb
    change ν.real (Set.Iio b) ^ (N - 1) * (x - b) ≤
      ν.real (Set.Iio (min (c * x) w)) ^ (N - 1) * (x - min (c * x) w)
    have hcx : 0 ≤ c * x := mul_nonneg hc0.le hx.1
    have hm0 : 0 ≤ min (c * x) w := le_min hcx hw.1
    have hmc : min (c * x) w ≤ c :=
      (min_le_left _ _).trans (mul_le_of_le_one_right hc0.le hx.2)
    have hxc : c * x ≤ x := mul_le_of_le_one_left hx.1 hc1.le
    rw [hF _ ⟨hm0, hmc⟩]
    have hcp : 0 < c ^ (N - 1) := pow_pos hc0 _
    rcases le_or_gt b x with hbx | hbx
    · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg (hFle b hb.1) _)
        (sub_nonneg.2 hbx)).trans ?_
      rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hcp.le
      rcases le_or_gt b (c * x) with h1 | h1
      · exact shade_monotoneOn hN x ⟨hb.1, h1⟩ ⟨hm0, min_le_left _ _⟩ (le_min h1 hb.2)
      · rw [min_eq_left (h1.le.trans hb.2)]
        exact shade_antitoneOn hN hx.1 Set.self_mem_Ici (Set.mem_Ici.2 h1.le) h1.le
    · refine (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg measureReal_nonneg _)
        (by linarith)).trans (mul_nonneg (pow_nonneg (div_nonneg hm0 hc0.le) _) ?_)
      linarith [min_le_left (c * x) w]

/-! ### Budgets that bind -/

/-- The density `(1 - c) / (1 - c x)²` on `[0, 1]²`, with `c = (N - 1) / N`: the value `X` has the
distribution function `(1 - c) x / (1 - c x)`, and the budget is independent and uniform. -/
noncomputable def bindingDensity (N : ℕ) (t : ℝ × ℝ) : ℝ :=
  (1 - shade N) / (1 - shade N * t.1) ^ 2

/-- The law with the density `bindingDensity N`. -/
noncomputable def bindingLaw (N : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (bindingDensity N t)

theorem measurable_bindingDensity (N : ℕ) : Measurable (bindingDensity N) := by
  unfold bindingDensity
  fun_prop

theorem bindingDensity_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ × ℝ} (h1 : t.1 ≤ 1) :
    0 < bindingDensity N t := by
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  have : 0 < 1 - shade N * t.1 := by nlinarith
  exact div_pos (sub_pos.2 hc1) (pow_pos this 2)

/-- The mass of a rectangle `[a, 1] × [b, 1]`. -/
theorem lintegral_bindingDensity {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ t in Set.Icc a 1 ×ˢ Set.Icc b 1, ENNReal.ofReal (bindingDensity N t) =
      ENNReal.ofReal ((1 - a) / (1 - shade N * a) * (1 - b)) := by
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade N with hc
  have hpos : ∀ x : ℝ, x ≤ 1 → 0 < 1 - c * x := fun x hx => by nlinarith
  have hd : ∀ x ∈ Set.uIcc a 1, HasDerivAt (fun x => x * (1 - c) / (1 - c * x))
      ((1 - c) / (1 - c * x) ^ 2) x := fun x hx => by
    rw [Set.uIcc_of_le ha.2] at hx
    have h0 := (hpos x hx.2).ne'
    refine (((hasDerivAt_id x).mul_const (1 - c)).div
      (((hasDerivAt_id x).const_mul c).const_sub 1) h0).congr_deriv ?_
    simp only [id]
    congr 1
    ring
  have hcont : ContinuousOn (fun x => (1 - c) / (1 - c * x) ^ 2) (Set.Icc a 1) :=
    continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 2 (hpos x hx.2).ne'
  have h1 : ∫⁻ x in Set.Icc a 1, ENNReal.ofReal ((1 - c) / (1 - c * x) ^ 2) =
      ENNReal.ofReal ((1 - a) / (1 - c * a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
      (Eventually.of_forall fun x => div_nonneg (sub_nonneg.2 hc1.le) (sq_nonneg _)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by rw [← Set.uIcc_of_le ha.2] at hcont; exact hcont.intervalIntegrable)]
    congr 1
    have h2 := (hpos a ha.2).ne'
    have h3 : (1 : ℝ) - c ≠ 0 := (sub_pos.2 hc1).ne'
    rw [mul_one, one_mul, div_self h3]
    rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _
    (measurable_bindingDensity N).ennreal_ofReal.aemeasurable]
  simp only [bindingDensity, ← hc, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [lintegral_mul_const _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.2 ha.2) (hpos a ha.2).le)]

theorem isTypeLaw_bindingLaw {N : ℕ} (hN : 2 ≤ N) : IsTypeLaw (bindingLaw N) := by
  refine isTypeLaw_of_density ?_
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [typeSquare, lintegral_bindingDensity hN h0]
  norm_num

/-- **Existence of the equilibrium of §4.2.2** when budgets bind: for each `N ≥ 2`, with types from
`bindingLaw N`, the strategy `min{(N - 1) x / N, w}` is an equilibrium of the first-price
auction. -/
theorem isBudgetEq_bindingLaw [Nontrivial ι] (hδ : 0 ≤ δ)
    [IsProbabilityMeasure (bindingLaw (Fintype.card ι))] :
    IsBudgetEq ι δ (bindingLaw (Fintype.card ι)) fun x => shade (Fintype.card ι) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine isBudgetEq_linear hδ (isTypeLaw_bindingLaw hN) fun b hb => ?_
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade (Fintype.card ι) with hc
  have hm : MeasurableSet {t : ℝ × ℝ | b ≤ c * t.1 ∧ b ≤ t.2} :=
    (measurableSet_le measurable_const (measurable_fst.const_mul c)).inter
      (measurableSet_le measurable_const measurable_snd)
  have ha : b / c ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hb.1 hc0.le, (div_le_one hc0).2 hb.2⟩
  have hb1 : b < 1 := hb.2.trans_lt hc1
  have hS : {t : ℝ × ℝ | b ≤ c * t.1 ∧ b ≤ t.2} ∩ typeSquare =
      Set.Icc (b / c) 1 ×ˢ Set.Icc b 1 := by
    ext t
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨(div_le_iff₀' hc0).2 h1, h3.2⟩, h2, h4.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨(div_le_iff₀' hc0).1 h1.1, h2.1⟩, ⟨ha.1.trans h1.1, h1.2⟩, hb.1.trans h2.1, h2.2⟩
  rw [bindingLaw, withDensity_apply _ hm, Measure.restrict_restrict hm, hS,
    lintegral_bindingDensity hN ha, ← hc, mul_div_cancel₀ _ hc0.ne',
    div_mul_cancel₀ _ (sub_pos.2 hb1).ne']

theorem fullSupport_bindingLaw {N : ℕ} (hN : 2 ≤ N) : FullSupport (bindingLaw N) :=
  fullSupport_of_density (measurable_bindingDensity N) fun _ ht => bindingDensity_pos hN ht.1.2.le

/-- **Proposition 4.3** (Krishna, p. 45) applies to a genuine example, for every number of bidders:
types from `bindingLaw N` have full support, budgets bind with positive probability, the
equilibrium exists, and the first-price auction has the greater expected revenue. -/
theorem proposition_4_3_example [Nontrivial ι] (hδ : 0 ≤ δ)
    [IsProbabilityMeasure (bindingLaw (Fintype.card ι))] :
    IsBudgetEq ι δ (bindingLaw (Fintype.card ι)) (fun x => shade (Fintype.card ι) * x) ∧
      bindingLaw (Fintype.card ι) {t | t.2 < t.1} ≠ 0 ∧
      budgetRevenue (secondPrice ι 0) (bindingLaw (Fintype.card ι)) secondBudgetBid <
        budgetRevenue (firstPrice ι 0) (bindingLaw (Fintype.card ι))
          (firstBudgetBid fun x => shade (Fintype.card ι) * x) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have h1 := isBudgetEq_bindingLaw (ι := ι) hδ
  have h2 : bindingLaw (Fintype.card ι) {t | t.2 < t.1} ≠ 0 := fun h0 =>
    fullSupport_bindingLaw hN (1 / 2) 1 0 (1 / 2) (by norm_num) (by norm_num) le_rfl le_rfl
      (by norm_num) (by norm_num)
      (measure_mono_null (fun t ht => (ht.2.2.trans ht.1.1 : t.2 < t.1)) h0)
  exact ⟨h1, h2, proposition_4_3 (isTypeLaw_bindingLaw hN) h1 h2⟩

/-! ### Budgets that never bind -/

/-- The density `1 / (1 - x)` on `0 < x < w < 1`: values are uniform, and given the value `x` the
budget is uniform on `[x, 1]`. -/
noncomputable def slackDensity (t : ℝ × ℝ) : ℝ :=
  (Set.Ioi t.1).indicator (fun _ => 1 / (1 - t.1)) t.2

/-- The law with the density `slackDensity`. -/
noncomputable def slackLaw : Measure (ℝ × ℝ) :=
  (volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (slackDensity t)

theorem measurable_slackDensity : Measurable slackDensity := by
  have : slackDensity = {t : ℝ × ℝ | t.1 < t.2}.indicator fun t => 1 / (1 - t.1) := by
    funext t
    by_cases h : t.1 < t.2
    · rw [slackDensity, Set.indicator_of_mem (show t.2 ∈ Set.Ioi t.1 from h),
        Set.indicator_of_mem (show t ∈ {t : ℝ × ℝ | t.1 < t.2} from h)]
    · rw [slackDensity, Set.indicator_of_notMem (show t.2 ∉ Set.Ioi t.1 from h),
        Set.indicator_of_notMem (show t ∉ {t : ℝ × ℝ | t.1 < t.2} from h)]
  rw [this]
  exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_fst measurable_snd)

/-- The mass of `[a, 1] × [0, 1]`. -/
theorem lintegral_slackDensity {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ t in Set.Icc a 1 ×ˢ Set.Icc 0 1, ENNReal.ofReal (slackDensity t) =
      ENNReal.ofReal (1 - a) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _
    measurable_slackDensity.ennreal_ofReal.aemeasurable]
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc a 1)),
      ∫⁻ w in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (slackDensity (x, w)) = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 1)))] with x hx hx1
    have hx1' : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne hx.2 hx1)
    have h2 : (fun w => ENNReal.ofReal (slackDensity (x, w))) =
        (Set.Ioi x).indicator fun _ => ENNReal.ofReal (1 / (1 - x)) := by
      funext w
      by_cases h : x < w
      · rw [slackDensity, Set.indicator_of_mem (show w ∈ Set.Ioi x from h),
          Set.indicator_of_mem (show w ∈ Set.Ioi x from h)]
      · rw [slackDensity, Set.indicator_of_notMem (show w ∉ Set.Ioi x from h),
          Set.indicator_of_notMem (show w ∉ Set.Ioi x from h), ENNReal.ofReal_zero]
    have h3 : Set.Ioi x ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x 1 := by
      ext w
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (ha.1.trans hx.1).trans h.1.le, h.2⟩⟩
    rw [h2, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, h3,
      lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (one_div_nonneg.2 hx1'.le), one_div_mul_cancel hx1'.ne',
      ENNReal.ofReal_one]
  rw [lintegral_congr_ae h1, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, one_mul]

theorem isTypeLaw_slackLaw : IsTypeLaw slackLaw := by
  refine isTypeLaw_of_density ?_
  rw [typeSquare, lintegral_slackDensity ⟨le_rfl, zero_le_one⟩, sub_zero, ENNReal.ofReal_one]

/-- The budget exceeds the value with probability one. -/
theorem slackLaw_ae : ∀ᵐ t ∂slackLaw, t.1 < t.2 := by
  refine (ae_withDensity_iff measurable_slackDensity.ennreal_ofReal).2
    (Eventually.of_forall fun t ht => ?_)
  by_contra h
  refine ht ?_
  rw [slackDensity, Set.indicator_of_notMem (show t.2 ∉ Set.Ioi t.1 from h), ENNReal.ofReal_zero]

/-- With types from `slackLaw` the first-price auction has the equilibrium
`min{(N - 1) x / N, w}`. -/
theorem isBudgetEq_slackLaw [Nontrivial ι] (hδ : 0 ≤ δ) [IsProbabilityMeasure slackLaw] :
    IsBudgetEq ι δ slackLaw fun x => shade (Fintype.card ι) * x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine isBudgetEq_linear hδ isTypeLaw_slackLaw fun b hb => ?_
  obtain ⟨hc0, hc1⟩ := shade_mem hN
  set c := shade (Fintype.card ι) with hc
  have ha : b / c ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hb.1 hc0.le, (div_le_one hc0).2 hb.2⟩
  have hR : MeasurableSet (Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have h1 : slackLaw {t : ℝ × ℝ | b ≤ c * t.1 ∧ b ≤ t.2} =
      slackLaw (Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine measure_congr ?_
    filter_upwards [slackLaw_ae, isTypeLaw_slackLaw.mem] with t ht htI
    refine propext ⟨fun h => ⟨⟨(div_le_iff₀' hc0).2 h.1, htI.1.2⟩, htI.2⟩, fun h => ?_⟩
    have h2 : b ≤ c * t.1 := (div_le_iff₀' hc0).1 h.1.1
    exact ⟨h2, (h2.trans (mul_le_of_le_one_left htI.1.1 hc1.le)).trans ht.le⟩
  have h2 : Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∩ typeSquare =
      Set.Icc (b / c) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.inter_eq_left.2 (Set.prod_mono (Set.Icc_subset_Icc_left ha.1) le_rfl)
  rw [h1, slackLaw, withDensity_apply _ hR, Measure.restrict_restrict hR, h2,
    lintegral_slackDensity ha]

/-- **Proposition 4.3** (Krishna, p. 45) is false as printed: its hypothesis is only that the
first-price auction has a symmetric equilibrium of the form `B^I(x, w) = min{β(x), w}`. If budgets
always exceed values, as they do for `slackLaw`, there is such an equilibrium, for each number of
bidders, but the two auctions have the same expected revenue. -/
theorem proposition_4_3_printed_false [Nontrivial ι] (hδ : 0 ≤ δ) [IsProbabilityMeasure slackLaw] :
    IsTypeLaw slackLaw ∧
      IsBudgetEq ι δ slackLaw (fun x => shade (Fintype.card ι) * x) ∧
      budgetRevenue (firstPrice ι 0) slackLaw (firstBudgetBid fun x => shade (Fintype.card ι) * x) =
        budgetRevenue (secondPrice ι 0) slackLaw secondBudgetBid := by
  have h1 := isBudgetEq_slackLaw (ι := ι) hδ
  obtain ⟨h2, h3⟩ := proposition_4_3_iff isTypeLaw_slackLaw h1
  refine ⟨isTypeLaw_slackLaw, h1, le_antisymm (not_lt.1 fun h => h3.1 h ?_) h2⟩
  exact measure_eq_zero_iff_ae_notMem.2 (slackLaw_ae.mono fun t ht => not_lt.2 ht.le)

omit [DecidableEq ι] in
/-- **p. 45** (Krishna): "`F^I(x) < F^II(x)` for all `x ∈ (0, 1)`" is false without a condition on
the law of the types: for `slackLaw` and its equilibrium the two functions are equal. -/
theorem claim_4_2_h_printed_false [Nontrivial ι] [IsProbabilityMeasure slackLaw] {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    outbidProb slackLaw (firstBudgetBid fun x => shade (Fintype.card ι) * x) z =
      outbidProb slackLaw secondBudgetBid z := by
  obtain ⟨hc0, hc1⟩ := shade_mem (Fintype.one_lt_card (α := ι))
  refine measureReal_congr ?_
  filter_upwards [slackLaw_ae, isTypeLaw_slackLaw.mem] with t ht htI
  refine propext ?_
  rw [equation_4_9 hz.2]
  change min (shade (Fintype.card ι) * t.1) t.2 < min (shade (Fintype.card ι) * z) 1 ↔
    min t.1 t.2 < z
  rw [min_eq_left ht.le, min_eq_left ((mul_le_of_le_one_left htI.1.1 hc1.le).trans ht.le),
    min_eq_left ((mul_le_of_le_one_left hz.1 hc1.le).trans hz.2)]
  exact mul_lt_mul_iff_right₀ hc0

/-! ### Types that never win -/

/-- The uniform law on `[1/2, 1] × [3/4, 1]`, as a density on `[0, 1]²`. -/
noncomputable def highLaw : Measure (ℝ × ℝ) :=
  (volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal
    ((Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1).indicator (fun _ => 8) t)

theorem highLaw_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    highLaw s = 8 * volume (s ∩ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1) := by
  have hR : MeasurableSet (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have h1 : (fun t => ENNReal.ofReal
      ((Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1).indicator (fun _ => 8) t)) =
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1).indicator fun _ => 8 := by
    funext t
    by_cases h : t ∈ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ENNReal.ofReal_ofNat]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  have h2 : (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1) ∩ (s ∩ typeSquare) =
      s ∩ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1 := by
    ext t
    refine ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, ⟨?_, h.2.1.2⟩, ?_, h.2.2.2⟩⟩
    · linarith [h.2.1.1]
    · linarith [h.2.2.1]
  rw [highLaw, withDensity_apply _ hs, Measure.restrict_restrict hs, h1, lintegral_indicator hR,
    Measure.restrict_restrict hR, h2, lintegral_const, Measure.restrict_apply_univ]

theorem isTypeLaw_highLaw : IsTypeLaw highLaw := by
  have h : highLaw Set.univ = 1 := by
    rw [highLaw_apply MeasurableSet.univ, Set.univ_inter, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    norm_num
  refine isTypeLaw_of_density ?_
  rwa [highLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- **p. 44** (Krishna): "it must be that `β(x) < x`" is false without a condition on the law of the
types. With two bidders and the uniform law on `[1/2, 1] × [3/4, 1]`, the first-price auction has an
equilibrium with `β(x) = (x + 1/2) / 2`, and `β(x) > x` for all `x < 1/2`: these types never win.
The strategy is optimal for every type in `[0, 1]²`. -/
theorem claim_4_2_f_printed_false (hι : Fintype.card ι = 2) (hδ : 0 ≤ δ)
    [IsProbabilityMeasure highLaw] :
    IsBudgetEq ι δ highLaw (fun x => (x + 1 / 2) / 2) ∧
      ∀ x : ℝ, x < 1 / 2 → x < (x + 1 / 2) / 2 := by
  refine ⟨?_, fun x hx => by linarith⟩
  have h := isTypeLaw_highLaw
  have hmono : StrictMonoOn (fun x : ℝ => (x + 1 / 2) / 2) (Set.Icc 0 1) := fun a _ b _ hab => by
    simp only
    linarith
  have hBm : Measurable (firstBudgetBid fun x => (x + 1 / 2) / 2) := by
    unfold firstBudgetBid
    fun_prop
  set ν := highLaw.map (firstBudgetBid fun x => (x + 1 / 2) / 2) with hν
  have hνp : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hBm.aemeasurable).2 inferInstance
  have hF : ∀ b ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), ν.real (Set.Iio b) = 4 * b - 2 := fun b hb => by
    have h1 : firstBudgetBid (fun x => (x + 1 / 2) / 2) ⁻¹' Set.Iio b ∩
        Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (3 / 4 : ℝ) 1 =
          Set.Ico (1 / 2 : ℝ) (2 * b - 1 / 2) ×ˢ Set.Icc (3 / 4 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨h2, h3⟩
        have h4 : (t.1 + 1 / 2) / 2 < b :=
          (min_lt_iff.1 (show min ((t.1 + 1 / 2) / 2) t.2 < b from h2)).resolve_right
            (not_lt.2 (hb.2.trans h3.2.1))
        exact ⟨⟨h3.1.1, by linarith⟩, h3.2⟩
      · rintro ⟨h2, h3⟩
        have h4 : (t.1 + 1 / 2) / 2 < b := by linarith [h2.2]
        exact ⟨(min_le_left ((t.1 + 1 / 2) / 2) t.2).trans_lt h4,
          ⟨h2.1, by linarith [h2.2, hb.2]⟩, h3⟩
    rw [measureReal_def, hν, Measure.map_apply hBm measurableSet_Iio,
      highLaw_apply (hBm measurableSet_Iio), h1, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ico, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [hb.1]), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofNat]
    ring
  have hF0 : ∀ b ≤ 1 / 2, ν.real (Set.Iio b) = 0 := fun b hb => by
    refine le_antisymm ?_ measureReal_nonneg
    refine (measureReal_mono (Set.Iio_subset_Iio hb)).trans (le_of_eq ?_)
    rw [hF _ ⟨le_rfl, by norm_num⟩]
    norm_num
  have hF1 : ∀ b, 3 / 4 ≤ b → ν.real (Set.Iio b) = 1 := fun b hb => by
    refine le_antisymm measureReal_le_one ?_
    refine (le_of_eq ?_).trans (measureReal_mono (Set.Iio_subset_Iio hb))
    rw [hF _ ⟨by norm_num, le_rfl⟩]
    norm_num
  refine isBudgetEq_of_budgetOptimal hδ h ⟨fun a b hab => ?_, fun b => pow_nonneg
    measureReal_nonneg _, fun b => pow_le_one₀ measureReal_nonneg measureReal_le_one, ?_, hmono,
    fun x hx => by linarith [hx.1], ?_⟩
  · exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Set.Iio_subset_Iio hab)) _
  · simp only [← hν, hF1 1 (by norm_num), one_pow]
  · intro x hx w hw b hb
    simp only [← hν, hι, show 2 - 1 = 1 from rfl, pow_one]
    set m := min ((x + 1 / 2) / 2) w with hm
    have hm1 : m ≤ (x + 1 / 2) / 2 := min_le_left _ _
    have hm2 : m ≤ 3 / 4 := by linarith [hx.2]
    have hR : 0 ≤ ν.real (Set.Iio m) * (x - m) := by
      rcases le_or_gt m (1 / 2) with h1 | h1
      · rw [hF0 m h1, zero_mul]
      · exact mul_nonneg measureReal_nonneg (by linarith)
    rcases le_or_gt b (1 / 2) with h1 | h1
    · rwa [hF0 b h1, zero_mul]
    · rcases le_or_gt x b with h2 | h2
      · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (by linarith)).trans hR
      · have h3 : ν.real (Set.Iio b) ≤ 4 * b - 2 := by
          rcases le_total b (3 / 4) with h4 | h4
          · exact (hF b ⟨h1.le, h4⟩).le
          · rw [hF1 b h4]; linarith
        have hm3 : 1 / 2 ≤ m := le_min (by linarith) (h1.le.trans hb.2)
        rw [hF m ⟨hm3, hm2⟩]
        refine (mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 h2.le)).trans ?_
        rcases min_choice ((x + 1 / 2) / 2) w with e | e
        · rw [← hm] at e
          rw [e]
          nlinarith [sq_nonneg ((x + 1 / 2) / 2 - b)]
        · rw [← hm] at e
          have h5 : b ≤ m := hb.2.trans e.ge
          nlinarith [mul_nonneg (sub_nonneg.2 h5)
            (show 0 ≤ (x + 1 / 2) / 2 - m + ((x + 1 / 2) / 2 - b) by linarith)]

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions with asymmetric bidders

Krishna, *Auction Theory*, §4.3 (p. 46): the values are independent, but bidder `i`'s value has his
own law `μ_i`, which can be any probability measure on the real line.

* `IsAsymmetricEq A μ T β`: the strategies `β_i` are a Bayesian-Nash equilibrium of the
  auction `A` with these values, at all values in `T_i` and against all alternative bids.
* `rival i`, `pairWin r b c`: with two bidders, the other bidder, and the probability that a bid `b`
  wins against the bid `c` (ties are broken by a fair coin).
* `winChance_two`, `firstPrice_interimPayoff_two`: the probability of winning and the expected
  profit in a first-price auction with two bidders, for any laws, atoms included.
* `claim_4_3_a`: asymmetries do not affect bidding in second-price auctions.
* `measurePreserving_pair`, `integral_pair`: the joint law of a bidder's value and his rival's
  value.
-/

namespace Krishna.Extensions

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### Equilibrium -/

/-- **Asymmetric equilibrium** (Krishna, §4.3, p. 46): the values are independent with laws `μ_i`,
and at every value `x ∈ T_i` the bid `β_i(x)` of bidder `i` is optimal against *all* alternative
bids, given that the others follow `β_j`. -/
def IsAsymmetricEq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Format ι) (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (T : ι → Set ℝ) (β : ι → ℝ → ℝ) : Prop :=
  (A.game (SignalStructure.indep μ)).IsBNEOn T β

/-- Equilibrium in terms of the expected profits, as integrals over the others' values. -/
theorem isAsymmetricEq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Format ι}
    (hA : A.IsMeasurable) {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {T : ι → Set ℝ}
    {β : ι → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j)) :
    IsAsymmetricEq A μ T β ↔ ∀ i, ∀ x ∈ T i, ∀ b,
      A.interimPayoff μ β i x b ≤ A.interimPayoff μ β i x (β i x) := by
  have h : ∀ i x b, (A.game (SignalStructure.indep μ)).interim β i x b =
      A.interimPayoff μ β i x b := fun i x b => Format.interim_eq_interimPayoff hA hβ i x b
  simp only [IsAsymmetricEq, IncompleteGame.IsBNEOn, h]

/-- With a common law of the values this is the symmetric equilibrium of §2.1. -/
theorem isSymmetricEq_iff_isAsymmetricEq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Format ι}
    {D : ValueDist} [IsProbabilityMeasure D.law] {β : ℝ → ℝ} :
    A.IsSymmetricEq D β ↔
      IsAsymmetricEq A (fun _ => D.law) (fun _ => closedSupport D.ω) fun _ => β := Iff.rfl

/-- **p. 46** (Krishna): asymmetries among the bidders do not affect bidding in a second-price
auction. Whatever the laws of the values, bidding one's value is optimal at all values and against
all competing bids, hence an equilibrium. For the strict part of dominance see `proposition_2_1`,
which holds for every joint distribution of the values. -/
theorem claim_4_3_a {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (r : ℝ)
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (∀ i, ((secondPrice ι r).game (SignalStructure.indep μ)).IsAlwaysOptimal i fun x => x) ∧
      IsAsymmetricEq (secondPrice ι r) μ (fun _ => Set.univ) fun _ x => x :=
  ⟨fun i => proposition_2_1_reserve r _ i,
    fun i t _ b => (proposition_2_1_exPost r (SignalStructure.indep μ)).1 i t b⟩

/-! ### Two bidders -/

/-- The other one of two bidders. -/
def rival (i : Fin 2) : Fin 2 := 1 - i

theorem rival_ne (i : Fin 2) : rival i ≠ i := by
  fin_cases i <;> simp [rival]

@[simp] theorem rival_rival (i : Fin 2) : rival (rival i) = i := by
  fin_cases i <;> simp [rival]

@[simp] theorem rival_zero : rival 0 = 1 := rfl

@[simp] theorem rival_one : rival 1 = 0 := rfl

theorem eq_or_eq_rival (i j : Fin 2) : j = i ∨ j = rival i := by
  fin_cases i <;> fin_cases j <;> simp

/-- The probability that the bid `b` wins against the single competing bid `c` if the reserve price
is `r`: a tie is broken by a fair coin. -/
noncomputable def pairWin (r b c : ℝ) : ℝ :=
  if b < r then 0 else if c < b then 1 else if c = b then 1 / 2 else 0

theorem pairWin_of_lt_reserve {r b : ℝ} (h : b < r) (c : ℝ) : pairWin r b c = 0 := by
  simp [pairWin, h]

theorem pairWin_of_gt {r b c : ℝ} (hr : r ≤ b) (h : c < b) : pairWin r b c = 1 := by
  simp [pairWin, h, not_lt.2 hr]

theorem pairWin_self {r b : ℝ} (hr : r ≤ b) : pairWin r b b = 1 / 2 := by
  simp [pairWin, not_lt.2 hr]

theorem pairWin_of_lt {r b c : ℝ} (h : b < c) : pairWin r b c = 0 := by
  simp [pairWin, not_lt.2 h.le, h.ne']

theorem pairWin_nonneg (r b c : ℝ) : 0 ≤ pairWin r b c := by
  unfold pairWin; split_ifs <;> norm_num

theorem pairWin_le_one (r b c : ℝ) : pairWin r b c ≤ 1 := by
  unfold pairWin; split_ifs <;> norm_num

theorem measurable_pairWin (r : ℝ) : Measurable fun p : ℝ × ℝ => pairWin r p.1 p.2 := by
  unfold pairWin
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const
        measurable_const))

/-- If both bids reach the reserve price, the object is sold. -/
theorem pairWin_add {r b c : ℝ} (hb : r ≤ b) (hc : r ≤ c) : pairWin r b c + pairWin r c b = 1 := by
  rcases lt_trichotomy b c with h | h | h
  · rw [pairWin_of_lt h, pairWin_of_gt hc h, zero_add]
  · subst h; rw [pairWin_self hb]; norm_num
  · rw [pairWin_of_gt hb h, pairWin_of_lt h, add_zero]

/-- `pairWin` is the winning probability of the sealed-bid auctions of Chapter 2. -/
theorem winProb_eq_pairWin (r : ℝ) (a : Fin 2 → ℝ) (i : Fin 2) :
    winProb r a i = pairWin r (a i) (a (rival i)) := by
  rcases lt_or_ge (a i) r with h | h
  · rw [winProb_of_lt_reserve h, pairWin_of_lt_reserve h]
  rcases lt_trichotomy (a i) (a (rival i)) with h1 | h1 | h1
  · rw [winProb_of_lt h1, pairWin_of_lt h1]
  · have hw : winners r a = Finset.univ := by
      have hall : ∀ j, a j = a i := fun j => by
        rcases eq_or_eq_rival i j with h2 | h2
        · rw [h2]
        · rw [h2, h1]
      ext j
      rw [mem_winners]
      refine ⟨fun _ => Finset.mem_univ j, fun _ => ⟨?_, fun k => ?_⟩⟩
      · rwa [hall j]
      · rw [hall j, hall k]
    rw [winProb_of_mem (by rw [hw]; exact Finset.mem_univ i), hw, ← h1, pairWin_self h]
    norm_num
  · rw [pairWin_of_gt h h1, winProb_of_forall_lt h]
    intro j hj
    rcases eq_or_eq_rival i j with rfl | rfl
    · exact absurd rfl hj
    · exact h1

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

/-- A function of one bidder's value has the same expectation under the joint law. -/
theorem integral_pi_eval (i : Fin 2) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (μ i)) :
    ∫ y, g (y i) ∂(Measure.pi μ) = ∫ t, g t ∂(μ i) := by
  have h := (measurePreserving_eval μ i).map_eq
  conv_rhs => rw [← h]
  rw [integral_map (measurable_pi_apply i).aemeasurable (by rwa [h])]

/-- With two bidders the probability of winning is the expectation of `pairWin` over the rival's
value. -/
theorem winChance_eq_integral (r : ℝ) {β : Fin 2 → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : Fin 2) (b : ℝ) :
    winChance r μ β i b = ∫ t, pairWin r b (β (rival i) t) ∂(μ (rival i)) := by
  unfold winChance
  have hm : AEStronglyMeasurable (fun t => pairWin r b (β (rival i) t)) (μ (rival i)) :=
    ((measurable_pairWin r).comp_aemeasurable
      (aemeasurable_const.prodMk (hβ (rival i)))).aestronglyMeasurable
  rw [← integral_pi_eval (rival i) hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [winProb_eq_pairWin, Function.update_self, Function.update_of_ne (rival_ne i)]

/-- **The probability of winning against one rival**, for any law of his value: the probability that
he bids less, plus half the probability of a tie. -/
theorem winChance_two {r : ℝ} {β : Fin 2 → ℝ → ℝ} (hβ : ∀ j, AEMeasurable (β j) (μ j))
    (i : Fin 2) {b : ℝ} (hb : r ≤ b) :
    winChance r μ β i b = (μ (rival i)).real {t | β (rival i) t < b} +
      1 / 2 * (μ (rival i)).real {t | β (rival i) t = b} := by
  rw [winChance_eq_integral r hβ]
  have h1 : NullMeasurableSet {t | β (rival i) t < b} (μ (rival i)) :=
    (hβ _).nullMeasurableSet_preimage measurableSet_Iio
  have h2 : NullMeasurableSet {t | β (rival i) t = b} (μ (rival i)) :=
    (hβ _).nullMeasurableSet_preimage (measurableSet_singleton b)
  have h3 : (fun t => pairWin r b (β (rival i) t)) =
      fun t => {t | β (rival i) t < b}.indicator (fun _ => (1 : ℝ)) t +
        {t | β (rival i) t = b}.indicator (fun _ => (1 / 2 : ℝ)) t := by
    funext t
    rcases lt_trichotomy (β (rival i) t) b with h | h | h
    · simp [pairWin_of_gt hb h, h, h.ne]
    · simp [h, pairWin_self hb]
    · simp [pairWin_of_lt h, not_lt.2 h.le, h.ne']
  rw [h3, integral_add ((integrable_const _).indicator₀ h1) ((integrable_const _).indicator₀ h2),
    integral_indicator₀ h1, integral_indicator₀ h2, setIntegral_const, setIntegral_const]
  simp [mul_comm]

/-- **The expected profit in a first-price auction with two bidders** (Krishna, p. 46), for any laws
of the values: `(Prob[β_j(X_j) < b] + ½ Prob[β_j(X_j) = b]) (x - b)`. -/
theorem firstPrice_interimPayoff_two {r : ℝ} {β : Fin 2 → ℝ → ℝ}
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : Fin 2) (x : ℝ) {b : ℝ} (hb : r ≤ b) :
    (firstPrice (Fin 2) r).interimPayoff μ β i x b =
      ((μ (rival i)).real {t | β (rival i) t < b} +
        1 / 2 * (μ (rival i)).real {t | β (rival i) t = b}) * (x - b) := by
  rw [firstPrice_interimPayoff, winChance_two hβ i hb]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- A bid below the reserve price yields nothing. -/
theorem firstPrice_interimPayoff_out {r : ℝ} (β : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : ℝ) {b : ℝ}
    (hb : b < r) : (firstPrice (Fin 2) r).interimPayoff μ β i x b = 0 := by
  rw [firstPrice_interimPayoff, winChance_of_lt_reserve _ _ _ hb, zero_mul]

/-! ### The joint law of the two values -/

/-- A bidder's value and his rival's value are independent. -/
theorem measurePreserving_pair (i : Fin 2) :
    MeasurePreserving (fun y : Fin 2 → ℝ => (y i, y (rival i))) (Measure.pi μ)
      ((μ i).prod (μ (rival i))) := by
  have h0 : MeasurePreserving (fun y : Fin 2 → ℝ => (y 0, y 1)) (Measure.pi μ)
      ((μ 0).prod (μ 1)) := measurePreserving_piFinTwo μ
  fin_cases i
  · exact h0
  · exact (Measure.measurePreserving_swap (μ := μ 0) (ν := μ 1)).comp h0

/-- A property that holds with probability one holds for almost every value of the one bidder and
almost every value of the other. -/
theorem ae_ae_of_ae_pi {p : (Fin 2 → ℝ) → Prop} (h : ∀ᵐ y ∂(Measure.pi μ), p y) (i : Fin 2)
    {q : ℝ → ℝ → Prop} (hq : ∀ y : Fin 2 → ℝ, p y → q (y i) (y (rival i))) :
    ∀ᵐ x ∂(μ i), ∀ᵐ t ∂(μ (rival i)), q x t := by
  have h1 : ∀ᵐ z ∂((μ i).prod (μ (rival i))), q z.1 z.2 := by
    rw [← (measurePreserving_pair i).map_eq]
    have he : MeasurableEmbedding fun y : Fin 2 → ℝ => (y i, y (rival i)) := by
      fin_cases i
      · exact (MeasurableEquiv.piFinTwo fun _ => ℝ).measurableEmbedding
      · exact MeasurableEquiv.prodComm.measurableEmbedding.comp
          (MeasurableEquiv.piFinTwo fun _ => ℝ).measurableEmbedding
    rw [he.ae_map_iff]
    exact h.mono hq
  exact Measure.ae_ae_of_ae_prod h1

/-- Expectations over both values as iterated integrals. -/
theorem integral_pair (i : Fin 2) {g : ℝ × ℝ → ℝ}
    (hg : AEStronglyMeasurable g ((μ i).prod (μ (rival i)))) :
    ∫ y : Fin 2 → ℝ, g (y i, y (rival i)) ∂(Measure.pi μ) =
      ∫ z, g z ∂((μ i).prod (μ (rival i))) := by
  have h := (measurePreserving_pair (μ := μ) i)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rwa [h.map_eq])]

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibria of asymmetric first-price auctions are increasing

Krishna, *Auction Theory*, §4.3.1 (p. 46). Two bidders with independent values distributed according
to `F_i` on `[0, ω_i]` take part in a first-price auction. The book supposes that the equilibrium
strategies are increasing and differentiable. Here nothing is assumed about an equilibrium except
that the strategies are measurable, and it is shown that every bidder with a positive value

* has a positive expected profit (`firstPriceEq_profit_pos`), and bids less than his value;
* bids strictly more the higher his value (`firstPriceEq_strictMonoOn`), so that no bid is made with
  positive probability.

A bidder with value `0` does not make a positive bid (`firstPriceEq_zero`). The random tie-break is
essential for these results.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### The equilibrium conditions -/

/-- **An equilibrium of the first-price auction with two asymmetric bidders** (Krishna, §4.3.1,
p. 46): the values are independent draws from `F_1` on `[0, ω_1]` and `F_2` on `[0, ω_2]`, there is
no reserve price, and `β_i(x)` is optimal for bidder `i` at every value `x ∈ [0, ω_i]` against all
bids. -/
def IsFirstPriceEq (D : Fin 2 → ValueDist) (β : Fin 2 → ℝ → ℝ) : Prop :=
  @IsAsymmetricEq (Fin 2) _ _ (firstPrice (Fin 2) 0) (fun i => (D i).law)
    (fun i => (D i).isProbabilityMeasure_law) (fun i => closedSupport (D i).ω) β

/-- The probability that the bid `b` wins against a rival with values from `D` who follows `β`: he
bids less, or he bids the same and loses the toss. -/
noncomputable def bidWin (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  D.law.real {t | β t < b} + 1 / 2 * D.law.real {t | β t = b}

/-- The expected profit of a bidder with value `x` from the bid `b`; a negative bid stands for
staying out. -/
noncomputable def bidProfit (D : ValueDist) (β : ℝ → ℝ) (x b : ℝ) : ℝ :=
  if b < 0 then 0 else bidWin D β b * (x - b)

theorem bidProfit_of_neg (D : ValueDist) (β : ℝ → ℝ) (x : ℝ) {b : ℝ} (hb : b < 0) :
    bidProfit D β x b = 0 := by simp [bidProfit, hb]

theorem bidProfit_of_nonneg (D : ValueDist) (β : ℝ → ℝ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    bidProfit D β x b = bidWin D β b * (x - b) := by simp [bidProfit, not_lt.2 hb]

theorem isFirstPriceEq_iff {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ}
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) :
    IsFirstPriceEq D β ↔ ∀ i j, j ≠ i → ∀ x ∈ closedSupport (D i).ω, ∀ b,
      bidProfit (D j) (β j) x b ≤ bidProfit (D j) (β j) x (β i x) := by
  have : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have h : ∀ i x b, (firstPrice (Fin 2) 0).interimPayoff (fun i => (D i).law) β i x b =
      bidProfit (D (rival i)) (β (rival i)) x b := fun i x b => by
    rcases lt_or_ge b 0 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb, bidProfit_of_neg _ _ _ hb]
    · rw [firstPrice_interimPayoff_two hβ _ _ hb, bidProfit_of_nonneg _ _ _ hb, bidWin]
  unfold IsFirstPriceEq
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 0) hβ]
  simp only [h]
  constructor
  · intro H i j hj
    rcases eq_or_eq_rival i j with rfl | rfl
    · exact absurd rfl hj
    · exact H i
  · intro H i
    exact H i _ (rival_ne i)

/-! ### Probabilities of winning -/

theorem bidWin_nonneg (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : 0 ≤ bidWin D β b := by
  unfold bidWin; positivity

variable {D : ValueDist} {β : ℝ → ℝ}

theorem law_real_le_eq (hβ : AEMeasurable β D.law) (b : ℝ) :
    D.law.real {t | β t ≤ b} = D.law.real {t | β t < b} + D.law.real {t | β t = b} := by
  have := D.isProbabilityMeasure_law
  have h : {t | β t ≤ b} = {t | β t < b} ∪ {t | β t = b} := by
    ext t; exact (le_iff_lt_or_eq : β t ≤ b ↔ _)
  have hm : NullMeasurableSet (β ⁻¹' {b}) D.law :=
    hβ.nullMeasurableSet_preimage (measurableSet_singleton b)
  rw [h, measureReal_union₀ (t := {t | β t = b}) hm]
  exact (Set.disjoint_left.2 fun t (h1 : β t < b) (h2 : β t = b) => h1.ne h2).aedisjoint

/-- A higher bid wins against all bids up to a lower one. -/
theorem law_real_le_bidWin {a b : ℝ} (hab : a < b) :
    D.law.real {t | β t ≤ a} ≤ bidWin D β b := by
  have := D.isProbabilityMeasure_law
  have h : D.law.real {t | β t ≤ a} ≤ D.law.real {t | β t < b} :=
    measureReal_mono fun t (ht : β t ≤ a) => ht.trans_lt hab
  unfold bidWin
  linarith [measureReal_nonneg (μ := D.law) (s := {t | β t = b})]

theorem bidWin_le_law (hβ : AEMeasurable β D.law) (b : ℝ) :
    bidWin D β b ≤ D.law.real {t | β t ≤ b} := by
  rw [law_real_le_eq hβ, bidWin]
  linarith [measureReal_nonneg (μ := D.law) (s := {t | β t = b})]

theorem bidWin_mono (hβ : AEMeasurable β D.law) : Monotone (bidWin D β) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (bidWin_le_law hβ a).trans (law_real_le_bidWin h)

theorem bidWin_le_one (hβ : AEMeasurable β D.law) (b : ℝ) : bidWin D β b ≤ 1 := by
  have := D.isProbabilityMeasure_law
  exact (bidWin_le_law hβ b).trans measureReal_le_one

/-- If the bid `b` never wins then the rival always bids more. -/
theorem ae_lt_of_bidWin_eq_zero (hβ : AEMeasurable β D.law) {b : ℝ} (h : bidWin D β b = 0) :
    ∀ᵐ t ∂D.law, b < β t := by
  have := D.isProbabilityMeasure_law
  have h1 := measureReal_nonneg (μ := D.law) (s := {t | β t = b})
  have h2 := measureReal_nonneg (μ := D.law) (s := {t | β t < b})
  have h3 : D.law.real {t | β t ≤ b} = 0 := by
    rw [law_real_le_eq hβ]; unfold bidWin at h; linarith
  rw [measureReal_eq_zero_iff] at h3
  rw [ae_iff]
  simpa using h3

/-- Some bid wins with positive probability. -/
theorem exists_bidWin_pos (hβ : AEMeasurable β D.law) : ∃ b, 0 < b ∧ 0 < bidWin D β b := by
  have := D.isProbabilityMeasure_law
  by_contra! h
  have h1 : ∀ᵐ t ∂D.law, ∀ n : ℕ, (n : ℝ) + 1 < β t := ae_all_iff.2 fun n =>
    ae_lt_of_bidWin_eq_zero hβ (le_antisymm (h _ (by positivity)) (bidWin_nonneg _ _ _))
  obtain ⟨t, ht⟩ := h1.exists
  obtain ⟨n, hn⟩ := exists_nat_gt (β t)
  linarith [ht n]

/-- Something that holds for almost every value holds for some value in each interval. -/
theorem exists_mem_Ioo_of_ae {w : ℝ} (hw : D.ω = (w : EReal)) {p : ℝ → Prop}
    (h : ∀ᵐ x ∂D.law, p x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ w) :
    ∃ x ∈ Set.Ioo a b, p x := by
  have hlaw := D.isProbabilityMeasure_law
  have hatom := D.noAtoms_law
  by_contra! hn
  have h0 : D.law (Set.Ioo a b) = 0 := measure_mono_null (fun x hx => hn x hx) (ae_iff.1 h)
  have h1 : D.law.real (Set.Ioc a b) = 0 := by
    rw [measureReal_eq_zero_iff, ← measure_congr Ioo_ae_eq_Ioc, h0]
  rw [D.law_real_Ioc hab.le] at h1
  have hS : ∀ x, 0 ≤ x → x ≤ w → x ∈ closedSupport D.ω := fun x h1 h2 => by
    rw [hw, closedSupport_coe]; exact ⟨h1, h2⟩
  have := D.F_strictMonoOn (hS a ha (hab.le.trans hb)) (hS b (ha.trans hab.le) hb) hab
  linarith

/-! ### Every positive value makes a positive profit -/

variable {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

/-- The equilibrium inequality for a value in `[0, ω_i]`. -/
theorem firstPriceEq_le (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) (b : ℝ) :
    bidProfit (D j) (β j) x b ≤ bidProfit (D j) (β j) x (β i x) :=
  (isFirstPriceEq_iff hβ).1 h i j hij x (by rwa [hw, closedSupport_coe]) b

theorem firstPriceEq_nonneg (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) : 0 ≤ bidProfit (D j) (β j) x (β i x) := by
  have h1 := firstPriceEq_le hw hβ h hij hx (-1)
  rwa [bidProfit_of_neg _ _ _ (by norm_num)] at h1

theorem width_pos (hw : ∀ i, (D i).ω = (w i : EReal)) (i : Fin 2) : 0 < w i := by
  have := (D i).ω_pos
  rw [hw] at this
  exact_mod_cast this

/-- If bids below `c` never win against bidder `j`, then his values below `c` bid at least `c` and
never win. -/
theorem firstPriceEq_low_values (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {c : ℝ} (hc : 0 < c) (h0 : ∀ b, 0 ≤ b → b < c → bidWin (D j) (β j) b = 0) :
    ∀ᵐ y ∂(D j).law, y < c → c ≤ β j y ∧ bidWin (D i) (β i) (β j y) = 0 := by
  have h1 : ∀ᵐ y ∂(D j).law, ∀ n : ℕ, c - c / ((n : ℝ) + 1) < β j y := ae_all_iff.2 fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ae_lt_of_bidWin_eq_zero (hβ j) (h0 _ ?_ ?_)
    · rw [sub_nonneg, div_le_iff₀ hn]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · linarith [div_pos hc hn]
  filter_upwards [h1, (D j).ae_mem_openSupport] with y hy hyS hyc
  rw [hw, openSupport_coe] at hyS
  have h2 : c ≤ β j y := by
    have hlim : Tendsto (fun n : ℕ => c - c / ((n : ℝ) + 1)) atTop (𝓝 (c - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
      simpa [div_eq_mul_inv] using this
    rw [sub_zero] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun n => (hy n).le)
  refine ⟨h2, ?_⟩
  have h3 := firstPriceEq_nonneg hw hβ h hij.symm ⟨hyS.1.le, hyS.2.le⟩
  rw [bidProfit_of_nonneg _ _ _ (hc.le.trans h2)] at h3
  have h4 := bidWin_nonneg (D i) (β i) (β j y)
  nlinarith

/-- In equilibrium low bids win with positive probability against one of the bidders. -/
theorem firstPriceEq_no_common_zero (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {c : ℝ} (hc : 0 < c) :
    ¬ (bidWin (D i) (β i) c = 0 ∧ bidWin (D j) (β j) c = 0) := by
  intro hcc
  set Z : Set ℝ := {b | 0 < b ∧ bidWin (D i) (β i) b = 0 ∧ bidWin (D j) (β j) b = 0} with hZ
  have hcZ : c ∈ Z := ⟨hc, hcc⟩
  obtain ⟨M, hM0, hM⟩ := exists_bidWin_pos (hβ i)
  have hbdd : BddAbove Z := ⟨M, fun b hb => by
    by_contra! hn
    exact absurd ((bidWin_mono (hβ i) hn.le).trans_eq hb.2.1) (not_le.2 hM)⟩
  set s := sSup Z with hs
  have hs0 : 0 < s := hc.trans_le (le_csSup hbdd hcZ)
  have hzero : ∀ b, 0 ≤ b → b < s →
      bidWin (D i) (β i) b = 0 ∧ bidWin (D j) (β j) b = 0 := fun b _ hb => by
    obtain ⟨z, hz, hbz⟩ := exists_lt_of_lt_csSup ⟨c, hcZ⟩ hb
    exact ⟨le_antisymm ((bidWin_mono (hβ i) hbz.le).trans_eq hz.2.1) (bidWin_nonneg _ _ _),
      le_antisymm ((bidWin_mono (hβ j) hbz.le).trans_eq hz.2.2) (bidWin_nonneg _ _ _)⟩
  have hj := firstPriceEq_low_values hw hβ h hij hs0 fun b h0 hb => (hzero b h0 hb).2
  have hi := firstPriceEq_low_values hw hβ h hij.symm hs0 fun b h0 hb => (hzero b h0 hb).1
  have hlt : ∀ k, 0 < min s (w k) := fun k => lt_min hs0 (width_pos hw k)
  have hsi : bidWin (D i) (β i) s = 0 := by
    obtain ⟨y, hy, hyy⟩ := exists_mem_Ioo_of_ae (hw j) hj le_rfl (hlt j) (min_le_right _ _)
    have := hyy (hy.2.trans_le (min_le_left _ _))
    exact le_antisymm ((bidWin_mono (hβ i) this.1).trans_eq this.2) (bidWin_nonneg _ _ _)
  have hsj : bidWin (D j) (β j) s = 0 := by
    obtain ⟨y, hy, hyy⟩ := exists_mem_Ioo_of_ae (hw i) hi le_rfl (hlt i) (min_le_right _ _)
    have := hyy (hy.2.trans_le (min_le_left _ _))
    exact le_antisymm ((bidWin_mono (hβ j) this.1).trans_eq this.2) (bidWin_nonneg _ _ _)
  obtain ⟨y, hy, hy1, hy2⟩ := exists_mem_Ioo_of_ae (hw j)
    (hj.and (ae_lt_of_bidWin_eq_zero (hβ j) hsj)) le_rfl (hlt j) (min_le_right _ _)
  obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_Ioo_of_ae (hw i)
    (hi.and (ae_lt_of_bidWin_eq_zero (hβ i) hsi)) le_rfl (hlt i) (min_le_right _ _)
  have h1 := (hy1 (hy.2.trans_le (min_le_left _ _))).2
  have h2 := (hz1 (hz.2.trans_le (min_le_left _ _))).2
  have h3 : min (β j y) (β i z) ∈ Z := ⟨hs0.trans (lt_min hy2 hz2),
    le_antisymm ((bidWin_mono (hβ i) (min_le_left _ _)).trans_eq h1) (bidWin_nonneg _ _ _),
    le_antisymm ((bidWin_mono (hβ j) (min_le_right _ _)).trans_eq h2) (bidWin_nonneg _ _ _)⟩
  exact absurd (le_csSup hbdd h3) (not_le.2 (lt_min hy2 hz2))

/-- **Every bidder with a positive value has a positive expected profit** in every equilibrium of
the first-price auction, whatever the strategies. -/
theorem firstPriceEq_profit_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) : 0 < bidProfit (D j) (β j) x (β i x) := by
  by_contra! hn
  have h0 : ∀ b, 0 ≤ b → b < x → bidWin (D j) (β j) b = 0 := fun b hb hbx => by
    have h1 := (firstPriceEq_le hw hβ h hij ⟨hx.1.le, hx.2⟩ b).trans hn
    rw [bidProfit_of_nonneg _ _ _ hb] at h1
    have h2 := bidWin_nonneg (D j) (β j) b
    nlinarith
  obtain ⟨y, hy, hyy⟩ := exists_mem_Ioo_of_ae (hw j)
    (firstPriceEq_low_values hw hβ h hij hx.1 h0) le_rfl
    (lt_min hx.1 (width_pos hw j)) (min_le_right _ _)
  obtain ⟨h1, h2⟩ := hyy (hy.2.trans_le (min_le_left _ _))
  refine firstPriceEq_no_common_zero hw hβ h hij (half_pos hx.1) ⟨?_, h0 _ (half_pos hx.1).le
    (half_lt_self hx.1)⟩
  exact le_antisymm ((bidWin_mono (hβ i) ((half_le_self hx.1.le).trans h1)).trans_eq h2)
    (bidWin_nonneg _ _ _)

/-- In equilibrium a bidder with a positive value makes a nonnegative bid below his value that wins
with positive probability. -/
theorem firstPriceEq_bounds (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) :
    0 ≤ β i x ∧ β i x < x ∧ 0 < bidWin (D j) (β j) (β i x) := by
  have h1 := firstPriceEq_profit_pos hw hβ h hij hx
  have h0 : 0 ≤ β i x := by
    by_contra! hn
    rw [bidProfit_of_neg _ _ _ hn] at h1
    exact lt_irrefl _ h1
  rw [bidProfit_of_nonneg _ _ _ h0] at h1
  have h2 := bidWin_nonneg (D j) (β j) (β i x)
  have h3 : 0 < bidWin (D j) (β j) (β i x) := h2.lt_of_ne fun h3 => by
    rw [← h3, zero_mul] at h1; exact lt_irrefl _ h1
  exact ⟨h0, by nlinarith, h3⟩

/-- In equilibrium every positive bid wins with positive probability. -/
theorem firstPriceEq_bidWin_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (j : Fin 2) {b : ℝ}
    (hb : 0 < b) : 0 < bidWin (D j) (β j) b := by
  have hm : 0 < min b (w (rival j)) := lt_min hb (width_pos hw _)
  obtain ⟨-, h2, h3⟩ := firstPriceEq_bounds hw hβ h (rival_ne j).symm ⟨hm, min_le_right _ _⟩
  exact h3.trans_le (bidWin_mono (hβ j) (h2.le.trans (min_le_left _ _)))

/-- **`β_i(0) = 0`** (Krishna, p. 46), as far as it is true: a bidder with value `0` does not make a
positive bid. A bid of `0` and staying out give him the same. -/
theorem firstPriceEq_zero (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    β i 0 ≤ 0 := by
  by_contra! hn
  have h1 := firstPriceEq_nonneg hw hβ h (rival_ne i) ⟨le_rfl, (width_pos hw i).le⟩
  rw [bidProfit_of_nonneg _ _ _ hn.le] at h1
  have h2 := firstPriceEq_bidWin_pos hw hβ h (rival i) hn
  nlinarith

/-! ### The strategies are strictly increasing -/

/-- In equilibrium a bidder with a higher value does not bid less. -/
theorem firstPriceEq_monotoneOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    MonotoneOn (β i) (Set.Ioc 0 (w i)) := by
  intro x hx y hy hxy
  by_contra! hn
  have hlt : x < y := lt_of_le_of_ne hxy fun e => by rw [e] at hn; exact lt_irrefl _ hn
  have hj := rival_ne i
  obtain ⟨hx0, hx1, hx2⟩ := firstPriceEq_bounds hw hβ h hj hx
  obtain ⟨hy0, hy1, hy2⟩ := firstPriceEq_bounds hw hβ h hj hy
  have h1 := firstPriceEq_le hw hβ h hj ⟨hx.1.le, hx.2⟩ (β i y)
  have h2 := firstPriceEq_le hw hβ h hj ⟨hy.1.le, hy.2⟩ (β i x)
  rw [bidProfit_of_nonneg _ _ _ hy0, bidProfit_of_nonneg _ _ _ hx0] at h1
  rw [bidProfit_of_nonneg _ _ _ hx0, bidProfit_of_nonneg _ _ _ hy0] at h2
  have h3 := bidWin_mono (hβ (rival i)) hn.le
  have h4 : bidWin (D (rival i)) (β (rival i)) (β i x) ≤
      bidWin (D (rival i)) (β (rival i)) (β i y) := by nlinarith
  rw [le_antisymm h3 h4] at h1
  nlinarith

/-- If a bid of bidder `i` has positive probability, then bidder `j` never makes it. -/
theorem firstPriceEq_atom_disjoint (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {b : ℝ} (hq : 0 < (D i).law.real {t | β i t = b}) {y : ℝ} (hy : y ∈ Set.Ioc 0 (w j)) :
    β j y ≠ b := by
  intro hyb
  obtain ⟨h0, h1, h2⟩ := firstPriceEq_bounds hw hβ h hij.symm hy
  rw [hyb] at h0 h1 h2
  set q := (D i).law.real {t | β i t = b} with hqd
  have h3 : ∀ ε, 0 < ε → (bidWin (D i) (β i) b + 1 / 2 * q) * (y - (b + ε)) ≤
      bidWin (D i) (β i) b * (y - b) := fun ε hε => by
    have h4 := firstPriceEq_le hw hβ h hij.symm ⟨hy.1.le, hy.2⟩ (b + ε)
    rw [bidProfit_of_nonneg _ _ _ (by linarith), hyb, bidProfit_of_nonneg _ _ _ h0] at h4
    have h5 := law_real_le_bidWin (D := D i) (β := β i) (lt_add_of_pos_right b hε)
    rw [law_real_le_eq (hβ i)] at h5
    have h6 : bidWin (D i) (β i) b + 1 / 2 * q ≤ bidWin (D i) (β i) (b + ε) := by
      unfold bidWin at h5 ⊢; linarith
    rcases le_or_gt 0 (y - (b + ε)) with h7 | h7
    · exact (mul_le_mul_of_nonneg_right h6 h7).trans h4
    · have : 0 < bidWin (D i) (β i) b + 1 / 2 * q := by positivity
      nlinarith
  have h4 : (bidWin (D i) (β i) b + 1 / 2 * q) * (y - b) ≤ bidWin (D i) (β i) b * (y - b) := by
    have hW : 0 < bidWin (D i) (β i) b + 1 / 2 * q := by positivity
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := h3 (δ / (bidWin (D i) (β i) b + 1 / 2 * q)) (by positivity)
    have e : (bidWin (D i) (β i) b + 1 / 2 * q) *
        (δ / (bidWin (D i) (β i) b + 1 / 2 * q)) = δ := by field_simp
    linarith [e, mul_sub (bidWin (D i) (β i) b + 1 / 2 * q) (y - b)
      (δ / (bidWin (D i) (β i) b + 1 / 2 * q)), show y - (b + δ / (bidWin (D i) (β i) b +
        1 / 2 * q)) = y - b - δ / (bidWin (D i) (β i) b + 1 / 2 * q) by ring]
  nlinarith

/-- **In equilibrium no bid is made with positive probability**, except that a bidder may stay out
when his value is `0`. -/
theorem firstPriceEq_no_atoms (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) (b : ℝ) :
    (D i).law.real {t | β i t = b} = 0 := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  by_contra hne
  set j := rival i with hj
  have hji : j ≠ i := rival_ne i
  have hq : 0 < (D i).law.real {t | β i t = b} := measureReal_nonneg.lt_of_ne (Ne.symm hne)
  have hS : ∀ᵐ t ∂(D i).law, t ∈ Set.Ioo 0 (w i) := by
    have := (D i).ae_mem_openSupport
    rwa [hw, openSupport_coe] at this
  have hSj : ∀ᵐ t ∂(D j).law, t ∈ Set.Ioo 0 (w j) := by
    have := (D j).ae_mem_openSupport
    rwa [hw, openSupport_coe] at this
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ Set.Ioo 0 (w i), β i x = b := by
    by_contra! hn
    refine hne ?_
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun t (ht : β i t = b) hts => hn t hts ht) (ae_iff.1 hS)
  obtain ⟨h0, h1, h2⟩ := firstPriceEq_bounds hw hβ h hji ⟨hx.1, hx.2.le⟩
  rw [hxb] at h0 h1 h2
  have hdis : ∀ y ∈ Set.Ioo 0 (w j), β j y ≠ b := fun y hy =>
    firstPriceEq_atom_disjoint hw hβ h hji hq ⟨hy.1, hy.2.le⟩
  have hzero : (D j).law.real {t | β j t = b} = 0 := by
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (fun t (ht : β j t = b) hts => hdis t hts ht) (ae_iff.1 hSj)
  have hb0 : 0 < b := by
    refine h0.lt_of_ne fun hb => ?_
    have : ∀ᵐ t ∂(D j).law, 0 ≤ β j t := hSj.mono fun t ht =>
      (firstPriceEq_bounds hw hβ h hji.symm ⟨ht.1, ht.2.le⟩).1
    have h3 : (D j).law.real {t | β j t < b} = 0 := by
      rw [measureReal_eq_zero_iff, ← hb]
      exact measure_mono_null (fun t (ht : β j t < 0) => by simpa using ht) (ae_iff.1 this)
    unfold bidWin at h2
    rw [hzero, h3] at h2
    norm_num at h2
  -- values of bidder `j` who bid just below `b` would rather outbid the atom
  set W := bidWin (D i) (β i) (b / 2) with hWd
  have hW : 0 < W := firstPriceEq_bidWin_pos hw hβ h i (half_pos hb0)
  set q := (D i).law.real {t | β i t = b} with hqd
  have hq1 : q ≤ 1 := measureReal_le_one
  obtain ⟨δ, hδ0, hδb, hδ⟩ : ∃ δ, 0 < δ ∧ δ < b / 4 ∧ δ * (1 + 1 / q) < W * (b / 4) := by
    refine ⟨min (b / 8) (W * (b / 8) / (1 + 1 / q)), ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (by positivity)
    · exact (min_le_left _ _).trans_lt (by linarith)
    · calc min (b / 8) (W * (b / 8) / (1 + 1 / q)) * (1 + 1 / q)
          ≤ W * (b / 8) / (1 + 1 / q) * (1 + 1 / q) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = W * (b / 8) := by field_simp
        _ < W * (b / 4) := by nlinarith [mul_pos hW hb0]
  have hgap : ∀ y ∈ Set.Ioo 0 (w j), ¬ (b - δ < β j y ∧ β j y < b) := by
    rintro y hy ⟨hy1, hy2⟩
    obtain ⟨g0, g1, g2⟩ := firstPriceEq_bounds hw hβ h hji.symm ⟨hy.1, hy.2.le⟩
    have hyI : y ∈ Set.Icc 0 (w j) := ⟨hy.1.le, hy.2.le⟩
    set u := β j y with hu
    have k1 : ∀ ε, 0 < ε → (bidWin (D i) (β i) u + q) * (y - (b + ε)) ≤
        bidWin (D i) (β i) u * (y - u) := fun ε hε => by
      have h4 := firstPriceEq_le hw hβ h hji.symm hyI (b + ε)
      rw [bidProfit_of_nonneg _ _ _ (by linarith), ← hu, bidProfit_of_nonneg _ _ _ g0] at h4
      have h5 := law_real_le_bidWin (D := D i) (β := β i) (lt_add_of_pos_right b hε)
      rw [law_real_le_eq (hβ i)] at h5
      have h6 : bidWin (D i) (β i) u ≤ (D i).law.real {t | β i t < b} :=
        (bidWin_le_law (hβ i) u).trans (measureReal_mono fun t (ht : β i t ≤ u) => ht.trans_lt hy2)
      rcases le_or_gt 0 (y - (b + ε)) with h7 | h7
      · exact (mul_le_mul_of_nonneg_right (by linarith) h7).trans h4
      · have : 0 < bidWin (D i) (β i) u + q := by positivity
        nlinarith
    have hU1 : bidWin (D i) (β i) u ≤ 1 := bidWin_le_one (hβ i) u
    have k2 : q * (y - b) ≤ b - u := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := k1 (ε / 2) (by positivity)
      nlinarith
    have k3 : y - u ≤ δ * (1 + 1 / q) := by
      have k4 : y - b ≤ (b - u) / q := by rw [le_div_iff₀ hq]; linarith
      have k5 : (b - u) / q ≤ δ / q := div_le_div_of_nonneg_right (by linarith) hq.le
      have : δ * (1 + 1 / q) = δ + δ / q := by ring
      linarith
    have k6 := firstPriceEq_le hw hβ h hji.symm hyI (b / 2)
    rw [bidProfit_of_nonneg _ _ _ (by positivity), ← hu, bidProfit_of_nonneg _ _ _ g0] at k6
    have k7 : W * (b / 4) ≤ W * (y - b / 2) := by nlinarith
    have k8 : bidWin (D i) (β i) u * (y - u) ≤ y - u := by nlinarith
    linarith
  -- hence bidder `i` can lower the bid `b`
  have hc0 : 0 ≤ b - δ / 2 := by linarith
  have h3 := firstPriceEq_le hw hβ h hji ⟨hx.1.le, hx.2.le⟩ (b - δ / 2)
  rw [bidProfit_of_nonneg _ _ _ hc0, hxb, bidProfit_of_nonneg _ _ _ h0] at h3
  have h4 : bidWin (D j) (β j) b ≤ bidWin (D j) (β j) (b - δ / 2) := by
    have h5 : bidWin (D j) (β j) b = (D j).law.real {t | β j t < b} := by
      unfold bidWin; rw [hzero]; ring
    rw [h5]
    refine le_trans (le_of_eq ?_) (law_real_le_bidWin (show b - 3 / 4 * δ < b - δ / 2 by linarith))
    refine measureReal_congr ?_
    filter_upwards [hSj] with y hy
    refine propext ⟨fun (h6 : β j y < b) => ?_, fun (h6 : β j y ≤ b - 3 / 4 * δ) =>
      show β j y < b by linarith⟩
    by_contra! hn
    exact hgap y hy ⟨by linarith, h6⟩
  nlinarith

/-- **In every equilibrium the bidding strategies are strictly increasing**: the book assumes this
(p. 46), and it follows from optimality alone. -/
theorem firstPriceEq_strictMonoOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    StrictMonoOn (β i) (Set.Ioc 0 (w i)) := by
  have hlaw := (D i).isProbabilityMeasure_law
  intro x hx y hy hxy
  refine lt_of_le_of_ne (firstPriceEq_monotoneOn hw hβ h i hx hy hxy.le) fun he => ?_
  have h1 := firstPriceEq_no_atoms hw hβ h i (β i x)
  rw [measureReal_eq_zero_iff] at h1
  obtain ⟨t, ht, htt⟩ := exists_mem_Ioo_of_ae (hw i) (measure_eq_zero_iff_ae_notMem.1 h1)
    hx.1.le hxy hy.2
  have ht' : t ∈ Set.Ioc 0 (w i) := ⟨hx.1.trans ht.1, ht.2.le.trans hy.2⟩
  exact htt (le_antisymm ((firstPriceEq_monotoneOn hw hβ h i ht' hy ht.2.le).trans_eq he.symm)
    (firstPriceEq_monotoneOn hw hβ h i hx ht' ht.1.le))

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The differential equations of an asymmetric first-price auction

Krishna, *Auction Theory*, §4.3.1 (pp. 46-47): the necessary conditions (4.16), (4.17) and (4.18)
for an equilibrium `(β_1, β_2)` with inverse strategies `φ_i = β_i⁻¹`. The book supposes that the
strategies are increasing and differentiable. Both properties are consequences of optimality:

* `equation_4_16`: the bidders make the same highest bid;
* `firstPriceEq_no_gap`, `firstPriceEq_image`, `firstPriceEq_continuousOn`: there are no gaps in the
  bids, so that the strategies are continuous and every bid in `(0, b̄]` is made by both bidders;
* `equation_4_17`, `equation_4_18`: the distribution functions of the bids and the inverse
  strategies are differentiable on `(0, b̄)` and satisfy the differential equations.

An inverse strategy is any function `φ_i` with `φ_i(β_i(x)) = x` for `x ∈ (0, ω_i]`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- `H(b) = Prob[β(X) ≤ b]`, the distribution function of the bids of a bidder with values from `D`
who follows `β` (Krishna, p. 46). -/
noncomputable def bidDist (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : ℝ := D.law.real {t | β t ≤ b}

/-- The distribution function of the bids is the distribution function of the law of the bids. -/
theorem bidDist_eq_cdf {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) :
    bidDist D β = ProbabilityTheory.cdf (D.law.map β) := by
  have := D.isProbabilityMeasure_law
  funext b
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply_of_aemeasurable hβ measurableSet_Iic]
  rfl

theorem bidDist_mono (D : ValueDist) (β : ℝ → ℝ) : Monotone (bidDist D β) := by
  have := D.isProbabilityMeasure_law
  exact fun a b hab => measureReal_mono fun t (ht : β t ≤ a) => ht.trans hab

/-- A slightly higher bid wins with a slightly higher probability. -/
theorem exists_bidDist_lt {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (d : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ ε, 0 < ε ∧ bidDist D β (d + ε) < bidDist D β d + η := by
  have h1 := (ProbabilityTheory.cdf (D.law.map β)).right_continuous d
  rw [← bidDist_eq_cdf hβ] at h1
  have h2 := h1.tendsto (Iio_mem_nhds (lt_add_of_pos_right (bidDist D β d) hη))
  obtain ⟨u, hu, hus⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h2
  refine ⟨(u - d) / 2, half_pos (sub_pos.2 hu), ?_⟩
  exact hus ⟨by linarith [sub_pos.2 (show d < u from hu)],
    by linarith [sub_pos.2 (show d < u from hu)]⟩

variable {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

theorem ae_mem_Ioo (hw : ∀ i, (D i).ω = (w i : EReal)) (i : Fin 2) :
    ∀ᵐ t ∂(D i).law, t ∈ Set.Ioo 0 (w i) := by
  have := (D i).ae_mem_openSupport
  rwa [hw, openSupport_coe] at this

/-! ### No gaps -/

/-- In equilibrium there are no ties, so that a bid `b` wins against bidder `i` with probability
`H_i(b)`. -/
theorem firstPriceEq_bidWin (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) (b : ℝ) :
    bidWin (D i) (β i) b = bidDist (D i) (β i) b := by
  have h1 := firstPriceEq_no_atoms hw hβ h i b
  rw [bidDist, law_real_le_eq (hβ i), bidWin, h1]
  ring

/-- **p. 46** (Krishna): the expected profit of bidder `i` with value `x` from any bid `b ≥ 0` is
`H_j(b) (x - b)`. -/
theorem firstPriceEq_profit (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (j : Fin 2) (x : ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    bidProfit (D j) (β j) x b = bidDist (D j) (β j) b * (x - b) := by
  rw [bidProfit_of_nonneg _ _ _ hb, firstPriceEq_bidWin hw hβ h]

/-- The equilibrium condition in terms of the distributions of the bids. -/
theorem firstPriceEq_optimal (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) {b : ℝ} (hb : 0 ≤ b) :
    bidDist (D j) (β j) b * (x - b) ≤ bidDist (D j) (β j) (β i x) * (x - β i x) := by
  have h1 := firstPriceEq_le hw hβ h hij ⟨hx.1.le, hx.2⟩ b
  rwa [firstPriceEq_profit hw hβ h _ _ hb,
    firstPriceEq_profit hw hβ h _ _ (firstPriceEq_bounds hw hβ h hij hx).1] at h1

theorem firstPriceEq_bidDist_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (j : Fin 2) {b : ℝ}
    (hb : 0 < b) : 0 < bidDist (D j) (β j) b := by
  rw [← firstPriceEq_bidWin hw hβ h]
  exact firstPriceEq_bidWin_pos hw hβ h j hb

/-- A positive value makes a positive bid. -/
theorem firstPriceEq_bid_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (w i)) : 0 < β i x := by
  have hx2 : x / 2 ∈ Set.Ioc 0 (w i) := ⟨half_pos hx.1, (half_le_self hx.1.le).trans hx.2⟩
  exact (firstPriceEq_bounds hw hβ h (rival_ne i) hx2).1.trans_lt
    (firstPriceEq_strictMonoOn hw hβ h i hx2 hx (half_lt_self hx.1))

/-- `H_i(β_i(x)) = F_i(x)`. -/
theorem firstPriceEq_bidDist_bid (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (w i)) : bidDist (D i) (β i) (β i x) = (D i).F x := by
  rw [(D i).F_eq_measureReal]
  refine measureReal_congr ?_
  filter_upwards [ae_mem_Ioo hw i] with t ht
  exact propext ((firstPriceEq_strictMonoOn hw hβ h i).le_iff_le ⟨ht.1, ht.2.le⟩ hx)

/-- The highest bid of bidder `i` wins against bidder `j` for sure only if it is not higher than
`j`'s highest bid. -/
theorem firstPriceEq_top_le (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2}
    (hij : j ≠ i) : β i (w i) ≤ β j (w j) := by
  have hlaw := (D j).isProbabilityMeasure_law
  by_contra! hn
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  have hwj : w j ∈ Set.Ioc 0 (w j) := ⟨width_pos hw j, le_rfl⟩
  have h0 := firstPriceEq_bid_pos hw hβ h j hwj
  have h1 : ∀ b, β j (w j) ≤ b → bidDist (D j) (β j) b = 1 := fun b hb => by
    rw [← probReal_univ (μ := (D j).law)]
    refine measureReal_congr ?_
    filter_upwards [ae_mem_Ioo hw j] with t ht
    exact propext ⟨fun _ => trivial, fun _ => ((firstPriceEq_monotoneOn hw hβ h j)
      ⟨ht.1, ht.2.le⟩ hwj ht.2.le).trans hb⟩
  have h2 := firstPriceEq_optimal hw hβ h hij hwi h0.le
  rw [h1 _ le_rfl, h1 _ hn.le] at h2
  linarith

/-- **(4.16)** (Krishna, p. 46): both bidders make the same highest bid,
`b̄ = β_1(ω_1) = β_2(ω_2)`. -/
theorem equation_4_16 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i j : Fin 2) :
    β i (w i) = β j (w j) := by
  by_cases hij : j = i
  · rw [hij]
  · exact le_antisymm (firstPriceEq_top_le hw hβ h hij) (firstPriceEq_top_le hw hβ h (Ne.symm hij))

/-- If nobody bids between `a` and `d`, the bids in `(a, d]` win with the same probability. -/
theorem firstPriceEq_const_of_gap (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i : Fin 2} {a d : ℝ}
    (hgap : ∀ x ∈ Set.Ioc 0 (w i), ¬ (a < β i x ∧ β i x < d)) {u v : ℝ} (hu : a < u)
    (hv : v ≤ d) (huv : u < v) : bidDist (D i) (β i) v = bidDist (D i) (β i) u := by
  rw [← firstPriceEq_bidWin hw hβ h i v, bidWin, firstPriceEq_no_atoms hw hβ h i v, mul_zero,
    add_zero]
  refine measureReal_congr ?_
  filter_upwards [ae_mem_Ioo hw i] with t ht
  refine propext ⟨fun (h1 : β i t < v) => ?_, fun (h1 : β i t ≤ u) => h1.trans_lt huv⟩
  by_contra! hn
  have h2 : u < β i t := by simpa using hn
  exact hgap t ⟨ht.1, ht.2.le⟩ ⟨hu.trans h2, h1.trans_le hv⟩

/-- If one bidder never bids in `(a, d)`, the other never bids in `(a, d]`. -/
theorem firstPriceEq_gap_rival (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) {i j : Fin 2} (hij : j ≠ i)
    {a d : ℝ} (ha : 0 < a) (hgap : ∀ x ∈ Set.Ioc 0 (w i), ¬ (a < β i x ∧ β i x < d)) :
    ∀ y ∈ Set.Ioc 0 (w j), ¬ (a < β j y ∧ β j y ≤ d) := by
  rintro y hy ⟨h1, h2⟩
  have h3 := firstPriceEq_optimal hw hβ h hij.symm hy (b := (a + β j y) / 2) (by linarith)
  rw [firstPriceEq_const_of_gap hw hβ h hgap (u := (a + β j y) / 2) (by linarith) h2
    (by linarith)] at h3
  have h4 := firstPriceEq_bidDist_pos hw hβ h i (b := (a + β j y) / 2) (by linarith)
  nlinarith

/-- **There are no gaps in the equilibrium bids**: below the highest bid each interval contains
bids of both bidders. -/
theorem firstPriceEq_no_gap (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β i (w i)) :
    ∃ x ∈ Set.Ioc 0 (w i), a < β i x ∧ β i x < b := by
  by_contra! hn
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  have hji := rival_ne i
  set j := rival i
  set c := (a + b) / 2 with hc
  have hc0 : 0 < c := by linarith
  have hcb : c < b := by linarith
  set S : Set ℝ := {d | b ≤ d ∧ ∀ x ∈ Set.Ioc 0 (w i), ¬ (c < β i x ∧ β i x < d)} with hS
  have hbS : b ∈ S := ⟨le_rfl, fun x hx hh => absurd (hn x hx (by linarith [hh.1]))
    (not_le.2 hh.2)⟩
  have hbdd : BddAbove S := ⟨β i (w i), fun d hd => by
    by_contra! hlt
    exact hd.2 _ hwi ⟨hcb.trans_le hb, hlt⟩⟩
  set d := sSup S with hd
  have hbd : b ≤ d := le_csSup hbdd hbS
  have hgap : ∀ x ∈ Set.Ioc 0 (w i), ¬ (c < β i x ∧ β i x < d) := by
    rintro x hx ⟨h1, h2⟩
    obtain ⟨e, he, hxe⟩ := exists_lt_of_lt_csSup ⟨b, hbS⟩ h2
    exact he.2 x hx ⟨h1, hxe⟩
  have hgapj := firstPriceEq_gap_rival hw hβ h hji hc0 hgap
  have hgapi := firstPriceEq_gap_rival hw hβ h hji.symm hc0
    fun y hy hh => hgapj y hy ⟨hh.1, hh.2.le⟩
  set m := (c + d) / 2 with hm
  have hW := firstPriceEq_bidDist_pos hw hβ h j (b := m) (by linarith)
  have hWd : bidDist (D j) (β j) d = bidDist (D j) (β j) m :=
    firstPriceEq_const_of_gap hw hβ h (fun y hy hh => hgapj y hy ⟨hh.1, hh.2.le⟩)
      (by linarith) le_rfl (by linarith)
  have hwpos := width_pos hw i
  obtain ⟨ε, hε, hεd⟩ := exists_bidDist_lt (hβ j) d
    (show 0 < bidDist (D j) (β j) m * (d - m) / w i from
      div_pos (mul_pos hW (by linarith)) hwpos)
  obtain ⟨x, hx, hx1, hx2⟩ : ∃ x ∈ Set.Ioc 0 (w i), c < β i x ∧ β i x < d + ε := by
    by_contra! hcon
    have : d + ε ∈ S := ⟨by linarith, fun x hx hh => absurd (hcon x hx hh.1) (not_le.2 hh.2)⟩
    linarith [le_csSup hbdd this]
  have hx3 : d < β i x := by
    by_contra! hle
    exact hgapi x hx ⟨hx1, hle⟩
  have h1 := firstPriceEq_optimal hw hβ h hji hx (b := m) (by linarith)
  have h2 := (bidDist_mono (D j) (β j) hx2.le).trans_lt hεd
  rw [hWd] at h2
  have h3 := (firstPriceEq_bounds hw hβ h hji hx).2.1
  have h4 : bidDist (D j) (β j) m * (d - m) / w i * (x - β i x) ≤
      bidDist (D j) (β j) m * (d - m) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hwpos]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (mul_nonneg hW.le (by linarith))
  nlinarith

/-- Every bid in `(0, b̄]` is made by each of the bidders at some value. -/
theorem firstPriceEq_surj (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : ∃ x ∈ Set.Ioc 0 (w i), β i x = b := by
  have hmono := firstPriceEq_strictMonoOn hw hβ h i
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  set S : Set ℝ := {x | x ∈ Set.Ioc 0 (w i) ∧ β i x ≤ b} with hS
  have h0 : min b (w i) ∈ S := by
    have : min b (w i) ∈ Set.Ioc 0 (w i) := ⟨lt_min hb.1 hwi.1, min_le_right _ _⟩
    exact ⟨this, (firstPriceEq_bounds hw hβ h (rival_ne i) this).2.1.le.trans (min_le_left _ _)⟩
  have hbdd : BddAbove S := ⟨w i, fun x hx => hx.1.2⟩
  have hx0 : sSup S ∈ Set.Ioc 0 (w i) :=
    ⟨(lt_min hb.1 hwi.1).trans_le (le_csSup hbdd h0), csSup_le ⟨_, h0⟩ fun x hx => hx.1.2⟩
  refine ⟨sSup S, hx0, ?_⟩
  rcases lt_trichotomy (β i (sSup S)) b with hlt | heq | hgt
  · obtain ⟨x, hx, h1, h2⟩ := firstPriceEq_no_gap hw hβ h i
      (firstPriceEq_bid_pos hw hβ h i hx0).le hlt hb.2
    exact absurd (le_csSup hbdd (show x ∈ S from ⟨hx, h2.le⟩))
      (not_le.2 ((hmono.lt_iff_lt hx0 hx).1 h1))
  · exact heq
  · obtain ⟨x, hx, h1, h2⟩ := firstPriceEq_no_gap hw hβ h i hb.1.le hgt
      (hmono.monotoneOn hx0 hwi hx0.2)
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨_, h0⟩ ((hmono.lt_iff_lt hx hx0).1 h2)
    exact absurd (hmono hx hy.1 hxy) (not_lt.2 (hy.2.trans h1.le))

/-- The equilibrium bids of the positive values are exactly the bids in `(0, b̄]`. -/
theorem firstPriceEq_image (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    β i '' Set.Ioc 0 (w i) = Set.Ioc 0 (β i (w i)) := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨firstPriceEq_bid_pos hw hβ h i hx, firstPriceEq_monotoneOn hw hβ h i hx
      ⟨width_pos hw i, le_rfl⟩ hx.2⟩
  · intro hb
    obtain ⟨x, hx, hxb⟩ := firstPriceEq_surj hw hβ h i hb
    exact ⟨x, hx, hxb⟩

/-- An increasing function that maps `(0, a]` onto `(0, c]` is continuous on `(0, a]`. -/
theorem continuousOn_of_image_Ioc {g : ℝ → ℝ} {a c : ℝ} (hg : StrictMonoOn g (Set.Ioc 0 a))
    (him : g '' Set.Ioc 0 a = Set.Ioc 0 c) : ContinuousOn g (Set.Ioc 0 a) := by
  intro x hx
  have hgx : g x ∈ Set.Ioc 0 c := him ▸ ⟨x, hx, rfl⟩
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro u hu
    obtain ⟨y, hy, hyu⟩ : max u (g x / 2) ∈ g '' Set.Ioc 0 a := by
      rw [him]
      exact ⟨lt_max_of_lt_right (half_pos hgx.1),
        max_le (hu.le.trans hgx.2) ((half_le_self hgx.1.le).trans hgx.2)⟩
    have hyx : y < x := (hg.lt_iff_lt hy hx).1 (hyu ▸ max_lt hu (half_lt_self hgx.1))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hyx)]
      with t ht hyt
    exact (le_max_left u (g x / 2)).trans_lt (hyu ▸ hg hy ht hyt)
  · intro u hu
    rcases le_or_gt u c with huc | huc
    · obtain ⟨y, hy, hyu⟩ : u ∈ g '' Set.Ioc 0 a := by
        rw [him]; exact ⟨hgx.1.trans hu, huc⟩
      have hxy : x < y := (hg.lt_iff_lt hx hy).1 (hyu ▸ hu)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy)]
        with t ht hyt
      exact hyu ▸ hg ht hy hyt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : g t ∈ Set.Ioc 0 c := him ▸ ⟨t, ht, rfl⟩
      exact this.2.trans_lt huc

/-- **The equilibrium strategies are continuous** at every positive value. (At the value `0` a
bidder can stay out; the bids of low values tend to `0` because they are below the values.) -/
theorem firstPriceEq_continuousOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2) :
    ContinuousOn (β i) (Set.Ioc 0 (w i)) :=
  continuousOn_of_image_Ioc (firstPriceEq_strictMonoOn hw hβ h i) (firstPriceEq_image hw hβ h i)

/-- If the bidders only make nonnegative bids, then `β_i(0) = 0`, as the book has it (p. 46), and
the strategies are continuous and strictly increasing on all of `[0, ω_i]`. -/
theorem firstPriceEq_closed (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (i : Fin 2)
    (h0 : 0 ≤ β i 0) :
    β i 0 = 0 ∧ StrictMonoOn (β i) (Set.Icc 0 (w i)) ∧ ContinuousOn (β i) (Set.Icc 0 (w i)) := by
  have hz : β i 0 = 0 := le_antisymm (firstPriceEq_zero hw hβ h i) h0
  refine ⟨hz, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [← h1, hz]
      exact firstPriceEq_bid_pos hw hβ h i ⟨h1 ▸ hxy, hy.2⟩
    · exact firstPriceEq_strictMonoOn hw hβ h i ⟨h1, hx.2⟩ ⟨h1.trans hxy, hy.2⟩ hxy
  · intro x hx
    rcases hx.1.eq_or_lt with h1 | h1
    · subst h1
      rw [ContinuousWithinAt, hz]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases ht.1.eq_or_lt with h2 | h2
        · rw [← h2, hz]
        · exact (firstPriceEq_bid_pos hw hβ h i ⟨h2, ht.2⟩).le
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases ht.1.eq_or_lt with h2 | h2
        · rw [← h2, hz]; rfl
        · exact (firstPriceEq_bounds hw hβ h (rival_ne i) ⟨h2, ht.2⟩).2.1.le
    · refine (firstPriceEq_continuousOn hw hβ h i x ⟨h1, hx.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)]
        with t ht h2
      exact ⟨h2, ht.2⟩

/-! ### The inverse strategies -/

/-- Inverse strategies exist. -/
theorem firstPriceEq_exists_inverse (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) :
    ∃ φ : Fin 2 → ℝ → ℝ, ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x :=
  ⟨fun i => Function.invFunOn (β i) (Set.Ioc 0 (w i)), fun i _ hx =>
    (firstPriceEq_strictMonoOn hw hβ h i).injOn.leftInvOn_invFunOn hx⟩

variable {φ : Fin 2 → ℝ → ℝ}

theorem firstPriceEq_inverse_mem (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : φ i b ∈ Set.Ioc 0 (w i) ∧ β i (φ i b) = b := by
  obtain ⟨x, hx, rfl⟩ := firstPriceEq_surj hw hβ h i hb
  rw [hφ i x hx]
  exact ⟨hx, rfl⟩

theorem firstPriceEq_inverse_strictMonoOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    StrictMonoOn (φ i) (Set.Ioc 0 (β i (w i))) := by
  intro b hb c hc hbc
  obtain ⟨h1, h2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb
  obtain ⟨h3, h4⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hc
  exact ((firstPriceEq_strictMonoOn hw hβ h i).lt_iff_lt h1 h3).1 (by rwa [h2, h4])

theorem firstPriceEq_inverse_top (hw : ∀ i, (D i).ω = (w i : EReal))
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) : φ i (β i (w i)) = w i :=
  hφ i _ ⟨width_pos hw i, le_rfl⟩

theorem firstPriceEq_inverse_continuousOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    ContinuousOn (φ i) (Set.Ioc 0 (β i (w i))) := by
  refine continuousOn_of_image_Ioc (c := w i)
    (firstPriceEq_inverse_strictMonoOn hw hβ h hφ i) ?_
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (firstPriceEq_inverse_mem hw hβ h hφ i hb).1
  · intro hx
    refine ⟨β i x, ?_, hφ i x hx⟩
    rw [← firstPriceEq_image hw hβ h i]
    exact ⟨x, hx, rfl⟩

/-- The bidder who bids `b` has a value above `b`. -/
theorem firstPriceEq_lt_inverse (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : b < φ i b := by
  obtain ⟨h1, h2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb
  have := (firstPriceEq_bounds hw hβ h (rival_ne i) h1).2.1
  rwa [h2] at this

/-- `φ_i(b) → 0` as `b → 0`. -/
theorem firstPriceEq_inverse_tendsto_zero (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    Tendsto (φ i) (𝓝[>] 0) (𝓝 0) := by
  have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
  rw [tendsto_order]
  constructor
  · intro u hu
    filter_upwards [Ioc_mem_nhdsGT (firstPriceEq_bid_pos hw hβ h i hwi)] with b hb
    exact hu.trans (firstPriceEq_inverse_mem hw hβ h hφ i hb).1.1
  · intro u hu
    have hm : min u (w i) ∈ Set.Ioc 0 (w i) := ⟨lt_min hu hwi.1, min_le_right _ _⟩
    have hm0 := firstPriceEq_bid_pos hw hβ h i hm
    have hmt : β i (min u (w i)) ≤ β i (w i) := firstPriceEq_monotoneOn hw hβ h i hm hwi hm.2
    filter_upwards [Ioo_mem_nhdsGT hm0] with b hb
    have := firstPriceEq_inverse_strictMonoOn hw hβ h hφ i ⟨hb.1, hb.2.le.trans hmt⟩ ⟨hm0, hmt⟩ hb.2
    rw [hφ i _ hm] at this
    exact this.trans_le (min_le_left _ _)

/-- **p. 46** (Krishna): `H_i(b) = F_i(φ_i(b))` is the distribution function of bidder `i`'s
bids. -/
theorem firstPriceEq_bidDist_eq (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : bidDist (D i) (β i) b = (D i).F (φ i b) := by
  obtain ⟨h1, h2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb
  rw [← firstPriceEq_bidDist_bid hw hβ h i h1, h2]

/-! ### The differential equations -/

/-- The slope of a function that lies between two quantities with the same limit. -/
theorem hasDerivAt_of_slope_mem {H A B : ℝ → ℝ} {b L : ℝ} (hA : Tendsto A (𝓝[≠] b) (𝓝 L))
    (hB : Tendsto B (𝓝[≠] b) (𝓝 L))
    (h : ∀ᶠ c in 𝓝[≠] b, min (A c) (B c) ≤ slope H b c ∧ slope H b c ≤ max (A c) (B c)) :
    HasDerivAt H L b := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := hA.min hB
  have h2 := hA.max hB
  rw [min_self] at h1
  rw [max_self] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (h.mono fun _ hc => hc.1)
    (h.mono fun _ hc => hc.2)

/-- The distribution function of the bids of bidder `j` is differentiable on `(0, b̄)`. -/
theorem firstPriceEq_bidDist_hasDerivAt (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (bidDist (D j) (β j)) (bidDist (D j) (β j) b / (φ i b - b)) b := by
  set H := bidDist (D j) (β j) with hH
  have hb' : b ∈ Set.Ioc 0 (β i (w i)) := ⟨hb.1, hb.2.le⟩
  have hgt := firstPriceEq_lt_inverse hw hβ h hφ i hb'
  have hφc : ContinuousAt (φ i) b := (firstPriceEq_inverse_continuousOn hw hβ h hφ i).continuousAt
    (Ioc_mem_nhds hb.1 hb.2)
  have hid : Tendsto (fun c : ℝ => c) (𝓝[≠] b) (𝓝 b) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hφt : Tendsto (φ i) (𝓝[≠] b) (𝓝 (φ i b)) := tendsto_nhdsWithin_of_tendsto_nhds hφc
  have hne : φ i b - b ≠ 0 := (sub_pos.2 hgt).ne'
  have hAlim : Tendsto (fun c => φ i b - c) (𝓝[≠] b) (𝓝 (φ i b - b)) :=
    tendsto_const_nhds.sub hid
  have hBlim : Tendsto (fun c => φ i c - c) (𝓝[≠] b) (𝓝 (φ i b - b)) := hφt.sub hid
  refine hasDerivAt_of_slope_mem (A := fun c => H b / (φ i b - c))
    (B := fun c => H b / (φ i c - c)) (tendsto_const_nhds.div hAlim hne)
    (tendsto_const_nhds.div hBlim hne) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hb.1 hb.2),
    hAlim.eventually (lt_mem_nhds (sub_pos.2 hgt)), hBlim.eventually (lt_mem_nhds (sub_pos.2 hgt))]
    with c hcb hc hA hB
  have hc' : c ∈ Set.Ioc 0 (β i (w i)) := ⟨hc.1, hc.2.le⟩
  obtain ⟨m1, e1⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hb'
  obtain ⟨m2, e2⟩ := firstPriceEq_inverse_mem hw hβ h hφ i hc'
  have k1 := firstPriceEq_optimal hw hβ h hij m1 hc.1.le
  have k2 := firstPriceEq_optimal hw hβ h hij m2 hb.1.le
  rw [e1, ← hH] at k1
  rw [e2, ← hH] at k2
  have j1 : (H c - H b) * (φ i b - c) ≤ H b * (c - b) := by linarith
  have j2 : H b * (c - b) ≤ (H c - H b) * (φ i c - c) := by linarith
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show c ≠ b from hcb) with hlt | hlt
  · have hneg : c - b < 0 := sub_neg.2 hlt
    constructor
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff_of_neg hneg, div_mul_eq_mul_div, le_div_iff₀ hA]
      exact j1
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff_of_neg hneg, div_mul_eq_mul_div, div_le_iff₀ hB]
      exact j2
  · have hpos : 0 < c - b := sub_pos.2 hlt
    constructor
    · refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ hpos, div_mul_eq_mul_div, div_le_iff₀ hB]
      exact j2
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff₀ hpos, div_mul_eq_mul_div, le_div_iff₀ hA]
      exact j1

/-- **(4.17)** (Krishna, p. 46). For `0 < b < b̄` the distribution `H_j = F_j ∘ φ_j` of bidder `j`'s
bids has a derivative `h_j(b)`, and

`h_j(b) (φ_i(b) - b) = H_j(b)`.

Neither monotonicity nor differentiability of the strategies has to be assumed. -/
theorem equation_4_17 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    ∃ hj, HasDerivAt (fun c => (D j).F (φ j c)) hj b ∧
      hj * (φ i b - b) = (D j).F (φ j b) := by
  have htop := equation_4_16 hw hβ h i j
  have hgt := firstPriceEq_lt_inverse hw hβ h hφ i ⟨hb.1, hb.2.le⟩
  have h1 := firstPriceEq_bidDist_hasDerivAt hw hβ h hφ hij hb
  have h2 : bidDist (D j) (β j) =ᶠ[𝓝 b] fun c => (D j).F (φ j c) := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with c hc
    exact firstPriceEq_bidDist_eq hw hβ h hφ j ⟨hc.1, htop ▸ hc.2.le⟩
  refine ⟨_, h1.congr_of_eventuallyEq h2.symm, ?_⟩
  rw [div_mul_cancel₀ _ (sub_pos.2 hgt).ne', h2.eq_of_nhds]

/-- **(4.18)** (Krishna, p. 47). For `0 < b < b̄` the inverse strategies are differentiable and

`φ_j'(b) = F_j(φ_j(b)) / f_j(φ_j(b)) · 1 / (φ_i(b) - b)`. -/
theorem equation_4_18 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (φ j) ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b := by
  have htop := equation_4_16 hw hβ h i j
  have hbj : ∀ c ∈ Set.Ioo 0 (β i (w i)), φ j c ∈ openSupport (D j).ω := fun c hc => by
    have hc' : c ∈ Set.Ioc 0 (β j (w j)) := ⟨hc.1, htop ▸ hc.2.le⟩
    have h1 := (firstPriceEq_inverse_mem hw hβ h hφ j hc').1
    rw [hw, openSupport_coe]
    refine ⟨h1.1, ?_⟩
    have := firstPriceEq_inverse_strictMonoOn hw hβ h hφ j hc'
      ⟨hc'.1.trans_le hc'.2, le_rfl⟩ (htop ▸ hc.2)
    rwa [firstPriceEq_inverse_top hw hφ] at this
  have h1 := firstPriceEq_bidDist_hasDerivAt hw hβ h hφ hij hb
  have hHb : ∀ c ∈ Set.Ioo 0 (β i (w i)), bidDist (D j) (β j) c = (D j).F (φ j c) := fun c hc =>
    firstPriceEq_bidDist_eq hw hβ h hφ j ⟨hc.1, htop ▸ hc.2.le⟩
  have hq := (D j).hasDerivAt_quantile ((D j).F_mem_Ioo (hbj b hb))
  rw [← hHb b hb] at hq
  have h2 := hq.comp b h1
  have h3 : φ j =ᶠ[𝓝 b] (D j).quantile ∘ bidDist (D j) (β j) := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2] with c hc
    rw [Function.comp_apply, hHb c hc, (D j).quantile_F (hbj c hc)]
  refine (h2.congr_of_eventuallyEq h3).congr_deriv ?_
  rw [hHb b hb, (D j).quantile_F (hbj b hb)]
  ring

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Weakness leads to aggression

Krishna, *Auction Theory*, §4.3.1 (pp. 47-49). Bidder `0` of the formalisation is the book's bidder
1, the strong one, and bidder `1` is the book's bidder 2, the weak one. The assumption (4.19) is
`ω_2 ≤ ω_1` and `f_1/F_1 > f_2/F_2` on `(0, ω_2)`.

* `proposition_4_4`: in every equilibrium of the first-price auction the weak bidder bids more than
  the strong one at every value in `(0, ω_2)`.
* `claim_4_3_b`, `claim_4_3_b_dominance`: nevertheless the bids of the strong bidder dominate those
  of the weak one in terms of the reverse hazard rate, and hence stochastically.
* `equation_4_19_dominance`, `equation_4_19_power`: (4.19) implies stochastic dominance, and it
  holds for `F_1 = F_2^θ` with `θ > 1`.
* `claim_4_3_c`, `claim_4_3_c_strict`: a bidder who faces a distribution of competing bids that is
  higher in terms of the reverse hazard rate, or has a higher value, bids at least as much.

The equilibrium is any pair of measurable strategies that are optimal at all values; monotonicity,
continuity and differentiability are not assumed. The book's argument that two strategies which
cross at most once must be ordered near the highest value is made precise by comparing
`log H_1 - log H_2` on the whole interval between a supposed violation and `b̄`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Condition (4.19) -/

/-- **(4.19)** (Krishna, p. 47): `F_1` dominates `F_2` strictly in terms of the reverse hazard rate.
The supports are `[0, w₁]` and `[0, w₂]` with `w₂ ≤ w₁`. -/
def StrictlyReverseHazardDominates (E₁ E₂ : ValueDist) (w₁ w₂ : ℝ) : Prop :=
  w₂ ≤ w₁ ∧ ∀ x ∈ Set.Ioo 0 w₂, E₂.f x / E₂.F x < E₁.f x / E₁.F x

/-- With a common support, (4.19) is a strict form of the order of Appendix B. -/
theorem StrictlyReverseHazardDominates.reverseHazardRateDominates {E₁ E₂ : ValueDist} {w₁ : ℝ}
    (h1 : E₁.ω = (w₁ : EReal)) (h : StrictlyReverseHazardDominates E₁ E₂ w₁ w₁) :
    E₁.ReverseHazardRateDominates E₂ := fun x hx =>
  (h.2 x (by rwa [h1, openSupport_coe] at hx)).le

/-- **p. 47** (Krishna; Appendix B): (4.19) implies that `F_1` stochastically dominates `F_2`, and
in fact strictly at all `x ∈ (0, ω_2)`. The supports can be different. -/
theorem equation_4_19_dominance {E₁ E₂ : ValueDist} {w₁ w₂ : ℝ} (h1 : E₁.ω = (w₁ : EReal))
    (h2 : E₂.ω = (w₂ : EReal)) (h : StrictlyReverseHazardDominates E₁ E₂ w₁ w₂) :
    (∀ x ∈ Set.Ioo 0 w₂, E₁.F x < E₂.F x) ∧ E₁.FirstOrderDominates E₂ := by
  have hlt : ∀ x ∈ Set.Ioo 0 w₂, E₁.F x < E₂.F x := by
    intro x hx
    have hpos : ∀ t ∈ Set.Icc x w₂, 0 < t := fun t ht => hx.1.trans_le ht.1
    have hmono : StrictMonoOn (fun t => Real.log (E₁.F t) - Real.log (E₂.F t)) (Set.Icc x w₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun t ht => ?_
      · exact ((E₁.F_continuous.continuousOn).log fun t ht => (E₁.F_pos (hpos t ht)).ne').sub
          ((E₂.F_continuous.continuousOn).log fun t ht => (E₂.F_pos (hpos t ht)).ne')
      · rw [interior_Icc] at ht
        have ht0 : 0 < t := hx.1.trans ht.1
        have k1 := E₁.hasDerivAt_log_F (x := t) (by
          rw [h1, openSupport_coe]; exact ⟨ht0, ht.2.trans_le h.1⟩)
        have k2 := E₂.hasDerivAt_log_F (x := t) (by
          rw [h2, openSupport_coe]; exact ⟨ht0, ht.2⟩)
        rw [HasDerivAt.deriv (f := fun t => Real.log (E₁.F t) - Real.log (E₂.F t)) (k1.sub k2),
          sub_pos]
        exact h.2 t ⟨ht0, ht.2⟩
    have h3 := hmono ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2
    have h4 : E₂.F w₂ = 1 := E₂.F_eq_one (by rw [h2])
    have h5 : Real.log (E₁.F w₂) ≤ 0 :=
      Real.log_nonpos (E₁.F_nonneg _) (E₁.F_le_one _)
    simp only [h4, Real.log_one, sub_zero] at h3
    exact (Real.log_lt_log_iff (E₁.F_pos hx.1) (E₂.F_pos hx.1)).1 (by linarith)
  refine ⟨hlt, fun x => ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · rw [E₁.F_eq_zero hx, E₂.F_eq_zero hx]
  · rcases lt_or_ge x w₂ with hx2 | hx2
    · exact (hlt x ⟨hx, hx2⟩).le
    · rw [E₂.F_eq_one (by rw [h2]; exact_mod_cast hx2)]
      exact E₁.F_le_one x

/-- **p. 47** (Krishna): distributions with `F_1 = F_2^θ`, `θ > 1`, satisfy (4.19). -/
theorem equation_4_19_power {E₁ E₂ : ValueDist} {w₁ θ : ℝ} (h1 : E₁.ω = (w₁ : EReal))
    (h2 : E₂.ω = (w₁ : EReal)) (hθ : 1 < θ) (h : ∀ x ∈ Set.Ioo 0 w₁, E₁.F x = E₂.F x ^ θ) :
    StrictlyReverseHazardDominates E₁ E₂ w₁ w₁ := by
  refine ⟨le_rfl, fun x hx => ?_⟩
  have hx1 : x ∈ openSupport E₁.ω := by rw [h1, openSupport_coe]; exact hx
  have hx2 : x ∈ openSupport E₂.ω := by rw [h2, openSupport_coe]; exact hx
  have k1 := E₁.hasDerivAt_log_F hx1
  have k2 := (E₂.hasDerivAt_log_F hx2).const_mul θ
  have k3 : (fun t => Real.log (E₁.F t)) =ᶠ[𝓝 x] fun t => θ * Real.log (E₂.F t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [h t ht, Real.log_rpow (E₂.F_pos ht.1)]
  have k4 : E₁.reverseHazardRate x = θ * E₂.reverseHazardRate x :=
    k1.unique (k2.congr_of_eventuallyEq k3)
  have k5 := E₂.reverseHazardRate_pos hx2
  change E₂.reverseHazardRate x < E₁.reverseHazardRate x
  rw [k4]
  nlinarith

/-! ### Comparing the two bidders -/

variable {D : Fin 2 → ValueDist} {β φ : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

theorem aggression_F_pos (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (β i (w i))) : 0 < (D i).F (φ i b) :=
  (D i).F_pos (firstPriceEq_inverse_mem hw hβ h hφ i hb).1.1

/-- The logarithm of the ratio of the two distributions of bids. -/
theorem aggression_log_ratio (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) :
    ContinuousOn (fun b => Real.log ((D i).F (φ i b)) - Real.log ((D j).F (φ j b)))
        (Set.Ioc 0 (β i (w i))) ∧
      Real.log ((D i).F (φ i (β i (w i)))) - Real.log ((D j).F (φ j (β i (w i)))) = 0 ∧
      ∀ b ∈ Set.Ioo 0 (β i (w i)),
        HasDerivAt (fun b => Real.log ((D i).F (φ i b)) - Real.log ((D j).F (φ j b)))
          (1 / (φ j b - b) - 1 / (φ i b - b)) b := by
  have htop := equation_4_16 hw hβ h i j
  have hc : ∀ k, β k (w k) = β i (w i) → ContinuousOn (fun b => Real.log ((D k).F (φ k b)))
      (Set.Ioc 0 (β i (w i))) := fun k hk => by
    rw [← hk]
    exact ((D k).F_continuous.comp_continuousOn
      (firstPriceEq_inverse_continuousOn hw hβ h hφ k)).log
      fun b hb => (aggression_F_pos hw hβ h hφ k hb).ne'
  have hd : ∀ k l, l ≠ k → β k (w k) = β i (w i) → ∀ b ∈ Set.Ioo 0 (β i (w i)),
      HasDerivAt (fun b => Real.log ((D k).F (φ k b))) (1 / (φ l b - b)) b := by
    intro k l hkl hk b hb
    have hl := equation_4_16 hw hβ h l k
    have hbl : b ∈ Set.Ioo 0 (β l (w l)) := by rw [hl, hk]; exact hb
    obtain ⟨hj, k1, k2⟩ := equation_4_17 hw hβ h hφ hkl.symm hbl
    have k3 := aggression_F_pos hw hβ h hφ k (b := b) ⟨hb.1, hk ▸ hb.2.le⟩
    have k4 := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ l ⟨hbl.1, hbl.2.le⟩)
    refine (k1.log k3.ne').congr_deriv ?_
    rw [← k2]
    have k5 : hj ≠ 0 := fun h0 => by rw [h0, zero_mul] at k2; exact k3.ne k2
    field_simp
  refine ⟨(hc i rfl).sub (hc j htop.symm), ?_, fun b hb =>
    (hd i j hij rfl b hb).sub (hd j i hij.symm htop.symm b hb)⟩
  rw [firstPriceEq_inverse_top hw hφ i, htop, firstPriceEq_inverse_top hw hφ j,
    (D i).F_eq_one (by rw [hw]), (D j).F_eq_one (by rw [hw]), sub_self]

/-- If `φ_i < φ_j` on an interval `(c, d)` with `d ≤ b̄`, then `log H_i - log H_j` is strictly
decreasing there: the bidder who needs the lower value to bid `b` faces the bids that grow
faster. -/
theorem aggression_strictAntiOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {i j : Fin 2} (hij : j ≠ i) {c d : ℝ}
    (hc : 0 < c) (hd : d ≤ β i (w i)) (hlt : ∀ b ∈ Set.Ioo c d, φ i b < φ j b) :
    StrictAntiOn (fun b => Real.log ((D i).F (φ i b)) - Real.log ((D j).F (φ j b)))
      (Set.Icc c d) := by
  obtain ⟨h1, -, h3⟩ := aggression_log_ratio hw hβ h hφ hij
  have hsub : Set.Icc c d ⊆ Set.Ioc 0 (β i (w i)) := fun b hb =>
    ⟨hc.trans_le hb.1, hb.2.trans hd⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc c d) (h1.mono hsub) fun b hb => ?_
  rw [interior_Icc] at hb
  have hb' : b ∈ Set.Ioo 0 (β i (w i)) := ⟨hc.trans hb.1, hb.2.trans_le hd⟩
  rw [(h3 b hb').deriv, sub_neg]
  exact one_div_lt_one_div_of_lt
    (sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ i ⟨hb'.1, hb'.2.le⟩))
    (sub_lt_sub_right (hlt b hb) b)

/-- A continuous function on `[c, d)` that is nonnegative at `c` and increasing wherever it vanishes
is positive on `(c, d)`. -/
theorem pos_of_deriv_pos_at_zeros {g : ℝ → ℝ} {c d : ℝ} (hc : ContinuousOn g (Set.Ico c d))
    (hd : ∀ b ∈ Set.Ico c d, g b = 0 → ∃ g', 0 < g' ∧ HasDerivAt g g' b) (h0 : 0 ≤ g c) :
    ∀ t ∈ Set.Ioo c d, 0 < g t := by
  -- after a zero the function is positive, before a zero it is negative
  have hloc : ∀ b ∈ Set.Ico c d, g b = 0 →
      (∀ᶠ t in 𝓝[>] b, 0 < g t) ∧ ∀ᶠ t in 𝓝[<] b, g t < 0 := by
    intro b hb hgb
    obtain ⟨g', hg', hder⟩ := hd b hb hgb
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hg')
    constructor
    · filter_upwards [h1.filter_mono (nhdsWithin_mono b fun t (ht : b < t) => ht.ne'),
        self_mem_nhdsWithin] with t ht (hbt : b < t)
      rw [slope_def_field, hgb, sub_zero] at ht
      exact (div_pos_iff_of_pos_right (sub_pos.2 hbt)).1 ht
    · filter_upwards [h1.filter_mono (nhdsWithin_mono b fun t (ht : t < b) => ht.ne),
        self_mem_nhdsWithin] with t ht (hbt : t < b)
      rw [slope_def_field, hgb, sub_zero] at ht
      by_contra! hn
      exact absurd ht (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hn (sub_neg.2 hbt).le))
  -- it is never negative
  have hnn : ∀ t ∈ Set.Ioo c d, 0 ≤ g t := by
    intro t ht
    by_contra! hneg
    set S : Set ℝ := {u | u ∈ Set.Icc c t ∧ 0 ≤ g u} with hS
    have hcS : c ∈ S := ⟨⟨le_rfl, ht.1.le⟩, h0⟩
    have hsub : Set.Icc c t ⊆ Set.Ico c d := fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
    have hclosed : IsClosed S := by
      exact (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := (0 : ℝ)))
    have hbdd : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
    have hs := hclosed.csSup_mem ⟨c, hcS⟩ hbdd
    set s := sSup S
    have hst : s < t := lt_of_le_of_ne hs.1.2 fun e => by
      rw [e] at hs; exact absurd hs.2 (not_le.2 hneg)
    have hafter : ∀ u ∈ Set.Ioc s t, g u < 0 := fun u hu => by
      by_contra! hn
      exact absurd (le_csSup hbdd (show u ∈ S from ⟨⟨hs.1.1.trans hu.1.le, hu.2⟩, hn⟩))
        (not_le.2 hu.1)
    have hsI : s ∈ Set.Ico c d := hsub hs.1
    have hgs : g s = 0 := by
      refine le_antisymm ?_ hs.2
      have hcs : Tendsto g (𝓝[Set.Ioc s t] s) (𝓝 (g s)) :=
        (hc s hsI).mono_left (nhdsWithin_mono s fun u hu =>
          ⟨hs.1.1.trans hu.1.le, hu.2.trans_lt ht.2⟩)
      rw [nhdsWithin_Ioc_eq_nhdsGT hst] at hcs
      exact le_of_tendsto hcs (by
        filter_upwards [Ioc_mem_nhdsGT hst] with u hu using (hafter u hu).le)
    obtain ⟨u, hu1, hu2⟩ := ((hloc s hsI hgs).1.and (Ioc_mem_nhdsGT hst)).exists
    exact absurd hu1 (not_lt.2 (hafter u hu2).le)
  intro t ht
  refine (hnn t ht).lt_of_ne fun h1 => ?_
  obtain ⟨u, hu1, hu2⟩ := ((hloc t ⟨ht.1.le, ht.2⟩ h1.symm).2.and (Ioo_mem_nhdsLT ht.1)).exists
  exact absurd hu1 (not_lt.2 (hnn u ⟨hu2.1, hu2.2.trans ht.2⟩))

/-- The core of Proposition 4.4 in terms of the inverse strategies: `φ_1(b) > φ_2(b)` for
`0 < b < b̄`. -/
theorem proposition_4_4_inverse (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) : φ 1 b < φ 0 b := by
  by_contra! hn
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  set B := β 0 (w 0) with hB
  have hcont : ∀ k, ContinuousOn (φ k) (Set.Ioc 0 B) := fun k => by
    have := firstPriceEq_inverse_continuousOn hw hβ h hφ k
    rwa [equation_4_16 hw hβ h k 0] at this
  have hsub : Set.Ico b B ⊆ Set.Ioc 0 B := fun t ht => ⟨hb.1.trans_le ht.1, ht.2.le⟩
  -- from the violation on, `φ_1 < φ_2`
  have hpos : ∀ t ∈ Set.Ioo b B, 0 < φ 1 t - φ 0 t := by
    refine pos_of_deriv_pos_at_zeros (((hcont 1).sub (hcont 0)).mono hsub) (fun t ht h0 => ?_)
      (sub_nonneg.2 hn)
    have ht0 : t ∈ Set.Ioo 0 B := ⟨hb.1.trans_le ht.1, ht.2⟩
    have ht1 : t ∈ Set.Ioo 0 (β 1 (w 1)) := by rw [htop]; exact ht0
    have k1 := equation_4_18 hw hβ h hφ h01.symm ht0
    have k0 := equation_4_18 hw hβ h hφ h01 ht1
    refine ⟨_, ?_, k1.sub k0⟩
    have hz : φ 1 t = φ 0 t := sub_eq_zero.1 h0
    obtain ⟨m1, -⟩ := firstPriceEq_inverse_mem hw hβ h hφ 1 ⟨ht1.1, ht1.2.le⟩
    have hlt1 : φ 1 t < w 1 := by
      have := firstPriceEq_inverse_strictMonoOn hw hβ h hφ 1 ⟨ht1.1, ht1.2.le⟩
        ⟨ht1.1.trans ht1.2, le_rfl⟩ ht1.2
      rwa [firstPriceEq_inverse_top hw hφ] at this
    have hgt := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ 1 ⟨ht1.1, ht1.2.le⟩)
    have h419 := hdom.2 _ ⟨m1.1, hlt1⟩
    rw [← hz]
    set z := φ 1 t
    have f1 : 0 < (D 1).f z := (D 1).f_pos_of_mem (by
      rw [hw, openSupport_coe]; exact ⟨m1.1, hlt1⟩)
    have f0 : 0 < (D 0).f z := (D 0).f_pos_of_mem (by
      rw [hw, openSupport_coe]; exact ⟨m1.1, hlt1.trans_le hdom.1⟩)
    have F1 := (D 1).F_pos m1.1
    have F0 := (D 0).F_pos m1.1
    have h5 : (D 0).F z / (D 0).f z < (D 1).F z / (D 1).f z := by
      rw [div_lt_div_iff₀ F1 F0] at h419
      rw [div_lt_div_iff₀ f0 f1]
      linarith
    exact sub_pos.2 (mul_lt_mul_of_pos_right h5 (one_div_pos.2 hgt))
  have hBpos : 0 < B := hb.1.trans hb.2
  have hBmem : B ∈ Set.Ioc 0 B := ⟨hBpos, le_rfl⟩
  have hφ0 : φ 0 B = w 0 := firstPriceEq_inverse_top hw hφ 0
  have hφ1 : φ 1 B = w 1 := by rw [← htop]; exact firstPriceEq_inverse_top hw hφ 1
  -- near the highest bid the violation persists, so that the supports are equal
  have hww : w 0 = w 1 := by
    refine le_antisymm ?_ hdom.1
    have hlim : ∀ k, Tendsto (φ k) (𝓝[<] B) (𝓝 (φ k B)) := fun k =>
      ((hcont k) B hBmem).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT hBpos) Set.Ioo_subset_Ioc_self))
    have := le_of_tendsto_of_tendsto (hlim 0) (hlim 1) (by
      filter_upwards [Ioo_mem_nhdsLT hb.2] with t ht using (sub_pos.1 (hpos t ht)).le)
    rwa [hφ0, hφ1] at this
  -- hence `H_1 > H_2` close to the highest bid, against stochastic dominance
  obtain ⟨t, ht⟩ : (Set.Ioo b B).Nonempty := Set.nonempty_Ioo.2 hb.2
  have ht0 : t ∈ Set.Ioc 0 B := ⟨hb.1.trans ht.1, ht.2.le⟩
  have hanti := aggression_strictAntiOn hw hβ h hφ h01.symm ht0.1 le_rfl
    fun u hu => sub_pos.1 (hpos u ⟨ht.1.trans hu.1, hu.2⟩)
  have h1 := hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
  have h0 := (aggression_log_ratio hw hβ h hφ h01.symm).2.1
  rw [← hB] at h0
  simp only [h0] at h1
  have F0 := aggression_F_pos hw hβ h hφ 0 ht0
  have F1 := aggression_F_pos hw hβ h hφ 1 (b := t) (by rw [htop]; exact ht0)
  have h2 : (D 1).F (φ 1 t) < (D 0).F (φ 0 t) :=
    (Real.log_lt_log_iff F1 F0).1 (by linarith)
  have h3 := (equation_4_19_dominance (hw 0) (hw 1) hdom).2 (φ 0 t)
  have h4 := (D 1).F_mono (sub_pos.1 (hpos t ht)).le
  linarith

/-- **Proposition 4.4** (Krishna, p. 47). If the value distribution of the strong bidder dominates
that of the weak bidder in terms of the reverse hazard rate, (4.19), then in every equilibrium of
the first-price auction the weak bidder bids more aggressively: `β_1(x) < β_2(x)` for all
`x ∈ (0, ω_2)`. Both `ω_1 > ω_2` and `ω_1 = ω_2` are allowed. -/
theorem proposition_4_4 (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (w 1)) : β 0 x < β 1 x := by
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  have hx1 : x ∈ Set.Ioc 0 (w 1) := ⟨hx.1, hx.2.le⟩
  have hx0 : x ∈ Set.Ioc 0 (w 0) := ⟨hx.1, hx.2.le.trans hdom.1⟩
  have hb0 := firstPriceEq_bid_pos hw hβ h 1 hx1
  have hb1 : β 1 x < β 0 (w 0) := by
    rw [← htop]
    exact firstPriceEq_strictMonoOn hw hβ h 1 hx1 ⟨width_pos hw 1, le_rfl⟩ hx.2
  have h1 := proposition_4_4_inverse hw hβ h hφ hdom ⟨hb0, hb1⟩
  rw [hφ 1 x hx1] at h1
  obtain ⟨m, e⟩ := firstPriceEq_inverse_mem hw hβ h hφ 0 ⟨hb0, hb1.le⟩
  have h2 := firstPriceEq_strictMonoOn hw hβ h 0 hx0 m h1
  rwa [e] at h2

/-- **p. 48** (Krishna): under the hypotheses of Proposition 4.4 the bids of the strong bidder
dominate those of the weak bidder in terms of the reverse hazard rate: for `0 < b < b̄`,
`H_2(b)/h_2(b) = φ_1(b) - b > φ_2(b) - b = H_1(b)/h_1(b)`. -/
theorem claim_4_3_b (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) :
    ∃ h₁ h₂, HasDerivAt (bidDist (D 0) (β 0)) h₁ b ∧ HasDerivAt (bidDist (D 1) (β 1)) h₂ b ∧
      0 < h₁ ∧ 0 < h₂ ∧ bidDist (D 1) (β 1) b / h₂ = φ 0 b - b ∧
      bidDist (D 0) (β 0) b / h₁ = φ 1 b - b ∧
      bidDist (D 0) (β 0) b / h₁ < bidDist (D 1) (β 1) b / h₂ ∧
      h₂ / bidDist (D 1) (β 1) b < h₁ / bidDist (D 0) (β 0) b := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  have hb1 : b ∈ Set.Ioo 0 (β 1 (w 1)) := by rw [htop]; exact hb
  have g0 := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩)
  have g1 := sub_pos.2 (firstPriceEq_lt_inverse hw hβ h hφ 1 ⟨hb1.1, hb1.2.le⟩)
  have H0 := firstPriceEq_bidDist_pos hw hβ h 0 hb.1
  have H1 := firstPriceEq_bidDist_pos hw hβ h 1 hb.1
  have hlt := proposition_4_4_inverse hw hβ h hφ hdom hb
  have e1 : bidDist (D 1) (β 1) b / (bidDist (D 1) (β 1) b / (φ 0 b - b)) = φ 0 b - b := by
    field_simp
  have e0 : bidDist (D 0) (β 0) b / (bidDist (D 0) (β 0) b / (φ 1 b - b)) = φ 1 b - b := by
    field_simp
  have e1' : bidDist (D 1) (β 1) b / (φ 0 b - b) / bidDist (D 1) (β 1) b = 1 / (φ 0 b - b) := by
    field_simp
  have e0' : bidDist (D 0) (β 0) b / (φ 1 b - b) / bidDist (D 0) (β 0) b = 1 / (φ 1 b - b) := by
    field_simp
  refine ⟨_, _, firstPriceEq_bidDist_hasDerivAt hw hβ h hφ h01 hb1,
    firstPriceEq_bidDist_hasDerivAt hw hβ h hφ h01.symm hb, by positivity, by positivity,
    e1, e0, ?_, ?_⟩
  · rw [e1, e0]; linarith
  · rw [e1', e0']
    exact one_div_lt_one_div_of_lt g1 (by linarith)

/-- **p. 48** (Krishna): under the hypotheses of Proposition 4.4 the bids of the strong bidder
stochastically dominate those of the weak bidder, `H_1(b) < H_2(b)` for `0 < b < b̄`, although at
every given value the strong bidder bids less. -/
theorem claim_4_3_b_dominance (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (hdom : StrictlyReverseHazardDominates (D 0) (D 1) (w 0) (w 1)) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) :
    bidDist (D 0) (β 0) b < bidDist (D 1) (β 1) b := by
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop : β 1 (w 1) = β 0 (w 0) := equation_4_16 hw hβ h 1 0
  have hanti := aggression_strictAntiOn hw hβ h hφ h01 hb.1 htop.ge
    fun u hu => proposition_4_4_inverse hw hβ h hφ hdom ⟨hb.1.trans hu.1, hu.2⟩
  have h1 := hanti ⟨le_rfl, hb.2.le⟩ ⟨hb.2.le, le_rfl⟩ hb.2
  have h2 := (aggression_log_ratio hw hβ h hφ h01).2.1
  rw [htop] at h2
  simp only [h2] at h1
  have hb1 : b ∈ Set.Ioc 0 (β 1 (w 1)) := by rw [htop]; exact ⟨hb.1, hb.2.le⟩
  have F0 := aggression_F_pos hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩
  have F1 := aggression_F_pos hw hβ h hφ 1 hb1
  rw [firstPriceEq_bidDist_eq hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩,
    firstPriceEq_bidDist_eq hw hβ h hφ 1 hb1]
  exact (Real.log_lt_log_iff F0 F1).1 (by linarith)

/-- **pp. 48-49** (Krishna), the intuition for Proposition 4.4: other things equal, a bidder bids
more if he faces a distribution of competing bids that is higher in terms of the reverse hazard
rate, that is, if `H/G` is strictly increasing, and also if his value is higher. If `b` is optimal
at the value `x` against `G`, and `c` is optimal at the value `y ≥ x` against `H`, then `b ≤ c`. -/
theorem claim_4_3_c {G H : ℝ → ℝ} {S : Set ℝ} (hG : ∀ b ∈ S, 0 < G b) (hH : ∀ b ∈ S, 0 < H b)
    (hmono : MonotoneOn G S)
    (hGH : ∀ b ∈ S, ∀ c ∈ S, b < c → H b / G b < H c / G c) {x y b c : ℝ} (hxy : x ≤ y)
    (hb : b ∈ S) (hc : c ∈ S) (hbx : b < x)
    (hbo : ∀ a ∈ S, G a * (x - a) ≤ G b * (x - b))
    (hco : ∀ a ∈ S, H a * (y - a) ≤ H c * (y - c)) : b ≤ c := by
  by_contra! hn
  have h1 := hbo c hc
  have h2 := hco b hb
  have h3 := hGH c hc b hb hn
  rw [div_lt_div_iff₀ (hG c hc) (hG b hb)] at h3
  have Gb := hG b hb
  have Gc := hG c hc
  have Hb := hH b hb
  have Hc := hH c hc
  have h5 : G c * (y - c) ≤ G b * (y - b) := by
    nlinarith [hmono hc hb hn.le]
  have h6 : 0 < y - c := by linarith
  have h7 : 0 < y - b := by linarith
  have h8 : H b * (y - b) * G b ≤ H c * (y - c) * G b := mul_le_mul_of_nonneg_right h2 Gb.le
  have h9 : H c * G b * (y - c) < H b * G c * (y - c) := mul_lt_mul_of_pos_right h3 h6
  have h10 : H b * (G c * (y - c)) ≤ H b * (G b * (y - b)) := mul_le_mul_of_nonneg_left h5 Hb.le
  linarith

/-- **pp. 48-49** (Krishna), the two forces behind Proposition 4.4, in strict form. Let `b` be
optimal at the value `x` against the distribution `G` of competing bids. Then `b` is not optimal at
a value `y ≥ x` against a distribution `H` whose reverse hazard rate at `b` is higher. Local
optimality is enough. -/
theorem claim_4_3_c_strict {G H : ℝ → ℝ} {g h x y b : ℝ} (hG : HasDerivAt G g b)
    (hH : HasDerivAt H h b) (hG0 : 0 < G b) (hH0 : 0 < H b) (hgh : g / G b < h / H b)
    (hxy : x ≤ y) (hbx : b < x) (hbo : IsLocalMax (fun a => G a * (x - a)) b) :
    ¬ IsLocalMax (fun a => H a * (y - a)) b := by
  intro hco
  have h1 := hbo.hasDerivAt_eq_zero (hG.mul ((hasDerivAt_id b).const_sub x))
  have h2 := hco.hasDerivAt_eq_zero (hH.mul ((hasDerivAt_id b).const_sub y))
  rw [div_lt_div_iff₀ hG0 hH0] at hgh
  have h3 : G b = g * (x - b) := by linarith
  have h4 : H b = h * (y - b) := by linarith
  have hx : 0 < x - b := sub_pos.2 hbx
  have hy : 0 < y - b := by linarith
  have hg : 0 < g := by by_contra! hn; nlinarith
  have hh : 0 < h := by by_contra! hn; nlinarith
  rw [h3, h4] at hgh
  nlinarith [mul_pos hg hh]

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue with two asymmetric bidders

Tools for Krishna, *Auction Theory*, §4.3.2 (pp. 51-53) and Problems 4.3 and 4.5. The values are
independent with arbitrary laws `μ_1, μ_2`. The selling price is the higher bid in a first-price
auction, and the lower value in a second-price auction with truthful bidding. Its distribution
function `L` is computed under the joint law (`priceCdf_first`, `priceCdf_second`), and the expected
revenue of the auction formats of Chapter 2 is `∫₀ᴹ (1 - L(p)) dp` (`expRevenue_first`,
`expRevenue_second`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

/-- The selling price in a first-price auction is the higher one of the two bids. -/
theorem revenueAt_first {b : Fin 2 → ℝ} (h : ∀ i, 0 ≤ b i) :
    (firstPrice (Fin 2) 0).revenueAt b = max (b 0) (b 1) := by
  simp only [Format.revenueAt, Fin.sum_univ_two, firstPrice_payment, winProb_eq_pairWin,
    rival_zero, rival_one]
  rcases lt_trichotomy (b 0) (b 1) with h1 | h1 | h1
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 1) h1, max_eq_right h1.le]; ring
  · rw [← h1, pairWin_self (h 0), max_self]; ring
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 0) h1, max_eq_left h1.le]; ring

/-- With two bidders the highest rival bid is the bid of the other one. -/
theorem highestRival_two (b : Fin 2 → ℝ) (i : Fin 2) : highestRival b i = b (rival i) := by
  obtain ⟨j, hj, h⟩ := exists_highestRival_eq b i
  rw [h, (eq_or_eq_rival i j).resolve_left hj]

/-- The selling price in a second-price auction is the lower one of the two bids. -/
theorem revenueAt_second {b : Fin 2 → ℝ} (h : ∀ i, 0 ≤ b i) :
    (secondPrice (Fin 2) 0).revenueAt b = min (b 0) (b 1) := by
  simp only [Format.revenueAt, Fin.sum_univ_two, secondPrice_payment, winProb_eq_pairWin,
    highestRival_two, rival_zero, rival_one, max_eq_right (h _)]
  rcases lt_trichotomy (b 0) (b 1) with h1 | h1 | h1
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 1) h1, min_eq_left h1.le]; ring
  · rw [← h1, pairWin_self (h 0), min_self]; ring
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 0) h1, min_eq_right h1.le]; ring

/-- The expectation of a random variable with values in `[0, M]` from its distribution function. -/
theorem integral_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Y : Ω → ℝ} (hY : AEMeasurable Y ν) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ᵐ y ∂ν, 0 ≤ Y y)
    (h1 : ∀ᵐ y ∂ν, Y y ≤ M) :
    ∫ y, Y y ∂ν = ∫ t in (0 : ℝ)..M, (1 - ν.real {y | Y y ≤ t}) := by
  have hint : Integrable Y ν := Integrable.of_bound hY.aestronglyMeasurable M (by
    filter_upwards [h0, h1] with y a b
    rw [Real.norm_eq_abs, abs_of_nonneg a]; exact b)
  have hcompl : ∀ t, ν.real {y | t < Y y} = 1 - ν.real {y | Y y ≤ t} := fun t => by
    have h2 : NullMeasurableSet {y | Y y ≤ t} ν := hY.nullMeasurableSet_preimage measurableSet_Iic
    rw [← probReal_compl_eq_one_sub₀ h2]
    congr 1
    ext y; simp
  rw [hint.integral_eq_integral_meas_lt h0, intervalIntegral.integral_of_le hM,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc 0 M ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self)]
  · exact setIntegral_congr_fun measurableSet_Ioc fun t _ => hcompl t
  · intro t ht
    have htM : M < t := not_le.1 fun h => ht.2 ⟨ht.1, h⟩
    have : ν {y | t < Y y} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h1] with y hy
      exact not_lt.2 (hy.trans htM.le)
    rw [measureReal_def, this, ENNReal.toReal_zero]

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : Fin 2 → ℝ → ℝ}

theorem comp_eval_aemeasurable (hβ : ∀ i, AEMeasurable (β i) (μ i)) (i : Fin 2) :
    AEMeasurable (fun y : Fin 2 → ℝ => β i (y i)) (Measure.pi μ) :=
  (hβ i).comp_quasiMeasurePreserving (measurePreserving_eval μ i).quasiMeasurePreserving

/-- Events that concern the two bidders separately are independent. -/
theorem pi_real_inter {A : Fin 2 → Set ℝ} :
    (Measure.pi μ).real {y | y 0 ∈ A 0 ∧ y 1 ∈ A 1} = (μ 0).real (A 0) * (μ 1).real (A 1) := by
  have h : {y : Fin 2 → ℝ | y 0 ∈ A 0 ∧ y 1 ∈ A 1} = Set.univ.pi A := by
    ext y; simp [Set.mem_pi, Fin.forall_fin_two]
  rw [h, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  rfl

/-- **The distribution of prices in a first-price auction** (Krishna, p. 52):
`Prob[max {β_1(X_1), β_2(X_2)} ≤ p]` is the product of the distribution functions of the bids. -/
theorem priceCdf_first (β : Fin 2 → ℝ → ℝ) (p : ℝ) :
    (Measure.pi μ).real {y | max (β 0 (y 0)) (β 1 (y 1)) ≤ p} =
      (μ 0).real {t | β 0 t ≤ p} * (μ 1).real {t | β 1 t ≤ p} := by
  rw [← pi_real_inter (A := fun i => {t | β i t ≤ p})]
  congr 1
  ext y; simp

/-- **The distribution of prices in a second-price auction** (Krishna, p. 51):
`Prob[min {X_1, X_2} ≤ p] = F_1(p) + F_2(p) - F_1(p) F_2(p)`. -/
theorem priceCdf_second (p : ℝ) :
    (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      (μ 0).real (Set.Iic p) + (μ 1).real (Set.Iic p) -
        (μ 0).real (Set.Iic p) * (μ 1).real (Set.Iic p) := by
  have h1 : {y : Fin 2 → ℝ | min (y 0) (y 1) ≤ p} =
      {y : Fin 2 → ℝ | y 0 ∈ Set.Ioi p ∧ y 1 ∈ Set.Ioi p}ᶜ := by
    ext y; simp [← not_le, or_iff_not_imp_left]
  have h2 : MeasurableSet {y : Fin 2 → ℝ | y 0 ∈ Set.Ioi p ∧ y 1 ∈ Set.Ioi p} :=
    (measurable_pi_apply 0 measurableSet_Ioi).inter (measurable_pi_apply 1 measurableSet_Ioi)
  have h3 : ∀ i, (μ i).real (Set.Ioi p) = 1 - (μ i).real (Set.Iic p) := fun i => by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h1, probReal_compl_eq_one_sub h2, pi_real_inter (A := fun _ => Set.Ioi p), h3, h3]
  ring

theorem ae_pi_bounds {p : Fin 2 → ℝ → Prop} (h : ∀ i, ∀ᵐ t ∂(μ i), p i t) :
    ∀ᵐ y ∂(Measure.pi μ), ∀ i, p i (y i) :=
  ae_all_iff.2 fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (h i)

/-- **The expected revenue of a first-price auction** with bids in `[0, M]`. -/
theorem expRevenue_first (hβ : ∀ i, AEMeasurable (β i) (μ i)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ∀ᵐ t ∂(μ i), 0 ≤ β i t ∧ β i t ≤ M) :
    (firstPrice (Fin 2) 0).expRevenue μ β =
      ∫ p in (0 : ℝ)..M, (1 - (μ 0).real {t | β 0 t ≤ p} * (μ 1).real {t | β 1 t ≤ p}) := by
  have hall := ae_pi_bounds (p := fun i t => 0 ≤ β i t ∧ β i t ≤ M) h
  have h1 : (firstPrice (Fin 2) 0).expRevenue μ β =
      ∫ y, max (β 0 (y 0)) (β 1 (y 1)) ∂(Measure.pi μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with y hy
    exact revenueAt_first fun i => (hy i).1
  rw [h1, integral_eq_cdf ((comp_eval_aemeasurable hβ 0).max (comp_eval_aemeasurable hβ 1)) hM
    (hall.mono fun y hy => (hy 0).1.trans (le_max_left _ _))
    (hall.mono fun y hy => max_le (hy 0).2 (hy 1).2)]
  simp only [priceCdf_first]

/-- **The expected revenue of a second-price auction** with truthful bidding, if the values are
nonnegative and those of bidder `j` are at most `M`. -/
theorem expRevenue_second {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ∀ᵐ t ∂(μ i), 0 ≤ t) (j : Fin 2)
    (hj : ∀ᵐ t ∂(μ j), t ≤ M) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      ∫ p in (0 : ℝ)..M, (1 - ((μ 0).real (Set.Iic p) + (μ 1).real (Set.Iic p) -
        (μ 0).real (Set.Iic p) * (μ 1).real (Set.Iic p))) := by
  have hall := ae_pi_bounds (p := fun _ t => 0 ≤ t) h
  have hj' := (measurePreserving_eval μ j).quasiMeasurePreserving.ae hj
  have h1 : (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      ∫ y, min (y 0) (y 1) ∂(Measure.pi μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with y hy
    exact revenueAt_second fun i => hy i
  rw [h1, integral_eq_cdf ((measurable_pi_apply 0).min (measurable_pi_apply 1)).aemeasurable hM
    (hall.mono fun y hy => le_min (hy 0) (hy 1)) (hj'.mono fun y hy => ?_)]
  · simp only [priceCdf_second]
  · refine le_trans ?_ hy
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Asymmetric bidders with different supports and an atom

A family of first-price auctions that contains Example 4.4 (`n = 1`) and Problem 4.3 (`n = 2`) of
Krishna, *Auction Theory* (pp. 52-53, 58):

`F_1(x) = ((x - 1)/n)ⁿ` on `[1, n + 1]`, `F_2(x) = exp(n x/(n + 1) - n)` on `[0, n + 1]`.

The second distribution has an atom of size `e⁻ⁿ` at `0`. The strategies `β_1(x) = x - 1` and
`β_2(x) = n x/(n + 1)` are optimal against all deviations at all values `x_1 > 1` and all `x_2`
(`atomFamily_isEq`). At the lowest value `x_1 = 1`, which has probability zero, the bid `0` ties
with the atom of the rival's bids, and a slightly higher bid is better. No bid is then optimal
(`atomFamily_no_best_reply`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Laws with a given distribution function on an interval -/

/-- The law `μ` lives on `[a, b]` and has the distribution function `F` there. An atom at `a` of
size `F(a)` is allowed. -/
def HasCdfOn (μ : Measure ℝ) (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ x, μ.real (Set.Iic x) = if x < a then 0 else if x ≤ b then F x else 1

/-- Every continuous nondecreasing `F` on `[a, b]` with `0 ≤ F(a)` and `F(b) = 1` is the
distribution function of a law. -/
theorem exists_hasCdfOn {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Icc a b))
    (hm : MonotoneOn F (Set.Icc a b)) (ha : 0 ≤ F a) (hb : F b = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ HasCdfOn μ a b F := by
  set g : ℝ → ℝ := fun x => if x < a then 0 else F (max a (min x b)) with hg
  have hmem : ∀ x, max a (min x b) ∈ Set.Icc a b := fun x =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcont : Continuous fun x => F (max a (min x b)) :=
    hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hg0 : ∀ x, 0 ≤ F (max a (min x b)) := fun x =>
    ha.trans (hm ⟨le_rfl, hab⟩ (hmem x) (hmem x).1)
  have hmono : Monotone g := by
    intro x y hxy
    simp only [hg]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hg0 y
    · linarith
    · exact hm (hmem x) (hmem y) (max_le_max le_rfl (min_le_min hxy le_rfl))
  have hright : ∀ x, ContinuousWithinAt g (Set.Ici x) x := by
    intro x
    rcases lt_or_ge x a with h | h
    · refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℝ))).congr ?_)
      filter_upwards [Iio_mem_nhds h] with y hy
      simp only [hg, ite_eq_left (show y < a from hy)]
    · refine (hcont.continuousAt.continuousWithinAt).congr (fun y hy => ?_) ?_
      · simp only [hg, not_lt.2 (h.trans hy), ↓reduceIte]
      · simp only [hg, not_lt.2 h, ↓reduceIte]
  set f : StieltjesFunction ℝ := ⟨g, hmono, hright⟩ with hf
  have h0 : Tendsto f atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot a] with x hx
    change (0 : ℝ) = g x
    simp only [hg, hx, ↓reduceIte]
  have h1 : Tendsto f atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with x hx
    change (1 : ℝ) = g x
    simp only [hg, not_lt.2 (hab.trans hx), ↓reduceIte]
    rw [min_eq_right hx, max_eq_right hab, hb]
  have hp : IsProbabilityMeasure f.measure := f.isProbabilityMeasure h0 h1
  refine ⟨f.measure, hp, fun x => ?_⟩
  rw [← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_measure_stieltjesFunction f h0 h1]
  change g x = _
  simp only [hg]
  split_ifs with h2 h3
  · rfl
  · rw [min_eq_left h3, max_eq_right (not_lt.1 h2)]
  · rw [min_eq_right (not_le.1 h3).le, max_eq_right hab, hb]

theorem HasCdfOn.eq {μ : Measure ℝ} {a b : ℝ} {F : ℝ → ℝ} (h : HasCdfOn μ a b F) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : μ.real (Set.Iic x) = F x := by
  rw [h x]; simp only [not_lt.2 hx.1, hx.2, ↓reduceIte]

theorem HasCdfOn.ae_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {F : ℝ → ℝ}
    (h : HasCdfOn μ a b F) (hab : a ≤ b) (hb : F b = 1) : ∀ᵐ t ∂μ, t ∈ Set.Icc a b := by
  have h1 : ∀ᵐ t ∂μ, a ≤ t := by
    have h2 : ∀ k : ℕ, ∀ᵐ t ∂μ, a - 1 / ((k : ℝ) + 1) < t := fun k => by
      have h3 := h (a - 1 / ((k : ℝ) + 1))
      have h4 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [ite_eq_left (by linarith), measureReal_eq_zero_iff] at h3
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with t ht
      simpa using ht
    filter_upwards [ae_all_iff.2 h2] with t ht
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [ht k]
  have h2 : ∀ᵐ t ∂μ, t ≤ b := by
    have h3 : μ.real (Set.Iic b)ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub measurableSet_Iic, h.eq ⟨hab, le_rfl⟩, hb, sub_self]
    rw [measureReal_eq_zero_iff] at h3
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with t ht
    simpa using ht
  filter_upwards [h1, h2] with t a b using ⟨a, b⟩

/-- There are no atoms above the lower end of the support. -/
theorem HasCdfOn.singleton {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {F : ℝ → ℝ}
    (h : HasCdfOn μ a b F) (hc : ContinuousOn F (Set.Icc a b)) {c : ℝ} (hca : a < c)
    (hcb : c ≤ b) : μ.real {c} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  have h1 : Tendsto (fun t => F c - F t) (𝓝[<] c) (𝓝 (F c - F c)) := by
    refine tendsto_const_nhds.sub ((hc c ⟨hca.le, hcb⟩).mono_left ?_)
    rw [nhdsWithin_le_iff]
    exact mem_of_superset (Ioo_mem_nhdsLT hca) fun t ht => ⟨ht.1.le, ht.2.le.trans hcb⟩
  rw [sub_self] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hca] with t ht
  rw [← h.eq ⟨hca.le, hcb⟩, ← h.eq ⟨ht.1.le, ht.2.le.trans hcb⟩,
    ← measureReal_sdiff (Set.Iic_subset_Iic.2 ht.2.le) measurableSet_Iic]
  exact measureReal_mono fun y hy => by
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨le_refl c, not_le.2 ht.2⟩

/-! ### The family of examples -/

/-- The distribution function of the first value, on `[1, n + 1]`. -/
noncomputable def atomF₁ (n : ℕ) (x : ℝ) : ℝ := ((x - 1) / n) ^ n

/-- The distribution function of the second value, on `[0, n + 1]`, with the atom `e⁻ⁿ` at `0`. -/
noncomputable def atomF₂ (n : ℕ) (x : ℝ) : ℝ := Real.exp (n * x / (n + 1) - n)

/-- The equilibrium strategies `β_1(x) = x - 1` and `β_2(x) = n x / (n + 1)`. -/
noncomputable def atomBid (n : ℕ) : Fin 2 → ℝ → ℝ := ![fun x => x - 1, fun x => n * x / (n + 1)]

/-- The values are distributed as in the family. -/
def IsAtomFamily (n : ℕ) (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 1 (n + 1) (atomF₁ n) ∧ HasCdfOn (μ 1) 0 (n + 1) (atomF₂ n)

theorem atomF₁_continuous (n : ℕ) : Continuous (atomF₁ n) := by unfold atomF₁; fun_prop

theorem atomF₂_continuous (n : ℕ) : Continuous (atomF₂ n) := by unfold atomF₂; fun_prop

theorem atomF₁_top {n : ℕ} (hn : 0 < n) : atomF₁ n (n + 1) = 1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [atomF₁, add_sub_cancel_right, div_self this, one_pow]

theorem atomF₂_top (n : ℕ) : atomF₂ n (n + 1) = 1 := by
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [atomF₂, mul_div_cancel_right₀ _ this, sub_self, Real.exp_zero]

/-- Laws as in the family exist. -/
theorem exists_isAtomFamily {n : ℕ} (hn : 0 < n) :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsAtomFamily n μ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨μ₁, h1, h1'⟩ := exists_hasCdfOn (a := 1) (b := (n : ℝ) + 1) (by linarith)
    (atomF₁_continuous n).continuousOn (fun x hx y hy hxy => by
      unfold atomF₁
      exact pow_le_pow_left₀ (div_nonneg (by linarith [hx.1]) hn'.le)
        (div_le_div_of_nonneg_right (by linarith) hn'.le) n)
    (by unfold atomF₁; simp) (atomF₁_top hn)
  obtain ⟨μ₂, h2, h2'⟩ := exists_hasCdfOn (a := 0) (b := (n : ℝ) + 1) (by linarith)
    (atomF₂_continuous n).continuousOn (fun x hx y hy hxy => by
      unfold atomF₂
      refine Real.exp_le_exp.2 (sub_le_sub_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxy hn'.le) (by linarith)) _))
    (Real.exp_pos _).le (atomF₂_top n)
  refine ⟨![μ₁, μ₂], fun i => ?_, h1', h2'⟩
  fin_cases i
  · exact h1
  · exact h2

/-- `bⁿ (x - b)` is largest at `b = n x / (n + 1)`. -/
theorem pow_mul_sub_le {n : ℕ} (hn : 0 < n) {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    b ^ n * (x - b) ≤ (n * x / (n + 1)) ^ n * (x - n * x / (n + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c := (n : ℝ) * x / (n + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hxc : x - c = c / n := by rw [hc]; field_simp; ring
  rcases hb.eq_or_lt with h | h
  · rw [← h, zero_pow hn.ne', zero_mul, hxc]; positivity
  have h1 := one_add_mul_le_pow (a := c / b - 1) (by have := div_nonneg hc0 h.le; linarith) (n + 1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (pow_pos h _)] at h1
  have h2 : (1 + ((n + 1 : ℕ) : ℝ) * (c / b - 1)) * b ^ (n + 1) =
      n * (b ^ n * (x - b)) := by
    have h3 : ((n : ℝ) + 1) * c = n * x := by rw [hc]; field_simp
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination h3
  rw [h2] at h1
  rw [hxc, ← mul_div_assoc, ← pow_succ, le_div_iff₀ hn']
  linarith

variable {n : ℕ} {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem atomBid_aemeasurable (n : ℕ) (i : Fin 2) : AEMeasurable (atomBid n i) (μ i) := by
  fin_cases i
  · exact (measurable_id.sub_const 1).aemeasurable
  · exact ((measurable_const.mul measurable_id).div_const _).aemeasurable

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **The distribution of the bids of bidder 1**: `H_1(b) = (b/n)ⁿ` on `[0, n]`. -/
theorem atomFamily_bidCdf_one (h : IsAtomFamily n μ) {b : ℝ} (hb : b ∈ Set.Icc 0 (n : ℝ)) :
    (μ 0).real {t | atomBid n 0 t ≤ b} = (b / n) ^ n := by
  have h1 : {t | atomBid n 0 t ≤ b} = Set.Iic (b + 1) := by
    ext t; change t - 1 ≤ b ↔ t ≤ b + 1; exact sub_le_iff_le_add
  rw [h1, h.1.eq ⟨by linarith [hb.1], by linarith [hb.2]⟩, atomF₁, add_sub_cancel_right]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **The distribution of the bids of bidder 2**: `H_2(b) = e^{b - n}` on `[0, n]`. -/
theorem atomFamily_bidCdf_two (hn : 0 < n) (h : IsAtomFamily n μ) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (n : ℝ)) : (μ 1).real {t | atomBid n 1 t ≤ b} = Real.exp (b - n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb1 := hb.1
  have h1 : {t | atomBid n 1 t ≤ b} = Set.Iic (b * (n + 1) / n) := by
    ext t
    change (n : ℝ) * t / (n + 1) ≤ b ↔ t ≤ b * (n + 1) / n
    rw [div_le_iff₀ (by positivity), le_div_iff₀ hn', mul_comm t]
  rw [h1, h.2.eq ⟨by positivity, by rw [div_le_iff₀ hn']; nlinarith [hb.2]⟩, atomF₂]
  congr 2
  field_simp

/-- A bid wins at most against the bids that are not higher. -/
theorem win_le_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : AEMeasurable g ν)
    (b : ℝ) : ν.real {t | g t < b} + 1 / 2 * ν.real {t | g t = b} ≤ ν.real {t | g t ≤ b} ∧
      (ν.real {t | g t = b} = 0 →
        ν.real {t | g t < b} + 1 / 2 * ν.real {t | g t = b} = ν.real {t | g t ≤ b}) := by
  have h1 : ν.real {t | g t ≤ b} = ν.real {t | g t < b} + ν.real {t | g t = b} := by
    have h2 : NullMeasurableSet {t | g t = b} ν :=
      hg.nullMeasurableSet_preimage (measurableSet_singleton b)
    rw [← measureReal_union₀ h2 (Disjoint.aedisjoint (Set.disjoint_left.2 fun t a c => by
      exact absurd c (ne_of_lt a)))]
    congr 1
    ext t; exact le_iff_lt_or_eq (a := g t) (b := b)
  have h2 := measureReal_nonneg (μ := ν) (s := {t | g t = b})
  constructor
  · linarith
  · intro h3; rw [h1, h3]; ring

theorem atomFamily_win_one_le (hn : 0 < n) (h : IsAtomFamily n μ) {b : ℝ} (hb : 0 ≤ b) :
    (μ 0).real {t | atomBid n 0 t ≤ b} ≤ (b / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt b n with h1 | h1
  · exact (atomFamily_bidCdf_one h ⟨hb, h1⟩).le
  · exact measureReal_le_one.trans (one_le_pow₀ ((one_le_div hn').2 h1.le))

theorem atomFamily_win_two_le (hn : 0 < n) (h : IsAtomFamily n μ) {b : ℝ} (hb : 0 ≤ b) :
    (μ 1).real {t | atomBid n 1 t ≤ b} ≤ Real.exp (b - n) := by
  rcases le_or_gt b n with h1 | h1
  · exact (atomFamily_bidCdf_two hn h ⟨hb, h1⟩).le
  · exact measureReal_le_one.trans (Real.one_le_exp (by linarith))

/-- The payoff of bidder 1 with value `x` from a bid `b ∈ (0, n]` is `e^{b - n} (x - b)`. -/
theorem atomFamily_payoff_one (hn : 0 < n) (h : IsAtomFamily n μ) (x : ℝ) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (n : ℝ)) :
    (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x b = Real.exp (b - n) * (x - b) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb1 := hb.1
  rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 x hb1.le, rival_zero,
    (win_le_cdf (atomBid_aemeasurable n 1) b).2, atomFamily_bidCdf_two hn h ⟨hb1.le, hb.2⟩]
  have h1 : {t | atomBid n 1 t = b} = {b * (n + 1) / n} := by
    ext t
    change (n : ℝ) * t / (n + 1) = b ↔ t = b * (n + 1) / n
    rw [div_eq_iff (by positivity), eq_div_iff hn'.ne', mul_comm t]
  rw [h1]
  exact h.2.singleton (atomF₂_continuous n).continuousOn (by positivity)
    (by rw [div_le_iff₀ hn']; nlinarith [hb.2])

/-- The payoff of bidder 2 with value `x` from a bid `b ∈ (0, n]` is `(b/n)ⁿ (x - b)`. -/
theorem atomFamily_payoff_two (h : IsAtomFamily n μ) (x : ℝ) {b : ℝ}
    (hb : b ∈ Set.Ioc 0 (n : ℝ)) :
    (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x b = (b / n) ^ n * (x - b) := by
  rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 1 x hb.1.le, rival_one,
    (win_le_cdf (atomBid_aemeasurable n 0) b).2, atomFamily_bidCdf_one h ⟨hb.1.le, hb.2⟩]
  have h1 : {t | atomBid n 0 t = b} = {b + 1} := by
    ext t; change t - 1 = b ↔ t = b + 1; exact sub_eq_iff_eq_add
  rw [h1]
  exact h.1.singleton (atomF₁_continuous n).continuousOn (by linarith [hb.1]) (by linarith [hb.2])

/-- **The strategies are an equilibrium**: no bid gives bidder 1 more at a value in `(1, n + 1]`,
and no bid gives bidder 2 more at a value in `[0, n + 1]`. -/
theorem atomFamily_isEq (hn : 0 < n) (h : IsAtomFamily n μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Ioc 1 ((n : ℝ) + 1), Set.Icc 0 ((n : ℝ) + 1)]
      (atomBid n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 0) (atomBid_aemeasurable n)]
  intro i
  fin_cases i
  · intro x hx b
    change x ∈ Set.Ioc 1 ((n : ℝ) + 1) at hx
    change _ ≤ (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x (x - 1)
    rw [atomFamily_payoff_one hn h x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    have hV : 0 < Real.exp (x - 1 - n) * (x - (x - 1)) :=
      mul_pos (Real.exp_pos _) (by linarith)
    rcases lt_or_ge b 0 with hb | hb
    · change (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x b ≤ _
      rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV.le
    change (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 x b ≤ _
    rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 x hb, rival_zero]
    have h1 := (win_le_cdf (ν := μ 1) (atomBid_aemeasurable n 1) b).1
    rcases le_or_gt b x with hbx | hbx
    · refine (mul_le_mul_of_nonneg_right (h1.trans (atomFamily_win_two_le hn h hb))
        (sub_nonneg.2 hbx)).trans ?_
      have h2 := Real.add_one_le_exp (x - b - 1)
      calc Real.exp (b - n) * (x - b) ≤ Real.exp (b - n) * Real.exp (x - b - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (x - 1 - n) * (x - (x - 1)) := by
            rw [← Real.exp_add, sub_sub_cancel, mul_one]; congr 1; ring
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV.le
  · intro x hx b
    change x ∈ Set.Icc 0 ((n : ℝ) + 1) at hx
    have hx0 := hx.1
    change (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x b ≤
      (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x (n * x / (n + 1))
    have hval : (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 1 x (n * x / (n + 1)) =
        (n * x / (n + 1) / n) ^ n * (x - n * x / (n + 1)) := by
      rcases hx0.eq_or_lt with h1 | h1
      · rw [← h1, firstPrice_interimPayoff_two (atomBid_aemeasurable n) 1 0 (by simp)]; simp
      · exact atomFamily_payoff_two h x ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left hx.2 hn'.le⟩
    have hxc : 0 ≤ x - n * x / (n + 1) := by
      have : x - n * x / (n + 1) = x / (n + 1) := by field_simp; ring
      rw [this]; positivity
    have hV : 0 ≤ (n * x / (n + 1) / n) ^ n * (x - n * x / (n + 1)) :=
      mul_nonneg (by positivity) hxc
    rw [hval]
    rcases lt_or_ge b 0 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV
    rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 1 x hb, rival_one]
    have h1 := (win_le_cdf (ν := μ 0) (atomBid_aemeasurable n 0) b).1
    rcases le_or_gt b x with hbx | hbx
    · refine (mul_le_mul_of_nonneg_right (h1.trans (atomFamily_win_one_le hn h hb))
        (sub_nonneg.2 hbx)).trans ?_
      rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (pow_mul_sub_le hn hx0 hb) (by positivity)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV

/-- The size of the atom of the second value at `0` is `e⁻ⁿ`, and all bids of bidder 2 below `0`
have probability zero. -/
theorem atomFamily_atom (h : IsAtomFamily n μ) :
    (μ 1).real {t | atomBid n 1 t < 0} = 0 ∧
      (μ 1).real {t | atomBid n 1 t = 0} = Real.exp (-n) := by
  have h1 : (μ 1).real {t | atomBid n 1 t < 0} = 0 := by
    rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h.2.ae_mem (by positivity) (atomF₂_top n)] with t ht
    have ht0 := ht.1
    change ¬ ((n : ℝ) * t / (n + 1) < 0)
    exact not_lt.2 (by positivity)
  refine ⟨h1, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h2 : {t | atomBid 0 1 t = 0} = Set.univ := by
      ext t; simp [atomBid]
    rw [h2]; simp
  have h2 := win_le_cdf (ν := μ 1) (atomBid_aemeasurable n 1) 0
  have h3 := atomFamily_bidCdf_two hn h (b := 0) ⟨le_rfl, by positivity⟩
  have h4 : (μ 1).real {t | atomBid n 1 t ≤ 0} =
      (μ 1).real {t | atomBid n 1 t < 0} + (μ 1).real {t | atomBid n 1 t = 0} := by
    have h5 : NullMeasurableSet {t | atomBid n 1 t = 0} (μ 1) :=
      (atomBid_aemeasurable n 1).nullMeasurableSet_preimage (measurableSet_singleton 0)
    rw [← measureReal_union₀ h5 (Disjoint.aedisjoint (Set.disjoint_left.2 fun t a c => by
      exact absurd c (ne_of_lt a)))]
    congr 1
    ext t; exact le_iff_lt_or_eq (a := atomBid n 1 t) (b := 0)
  rw [h3, h1, zero_add, zero_sub] at h4
  exact h4.symm

/-- **At the lowest value `x_1 = 1` bidder 1 has no optimal bid**: every bid yields less than `e⁻ⁿ`,
and small positive bids yield nearly that much. In particular the bid `β_1(1) = 0`, which ties with
the atom of the rival's bids, is not optimal. -/
theorem atomFamily_no_best_reply (hn : 0 < n) (h : IsAtomFamily n μ) (b : ℝ) :
    ∃ b', (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 1 b <
      (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 1 b' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (firstPrice (Fin 2) 0).interimPayoff μ (atomBid n) 0 1 b < Real.exp (-n) := by
    have hE := Real.exp_pos (-(n : ℝ))
    rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hE
    · obtain ⟨h1, h2⟩ := atomFamily_atom h
      rw [hb, firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 1 le_rfl, rival_zero, h1, h2]
      linarith
    · rw [firstPrice_interimPayoff_two (atomBid_aemeasurable n) 0 1 hb.le, rival_zero]
      have h1 := (win_le_cdf (ν := μ 1) (atomBid_aemeasurable n 1) b).1
      rcases le_or_gt b 1 with hb1 | hb1
      · refine (mul_le_mul_of_nonneg_right (h1.trans (atomFamily_win_two_le hn h hb.le))
          (sub_nonneg.2 hb1)).trans_lt ?_
        have h2 := Real.add_one_lt_exp (neg_ne_zero.2 hb.ne')
        calc Real.exp (b - n) * (1 - b) < Real.exp (b - n) * Real.exp (-b) :=
              mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
          _ = Real.exp (-n) := by rw [← Real.exp_add]; congr 1; ring
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans_lt hE
  have hlim : Tendsto (fun c : ℝ => Real.exp (c - n) * (1 - c)) (𝓝[>] 0)
      (𝓝 (Real.exp (0 - n) * (1 - 0))) := by
    have hc : Continuous fun c : ℝ => Real.exp (c - n) * (1 - c) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_sub, sub_zero, mul_one] at hlim
  obtain ⟨c, hc, hc1⟩ := ((hlim.eventually (lt_mem_nhds hlt)).and (Ioo_mem_nhdsGT hn')).exists
  exact ⟨c, by rwa [atomFamily_payoff_one hn h 1 ⟨hc1.1, hc1.2.le⟩]⟩

/-! ### Revenue -/

/-- The bids are in `[0, n]`. -/
theorem atomBid_ae_mem (hn : 0 < n) (h : IsAtomFamily n μ) (i : Fin 2) :
    ∀ᵐ t ∂(μ i), 0 ≤ atomBid n i t ∧ atomBid n i t ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  fin_cases i
  · filter_upwards [h.1.ae_mem (by linarith) (atomF₁_top hn)] with t ht
    change 0 ≤ t - 1 ∧ t - 1 ≤ n
    constructor <;> linarith [ht.1, ht.2]
  · filter_upwards [h.2.ae_mem (by linarith) (atomF₂_top n)] with t ht
    have ht0 := ht.1
    change 0 ≤ (n : ℝ) * t / (n + 1) ∧ (n : ℝ) * t / (n + 1) ≤ n
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ht.2 hn'.le

/-- The distribution of prices in the first-price auction: `L(p) = (p/n)ⁿ e^{p - n}` on `[0, n]`. -/
theorem atomFamily_first_cdf (hn : 0 < n) (h : IsAtomFamily n μ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (n : ℝ)) :
    (Measure.pi μ).real {y | max (atomBid n 0 (y 0)) (atomBid n 1 (y 1)) ≤ p} =
      (p / n) ^ n * Real.exp (p - n) := by
  rw [priceCdf_first, atomFamily_bidCdf_one h hp, atomFamily_bidCdf_two hn h hp]

/-- The distribution of prices in the second-price auction on `[0, n + 1]`. -/
theorem atomFamily_second_cdf (h : IsAtomFamily n μ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 ((n : ℝ) + 1)) :
    (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      if p < 1 then atomF₂ n p else atomF₁ n p + (1 - atomF₁ n p) * atomF₂ n p := by
  rw [priceCdf_second, h.2.eq hp]
  split_ifs with h1
  · rw [h.1 p, ite_eq_left h1]; ring
  · rw [h.1.eq ⟨not_lt.1 h1, hp.2⟩]; ring

/-- The expected revenue of the first-price auction. -/
theorem atomFamily_first_revenue (hn : 0 < n) (h : IsAtomFamily n μ) :
    (firstPrice (Fin 2) 0).expRevenue μ (atomBid n) =
      ∫ p in (0 : ℝ)..n, (1 - (p / n) ^ n * Real.exp (p - n)) := by
  have hn' : (0 : ℝ) ≤ n := by positivity
  rw [expRevenue_first (atomBid_aemeasurable n) hn' (atomBid_ae_mem hn h)]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le hn'] at hp
  simp only [atomFamily_bidCdf_one h hp, atomFamily_bidCdf_two hn h hp]

/-- The expected revenue of the second-price auction. -/
theorem atomFamily_second_revenue (hn : 0 < n) (h : IsAtomFamily n μ) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      (∫ p in (0 : ℝ)..1, (1 - atomF₂ n p)) +
        ∫ p in (1 : ℝ)..n + 1, (1 - atomF₁ n p) * (1 - atomF₂ n p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 := h.1.ae_mem (by linarith) (atomF₁_top hn)
  have h1 := h.2.ae_mem (by linarith) (atomF₂_top n)
  have hae : ∀ i, ∀ᵐ t ∂(μ i), 0 ≤ t := fun i => by
    fin_cases i
    · exact h0.mono fun t ht => by linarith [ht.1]
    · exact h1.mono fun t ht => ht.1
  set g : ℝ → ℝ := fun p => 1 - ((μ 0).real (Set.Iic p) + (μ 1).real (Set.Iic p) -
    (μ 0).real (Set.Iic p) * (μ 1).real (Set.Iic p)) with hg
  have c1 : Continuous fun p => 1 - atomF₂ n p := continuous_const.sub (atomF₂_continuous n)
  have c2 : Continuous fun p => (1 - atomF₁ n p) * (1 - atomF₂ n p) :=
    (continuous_const.sub (atomF₁_continuous n)).mul c1
  have e1 : ∀ p ∈ Set.Ioo (0 : ℝ) 1, g p = 1 - atomF₂ n p := fun p hp => by
    simp only [hg]
    rw [h.1 p, ite_eq_left hp.2, h.2.eq ⟨hp.1.le, by linarith [hp.2]⟩]; ring
  have e2 : ∀ p ∈ Set.Ioo (1 : ℝ) (n + 1), g p = (1 - atomF₁ n p) * (1 - atomF₂ n p) :=
    fun p hp => by
    simp only [hg]
    rw [h.1.eq ⟨hp.1.le, hp.2.le⟩, h.2.eq ⟨by linarith [hp.1], hp.2.le⟩]; ring
  have i1 : IntervalIntegrable g volume 0 1 := by
    refine (c1.intervalIntegrable 0 1).congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp using (e1 p hp).symm
  have i2 : IntervalIntegrable g volume 1 (n + 1) := by
    refine (c2.intervalIntegrable 1 (n + 1)).congr_ae ?_
    rw [Set.uIoc_of_le (by linarith), ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp using (e2 p hp).symm
  rw [expRevenue_second (M := (n : ℝ) + 1) (by positivity) hae 1 (h1.mono fun t ht => ht.2)]
  change ∫ p in (0 : ℝ)..n + 1, g p = _
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one e1,
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) e2]

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 4.4 and Problem 4.3

Krishna, *Auction Theory*, pp. 52-53 and 58. Two pairs of asymmetric distributions for which the
revenue ranking of the first-price and the second-price auction differs.

* Example 4.4: the second-price auction has the higher expected revenue,
  `2e⁻¹ + 4e^{-1/2} - 5/2 ≈ 0.662` against `1 - e⁻¹ ≈ 0.632`.
* Problem 4.3: the first-price auction has the higher expected revenue,
  `3/2 + e⁻²/2 ≈ 1.568` against `85/48 - (27/16) e^{-4/3} + (3/2) e⁻² ≈ 1.529`.

In both cases the printed strategies are optimal at all values except the lowest value `x_1 = 1` of
bidder 1, where he ties with an atom of the rival's bids (`example_4_4_printed_false`,
`problem_4_3_a_printed_false`). This value has probability zero. All statements are for arbitrary
laws with the given distribution functions, and such laws exist.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Example 4.4 -/

/-- The distributions of Example 4.4 (Krishna, pp. 52-53): `F_1(x) = x - 1` on `[1, 2]` and
`F_2(x) = exp(x/2 - 1)` on `[0, 2]`. -/
def IsExample44 (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 1 2 (fun x => x - 1) ∧ HasCdfOn (μ 1) 0 2 fun x => Real.exp (x / 2 - 1)

/-- The strategies of Example 4.4: `β_1(x) = x - 1` and `β_2(x) = x / 2`. -/
noncomputable def example44Bid : Fin 2 → ℝ → ℝ := ![fun x => x - 1, fun x => x / 2]

theorem isExample44_iff (μ : Fin 2 → Measure ℝ) : IsExample44 μ ↔ IsAtomFamily 1 μ := by
  have h1 : atomF₁ 1 = fun x => x - 1 := by funext x; simp [atomF₁]
  have h2 : atomF₂ 1 = fun x => Real.exp (x / 2 - 1) := by
    funext x; unfold atomF₂; congr 1; push_cast; ring
  have h3 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [IsExample44, IsAtomFamily, h1, h2, h3]

theorem example44Bid_eq : example44Bid = atomBid 1 := by
  funext i
  fin_cases i
  · rfl
  · funext x
    change x / 2 = ((1 : ℕ) : ℝ) * x / (((1 : ℕ) : ℝ) + 1)
    push_cast; ring

/-- Laws as in Example 4.4 exist. -/
theorem exists_isExample44 :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsExample44 μ := by
  simp only [isExample44_iff]
  exact exists_isAtomFamily one_pos

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

/-- **Example 4.4** (Krishna, p. 53): the strategies `β_1(x) = x - 1` and `β_2(x) = x/2` are an
equilibrium of the first-price auction, at all values `x_1 ∈ (1, 2]` and `x_2 ∈ [0, 2]`. -/
theorem example_4_4_equilibrium (h : IsExample44 μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Ioc 1 2, Set.Icc 0 2] example44Bid := by
  have h1 := atomFamily_isEq one_pos ((isExample44_iff μ).1 h)
  have h3 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rwa [h3, ← example44Bid_eq] at h1

/-- **The atom in Example 4.4** (Krishna, p. 53): `X_2 = 0`, and hence a bid of `0` by bidder 2, has
probability `e⁻¹`. -/
theorem example_4_4_atom (h : IsExample44 μ) :
    (μ 1).real {t | example44Bid 1 t = 0} = Real.exp (-1) := by
  have h1 := (atomFamily_atom ((isExample44_iff μ).1 h)).2
  rw [example44Bid_eq]
  simpa using h1

/-- **Example 4.4 at the value `x_1 = 1`**: against `β_2` bidder 1 has no optimal bid at this value.
So the printed strategies are not an equilibrium if optimality is required at all values in `[1, 2]`
and ties are broken by a fair lottery. -/
theorem example_4_4_printed_false (h : IsExample44 μ) :
    ¬ IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Icc 1 2, Set.Icc 0 2] example44Bid := by
  have h0 := (isExample44_iff μ).1 h
  intro h1
  rw [example44Bid_eq, isAsymmetricEq_iff (firstPrice_isMeasurable 0)
    (atomBid_aemeasurable 1)] at h1
  obtain ⟨b, hb⟩ := atomFamily_no_best_reply one_pos h0 (atomBid 1 0 1)
  exact absurd (h1 0 1 (show (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 from ⟨le_rfl, one_le_two⟩) b)
    (not_le.2 hb)

/-- **The price distributions of Example 4.4** (Krishna, p. 53): `L(p) = p e^{p-1}` on `[0, 1]` in
the first-price auction; in the second-price auction `e^{p/2-1}` for `p ≤ 1` and
`(p - 1) + (2 - p) e^{p/2-1}` for `1 < p ≤ 2`. -/
theorem example_4_4_cdf (h : IsExample44 μ) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, (Measure.pi μ).real
      {y | max (example44Bid 0 (y 0)) (example44Bid 1 (y 1)) ≤ p} = p * Real.exp (p - 1)) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      Real.exp (p / 2 - 1)) ∧
    ∀ p ∈ Set.Ioc (1 : ℝ) 2, (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      (p - 1) + (2 - p) * Real.exp (p / 2 - 1) := by
  have h0 := (isExample44_iff μ).1 h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := atomFamily_first_cdf one_pos h0 (p := p) (by simpa using hp)
    rw [example44Bid_eq, h1]; simp
  · rw [priceCdf_second, h.2.eq ⟨hp.1, hp.2.trans one_le_two⟩, h.1 p]
    rcases hp.2.eq_or_lt with h1 | h1
    · rw [h1]; norm_num
    · rw [ite_eq_left h1]; ring
  · rw [priceCdf_second, h.2.eq ⟨by linarith [hp.1], hp.2⟩, h.1.eq ⟨hp.1.le, hp.2⟩]; ring

/-- `E[R^I] = 1 - e⁻¹`. -/
theorem example_4_4_first_revenue (h : IsExample44 μ) :
    (firstPrice (Fin 2) 0).expRevenue μ example44Bid = 1 - Real.exp (-1) := by
  rw [example44Bid_eq, atomFamily_first_revenue one_pos ((isExample44_iff μ).1 h)]
  have h1 : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p - (p - 1) * Real.exp (p - 1))
      (1 - (p / ((1 : ℕ) : ℝ)) ^ 1 * Real.exp (p - ((1 : ℕ) : ℝ))) p := fun p => by
    have h2 := (hasDerivAt_id p).sub_const 1
    refine ((hasDerivAt_id p).sub (h2.mul h2.exp)).congr_deriv ?_
    simp only [id_eq]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  push_cast
  norm_num

/-- `E[R^II] = 2e⁻¹ + 4e^{-1/2} - 5/2`. -/
theorem example_4_4_second_revenue (h : IsExample44 μ) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      2 * Real.exp (-1) + 4 * Real.exp (-(1 / 2)) - 5 / 2 := by
  rw [atomFamily_second_revenue one_pos ((isExample44_iff μ).1 h)]
  have hE : ∀ p : ℝ, HasDerivAt (fun p : ℝ => Real.exp (p / 2 - 1))
      (Real.exp (p / 2 - 1) * (1 / 2)) p := fun p =>
    (((hasDerivAt_id p).div_const 2).sub_const 1).exp
  have h1 : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p - 2 * Real.exp (p / 2 - 1))
      (1 - atomF₂ 1 p) p := fun p => by
    refine ((hasDerivAt_id p).sub ((hE p).const_mul 2)).congr_deriv ?_
    have : atomF₂ 1 p = Real.exp (p / 2 - 1) := by
      unfold atomF₂; congr 1; push_cast; ring
    rw [this]; ring
  have h2 : ∀ p : ℝ, HasDerivAt
      (fun p : ℝ => 2 * p - p ^ 2 / 2 - (8 - 2 * p) * Real.exp (p / 2 - 1))
      ((1 - atomF₁ 1 p) * (1 - atomF₂ 1 p)) p := fun p => by
    have h3 : HasDerivAt (fun p : ℝ => 8 - 2 * p) (-(2 * 1)) p :=
      ((hasDerivAt_id p).const_mul 2).const_sub 8
    refine ((((hasDerivAt_id p).const_mul 2).sub ((hasDerivAt_pow 2 p).div_const 2)).sub
      (h3.mul (hE p))).congr_deriv ?_
    have h4 : atomF₂ 1 p = Real.exp (p / 2 - 1) := by
      unfold atomF₂; congr 1; push_cast; ring
    have h5 : atomF₁ 1 p = p - 1 := by simp [atomF₁]
    rw [h4, h5]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    ((continuous_const.sub (atomF₂_continuous 1)).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h2 p)
    (((continuous_const.sub (atomF₁_continuous 1)).mul
      (continuous_const.sub (atomF₂_continuous 1))).intervalIntegrable _ _)]
  have h6 : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  have h7 : (((1 : ℕ) : ℝ) + 1) / 2 - 1 = 0 := by norm_num
  rw [h6, h7, Real.exp_zero, zero_div, zero_sub]
  push_cast
  ring_nf

theorem exp_neg_one_bounds : 0.36787944 < Real.exp (-1) ∧ Real.exp (-1) < 0.36787945 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-1)
  constructor <;> nlinarith

theorem exp_neg_half_bounds :
    0.60653 < Real.exp (-(1 / 2)) ∧ Real.exp (-(1 / 2)) < 0.606531 := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  have h3 : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (-(1 / 2))
  constructor <;> nlinarith

/-- **Example 4.4** (Krishna, pp. 52-53): with asymmetric bidders the expected revenue in a
second-price auction can exceed that in a first-price auction. Here `E[R^I] ≈ 0.632` and
`E[R^II] ≈ 0.662`, correct to three decimals. -/
theorem example_4_4 (h : IsExample44 μ) :
    |(firstPrice (Fin 2) 0).expRevenue μ example44Bid - 0.632| < 0.0005 ∧
      |(secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) - 0.662| < 0.0005 ∧
      (firstPrice (Fin 2) 0).expRevenue μ example44Bid <
        (secondPrice (Fin 2) 0).expRevenue μ fun _ x => x := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  obtain ⟨h3, h4⟩ := exp_neg_half_bounds
  rw [example_4_4_first_revenue h, example_4_4_second_revenue h, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-! ### Problem 4.3 -/

/-- The distributions of Problem 4.3 (Krishna, p. 58): `F_1(x) = (x - 1)²/4` on `[1, 3]` and
`F_2(x) = exp(2x/3 - 2)` on `[0, 3]`. -/
def IsProblem43 (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 1 3 (fun x => 1 / 4 * (x - 1) ^ 2) ∧
    HasCdfOn (μ 1) 0 3 fun x => Real.exp (2 / 3 * x - 2)

/-- The strategies of Problem 4.3: `β_1(x) = x - 1` and `β_2(x) = 2x/3`. -/
noncomputable def problem43Bid : Fin 2 → ℝ → ℝ := ![fun x => x - 1, fun x => 2 / 3 * x]

theorem atomF₁_two (x : ℝ) : atomF₁ 2 x = 1 / 4 * (x - 1) ^ 2 := by
  unfold atomF₁; push_cast; ring

theorem atomF₂_two (x : ℝ) : atomF₂ 2 x = Real.exp (2 / 3 * x - 2) := by
  unfold atomF₂; congr 1; push_cast; ring

theorem isProblem43_iff (μ : Fin 2 → Measure ℝ) : IsProblem43 μ ↔ IsAtomFamily 2 μ := by
  have h1 : atomF₁ 2 = fun x => 1 / 4 * (x - 1) ^ 2 := funext atomF₁_two
  have h2 : atomF₂ 2 = fun x => Real.exp (2 / 3 * x - 2) := funext atomF₂_two
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [IsProblem43, IsAtomFamily, h1, h2, h3]

theorem problem43Bid_eq : problem43Bid = atomBid 2 := by
  funext i
  fin_cases i
  · rfl
  · funext x
    change 2 / 3 * x = ((2 : ℕ) : ℝ) * x / (((2 : ℕ) : ℝ) + 1)
    push_cast; ring

/-- Laws as in Problem 4.3 exist. -/
theorem exists_isProblem43 :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsProblem43 μ := by
  simp only [isProblem43_iff]
  exact exists_isAtomFamily two_pos

/-- **Problem 4.3 (a)** (Krishna, p. 58): the strategies `β_1(x) = x - 1` and `β_2(x) = 2x/3` are an
equilibrium of the first-price auction, at all values `x_1 ∈ (1, 3]` and `x_2 ∈ [0, 3]`. -/
theorem problem_4_3_a (h : IsProblem43 μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Ioc 1 3, Set.Icc 0 3] problem43Bid := by
  have h1 := atomFamily_isEq two_pos ((isProblem43_iff μ).1 h)
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rwa [h3, ← problem43Bid_eq] at h1

/-- **Problem 4.3 (a) at the value `x_1 = 1`**: as in Example 4.4 bidder 1 has no optimal bid at
this value, so that the strategies are not an equilibrium if optimality is required on all of `[1,
3]`. -/
theorem problem_4_3_a_printed_false (h : IsProblem43 μ) :
    ¬ IsAsymmetricEq (firstPrice (Fin 2) 0) μ ![Set.Icc 1 3, Set.Icc 0 3] problem43Bid := by
  have h0 := (isProblem43_iff μ).1 h
  intro h1
  rw [problem43Bid_eq, isAsymmetricEq_iff (firstPrice_isMeasurable 0)
    (atomBid_aemeasurable 2)] at h1
  obtain ⟨b, hb⟩ := atomFamily_no_best_reply two_pos h0 (atomBid 2 0 1)
  exact absurd (h1 0 1 (show (1 : ℝ) ∈ Set.Icc (1 : ℝ) 3 from ⟨le_rfl, by norm_num⟩) b)
    (not_le.2 hb)

/-- The expected revenue of the first-price auction in Problem 4.3 is `3/2 + e⁻²/2`. -/
theorem problem_4_3_b_first (h : IsProblem43 μ) :
    (firstPrice (Fin 2) 0).expRevenue μ problem43Bid = 3 / 2 + Real.exp (-2) / 2 := by
  rw [problem43Bid_eq, atomFamily_first_revenue two_pos ((isProblem43_iff μ).1 h)]
  have h1 : ∀ p : ℝ, HasDerivAt
      (fun p : ℝ => p - 1 / 4 * ((p ^ 2 - 2 * p + 2) * Real.exp (p - 2)))
      (1 - (p / ((2 : ℕ) : ℝ)) ^ 2 * Real.exp (p - ((2 : ℕ) : ℝ))) p := fun p => by
    have h2 := ((hasDerivAt_id p).sub_const 2).exp
    have h3 : HasDerivAt (fun p : ℝ => p ^ 2 - 2 * p + 2) (((2 : ℕ) : ℝ) * p ^ (2 - 1) - 2 * 1) p :=
      ((hasDerivAt_pow 2 p).sub ((hasDerivAt_id p).const_mul 2)).add_const 2
    refine ((hasDerivAt_id p).sub ((h3.mul h2).const_mul (1 / 4))).congr_deriv ?_
    simp only [id_eq]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  push_cast
  rw [sub_self, Real.exp_zero, zero_sub]
  ring_nf

/-- The expected revenue of the second-price auction in Problem 4.3 is
`85/48 - (27/16) e^{-4/3} + (3/2) e⁻²`. -/
theorem problem_4_3_b_second (h : IsProblem43 μ) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      85 / 48 - 27 / 16 * Real.exp (-(4 / 3)) + 3 / 2 * Real.exp (-2) := by
  rw [atomFamily_second_revenue two_pos ((isProblem43_iff μ).1 h)]
  have hE : ∀ p : ℝ, HasDerivAt (fun p : ℝ => Real.exp (2 / 3 * p - 2))
      (Real.exp (2 / 3 * p - 2) * (2 / 3 * 1)) p := fun p =>
    (((hasDerivAt_id p).const_mul (2 / 3)).sub_const 2).exp
  have h1 : ∀ p : ℝ, HasDerivAt (fun p : ℝ => p - 3 / 2 * Real.exp (2 / 3 * p - 2))
      (1 - atomF₂ 2 p) p := fun p => by
    refine ((hasDerivAt_id p).sub ((hE p).const_mul (3 / 2))).congr_deriv ?_
    rw [atomF₂_two]; ring
  have h2 : ∀ p : ℝ, HasDerivAt
      (fun p : ℝ => p - (p - 1) ^ 3 / 12 -
        (-(3 / 8) * p ^ 2 + 15 / 8 * p - 27 / 16) * Real.exp (2 / 3 * p - 2))
      ((1 - atomF₁ 2 p) * (1 - atomF₂ 2 p)) p := fun p => by
    have h3 : HasDerivAt (fun p : ℝ => -(3 / 8) * p ^ 2 + 15 / 8 * p - 27 / 16)
        (-(3 / 8) * (((2 : ℕ) : ℝ) * p ^ (2 - 1)) + 15 / 8 * 1) p :=
      (((hasDerivAt_pow 2 p).const_mul _).add ((hasDerivAt_id p).const_mul _)).sub_const _
    have h4 : HasDerivAt (fun p : ℝ => (p - 1) ^ 3 / 12)
        (((3 : ℕ) : ℝ) * (p - 1) ^ (3 - 1) * 1 / 12) p :=
      (((hasDerivAt_id p).sub_const 1).pow 3).div_const 12
    refine (((hasDerivAt_id p).sub h4).sub (h3.mul (hE p))).congr_deriv ?_
    rw [atomF₂_two, atomF₁_two]
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h1 p)
    ((continuous_const.sub (atomF₂_continuous 2)).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => h2 p)
    (((continuous_const.sub (atomF₁_continuous 2)).mul
      (continuous_const.sub (atomF₂_continuous 2))).intervalIntegrable _ _)]
  have h6 : (2 : ℝ) / 3 * 1 - 2 = -(4 / 3) := by norm_num
  have h7 : (2 : ℝ) / 3 * (((2 : ℕ) : ℝ) + 1) - 2 = 0 := by norm_num
  have h8 : (2 : ℝ) / 3 * 0 - 2 = -2 := by norm_num
  rw [h6, h7, h8, Real.exp_zero]
  push_cast
  ring

/-- **Problem 4.3 (b)** (Krishna, p. 58): the expected revenue is higher in the first-price auction,
about `1.568` against `1.529`. -/
theorem problem_4_3_b (h : IsProblem43 μ) :
    |(firstPrice (Fin 2) 0).expRevenue μ problem43Bid - 1.568| < 0.0005 ∧
      |(secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) - 1.529| < 0.0005 ∧
      (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) <
        (firstPrice (Fin 2) 0).expRevenue μ problem43Bid := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  have h3 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have h4 : Real.exp (-2) < 0.135336 ∧ 0.135335 < Real.exp (-2) := by
    rw [h3]; constructor <;> nlinarith
  set y := Real.exp (-(1 / 3)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have h5 : y ^ 3 = Real.exp (-1) := by rw [hy, ← Real.exp_nat_mul]; norm_num
  have h6 : Real.exp (-(4 / 3)) = Real.exp (-1) * y := by rw [hy, ← Real.exp_add]; norm_num
  have h7 : 0.7165 < y := by
    by_contra! hn
    have := pow_le_pow_left₀ hy0.le hn 3
    rw [h5] at this
    norm_num at this
    linarith
  have h8 : y < 0.7166 := by
    by_contra! hn
    have := pow_le_pow_left₀ (by norm_num) hn 3
    rw [h5] at this
    norm_num at this
    linarith
  have h9 : 0.26358 < Real.exp (-(4 / 3)) ∧ Real.exp (-(4 / 3)) < 0.26363 := by
    rw [h6]; constructor <;> nlinarith
  rw [problem_4_3_b_first h, problem_4_3_b_second h, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith [h4.1, h4.2, h9.1, h9.2]

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 4.5: discrete values and mixed strategies

Krishna, *Auction Theory*, p. 58. Bidder 1 has the value `2`; the value of bidder 2 is `0` or `2`,
each with probability `1/2`. The equilibrium of the first-price auction is in mixed strategies
(`IsMixedEq`): a bidder draws his bid from a law that depends on his value.

* Bidder 1 draws his bid from the distribution function `1/(2 - b)` on `[0, 1]`, with an atom of
  size `1/2` at `0`.
* Bidder 2 with value `2` draws his bid from `b/(2 - b)` on `[0, 1]`. With value `0` he stays out.

`problem_4_5_a` shows that this is an equilibrium. `problem_4_5_b` compares the revenues: `1/2` in
the first-price auction, and `1` in the second-price auction.

It matters that bidder 2 stays out at the value `0`, by a bid below the reserve price `0`. If he
bids `0` instead, and ties are broken by a fair lottery, then the bid `0` of bidder 1 is no longer
optimal (`problem_4_5_a_tie`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Mixed strategies -/

/-- The bids `b` of bidder `i` and `c` of his rival. -/
noncomputable def bidPair (i : Fin 2) (b c : ℝ) : Fin 2 → ℝ := Function.update (fun _ => c) i b

/-- The expected payoff of bidder `i` with value `x` from the bid `b`, if the rival has a value with
law `m_j` and, at the value `t`, draws his bid from the law `K_j(t)`. -/
noncomputable def mixedPayoff (A : Format (Fin 2)) (m : Fin 2 → Measure ℝ)
    (K : Fin 2 → ℝ → Measure ℝ) (i : Fin 2) (x b : ℝ) : ℝ :=
  ∫ t, ∫ c, A.payoff (bidPair i b c) i x ∂(K (rival i) t) ∂(m (rival i))

/-- **Equilibrium in mixed strategies**: at every value `x ∈ T_i` the expected payoff from the
random bid is at least as high as from every bid `b`. -/
def IsMixedEq (A : Format (Fin 2)) (m : Fin 2 → Measure ℝ) (T : Fin 2 → Set ℝ)
    (K : Fin 2 → ℝ → Measure ℝ) : Prop :=
  ∀ i, ∀ x ∈ T i, ∀ b, mixedPayoff A m K i x b ≤ ∫ b', mixedPayoff A m K i x b' ∂(K i x)

/-- The expected revenue if the bids are drawn from mixed strategies. -/
noncomputable def mixedRevenue (A : Format (Fin 2)) (m : Fin 2 → Measure ℝ)
    (K : Fin 2 → ℝ → Measure ℝ) : ℝ :=
  ∫ x, ∫ t, ∫ b, ∫ c, A.revenueAt ![b, c] ∂(K 1 t) ∂(K 0 x) ∂(m 1) ∂(m 0)

theorem firstPrice_payoff_pair (r : ℝ) (i : Fin 2) (b c x : ℝ) :
    (firstPrice (Fin 2) r).payoff (bidPair i b c) i x = pairWin r b c * (x - b) := by
  rw [firstPrice_payoff, winProb_eq_pairWin, bidPair, Function.update_self,
    Function.update_of_ne (rival_ne i)]

/-- The probability of winning against a random bid with law `ν`. -/
theorem integral_pairWin {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 ≤ b) :
    ∫ c, pairWin 0 b c ∂ν = ν.real {c | c < b} + 1 / 2 * ν.real {c | c = b} := by
  have h3 : (fun c => pairWin 0 b c) = fun c => (Set.Iio b).indicator (fun _ => (1 : ℝ)) c +
      ({b} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) c := by
    funext c
    rcases lt_trichotomy c b with h | h | h
    · simp [pairWin_of_gt hb h, h, h.ne]
    · simp [h, pairWin_self hb]
    · simp [pairWin_of_lt h, not_lt.2 h.le, h.ne']
  rw [h3, integral_add ((integrable_const _).indicator measurableSet_Iio)
    ((integrable_const _).indicator (measurableSet_singleton b)),
    integral_indicator measurableSet_Iio, integral_indicator (measurableSet_singleton b),
    setIntegral_const, setIntegral_const]
  simp [mul_comm, Set.Iio]

/-- The size of the atom at the lower end of the support. -/
theorem HasCdfOn.atom {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {F : ℝ → ℝ}
    (h : HasCdfOn μ a b F) (hab : a ≤ b) (hb : F b = 1) : μ.real {a} = F a := by
  rw [← h.eq ⟨le_rfl, hab⟩]
  refine measureReal_congr ?_
  filter_upwards [h.ae_mem hab hb] with t ht
  exact propext ⟨fun h1 => le_of_eq h1, fun h1 => le_antisymm h1 ht.1⟩

/-! ### The equilibrium -/

/-- The laws of the values: `X_1 = 2`, and `X_2` is `0` or `2` with equal probabilities. -/
noncomputable def discreteLaws : Fin 2 → Measure ℝ :=
  ![Measure.dirac 2, (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 2]

/-- The mixed strategies: bidder 1 draws his bid from `ν₁`, bidder 2 draws it from `ν₂` at the value
`2`, and bids `z` at the other values. -/
noncomputable def discreteStrategy (ν₁ ν₂ : Measure ℝ) (z : ℝ) : Fin 2 → ℝ → Measure ℝ :=
  ![fun _ => ν₁, fun x => if x = 2 then ν₂ else Measure.dirac z]

/-- The laws of the bids: `1/(2 - b)` and `b/(2 - b)` on `[0, 1]`. -/
def IsProblem45 (ν₁ ν₂ : Measure ℝ) : Prop :=
  HasCdfOn ν₁ 0 1 (fun b => 1 / (2 - b)) ∧ HasCdfOn ν₂ 0 1 fun b => b / (2 - b)

theorem discrete_continuousOn :
    ContinuousOn (fun b : ℝ => 1 / (2 - b)) (Set.Icc 0 1) ∧
      ContinuousOn (fun b : ℝ => b / (2 - b)) (Set.Icc 0 1) := by
  have h : ∀ b ∈ Set.Icc (0 : ℝ) 1, 2 - b ≠ 0 := fun b hb => by linarith [hb.2]
  exact ⟨continuousOn_const.div (by fun_prop) h, continuousOn_id.div (by fun_prop) h⟩

/-- Such laws exist. -/
theorem exists_isProblem45 : ∃ ν₁ ν₂ : Measure ℝ,
    IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧ IsProblem45 ν₁ ν₂ := by
  obtain ⟨ν₁, h1, h1'⟩ := exists_hasCdfOn zero_le_one discrete_continuousOn.1
    (fun x hx y hy hxy => one_div_le_one_div_of_le (by linarith [hy.2]) (by linarith))
    (by norm_num) (by norm_num)
  obtain ⟨ν₂, h2, h2'⟩ := exists_hasCdfOn zero_le_one discrete_continuousOn.2
    (fun x hx y hy hxy => div_le_div₀ hy.1 hxy (by linarith [hy.2]) (by linarith))
    (by norm_num) (by norm_num)
  exact ⟨ν₁, ν₂, h1, h2, h1', h2'⟩

theorem integral_discrete_one (g : ℝ → ℝ) : ∫ t, g t ∂(discreteLaws 0) = g 2 :=
  integral_dirac g 2

theorem integral_discrete_two (g : ℝ → ℝ) :
    ∫ t, g t ∂(discreteLaws 1) = 1 / 2 * g 0 + 1 / 2 * g 2 := by
  change ∫ t, g t ∂((1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 2) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

variable {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]

omit [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] in
/-- The payoff of bidder 1 from a bid `b`. -/
theorem discrete_payoff_one (z b : ℝ) :
    mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 0 2 b =
      (1 / 2 * pairWin 0 b z + 1 / 2 * ∫ c, pairWin 0 b c ∂ν₂) * (2 - b) := by
  simp only [mixedPayoff, firstPrice_payoff_pair, rival_zero]
  rw [integral_discrete_two fun t => ∫ c, pairWin 0 b c * (2 - b) ∂(discreteStrategy ν₁ ν₂ z 1 t)]
  have h1 : discreteStrategy ν₁ ν₂ z 1 0 = Measure.dirac z :=
    ite_eq_right (show ¬ (0 : ℝ) = 2 by norm_num)
  have h2 : discreteStrategy ν₁ ν₂ z 1 2 = ν₂ := ite_eq_left rfl
  rw [h1, h2, integral_dirac, integral_mul_const]
  ring

omit [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] in
/-- The payoff of bidder 2 with value `x` from a bid `b`. -/
theorem discrete_payoff_two (z x b : ℝ) :
    mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 x b =
      (∫ c, pairWin 0 b c ∂ν₁) * (x - b) := by
  simp only [mixedPayoff, firstPrice_payoff_pair, rival_one]
  rw [integral_discrete_one fun t => ∫ c, pairWin 0 b c * (x - b) ∂(discreteStrategy ν₁ ν₂ z 0 t)]
  exact integral_mul_const _ _

omit [IsProbabilityMeasure ν₁] in
/-- Winning against the bids of bidder 2: `b/(2 - b)` for `b ∈ [0, 1]`. -/
theorem discrete_win_two (h : IsProblem45 ν₁ ν₂) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ c, pairWin 0 b c ∂ν₂ = b / (2 - b) := by
  have h1 : ν₂.real {c | c = b} = 0 := by
    change ν₂.real {b} = 0
    rcases hb.1.eq_or_lt with h2 | h2
    · rw [← h2, h.2.atom zero_le_one (by norm_num)]; norm_num
    · exact h.2.singleton discrete_continuousOn.2 h2 hb.2
  rw [integral_pairWin hb.1, (win_le_cdf (g := fun c => c) aemeasurable_id b).2 h1]
  exact h.2.eq hb

omit [IsProbabilityMeasure ν₂] in
/-- Winning against the bids of bidder 1: `1/(2 - b)` for `b ∈ (0, 1]`. -/
theorem discrete_win_one (h : IsProblem45 ν₁ ν₂) {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ c, pairWin 0 b c ∂ν₁ = 1 / (2 - b) := by
  have h1 : ν₁.real {c | c = b} = 0 := h.1.singleton discrete_continuousOn.1 hb.1 hb.2
  rw [integral_pairWin hb.1.le, (win_le_cdf (g := fun c => c) aemeasurable_id b).2 h1]
  exact h.1.eq ⟨hb.1.le, hb.2⟩

theorem integral_pairWin_mem (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) :
    ∫ c, pairWin 0 b c ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun c => pairWin_nonneg _ _ _, ?_⟩
  have h1 : Integrable (fun c => pairWin 0 b c) ν := Integrable.of_bound
    ((measurable_pairWin 0).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pairWin_nonneg _ _ _)]; exact pairWin_le_one _ _ _)
  simpa using integral_mono h1 (integrable_const 1) fun c => pairWin_le_one 0 b c

/-- Against the rival's strategy no bid of a bidder with value `2` yields more than `1`. -/
theorem discrete_payoff_le (h : IsProblem45 ν₁ ν₂) {z : ℝ} (b : ℝ) :
    mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 0 2 b ≤ 1 ∧
      mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 2 b ≤ 1 := by
  rw [discrete_payoff_one, discrete_payoff_two]
  have p1 := pairWin_le_one 0 b z
  have p0 := pairWin_nonneg 0 b z
  have q1 := integral_pairWin_mem ν₁ b
  have q2 := integral_pairWin_mem ν₂ b
  rcases lt_or_ge b 0 with hb | hb
  · simp [pairWin_of_lt_reserve hb]
  rcases le_or_gt b 1 with hb1 | hb1
  · have h2b : (0 : ℝ) < 2 - b := by linarith
    constructor
    · rw [discrete_win_two h ⟨hb, hb1⟩]
      have h3 : (1 / 2 * pairWin 0 b z + 1 / 2 * (b / (2 - b))) * (2 - b) ≤
          (1 / 2 * 1 + 1 / 2 * (b / (2 - b))) * (2 - b) :=
        mul_le_mul_of_nonneg_right (by linarith) h2b.le
      refine h3.trans (le_of_eq ?_)
      field_simp
      ring
    · rcases hb.eq_or_lt with h3 | h3
      · rw [← h3, integral_pairWin le_rfl]
        have h4 := (win_le_cdf (ν := ν₁) (g := fun c => c) aemeasurable_id 0).1
        have h5 : ν₁.real {c | c ≤ 0} = 1 / (2 - 0) := h.1.eq ⟨le_rfl, zero_le_one⟩
        rw [h5] at h4
        linarith
      · rw [discrete_win_one h ⟨h3, hb1⟩, one_div, inv_mul_cancel₀ h2b.ne']
  · rcases le_or_gt b 2 with hb2 | hb2
    · constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]
    · constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]

/-- **Problem 4.5 (a)** (Krishna, p. 58): the mixed strategies are an equilibrium of the first-price
auction. Bidder 2 stays out at the value `0`, that is, he makes a bid `z < 0`. -/
theorem problem_4_5_a (h : IsProblem45 ν₁ ν₂) {z : ℝ} (hz : z < 0) :
    IsMixedEq (firstPrice (Fin 2) 0) discreteLaws ![{2}, {0, 2}] (discreteStrategy ν₁ ν₂ z) := by
  have hcdf1 := h.1.ae_mem zero_le_one (by norm_num)
  have hcdf2 := h.2.ae_mem zero_le_one (by norm_num)
  intro i
  fin_cases i
  · intro x hx b
    change x ∈ ({2} : Set ℝ) at hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine (discrete_payoff_le h b).1.trans (le_of_eq ?_)
    change 1 = ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
      (discreteStrategy ν₁ ν₂ z) 0 2 b' ∂ν₁
    have h1 : ∀ᵐ b' ∂ν₁, mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
        (discreteStrategy ν₁ ν₂ z) 0 2 b' = 1 := by
      filter_upwards [hcdf1] with b' hb'
      have h2b : (2 : ℝ) - b' ≠ 0 := by linarith [hb'.2]
      rw [discrete_payoff_one, discrete_win_two h hb', pairWin_of_gt hb'.1 (hz.trans_le hb'.1)]
      field_simp
      ring
    rw [integral_congr_ae h1]; simp
  · intro x hx b
    change x ∈ ({0, 2} : Set ℝ) at hx
    rcases hx with hx | hx
    · subst hx
      have h1 : discreteStrategy ν₁ ν₂ z 1 0 = Measure.dirac z :=
        ite_eq_right (show ¬ (0 : ℝ) = 2 by norm_num)
      change mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 0 b ≤
        ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) 1 0 b'
          ∂(discreteStrategy ν₁ ν₂ z 1 0)
      rw [h1, integral_dirac, discrete_payoff_two, discrete_payoff_two]
      simp only [pairWin_of_lt_reserve hz, integral_zero, zero_mul]
      rcases lt_or_ge b 0 with hb | hb
      · simp [pairWin_of_lt_reserve hb]
      · exact mul_nonpos_of_nonneg_of_nonpos (integral_pairWin_mem ν₁ b).1 (by linarith)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine (discrete_payoff_le h b).2.trans (le_of_eq ?_)
      have h1 : discreteStrategy ν₁ ν₂ z 1 2 = ν₂ := ite_eq_left rfl
      change 1 = ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
        (discreteStrategy ν₁ ν₂ z) 1 2 b' ∂(discreteStrategy ν₁ ν₂ z 1 2)
      rw [h1]
      have h0 : ∀ᵐ b' ∂ν₂, b' ≠ 0 := by
        have h2 := h.2.atom zero_le_one (by norm_num)
        rw [zero_div, measureReal_eq_zero_iff] at h2
        exact measure_eq_zero_iff_ae_notMem.1 h2
      have h2 : ∀ᵐ b' ∂ν₂, mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
          (discreteStrategy ν₁ ν₂ z) 1 2 b' = 1 := by
        filter_upwards [hcdf2, h0] with b' hb' hb0
        have h2b : (2 : ℝ) - b' ≠ 0 := by linarith [hb'.2]
        rw [discrete_payoff_two, discrete_win_one h ⟨lt_of_le_of_ne hb'.1 (Ne.symm hb0), hb'.2⟩,
          one_div, inv_mul_cancel₀ h2b]
      rw [integral_congr_ae h2]; simp

/-- **The role of ties in Problem 4.5**: if bidder 2 bids `0` at the value `0`, and ties are broken
by a fair lottery, then the same strategies are not an equilibrium. -/
theorem problem_4_5_a_tie (h : IsProblem45 ν₁ ν₂) :
    ¬ IsMixedEq (firstPrice (Fin 2) 0) discreteLaws ![{2}, {0, 2}]
      (discreteStrategy ν₁ ν₂ 0) := by
  intro heq
  have h1 : mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ 0) 0 2 1 ≤
      ∫ b', mixedPayoff (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ 0) 0 2 b'
        ∂ν₁ := heq 0 2 rfl 1
  rw [discrete_payoff_one, discrete_win_two h ⟨zero_le_one, le_rfl⟩,
    pairWin_of_gt zero_le_one zero_lt_one] at h1
  have h2 : ∀ᵐ b' ∂ν₁, mixedPayoff (firstPrice (Fin 2) 0) discreteLaws
      (discreteStrategy ν₁ ν₂ 0) 0 2 b' =
        1 - ({0} : Set ℝ).indicator (fun _ => (1 / 2 : ℝ)) b' := by
    filter_upwards [h.1.ae_mem zero_le_one (by norm_num)] with b' hb'
    have h2b : (2 : ℝ) - b' ≠ 0 := by linarith [hb'.2]
    rw [discrete_payoff_one, discrete_win_two h hb']
    rcases hb'.1.eq_or_lt with h3 | h3
    · rw [← h3, pairWin_self le_rfl, Set.indicator_of_mem (Set.mem_singleton (0 : ℝ))]; norm_num
    · rw [pairWin_of_gt hb'.1 h3, Set.indicator_of_notMem (show b' ∉ ({0} : Set ℝ) from h3.ne')]
      field_simp
      ring
  rw [integral_congr_ae h2, integral_sub (integrable_const _)
    ((integrable_const _).indicator (measurableSet_singleton 0)),
    integral_indicator (measurableSet_singleton 0), setIntegral_const,
    h.1.atom zero_le_one (by norm_num)] at h1
  norm_num at h1

/-! ### Revenue -/

omit [IsProbabilityMeasure ν₂] in
/-- The expected bid of bidder 1 is `1 - log 2`. -/
theorem discrete_mean_bid (h : IsProblem45 ν₁ ν₂) : ∫ b, b ∂ν₁ = 1 - Real.log 2 := by
  have h0 := h.1.ae_mem zero_le_one (by norm_num)
  rw [integral_eq_cdf (Y := fun b => b) aemeasurable_id zero_le_one (h0.mono fun t ht => ht.1)
    (h0.mono fun t ht => ht.2)]
  have h1 : ∫ t in (0 : ℝ)..1, (1 - ν₁.real {y | y ≤ t}) = ∫ t in (0 : ℝ)..1, (1 - 1 / (2 - t)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have : ν₁.real {y | y ≤ t} = 1 / (2 - t) := h.1.eq ht
      simp only [this]
  rw [h1]
  have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t + Real.log (2 - t))
      (1 - 1 / (2 - t)) t := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h3 : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    refine ((hasDerivAt_id t).add (((hasDerivAt_id t).const_sub 2).log h3)).congr_deriv ?_
    simp only [id_eq]
    ring
  have h4 : ContinuousOn (fun t : ℝ => 1 - 1 / (2 - t)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.sub discrete_continuousOn.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h4.intervalIntegrable]
  norm_num

/-- If both bidders have the value `2`, the expected price is `log 2`. -/
theorem discrete_mean_max (h : IsProblem45 ν₁ ν₂) :
    ∫ b, ∫ c, max b c ∂ν₂ ∂ν₁ = Real.log 2 := by
  have h0 := h.1.ae_mem zero_le_one (by norm_num)
  have h0' := h.2.ae_mem zero_le_one (by norm_num)
  have a1 : ∀ᵐ z ∂(ν₁.prod ν₂), z.1 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae h0
  have a2 : ∀ᵐ z ∂(ν₁.prod ν₂), z.2 ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae h0'
  have hm : Measurable fun z : ℝ × ℝ => max z.1 z.2 := measurable_fst.max measurable_snd
  have hint : Integrable (fun z : ℝ × ℝ => max z.1 z.2) (ν₁.prod ν₂) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (by
      filter_upwards [a1, a2] with z b1 b2
      rw [Real.norm_eq_abs, abs_of_nonneg (b1.1.trans (le_max_left _ _))]
      exact max_le b1.2 b2.2)
  rw [← integral_prod _ hint, integral_eq_cdf hm.aemeasurable zero_le_one
    (a1.mono fun z b => b.1.trans (le_max_left _ _))
    (by filter_upwards [a1, a2] with z b1 b2 using max_le b1.2 b2.2)]
  have h1 : ∫ t in (0 : ℝ)..1, (1 - (ν₁.prod ν₂).real {z | max z.1 z.2 ≤ t}) =
      ∫ t in (0 : ℝ)..1, (1 - t / (2 - t) ^ 2) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h2 : {z : ℝ × ℝ | max z.1 z.2 ≤ t} = Set.Iic t ×ˢ Set.Iic t := by
        ext z; simp [Prod.le_def]
      have h3 : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
      simp only [h2]
      rw [measureReal_prod_prod, h.1.eq ht, h.2.eq ht]
      field_simp
  rw [h1]
  have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => t - (2 / (2 - t) + Real.log (2 - t))) (1 - t / (2 - t) ^ 2) t := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h3 : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h4 : HasDerivAt (fun t : ℝ => 2 - t) (-1) t := (hasDerivAt_id t).const_sub 2
    refine ((hasDerivAt_id t).sub (((hasDerivAt_const t (2 : ℝ)).div h4 h3).add
      (h4.log h3))).congr_deriv ?_
    field_simp
    ring
  have h4 : ContinuousOn (fun t : ℝ => 1 - t / (2 - t) ^ 2) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.sub (continuousOn_id.div (by fun_prop) fun t ht => ?_)
    exact pow_ne_zero 2 (by linarith [ht.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h4.intervalIntegrable]
  norm_num

/-- **Problem 4.5 (b)**, first-price auction: the expected revenue in the mixed equilibrium is
`1/2`. -/
theorem problem_4_5_b_first (h : IsProblem45 ν₁ ν₂) {z : ℝ} (hz : z < 0) :
    mixedRevenue (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) = 1 / 2 := by
  have h0 := h.1.ae_mem zero_le_one (by norm_num)
  have h0' := h.2.ae_mem zero_le_one (by norm_num)
  have h1 : discreteStrategy ν₁ ν₂ z 1 0 = Measure.dirac z :=
    ite_eq_right (show ¬ (0 : ℝ) = 2 by norm_num)
  have h2 : discreteStrategy ν₁ ν₂ z 1 2 = ν₂ := ite_eq_left rfl
  have h3 : ∀ x, discreteStrategy ν₁ ν₂ z 0 x = ν₁ := fun _ => rfl
  unfold mixedRevenue
  rw [integral_discrete_one, integral_discrete_two, h1, h2, h3]
  -- bidder 2 stays out
  have h4 : ∫ b, ∫ c, (firstPrice (Fin 2) 0).revenueAt ![b, c] ∂(Measure.dirac z) ∂ν₁ =
      ∫ b, b ∂ν₁ := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with b hb
    rw [integral_dirac]
    simp only [Format.revenueAt, Fin.sum_univ_two, firstPrice_payment, winProb_eq_pairWin,
      rival_zero, rival_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pairWin_of_gt hb.1 (hz.trans_le hb.1), pairWin_of_lt_reserve hz]
    ring
  have h5 : ∫ b, ∫ c, (firstPrice (Fin 2) 0).revenueAt ![b, c] ∂ν₂ ∂ν₁ =
      ∫ b, ∫ c, max b c ∂ν₂ ∂ν₁ := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with b hb
    refine integral_congr_ae ?_
    filter_upwards [h0'] with c hc
    exact revenueAt_first (Fin.forall_fin_two.2 ⟨hb.1, hc.1⟩)
  rw [h4, h5, discrete_mean_bid h, discrete_mean_max h]
  ring

/-- **Problem 4.5 (b)**, second-price auction: with truthful bidding the expected revenue is `1`. -/
theorem problem_4_5_b_second :
    (secondPrice (Fin 2) 0).expRevenue discreteLaws (fun _ x => x) = 1 := by
  have hp1 : IsProbabilityMeasure (discreteLaws 1) := by
    refine ⟨?_⟩
    change ((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac 2 : Measure ℝ) Set.univ = 1
    simp [ENNReal.inv_two_add_inv_two]
  have hp : ∀ i, IsProbabilityMeasure (discreteLaws i) := by
    intro i
    fin_cases i
    · exact Measure.dirac.isProbabilityMeasure
    · exact hp1
  have h1 : (secondPrice (Fin 2) 0).expRevenue discreteLaws (fun _ x => x) =
      ∫ z, min z.1 z.2 ∂((discreteLaws 0).prod (discreteLaws 1)) := by
    have h2 := integral_pair (μ := discreteLaws) 0 (g := fun z => min z.1 z.2)
      (measurable_fst.min measurable_snd).aestronglyMeasurable
    rw [rival_zero] at h2
    rw [← h2]
    have hae : ∀ i, ∀ᵐ t ∂(discreteLaws i), (0 : ℝ) ≤ t := by
      intro i
      fin_cases i
      · exact (ae_dirac_iff measurableSet_Ici).2 (by norm_num)
      · change ∀ᵐ t ∂((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
          (1 / 2 : ENNReal) • Measure.dirac 2), (0 : ℝ) ≤ t
        exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure
          ((ae_dirac_iff measurableSet_Ici).2 le_rfl) _, Measure.ae_smul_measure
          ((ae_dirac_iff measurableSet_Ici).2 (by norm_num)) _⟩
    refine integral_congr_ae ?_
    filter_upwards [ae_pi_bounds (p := fun _ t => 0 ≤ t) hae] with y hy
    exact revenueAt_second fun i => hy i
  have hprod : (discreteLaws 0).prod (discreteLaws 1) =
      (discreteLaws 1).map (Prod.mk 2) := Measure.dirac_prod 2
  rw [h1, hprod, integral_map measurable_prodMk_left.aemeasurable
    (measurable_fst.min measurable_snd).aestronglyMeasurable,
    integral_discrete_two fun t => min 2 t]
  norm_num

/-- **Problem 4.5 (b)** (Krishna, p. 58): the expected revenue is lower in the first-price auction,
`1/2` against `1`. -/
theorem problem_4_5_b (h : IsProblem45 ν₁ ν₂) {z : ℝ} (hz : z < 0) :
    mixedRevenue (firstPrice (Fin 2) 0) discreteLaws (discreteStrategy ν₁ ν₂ z) <
      (secondPrice (Fin 2) 0).expRevenue discreteLaws fun _ x => x := by
  rw [problem_4_5_b_first h hz, problem_4_5_b_second]; norm_num

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Efficiency with asymmetric bidders

Krishna, *Auction Theory*, §4.3.3 (p. 53), Proposition 4.5.

* `proposition_4_5_second`: truthful bidding in a second-price auction allocates the object
  efficiently, for any number of bidders and any laws of the values.
* `proposition_4_5_first`: if the value distributions of the two bidders differ, then in every
  equilibrium of the first-price auction the bidder with the lower value wins outright with positive
  probability.
* `proposition_4_5_iff`: an equilibrium of the first-price auction is efficient iff the two
  distributions are the same; in that case the strategies are the same (`firstPriceEq_symmetric`).

The book infers `β_1 ≠ β_2` from the fact that the distributions differ. The missing argument is
`firstPriceEq_F_eq`: by (4.17), equal strategies make the distributions of the bids satisfy the same
differential equation with the same value at `b̄`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- **Proposition 4.5** (Krishna, p. 53), first part: with asymmetrically distributed private values
the second-price auction, in which it is optimal to bid one's value (`claim_4_3_a`), allocates the
object efficiently. Any number of bidders and any nonnegative values are allowed. -/
theorem proposition_4_5_second {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x) :
    (secondPrice ι 0).IsEfficient μ fun _ x => x := by
  have h1 : ∀ᵐ x ∂(Measure.pi μ), ∀ i, 0 ≤ x i := ae_all_iff.2 fun i => ae_pi_of_ae (h0 i)
  filter_upwards [h1] with x hx
  exact ⟨⟨Classical.arbitrary ι, hx _⟩, fun i hi =>
    (mem_winners.1 (winProb_pos_iff.1 hi)).2⟩

variable {D : Fin 2 → ValueDist} {β : Fin 2 → ℝ → ℝ} {w : Fin 2 → ℝ}

/-- If the two distributions are the same, so are the supports. -/
theorem width_eq_of_F_eq (hw : ∀ i, (D i).ω = (w i : EReal)) (hF : (D 0).F = (D 1).F) :
    w 0 = w 1 := by
  have key : ∀ i j, (D i).F = (D j).F → w j ≤ w i := fun i j hij => by
    by_contra! hn
    have h1 := (D j).F_lt_one (x := w i) (by rw [hw]; exact_mod_cast hn)
    rw [← hij, (D i).F_eq_one (by rw [hw])] at h1
    exact lt_irrefl _ h1
  exact le_antisymm (key 1 0 hF.symm) (key 0 1 hF)

/-- **Equal strategies force equal distributions**: if in an equilibrium of the first-price auction
both bidders use the same strategy at all values in both supports, then the values have the same
distribution. -/
theorem firstPriceEq_F_eq (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β)
    (he : ∀ x, 0 < x → x < w 0 → x < w 1 → β 0 x = β 1 x) : (D 0).F = (D 1).F := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htop := equation_4_16 hw hβ h 0 1
  -- the supports are the same
  have hle : ∀ i j, j ≠ i → (∀ x, 0 < x → x < w i → x < w j → β i x = β j x) → w j ≤ w i := by
    intro i j hij he'
    by_contra! hn
    have hwi : w i ∈ Set.Ioc 0 (w i) := ⟨width_pos hw i, le_rfl⟩
    have hwj : w i ∈ Set.Ioc 0 (w j) := ⟨width_pos hw i, hn.le⟩
    have hs : Set.Ioo 0 (w i) ∈ 𝓝[<] (w i) := Ioo_mem_nhdsLT hwi.1
    have h1 : Tendsto (β i) (𝓝[<] (w i)) (𝓝 (β i (w i))) :=
      (firstPriceEq_continuousOn hw hβ h i _ hwi).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset hs Set.Ioo_subset_Ioc_self))
    have h2 : Tendsto (β j) (𝓝[<] (w i)) (𝓝 (β j (w i))) :=
      (firstPriceEq_continuousOn hw hβ h j _ hwj).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset hs fun t ht => ⟨ht.1, ht.2.le.trans hn.le⟩))
    have h3 : β i (w i) = β j (w i) := tendsto_nhds_unique (h1.congr' (by
      filter_upwards [hs] with t ht using he' t ht.1 ht.2 (ht.2.trans hn))) h2
    have h4 := firstPriceEq_strictMonoOn hw hβ h j hwj ⟨width_pos hw j, le_rfl⟩ hn
    rw [← h3, equation_4_16 hw hβ h i j] at h4
    exact lt_irrefl _ h4
  have hww : w 0 = w 1 := le_antisymm (hle 1 0 h01 fun x h1 h2 h3 => (he x h1 h3 h2).symm)
    (hle 0 1 h01.symm he)
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  set B := β 0 (w 0) with hB
  have hφeq : ∀ b ∈ Set.Ioo 0 B, φ 0 b = φ 1 b := fun b hb => by
    obtain ⟨m, e⟩ := firstPriceEq_inverse_mem hw hβ h hφ 0 ⟨hb.1, hb.2.le⟩
    have hlt : φ 0 b < w 0 := lt_of_le_of_ne m.2 fun e' => by
      rw [e'] at e; exact hb.2.ne' e
    have h1 := he _ m.1 hlt (hww ▸ hlt)
    rw [e] at h1
    conv_rhs => rw [h1]
    exact (hφ 1 _ (hww ▸ m)).symm
  obtain ⟨k1, k2, k3⟩ := aggression_log_ratio hw hβ h hφ h01.symm
  have hBpos : 0 < B := firstPriceEq_bid_pos hw hβ h 0 ⟨width_pos hw 0, le_rfl⟩
  have hzero : ∀ b ∈ Set.Ioc 0 B, (D 0).F (φ 0 b) = (D 1).F (φ 1 b) := fun b hb => by
    have hsub : Set.Icc b B ⊆ Set.Ioc 0 B := fun t ht => ⟨hb.1.trans_le ht.1, ht.2⟩
    have h3 : ∀ t ∈ Set.Ioo b B, HasDerivAt
        (fun b => Real.log ((D 0).F (φ 0 b)) - Real.log ((D 1).F (φ 1 b))) 0 t := fun t ht => by
      have ht' : t ∈ Set.Ioo 0 B := ⟨hb.1.trans ht.1, ht.2⟩
      refine (k3 t ht').congr_deriv ?_
      rw [hφeq t ht', sub_self]
    have h5 : MonotoneOn (fun b => Real.log ((D 0).F (φ 0 b)) - Real.log ((D 1).F (φ 1 b)))
        (Set.Icc b B) := monotoneOn_of_deriv_nonneg (convex_Icc b B) (k1.mono hsub)
      (by rw [interior_Icc]
          exact fun t ht => (h3 t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun t ht => (h3 t ht).deriv.ge)
    have h6 : AntitoneOn (fun b => Real.log ((D 0).F (φ 0 b)) - Real.log ((D 1).F (φ 1 b)))
        (Set.Icc b B) := antitoneOn_of_deriv_nonpos (convex_Icc b B) (k1.mono hsub)
      (by rw [interior_Icc]
          exact fun t ht => (h3 t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; exact fun t ht => (h3 t ht).deriv.le)
    have h7 := le_antisymm (h5 ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
      (h6 ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
    simp only [← hB] at k2
    simp only [k2] at h7
    exact Real.log_injOn_pos (aggression_F_pos hw hβ h hφ 0 hb)
      (aggression_F_pos hw hβ h hφ 1 (by rw [← htop]; exact hb)) (sub_eq_zero.1 h7)
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [(D 0).F_eq_zero hx, (D 1).F_eq_zero hx]
  rcases le_or_gt (w 0) x with hx2 | hx2
  · rw [(D 0).F_eq_one (by rw [hw]; exact_mod_cast hx2),
      (D 1).F_eq_one (by rw [hw, ← hww]; exact_mod_cast hx2)]
  · have m0 : x ∈ Set.Ioc 0 (w 0) := ⟨hx, hx2.le⟩
    have m1 : x ∈ Set.Ioc 0 (w 1) := hww ▸ m0
    have h1 := hzero (β 0 x) ⟨firstPriceEq_bid_pos hw hβ h 0 m0,
      firstPriceEq_monotoneOn hw hβ h 0 m0 ⟨width_pos hw 0, le_rfl⟩ hx2.le⟩
    rw [hφ 0 x m0, he x hx hx2 (hww ▸ hx2), hφ 1 x m1] at h1
    exact h1

/-- If the values have the same distribution, then every equilibrium of the first-price auction with
two bidders is symmetric. -/
theorem firstPriceEq_symmetric (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (hF : (D 0).F = (D 1).F) :
    ∀ x ∈ Set.Ioc 0 (w 0), β 0 x = β 1 x := by
  have hww := width_eq_of_F_eq hw hF
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hw hβ h
  have hFF : ∀ i j, (D i).F = (D j).F := fun i j => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact hF | exact hF.symm
  have hW : ∀ i j, w i = w j := fun i j => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact hww | exact hww.symm
  have key : ∀ i j, j ≠ i → ∀ c ∈ Set.Ioc 0 (β i (w i)), φ j c ≤ φ i c := by
    intro i j hij c hc
    by_contra! hn
    have htop := equation_4_16 hw hβ h i j
    set B := β i (w i) with hB
    set g : ℝ → ℝ := fun t => φ j t - φ i t with hg
    have hgB : g B = 0 := by
      simp only [hg]
      rw [firstPriceEq_inverse_top hw hφ i, htop, firstPriceEq_inverse_top hw hφ j, hW i j,
        sub_self]
    have hgc : ContinuousOn g (Set.Icc c B) := by
      have k1 := firstPriceEq_inverse_continuousOn hw hβ h hφ j
      rw [← htop] at k1
      exact (k1.sub (firstPriceEq_inverse_continuousOn hw hβ h hφ i)).mono
        fun t ht => ⟨hc.1.trans_le ht.1, ht.2⟩
    set S : Set ℝ := {t | t ∈ Set.Icc c B ∧ g t ≤ 0} with hS
    have hBS : B ∈ S := ⟨⟨hc.2, le_rfl⟩, hgB.le⟩
    have hbdd : BddBelow S := ⟨c, fun t ht => ht.1.1⟩
    have hclosed : IsClosed S :=
      hgc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
    have hd := hclosed.csInf_mem ⟨B, hBS⟩ hbdd
    set d := sInf S
    have hcd : c < d := lt_of_le_of_ne hd.1.1 fun e => by
      have : g c ≤ 0 := by rw [e]; exact hd.2
      exact absurd (sub_nonpos.1 this) (not_le.2 hn)
    have hbefore : ∀ t ∈ Set.Ioo c d, φ i t < φ j t := fun t ht => by
      by_contra! hle
      exact absurd (csInf_le hbdd (show t ∈ S from
        ⟨⟨ht.1.le, ht.2.le.trans hd.1.2⟩, sub_nonpos.2 hle⟩)) (not_le.2 ht.2)
    have h1 := aggression_strictAntiOn hw hβ h hφ hij hc.1 hd.1.2 hbefore ⟨le_rfl, hcd.le⟩
      ⟨hcd.le, le_rfl⟩ hcd
    have hdI : d ∈ Set.Ioc 0 B := ⟨hc.1.trans hcd, hd.1.2⟩
    have h2 := (D i).F_mono (sub_nonpos.1 hd.2)
    have Fi := aggression_F_pos hw hβ h hφ i hdI
    have Fj := aggression_F_pos hw hβ h hφ j (b := d) (by rw [← htop]; exact hdI)
    have Fic := aggression_F_pos hw hβ h hφ i hc
    have Fjc := aggression_F_pos hw hβ h hφ j (b := c) (by rw [← htop]; exact hc)
    have h3 : Real.log ((D j).F (φ j d)) ≤ Real.log ((D i).F (φ i d)) :=
      Real.log_le_log Fj (by rw [hFF j i]; exact h2)
    have h4 : Real.log ((D i).F (φ i c)) ≤ Real.log ((D j).F (φ j c)) :=
      Real.log_le_log Fic (by rw [hFF i j]; exact (D j).F_mono hn.le)
    simp only at h1
    linarith
  intro x hx
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hb : β 0 x ∈ Set.Ioc 0 (β 0 (w 0)) := ⟨firstPriceEq_bid_pos hw hβ h 0 hx,
    firstPriceEq_monotoneOn hw hβ h 0 hx ⟨width_pos hw 0, le_rfl⟩ hx.2⟩
  have hb1 : β 0 x ∈ Set.Ioc 0 (β 1 (w 1)) := by rw [equation_4_16 hw hβ h 1 0]; exact hb
  have h1 := le_antisymm (key 1 0 h01 _ hb1) (key 0 1 h01.symm _ hb)
  have h2 := (firstPriceEq_inverse_mem hw hβ h hφ 1 hb1).2
  rw [← h1, hφ 0 x hx] at h2
  exact h2.symm

/-- An interval of values has positive probability. -/
theorem law_Ioo_pos (hw : ∀ i, (D i).ω = (w i : EReal)) (i : Fin 2) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ w i) : 0 < (D i).law (Set.Ioo a b) := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hxn⟩ := exists_mem_Ioo_of_ae (hw i) (measure_eq_zero_iff_ae_notMem.1 h0) ha hab hb
  exact hxn hx

/-- **Proposition 4.5** (Krishna, p. 53), second part: if the values of the two bidders have
different distributions, then in every equilibrium of the first-price auction there is a positive
probability that a bidder wins for sure although his value is strictly lower than that of his
rival. -/
theorem proposition_4_5_first (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) (hF : (D 0).F ≠ (D 1).F) :
    0 < (@Measure.pi (Fin 2) (fun _ => ℝ) _ _ fun i => (D i).law)
      {x | ∃ i, x i < x (rival i) ∧ winProb 0 (fun j => β j (x j)) i = 1} := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  obtain ⟨x, hx0, hxw, hne⟩ : ∃ x, 0 < x ∧ (∀ i, x < w i) ∧ β 0 x ≠ β 1 x := by
    by_contra! hn
    exact hF (firstPriceEq_F_eq hw hβ h fun x h0 h1 h2 => hn x h0 fun i => by
      fin_cases i <;> assumption)
  -- bidder `i` bids more at `x` than his rival
  obtain ⟨i, hi⟩ : ∃ i, β (rival i) x < β i x := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨1, h1⟩
    · exact ⟨0, h1⟩
  set j := rival i with hj
  have hcont : ∀ k, ContinuousAt (β k) x := fun k =>
    (firstPriceEq_continuousOn hw hβ h k).continuousAt (Ioc_mem_nhds hx0 (hxw k))
  obtain ⟨m, hm1, hm2⟩ := exists_between hi
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (((hcont j).eventually (gt_mem_nhds hm1)).and ((hcont i).eventually (lt_mem_nhds hm2)))
  set δ := min (ε / 2) (min (x / 2) ((w j - x) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity)
    (by linarith [hxw j]))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδx : δ ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδw : δ ≤ (w j - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hpos : 0 < (Measure.pi fun k => (D k).law)
      (Set.univ.pi fun k => if k = i then Set.Ioo (x - δ) x else Set.Ioo x (x + δ)) := by
    rw [Measure.pi_pi]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => pos_iff_ne_zero.1 ?_)
    rcases eq_or_eq_rival i k with rfl | hk
    · simp only [↓reduceIte]
      exact law_Ioo_pos hw _ (by linarith) (by linarith) (hxw _).le
    · have hki : k ≠ i := by rw [hk]; exact rival_ne i
      simp only [hki, ↓reduceIte]
      refine law_Ioo_pos hw _ hx0.le (by linarith) ?_
      rw [hk, ← hj]; linarith
  refine hpos.trans_le (measure_mono fun y hy => ?_)
  rw [Set.mem_univ_pi] at hy
  have hyi := hy i
  have hyj := hy j
  simp only [↓reduceIte] at hyi
  simp only [hj, rival_ne i, ↓reduceIte] at hyj
  have h1 := (hball (y := y (rival i)) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyj.1, hyj.2])).1
  have h2 := (hball (y := y i) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyi.1, hyi.2])).2
  refine ⟨i, hyi.2.trans hyj.1, ?_⟩
  rw [winProb_eq_pairWin]
  refine pairWin_of_gt ?_ (h1.trans h2)
  exact (firstPriceEq_bounds hw hβ h (rival_ne i) ⟨by linarith [hyi.1],
    hyi.2.le.trans (hxw i).le⟩).1

/-- **Proposition 4.5** (Krishna, p. 53) as an equivalence: an equilibrium of the first-price
auction with two bidders allocates the object efficiently iff the two value distributions are the
same. -/
theorem proposition_4_5_iff (hw : ∀ i, (D i).ω = (w i : EReal))
    (hβ : ∀ i, AEMeasurable (β i) (D i).law) (h : IsFirstPriceEq D β) :
    (firstPrice (Fin 2) 0).IsEfficient (fun i => (D i).law) β ↔ (D 0).F = (D 1).F := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  constructor
  · intro heff
    by_contra hF
    refine (proposition_4_5_first hw hβ h hF).ne' ?_
    refine measure_mono_null ?_ (ae_iff.1 heff)
    rintro x ⟨i, hi, hwin⟩ hx
    exact absurd (hx.2 i (by
      change 0 < winProb 0 (fun j => β j (x j)) i
      rw [hwin]; exact one_pos) (rival i)) (not_le.2 hi)
  · intro hF
    have hww := width_eq_of_F_eq hw hF
    have hsym := firstPriceEq_symmetric hw hβ h hF
    have hall : ∀ᵐ x ∂(Measure.pi fun i => (D i).law), ∀ i, x i ∈ Set.Ioo 0 (w i) :=
      ae_all_iff.2 fun i => ae_pi_of_ae (μ := fun i => (D i).law) (ae_mem_Ioo hw i)
    filter_upwards [hall] with x hx
    have hx0 : ∀ i, x i ∈ Set.Ioc 0 (w 0) := fun i => by
      refine ⟨(hx i).1, ?_⟩
      have := (hx i).2.le
      fin_cases i
      · exact this
      · rw [hww]; exact this
    have hall0 : ∀ i, β i (x i) = β 0 (x i) := fun i => by
      fin_cases i
      · rfl
      · exact (hsym _ (hx0 1)).symm
    refine ⟨⟨0, (firstPriceEq_bid_pos hw hβ h 0 (hx0 0)).le⟩, fun i hi j => ?_⟩
    have h1 := (mem_winners.1 (winProb_pos_iff.1 hi)).2 j
    simp only [hall0] at h1
    exact ((firstPriceEq_strictMonoOn hw hβ h 0).le_iff_le (hx0 j) (hx0 i)).1 h1

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Solutions of the differential equations are equilibria

Krishna, *Auction Theory*, p. 47: a solution `(φ_1, φ_2)` of the system (4.18), together with the
boundary conditions `φ_i(0) = 0` and `φ_i(b̄) = ω_i`, is an equilibrium of the asymmetric
first-price auction. `equation_4_18_sufficient` proves this against all alternative bids.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {D : Fin 2 → ValueDist} {w : Fin 2 → ℝ} {φ β : Fin 2 → ℝ → ℝ} {B : ℝ}

/-- A solution of (4.18) is strictly increasing. -/
theorem solution_strictMonoOn (hw : ∀ i, (D i).ω = (w i : EReal))
    (hc : ∀ i, ContinuousOn (φ i) (Set.Icc 0 B))
    (hm : ∀ i, ∀ b ∈ Set.Ioo 0 B, b < φ i b ∧ φ i b < w i)
    (hd : ∀ i j, j ≠ i → ∀ b ∈ Set.Ioo 0 B, HasDerivAt (φ j)
      ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b) (j : Fin 2) :
    StrictMonoOn (φ j) (Set.Icc 0 B) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 B) (hc j) fun b hb => ?_
  rw [interior_Icc] at hb
  rw [(hd (rival j) j (rival_ne j).symm b hb).deriv]
  have h1 := hm j b hb
  have h2 := hm (rival j) b hb
  have hS : φ j b ∈ openSupport (D j).ω := by
    rw [hw, openSupport_coe]; exact ⟨hb.1.trans h1.1, h1.2⟩
  have := (D j).F_pos (hb.1.trans h1.1)
  have := (D j).f_pos_of_mem hS
  have := sub_pos.2 h2.1
  positivity

/-- **p. 47** (Krishna): a solution of the system (4.18) with the boundary conditions `φ_i(0) = 0`
and `φ_i(b̄) = ω_i` is an equilibrium of the first-price auction: the strategies `β_i = φ_i⁻¹` are
optimal at all values `x ∈ [0, ω_i]` against all bids. -/
theorem equation_4_18_sufficient (hw : ∀ i, (D i).ω = (w i : EReal)) (hB : 0 < B)
    (hc : ∀ i, ContinuousOn (φ i) (Set.Icc 0 B)) (h0 : ∀ i, φ i 0 = 0) (h1 : ∀ i, φ i B = w i)
    (hm : ∀ i, ∀ b ∈ Set.Ioo 0 B, b < φ i b ∧ φ i b < w i)
    (hd : ∀ i j, j ≠ i → ∀ b ∈ Set.Ioo 0 B, HasDerivAt (φ j)
      ((D j).F (φ j b) / (D j).f (φ j b) * (1 / (φ i b - b))) b)
    (hβ : ∀ i, ∀ b ∈ Set.Icc 0 B, β i (φ i b) = b) :
    (∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i))) ∧ IsFirstPriceEq D β := by
  have hφm := solution_strictMonoOn hw hc hm hd
  have hsurj : ∀ i, ∀ x ∈ Set.Icc 0 (w i), ∃ b ∈ Set.Icc 0 B, φ i b = x := fun i x hx => by
    have := intermediate_value_Icc hB.le (hc i)
    rw [h0, h1] at this
    exact this hx
  have hβm : ∀ i, StrictMonoOn (β i) (Set.Icc 0 (w i)) := fun i x hx y hy hxy => by
    obtain ⟨b, hb, rfl⟩ := hsurj i x hx
    obtain ⟨c, hc', rfl⟩ := hsurj i y hy
    rw [hβ i b hb, hβ i c hc']
    exact ((hφm i).lt_iff_lt hb hc').1 hxy
  have hS : ∀ i, closedSupport (D i).ω = Set.Icc 0 (w i) := fun i => by
    rw [hw, closedSupport_coe]
  have hβm' : ∀ i, StrictMonoOn (β i) (closedSupport (D i).ω) := fun i => by
    rw [hS]; exact hβm i
  have hmeas : ∀ i, AEMeasurable (β i) (D i).law := fun i =>
    aemeasurable_of_monotoneOn (hβm' i).monotoneOn
  refine ⟨hβm, (isFirstPriceEq_iff hmeas).2 fun i j hij x hx b => ?_⟩
  have hlaw := (D j).isProbabilityMeasure_law
  rw [hS] at hx
  have hrange : ∀ k, ∀ b ∈ Set.Icc 0 B, φ k b ∈ Set.Icc 0 (w k) := fun k b hb => by
    rw [← h0 k, ← h1 k]
    exact ⟨(hφm k).monotoneOn (Set.left_mem_Icc.2 hB.le) hb hb.1,
      (hφm k).monotoneOn hb (Set.right_mem_Icc.2 hB.le) hb.2⟩
  have hwin : ∀ b ∈ Set.Icc 0 B, bidWin (D j) (β j) b = (D j).F (φ j b) := fun b hb => by
    have h2 := law_lt_of_strictMonoOn (hβm' j) (z := φ j b) (by rw [hS]; exact hrange j b hb)
    have h3 := law_eq_zero_of_strictMonoOn (hβm' j) b
    rw [hβ j b hb] at h2
    rw [bidWin, h2, measureReal_def, h3]
    simp
  obtain ⟨c, hcB, rfl⟩ := hsurj i x hx
  set x := φ i c
  have hgood : bidProfit (D j) (β j) x (β i x) = (D j).F (φ j c) * (x - c) := by
    rw [hβ i c hcB, bidProfit_of_nonneg _ _ _ hcB.1, hwin c hcB]
  have hcx : c ≤ x := by
    rcases hcB.1.eq_or_lt with h2 | h2
    · rw [← h2]; exact hx.1
    · rcases hcB.2.eq_or_lt with h3 | h3
      · have hlim : Tendsto (φ i) (𝓝[<] B) (𝓝 (φ i B)) :=
          ((hc i) B (Set.right_mem_Icc.2 hB.le)).tendsto.mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hB) Set.Ioo_subset_Icc_self))
        have h4 := le_of_tendsto_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hlim
          (mem_of_superset (Ioo_mem_nhdsLT hB) fun t ht => (hm i t ht).1.le)
        rw [← h3] at h4
        exact h4
      · exact (hm i c ⟨h2, h3⟩).1.le
  rw [hgood]
  set g : ℝ → ℝ := fun b => (D j).F (φ j b) * (x - b) with hg
  have hgc : ContinuousOn g (Set.Icc 0 B) :=
    ((D j).F_continuous.comp_continuousOn (hc j)).mul (continuousOn_const.sub continuousOn_id)
  have hgd : ∀ b ∈ Set.Ioo 0 B,
      HasDerivAt g ((D j).F (φ j b) * (x - φ i b) / (φ i b - b)) b := fun b hb => by
    have h2 := hm j b hb
    have hSj : φ j b ∈ openSupport (D j).ω := by
      rw [hw, openSupport_coe]; exact ⟨hb.1.trans h2.1, h2.2⟩
    have h3 := (((D j).hasDerivAt_F hSj).comp b (hd i j hij b hb)).mul
      ((hasDerivAt_const b x).sub (hasDerivAt_id b))
    refine h3.congr_deriv ?_
    have h4 := ((D j).f_pos_of_mem hSj).ne'
    have h5 := (sub_pos.2 (hm i b hb).1).ne'
    have h6 : ((fun _ : ℝ => x) - (id : ℝ → ℝ)) b = x - b := rfl
    rw [h6]
    simp only [Function.comp_apply]
    field_simp
    ring
  rcases lt_or_ge b 0 with hb | hb
  · rw [bidProfit_of_neg _ _ _ hb]
    exact mul_nonneg ((D j).F_nonneg _) (sub_nonneg.2 hcx)
  rcases le_or_gt b B with hbB | hbB
  · rw [bidProfit_of_nonneg _ _ _ hb, hwin b ⟨hb, hbB⟩]
    change g b ≤ g c
    rcases le_total b c with hbc | hbc
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
        (hgc.mono (Set.Icc_subset_Icc_right hcB.2)) ?_ ?_ ⟨hb, hbc⟩ ⟨hcB.1, le_rfl⟩ hbc
      · rw [interior_Icc]
        exact fun t ht =>
          (hgd t ⟨ht.1, ht.2.trans_le hcB.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht' : t ∈ Set.Ioo 0 B := ⟨ht.1, ht.2.trans_le hcB.2⟩
        rw [(hgd t ht').deriv]
        exact div_nonneg (mul_nonneg ((D j).F_nonneg _) (sub_nonneg.2
          ((hφm i).monotoneOn ⟨ht'.1.le, ht'.2.le⟩ hcB ht.2.le))) (sub_pos.2 (hm i t ht').1).le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc c B)
        (hgc.mono (Set.Icc_subset_Icc_left hcB.1)) ?_ ?_ ⟨le_rfl, hcB.2⟩ ⟨hbc, hbB⟩ hbc
      · rw [interior_Icc]
        exact fun t ht =>
          (hgd t ⟨hcB.1.trans_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht' : t ∈ Set.Ioo 0 B := ⟨hcB.1.trans_lt ht.1, ht.2⟩
        rw [(hgd t ht').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ((D j).F_nonneg _)
          (sub_nonpos.2 ((hφm i).monotoneOn hcB ⟨ht'.1.le, ht'.2.le⟩ ht.1.le)))
          (sub_pos.2 (hm i t ht').1).le
  · have h2 : g B ≤ g c := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c B)
        (hgc.mono (Set.Icc_subset_Icc_left hcB.1)) ?_ ?_ ⟨le_rfl, hcB.2⟩ ⟨hcB.2, le_rfl⟩ hcB.2
      · rw [interior_Icc]
        exact fun t ht =>
          (hgd t ⟨hcB.1.trans_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht' : t ∈ Set.Ioo 0 B := ⟨hcB.1.trans_lt ht.1, ht.2⟩
        rw [(hgd t ht').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ((D j).F_nonneg _)
          (sub_nonpos.2 ((hφm i).monotoneOn hcB ⟨ht'.1.le, ht'.2.le⟩ ht.1.le)))
          (sub_pos.2 (hm i t ht').1).le
    refine le_trans ?_ h2
    have h3 : (D j).F (φ j B) = 1 := (D j).F_eq_one (by rw [h1, hw])
    rw [bidProfit_of_nonneg _ _ _ hb]
    simp only [hg, h3, one_mul]
    have h4 := bidWin_nonneg (D j) (β j) b
    have h5 := bidWin_le_one (hmeas j) b
    rcases le_total 0 (x - b) with h6 | h6
    · nlinarith
    · have h7 : x ≤ w i := hx.2
      by_cases h8 : 0 ≤ x - B
      · exact (mul_nonpos_of_nonneg_of_nonpos h4 h6).trans h8
      · -- a win at a loss is certain, so that a higher bid only costs more
        have h9 : bidWin (D j) (β j) b = 1 := by
          refine le_antisymm h5 ?_
          have h10 := bidWin_mono (hmeas j) hbB.le
          rwa [hwin B ⟨hB.le, le_rfl⟩, h3] at h10
        rw [h9]; linarith

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Linear equilibria with asymmetric power distributions

An explicit instance of the hypotheses of Krishna, *Auction Theory*, §4.3.1 (pp. 46-49), with
distributions that are not uniform. Let `a_1, a_2 > 0`, and let

`F_i(x) = (x/ω_i)^{a_i}` on `[0, ω_i]`, with `ω_i = 1 + 1/a_j`.

Then `β_i(x) = x/ω_i` is an equilibrium of the first-price auction (`power_isEq`), and the bids of
bidder `i` have the distribution function `b^{a_i}` on `[0, 1]`. For `a_1 > a_2` the distributions
satisfy (4.19) (`power_dominance`), so that all hypotheses of Proposition 4.4 hold together.
`power_common_support` is an instance of (4.19) with `ω_1 = ω_2`.
-/

namespace Krishna.Extensions

open Filter Topology Krishna.Foundations

/-- The distribution `F(x) = (x/w)^a` on `[0, w]`. -/
noncomputable def widePower (a w : ℝ) (ha : 0 < a) (hw : 0 < w) : ValueDist :=
  ValueDist.ofCDF (w : EReal) (by exact_mod_cast hw) (fun x => (x / w) ^ a)
    (fun x => a / w * (x / w) ^ (a - 1))
    (fun x hx => by
      refine (((hasDerivAt_id x).div_const w).rpow_const (p := a)
        (Or.inl (div_pos hx.1 hw).ne')).congr_deriv ?_
      simp only [id_eq]
      ring)
    (fun _ hx => mul_pos (div_pos ha hw) (Real.rpow_pos_of_pos (div_pos hx.1 hw) _))
    (continuousOn_const.mul ((continuousOn_id.div_const w).rpow_const fun _ hx =>
      Or.inl (div_pos hx.1 hw).ne'))
    (by
      have h := ((Real.continuous_rpow_const ha.le).comp (continuous_id.div_const w)).tendsto 0
      simp only [Function.comp_def, id_eq, zero_div, Real.zero_rpow ha.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds)
    (by
      have h := ((Real.continuous_rpow_const ha.le).comp (continuous_id.div_const w)).tendsto w
      simp only [Function.comp_def, id_eq, div_self hw.ne', Real.one_rpow] at h
      rw [upperEnd_coe]
      exact h.mono_left nhdsWithin_le_nhds)

theorem widePower_ω {a w : ℝ} (ha : 0 < a) (hw : 0 < w) : (widePower a w ha hw).ω = (w : EReal) :=
  rfl

/-- `F/f = x/a` for the power distributions. -/
theorem widePower_ratio {a w : ℝ} (ha : 0 < a) (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioo 0 w) :
    (widePower a w ha hw).F x = (x / w) ^ a ∧
      (widePower a w ha hw).F x / (widePower a w ha hw).f x = x / a ∧
      (widePower a w ha hw).f x / (widePower a w ha hw).F x = a / x := by
  have hm : x ∈ openSupport (w : EReal) := by rwa [openSupport_coe]
  have h1 : (widePower a w ha hw).F x = (x / w) ^ a := ValueDist.ofCDF_F _ _ _ _ _ hm
  have h2 : (widePower a w ha hw).f x = a / w * (x / w) ^ (a - 1) :=
    ValueDist.ofCDF_f _ _ _ _ _ hm
  have hq : 0 < x / w := div_pos hx.1 hw
  have h3 := (Real.rpow_pos_of_pos hq a).ne'
  have hx0 := hx.1.ne'
  refine ⟨h1, ?_, ?_⟩ <;> rw [h1, h2, Real.rpow_sub_one hq.ne'] <;> field_simp

/-- The highest values `ω_i = 1 + 1/a_j`. -/
noncomputable def powerTop (a : Fin 2 → ℝ) (i : Fin 2) : ℝ := 1 + 1 / a (rival i)

theorem powerTop_gt {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) (i : Fin 2) : 1 < powerTop a i := by
  have := one_div_pos.2 (ha (rival i))
  unfold powerTop; linarith

/-- The two value distributions. -/
noncomputable def powerPair (a : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) (i : Fin 2) : ValueDist :=
  widePower (a i) (powerTop a i) (ha i) (zero_lt_one.trans (powerTop_gt ha i))

/-- **An equilibrium with power distributions**: for `F_i(x) = (x/ω_i)^{a_i}` and `ω_i = 1 + 1/a_j`
the strategies `β_i(x) = x/ω_i` solve (4.17) and are an equilibrium of the first-price auction. -/
theorem power_isEq {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IsFirstPriceEq (powerPair a ha) fun i x => x / powerTop a i := by
  have hw : ∀ i, 0 < powerTop a i := fun i => zero_lt_one.trans (powerTop_gt ha i)
  refine (equation_4_18_sufficient (w := powerTop a) (B := 1) (φ := fun i b => powerTop a i * b)
    (fun i => rfl) one_pos (fun i => by fun_prop) (fun i => mul_zero _) (fun i => mul_one _)
    (fun i b hb => ⟨?_, ?_⟩) (fun i j hij b hb => ?_) (fun i b _ => ?_)).2
  · nlinarith [powerTop_gt ha i, hb.1]
  · nlinarith [hw i, hb.2]
  · have h1 : powerTop a j * b ∈ Set.Ioo 0 (powerTop a j) :=
      ⟨mul_pos (hw j) hb.1, by nlinarith [hw j, hb.2]⟩
    have h2 := (widePower_ratio (ha j) (hw j) h1).2.1
    have h3 : powerTop a i * b - b = b / a j := by
      rw [powerTop, show rival i = j from ((eq_or_eq_rival i j).resolve_left hij).symm]; ring
    refine ((hasDerivAt_id b).const_mul (powerTop a j)).congr_deriv ?_
    change _ = (widePower (a j) (powerTop a j) (ha j) (hw j)).F (powerTop a j * b) /
      (widePower (a j) (powerTop a j) (ha j) (hw j)).f (powerTop a j * b) *
        (1 / (powerTop a i * b - b))
    rw [h2, h3]
    have := hb.1.ne'
    have := (ha j).ne'
    field_simp
  · exact mul_div_cancel_left₀ b (hw i).ne'

/-- For `a_1 > a_2` the distribution of bidder 1 dominates in terms of the reverse hazard rate,
(4.19), with `ω_1 > ω_2`. -/
theorem power_dominance {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) (h : a 1 < a 0) :
    StrictlyReverseHazardDominates (powerPair a ha 0) (powerPair a ha 1) (powerTop a 0)
      (powerTop a 1) := by
  have h1 : powerTop a 1 ≤ powerTop a 0 := by
    simp only [powerTop, rival_zero, rival_one]
    exact add_le_add_right (one_div_le_one_div_of_le (ha 1) h.le) 1
  refine ⟨h1, fun x hx => ?_⟩
  change (widePower (a 1) _ (ha 1) _).f x / (widePower (a 1) _ (ha 1) _).F x <
    (widePower (a 0) _ (ha 0) _).f x / (widePower (a 0) _ (ha 0) _).F x
  rw [(widePower_ratio (ha 1) _ hx).2.2,
    (widePower_ratio (ha 0) _ ⟨hx.1, hx.2.trans_le h1⟩).2.2]
  exact div_lt_div_of_pos_right h hx.1

/-- An instance of (4.19) with the common support `[0, 1]`: `F_1(x) = x²` and `F_2(x) = x`. -/
theorem power_common_support :
    StrictlyReverseHazardDominates (widePower 2 1 two_pos one_pos)
      (widePower 1 1 one_pos one_pos) 1 1 := by
  refine ⟨le_rfl, fun x hx => ?_⟩
  rw [(widePower_ratio one_pos one_pos hx).2.2, (widePower_ratio two_pos one_pos hx).2.2]
  exact div_lt_div_of_pos_right one_lt_two hx.1

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problem 4.4: an asymmetric first-price auction with a reserve price

Krishna, *Auction Theory*, p. 58. The value of bidder 1 is uniform on `[0, 2]`, that of bidder 2
uniform on `[3/2, 5/2]`, and the reserve price is `1`. The strategies `β_1(x) = x/2 + 1/2` and
`β_2(x) = x/2 + 1/4` are an equilibrium (`problem_4_4`): at every value in the closed supports no
other bid is better, including bids below the reserve price, with which a bidder stays out. At the
values below `1` bidder 1 bids less than the reserve price, and stays out.
-/

namespace Krishna.Extensions

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-- The distributions of Problem 4.4: uniform on `[0, 2]` and uniform on `[3/2, 5/2]`. -/
def IsProblem44 (μ : Fin 2 → Measure ℝ) : Prop :=
  HasCdfOn (μ 0) 0 2 (fun x => x / 2) ∧ HasCdfOn (μ 1) (3 / 2) (5 / 2) fun x => x - 3 / 2

/-- The strategies of Problem 4.4: `β_1(x) = x/2 + 1/2` and `β_2(x) = x/2 + 1/4`. -/
noncomputable def problem44Bid : Fin 2 → ℝ → ℝ := ![fun x => x / 2 + 1 / 2, fun x => x / 2 + 1 / 4]

/-- Laws as in Problem 4.4 exist. -/
theorem exists_isProblem44 :
    ∃ μ : Fin 2 → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧ IsProblem44 μ := by
  obtain ⟨μ₁, h1, h1'⟩ := exists_hasCdfOn (a := 0) (b := 2) (F := fun x => x / 2) (by norm_num)
    (by fun_prop) (fun x _ y _ hxy => div_le_div_of_nonneg_right hxy (by norm_num))
    (by norm_num) (by norm_num)
  obtain ⟨μ₂, h2, h2'⟩ := exists_hasCdfOn (a := 3 / 2) (b := 5 / 2) (F := fun x => x - 3 / 2)
    (by norm_num) (by fun_prop) (fun x _ y _ hxy => sub_le_sub_right hxy _)
    (by norm_num) (by norm_num)
  refine ⟨![μ₁, μ₂], fun i => ?_, h1', h2'⟩
  fin_cases i
  · exact h1
  · exact h2

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem problem44Bid_aemeasurable (i : Fin 2) : AEMeasurable (problem44Bid i) (μ i) := by
  fin_cases i
  · exact ((measurable_id.div_const 2).add_const _).aemeasurable
  · exact ((measurable_id.div_const 2).add_const _).aemeasurable

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The bids of bidder 1: `H_1(b) = b - 1/2` for `b ∈ [1, 3/2]`. -/
theorem problem44_cdf_one (h : IsProblem44 μ) {b : ℝ} (hb : b ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    (μ 0).real {t | problem44Bid 0 t ≤ b} = b - 1 / 2 := by
  have h1 : {t | problem44Bid 0 t ≤ b} = Set.Iic (2 * b - 1) := by
    ext t; change t / 2 + 1 / 2 ≤ b ↔ t ≤ 2 * b - 1; constructor <;> intro h <;> linarith
  rw [h1, h.1.eq ⟨by linarith [hb.1], by linarith [hb.2]⟩]; ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The bids of bidder 2: `H_2(b) = 2b - 2` for `b ∈ [1, 3/2]`. -/
theorem problem44_cdf_two (h : IsProblem44 μ) {b : ℝ} (hb : b ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    (μ 1).real {t | problem44Bid 1 t ≤ b} = 2 * b - 2 := by
  have h1 : {t | problem44Bid 1 t ≤ b} = Set.Iic (2 * b - 1 / 2) := by
    ext t; change t / 2 + 1 / 4 ≤ b ↔ t ≤ 2 * b - 1 / 2; constructor <;> intro h <;> linarith
  rw [h1, h.2.eq ⟨by linarith [hb.1], by linarith [hb.2]⟩]; ring

/-- **Problem 4.4** (Krishna, p. 58): with the reserve price `1` the strategies
`β_1(x) = x/2 + 1/2` and `β_2(x) = x/2 + 1/4` are an equilibrium of the first-price auction, at all
values in `[0, 2]` and `[3/2, 5/2]` and against all alternative bids. -/
theorem problem_4_4 (h : IsProblem44 μ) :
    IsAsymmetricEq (firstPrice (Fin 2) 1) μ ![Set.Icc 0 2, Set.Icc (3 / 2) (5 / 2)]
      problem44Bid := by
  rw [isAsymmetricEq_iff (firstPrice_isMeasurable 1) problem44Bid_aemeasurable]
  intro i
  fin_cases i
  · intro x hx b
    change x ∈ Set.Icc (0 : ℝ) 2 at hx
    change (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 0 x b ≤
      (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 0 x (x / 2 + 1 / 2)
    -- the equilibrium payoff
    have hval : (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 0 x (x / 2 + 1 / 2) =
        if x < 1 then 0 else (x - 1) ^ 2 / 2 := by
      split_ifs with h1
      · exact firstPrice_interimPayoff_out _ _ _ (by linarith)
      rcases (not_lt.1 h1).eq_or_lt with h2 | h2
      · rw [← h2, firstPrice_interimPayoff_two problem44Bid_aemeasurable 0 1 (by norm_num)]
        norm_num
      · rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 0 x (by linarith), rival_zero,
          (win_le_cdf (problem44Bid_aemeasurable 1) _).2,
          problem44_cdf_two h ⟨by linarith, by linarith [hx.2]⟩]
        · ring
        · have h3 : {t | problem44Bid 1 t = x / 2 + 1 / 2} = {x + 1 / 2} := by
            ext t; change t / 2 + 1 / 4 = x / 2 + 1 / 2 ↔ t = x + 1 / 2
            constructor <;> intro h <;> linarith
          rw [h3]
          exact h.2.singleton (by fun_prop) (by linarith) (by linarith [hx.2])
    rw [hval]
    have hV : 0 ≤ if x < 1 then 0 else (x - 1) ^ 2 / 2 := by split_ifs <;> positivity
    rcases lt_or_ge b 1 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV
    rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 0 x hb, rival_zero]
    rcases le_or_gt b x with hbx | hbx
    · have h1 := (win_le_cdf (ν := μ 1) (problem44Bid_aemeasurable 1) b).1
      have h2 : (μ 1).real {t | problem44Bid 1 t ≤ b} ≤ 2 * b - 2 := by
        rcases le_or_gt b (3 / 2) with h3 | h3
        · exact (problem44_cdf_two h ⟨hb, h3⟩).le
        · exact measureReal_le_one.trans (by linarith)
      refine (mul_le_mul_of_nonneg_right (h1.trans h2) (sub_nonneg.2 hbx)).trans ?_
      rw [ite_eq_right (not_lt.2 (hb.trans hbx))]
      nlinarith [sq_nonneg (2 * b - x - 1)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV
  · intro x hx b
    change x ∈ Set.Icc (3 / 2 : ℝ) (5 / 2) at hx
    change (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 1 x b ≤
      (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 1 x (x / 2 + 1 / 4)
    have hval : (firstPrice (Fin 2) 1).interimPayoff μ problem44Bid 1 x (x / 2 + 1 / 4) =
        (x / 2 - 1 / 4) ^ 2 := by
      rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 1 x (by linarith [hx.1]),
        rival_one, (win_le_cdf (problem44Bid_aemeasurable 0) _).2,
        problem44_cdf_one h ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      · ring
      · have h3 : {t | problem44Bid 0 t = x / 2 + 1 / 4} = {x - 1 / 2} := by
          ext t; change t / 2 + 1 / 2 = x / 2 + 1 / 4 ↔ t = x - 1 / 2
          constructor <;> intro h <;> linarith
        rw [h3]
        exact h.1.singleton (by fun_prop) (by linarith [hx.1]) (by linarith [hx.2])
    rw [hval]
    have hV : 0 ≤ (x / 2 - 1 / 4) ^ 2 := sq_nonneg _
    rcases lt_or_ge b 1 with hb | hb
    · rw [firstPrice_interimPayoff_out _ _ _ hb]; exact hV
    rw [firstPrice_interimPayoff_two problem44Bid_aemeasurable 1 x hb, rival_one]
    rcases le_or_gt b x with hbx | hbx
    · have h1 := (win_le_cdf (ν := μ 0) (problem44Bid_aemeasurable 0) b).1
      have h2 : (μ 0).real {t | problem44Bid 0 t ≤ b} ≤ b - 1 / 2 := by
        rcases le_or_gt b (3 / 2) with h3 | h3
        · exact (problem44_cdf_one h ⟨hb, h3⟩).le
        · exact measureReal_le_one.trans (by linarith)
      refine (mul_le_mul_of_nonneg_right (h1.trans h2) (sub_nonneg.2 hbx)).trans ?_
      nlinarith [sq_nonneg (2 * b - x - 1 / 2)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hV

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Asymmetric uniform distributions

Krishna, *Auction Theory*, §4.3.1 (pp. 49-51). The value of bidder `i` is uniformly distributed on
`[0, ω_i]`. No order of `ω_1` and `ω_2` is assumed.

* `equation_4_20` to `equation_4_25`: the steps of the book, as necessary conditions for the inverse
  bidding strategies `φ_1, φ_2` of an arbitrary measurable equilibrium.
* `equation_4_27_equilibrium`: the strategies (4.27) are an equilibrium against all deviations.
* `equation_4_27_unique` (footnote 2, p. 50): every equilibrium in measurable strategies agrees with
  (4.27) at all positive values. At the value `0` a bidder can also stay out.

Formula (4.27) is `0/0` if `ω_1 = ω_2`, and at `x = 0`. We use `x / (1 + √(1 - k_i x²))`
(`uniformBid`), which is the same for `k_i ≠ 0` and `x ≠ 0` (`equation_4_27`) and equals `x / 2` in
the symmetric case (`uniformBid_symmetric`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- The constant `k_i = 1/ω_i² - 1/ω_j²` of (4.26). -/
noncomputable def uniformK (w : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  1 / w i ^ 2 - 1 / w (rival i) ^ 2

/-- The highest bid `ω₁ω₂ / (ω₁ + ω₂)` of (4.22). -/
noncomputable def uniformTop (w : Fin 2 → ℝ) : ℝ := w 0 * w 1 / (w 0 + w 1)

/-- The inverse bidding strategy `2b / (1 + k_i b²)` of (4.25). -/
noncomputable def uniformInverse (w : Fin 2 → ℝ) (i : Fin 2) (b : ℝ) : ℝ :=
  2 * b / (1 + uniformK w i * b ^ 2)

/-- The bidding strategy (4.27), written as `x / (1 + √(1 - k_i x²))`. -/
noncomputable def uniformBid (w : Fin 2 → ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  x / (1 + √(1 - uniformK w i * x ^ 2))

/-- The two uniform distributions. -/
noncomputable def uniformPair (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 2) : ValueDist :=
  ValueDist.uniformDist (w i) (hw i)

variable {w : Fin 2 → ℝ}

theorem uniformPair_ω (hw : ∀ i, 0 < w i) (i : Fin 2) :
    (uniformPair w hw i).ω = (w i : EReal) := rfl

theorem uniformK_rival (w : Fin 2 → ℝ) (i : Fin 2) : uniformK w (rival i) = -uniformK w i := by
  unfold uniformK; rw [rival_rival]; ring

theorem uniformTop_eq (w : Fin 2 → ℝ) (i : Fin 2) :
    uniformTop w = w i * w (rival i) / (w i + w (rival i)) := by
  rcases eq_or_eq_rival 0 i with h | h
  · rw [h]; rfl
  · rw [h, rival_rival, rival_zero, uniformTop, mul_comm, add_comm]

theorem uniformTop_pos (hw : ∀ i, 0 < w i) : 0 < uniformTop w :=
  div_pos (mul_pos (hw 0) (hw 1)) (add_pos (hw 0) (hw 1))

theorem uniformTop_lt (hw : ∀ i, 0 < w i) (i : Fin 2) : uniformTop w < w i := by
  have h1 := hw i
  have h2 := hw (rival i)
  rw [uniformTop_eq w i, div_lt_iff₀ (add_pos h1 h2)]
  nlinarith

/-- `k_i b² < 1` for the bids `b` in `[0, b̄]`. -/
theorem uniformK_mul_lt (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (uniformTop w)) : uniformK w i * b ^ 2 < 1 := by
  have h1 := hw i
  have h2 := hw (rival i)
  have h3 := hb.2.trans_lt (uniformTop_lt hw i)
  have h4 : uniformK w i ≤ 1 / w i ^ 2 := by
    unfold uniformK; linarith [one_div_pos.2 (pow_pos h2 2)]
  calc uniformK w i * b ^ 2 ≤ 1 / w i ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg b)
    _ < 1 := by
      rw [one_div, inv_mul_lt_iff₀ (pow_pos h1 2), mul_one]
      exact pow_lt_pow_left₀ h3 hb.1 (by norm_num)

theorem uniformK_add_pos (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (uniformTop w)) : 0 < 1 + uniformK w i * b ^ 2 := by
  have := uniformK_mul_lt hw (rival i) hb
  rw [uniformK_rival] at this
  linarith

/-- `k_i = 2/(b̄ ω_i) - 1/b̄²`. -/
theorem uniformK_eq (hw : ∀ i, 0 < w i) (i : Fin 2) :
    uniformK w i = 2 / (uniformTop w * w i) - 1 / uniformTop w ^ 2 := by
  have h1 := hw i
  have h2 := hw (rival i)
  rw [uniformTop_eq w i, uniformK]
  field_simp
  ring

/-- **Equation (4.25) at the highest bid**: `φ_i(b̄) = ω_i`. -/
theorem uniformInverse_top (hw : ∀ i, 0 < w i) (i : Fin 2) :
    uniformInverse w i (uniformTop w) = w i := by
  have h1 := hw i
  have h2 := uniformTop_pos hw
  have h3 : 1 + uniformK w i * uniformTop w ^ 2 = 2 * uniformTop w / w i := by
    rw [uniformK_eq hw i]; field_simp; ring
  rw [uniformInverse, h3]
  field_simp

theorem uniformInverse_zero (w : Fin 2 → ℝ) (i : Fin 2) : uniformInverse w i 0 = 0 := by
  simp [uniformInverse]

theorem uniformInverse_continuousOn (hw : ∀ i, 0 < w i) (i : Fin 2) :
    ContinuousOn (uniformInverse w i) (Set.Icc 0 (uniformTop w)) := by
  unfold uniformInverse
  exact (continuousOn_const.mul continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
    fun b hb => (uniformK_add_pos hw i hb).ne'

theorem uniformInverse_bounds (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    b < uniformInverse w i b ∧ uniformInverse w i b < w i := by
  have hbI : b ∈ Set.Icc 0 (uniformTop w) := ⟨hb.1.le, hb.2.le⟩
  have h1 := uniformK_mul_lt hw i hbI
  have h2 := uniformK_add_pos hw i hbI
  have hB := uniformTop_pos hw
  have hwi := hw i
  unfold uniformInverse
  constructor
  · rw [lt_div_iff₀ h2]; nlinarith [hb.1]
  · rw [div_lt_iff₀ h2]
    set B := uniformTop w
    have h3 : uniformK w i * (b * B) < 1 := by
      rcases le_or_gt (uniformK w i) 0 with h | h
      · nlinarith [mul_pos hb.1 hB]
      · have h4 := uniformK_mul_lt hw i (b := B) ⟨hB.le, le_rfl⟩
        have h5 : uniformK w i * (b * B) ≤ uniformK w i * B ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hb.2.le]) h.le
        linarith
    have h6 : w i * (1 + uniformK w i * b ^ 2) - 2 * b =
        (B - b) * (w i / B) * (1 - uniformK w i * (b * B)) := by
      have h7 := uniformK_eq hw i
      change uniformK w i = 2 / (B * w i) - 1 / B ^ 2 at h7
      rw [h7]
      field_simp
      ring
    have h8 := mul_pos (mul_pos (sub_pos.2 hb.2) (div_pos hwi hB)) (sub_pos.2 h3)
    linarith

theorem uniformBid_inverse (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Icc 0 (uniformTop w)) : uniformBid w i (uniformInverse w i b) = b := by
  have h1 := uniformK_mul_lt hw i hb
  have h2 := uniformK_add_pos hw i hb
  have h3 : 1 - uniformK w i * uniformInverse w i b ^ 2 =
      ((1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2)) ^ 2 := by
    unfold uniformInverse; field_simp; ring
  rw [uniformBid, h3, Real.sqrt_sq (div_nonneg (by linarith) h2.le)]
  have h4 : 1 + (1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2) =
      2 / (1 + uniformK w i * b ^ 2) := by field_simp; ring
  rw [h4, uniformInverse, div_div_div_cancel_right₀ h2.ne', mul_div_cancel_left₀ b two_ne_zero]

theorem uniformInverse_hasDerivAt (hw : ∀ i, 0 < w i) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    HasDerivAt (uniformInverse w i)
      (2 * (1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2) ^ 2) b := by
  have h2 := uniformK_add_pos hw i ⟨hb.1.le, hb.2.le⟩
  have h3 : HasDerivAt (fun b : ℝ => 2 * b) 2 b := by simpa using (hasDerivAt_id b).const_mul 2
  have h4 : HasDerivAt (fun b : ℝ => 1 + uniformK w i * b ^ 2) (uniformK w i * (2 * b)) b := by
    simpa using ((hasDerivAt_pow 2 b).const_mul (uniformK w i)).const_add 1
  refine (h3.div h4 h2.ne').congr_deriv ?_
  congr 1
  ring

/-- For uniform distributions `F_j(φ) / f_j(φ) = φ`. -/
theorem uniformPair_ratio (hw : ∀ i, 0 < w i) (j : Fin 2) {x : ℝ} (hx : x ∈ Set.Ioo 0 (w j)) :
    (uniformPair w hw j).F x / (uniformPair w hw j).f x = x := by
  have h1 := hw j
  rw [uniformPair, ValueDist.uniformDist_F _ ⟨hx.1.le, hx.2.le⟩, ValueDist.uniformDist_f _ hx]
  field_simp

/-- **Equation (4.27) is an equilibrium** (Krishna, p. 50), for all `ω_1, ω_2 > 0`: the strategies
are strictly increasing, and no bid gives a bidder more at any value. -/
theorem equation_4_27_equilibrium (hw : ∀ i, 0 < w i) :
    (∀ i, StrictMonoOn (uniformBid w i) (Set.Icc 0 (w i))) ∧
      IsFirstPriceEq (uniformPair w hw) (uniformBid w) := by
  refine equation_4_18_sufficient (uniformPair_ω hw) (uniformTop_pos hw)
    (uniformInverse_continuousOn hw) (uniformInverse_zero w) (uniformInverse_top hw)
    (fun i b hb => uniformInverse_bounds hw i hb) (fun i j hij b hb => ?_)
    fun i b hb => uniformBid_inverse hw i hb
  have hbI : b ∈ Set.Icc 0 (uniformTop w) := ⟨hb.1.le, hb.2.le⟩
  obtain ⟨h1, h2⟩ := uniformInverse_bounds hw j hb
  rw [uniformPair_ratio hw j ⟨hb.1.trans h1, h2⟩]
  refine (uniformInverse_hasDerivAt hw j hb).congr_deriv ?_
  have hi : i = rival j := (eq_or_eq_rival j i).resolve_left (Ne.symm hij)
  have h3 := uniformK_add_pos hw j hbI
  have h4 := uniformK_mul_lt hw j hbI
  have h5 : uniformInverse w i b - b =
      b * (1 + uniformK w j * b ^ 2) / (1 - uniformK w j * b ^ 2) := by
    have h6 : (1 : ℝ) + -uniformK w j * b ^ 2 ≠ 0 := by
      have : (1 : ℝ) + -uniformK w j * b ^ 2 = 1 - uniformK w j * b ^ 2 := by ring
      rw [this]; exact (sub_pos.2 h4).ne'
    have h7 := (sub_pos.2 h4).ne'
    rw [hi, uniformInverse, uniformK_rival, div_sub' h6, div_eq_div_iff h6 h7]
    ring
  rw [h5, uniformInverse]
  have h7 := (sub_pos.2 h4).ne'
  have h8 := hb.1.ne'
  field_simp

/-- The strategies (4.27) are nonnegative and the highest bid is `b̄`. -/
theorem uniformBid_top (hw : ∀ i, 0 < w i) (i : Fin 2) :
    uniformBid w i (w i) = uniformTop w := by
  have h := uniformBid_inverse hw i (b := uniformTop w) ⟨(uniformTop_pos hw).le, le_rfl⟩
  rwa [uniformInverse_top hw] at h

theorem uniformBid_nonneg (w : Fin 2 → ℝ) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ uniformBid w i x :=
  div_nonneg hx (add_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- **Equation (4.27)** (Krishna, p. 50) as printed, for `ω_1 ≠ ω_2`. -/
theorem equation_4_27 (hw : ∀ i, 0 < w i) (hne : w 0 ≠ w 1) (i : Fin 2) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (w i)) :
    uniformBid w i x = 1 / (uniformK w i * x) * (1 - √(1 - uniformK w i * x ^ 2)) := by
  have hne' : w i ≠ w (rival i) := by
    rcases eq_or_eq_rival 0 i with h | h
    · rw [h, rival_zero]; exact hne
    · rw [h, rival_rival, rival_zero]; exact hne.symm
  have h1 := hw i
  have h2 := hw (rival i)
  have hk : uniformK w i ≠ 0 := by
    intro h
    rw [uniformK, sub_eq_zero, one_div, one_div, inv_inj,
      pow_left_inj₀ h1.le h2.le (by norm_num)] at h
    exact hne' h
  have hkx : uniformK w i * x ^ 2 ≤ 1 := by
    have h4 : uniformK w i ≤ 1 / w i ^ 2 := by
      unfold uniformK; linarith [one_div_pos.2 (pow_pos h2 2)]
    refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg x)).trans ?_
    rw [one_div, inv_mul_le_iff₀ (pow_pos h1 2), mul_one]
    exact pow_le_pow_left₀ hx.1.le hx.2 2
  set r := √(1 - uniformK w i * x ^ 2) with hr
  have hr2 : r ^ 2 = 1 - uniformK w i * x ^ 2 := Real.sq_sqrt (by linarith)
  have hr0 : (1 : ℝ) + r ≠ 0 := by have := Real.sqrt_nonneg (1 - uniformK w i * x ^ 2); positivity
  have hx0 := hx.1.ne'
  rw [uniformBid, ← hr]
  field_simp
  linear_combination hr2

/-- In the symmetric case the equilibrium strategy is `x / 2`; formula (4.27) is then `0/0`. -/
theorem uniformBid_symmetric (h : w 0 = w 1) (i : Fin 2) (x : ℝ) : uniformBid w i x = x / 2 := by
  have h1 : w i = w (rival i) := by
    rcases eq_or_eq_rival 0 i with h2 | h2
    · rw [h2, rival_zero]; exact h
    · rw [h2, rival_rival, rival_zero]; exact h.symm
  have h2 : uniformK w i = 0 := by rw [uniformK, ← h1, sub_self]
  rw [uniformBid, h2]
  norm_num

/-! ### The necessary conditions -/

variable {β φ : Fin 2 → ℝ → ℝ}

/-- **Equation (4.20)** (Krishna, p. 49), for every equilibrium in measurable strategies. -/
theorem equation_4_20 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β i (w i))) :
    HasDerivAt (φ i) (φ i b / (φ (rival i) b - b)) b := by
  have hD := uniformPair_ω hw
  have htop := equation_4_16 hD hβ h (rival i) i
  have h1 := equation_4_18 hD hβ h hφ (i := rival i) (j := i) (rival_ne i).symm
    (b := b) (by rw [htop]; exact hb)
  have h2 := firstPriceEq_inverse_mem hD hβ h hφ i ⟨hb.1, hb.2.le⟩
  have h3 : φ i b < w i := by
    have := firstPriceEq_inverse_strictMonoOn hD hβ h hφ i ⟨hb.1, hb.2.le⟩
      ⟨hb.1.trans hb.2, le_rfl⟩ hb.2
    rwa [firstPriceEq_inverse_top hD hφ i] at this
  rw [uniformPair_ratio hw i ⟨h2.1.1, h3⟩] at h1
  simpa [div_eq_mul_inv] using h1

/-- **p. 49** (Krishna): adding the two equations (4.20), the derivative of
`(φ_1(b) - b)(φ_2(b) - b)` is `2b`. -/
theorem equation_4_20_sum (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (β 0 (w 0))) :
    HasDerivAt (fun b => (φ 0 b - b) * (φ 1 b - b)) (2 * b) b := by
  have hD := uniformPair_ω hw
  have htop := equation_4_16 hD hβ h 1 0
  have hb' : b ∈ Set.Ioo 0 (β 1 (w 1)) := by rw [htop]; exact hb
  have h0 := equation_4_20 hw hβ h hφ 0 hb
  have h1 := equation_4_20 hw hβ h hφ 1 hb'
  rw [rival_zero] at h0
  rw [rival_one] at h1
  have g0 := sub_pos.2 (firstPriceEq_lt_inverse hD hβ h hφ 0 ⟨hb.1, hb.2.le⟩)
  have g1 := sub_pos.2 (firstPriceEq_lt_inverse hD hβ h hφ 1 ⟨hb'.1, hb'.2.le⟩)
  refine ((h0.sub (hasDerivAt_id b)).mul (h1.sub (hasDerivAt_id b))).congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]
  field_simp
  ring

/-- **Equation (4.21)** (Krishna, p. 49): `(φ_1(b) - b)(φ_2(b) - b) = b²`, at all bids up to and
including the highest one. -/
theorem equation_4_21 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) :
    ∀ b ∈ Set.Ioc 0 (β 0 (w 0)), (φ 0 b - b) * (φ 1 b - b) = b ^ 2 := by
  have hD := uniformPair_ω hw
  have htop := equation_4_16 hD hβ h 1 0
  set B := β 0 (w 0) with hB
  set g : ℝ → ℝ := fun b => (φ 0 b - b) * (φ 1 b - b) - b ^ 2 with hg
  have hc0 := firstPriceEq_inverse_continuousOn hD hβ h hφ 0
  have hc1 := firstPriceEq_inverse_continuousOn hD hβ h hφ 1
  rw [htop] at hc1
  have hgc : ContinuousOn g (Set.Ioc 0 B) :=
    ((hc0.sub continuousOn_id).mul (hc1.sub continuousOn_id)).sub (continuousOn_id.pow 2)
  have hgd : ∀ b ∈ Set.Ioo 0 B, HasDerivAt g 0 b := fun b hb => by
    have h2 : HasDerivAt (fun b : ℝ => b ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
    exact ((equation_4_20_sum hw hβ h hφ hb).sub h2).congr_deriv (sub_self _)
  have hconst : ∀ a ∈ Set.Ioc 0 B, ∀ b ∈ Set.Ioc 0 B, a ≤ b → g a = g b := by
    intro a ha b hb hab
    have hsub : ∀ t ∈ interior (Set.Icc a b), t ∈ Set.Ioo 0 B := fun t ht => by
      rw [interior_Icc] at ht
      exact ⟨ha.1.trans ht.1, ht.2.trans_le hb.2⟩
    have hc : ContinuousOn g (Set.Icc a b) :=
      hgc.mono fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩
    have hdd : DifferentiableOn ℝ g (interior (Set.Icc a b)) := fun t ht =>
      (hgd t (hsub t ht)).differentiableAt.differentiableWithinAt
    exact le_antisymm
      (monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hdd
        (fun t ht => (hgd t (hsub t ht)).deriv.ge) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
      (antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hdd
        (fun t ht => (hgd t (hsub t ht)).deriv.le) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  intro b hb
  have hid : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h0 := firstPriceEq_inverse_tendsto_zero hD hβ h hφ 0
    have h1 := firstPriceEq_inverse_tendsto_zero hD hβ h hφ 1
    simpa using ((h0.sub hid).mul (h1.sub hid)).sub (hid.pow 2)
  have h2 : Tendsto g (𝓝[>] 0) (𝓝 (g b)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
    exact (hconst a ⟨ha.1, ha.2.le.trans hb.2⟩ b hb ha.2.le).symm
  have h3 := tendsto_nhds_unique h2 hlim
  simp only [hg] at h3
  linarith

/-- **Equation (4.22)** (Krishna, p. 49): the highest bid is `b̄ = ω₁ω₂ / (ω₁ + ω₂)`. -/
theorem equation_4_22 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β) (i : Fin 2) : β i (w i) = uniformTop w := by
  have hD := uniformPair_ω hw
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hD hβ h
  rw [equation_4_16 hD hβ h i 0]
  have hpos := firstPriceEq_bid_pos hD hβ h 0 ⟨hw 0, le_rfl⟩
  have h1 := equation_4_21 hw hβ h hφ _ ⟨hpos, le_rfl⟩
  have h2 := firstPriceEq_inverse_top hD hφ 1
  rw [equation_4_16 hD hβ h 1 0] at h2
  rw [firstPriceEq_inverse_top hD hφ 0, h2] at h1
  rw [uniformTop, eq_div_iff (add_pos (hw 0) (hw 1)).ne']
  linarith

/-- **Equation (4.23)** (Krishna, p. 50): the equations for the two inverse strategies separate. -/
theorem equation_4_23 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    HasDerivAt (φ i) (φ i b * (φ i b - b) / b ^ 2) b := by
  have hD := uniformPair_ω hw
  have hb' : b ∈ Set.Ioo 0 (β i (w i)) := by rwa [equation_4_22 hw hβ h i]
  have hbr : b ∈ Set.Ioc 0 (β (rival i) (w (rival i))) := by
    rw [equation_4_22 hw hβ h]; exact ⟨hb.1, hb.2.le⟩
  have h1 := equation_4_21 hw hβ h hφ b (by rw [equation_4_22 hw hβ h]; exact ⟨hb.1, hb.2.le⟩)
  have h2 : (φ i b - b) * (φ (rival i) b - b) = b ^ 2 := by
    rcases eq_or_eq_rival 0 i with h3 | h3
    · rw [h3, rival_zero]; exact h1
    · rw [h3, rival_rival, rival_zero, mul_comm]; exact h1
  have h4 := sub_pos.2 (firstPriceEq_lt_inverse hD hβ h hφ (rival i) hbr)
  refine (equation_4_20 hw hβ h hφ i hb').congr_deriv ?_
  rw [div_eq_div_iff h4.ne' (pow_pos hb.1 2).ne', ← h2]
  ring

/-- **Equations (4.25) and (4.26)** (Krishna, p. 50): in every equilibrium in measurable strategies
`φ_i(b) = 2b / (1 + k_i b²)` with `k_i = 1/ω_i² - 1/ω_j²`. -/
theorem equation_4_25 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) :
    ∀ b ∈ Set.Ioc 0 (uniformTop w), φ i b = 2 * b / (1 + uniformK w i * b ^ 2) := by
  have hD := uniformPair_ω hw
  have htop := equation_4_22 hw hβ h i
  set B := uniformTop w with hB
  have hB0 : 0 < B := uniformTop_pos hw
  have hmem : ∀ b ∈ Set.Ioc 0 B, 0 < φ i b := fun b hb =>
    (firstPriceEq_inverse_mem hD hβ h hφ i (by rw [htop]; exact hb)).1.1
  have hc := firstPriceEq_inverse_continuousOn hD hβ h hφ i
  rw [htop] at hc
  set T : ℝ → ℝ := fun b => 2 / (b * φ i b) - 1 / b ^ 2 with hT
  have hTc : ContinuousOn T (Set.Ioc 0 B) :=
    (continuousOn_const.div (continuousOn_id.mul hc)
      fun b hb => (mul_pos hb.1 (hmem b hb)).ne').sub
    (continuousOn_const.div (continuousOn_id.pow 2) fun b hb => (pow_pos hb.1 2).ne')
  have hTd : ∀ b ∈ Set.Ioo 0 B, HasDerivAt T 0 b := fun b hb => by
    have h1 := hmem b ⟨hb.1, hb.2.le⟩
    have h2 := equation_4_23 hw hβ h hφ i hb
    have hb0 := hb.1
    have h3 : HasDerivAt (fun b : ℝ => b ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
    refine (((hasDerivAt_const b (2 : ℝ)).div ((hasDerivAt_id b).mul h2)
      (mul_pos hb0 h1).ne').sub ((hasDerivAt_const b (1 : ℝ)).div h3
        (pow_pos hb0 2).ne')).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq]
    field_simp
    ring
  have hconst : ∀ b ∈ Set.Ioc 0 B, T b = T B := by
    intro b hb
    have hsub : ∀ t ∈ interior (Set.Icc b B), t ∈ Set.Ioo 0 B := fun t ht => by
      rw [interior_Icc] at ht
      exact ⟨hb.1.trans ht.1, ht.2⟩
    have hcc : ContinuousOn T (Set.Icc b B) := hTc.mono fun t ht => ⟨hb.1.trans_le ht.1, ht.2⟩
    have hdd : DifferentiableOn ℝ T (interior (Set.Icc b B)) := fun t ht =>
      (hTd t (hsub t ht)).differentiableAt.differentiableWithinAt
    exact le_antisymm
      (monotoneOn_of_deriv_nonneg (convex_Icc b B) hcc hdd
        (fun t ht => (hTd t (hsub t ht)).deriv.ge) ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
      (antitoneOn_of_deriv_nonpos (convex_Icc b B) hcc hdd
        (fun t ht => (hTd t (hsub t ht)).deriv.le) ⟨le_rfl, hb.2⟩ ⟨hb.2, le_rfl⟩ hb.2)
  have hTB : T B = uniformK w i := by
    have h1 := firstPriceEq_inverse_top hD hφ i
    rw [htop] at h1
    simp only [hT]
    rw [h1, uniformK_eq hw i]
  intro b hb
  have h1 := hconst b hb
  have h2 := hmem b hb
  have hb0 := hb.1
  rw [hTB] at h1
  rw [← h1]
  simp only [hT]
  field_simp
  ring

/-- **Equation (4.24)** (Krishna, p. 50): the function `ξ_i(b) = φ_i(b)/b - 1` satisfies
`ξ' b = ξ² - 1`, and equals `(1 - k_i b²) / (1 + k_i b²)`. -/
theorem equation_4_24 (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β)
    (hφ : ∀ i, ∀ x ∈ Set.Ioc 0 (w i), φ i (β i x) = x) (i : Fin 2) {b : ℝ}
    (hb : b ∈ Set.Ioo 0 (uniformTop w)) :
    φ i b - b = (φ i b / b - 1) * b ∧
      HasDerivAt (fun b => φ i b / b - 1) (((φ i b / b - 1) ^ 2 - 1) / b) b ∧
      φ i b / b - 1 = (1 - uniformK w i * b ^ 2) / (1 + uniformK w i * b ^ 2) := by
  have hb0 := hb.1
  refine ⟨by field_simp, ?_, ?_⟩
  · refine (((equation_4_23 hw hβ h hφ i hb).div (hasDerivAt_id b) hb0.ne').sub_const
      1).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  · have h1 := uniformK_add_pos hw i ⟨hb.1.le, hb.2.le⟩
    have h2 := h1.ne'
    rw [equation_4_25 hw hβ h hφ i b ⟨hb.1, hb.2.le⟩, div_right_comm,
      mul_div_cancel_right₀ _ hb0.ne', div_sub_one h2]
    congr 1
    ring

/-- **Footnote 2** (Krishna, p. 50): the equilibrium is unique. Every equilibrium in measurable
strategies equals (4.27) at all positive values; at the value `0` a bidder does not make a positive
bid. -/
theorem equation_4_27_unique (hw : ∀ i, 0 < w i)
    (hβ : ∀ i, AEMeasurable (β i) (uniformPair w hw i).law)
    (h : IsFirstPriceEq (uniformPair w hw) β) (i : Fin 2) :
    (∀ x ∈ Set.Ioc 0 (w i), β i x = uniformBid w i x) ∧ β i 0 ≤ 0 := by
  have hD := uniformPair_ω hw
  refine ⟨fun x hx => ?_, firstPriceEq_zero hD hβ h i⟩
  obtain ⟨φ, hφ⟩ := firstPriceEq_exists_inverse hD hβ h
  have h1 : β i x ∈ Set.Ioc 0 (uniformTop w) := by
    refine ⟨firstPriceEq_bid_pos hD hβ h i hx, ?_⟩
    rw [← equation_4_22 hw hβ h i]
    exact firstPriceEq_monotoneOn hD hβ h i hx ⟨hw i, le_rfl⟩ hx.2
  have h2 := equation_4_25 hw hβ h hφ i _ h1
  rw [hφ i x hx] at h2
  have h3 := uniformBid_inverse hw i ⟨h1.1.le, h1.2⟩
  rw [uniformInverse, ← h2] at h3
  exact h3.symm

/-- **Figure 4.2** (Krishna, p. 51): for `ω_1 = 4/3` and `ω_2 = 4/5` the highest bid is `1/2`, and
the constants are `k_1 = -1` and `k_2 = 1`. The weak bidder 2 bids more at every value in `(0,
4/5]`. -/
theorem figure_4_2 : uniformTop ![4 / 3, 4 / 5] = 1 / 2 ∧ uniformK ![4 / 3, 4 / 5] 0 = -1 ∧
    uniformK ![4 / 3, 4 / 5] 1 = 1 ∧ ∀ x ∈ Set.Ioc (0 : ℝ) (4 / 5),
      uniformBid ![4 / 3, 4 / 5] 0 x < uniformBid ![4 / 3, 4 / 5] 1 x := by
  have h0 : uniformK ![4 / 3, 4 / 5] 0 = -1 := by
    simp only [uniformK, rival_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h1 : uniformK ![4 / 3, 4 / 5] 1 = 1 := by
    simp only [uniformK, rival_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨by simp only [uniformTop, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num,
    h0, h1, fun x hx => ?_⟩
  rw [uniformBid, uniformBid, h0, h1]
  have h2 : √(1 - 1 * x ^ 2) < √(1 - -1 * x ^ 2) := by
    have h3 := pow_pos hx.1 2
    exact Real.sqrt_lt_sqrt (by nlinarith [hx.1, hx.2]) (by linarith)
  have h4 := Real.sqrt_nonneg (1 - 1 * x ^ 2)
  exact div_lt_div_of_pos_left hx.1 (by linarith) (by linarith)

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Revenue with asymmetric uniform distributions

Krishna, *Auction Theory*, §4.3.2, Example 4.3 (pp. 51-52): the first-price auction can bring a
higher expected revenue than the second-price auction. The revenues are those of the auction formats
at the equilibria `uniformBid` and truthful bidding, computed from the distributions of the actual
selling prices.

* `claim_4_3_d`: the remark at the end of the example, for all `ω_1 ≠ ω_2`: the expected revenue of
  the first-price auction is higher. For `ω_1 = ω_2` the two are equal (`claim_4_3_d_symmetric`).
* `example_4_3_second_cdf`, `example_4_3_first_cdf`: the price distributions for
  `ω_1 = 1/(1-α)`, `ω_2 = 1/(1+α)`; they are increasing and decreasing in `α`.
* `example_4_3`, `example_4_3_monotone`: the revenue comparison, and the revenues as functions of
  `α ∈ [0, 1)`.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {w : Fin 2 → ℝ}

/-- The laws of the two uniformly distributed values. -/
noncomputable def uniformLaws (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (i : Fin 2) : Measure ℝ :=
  (uniformPair w hw i).law

theorem uniformLaws_prob (hw : ∀ i, 0 < w i) (i : Fin 2) :
    IsProbabilityMeasure (uniformLaws w hw i) := (uniformPair w hw i).isProbabilityMeasure_law

theorem uniformLaws_ae (hw : ∀ i, 0 < w i) (i : Fin 2) :
    ∀ᵐ t ∂(uniformLaws w hw i), t ∈ Set.Ioo 0 (w i) := ae_mem_Ioo (uniformPair_ω hw) i

theorem uniformLaws_cdf (hw : ∀ i, 0 < w i) (i : Fin 2) {p : ℝ} (hp : p ∈ Set.Icc 0 (w i)) :
    (uniformLaws w hw i).real (Set.Iic p) = p / w i := by
  rw [uniformLaws, ← ValueDist.F_eq_measureReal, uniformPair, ValueDist.uniformDist_F _ hp]

theorem uniformBid_aemeasurable (hw : ∀ i, 0 < w i) (i : Fin 2) :
    AEMeasurable (uniformBid w i) (uniformLaws w hw i) := by
  unfold uniformBid
  exact (measurable_id.div (measurable_const.add
    ((measurable_const.sub (measurable_const.mul (measurable_id.pow_const 2))).sqrt))).aemeasurable

/-- The bids are between `0` and `b̄`. -/
theorem uniformBid_ae_mem (hw : ∀ i, 0 < w i) (i : Fin 2) :
    ∀ᵐ t ∂(uniformLaws w hw i), 0 ≤ uniformBid w i t ∧ uniformBid w i t ≤ uniformTop w := by
  filter_upwards [uniformLaws_ae hw i] with t ht
  refine ⟨uniformBid_nonneg w i ht.1.le, ?_⟩
  rw [← uniformBid_top hw i]
  exact ((equation_4_27_equilibrium hw).1 i).monotoneOn ⟨ht.1.le, ht.2.le⟩
    ⟨(hw i).le, le_rfl⟩ ht.2.le

/-- **The distribution of the equilibrium bids**: `H_i(p) = F_i(φ_i(p)) = φ_i(p) / ω_i`. -/
theorem uniformBid_cdf (hw : ∀ i, 0 < w i) (i : Fin 2) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (uniformTop w)) :
    (uniformLaws w hw i).real {t | uniformBid w i t ≤ p} = uniformInverse w i p / w i := by
  have hs := (equation_4_27_equilibrium hw).1 i
  have hmem : uniformInverse w i p ∈ Set.Icc 0 (w i) := by
    rcases hp.1.eq_or_lt with h | h
    · rw [← h, uniformInverse_zero]; exact ⟨le_rfl, (hw i).le⟩
    rcases hp.2.eq_or_lt with h2 | h2
    · rw [h2, uniformInverse_top hw]; exact ⟨(hw i).le, le_rfl⟩
    · have := uniformInverse_bounds hw i ⟨h, h2⟩
      exact ⟨(h.trans this.1).le, this.2.le⟩
  rw [← uniformLaws_cdf hw i hmem]
  refine measureReal_congr ?_
  filter_upwards [uniformLaws_ae hw i] with t ht
  refine propext ?_
  change uniformBid w i t ≤ p ↔ t ≤ uniformInverse w i p
  rw [← hs.le_iff_le ⟨ht.1.le, ht.2.le⟩ hmem, uniformBid_inverse hw i hp]

/-- `H_1(p) H_2(p) = 4p² / (ω_1 ω_2 (1 - k² p⁴))`. -/
theorem uniform_price_product (hw : ∀ i, 0 < w i) {p : ℝ} (hp : p ∈ Set.Icc 0 (uniformTop w)) :
    uniformInverse w 0 p / w 0 * (uniformInverse w 1 p / w 1) =
      4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4)) := by
  have h0 := uniformK_add_pos hw 0 hp
  have h1 := uniformK_add_pos hw 1 hp
  have hk : uniformK w 1 = -uniformK w 0 := by rw [← uniformK_rival, rival_zero]
  rw [hk] at h1
  rw [uniformInverse, uniformInverse, hk, div_div, div_div, div_mul_div_comm]
  congr 1
  · ring
  · ring

/-- The expected revenue of the first-price auction as an integral. -/
theorem uniform_first_revenue (hw : ∀ i, 0 < w i) :
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) =
      ∫ p in (0 : ℝ)..uniformTop w,
        (1 - 4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4))) := by
  have := uniformLaws_prob hw
  have hB := (uniformTop_pos hw).le
  rw [expRevenue_first (uniformBid_aemeasurable hw) hB (uniformBid_ae_mem hw)]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le hB] at hp
  simp only [uniformBid_cdf hw _ hp, uniform_price_product hw hp]

/-- The expected revenue of the second-price auction: `ω_j/2 - ω_j²/(6 ω_i)` if `ω_j ≤ ω_i`. -/
theorem uniform_second_revenue (hw : ∀ i, 0 < w i) {j : Fin 2} (hj : w j ≤ w (rival j)) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) =
      w j / 2 - w j ^ 2 / (6 * w (rival j)) := by
  have := uniformLaws_prob hw
  have h1 := hw j
  have h2 := hw (rival j)
  have h3 : (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) =
      ∫ p in (0 : ℝ)..w j, (1 - (1 / w j + 1 / w (rival j)) * p +
        1 / (w j * w (rival j)) * p ^ 2) := by
    rw [expRevenue_second h1.le (fun i => (uniformLaws_ae hw i).mono fun t ht => ht.1.le) j
      ((uniformLaws_ae hw j).mono fun t ht => ht.2.le)]
    refine intervalIntegral.integral_congr fun p hp => ?_
    rw [Set.uIcc_of_le h1.le] at hp
    have h4 := uniformLaws_cdf hw j hp
    have h5 := uniformLaws_cdf hw (rival j) ⟨hp.1, hp.2.trans hj⟩
    have h6 : ∀ F : Fin 2 → ℝ, F 0 + F 1 - F 0 * F 1 =
        F j + F (rival j) - F j * F (rival j) := fun F => by
      rcases eq_or_eq_rival 0 j with h | h
      · rw [h, rival_zero]
      · rw [h, rival_rival, rival_zero]; ring
    have h7 := h6 fun i => (uniformLaws w hw i).real (Set.Iic p)
    beta_reduce at h7 ⊢
    rw [h7, h4, h5]
    field_simp
    ring
  rw [h3, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- `1 - k² b̄⁴ = 4 b̄² / (ω_1 ω_2)`. -/
theorem uniformK_top (hw : ∀ i, 0 < w i) :
    w 0 * w 1 * (1 - uniformK w 0 ^ 2 * uniformTop w ^ 4) = 4 * uniformTop w ^ 2 := by
  have h0 := hw 0
  have h1 := hw 1
  simp only [uniformK, uniformTop, rival_zero]
  field_simp
  ring

theorem uniformK_ne_zero (hw : ∀ i, 0 < w i) (hne : w 0 ≠ w 1) : uniformK w 0 ≠ 0 := by
  intro h
  rw [uniformK, rival_zero, sub_eq_zero, one_div, one_div, inv_inj,
    pow_left_inj₀ (hw 0).le (hw 1).le (by norm_num)] at h
  exact hne h

theorem uniform_denominator_pos (hw : ∀ i, 0 < w i) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (uniformTop w)) : 0 < 1 - uniformK w 0 ^ 2 * p ^ 4 := by
  have h0 := uniformK_add_pos hw 0 hp
  have h1 := uniformK_mul_lt hw 0 hp
  nlinarith [mul_pos h0 (sub_pos.2 h1)]

/-- **The remark on p. 52** (Krishna): with asymmetric uniform distributions the expected revenue in
the first-price auction exceeds that in the second-price auction for all `ω_1 ≠ ω_2`. -/
theorem claim_4_3_d (hw : ∀ i, 0 < w i) (hne : w 0 ≠ w 1) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) <
      (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) := by
  have h0 := hw 0
  have h1 := hw 1
  have hB := uniformTop_pos hw
  have hk := uniformK_ne_zero hw hne
  -- the first-price revenue is above `2 b̄ / 3`
  have hfirst : 2 * uniformTop w / 3 <
      (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) := by
    rw [uniform_first_revenue hw]
    have h2 : 2 * uniformTop w / 3 =
        ∫ p in (0 : ℝ)..uniformTop w, (1 - 1 / uniformTop w ^ 2 * p ^ 2) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        integral_pow, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      field_simp
      ring
    have hle : ∀ p ∈ Set.Icc 0 (uniformTop w), 0 < p → p < uniformTop w →
        1 - 1 / uniformTop w ^ 2 * p ^ 2 <
          1 - 4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4)) := by
      intro p hp hp0 hpB
      have h3 := uniform_denominator_pos hw hp
      have h4 := uniformK_top hw
      have h5 : p ^ 4 < uniformTop w ^ 4 := pow_lt_pow_left₀ hpB hp0.le (by norm_num)
      have h6 : 4 * uniformTop w ^ 2 < w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4) := by
        rw [← h4]
        refine mul_lt_mul_of_pos_left ?_ (mul_pos h0 h1)
        have := mul_lt_mul_of_pos_left h5 (pow_pos (abs_pos.2 hk) 2)
        rw [sq_abs] at this
        linarith
      have h7 : 4 * p ^ 2 / (w 0 * w 1 * (1 - uniformK w 0 ^ 2 * p ^ 4)) <
          1 / uniformTop w ^ 2 * p ^ 2 := by
        rw [div_lt_iff₀ (mul_pos (mul_pos h0 h1) h3), div_mul_eq_mul_div, one_mul,
          div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hB 2)]
        nlinarith [mul_lt_mul_of_pos_left h6 (pow_pos hp0 2)]
      linarith
    rw [h2]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hB
      (by fun_prop) ?_ (fun p hp => ?_)
      ⟨uniformTop w / 2, ⟨by linarith, by linarith⟩,
        hle _ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)⟩
    · refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
      exact (mul_pos (mul_pos h0 h1) (uniform_denominator_pos hw hp)).ne'
    · rcases hp.2.eq_or_lt with h3 | h3
      · rw [h3, uniformK_top hw]
        have := hB.ne'
        apply le_of_eq
        field_simp
      · exact (hle p ⟨hp.1.le, hp.2⟩ hp.1 h3).le
  -- the second-price revenue is below
  have hsecond : ∀ j, w j ≤ w (rival j) →
      (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) ≤
        2 * uniformTop w / 3 := fun j hj => by
    have hj0 := hw j
    have hj1 := hw (rival j)
    rw [uniform_second_revenue hw hj, uniformTop_eq w j, ← sub_nonneg]
    have : 2 * (w j * w (rival j) / (w j + w (rival j))) / 3 -
        (w j / 2 - w j ^ 2 / (6 * w (rival j))) =
        w j * (w (rival j) - w j) ^ 2 / (6 * w (rival j) * (w j + w (rival j))) := by
      field_simp
      ring
    rw [this]
    positivity
  refine lt_of_le_of_lt ?_ hfirst
  rcases le_total (w 0) (w 1) with h | h
  · exact hsecond 0 (by rwa [rival_zero])
  · exact hsecond 1 (by rwa [rival_one])

/-- In the symmetric case the two expected revenues are the same. -/
theorem claim_4_3_d_symmetric (hw : ∀ i, 0 < w i) (h : w 0 = w 1) :
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (uniformBid w) = w 0 / 3 ∧
      (secondPrice (Fin 2) 0).expRevenue (uniformLaws w hw) (fun _ x => x) = w 0 / 3 := by
  have h0 := hw 0
  have hk : uniformK w 0 = 0 := by rw [uniformK, rival_zero, ← h, sub_self]
  have hT : uniformTop w = w 0 / 2 := by rw [uniformTop, ← h]; field_simp; ring
  constructor
  · rw [uniform_first_revenue hw, hk, hT, ← h]
    have h1 : ∀ p : ℝ, 1 - 4 * p ^ 2 / (w 0 * w 0 * (1 - 0 ^ 2 * p ^ 4)) =
        1 - 4 / w 0 ^ 2 * p ^ 2 := fun p => by field_simp; ring
    simp only [h1]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  · rw [uniform_second_revenue hw (j := 0) (by rw [rival_zero, h]), rival_zero, ← h]
    field_simp
    ring

/-! ### Example 4.3 -/

/-- The supports in Example 4.3: `ω_1 = 1/(1-α)` and `ω_2 = 1/(1+α)`. -/
noncomputable def alphaWidths (α : ℝ) : Fin 2 → ℝ := ![1 / (1 - α), 1 / (1 + α)]

theorem alphaWidths_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) : ∀ i, 0 < alphaWidths α i := by
  have h1 : 0 < 1 - α := sub_pos.2 hα.2
  have h2 : 0 < 1 + α := by linarith [hα.1]
  intro i
  fin_cases i
  · exact one_div_pos.2 h1
  · exact one_div_pos.2 h2

theorem alphaWidths_zero (α : ℝ) : alphaWidths α 0 = 1 / (1 - α) := rfl

theorem alphaWidths_one (α : ℝ) : alphaWidths α 1 = 1 / (1 + α) := rfl

/-- **p. 52** (Krishna): the constants `b̄ = 1/2`, `k_1 = -4α`, `k_2 = 4α`, and the inverse bidding
strategies. -/
theorem example_4_3_constants {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    uniformTop (alphaWidths α) = 1 / 2 ∧ uniformK (alphaWidths α) 0 = -4 * α ∧
      uniformK (alphaWidths α) 1 = 4 * α ∧
      (∀ b, uniformInverse (alphaWidths α) 0 b = 2 * b / (1 - 4 * α * b ^ 2)) ∧
      ∀ b, uniformInverse (alphaWidths α) 1 b = 2 * b / (1 + 4 * α * b ^ 2) := by
  have h1 : (1 : ℝ) - α ≠ 0 := (sub_pos.2 hα.2).ne'
  have h2 : (1 : ℝ) + α ≠ 0 := by linarith [hα.1]
  have hk0 : uniformK (alphaWidths α) 0 = -4 * α := by
    rw [uniformK, rival_zero, alphaWidths_zero, alphaWidths_one]; field_simp; ring
  have hk1 : uniformK (alphaWidths α) 1 = 4 * α := by
    have := uniformK_rival (alphaWidths α) 0
    rw [rival_zero, hk0] at this
    linarith
  refine ⟨?_, hk0, hk1, fun b => ?_, fun b => ?_⟩
  · have h3 : (1 : ℝ) / (1 - α) + 1 / (1 + α) ≠ 0 := by
      have := add_pos (one_div_pos.2 (sub_pos.2 hα.2)) (one_div_pos.2
        (show (0 : ℝ) < 1 + α by linarith [hα.1]))
      exact this.ne'
    rw [uniformTop, alphaWidths_zero, alphaWidths_one, div_eq_iff h3]
    field_simp
    ring
  · rw [uniformInverse, hk0]; ring_nf
  · rw [uniformInverse, hk1]

/-- **The price distribution in the second-price auction of Example 4.3** (Krishna, p. 51):
`L(p) = 2p - (1 - α²) p²` on `[0, 1/(1+α)]`. -/
theorem example_4_3_second_cdf {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (1 / (1 + α))) :
    (Measure.pi (uniformLaws (alphaWidths α) (alphaWidths_pos hα))).real
      {y | min (y 0) (y 1) ≤ p} = 2 * p - (1 - α ^ 2) * p ^ 2 := by
  have := uniformLaws_prob (alphaWidths_pos hα)
  have h1 : 0 < 1 - α := sub_pos.2 hα.2
  have h2 : 0 < 1 + α := by linarith [hα.1]
  have h3 : p ≤ 1 / (1 - α) := hp.2.trans (one_div_le_one_div_of_le h1 (by linarith [hα.1]))
  rw [priceCdf_second, uniformLaws_cdf _ 0 ⟨hp.1, h3⟩, uniformLaws_cdf _ 1 hp,
    alphaWidths_zero, alphaWidths_one]
  field_simp
  ring

/-- **The price distribution in the first-price auction of Example 4.3** (Krishna, p. 52):
`L(p) = (1 - α²)(2p)² / (1 - α²(2p)⁴)` on `[0, 1/2]`. -/
theorem example_4_3_first_cdf {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (Measure.pi (uniformLaws (alphaWidths α) (alphaWidths_pos hα))).real
      {y | max (uniformBid (alphaWidths α) 0 (y 0)) (uniformBid (alphaWidths α) 1 (y 1)) ≤ p} =
      (1 - α ^ 2) * (2 * p) ^ 2 / (1 - α ^ 2 * (2 * p) ^ 4) := by
  have hw := alphaWidths_pos hα
  have := uniformLaws_prob hw
  obtain ⟨hB, hk, -, -, -⟩ := example_4_3_constants hα
  have hp' : p ∈ Set.Icc 0 (uniformTop (alphaWidths α)) := by rwa [hB]
  have h1 : (0 : ℝ) < 1 - α := sub_pos.2 hα.2
  have h2 : (0 : ℝ) < 1 + α := by linarith [hα.1]
  have h3 := uniform_denominator_pos hw hp'
  rw [priceCdf_first, uniformBid_cdf hw 0 hp', uniformBid_cdf hw 1 hp',
    uniform_price_product hw hp']
  rw [hk] at h3 ⊢
  rw [alphaWidths_zero, alphaWidths_one]
  have h4 : 1 - α ^ 2 * (2 * p) ^ 4 = 1 - (-4 * α) ^ 2 * p ^ 4 := by ring
  rw [h4]
  have h5 := h3.ne'
  rw [div_eq_div_iff (mul_pos (mul_pos (one_div_pos.2 h1) (one_div_pos.2 h2)) h3).ne' h5]
  field_simp
  ring

/-- The price distribution of the second-price auction is increasing in `α`, and that of the
first-price auction is decreasing (Krishna, p. 52). -/
theorem example_4_3_cdf_monotone {α γ : ℝ} (hα : 0 ≤ α) (hαγ : α < γ) (hγ : γ < 1) :
    (∀ p, 0 < p → 2 * p - (1 - α ^ 2) * p ^ 2 < 2 * p - (1 - γ ^ 2) * p ^ 2) ∧
      ∀ p, 0 < p → p < 1 / 2 → (1 - γ ^ 2) * (2 * p) ^ 2 / (1 - γ ^ 2 * (2 * p) ^ 4) <
        (1 - α ^ 2) * (2 * p) ^ 2 / (1 - α ^ 2 * (2 * p) ^ 4) := by
  have h1 : α ^ 2 < γ ^ 2 := pow_lt_pow_left₀ hαγ hα (by norm_num)
  have h2 : γ ^ 2 < 1 := pow_lt_one₀ (hα.trans hαγ.le) hγ (by norm_num)
  refine ⟨fun p hp => by nlinarith [pow_pos hp 2], fun p hp hp2 => ?_⟩
  have h3 : 0 < (2 * p) ^ 2 := by positivity
  have h4 : (2 * p) ^ 4 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by norm_num)
  have h5 : 0 < (2 * p) ^ 4 := by positivity
  have h6 : 0 < 1 - γ ^ 2 * (2 * p) ^ 4 := by nlinarith [sq_nonneg γ]
  have h7 : 0 < 1 - α ^ 2 * (2 * p) ^ 4 := by nlinarith [sq_nonneg α]
  rw [div_lt_div_iff₀ h6 h7]
  have h8 : (1 - α ^ 2) * (2 * p) ^ 2 * (1 - γ ^ 2 * (2 * p) ^ 4) -
      (1 - γ ^ 2) * (2 * p) ^ 2 * (1 - α ^ 2 * (2 * p) ^ 4) =
      (2 * p) ^ 2 * ((γ ^ 2 - α ^ 2) * (1 - (2 * p) ^ 4)) := by ring
  have h9 := mul_pos h3 (mul_pos (sub_pos.2 h1) (sub_pos.2 h4))
  linarith

/-- The expected revenue in the second-price auction of Example 4.3. -/
theorem example_4_3_second_revenue {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
      (fun _ x => x) = (1 + 2 * α) / (3 * (1 + α) ^ 2) := by
  have h1 : (0 : ℝ) < 1 - α := sub_pos.2 hα.2
  have h2 : (0 : ℝ) < 1 + α := by linarith [hα.1]
  rw [uniform_second_revenue (alphaWidths_pos hα) (j := 1) (by
    rw [rival_one, alphaWidths_zero, alphaWidths_one]
    exact one_div_le_one_div_of_le h1 (by linarith [hα.1])), rival_one, alphaWidths_zero,
    alphaWidths_one]
  field_simp
  ring

/-- The expected revenue in the first-price auction of Example 4.3. -/
theorem example_4_3_first_revenue {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
      (uniformBid (alphaWidths α)) =
      ∫ p in (0 : ℝ)..1 / 2, (1 - (1 - α ^ 2) * (2 * p) ^ 2 / (1 - α ^ 2 * (2 * p) ^ 4)) := by
  have hw := alphaWidths_pos hα
  have := uniformLaws_prob hw
  obtain ⟨hB, -⟩ := example_4_3_constants hα
  rw [expRevenue_first (uniformBid_aemeasurable hw) (uniformTop_pos hw).le (uniformBid_ae_mem hw),
    hB]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hp
  simp only [← priceCdf_first, example_4_3_first_cdf hα hp]

/-- **p. 52** (Krishna): an increase in `α` leads to a lower expected price in the second-price
auction and to a higher expected price in the first-price auction. -/
theorem example_4_3_monotone {α γ : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hαγ : α < γ) :
    (secondPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths γ) (alphaWidths_pos hγ))
        (fun _ x => x) <
      (secondPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
        (fun _ x => x) ∧
    (firstPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths α) (alphaWidths_pos hα))
        (uniformBid (alphaWidths α)) <
      (firstPrice (Fin 2) 0).expRevenue (uniformLaws (alphaWidths γ) (alphaWidths_pos hγ))
        (uniformBid (alphaWidths γ)) := by
  have hα0 := hα.1
  constructor
  · rw [example_4_3_second_revenue hα, example_4_3_second_revenue hγ,
      div_lt_div_iff₀ (by have := hγ.1; positivity) (by positivity)]
    nlinarith [mul_nonneg hα0 hγ.1, mul_pos (sub_pos.2 hαγ) (sub_pos.2 hαγ),
      mul_nonneg hα0 (sub_pos.2 hαγ).le, mul_nonneg hγ.1 (sub_pos.2 hαγ).le,
      mul_nonneg (mul_nonneg hα0 hγ.1) (sub_pos.2 hαγ).le]
  · rw [example_4_3_first_revenue hα, example_4_3_first_revenue hγ]
    have hc : ∀ δ ∈ Set.Ico (0 : ℝ) 1, ContinuousOn (fun p : ℝ => 1 - (1 - δ ^ 2) *
        (2 * p) ^ 2 / (1 - δ ^ 2 * (2 * p) ^ 4)) (Set.Icc 0 (1 / 2)) := fun δ hδ => by
      refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
      have h1 : δ ^ 2 < 1 := pow_lt_one₀ hδ.1 hδ.2 (by norm_num)
      have h2 : (2 * p) ^ 4 ≤ 1 := pow_le_one₀ (by linarith [hp.1]) (by linarith [hp.2])
      have h3 : 0 ≤ (2 * p) ^ 4 := by have := hp.1; positivity
      have h4 : 0 < 1 - δ ^ 2 * (2 * p) ^ 4 := by nlinarith [sq_nonneg δ]
      exact h4.ne'
    obtain ⟨-, hmono⟩ := example_4_3_cdf_monotone hα0 hαγ hγ.2
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      (hc α hα) (hc γ hγ) (fun p hp => ?_) ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    · rcases hp.2.eq_or_lt with h1 | h1
      · have h2 : ∀ δ ∈ Set.Ico (0 : ℝ) 1, 1 - (1 - δ ^ 2) * (2 * p) ^ 2 /
            (1 - δ ^ 2 * (2 * p) ^ 4) = 0 := fun δ hδ => by
          have h3 : δ ^ 2 < 1 := pow_lt_one₀ hδ.1 hδ.2 (by norm_num)
          rw [h1]
          norm_num
          rw [div_self (sub_pos.2 h3).ne', sub_self]
        rw [h2 α hα, h2 γ hγ]
      · linarith [hmono p hp.1 h1]
    · linarith [hmono (1 / 4) (by norm_num) (by norm_num)]

/-- **Example 4.3** (Krishna, pp. 51-52). For `α ∈ (0, 1)` let the values be uniformly distributed
on `[0, 1/(1-α)]` and `[0, 1/(1+α)]`. The expected revenue of the first-price auction is above `1/3`
and that of the second-price auction below `1/3`. For `α = 0` both are `1/3`. -/
theorem example_4_3 :
    (∀ α, ∀ hα : α ∈ Set.Ioo (0 : ℝ) 1,
      (secondPrice (Fin 2) 0).expRevenue
        (uniformLaws (alphaWidths α) (alphaWidths_pos ⟨hα.1.le, hα.2⟩)) (fun _ x => x) < 1 / 3 ∧
      1 / 3 < (firstPrice (Fin 2) 0).expRevenue
        (uniformLaws (alphaWidths α) (alphaWidths_pos ⟨hα.1.le, hα.2⟩))
          (uniformBid (alphaWidths α))) ∧
    (secondPrice (Fin 2) 0).expRevenue
      (uniformLaws (alphaWidths 0) (alphaWidths_pos ⟨le_rfl, one_pos⟩)) (fun _ x => x) = 1 / 3 ∧
    (firstPrice (Fin 2) 0).expRevenue
      (uniformLaws (alphaWidths 0) (alphaWidths_pos ⟨le_rfl, one_pos⟩))
        (uniformBid (alphaWidths 0)) = 1 / 3 := by
  have h0 : alphaWidths 0 0 = 1 := by rw [alphaWidths_zero]; norm_num
  have h1 : alphaWidths 0 1 = 1 := by rw [alphaWidths_one]; norm_num
  obtain ⟨h2, h3⟩ := claim_4_3_d_symmetric (alphaWidths_pos (α := 0) ⟨le_rfl, one_pos⟩)
    (h0.trans h1.symm)
  rw [h0] at h2 h3
  refine ⟨fun α hα => ?_, h3, h2⟩
  have h4 := example_4_3_monotone (α := 0) (γ := α) ⟨le_rfl, one_pos⟩ ⟨hα.1.le, hα.2⟩ hα.1
  rwa [h2, h3] at h4

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A first-price auction followed by resale

Krishna, *Auction Theory*, §4.4 (pp. 54-55). Two bidders with independent private values on
`[0, ω]` take part in a first-price auction. Both bids are announced. Then one of the parties makes
a take-it-or-leave-it offer to the other: either the winner offers to sell the object
(`IsSellerOfferEq`), or the loser offers to buy it (`IsBuyerOfferEq`).

A strategy of bidder `i` (`ResaleProfile`) consists of a bid for every value, of a price for every
value and every pair of announced bids, which he offers when it is his turn to make an offer, and
of a rule for accepting offers, which may randomize. Prices are between `0` and `ω`. Not to make an
offer is the same as making one that is rejected, so that it is not modelled separately.

An equilibrium requires that

* offers are accepted if this is strictly profitable, and rejected if it is strictly unprofitable;
  nothing is required of an indifferent bidder;
* at every value, the bid of a bidder together with his plan of offers (a price for every bid of the
  rival) is optimal against all other bids and plans.

These conditions hold in every perfect Bayesian equilibrium, whatever the beliefs after unexpected
bids: see `KrishnaExtensions.ResaleSequential`. Hence what is shown for all equilibria
here holds for those.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Strategies, payoffs and equilibrium -/

/-- Strategies in a first-price auction followed by resale. `offer i x b c` is the price that bidder
`i` with value `x` offers after having bid `b` against the rival's bid `c`, and `accept i x b c p`
is the probability that he then accepts the price `p`. -/
structure ResaleProfile where
  bid : Fin 2 → ℝ → ℝ
  offer : Fin 2 → ℝ → ℝ → ℝ → ℝ
  accept : Fin 2 → ℝ → ℝ → ℝ → ℝ → ℝ

/-- The strategies are measurable, the bids are nonnegative, the prices are in `[0, w]` and the
probabilities in `[0, 1]`. -/
structure ResaleProfile.IsAdmissible (s : ResaleProfile) (w : ℝ) : Prop where
  bid_meas : ∀ i, Measurable (s.bid i)
  offer_meas : ∀ i, Measurable fun z : ℝ × ℝ × ℝ => s.offer i z.1 z.2.1 z.2.2
  accept_meas : ∀ i, Measurable fun z : ℝ × ℝ × ℝ × ℝ => s.accept i z.1 z.2.1 z.2.2.1 z.2.2.2
  bid_nonneg : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ s.bid i x
  offer_mem : ∀ i x b c, s.offer i x b c ∈ Set.Icc 0 w
  accept_mem : ∀ i x b c p, s.accept i x b c p ∈ Set.Icc (0 : ℝ) 1

/-- If the winner makes the offer, the loser accepts prices below his value and rejects prices above
it. -/
def ResaleProfile.BuyerRational (s : ResaleProfile) : Prop :=
  ∀ i x b c p, (p < x → s.accept i x b c p = 1) ∧ (x < p → s.accept i x b c p = 0)

/-- If the loser makes the offer, the winner accepts prices above his value and rejects prices below
it. -/
def ResaleProfile.OwnerRational (s : ResaleProfile) : Prop :=
  ∀ i x b c p, (x < p → s.accept i x b c p = 1) ∧ (p < x → s.accept i x b c p = 0)

/-- The payoff of bidder `i` with value `x` who bids `b` and, if he wins, offers to sell at the
price `q(c)` after the rival's bid `c`, when the rival's value is `t`. If he wins, he gets the price
if it is accepted and the value of the object otherwise, and pays his bid. If he loses, he can
accept the rival's offer. -/
noncomputable def sellerIntegrand (s : ResaleProfile) (i j : Fin 2) (x b : ℝ) (q : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  pairWin 0 b (s.bid j t) *
      (s.accept j t (s.bid j t) b (q (s.bid j t)) * q (s.bid j t) +
        (1 - s.accept j t (s.bid j t) b (q (s.bid j t))) * x - b) +
    pairWin 0 (s.bid j t) b *
      (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * (x - s.offer j t (s.bid j t) b))

/-- The payoff of bidder `i` with value `x` who bids `b` and, if he loses, offers to buy at the
price `q(c)` after the rival's bid `c`, when the rival's value is `t`. -/
noncomputable def buyerIntegrand (s : ResaleProfile) (i j : Fin 2) (x b : ℝ) (q : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  pairWin 0 b (s.bid j t) *
      (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * s.offer j t (s.bid j t) b +
        (1 - s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b)) * x - b) +
    pairWin 0 (s.bid j t) b *
      (s.accept j t (s.bid j t) b (q (s.bid j t)) * (x - q (s.bid j t)))

/-- The expected payoff over the rival's value when the winner makes the offer. -/
noncomputable def sellerPayoff (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (x b : ℝ)
    (q : ℝ → ℝ) : ℝ := ∫ t, sellerIntegrand s i j x b q t ∂E.law

/-- The expected payoff over the rival's value when the loser makes the offer. -/
noncomputable def buyerPayoff (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (x b : ℝ)
    (q : ℝ → ℝ) : ℝ := ∫ t, buyerIntegrand s i j x b q t ∂E.law

/-- **An equilibrium of the first-price auction followed by a take-it-or-leave-it offer of the
winner** (Krishna, p. 55): offers are accepted rationally, and at every value the bid and the plan
of offers are optimal against all bids and all plans. -/
def IsSellerOfferEq (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) : Prop :=
  s.BuyerRational ∧ ∀ i j, j ≠ i → ∀ x ∈ Set.Icc 0 w, ∀ b, ∀ q : ℝ → ℝ, Measurable q →
    (∀ c, q c ∈ Set.Icc 0 w) →
      sellerPayoff (D j) s i j x b q ≤
        sellerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- **An equilibrium of the first-price auction followed by a take-it-or-leave-it offer of the
loser** (Krishna, pp. 55, 57). -/
def IsBuyerOfferEq (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) : Prop :=
  s.OwnerRational ∧ ∀ i j, j ≠ i → ∀ x ∈ Set.Icc 0 w, ∀ b, ∀ q : ℝ → ℝ, Measurable q →
    (∀ c, q c ∈ Set.Icc 0 w) →
      buyerPayoff (D j) s i j x b q ≤
        buyerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- The probability that bidder `i` with value `x` owns the object in the end if his rival has the
value `t`, when the winner makes the offer. -/
noncomputable def sellerOwner (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) : ℝ :=
  pairWin 0 (s.bid i x) (s.bid j t) *
      (1 - s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))) +
    pairWin 0 (s.bid j t) (s.bid i x) *
      s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))

/-- The probability that bidder `i` with value `x` owns the object in the end if his rival has the
value `t`, when the loser makes the offer. -/
noncomputable def buyerOwner (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) : ℝ :=
  pairWin 0 (s.bid i x) (s.bid j t) *
      (1 - s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))) +
    pairWin 0 (s.bid j t) (s.bid i x) *
      s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))

/-- The outcome is **efficient** if almost surely the object is sold, and ends up with a bidder who
values it the most. Here `own i j x t` is the probability that bidder `i` owns the object in the end
if his value is `x` and that of his rival `j` is `t`. -/
def IsResaleEfficient (D : Fin 2 → ValueDist) (s : ResaleProfile)
    (own : Fin 2 → Fin 2 → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂(@Measure.pi (Fin 2) (fun _ => ℝ) _ _ fun i => (D i).law),
    (∃ i, 0 ≤ s.bid i (x i)) ∧ ∀ i j, j ≠ i → 0 < own i j (x i) (x j) → x j ≤ x i

/-! ### Winning probabilities -/

theorem pairWin_add_of_nonneg {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    pairWin 0 c b = 1 - pairWin 0 b c := by linarith [pairWin_add hb hc]

theorem half_le_pairWin {b c : ℝ} (hb : 0 ≤ b) (hcb : c ≤ b) : 1 / 2 ≤ pairWin 0 b c := by
  rcases hcb.eq_or_lt with h | h
  · rw [h, pairWin_self hb]
  · rw [pairWin_of_gt hb h]; norm_num

theorem pairWin_pos_iff {b c : ℝ} (hb : 0 ≤ b) : 0 < pairWin 0 b c ↔ c ≤ b := by
  constructor
  · intro h
    by_contra! hn
    rw [pairWin_of_lt hn] at h
    exact lt_irrefl _ h
  · intro h
    linarith [half_le_pairWin hb h]

/-! ### Pools of values that make the same bid -/

/-- The lower end of the values in `[0, w]` that bid at least `b` according to `g`. -/
noncomputable def poolBot (g : ℝ → ℝ) (w b : ℝ) : ℝ :=
  sSup {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ g t < b)}

/-- The upper end of the values in `[0, w]` that bid at most `b` according to `g`. -/
noncomputable def poolTop (g : ℝ → ℝ) (w b : ℝ) : ℝ :=
  sInf {t | t ∈ Set.Icc 0 w ∧ (t = w ∨ b < g t)}

variable {g : ℝ → ℝ} {w : ℝ}

theorem poolBot_mem (hw : 0 ≤ w) (b : ℝ) : poolBot g w b ∈ Set.Icc 0 w :=
  ⟨le_csSup ⟨w, fun _ ht => ht.1.2⟩ ⟨⟨le_rfl, hw⟩, Or.inl rfl⟩,
    csSup_le ⟨0, ⟨le_rfl, hw⟩, Or.inl rfl⟩ fun _ ht => ht.1.2⟩

theorem poolTop_mem (hw : 0 ≤ w) (b : ℝ) : poolTop g w b ∈ Set.Icc 0 w :=
  ⟨le_csInf ⟨w, ⟨hw, le_rfl⟩, Or.inl rfl⟩ fun _ ht => ht.1.1,
    csInf_le ⟨0, fun _ ht => ht.1.1⟩ ⟨⟨hw, le_rfl⟩, Or.inl rfl⟩⟩

theorem poolBot_mono (hw : 0 ≤ w) : Monotone (poolBot g w) := fun _ _ hab =>
  csSup_le_csSup ⟨w, fun _ ht => ht.1.2⟩ ⟨0, ⟨le_rfl, hw⟩, Or.inl rfl⟩
    fun _ ht => ⟨ht.1, ht.2.imp id fun h => h.trans_le hab⟩

theorem poolTop_mono (hw : 0 ≤ w) : Monotone (poolTop g w) := fun _ _ hab =>
  csInf_le_csInf ⟨0, fun _ ht => ht.1.1⟩ ⟨w, ⟨hw, le_rfl⟩, Or.inl rfl⟩
    fun _ ht => ⟨ht.1, ht.2.imp id fun h => hab.trans_lt h⟩

/-- A value is not below the lower end of its pool. -/
theorem poolBot_le (hg : MonotoneOn g (Set.Icc 0 w)) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    poolBot g w (g x) ≤ x := by
  refine csSup_le ⟨0, ⟨le_rfl, hx.1.trans hx.2⟩, Or.inl rfl⟩ fun t ht => ?_
  rcases ht.2 with h | h
  · rw [h]; exact hx.1
  · by_contra! hn
    exact absurd (hg hx ht.1 hn.le) (not_le.2 h)

/-- A value is not above the upper end of its pool. -/
theorem le_poolTop (hg : MonotoneOn g (Set.Icc 0 w)) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    x ≤ poolTop g w (g x) := by
  refine le_csInf ⟨w, ⟨hx.1.trans hx.2, le_rfl⟩, Or.inl rfl⟩ fun t ht => ?_
  rcases ht.2 with h | h
  · rw [h]; exact hx.2
  · by_contra! hn
    exact absurd (hg ht.1 hx hn.le) (not_le.2 h)

/-- The values between the lower end of the pool of `x` and `x` make the same bid. -/
theorem eq_of_poolBot_lt (hg : MonotoneOn g (Set.Icc 0 w)) {x t : ℝ} (hx : x ∈ Set.Icc 0 w)
    (h1 : poolBot g w (g x) < t) (h2 : t ≤ x) : g t = g x := by
  have ht : t ∈ Set.Icc 0 w :=
    ⟨(poolBot_mem (hx.1.trans hx.2) _).1.trans h1.le, h2.trans hx.2⟩
  refine le_antisymm (hg ht hx h2) ?_
  by_contra! hn
  have hbdd : BddAbove {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ g t < g x)} := ⟨w, fun _ ht => ht.1.2⟩
  exact absurd (le_csSup hbdd ⟨ht, Or.inr hn⟩) (not_le.2 h1)

/-- The values between `x` and the upper end of the pool of `x` make the same bid. -/
theorem eq_of_lt_poolTop (hg : MonotoneOn g (Set.Icc 0 w)) {x t : ℝ} (hx : x ∈ Set.Icc 0 w)
    (h1 : t < poolTop g w (g x)) (h2 : x ≤ t) : g t = g x := by
  have ht : t ∈ Set.Icc 0 w :=
    ⟨hx.1.trans h2, h1.le.trans (poolTop_mem (hx.1.trans hx.2) _).2⟩
  refine le_antisymm ?_ (hg hx ht h2)
  by_contra! hn
  have hbdd : BddBelow {t | t ∈ Set.Icc 0 w ∧ (t = w ∨ g x < g t)} := ⟨0, fun _ ht => ht.1.1⟩
  exact absurd (csInf_le hbdd ⟨ht, Or.inr hn⟩) (not_le.2 h1)

/-! ### Integrability -/

variable {s : ResaleProfile}

theorem sellerIntegrand_measurable (hs : s.IsAdmissible w) (i j : Fin 2) (x b : ℝ) {q : ℝ → ℝ}
    (hq : Measurable q) : Measurable (sellerIntegrand s i j x b q) := by
  have hb := hs.bid_meas j
  have h1 : Measurable fun t => pairWin 0 b (s.bid j t) :=
    (measurable_pairWin 0).comp (measurable_const.prodMk hb)
  have h2 : Measurable fun t => pairWin 0 (s.bid j t) b :=
    (measurable_pairWin 0).comp (hb.prodMk measurable_const)
  have h3 : Measurable fun t => s.accept j t (s.bid j t) b (q (s.bid j t)) :=
    (hs.accept_meas j).comp
      (measurable_id.prodMk (hb.prodMk (measurable_const.prodMk (hq.comp hb))))
  have h4 : Measurable fun t => s.offer j t (s.bid j t) b :=
    (hs.offer_meas j).comp (measurable_id.prodMk (hb.prodMk measurable_const))
  have h5 : Measurable fun t => s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) :=
    (hs.accept_meas i).comp
      (measurable_const.prodMk (measurable_const.prodMk (hb.prodMk h4)))
  unfold sellerIntegrand
  exact (h1.mul (((h3.mul (hq.comp hb)).add ((measurable_const.sub h3).mul
    measurable_const)).sub measurable_const)).add (h2.mul (h5.mul (measurable_const.sub h4)))

theorem buyerIntegrand_measurable (hs : s.IsAdmissible w) (i j : Fin 2) (x b : ℝ) {q : ℝ → ℝ}
    (hq : Measurable q) : Measurable (buyerIntegrand s i j x b q) := by
  have hb := hs.bid_meas j
  have h1 : Measurable fun t => pairWin 0 b (s.bid j t) :=
    (measurable_pairWin 0).comp (measurable_const.prodMk hb)
  have h2 : Measurable fun t => pairWin 0 (s.bid j t) b :=
    (measurable_pairWin 0).comp (hb.prodMk measurable_const)
  have h3 : Measurable fun t => s.accept j t (s.bid j t) b (q (s.bid j t)) :=
    (hs.accept_meas j).comp
      (measurable_id.prodMk (hb.prodMk (measurable_const.prodMk (hq.comp hb))))
  have h4 : Measurable fun t => s.offer j t (s.bid j t) b :=
    (hs.offer_meas j).comp (measurable_id.prodMk (hb.prodMk measurable_const))
  have h5 : Measurable fun t => s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) :=
    (hs.accept_meas i).comp
      (measurable_const.prodMk (measurable_const.prodMk (hb.prodMk h4)))
  unfold buyerIntegrand
  exact (h1.mul (((h5.mul h4).add ((measurable_const.sub h5).mul
    measurable_const)).sub measurable_const)).add (h2.mul (h3.mul (measurable_const.sub
      (hq.comp hb))))

/-- A bound for payoffs of the form `u (a p + (1 - a) x - b) + v (a' (x - p'))`. -/
theorem resale_bound {u v a a' p p' x b : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (ha' : a' ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc 0 w) (hp' : p' ∈ Set.Icc 0 w) (hx : x ∈ Set.Icc 0 w) :
    |u * (a * p + (1 - a) * x - b) + v * (a' * (x - p'))| ≤ 2 * w + |b| := by
  have h1 : |a * p + (1 - a) * x - b| ≤ w + |b| := by
    have h2 : a * p + (1 - a) * x ≤ w := by
      nlinarith [mul_le_mul_of_nonneg_left hp.2 ha.1,
        mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 ha.2)]
    have h3 : 0 ≤ a * p + (1 - a) * x :=
      add_nonneg (mul_nonneg ha.1 hp.1) (mul_nonneg (sub_nonneg.2 ha.2) hx.1)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le b, le_abs_self b]
  have h2 : |x - p'| ≤ w := abs_le.2 ⟨by linarith [hx.1, hp'.2], by linarith [hx.2, hp'.1]⟩
  have h3 : |u * (a * p + (1 - a) * x - b)| ≤ w + |b| := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans h1
  have h4 : |v * (a' * (x - p'))| ≤ w := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv.1, abs_of_nonneg ha'.1]
    exact (mul_le_of_le_one_left (mul_nonneg ha'.1 (abs_nonneg _)) hv.2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) ha'.2).trans h2)
  exact (abs_add_le _ _).trans (by linarith)

theorem sellerIntegrand_integrable (hs : s.IsAdmissible w) (E : ValueDist) (i j : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc 0 w) (b : ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w) : Integrable (sellerIntegrand s i j x b q) E.law := by
  have := E.isProbabilityMeasure_law
  refine Integrable.of_bound (sellerIntegrand_measurable hs i j x b hq).aestronglyMeasurable
    (2 * w + |b|) (Eventually.of_forall fun t => ?_)
  exact resale_bound ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩
    ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩ (hs.accept_mem _ _ _ _ _)
    (hs.accept_mem _ _ _ _ _) (hqw _) (hs.offer_mem _ _ _ _) hx

theorem buyerIntegrand_integrable (hs : s.IsAdmissible w) (E : ValueDist) (i j : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc 0 w) (b : ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w) : Integrable (buyerIntegrand s i j x b q) E.law := by
  have := E.isProbabilityMeasure_law
  refine Integrable.of_bound (buyerIntegrand_measurable hs i j x b hq).aestronglyMeasurable
    (2 * w + |b|) (Eventually.of_forall fun t => ?_)
  exact resale_bound ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩
    ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩ (hs.accept_mem _ _ _ _ _)
    (hs.accept_mem _ _ _ _ _) (hs.offer_mem _ _ _ _) (hqw _) hx

/-- A bidder's plan of offers after his bid is measurable. -/
theorem offer_plan_measurable (hs : s.IsAdmissible w) (i : Fin 2) (x b : ℝ) :
    Measurable (s.offer i x b) :=
  (hs.offer_meas i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-! ### Efficiency for almost every pair of values -/

/-- Under efficiency the owner is the bidder with the higher value, for almost every value of the
one bidder and almost every value of the other. -/
theorem resale_efficient_ae {D : Fin 2 → ValueDist} {own : Fin 2 → Fin 2 → ℝ → ℝ → ℝ}
    (h : IsResaleEfficient D s own) {i j : Fin 2} (hij : j ≠ i) :
    ∀ᵐ x ∂(D i).law, ∀ᵐ t ∂(D j).law, (0 < own i j x t → t ≤ x) ∧ (0 < own j i t x → x ≤ t) := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  rcases eq_or_eq_rival i j with rfl | rfl
  · exact absurd rfl hij
  · exact ae_ae_of_ae_pi (μ := fun i => (D i).law) h i fun y hy =>
      ⟨hy.2 i _ hij, hy.2 _ i hij.symm⟩

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Payments that are the same as in an efficient second-price auction

The analytic core of Krishna, *Auction Theory*, §4.4 (pp. 55-57), without the resale stage. In an
efficient equilibrium the profit `U_i` of bidder `i` satisfies

`U_i(z) ≥ U_i(x) + (z - x) F_j(x)`,

because a bidder can behave as if his value were `x`. If moreover a bidder with value `x` simply
wins against all lower values, so that `U_i(x) = F_j(x) (x - β_i(x))`, then his bid is
`β_i(x) = E[X_j | X_j < x]` (`efficient_bid_eq`). Two bidders whose bids are ordered as their values
then have the same distribution of values (`efficient_bids_F_eq`), whether or not the expected
values are different.

All conditions are needed for almost every value only.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {E : ValueDist} {w : ℝ}

/-- A property of almost every value holds at some value in every interval `(a, b)`, together with a
second one. -/
theorem exists_good (hw : E.ω = (w : EReal)) {G : Set ℝ} (hG : ∀ᵐ x ∂E.law, x ∈ G) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ w) : ∃ x ∈ G, a < x ∧ x < b := by
  obtain ⟨x, hx, hxG⟩ := exists_mem_Ioo_of_ae hw hG ha hab hb
  exact ⟨x, hxG, hx.1, hx.2⟩

/-- If increments of `V` between nearby points of a dense set `G` are at most `ε` times the
distance, then so are all increments between points of `G`. -/
theorem increments_chain (hw : E.ω = (w : EReal)) {G : Set ℝ} (hG : ∀ᵐ x ∂E.law, x ∈ G)
    (hG0 : ∀ x ∈ G, x ∈ Set.Ioo 0 w) {V : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ G, ∀ z ∈ G, x < z → z - x < δ → |V z - V x| ≤ ε * (z - x)) (n : ℕ) :
    ∀ x ∈ G, ∀ z ∈ G, x < z → z - x < (n : ℝ) * (δ / 2) → |V z - V x| ≤ ε * (z - x) := by
  induction n with
  | zero =>
    intro x _ z _ hxz hlt
    simp only [Nat.cast_zero, zero_mul] at hlt
    linarith
  | succ n ih =>
    intro x hx z hz hxz hlt
    rcases lt_or_ge (z - x) δ with h1 | h1
    · exact h x hx z hz hxz h1
    · obtain ⟨y, hy, hy1, hy2⟩ := exists_good hw hG (a := z - δ) (b := z - δ / 2)
        (by linarith [(hG0 x hx).1]) (by linarith) (by linarith [(hG0 z hz).2])
      push_cast at hlt
      have h2 := ih x hx y hy (by linarith) (by linarith)
      have h3 := h y hy z hz (by linarith) (by linarith)
      have h4 := abs_sub_le (V z) (V y) (V x)
      linarith

/-- **The payments in an efficient equilibrium** (Krishna, (4.30), p. 56). If `U` satisfies the
incentive constraints with the winning probability `F`, and the profit is `F(x) (x - b(x))` with
`b(x) ≥ 0`, both for almost every value, then `F(x) b(x) = x F(x) - ∫₀ˣ F`, which is
`∫₀ˣ t f(t) dt`.
-/
theorem efficient_bid_eq (hw : E.ω = (w : EReal)) {F U b : ℝ → ℝ} (hF : Continuous F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) (hFm : Monotone F) {G : Set ℝ}
    (hG : ∀ᵐ x ∂E.law, x ∈ G) (hG0 : ∀ x ∈ G, x ∈ Set.Ioo 0 w)
    (hU : ∀ x ∈ G, ∀ z ∈ G, U x + (z - x) * F x ≤ U z)
    (hU0 : ∀ x ∈ G, 0 ≤ U x) (hUb : ∀ x ∈ G, U x = F x * (x - b x)) (hb : ∀ x ∈ G, 0 ≤ b x) :
    ∀ x ∈ G, F x * b x = x * F x - ∫ t in (0 : ℝ)..x, F t := by
  have hw0 : 0 < w := by have := E.ω_pos; rw [hw] at this; exact_mod_cast this
  set V : ℝ → ℝ := fun x => U x - ∫ t in (0 : ℝ)..x, F t with hV
  have hint : ∀ a b, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable a b
  have hVV : ∀ x ∈ G, ∀ z ∈ G, x < z → |V z - V x| ≤ (F z - F x) * (z - x) := by
    intro x hx z hz hxz
    have h1 := hU x hx z hz
    have h2 := hU z hz x hx
    have h3 := intervalIntegral.integral_mono_on hxz.le
      (intervalIntegrable_const (μ := volume) (c := F x)) (hint x z) fun t ht => hFm ht.1
    have h4 := intervalIntegral.integral_mono_on hxz.le (hint x z)
      (intervalIntegrable_const (μ := volume) (c := F z)) fun t ht => hFm ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
    have h5 := intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x z)
    simp only [hV]
    rw [abs_le]
    constructor <;> nlinarith
  -- `V` is constant on `G`
  have hconst : ∀ x ∈ G, ∀ z ∈ G, x < z → V z = V x := by
    intro x hx z hz hxz
    have hle : ∀ ε, 0 < ε → |V z - V x| ≤ ε * (z - x) := by
      intro ε hε
      have huc := (isCompact_Icc (a := (0 : ℝ)) (b := w)).uniformContinuousOn_of_continuous
        hF.continuousOn
      obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
      obtain ⟨n, hn⟩ := exists_nat_gt ((z - x) / (δ / 2))
      refine increments_chain hw hG hG0 hδ (fun x hx z hz hxz hd => ?_) n x hx z hz hxz
        ((div_lt_iff₀ (half_pos hδ)).1 hn)
      refine (hVV x hx z hz hxz).trans (mul_le_mul_of_nonneg_right ?_ (sub_pos.2 hxz).le)
      have h1 := hδF z ⟨(hG0 z hz).1.le, (hG0 z hz).2.le⟩ x ⟨(hG0 x hx).1.le, (hG0 x hx).2.le⟩
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxz)]; exact hd)
      rw [Real.dist_eq] at h1
      exact ((le_abs_self _).trans_lt h1).le
    have h0 : |V z - V x| ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have := hle (η / (z - x)) (div_pos hη (sub_pos.2 hxz))
      rwa [div_mul_cancel₀ _ (sub_pos.2 hxz).ne', ← zero_add η] at this
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _)))
  -- and it vanishes at `0`
  have hsmall : ∀ x ∈ G, |V x| ≤ x := by
    intro x hx
    have hx0 := (hG0 x hx).1
    have h1 := intervalIntegral.integral_mono_on hx0.le (hint 0 x)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun t _ => hF1 t
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
    have h2 := intervalIntegral.integral_nonneg (μ := volume) hx0.le fun t _ => hF0 t
    have h3 : U x ≤ x := by
      rw [hUb x hx]
      have := hb x hx
      have := hF0 x
      have := hF1 x
      have h4 : F x * (x - b x) ≤ F x * x := mul_le_mul_of_nonneg_left (by linarith) (hF0 x)
      nlinarith
    simp only [hV]
    rw [abs_le]
    constructor <;> linarith [hU0 x hx]
  have hzero : ∀ x ∈ G, V x = 0 := by
    intro x hx
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _))
    obtain ⟨y, hy, hy0, hy1⟩ := exists_good hw hG le_rfl (lt_min hη (hG0 x hx).1)
      ((min_le_right _ _).trans (hG0 x hx).2.le)
    rw [hconst y hy x hx (hy1.trans_le (min_le_right _ _)), zero_add]
    exact (hsmall y hy).trans (hy1.le.trans (min_le_left _ _))
  intro x hx
  have h1 := hzero x hx
  simp only [hV] at h1
  rw [hUb x hx] at h1
  linarith

/-- `∫₀ˣ F > 0` for `x > 0`. -/
theorem integral_F_pos (E : ValueDist) {x : ℝ} (hx : 0 < x) : 0 < ∫ t in (0 : ℝ)..x, E.F t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (E.F_continuous.intervalIntegrable _ _)
    (fun _ ht => E.F_pos ht.1) hx

/-- If `∫₀ˣ F / F(x)` is the same for two distributions on `[0, w]`, then the distributions are the
same. -/
theorem F_eq_of_integral_ratio {E₀ E₁ : ValueDist} (h0 : E₀.ω = (w : EReal))
    (h1 : E₁.ω = (w : EReal))
    (h : ∀ x ∈ Set.Ioo 0 w, (∫ t in (0 : ℝ)..x, E₀.F t) * E₁.F x =
      (∫ t in (0 : ℝ)..x, E₁.F t) * E₀.F x) : E₀.F = E₁.F := by
  have hw0 : 0 < w := by have := E₀.ω_pos; rw [h0] at this; exact_mod_cast this
  set g : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, E₀.F t) / ∫ t in (0 : ℝ)..x, E₁.F t with hg
  have hd : ∀ (E : ValueDist) x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, E.F t) (E.F x) x :=
    fun E x => intervalIntegral.integral_hasDerivAt_right (E.F_continuous.intervalIntegrable _ _)
      E.F_continuous.stronglyMeasurable.stronglyMeasurableAtFilter E.F_continuous.continuousAt
  have hgd : ∀ x ∈ Set.Ioo 0 w, HasDerivAt g 0 x := fun x hx => by
    refine ((hd E₀ x).div (hd E₁ x) (integral_F_pos E₁ hx.1).ne').congr_deriv ?_
    rw [div_eq_zero_iff]
    exact Or.inl (by linarith [h x hx])
  -- hence `g` is constant
  have hgconst : ∀ x ∈ Set.Ioo 0 w, ∀ y ∈ Set.Ioo 0 w, x ≤ y → g x = g y := by
    intro x hx y hy hxy
    have hsub : ∀ t ∈ Set.Icc x y, t ∈ Set.Ioo 0 w := fun t ht =>
      ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
    have hc : ContinuousOn g (Set.Icc x y) := fun t ht =>
      (hgd t (hsub t ht)).continuousAt.continuousWithinAt
    have hdd : DifferentiableOn ℝ g (interior (Set.Icc x y)) := fun t ht =>
      (hgd t (hsub t (interior_subset ht))).differentiableAt.differentiableWithinAt
    exact le_antisymm
      (monotoneOn_of_deriv_nonneg (convex_Icc x y) hc hdd
        (fun t ht => (hgd t (hsub t (interior_subset ht))).deriv.ge)
        ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)
      (antitoneOn_of_deriv_nonpos (convex_Icc x y) hc hdd
        (fun t ht => (hgd t (hsub t (interior_subset ht))).deriv.le)
        ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)
  have hm : w / 2 ∈ Set.Ioo 0 w := ⟨half_pos hw0, half_lt_self hw0⟩
  set k := g (w / 2) with hk
  have hkF : ∀ x ∈ Set.Ioo 0 w, E₀.F x = k * E₁.F x := fun x hx => by
    have h2 : g x = k := by
      rcases le_total x (w / 2) with h3 | h3
      · exact hgconst x hx _ hm h3
      · exact (hgconst _ hm x hx h3).symm
    have h4 := integral_F_pos E₁ hx.1
    have h5 := h x hx
    rw [hg] at h2
    simp only at h2
    rw [div_eq_iff h4.ne'] at h2
    rw [h2] at h5
    have : (∫ t in (0 : ℝ)..x, E₁.F t) * (k * E₁.F x) = (∫ t in (0 : ℝ)..x, E₁.F t) * E₀.F x := by
      linarith
    exact (mul_left_cancel₀ h4.ne' this).symm
  have hk1 : k = 1 := by
    have hl : ∀ E : ValueDist, Tendsto E.F (𝓝[<] w) (𝓝 (E.F w)) := fun E =>
      (E.F_continuous.tendsto w).mono_left nhdsWithin_le_nhds
    have h2 : E₀.F w = k * E₁.F w := tendsto_nhds_unique (hl E₀)
      (((hl E₁).const_mul k).congr' (by
        filter_upwards [Ioo_mem_nhdsLT hw0] with x hx using (hkF x hx).symm))
    rw [E₀.F_eq_one (by rw [h0]), E₁.F_eq_one (by rw [h1]), mul_one] at h2
    exact h2.symm
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [E₀.F_eq_zero hx, E₁.F_eq_zero hx]
  rcases lt_or_ge x w with hx2 | hx2
  · rw [hkF x ⟨hx, hx2⟩, hk1, one_mul]
  · rw [E₀.F_eq_one (by rw [h0]; exact_mod_cast hx2), E₁.F_eq_one (by rw [h1]; exact_mod_cast hx2)]

/-- **Efficient bids force equal distributions.** Suppose that for almost every value `x` the bid of
bidder `i` is `β_i(x) = x - ∫₀ˣ F_j / F_j(x)`, that is `E[X_j | X_j < x]`, and that the bids of the
two bidders are ordered in the same way as their values. Then `F_1 = F_2`. -/
theorem efficient_bids_F_eq {D : Fin 2 → ValueDist} (hw : ∀ i, (D i).ω = (w : EReal))
    {β : Fin 2 → ℝ → ℝ} {G : Fin 2 → Set ℝ} (hG : ∀ i, ∀ᵐ x ∂(D i).law, x ∈ G i)
    (hG0 : ∀ i, ∀ x ∈ G i, x ∈ Set.Ioo 0 w)
    (hord : ∀ i j, j ≠ i → ∀ t, 0 < t → ∀ x, t < x → x < w → β j t < β i x)
    (hbid : ∀ i j, j ≠ i → ∀ x ∈ G i,
      (D j).F x * β i x = x * (D j).F x - ∫ t in (0 : ℝ)..x, (D j).F t) :
    (D 0).F = (D 1).F := by
  set A : Fin 2 → ℝ → ℝ := fun j x => x - (∫ t in (0 : ℝ)..x, (D j).F t) / (D j).F x with hA
  have hAc : ∀ j, ∀ x ∈ Set.Ioo 0 w, ContinuousAt (A j) x := fun j x hx =>
    continuousAt_id.sub ((intervalIntegral.continuous_primitive
      (fun a b => (D j).F_continuous.intervalIntegrable a b) 0).continuousAt.div
        (D j).F_continuous.continuousAt ((D j).F_pos hx.1).ne')
  have hβA : ∀ i j, j ≠ i → ∀ x ∈ G i, β i x = A j x := fun i j hij x hx => by
    have h1 := (D j).F_pos (hG0 i x hx).1
    have h2 := hbid i j hij x hx
    simp only [hA]
    field_simp
    linarith
  have hle : ∀ i j, j ≠ i → ∀ x ∈ Set.Ioo 0 w, A i x ≤ A j x := by
    intro i j hij x hx
    by_contra! hn
    obtain ⟨m, hm1, hm2⟩ := exists_between hn
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (((hAc i x hx).eventually (lt_mem_nhds hm2)).and
        ((hAc j x hx).eventually (gt_mem_nhds hm1)))
    obtain ⟨t, ht, ht1, ht2⟩ := exists_good (hw j) (hG j) (a := max 0 (x - ε)) (b := x)
      (le_max_left _ _) (max_lt hx.1 (by linarith)) hx.2.le
    obtain ⟨y, hy, hy1, hy2⟩ := exists_good (hw i) (hG i) (a := x) (b := min w (x + ε))
      hx.1.le (lt_min hx.2 (by linarith)) (min_le_left _ _)
    have ht3 := (max_lt_iff.1 ht1).2
    have hy3 := (lt_min_iff.1 hy2).2
    have h1 := (hball (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
    have h2 := (hball (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).2
    have h3 := hord i j hij t (hG0 j t ht).1 y (ht2.trans hy1) (hG0 i y hy).2
    rw [hβA j i hij.symm t ht, hβA i j hij y hy] at h3
    linarith
  refine F_eq_of_integral_ratio (hw 0) (hw 1) fun x hx => ?_
  have h1 := le_antisymm (hle 0 1 (by decide) x hx) (hle 1 0 (by decide) x hx)
  have f0 := (D 0).F_pos hx.1
  have f1 := (D 1).F_pos hx.1
  simp only [hA] at h1
  have h2 : (∫ t in (0 : ℝ)..x, (D 0).F t) / (D 0).F x =
      (∫ t in (0 : ℝ)..x, (D 1).F t) / (D 1).F x := by linarith
  rwa [div_eq_div_iff f0.ne' f1.ne'] at h2

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Resale at a price offered by the loser

Krishna, *Auction Theory*, §4.4 (pp. 55-58): the variant of the first-price auction with resale in
which the losing bidder makes a take-it-or-leave-it offer to the winner. The argument mirrors that
of `KrishnaExtensions.ResaleSellerOffers`:

* an offer to buy is not above the highest value of the pool that made the winning bid
  (`buyerEq_offer_le`);
* a bidder with a value inside an interval on which the rival's bid is constant bids more than this
  constant, because otherwise he would hold on for a lower resale price (`buyerEq_lt_bid_of_pool`),
  and this contradicts the incentive constraints (`buyerEq_no_pool`);
* without pooling, the bids are ordered as the values (`buyerEq_order`).

`buyerEq_F_eq` concludes that the two value distributions are the same.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### What an offer to buy is worth -/

/-- The gain of a loser with value `x` who can buy at the price `q`, but does not buy at a loss,
from an owner with value `t` who accepts whenever this does not hurt him. -/
noncomputable def buyGain (x t q : ℝ) : ℝ := if t ≤ q then max (x - q) 0 else 0

theorem buyGain_nonneg (x t q : ℝ) : 0 ≤ buyGain x t q := by
  unfold buyGain; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem buyGain_le {w x t q : ℝ} (hx : x ∈ Set.Icc 0 w) (hq : q ∈ Set.Icc 0 w) :
    buyGain x t q ≤ w := by
  unfold buyGain; split_ifs
  · exact max_le (by linarith [hx.2, hq.1]) (hx.1.trans hx.2)
  · exact hx.1.trans hx.2

theorem buyGain_measurable {q : ℝ → ℝ} (hq : Measurable q) (x : ℝ) :
    Measurable fun t => buyGain x t (q t) := by
  unfold buyGain
  exact Measurable.ite (measurableSet_le measurable_id hq)
    ((measurable_const.sub hq).max measurable_const) measurable_const

/-- A rational owner makes an offer worth at most `buyGain`. -/
theorem purchase_le_buyGain {a x t q : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : q < t → a = 0) :
    a * (x - q) ≤ buyGain x t q := by
  unfold buyGain; split_ifs with hq
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (x - q) 0) ha.1,
      mul_le_mul_of_nonneg_right ha.2 (le_max_right (x - q) 0)]
  · rw [h (not_le.1 hq), zero_mul]

/-- By offering slightly more a loser obtains almost `buyGain`. -/
theorem buyGain_sub_le {a x t q ε : ℝ} (hε : 0 < ε) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h : t < min (q + ε) x → a = 1) :
    buyGain x t q - ε ≤ a * (x - min (q + ε) x) := by
  have hge : 0 ≤ a * (x - min (q + ε) x) :=
    mul_nonneg ha.1 (sub_nonneg.2 (min_le_right _ _))
  unfold buyGain; split_ifs with hq
  · rcases le_or_gt x (q + ε) with h1 | h1
    · have : max (x - q) 0 ≤ ε := max_le (by linarith) hε.le
      linarith
    · have h2 : min (q + ε) x = q + ε := min_eq_left h1.le
      rw [h (by rw [h2]; linarith), h2, max_eq_left (by linarith)]
      linarith
  · linarith

variable {D : Fin 2 → ValueDist} {w : ℝ} {s : ResaleProfile}

theorem ae_mem_Ioo_width (hw : ∀ i, (D i).ω = (w : EReal)) (i : Fin 2) :
    ∀ᵐ t ∂(D i).law, t ∈ Set.Ioo 0 w := ae_mem_Ioo (w := fun _ => w) hw i

theorem ae_ne_value (E : ValueDist) (x : ℝ) : ∀ᵐ t ∂E.law, t ≠ x := by
  have := E.noAtoms_law
  exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)

/-- The equilibrium payoff of bidder `i` with value `x`. -/
noncomputable def buyerProfit (D : Fin 2 → ValueDist) (s : ResaleProfile) (i j : Fin 2) (x : ℝ) :
    ℝ := buyerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- The payoff from any bid `b` and any target prices `q` is a lower bound for the equilibrium
payoff, if purchases are valued by `buyGain`. -/
theorem buyerEq_ge (hs : s.IsAdmissible w) (h : IsBuyerOfferEq D w s) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 w) (b : ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w) :
    Integrable (fun t => pairWin 0 b (s.bid j t) *
        (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * s.offer j t (s.bid j t) b +
          (1 - s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b)) * x - b) +
        pairWin 0 (s.bid j t) b * buyGain x t (q (s.bid j t))) (D j).law ∧
      ∫ t, (pairWin 0 b (s.bid j t) *
        (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * s.offer j t (s.bid j t) b +
          (1 - s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b)) * x - b) +
        pairWin 0 (s.bid j t) b * buyGain x t (q (s.bid j t))) ∂(D j).law ≤
          buyerProfit D s i j x := by
  have hlaw := (D j).isProbabilityMeasure_law
  have hb := hs.bid_meas j
  have h1 : Measurable fun t => pairWin 0 b (s.bid j t) :=
    (measurable_pairWin 0).comp (measurable_const.prodMk hb)
  have h2 : Measurable fun t => pairWin 0 (s.bid j t) b :=
    (measurable_pairWin 0).comp (hb.prodMk measurable_const)
  have h4 : Measurable fun t => s.offer j t (s.bid j t) b :=
    (hs.offer_meas j).comp (measurable_id.prodMk (hb.prodMk measurable_const))
  have h5 : Measurable fun t => s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) :=
    (hs.accept_meas i).comp
      (measurable_const.prodMk (measurable_const.prodMk (hb.prodMk h4)))
  have hint : Integrable (fun t => pairWin 0 b (s.bid j t) *
      (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * s.offer j t (s.bid j t) b +
        (1 - s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b)) * x - b) +
      pairWin 0 (s.bid j t) b * buyGain x t (q (s.bid j t))) (D j).law := by
    refine Integrable.of_bound ((h1.mul (((h5.mul h4).add ((measurable_const.sub h5).mul
      measurable_const)).sub measurable_const)).add
        (h2.mul (buyGain_measurable (hq.comp hb) x))).aestronglyMeasurable
      (2 * w + |b|) (Eventually.of_forall fun t => ?_)
    have h6 := resale_bound (w := w) (a' := 1) (b := b) (p' := x - buyGain x t (q (s.bid j t)))
      ⟨pairWin_nonneg 0 b (s.bid j t), pairWin_le_one _ _ _⟩
      ⟨pairWin_nonneg 0 (s.bid j t) b, pairWin_le_one _ _ _⟩
      (hs.accept_mem i x b (s.bid j t) (s.offer j t (s.bid j t) b)) ⟨zero_le_one, le_rfl⟩
      (hs.offer_mem j t (s.bid j t) b) ⟨by
        have h7 : buyGain x t (q (s.bid j t)) ≤ x := by
          unfold buyGain; split_ifs
          · exact max_le (by linarith [(hqw (s.bid j t)).1]) hx.1
          · exact hx.1
        linarith, by linarith [buyGain_nonneg x t (q (s.bid j t)), hx.2]⟩ hx
    rw [Real.norm_eq_abs]
    simpa using h6
  refine ⟨hint, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hq' : Measurable fun c => min (q c + ε) x := (hq.add_const ε).min measurable_const
  have hq'w : ∀ c, min (q c + ε) x ∈ Set.Icc 0 w := fun c =>
    ⟨le_min (by linarith [(hqw c).1]) hx.1, (min_le_right _ _).trans hx.2⟩
  have h6 := h.2 i j hij x hx b _ hq' hq'w
  have h7 : ∫ t, (pairWin 0 b (s.bid j t) *
        (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) * s.offer j t (s.bid j t) b +
          (1 - s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b)) * x - b) +
        pairWin 0 (s.bid j t) b * buyGain x t (q (s.bid j t))) ∂(D j).law ≤
      ∫ t, (buyerIntegrand s i j x b (fun c => min (q c + ε) x) t + ε) ∂(D j).law := by
    refine integral_mono hint ((buyerIntegrand_integrable hs (D j) i j hx b hq' hq'w).add
      (integrable_const ε)) fun t => ?_
    have h8 := buyGain_sub_le (x := x) (t := t) (q := q (s.bid j t)) hε
      (hs.accept_mem j t (s.bid j t) b (min (q (s.bid j t) + ε) x))
      (h.1 j t (s.bid j t) b (min (q (s.bid j t) + ε) x)).1
    have h9 := pairWin_nonneg 0 (s.bid j t) b
    have h10 := pairWin_le_one 0 (s.bid j t) b
    simp only [buyerIntegrand]
    nlinarith [mul_le_mul_of_nonneg_left h8 h9]
  rw [integral_add (buyerIntegrand_integrable hs (D j) i j hx b hq' hq'w) (integrable_const ε),
    integral_const, probReal_univ, one_smul] at h7
  exact h7.trans (by unfold buyerProfit; unfold buyerPayoff at h6 ⊢; linarith)

/-- **Optimal offers.** If the prices `q` are never worse for bidder `i` than those that he offers
in equilibrium, then they are almost surely not better. -/
theorem buyerEq_no_improvement (hs : s.IsAdmissible w) (h : IsBuyerOfferEq D w s) {i j : Fin 2}
    (hij : j ≠ i) {x : ℝ} (hx : x ∈ Set.Icc 0 w) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w)
    (hle : ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid j t) (s.bid i x) →
      s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) *
          (x - s.offer i x (s.bid i x) (s.bid j t)) ≤ buyGain x t (q (s.bid j t))) :
    ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid j t) (s.bid i x) →
      s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) *
          (x - s.offer i x (s.bid i x) (s.bid j t)) = buyGain x t (q (s.bid j t)) := by
  obtain ⟨h1, h2⟩ := buyerEq_ge hs h hij hx (s.bid i x) hq hqw
  have h3 := buyerIntegrand_integrable hs (D j) i j hx (s.bid i x)
    (offer_plan_measurable hs i x (s.bid i x)) fun c => hs.offer_mem i x (s.bid i x) c
  have h4 := integral_sub h1 h3
  have h5 : 0 ≤ᵐ[(D j).law] fun t =>
      (pairWin 0 (s.bid i x) (s.bid j t) *
        (s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)) *
            s.offer j t (s.bid j t) (s.bid i x) +
          (1 - s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))) * x -
            s.bid i x) +
        pairWin 0 (s.bid j t) (s.bid i x) * buyGain x t (q (s.bid j t))) -
      buyerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t := by
    filter_upwards [hle] with t ht
    simp only [buyerIntegrand, Pi.zero_apply]
    rcases (pairWin_nonneg 0 (s.bid j t) (s.bid i x)).eq_or_lt with h6 | h6
    · rw [← h6]; simp
    · nlinarith [mul_le_mul_of_nonneg_left (ht h6) h6.le]
  have h6 := (integral_eq_zero_iff_of_nonneg_ae h5 (h1.sub h3)).1 (by
    refine le_antisymm ?_ (integral_nonneg_of_ae h5)
    rw [h4]
    unfold buyerProfit buyerPayoff at h2
    linarith)
  filter_upwards [h6] with t ht hpos
  simp only [buyerIntegrand, Pi.zero_apply] at ht
  have h7 : pairWin 0 (s.bid j t) (s.bid i x) * (buyGain x t (q (s.bid j t)) -
      s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) *
          (x - s.offer i x (s.bid i x) (s.bid j t))) = 0 := by linarith
  rcases mul_eq_zero.1 h7 with h8 | h8
  · exact absurd h8 hpos.ne'
  · linarith

/-- **A loser does not offer more for the object than the highest value in the pool of values that
make the rival's bid.** -/
theorem buyerEq_offer_le (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s) {i j : Fin 2}
    (hij : j ≠ i) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid j t) (s.bid i x) →
      s.offer i x (s.bid i x) (s.bid j t) ≤ poolTop (s.bid j) w (s.bid j t) := by
  have hw0 : 0 ≤ w := hx.1.trans hx.2
  have h1 := buyerEq_no_improvement hs h hij hx
    (q := fun c => min (s.offer i x (s.bid i x) c) (poolTop (s.bid j) w c))
    ((offer_plan_measurable hs i x (s.bid i x)).min (poolTop_mono hw0).measurable)
    (fun c => ⟨le_min (hs.offer_mem i x (s.bid i x) c).1 (poolTop_mem hw0 c).1,
      (min_le_left _ _).trans (hs.offer_mem i x (s.bid i x) c).2⟩) (by
    filter_upwards [ae_mem_Ioo_width hw j] with t ht _
    have h2 := le_poolTop (hm j) (x := t) ⟨ht.1.le, ht.2.le⟩
    have h3 := purchase_le_buyGain (x := x)
      (hs.accept_mem j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)))
      (h.1 j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).2
    refine h3.trans ?_
    unfold buyGain
    split_ifs with k1 k2 k2
    · exact max_le_max (sub_le_sub_left (min_le_left _ _) _) le_rfl
    · exact absurd (le_min k1 h2) k2
    · exact le_max_right _ _
    · exact le_rfl)
  filter_upwards [h1, ae_mem_Ioo_width hw j] with t h2 ht hpos
  by_contra! hn
  have h3 := h2 hpos
  have h4 := le_poolTop (hm j) (x := t) ⟨ht.1.le, ht.2.le⟩
  rw [(h.1 j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).1
    (h4.trans_lt hn), min_eq_right hn.le, buyGain] at h3
  simp only [h4, ↓reduceIte] at h3
  linarith [le_max_left (x - poolTop (s.bid j) w (s.bid j t)) 0]

/-! ### Values at which the outcome is efficient -/

/-- The values of bidder `i` at which the outcome is efficient, and the offers that he gets are not
above the upper end of his pool, for almost every value of the rival. -/
def BuyerGood (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) (i j : Fin 2) (x : ℝ) : Prop :=
  x ∈ Set.Ioo 0 w ∧
    (∀ᵐ t ∂(D j).law, (0 < buyerOwner s i j x t → t ≤ x) ∧ (0 < buyerOwner s j i t x → x ≤ t)) ∧
    ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid i x) (s.bid j t) →
      s.offer j t (s.bid j t) (s.bid i x) ≤ poolTop (s.bid i) w (s.bid i x)

/-- Almost all values are good. -/
theorem buyerGood_ae (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ᵐ x ∂(D i).law, BuyerGood D w s i j x := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have hw0 : 0 < w := width_pos (w := fun _ => w) hw i
  have h1 : ∀ᵐ t ∂(D j).law, ∀ᵐ x ∂(D i).law, 0 < pairWin 0 (s.bid i x) (s.bid j t) →
      s.offer j t (s.bid j t) (s.bid i x) ≤ poolTop (s.bid i) w (s.bid i x) := by
    filter_upwards [ae_mem_Ioo_width hw j] with t ht
    exact buyerEq_offer_le hw hs hm h hij.symm ⟨ht.1.le, ht.2.le⟩
  have hmeas : MeasurableSet {z : ℝ × ℝ | 0 < pairWin 0 (s.bid i z.2) (s.bid j z.1) →
      s.offer j z.1 (s.bid j z.1) (s.bid i z.2) ≤ poolTop (s.bid i) w (s.bid i z.2)} := by
    have m1 : Measurable fun z : ℝ × ℝ => s.bid j z.1 := (hs.bid_meas j).comp measurable_fst
    have m2 : Measurable fun z : ℝ × ℝ => s.bid i z.2 := (hs.bid_meas i).comp measurable_snd
    have a1 : MeasurableSet {z : ℝ × ℝ | 0 < pairWin 0 (s.bid i z.2) (s.bid j z.1)} :=
      measurableSet_lt measurable_const ((measurable_pairWin 0).comp (m2.prodMk m1))
    have a2 : MeasurableSet {z : ℝ × ℝ | s.offer j z.1 (s.bid j z.1) (s.bid i z.2) ≤
        poolTop (s.bid i) w (s.bid i z.2)} :=
      measurableSet_le ((hs.offer_meas j).comp (measurable_fst.prodMk (m1.prodMk m2)))
        ((poolTop_mono hw0.le).measurable.comp m2)
    have : {z : ℝ × ℝ | 0 < pairWin 0 (s.bid i z.2) (s.bid j z.1) →
        s.offer j z.1 (s.bid j z.1) (s.bid i z.2) ≤ poolTop (s.bid i) w (s.bid i z.2)} =
        {z : ℝ × ℝ | 0 < pairWin 0 (s.bid i z.2) (s.bid j z.1)}ᶜ ∪
          {z : ℝ × ℝ | s.offer j z.1 (s.bid j z.1) (s.bid i z.2) ≤
            poolTop (s.bid i) w (s.bid i z.2)} := by
      ext z; exact imp_iff_not_or
    rw [this]
    exact a1.compl.union a2
  have h2 := (Measure.ae_ae_comm hmeas).1 h1
  filter_upwards [ae_mem_Ioo_width hw i, resale_efficient_ae heff hij, h2] with x k1 k2 k3
  exact ⟨k1, k2, k3⟩

/-- At a good value `x`, for almost every value `t` of the rival: if `t < x`, bidder `i` buys after
losing and does not sell after winning, and conversely if `t > x`. -/
theorem buyerGood_split (hs : s.IsAdmissible w) {i j : Fin 2} {x : ℝ}
    (hx : BuyerGood D w s i j x) :
    ∀ᵐ t ∂(D j).law,
      (t < x → pairWin 0 (s.bid j t) (s.bid i x) *
          (1 - s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))) = 0 ∧
        pairWin 0 (s.bid i x) (s.bid j t) *
          s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)) = 0) ∧
      (x < t → pairWin 0 (s.bid i x) (s.bid j t) *
          (1 - s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))) = 0 ∧
        pairWin 0 (s.bid j t) (s.bid i x) *
          s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) = 0) := by
  filter_upwards [hx.2.1] with t ht
  have hn : ∀ i x b c p, 0 ≤ s.accept i x b c p ∧ 0 ≤ 1 - s.accept i x b c p := fun i x b c p =>
    ⟨(hs.accept_mem i x b c p).1, sub_nonneg.2 (hs.accept_mem i x b c p).2⟩
  constructor
  · intro htx
    have h1 : ¬ 0 < buyerOwner s j i t x := fun h => absurd (ht.2 h) (not_le.2 htx)
    unfold buyerOwner at h1
    have a1 := mul_nonneg (pairWin_nonneg 0 (s.bid j t) (s.bid i x))
      (hn j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).2
    have a2 := mul_nonneg (pairWin_nonneg 0 (s.bid i x) (s.bid j t))
      (hn i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))).1
    constructor <;> linarith
  · intro htx
    have h1 : ¬ 0 < buyerOwner s i j x t := fun h => absurd (ht.1 h) (not_le.2 htx)
    unfold buyerOwner at h1
    have a1 := mul_nonneg (pairWin_nonneg 0 (s.bid i x) (s.bid j t))
      (hn i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))).2
    have a2 := mul_nonneg (pairWin_nonneg 0 (s.bid j t) (s.bid i x))
      (hn j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).1
    constructor <;> linarith

/-- A rational owner's payoff is at least what any other acceptance probability would give him. -/
theorem owner_gain_ge (hr : s.OwnerRational) (i : Fin 2) (z b c p : ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    a * p + (1 - a) * z ≤ s.accept i z b c p * p + (1 - s.accept i z b c p) * z := by
  rcases lt_trichotomy p z with h | h | h
  · rw [(hr i z b c p).2 h]; nlinarith [ha.1]
  · rw [h]; linarith
  · rw [(hr i z b c p).1 h]; nlinarith [ha.2]

theorem integral_law_indicator (E : ValueDist) {A : Set ℝ} (hA : MeasurableSet A) (r : ℝ) :
    Integrable (A.indicator fun _ => r) E.law ∧
      ∫ t, A.indicator (fun _ => r) t ∂E.law = E.law.real A * r := by
  have := E.isProbabilityMeasure_law
  refine ⟨(integrable_const r).indicator hA, ?_⟩
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul]

/-- **The incentive constraint of an efficient equilibrium** (Krishna, p. 56) if the loser makes the
offer: `U_i(z) ≥ U_i(x) + (z - x) F_j(x)`. -/
theorem buyerEq_mimic (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (h : IsBuyerOfferEq D w s) {i j : Fin 2} (hij : j ≠ i) {x z : ℝ}
    (hx : BuyerGood D w s i j x) (hz : z ∈ Set.Icc 0 w) :
    buyerProfit D s i j x + (z - x) * (D j).F x ≤ buyerProfit D s i j z := by
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hpm := offer_plan_measurable hs i x (s.bid i x)
  have hpw : ∀ c, s.offer i x (s.bid i x) c ∈ Set.Icc 0 w := fun c => hs.offer_mem _ _ _ _
  have h1 := h.2 i j hij z hz (s.bid i x) (s.offer i x (s.bid i x)) hpm hpw
  refine le_trans ?_ h1
  have h2 := buyerIntegrand_integrable hs (D j) i j hxI (s.bid i x) hpm hpw
  have h3 := buyerIntegrand_integrable hs (D j) i j hz (s.bid i x) hpm hpw
  obtain ⟨h4, h5⟩ := integral_law_indicator (D j) (A := Set.Iio x) measurableSet_Iio (z - x)
  rw [(D j).law_real_Iio] at h5
  unfold buyerProfit buyerPayoff
  rw [mul_comm (z - x), ← h5, ← integral_add h2 h4]
  refine integral_mono_ae (h2.add h4) h3 ?_
  filter_upwards [buyerGood_split hs hx, ae_ne_value (D j) x, ae_mem_Ioo_width hw j]
    with t ht htx htI
  have hsum := pairWin_add (hs.bid_nonneg i x hxI) (hs.bid_nonneg j t ⟨htI.1.le, htI.2.le⟩)
  have hgain := owner_gain_ge h.1 i z (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))
    (hs.accept_mem i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)))
  have hgain' := mul_le_mul_of_nonneg_left hgain (pairWin_nonneg 0 (s.bid i x) (s.bid j t))
  simp only [buyerIntegrand]
  rcases lt_or_gt_of_ne htx with h6 | h6
  · obtain ⟨k1, k2⟩ := ht.1 h6
    rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h6)]
    linear_combination hgain' + (x - z) * hsum - (x - z) * k1 - (x - z) * k2
  · obtain ⟨k1, k2⟩ := ht.2 h6
    rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h6.le)]
    linear_combination hgain' + (x - z) * k1 + (x - z) * k2

/-- A bidder with a higher value `z` who behaves as if his value were `x`, except that he does not
sell the object below his own value, gains at least `z - x` whenever a bidder with value `x` wins or
has the higher value. Here the price that a bidder with value `x` is offered is at most `x`. -/
theorem buyerEq_mimic_up (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (h : IsBuyerOfferEq D w s) {i j : Fin 2} (hij : j ≠ i) {x z : ℝ} (hx : BuyerGood D w s i j x)
    (htop : poolTop (s.bid i) w (s.bid i x) = x) (hz : z ∈ Set.Icc 0 w) (hxz : x < z)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hAw : ∀ᵐ t ∂(D j).law, x < t → t ∈ A → pairWin 0 (s.bid i x) (s.bid j t) = 1) :
    buyerProfit D s i j x + (z - x) * (D j).law.real A ≤ buyerProfit D s i j z := by
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hpm := offer_plan_measurable hs i x (s.bid i x)
  have hpw : ∀ c, s.offer i x (s.bid i x) c ∈ Set.Icc 0 w := fun c => hs.offer_mem _ _ _ _
  have h1 := h.2 i j hij z hz (s.bid i x) (s.offer i x (s.bid i x)) hpm hpw
  refine le_trans ?_ h1
  have h2 := buyerIntegrand_integrable hs (D j) i j hxI (s.bid i x) hpm hpw
  have h3 := buyerIntegrand_integrable hs (D j) i j hz (s.bid i x) hpm hpw
  obtain ⟨h4, h5⟩ := integral_law_indicator (D j) hA (z - x)
  unfold buyerProfit buyerPayoff
  rw [mul_comm (z - x), ← h5, ← integral_add h2 h4]
  refine integral_mono_ae (h2.add h4) h3 ?_
  filter_upwards [buyerGood_split hs hx, ae_ne_value (D j) x, hx.2.2, hAw, ae_mem_Ioo_width hw j]
    with t ht htx hoff hmem htI
  have hsum := pairWin_add (hs.bid_nonneg i x hxI) (hs.bid_nonneg j t ⟨htI.1.le, htI.2.le⟩)
  simp only [buyerIntegrand]
  have hW := pairWin_nonneg 0 (s.bid i x) (s.bid j t)
  have hacc := hs.accept_mem i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))
  have hzx := sub_pos.2 hxz
  rcases lt_or_gt_of_ne htx with h6 | h6
  · obtain ⟨k1, k2⟩ := ht.1 h6
    have hgain := mul_le_mul_of_nonneg_left (owner_gain_ge h.1 i z (s.bid i x) (s.bid j t)
      (s.offer j t (s.bid j t) (s.bid i x)) hacc) hW
    have hind : A.indicator (fun _ => z - x) t ≤ z - x :=
      Set.indicator_le_self' (fun _ _ => hzx.le) t
    linear_combination hgain + hind + (x - z) * hsum - (x - z) * k1 - (x - z) * k2
  · obtain ⟨k1, k2⟩ := ht.2 h6
    have hgain := mul_le_mul_of_nonneg_left (owner_gain_ge h.1 i z (s.bid i x) (s.bid j t)
      (s.offer j t (s.bid j t) (s.bid i x)) (a := 0) ⟨le_rfl, zero_le_one⟩) hW
    have hind : A.indicator (fun _ => z - x) t ≤ pairWin 0 (s.bid i x) (s.bid j t) * (z - x) := by
      by_cases htA : t ∈ A
      · rw [Set.indicator_of_mem htA, hmem h6 htA, one_mul]
      · rw [Set.indicator_of_notMem htA]
        exact mul_nonneg hW hzx.le
    have hsell : pairWin 0 (s.bid i x) (s.bid j t) *
        (s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)) *
          (s.offer j t (s.bid j t) (s.bid i x) - x)) ≤ 0 := by
      rcases hW.eq_or_lt with h7 | h7
      · rw [← h7, zero_mul]
      · have h8 := hoff h7
        rw [htop] at h8
        exact mul_nonpos_of_nonneg_of_nonpos hW
          (mul_nonpos_of_nonneg_of_nonpos hacc.1 (by linarith))
    linear_combination hgain + hind + hsell + (x - z) * k2

/-! ### There is no pooling -/

/-- **p. 57** (Krishna), if the loser makes the offer: if the rival makes the same bid `c` at all
values in `(s₁, s₂)`, then a bidder with a value in this interval bids more than `c`. Otherwise he
would lose against some of these values, and he would then offer a price that some of the lower ones
reject. -/
theorem buyerEq_lt_bid_of_pool (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) {s₁ s₂ c : ℝ}
    (h1 : 0 ≤ s₁) (h2 : s₂ ≤ w) (hpool : ∀ t ∈ Set.Ioo s₁ s₂, s.bid j t = c) :
    ∀ x ∈ Set.Ioo s₁ s₂, c < s.bid i x := by
  intro x₀ hx₀
  by_contra! hn
  obtain ⟨x, hxG, hx1, hx2⟩ := exists_good (hw i) (G := {x | BuyerGood D w s i j x})
    (buyerGood_ae hw hs hm h heff hij) h1 hx₀.1 (hx₀.2.le.trans h2)
  have hxI : x ∈ Set.Icc 0 w := ⟨hxG.1.1.le, hxG.1.2.le⟩
  have hbx : s.bid i x ≤ c := (hm i hxI ⟨h1.trans hx₀.1.le, hx₀.2.le.trans h2⟩ hx2.le).trans hn
  have hc0 : 0 ≤ c := (hs.bid_nonneg i x hxI).trans hbx
  have hwin : 0 < pairWin 0 c (s.bid i x) := (pairWin_pos_iff hc0).2 hbx
  set p := s.offer i x (s.bid i x) c with hp
  -- the price at this bid is not below the own value
  have hpx : x ≤ p := by
    by_contra! hpn
    obtain ⟨t, ht, ht1, ht2⟩ := exists_good (hw j) (buyerGood_split hs hxG)
      (a := max p s₁) (b := x) (h1.trans (le_max_right _ _)) (max_lt hpn hx1) hxI.2
    have h3 := (ht.1 ht2).1
    have htp := (max_lt_iff.1 ht1).1
    rw [hpool t ⟨(max_lt_iff.1 ht1).2, ht2.trans (hx2.trans hx₀.2)⟩, ← hp,
      (h.1 j t _ _ _).2 htp] at h3
    linarith
  set r := (s₁ + x) / 2 with hr
  have hxr : r < x := by linarith
  have hrs : s₁ < r := by linarith
  have h3 := buyerEq_no_improvement hs h hij hxI
    (q := fun c' => if c' = c then r else s.offer i x (s.bid i x) c')
    (Measurable.ite (measurableSet_singleton c) measurable_const
      (offer_plan_measurable hs i x (s.bid i x)))
    (fun c' => by
      split_ifs
      · exact ⟨h1.trans hrs.le, hxr.le.trans hxI.2⟩
      · exact hs.offer_mem _ _ _ _) (Eventually.of_forall fun t _ => by
    have hacc := hs.accept_mem j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))
    by_cases htc : s.bid j t = c
    · simp only [htc, ↓reduceIte]
      rw [htc, ← hp] at hacc
      rw [← hp]
      exact (mul_nonpos_of_nonneg_of_nonpos hacc.1 (by linarith)).trans (buyGain_nonneg x t r)
    · simp only [htc, ↓reduceIte]
      exact purchase_le_buyGain hacc
        (h.1 j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).2)
  obtain ⟨t, ht, ht1, ht2⟩ := exists_good (hw j) h3 h1 hrs (hxr.le.trans hxI.2)
  have htc := hpool t ⟨ht1, ht2.trans (hxr.trans (hx2.trans hx₀.2))⟩
  have h4 := ht (by rw [htc]; exact hwin)
  have hacc := hs.accept_mem j t c (s.bid i x) p
  simp only [htc, ↓reduceIte, ← hp] at h4
  rw [buyGain] at h4
  simp only [ht2.le, ↓reduceIte] at h4
  rw [max_eq_left (by linarith)] at h4
  have h5 := mul_nonpos_of_nonneg_of_nonpos hacc.1 (show x - p ≤ 0 by linarith)
  linarith

/-- **p. 57** (Krishna), if the loser makes the offer: in an efficient equilibrium with
nondecreasing strategies no bid is made at all values of an interval. -/
theorem buyerEq_no_pool (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) (j : Fin 2) {s₁ s₂ c : ℝ}
    (h1 : 0 ≤ s₁) (h12 : s₁ < s₂) (h2 : s₂ ≤ w) :
    ¬ ∀ t ∈ Set.Ioo s₁ s₂, s.bid j t = c := by
  intro hpool
  set i := rival j with hi
  have hij : j ≠ i := (rival_ne j).symm
  have hhigh := buyerEq_lt_bid_of_pool hw hs hm h heff hij h1 h2 hpool
  have hG := buyerGood_ae hw hs hm h heff hij
  obtain ⟨x, hx, hx1, hx2⟩ := exists_good (hw i) (G := {x | BuyerGood D w s i j x}) hG h1 h12 h2
  obtain ⟨z, hz, hz1, hz2⟩ := exists_good (hw i) (G := {x | BuyerGood D w s i j x}) hG
    (h1.trans hx1.le) hx2 h2
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hzI : z ∈ Set.Icc 0 w := ⟨hz.1.1.le, hz.1.2.le⟩
  have hxs : x ∈ Set.Ioo s₁ s₂ := ⟨hx1, hx2⟩
  -- bidder `i` does not pool above `x`
  have htop : poolTop (s.bid i) w (s.bid i x) = x := by
    refine le_antisymm ?_ (le_poolTop (hm i) hxI)
    by_contra! hlt
    have hl0 := (poolTop_mem (g := s.bid i) (hxI.1.trans hxI.2) (s.bid i x)).2
    have h3 := buyerEq_lt_bid_of_pool hw hs hm h heff hij.symm
      (s₁ := x) (s₂ := poolTop (s.bid i) w (s.bid i x)) (c := s.bid i x) hxI.1 hl0
      (fun t ht => eq_of_lt_poolTop (hm i) hxI ht.2 ht.1.le)
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min hlt hxs.2)
    have ht3 := lt_min_iff.1 ht2
    have h4 := h3 t ⟨ht1, ht3.1⟩
    rw [hpool t ⟨hxs.1.trans ht1, ht3.2⟩] at h4
    exact absurd (hhigh x hxs) (not_lt.2 h4.le)
  have h3 := buyerEq_mimic_up hw hs h hij hx htop hzI hz1 (A := Set.Iio s₂) measurableSet_Iio
    (Eventually.of_forall fun t htx hts => by
      rw [hpool t ⟨hxs.1.trans htx, hts⟩]
      exact pairWin_of_gt (hs.bid_nonneg i x hxI) (hhigh x hxs))
  have h4 := buyerEq_mimic hw hs h hij hz hxI
  rw [(D j).law_real_Iio] at h3
  have h5 : (D j).F z < (D j).F s₂ :=
    (D j).F_strictMonoOn (by rw [hw, closedSupport_coe]; exact hzI)
      (by rw [hw, closedSupport_coe]; exact ⟨h1.trans h12.le, h2⟩) hz2
  nlinarith

/-- **p. 57** (Krishna), if the loser makes the offer: in an efficient equilibrium the strategies
are strictly increasing. -/
theorem buyerEq_strictMonoOn (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) (j : Fin 2) :
    StrictMonoOn (s.bid j) (Set.Icc 0 w) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hm j hx hy hxy.le) fun he => ?_
  refine buyerEq_no_pool hw hs hm h heff j (c := s.bid j x) hx.1 hxy hy.2 fun t ht => ?_
  have htI : t ∈ Set.Icc 0 w := ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
  exact le_antisymm ((hm j htI hy ht.2.le).trans_eq he.symm) (hm j hx htI ht.1.le)

/-! ### The bids are ordered as the values -/

/-- In an efficient equilibrium a bidder with a higher value than his rival bids more. -/
theorem buyerEq_order (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) {t : ℝ}
    (ht0 : 0 < t) {y : ℝ} (hty : t < y) (hyw : y < w) : s.bid j t < s.bid i y := by
  have hstrict := buyerEq_strictMonoOn hw hs hm h heff
  have hG := buyerGood_ae hw hs hm h heff hij.symm
  obtain ⟨x, hx, hx1, hx2⟩ := exists_good (hw j) (G := {x | BuyerGood D w s j i x}) hG
    ht0.le hty hyw.le
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hyI : y ∈ Set.Icc 0 w := ⟨(ht0.trans hty).le, hyw.le⟩
  refine lt_of_lt_of_le (hstrict j ⟨ht0.le, (hty.trans hyw).le⟩ hxI hx1) ?_
  by_contra! hn
  have htop : poolTop (s.bid j) w (s.bid j x) = x := by
    refine le_antisymm ?_ (le_poolTop (hm j) hxI)
    by_contra! hlt
    obtain ⟨u, hu1, hu2⟩ := exists_between hlt
    have hu0 := hu2.le.trans (poolTop_mem (g := s.bid j) (hxI.1.trans hxI.2) (s.bid j x)).2
    exact (hstrict j hxI ⟨hxI.1.trans hu1.le, hu0⟩ hu1).ne'
      (eq_of_lt_poolTop (hm j) hxI hu2 hu1.le)
  -- bidder `j` with value `x` wins against all values below `y`
  obtain ⟨z, hz, hz1, hz2⟩ := exists_good (hw j) (G := {x | BuyerGood D w s j i x}) hG
    hxI.1 hx2 hyw.le
  have hzI : z ∈ Set.Icc 0 w := ⟨hz.1.1.le, hz.1.2.le⟩
  have h3 := buyerEq_mimic_up hw hs h hij.symm hx htop hzI hz1 (A := Set.Iio y) measurableSet_Iio
    (Eventually.of_forall fun u hxu huy => pairWin_of_gt (hs.bid_nonneg j x hxI)
      ((hm i ⟨hxI.1.trans hxu.le, (le_of_lt huy).trans hyw.le⟩ hyI (le_of_lt huy)).trans_lt hn))
  have h4 := buyerEq_mimic hw hs h hij.symm hz hxI
  rw [(D i).law_real_Iio] at h3
  have h5 : (D i).F z < (D i).F y :=
    (D i).F_strictMonoOn (by rw [hw, closedSupport_coe]; exact hzI)
      (by rw [hw, closedSupport_coe]; exact hyI) hz2
  nlinarith

/-- In an efficient equilibrium there is no resale: a bidder with value `x` wins against all lower
values, and his profit is `F_j(x) (x - β_i(x))`. -/
theorem buyerEq_profit (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) {x : ℝ}
    (hx : BuyerGood D w s i j x) :
    buyerProfit D s i j x = (D j).F x * (x - s.bid i x) := by
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hb0 := hs.bid_nonneg i x hxI
  rw [← (D j).law_real_Iio, ← (integral_law_indicator (D j) measurableSet_Iio _).2]
  refine integral_congr_ae ?_
  filter_upwards [buyerGood_split hs hx, ae_ne_value (D j) x, ae_mem_Ioo_width hw j]
    with t ht htx htI
  simp only [buyerIntegrand]
  rcases lt_or_gt_of_ne htx with h6 | h6
  · have h7 := buyerEq_order hw hs hm h heff hij htI.1 h6 hx.1.2
    have k2 := (ht.1 h6).2
    rw [pairWin_of_gt hb0 h7, one_mul] at k2
    rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h6), pairWin_of_gt hb0 h7,
      pairWin_of_lt h7, k2]
    ring
  · have h7 := buyerEq_order hw hs hm h heff hij.symm hx.1.1 h6 htI.2
    have k2 := (ht.2 h6).2
    rw [pairWin_of_gt (hb0.trans h7.le) h7, one_mul] at k2
    rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h6.le), pairWin_of_lt h7, k2]
    ring

/-- **The bids in an efficient equilibrium** (Krishna, (4.30) and (4.31), p. 56) if the loser makes
the offer: at almost every value `F_j(x) β_i(x) = ∫₀ˣ t f_j(t) dt = x F_j(x) - ∫₀ˣ F_j`. -/
theorem buyerEq_bid (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ x, BuyerGood D w s i j x →
      (D j).F x * s.bid i x = x * (D j).F x - ∫ t in (0 : ℝ)..x, (D j).F t := by
  have hG := buyerGood_ae hw hs hm h heff hij
  have hprofit : ∀ x, BuyerGood D w s i j x →
      buyerProfit D s i j x = (D j).F x * (x - s.bid i x) := fun x hx =>
    buyerEq_profit hw hs hm h heff hij hx
  refine efficient_bid_eq (hw i) (U := buyerProfit D s i j) (G := {x | BuyerGood D w s i j x})
    (D j).F_continuous (D j).F_nonneg (D j).F_le_one (D j).F_mono hG (fun x hx => hx.1)
    (fun x hx z hz => buyerEq_mimic hw hs h hij hx ⟨hz.1.1.le, hz.1.2.le⟩) (fun x hx => ?_)
    hprofit fun x hx => hs.bid_nonneg i x ⟨hx.1.1.le, hx.1.2.le⟩
  -- staying out gives a nonnegative payoff
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have h1 := h.2 i j hij x hxI (-1) (fun _ => 0) measurable_const
    fun c => ⟨le_rfl, hxI.1.trans hxI.2⟩
  refine le_trans (integral_nonneg fun t => ?_) h1
  simp only [buyerIntegrand, pairWin_of_lt_reserve (show (-1 : ℝ) < 0 by norm_num), zero_mul,
    zero_add, Pi.zero_apply, sub_zero]
  exact mul_nonneg (pairWin_nonneg _ _ _) (mul_nonneg (hs.accept_mem _ _ _ _ _).1 hxI.1)

/-- If a first-price auction followed by an offer of the loser has an efficient equilibrium with
nondecreasing bidding strategies, then the two value distributions are the same. -/
theorem buyerEq_F_eq (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) : (D 0).F = (D 1).F := by
  refine efficient_bids_F_eq hw (β := s.bid) (G := fun i => {x | BuyerGood D w s i (rival i) x})
    (fun i => buyerGood_ae hw hs hm h heff (rival_ne i)) (fun i x hx => hx.1)
    (fun i j hij t ht x htx hx => buyerEq_order hw hs hm h heff hij ht htx hx) ?_
  intro i j hij x hx
  rcases eq_or_eq_rival i j with rfl | rfl
  · exact absurd rfl hij
  · exact buyerEq_bid hw hs hm h heff hij x hx

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Resale at a price offered by the winner

Krishna, *Auction Theory*, §4.4 (pp. 55-58): the first-price auction in which the winner can make a
take-it-or-leave-it offer to the loser. Let `(β_1, β_2)` be nondecreasing, but not necessarily
continuous or strictly increasing. If the equilibrium is efficient, then

* the bids of a rival who offers to resell reveal that the price is not below the lowest value of
  the pool of values that bid the same (`sellerEq_offer_ge`);
* a bidder with a value inside an interval on which the rival's bid is constant bids less than this
  constant, because otherwise he would hold on for a higher resale price
  (`sellerEq_bid_lt_of_pool`), and this is incompatible with the incentive constraints, so that
  there is no pooling (`sellerEq_no_pool`);
* without pooling, the bids are ordered as the values (`sellerEq_order`).

`sellerEq_F_eq` concludes that the two value distributions are the same.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### What an offer to sell is worth -/

/-- The value of the object to a winner with value `x` who can sell at the price `q`, but does not
sell at a loss, to a rival with value `t` who accepts whenever this does not hurt him. -/
noncomputable def sellValue (x t q : ℝ) : ℝ := if q ≤ t then max q x else x

theorem le_sellValue (x t q : ℝ) : x ≤ sellValue x t q := by
  unfold sellValue; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem sellValue_mem {w x t q : ℝ} (hx : x ∈ Set.Icc 0 w) (hq : q ∈ Set.Icc 0 w) :
    sellValue x t q ∈ Set.Icc 0 w := by
  refine ⟨hx.1.trans (le_sellValue x t q), ?_⟩
  unfold sellValue; split_ifs
  · exact max_le hq.2 hx.2
  · exact hx.2

theorem sellValue_measurable {q : ℝ → ℝ} (hq : Measurable q) (x : ℝ) :
    Measurable fun t => sellValue x t (q t) := by
  unfold sellValue
  exact Measurable.ite (measurableSet_le hq measurable_id) (hq.max measurable_const)
    measurable_const

/-- A rational buyer makes an offer worth at most `sellValue`. -/
theorem sale_le_sellValue {a x t q : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : t < q → a = 0) :
    a * q + (1 - a) * x ≤ sellValue x t q := by
  unfold sellValue; split_ifs with hq
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left q x) ha.1,
      mul_le_mul_of_nonneg_left (le_max_right q x) (sub_nonneg.2 ha.2)]
  · rw [h (not_le.1 hq)]; linarith

/-- By charging slightly less a winner obtains almost `sellValue`. -/
theorem sellValue_sub_le {a x t q ε : ℝ} (hε : 0 < ε) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h : max (q - ε) x < t → a = 1) :
    sellValue x t q - ε ≤ a * max (q - ε) x + (1 - a) * x := by
  have hge : x ≤ a * max (q - ε) x + (1 - a) * x := by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right (q - ε) x) ha.1]
  unfold sellValue; split_ifs with hq
  · rcases le_or_gt (q - ε) x with h1 | h1
    · have : max q x ≤ x + ε := max_le (by linarith) (by linarith)
      linarith
    · have h2 : max (q - ε) x = q - ε := max_eq_left h1.le
      rw [h (by rw [h2]; linarith), h2, max_eq_left (by linarith)]
      linarith
  · linarith

variable {D : Fin 2 → ValueDist} {w : ℝ} {s : ResaleProfile}

theorem ae_mem_Ioo_const (hw : ∀ i, (D i).ω = (w : EReal)) (i : Fin 2) :
    ∀ᵐ t ∂(D i).law, t ∈ Set.Ioo 0 w := ae_mem_Ioo (w := fun _ => w) hw i

/-- The equilibrium payoff of bidder `i` with value `x`. -/
noncomputable def sellerProfit (D : Fin 2 → ValueDist) (s : ResaleProfile) (i j : Fin 2) (x : ℝ) :
    ℝ := sellerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- The payoff from any bid `b` and any target prices `q` is a lower bound for the equilibrium
payoff, if sales are valued by `sellValue`. -/
theorem sellerEq_ge (hs : s.IsAdmissible w) (h : IsSellerOfferEq D w s) {i j : Fin 2} (hij : j ≠ i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 w) (b : ℝ) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w) :
    Integrable (fun t => pairWin 0 b (s.bid j t) * (sellValue x t (q (s.bid j t)) - b) +
        pairWin 0 (s.bid j t) b * (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) *
          (x - s.offer j t (s.bid j t) b))) (D j).law ∧
      ∫ t, (pairWin 0 b (s.bid j t) * (sellValue x t (q (s.bid j t)) - b) +
        pairWin 0 (s.bid j t) b * (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) *
          (x - s.offer j t (s.bid j t) b))) ∂(D j).law ≤ sellerProfit D s i j x := by
  have hlaw := (D j).isProbabilityMeasure_law
  have hb := hs.bid_meas j
  have h1 : Measurable fun t => pairWin 0 b (s.bid j t) :=
    (measurable_pairWin 0).comp (measurable_const.prodMk hb)
  have h2 : Measurable fun t => pairWin 0 (s.bid j t) b :=
    (measurable_pairWin 0).comp (hb.prodMk measurable_const)
  have h4 : Measurable fun t => s.offer j t (s.bid j t) b :=
    (hs.offer_meas j).comp (measurable_id.prodMk (hb.prodMk measurable_const))
  have h5 : Measurable fun t => s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) :=
    (hs.accept_meas i).comp
      (measurable_const.prodMk (measurable_const.prodMk (hb.prodMk h4)))
  have hint : Integrable (fun t => pairWin 0 b (s.bid j t) *
      (sellValue x t (q (s.bid j t)) - b) +
        pairWin 0 (s.bid j t) b * (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) *
          (x - s.offer j t (s.bid j t) b))) (D j).law := by
    refine Integrable.of_bound ((h1.mul ((sellValue_measurable (hq.comp hb) x).sub
      measurable_const)).add (h2.mul (h5.mul (measurable_const.sub h4)))).aestronglyMeasurable
      (2 * w + |b|) (Eventually.of_forall fun t => ?_)
    have h6 := resale_bound (w := w) (a := 1) (b := b) (p := sellValue x t (q (s.bid j t)))
      ⟨pairWin_nonneg 0 b (s.bid j t), pairWin_le_one _ _ _⟩
      ⟨pairWin_nonneg 0 (s.bid j t) b, pairWin_le_one _ _ _⟩ ⟨zero_le_one, le_rfl⟩
      (hs.accept_mem i x b (s.bid j t) (s.offer j t (s.bid j t) b))
      (sellValue_mem hx (hqw _)) (hs.offer_mem j t (s.bid j t) b) hx
    rw [Real.norm_eq_abs]
    simpa using h6
  refine ⟨hint, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hq' : Measurable fun c => max (q c - ε) x := (hq.sub_const ε).max measurable_const
  have hq'w : ∀ c, max (q c - ε) x ∈ Set.Icc 0 w := fun c =>
    ⟨hx.1.trans (le_max_right _ _), max_le (by linarith [(hqw c).2]) hx.2⟩
  have h6 := h.2 i j hij x hx b _ hq' hq'w
  have h7 : ∫ t, (pairWin 0 b (s.bid j t) * (sellValue x t (q (s.bid j t)) - b) +
        pairWin 0 (s.bid j t) b * (s.accept i x b (s.bid j t) (s.offer j t (s.bid j t) b) *
          (x - s.offer j t (s.bid j t) b))) ∂(D j).law ≤
      ∫ t, (sellerIntegrand s i j x b (fun c => max (q c - ε) x) t + ε) ∂(D j).law := by
    refine integral_mono hint ((sellerIntegrand_integrable hs (D j) i j hx b hq' hq'w).add
      (integrable_const ε)) fun t => ?_
    have h8 := sellValue_sub_le (x := x) (t := t) (q := q (s.bid j t)) hε
      (hs.accept_mem j t (s.bid j t) b (max (q (s.bid j t) - ε) x))
      (h.1 j t (s.bid j t) b (max (q (s.bid j t) - ε) x)).1
    have h9 := pairWin_nonneg 0 b (s.bid j t)
    have h10 := pairWin_le_one 0 b (s.bid j t)
    simp only [sellerIntegrand]
    nlinarith [mul_le_mul_of_nonneg_left h8 h9]
  rw [integral_add (sellerIntegrand_integrable hs (D j) i j hx b hq' hq'w) (integrable_const ε),
    integral_const, probReal_univ, one_smul] at h7
  exact h7.trans (by unfold sellerProfit; unfold sellerPayoff at h6 ⊢; linarith)

/-- **Optimal offers.** If the prices `q` are never worse for bidder `i` than those that he offers
in equilibrium, then they are almost surely not better. -/
theorem sellerEq_no_improvement (hs : s.IsAdmissible w) (h : IsSellerOfferEq D w s) {i j : Fin 2}
    (hij : j ≠ i) {x : ℝ} (hx : x ∈ Set.Icc 0 w) {q : ℝ → ℝ} (hq : Measurable q)
    (hqw : ∀ c, q c ∈ Set.Icc 0 w)
    (hle : ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid i x) (s.bid j t) →
      s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) *
          s.offer i x (s.bid i x) (s.bid j t) +
        (1 - s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))) * x ≤
          sellValue x t (q (s.bid j t))) :
    ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid i x) (s.bid j t) →
      s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) *
          s.offer i x (s.bid i x) (s.bid j t) +
        (1 - s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))) * x =
          sellValue x t (q (s.bid j t)) := by
  obtain ⟨h1, h2⟩ := sellerEq_ge hs h hij hx (s.bid i x) hq hqw
  have h3 := sellerIntegrand_integrable hs (D j) i j hx (s.bid i x)
    (offer_plan_measurable hs i x (s.bid i x)) fun c => hs.offer_mem i x (s.bid i x) c
  have h4 := integral_sub h1 h3
  have h5 : 0 ≤ᵐ[(D j).law] fun t =>
      (pairWin 0 (s.bid i x) (s.bid j t) * (sellValue x t (q (s.bid j t)) - s.bid i x) +
        pairWin 0 (s.bid j t) (s.bid i x) * (s.accept i x (s.bid i x) (s.bid j t)
          (s.offer j t (s.bid j t) (s.bid i x)) * (x - s.offer j t (s.bid j t) (s.bid i x)))) -
      sellerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t := by
    filter_upwards [hle] with t ht
    simp only [sellerIntegrand, Pi.zero_apply]
    rcases (pairWin_nonneg 0 (s.bid i x) (s.bid j t)).eq_or_lt with h6 | h6
    · rw [← h6]; simp
    · nlinarith [mul_le_mul_of_nonneg_left (ht h6) h6.le]
  have h6 := (integral_eq_zero_iff_of_nonneg_ae h5 (h1.sub h3)).1 (by
    refine le_antisymm ?_ (integral_nonneg_of_ae h5)
    rw [h4]
    unfold sellerProfit sellerPayoff at h2
    linarith)
  filter_upwards [h6] with t ht hpos
  simp only [sellerIntegrand, Pi.zero_apply] at ht
  have h7 : pairWin 0 (s.bid i x) (s.bid j t) * (sellValue x t (q (s.bid j t)) -
      (s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) *
          s.offer i x (s.bid i x) (s.bid j t) +
        (1 - s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))) * x)) =
      0 := by linarith
  rcases mul_eq_zero.1 h7 with h8 | h8
  · exact absurd h8 hpos.ne'
  · linarith

/-- **A winner does not offer the object for less than the lowest value in the pool of values that
make the rival's bid.** -/
theorem sellerEq_offer_ge (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s) {i j : Fin 2}
    (hij : j ≠ i) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid i x) (s.bid j t) →
      poolBot (s.bid j) w (s.bid j t) ≤ s.offer i x (s.bid i x) (s.bid j t) := by
  have hw0 : 0 ≤ w := hx.1.trans hx.2
  have h1 := sellerEq_no_improvement hs h hij hx
    (q := fun c => max (s.offer i x (s.bid i x) c) (poolBot (s.bid j) w c))
    ((offer_plan_measurable hs i x (s.bid i x)).max (poolBot_mono hw0).measurable)
    (fun c => ⟨(hs.offer_mem i x (s.bid i x) c).1.trans (le_max_left _ _),
      max_le (hs.offer_mem i x (s.bid i x) c).2 (poolBot_mem hw0 c).2⟩) (by
    filter_upwards [ae_mem_Ioo_const hw j] with t ht _
    have h2 := poolBot_le (hm j) (x := t) ⟨ht.1.le, ht.2.le⟩
    have h3 := sale_le_sellValue (x := x)
      (hs.accept_mem j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)))
      (h.1 j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).2
    refine h3.trans ?_
    unfold sellValue
    split_ifs with k1 k2 k2
    · exact max_le_max (le_max_left _ _) le_rfl
    · exact absurd (max_le k1 h2) k2
    · exact le_max_right _ _
    · exact le_rfl)
  filter_upwards [h1, ae_mem_Ioo_const hw j] with t h2 ht hpos
  by_contra! hn
  have h3 := h2 hpos
  have h4 := poolBot_le (hm j) (x := t) ⟨ht.1.le, ht.2.le⟩
  rw [(h.1 j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).1
    (hn.trans_le h4), max_eq_right hn.le, sellValue] at h3
  simp only [h4, ↓reduceIte] at h3
  linarith [le_max_left (poolBot (s.bid j) w (s.bid j t)) x]

/-! ### Values at which the outcome is efficient -/

/-- The values of bidder `i` at which the outcome is efficient, and the offers that he gets are not
below the lower end of his pool, for almost every value of the rival. -/
def SellerGood (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) (i j : Fin 2) (x : ℝ) : Prop :=
  x ∈ Set.Ioo 0 w ∧
    (∀ᵐ t ∂(D j).law, (0 < sellerOwner s i j x t → t ≤ x) ∧ (0 < sellerOwner s j i t x → x ≤ t)) ∧
    ∀ᵐ t ∂(D j).law, 0 < pairWin 0 (s.bid j t) (s.bid i x) →
      poolBot (s.bid i) w (s.bid i x) ≤ s.offer j t (s.bid j t) (s.bid i x)

/-- Almost all values are good. -/
theorem sellerGood_ae (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ᵐ x ∂(D i).law, SellerGood D w s i j x := by
  have hlaw : ∀ i, IsProbabilityMeasure (D i).law := fun i => (D i).isProbabilityMeasure_law
  have hw0 : 0 < w := width_pos (w := fun _ => w) hw i
  have h1 : ∀ᵐ t ∂(D j).law, ∀ᵐ x ∂(D i).law, 0 < pairWin 0 (s.bid j t) (s.bid i x) →
      poolBot (s.bid i) w (s.bid i x) ≤ s.offer j t (s.bid j t) (s.bid i x) := by
    filter_upwards [ae_mem_Ioo_const hw j] with t ht
    exact sellerEq_offer_ge hw hs hm h hij.symm ⟨ht.1.le, ht.2.le⟩
  have hmeas : MeasurableSet {z : ℝ × ℝ | 0 < pairWin 0 (s.bid j z.1) (s.bid i z.2) →
      poolBot (s.bid i) w (s.bid i z.2) ≤ s.offer j z.1 (s.bid j z.1) (s.bid i z.2)} := by
    have m1 : Measurable fun z : ℝ × ℝ => s.bid j z.1 := (hs.bid_meas j).comp measurable_fst
    have m2 : Measurable fun z : ℝ × ℝ => s.bid i z.2 := (hs.bid_meas i).comp measurable_snd
    have a1 : MeasurableSet {z : ℝ × ℝ | 0 < pairWin 0 (s.bid j z.1) (s.bid i z.2)} :=
      measurableSet_lt measurable_const ((measurable_pairWin 0).comp (m1.prodMk m2))
    have a2 : MeasurableSet {z : ℝ × ℝ | poolBot (s.bid i) w (s.bid i z.2) ≤
        s.offer j z.1 (s.bid j z.1) (s.bid i z.2)} :=
      measurableSet_le ((poolBot_mono hw0.le).measurable.comp m2)
        ((hs.offer_meas j).comp (measurable_fst.prodMk (m1.prodMk m2)))
    have : {z : ℝ × ℝ | 0 < pairWin 0 (s.bid j z.1) (s.bid i z.2) →
        poolBot (s.bid i) w (s.bid i z.2) ≤ s.offer j z.1 (s.bid j z.1) (s.bid i z.2)} =
        {z : ℝ × ℝ | 0 < pairWin 0 (s.bid j z.1) (s.bid i z.2)}ᶜ ∪
          {z : ℝ × ℝ | poolBot (s.bid i) w (s.bid i z.2) ≤
            s.offer j z.1 (s.bid j z.1) (s.bid i z.2)} := by
      ext z; exact imp_iff_not_or
    rw [this]
    exact a1.compl.union a2
  have h2 := (Measure.ae_ae_comm hmeas).1 h1
  filter_upwards [ae_mem_Ioo_const hw i, resale_efficient_ae heff hij, h2] with x k1 k2 k3
  exact ⟨k1, k2, k3⟩

/-- At a good value `x`, for almost every value `t` of the rival: if `t < x`, bidder `i` buys after
losing and does not sell after winning, and conversely if `t > x`. -/
theorem sellerGood_split (hs : s.IsAdmissible w) {i j : Fin 2} {x : ℝ}
    (hx : SellerGood D w s i j x) :
    ∀ᵐ t ∂(D j).law,
      (t < x → pairWin 0 (s.bid j t) (s.bid i x) *
          (1 - s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))) = 0 ∧
        pairWin 0 (s.bid i x) (s.bid j t) *
          s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t)) = 0) ∧
      (x < t → pairWin 0 (s.bid i x) (s.bid j t) *
          (1 - s.accept j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))) = 0 ∧
        pairWin 0 (s.bid j t) (s.bid i x) *
          s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)) = 0) := by
  filter_upwards [hx.2.1] with t ht
  have hn : ∀ i x b c p, 0 ≤ s.accept i x b c p ∧ 0 ≤ 1 - s.accept i x b c p := fun i x b c p =>
    ⟨(hs.accept_mem i x b c p).1, sub_nonneg.2 (hs.accept_mem i x b c p).2⟩
  constructor
  · intro htx
    have h1 : ¬ 0 < sellerOwner s j i t x := fun h => absurd (ht.2 h) (not_le.2 htx)
    unfold sellerOwner at h1
    have a1 := mul_nonneg (pairWin_nonneg 0 (s.bid j t) (s.bid i x))
      (hn i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))).2
    have a2 := mul_nonneg (pairWin_nonneg 0 (s.bid i x) (s.bid j t))
      (hn j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).1
    constructor <;> linarith
  · intro htx
    have h1 : ¬ 0 < sellerOwner s i j x t := fun h => absurd (ht.1 h) (not_le.2 htx)
    unfold sellerOwner at h1
    have a1 := mul_nonneg (pairWin_nonneg 0 (s.bid i x) (s.bid j t))
      (hn j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).2
    have a2 := mul_nonneg (pairWin_nonneg 0 (s.bid j t) (s.bid i x))
      (hn i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))).1
    constructor <;> linarith

/-- A rational buyer's gain is at least what any other acceptance probability would give him. -/
theorem buyer_gain_ge (hr : s.BuyerRational) (i : Fin 2) (z b c p : ℝ) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : a * (z - p) ≤ s.accept i z b c p * (z - p) := by
  rcases lt_trichotomy p z with h | h | h
  · rw [(hr i z b c p).1 h]; nlinarith [ha.2]
  · rw [h, sub_self, mul_zero, mul_zero]
  · rw [(hr i z b c p).2 h]; nlinarith [ha.1]

theorem law_real_indicator (E : ValueDist) {A : Set ℝ} (hA : MeasurableSet A) (r : ℝ) :
    Integrable (A.indicator fun _ => r) E.law ∧
      ∫ t, A.indicator (fun _ => r) t ∂E.law = E.law.real A * r := by
  have := E.isProbabilityMeasure_law
  refine ⟨(integrable_const r).indicator hA, ?_⟩
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul]

/-- **The incentive constraint of an efficient equilibrium** (Krishna, p. 56). A bidder with value
`z` can bid and make offers as if his value were `x`. Since the outcome is efficient he then gets
the object with probability `F_j(x)`, so that `U_i(z) ≥ U_i(x) + (z - x) F_j(x)`. -/
theorem sellerEq_mimic (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (h : IsSellerOfferEq D w s) {i j : Fin 2} (hij : j ≠ i) {x z : ℝ}
    (hx : SellerGood D w s i j x) (hz : z ∈ Set.Icc 0 w) :
    sellerProfit D s i j x + (z - x) * (D j).F x ≤ sellerProfit D s i j z := by
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hpm := offer_plan_measurable hs i x (s.bid i x)
  have h1 := h.2 i j hij z hz (s.bid i x) (s.offer i x (s.bid i x)) hpm
    fun c => hs.offer_mem _ _ _ _
  refine le_trans ?_ h1
  have h2 := sellerIntegrand_integrable hs (D j) i j hxI (s.bid i x) hpm fun c =>
    hs.offer_mem _ _ _ _
  have h3 := sellerIntegrand_integrable hs (D j) i j hz (s.bid i x) hpm fun c =>
    hs.offer_mem _ _ _ _
  obtain ⟨h4, h5⟩ := law_real_indicator (D j) (A := Set.Iio x) measurableSet_Iio (z - x)
  rw [(D j).law_real_Iio] at h5
  unfold sellerProfit sellerPayoff
  rw [mul_comm (z - x), ← h5, ← integral_add h2 h4]
  refine integral_mono_ae (h2.add h4) h3 ?_
  have hne : ∀ᵐ t ∂(D j).law, t ≠ x := by
    have := (D j).noAtoms_law
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
  filter_upwards [sellerGood_split hs hx, hne, ae_mem_Ioo_const hw j] with t ht htx htI
  have hsum := pairWin_add (hs.bid_nonneg i x hxI) (hs.bid_nonneg j t ⟨htI.1.le, htI.2.le⟩)
  have hgain := buyer_gain_ge h.1 i z (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))
    (hs.accept_mem i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)))
  have hgain' := mul_le_mul_of_nonneg_left hgain (pairWin_nonneg 0 (s.bid j t) (s.bid i x))
  simp only [sellerIntegrand]
  rcases lt_or_gt_of_ne htx with h6 | h6
  · obtain ⟨k1, k2⟩ := ht.1 h6
    rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h6)]
    linear_combination hgain' + (x - z) * hsum - (x - z) * k1 - (x - z) * k2
  · obtain ⟨k1, k2⟩ := ht.2 h6
    rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h6.le)]
    linear_combination hgain' + (x - z) * k1 + (x - z) * k2

/-- A bidder with a lower value `z` who behaves as if his value were `x`, except that he does not
buy the object at a price above his value, loses at most `x - z` when he wins against a lower value.
Here the price that a bidder with value `x` is asked is at least `x`. -/
theorem sellerEq_mimic_down (hs : s.IsAdmissible w) (h : IsSellerOfferEq D w s)
    {i j : Fin 2} (hij : j ≠ i) {x z : ℝ} (hx : SellerGood D w s i j x)
    (hbot : poolBot (s.bid i) w (s.bid i x) = x) (hz : z ∈ Set.Icc 0 w) (hzx : z < x)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hAw : ∀ᵐ t ∂(D j).law, t < x → 0 < pairWin 0 (s.bid i x) (s.bid j t) → t ∈ A) :
    sellerProfit D s i j x - (x - z) * (D j).law.real A ≤ sellerProfit D s i j z := by
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hpm := offer_plan_measurable hs i x (s.bid i x)
  have h1 := h.2 i j hij z hz (s.bid i x) (s.offer i x (s.bid i x)) hpm
    fun c => hs.offer_mem _ _ _ _
  refine le_trans ?_ h1
  have h2 := sellerIntegrand_integrable hs (D j) i j hxI (s.bid i x) hpm fun c =>
    hs.offer_mem _ _ _ _
  have h3 := sellerIntegrand_integrable hs (D j) i j hz (s.bid i x) hpm fun c =>
    hs.offer_mem _ _ _ _
  obtain ⟨h4, h5⟩ := law_real_indicator (D j) hA (x - z)
  unfold sellerProfit sellerPayoff
  rw [mul_comm (x - z), ← h5, ← integral_sub h2 h4]
  refine integral_mono_ae (h2.sub h4) h3 ?_
  have hne : ∀ᵐ t ∂(D j).law, t ≠ x := by
    have := (D j).noAtoms_law
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
  filter_upwards [sellerGood_split hs hx, hne, hx.2.2, hAw] with t ht htx hoff hmem
  simp only [sellerIntegrand]
  have hW := pairWin_nonneg 0 (s.bid i x) (s.bid j t)
  have hW1 := pairWin_le_one 0 (s.bid i x) (s.bid j t)
  have hW' := pairWin_nonneg 0 (s.bid j t) (s.bid i x)
  have hacc := hs.accept_mem j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))
  -- nothing is gained from buying
  have hlose : pairWin 0 (s.bid j t) (s.bid i x) *
      (s.accept i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)) *
        (x - s.offer j t (s.bid j t) (s.bid i x))) ≤
      pairWin 0 (s.bid j t) (s.bid i x) *
      (s.accept i z (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x)) *
        (z - s.offer j t (s.bid j t) (s.bid i x))) := by
    rcases hW'.eq_or_lt with h6 | h6
    · rw [← h6, zero_mul, zero_mul]
    · have h7 := hoff h6
      rw [hbot] at h7
      rw [(h.1 i z _ _ _).2 (hzx.trans_le h7), zero_mul, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hW'
        (mul_nonpos_of_nonneg_of_nonpos (hs.accept_mem _ _ _ _ _).1 (by linarith))
  have hind : 0 ≤ A.indicator (fun _ => x - z) t :=
    Set.indicator_nonneg (fun _ _ => (sub_pos.2 hzx).le) t
  rcases lt_or_gt_of_ne htx with h6 | h6
  · rcases hW.eq_or_lt with h7 | h7
    · rw [← h7]; linarith
    · rw [Set.indicator_of_mem (hmem h6 h7)]
      have h8 : pairWin 0 (s.bid i x) (s.bid j t) * (1 - s.accept j t (s.bid j t) (s.bid i x)
          (s.offer i x (s.bid i x) (s.bid j t))) ≤ 1 :=
        (mul_le_of_le_one_left (sub_nonneg.2 hacc.2) hW1).trans (by linarith [hacc.1])
      nlinarith [mul_le_mul_of_nonneg_right h8 (sub_pos.2 hzx).le]
  · obtain ⟨k1, -⟩ := ht.2 h6
    linear_combination hlose + hind + (x - z) * k1

/-! ### There is no pooling -/

/-- **p. 57** (Krishna): if the rival makes the same bid `c` at all values in `(s₁, s₂)`, then a
bidder with a value in this interval bids less than `c`. Otherwise he would win against some of
these values, and he would then ask a price that some of the higher ones reject. -/
theorem sellerEq_bid_lt_of_pool (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) {s₁ s₂ c : ℝ}
    (h1 : 0 ≤ s₁) (h2 : s₂ ≤ w) (hpool : ∀ t ∈ Set.Ioo s₁ s₂, s.bid j t = c) :
    ∀ x ∈ Set.Ioo s₁ s₂, s.bid i x < c := by
  intro x₀ hx₀
  by_contra! hn
  obtain ⟨x, hxG, hx1, hx2⟩ := exists_good (hw i) (G := {x | SellerGood D w s i j x})
    (sellerGood_ae hw hs hm h heff hij) (h1.trans hx₀.1.le) hx₀.2 h2
  have hxI : x ∈ Set.Icc 0 w := ⟨hxG.1.1.le, hxG.1.2.le⟩
  have hbx : c ≤ s.bid i x := hn.trans (hm i ⟨h1.trans hx₀.1.le, hx₀.2.le.trans h2⟩ hxI hx1.le)
  have hs1x : s₁ < x := hx₀.1.trans hx1
  have hb0 := hs.bid_nonneg i x hxI
  have hwin : 0 < pairWin 0 (s.bid i x) c := (pairWin_pos_iff hb0).2 hbx
  set p := s.offer i x (s.bid i x) c with hp
  -- the price at this bid is not above the own value
  have hpx : p ≤ x := by
    by_contra! hpn
    obtain ⟨t, ht, ht1, ht2⟩ := exists_good (hw j) (sellerGood_split hs hxG)
      (a := x) (b := min p s₂) hxI.1 (lt_min hpn hx2) ((min_le_right _ _).trans h2)
    have h3 := (ht.2 ht1).1
    have htp := (lt_min_iff.1 ht2).1
    rw [hpool t ⟨hs1x.trans ht1, (lt_min_iff.1 ht2).2⟩, ← hp, (h.1 j t _ _ _).2 htp] at h3
    linarith
  set r := (x + s₂) / 2 with hr
  have hxr : x < r := by linarith
  have hrs : r < s₂ := by linarith
  have h3 := sellerEq_no_improvement hs h hij hxI
    (q := fun c' => if c' = c then r else s.offer i x (s.bid i x) c')
    (Measurable.ite (measurableSet_singleton c) measurable_const
      (offer_plan_measurable hs i x (s.bid i x)))
    (fun c' => by
      split_ifs
      · exact ⟨hxI.1.trans hxr.le, hrs.le.trans h2⟩
      · exact hs.offer_mem _ _ _ _) (Eventually.of_forall fun t _ => by
    have hacc := hs.accept_mem j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))
    by_cases htc : s.bid j t = c
    · simp only [htc, ↓reduceIte]
      rw [htc, ← hp] at hacc
      rw [← hp]
      refine le_trans ?_ (le_sellValue x t r)
      nlinarith [mul_le_mul_of_nonneg_left hpx hacc.1]
    · simp only [htc, ↓reduceIte]
      exact sale_le_sellValue hacc
        (h.1 j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))).2)
  obtain ⟨t, ht, ht1, ht2⟩ := exists_good (hw j) h3 (hxI.1.trans hxr.le) hrs h2
  have htc := hpool t ⟨hs1x.trans (hxr.trans ht1), ht2⟩
  have h4 := ht (by rw [htc]; exact hwin)
  have hacc := hs.accept_mem j t c (s.bid i x) p
  simp only [htc, ↓reduceIte, ← hp] at h4
  rw [sellValue] at h4
  simp only [ht1.le, ↓reduceIte] at h4
  rw [max_eq_left hxr.le] at h4
  nlinarith [mul_le_mul_of_nonneg_left hpx hacc.1]

/-- **p. 57** (Krishna): pooling is incompatible with efficiency. In an efficient equilibrium with
nondecreasing strategies no bid is made at all values of an interval. -/
theorem sellerEq_no_pool (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) (j : Fin 2) {s₁ s₂ c : ℝ}
    (h1 : 0 ≤ s₁) (h12 : s₁ < s₂) (h2 : s₂ ≤ w) :
    ¬ ∀ t ∈ Set.Ioo s₁ s₂, s.bid j t = c := by
  intro hpool
  set i := rival j with hi
  have hij : j ≠ i := (rival_ne j).symm
  have hlow := sellerEq_bid_lt_of_pool hw hs hm h heff hij h1 h2 hpool
  have hG := sellerGood_ae hw hs hm h heff hij
  obtain ⟨z, hz, hz1, hz2⟩ := exists_good (hw i) (G := {x | SellerGood D w s i j x}) hG h1 h12 h2
  obtain ⟨x, hx, hx1, hx2⟩ := exists_good (hw i) (G := {x | SellerGood D w s i j x}) hG
    (h1.trans hz1.le) hz2 h2
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hzI : z ∈ Set.Icc 0 w := ⟨hz.1.1.le, hz.1.2.le⟩
  have hxs : x ∈ Set.Ioo s₁ s₂ := ⟨hz1.trans hx1, hx2⟩
  -- bidder `i` does not pool below `x`
  have hbot : poolBot (s.bid i) w (s.bid i x) = x := by
    refine le_antisymm (poolBot_le (hm i) hxI) ?_
    by_contra! hlt
    have hl0 := (poolBot_mem (g := s.bid i) (hxI.1.trans hxI.2) (s.bid i x)).1
    have h3 := sellerEq_bid_lt_of_pool hw hs hm h heff hij.symm
      (s₁ := poolBot (s.bid i) w (s.bid i x)) (s₂ := x) (c := s.bid i x) hl0 hxI.2
      (fun t ht => eq_of_poolBot_lt (hm i) hxI ht.1 ht.2.le)
    obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hlt hxs.1)
    have ht3 := max_lt_iff.1 ht1
    have h4 := h3 t ⟨ht3.1, ht2⟩
    rw [hpool t ⟨ht3.2, ht2.trans hxs.2⟩] at h4
    exact absurd (hlow x hxs) (not_lt.2 h4.le)
  have h3 := sellerEq_mimic_down hs h hij hx hbot hzI hx1 (A := Set.Iic s₁) measurableSet_Iic (by
    refine Eventually.of_forall fun t htx hpos => ?_
    by_contra! hn
    have hts : s₁ < t := by simpa using hn
    rw [hpool t ⟨hts, htx.trans hxs.2⟩, pairWin_of_lt (hlow x hxs)] at hpos
    exact lt_irrefl _ hpos)
  have h4 := sellerEq_mimic hw hs h hij hz hxI
  rw [← (D j).F_eq_measureReal] at h3
  have h5 : (D j).F s₁ < (D j).F z :=
    (D j).F_strictMonoOn_of_lt h1 (by rw [hw, openSupport_coe]; exact hz.1) hz1
  nlinarith

/-- **p. 57** (Krishna): in an efficient equilibrium the strategies are strictly increasing. -/
theorem sellerEq_strictMonoOn (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) (j : Fin 2) :
    StrictMonoOn (s.bid j) (Set.Icc 0 w) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hm j hx hy hxy.le) fun he => ?_
  refine sellerEq_no_pool hw hs hm h heff j (c := s.bid j x) hx.1 hxy hy.2 fun t ht => ?_
  have htI : t ∈ Set.Icc 0 w := ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
  exact le_antisymm ((hm j htI hy ht.2.le).trans_eq he.symm) (hm j hx htI ht.1.le)

/-! ### The bids are ordered as the values -/

/-- In an efficient equilibrium a bidder with a higher value than his rival bids more. -/
theorem sellerEq_order (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) {t : ℝ}
    (ht0 : 0 < t) {y : ℝ} (hty : t < y) (hyw : y < w) : s.bid j t < s.bid i y := by
  have hstrict := sellerEq_strictMonoOn hw hs hm h heff
  have hG := sellerGood_ae hw hs hm h heff hij
  have hlaw := (D j).isProbabilityMeasure_law
  obtain ⟨x, hx, hx1, hx2⟩ := exists_good (hw i) (G := {x | SellerGood D w s i j x}) hG
    ht0.le hty hyw.le
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  refine lt_of_le_of_lt ?_ (hstrict i hxI ⟨(ht0.trans hty).le, hyw.le⟩ hx2)
  by_contra! hn
  have hbot : poolBot (s.bid i) w (s.bid i x) = x := by
    refine le_antisymm (poolBot_le (hm i) hxI) ?_
    by_contra! hlt
    obtain ⟨u, hu1, hu2⟩ := exists_between hlt
    have hu0 := (poolBot_mem (g := s.bid i) (hxI.1.trans hxI.2) (s.bid i x)).1.trans hu1.le
    exact (hstrict i ⟨hu0, hu2.le.trans hxI.2⟩ hxI hu2).ne
      (eq_of_poolBot_lt (hm i) hxI hu1 hu2.le)
  -- bidder `i` with value `x` does not win against values above `t`
  obtain ⟨z, hz, hz1, hz2⟩ := exists_good (hw i) (G := {x | SellerGood D w s i j x}) hG
    ht0.le hx1 hxI.2
  have hzI : z ∈ Set.Icc 0 w := ⟨hz.1.1.le, hz.1.2.le⟩
  have h3 := sellerEq_mimic_down hs h hij hx hbot hzI hz2 (A := Set.Iic t) measurableSet_Iic (by
    filter_upwards [ae_mem_Ioo_const hw j] with u hu _ hpos
    by_contra! hnn
    have hut : t < u := by simpa using hnn
    rw [pairWin_of_lt (hn.trans_le (hm j ⟨ht0.le, (hx1.trans_le hxI.2).le⟩
      ⟨hu.1.le, hu.2.le⟩ hut.le))] at hpos
    exact lt_irrefl _ hpos)
  have h4 := sellerEq_mimic hw hs h hij hz hxI
  rw [← (D j).F_eq_measureReal] at h3
  have h5 : (D j).F t < (D j).F z :=
    (D j).F_strictMonoOn_of_lt ht0.le (by rw [hw, openSupport_coe]; exact hz.1) hz1
  nlinarith

/-- In an efficient equilibrium there is no resale: a bidder with value `x` wins against all lower
values, and his profit is `F_j(x) (x - β_i(x))`. -/
theorem sellerEq_profit (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) {x : ℝ}
    (hx : SellerGood D w s i j x) :
    sellerProfit D s i j x = (D j).F x * (x - s.bid i x) := by
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have hb0 := hs.bid_nonneg i x hxI
  rw [← (D j).law_real_Iio, ← (law_real_indicator (D j) measurableSet_Iio _).2]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t ∂(D j).law, t ≠ x := by
    have := (D j).noAtoms_law
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
  filter_upwards [sellerGood_split hs hx, hne, ae_mem_Ioo_const hw j] with t ht htx htI
  simp only [sellerIntegrand]
  rcases lt_or_gt_of_ne htx with h6 | h6
  · have h7 := sellerEq_order hw hs hm h heff hij htI.1 h6 hx.1.2
    have k2 := (ht.1 h6).2
    rw [pairWin_of_gt hb0 h7, one_mul] at k2
    rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h6), pairWin_of_gt hb0 h7,
      pairWin_of_lt h7, k2]
    ring
  · have h7 := sellerEq_order hw hs hm h heff hij.symm hx.1.1 h6 htI.2
    have k2 := (ht.2 h6).2
    rw [pairWin_of_gt (hb0.trans h7.le) h7, one_mul] at k2
    rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h6.le), pairWin_of_lt h7, k2]
    ring

/-- **The bids in an efficient equilibrium** (Krishna, (4.30) and (4.31), p. 56): at almost every
value `F_j(x) β_i(x) = ∫₀ˣ t f_j(t) dt = x F_j(x) - ∫₀ˣ F_j`. -/
theorem sellerEq_bid (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ x, SellerGood D w s i j x →
      (D j).F x * s.bid i x = x * (D j).F x - ∫ t in (0 : ℝ)..x, (D j).F t := by
  have hG := sellerGood_ae hw hs hm h heff hij
  have hprofit : ∀ x, SellerGood D w s i j x →
      sellerProfit D s i j x = (D j).F x * (x - s.bid i x) := fun x hx =>
    sellerEq_profit hw hs hm h heff hij hx
  refine efficient_bid_eq (hw i) (U := sellerProfit D s i j) (G := {x | SellerGood D w s i j x})
    (D j).F_continuous (D j).F_nonneg (D j).F_le_one (D j).F_mono hG (fun x hx => hx.1)
    (fun x hx z hz => sellerEq_mimic hw hs h hij hx ⟨hz.1.1.le, hz.1.2.le⟩) (fun x hx => ?_)
    hprofit fun x hx => hs.bid_nonneg i x ⟨hx.1.1.le, hx.1.2.le⟩
  -- staying out gives a nonnegative payoff
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have h1 := h.2 i j hij x hxI (-1) (s.offer i x (-1)) (offer_plan_measurable hs i x (-1))
    fun c => hs.offer_mem _ _ _ _
  refine le_trans (integral_nonneg fun t => ?_) h1
  simp only [sellerIntegrand, pairWin_of_lt_reserve (show (-1 : ℝ) < 0 by norm_num), zero_mul,
    zero_add, Pi.zero_apply]
  refine mul_nonneg (pairWin_nonneg _ _ _) ?_
  have := buyer_gain_ge h.1 i x (-1) (s.bid j t) (s.offer j t (s.bid j t) (-1)) (a := 0)
    ⟨le_rfl, zero_le_one⟩
  rwa [zero_mul] at this

/-- If a first-price auction followed by an offer of the winner has an efficient equilibrium with
nondecreasing bidding strategies, then the two value distributions are the same. -/
theorem sellerEq_F_eq (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) : (D 0).F = (D 1).F := by
  refine efficient_bids_F_eq hw (β := s.bid) (G := fun i => {x | SellerGood D w s i (rival i) x})
    (fun i => sellerGood_ae hw hs hm h heff (rival_ne i)) (fun i x hx => hx.1)
    (fun i j hij t ht x htx hx => sellerEq_order hw hs hm h heff hij ht htx hx) ?_
  intro i j hij x hx
  rcases eq_or_eq_rival i j with rfl | rfl
  · exact absurd rfl hij
  · exact sellerEq_bid hw hs hm h heff hij x hx

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Resale when the bids reveal the values

Krishna, *Auction Theory*, §4.4 (pp. 55-56). If the bidding strategies are strictly increasing, the
announced bids reveal the values, and the bidder who makes the offer asks for the value of the
rival whenever there is a gain from trade (`sellerRevealing`, `buyerRevealing`).

* `equation_4_29`, `equation_4_29_buyer`: the expected payment of a bidder who behaves as if his
  value were `z`, net of what he pays and receives for resale.
* `sellerRevealing_isEq`, `buyerRevealing_isEq`: if the two values have the same distribution, then
  the symmetric equilibrium strategies `E[X | X < x]` of the first-price auction, followed by these
  offers, are an equilibrium with resale, and it is efficient. So the conditions of Proposition 4.6
  can be met, and the assumption that the distributions differ is what makes efficiency impossible.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- The projection of a value on `[0, w]`; it makes the strategies below well defined for all real
numbers. -/
noncomputable def clampValue (w x : ℝ) : ℝ := max 0 (min x w)

theorem clampValue_eq {w x : ℝ} (hx : x ∈ Set.Icc 0 w) : clampValue w x = x := by
  rw [clampValue, min_eq_left hx.2, max_eq_right hx.1]

theorem clampValue_mem {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : clampValue w x ∈ Set.Icc 0 w :=
  ⟨le_max_left _ _, max_le hw (min_le_right _ _)⟩

theorem clampValue_measurable (w : ℝ) : Measurable (clampValue w) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- The strategies on p. 55 (Krishna): after the bid `c` of the rival, whose value must be `φ_j(c)`,
the winner offers to sell at the price `φ_j(c)` if this is above his own value. Otherwise he asks
for his own value, which the rival rejects. Offers up to the own value are accepted. -/
noncomputable def sellerRevealing (β : Fin 2 → ℝ → ℝ) (w : ℝ) : ResaleProfile where
  bid := β
  offer i x _ c := max (clampValue w x) (poolBot (β (rival i)) w c)
  accept _ x _ _ p := if p ≤ x then 1 else 0

/-- The corresponding strategies if the loser makes the offer (p. 57): he offers to buy at the price
`φ_j(c)` if this is below his own value, and offers his own value otherwise. -/
noncomputable def buyerRevealing (β : Fin 2 → ℝ → ℝ) (w : ℝ) : ResaleProfile where
  bid := β
  offer i x _ c := min (clampValue w x) (poolBot (β (rival i)) w c)
  accept _ x _ _ p := if x ≤ p then 1 else 0

theorem sellerRevealing_rational (β : Fin 2 → ℝ → ℝ) (w : ℝ) :
    (sellerRevealing β w).BuyerRational := fun _ x _ _ p => by
  constructor
  · intro h; simp only [sellerRevealing, h.le, ↓reduceIte]
  · intro h; simp only [sellerRevealing, not_le.2 h, ↓reduceIte]

theorem buyerRevealing_rational (β : Fin 2 → ℝ → ℝ) (w : ℝ) :
    (buyerRevealing β w).OwnerRational := fun _ x _ _ p => by
  constructor
  · intro h; simp only [buyerRevealing, h.le, ↓reduceIte]
  · intro h; simp only [buyerRevealing, not_le.2 h, ↓reduceIte]

variable {w : ℝ} {β : Fin 2 → ℝ → ℝ}

theorem sellerRevealing_admissible (hw : 0 ≤ w) (hβ : ∀ i, Measurable (β i))
    (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x) : (sellerRevealing β w).IsAdmissible w where
  bid_meas := hβ
  offer_meas i := ((clampValue_measurable w).comp measurable_fst).max
    ((poolBot_mono hw).measurable.comp measurable_snd.snd)
  accept_meas _ := Measurable.ite (measurableSet_le measurable_snd.snd.snd measurable_fst)
    measurable_const measurable_const
  bid_nonneg := h0
  offer_mem i x _ c := ⟨(clampValue_mem hw x).1.trans (le_max_left _ _),
    max_le (clampValue_mem hw x).2 (poolBot_mem hw c).2⟩
  accept_mem _ x _ _ p := by
    simp only [sellerRevealing]
    split_ifs <;> constructor <;> norm_num

theorem buyerRevealing_admissible (hw : 0 ≤ w) (hβ : ∀ i, Measurable (β i))
    (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x) : (buyerRevealing β w).IsAdmissible w where
  bid_meas := hβ
  offer_meas i := ((clampValue_measurable w).comp measurable_fst).min
    ((poolBot_mono hw).measurable.comp measurable_snd.snd)
  accept_meas _ := Measurable.ite (measurableSet_le measurable_fst measurable_snd.snd.snd)
    measurable_const measurable_const
  bid_nonneg := h0
  offer_mem i x _ c := ⟨le_min (clampValue_mem hw x).1 (poolBot_mem hw c).1,
    (min_le_left _ _).trans (clampValue_mem hw x).2⟩
  accept_mem _ x _ _ p := by
    simp only [buyerRevealing]
    split_ifs <;> constructor <;> norm_num

/-- A strictly increasing strategy reveals the value. -/
theorem poolBot_eq {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 w)) {x : ℝ}
    (hx : x ∈ Set.Icc 0 w) : poolBot g w (g x) = x := by
  refine le_antisymm (poolBot_le hg.monotoneOn hx) ?_
  by_contra! hlt
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  have hu0 := (poolBot_mem (g := g) (hx.1.trans hx.2) (g x)).1.trans hu1.le
  exact (hg ⟨hu0, hu2.le.trans hx.2⟩ hx hu2).ne (eq_of_poolBot_lt hg.monotoneOn hx hu1 hu2.le)

/-! ### Net payments -/

/-- What bidder `i` pays on balance if he behaves as if his value were `z` and the rival's value is
`t`, when the winner makes the offer: his bid minus the price that he receives if he wins, and the
price that he pays for the object if he loses and accepts the rival's offer. -/
noncomputable def sellerPaymentIntegrand (s : ResaleProfile) (i j : Fin 2) (z t : ℝ) : ℝ :=
  pairWin 0 (s.bid i z) (s.bid j t) * (s.bid i z -
      s.accept j t (s.bid j t) (s.bid i z) (s.offer i z (s.bid i z) (s.bid j t)) *
        s.offer i z (s.bid i z) (s.bid j t)) +
    pairWin 0 (s.bid j t) (s.bid i z) *
      (s.accept i z (s.bid i z) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i z)) *
        s.offer j t (s.bid j t) (s.bid i z))

/-- What bidder `i` pays on balance if he behaves as if his value were `z` and the rival's value is
`t`, when the loser makes the offer. -/
noncomputable def buyerPaymentIntegrand (s : ResaleProfile) (i j : Fin 2) (z t : ℝ) : ℝ :=
  pairWin 0 (s.bid i z) (s.bid j t) * (s.bid i z -
      s.accept i z (s.bid i z) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i z)) *
        s.offer j t (s.bid j t) (s.bid i z)) +
    pairWin 0 (s.bid j t) (s.bid i z) *
      (s.accept j t (s.bid j t) (s.bid i z) (s.offer i z (s.bid i z) (s.bid j t)) *
        s.offer i z (s.bid i z) (s.bid j t))

/-- The expected net payment `m_i(z)` (Krishna, p. 55) when the winner makes the offer. -/
noncomputable def sellerPayment (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (z : ℝ) : ℝ :=
  ∫ t, sellerPaymentIntegrand s i j z t ∂E.law

/-- The expected net payment `m_i(z)` when the loser makes the offer. -/
noncomputable def buyerPayment (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (z : ℝ) : ℝ :=
  ∫ t, buyerPaymentIntegrand s i j z t ∂E.law

/-- The payoff is the value of the object if one owns it in the end, minus the net payment. -/
theorem sellerIntegrand_eq (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) :
    sellerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t =
      x * sellerOwner s i j x t - sellerPaymentIntegrand s i j x t := by
  unfold sellerIntegrand sellerOwner sellerPaymentIntegrand; ring

theorem buyerIntegrand_eq (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) :
    buyerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t =
      x * buyerOwner s i j x t - buyerPaymentIntegrand s i j x t := by
  unfold buyerIntegrand buyerOwner buyerPaymentIntegrand; ring

/-- A payment of `b` whenever the rival's value is below `y`, corrected by transfers `g(t)` at the
values between `y` and `z`. -/
theorem integral_transfers (E : ValueDist) {y z b : ℝ} {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : ∀ᵐ t ∂E.law, h t = (Set.Iio y).indicator (fun _ => b) t -
      (Set.Ioo z y).indicator g t + (Set.Ioo y z).indicator g t) :
    ∫ t, h t ∂E.law = E.F y * b - ∫ t in z..y, g t * E.f t := by
  have := E.isProbabilityMeasure_law
  have hint : ∀ a c, Integrable ((Set.Ioo a c).indicator g) E.law := fun a c =>
    (integrable_indicator_iff measurableSet_Ioo).2
      ((hg.continuousOn.integrableOn_Icc (a := a) (b := c)).mono_set Set.Ioo_subset_Icc_self)
  have hval : ∀ a c, a ≤ c → ∫ t, (Set.Ioo a c).indicator g t ∂E.law =
      ∫ t in a..c, g t * E.f t := fun a c hac => by
    rw [integral_indicator measurableSet_Ioo, E.setIntegral_law _ measurableSet_Ioo,
      intervalIntegral.integral_of_le hac, integral_Ioc_eq_integral_Ioo]
  have hemp : ∀ a c, c ≤ a → ∫ t, (Set.Ioo a c).indicator g t ∂E.law = 0 := fun a c hac => by
    rw [Set.Ioo_eq_empty (not_lt.2 hac)]; simp
  have h1 : Integrable ((Set.Iio y).indicator fun _ => b) E.law :=
    (integrable_const b).indicator measurableSet_Iio
  have e1 := integral_add (h1.sub (hint z y)) (hint y z)
  have e2 := integral_sub h1 (hint z y)
  simp only [Pi.sub_apply] at e1
  rw [integral_congr_ae hh, e1, e2, integral_indicator measurableSet_Iio, setIntegral_const,
    E.law_real_Iio, smul_eq_mul]
  rcases le_total z y with hzy | hzy
  · rw [hval z y hzy, hemp y z hzy, add_zero]
  · rw [hemp z y hzy, hval y z hzy, intervalIntegral.integral_symm y z]
    ring

theorem ae_Ioo_of_width {E : ValueDist} (hw : E.ω = (w : EReal)) :
    ∀ᵐ t ∂E.law, t ∈ Set.Ioo 0 w := by
  have := E.ae_mem_openSupport
  rwa [hw, openSupport_coe] at this

theorem ae_ne_point (E : ValueDist) (x : ℝ) : ∀ᵐ t ∂E.law, t ≠ x := by
  have := E.noAtoms_law
  exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)

/-- **Equation (4.29)** (Krishna, p. 55). Let the strategies be strictly increasing, with resale at
the price offered by the winner. If bidder `i` behaves as if his value were `z`, and `y` is the
value at which the rival makes the same bid, `y = φ_j(β_i(z))`, then his expected net payment is
`F_j(y) β_i(z) - ∫_z^y max {z, t} f_j(t) dt`. -/
theorem equation_4_29 {E : ValueDist} (hw : E.ω = (w : EReal))
    (hβ : ∀ i, StrictMonoOn (β i) (Set.Icc 0 w)) (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x)
    (i : Fin 2) {y z : ℝ} (hy : y ∈ Set.Icc 0 w) (hz : z ∈ Set.Icc 0 w)
    (hyz : β (rival i) y = β i z) :
    sellerPayment E (sellerRevealing β w) i (rival i) z =
      E.F y * β i z - ∫ t in z..y, max z t * E.f t := by
  refine integral_transfers E (continuous_const.max continuous_id) ?_
  filter_upwards [ae_Ioo_of_width hw, ae_ne_point E y, ae_ne_point E z] with t ht hty htz
  have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
  simp only [sellerPaymentIntegrand, sellerRevealing, rival_rival, clampValue_eq hz,
    clampValue_eq htI, poolBot_eq (hβ i) hz, poolBot_eq (hβ (rival i)) htI]
  rcases lt_or_gt_of_ne hty with h1 | h1
  · have h2 : β (rival i) t < β i z := hyz ▸ hβ (rival i) htI hy h1
    rw [pairWin_of_gt (h0 i z hz) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
  · have h2 : β i z < β (rival i) t := hyz ▸ hβ (rival i) hy htI h1
    rw [pairWin_of_gt (h0 (rival i) t htI) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
    · simp [h3, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]

/-- **Equation (4.29) if the loser makes the offer** (Krishna, p. 57): the resale price is the
smaller of the two values. -/
theorem equation_4_29_buyer {E : ValueDist} (hw : E.ω = (w : EReal))
    (hβ : ∀ i, StrictMonoOn (β i) (Set.Icc 0 w)) (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x)
    (i : Fin 2) {y z : ℝ} (hy : y ∈ Set.Icc 0 w) (hz : z ∈ Set.Icc 0 w)
    (hyz : β (rival i) y = β i z) :
    buyerPayment E (buyerRevealing β w) i (rival i) z =
      E.F y * β i z - ∫ t in z..y, min z t * E.f t := by
  refine integral_transfers E (continuous_const.min continuous_id) ?_
  filter_upwards [ae_Ioo_of_width hw, ae_ne_point E y, ae_ne_point E z] with t ht hty htz
  have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
  simp only [buyerPaymentIntegrand, buyerRevealing, rival_rival, clampValue_eq hz,
    clampValue_eq htI, poolBot_eq (hβ i) hz, poolBot_eq (hβ (rival i)) htI]
  rcases lt_or_gt_of_ne hty with h1 | h1
  · have h2 : β (rival i) t < β i z := hyz ▸ hβ (rival i) htI hy h1
    rw [pairWin_of_gt (h0 i z hz) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
  · have h2 : β i z < β (rival i) t := hyz ▸ hβ (rival i) hy htI h1
    rw [pairWin_of_gt (h0 (rival i) t htI) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
    · simp [h3, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]

/-! ### The symmetric case -/

variable {E : ValueDist}

/-- The strategies of the symmetric first-price auction, `β(x) = E[X | X < x]`, for both bidders. -/
noncomputable def symmetricBids (E : ValueDist) : Fin 2 → ℝ → ℝ := fun _ => E.condMeanBelow

theorem symmetricBids_strictMonoOn (hw : E.ω = (w : EReal)) (i : Fin 2) :
    StrictMonoOn (symmetricBids E i) (Set.Icc 0 w) := by
  have := condMean_strictMonoOn E
  rwa [hw, closedSupport_coe] at this

/-- `∫_{t < z} (t - b) dF = F(z) (β(z) - b)`. -/
theorem integral_win_below (E : ValueDist) {z : ℝ} (hz : 0 ≤ z) (b : ℝ) :
    ∫ t, (Set.Iio z).indicator (fun t => t - b) t ∂E.law =
      E.F z * (E.condMeanBelow z - b) := by
  rw [integral_indicator measurableSet_Iio, E.setIntegral_law_Iio _ hz]
  have h1 : ∀ t, (t - b) * E.f t = t * E.f t - b * E.f t := fun t => by ring
  simp only [h1]
  rw [intervalIntegral.integral_sub (E.intervalIntegrable_id_mul_f 0 z)
    ((E.f_int.intervalIntegrable).const_mul b), intervalIntegral.integral_const_mul,
    ← E.F_eq_integral]
  rcases hz.eq_or_lt with h | h
  · rw [← h, E.F_zero]; simp
  · rw [mul_sub, E.F_mul_condMeanBelow h]; ring

/-- Winning at the bid `b` and reselling the object at the rival's value is not profitable. -/
theorem symmetric_win_nonpos (hw : E.ω = (w : EReal)) (hw0 : 0 ≤ w) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t, pairWin 0 b (E.condMeanBelow t) * (t - b) ∂E.law ≤ 0 := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  set z := poolBot E.condMeanBelow w b with hz
  have hzI : z ∈ Set.Icc 0 w := poolBot_mem hw0 b
  have hbdd : BddAbove {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ E.condMeanBelow t < b)} :=
    ⟨w, fun _ ht => ht.1.2⟩
  have hbelow : ∀ t, 0 < t → t < z → E.condMeanBelow t < b := fun t ht0 htz => by
    have hne : {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ E.condMeanBelow t < b)}.Nonempty :=
      ⟨0, ⟨le_rfl, hw0⟩, Or.inl rfl⟩
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup hne htz
    rcases hu.2 with h | h
    · linarith
    · exact (condMean_monotone E htu.le).trans_lt h
  have habove : ∀ t, z < t → t ≤ w → b < E.condMeanBelow t := fun t hzt htw => by
    obtain ⟨u, hu1, hu2⟩ := exists_between hzt
    have huI : u ∈ Set.Icc 0 w := ⟨hzI.1.trans hu1.le, hu2.le.trans htw⟩
    refine lt_of_le_of_lt ?_ (hs huI ⟨huI.1.trans hu2.le, htw⟩ hu2)
    by_contra! hn
    exact absurd (le_csSup hbdd ⟨huI, Or.inr hn⟩) (not_le.2 hu1)
  have h1 : ∫ t, pairWin 0 b (E.condMeanBelow t) * (t - b) ∂E.law =
      ∫ t, (Set.Iio z).indicator (fun t => t - b) t ∂E.law := by
    refine integral_congr_ae ?_
    filter_upwards [ae_Ioo_of_width hw, ae_ne_point E z] with t ht htz
    rcases lt_or_gt_of_ne htz with h2 | h2
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio z from h2),
        pairWin_of_gt hb (hbelow t ht.1 h2), one_mul]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iio z from not_lt.2 h2.le),
        pairWin_of_lt (habove t h2 ht.2.le), zero_mul]
  rw [h1, integral_win_below E hzI.1]
  refine mul_nonpos_of_nonneg_of_nonpos (E.F_nonneg z) (sub_nonpos.2 ?_)
  rcases hzI.1.eq_or_lt with h2 | h2
  · rw [← h2, condMean_of_nonpos E le_rfl]; exact hb
  · refine le_of_tendsto ((condMean_continuous E).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio z))) ?_
    filter_upwards [Ioo_mem_nhdsLT h2] with t ht using (hbelow t ht.1 ht.2).le

/-- At the equilibrium bid the expected profit from winning and reselling is zero. -/
theorem symmetric_win_self (hw : E.ω = (w : EReal)) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    ∫ t, pairWin 0 (E.condMeanBelow x) (E.condMeanBelow t) * (t - E.condMeanBelow x) ∂E.law =
      0 := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  have h1 : ∫ t, pairWin 0 (E.condMeanBelow x) (E.condMeanBelow t) *
      (t - E.condMeanBelow x) ∂E.law =
      ∫ t, (Set.Iio x).indicator (fun t => t - E.condMeanBelow x) t ∂E.law := by
    refine integral_congr_ae ?_
    filter_upwards [ae_Ioo_of_width hw, ae_ne_point E x] with t ht htx
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    rcases lt_or_gt_of_ne htx with h2 | h2
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h2),
        pairWin_of_gt (condMean_nonneg E x) (hs htI hx h2), one_mul]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h2.le),
        pairWin_of_lt (hs hx htI h2), zero_mul]
  rw [h1, integral_win_below E hx.1, sub_self, mul_zero]

/-- At most one of the bidders wins. -/
theorem pairWin_add_le (b : ℝ) {c : ℝ} (hc : 0 ≤ c) : pairWin 0 b c + pairWin 0 c b ≤ 1 := by
  rcases lt_or_ge b 0 with h | h
  · rw [pairWin_of_lt_reserve h, zero_add]; exact pairWin_le_one _ _ _
  · exact (pairWin_add h hc).le

/-- **Comparing payoffs in the symmetric case.** A bidder with value `x` gets at most what he would
get by buying the object at the rival's value `t` if `x > t`, plus the profit `t - b` from winning
the object and reselling it at the price `t`; and his equilibrium payoff attains this bound. -/
theorem symmetric_optimal (hw : E.ω = (w : EReal)) (hw0 : 0 ≤ w) {x : ℝ} (hx : x ∈ Set.Icc 0 w)
    {b : ℝ} {g h : ℝ → ℝ} (hg : Integrable g E.law)
    (hgle : ∀ᵐ t ∂E.law, g t ≤ max (x - t) 0 + pairWin 0 b (E.condMeanBelow t) * (t - b))
    (hh : ∀ᵐ t ∂E.law, h t = max (x - t) 0 +
      pairWin 0 (E.condMeanBelow x) (E.condMeanBelow t) * (t - E.condMeanBelow x)) :
    ∫ t, g t ∂E.law ≤ ∫ t, h t ∂E.law := by
  have := E.isProbabilityMeasure_law
  have hid : Integrable (fun t : ℝ => t) E.law :=
    E.integrable_id_of_finite (by rw [hw]; exact EReal.coe_lt_top w)
  have hm : Measurable E.condMeanBelow := (condMean_continuous E).measurable
  have h1 : Integrable (fun t => max (x - t) 0) E.law :=
    ((integrable_const x).sub hid).sup (integrable_const 0)
  have h2 : ∀ b, Integrable (fun t => pairWin 0 b (E.condMeanBelow t) * (t - b)) E.law :=
    fun b => (hid.sub (integrable_const b)).bdd_mul
      ((measurable_pairWin 0).comp (measurable_const.prodMk hm)).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pairWin_nonneg _ _ _)]
        exact pairWin_le_one _ _ _)
  rw [integral_congr_ae hh, integral_add h1 (h2 _), symmetric_win_self hw hx]
  refine (integral_mono_ae hg (h1.add (h2 b)) hgle).trans ?_
  have e1 := integral_add h1 (h2 b)
  simp only [Pi.add_apply]
  rw [e1]
  refine add_le_add_right ?_ _
  rcases lt_or_ge b 0 with hb | hb
  · simp [pairWin_of_lt_reserve hb]
  · exact symmetric_win_nonpos hw hw0 hb

theorem symmetric_width_pos (hw : E.ω = (w : EReal)) : 0 < w := by
  have := E.ω_pos; rw [hw] at this; exact_mod_cast this

/-- **The symmetric equilibrium with resale, offers by the winner.** -/
theorem sellerRevealing_isEq (hw : E.ω = (w : EReal)) :
    (sellerRevealing (symmetricBids E) w).IsAdmissible w ∧
      IsSellerOfferEq (fun _ => E) w (sellerRevealing (symmetricBids E) w) := by
  have hw0 := (symmetric_width_pos hw).le
  have hadm := sellerRevealing_admissible (β := symmetricBids E) hw0
    (fun _ => (condMean_continuous E).measurable) fun _ x _ => condMean_nonneg E x
  refine ⟨hadm, sellerRevealing_rational _ _, fun i j hij x hx b q hq hqw => ?_⟩
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  refine symmetric_optimal hw hw0 hx (b := b) (sellerIntegrand_integrable hadm E i j hx b hq hqw)
    ?_ ?_
  · filter_upwards [ae_Ioo_of_width hw] with t ht
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    have h1 := pairWin_add_le b (condMean_nonneg E t)
    have h2 := pairWin_nonneg 0 b (E.condMeanBelow t)
    have h3 := pairWin_nonneg 0 (E.condMeanBelow t) b
    have h4 := le_max_left (x - t) 0
    have h5 := le_max_right (x - t) 0
    simp only [sellerIntegrand, sellerRevealing, symmetricBids, clampValue_eq htI]
    set p := max t (poolBot E.condMeanBelow w b) with hp
    have h6 : t ≤ p := le_max_left _ _
    have h7 : (if p ≤ x then (1 : ℝ) else 0) * (x - p) ≤ max (x - t) 0 := by
      split_ifs <;> linarith
    have h8 : (if q (E.condMeanBelow t) ≤ t then (1 : ℝ) else 0) * q (E.condMeanBelow t) +
        (1 - if q (E.condMeanBelow t) ≤ t then (1 : ℝ) else 0) * x - b ≤
          max (x - t) 0 + (t - b) := by
      split_ifs <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left h7 h3, mul_le_mul_of_nonneg_left h8 h2,
      mul_le_mul_of_nonneg_right h1 h5]
  · filter_upwards [ae_Ioo_of_width hw, ae_ne_point E x] with t ht htx
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    simp only [sellerIntegrand, sellerRevealing, symmetricBids, clampValue_eq htI,
      clampValue_eq hx, poolBot_eq hs htI, poolBot_eq hs hx]
    rcases lt_or_gt_of_ne htx with h2 | h2
    · rw [pairWin_of_gt (condMean_nonneg E x) (hs htI hx h2), pairWin_of_lt (hs htI hx h2),
        max_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_left (sub_pos.2 h2).le]
      ring
    · rw [pairWin_of_gt (condMean_nonneg E t) (hs hx htI h2), pairWin_of_lt (hs hx htI h2),
        max_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_right (sub_neg.2 h2).le]
      ring

/-- **The symmetric equilibrium with resale, offers by the loser.** -/
theorem buyerRevealing_isEq (hw : E.ω = (w : EReal)) :
    (buyerRevealing (symmetricBids E) w).IsAdmissible w ∧
      IsBuyerOfferEq (fun _ => E) w (buyerRevealing (symmetricBids E) w) := by
  have hw0 := (symmetric_width_pos hw).le
  have hadm := buyerRevealing_admissible (β := symmetricBids E) hw0
    (fun _ => (condMean_continuous E).measurable) fun _ x _ => condMean_nonneg E x
  refine ⟨hadm, buyerRevealing_rational _ _, fun i j hij x hx b q hq hqw => ?_⟩
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  refine symmetric_optimal hw hw0 hx (b := b) (buyerIntegrand_integrable hadm E i j hx b hq hqw)
    ?_ ?_
  · filter_upwards [ae_Ioo_of_width hw] with t ht
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    have h1 := pairWin_add_le b (condMean_nonneg E t)
    have h2 := pairWin_nonneg 0 b (E.condMeanBelow t)
    have h3 := pairWin_nonneg 0 (E.condMeanBelow t) b
    have h4 := le_max_left (x - t) 0
    have h5 := le_max_right (x - t) 0
    simp only [buyerIntegrand, buyerRevealing, symmetricBids, clampValue_eq htI]
    set p := min t (poolBot E.condMeanBelow w b) with hp
    have h6 : p ≤ t := min_le_left _ _
    have h7 : (if t ≤ q (E.condMeanBelow t) then (1 : ℝ) else 0) * (x - q (E.condMeanBelow t)) ≤
        max (x - t) 0 := by
      split_ifs <;> linarith
    have h8 : (if x ≤ p then (1 : ℝ) else 0) * p + (1 - if x ≤ p then (1 : ℝ) else 0) * x - b ≤
        max (x - t) 0 + (t - b) := by
      split_ifs <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left h7 h3, mul_le_mul_of_nonneg_left h8 h2,
      mul_le_mul_of_nonneg_right h1 h5]
  · filter_upwards [ae_Ioo_of_width hw, ae_ne_point E x] with t ht htx
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    simp only [buyerIntegrand, buyerRevealing, symmetricBids, clampValue_eq htI,
      clampValue_eq hx, poolBot_eq hs htI, poolBot_eq hs hx]
    rcases lt_or_gt_of_ne htx with h2 | h2
    · rw [pairWin_of_gt (condMean_nonneg E x) (hs htI hx h2), pairWin_of_lt (hs htI hx h2),
        min_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_left (sub_pos.2 h2).le]
      ring
    · rw [pairWin_of_gt (condMean_nonneg E t) (hs hx htI h2), pairWin_of_lt (hs hx htI h2),
        min_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_right (sub_neg.2 h2).le]
      ring

theorem ae_pi_mem (hw : E.ω = (w : EReal)) :
    ∀ᵐ x ∂(@Measure.pi (Fin 2) (fun _ => ℝ) _ _ fun _ => E.law), ∀ i, x i ∈ Set.Icc 0 w := by
  have hlaw := E.isProbabilityMeasure_law
  refine ae_all_iff.2 fun i => ?_
  have h1 := (measurePreserving_eval (fun _ : Fin 2 => E.law) i).quasiMeasurePreserving.ae
    (ae_Ioo_of_width hw)
  filter_upwards [h1] with x hx using ⟨hx.1.le, hx.2.le⟩

/-- The symmetric equilibrium with offers by the winner is efficient. -/
theorem sellerRevealing_efficient (hw : E.ω = (w : EReal)) :
    IsResaleEfficient (fun _ => E) (sellerRevealing (symmetricBids E) w)
      (sellerOwner (sellerRevealing (symmetricBids E) w)) := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  filter_upwards [ae_pi_mem hw] with x hx
  refine ⟨⟨0, condMean_nonneg E _⟩, fun i j _ hpos => ?_⟩
  by_contra! hn
  simp only [sellerOwner, sellerRevealing, symmetricBids, clampValue_eq (hx i),
    clampValue_eq (hx j), poolBot_eq hs (hx i), poolBot_eq hs (hx j)] at hpos
  rw [pairWin_of_lt (hs (hx i) (hx j) hn), max_eq_left hn.le, ite_eq_right (not_le.2 hn)] at hpos
  simp at hpos

/-- The symmetric equilibrium with offers by the loser is efficient. -/
theorem buyerRevealing_efficient (hw : E.ω = (w : EReal)) :
    IsResaleEfficient (fun _ => E) (buyerRevealing (symmetricBids E) w)
      (buyerOwner (buyerRevealing (symmetricBids E) w)) := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  filter_upwards [ae_pi_mem hw] with x hx
  refine ⟨⟨0, condMean_nonneg E _⟩, fun i j _ hpos => ?_⟩
  by_contra! hn
  simp only [buyerOwner, buyerRevealing, symmetricBids, clampValue_eq (hx i),
    clampValue_eq (hx j), poolBot_eq hs (hx i), poolBot_eq hs (hx j)] at hpos
  rw [pairWin_of_lt (hs (hx i) (hx j) hn), min_eq_left hn.le, ite_eq_right (not_le.2 hn)] at hpos
  simp at hpos

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perfect Bayesian equilibria of the auction with resale

Krishna, *Auction Theory*, §4.4 (pp. 54-57), works with the sequential structure of the game: after
the bids are announced, the bidder who makes the offer updates his belief about the rival's value
and chooses a price that maximizes his expected profit. `IsSellerOfferPBE` and `IsBuyerOfferPBE`
state this: there are beliefs given by Bayes' rule (`IsOfferPosterior`), offers are optimal after
all bids, including unexpected ones, and bids are optimal given the later offers.

`IsSellerOfferPBE.isEq` and `IsBuyerOfferPBE.isEq` show that such an equilibrium is an equilibrium
in the weaker sense of `KrishnaExtensions.ResaleModel`, so that the impossibility result of that
notion applies to it. The symmetric equilibria of `KrishnaExtensions.ResaleRevealing` are perfect
Bayesian.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
open ProbabilityTheory

/-- `K c` is a conditional law of the rival's value given that he bids `c`. After bids of
probability zero it is arbitrary. -/
def IsOfferPosterior (E : ValueDist) (b : ℝ → ℝ) (K : Kernel ℝ ℝ) : Prop :=
  IsMarkovKernel K ∧ E.law.map (fun t => (b t, t)) = (E.law.map b) ⊗ₘ K

/-- Beliefs given by Bayes' rule exist for every bidding strategy. -/
theorem exists_offerPosterior (E : ValueDist) {b : ℝ → ℝ} (hb : Measurable b) :
    ∃ K, IsOfferPosterior E b K := by
  have := E.isProbabilityMeasure_law
  exact ⟨condDistrib id b E.law, inferInstance,
    (compProd_map_condDistrib (X := b) (Y := id) hb.aemeasurable aemeasurable_id).symm⟩

/-- A perfect Bayesian equilibrium when the winner makes the offer. -/
def IsSellerOfferPBE (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) : Prop :=
  s.BuyerRational ∧
    (∀ i j, j ≠ i → ∃ K, IsOfferPosterior (D j) (s.bid j) K ∧ ∀ x ∈ Set.Icc 0 w, ∀ b c,
      ∀ p ∈ Set.Icc 0 w, ∫ t, (s.accept j t c b p * p + (1 - s.accept j t c b p) * x) ∂(K c) ≤
        ∫ t, (s.accept j t c b (s.offer i x b c) * s.offer i x b c +
          (1 - s.accept j t c b (s.offer i x b c)) * x) ∂(K c)) ∧
    ∀ i j, j ≠ i → ∀ x ∈ Set.Icc 0 w, ∀ b, sellerPayoff (D j) s i j x b (s.offer i x b) ≤
      sellerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- A perfect Bayesian equilibrium when the loser makes the offer. -/
def IsBuyerOfferPBE (D : Fin 2 → ValueDist) (w : ℝ) (s : ResaleProfile) : Prop :=
  s.OwnerRational ∧
    (∀ i j, j ≠ i → ∃ K, IsOfferPosterior (D j) (s.bid j) K ∧ ∀ x ∈ Set.Icc 0 w, ∀ b c,
      ∀ p ∈ Set.Icc 0 w, ∫ t, (s.accept j t c b p * (x - p)) ∂(K c) ≤
        ∫ t, (s.accept j t c b (s.offer i x b c) * (x - s.offer i x b c)) ∂(K c)) ∧
    ∀ i j, j ≠ i → ∀ x ∈ Set.Icc 0 w, ∀ b, buyerPayoff (D j) s i j x b (s.offer i x b) ≤
      buyerPayoff (D j) s i j x (s.bid i x) (s.offer i x (s.bid i x))

/-- Expectations over the rival's value, computed by conditioning on his bid. -/
theorem integral_offerPosterior {E : ValueDist} {b : ℝ → ℝ} (hb : Measurable b)
    {K : Kernel ℝ ℝ} (hK : IsOfferPosterior E b K) {H : ℝ × ℝ → ℝ} (hH : Measurable H) {C : ℝ}
    (hC : ∀ z, |H z| ≤ C) :
    ∫ t, H (b t, t) ∂E.law = ∫ c, ∫ t, H (c, t) ∂(K c) ∂(E.law.map b) ∧
      Integrable (fun c => ∫ t, H (c, t) ∂(K c)) (E.law.map b) := by
  have := E.isProbabilityMeasure_law
  have := hK.1
  have hint : Integrable H ((E.law.map b) ⊗ₘ K) :=
    Integrable.of_bound hH.aestronglyMeasurable C (Eventually.of_forall hC)
  refine ⟨?_, Integrable.of_bound
    hH.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable C
    (Eventually.of_forall fun c => ?_)⟩
  · have hm : AEMeasurable (fun t => (b t, t)) E.law := (hb.prodMk measurable_id).aemeasurable
    rw [← Measure.integral_compProd hint, ← hK.2, integral_map hm hH.aestronglyMeasurable]
  · have h1 := norm_integral_le_of_norm_le_const (μ := K c) (f := fun t => H (c, t)) (C := C)
      (Eventually.of_forall fun t => hC (c, t))
    simpa using h1

variable {D : Fin 2 → ValueDist} {w : ℝ} {s : ResaleProfile}

/-- Offers that are optimal after every bid form an optimal plan, for the part `u(c) r(p, c, t)` of
the payoff that depends on the price. -/
theorem plan_le_of_posterior {E : ValueDist} {b : ℝ → ℝ} (hb : Measurable b)
    {K : Kernel ℝ ℝ} (hK : IsOfferPosterior E b K) {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ c, u c ∈ Set.Icc (0 : ℝ) 1) {r r' : ℝ × ℝ → ℝ} (hr : Measurable r)
    (hr' : Measurable r') {C : ℝ} (hC : ∀ z, |r z| ≤ C) (hC' : ∀ z, |r' z| ≤ C)
    (hle : ∀ c, ∫ t, r (c, t) ∂(K c) ≤ ∫ t, r' (c, t) ∂(K c)) :
    ∫ t, u (b t) * r (b t, t) ∂E.law ≤ ∫ t, u (b t) * r' (b t, t) ∂E.law := by
  have hbd : ∀ v : ℝ × ℝ → ℝ, (∀ z, |v z| ≤ C) → ∀ z : ℝ × ℝ, |u z.1 * v z| ≤ C := by
    intro v hv z
    rw [abs_mul, abs_of_nonneg (hu0 z.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu0 z.1).2).trans (hv z)
  obtain ⟨h1, h2⟩ := integral_offerPosterior hb hK (H := fun z => u z.1 * r z)
    ((hu.comp measurable_fst).mul hr) (hbd r hC)
  obtain ⟨h3, h4⟩ := integral_offerPosterior hb hK (H := fun z => u z.1 * r' z)
    ((hu.comp measurable_fst).mul hr') (hbd r' hC')
  rw [h1, h3]
  refine integral_mono h2 h4 fun c => ?_
  simp only [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hle c) (hu0 c).1

/-- **Perfect Bayesian equilibria are equilibria**, when the winner makes the offer. -/
theorem IsSellerOfferPBE.isEq (hs : s.IsAdmissible w) (h : IsSellerOfferPBE D w s) :
    IsSellerOfferEq D w s := by
  refine ⟨h.1, fun i j hij x hx b q hq hqw => le_trans ?_ (h.2.2 i j hij x hx b)⟩
  obtain ⟨K, hK, hopt⟩ := h.2.1 i j hij
  have hoff := offer_plan_measurable hs i x b
  have hbound : ∀ a p : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc 0 w →
      |a * p + (1 - a) * x| ≤ w := fun a p ha hp => by
    rw [abs_of_nonneg (add_nonneg (mul_nonneg ha.1 hp.1)
      (mul_nonneg (sub_nonneg.2 ha.2) hx.1))]
    nlinarith [mul_le_mul_of_nonneg_left hp.2 ha.1,
      mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 ha.2)]
  have hmeas : ∀ q : ℝ → ℝ, Measurable q → Measurable fun z : ℝ × ℝ =>
      s.accept j z.2 z.1 b (q z.1) * q z.1 + (1 - s.accept j z.2 z.1 b (q z.1)) * x := by
    intro q hq
    have h1 : Measurable fun z : ℝ × ℝ => s.accept j z.2 z.1 b (q z.1) :=
      (hs.accept_meas j).comp (measurable_snd.prodMk (measurable_fst.prodMk
        (measurable_const.prodMk (hq.comp measurable_fst))))
    exact (h1.mul (hq.comp measurable_fst)).add ((measurable_const.sub h1).mul measurable_const)
  have h1 := plan_le_of_posterior (hs.bid_meas j) hK (u := fun c => pairWin 0 b c)
    ((measurable_pairWin 0).comp (measurable_const.prodMk measurable_id))
    (fun c => ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩) (hmeas q hq) (hmeas _ hoff)
    (fun z => hbound _ _ (hs.accept_mem _ _ _ _ _) (hqw _))
    (fun z => hbound _ _ (hs.accept_mem _ _ _ _ _) (hs.offer_mem _ _ _ _))
    fun c => hopt x hx b c (q c) (hqw c)
  have h2 := sellerIntegrand_integrable hs (D j) i j hx b hq hqw
  have h3 := sellerIntegrand_integrable hs (D j) i j hx b hoff fun c => hs.offer_mem i x b c
  have := (D j).isProbabilityMeasure_law
  have hi : ∀ q : ℝ → ℝ, Measurable q → (∀ c, q c ∈ Set.Icc 0 w) →
      Integrable (fun t => pairWin 0 b (s.bid j t) *
        (s.accept j t (s.bid j t) b (q (s.bid j t)) * q (s.bid j t) +
          (1 - s.accept j t (s.bid j t) b (q (s.bid j t))) * x)) (D j).law := fun q hq hqw => by
    refine Integrable.of_bound (C := w) (((measurable_pairWin 0).comp
      (measurable_const.prodMk (hs.bid_meas j))).mul
        ((hmeas q hq).comp ((hs.bid_meas j).prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pairWin_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pairWin_le_one _ _ _)).trans
      (hbound _ _ (hs.accept_mem _ _ _ _ _) (hqw _))
  have h4 := integral_sub h2 (hi q hq hqw)
  have h5 := integral_sub h3 (hi _ hoff fun c => hs.offer_mem i x b c)
  have h6 : ∀ t, sellerIntegrand s i j x b q t - pairWin 0 b (s.bid j t) *
      (s.accept j t (s.bid j t) b (q (s.bid j t)) * q (s.bid j t) +
        (1 - s.accept j t (s.bid j t) b (q (s.bid j t))) * x) =
      sellerIntegrand s i j x b (s.offer i x b) t - pairWin 0 b (s.bid j t) *
      (s.accept j t (s.bid j t) b (s.offer i x b (s.bid j t)) * s.offer i x b (s.bid j t) +
        (1 - s.accept j t (s.bid j t) b (s.offer i x b (s.bid j t))) * x) := fun t => by
    unfold sellerIntegrand; ring
  rw [integral_congr_ae (Eventually.of_forall h6), h5] at h4
  unfold sellerPayoff
  linarith

/-- **Perfect Bayesian equilibria are equilibria**, when the loser makes the offer. -/
theorem IsBuyerOfferPBE.isEq (hs : s.IsAdmissible w) (h : IsBuyerOfferPBE D w s) :
    IsBuyerOfferEq D w s := by
  refine ⟨h.1, fun i j hij x hx b q hq hqw => le_trans ?_ (h.2.2 i j hij x hx b)⟩
  obtain ⟨K, hK, hopt⟩ := h.2.1 i j hij
  have hoff := offer_plan_measurable hs i x b
  have hbound : ∀ a p : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc 0 w →
      |a * (x - p)| ≤ w := fun a p ha hp => by
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans
      (abs_le.2 ⟨by linarith [hx.1, hp.2], by linarith [hx.2, hp.1]⟩)
  have hmeas : ∀ q : ℝ → ℝ, Measurable q → Measurable fun z : ℝ × ℝ =>
      s.accept j z.2 z.1 b (q z.1) * (x - q z.1) := by
    intro q hq
    have h1 : Measurable fun z : ℝ × ℝ => s.accept j z.2 z.1 b (q z.1) :=
      (hs.accept_meas j).comp (measurable_snd.prodMk (measurable_fst.prodMk
        (measurable_const.prodMk (hq.comp measurable_fst))))
    exact h1.mul (measurable_const.sub (hq.comp measurable_fst))
  have h1 := plan_le_of_posterior (hs.bid_meas j) hK (u := fun c => pairWin 0 c b)
    ((measurable_pairWin 0).comp (measurable_id.prodMk measurable_const))
    (fun c => ⟨pairWin_nonneg _ _ _, pairWin_le_one _ _ _⟩) (hmeas q hq) (hmeas _ hoff)
    (fun z => hbound _ _ (hs.accept_mem _ _ _ _ _) (hqw _))
    (fun z => hbound _ _ (hs.accept_mem _ _ _ _ _) (hs.offer_mem _ _ _ _))
    fun c => hopt x hx b c (q c) (hqw c)
  have h2 := buyerIntegrand_integrable hs (D j) i j hx b hq hqw
  have h3 := buyerIntegrand_integrable hs (D j) i j hx b hoff fun c => hs.offer_mem i x b c
  have := (D j).isProbabilityMeasure_law
  have hi : ∀ q : ℝ → ℝ, Measurable q → (∀ c, q c ∈ Set.Icc 0 w) →
      Integrable (fun t => pairWin 0 (s.bid j t) b *
        (s.accept j t (s.bid j t) b (q (s.bid j t)) * (x - q (s.bid j t)))) (D j).law :=
    fun q hq hqw => by
    refine Integrable.of_bound (C := w) (((measurable_pairWin 0).comp
      ((hs.bid_meas j).prodMk measurable_const)).mul
        ((hmeas q hq).comp ((hs.bid_meas j).prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pairWin_nonneg _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pairWin_le_one _ _ _)).trans
      (hbound _ _ (hs.accept_mem _ _ _ _ _) (hqw _))
  have h4 := integral_sub h2 (hi q hq hqw)
  have h5 := integral_sub h3 (hi _ hoff fun c => hs.offer_mem i x b c)
  have h6 : ∀ t, buyerIntegrand s i j x b q t - pairWin 0 (s.bid j t) b *
      (s.accept j t (s.bid j t) b (q (s.bid j t)) * (x - q (s.bid j t))) =
      buyerIntegrand s i j x b (s.offer i x b) t - pairWin 0 (s.bid j t) b *
      (s.accept j t (s.bid j t) b (s.offer i x b (s.bid j t)) *
        (x - s.offer i x b (s.bid j t))) := fun t => by
    unfold buyerIntegrand; ring
  rw [integral_congr_ae (Eventually.of_forall h6), h5] at h4
  unfold buyerPayoff
  linarith

/-! ### The symmetric equilibria are perfect Bayesian -/

/-- With a strictly increasing strategy the belief after the bid `c` is concentrated on the value
that makes this bid. -/
theorem revealing_posterior {E : ValueDist} (hw : E.ω = (w : EReal)) (hw0 : 0 ≤ w) {b : ℝ → ℝ}
    (hb : Measurable b) (hs : StrictMonoOn b (Set.Icc 0 w)) :
    IsOfferPosterior E b (Kernel.deterministic (poolBot b w) (poolBot_mono hw0).measurable) := by
  have := E.isProbabilityMeasure_law
  refine ⟨inferInstance, ?_⟩
  have hm : Measurable fun a => (a, poolBot b w a) :=
    measurable_id.prodMk (poolBot_mono hw0).measurable
  rw [Measure.compProd_deterministic, Measure.map_map hm hb]
  refine Measure.map_congr ?_
  filter_upwards [ae_Ioo_of_width hw] with t ht
  simp [poolBot_eq hs ⟨ht.1.le, ht.2.le⟩]

/-- The symmetric equilibrium with offers by the winner is a perfect Bayesian equilibrium. -/
theorem sellerRevealing_isPBE {E : ValueDist} (hw : E.ω = (w : EReal)) :
    IsSellerOfferPBE (fun _ => E) w (sellerRevealing (symmetricBids E) w) := by
  have hw0 := (symmetric_width_pos hw).le
  obtain ⟨hadm, heq⟩ := sellerRevealing_isEq hw
  refine ⟨heq.1, fun i j hij => ⟨_, revealing_posterior hw hw0 (hadm.bid_meas j)
    (symmetricBids_strictMonoOn hw j), fun x hx b c p hp => ?_⟩, fun i j hij x hx b =>
      heq.2 i j hij x hx b _ (offer_plan_measurable hadm i x b) fun c => hadm.offer_mem i x b c⟩
  simp only [Kernel.deterministic_apply, integral_dirac]
  simp only [sellerRevealing, symmetricBids, clampValue_eq hx]
  set t := poolBot E.condMeanBelow w c
  rcases le_or_gt x t with h | h
  · rw [max_eq_right h]
    simp only [le_refl, ↓reduceIte]
    split_ifs <;> linarith
  · rw [max_eq_left h.le]
    simp only [not_le.2 h, ↓reduceIte]
    split_ifs <;> linarith

/-- The symmetric equilibrium with offers by the loser is a perfect Bayesian equilibrium. -/
theorem buyerRevealing_isPBE {E : ValueDist} (hw : E.ω = (w : EReal)) :
    IsBuyerOfferPBE (fun _ => E) w (buyerRevealing (symmetricBids E) w) := by
  have hw0 := (symmetric_width_pos hw).le
  obtain ⟨hadm, heq⟩ := buyerRevealing_isEq hw
  refine ⟨heq.1, fun i j hij => ⟨_, revealing_posterior hw hw0 (hadm.bid_meas j)
    (symmetricBids_strictMonoOn hw j), fun x hx b c p hp => ?_⟩, fun i j hij x hx b =>
      heq.2 i j hij x hx b _ (offer_plan_measurable hadm i x b) fun c => hadm.offer_mem i x b c⟩
  simp only [Kernel.deterministic_apply, integral_dirac]
  simp only [buyerRevealing, symmetricBids, clampValue_eq hx]
  set t := poolBot E.condMeanBelow w c
  rcases le_or_gt t x with h | h
  · rw [min_eq_right h]
    simp only [le_refl, ↓reduceIte]
    split_ifs <;> linarith
  · rw [min_eq_left h.le]
    simp only [not_le.2 h, ↓reduceIte]
    split_ifs <;> linarith

end Krishna.Extensions

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An asymmetric first-price auction followed by resale is inefficient

Krishna, *Auction Theory*, §4.4, Proposition 4.6 (pp. 54-58).

* `proposition_4_6`, `proposition_4_6_buyer`: if the distributions of the two values on `[0, ω]`
  differ, no equilibrium with nondecreasing bidding strategies is efficient, whether the winner or
  the loser makes the take-it-or-leave-it offer. Strict monotonicity and continuity of the
  strategies are not assumed. It is enough that `F_1 ≠ F_2`; the book's argument uses `E[X_1] ≠
  E[X_2]`.
* `proposition_4_6_iff`, `proposition_4_6_buyer_iff`: an efficient equilibrium of this kind exists
  if and only if `F_1 = F_2`.
* `proposition_4_6_pbe`, `proposition_4_6_buyer_pbe`: the statement for perfect Bayesian equilibria.
* The steps of the book for an efficient equilibrium: the strategies agree at both ends of the
  support (`equation_4_28`), the expected net payment is `∫₀ˣ t f_j(t) dt` (`equation_4_30`), and
  `equation_4_31`; the highest bid would have to be `E[X_1]` and `E[X_2]` (`claim_4_4_a`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {D : Fin 2 → ValueDist} {w : ℝ} {s : ResaleProfile}

/-! ### Proposition 4.6 -/

/-- **Proposition 4.6** (Krishna, p. 54). Let the values of the two bidders have different
distributions on `[0, ω]`. Then no equilibrium, with nondecreasing bidding strategies, of the
first-price auction followed by a take-it-or-leave-it offer of the winner is efficient. -/
theorem proposition_4_6 (hw : ∀ i, (D i).ω = (w : EReal)) (hF : (D 0).F ≠ (D 1).F)
    (hs : s.IsAdmissible w) (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w))
    (h : IsSellerOfferEq D w s) : ¬ IsResaleEfficient D s (sellerOwner s) :=
  fun heff => hF (sellerEq_F_eq hw hs hm h heff)

/-- **Proposition 4.6 if the loser makes the offer** (Krishna, pp. 55 and 57). -/
theorem proposition_4_6_buyer (hw : ∀ i, (D i).ω = (w : EReal)) (hF : (D 0).F ≠ (D 1).F)
    (hs : s.IsAdmissible w) (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w))
    (h : IsBuyerOfferEq D w s) : ¬ IsResaleEfficient D s (buyerOwner s) :=
  fun heff => hF (buyerEq_F_eq hw hs hm h heff)

/-- **Proposition 4.6 for perfect Bayesian equilibria**, offers by the winner. -/
theorem proposition_4_6_pbe (hw : ∀ i, (D i).ω = (w : EReal)) (hF : (D 0).F ≠ (D 1).F)
    (hs : s.IsAdmissible w) (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w))
    (h : IsSellerOfferPBE D w s) : ¬ IsResaleEfficient D s (sellerOwner s) :=
  proposition_4_6 hw hF hs hm (h.isEq hs)

/-- **Proposition 4.6 for perfect Bayesian equilibria**, offers by the loser. -/
theorem proposition_4_6_buyer_pbe (hw : ∀ i, (D i).ω = (w : EReal)) (hF : (D 0).F ≠ (D 1).F)
    (hs : s.IsAdmissible w) (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w))
    (h : IsBuyerOfferPBE D w s) : ¬ IsResaleEfficient D s (buyerOwner s) :=
  proposition_4_6_buyer hw hF hs hm (h.isEq hs)

/-- The equilibrium conditions depend on the distributions only through the laws. -/
theorem resale_law_eq (hF : (D 0).F = (D 1).F) (i : Fin 2) : (D i).law = (D 0).law := by
  rcases eq_or_eq_rival 0 i with h | h
  · rw [h]
  · rw [h, rival_zero]; exact (ValueDist.law_eq_of_F_eq hF).symm

/-- **Efficiency with resale is possible exactly in the symmetric case**, offers by the winner. -/
theorem proposition_4_6_iff (hw : ∀ i, (D i).ω = (w : EReal)) :
    (∃ s : ResaleProfile, s.IsAdmissible w ∧ (∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) ∧
      IsSellerOfferEq D w s ∧ IsResaleEfficient D s (sellerOwner s)) ↔ (D 0).F = (D 1).F := by
  refine ⟨fun ⟨s, hs, hm, h, heff⟩ => sellerEq_F_eq hw hs hm h heff, fun hF => ?_⟩
  obtain ⟨h1, h2⟩ := sellerRevealing_isEq (hw 0)
  have hl := resale_law_eq hF
  refine ⟨_, h1, fun i => (symmetricBids_strictMonoOn (hw 0) i).monotoneOn, ⟨h2.1, ?_⟩, ?_⟩
  · intro i j hij x hx b q hq hqw
    have h3 := h2.2 i j hij x hx b q hq hqw
    unfold sellerPayoff at h3 ⊢
    rwa [hl j]
  · have h3 := sellerRevealing_efficient (hw 0)
    unfold IsResaleEfficient at h3 ⊢
    simpa only [hl] using h3

/-- **Efficiency with resale is possible exactly in the symmetric case**, offers by the loser. -/
theorem proposition_4_6_buyer_iff (hw : ∀ i, (D i).ω = (w : EReal)) :
    (∃ s : ResaleProfile, s.IsAdmissible w ∧ (∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) ∧
      IsBuyerOfferEq D w s ∧ IsResaleEfficient D s (buyerOwner s)) ↔ (D 0).F = (D 1).F := by
  refine ⟨fun ⟨s, hs, hm, h, heff⟩ => buyerEq_F_eq hw hs hm h heff, fun hF => ?_⟩
  obtain ⟨h1, h2⟩ := buyerRevealing_isEq (hw 0)
  have hl := resale_law_eq hF
  refine ⟨_, h1, fun i => (symmetricBids_strictMonoOn (hw 0) i).monotoneOn, ⟨h2.1, ?_⟩, ?_⟩
  · intro i j hij x hx b q hq hqw
    have h3 := h2.2 i j hij x hx b q hq hqw
    unfold buyerPayoff at h3 ⊢
    rwa [hl j]
  · have h3 := buyerRevealing_efficient (hw 0)
    unfold IsResaleEfficient at h3 ⊢
    simpa only [hl] using h3

/-! ### The strategies in an efficient equilibrium -/

theorem condMeanBelow_top {E : ValueDist} (hw : E.ω = (w : EReal)) :
    E.condMeanBelow w = E.mean := by
  have hw0 := symmetric_width_pos hw
  have h1 := E.F_mul_condMeanBelow hw0
  rw [E.F_eq_one (by rw [hw]), one_mul] at h1
  rw [h1, E.mean_eq, hw, openSupport_coe, intervalIntegral.integral_of_le hw0.le,
    integral_Ioc_eq_integral_Ioo]

/-- If a nondecreasing nonnegative strategy equals `E[X_j | X_j < x]` at almost every value, then
this holds at every value below `ω`, and at `ω` the bid is not smaller. -/
theorem bid_eq_condMean {E E' : ValueDist} (hw : E.ω = (w : EReal)) {b : ℝ → ℝ}
    (hm : MonotoneOn b (Set.Icc 0 w)) (h0 : 0 ≤ b 0) {G : Set ℝ} (hG : ∀ᵐ x ∂E.law, x ∈ G)
    (hG0 : ∀ x ∈ G, x ∈ Set.Ioo 0 w)
    (hb : ∀ x ∈ G, E'.F x * b x = x * E'.F x - ∫ t in (0 : ℝ)..x, E'.F t) :
    (∀ x ∈ Set.Ico 0 w, b x = E'.condMeanBelow x) ∧ E'.condMeanBelow w ≤ b w := by
  have hw0 := symmetric_width_pos hw
  have hbG : ∀ x ∈ G, b x = E'.condMeanBelow x := fun x hx => by
    have h1 := (E'.equation_A_2 (hG0 x hx).1).2
    exact mul_left_cancel₀ (E'.F_pos (hG0 x hx).1).ne' ((hb x hx).trans h1.symm)
  have hc := condMean_continuous E'
  have hge : ∀ x ∈ Set.Ioc 0 w, E'.condMeanBelow x ≤ b x := by
    intro x hx
    refine le_of_forall_lt fun m hm' => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually (lt_mem_nhds hm'))
    obtain ⟨y, hy, hy1, hy2⟩ := exists_good hw hG (a := max 0 (x - δ)) (b := x)
      (le_max_left _ _) (max_lt hx.1 (by linarith)) hx.2
    have h1 := (max_lt_iff.1 hy1).2
    refine (hball (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).trans_le ?_
    rw [← hbG y hy]
    exact hm ⟨(hG0 y hy).1.le, (hG0 y hy).2.le⟩ ⟨hx.1.le, hx.2⟩ hy2.le
  refine ⟨fun x hx => le_antisymm ?_ ?_, hge w ⟨hw0, le_rfl⟩⟩
  · refine le_of_forall_gt fun m hm' => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually (gt_mem_nhds hm'))
    obtain ⟨y, hy, hy1, hy2⟩ := exists_good hw hG (a := x) (b := min w (x + δ))
      hx.1 (lt_min hx.2 (by linarith)) (min_le_left _ _)
    have h1 := (lt_min_iff.1 hy2).2
    refine lt_of_le_of_lt ?_
      (hball (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    rw [← hbG y hy]
    exact hm ⟨hx.1, hx.2.le⟩ ⟨(hG0 y hy).1.le, (hG0 y hy).2.le⟩ hy1.le
  · rcases hx.1.eq_or_lt with h | h
    · rw [← h, condMean_of_nonpos E' le_rfl]; exact h0
    · exact hge x ⟨h, hx.2.le⟩

/-- In an efficient equilibrium with offers by the winner every bidder bids `E[X_j | X_j < x]` at
every value `x`. -/
theorem sellerEq_bid_eq (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ x ∈ Set.Icc 0 w, s.bid i x = (D j).condMeanBelow x := by
  have hw0 := symmetric_width_pos (hw i)
  have h0I : (0 : ℝ) ∈ Set.Icc 0 w := ⟨le_rfl, hw0.le⟩
  have hwI : w ∈ Set.Icc 0 w := ⟨hw0.le, le_rfl⟩
  have hlaw := (D j).isProbabilityMeasure_law
  have hall : ∀ i j, j ≠ i → _ := fun i j hij => bid_eq_condMean (hw i) (hm i)
    (hs.bid_nonneg i 0 h0I) (sellerGood_ae hw hs hm h heff hij) (fun x hx => hx.1)
    (sellerEq_bid hw hs hm h heff hij)
  obtain ⟨h1, h2⟩ := hall i j hij
  have h3 := (hall j i hij.symm).1
  have hC : (D i).condMeanBelow = (D j).condMeanBelow := by
    have hF : (D i).F = (D j).F := by
      have := sellerEq_F_eq hw hs hm h heff
      rcases eq_or_eq_rival 0 i with rfl | rfl <;> rcases eq_or_eq_rival 0 j with rfl | rfl
      · rfl
      · rwa [rival_zero]
      · rw [rival_zero]; exact this.symm
      · rfl
    funext x
    rcases le_or_gt x 0 with hx | hx
    · rw [condMean_of_nonpos _ hx, condMean_of_nonpos _ hx]
    · have a1 := ((D i).equation_A_2 hx).2
      rw [hF] at a1
      exact mul_left_cancel₀ ((D j).F_pos hx).ne' (a1.trans ((D j).equation_A_2 hx).2.symm)
  intro x hx
  rcases hx.2.lt_or_eq with hxw | hxw
  · exact h1 x ⟨hx.1, hxw⟩
  subst hxw
  refine le_antisymm ?_ h2
  -- the highest value does not bid more than necessary to win for sure
  by_contra! hn
  obtain ⟨b, hb1, hb2⟩ := exists_between hn
  have hb0 : 0 ≤ b := (condMean_nonneg (D j) x).trans hb1.le
  have hrival : ∀ t ∈ Set.Ioo 0 x, s.bid j t < b := fun t ht => by
    rw [h3 t ⟨ht.1.le, ht.2⟩, hC]
    exact (condMean_monotone (D j) ht.2.le).trans_lt hb1
  obtain ⟨h4, h5⟩ := sellerEq_ge hs h hij hx b (q := fun _ => x) measurable_const fun _ => hx
  have h6 : x - b ≤ sellerProfit D s i j x := by
    refine le_trans ?_ h5
    have := integral_mono_ae (integrable_const (x - b)) h4 (by
      filter_upwards [ae_mem_Ioo_const hw j] with t ht
      rw [pairWin_of_gt hb0 (hrival t ht), pairWin_of_lt (hrival t ht)]
      linarith [le_sellValue x t x])
    simpa using this
  have h7 : sellerProfit D s i j x ≤ x - s.bid i x := by
    have := integral_mono_ae (sellerIntegrand_integrable hs (D j) i j hx (s.bid i x)
      (offer_plan_measurable hs i x (s.bid i x)) fun c => hs.offer_mem _ _ _ _)
      (integrable_const (x - s.bid i x)) (by
      filter_upwards [ae_mem_Ioo_const hw j] with t ht
      have h8 := (hrival t ht).trans hb2
      have h9 := hs.accept_mem j t (s.bid j t) (s.bid i x) (s.offer i x (s.bid i x) (s.bid j t))
      have h10 := hs.offer_mem i x (s.bid i x) (s.bid j t)
      simp only [sellerIntegrand]
      rw [pairWin_of_gt (hb0.trans hb2.le) h8, pairWin_of_lt h8]
      nlinarith [mul_le_mul_of_nonneg_left h10.2 h9.1])
    simpa [sellerProfit, sellerPayoff] using this
  linarith

/-- In an efficient equilibrium with offers by the loser every bidder bids `E[X_j | X_j < x]` at
every value `x`. -/
theorem buyerEq_bid_eq (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ x ∈ Set.Icc 0 w, s.bid i x = (D j).condMeanBelow x := by
  have hw0 := symmetric_width_pos (hw i)
  have h0I : (0 : ℝ) ∈ Set.Icc 0 w := ⟨le_rfl, hw0.le⟩
  have hlaw := (D j).isProbabilityMeasure_law
  have hall : ∀ i j, j ≠ i → _ := fun i j hij => bid_eq_condMean (hw i) (hm i)
    (hs.bid_nonneg i 0 h0I) (buyerGood_ae hw hs hm h heff hij) (fun x hx => hx.1)
    (buyerEq_bid hw hs hm h heff hij)
  obtain ⟨h1, h2⟩ := hall i j hij
  have h3 := (hall j i hij.symm).1
  have hC : (D i).condMeanBelow = (D j).condMeanBelow := by
    have hF : (D i).F = (D j).F := by
      have := buyerEq_F_eq hw hs hm h heff
      rcases eq_or_eq_rival 0 i with rfl | rfl <;> rcases eq_or_eq_rival 0 j with rfl | rfl
      · rfl
      · rwa [rival_zero]
      · rw [rival_zero]; exact this.symm
      · rfl
    funext x
    rcases le_or_gt x 0 with hx | hx
    · rw [condMean_of_nonpos _ hx, condMean_of_nonpos _ hx]
    · have a1 := ((D i).equation_A_2 hx).2
      rw [hF] at a1
      exact mul_left_cancel₀ ((D j).F_pos hx).ne' (a1.trans ((D j).equation_A_2 hx).2.symm)
  intro x hx
  rcases hx.2.lt_or_eq with hxw | hxw
  · exact h1 x ⟨hx.1, hxw⟩
  subst hxw
  refine le_antisymm ?_ h2
  by_contra! hn
  obtain ⟨b, hb1, hb2⟩ := exists_between hn
  have hb0 : 0 ≤ b := (condMean_nonneg (D j) x).trans hb1.le
  have hrival : ∀ t ∈ Set.Ioo 0 x, s.bid j t < b := fun t ht => by
    rw [h3 t ⟨ht.1.le, ht.2⟩, hC]
    exact (condMean_monotone (D j) ht.2.le).trans_lt hb1
  obtain ⟨h4, h5⟩ := buyerEq_ge hs h hij hx b (q := fun _ => x) measurable_const fun _ => hx
  have h6 : x - b ≤ buyerProfit D s i j x := by
    refine le_trans ?_ h5
    have := integral_mono_ae (integrable_const (x - b)) h4 (by
      filter_upwards [ae_mem_Ioo_width hw j] with t ht
      have h8 := owner_gain_ge h.1 i x b (s.bid j t) (s.offer j t (s.bid j t) b) (a := 0)
        ⟨le_rfl, zero_le_one⟩
      rw [pairWin_of_gt hb0 (hrival t ht), pairWin_of_lt (hrival t ht)]
      linarith)
    simpa using this
  have h7 : buyerProfit D s i j x ≤ x - s.bid i x := by
    have := integral_mono_ae (buyerIntegrand_integrable hs (D j) i j hx (s.bid i x)
      (offer_plan_measurable hs i x (s.bid i x)) fun c => hs.offer_mem _ _ _ _)
      (integrable_const (x - s.bid i x)) (by
      filter_upwards [ae_mem_Ioo_width hw j] with t ht
      have h8 := (hrival t ht).trans hb2
      have h9 := hs.accept_mem i x (s.bid i x) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i x))
      have h10 := hs.offer_mem j t (s.bid j t) (s.bid i x)
      simp only [buyerIntegrand]
      rw [pairWin_of_gt (hb0.trans hb2.le) h8, pairWin_of_lt h8]
      nlinarith [mul_le_mul_of_nonneg_left h10.2 h9.1])
    simpa [buyerProfit, buyerPayoff] using this
  linarith

/-- **Equation (4.28)** (Krishna, p. 55), offers by the winner: in an efficient equilibrium
`β_1(0) = β_2(0) = 0` and `β_1(ω) = β_2(ω)`. -/
theorem equation_4_28 (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) :
    s.bid 0 0 = 0 ∧ s.bid 1 0 = 0 ∧ s.bid 0 w = s.bid 1 w := by
  have hw0 := (symmetric_width_pos (hw 0)).le
  have h1 := sellerEq_bid_eq hw hs hm h heff (i := 0) (j := 1) (by decide)
  have h2 := sellerEq_bid_eq hw hs hm h heff (i := 1) (j := 0) (by decide)
  have hF := sellerEq_F_eq hw hs hm h heff
  refine ⟨?_, ?_, ?_⟩
  · rw [h1 0 ⟨le_rfl, hw0⟩, condMean_of_nonpos _ le_rfl]
  · rw [h2 0 ⟨le_rfl, hw0⟩, condMean_of_nonpos _ le_rfl]
  · rw [h1 w ⟨hw0, le_rfl⟩, h2 w ⟨hw0, le_rfl⟩, condMeanBelow_top (hw 1), condMeanBelow_top (hw 0),
      ValueDist.mean, ValueDist.mean, ValueDist.law_eq_of_F_eq hF]

/-- **Equation (4.28) if the loser makes the offer.** -/
theorem equation_4_28_buyer (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) :
    s.bid 0 0 = 0 ∧ s.bid 1 0 = 0 ∧ s.bid 0 w = s.bid 1 w := by
  have hw0 := (symmetric_width_pos (hw 0)).le
  have h1 := buyerEq_bid_eq hw hs hm h heff (i := 0) (j := 1) (by decide)
  have h2 := buyerEq_bid_eq hw hs hm h heff (i := 1) (j := 0) (by decide)
  have hF := buyerEq_F_eq hw hs hm h heff
  refine ⟨?_, ?_, ?_⟩
  · rw [h1 0 ⟨le_rfl, hw0⟩, condMean_of_nonpos _ le_rfl]
  · rw [h2 0 ⟨le_rfl, hw0⟩, condMean_of_nonpos _ le_rfl]
  · rw [h1 w ⟨hw0, le_rfl⟩, h2 w ⟨hw0, le_rfl⟩, condMeanBelow_top (hw 1), condMeanBelow_top (hw 0),
      ValueDist.mean, ValueDist.mean, ValueDist.law_eq_of_F_eq hF]

/-- **p. 57** (Krishna): in an efficient equilibrium the highest bid of each bidder is the expected
value of his rival. Since the highest bids agree by (4.28), this is impossible if
`E[X_1] ≠ E[X_2]`. -/
theorem claim_4_4_a (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) :
    (IsSellerOfferEq D w s → IsResaleEfficient D s (sellerOwner s) →
      s.bid 0 w = (D 1).mean ∧ s.bid 1 w = (D 0).mean) ∧
    (IsBuyerOfferEq D w s → IsResaleEfficient D s (buyerOwner s) →
      s.bid 0 w = (D 1).mean ∧ s.bid 1 w = (D 0).mean) := by
  have hwI : w ∈ Set.Icc 0 w := ⟨(symmetric_width_pos (hw 0)).le, le_rfl⟩
  constructor
  · intro h heff
    rw [sellerEq_bid_eq hw hs hm h heff (i := 0) (j := 1) (by decide) w hwI,
      sellerEq_bid_eq hw hs hm h heff (i := 1) (j := 0) (by decide) w hwI,
      condMeanBelow_top (hw 1), condMeanBelow_top (hw 0)]
    exact ⟨rfl, rfl⟩
  · intro h heff
    rw [buyerEq_bid_eq hw hs hm h heff (i := 0) (j := 1) (by decide) w hwI,
      buyerEq_bid_eq hw hs hm h heff (i := 1) (j := 0) (by decide) w hwI,
      condMeanBelow_top (hw 1), condMeanBelow_top (hw 0)]
    exact ⟨rfl, rfl⟩

/-- **Equation (4.30)** (Krishna, p. 56), offers by the winner: in an efficient equilibrium the
expected net payment of bidder `i` is `∫₀ˣ t f_j(t) dt`, for almost every value `x`. -/
theorem equation_4_30 (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ᵐ x ∂(D i).law, sellerPayment (D j) s i j x = ∫ t in (0 : ℝ)..x, t * (D j).f t := by
  filter_upwards [sellerGood_ae hw hs hm h heff hij] with x hx
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have h1 := sellerIntegrand_integrable hs (D j) i j hxI (s.bid i x)
    (offer_plan_measurable hs i x (s.bid i x)) fun c => hs.offer_mem _ _ _ _
  obtain ⟨h2, h3⟩ := law_real_indicator (D j) (A := Set.Iio x) measurableSet_Iio x
  have h4 : sellerPayment (D j) s i j x = ∫ t, ((Set.Iio x).indicator (fun _ => x) t -
      sellerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t) ∂(D j).law := by
    refine integral_congr_ae ?_
    filter_upwards [sellerGood_split hs hx, ae_ne_point (D j) x, ae_mem_Ioo_const hw j]
      with t ht htx htI
    have hsum := pairWin_add (hs.bid_nonneg i x hxI) (hs.bid_nonneg j t ⟨htI.1.le, htI.2.le⟩)
    rw [sellerIntegrand_eq]
    unfold sellerOwner
    rcases lt_or_gt_of_ne htx with h6 | h6
    · obtain ⟨k1, k2⟩ := ht.1 h6
      rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h6)]
      linear_combination x * hsum - x * k1 - x * k2
    · obtain ⟨k1, k2⟩ := ht.2 h6
      rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h6.le)]
      linear_combination x * k1 + x * k2
  have h5 := sellerEq_profit hw hs hm h heff hij hx
  unfold sellerProfit sellerPayoff at h5
  rw [h4, integral_sub h2 h1, h3, h5, (D j).law_real_Iio, (D j).integral_id_mul_f hxI.1,
    ← sellerEq_bid hw hs hm h heff hij x hx]
  ring

/-- **Equation (4.30) if the loser makes the offer.** -/
theorem equation_4_30_buyer (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) :
    ∀ᵐ x ∂(D i).law, buyerPayment (D j) s i j x = ∫ t in (0 : ℝ)..x, t * (D j).f t := by
  filter_upwards [buyerGood_ae hw hs hm h heff hij] with x hx
  have hxI : x ∈ Set.Icc 0 w := ⟨hx.1.1.le, hx.1.2.le⟩
  have h1 := buyerIntegrand_integrable hs (D j) i j hxI (s.bid i x)
    (offer_plan_measurable hs i x (s.bid i x)) fun c => hs.offer_mem _ _ _ _
  obtain ⟨h2, h3⟩ := integral_law_indicator (D j) (A := Set.Iio x) measurableSet_Iio x
  have h4 : buyerPayment (D j) s i j x = ∫ t, ((Set.Iio x).indicator (fun _ => x) t -
      buyerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t) ∂(D j).law := by
    refine integral_congr_ae ?_
    filter_upwards [buyerGood_split hs hx, ae_ne_point (D j) x, ae_mem_Ioo_width hw j]
      with t ht htx htI
    have hsum := pairWin_add (hs.bid_nonneg i x hxI) (hs.bid_nonneg j t ⟨htI.1.le, htI.2.le⟩)
    rw [buyerIntegrand_eq]
    unfold buyerOwner
    rcases lt_or_gt_of_ne htx with h6 | h6
    · obtain ⟨k1, k2⟩ := ht.1 h6
      rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h6)]
      linear_combination x * hsum - x * k1 - x * k2
    · obtain ⟨k1, k2⟩ := ht.2 h6
      rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h6.le)]
      linear_combination x * k1 + x * k2
  have h5 := buyerEq_profit hw hs hm h heff hij hx
  unfold buyerProfit buyerPayoff at h5
  rw [h4, integral_sub h2 h1, h3, h5, (D j).law_real_Iio, (D j).integral_id_mul_f hxI.1,
    ← buyerEq_bid hw hs hm h heff hij x hx]
  ring

/-- Two bidders who both bid `E[X | X < x]` for the same distribution make the same bid only at the
same value. -/
theorem same_bid_same_value (hw : ∀ i, (D i).ω = (w : EReal)) (hF : (D 0).F = (D 1).F)
    {i j : Fin 2} {b b' : ℝ → ℝ} (hb : ∀ x ∈ Set.Icc 0 w, b x = (D j).condMeanBelow x)
    (hb' : ∀ x ∈ Set.Icc 0 w, b' x = (D i).condMeanBelow x) {x y : ℝ} (hx : x ∈ Set.Icc 0 w)
    (hy : y ∈ Set.Icc 0 w) (hxy : b' y = b x) : y = x ∧
      (D j).F x * b x = ∫ t in (0 : ℝ)..x, t * (D j).f t := by
  have hlaw : (D i).law = (D j).law := (resale_law_eq hF i).trans (resale_law_eq hF j).symm
  have hC : (D i).condMeanBelow y = (D j).condMeanBelow y := by
    rcases le_or_gt y 0 with h | h
    · rw [condMean_of_nonpos _ h, condMean_of_nonpos _ h]
    · rw [(D i).condMeanBelow_eq_cond h.le, (D j).condMeanBelow_eq_cond h.le, hlaw]
  have hs : StrictMonoOn (D j).condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn (hw j) 0
  rw [hb' y hy, hb x hx, hC] at hxy
  refine ⟨hs.injOn hy hx hxy, ?_⟩
  rw [hb x hx]
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, (D j).F_zero]; simp
  · exact (D j).F_mul_condMeanBelow h

/-- **Equation (4.31)** (Krishna, p. 56), offers by the winner. In an efficient equilibrium, with
`y = φ_j(β_i(x))`, the net payment (4.29) equals the payment in an efficient second-price auction.
In fact the necessary conditions for both bidders force `y = x`. -/
theorem equation_4_31 (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsSellerOfferEq D w s)
    (heff : IsResaleEfficient D s (sellerOwner s)) {i j : Fin 2} (hij : j ≠ i) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 w) (hy : y ∈ Set.Icc 0 w) (hxy : s.bid j y = s.bid i x) :
    y = x ∧ (D j).F y * s.bid i x - ∫ t in x..y, max x t * (D j).f t =
      ∫ t in (0 : ℝ)..x, t * (D j).f t := by
  obtain ⟨rfl, h2⟩ := same_bid_same_value hw (sellerEq_F_eq hw hs hm h heff)
    (sellerEq_bid_eq hw hs hm h heff hij) (sellerEq_bid_eq hw hs hm h heff hij.symm) hx hy hxy
  exact ⟨rfl, by rw [intervalIntegral.integral_same, sub_zero, h2]⟩

/-- **Equation (4.31) if the loser makes the offer**, with `min` in place of `max` (Krishna,
p. 57). -/
theorem equation_4_31_buyer (hw : ∀ i, (D i).ω = (w : EReal)) (hs : s.IsAdmissible w)
    (hm : ∀ i, MonotoneOn (s.bid i) (Set.Icc 0 w)) (h : IsBuyerOfferEq D w s)
    (heff : IsResaleEfficient D s (buyerOwner s)) {i j : Fin 2} (hij : j ≠ i) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 w) (hy : y ∈ Set.Icc 0 w) (hxy : s.bid j y = s.bid i x) :
    y = x ∧ (D j).F y * s.bid i x - ∫ t in x..y, min x t * (D j).f t =
      ∫ t in (0 : ℝ)..x, t * (D j).f t := by
  obtain ⟨rfl, h2⟩ := same_bid_same_value hw (buyerEq_F_eq hw hs hm h heff)
    (buyerEq_bid_eq hw hs hm h heff hij) (buyerEq_bid_eq hw hs hm h heff hij.symm) hx hy hxy
  exact ⟨rfl, by rw [intervalIntegral.integral_same, sub_zero, h2]⟩

end Krishna.Extensions

set_option linter.style.longLine false
#print axioms Krishna.Extensions.IsUtility
#print axioms Krishna.Extensions.IsUtility.mk
#print axioms Krishna.Extensions.IsUtility.zero
#print axioms Krishna.Extensions.IsUtility.strictMono
#print axioms Krishna.Extensions.IsUtility.concave
#print axioms Krishna.Extensions.IsUtility.cont
#print axioms Krishna.Extensions.IsRiskAverse
#print axioms Krishna.Extensions.IsRiskAverse.mk
#print axioms Krishna.Extensions.IsRiskAverse.isUtility
#print axioms Krishna.Extensions.IsRiskAverse.strictConcave
#print axioms Krishna.Extensions.isUtility_id
#print axioms Krishna.Extensions.isRiskAverse_of_deriv
#print axioms Krishna.Extensions.lossExtension
#print axioms Krishna.Extensions.lossExtension_of_nonneg
#print axioms Krishna.Extensions.lossExtension_of_neg
#print axioms Krishna.Extensions.lossExtension_loss
#print axioms Krishna.Extensions.IsUtility.pos
#print axioms Krishna.Extensions.IsUtility.neg
#print axioms Krishna.Extensions.IsUtility.nonneg
#print axioms Krishna.Extensions.IsUtility.pos_iff
#print axioms Krishna.Extensions.IsUtility.nonneg_iff
#print axioms Krishna.Extensions.aemeasurable_bids_post
#print axioms Krishna.Extensions.interim_eq_integral_prior
#print axioms Krishna.Extensions.utilityGame
#print axioms Krishna.Extensions.interimUtility
#print axioms Krishna.Extensions.measurable_expUtility
#print axioms Krishna.Extensions.interim_eq_interimUtility
#print axioms Krishna.Extensions.utilityGame_id
#print axioms Krishna.Extensions.secondPrice_expUtility
#print axioms Krishna.Extensions.secondPrice_expUtility_self
#print axioms Krishna.Extensions.secondPrice_expUtility_le_self
#print axioms Krishna.Extensions.secondPrice_expUtility_lt_self
#print axioms Krishna.Extensions.secondPriceUtilityGame
#print axioms Krishna.Extensions.claim_4_1_a
#print axioms Krishna.Extensions.claim_4_1_a_real
#print axioms Krishna.Extensions.firstPrice_expUtility
#print axioms Krishna.Extensions.firstPrice_interimUtility
#print axioms Krishna.Extensions.IsUtilityEq
#print axioms Krishna.Extensions.IsUtilityEq.mk
#print axioms Krishna.Extensions.IsUtilityEq.isEq
#print axioms Krishna.Extensions.IsUtilityEq.strictMono
#print axioms Krishna.Extensions.IsUtilityEq.nonneg
#print axioms Krishna.Extensions.utilityGame_interim
#print axioms Krishna.Extensions.equation_4_1
#print axioms Krishna.Extensions.claim_4_1_b
#print axioms Krishna.Extensions.isUtilityEq_of_condition
#print axioms Krishna.Extensions.isUtilityEq_id_iff
#print axioms Krishna.Extensions.isUtilityEq_id
#print axioms Krishna.Extensions.hasDerivAt_of_between
#print axioms Krishna.Extensions.utility_inverse
#print axioms Krishna.Extensions.utility_le_tangent
#print axioms Krishna.Extensions.utility_deriv_anti
#print axioms Krishna.Extensions.utility_deriv_continuousAt
#print axioms Krishna.Extensions.utilityEq_mem_zero
#print axioms Krishna.Extensions.utilityEq_mem_of_le
#print axioms Krishna.Extensions.condition_le_self
#print axioms Krishna.Extensions.condition_lt
#print axioms Krishna.Extensions.utilityEq_le_self
#print axioms Krishna.Extensions.utilityEq_lt
#print axioms Krishna.Extensions.utilityEq_zero
#print axioms Krishna.Extensions.utilityEq_le_self'
#print axioms Krishna.Extensions.claim_4_1_b_top
#print axioms Krishna.Extensions.utilityEq_lower_bound
#print axioms Krishna.Extensions.utilityEq_upper_bound
#print axioms Krishna.Extensions.condition_continuousOn
#print axioms Krishna.Extensions.utilityEq_continuousOn
#print axioms Krishna.Extensions.utilityEq_lower_deriv
#print axioms Krishna.Extensions.equation_4_2
#print axioms Krishna.Extensions.utilityEq_first_order
#print axioms Krishna.Extensions.concave_ratio
#print axioms Krishna.Extensions.claim_4_1_c
#print axioms Krishna.Extensions.utilityEq_upward
#print axioms Krishna.Extensions.utilityEq_le
#print axioms Krishna.Extensions.utilityEq_lt_of_strict
#print axioms Krishna.Extensions.utilityEq_unique
#print axioms Krishna.Extensions.isUtility_comp
#print axioms Krishna.Extensions.problem_4_2
#print axioms Krishna.Extensions.problem_4_2_linear
#print axioms Krishna.Extensions.riskAverse_bid_gt
#print axioms Krishna.Extensions.utility_increment
#print axioms Krishna.Extensions.crossing_up
#print axioms Krishna.Extensions.crossing_down
#print axioms Krishna.Extensions.finite_reports
#print axioms Krishna.Extensions.exists_reports
#print axioms Krishna.Extensions.utilityEq_exists
#print axioms Krishna.Extensions.equation_4_3
#print axioms Krishna.Extensions.hazard_pos
#print axioms Krishna.Extensions.equation_4_4
#print axioms Krishna.Extensions.equation_4_5
#print axioms Krishna.Extensions.equation_4_6
#print axioms Krishna.Extensions.claim_4_1_d
#print axioms Krishna.Extensions.expRevenue_firstPrice_toReal
#print axioms Krishna.Extensions.lintegral_revenue_lt
#print axioms Krishna.Extensions.lintegral_utilityEq_ne_top
#print axioms Krishna.Extensions.problem_4_2_revenue
#print axioms Krishna.Extensions.proposition_4_1_lintegral
#print axioms Krishna.Extensions.proposition_4_1
#print axioms Krishna.Extensions.crraUtility
#print axioms Krishna.Extensions.crraUtility_of_nonneg
#print axioms Krishna.Extensions.crraUtility_deriv
#print axioms Krishna.Extensions.isRiskAverse_crra
#print axioms Krishna.Extensions.example_4_1_coefficient
#print axioms Krishna.Extensions.powDist
#print axioms Krishna.Extensions.powDist_ω
#print axioms Krishna.Extensions.powDist_F
#print axioms Krishna.Extensions.powDist_f
#print axioms Krishna.Extensions.powDist_F_le
#print axioms Krishna.Extensions.powDist_reverse_hazard
#print axioms Krishna.Extensions.dominance_not_higher_bids
#print axioms Krishna.Extensions.example_4_1_general
#print axioms Krishna.Extensions.example_4_1
#print axioms Krishna.Extensions.example_4_1_equation
#print axioms Krishna.Extensions.example_4_1_revenue
#print axioms Krishna.Extensions.problem_4_1
#print axioms Krishna.Extensions.caraUtility
#print axioms Krishna.Extensions.caraUtility_deriv
#print axioms Krishna.Extensions.caraUtility_continuous
#print axioms Krishna.Extensions.caraUtility_strictMono
#print axioms Krishna.Extensions.isRiskAverse_cara
#print axioms Krishna.Extensions.example_4_2_coefficient
#print axioms Krishna.Extensions.caraUtility_sub
#print axioms Krishna.Extensions.gamblePrice
#print axioms Krishna.Extensions.cara_integrable
#print axioms Krishna.Extensions.cara_moment_bounds
#print axioms Krishna.Extensions.cara_condBelow_strictMono
#print axioms Krishna.Extensions.cara_condBelow_pos
#print axioms Krishna.Extensions.equation_4_7
#print axioms Krishna.Extensions.gamblePrice_zero
#print axioms Krishna.Extensions.gamblePrice_strictMonoOn
#print axioms Krishna.Extensions.secondPrice_utility_interim
#print axioms Krishna.Extensions.example_4_2_argmax
#print axioms Krishna.Extensions.example_4_2_rewrite
#print axioms Krishna.Extensions.example_4_2
#print axioms Krishna.Extensions.example_4_2_utility
#print axioms Krishna.Extensions.example_4_2_premium
#print axioms Krishna.Extensions.typeSquare
#print axioms Krishna.Extensions.measurableSet_typeSquare
#print axioms Krishna.Extensions.IsTypeLaw
#print axioms Krishna.Extensions.IsTypeLaw.mk
#print axioms Krishna.Extensions.IsTypeLaw.prob
#print axioms Krishna.Extensions.IsTypeLaw.mem
#print axioms Krishna.Extensions.IsTypeLaw.ac
#print axioms Krishna.Extensions.isTypeLaw_of_density
#print axioms Krishna.Extensions.IsTypeLaw.value_null
#print axioms Krishna.Extensions.IsTypeLaw.budget_null
#print axioms Krishna.Extensions.IsTypeLaw.min_null
#print axioms Krishna.Extensions.budgetPayoff
#print axioms Krishna.Extensions.budgetPayoff_of_le
#print axioms Krishna.Extensions.measurable_budgetPayoff
#print axioms Krishna.Extensions.budgetGame
#print axioms Krishna.Extensions.budgetGame_interim
#print axioms Krishna.Extensions.secondPrice_budgetPayoff
#print axioms Krishna.Extensions.budget_winProb_one
#print axioms Krishna.Extensions.budget_winProb_zero
#print axioms Krishna.Extensions.secondPrice_budget_le
#print axioms Krishna.Extensions.secondPrice_budget_min
#print axioms Krishna.Extensions.highestRival_const
#print axioms Krishna.Extensions.proposition_4_2
#print axioms Krishna.Extensions.claim_4_2_a
#print axioms Krishna.Extensions.secondPriceBudgetGame
#print axioms Krishna.Extensions.proposition_4_2_printed_false
#print axioms Krishna.Extensions.proposition_4_2_equilibrium
#print axioms Krishna.Extensions.IsBidLaw
#print axioms Krishna.Extensions.IsBidLaw.mk
#print axioms Krishna.Extensions.IsBidLaw.prob
#print axioms Krishna.Extensions.IsBidLaw.mem
#print axioms Krishna.Extensions.IsBidLaw.atomless
#print axioms Krishna.Extensions.IsTypeLaw.isBidLaw_min
#print axioms Krishna.Extensions.IsBidLaw.real_Iic
#print axioms Krishna.Extensions.integral_bids
#print axioms Krishna.Extensions.IsBidLaw.ae_mem
#print axioms Krishna.Extensions.IsBidLaw.ae_ne
#print axioms Krishna.Extensions.IsBidLaw.winChance_eq
#print axioms Krishna.Extensions.map_highestRival_bids
#print axioms Krishna.Extensions.secondTail
#print axioms Krishna.Extensions.secondTail_continuous
#print axioms Krishna.Extensions.secondTail_strictAntiOn
#print axioms Krishna.Extensions.orderStat_ae_mem
#print axioms Krishna.Extensions.integrable_id_of_unit
#print axioms Krishna.Extensions.integral_unit_tail
#print axioms Krishna.Extensions.integral_second_eq
#print axioms Krishna.Extensions.integral_first_eq
#print axioms Krishna.Extensions.secondBudgetBid
#print axioms Krishna.Extensions.measurable_secondBudgetBid
#print axioms Krishna.Extensions.budgetPayment
#print axioms Krishna.Extensions.typesBelow
#print axioms Krishna.Extensions.outbidProb
#print axioms Krishna.Extensions.budget_no_default
#print axioms Krishna.Extensions.budgetPayment_eq
#print axioms Krishna.Extensions.equation_4_8
#print axioms Krishna.Extensions.equation_4_9
#print axioms Krishna.Extensions.equation_4_10
#print axioms Krishna.Extensions.claim_4_2_b
#print axioms Krishna.Extensions.claim_4_2_c
#print axioms Krishna.Extensions.IsBidLaw.payment_eq
#print axioms Krishna.Extensions.claim_4_2_d
#print axioms Krishna.Extensions.equation_4_11
#print axioms Krishna.Extensions.budgetRevenue
#print axioms Krishna.Extensions.budgetRevenue_eq
#print axioms Krishna.Extensions.budgetRevenue_eq_sum
#print axioms Krishna.Extensions.equation_4_12
#print axioms Krishna.Extensions.equation_4_12_printed_false
#print axioms Krishna.Extensions.claim_4_2_e
#print axioms Krishna.Extensions.BudgetOptimal
#print axioms Krishna.Extensions.BudgetOptimal.mk
#print axioms Krishna.Extensions.BudgetOptimal.mono
#print axioms Krishna.Extensions.BudgetOptimal.nonneg
#print axioms Krishna.Extensions.BudgetOptimal.le_one
#print axioms Krishna.Extensions.BudgetOptimal.top
#print axioms Krishna.Extensions.BudgetOptimal.strictMono
#print axioms Krishna.Extensions.BudgetOptimal.bid_nonneg
#print axioms Krishna.Extensions.BudgetOptimal.opt
#print axioms Krishna.Extensions.richBid
#print axioms Krishna.Extensions.equalValue
#print axioms Krishna.Extensions.equalValue_bdd
#print axioms Krishna.Extensions.equalValue_mem
#print axioms Krishna.Extensions.le_equalValue
#print axioms Krishna.Extensions.equalValue_mono
#print axioms Krishna.Extensions.BudgetOptimal.rich_mem
#print axioms Krishna.Extensions.BudgetOptimal.rich_opt
#print axioms Krishna.Extensions.BudgetOptimal.payoff_nonneg
#print axioms Krishna.Extensions.BudgetOptimal.rich_le
#print axioms Krishna.Extensions.BudgetOptimal.rich_strictMono
#print axioms Krishna.Extensions.BudgetOptimal.payoff_increment
#print axioms Krishna.Extensions.BudgetOptimal.payoff_zero
#print axioms Krishna.Extensions.BudgetOptimal.payoff_eq_integral
#print axioms Krishna.Extensions.BudgetOptimal.equalValue_le
#print axioms Krishna.Extensions.BudgetOptimal.equalValue_rich
#print axioms Krishna.Extensions.BudgetOptimal.payoff_equalValue
#print axioms Krishna.Extensions.firstBudgetBid
#print axioms Krishna.Extensions.IsBudgetEq
#print axioms Krishna.Extensions.IsBudgetEq.mk
#print axioms Krishna.Extensions.IsBudgetEq.isEq
#print axioms Krishna.Extensions.IsBudgetEq.strictMono
#print axioms Krishna.Extensions.IsBudgetEq.nonneg
#print axioms Krishna.Extensions.aemeasurable_firstBudgetBid
#print axioms Krishna.Extensions.isBidLaw_firstBudgetBid
#print axioms Krishna.Extensions.firstPrice_budget_interim
#print axioms Krishna.Extensions.IsBudgetEq.budgetOptimal
#print axioms Krishna.Extensions.isBudgetEq_of_budgetOptimal
#print axioms Krishna.Extensions.equation_4_13_equal_type
#print axioms Krishna.Extensions.equation_4_14
#print axioms Krishna.Extensions.sum_winProb_equalValue
#print axioms Krishna.Extensions.equation_4_15
#print axioms Krishna.Extensions.firstBudgetBid_le_rich
#print axioms Krishna.Extensions.typesBelow_subset
#print axioms Krishna.Extensions.IsBudgetEq.prob_eq
#print axioms Krishna.Extensions.IsBudgetEq.rich_le
#print axioms Krishna.Extensions.claim_4_2_g
#print axioms Krishna.Extensions.outbidProb_second_mono
#print axioms Krishna.Extensions.claim_4_2_f
#print axioms Krishna.Extensions.FullSupport
#print axioms Krishna.Extensions.fullSupport_of_density
#print axioms Krishna.Extensions.claim_4_2_h
#print axioms Krishna.Extensions.budget_not_binding
#print axioms Krishna.Extensions.secondPrice_budgetRevenue
#print axioms Krishna.Extensions.proposition_4_3_iff
#print axioms Krishna.Extensions.proposition_4_3
#print axioms Krishna.Extensions.shade
#print axioms Krishna.Extensions.shade_mem
#print axioms Krishna.Extensions.hasDerivAt_shade
#print axioms Krishna.Extensions.shade_monotoneOn
#print axioms Krishna.Extensions.shade_antitoneOn
#print axioms Krishna.Extensions.isBudgetEq_linear
#print axioms Krishna.Extensions.bindingDensity
#print axioms Krishna.Extensions.bindingLaw
#print axioms Krishna.Extensions.measurable_bindingDensity
#print axioms Krishna.Extensions.bindingDensity_pos
#print axioms Krishna.Extensions.lintegral_bindingDensity
#print axioms Krishna.Extensions.isTypeLaw_bindingLaw
#print axioms Krishna.Extensions.isBudgetEq_bindingLaw
#print axioms Krishna.Extensions.fullSupport_bindingLaw
#print axioms Krishna.Extensions.proposition_4_3_example
#print axioms Krishna.Extensions.slackDensity
#print axioms Krishna.Extensions.slackLaw
#print axioms Krishna.Extensions.measurable_slackDensity
#print axioms Krishna.Extensions.lintegral_slackDensity
#print axioms Krishna.Extensions.isTypeLaw_slackLaw
#print axioms Krishna.Extensions.slackLaw_ae
#print axioms Krishna.Extensions.isBudgetEq_slackLaw
#print axioms Krishna.Extensions.proposition_4_3_printed_false
#print axioms Krishna.Extensions.claim_4_2_h_printed_false
#print axioms Krishna.Extensions.highLaw
#print axioms Krishna.Extensions.highLaw_apply
#print axioms Krishna.Extensions.isTypeLaw_highLaw
#print axioms Krishna.Extensions.claim_4_2_f_printed_false
#print axioms Krishna.Extensions.IsAsymmetricEq
#print axioms Krishna.Extensions.isAsymmetricEq_iff
#print axioms Krishna.Extensions.isSymmetricEq_iff_isAsymmetricEq
#print axioms Krishna.Extensions.claim_4_3_a
#print axioms Krishna.Extensions.rival
#print axioms Krishna.Extensions.rival_ne
#print axioms Krishna.Extensions.rival_rival
#print axioms Krishna.Extensions.rival_zero
#print axioms Krishna.Extensions.rival_one
#print axioms Krishna.Extensions.eq_or_eq_rival
#print axioms Krishna.Extensions.pairWin
#print axioms Krishna.Extensions.pairWin_of_lt_reserve
#print axioms Krishna.Extensions.pairWin_of_gt
#print axioms Krishna.Extensions.pairWin_self
#print axioms Krishna.Extensions.pairWin_of_lt
#print axioms Krishna.Extensions.pairWin_nonneg
#print axioms Krishna.Extensions.pairWin_le_one
#print axioms Krishna.Extensions.measurable_pairWin
#print axioms Krishna.Extensions.pairWin_add
#print axioms Krishna.Extensions.winProb_eq_pairWin
#print axioms Krishna.Extensions.integral_pi_eval
#print axioms Krishna.Extensions.winChance_eq_integral
#print axioms Krishna.Extensions.winChance_two
#print axioms Krishna.Extensions.firstPrice_interimPayoff_two
#print axioms Krishna.Extensions.firstPrice_interimPayoff_out
#print axioms Krishna.Extensions.measurePreserving_pair
#print axioms Krishna.Extensions.ae_ae_of_ae_pi
#print axioms Krishna.Extensions.integral_pair
#print axioms Krishna.Extensions.IsFirstPriceEq
#print axioms Krishna.Extensions.bidWin
#print axioms Krishna.Extensions.bidProfit
#print axioms Krishna.Extensions.bidProfit_of_neg
#print axioms Krishna.Extensions.bidProfit_of_nonneg
#print axioms Krishna.Extensions.isFirstPriceEq_iff
#print axioms Krishna.Extensions.bidWin_nonneg
#print axioms Krishna.Extensions.law_real_le_eq
#print axioms Krishna.Extensions.law_real_le_bidWin
#print axioms Krishna.Extensions.bidWin_le_law
#print axioms Krishna.Extensions.bidWin_mono
#print axioms Krishna.Extensions.bidWin_le_one
#print axioms Krishna.Extensions.ae_lt_of_bidWin_eq_zero
#print axioms Krishna.Extensions.exists_bidWin_pos
#print axioms Krishna.Extensions.exists_mem_Ioo_of_ae
#print axioms Krishna.Extensions.firstPriceEq_le
#print axioms Krishna.Extensions.firstPriceEq_nonneg
#print axioms Krishna.Extensions.width_pos
#print axioms Krishna.Extensions.firstPriceEq_low_values
#print axioms Krishna.Extensions.firstPriceEq_no_common_zero
#print axioms Krishna.Extensions.firstPriceEq_profit_pos
#print axioms Krishna.Extensions.firstPriceEq_bounds
#print axioms Krishna.Extensions.firstPriceEq_bidWin_pos
#print axioms Krishna.Extensions.firstPriceEq_zero
#print axioms Krishna.Extensions.firstPriceEq_monotoneOn
#print axioms Krishna.Extensions.firstPriceEq_atom_disjoint
#print axioms Krishna.Extensions.firstPriceEq_no_atoms
#print axioms Krishna.Extensions.firstPriceEq_strictMonoOn
#print axioms Krishna.Extensions.bidDist
#print axioms Krishna.Extensions.bidDist_eq_cdf
#print axioms Krishna.Extensions.bidDist_mono
#print axioms Krishna.Extensions.exists_bidDist_lt
#print axioms Krishna.Extensions.ae_mem_Ioo
#print axioms Krishna.Extensions.firstPriceEq_bidWin
#print axioms Krishna.Extensions.firstPriceEq_profit
#print axioms Krishna.Extensions.firstPriceEq_optimal
#print axioms Krishna.Extensions.firstPriceEq_bidDist_pos
#print axioms Krishna.Extensions.firstPriceEq_bid_pos
#print axioms Krishna.Extensions.firstPriceEq_bidDist_bid
#print axioms Krishna.Extensions.firstPriceEq_top_le
#print axioms Krishna.Extensions.equation_4_16
#print axioms Krishna.Extensions.firstPriceEq_const_of_gap
#print axioms Krishna.Extensions.firstPriceEq_gap_rival
#print axioms Krishna.Extensions.firstPriceEq_no_gap
#print axioms Krishna.Extensions.firstPriceEq_surj
#print axioms Krishna.Extensions.firstPriceEq_image
#print axioms Krishna.Extensions.continuousOn_of_image_Ioc
#print axioms Krishna.Extensions.firstPriceEq_continuousOn
#print axioms Krishna.Extensions.firstPriceEq_closed
#print axioms Krishna.Extensions.firstPriceEq_exists_inverse
#print axioms Krishna.Extensions.firstPriceEq_inverse_mem
#print axioms Krishna.Extensions.firstPriceEq_inverse_strictMonoOn
#print axioms Krishna.Extensions.firstPriceEq_inverse_top
#print axioms Krishna.Extensions.firstPriceEq_inverse_continuousOn
#print axioms Krishna.Extensions.firstPriceEq_lt_inverse
#print axioms Krishna.Extensions.firstPriceEq_inverse_tendsto_zero
#print axioms Krishna.Extensions.firstPriceEq_bidDist_eq
#print axioms Krishna.Extensions.hasDerivAt_of_slope_mem
#print axioms Krishna.Extensions.firstPriceEq_bidDist_hasDerivAt
#print axioms Krishna.Extensions.equation_4_17
#print axioms Krishna.Extensions.equation_4_18
#print axioms Krishna.Extensions.StrictlyReverseHazardDominates
#print axioms Krishna.Extensions.StrictlyReverseHazardDominates.reverseHazardRateDominates
#print axioms Krishna.Extensions.equation_4_19_dominance
#print axioms Krishna.Extensions.equation_4_19_power
#print axioms Krishna.Extensions.aggression_F_pos
#print axioms Krishna.Extensions.aggression_log_ratio
#print axioms Krishna.Extensions.aggression_strictAntiOn
#print axioms Krishna.Extensions.pos_of_deriv_pos_at_zeros
#print axioms Krishna.Extensions.proposition_4_4_inverse
#print axioms Krishna.Extensions.proposition_4_4
#print axioms Krishna.Extensions.claim_4_3_b
#print axioms Krishna.Extensions.claim_4_3_b_dominance
#print axioms Krishna.Extensions.claim_4_3_c
#print axioms Krishna.Extensions.claim_4_3_c_strict
#print axioms Krishna.Extensions.revenueAt_first
#print axioms Krishna.Extensions.highestRival_two
#print axioms Krishna.Extensions.revenueAt_second
#print axioms Krishna.Extensions.integral_eq_cdf
#print axioms Krishna.Extensions.comp_eval_aemeasurable
#print axioms Krishna.Extensions.pi_real_inter
#print axioms Krishna.Extensions.priceCdf_first
#print axioms Krishna.Extensions.priceCdf_second
#print axioms Krishna.Extensions.ae_pi_bounds
#print axioms Krishna.Extensions.expRevenue_first
#print axioms Krishna.Extensions.expRevenue_second
#print axioms Krishna.Extensions.HasCdfOn
#print axioms Krishna.Extensions.exists_hasCdfOn
#print axioms Krishna.Extensions.HasCdfOn.eq
#print axioms Krishna.Extensions.HasCdfOn.ae_mem
#print axioms Krishna.Extensions.HasCdfOn.singleton
#print axioms Krishna.Extensions.atomF₁
#print axioms Krishna.Extensions.atomF₂
#print axioms Krishna.Extensions.atomBid
#print axioms Krishna.Extensions.IsAtomFamily
#print axioms Krishna.Extensions.atomF₁_continuous
#print axioms Krishna.Extensions.atomF₂_continuous
#print axioms Krishna.Extensions.atomF₁_top
#print axioms Krishna.Extensions.atomF₂_top
#print axioms Krishna.Extensions.exists_isAtomFamily
#print axioms Krishna.Extensions.pow_mul_sub_le
#print axioms Krishna.Extensions.atomBid_aemeasurable
#print axioms Krishna.Extensions.atomFamily_bidCdf_one
#print axioms Krishna.Extensions.atomFamily_bidCdf_two
#print axioms Krishna.Extensions.win_le_cdf
#print axioms Krishna.Extensions.atomFamily_win_one_le
#print axioms Krishna.Extensions.atomFamily_win_two_le
#print axioms Krishna.Extensions.atomFamily_payoff_one
#print axioms Krishna.Extensions.atomFamily_payoff_two
#print axioms Krishna.Extensions.atomFamily_isEq
#print axioms Krishna.Extensions.atomFamily_atom
#print axioms Krishna.Extensions.atomFamily_no_best_reply
#print axioms Krishna.Extensions.atomBid_ae_mem
#print axioms Krishna.Extensions.atomFamily_first_cdf
#print axioms Krishna.Extensions.atomFamily_second_cdf
#print axioms Krishna.Extensions.atomFamily_first_revenue
#print axioms Krishna.Extensions.atomFamily_second_revenue
#print axioms Krishna.Extensions.IsExample44
#print axioms Krishna.Extensions.example44Bid
#print axioms Krishna.Extensions.isExample44_iff
#print axioms Krishna.Extensions.example44Bid_eq
#print axioms Krishna.Extensions.exists_isExample44
#print axioms Krishna.Extensions.example_4_4_equilibrium
#print axioms Krishna.Extensions.example_4_4_atom
#print axioms Krishna.Extensions.example_4_4_printed_false
#print axioms Krishna.Extensions.example_4_4_cdf
#print axioms Krishna.Extensions.example_4_4_first_revenue
#print axioms Krishna.Extensions.example_4_4_second_revenue
#print axioms Krishna.Extensions.exp_neg_one_bounds
#print axioms Krishna.Extensions.exp_neg_half_bounds
#print axioms Krishna.Extensions.example_4_4
#print axioms Krishna.Extensions.IsProblem43
#print axioms Krishna.Extensions.problem43Bid
#print axioms Krishna.Extensions.atomF₁_two
#print axioms Krishna.Extensions.atomF₂_two
#print axioms Krishna.Extensions.isProblem43_iff
#print axioms Krishna.Extensions.problem43Bid_eq
#print axioms Krishna.Extensions.exists_isProblem43
#print axioms Krishna.Extensions.problem_4_3_a
#print axioms Krishna.Extensions.problem_4_3_a_printed_false
#print axioms Krishna.Extensions.problem_4_3_b_first
#print axioms Krishna.Extensions.problem_4_3_b_second
#print axioms Krishna.Extensions.problem_4_3_b
#print axioms Krishna.Extensions.bidPair
#print axioms Krishna.Extensions.mixedPayoff
#print axioms Krishna.Extensions.IsMixedEq
#print axioms Krishna.Extensions.mixedRevenue
#print axioms Krishna.Extensions.firstPrice_payoff_pair
#print axioms Krishna.Extensions.integral_pairWin
#print axioms Krishna.Extensions.HasCdfOn.atom
#print axioms Krishna.Extensions.discreteLaws
#print axioms Krishna.Extensions.discreteStrategy
#print axioms Krishna.Extensions.IsProblem45
#print axioms Krishna.Extensions.discrete_continuousOn
#print axioms Krishna.Extensions.exists_isProblem45
#print axioms Krishna.Extensions.integral_discrete_one
#print axioms Krishna.Extensions.integral_discrete_two
#print axioms Krishna.Extensions.discrete_payoff_one
#print axioms Krishna.Extensions.discrete_payoff_two
#print axioms Krishna.Extensions.discrete_win_two
#print axioms Krishna.Extensions.discrete_win_one
#print axioms Krishna.Extensions.integral_pairWin_mem
#print axioms Krishna.Extensions.discrete_payoff_le
#print axioms Krishna.Extensions.problem_4_5_a
#print axioms Krishna.Extensions.problem_4_5_a_tie
#print axioms Krishna.Extensions.discrete_mean_bid
#print axioms Krishna.Extensions.discrete_mean_max
#print axioms Krishna.Extensions.problem_4_5_b_first
#print axioms Krishna.Extensions.problem_4_5_b_second
#print axioms Krishna.Extensions.problem_4_5_b
#print axioms Krishna.Extensions.proposition_4_5_second
#print axioms Krishna.Extensions.width_eq_of_F_eq
#print axioms Krishna.Extensions.firstPriceEq_F_eq
#print axioms Krishna.Extensions.firstPriceEq_symmetric
#print axioms Krishna.Extensions.law_Ioo_pos
#print axioms Krishna.Extensions.proposition_4_5_first
#print axioms Krishna.Extensions.proposition_4_5_iff
#print axioms Krishna.Extensions.solution_strictMonoOn
#print axioms Krishna.Extensions.equation_4_18_sufficient
#print axioms Krishna.Extensions.widePower
#print axioms Krishna.Extensions.widePower_ω
#print axioms Krishna.Extensions.widePower_ratio
#print axioms Krishna.Extensions.powerTop
#print axioms Krishna.Extensions.powerTop_gt
#print axioms Krishna.Extensions.powerPair
#print axioms Krishna.Extensions.power_isEq
#print axioms Krishna.Extensions.power_dominance
#print axioms Krishna.Extensions.power_common_support
#print axioms Krishna.Extensions.IsProblem44
#print axioms Krishna.Extensions.problem44Bid
#print axioms Krishna.Extensions.exists_isProblem44
#print axioms Krishna.Extensions.problem44Bid_aemeasurable
#print axioms Krishna.Extensions.problem44_cdf_one
#print axioms Krishna.Extensions.problem44_cdf_two
#print axioms Krishna.Extensions.problem_4_4
#print axioms Krishna.Extensions.uniformK
#print axioms Krishna.Extensions.uniformTop
#print axioms Krishna.Extensions.uniformInverse
#print axioms Krishna.Extensions.uniformBid
#print axioms Krishna.Extensions.uniformPair
#print axioms Krishna.Extensions.uniformPair_ω
#print axioms Krishna.Extensions.uniformK_rival
#print axioms Krishna.Extensions.uniformTop_eq
#print axioms Krishna.Extensions.uniformTop_pos
#print axioms Krishna.Extensions.uniformTop_lt
#print axioms Krishna.Extensions.uniformK_mul_lt
#print axioms Krishna.Extensions.uniformK_add_pos
#print axioms Krishna.Extensions.uniformK_eq
#print axioms Krishna.Extensions.uniformInverse_top
#print axioms Krishna.Extensions.uniformInverse_zero
#print axioms Krishna.Extensions.uniformInverse_continuousOn
#print axioms Krishna.Extensions.uniformInverse_bounds
#print axioms Krishna.Extensions.uniformBid_inverse
#print axioms Krishna.Extensions.uniformInverse_hasDerivAt
#print axioms Krishna.Extensions.uniformPair_ratio
#print axioms Krishna.Extensions.equation_4_27_equilibrium
#print axioms Krishna.Extensions.uniformBid_top
#print axioms Krishna.Extensions.uniformBid_nonneg
#print axioms Krishna.Extensions.equation_4_27
#print axioms Krishna.Extensions.uniformBid_symmetric
#print axioms Krishna.Extensions.equation_4_20
#print axioms Krishna.Extensions.equation_4_20_sum
#print axioms Krishna.Extensions.equation_4_21
#print axioms Krishna.Extensions.equation_4_22
#print axioms Krishna.Extensions.equation_4_23
#print axioms Krishna.Extensions.equation_4_25
#print axioms Krishna.Extensions.equation_4_24
#print axioms Krishna.Extensions.equation_4_27_unique
#print axioms Krishna.Extensions.figure_4_2
#print axioms Krishna.Extensions.uniformLaws
#print axioms Krishna.Extensions.uniformLaws_prob
#print axioms Krishna.Extensions.uniformLaws_ae
#print axioms Krishna.Extensions.uniformLaws_cdf
#print axioms Krishna.Extensions.uniformBid_aemeasurable
#print axioms Krishna.Extensions.uniformBid_ae_mem
#print axioms Krishna.Extensions.uniformBid_cdf
#print axioms Krishna.Extensions.uniform_price_product
#print axioms Krishna.Extensions.uniform_first_revenue
#print axioms Krishna.Extensions.uniform_second_revenue
#print axioms Krishna.Extensions.uniformK_top
#print axioms Krishna.Extensions.uniformK_ne_zero
#print axioms Krishna.Extensions.uniform_denominator_pos
#print axioms Krishna.Extensions.claim_4_3_d
#print axioms Krishna.Extensions.claim_4_3_d_symmetric
#print axioms Krishna.Extensions.alphaWidths
#print axioms Krishna.Extensions.alphaWidths_pos
#print axioms Krishna.Extensions.alphaWidths_zero
#print axioms Krishna.Extensions.alphaWidths_one
#print axioms Krishna.Extensions.example_4_3_constants
#print axioms Krishna.Extensions.example_4_3_second_cdf
#print axioms Krishna.Extensions.example_4_3_first_cdf
#print axioms Krishna.Extensions.example_4_3_cdf_monotone
#print axioms Krishna.Extensions.example_4_3_second_revenue
#print axioms Krishna.Extensions.example_4_3_first_revenue
#print axioms Krishna.Extensions.example_4_3_monotone
#print axioms Krishna.Extensions.example_4_3
#print axioms Krishna.Extensions.ResaleProfile
#print axioms Krishna.Extensions.ResaleProfile.mk
#print axioms Krishna.Extensions.ResaleProfile.bid
#print axioms Krishna.Extensions.ResaleProfile.offer
#print axioms Krishna.Extensions.ResaleProfile.accept
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible.mk
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible.bid_meas
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible.offer_meas
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible.accept_meas
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible.bid_nonneg
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible.offer_mem
#print axioms Krishna.Extensions.ResaleProfile.IsAdmissible.accept_mem
#print axioms Krishna.Extensions.ResaleProfile.BuyerRational
#print axioms Krishna.Extensions.ResaleProfile.OwnerRational
#print axioms Krishna.Extensions.sellerIntegrand
#print axioms Krishna.Extensions.buyerIntegrand
#print axioms Krishna.Extensions.sellerPayoff
#print axioms Krishna.Extensions.buyerPayoff
#print axioms Krishna.Extensions.IsSellerOfferEq
#print axioms Krishna.Extensions.IsBuyerOfferEq
#print axioms Krishna.Extensions.sellerOwner
#print axioms Krishna.Extensions.buyerOwner
#print axioms Krishna.Extensions.IsResaleEfficient
#print axioms Krishna.Extensions.pairWin_add_of_nonneg
#print axioms Krishna.Extensions.half_le_pairWin
#print axioms Krishna.Extensions.pairWin_pos_iff
#print axioms Krishna.Extensions.poolBot
#print axioms Krishna.Extensions.poolTop
#print axioms Krishna.Extensions.poolBot_mem
#print axioms Krishna.Extensions.poolTop_mem
#print axioms Krishna.Extensions.poolBot_mono
#print axioms Krishna.Extensions.poolTop_mono
#print axioms Krishna.Extensions.poolBot_le
#print axioms Krishna.Extensions.le_poolTop
#print axioms Krishna.Extensions.eq_of_poolBot_lt
#print axioms Krishna.Extensions.eq_of_lt_poolTop
#print axioms Krishna.Extensions.sellerIntegrand_measurable
#print axioms Krishna.Extensions.buyerIntegrand_measurable
#print axioms Krishna.Extensions.resale_bound
#print axioms Krishna.Extensions.sellerIntegrand_integrable
#print axioms Krishna.Extensions.buyerIntegrand_integrable
#print axioms Krishna.Extensions.offer_plan_measurable
#print axioms Krishna.Extensions.resale_efficient_ae
#print axioms Krishna.Extensions.exists_good
#print axioms Krishna.Extensions.increments_chain
#print axioms Krishna.Extensions.efficient_bid_eq
#print axioms Krishna.Extensions.integral_F_pos
#print axioms Krishna.Extensions.F_eq_of_integral_ratio
#print axioms Krishna.Extensions.efficient_bids_F_eq
#print axioms Krishna.Extensions.buyGain
#print axioms Krishna.Extensions.buyGain_nonneg
#print axioms Krishna.Extensions.buyGain_le
#print axioms Krishna.Extensions.buyGain_measurable
#print axioms Krishna.Extensions.purchase_le_buyGain
#print axioms Krishna.Extensions.buyGain_sub_le
#print axioms Krishna.Extensions.ae_mem_Ioo_width
#print axioms Krishna.Extensions.ae_ne_value
#print axioms Krishna.Extensions.buyerProfit
#print axioms Krishna.Extensions.buyerEq_ge
#print axioms Krishna.Extensions.buyerEq_no_improvement
#print axioms Krishna.Extensions.buyerEq_offer_le
#print axioms Krishna.Extensions.BuyerGood
#print axioms Krishna.Extensions.buyerGood_ae
#print axioms Krishna.Extensions.buyerGood_split
#print axioms Krishna.Extensions.owner_gain_ge
#print axioms Krishna.Extensions.integral_law_indicator
#print axioms Krishna.Extensions.buyerEq_mimic
#print axioms Krishna.Extensions.buyerEq_mimic_up
#print axioms Krishna.Extensions.buyerEq_lt_bid_of_pool
#print axioms Krishna.Extensions.buyerEq_no_pool
#print axioms Krishna.Extensions.buyerEq_strictMonoOn
#print axioms Krishna.Extensions.buyerEq_order
#print axioms Krishna.Extensions.buyerEq_profit
#print axioms Krishna.Extensions.buyerEq_bid
#print axioms Krishna.Extensions.buyerEq_F_eq
#print axioms Krishna.Extensions.sellValue
#print axioms Krishna.Extensions.le_sellValue
#print axioms Krishna.Extensions.sellValue_mem
#print axioms Krishna.Extensions.sellValue_measurable
#print axioms Krishna.Extensions.sale_le_sellValue
#print axioms Krishna.Extensions.sellValue_sub_le
#print axioms Krishna.Extensions.ae_mem_Ioo_const
#print axioms Krishna.Extensions.sellerProfit
#print axioms Krishna.Extensions.sellerEq_ge
#print axioms Krishna.Extensions.sellerEq_no_improvement
#print axioms Krishna.Extensions.sellerEq_offer_ge
#print axioms Krishna.Extensions.SellerGood
#print axioms Krishna.Extensions.sellerGood_ae
#print axioms Krishna.Extensions.sellerGood_split
#print axioms Krishna.Extensions.buyer_gain_ge
#print axioms Krishna.Extensions.law_real_indicator
#print axioms Krishna.Extensions.sellerEq_mimic
#print axioms Krishna.Extensions.sellerEq_mimic_down
#print axioms Krishna.Extensions.sellerEq_bid_lt_of_pool
#print axioms Krishna.Extensions.sellerEq_no_pool
#print axioms Krishna.Extensions.sellerEq_strictMonoOn
#print axioms Krishna.Extensions.sellerEq_order
#print axioms Krishna.Extensions.sellerEq_profit
#print axioms Krishna.Extensions.sellerEq_bid
#print axioms Krishna.Extensions.sellerEq_F_eq
#print axioms Krishna.Extensions.clampValue
#print axioms Krishna.Extensions.clampValue_eq
#print axioms Krishna.Extensions.clampValue_mem
#print axioms Krishna.Extensions.clampValue_measurable
#print axioms Krishna.Extensions.sellerRevealing
#print axioms Krishna.Extensions.buyerRevealing
#print axioms Krishna.Extensions.sellerRevealing_rational
#print axioms Krishna.Extensions.buyerRevealing_rational
#print axioms Krishna.Extensions.sellerRevealing_admissible
#print axioms Krishna.Extensions.buyerRevealing_admissible
#print axioms Krishna.Extensions.poolBot_eq
#print axioms Krishna.Extensions.sellerPaymentIntegrand
#print axioms Krishna.Extensions.buyerPaymentIntegrand
#print axioms Krishna.Extensions.sellerPayment
#print axioms Krishna.Extensions.buyerPayment
#print axioms Krishna.Extensions.sellerIntegrand_eq
#print axioms Krishna.Extensions.buyerIntegrand_eq
#print axioms Krishna.Extensions.integral_transfers
#print axioms Krishna.Extensions.ae_Ioo_of_width
#print axioms Krishna.Extensions.ae_ne_point
#print axioms Krishna.Extensions.equation_4_29
#print axioms Krishna.Extensions.equation_4_29_buyer
#print axioms Krishna.Extensions.symmetricBids
#print axioms Krishna.Extensions.symmetricBids_strictMonoOn
#print axioms Krishna.Extensions.integral_win_below
#print axioms Krishna.Extensions.symmetric_win_nonpos
#print axioms Krishna.Extensions.symmetric_win_self
#print axioms Krishna.Extensions.pairWin_add_le
#print axioms Krishna.Extensions.symmetric_optimal
#print axioms Krishna.Extensions.symmetric_width_pos
#print axioms Krishna.Extensions.sellerRevealing_isEq
#print axioms Krishna.Extensions.buyerRevealing_isEq
#print axioms Krishna.Extensions.ae_pi_mem
#print axioms Krishna.Extensions.sellerRevealing_efficient
#print axioms Krishna.Extensions.buyerRevealing_efficient
#print axioms Krishna.Extensions.IsOfferPosterior
#print axioms Krishna.Extensions.exists_offerPosterior
#print axioms Krishna.Extensions.IsSellerOfferPBE
#print axioms Krishna.Extensions.IsBuyerOfferPBE
#print axioms Krishna.Extensions.integral_offerPosterior
#print axioms Krishna.Extensions.plan_le_of_posterior
#print axioms Krishna.Extensions.IsSellerOfferPBE.isEq
#print axioms Krishna.Extensions.IsBuyerOfferPBE.isEq
#print axioms Krishna.Extensions.revealing_posterior
#print axioms Krishna.Extensions.sellerRevealing_isPBE
#print axioms Krishna.Extensions.buyerRevealing_isPBE
#print axioms Krishna.Extensions.proposition_4_6
#print axioms Krishna.Extensions.proposition_4_6_buyer
#print axioms Krishna.Extensions.proposition_4_6_pbe
#print axioms Krishna.Extensions.proposition_4_6_buyer_pbe
#print axioms Krishna.Extensions.resale_law_eq
#print axioms Krishna.Extensions.proposition_4_6_iff
#print axioms Krishna.Extensions.proposition_4_6_buyer_iff
#print axioms Krishna.Extensions.condMeanBelow_top
#print axioms Krishna.Extensions.bid_eq_condMean
#print axioms Krishna.Extensions.sellerEq_bid_eq
#print axioms Krishna.Extensions.buyerEq_bid_eq
#print axioms Krishna.Extensions.equation_4_28
#print axioms Krishna.Extensions.equation_4_28_buyer
#print axioms Krishna.Extensions.claim_4_4_a
#print axioms Krishna.Extensions.equation_4_30
#print axioms Krishna.Extensions.equation_4_30_buyer
#print axioms Krishna.Extensions.same_bid_same_value
#print axioms Krishna.Extensions.equation_4_31
#print axioms Krishna.Extensions.equation_4_31_buyer
