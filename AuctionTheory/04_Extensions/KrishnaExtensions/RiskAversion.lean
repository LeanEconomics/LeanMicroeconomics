/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaRevenueEquivalence.RevenueEquivalence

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
