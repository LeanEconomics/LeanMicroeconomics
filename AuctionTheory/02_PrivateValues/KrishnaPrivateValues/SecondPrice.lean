/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.SymmetricModel
import KrishnaPrivateValues.HighestRivalValue

/-!
# Second-price auctions

Krishna, *Auction Theory*, §2.2 (pp. 12-13).

* `secondPrice_payoff_self`, `secondPrice_payoff_le_self`: bidding one's value `v` yields
  `max(v - p, 0)`, where `p` is the larger of the reserve price and the highest competing bid, and
  no bid yields more. No assumption on the distribution of the values enters.
* `proposition_2_1`: with `N ≥ 2` bidders and nonnegative values and bids, bidding one's value is a
  dominant strategy in the sense of Appendix F, for any joint distribution of the values. That
  definition requires that bidding the value does strictly better than any other strategy at some
  values and competing bids, which uses `N ≥ 2`. It is the only dominant strategy and the only
  strategy that is always optimal (`proposition_2_1_unique`).
* `proposition_2_1_exPost`: truthful bidding is an ex post equilibrium for any joint distribution
  of the values and any reserve price; `proposition_2_1_symmetricEq` is the symmetric model.
* `equation_2_1`: the expected payment `m^II(x) = G(x) E[Y₁ | Y₁ < x]`.
-/

namespace Krishna.PrivateValues

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Bidding one's value -/

/-- Bidding one's value `v` in a second-price auction yields `max(v - p, 0)`, where `p` is the
larger of the reserve price and the highest competing bid. In a tie the bidder is indifferent
between winning and losing. -/
theorem secondPrice_payoff_self [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    (secondPrice ι r).payoff (Function.update b i v) i v =
      max (v - max r (highestRival b i)) 0 := by
  rw [secondPrice_payoff, highestRival_update]
  rcases lt_or_ge v r with h | h
  · rw [winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul,
      max_eq_right (sub_nonpos.2 (h.le.trans (le_max_left _ _)))]
  rcases lt_trichotomy (highestRival b i) v with h1 | h1 | h1
  · rw [winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
      rw [Function.update_self, Function.update_of_ne hj]
      exact (highestRival_lt_iff b i v).1 h1 j hj, one_mul,
      max_eq_left (sub_nonneg.2 (max_le h h1.le))]
  · rw [h1, max_eq_right h, sub_self, mul_zero, max_self]
  · obtain ⟨j, hj, hjb⟩ := exists_highestRival_eq b i
    rw [winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj, ← hjb]; exact h1), zero_mul,
      max_eq_right (sub_nonpos.2 (h1.le.trans (le_max_right _ _)))]

/-- Whatever the competing bids, no bid `z` does better than bidding one's value `v`. -/
theorem secondPrice_payoff_le_self [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v z : ℝ) :
    (secondPrice ι r).payoff (Function.update b i z) i v ≤
      (secondPrice ι r).payoff (Function.update b i v) i v := by
  rw [secondPrice_payoff_self, secondPrice_payoff, highestRival_update]
  have h0 := winProb_nonneg r (Function.update b i z) i
  have h1 := winProb_le_one r (Function.update b i z) i
  rcases le_total (v - max r (highestRival b i)) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h h1).trans (le_max_left _ _)

/-- Any bid `z ≠ v`, with `z ≥ 0` and `v ≥ 0`, does strictly worse than bidding one's value `v` if
all others bid halfway between `z` and `v`. -/
theorem secondPrice_payoff_lt_self [Nontrivial ι] {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hne : z ≠ v) (i : ι) :
    (secondPrice ι 0).payoff (Function.update (fun _ => (z + v) / 2) i z) i v <
      (secondPrice ι 0).payoff (Function.update (fun _ => (z + v) / 2) i v) i v := by
  have hp : highestRival (fun _ : ι => (z + v) / 2) i = (z + v) / 2 :=
    (exists_highestRival_eq (fun _ : ι => (z + v) / 2) i).elim fun _ h => h.2
  rw [secondPrice_payoff_self, secondPrice_payoff, highestRival_update, hp,
    max_eq_right (by linarith)]
  obtain ⟨j, hj⟩ := exists_ne i
  rcases lt_or_gt_of_ne hne with h | h
  · rw [winProb_of_lt (j := j) (by
      rw [Function.update_self, Function.update_of_ne hj]; linarith), zero_mul]
    exact lt_max_of_lt_left (by linarith)
  · rw [winProb_of_forall_lt (by rwa [Function.update_self]) fun k hk => by
      rw [Function.update_self, Function.update_of_ne hk]; linarith, one_mul]
    exact lt_max_of_lt_right (by linarith)

/-! ### Proposition 2.1 -/

/-- The game of a second-price auction without a reserve price in which the values lie in a set `V`
(such as `[0, ω]`) and the bids are nonnegative numbers, as on p. 12. The values can have any
joint distribution. -/
noncomputable def secondPriceGame {V : Set ℝ} (S : SignalStructure fun _ : ι => V) :
    IncompleteGame (fun _ : ι => Set.Ici (0 : ℝ)) (fun _ : ι => V) where
  signals := S
  payoff i b x := (secondPrice ι 0).payoff (fun j => (b j : ℝ)) i (x i)

omit [Fintype ι] in
/-- The bids as real numbers after a change of one bid. -/
theorem coe_update (b : ι → Set.Ici (0 : ℝ)) (i : ι) (z : Set.Ici (0 : ℝ)) :
    (fun j => ((Function.update b i z j : Set.Ici (0 : ℝ)) : ℝ)) =
      Function.update (fun j => (b j : ℝ)) i (z : ℝ) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- **Proposition 2.1** (Krishna, p. 13). In a second-price sealed-bid auction with at least two
bidders it is a weakly dominant strategy to bid one's value: for every other strategy it is at
least as good at all values and all competing bids, and strictly better at some. The values can
have any joint distribution (the remark after the proof), so neither independence nor symmetry
matters. -/
theorem proposition_2_1 [Nontrivial ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) :
    (secondPriceGame S).IsDominantEq fun _ x => ⟨x, hV x.2⟩ := by
  intro i
  rw [IncompleteGame.isDominant_iff]
  refine ⟨fun x a b => ?_, fun α' hα' => ?_⟩
  · simp only [secondPriceGame, coe_update]
    exact secondPrice_payoff_le_self 0 _ i _ _
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hα'
    have hv : (0 : ℝ) ≤ t := hV t.2
    have hz : (0 : ℝ) ≤ α' t := (α' t).2
    have hne : ((α' t : Set.Ici (0 : ℝ)) : ℝ) ≠ t := fun h => ht (Subtype.ext h)
    refine ⟨fun _ => t, fun _ => ⟨((α' t : ℝ) + t) / 2, ?_⟩, ?_⟩
    · simp only [Set.mem_Ici]; linarith
    · simp only [secondPriceGame, coe_update]
      exact (secondPrice_payoff_lt_self hv hz hne i).ne

/-- Bidding one's value is the only strategy that is optimal at all values and competing bids, and
in particular the only dominant strategy. -/
theorem proposition_2_1_unique [Nontrivial ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) (i : ι) {α : V → Set.Ici (0 : ℝ)}
    (h : (secondPriceGame S).IsAlwaysOptimal i α) : α = fun x => ⟨x, hV x.2⟩ := by
  funext t
  by_contra ht
  have hv : (0 : ℝ) ≤ t := hV t.2
  have hz : (0 : ℝ) ≤ α t := (α t).2
  have hne : ((α t : Set.Ici (0 : ℝ)) : ℝ) ≠ t := fun h => ht (Subtype.ext h)
  have h1 := h (fun _ => t) (fun _ => ⟨((α t : ℝ) + t) / 2, by
    simp only [Set.mem_Ici]; linarith⟩) ⟨t, hv⟩
  simp only [secondPriceGame, coe_update] at h1
  exact absurd (secondPrice_payoff_lt_self hv hz hne i) (not_lt.2 h1)

/-- With one bidder, bidding one's value is not a dominant strategy in the sense of Appendix F: all
nonnegative bids win at the price `0`. This is why Proposition 2.1 needs `N ≥ 2`. -/
theorem proposition_2_1_one_bidder [Unique ι] {V : Set ℝ} (hV : V ⊆ Set.Ici 0)
    (S : SignalStructure fun _ : ι => V) (hne : V.Nonempty) :
    ¬ (secondPriceGame S).IsDominantEq fun _ x => ⟨x, hV x.2⟩ := by
  intro h
  obtain ⟨t₀, ht₀⟩ := hne
  have h1 := (IncompleteGame.isDominant_iff.1 (h default)).2
    (fun x => ⟨x + 1, by have : (0 : ℝ) ≤ x := hV x.2; simp only [Set.mem_Ici]; linarith⟩)
    (fun h => by
      have := congrArg Subtype.val (congrFun h ⟨t₀, ht₀⟩)
      simp at this)
  obtain ⟨x, a, hxa⟩ := h1
  have hr : ∀ b : ι → ℝ, highestRival b default = highestRival (fun _ => 0) default := fun b => by
    unfold highestRival
    congr 1
    funext j
    exact absurd (Unique.eq_default j.1) j.2
  have hw : ∀ b : ι → ℝ, 0 ≤ b default → winProb 0 b default = 1 := fun b hb =>
    winProb_of_forall_lt hb fun j hj => absurd (Unique.eq_default j) hj
  have hv : (0 : ℝ) ≤ x default := hV (x default).2
  refine hxa ?_
  simp only [secondPriceGame, coe_update, secondPrice_payoff, highestRival_update]
  rw [hw _ (by rw [Function.update_self]; linarith), hw _ (by rwa [Function.update_self])]

/-- Truthful bidding is always optimal, for every reserve price, all real values and all real bids
(bids below the reserve price stand for staying out). -/
theorem proposition_2_1_reserve [Nontrivial ι] (r : ℝ) (S : SignalStructure fun _ : ι => ℝ)
    (i : ι) : ((secondPrice ι r).game S).IsAlwaysOptimal i fun x => x :=
  fun x a b => secondPrice_payoff_le_self r a i (x i) b

/-- In a second-price auction a bidder's profit is bounded, whatever the others do. -/
theorem abs_secondPrice_payoff_le [Nontrivial ι] (r : ℝ) (b : ι → ℝ) (i : ι) (v : ℝ) :
    |(secondPrice ι r).payoff b i v| ≤ |v| + (|r| + |b i|) := by
  rw [secondPrice_payoff]
  by_cases h : i ∈ winners r b
  · have h1 := reserve_le_of_mem_winners h
    have h2 := highestRival_le_of_mem_winners h
    have h3 : |max r (highestRival b i)| ≤ |r| + |b i| := by
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [le_max_left r (highestRival b i), neg_abs_le r, abs_nonneg (b i)]
      · linarith [max_le h1 h2, le_abs_self (b i), abs_nonneg r]
    rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)).trans ?_
    exact (abs_sub _ _).trans (by linarith)
  · rw [winProb_of_notMem h, zero_mul, abs_zero]
    positivity

/-- Interim payoffs exist in a second-price auction, for all measurable strategies and all joint
distributions of the values. -/
theorem secondPrice_interimIntegrable [Nontrivial ι] (r : ℝ) (S : SignalStructure fun _ : ι => ℝ)
    {β : ι → ℝ → ℝ} (hβ : ∀ j, Measurable (β j)) :
    ((secondPrice ι r).game S).InterimIntegrable β := by
  intro i t b
  have hK := (S.post_spec i).markov
  have : IsProbabilityMeasure ((((secondPrice ι r).game S).post i) t) := hK.isProbabilityMeasure t
  have h0 : Measurable fun y : ι → ℝ => (fun j => β j (y j) : ι → ℝ) :=
    measurable_pi_iff.2 fun j => (hβ j).comp (measurable_pi_apply j)
  have hplay : Measurable fun y : ι → ℝ => Function.update (fun j => β j (y j)) i b :=
    measurable_update_left.comp h0
  have hi : Measurable fun y : ι → ℝ => y i := measurable_pi_apply i
  have hm := ((secondPrice_isMeasurable (ι := ι) r).payoff i).comp (hplay.prodMk hi)
  refine Integrable.of_bound (C := |t| + (|r| + |b|)) hm.aestronglyMeasurable ?_
  filter_upwards [(S.post_spec i).own t] with y hy
  have h := abs_secondPrice_payoff_le r (Function.update (fun j => β j (y j)) i b) i (y i)
  have e : |y i| = |t| := by rw [hy]
  rw [Function.update_self, e] at h
  exact h

/-- **Proposition 2.1**, consequence: whatever the joint distribution of the values and the reserve
price, truthful bidding is an ex post equilibrium, and in particular a Bayesian-Nash equilibrium,
against all real bids. -/
theorem proposition_2_1_exPost [Nontrivial ι] (r : ℝ) (S : SignalStructure fun _ : ι => ℝ) :
    ((secondPrice ι r).game S).IsExPost fun _ x => x :=
  (IncompleteGame.noRegret_of_isAlwaysOptimal fun i => proposition_2_1_reserve r S i).isExPost
    (secondPrice_interimIntegrable r S fun _ => measurable_id)

/-- **Proposition 2.1** in the symmetric model: `β^II(x) = x` is a symmetric equilibrium of the
second-price auction. -/
theorem proposition_2_1_symmetricEq [Nontrivial ι] (r : ℝ) (D : ValueDist) :
    (secondPrice ι r).IsSymmetricEq D fun x => x :=
  fun i t _ b => (proposition_2_1_exPost r (iidSignals ι D)).1 i t b

/-! ### The expected payment -/

/-- The highest of the rivals' values has the law of `Y₁^{(N-1)}`. -/
theorem map_highestRival (D : ValueDist) (i : ι) :
    (Measure.pi fun _ : ι => D.law).map (fun y => highestRival y i) =
      orderStatLaw D.law (Fintype.card ι - 1) 1 := by
  have := D.isProbabilityMeasure_law
  have h1 := (measurePreserving_own_others (fun _ : ι => D.law) i).map_eq
  have h2 : Measurable fun y : ι → ℝ => (y i, fun j : {j // j ≠ i} => y j) :=
    (measurePreserving_own_others (fun _ : ι => D.law) i).measurable
  have h3 : (Measure.pi fun _ : ι => D.law).map (fun y => fun j : {j // j ≠ i} => y j) =
      Measure.pi fun _ : {j // j ≠ i} => D.law := by
    have := congrArg (Measure.map Prod.snd) h1
    rwa [Measure.map_map measurable_snd h2, Measure.map_snd_prod, measure_univ, one_smul] at this
  have h4 : Measurable fun y : ι → ℝ => fun j : {j // j ≠ i} => y j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← map_orderStat_pi (ι := {j // j ≠ i}) D.law (by simp) 1, ← h3,
    Measure.map_map (measurable_orderStat 1) h4]
  rfl

/-- **(2.1)** (Krishna, p. 13): when everybody bids his value in a second-price auction, the
expected payment of a bidder with value `x`, that is, the expectation over the others' values of
what he pays, ties included, is

`m^II(x) = Prob[Win] × E[second-highest value | x is the highest value] = G(x) E[Y₁ | Y₁ < x]`,

where `G = F^{N-1}` is the distribution function of the highest of the other `N - 1` values. -/
theorem equation_2_1 [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x =
      D.F x ^ (Fintype.card ι - 1) *
        ∫ y, y ∂(ProbabilityTheory.cond (orderStatLaw D.law (Fintype.card ι - 1) 1)
          (Set.Iio x)) := by
  have := D.isProbabilityMeasure_law
  have hatom := D.noAtoms_law
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  have hpos : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, 0 ≤ y j :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law)
      (D.ae_mem_openSupport.mono fun y hy => hy.1.le)
  -- the payment is `Y₁` on the event `Y₁ < x`
  have h1 : (fun y : ι → ℝ => (secondPrice ι 0).payment (Function.update (fun j => y j) i x) i)
      =ᵐ[Measure.pi fun _ : ι => D.law]
        fun y => (Set.Iio x).indicator (fun t => t) (highestRival y i) := by
    filter_upwards [winProb_ae_eq_indicator (β := fun _ y => y) (μ := fun _ : ι => D.law) (i := i)
      hx (fun j _ => by simp), hpos] with y hy hy0
    rw [secondPrice_payment, hy, highestRival_update]
    have h0 : max 0 (highestRival (fun j => y j) i) = highestRival y i := by
      obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
      exact max_eq_right (hj ▸ hy0 j)
    rw [h0]
    by_cases h : highestRival y i < x
    · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → y j < x} from
        (highestRival_lt_iff y i x).1 h), Set.indicator_of_mem (Set.mem_Iio.2 h), one_mul]
    · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → y j < x} from
        fun h' => h ((highestRival_lt_iff y i x).2 h')), zero_mul,
        Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio x from h)]
  unfold Format.interimPayment
  rw [integral_congr_ae h1,
    ← integral_map (f := (Set.Iio x).indicator fun t => t) (measurable_highestRival i).aemeasurable
      (measurable_id.indicator measurableSet_Iio).aestronglyMeasurable,
    map_highestRival, integral_indicator measurableSet_Iio, ← highestDist_law D hN,
    ← highestDist_F D hN]
  rcases hx.eq_or_lt with h | h
  · rw [← h, ValueDist.F_zero, zero_mul]
    have h0 : (highestDist D (Fintype.card ι - 1) hN).law (Set.Iio 0) = 0 :=
      measure_mono_null Set.Iio_subset_Iic_self (by
        rw [ValueDist.law_Iic, ValueDist.F_zero, ENNReal.ofReal_zero])
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
  · rw [← condMean_mul_eq_setIntegral _ h, ValueDist.condMeanBelow_eq_cond _ hx]

/-- (2.1) in terms of the strategy (2.4): `m^II(x) = G(x) β^I(x)`. -/
theorem equation_2_1_bid [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ y => y) i x =
      D.F x ^ (Fintype.card ι - 1) * firstPriceBid D (Fintype.card ι) x :=
  equation_2_1 D i hx

/-- The first factor in (2.1): with truthful bids, `Prob[Win] = G(x)`. -/
theorem equation_2_1_winChance (D : ValueDist) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    winChance 0 (fun _ => D.law) (fun _ y => y) i x = D.F x ^ (Fintype.card ι - 1) :=
  winChance_symmetric (β := fun y => y) (fun _ _ _ _ h => h) i hx hx.1

/-- The symmetric equilibrium of the second-price auction is efficient. -/
theorem secondPrice_isEfficient [Nonempty ι] (D : ValueDist) :
    (secondPrice ι 0).IsEfficient (fun _ => D.law) fun _ x => x :=
  Format.isEfficient_of_strictMonoOn (β := fun y => y) (fun _ _ _ _ h => h) fun _ hx => hx.1.le

end Krishna.PrivateValues
