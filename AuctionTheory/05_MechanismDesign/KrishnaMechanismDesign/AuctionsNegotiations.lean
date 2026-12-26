/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.OptimalSymmetric

/-!
# Auctions versus negotiations

Krishna, *Auction Theory*, §5.2.3 (pp. 73-74).

* `offerMechanism p`: a take-it-or-leave-it offer of `p` to a single buyer, who can accept or
  reject. `offerMechanism_dominant`: accepting iff the value is at least `p` is optimal.
* `equation_5_17`: the offer `r* = ψ⁻¹(0)` is an optimal way of selling to one buyer, and its
  expected revenue is `E[max {ψ(X₁), 0}] = r* (1 - F(r*))`.
* `equation_5_18`: the expected revenue of the second-price auction without a reserve price is
  `E[max {ψ(X₁), …, ψ(X_N)}]`; `equation_5_18_two` is the case of two buyers.
* `claim_5_auction_vs_negotiation`: (5.18) exceeds (5.17). The auction with one more buyer and no
  reserve price is better than every way of selling to one buyer.
  `claim_5_conditional_accept`, `claim_5_conditional_reject`: the two conditional comparisons.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

/-! ### One buyer -/

/-- **p. 73** (Krishna): a take-it-or-leave-it offer at the price `p` to a single buyer. The
messages are `true` (accept) and `false` (reject). -/
def offerMechanism (p : ℝ) : Mechanism fun _ : Fin 1 => Bool where
  alloc b i := if b i then 1 else 0
  pay b i := if b i then p else 0

/-- Accept the offer iff the value is at least `p`. -/
noncomputable def acceptRule (p : ℝ) : ∀ _ : Fin 1, ℝ → Bool := fun _ x => decide (p ≤ x)

/-- **p. 73** (Krishna): accepting iff the value is at least `p` is optimal for the buyer; and the
buyer's payoff is `max {x - p, 0}`. -/
theorem offerMechanism_dominant (E : Env (Fin 1)) (p : ℝ) :
    (offerMechanism p).IsEquilibrium E (acceptRule p) ∧ ∀ i x,
      (offerMechanism p).interimPayoff E (acceptRule p) i x (acceptRule p i x) = max (x - p) 0 := by
  have := E.isProbabilityMeasure_prior
  have h : ∀ i x b, (offerMechanism p).interimPayoff E (acceptRule p) i x b =
      if b then x - p else 0 := fun i x b => by
    cases b <;> simp [Mechanism.interimPayoff, offerMechanism]
  have h2 : ∀ i x, (offerMechanism p).interimPayoff E (acceptRule p) i x (acceptRule p i x) =
      max (x - p) 0 := fun i x => by
    rw [h, acceptRule]
    by_cases hx : p ≤ x
    · simp [hx]
    · simp [hx, (not_le.1 hx).le]
  refine ⟨fun i x _ b => ?_, h2⟩
  rw [h2, h]
  cases b
  · simp
  · simp

/-- The offer at the price `p ≥ 0` has the outcome of a second-price auction with the reserve price
`p` and a single bidder. -/
theorem offerMechanism_direct {p : ℝ} (hp : 0 ≤ p) :
    (offerMechanism p).direct (acceptRule p) = secondPriceDirect (Fin 1) p := by
  have hw : ∀ x : Fin 1 → ℝ, ∀ i, winProb p x i = if p ≤ x i then 1 else 0 := fun x i => by
    split_ifs with h
    · exact winProb_of_forall_lt h fun j hj => absurd (Subsingleton.elim j i) hj
    · exact winProb_of_lt_reserve (not_le.1 h)
  have hm : ∀ x : Fin 1 → ℝ, ∀ i, max p (highestRival x i) = p := fun x i =>
    max_eq_left ((highestRival_le_iff_of_nonneg hp).2 fun j hj =>
      absurd (Subsingleton.elim j i) hj)
  have h1 : ∀ x i, ((offerMechanism p).direct (acceptRule p)).Q x i =
      (secondPriceDirect (Fin 1) p).Q x i := fun x i => by
    rw [secondPriceDirect_Q, hw]
    simp [Mechanism.direct, offerMechanism, acceptRule]
  have h2 : ∀ x i, ((offerMechanism p).direct (acceptRule p)).M x i =
      (secondPriceDirect (Fin 1) p).M x i := fun x i => by
    rw [secondPriceDirect_M, hw, hm]
    simp [Mechanism.direct, offerMechanism, acceptRule]
  have h3 := funext fun x => funext (h1 x)
  have h4 := funext fun x => funext (h2 x)
  calc (offerMechanism p).direct (acceptRule p)
      = ⟨((offerMechanism p).direct (acceptRule p)).Q,
          ((offerMechanism p).direct (acceptRule p)).M⟩ := rfl
    _ = secondPriceDirect (Fin 1) p := by rw [h3, h4]

/-- The expected revenue from the offer is `p (1 - F(p))`. -/
theorem offerMechanism_revenue (D : ValueDist) (p : ℝ) :
    ((offerMechanism p).direct (acceptRule p)).revenue (Env.ofDists fun _ => D) =
      p * (1 - D.F p) := by
  have := (Env.ofDists fun _ : Fin 1 => D).isProbabilityMeasure_prior
  have h : ∀ z, ((offerMechanism p).direct (acceptRule p)).m (Env.ofDists fun _ => D) 0 z =
      (Set.Ici p).indicator (fun _ => p) z := fun z => by
    by_cases hz : p ≤ z <;>
      simp [DirectMechanism.m, Mechanism.direct, offerMechanism, acceptRule, hz]
  rw [DirectMechanism.revenue, Fin.sum_univ_one]
  simp only [h]
  rw [integral_indicator_const _ measurableSet_Ici]
  change D.law.real (Set.Ici p) • p = _
  rw [D.law_real_Ici, smul_eq_mul, mul_comm]

variable {D : ValueDist}

theorem integrable_max_virtualValue (hD : Integrable (fun x => x) D.law) (c : ℝ) :
    Integrable (fun x => max c (virtualValue D x)) D.law := by
  have := D.isProbabilityMeasure_law
  exact (integrable_const c).sup (integrable_virtualValue D hD)

/-- **(5.17)** (Krishna, p. 73): with a single buyer the take-it-or-leave-it offer at
`r* = ψ⁻¹(0)` is an optimal mechanism. Its expected revenue is `E[max {ψ(X₁), 0}]`, which is an
upper bound for the expected revenue of every equilibrium of every mechanism in which the buyer does
not lose by participating. -/
theorem equation_5_17 (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    IsOptimal (fun _ : Fin 1 => D)
        ((offerMechanism (reservePrice D)).direct (acceptRule (reservePrice D))) ∧
      reservePrice D * (1 - D.F (reservePrice D)) = ∫ x, max (virtualValue D x) 0 ∂D.law ∧
      ∀ K, Admissible (fun _ : Fin 1 => D) K →
        K.revenue (Env.ofDists fun _ => D) ≤ ∫ x, max (virtualValue D x) 0 ∂D.law := by
  have := (Env.ofDists fun _ : Fin 1 => D).prob
  have hr := (reservePrice_spec D hD).1.1.le
  obtain ⟨h1, h2⟩ := proposition_5_4 (ι := Fin 1) hD hR
  have h3 : ∫ x, maxVirtual (fun _ : Fin 1 => D) x ∂(Env.ofDists fun _ => D).prior =
      ∫ x, max (virtualValue D x) 0 ∂D.law := by
    have h4 : ∀ x : Fin 1 → ℝ, maxVirtual (fun _ => D) x = max (virtualValue D (x 0)) 0 :=
      fun x => by
        refine le_antisymm (maxVirtual_le (le_max_right _ _) fun i => ?_)
          (max_le (le_maxVirtual (fun _ => D) x 0) (maxVirtual_nonneg _ x))
        rw [Subsingleton.elim i 0]
        exact le_max_left _ _
    simp only [h4]
    have := D.isProbabilityMeasure_law
    exact integral_comp_eval (μ := (Env.ofDists fun _ : Fin 1 => D).μ) (i := 0)
      ((integrable_virtualValue D hD).sup (integrable_const 0)).aestronglyMeasurable
  rw [offerMechanism_direct hr]
  refine ⟨h1, ?_, fun K hK => ?_⟩
  · rw [← h3, ← h2, ← offerMechanism_direct hr, offerMechanism_revenue]
  · rw [← h3, ← h2]
    exact h1.revenue_le K hK

/-! ### The second-price auction without a reserve price -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **(5.18)** (Krishna, p. 73), for any number of buyers: in the regular symmetric case the
expected revenue of the second-price auction without a reserve price is
`E[max {ψ(X₁), …, ψ(X_N)}]`. -/
theorem equation_5_18 [Nonempty ι] (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    (secondPrice ι 0).expRevenue (fun _ => D.law) (fun _ x => x) =
      ∫ x, orderStat 1 (fun i => virtualValue D (x i)) ∂(Env.ofDists fun _ : ι => D).prior := by
  rw [← secondPriceDirect_revenue (D := fun _ => D) (fun _ => hD) le_rfl]
  have hadm := secondPriceDirect_admissible (fun _ : ι => D) le_rfl
  have h0 : ∀ i, (secondPriceDirect ι 0).m (Env.ofDists fun _ => D) i 0 = 0 := fun i => by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    have h := secondPriceDirect_M_mem le_rfl (Function.update y i 0) i
    rw [Function.update_self, mul_zero] at h
    exact le_antisymm h.2 h.1
  rw [equation_5_12 (fun _ => hD) hadm.regular hadm.measurable hadm.feasible hadm.ic,
    Finset.sum_eq_zero fun i _ => h0 i, zero_add]
  refine integral_congr_ae ((ae_posSupport fun _ : ι => D).mono fun x hx => ?_)
  have h1 : ∀ i, virtualValue D (x i) * winProb 0 x i =
      orderStat 1 (fun i => virtualValue D (x i)) * winProb 0 x i := fun i => by
    by_cases h : i ∈ winners 0 x
    · rw [orderStat_one_eq_of_forall_le (x := fun i => virtualValue D (x i)) fun j =>
        (hR.strictMonoOn.le_iff_le (hx j) (hx i)).2 ((mem_winners.1 h).2 j)]
    · rw [winProb_of_notMem h, mul_zero, mul_zero]
  change ∑ i, virtualValue D (x i) * winProb 0 x i = _
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum,
    sum_winProb ⟨Classical.arbitrary ι, (hx _).1.le⟩, mul_one]

/-- For two buyers, an expectation of a function of the values as an iterated integral. -/
theorem integral_prior_two {h : ℝ → ℝ → ℝ}
    (hh : Integrable (fun x : Fin 2 → ℝ => h (x 0) (x 1)) (Env.ofDists fun _ => D).prior)
    (hm : ∀ z, AEStronglyMeasurable (h z) D.law) :
    Integrable (fun z => ∫ t, h z t ∂D.law) D.law ∧
      ∫ x, h (x 0) (x 1) ∂(Env.ofDists fun _ : Fin 2 => D).prior =
        ∫ z, ∫ t, h z t ∂D.law ∂D.law := by
  have := (Env.ofDists fun _ : Fin 2 => D).prob
  have h1 := (Env.ofDists fun _ : Fin 2 => D).integral_update 0 hh
  have h2 : ∀ z, ∫ y : Fin 2 → ℝ, h (Function.update y 0 z 0) (Function.update y 0 z 1)
      ∂(Env.ofDists fun _ => D).prior = ∫ t, h z t ∂D.law := fun z => by
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    exact integral_comp_eval (μ := (Env.ofDists fun _ : Fin 2 => D).μ) (i := 1) (hm z)
  simp only [h2] at h1
  exact h1

theorem integrable_max_two (hD : Integrable (fun x => x) D.law) :
    Integrable (fun x : Fin 2 → ℝ => max (virtualValue D (x 0)) (virtualValue D (x 1)))
      (Env.ofDists fun _ => D).prior := by
  have := (Env.ofDists fun _ : Fin 2 => D).prob
  have h : ∀ i, Integrable (fun x : Fin 2 → ℝ => virtualValue D (x i))
      (Env.ofDists fun _ => D).prior := fun i =>
    (measurePreserving_eval (Env.ofDists fun _ : Fin 2 => D).μ i).integrable_comp_of_integrable
      (integrable_virtualValue D hD)
  exact (h 0).sup (h 1)

/-- **(5.18)** (Krishna, p. 73): with two buyers the expected revenue of the second-price auction
without a reserve price is `E[max {ψ(X₁), ψ(X₂)}]`. -/
theorem equation_5_18_two (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    (secondPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ x => x) =
      ∫ x, max (virtualValue D (x 0)) (virtualValue D (x 1))
        ∂(Env.ofDists fun _ : Fin 2 => D).prior := by
  rw [equation_5_18 hD hR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine le_antisymm ((orderStat_one_le_iff _ _).2 fun i => ?_)
    (max_le (le_orderStat_one (fun i => virtualValue D (x i)) 0)
      (le_orderStat_one (fun i => virtualValue D (x i)) 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- For every value `z` of buyer 1 in the interior of the support, the second buyer raises the
expected virtual valuation of the winner strictly above that from the offer. -/
theorem max_lt_integral_max (hD : Integrable (fun x => x) D.law) (hR : Regular D) {z : ℝ}
    (hz : z ∈ openSupport D.ω) :
    max (virtualValue D z) 0 < ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law := by
  have := D.isProbabilityMeasure_law
  set c := virtualValue D z with hc
  have hi := integrable_max_virtualValue hD c
  have hψ := integrable_virtualValue D hD
  have hstrict : ∀ {g : ℝ → ℝ}, Integrable g D.law → (∀ t, g t ≤ max c (virtualValue D t)) →
      0 < D.law {t | g t < max c (virtualValue D t)} →
      ∫ t, g t ∂D.law < ∫ t, max c (virtualValue D t) ∂D.law := fun {g} hg hle hpos => by
    refine lt_of_le_of_ne (integral_mono hg hi hle) fun heq => ?_
    have h := (integral_eq_iff_of_ae_le hg hi (Filter.Eventually.of_forall hle)).1 heq
    refine hpos.ne' (measure_mono_null (fun t ht => ?_) (ae_iff.1 h))
    exact (ne_of_lt ht)
  refine max_lt ?_ ?_
  · have h1 := hstrict (integrable_const c) (fun t => le_max_left _ _) ?_
    · simpa using h1
    · refine lt_of_lt_of_le (?_ : 0 < D.law (Set.Ioi z)) (measure_mono_ae ?_)
      · refine (ENNReal.toReal_pos_iff.1 ?_).1
        rw [← measureReal_def, D.law_real_Ioi]
        exact D.one_sub_F_pos hz.2
      · filter_upwards [D.ae_mem_openSupport] with t ht hzt
        exact lt_max_of_lt_right (hR hz ht hzt)
  · have h1 := hstrict hψ (fun t => le_max_right _ _) ?_
    · rwa [equation_5_11 D hD] at h1
    · refine lt_of_lt_of_le (?_ : 0 < D.law (Set.Iio z)) (measure_mono_ae ?_)
      · refine (ENNReal.toReal_pos_iff.1 ?_).1
        rw [← measureReal_def, D.law_real_Iio]
        exact D.F_pos hz.1
      · filter_upwards [D.ae_mem_openSupport] with t ht hzt
        exact lt_max_of_lt_left (hR ht hz hzt)

/-- On every event about `X₁` with positive probability, the expectation of
`max {ψ(X₁), ψ(X₂)}` exceeds that of `max {ψ(X₁), 0}`. -/
theorem setIntegral_max_lt (hD : Integrable (fun x => x) D.law) (hR : Regular D) {S : Set ℝ}
    (hpos : 0 < D.law S) :
    ∫ z in S, max (virtualValue D z) 0 ∂D.law <
      ∫ z in S, ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law ∂D.law := by
  have := D.isProbabilityMeasure_law
  have h1 : Integrable (fun z => max (virtualValue D z) 0) D.law :=
    (integrable_virtualValue D hD).sup (integrable_const 0)
  have h2 := (integral_prior_two (D := D)
    (h := fun z t => max (virtualValue D z) (virtualValue D t)) (integrable_max_two hD)
    fun z => (integrable_max_virtualValue hD _).aestronglyMeasurable).1
  have hae : ∀ᵐ z ∂(D.law.restrict S), max (virtualValue D z) 0 <
      ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law :=
    ae_restrict_of_ae (D.ae_mem_openSupport.mono fun z hz => max_lt_integral_max hD hR hz)
  refine lt_of_le_of_ne (integral_mono_ae h1.integrableOn h2.integrableOn
    (hae.mono fun z hz => hz.le)) fun heq => ?_
  have h3 := (integral_eq_iff_of_ae_le h1.integrableOn h2.integrableOn
    (hae.mono fun z hz => hz.le)).1 heq
  have h4 : ∀ᵐ _ ∂(D.law.restrict S), False := (hae.and h3).mono fun z hz => hz.1.ne hz.2
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h4
  exact hpos.ne' h4

/-- **p. 74** (Krishna), the event that buyer 1 accepts the offer, `X₁ ≥ r*`, or equivalently
`ψ(X₁) ≥ 0`: the auction does better on it. Both sides are multiplied by the probability of the
event, which is positive. -/
theorem claim_5_conditional_accept (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    0 < D.law (Set.Ici (reservePrice D)) ∧
      (∀ x ∈ posSupport D.ω, x ∈ Set.Ici (reservePrice D) ↔ 0 ≤ virtualValue D x) ∧
      ∫ z in Set.Ici (reservePrice D), max (virtualValue D z) 0 ∂D.law =
        ∫ z in Set.Ici (reservePrice D), virtualValue D z ∂D.law ∧
      ∫ z in Set.Ici (reservePrice D), max (virtualValue D z) 0 ∂D.law <
        ∫ z in Set.Ici (reservePrice D),
          ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law ∂D.law := by
  have hr := (reservePrice_spec D hD).1
  have hpos : 0 < D.law (Set.Ici (reservePrice D)) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    rw [← measureReal_def, D.law_real_Ici]
    exact D.one_sub_F_pos hr.2
  refine ⟨hpos, fun x hx => (virtualValue_nonneg_iff hD hR hx).symm, ?_,
    setIntegral_max_lt hD hR hpos⟩
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae D.ae_mem_openSupport, ae_restrict_mem measurableSet_Ici]
    with z hz hzr
  exact max_eq_left ((virtualValue_nonneg_iff hD hR (openSupport_subset_posSupport _ hz)).2 hzr)

/-- **p. 74** (Krishna), the event that buyer 1 rejects the offer, `X₁ < r*`: the offer earns
nothing on it, and the auction earns a positive amount in terms of virtual valuations. -/
theorem claim_5_conditional_reject (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    0 < D.law (Set.Iio (reservePrice D)) ∧
      ∫ z in Set.Iio (reservePrice D), max (virtualValue D z) 0 ∂D.law = 0 ∧
      0 < ∫ z in Set.Iio (reservePrice D),
          ∫ t, max (virtualValue D z) (virtualValue D t) ∂D.law ∂D.law := by
  have hr := (reservePrice_spec D hD).1
  have hpos : 0 < D.law (Set.Iio (reservePrice D)) := by
    refine (ENNReal.toReal_pos_iff.1 ?_).1
    rw [← measureReal_def, D.law_real_Iio]
    exact D.F_pos hr.1
  have h0 : ∫ z in Set.Iio (reservePrice D), max (virtualValue D z) 0 ∂D.law = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae D.ae_mem_openSupport, ae_restrict_mem measurableSet_Iio]
      with z hz hzr
    refine max_eq_right (le_of_lt ?_)
    by_contra h
    exact absurd ((virtualValue_nonneg_iff hD hR (openSupport_subset_posSupport _ hz)).1
      (not_lt.1 h)) (not_le.2 hzr)
  exact ⟨hpos, h0, h0 ▸ setIntegral_max_lt hD hR hpos⟩

/-- **p. 74** (Krishna): (5.18) exceeds (5.17). The second-price auction with two buyers and no
reserve price has a higher expected revenue than every incentive compatible and individually
rational mechanism for a single buyer, in particular than the optimal take-it-or-leave-it offer. -/
theorem claim_5_auction_vs_negotiation (hD : Integrable (fun x => x) D.law) (hR : Regular D) :
    ∫ x, max (virtualValue D x) 0 ∂D.law <
        ∫ x, max (virtualValue D (x 0)) (virtualValue D (x 1))
          ∂(Env.ofDists fun _ : Fin 2 => D).prior ∧
      ∀ K, Admissible (fun _ : Fin 1 => D) K → K.revenue (Env.ofDists fun _ => D) <
        (secondPrice (Fin 2) 0).expRevenue (fun _ => D.law) (fun _ x => x) := by
  have := D.isProbabilityMeasure_law
  have h1 : ∫ x, max (virtualValue D x) 0 ∂D.law <
      ∫ x, max (virtualValue D (x 0)) (virtualValue D (x 1))
        ∂(Env.ofDists fun _ : Fin 2 => D).prior := by
    rw [(integral_prior_two (D := D)
      (h := fun z t => max (virtualValue D z) (virtualValue D t)) (integrable_max_two hD)
      fun z => (integrable_max_virtualValue hD _).aestronglyMeasurable).2]
    have := setIntegral_max_lt hD hR (S := Set.univ) (by simp)
    simpa only [Measure.restrict_univ] using this
  refine ⟨h1, fun K hK => ?_⟩
  rw [equation_5_18_two hD hR]
  exact ((equation_5_17 hD hR).2.2 K hK).trans_lt h1

end Krishna.MechanismDesign
