/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.FirstPriceAuction

/-!
# The all-pay auction (Problem 3.6 (a))

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 3.6, Problem (a) (p. 75). The
buyers' types have the same distribution function `F` on `[lo, hi]`, `lo ≥ 0`, and there are `N ≥ 2`
buyers. The highest bidder gets the good and all bidders pay their bids.

* `problem_3_a_necessary`: by revenue equivalence, in every Bayesian Nash equilibrium that gives the
  good to the highest type, type `x` bids `x F(x)^(N-1) - ∫_lo^x F(t)^(N-1) dt`.
* `problem_3_a_equilibrium`: these bids form an equilibrium, against all other bids, and the highest
  type wins. `problem_3_a_revenue`: the expected revenue is that of the second-price auction.
* `problem_3_a_uniform`: with two buyers and uniform values on `[0, 1]` the bid is `x^2 / 2`.

A negative bid never wins and pays nothing. The lowest type wins with probability zero, and so it
may make any bid that is not positive.
-/

namespace Borgers.BayesianExamples

open MeasureTheory Filter Topology
open MWG.MechanismDesign (TypeDensity)
open Krishna.MechanismDesign (ofFormat)
open Krishna.PrivateValues (Format winProb secondPrice)

/-- The all-pay auction: the highest bidder gets the good, and every bidder pays his bid. Negative
bids never win, and nothing is paid for them. -/
def allPayAuction (ι : Type*) : Format ι where
  reserve := 0
  payWin b i := max (b i) 0
  payLose b i := max (b i) 0

variable {D₀ : TypeDensity} {N : ℕ}

/-- The equilibrium bid in the all-pay auction, `β(x) = x F(x)^(N-1) - ∫_lo^x F(t)^(N-1) dt`. -/
noncomputable def allPayBid (D₀ : TypeDensity) (N : ℕ) (x : ℝ) : ℝ :=
  x * rivalPower D₀ N x - ∫ t in D₀.lo..x, rivalPower D₀ N t

theorem allPayBid_continuous (D₀ : TypeDensity) (N : ℕ) : Continuous (allPayBid D₀ N) :=
  (continuous_id.mul (rivalPower_continuous D₀ N)).sub
    (intervalIntegral.continuous_primitive (rivalPower_intervalIntegrable D₀ N) D₀.lo)

theorem allPayBid_lo (hN : 2 ≤ N) : allPayBid D₀ N D₀.lo = 0 := by
  rw [allPayBid, rivalPower_lo hN, intervalIntegral.integral_same]; ring

theorem allPayBid_strictMonoOn (hN : 2 ≤ N) (h0 : 0 ≤ D₀.lo) :
    StrictMonoOn (allPayBid D₀ N) (Set.Icc D₀.lo D₀.hi) := fun a ha b hb hab => by
  have h1 := (rivalPower_integral_bounds hN ha hb hab).2
  rw [← rivalPower_integral_sub D₀ N D₀.lo] at h1
  have h2 := mul_nonneg (h0.trans ha.1)
    (sub_nonneg.2 ((rivalPower_strictMonoOn (D₀ := D₀) hN).monotoneOn ha hb hab.le))
  simp only [allPayBid]
  linarith

theorem allPayBid_nonneg (hN : 2 ≤ N) (h0 : 0 ≤ D₀.lo) {x : ℝ} (hx : x ∈ Set.Icc D₀.lo D₀.hi) :
    0 ≤ allPayBid D₀ N x := by
  rw [← allPayBid_lo (D₀ := D₀) hN]
  exact (allPayBid_strictMonoOn hN h0).monotoneOn (lo_mem D₀) hx hx.1

theorem allPayBid_separates (hN : 2 ≤ N) (h0 : 0 ≤ D₀.lo) :
    Separates (allPayBid D₀ N) (Set.Icc D₀.lo D₀.hi) 0 D₀.lo :=
  ⟨fun _ hx => ⟨fun _ => hx.1, fun _ => allPayBid_nonneg hN h0 hx⟩,
    fun _ hx _ hy _ h => allPayBid_strictMonoOn hN h0 hx hy h⟩

variable {ι : Type*} [Fintype ι]

theorem allPayAuction_payment (b : ι → ℝ) (i : ι) :
    (allPayAuction ι).payment b i = max (b i) 0 := by
  simp only [Format.payment, allPayAuction]; ring

omit [Fintype ι] in
theorem allPayAuction_isMeasurable : (allPayAuction ι).IsMeasurable :=
  ⟨fun i => (measurable_pi_apply i).max measurable_const,
    fun i => (measurable_pi_apply i).max measurable_const⟩

variable [DecidableEq ι]

/-- The payoff of a bid in the all-pay auction: the value times the probability of winning, less the
bid. -/
theorem allPay_interimPayoff (D : ι → TypeDensity) {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (i : ι) (x b : ℝ) : (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x b =
      x * (∫ y, winProb 0 (Function.update (fun j => β j (y j)) i b) i ∂prior D) - max b 0 := by
  have := isProbabilityMeasure_prior D
  have hm : Measurable fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i b) i :=
    (Krishna.PrivateValues.measurable_winProb 0 i).comp (((measurable_replace i).comp
      measurable_prodMk_left).comp (measurable_pi_iff.2 fun j =>
        (hβ j).comp (measurable_pi_apply j)))
  have h1 : Integrable (fun y : ι → ℝ => winProb 0 (Function.update (fun j => β j (y j)) i b) i)
      (prior D) := Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Krishna.PrivateValues.winProb_nonneg _ _ _)]
    exact Krishna.PrivateValues.winProb_le_one _ _ _)
  have h2 : (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x b =
      ∫ y, (x * winProb 0 (Function.update (fun j => β j (y j)) i b) i - max b 0) ∂prior D := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change winProb 0 _ i * x - (allPayAuction ι).payment _ i = _
    rw [allPayAuction_payment, Function.update_self]
    ring
  rw [h2, integral_sub (h1.const_mul x) (integrable_const _), integral_const_mul]
  simp

/-- A nonpositive bid has a nonnegative payoff for a buyer with a nonnegative value. -/
theorem allPay_payoff_zero_nonneg (D : ι → TypeDensity) {β : ι → ℝ → ℝ}
    (hβ : ∀ i, Measurable (β i)) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x 0 := by
  rw [allPay_interimPayoff D hβ, max_self, sub_zero]
  exact mul_nonneg hx (winChance_mem D 0 hβ i 0).1

/-- The direct mechanism of an equilibrium of the all-pay auction is a feasible auction, with
interim payments `max(β_i(x), 0)`. -/
theorem allPay_isFeasible {D : ι → TypeDensity} (h0 : ∀ i, 0 ≤ (D i).lo) {β : ι → ℝ → ℝ}
    (hβ : ∀ i, Measurable (β i)) (h : (ofFormat (allPayAuction ι)).IsEquilibrium (env D) β) :
    IsFeasibleAuction D (auctionMechanism (allPayAuction ι) β) ∧
      ∀ i x, (auctionMechanism (allPayAuction ι) β).T D i x = max (β i x) 0 := by
  have := isProbabilityMeasure_prior D
  have hpos : ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi,
      0 ≤ (ofFormat (allPayAuction ι)).interimPayoff (env D) β i x (β i x) := fun i x hx =>
    (allPay_payoff_zero_nonneg D hβ i ((h0 i).trans hx.1)).trans (h i x hx 0)
  have hA : (auctionMechanism (allPayAuction ι) β).IsAdmissible D := by
    refine auctionMechanism_isAdmissible allPayAuction_isMeasurable hβ
      (B := ∑ j, (D j).hi) fun i x hx b hb => ?_
    have h1 := hpos i x hx
    rw [allPay_interimPayoff D hβ] at h1
    have h2 := winChance_mem D 0 hβ i (β i x)
    have h3 : x * (∫ y, winProb 0 (Function.update (fun j => β j (y j)) i (β i x)) i
        ∂prior D) ≤ x := mul_le_of_le_one_right ((h0 i).trans hx.1) h2.2
    rw [allPayAuction_payment, hb, abs_of_nonneg (le_max_right _ _)]
    have h4 : (D i).hi ≤ ∑ j, (D j).hi := Finset.single_le_sum
      (f := fun j => (D j).hi) (fun j _ => (h0 j).trans (D j).lo_lt_hi.le) (Finset.mem_univ i)
    linarith [hx.2]
  refine ⟨⟨hA, fun θ _ => winProb_mem_saleAlloc _ _, isIC_of_isEquilibrium hA h,
    DirectMechanism.isIR_iff_forall.2 fun i x hx => ?_⟩, fun i x => ?_⟩
  · rw [auctionMechanism_U hA i hx]
    exact hpos i x hx
  · have h1 : ∀ y : ι → ℝ, (auctionMechanism (allPayAuction ι) β).t (Function.update y i x) i =
        max (β i x) 0 := fun y => by
      change (allPayAuction ι).payment _ i = _
      rw [allPayAuction_payment, Function.update_self]
    simp only [DirectMechanism.T, h1]
    simp

variable [Nontrivial ι]

/-- **Problem 3.6 (a)** (Börgers, p. 75), the bids. Let `β` be a Bayesian Nash equilibrium of the
all-pay auction with `N ≥ 2` symmetric buyers in which the buyer with the highest type gets the good
with probability one. The equilibrium need not be symmetric. By revenue equivalence every type `x`
pays `β_i(x) = x F(x)^(N-1) - ∫_lo^x F(t)^(N-1) dt`. Only the lowest type may also make a negative
bid, for which it pays nothing. -/
theorem problem_3_a_necessary (h0 : 0 ≤ D₀.lo) {β : ι → ℝ → ℝ} (hβ : ∀ i, Measurable (β i))
    (h : (ofFormat (allPayAuction ι)).IsEquilibrium (env fun _ => D₀) β)
    (hq : ∀ᵐ θ ∂prior (fun _ : ι => D₀), winProb 0 (fun j => β j (θ j)) = welfareRule θ) (i : ι) :
    (∀ x ∈ Set.Icc D₀.lo D₀.hi, max (β i x) 0 = allPayBid D₀ (Fintype.card ι) x) ∧
      ∀ x ∈ Set.Ioc D₀.lo D₀.hi, β i x = allPayBid D₀ (Fintype.card ι) x := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨hK, hT⟩ := allPay_isFeasible (fun _ => h0) hβ h
  set K := auctionMechanism (allPayAuction ι) β
  have hlo : rivalsCdf (fun _ : ι => D₀) i D₀.lo = 0 := rivalsCdf_lowest D₀ i
  have hhi : rivalsCdf (fun _ : ι => D₀) i D₀.hi = 1 := by
    rw [rivalsCdf_eq_rivalPower, rivalPower_hi]
  have hQ' : ∀ x ∈ Set.Icc D₀.lo D₀.hi, K.Q (fun _ => D₀) i x =
      rivalPower D₀ (Fintype.card ι) x := fun x hx => by
    rw [Q_eq_rivalsCdf_all hK hq hlo hhi hx, rivalsCdf_eq_rivalPower]
  have hU : K.U (fun _ => D₀) i D₀.lo = 0 := by
    refine le_antisymm ?_ (hK.U_lowest_nonneg i)
    rw [DirectMechanism.U, hQ' _ (lo_mem D₀), rivalPower_lo hN, hT, mul_zero, zero_sub]
    exact neg_nonpos.2 (le_max_right _ _)
  have h1 : ∀ x ∈ Set.Icc D₀.lo D₀.hi, max (β i x) 0 = allPayBid D₀ (Fintype.card ι) x :=
    fun x hx => by
      rw [← hT i x, hK.payment_le i hx, hU, sub_zero, hQ' x hx, allPayBid]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx.1] at ht
      exact hQ' t ⟨ht.1, ht.2.trans hx.2⟩
  refine ⟨h1, fun x hx => ?_⟩
  have h2 : 0 < allPayBid D₀ (Fintype.card ι) x := by
    rw [← allPayBid_lo (D₀ := D₀) hN]
    exact allPayBid_strictMonoOn hN h0 (lo_mem D₀) ⟨hx.1.le, hx.2⟩ hx.1
  have h3 := h1 x ⟨hx.1.le, hx.2⟩
  rcases max_cases (β i x) 0 with h4 | h4
  · rw [← h3, h4.1]
  · rw [h4.1] at h3; exact absurd h3 h2.ne

/-- **Problem 3.6 (a)** (Börgers, p. 75), existence. The bids found in `problem_3_a_necessary` form
a Bayesian Nash equilibrium of the all-pay auction: no type gains by any other bid. They are
strictly increasing in the type, and so the buyer with the highest type gets the good, almost
surely. -/
theorem problem_3_a_equilibrium (h0 : 0 ≤ D₀.lo) :
    (ofFormat (allPayAuction ι)).IsEquilibrium (env fun _ => D₀)
        (fun _ => allPayBid D₀ (Fintype.card ι)) ∧
      StrictMonoOn (allPayBid D₀ (Fintype.card ι)) (Set.Icc D₀.lo D₀.hi) ∧
      ∀ᵐ θ ∂prior (fun _ : ι => D₀),
        winProb 0 (fun j => allPayBid D₀ (Fintype.card ι) (θ j)) = welfareRule θ := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hs := allPayBid_separates (D₀ := D₀) hN h0
  have hm : ∀ _ : ι, Measurable (allPayBid D₀ (Fintype.card ι)) := fun _ =>
    (allPayBid_continuous D₀ _).measurable
  refine ⟨fun i x hx b => ?_, allPayBid_strictMonoOn hN h0, ?_⟩
  · have hx0 : 0 ≤ x := h0.trans hx.1
    have hpay : ∀ z ∈ Set.Icc D₀.lo D₀.hi, (ofFormat (allPayAuction ι)).interimPayoff
        (env fun _ => D₀) (fun _ => allPayBid D₀ (Fintype.card ι)) i x
          (allPayBid D₀ (Fintype.card ι) z) =
        rivalPower D₀ (Fintype.card ι) z * (x - z) +
          ∫ t in D₀.lo..z, rivalPower D₀ (Fintype.card ι) t := fun z hz => by
      rw [allPay_interimPayoff _ hm, interim_winProb hs i hz, ite_eq_left hz.1,
        rivalsCdf_eq_rivalPower, max_eq_left (allPayBid_nonneg hN h0 hz), allPayBid]
      ring
    have hle : ∀ z ∈ Set.Icc D₀.lo D₀.hi, (ofFormat (allPayAuction ι)).interimPayoff
        (env fun _ => D₀) (fun _ => allPayBid D₀ (Fintype.card ι)) i x
          (allPayBid D₀ (Fintype.card ι) z) ≤ (ofFormat (allPayAuction ι)).interimPayoff
        (env fun _ => D₀) (fun _ => allPayBid D₀ (Fintype.card ι)) i x
          (allPayBid D₀ (Fintype.card ι) x) := fun z hz => by
      rw [hpay z hz, hpay x hx, sub_self, mul_zero, zero_add]
      exact rivalPower_ic hN D₀.lo hx hz
    rcases lt_or_ge b 0 with hb | hb
    · -- a negative bid never wins
      refine le_trans ?_ (hle D₀.lo (lo_mem D₀))
      rw [allPayBid_lo hN, allPay_interimPayoff _ hm, max_eq_right hb.le, sub_zero]
      have h1 : ∀ y : ι → ℝ, winProb 0 (Function.update
          (fun j => allPayBid D₀ (Fintype.card ι) (y j)) i b) i = 0 := fun y =>
        Krishna.PrivateValues.winProb_of_lt_reserve (by rwa [Function.update_self])
      simp only [h1, integral_zero, mul_zero]
      exact allPay_payoff_zero_nonneg _ hm i hx0
    rcases le_or_gt b (allPayBid D₀ (Fintype.card ι) D₀.hi) with hb' | hb'
    · obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc D₀.lo_lt_hi.le
        (allPayBid_continuous D₀ (Fintype.card ι)).continuousOn
        ⟨(allPayBid_lo (D₀ := D₀) hN).trans_le hb, hb'⟩
      exact hle z hz
    · refine le_trans ?_ (hle D₀.hi (hi_mem D₀))
      rw [allPay_interimPayoff _ hm, allPay_interimPayoff _ hm,
        interim_winProb hs i (hi_mem D₀), ite_eq_left D₀.lo_lt_hi.le, rivalsCdf_eq_rivalPower,
        rivalPower_hi, max_eq_left hb, max_eq_left (allPayBid_nonneg hN h0 (hi_mem D₀))]
      have h1 := mul_le_mul_of_nonneg_left (winChance_mem (fun _ : ι => D₀) 0 hm i b).2 hx0
      linarith
  · filter_upwards [auctionMechanism_ae_eq (ι := ι) (A := allPayAuction ι) hs,
      ae_isProfile (fun _ : ι => D₀)] with θ h3 h4
    refine h3.trans ?_
    funext i
    simp [reserveRule, (h4 i).1]

/-- **Problem 3.6 (a)**, revenue: the equilibrium of the all-pay auction gives the seller the same
expected revenue as truthful bids in the second-price auction without a reserve price. -/
theorem problem_3_a_revenue (h0 : 0 ≤ D₀.lo) :
    (auctionMechanism (allPayAuction ι) fun _ => allPayBid D₀ (Fintype.card ι)).revenue
        (fun _ => D₀) =
      (auctionMechanism (secondPrice ι 0) fun _ x => x).revenue (fun _ => D₀) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hm : ∀ _ : ι, Measurable (allPayBid D₀ (Fintype.card ι)) := fun _ =>
    (allPayBid_continuous D₀ _).measurable
  obtain ⟨hK, hT⟩ := allPay_isFeasible (fun _ => h0) hm (problem_3_a_equilibrium (ι := ι) h0).1
  have hK' := secondPrice_isFeasible (fun _ : ι => D₀) 0
  have h4 : Separates (fun x => x) (Set.Icc D₀.lo D₀.hi) (secondPrice ι 0).reserve D₀.lo :=
    ⟨fun x hx => ⟨fun _ => hx.1, fun h => h0.trans h⟩, fun _ _ _ _ _ h => h⟩
  refine (DirectMechanism.revenue_equivalence hK.ic hK'.ic (fun i x hx => ?_) fun i => ?_).2
    hK.admissible hK'.admissible
  · rw [auctionMechanism_Q (A := allPayAuction ι) (allPayBid_separates hN h0) i hx,
      auctionMechanism_Q h4 i hx]
  · rw [hT, allPayBid_lo hN, max_self]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [(Q_lowest_eq_zero (A := secondPrice ι 0) h4 i).2] with y hy
    change (secondPrice ι 0).payment _ i = 0
    rw [Krishna.PrivateValues.secondPrice_payment]
    exact mul_eq_zero_of_left hy _

omit ι [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
/-- With two buyers and values uniform on `[0, 1]` the bid in the all-pay auction is `x^2 / 2`. -/
theorem problem_3_a_uniform {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    allPayBid MWG.MechanismDesign.uniform01 2 x = x ^ 2 / 2 := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, rivalPower MWG.MechanismDesign.uniform01 2 t = t :=
    fun t ht => by simp [rivalPower, MWG.MechanismDesign.uniform01_cdf ht]
  have h2 : ∫ t in (0 : ℝ)..x, rivalPower MWG.MechanismDesign.uniform01 2 t = x ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => t) fun t ht => ?_, integral_id]
    · ring
    · rw [Set.uIcc_of_le hx.1] at ht
      exact h1 t ⟨ht.1, ht.2.trans hx.2⟩
  change x * rivalPower MWG.MechanismDesign.uniform01 2 x -
    ∫ t in (0 : ℝ)..x, rivalPower MWG.MechanismDesign.uniform01 2 t = _
  rw [h1 x hx, h2]
  ring

end Borgers.BayesianExamples
