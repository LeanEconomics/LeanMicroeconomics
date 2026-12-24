/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.RiskAversionExistence
import KrishnaPrivateValues.RevenueComparison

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
