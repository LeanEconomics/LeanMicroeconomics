/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.HazardRates
import KrishnaRevenueEquivalence.AllPay

/-!
# The war of attrition

Krishna, *Auction Theory*, Problem 3.1 (p. 34). Two bidders; the bidder with the higher bid wins and
both pay the losing bid.

* `warOfAttrition`: the auction, with `warOfAttrition_payment`.
* `attritionBid`: `β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy = ∫₀ˣ y λ(y) dy`, with the hazard rate `λ`.
* `problem_3_1_a`: revenue equivalence gives this strategy, and only this one; it is an equilibrium
  against all bids, at every value below `ω`.
* `attritionBid_unbounded`, `problem_3_1_top`: the bids are unbounded, so if `ω` is finite, a bidder
  with value `ω` has no optimal bid.
* `problem_3_1_b`: for uniform values `β(x) = -x - ln(1 - x)` and the seller's revenue is `1/3`.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist
  Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The rules -/

variable (ι) in
/-- **The war of attrition** (Krishna, Problem 3.1): the highest bidder gets the object and pays the
highest competing bid; a loser pays his own bid. With two bidders both pay the losing bid. A
negative bid stands for staying out and costs nothing. -/
noncomputable def warOfAttrition : Format ι where
  reserve := 0
  payWin b i := max (highestRival b i) 0
  payLose b i := max (b i) 0

theorem warOfAttrition_isMeasurable : (warOfAttrition ι).IsMeasurable :=
  ⟨fun i => (measurable_highestRival i).max measurable_const,
    fun i => (measurable_pi_apply i).max measurable_const⟩

theorem warOfAttrition_paysAtMostBid [Nontrivial ι] : PaysAtMostBid (warOfAttrition ι) :=
  ⟨fun _ _ hi => ⟨le_max_right _ _, max_le_max (highestRival_le_of_mem_winners hi) le_rfl⟩,
    fun _ _ => ⟨le_max_right _ _, le_rfl⟩⟩

/-- A bidder pays the smaller one of his bid and the highest competing bid, whether he wins or
not. -/
theorem warOfAttrition_payment [Nontrivial ι] (b : ι → ℝ) (i : ι) :
    (warOfAttrition ι).payment b i = min (max (highestRival b i) 0) (max (b i) 0) := by
  simp only [Format.payment, warOfAttrition]
  rcases lt_trichotomy (highestRival b i) (b i) with h | h | h
  · rw [min_eq_left (max_le_max h.le le_rfl)]
    rcases lt_or_ge (b i) 0 with h0 | h0
    · rw [winProb_of_lt_reserve h0, max_eq_right h0.le, max_eq_right (h.trans h0).le]
      ring
    · rw [winProb_of_forall_lt h0 ((highestRival_lt_iff b i _).1 h)]
      ring
  · rw [h, min_self]
    ring
  · obtain ⟨j, hj, hb⟩ := exists_highestRival_eq b i
    rw [min_eq_right (max_le_max h.le le_rfl), winProb_of_lt (j := j) (by rwa [← hb])]
    ring

/-- With two bidders, both pay the losing bid. -/
theorem warOfAttrition_two (h2 : Fintype.card ι = 2) {i j : ι} (hij : j ≠ i) (b : ι → ℝ) :
    (warOfAttrition ι).payment b i = min (max (b j) 0) (max (b i) 0) ∧
      (warOfAttrition ι).payment b j = (warOfAttrition ι).payment b i := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have key : ∀ k l : ι, l ≠ k → highestRival b k = b l := by
    intro k l hkl
    refine orderStat_one_eq_of_forall_le (i := (⟨l, hkl⟩ : {j // j ≠ k})) (fun m => ?_)
    have hs : Subsingleton {j // j ≠ k} := Fintype.card_le_one_iff_subsingleton.1 (by simp; omega)
    rw [Subsingleton.elim m ⟨l, hkl⟩]
  rw [warOfAttrition_payment, warOfAttrition_payment, key i j hij, key j i hij.symm]
  exact ⟨rfl, min_comm _ _⟩

/-- The expected payment at the bid `β(z)` if the other bidder follows `β`:
`(1 - F(z)) β(z) + ∫₀ᶻ β(y) f(y) dy`. -/
theorem warOfAttrition_interimPayment (h2 : Fintype.card ι = 2) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (i : ι) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => β y * D.f y) volume 0 z ∧
      (warOfAttrition ι).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        (1 - D.F z) * β z + ∫ y in (0 : ℝ)..z, β y * D.f y := by
  have := D.isProbabilityMeasure_law
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have hz0 := zero_mem_half D.ω_pos
  have hnn : ∀ t ∈ halfSupport D.ω, 0 ≤ β t := fun t ht => h0.trans (hβ.monotoneOn hz0 ht ht.1)
  have hsub : ∀ y ∈ Set.Ioc 0 z, y ∈ halfSupport D.ω := fun y hy => half_of_le hz hy.1.le hy.2
  have hi : IntervalIntegrable (fun y => β y * D.f y) volume 0 z := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1]
    refine Integrable.bdd_mul (c := β z) D.f_int.integrableOn
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hβ.monotoneOn.mono hsub)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (hnn y (hsub y hy))]
    exact hβ.monotoneOn (hsub y hy) hz hy.2
  refine ⟨hi, ?_⟩
  have hm := half_aemeasurable hβ.monotoneOn
  have h1 : (warOfAttrition ι).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
      ∫ y : ι → ℝ, min (max (β (y j)) 0) (max (β z) 0) ∂(Measure.pi fun _ => D.law) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [(warOfAttrition_two h2 hj _).1, Function.update_self, Function.update_of_ne hj]
  have hmp := measurePreserving_eval (fun _ : ι => D.law) j
  have h3 : ∫ y : ι → ℝ, min (max (β (y j)) 0) (max (β z) 0) ∂(Measure.pi fun _ => D.law) =
      ∫ t, min (max (β t) 0) (max (β z) 0) ∂D.law := by
    have h4 : AEStronglyMeasurable (fun t => min (max (β t) 0) (max (β z) 0))
        ((Measure.pi fun _ : ι => D.law).map fun y => y j) := by
      rw [hmp.map_eq]
      exact ((hm.max aemeasurable_const).min aemeasurable_const).aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable h4, hmp.map_eq]
  have h5 : ∫ t, min (max (β t) 0) (max (β z) 0) ∂D.law =
      ∫ t, (β z - (Set.Ioc 0 z).indicator (fun t => β z - β t) t) ∂D.law := by
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_openSupport] with t ht
    have ht' := openSupport_subset_half _ ht
    rw [max_eq_left (hnn t ht'), max_eq_left (hnn z hz)]
    by_cases h : t ≤ z
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 z from ⟨ht.1, h⟩),
        min_eq_left (hβ.monotoneOn ht' hz h)]
      ring
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 z from fun h' => h h'.2),
        min_eq_right (hβ.monotoneOn hz ht' (not_le.1 h).le), sub_zero]
  have hbd : Integrable ((Set.Ioc 0 z).indicator fun t => β z - β t) D.law := by
    refine Integrable.of_bound ((aemeasurable_const.sub hm).indicator
      measurableSet_Ioc).aestronglyMeasurable (β z) (Eventually.of_forall fun t => ?_)
    by_cases h : t ∈ Set.Ioc 0 z
    · have a1 := hβ.monotoneOn (hsub t h) hz h.2
      have a2 := hnn t (hsub t h)
      rw [Set.indicator_of_mem h, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact hnn z hz
  have h6 : ∫ y in (0 : ℝ)..z, (β z - β y) * D.f y =
      β z * D.F z - ∫ y in (0 : ℝ)..z, β y * D.f y := by
    rw [D.F_eq_integral z, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (D.f_int.intervalIntegrable.const_mul _) hi]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [h1, h3, h5, integral_sub (integrable_const _) hbd, integral_const, probReal_univ, one_smul,
    integral_indicator measurableSet_Ioc, D.setIntegral_law _ measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hz.1, h6]
  ring

/-! ### The strategy -/

/-- **Problem 3.1** (Krishna, p. 34), the bid in the war of attrition:
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy`. -/
noncomputable def attritionBid (D : ValueDist) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, y * D.hazardRate y

theorem attrition_integrable (D : ValueDist) {x : ℝ} (hx : x ∈ halfSupport D.ω) :
    IntervalIntegrable (fun y => y * D.hazardRate y) volume 0 x :=
  (D.integral_hazardRate hx.1 hx.2).1.continuousOn_mul continuousOn_id

theorem attritionBid_zero (D : ValueDist) : attritionBid D 0 = 0 := by simp [attritionBid]

theorem attritionBid_sub (D : ValueDist) {x y : ℝ} (hx : x ∈ halfSupport D.ω)
    (hy : y ∈ halfSupport D.ω) :
    attritionBid D y - attritionBid D x = ∫ t in x..y, t * D.hazardRate t :=
  intervalIntegral.integral_interval_sub_left (attrition_integrable D hy)
    (attrition_integrable D hx)

theorem attritionBid_strictMonoOn (D : ValueDist) :
    StrictMonoOn (attritionBid D) (halfSupport D.ω) := by
  intro x hx y hy hxy
  rw [← sub_pos, attritionBid_sub D hx hy]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((attrition_integrable D hx).symm.trans (attrition_integrable D hy)) (fun t ht => ?_) hxy
  have h0 := hx.1.trans_lt ht.1
  exact mul_pos h0 (D.hazardRate_pos ⟨h0, (EReal.coe_lt_coe_iff.2 ht.2).trans hy.2⟩)

theorem hasDerivAt_attritionBid (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (attritionBid D) (x * D.hazardRate x) x := by
  have hc : ContinuousOn (fun y => y * D.hazardRate y) (openSupport D.ω) :=
    continuousOn_id.mul D.hazardRate_continuousOn
  have hn := (isOpen_openSupport D.ω).mem_nhds hx
  exact intervalIntegral.integral_hasDerivAt_right
    (attrition_integrable D (openSupport_subset_half _ hx))
    ⟨_, hn, hc.aestronglyMeasurable (measurableSet_openSupport _)⟩ (hc.continuousAt hn)

/-- The bids in the war of attrition are unbounded, whatever the distribution of values. -/
theorem attritionBid_unbounded (D : ValueDist) (b : ℝ) :
    ∃ y ∈ openSupport D.ω, b ≤ attritionBid D y := by
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hc' := openSupport_subset_half _ hc
  have := upperEnd_neBot D.ω_pos
  have h1 := D.equation_A_4.eventually_ge_atTop
    (b / c + ∫ t in (0 : ℝ)..c, D.hazardRate t)
  obtain ⟨y, hy, hcy⟩ := (h1.and (eventually_upperEnd hc.2)).exists
  have h0y : 0 ≤ y := hc.1.le.trans hcy.1.le
  have hy' : y ∈ halfSupport D.ω := ⟨h0y, hcy.2⟩
  refine ⟨y, ⟨hc.1.trans hcy.1, hcy.2⟩, ?_⟩
  have i1 := (D.integral_hazardRate h0y hcy.2).1
  have i2 := (D.integral_hazardRate hc'.1 hc'.2).1
  have h2 : ∫ t in c..y, c * D.hazardRate t ≤ ∫ t in c..y, t * D.hazardRate t :=
    intervalIntegral.integral_mono_on hcy.1.le ((i2.symm.trans i1).const_mul _)
      ((attrition_integrable D hc').symm.trans (attrition_integrable D hy')) fun t ht =>
        mul_le_mul_of_nonneg_right ht.1 (D.hazardRate_nonneg t)
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_interval_sub_left i1 i2, ← attritionBid_sub D hc' hy'] at h2
  have h4 := (attritionBid_strictMonoOn D).monotoneOn (zero_mem_half D.ω_pos) hc' hc'.1
  rw [attritionBid_zero] at h4
  have h5 := mul_le_mul_of_nonneg_left (sub_le_sub_right hy (∫ t in (0 : ℝ)..c, D.hazardRate t))
    hc.1.le
  rw [add_sub_cancel_right, mul_div_cancel₀ _ hc.1.ne'] at h5
  linarith

/-! ### Problem 3.1 a -/

/-- The expected payment in the war of attrition if both follow `attritionBid` is the one that
revenue equivalence requires, `∫₀ᶻ y f(y) dy`. -/
theorem attritionBid_payment (h2 : Fintype.card ι = 2) (D : ValueDist) (i : ι) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    (warOfAttrition ι).interimPayment (fun _ => D.law) (fun _ => attritionBid D) i
      (attritionBid D z) = envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z := by
  have hβ := attritionBid_strictMonoOn D
  obtain ⟨hi, hpay⟩ := warOfAttrition_interimPayment h2 hβ (attritionBid_zero D).ge i hz
  have hopen : ∀ y ∈ Set.Ioo 0 z, y ∈ openSupport D.ω := fun y hy =>
    ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hz.2⟩
  have hc1 : ContinuousOn (attritionBid D) (Set.Icc 0 z) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := fun y => y * D.hazardRate y) (a := 0) (b := z) (μ := volume) (by
        rw [Set.uIcc_of_le hz.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).1 (attrition_integrable D hz))
    rwa [Set.uIcc_of_le hz.1] at h
  have hc2 : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, attritionBid D y * D.f y)
      (Set.Icc 0 z) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := fun y => attritionBid D y * D.f y) (a := 0) (b := z) (μ := volume) (by
        rw [Set.uIcc_of_le hz.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).1 hi)
    rwa [Set.uIcc_of_le hz.1] at h
  have hd : ∀ y ∈ Set.Ioo 0 z, HasDerivAt (fun x => (1 - D.F x) * attritionBid D x +
      ∫ y in (0 : ℝ)..x, attritionBid D y * D.f y) (y * D.f y) y := by
    intro y hy
    have hy' := hopen y hy
    have hn := (isOpen_openSupport D.ω).mem_nhds hy'
    have hβc : ContinuousOn (attritionBid D) (openSupport D.ω) := fun t ht =>
      (hasDerivAt_attritionBid D ht).continuousAt.continuousWithinAt
    have hcf : ContinuousOn (fun y => attritionBid D y * D.f y) (openSupport D.ω) :=
      hβc.mul D.f_continuousOn
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (warOfAttrition_interimPayment h2 hβ (attritionBid_zero D).ge i
        (openSupport_subset_half _ hy')).1
      ⟨_, hn, hcf.aestronglyMeasurable (measurableSet_openSupport _)⟩ (hcf.continuousAt hn)
    refine ((((D.hasDerivAt_F hy').const_sub 1).mul (hasDerivAt_attritionBid D hy')).add
      h1).congr_deriv ?_
    have := (D.one_sub_F_pos hy'.2).ne'
    rw [hazardRate]
    field_simp
    ring
  have hint : IntervalIntegrable (fun y => y * D.f y) volume 0 z :=
    D.f_int.intervalIntegrable.continuousOn_mul continuousOn_id
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1
    (((continuous_const.sub D.F_continuous).continuousOn.mul hc1).add hc2) hd hint
  have h4 := envPay_F_pow D (le_refl 1) hz.1
  have h5 : ∀ y, highestPDF D 1 y = D.f y := fun y => by simp [highestPDF]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at h3
  simp only [h5, h3, attritionBid_zero, intervalIntegral.integral_same, mul_zero, add_zero,
    sub_zero] at h4
  rw [hpay, h2, h4]

/-- **Problem 3.1 a** (Krishna, p. 34), the equilibrium: in the war of attrition with two bidders,
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy` is a strictly increasing symmetric equilibrium. For every value
`x ∈ [0, ω)`, the bid `β(x)` is optimal against all bids. -/
theorem problem_3_1_a_isEq (h2 : Fintype.card ι = 2) (D : ValueDist) :
    IsIncreasingEq (warOfAttrition ι) D (attritionBid D) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine warOfAttrition_paysAtMostBid.eq_of_payment warOfAttrition_isMeasurable rfl
    (attritionBid_strictMonoOn D) (attritionBid_zero D).ge
    (fun x hx => (hasDerivAt_attritionBid D hx).continuousAt.continuousWithinAt)
    (fun i z hz => attritionBid_payment h2 D i hz) fun i b _ habove _ _ => ?_
  obtain ⟨y, hy, hle⟩ := attritionBid_unbounded D b
  exact absurd (habove y hy) (not_lt.2 hle)

/-- **Problem 3.1 a** (Krishna, p. 34), the derivation from revenue equivalence: a strictly
increasing symmetric equilibrium of the war of attrition with nonnegative bids must be
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy` for `x ∈ [0, ω)`. Differentiability is not assumed. -/
theorem problem_3_1_a_necessary (h2 : Fintype.card ι = 2) {D : ValueDist} {β : ℝ → ℝ}
    (h : IsIncreasingEq (warOfAttrition ι) D β) :
    Set.EqOn β (attritionBid D) (halfSupport D.ω) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have i : ι := Classical.arbitrary ι
  have h0 : 0 ≤ β 0 := h.sold 0 (zero_mem_half D.ω_pos)
  have hβ' := attritionBid_strictMonoOn D
  set δ : ℝ → ℝ := fun y => β y - attritionBid D y with hδ
  have hδi : ∀ x ∈ halfSupport D.ω, IntervalIntegrable (fun y => δ y * D.f y) volume 0 x :=
    fun x hx => ((warOfAttrition_interimPayment h2 h.strictMono h0 i hx).1.sub
      (warOfAttrition_interimPayment h2 hβ' (attritionBid_zero D).ge i hx).1).congr
        fun y _ => by simp only [hδ]; ring
  -- the difference `δ` of two solutions satisfies `(1 - F) δ + ∫ δ f = 0`
  have hE : ∀ x ∈ halfSupport D.ω, (1 - D.F x) * δ x + ∫ y in (0 : ℝ)..x, δ y * D.f y = 0 := by
    intro x hx
    obtain ⟨i1, p1⟩ := warOfAttrition_interimPayment h2 h.strictMono h0 i hx
    obtain ⟨i2, p2⟩ := warOfAttrition_interimPayment h2 hβ' (attritionBid_zero D).ge i hx
    have e1 := increasingEq_payment warOfAttrition_isMeasurable h i hx
    rw [warOfAttrition_paysAtMostBid.payment_zero warOfAttrition_isMeasurable h i, zero_add,
      ← attritionBid_payment h2 D i hx, p1, p2] at e1
    have e2 : ∫ y in (0 : ℝ)..x, δ y * D.f y = (∫ y in (0 : ℝ)..x, β y * D.f y) -
        ∫ y in (0 : ℝ)..x, attritionBid D y * D.f y := by
      rw [← intervalIntegral.integral_sub i1 i2]
      exact intervalIntegral.integral_congr fun y _ => by simp only [hδ]; ring
    rw [e2]
    simp only [hδ]
    linarith
  set W : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, δ y * D.f y with hW
  intro x hx
  have hpos : ∀ y ∈ halfSupport D.ω, 0 < 1 - D.F y := fun y hy => D.one_sub_F_pos hy.2
  have hWc : ∀ z ∈ halfSupport D.ω, ContinuousOn W (Set.Icc 0 z) := by
    intro z hz
    have h := intervalIntegral.continuousOn_primitive_interval
      (f := fun y => δ y * D.f y) (a := 0) (b := z) (μ := volume) (by
        rw [Set.uIcc_of_le hz.1, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1).1 (hδi z hz))
    rwa [Set.uIcc_of_le hz.1] at h
  have hδeq : ∀ y ∈ halfSupport D.ω, δ y = -W y / (1 - D.F y) := fun y hy => by
    have := hE y hy
    rw [eq_div_iff (hpos y hy).ne']
    linarith
  have hδc : ContinuousOn δ (openSupport D.ω) := by
    intro y hy
    obtain ⟨c, hyc, hcω⟩ := exists_real_between hy.2
    have hcm : c ∈ halfSupport D.ω := ⟨hy.1.le.trans hyc.le, hcω⟩
    have h1 : ContinuousAt W y := (hWc c hcm).continuousAt (Icc_mem_nhds hy.1 hyc)
    have h2 : ContinuousAt (fun y => -W y / (1 - D.F y)) y :=
      h1.neg.div (continuous_const.sub D.F_continuous).continuousAt
        (hpos y (openSupport_subset_half _ hy)).ne'
    refine (h2.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hy] with t ht
    exact hδeq t (openSupport_subset_half _ ht)
  have hsub : ∀ y ∈ Set.Icc 0 x, y ∈ halfSupport D.ω := fun y hy => half_of_le hx hy.1 hy.2
  have hd : ∀ y ∈ Set.Ioo 0 x, HasDerivAt (fun y => W y / (1 - D.F y)) 0 y := by
    intro y hy
    have hy' : y ∈ openSupport D.ω := ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hx.2⟩
    have hy'' := openSupport_subset_half _ hy'
    have hn := (isOpen_openSupport D.ω).mem_nhds hy'
    have hcf := hδc.mul D.f_continuousOn
    have h1 : HasDerivAt W (δ y * D.f y) y := intervalIntegral.integral_hasDerivAt_right
      (hδi y hy'') ⟨_, hn, hcf.aestronglyMeasurable (measurableSet_openSupport _)⟩
      (hcf.continuousAt hn)
    refine (h1.div ((D.hasDerivAt_F hy').const_sub 1) (hpos y hy'').ne').congr_deriv ?_
    rw [hδeq y hy'']
    have := (hpos y hy'').ne'
    field_simp
    ring
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    ((hWc x hx).div (continuous_const.sub D.F_continuous).continuousOn
      fun y hy => (hpos y (hsub y hy)).ne') hd intervalIntegrable_const
  have h4 : W 0 = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_zero, Pi.div_apply, Pi.div_apply, h4, zero_div, sub_zero] at h3
  simp only [Pi.sub_apply] at h3
  have h5 := hδeq x hx
  rw [neg_div, ← h3, neg_zero] at h5
  exact sub_eq_zero.1 h5

/-- **Problem 3.1 a** (Krishna, p. 34): the war of attrition with two bidders has exactly one
strictly increasing symmetric equilibrium with nonnegative bids,
`β(x) = ∫₀ˣ y f(y) / (1 - F(y)) dy` for `x ∈ [0, ω)`. -/
theorem problem_3_1_a (h2 : Fintype.card ι = 2) (D : ValueDist) (β : ℝ → ℝ) :
    IsIncreasingEq (warOfAttrition ι) D β ↔ Set.EqOn β (attritionBid D) (halfSupport D.ω) :=
  ⟨problem_3_1_a_necessary h2, fun h =>
    (problem_3_1_a_isEq h2 D).congr warOfAttrition_isMeasurable h.symm⟩

/-- If `ω` is finite, a bidder with value `ω` has no optimal bid in this equilibrium: a higher bid
is always better. The equilibrium is an equilibrium at all other values, which have probability one.
-/
theorem problem_3_1_top (h2 : Fintype.card ι = 2) (D : ValueDist) {w : ℝ} (hw : D.ω = w) (i : ι)
    (b : ℝ) : ∃ b', (warOfAttrition ι).interimPayoff (fun _ => D.law)
        (fun _ => attritionBid D) i w b <
      (warOfAttrition ι).interimPayoff (fun _ => D.law) (fun _ => attritionBid D) i w b' := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact warOfAttrition_paysAtMostBid.no_optimal_at_top warOfAttrition_isMeasurable rfl hw
    (attritionBid_strictMonoOn D) (attritionBid_zero D).ge
    (fun x hx => (hasDerivAt_attritionBid D hx).continuousAt.continuousWithinAt)
    (fun i z hz => attritionBid_payment h2 D i hz) (attritionBid_unbounded D) i b

/-! ### Problem 3.1 b -/

/-- For uniform values on `[0, 1]`, `β(x) = -x - ln(1 - x)`. -/
theorem attritionBid_uniform {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    attritionBid (uniformDist 1 one_pos) x = -x - Real.log (1 - x) := by
  have hx' : x ∈ halfSupport (uniformDist 1 one_pos).ω := by rwa [uniformDist_ω, halfSupport_coe]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := x)
    (f := fun t => -t - Real.log (1 - t))
    (f' := fun t => t * (uniformDist 1 one_pos).hazardRate t) hx.1
    (continuousOn_neg.sub ((continuous_const.sub continuous_id').continuousOn.log
      fun t ht => (show 0 < 1 - t by linarith [ht.2, hx.2]).ne'))
    (fun t ht => by
      have h1 : 0 < 1 - t := by linarith [ht.2, hx.2]
      refine ((hasDerivAt_id t).neg.sub (((hasDerivAt_id t).const_sub 1).log h1.ne')).congr_deriv ?_
      rw [hazardRate, uniformDist_f one_pos ⟨ht.1, ht.2.trans hx.2⟩,
        uniformDist_F one_pos ⟨ht.1.le, (ht.2.trans hx.2).le⟩]
      simp only [id_eq, div_one]
      field_simp
      ring)
    (attrition_integrable _ hx')
  rw [attritionBid, h1]
  simp

/-- **Problem 3.1 b** (Krishna, p. 34): with two bidders and uniform values on `[0, 1]`, the
symmetric equilibrium of the war of attrition is `β(x) = -x - ln(1 - x)`, a bidder with value `x`
expects to pay `x² / 2`, and the expected revenue of the seller is `1/3`. -/
theorem problem_3_1_b (h2 : Fintype.card ι = 2) :
    IsIncreasingEq (warOfAttrition ι) (uniformDist 1 one_pos) (fun x => -x - Real.log (1 - x)) ∧
      (∀ i : ι, ∀ x ∈ Set.Ico (0 : ℝ) 1, (warOfAttrition ι).interimPayment
        (fun _ => (uniformDist 1 one_pos).law) (fun _ x => -x - Real.log (1 - x)) i
          (-x - Real.log (1 - x)) = x ^ 2 / 2) ∧
      (warOfAttrition ι).expRevenue (fun _ => (uniformDist 1 one_pos).law)
        (fun _ x => -x - Real.log (1 - x)) = 1 / 3 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have h : IsIncreasingEq (warOfAttrition ι) (uniformDist 1 one_pos)
      fun x => -x - Real.log (1 - x) := by
    refine (problem_3_1_a_isEq h2 _).congr warOfAttrition_isMeasurable fun x hx => ?_
    rw [uniformDist_ω, halfSupport_coe] at hx
    exact attritionBid_uniform hx
  have hD : Integrable (fun x => x) (uniformDist 1 one_pos).law :=
    integrable_id_of_finite _ (by rw [uniformDist_ω]; exact EReal.coe_lt_top 1)
  have hp := warOfAttrition_paysAtMostBid (ι := ι)
  have hm := warOfAttrition_isMeasurable (ι := ι)
  have h0 := hp.payment_zero hm h
  have hi := hp.integrable_exAnte hm h hD
  have e0 := example_3_1 hm h h0 hi
  have e1 := e0.1
  have e3 := e0.2.2
  have e2 : ∀ x : ℝ, ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * x ^ Fintype.card ι =
      x ^ 2 / 2 := fun x => by rw [h2]; push_cast; ring
  have e4 : ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) = 1 / 3 := by rw [h2]; norm_num
  rw [e4] at e3
  refine ⟨h, fun i x hx => ?_, e3⟩
  have e5 := e1 i x hx
  rw [e2] at e5
  exact e5

end Krishna.RevenueEquivalence
