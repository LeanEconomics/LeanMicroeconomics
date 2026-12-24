/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.ResaleModel
import KrishnaExtensions.ResaleCore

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
