/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.ResaleModel
import KrishnaExtensions.ResaleCore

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
