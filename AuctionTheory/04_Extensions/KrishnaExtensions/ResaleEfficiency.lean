/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.ResaleSellerOffers
import KrishnaExtensions.ResaleBuyerOffers
import KrishnaExtensions.ResaleSequential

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
