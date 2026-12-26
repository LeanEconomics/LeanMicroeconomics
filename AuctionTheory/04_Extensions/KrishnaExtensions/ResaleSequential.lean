/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.ResaleRevealing
import Mathlib.Probability.Kernel.CondDistrib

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
