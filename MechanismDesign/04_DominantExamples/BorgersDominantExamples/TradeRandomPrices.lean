/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Stieltjes
import BorgersDominantExamples.TradeRandomRules

/-!
# Random trading rules with an exactly balanced budget: random prices

An extension of Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 4.12
(p. 93), to random trading rules.

* `priceMixture μ`: a price `p` is drawn from the distribution `μ`, independently of the reports,
  and the good is traded at this price iff both agree. The total mass of `μ` is at most one; with
  the remaining probability there is no trade.
* `priceMixture_spec`: these mechanisms are dominant strategy incentive-compatible, ex post
  individually rational and ex post exactly budget balanced; `priceMixture_average` says that they
  are averages of posted prices.
* `claim_4_4_random_prices`: there are no other mechanisms with these properties if the probability
  of trade is upper semicontinuous on `Θ`. For a deterministic rule upper semicontinuity means that
  the set `{θ | q(θ) = 1}` is closed (`isClosed_iff_upperSemicontinuousOn`), which is the assumption
  of Proposition 4.12. It settles the behaviour of indifferent types and cannot be dropped, see
  `proposition_4_12_closed_needed`.

The distribution of the price is constructed from the additivity of the trading rule: the
probability of a price in `[s, b]` has to be `q(s, b)`.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (TradeMechanism tradePostedPrice)

variable {lo hi : Fin 2 → ℝ} {M : TradeMechanism}

/-! ### Mixtures of prices -/

/-- The designer draws a price `p` from `μ`, and the good is traded at this price iff
`θ_S ≤ p ≤ θ_B`. The probability of trade is `μ [θ_S, θ_B]`, the expected transfer is
`∫_{[θ_S, θ_B]} p dμ(p)`. -/
noncomputable def priceMixture (μ : Measure ℝ) : TradeMechanism where
  q θ := μ.real (Set.Icc (θ 0) (θ 1))
  tS θ := ∫ p in Set.Icc (θ 0) (θ 1), p ∂μ
  tB θ := ∫ p in Set.Icc (θ 0) (θ 1), p ∂μ

/-- A mixture of prices is an average of posted price mechanisms. -/
theorem priceMixture_average (μ : Measure ℝ) (θ : Fin 2 → ℝ) :
    (priceMixture μ).q θ = ∫ p, (tradePostedPrice p).q θ ∂μ ∧
      (priceMixture μ).tS θ = ∫ p, (tradePostedPrice p).tS θ ∂μ ∧
      (priceMixture μ).tB θ = ∫ p, (tradePostedPrice p).tB θ ∂μ := by
  have e1 : (fun p => (tradePostedPrice p).q θ) = (Set.Icc (θ 0) (θ 1)).indicator 1 := by
    funext p
    rw [BayesianExamples.tradePrices_q, Set.indicator_apply]
    rfl
  have e2 : (fun p => (tradePostedPrice p).tS θ) = (Set.Icc (θ 0) (θ 1)).indicator fun p => p := by
    funext p
    rw [(BayesianExamples.tradePrices_t p p θ).1, Set.indicator_apply]
    rfl
  have e3 : ∀ p, (tradePostedPrice p).tB θ = (tradePostedPrice p).tS θ := fun p => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, integral_indicator_one measurableSet_Icc]; rfl
  · rw [e2, integral_indicator measurableSet_Icc]; rfl
  · simp only [e3]
    rw [e2, integral_indicator measurableSet_Icc]; rfl

/-- The seller's gain, or the buyer's gain, from a mixture of prices is an integral of the gains
from the single prices. -/
theorem priceMixture_gain (μ : Measure ℝ) [IsFiniteMeasure μ] (x s b : ℝ) :
    Integrable ((Set.Icc s b).indicator fun p => p - x) μ ∧
      (priceMixture μ).tS ![s, b] - x * (priceMixture μ).q ![s, b] =
        ∫ p, (Set.Icc s b).indicator (fun p => p - x) p ∂μ := by
  have h1 : IntegrableOn (fun p : ℝ => p) (Set.Icc s b) μ := continuous_id.integrableOn_Icc
  have h2 : IntegrableOn (fun _ : ℝ => x) (Set.Icc s b) μ := continuous_const.integrableOn_Icc
  refine ⟨(h1.sub h2).integrable_indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_sub h1 h2, setIntegral_const, smul_eq_mul,
    mul_comm x]
  simp [priceMixture]

/-- Every mixture of prices is dominant strategy incentive-compatible, ex post individually rational
and ex post exactly budget balanced. No assumption on the intervals of types is needed. -/
theorem priceMixture_spec (lo hi : Fin 2 → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ Set.univ ≤ 1) : IsBalancedTrade lo hi (priceMixture μ) := by
  have h1 : IsRandomTrade lo hi (priceMixture μ) := fun θ _ => by
    refine ⟨measureReal_nonneg, ?_⟩
    have := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ
      (Set.Icc (θ 0) (θ 1)))).trans hμ)
    rwa [ENNReal.toReal_one] at this
  have hz : ∀ (x p : ℝ) (s : Set ℝ), (p ∈ s → 0 ≤ p - x) →
      0 ≤ s.indicator (fun p => p - x) p := fun x p s hp => by
    by_cases hps : p ∈ s
    · rw [Set.indicator_of_mem hps]; exact hp hps
    · rw [Set.indicator_of_notMem hps]
  have hz' : ∀ (x p : ℝ) (s : Set ℝ), (p ∈ s → p - x ≤ 0) →
      s.indicator (fun p => p - x) p ≤ 0 := fun x p s hp => by
    by_cases hps : p ∈ s
    · rw [Set.indicator_of_mem hps]; exact hp hps
    · rw [Set.indicator_of_notMem hps]
  have hB : ∀ θ, (priceMixture μ).tB θ = (priceMixture μ).tS θ := fun θ => rfl
  refine ⟨h1, isDSIC_trade_iff.2 ⟨fun b _ x _ z _ => ?_, fun s _ x _ z _ => ?_⟩,
    isExPostIR_trade_iff.2 fun s _ b _ => ⟨?_, ?_⟩, isBalanced_trade_iff.2 fun θ _ => hB θ⟩
  · obtain ⟨a1, a2⟩ := priceMixture_gain μ x z b
    obtain ⟨b1, b2⟩ := priceMixture_gain μ x x b
    have := integral_mono a1 b1 fun p => by
      by_cases hp : p ∈ Set.Icc z b
      · rw [Set.indicator_of_mem hp]
        rcases le_or_gt x p with hxp | hxp
        · have hp' : p ∈ Set.Icc x b := ⟨hxp, hp.2⟩
          rw [Set.indicator_of_mem hp']
        · have hp' : p ∉ Set.Icc x b := fun h' => hxp.not_ge h'.1
          rw [Set.indicator_of_notMem hp']
          linarith
      · rw [Set.indicator_of_notMem hp]
        exact hz x p _ fun h' => sub_nonneg.2 h'.1
    rw [← a2, ← b2] at this
    linarith
  · obtain ⟨a1, a2⟩ := priceMixture_gain μ x s z
    obtain ⟨b1, b2⟩ := priceMixture_gain μ x s x
    have := integral_mono b1 a1 fun p => by
      by_cases hp : p ∈ Set.Icc s z
      · rw [Set.indicator_of_mem hp]
        rcases le_or_gt p x with hxp | hxp
        · have hp' : p ∈ Set.Icc s x := ⟨hp.1, hxp⟩
          rw [Set.indicator_of_mem hp']
        · have hp' : p ∉ Set.Icc s x := fun h' => hxp.not_ge h'.2
          rw [Set.indicator_of_notMem hp']
          linarith
      · rw [Set.indicator_of_notMem hp]
        exact hz' x p _ fun h' => sub_nonpos.2 h'.2
    rw [← a2, ← b2] at this
    rw [hB, hB]
    linarith
  · obtain ⟨-, a2⟩ := priceMixture_gain μ s s b
    have := integral_nonneg (μ := μ) (f := (Set.Icc s b).indicator fun p => p - s)
      fun p => hz s p (Set.Icc s b) fun h' => sub_nonneg.2 h'.1
    rw [← a2] at this
    linarith
  · obtain ⟨-, a2⟩ := priceMixture_gain μ b s b
    have := integral_nonpos (μ := μ) (f := (Set.Icc s b).indicator fun p => p - b)
      fun p => hz' b p (Set.Icc s b) fun h' => sub_nonpos.2 h'.2
    rw [← a2] at this
    rw [hB]
    linarith

/-! ### The distribution of the price -/

/-- For deterministic rules the assumption of `claim_4_4_random_prices` is that of Proposition
4.12. -/
theorem isClosed_iff_upperSemicontinuousOn (hq : IsDeterministicTrade lo hi M) :
    IsClosed {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1} ↔
      UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ} := by
  have hΘ : IsClosed {θ : Fin 2 → ℝ | IsTypeProfile lo hi θ} := by
    have e : {θ : Fin 2 → ℝ | IsTypeProfile lo hi θ} =
        Set.univ.pi fun i => Set.Icc (lo i) (hi i) := by
      ext θ
      rw [Set.mem_univ_pi]
      exact Iff.rfl
    rw [e]
    exact isClosed_set_pi fun i _ => isClosed_Icc
  constructor
  · intro hc θ hθ y hy
    rcases hq θ hθ with h0 | h0
    · have h1 : {θ | IsTypeProfile lo hi θ ∧ M.q θ = 1}ᶜ ∈ 𝓝 θ :=
        hc.isOpen_compl.mem_nhds fun h' => zero_ne_one (h0.symm.trans h'.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with θ' h2 h3
      rcases hq θ' h3 with h4 | h4
      · rw [h4, ← h0]; exact hy
      · exact absurd ⟨h3, h4⟩ h2
    · filter_upwards [self_mem_nhdsWithin] with θ' h3
      refine lt_of_le_of_lt ?_ hy
      rw [h0]
      rcases hq θ' h3 with h4 | h4 <;> rw [h4]
      exact zero_le_one
  · intro hu
    refine isClosed_of_closure_subset fun θ hθ => ?_
    have h1 : IsTypeProfile lo hi θ := closure_minimal (fun θ h' => h'.1) hΘ hθ
    refine ⟨h1, (hq θ h1).resolve_left fun h0 => ?_⟩
    have h2 := hu θ h1 1 (h0.trans_lt zero_lt_one)
    obtain ⟨U, hU, hU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
    obtain ⟨θ', h3, h4⟩ := mem_closure_iff_nhds.1 hθ U hU
    exact lt_irrefl _ ((hU' ⟨h3, h4.1⟩ : M.q θ' < 1).trans_eq h4.2.symm)

/-- Upper semicontinuity for types that are close to given types. -/
theorem usc_near (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ}) {s b : ℝ}
    (hs : s ∈ Set.Icc (lo 0) (hi 0)) (hb : b ∈ Set.Icc (lo 1) (hi 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s' ∈ Set.Icc (lo 0) (hi 0), ∀ b' ∈ Set.Icc (lo 1) (hi 1), |s' - s| < δ →
      |b' - b| < δ → M.q ![s', b'] < M.q ![s, b] + ε := by
  have h1 := hu ![s, b] (trade_isTypeProfile_mk.2 ⟨hs, hb⟩) (M.q ![s, b] + ε)
    (lt_add_of_pos_right _ hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨δ, hδ, fun s' hs' b' hb' h3 h4 => h2 ⟨?_, trade_isTypeProfile_mk.2 ⟨hs', hb'⟩⟩⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ, Fin.forall_fin_two]
  exact ⟨by simpa [Real.dist_eq] using h3, by simpa [Real.dist_eq] using h4⟩

/-- Up to a constant and up to values at jumps, the distribution function of the price: the
probability of trade of the lowest type of the seller with the buyer `p` minus that of the seller
`p` with the lowest type of the buyer. -/
noncomputable def priceDistribution (lo hi : Fin 2 → ℝ) (M : TradeMechanism) (p : ℝ) : ℝ :=
  M.q ![lo 0, nearType lo hi 1 p] - M.q ![nearType lo hi 0 p, lo 1]

namespace IsBalancedTrade

variable (h : IsBalancedTrade lo hi M) (hl : ∀ i, lo i ≤ hi i)
include h hl

theorem priceDistribution_mono : Monotone (priceDistribution lo hi M) := fun x y hxy =>
  sub_le_sub
    (h.monotone ⟨le_rfl, hl 0⟩ (nearType_mem hl 1 x) (nearType_mem hl 1 y)
      (nearType_mono lo hi 1 hxy))
    (h.antitone ⟨le_rfl, hl 1⟩ (nearType_mem hl 0 x) (nearType_mem hl 0 y)
      (nearType_mono lo hi 0 hxy))

variable (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ})
include hu

theorem priceDistribution_right {b : ℝ} (hb : b ∈ Set.Icc (lo 1) (hi 1)) :
    Tendsto (priceDistribution lo hi M) (𝓝[>] b)
      (𝓝 (M.q ![lo 0, b] - M.q ![hi 0, lo 1])) := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hl 0⟩
  have hc : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
  have e : ∀ p, b < p → M.q ![nearType lo hi 0 p, lo 1] = M.q ![hi 0, lo 1] := fun p hp => by
    rcases le_or_gt (hi 0) p with h1 | h1
    · rw [nearType, min_eq_left h1, max_eq_right (hl 0)]
    · have h2 : lo 1 < p := hb.1.trans_lt hp
      have h3 : lo 1 < nearType lo hi 0 p := by
        rw [nearType, min_eq_right h1.le]; exact h2.trans_le (le_max_right _ _)
      rw [(h.no_trade (nearType_mem hl 0 p) hc h3).1,
        (h.no_trade ⟨hl 0, le_rfl⟩ hc (h2.trans h1)).1]
  have hle : ∀ p, b < p → b ≤ nearType lo hi 1 p ∧ nearType lo hi 1 p ≤ p := fun p hp =>
    ⟨(le_min hb.2 hp.le).trans (le_max_right _ _),
      max_le (hb.1.trans hp.le) (min_le_right _ _)⟩
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    rw [priceDistribution, e p hp]
    have := h.monotone ha hb (nearType_mem hl 1 p) (hle p hp).1
    simp only at this
    linarith
  · obtain ⟨δ, hδ, h1⟩ := usc_near hu ha hb (sub_pos.2 hy)
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right b hδ)] with p hp
    rw [priceDistribution, e p hp.1]
    have h2 := hle p hp.1
    have := h1 _ ha _ (nearType_mem hl 1 p) (by simpa using hδ)
      (by rw [abs_of_nonneg (sub_nonneg.2 h2.1)]; linarith [hp.2])
    linarith

theorem priceDistribution_left {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hsb : s ≤ b) :
    Tendsto (priceDistribution lo hi M) (𝓝[<] s) (𝓝 (M.q ![lo 0, b] - M.q ![s, b])) := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hl 0⟩
  have hc : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
  rcases eq_or_lt_of_le hs.1 with has | has
  · -- prices below the lowest type of the seller
    subst has
    rw [sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    replace hp : p < lo 0 := hp
    have e1 : nearType lo hi 0 p = lo 0 := by
      rw [nearType, min_eq_right (hp.le.trans (hl 0)), max_eq_left hp.le]
    rw [priceDistribution, e1]
    rcases le_or_gt (lo 0) (lo 1) with h1 | h1
    · have e2 : nearType lo hi 1 p = lo 1 := by
        rw [nearType, max_eq_left ((min_le_right _ _).trans (hp.le.trans h1))]
      rw [e2, sub_self]
    · have e2 : nearType lo hi 1 p < lo 0 := max_lt h1 ((min_le_right _ _).trans_lt hp)
      rw [(h.no_trade ha (nearType_mem hl 1 p) e2).1, (h.no_trade ha hc h1).1, sub_self]
  -- for `p` slightly below `s`
  have near0 : ∀ p ∈ Set.Ioo (lo 0) s, p ∈ Set.Icc (lo 0) (hi 0) := fun p hp =>
    ⟨hp.1.le, hp.2.le.trans hs.2⟩
  have key : ∃ c < s, lo 0 ≤ c ∧ ∀ p ∈ Set.Ioo c s,
      priceDistribution lo hi M p ≤ M.q ![lo 0, b] - M.q ![s, b] ∧
      ∀ s' ∈ Set.Ioo c p, M.q ![lo 0, b] - M.q ![s', b] ≤ priceDistribution lo hi M p := by
    rcases le_or_gt s (lo 1) with h1 | h1
    · refine ⟨lo 0, has, le_rfl, fun p hp => ?_⟩
      have mp := near0 p hp
      have e2 : nearType lo hi 1 p = lo 1 := by
        rw [nearType, max_eq_left ((min_le_right _ _).trans (hp.2.le.trans h1))]
      rw [priceDistribution, e2, nearType_of_mem mp]
      have a1 := claim_4_4_random_additive h ha mp hc hb hp.1.le hb.1 (hp.2.trans_le h1)
      have a2 : M.q ![s, b] ≤ M.q ![p, b] := h.antitone hb mp hs hp.2.le
      refine ⟨by linarith, fun s' hs' => ?_⟩
      have a3 : M.q ![p, b] ≤ M.q ![s', b] :=
        h.antitone hb (near0 s' ⟨hs'.1, hs'.2.trans hp.2⟩) mp hs'.2.le
      linarith
    · refine ⟨max (lo 0) (lo 1), max_lt has h1, le_max_left _ _, fun p hp => ?_⟩
      have mp := near0 p ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩
      have c1 : lo 1 < p := (le_max_right _ _).trans_lt hp.1
      have mp1 : p ∈ Set.Icc (lo 1) (hi 1) := ⟨c1.le, (hp.2.le.trans hsb).trans hb.2⟩
      rw [priceDistribution, nearType_of_mem mp1, nearType_of_mem mp, (h.no_trade mp hc c1).1,
        sub_zero]
      refine ⟨by linarith [h.disjoint_le mp1 hs hb hp.2 hsb], fun s' hs' => ?_⟩
      have ms' := near0 s' ⟨(le_max_left _ _).trans_lt hs'.1, hs'.2.trans hp.2⟩
      have a1 := claim_4_4_random_additive h ha ms' mp1 hb ms'.1 (hp.2.le.trans hsb) hs'.2
      linarith [(h.bounds ms' mp1).2.2.2.1]
  obtain ⟨c, hcs, hac, hk⟩ := key
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := usc_near hu hs hb (sub_pos.2 hy)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hcs (sub_lt_self s hδ))] with p hp
    obtain ⟨s', hs1, hs2⟩ := exists_between hp.1
    have h2 := (hk p ⟨(le_max_left _ _).trans_lt hp.1, hp.2⟩).2 s'
      ⟨(le_max_left _ _).trans_lt hs1, hs2⟩
    have h3 : s - δ < s' := (le_max_right _ _).trans_lt hs1
    have h4 := h1 s' (near0 s' ⟨hac.trans_lt ((le_max_left _ _).trans_lt hs1), hs2.trans hp.2⟩) b hb
      (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hs2.trans hp.2))]; linarith) (by simpa using hδ)
    linarith
  · filter_upwards [Ioo_mem_nhdsLT hcs] with p hp
    exact (hk p hp).1.trans_lt hy

/-- The price distribution gives the interval `[s, b]` the probability `q(s, b)`, up to the
probability `q(hi_S, lo_B)` with which all types trade. -/
theorem priceDistribution_Icc {s b : ℝ} (hs : s ∈ Set.Icc (lo 0) (hi 0))
    (hb : b ∈ Set.Icc (lo 1) (hi 1)) (hsb : s ≤ b) :
    (h.priceDistribution_mono hl).stieltjesFunction.measure (Set.Icc s b) =
      ENNReal.ofReal (M.q ![s, b] - M.q ![hi 0, lo 1]) := by
  have hm := h.priceDistribution_mono hl
  have e1 : hm.stieltjesFunction b = M.q ![lo 0, b] - M.q ![hi 0, lo 1] := by
    rw [hm.stieltjesFunction_eq]
    exact rightLim_eq_of_tendsto (h.priceDistribution_right hl hu hb)
  have e2 : Function.leftLim hm.stieltjesFunction s = M.q ![lo 0, b] - M.q ![s, b] := by
    have e3 : (hm.stieltjesFunction : ℝ → ℝ) = Function.rightLim (priceDistribution lo hi M) :=
      funext hm.stieltjesFunction_eq
    rw [e3, leftLim_rightLim (hm.tendsto_leftLim s)]
    exact leftLim_eq_of_tendsto
      (h.priceDistribution_left hl hu hs hb hsb)
  rw [StieltjesFunction.measure_Icc, e1, e2]
  congr 1
  ring

/-- There is a distribution of the price under which the probability of trade is `q(θ)`. The
probability `q(hi_S, lo_B)`, which is positive only if `hi_S ≤ lo_B`, is assigned to the price at
which these types trade on average. -/
theorem exists_price_law : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Set.univ ≤ 1 ∧
    (∀ θ, IsTypeProfile lo hi θ → M.q θ = (priceMixture μ).q θ) ∧
    M.tS ![hi 0, lo 1] = (priceMixture μ).tS ![hi 0, lo 1] := by
  have ha : lo 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨le_rfl, hl 0⟩
  have hd : hi 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨hl 1, le_rfl⟩
  have hs1 : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hl 0, le_rfl⟩
  have hb0 : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
  rcases lt_or_ge (hi 1) (lo 0) with hno | hyes
  · -- no trade at all
    refine ⟨0, inferInstance, by simp, fun θ hθ => ?_, ?_⟩
    · have := (h.no_trade (hθ 0) (hθ 1) ((hθ 1).2.trans_lt (hno.trans_le (hθ 0).1))).1
      rw [trade_eta] at this
      rw [this]; simp [priceMixture]
    · rw [(h.no_trade hs1 hb0 ((hl 1).trans_lt (hno.trans_le (hl 0)))).2]; simp [priceMixture]
  set m := M.q ![hi 0, lo 1] with hm
  obtain ⟨-, b1, b2, m0, -⟩ := h.bounds hs1 hb0
  rw [← hm] at b1 b2 m0
  -- the price of the types `hi_S`, `lo_B`
  obtain ⟨K, hK1, hK2⟩ : ∃ K, K * m = M.tS ![hi 0, lo 1] ∧ (m ≠ 0 → hi 0 ≤ K ∧ K ≤ lo 1) := by
    by_cases hm0 : m = 0
    · rw [hm0] at b1 b2
      exact ⟨0, by rw [zero_mul]; exact le_antisymm (by linarith) (by linarith),
        fun h' => absurd hm0 h'⟩
    · have hmp : 0 < m := lt_of_le_of_ne m0 (Ne.symm hm0)
      exact ⟨M.tS ![hi 0, lo 1] / m, div_mul_cancel₀ _ hm0,
        fun _ => ⟨(le_div_iff₀ hmp).2 b1, (div_le_iff₀ hmp).2 b2⟩⟩
  set ν := (h.priceDistribution_mono hl).stieltjesFunction.measure with hν
  set μ := (ν + ENNReal.ofReal m • Measure.dirac K).restrict (Set.Icc (lo 0) (hi 1)) with hμ
  have hI : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1), s ≤ b →
      μ (Set.Icc s b) = ENNReal.ofReal (M.q ![s, b]) := fun s hs b hb hsb => by
    have c1 : m ≤ M.q ![s, b] :=
      (h.antitone hb0 hs hs1 hs.2).trans (h.monotone hs hb0 hb hb.1)
    have c2 : ENNReal.ofReal m • Measure.dirac K (Set.Icc s b) = ENNReal.ofReal m := by
      by_cases hm0 : m = 0
      · rw [hm0]; simp
      · have c3 : K ∈ Set.Icc s b := ⟨hs.2.trans (hK2 hm0).1, (hK2 hm0).2.trans hb.1⟩
        rw [Measure.dirac_apply_of_mem c3, smul_eq_mul, mul_one]
    rw [hμ, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Icc hs.1 hb.2), Measure.add_apply, Measure.smul_apply, c2,
      hν, h.priceDistribution_Icc hl hu hs hb hsb, ← ENNReal.ofReal_add (sub_nonneg.2 c1) m0,
      sub_add_cancel]
  have hmass : μ Set.univ ≤ 1 := by
    have c1 : μ Set.univ = μ (Set.Icc (lo 0) (hi 1)) := by
      rw [hμ, Measure.restrict_apply_univ, Measure.restrict_apply_self]
    rw [c1, hI _ ha _ hd hyes]
    exact ENNReal.ofReal_le_one.2 (h.bounds ha hd).2.2.2.2
  refine ⟨μ, ⟨hmass.trans_lt ENNReal.one_lt_top⟩, hmass, fun θ hθ => ?_, ?_⟩
  · rcases le_or_gt (θ 0) (θ 1) with h1 | h1
    · have c1 := hI _ (hθ 0) _ (hθ 1) h1
      rw [trade_eta] at c1
      change _ = (μ (Set.Icc (θ 0) (θ 1))).toReal
      rw [c1, ENNReal.toReal_ofReal (h.random θ hθ).1]
    · have c1 := (h.no_trade (hθ 0) (hθ 1) h1).1
      rw [trade_eta] at c1
      change _ = (μ (Set.Icc (θ 0) (θ 1))).toReal
      rw [c1, Set.Icc_eq_empty (not_le.2 h1)]
      simp
  · change _ = ∫ p in Set.Icc (hi 0) (lo 1), p ∂μ
    rcases le_or_gt (hi 0) (lo 1) with h1 | h1
    · have c1 : μ.restrict (Set.Icc (hi 0) (lo 1)) = ENNReal.ofReal m • Measure.dirac K := by
        have c2 : ν.restrict (Set.Icc (hi 0) (lo 1)) = 0 := by
          rw [Measure.restrict_eq_zero, hν, h.priceDistribution_Icc hl hu hs1 hb0 h1]
          simp
        rw [hμ, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.2 (Set.Icc_subset_Icc (hl 0) (hl 1)), Measure.restrict_add, c2,
          zero_add, Measure.restrict_smul]
        by_cases hm0 : m = 0
        · rw [hm0]; simp
        · rw [Measure.restrict_eq_self_of_ae_mem]
          rw [ae_dirac_eq]
          exact Filter.eventually_pure.2 (hK2 hm0)
      rw [c1, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal m0, smul_eq_mul,
        mul_comm]
      exact hK1.symm
    · rw [Set.Icc_eq_empty (not_le.2 h1), Measure.restrict_empty, integral_zero_measure]
      exact (h.no_trade hs1 hb0 h1).2

end IsBalancedTrade

/-- **Proposition 4.12 for random trading rules** (an extension of Börgers, p. 93). Let the
probability of trade be upper semicontinuous on the set of type vectors. The mechanism is dominant
strategy incentive-compatible, ex post individually rational and ex post exactly budget balanced iff
the good is offered at a random price: there is a measure `μ` with total mass at most one such that
`q(θ) = μ [θ_S, θ_B]` and `t_S(θ) = t_B(θ) = ∫_{[θ_S, θ_B]} p dμ(p)` at every type vector. -/
theorem claim_4_4_random_prices (hl : ∀ i, lo i ≤ hi i)
    (hu : UpperSemicontinuousOn M.q {θ | IsTypeProfile lo hi θ}) :
    IsBalancedTrade lo hi M ↔ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Set.univ ≤ 1 ∧
      ∀ θ, IsTypeProfile lo hi θ → M.q θ = (priceMixture μ).q θ ∧
        M.tS θ = (priceMixture μ).tS θ ∧ M.tB θ = (priceMixture μ).tB θ := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hmass, h1, h2⟩ := h.exists_price_law hl hu
    have h' := priceMixture_spec lo hi μ hmass
    have hq : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.q ![s, b] = (priceMixture μ).q ![s, b] := fun s hs b hb =>
      h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    have hs1 : hi 0 ∈ Set.Icc (lo 0) (hi 0) := ⟨hl 0, le_rfl⟩
    have hb0 : lo 1 ∈ Set.Icc (lo 1) (hi 1) := ⟨le_rfl, hl 1⟩
    -- the difference of the transfers depends neither on `s` nor on `b`
    have ht : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.tS ![s, b] = (priceMixture μ).tS ![s, b] := fun s hs b hb => by
      have e1 := h.seller_diff hb hs hs1
      have e2 := h'.seller_diff hb hs hs1
      have e3 := h.buyer_diff hs1 hb0 hb
      have e4 := h'.buyer_diff hs1 hb0 hb
      have i1 : ∫ x in s..hi 0, M.q ![x, b] = ∫ x in s..hi 0, (priceMixture μ).q ![x, b] :=
        intervalIntegral.integral_congr fun x hx => hq x (Set.uIcc_subset_Icc hs hs1 hx) b hb
      have i2 : ∫ y in lo 1..b, M.q ![hi 0, y] = ∫ y in lo 1..b, (priceMixture μ).q ![hi 0, y] :=
        intervalIntegral.integral_congr fun y hy => hq _ hs1 y (Set.uIcc_subset_Icc hb0 hb hy)
      rw [i1, hq s hs b hb, hq _ hs1 b hb] at e1
      rw [i2, hq _ hs1 b hb, hq _ hs1 _ hb0, h2] at e3
      linarith
    refine ⟨μ, hμ, hmass, fun θ hθ => ?_⟩
    have h3 := ht _ (hθ 0) _ (hθ 1)
    rw [trade_eta] at h3
    exact ⟨h1 θ hθ, h3, (isBalanced_trade_iff.1 h.balanced θ hθ).trans h3⟩
  · rintro ⟨μ, hμ, hmass, h1⟩
    have h' := priceMixture_spec lo hi μ hmass
    have hq : ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ b ∈ Set.Icc (lo 1) (hi 1),
        M.q ![s, b] = (priceMixture μ).q ![s, b] ∧ M.tS ![s, b] = (priceMixture μ).tS ![s, b] ∧
          M.tB ![s, b] = (priceMixture μ).tB ![s, b] := fun s hs b hb =>
      h1 _ (trade_isTypeProfile_mk.2 ⟨hs, hb⟩)
    refine ⟨fun θ hθ => by rw [(h1 θ hθ).1]; exact h'.random θ hθ, isDSIC_trade_iff.2 ⟨?_, ?_⟩,
      isExPostIR_trade_iff.2 fun s hs b hb => ?_, isBalanced_trade_iff.2 fun θ hθ => ?_⟩
    · intro b hb x hx z hz
      rw [(hq z hz b hb).1, (hq z hz b hb).2.1, (hq x hx b hb).1, (hq x hx b hb).2.1]
      exact (isDSIC_trade_iff.1 h'.dsic).1 b hb x hx z hz
    · intro s hs x hx z hz
      rw [(hq s hs z hz).1, (hq s hs z hz).2.2, (hq s hs x hx).1, (hq s hs x hx).2.2]
      exact (isDSIC_trade_iff.1 h'.dsic).2 s hs x hx z hz
    · rw [(hq s hs b hb).1, (hq s hs b hb).2.1, (hq s hs b hb).2.2]
      exact isExPostIR_trade_iff.1 h'.rational s hs b hb
    · rw [(h1 θ hθ).2.1, (h1 θ hθ).2.2]
      exact isBalanced_trade_iff.1 h'.balanced θ hθ

end Borgers.DominantExamples
