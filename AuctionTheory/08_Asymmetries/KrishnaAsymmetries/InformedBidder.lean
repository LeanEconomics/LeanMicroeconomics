/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.TwoBidderBeliefs
import KrishnaPrivateValues.FirstPrice

/-!
# Proposition 8.1: an informed and an uninformed bidder

Krishna, *Auction Theory*, §8.3, pp. 120-122. The object is worth `X₁` to both bidders. Bidder 1
knows `X₁`; bidder 2 only knows its distribution `F`. They take part in a first-price auction.

* `informedProfit`, `uninformedProfit`: the expected profit of either bidder from a bid.
* `IsInformedEq D β H`: bidder 1 follows the strategy `β`, bidder 2 draws her bid from the law `H`,
  and no other bid of bidder 1, for any `x`, and no other pure or mixed strategy of bidder 2 is
  better.
* `informedBid D x = E[X₁ | X₁ ≤ x]`, (8.1), and `uninformedLaw D`, the law of `β(X₁)`, (8.2).
* `proposition_8_1`: the equilibrium. `equation_8_3`: the derivative in its proof.
* `claim_8_3_no_pure`: there is no equilibrium in which bidder 2 uses a pure strategy.
* `claim_8_3_same_as_private`, `claim_8_3_zero_profit`, `claim_8_3_signal`: the remarks on
  pp. 120-122.

The value may be unbounded (`ω = ∞`), but its mean is finite, as in §2.1.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.Foundations.ValueDist
open Krishna.PrivateValues Krishna.InterdependentValues

/-! ### The game -/

theorem firstPrice_two_payoff (b : Fin 2 → ℝ) (i : Fin 2) (v : ℝ) :
    (firstPrice (Fin 2) 0).payoff b i v = winShare (b i) (b i.rev) * (v - b i) := by
  rw [firstPrice_payoff, winProb_eq_winShare, sub_zero, sub_zero]

/-- The expected profit of the informed bidder who bids `b` for an object worth `x`, if the bid of
the uninformed bidder has the law `H`. -/
noncomputable def informedProfit (H : Measure ℝ) (x b : ℝ) : ℝ :=
  ∫ y, (firstPrice (Fin 2) 0).payoff ![b, y] 0 x ∂H

/-- The expected profit of the uninformed bidder from the bid `b`, if the informed bidder follows
the strategy `β`. The value of the object is `x` for both. -/
noncomputable def uninformedProfit (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x, (firstPrice (Fin 2) 0).payoff ![β x, b] 1 x ∂D.law

/-- **Equilibrium** (Krishna, p. 121): `β(x)` is an optimal bid of the informed bidder for every
value `x`, and no pure or mixed strategy of the uninformed bidder is better than `H`. -/
def IsInformedEq (D : ValueDist) (β : ℝ → ℝ) (H : Measure ℝ) : Prop :=
  (∀ x ∈ closedSupport D.ω, ∀ b, informedProfit H x b ≤ informedProfit H x (β x)) ∧
    (∀ b, uninformedProfit D β b ≤ ∫ b', uninformedProfit D β b' ∂H) ∧
    ∀ K : Measure ℝ, IsProbabilityMeasure K →
      ∫ b', uninformedProfit D β b' ∂K ≤ ∫ b', uninformedProfit D β b' ∂H

theorem informedProfit_eq (H : Measure ℝ) (x b : ℝ) :
    informedProfit H x b = ∫ y, winShare b y * (x - b) ∂H :=
  integral_congr_ae (.of_forall fun y => firstPrice_two_payoff ![b, y] 0 x)

theorem uninformedProfit_eq (D : ValueDist) (β : ℝ → ℝ) (b : ℝ) :
    uninformedProfit D β b = ∫ x, winShare b (β x) * (x - b) ∂D.law :=
  integral_congr_ae (.of_forall fun x => firstPrice_two_payoff ![β x, b] 1 x)

/-- **(8.1)** (Krishna, p. 121): the strategy `β(x) = E[X₁ | X₁ ≤ x]` of the informed bidder. (The
condition has probability zero for `x = 0`; the bid is `0` then.) -/
noncomputable def informedBid (D : ValueDist) (x : ℝ) : ℝ :=
  ∫ y, y ∂(ProbabilityTheory.cond D.law (Set.Iic x))

/-- **(8.2)** (Krishna, p. 121): the mixed strategy of the uninformed bidder, the law of
`β(X₁)`. -/
noncomputable def uninformedLaw (D : ValueDist) : Measure ℝ := D.law.map (informedBid D)

/-- **The informed bidder bids as with private values** (Krishna, p. 122): `β` is the equilibrium
strategy of Proposition 2.2 for two bidders. -/
theorem informedBid_eq (D : ValueDist) : informedBid D = firstPriceBid D 2 := by
  have := D.noAtoms_law
  funext x
  have h1 : orderStatLaw D.law (2 - 1) 1 = D.law := by
    rw [← highestDist_law D (m := 2 - 1) le_rfl, highestDist_one_law]
  rw [informedBid, firstPriceBid, h1, ProbabilityTheory.cond, ProbabilityTheory.cond,
    measure_congr Iio_ae_eq_Iic, Measure.restrict_congr_set Iio_ae_eq_Iic]

theorem informedBid_measurable (D : ValueDist) : Measurable (informedBid D) := by
  rw [informedBid_eq]; exact (firstPriceBid_monotone D le_rfl).measurable

theorem isProbabilityMeasure_uninformedLaw (D : ValueDist) :
    IsProbabilityMeasure (uninformedLaw D) := by
  have := D.isProbabilityMeasure_law
  refine ⟨?_⟩
  rw [uninformedLaw, Measure.map_apply (informedBid_measurable D) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- **(8.2)** (Krishna, p. 121): `H(b) = Prob[β(X₁) ≤ b]`. -/
theorem equation_8_2 (D : ValueDist) (b : ℝ) :
    (uninformedLaw D).real (Set.Iic b) = D.law.real {x | informedBid D x ≤ b} :=
  map_measureReal_apply (informedBid_measurable D) measurableSet_Iic

/-! ### The informed bidder -/

/-- Bidder 1 faces the same distribution of competing bids as with private values. -/
theorem informedProfit_eq_interim (D : ValueDist) (x b : ℝ) :
    informedProfit (uninformedLaw D) x b = (firstPrice (Fin 2) 0).interimPayoff (fun _ => D.law)
      (fun _ => firstPriceBid D 2) 0 x b := by
  have := D.isProbabilityMeasure_law
  have hm : Measurable fun y => winShare b y * (x - b) := (measurable_winShare b).mul_const _
  have hβ := (firstPriceBid_monotone D (N := 2) le_rfl).measurable
  rw [informedProfit_eq, uninformedLaw,
    integral_map (informedBid_measurable D).aemeasurable hm.aestronglyMeasurable, informedBid_eq,
    Format.interimPayoff]
  have hp := measurePreserving_eval (fun _ : Fin 2 => D.law) 1
  have h2 : ∫ t, winShare b (firstPriceBid D 2 t) * (x - b) ∂D.law =
      ∫ y : Fin 2 → ℝ, winShare b (firstPriceBid D 2 (y 1)) * (x - b)
        ∂(Measure.pi fun _ => D.law) := by
    have h3 := integral_map (μ := Measure.pi fun _ : Fin 2 => D.law) hp.measurable.aemeasurable
      (hm.comp hβ).aestronglyMeasurable
    rw [hp.map_eq] at h3
    exact h3
  rw [h2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [firstPrice_two_payoff, Function.update_self]
  congr 2

/-- **The profit of bidder 1** who bids `β(z)` (Krishna, p. 121):
`H(β(z)) (x - β(z)) = F(z) (x - β(z))`. -/
theorem claim_8_3_informed_profit (D : ValueDist) (x : ℝ) {z : ℝ} (hz : z ∈ closedSupport D.ω) :
    informedProfit (uninformedLaw D) x (informedBid D z) = D.F z * (x - informedBid D z) ∧
      (uninformedLaw D).real (Set.Iic (informedBid D z)) = D.F z := by
  have h1 := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  constructor
  · rw [informedProfit_eq_interim, informedBid_eq,
      firstPrice_interimPayoff_symmetric h1 0 x hz (firstPriceBid_nonneg D le_rfl z)]
    simp
  · rw [equation_8_2, D.F_eq_measureReal, informedBid_eq]
    refine measureReal_congr ?_
    filter_upwards [D.ae_mem_openSupport] with t ht
    exact propext (h1.le_iff_le (openSupport_subset_closedSupport _ ht) hz)

/-- **(8.3)** and the steps around it (Krishna, p. 121). At an interior signal `z` the function
`F β` has the derivative `z f(z)`; and the derivative of bidder 1's profit `F(z) (x - β(z))` is
`f(z) (x - β(z)) - F(z) β'(z) = f(z) x - (F β)'(z) = f(z) (x - z)`. So it is positive for `z < x`
and negative for `z > x`. -/
theorem equation_8_3 (D : ValueDist) (x : ℝ) {z : ℝ} (hz : z ∈ openSupport D.ω) :
    D.F z * informedBid D z = ∫ t in (0 : ℝ)..z, t * D.f t ∧
      HasDerivAt (fun z => D.F z * informedBid D z) (z * D.f z) z ∧
      HasDerivAt (fun z => D.F z * (x - informedBid D z)) (D.f z * (x - z)) z ∧
      D.f z * (x - informedBid D z) - D.F z * deriv (informedBid D) z = D.f z * (x - z) := by
  have hF : ∀ y, 0 ≤ y → D.F y * firstPriceBid D 2 y = y * D.F y - ∫ t in (0 : ℝ)..y, D.F t :=
    fun y hy => by simpa using firstPriceBid_F_mul D (N := 2) le_rfl hy
  have h1 : HasDerivAt (fun z => D.F z * informedBid D z) (z * D.f z) z := by
    have h2 := ((hasDerivAt_id z).mul (D.hasDerivAt_F hz)).sub
      (D.F_continuous.integral_hasStrictDerivAt 0 z).hasDerivAt
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz.1] with y hy
    rw [informedBid_eq, hF y (le_of_lt hy)]
    rfl
  have h3 : HasDerivAt (fun z => D.F z * (x - informedBid D z)) (D.f z * (x - z)) z := by
    refine (((D.hasDerivAt_F hz).mul_const x).sub h1).congr_deriv (by ring) |>.congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  refine ⟨by rw [informedBid_eq, hF z hz.1.le, D.integral_id_mul_f hz.1.le], h1, h3, ?_⟩
  have h4 : HasDerivAt (informedBid D) (deriv (informedBid D) z) z := by
    rw [informedBid_eq]
    exact (firstPriceBid_hasDerivAt D le_rfl hz).1.differentiableAt.hasDerivAt
  have h5 := (D.hasDerivAt_F hz).mul (h4.const_sub x)
  have h6 := h5.unique h3
  linarith

/-! ### The uninformed bidder -/

/-- Above the support the condition `X₁ ≤ x` is void. -/
theorem informedBid_of_ge (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    (∀ x, informedBid D x ≤ D.mean) ∧
      ∀ b, (∀ y ∈ openSupport D.ω, informedBid D y < b) → D.mean ≤ b := by
  have hj := claim_2_j D
  have hle : ∀ x, informedBid D x ≤ D.mean := fun x => by
    rw [informedBid_eq, ← hj]; exact (claim_2_i D hD le_rfl x).1
  refine ⟨hle, fun b hb => ?_⟩
  rw [informedBid_eq] at hb
  have ht : Tendsto (firstPriceBid D 2) atTop (nhds D.mean) := by
    rw [← hj]; exact firstPriceBid_tendsto D hD le_rfl
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hy0, hy⟩ := ((eventually_ge_atTop 1).and (ht.eventually_const_lt hlt)).exists
  have hy0' : 0 < y := lt_of_lt_of_le one_pos hy0
  by_cases hyω : (y : EReal) < D.ω
  · exact lt_asymm hy (hb y ⟨hy0', hyω⟩)
  -- the support ends at a real number
  have htop : D.ω ≠ ⊤ := fun h => hyω (h ▸ EReal.coe_lt_top y)
  have hbot : D.ω ≠ ⊥ := fun h => by have := D.ω_pos; rw [h] at this; exact not_lt_bot this
  obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w := ⟨D.ω.toReal, (EReal.coe_toReal htop hbot).symm⟩
  have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
  have hwy : w ≤ y := by rw [hw] at hyω; exact_mod_cast not_lt.1 hyω
  have hconst : ∀ u, w ≤ u → D.F u * firstPriceBid D 2 u = D.mean := fun u hu => by
    have h1 := D.setIntegral_law_Iio (fun t => t) (hw0.le.trans hu)
    have h2 := firstPriceBid_F_mul D (N := 2) le_rfl (hw0.le.trans hu)
    rw [D.integral_id_mul_f (hw0.le.trans hu)] at h1
    simp only [Nat.add_one_sub_one, pow_one] at h2
    rw [h2, ← h1, mean, ← setIntegral_univ (μ := D.law) (f := fun x => x)]
    refine setIntegral_congr_set ?_
    filter_upwards [D.ae_mem_openSupport] with t ht
    refine propext ⟨fun _ => trivial, fun _ => ?_⟩
    have : t < w := by have := ht.2; rw [hw] at this; exact_mod_cast this
    exact this.trans_le hu
  have hwm : firstPriceBid D 2 w = D.mean := by
    have := hconst w le_rfl
    rwa [D.F_eq_one (by rw [hw]), one_mul] at this
  have hc := (firstPriceBid_continuous D (N := 2) le_rfl).continuousAt (x := w)
  have hev := hc.eventually_const_lt (by rw [hwm]; exact hlt : b < firstPriceBid D 2 w)
  have hev1 : ∀ᶠ u in nhds w, 0 < u := Ioi_mem_nhds hw0
  have hev2 : ∀ᶠ u in nhdsWithin w (Set.Iio w), b < firstPriceBid D 2 u ∧ 0 < u ∧ u < w :=
    (hev.filter_mono nhdsWithin_le_nhds).and
      ((hev1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨u, hu1, hu2, hu3⟩ := hev2.exists
  exact lt_asymm hu1 (hb u ⟨hu2, by rw [hw]; exact_mod_cast hu3⟩)

/-- **The expected profit of the uninformed bidder** (Krishna, p. 122): it is `0` for every bid up
to `E[X₁]`, and `E[X₁] - b < 0` for `b > E[X₁]`. -/
theorem uninformedProfit_informedBid (D : ValueDist) (hD : Integrable (fun x => x) D.law) (b : ℝ) :
    uninformedProfit D (informedBid D) b = min 0 (D.mean - b) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  obtain ⟨hle, hge⟩ := informedBid_of_ge D hD
  have hmean : 0 ≤ D.mean := by
    have := hle 0
    rwa [informedBid_eq, firstPriceBid_of_nonpos D le_rfl le_rfl] at this
  rw [uninformedProfit_eq]
  rcases lt_or_ge b 0 with hb | hb
  · rw [min_eq_left (by linarith)]
    simp [winShare_of_neg hb]
  rcases firstPriceBid_cover D (N := 2) le_rfl hb with ⟨z, hz, hzb⟩ | hall
  · have hbm : b ≤ D.mean := by rw [← hzb, ← informedBid_eq]; exact hle z
    rw [min_eq_left (sub_nonneg.2 hbm)]
    have h1 : ∫ x, winShare b (informedBid D x) * (x - b) ∂D.law =
        ∫ x in Set.Iio z, (x - b) ∂D.law := by
      rw [← integral_indicator measurableSet_Iio]
      refine integral_congr_ae ?_
      filter_upwards [D.ae_mem_openSupport,
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) z)] with x hx hne
      have hs := firstPriceBid_strictMonoOn D (N := 2) le_rfl
      have hx' := openSupport_subset_closedSupport _ hx
      rw [informedBid_eq, ← hzb]
      rcases lt_trichotomy x z with h | h | h
      · rw [winShare_of_lt (firstPriceBid_nonneg D le_rfl z) (hs hx' hz h), one_mul,
          Set.indicator_of_mem (show x ∈ Set.Iio z from h)]
      · exact absurd h hne
      · rw [winShare_of_gt (hs hz hx' h), zero_mul,
          Set.indicator_of_notMem fun hc : x ∈ Set.Iio _ => lt_asymm h hc]
    have h2 := firstPriceBid_F_mul D (N := 2) le_rfl hz.1
    simp only [Nat.add_one_sub_one, pow_one] at h2
    rw [h1, integral_sub hD.integrableOn (integrable_const b).integrableOn,
      D.setIntegral_law_Iio (fun t => t) hz.1, D.integral_id_mul_f hz.1, ← h2, setIntegral_const,
      D.law_real_Iio, hzb, smul_eq_mul, sub_self]
  · rw [← informedBid_eq] at hall
    have hbm := hge b hall
    rw [min_eq_right (sub_nonpos.2 hbm)]
    have h1 : ∫ x, winShare b (informedBid D x) * (x - b) ∂D.law = ∫ x, (x - b) ∂D.law := by
      refine integral_congr_ae ?_
      filter_upwards [D.ae_mem_openSupport] with x hx
      rw [winShare_of_lt hb (hall x hx), one_mul]
    rw [h1, integral_sub hD (integrable_const b)]
    simp [mean]

/-- The bids of the uninformed bidder lie in `(0, E[X₁])`. -/
theorem uninformedLaw_support (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∀ᵐ b ∂(uninformedLaw D), b ∈ Set.Ioo 0 D.mean := by
  refine (ae_map_iff (informedBid_measurable D).aemeasurable measurableSet_Ioo).2 ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  rw [informedBid_eq]
  refine ⟨(firstPriceBid_mem_Ioo D le_rfl hx.1).1, ?_⟩
  rw [← claim_2_j D]
  exact (claim_2_i D hD le_rfl x).2 hx.2

/-- **Second remark on p. 122** (Krishna): the expected profit of the uninformed bidder in the
equilibrium is exactly zero. -/
theorem claim_8_3_zero_profit (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∫ b, uninformedProfit D (informedBid D) b ∂(uninformedLaw D) = 0 := by
  refine integral_eq_zero_of_ae ((uninformedLaw_support D hD).mono fun b hb => ?_)
  simp only [Pi.zero_apply]
  rw [uninformedProfit_informedBid D hD, min_eq_left (sub_nonneg.2 hb.2.le)]

/-- **Proposition 8.1** (Krishna, p. 121). In a first-price auction in which bidder 1 knows the
common value `X₁` and bidder 2 only knows its distribution, the following is an equilibrium: bidder
1 bids `β(x) = E[X₁ | X₁ ≤ x]`, and bidder 2 chooses her bid at random from `[0, E[X₁]]` according
to the law `H` of `β(X₁)`. No bid of bidder 1 is better at any value `x` in the closed support, and
no pure or mixed strategy of bidder 2 is better. -/
theorem proposition_8_1 (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    IsInformedEq D (informedBid D) (uninformedLaw D) := by
  have hz := claim_8_3_zero_profit D hD
  have hu : ∀ b, uninformedProfit D (informedBid D) b ≤ 0 := fun b => by
    rw [uninformedProfit_informedBid D hD]; exact min_le_left _ _
  refine ⟨fun x hx b => ?_, fun b => by rw [hz]; exact hu b, fun K _ => ?_⟩
  · have h1 := proposition_2_2 (ι := Fin 2) D
    rw [Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
      (firstPriceBid_monotone D (by simp)).measurable.aemeasurable] at h1
    have h2 := h1 0 x hx b
    simp only [Fintype.card_fin] at h2
    rw [informedProfit_eq_interim, informedProfit_eq_interim, informedBid_eq]
    exact h2
  · rw [hz]; exact integral_nonpos hu

/-- **Why bids above `E[X₁]` are not used** (Krishna, pp. 121-122): such a bid wins for sure. Either
bidder would gain by a lower bid: the profit of bidder 1 is `x - b`, and that of bidder 2 is
`E[X₁] - b < 0`. -/
theorem claim_8_3_high_bids (D : ValueDist) (hD : Integrable (fun x => x) D.law) {b : ℝ}
    (hb : D.mean < b) :
    (∀ x, informedProfit (uninformedLaw D) x b = x - b ∧ informedProfit (uninformedLaw D) x b <
        informedProfit (uninformedLaw D) x ((D.mean + b) / 2)) ∧
      uninformedProfit D (informedBid D) b < 0 := by
  have := isProbabilityMeasure_uninformedLaw D
  have hmean : 0 ≤ D.mean := by
    have := (informedBid_of_ge D hD).1 0
    rwa [informedBid_eq, firstPriceBid_of_nonpos D le_rfl le_rfl] at this
  have key : ∀ x b, D.mean < b → informedProfit (uninformedLaw D) x b = x - b := fun x b hb => by
    have h1 : ∫ y, winShare b y * (x - b) ∂(uninformedLaw D) =
        ∫ _y, (x - b) ∂(uninformedLaw D) :=
      integral_congr_ae ((uninformedLaw_support D hD).mono fun y hy => by
        simp only
        rw [winShare_of_lt (hmean.trans hb.le) (hy.2.trans hb), one_mul])
    rw [informedProfit_eq, h1]
    simp
  refine ⟨fun x => ⟨key x b hb, ?_⟩, ?_⟩
  · rw [key x b hb, key x _ (by linarith)]; linarith
  · rw [uninformedProfit_informedBid D hD, min_eq_right (by linarith)]; linarith

/-- **The profit of bidder 2 when she wins** (Krishna, p. 122): for a bid `b = β(z)` with `z > 0`,
`E[X₁ | β(X₁) < b] = β(β⁻¹(b)) = b`. -/
theorem claim_8_3_winning (D : ValueDist) {z : ℝ} (hz : z ∈ closedSupport D.ω) :
    ∫ x, x ∂(ProbabilityTheory.cond D.law {x | informedBid D x < informedBid D z}) =
      informedBid D z := by
  have := D.noAtoms_law
  have hs := firstPriceBid_strictMonoOn D (N := 2) le_rfl
  have h1 : {x | informedBid D x < informedBid D z} =ᵐ[D.law] Set.Iic z := by
    refine EventuallyEq.trans ?_ Iio_ae_eq_Iic
    filter_upwards [D.ae_mem_openSupport] with t ht
    rw [informedBid_eq]
    exact propext (hs.lt_iff_lt (openSupport_subset_closedSupport _ ht) hz)
  rw [ProbabilityTheory.cond, measure_congr h1, Measure.restrict_congr_set h1]
  rfl

/-! ### Remarks -/

/-- A variable that is positive almost surely has a positive expectation. -/
theorem integral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hi : Integrable g μ) (h : ∀ᵐ x ∂μ, 0 < g x) :
    0 < ∫ x, g x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (h.mono fun x hx => hx.le) hi, pos_iff_ne_zero]
  intro h0
  have h1 : ∀ᵐ x ∂μ, False := by
    filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hn
    exact hn hx.ne'
  obtain ⟨x, hx⟩ := h1.exists
  exact hx

/-- **First remark on p. 122** (Krishna): `β` is the equilibrium strategy of the symmetric
first-price auction with two bidders and independent private values with the distribution `F`; and
the bid of bidder 2 has the same law as the bid of a rival there. -/
theorem claim_8_3_same_as_private (D : ValueDist) :
    (firstPrice (Fin 2) 0).IsSymmetricEq D (informedBid D) ∧
      uninformedLaw D = D.law.map (firstPriceBid D 2) := by
  rw [uninformedLaw, informedBid_eq]
  refine ⟨?_, rfl⟩
  have h := proposition_2_2 (ι := Fin 2) D
  simpa using h

/-- **An independent signal of bidder 2 is useless** (Krishna, p. 120). If bidder 2 has a signal
`X₂` that is independent of `X₁`, and she bids `σ(X₂)`, then her expected profit is the average of
the profits from the bids `σ(x₂)`, and it is at most zero, whatever `σ`. -/
theorem claim_8_3_signal (D : ValueDist) (hD : Integrable (fun x => x) D.law) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {σ : ℝ → ℝ} (hσ : Measurable σ) (hσi : Integrable σ ν) :
    ∫ p, (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1 ∂(D.law.prod ν) =
        ∫ x₂, uninformedProfit D (informedBid D) (σ x₂) ∂ν ∧
      ∫ p, (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1 ∂(D.law.prod ν) ≤
        0 := by
  have := D.isProbabilityMeasure_law
  have hint : Integrable (fun p : ℝ × ℝ =>
      (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1) (D.law.prod ν) := by
    have hb : Measurable fun p : ℝ × ℝ => (![informedBid D p.1, σ p.2] : Fin 2 → ℝ) :=
      measurable_pi_iff.2 fun i => by
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
        · exact (informedBid_measurable D).comp measurable_fst
        · exact hσ.comp measurable_snd
    have hm := ((firstPrice_isMeasurable (ι := Fin 2) 0).payoff 1).comp (hb.prodMk measurable_fst)
    refine ((hD.comp_fst ν).abs.add (hσi.comp_snd D.law).abs).mono' hm.aestronglyMeasurable
      (.of_forall fun p => ?_)
    change ‖(firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1‖ ≤ |p.1| + |σ p.2|
    rw [firstPrice_two_payoff, Real.norm_eq_abs, abs_mul]
    change |winShare (σ p.2) (informedBid D p.1)| * |p.1 - σ p.2| ≤ _
    obtain ⟨h0, h1⟩ := winShare_mem (σ p.2) (informedBid D p.1)
    rw [abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_sub _ _)
  have h1 : ∫ p, (firstPrice (Fin 2) 0).payoff ![informedBid D p.1, σ p.2] 1 p.1 ∂(D.law.prod ν) =
      ∫ x₂, uninformedProfit D (informedBid D) (σ x₂) ∂ν := integral_prod_symm _ hint
  refine ⟨h1, ?_⟩
  rw [h1]
  exact integral_nonpos fun x₂ => by
    rw [uninformedProfit_informedBid D hD]; exact min_le_left _ _

/-- **No pure strategy of bidder 2** (Krishna, p. 121): there is no equilibrium in which the
uninformed bidder always bids a certain amount `b`, whatever the strategy of the informed bidder. If
`b` is less than some value `x`, the informed bidder has no optimal bid at `x`; if `b` is at least
as high as all values, she wins and makes a loss; and if she stays out, the informed bidder bids
zero, so that she would gain by a small bid. -/
theorem claim_8_3_no_pure (D : ValueDist) (hD : Integrable (fun x => x) D.law) (β : ℝ → ℝ)
    (b : ℝ) : ¬ IsInformedEq D β (Measure.dirac b) := by
  have := D.isProbabilityMeasure_law
  rintro ⟨h1, h2, -⟩
  have e1 : ∀ x a, informedProfit (Measure.dirac b) x a = winShare a b * (x - a) := fun x a => by
    rw [informedProfit_eq, integral_dirac]
  rw [integral_dirac] at h2
  simp only [e1] at h1
  have hmean : 0 < D.mean :=
    integral_pos_of_ae_pos hD (D.ae_mem_openSupport.mono fun x hx => hx.1)
  rcases lt_or_ge b 0 with hb | hb
  · -- bidder 2 stays out
    have h3 : ∀ x ∈ openSupport D.ω, β x = 0 := fun x hx => by
      have h4 := h1 x (openSupport_subset_closedSupport _ hx) 0
      rw [winShare_of_lt le_rfl hb, one_mul, sub_zero] at h4
      rcases lt_trichotomy (β x) 0 with h | h | h
      · rw [winShare_of_neg h, zero_mul] at h4; exact absurd h4 (not_le.2 hx.1)
      · exact h
      · rw [winShare_of_lt h.le (hb.trans h), one_mul] at h4; linarith
    have h4 := h2 (D.mean / 2)
    have h5 : uninformedProfit D β b = 0 := by
      rw [uninformedProfit_eq]; simp [winShare_of_neg hb]
    have h6 : uninformedProfit D β (D.mean / 2) = D.mean / 2 := by
      have h7 : ∫ x, winShare (D.mean / 2) (β x) * (x - D.mean / 2) ∂D.law =
          ∫ x, (x - D.mean / 2) ∂D.law := by
        refine integral_congr_ae ?_
        filter_upwards [D.ae_mem_openSupport] with x hx
        rw [h3 x hx, winShare_of_lt (by linarith) (by linarith), one_mul]
      rw [uninformedProfit_eq, h7, integral_sub hD (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      change D.mean - D.mean / 2 = D.mean / 2
      ring
    rw [h5, h6] at h4
    linarith
  by_cases hx : ∃ x ∈ closedSupport D.ω, b < x
  · obtain ⟨x, hx, hbx⟩ := hx
    rcases lt_trichotomy (β x) b with h | h | h
    · have h3 := h1 x hx ((b + x) / 2)
      rw [winShare_of_gt h, winShare_of_lt (by linarith) (by linarith)] at h3
      linarith
    · have h3 := h1 x hx (b + (x - b) / 4)
      rw [h, winShare_self hb, winShare_of_lt (by linarith) (by linarith)] at h3
      linarith
    · have h3 := h1 x hx ((β x + b) / 2)
      rw [winShare_of_lt (by linarith) h, winShare_of_lt (by linarith) (by linarith)] at h3
      linarith
  · push Not at hx
    have h3 : ∀ x ∈ closedSupport D.ω, x < b → β x < b := fun x hx hxb => by
      by_contra hc
      rw [not_lt] at hc
      have h4 := h1 x hx (-1)
      rw [winShare_of_neg (by norm_num), zero_mul] at h4
      have h5 : 0 < winShare (β x) b := by
        rcases hc.eq_or_lt with h | h
        · rw [← h, winShare_self hb]; norm_num
        · rw [winShare_of_lt (hb.trans hc) h]; exact one_pos
      nlinarith
    have h4 := h2 (-1)
    have h5 : uninformedProfit D β (-1) = 0 := by
      rw [uninformedProfit_eq]; simp [winShare_of_neg (show (-1 : ℝ) < 0 by norm_num)]
    have hlt : ∀ᵐ x ∂D.law, x < b := by
      have := D.noAtoms_law
      filter_upwards [D.ae_mem_openSupport,
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) b)] with x h hne
      exact lt_of_le_of_ne (hx x (openSupport_subset_closedSupport _ h)) hne
    have h6 : uninformedProfit D β b = ∫ x, (x - b) ∂D.law := by
      rw [uninformedProfit_eq]
      refine integral_congr_ae ?_
      filter_upwards [D.ae_mem_openSupport, hlt] with x h hxb
      rw [winShare_of_lt hb (h3 x (openSupport_subset_closedSupport _ h) hxb), one_mul]
    have h7 : 0 < ∫ x, (b - x) ∂D.law :=
      integral_pos_of_ae_pos ((integrable_const b).sub hD) (hlt.mono fun x hx => sub_pos.2 hx)
    have h10 : ∫ x, (x - b) ∂D.law = -∫ x, (b - x) ∂D.law := by
      rw [← integral_neg]; congr 1; funext x; ring
    rw [h5, h6, h10] at h4
    linarith

/-- **The loss of bidder 2 from a pure strategy** (Krishna, p. 121): if she always bids `b > 0`, and
the informed bidder outbids her whenever `X₁ > b` and bids less whenever `X₁ < b`, she wins exactly
if `X₁ < b` and makes a loss. -/
theorem claim_8_3_pure_loss (D : ValueDist) (hD : Integrable (fun x => x) D.law) {β : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b) (hhigh : ∀ x, b < x → b < β x) (hlow : ∀ x, x < b → β x < b) :
    uninformedProfit D β b = ∫ x in Set.Iio b, (x - b) ∂D.law ∧ uninformedProfit D β b < 0 := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h1 : uninformedProfit D β b = ∫ x in Set.Iio b, (x - b) ∂D.law := by
    rw [uninformedProfit_eq, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) b)] with x hne
    rcases lt_trichotomy x b with h | h | h
    · rw [winShare_of_lt hb.le (hlow x h), one_mul,
        Set.indicator_of_mem (show x ∈ Set.Iio b from h)]
    · exact absurd h hne
    · rw [winShare_of_gt (hhigh x h), zero_mul,
        Set.indicator_of_notMem fun hc : x ∈ Set.Iio _ => lt_asymm h hc]
  refine ⟨h1, ?_⟩
  rw [h1, integral_sub hD.integrableOn (integrable_const b).integrableOn,
    D.setIntegral_law_Iio (fun t => t) hb.le, ← D.F_mul_condMeanBelow hb, setIntegral_const,
    D.law_real_Iio, smul_eq_mul]
  nlinarith [D.F_pos hb, (D.condMeanBelow_mem_Ioo hb).2]

end Krishna.Asymmetries
