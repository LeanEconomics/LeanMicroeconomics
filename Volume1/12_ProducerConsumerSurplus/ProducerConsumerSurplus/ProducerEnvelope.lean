/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.Production.ProfitContinuity
import ProducerConsumerSurplus.QuantityContinuity

/-!
# Producer envelopes and profit changes

Kreps I, Assumption 12.1, Proposition 12.3, Corollaries 12.4 and 12.6, and Problem
12.1, pp. 290–295 and 304. The production set may be unbounded and nonconvex.
Closedness, nonemptiness and the exact Chapter 9 recession condition supply
attainment, local compact bounds and continuous profit. Only the projected output
quantity is required to be unique in the envelope theorem.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice MeasureTheory Filter Topology

variable {k : ℕ}

/-- **Assumption 12.1:** closed nonempty production with Kreps's recession property. -/
def ProductionAssumptions (Y : Set (Fin k → ℝ)) : Prop :=
  IsClosed Y ∧ Y.Nonempty ∧ Production.RecessionProperty Y

/-- The Chapter 12 maximizer correspondence is exactly the reused Chapter 9 definition. -/
theorem profitSupply_eq_supply (Y : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    ProfitSupply Y p = Production.supply Y p := rfl

/-- Under Assumption 12.1 there is an actual output selection at every positive own-price. -/
theorem exists_outputSupply_selection {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) :
    ∃ s : ℝ → ℝ, ∀ t, 0 < t → s t ∈ OutputSupply Y p i t := by
  classical
  have he : ∀ t : ℝ, 0 < t → ∃ q, q ∈ OutputSupply Y p i t := by
    intro t ht
    obtain ⟨z, hz⟩ := (Production.proposition_9_7 hY.1 hY.2.1).mpr hY.2.2
      (PriceLine p i t) (priceLine_positive hp i ht)
    exact ⟨z i, z, hz, rfl⟩
  let s : ℝ → ℝ := fun t => if ht : 0 < t then (he t ht).choose else 0
  exact ⟨s, fun t ht => by simpa [s, ht] using (he t ht).choose_spec⟩

/-- **Countability observation, p. 293:** actual singleton output supply exists away
from a countable exceptional set; nonemptiness follows from Assumption 12.1. -/
theorem supply_singleton_off_countable {Y : Set (Fin k → ℝ)}
    (hY : ProductionAssumptions Y) {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t, 0 < t → t ∉ E → ∃ q, OutputSupply Y p i t = {q} := by
  obtain ⟨s, hs⟩ := exists_outputSupply_selection hY hp i
  refine ⟨{t | ∃ a ∈ OutputSupply Y p i t, ∃ b ∈ OutputSupply Y p i t, a < b},
    supply_countable_exceptions Y p i, ?_⟩
  intro t ht hE
  refine ⟨s t, ?_⟩
  ext q
  constructor
  · intro hq
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hE ⟨q, hq, s t, hs t ht, hlt⟩
    · exact hE ⟨s t, hs t ht, q, hq, hgt⟩
  · rintro rfl
    exact hs t ht

/-- The primitive production assumptions imply continuous profit along positive own-prices. -/
theorem profit_priceLine_continuousOn {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) :
    ContinuousOn (fun t => Production.profit Y (PriceLine p i t)) (Set.Ioi 0) := by
  apply (Production.profit_continuousOn_of_finite hY.2.1
    (Production.finitePositiveProfit_of_recession hY.2.2)).comp
  · unfold PriceLine
    fun_prop
  · intro t ht
    exact priceLine_positive hp i ht

/-- Output quantities are subgradients of the one-price profit function. -/
theorem profit_priceLine_subgradient {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {s t q : ℝ} (ht : 0 < t)
    (hq : q ∈ OutputSupply Y p i s) :
    Production.profit Y (PriceLine p i s) + (t - s) * q ≤
      Production.profit Y (PriceLine p i t) := by
  obtain ⟨z, hz, rfl⟩ := hq
  have he := Production.profit_eq_of_mem_supply hz
  have ht' := Production.finitePositiveProfit_of_recession hY.2.2
    (PriceLine p i t) (priceLine_positive hp i ht)
  have hle : PriceLine p i t ⬝ᵥ z ≤ Production.profit Y (PriceLine p i t) :=
    le_csSup ht' ⟨z, hz.1, rfl⟩
  have hd := priceLine_dot_sub p i t s z
  linarith

/-- Closed production has a closed graph of optimal plans along an own-price line. -/
theorem supply_priceLine_sequentialUpper {Y : Set (Fin k → ℝ)} (hY : IsClosed Y)
    (p : Fin k → ℝ) (i : Fin k) :
    ConsumerDemand.SequentialUpper (fun t => ProfitSupply Y (PriceLine p i t)) := by
  intro t z t₀ z₀ ht hz hm
  refine ⟨hY.mem_of_tendsto hz (Eventually.of_forall fun n => (hm n).1), ?_⟩
  intro w hw
  have hc : Continuous (fun q : ℝ × (Fin k → ℝ) => PriceLine p i q.1 ⬝ᵥ q.2) := by
    unfold PriceLine dotProduct
    fun_prop
  exact le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds))
    (hc.continuousAt.tendsto.comp (ht.prodMk_nhds hz))
    (Eventually.of_forall fun n => (hm n).2 w hw)

/-- Recession supplies the local compact bound needed for upper hemicontinuity of supply. -/
theorem supply_priceLine_upperHemicontinuousAt {Y : Set (Fin k → ℝ)}
    (hY : ProductionAssumptions Y) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {t : ℝ} (ht : 0 < t) :
    UpperHemicontinuousAt (fun s => ProfitSupply Y (PriceLine p i s)) t := by
  obtain ⟨z₀, hz₀⟩ := hY.2.1
  obtain ⟨R, hR⟩ := Production.locally_bounded_profit_upper_sections
    (Production.finitePositiveProfit_of_recession hY.2.2) hz₀ (priceLine_positive hp i ht)
  have hc : Continuous (PriceLine p i) := by unfold PriceLine; fun_prop
  have hb : ∀ᶠ s in 𝓝 t, ProfitSupply Y (PriceLine p i s) ⊆ Metric.closedBall 0 R := by
    filter_upwards [hc.continuousAt.tendsto.eventually hR] with s hs
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs z ⟨hz.1, hz.2 z₀ hz₀⟩
  exact ConsumerDemand.sequentialUpper_upperHemicontinuousAt
    (supply_priceLine_sequentialUpper hY.1 p i) (isCompact_closedBall _ _).isSeqCompact hb

/-- **Proposition 12.3:** a unique output quantity gives its one-price profit derivative. -/
theorem proposition_12_3 {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {t q : ℝ} (ht : 0 < t)
    (hs : OutputSupply Y p i t = {q}) :
    HasDerivAt (fun s => Production.profit Y (PriceLine p i s)) q t := by
  obtain ⟨s, hsel⟩ := exists_outputSupply_selection hY hp i
  have he : s t = q := Set.mem_singleton_iff.mp (hs ▸ hsel t ht)
  have hc : ContinuousAt s t := by
    apply projected_selection_continuousAt
      (supply_priceLine_upperHemicontinuousAt hY hp i ht) (fun z => z i)
      (continuous_apply i) s
    · change OutputSupply Y p i t = {s t}
      rw [he, hs]
    · filter_upwards [Ioi_mem_nhds ht] with r hr
      exact hsel r hr
  have hd : HasDerivAt (fun r => -Production.profit Y (PriceLine p i r)) (-s t) t := by
    apply hasDerivAt_of_continuous_support (Ioi_mem_nhds ht) hc.neg
    intro r hr w hw
    have h := profit_priceLine_subgradient hY hp i hw (hsel r hr)
    simp only [Pi.neg_apply]
    linarith
  simpa only [Pi.neg_def, neg_neg, he] using hd.neg

/-- **Corollary 12.4:** every output selection integrates to the exact profit change;
integrability follows from the supporting inequalities, not a smoothness assumption. -/
theorem corollary_12_4 {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (s : ℝ → ℝ)
    (hs : ∀ t ∈ Set.uIcc a b, s t ∈ OutputSupply Y p i t) :
    IntervalIntegrable s volume a b ∧
      ProducerSurplusChange s a b =
        Production.profit Y (PriceLine p i b) - Production.profit Y (PriceLine p i a) := by
  have hsub : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) :=
    fun _ ht => (lt_min ha hb).trans_le ht.1
  have hc := ((profit_priceLine_continuousOn hY hp i).mono hsub).neg
  have hsupport : ∀ r ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b,
      -Production.profit Y (PriceLine p i t) ≤
        -Production.profit Y (PriceLine p i r) + (t - r) * (-s r) := by
    intro r hr t ht
    have h := profit_priceLine_subgradient hY hp i (hsub ht) (hs r hr)
    linarith
  obtain ⟨hi, he⟩ := integral_of_support_on_interval _ (fun t => -s t) a b hc hsupport
  refine ⟨by simpa only [Pi.neg_def, neg_neg] using hi.neg, ?_⟩
  rw [intervalIntegral.integral_neg] at he
  simp only [Pi.neg_apply] at he
  change (∫ t in a..b, s t) = _
  linarith

/-- **Corollary 12.6:** aggregate producer surplus equals the sum of firms' profit changes. -/
theorem corollary_12_6 {F : Type*} [Fintype F] (Y : F → Set (Fin k → ℝ))
    (hY : ∀ f, ProductionAssumptions (Y f)) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    (i : Fin k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : F → ℝ → ℝ)
    (hs : ∀ f, ∀ t ∈ Set.uIcc a b, s f t ∈ OutputSupply (Y f) p i t) :
    ProducerSurplusChange (fun t => ∑ f, s f t) a b =
      ∑ f, (Production.profit (Y f) (PriceLine p i b) -
        Production.profit (Y f) (PriceLine p i a)) := by
  have hi := fun f => corollary_12_4 (hY f) hp i ha hb (s f) (hs f)
  rw [producerSurplusChange_sum s a b (fun f => (hi f).1)]
  exact Finset.sum_congr rfl fun f _ => (hi f).2

/-- Every optimal quantity equals a one-price profit derivative whenever that derivative exists. -/
theorem outputSupply_eq_derivative {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {t d q : ℝ} (ht : 0 < t)
    (hd : HasDerivAt (fun s => Production.profit Y (PriceLine p i s)) d t)
    (hq : q ∈ OutputSupply Y p i t) : q = d := by
  let π := fun s => Production.profit Y (PriceLine p i s)
  have hm : IsLocalMin (fun s => π s - (π t + (s - t) * q)) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have h := profit_priceLine_subgradient hY hp i hs hq
    dsimp [π]
    linarith
  have hder := hd.sub ((hasDerivAt_const t (π t)).add
    (((hasDerivAt_id t).sub_const t).mul_const q))
  have hz := hm.hasDerivAt_eq_zero hder
  linarith

/-- **Problem 12.1:** differentiable one-price profit has exactly one optimal quantity,
and that quantity is its derivative. Existence follows from Assumption 12.1. -/
theorem problem_12_1 {Y : Set (Fin k → ℝ)} (hY : ProductionAssumptions Y)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) (i : Fin k) {t d : ℝ} (ht : 0 < t)
    (hd : HasDerivAt (fun s => Production.profit Y (PriceLine p i s)) d t) :
    OutputSupply Y p i t = {d} := by
  obtain ⟨s, hs⟩ := exists_outputSupply_selection hY hp i
  have he := outputSupply_eq_derivative hY hp i ht hd (hs t ht)
  ext q
  constructor
  · intro hq
    exact outputSupply_eq_derivative hY hp i ht hd hq
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    rw [hq, ← he]
    exact hs t ht

end Kreps.ProducerConsumerSurplus
