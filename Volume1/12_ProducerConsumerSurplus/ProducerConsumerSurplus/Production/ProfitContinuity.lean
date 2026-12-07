/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.Production.ProfitExistence
import ProducerConsumerSurplus.ClassicalDemand.IntegrabilityBasic

/-!
Attributed local copy of Volume1/09_CompetitiveFirms/CompetitiveFirms/ProfitContinuity.lean
at commit 1ebcd70. Namespace/import prefixes, attribution and layout only.

# Continuity and local bounds of production choices

Kreps, Lemma 9.8 and Proposition 9.9, pp. 206–207. Convexity of the profit function
first yields continuity from finite profits. Price perturbations then bound every
plan that improves on a fixed feasible plan, uniformly over nearby prices.
-/

namespace Kreps.ProducerConsumerSurplus.Production

open ClassicalDemand ConsumerChoice _root_.Kreps.ProducerConsumerSurplus.ConsumerDemand
open Filter Topology

variable {k : ℕ}

/-- Finite profit functions are continuous on the open positive orthant. -/
theorem profit_continuousOn_of_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hfin : FinitePositiveProfit Z) : ContinuousOn (profit Z) (posPrices k) := by
  have hc : ConvexOn ℝ (posPrices k) (profit Z) :=
    (proposition_5_C_1_ii_real hne).subset (fun p hp => hfin p hp)
      (exp_convex_strictlyPositive k)
  exact hc.continuousOn (relations_isOpen_strictlyPositive k)

/-- A profit function finite in a neighborhood is continuous at its center. -/
theorem profit_continuousAt_of_locally_finite {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    {p : Fin k → ℝ} (hb : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ContinuousAt (profit Z) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
  have hc : ConvexOn ℝ (Metric.ball p ε) (profit Z) :=
    (proposition_5_C_1_ii_real hne).subset (fun _ hq => hball hq) (convex_ball p ε)
  exact (hc.continuousOn Metric.isOpen_ball).continuousAt (Metric.ball_mem_nhds p hε)

/-- An upper section contains the feasible plans that weakly improve on a baseline plan. -/
def ProfitUpperSection (Z : Set (Fin k → ℝ)) (z₀ p : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Z ∩ {z | p ⬝ᵥ z₀ ≤ p ⬝ᵥ z}

/-- A fixed feasible baseline makes nearby profit upper sections uniformly bounded. -/
theorem locally_bounded_profit_upper_sections_of_locally_finite {Z : Set (Fin k → ℝ)}
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z) {p : Fin k → ℝ}
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z ∈ ProfitUpperSection Z z₀ q, ‖z‖ ≤ R := by
  have hcont : ContinuousAt (profit Z) p :=
    profit_continuousAt_of_locally_finite ⟨z₀, hz₀⟩ hfin
  have hevent : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z) ∧
      profit Z q < profit Z p + 1 ∧
      p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z₀ := by
    have hd : ContinuousAt (fun q : Fin k → ℝ => q ⬝ᵥ z₀) p := by fun_prop
    filter_upwards [hfin,
      hcont.eventually (eventually_lt_nhds (show profit Z p < profit Z p + 1 by linarith)),
      hd.eventually (eventually_gt_nhds (show p ⬝ᵥ z₀ - 1 < p ⬝ᵥ z₀ by linarith))]
      with q hq hval hbase
    exact ⟨hq, hval, hbase⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let d : ℝ := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  let R : ℝ := (profit Z p + 1 - (p ⬝ᵥ z₀ - 1)) / d
  refine ⟨max R 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p (show 0 < ε / 2 by positivity)] with q hq
  intro z hz
  have hqball : dist q p < ε := lt_trans hq (by linarith)
  have hlow : p ⬝ᵥ z₀ - 1 < q ⬝ᵥ z := (hball hqball).2.2.trans_le hz.2
  have hshift : ∀ i : Fin k, ∀ a : ℝ, |a| = d →
      dist (q + a • Pi.single i 1) p < ε := by
    intro i a ha
    rw [dist_eq_norm]
    calc ‖q + a • Pi.single i 1 - p‖ ≤ ‖q - p‖ + ‖a • Pi.single i 1‖ := by
          rw [show q + a • Pi.single i 1 - p = (q - p) + a • Pi.single i 1 by abel]
          exact norm_add_le _ _
      _ < ε := by
          rw [norm_smul, Real.norm_eq_abs, ha, Pi.norm_single, Real.norm_eq_abs, abs_one, mul_one]
          rw [Metric.mem_ball, dist_eq_norm] at hq
          dsimp [d]
          linarith
  apply (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr
  intro i
  have hcoord : ∀ a : ℝ, |a| = d → a * z i < profit Z p + 1 - (p ⬝ᵥ z₀ - 1) := by
    intro a ha
    have hprice := hball (hshift i a ha)
    have hub : (q + a • Pi.single i 1) ⬝ᵥ z ≤ profit Z (q + a • Pi.single i 1) :=
      le_csSup hprice.1 ⟨z, hz.1, rfl⟩
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hub
    linarith [hprice.2.1]
  have hplus := hcoord d (abs_of_pos hd)
  have hminus := hcoord (-d) (by rw [abs_neg, abs_of_pos hd])
  have hzbound : |z i| ≤ R := by
    rw [abs_le]
    dsimp [R]
    constructor
    · apply neg_le.mp
      apply (le_div_iff₀ hd).mpr
      nlinarith
    · apply (le_div_iff₀ hd).mpr
      nlinarith
  exact (by simpa only [Real.norm_eq_abs] using hzbound.trans (le_max_left R 0))

/-- Positive-price finiteness supplies the same local bound. -/
theorem locally_bounded_profit_upper_sections {Z : Set (Fin k → ℝ)}
    (hfin : FinitePositiveProfit Z) {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z ∈ ProfitUpperSection Z z₀ q, ‖z‖ ≤ R :=
  locally_bounded_profit_upper_sections_of_locally_finite hz₀
    (finitePositiveProfit_eventually hfin hp)

/-- Lemma 9.8, the sequential upper condition for profit upper sections. -/
theorem profit_upper_sections_sequentialUpper {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (z₀ : Fin k → ℝ) :
    SequentialUpper (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) := by
  intro p z p₀ zlim hp hz hm
  have hpv := continuous_subtype_val.continuousAt.tendsto.comp hp
  refine ⟨hcl.mem_of_tendsto hz (Eventually.of_forall fun n => (hm n).1), ?_⟩
  have hc : Continuous (fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.2) := by fun_prop
  exact le_of_tendsto_of_tendsto
    (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds tendsto_const_nhds))
    (hc.continuousAt.tendsto.comp (hpv.prodMk_nhds hz))
    (Eventually.of_forall fun n => (hm n).2)

/-- Lemma 9.8, the locally compact bound obtained from the primitive recession condition. -/
theorem lemma_9_8 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hrec : RecessionProperty Z)
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ Z) :
    SequentialUpper (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) ∧
      LocalCompactBound (fun p : posPrices k => ProfitUpperSection Z z₀ p.val) := by
  refine ⟨profit_upper_sections_sequentialUpper hcl z₀, fun p => ?_⟩
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections
    (finitePositiveProfit_of_recession hrec) hz₀ p.property
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  have ht := continuous_subtype_val.continuousAt.tendsto (x := p)
  filter_upwards [ht.eventually hR] with q hq
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq z hz

/-- Proposition 9.9: primitive production assumptions imply the complete maximum theorem. -/
theorem proposition_9_9 {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) :
    (∀ p : posPrices k, (supply Z p.val).Nonempty) ∧
      SequentialUpper (fun p : posPrices k => supply Z p.val) ∧
      LocalCompactBound (fun p : posPrices k => supply Z p.val) ∧
      Continuous (fun p : posPrices k => profit Z p.val) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hfin := finitePositiveProfit_of_recession hrec
  have hupper : SequentialUpper (fun p : posPrices k => supply Z p.val) := by
    apply parametricMaxima_sequentialUpper (A := fun _ : posPrices k => Z)
      (F := fun p z => p.val ⬝ᵥ z)
    · intro p z p₀ zlim _ hz hm
      exact hcl.mem_of_tendsto hz (Eventually.of_forall hm)
    · intro p p₀ _ z hz
      exact ⟨fun _ => z, Eventually.of_forall fun _ => hz, tendsto_const_nhds⟩
    · fun_prop
  refine ⟨fun p => (proposition_9_7 hcl ⟨z₀, hz₀⟩).mpr hrec p.val p.property, hupper, ?_, ?_⟩
  · apply (lemma_9_8 hcl hrec hz₀).2.mono
    intro p z hz
    exact ⟨hz.1, hz.2 z₀ hz₀⟩
  · exact (profit_continuousOn_of_finite ⟨z₀, hz₀⟩ hfin).domRestrict

end Kreps.ProducerConsumerSurplus.Production
