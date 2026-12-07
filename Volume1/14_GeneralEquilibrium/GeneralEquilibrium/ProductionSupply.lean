/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.ProductionProfit

/-!
# Production choices from primitive recession hypotheses

Kreps I, §14.4, pp. 346--348; Chapter 9, Lemma 9.8 and Proposition 9.9.
The uniform upper-section bound adapts `CompetitiveFirms/ProfitContinuity.lean`
at commit `7c3d95a251897b82025e82046b896ea5808e1e04`. The remaining native
wrappers derive attainment, closed graphs and local compact bounds for supply.
-/

namespace Kreps.GeneralEquilibrium.Production

open Consumer Filter Topology

variable {k : ℕ}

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

/-- A fixed upper profit section is compact at a locally finite price. -/
theorem upper_section_compact {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    {z₀ p : Fin k → ℝ} (hz₀ : z₀ ∈ Z)
    (hfin : ∀ᶠ q in 𝓝 p, BddAbove ((fun z => q ⬝ᵥ z) '' Z)) :
    IsCompact (ProfitUpperSection Z z₀ p) := by
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections_of_locally_finite hz₀ hfin
  have hb : ∀ z ∈ ProfitUpperSection Z z₀ p, ‖z‖ ≤ R := mem_of_mem_nhds hR
  apply (isCompact_closedBall (0 : Fin k → ℝ) R).of_isClosed_subset
  · exact hcl.inter (isClosed_le continuous_const (by fun_prop))
  · intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hb z hz

/-- Closed nonempty technologies with the recession property attain every positive-price profit. -/
theorem supply_nonempty {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) (p : Consumer.PositivePrices k) : (supply Z p.val).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hK := upper_section_compact hcl hz₀
    (finite_profit_eventually (finitePositiveProfit_of_recession hrec) p.property)
  have hneK : (ProfitUpperSection Z z₀ p.val).Nonempty :=
    ⟨z₀, hz₀, show p.val ⬝ᵥ z₀ ≤ p.val ⬝ᵥ z₀ from le_rfl⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hneK
    (by fun_prop : Continuous fun z : Fin k → ℝ => p.val ⬝ᵥ z).continuousOn
  refine ⟨z, hz.1, fun y hy => ?_⟩
  by_cases hh : p.val ⬝ᵥ z₀ ≤ p.val ⬝ᵥ y
  · exact hmax ⟨hy, hh⟩
  · exact (not_le.mp hh).le.trans hz.2

/-- The native supply correspondence has a sequentially closed graph. -/
theorem supply_sequentialUpper {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z) :
    SequentialUpper (fun p : Consumer.PositivePrices k => supply Z p.val) := by
  apply parametricMaxima_sequentialUpper (A := fun _ : Consumer.PositivePrices k => Z)
    (F := fun p z => p.val ⬝ᵥ z)
  · intro p z p₀ zlim _ hz hm
    exact hcl.mem_of_tendsto hz (Eventually.of_forall hm)
  · intro p p₀ _ z hz
    exact ⟨fun _ => z, Eventually.of_forall fun _ => hz, tendsto_const_nhds⟩
  · fun_prop

/-- The recession property supplies a common compact container for all nearby optimal plans. -/
theorem supply_localCompactBound {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) :
    LocalCompactBound (fun p : Consumer.PositivePrices k => supply Z p.val) := by
  obtain ⟨z₀, hz₀⟩ := hne
  intro p
  obtain ⟨R, hR⟩ := locally_bounded_profit_upper_sections_of_locally_finite hz₀
    (finite_profit_eventually (finitePositiveProfit_of_recession hrec) p.property)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  have ht := continuous_subtype_val.continuousAt.tendsto (x := p)
  filter_upwards [ht.eventually hR] with q hq z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hq z ⟨hz.1, hz.2 z₀ hz₀⟩

/-- Maximized profit is continuous on the subtype of positive prices. -/
theorem profit_continuous {Z : Set (Fin k → ℝ)} (hne : Z.Nonempty)
    (hrec : RecessionProperty Z) :
    Continuous (fun p : Consumer.PositivePrices k => profit Z p.val) :=
  (profit_continuousOn_of_finite hne (finitePositiveProfit_of_recession hrec)).domRestrict

/-- Convex technologies have convex profit-maximizing sets. -/
theorem supply_convex {Z : Set (Fin k → ℝ)} (hZ : Convex ℝ Z) (p : Fin k → ℝ) :
    Convex ℝ (supply Z p) := by
  intro z hz w hw a b ha hb hab
  refine ⟨hZ hz.1 hw.1 ha hb hab, fun y hy => ?_⟩
  calc
    p ⬝ᵥ y = a * (p ⬝ᵥ y) + b * (p ⬝ᵥ y) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (p ⬝ᵥ z) + b * (p ⬝ᵥ w) :=
      add_le_add (mul_le_mul_of_nonneg_left (hz.2 y hy) ha)
        (mul_le_mul_of_nonneg_left (hw.2 y hy) hb)
    _ = _ := by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Supply is homogeneous of degree zero on its full price domain. -/
theorem supply_homogeneous (Z : Set (Fin k → ℝ)) (p : Fin k → ℝ) {a : ℝ} (ha : 0 < a) :
    supply Z (a • p) = supply Z p := by
  ext z
  simp only [supply, Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul,
    mul_le_mul_iff_right₀ ha]

/-- At an attained maximum, positive price scaling scales the profit value by the same factor. -/
theorem profit_homogeneous {Z : Set (Fin k → ℝ)} {p : Fin k → ℝ}
    (hne : (supply Z p).Nonempty) {a : ℝ} (ha : 0 < a) :
    profit Z (a • p) = a * profit Z p := by
  obtain ⟨z, hz⟩ := hne
  have hz' : z ∈ supply Z (a • p) := by rwa [supply_homogeneous Z p ha]
  rw [profit_eq_of_supply hz', profit_eq_of_supply hz, smul_dotProduct, smul_eq_mul]

end Kreps.GeneralEquilibrium.Production
