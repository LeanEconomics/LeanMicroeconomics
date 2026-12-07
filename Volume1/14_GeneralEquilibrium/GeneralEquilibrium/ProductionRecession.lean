/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.Basic
import GeneralEquilibrium.Consumer.IndirectUtility

/-!
# Recession and finite profits for aggregate excess demand

Kreps I, §14.4, pp. 346--348; Chapter 9, pp. 204--207. Adapted from Chapter 9's
`Recession`, `ProductionProperties` and `ClassicalDemand/DualitySupport`, commit
`7c3d95a251897b82025e82046b896ea5808e1e04`. Only the required recession and dot-product
arguments are included; the large unrelated production library is not copied.
-/

namespace Kreps.GeneralEquilibrium.Production

open Filter Topology

variable {k : ℕ}

/-- The open positive orthant of prices used for the production correspondence. -/
def StrictlyPositive (p : Fin k → ℝ) : Prop := ∀ i, 0 < p i

/-- The dot product is bounded by `L` times the product of the sup norms. -/
theorem duality_abs_dotProduct_le (a b : Fin k → ℝ) : |a ⬝ᵥ b| ≤ k * (‖a‖ * ‖b‖) := by
  unfold dotProduct
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ‖a‖ * ‖b‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 := norm_le_pi_norm a i
        have h2 := norm_le_pi_norm b i
        rw [Real.norm_eq_abs] at h1 h2
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = k * (‖a‖ * ‖b‖) := by simp

/-- Strictly positive prices value every nonzero nonnegative vector strictly positively. -/
theorem dot_pos_of_nonneg_ne_zero {p d : Fin k → ℝ} (hp : StrictlyPositive p)
    (hd : 0 ≤ d) (hne : d ≠ 0) : 0 < p ⬝ᵥ d := by
  have hex : ∃ i, 0 < d i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => le_antisymm (h i) (hd i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (hd j))
    ⟨i, Finset.mem_univ _, mul_pos (hp i) hi⟩

/-- The normalized production plan used in the recession-cone condition. -/
noncomputable def normalizedPlan (z : Fin k → ℝ) : Fin k → ℝ := ‖z‖⁻¹ • z

/-- Kreps's recession-cone condition, expressed using all convergent subsequences. -/
def RecessionProperty (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ (z : ℕ → Fin k → ℝ) (v : Fin k → ℝ), (∀ n, z n ∈ Z) →
    Tendsto (fun n => ‖z n‖) atTop atTop →
    Tendsto (fun n => normalizedPlan (z n)) atTop (𝓝 v) → v ≤ 0

/-- Finiteness of profit at every strictly positive price. -/
def FinitePositiveProfit (Z : Set (Fin k → ℝ)) : Prop :=
  ∀ p : Fin k → ℝ, StrictlyPositive p → BddAbove ((fun z => p ⬝ᵥ z) '' Z)

/-- Positive linear tests characterize the nonpositive orthant. -/
theorem nonpos_of_positive_tests {v : Fin k → ℝ}
    (h : ∀ p : Fin k → ℝ, StrictlyPositive p → p ⬝ᵥ v ≤ 0) : v ≤ 0 := by
  intro i
  by_contra hv
  have hi : 0 < v i := lt_of_not_ge hv
  let t : ℝ := (|((1 : Fin k → ℝ) ⬝ᵥ v)| + 1) / v i
  have ht : 0 < t := div_pos (by positivity) hi
  have hp : StrictlyPositive ((1 : Fin k → ℝ) + t • Pi.single i 1) := by
    intro j
    have hj : 0 ≤ (Pi.single i (1 : ℝ) : Fin k → ℝ) j := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hb := h _ hp
  rw [add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hb
  have htval : t * v i = |((1 : Fin k → ℝ) ⬝ᵥ v)| + 1 := by
    exact div_mul_cancel₀ _ hi.ne'
  rw [htval] at hb
  linarith [neg_abs_le ((1 : Fin k → ℝ) ⬝ᵥ v)]

/-- Finite profits imply the recession condition, without requiring closedness. -/
theorem recession_of_finitePositiveProfit {Z : Set (Fin k → ℝ)}
    (hfin : FinitePositiveProfit Z) : RecessionProperty Z := by
  intro z v hz hn hv
  apply nonpos_of_positive_tests
  intro p hp
  obtain ⟨M, hM⟩ := hfin p hp
  have hinv : Tendsto (fun n => ‖z n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hn
  have hdot : Tendsto (fun n => p ⬝ᵥ normalizedPlan (z n)) atTop (𝓝 (p ⬝ᵥ v)) :=
    (by fun_prop : Continuous fun x => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hbound : ∀ n, p ⬝ᵥ normalizedPlan (z n) ≤ ‖z n‖⁻¹ * M := by
    intro n
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨z n, hz n, rfl⟩) (inv_nonneg.mpr (norm_nonneg _))
  have := le_of_tendsto_of_tendsto hdot (hinv.mul_const M) (Eventually.of_forall hbound)
  simpa using this

/-- Every nonzero production plan normalizes to the unit sphere. -/
theorem norm_normalizedPlan {z : Fin k → ℝ} (hz : z ≠ 0) : ‖normalizedPlan z‖ = 1 := by
  rw [normalizedPlan, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

/-- The recession condition rules out unbounded profit at every positive price. -/
theorem finitePositiveProfit_of_recession {Z : Set (Fin k → ℝ)}
    (hrec : RecessionProperty Z) : FinitePositiveProfit Z := by
  intro p hp
  by_contra hb
  rw [not_bddAbove_iff] at hb
  have hex : ∀ n : ℕ, ∃ z ∈ Z, 0 < p ⬝ᵥ z ∧ (n : ℝ) + 1 < ‖z‖ := by
    intro n
    obtain ⟨_, ⟨z, hz, rfl⟩, hbig⟩ := hb (((n : ℝ) + 1) * (k * ‖p‖ + 1))
    have hbnd := duality_abs_dotProduct_le p z
    have hcoef : 0 ≤ (k : ℝ) * ‖p‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    have hprofit : 0 < p ⬝ᵥ z := by nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    refine ⟨z, hz, hprofit, ?_⟩
    rw [abs_of_pos hprofit] at hbnd
    nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  choose z hz hprof hnorm using hex
  have hz0 : ∀ n, z n ≠ 0 := by
    intro n h
    have := hnorm n
    simp only [h, norm_zero] at this
    linarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hball : ∀ n, normalizedPlan (z n) ∈ Metric.closedBall (0 : Fin k → ℝ) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, norm_normalizedPlan (hz0 n)]
  obtain ⟨v, _, s, hs, hv⟩ := (isCompact_closedBall (0 : Fin k → ℝ) 1).tendsto_subseq hball
  have hn : Tendsto (fun n => ‖z n‖) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact le_of_lt (by linarith [hnorm n])
  have hv0 : v ≤ 0 := hrec (fun n => z (s n)) v (fun n => hz (s n))
    (hn.comp hs.tendsto_atTop) hv
  have hnormv : ‖v‖ = 1 := by
    have heq : (fun n => ‖normalizedPlan (z (s n))‖) = fun _ => (1 : ℝ) :=
      funext fun n => norm_normalizedPlan (hz0 (s n))
    have ht := hv.norm
    change Tendsto (fun n => ‖normalizedPlan (z (s n))‖) atTop (𝓝 ‖v‖) at ht
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hvne : v ≠ 0 := by intro h; simp [h] at hnormv
  have hneg : p ⬝ᵥ v < 0 := by
    have h := dot_pos_of_nonneg_ne_zero hp (neg_nonneg.mpr hv0) (neg_ne_zero.mpr hvne)
    rw [dotProduct_neg] at h
    linarith
  have hdot := (by fun_prop : Continuous fun x : Fin k → ℝ => p ⬝ᵥ x).continuousAt.tendsto.comp hv
  have hnonneg : 0 ≤ p ⬝ᵥ v := le_of_tendsto_of_tendsto tendsto_const_nhds hdot
    (Eventually.of_forall fun n => by
    change 0 ≤ p ⬝ᵥ normalizedPlan (z (s n))
    rw [normalizedPlan, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hprof _).le)
  exact (not_lt_of_ge hnonneg) hneg

/-- The recession property is equivalent to finiteness of every positive-price profit. -/
theorem recession_iff_finitePositiveProfit (Z : Set (Fin k → ℝ)) :
    RecessionProperty Z ↔ FinitePositiveProfit Z :=
  ⟨finitePositiveProfit_of_recession, recession_of_finitePositiveProfit⟩

end Kreps.GeneralEquilibrium.Production
