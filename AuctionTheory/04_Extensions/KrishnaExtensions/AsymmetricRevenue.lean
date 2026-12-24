/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.AsymmetricAuctions
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Revenue with two asymmetric bidders

Tools for Krishna, *Auction Theory*, §4.3.2 (pp. 51-53) and Problems 4.3 and 4.5. The values are
independent with arbitrary laws `μ_1, μ_2`. The selling price is the higher bid in a first-price
auction, and the lower value in a second-price auction with truthful bidding. Its distribution
function `L` is computed under the joint law (`priceCdf_first`, `priceCdf_second`), and the expected
revenue of the auction formats of Chapter 2 is `∫₀ᴹ (1 - L(p)) dp` (`expRevenue_first`,
`expRevenue_second`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

/-- The selling price in a first-price auction is the higher one of the two bids. -/
theorem revenueAt_first {b : Fin 2 → ℝ} (h : ∀ i, 0 ≤ b i) :
    (firstPrice (Fin 2) 0).revenueAt b = max (b 0) (b 1) := by
  simp only [Format.revenueAt, Fin.sum_univ_two, firstPrice_payment, winProb_eq_pairWin,
    rival_zero, rival_one]
  rcases lt_trichotomy (b 0) (b 1) with h1 | h1 | h1
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 1) h1, max_eq_right h1.le]; ring
  · rw [← h1, pairWin_self (h 0), max_self]; ring
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 0) h1, max_eq_left h1.le]; ring

/-- With two bidders the highest rival bid is the bid of the other one. -/
theorem highestRival_two (b : Fin 2 → ℝ) (i : Fin 2) : highestRival b i = b (rival i) := by
  obtain ⟨j, hj, h⟩ := exists_highestRival_eq b i
  rw [h, (eq_or_eq_rival i j).resolve_left hj]

/-- The selling price in a second-price auction is the lower one of the two bids. -/
theorem revenueAt_second {b : Fin 2 → ℝ} (h : ∀ i, 0 ≤ b i) :
    (secondPrice (Fin 2) 0).revenueAt b = min (b 0) (b 1) := by
  simp only [Format.revenueAt, Fin.sum_univ_two, secondPrice_payment, winProb_eq_pairWin,
    highestRival_two, rival_zero, rival_one, max_eq_right (h _)]
  rcases lt_trichotomy (b 0) (b 1) with h1 | h1 | h1
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 1) h1, min_eq_left h1.le]; ring
  · rw [← h1, pairWin_self (h 0), min_self]; ring
  · rw [pairWin_of_lt h1, pairWin_of_gt (h 0) h1, min_eq_right h1.le]; ring

/-- The expectation of a random variable with values in `[0, M]` from its distribution function. -/
theorem integral_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Y : Ω → ℝ} (hY : AEMeasurable Y ν) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ᵐ y ∂ν, 0 ≤ Y y)
    (h1 : ∀ᵐ y ∂ν, Y y ≤ M) :
    ∫ y, Y y ∂ν = ∫ t in (0 : ℝ)..M, (1 - ν.real {y | Y y ≤ t}) := by
  have hint : Integrable Y ν := Integrable.of_bound hY.aestronglyMeasurable M (by
    filter_upwards [h0, h1] with y a b
    rw [Real.norm_eq_abs, abs_of_nonneg a]; exact b)
  have hcompl : ∀ t, ν.real {y | t < Y y} = 1 - ν.real {y | Y y ≤ t} := fun t => by
    have h2 : NullMeasurableSet {y | Y y ≤ t} ν := hY.nullMeasurableSet_preimage measurableSet_Iic
    rw [← probReal_compl_eq_one_sub₀ h2]
    congr 1
    ext y; simp
  rw [hint.integral_eq_integral_meas_lt h0, intervalIntegral.integral_of_le hM,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc 0 M ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self)]
  · exact setIntegral_congr_fun measurableSet_Ioc fun t _ => hcompl t
  · intro t ht
    have htM : M < t := not_le.1 fun h => ht.2 ⟨ht.1, h⟩
    have : ν {y | t < Y y} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h1] with y hy
      exact not_lt.2 (hy.trans htM.le)
    rw [measureReal_def, this, ENNReal.toReal_zero]

variable {μ : Fin 2 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : Fin 2 → ℝ → ℝ}

theorem comp_eval_aemeasurable (hβ : ∀ i, AEMeasurable (β i) (μ i)) (i : Fin 2) :
    AEMeasurable (fun y : Fin 2 → ℝ => β i (y i)) (Measure.pi μ) :=
  (hβ i).comp_quasiMeasurePreserving (measurePreserving_eval μ i).quasiMeasurePreserving

/-- Events that concern the two bidders separately are independent. -/
theorem pi_real_inter {A : Fin 2 → Set ℝ} :
    (Measure.pi μ).real {y | y 0 ∈ A 0 ∧ y 1 ∈ A 1} = (μ 0).real (A 0) * (μ 1).real (A 1) := by
  have h : {y : Fin 2 → ℝ | y 0 ∈ A 0 ∧ y 1 ∈ A 1} = Set.univ.pi A := by
    ext y; simp [Set.mem_pi, Fin.forall_fin_two]
  rw [h, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  rfl

/-- **The distribution of prices in a first-price auction** (Krishna, p. 52):
`Prob[max {β_1(X_1), β_2(X_2)} ≤ p]` is the product of the distribution functions of the bids. -/
theorem priceCdf_first (β : Fin 2 → ℝ → ℝ) (p : ℝ) :
    (Measure.pi μ).real {y | max (β 0 (y 0)) (β 1 (y 1)) ≤ p} =
      (μ 0).real {t | β 0 t ≤ p} * (μ 1).real {t | β 1 t ≤ p} := by
  rw [← pi_real_inter (A := fun i => {t | β i t ≤ p})]
  congr 1
  ext y; simp

/-- **The distribution of prices in a second-price auction** (Krishna, p. 51):
`Prob[min {X_1, X_2} ≤ p] = F_1(p) + F_2(p) - F_1(p) F_2(p)`. -/
theorem priceCdf_second (p : ℝ) :
    (Measure.pi μ).real {y | min (y 0) (y 1) ≤ p} =
      (μ 0).real (Set.Iic p) + (μ 1).real (Set.Iic p) -
        (μ 0).real (Set.Iic p) * (μ 1).real (Set.Iic p) := by
  have h1 : {y : Fin 2 → ℝ | min (y 0) (y 1) ≤ p} =
      {y : Fin 2 → ℝ | y 0 ∈ Set.Ioi p ∧ y 1 ∈ Set.Ioi p}ᶜ := by
    ext y; simp [← not_le, or_iff_not_imp_left]
  have h2 : MeasurableSet {y : Fin 2 → ℝ | y 0 ∈ Set.Ioi p ∧ y 1 ∈ Set.Ioi p} :=
    (measurable_pi_apply 0 measurableSet_Ioi).inter (measurable_pi_apply 1 measurableSet_Ioi)
  have h3 : ∀ i, (μ i).real (Set.Ioi p) = 1 - (μ i).real (Set.Iic p) := fun i => by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h1, probReal_compl_eq_one_sub h2, pi_real_inter (A := fun _ => Set.Ioi p), h3, h3]
  ring

theorem ae_pi_bounds {p : Fin 2 → ℝ → Prop} (h : ∀ i, ∀ᵐ t ∂(μ i), p i t) :
    ∀ᵐ y ∂(Measure.pi μ), ∀ i, p i (y i) :=
  ae_all_iff.2 fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae (h i)

/-- **The expected revenue of a first-price auction** with bids in `[0, M]`. -/
theorem expRevenue_first (hβ : ∀ i, AEMeasurable (β i) (μ i)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ∀ᵐ t ∂(μ i), 0 ≤ β i t ∧ β i t ≤ M) :
    (firstPrice (Fin 2) 0).expRevenue μ β =
      ∫ p in (0 : ℝ)..M, (1 - (μ 0).real {t | β 0 t ≤ p} * (μ 1).real {t | β 1 t ≤ p}) := by
  have hall := ae_pi_bounds (p := fun i t => 0 ≤ β i t ∧ β i t ≤ M) h
  have h1 : (firstPrice (Fin 2) 0).expRevenue μ β =
      ∫ y, max (β 0 (y 0)) (β 1 (y 1)) ∂(Measure.pi μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with y hy
    exact revenueAt_first fun i => (hy i).1
  rw [h1, integral_eq_cdf ((comp_eval_aemeasurable hβ 0).max (comp_eval_aemeasurable hβ 1)) hM
    (hall.mono fun y hy => (hy 0).1.trans (le_max_left _ _))
    (hall.mono fun y hy => max_le (hy 0).2 (hy 1).2)]
  simp only [priceCdf_first]

/-- **The expected revenue of a second-price auction** with truthful bidding, if the values are
nonnegative and those of bidder `j` are at most `M`. -/
theorem expRevenue_second {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, ∀ᵐ t ∂(μ i), 0 ≤ t) (j : Fin 2)
    (hj : ∀ᵐ t ∂(μ j), t ≤ M) :
    (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      ∫ p in (0 : ℝ)..M, (1 - ((μ 0).real (Set.Iic p) + (μ 1).real (Set.Iic p) -
        (μ 0).real (Set.Iic p) * (μ 1).real (Set.Iic p))) := by
  have hall := ae_pi_bounds (p := fun _ t => 0 ≤ t) h
  have hj' := (measurePreserving_eval μ j).quasiMeasurePreserving.ae hj
  have h1 : (secondPrice (Fin 2) 0).expRevenue μ (fun _ x => x) =
      ∫ y, min (y 0) (y 1) ∂(Measure.pi μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hall] with y hy
    exact revenueAt_second fun i => hy i
  rw [h1, integral_eq_cdf ((measurable_pi_apply 0).min (measurable_pi_apply 1)).aemeasurable hM
    (hall.mono fun y hy => le_min (hy 0) (hy 1)) (hj'.mono fun y hy => ?_)]
  · simp only [priceCdf_second]
  · refine le_trans ?_ hy
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _

end Krishna.Extensions
