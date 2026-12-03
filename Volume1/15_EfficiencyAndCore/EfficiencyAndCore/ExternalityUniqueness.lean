/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ExternalityBudgets

/-!
# Global uniqueness of the literal Lindahl equilibrium

Kreps I, Problem 15.11(c). Normalized ordinary prices retain arbitrary signed bilateral
transfer prices initially. Global optimization derives their signs and excludes boundaries.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

/-- **Problem 15.11(c), uniqueness:** at first ordinary price one, every equilibrium has
the exact constructed allocation and all its economically relevant transfer prices. -/
theorem normalized_lindahl_unique {p r x}
    (he : LindahlEquilibrium economy planUtility ![1, p] Empty.elim r (x, Empty.elim)) :
    x = splitAllocation (plannerA lindahlWeight) (plannerB lindahlWeight) ∧
      p = relativePrice lindahlWeight ∧ r 0 1 0 = subsidy lindahlWeight ∧
      r 0 1 1 = 0 ∧ r 1 0 0 = 0 ∧ r 1 0 1 = 0 := by
  obtain ⟨hx, hbA, hbB, hoA, hoB⟩ := lindahl_log_optimization he
  have hwA : ∀ i, 0 ≤ aliceWeights i := by intro i; fin_cases i <;> norm_num [aliceWeights]
  have hwB : ∀ i, 0 ≤ bobWeights i := by intro i; fin_cases i <;> norm_num [bobWeights]
  have hqA := weightedLog_price_signs 0 hwA (by norm_num [aliceWeights]) hx hbA hoA
  have hqB := weightedLog_price_signs 2 hwB (by norm_num [bobWeights]) hx hbB hoB
  have hAp0 := hqA.2 0 (by norm_num [aliceWeights])
  have hAp1 := hqA.2 1 (by norm_num [aliceWeights])
  have hBp0 := hqB.2 0 (by norm_num [bobWeights])
  have hBn1 := hqB.1 1
  have hAn2 := hqA.1 2
  have hAn3 := hqA.1 3
  norm_num [alicePrices, bobPrices] at hAp0 hAp1 hBp0 hBn1 hAn2 hAn3
  have hp : 0 < p := by linarith only [hAp1, hBn1]
  have hs : 0 < -r 0 1 0 := by linarith only [hBp0]
  have hs1 : -r 0 1 0 < 1 := by linarith only [hAp0]
  obtain ⟨hAe, L, hL, hLA⟩ := weightedLog_mixed_budget_kkt 0 hwA
    (by norm_num [aliceWeights]) hx (by norm_num) hbA hoA
  obtain ⟨hBe, M, hM, hMB⟩ := weightedLog_mixed_budget_kkt 2 hwB
    (by norm_num [bobWeights]) hx (mul_pos (by norm_num) hp) hbB hoB
  have hAz2 := weightedLog_ignored_expenditure 0 hwA (by norm_num [aliceWeights]) hx hbA hoA
    2 (by norm_num [aliceWeights])
  have hAz3 := weightedLog_ignored_expenditure 0 hwA (by norm_num [aliceWeights]) hx hbA hoA
    3 (by norm_num [aliceWeights])
  have hBz1 := weightedLog_ignored_expenditure 2 hwB (by norm_num [bobWeights]) hx hbB hoB
    1 (by norm_num [bobWeights])
  change (-r 1 0 0) * x 1 0 = 0 at hAz2
  change (-r 1 0 1) * x 1 1 = 0 at hAz3
  change (-r 0 1 1) * x 0 1 = 0 at hBz1
  have hLA0 := hLA 0
  have hLA1 := hLA 1
  have hMB0 := hMB 0
  have hMB2 := hMB 2
  have hMB3 := hMB 3
  norm_num [aliceWeights, bobWeights, alicePrices, bobPrices,
    flatten] at hLA0 hLA1 hMB0 hMB2 hMB3
  have ha : 0 ≤ x 0 0 := he.feasible.1.1 0 0
  have hb : 0 ≤ x 0 1 := he.feasible.1.1 0 1
  have hc : 0 ≤ x 1 0 := he.feasible.1.1 1 0
  have hd : 0 ≤ x 1 1 := he.feasible.1.1 1 1
  have hc0 := he.feasible.2 0
  have hc1 := he.feasible.2 1
  norm_num [economy, Fin.sum_univ_two] at hc0 hc1
  replace hAe : (1 + r 0 1 0) * x 0 0 + ((p + r 0 1 1) * x 0 1 +
      ((-r 1 0 0) * x 1 0 + (-r 1 0 1) * x 1 1)) = 4 := by
    simpa [alicePrices, flatten, dotProduct, Fin.sum_univ_succ] using hAe
  replace hBe : (-r 0 1 0) * x 0 0 + ((-r 0 1 1) * x 0 1 +
      ((1 + r 1 0 0) * x 1 0 + (p + r 1 0 1) * x 1 1)) = 4 * p := by
    simpa [bobPrices, flatten, dotProduct, Fin.sum_univ_succ] using hBe
  have hval : x 0 0 + x 1 0 + p * (x 0 1 + x 1 1) = 4 + 4 * p := by
    nlinarith only [hAe, hBe]
  have hclear0 : x 0 0 + x 1 0 = 4 := by
    nlinarith only [hval, hc0, mul_nonneg hp.le (sub_nonneg.mpr hc1)]
  have hclear1 : x 0 1 + x 1 1 = 4 := by
    nlinarith only [hval, hclear0, hp]
  have hbudget : (1 - (-r 0 1 0)) * x 0 0 + p * x 0 1 = 4 := by
    nlinarith only [hAe, hAz2, hAz3, hBz1]
  have hA0 : 0 < x 0 0 → L * (1 - (-r 0 1 0)) * (x 0 0 + 1) = 1 := by
    simpa using hLA0.2
  have hA1 : 0 < x 0 1 → L * p * (x 0 1 + 1) = 1 := by
    intro hi
    have hr : r 0 1 1 = 0 := by nlinarith only [hBz1, hi]
    simpa [hr] using hLA1.2 hi
  have hB0 : 1 ≤ M * (x 1 0 + 1) := by
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hM.le (show 0 ≤ x 1 0 + 1 by linarith)) (show r 1 0 0 ≤ 0 by linarith)
    nlinarith only [hMB2.1, hn]
  have hB1 : 1 ≤ M * p * (x 1 1 + 1) := by
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hM.le (show 0 ≤ x 1 1 + 1 by linarith)) (show r 1 0 1 ≤ 0 by linarith)
    nlinarith only [hMB3.1, hn]
  have hB0e : 0 < x 1 0 → M * (x 1 0 + 1) = 1 := by
    intro hi
    have hr : r 1 0 0 = 0 := by nlinarith only [hAz2, hi]
    simpa [hr] using hMB2.2 hi
  have hB1e : 0 < x 1 1 → M * p * (x 1 1 + 1) = 1 := by
    intro hi
    have hr : r 1 0 1 = 0 := by nlinarith only [hAz3, hi]
    simpa [hr] using hMB3.2 hi
  have hBA : 1 / 2 ≤ M * (-r 0 1 0) * (x 0 0 + 1) := by simpa using hMB0.1
  have hBAe : 0 < x 0 0 → M * (-r 0 1 0) * (x 0 0 + 1) = 1 / 2 := by
    simpa using hMB0.2
  obtain ⟨ha', hb', hc', hd'⟩ := lindahl_kkt_interior ha hb hc hd hclear0 hclear1
    hs hs1 hL hM hbudget hA0 hA1 hB0 hB1 hBA hB0e hB1e hBAe
  obtain ⟨hea, heb, hec, hed, hep, hes⟩ := lindahl_interior_unique ha' hclear0 hclear1 hL hM
    hbudget (hA0 ha') (hA1 hb') (hB0e hc') (hB1e hd') (hBAe ha')
  refine ⟨?_, hep, by linarith only [hes], by nlinarith only [hBz1, hb'],
    by nlinarith only [hAz2, hc'], by nlinarith only [hAz3, hd']⟩
  funext h i
  fin_cases h <;> fin_cases i <;> simp [splitAllocation, hea, heb, hec, hed]

end Kreps.EfficiencyAndCore.ExternalityExample
