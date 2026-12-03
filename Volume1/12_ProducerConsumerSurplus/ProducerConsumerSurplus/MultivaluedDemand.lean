/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ProducerConsumerSurplus.ClassicalDemand.WelfareBasic

/-!
# A whole price interval with multivalued Marshallian demand

Kreps I, Problem 12.4, p. 305. With income four, second-good price one and first-good
price `p ∈ [1,2]`, the first-good demand set is exactly `[1,4/p]`. The utility below
is continuous and strictly increasing in the second coordinate, hence locally
insatiable. The flat demand segments therefore occur under the chapter's primitive
consumer assumptions.
-/

namespace Kreps.ProducerConsumerSurplus

open ClassicalDemand ConsumerChoice

/-- **Problem 12.4:** a continuous utility with a fan of flat budget-line segments. -/
noncomputable def multivaluedUtility (x : Fin 2 → ℝ) : ℝ :=
  (x 1 - 4 - 3 * max (1 - x 0) 0) / max 1 (x 0)

/-- The denominator of the counterexample utility is uniformly positive. -/
theorem multivalued_denominator_pos (x : Fin 2 → ℝ) : 0 < max 1 (x 0) :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- **Problem 12.4:** the example utility is continuous on the whole ambient space. -/
theorem multivaluedUtility_continuous : Continuous multivaluedUtility := by
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact (multivalued_denominator_pos x).ne'

/-- **Problem 12.4:** strictly increasing the second good raises utility locally. -/
theorem multivaluedUtility_local_insatiability :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref multivaluedUtility) := by
  intro x hx ε hε
  let y : Fin 2 → ℝ := ![x 0, x 1 + ε]
  have hy : y ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · exact hx 0
    · exact add_nonneg (hx 1) hε.le
  refine ⟨y, hy, ?_, ?_⟩
  · have hd : euclidDist y x = ε := by
      simp [euclidDist, y, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_pos hε]
    exact hd.le
  · apply (representsOn_utilityPref _ multivaluedUtility).strict_iff hy hx |>.mpr
    change (x 1 - 4 - 3 * max (1 - x 0) 0) / max 1 (x 0) <
      (x 1 + ε - 4 - 3 * max (1 - x 0) 0) / max 1 (x 0)
    exact (div_lt_div_iff_of_pos_right (multivalued_denominator_pos x)).mpr (by linarith)

/-- The two-good budget inequality written in coordinates. -/
theorem multivalued_budget_iff (p : ℝ) (x : Fin 2 → ℝ) :
    x ∈ budgetSet ![p, 1] 4 ↔ x ∈ nonnegOrthant 2 ∧ p * x 0 + x 1 ≤ 4 := by
  simp [budgetSet, dotProduct, Fin.sum_univ_two]

/-- Every affordable bundle has utility at most `-p`. -/
theorem multivalued_utility_bound {p : ℝ} (hp : p < 3) {x : Fin 2 → ℝ}
    (hx : x ∈ budgetSet ![p, 1] 4) : multivaluedUtility x ≤ -p := by
  have hb := (multivalued_budget_iff p x).mp hx
  by_cases hx1 : x 0 ≤ 1
  · simp only [multivaluedUtility, max_eq_left hx1, max_eq_left (sub_nonneg.mpr hx1),
      div_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hx1)]
  · have hx1' : 1 ≤ x 0 := (lt_of_not_ge hx1).le
    simp only [multivaluedUtility, max_eq_right hx1', max_eq_right (sub_nonpos.mpr hx1'),
      mul_zero, sub_zero]
    apply (div_le_iff₀ (zero_lt_one.trans_le hx1')).mpr
    linarith [hb.2]

/-- Equality in the utility bound means that the flat segment is reached and income is spent. -/
theorem multivalued_utility_eq_iff {p : ℝ} (hp : p < 3) {x : Fin 2 → ℝ}
    (hx : x ∈ budgetSet ![p, 1] 4) :
    multivaluedUtility x = -p ↔ 1 ≤ x 0 ∧ p * x 0 + x 1 = 4 := by
  have hb := (multivalued_budget_iff p x).mp hx
  have hformula (h : 1 ≤ x 0) : multivaluedUtility x = (x 1 - 4) / x 0 := by
    simp [multivaluedUtility, max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  constructor
  · intro heq
    have hge : 1 ≤ x 0 := by
      by_contra hn
      have hlt : x 0 < 1 := lt_of_not_ge hn
      simp only [multivaluedUtility, max_eq_left hlt.le,
        max_eq_left (sub_nonneg.mpr hlt.le), div_one] at heq
      nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hlt)]
    refine ⟨hge, ?_⟩
    rw [hformula hge, div_eq_iff (zero_lt_one.trans_le hge).ne'] at heq
    linarith
  · rintro ⟨hge, heq⟩
    rw [hformula hge, div_eq_iff (zero_lt_one.trans_le hge).ne']
    linarith

/-- An affordable point on every flat optimal segment. -/
theorem multivalued_reference_optimal {p : ℝ} (hp : p ∈ Set.Icc 1 2) :
    (![1, 4 - p] : Fin 2 → ℝ) ∈ walrasianDemand multivaluedUtility ![p, 1] 4 := by
  have hx : (![1, 4 - p] : Fin 2 → ℝ) ∈ budgetSet ![p, 1] 4 := by
    apply (multivalued_budget_iff _ _).mpr
    constructor
    · intro i
      fin_cases i
      · exact zero_le_one
      · change 0 ≤ 4 - p
        linarith [hp.2]
    · simp
  have hu : multivaluedUtility (![1, 4 - p] : Fin 2 → ℝ) = -p := by
    simp [multivaluedUtility]
  refine ⟨hx, fun y hy => ?_⟩
  rw [hu]
  exact multivalued_utility_bound (by linarith [hp.2]) hy

/-- Exact demand bundles in the counterexample. -/
theorem multivalued_demand_iff {p : ℝ} (hp : p ∈ Set.Icc 1 2) (x : Fin 2 → ℝ) :
    x ∈ walrasianDemand multivaluedUtility ![p, 1] 4 ↔
      x ∈ nonnegOrthant 2 ∧ 1 ≤ x 0 ∧ p * x 0 + x 1 = 4 := by
  have hp3 : p < 3 := by linarith [hp.2]
  constructor
  · intro hx
    have hlow := hx.2 _ (multivalued_reference_optimal hp).1
    have hval : multivaluedUtility x = -p := by
      have href : multivaluedUtility (![1, 4 - p] : Fin 2 → ℝ) = -p := by
        simp [multivaluedUtility]
      rw [href] at hlow
      exact le_antisymm (multivalued_utility_bound hp3 hx.1) hlow
    exact ⟨hx.1.1, (multivalued_utility_eq_iff hp3 hx.1).mp hval⟩
  · rintro ⟨hx, hx1, hbudget⟩
    have hb := (multivalued_budget_iff p x).mpr ⟨hx, hbudget.le⟩
    refine ⟨hb, fun y hy => ?_⟩
    rw [(multivalued_utility_eq_iff hp3 hb).mpr ⟨hx1, hbudget⟩]
    exact multivalued_utility_bound hp3 hy

/-- **Problem 12.4:** demand for good one is a nontrivial interval for every `p ∈ [1,2]`. -/
theorem problem_12_4 {p : ℝ} (hp : p ∈ Set.Icc 1 2) :
    (fun x : Fin 2 → ℝ => x 0) '' walrasianDemand multivaluedUtility ![p, 1] 4 =
      Set.Icc 1 (4 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx0, hx1, heq⟩ := (multivalued_demand_iff hp x).mp hx
    refine ⟨hx1, (le_div_iff₀ hp0).mpr ?_⟩
    nlinarith [hx0 1]
  · rintro ⟨ht1, ht2⟩
    have hpt : p * t ≤ 4 := by nlinarith [(le_div_iff₀ hp0).mp ht2]
    refine ⟨![t, 4 - p * t], (multivalued_demand_iff hp _).mpr ?_, by simp⟩
    refine ⟨?_, by simpa using ht1, by simp⟩
    intro i
    fin_cases i
    · change 0 ≤ t
      linarith
    · change 0 ≤ 4 - p * t
      linarith

/-- The interval in Problem 12.4 has distinct endpoints throughout the chosen price interval. -/
theorem problem_12_4_nontrivial {p : ℝ} (hp : p ∈ Set.Icc 1 2) : 1 < 4 / p := by
  rw [lt_div_iff₀ (zero_lt_one.trans_le hp.1)]
  linarith [hp.2]

/-- **Problem 12.4:** the example has rational, continuous, locally insatiable preferences. -/
theorem problem_12_4_preferences :
    RationalOn (nonnegOrthant 2) (utilityPref multivaluedUtility) ∧
      PrefContinuous (nonnegOrthant 2) (utilityPref multivaluedUtility) ∧
      LocallyNonsatiated (nonnegOrthant 2) (utilityPref multivaluedUtility) :=
  ⟨(representsOn_utilityPref _ multivaluedUtility).rationalOn,
    exercise_3_C_2 (representsOn_utilityPref _ multivaluedUtility)
      multivaluedUtility_continuous.continuousOn,
    multivaluedUtility_local_insatiability⟩

end Kreps.ProducerConsumerSurplus
