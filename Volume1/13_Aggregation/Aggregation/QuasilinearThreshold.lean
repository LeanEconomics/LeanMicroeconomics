/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.EndowmentDemand
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Why strict concavity does not ensure a finite wealth threshold

Kreps I, p. 313. The rendered page asserts eventual income independence of
nonmoney demand for strictly concave quasilinear utility and bounded relative
prices. With nonlinear utility `x + 1 - exp(-x)` and prices `(1,2)`, unique demand
is `(income,0)` at every income. Strict concavity, continuity, local insatiability,
bounded relative prices, exact optimality and the failure of every finite
threshold are proved. This matches the qualification already recorded for
Chapter 3, Problem 3.9. `QuasilinearBundles` proves the corrected finite-surplus-
attainment version for arbitrary nonseparable nonmoney utility.
-/

namespace Kreps.Aggregation.QuasilinearThreshold
open Consumer
open scoped NNReal

/-- A strictly concave nonlinear component with marginal utility bounded below by one. -/
noncomputable def nonlinearUtility (x : ℝ) : ℝ := x + 1 - Real.exp (-x)

/-- The nonlinear component has marginal utility one plus exp(-x). -/
theorem nonlinearUtility_hasDeriv (x : ℝ) :
    HasDerivAt nonlinearUtility (1 + Real.exp (-x)) x := by
  convert ((hasDerivAt_id x).add_const 1).sub ((hasDerivAt_id x).neg.exp) using 1
  · funext t
    simp only [nonlinearUtility, Pi.sub_apply, id_eq, Pi.neg_apply]
  · simp

/-- The nonlinear component is strictly concave even on the whole real line. -/
theorem nonlinearUtility_strictConcave : StrictConcaveOn ℝ Set.univ nonlinearUtility := by
  apply strictConcaveOn_of_deriv2_neg' convex_univ
    (show Continuous nonlinearUtility by unfold nonlinearUtility; fun_prop).continuousOn
  intro x _
  have he : deriv nonlinearUtility = fun x => 1 + Real.exp (-x) :=
    funext fun x => (nonlinearUtility_hasDeriv x).deriv
  change deriv (deriv nonlinearUtility) x < 0
  rw [he]
  have h := ((hasDerivAt_id x).neg.exp).const_add 1
  have h' : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    convert h using 1 <;> simp
  rw [h'.deriv]
  nlinarith [Real.exp_pos (-x)]

/-- The nonlinear component is strictly increasing. -/
theorem nonlinearUtility_strictMono : StrictMono nonlinearUtility := by
  intro x y hxy
  have he := Real.exp_le_exp.mpr (neg_le_neg hxy.le)
  unfold nonlinearUtility
  linarith

/-- A continuous two-good quasilinear utility witnessing the missing threshold hypothesis. -/
noncomputable def utility (x : NonnegativeOrthant 2) : ℝ := nonlinearUtility (x.val 0) + x.val 1

/-- The fixed positive price vector (1,2). -/
def prices : PositivePrices 2 := ⟨![1, 2], by intro i; fin_cases i <;> norm_num⟩

/-- Spend all income on the first good and consume zero numeraire. -/
def demand (Y : ℝ≥0) : NonnegativeOrthant 2 :=
  ⟨![(Y : ℝ), 0], by
    intro i
    fin_cases i
    · exact Y.property
    · exact le_rfl⟩

/-- The quasilinear counterexample satisfies continuous utility on the full nonnegative orthant. -/
theorem utility_continuous : Continuous utility := by
  have hc : Continuous nonlinearUtility :=
    continuous_iff_continuousAt.mpr (fun x => (nonlinearUtility_hasDeriv x).continuousAt)
  exact (hc.comp ((continuous_apply 0).comp continuous_subtype_val)).add
    ((continuous_apply 1).comp continuous_subtype_val)

/-- Increasing both goods by an arbitrarily small amount strictly increases utility. -/
theorem utility_locallyInsatiable : LocallyInsatiable (UtilityPref utility) := by
  intro x ε hε
  let y : NonnegativeOrthant 2 := ⟨fun i => x.val i + ε / 2,
    fun i => add_nonneg (x.property i) (by positivity)⟩
  refine ⟨y, ?_, ?_⟩
  · change dist y.val x.val ≤ ε
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    change dist (x.val i + ε / 2) (x.val i) ≤ ε
    rw [Real.dist_eq]
    have he : x.val i + ε / 2 - x.val i = ε / 2 := by ring
    rw [he, abs_of_nonneg (by positivity)]
    linarith
  · have hm := nonlinearUtility_strictMono (show x.val 0 < x.val 0 + ε / 2 by linarith)
    change nonlinearUtility (x.val 0) + x.val 1 ≤
      nonlinearUtility (x.val 0 + ε / 2) + (x.val 1 + ε / 2) ∧
      ¬ nonlinearUtility (x.val 0 + ε / 2) + (x.val 1 + ε / 2) ≤
        nonlinearUtility (x.val 0) + x.val 1
    constructor <;> linarith

/-- All relative prices in the counterexample are bounded by two. -/
theorem price_ratios_bounded : ∀ i j : Fin 2, prices.val i / prices.val j ≤ 2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [prices]

/-- At every nonnegative income the explicit zero-numeraire bundle maximizes utility. -/
theorem demand_optimal (Y : ℝ≥0) : demand Y ∈ MarshallianDemand utility prices Y := by
  refine ⟨?_, fun z hz => ?_⟩
  · change Expenditure prices (demand Y) ≤ (Y : ℝ)
    simp [Expenditure, prices, demand, Fin.sum_univ_two]
  · have hb : z.val 0 + 2 * z.val 1 ≤ (Y : ℝ) := by
      simpa [BudgetSet, Expenditure, prices, Fin.sum_univ_two] using hz
    have h0 : 0 ≤ z.val 0 := z.property 0
    have h1 : 0 ≤ z.val 1 := z.property 1
    have hle : z.val 0 ≤ (Y : ℝ) := by linarith
    have he := Real.exp_le_exp.mpr (neg_le_neg hle)
    change nonlinearUtility (z.val 0) + z.val 1 ≤ nonlinearUtility (Y : ℝ) + 0
    unfold nonlinearUtility
    linarith

/-- The explicit zero-numeraire bundle is the unique optimum at every income. -/
theorem demand_unique (Y : ℝ≥0) {z : NonnegativeOrthant 2}
    (hz : z ∈ MarshallianDemand utility prices Y) : z = demand Y := by
  have hb : z.val 0 + 2 * z.val 1 ≤ (Y : ℝ) := by
    simpa [BudgetSet, Expenditure, prices, Fin.sum_univ_two] using hz.1
  have h0 : 0 ≤ z.val 0 := z.property 0
  have h1 : 0 ≤ z.val 1 := z.property 1
  have hle : z.val 0 ≤ (Y : ℝ) := by linarith
  have he := Real.exp_le_exp.mpr (neg_le_neg hle)
  have hu := hz.2 (demand Y) (demand_optimal Y).1
  change nonlinearUtility (Y : ℝ) + 0 ≤ nonlinearUtility (z.val 0) + z.val 1 at hu
  unfold nonlinearUtility at hu
  have hz0 : z.val 0 = (Y : ℝ) := by linarith
  have hz1 : z.val 1 = 0 := by linarith
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hz0
  · exact hz1

/-- Counterexample to p. 313: nonmoney demand never becomes constant above any finite income
threshold. -/
theorem no_finite_income_threshold : ¬∃ T : ℝ≥0, ∃ q : ℝ,
    ∀ Y : ℝ≥0, T ≤ Y → ∀ z ∈ MarshallianDemand utility prices Y, z.val 0 = q := by
  rintro ⟨T, q, h⟩
  have h1 := h T le_rfl (demand T) (demand_optimal T)
  have h2 := h (T + 1) (by simp) (demand (T + 1)) (demand_optimal (T + 1))
  change (T : ℝ) = q at h1
  change ((T + 1 : ℝ≥0) : ℝ) = q at h2
  simp only [NNReal.coe_add, NNReal.coe_one] at h2
  linarith

end Kreps.Aggregation.QuasilinearThreshold
