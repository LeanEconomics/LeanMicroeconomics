/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential sums

Background for Strzalecki, *Stochastic Choice Theory*, Section 4.6 (pp. 58-59). The difference of
the expected CARA (or CRRA) utilities of two lotteries is, as a function of the coefficient `s` of
risk aversion, the exponential sum `∑ i, c i * exp (-s * w i)` divided by `s`. For large `s` the
term with the smallest exponent `w i₀` dominates.

* If `w i₀ ≥ 0` and `c i₀ > 0`, the quotient is eventually strictly decreasing
  (`expSum_div_strictAntiOn`); if `w i₀ < 0` and `c i₀ > 0`, it is eventually strictly increasing
  (`expSum_div_strictMonoOn`).
* An exponential sum with a dominating term has only countably many zeros (`countable_zeros`).
-/

namespace Strzalecki.StochasticRisk

variable {ι : Type*} {F : Finset ι} {c w : ι → ℝ} {i₀ : ι}

/-- An exponential sum. -/
noncomputable def expSum (F : Finset ι) (c w : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ F, c i * Real.exp (-s * w i)

theorem tendsto_exp_linear {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    Filter.Tendsto (fun s : ℝ => Real.exp (-s * d) * (a + s * b)) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun s : ℝ => s * d) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_const hd
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h0
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h0
  have h3 := (h1.const_mul a).add (h2.const_mul (b / d))
  rw [mul_zero, mul_zero, add_zero] at h3
  refine h3.congr fun s => ?_
  simp only [Function.comp_apply, pow_zero, one_mul, pow_one]
  rw [show -(s * d) = -s * d by ring]
  field_simp

/-- After division by the dominating exponential, the other terms vanish. -/
theorem tendsto_expSum_tail (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) (a : ℝ) (b : ι → ℝ)
    [DecidableEq ι] : Filter.Tendsto (fun s : ℝ => ∑ i ∈ F.erase i₀,
      c i * (Real.exp (-s * (w i - w i₀)) * (a + s * b i))) Filter.atTop (nhds 0) := by
  have h := tendsto_finsetSum (F.erase i₀) fun i hi => (tendsto_exp_linear
    (sub_pos.2 (hw i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))) a (b i)).const_mul
      (c i)
  simpa using h

theorem expSum_factor [DecidableEq ι] (hi : i₀ ∈ F) (f : ι → ℝ) (s : ℝ) :
    ∑ i ∈ F, c i * (Real.exp (-s * w i) * f i) = Real.exp (-s * w i₀) *
      (c i₀ * f i₀ + ∑ i ∈ F.erase i₀, c i * (Real.exp (-s * (w i - w i₀)) * f i)) := by
  rw [← Finset.add_sum_erase F _ hi, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show -s * w i = -s * w i₀ + -s * (w i - w i₀) by ring, Real.exp_add]
    ring

/-- For large `s` the exponential sum has the sign of the coefficient of the dominating term. -/
theorem eventually_expSum_pos (hi : i₀ ∈ F) (hc : 0 < c i₀)
    (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) : ∀ᶠ s in Filter.atTop, 0 < expSum F c w s := by
  classical
  have h := tendsto_expSum_tail (c := c) hw 1 fun _ => 0
  filter_upwards [h.eventually (eventually_gt_nhds (show -c i₀ < 0 by linarith))] with s hs
  have h1 := expSum_factor (c := c) (w := w) hi (fun _ => 1 + s * 0) s
  have h2 : expSum F c w s = ∑ i ∈ F, c i * (Real.exp (-s * w i) * (1 + s * 0)) := by
    simp [expSum]
  rw [h2, h1]
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem hasDerivAt_expSum_div {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => s⁻¹ * expSum F c w s)
      (-(s ^ 2)⁻¹ * ∑ i ∈ F, c i * (Real.exp (-s * w i) * (1 + s * w i))) s := by
  have h1 : HasDerivAt (expSum F c w) (∑ i ∈ F, c i * (Real.exp (-s * w i) * -w i)) s := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (c i) ?_
    have h2 : HasDerivAt (fun s : ℝ => -s * w i) (-w i) s := by
      have := (hasDerivAt_neg s).mul_const (w i)
      simpa using this
    exact h2.exp
  refine ((hasDerivAt_inv hs).mul h1).congr_deriv ?_
  rw [expSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- **If the smallest exponent is nonnegative, the exponential sum divided by `s` is eventually
strictly decreasing.** -/
theorem expSum_div_strictAntiOn (hi : i₀ ∈ F) (hc : 0 < c i₀)
    (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) (h0 : 0 ≤ w i₀) :
    ∃ T > 0, StrictAntiOn (fun s => s⁻¹ * expSum F c w s) (Set.Ici T) := by
  classical
  have h := tendsto_expSum_tail (c := c) hw 1 w
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (h.eventually (eventually_gt_nhds (show -c i₀ < 0 by linarith)))
  have hpos : ∀ s ∈ Set.Ici (max T 1), (0 : ℝ) < s := fun s hs =>
    lt_of_lt_of_le one_pos ((le_max_right T 1).trans hs)
  refine ⟨max T 1, lt_of_lt_of_le one_pos (le_max_right T 1), strictAntiOn_of_deriv_neg
    (convex_Ici _) (fun s hs => (hasDerivAt_expSum_div (hpos s hs).ne').continuousAt
      |>.continuousWithinAt) fun s hs => ?_⟩
  rw [interior_Ici] at hs
  have hs' : s ∈ Set.Ici (max T 1) := Set.Ioi_subset_Ici_self hs
  have hs0 := hpos s hs'
  rw [(hasDerivAt_expSum_div hs0.ne').deriv, expSum_factor hi (fun i => 1 + s * w i) s]
  refine mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (mul_pos (Real.exp_pos _) ?_)
  have h1 := hT s ((le_max_left T 1).trans hs')
  have h2 : 0 ≤ c i₀ * (s * w i₀) := mul_nonneg hc.le (mul_nonneg hs0.le h0)
  linarith

/-- **If the smallest exponent is negative, the exponential sum divided by `s` is eventually
strictly increasing.** -/
theorem expSum_div_strictMonoOn (hi : i₀ ∈ F) (hc : 0 < c i₀)
    (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) (h0 : w i₀ < 0) :
    ∃ T > 0, StrictMonoOn (fun s => s⁻¹ * expSum F c w s) (Set.Ici T) := by
  classical
  have h := tendsto_expSum_tail (c := c) hw 1 w
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    (h.eventually (eventually_lt_nhds (show (0 : ℝ) < c i₀ by linarith)))
  set M := max (max T 1) (2 / (-w i₀)) with hM
  have hpos : ∀ s ∈ Set.Ici M, (0 : ℝ) < s := fun s hs =>
    lt_of_lt_of_le one_pos (((le_max_right T 1).trans (le_max_left _ _)).trans hs)
  refine ⟨M, hpos M Set.self_mem_Ici, strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun s hs => (hasDerivAt_expSum_div (hpos s hs).ne').continuousAt.continuousWithinAt)
      fun s hs => ?_⟩
  rw [interior_Ici] at hs
  have hs' : s ∈ Set.Ici M := Set.Ioi_subset_Ici_self hs
  have hs0 := hpos s hs'
  rw [(hasDerivAt_expSum_div hs0.ne').deriv, expSum_factor hi (fun i => 1 + s * w i) s]
  refine mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
    (mul_neg_of_pos_of_neg (Real.exp_pos _) ?_)
  have h1 := hT s (((le_max_left T 1).trans (le_max_left _ _)).trans hs')
  have h2 : 2 ≤ s * -w i₀ := by
    have h3 : 2 / (-w i₀) ≤ s := (le_max_right _ _).trans hs'
    rwa [div_le_iff₀ (by linarith)] at h3
  have h3 : c i₀ * (1 + s * w i₀) ≤ c i₀ * (-1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  linarith

/-- An exponential sum with a dominating term is an analytic function that is not zero, so it has
only countably many zeros. -/
theorem countable_zeros (hi : i₀ ∈ F) (hc : 0 < c i₀) (hw : ∀ i ∈ F, i ≠ i₀ → w i₀ < w i) :
    {s | expSum F c w s = 0}.Countable := by
  have han : AnalyticOnNhd ℝ (expSum F c w) Set.univ := by
    intro s _
    refine Finset.analyticAt_fun_sum F fun i _ => analyticAt_const.mul ?_
    exact (analyticAt_id.neg.mul analyticAt_const).rexp
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · obtain ⟨s, hs⟩ := (eventually_expSum_pos hi hc hw).exists
    exact absurd (h (Set.mem_univ s)) hs.ne'
  · have hd : IsDiscrete ({s | expSum F c w s = 0} ∩ Set.univ) :=
      isDiscrete_of_codiscreteWithin h
    rw [Set.inter_univ] at hd
    have := hd.to_subtype
    exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

end Strzalecki.StochasticRisk
