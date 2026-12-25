/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import StrzaleckiRationalInattention.PriorDependence
import StrzaleckiRationalInattention.RelativeEntropy

/-!
# Mutual information

Strzalecki, *Stochastic Choice Theory*, Section 6.3 (p. 88). `miCost κ` is mutual information in
the natural logarithm, times `κ` (the book has the letter lambda). `definition_6_5` is the
definition in the book, with logarithms to the base 2; it is `miCost (κ / log 2)`.

* `equation_6_4`: the double sum over states and messages is the expected reduction of entropy.
* `isUPS_miCost` and `proposition_6_11_mutual_information`: mutual information is UPS, with minus
  the entropy as the convex function, so it depends on the prior.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-- The entropy of a belief, with natural logarithms. -/
noncomputable def entropy (q : S → ℝ) : ℝ := ∑ s, Real.negMulLog (q s)

/-- The entropy of a belief as printed (Strzalecki, p. 88), with logarithms to the base 2. -/
noncomputable def entropyTwo (q : S → ℝ) : ℝ := -∑ s, q s * Real.logb 2 (q s)

/-- The two entropies differ by the factor `log 2`. -/
theorem entropyTwo_eq (q : S → ℝ) : entropyTwo q = entropy q / Real.log 2 := by
  simp only [entropyTwo, entropy, Real.logb, Real.negMulLog, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem continuous_entropy : Continuous (entropy (S := S)) :=
  continuous_finsetSum _ fun s _ => Real.continuous_negMulLog.comp (continuous_apply s)

theorem convexOn_neg_entropy : ConvexOn ℝ (beliefSet S) fun q => -entropy q := by
  refine ⟨convex_beliefSet S, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [entropy, smul_eq_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := Real.concaveOn_negMulLog.2 (hx.1 s) (hy.1 s) ha hb hab
  simp only [smul_eq_mul] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **The entropy is not negative**; it is zero for a belief that is certain. -/
theorem entropy_nonneg {q : S → ℝ} (hq : q ∈ beliefSet S) : 0 ≤ entropy q :=
  Finset.sum_nonneg fun s _ => Real.negMulLog_nonneg (hq.1 s)
    ((Finset.single_le_sum (fun t _ => hq.1 t) (Finset.mem_univ s)).trans hq.2.le)

theorem entropy_certainty (s : S) : entropy (certainty s) = 0 := by
  classical
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : t = s <;> simp [certainty, h]

/-! ### The cost function -/

/-- **Mutual information as a cost function**, with natural logarithms and the parameter `κ`: the
expected reduction of entropy, times `κ`. -/
noncomputable def miCost (κ : ℝ) : CostFunction S := upsCost fun q => κ * -entropy q

theorem continuousOn_mi (κ : ℝ) : ContinuousOn (fun q : S → ℝ => κ * -entropy q) (beliefSet S) :=
  (continuous_const.mul continuous_entropy.neg).continuousOn

/-- Mutual information is UPS, with minus the entropy as the convex function (p. 90). -/
theorem isUPS_miCost {κ : ℝ} (hκ : 0 ≤ κ) : IsUPS (miCost (S := S) κ) :=
  isUPS_upsCost (convexOn_neg_entropy.smul hκ) (continuousOn_mi κ)

/-- The value of the cost: `κ ∫ [H(p_μ) - H(q)] μ(dq)`. -/
theorem toReal_miCost {κ : ℝ} (hκ : 0 ≤ κ) (μ : Law S) :
    (miCost κ μ).toReal = κ * expect μ fun q => entropy (barycenter μ) - entropy q := by
  have h1 := map_barycenter_le μ (convexOn_neg_entropy.smul hκ) (continuousOn_mi κ)
  simp only [smul_eq_mul] at h1
  rw [miCost, upsCost, ENNReal.toReal_ofReal (sub_nonneg.2 h1),
    expect_const_mul μ κ,
    expect_neg μ entropy,
    expect_sub μ continuousOn_const continuous_entropy.continuousOn, expect_const]
  ring

/-- **Definition 6.5** (Strzalecki, p. 88) as printed, with the entropy to the base 2. -/
noncomputable def definition_6_5 (κ : ℝ) : CostFunction S := fun μ =>
  ENNReal.ofReal (κ * expect μ fun q => entropyTwo (barycenter μ) - entropyTwo q)

/-- The base of the logarithm only changes the parameter. -/
theorem definition_6_5_eq {κ : ℝ} (hκ : 0 ≤ κ) :
    definition_6_5 (S := S) κ = miCost (κ / Real.log 2) := by
  have h2 : 0 ≤ κ / Real.log 2 := div_nonneg hκ (Real.log_nonneg one_le_two)
  funext μ
  rw [← ENNReal.ofReal_toReal ((isUPS_miCost h2).choose_spec.2.2 μ).1, toReal_miCost h2,
    definition_6_5]
  congr 1
  simp only [entropyTwo_eq]
  have h3 : (fun q : S → ℝ => entropy (barycenter μ) / Real.log 2 - entropy q / Real.log 2) =
      fun q => (Real.log 2)⁻¹ * (entropy (barycenter μ) - entropy q) := by
    funext q
    ring
  rw [h3, expect_const_mul μ (Real.log 2)⁻¹]
  ring

/-! ### Mutual information of a joint distribution -/

/-- The mutual information between the state and the message for the prior `p` and the experiment
`β`: the relative entropies of the `β s` to the distribution of messages, averaged with `p`. -/
noncomputable def mutualInformation {M : Type*} [Fintype M] (p : S → ℝ) (β : S → M → ℝ) : ℝ :=
  ∑ s, p s * relEntropy (β s) (messageProb p β)

/-- `mutualInformation` is the double sum (6.4) (Strzalecki, p. 88) for the joint distribution
`P(s, m) = p(s) β(m | s)`. -/
theorem mutualInformation_eq {M : Type*} [Fintype M] (p : S → ℝ) (β : S → M → ℝ) :
    mutualInformation p β =
      ∑ s, ∑ m, p s * β s m * Real.log (p s * β s m / (p s * messageProb p β m)) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [relEntropy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : p s = 0
  · simp [h]
  · rw [mul_div_mul_left _ _ h, mul_assoc]

theorem messageProb_mul_entropy {M : Type*} {p : S → ℝ} (hp : p ∈ beliefSet S) {β : S → M → ℝ}
    {m : M} (hβ : ∀ s, 0 ≤ β s m) : messageProb p β m * -entropy (posterior p β m) =
      ∑ s, p s * β s m * Real.log (p s * β s m / messageProb p β m) := by
  rw [entropy, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := messageProb_mul_posterior hp.1 hβ s
  rw [Real.negMulLog, neg_mul, neg_neg, ← mul_assoc, h1]
  by_cases h : messageProb p β m = 0
  · rw [← h1, h, zero_mul, zero_mul, zero_mul]
  · rw [posterior_eq_div h]

/-- **Equation (6.4)** (Strzalecki, p. 88): the mutual information between the state and the message
is the expected reduction of entropy. -/
theorem equation_6_4 {M : Type*} [Fintype M] (p : beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) :
    expect (experimentLaw p β hβ) (fun q => entropy (p : S → ℝ) - entropy q) =
      ∑ s, ∑ m, (p : S → ℝ) s * β s m * Real.log ((p : S → ℝ) s * β s m /
        ((p : S → ℝ) s * messageProb (p : S → ℝ) β m)) := by
  have h1 : expect (experimentLaw p β hβ) entropy =
      -∑ s, ∑ m, (p : S → ℝ) s * β s m *
        Real.log ((p : S → ℝ) s * β s m / messageProb (p : S → ℝ) β m) := by
    rw [expect_experimentLaw p hβ continuous_entropy.continuousOn, Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← messageProb_mul_entropy p.2 fun s => (hβ s).1 m]
    ring
  have h2 : entropy (p : S → ℝ) =
      -∑ s, ∑ m, (p : S → ℝ) s * β s m * Real.log ((p : S → ℝ) s) := by
    rw [entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hβ s).2, mul_one, Real.negMulLog, neg_mul]
  rw [expect_sub _ continuousOn_const continuous_entropy.continuousOn, expect_const, h1, h2,
    neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (p : S → ℝ) s * β s m = 0
  · rw [h, zero_mul, zero_mul, zero_mul, sub_self]
  · have h3 : (p : S → ℝ) s ≠ 0 := left_ne_zero_of_mul h
    have h4 : messageProb (p : S → ℝ) β m ≠ 0 := by
      intro h5
      rw [messageProb_eq, Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg (p.2.1 t) ((hβ t).1 m)] at h5
      exact h (h5 s (Finset.mem_univ s))
    rw [Real.log_div h h4, Real.log_div h (mul_ne_zero h3 h4), Real.log_mul h3 h4]
    ring

/-- The cost of an experiment is `κ` times the mutual information of the state and the message. -/
theorem toReal_miCost_experimentLaw {M : Type*} [Fintype M] {κ : ℝ} (hκ : 0 ≤ κ) (p : beliefSet S)
    {β : S → M → ℝ} (hβ : IsExperiment β) :
    (miCost κ (experimentLaw p β hβ)).toReal = κ * mutualInformation (p : S → ℝ) β := by
  rw [toReal_miCost hκ, barycenter_experimentLaw, equation_6_4 p hβ, mutualInformation_eq]

/-- Mutual information is not zero if there are at least two states. -/
theorem miCost_ne_zero {κ : ℝ} (hκ : 0 < κ) [Nontrivial S] :
    ∃ μ : Law S, miCost κ μ ≠ 0 := by
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  refine ⟨fullLaw u, fun h => ?_⟩
  have h1 := toReal_miCost hκ.le (fullLaw u)
  rw [h, ENNReal.toReal_zero, barycenter_fullLaw,
    expect_sub _ continuousOn_const continuous_entropy.continuousOn, expect_const,
    expect_fullLaw _ continuous_entropy.continuousOn] at h1
  simp only [entropy_certainty, mul_zero, Finset.sum_const_zero, sub_zero] at h1
  have h2 : 0 < entropy (u : S → ℝ) := by
    refine Finset.sum_pos (fun s _ => ?_) Finset.univ_nonempty
    have h3 : 1 < (Fintype.card S : ℝ) := Nat.one_lt_cast.2 Fintype.one_lt_card
    change 0 < Real.negMulLog (Fintype.card S : ℝ)⁻¹
    rw [Real.negMulLog, Real.log_inv, neg_mul_neg]
    exact mul_pos (inv_pos.2 (by linarith)) (Real.log_pos h3)
  exact (mul_pos hκ h2).ne h1

/-- **Mutual information is prior-dependent** (Strzalecki, Proposition 6.11, p. 91). -/
theorem proposition_6_11_mutual_information {κ : ℝ} (hκ : 0 < κ) [Nontrivial S] :
    ¬ PriorIndependent (miCost (S := S) κ) :=
  proposition_6_11 (isUPS_miCost hκ.le) (miCost_ne_zero hκ)

end Strzalecki.RationalInattention
