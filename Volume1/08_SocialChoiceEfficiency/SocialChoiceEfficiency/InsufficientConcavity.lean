/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.RiskNeutralDisagreement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strict concavity without an optimal syndicate rule

Kreps I, Problem 8.9, p. 196. Utility `2x - log(1 + exp x)` is strictly increasing
and strictly concave, but its marginal utility stays between one and two. Belief
odds of three to one make the statewise marginal-equality condition impossible.
The utility and derivative argument adapt Chapter 6's balanced-marginal example.
-/

namespace Kreps.SocialChoiceEfficiency

/-- A strictly concave utility with positive upper and lower bounds on marginal utility. -/
noncomputable def MildRiskUtility (x : ℝ) : ℝ := 2 * x - Real.log (1 + Real.exp x)

/-- The marginal utility of the insufficiently concave example. -/
theorem mildRisk_hasDerivAt (x : ℝ) :
    HasDerivAt MildRiskUtility (1 + 1 / (1 + Real.exp x)) x := by
  have h := ((hasDerivAt_id' x).const_mul 2).sub
    (((Real.hasDerivAt_exp x).const_add 1).log (by positivity))
  convert h using 1
  · rfl
  · field_simp
    ring

/-- Strict risk aversion and smooth increasing utility hold throughout the real line. -/
theorem mildRisk_regular : StrictMono MildRiskUtility ∧
    StrictConcaveOn ℝ Set.univ MildRiskUtility ∧ Differentiable ℝ MildRiskUtility := by
  have hd : Differentiable ℝ MildRiskUtility := fun x => (mildRisk_hasDerivAt x).differentiableAt
  refine ⟨strictMono_of_deriv_pos (fun x => ?_),
    StrictAnti.strictConcaveOn_univ_of_deriv hd.continuous ?_, hd⟩
  · rw [(mildRisk_hasDerivAt x).deriv]
    positivity
  · intro x y hxy
    rw [(mildRisk_hasDerivAt x).deriv, (mildRisk_hasDerivAt y).deriv]
    have hh : (1 : ℝ) / (1 + Real.exp y) < 1 / (1 + Real.exp x) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.exp_lt_exp.mpr hxy])
    linarith

/-- Marginal utilities cannot adjust enough to offset the example's probability disagreement. -/
theorem mildRisk_marginal_bounds (x : ℝ) : 1 < deriv MildRiskUtility x ∧
    deriv MildRiskUtility x < 2 := by
  rw [(mildRisk_hasDerivAt x).deriv]
  have hpos : 0 < 1 / (1 + Real.exp x) := by positivity
  have hlt : 1 / (1 + Real.exp x) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos x])
  constructor <;> linarith

/-- Two agents attach opposing three-to-one odds to two states. -/
noncomputable def MildRiskBeliefs (h s : Fin 2) : ℝ := if h = s then 3 / 4 else 1 / 4

/-- The two subjective probability vectors are strictly positive and normalized. -/
theorem mildRiskBeliefs_probabilities : (∀ h s, 0 < MildRiskBeliefs h s) ∧
    ∀ h, (∑ s, MildRiskBeliefs h s) = 1 := by
  constructor
  · intro h s
    unfold MildRiskBeliefs
    split_ifs <;> norm_num
  · intro h
    fin_cases h <;> norm_num [MildRiskBeliefs, Fin.sum_univ_two]

/-- **Problem 8.9**, strict concavity alone does not ensure an unrestricted optimum. -/
theorem problem_8_9_strict_concavity (w : Fin 2 → ℝ)
    {x : SyndicateAllocation (Fin 2) (Fin 2)} (hx : x ∈ SharingDomain w False) :
    ¬∀ y ∈ SharingDomain w False,
      SyndicateWelfare (fun _ => MildRiskUtility) MildRiskBeliefs (fun _ => 1) y ≤
      SyndicateWelfare (fun _ => MildRiskUtility) MildRiskBeliefs (fun _ => 1) x := by
  intro hm
  have hs := (proposition_8_12 w (fun _ => MildRiskUtility) MildRiskBeliefs
    (fun _ => 1) False hx).mp hm 0
  have he := unrestricted_marginals_equal (fun _ => MildRiskUtility)
    (fun h => (1 : ℝ) * MildRiskBeliefs h 0) (fun _ => mildRisk_regular.2.2)
    (w 0) (hx 0) hs 0 1
  norm_num [MildRiskBeliefs] at he
  have hi := mildRisk_marginal_bounds (x 0 0)
  have hj := mildRisk_marginal_bounds (x 0 1)
  linarith

end Kreps.SocialChoiceEfficiency
