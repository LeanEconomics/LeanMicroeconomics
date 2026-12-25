/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicOptimal
import BorgersDominantExamples.OptimalAuctions
import BorgersDominantExamples.PublicGoodMechanisms

/-!
# Canonical public good mechanisms among the optimal mechanisms of Chapter 3

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.3.4 (p. 88): the mechanisms
of Propositions 3.8 and 3.9 include canonical mechanisms.

* `canonicalPublic_interim`: for measurable scores a canonical mechanism is admissible in the sense
  of Chapter 3 for every distribution of the types, and it satisfies the monotonicity and payment
  conditions of Propositions 3.8 and 3.9.
* `claim_4_3_profit`: with the virtual valuations as scores it maximises expected profit.
* `claim_4_3_second_best`: with the weighted virtual valuations of (3.34) as scores it maximises
  expected welfare among the feasible mechanisms.

The virtual valuations have to be continuous, because Definition 4.4 requires continuous scores.
The rules of Chapter 3 produce the good if the sum of the scores is greater than the cost, the rule
of Definition 4.4 also if it is equal to the cost. The difference has probability zero.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism PublicMechanism prior IsProfile)
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity} {c : ℝ}

theorem measurable_othersScore {ψ : ι → ℝ → ℝ} (hm : ∀ i, Measurable (ψ i)) (i : ι) :
    Measurable fun θ : ι → ℝ => othersScore ψ θ i :=
  Finset.measurable_fun_sum _ fun j _ => (hm j).comp (measurable_pi_apply j)

open Classical in
theorem canonicalPublic_t_eq {lo hi : ι → ℝ} {ψ : ι → ℝ → ℝ} (hψ : IsScore lo hi ψ)
    (hle : ∀ i, lo i ≤ hi i) (θ : ι → ℝ) (i : ι) : (canonicalPublic lo hi ψ c).t θ i =
      if c ≤ ∑ j, ψ j (θ j) then (if c - othersScore ψ θ i ≤ ψ i (hi i) then
        lowestReaching (lo i) (hi i) (ψ i) (c - othersScore ψ θ i) else 0) else 0 := by
  have hh : hi i ∈ Set.Icc (lo i) (hi i) := ⟨hle i, le_rfl⟩
  have e : producingTypes lo hi ψ c θ i =
      {x | x ∈ Set.Icc (lo i) (hi i) ∧ c - othersScore ψ θ i ≤ ψ i x} := by
    ext x; exact and_congr_right fun _ => sub_le_iff_le_add.symm
  change (if _ then _ else _) = _
  refine if_congr Iff.rfl ?_ rfl
  rw [e]
  split_ifs with h
  · have h1 : hi i ∈ {x | x ∈ Set.Icc (lo i) (hi i) ∧ c - othersScore ψ θ i ≤ ψ i x} := ⟨hh, h⟩
    exact congrArg sInf (Set.insert_eq_of_mem h1).symm
  · have h1 : {x | x ∈ Set.Icc (lo i) (hi i) ∧ c - othersScore ψ θ i ≤ ψ i x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx =>
        h (hx.2.trans ((hψ.strictMono i).monotoneOn hx.1 hh hx.1.2))
    rw [h1, Real.sInf_empty]

/-- For measurable scores a canonical mechanism is admissible for every distribution of the types;
its interim probabilities are increasing, and its interim payments are those of Propositions 3.8 and
3.9. -/
theorem canonicalPublic_interim {ψ : ι → ℝ → ℝ}
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) ψ) (hm : ∀ i, Measurable (ψ i))
    {M : PublicMechanism ι}
    (hM : M = canonicalPublic (fun i => (D i).lo) (fun i => (D i).hi) ψ c) :
    BayesianExamples.IsDecisionRule D M.q ∧ M.toDirect.IsAdmissible D ∧
      (∀ i, MonotoneOn (M.toDirect.Q D i) (Set.Icc (D i).lo (D i).hi)) ∧
      ∀ i, ∀ x ∈ Set.Icc (D i).lo (D i).hi, M.toDirect.T D i x =
        x * M.toDirect.Q D i x - ∫ s in (D i).lo..x, M.toDirect.Q D i s := by
  classical
  have hle : ∀ i, (D i).lo ≤ (D i).hi := fun i => (D i).lo_lt_hi.le
  have hS : MeasurableSet {θ : ι → ℝ | c ≤ ∑ j, ψ j (θ j)} := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun j _ => (hm j).comp (measurable_pi_apply j))
  have hq : BayesianExamples.IsDecisionRule D M.q := by
    subst hM
    refine ⟨Measurable.ite hS measurable_const measurable_const, fun θ hθ => ?_⟩
    rcases canonicalPublic_zeroOne _ _ ψ c θ hθ with h | h <;> rw [h] <;> simp
  have ht : ∀ i, Measurable fun θ => M.t θ i := fun i => by
    subst hM
    simp only [canonicalPublic_t_eq hψ hle]
    have h1 := (measurable_othersScore hm i).const_sub c
    exact Measurable.ite hS (Measurable.ite (measurableSet_le h1 measurable_const)
      ((lowestReaching_mono (hle i) (ψ i)).measurable.comp h1) measurable_const) measurable_const
  have hA : M.toDirect.IsAdmissible D := by
    refine BayesianExamples.admissible_of_bounded ⟨fun _ => hq.measurable, fun i =>
      ⟨1, fun θ hθ => ?_⟩⟩ ht fun i => ⟨|(D i).lo| + |(D i).hi|, fun θ _ => ?_⟩
    · have := hq.mem_Icc θ hθ
      change |M.q θ| ≤ 1
      rw [abs_of_nonneg this.1]; exact this.2
    · change |M.t θ i| ≤ _
      subst hM
      rw [canonicalPublic_t_eq hψ hle]
      split_ifs
      · exact MWG.MechanismDesign.re_abs_le_of_mem (lowestReaching_mem (hle i) _ _)
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
  have h1 := canonicalPublic_isDSIC hψ c
  have h2 := BayesianExamples.isIC_and_lowest_zero_iff.1 ⟨isIC_of_isDSIC hA (by
    subst hM; exact h1.1), fun i => U_lowest_eq_zero hA fun θ hθ => by
      subst hM; exact canonicalPublic_lowest hψ c hθ i⟩
  exact ⟨hq, hA, h2⟩

/-- Börgers, p. 88, about Proposition 3.9: if the virtual valuations are strictly increasing and
continuous, the canonical mechanism with these scores maximises expected profit among all Bayesian
incentive compatible, interim individually rational mechanisms. By Proposition 4.7 it is dominant
strategy incentive-compatible and ex post individually rational. -/
theorem claim_4_3_profit [Nonempty ι]
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) fun i => (D i).virtualValue) (c : ℝ) :
    BayesianExamples.IsProfitMaximizing D c (canonicalPublic (fun i => (D i).lo)
      (fun i => (D i).hi) (fun i => (D i).virtualValue) c) := by
  have hm := fun i => MWG.MechanismDesign.mss_measurable_virtualValue (D i)
  obtain ⟨h1, h2, h3, h4⟩ := canonicalPublic_interim (c := c) hψ hm rfl
  refine (BayesianExamples.proposition_3_9 hψ.strictMono h1 h2).2 ⟨h3, ?_, h4⟩
  filter_upwards [BayesianExamples.sum_strictMono_ne hm hψ.strictMono c] with θ hθ
  have e : c + ∑ i, (1 - (D i).cdf (θ i)) / (D i).dens (θ i) < ∑ i, θ i ↔
      c < ∑ i, (D i).virtualValue (θ i) := by
    simp only [TypeDensity.virtualValue, Finset.sum_sub_distrib, lt_sub_iff_add_lt]
  rcases lt_or_gt_of_ne hθ with h | h
  · have h7 : BayesianExamples.profitRule D c θ = 0 := by
      rw [BayesianExamples.profitRule, Set.indicator_of_notMem]
      exact fun h' => lt_asymm h (e.1 h')
    rw [h7]
    exact canonicalPublic_q_iff.2.2 h
  · have h7 : BayesianExamples.profitRule D c θ = 1 := by
      rw [BayesianExamples.profitRule, Set.indicator_of_mem]
      · rfl
      · exact e.2 h
    rw [h7]
    exact canonicalPublic_q_iff.1.2 h.le

/-- Börgers, p. 88, about Proposition 3.8: if the virtual valuations are strictly increasing and
continuous, and `∑ lo_i < c < ∑ hi_i`, there is a multiplier `l > 0` such that the canonical
mechanism with the scores `θ_i - (l / (1 + l)) (1 - F_i(θ_i)) / f_i(θ_i)` of (3.34) maximises
expected welfare among all mechanisms that are Bayesian incentive compatible, interim individually
rational and ex ante budget balanced. -/
theorem claim_4_3_second_best [Nontrivial ι] (h1 : ∑ i, (D i).lo < c) (h2 : c < ∑ i, (D i).hi)
    (hψ : IsScore (fun i => (D i).lo) (fun i => (D i).hi) fun i => (D i).virtualValue) :
    ∃ l : ℝ, 0 < l ∧
      IsScore (fun i => (D i).lo) (fun i => (D i).hi)
        (fun i x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) ∧
      BayesianExamples.IsSecondBest D c (canonicalPublic (fun i => (D i).lo) (fun i => (D i).hi)
        (fun i x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x)) c) := by
  obtain ⟨l, hl, hbind⟩ := BayesianExamples.claim_3_3_multiplier h1 h2 hψ.strictMono
  set w : ι → ℝ → ℝ := fun i x => x - l / (1 + l) * ((1 - (D i).cdf x) / (D i).dens x) with hw
  have e1 : ∀ i x, w i x = x - l / (1 + l) * (x - (D i).virtualValue x) := fun i x => by
    simp only [hw, TypeDensity.virtualValue]; ring
  have hs : IsScore (fun i => (D i).lo) (fun i => (D i).hi) w :=
    ⟨fun i => BayesianExamples.equation_3_35 (hψ.strictMono i) hl.le, fun i =>
      (continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.sub (hψ.continuousOn i)))).congr
        fun x _ => e1 i x⟩
  have hm : ∀ i, Measurable (w i) := fun i => by
    rw [show w i = fun x => x - l / (1 + l) * (x - (D i).virtualValue x) from funext (e1 i)]
    exact measurable_id.sub ((measurable_id.sub
      (MWG.MechanismDesign.mss_measurable_virtualValue (D i))).const_mul _)
  refine ⟨l, hl, hs, ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := canonicalPublic_interim (c := c) hs hm rfl
  refine (BayesianExamples.isSecondBest_iff hψ.strictMono hl hbind h3 h4).2 ⟨h5, ?_, h6⟩
  filter_upwards [BayesianExamples.sum_strictMono_ne hm hs.strictMono c] with θ hθ
  have e : c + ∑ i, l / (1 + l) * ((1 - (D i).cdf (θ i)) / (D i).dens (θ i)) < ∑ i, θ i ↔
      c < ∑ i, w i (θ i) := by
    simp only [hw, Finset.sum_sub_distrib, lt_sub_iff_add_lt]
  rcases lt_or_gt_of_ne hθ with h | h
  · have h7 : BayesianExamples.secondBestRule D c l θ = 0 := by
      rw [BayesianExamples.secondBestRule, Set.indicator_of_notMem]
      exact fun h' => lt_asymm h (e.1 h')
    rw [h7]
    exact canonicalPublic_q_iff.2.2 h
  · have h7 : BayesianExamples.secondBestRule D c l θ = 1 := by
      rw [BayesianExamples.secondBestRule, Set.indicator_of_mem]
      · rfl
      · exact e.2 h
    rw [h7]
    exact canonicalPublic_q_iff.1.2 h.le

/-- The assumptions of `claim_4_3_second_best` hold for two agents with types uniform on `[0, 1]`
and the cost `1`. -/
theorem claim_4_3_second_best_instance :
    ∑ i, (BayesianExamples.twoUniform i).lo < 1 ∧ 1 < ∑ i, (BayesianExamples.twoUniform i).hi ∧
      IsScore (fun i => (BayesianExamples.twoUniform i).lo)
        (fun i => (BayesianExamples.twoUniform i).hi)
        fun i => (BayesianExamples.twoUniform i).virtualValue := by
  have h0 : ∀ i, (BayesianExamples.twoUniform i).lo = 0 := fun _ => rfl
  have h1 : ∀ i, (BayesianExamples.twoUniform i).hi = 1 := fun _ => rfl
  refine ⟨?_, ?_, uniform_isScore⟩
  · simp only [h0]; norm_num
  · simp only [h1]; norm_num

end Borgers.DominantExamples
