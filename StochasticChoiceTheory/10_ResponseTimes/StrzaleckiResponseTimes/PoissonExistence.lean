/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.PoissonRace

/-!
# Processes with Poisson marginals exist

Example 9.14 of Strzalecki, *Stochastic Choice Theory* (p. 132) and footnote 17 are stated for
independent counting processes with nondecreasing right-continuous paths and Poisson marginal laws.
This module shows that such processes exist for all positive intensities, so that the hypotheses of
`poissonRace` and `example_9_14` can be satisfied. The process is built from one uniform random
number `u` for each option: its value at time `t` is the `u`-quantile of the Poisson law with mean
`w t`. (Independent increments are not needed for the race, and are not claimed.)
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The probability that a Poisson variable with mean `r` is at most `k`. -/
noncomputable def poissonCdf (r : ℝ≥0) (k : ℕ) : ℝ := (poissonMeasure r).real (Set.Iic k)

theorem poissonCdf_eq (r : ℝ≥0) (k : ℕ) : poissonCdf r k = erlangSurvival k 1 r := by
  have h := poisson_survival (P := poissonMeasure r) (N := id) measurable_id r Measure.map_id k
  have h1 : {j : ℕ | id j < k + 1} = Set.Iic k := by
    ext j
    exact Nat.lt_succ_iff
  rw [h1] at h
  rw [poissonCdf, Measure.real, h, erlangSurvival, one_mul, max_eq_left r.coe_nonneg,
    ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.exp_pos _).le (erlangSum_pos k r.coe_nonneg).le

theorem poissonCdf_antitone (k : ℕ) : Antitone fun r => poissonCdf r k := by
  intro r r' h
  have h1 := measure_mono (μ := gammaMeasure ((k : ℝ) + 1) 1)
    (Set.Ioi_subset_Ioi (NNReal.coe_le_coe.2 h))
  rw [gammaMeasure_Ioi k one_pos, gammaMeasure_Ioi k one_pos,
    ENNReal.ofReal_le_ofReal_iff (erlangSurvival_pos k zero_le_one _).le] at h1
  change poissonCdf r' k ≤ poissonCdf r k
  rw [poissonCdf_eq, poissonCdf_eq]
  exact h1

theorem continuous_poissonCdf (k : ℕ) : Continuous fun r => poissonCdf r k := by
  have h := continuous_erlangSum k
  simp only [poissonCdf_eq]
  unfold erlangSurvival
  fun_prop

/-- The quantile path: the least `k` with `u < P(Poisson (w t) ≤ k)`. -/
noncomputable def quantilePath (w : ℝ≥0) (u : ℝ) (t : ℝ≥0) : ℕ :=
  sInf {k | u < poissonCdf (w * t) k}

theorem exists_lt_poissonCdf {u : ℝ} (hu : u < 1) (r : ℝ≥0) : ∃ k, u < poissonCdf r k := by
  have h := tendsto_measure_Iic_atTop (poissonMeasure r)
  rw [measure_univ] at h
  have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at h1
  exact (h1.eventually (lt_mem_nhds hu)).exists

theorem quantilePath_le_iff {u : ℝ} (hu : u < 1) (w t : ℝ≥0) (k : ℕ) :
    quantilePath w u t ≤ k ↔ u < poissonCdf (w * t) k := by
  have h := exists_lt_poissonCdf hu (w * t)
  refine ⟨fun h1 => ?_, fun h1 => Nat.sInf_le h1⟩
  have h2 : u < poissonCdf (w * t) (quantilePath w u t) := Nat.sInf_mem h
  exact h2.trans_le (measureReal_mono (Set.Iic_subset_Iic.2 h1))

theorem quantilePath_of_ge {u : ℝ} (hu : 1 ≤ u) (w t : ℝ≥0) : quantilePath w u t = 0 := by
  have : {k | u < poissonCdf (w * t) k} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun k hk => ?_
    have h1 : poissonCdf (w * t) k ≤ 1 := measureReal_le_one
    exact absurd (hu.trans_lt hk) (not_lt.2 h1)
  rw [quantilePath, this, Nat.sInf_empty]

theorem quantilePath_mono (w : ℝ≥0) (u : ℝ) : Monotone (quantilePath w u) := by
  intro s t hst
  rcases lt_or_ge u 1 with hu | hu
  · rw [quantilePath_le_iff hu]
    exact ((quantilePath_le_iff hu w t _).1 le_rfl).trans_le
      (poissonCdf_antitone _ (mul_le_mul_right hst w))
  · rw [quantilePath_of_ge hu, quantilePath_of_ge hu]

theorem quantilePath_rightContinuous (w : ℝ≥0) (u : ℝ) (t : ℝ≥0) :
    ContinuousWithinAt (quantilePath w u) (Set.Ici t) t := by
  rcases lt_or_ge u 1 with hu | hu
  · have h1 := (quantilePath_le_iff hu w t _).1 le_rfl
    have h2 : Continuous fun s : ℝ≥0 => poissonCdf (w * s) (quantilePath w u t) :=
      (continuous_poissonCdf _).comp (continuous_const.mul continuous_id)
    have h3 : ∀ᶠ s in 𝓝[≥] t, quantilePath w u t = quantilePath w u s := by
      filter_upwards [(h2.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h1),
        self_mem_nhdsWithin] with s hs hts
      exact le_antisymm (quantilePath_mono w u hts) ((quantilePath_le_iff hu w s _).2 hs)
    exact tendsto_const_nhds.congr' h3
  · have : quantilePath w u = fun _ => 0 := funext fun s => quantilePath_of_ge hu w s
    rw [this]
    exact continuousWithinAt_const

theorem measurable_quantilePath (w t : ℝ≥0) : Measurable fun u => quantilePath w u t := by
  refine measurable_of_Iic fun k => ?_
  have : (fun u => quantilePath w u t) ⁻¹' Set.Iic k =
      Set.Iio (poissonCdf (w * t) k) ∪ Set.Ici 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Ici]
    rcases lt_or_ge u 1 with hu | hu
    · rw [quantilePath_le_iff hu]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.2 hu)⟩
    · rw [quantilePath_of_ge hu]
      exact ⟨fun _ => Or.inr hu, fun _ => Nat.zero_le _⟩
  rw [this]
  exact measurableSet_Iio.union measurableSet_Ici

/-- The uniform law on the unit interval. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

theorem isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw := by
  constructor
  rw [unitLaw, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- The value of the quantile path at time `t` has the Poisson law with mean `w t`. -/
theorem quantilePath_law (w t : ℝ≥0) :
    unitLaw.map (fun u => quantilePath w u t) = poissonMeasure (w * t) := by
  have := isProbabilityMeasure_unitLaw
  refine Measure.ext_of_Iic _ _ fun k => ?_
  rw [Measure.map_apply (measurable_quantilePath w t) measurableSet_Iic, unitLaw,
    Measure.restrict_apply ((measurable_quantilePath w t) measurableSet_Iic)]
  have h1 : (fun u => quantilePath w u t) ⁻¹' Set.Iic k ∩ Set.Ico 0 1 =
      Set.Ico 0 (poissonCdf (w * t) k) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ico]
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨h3, (quantilePath_le_iff h4 w t k).1 h2⟩
    · rintro ⟨h2, h3⟩
      have h4 : u < 1 := h3.trans_le measureReal_le_one
      exact ⟨(quantilePath_le_iff h4 w t k).2 h3, h2, h4⟩
  rw [h1, Real.volume_Ico, sub_zero, poissonCdf, ofReal_measureReal]

/-- **Independent processes with Poisson marginals exist**, for all positive intensities. All
hypotheses of `poissonRace` and of `example_9_14` hold for them, and there is a measurable choice of
the option whose process first reaches a given value. -/
theorem exists_poissonProcesses {A : Type*} [Finite A] [Nonempty A] [MeasurableSpace A]
    (w : A → ℝ≥0) (hw : ∀ x, 0 < w x) (n : ℕ) :
    ∃ (P : Measure (A → ℝ)) (N : A → ℝ≥0 → (A → ℝ) → ℕ) (χ : (A → ℝ) → A),
      IsProbabilityMeasure P ∧ (∀ x t, Measurable (N x t)) ∧
      (∀ x ω, Monotone fun t => N x t ω) ∧
      (∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) ∧
      (∀ x t, P.map (N x t) = poissonMeasure (w x * t)) ∧
      iIndepFun (fun x ω t => N x t ω) P ∧ Measurable χ ∧
      IsRaceChoice (fun x => poissonHitTime (N x) (n + 1)) χ := by
  have := Fintype.ofFinite A
  have hU := isProbabilityMeasure_unitLaw
  set P : Measure (A → ℝ) := Measure.pi fun _ => unitLaw with hP
  set N : A → ℝ≥0 → (A → ℝ) → ℕ := fun x t ω => quantilePath (w x) (ω x) t with hNdef
  have hN : ∀ x t, Measurable (N x t) := fun x t =>
    (measurable_quantilePath (w x) t).comp (measurable_pi_apply x)
  have hmono : ∀ x ω, Monotone fun t => N x t ω := fun x ω => quantilePath_mono (w x) (ω x)
  have hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t := fun x ω =>
    quantilePath_rightContinuous (w x) (ω x)
  have hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t) := by
    intro x t
    have h1 := (measurePreserving_eval (fun _ : A => unitLaw) x).map_eq
    have h2 : N x t = (fun u => quantilePath (w x) u t) ∘ Function.eval x := rfl
    rw [h2, ← Measure.map_map (measurable_quantilePath (w x) t) (measurable_pi_apply x)]
    change Measure.map _ (Measure.map (Function.eval x) (Measure.pi fun _ => unitLaw)) = _
    rw [h1, quantilePath_law]
  have hind : iIndepFun (fun x ω t => N x t ω) P :=
    iIndepFun_pi (X := fun x u t => quantilePath (w x) u t) fun x =>
      (measurable_pi_iff.2 fun t => measurable_quantilePath (w x) t).aemeasurable
  obtain ⟨χ, h1, h2⟩ := exists_raceChoice (hitTime_law hN hmono hrc hw hlaw hind n).1
  exact ⟨P, N, χ, inferInstance, hN, hmono, hrc, hlaw, hind, h1, h2⟩

end Strzalecki.ResponseTimes
