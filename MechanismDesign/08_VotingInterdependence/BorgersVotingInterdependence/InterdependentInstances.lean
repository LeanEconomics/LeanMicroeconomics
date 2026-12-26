/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.InterdependentPrimitives
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Instances of the impossibility result

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-160), with two
alternatives, uniformly distributed signals and explicit weights.

* `interdependentUniform_prior`: the uniform distribution on the cube satisfies the assumptions on
  the signals.
* `proposition_9_1_instance_two`: two agents. All assumptions of `proposition_9_1_positive` and of
  `proposition_9_1_local` hold, and a first best rule exists.
* `proposition_9_1_instance_three`: three agents. The first condition of Proposition 9.1, for all
  first best rules, all agents and all signals of the closed cube, holds as printed, and the second
  one as well.

If each signal has the weight 4 in the welfare function, the interim probability of the first
alternative is a function of the difference `x 0 - x 1` of the signals of an agent, and its
derivative is the probability of an interval (`interdependent_uniform_interim`).
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

/-- The uniform distribution on the cube `[0, 1]^A`. -/
noncomputable def interdependentUniform (A : Type*) [Fintype A] : Measure (A → ℝ) :=
  volume.restrict (interdependentCube A)

theorem interdependentUniform_eq_pi (A : Type*) [Fintype A] :
    interdependentUniform A = Measure.pi fun _ : A => volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [interdependentUniform, interdependentCube_eq_pi, volume_pi, Measure.restrict_pi_pi]

theorem interdependentUniform_prob (A : Type*) [Fintype A] :
    IsProbabilityMeasure (interdependentUniform A) := by
  refine ⟨?_⟩
  rw [interdependentUniform_eq_pi, Measure.pi_univ]
  simp

/-- The assumptions on the signals are satisfied by the uniform distribution. -/
theorem interdependentUniform_prior (I A : Type*) [Fintype A] :
    IsInterdependentPrior fun _ : I => interdependentUniform A := by
  refine ⟨fun _ => interdependentUniform_prob A,
    fun _ => ⟨fun _ => 1, measurable_const, fun _ _ => one_pos, ?_⟩⟩
  · rw [show (fun _ : A → ℝ => (1 : ENNReal)) = 1 from rfl, withDensity_one]
    rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The part of the welfare difference between the two alternatives which comes from agents other
than `i`, without the first signal of agent `j`. -/
def interdependentGap (i j : I) (θ : I → Fin 2 → ℝ) : ℝ :=
  ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) - θ j 0

theorem interdependentGap_continuous (i j : I) : Continuous (interdependentGap i j) := by
  unfold interdependentGap
  fun_prop

theorem interdependentGap_update {i j : I} (hij : j ≠ i) (θ : I → Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    interdependentGap i j (update θ j y) =
      ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1) - y 1 := by
  unfold interdependentGap
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩), update_self]
  have : ∑ m ∈ (Finset.univ.erase i).erase j, (update θ j y m 0 - update θ j y m 1) =
      ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1) :=
    Finset.sum_congr rfl fun m hm => by rw [update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [this]
  ring

/-- The gap has no atoms. -/
theorem interdependentGap_ae_ne {i j : I} (hij : j ≠ i) (c : ℝ) :
    ∀ᵐ θ ∂Measure.pi fun _ : I => interdependentUniform (Fin 2), interdependentGap i j θ ≠ c := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have h : Measure.pi (fun _ : I => interdependentUniform (Fin 2))
      {θ | interdependentGap i j θ = c} = 0 := by
    refine interdependent_pi_null _ (measurableSet_eq_fun
      (interdependentGap_continuous i j).measurable measurable_const) j fun θ => hμ.null j ?_
    refine measure_mono_null ?_ (interdependent_hyperplane_null (A := Fin 2) (u := 0) (v := 1)
      (C := c - ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1)) (a := 0) (k := 1)
      (by decide) (Or.inr one_ne_zero))
    intro y hy
    simp only [Set.mem_ofPred_eq, interdependentGap_update hij] at hy ⊢
    linarith
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- The probability that the first alternative has the higher welfare, if the own signals of agent
`i` differ by `r`: one of the other signals has been integrated out. -/
noncomputable def interdependentGapProb (i j : I) (r : ℝ) : ℝ :=
  ∫ θ, max 0 (min 1 (1 + r + interdependentGap i j θ))
    ∂Measure.pi fun _ : I => interdependentUniform (Fin 2)

theorem interdependentGapProb_eq {i j : I} (hij : j ≠ i) (r : ℝ) :
    (Measure.pi fun _ : I => interdependentUniform (Fin 2)).real
      {θ | 0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)} = interdependentGapProb i j r := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have hcont : Continuous fun θ : I → Fin 2 → ℝ =>
      r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := by fun_prop
  have hN : MeasurableSet {θ : I → Fin 2 → ℝ |
      0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)} :=
    measurableSet_lt measurable_const hcont.measurable
  have hF : Measurable fun θ : I → Fin 2 → ℝ =>
      ENNReal.ofReal (max 0 (min 1 (1 + r + interdependentGap i j θ))) := by
    have := (interdependentGap_continuous i j).measurable
    fun_prop
  have hI : Measurable ({θ : I → Fin 2 → ℝ |
      0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}.indicator fun _ => (1 : ENNReal)) :=
    measurable_const.indicator hN
  have key := lintegral_eq_of_lmarginal_eq
    (μ := fun _ : I => interdependentUniform (Fin 2)) {j} hI hF (by
      rw [lmarginal_singleton, lmarginal_singleton]
      funext θ
      rw [interdependentUniform_eq_pi]
      let c : ℝ := ∑ m ∈ (Finset.univ.erase i).erase j, (θ m 0 - θ m 1)
      have e1 : ∀ y : Fin 2 → ℝ,
          r + ∑ m ∈ Finset.univ.erase i, (update θ j y m 0 - update θ j y m 1) =
            r + c + y 0 - y 1 := by
        intro y
        have := interdependentGap_update hij θ y
        unfold interdependentGap at this
        rw [update_self] at this
        linarith
      have e2 : ∀ y : Fin 2 → ℝ, 1 + r + interdependentGap i j (update θ j y) =
          1 + r + c - y 1 := by
        intro y
        rw [interdependentGap_update hij]
        ring
      have hI' : Measurable fun y : Fin 2 → ℝ => {θ : I → Fin 2 → ℝ |
          0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}.indicator
            (fun _ => (1 : ENNReal)) (update θ j y) := hI.comp (measurable_update θ)
      have hF' : Measurable fun y : Fin 2 → ℝ =>
          ENNReal.ofReal (max 0 (min 1 (1 + r + interdependentGap i j (update θ j y)))) :=
        hF.comp (measurable_update θ)
      refine lintegral_eq_of_lmarginal_eq
        (μ := fun _ : Fin 2 => volume.restrict (Set.Icc (0 : ℝ) 1)) {0} hI' hF' ?_
      rw [lmarginal_singleton, lmarginal_singleton]
      funext y
      have e3 : ∀ s : ℝ, {θ : I → Fin 2 → ℝ |
          0 < r + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}.indicator
            (fun _ => (1 : ENNReal)) (update θ j (update y 0 s)) =
          (Set.Ioi (y 1 - r - c)).indicator (fun _ => 1) s := by
        intro s
        have h1 : update y 0 s 0 = s := update_self _ _ _
        have h2 : update y 0 s 1 = y 1 := update_of_ne (by decide) _ _
        by_cases hs : y 1 - r - c < s
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioi (y 1 - r - c) from hs),
            Set.indicator_of_mem]
          rw [Set.mem_ofPred_eq, e1, h1, h2]
          linarith
        · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (y 1 - r - c) from hs),
            Set.indicator_of_notMem]
          rw [Set.mem_ofPred_eq, e1, h1, h2]
          linarith
      have e4 : ∀ s : ℝ,
          ENNReal.ofReal (max 0 (min 1 (1 + r + interdependentGap i j
            (update θ j (update y 0 s))))) = ENNReal.ofReal (max 0 (min 1 (1 + r + c - y 1))) := by
        intro s
        rw [e2, update_of_ne (by decide)]
      simp only [e3, e4]
      rw [lintegral_indicator_const measurableSet_Ioi, one_mul, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
        Measure.restrict_apply measurableSet_Ioi]
      have e5 : 1 + r + c - y 1 = 1 - (y 1 - r - c) := by ring
      rw [e5]
      generalize y 1 - r - c = d
      rcases le_or_gt 0 d with hd | hd
      · have : Set.Ioi d ∩ Set.Icc 0 1 = Set.Ioc d 1 := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hd.trans h.1.le, h.2⟩⟩
        rw [this, Real.volume_Ioc, min_eq_right (by linarith)]
        rcases le_total 0 (1 - d) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · have : Set.Ioi d ∩ Set.Icc 0 1 = Set.Icc 0 1 :=
          Set.inter_eq_right.2 fun s hs => hd.trans_le hs.1
        rw [this, Real.volume_Icc, min_eq_left (by linarith), max_eq_right zero_le_one, sub_zero])
  rw [lintegral_indicator_const hN, one_mul] at key
  rw [measureReal_def, key, interdependentGapProb, integral_eq_lintegral_of_nonneg_ae
    (f := fun θ => max 0 (min 1 (1 + r + interdependentGap i j θ)))
    (Filter.Eventually.of_forall fun θ => le_max_left _ _)]
  have := (interdependentGap_continuous i j).measurable
  exact Measurable.aestronglyMeasurable (by fun_prop)

/-- If some interior profile has a gap in the interval `(-1 - r, -r)`, the probability
`interdependentGapProb` has a positive derivative at `r`. -/
theorem interdependentGapProb_hasDerivAt {i j : I} (hij : j ≠ i) {r : ℝ} {ω : I → Fin 2 → ℝ}
    (hω : ∀ m k, ω m k ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : interdependentGap i j ω ∈ Set.Ioo (-1 - r) (-r)) :
    ∃ g, 0 < g ∧ HasDerivAt (interdependentGapProb i j) g r := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  let P := Measure.pi fun _ : I => interdependentUniform (Fin 2)
  let S : Set (I → Fin 2 → ℝ) := interdependentGap i j ⁻¹' Set.Ioo (-1 - r) (-r)
  have hS : IsOpen S := isOpen_Ioo.preimage (interdependentGap_continuous i j)
  have hgm := (interdependentGap_continuous i j).measurable
  have hbd : ∀ z : ℝ, |max 0 (min 1 z)| ≤ 1 := fun z => by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hint : ∀ r', Integrable (fun θ => max 0 (min 1 (1 + r' + interdependentGap i j θ))) P :=
    fun r' => Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun θ => hbd _)
  have hder := hasDerivAt_integral_of_dominated_loc_of_lip (μ := P) (𝕜 := ℝ) (x₀ := r)
    (F := fun r' θ => max 0 (min 1 (1 + r' + interdependentGap i j θ)))
    (F' := S.indicator fun _ => (1 : ℝ)) (bound := fun _ => 1) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun r' => (hint r').aestronglyMeasurable) (hint r)
    (measurable_const.indicator hS.measurableSet).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      have h1 : |max 0 (min 1 (1 + x + interdependentGap i j θ)) -
          max 0 (min 1 (1 + y + interdependentGap i j θ))| ≤ |x - y| := by
        refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero]
        refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
        rw [sub_self, abs_zero]
        refine max_le (abs_nonneg _) (le_of_eq ?_)
        congr 1
        ring
      simpa [Real.dist_eq] using h1)
    (integrable_const _) (by
      filter_upwards [interdependentGap_ae_ne hij (-1 - r), interdependentGap_ae_ne hij (-r)]
        with θ h1 h2
      have hline : HasDerivAt (fun r' : ℝ => 1 + r' + interdependentGap i j θ) 1 r := by
        simpa using ((hasDerivAt_id r).const_add 1).add_const (interdependentGap i j θ)
      have hc : ContinuousAt (fun r' : ℝ => 1 + r' + interdependentGap i j θ) r :=
        hline.continuousAt
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · rw [Set.indicator_of_notMem fun h : θ ∈ S => absurd h.1 h1.asymm]
        refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hc.eventually (gt_mem_nhds
          (show 1 + r + interdependentGap i j θ < 0 by linarith))] with r' hr'
        exact max_eq_left ((min_le_right _ _).trans hr'.le)
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · rw [Set.indicator_of_mem (show θ ∈ S from ⟨h1, h2⟩)]
        refine hline.congr_of_eventuallyEq ?_
        filter_upwards [hc.eventually (gt_mem_nhds
          (show 1 + r + interdependentGap i j θ < 1 by linarith)), hc.eventually (lt_mem_nhds
          (show 0 < 1 + r + interdependentGap i j θ by linarith))] with r' hr' hr''
        rw [min_eq_right hr'.le, max_eq_right hr''.le]
      · rw [Set.indicator_of_notMem fun h : θ ∈ S => absurd h.2 h2.asymm]
        refine (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hc.eventually (lt_mem_nhds
          (show 1 < 1 + r + interdependentGap i j θ by linarith))] with r' hr'
        rw [min_eq_left hr'.le, max_eq_right zero_le_one])
  refine ⟨_, ?_, hder.2⟩
  rw [integral_indicator_const _ hS.measurableSet, smul_eq_mul, mul_one]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  obtain ⟨U, hU, hUS⟩ := isOpen_pi_iff'.1 hS ω hgap
  refine (lt_of_lt_of_le ?_ (measure_mono hUS)).ne'
  change 0 < Measure.pi _ _
  rw [Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun m _ =>
    (hμ.pos m (hU m).1 (hU m).2 (hω m)).ne')

/-- The interim probabilities of every first best rule if every signal has the weight 4 in the
welfare function and the signals are uniformly distributed. -/
theorem interdependent_uniform_interim {α : I → Fin 2 → I → ℝ}
    (hs : ∀ j k, interdependentWeight α j k = 4) {q : (I → Fin 2 → ℝ) → Fin 2 → ℝ}
    (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q) {i j : I} (hij : j ≠ i)
    {x : Fin 2 → ℝ} (hx : x ∈ interdependentCube (Fin 2)) :
    interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i x 0 =
        interdependentGapProb i j (x 0 - x 1) ∧
      interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i x 1 =
        1 - interdependentGapProb i j (x 0 - x 1) := by
  have hμ := interdependentUniform_prior I (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have h0 : interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i x 0 =
      interdependentGapProb i j (x 0 - x 1) := by
    let N : Set (I → Fin 2 → ℝ) :=
      {θ | 0 < x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)}
    have hN : MeasurableSet N := by
      have hc : Continuous fun θ : I → Fin 2 → ℝ =>
        x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := by fun_prop
      exact measurableSet_lt measurable_const hc.measurable
    have hW : ∀ θ : I → Fin 2 → ℝ, interdependentWelfare α 0 (update θ i x) -
        interdependentWelfare α 1 (update θ i x) =
          4 * (x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1)) := by
      intro θ
      rw [interdependentWelfare_eq, interdependentWelfare_eq, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, hs, hs, mul_add,
        Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [update_of_ne (Finset.ne_of_mem_erase hm), hs, hs]
        ring
    rw [← interdependentGapProb_eq hij, ← integral_indicator_one hN]
    refine integral_congr_ae ?_
    filter_upwards [interdependentProfile_ae hμ.ae_mem, interdependent_tie_null (α := α) hμ hij
      (show (0 : Fin 2) ≠ 1 by decide) (Or.inl (by rw [hs]; norm_num)) x] with θ hθ hne
    have hθ' := interdependentProfile_update hθ i hx
    have hsum := hq.sum_one _ hθ'
    rw [Fin.sum_univ_two] at hsum
    have h1 := hq.nonneg _ hθ' 0
    have h2 := hq.nonneg _ hθ' 1
    by_cases hmem : θ ∈ N
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hmem' : 0 < x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := hmem
      have h3 : q (update θ i x) 1 = 0 := by
        by_contra h
        have h4 := hf _ hθ' 1 (lt_of_le_of_ne h2 (Ne.symm h)) 0
        linarith [hW θ]
      linarith
    · rw [Set.indicator_of_notMem hmem]
      have hmem' : ¬ 0 < x 0 - x 1 + ∑ m ∈ Finset.univ.erase i, (θ m 0 - θ m 1) := hmem
      by_contra h
      have h4 := hf _ hθ' 0 (lt_of_le_of_ne h1 (Ne.symm h)) 1
      exact hne (by linarith [hW θ])
  refine ⟨h0, ?_⟩
  rw [← h0, eq_sub_iff_add_eq]
  unfold interdependentProb
  rw [← integral_add (interdependentProb_integrable hμ.ae_mem hq i hx 1)
    (interdependentProb_integrable hμ.ae_mem hq i hx 0)]
  rw [integral_congr_ae (g := fun _ => (1 : ℝ))]
  · simp
  · filter_upwards [interdependentProfile_ae hμ.ae_mem] with θ hθ
    have hsum := hq.sum_one _ (interdependentProfile_update hθ i hx)
    rw [Fin.sum_univ_two] at hsum
    linarith

/-- The derivatives of the interim probabilities, on the closed cube. -/
theorem interdependent_uniform_fderiv {α : I → Fin 2 → I → ℝ}
    (hs : ∀ j k, interdependentWeight α j k = 4) {q : (I → Fin 2 → ℝ) → Fin 2 → ℝ}
    (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q) {i j : I} (hij : j ≠ i)
    {x : Fin 2 → ℝ} (hx : x ∈ interdependentCube (Fin 2)) {ω : I → Fin 2 → ℝ}
    (hω : ∀ m k, ω m k ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : interdependentGap i j ω ∈ Set.Ioo (-1 - (x 0 - x 1)) (-(x 0 - x 1))) (a : Fin 2) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, (∀ b, L (Pi.single b 1) ≠ 0) ∧ HasFDerivWithinAt
      (fun y => interdependentProb (fun _ : I => interdependentUniform (Fin 2)) q i y a) L
        (interdependentCube (Fin 2)) x := by
  obtain ⟨g, hg, hd⟩ := interdependentGapProb_hasDerivAt hij hω hgap
  let D : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj 1
  have hD : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 - y 1) D x := D.hasFDerivAt
  have h0 := hd.comp_hasFDerivAt x hD
  have hb : ∀ b, (g • D) (Pi.single b 1) ≠ 0 := by
    intro b
    fin_cases b <;> simp [D, hg.ne']
  fin_cases a
  · exact ⟨g • D, hb, h0.hasFDerivWithinAt.congr
      (fun y hy => (interdependent_uniform_interim hs hq hf hij hy).1)
      (interdependent_uniform_interim hs hq hf hij hx).1⟩
  · refine ⟨-(g • D), fun b => by simpa using hb b, ?_⟩
    exact (h0.const_sub 1).hasFDerivWithinAt.congr
      (fun y hy => (interdependent_uniform_interim hs hq hf hij hy).2)
      (interdependent_uniform_interim hs hq hf hij hx).2

/-- Weights for two agents and two alternatives: the signal of agent 1 about the first alternative
has the weights `3, 1`, the one about the second alternative `1, 3`; all weights of the signals of
agent 2 are `2`. -/
def interdependentWeightsTwo : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![3, 1], ![1, 3]], ![![2, 2], ![2, 2]]]

/-- **An instance of the impossibility result with two agents** (Börgers, pp. 158-160): uniformly
distributed signals and the weights `interdependentWeightsTwo`. First best rules exist, the interim
probability of agent 1 is differentiable at the type `(1/2, 1/2)` with partial derivatives that are
not zero, and no first best mechanism is Bayesian incentive-compatible. -/
theorem proposition_9_1_instance_two :
    IsInterdependentPrior (fun _ : Fin 2 => interdependentUniform (Fin 2)) ∧
    (∃ q, IsInterdependentRule q ∧ IsInterdependentFirstBest interdependentWeightsTwo q) ∧
    ∀ q, IsInterdependentRule q → IsInterdependentFirstBest interdependentWeightsTwo q →
      (∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, (∀ b, L (Pi.single b 1) ≠ 0) ∧ HasFDerivWithinAt
        (fun y => interdependentProb (fun _ : Fin 2 => interdependentUniform (Fin 2)) q 0 y 0) L
          (interdependentCube (Fin 2)) (fun _ => 1 / 2)) ∧
      ∀ t, IsInterdependentTransfer (fun _ : Fin 2 => interdependentUniform (Fin 2)) t →
        ¬ IsInterdependentBIC (fun _ : Fin 2 => interdependentUniform (Fin 2))
          interdependentWeightsTwo q t := by
  have hμ := interdependentUniform_prior (Fin 2) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have hs : ∀ j k, interdependentWeight interdependentWeightsTwo j k = 4 := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      norm_num [interdependentWeight, interdependentWeightsTwo, Fin.sum_univ_two]
  refine ⟨hμ, ?_, fun q hq hf => ⟨?_, fun t ht => ?_⟩⟩
  · obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest interdependentWeightsTwo
    exact ⟨q, hq, hf⟩
  · have e : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    refine interdependent_uniform_fderiv hs hq hf (j := 1) (by decide)
      (fun _ => ⟨by norm_num, by norm_num⟩) (ω := fun _ _ => 1 / 2)
      (fun _ _ => ⟨by norm_num, by norm_num⟩) ?_ 0
    simp only [interdependentGap, e, Finset.sum_singleton]
    norm_num
  · refine proposition_9_1_positive hμ (fun j k => ?_) (i := 0) (a := 0) (b := 1) ?_ hq hf ht
    · have := hs j k
      unfold interdependentWeight at this
      rw [this]
      norm_num
    · have h0 := hs 0 0
      have h1 := hs 0 1
      unfold interdependentWeight at h0 h1
      rw [h0, h1]
      norm_num [interdependentWeightsTwo]

/-- Weights for three agents and two alternatives: the signal of agent 1 about the first alternative
has the weights `2, 1, 1`, all other signals have the weights `1, 2, 1`. -/
def interdependentWeightsThree (j : Fin 3) (k : Fin 2) : Fin 3 → ℝ :=
  if j = 0 ∧ k = 0 then ![2, 1, 1] else ![1, 2, 1]

/-- **An instance of Proposition 9.1 as printed** (Börgers, pp. 159-160): three agents, two
alternatives, uniformly distributed signals and the weights `interdependentWeightsThree`. All
weights are different from zero, the interim probabilities of every first best rule are
differentiable with partial derivatives that are never zero, for every agent and every signal in the
closed cube, and the relative weights of agent 1 differ from those of the welfare function.
Therefore no first best mechanism is Bayesian incentive-compatible. -/
theorem proposition_9_1_instance_three :
    (∀ j k i, interdependentWeightsThree j k i ≠ 0) ∧
    (∃ q, IsInterdependentRule q ∧ IsInterdependentFirstBest interdependentWeightsThree q) ∧
    (∀ q, IsInterdependentRule q → IsInterdependentFirstBest interdependentWeightsThree q →
      ∀ (i : Fin 3) (a : Fin 2), DifferentiableOn ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) ∧
        ∀ b, ∀ x ∈ interdependentCube (Fin 2), fderivWithin ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) x (Pi.single b 1) ≠ 0) ∧
    (∃ (i : Fin 3) (a b : Fin 2),
      interdependentWeightsThree i a i / interdependentWeightsThree i b i ≠
        (∑ j, interdependentWeightsThree i a j) / ∑ j, interdependentWeightsThree i b j) ∧
    ∀ q t, IsInterdependentRule q → IsInterdependentFirstBest interdependentWeightsThree q →
      IsInterdependentTransfer (fun _ : Fin 3 => interdependentUniform (Fin 2)) t →
        ¬ IsInterdependentBIC (fun _ : Fin 3 => interdependentUniform (Fin 2))
          interdependentWeightsThree q t := by
  have hμ := interdependentUniform_prior (Fin 3) (Fin 2)
  have := interdependentUniform_prob (Fin 2)
  have hα : ∀ j k i, interdependentWeightsThree j k i ≠ 0 := by
    intro j k i
    unfold interdependentWeightsThree
    split_ifs <;> fin_cases i <;> norm_num
  have hs : ∀ j k, interdependentWeight interdependentWeightsThree j k = 4 := by
    intro j k
    unfold interdependentWeight interdependentWeightsThree
    split_ifs <;> norm_num [Fin.sum_univ_three]
  have hreg : ∀ q, IsInterdependentRule q →
      IsInterdependentFirstBest interdependentWeightsThree q →
      ∀ (i : Fin 3) (a : Fin 2), DifferentiableOn ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) ∧
        ∀ b, ∀ x ∈ interdependentCube (Fin 2), fderivWithin ℝ (fun x =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i x a)
            (interdependentCube (Fin 2)) x (Pi.single b 1) ≠ 0 := by
    intro q hq hf i a
    have key : ∀ x ∈ interdependentCube (Fin 2), ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ,
        (∀ b, L (Pi.single b 1) ≠ 0) ∧ HasFDerivWithinAt (fun y =>
          interdependentProb (fun _ : Fin 3 => interdependentUniform (Fin 2)) q i y a) L
            (interdependentCube (Fin 2)) x := by
      intro x hx
      have h0 := hx 0
      have h1 := hx 1
      have hj : i + 1 ≠ i := by fin_cases i <;> decide
      have hl : i + 2 ≠ i := by fin_cases i <;> decide
      have hjl : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      have e : Finset.univ.erase i = {i + 1, i + 2} := by fin_cases i <;> decide
      let z : ℝ := -(x 0 - x 1) - 1 / 2
      have hz1 : -3 / 2 ≤ z := by
        change -3 / 2 ≤ -(x 0 - x 1) - 1 / 2
        linarith [h0.2, h1.1]
      have hz2 : z ≤ 1 / 2 := by
        change -(x 0 - x 1) - 1 / 2 ≤ 1 / 2
        linarith [h0.1, h1.2]
      refine interdependent_uniform_fderiv hs hq hf (j := i + 1) hj hx
        (ω := fun _ k => if k = 0 then 2 / 3 + z / 3 else 1 / 3 - z / 3) ?_ ?_ a
      · intro _ k
        split_ifs <;> constructor <;> linarith
      · have hg : interdependentGap i (i + 1) (fun _ k => if k = 0 then 2 / 3 + z / 3
            else 1 / 3 - z / 3) = z := by
          rw [interdependentGap, e, Finset.sum_pair hjl]
          simp only [↓reduceIte, one_ne_zero]
          ring
        rw [hg]
        constructor
        · change _ < -(x 0 - x 1) - 1 / 2
          linarith
        · change -(x 0 - x 1) - 1 / 2 < _
          linarith
    have huniq : UniqueDiffOn ℝ (interdependentCube (Fin 2)) := by
      rw [interdependentCube_eq_pi]
      exact UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Icc_zero_one
    refine ⟨fun x hx => ?_, fun b x hx => ?_⟩
    · obtain ⟨L, -, hL⟩ := key x hx
      exact hL.differentiableWithinAt
    · obtain ⟨L, hLb, hL⟩ := key x hx
      rw [hL.fderivWithin (huniq x hx)]
      exact hLb b
  have hw : ∃ (i : Fin 3) (a b : Fin 2),
      interdependentWeightsThree i a i / interdependentWeightsThree i b i ≠
        (∑ j, interdependentWeightsThree i a j) / ∑ j, interdependentWeightsThree i b j := by
    refine ⟨0, 0, 1, ?_⟩
    have h0 := hs 0 0
    have h1 := hs 0 1
    unfold interdependentWeight at h0 h1
    rw [h0, h1]
    norm_num [interdependentWeightsThree]
  refine ⟨hα, ?_, hreg, hw, fun q t hq hf ht =>
    proposition_9_1 hμ.ae_mem hα hreg hw hq hf ht⟩
  obtain ⟨q, hq, hf, -⟩ := exists_interdependentFirstBest interdependentWeightsThree
  exact ⟨q, hq, hf⟩

end Borgers.VotingInterdependence
