/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.TimeDependentDDM

/-!
# The time-dependent model: the boundary must be continuous and must be reached

Strzalecki, *Stochastic Choice Theory*, Definition 9.8 and Theorem 9.9 (pp. 128-129), are stated
for an arbitrary boundary `b : T → ℝ₊`. Two examples show what goes wrong.

* `theorem_9_9_printed_false`: the boundary is a large constant `K` before time 1 and zero from
  time 1 on. Many paths are then stopped at time 1 at a value that is neither `b` nor `-b`. If the
  agent chooses by the sign of the signal, as in the book, the printed formula gives
  `ρ_1(ℓ) = 1/2`, but with a positive drift `ℓ` is chosen more often than `r`. So the formula
  needs a boundary without jumps down.
* `theorem_9_9_undefined_choice`: with a jump down the definition does not determine the choice.
* `definition_9_8_no_distribution`: for the boundary `b t = 1 + t` and drift zero the boundary is
  not reached with positive probability, and there is no `ρ ∼ DDM⁺(0, 1, b)`.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The boundary that is `K` before time 1 and zero afterwards. -/
noncomputable def jumpBoundary (K : ℝ) (t : ℝ≥0) : ℝ := if t < 1 then K else 0

/-- The coordinate process of path space is a Brownian motion. -/
theorem isBrownianReal_coordinate :
    IsBrownianReal (fun t (w : PathSpace) => w.1 t) wienerMeasure :=
  ⟨isPreBrownianReal_coordinate, Eventually.of_forall fun w => w.2⟩

/-- A path that does not reach `K` up to time 1 is stopped by the jump boundary at time 1. -/
theorem hitTime_jumpBoundary {K : ℝ} {m : ℝ≥0 → ℝ} (h : ¬∃ s ≤ (1 : ℝ≥0), K ≤ |m s|) :
    hitTime (jumpBoundary K) m = 1 := by
  refine le_antisymm (hitTime_le (by simp [jumpBoundary])) ?_
  refine le_csInf ⟨1, by simp [jumpBoundary]⟩ fun s hs => ?_
  by_contra hn
  rw [not_le] at hn
  refine h ⟨s, hn.le, ?_⟩
  simpa [jumpBoundary, hn] using hs

/-- The largest value of a path with drift up to time 1 is almost surely finite: it exceeds `K`
with a probability that tends to zero. -/
theorem exists_level_small {ε : ℝ≥0∞} (hε : 0 < ε) (θ : ℝ) : ∃ K : ℝ, 0 < K ∧
    wienerMeasure {w | ∃ s ≤ (1 : ℝ≥0), K ≤ |(driftPath θ w).1 s|} < ε := by
  have hP := isProbabilityMeasure_wienerMeasure
  set E : ℕ → Set PathSpace := fun n =>
    {w | ∃ s ≤ (1 : ℝ≥0), (n : ℝ) ≤ |(driftPath θ w).1 s|} with hE
  have hm : ∀ n, MeasurableSet (E n) := fun n => pathFiltration.le 1 _
    (measurableSet_exists_hit (X := fun t w => (driftPath θ w).1 t) (c := fun _ => (n : ℝ))
      (measurable_driftPath_apply θ) (fun w => (driftPath θ w).2) continuous_const 1)
  have hanti : Antitone E := fun n k hnk w ⟨s, hs, h⟩ =>
    ⟨s, hs, (Nat.cast_le.2 hnk).trans h⟩
  have hempty : ⋂ n, E n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    rw [Set.mem_iInter] at hw
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
      (driftPath θ w).2.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt C
    obtain ⟨s, hs, h⟩ := hw n
    exact absurd (h.trans (hC s ⟨bot_le, hs⟩)) (not_le.2 hn)
  have h1 := tendsto_measure_iInter_atTop (μ := wienerMeasure)
    (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h1
  obtain ⟨n, hn, h2⟩ := ((h1.eventually_lt_const hε).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast h2, hn⟩

/-- **Theorem 9.9 is false for a boundary with a jump** (Strzalecki, p. 129). With drift 1, noise 1
and a boundary that falls from a large `K` to zero at time 1, the distribution `ρ` in which the
agent chooses `ℓ` if the signal is positive is a time-dependent drift-diffusion model, but the
logit formula does not give its conditional choice probabilities. -/
theorem theorem_9_9_printed_false : ∃ (K : ℝ) (ρ : Measure (Bool × ℝ≥0)), 0 < K ∧
    IsDDMPlus ρ 1 1 (jumpBoundary K) ∧
    ρ = wienerMeasure.map (fun w => (decide (0 < (driftPath 1 w).1
      (hitTime (jumpBoundary K) (driftPath 1 w).1)),
      hitTime (jumpBoundary K) (driftPath 1 w).1)) ∧
    ¬ IsChoiceGiven ρ (ddmChoice 1 1 (jumpBoundary K)) := by
  classical
  have hP := isProbabilityMeasure_wienerMeasure
  have hB := isPreBrownianReal_coordinate
  set X : ℝ≥0 → PathSpace → ℝ := fun t w => (driftPath 1 w).1 t with hX
  have hXm : ∀ t, Measurable (X t) := fun t =>
    (measurable_coordinate t).add_const _
  have hlaw := hB.hasLaw_eval 1
  set γ := gaussianReal 0 1 with hγ
  have hup : wienerMeasure {w | 0 < X 1 w} = γ (Set.Ioi (-1)) := by
    rw [← hlaw.map_eq, Measure.map_apply (measurable_coordinate 1) measurableSet_Ioi]
    congr 1
    ext w
    simp only [hX, driftPath, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, NNReal.coe_one]
    constructor <;> intro h <;> linarith
  have hlow : wienerMeasure {w | X 1 w ≤ 0} = γ (Set.Iic (-1)) := by
    rw [← hlaw.map_eq, Measure.map_apply (measurable_coordinate 1) measurableSet_Iic]
    congr 1
    ext w
    simp only [hX, driftPath, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, NNReal.coe_one]
    constructor <;> intro h <;> linarith
  have hsymm : γ (Set.Iic (-1)) = γ (Set.Ici 1) := by
    have h1 : γ.map (fun x => -x) = γ := by rw [hγ, gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h1]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  have hmid : 0 < γ (Set.Ioo (-1) 1) := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioo] at h1
    norm_num at h1
  have hsum : γ (Set.Ioi (-1)) = γ (Set.Ioo (-1) 1) + γ (Set.Ici 1) := by
    rw [← measure_union ?_ measurableSet_Ici]
    · congr 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro h
        rcases lt_or_ge x 1 with h1 | h1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr h1
      · rintro (h | h)
        · exact h.1
        · linarith
    · rw [Set.disjoint_left]
      intro x h1 h2
      exact absurd h1.2 (not_lt.2 h2)
  obtain ⟨K, hK, hsmall⟩ := exists_level_small hmid 1
  set b := jumpBoundary K with hb
  set τ : PathSpace → ℝ≥0 := fun w => hitTime b (driftPath 1 w).1 with hτ
  set χ : PathSpace → Bool := fun w => decide (0 < X (τ w) w) with hχ
  set H : Set PathSpace := {w | ∃ s ≤ (1 : ℝ≥0), K ≤ |(driftPath 1 w).1 s|} with hH
  have hcK : Continuous fun _ : ℝ≥0 => K := continuous_const
  have hHm : MeasurableSet H := pathFiltration.le 1 _
    (measurableSet_exists_hit (X := X) (c := fun _ => K)
      (measurable_driftPath_apply 1) (fun w => (driftPath 1 w).2) continuous_const 1)
  have hτH : ∀ w ∉ H, τ w = 1 := fun w hw => hitTime_jumpBoundary hw
  have hτH' : ∀ w ∈ H, τ w = hitTime (fun _ => K) (driftPath 1 w).1 ∨ τ w = 1 := fun w hw => by
    have hle : τ w ≤ 1 := hitTime_le (by simp [hb, jumpBoundary])
    obtain ⟨s, hs, h⟩ := hw
    have hk : hitTime (fun _ => K) (driftPath 1 w).1 ≤ 1 := (hitTime_le h).trans hs
    have hkk := boundary_le_hitTime (isClosed_hitSet hcK (driftPath 1 w).2) ⟨s, h⟩
    rcases eq_or_lt_of_le hle with h1 | h1
    · exact Or.inr h1
    · refine Or.inl (le_antisymm (hitTime_le ?_) ?_)
      · refine le_trans ?_ hkk
        unfold b jumpBoundary
        split_ifs
        · exact le_rfl
        · exact hK.le
      · by_contra hn
        rw [not_le] at hn
        obtain ⟨r, hr, hr2⟩ := (csInf_lt_iff (OrderBot.bddBelow _)
          ⟨1, by simp [hb, jumpBoundary]⟩).1 (lt_min hn h1)
        rw [lt_min_iff] at hr2
        have h2 : K ≤ |(driftPath 1 w).1 r| := by simpa [hb, jumpBoundary, hr2.2] using hr
        exact absurd (hitTime_le h2) (not_le.2 hr2.1)
  have hτeq : τ = fun w => if w ∈ H then
      min (hitTime (fun _ => K) (driftPath 1 w).1) 1 else 1 := by
    funext w
    split_ifs with hw
    · have hle : τ w ≤ 1 := hitTime_le (by simp [hb, jumpBoundary])
      obtain ⟨s, hs, h⟩ := hw
      have hk : hitTime (fun _ => K) (driftPath 1 w).1 ≤ 1 := (hitTime_le h).trans hs
      rw [min_eq_left hk]
      rcases hτH' w ⟨s, hs, h⟩ with h1 | h1
      · exact h1
      · refine le_antisymm (hitTime_le ?_) (hk.trans h1.ge)
        refine le_trans ?_ (boundary_le_hitTime (isClosed_hitSet hcK (driftPath 1 w).2) ⟨s, h⟩)
        unfold b jumpBoundary
        split_ifs
        · exact le_rfl
        · exact hK.le
    · exact hτH w hw
  have hτm : Measurable τ := by
    rw [hτeq]
    exact Measurable.ite hHm (((measurable_hitTime hcK).comp (measurable_driftPath 1)).min
      measurable_const) measurable_const
  have hχm : Measurable χ := by
    have h1 : Measurable fun w => X (τ w) w := by
      have h2 := measurable_uncurry_of_continuous_of_measurable
        (u := X) (fun w => (driftPath 1 w).2) hXm
      exact h2.comp (hτm.prodMk measurable_id)
    refine measurable_to_bool ?_
    have e : χ ⁻¹' {true} = {w | 0 < X (τ w) w} := by ext w; simp [hχ]
    rw [e]
    exact measurableSet_lt measurable_const h1
  have hpair := hχm.prodMk hτm
  have hsig : ∀ (w : PathSpace) t, ddmSignal (fun t (w : PathSpace) => w.1 t) 1 1 t w
      = (driftPath 1 w).1 t := fun w t => by
    simp only [ddmSignal, driftPath]; ring
  have hzero : ∀ᵐ w ∂wienerMeasure, X 1 w ≠ 0 := by
    have h2 : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    have h4 : γ {-1} = 0 := measure_singleton _
    rw [← hlaw.map_eq,
      Measure.map_apply (measurable_coordinate 1) (measurableSet_singleton _)] at h4
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4] with w hw h5
    refine hw ?_
    change w.1 1 = -1
    simp only [hX, driftPath, NNReal.coe_one] at h5
    linarith
  refine ⟨K, wienerMeasure.map fun w => (χ w, τ w), hK, ⟨⟨?_⟩, PathSpace, inferInstance,
    wienerMeasure, fun t w => w.1 t, isBrownianReal_coordinate, measurable_coordinate, χ,
    hχm.aemeasurable, ?_, ?_, ?_, ?_⟩, rfl, fun hc => ?_⟩
  · rw [Measure.map_apply hpair MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · exact Eventually.of_forall fun w => ⟨1, by simp [jumpBoundary]⟩
  · filter_upwards [hzero] with w hw h1
    simp only [hsig] at h1
    change X (τ w) w = b (τ w) at h1
    refine decide_eq_true ?_
    rw [h1]
    have hle : τ w ≤ 1 := hitTime_le (by simp [hb, jumpBoundary])
    rcases eq_or_lt_of_le hle with h2 | h2
    · rw [h2] at h1
      exact absurd (h1.trans (by simp [hb, jumpBoundary])) hw
    · simpa [hb, jumpBoundary, h2] using hK
  · refine Eventually.of_forall fun w h1 => ?_
    simp only [hsig] at h1
    change X (τ w) w = -b (τ w) at h1
    refine decide_eq_false ?_
    rw [h1, not_lt, neg_nonpos]
    unfold b jumpBoundary
    split_ifs
    · exact hK.le
    · exact le_rfl
  · simp only [hsig]
    rfl
  · obtain ⟨-, -, h3⟩ := hc
    have h1 := h3 true {1} (measurableSet_singleton _)
    have h2 := h3 false {1} (measurableSet_singleton _)
    rw [lintegral_singleton] at h1 h2
    have e : ∀ x, ddmChoice 1 1 (jumpBoundary K) 1 x = 1 / 2 := fun x => by
      cases x <;> simp [ddmChoice, jumpBoundary, logitShare_zero]
    rw [e] at h1 h2
    have h4 := h1.trans h2.symm
    have hS : ∀ x : Bool, MeasurableSet ({x} ×ˢ {(1 : ℝ≥0)} : Set (Bool × ℝ≥0)) := fun x =>
      (measurableSet_singleton _).prod (measurableSet_singleton _)
    rw [Measure.map_apply hpair (hS _), Measure.map_apply hpair (hS _)] at h4
    have h5 : wienerMeasure ((fun w => (χ w, τ w)) ⁻¹' ({false} ×ˢ {1})) ≤ γ (Set.Ici 1) := by
      rw [← hsymm, ← hlow]
      refine measure_mono ?_
      rintro w ⟨h6, h7⟩
      have h6' : decide (0 < X (τ w) w) = false := h6
      have h7' : τ w = 1 := h7
      rw [h7'] at h6'
      exact not_lt.1 (of_decide_eq_false h6')
    have h6 : γ (Set.Ioi (-1)) ≤ wienerMeasure ((fun w => (χ w, τ w)) ⁻¹' ({true} ×ˢ {1}))
        + wienerMeasure H := by
      rw [← hup]
      refine le_trans (measure_mono ?_) (measure_union_le _ _)
      intro w hw
      by_cases h7 : w ∈ H
      · exact Or.inr h7
      · refine Or.inl ⟨?_, hτH w h7⟩
        change decide (0 < X (τ w) w) = true
        rw [hτH w h7]
        exact decide_eq_true hw
    rw [h4, hsum] at h6
    have h7 : γ (Set.Ioo (-1) 1) ≤ wienerMeasure H := by
      have h8 : γ (Set.Ici 1) ≠ ∞ := measure_ne_top _ _
      refine (ENNReal.add_le_add_iff_right h8).1 (h6.trans ?_)
      rw [add_comm]
      gcongr
    exact absurd h7 (not_le.2 hsmall)

/-- **With a jump the definition does not determine the choice** (Definition 9.8; Strzalecki,
p. 128). For the boundary that is 1 at time zero and zero afterwards the agent stops at once, at the
value 0, which is neither `b 0` nor `-b 0`; both `ℓ` for sure and `r` for sure satisfy the
definition, and the formula of Theorem 9.9 fails for both. -/
theorem theorem_9_9_undefined_choice (δ : ℝ) (x : Bool) :
    IsDDMPlus (Measure.dirac (x, 0)) δ 1 (fun t => if t = 0 then 1 else 0) ∧
      ¬ IsChoiceGiven (Measure.dirac (x, (0 : ℝ≥0)))
        (ddmChoice δ 1 fun t => if t = 0 then 1 else 0) := by
  have hP := isProbabilityMeasure_wienerMeasure
  set b : ℝ≥0 → ℝ := fun t => if t = 0 then 1 else 0 with hb
  have hh : ∀ m : ℝ≥0 → ℝ, Hits b m := fun m => ⟨1, by simp [hb]⟩
  have hτ : ∀ m : ℝ≥0 → ℝ, hitTime b m = 0 := fun m => by
    refine nonpos_iff_eq_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    exact hitTime_le (by simp [hb, hε.ne'])
  have hz : ∀ᵐ w ∂wienerMeasure, ddmSignal (fun t (w : PathSpace) => w.1 t) δ 1 0 w = 0 := by
    filter_upwards [isPreBrownianReal_coordinate.eval_zero_ae_eq_zero] with w hw
    simp only [ddmSignal, NNReal.coe_zero, zero_mul, one_mul, zero_add]
    exact hw
  refine ⟨⟨inferInstance, PathSpace, inferInstance, wienerMeasure, fun t w => w.1 t,
    isBrownianReal_coordinate, measurable_coordinate, fun _ => x, aemeasurable_const,
    Eventually.of_forall fun w => hh _, ?_, ?_, ?_⟩, fun h => ?_⟩
  · filter_upwards [hz] with w hw h1
    rw [hτ, hw] at h1
    simp [hb] at h1
  · filter_upwards [hz] with w hw h1
    rw [hτ, hw] at h1
    simp [hb] at h1
  · simp only [hτ, Measure.map_const, measure_univ, one_smul]
  · obtain ⟨-, -, h3⟩ := h
    have h1 := h3 (!x) {0} (measurableSet_singleton _)
    have h4 : timeLaw (Measure.dirac (x, (0 : ℝ≥0))) {0} = 1 := by
      rw [timeLaw_apply _ (measurableSet_singleton _), Measure.dirac_apply' _
        (MeasurableSet.univ.prod (measurableSet_singleton _))]
      simp
    rw [lintegral_singleton, h4, mul_one, Measure.dirac_apply' _
      ((measurableSet_singleton _).prod (measurableSet_singleton _))] at h1
    have h5 : (x, (0 : ℝ≥0)) ∉ ({!x} ×ˢ {0} : Set (Bool × ℝ≥0)) := by
      cases x <;> simp
    rw [Set.indicator_of_notMem h5] at h1
    have h6 := ENNReal.ofReal_eq_zero.1 h1.symm
    refine absurd h6 (not_le.2 ?_)
    unfold ddmChoice
    split_ifs <;> exact logitShare_pos _

/-- **A boundary that need not be reached** (Definition 9.8; Strzalecki, p. 128). Without drift the
boundary `b t = 1 + t` is reached with probability at most `2 e⁻² < 1`, so no probability
distribution on `{ℓ, r} × [0, ∞)` satisfies the definition. -/
theorem definition_9_8_no_distribution :
    ¬ ∃ ρ : Measure (Bool × ℝ≥0), IsDDMPlus ρ 0 1 fun t => 1 + (t : ℝ) := by
  have hP := isProbabilityMeasure_wienerMeasure
  rintro ⟨ρ, h⟩
  have hb : Continuous fun t : ℝ≥0 => 1 + (t : ℝ) := by fun_prop
  obtain ⟨hh, -⟩ := isDDMPlus_path_law one_pos hb (by simp) (fun t => by positivity) h
  simp only [div_one] at hh
  set a : ℝ≥0 → ℝ := fun t => 1 + (t : ℝ) with ha
  have h1 := drift_upper_law hb 0 MeasurableSet.univ
  have h2 := drift_lower_law hb 0 MeasurableSet.univ
  have h3 := drift_upper_law hb 2 MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Measure.restrict_univ, neg_zero] at h1 h2 h3
  have e0 : ∀ t, hitDensity a 0 t = 1 := fun t => by simp [hitDensity]
  have e2 : ∀ t, hitDensity a 2 t = Real.exp 2 := fun t => by
    rw [hitDensity]; congr 1; simp only [ha]; ring
  simp only [e0, e2, ENNReal.ofReal_one, lintegral_const, one_mul] at h1 h2 h3
  set I := hitMeasure a Set.univ with hI
  have h4 : ENNReal.ofReal (Real.exp 2) * I ≤ 1 := h3 ▸ prob_le_one
  have h5 : (1 : ℝ≥0∞) ≤ I + I := by
    have h6 : wienerMeasure Set.univ ≤ wienerMeasure
        ({w | driftPath 0 w ∈ upperHit a} ∪ {w | driftPath 0 w ∈ lowerHit a}) := by
      refine measure_mono_ae ?_
      filter_upwards [hh, ae_driftPath_zero 0] with w hw h0 _
      have h7 := abs_eq_boundary hb (driftPath 0 w).2 (by rw [h0]; simp [ha]) hw
      rcases abs_choice ((driftPath 0 w).1 (hitTime a (driftPath 0 w).1)) with h8 | h8
      · exact Or.inl ⟨hw, h8.symm.trans h7⟩
      · exact Or.inr ⟨hw, by linarith⟩
    rw [measure_univ] at h6
    refine h6.trans ((measure_union_le _ _).trans ?_)
    rw [h1, h2]
  have hIfin : I ≠ ∞ := (isFiniteMeasure_hitMeasure a).measure_univ_lt_top.ne
  have h6 : Real.exp 2 * I.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at this
  have h7 : 1 ≤ I.toReal + I.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hIfin, hIfin⟩) h5
    rwa [ENNReal.toReal_one, ENNReal.toReal_add hIfin hIfin] at this
  have h8 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
  nlinarith

end Strzalecki.ResponseTimes
