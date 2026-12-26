/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.RaceModel
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Poisson race

Strzalecki, *Stochastic Choice Theory*, Example 9.14 (p. 132), Appendix A.9.1 (p. 174) and
footnote 17 (pp. 132-133). The evidence for every option `x` is a Poisson process with intensity
`w x`, the processes are independent, and the agent chooses the option whose process first reaches
the value `n + 1`.

* `erlangSum`: the partial sum of the exponential series, which gives the survival function of the
  time at which a Poisson process reaches `n + 1`;
* `hitTime_law`: this time has a gamma law, by the marginal laws of the process;
* `poissonRace`: the conditional choice probabilities for every boundary;
* `example_9_14`: with the boundary one, choice and time are independent, the choice is logit and
  the time is exponential;
* `calculation_A_9_1`, `calculation_A_9_1_sum`, `calculation_A_9_1_first`: Appendix A.9.1;
* `footnote_17`: with a boundary above one accuracy is strictly decreasing in time;
* `footnote_17_more_options`: with the boundary one more options reduce the expected time.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Nat

/-- The partial sum `1 + u + ... + u^n / n!` of the exponential series. -/
noncomputable def erlangSum (n : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), u ^ j / (j ! : ℝ)

theorem erlangSum_zero (u : ℝ) : erlangSum 0 u = 1 := by simp [erlangSum]

theorem erlangSum_pos (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < erlangSum n u := by
  unfold erlangSum
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ j ∈ Finset.range n, u ^ (j + 1) / ((j + 1)! : ℝ) :=
    Finset.sum_nonneg fun j _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

theorem continuous_erlangSum (n : ℕ) : Continuous (erlangSum n) := by
  unfold erlangSum
  fun_prop

theorem hasDerivAt_erlangSum (n : ℕ) (u : ℝ) :
    HasDerivAt (erlangSum n) (erlangSum n u - u ^ n / (n ! : ℝ)) u := by
  induction n with
  | zero =>
    have h : erlangSum 0 = fun _ => (1 : ℝ) := funext erlangSum_zero
    rw [erlangSum_zero, h]
    simpa using hasDerivAt_const u (1 : ℝ)
  | succ n ih =>
    have h : erlangSum (n + 1) = fun u => erlangSum n u + u ^ (n + 1) / ((n + 1)! : ℝ) := by
      funext u; exact Finset.sum_range_succ _ _
    have h2 := ih.add ((hasDerivAt_pow (n + 1) u).div_const ((n + 1)! : ℝ))
    rw [h]
    refine h2.congr_deriv ?_
    have hf : ((n + 1)! : ℝ) = (n + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (n ! : ℝ) ≠ 0 := by positivity
    have h4 : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    rw [hf]
    push_cast
    field_simp
    ring

/-- The survival function of the time at which a Poisson process with intensity `w` reaches
`n + 1`: the probability of at most `n` jumps up to time `t`. -/
noncomputable def erlangSurvival (n : ℕ) (w t : ℝ) : ℝ :=
  Real.exp (-(w * max t 0)) * erlangSum n (w * max t 0)

theorem erlangSurvival_pos (n : ℕ) {w : ℝ} (hw : 0 ≤ w) (t : ℝ) : 0 < erlangSurvival n w t :=
  mul_pos (Real.exp_pos _) (erlangSum_pos n (mul_nonneg hw (le_max_right _ _)))

theorem measurable_erlangSurvival (n : ℕ) (w : ℝ) : Measurable (erlangSurvival n w) := by
  have := (continuous_erlangSum n).measurable
  unfold erlangSurvival
  fun_prop

theorem gammaPDFReal_nat (n : ℕ) {w : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    gammaPDFReal ((n : ℝ) + 1) w t = w ^ (n + 1) / (n ! : ℝ) * t ^ n * Real.exp (-(w * t)) := by
  unfold gammaPDFReal
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
  have : w ^ ((n : ℝ) + 1) = w ^ (n + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  simp only [ht, ↓reduceIte, this]

/-- The upper tail of the gamma law with an integer shape parameter. -/
theorem gammaMeasure_Ioi (n : ℕ) {w : ℝ} (hw : 0 < w) (t : ℝ) :
    gammaMeasure ((n : ℝ) + 1) w (Set.Ioi t) = ENNReal.ofReal (erlangSurvival n w t) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hprob := isProbabilityMeasure_gammaMeasure hn hw
  have key : ∀ s : ℝ, 0 ≤ s → gammaMeasure ((n : ℝ) + 1) w (Set.Ioi s) =
      ENNReal.ofReal (Real.exp (-(w * s)) * erlangSum n (w * s)) := by
    intro s hs
    set g : ℝ → ℝ := fun u => -(Real.exp (-(w * u)) * erlangSum n (w * u)) with hg
    have hd : ∀ u ∈ Set.Ici s, HasDerivAt g (gammaPDFReal ((n : ℝ) + 1) w u) u := by
      intro u hu
      have h1 : HasDerivAt (fun u => w * u) w u := by
        simpa using (hasDerivAt_id u).const_mul w
      have h2 := ((h1.fun_neg.exp).mul ((hasDerivAt_erlangSum n (w * u)).comp u h1)).neg
      refine h2.congr_deriv ?_
      rw [gammaPDFReal_nat n (hs.trans hu)]
      simp only [Function.comp_apply]
      rw [mul_pow]
      ring
    have hlim : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => w * u) atTop atTop := tendsto_id.const_mul_atTop hw
      have h2 : Tendsto (fun y : ℝ => Real.exp (-y) * erlangSum n y) atTop (𝓝 0) := by
        unfold erlangSum
        simp only [Finset.mul_sum]
        rw [← Finset.sum_const_zero (s := Finset.range (n + 1))]
        refine tendsto_finsetSum _ fun j _ => ?_
        have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j ! : ℝ)
        rw [zero_div] at h3
        exact h3.congr fun y => by ring
      have h4 := (h2.comp h1).neg
      rw [neg_zero] at h4
      exact h4
    have hnn : ∀ u ∈ Set.Ioi s, 0 ≤ gammaPDFReal ((n : ℝ) + 1) w u := fun u _ =>
      gammaPDFReal_nonneg hn hw u
    have h5 := integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim
    have h6 := integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim
    unfold gammaMeasure
    rw [withDensity_apply _ measurableSet_Ioi]
    unfold gammaPDF
    rw [← ofReal_integral_eq_lintegral_ofReal h6
      (ae_of_all _ fun u => gammaPDFReal_nonneg hn hw u), h5]
    congr 1
    simp only [hg]
    ring
  rcases le_or_gt 0 t with ht | ht
  · rw [key t ht, erlangSurvival, max_eq_left ht]
  · have h0 := key 0 le_rfl
    have e : Real.exp (-(w * 0)) * erlangSum n (w * 0) = 1 := by
      simp [erlangSum, Finset.sum_range_succ']
    rw [erlangSurvival, max_eq_right ht.le, e, ENNReal.ofReal_one]
    rw [e, ENNReal.ofReal_one] at h0
    exact le_antisymm prob_le_one (h0 ▸ measure_mono (Set.Ioi_subset_Ioi ht.le))

/-- The conditional probability of choosing `x` at time `t` in the race to `n + 1`. -/
noncomputable def erlangShare {A : Type*} [Fintype A] (n : ℕ) (w : A → ℝ) (t : ℝ) (x : A) : ℝ :=
  (w x ^ (n + 1) / erlangSum n (w x * max t 0)) /
    ∑ z, w z ^ (n + 1) / erlangSum n (w z * max t 0)

variable {A Ω : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace Ω]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem erlangWeight_eq [DecidableEq A] (n : ℕ) {w : A → ℝ} (hw : ∀ x, 0 < w x) (x : A) {t : ℝ}
    (ht : 0 ≤ t) :
    raceWeight (fun x => gammaPDFReal ((n : ℝ) + 1) (w x)) (fun x => erlangSurvival n (w x)) x t =
      t ^ n / (n ! : ℝ) * (∏ y, erlangSurvival n (w y) t) *
        (w x ^ (n + 1) / erlangSum n (w x * max t 0)) := by
  have hE := erlangSum_pos n (mul_nonneg (hw x).le ht)
  unfold raceWeight
  beta_reduce
  rw [← Finset.mul_prod_erase Finset.univ (fun y => erlangSurvival n (w y) t) (Finset.mem_univ x),
    gammaPDFReal_nat n ht]
  have : erlangSurvival n (w x) t = Real.exp (-(w x * t)) * erlangSum n (w x * t) := by
    rw [erlangSurvival, max_eq_left ht]
  rw [this, max_eq_left ht]
  field_simp

/-- **The race of gamma times**: independent times with the law of the time at which a Poisson
process with intensity `w x` reaches `n + 1`. -/
theorem erlangRace (n : ℕ) {P : Measure Ω} [IsProbabilityMeasure P] {w : A → ℝ}
    (hw : ∀ x, 0 < w x) {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hlaw : ∀ x, P.map (T x) = gammaMeasure ((n : ℝ) + 1) (w x)) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice T χ) : IsChoiceGiven (raceLaw P T χ) (erlangShare n w) := by
  classical
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨-, h⟩ := raceLaw_choiceGiven (f := fun x => gammaPDFReal ((n : ℝ) + 1) (w x))
    (G := fun x => erlangSurvival n (w x)) hT hind (fun x => measurable_gammaPDFReal _ _)
    (fun x t => gammaPDFReal_nonneg hn (hw x) t) (fun x => measurable_erlangSurvival n (w x))
    (fun x t => (erlangSurvival_pos n (hw x).le t).le) hlaw
    (fun x t => by rw [hlaw, gammaMeasure_Ioi n (hw x)]) hχ hrace
  have hpos : ∀ t z, 0 < w z ^ (n + 1) / erlangSum n (w z * max t 0) := fun t z =>
    div_pos (pow_pos (hw z) _) (erlangSum_pos n (mul_nonneg (hw z).le (le_max_right _ _)))
  refine h _ (fun x => ?_) (fun t x => ?_) (fun t x => ?_)
  · have hm : ∀ z, Measurable fun t : ℝ => w z ^ (n + 1) / erlangSum n (w z * max t 0) :=
      fun z => ((continuous_erlangSum n).measurable.comp
        ((measurable_id.max measurable_const).const_mul (w z))).const_div _
    exact (hm x).div (Finset.measurable_sum _ fun z _ => hm z)
  · exact div_nonneg (hpos t x).le (Finset.sum_nonneg fun z _ => (hpos t z).le)
  · rcases le_or_gt 0 t with ht | ht
    · simp only [erlangWeight_eq n hw _ ht, erlangShare]
      rw [← Finset.mul_sum, mul_assoc, mul_div_cancel₀]
      exact (Finset.sum_pos (fun z _ => hpos t z) ⟨x, Finset.mem_univ x⟩).ne'
    · have h0 : ∀ z, raceWeight (fun x => gammaPDFReal ((n : ℝ) + 1) (w x))
          (fun x => erlangSurvival n (w x)) z t = 0 := fun z => by
        unfold raceWeight gammaPDFReal
        simp only [not_le.2 ht, ↓reduceIte, zero_mul]
      simp only [h0, Finset.sum_const_zero, zero_mul]

/-- The law of the response time when the boundary is one: exponential with the sum of the
intensities. -/
theorem exponentialRace_time {P : Measure Ω} [IsProbabilityMeasure P] {w : A → ℝ}
    (hw : ∀ x, 0 < w x) {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hlaw : ∀ x, P.map (T x) = expMeasure (w x)) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice T χ) : timeLaw (raceLaw P T χ) = expMeasure (∑ x, w x) := by
  classical
  have hlaw' : ∀ x, P.map (T x) = gammaMeasure (((0 : ℕ) : ℝ) + 1) (w x) := fun x => by
    rw [hlaw, expMeasure, Nat.cast_zero, zero_add]
  have hn : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 := by positivity
  obtain ⟨h, -⟩ := raceLaw_choiceGiven (f := fun x => gammaPDFReal (((0 : ℕ) : ℝ) + 1) (w x))
    (G := fun x => erlangSurvival 0 (w x)) hT hind (fun x => measurable_gammaPDFReal _ _)
    (fun x t => gammaPDFReal_nonneg hn (hw x) t) (fun x => measurable_erlangSurvival 0 (w x))
    (fun x t => (erlangSurvival_pos 0 (hw x).le t).le) hlaw'
    (fun x t => by rw [hlaw', gammaMeasure_Ioi 0 (hw x)]) hχ hrace
  have e : expMeasure (∑ x, w x) = volume.withDensity
      fun t => ENNReal.ofReal (gammaPDFReal (((0 : ℕ) : ℝ) + 1) (∑ x, w x) t) := by
    rw [Nat.cast_zero, zero_add]
    rfl
  rw [h, e]
  congr 1
  funext t
  congr 1
  rcases le_or_gt 0 t with ht | ht
  · simp only [erlangWeight_eq 0 hw _ ht, erlangSum_zero]
    rw [← Finset.mul_sum, gammaPDFReal_nat 0 ht]
    simp only [erlangSurvival, erlangSum_zero, max_eq_left ht, mul_one]
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one, zero_add,
      pow_one]
    ring
  · unfold raceWeight gammaPDFReal
    simp only [not_le.2 ht, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-- **The exponential race** (Strzalecki, Appendix A.9.1, p. 174). If the times are independent and
exponential with parameters `w x > 0`, then the choice and the response time are independent, the
probability of `x` is of the Luce form `w x / ∑ w y`, and the response time is exponential with
parameter `∑ w y`. -/
theorem calculation_A_9_1 {P : Measure Ω} [IsProbabilityMeasure P] {w : A → ℝ}
    (hw : ∀ x, 0 < w x) {T : A → Ω → ℝ} (hT : ∀ x, Measurable (T x)) (hind : iIndepFun T P)
    (hlaw : ∀ x, P.map (T x) = expMeasure (w x)) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice T χ) :
    raceLaw P T χ = (choiceLaw (raceLaw P T χ)).prod (timeLaw (raceLaw P T χ)) ∧
      (∀ x, (choiceLaw (raceLaw P T χ)).real {x} = w x / ∑ y, w y) ∧
      timeLaw (raceLaw P T χ) = expMeasure (∑ y, w y) ∧
      IsChoiceGiven (raceLaw P T χ) fun _ x => w x / ∑ y, w y := by
  have h := erlangRace 0 hw hT hind (fun x => by
    rw [hlaw, expMeasure, Nat.cast_zero, zero_add]) hχ hrace
  have e : erlangShare 0 w = fun _ x => w x / ∑ y, w y := by
    funext t x
    simp only [erlangShare, erlangSum_zero, zero_add, pow_one, div_one]
  rw [e] at h
  have := isProbabilityMeasure_raceLaw P T χ
  obtain ⟨h1, h2⟩ := isChoiceGiven_const h
  exact ⟨h1, h2, exponentialRace_time hw hT hind hlaw hχ hrace, h⟩

omit [Fintype A] [MeasurableSingletonClass A] in
/-- Exponential races exist: for all positive parameters there are independent exponential times and
a measurable choice of the first one. -/
theorem exists_erlangRace [Finite A] [Nonempty A] (n : ℕ) {w : A → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ (P : Measure (A → ℝ)) (T : A → (A → ℝ) → ℝ) (χ : (A → ℝ) → A), IsProbabilityMeasure P ∧
      (∀ x, Measurable (T x)) ∧ iIndepFun T P ∧
      (∀ x, P.map (T x) = gammaMeasure ((n : ℝ) + 1) (w x)) ∧ Measurable χ ∧
      IsRaceChoice T χ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp : ∀ x, IsProbabilityMeasure (gammaMeasure ((n : ℝ) + 1) (w x)) := fun x =>
    isProbabilityMeasure_gammaMeasure hn (hw x)
  have := Fintype.ofFinite A
  have hT : ∀ x, Measurable fun g : A → ℝ => g x := fun x => measurable_pi_apply x
  obtain ⟨χ, h1, h2⟩ := exists_raceChoice hT
  refine ⟨Measure.pi fun x => gammaMeasure ((n : ℝ) + 1) (w x), fun x g => g x, χ, inferInstance,
    hT, ?_, fun x => ?_, h1, h2⟩
  · exact iIndepFun_pi (X := fun _ y => y) fun _ => aemeasurable_id
  · exact (measurePreserving_eval _ x).map_eq

/-! ## From counting processes to hitting times -/

/-- The first time at which a path of a counting process reaches the value `b`. -/
noncomputable def poissonHitTime {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (b : ℕ) (ω : Ω) : ℝ :=
  ((sInf {t : ℝ≥0 | b ≤ N t ω} : ℝ≥0) : ℝ)

/-- For a nondecreasing right-continuous path that reaches `b` at some time, the first time comes
after `t` exactly when the path is below `b` at time `t`, and the path is at least `b` at the first
time. -/
theorem lt_hitTime_iff {Ω : Type*} {N : ℝ≥0 → Ω → ℕ} {ω : Ω} (hmono : Monotone fun t => N t ω)
    (hrc : ∀ t, ContinuousWithinAt (fun t => N t ω) (Set.Ici t) t) {b : ℕ} (hb : ∃ t, b ≤ N t ω) :
    (∀ t : ℝ≥0, (t : ℝ) < poissonHitTime N b ω ↔ N t ω < b) ∧
      b ≤ N (sInf {t : ℝ≥0 | b ≤ N t ω}) ω := by
  set s : ℝ≥0 := sInf {t : ℝ≥0 | b ≤ N t ω} with hs
  have hmem : b ≤ N s ω := by
    have h1 : ∀ᶠ t in 𝓝[≥] s, N t ω = N s ω :=
      (hrc s).eventually (isOpen_discrete {N s ω} |>.mem_nhds rfl)
    have h2 : ∃ t ∈ {t : ℝ≥0 | b ≤ N t ω}, N t ω = N s ω := by
      obtain ⟨u, hu, hu'⟩ := mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one s) |>.1 h1
      obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt (s := {t : ℝ≥0 | b ≤ N t ω}) hb hu
      exact ⟨t, ht, hu' ⟨csInf_le (OrderBot.bddBelow _) ht, htu⟩⟩
    obtain ⟨t, ht, hte⟩ := h2
    exact hte ▸ ht
  refine ⟨fun t => ?_, hmem⟩
  change (t : ℝ) < (s : ℝ) ↔ _
  rw [NNReal.coe_lt_coe]
  constructor
  · intro h
    by_contra hcon
    have h1 : t ∈ {t : ℝ≥0 | b ≤ N t ω} := not_lt.1 hcon
    exact not_lt.2 (csInf_le (OrderBot.bddBelow _) h1) h
  · intro h
    by_contra hcon
    exact absurd (hmem.trans (hmono (not_lt.1 hcon))) (not_le.2 h)

/-- The probability that a Poisson variable is at most `n`. -/
theorem poisson_survival {P : Measure Ω} {N : Ω → ℕ} (hN : Measurable N) (r : ℝ≥0)
    (hlaw : P.map N = poissonMeasure r) (n : ℕ) :
    P {ω | N ω < n + 1} = ENNReal.ofReal (Real.exp (-r) * erlangSum n r) := by
  have h1 : P {ω | N ω < n + 1} = P.map N (Finset.range (n + 1) : Finset ℕ) := by
    rw [Measure.map_apply hN (Finset.measurableSet _)]
    congr 1
    ext ω; simp
  rw [h1, hlaw, ← sum_measure_singleton, erlangSum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [poissonMeasure_singleton]
    congr 1
    ring
  · intro j _; positivity

/-- A counting process whose value at each time `t` has the Poisson law with mean `w t` reaches
every value with probability one. -/
theorem poisson_reaches {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ}
    (hN : ∀ t, Measurable (N t)) {w : ℝ≥0} (hw : 0 < w)
    (hlaw : ∀ t, P.map (N t) = poissonMeasure (w * t)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∃ t, n + 1 ≤ N t ω := by
  have h1 : ∀ k : ℕ, P {ω | ¬ ∃ t, n + 1 ≤ N t ω} ≤
      ENNReal.ofReal (erlangSurvival n (w : ℝ) k) := by
    intro k
    have h2 := poisson_survival (hN k) _ (hlaw k) n
    have h3 : Real.exp (-((w * (k : ℝ≥0) : ℝ≥0) : ℝ)) * erlangSum n ((w * (k : ℝ≥0) : ℝ≥0) : ℝ) =
        erlangSurvival n (w : ℝ) k := by
      rw [erlangSurvival, max_eq_left (Nat.cast_nonneg k)]
      push_cast
      rfl
    rw [h3] at h2
    rw [← h2]
    exact measure_mono fun ω hω => not_le.1 fun h => hω ⟨k, h⟩
  have h4 : Tendsto (fun k : ℕ => ENNReal.ofReal (erlangSurvival n (w : ℝ) k)) atTop (𝓝 0) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw' : (0 : ℝ) < w := hw
    have := isProbabilityMeasure_gammaMeasure hn hw'
    have h5 : Tendsto (fun k : ℕ => gammaMeasure ((n : ℝ) + 1) w (Set.Ioi (k : ℝ))) atTop
        (𝓝 (gammaMeasure ((n : ℝ) + 1) w (⋂ k : ℕ, Set.Ioi (k : ℝ)))) := by
      refine tendsto_measure_iInter_atTop (fun k => measurableSet_Ioi.nullMeasurableSet) ?_
        ⟨0, measure_ne_top _ _⟩
      intro a b hab
      exact Set.Ioi_subset_Ioi (by exact_mod_cast hab)
    have h6 : (⋂ k : ℕ, Set.Ioi (k : ℝ)) = ∅ := by
      ext y
      simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      exact exists_nat_ge y
    rw [h6, measure_empty] at h5
    exact h5.congr fun k => gammaMeasure_Ioi n hw' k
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h4 h1)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **The hitting times of independent Poisson processes** (Strzalecki, p. 132 and Appendix A.9.1).
Only these properties of the processes are used: nondecreasing right-continuous paths, a Poisson law
with mean `w x t` at each time `t`, and independence across options. Up to probability zero the
times at which the processes reach `n + 1` are independent, with gamma laws; for `n = 0` these are
the exponential laws. -/
theorem hitTime_law {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) {w : A → ℝ≥0}
    (hw : ∀ x, 0 < w x) (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) (n : ℕ) :
    (∀ x, Measurable (poissonHitTime (N x) (n + 1))) ∧
      iIndepFun (fun x => poissonHitTime (N x) (n + 1)) P ∧
      ∀ x, P.map (poissonHitTime (N x) (n + 1)) = gammaMeasure ((n : ℝ) + 1) (w x) := by
  have hpath : ∀ x, Measurable fun ω t => N x t ω := fun x => measurable_pi_iff.2 fun t => hN x t
  -- each time is measurable for the information in its own process
  have hcm : ∀ x, Measurable[MeasurableSpace.comap (fun ω t => N x t ω) inferInstance]
      (poissonHitTime (N x) (n + 1)) := by
    intro x
    have hNc : ∀ t, Measurable[MeasurableSpace.comap (fun ω t => N x t ω) inferInstance]
        (N x t) := fun t => (measurable_pi_apply t).comp (comap_measurable fun ω t => N x t ω)
    refine @measurable_of_Ioi ℝ Ω _ _ _
      (MeasurableSpace.comap (fun ω t => N x t ω) inferInstance) _ _ _ _ fun a => ?_
    have hE : MeasurableSet[MeasurableSpace.comap (fun ω t => N x t ω) inferInstance]
        {ω | ∃ t, n + 1 ≤ N x t ω} := by
      have : {ω | ∃ t, n + 1 ≤ N x t ω} = ⋃ k : ℕ, N x k ⁻¹' Set.Ici (n + 1) := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ici]
        refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨k, hk⟩ => ⟨k, hk⟩⟩
        obtain ⟨k, hk⟩ := exists_nat_ge t
        exact ⟨k, ht.trans (hmono x ω hk)⟩
      rw [this]
      exact MeasurableSet.iUnion fun k => hNc k measurableSet_Ici
    rcases lt_or_ge a 0 with ha | ha
    · have : poissonHitTime (N x) (n + 1) ⁻¹' Set.Ioi a = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        exact ha.trans_le (NNReal.coe_nonneg _)
      rw [this]
      exact MeasurableSet.univ
    · have : poissonHitTime (N x) (n + 1) ⁻¹' Set.Ioi a =
          {ω | ∃ t, n + 1 ≤ N x t ω} ∩ N x ⟨a, ha⟩ ⁻¹' Set.Iio (n + 1) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Iio]
        constructor
        · intro h
          have h1 : ∃ t, n + 1 ≤ N x t ω := by
            by_contra hcon
            have h2 : {t : ℝ≥0 | n + 1 ≤ N x t ω} = ∅ :=
              Set.eq_empty_of_forall_notMem fun t ht => hcon ⟨t, ht⟩
            rw [poissonHitTime, h2, NNReal.sInf_empty] at h
            exact absurd h (not_lt.2 ha)
          exact ⟨h1, ((lt_hitTime_iff (hmono x ω) (hrc x ω) h1).1 ⟨a, ha⟩).1 h⟩
        · rintro ⟨h1, h2⟩
          exact ((lt_hitTime_iff (hmono x ω) (hrc x ω) h1).1 ⟨a, ha⟩).2 h2
      rw [this]
      exact hE.inter (hNc _ measurableSet_Iio)
  have hm : ∀ x, Measurable (poissonHitTime (N x) (n + 1)) := fun x =>
    (hcm x).mono (hpath x).comap_le le_rfl
  refine ⟨hm, ?_, fun x => ?_⟩
  · rw [iIndepFun_iff_iIndep] at hind ⊢
    exact iIndep_of_iIndep_of_le hind fun x => (hcm x).comap_le
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw' : (0 : ℝ) < w x := hw x
    have hp := isProbabilityMeasure_gammaMeasure hn hw'
    have hp' : IsProbabilityMeasure (P.map (poissonHitTime (N x) (n + 1))) :=
      inferInstance
    have htail : ∀ a : ℝ, P.map (poissonHitTime (N x) (n + 1)) (Set.Ioi a) =
        gammaMeasure ((n : ℝ) + 1) (w x) (Set.Ioi a) := by
      intro a
      rw [gammaMeasure_Ioi n hw', Measure.map_apply (hm x) measurableSet_Ioi]
      rcases lt_or_ge a 0 with ha | ha
      · have h1 : poissonHitTime (N x) (n + 1) ⁻¹' Set.Ioi a = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
          exact ha.trans_le (NNReal.coe_nonneg _)
        have h2 : erlangSurvival n (w x : ℝ) a = 1 := by
          simp [erlangSurvival, max_eq_right ha.le, erlangSum, Finset.sum_range_succ']
        rw [h1, h2, measure_univ, ENNReal.ofReal_one]
      · have h3 := poisson_survival (hN x ⟨a, ha⟩) _ (hlaw x ⟨a, ha⟩) n
        have h4 : erlangSurvival n (w x : ℝ) a =
            Real.exp (-((w x * ⟨a, ha⟩ : ℝ≥0) : ℝ)) *
              erlangSum n ((w x * ⟨a, ha⟩ : ℝ≥0) : ℝ) := by
          rw [erlangSurvival, max_eq_left ha]
          rfl
        rw [h4, ← h3]
        refine measure_congr ?_
        filter_upwards [poisson_reaches (hN x) (hw x) (hlaw x) n] with ω hω
        exact propext ((lt_hitTime_iff (hmono x ω) (hrc x ω) hω).1 ⟨a, ha⟩)
    refine Measure.eq_of_cdf _ _ ?_
    ext a
    rw [cdf_eq_real, cdf_eq_real]
    have h5 : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ.real (Set.Iic a) =
        1 - μ.real (Set.Ioi a) := fun μ _ => by
      rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
    rw [h5 _ hp', h5 _ hp, Measure.real, htail a]
    rfl

/-- **The Poisson race with an arbitrary boundary.** The processes are independent and have Poisson
marginals with intensities `w x`, and the agent chooses the option whose process reaches `n + 1`
first. The conditional choice probabilities are `erlangShare n w`. -/
theorem poissonRace {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) {w : A → ℝ≥0}
    (hw : ∀ x, 0 < w x) (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) (n : ℕ) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice (fun x => poissonHitTime (N x) (n + 1)) χ) :
    IsChoiceGiven (raceLaw P (fun x => poissonHitTime (N x) (n + 1)) χ)
      (erlangShare n fun x => (w x : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := hitTime_law hN hmono hrc hw hlaw hind n
  exact erlangRace n (fun x => hw x) h1 h2 h3 hχ hrace

/-- **Example 9.14 (Eureka Moment)** (Strzalecki, p. 132). The evidence for `x` is a Poisson process
with intensity `e^(v x)`, independent across options, and the agent stops the first time one of the
processes reaches the value 1 and picks the corresponding option. Then the joint distribution of
choice and time is a product measure, the choice probabilities are logit at every time, and the
response time is exponential with parameter `∑ e^(v y)`. -/
theorem example_9_14 {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) (v : A → ℝ)
    (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (⟨Real.exp (v x), (Real.exp_pos _).le⟩ * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) {χ : Ω → A} (hχ : Measurable χ)
    (hrace : IsRaceChoice (fun x => poissonHitTime (N x) 1) χ) :
    raceLaw P (fun x => poissonHitTime (N x) 1) χ =
        (choiceLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ)).prod
          (timeLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ)) ∧
      (∀ x, (choiceLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ)).real {x} =
        Real.exp (v x) / ∑ y, Real.exp (v y)) ∧
      timeLaw (raceLaw P (fun x => poissonHitTime (N x) 1) χ) = expMeasure (∑ y, Real.exp (v y)) ∧
      IsChoiceGiven (raceLaw P (fun x => poissonHitTime (N x) 1) χ)
        fun _ x => Real.exp (v x) / ∑ y, Real.exp (v y) := by
  obtain ⟨h1, h2, h3⟩ := hitTime_law hN hmono hrc (fun x => Real.exp_pos (v x)) hlaw hind 0
  refine calculation_A_9_1 (fun x => Real.exp_pos (v x)) h1 h2 (fun x => ?_) hχ hrace
  rw [h3, expMeasure, Nat.cast_zero, zero_add]
  rfl

/-! ## Footnote 17 -/

/-- The ratio of two partial sums of the exponential series is increasing in time. -/
theorem erlangSum_cross (n : ℕ) {a c t t' : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (ht : 0 ≤ t)
    (htt : t ≤ t') :
    erlangSum n (a * t) * erlangSum n (c * t') ≤ erlangSum n (a * t') * erlangSum n (c * t) ∧
      (c < a → t < t' → n ≠ 0 →
        erlangSum n (a * t) * erlangSum n (c * t') <
          erlangSum n (a * t') * erlangSum n (c * t)) := by
  have ha : 0 ≤ a := hc.trans hca
  have ht' : 0 ≤ t' := ht.trans htt
  set F : ℕ → ℕ → ℝ := fun i j => ((a * t') ^ i / (i ! : ℝ)) * ((c * t) ^ j / (j ! : ℝ)) -
    ((a * t) ^ i / (i ! : ℝ)) * ((c * t') ^ j / (j ! : ℝ)) with hF
  have hS : erlangSum n (a * t') * erlangSum n (c * t) -
      erlangSum n (a * t) * erlangSum n (c * t') =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), F i j := by
    simp only [erlangSum, Finset.sum_mul_sum, hF, Finset.sum_sub_distrib]
  have hS2 : 2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), F i j =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (F i j + F j i) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i), two_mul]
  have hFF : ∀ i j, F i j + F j i = (a ^ i * c ^ j - a ^ j * c ^ i) *
      (t' ^ i * t ^ j - t ^ i * t' ^ j) / ((i ! : ℝ) * (j ! : ℝ)) := by
    intro i j
    simp only [hF, mul_pow]
    field_simp
    ring
  -- the two differences have the same sign
  have hsign : ∀ {p q : ℝ}, 0 ≤ q → q ≤ p → ∀ {i j : ℕ}, j ≤ i →
      0 ≤ p ^ i * q ^ j - p ^ j * q ^ i := by
    intro p q hq hqp i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h1 : q ^ k ≤ p ^ k := pow_le_pow_left₀ hq hqp k
    have h2 : p ^ (j + k) * q ^ j - p ^ j * q ^ (j + k) = p ^ j * q ^ j * (p ^ k - q ^ k) := by
      ring
    rw [h2]
    exact mul_nonneg (mul_nonneg (pow_nonneg (hq.trans hqp) _) (pow_nonneg hq _))
      (sub_nonneg.2 h1)
  have hFF0 : ∀ i j, 0 ≤ F i j + F j i := by
    intro i j
    rw [hFF]
    refine div_nonneg ?_ (by positivity)
    rcases le_total j i with h | h
    · have h1 := hsign hc hca h
      have h2 := hsign ht htt h
      refine mul_nonneg h1 ?_
      linarith [mul_comm (t' ^ j) (t ^ i)]
    · have h1 := hsign hc hca h
      have h2 := hsign ht htt h
      refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
      linarith [mul_comm (t' ^ j) (t ^ i), mul_comm (t' ^ i) (t ^ j)]
  constructor
  · have : 0 ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (F i j + F j i) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hFF0 i j
    linarith
  · intro hca' htt' hn
    have h10 : 0 < F 1 0 + F 0 1 := by
      rw [hFF]
      simp only [pow_one, pow_zero, mul_one, one_mul, Nat.factorial_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact mul_pos (sub_pos.2 hca') (sub_pos.2 htt')
    have h1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    have : 0 < ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (F i j + F j i) :=
      Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hFF0 i j)
        ⟨1, h1, Finset.sum_pos' (fun j _ => hFF0 1 j) ⟨0, h0, h10⟩⟩
    linarith

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- In the race to `n + 1 > 1` the probability of choosing the option with the highest intensity is
strictly decreasing in time, if not all intensities are equal. -/
theorem erlangShare_strictAntiOn {n : ℕ} (hn : n ≠ 0) {w : A → ℝ} (hw : ∀ x, 0 < w x) {x : A}
    (hbest : ∀ y, w y ≤ w x) (hne : ∃ y, w y < w x) :
    StrictAntiOn (fun t => erlangShare n w t x) (Set.Ici 0) := by
  intro t ht t' ht' htt
  have ht0 : (0 : ℝ) ≤ t := ht
  have ht0' : (0 : ℝ) ≤ t' := ht'
  have hE : ∀ z {s : ℝ}, 0 ≤ s → 0 < erlangSum n (w z * s) := fun z s hs =>
    erlangSum_pos n (mul_nonneg (hw z).le hs)
  have hpos : ∀ {s : ℝ}, 0 ≤ s → ∀ z, 0 < w z ^ (n + 1) / erlangSum n (w z * s) := fun hs z =>
    div_pos (pow_pos (hw z) _) (hE z hs)
  have hsum : ∀ {s : ℝ}, 0 ≤ s → 0 < ∑ z, w z ^ (n + 1) / erlangSum n (w z * s) := fun hs =>
    Finset.sum_pos (fun z _ => hpos hs z) ⟨x, Finset.mem_univ x⟩
  simp only [erlangShare, max_eq_left ht0, max_eq_left ht0']
  rw [div_lt_div_iff₀ (hsum ht0') (hsum ht0), Finset.mul_sum, Finset.mul_sum]
  have hterm : ∀ z, (w x ^ (n + 1) / erlangSum n (w x * t') *
        (w z ^ (n + 1) / erlangSum n (w z * t)) ≤
      w x ^ (n + 1) / erlangSum n (w x * t) * (w z ^ (n + 1) / erlangSum n (w z * t'))) ∧
      (w z < w x → w x ^ (n + 1) / erlangSum n (w x * t') *
        (w z ^ (n + 1) / erlangSum n (w z * t)) <
      w x ^ (n + 1) / erlangSum n (w x * t) * (w z ^ (n + 1) / erlangSum n (w z * t'))) := by
    intro z
    have h1 := erlangSum_cross n (hw z).le (hbest z) ht0 htt.le
    have hnum : 0 < w x ^ (n + 1) * w z ^ (n + 1) := mul_pos (pow_pos (hw x) _) (pow_pos (hw z) _)
    have hd1 := mul_pos (hE x ht0') (hE z ht0)
    have hd2 := mul_pos (hE x ht0) (hE z ht0')
    rw [div_mul_div_comm, div_mul_div_comm]
    exact ⟨div_le_div_of_nonneg_left hnum.le hd2 h1.1,
      fun h => div_lt_div_of_pos_left hnum hd2 (h1.2 h htt hn)⟩
  obtain ⟨y, hy⟩ := hne
  exact Finset.sum_lt_sum (fun z _ => (hterm z).1) ⟨y, Finset.mem_univ y, (hterm y).2 hy⟩

omit [Fintype A] in
/-- **Footnote 17** (Strzalecki, p. 132): if the boundary in Example 9.14 is `n + 1 > 1` and not
all options have the same intensity, accuracy is strictly decreasing: there is a version `κ` of the
conditional choice probabilities for which the probability `κ t x` of the best option `x` is
strictly decreasing in the response time `t`. -/
theorem footnote_17 [Finite A] {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) (hmono : ∀ x ω, Monotone fun t => N x t ω)
    (hrc : ∀ x ω t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t) (v : A → ℝ)
    (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (⟨Real.exp (v x), (Real.exp_pos _).le⟩ * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) {n : ℕ} (hn : n ≠ 0) {χ : Ω → A}
    (hχ : Measurable χ) (hrace : IsRaceChoice (fun x => poissonHitTime (N x) (n + 1)) χ) :
    ∃ κ : ℝ → A → ℝ, IsChoiceGiven (raceLaw P (fun x => poissonHitTime (N x) (n + 1)) χ) κ ∧
      ∀ x, (∀ y, v y ≤ v x) → (∃ y, v y < v x) →
        StrictAntiOn (fun t => κ t x) (Set.Ici 0) := by
  have := Fintype.ofFinite A
  exact ⟨_, poissonRace hN hmono hrc (fun x => Real.exp_pos (v x)) hlaw hind n hχ hrace,
    fun _ hx ⟨y, hy⟩ => erlangShare_strictAntiOn hn (fun z => Real.exp_pos (v z))
      (fun z => Real.exp_le_exp.2 (hx z)) ⟨y, Real.exp_lt_exp.2 hy⟩⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **Appendix A.9.1**, first step (Strzalecki, p. 174): at each time the sum of the processes has a
Poisson law, with mean `(∑ w x) t`. -/
theorem calculation_A_9_1_sum {P : Measure Ω} [IsProbabilityMeasure P] {N : A → ℝ≥0 → Ω → ℕ}
    (hN : ∀ x t, Measurable (N x t)) {w : A → ℝ≥0}
    (hlaw : ∀ x t, P.map (N x t) = poissonMeasure (w x * t))
    (hind : iIndepFun (fun x ω t => N x t ω) P) (t : ℝ≥0) :
    P.map (fun ω => ∑ x, N x t ω) = poissonMeasure ((∑ x, w x) * t) := by
  classical
  have hind' : iIndepFun (fun x => N x t) P :=
    hind.comp (fun _ g => g t) fun _ => measurable_pi_apply t
  have key : ∀ s : Finset A, HasLaw (∑ x ∈ s, N x t) (poissonMeasure ((∑ x ∈ s, w x) * t)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by fun_prop, ?_⟩
      have h0 : (∑ x ∈ (∅ : Finset A), N x t) = fun _ => 0 := by simp; rfl
      rw [h0, Measure.map_const, measure_univ, one_smul, Finset.sum_empty, zero_mul]
      refine Measure.ext_of_singleton fun k => ?_
      rw [poissonMeasure_singleton]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [hk.ne', hk.ne]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul]
      have h1 := (hind'.indepFun_finsetSum_of_notMem (fun x => hN x t) ha).symm
      exact h1.hasLaw_add_poissonMeasure ⟨(hN a t).aemeasurable, hlaw a t⟩ ih
  have h1 := (key Finset.univ).map_eq
  rw [← h1]
  congr 1
  funext ω
  exact (Finset.sum_apply ω _ _).symm

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **Appendix A.9.1**, second step (Strzalecki, p. 174): the agent stops the first time that the
sum of the processes reaches the value 1. This holds for all paths on which every process reaches
the value 1. -/
theorem calculation_A_9_1_first {Ω : Type*} {N : A → ℝ≥0 → Ω → ℕ} {χ : Ω → A}
    (hrace : IsRaceChoice (fun x => poissonHitTime (N x) 1) χ) {ω : Ω}
    (hmono : ∀ x, Monotone fun t => N x t ω)
    (hrc : ∀ x t, ContinuousWithinAt (fun t => N x t ω) (Set.Ici t) t)
    (hreach : ∀ x, ∃ t, 1 ≤ N x t ω) :
    poissonHitTime (fun t ω => ∑ x, N x t ω) 1 ω = poissonHitTime (N (χ ω)) 1 ω := by
  have h1 := (lt_hitTime_iff (hmono (χ ω)) (hrc (χ ω)) (hreach (χ ω))).2
  have h2 : 1 ≤ ∑ x, N x (sInf {t : ℝ≥0 | 1 ≤ N (χ ω) t ω}) ω :=
    h1.trans (Finset.single_le_sum (f := fun x => N x (sInf {t : ℝ≥0 | 1 ≤ N (χ ω) t ω}) ω)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (χ ω)))
  refine le_antisymm (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h2)) ?_
  refine NNReal.coe_le_coe.2 (le_csInf ⟨_, h2⟩ fun t ht => ?_)
  have h3 : ∃ x, 1 ≤ N x t ω := by
    by_contra hcon
    have h4 : ∑ x, N x t ω = 0 := Finset.sum_eq_zero fun x _ => by
      by_contra h5
      exact hcon ⟨x, Nat.one_le_iff_ne_zero.2 h5⟩
    have h6 : 1 ≤ ∑ x, N x t ω := ht
    omega
  obtain ⟨x, hx⟩ := h3
  have h4 : poissonHitTime (N (χ ω)) 1 ω ≤ (t : ℝ) :=
    (hrace ω x).trans (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hx))
  exact NNReal.coe_le_coe.1 h4

/-- The mean of an exponential law. -/
theorem integral_expMeasure {r : ℝ} (hr : 0 < r) : ∫ t, t ∂(expMeasure r) = 1 / r := by
  have h0 : ∫ t, t ∂(expMeasure r) = ∫ t in Set.Ioi 0, t * (r * Real.exp (-(r * t))) := by
    unfold expMeasure gammaMeasure gammaPDF
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_gammaPDFReal 1 r).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with t ht
    have ht' : t ≠ 0 := ht
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr t), smul_eq_mul]
    rcases lt_or_gt_of_ne ht' with h | h
    · rw [Set.indicator_of_notMem (fun h1 : t ∈ Set.Ioi 0 => absurd h1 (not_lt.2 h.le))]
      simp only [gammaPDFReal, not_le.2 h, ↓reduceIte, zero_mul]
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from h)]
      have := gammaPDFReal_nat 0 (w := r) h.le
      rw [Nat.cast_zero, zero_add] at this
      rw [this]
      simp
      ring
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t => -((t + 1 / r) * Real.exp (-(r * t))))
      (t * (r * Real.exp (-(r * t)))) t := by
    intro t _
    have h1 : HasDerivAt (fun u => r * u) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have h2 := (((hasDerivAt_id t).add_const (1 / r)).mul h1.fun_neg.exp).neg
    refine h2.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hlim : Tendsto (fun t => -((t + 1 / r) * Real.exp (-(r * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => r * u) atTop atTop := tendsto_id.const_mul_atTop hr
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).comp h1
    have h3 := (h2.mul_const (1 / r)).neg
    simp only [add_zero, zero_mul, neg_zero] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp_apply, pow_one, pow_zero, one_mul]
    field_simp
  rw [h0, integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t ht => ?_) hlim]
  · simp
  · have : (0 : ℝ) < t := ht
    positivity

/-- **Footnote 17**, second claim (Strzalecki, pp. 132-133): in Example 9.14 adding options reduces
the expected response time, which is `1 / ∑ e^(v y)`. -/
theorem footnote_17_more_options {X : Type*} (v : X → ℝ) {B C : Finset X}
    (hB : B.Nonempty) (hBC : B ⊂ C) :
    ∫ t, t ∂(expMeasure (∑ y ∈ C, Real.exp (v y))) <
      ∫ t, t ∂(expMeasure (∑ y ∈ B, Real.exp (v y))) := by
  classical
  have h1 : 0 < ∑ y ∈ B, Real.exp (v y) := Finset.sum_pos (fun y _ => Real.exp_pos _) hB
  obtain ⟨z, hz, hz'⟩ := Finset.exists_of_ssubset hBC
  have h2 : ∑ y ∈ B, Real.exp (v y) < ∑ y ∈ C, Real.exp (v y) :=
    Finset.sum_lt_sum_of_subset hBC.1 hz hz' (Real.exp_pos _) fun y _ _ => (Real.exp_pos _).le
  rw [integral_expMeasure h1, integral_expMeasure (h1.trans h2)]
  exact one_div_lt_one_div_of_lt h1 h2

end Strzalecki.ResponseTimes
