/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.BayesianCoin
import Mathlib.Probability.Moments.Variance

/-!
# Conditional independence and the gambler's fallacy

Gilboa, Sections 6.3.1 and 6.3.2 (pp. 61-63). Given the parameter the tosses are independent; when
the parameter is not known they are not. This module proves

* that two tosses are uncorrelated only when the prior is concentrated in one point;
* that the average of the tosses converges to the parameter, and so not to any fixed number unless
  the prior is concentrated in one point;
* that nothing is learnt from past tosses of a known coin, whereas for an unknown coin every red
  makes a further red more likely: the wheel "would be biased toward red, not black";
* that mistakes are diluted, not corrected: after `n` reds of a fair wheel the expected excess of
  reds stays `n`, and the frequency of reds still converges to one half.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory ProbabilityTheory

/-- The `n`-th moment of the prior. -/
noncomputable def priorMoment (ν : Measure unitInterval) (n : ℕ) : ℝ := ∫ p, (p : ℝ) ^ n ∂ν

theorem integrable_unitInterval (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {f : unitInterval → ℝ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun p ↦ hC p (Set.mem_univ p))

/-- Conditional probabilities as real numbers. -/
theorem cond_real_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) :
    (cond P s).real t = (P.real s)⁻¹ * P.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

/-- The probability of `n` successes in the first `n` tosses is the `n`-th moment of the prior. -/
theorem all_successes_prob (ν : Measure unitInterval) [IsProbabilityMeasure ν] (n : ℕ) :
    (bayesModel ν).real (sampleEvent (fun _ ↦ true) n) = priorMoment ν n := by
  rw [sampleEvent, claim_6_3_1_joint_formula ν MeasurableSet.univ, Measure.restrict_univ]
  simp [coinWeight, priorMoment]

/-- The event that toss `i` is a success, in the joint model. -/
def successEvent (i : ℕ) : Set (unitInterval × (ℕ → Bool)) := Set.univ ×ˢ {ω | ω i = true}

theorem measurableSet_toss (i : ℕ) (b : Bool) : MeasurableSet {ω : ℕ → Bool | ω i = b} :=
  (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) i) (measurableSet_singleton b)

theorem measurableSet_successEvent (i : ℕ) : MeasurableSet (successEvent i) :=
  MeasurableSet.univ.prod (measurableSet_toss i true)

theorem coinMeasure_two_tosses (p : unitInterval) {i j : ℕ} (hij : i ≠ j) :
    (coinMeasure p).real ({ω | ω i = true} ∩ {ω | ω j = true}) = (p : ℝ) ^ 2 := by
  have h : ({ω | ω i = true} ∩ {ω | ω j = true} : Set (ℕ → Bool)) =
      Set.pi (({i, j} : Finset ℕ) : Set ℕ) fun _ ↦ {true} := by
    ext ω
    simp
  rw [h, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod, Finset.prod_pair hij, ← measureReal_def, bernoulli_real_singleton]
  simp [coinWeight, sq]

theorem coinMeasure_toss (p : unitInterval) (i : ℕ) (b : Bool) :
    (coinMeasure p).real {ω | ω i = b} = coinWeight p b := by
  have h : ({ω | ω i = b} : Set (ℕ → Bool)) =
      Set.pi (({i} : Finset ℕ) : Set ℕ) fun _ ↦ {b} := by
    ext ω
    simp
  rw [h, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod, Finset.prod_singleton, ← measureReal_def, bernoulli_real_singleton]

/-- **Independent only given the parameter** (Gilboa, pp. 62-63). In the joint model the covariance
of two tosses is the variance of the prior. -/
theorem claim_6_3_2_covariance (ν : Measure unitInterval) [IsProbabilityMeasure ν] {i j : ℕ}
    (hij : i ≠ j) :
    (bayesModel ν).real (successEvent i ∩ successEvent j) -
        (bayesModel ν).real (successEvent i) * (bayesModel ν).real (successEvent j) =
      variance (fun p : unitInterval ↦ (p : ℝ)) ν := by
  have h1 : ∀ i, (bayesModel ν).real (successEvent i) = ∫ p, (p : ℝ) ∂ν := by
    intro i
    rw [successEvent, bayesModel_real_prod ν MeasurableSet.univ (measurableSet_toss i true),
      Measure.restrict_univ]
    simp [coinMeasure_toss, coinWeight]
  have h2 : (bayesModel ν).real (successEvent i ∩ successEvent j) = ∫ p, (p : ℝ) ^ 2 ∂ν := by
    rw [successEvent, successEvent, ← Set.prod_inter, bayesModel_real_prod ν MeasurableSet.univ
      ((measurableSet_toss i true).inter (measurableSet_toss j true)), Measure.restrict_univ]
    simp only [coinMeasure_two_tosses _ hij]
  rw [h1, h1, h2, variance_eq_sub (memLp_two_iff_integrable_sq
    continuous_subtype_val.aestronglyMeasurable |>.2
      (integrable_unitInterval ν (continuous_subtype_val.pow 2)))]
  simp [sq]

/-- **When are the tosses independent?** (Gilboa, p. 63). Two tosses are independent events in the
joint model exactly when the prior is concentrated in one point, that is, when `p` is known. -/
theorem claim_6_3_2_independent_iff_known (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {i j : ℕ} (hij : i ≠ j) :
    (bayesModel ν).real (successEvent i ∩ successEvent j) =
        (bayesModel ν).real (successEvent i) * (bayesModel ν).real (successEvent j) ↔
      ∃ q : unitInterval, ν = Measure.dirac q := by
  have hL : MemLp (fun p : unitInterval ↦ (p : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq continuous_subtype_val.aestronglyMeasurable).2
      (integrable_unitInterval ν (continuous_subtype_val.pow 2))
  rw [← sub_eq_zero, claim_6_3_2_covariance ν hij]
  constructor
  · intro h0
    have h := ae_eq_integral_of_variance_eq_zero hL h0
    obtain ⟨q, hq⟩ := h.exists
    refine ⟨q, ?_⟩
    have h1 : ∀ᵐ p ∂ν, p = q := by
      filter_upwards [h] with p hp
      exact Subtype.ext (hp.trans hq.symm)
    calc ν = ν.map id := Measure.map_id.symm
      _ = ν.map fun _ ↦ q := Measure.map_congr h1
      _ = Measure.dirac q := by simp
  · rintro ⟨q, rfl⟩
    rw [variance_eq_sub hL]
    simp

/-- **The average converges to the unknown parameter** (Gilboa, p. 61): almost surely in the joint
model the frequency of successes has the limit `p`. -/
theorem claim_6_3_1_average_converges_to_parameter (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] : ∀ᵐ x ∂bayesModel ν, HasFrequency x.2 x.1 := by
  have := coinKernel_isMarkov
  have hbit : Measurable bitReal := measurable_of_countable _
  have hm : MeasurableSet {x : unitInterval × (ℕ → Bool) | HasFrequency x.2 x.1} := by
    have h := measurableSet_tendsto_fun (l := atTop)
      (f := fun (n : ℕ) (x : unitInterval × (ℕ → Bool)) ↦
        (∑ i ∈ Finset.range n, bitReal (x.2 i)) / n) (g := fun x ↦ (x.1 : ℝ))
      (fun n ↦ (Finset.measurable_sum _ fun i _ ↦
        hbit.comp ((measurable_pi_apply i).comp measurable_snd)).div_const _)
      (measurable_subtype_coe.comp measurable_fst)
    exact h
  rw [bayesModel, Measure.ae_compProd_iff hm]
  exact Eventually.of_forall fun p ↦ claim_4_1_2_law_of_large_numbers p

/-- **The law of large numbers does not apply when `p` is unknown** (Gilboa, p. 62). The probability
that the frequency of successes converges to the number `q` is the prior probability of `q`. So the
frequency converges almost surely to one number only if the prior is concentrated there. -/
theorem claim_6_3_2_no_constant_limit (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    (q : unitInterval) :
    bayesModel ν {x | HasFrequency x.2 q} = ν {q} := by
  have hfst : (bayesModel ν).fst = ν := by
    have := coinKernel_isMarkov
    exact Measure.fst_compProd ν coinKernel
  have h : ({x | HasFrequency x.2 q} : Set (unitInterval × (ℕ → Bool))) =ᵐ[bayesModel ν]
      Prod.fst ⁻¹' {q} := by
    filter_upwards [claim_6_3_1_average_converges_to_parameter ν] with x hx
    refine propext ⟨fun h1 ↦ Subtype.ext (hx.unique h1), fun h1 ↦ ?_⟩
    have h2 : x.1 = q := h1
    exact h2 ▸ hx
  rw [measure_congr h, ← Measure.fst_apply (measurableSet_singleton q), hfst]

/-- **Nothing to learn about a known coin** (Gilboa, p. 63). If `p` is known, the probability of a
success in any later toss is `p` whatever the first `n` results were. -/
theorem claim_6_3_2_known_coin (p : unitInterval) (w : ℕ → Bool) {n j : ℕ} (hj : n ≤ j)
    (hw : (coinMeasure p).real (cylinderOf w n) ≠ 0) :
    (cond (coinMeasure p) (cylinderOf w n)).real {ω | ω j = true} = p := by
  classical
  have hinter : cylinderOf w n ∩ {ω | ω j = true} =
      Set.pi ((insert j (Finset.range n) : Finset ℕ) : Set ℕ)
        fun i ↦ {if i = j then true else w i} := by
    ext ω
    simp only [cylinderOf, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_range, Set.insert_pi, Set.mem_pi, Set.mem_Iio, Set.mem_singleton_iff, ite_true]
    rw [and_comm]
    refine and_congr Iff.rfl (forall₂_congr fun i hi ↦ ?_)
    rw [ite_eq_right (by omega)]
  have h1 : (coinMeasure p).real (cylinderOf w n ∩ {ω | ω j = true}) =
      p * (coinMeasure p).real (cylinderOf w n) := by
    rw [hinter, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
      ENNReal.toReal_prod, Finset.prod_insert (by simp; omega), ← measureReal_def,
      bernoulli_real_singleton, claim_4_1_2_cylinder]
    congr 1
    · simp [coinWeight]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← measureReal_def, bernoulli_real_singleton,
        ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
  rw [cond_real_eq _ (measurableSet_cylinderOf w n), h1]
  field_simp

/-- The probability of a success in toss `n + 1` after `n` successes in the first `n` tosses. -/
noncomputable def successAfterRun (ν : Measure unitInterval) (n : ℕ) : ℝ :=
  (cond (bayesModel ν) (sampleEvent (fun _ ↦ true) n)).real (successEvent n)

theorem successAfterRun_eq (ν : Measure unitInterval) [IsProbabilityMeasure ν] (n : ℕ) :
    successAfterRun ν n = priorMoment ν (n + 1) / priorMoment ν n := by
  have h : sampleEvent (fun _ ↦ true) n ∩ successEvent n = sampleEvent (fun _ ↦ true) (n + 1) := by
    rw [sampleEvent, successEvent, ← Set.prod_inter, sampleEvent]
    congr 1
    ext ω
    simp only [cylinderOf, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · exact fun h ↦ ⟨fun i hi ↦ h i (by omega), h n (by omega)⟩
  rw [successAfterRun, cond_real_eq _ (measurableSet_sampleEvent _ n), h, all_successes_prob,
    all_successes_prob, div_eq_inv_mul]

/-- The inequality between moments behind learning from a run. -/
theorem priorMoment_logConvex (ν : Measure unitInterval) [IsProbabilityMeasure ν] (n : ℕ)
    (hn : 0 < priorMoment ν n) :
    priorMoment ν (n + 1) ^ 2 ≤ priorMoment ν n * priorMoment ν (n + 2) := by
  set a := priorMoment ν n
  set b := priorMoment ν (n + 1)
  have hi : ∀ k : ℕ, Integrable (fun p : unitInterval ↦ (p : ℝ) ^ k) ν := fun k ↦
    integrable_unitInterval ν (continuous_subtype_val.pow k)
  have h0 : 0 ≤ ∫ p : unitInterval, (p : ℝ) ^ n * (p * a - b) ^ 2 ∂ν :=
    integral_nonneg fun p ↦ mul_nonneg (pow_nonneg p.2.1 n) (sq_nonneg _)
  have h1 : ∫ p : unitInterval, (p : ℝ) ^ n * (p * a - b) ^ 2 ∂ν =
      a ^ 2 * priorMoment ν (n + 2) - 2 * a * b * b + b ^ 2 * a := by
    have h2 : (fun p : unitInterval ↦ (p : ℝ) ^ n * (p * a - b) ^ 2) = fun p : unitInterval ↦
        a ^ 2 * (p : ℝ) ^ (n + 2) - 2 * a * b * (p : ℝ) ^ (n + 1) + b ^ 2 * (p : ℝ) ^ n := by
      funext p
      ring
    have h3 : Integrable (fun p : unitInterval ↦
        a ^ 2 * (p : ℝ) ^ (n + 2) - 2 * a * b * (p : ℝ) ^ (n + 1)) ν :=
      ((hi _).const_mul _).sub ((hi _).const_mul _)
    rw [h2, integral_add h3 ((hi _).const_mul _),
      integral_sub ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul]
    rfl
  rw [h1] at h0
  nlinarith

theorem priorMoment_pos {ν : Measure unitInterval} [IsProbabilityMeasure ν] (hν : ν ≠ .dirac 0)
    (n : ℕ) : 0 < priorMoment ν n := by
  refine lt_of_le_of_ne (integral_nonneg fun p ↦ pow_nonneg p.2.1 n) fun h ↦ hν ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun p : unitInterval ↦ pow_nonneg p.2.1 n)
    (integrable_unitInterval ν (continuous_subtype_val.pow n))).1 h.symm
  have h2 : ∀ᵐ p ∂ν, p = 0 := by
    filter_upwards [h1] with p hp
    exact Subtype.ext (eq_zero_of_pow_eq_zero hp)
  calc ν = ν.map id := Measure.map_id.symm
    _ = ν.map fun _ ↦ 0 := Measure.map_congr h2
    _ = Measure.dirac 0 := by simp

/-- **A run of reds makes red more likely** (Gilboa, p. 63). When the wheel may be biased, the
probability of a further red never falls as the run of reds grows, so it is at least the prior
probability of red. Black is never "due". The only prior excluded is certainty that red is
impossible, under which there is no such run. -/
theorem claim_6_3_2_run_raises_probability {ν : Measure unitInterval} [IsProbabilityMeasure ν]
    (hν : ν ≠ .dirac 0) :
    Monotone (successAfterRun ν) ∧ successAfterRun ν 0 = ∫ p, (p : ℝ) ∂ν ∧
      ∀ n, ∫ p, (p : ℝ) ∂ν ≤ successAfterRun ν n := by
  have hmono : Monotone (successAfterRun ν) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [successAfterRun_eq, successAfterRun_eq, div_le_div_iff₀ (priorMoment_pos hν _)
      (priorMoment_pos hν _), ← sq, mul_comm]
    exact priorMoment_logConvex ν n (priorMoment_pos hν n)
  have h0 : successAfterRun ν 0 = ∫ p, (p : ℝ) ∂ν := by
    rw [successAfterRun_eq]
    simp [priorMoment]
  exact ⟨hmono, h0, fun n ↦ h0 ▸ hmono (Nat.zero_le n)⟩

/-- **Strict learning** (Gilboa, p. 63). If the parameter is not known for sure, a run of at least
one red makes the next red strictly more likely than it was before the observations. -/
theorem claim_6_3_2_strict_learning {ν : Measure unitInterval} [IsProbabilityMeasure ν]
    (hν : ∀ q, ν ≠ .dirac q) {n : ℕ} (hn : 1 ≤ n) :
    ∫ p, (p : ℝ) ∂ν < successAfterRun ν n := by
  have h1 := claim_6_3_2_run_raises_probability (hν 0)
  refine lt_of_lt_of_le ?_ (h1.1 hn)
  have hL : MemLp (fun p : unitInterval ↦ (p : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq continuous_subtype_val.aestronglyMeasurable).2
      (integrable_unitInterval ν (continuous_subtype_val.pow 2))
  have hvar : 0 < variance (fun p : unitInterval ↦ (p : ℝ)) ν := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h ↦ ?_
    have h2 := (claim_6_3_2_independent_iff_known ν (i := 0) (j := 1) (by simp)).1
      (sub_eq_zero.1 ((claim_6_3_2_covariance ν (by simp)).trans h.symm))
    obtain ⟨q, hq⟩ := h2
    exact hν q hq
  rw [variance_eq_sub hL] at hvar
  rw [successAfterRun_eq, lt_div_iff₀ (priorMoment_pos (hν 0) 1)]
  simp only [priorMoment, pow_one, Nat.reduceAdd]
  simp only [Pi.pow_apply] at hvar
  linarith

/-- The excess of successes over failures in the first `n` tosses. -/
noncomputable def excess (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (2 * bitReal (ω i) - 1)

/-- **Mistakes are not corrected; they are diluted** (Gilboa, p. 63). After `n` reds of a fair
wheel, the expected excess of reds over blacks after `m` more rounds is still `n`, and nevertheless
the frequency of reds converges to one half almost surely. -/
theorem claim_6_3_2_diluted_not_corrected (p : unitInterval) (hp : (p : ℝ) = 1 / 2) (n : ℕ) :
    (∀ m, ∫ ω, excess ω (n + m) ∂cond (coinMeasure p) (cylinderOf (fun _ ↦ true) n) = n) ∧
      ∀ᵐ ω ∂cond (coinMeasure p) (cylinderOf (fun _ ↦ true) n), HasFrequency ω (1 / 2) := by
  have hbit : Measurable bitReal := measurable_of_countable _
  set C := cylinderOf (fun _ ↦ true) n with hC
  have hCpos : (coinMeasure p).real C ≠ 0 := by
    rw [hC, claim_4_1_2_cylinder]
    simp [coinWeight, hp]
  have hC0 : coinMeasure p C ≠ 0 := fun h ↦ hCpos (by simp [measureReal_def, h])
  have hP := cond_isProbabilityMeasure hC0
  constructor
  · intro m
    have hint : ∀ i, Integrable (fun ω : ℕ → Bool ↦ bitReal (ω i)) (cond (coinMeasure p) C) := by
      intro i
      refine Integrable.of_bound (hbit.comp (measurable_pi_apply i)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      cases ω i <;> simp [bitReal]
    have hval : ∀ i, ∫ ω, bitReal (ω i) ∂cond (coinMeasure p) C =
        (cond (coinMeasure p) C).real {ω | ω i = true} := by
      intro i
      rw [← integral_indicator_one (measurableSet_toss i true)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      cases h : ω i <;> simp [bitReal, Set.indicator, h]
    have hearly : ∀ i < n, (cond (coinMeasure p) C).real {ω | ω i = true} = 1 := by
      intro i hi
      have h1 : C ∩ {ω | ω i = true} = C := Set.inter_eq_left.2 fun ω hω ↦ hω i hi
      rw [cond_real_eq _ (measurableSet_cylinderOf _ n), h1, inv_mul_cancel₀ hCpos]
    simp only [excess]
    have hterm' : ∀ i, Integrable (fun ω : ℕ → Bool ↦ 2 * bitReal (ω i) - 1)
        (cond (coinMeasure p) C) := fun i ↦ ((hint i).const_mul 2).sub (integrable_const 1)
    rw [integral_finsetSum _ fun i _ ↦ hterm' i]
    have hterm : ∀ i, ∫ ω, (2 * bitReal (ω i) - 1) ∂cond (coinMeasure p) C =
        2 * (cond (coinMeasure p) C).real {ω | ω i = true} - 1 := by
      intro i
      rw [integral_sub ((hint i).const_mul 2) (integrable_const 1), integral_const_mul, hval]
      simp
    simp only [hterm]
    rw [Finset.sum_range_add, Finset.sum_congr rfl fun i hi ↦ by
      rw [hearly i (Finset.mem_range.1 hi)], Finset.sum_congr (s₁ := Finset.range m) rfl
      fun i _ ↦ by rw [claim_6_3_2_known_coin p _ (Nat.le_add_right n i) hCpos, hp]]
    norm_num
  · have h := claim_4_1_2_law_of_large_numbers p
    rw [hp] at h
    exact cond_absolutelyContinuous.ae_le h

end Gilboa.StatesEvidence
