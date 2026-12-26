/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.NormalMessages

/-!
# The Wald model

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126).

* `formula_9_2`, `formula_9_2_sum`: the posterior log odds given the message history, and given the
  running sum of the messages only;
* `claim_9_3_forced_choice`: the probability of the correct choice when the agent has to choose at
  time `t`; the book prints `√(2t) σ` where the standard deviation of the sum is `√t σ`;
* `claim_9_3_accuracy_symmetric`, `footnote_9`: when this probability increases with time;
* `theorem_9_5`, `theorem_9_5_symmetric`: Wald's theorem with a threshold `k ≥ 0`;
* `theorem_9_5_small_cost`: the threshold is positive if the cost of time is small;
* `theorem_9_5_unique`: the optimal stopping time is unique up to probability zero;
* `theorem_9_5_printed_false`: with a large cost no positive threshold is optimal.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The running sum of the messages up to time `t` (Strzalecki, p. 125). -/
def cumSignal {S : Type*} (t : ℕ) (ω : S × (ℕ → ℝ)) : ℝ := ∑ i ∈ Finset.range t, ω.2 i

theorem measurable_cumSignal {S : Type*} [MeasurableSpace S] (t : ℕ) :
    Measurable (cumSignal (S := S) t) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd

/-- The joint law of the state and the messages in the Wald model, for the prior probability `p` of
the state `ℓ`. -/
noncomputable def waldLaw (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) : Measure (Bool × (ℕ → ℝ)) :=
  iidLaw (normalPair η hσ) p

/-- The posterior log odds `L_t` as printed in (9.2) (Strzalecki, p. 125): a linear function of the
running sum. -/
noncomputable def waldLogOdds (η σ p : ℝ) (t : ℕ) (ω : Bool × (ℕ → ℝ)) : ℝ :=
  Real.log (p / (1 - p)) + cumSignal t ω * (2 * η / σ ^ 2)

theorem prod_shiftDensity (d σ : ℝ) (t : ℕ) (m : ℕ → ℝ) :
    ∏ i : Fin t, shiftDensity d σ (m i) =
      Real.exp (d * (∑ i ∈ Finset.range t, m i) / σ ^ 2 - t * (d ^ 2 / (2 * σ ^ 2))) := by
  unfold shiftDensity
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range
    (fun i => d * m i / σ ^ 2) t, ← Finset.sum_div, ← Finset.mul_sum]
  simp

/-- The odds of the two states given the history. -/
theorem belief_odds (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) :
    belief (normalPair η hσ) p t ω / (1 - belief (normalPair η hσ) p t ω) =
      p / (1 - p) * Real.exp (cumSignal t ω * (2 * η / σ ^ 2)) := by
  have hp : 0 < 1 - p := sub_pos.2 h1
  have hL : weightL (normalPair η hσ) p (history t ω) = p * Real.exp (η * cumSignal t ω / σ ^ 2 -
      t * (η ^ 2 / (2 * σ ^ 2))) := congrArg (p * ·) (prod_shiftDensity η σ t ω.2)
  have hR : weightR (normalPair η hσ) p (history t ω) = (1 - p) * Real.exp (-η * cumSignal t ω /
      σ ^ 2 - t * ((-η) ^ 2 / (2 * σ ^ 2))) := congrArg ((1 - p) * ·)
        (prod_shiftDensity (-η) σ t ω.2)
  have hL0 : 0 < weightL (normalPair η hσ) p (history t ω) := by rw [hL]; positivity
  have hR0 : 0 < weightR (normalPair η hσ) p (history t ω) := by rw [hR]; positivity
  have e : belief (normalPair η hσ) p t ω / (1 - belief (normalPair η hσ) p t ω) =
      weightL (normalPair η hσ) p (history t ω) / weightR (normalPair η hσ) p (history t ω) := by
    have hs := (add_pos hL0 hR0).ne'
    have h2 : 1 - belief (normalPair η hσ) p t ω = weightR (normalPair η hσ) p (history t ω) /
        (weightL (normalPair η hσ) p (history t ω) +
          weightR (normalPair η hσ) p (history t ω)) := by
      unfold belief posterior
      field_simp
      ring
    rw [h2]
    unfold belief posterior
    exact div_div_div_cancel_right₀ hs _ _
  rw [e, hL, hR, mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- The log odds of the belief are the printed linear function of the running sum. -/
theorem logOdds_eq (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) : logOdds (normalPair η hσ) p t ω = waldLogOdds η σ p t ω := by
  have hp : 0 < 1 - p := sub_pos.2 h1
  unfold logOdds waldLogOdds
  rw [belief_odds η hσ h0 h1, Real.log_mul (div_pos h0 hp).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- **Formula (9.2)** (Strzalecki, p. 125), given the whole history `M^t`: the log ratio of the
conditional probabilities of the two states is `log (P(ℓ) / P(r)) + M̂^t 2η / σ²`. -/
theorem formula_9_2 (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ) :
    ∀ᵐ ω ∂(waldLaw η hσ p), Real.log
      (((waldLaw η hσ p)[fun ω => if ω.1 = true then (1 : ℝ) else 0 |
          messageFiltration Bool ℝ t]) ω /
        ((waldLaw η hσ p)[fun ω => if ω.1 = false then (1 : ℝ) else 0 |
          messageFiltration Bool ℝ t]) ω) =
      Real.log (p / (1 - p)) + cumSignal t ω * (2 * η / σ ^ 2) := by
  filter_upwards [condUtility_true (normalPair η hσ) h0.le h1.le t,
    condUtility_false (normalPair η hσ) h0.le h1.le t] with ω h2 h3
  have h4 := logOdds_eq η hσ h0 h1 t ω
  unfold condUtility matchUtility at h2 h3
  unfold waldLaw
  rw [h2, h3]
  exact h4

/-- The belief is a function of the running sum. -/
theorem belief_eq_sum (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) : belief (normalPair η hσ) p t ω =
      1 - 1 / (1 + p / (1 - p) * Real.exp (cumSignal t ω * (2 * η / σ ^ 2))) := by
  have hb := belief_pos (S := normalPair η hσ) (shiftDensity_pos _ _) (shiftDensity_pos _ _)
    h0 h1 t ω
  have h2 : 1 - belief (normalPair η hσ) p t ω ≠ 0 := (sub_pos.2 hb.2).ne'
  rw [← belief_odds η hσ h0 h1]
  field_simp
  ring

/-- **The running sum is sufficient** (Strzalecki, p. 125): the conditional probability of the state
given the running sum equals the one given the whole history. -/
theorem claim_9_3_sufficient (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (t : ℕ) (x : Bool) :
    (waldLaw η hσ p)[fun ω => if ω.1 = x then (1 : ℝ) else 0 |
        MeasurableSpace.comap (cumSignal t) inferInstance] =ᵐ[waldLaw η hσ p]
      (waldLaw η hσ p)[fun ω => if ω.1 = x then (1 : ℝ) else 0 | messageFiltration Bool ℝ t] := by
  have := isProbabilityMeasure_iidLaw (normalPair η hσ) h0.le h1.le
  have : IsProbabilityMeasure (waldLaw η hσ p) := this
  have hle : MeasurableSpace.comap (cumSignal (S := Bool) t) inferInstance ≤
      messageFiltration Bool ℝ t := by
    rintro A ⟨B, hB, rfl⟩
    refine measurableSet_messageFiltration.2 ⟨(fun h : Fin t → ℝ => ∑ i, h i) ⁻¹' B,
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) hB, ?_⟩
    ext ω
    have : ∑ i : Fin t, history t ω i = cumSignal t ω :=
      Fin.sum_univ_eq_sum_range (fun i => ω.2 i) t
    simp only [Set.mem_preimage, this]
  -- the version of the conditional probability is a function of the running sum
  have hv : ∃ g : ℝ → ℝ, Measurable g ∧
      (waldLaw η hσ p)[fun ω => if ω.1 = x then (1 : ℝ) else 0 | messageFiltration Bool ℝ t]
        =ᵐ[waldLaw η hσ p] fun ω => g (cumSignal t ω) := by
    cases x
    · refine ⟨fun y => 1 - (1 - 1 / (1 + p / (1 - p) * Real.exp (y * (2 * η / σ ^ 2)))),
        by fun_prop, ?_⟩
      filter_upwards [condUtility_false (normalPair η hσ) h0.le h1.le t] with ω h2
      rw [← belief_eq_sum η hσ h0 h1]
      exact h2
    · refine ⟨fun y => 1 - 1 / (1 + p / (1 - p) * Real.exp (y * (2 * η / σ ^ 2))),
        by fun_prop, ?_⟩
      filter_upwards [condUtility_true (normalPair η hσ) h0.le h1.le t] with ω h2
      rw [← belief_eq_sum η hσ h0 h1]
      exact h2
  obtain ⟨g, hg, hgv⟩ := hv
  have hgm : StronglyMeasurable[MeasurableSpace.comap (cumSignal (S := Bool) t) inferInstance]
      fun ω => g (cumSignal t ω) := (hg.comp (comap_measurable _)).stronglyMeasurable
  have hgi : Integrable (fun ω => g (cumSignal t ω)) (waldLaw η hσ p) :=
    integrable_condExp.congr hgv
  have h2 := condExp_condExp_of_le (μ := waldLaw η hσ p)
    (f := fun ω => if ω.1 = x then (1 : ℝ) else 0) hle ((messageFiltration Bool ℝ).le t)
  have h3 := condExp_congr_ae
    (m := MeasurableSpace.comap (cumSignal (S := Bool) t) inferInstance) hgv
  rw [condExp_of_stronglyMeasurable (measurable_cumSignal t).comap_le hgm hgi] at h3
  exact (h2.symm.trans h3).trans hgv.symm

/-- **Formula (9.2)** (Strzalecki, p. 125) as printed, given the running sum `M̂^t` only. -/
theorem formula_9_2_sum (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (t : ℕ) :
    ∀ᵐ ω ∂(waldLaw η hσ p), Real.log
      (((waldLaw η hσ p)[fun ω => if ω.1 = true then (1 : ℝ) else 0 |
          MeasurableSpace.comap (cumSignal t) inferInstance]) ω /
        ((waldLaw η hσ p)[fun ω => if ω.1 = false then (1 : ℝ) else 0 |
          MeasurableSpace.comap (cumSignal t) inferInstance]) ω) =
      Real.log (p / (1 - p)) + cumSignal t ω * (2 * η / σ ^ 2) := by
  filter_upwards [formula_9_2 η hσ h0 h1 t, claim_9_3_sufficient η hσ h0 h1 t true,
    claim_9_3_sufficient η hσ h0 h1 t false] with ω h2 h3 h4
  rw [h3, h4]
  exact h2

/-- With two states, a running sum equal to zero is pure noise, however long the agent has waited:
the belief is back at the prior (Strzalecki, p. 126). -/
theorem claim_9_3_zero_signal (η σ p : ℝ) (t : ℕ) (ω : Bool × (ℕ → ℝ)) (h : cumSignal t ω = 0) :
    waldLogOdds η σ p t ω = Real.log (p / (1 - p)) := by
  rw [waldLogOdds, h, zero_mul, add_zero]

/-- In each state the running sum is Normal with mean `t δ(s)` and variance `t σ²`. -/
theorem cumSignal_law (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : Bool) (t : ℕ) :
    (iidExperiment (normalPair η hσ) s).map (fun m => ∑ i ∈ Finset.range t, m i) =
      gaussianReal (t * driftOf η s) (t * varOf σ) := by
  rw [← map_sum_gaussian]
  change (Measure.infinitePi fun _ => messageLaw (normalPair η hσ) s).map _ = _
  simp only [messageLaw_normalPair]

/-- After at least one message the running sum hits a given value with probability zero. -/
theorem cumSignal_ne (η : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : Bool) {t : ℕ} (ht : t ≠ 0) (w : ℝ) :
    ∀ᵐ m ∂(iidExperiment (normalPair η hσ) s), ∑ i ∈ Finset.range t, m i ≠ w := by
  have hm : Measurable fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hv : (t : ℝ≥0) * varOf σ ≠ 0 := mul_ne_zero (by exact_mod_cast ht) (varOf_ne_zero hσ)
  have := nullSingletonClass_gaussianReal (μ := t * driftOf η s) hv
  have h : (iidExperiment (normalPair η hσ) s).map (fun m => ∑ i ∈ Finset.range t, m i)
      {w} = 0 := by
    rw [cumSignal_law]
    exact measure_singleton w
  rw [Measure.map_apply hm (measurableSet_singleton w)] at h
  exact measure_eq_zero_iff_ae_notMem.1 h

/-- An event has probability one if it does so in each state. -/
theorem ae_iidLaw {M : Type*} [MeasurableSpace M] (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {A : Set (Bool × (ℕ → M))} (hA : MeasurableSet A)
    (h : ∀ s, ∀ᵐ m ∂(iidExperiment S s), (s, m) ∈ A) : ∀ᵐ ω ∂(iidLaw S p), ω ∈ A := by
  have := isProbabilityMeasure_binaryPrior h0 h1
  have := isMarkovKernel_iidExperiment S
  exact (Measure.ae_compProd_iff hA).2 (ae_of_all _ h)

/-- An event with probability one has probability one in each state that has positive prior
probability. -/
theorem ae_iidExperiment {M : Type*} [MeasurableSpace M] (S : SignalPair M) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) {Q : Bool × (ℕ → M) → Prop} (h : ∀ᵐ ω ∂(iidLaw S p), Q ω) (s : Bool) :
    ∀ᵐ m ∂(iidExperiment S s), Q (s, m) := by
  have := isProbabilityMeasure_binaryPrior h0.le h1.le
  have := isMarkovKernel_iidExperiment S
  have h2 := Measure.ae_ae_of_ae_compProd h
  have h3 : binaryPrior p {s} ≠ 0 := by
    cases s
    · simp [binaryPrior, h1]
    · simp [binaryPrior, h0]
  by_contra hcon
  exact h3 (measure_mono_null (Set.singleton_subset_iff.2 hcon) h2)

/-- **No ties** (Strzalecki, p. 123, footnote 5): in the Wald model, after at least one message, the
two options have the same conditional expected utility with probability zero. -/
theorem claim_9_2_no_ties {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {t : ℕ} (ht : t ≠ 0) : ∀ᵐ ω ∂(waldLaw η hσ p),
      condUtility (waldLaw η hσ p) matchUtility t true ω ≠
        condUtility (waldLaw η hσ p) matchUtility t false ω := by
  have h2 : ∀ᵐ ω ∂(waldLaw η hσ p),
      ω ∈ {ω | cumSignal t ω ≠ -Real.log (p / (1 - p)) / (2 * η / σ ^ 2)} :=
    ae_iidLaw _ h0.le h1.le (measurable_cumSignal t (measurableSet_singleton _).compl)
      fun s => cumSignal_ne η hσ s ht _
  filter_upwards [h2, condUtility_true (normalPair η hσ) h0.le h1.le t,
    condUtility_false (normalPair η hσ) h0.le h1.le t] with ω h3 h4 h5 h6
  refine h3 ?_
  unfold waldLaw at h6
  rw [h4, h5] at h6
  have h7 : belief (normalPair η hσ) p t ω = 1 / 2 := by linarith
  have h8 := logOdds_eq η hσ h0 h1 t ω
  unfold logOdds waldLogOdds at h8
  rw [h7] at h8
  norm_num at h8
  have : (0 : ℝ) < 2 * η / σ ^ 2 := by positivity
  rw [eq_div_iff this.ne']
  linarith

/-- The belief exceeds one half exactly when the running sum exceeds the book's
`w = σ² / (2η) log (P(r) / P(ℓ))` (Strzalecki, p. 125). -/
theorem half_lt_belief_iff {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (t : ℕ) (ω : Bool × (ℕ → ℝ)) : 1 / 2 < belief (normalPair η hσ) p t ω ↔
      σ ^ 2 / (2 * η) * Real.log ((1 - p) / p) < cumSignal t ω := by
  have hb := belief_pos (S := normalPair η hσ) (shiftDensity_pos _ _) (shiftDensity_pos _ _)
    h0 h1 t ω
  have hb2 := sub_pos.2 hb.2
  have h8 := logOdds_eq η hσ h0 h1 t ω
  have h9 : 1 / 2 < belief (normalPair η hσ) p t ω ↔ 0 < logOdds (normalPair η hσ) p t ω := by
    unfold logOdds
    rw [Real.log_pos_iff (div_pos hb.1 hb2).le, one_lt_div hb2]
    constructor <;> intro h <;> linarith
  have h10 : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by rw [← Real.log_inv, inv_div]
  have h11 : cumSignal t ω * (2 * η / σ ^ 2) * (σ ^ 2 / (2 * η)) = cumSignal t ω := by
    field_simp
  have h12 : 0 < σ ^ 2 / (2 * η) := by positivity
  rw [h9, h8, h10, waldLogOdds]
  constructor
  · intro h
    have := mul_pos h h12
    rw [add_mul, h11] at this
    linarith
  · intro h
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h12.le
    rw [add_mul, h11] at this
    linarith

/-- The probability `P^ℓ(M̂^t > w)`, with the standard deviation `√t σ` of the running sum. -/
noncomputable def forcedAccuracy (η σ w t : ℝ) : ℝ :=
  1 - normalCdf ((w - t * η) / (Real.sqrt t * σ))

theorem cumSignal_tail (η : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℕ} (ht : t ≠ 0) (w : ℝ) :
    (iidExperiment (normalPair η hσ) true).real {m | w < ∑ i ∈ Finset.range t, m i} =
      forcedAccuracy η σ w t := by
  have hm : Measurable fun m : ℕ → ℝ => ∑ i ∈ Finset.range t, m i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have h := map_measureReal_apply (μ := iidExperiment (normalPair η hσ) true) hm
    (measurableSet_Ioi (a := w))
  rw [cumSignal_law, gaussianReal_Ioi _ w (mul_pos (Real.sqrt_pos.2 ht') hσ) ?_] at h
  · exact h.symm
  · rw [mul_pow, Real.sq_sqrt ht'.le]
    rfl

/-- **Forced choice** (Strzalecki, p. 125, corrected): if the agent has to choose at time `t ≥ 1`,
in the state `ℓ` they choose `ℓ` with probability `1 - Φ((w - tη) / (√t σ))`. -/
theorem claim_9_3_forced_choice {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) {χ : ℕ → Bool × (ℕ → ℝ) → Bool}
    (hχ : IsChoiceRule (waldLaw η hσ p) matchUtility χ) {t : ℕ} (ht : t ≠ 0) :
    (iidExperiment (normalPair η hσ) true).real {m | χ t (true, m) = true} =
      1 - normalCdf ((σ ^ 2 / (2 * η) * Real.log ((1 - p) / p) - t * η) / (Real.sqrt t * σ)) := by
  rw [← forcedAccuracy, ← cumSignal_tail η hσ ht]
  refine measureReal_congr ?_
  have h2 := ae_iidExperiment (normalPair η hσ) h0 h1 (hχ t).2 true
  have h3 := ae_iidExperiment (normalPair η hσ) h0 h1 (claim_9_2_no_ties hη hσ h0 h1 ht) true
  have h4 := ae_iidExperiment (normalPair η hσ) h0 h1
    (condUtility_true (normalPair η hσ) h0.le h1.le t) true
  have h5 := ae_iidExperiment (normalPair η hσ) h0 h1
    (condUtility_false (normalPair η hσ) h0.le h1.le t) true
  filter_upwards [h2, h3, h4, h5] with m h2 h3 h4 h5
  refine propext ?_
  change χ t (true, m) = true ↔ _ < cumSignal t (true, m)
  rw [← half_lt_belief_iff hη hσ h0 h1]
  unfold waldLaw at h2 h3
  rw [h4, h5] at h3
  constructor
  · intro h
    have h6 := h2 false
    rw [h, h4, h5] at h6
    by_contra hcon
    exact h3 (by linarith)
  · intro h
    by_contra hcon
    have h6 := h2 true
    rw [Bool.eq_false_iff.2 hcon, h4, h5] at h6
    linarith

/-- The printed denominator `√(2t) σ` is wrong: with `η = σ = 1`, an even prior and `t = 1` the
probability is not `1 - Φ((w - tη) / (√(2t) σ))`. -/
theorem claim_9_3_forced_choice_printed_false :
    ∃ χ : ℕ → Bool × (ℕ → ℝ) → Bool,
      IsChoiceRule (waldLaw 1 one_pos (1 / 2)) matchUtility χ ∧
      (iidExperiment (normalPair 1 one_pos) true).real {m | χ 1 (true, m) = true} ≠
        1 - normalCdf (((1 : ℝ) ^ 2 / (2 * 1) * Real.log ((1 - 1 / 2) / (1 / 2)) - (1 : ℕ) * 1) /
          (Real.sqrt (2 * (1 : ℕ)) * 1)) := by
  obtain ⟨χ, hχ⟩ := exists_choiceRule (normalPair 1 one_pos) (p := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨χ, hχ, ?_⟩
  rw [claim_9_3_forced_choice one_pos one_pos (by norm_num) (by norm_num) hχ one_ne_zero]
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have h3 : (-1 : ℝ) < -(1 / Real.sqrt 2) := by
    rw [neg_lt_neg_iff, div_lt_one (by linarith)]; exact h2
  have h4 := normalCdf_strictMono h3
  have e1 : ((1 : ℝ) ^ 2 / (2 * 1) * Real.log ((1 - 1 / 2) / (1 / 2)) - (1 : ℕ) * 1) /
      (Real.sqrt (1 : ℕ) * 1) = -1 := by norm_num
  have e2 : ((1 : ℝ) ^ 2 / (2 * 1) * Real.log ((1 - 1 / 2) / (1 / 2)) - (1 : ℕ) * 1) /
      (Real.sqrt (2 * (1 : ℕ)) * 1) = -(1 / Real.sqrt 2) := by norm_num [neg_div]
  rw [e1, e2]
  intro h
  linarith

theorem forcedAccuracy_eq {η σ w t : ℝ} (ht : 0 < t) :
    forcedAccuracy η σ w t = 1 - normalCdf ((w / Real.sqrt t - Real.sqrt t * η) / σ) := by
  have hs := Real.sqrt_pos.2 ht
  have h2 : (w - t * η) / (Real.sqrt t * σ) = (w / Real.sqrt t - Real.sqrt t * η) / σ := by
    rw [← div_div]
    congr 1
    rw [sub_div]
    congr 1
    rw [mul_comm, mul_div_assoc, Real.div_sqrt, mul_comm]
  rw [forcedAccuracy, h2]

theorem forcedAccuracy_lt_iff {η σ w t t' : ℝ} (hσ : 0 < σ) (ht : 0 < t) (ht' : 0 < t') :
    forcedAccuracy η σ w t < forcedAccuracy η σ w t' ↔
      w / Real.sqrt t' - Real.sqrt t' * η < w / Real.sqrt t - Real.sqrt t * η := by
  rw [forcedAccuracy_eq ht, forcedAccuracy_eq ht', sub_lt_sub_iff_left,
    normalCdf_strictMono.lt_iff_lt, div_lt_div_iff_of_pos_right hσ]

/-- **Speed and accuracy** (Strzalecki, p. 125): if the state `ℓ` is not more likely than `r` under
the prior, in particular if the prior is symmetric (`w = 0`), the probability of the correct choice
in the state `ℓ` is strictly increasing in the time at which the agent has to choose. -/
theorem claim_9_3_accuracy_symmetric {η σ w : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hw : 0 ≤ w) :
    StrictMonoOn (forcedAccuracy η σ w) (Set.Ioi 0) := by
  intro t ht t' ht' htt
  have ht0 : 0 < t := ht
  have ht0' : 0 < t' := ht'
  rw [forcedAccuracy_lt_iff hσ ht0 ht0']
  have hs := Real.sqrt_pos.2 ht0
  have hss := Real.sqrt_lt_sqrt ht0.le htt
  have h2 : w / Real.sqrt t' ≤ w / Real.sqrt t := div_le_div_of_nonneg_left hw hs hss.le
  have h3 := mul_lt_mul_of_pos_right hss hη
  linarith

/-- **Footnote 9** (Strzalecki, p. 125). If the agent initially believes that `ℓ` is more likely, so
that `w < 0`, the probability of the correct choice in the state `ℓ` first falls and then rises with
the time at which the agent has to choose; the turning point is `|w| / η`. It tends to one both for
short and for long times. -/
theorem footnote_9 {η σ w : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hw : w < 0) :
    StrictAntiOn (forcedAccuracy η σ w) (Set.Ioc 0 (-w / η)) ∧
      StrictMonoOn (forcedAccuracy η σ w) (Set.Ici (-w / η)) ∧
      Tendsto (forcedAccuracy η σ w) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (forcedAccuracy η σ w) atTop (𝓝 1) := by
  have hpos : 0 < -w / η := div_pos (neg_pos.2 hw) hη
  have key : ∀ {s s' : ℝ}, 0 < s → 0 < s' → (w / s' - s' * η) - (w / s - s * η) =
      (s' - s) * (-w / (s * s') - η) := by
    intro s s' hs hs'
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht t' ht' htt
    have hs := Real.sqrt_pos.2 ht.1
    have hs' := Real.sqrt_pos.2 ht'.1
    have hss := Real.sqrt_lt_sqrt ht.1.le htt
    rw [forcedAccuracy_lt_iff hσ ht'.1 ht.1, ← sub_pos, key hs hs']
    refine mul_pos (sub_pos.2 hss) (sub_pos.2 ?_)
    rw [lt_div_iff₀ (mul_pos hs hs')]
    have h2 : Real.sqrt t * Real.sqrt t' < t' := by
      calc _ < Real.sqrt t' * Real.sqrt t' := mul_lt_mul_of_pos_right hss hs'
        _ = t' := Real.mul_self_sqrt ht'.1.le
    have h3 := (le_div_iff₀ hη).1 ht'.2
    nlinarith
  · intro t ht t' ht' htt
    have ht0 : 0 < t := lt_of_lt_of_le hpos ht
    have ht0' : 0 < t' := ht0.trans htt
    have hs := Real.sqrt_pos.2 ht0
    have hs' := Real.sqrt_pos.2 ht0'
    have hss := Real.sqrt_lt_sqrt ht0.le htt
    rw [forcedAccuracy_lt_iff hσ ht0 ht0', ← sub_neg, key hs hs']
    refine mul_neg_of_pos_of_neg (sub_pos.2 hss) (sub_neg.2 ?_)
    rw [div_lt_iff₀ (mul_pos hs hs')]
    have h2 : t < Real.sqrt t * Real.sqrt t' := by
      calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0.le).symm
        _ < _ := mul_lt_mul_of_pos_left hss hs
    have h3 := (div_le_iff₀ hη).1 ht
    nlinarith
  · have h2 : Tendsto (fun t : ℝ => (-w / Real.sqrt t + Real.sqrt t * η) / σ) (𝓝[>] 0) atTop := by
      refine Tendsto.atTop_div_const hσ ?_
      have h3 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          rwa [Real.sqrt_zero] at this
        · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
      have h4 : Tendsto (fun t : ℝ => -w / Real.sqrt t) (𝓝[>] 0) atTop := by
        simp only [div_eq_mul_inv]
        exact (tendsto_inv_nhdsGT_zero.comp h3).const_mul_atTop (neg_pos.2 hw)
      exact tendsto_atTop_mono
        (fun t => le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hη.le)) h4
    refine (normalCdf_tendsto_atTop.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [forcedAccuracy_eq ht, ← normalCdf_neg]
    simp only [Function.comp_apply]
    congr 1
    ring
  · have h2 : Tendsto (fun t : ℝ => (-w / Real.sqrt t + Real.sqrt t * η) / σ) atTop atTop := by
      refine Tendsto.atTop_div_const hσ ?_
      exact tendsto_atTop_mono
        (fun t => le_add_of_nonneg_left (div_nonneg (neg_pos.2 hw).le (Real.sqrt_nonneg _)))
        (Real.tendsto_sqrt_atTop.atTop_mul_const hη)
    refine (normalCdf_tendsto_atTop.comp h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [forcedAccuracy_eq ht, ← normalCdf_neg]
    simp only [Function.comp_apply]
    congr 1
    ring

/-- **Footnote 9**, at time zero: if `ℓ` is more likely under the prior, the agent who has to choose
before any message chooses `ℓ`. -/
theorem footnote_9_time_zero {η σ : ℝ} (hσ : 0 < σ) {p : ℝ} (h0 : 1 / 2 < p) (h1 : p < 1)
    {χ : ℕ → Bool × (ℕ → ℝ) → Bool} (hχ : IsChoiceRule (waldLaw η hσ p) matchUtility χ) :
    ∀ᵐ ω ∂(waldLaw η hσ p), χ 0 ω = true := by
  have hp : 0 < p := by linarith
  filter_upwards [(hχ 0).2, condUtility_true (normalPair η hσ) hp.le h1.le 0,
    condUtility_false (normalPair η hσ) hp.le h1.le 0] with ω h2 h3 h4
  by_contra hcon
  have h5 := h2 true
  unfold waldLaw at h5
  rw [Bool.eq_false_iff.2 hcon, h3, h4, belief_zero] at h5
  linarith

/-- **Modal choice** (Strzalecki, p. 124): with a symmetric prior an agent who has to choose at some
time `t ≥ 1` chooses the correct option with probability above one half. -/
theorem claim_9_2_modal_choice {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    1 / 2 < forcedAccuracy η σ 0 t := by
  have h2 : (0 - t * η) / (Real.sqrt t * σ) < 0 :=
    div_neg_of_neg_of_pos (by have := mul_pos ht hη; linarith)
      (mul_pos (Real.sqrt_pos.2 ht) hσ)
  have h3 := normalCdf_strictMono h2
  rw [normalCdf_zero] at h3
  unfold forcedAccuracy
  linarith

/-- **Theorem 9.5** (Wald; Strzalecki, p. 125, corrected to `k ≥ 0`). In the Wald model there is a
constant `k ≥ 0` such that `τ* = min {t ≥ 0 : |L_t| ≥ k}` solves the stopping problem (9.1), with
`L_t` given by (9.2). The constant is the same for all priors, and it is positive exactly when at
even odds the value function exceeds the value of an immediate choice. -/
theorem theorem_9_5 {η σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ k : ℝ, 0 ≤ k ∧ (0 < k ↔ 1 < valueFn (normalPair η hσ) γ 1 1) ∧
      ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (waldLaw η hσ p) matchUtility χ →
        IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|) ∧
        ∀ τ, IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ τ →
          ∀ᵐ ω ∂(waldLaw η hσ p), firstTime (fun t ω => k ≤ |waldLogOdds η σ p t ω|) ω ≤ τ ω ∧
            ∀ n : ℕ, (n : WithTop ℕ) < τ ω → |waldLogOdds η σ p n ω| ≤ k := by
  obtain ⟨k, hk, hk', h⟩ := claim_9_3_symmetric_boundary (isSymmetricPair_normalPair η hσ)
    (shiftDensity_pos _ _) (shiftDensity_pos _ _) hγ
  refine ⟨k, hk, hk', fun p h0 h1 χ hχ => ?_⟩
  have := h p h0 h1 χ hχ
  simp only [logOdds_eq η hσ h0 h1] at this
  exact this

theorem waldLogOdds_half {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (k : ℝ) (t : ℕ)
    (ω : Bool × (ℕ → ℝ)) :
    k ≤ |waldLogOdds η σ (1 / 2) t ω| ↔ k * (σ ^ 2 / (2 * η)) ≤ |cumSignal t ω| := by
  have h2 : (0 : ℝ) < 2 * η / σ ^ 2 := by positivity
  have h3 : waldLogOdds η σ (1 / 2) t ω = cumSignal t ω * (2 * η / σ ^ 2) := by
    unfold waldLogOdds; norm_num
  rw [h3, abs_mul, abs_of_pos h2, ← div_le_iff₀ h2, div_eq_mul_inv, inv_div]

/-- **Theorem 9.5**, second part (Strzalecki, p. 125, corrected to `b ≥ 0`). With a symmetric prior
the optimal rule is `τ* = min {t ≥ 0 : |M̂^t| ≥ b}` for a constant `b ≥ 0`, namely
`b = k σ² / (2η)`. -/
theorem theorem_9_5_symmetric {η σ γ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ b : ℝ, 0 ≤ b ∧ (0 < b ↔ 1 < valueFn (normalPair η hσ) γ 1 1) ∧
      ∀ χ, IsChoiceRule (waldLaw η hσ (1 / 2)) matchUtility χ →
        IsOptimalStopping (waldLaw η hσ (1 / 2)) matchUtility (fun t => γ * t) χ
          (firstTime fun t ω => b ≤ |cumSignal t ω|) := by
  obtain ⟨k, hk, hk', h⟩ := theorem_9_5 (η := η) hσ hγ
  have h2 : 0 < σ ^ 2 / (2 * η) := by positivity
  refine ⟨k * (σ ^ 2 / (2 * η)), mul_nonneg hk h2.le,
    (mul_pos_iff_of_pos_right h2).trans hk', fun χ hχ => ?_⟩
  have h3 := (h (1 / 2) (by norm_num) (by norm_num) χ hχ).1
  simp only [waldLogOdds_half hη hσ] at h3
  exact h3

/-- **Theorem 9.5 as printed, for a small cost.** If the cost of a period is below the gain in
accuracy `Φ(η/σ) - 1/2` from one message at an even prior, the constants `k` and `b` are
positive. -/
theorem theorem_9_5_small_cost {η σ γ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ)
    (hsmall : γ < normalCdf (η / σ) - 1 / 2) :
    (∃ k : ℝ, 0 < k ∧ ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (waldLaw η hσ p) matchUtility χ →
      IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ
        (firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|)) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ χ, IsChoiceRule (waldLaw η hσ (1 / 2)) matchUtility χ →
      IsOptimalStopping (waldLaw η hσ (1 / 2)) matchUtility (fun t => γ * t) χ
        (firstTime fun t ω => b ≤ |cumSignal t ω|) := by
  have hV : 1 < valueFn (normalPair η hσ) γ 1 1 := by
    refine valueFn_one_one_small _ hγ.le ?_
    rw [integral_max_density hη hσ]
    linarith
  obtain ⟨k, -, hk', h⟩ := theorem_9_5 (η := η) hσ hγ
  obtain ⟨b, -, hb', h'⟩ := theorem_9_5_symmetric hη hσ hγ
  exact ⟨⟨k, hk'.2 hV, fun p h0 h1 χ hχ => (h p h0 h1 χ hχ).1⟩, ⟨b, hb'.2 hV, h'⟩⟩

/-- **Uniqueness of the optimal stopping time.** Unless the prior log odds lie exactly on the
boundary, every solution of the stopping problem agrees with the threshold rule of Theorem 9.5
with probability one. -/
theorem theorem_9_5_unique {η σ γ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ p, 0 < p → p < 1 → ∀ χ, IsChoiceRule (waldLaw η hσ p) matchUtility χ →
      IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ
        (firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|) ∧
      (|Real.log (p / (1 - p))| ≠ k → ∀ τ,
        IsOptimalStopping (waldLaw η hσ p) matchUtility (fun t => γ * t) χ τ →
          τ =ᵐ[waldLaw η hσ p] firstTime fun t ω => k ≤ |waldLogOdds η σ p t ω|) := by
  obtain ⟨k, hk, -, h⟩ := theorem_9_5 (η := η) hσ hγ
  refine ⟨k, hk, fun p h0 h1 χ hχ => ⟨(h p h0 h1 χ hχ).1, fun hne τ hτ => ?_⟩⟩
  have hc : (0 : ℝ) < 2 * η / σ ^ 2 := by positivity
  have hnull : ∀ᵐ ω ∂(waldLaw η hσ p), ∀ n : ℕ, |waldLogOdds η σ p n ω| ≠ k := by
    rw [ae_all_iff]
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · refine ae_of_all _ fun ω => ?_
      simpa [waldLogOdds, cumSignal] using hne
    · have h2 : ∀ a : ℝ, ∀ᵐ ω ∂(waldLaw η hσ p), ω ∈ {ω | cumSignal n ω ≠ a} := fun a =>
        ae_iidLaw _ h0.le h1.le (measurable_cumSignal n (measurableSet_singleton _).compl)
          fun s => cumSignal_ne η hσ s hn _
      filter_upwards [h2 ((k - Real.log (p / (1 - p))) / (2 * η / σ ^ 2)),
        h2 ((-k - Real.log (p / (1 - p))) / (2 * η / σ ^ 2))] with ω h3 h4 h5
      rcases (abs_eq hk).1 h5 with h6 | h6
      · refine h3 ((eq_div_iff hc.ne').2 ?_)
        unfold waldLogOdds at h6; linarith
      · refine h4 ((eq_div_iff hc.ne').2 ?_)
        unfold waldLogOdds at h6; linarith
  filter_upwards [(h p h0 h1 χ hχ).2 τ hτ, hnull] with ω h2 h3
  refine le_antisymm (not_lt.1 fun hlt => ?_) h2.1
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have h4 : k ≤ |waldLogOdds η σ p n ω| := ((firstTime_eq_iff _ ω n).1 hn.symm).1
  rw [← hn] at hlt
  exact h3 n (le_antisymm (h2.2 n hlt) h4)

/-- **Theorem 9.5 is false as printed.** With `η = σ = 1`, a symmetric prior and the cost `γ = 1`
per period it is optimal to stop at once, and no rule of the form (9.3) with `k > 0` or of the form
(9.4) with `b > 0` solves the stopping problem, because these rules wait for at least one
message. -/
theorem theorem_9_5_printed_false :
    ∃ χ : ℕ → Bool × (ℕ → ℝ) → Bool, IsChoiceRule (waldLaw 1 one_pos (1 / 2)) matchUtility χ ∧
      IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ
        (fun _ => ((0 : ℕ) : WithTop ℕ)) ∧
      (∀ k : ℝ, 0 < k →
        ¬ IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ
          (firstTime fun t ω => k ≤ |waldLogOdds 1 1 (1 / 2) t ω|)) ∧
      ∀ b : ℝ, 0 < b →
        ¬ IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ
          (firstTime fun t ω => b ≤ |cumSignal t ω|) := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨χ, hχ⟩ := exists_choiceRule (normalPair 1 one_pos) hp0 hp1
  have hprob := isProbabilityMeasure_iidLaw (normalPair 1 one_pos) hp0 hp1
  have hloss : 0 < beliefLoss (normalPair 1 one_pos) 1 (1 / 2) := by
    rw [beliefLoss_eq]
    have h2 := (beliefValue_mem (normalPair 1 one_pos) zero_le_one hp0 hp1).1
    have h3 := (beliefCont_mem (normalPair 1 one_pos) zero_le_one hp0 hp1).2
    have h4 : (1 / 2 : ℝ) ≤ stopValue (1 / 2) := le_max_left _ _
    linarith
  -- a rule that waits for a message is not optimal
  have key : ∀ τ : Bool × (ℕ → ℝ) → WithTop ℕ, (∀ ω, ((0 : ℕ) : WithTop ℕ) < τ ω) →
      ¬ IsOptimalStopping (waldLaw 1 one_pos (1 / 2)) matchUtility (fun t => 1 * t) χ τ := by
    intro τ hτ hopt
    have h2 := wald_optimal_unique (normalPair 1 one_pos) one_pos hp0 hp1 hχ hopt
    obtain ⟨ω, hω⟩ := h2.exists
    have h3 := hω.2 0 (hτ ω)
    rw [belief_zero] at h3
    exact hloss.ne' h3
  refine ⟨χ, hχ, ?_, fun k hk => key _ fun ω => ?_, fun b hb => key _ fun ω => ?_⟩
  · have h2 := wald_optimal (normalPair 1 one_pos) one_pos hp0 hp1 hχ
    have h3 : optimalTime (normalPair 1 one_pos) 1 (1 / 2) = fun _ => ((0 : ℕ) : WithTop ℕ) := by
      funext ω
      refine (firstTime_eq_iff _ ω 0).2 ⟨?_, fun _ _ => Nat.zero_le _⟩
      change StopRegion _ _ (belief _ _ 0 ω)
      rw [belief_zero]
      have hV := valueFn_isConeValue (normalPair 1 one_pos) zero_le_one
      have h4 := hV.homog (1 / 2) 1 1 hp0 zero_le_one zero_le_one
      have h5 := valueFn_one_one_large (normalPair 1 one_pos) (γ := 1) (by norm_num)
      have h6 : (1 / 2 : ℝ) ≤ stopValue (1 / 2) := le_max_left _ _
      have e : beliefValue (normalPair 1 one_pos) 1 (1 / 2) =
          valueFn (normalPair 1 one_pos) 1 (1 / 2 * 1) (1 / 2 * 1) := by
        unfold beliefValue; norm_num
      unfold StopRegion
      rw [e, h4]
      linarith
    rw [h3] at h2
    exact h2
  · refine (lt_firstTime_iff _ ω 0).2 fun t ht => ?_
    obtain rfl := Nat.le_zero.1 ht
    simp only [waldLogOdds, cumSignal, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
      not_le]
    norm_num
    exact hk
  · refine (lt_firstTime_iff _ ω 0).2 fun t ht => ?_
    obtain rfl := Nat.le_zero.1 ht
    simp only [cumSignal, Finset.range_zero, Finset.sum_empty, abs_zero, not_le]
    exact hb

end Strzalecki.ResponseTimes
