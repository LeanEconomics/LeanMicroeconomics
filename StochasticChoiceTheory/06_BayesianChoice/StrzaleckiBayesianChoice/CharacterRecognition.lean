/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.HiringExample

/-!
# Character recognition

Strzalecki, *Stochastic Choice Theory*, Section 5.2.2 (pp. 71-72). The subject sees one of two
characters and names it; the state and the action are `1` for `c` and `0` for `e`. The experiment
has densities `b s` with respect to a measure `ν` on an arbitrary space of messages (in the book the
real line).

* `density_posterior`: Bayes' rule for densities, for finitely many states, for every version of the
  posterior; `claim_5_2_odds` is the formula of the book for the posterior odds.
* `claim_5_2_choice_bounds`: the subject says `c` if the likelihood ratio is above `(1 - p) / p`,
  and only if it is at least that high. At equality the subject is indifferent.
* `claim_5_2_frequency`: the probability of `c` is an increasing function of the prior probability
  of `c`, in every state and whatever the tie-breakers are. Increasing is meant in the weak sense.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

/-- The utility of naming a character (Strzalecki, p. 71): one if correct, zero otherwise. -/
def recognitionUtility (x s : Fin 2) : ℝ := if x = s then 1 else 0

/-- **Bayes' rule with densities** for a finite set of states: every posterior `q` satisfies
`q(s|m) ∑_{s'} p(s') b(m|s') = p(s) b(m|s)` for almost all messages. -/
theorem density_posterior {S M : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace M] {p : S → ℝ} (hp : p ∈ beliefSet S)
    {ν : Measure M} {b : S → M → ℝ} (hb : ∀ s, Measurable (b s)) (hb0 : ∀ s m, 0 ≤ b s m)
    {β : Kernel S M} [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M S}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw p) β q) :
    ∀ᵐ m ∂ν, ∀ s, (q m).real {s} * ∑ s', p s' * b s' m = p s * b s m := by
  classical
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  have hps : ∀ s, finiteLaw p {s} = ENNReal.ofReal (p s) := fun s => by
    rw [← finiteLaw_real_singleton hp.1 s, ofReal_measureReal]
  let D : M → ENNReal := fun m => ∑ s, ENNReal.ofReal (b s m) * ENNReal.ofReal (p s)
  have hD : Measurable D := Finset.measurable_fun_sum _ fun s _ =>
    ((hb s).ennreal_ofReal).mul_const _
  have h1 : β ∘ₘ finiteLaw p = ν.withDensity D := by
    ext F hF
    rw [Measure.bind_apply hF β.aemeasurable, lintegral_fintype, withDensity_apply _ hF,
      lintegral_finsetSum _ fun s _ => ((hb s).ennreal_ofReal).mul_const _]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lintegral_mul_const _ (hb s).ennreal_ofReal, hβ, withDensity_apply _ hF, hps]
  refine ae_all_iff.2 fun s => ?_
  have hq : Measurable fun m => q m {s} := q.measurable_coe (measurableSet_singleton s)
  have h2 : ν.withDensity (fun m => D m * q m {s}) =
      ν.withDensity fun m => ENNReal.ofReal (b s m) * ENNReal.ofReal (p s) := by
    ext F hF
    have h3 := isPosterior_iff.1 h {s} F (measurableSet_singleton s) hF
    rw [lintegral_singleton, hps, h1, setLIntegral_withDensity_eq_setLIntegral_mul ν hD hq hF]
      at h3
    rw [withDensity_apply _ hF, withDensity_apply _ hF, lintegral_mul_const _
      (hb s).ennreal_ofReal, ← withDensity_apply (fun m => ENNReal.ofReal (b s m)) hF, ← hβ, ← h3]
    rfl
  have hfin : ∫⁻ m, D m * q m {s} ∂ν ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, h2,
      withDensity_apply _ MeasurableSet.univ, lintegral_mul_const _ (hb s).ennreal_ofReal,
      ← withDensity_apply _ MeasurableSet.univ, ← hβ]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  have h4 := (withDensity_eq_iff (hD.mul hq).aemeasurable
    (((hb s).ennreal_ofReal).mul_const _).aemeasurable hfin).1 h2
  filter_upwards [h4] with m hm
  have h5 : (D m * q m {s}).toReal = (ENNReal.ofReal (b s m) * ENNReal.ofReal (p s)).toReal :=
    congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 s m),
    ENNReal.toReal_ofReal (hp.1 s), ENNReal.toReal_sum fun s _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at h5
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb0 _ m), ENNReal.toReal_ofReal (hp.1 _)]
    at h5
  rw [mul_comm (p s), ← h5, mul_comm, measureReal_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

variable {M : Type*} [MeasurableSpace M] {ν : Measure M} {b : Fin 2 → M → ℝ}
  {β : Kernel (Fin 2) M}

/-- The two equations of Bayes' rule in the example. -/
theorem recognition_posterior {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m) [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw (hrPrior p)) β q) :
    ∀ᵐ m ∂ν, (q m).real {1} * ((1 - p) * b 0 m + p * b 1 m) = p * b 1 m ∧
      (q m).real {0} * ((1 - p) * b 0 m + p * b 1 m) = (1 - p) * b 0 m := by
  filter_upwards [density_posterior (hrPrior_mem hp) hb hb0 hβ h] with m hm
  have h1 := hm 1
  have h0 := hm 0
  simp only [Fin.sum_univ_two, hrPrior, zero_ne_one, ↓reduceIte] at h0 h1
  exact ⟨h1, h0⟩

/-- **The posterior odds** (Strzalecki, p. 71): the posterior odds are the likelihood ratio times
the prior odds, for almost all messages for which the likelihood ratio is defined. -/
theorem claim_5_2_odds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m) [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw (hrPrior p)) β q) :
    ∀ᵐ m ∂ν, 0 < b 0 m →
      (q m).real {1} / (q m).real {0} = b 1 m / b 0 m * (p / (1 - p)) := by
  filter_upwards [recognition_posterior ⟨hp.1.le, hp.2.le⟩ hb hb0 hβ h] with m hm hpos
  have h1 : 0 < 1 - p := sub_pos.2 hp.2
  have hD : 0 < (1 - p) * b 0 m + p * b 1 m :=
    add_pos_of_pos_of_nonneg (mul_pos h1 hpos) (mul_nonneg hp.1.le (hb0 1 m))
  rw [← mul_div_mul_right _ _ hD.ne', hm.1, hm.2, div_mul_div_comm, mul_comm p, mul_comm (1 - p)]

/-- **The subject says `c` if `c` is more likely than `e`** (Strzalecki, p. 71), in terms of the
densities: for almost every message in every state. -/
theorem claim_5_2_rule {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m) [IsMarkovKernel β]
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    [IsMarkovKernel q] (h : IsPosterior (finiteLaw (hrPrior p)) β q) (s : Fin 2) :
    ∀ᵐ m ∂β s, (∫ s', recognitionUtility 0 s' ∂q m < ∫ s', recognitionUtility 1 s' ∂q m ↔
        (1 - p) * b 0 m < p * b 1 m) ∧
      (∫ s', recognitionUtility 1 s' ∂q m < ∫ s', recognitionUtility 0 s' ∂q m ↔
        p * b 1 m < (1 - p) * b 0 m) := by
  have h1 : 0 < 1 - p := sub_pos.2 hp.2
  have hac : β s ≪ ν := by
    rw [hβ]
    exact withDensity_absolutelyContinuous _ _
  have hpos : ∀ᵐ m ∂β s, 0 < b s m := by
    rw [hβ, ae_withDensity_iff (hb s).ennreal_ofReal]
    exact Filter.Eventually.of_forall fun m hm =>
      ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hm)
  filter_upwards [hac.ae_le (recognition_posterior ⟨hp.1.le, hp.2.le⟩ hb hb0 hβ h), hpos]
    with m hm hs
  have hD : 0 < (1 - p) * b 0 m + p * b 1 m := by
    have h2 := mul_nonneg h1.le (hb0 0 m)
    have h3 := mul_nonneg hp.1.le (hb0 1 m)
    fin_cases s
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 hs) h3
    · exact add_pos_of_nonneg_of_pos h2 (mul_pos hp.1 hs)
  have hU : ∀ x, ∫ s', recognitionUtility x s' ∂q m = (q m).real {x} := by
    intro x
    rw [← integral_indicator_one (measurableSet_singleton x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
    by_cases hx : x = s'
    · simp [recognitionUtility, hx]
    · simp [recognitionUtility, hx, Ne.symm hx]
  rw [hU, hU, ← mul_lt_mul_iff_left₀ hD, ← mul_lt_mul_iff_left₀ hD (b := (q m).real {1}), hm.1,
    hm.2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **The choice probabilities and the likelihood ratio** (Strzalecki, p. 71): in every Bayes
representation the probability of naming `c` is at least the probability that the likelihood ratio
`b(m|c) / b(m|e)` is above `(1 - p) / p`, and at most the probability that it is at least that
high. The conditions are written without division. -/
theorem claim_5_2_choice_bounds {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 ≤ b s m)
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    {ρ : Fin 2 → SCF (Fin 2)} (h : BayesRep (finiteLaw (hrPrior p)) β q recognitionUtility ρ)
    (s : Fin 2) :
    (β s).real {m | (1 - p) * b 0 m < p * b 1 m} ≤ (ρ s).P Finset.univ 1 ∧
      (ρ s).P Finset.univ 1 ≤ (β s).real {m | (1 - p) * b 0 m ≤ p * b 1 m} := by
  have := h.experiment
  have := h.markov
  obtain ⟨Ψ, mΨ, Q, W, h1⟩ := h.choice s
  have := h1.isProb_tie
  have hr := claim_5_2_rule hp hb hb0 hβ h.posterior s
  have m1 : MeasurableSet {m | (1 - p) * b 0 m < p * b 1 m} :=
    measurableSet_lt ((hb 0).const_mul _) ((hb 1).const_mul _)
  have m2 : MeasurableSet {m | (1 - p) * b 0 m ≤ p * b 1 m} :=
    measurableSet_le ((hb 0).const_mul _) ((hb 1).const_mul _)
  have hg : Measurable fun m => Q.real {ψ | (m, ψ) ∈
      tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W Finset.univ 1} :=
    (measurable_measure_prodMk_left
      (measurableSet_tieEvent h1.measurable h1.measurable_tie Finset.univ 1)).ennreal_toReal
  have hint : Integrable (fun m => Q.real {ψ | (m, ψ) ∈
      tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W Finset.univ 1}) (β s) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  rw [h1.prob_eq _ _ (Finset.mem_univ _), real_tieEvent h1.measurable h1.measurable_tie,
    ← integral_indicator_one m1, ← integral_indicator_one m2]
  constructor
  · refine integral_mono_ae ((integrable_const 1).indicator m1) hint ?_
    filter_upwards [hr] with m hm
    by_cases hc : (1 - p) * b 0 m < p * b 1 m
    · have h2 := hm.1.2 hc
      have h3 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W
          Finset.univ 1} = Set.univ := by
        refine Set.eq_univ_of_forall fun ψ => ⟨mem_maximizers.2 ⟨Finset.mem_univ _, fun y _ => ?_⟩,
          fun y hy => ?_⟩
        · fin_cases y
          · exact h2.le
          · exact le_rfl
        · fin_cases y
          · exact absurd ((mem_maximizers.1 hy).2 1 (Finset.mem_univ _)) (not_le.2 h2)
          · exact le_rfl
      rw [h3, probReal_univ]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) m
    · rw [Set.indicator_of_notMem (show m ∉ {m | (1 - p) * b 0 m < p * b 1 m} from hc)]
      exact measureReal_nonneg
  · refine integral_mono_ae hint ((integrable_const 1).indicator m2) ?_
    filter_upwards [hr] with m hm
    by_cases hc : (1 - p) * b 0 m ≤ p * b 1 m
    · rw [Set.indicator_of_mem (show m ∈ {m | (1 - p) * b 0 m ≤ p * b 1 m} from hc)]
      exact measureReal_le_one
    · have h2 := hm.2.2 (not_le.1 hc)
      have h3 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', recognitionUtility x s' ∂q m) W
          Finset.univ 1} = ∅ := Set.eq_empty_of_forall_notMem fun ψ hψ =>
        absurd ((mem_maximizers.1 hψ.1).2 0 (Finset.mem_univ _)) (not_le.2 h2)
      rw [h3, measureReal_empty]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) m

/-- **The formula of the book** (Strzalecki, p. 71): if the likelihood ratio has no atom at
`(1 - p) / p`, then `ρ^{p,s}(c) = β(L((1 - p) / p)|s)`, for positive densities. -/
theorem claim_5_2_choice {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hb : ∀ s, Measurable (b s))
    (hb0 : ∀ s m, 0 < b s m)
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q : Kernel M (Fin 2)}
    {ρ : Fin 2 → SCF (Fin 2)} (h : BayesRep (finiteLaw (hrPrior p)) β q recognitionUtility ρ)
    (s : Fin 2) (hs : ∀ᵐ m ∂β s, b 1 m / b 0 m ≠ (1 - p) / p) :
    (ρ s).P Finset.univ 1 = (β s).real {m | (1 - p) / p < b 1 m / b 0 m} := by
  obtain ⟨h1, h2⟩ := claim_5_2_choice_bounds hp hb (fun s m => (hb0 s m).le) hβ h s
  have e1 : {m | (1 - p) / p < b 1 m / b 0 m} = {m | (1 - p) * b 0 m < p * b 1 m} := by
    ext m
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, div_lt_div_iff₀ hp.1 (hb0 0 m), mul_comm (b 1 m)]
  have e2 : (β s).real {m | (1 - p) * b 0 m ≤ p * b 1 m} =
      (β s).real {m | (1 - p) * b 0 m < p * b 1 m} := by
    refine measureReal_congr ?_
    filter_upwards [hs] with m hm
    refine propext ⟨fun h3 => lt_of_le_of_ne h3 fun h4 => hm ?_, fun h3 => le_of_lt h3⟩
    rw [div_eq_div_iff (hb0 0 m).ne' hp.1.ne', mul_comm (b 1 m)]
    exact h4.symm
  rw [e1]
  exact le_antisymm (h2.trans e2.le) h1

omit [MeasurableSpace M] in
/-- The sets `L(k)` where the likelihood ratio exceeds `k` decrease in `k` (Strzalecki, p. 71). -/
theorem claim_5_2_nested (l : M → ℝ) : Antitone fun k => {m | k < l m} :=
  fun _ _ hk _ hm => lt_of_le_of_lt hk hm

/-- **Frequency-dependence** (Strzalecki, p. 71): in every state the probability that the subject
names `c` increases in the prior probability of `c`, for a fixed experiment. The posteriors and
the tie-breakers may be different for the two priors. -/
theorem claim_5_2_frequency {p p' : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp' : p' ∈ Set.Ioo (0 : ℝ) 1)
    (hpp : p < p') (hb : ∀ s, Measurable (b s)) (hb0 : ∀ s m, 0 ≤ b s m)
    (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) {q q' : Kernel M (Fin 2)}
    {ρ ρ' : Fin 2 → SCF (Fin 2)}
    (h : BayesRep (finiteLaw (hrPrior p)) β q recognitionUtility ρ)
    (h' : BayesRep (finiteLaw (hrPrior p')) β q' recognitionUtility ρ') (s : Fin 2) :
    (ρ s).P Finset.univ 1 ≤ (ρ' s).P Finset.univ 1 := by
  have := h.experiment
  refine (claim_5_2_choice_bounds hp hb hb0 hβ h s).2.trans
    (le_trans ?_ (claim_5_2_choice_bounds hp' hb hb0 hβ h' s).1)
  have hpos : ∀ᵐ m ∂β s, 0 < b s m := by
    rw [hβ, ae_withDensity_iff (hb s).ennreal_ofReal]
    exact Filter.Eventually.of_forall fun m hm =>
      ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hm)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hpos] with m hm h1
  have h2 : (1 - p) * b 0 m ≤ p * b 1 m := h1
  change (1 - p') * b 0 m < p' * b 1 m
  have h4 := mul_nonneg (sub_nonneg.2 hpp.le) (hb0 0 m)
  have h5 := mul_nonneg (sub_nonneg.2 hpp.le) (hb0 1 m)
  fin_cases s
  · have h6 : 0 < (p' - p) * b 0 m := mul_pos (sub_pos.2 hpp) hm
    linarith
  · have h6 : 0 < (p' - p) * b 1 m := mul_pos (sub_pos.2 hpp) hm
    linarith

/-- **The ROC curve is above the diagonal** (Strzalecki, Figure 5.2, p. 72): for every cutoff `k` of
the likelihood ratio, naming `c` is at least as likely if the character is `c` as if it is `e`. -/
theorem figure_5_2 {k : ℝ} (hb : ∀ s, Measurable (b s)) (hb0 : ∀ s m, 0 ≤ b s m)
    [IsMarkovKernel β] (hβ : ∀ s, β s = ν.withDensity fun m => ENNReal.ofReal (b s m)) :
    (β 0).real {m | k * b 0 m < b 1 m} ≤ (β 1).real {m | k * b 0 m < b 1 m} := by
  have hm : MeasurableSet {m | k * b 0 m < b 1 m} :=
    measurableSet_lt ((hb 0).const_mul _) (hb 1)
  have key : ∀ (s s' : Fin 2) (E : Set M), MeasurableSet E → (∀ m ∈ E, b s m ≤ b s' m) →
      (β s).real E ≤ (β s').real E := by
    intro s s' E hE h
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [hβ, hβ, withDensity_apply _ hE, withDensity_apply _ hE]
    exact setLIntegral_mono (hb s').ennreal_ofReal fun m hm => ENNReal.ofReal_le_ofReal (h m hm)
  rcases le_total 1 k with hk | hk
  · refine key 0 1 _ hm fun m h => ?_
    have h1 : k * b 0 m < b 1 m := h
    linarith [mul_nonneg (sub_nonneg.2 hk) (hb0 0 m)]
  · have h1 := key 1 0 _ hm.compl fun m h => by
      have h2 : b 1 m ≤ k * b 0 m := not_lt.1 h
      linarith [mul_nonneg (sub_nonneg.2 hk) (hb0 0 m)]
    rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm] at h1
    linarith

end Strzalecki.BayesianChoice
