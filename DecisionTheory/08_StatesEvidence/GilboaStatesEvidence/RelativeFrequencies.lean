/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.CoinMeasures
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance

/-!
# Relative frequencies

Gilboa, Sections 5.1, 5.2.1 and 5.3 (pp. 31-34, 51-55). This module states the laws of large numbers
and the central limit theorem that the text relies on, for averages and for the relative frequency
of an event; gives a bound on the distance between frequency and probability; and proves two
warnings of the text: a coin that settles on heads after `N` tosses cannot be told from a fair coin
by any procedure that uses the first `N` tosses only, and the frequency found in a database depends
on the part of the database that is considered relevant.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **The strong law of large numbers** (Gilboa, p. 31). The averages of independent and identically
distributed integrable random variables converge to the expectation with probability one. -/
theorem claim_5_1_strong_law (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  strong_law_ae_real X hint (fun _ _ hij ↦ hindep.indepFun hij) hident

/-- **The weak law of large numbers** (Gilboa, pp. 31-32). For every `ε > 0` the probability that
the average is at least `ε` away from the expectation tends to zero. -/
theorem claim_5_1_weak_law (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / n - ∫ ω, X 0 ω ∂μ|}) atTop
      (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) μ := by
    intro n
    exact ((Finset.aemeasurable_fun_sum _ fun i _ ↦
      (hident i).aemeasurable_fst).div_const _).aestronglyMeasurable
  have h := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae hmeas
    (claim_5_1_strong_law X hint hindep hident)) ε hε
  simpa only [Real.dist_eq] using h

/-- The relative frequency of the events `A 0, ..., A (n - 1)` in the state `ω`: the average of
their indicators. -/
noncomputable def relativeFrequency (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) / n

theorem indicator_law {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {p : ℝ}
    (hp : ∀ i, μ.real (A i) = p) (i : ℕ) :
    IdentDistrib ((A i).indicator fun _ ↦ (1 : ℝ)) ((A 0).indicator fun _ ↦ (1 : ℝ)) μ μ := by
  classical
  refine ⟨(measurable_const.indicator (hA i)).aemeasurable,
    (measurable_const.indicator (hA 0)).aemeasurable, ?_⟩
  have heq : ∀ i, μ (A i) = ENNReal.ofReal p := fun i ↦ by
    rw [← hp i, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hc : ∀ i, μ (A i)ᶜ = 1 - ENNReal.ofReal p := fun i ↦ by
    rw [measure_compl (hA i) (measure_ne_top _ _), measure_univ, heq]
  ext s hs
  rw [Measure.map_apply (measurable_const.indicator (hA i)) hs,
    Measure.map_apply (measurable_const.indicator (hA 0)) hs,
    Set.indicator_const_preimage_eq_union, Set.indicator_const_preimage_eq_union]
  split_ifs <;> simp [heq, hc]

/-- **Frequencies converge to the probability** (Gilboa, pp. 31-32). For independent events with the
same probability `p`, the relative frequency of occurrence converges to `p` with probability one. -/
theorem claim_5_1_relative_frequency {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hindep : iIndepSet A μ) {p : ℝ} (hp : ∀ i, μ.real (A i) = p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ relativeFrequency A n ω) atTop (𝓝 p) := by
  have h := claim_5_1_strong_law (μ := μ) (fun i ↦ (A i).indicator fun _ ↦ (1 : ℝ))
    ((integrable_const 1).indicator (hA 0)) hindep.iIndepFun_indicator (indicator_law hA hp)
  rw [integral_indicator_const _ (hA 0), hp 0, smul_eq_mul, mul_one] at h
  exact h

/-- **The expected number of thefts** (Gilboa, p. 32). Among `n` events of probability `p` each, the
expected number that occur is `n p`, independent or not. -/
theorem claim_5_1_expected_count {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {p : ℝ}
    (hp : ∀ i, μ.real (A i) = p) (n : ℕ) :
    ∫ ω, ∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = n * p := by
  rw [integral_finsetSum _ fun i _ ↦ (integrable_const 1).indicator (hA i)]
  simp [integral_indicator_const _ (hA _), hp]

/-- **Out of 10,000 cars** (Gilboa, p. 32): with probability `1%` each, one expects `100` thefts. -/
theorem claim_5_1_ten_thousand_cars {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, μ.real (A i) = 1 / 100) :
    ∫ ω, ∑ i ∈ Finset.range 10000, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = 100 := by
  rw [claim_5_1_expected_count hA hp]
  norm_num

/-- **The distribution of the average** (Gilboa, p. 32). By the central limit theorem, `√n` times
the error of the average converges in distribution to a normal variable with mean zero and the
variance of a single observation. -/
theorem claim_5_1_central_limit {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] (X : ℕ → Ω → ℝ) (hX : MemLp (X 0) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (variance (X 0) μ).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * ((∑ i ∈ Finset.range n, X i ω) / n - ∫ ω, X 0 ω ∂μ)) atTop Y
      (fun _ ↦ μ) μ' := by
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hindep hident
  have heq : (fun (n : ℕ) ω ↦ √n * ((∑ i ∈ Finset.range n, X i ω) / n - ∫ ω, X 0 ω ∂μ)) =
      fun (n : ℕ) ω ↦ (√n)⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * ∫ ω, X 0 ω ∂μ) := by
    funext n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 hn'
      have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
      field_simp
      rw [pow_two, hsq]
  rw [heq]
  exact h

/-- **How close is the frequency?** (Gilboa, p. 32). Without knowing `p`, the probability that the
frequency in `n` independent observations is off by `ε` or more is at most `1 / (4 n ε²)`. -/
theorem claim_5_1_error_bound {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hindep : iIndepSet A μ) {p : ℝ} (hp : ∀ i, μ.real (A i) = p) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) : μ.real {ω | ε ≤ |relativeFrequency A n ω - p|} ≤ 1 / (4 * n * ε ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let X : ℕ → Ω → ℝ := fun i ↦ (A i).indicator fun _ ↦ (1 : ℝ)
  have hXm : ∀ i, Measurable (X i) := fun i ↦ measurable_const.indicator (hA i)
  have hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ae_of_all _ fun ω ↦ by
    by_cases h : ω ∈ A i <;> simp [X, h]
  have hXL : ∀ i, MemLp (X i) 2 μ := fun i ↦
    memLp_of_bounded (hXb i) (hXm i).aestronglyMeasurable 2
  have hvar : variance (∑ i ∈ Finset.range n, X i) μ ≤ n / 4 := by
    rw [IndepFun.variance_sum (fun i _ ↦ hXL i) fun i _ j _ hij ↦
      hindep.iIndepFun_indicator.indepFun hij]
    calc ∑ i ∈ Finset.range n, variance (X i) μ ≤ ∑ _i ∈ Finset.range n, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (variance_le_sq_of_bounded (hXb i)
            (hXm i).aemeasurable).trans_eq (by norm_num)
      _ = n / 4 := by simp [div_eq_mul_inv]
  have hmean : ∫ ω, (∑ i ∈ Finset.range n, X i) ω ∂μ = n * p := by
    simpa [X] using claim_5_1_expected_count hA hp n
  have h := meas_ge_le_variance_div_sq (memLp_finsetSum' (Finset.range n) fun i _ ↦ hXL i)
    (show 0 < n * ε by positivity)
  rw [hmean] at h
  have hset : {ω | ε ≤ |relativeFrequency A n ω - p|} =
      {ω | n * ε ≤ |(∑ i ∈ Finset.range n, X i) ω - n * p|} := by
    ext ω
    have : (∑ i ∈ Finset.range n, X i) ω - n * p = n * (relativeFrequency A n ω - p) := by
      rw [relativeFrequency, Finset.sum_apply]
      field_simp
      rfl
    simp only [Set.mem_ofPred_eq, this, abs_mul, abs_of_pos hn', mul_le_mul_iff_right₀ hn']
  rw [hset, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))]
  calc variance (∑ i ∈ Finset.range n, X i) μ / (n * ε) ^ 2 ≤ n / 4 / (n * ε) ^ 2 := by gcongr
    _ = 1 / (4 * n * ε ^ 2) := by
      field_simp

/-- The sequence of tosses that agrees with `ω` for the first `N` tosses and is heads (`true`) in
each and every later toss (Gilboa, p. 33). -/
def settleAfter (N : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i ↦ if i < N then ω i else true

/-- The law of a coin that is tossed fairly `N` times and then always comes up heads. -/
noncomputable def settlingCoin (p : unitInterval) (N : ℕ) : Measure (ℕ → Bool) :=
  (coinMeasure p).map (settleAfter N)

theorem measurable_settleAfter (N : ℕ) : Measurable (settleAfter N) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases h : i < N
  · simpa [settleAfter, h] using measurable_pi_apply i
  · simp [settleAfter, h]

/-- **No procedure based on the past gives a warning** (Gilboa, p. 33). Any statistic of the first
`N` tosses has the same distribution under the coin that settles on heads after `N` tosses as under
the coin that keeps its behaviour. The book has `N = 1,000,000` and a fair coin. -/
theorem claim_5_2_1_no_warning {α : Type*} (p : unitInterval) (N : ℕ) (T : (Fin N → Bool) → α)
    (s : Set α) : settlingCoin p N {ω | T (fun i ↦ ω i) ∈ s} =
      coinMeasure p {ω | T (fun i ↦ ω i) ∈ s} := by
  have hm : Measurable fun (ω : ℕ → Bool) (i : Fin N) ↦ ω i :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hs : MeasurableSet {ω : ℕ → Bool | T (fun i : Fin N ↦ ω i) ∈ s} :=
    hm (Set.toFinite (T ⁻¹' s)).measurableSet
  rw [settlingCoin, Measure.map_apply (measurable_settleAfter N) hs]
  congr 1
  ext ω
  simp [settleAfter]

/-- **The behaviour does change** (Gilboa, p. 33). The coin that settles on heads has limit
frequency one with probability one, whereas the coin that does not settle has limit frequency `p`
(one half in the book). -/
theorem claim_5_2_1_coin_changes (p : unitInterval) (N : ℕ) :
    (∀ᵐ ω ∂settlingCoin p N, HasFrequency ω 1) ∧ ∀ᵐ ω ∂coinMeasure p, HasFrequency ω p := by
  refine ⟨?_, claim_4_1_2_law_of_large_numbers p⟩
  rw [settlingCoin, ae_map_iff (measurable_settleAfter N).aemeasurable
    (measurableSet_hasFrequency 1)]
  refine ae_of_all _ fun ω ↦ ?_
  have h := (hasFrequency_const true).congr_of_eventually (η := settleAfter N ω) (n := N)
    fun i hi ↦ by simp [settleAfter, not_lt.2 hi]
  simpa [bitReal] using h

/-- The frequency of success among the records in a part `D` of a database. -/
noncomputable def databaseFrequency {ι : Type*} (D : Finset ι) (win : ι → Prop)
    [DecidablePred win] : ℝ := ((D.filter win).card : ℝ) / D.card

/-- **The choice of the relevant database matters** (Gilboa, pp. 52-54). In this set of ten patients
the survival rate is one half overall, four fifths among those of my gender, and zero among those of
my gender and age. -/
theorem claim_5_3_reference_class :
    ∃ (all gender genderAndAge : Finset (Fin 10)) (survived : Fin 10 → Bool),
      genderAndAge ⊆ gender ∧ gender ⊆ all ∧ genderAndAge.Nonempty ∧
        databaseFrequency all (fun i ↦ survived i = true) = 1 / 2 ∧
        databaseFrequency gender (fun i ↦ survived i = true) = 4 / 5 ∧
        databaseFrequency genderAndAge (fun i ↦ survived i = true) = 0 := by
  refine ⟨Finset.univ, {0, 1, 2, 3, 9}, {9}, fun i ↦ decide ((i : ℕ) < 5), by decide, by decide,
    by decide, ?_, ?_, ?_⟩
  · rw [databaseFrequency, show ((Finset.univ : Finset (Fin 10)).filter fun i : Fin 10 ↦
      decide ((i : ℕ) < 5) = true).card = 5 by decide]
    norm_num
  · rw [databaseFrequency, show (({0, 1, 2, 3, 9} : Finset (Fin 10)).filter fun i : Fin 10 ↦
      decide ((i : ℕ) < 5) = true).card = 4 by decide,
      show ({0, 1, 2, 3, 9} : Finset (Fin 10)).card = 5 by decide]
    norm_num
  · rw [databaseFrequency, show (({9} : Finset (Fin 10)).filter fun i : Fin 10 ↦
      decide ((i : ℕ) < 5) = true).card = 0 by decide]
    norm_num

/-- **Identical patients** (Gilboa, pp. 53-54). If no record has exactly my characteristics, asking
for records identical to mine leaves an empty database. -/
theorem claim_5_3_identical_patients {ι C : Type*} [DecidableEq C] (D : Finset ι) (x : ι → C)
    (me : C) (h : ∀ i ∈ D, x i ≠ me) : D.filter (fun i ↦ x i = me) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun i hi ↦ h i hi

end Gilboa.StatesEvidence
