/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.CoinMeasures
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# The Bayesian model of a coin with an unknown parameter

Gilboa, Section 6.3.1 (pp. 61-62). A prior on the parameter `p` in `[0, 1]` and independent tosses
given `p` determine one joint probability for the parameter and the observations. This module
proves existence and uniqueness of the joint probability, both conditional distributions, and
that the beta distributions are a conjugate family (footnote 31).
-/

namespace Gilboa.StatesEvidence

open MeasureTheory ProbabilityTheory

theorem measurable_coinMeasure : Measurable coinMeasure := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i ↦ ht i (Set.mem_univ i)
  have h : (fun p ↦ coinMeasure p ((s : Set ℕ).pi t)) =
      fun p ↦ ∏ i ∈ s, bernoulliMeasure true false p (t i) := by
    funext p
    exact Measure.infinitePi_pi _ fun i _ ↦ ht' i
  rw [h]
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  simp only [bernoulliMeasure, Measure.add_apply, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  refine (Measurable.mul_const ?_ _).add (Measurable.mul_const ?_ _)
  · exact (by fun_prop : Measurable fun p : unitInterval ↦
      unitInterval.toNNReal p).coe_nnreal_ennreal
  · exact (by fun_prop : Measurable fun p : unitInterval ↦
      unitInterval.toNNReal (unitInterval.symm p)).coe_nnreal_ennreal

/-- The law of the observations given the parameter `p`. -/
noncomputable def coinKernel : Kernel unitInterval (ℕ → Bool) :=
  ⟨coinMeasure, measurable_coinMeasure⟩

theorem coinKernel_apply (p : unitInterval) : coinKernel p = coinMeasure p := rfl

theorem coinKernel_isMarkov : IsMarkovKernel coinKernel :=
  ⟨fun p ↦ by rw [coinKernel_apply]; infer_instance⟩

/-- The joint probability of the parameter and the observations for the prior `ν`. -/
noncomputable def bayesModel (ν : Measure unitInterval) : Measure (unitInterval × (ℕ → Bool)) :=
  ν ⊗ₘ coinKernel

theorem bayesModel_isProbability (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (bayesModel ν) := by
  have := coinKernel_isMarkov
  rw [bayesModel]
  infer_instance

theorem bayesModel_prod (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    bayesModel ν (B ×ˢ E) = ∫⁻ p in B, coinMeasure p E ∂ν := by
  have := coinKernel_isMarkov
  exact Measure.compProd_apply_prod hB hE

theorem bayesModel_real_prod (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    (bayesModel ν).real (B ×ˢ E) = ∫ p in B, (coinMeasure p).real E ∂ν := by
  rw [measureReal_def, bayesModel_prod ν hB hE]
  exact (integral_toReal ((Measure.measurable_coe hE).comp measurable_coinMeasure).aemeasurable
    (Filter.Eventually.of_forall fun p ↦ measure_lt_top _ _)).symm

/-- **One joint probability** (Gilboa, p. 62). For a prior `ν` on `[0, 1]` there is exactly one
probability on parameters and observations such that the parameter has law `ν` and, conditional on
`p`, the observations are independent with probability `p` of success. -/
theorem claim_6_3_1_unique_joint (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    ∃! l : Measure (unitInterval × (ℕ → Bool)),
      ∃ _ : IsProbabilityMeasure l, l.fst = ν ∧ ∀ᵐ p ∂ν, l.condKernel p = coinMeasure p := by
  have := coinKernel_isMarkov
  have hP := bayesModel_isProbability ν
  have hfst : (bayesModel ν).fst = ν := Measure.fst_compProd ν coinKernel
  refine ⟨bayesModel ν, ⟨hP, hfst, ?_⟩, ?_⟩
  · have h := eq_condKernel_of_measure_eq_compProd (ρ := bayesModel ν) coinKernel
      (by rw [hfst]; rfl)
    rw [hfst] at h
    filter_upwards [h] with p hp
    rw [← hp, coinKernel_apply]
  · rintro l ⟨hl, h1, h2⟩
    have h3 := l.disintegrate l.condKernel
    rw [h1] at h3
    rw [← h3, bayesModel]
    exact Measure.compProd_congr h2

/-- **The joint probability of the parameter and a sample** (Gilboa, pp. 61-62): the integral over
the prior of the product of the probabilities of the results. -/
theorem claim_6_3_1_joint_formula (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) (w : ℕ → Bool) (n : ℕ) :
    (bayesModel ν).real (B ×ˢ cylinderOf w n) =
      ∫ p in B, ∏ i ∈ Finset.range n, coinWeight p (w i) ∂ν := by
  rw [bayesModel_real_prod ν hB (measurableSet_cylinderOf w n)]
  simp only [claim_4_1_2_cylinder]

/-- The event that the first `n` observations are those of `w`. -/
def sampleEvent (w : ℕ → Bool) (n : ℕ) : Set (unitInterval × (ℕ → Bool)) :=
  Set.univ ×ˢ cylinderOf w n

theorem measurableSet_sampleEvent (w : ℕ → Bool) (n : ℕ) : MeasurableSet (sampleEvent w n) :=
  MeasurableSet.univ.prod (measurableSet_cylinderOf w n)

/-- The posterior belief about the parameter after the sample `w 0, ..., w (n - 1)`. -/
noncomputable def posterior (ν : Measure unitInterval) (w : ℕ → Bool) (n : ℕ) :
    Measure unitInterval :=
  (cond (bayesModel ν) (sampleEvent w n)).fst

theorem posterior_apply (ν : Measure unitInterval) (w : ℕ → Bool) (n : ℕ)
    {B : Set unitInterval} (hB : MeasurableSet B) :
    posterior ν w n B = (bayesModel ν (sampleEvent w n))⁻¹ *
      bayesModel ν (B ×ˢ cylinderOf w n) := by
  rw [posterior, Measure.fst_apply hB, cond_apply (measurableSet_sampleEvent w n)]
  congr 2
  ext x
  simp [sampleEvent, and_comm]

/-- **Bayesian updating of the parameter** (Gilboa, p. 62). The posterior probability of `B` is the
integral of the likelihood over `B`, divided by its integral over all parameters. -/
theorem claim_6_3_1_posterior (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) (w : ℕ → Bool) (n : ℕ) :
    (posterior ν w n).real B =
      (∫ p in B, ∏ i ∈ Finset.range n, coinWeight p (w i) ∂ν) /
        ∫ p, ∏ i ∈ Finset.range n, coinWeight p (w i) ∂ν := by
  rw [measureReal_def, posterior_apply ν w n hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, claim_6_3_1_joint_formula ν hB, sampleEvent,
    claim_6_3_1_joint_formula ν MeasurableSet.univ, Measure.restrict_univ, div_eq_inv_mul]

/-- The number of successes among the first `n` terms of `w`. -/
def successes (w : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter fun i ↦ w i = true).card

/-- The number of failures among the first `n` terms of `w`. -/
def failures (w : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter fun i ↦ ¬ w i = true).card

/-- The likelihood depends on the sample only through the numbers of successes and failures. -/
theorem likelihood_eq (p : ℝ) (w : ℕ → Bool) (n : ℕ) :
    ∏ i ∈ Finset.range n, coinWeight p (w i) = p ^ successes w n * (1 - p) ^ failures w n := by
  simp only [coinWeight, Finset.prod_ite, Finset.prod_const, successes, failures]

/-- The beta distribution as a prior on `[0, 1]`. -/
noncomputable def betaPrior (a b : ℝ) : Measure unitInterval :=
  (betaMeasure a b).comap Subtype.val

theorem betaPrior_apply (a b : ℝ) {B : Set unitInterval} (hB : MeasurableSet B) :
    betaPrior a b B = ∫⁻ x in Subtype.val '' B, betaPDF a b x := by
  rw [betaPrior, Measure.comap_apply _ Subtype.val_injective
    (fun s hs ↦ measurableSet_Icc.subtype_image hs) _ hB, betaMeasure,
    withDensity_apply _ (measurableSet_Icc.subtype_image hB)]

theorem betaPrior_isProbability {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaPrior a b) := by
  constructor
  rw [betaPrior_apply a b MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype,
    ← lintegral_betaPDF_eq_one ha hb]
  refine setLIntegral_eq_of_support_subset fun x hx ↦ ?_
  by_contra h
  refine hx ?_
  rcases lt_or_ge x 0 with h0 | h0
  · exact betaPDF_eq_zero_of_nonpos h0.le
  · exact betaPDF_eq_zero_of_one_le (not_lt.1 fun h1 ↦ h ⟨h0, h1.le⟩)

theorem betaPDF_mul_likelihood {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ) (x : ℝ) :
    betaPDF a b x * ENNReal.ofReal (x ^ k * (1 - x) ^ m) =
      ENNReal.ofReal (beta (a + k) (b + m) / beta a b) * betaPDF (a + k) (b + m) x := by
  have h1 := beta_pos ha hb
  have h2 : 0 < beta (a + k) (b + m) := beta_pos (by positivity) (by positivity)
  rw [betaPDF, betaPDF, ← ENNReal.ofReal_mul (div_pos h2 h1).le]
  by_cases hx : 0 < x ∧ x < 1
  · have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hx0 := hx.1
    rw [← ENNReal.ofReal_mul (betaPDFReal_pos hx.1 hx.2 ha hb).le]
    congr 1
    simp only [betaPDFReal, hx, and_self, ite_true]
    rw [show a + k - 1 = a - 1 + k by ring, show b + m - 1 = b - 1 + m by ring,
      Real.rpow_add hx0, Real.rpow_add hx1, Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  · simp [betaPDFReal, hx]

/-- **The beta distributions are a conjugate family** (Gilboa, footnote 31, p. 62). If the prior is
the beta distribution with parameters `a` and `b`, the posterior after a sample with `k` successes
and `m` failures is the beta distribution with parameters `a + k` and `b + m`. -/
theorem claim_6_3_1_beta_conjugate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℕ → Bool) (n : ℕ) :
    posterior (betaPrior a b) w n = betaPrior (a + successes w n) (b + failures w n) := by
  have hP := betaPrior_isProbability ha hb
  have hQ : IsProbabilityMeasure (betaPrior (a + successes w n) (b + failures w n)) :=
    betaPrior_isProbability (by positivity) (by positivity)
  set c : ENNReal := ENNReal.ofReal (beta (a + successes w n) (b + failures w n) / beta a b)
    with hc
  have hcpos : 0 < beta (a + successes w n) (b + failures w n) / beta a b :=
    div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha hb)
  have key : ∀ B : Set unitInterval, MeasurableSet B →
      bayesModel (betaPrior a b) (B ×ˢ cylinderOf w n) =
        c * betaPrior (a + successes w n) (b + failures w n) B := by
    intro B hB
    have hB' : MeasurableSet (Subtype.val '' B : Set ℝ) := measurableSet_Icc.subtype_image hB
    have hL : Measurable fun x : ℝ ↦
        ENNReal.ofReal (x ^ successes w n * (1 - x) ^ failures w n) := by fun_prop
    have hd : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
    have hd' : Measurable (betaPDF (a + successes w n) (b + failures w n)) :=
      (measurable_betaPDFReal _ _).ennreal_ofReal
    have hemb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [bayesModel_prod _ hB (measurableSet_cylinderOf w n), betaPrior_apply _ _ hB,
      ← lintegral_const_mul _ hd']
    have h1 : ∀ p : unitInterval, coinMeasure p (cylinderOf w n) =
        ENNReal.ofReal ((p : ℝ) ^ successes w n * (1 - p) ^ failures w n) := by
      intro p
      rw [← likelihood_eq, ← claim_4_1_2_cylinder, ofReal_measureReal]
    simp only [h1]
    have h2 : (betaPrior a b).restrict B =
        ((betaMeasure a b).restrict (Subtype.val '' B)).comap Subtype.val := by
      rw [betaPrior, hemb.restrict_comap]
    have hsub : (Subtype.val '' B : Set ℝ) ⊆ Set.range (Subtype.val : unitInterval → ℝ) :=
      Set.image_subset_range _ _
    rw [h2, ← hemb.lintegral_map (fun x : ℝ ↦
      ENNReal.ofReal (x ^ successes w n * (1 - x) ^ failures w n)), hemb.map_comap,
      Measure.restrict_restrict' hB', Set.inter_eq_right.2 hsub, betaMeasure,
      restrict_withDensity hB', lintegral_withDensity_eq_lintegral_mul _ hd hL]
    refine lintegral_congr fun x ↦ ?_
    exact betaPDF_mul_likelihood ha hb _ _ x
  have huniv := key Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one] at huniv
  ext B hB
  rw [posterior_apply _ _ _ hB, key B hB, sampleEvent, huniv, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hcpos).ne' ENNReal.ofReal_ne_top, one_mul]

end Gilboa.StatesEvidence
