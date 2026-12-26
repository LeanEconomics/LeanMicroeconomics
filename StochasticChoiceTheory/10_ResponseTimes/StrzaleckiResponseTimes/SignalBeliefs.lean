/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.WaldValue
import StrzaleckiResponseTimes.StoppingModel
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Beliefs in the two-state stopping problem

Strzalecki, *Stochastic Choice Theory*, Section 9.3 (pp. 125-126), for arbitrary message laws that
are i.i.d. conditional on the state. The states, and the options that are correct in them, are the
two values of `Bool`: `true` stands for the book's `ℓ` and `false` for `r`.

The joint law of the state and the messages, the posterior belief given by Bayes' rule, the proof
that it is the conditional probability of the state given the history, and the law of motion of the
belief.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {M : Type*} [MeasurableSpace M]

/-- The law on histories of length `t` of messages that are i.i.d. with law `μ`. -/
theorem infinitePi_map_prefixOf (μ : Measure M) [IsProbabilityMeasure μ] (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (prefixOf t) = Measure.pi fun _ : Fin t => μ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_prefixOf t) (MeasurableSet.univ_pi hs)]
  have h : prefixOf t ⁻¹' (Set.univ.pi s) = Set.pi (Finset.range t : Finset ℕ)
      (fun i => if hi : i < t then s ⟨i, hi⟩ else Set.univ) := by
    ext m
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio]
    refine ⟨fun h i hi => ?_, fun h i => ?_⟩
    · simp only [hi, ↓reduceDIte]
      exact h ⟨i, hi⟩
    · have := h i i.isLt
      simp only [i.isLt, ↓reduceDIte] at this
      exact this
  rw [h, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp only [i.isLt, ↓reduceDIte, Fin.eta]
  · intro i hi
    have hi' : i < t := Finset.mem_range.1 hi
    simpa only [hi', ↓reduceDIte] using hs ⟨i, hi'⟩

/-- A product of laws with densities has the product density. -/
theorem pi_withDensity (ν : Measure M) [IsProbabilityMeasure ν] {f : M → ℝ}
    (h0 : ∀ m, 0 ≤ f m) (hi : Integrable f ν) (t : ℕ) :
    (Measure.pi fun _ : Fin t => ν.withDensity fun m => ENNReal.ofReal (f m)) =
      (Measure.pi fun _ : Fin t => ν).withDensity
        fun h => ENNReal.ofReal (∏ i, f (h i)) := by
  have : IsFiniteMeasure (ν.withDensity fun m => ENNReal.ofReal (f m)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun _ => f) fun i => hi.mono_measure Measure.restrict_le_self)
      (ae_of_all _ fun h => Finset.prod_nonneg fun i _ => h0 _),
    integral_fintype_prod_eq_prod (fun _ => f),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg h0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal
    (hi.mono_measure Measure.restrict_le_self) (ae_of_all _ h0)]

/-- The law of a message in the state `s`. -/
noncomputable def messageLaw (S : SignalPair M) (s : Bool) : Measure M :=
  S.ref.withDensity fun m => ENNReal.ofReal (bif s then S.dl m else S.dr m)

theorem isProbabilityMeasure_messageLaw (S : SignalPair M) (s : Bool) :
    IsProbabilityMeasure (messageLaw S s) := by
  constructor
  rw [messageLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  cases s
  · simp only [Bool.cond_false]
    rw [← ofReal_integral_eq_lintegral_ofReal S.dr_int (ae_of_all _ S.dr_nonneg), S.dr_one,
      ENNReal.ofReal_one]
  · simp only [Bool.cond_true]
    rw [← ofReal_integral_eq_lintegral_ofReal S.dl_int (ae_of_all _ S.dl_nonneg), S.dl_one,
      ENNReal.ofReal_one]

/-- The dynamic experiment: in the state `s` the messages are i.i.d. with law `messageLaw S s`. -/
noncomputable def iidExperiment (S : SignalPair M) : Kernel Bool (ℕ → M) :=
  Kernel.ofFunOfCountable fun s => Measure.infinitePi fun _ => messageLaw S s

/-- The prior that gives probability `p` to the state `true`. -/
noncomputable def binaryPrior (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The joint law of the state and the messages. -/
noncomputable def iidLaw (S : SignalPair M) (p : ℝ) : Measure (Bool × (ℕ → M)) :=
  (binaryPrior p) ⊗ₘ (iidExperiment S)

theorem isMarkovKernel_iidExperiment (S : SignalPair M) : IsMarkovKernel (iidExperiment S) :=
  ⟨fun s => by
    have := isProbabilityMeasure_messageLaw S s
    exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => messageLaw S s))⟩

theorem isProbabilityMeasure_binaryPrior {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (binaryPrior p) := by
  constructor
  simp only [binaryPrior, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

theorem isProbabilityMeasure_iidLaw (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (iidLaw S p) := by
  have := isProbabilityMeasure_binaryPrior h0 h1
  have := isMarkovKernel_iidExperiment S
  unfold iidLaw
  infer_instance

/-- Integrals under the joint law are averages over the two states. -/
theorem integral_iidLaw (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {G : Bool × (ℕ → M) → ℝ} (hG : Integrable G (iidLaw S p)) :
    ∫ ω, G ω ∂(iidLaw S p) = p * ∫ m, G (true, m) ∂(iidExperiment S true) +
      (1 - p) * ∫ m, G (false, m) ∂(iidExperiment S false) := by
  have := isProbabilityMeasure_binaryPrior h0 h1
  have := isMarkovKernel_iidExperiment S
  unfold iidLaw at hG ⊢
  rw [Measure.integral_compProd hG, binaryPrior, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - p), smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

/-- The weight of the state `true` after the history `h`: prior times likelihood. -/
noncomputable def weightL (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin t → M) : ℝ :=
  p * ∏ i, S.dl (h i)

/-- The weight of the state `false` after the history `h`: prior times likelihood. -/
noncomputable def weightR (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin t → M) : ℝ :=
  (1 - p) * ∏ i, S.dr (h i)

/-- The posterior probability of the state `true` after the history `h`, by Bayes' rule. -/
noncomputable def posterior (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin t → M) : ℝ :=
  weightL S p h / (weightL S p h + weightR S p h)

theorem weightL_nonneg (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) {t : ℕ} (h : Fin t → M) :
    0 ≤ weightL S p h := mul_nonneg h0 (Finset.prod_nonneg fun _ _ => S.dl_nonneg _)

theorem weightR_nonneg (S : SignalPair M) {p : ℝ} (h1 : p ≤ 1) {t : ℕ} (h : Fin t → M) :
    0 ≤ weightR S p h :=
  mul_nonneg (sub_nonneg.2 h1) (Finset.prod_nonneg fun _ _ => S.dr_nonneg _)

theorem measurable_weightL (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable (weightL S p (t := t)) :=
  (Finset.measurable_prod _ fun i _ => S.dl_meas.comp (measurable_pi_apply i)).const_mul p

theorem measurable_weightR (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable (weightR S p (t := t)) :=
  (Finset.measurable_prod _ fun i _ => S.dr_meas.comp (measurable_pi_apply i)).const_mul (1 - p)

theorem measurable_posterior (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Measurable (posterior S p (t := t)) :=
  (measurable_weightL S p t).div ((measurable_weightL S p t).add (measurable_weightR S p t))

theorem posterior_mem (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ}
    (h : Fin t → M) : 0 ≤ posterior S p h ∧ posterior S p h ≤ 1 :=
  ⟨div_nonneg (weightL_nonneg S h0 h) (add_nonneg (weightL_nonneg S h0 h) (weightR_nonneg S h1 h)),
    div_le_one_of_le₀ (le_add_of_nonneg_right (weightR_nonneg S h1 h))
      (add_nonneg (weightL_nonneg S h0 h) (weightR_nonneg S h1 h))⟩

/-- Before any message the belief is the prior. -/
theorem posterior_zero (S : SignalPair M) (p : ℝ) (h : Fin 0 → M) : posterior S p h = p := by
  simp [posterior, weightL, weightR]

theorem integrable_weightL (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Integrable (weightL S p (t := t)) (Measure.pi fun _ => S.ref) := by
  have := S.prob
  exact (Integrable.fintype_prod (f := fun _ => S.dl) fun _ => S.dl_int).const_mul p

theorem integrable_weightR (S : SignalPair M) (p : ℝ) (t : ℕ) :
    Integrable (weightR S p (t := t)) (Measure.pi fun _ => S.ref) := by
  have := S.prob
  exact (Integrable.fintype_prod (f := fun _ => S.dr) fun _ => S.dr_int).const_mul (1 - p)

/-- The likelihood of a history in the state `s`. -/
noncomputable def likelihood (S : SignalPair M) (s : Bool) {t : ℕ} (h : Fin t → M) : ℝ :=
  ∏ i, bif s then S.dl (h i) else S.dr (h i)

/-- Expectations of functions of the history in the state `s` are integrals against the
likelihood. -/
theorem integral_iidExperiment (S : SignalPair M) (s : Bool) {t : ℕ} {Φ : (Fin t → M) → ℝ}
    (hΦ : Measurable Φ) : ∫ m, Φ (prefixOf t m) ∂(iidExperiment S s) =
      ∫ h, Φ h * likelihood S s h ∂(Measure.pi fun _ => S.ref) := by
  have := S.prob
  have := isProbabilityMeasure_messageLaw S s
  have hf : Measurable fun m => bif s then S.dl m else S.dr m := by
    cases s
    · exact S.dr_meas
    · exact S.dl_meas
  have h0 : ∀ m, 0 ≤ bif s then S.dl m else S.dr m := by
    cases s
    · exact S.dr_nonneg
    · exact S.dl_nonneg
  have hi : Integrable (fun m => bif s then S.dl m else S.dr m) S.ref := by
    cases s
    · exact S.dr_int
    · exact S.dl_int
  have h1 : ∫ m, Φ (prefixOf t m) ∂(iidExperiment S s) =
      ∫ h, Φ h ∂(Measure.pi fun _ : Fin t => messageLaw S s) := by
    rw [← infinitePi_map_prefixOf, integral_map (measurable_prefixOf t).aemeasurable
      hΦ.aestronglyMeasurable]
    rfl
  rw [h1]
  unfold messageLaw
  rw [pi_withDensity S.ref h0 hi t, integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h0 _), mul_comm]
    rfl
  · exact (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)).ennreal_ofReal
  · exact ae_of_all _ fun h => ENNReal.ofReal_lt_top

theorem integrable_of_bounded_iidLaw (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {G : Bool × (ℕ → M) → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ ω, |G ω| ≤ C) :
    Integrable G (iidLaw S p) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  exact Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ hC)

theorem integrable_mul_weight {t : ℕ} {ν : Measure (Fin t → M)} {Φ w : (Fin t → M) → ℝ}
    (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ h, |Φ h| ≤ C) (hw : Integrable w ν) :
    Integrable (fun h => Φ h * w h) ν :=
  hw.bdd_mul hΦ.aestronglyMeasurable (ae_of_all _ hC)

/-- The change of measure: the joint law of the state and of the history of length `t` has the
weights as its density. -/
theorem integral_state_history (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ}
    {Ψ : Bool → (Fin t → M) → ℝ} (hΨ : ∀ s, Measurable (Ψ s)) {C : ℝ}
    (hC : ∀ s h, |Ψ s h| ≤ C) :
    ∫ ω, Ψ ω.1 (history t ω) ∂(iidLaw S p) =
      ∫ h, (Ψ true h * weightL S p h + Ψ false h * weightR S p h)
        ∂(Measure.pi fun _ => S.ref) := by
  have := S.prob
  have hm : Measurable fun ω : Bool × (ℕ → M) => Ψ ω.1 (history t ω) := by
    have : Measurable (Function.uncurry Ψ) := measurable_from_prod_countable_right hΨ
    exact this.comp (measurable_fst.prodMk (measurable_history t))
  rw [integral_iidLaw S h0 h1 (integrable_of_bounded_iidLaw S h0 h1 hm fun ω => hC _ _)]
  simp only [history]
  rw [integral_iidExperiment S true (hΨ true), integral_iidExperiment S false (hΨ false),
    integral_add (integrable_mul_weight (hΨ true) (hC true) (integrable_weightL S p t))
      (integrable_mul_weight (hΨ false) (hC false) (integrable_weightR S p t)),
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [likelihood, weightL, Bool.cond_true]
    ring
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [likelihood, weightR, Bool.cond_false]
    ring

/-- The change of measure for functions of the history. -/
theorem integral_history (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ}
    {Φ : (Fin t → M) → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hC : ∀ h, |Φ h| ≤ C) :
    ∫ ω, Φ (history t ω) ∂(iidLaw S p) =
      ∫ h, Φ h * (weightL S p h + weightR S p h) ∂(Measure.pi fun _ => S.ref) := by
  rw [integral_state_history S h0 h1 (Ψ := fun _ => Φ) (fun _ => hΦ) (fun _ => hC)]
  simp only [mul_add]

/-- **Bayes' rule** (Strzalecki, p. 125): the conditional probability of the state `true` given
the message history is the posterior. -/
theorem condExp_state_true (S : SignalPair M) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) :
    (iidLaw S p)[fun ω => if ω.1 = true then (1 : ℝ) else 0 | messageFiltration Bool M t]
      =ᵐ[iidLaw S p] fun ω => posterior S p (history t ω) := by
  have := isProbabilityMeasure_iidLaw S h0 h1
  have hs : Measurable fun ω : Bool × (ℕ → M) => if ω.1 = true then (1 : ℝ) else 0 :=
    (measurable_of_countable fun s : Bool => if s = true then (1 : ℝ) else 0).comp measurable_fst
  have hp : Measurable fun ω : Bool × (ℕ → M) => posterior S p (history t ω) :=
    (measurable_posterior S p t).comp (measurable_history t)
  have hpb : ∀ h : Fin t → M, |posterior S p h| ≤ 1 := fun h =>
    abs_le.2 ⟨by linarith [(posterior_mem S h0 h1 h).1], (posterior_mem S h0 h1 h).2⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((messageFiltration Bool M).le t)
    (integrable_of_bounded_iidLaw S h0 h1 hs (C := 1) fun ω => by split_ifs <;> simp)
    (fun s _ _ => (integrable_of_bounded_iidLaw S h0 h1 hp fun ω => hpb _).integrableOn)
    ?_ ?_
  · rintro A hA -
    have hA' := (messageFiltration Bool M).le t A hA
    obtain ⟨B, hB, rfl⟩ := measurableSet_messageFiltration.1 hA
    rw [← integral_indicator hA', ← integral_indicator hA']
    have e1 : ((history t ⁻¹' B).indicator fun ω => posterior S p (history t ω)) =
        fun ω : Bool × (ℕ → M) => (B.indicator (posterior S p)) (history t ω) := rfl
    have e2 : ((history t ⁻¹' B).indicator fun ω => if ω.1 = true then (1 : ℝ) else 0) =
        fun ω : Bool × (ℕ → M) => (fun (s : Bool) => B.indicator
          (fun _ => if s = true then (1 : ℝ) else 0)) ω.1 (history t ω) := rfl
    rw [e1, e2, integral_history S h0 h1 ((measurable_posterior S p t).indicator hB) (C := 1)
      fun h => ?_, integral_state_history S h0 h1 (C := 1)
        (Ψ := fun s => B.indicator fun _ => if s = true then (1 : ℝ) else 0)
        (fun s => measurable_const.indicator hB) fun s h => ?_]
    · refine integral_congr_ae (ae_of_all _ fun h => ?_)
      by_cases hh : h ∈ B
      · simp only [Set.indicator_of_mem hh, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul,
          add_zero]
        rcases (add_nonneg (weightL_nonneg S h0 h) (weightR_nonneg S h1 h)).eq_or_lt with h2 | h2
        · have h3 := weightL_nonneg S h0 h
          have h4 := weightR_nonneg S h1 h
          rw [← h2, mul_zero]; linarith
        · exact div_mul_cancel₀ _ h2.ne'
      · simp only [Set.indicator_of_notMem hh, zero_mul, add_zero]
    · by_cases hh : h ∈ B
      · rw [Set.indicator_of_mem hh]; split_ifs <;> simp
      · rw [Set.indicator_of_notMem hh]; simp
    · by_cases hh : h ∈ B
      · rw [Set.indicator_of_mem hh]; exact hpb h
      · rw [Set.indicator_of_notMem hh]; simp
  · exact ((measurable_posterior S p t).comp
      (measurable_history_filtration t)).stronglyMeasurable.aestronglyMeasurable

/-- A positively homogeneous function of the belief and of the complementary belief, times the
density of the history, is the function of the weights. -/
theorem homog_posterior (S : SignalPair M) {W : ℝ → ℝ → ℝ}
    (hW : ∀ c x y, 0 ≤ c → 0 ≤ x → 0 ≤ y → W (c * x) (c * y) = c * W x y) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ} (h : Fin t → M) :
    W (posterior S p h) (1 - posterior S p h) * (weightL S p h + weightR S p h) =
      W (weightL S p h) (weightR S p h) := by
  have hl := weightL_nonneg S h0 h
  have hr := weightR_nonneg S h1 h
  have hp := posterior_mem S h0 h1 h
  rcases (add_nonneg hl hr).eq_or_lt with h2 | h2
  · have h3 : weightL S p h = 0 := by linarith
    have h4 : weightR S p h = 0 := by linarith
    have := hW 0 0 0 le_rfl le_rfl le_rfl
    simp only [mul_zero, zero_mul] at this
    rw [h3, h4, this, add_zero, mul_zero]
  · rw [mul_comm, ← hW _ _ _ h2.le hp.1 (sub_nonneg.2 hp.2)]
    unfold posterior
    congr 1 <;> field_simp
    ring

/-- The first `t` entries of a history of length `t + 1`. -/
theorem weightL_succ (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin (t + 1) → M) :
    weightL S p h = weightL S p (shorten (Nat.le_succ t) h) * S.dl (h (Fin.last t)) := by
  unfold weightL
  rw [Fin.prod_univ_castSucc, mul_assoc]
  rfl

theorem weightR_succ (S : SignalPair M) (p : ℝ) {t : ℕ} (h : Fin (t + 1) → M) :
    weightR S p h = weightR S p (shorten (Nat.le_succ t) h) * S.dr (h (Fin.last t)) := by
  unfold weightR
  rw [Fin.prod_univ_castSucc, mul_assoc]
  rfl

/-- **The law of motion of the belief.** On an event known at time `t`, the expectation of a
function of the belief at time `t + 1` is that of its expected value after one more message. -/
theorem integral_posterior_succ (S : SignalPair M) {W : ℝ → ℝ → ℝ} (hW : IsConeValue W) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℕ} {B : Set (Fin t → M)} (hB : MeasurableSet B) :
    ∫ ω in history t ⁻¹' B, W (posterior S p (history (t + 1) ω))
        (1 - posterior S p (history (t + 1) ω)) ∂(iidLaw S p) =
      ∫ ω in history t ⁻¹' B, contOp S W (posterior S p (history t ω))
        (1 - posterior S p (history t ω)) ∂(iidLaw S p) := by
  have := S.prob
  have hT := contOp_isConeValue S hW
  have hmeas : ∀ {W : ℝ → ℝ → ℝ}, IsConeValue W → ∀ n : ℕ, Measurable fun h : Fin n → M =>
      W (posterior S p h) (1 - posterior S p h) := fun hW n =>
    hW.meas.comp ((measurable_posterior S p n).prodMk
      (measurable_const.sub (measurable_posterior S p n)))
  have hbd : ∀ {W : ℝ → ℝ → ℝ}, IsConeValue W → ∀ {n : ℕ} (h : Fin n → M),
      |W (posterior S p h) (1 - posterior S p h)| ≤ 1 := by
    intro W hW n h
    have hp := posterior_mem S h0 h1 h
    rw [abs_of_nonneg (cone_nonneg hW hp.1 (sub_nonneg.2 hp.2))]
    simpa using hW.upper _ _ hp.1 (sub_nonneg.2 hp.2)
  have hind : ∀ {n : ℕ} (A : Set (Fin n → M)) {Φ : (Fin n → M) → ℝ}, (∀ h, |Φ h| ≤ 1) →
      ∀ h, |A.indicator Φ h| ≤ 1 := by
    intro n A Φ hΦ h
    by_cases hh : h ∈ A
    · rw [Set.indicator_of_mem hh]; exact hΦ h
    · rw [Set.indicator_of_notMem hh]; simp
  have hA : MeasurableSet (history (S := Bool) t ⁻¹' B) := measurable_history t hB
  rw [← integral_indicator hA, ← integral_indicator hA]
  set B' : Set (Fin (t + 1) → M) := shorten (Nat.le_succ t) ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := measurable_shorten _ hB
  have e1 : ((history t ⁻¹' B).indicator fun ω : Bool × (ℕ → M) =>
      W (posterior S p (history (t + 1) ω)) (1 - posterior S p (history (t + 1) ω))) =
      fun ω => B'.indicator (fun h => W (posterior S p h) (1 - posterior S p h))
        (history (t + 1) ω) := rfl
  have e2 : ((history t ⁻¹' B).indicator fun ω : Bool × (ℕ → M) =>
      contOp S W (posterior S p (history t ω)) (1 - posterior S p (history t ω))) =
      fun ω => B.indicator (fun h => contOp S W (posterior S p h) (1 - posterior S p h))
        (history t ω) := rfl
  rw [e1, e2, integral_history S h0 h1 ((hmeas hW _).indicator hB'm) (hind _ (hbd hW)),
    integral_history S h0 h1 ((hmeas hT _).indicator hB) (hind _ (hbd hT))]
  have key1 : ∀ h : Fin (t + 1) → M,
      B'.indicator (fun h => W (posterior S p h) (1 - posterior S p h)) h *
        (weightL S p h + weightR S p h) =
      (fun q : M × (Fin t → M) => B.indicator (fun h' => W (weightL S p h' * S.dl q.1)
        (weightR S p h' * S.dr q.1)) q.2)
        (MeasurableEquiv.piFinSuccAbove (fun _ => M) (Fin.last t) h) := by
    intro h
    have e3 : (MeasurableEquiv.piFinSuccAbove (fun _ => M) (Fin.last t) h) =
        (h (Fin.last t), shorten (Nat.le_succ t) h) := by
      refine Prod.ext rfl (funext fun i => ?_)
      change h ((Fin.last t).succAbove i) = h (Fin.castSucc i)
      rw [Fin.succAbove_last]
    rw [e3]
    by_cases hh : shorten (Nat.le_succ t) h ∈ B
    · have hh' : h ∈ B' := hh
      simp only [Set.indicator_of_mem hh, Set.indicator_of_mem hh']
      rw [homog_posterior S hW.homog h0 h1, weightL_succ, weightR_succ]
    · have hh' : h ∉ B' := hh
      simp only [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh', zero_mul]
  have key2 : ∀ h : Fin t → M,
      B.indicator (fun h => contOp S W (posterior S p h) (1 - posterior S p h)) h *
        (weightL S p h + weightR S p h) =
      ∫ m, B.indicator (fun h' => W (weightL S p h' * S.dl m) (weightR S p h' * S.dr m)) h
        ∂S.ref := by
    intro h
    by_cases hh : h ∈ B
    · simp only [Set.indicator_of_mem hh]
      rw [homog_posterior S hT.homog h0 h1]
      rfl
    · simp only [Set.indicator_of_notMem hh, zero_mul, integral_zero]
  simp only [key1, key2]
  rw [(measurePreserving_piFinSuccAbove (fun _ => S.ref) (Fin.last t)).integral_comp'
    (f := MeasurableEquiv.piFinSuccAbove (fun _ => M) (Fin.last t))
    (fun q : M × (Fin t → M) => B.indicator (fun h' => W (weightL S p h' * S.dl q.1)
        (weightR S p h' * S.dr q.1)) q.2), integral_prod_symm]
  have hdom : Integrable (fun q : M × (Fin t → M) => S.dl q.1 * weightL S p q.2 +
      S.dr q.1 * weightR S p q.2) (S.ref.prod (Measure.pi fun _ => S.ref)) :=
    (S.dl_int.mul_prod (integrable_weightL S p t)).add
      (S.dr_int.mul_prod (integrable_weightR S p t))
  refine hdom.mono' ?_ (ae_of_all _ fun q => ?_)
  · have h3 : Measurable fun q : M × (Fin t → M) =>
        W (weightL S p q.2 * S.dl q.1) (weightR S p q.2 * S.dr q.1) :=
      hW.meas.comp ((((measurable_weightL S p t).comp measurable_snd).mul
        (S.dl_meas.comp measurable_fst)).prodMk (((measurable_weightR S p t).comp
        measurable_snd).mul (S.dr_meas.comp measurable_fst)))
    exact (h3.indicator (measurable_snd hB)).aestronglyMeasurable
  · have h3 := mul_nonneg (weightL_nonneg S h0 q.2) (S.dl_nonneg q.1)
    have h4 := mul_nonneg (weightR_nonneg S h1 q.2) (S.dr_nonneg q.1)
    by_cases hh : q.2 ∈ B
    · simp only [Set.indicator_of_mem hh]
      rw [Real.norm_of_nonneg (cone_nonneg hW h3 h4)]
      have := hW.upper _ _ h3 h4
      linarith
    · simp only [Set.indicator_of_notMem hh, norm_zero]
      linarith

end Strzalecki.ResponseTimes
