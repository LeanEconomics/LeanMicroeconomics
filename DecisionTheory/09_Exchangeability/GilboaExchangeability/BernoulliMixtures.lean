/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.Mixtures
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Mixtures of Bernoulli sequences

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 64-65): 0-1 variables that are
i.i.d. `B(p)` given a parameter `p ∈ [0, 1]`, where `p` is drawn from a distribution `μ`.

* `ZeroOneValued`: the variables take the values 0 and 1 with probability one;
* `bernoulliKernel`, `coinMixture μ`: the law of the mixture;
* the probability of every finite pattern of zeros and ones under the mixture;
* a law on 0-1 sequences is determined by the probabilities that all variables in a finite set of
  indices are equal to one.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The variables take only the values 0 and 1, with probability one. -/
def ZeroOneValued (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1

/-- The Bernoulli law `B(p)` depends measurably on `p`. -/
theorem measurable_bernoulliMeasure :
    Measurable (fun p : unitInterval => bernoulliMeasure (1 : ℝ) 0 p) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  classical
  simp_rw [bernoulliMeasure_apply _ hs]
  have h1 : Measurable (fun p : unitInterval => (toNNReal p : ℝ≥0∞)) :=
    toNNReal_continuous.measurable.coe_nnreal_ennreal
  have h2 : Measurable (fun p : unitInterval => (toNNReal (σ p) : ℝ≥0∞)) :=
    (toNNReal_continuous.comp continuous_symm).measurable.coe_nnreal_ennreal
  split_ifs
  exacts [measurable_const, h1, h2, measurable_const]

/-- The Bernoulli laws on `{0, 1}` as a kernel: `p` is the probability of the value 1. -/
noncomputable def bernoulliKernel : Kernel unitInterval ℝ :=
  ⟨fun p => bernoulliMeasure 1 0 p, measurable_bernoulliMeasure⟩

/-- The value of the Bernoulli kernel. -/
theorem bernoulliKernel_apply (p : unitInterval) :
    bernoulliKernel p = bernoulliMeasure 1 0 p := rfl

/-- The Bernoulli laws are probability measures. -/
theorem isMarkovKernel_bernoulliKernel : IsMarkovKernel bernoulliKernel :=
  ⟨fun p => by rw [bernoulliKernel_apply]; infer_instance⟩

attribute [instance] isMarkovKernel_bernoulliKernel

/-- Under `B(p)` the value 1 has probability `p`. -/
theorem bernoulliKernel_real_one (p : unitInterval) : (bernoulliKernel p).real {1} = p := by
  rw [bernoulliKernel_apply]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by simp)

/-- Under `B(p)` the value 0 has probability `1 - p`. -/
theorem bernoulliKernel_real_zero (p : unitInterval) :
    (bernoulliKernel p).real {0} = 1 - p := by
  rw [bernoulliKernel_apply]
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) rfl

/-- The mean of `B(p)` is `p`. -/
theorem bernoulliKernel_mean (p : unitInterval) : ∫ y, y ∂(bernoulliKernel p) = p := by
  rw [bernoulliKernel_apply, integral_bernoulliMeasure]
  simp

/-- The law of a sequence of 0-1 variables that are i.i.d. `B(p)` given `p`, with `p` drawn from
`μ` (Gilboa, p. 65). -/
noncomputable abbrev coinMixture (μ : Measure unitInterval) : Measure (ℕ → ℝ) :=
  mixture μ bernoulliKernel

/-- Under a mixture of Bernoulli sequences the variables take only the values 0 and 1. -/
theorem coinMixture_zeroOneValued (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    ZeroOneValued (fun i (x : ℕ → ℝ) => x i) (coinMixture μ) := by
  intro i
  have h1 := mixture_pi μ bernoulliKernel {i} (t := fun _ => {0, 1})
    (fun _ _ => (Set.toFinite _).measurableSet)
  have h2 : ∀ p : unitInterval, bernoulliKernel p {0, 1} = 1 := fun p => by
    rw [bernoulliKernel_apply]
    exact bernoulliMeasure_apply_of_mem_of_mem p (Set.toFinite _).measurableSet
      (by simp) (by simp)
  simp only [Finset.prod_singleton, h2, lintegral_const, measure_univ, mul_one] at h1
  have h3 := (mem_ae_iff_prob_eq_one
    (.pi (Finset.countable_toSet {i}) (fun _ _ => (Set.toFinite _).measurableSet))).2 h1
  filter_upwards [h3] with x hx
  simpa using hx

/-- **Probability of a finite pattern** under a mixture of Bernoulli sequences: ones at the indices
in `A` and zeros at those in `B` have probability `∫ p ^ |A| (1 - p) ^ |B| dμ`. This completes the
joint distribution of the first `n` variables for every `n` (Gilboa, p. 65). -/
theorem claim_6_3_3_pattern_probability (μ : Measure unitInterval) {A B : Finset ℕ}
    (hAB : Disjoint A B) :
    (coinMixture μ).real {x | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
      ∫ p, (p : ℝ) ^ A.card * (1 - p) ^ B.card ∂μ := by
  classical
  have h1 := mixture_real_pi μ bernoulliKernel (A ∪ B)
    (t := fun i => if i ∈ A then {1} else {0})
    (fun i _ => by split_ifs <;> exact measurableSet_singleton _)
  have h2 : {x : ℕ → ℝ | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
      Set.pi (↑(A ∪ B)) (fun i => if i ∈ A then {1} else {0}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨ha, hb⟩ i hi
      by_cases hiA : i ∈ A
      · simpa [hiA] using ha i hiA
      · simpa [hiA] using hb i (hi.resolve_left hiA)
    · intro h
      refine ⟨fun i hi => by simpa [hi] using h i (Or.inl hi), fun i hi => ?_⟩
      simpa [Finset.disjoint_right.1 hAB hi] using h i (Or.inr hi)
  rw [h2, h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  have h3 : ∏ i ∈ A, (bernoulliKernel p).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ A, (p : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [hi, bernoulliKernel_real_one])
  have h4 : ∏ i ∈ B, (bernoulliKernel p).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ B, (1 - p : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [Finset.disjoint_right.1 hAB hi, bernoulliKernel_real_zero])
  rw [Finset.prod_union hAB, h3, h4, Finset.prod_const, Finset.prod_const]

/-- Under a mixture, the variables in a finite set `S` of indices are all equal to one with
probability `∫ p ^ |S| dμ`: the moments of the mixing measure. -/
theorem coinMixture_real_ones (μ : Measure unitInterval) (S : Finset ℕ) :
    (coinMixture μ).real {x | ∀ i ∈ S, x i = 1} = ∫ p, (p : ℝ) ^ S.card ∂μ := by
  have h := claim_6_3_3_pattern_probability μ (Finset.disjoint_empty_right S)
  simpa using h

/-- The events "all variables with index in `S` are equal to one" determine a law on 0-1
sequences. -/
theorem zeroOne_law_ext {Q₁ Q₂ : Measure (ℕ → ℝ)} [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] (h₁ : ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q₁)
    (h₂ : ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q₂)
    (h : ∀ S : Finset ℕ, Q₁ {x | ∀ i ∈ S, x i = 1} = Q₂ {x | ∀ i ∈ S, x i = 1}) : Q₁ = Q₂ := by
  classical
  let enc : (ℕ → ℝ) → (ℕ → Bool) := fun x i => decide (x i = 1)
  let dec : (ℕ → Bool) → (ℕ → ℝ) := fun y i => if y i then 1 else 0
  have henc : Measurable enc := by
    refine Measurable.of_eval fun i => measurable_to_bool ?_
    have : (fun x : ℕ → ℝ => decide (x i = 1)) ⁻¹' {true} = {x | x i = 1} := by
      ext x; simp
    rw [this]
    exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hdec : Measurable dec := by
    refine Measurable.of_eval fun i => ?_
    exact (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply i)
  have hround : ∀ Q : Measure (ℕ → ℝ), ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q →
      (Q.map enc).map dec = Q := by
    intro Q hQ
    rw [Measure.map_map hdec henc]
    conv_rhs => rw [← Measure.map_id (μ := Q)]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.2 hQ] with x hx
    funext i
    rcases hx i with h0 | h0 <;> simp [enc, dec, h0]
  have hS : ∀ S : Finset ℕ, MeasurableSet {y : ℕ → Bool | ∀ i ∈ S, y i = true} := by
    intro S
    have : {y : ℕ → Bool | ∀ i ∈ S, y i = true} = Set.pi (↑S) (fun _ => {true}) := by
      ext y
      simp
    rw [this]
    exact .pi S.countable_toSet (fun _ _ => measurableSet_singleton _)
  have hkey : Q₁.map enc = Q₂.map enc := by
    refine ext_of_generate_finite
      (Set.range fun S : Finset ℕ => {y : ℕ → Bool | ∀ i ∈ S, y i = true}) ?_ ?_ ?_ ?_
    · refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
      · refine Measurable.comap_le (@measurable_to_bool _ (_) _ ?_)
        refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, ?_⟩
        ext y
        simp
      · rintro _ ⟨S, rfl⟩
        exact hS S
    · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _
      refine ⟨S ∪ T, ?_⟩
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
        fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
    · rintro _ ⟨S, rfl⟩
      have hp : enc ⁻¹' {y : ℕ → Bool | ∀ i ∈ S, y i = true} = {x | ∀ i ∈ S, x i = 1} := by
        ext x
        simp [enc]
      rw [Measure.map_apply henc (hS S), Measure.map_apply henc (hS S), hp, h S]
    · rw [Measure.map_apply henc .univ, Measure.map_apply henc .univ]
      simp
  rw [← hround Q₁ h₁, ← hround Q₂ h₂, hkey]

end Gilboa.Exchangeability
