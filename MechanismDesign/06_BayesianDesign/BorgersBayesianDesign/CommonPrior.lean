/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianDesign.Definitions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Common priors, interim expectations and independence

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 6.2 (p. 114).

* `IsConditional.map_eq_compProd`, `IsConditional.integral_eq`: the common prior is the marginal
  distribution of `θᵢ` followed by the belief of `θᵢ`, so an ex ante expectation is the expectation
  of the interim expectation.
* `isConditional_productPrior`, `typesIndependent_productPrior`: for a product measure the beliefs
  are the product of the distributions of the others' types, and types are independent in the sense
  of Definition 6.1.
* `claim_6_2_independent_iff_product`: conversely Definition 6.1 implies that the prior is the
  product of its marginal distributions. So the definition, which speaks about one agent against the
  others, is mutual independence of all types.
-/

namespace Borgers.BayesianDesign

open MeasureTheory ProbabilityTheory
open Krishna.InterdependentMechanisms (glue glue_self glue_ne)

variable {ι : Type*} {Θ : ι → Type*} [∀ i, MeasurableSpace (Θ i)]

namespace IsConditional

variable {μ : Measure ((i : ι) → Θ i)} {β : (i : ι) → Θ i → Measure (Others Θ i)}

/-- The beliefs of agent `i` as a Markov kernel. -/
def kernel (h : IsConditional μ β) (i : ι) : Kernel (Θ i) (Others Θ i) := ⟨β i, h.measurable i⟩

theorem isMarkovKernel (h : IsConditional μ β) (i : ι) : IsMarkovKernel (h.kernel i) :=
  ⟨fun x => h.prob i x⟩

/-- The joint distribution of `θᵢ` and `θ₋ᵢ` is the marginal distribution of `θᵢ` followed by the
belief of `θᵢ`. -/
theorem map_eq_compProd [IsFiniteMeasure μ] (h : IsConditional μ β) (i : ι) :
    μ.map (fun θ => (θ i, others i θ)) = (μ.map fun θ => θ i) ⊗ₘ h.kernel i := by
  have := h.isMarkovKernel i
  have hm : Measurable fun θ : (j : ι) → Θ j => (θ i, others i θ) :=
    (measurable_pi_apply i).prodMk (measurable_others i)
  refine Measure.ext_prod fun {S E} hS hE => ?_
  rw [Measure.compProd_apply_prod hS hE, Measure.map_apply hm (hS.prod hE)]
  exact h.disintegrates i S E hS hE

variable [DecidableEq ι]

/-- **Ex ante and interim expectations.** A function of all types with an expectation has an
expectation conditional on almost every type of agent `i`, and the expectation is the expectation of
these. -/
theorem integral_eq [IsFiniteMeasure μ] (h : IsConditional μ β) (i : ι)
    {f : ((j : ι) → Θ j) → ℝ} (hfm : Measurable f) (hf : Integrable f μ) :
    (∀ᵐ x ∂μ.map fun θ => θ i, Integrable (fun o => f (glue i x o)) (β i x)) ∧
      Integrable (fun x => ∫ o, f (glue i x o) ∂β i x) (μ.map fun θ => θ i) ∧
      ∫ θ, f θ ∂μ = ∫ x, ∫ o, f (glue i x o) ∂β i x ∂(μ.map fun θ => θ i) := by
  have := h.isMarkovKernel i
  have hm : Measurable fun θ : (j : ι) → Θ j => (θ i, others i θ) :=
    (measurable_pi_apply i).prodMk (measurable_others i)
  have hg : Measurable fun p : Θ i × Others Θ i => f (glue i p.1 p.2) :=
    hfm.comp (measurable_glue i)
  have h1 : Integrable (fun p : Θ i × Others Θ i => f (glue i p.1 p.2))
      ((μ.map fun θ => θ i) ⊗ₘ h.kernel i) := by
    rw [← h.map_eq_compProd i, integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable]
    simpa only [Function.comp_def, glue_others] using hf
  have h2 := (Measure.integrable_compProd_iff hg.aestronglyMeasurable).1 h1
  refine ⟨h2.1, ?_, ?_⟩
  · exact Integrable.integral_compProd (κ := Kernel.const Unit (μ.map fun θ => θ i))
      (η := Kernel.prodMkLeft Unit (h.kernel i)) (a := ()) h1
  · have h3 := Measure.integral_compProd h1
    rw [← h.map_eq_compProd i, integral_map hm.aemeasurable hg.aestronglyMeasurable] at h3
    simp only [glue_others] at h3
    exact h3

end IsConditional

/-! ## Product priors -/

variable [Fintype ι]

omit [Fintype ι] in
/-- The beliefs of all types of agent `i` for the product prior: the product of the distributions
of the types of the others. -/
noncomputable def productBelief [Finite ι] (ν : (i : ι) → Measure (Θ i)) (i : ι) (_ : Θ i) :
    Measure (Others Θ i) :=
  letI := Fintype.ofFinite ι
  letI := Classical.decEq ι
  Measure.pi fun j : {j // j ≠ i} => ν j

/-- For a product prior the type of `i` and the types of the others are independent. -/
theorem productPrior_rect (ν : (i : ι) → Measure (Θ i)) [∀ i, IsProbabilityMeasure (ν i)] (i : ι)
    (x : Θ i) {S : Set (Θ i)} {E : Set (Others Θ i)} (hS : MeasurableSet S)
    (hE : MeasurableSet E) :
    Measure.pi ν {θ | θ i ∈ S ∧ others i θ ∈ E} = ν i S * productBelief ν i x E := by
  classical
  have h := measurePreserving_piEquivPiSubtypeProd ν (fun j => j = i)
  have h1 : MeasurableSet {f : (j : {j // j = i}) → Θ j | f ⟨i, rfl⟩ ∈ S} :=
    measurable_pi_apply (⟨i, rfl⟩ : {j // j = i}) hS
  have h2 := h.measure_preimage (h1.prod hE).nullMeasurableSet
  rw [Measure.prod_prod] at h2
  have h3 := (measurePreserving_eval (fun j : {j // j = i} => ν j) ⟨i, rfl⟩).measure_preimage
    hS.nullMeasurableSet
  refine Eq.trans rfl (h2.trans (congrArg₂ (· * ·) ?_ ?_))
  · convert h3
    rfl
  · unfold productBelief
    congr!

omit [Fintype ι] in
theorem isProbabilityMeasure_productBelief [Finite ι] (ν : (i : ι) → Measure (Θ i))
    [∀ i, IsProbabilityMeasure (ν i)] (i : ι) (x : Θ i) :
    IsProbabilityMeasure (productBelief ν i x) := by
  unfold productBelief
  infer_instance

/-- The product beliefs are the conditional distributions of the product prior. -/
theorem isConditional_productPrior (ν : (i : ι) → Measure (Θ i))
    [∀ i, IsProbabilityMeasure (ν i)] : IsConditional (Measure.pi ν) (productBelief ν) := by
  refine ⟨isProbabilityMeasure_productBelief ν, fun i => measurable_const, fun i S E hS hE => ?_⟩
  have h1 : (Measure.pi ν).map (fun θ => θ i) = ν i := (measurePreserving_eval ν i).map_eq
  rw [h1]
  rcases isEmpty_or_nonempty (Θ i) with he | ⟨⟨x⟩⟩
  · have := (inferInstance : IsProbabilityMeasure (ν i)).measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set (Θ i)), measure_empty] at this
    exact absurd this zero_ne_one
  · rw [productPrior_rect ν i x hS hE]
    change _ = ∫⁻ _ in S, productBelief ν i x E ∂ν i
    rw [setLIntegral_const, mul_comm]

/-- Under a product prior types are independent in the sense of Definition 6.1. -/
theorem typesIndependent_productPrior (ν : (i : ι) → Measure (Θ i))
    [∀ i, IsProbabilityMeasure (ν i)] : TypesIndependent (Measure.pi ν) (productBelief ν) := by
  intro i x
  ext E hE
  rw [Measure.map_apply (measurable_others i) hE]
  have := productPrior_rect ν i x MeasurableSet.univ hE
  simp only [Set.mem_univ, true_and, measure_univ, one_mul] at this
  exact this.symm

omit [Fintype ι] in
/-- If types are independent in the sense of Definition 6.1, the event that the types of a set of
agents lie in given sets has the product of the probabilities. -/
theorem typesIndependent_finset [Finite ι] {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hc : IsConditional μ β)
    (hI : TypesIndependent μ β) {S : (i : ι) → Set (Θ i)} (hS : ∀ i, MeasurableSet (S i))
    (s : Finset ι) :
    μ {θ | ∀ j ∈ s, θ j ∈ S j} = ∏ j ∈ s, μ.map (fun θ => θ j) (S j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hE : MeasurableSet {o : Others Θ i | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j} := by
      have : {o : Others Θ i | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j} =
          ⋂ j : {j // j ≠ i}, {o | (j : ι) ∈ s → o j ∈ S j} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun j => ?_
      by_cases hj : (j : ι) ∈ s
      · have := (measurable_pi_apply j : Measurable fun o : Others Θ i => o j) (hS j)
        simp only [hj, true_imp_iff]
        exact this
      · simp [hj]
    have h1 : {θ : (i : ι) → Θ i | ∀ j ∈ s, θ j ∈ S j} =
        others i ⁻¹' {o | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j} := by
      ext θ
      exact ⟨fun h j hj => h j hj, fun h j hj => h ⟨j, fun e => hi (e ▸ hj)⟩ hj⟩
    have h2 : {θ : (i : ι) → Θ i | ∀ j ∈ insert i s, θ j ∈ S j} =
        {θ | θ i ∈ S i ∧ others i θ ∈ {o | ∀ j : {j // j ≠ i}, (j : ι) ∈ s → o j ∈ S j}} := by
      ext θ
      simp only [Finset.forall_mem_insert, Set.mem_ofPred_eq]
      exact and_congr_right fun _ => Set.ext_iff.1 h1 θ
    rw [h2, hc.disintegrates i _ _ (hS i) hE, Finset.prod_insert hi, ← ih, h1,
      ← Measure.map_apply (measurable_others i) hE]
    simp only [hI i]
    rw [setLIntegral_const, mul_comm]

/-- **Definition 6.1 means mutual independence** (Börgers, p. 114): the beliefs of every agent are
the marginal distribution of the others' types if and only if the prior is the product of its
marginal distributions and the beliefs are the corresponding products. -/
theorem claim_6_2_independent_iff_product {μ : Measure ((i : ι) → Θ i)} [IsProbabilityMeasure μ]
    {β : (i : ι) → Θ i → Measure (Others Θ i)} (hc : IsConditional μ β) :
    TypesIndependent μ β ↔ μ = Measure.pi (fun i => μ.map fun θ => θ i) ∧
      β = productBelief fun i => μ.map fun θ => θ i := by
  have hp : ∀ i, IsProbabilityMeasure (μ.map fun θ => θ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  constructor
  · intro hI
    have h1 : μ = Measure.pi (fun i => μ.map fun θ => θ i) := by
      refine (Measure.pi_eq fun S hS => ?_).symm
      have := typesIndependent_finset hc hI hS Finset.univ
      rw [← this]
      congr 1
      ext θ
      simp
    refine ⟨h1, funext fun i => funext fun x => ?_⟩
    have h2 := typesIndependent_productPrior (fun i => μ.map fun θ => θ i) i x
    rw [h2, ← h1, hI i x]
  · rintro ⟨h1, h2⟩ i x
    rw [h2]
    have h3 := typesIndependent_productPrior (fun i => μ.map fun θ => θ i) i x
    rwa [← h1] at h3

end Borgers.BayesianDesign
