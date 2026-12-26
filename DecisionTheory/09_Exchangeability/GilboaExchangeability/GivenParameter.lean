/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.DeFinetti
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CondDistrib

/-!
# The parameter: independence given `p` and the law of large numbers

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (pp. 65-66). An exchangeable sequence
can be thought of as i.i.d. *given* a parameter `p`, and the sample average converges with
probability one to the conditional expectation of any one of the variables given `p`.

* `IIDGiven T X κ P`: given the random parameter `T` (in any measurable space), the variables are
  i.i.d. with law `κ T`;
* its consequences: the conditional probabilities of finite-dimensional events are products,
  conditional independence in the sense of Mathlib, the conditional expectation of each variable,
  and the law of large numbers with the conditional expectation as the limit;
* `parameter X`: the limit of the sample averages; for an exchangeable sequence of 0-1 variables
  the sequence is i.i.d. `B(p)` given `p = parameter X`, the law of `p` is the mixing measure, and
  `p` is the only such parameter with values in `[0, 1]`, up to events of probability zero.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω Θ E : Type*} [mΩ : MeasurableSpace Ω] [mΘ : MeasurableSpace Θ]
  [mE : MeasurableSpace E]

/-- **Independent and identically distributed given a parameter** (Gilboa, p. 65 and footnote 33):
the joint law of the parameter `T` and the sequence `X` is obtained by drawing `T` from its law and
then drawing the variables independently from `κ T`. -/
def IIDGiven (T : Ω → Θ) (X : ℕ → Ω → E) (κ : Kernel Θ E) [IsMarkovKernel κ]
    (P : Measure Ω) : Prop :=
  P.map (fun ω => (T ω, fun i => X i ω)) = P.map T ⊗ₘ iidKernel κ

/-- A sequence that is i.i.d. given a parameter has the law of the mixture, the mixing measure
being the law of the parameter. -/
theorem IIDGiven.law {T : Ω → Θ} {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) : P.map (fun ω i => X i ω) = mixture (P.map T) κ := by
  have h1 := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h1
  rw [mixture_eq_snd]
  exact h1

/-- A sequence that is i.i.d. given a parameter is exchangeable. -/
theorem IIDGiven.exchangeable {T : Ω → Θ} {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) : Exchangeable X P :=
  claim_6_3_3_mixture_exchangeable_variables hX _ κ (h.law hT hX)

/-- For every prior on the parameter and every family of laws there is a model: the parameter and
the sequence are the coordinates of the product space. -/
theorem iidGiven_model (μ : Measure Θ) [IsProbabilityMeasure μ] (κ : Kernel Θ E)
    [IsMarkovKernel κ] :
    IIDGiven (fun q : Θ × (ℕ → E) => q.1) (fun i q => q.2 i) κ (μ ⊗ₘ iidKernel κ) ∧
      (μ ⊗ₘ iidKernel κ).map (fun q => q.1) = μ := by
  have h1 : (μ ⊗ₘ iidKernel κ).map (fun q => q.1) = μ := Measure.fst_compProd μ _
  refine ⟨?_, h1⟩
  rw [IIDGiven, h1]
  exact Measure.map_id

/-- The conditional law of the sequence given the parameter is the i.i.d. law. -/
theorem IIDGiven.condDistrib_eq [StandardBorelSpace E] [Nonempty E] {T : Ω → Θ} {X : ℕ → Ω → E}
    {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Measurable T) (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) :
    ∀ᵐ ω ∂P, condDistrib (fun ω i => X i ω) T P (T ω) = iidKernel κ (T ω) :=
  ae_of_ae_map hT.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd hT.aemeasurable (by fun_prop) h)

/-- **Conditional independence given the parameter** (Gilboa, p. 65): given the parameter, the
probability that the variables with index in `S` fall in the sets `t i` is the product of the
probabilities `κ T (t i)`. -/
theorem claim_6_3_3_conditional_product [StandardBorelSpace E] [Nonempty E] {T : Ω → Θ}
    {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Measurable T) (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (S : Finset ℕ)
    {t : ℕ → Set E} (ht : ∀ i ∈ S, MeasurableSet (t i)) :
    P⟦⋂ i ∈ S, X i ⁻¹' t i | mΘ.comap T⟧ =ᵐ[P] fun ω => ∏ i ∈ S, (κ (T ω)).real (t i) := by
  have hm : MeasurableSet (Set.pi (↑S) t) := .pi S.countable_toSet (fun i hi => ht i hi)
  have h1 : (fun ω i => X i ω) ⁻¹' (Set.pi (↑S) t) = ⋂ i ∈ S, X i ⁻¹' t i := by
    ext ω
    simp
  have h2 := condDistrib_ae_eq_condExp (μ := P) hT (measurable_pi_iff.2 hX) hm
  rw [h1] at h2
  refine h2.symm.trans ?_
  filter_upwards [h.condDistrib_eq hT hX] with ω hω
  rw [hω, iidKernel_apply, measureReal_def, Measure.infinitePi_pi _ ht, ENNReal.toReal_prod]
  rfl

/-- **Identical distribution given the parameter**: the conditional law of every variable is
`κ T`, the same for all of them. -/
theorem claim_6_3_3_conditional_marginal [StandardBorelSpace E] [Nonempty E] {T : Ω → Θ}
    {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : Measurable T) (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (i : ℕ)
    {t : Set E} (ht : MeasurableSet t) :
    P⟦X i ⁻¹' t | mΘ.comap T⟧ =ᵐ[P] fun ω => (κ (T ω)).real t := by
  have h1 := claim_6_3_3_conditional_product hT hX h {i} (t := fun _ => t) (fun _ _ => ht)
  simpa using h1

/-- The variables are conditionally independent given the parameter, in the sense of Mathlib's
`iCondIndepFun` (which needs a standard Borel probability space). -/
theorem claim_6_3_3_iCondIndepFun [StandardBorelSpace Ω] [StandardBorelSpace E] [Nonempty E]
    {T : Ω → Θ} {X : ℕ → Ω → E} {κ : Kernel Θ E} [IsMarkovKernel κ] {P : Measure Ω}
    [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) : iCondIndepFun (mΘ.comap T) hT.comap_le X P := by
  rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ => mE) X hX]
  intro S t ht
  refine (claim_6_3_3_conditional_product hT hX h S ht).trans ?_
  have h1 : ∀ᵐ ω ∂P, ∀ i ∈ S, (P⟦X i ⁻¹' t i | mΘ.comap T⟧) ω = (κ (T ω)).real (t i) := by
    exact (S.eventually_all).2 fun i hi => claim_6_3_3_conditional_marginal hT hX h i (ht i hi)
  filter_upwards [h1] with ω hω
  rw [Finset.prod_apply]
  exact (Finset.prod_congr rfl hω).symm

/-- When the variables are integrable, almost every conditional law has a finite mean. -/
theorem IIDGiven.integrable_ae {T : Ω → Θ} {X : ℕ → Ω → ℝ} {κ : Kernel Θ ℝ} [IsMarkovKernel κ]
    {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T) (hX : ∀ i, Measurable (X i))
    (h : IIDGiven T X κ P) (hint : Integrable (X 0) P) :
    ∀ᵐ θ ∂(P.map T), Integrable (fun y => y) (κ θ) := by
  have hmeas : Measurable (fun ω => (T ω, fun i => X i ω)) := by fun_prop
  have h1 : Integrable (fun q : Θ × (ℕ → ℝ) => q.2 0) (P.map T ⊗ₘ iidKernel κ) := by
    rw [← h, integrable_map_measure (by fun_prop) hmeas.aemeasurable]
    exact hint
  have h2 := ((Measure.integrable_compProd_iff h1.aestronglyMeasurable).1 h1).1
  filter_upwards [h2] with θ hθ
  have h3 : (iidKernel κ θ).map (fun x => x 0) = κ θ := by
    rw [iidKernel_apply]
    exact Measure.infinitePi_map_eval _ 0
  have h4 : IdentDistrib (fun x : ℕ → ℝ => x 0) (fun y : ℝ => y) (iidKernel κ θ) (κ θ) :=
    ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable,
      h3.trans Measure.map_id.symm⟩
  exact h4.integrable_snd hθ

/-- **The conditional expectation of every variable given the parameter** is the mean of `κ T`; it
does not depend on the index `i` (Gilboa, p. 66). -/
theorem claim_6_3_3_conditional_expectation {T : Ω → Θ} {X : ℕ → Ω → ℝ} {κ : Kernel Θ ℝ}
    [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T)
    (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (hint : Integrable (X 0) P) (i : ℕ) :
    P[X i | mΘ.comap T] =ᵐ[P] fun ω => ∫ y, y ∂(κ (T ω)) := by
  have hi : Integrable (X i) P :=
    (claim_6_3_3_identically_distributed hX (h.exchangeable hT hX) 0 i).integrable_snd hint
  have h1 := condExp_ae_eq_integral_condDistrib (μ := P) hT
    (Y := fun ω i => X i ω) (by fun_prop) (f := fun x : ℕ → ℝ => x i)
    (measurable_pi_apply i).stronglyMeasurable hi
  refine h1.trans ?_
  filter_upwards [h.condDistrib_eq hT hX] with ω hω
  rw [hω]
  have h3 : (iidKernel κ (T ω)).map (fun x => x i) = κ (T ω) := by
    rw [iidKernel_apply]
    exact Measure.infinitePi_map_eval _ i
  have h4 : IdentDistrib (fun x : ℕ → ℝ => x i) (fun y : ℝ => y) (iidKernel κ (T ω)) (κ (T ω)) :=
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable,
      h3.trans Measure.map_id.symm⟩
  exact h4.integral_eq

/-- **Law of large numbers for sequences that are i.i.d. given a parameter** (Gilboa, p. 66): for
integrable real variables and a parameter in any measurable space, the sample average converges
with probability one to the conditional expectation, given the parameter, of any one of the
variables. -/
theorem claim_6_3_3_lln_given_parameter {T : Ω → Θ} {X : ℕ → Ω → ℝ} {κ : Kernel Θ ℝ}
    [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P] (hT : Measurable T)
    (hX : ∀ i, Measurable (X i)) (h : IIDGiven T X κ P) (hint : Integrable (X 0) P) (i : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (sampleMean (fun j => X j ω)) atTop (𝓝 ((P[X i | mΘ.comap T]) ω)) := by
  have hTP : IsProbabilityMeasure (P.map T) := inferInstance
  have h1 := claim_6_3_3_lln_mixture (P.map T) κ (h.integrable_ae hT hX hint)
  rw [← h] at h1
  have h2 := ae_of_ae_map (by fun_prop) h1
  filter_upwards [h2, claim_6_3_3_conditional_expectation hT hX h hint i] with ω hω hω'
  rw [hω']
  exact hω

/-- The parameter of a sequence of variables: the limit of its sample averages, in `[0, 1]`. -/
noncomputable def parameter (X : ℕ → Ω → ℝ) (ω : Ω) : unitInterval :=
  limitFrequency (fun i => X i ω)

/-- The parameter is a random variable. -/
theorem measurable_parameter {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable (parameter X) :=
  measurable_limitFrequency.comp (measurable_pi_iff.2 hX)

/-- When the law of the sequence is a mixture of Bernoulli sequences, the mixing measure is the law
of the parameter. -/
theorem parameter_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) : P.map (parameter X) = μ := by
  rw [← coinMixture_limitFrequency_law μ, ← hlaw,
    Measure.map_map measurable_limitFrequency (by fun_prop)]
  rfl

/-- **An exchangeable sequence of 0-1 variables is i.i.d. `B(p)` given a parameter `p`**
(Gilboa, p. 65). The parameter is a random variable on the given probability space, the limit of
the sample averages. -/
theorem claim_6_3_3_iid_given_parameter {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    IIDGiven (parameter X) X bernoulliKernel P := by
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  have hL := measurable_limitFrequency
  rw [IIDGiven, parameter_law hX hlaw, ← coinMixture_map_limitFrequency μ, ← hlaw,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Law of large numbers for exchangeable 0-1 variables** (Gilboa, p. 66): the sample average
converges with probability one, and the limit is the parameter `p`. -/
theorem claim_6_3_3_lln_exchangeable {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∀ᵐ ω ∂P, Tendsto (sampleMean (fun i => X i ω)) atTop (𝓝 (parameter X ω : ℝ)) := by
  have hP := measurable_parameter hX
  have hTP : IsProbabilityMeasure (P.map (parameter X)) := inferInstance
  have h1 := claim_6_3_3_lln_coin_mixture (P.map (parameter X))
  rw [← claim_6_3_3_iid_given_parameter hX h01 h] at h1
  exact ae_of_ae_map (by fun_prop) h1

/-- For an exchangeable sequence of 0-1 variables the conditional expectation of every variable
given the parameter is the parameter (Gilboa, p. 66: it does not depend on `i`). -/
theorem claim_6_3_3_condExp_eq_parameter {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P)
    (h : Exchangeable X P) (i : ℕ) :
    P[X i | MeasurableSpace.comap (parameter X) inferInstance] =ᵐ[P]
      fun ω => (parameter X ω : ℝ) := by
  have h0 : Integrable (X 0) P := by
    simpa using zeroOne_prod_integrable hX h01 {0} (fun i => i)
  have h1 := claim_6_3_3_conditional_expectation (measurable_parameter hX) hX
    (claim_6_3_3_iid_given_parameter hX h01 h) h0 i
  simpa only [bernoulliKernel_mean] using h1

/-- **de Finetti's law of large numbers** as the book states it (Gilboa, p. 66), for exchangeable
0-1 variables: the sample average converges with probability one to the conditional expectation of
`X i` given the parameter, for every `i`. Independence is not assumed. -/
theorem claim_6_3_3_lln_condExp {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) (i : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (sampleMean (fun j => X j ω)) atTop
      (𝓝 ((P[X i | MeasurableSpace.comap (parameter X) inferInstance]) ω)) := by
  filter_upwards [claim_6_3_3_lln_exchangeable hX h01 h,
    claim_6_3_3_condExp_eq_parameter hX h01 h i] with ω hω hω'
  rwa [hω']

/-- Given the parameter, ones at the indices in `A` and zeros at those in `B` have conditional
probability `p ^ |A| (1 - p) ^ |B|`. -/
theorem claim_6_3_3_conditional_pattern {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P)
    {A B : Finset ℕ} (hAB : Disjoint A B) :
    P⟦{ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} |
      MeasurableSpace.comap (parameter X) inferInstance⟧ =ᵐ[P]
      fun ω => (parameter X ω : ℝ) ^ A.card * (1 - parameter X ω) ^ B.card := by
  classical
  have h1 := claim_6_3_3_conditional_product (measurable_parameter hX) hX
    (claim_6_3_3_iid_given_parameter hX h01 h) (A ∪ B)
    (t := fun i => if i ∈ A then {1} else {0})
    (fun i _ => by split_ifs <;> exact measurableSet_singleton _)
  have h2 : (⋂ i ∈ A ∪ B, X i ⁻¹' (if i ∈ A then {1} else {0})) =
      {ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_union, Set.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [hi] using h i (Or.inl hi), fun i hi => ?_⟩
      simpa [Finset.disjoint_right.1 hAB hi] using h i (Or.inr hi)
    · rintro ⟨ha, hb⟩ i hi
      by_cases hiA : i ∈ A
      · simpa [hiA] using ha i hiA
      · simpa [hiA] using hb i (hi.resolve_left hiA)
  rw [h2] at h1
  refine h1.trans (Eventually.of_forall fun ω => ?_)
  have h3 : ∏ i ∈ A, (bernoulliKernel (parameter X ω)).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ A, (parameter X ω : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [hi, bernoulliKernel_real_one])
  have h4 : ∏ i ∈ B, (bernoulliKernel (parameter X ω)).real (if i ∈ A then {1} else {0}) =
      ∏ _i ∈ B, (1 - parameter X ω : ℝ) := Finset.prod_congr rfl (fun i hi => by
    simp [Finset.disjoint_right.1 hAB hi, bernoulliKernel_real_zero])
  simp only
  rw [Finset.prod_union hAB, h3, h4, Finset.prod_const, Finset.prod_const]

/-- **The parameter is unique**: any random variable `T` in `[0, 1]` given which the variables are
i.i.d. `B(T)` is equal, with probability one, to the limit of the sample averages. -/
theorem claim_6_3_3_parameter_unique {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {T : Ω → unitInterval} (hT : Measurable T)
    (h : IIDGiven T X bernoulliKernel P) : T =ᵐ[P] parameter X := by
  have hTP : IsProbabilityMeasure (P.map T) := inferInstance
  have h1 := claim_6_3_3_lln_coin_mixture (P.map T)
  rw [← h] at h1
  filter_upwards [ae_of_ae_map (by fun_prop) h1] with ω hω
  exact (limitFrequency_eq hω).symm

end Gilboa.Exchangeability
