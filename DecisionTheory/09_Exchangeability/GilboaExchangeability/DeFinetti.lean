/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.MixtureLimits
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# de Finetti's theorem for 0-1 variables

Gilboa, *Theory of Decision under Uncertainty*, Section 6.3.3 (p. 65): mixing i.i.d. sequences is
the only way to generate exchangeable sequences. The theorem is proved for variables with the
values 0 and 1.

* the `k`-th moment of the average of the first `n` variables tends to the probability that `k`
  distinct variables are all equal to one;
* the laws of the averages on `[0, 1]` have a limit point (compactness of the probability measures
  on a compact space), and its moments are these probabilities;
* `claim_6_3_3_de_finetti`: the sequence is exchangeable exactly when there is a probability `μ`
  on `[0, 1]` such that the law of the sequence is the `μ`-mixture of Bernoulli i.i.d. laws, and
  this `μ` is unique;
* the same theorem for laws on the space of sequences, and in the form of the probabilities of
  finite patterns.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of the product of the first `k` variables; for 0-1 variables it is the probability
that they are all equal to one. -/
noncomputable def jointOnes (X : ℕ → Ω → ℝ) (P : Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, ∏ i : Fin k, X i ω ∂P

/-- With probability one all the variables are 0 or 1 at the same time. -/
theorem zeroOneValued_ae {X : ℕ → Ω → ℝ} {P : Measure Ω} (h01 : ZeroOneValued X P) :
    ∀ᵐ ω ∂P, ∀ i, X i ω = 0 ∨ X i ω = 1 := ae_all_iff.2 h01

/-- A product of numbers equal to 0 or 1 lies in `[0, 1]`. -/
theorem zeroOne_prod_mem {ι : Type*} (s : Finset ι) {x : ι → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) :
    ∏ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => by rcases h i with h | h <;> simp [h]
  exact ⟨Finset.prod_nonneg fun i _ => (h0 i).1,
    Finset.prod_le_one₀ (fun i _ => (h0 i).1) (fun i _ => (h0 i).2)⟩

/-- Products of 0-1 variables are integrable. -/
theorem zeroOne_prod_integrable {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : Integrable (fun ω => ∏ i ∈ s, X (f i) ω) P := by
  refine Integrable.of_bound (C := 1)
    (Finset.measurable_prod s fun i _ => hX (f i)).aestronglyMeasurable ?_
  filter_upwards [zeroOneValued_ae h01] with ω hω
  have h := zeroOne_prod_mem s (x := fun i => X (f i) ω) (fun i => hω (f i))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h.1], h.2⟩

/-- For an exchangeable sequence the mean of a product of distinct variables depends only on their
number. -/
theorem exchangeable_integral_prod {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : ∀ i, Measurable (X i)) (h : Exchangeable X P) {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hf : Function.Injective f) :
    ∫ ω, ∏ i, X (f i) ω ∂P = jointOnes X P (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  have h1 := exchangeable_map_injective hX h hf (g := fun i => (e i : ℕ))
    (Fin.val_injective.comp e.injective)
  have h2 := congrArg (fun m => ∫ x : ι → ℝ, ∏ i, x i ∂m) h1
  have hm : Measurable (fun x : ι → ℝ => ∏ i, x i) := by fun_prop
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable,
    integral_map (by fun_prop) hm.aestronglyMeasurable] at h2
  rw [h2, jointOnes]
  congr 1
  funext ω
  exact Equiv.prod_comp e (fun i => X i ω)

/-- The average of 0-1 variables lies in `[0, 1]`. -/
theorem sampleMean_mem {x : ℕ → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) (n : ℕ) :
    sampleMean x n ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => by rcases h i with h | h <;> simp [h]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h0 i).1) (Nat.cast_nonneg n), ?_⟩
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  calc ∑ i ∈ Finset.range n, x i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (h0 i).2
    _ = n := by simp

/-- The number of maps from `k` points to `n` points that are not injective. -/
theorem card_not_injective (k n : ℕ) :
    ((Finset.univ.filter fun p : Fin k → Fin n => ¬ Function.Injective p).card : ℝ) =
      (n : ℝ) ^ k - n.descFactorial k := by
  classical
  have h1 : (Finset.univ.filter fun p : Fin k → Fin n => Function.Injective p).card =
      n.descFactorial k := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq]
    simp
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun p : Fin k → Fin n => Function.Injective p)
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  have h3 : (n.descFactorial k : ℝ) + ((Finset.univ.filter
      fun p : Fin k → Fin n => ¬ Function.Injective p).card : ℝ) = (n : ℝ) ^ k := by
    exact_mod_cast h2
  linarith

/-- The `k`-th moment of the average of the first `n` variables differs from the probability of
`k` ones by at most the share of the `k`-tuples of indices that have a repetition. -/
theorem sampleMean_moment_bound {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) (k : ℕ) {n : ℕ}
    (hn : 0 < n) :
    |∫ ω, (sampleMean (fun i => X i ω) n) ^ k ∂P - jointOnes X P k| ≤
      1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k := by
  classical
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have h1 : ∀ ω, (sampleMean (fun i => X i ω) n) ^ k =
      (∑ p : Fin k → Fin n, ∏ i, X (p i) ω) / (n : ℝ) ^ k := by
    intro ω
    rw [sampleMean, div_pow, Finset.sum_range (fun i => X i ω), Finset.sum_pow',
      Fintype.piFinset_univ]
  have hint : ∀ p : Fin k → Fin n, Integrable (fun ω => ∏ i, X (p i) ω) P :=
    fun p => zeroOne_prod_integrable hX h01 Finset.univ (fun i => (p i : ℕ))
  have hbd : ∀ p : Fin k → Fin n, ∫ ω, ∏ i, X (p i) ω ∂P ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    have hae : ∀ᵐ ω ∂P, ∏ i, X (p i) ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [zeroOneValued_ae h01] with ω hω
      exact zeroOne_prod_mem Finset.univ (x := fun i => X (p i) ω) (fun i => hω (p i))
    refine ⟨integral_nonneg_of_ae (hae.mono fun ω hω => hω.1), ?_⟩
    calc ∫ ω, ∏ i, X (p i) ω ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono_ae (hint p) (integrable_const _) (hae.mono fun ω hω => hω.2)
      _ = 1 := by simp
  have hinj : ∀ p : Fin k → Fin n, Function.Injective p →
      ∫ ω, ∏ i, X (p i) ω ∂P = jointOnes X P k := by
    intro p hp
    have := exchangeable_integral_prod hX h (f := fun i => (p i : ℕ)) (Fin.val_injective.comp hp)
    simpa using this
  have hJ : jointOnes X P k ∈ Set.Icc (0 : ℝ) 1 := by
    have hae : ∀ᵐ ω ∂P, ∏ i : Fin k, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [zeroOneValued_ae h01] with ω hω
      exact zeroOne_prod_mem Finset.univ (x := fun i : Fin k => X i ω) (fun i => hω i)
    refine ⟨integral_nonneg_of_ae (hae.mono fun ω hω => hω.1), ?_⟩
    calc ∫ ω, ∏ i : Fin k, X i ω ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono_ae (zeroOne_prod_integrable hX h01 Finset.univ (fun i : Fin k => (i : ℕ)))
            (integrable_const _) (hae.mono fun ω hω => hω.2)
      _ = 1 := by simp
  simp_rw [h1]
  rw [integral_div, integral_finsetSum _ (fun p _ => hint p)]
  have h2 : (∑ p : Fin k → Fin n, ∫ ω, ∏ i, X (p i) ω ∂P) / (n : ℝ) ^ k - jointOnes X P k =
      (∑ p : Fin k → Fin n, (∫ ω, ∏ i, X (p i) ω ∂P - jointOnes X P k)) / (n : ℝ) ^ k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp
  have h3 : |∑ p : Fin k → Fin n, (∫ ω, ∏ i, X (p i) ω ∂P - jointOnes X P k)| ≤
      (n : ℝ) ^ k - n.descFactorial k := by
    rw [← card_not_injective k n, Finset.card_filter, Nat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    by_cases hp : Function.Injective p
    · simp [hinj p hp, hp]
    · have h4 := hbd p
      simp only [hp, not_false_eq_true, ite_true, Nat.cast_one]
      rw [abs_le]
      exact ⟨by linarith [h4.1, hJ.2], by linarith [h4.2, hJ.1]⟩
  rw [h2, abs_div, abs_of_pos hnk, div_le_iff₀ hnk, sub_mul, div_mul_cancel₀ _ hnk.ne', one_mul]
  exact h3

/-- The moments of the averages converge to the probabilities of ones. -/
theorem sampleMean_moment_tendsto {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) (k : ℕ) :
    Tendsto (fun n => ∫ ω, (sampleMean (fun i => X i ω) n) ^ k ∂P) atTop
      (𝓝 (jointOnes X P k)) := by
  have h1 : Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
    have h2 := isEquivalent_descFactorial k
    rwa [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop 0).mono fun n hn => by positivity)] at h2
  have h2 : Tendsto (fun n : ℕ => 1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using h1.const_sub 1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq]
  exact sampleMean_moment_bound hX h01 h k hn

/-- There is a probability measure on `[0, 1]` whose moments are the probabilities that `k`
distinct variables of the exchangeable sequence are all equal to one. -/
theorem exists_measure_moments {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      ∀ k : ℕ, ∫ p, (p : ℝ) ^ k ∂μ = jointOnes X P k := by
  let A : ℕ → Ω → unitInterval :=
    fun n ω => Set.projIcc 0 1 zero_le_one (sampleMean (fun i => X i ω) n)
  have hA : ∀ n, Measurable (A n) := fun n =>
    continuous_projIcc.measurable.comp ((measurable_sampleMean n).comp (by fun_prop))
  let ν : ℕ → ProbabilityMeasure unitInterval := fun n => ⟨P.map (A n), inferInstance⟩
  let U := (hyperfilter ℕ).map ν
  have hU : Tendsto ν (hyperfilter ℕ : Filter ℕ) (𝓝 U.lim) := U.le_nhds_lim
  refine ⟨U.lim, inferInstance, fun k => ?_⟩
  let f : BoundedContinuousFunction unitInterval ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p => (p : ℝ) ^ k, by fun_prop⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hU) f
  have h2 : ∀ n, ∫ p, f p ∂(ν n : Measure unitInterval) =
      ∫ ω, (sampleMean (fun i => X i ω) n) ^ k ∂P := by
    intro n
    have h3 : ∫ p, f p ∂(P.map (A n)) = ∫ ω, f (A n ω) ∂P :=
      integral_map (hA n).aemeasurable f.continuous.aestronglyMeasurable
    refine h3.trans (integral_congr_ae ?_)
    filter_upwards [zeroOneValued_ae h01] with ω hω
    have h4 := Set.projIcc_of_mem (zero_le_one (α := ℝ)) (sampleMean_mem hω n)
    simp [f, A, h4]
  simp_rw [h2] at h1
  exact tendsto_nhds_unique h1
    ((sampleMean_moment_tendsto hX h01 h k).mono_left Nat.hyperfilter_le_atTop)

/-- For 0-1 variables the probability that all variables with index in `S` are equal to one is the
mean of their product. -/
theorem zeroOne_real_ones {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    (h01 : ZeroOneValued X P) (S : Finset ℕ) :
    P.real {ω | ∀ i ∈ S, X i ω = 1} = ∫ ω, ∏ i ∈ S, X i ω ∂P := by
  have hm : MeasurableSet {ω | ∀ i ∈ S, X i ω = 1} := by
    have h1 : {ω | ∀ i ∈ S, X i ω = 1} = ⋂ i ∈ S, X i ⁻¹' {1} := by
      ext ω
      simp
    rw [h1]
    exact S.measurableSet_biInter fun i _ => hX i (measurableSet_singleton _)
  rw [← integral_indicator_one hm]
  refine integral_congr_ae ?_
  filter_upwards [zeroOneValued_ae h01] with ω hω
  by_cases hS : ∀ i ∈ S, X i ω = 1
  · rw [Set.indicator_of_mem (by exact hS), Finset.prod_congr rfl hS]
    simp
  · rw [Set.indicator_of_notMem (by exact hS)]
    push Not at hS
    obtain ⟨i, hi, hne⟩ := hS
    exact (Finset.prod_eq_zero hi ((hω i).resolve_right hne)).symm

/-- The law of a sequence of 0-1 variables is concentrated on 0-1 sequences. -/
theorem zeroOneValued_map {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i)) :
    ZeroOneValued X P ↔
      ZeroOneValued (fun i (x : ℕ → ℝ) => x i) (P.map (fun ω i => X i ω)) := by
  refine forall_congr' fun i => ?_
  have hm : MeasurableSet {x : ℕ → ℝ | x i = 0 ∨ x i = 1} :=
    ((Set.toFinite {(0 : ℝ), 1}).measurableSet).preimage (measurable_pi_apply i)
  rw [ae_map_iff (by fun_prop) hm]

/-- **de Finetti's theorem, existence** (Gilboa, p. 65): the law of an exchangeable sequence of
0-1 variables is a mixture of the laws of Bernoulli i.i.d. sequences. -/
theorem claim_6_3_3_de_finetti_exists {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      P.map (fun ω i => X i ω) = coinMixture μ := by
  obtain ⟨μ, hμ, hmom⟩ := exists_measure_moments hX h01 h
  refine ⟨μ, hμ, ?_⟩
  refine zeroOne_law_ext ((zeroOneValued_map hX).1 h01) (coinMixture_zeroOneValued μ) fun S => ?_
  rw [← measureReal_eq_measureReal_iff, coinMixture_real_ones, hmom]
  have hm : MeasurableSet {x : ℕ → ℝ | ∀ i ∈ S, x i = 1} := by
    have h1 : {x : ℕ → ℝ | ∀ i ∈ S, x i = 1} = Set.pi (↑S) (fun _ => {1}) := by
      ext x
      simp
    rw [h1]
    exact .pi S.countable_toSet (fun _ _ => measurableSet_singleton _)
  rw [map_measureReal_apply (by fun_prop) hm]
  have h2 := exchangeable_integral_prod hX h (f := fun i : S => (i : ℕ)) Subtype.val_injective
  rw [Fintype.card_coe] at h2
  rw [← h2]
  refine (zeroOne_real_ones hX h01 S).trans ?_
  congr 1
  funext ω
  exact (Finset.prod_coe_sort S (fun i => X i ω)).symm

/-- **de Finetti's theorem** for 0-1 variables (Gilboa, p. 65): a sequence of 0-1 random variables
on any probability space is exchangeable if and only if there is one and only one probability
measure `μ` on `[0, 1]` such that the sequence has the law of variables that are i.i.d. `B(p)`
given a parameter `p` drawn from `μ`. -/
theorem claim_6_3_3_de_finetti {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) :
    Exchangeable X P ↔ ∃! μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      P.map (fun ω i => X i ω) = coinMixture μ := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
    refine ⟨μ, ⟨hμ, hlaw⟩, ?_⟩
    rintro ν ⟨hν, hlaw'⟩
    exact coinMixture_injective (hlaw'.symm.trans hlaw)
  · rintro ⟨μ, ⟨_, hlaw⟩, -⟩
    exact claim_6_3_3_mixture_exchangeable_variables hX μ bernoulliKernel hlaw

/-- **de Finetti's theorem for laws on sequences**: a probability on the space of sequences that is
concentrated on 0-1 sequences is exchangeable if and only if it is the mixture of Bernoulli i.i.d.
laws for one and only one mixing probability on `[0, 1]`. -/
theorem claim_6_3_3_de_finetti_law {Q : Measure (ℕ → ℝ)} [IsProbabilityMeasure Q]
    (h01 : ZeroOneValued (fun i (x : ℕ → ℝ) => x i) Q) :
    Exchangeable (fun (i : ℕ) (x : ℕ → ℝ) => x i) Q ↔
      ∃! μ : Measure unitInterval, IsProbabilityMeasure μ ∧ Q = coinMixture μ := by
  have h := claim_6_3_3_de_finetti (P := Q) (fun i => measurable_pi_apply i) h01
  have h1 : Q.map (fun (x : ℕ → ℝ) i => x i) = Q := Measure.map_id
  rwa [h1] at h

/-- **de Finetti's theorem, probabilities of finite patterns**: for an exchangeable sequence of 0-1
variables there is a probability `μ` on `[0, 1]` such that every pattern with ones at the indices
in `A` and zeros at those in `B` has probability `∫ p ^ |A| (1 - p) ^ |B| dμ`. -/
theorem claim_6_3_3_de_finetti_patterns {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ ∀ A B : Finset ℕ, Disjoint A B →
      P.real {ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} =
        ∫ p, (p : ℝ) ^ A.card * (1 - p) ^ B.card ∂μ := by
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  refine ⟨μ, hμ, fun A B hAB => ?_⟩
  rw [← claim_6_3_3_pattern_probability μ hAB, ← hlaw, map_measureReal_apply (by fun_prop)]
  · rfl
  · have h1 : {x : ℕ → ℝ | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
        Set.pi (↑A) (fun _ => {1}) ∩ Set.pi (↑B) (fun _ => {0}) := by
      ext x
      simp
    rw [h1]
    exact (MeasurableSet.pi A.countable_toSet (fun _ _ => measurableSet_singleton _)).inter
      (.pi B.countable_toSet (fun _ _ => measurableSet_singleton _))

end Gilboa.Exchangeability
