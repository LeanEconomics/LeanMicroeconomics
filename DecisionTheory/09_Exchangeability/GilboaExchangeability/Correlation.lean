/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaExchangeability.GivenParameter
import Mathlib.Probability.Moments.Covariance

/-!
# Correlations are due to the unknown parameter

Gilboa, *Theory of Decision under Uncertainty*, Sections 6.3.2-6.3.3 (pp. 62-63 and 65). When 0-1
variables are i.i.d. given `p` and `p` is drawn from `μ`:

* the mean of each variable is the mean of `p`, and the covariance of two variables is the variance
  of `p`, so it is never negative;
* the variables are independent if and only if `p` is known, that is, `μ` is a point mass; it is
  the same to ask that two of the variables are independent, or uncorrelated;
* the sample average converges to a constant with probability one only in that case.
-/

namespace Gilboa.Exchangeability

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Variables whose law is a mixture of Bernoulli sequences are 0-1 variables. -/
theorem zeroOneValued_of_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) : ZeroOneValued X P := by
  rw [zeroOneValued_map hX, hlaw]
  exact coinMixture_zeroOneValued μ

/-- The probability of a finite pattern of ones and zeros, for variables whose law is the mixture
with mixing measure `μ`. -/
theorem pattern_probability_of_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} (hlaw : P.map (fun ω i => X i ω) = coinMixture μ)
    {A B : Finset ℕ} (hAB : Disjoint A B) :
    P.real {ω | (∀ i ∈ A, X i ω = 1) ∧ ∀ i ∈ B, X i ω = 0} =
      ∫ p, (p : ℝ) ^ A.card * (1 - p) ^ B.card ∂μ := by
  rw [← claim_6_3_3_pattern_probability μ hAB, ← hlaw, map_measureReal_apply (by fun_prop)]
  · rfl
  · have h1 : {x : ℕ → ℝ | (∀ i ∈ A, x i = 1) ∧ ∀ i ∈ B, x i = 0} =
        Set.pi (↑A) (fun _ => {1}) ∩ Set.pi (↑B) (fun _ => {0}) := by
      ext x
      simp
    rw [h1]
    exact (MeasurableSet.pi A.countable_toSet (fun _ _ => measurableSet_singleton _)).inter
      (.pi B.countable_toSet (fun _ _ => measurableSet_singleton _))

/-- The mean of a product of distinct variables is a moment of the mixing measure. -/
theorem integral_prod_of_law {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) (S : Finset ℕ) :
    ∫ ω, ∏ i ∈ S, X i ω ∂P = ∫ p, (p : ℝ) ^ S.card ∂μ := by
  rw [← zeroOne_real_ones hX (zeroOneValued_of_law hX hlaw)]
  simpa using pattern_probability_of_law hX hlaw (Finset.disjoint_empty_right S)

/-- The mean of each variable is the mean of the parameter. -/
theorem claim_6_3_3_mean {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : ∀ i, Measurable (X i))
    {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) (i : ℕ) :
    ∫ ω, X i ω ∂P = ∫ p, (p : ℝ) ∂μ := by
  simpa using integral_prod_of_law hX hlaw {i}

/-- A 0-1 variable is square integrable. -/
theorem zeroOne_memLp {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (i : ℕ) : MemLp (X i) 2 P := by
  refine MemLp.of_bound (hX i).aestronglyMeasurable 1 ?_
  filter_upwards [h01 i] with ω hω
  rcases hω with h | h <;> simp [h]

/-- The parameter is square integrable. -/
theorem unitInterval_memLp (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    MemLp (fun p : unitInterval => (p : ℝ)) 2 μ := by
  refine MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg p.2.1]
  exact p.2.2

/-- **All correlation is due to the unknown parameter** (Gilboa, p. 65): the covariance of two
different variables is the variance of the parameter. -/
theorem claim_6_3_3_covariance {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) {i j : ℕ} (hij : i ≠ j) :
    cov[X i, X j; P] = Var[fun p : unitInterval => (p : ℝ); μ] := by
  have h01 := zeroOneValued_of_law hX hlaw
  have h1 := integral_prod_of_law hX hlaw {i, j}
  simp only [Finset.prod_pair hij, Finset.card_pair hij] at h1
  rw [covariance_eq_sub (zeroOne_memLp hX h01 i) (zeroOne_memLp hX h01 j),
    variance_eq_sub (unitInterval_memLp μ), claim_6_3_3_mean hX hlaw i,
    claim_6_3_3_mean hX hlaw j, sq (∫ p, (p : ℝ) ∂μ)]
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [h1]

/-- Two variables of an infinite exchangeable sequence of 0-1 variables are never negatively
correlated. -/
theorem claim_6_3_3_covariance_nonneg {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (h01 : ZeroOneValued X P) (h : Exchangeable X P) {i j : ℕ}
    (hij : i ≠ j) : 0 ≤ cov[X i, X j; P] := by
  obtain ⟨μ, hμ, hlaw⟩ := claim_6_3_3_de_finetti_exists hX h01 h
  rw [claim_6_3_3_covariance hX hlaw hij]
  exact variance_nonneg _ _

/-- A parameter with variance zero is known: its law is a point mass. -/
theorem eq_dirac_of_variance_eq_zero {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (h : Var[fun p : unitInterval => (p : ℝ); μ] = 0) : ∃ p, μ = Measure.dirac p := by
  have h1 := ae_eq_integral_of_variance_eq_zero (unitInterval_memLp μ) h
  obtain ⟨q, hq⟩ := h1.exists
  refine ⟨q, ?_⟩
  have h2 : (fun p : unitInterval => p) =ᵐ[μ] fun _ => q := by
    filter_upwards [h1] with p hp
    exact Subtype.ext (hp.trans hq.symm)
  have h3 : μ.map (fun p : unitInterval => p) = μ.map (fun _ => q) := Measure.map_congr h2
  rw [Measure.map_const, measure_univ, one_smul] at h3
  exact Measure.map_id.symm.trans h3

/-- **Independence only when the parameter is known** (Gilboa, pp. 62-63): for 0-1 variables that
are i.i.d. given a parameter drawn from `μ`, the following are equivalent: the variables are
independent; two given variables are independent; they are uncorrelated; `μ` is a point mass. -/
theorem claim_6_3_2_independent_iff_known {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) {μ : Measure unitInterval}
    [IsProbabilityMeasure μ] (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) {i j : ℕ}
    (hij : i ≠ j) :
    [iIndepFun X P, IndepFun (X i) (X j) P, cov[X i, X j; P] = 0,
      ∃ p, μ = Measure.dirac p].TFAE := by
  have h01 := zeroOneValued_of_law hX hlaw
  tfae_have 1 → 2 := fun h => h.indepFun hij
  tfae_have 2 → 3 := fun h =>
    h.covariance_eq_zero (zeroOne_memLp hX h01 i) (zeroOne_memLp hX h01 j)
  tfae_have 3 → 4 := by
    intro h
    rw [claim_6_3_3_covariance hX hlaw hij] at h
    exact eq_dirac_of_variance_eq_zero h
  tfae_have 4 → 1 := by
    rintro ⟨p, rfl⟩
    exact (iid_of_law_mixture_dirac hX bernoulliKernel p hlaw).1
  tfae_finish

/-- **The classical law of large numbers does not apply** when `p` is not known (Gilboa, p. 62): the
sample average converges with probability one to a constant if and only if `μ` is a point mass. -/
theorem claim_6_3_2_constant_limit_iff_known {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i)) {μ : Measure unitInterval}
    [IsProbabilityMeasure μ] (hlaw : P.map (fun ω i => X i ω) = coinMixture μ) :
    (∃ c : ℝ, ∀ᵐ ω ∂P, Tendsto (sampleMean (fun i => X i ω)) atTop (𝓝 c)) ↔
      ∃ p, μ = Measure.dirac p := by
  have h01 := zeroOneValued_of_law hX hlaw
  have hlln := claim_6_3_3_lln_exchangeable hX h01
    (claim_6_3_3_mixture_exchangeable_variables hX μ bernoulliKernel hlaw)
  have hpar := parameter_law hX hlaw
  constructor
  · rintro ⟨c, hc⟩
    have h1 : ∀ᵐ ω ∂P, (parameter X ω : ℝ) = c := by
      filter_upwards [hc, hlln] with ω h2 h3 using tendsto_nhds_unique h3 h2
    obtain ⟨ω₀, hω₀⟩ := h1.exists
    refine ⟨parameter X ω₀, ?_⟩
    have h2 : parameter X =ᵐ[P] fun _ => parameter X ω₀ := by
      filter_upwards [h1] with ω hω using Subtype.ext (hω.trans hω₀.symm)
    rw [← hpar, Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    have h1 : ∀ᵐ q ∂(P.map (parameter X)), q = p := by
      rw [hpar, ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [hlln, ae_of_ae_map (measurable_parameter hX).aemeasurable h1] with ω h2 h3
    rwa [h3] at h2

end Gilboa.Exchangeability
