/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.McFaddenUniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The Gumbel distribution is translation complete

Chambers and Echenique, *Revealed Preference Theory*, p. 108: the hypotheses of Proposition 7.8 can
be satisfied. In the variable `u = e^{-x}` the condition `∫ f(x + t) dG(x) = 0` for all `t` says
that the Laplace transform of the bounded function `u ↦ f(-log u)` vanishes on `(0, ∞)`; by
Weierstrass' theorem the function is then zero almost everywhere.
-/

namespace CE.StochasticChoice

open MeasureTheory ProbabilityTheory Filter Topology Polynomial

/-- The function `p ↦ g(-log p)` is continuous on `[0, 1]` if `g` is continuous with compact support
in `(0, ∞)`. -/
theorem laplace_continuous_transform {g : ℝ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    (hU : tsupport g ⊆ Set.Ioi 0) : Continuous fun p : ℝ => g (-Real.log p) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases eq_or_ne p 0 with rfl | hp
  · have h0 : g 0 = 0 := by
      by_contra h
      exact lt_irrefl _ (Set.mem_Ioi.1 (hU (subset_tsupport g h)))
    obtain ⟨R, hR⟩ := hs.isCompact.bddAbove
    have h1 : ∀ᶠ p in 𝓝[≠] (0 : ℝ), g (-Real.log p) = 0 := by
      have h2 := Real.tendsto_log_nhdsNE_zero.eventually (eventually_lt_atBot (-R))
      filter_upwards [h2] with p hp
      by_contra h
      have := hR (subset_tsupport g h)
      linarith
    have h3 : Tendsto (fun p : ℝ => g (-Real.log p)) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (h1.mono fun p hp => hp.symm)
    have h4 : g (-Real.log 0) = 0 := by rw [Real.log_zero, neg_zero, h0]
    rw [← continuousWithinAt_compl_self]
    change Tendsto _ _ (𝓝 (g (-Real.log 0)))
    rw [h4]
    exact h3
  · exact hg.continuousAt.comp (Real.continuousAt_log hp).neg

/-- **Uniqueness of the Laplace transform** for bounded functions: if `h` is bounded and measurable
and `∫₀^∞ h(u) e^{-cu} du = 0` for all `c > 0`, then `h = 0` almost everywhere on `(0, ∞)`. -/
theorem laplace_unique {h : ℝ → ℝ} (hm : Measurable h) {M : ℝ} (hM : ∀ u, |h u| ≤ M)
    (h0 : ∀ c > 0, ∫ u in Set.Ioi 0, h u * Real.exp (-(c * u)) = 0) :
    ∀ᵐ u, u ∈ Set.Ioi (0 : ℝ) → h u = 0 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hexp : ∀ c : ℝ, 0 < c → IntegrableOn (fun u => Real.exp (-(c * u))) (Set.Ioi 0) := by
    intro c hc
    simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hc
  have hint : ∀ c : ℝ, 0 < c → IntegrableOn (fun u => h u * Real.exp (-(c * u))) (Set.Ioi 0) := by
    intro c hc
    exact (hexp c hc).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hM u)
  have hw : IntegrableOn (fun u => h u * Real.exp (-u)) (Set.Ioi 0) := by
    simpa only [one_mul] using hint 1 one_pos
  have he : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa only [one_mul] using hexp 1 one_pos
  have hpoly : ∀ P : ℝ[X], IntegrableOn (fun u => P.eval (Real.exp (-u)) * (h u * Real.exp (-u)))
      (Set.Ioi 0) ∧ ∫ u in Set.Ioi 0, P.eval (Real.exp (-u)) * (h u * Real.exp (-u)) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [Polynomial.eval_add, add_mul]
      refine ⟨hP.1.add hQ.1, ?_⟩
      rw [integral_add hP.1 hQ.1, hP.2, hQ.2, add_zero]
    | monomial n a =>
      have h1 : ∀ u : ℝ, (Polynomial.monomial n a).eval (Real.exp (-u)) *
          (h u * Real.exp (-u)) = a * (h u * Real.exp (-(((n : ℝ) + 1) * u))) := by
        intro u
        rw [Polynomial.eval_monomial, ← Real.exp_nat_mul]
        have : Real.exp (-(((n : ℝ) + 1) * u)) = Real.exp (n * -u) * Real.exp (-u) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [this]
        ring
      have hn : (0 : ℝ) < n + 1 := by positivity
      simp only [h1]
      exact ⟨(hint _ hn).const_mul a, by rw [integral_const_mul, h0 _ hn, mul_zero]⟩
  have key : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
      ∫ u in Set.Ioi 0, g u * (h u * Real.exp (-u)) = 0 := by
    intro g hg hs hU
    have hcont := laplace_continuous_transform hg hs hU
    obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hs
    have hgi : IntegrableOn (fun u => g u * (h u * Real.exp (-u))) (Set.Ioi 0) :=
      hw.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hB)
    have hbound : ∀ η > 0, |∫ u in Set.Ioi 0, g u * (h u * Real.exp (-u))| ≤ η * M := by
      intro η hη
      obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hcont.continuousOn η hη
      have h1 : ∫ u in Set.Ioi 0, g u * (h u * Real.exp (-u)) =
          ∫ u in Set.Ioi 0, (g u - P.eval (Real.exp (-u))) * (h u * Real.exp (-u)) := by
        simp only [sub_mul]
        rw [integral_sub hgi (hpoly P).1, (hpoly P).2, sub_zero]
      have h2 : ∫ u in Set.Ioi (0 : ℝ), η * M * Real.exp (-u) = η * M := by
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
      rw [h1, ← h2, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (he.const_mul _) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      have h3 := hP (Real.exp (-u)) ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (neg_nonpos.2 (Set.mem_Ioi.1 hu).le)⟩
      rw [Real.log_exp, neg_neg, abs_sub_comm] at h3
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h3.le (hM u) (abs_nonneg _) hη.le) (Real.exp_pos _).le
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (abs_nonneg _))
    refine (hbound (η / (M + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hloc : LocallyIntegrableOn (fun u => h u * Real.exp (-u)) (Set.Ioi 0) volume :=
    hw.locallyIntegrableOn
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hs hU => by
    have h1 := key g hg.continuous hs hU
    rw [← h1]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    have : g u = 0 := by
      by_contra hne
      exact hu (hU (subset_tsupport g hne))
    rw [this, zero_smul]
  filter_upwards [hae] with u hu hpos
  exact (mul_eq_zero.1 (hu hpos)).resolve_right (Real.exp_pos _).ne'

/-- **The Gumbel distribution is translation complete** (cf. p. 108). -/
theorem gumbel_translationComplete {α : ℝ} (hα : 0 < α) :
    TranslationComplete (gumbelMeasure α) := by
  intro f hf ⟨M, hM⟩ _ _ hint
  let h : ℝ → ℝ := fun u => f (-Real.log u)
  have hm : Measurable h := hf.comp Real.measurable_log.neg
  have h0 : ∀ c > 0, ∫ u in Set.Ioi 0, h u * Real.exp (-(c * u)) = 0 := by
    intro c hc
    have hca : 0 < c / α := div_pos hc hα
    have h1 := hint (Real.log (c / α))
    rw [integral_gumbel hα (g := fun x => f (x + Real.log (c / α)))
      (hf.comp (measurable_add_const _))] at h1
    have h2 : ∀ d ∈ Set.Ioi (0 : ℝ), α * Real.exp (-(α * d)) *
        f (-Real.log d + Real.log (c / α)) =
          α * (fun u => h u * Real.exp (-(c * u))) ((c / α)⁻¹ * d) := by
      intro d hd
      have hd' : d ≠ 0 := (Set.mem_Ioi.1 hd).ne'
      have e1 : -Real.log ((c / α)⁻¹ * d) = -Real.log d + Real.log (c / α) := by
        rw [Real.log_mul (inv_ne_zero hca.ne') hd', Real.log_inv]
        ring
      have e2 : c * ((c / α)⁻¹ * d) = α * d := by
        field_simp
      simp only [h]
      rw [e1, e2]
      ring
    have h3 : ∫ d in Set.Ioi 0, α * (fun u => h u * Real.exp (-(c * u))) ((c / α)⁻¹ * d) = 0 := by
      rw [← setIntegral_congr_fun measurableSet_Ioi h2]
      exact h1
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun u => h u * Real.exp (-(c * u))) 0
      (inv_pos.2 hca), mul_zero, inv_inv, smul_eq_mul] at h3
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hα.ne')).resolve_left hca.ne')
  have h4 := laplace_unique hm (fun u => hM _) h0
  have h5 : volume {u : ℝ | u ∈ Set.Ioi (0 : ℝ) ∧ h u ≠ 0} = 0 := by
    refine measure_mono_null (fun u hu => ?_) (ae_iff.1 h4)
    exact fun hc => hu.2 (hc hu.1)
  have h6 : volume ((fun u => -Real.log u) '' {u : ℝ | u ∈ Set.Ioi (0 : ℝ) ∧ h u ≠ 0}) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun u hu => ?_) h5
    exact ((Real.differentiableAt_log (Set.mem_Ioi.1 hu.1).ne').neg).differentiableWithinAt
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h6
  refine ⟨Real.exp (-x), ⟨Real.exp_pos _, ?_⟩, by simp⟩
  simp only [h, Real.log_exp, neg_neg]
  exact hx

/-- The Gumbel distribution is translation complete also with "almost surely" read with respect to
the distribution itself, which has a density. -/
theorem gumbel_translationCompleteAE {α : ℝ} (hα : 0 < α) :
    TranslationCompleteAE (gumbelMeasure α) := by
  intro f hf hb h1 h2 hint
  have hae := gumbel_translationComplete hα f hf hb h1 h2 hint
  have := isProbabilityMeasure_gumbel hα
  have hN : MeasurableSet {x | f x ≠ 0} := hf (measurableSet_singleton (0 : ℝ)).compl
  have h3 : (gumbelMeasure α).real {x | f x ≠ 0} = 0 := by
    rw [← integral_indicator_one hN, integral_gumbel hα (measurable_one.indicator hN)]
    refine integral_eq_zero_of_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    have h4 : volume ((fun x => Real.exp (-x)) '' {x | f x ≠ 0}) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun x _ => ?_)
        (ae_iff.1 hae)
      exact (Real.differentiableAt_exp.comp x differentiableAt_id.neg).differentiableWithinAt
    filter_upwards [compl_mem_ae_iff.2 h4] with d hd hpos
    have h5 : -Real.log d ∉ {x | f x ≠ 0} := fun hmem => hd ⟨_, hmem, by
      dsimp only
      rw [neg_neg, Real.exp_log hpos]⟩
    rw [Set.indicator_of_notMem h5, mul_zero]
    rfl
  rw [ae_iff]
  exact (measureReal_eq_zero_iff).1 h3

/-- **The hypotheses of Proposition 7.8 can be satisfied** (p. 108): `X = ℝ`, `v(x) = x`, the Gumbel
distribution with any parameter `α > 0`, and the Luce system with index `e^x`. -/
theorem proposition_7_8_instance {α : ℝ} (hα : 0 < α)
    [IsProbabilityMeasure (gumbelMeasure α)] :
    ∃ C : ChoiceProbabilities ℝ, GeneratedFrom C (fun x => x) (gumbelMeasure α) ∧
      LuceIndex C (fun x => Real.exp x) ∧ Set.range (fun x : ℝ => x) = Set.univ ∧
        TranslationComplete (gumbelMeasure α) ∧ TranslationCompleteAE (gumbelMeasure α) := by
  classical
  exact ⟨_, gumbel_generates (fun x : ℝ => x) hα, luceSystem_index _ _, Set.range_id,
    gumbel_translationComplete hα, gumbel_translationCompleteAE hα⟩

/-- **McFadden's characterisation** (Propositions 7.7 and 7.8 together): let `v(X) = ℝ` and let the
system conform to Luce's model with index `e^v`. A translation complete distribution generates the
system from `v` iff it is a Gumbel distribution. -/
theorem proposition_7_8_iff {X : Type*} {C : ChoiceProbabilities X} {v : X → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hL : LuceIndex C fun x => Real.exp (v x))
    (hv : Set.range v = Set.univ) :
    (GeneratedFrom C v μ ∧ TranslationComplete μ) ↔ ∃ α > 0, μ = gumbelMeasure α := by
  classical
  constructor
  · rintro ⟨h, hT⟩
    obtain ⟨α, hα, hx⟩ := proposition_7_8 h hL hv hT
    exact ⟨α, hα, eq_gumbel_of_cdf hα hx⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨fun A x hx => ?_, gumbel_translationComplete hα⟩
    rw [hL.2 A x hx, ← gumbel_generates v hα A x hx, (luceSystem_index _ _).2 A x hx]

end CE.StochasticChoice
