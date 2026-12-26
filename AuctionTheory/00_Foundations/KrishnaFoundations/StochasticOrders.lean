/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.HazardRates

/-!
# Stochastic orders

Krishna, *Auction Theory*, Appendix B, pp. 275-278: first-order stochastic dominance, hazard
rate dominance, reverse hazard rate dominance and likelihood ratio dominance, with the
implications of Figure B.2. First-order dominance is shown to raise the expectation of every
nondecreasing function of the value, by writing `Y` as a function of `X` that never exceeds `X`;
the book's integration by parts is proved for differentiable functions.

The book compares distributions with the same support `[0, ω]`. That is the hypothesis
`D.ω = E.ω`, stated where it is used. The pointwise conditions on densities are imposed on the
interior `(0, ω)`: at `ω` the hazard rate is `0/0`, and a density need not be finite at `0`.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

namespace ValueDist

/-! ## First-order stochastic dominance -/

/-- **(B.1)** (Krishna, p. 275). `F` (first-order) stochastically dominates `G` if `F ≤ G`. -/
def FirstOrderDominates (D E : ValueDist) : Prop := ∀ z, D.F z ≤ E.F z

/-- With a common support it is enough to compare `F` and `G` on `[0, ω]`, as in the book. -/
theorem firstOrderDominates_iff {D E : ValueDist} (hω : D.ω = E.ω) :
    D.FirstOrderDominates E ↔ ∀ z ∈ closedSupport D.ω, D.F z ≤ E.F z := by
  refine ⟨fun h z _ => h z, fun h z => ?_⟩
  rcases le_or_gt z 0 with h0 | h0
  · rw [D.F_eq_zero h0, E.F_eq_zero h0]
  rcases le_or_gt D.ω z with h1 | h1
  · rw [D.F_eq_one h1, E.F_eq_one (hω ▸ h1)]
  · exact h z ⟨h0.le, h1.le⟩

theorem firstOrderDominates_of_openSupport {D E : ValueDist} (hω : D.ω = E.ω)
    (h : ∀ z ∈ openSupport D.ω, D.F z ≤ E.F z) : D.FirstOrderDominates E := by
  intro z
  rcases le_or_gt z 0 with h0 | h0
  · rw [D.F_eq_zero h0, E.F_eq_zero h0]
  rcases le_or_gt D.ω z with h1 | h1
  · rw [D.F_eq_one h1, E.F_eq_one (hω ▸ h1)]
  · exact h z ⟨h0, h1⟩

/-- Footnote 1 (Krishna, p. 275): the order is reflexive. -/
theorem FirstOrderDominates.refl (D : ValueDist) : D.FirstOrderDominates D := fun _ => le_rfl

/-- Footnote 1 (Krishna, p. 275): the order is transitive. -/
theorem FirstOrderDominates.trans {D E G : ValueDist} (h1 : D.FirstOrderDominates E)
    (h2 : E.FirstOrderDominates G) : D.FirstOrderDominates G := fun z => (h1 z).trans (h2 z)

/-- The dominated distribution cannot reach beyond the support of the dominating one. -/
theorem FirstOrderDominates.openSupport_subset {D E : ValueDist} (h : D.FirstOrderDominates E) :
    openSupport E.ω ⊆ openSupport D.ω := by
  intro x hx
  refine ⟨hx.1, not_le.mp fun hn => ?_⟩
  have h1 := h x
  rw [D.F_eq_one hn] at h1
  exact absurd (E.F_lt_one hx.2) (not_lt.mpr h1)

/-- The coupling behind first-order dominance: `Y = G⁻¹(F(X))` has distribution `G` and never
exceeds `X`. -/
theorem FirstOrderDominates.coupling {D E : ValueDist} (h : D.FirstOrderDominates E) :
    AEMeasurable (fun x => E.quantile (D.F x)) D.law ∧
      D.law.map (fun x => E.quantile (D.F x)) = E.law ∧
      ∀ x ∈ openSupport D.ω, E.quantile (D.F x) ∈ openSupport E.ω ∧
        E.quantile (D.F x) ≤ x := by
  obtain ⟨h1, h2⟩ := E.map_quantile
  rw [← D.map_F_law] at h1 h2
  refine ⟨h2.comp_aemeasurable D.F_continuous.measurable.aemeasurable, ?_, fun x hx => ?_⟩
  · rw [← h1, AEMeasurable.map_map_of_aemeasurable h2 D.F_continuous.measurable.aemeasurable]
    rfl
  · have hp := D.F_mem_Ioo hx
    refine ⟨E.quantile_mem hp, ?_⟩
    by_contra hn
    have h3 := E.F_strictMonoOn_of_lt hx.1.le (E.quantile_mem hp) (not_le.mp hn)
    rw [E.F_quantile hp] at h3
    exact absurd (h x) (not_le.mpr h3)

/-- **p. 275** (Krishna). If `X` stochastically dominates `Y` and `γ` is nondecreasing on
`[0, ω]`, then `E[γ(X)] ≥ E[γ(Y)]`. No differentiability is needed; if `E[γ(X)]` is finite, so
is `E[γ(Y)]` (`γ` is bounded below by `γ(0)`, so otherwise `E[γ(X)] = ∞`). -/
theorem FirstOrderDominates.integral_mono {D E : ValueDist} (h : D.FirstOrderDominates E)
    {γ : ℝ → ℝ} (hγ : MonotoneOn γ (closedSupport D.ω)) (hi : Integrable γ D.law) :
    Integrable γ E.law ∧ ∫ x, γ x ∂E.law ≤ ∫ x, γ x ∂D.law := by
  obtain ⟨hm, hmap, hle⟩ := h.coupling
  have := D.isProbabilityMeasure_law
  have hsub := h.openSupport_subset
  have hγE : AEStronglyMeasurable γ E.law := by
    have h1 := aemeasurable_restrict_of_monotoneOn (μ := volume)
      (measurableSet_openSupport E.ω)
      (hγ.mono (hsub.trans (openSupport_subset_closedSupport _)))
    have h2 : E.law ≪ volume.restrict (openSupport E.ω) := by
      rw [← Measure.restrict_eq_self_of_ae_mem E.ae_mem_openSupport]
      exact E.law_absolutelyContinuous.restrict _
    exact h1.aestronglyMeasurable.mono_ac h2
  have h0 : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  rw [← hmap] at hγE ⊢
  have hb : ∀ᵐ x ∂D.law, γ 0 ≤ γ (E.quantile (D.F x)) ∧ γ (E.quantile (D.F x)) ≤ γ x := by
    filter_upwards [D.ae_mem_openSupport] with x hx
    obtain ⟨h1, h2⟩ := hle x hx
    have h3 := openSupport_subset_closedSupport _ (hsub h1)
    exact ⟨hγ h0 h3 h3.1, hγ h3 (openSupport_subset_closedSupport _ hx) h2⟩
  have hi2 : Integrable (fun x => γ (E.quantile (D.F x))) D.law := by
    refine Integrable.mono' ((integrable_const |γ 0|).add hi.abs) (hγE.comp_aemeasurable hm) ?_
    filter_upwards [hb] with x hx
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (γ 0), abs_nonneg (γ x), hx.1]
    · linarith [le_abs_self (γ x), abs_nonneg (γ 0), hx.2]
  refine ⟨(integrable_map_measure hγE hm).mpr hi2, ?_⟩
  rw [integral_map hm hγE]
  exact integral_mono_ae hi2 hi (hb.mono fun x hx => hx.2)

/-- **p. 275** (Krishna). First-order dominance raises the mean: `E[X] ≥ E[Y]`. -/
theorem FirstOrderDominates.mean_le {D E : ValueDist} (h : D.FirstOrderDominates E)
    (hi : Integrable (fun x => x) D.law) : E.mean ≤ D.mean :=
  (h.integral_mono (fun _ _ _ _ hab => hab) hi).2

/-- The converse: if every bounded nondecreasing function has a higher expectation under `F`,
then `F` stochastically dominates `G`. -/
theorem firstOrderDominates_of_integral {D E : ValueDist}
    (h : ∀ γ : ℝ → ℝ, Monotone γ → (∃ C, ∀ x, |γ x| ≤ C) →
      ∫ x, γ x ∂E.law ≤ ∫ x, γ x ∂D.law) : D.FirstOrderDominates E := by
  intro z
  have hm : Monotone ((Set.Ioi z).indicator (1 : ℝ → ℝ)) := by
    intro x y hxy
    by_cases hx : z < x
    · have hy : z < y := hx.trans_le hxy
      simp [Set.indicator, hx, hy]
    · by_cases hy : z < y <;> simp [Set.indicator, hx, hy]
  have h1 := h _ hm ⟨1, fun x => by by_cases hx : z < x <;> simp [Set.indicator, hx]⟩
  rw [integral_indicator_one measurableSet_Ioi, integral_indicator_one measurableSet_Ioi,
    law_real_Ioi, law_real_Ioi] at h1
  linarith

/-- The tail formula `E[γ(X)] = γ(0) + ∫₀^ω γ'(z) (1 - F(z)) dz` for a nondecreasing `γ` that is
continuous on `[0, ω]` and differentiable on `(0, ω)`. -/
theorem integral_eq_tail (D : ValueDist) {γ γ' : ℝ → ℝ}
    (hc : ContinuousOn γ (closedSupport D.ω))
    (hd : ∀ x ∈ openSupport D.ω, HasDerivAt γ (γ' x) x)
    (hnn : ∀ x ∈ openSupport D.ω, 0 ≤ γ' x) (hi : Integrable γ D.law) :
    IntegrableOn (fun z => γ' z * (1 - D.F z)) (openSupport D.ω) ∧
      ∫ x, γ x ∂D.law = γ 0 + ∫ z in openSupport D.ω, γ' z * (1 - D.F z) := by
  have := D.isProbabilityMeasure_law
  set S := openSupport D.ω with hS
  have hSm : MeasurableSet S := measurableSet_openSupport _
  set g : ℝ → ℝ := S.indicator γ' with hg
  have h0 : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  -- the derivative is integrable up to every point of the support
  have hint : ∀ x ∈ closedSupport D.ω, IntervalIntegrable γ' volume 0 x := fun x hx =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg
        (hc.mono ((ordConnected_closedSupport D.ω).out h0 hx))
        (fun t ht => hd t ⟨ht.1, (EReal.coe_lt_coe_iff.mpr ht.2).trans_le hx.2⟩)
        fun t ht => hnn t ⟨ht.1, (EReal.coe_lt_coe_iff.mpr ht.2).trans_le hx.2⟩)
  have hgi : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t ht => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    by_cases htω : (t : EReal) ≤ D.ω
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (hint t ⟨ht.le, htω⟩)).indicator hSm
    · have hlt := not_le.mp htω
      have hw : ((D.ω.toReal : ℝ) : EReal) = D.ω :=
        EReal.coe_toReal (ne_top_of_lt hlt) (ne_bot_of_gt D.ω_pos)
      have hw0 : 0 ≤ D.ω.toReal := EReal.toReal_nonneg D.ω_pos.le
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw0).mp
        (hint D.ω.toReal ⟨hw0, hw.le⟩)
      rw [hg, IntegrableOn, integrable_indicator_iff hSm, IntegrableOn,
        Measure.restrict_restrict hSm]
      refine h1.mono_set fun x hx => ⟨hx.1.1, ?_⟩
      exact EReal.coe_le_coe_iff.mp (hw.symm ▸ hx.1.2.le)
  have hprim : ∀ x ∈ S, ∫ t in (0 : ℝ)..x, g t = γ x - γ 0 := fun x hx => by
    have hx' := openSupport_subset_closedSupport _ hx
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
      (hc.mono ((ordConnected_closedSupport D.ω).out h0 hx'))
      (fun t ht => hd t ⟨ht.1, (EReal.coe_lt_coe_iff.mpr ht.2).trans hx.2⟩) (hint x hx')]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le hx.1.le] at ht
    exact Set.indicator_of_mem (mem_openSupport_of_mem_Ioc hx.2 ht) _
  have hlay := lintegral_comp_eq_lintegral_meas_lt_mul D.law (f := fun x => x) (g := g)
    (D.ae_mem_openSupport.mono fun x hx => hx.1.le) aemeasurable_id hgi
    (ae_of_all _ (Set.indicator_nonneg hnn))
  have hL : ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..x, g t) ∂D.law =
      ∫⁻ x, ENNReal.ofReal (γ x - γ 0) ∂D.law :=
    lintegral_congr_ae (D.ae_mem_openSupport.mono fun x hx => by
      simp only; rw [hprim x hx])
  have hR : ∫⁻ t in Set.Ioi 0, D.law {a : ℝ | t < a} * ENNReal.ofReal (g t) =
      ∫⁻ t in S, ENNReal.ofReal (γ' t * (1 - D.F t)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hSm]
    congr 1; ext t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_Ioi.mpr ht.1), hg,
        Set.indicator_of_mem ht, mul_comm (γ' t),
        ENNReal.ofReal_mul (sub_nonneg.mpr (D.F_le_one t)), ← D.law_Ioi]
      rfl
    · rw [Set.indicator_of_notMem ht]
      refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
      rw [hg, Set.indicator_of_notMem ht, ENNReal.ofReal_zero, mul_zero]
  rw [hL, hR] at hlay
  have hsubi : Integrable (fun x => γ x - γ 0) D.law := hi.sub (integrable_const _)
  have hmono : ∀ x ∈ S, 0 ≤ γ x - γ 0 := fun x hx => by
    rw [← hprim x hx]
    exact intervalIntegral.integral_nonneg hx.1.le fun t _ => Set.indicator_nonneg hnn t
  have hnnL : 0 ≤ᵐ[D.law] fun x => γ x - γ 0 := D.ae_mem_openSupport.mono hmono
  have hnnR : 0 ≤ᵐ[volume.restrict S] fun t => γ' t * (1 - D.F t) :=
    (ae_restrict_mem hSm).mono fun t ht =>
      mul_nonneg (hnn t ht) (sub_nonneg.mpr (D.F_le_one t))
  have hmeas : AEStronglyMeasurable (fun t => γ' t * (1 - D.F t)) (volume.restrict S) := by
    have h1 : AEMeasurable γ' (volume.restrict S) :=
      (measurable_deriv γ).aemeasurable.congr
        ((ae_restrict_mem hSm).mono fun t ht => (hd t ht).deriv)
    exact (h1.mul
      (measurable_const.sub D.F_continuous.measurable).aemeasurable).aestronglyMeasurable
  have hfin : ∫⁻ t in S, ENNReal.ofReal (γ' t * (1 - D.F t)) ≠ ⊤ := by
    rw [← hlay, ← ofReal_integral_eq_lintegral_ofReal hsubi hnnL]
    exact ENNReal.ofReal_ne_top
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas hnnR).mp hfin, ?_⟩
  have h1 : ∫ x, (γ x - γ 0) ∂D.law = ∫ z in S, γ' z * (1 - D.F z) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnnL hsubi.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hnnR hmeas, hlay]
  rw [← h1, integral_sub hi (integrable_const _)]
  simp

/-- **p. 275** (Krishna), the integration by parts:
`E[γ(X)] - E[γ(Y)] = -∫₀^ω γ'(z) (F(z) - G(z)) dz` for a nondecreasing differentiable `γ` with
finite expectations. -/
theorem integral_sub_integral_eq {D E : ValueDist} (hω : D.ω = E.ω) {γ γ' : ℝ → ℝ}
    (hc : ContinuousOn γ (closedSupport D.ω))
    (hd : ∀ x ∈ openSupport D.ω, HasDerivAt γ (γ' x) x)
    (hnn : ∀ x ∈ openSupport D.ω, 0 ≤ γ' x)
    (hD : Integrable γ D.law) (hE : Integrable γ E.law) :
    ∫ x, γ x ∂D.law - ∫ x, γ x ∂E.law =
      -∫ z in openSupport D.ω, γ' z * (D.F z - E.F z) := by
  obtain ⟨h1, h2⟩ := D.integral_eq_tail hc hd hnn hD
  obtain ⟨h3, h4⟩ := E.integral_eq_tail (γ' := γ') (hω ▸ hc) (hω ▸ hd) (hω ▸ hnn) hE
  rw [← hω] at h3 h4
  rw [h2, h4, add_sub_add_left_eq_sub, ← integral_sub h1 h3, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  ring

/-! ## Hazard rate dominance -/

/-- **p. 276** (Krishna). `F` dominates `G` in terms of the hazard rate: `λ_F ≤ λ_G`. -/
def HazardRateDominates (D E : ValueDist) : Prop :=
  ∀ z ∈ openSupport D.ω, D.hazardRate z ≤ E.hazardRate z

theorem HazardRateDominates.refl (D : ValueDist) : D.HazardRateDominates D := fun _ _ => le_rfl

theorem HazardRateDominates.trans {D E G : ValueDist} (hω : D.ω = E.ω)
    (h1 : D.HazardRateDominates E) (h2 : E.HazardRateDominates G) : D.HazardRateDominates G :=
  fun z hz => (h1 z hz).trans (h2 z (hω ▸ hz))

/-- **p. 276** (Krishna). Hazard rate dominance implies first-order stochastic dominance. -/
theorem HazardRateDominates.firstOrderDominates {D E : ValueDist} (hω : D.ω = E.ω)
    (h : D.HazardRateDominates E) : D.FirstOrderDominates E := by
  refine firstOrderDominates_of_openSupport hω fun x hx => ?_
  have hx' : (x : EReal) < E.ω := hω ▸ hx.2
  rw [D.equation_A_3 hx.1.le hx.2, E.equation_A_3 hx.1.le hx']
  refine sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) 1
  refine intervalIntegral.integral_mono_on_of_le_Ioo hx.1.le
    (D.integral_hazardRate hx.1.le hx.2).1 (E.integral_hazardRate hx.1.le hx').1 fun t ht => ?_
  exact h t (mem_openSupport_of_mem_Ioc hx.2 (Set.Ioo_subset_Ioc_self ht))

/-! ## Reverse hazard rate dominance -/

/-- **p. 276** (Krishna). `F` dominates `G` in terms of the reverse hazard rate: `σ_F ≥ σ_G`. -/
def ReverseHazardRateDominates (D E : ValueDist) : Prop :=
  ∀ z ∈ openSupport D.ω, E.reverseHazardRate z ≤ D.reverseHazardRate z

theorem ReverseHazardRateDominates.refl (D : ValueDist) : D.ReverseHazardRateDominates D :=
  fun _ _ => le_rfl

theorem ReverseHazardRateDominates.trans {D E G : ValueDist} (hω : D.ω = E.ω)
    (h1 : D.ReverseHazardRateDominates E) (h2 : E.ReverseHazardRateDominates G) :
    D.ReverseHazardRateDominates G :=
  fun z hz => (h2 z (hω ▸ hz)).trans (h1 z hz)

/-- **p. 276** (Krishna). Reverse hazard rate dominance implies first-order stochastic
dominance. -/
theorem ReverseHazardRateDominates.firstOrderDominates {D E : ValueDist} (hω : D.ω = E.ω)
    (h : D.ReverseHazardRateDominates E) : D.FirstOrderDominates E := by
  refine firstOrderDominates_of_openSupport hω fun x hx => ?_
  have hx' : x ∈ openSupport E.ω := hω ▸ hx
  rw [D.equation_A_5 hx, E.equation_A_5 hx']
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hE := (E.integral_reverseHazardRate hx').1
  rw [← hω] at hE ⊢
  exact setIntegral_mono_on hE (D.integral_reverseHazardRate hx).1
    (measurableSet_tailSupport _ _) fun t ht => h t (tailSupport_subset hx.1.le ht)

/-! ## Likelihood ratio dominance -/

/-- **(B.2)** (Krishna, p. 276). `F` dominates `G` in terms of the likelihood ratio:
`f(x)/g(x) ≤ f(y)/g(y)` for all `x < y`. -/
def LikelihoodRatioDominates (D E : ValueDist) : Prop :=
  ∀ x ∈ openSupport D.ω, ∀ y ∈ openSupport D.ω, x < y → D.f x / E.f x ≤ D.f y / E.f y

theorem LikelihoodRatioDominates.refl (D : ValueDist) : D.LikelihoodRatioDominates D :=
  fun x hx y hy _ => by
    rw [div_self (D.f_pos_of_mem hx).ne', div_self (D.f_pos_of_mem hy).ne']

/-- **p. 276** (Krishna). (B.2) says that the ratio `f/g` is nondecreasing. -/
theorem likelihoodRatioDominates_iff_monotoneOn {D E : ValueDist} :
    D.LikelihoodRatioDominates E ↔
      MonotoneOn (fun x => D.f x / E.f x) (openSupport D.ω) := by
  refine ⟨fun h x hx y hy hxy => ?_, fun h x hx y hy hxy => h hx hy hxy.le⟩
  rcases hxy.eq_or_lt with h1 | h1
  · rw [h1]
  · exact h x hx y hy h1

/-- (B.2) without fractions: `f(x) g(y) ≤ f(y) g(x)` for `x < y`. -/
theorem likelihoodRatioDominates_iff_mul {D E : ValueDist} (hω : D.ω = E.ω) :
    D.LikelihoodRatioDominates E ↔
      ∀ x ∈ openSupport D.ω, ∀ y ∈ openSupport D.ω, x < y →
        D.f x * E.f y ≤ D.f y * E.f x := by
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => imp_congr_right fun _ => ?_
  exact div_le_div_iff₀ (E.f_pos_of_mem (hω ▸ hx)) (E.f_pos_of_mem (hω ▸ hy))

/-- **p. 277** (Krishna). Equivalent form of (B.2): `f(y)/f(x) ≥ g(y)/g(x)` for `x < y`. -/
theorem likelihoodRatioDominates_iff_up {D E : ValueDist} (hω : D.ω = E.ω) :
    D.LikelihoodRatioDominates E ↔
      ∀ x ∈ openSupport D.ω, ∀ y ∈ openSupport D.ω, x < y →
        E.f y / E.f x ≤ D.f y / D.f x := by
  rw [likelihoodRatioDominates_iff_mul hω]
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => imp_congr_right fun _ => ?_
  rw [div_le_div_iff₀ (E.f_pos_of_mem (hω ▸ hx)) (D.f_pos_of_mem hx), mul_comm (E.f y)]

/-- **p. 277** (Krishna). Equivalent form of (B.2): `f(x)/f(y) ≤ g(x)/g(y)` for `x < y`. -/
theorem likelihoodRatioDominates_iff_down {D E : ValueDist} (hω : D.ω = E.ω) :
    D.LikelihoodRatioDominates E ↔
      ∀ x ∈ openSupport D.ω, ∀ y ∈ openSupport D.ω, x < y →
        D.f x / D.f y ≤ E.f x / E.f y := by
  rw [likelihoodRatioDominates_iff_mul hω]
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => imp_congr_right fun _ => ?_
  rw [div_le_div_iff₀ (D.f_pos_of_mem hy) (E.f_pos_of_mem (hω ▸ hy)), mul_comm (E.f x)]

theorem LikelihoodRatioDominates.trans {D E G : ValueDist} (hω : D.ω = E.ω)
    (h1 : D.LikelihoodRatioDominates E) (h2 : E.LikelihoodRatioDominates G) :
    D.LikelihoodRatioDominates G := by
  intro x hx y hy hxy
  have hxE := E.f_pos_of_mem (hω ▸ hx)
  have hyE := E.f_pos_of_mem (hω ▸ hy)
  have a := h1 x hx y hy hxy
  have b := h2 x (hω ▸ hx) y (hω ▸ hy) hxy
  have e (z : ℝ) (hz : 0 < E.f z) : D.f z / G.f z = D.f z / E.f z * (E.f z / G.f z) := by
    field_simp
  rw [e x hxE, e y hyE]
  exact mul_le_mul a b (div_nonneg hxE.le (G.f_nonneg x)) (div_nonneg (D.f_nonneg y) hyE.le)

/-- Almost every point off the interior has zero density. -/
theorem ae_mem_or_f_eq_zero (D : ValueDist) : ∀ᵐ t, t ∈ openSupport D.ω ∨ D.f t = 0 := by
  filter_upwards [D.f_ae_eq_indicator] with t ht
  by_cases h : t ∈ openSupport D.ω
  · exact Or.inl h
  · right; rw [ht, Set.indicator_of_notMem h]

/-- **p. 277** (Krishna). Under likelihood ratio dominance
`(1 - F(x))/f(x) ≥ (1 - G(x))/g(x)`. -/
theorem LikelihoodRatioDominates.one_sub_div {D E : ValueDist} (hω : D.ω = E.ω)
    (h : D.LikelihoodRatioDominates E) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    (1 - E.F x) / E.f x ≤ (1 - D.F x) / D.f x := by
  rw [div_le_div_iff₀ (E.f_pos_of_mem (hω ▸ hx)) (D.f_pos_of_mem hx), ← E.integral_f_Ioi,
    ← D.integral_f_Ioi, ← integral_mul_const, ← integral_mul_const]
  refine integral_mono_ae (E.f_int.integrableOn.mul_const _) (D.f_int.integrableOn.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae E.ae_mem_or_f_eq_zero]
    with t ht hE
  rcases hE with hE | hE
  · have := (likelihoodRatioDominates_iff_mul hω).mp h x hx t (hω ▸ hE) ht
    linarith
  · simp only [hE, zero_mul]
    exact mul_nonneg (D.f_nonneg t) (E.f_nonneg x)

/-- **p. 277** (Krishna). Likelihood ratio dominance implies hazard rate dominance. -/
theorem LikelihoodRatioDominates.hazardRateDominates {D E : ValueDist} (hω : D.ω = E.ω)
    (h : D.LikelihoodRatioDominates E) : D.HazardRateDominates E := by
  intro x hx
  have h1 := h.one_sub_div hω hx
  have h2 : 0 < (1 - E.F x) / E.f x :=
    div_pos (E.one_sub_F_pos (hω ▸ hx.2)) (E.f_pos_of_mem (hω ▸ hx))
  have h3 := inv_anti₀ h2 h1
  rwa [inv_div, inv_div] at h3

/-- **p. 278** (Krishna). Under likelihood ratio dominance `F(y)/f(y) ≤ G(y)/g(y)`. -/
theorem LikelihoodRatioDominates.F_div {D E : ValueDist} (hω : D.ω = E.ω)
    (h : D.LikelihoodRatioDominates E) {y : ℝ} (hy : y ∈ openSupport D.ω) :
    D.F y / D.f y ≤ E.F y / E.f y := by
  rw [div_le_div_iff₀ (D.f_pos_of_mem hy) (E.f_pos_of_mem (hω ▸ hy)), D.F_eq_integral,
    E.F_eq_integral, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hy.1.le
    (D.f_int.intervalIntegrable.mul_const _) (E.f_int.intervalIntegrable.mul_const _)
    fun t ht => ?_
  have := (likelihoodRatioDominates_iff_mul hω).mp h t
    (mem_openSupport_of_mem_Ioc hy.2 (Set.Ioo_subset_Ioc_self ht)) y hy ht.2
  linarith

/-- **p. 278** (Krishna). Likelihood ratio dominance implies reverse hazard rate dominance. -/
theorem LikelihoodRatioDominates.reverseHazardRateDominates {D E : ValueDist}
    (hω : D.ω = E.ω) (h : D.LikelihoodRatioDominates E) : D.ReverseHazardRateDominates E := by
  intro y hy
  have h1 := h.F_div hω hy
  have h2 : 0 < D.F y / D.f y := div_pos (D.F_pos hy.1) (D.f_pos_of_mem hy)
  have h3 := inv_anti₀ h2 h1
  rwa [inv_div, inv_div] at h3

/-- **Figure B.2** (Krishna, p. 278). All the implications among the four orders. -/
theorem figure_B_2 {D E : ValueDist} (hω : D.ω = E.ω) :
    (D.LikelihoodRatioDominates E → D.HazardRateDominates E) ∧
      (D.LikelihoodRatioDominates E → D.ReverseHazardRateDominates E) ∧
      (D.HazardRateDominates E → D.FirstOrderDominates E) ∧
      (D.ReverseHazardRateDominates E → D.FirstOrderDominates E) :=
  ⟨fun h => h.hazardRateDominates hω, fun h => h.reverseHazardRateDominates hω,
    fun h => h.firstOrderDominates hω, fun h => h.firstOrderDominates hω⟩

/-- **p. 276 and Figure B.1** (Krishna). Under likelihood ratio dominance the densities cross at
most once: there is a point `c` of the interior with `f ≤ g` before `c` and `f ≥ g` after. -/
theorem LikelihoodRatioDominates.single_crossing {D E : ValueDist} (hω : D.ω = E.ω)
    (h : D.LikelihoodRatioDominates E) :
    ∃ c ∈ openSupport D.ω, (∀ x ∈ openSupport D.ω, x < c → D.f x ≤ E.f x) ∧
      ∀ x ∈ openSupport D.ω, c < x → E.f x ≤ D.f x := by
  have hmul := (likelihoodRatioDominates_iff_mul hω).mp h
  have hup : ∀ x ∈ openSupport D.ω, ∀ y ∈ openSupport D.ω, x < y → E.f x ≤ D.f x →
      E.f y ≤ D.f y := fun x hx y hy hxy h1 => by
    have h2 := hmul x hx y hy hxy
    have h3 := E.f_pos_of_mem (hω ▸ hx)
    have h4 := E.f_nonneg y
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left h1 h4).trans (by linarith)) h3
  -- some point has `f ≥ g`, since both densities integrate to one
  obtain ⟨b, hb, hfb⟩ : ∃ b ∈ openSupport D.ω, E.f b ≤ D.f b := by
    by_contra hn
    push Not at hn
    have h1 : 0 < ∫ x in openSupport D.ω, (E.f x - D.f x) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem (measurableSet_openSupport _)).mono fun x hx =>
          (sub_pos.mpr (hn x hx)).le) (E.f_int.sub D.f_int).integrableOn]
      refine lt_of_lt_of_le ((isOpen_openSupport D.ω).measure_pos volume
        (openSupport_nonempty D.ω_pos)) (measure_mono fun x hx => ⟨?_, hx⟩)
      exact (sub_pos.mpr (hn x hx)).ne'
    rw [integral_sub E.f_int.integrableOn D.f_int.integrableOn] at h1
    have h2 := D.integral_law_openSupport fun _ => 1
    have h3 := E.integral_law_openSupport fun _ => 1
    have := D.isProbabilityMeasure_law
    have := E.isProbabilityMeasure_law
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h2 h3
    rw [← hω] at h3
    rw [← h2, ← h3, sub_self] at h1
    exact lt_irrefl _ h1
  by_cases hall : ∀ x ∈ openSupport D.ω, E.f x ≤ D.f x
  · -- then `f = g` before every point; use a point below which nothing is strict
    refine ⟨b, hb, fun x hx hxb => ?_, fun x hx _ => hall x hx⟩
    by_contra hn
    push Not at hn
    -- `f - g ≥ 0` with zero integral and continuous, so it vanishes
    have h1 : 0 < ∫ t in openSupport D.ω, (D.f t - E.f t) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem (measurableSet_openSupport _)).mono fun x hx =>
          sub_nonneg.mpr (hall x hx)) (D.f_int.sub E.f_int).integrableOn]
      have hcont : ContinuousOn (fun t => D.f t - E.f t) (openSupport D.ω) :=
        D.f_continuousOn.sub (hω ▸ E.f_continuousOn)
      have ho := hcont.isOpen_inter_preimage (isOpen_openSupport D.ω) (isOpen_Ioi (a := 0))
      refine lt_of_lt_of_le (ho.measure_pos volume ⟨x, hx, sub_pos.mpr hn⟩)
        (measure_mono fun t ht => Set.mem_inter (Set.mem_Ioi.mp ht.2).ne' ht.1)
    rw [integral_sub D.f_int.integrableOn E.f_int.integrableOn] at h1
    have h2 := D.integral_law_openSupport fun _ => 1
    have h3 := E.integral_law_openSupport fun _ => 1
    have := D.isProbabilityMeasure_law
    have := E.isProbabilityMeasure_law
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h2 h3
    rw [← hω] at h3
    rw [← h2, ← h3, sub_self] at h1
    exact lt_irrefl _ h1
  · push Not at hall
    obtain ⟨a, ha, hfa⟩ := hall
    set A := {x | x ∈ openSupport D.ω ∧ D.f x < E.f x} with hA
    have hAb : ∀ x ∈ A, x ≤ b := fun x hx => by
      by_contra hn
      exact absurd (hup b hb x hx.1 (not_le.mp hn) hfb) (not_le.mpr hx.2)
    have hbdd : BddAbove A := ⟨b, hAb⟩
    have hac : a ≤ sSup A := le_csSup hbdd ⟨ha, hfa⟩
    have hcb : sSup A ≤ b := csSup_le ⟨a, ha, hfa⟩ hAb
    refine ⟨sSup A, (ordConnected_openSupport D.ω).out ha hb ⟨hac, hcb⟩, fun x hx hxc => ?_,
      fun x hx hcx => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup (⟨a, ha, hfa⟩ : A.Nonempty) hxc
      by_contra hn
      exact absurd (hup x hx y hy.1 hxy (not_le.mp hn).le) (not_le.mpr hy.2)
    · by_contra hn
      exact absurd (le_csSup hbdd ⟨hx, not_le.mp hn⟩) (not_le.mpr hcx)

end ValueDist

end Krishna.Foundations
