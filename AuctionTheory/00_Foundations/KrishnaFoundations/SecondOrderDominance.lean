/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.StochasticOrders
import KrishnaFoundations.MeanPreservingSpreads

/-!
# Mean-preserving spreads and second-order stochastic dominance

Krishna, *Auction Theory*, Appendix B, pp. 278-279: a mean-preserving spread has the same mean and
a lower expectation of every concave function; second-order stochastic dominance is equivalent
to the existence of a mean-preserving spread, and to the condition `∫₀ˣ G ≥ ∫₀ˣ F` with equality
at `ω`. The book states the last two equivalences without proof. They hold for `ω = ∞` too, for
distributions with a finite mean.

A concave `U` on `[0, ω]` is bounded above by an affine function, so with finite means its
expectation is a number or `-∞`. The definition of dominance is read in that sense: whenever
`E[U(Y)]` is finite, so is `E[U(X)]`, and `E[U(X)] ≥ E[U(Y)]`.
-/

namespace Krishna.Foundations

open MeasureTheory ProbabilityTheory Filter Topology

namespace ValueDist

/-- **p. 278** (Krishna). `G` is a mean-preserving spread of `F`: `Y = X + Z`, where the law of
`Z` given `X = x` has mean zero for every `x`. `E.IsSpreadOf D` says that `E` is a spread of
`D`. -/
def IsSpreadOf (E D : ValueDist) : Prop :=
  MWG.ChoiceUnderUncertainty.IsMeanPreservingSpread D.law E.law

/-- **p. 279** (Krishna). `F` second-order stochastically dominates `G`: `E[U(X)] ≥ E[U(Y)]` for
every concave `U` on `[0, ω]` (trivially so if `E[U(Y)] = -∞`). -/
def SecondOrderDominates (D E : ValueDist) : Prop :=
  ∀ U : ℝ → ℝ, ConcaveOn ℝ (closedSupport D.ω) U → Integrable U E.law →
    Integrable U D.law ∧ ∫ x, U x ∂E.law ≤ ∫ x, U x ∂D.law

theorem SecondOrderDominates.refl (D : ValueDist) : D.SecondOrderDominates D :=
  fun _ _ hi => ⟨hi, le_rfl⟩

theorem SecondOrderDominates.trans {D E G : ValueDist} (hω : D.ω = E.ω)
    (h1 : D.SecondOrderDominates E) (h2 : E.SecondOrderDominates G) :
    D.SecondOrderDominates G := fun U hU hi => by
  obtain ⟨i2, l2⟩ := h2 U (hω ▸ hU) hi
  obtain ⟨i1, l1⟩ := h1 U hU i2
  exact ⟨i1, l2.trans l1⟩

/-- **p. 278** (Krishna). A mean-preserving spread has the same mean: `E[X] = E[Y]`. -/
theorem IsSpreadOf.mean_eq {D E : ValueDist} (h : E.IsSpreadOf D)
    (iD : Integrable (fun x => x) D.law) (iE : Integrable (fun x => x) E.law) :
    D.mean = E.mean := by
  have := D.isProbabilityMeasure_law
  obtain ⟨κ, hκ, hz, hE⟩ := h
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have i1 : Integrable (fun p : ℝ × ℝ => p.1) (D.law ⊗ₘ κ) := by
    have h1 := iD
    rw [← Measure.fst_compProd D.law κ, Measure.fst] at h1
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp h1
  have i2 : Integrable (fun p : ℝ × ℝ => p.1 + p.2) (D.law ⊗ₘ κ) := by
    rw [hE] at iE
    exact (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mp iE
  have e : E.mean = ∫ p, (p.1 + p.2) ∂(D.law ⊗ₘ κ) := by
    rw [mean, hE]
    exact integral_map hm.aemeasurable aestronglyMeasurable_id
  rw [e, Measure.integral_compProd i2, mean]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_add (integrable_const x) (hz x).1, (hz x).2]
  simp

/-- A concave function on the support is measurable for the distribution. -/
theorem concave_aestronglyMeasurable (D : ValueDist) {U : ℝ → ℝ}
    (hU : ConcaveOn ℝ (closedSupport D.ω) U) : AEStronglyMeasurable U D.law := by
  have h1 := (hU.subset (openSupport_subset_closedSupport _)
    (openSupport_convex _)).continuousOn (isOpen_openSupport _)
  have h2 := h1.aestronglyMeasurable (μ := D.law) (measurableSet_openSupport _)
  rwa [Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport] at h2

/-- At every interior point a concave function on the support has a supergradient. -/
theorem exists_supergradient {ω : EReal} {U : ℝ → ℝ} (hU : ConcaveOn ℝ (closedSupport ω) U)
    {x : ℝ} (hx : x ∈ openSupport ω) :
    ∃ s : ℝ, ∀ y ∈ closedSupport ω, U y ≤ U x + s * (y - x) := by
  obtain ⟨b, hxb, hb⟩ := exists_real_between hx.2
  exact spread_supergradient hU (a := 0) (b := b)
    ⟨le_rfl, (EReal.coe_lt_coe_iff.mpr hx.1).le.trans hx.2.le⟩
    ⟨(hx.1.trans hxb).le, hb.le⟩ hx.1 hxb

/-- **p. 278** (Krishna). If `G` is a mean-preserving spread of `F`, then
`E[U(Y)] = E[E[U(X + Z) | X]] ≤ E[U(E[X + Z | X])] = E[U(X)]` for every concave `U`: `F`
second-order stochastically dominates `G`. -/
theorem IsSpreadOf.secondOrderDominates {D E : ValueDist} (hω : D.ω = E.ω)
    (h : E.IsSpreadOf D) (iD : Integrable (fun x => x) D.law) : D.SecondOrderDominates E := by
  intro U hU hi
  have := D.isProbabilityMeasure_law
  obtain ⟨κ, hκ, hz, hE⟩ := h
  have hm : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  have hUE : AEStronglyMeasurable U E.law := E.concave_aestronglyMeasurable (hω ▸ hU)
  have hS := E.ae_mem_openSupport
  rw [← hω] at hS
  rw [hE] at hi hUE hS ⊢
  have i2 : Integrable (fun p : ℝ × ℝ => U (p.1 + p.2)) (D.law ⊗ₘ κ) :=
    (integrable_map_measure hUE hm.aemeasurable).mp hi
  have hS2 : ∀ᵐ x ∂D.law, ∀ᵐ z ∂(κ x), x + z ∈ openSupport D.ω :=
    Measure.ae_ae_of_ae_compProd (ae_of_ae_map hm.aemeasurable hS)
  have i3 : ∀ᵐ x ∂D.law, Integrable (fun z => U (x + z)) (κ x) :=
    ((Measure.integrable_compProd_iff i2.aestronglyMeasurable).mp i2).1
  have i4 : Integrable (fun x => ∫ z, U (x + z) ∂(κ x)) D.law := by
    have h1 := i2
    rw [Measure.compProd] at h1
    exact h1.integral_compProd
  -- Jensen's inequality for almost every `x`
  have hJ : ∀ᵐ x ∂D.law, ∫ z, U (x + z) ∂(κ x) ≤ U x := by
    filter_upwards [D.ae_mem_openSupport, hS2, i3] with x hx h1 h2
    obtain ⟨s, hs⟩ := exists_supergradient hU hx
    have h3 : ∫ z, U (x + z) ∂(κ x) ≤ ∫ z, (U x + s * z) ∂(κ x) := by
      refine integral_mono_ae h2 ((integrable_const _).add ((hz x).1.const_mul s)) ?_
      filter_upwards [h1] with z hz'
      have h4 := hs _ (openSupport_subset_closedSupport _ hz')
      simpa using h4
    rw [integral_add (integrable_const _) ((hz x).1.const_mul s), integral_const_mul,
      (hz x).2] at h3
    simpa using h3
  -- `U(X)` lies between two integrable functions
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  obtain ⟨s, hs⟩ := exists_supergradient hU hc
  have i5 : Integrable (fun x => U c + s * (x - c)) D.law :=
    (integrable_const _).add ((iD.sub (integrable_const c)).const_mul s)
  have i6 : Integrable U D.law := by
    refine Integrable.mono' (i4.abs.add i5.abs) (D.concave_aestronglyMeasurable hU) ?_
    filter_upwards [hJ, D.ae_mem_openSupport] with x h1 h2
    have h3 := hs x (openSupport_subset_closedSupport _ h2)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (∫ z, U (x + z) ∂(κ x)), abs_nonneg (U c + s * (x - c))]
    · linarith [le_abs_self (U c + s * (x - c)), abs_nonneg (∫ z, U (x + z) ∂(κ x))]
  refine ⟨i6, ?_⟩
  rw [integral_map hm.aemeasurable hUE, Measure.integral_compProd i2]
  exact integral_mono_ae i4 i6 hJ

/-! ## The integral condition -/

/-- `E[min(X, x)] = x - ∫₀ˣ F(t) dt` for `x ≥ 0`. -/
theorem integral_min (D : ValueDist) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t, min t x ∂D.law = x - ∫ t in (0 : ℝ)..x, D.F t := by
  have := D.isProbabilityMeasure_law
  have hi : Integrable (fun t => min t x) D.law := by
    refine D.integrable_of_bounded (by fun_prop) (C := x) fun t ht => ?_
    rw [abs_of_nonneg (le_min ht.1.le hx)]
    exact min_le_right _ _
  have h1 : ∫ t in Set.Iio x, min t x ∂D.law = ∫ t in (0 : ℝ)..x, t * D.f t := by
    rw [← D.setIntegral_law_Iio (fun t => t) hx]
    exact setIntegral_congr_fun measurableSet_Iio fun t ht => min_eq_left (Set.mem_Iio.mp ht).le
  have h2 : ∫ t in Set.Ici x, min t x ∂D.law = x * (1 - D.F x) := by
    rw [setIntegral_congr_fun (g := fun _ => x) measurableSet_Ici
      fun t ht => min_eq_right (Set.mem_Ici.mp ht), setIntegral_const, law_real_Ici, smul_eq_mul,
      mul_comm]
  rw [← integral_add_compl measurableSet_Iio hi, Set.compl_Iio, h1, h2, D.integral_id_mul_f hx]
  ring

/-- **p. 279** (Krishna). The condition `∫₀ˣ G(y) dy ≥ ∫₀ˣ F(y) dy` for all `x` in `[0, ω]`. -/
def IntegralCondition (D E : ValueDist) : Prop :=
  ∀ x ∈ closedSupport D.ω, ∫ t in (0 : ℝ)..x, D.F t ≤ ∫ t in (0 : ℝ)..x, E.F t

/-- The integral condition on `[0, ω]` extends to all `x ≥ 0`. -/
theorem IntegralCondition.all {D E : ValueDist} (hω : D.ω = E.ω) (h : D.IntegralCondition E)
    {x : ℝ} (hx : 0 ≤ x) : ∫ t in (0 : ℝ)..x, D.F t ≤ ∫ t in (0 : ℝ)..x, E.F t := by
  rcases le_or_gt (x : EReal) D.ω with h1 | h1
  · exact h x ⟨hx, h1⟩
  have hw : ((D.ω.toReal : ℝ) : EReal) = D.ω :=
    EReal.coe_toReal (ne_top_of_lt h1) (ne_bot_of_gt D.ω_pos)
  set w := D.ω.toReal
  have hw0 : 0 ≤ w := EReal.toReal_nonneg D.ω_pos.le
  have hwx : w ≤ x := by rw [← hw] at h1; exact (EReal.coe_lt_coe_iff.mp h1).le
  have h2 := h w ⟨hw0, hw.le⟩
  have key : ∫ t in w..x, D.F t = ∫ t in w..x, E.F t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hwx] at ht
    have h3 : D.ω ≤ t := by rw [← hw]; exact EReal.coe_le_coe_iff.mpr ht.1
    rw [D.F_eq_one h3, E.F_eq_one (hω ▸ h3)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (D.F_continuous.intervalIntegrable 0 w) (D.F_continuous.intervalIntegrable w x),
    ← intervalIntegral.integral_add_adjacent_intervals
      (E.F_continuous.intervalIntegrable 0 w) (E.F_continuous.intervalIntegrable w x), key]
  linarith

/-- `x - ∫₀ˣ F(t) dt → E[X]` as `x → ω`. -/
theorem tendsto_integral_min (D : ValueDist) (iD : Integrable (fun x => x) D.law) :
    Tendsto (fun x => x - ∫ t in (0 : ℝ)..x, D.F t) (upperEnd D.ω) (𝓝 D.mean) := by
  have := D.isProbabilityMeasure_law
  have := upperEnd_isCountablyGenerated D.ω
  have h0 := eventually_upperEnd (ω := D.ω) (x := 0) (by simpa using D.ω_pos)
  have h1 : Tendsto (fun x => ∫ t, min t x ∂D.law) (upperEnd D.ω) (𝓝 D.mean) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => t)
      (Eventually.of_forall fun x => by fun_prop) ?_ iD ?_
    · filter_upwards [h0] with x hx
      filter_upwards [D.ae_mem_openSupport] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht.1.le hx.1.le)]
      exact min_le_left _ _
    · filter_upwards [D.ae_mem_openSupport] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_upperEnd ht.2] with x hx
      exact (min_eq_left hx.1.le).symm
  refine h1.congr' ?_
  filter_upwards [h0] with x hx using D.integral_min hx.1.le

/-- The gap `∫₀ˣ G - ∫₀ˣ F` tends to `E[X] - E[Y]` as `x → ω`: "equality at `ω`" in the integral
condition is equality of the means. -/
theorem tendsto_integral_gap {D E : ValueDist} (hω : D.ω = E.ω)
    (iD : Integrable (fun x => x) D.law) (iE : Integrable (fun x => x) E.law) :
    Tendsto (fun x => (∫ t in (0 : ℝ)..x, E.F t) - ∫ t in (0 : ℝ)..x, D.F t) (upperEnd D.ω)
      (𝓝 (D.mean - E.mean)) := by
  have h1 := E.tendsto_integral_min iE
  rw [← hω] at h1
  exact ((D.tendsto_integral_min iD).sub h1).congr fun x => by ring

/-- With a finite `ω`, equality of the means is `∫₀^ω F = ∫₀^ω G`. -/
theorem mean_eq_iff_of_finite {D E : ValueDist} {w : ℝ} (hD : D.ω = w) (hE : E.ω = w) :
    D.mean = E.mean ↔ ∫ t in (0 : ℝ)..w, D.F t = ∫ t in (0 : ℝ)..w, E.F t := by
  have key (G : ValueDist) (hG : G.ω = w) : G.mean = w - ∫ t in (0 : ℝ)..w, G.F t := by
    have h0 : 0 ≤ w := by have := G.ω_pos.le; rw [hG] at this; exact_mod_cast this
    rw [← G.integral_min h0, mean]
    refine integral_congr_ae ?_
    filter_upwards [G.ae_mem_openSupport] with t ht
    have h1 : t ≤ w := by have := ht.2.le; rw [hG] at this; exact_mod_cast this
    exact (min_eq_left h1).symm
  rw [key D hD, key E hE, sub_right_inj]

/-- Second-order dominance implies equality of the means (take `U(x) = x` and `U(x) = -x`). -/
theorem SecondOrderDominates.mean_eq {D E : ValueDist} (h : D.SecondOrderDominates E)
    (iE : Integrable (fun x => x) E.law) : D.mean = E.mean := by
  have hc := closedSupport_convex D.ω
  have h1 := (h (fun x => x) (concaveOn_id hc) iE).2
  have h2 := (h (fun x => -x) (convexOn_id hc).neg iE.neg).2
  rw [integral_neg, integral_neg] at h2
  exact le_antisymm (neg_le_neg_iff.mp h2) h1

/-- Second-order dominance implies the integral condition (take `U(t) = min(t, x)`). -/
theorem SecondOrderDominates.integralCondition {D E : ValueDist}
    (h : D.SecondOrderDominates E) : D.IntegralCondition E := by
  intro x hx
  have := E.isProbabilityMeasure_law
  have hU : ConcaveOn ℝ (closedSupport D.ω) fun t => min t x :=
    (concaveOn_id (closedSupport_convex D.ω)).inf (concaveOn_const x (closedSupport_convex D.ω))
  have hi : Integrable (fun t => min t x) E.law := by
    refine E.integrable_of_bounded (by fun_prop) (C := x) fun t ht => ?_
    rw [abs_of_nonneg (le_min ht.1.le hx.1)]
    exact min_le_right _ _
  have h1 := (h _ hU hi).2
  rw [D.integral_min hx.1, E.integral_min hx.1] at h1
  linarith

/-- With equal finite means, the integral condition provides a mean-preserving spread. -/
theorem IntegralCondition.isSpreadOf {D E : ValueDist} (hω : D.ω = E.ω)
    (h : D.IntegralCondition E) (iD : Integrable (fun x => x) D.law)
    (iE : Integrable (fun x => x) E.law) (hmean : D.mean = E.mean) : E.IsSpreadOf D := by
  have := D.isProbabilityMeasure_law
  have := E.isProbabilityMeasure_law
  refine meanPreservingSpread_of_min (D.ae_mem_openSupport.mono fun t ht => ht.1)
    (E.ae_mem_openSupport.mono fun t ht => ht.1) iD iE hmean fun x hx => ?_
  rw [D.integral_min hx, E.integral_min hx]
  linarith [h.all hω hx]

/-- **p. 279** (Krishna; stated there without proof). For distributions with the same finite
mean, `F` second-order stochastically dominates `G` if and only if `G` is a mean-preserving
spread of `F`. The upper end `ω` may be infinite. -/
theorem secondOrderDominates_iff_isSpreadOf {D E : ValueDist} (hω : D.ω = E.ω)
    (iD : Integrable (fun x => x) D.law) (iE : Integrable (fun x => x) E.law)
    (hmean : D.mean = E.mean) : D.SecondOrderDominates E ↔ E.IsSpreadOf D :=
  ⟨fun h => h.integralCondition.isSpreadOf hω iD iE hmean,
    fun h => h.secondOrderDominates hω iD⟩

/-- **p. 279** (Krishna; stated there without proof). `F` second-order stochastically dominates
`G` if and only if `∫₀ˣ G ≥ ∫₀ˣ F` for all `x` in `[0, ω]`, with equality at `x = ω` (in the
limit `x → ω`, which covers `ω = ∞`). -/
theorem secondOrderDominates_iff_integralCondition {D E : ValueDist} (hω : D.ω = E.ω)
    (iD : Integrable (fun x => x) D.law) (iE : Integrable (fun x => x) E.law) :
    D.SecondOrderDominates E ↔ D.IntegralCondition E ∧
      Tendsto (fun x => (∫ t in (0 : ℝ)..x, E.F t) - ∫ t in (0 : ℝ)..x, D.F t)
        (upperEnd D.ω) (𝓝 0) := by
  have := upperEnd_neBot D.ω_pos
  have hgap := tendsto_integral_gap hω iD iE
  constructor
  · intro h
    rw [h.mean_eq iE, sub_self] at hgap
    exact ⟨h.integralCondition, hgap⟩
  · rintro ⟨h1, h2⟩
    have hmean : D.mean = E.mean := sub_eq_zero.mp (tendsto_nhds_unique hgap h2)
    exact (h1.isSpreadOf hω iD iE hmean).secondOrderDominates hω iD

/-- **p. 279** (Krishna; stated there without proof), for a finite `ω`: second-order dominance
is `∫₀ˣ G ≥ ∫₀ˣ F` for all `x` in `[0, ω]` together with `∫₀^ω G = ∫₀^ω F`. -/
theorem secondOrderDominates_iff_of_finite {D E : ValueDist} {w : ℝ} (hD : D.ω = w)
    (hE : E.ω = w) :
    D.SecondOrderDominates E ↔
      (∀ x ∈ Set.Icc 0 w, ∫ t in (0 : ℝ)..x, D.F t ≤ ∫ t in (0 : ℝ)..x, E.F t) ∧
        ∫ t in (0 : ℝ)..w, D.F t = ∫ t in (0 : ℝ)..w, E.F t := by
  have hω : D.ω = E.ω := hD.trans hE.symm
  have iD := D.integrable_id_of_finite (by rw [hD]; exact EReal.coe_lt_top w)
  have iE := E.integrable_id_of_finite (by rw [hE]; exact EReal.coe_lt_top w)
  rw [← mean_eq_iff_of_finite hD hE, ← closedSupport_coe, ← hD]
  exact ⟨fun h => ⟨h.integralCondition, h.mean_eq iE⟩, fun h =>
    (IntegralCondition.isSpreadOf hω h.1 iD iE h.2).secondOrderDominates hω iD⟩

end ValueDist

end Krishna.Foundations
