/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.DistributionExamples
import KrishnaFoundations.HazardRates
import KrishnaFoundations.StochasticOrders

/-!
# Virtual valuations

Krishna, *Auction Theory*, §5.2.1-§5.2.3 (pp. 67-68, 71-72).

* `virtualValue D x = x - (1 - F(x)) / f(x)`, (5.10); `Regular`: `ψ` is strictly increasing on
  `(0, ω)`; `regular_of_hazardRate`: a nondecreasing hazard rate is sufficient.
* `integral_primitive_law`: the interchange of integrals on p. 67, for `ω ≤ ∞`.
* `equation_5_11`: `E[ψ(X)] = 0` when the mean of `X` is finite;
  `equation_5_11_printed_false`: without a finite mean it can fail.
* `exists_virtualValue_eq_zero`, `reservePrice`: `ψ` has a zero `r* = ψ⁻¹(0)` in `(0, ω)`, unique
  when the problem is regular.
* `claim_5_marginal_revenue`: `ψ(p)` is the marginal revenue at the price `p`;
  `virtualValue_le_of_hazardRate`: the disadvantaged buyer has the higher virtual valuation.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-! ### Definition and regularity -/

/-- **(5.10)** (Krishna, p. 68): the virtual valuation `ψ(x) = x - (1 - F(x)) / f(x)`. It is used on
`(0, ω]` only; at `0` the density of `ValueDist` is unrestricted. -/
noncomputable def virtualValue (D : ValueDist) (x : ℝ) : ℝ := x - (1 - D.F x) / D.f x

/-- **p. 68** (Krishna): the design problem is regular if the virtual valuation is increasing. As
on p. 71, increasing means strictly increasing. -/
def Regular (D : ValueDist) : Prop := StrictMonoOn (virtualValue D) (openSupport D.ω)

/-- The positive possible values, `(0, ω]`, or `(0, ∞)` if `ω = ∞`. -/
def posSupport (ω : EReal) : Set ℝ := {x : ℝ | 0 < x ∧ (x : EReal) ≤ ω}

theorem mem_posSupport_iff {ω : EReal} {x : ℝ} :
    x ∈ posSupport ω ↔ x ∈ closedSupport ω ∧ 0 < x :=
  ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem openSupport_subset_posSupport (ω : EReal) : openSupport ω ⊆ posSupport ω :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

/-- **p. 68** (Krishna): `ψ(x) = x - 1 / λ(x)`, where `λ` is the hazard rate. -/
theorem virtualValue_eq_hazardRate (D : ValueDist) (x : ℝ) :
    virtualValue D x = x - 1 / D.hazardRate x := by
  rw [virtualValue, ValueDist.hazardRate, one_div_div]

theorem virtualValue_lt (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    virtualValue D x < x :=
  sub_lt_self _ (div_pos (D.one_sub_F_pos hx.2) (D.f_pos_of_mem hx))

/-- At a finite highest value `ω`, `ψ(ω) = ω`. -/
theorem virtualValue_top (D : ValueDist) {x : ℝ} (hx : D.ω ≤ x) : virtualValue D x = x := by
  rw [virtualValue, D.F_eq_one hx]; simp

theorem virtualValue_continuousOn (D : ValueDist) :
    ContinuousOn (virtualValue D) (openSupport D.ω) :=
  continuousOn_id.sub ((continuous_const.sub D.F_continuous).continuousOn.div D.f_continuousOn
    fun _ hx => (D.f_pos_of_mem hx).ne')

/-- The virtual valuation is strictly increasing up to and including `ω`. -/
theorem Regular.strictMonoOn {D : ValueDist} (h : Regular D) :
    StrictMonoOn (virtualValue D) (posSupport D.ω) := by
  intro x hx y hy hxy
  have hxo : x ∈ openSupport D.ω := ⟨hx.1, (EReal.coe_lt_coe_iff.2 hxy).trans_le hy.2⟩
  rcases hy.2.lt_or_eq with h1 | h1
  · exact h hxo ⟨hy.1, h1⟩ hxy
  · rw [virtualValue_top D h1.symm.le]
    exact (virtualValue_lt D hxo).trans hxy

/-- **p. 68** (Krishna): if the hazard rate is increasing, the problem is regular. It is enough that
the hazard rate is nondecreasing. -/
theorem regular_of_hazardRate {D : ValueDist} (h : MonotoneOn D.hazardRate (openSupport D.ω)) :
    Regular D := by
  intro x hx y hy hxy
  rw [virtualValue_eq_hazardRate, virtualValue_eq_hazardRate]
  have := one_div_le_one_div_of_le (D.hazardRate_pos hx) (h hx hy hxy.le)
  linarith

theorem uniformDist_virtualValue {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioc 0 w) :
    virtualValue (ValueDist.uniformDist w hw) x = 2 * x - w := by
  rcases hx.2.eq_or_lt with h | h
  · rw [virtualValue_top _ (by rw [h]; rfl), h]; ring
  · rw [virtualValue, ValueDist.uniformDist_F hw ⟨hx.1.le, hx.2⟩,
      ValueDist.uniformDist_f hw ⟨hx.1, h⟩]
    field_simp
    ring

theorem uniformDist_regular {w : ℝ} (hw : 0 < w) : Regular (ValueDist.uniformDist w hw) := by
  intro x hx y hy hxy
  have h : ∀ z ∈ openSupport (ValueDist.uniformDist w hw).ω, z ∈ Set.Ioc 0 w := fun z hz =>
    ⟨hz.1, by have := hz.2; exact (EReal.coe_lt_coe_iff.1 this).le⟩
  rw [uniformDist_virtualValue hw (h x hx), uniformDist_virtualValue hw (h y hy)]
  linarith

/-! ### The interchange of integrals on p. 67 -/

/-- **p. 67** (Krishna): `E[∫₀^X w(t) dt] = ∫₀^ω (1 - F(t)) w(t) dt = E[w(X) (1 - F(X)) / f(X)]`
for a bounded function `w`, by interchanging the order of integration. The integrals exist when the
mean of `X` is finite; `ω = ∞` is allowed. -/
theorem integral_primitive_law (D : ValueDist) (hD : Integrable (fun x => x) D.law) {w : ℝ → ℝ}
    {B : ℝ} (hw : AEStronglyMeasurable w (volume.restrict (openSupport D.ω)))
    (hB : ∀ t ∈ openSupport D.ω, |w t| ≤ B) :
    Integrable (fun x => ∫ t in (0 : ℝ)..x, w t) D.law ∧
      Integrable (fun x => w x * ((1 - D.F x) / D.f x)) D.law ∧
      ∫ x, (∫ t in (0 : ℝ)..x, w t) ∂D.law = ∫ x, w x * ((1 - D.F x) / D.f x) ∂D.law := by
  have := D.isProbabilityMeasure_law
  set S := openSupport D.ω with hS
  have hSm : MeasurableSet S := measurableSet_openSupport _
  have hB0 : 0 ≤ B := by
    obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    exact (abs_nonneg _).trans (hB c hc)
  let G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p => w p.2
  have hGm : AEStronglyMeasurable G (D.law.prod (volume.restrict S)) :=
    hw.comp_snd.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hsub : ∀ x ∈ S, Set.Ioo 0 x ⊆ S := fun x hx t ht =>
    ⟨ht.1, (EReal.coe_lt_coe_iff.2 ht.2).trans hx.2⟩
  have hsec : ∀ x : ℝ, (fun t => G (x, t)) = (Set.Iio x).indicator w := fun x => by
    funext t
    by_cases h : t < x <;> simp [G, h]
  have hset : ∀ x ∈ S, S ∩ Set.Iio x = Set.Ioo 0 x := fun x hx => by
    ext t
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨hsub x hx h, h.2⟩⟩
  have hwi : ∀ x ∈ S, IntegrableOn w (Set.Ioo 0 x) := fun x hx =>
    Integrable.of_bound (hw.mono_set (hsub x hx)) B
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hB t (hsub x hx ht))
  have hval : ∀ x ∈ S, ∫ t in S, G (x, t) = ∫ t in (0 : ℝ)..x, w t := fun x hx => by
    rw [hsec, setIntegral_indicator measurableSet_Iio, hset x hx,
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  have hGi : Integrable G (D.law.prod (volume.restrict S)) := by
    refine (integrable_prod_iff hGm).2 ⟨?_, ?_⟩
    · filter_upwards [D.ae_mem_openSupport] with x hx
      rw [hsec, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, hset x hx]
      exact hwi x hx
    · refine Integrable.mono' (g := fun x => B * x) (hD.const_mul B)
        hGm.norm.integral_prod_right' ?_
      filter_upwards [D.ae_mem_openSupport] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
      have h1 : ∀ t, ‖G (x, t)‖ = (Set.Iio x).indicator (fun t => |w t|) t := fun t => by
        by_cases h : t < x <;> simp [G, h]
      simp only [h1]
      rw [setIntegral_indicator measurableSet_Iio, hset x hx]
      calc ∫ t in Set.Ioo 0 x, |w t| ≤ ∫ _ in Set.Ioo 0 x, B :=
            setIntegral_mono_on (hwi x hx).abs (by simp) measurableSet_Ioo
              fun t ht => hB t (hsub x hx ht)
        _ = B * x := by simp [hx.1.le, mul_comm]
  have hae : (fun x => ∫ t in S, G (x, t)) =ᵐ[D.law] fun x => ∫ t in (0 : ℝ)..x, w t :=
    D.ae_mem_openSupport.mono hval
  have hin : ∀ t ∈ S, ∫ x, G (x, t) ∂D.law = (w t * ((1 - D.F t) / D.f t)) * D.f t :=
    fun t ht => by
      have h1 : (fun x => G (x, t)) = (Set.Ioi t).indicator fun _ => w t := by
        funext x
        by_cases h : t < x <;> simp [G, h]
      rw [h1, integral_indicator_const _ measurableSet_Ioi, D.law_real_Ioi, smul_eq_mul]
      have := (D.f_pos_of_mem ht).ne'
      field_simp
  have h3 : IntegrableOn (fun t => (w t * ((1 - D.F t) / D.f t)) * D.f t) S :=
    (hGi.integral_prod_right).congr ((ae_restrict_mem hSm).mono hin)
  refine ⟨hGi.integral_prod_left.congr hae, ?_, ?_⟩
  · rw [D.integrable_law_iff]
    refine ((integrable_indicator_iff hSm).2 h3).congr ?_
    filter_upwards [D.f_ae_eq_indicator] with x hx
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h] at hx ⊢
      rw [hx, mul_zero]
  · rw [← integral_congr_ae hae, integral_integral_swap (f := fun x t => G (x, t)) hGi,
      D.integral_law_openSupport]
    exact setIntegral_congr_fun hSm hin

/-! ### (5.11) and the zero of the virtual valuation -/

theorem integrable_virtualValue (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    Integrable (virtualValue D) D.law := by
  have h := (integral_primitive_law D hD (w := fun _ => 1) (B := 1) aestronglyMeasurable_const
    (by simp)).2.1
  simp only [one_mul] at h
  exact hD.sub h

/-- **(5.11)** (Krishna, p. 68): `E[ψ(X)] = 0`, if the mean of `X` is finite. -/
theorem equation_5_11 (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∫ x, virtualValue D x ∂D.law = 0 := by
  obtain ⟨-, h2, h3⟩ := integral_primitive_law D hD (w := fun _ => 1) (B := 1)
    aestronglyMeasurable_const (by simp)
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h2 h3
  simp only [virtualValue]
  rw [integral_sub hD h2, ← h3, sub_self]

/-- The distribution function `F(x) = 1 - 1 / (1 + x)` on `[0, ∞)`. Its mean is infinite. -/
noncomputable def heavyDist : ValueDist :=
  ValueDist.ofCDF ⊤ (by simp) (fun x => 1 - (1 + x)⁻¹) (fun x => ((1 + x) ^ 2)⁻¹)
    (fun x hx => by
      have h1 : (1 + x : ℝ) ≠ 0 := by have := hx.1; positivity
      exact ((((hasDerivAt_id x).const_add 1).inv h1).const_sub 1).congr_deriv (by
        simp only [id_eq]; field_simp))
    (fun x hx => by have := hx.1; positivity)
    (fun x hx => by
      have h1 : (1 + x : ℝ) ≠ 0 := by have := hx.1; positivity
      exact ((continuousAt_const.add continuousAt_id).pow 2 |>.inv₀
        (pow_ne_zero 2 h1)).continuousWithinAt)
    (by
      have h : ContinuousAt (fun x : ℝ => 1 - (1 + x)⁻¹) 0 :=
        continuousAt_const.sub ((continuousAt_const.add continuousAt_id).inv₀ (by simp))
      simpa [ContinuousAt] using h.tendsto.mono_left nhdsWithin_le_nhds)
    (by
      rw [upperEnd_top]
      have h : Filter.Tendsto (fun x : ℝ => (1 + x)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)
      simpa using h.const_sub 1)

/-- **(5.11)** (Krishna, p. 68) fails without a finite mean: for `F(x) = 1 - 1 / (1 + x)` on
`[0, ∞)` the virtual valuation is the constant `-1`. -/
theorem equation_5_11_printed_false :
    ∃ D : ValueDist, Integrable (virtualValue D) D.law ∧ ∫ x, virtualValue D x ∂D.law = -1 := by
  have h : ∀ᵐ x ∂heavyDist.law, virtualValue heavyDist x = -1 := by
    filter_upwards [heavyDist.ae_mem_openSupport] with x hx
    have h1 : heavyDist.F x = 1 - (1 + x)⁻¹ := ValueDist.ofCDF_F _ _ _ _ _ hx
    have h2 : heavyDist.f x = ((1 + x) ^ 2)⁻¹ := ValueDist.ofCDF_f _ _ _ _ _ hx
    have h3 : (1 + x : ℝ) ≠ 0 := by have := hx.1; positivity
    rw [virtualValue, h1, h2]
    field_simp
    ring
  have := heavyDist.isProbabilityMeasure_law
  refine ⟨heavyDist, (integrable_const (-1 : ℝ)).congr (h.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae h]
  simp

/-- The virtual valuation takes the value `0` in the interior of the support. This follows from
(5.11) and continuity, for finite and infinite `ω`. -/
theorem exists_virtualValue_eq_zero (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    ∃ r ∈ openSupport D.ω, virtualValue D r = 0 := by
  have := D.isProbabilityMeasure_law
  by_contra hn
  push Not at hn
  have hi := integrable_virtualValue D hD
  have hpre := (openSupport_convex D.ω).isPreconnected
  have hsign : (∀ x ∈ openSupport D.ω, 0 < virtualValue D x) ∨
      ∀ x ∈ openSupport D.ω, virtualValue D x < 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb0⟩⟩ := hc
    obtain ⟨r, hr, hr0⟩ := hpre.intermediate_value ha hb (virtualValue_continuousOn D) ⟨ha0, hb0⟩
    exact hn r hr hr0
  have hne : ∀ {g : ℝ → ℝ}, Integrable g D.law → (∀ x ∈ openSupport D.ω, 0 < g x) →
      ∫ x, g x ∂D.law ≠ 0 := fun {g} hg hpos h0 => by
    have h1 := (integral_eq_zero_iff_of_nonneg_ae
      (D.ae_mem_openSupport.mono fun x hx => (hpos x hx).le) hg).1 h0
    obtain ⟨x, hx1, hx2⟩ := (h1.and D.ae_mem_openSupport).exists
    exact (hpos x hx2).ne' hx1
  rcases hsign with h | h
  · exact hne hi h (equation_5_11 D hD)
  · refine hne hi.neg (fun x hx => neg_pos.2 (h x hx)) ?_
    exact (integral_neg _).trans (by rw [equation_5_11 D hD, neg_zero])

/-- **pp. 70-71** (Krishna): the reserve price `r* = ψ⁻¹(0)`. -/
noncomputable def reservePrice (D : ValueDist) : ℝ :=
  Classical.epsilon fun r => r ∈ openSupport D.ω ∧ virtualValue D r = 0

theorem reservePrice_spec (D : ValueDist) (hD : Integrable (fun x => x) D.law) :
    reservePrice D ∈ openSupport D.ω ∧ virtualValue D (reservePrice D) = 0 :=
  Classical.epsilon_spec (p := fun r => r ∈ openSupport D.ω ∧ virtualValue D r = 0)
    (exists_virtualValue_eq_zero D hD)

/-- In the regular case `ψ⁻¹(0)` is well defined. -/
theorem reservePrice_unique {D : ValueDist} (hD : Integrable (fun x => x) D.law) (hR : Regular D)
    {r : ℝ} (hr : r ∈ openSupport D.ω) (h0 : virtualValue D r = 0) : r = reservePrice D :=
  hR.injOn hr (reservePrice_spec D hD).1 (h0.trans (reservePrice_spec D hD).2.symm)

/-- In the regular case `ψ(x) ≥ 0` iff `x ≥ r*`. -/
theorem virtualValue_nonneg_iff {D : ValueDist} (hD : Integrable (fun x => x) D.law)
    (hR : Regular D) {x : ℝ} (hx : x ∈ posSupport D.ω) :
    0 ≤ virtualValue D x ↔ reservePrice D ≤ x := by
  have hr := reservePrice_spec D hD
  rw [← hr.2]
  exact hR.strictMonoOn.le_iff_le (openSupport_subset_posSupport _ hr.1) hx

/-- **p. 71** (Krishna): `ψ⁻¹(0)` is the reserve price of (2.12) on p. 23, which is given by
`r* - 1 / λ(r*) = 0`. -/
theorem equation_2_12_iff (D : ValueDist) (r : ℝ) :
    virtualValue D r = 0 ↔ r - 1 / D.hazardRate r = 0 := by
  rw [virtualValue_eq_hazardRate]

/-! ### Virtual valuations as marginal revenues -/

/-- **p. 71** (Krishna): facing one buyer, a seller who sells the quantity (probability) `q` at the
price `F⁻¹(1 - q)` has the revenue `q F⁻¹(1 - q)`. At the quantity `q = 1 - F(p)` that corresponds
to the price `p`, its derivative is the virtual valuation `ψ(p)`. -/
theorem claim_5_marginal_revenue (D : ValueDist) {p : ℝ} (hp : p ∈ openSupport D.ω) :
    D.quantile (1 - (1 - D.F p)) = p ∧
      HasDerivAt (fun q => D.quantile (1 - q) * q) (virtualValue D p) (1 - D.F p) := by
  have h1 : 1 - (1 - D.F p) = D.F p := by ring
  have h2 : D.quantile (1 - (1 - D.F p)) = p := by rw [h1, D.quantile_F hp]
  refine ⟨h2, ?_⟩
  have h3 := D.hasDerivAt_quantile (D.F_mem_Ioo hp)
  rw [← h1] at h3
  have h4 := (h3.comp (1 - D.F p) ((hasDerivAt_id (1 - D.F p)).const_sub 1)).mul
    (hasDerivAt_id (1 - D.F p))
  refine h4.congr_deriv ?_
  simp only [Function.comp, id_eq, h2, virtualValue]
  ring

/-- **p. 72** (Krishna): if `λ₁ ≤ λ₂`, then `F₁` stochastically dominates `F₂`, so that buyer `2` is
disadvantaged, and for the same value buyer `2` has the higher virtual valuation. -/
theorem claim_5_disadvantaged {D₁ D₂ : ValueDist} (hω : D₁.ω = D₂.ω)
    (h : D₁.HazardRateDominates D₂) :
    D₁.FirstOrderDominates D₂ ∧
      ∀ x ∈ openSupport D₁.ω, virtualValue D₁ x ≤ virtualValue D₂ x := by
  refine ⟨h.firstOrderDominates hω, fun x hx => ?_⟩
  rw [virtualValue_eq_hazardRate, virtualValue_eq_hazardRate]
  have := one_div_le_one_div_of_le (D₁.hazardRate_pos hx) (h x hx)
  linarith

end Krishna.MechanismDesign
