/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.DistributionExamples
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hazard rates and reverse hazard rates

Krishna, *Auction Theory*, Appendix A, pp. 270-272: the hazard rate `f / (1 - F)`, (A.3) and
(A.4), the fact that every function satisfying (A.4) is the hazard rate of a distribution,
`E[X] = E[1 / λ(X)]`, the exponential case, and the reverse hazard rate `f / F` with (A.5) and
(A.6) in both directions.

The remark on p. 271 that `λ(x) → ∞` as `x → ω` is false: the exponential distribution has a
constant hazard rate, and there is a distribution on `[0, 1]` with a continuous density whose
hazard rate returns to `1` arbitrarily close to `1`. What is true is (A.4), so that for finite
`ω` the hazard rate is unbounded near `ω`; it tends to infinity if the density stays away
from zero there.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

/-- The part `(x, ω)` of the support above `x`. -/
def tailSupport (ω : EReal) (x : ℝ) : Set ℝ := {t : ℝ | x < t ∧ (t : EReal) < ω}

theorem measurableSet_tailSupport (ω : EReal) (x : ℝ) : MeasurableSet (tailSupport ω x) :=
  (isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)).measurableSet

theorem tailSupport_subset {ω : EReal} {x : ℝ} (hx : 0 ≤ x) :
    tailSupport ω x ⊆ openSupport ω := fun _ ht => ⟨hx.trans_lt ht.1, ht.2⟩

theorem Ioc_subset_tailSupport {ω : EReal} {x y : ℝ} (hy : (y : EReal) < ω) :
    Set.Ioc x y ⊆ tailSupport ω x :=
  fun _ ht => ⟨ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hy⟩

theorem mem_openSupport_of_mem_Ioc {ω : EReal} {x t : ℝ} (hx : (x : EReal) < ω)
    (ht : t ∈ Set.Ioc 0 x) : t ∈ openSupport ω :=
  ⟨ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hx⟩

namespace ValueDist

/-! ## The hazard rate -/

/-- **p. 270** (Krishna). The hazard rate `f(x) / (1 - F(x))`. -/
noncomputable def hazardRate (D : ValueDist) (x : ℝ) : ℝ := D.f x / (1 - D.F x)

theorem hazardRate_nonneg (D : ValueDist) (x : ℝ) : 0 ≤ D.hazardRate x :=
  div_nonneg (D.f_nonneg x) (sub_nonneg.mpr (D.F_le_one x))

theorem hazardRate_pos (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    0 < D.hazardRate x := div_pos (D.f_pos_of_mem hx) (D.one_sub_F_pos hx.2)

theorem hazardRate_continuousOn (D : ValueDist) :
    ContinuousOn D.hazardRate (openSupport D.ω) :=
  D.f_continuousOn.div (continuous_const.sub D.F_continuous).continuousOn
    fun _ hx => (D.one_sub_F_pos hx.2).ne'

/-- **p. 270** (Krishna). The hazard rate as an instantaneous probability:
`Prob[x < X ≤ x + h | X > x] / h → λ(x)` as `h ↓ 0`. -/
theorem hazardRate_eq_limit (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    Tendsto (fun h => (ProbabilityTheory.cond D.law (Set.Ioi x)).real (Set.Ioc x (x + h)) / h)
      (𝓝[>] 0) (𝓝 (D.hazardRate x)) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (D.hasDerivAt_F hx)).mono_left
    (nhdsWithin_mono 0 fun h (hh : 0 < h) => hh.ne')
  refine (h1.div_const (1 - D.F x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hs : Set.Ioi x ∩ Set.Ioc x (x + h) = Set.Ioc x (x + h) :=
    Set.inter_eq_right.mpr fun t ht => ht.1
  rw [Measure.real, ProbabilityTheory.cond_apply measurableSet_Ioi, hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Measure.real, ← Measure.real, law_real_Ioi,
    D.law_real_Ioc (le_add_of_nonneg_right (le_of_lt hh)), smul_eq_mul]
  ring

/-- **p. 271** (Krishna). `-λ(x)` is the derivative of `ln(1 - F(x))`. -/
theorem hasDerivAt_log_one_sub_F (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun x => Real.log (1 - D.F x)) (-D.hazardRate x) x := by
  refine (((D.hasDerivAt_F hx).const_sub 1).log (D.one_sub_F_pos hx.2).ne').congr_deriv ?_
  rw [hazardRate, neg_div]

/-- The integral of the hazard rate over `[0, x]` is finite and equals `-ln(1 - F(x))`. -/
theorem integral_hazardRate (D : ValueDist) {x : ℝ} (h0 : 0 ≤ x) (hx : (x : EReal) < D.ω) :
    IntervalIntegrable D.hazardRate volume 0 x ∧
      ∫ t in (0 : ℝ)..x, D.hazardRate t = -Real.log (1 - D.F x) := by
  have hpos : ∀ t ∈ Set.Icc 0 x, 0 < 1 - D.F t := fun t ht =>
    D.one_sub_F_pos ((EReal.coe_le_coe_iff.mpr ht.2).trans_lt hx)
  have hc : ContinuousOn (fun t => -Real.log (1 - D.F t)) (Set.Icc 0 x) :=
    ((continuous_const.sub D.F_continuous).continuousOn.log fun t ht => (hpos t ht).ne').neg
  have hd : ∀ t ∈ Set.Ioo 0 x, HasDerivAt (fun t => -Real.log (1 - D.F t)) (D.hazardRate t) t :=
    fun t ht => (D.hasDerivAt_log_one_sub_F
      (mem_openSupport_of_mem_Ioc hx (Set.Ioo_subset_Ioc_self ht))).fun_neg.congr_deriv
      (neg_neg _)
  have hi : IntervalIntegrable D.hazardRate volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t _ => D.hazardRate_nonneg t)
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hc hd hi, D.F_zero]
  simp

/-- **(A.3)** (Krishna, p. 271). `F(x) = 1 - exp(-∫₀ˣ λ(t) dt)` for `0 ≤ x < ω`. -/
theorem equation_A_3 (D : ValueDist) {x : ℝ} (h0 : 0 ≤ x) (hx : (x : EReal) < D.ω) :
    D.F x = 1 - Real.exp (-∫ t in (0 : ℝ)..x, D.hazardRate t) := by
  rw [(D.integral_hazardRate h0 hx).2, neg_neg, Real.exp_log (D.one_sub_F_pos hx)]
  ring

/-- **(A.4)** (Krishna, p. 271). The integral of the hazard rate diverges at `ω`. -/
theorem equation_A_4 (D : ValueDist) :
    Tendsto (fun x => ∫ t in (0 : ℝ)..x, D.hazardRate t) (upperEnd D.ω) atTop := by
  have h1 : Tendsto (fun x => 1 - D.F x) (upperEnd D.ω) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using D.F_tendsto_upperEnd.const_sub 1, ?_⟩
    filter_upwards [eventually_upperEnd (x := 0) (by simpa using D.ω_pos)] with x hx
    exact D.one_sub_F_pos hx.2
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)).congr' ?_
  filter_upwards [eventually_upperEnd (x := 0) (by simpa using D.ω_pos)] with x hx
  exact (D.integral_hazardRate hx.1.le hx.2).2.symm

/-- The hazard rate and the upper end of the support determine the distribution. -/
theorem F_eq_of_hazardRate_eq {D E : ValueDist} (hω : D.ω = E.ω)
    (h : ∀ x ∈ openSupport D.ω, D.hazardRate x = E.hazardRate x) : D.F = E.F := by
  ext x
  rcases le_or_gt x 0 with h0 | h0
  · rw [D.F_eq_zero h0, E.F_eq_zero h0]
  rcases le_or_gt D.ω x with h1 | h1
  · rw [D.F_eq_one h1, E.F_eq_one (hω ▸ h1)]
  rw [D.equation_A_3 h0.le h1, E.equation_A_3 h0.le (hω ▸ h1),
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)]
  rw [Set.uIoc_of_le h0.le] at ht
  exact h t (mem_openSupport_of_mem_Ioc h1 ht)

/-- **p. 271** (Krishna). The distribution (A.3) with a given hazard rate `lam`, continuous and
positive on `(0, ω)`, with finite integrals over `[0, x]` and satisfying (A.4). -/
noncomputable def ofHazardRate (ω : EReal) (hω : 0 < ω) (lam : ℝ → ℝ)
    (hc : ContinuousOn lam (openSupport ω)) (hpos : ∀ x ∈ openSupport ω, 0 < lam x)
    (hint : ∀ x ∈ openSupport ω, IntervalIntegrable lam volume 0 x)
    (hdiv : Tendsto (fun x => ∫ t in (0 : ℝ)..x, lam t) (upperEnd ω) atTop) : ValueDist :=
  ofCDF ω hω (fun x => 1 - Real.exp (-∫ t in (0 : ℝ)..x, lam t))
    (fun x => lam x * Real.exp (-∫ t in (0 : ℝ)..x, lam t))
    (fun x hx => by
      have h := intervalIntegral.integral_hasDerivAt_right (hint x hx)
        (hc.stronglyMeasurableAtFilter (isOpen_openSupport ω) x hx)
        (hc.continuousAt ((isOpen_openSupport ω).mem_nhds hx))
      exact (h.fun_neg.exp.const_sub 1).congr_deriv (by ring))
    (fun x hx => mul_pos (hpos x hx) (Real.exp_pos _))
    (hc.mul (fun x hx => by
      have h := intervalIntegral.integral_hasDerivAt_right (hint x hx)
        (hc.stronglyMeasurableAtFilter (isOpen_openSupport ω) x hx)
        (hc.continuousAt ((isOpen_openSupport ω).mem_nhds hx))
      exact h.fun_neg.exp.continuousAt.continuousWithinAt))
    (by
      obtain ⟨c, h0, h1⟩ := openSupport_nonempty hω
      have hcont : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, lam t) (Set.Icc 0 c) := by
        have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := c) (f := lam)
            (μ := volume)
          (by
            rw [Set.uIcc_of_le h0.le, integrableOn_Icc_iff_integrableOn_Ioc]
            exact (hint c ⟨h0, h1⟩).1)
        rwa [Set.uIcc_of_le h0.le] at this
      have h2 := (hcont 0 ⟨le_rfl, h0.le⟩).tendsto
      rw [intervalIntegral.integral_same] at h2
      have h3 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 c] 0 := by
        rw [← nhdsWithin_Ioc_eq_nhdsGT h0]
        exact nhdsWithin_mono _ Set.Ioc_subset_Icc_self
      simpa using ((h2.mono_left h3).neg.rexp).const_sub 1)
    (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).const_sub 1)

/-- **p. 271** (Krishna), the converse of (A.3)-(A.4). Every continuous positive function `lam`
on `(0, ω)` with `∫₀ˣ lam < ∞` for `x < ω` and `∫₀ˣ lam → ∞` as `x → ω` is the hazard rate of a
distribution with support `[0, ω]`, namely the one defined by (A.3). -/
theorem exists_dist_of_hazardRate {ω : EReal} (hω : 0 < ω) {lam : ℝ → ℝ}
    (hc : ContinuousOn lam (openSupport ω)) (hpos : ∀ x ∈ openSupport ω, 0 < lam x)
    (hint : ∀ x ∈ openSupport ω, IntervalIntegrable lam volume 0 x)
    (hdiv : Tendsto (fun x => ∫ t in (0 : ℝ)..x, lam t) (upperEnd ω) atTop) :
    ∃ D : ValueDist, D.ω = ω ∧ ∀ x ∈ openSupport ω, D.hazardRate x = lam x ∧
      D.F x = 1 - Real.exp (-∫ t in (0 : ℝ)..x, lam t) := by
  refine ⟨ofHazardRate ω hω lam hc hpos hint hdiv, rfl, fun x hx => ?_⟩
  have hF : (ofHazardRate ω hω lam hc hpos hint hdiv).F x =
      1 - Real.exp (-∫ t in (0 : ℝ)..x, lam t) := by
    unfold ofHazardRate; exact ofCDF_F _ _ _ _ _ hx
  have hf : (ofHazardRate ω hω lam hc hpos hint hdiv).f x =
      lam x * Real.exp (-∫ t in (0 : ℝ)..x, lam t) := by
    unfold ofHazardRate; exact ofCDF_f _ _ _ _ _ hx
  refine ⟨?_, hF⟩
  rw [hazardRate, hF, hf, sub_sub_cancel, mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one]

/-! ## Arbitrary nonnegative hazard rates -/

/-- Fundamental theorem of calculus for `exp(-L)`, `L(t) = C + ∫ₐᵗ l ≥ 0`, with `l` only
integrable. -/
theorem integral_mul_exp_neg {l : ℝ → ℝ} {a b C : ℝ} (hl : IntervalIntegrable l volume a b)
    (hL : ∀ t ∈ Set.uIcc a b, 0 ≤ C + ∫ s in a..t, l s) :
    IntervalIntegrable (fun t => l t * Real.exp (-(C + ∫ s in a..t, l s))) volume a b ∧
      ∫ t in a..b, l t * Real.exp (-(C + ∫ s in a..t, l s)) =
        Real.exp (-C) - Real.exp (-(C + ∫ s in a..b, l s)) := by
  set L : ℝ → ℝ := fun t => C + ∫ s in a..t, l s with hLdef
  have hac : AbsolutelyContinuousOnInterval L a b :=
    (LipschitzWith.const' (K := 0) C).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hl.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  have hlip : LipschitzOnWith 1 (fun y : ℝ => Real.exp (-y)) (Set.Ici 0) := by
    refine (convex_Ici 0).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun y => -Real.exp (-y)) (fun y _ => ?_) fun y hy => ?_
    · exact ((hasDerivAt_id y).fun_neg.exp.congr_deriv (by simp)).hasDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnnorm, norm_neg, Real.norm_eq_abs, Real.abs_exp]
      simpa using hy
  have hexp := hlip.comp_absolutelyContinuousOnInterval (g := L) (fun t ht => hL t ht) hac
  have hder : ∀ᵐ t, t ∈ Set.uIoc a b →
      deriv ((fun y : ℝ => Real.exp (-y)) ∘ L) t = -(l t * Real.exp (-L t)) := by
    filter_upwards [hl.ae_hasDerivAt_integral] with t ht hmem
    have h := (ht (Set.uIoc_subset_uIcc hmem) a (by simp)).const_add C
    exact (h.fun_neg.exp.congr_deriv (by simp only [hLdef]; ring)).deriv
  have h1 := hexp.integral_deriv_eq_sub
  have h2 := hexp.intervalIntegrable_deriv
  rw [intervalIntegral.integral_congr_ae hder, intervalIntegral.integral_neg] at h1
  refine ⟨?_, ?_⟩
  · have h3 := (h2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hder)).neg
    exact h3.congr fun t _ => by simp [hLdef]
  · have h4 : L a = C := by simp [hLdef]
    simp only [Function.comp, h4] at h1
    linarith

/-- **p. 271** (Krishna), the converse of (A.3)-(A.4) for an arbitrary nonnegative function
`lam` on `(0, ω)`, neither continuous nor positive. The function `f = lam exp(-∫ lam)` is a
probability density on `(0, ω)` whose distribution function `F` is given by (A.3), and
`f = lam (1 - F)`. Such an `F` need not be strictly increasing. -/
theorem density_of_nonneg_hazardRate {ω : EReal} (hω : 0 < ω) {lam : ℝ → ℝ}
    (hnn : ∀ x ∈ openSupport ω, 0 ≤ lam x)
    (hint : ∀ x ∈ openSupport ω, IntervalIntegrable lam volume 0 x)
    (hdiv : Tendsto (fun x => ∫ t in (0 : ℝ)..x, lam t) (upperEnd ω) atTop) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ openSupport ω → f x = 0) ∧ Integrable f ∧
      ∫ x, f x = 1 ∧ ∀ x ∈ openSupport ω,
        ∫ t in Set.Iic x, f t = 1 - Real.exp (-∫ t in (0 : ℝ)..x, lam t) ∧
        f x / (1 - ∫ t in Set.Iic x, f t) = lam x := by
  set L : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, lam t with hL
  set g : ℝ → ℝ := fun x => lam x * Real.exp (-L x) with hg
  have hLnn : ∀ x ∈ openSupport ω, ∀ t ∈ Set.uIcc 0 x, 0 ≤ L t := fun x hx t ht => by
    rw [Set.uIcc_of_le hx.1.le] at ht
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with s hs h0
    exact hnn s (mem_openSupport_of_mem_Ioc hx.2
      ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), hs.2.trans ht.2⟩)
  have key : ∀ x ∈ openSupport ω, IntervalIntegrable g volume 0 x ∧
      ∫ t in (0 : ℝ)..x, g t = 1 - Real.exp (-L x) := fun x hx => by
    have h := integral_mul_exp_neg (C := 0) (hint x hx)
      fun t ht => by rw [zero_add]; exact hLnn x hx t ht
    simpa only [zero_add, neg_zero, Real.exp_zero] using h
  obtain ⟨b, hb, hbω⟩ := exists_seq_upperEnd hω (x := 0) (by simpa using hω)
  have hcov : AECover (volume.restrict (openSupport ω)) atTop fun n => Set.Ioc 0 (b n) :=
    aecover_openSupport tendsto_const_nhds hbω
  have hval (n : ℕ) : ∫ t in Set.Ioc 0 (b n), g t ∂(volume.restrict (openSupport ω)) =
      1 - Real.exp (-L (b n)) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
      (fun t ht => mem_openSupport_of_mem_Ioc (hb n).2 ht),
      ← intervalIntegral.integral_of_le (hb n).1.le, (key _ (hb n)).2]
  have hnn' : ∀ᵐ x ∂(volume.restrict (openSupport ω)), 0 ≤ g x :=
    (ae_restrict_mem (measurableSet_openSupport ω)).mono fun x hx =>
      mul_nonneg (hnn x hx) (Real.exp_pos _).le
  have hlim : Tendsto (fun n => ∫ t in Set.Ioc 0 (b n), g t
      ∂(volume.restrict (openSupport ω))) atTop (𝓝 1) := by
    simp_rw [hval]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hdiv.comp hbω)).const_sub 1
  have hii (n : ℕ) : IntegrableOn g (Set.Ioc 0 (b n)) (volume.restrict (openSupport ω)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hb n).1.le).mp (key _ (hb n)).1).mono_measure
      Measure.restrict_le_self
  have hIic : ∀ x ∈ openSupport ω,
      ∫ t in Set.Iic x, (openSupport ω).indicator g t = 1 - Real.exp (-L x) := fun x hx => by
    rw [setIntegral_indicator (measurableSet_openSupport ω), ← (key x hx).2,
      intervalIntegral.integral_of_le hx.1.le]
    congr 2
    ext t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, mem_openSupport_of_mem_Ioc hx.2 h⟩⟩
  refine ⟨(openSupport ω).indicator g, Set.indicator_nonneg fun x hx =>
      mul_nonneg (hnn x hx) (Real.exp_pos _).le, fun x hx => Set.indicator_of_notMem hx _,
    (integrable_indicator_iff (measurableSet_openSupport ω)).mpr
      (hcov.integrable_of_integral_tendsto_of_nonneg_ae 1 hii hnn' hlim), ?_,
    fun x hx => ⟨hIic x hx, ?_⟩⟩
  · rw [integral_indicator (measurableSet_openSupport ω)]
    exact hcov.integral_eq_of_tendsto_of_nonneg_ae 1 hnn' hii hlim
  · rw [hIic x hx, Set.indicator_of_mem hx, sub_sub_cancel, hg]
    exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

/-! ## The behaviour of the hazard rate near `ω` -/

/-- Corrected form of the remark on p. 271 of Krishna: if the upper end `ω` is finite, the hazard
rate takes arbitrarily large values arbitrarily close to `ω`. -/
theorem hazardRate_unbounded (D : ValueDist) (hfin : D.ω < ⊤) (M : ℝ) :
    ∃ᶠ x in upperEnd D.ω, M < D.hazardRate x := by
  intro hn
  obtain ⟨w, hw⟩ : ∃ w : ℝ, D.ω = w := by
    have h0 := D.ω_pos
    exact ⟨D.ω.toReal, (EReal.coe_toReal hfin.ne (ne_bot_of_gt h0)).symm⟩
  have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
  rw [hw, upperEnd_coe] at hn
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hw0).mp hn
  set c := max a 0 with hc
  have hcw : c < w := max_lt ha hw0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcω : (c : EReal) < D.ω := by rw [hw]; exact_mod_cast hcw
  have hdiv := D.equation_A_4
  rw [hw, upperEnd_coe] at hdiv
  have hb := (hdiv.eventually_gt_atTop
    ((∫ t in (0 : ℝ)..c, D.hazardRate t) + |M| * (w - c))).and (Ioo_mem_nhdsLT hcw)
  obtain ⟨x, h1, h2⟩ := hb.exists
  have hxω : (x : EReal) < D.ω := by rw [hw]; exact_mod_cast h2.2
  have ic := (D.integral_hazardRate hc0 hcω).1
  have ix := (D.integral_hazardRate (hc0.trans h2.1.le) hxω).1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals ic (ic.symm.trans ix)
  have hle : ∫ t in c..x, D.hazardRate t ≤ ∫ _ in c..x, |M| := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo h2.1.le (ic.symm.trans ix)
      intervalIntegrable_const fun t ht => ?_
    have h3 : t ∈ Set.Ioo a w := ⟨(le_max_left a 0).trans_lt ht.1, ht.2.trans h2.2⟩
    exact (not_lt.mp (hsub h3)).trans (le_abs_self M)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  nlinarith [abs_nonneg M, h2.2]

/-- Corrected form of the remark on p. 271 of Krishna: if the density is bounded away from zero
near `ω`, the hazard rate tends to infinity. -/
theorem hazardRate_tendsto_atTop (D : ValueDist) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in upperEnd D.ω, c ≤ D.f x) :
    Tendsto D.hazardRate (upperEnd D.ω) atTop := by
  have hev := eventually_upperEnd (ω := D.ω) (x := 0) (by simpa using D.ω_pos)
  have h1 : Tendsto (fun x => 1 - D.F x) (upperEnd D.ω) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using D.F_tendsto_upperEnd.const_sub 1, ?_⟩
    filter_upwards [hev] with x hx using D.one_sub_F_pos hx.2
  refine tendsto_atTop_mono' _ ?_ ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hc)
  filter_upwards [h, hev] with x hx h2
  rw [hazardRate, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hx (inv_nonneg.mpr (D.one_sub_F_pos h2.2).le)

/-- **p. 271** (Krishna). The exponential distribution has a constant hazard rate. -/
theorem expDist_hazardRate {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (expDist r hr).hazardRate x = r := by
  rw [hazardRate, expDist_f hr hx, expDist_F hr hx.le, sub_sub_cancel]
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

/-- **p. 271** (Krishna). The printed remark "as `x → ω`, `λ(x) → ∞`" is false: the exponential
distribution, which the same page discusses, has a constant hazard rate. -/
theorem hazardRate_tendsto_printed_false :
    ¬ ∀ D : ValueDist, Tendsto D.hazardRate (upperEnd D.ω) atTop := by
  intro h
  have h1 := h (expDist 1 one_pos)
  rw [expDist_ω, upperEnd_top] at h1
  obtain ⟨x, h2, h3⟩ := ((h1.eventually_gt_atTop 1).and (eventually_gt_atTop 0)).exists
  rw [expDist_hazardRate one_pos h3] at h2
  exact lt_irrefl _ h2

/-! ## The expectation of the reciprocal of the hazard rate -/

/-- **p. 271** (Krishna). `E[X] = E[1/λ(X)]` as an identity in `[0, ∞]`. -/
theorem lintegral_inv_hazardRate (D : ValueDist) :
    ∫⁻ x, ENNReal.ofReal (1 / D.hazardRate x) ∂D.law = ∫⁻ x, ENNReal.ofReal x ∂D.law := by
  rw [D.lintegral_id_eq_tail, D.lintegral_law]
  · refine setLIntegral_congr_fun (measurableSet_openSupport _) fun x hx => ?_
    rw [← ENNReal.ofReal_mul (D.f_nonneg x), hazardRate, one_div_div,
      mul_div_cancel₀ _ (D.f_pos_of_mem hx).ne']
  · exact ((D.f_aemeasurable.div (measurable_const.sub
      D.F_continuous.measurable).aemeasurable).const_div 1).ennreal_ofReal

/-- **p. 271** (Krishna). `E[X] = E[1/λ(X)]`. If the mean is infinite both sides are `0` by
convention, and `lintegral_inv_hazardRate` is the identity in `[0, ∞]`. -/
theorem mean_eq_integral_inv_hazardRate (D : ValueDist) :
    D.mean = ∫ x, 1 / D.hazardRate x ∂D.law := by
  have hm : AEStronglyMeasurable (fun x => 1 / D.hazardRate x) D.law :=
    ((D.f_aemeasurable.div (measurable_const.sub
      D.F_continuous.measurable).aemeasurable).const_div 1).aestronglyMeasurable.mono_ac
        D.law_absolutelyContinuous
  rw [mean, integral_eq_lintegral_of_nonneg_ae
      (D.ae_mem_openSupport.mono fun x hx => hx.1.le) aestronglyMeasurable_id,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => one_div_nonneg.mpr (D.hazardRate_nonneg x)) hm,
    D.lintegral_inv_hazardRate]

/-! ## The exponential case -/

/-- **p. 271** (Krishna). A constant hazard rate `r` on `[0, ∞)` gives the exponential
distribution. -/
theorem F_of_const_hazardRate (D : ValueDist) (hω : D.ω = ⊤) {r : ℝ}
    (h : ∀ x : ℝ, 0 < x → D.hazardRate x = r) {x : ℝ} (hx : 0 ≤ x) :
    0 < r ∧ D.F x = 1 - Real.exp (-(r * x)) := by
  have hr : 0 < r := by
    rw [← h 1 one_pos]
    exact D.hazardRate_pos ⟨one_pos, by rw [hω]; exact EReal.coe_lt_top 1⟩
  have h2 : D.F = (expDist r hr).F := F_eq_of_hazardRate_eq hω fun x hx => by
    rw [h x hx.1, expDist_hazardRate hr hx.1]
  exact ⟨hr, by rw [h2, expDist_F hr hx]⟩

/-- **p. 271** (Krishna). The exponential distribution has mean `1 / r`. -/
theorem expDist_mean {r : ℝ} (hr : 0 < r) : (expDist r hr).mean = 1 / r := by
  have := (expDist r hr).isProbabilityMeasure_law
  rw [mean_eq_integral_inv_hazardRate, integral_congr_ae (g := fun _ => 1 / r)]
  · simp
  · filter_upwards [(expDist r hr).ae_mem_openSupport] with x hx
    rw [expDist_hazardRate hr hx.1]

/-! ## The reverse hazard rate -/

/-- **p. 271** (Krishna). The reverse hazard rate `f(x) / F(x)`. -/
noncomputable def reverseHazardRate (D : ValueDist) (x : ℝ) : ℝ := D.f x / D.F x

theorem reverseHazardRate_nonneg (D : ValueDist) (x : ℝ) : 0 ≤ D.reverseHazardRate x :=
  div_nonneg (D.f_nonneg x) (D.F_nonneg x)

theorem reverseHazardRate_pos (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    0 < D.reverseHazardRate x := div_pos (D.f_pos_of_mem hx) (D.F_pos hx.1)

theorem reverseHazardRate_continuousOn (D : ValueDist) :
    ContinuousOn D.reverseHazardRate (openSupport D.ω) :=
  D.f_continuousOn.div D.F_continuous.continuousOn fun _ hx => (D.F_pos hx.1).ne'

/-- **p. 271** (Krishna). `σ(x)` is the derivative of `ln F(x)`. -/
theorem hasDerivAt_log_F (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun x => Real.log (D.F x)) (D.reverseHazardRate x) x :=
  (D.hasDerivAt_F hx).log (D.F_pos hx.1).ne'

/-- The integral of the reverse hazard rate over `(x, ω)` is finite and equals `-ln F(x)`. -/
theorem integral_reverseHazardRate (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    IntegrableOn D.reverseHazardRate (tailSupport D.ω x) ∧
      ∫ t in tailSupport D.ω x, D.reverseHazardRate t = -Real.log (D.F x) := by
  obtain ⟨b, hb, hbω⟩ := exists_seq_upperEnd D.ω_pos hx.2
  have hcov : AECover (volume.restrict (tailSupport D.ω x)) atTop fun n => Set.Ioc x (b n) :=
    aecover_openSupport tendsto_const_nhds hbω
  have hsub (n : ℕ) : Set.Icc x (b n) ⊆ openSupport D.ω := fun t ht =>
    ⟨hx.1.trans_le ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt (hb n).2⟩
  have hd (n : ℕ) : ∀ t ∈ Set.Ioo x (b n),
      HasDerivAt (fun x => Real.log (D.F x)) (D.reverseHazardRate t) t := fun t ht =>
    D.hasDerivAt_log_F (hsub n (Set.Ioo_subset_Icc_self ht))
  have hc (n : ℕ) : ContinuousOn (fun x => Real.log (D.F x)) (Set.Icc x (b n)) :=
    fun t ht => (D.hasDerivAt_log_F (hsub n ht)).continuousAt.continuousWithinAt
  have hi (n : ℕ) : IntegrableOn D.reverseHazardRate (Set.Ioc x (b n)) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (hc n) (hd n)
      fun t _ => D.reverseHazardRate_nonneg t
  have hval (n : ℕ) : ∫ t in Set.Ioc x (b n), D.reverseHazardRate t
      ∂(volume.restrict (tailSupport D.ω x)) = Real.log (D.F (b n)) - Real.log (D.F x) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
      (Ioc_subset_tailSupport (hb n).2),
      ← intervalIntegral.integral_of_le (hb n).1.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hb n).1.le (hc n) (hd n)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hb n).1.le).mpr (hi n))
  have hnn : ∀ᵐ t ∂(volume.restrict (tailSupport D.ω x)), 0 ≤ D.reverseHazardRate t :=
    ae_of_all _ D.reverseHazardRate_nonneg
  have hlim : Tendsto (fun n => ∫ t in Set.Ioc x (b n), D.reverseHazardRate t
      ∂(volume.restrict (tailSupport D.ω x))) atTop (𝓝 (-Real.log (D.F x))) := by
    simp_rw [hval]
    have h1 : Tendsto (fun n => Real.log (D.F (b n))) atTop (𝓝 (Real.log 1)) :=
      (D.F_tendsto_upperEnd.comp hbω).log one_ne_zero
    simpa using h1.sub_const (Real.log (D.F x))
  exact ⟨hcov.integrable_of_integral_tendsto_of_nonneg_ae _
      (fun n => (hi n).mono_measure Measure.restrict_le_self) hnn hlim,
    hcov.integral_eq_of_tendsto_of_nonneg_ae _ hnn
      (fun n => (hi n).mono_measure Measure.restrict_le_self) hlim⟩

/-- **(A.5)** (Krishna, p. 271). `F(x) = exp(-∫ₓ^ω σ(t) dt)` for `0 < x < ω`. -/
theorem equation_A_5 (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    D.F x = Real.exp (-∫ t in tailSupport D.ω x, D.reverseHazardRate t) := by
  rw [(D.integral_reverseHazardRate hx).2, neg_neg, Real.exp_log (D.F_pos hx.1)]

/-- Points close to `0` lie in the support. -/
theorem eventually_openSupport_zero {ω : EReal} (hω : 0 < ω) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ openSupport ω := by
  obtain ⟨c, hc⟩ := openSupport_nonempty hω
  filter_upwards [Ioo_mem_nhdsGT hc.1] with x hx
  exact ⟨hx.1, (EReal.coe_lt_coe_iff.mpr hx.2).trans hc.2⟩

/-- **(A.6)** (Krishna, p. 272). The integral of the reverse hazard rate diverges at `0`. -/
theorem equation_A_6 (D : ValueDist) :
    Tendsto (fun x => ∫ t in tailSupport D.ω x, D.reverseHazardRate t) (𝓝[>] 0) atTop := by
  have h1 : Tendsto D.F (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨D.F_tendsto_zero, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using D.F_pos hx
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)).congr' ?_
  filter_upwards [eventually_openSupport_zero D.ω_pos] with x hx
  exact (D.integral_reverseHazardRate hx).2.symm

/-- `∫ₓ^ω sig = ∫_c^ω sig - ∫_cˣ sig` for `c ≤ x < ω`. -/
theorem setIntegral_tailSupport_eq {ω : EReal} {sig : ℝ → ℝ} {c x : ℝ}
    (hint : IntegrableOn sig (tailSupport ω c)) (hcx : c ≤ x) (hx : (x : EReal) < ω) :
    ∫ t in tailSupport ω x, sig t = (∫ t in tailSupport ω c, sig t) - ∫ t in c..x, sig t := by
  have hu : tailSupport ω c = Set.Ioc c x ∪ tailSupport ω x := by
    ext t
    constructor
    · intro ht
      rcases le_or_gt t x with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩
    · rintro (ht | ht)
      · exact Ioc_subset_tailSupport hx ht
      · exact ⟨hcx.trans_lt ht.1, ht.2⟩
  have hd : Disjoint (Set.Ioc c x) (tailSupport ω x) :=
    Set.disjoint_left.mpr fun t h1 h2 => absurd h1.2 (not_le.mpr h2.1)
  have h1 := setIntegral_union (f := sig) (μ := volume) hd (measurableSet_tailSupport ω x)
    (hint.mono_set (hu ▸ Set.subset_union_left)) (hint.mono_set (hu ▸ Set.subset_union_right))
  rw [← hu, ← intervalIntegral.integral_of_le hcx] at h1
  linarith

/-- `∫ₓ^ω sig → 0` as `x → ω`. -/
theorem tendsto_tailSupport_zero {ω : EReal} {sig : ℝ → ℝ} {c : ℝ}
    (hcω : (c : EReal) < ω) (hint : IntegrableOn sig (tailSupport ω c)) :
    Tendsto (fun x => ∫ t in tailSupport ω x, sig t) (upperEnd ω) (𝓝 0) := by
  have := upperEnd_isCountablyGenerated ω
  have hcov : AECover (volume.restrict (tailSupport ω c)) (upperEnd ω) fun x => Set.Ioc c x :=
    aecover_openSupport tendsto_const_nhds tendsto_id
  have h1 := (hcov.integral_tendsto_of_countably_generated hint).const_sub
    (∫ t in tailSupport ω c, sig t)
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_upperEnd hcω] with x hx
  rw [setIntegral_tailSupport_eq hint hx.1.le hx.2, intervalIntegral.integral_of_le hx.1.le,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Ioc_subset_tailSupport hx.2)]

/-- **p. 272** (Krishna), the converse of (A.5)-(A.6). Every continuous positive function `sig`
on `(0, ω)` with `∫ₓ^ω sig < ∞` for `x > 0` and `∫ₓ^ω sig → ∞` as `x → 0` is the reverse hazard
rate of a distribution with support `[0, ω]`, namely the one defined by (A.5). -/
theorem exists_dist_of_reverseHazardRate {ω : EReal} (hω : 0 < ω) {sig : ℝ → ℝ}
    (hc : ContinuousOn sig (openSupport ω)) (hpos : ∀ x ∈ openSupport ω, 0 < sig x)
    (hint : ∀ x ∈ openSupport ω, IntegrableOn sig (tailSupport ω x))
    (hdiv : Tendsto (fun x => ∫ t in tailSupport ω x, sig t) (𝓝[>] 0) atTop) :
    ∃ D : ValueDist, D.ω = ω ∧ ∀ x ∈ openSupport ω, D.reverseHazardRate x = sig x ∧
      D.F x = Real.exp (-∫ t in tailSupport ω x, sig t) := by
  set S : ℝ → ℝ := fun x => ∫ t in tailSupport ω x, sig t with hS
  have hsplit : ∀ c ∈ openSupport ω, ∀ x ∈ tailSupport ω c,
      S x = S c - ∫ t in c..x, sig t := fun c hc' x hx =>
    setIntegral_tailSupport_eq (hint c hc') hx.1.le hx.2
  have hder : ∀ x ∈ openSupport ω, HasDerivAt S (-sig x) x := fun x hx => by
    have hc2 : x / 2 ∈ openSupport ω := ⟨half_pos hx.1,
      (EReal.coe_lt_coe_iff.mpr (half_lt_self hx.1)).trans hx.2⟩
    have hsub : Set.Ioc (x / 2) x ⊆ tailSupport ω (x / 2) := fun t ht =>
      ⟨ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hx.2⟩
    have h := intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_le_self hx.1.le)).mpr
        ((hint _ hc2).mono_set hsub))
      (hc.stronglyMeasurableAtFilter (isOpen_openSupport ω) x hx)
      (hc.continuousAt ((isOpen_openSupport ω).mem_nhds hx))
    refine (h.const_sub (S (x / 2))).congr_of_eventuallyEq ?_
    have ho : IsOpen (tailSupport ω (x / 2)) :=
      isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)
    filter_upwards [ho.mem_nhds (show x ∈ tailSupport ω (x / 2) from
      ⟨half_lt_self hx.1, hx.2⟩)] with y hy using hsplit _ hc2 y hy
  have hS0 : Tendsto S (upperEnd ω) (𝓝 0) := by
    obtain ⟨c, hc'⟩ := openSupport_nonempty hω
    exact tendsto_tailSupport_zero hc'.2 (hint c hc')
  have hd' : ∀ x ∈ openSupport ω,
      HasDerivAt (fun x => Real.exp (-S x)) (sig x * Real.exp (-S x)) x := fun x hx =>
    (hder x hx).fun_neg.exp.congr_deriv (by ring)
  have hcont : ContinuousOn (fun x => sig x * Real.exp (-S x)) (openSupport ω) :=
    hc.mul fun x hx => (hd' x hx).continuousAt.continuousWithinAt
  have hpos' : ∀ x ∈ openSupport ω, 0 < sig x * Real.exp (-S x) := fun x hx =>
    mul_pos (hpos x hx) (Real.exp_pos _)
  have h1 : Tendsto (fun x => Real.exp (-S x)) (upperEnd ω) (𝓝 1) := by
    simpa using hS0.neg.rexp
  have h0 : Tendsto (fun x => Real.exp (-S x)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  refine ⟨ofCDF ω hω _ _ hd' hpos' hcont h0 h1, rfl, fun x hx => ?_⟩
  have hF := ofCDF_F hd' hpos' hcont h0 h1 (hω := hω) hx
  refine ⟨?_, hF⟩
  rw [reverseHazardRate, hF, ofCDF_f hd' hpos' hcont h0 h1 (hω := hω) hx]
  exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

/-- **p. 272** (Krishna), the converse of (A.5)-(A.6) for an arbitrary nonnegative function `sig`
on `(0, ω)`, neither continuous nor positive: `f = sig exp(-∫ₓ^ω sig)` is a probability density
whose distribution function `F` is given by (A.5), and `f = sig F`. -/
theorem density_of_nonneg_reverseHazardRate {ω : EReal} (hω : 0 < ω) {sig : ℝ → ℝ}
    (hnn : ∀ x ∈ openSupport ω, 0 ≤ sig x)
    (hint : ∀ x ∈ openSupport ω, IntegrableOn sig (tailSupport ω x))
    (hdiv : Tendsto (fun x => ∫ t in tailSupport ω x, sig t) (𝓝[>] 0) atTop) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ openSupport ω → f x = 0) ∧ Integrable f ∧
      ∫ x, f x = 1 ∧ ∀ x ∈ openSupport ω,
        ∫ t in Set.Iic x, f t = Real.exp (-∫ t in tailSupport ω x, sig t) ∧
        f x / (∫ t in Set.Iic x, f t) = sig x := by
  set S : ℝ → ℝ := fun x => ∫ t in tailSupport ω x, sig t with hS
  set g : ℝ → ℝ := fun x => sig x * Real.exp (-S x) with hg
  have hSnn : ∀ x, 0 ≤ x → 0 ≤ S x := fun x hx =>
    setIntegral_nonneg (measurableSet_tailSupport ω x) fun t ht =>
      hnn t (tailSupport_subset hx ht)
  have key : ∀ a ∈ openSupport ω, ∀ b ∈ openSupport ω, a ≤ b →
      IntervalIntegrable g volume a b ∧
        ∫ t in a..b, g t = Real.exp (-S b) - Real.exp (-S a) := fun a ha b hb hab => by
    have hi : IntervalIntegrable sig volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((hint a ha).mono_set (Ioc_subset_tailSupport hb.2))
    have hSt : ∀ t ∈ Set.uIcc a b, S a + ∫ s in a..t, -sig s = S t := fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
      exact (setIntegral_tailSupport_eq (hint a ha) ht.1
        ((EReal.coe_le_coe_iff.mpr ht.2).trans_lt hb.2)).symm
    have h := integral_mul_exp_neg (C := S a) hi.neg fun t ht => by
      change 0 ≤ S a + ∫ s in a..t, -sig s
      rw [hSt t ht]
      rw [Set.uIcc_of_le hab] at ht
      exact hSnn t (ha.1.le.trans ht.1)
    have he : Set.EqOn (fun t => -sig t * Real.exp (-(S a + ∫ s in a..t, -sig s)))
        (fun t => -g t) (Set.uIcc a b) := fun t ht => by
      simp only [hg]
      rw [hSt t ht, neg_mul]
    obtain ⟨h1, h2⟩ := h
    change ∫ t in a..b, -sig t * Real.exp (-(S a + ∫ s in a..t, -sig s)) =
      Real.exp (-S a) - Real.exp (-(S a + ∫ s in a..b, -sig s)) at h2
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_neg,
      hSt b Set.right_mem_uIcc] at h2
    refine ⟨?_, by linarith⟩
    have h3 := (h1.congr fun t ht => he (Set.uIoc_subset_uIcc ht)).neg
    exact h3.congr fun t _ => by simp
  -- the integral of `g` over `(0, ω')` for any upper part of the support
  have total : ∀ (T : EReal), 0 < T → T ≤ ω → ∀ v : ℝ,
      Tendsto (fun x => Real.exp (-S x)) (upperEnd T) (𝓝 v) →
      IntegrableOn g (openSupport T) ∧ ∫ x in openSupport T, g x = v := fun T hT hTω v hv => by
    have hsubT : openSupport T ⊆ openSupport ω := fun t ht => ⟨ht.1, ht.2.trans_le hTω⟩
    obtain ⟨c, hc⟩ := openSupport_nonempty hT
    obtain ⟨a, -, ha, ha0⟩ := exists_seq_strictAnti_tendsto' hc.1
    obtain ⟨b, hb, hbω⟩ := exists_seq_upperEnd hT hc.2
    have hcov : AECover (volume.restrict (openSupport T)) atTop fun n => Set.Ioc (a n) (b n) :=
      aecover_openSupport ha0 hbω
    have hab (n : ℕ) : a n ≤ b n := ((ha n).2.trans (hb n).1).le
    have ma (n : ℕ) : a n ∈ openSupport T :=
      ⟨(ha n).1, (EReal.coe_lt_coe_iff.mpr (ha n).2).trans hc.2⟩
    have mb (n : ℕ) : b n ∈ openSupport T := ⟨hc.1.trans (hb n).1, (hb n).2⟩
    have hk (n : ℕ) := key _ (hsubT (ma n)) _ (hsubT (mb n)) (hab n)
    have hii (n : ℕ) : IntegrableOn g (Set.Ioc (a n) (b n)) (volume.restrict (openSupport T)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mp (hk n).1).mono_measure
        Measure.restrict_le_self
    have hval (n : ℕ) : ∫ t in Set.Ioc (a n) (b n), g t ∂(volume.restrict (openSupport T)) =
        Real.exp (-S (b n)) - Real.exp (-S (a n)) := by
      have hs : Set.Ioc (a n) (b n) ⊆ openSupport T := fun t ht =>
        ⟨(ha n).1.trans ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt (hb n).2⟩
      rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hs,
        ← intervalIntegral.integral_of_le (hab n), (hk n).2]
    have hnn' : ∀ᵐ x ∂(volume.restrict (openSupport T)), 0 ≤ g x :=
      (ae_restrict_mem (measurableSet_openSupport T)).mono fun x hx =>
        mul_nonneg (hnn x (hsubT hx)) (Real.exp_pos _).le
    have hlim : Tendsto (fun n => ∫ t in Set.Ioc (a n) (b n), g t
        ∂(volume.restrict (openSupport T))) atTop (𝓝 v) := by
      simp_rw [hval]
      have h0 : Tendsto (fun n => Real.exp (-S (a n))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (hdiv.comp
          (tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall fun n => (ha n).1⟩))
      simpa using (hv.comp hbω).sub h0
    exact ⟨hcov.integrable_of_integral_tendsto_of_nonneg_ae v hii hnn' hlim,
      hcov.integral_eq_of_tendsto_of_nonneg_ae v hnn' hii hlim⟩
  have h1 : Tendsto (fun x => Real.exp (-S x)) (upperEnd ω) (𝓝 1) := by
    obtain ⟨c, hc⟩ := openSupport_nonempty hω
    simpa using (tendsto_tailSupport_zero hc.2 (hint c hc)).neg.rexp
  obtain ⟨hI, hI1⟩ := total ω hω le_rfl 1 h1
  have hIic : ∀ x ∈ openSupport ω,
      ∫ t in Set.Iic x, (openSupport ω).indicator g t = Real.exp (-S x) := fun x hx => by
    have hcontS : Tendsto (fun y => Real.exp (-S y)) (upperEnd (x : EReal))
        (𝓝 (Real.exp (-S x))) := by
      have hx2 : x / 2 ∈ openSupport ω := ⟨half_pos hx.1,
        (EReal.coe_lt_coe_iff.mpr (half_lt_self hx.1)).trans hx.2⟩
      have hii := (key _ hx2 _ hx (half_le_self hx.1.le)).1
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := x / 2)
        (b := x) (f := g) (by
          rw [Set.uIcc_of_le (half_le_self hx.1.le), integrableOn_Icc_iff_integrableOn_Ioc]
          exact hii.1)
      rw [Set.uIcc_of_le (half_le_self hx.1.le)] at hc
      have h2 := (hc x ⟨half_le_self hx.1.le, le_rfl⟩).tendsto.add_const (Real.exp (-S (x / 2)))
      rw [(key _ hx2 _ hx (half_le_self hx.1.le)).2, sub_add_cancel] at h2
      rw [upperEnd_coe]
      have h3 : 𝓝[<] x ≤ 𝓝[Set.Icc (x / 2) x] x := by
        rw [← nhdsWithin_Ico_eq_nhdsLT (half_lt_self hx.1)]
        exact nhdsWithin_mono _ Set.Ico_subset_Icc_self
      refine (h2.mono_left h3).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self hx.1)] with y hy
      rw [(key _ hx2 y ⟨hx2.1.trans hy.1, (EReal.coe_lt_coe_iff.mpr hy.2).trans hx.2⟩ hy.1.le).2,
        sub_add_cancel]
    have h2 := (total x (by exact_mod_cast hx.1) hx.2.le _ hcontS).2
    rw [setIntegral_indicator (measurableSet_openSupport ω), ← h2, openSupport_coe,
      ← integral_Ioc_eq_integral_Ioo]
    congr 2
    ext t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, mem_openSupport_of_mem_Ioc hx.2 h⟩⟩
  refine ⟨(openSupport ω).indicator g, Set.indicator_nonneg fun x hx =>
      mul_nonneg (hnn x hx) (Real.exp_pos _).le, fun x hx => Set.indicator_of_notMem hx _,
    (integrable_indicator_iff (measurableSet_openSupport ω)).mpr hI, ?_,
    fun x hx => ⟨hIic x hx, ?_⟩⟩
  · rw [integral_indicator (measurableSet_openSupport ω), hI1]
  · rw [hIic x hx, Set.indicator_of_mem hx, hg]
    exact mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

end ValueDist

end Krishna.Foundations
