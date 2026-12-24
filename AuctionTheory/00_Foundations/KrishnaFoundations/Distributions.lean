/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.CDF
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# A toolkit for continuous distributions on `[0, ω]`

Krishna, *Auction Theory*, Appendix A, pp. 269-270. For a `ValueDist` the distribution function
`F` is continuous, nondecreasing, strictly increasing on the support, with `F(0) = 0` and
`F(x) → 1` as `x → ω`; its derivative on the interior is the density; the law has no atoms;
expectations are integrals against the density; the quantile function inverts `F`; and the
conditional expectation given `X < x` satisfies (A.2). `ValueDist.ofCDF` builds a distribution
from a distribution function and its derivative on the interior.

The interior of the support is `openSupport ω`, the support is `closedSupport ω`, and
`upperEnd ω` is the filter `x → ω` from below (`x → ∞` when `ω = ⊤`).
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

/-- The interior `(0, ω)` of the support, as a set of real numbers. -/
def openSupport (ω : EReal) : Set ℝ := {x : ℝ | 0 < x ∧ (x : EReal) < ω}

/-- The support `[0, ω]`, as a set of real numbers (`[0, ∞)` when `ω = ⊤`). -/
def closedSupport (ω : EReal) : Set ℝ := {x : ℝ | 0 ≤ x ∧ (x : EReal) ≤ ω}

/-- The filter `x → ω`, `x < ω`, on the real line. -/
noncomputable def upperEnd (ω : EReal) : Filter ℝ := comap ((↑) : ℝ → EReal) (𝓝[<] ω)

theorem mem_openSupport {ω : EReal} {x : ℝ} :
    x ∈ openSupport ω ↔ 0 < x ∧ (x : EReal) < ω := Iff.rfl

theorem mem_closedSupport {ω : EReal} {x : ℝ} :
    x ∈ closedSupport ω ↔ 0 ≤ x ∧ (x : EReal) ≤ ω := Iff.rfl

theorem openSupport_top : openSupport ⊤ = Set.Ioi 0 := by
  ext x; simp [openSupport, EReal.coe_lt_top]

theorem openSupport_coe (w : ℝ) : openSupport (w : EReal) = Set.Ioo 0 w := by
  ext x; simp [openSupport]

theorem closedSupport_top : closedSupport ⊤ = Set.Ici 0 := by
  ext x; simp [closedSupport]

theorem closedSupport_coe (w : ℝ) : closedSupport (w : EReal) = Set.Icc 0 w := by
  ext x; simp [closedSupport]

theorem openSupport_subset_closedSupport (ω : EReal) : openSupport ω ⊆ closedSupport ω :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

theorem isOpen_openSupport (ω : EReal) : IsOpen (openSupport ω) :=
  isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)

theorem measurableSet_openSupport (ω : EReal) : MeasurableSet (openSupport ω) :=
  (isOpen_openSupport ω).measurableSet

theorem ordConnected_openSupport (ω : EReal) : (openSupport ω).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans_le hz.1,
    (EReal.coe_le_coe_iff.mpr hz.2).trans_lt hy.2⟩⟩

theorem ordConnected_closedSupport (ω : EReal) : (closedSupport ω).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1, (EReal.coe_le_coe_iff.mpr hz.2).trans hy.2⟩⟩

theorem openSupport_convex (ω : EReal) : Convex ℝ (openSupport ω) :=
  (ordConnected_openSupport ω).convex

theorem closedSupport_convex (ω : EReal) : Convex ℝ (closedSupport ω) :=
  (ordConnected_closedSupport ω).convex

theorem upperEnd_top : upperEnd ⊤ = atTop := by
  unfold upperEnd
  apply le_antisymm
  · exact EReal.tendsto_coe_nhds_top_iff.mp (tendsto_comap.mono_right nhdsWithin_le_nhds)
  · rw [← tendsto_iff_comap]
    exact tendsto_nhdsWithin_iff.mpr ⟨EReal.tendsto_coe_nhds_top_iff.mpr tendsto_id,
      Eventually.of_forall fun x => EReal.coe_lt_top x⟩

theorem upperEnd_coe (w : ℝ) : upperEnd (w : EReal) = 𝓝[<] w := by
  unfold upperEnd
  rw [nhdsWithin, comap_inf, comap_principal, ← EReal.isEmbedding_coe.isInducing.nhds_eq_comap]
  rw [nhdsWithin]
  congr 2
  ext x; simp

/-- Points between a given real number and `ω` exist. -/
theorem exists_real_between {ω : EReal} {x : ℝ} (hx : (x : EReal) < ω) :
    ∃ y : ℝ, x < y ∧ (y : EReal) < ω := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hx
  exact ⟨y, EReal.coe_lt_coe_iff.mp h1, h2⟩

theorem openSupport_nonempty {ω : EReal} (h : 0 < ω) : (openSupport ω).Nonempty := by
  obtain ⟨y, h1, h2⟩ := exists_real_between (x := 0) (by simpa using h)
  exact ⟨y, h1, h2⟩

/-- Near `ω` every point exceeds a given real number below `ω`. -/
theorem eventually_upperEnd {ω : EReal} {x : ℝ} (hx : (x : EReal) < ω) :
    ∀ᶠ y in upperEnd ω, x < y ∧ (y : EReal) < ω := by
  have h : ∀ᶠ e in 𝓝[<] ω, (x : EReal) < e ∧ e < ω :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hx)).and self_mem_nhdsWithin
  filter_upwards [preimage_mem_comap h] with y hy
  exact ⟨EReal.coe_lt_coe_iff.mp hy.1, hy.2⟩

theorem upperEnd_neBot {ω : EReal} (h : 0 < ω) : (upperEnd ω).NeBot := by
  induction ω with
  | bot => simp at h
  | top => rw [upperEnd_top]; infer_instance
  | coe w => rw [upperEnd_coe]; infer_instance

theorem upperEnd_isCountablyGenerated (ω : EReal) : (upperEnd ω).IsCountablyGenerated := by
  unfold upperEnd; infer_instance

/-- A sequence in `(x, ω)` converging to `ω`. -/
theorem exists_seq_upperEnd {ω : EReal} {x : ℝ} (hω : 0 < ω) (hx : (x : EReal) < ω) :
    ∃ b : ℕ → ℝ, (∀ n, x < b n ∧ (b n : EReal) < ω) ∧ Tendsto b atTop (upperEnd ω) := by
  have := upperEnd_neBot hω
  have := upperEnd_isCountablyGenerated ω
  obtain ⟨b, hb⟩ := exists_seq_tendsto (upperEnd ω)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually (eventually_upperEnd hx))
  exact ⟨fun n => b (n + N), fun n => hN _ (Nat.le_add_left _ _),
    hb.comp (tendsto_add_atTop_nat N)⟩

/-- The interior and the closed support differ by a null set. -/
theorem closedSupport_ae_eq_openSupport (ω : EReal) :
    closedSupport ω =ᵐ[volume] openSupport ω := by
  induction ω with
  | bot =>
    have h1 : closedSupport ⊥ = ∅ := by ext x; simp [closedSupport]
    have h2 : openSupport ⊥ = ∅ := by ext x; simp [openSupport]
    rw [h1, h2]
  | top => rw [openSupport_top, closedSupport_top]; exact Ioi_ae_eq_Ici.symm
  | coe w => rw [openSupport_coe, closedSupport_coe]; exact Ioo_ae_eq_Icc.symm

/-- The sets `(a n, b n)` exhaust `(x, ω)` when `a n ↓ x` and `b n → ω`. -/
theorem aecover_openSupport {ι : Type*} {l : Filter ι} {ω : EReal} {a b : ι → ℝ} {x : ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (upperEnd ω)) :
    AECover (volume.restrict {t : ℝ | x < t ∧ (t : EReal) < ω}) l
      fun n => Set.Ioc (a n) (b n) := by
  have hm : MeasurableSet {t : ℝ | x < t ∧ (t : EReal) < ω} :=
    (isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)).measurableSet
  refine ⟨?_, fun n => measurableSet_Ioc⟩
  filter_upwards [ae_restrict_mem hm] with t ht
  filter_upwards [ha.eventually (gt_mem_nhds ht.1), hb.eventually (eventually_upperEnd ht.2)]
    with n h1 h2
  exact ⟨h1, h2.1.le⟩

namespace ValueDist

/-! ## The law and the distribution function -/

theorem f_aemeasurable (D : ValueDist) : AEMeasurable D.f volume := D.f_int.aemeasurable

theorem f_continuousOn (D : ValueDist) : ContinuousOn D.f (openSupport D.ω) := D.f_cont

theorem f_pos_of_mem (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) : 0 < D.f x :=
  D.f_pos x hx.1 hx.2

/-- Off the interior of the support the density vanishes almost everywhere. -/
theorem f_ae_eq_indicator (D : ValueDist) :
    D.f =ᵐ[volume] (openSupport D.ω).indicator D.f := by
  filter_upwards [closedSupport_ae_eq_openSupport D.ω] with x hx
  by_cases h : x ∈ openSupport D.ω
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    have hc : x ∉ closedSupport D.ω := fun h' => h (hx.mp h')
    apply D.f_zero
    by_contra hn
    push Not at hn
    exact hc ⟨hn.1, hn.2⟩

theorem law_absolutelyContinuous (D : ValueDist) : D.law ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem noAtoms_law (D : ValueDist) : NullSingletonClass D.law :=
  ⟨fun x => D.law_absolutelyContinuous (measure_singleton x)⟩

theorem law_apply (D : ValueDist) {s : Set ℝ} (hs : MeasurableSet s) :
    D.law s = ENNReal.ofReal (∫ t in s, D.f t) := by
  rw [law, withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal D.f_int.integrableOn (ae_of_all _ D.f_nonneg)]

theorem law_real_apply (D : ValueDist) {s : Set ℝ} (hs : MeasurableSet s) :
    D.law.real s = ∫ t in s, D.f t := by
  rw [measureReal_def, D.law_apply hs, ENNReal.toReal_ofReal (integral_nonneg D.f_nonneg)]

/-- **(A.1)** (Krishna, p. 269). `F(x)` is the probability that `X ≤ x`. -/
theorem F_eq_measureReal (D : ValueDist) (x : ℝ) : D.F x = D.law.real (Set.Iic x) :=
  (D.law_real_apply measurableSet_Iic).symm

theorem law_Iic (D : ValueDist) (x : ℝ) : D.law (Set.Iic x) = ENNReal.ofReal (D.F x) :=
  D.law_apply measurableSet_Iic

theorem F_eq_cdf (D : ValueDist) : D.F = ProbabilityTheory.cdf D.law := by
  have := D.isProbabilityMeasure_law
  ext x; rw [ProbabilityTheory.cdf_eq_real, F_eq_measureReal]

/-- A value lies in the interior of the support with probability one. -/
theorem ae_mem_openSupport (D : ValueDist) : ∀ᵐ x ∂D.law, x ∈ openSupport D.ω := by
  rw [ae_iff]
  change D.law (openSupport D.ω)ᶜ = 0
  rw [D.law_apply (measurableSet_openSupport _).compl, ENNReal.ofReal_eq_zero]
  refine le_of_eq (integral_eq_zero_of_ae ?_)
  filter_upwards [ae_restrict_of_ae D.f_ae_eq_indicator,
    ae_restrict_mem (measurableSet_openSupport D.ω).compl] with x h1 h2
  rw [h1, Set.indicator_of_notMem h2, Pi.zero_apply]

theorem F_nonneg (D : ValueDist) (x : ℝ) : 0 ≤ D.F x := integral_nonneg D.f_nonneg

theorem F_le_one (D : ValueDist) (x : ℝ) : D.F x ≤ 1 := by
  rw [D.F_eq_cdf]; exact ProbabilityTheory.cdf_le_one _ _

/-- `F` is nondecreasing (Krishna, p. 269). -/
theorem F_mono (D : ValueDist) : Monotone D.F := by
  rw [D.F_eq_cdf]; exact ProbabilityTheory.monotone_cdf _

/-- The increment of `F` is the integral of the density. -/
theorem F_sub_F (D : ValueDist) (a b : ℝ) : D.F b - D.F a = ∫ t in a..b, D.f t :=
  intervalIntegral.integral_Iic_sub_Iic D.f_int.integrableOn D.f_int.integrableOn

theorem F_continuous (D : ValueDist) : Continuous D.F := by
  have h : D.F = fun x => D.F 0 + ∫ t in (0 : ℝ)..x, D.f t := by
    ext x; rw [← D.F_sub_F]; ring
  rw [h]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => D.f_int.intervalIntegrable) 0)

theorem F_eq_zero (D : ValueDist) {x : ℝ} (hx : x ≤ 0) : D.F x = 0 := by
  have h : D.law (Set.Iic x) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [D.ae_mem_openSupport] with y hy
    exact fun h => absurd hy.1 (not_lt.mpr ((Set.mem_Iic.mp h).trans hx))
  rw [F_eq_measureReal, measureReal_def, h, ENNReal.toReal_zero]

/-- `F(0) = 0` (Krishna, p. 269). -/
theorem F_zero (D : ValueDist) : D.F 0 = 0 := D.F_eq_zero le_rfl

/-- `F(ω) = 1` when `ω` is finite (Krishna, p. 269); more generally `F = 1` from `ω` on. -/
theorem F_eq_one (D : ValueDist) {x : ℝ} (hx : D.ω ≤ x) : D.F x = 1 := by
  have := D.isProbabilityMeasure_law
  have h : D.law (Set.Iic x) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Iic, measure_eq_zero_iff_ae_notMem]
    filter_upwards [D.ae_mem_openSupport] with y hy
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_not]
    exact EReal.coe_le_coe_iff.mp (hy.2.le.trans hx)
  rw [F_eq_measureReal, measureReal_def, h, ENNReal.toReal_one]

theorem F_eq_integral (D : ValueDist) (x : ℝ) : D.F x = ∫ t in (0 : ℝ)..x, D.f t := by
  rw [← D.F_sub_F, D.F_zero, sub_zero]

/-- `F(x) → 1` as `x → ∞` (Krishna, p. 269). -/
theorem F_tendsto_atTop (D : ValueDist) : Tendsto D.F atTop (𝓝 1) := by
  have := D.isProbabilityMeasure_law
  rw [D.F_eq_cdf]; exact ProbabilityTheory.tendsto_cdf_atTop _

/-- `F(x) → 1` as `x → ω`, for finite and infinite `ω`. -/
theorem F_tendsto_upperEnd (D : ValueDist) : Tendsto D.F (upperEnd D.ω) (𝓝 1) := by
  induction hω : D.ω with
  | bot => have := D.ω_pos; simp [hω] at this
  | top => rw [upperEnd_top]; exact D.F_tendsto_atTop
  | coe w =>
    rw [upperEnd_coe, ← D.F_eq_one (x := w) (by rw [hω])]
    exact D.F_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem F_tendsto_zero (D : ValueDist) : Tendsto D.F (𝓝[>] 0) (𝓝 0) := by
  have h := D.F_continuous.continuousAt.tendsto (x := 0)
  rw [D.F_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `F` is strictly increasing on the support (Krishna, p. 269: "`F` is increasing"). -/
theorem F_strictMonoOn (D : ValueDist) : StrictMonoOn D.F (closedSupport D.ω) := by
  intro x hx y hy hxy
  rw [← sub_pos, D.F_sub_F]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on D.f_int.intervalIntegrable
    (fun t ht => D.f_pos t (hx.1.trans_lt ht.1) ?_) hxy
  exact (EReal.coe_lt_coe_iff.mpr ht.2).trans_le hy.2

/-- `F(x) < F(y)` when `0 ≤ x < y` and `y` is in the interior of the support. -/
theorem F_strictMonoOn_of_lt (D : ValueDist) {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ openSupport D.ω)
    (hxy : x < y) : D.F x < D.F y :=
  D.F_strictMonoOn ⟨hx, ((EReal.coe_lt_coe_iff.mpr hxy).trans hy.2).le⟩
    (openSupport_subset_closedSupport _ hy) hxy

theorem F_pos (D : ValueDist) {x : ℝ} (hx : 0 < x) : 0 < D.F x := by
  obtain ⟨y, hy⟩ := openSupport_nonempty D.ω_pos
  have hm : min x y ∈ closedSupport D.ω := ⟨(lt_min hx hy.1).le,
    (EReal.coe_le_coe_iff.mpr (min_le_right x y)).trans hy.2.le⟩
  have h := D.F_strictMonoOn (a := 0) ⟨le_rfl, by simpa using D.ω_pos.le⟩ hm (lt_min hx hy.1)
  rw [D.F_zero] at h
  exact h.trans_le (D.F_mono (min_le_left _ _))

theorem F_lt_one (D : ValueDist) {x : ℝ} (hx : (x : EReal) < D.ω) : D.F x < 1 := by
  have h0 : ((max x 0 : ℝ) : EReal) < D.ω := by
    rcases max_choice x 0 with h | h <;> rw [h]
    · exact hx
    · simpa using D.ω_pos
  obtain ⟨y, h1, h2⟩ := exists_real_between h0
  have h := D.F_strictMonoOn (a := max x 0) ⟨le_max_right _ _, h0.le⟩
    ⟨(le_max_right _ _).trans h1.le, h2.le⟩ h1
  exact (D.F_mono (le_max_left _ _)).trans_lt (h.trans_le (D.F_le_one y))

theorem one_sub_F_pos (D : ValueDist) {x : ℝ} (hx : (x : EReal) < D.ω) : 0 < 1 - D.F x :=
  sub_pos.mpr (D.F_lt_one hx)

theorem F_mem_Ioo (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    D.F x ∈ Set.Ioo (0 : ℝ) 1 := ⟨D.F_pos hx.1, D.F_lt_one hx.2⟩

/-- The density is the derivative of `F` on the interior of the support (Krishna, p. 269). -/
theorem hasDerivAt_F (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt D.F (D.f x) x := by
  have hc : ContinuousAt D.f x := D.f_continuousOn.continuousAt
    ((isOpen_openSupport D.ω).mem_nhds hx)
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x) (f := D.f)
    D.f_int.intervalIntegrable
    (D.f_int.aestronglyMeasurable.stronglyMeasurableAtFilter) hc
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => D.F_eq_integral y)

/-- The density is the derivative of `F` at every positive point other than `ω`. -/
theorem hasDerivAt_F_of_ne (D : ValueDist) {x : ℝ} (hx : 0 < x) (hne : (x : EReal) ≠ D.ω) :
    HasDerivAt D.F (D.f x) x := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact D.hasDerivAt_F ⟨hx, h⟩
  · rw [D.f_zero x (Or.inr h)]
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    have : ∀ᶠ y : ℝ in 𝓝 x, D.ω < (y : EReal) :=
      (isOpen_Ioi.preimage continuous_coe_real_ereal).mem_nhds h
    exact this.mono fun y hy => D.F_eq_one hy.le

theorem deriv_F (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) : deriv D.F x = D.f x :=
  (D.hasDerivAt_F hx).deriv

/-- `Prob[a < X ≤ b] = F(b) - F(a)`. -/
theorem law_real_Ioc (D : ValueDist) {a b : ℝ} (hab : a ≤ b) :
    D.law.real (Set.Ioc a b) = D.F b - D.F a := by
  rw [D.law_real_apply measurableSet_Ioc, D.F_sub_F, intervalIntegral.integral_of_le hab]

/-- `Prob[X < x] = F(x)`: the distribution has no atoms. -/
theorem law_real_Iio (D : ValueDist) (x : ℝ) : D.law.real (Set.Iio x) = D.F x := by
  rw [D.law_real_apply measurableSet_Iio, F, integral_Iic_eq_integral_Iio]

/-- `Prob[X > x] = 1 - F(x)`. -/
theorem law_real_Ioi (D : ValueDist) (x : ℝ) : D.law.real (Set.Ioi x) = 1 - D.F x := by
  have := D.isProbabilityMeasure_law
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, F_eq_measureReal]

/-- `Prob[X ≥ x] = 1 - F(x)`. -/
theorem law_real_Ici (D : ValueDist) (x : ℝ) : D.law.real (Set.Ici x) = 1 - D.F x := by
  have := D.isProbabilityMeasure_law
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, law_real_Iio]

theorem law_Ioi (D : ValueDist) (x : ℝ) :
    D.law (Set.Ioi x) = ENNReal.ofReal (1 - D.F x) := by
  have := D.isProbabilityMeasure_law
  rw [← D.law_real_Ioi, ofReal_measureReal]

/-- The integral of the density above `x` is `1 - F(x)`. -/
theorem integral_f_Ioi (D : ValueDist) (x : ℝ) : ∫ t in Set.Ioi x, D.f t = 1 - D.F x := by
  rw [← D.law_real_apply measurableSet_Ioi, law_real_Ioi]

/-- Two distributions with the same distribution function have the same law. -/
theorem law_eq_of_F_eq {D E : ValueDist} (h : D.F = E.F) : D.law = E.law := by
  have := D.isProbabilityMeasure_law
  have := E.isProbabilityMeasure_law
  exact Measure.ext_of_Iic _ _ fun x => by rw [law_Iic, law_Iic, h]

/-! ## Expectations -/

/-- **p. 269** (Krishna). `E[γ(X)] = ∫ γ(x) f(x) dx`. -/
theorem integral_law (D : ValueDist) (γ : ℝ → ℝ) :
    ∫ x, γ x ∂D.law = ∫ x, γ x * D.f x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ D.f_aemeasurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (D.f_nonneg x), mul_comm]

theorem integrable_law_iff (D : ValueDist) (γ : ℝ → ℝ) :
    Integrable γ D.law ↔ Integrable (fun x => γ x * D.f x) := by
  rw [law, integrable_withDensity_iff_integrable_smul₀' D.f_aemeasurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (D.f_nonneg x), mul_comm]

theorem setIntegral_law (D : ValueDist) (γ : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, γ x ∂D.law = ∫ x in s, γ x * D.f x := by
  rw [← integral_indicator hs, integral_law, ← integral_indicator hs]
  congr 1; ext x
  by_cases h : x ∈ s <;> simp [h]

/-- `E[γ(X)] = ∫₀^ω γ(x) f(x) dx`, over the interior of the support. -/
theorem integral_law_openSupport (D : ValueDist) (γ : ℝ → ℝ) :
    ∫ x, γ x ∂D.law = ∫ x in openSupport D.ω, γ x * D.f x := by
  rw [← D.setIntegral_law γ (measurableSet_openSupport _),
    Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport]

theorem lintegral_law (D : ValueDist) {γ : ℝ → ENNReal} (hγ : AEMeasurable γ volume) :
    ∫⁻ x, γ x ∂D.law = ∫⁻ x in openSupport D.ω, ENNReal.ofReal (D.f x) * γ x := by
  rw [← Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport, law,
    restrict_withDensity (measurableSet_openSupport _),
    lintegral_withDensity_eq_lintegral_mul₀ D.f_aemeasurable.ennreal_ofReal.restrict hγ.restrict]
  rfl

/-- The expectation `E[X]` (Krishna, p. 269). -/
noncomputable def mean (D : ValueDist) : ℝ := ∫ x, x ∂D.law

theorem mean_eq (D : ValueDist) : D.mean = ∫ x in openSupport D.ω, x * D.f x :=
  D.integral_law_openSupport _

/-- With a finite upper end every function bounded on the support is integrable; in particular
the mean is finite. -/
theorem integrable_of_bounded (D : ValueDist) {γ : ℝ → ℝ} (hm : AEStronglyMeasurable γ D.law)
    {C : ℝ} (hC : ∀ x ∈ openSupport D.ω, |γ x| ≤ C) : Integrable γ D.law := by
  have := D.isProbabilityMeasure_law
  exact Integrable.of_bound hm C (D.ae_mem_openSupport.mono fun x hx => hC x hx)

theorem integrable_id_of_finite (D : ValueDist) (h : D.ω < ⊤) :
    Integrable (fun x => x) D.law := by
  obtain ⟨w, h1, -⟩ := EReal.lt_iff_exists_real_btwn.mp h
  refine D.integrable_of_bounded aestronglyMeasurable_id (C := w) fun x hx => ?_
  rw [abs_of_pos hx.1]
  exact (EReal.coe_lt_coe_iff.mp (hx.2.trans h1)).le

/-- `∫₀ˣ t f(t) dt` exists for every `x`, whether or not the mean is finite. -/
theorem intervalIntegrable_id_mul_f (D : ValueDist) (a b : ℝ) :
    IntervalIntegrable (fun t => t * D.f t) volume a b :=
  (D.f_int.intervalIntegrable).continuousOn_mul continuousOn_id

/-- The expectation of a nonnegative value as the integral of the tail, in `[0, ∞]`:
`E[X] = ∫₀^ω (1 - F(t)) dt`. -/
theorem lintegral_id_eq_tail (D : ValueDist) :
    ∫⁻ x, ENNReal.ofReal x ∂D.law = ∫⁻ t in openSupport D.ω, ENNReal.ofReal (1 - D.F t) := by
  rw [lintegral_eq_lintegral_meas_lt D.law
    (D.ae_mem_openSupport.mono fun x hx => hx.1.le) aemeasurable_id]
  have h : ∀ t : ℝ, D.law {a : ℝ | t < a} = ENNReal.ofReal (1 - D.F t) := D.law_Ioi
  simp_rw [h]
  rw [← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator (measurableSet_openSupport _)]
  congr 1; ext x
  by_cases hx : x ∈ openSupport D.ω
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ioi.mpr hx.1)]
  · rw [Set.indicator_of_notMem hx]
    refine Set.indicator_apply_eq_zero.mpr fun h0 => ?_
    have hω : D.ω ≤ x := not_lt.mp fun hn => hx ⟨h0, hn⟩
    rw [D.F_eq_one hω, sub_self, ENNReal.ofReal_zero]

/-- `E[X] = ∫₀^ω (1 - F(t)) dt`; both sides are `0` by convention when `E[X] = ∞`. -/
theorem mean_eq_integral_tail (D : ValueDist) :
    D.mean = ∫ t in openSupport D.ω, (1 - D.F t) := by
  rw [mean, integral_eq_lintegral_of_nonneg_ae
      (D.ae_mem_openSupport.mono fun x hx => hx.1.le) aestronglyMeasurable_id,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t => sub_nonneg.mpr (D.F_le_one t))
      (continuous_const.sub D.F_continuous).aestronglyMeasurable, D.lintegral_id_eq_tail]

/-! ## Conditional expectation given `X < x`, and (A.2) -/

/-- **p. 270** (Krishna). The conditional expectation `E[γ(X) | X < x]`. -/
noncomputable def condBelow (D : ValueDist) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / D.F x * ∫ t in (0 : ℝ)..x, γ t * D.f t

/-- **p. 270** (Krishna). The conditional expectation `E[X | X < x]`. -/
noncomputable def condMeanBelow (D : ValueDist) (x : ℝ) : ℝ :=
  1 / D.F x * ∫ t in (0 : ℝ)..x, t * D.f t

theorem setIntegral_law_Iio (D : ValueDist) (γ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Set.Iio x, γ t ∂D.law = ∫ t in (0 : ℝ)..x, γ t * D.f t := by
  have h : ∫ t in Set.Iio x, γ t ∂D.law = ∫ t in Set.Ioo 0 x, γ t ∂D.law := by
    refine setIntegral_congr_set ?_
    filter_upwards [D.ae_mem_openSupport] with t ht
    exact propext ⟨fun h => ⟨ht.1, h⟩, fun h => h.2⟩
  rw [h, D.setIntegral_law γ measurableSet_Ioo, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo]

/-- The formula of p. 270 is the expectation under the law conditioned on the event `X < x`. -/
theorem condBelow_eq_cond (D : ValueDist) (γ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    D.condBelow γ x = ∫ t, γ t ∂(ProbabilityTheory.cond D.law (Set.Iio x)) := by
  have := D.isProbabilityMeasure_law
  rw [ProbabilityTheory.cond, integral_smul_measure, D.setIntegral_law_Iio γ hx, condBelow,
    ENNReal.toReal_inv, ← measureReal_def, law_real_Iio, one_div, smul_eq_mul]

theorem condMeanBelow_eq_cond (D : ValueDist) {x : ℝ} (hx : 0 ≤ x) :
    D.condMeanBelow x = ∫ t, t ∂(ProbabilityTheory.cond D.law (Set.Iio x)) :=
  D.condBelow_eq_cond (fun t => t) hx

theorem F_mul_condMeanBelow (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    D.F x * D.condMeanBelow x = ∫ t in (0 : ℝ)..x, t * D.f t := by
  rw [condMeanBelow, ← mul_assoc, mul_one_div_cancel (D.F_pos hx).ne', one_mul]

/-- Integration by parts behind (A.2): `∫₀ˣ t f(t) dt = x F(x) - ∫₀ˣ F(t) dt` for `x ≥ 0`. -/
theorem integral_id_mul_f (D : ValueDist) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, t * D.f t = x * D.F x - ∫ t in (0 : ℝ)..x, D.F t := by
  have hc : Continuous fun t => t * D.F t - ∫ s in (0 : ℝ)..t, D.F s :=
    (continuous_id.mul D.F_continuous).sub (intervalIntegral.continuous_primitive
      (fun a b => D.F_continuous.intervalIntegrable a b) 0)
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => t * D.F t - ∫ s in (0 : ℝ)..t, D.F s) (fun t => t * D.f t) hx
    (Set.countable_singleton D.ω.toReal) hc.continuousOn (fun t ht => ?_)
    (D.intervalIntegrable_id_mul_f 0 x)
  · simpa using h
  · have h1 := D.hasDerivAt_F_of_ne ht.1.1 (fun h => ht.2 (by rw [← h]; simp))
    have h2 := (D.F_continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    exact (((hasDerivAt_id t).mul h1).sub h2).congr_deriv (by simp only [id_eq]; ring)

/-- **(A.2)** (Krishna, p. 270). `F(x) E[X | X < x] = ∫₀ˣ t f(t) dt = x F(x) - ∫₀ˣ F(t) dt`. -/
theorem equation_A_2 (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    D.F x * D.condMeanBelow x = ∫ t in (0 : ℝ)..x, t * D.f t ∧
      D.F x * D.condMeanBelow x = x * D.F x - ∫ t in (0 : ℝ)..x, D.F t := by
  rw [D.F_mul_condMeanBelow hx]
  exact ⟨rfl, D.integral_id_mul_f hx.le⟩

/-- **Figure A.1** (Krishna, p. 270). `F(x) E[X | X < x]` is the area above the curve `F` and below
the height `F(x)`, between `0` and `x`. -/
theorem figure_A_1 (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    volume (regionBetween D.F (fun _ => D.F x) (Set.Ioc 0 x)) =
      ENNReal.ofReal (D.F x * D.condMeanBelow x) := by
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral D.F_continuous.integrableOn_Ioc
    continuous_const.integrableOn_Ioc measurableSet_Ioc fun t ht => D.F_mono ht.2,
    (D.equation_A_2 hx).2, ← intervalIntegral.integral_of_le hx.le]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (D.F_continuous.intervalIntegrable _ _)]
  simp

/-- `E[X | X < x] = x - ∫₀ˣ F(t)/F(x) dt`, the form of (A.2) used for equilibrium bids. -/
theorem condMeanBelow_eq (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    D.condMeanBelow x = x - ∫ t in (0 : ℝ)..x, D.F t / D.F x := by
  have h := (D.equation_A_2 hx).2
  have hF := (D.F_pos hx).ne'
  rw [intervalIntegral.integral_div, eq_sub_iff_add_eq]
  field_simp
  linarith

/-- The conditional expectation given `X < x` lies strictly between `0` and `x`. -/
theorem condMeanBelow_mem_Ioo (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    D.condMeanBelow x ∈ Set.Ioo 0 x := by
  have hF := D.F_pos hx
  constructor
  · obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    have hm : 0 < min x c := lt_min hx hc.1
    have h1 : 0 < ∫ t in (0 : ℝ)..(min x c), t * D.f t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (D.intervalIntegrable_id_mul_f _ _)
        (fun t ht => mul_pos ht.1 (D.f_pos t ht.1 ?_)) hm
      exact (EReal.coe_lt_coe_iff.mpr (ht.2.trans_le (min_le_right _ _))).trans hc.2
    have h2 : ∫ t in (0 : ℝ)..(min x c), t * D.f t ≤ ∫ t in (0 : ℝ)..x, t * D.f t := by
      refine intervalIntegral.integral_mono_interval le_rfl hm.le (min_le_left _ _) ?_
        (D.intervalIntegrable_id_mul_f _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg ht.1.le (D.f_nonneg t)
    exact mul_pos (one_div_pos.mpr hF) (h1.trans_le h2)
  · rw [D.condMeanBelow_eq hx, sub_lt_self_iff]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((D.F_continuous.div_const _).intervalIntegrable _ _)
      (fun t ht => div_pos (D.F_pos ht.1) hF) hx

/-! ## The quantile function -/

/-- The inverse of `F` on the interior of the support. -/
noncomputable def quantile (D : ValueDist) (p : ℝ) : ℝ :=
  Function.invFunOn D.F (openSupport D.ω) p

theorem exists_F_eq (D : ValueDist) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ openSupport D.ω, D.F x = p := by
  have := upperEnd_neBot D.ω_pos
  have h1 := D.F_tendsto_upperEnd.eventually (lt_mem_nhds hp.2)
  obtain ⟨b, hb, h0b, hbω⟩ :=
    (h1.and (eventually_upperEnd (x := 0) (by simpa using D.ω_pos))).exists
  obtain ⟨x, hx, hxp⟩ := intermediate_value_Ioo h0b.le D.F_continuous.continuousOn
    (show p ∈ Set.Ioo (D.F 0) (D.F b) by rw [D.F_zero]; exact ⟨hp.1, hb⟩)
  exact ⟨x, ⟨hx.1, (EReal.coe_lt_coe_iff.mpr hx.2).trans hbω⟩, hxp⟩

theorem quantile_mem (D : ValueDist) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    D.quantile p ∈ openSupport D.ω := Function.invFunOn_mem (D.exists_F_eq hp)

theorem F_quantile (D : ValueDist) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    D.F (D.quantile p) = p := Function.invFunOn_eq (D.exists_F_eq hp)

theorem F_injOn (D : ValueDist) : Set.InjOn D.F (openSupport D.ω) :=
  (D.F_strictMonoOn.mono (openSupport_subset_closedSupport _)).injOn

theorem quantile_F (D : ValueDist) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    D.quantile (D.F x) = x :=
  D.F_injOn (D.quantile_mem (D.F_mem_Ioo hx)) hx (D.F_quantile (D.F_mem_Ioo hx))

theorem quantile_strictMonoOn (D : ValueDist) :
    StrictMonoOn D.quantile (Set.Ioo 0 1) := by
  intro p hp q hq hpq
  by_contra hn
  have := D.F_mono (not_lt.mp hn)
  rw [D.F_quantile hp, D.F_quantile hq] at this
  exact absurd hpq (not_lt.mpr this)

theorem quantile_le_iff (D : ValueDist) {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ openSupport D.ω) : D.quantile p ≤ x ↔ p ≤ D.F x := by
  constructor
  · intro h
    have := D.F_mono h
    rwa [D.F_quantile hp] at this
  · intro h
    by_contra hn
    have := D.F_strictMonoOn (openSupport_subset_closedSupport _ hx)
      (openSupport_subset_closedSupport _ (D.quantile_mem hp)) (not_le.mp hn)
    rw [D.F_quantile hp] at this
    exact absurd h (not_le.mpr this)

theorem quantile_continuousOn (D : ValueDist) : ContinuousOn D.quantile (Set.Ioo 0 1) := by
  intro p hp
  refine (D.quantile_strictMonoOn.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hp)
    (mem_of_superset ((isOpen_openSupport D.ω).mem_nhds (D.quantile_mem hp))
      fun x hx => ⟨D.F x, D.F_mem_Ioo hx, D.quantile_F hx⟩)).continuousWithinAt

theorem hasDerivAt_quantile (D : ValueDist) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt D.quantile (1 / D.f (D.quantile p)) p := by
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse
    (D.quantile_continuousOn.continuousAt (isOpen_Ioo.mem_nhds hp))
    (D.hasDerivAt_F (D.quantile_mem hp)) (D.f_pos_of_mem (D.quantile_mem hp)).ne'
    (by filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using D.F_quantile hq)

/-- The probability integral transform: `F(X)` is uniform on `[0, 1]`. -/
theorem map_F_law (D : ValueDist) :
    D.law.map D.F = volume.restrict (Set.Icc 0 1) := by
  have := D.isProbabilityMeasure_law
  have hm := D.F_continuous.measurable
  have hpm : IsProbabilityMeasure (D.law.map D.F) :=
    inferInstance
  refine Measure.ext_of_Iic _ _ fun p => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases le_or_gt p 0 with h0 | h0
  · have h1 : D.law (D.F ⁻¹' Set.Iic p) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [D.ae_mem_openSupport] with x hx h
      exact absurd (D.F_pos hx.1) (not_lt.mpr ((Set.mem_Iic.mp h).trans h0))
    have h2 : volume (Set.Iic p ∩ Set.Icc 0 1) = 0 := by
      refine measure_mono_null (t := {0}) (fun x hx => ?_) (measure_singleton _)
      exact le_antisymm ((Set.mem_Iic.mp hx.1).trans h0) hx.2.1
    rw [h1, h2]
  rcases lt_or_ge p 1 with h1 | h1
  · have e1 : D.law (D.F ⁻¹' Set.Iic p) = D.law (Set.Iic (D.quantile p)) := by
      refine measure_congr ?_
      filter_upwards [D.ae_mem_openSupport] with x hx
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hn
        have := D.F_strictMonoOn (openSupport_subset_closedSupport _ (D.quantile_mem ⟨h0, h1⟩))
          (openSupport_subset_closedSupport _ hx) (not_le.mp hn)
        rw [D.F_quantile ⟨h0, h1⟩] at this
        exact absurd h (not_le.mpr this)
      · have := D.F_mono h
        rwa [D.F_quantile ⟨h0, h1⟩] at this
    have e2 : Set.Iic p ∩ Set.Icc 0 1 = Set.Icc 0 p := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h1.le⟩⟩
    rw [e1, law_Iic, D.F_quantile ⟨h0, h1⟩, e2, Real.volume_Icc, sub_zero]
  · have e1 : D.F ⁻¹' Set.Iic p = Set.univ :=
      Set.eq_univ_of_forall fun x => (D.F_le_one x).trans h1
    have e2 : Set.Iic p ∩ Set.Icc 0 1 = Set.Icc 0 1 :=
      Set.inter_eq_right.mpr fun x hx => hx.2.trans h1
    rw [e1, measure_univ, e2, Real.volume_Icc]; simp

/-- The law of a quantile at a uniform random variable is the distribution itself. -/
theorem map_quantile (D : ValueDist) :
    (volume.restrict (Set.Icc 0 1)).map D.quantile = D.law ∧
      AEMeasurable D.quantile (volume.restrict (Set.Icc 0 1)) := by
  have hm : AEMeasurable D.quantile (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact D.quantile_continuousOn.aemeasurable measurableSet_Ioo
  refine ⟨?_, hm⟩
  rw [← D.map_F_law] at hm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm D.F_continuous.measurable.aemeasurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [D.ae_mem_openSupport] with x hx using D.quantile_F hx

/-! ## Building a distribution from its distribution function -/

/-- A continuous distribution given by a function `Φ` on `(0, ω)` with positive continuous
derivative `φ`, tending to `0` at `0` and to `1` at `ω`: the density integrates to one. -/
theorem ofCDF_aux {ω : EReal} (hω : 0 < ω) {Φ φ : ℝ → ℝ}
    (hd : ∀ x ∈ openSupport ω, HasDerivAt Φ (φ x) x) (hpos : ∀ x ∈ openSupport ω, 0 ≤ φ x)
    (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto Φ (upperEnd ω) (𝓝 1)) :
    IntegrableOn φ (openSupport ω) ∧ ∫ x in openSupport ω, φ x = 1 := by
  obtain ⟨c, hc⟩ := openSupport_nonempty hω
  obtain ⟨a, -, ha, ha0⟩ := exists_seq_strictAnti_tendsto' hc.1
  obtain ⟨b, hb, hbω⟩ := exists_seq_upperEnd hω hc.2
  have hcov : AECover (volume.restrict (openSupport ω)) atTop fun n => Set.Ioc (a n) (b n) :=
    aecover_openSupport ha0 hbω
  have hab (n : ℕ) : a n ≤ b n := ((ha n).2.trans (hb n).1).le
  have hsub (n : ℕ) : Set.Icc (a n) (b n) ⊆ openSupport ω := fun t ht =>
    ⟨(ha n).1.trans_le ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt (hb n).2⟩
  have hcont (n : ℕ) : ContinuousOn Φ (Set.Icc (a n) (b n)) := fun t ht =>
    (hd t (hsub n ht)).continuousAt.continuousWithinAt
  have hi (n : ℕ) : IntegrableOn φ (Set.Ioc (a n) (b n)) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (hcont n)
      (fun t ht => hd t (hsub n (Set.Ioo_subset_Icc_self ht)))
      (fun t ht => hpos t (hsub n (Set.Ioo_subset_Icc_self ht)))
  have hval (n : ℕ) : ∫ t in Set.Ioc (a n) (b n), φ t ∂(volume.restrict (openSupport ω)) =
      Φ (b n) - Φ (a n) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr
      (Set.Ioc_subset_Icc_self.trans (hsub n)), ← intervalIntegral.integral_of_le (hab n)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab n) (hcont n)
      (fun t ht => hd t (hsub n (Set.Ioo_subset_Icc_self ht)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mpr (hi n))
  have hnn : ∀ᵐ x ∂(volume.restrict (openSupport ω)), 0 ≤ φ x :=
    (ae_restrict_mem (measurableSet_openSupport ω)).mono hpos
  have hlim : Tendsto (fun n => ∫ t in Set.Ioc (a n) (b n), φ t
      ∂(volume.restrict (openSupport ω))) atTop (𝓝 1) := by
    simp_rw [hval]
    have h0' : Tendsto (fun n => Φ (a n)) atTop (𝓝 0) := h0.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha0, Eventually.of_forall fun n => (ha n).1⟩)
    simpa using (h1.comp hbω).sub h0'
  exact ⟨hcov.integrable_of_integral_tendsto_of_nonneg_ae 1
      (fun n => (hi n).mono_measure Measure.restrict_le_self) hnn hlim,
    hcov.integral_eq_of_tendsto_of_nonneg_ae 1 hnn
      (fun n => (hi n).mono_measure Measure.restrict_le_self) hlim⟩

/-- A continuous distribution given by a function `Φ` on `(0, ω)` with positive continuous
derivative `φ`, tending to `0` at `0` and to `1` at `ω`. -/
noncomputable def ofCDF (ω : EReal) (hω : 0 < ω) (Φ φ : ℝ → ℝ)
    (hd : ∀ x ∈ openSupport ω, HasDerivAt Φ (φ x) x) (hpos : ∀ x ∈ openSupport ω, 0 < φ x)
    (hcont : ContinuousOn φ (openSupport ω))
    (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto Φ (upperEnd ω) (𝓝 1)) : ValueDist where
  ω := ω
  f := (openSupport ω).indicator φ
  ω_pos := hω
  f_nonneg := Set.indicator_nonneg fun x hx => (hpos x hx).le
  f_pos := fun x h1 h2 => by
    have hx : x ∈ openSupport ω := ⟨h1, h2⟩
    rw [Set.indicator_of_mem hx]; exact hpos x hx
  f_zero := fun x hx => by
    refine Set.indicator_of_notMem (fun h => ?_) _
    rcases hx with hx | hx
    · exact absurd h.1 (not_lt.mpr hx.le)
    · exact absurd h.2 (not_lt.mpr hx.le)
  f_cont := hcont.congr fun x hx => Set.indicator_of_mem hx _
  f_int := (integrable_indicator_iff (measurableSet_openSupport ω)).mpr
    (ofCDF_aux hω hd (fun x hx => (hpos x hx).le) h0 h1).1
  f_one := by
    rw [integral_indicator (measurableSet_openSupport ω)]
    exact (ofCDF_aux hω hd (fun x hx => (hpos x hx).le) h0 h1).2

/-- If a function has the derivative of `F` on the interior and tends to `0` at `0`, it is `F`
there. -/
theorem F_eq_of_hasDerivAt (D : ValueDist) {Φ : ℝ → ℝ}
    (hd : ∀ x ∈ openSupport D.ω, HasDerivAt Φ (D.f x) x) (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 0))
    {x : ℝ} (hx : x ∈ openSupport D.ω) : D.F x = Φ x := by
  have hsub : ∀ y ∈ openSupport D.ω, Φ y - D.F y = Φ x - D.F x := fun y hy => by
    refine (openSupport_convex D.ω).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun y => Φ y - D.F y) (fun z hz => ?_) (fun z hz => ?_) hy hx
    · exact ((hd z hz).sub (D.hasDerivAt_F hz)).differentiableAt.differentiableWithinAt
    · have h := ((hd z hz).sub (D.hasDerivAt_F hz)).hasFDerivAt.hasFDerivWithinAt
        (s := openSupport D.ω)
      change fderivWithin ℝ (Φ - D.F) (openSupport D.ω) z = 0
      rw [h.fderivWithin ((isOpen_openSupport D.ω).uniqueDiffWithinAt hz)]
      ext; simp
  have hlim : Tendsto (fun y => Φ y - D.F y) (𝓝[>] 0) (𝓝 (Φ x - D.F x)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    filter_upwards [Ioo_mem_nhdsGT hc.1] with y hy
    exact (hsub y ⟨hy.1, (EReal.coe_lt_coe_iff.mpr hy.2).trans hc.2⟩).symm
  have := tendsto_nhds_unique hlim (h0.sub D.F_tendsto_zero)
  linarith

variable {ω : EReal} {hω : 0 < ω} {Φ φ : ℝ → ℝ}

/-- The density of the distribution built by `ofCDF`. -/
theorem ofCDF_f (hd : ∀ x ∈ openSupport ω, HasDerivAt Φ (φ x) x)
    (hpos : ∀ x ∈ openSupport ω, 0 < φ x) (hcont : ContinuousOn φ (openSupport ω))
    (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto Φ (upperEnd ω) (𝓝 1)) {x : ℝ}
    (hx : x ∈ openSupport ω) : (ofCDF ω hω Φ φ hd hpos hcont h0 h1).f x = φ x :=
  Set.indicator_of_mem hx _

/-- The distribution function of the distribution built by `ofCDF`. -/
theorem ofCDF_F (hd : ∀ x ∈ openSupport ω, HasDerivAt Φ (φ x) x)
    (hpos : ∀ x ∈ openSupport ω, 0 < φ x) (hcont : ContinuousOn φ (openSupport ω))
    (h0 : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto Φ (upperEnd ω) (𝓝 1)) {x : ℝ}
    (hx : x ∈ openSupport ω) : (ofCDF ω hω Φ φ hd hpos hcont h0 h1).F x = Φ x :=
  F_eq_of_hasDerivAt _ (fun y hy => by
    rw [ofCDF_f hd hpos hcont h0 h1 hy]; exact hd y hy) h0 hx

end ValueDist

end Krishna.Foundations
