import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.CDF
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Basic
import MWGChoiceUnderUncertainty.Strassen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.SupClosed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Covariance
import MWGSimultaneousMoveGames.Dominance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import MWGSimultaneousMoveGames.Bayesian
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Continuous distributions on `[0, ω]`

The distributions of Krishna, *Auction Theory*, Appendix A, pp. 269-270: a density on `[0, ω]`,
with `ω = ∞` allowed, that is continuous and positive on the interior of the support. The book
also takes the density to be continuous at the endpoints. That is not required here, because the
book's own examples include `F(x) = x ^ a` with `0 < a < 1`.
-/

open MeasureTheory

namespace Krishna.Foundations

/-- Krishna, Appendix A, p. 269: a distribution with density `f` and support `[0, ω]`, where
`ω = ⊤` is allowed. The density is continuous and positive on the interior of the support and
vanishes outside the closed support. -/
structure ValueDist where
  ω : EReal
  f : ℝ → ℝ
  ω_pos : 0 < ω
  f_nonneg : ∀ x, 0 ≤ f x
  f_pos : ∀ x : ℝ, 0 < x → (x : EReal) < ω → 0 < f x
  f_zero : ∀ x : ℝ, x < 0 ∨ ω < (x : EReal) → f x = 0
  f_cont : ContinuousOn f {x : ℝ | 0 < x ∧ (x : EReal) < ω}
  f_int : Integrable f
  f_one : ∫ x, f x = 1

/-- Krishna, p. 269: the law of a random variable with distribution `D`. -/
noncomputable def ValueDist.law (D : ValueDist) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (D.f x)

/-- Krishna, (A.1), p. 269: the cumulative distribution function. -/
noncomputable def ValueDist.F (D : ValueDist) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, D.f t

/-- The law of a value distribution is a probability measure. -/
theorem ValueDist.isProbabilityMeasure_law (D : ValueDist) : IsProbabilityMeasure D.law := by
  refine ⟨?_⟩
  rw [ValueDist.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal D.f_int (Filter.Eventually.of_forall D.f_nonneg),
    D.f_one, ENNReal.ofReal_one]

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniform, power and exponential distributions

The distributions used in the examples of Krishna, *Auction Theory*: the uniform distribution on
`[0, w]`, the power distribution `F(x) = x ^ a` on `[0, 1]` for every `a > 0`, and the exponential
distribution on `[0, ∞)` (p. 271), with their densities, distribution functions and means.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

namespace ValueDist

/-! ## The uniform distribution -/

/-- The uniform distribution on `[0, w]`. -/
noncomputable def uniformDist (w : ℝ) (hw : 0 < w) : ValueDist :=
  ofCDF (w : EReal) (by exact_mod_cast hw) (fun x => x / w) (fun _ => 1 / w)
    (fun x _ => (hasDerivAt_id x).div_const w) (fun _ _ => one_div_pos.mpr hw)
    continuousOn_const
    (by
      have h : Continuous fun x : ℝ => x / w := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by
      have h : Continuous fun x : ℝ => x / w := by fun_prop
      rw [upperEnd_coe]
      simpa [hw.ne'] using (h.tendsto w).mono_left nhdsWithin_le_nhds)

@[simp] theorem uniformDist_ω (w : ℝ) (hw : 0 < w) : (uniformDist w hw).ω = w := rfl

theorem uniformDist_f {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioo 0 w) :
    (uniformDist w hw).f x = 1 / w := by
  change (openSupport (w : EReal)).indicator (fun _ => 1 / w) x = 1 / w
  rw [openSupport_coe, Set.indicator_of_mem hx]

theorem uniformDist_F {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    (uniformDist w hw).F x = x / w := by
  rcases hx.1.eq_or_lt with h | h0
  · rw [← h, F_zero, zero_div]
  rcases hx.2.eq_or_lt with h | h1
  · rw [h, F_eq_one _ le_rfl, div_self hw.ne']
  · refine F_eq_of_hasDerivAt (uniformDist w hw) (Φ := fun x => x / w) (fun y hy => ?_) ?_
      ⟨h0, EReal.coe_lt_coe_iff.mpr h1⟩
    · rw [uniformDist_ω, openSupport_coe] at hy
      rw [uniformDist_f hw hy]
      exact (hasDerivAt_id y).div_const w
    · have h : Continuous fun x : ℝ => x / w := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

theorem uniformDist_mean {w : ℝ} (hw : 0 < w) : (uniformDist w hw).mean = w / 2 := by
  rw [mean_eq, uniformDist_ω, openSupport_coe,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => x * (1 / w))
      (fun x hx => by simp only [uniformDist_f hw hx]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw.le,
    intervalIntegral.integral_mul_const, integral_id]
  field_simp
  ring

/-- `E[X | X < x] = x / 2` for the uniform distribution. -/
theorem uniformDist_condMeanBelow {w : ℝ} (hw : 0 < w) {x : ℝ} (hx : x ∈ Set.Ioc 0 w) :
    (uniformDist w hw).condMeanBelow x = x / 2 := by
  have h : ∫ t in (0 : ℝ)..x, (uniformDist w hw).F t = ∫ t in (0 : ℝ)..x, t / w :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx.1.le] at ht
      exact uniformDist_F hw ⟨ht.1, ht.2.trans hx.2⟩
  have h2 := (equation_A_2 (uniformDist w hw) hx.1).2
  rw [h, uniformDist_F hw ⟨hx.1.le, hx.2⟩, intervalIntegral.integral_div, integral_id] at h2
  have := hx.1.ne'
  field_simp at h2
  apply mul_left_cancel₀ this
  linarith

/-! ## The power distributions -/

/-- The distribution `F(x) = x ^ a` on `[0, 1]`, for any `a > 0`. -/
noncomputable def powerDist (a : ℝ) (ha : 0 < a) : ValueDist :=
  ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos) (fun x => x ^ a)
    (fun x => a * x ^ (a - 1))
    (fun _ hx => Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun _ hx => mul_pos ha (Real.rpow_pos_of_pos hx.1 _))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl hx.1.ne'))
    (by
      have h := (Real.continuous_rpow_const ha.le).tendsto 0
      rw [Real.zero_rpow ha.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds)
    (by
      have h := (Real.continuous_rpow_const ha.le).tendsto 1
      rw [Real.one_rpow] at h
      rw [upperEnd_coe]
      exact h.mono_left nhdsWithin_le_nhds)

@[simp] theorem powerDist_ω (a : ℝ) (ha : 0 < a) : (powerDist a ha).ω = ((1 : ℝ) : EReal) := rfl

theorem powerDist_f {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (powerDist a ha).f x = a * x ^ (a - 1) := by
  change (openSupport ((1 : ℝ) : EReal)).indicator (fun x => a * x ^ (a - 1)) x = _
  rw [openSupport_coe, Set.indicator_of_mem hx]

theorem powerDist_F {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (powerDist a ha).F x = x ^ a := by
  rcases hx.1.eq_or_lt with h | h0
  · rw [← h, F_zero, Real.zero_rpow ha.ne']
  rcases hx.2.eq_or_lt with h | h1
  · rw [h, F_eq_one _ le_rfl, Real.one_rpow]
  · refine F_eq_of_hasDerivAt (powerDist a ha) (Φ := fun x => x ^ a) (fun y hy => ?_) ?_
      ⟨h0, EReal.coe_lt_coe_iff.mpr h1⟩
    · rw [powerDist_ω, openSupport_coe] at hy
      rw [powerDist_f ha hy]
      exact Real.hasDerivAt_rpow_const (Or.inl hy.1.ne')
    · have h := (Real.continuous_rpow_const ha.le).tendsto 0
      rw [Real.zero_rpow ha.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds

theorem powerDist_mean {a : ℝ} (ha : 0 < a) : (powerDist a ha).mean = a / (a + 1) := by
  rw [mean_eq, powerDist_ω, openSupport_coe,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => a * x ^ a) (fun x hx => ?_),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith)]
  · ring
  · simp only [powerDist_f ha hx]
    rw [Real.rpow_sub_one hx.1.ne']
    have := hx.1.ne'
    field_simp

/-- `E[X | X < x] = a x / (a + 1)` for `F(x) = x ^ a`. -/
theorem powerDist_condMeanBelow {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    (powerDist a ha).condMeanBelow x = a / (a + 1) * x := by
  have h : ∫ t in (0 : ℝ)..x, (powerDist a ha).F t = ∫ t in (0 : ℝ)..x, t ^ a :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hx.1.le] at ht
      exact powerDist_F ha ⟨ht.1, ht.2.trans hx.2⟩
  have h2 := (equation_A_2 (powerDist a ha) hx.1).2
  rw [h, powerDist_F ha ⟨hx.1.le, hx.2⟩, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.rpow_add_one hx.1.ne'] at h2
  have h3 := (Real.rpow_pos_of_pos hx.1 a).ne'
  have h4 : a + 1 ≠ 0 := by linarith
  apply mul_left_cancel₀ h3
  rw [h2]
  field_simp
  ring

/-! ## The exponential distribution -/

/-- **p. 271** (Krishna). The exponential distribution with parameter `r > 0`. -/
noncomputable def expDist (r : ℝ) (hr : 0 < r) : ValueDist :=
  ofCDF ⊤ (by simp) (fun x => 1 - Real.exp (-(r * x))) (fun x => r * Real.exp (-(r * x)))
    (fun x _ => (((hasDerivAt_id x).const_mul r).fun_neg.exp.const_sub 1).congr_deriv (by
      simp only [id_eq]; ring))
    (fun _ _ => mul_pos hr (Real.exp_pos _)) (by fun_prop)
    (by
      have h : Continuous fun x : ℝ => 1 - Real.exp (-(r * x)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds)
    (by
      rw [upperEnd_top]
      have h : Tendsto (fun x : ℝ => Real.exp (-(r * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
      simpa using h.const_sub 1)

@[simp] theorem expDist_ω (r : ℝ) (hr : 0 < r) : (expDist r hr).ω = ⊤ := rfl

theorem expDist_f {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    (expDist r hr).f x = r * Real.exp (-(r * x)) := by
  change (openSupport ⊤).indicator (fun x => r * Real.exp (-(r * x))) x = _
  rw [openSupport_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]

/-- **p. 271** (Krishna). `F(x) = 1 - exp(-r x)` for the exponential distribution. -/
theorem expDist_F {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expDist r hr).F x = 1 - Real.exp (-(r * x)) := by
  rcases hx.eq_or_lt with h | h0
  · rw [← h, F_zero]; simp
  · refine F_eq_of_hasDerivAt _ (Φ := fun x => 1 - Real.exp (-(r * x))) (fun y hy => ?_) ?_
      ⟨h0, EReal.coe_lt_top x⟩
    · rw [expDist_f hr hy.1]
      exact (((hasDerivAt_id y).const_mul r).fun_neg.exp.const_sub 1).congr_deriv (by
        simp only [id_eq]; ring)
    · have h : Continuous fun x : ℝ => 1 - Real.exp (-(r * x)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

end ValueDist

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A hazard rate that does not tend to infinity at a finite upper end

Krishna, *Auction Theory*, p. 271, remarks that the hazard rate tends to infinity at `ω`. The
exponential distribution refutes this for `ω = ∞` (`hazardRate_tendsto_printed_false`). Here
`ω = 1` and the density extends to a continuous function on `[0, 1]`, as the book assumes: with
`u = 1 / (1 - x)`, the hazard rate is `1 + u² (1 + sin u)`, which equals `1` whenever
`sin u = -1`, hence arbitrarily close to `x = 1`.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

/-- The hazard rate `1 + u² (1 + sin u)`, `u = 1 / (1 - x)`. -/
noncomputable def oscHazard (x : ℝ) : ℝ :=
  1 + ((1 - x)⁻¹) ^ 2 * (1 + Real.sin (1 - x)⁻¹)

/-- An antiderivative of `oscHazard`. -/
noncomputable def oscPrimitive (x : ℝ) : ℝ := x + (1 - x)⁻¹ - Real.cos (1 - x)⁻¹

theorem oscHazard_ge_one (x : ℝ) : 1 ≤ oscHazard x := by
  have h1 := Real.neg_one_le_sin (1 - x)⁻¹
  have h2 : 0 ≤ ((1 - x)⁻¹) ^ 2 * (1 + Real.sin (1 - x)⁻¹) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  unfold oscHazard; linarith

theorem oscHazard_continuousOn : ContinuousOn oscHazard (Set.Iio 1) := by
  have h : ContinuousOn (fun x : ℝ => (1 - x)⁻¹) (Set.Iio 1) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun x hx => (sub_pos.mpr hx).ne'
  exact continuousOn_const.add ((h.pow 2).mul
    (continuousOn_const.add (Real.continuous_sin.comp_continuousOn h)))

theorem hasDerivAt_oscPrimitive {x : ℝ} (hx : x < 1) :
    HasDerivAt oscPrimitive (oscHazard x) x := by
  have h0 : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have h1 : HasDerivAt (fun x : ℝ => (1 - x)⁻¹) (((1 - x)⁻¹) ^ 2) x :=
    (((hasDerivAt_id x).const_sub 1).fun_inv h0).congr_deriv (by simp [inv_pow])
  exact (((hasDerivAt_id x).add h1).sub h1.cos).congr_deriv (by unfold oscHazard; ring)

theorem oscHazard_integral {x : ℝ} (h0 : 0 ≤ x) (hx : x < 1) :
    IntervalIntegrable oscHazard volume 0 x ∧
      ∫ t in (0 : ℝ)..x, oscHazard t = oscPrimitive x - oscPrimitive 0 := by
  have hsub : Set.uIcc 0 x ⊆ Set.Iio 1 := by
    rw [Set.uIcc_of_le h0]; exact fun t ht => ht.2.trans_lt hx
  have hi : IntervalIntegrable oscHazard volume 0 x :=
    (oscHazard_continuousOn.mono hsub).intervalIntegrable
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_oscPrimitive (hsub ht)) hi⟩

theorem tendsto_inv_one_sub : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h : Continuous fun x : ℝ => 1 - x := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (Set.mem_Iio.mp hx)

theorem oscPrimitive_ge {x : ℝ} (h0 : 0 ≤ x) : (1 - x)⁻¹ - 3 ≤ oscPrimitive x - oscPrimitive 0 := by
  have h1 := Real.cos_le_one (1 - x)⁻¹
  have h2 := Real.neg_one_le_cos (1 - (0 : ℝ))⁻¹
  unfold oscPrimitive
  norm_num at h2 ⊢
  linarith

/-- **p. 271** (Krishna). The printed remark "as `x → ω`, `λ(x) → ∞`" is false also for a finite
upper end and a density that extends continuously to the closed support `[0, 1]`: the hazard
rate of this distribution equals `1` arbitrarily close to `1`. -/
theorem hazardRate_tendsto_printed_false_finite :
    ∃ D : ValueDist, D.ω = ((1 : ℝ) : EReal) ∧
      (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧ ∀ x ∈ Set.Ioo 0 1, D.f x = g x) ∧
      (∃ᶠ x in 𝓝[<] (1 : ℝ), D.hazardRate x = 1) ∧
      ¬ Tendsto D.hazardRate (upperEnd D.ω) atTop := by
  have hS : openSupport ((1 : ℝ) : EReal) = Set.Ioo 0 1 := openSupport_coe 1
  have hdiv : Tendsto (fun x => ∫ t in (0 : ℝ)..x, oscHazard t) (𝓝[<] 1) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-3) tendsto_inv_one_sub)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    rw [(oscHazard_integral hx.1.le hx.2).2]
    exact oscPrimitive_ge hx.1.le
  obtain ⟨D, hω, hD⟩ := ValueDist.exists_dist_of_hazardRate (ω := ((1 : ℝ) : EReal))
    (by exact_mod_cast one_pos) (lam := oscHazard)
    (by rw [hS]; exact oscHazard_continuousOn.mono fun x hx => hx.2)
    (fun x _ => zero_lt_one.trans_le (oscHazard_ge_one x))
    (fun x hx => by rw [hS] at hx; exact (oscHazard_integral hx.1.le hx.2).1)
    (by rw [upperEnd_coe]; exact hdiv)
  rw [hS] at hD
  have hfreq : ∃ᶠ x in 𝓝[<] (1 : ℝ), D.hazardRate x = 1 := by
    set y : ℕ → ℝ := fun n => 3 * Real.pi / 2 + (n + 1 : ℕ) * (2 * Real.pi) with hy
    have hy1 : ∀ n, 1 < y n := fun n => by
      have := Real.two_le_pi
      have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by positivity
      simp only [hy]; linarith
    have hyt : Tendsto y atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1)).atTop_mul_const (by positivity))
    have hx : Tendsto (fun n => 1 - (y n)⁻¹) atTop (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_inv_atTop_zero.comp hyt).const_sub 1
      · exact sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans (hy1 n)))
    refine hx.frequently (Eventually.of_forall fun n => ?_).frequently
    have hy0 := zero_lt_one.trans (hy1 n)
    rw [(hD _ ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ (hy1 n)), sub_lt_self _ (inv_pos.mpr hy0)⟩).1]
    have hsin : Real.sin (y n) = -1 := by
      simp only [hy]
      rw [Real.sin_add_nat_mul_two_pi, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    unfold oscHazard
    rw [sub_sub_cancel, inv_inv, hsin]
    norm_num
  refine ⟨D, hω, ?_, hfreq, fun h => ?_⟩
  · -- the continuous extension of the density, with value `0` at `1`
    set g : ℝ → ℝ := fun x => oscHazard x * Real.exp (-(oscPrimitive x - oscPrimitive 0)) with hg
    have hg1 : Tendsto g (𝓝[<] 1) (𝓝 0) := by
      have hb : Tendsto (fun u : ℝ => (Real.exp 3) * (Real.exp (-u) + 2 * (u ^ 2 * Real.exp (-u))))
          atTop (𝓝 0) := by
        have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.add (h2.const_mul 2)).const_mul
          (Real.exp 3)
      refine squeeze_zero' ?_ ?_ (hb.comp tendsto_inv_one_sub)
      · exact Eventually.of_forall fun x =>
          mul_nonneg (zero_le_one.trans (oscHazard_ge_one x)) (Real.exp_pos _).le
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
        have h1 := Real.exp_le_exp.mpr (neg_le_neg (oscPrimitive_ge hx.1.le))
        have h2 : oscHazard x ≤ 1 + 2 * ((1 - x)⁻¹) ^ 2 := by
          have := Real.sin_le_one (1 - x)⁻¹
          unfold oscHazard
          nlinarith [sq_nonneg (1 - x)⁻¹]
        calc g x ≤ (1 + 2 * ((1 - x)⁻¹) ^ 2) * Real.exp (-((1 - x)⁻¹ - 3)) :=
              mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
          _ = _ := by
              rw [show -((1 - x)⁻¹ - 3) = 3 + -(1 - x)⁻¹ by ring, Real.exp_add]
              simp only [Function.comp]; ring
    have hgc : ContinuousOn g (Set.Iio 1) := by
      have hp : ContinuousOn oscPrimitive (Set.Iio 1) := fun x hx =>
        (hasDerivAt_oscPrimitive hx).continuousAt.continuousWithinAt
      exact oscHazard_continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hp.sub continuousOn_const).neg)
    refine ⟨Function.update g 1 0, ?_, fun x hx => ?_⟩
    · intro x hx
      rcases hx.2.eq_or_lt with h1 | h1
      · subst h1
        rw [continuousWithinAt_update_same]
        refine hg1.mono_left (nhdsWithin_mono _ fun t ht => ?_)
        exact lt_of_le_of_ne ht.1.2 ht.2
      · have h2 : ContinuousAt g x := hgc.continuousAt (Iio_mem_nhds h1)
        refine (h2.congr ?_).continuousWithinAt
        filter_upwards [Iio_mem_nhds h1] with t ht
        exact (Function.update_of_ne (ne_of_lt ht) _ _).symm
    · rw [Function.update_of_ne (ne_of_lt hx.2)]
      obtain ⟨h1, h2⟩ := hD x hx
      have h3 := D.one_sub_F_pos (x := x) (by rw [hω]; exact_mod_cast hx.2)
      rw [ValueDist.hazardRate, div_eq_iff h3.ne'] at h1
      rw [h1, h2, sub_sub_cancel, (oscHazard_integral hx.1.le hx.2).2]
  · rw [hω, upperEnd_coe] at h
    obtain ⟨x, h1, h2⟩ := (hfreq.and_eventually (h.eventually_gt_atTop 1)).exists
    rw [h1] at h2
    exact lt_irrefl _ h2

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Jointly distributed random variables

Krishna, *Auction Theory*, Appendix A, pp. 272-273: joint densities on `[0, ω_X] × [0, ω_Y]`,
marginal densities, independence as a product density, conditional densities, the conditional
expectation `E[Y | X = x]`, and the law of iterated expectation.

The book divides by `f_X(x)` for every `x > 0`. The integral defining `f_X(x)` is finite for
almost every `x`, and the statements about one given `x` assume it for that `x`
(`Integrable (J.f x)`). The iterated-expectation theorems need no such hypothesis. They are
proved for two arbitrary σ-finite spaces, which covers any finite number of variables, and the
conditional expectation is identified with Mathlib's.
-/

namespace Krishna.Foundations

open MeasureTheory Filter Topology

/-! ## Marginals and iterated expectations on general spaces -/

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- The conditional expectation of `γ(Y)` given `X = a` from a joint density `f`:
`∫ γ(b) f(a, b) / f_X(a) db`. -/
noncomputable def condExpDensity (ν : Measure β) (f : α → β → ℝ) (γ : β → ℝ) (a : α) : ℝ :=
  ∫ b, γ b * (f a b / ∫ b', f a b' ∂ν) ∂ν

/-- `E[γ(Y) | X = a] f_X(a) = ∫ γ(b) f(a, b) db` for almost every `a`. -/
theorem condExpDensity_mul_marginal [SFinite μ] [SFinite ν] {f : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hfi : Integrable (Function.uncurry f) (μ.prod ν)) (γ : β → ℝ) :
    ∀ᵐ a ∂μ, condExpDensity ν f γ a * ∫ b, f a b ∂ν = ∫ b, γ b * f a b ∂ν := by
  filter_upwards [hfi.prod_right_ae] with a ha
  by_cases h0 : ∫ b, f a b ∂ν = 0
  · have h1 := (integral_eq_zero_iff_of_nonneg (hf a) ha).mp h0
    rw [h0, mul_zero]
    refine (integral_eq_zero_of_ae ?_).symm
    filter_upwards [h1] with b hb
    rw [hb, Pi.zero_apply, mul_zero]
  · rw [condExpDensity, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only
    rw [mul_assoc, div_mul_cancel₀ _ h0]

/-- **p. 273** (Krishna), "extensions to an arbitrary finite number of random variables": the law
of iterated expectation for `X` and `Y` with values in arbitrary σ-finite spaces (for example
`Fin n → ℝ`), on the event `X ∈ A`. -/
theorem iterated_expectation_general [SFinite μ] [SFinite ν] {f : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hfi : Integrable (Function.uncurry f) (μ.prod ν)) {γ : β → ℝ}
    (hγ : Integrable (fun p : α × β => γ p.2 * f p.1 p.2) (μ.prod ν)) (A : Set α) :
    ∫ a in A, condExpDensity ν f γ a * (∫ b, f a b ∂ν) ∂μ =
      ∫ p in A ×ˢ Set.univ, γ p.2 * f p.1 p.2 ∂(μ.prod ν) := by
  rw [integral_congr_ae (ae_restrict_of_ae (condExpDensity_mul_marginal hf hfi γ)),
    setIntegral_prod _ hγ.integrableOn]
  simp only [Measure.restrict_univ]

/-! ## Joint densities on a rectangle -/

/-- **p. 272** (Krishna). A joint density `f` on `[0, ω_X] × [0, ω_Y]`, continuous and positive on
`(0, ω_X) × (0, ω_Y)` and zero outside the closed rectangle. -/
structure JointDist where
  ωX : EReal
  ωY : EReal
  f : ℝ → ℝ → ℝ
  ωX_pos : 0 < ωX
  ωY_pos : 0 < ωY
  f_nonneg : ∀ x y, 0 ≤ f x y
  f_pos : ∀ x y, x ∈ openSupport ωX → y ∈ openSupport ωY → 0 < f x y
  f_zero : ∀ x y, x ∉ closedSupport ωX ∨ y ∉ closedSupport ωY → f x y = 0
  f_cont : ContinuousOn (Function.uncurry f) (openSupport ωX ×ˢ openSupport ωY)
  f_int : Integrable (Function.uncurry f) (volume.prod volume)
  f_one : ∫ p, Function.uncurry f p ∂(volume.prod volume) = 1

namespace JointDist

/-- The joint law of `(X, Y)`. -/
noncomputable def law (J : JointDist) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity fun p => ENNReal.ofReal (J.f p.1 p.2)

theorem f_ofReal_aemeasurable (J : JointDist) :
    AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (J.f p.1 p.2)) (volume.prod volume) :=
  J.f_int.aemeasurable.ennreal_ofReal

theorem isProbabilityMeasure_law (J : JointDist) : IsProbabilityMeasure J.law := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal J.f_int
    (ae_of_all _ fun p => J.f_nonneg p.1 p.2)
  rw [J.f_one, ENNReal.ofReal_one] at h
  exact h.symm

/-- `E[h(X, Y)] = ∫∫ h(x, y) f(x, y)`. -/
theorem integral_law (J : JointDist) (h : ℝ × ℝ → ℝ) :
    ∫ p, h p ∂J.law = ∫ p, h p * J.f p.1 p.2 ∂(volume.prod volume) := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ J.f_ofReal_aemeasurable
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (J.f_nonneg _ _), mul_comm]

theorem setIntegral_law (J : JointDist) (h : ℝ × ℝ → ℝ) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) :
    ∫ p in s, h p ∂J.law = ∫ p in s, h p * J.f p.1 p.2 ∂(volume.prod volume) := by
  rw [← integral_indicator hs, integral_law, ← integral_indicator hs]
  congr 1; ext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem integrable_law_iff (J : JointDist) (h : ℝ × ℝ → ℝ) :
    Integrable h J.law ↔
      Integrable (fun p : ℝ × ℝ => h p * J.f p.1 p.2) (volume.prod volume) := by
  rw [law, integrable_withDensity_iff_integrable_smul₀' J.f_ofReal_aemeasurable
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun p => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (J.f_nonneg _ _), mul_comm]

theorem law_real_apply (J : JointDist) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    J.law.real s = ∫ p in s, J.f p.1 p.2 ∂(volume.prod volume) := by
  have := J.isProbabilityMeasure_law
  have h := J.setIntegral_law (fun _ => 1) hs
  simpa using h

/-- **p. 272** (Krishna), the defining property of a joint density:
`Prob[x' ≤ X ≤ x'' and y' ≤ Y ≤ y''] = ∫_{y'}^{y''} ∫_{x'}^{x''} f(x, y) dx dy`. -/
theorem prob_rectangle (J : JointDist) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    J.law.real (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) = ∫ y in y₁..y₂, ∫ x in x₁..x₂, J.f x y := by
  rw [J.law_real_apply (measurableSet_Icc.prod measurableSet_Icc), ← Measure.prod_restrict,
    integral_prod_symm _ (by rw [Measure.prod_restrict]; exact J.f_int.integrableOn),
    intervalIntegral.integral_of_le hy, integral_Icc_eq_integral_Ioc]
  simp_rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]

/-! ## Marginal densities -/

/-- **p. 272** (Krishna). The marginal density of `X`, `f_X(x) = ∫ f(x, y) dy`. -/
noncomputable def margX (J : JointDist) (x : ℝ) : ℝ := ∫ y, J.f x y

/-- **p. 272** (Krishna). The marginal density of `Y`, `f_Y(y) = ∫ f(x, y) dx`. -/
noncomputable def margY (J : JointDist) (y : ℝ) : ℝ := ∫ x, J.f x y

/-- The same distribution with the two variables exchanged. -/
def swap (J : JointDist) : JointDist where
  ωX := J.ωY
  ωY := J.ωX
  f := fun y x => J.f x y
  ωX_pos := J.ωY_pos
  ωY_pos := J.ωX_pos
  f_nonneg := fun y x => J.f_nonneg x y
  f_pos := fun y x hy hx => J.f_pos x y hx hy
  f_zero := fun y x h => J.f_zero x y h.symm
  f_cont := J.f_cont.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  f_int := J.f_int.swap
  f_one := by
    rw [← J.f_one, ← integral_prod_swap]
    rfl

@[simp] theorem swap_margX (J : JointDist) : J.swap.margX = J.margY := rfl

@[simp] theorem swap_margY (J : JointDist) : J.swap.margY = J.margX := rfl

/-- The marginal density is an integral over the support `[0, ω_Y]`, as printed. -/
theorem margX_eq (J : JointDist) (x : ℝ) : J.margX x = ∫ y in closedSupport J.ωY, J.f x y := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  exact J.f_zero x y (Or.inr hy)

theorem margX_nonneg (J : JointDist) (x : ℝ) : 0 ≤ J.margX x := integral_nonneg (J.f_nonneg x)

theorem margY_nonneg (J : JointDist) (y : ℝ) : 0 ≤ J.margY y := J.swap.margX_nonneg y

theorem integrable_margX (J : JointDist) : Integrable J.margX := J.f_int.integral_prod_left

theorem integrable_margY (J : JointDist) : Integrable J.margY := J.swap.integrable_margX

/-- The marginal density integrates to one. -/
theorem integral_margX (J : JointDist) : ∫ x, J.margX x = 1 := by
  rw [← J.f_one, integral_prod _ J.f_int]
  rfl

theorem integral_margY (J : JointDist) : ∫ y, J.margY y = 1 := J.swap.integral_margX

/-- `f_X` is the density of the law of `X`. -/
theorem map_fst_law (J : JointDist) :
    J.law.map Prod.fst = volume.withDensity fun x => ENNReal.ofReal (J.margX x) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, law, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext; simp,
    ← Measure.prod_restrict, lintegral_prod _ (by
      rw [Measure.prod_restrict]; exact J.f_ofReal_aemeasurable.restrict), Measure.restrict_univ]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [J.f_int.prod_right_ae] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ (J.f_nonneg x))).symm

theorem map_swap_law (J : JointDist) : J.law.map Prod.swap = J.swap.law := by
  ext s hs
  have h1 := J.f_ofReal_aemeasurable
  rw [Measure.map_apply measurable_swap hs, law, withDensity_apply _ (measurable_swap hs), law,
    withDensity_apply _ hs, ← lintegral_indicator (measurable_swap hs), ← lintegral_indicator hs,
    ← lintegral_prod_swap]
  rfl

/-- `f_Y` is the density of the law of `Y`. -/
theorem map_snd_law (J : JointDist) :
    J.law.map Prod.snd = volume.withDensity fun y => ENNReal.ofReal (J.margY y) := by
  rw [← swap_margX, ← map_fst_law, ← map_swap_law, Measure.map_map measurable_fst measurable_swap]
  rfl

/-- The marginal density is positive on the interior wherever it is finite. -/
theorem margX_pos (J : JointDist) {x : ℝ} (hx : x ∈ openSupport J.ωX)
    (hi : Integrable (J.f x)) : 0 < J.margX x := by
  refine (integral_pos_iff_support_of_nonneg (J.f_nonneg x) hi).mpr ?_
  refine lt_of_lt_of_le ?_ (measure_mono (fun y hy => (J.f_pos x y hx hy).ne' :
    openSupport J.ωY ⊆ Function.support (J.f x)))
  exact (isOpen_openSupport _).measure_pos _ (openSupport_nonempty J.ωY_pos)

theorem margY_pos (J : JointDist) {y : ℝ} (hy : y ∈ openSupport J.ωY)
    (hi : Integrable fun x => J.f x y) : 0 < J.margY y := J.swap.margX_pos hy hi

/-- `f_X(x)` is finite and positive for almost every `x` in `(0, ω_X)`. -/
theorem ae_margX_pos (J : JointDist) :
    ∀ᵐ x, x ∈ openSupport J.ωX → Integrable (J.f x) ∧ 0 < J.margX x := by
  filter_upwards [J.f_int.prod_right_ae] with x hx h
  exact ⟨hx, J.margX_pos h hx⟩

/-- The marginal distribution of `X` as a `ValueDist`, when its density is finite and continuous
on the interior of the support. -/
noncomputable def margDistX (J : JointDist) (hi : ∀ x ∈ openSupport J.ωX, Integrable (J.f x))
    (hc : ContinuousOn J.margX (openSupport J.ωX)) : ValueDist where
  ω := J.ωX
  f := J.margX
  ω_pos := J.ωX_pos
  f_nonneg := J.margX_nonneg
  f_pos := fun x h1 h2 => J.margX_pos ⟨h1, h2⟩ (hi x ⟨h1, h2⟩)
  f_zero := fun x hx => by
    have h : ∀ y, J.f x y = 0 := fun y => J.f_zero x y (Or.inl fun h =>
      hx.elim (fun h1 => absurd h.1 (not_le.mpr h1)) fun h1 => absurd h.2 (not_le.mpr h1))
    simp [margX, h]
  f_cont := hc
  f_int := J.integrable_margX
  f_one := J.integral_margX

/-! ## Independence -/

theorem f_uncurry_zero (J : JointDist) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p ∈ openSupport J.ωX ×ˢ openSupport J.ωY ∨
        p.1 ∉ closedSupport J.ωX ∨ p.2 ∉ closedSupport J.ωY := by
  have h1 := Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure ℝ)).ae
    (closedSupport_ae_eq_openSupport J.ωX)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume).ae
    (closedSupport_ae_eq_openSupport J.ωY)
  filter_upwards [h1, h2] with p hp1 hp2
  by_cases a : p.1 ∈ closedSupport J.ωX
  · by_cases b : p.2 ∈ closedSupport J.ωY
    · exact Or.inl ⟨hp1.mp a, hp2.mp b⟩
    · exact Or.inr (Or.inr b)
  · exact Or.inr (Or.inl a)

/-- **p. 272** (Krishna). `X` and `Y` are independent if and only if `f(x, y) = f_X(x) f_Y(y)`
at every point of the open rectangle. -/
theorem indepFun_iff (J : JointDist) :
    ProbabilityTheory.IndepFun Prod.fst Prod.snd J.law ↔
      ∀ x ∈ openSupport J.ωX, ∀ y ∈ openSupport J.ωY, J.f x y = J.margX x * J.margY y := by
  have := J.isProbabilityMeasure_law
  have hX := J.integrable_margX.aemeasurable.ennreal_ofReal
  have hY := J.integrable_margY.aemeasurable.ennreal_ofReal
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, J.map_fst_law, J.map_snd_law, prod_withDensity₀ hX hY]
  have hid : J.law.map (fun p : ℝ × ℝ => (p.1, p.2)) = J.law := Measure.map_id
  rw [hid, law]
  refine Iff.trans (withDensity_eq_iff_of_sigmaFinite J.f_ofReal_aemeasurable
    ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hY.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))) ?_
  have hred : ((fun p : ℝ × ℝ => ENNReal.ofReal (J.f p.1 p.2)) =ᵐ[volume.prod volume]
      fun p => ENNReal.ofReal (J.margX p.1) * ENNReal.ofReal (J.margY p.2)) ↔
      ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), J.f p.1 p.2 = J.margX p.1 * J.margY p.2 := by
    refine eventually_congr (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [← ENNReal.ofReal_mul (J.margX_nonneg _), ENNReal.ofReal_eq_ofReal_iff (J.f_nonneg _ _)
      (mul_nonneg (J.margX_nonneg _) (J.margY_nonneg _))]
  refine hred.trans ⟨fun h => ?_, fun h => ?_⟩
  · -- the cross-ratio identity holds almost everywhere, hence everywhere by continuity
    set R := openSupport J.ωX ×ˢ openSupport J.ωY with hR
    have hRo : IsOpen R := (isOpen_openSupport _).prod (isOpen_openSupport _)
    have hcross : ∀ q ∈ R ×ˢ R, J.f q.1.1 q.1.2 * J.f q.2.1 q.2.2 =
        J.f q.1.1 q.2.2 * J.f q.2.1 q.1.2 := by
      have hc (a b : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (ha : Continuous a) (hb : Continuous b)
          (hm : ∀ q ∈ R ×ˢ R, a q ∈ openSupport J.ωX ∧ b q ∈ openSupport J.ωY) :
          ContinuousOn (fun q => J.f (a q) (b q)) (R ×ˢ R) :=
        J.f_cont.comp (ha.prodMk hb).continuousOn hm
      refine Measure.eqOn_open_of_ae_eq
        (μ := (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ)))) ?_ (hRo.prod hRo) ?_ ?_
      · apply ae_restrict_of_ae
        have q1 : Measure.QuasiMeasurePreserving (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) :=
          Measure.quasiMeasurePreserving_fst
        have q2 : Measure.QuasiMeasurePreserving (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) :=
          Measure.quasiMeasurePreserving_snd
        have f1 : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) :=
          Measure.quasiMeasurePreserving_fst
        have f2 : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) :=
          Measure.quasiMeasurePreserving_snd
        have q3 : Measure.QuasiMeasurePreserving
            (Prod.map Prod.fst Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) :=
          MeasureTheory.QuasiMeasurePreserving.prodMap f1 f2
        have q4 := q3.comp
          (Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
            (ν := (volume : Measure (ℝ × ℝ)))).quasiMeasurePreserving
        filter_upwards [q1.ae h, q2.ae h, q3.ae h, q4.ae h] with q h1 h2 h3 h4
        simp only [Prod.map, Function.comp, Prod.swap] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
        ring
      · exact (hc _ _ (by fun_prop) (by fun_prop) fun q hq => hq.1).mul
          (hc _ _ (by fun_prop) (by fun_prop) fun q hq => hq.2)
      · exact (hc _ _ (by fun_prop) (by fun_prop) fun q hq => ⟨hq.1.1, hq.2.2⟩).mul
          (hc _ _ (by fun_prop) (by fun_prop) fun q hq => ⟨hq.2.1, hq.1.2⟩)
    intro x hx y hy
    have h1 : J.margX x * J.margY y =
        ∫ p : ℝ × ℝ, J.f p.1 y * J.f x p.2 ∂(volume.prod volume) := by
      rw [integral_prod_mul (fun x' => J.f x' y) (fun y' => J.f x y'), mul_comm]
      rfl
    rw [h1, ← mul_one (J.f x y), ← J.f_one, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [J.f_uncurry_zero] with p hp
    simp only [Function.uncurry]
    rcases hp with hp | hp | hp
    · have := hcross ((x, y), p) ⟨⟨hx, hy⟩, hp⟩
      simp only at this
      rw [this, mul_comm]
    · rw [J.f_zero _ _ (Or.inl hp), J.f_zero _ _ (Or.inl hp)]; ring
    · rw [J.f_zero _ _ (Or.inr hp), J.f_zero _ _ (Or.inr hp)]; ring
  · filter_upwards [J.f_uncurry_zero] with p hp
    rcases hp with hp | hp | hp
    · exact h _ hp.1 _ hp.2
    · have h0 : J.margX p.1 = 0 := by
        have : ∀ y, J.f p.1 y = 0 := fun y => J.f_zero _ _ (Or.inl hp)
        simp [margX, this]
      rw [J.f_zero _ _ (Or.inl hp), h0, zero_mul]
    · have h0 : J.margY p.2 = 0 := by
        have : ∀ x, J.f x p.2 = 0 := fun y => J.f_zero _ _ (Or.inr hp)
        simp [margY, this]
      rw [J.f_zero _ _ (Or.inr hp), h0, mul_zero]

/-- Two independent variables with given distributions, as a joint distribution. -/
noncomputable def product (D E : ValueDist) : JointDist where
  ωX := D.ω
  ωY := E.ω
  f := fun x y => D.f x * E.f y
  ωX_pos := D.ω_pos
  ωY_pos := E.ω_pos
  f_nonneg := fun x y => mul_nonneg (D.f_nonneg x) (E.f_nonneg y)
  f_pos := fun _ _ hx hy => mul_pos (D.f_pos_of_mem hx) (E.f_pos_of_mem hy)
  f_zero := fun x y h => by
    have key (G : ValueDist) (z : ℝ) (hz : z ∉ closedSupport G.ω) : G.f z = 0 := by
      apply G.f_zero
      by_contra hn
      push Not at hn
      exact hz hn
    rcases h with h | h
    · rw [key D x h, zero_mul]
    · rw [key E y h, mul_zero]
  f_cont := (D.f_continuousOn.comp continuousOn_fst fun _ hp => hp.1).mul
    (E.f_continuousOn.comp continuousOn_snd fun _ hp => hp.2)
  f_int := D.f_int.mul_prod E.f_int
  f_one := by
    have h := integral_prod_mul (μ := volume) (ν := volume) D.f E.f
    rw [D.f_one, E.f_one, mul_one] at h
    exact h

theorem product_margX (D E : ValueDist) : (product D E).margX = D.f := by
  ext x
  change ∫ y, D.f x * E.f y = D.f x
  rw [integral_const_mul, E.f_one, mul_one]

theorem product_margY (D E : ValueDist) : (product D E).margY = E.f := by
  ext y
  change ∫ x, D.f x * E.f y = E.f y
  rw [integral_mul_const, D.f_one, one_mul]

/-- The product of two distributions makes the variables independent. -/
theorem product_indepFun (D E : ValueDist) :
    ProbabilityTheory.IndepFun Prod.fst Prod.snd (product D E).law := by
  rw [indepFun_iff, product_margX, product_margY]
  exact fun _ _ _ _ => rfl

/-! ## Conditional densities and expectations -/

/-- **p. 272** (Krishna). The conditional density of `Y` at `y` given `X = x`,
`f_Y(y | X = x) = f(x, y) / f_X(x)`. -/
noncomputable def condDensity (J : JointDist) (x y : ℝ) : ℝ := J.f x y / J.margX x

/-- **p. 272** (Krishna). The conditional expectation `E[Y | X = x] = ∫ y f_Y(y | X = x) dy`. -/
noncomputable def condMean (J : JointDist) (x : ℝ) : ℝ := ∫ y, y * J.condDensity x y

/-- The conditional expectation `E[γ(Y) | X = x]`. -/
noncomputable def condExpect (J : JointDist) (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, γ y * J.condDensity x y

theorem condDensity_nonneg (J : JointDist) (x y : ℝ) : 0 ≤ J.condDensity x y :=
  div_nonneg (J.f_nonneg x y) (J.margX_nonneg x)

/-- The conditional distribution of `Y` given `X = x` is a continuous distribution on
`[0, ω_Y]`, for every `x` in the interior at which `f_X(x)` is finite. -/
noncomputable def condDist (J : JointDist) (x : ℝ) (hx : x ∈ openSupport J.ωX)
    (hi : Integrable (J.f x)) : ValueDist where
  ω := J.ωY
  f := J.condDensity x
  ω_pos := J.ωY_pos
  f_nonneg := J.condDensity_nonneg x
  f_pos := fun y h1 h2 => div_pos (J.f_pos x y hx ⟨h1, h2⟩) (J.margX_pos hx hi)
  f_zero := fun y hy => by
    rw [condDensity, J.f_zero x y (Or.inr fun h => hy.elim
      (fun h1 => absurd h.1 (not_le.mpr h1)) fun h1 => absurd h.2 (not_le.mpr h1)), zero_div]
  f_cont := (J.f_cont.comp (Continuous.prodMk_right x).continuousOn
    fun _ hy => ⟨hx, hy⟩).div_const _
  f_int := hi.div_const _
  f_one := by
    change ∫ y, J.f x y / J.margX x = 1
    rw [integral_div]
    exact div_self (J.margX_pos hx hi).ne'

theorem condDist_mean (J : JointDist) {x : ℝ} (hx : x ∈ openSupport J.ωX)
    (hi : Integrable (J.f x)) : (J.condDist x hx hi).mean = J.condMean x :=
  (J.condDist x hx hi).integral_law _

/-- Under independence the conditional density of `Y` is its marginal density. -/
theorem condDensity_of_indep (J : JointDist)
    (h : ProbabilityTheory.IndepFun Prod.fst Prod.snd J.law) {x y : ℝ}
    (hx : x ∈ openSupport J.ωX) (hy : y ∈ openSupport J.ωY) :
    J.condDensity x y = J.margY y := by
  have h1 := J.indepFun_iff.mp h x hx y hy
  have h2 := J.f_pos x y hx hy
  rw [h1] at h2
  have h3 : J.margX x ≠ 0 := fun h0 => by simp [h0] at h2
  rw [condDensity, h1, mul_div_cancel_left₀ _ h3]

theorem margY_expect (J : JointDist) (γ : ℝ → ℝ)
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    ∫ p, γ p.2 * J.f p.1 p.2 ∂(volume.prod volume) = ∫ y, γ y * J.margY y := by
  rw [integral_prod_symm _ ((J.integrable_law_iff _).mp hγ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [margY]
  rw [integral_const_mul]

/-- **p. 273** (Krishna), the law of iterated expectation, for a function of `Y`:
`E_X[E[γ(Y) | X]] = E[γ(Y)]`. -/
theorem iterated_expectation_fun (J : JointDist) (γ : ℝ → ℝ)
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    ∫ x, J.condExpect γ x * J.margX x = ∫ y, γ y * J.margY y := by
  rw [← J.margY_expect γ hγ]
  have h := iterated_expectation_general J.f_nonneg J.f_int ((J.integrable_law_iff _).mp hγ)
    Set.univ
  rw [Set.univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ] at h
  exact h

/-- **p. 273** (Krishna), the law of iterated expectation: `E_X[E_Y[Y | X]] = E_Y[Y]`, the outer
expectation being taken with the marginal density of `X`. -/
theorem iterated_expectation (J : JointDist)
    (hY : Integrable (fun p : ℝ × ℝ => p.2) J.law) :
    ∫ x, J.condMean x * J.margX x = ∫ y, y * J.margY y :=
  J.iterated_expectation_fun (fun y => y) hY

theorem condExpect_aestronglyMeasurable (J : JointDist) {γ : ℝ → ℝ}
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    AEStronglyMeasurable (J.condExpect γ) volume := by
  have h1 := ((J.integrable_law_iff _).mp hγ).integral_prod_left.aestronglyMeasurable
  have h2 := h1.aemeasurable.div J.integrable_margX.aemeasurable
  refine h2.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
  simp only [condExpect, condDensity, Pi.div_apply]
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- The function `E[γ(Y) | X]` of p. 273 of Krishna, defined from the densities, is the
conditional expectation given the σ-algebra of `X` in the measure-theoretic sense. -/
theorem condExpect_eq_condExp (J : JointDist) {γ : ℝ → ℝ}
    (hγ : Integrable (fun p : ℝ × ℝ => γ p.2) J.law) :
    (fun p : ℝ × ℝ => J.condExpect γ p.1) =ᵐ[J.law]
      J.law[fun p => γ p.2 | MeasurableSpace.comap Prod.fst inferInstance] := by
  have := J.isProbabilityMeasure_law
  have hac : J.law.map Prod.fst ≪ volume := by
    rw [J.map_fst_law]; exact withDensity_absolutelyContinuous _ _
  have hm := (J.condExpect_aestronglyMeasurable hγ).mono_ac hac
  have hγ' := (J.integrable_law_iff _).mp hγ
  have hprod : Integrable (fun x => J.condExpect γ x * J.margX x) := by
    refine hγ'.integral_prod_left.congr ?_
    filter_upwards [condExpDensity_mul_marginal J.f_nonneg J.f_int γ] with x hx
    exact hx.symm
  have hgi : Integrable (fun p : ℝ × ℝ => J.condExpect γ p.1) J.law := by
    refine (integrable_map_measure hm measurable_fst.aemeasurable).mp ?_
    rw [J.map_fst_law, integrable_withDensity_iff_integrable_smul₀'
      J.integrable_margX.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hprod.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (J.margX_nonneg x), mul_comm]
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hγ
    (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨A, hA, rfl⟩ := hs
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ℝ) := by ext; simp
    rw [J.setIntegral_law _ (measurable_fst hA), J.setIntegral_law _ (measurable_fst hA), hpre,
      ← iterated_expectation_general J.f_nonneg J.f_int hγ' A,
      setIntegral_prod _ ((J.integrable_law_iff _).mp hgi).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Measure.restrict_univ]
    rw [integral_const_mul]
    rfl
  · exact hm.comp_ae_measurable' measurable_fst.aemeasurable

end JointDist

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Mean-preserving spreads of distributions with unbounded support

Preparation for Krishna, *Auction Theory*, p. 279. MWG's Proposition 6.D.2 (`MWG.Strassen`)
gives the equivalence of second-order dominance, mean-preserving spreads and the integral
condition for distributions with a bounded support. Krishna allows `ω = ∞`, so the existence of
the spread is extended here to all distributions on `(0, ∞)` with a finite mean
(`meanPreservingSpread_of_min`).

Proof. Collapse the mass above `n` to its conditional mean. For the dominating distribution this
is done at `n`, for the dominated one at a point beyond everything the first truncation charges;
the truncated pair still satisfies the integral condition, so MWG's theorem provides a martingale
coupling. The couplings are tight by Markov's inequality, since all the means agree, and a
cluster point has the right marginals. The martingale identity passes to the limit because
`E[Y - min(Y, c)]` is bounded uniformly along the sequence by a quantity that vanishes as
`c → ∞`. Disintegration of the limit gives the kernel.
-/

namespace Krishna.Foundations

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction NNReal

/-- A concave function on a set of real numbers has a supergradient at every point with
points of the set on both sides. -/
theorem spread_supergradient {U : ℝ → ℝ} {S : Set ℝ} (hU : ConcaveOn ℝ S U) {x a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hax : a < x) (hxb : x < b) :
    ∃ s : ℝ, ∀ y ∈ S, U y ≤ U x + s * (y - x) := by
  set A := {r : ℝ | ∃ y ∈ S, x < y ∧ r = (U y - U x) / (y - x)} with hA
  have hadj : ∀ z ∈ S, z < x → ∀ r ∈ A, r ≤ (U x - U z) / (x - z) := by
    rintro z hz hzx r ⟨y, hy, hxy, rfl⟩
    exact hU.slope_anti_adjacent hz hy hzx hxy
  have hbdd : BddAbove A := ⟨_, hadj a ha hax⟩
  have hne : A.Nonempty := ⟨_, b, hb, hxb, rfl⟩
  refine ⟨sSup A, fun y hy => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · have h1 := csSup_le hne (hadj y hy h)
    rw [le_div_iff₀ (sub_pos.mpr h)] at h1
    linarith
  · rw [h]; simp
  · have h1 : (U y - U x) / (y - x) ≤ sSup A := le_csSup hbdd ⟨y, hy, h, rfl⟩
    rw [div_le_iff₀ (sub_pos.mpr h)] at h1
    linarith

/-! ## From a martingale coupling to a kernel -/

/-- A coupling `κ` of `μ` and `ν` with `E[φ(X)(Y - X)] = 0` for every bounded continuous `φ`
makes `ν` a mean-preserving spread of `μ`. -/
theorem meanPreservingSpread_of_coupling {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    {κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure κ]
    (hκ1 : κ.map Prod.fst = μ) (hκ2 : κ.map Prod.snd = ν)
    (hκm : ∀ φ : ℝ →ᵇ ℝ, ∫ p, φ p.1 * (p.2 - p.1) ∂κ = 0) :
    MWG.ChoiceUnderUncertainty.IsMeanPreservingSpread μ ν := by
  set f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - p.1) with hf
  have mf : Measurable f := by fun_prop
  set ρ : Measure (ℝ × ℝ) := κ.map f
  have hρ : IsProbabilityMeasure ρ := inferInstance
  have hρfst : ρ.fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst mf]
    exact hκ1
  have hρsum : ρ.map (fun p => p.1 + p.2) = ν := by
    rw [Measure.map_map (by fun_prop) mf, ← hκ2]
    congr 1
    funext p
    simp [f]
  have i1 : Integrable (fun p : ℝ × ℝ => p.1) κ := by
    rw [← hκ1] at iμ
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp iμ
  have i2 : Integrable (fun p : ℝ × ℝ => p.2) κ := by
    rw [← hκ2] at iν
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp iν
  have hρi : Integrable (fun p : ℝ × ℝ => p.2) ρ :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable mf.aemeasurable).mpr (i2.sub i1)
  have hρm (φ : ℝ →ᵇ ℝ) : ∫ p, φ p.1 * p.2 ∂ρ = 0 := by
    rw [integral_map mf.aemeasurable (by fun_prop)]
    exact hκm φ
  set κ₀ := ρ.condKernel
  have hdis : ρ.fst ⊗ₘ κ₀ = ρ := ρ.disintegrate κ₀
  rw [hρfst] at hdis
  rw [← hdis] at hρi
  have hint : ∀ᵐ x ∂μ, Integrable (fun z : ℝ => z) (κ₀ x) :=
    ((Measure.integrable_compProd_iff hρi.aestronglyMeasurable).mp hρi).1
  set m : ℝ → ℝ := fun x => ∫ z, z ∂(κ₀ x) with hm
  have hmi : Integrable m μ := by
    have h := hρi
    rw [Measure.compProd] at h
    exact h.integral_compProd
  have hm0 : ∀ᵐ x ∂μ, m x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hmi.locallyIntegrable fun g hg hgs => ?_
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgs
    set φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous C hC
    have hφ : ∀ x, φ x = g x := fun _ => rfl
    have hgi : Integrable (fun p : ℝ × ℝ => g p.1 * p.2) (μ ⊗ₘ κ₀) :=
      hρi.bdd_mul (hg.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p => hC p.1)
    have h := hρm φ
    simp only [hφ] at h
    rw [← hdis, Measure.integral_compProd hgi] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, hm]
    rw [← integral_const_mul]
  -- replace the kernel by `δ₀` off a measurable set of full measure
  obtain ⟨G, hGsub, hG, hG1⟩ : ∃ G ⊆ {x | Integrable (fun z : ℝ => z) (κ₀ x) ∧ m x = 0},
      MeasurableSet G ∧ ∀ᵐ x ∂μ, x ∈ G := by
    have h := hint.and hm0
    refine ⟨(toMeasurable μ {x | Integrable (fun z : ℝ => z) (κ₀ x) ∧ m x = 0}ᶜ)ᶜ,
      Set.compl_subset_comm.mp (subset_toMeasurable _ _),
      (measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [ae_iff]
    simp only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq]
    rw [measure_toMeasurable]
    exact h
  classical
  set κ := Kernel.piecewise hG κ₀ (Kernel.const ℝ (Measure.dirac 0))
  refine ⟨κ, inferInstance, fun x => ?_, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with hx
    · exact hGsub hx
    · simp only [Kernel.const_apply]
      exact ⟨integrable_dirac (by simp), by simp⟩
  · have hae : κ =ᵐ[μ] κ₀ := by
      filter_upwards [hG1] with x h1
      rw [Kernel.piecewise_apply]
      exact ite_eq_left_iff.mpr fun hn => absurd h1 hn
    rw [Measure.compProd_congr hae, hdis, hρsum]

/-! ## Collapsing the upper tail to its mean -/

/-- The conditional mean of the mass above `n`. -/
noncomputable def tailMean (μ : Measure ℝ) (n : ℝ) : ℝ :=
  (∫ t in Set.Ioi n, t ∂μ) / μ.real (Set.Ioi n)

/-- The map that sends every point above `n` to the conditional mean of the mass above `n`. -/
noncomputable def collapse (μ : Measure ℝ) (n t : ℝ) : ℝ := if t ≤ n then t else tailMean μ n

theorem collapse_measurable (μ : Measure ℝ) (n : ℝ) : Measurable (collapse μ n) :=
  Measurable.ite measurableSet_Iic measurable_id measurable_const

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem tailMean_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℝ) :
    tailMean μ n * μ.real (Set.Ioi n) = ∫ t in Set.Ioi n, t ∂μ := by
  by_cases h : μ.real (Set.Ioi n) = 0
  · have h0 : μ (Set.Ioi n) = 0 := (measureReal_eq_zero_iff).mp h
    rw [h, mul_zero, Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · exact div_mul_cancel₀ _ h

theorem le_tailMean (iμ : Integrable (fun x => x) μ) {n : ℝ} (h : μ (Set.Ioi n) ≠ 0) :
    n ≤ tailMean μ n := by
  have hp : 0 < μ.real (Set.Ioi n) := (measureReal_nonneg).lt_of_ne'
    fun h0 => h ((measureReal_eq_zero_iff).mp h0)
  rw [tailMean, le_div_iff₀ hp]
  have h1 : ∫ _ in Set.Ioi n, n ∂μ ≤ ∫ t in Set.Ioi n, t ∂μ :=
    setIntegral_mono_on (integrable_const _).integrableOn iμ.integrableOn measurableSet_Ioi
      fun t ht => (Set.mem_Ioi.mp ht).le
  rw [setIntegral_const, smul_eq_mul] at h1
  linarith

/-- Almost surely the collapsed value is the value itself, or `n < t` and `n ≤ tailMean`. -/
theorem collapse_ae (iμ : Integrable (fun x => x) μ) (n : ℝ) :
    ∀ᵐ t ∂μ, (t ≤ n ∧ collapse μ n t = t) ∨
      (n < t ∧ n ≤ tailMean μ n ∧ collapse μ n t = tailMean μ n) := by
  by_cases h : μ (Set.Ioi n) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with t ht
    have h1 : t ≤ n := not_lt.mp ht
    exact Or.inl ⟨h1, by simp [collapse, h1]⟩
  · refine ae_of_all _ fun t => ?_
    rcases le_or_gt t n with h1 | h1
    · exact Or.inl ⟨h1, by simp [collapse, h1]⟩
    · exact Or.inr ⟨h1, le_tailMean iμ h, by simp [collapse, not_le.mpr h1]⟩

theorem collapse_split (n : ℝ) {g : ℝ → ℝ}
    (hg : Integrable g μ) :
    Integrable (fun t => g (collapse μ n t)) μ ∧ ∫ t, g (collapse μ n t) ∂μ =
      ∫ t in Set.Iic n, g t ∂μ + g (tailMean μ n) * μ.real (Set.Ioi n) := by
  have h1 : Set.EqOn (fun t => g (collapse μ n t)) g (Set.Iic n) := fun t ht => by
    simp [collapse, Set.mem_Iic.mp ht]
  have h2 : Set.EqOn (fun t => g (collapse μ n t)) (fun _ => g (tailMean μ n)) (Set.Ioi n) :=
    fun t ht => by simp [collapse, not_le.mpr (Set.mem_Ioi.mp ht)]
  have i1 : IntegrableOn (fun t => g (collapse μ n t)) (Set.Iic n) μ :=
    hg.integrableOn.congr_fun h1.symm measurableSet_Iic
  have i2 : IntegrableOn (fun t => g (collapse μ n t)) (Set.Ioi n) μ :=
    ((integrable_const (g (tailMean μ n))).integrableOn).congr_fun h2.symm measurableSet_Ioi
  have hi : Integrable (fun t => g (collapse μ n t)) μ := by
    have := i1.union i2
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hi, Set.compl_Iic,
    setIntegral_congr_fun measurableSet_Iic h1, setIntegral_congr_fun measurableSet_Ioi h2,
    setIntegral_const, smul_eq_mul, mul_comm (μ.real _)]

/-- Collapsing the tail preserves the mean. -/
theorem collapse_mean (iμ : Integrable (fun x => x) μ) (n : ℝ) :
    ∫ t, collapse μ n t ∂μ = ∫ t, t ∂μ := by
  rw [(collapse_split n iμ).2, tailMean_mul μ, ← Set.compl_Iic,
    integral_add_compl measurableSet_Iic iμ]

theorem integrable_min (iμ : Integrable (fun x => x) μ) (x : ℝ) :
    Integrable (fun t => min t x) μ := iμ.inf (integrable_const x)

/-- Collapsing the tail raises the expectation of `min(·, x)`. -/
theorem min_le_collapse (iμ : Integrable (fun x => x) μ) (n x : ℝ) :
    ∫ t, min t x ∂μ ≤ ∫ t, min (collapse μ n t) x ∂μ := by
  have hi := integrable_min iμ x
  rw [(collapse_split n hi).2, ← integral_add_compl measurableSet_Iic hi, Set.compl_Iic]
  gcongr
  rcases min_choice (tailMean μ n) x with h | h <;> rw [h]
  · rw [tailMean_mul μ]
    exact setIntegral_mono hi.integrableOn iμ.integrableOn fun t => min_le_left _ _
  · have h1 := setIntegral_mono (s := Set.Ioi n) hi.integrableOn
      (integrable_const x).integrableOn fun t => min_le_right t x
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith

/-- Up to the collapse point the expectation of `min(·, x)` does not change. -/
theorem min_collapse_eq (iμ : Integrable (fun x => x) μ) {n x : ℝ} (hx : x ≤ n) :
    ∫ t, min (collapse μ n t) x ∂μ = ∫ t, min t x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [collapse_ae iμ n] with t ht
  rcases ht with ⟨-, h⟩ | ⟨h1, h2, h3⟩
  · rw [h]
  · rw [h3, min_eq_right (hx.trans h2), min_eq_right (hx.trans h1.le)]

theorem collapse_pos (iμ : Integrable (fun x => x) μ) (hμ : ∀ᵐ t ∂μ, 0 < t) {n : ℝ}
    (hn : 0 < n) : ∀ᵐ t ∂μ, collapse μ n t ∈ Set.Ioc 0 (max n (tailMean μ n)) := by
  filter_upwards [hμ, collapse_ae iμ n] with t h0 ht
  rcases ht with ⟨h1, h⟩ | ⟨-, h2, h3⟩
  · rw [h]; exact ⟨h0, h1.trans (le_max_left _ _)⟩
  · rw [h3]; exact ⟨hn.trans_le h2, le_max_right _ _⟩

theorem isMWGDist_collapse (iμ : Integrable (fun x => x) μ) (hμ : ∀ᵐ t ∂μ, 0 < t) {n : ℝ}
    (hn : 0 < n) : MWG.ChoiceUnderUncertainty.IsMWGDist (μ.map (collapse μ n)) := by
  have hm := (collapse_measurable μ n).aemeasurable (μ := μ)
  have hp : IsProbabilityMeasure (μ.map (collapse μ n)) := inferInstance
  have hc := collapse_pos iμ hμ hn
  refine ⟨hp, ?_, max n (tailMean μ n), ?_⟩
  · rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
    have h0 : μ (collapse μ n ⁻¹' Set.Iic 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hc.mono fun t ht h => absurd ht.1 (not_lt.mpr h))
    rw [h0, ENNReal.toReal_zero]
  · rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
    have h1 : μ (collapse μ n ⁻¹' Set.Iic (max n (tailMean μ n))) = 1 := by
      rw [← prob_compl_eq_zero_iff (collapse_measurable μ n measurableSet_Iic)]
      exact measure_eq_zero_iff_ae_notMem.mpr (hc.mono fun t ht h => h ht.2)
    rw [h1, ENNReal.toReal_one]

theorem collapse_tendsto (f : ℝ →ᵇ ℝ) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => ∫ t, f (collapse μ (a n) t) ∂μ) atTop (𝓝 (∫ t, f t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n =>
    (f.continuous.measurable.comp (collapse_measurable μ (a n))).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun t => f.norm_coe_le_norm _)
    (ae_of_all _ fun t => tendsto_const_nhds.congr' ?_)
  filter_upwards [ha.eventually_ge_atTop t] with n hn
  simp [collapse, hn]

omit [IsProbabilityMeasure μ] in
/-- `E[X - min(X, c)] → 0` as `c → ∞` for an integrable variable. -/
theorem tendsto_excess (iμ : Integrable (fun x => x) μ) :
    Tendsto (fun c : ℕ => ∫ t, (t - min t c) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun (c : ℕ) (t : ℝ) => t - min t c) (f := fun _ => 0) (fun t => |t|)
    (fun c => by fun_prop) iμ.abs (fun c => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
  · simpa using h
  · have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases min_choice t c with h1 | h1 <;> rw [h1]
    · simp
    · linarith [le_abs_self t]
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop N] with c hc
    rw [min_eq_left (hN.trans (by exact_mod_cast hc)), sub_self]

/-! ## The coupling for unbounded distributions -/

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- A martingale coupling of the two truncated distributions. -/
theorem exists_truncated_coupling (hμ : ∀ᵐ t ∂μ, 0 < t) (hν : ∀ᵐ t ∂ν, 0 < t)
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hmin : ∀ x, 0 ≤ x → ∫ t, min t x ∂ν ≤ ∫ t, min t x ∂μ) {n k : ℝ} (hn : 0 < n)
    (hnk : n ≤ k) (hk : tailMean μ n ≤ k) :
    ∃ κ : Measure (ℝ × ℝ), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = μ.map (collapse μ n) ∧ κ.map Prod.snd = ν.map (collapse ν k) ∧
      ∀ φ : ℝ →ᵇ ℝ, ∫ p, φ p.1 * (p.2 - p.1) ∂κ = 0 := by
  have dμ := isMWGDist_collapse iμ hμ hn
  have dν := isMWGDist_collapse iν hν (hn.trans_le hnk)
  have mμ := (collapse_measurable μ n).aemeasurable (μ := μ)
  have mν := (collapse_measurable ν k).aemeasurable (μ := ν)
  have hpμ := dμ.1
  have hpν := dν.1
  have hIC : MWG.ChoiceUnderUncertainty.IntegralCondition (μ.map (collapse μ n))
      (ν.map (collapse ν k)) := by
    intro x hx
    have e1 := MWG.ChoiceUnderUncertainty.integral_min_eq dμ hx
    have e2 := MWG.ChoiceUnderUncertainty.integral_min_eq dν hx
    rw [integral_map mμ (by fun_prop)] at e1
    rw [integral_map mν (by fun_prop)] at e2
    have key : ∫ t, min (collapse ν k t) x ∂ν ≤ ∫ t, min (collapse μ n t) x ∂μ := by
      rcases le_or_gt x k with hxk | hxk
      · rw [min_collapse_eq iν hxk]
        exact (hmin x hx).trans (min_le_collapse iμ n x)
      · have h1 : ∫ t, min (collapse μ n t) x ∂μ = ∫ t, collapse μ n t ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [collapse_pos iμ hμ hn] with t ht
          exact min_eq_left (ht.2.trans ((max_le hnk hk).trans hxk.le))
        rw [h1, collapse_mean iμ, hmean, ← collapse_mean iν k]
        exact integral_mono (collapse_split k (integrable_min iν x)).1
          (collapse_split k iν).1 fun t => min_le_left _ _
    linarith
  have hsosd := MWG.ChoiceUnderUncertainty.sosd_of_integralCondition dμ dν hIC
  obtain ⟨M₁, hM₁, h1⟩ := dμ.ae_mem
  obtain ⟨M₂, -, h2⟩ := dν.ae_mem
  obtain ⟨κ, hκ, -, h3, h4, h5⟩ := MWG.ChoiceUnderUncertainty.exists_martingale_coupling
    (M := max M₁ M₂) (lt_max_of_lt_left hM₁)
    (h1.mono fun t ht => ⟨ht.1, ht.2.trans (le_max_left _ _)⟩)
    (h2.mono fun t ht => ⟨ht.1, ht.2.trans (le_max_right _ _)⟩)
    (fun U hm hc => hsosd U (hm.monotoneOn _) (hc.subset (Set.subset_univ _) (convex_Ici 0)))
    ((integral_map mμ aestronglyMeasurable_id).trans ((collapse_mean iμ n).trans (hmean.trans
      ((collapse_mean iν k).symm.trans (integral_map mν aestronglyMeasurable_id).symm))))
  exact ⟨κ, hκ, h3, h4, h5⟩

/-- The truncation of a real number to `[0, c]`. -/
noncomputable def cutAt (c t : ℝ) : ℝ := max 0 (min t c)

theorem cutAt_eq {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) : cutAt c t = min t c :=
  max_eq_right (le_min ht hc)

theorem abs_cutAt_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : |cutAt c t| ≤ c := by
  rw [cutAt, abs_of_nonneg (le_max_left _ _)]
  exact max_le hc (min_le_right _ _)

/-- Replacing `y - x` by its truncation changes `E[φ(X)(Y - X)]` by at most
`‖φ‖ (E[Y - min(Y, c)] + E[X - min(X, c)])`. -/
theorem cutAt_error {κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure κ] {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ᵐ p ∂κ, 0 < p.1) (h2 : ∀ᵐ p ∂κ, 0 < p.2) (i1 : Integrable (fun p => p.1) κ)
    (i2 : Integrable (fun p => p.2) κ) (φ : ℝ →ᵇ ℝ) :
    |∫ p, φ p.1 * (cutAt c p.2 - cutAt c p.1) ∂κ - ∫ p, φ p.1 * (p.2 - p.1) ∂κ| ≤
      ‖φ‖ * (∫ p, (p.2 - min p.2 c) ∂κ + ∫ p, (p.1 - min p.1 c) ∂κ) := by
  have mφ : AEStronglyMeasurable (fun p : ℝ × ℝ => φ p.1) κ :=
    (φ.continuous.comp continuous_fst).aestronglyMeasurable
  have bφ : ∀ᵐ p : ℝ × ℝ ∂κ, ‖φ p.1‖ ≤ ‖φ‖ := ae_of_all _ fun p => φ.norm_coe_le_norm _
  have j1 : Integrable (fun p : ℝ × ℝ => p.1 - min p.1 c) κ := i1.sub (i1.inf (integrable_const c))
  have j2 : Integrable (fun p : ℝ × ℝ => p.2 - min p.2 c) κ := i2.sub (i2.inf (integrable_const c))
  have i3 : Integrable (fun p : ℝ × ℝ => φ p.1 * (cutAt c p.2 - cutAt c p.1)) κ := by
    refine Integrable.bdd_mul ?_ mφ bφ
    have hcut : Continuous (cutAt c) := by unfold cutAt; fun_prop
    refine Integrable.of_bound ((hcut.comp continuous_snd).sub
      (hcut.comp continuous_fst)).aestronglyMeasurable (c + c) (ae_of_all _ fun p => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (abs_cutAt_le hc _) (abs_cutAt_le hc _))
  have i4 : Integrable (fun p : ℝ × ℝ => φ p.1 * (p.2 - p.1)) κ := (i2.sub i1).bdd_mul mφ bφ
  rw [← integral_sub i3 i4, ← integral_add j2 j1, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((j2.add j1).const_mul _) ?_
  filter_upwards [h1, h2] with p hp1 hp2
  rw [cutAt_eq hc hp1.le, cutAt_eq hc hp2.le, ← mul_sub, norm_mul]
  refine mul_le_mul (φ.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
  have a1 : 0 ≤ p.1 - min p.1 c := sub_nonneg.mpr (min_le_left _ _)
  have a2 : 0 ≤ p.2 - min p.2 c := sub_nonneg.mpr (min_le_left _ _)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Strassen's theorem for distributions on `(0, ∞)` with a finite mean.** If the means agree
and `E[min(Y, x)] ≤ E[min(X, x)]` for all `x ≥ 0`, there is a martingale coupling of `X` and
`Y`. -/
theorem exists_coupling_of_min (hμ : ∀ᵐ t ∂μ, 0 < t) (hν : ∀ᵐ t ∂ν, 0 < t)
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hmin : ∀ x, 0 ≤ x → ∫ t, min t x ∂ν ≤ ∫ t, min t x ∂μ) :
    ∃ κ : Measure (ℝ × ℝ), IsProbabilityMeasure κ ∧ κ.map Prod.fst = μ ∧ κ.map Prod.snd = ν ∧
      ∀ φ : ℝ →ᵇ ℝ, ∫ p, φ p.1 * (p.2 - p.1) ∂κ = 0 := by
  set a : ℕ → ℝ := fun n => n + 1 with ha
  set b : ℕ → ℝ := fun n => max (a n) (tailMean μ (a n)) with hb
  have ha0 (n : ℕ) : 0 < a n := by simp only [ha]; positivity
  have hat : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hbt : Tendsto b atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hat
  have hb0 (n : ℕ) : 0 < b n := (ha0 n).trans_le (le_max_left _ _)
  have hfin (n : ℕ) := exists_truncated_coupling hμ hν iμ iν hmean hmin (ha0 n)
    (le_max_left (a n) (tailMean μ (a n))) (le_max_right _ _)
  choose κ hprob hfst hsnd hmart using hfin
  have mμ (n : ℕ) := (collapse_measurable μ (a n)).aemeasurable (μ := μ)
  have mν (n : ℕ) := (collapse_measurable ν (b n)).aemeasurable (μ := ν)
  -- expectations of functions of one coordinate
  have e1 (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
      ∫ p, g p.1 ∂(κ n) = ∫ t, g (collapse μ (a n) t) ∂μ := by
    rw [← integral_map (φ := Prod.fst) measurable_fst.aemeasurable hg.aestronglyMeasurable,
      hfst n, integral_map (mμ n) hg.aestronglyMeasurable]
  have e2 (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
      ∫ p, g p.2 ∂(κ n) = ∫ t, g (collapse ν (b n) t) ∂ν := by
    rw [← integral_map (φ := Prod.snd) measurable_snd.aemeasurable hg.aestronglyMeasurable,
      hsnd n, integral_map (mν n) hg.aestronglyMeasurable]
  have p1 (n : ℕ) : ∀ᵐ p ∂(κ n), 0 < p.1 := by
    have h : ∀ᵐ t ∂((κ n).map Prod.fst), 0 < t := by
      rw [hfst n]
      exact (ae_map_iff (mμ n) measurableSet_Ioi).mpr
        ((collapse_pos iμ hμ (ha0 n)).mono fun t ht => ht.1)
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have p2 (n : ℕ) : ∀ᵐ p ∂(κ n), 0 < p.2 := by
    have h : ∀ᵐ t ∂((κ n).map Prod.snd), 0 < t := by
      rw [hsnd n]
      exact (ae_map_iff (mν n) measurableSet_Ioi).mpr
        ((collapse_pos iν hν (hb0 n)).mono fun t ht => ht.1)
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have q1 (n : ℕ) : Integrable (fun p : ℝ × ℝ => p.1) (κ n) := by
    refine (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp ?_
    rw [hfst n]
    exact (integrable_map_measure aestronglyMeasurable_id (mμ n)).mpr
      (collapse_split (a n) iμ).1
  have q2 (n : ℕ) : Integrable (fun p : ℝ × ℝ => p.2) (κ n) := by
    refine (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp ?_
    rw [hsnd n]
    exact (integrable_map_measure aestronglyMeasurable_id (mν n)).mpr
      (collapse_split (b n) iν).1
  -- tightness from Markov's inequality
  set m : ℝ := ∫ x, x ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae (hμ.mono fun t ht => ht.le)
  set u : ℕ → ℝ≥0 := fun j => Real.toNNReal (2 * m / (j + 1)) with hu
  have hut : Tendsto u atTop (𝓝 0) := by
    have h := tendsto_real_toNNReal
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * m)).comp (tendsto_add_atTop_nat 1))
    simpa [hu, Function.comp_def] using h
  set K : ℕ → Set (ℝ × ℝ) := fun j => Set.Icc 0 (j + 1 : ℝ) ×ˢ Set.Icc 0 (j + 1 : ℝ) with hK
  have hKmono : Monotone K := fun i j hij => by
    have : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
    exact Set.prod_mono (Set.Icc_subset_Icc_right this) (Set.Icc_subset_Icc_right this)
  have hS := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hut
    (fun j => (isCompact_Icc.prod isCompact_Icc : IsCompact (K j))) (Or.inr hKmono)
  let P : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun n => ⟨κ n, hprob n⟩
  have hPS (n : ℕ) : P n ∈ {R : ProbabilityMeasure (ℝ × ℝ) | ∀ j, R (K j)ᶜ ≤ u j} := by
    intro j
    have hj : (0 : ℝ) < j + 1 := by positivity
    have hpn := hprob n
    have m1 : (j + 1 : ℝ) * (κ n).real {p | (j + 1 : ℝ) ≤ p.1} ≤ m := by
      have h := mul_meas_ge_le_integral_of_nonneg ((p1 n).mono fun p hp => hp.le) (q1 n)
        (j + 1 : ℝ)
      rwa [e1 n (fun t => t) continuous_id, collapse_mean iμ] at h
    have m2 : (j + 1 : ℝ) * (κ n).real {p | (j + 1 : ℝ) ≤ p.2} ≤ m := by
      have h := mul_meas_ge_le_integral_of_nonneg ((p2 n).mono fun p hp => hp.le) (q2 n)
        (j + 1 : ℝ)
      rwa [e2 n (fun t => t) continuous_id, collapse_mean iν, ← hmean] at h
    have hle : (κ n).real (K j)ᶜ ≤ 2 * m / (j + 1) := by
      have h1 : (κ n).real (K j)ᶜ ≤
          (κ n).real ({p | (j + 1 : ℝ) ≤ p.1} ∪ {p | (j + 1 : ℝ) ≤ p.2}) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [p1 n, p2 n] with p h1 h2 hp
        by_contra hn
        have hn' : ¬((j + 1 : ℝ) ≤ p.1 ∨ (j + 1 : ℝ) ≤ p.2) := hn
        push Not at hn'
        exact hp ⟨⟨h1.le, hn'.1.le⟩, ⟨h2.le, hn'.2.le⟩⟩
      have h2 := measureReal_union_le (μ := κ n) {p | (j + 1 : ℝ) ≤ p.1} {p | (j + 1 : ℝ) ≤ p.2}
      rw [le_div_iff₀ hj]
      nlinarith
    rw [← NNReal.coe_le_coe, hu, Real.coe_toNNReal _ (by positivity)]
    exact hle
  obtain ⟨Q, -, hQ⟩ := hS.exists_mapClusterPt (f := atTop) (u := P)
    (tendsto_principal.mpr (Eventually.of_forall hPS))
  have hlim (F : ℝ × ℝ →ᵇ ℝ) (c : ℝ)
      (hc : Tendsto (fun n => ∫ p, F p ∂(κ n)) atTop (𝓝 c)) :
      ∫ p, F p ∂(Q : Measure (ℝ × ℝ)) = c :=
    MWG.ChoiceUnderUncertainty.eq_of_mapClusterPt_of_tendsto hQ
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F) hc
  have hQp : IsProbabilityMeasure (Q : Measure (ℝ × ℝ)) := inferInstance
  have hQ1 : (Q : Measure (ℝ × ℝ)).map Prod.fst = μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    refine hlim (f.compContinuous ⟨Prod.fst, continuous_fst⟩) _ ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    simp_rw [e1 _ f f.continuous]
    exact collapse_tendsto f hat
  have hQ2 : (Q : Measure (ℝ × ℝ)).map Prod.snd = ν := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    refine hlim (f.compContinuous ⟨Prod.snd, continuous_snd⟩) _ ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    simp_rw [e2 _ f f.continuous]
    exact collapse_tendsto f hbt
  refine ⟨Q, hQp, hQ1, hQ2, fun φ => ?_⟩
  have r1 : ∀ᵐ p ∂(Q : Measure (ℝ × ℝ)), 0 < p.1 := by
    rw [← hQ1] at hμ; exact ae_of_ae_map measurable_fst.aemeasurable hμ
  have r2 : ∀ᵐ p ∂(Q : Measure (ℝ × ℝ)), 0 < p.2 := by
    rw [← hQ2] at hν; exact ae_of_ae_map measurable_snd.aemeasurable hν
  have s1 : Integrable (fun p : ℝ × ℝ => p.1) (Q : Measure (ℝ × ℝ)) := by
    have h := iμ
    rw [← hQ1] at h
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mp h
  have s2 : Integrable (fun p : ℝ × ℝ => p.2) (Q : Measure (ℝ × ℝ)) := by
    have h := iν
    rw [← hQ2] at h
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mp h
  -- the error of truncation at `c` is bounded uniformly along the sequence and in the limit
  have hbound (c : ℕ) : |∫ p, φ p.1 * (p.2 - p.1) ∂(Q : Measure (ℝ × ℝ))| ≤
      2 * (‖φ‖ * (∫ t, (t - min t c) ∂ν + ∫ t, (t - min t c) ∂μ)) := by
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    set B := ‖φ‖ * (∫ t, (t - min t c) ∂ν + ∫ t, (t - min t c) ∂μ) with hB
    have hcut : Continuous (cutAt c) := by unfold cutAt; fun_prop
    let H : ℝ × ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => φ p.1 * (cutAt c p.2 - cutAt c p.1))
      ((φ.continuous.comp continuous_fst).mul
        ((hcut.comp continuous_snd).sub (hcut.comp continuous_fst))) (‖φ‖ * (c + c)) (fun p => by
          rw [norm_mul]
          exact mul_le_mul (φ.norm_coe_le_norm _) ((norm_sub_le _ _).trans
            (add_le_add (abs_cutAt_le hc _) (abs_cutAt_le hc _)))
            (norm_nonneg _) (norm_nonneg _))
    have hexc : Continuous fun t : ℝ => t - min t c := by fun_prop
    have hseq (n : ℕ) : ∫ p, H p ∂(κ n) ∈ Set.Icc (-B) B := by
      have hpn := hprob n
      have h := cutAt_error hc (p1 n) (p2 n) (q1 n) (q2 n) φ
      rw [hmart n φ, sub_zero, e1 n _ hexc, e2 n _ hexc] at h
      have h1 : ∫ t, (collapse μ (a n) t - min (collapse μ (a n) t) c) ∂μ ≤
          ∫ t, (t - min t c) ∂μ := by
        rw [integral_sub (collapse_split _ iμ).1 (collapse_split _ (integrable_min iμ c)).1,
          integral_sub iμ (integrable_min iμ c), collapse_mean iμ]
        exact sub_le_sub_left (min_le_collapse iμ _ _) _
      have h2 : ∫ t, (collapse ν (b n) t - min (collapse ν (b n) t) c) ∂ν ≤
          ∫ t, (t - min t c) ∂ν := by
        rw [integral_sub (collapse_split _ iν).1 (collapse_split _ (integrable_min iν c)).1,
          integral_sub iν (integrable_min iν c), collapse_mean iν]
        exact sub_le_sub_left (min_le_collapse iν _ _) _
      exact abs_le.mp (h.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h1) (norm_nonneg _)))
    have hQH : ∫ p, H p ∂(Q : Measure (ℝ × ℝ)) ∈ Set.Icc (-B) B := by
      have h1 : MapClusterPt (∫ p, H p ∂(Q : Measure (ℝ × ℝ))) atTop
          (fun n => ∫ p, H p ∂(κ n)) := hQ.continuousAt_comp
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction H).continuousAt
      exact isClosed_Icc.mem_of_mapClusterPt h1 (Eventually.of_forall hseq)
    have h := cutAt_error hc r1 r2 s1 s2 φ
    have t1 : ∫ p : ℝ × ℝ, (p.1 - min p.1 c) ∂(Q : Measure (ℝ × ℝ)) = ∫ t, (t - min t c) ∂μ := by
      rw [← integral_map (φ := Prod.fst) (f := fun t : ℝ => t - min t c)
        measurable_fst.aemeasurable hexc.aestronglyMeasurable, hQ1]
    have t2 : ∫ p : ℝ × ℝ, (p.2 - min p.2 c) ∂(Q : Measure (ℝ × ℝ)) = ∫ t, (t - min t c) ∂ν := by
      rw [← integral_map (φ := Prod.snd) (f := fun t : ℝ => t - min t c)
        measurable_snd.aemeasurable hexc.aestronglyMeasurable, hQ2]
    rw [t1, t2, ← hB] at h
    have h3 : |∫ p, φ p.1 * (cutAt c p.2 - cutAt c p.1) ∂(Q : Measure (ℝ × ℝ))| ≤ B :=
      abs_le.mpr hQH
    rw [abs_le] at h h3 ⊢
    constructor <;> linarith [h.1, h.2, h3.1, h3.2]
  have hz := (((tendsto_excess iν).add (tendsto_excess iμ)).const_mul ‖φ‖).const_mul 2
  rw [add_zero, mul_zero, mul_zero] at hz
  exact abs_nonpos_iff.mp (ge_of_tendsto' hz hbound)

/-- Distributions on `(0, ∞)` with the same finite mean and `E[min(Y, x)] ≤ E[min(X, x)]` for
all `x ≥ 0`: `Y` is a mean-preserving spread of `X`. -/
theorem meanPreservingSpread_of_min (hμ : ∀ᵐ t ∂μ, 0 < t) (hν : ∀ᵐ t ∂ν, 0 < t)
    (iμ : Integrable (fun x => x) μ) (iν : Integrable (fun x => x) ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hmin : ∀ x, 0 ≤ x → ∫ t, min t x ∂ν ≤ ∫ t, min t x ∂μ) :
    MWG.ChoiceUnderUncertainty.IsMeanPreservingSpread μ ν := by
  obtain ⟨κ, hκ, h1, h2, h3⟩ := exists_coupling_of_min hμ hν iμ iν hmean hmin
  exact meanPreservingSpread_of_coupling iμ iν h1 h2 h3

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples for the stochastic orders and for joint densities

None of the implications of Figure B.2 (Krishna, *Auction Theory*, p. 278) can be reversed, and
neither of hazard rate and reverse hazard rate dominance implies the other. Both examples are
compared with the uniform distribution on `[0, 1]`:

* `F(z) = z - z (1 - z)² / 2` dominates it in terms of the reverse hazard rate, hence
  stochastically, but not in terms of the hazard rate, hence not of the likelihood ratio;
* `F(z) = 1 - (1 - z)(1 + z² / 2)` dominates it in terms of the hazard rate, hence
  stochastically, but not in terms of the reverse hazard rate, hence not of the likelihood ratio.

The power distributions `z ^ a` with `a ≥ 1` dominate it in every one of the four orders, the
distribution `3 z² - 2 z³` second-order dominates it, and `x + y` is a joint density on the unit
square under which the two variables are dependent.
-/

namespace Krishna.Foundations

open MeasureTheory ProbabilityTheory Filter Topology

namespace ValueDist

/-- A distribution on `[0, 1]` from a function with a positive continuous derivative on `(0, 1)`
and the values `0` at `0` and `1` at `1`. -/
noncomputable def ofUnitCDF (Φ φ : ℝ → ℝ) (hΦ : Continuous Φ)
    (hd : ∀ x, HasDerivAt Φ (φ x) x) (hφ : Continuous φ) (hpos : ∀ x ∈ Set.Ioo 0 1, 0 < φ x)
    (h0 : Φ 0 = 0) (h1 : Φ 1 = 1) : ValueDist :=
  ofCDF ((1 : ℝ) : EReal) (by exact_mod_cast one_pos) Φ φ (fun x _ => hd x)
    (fun x hx => hpos x (by rwa [openSupport_coe] at hx)) hφ.continuousOn
    (by have h := hΦ.tendsto 0; rw [h0] at h; exact h.mono_left nhdsWithin_le_nhds)
    (by have h := hΦ.tendsto 1; rw [h1] at h; rw [upperEnd_coe]
        exact h.mono_left nhdsWithin_le_nhds)

variable {Φ φ : ℝ → ℝ} {hΦ : Continuous Φ} {hd : ∀ x, HasDerivAt Φ (φ x) x} {hφ : Continuous φ}
  {hpos : ∀ x ∈ Set.Ioo 0 1, 0 < φ x} {h0 : Φ 0 = 0} {h1 : Φ 1 = 1}

theorem ofUnitCDF_ω : (ofUnitCDF Φ φ hΦ hd hφ hpos h0 h1).ω = ((1 : ℝ) : EReal) := rfl

theorem ofUnitCDF_f {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (ofUnitCDF Φ φ hΦ hd hφ hpos h0 h1).f x = φ x := by
  unfold ofUnitCDF
  exact ofCDF_f _ _ _ _ _ (by rwa [openSupport_coe])

theorem ofUnitCDF_F {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (ofUnitCDF Φ φ hΦ hd hφ hpos h0 h1).F x = Φ x := by
  rcases hx.1.eq_or_lt with h | h2
  · rw [← h, F_zero, h0]
  rcases hx.2.eq_or_lt with h | h3
  · rw [h, F_eq_one _ le_rfl, h1]
  · unfold ofUnitCDF
    exact ofCDF_F _ _ _ _ _ (by rw [openSupport_coe]; exact ⟨h2, h3⟩)

/-- `F(z) = z - z (1 - z)² / 2` on `[0, 1]`. -/
noncomputable def reverseOnlyDist : ValueDist :=
  ofUnitCDF (fun z => z - z * (1 - z) ^ 2 / 2) (fun z => 1 - (1 - z) ^ 2 / 2 + z * (1 - z))
    (by fun_prop)
    (fun z => by
      have h := (hasDerivAt_id z).sub
        (((hasDerivAt_id z).mul (((hasDerivAt_id z).const_sub 1).pow 2)).div_const 2)
      exact h.congr_deriv (by simp; ring))
    (by fun_prop) (fun z hz => by nlinarith [hz.1, hz.2, mul_pos hz.1 (sub_pos.mpr hz.2)])
    (by norm_num) (by norm_num)

/-- `F(z) = 1 - (1 - z)(1 + z² / 2)` on `[0, 1]`. -/
noncomputable def hazardOnlyDist : ValueDist :=
  ofUnitCDF (fun z => 1 - (1 - z) * (1 + z ^ 2 / 2)) (fun z => 1 - z + 3 * z ^ 2 / 2)
    (by fun_prop)
    (fun z => by
      have h := (((hasDerivAt_id z).const_sub 1).mul
        ((((hasDerivAt_id z).pow 2).div_const 2).const_add 1)).const_sub 1
      exact h.congr_deriv (by simp; ring))
    (by fun_prop) (fun z hz => by nlinarith [hz.1, hz.2, mul_pos hz.1 hz.1])
    (by norm_num) (by norm_num)

/-- **Figure B.2** (Krishna, p. 278), strictness on the right. Reverse hazard rate dominance, and
hence first-order dominance, implies neither hazard rate nor likelihood ratio dominance. -/
theorem figure_B_2_strict_reverse :
    reverseOnlyDist.ω = (uniformDist 1 one_pos).ω ∧
      reverseOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) ∧
      reverseOnlyDist.FirstOrderDominates (uniformDist 1 one_pos) ∧
      ¬ reverseOnlyDist.HazardRateDominates (uniformDist 1 one_pos) ∧
      ¬ reverseOnlyDist.LikelihoodRatioDominates (uniformDist 1 one_pos) := by
  have hω : reverseOnlyDist.ω = (uniformDist 1 one_pos).ω := rfl
  have hr : reverseOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) := by
    intro z hz
    replace hz : z ∈ Set.Ioo 0 1 := by rwa [← openSupport_coe]
    have hF := reverseOnlyDist.F_pos hz.1
    have hF1 : reverseOnlyDist.F z = z - z * (1 - z) ^ 2 / 2 :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : reverseOnlyDist.f z = 1 - (1 - z) ^ 2 / 2 + z * (1 - z) := ofUnitCDF_f hz
    rw [reverseHazardRate, reverseHazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), div_le_div_iff₀ (by simpa using hz.1) hF,
      hF1, hf1]
    nlinarith [mul_pos (mul_pos hz.1 hz.1) (sub_pos.mpr hz.2)]
  have hn : ¬ reverseOnlyDist.HazardRateDominates (uniformDist 1 one_pos) := by
    intro h
    have hz : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have h2 := h (3 / 4) (by change (3 / 4 : ℝ) ∈ openSupport ((1 : ℝ) : EReal)
                             rwa [openSupport_coe])
    have hF1 : reverseOnlyDist.F (3 / 4) = 3 / 4 - 3 / 4 * (1 - 3 / 4) ^ 2 / 2 :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : reverseOnlyDist.f (3 / 4) = 1 - (1 - 3 / 4) ^ 2 / 2 + 3 / 4 * (1 - 3 / 4) :=
      ofUnitCDF_f hz
    rw [hazardRate, hazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), hF1, hf1] at h2
    norm_num at h2
  exact ⟨hω, hr, hr.firstOrderDominates hω, hn, fun h => hn (h.hazardRateDominates hω)⟩

/-- **Figure B.2** (Krishna, p. 278), strictness on the left. Hazard rate dominance, and hence
first-order dominance, implies neither reverse hazard rate nor likelihood ratio dominance. -/
theorem figure_B_2_strict_hazard :
    hazardOnlyDist.ω = (uniformDist 1 one_pos).ω ∧
      hazardOnlyDist.HazardRateDominates (uniformDist 1 one_pos) ∧
      hazardOnlyDist.FirstOrderDominates (uniformDist 1 one_pos) ∧
      ¬ hazardOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) ∧
      ¬ hazardOnlyDist.LikelihoodRatioDominates (uniformDist 1 one_pos) := by
  have hω : hazardOnlyDist.ω = (uniformDist 1 one_pos).ω := rfl
  have hr : hazardOnlyDist.HazardRateDominates (uniformDist 1 one_pos) := by
    intro z hz
    have hS := hazardOnlyDist.one_sub_F_pos hz.2
    replace hz : z ∈ Set.Ioo 0 1 := by rwa [← openSupport_coe]
    have hF1 : hazardOnlyDist.F z = 1 - (1 - z) * (1 + z ^ 2 / 2) :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : hazardOnlyDist.f z = 1 - z + 3 * z ^ 2 / 2 := ofUnitCDF_f hz
    have h2 := sub_pos.mpr hz.2
    rw [hazardRate, hazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), div_le_div_iff₀ hS (by simpa using h2),
      hF1, hf1]
    nlinarith [mul_pos (mul_pos hz.1 h2) h2]
  have hn : ¬ hazardOnlyDist.ReverseHazardRateDominates (uniformDist 1 one_pos) := by
    intro h
    have hz : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
    have h2 := h (1 / 4) (by change (1 / 4 : ℝ) ∈ openSupport ((1 : ℝ) : EReal)
                             rwa [openSupport_coe])
    have hF1 : hazardOnlyDist.F (1 / 4) = 1 - (1 - 1 / 4) * (1 + (1 / 4) ^ 2 / 2) :=
      ofUnitCDF_F (Set.Ioo_subset_Icc_self hz)
    have hf1 : hazardOnlyDist.f (1 / 4) = 1 - 1 / 4 + 3 * (1 / 4) ^ 2 / 2 := ofUnitCDF_f hz
    rw [reverseHazardRate, reverseHazardRate, uniformDist_f one_pos hz,
      uniformDist_F one_pos (Set.Ioo_subset_Icc_self hz), hF1, hf1] at h2
    norm_num at h2
  exact ⟨hω, hr, hr.firstOrderDominates hω, hn, fun h => hn (h.reverseHazardRateDominates hω)⟩

/-- For `a ≥ b > 0` the distribution `z ^ a` dominates `z ^ b` in terms of the likelihood ratio,
hence in all four orders. -/
theorem powerDist_likelihoodRatioDominates {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    (powerDist a (hb.trans_le hab)).LikelihoodRatioDominates (powerDist b hb) := by
  have ha := hb.trans_le hab
  intro x hx y hy hxy
  rw [powerDist_ω, openSupport_coe] at hx hy
  have key (z : ℝ) (hz : z ∈ Set.Ioo 0 1) :
      (powerDist a ha).f z / (powerDist b hb).f z = a / b * z ^ (a - b) := by
    rw [powerDist_f ha hz, powerDist_f hb hz, mul_div_mul_comm, ← Real.rpow_sub hz.1]
    congr 2; ring
  rw [key x hx, key y hy]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hxy.le (sub_nonneg.mpr hab))
    (div_nonneg ha.le hb.le)

/-- `F(z) = 3 z² - 2 z³` on `[0, 1]`, with density `6 z (1 - z)`. -/
noncomputable def peakedDist : ValueDist :=
  ofUnitCDF (fun z => 3 * z ^ 2 - 2 * z ^ 3) (fun z => 6 * z * (1 - z)) (by fun_prop)
    (fun z => by
      have h := (((hasDerivAt_id z).pow 2).const_mul 3).sub
        (((hasDerivAt_id z).pow 3).const_mul 2)
      exact h.congr_deriv (by simp; ring))
    (by fun_prop)
    (fun z hz => mul_pos (mul_pos (by norm_num) hz.1) (sub_pos.mpr hz.2))
    (by norm_num) (by norm_num)

/-- **p. 279** (Krishna), an instance: the density `6 z (1 - z)` second-order stochastically
dominates the uniform one, which is therefore a mean-preserving spread of it; neither
stochastically dominates the other. -/
theorem peakedDist_secondOrderDominates :
    peakedDist.SecondOrderDominates (uniformDist 1 one_pos) ∧
      (uniformDist 1 one_pos).IsSpreadOf peakedDist ∧
      ¬ peakedDist.FirstOrderDominates (uniformDist 1 one_pos) ∧
      ¬ (uniformDist 1 one_pos).FirstOrderDominates peakedDist := by
  have hF {z : ℝ} (hz : z ∈ Set.Icc 0 1) : peakedDist.F z = 3 * z ^ 2 - 2 * z ^ 3 :=
    ofUnitCDF_F hz
  have hI {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
      ∫ t in (0 : ℝ)..x, peakedDist.F t = x ^ 3 - x ^ 4 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => 3 * t ^ 2 - 2 * t ^ 3) fun t ht => by
        rw [Set.uIcc_of_le hx.1] at ht
        exact hF ⟨ht.1, ht.2.trans hx.2⟩,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow]
    norm_num
    ring
  have hU {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
      ∫ t in (0 : ℝ)..x, (uniformDist 1 one_pos).F t = x ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => t) fun t ht => by
        rw [Set.uIcc_of_le hx.1] at ht
        simp only
        rw [uniformDist_F one_pos ⟨ht.1, ht.2.trans hx.2⟩, div_one], integral_id]
    ring
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hs : peakedDist.SecondOrderDominates (uniformDist 1 one_pos) := by
    refine (secondOrderDominates_iff_of_finite (w := 1) rfl rfl).mpr ⟨fun x hx => ?_, ?_⟩
    · rw [hI hx, hU hx]
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1 - x))]
    · rw [hI h1, hU h1]; norm_num
  have iU := (uniformDist 1 one_pos).integrable_id_of_finite (EReal.coe_lt_top 1)
  have iP := peakedDist.integrable_id_of_finite (EReal.coe_lt_top 1)
  refine ⟨hs, (secondOrderDominates_iff_isSpreadOf (D := peakedDist)
    (E := uniformDist 1 one_pos) rfl iP iU (hs.mean_eq iU)).mp hs,
    fun h => ?_, fun h => ?_⟩
  · have h2 := h (3 / 4)
    rw [hF (by norm_num), uniformDist_F one_pos (by norm_num)] at h2
    norm_num at h2
  · have h2 := h (1 / 4)
    rw [hF (by norm_num), uniformDist_F one_pos (by norm_num)] at h2
    norm_num at h2

end ValueDist

/-! ## A joint density with dependent variables -/

namespace JointDist

/-- The function `x + y` on the unit square, zero elsewhere. -/
noncomputable def sumDensity (x y : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun p => p.1 + p.2) (x, y)

theorem integral_sumDensity_section {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, sumDensity x y = x + 1 / 2 := by
  have h : (fun y => sumDensity x y) = (Set.Icc (0 : ℝ) 1).indicator fun y => x + y := by
    ext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, sumDensity, Set.indicator_of_mem (Set.mk_mem_prod hx hy)]
    · rw [Set.indicator_of_notMem hy, sumDensity, Set.indicator_of_notMem fun h => hy h.2]
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]
  simp

theorem integrable_sumDensity :
    Integrable (Function.uncurry sumDensity) (volume.prod volume) := by
  have h : Continuous fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

/-- The joint density `f(x, y) = x + y` on the unit square. -/
noncomputable def sumDist : JointDist where
  ωX := ((1 : ℝ) : EReal)
  ωY := ((1 : ℝ) : EReal)
  f := sumDensity
  ωX_pos := by exact_mod_cast one_pos
  ωY_pos := by exact_mod_cast one_pos
  f_nonneg := fun x y => Set.indicator_nonneg (fun p hp => add_nonneg hp.1.1 hp.2.1) _
  f_pos := fun x y hx hy => by
    rw [openSupport_coe] at hx hy
    rw [sumDensity, Set.indicator_of_mem
      (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy))]
    exact add_pos hx.1 hy.1
  f_zero := fun x y h => by
    rw [closedSupport_coe] at h
    exact Set.indicator_of_notMem (fun h' => h.elim (fun h1 => h1 h'.1) fun h1 => h1 h'.2) _
  f_cont := by
    rw [openSupport_coe]
    have h : Continuous fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    refine h.continuousOn.congr fun p hp => ?_
    rw [Function.uncurry, sumDensity, Set.indicator_of_mem
      (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hp.1) (Set.Ioo_subset_Icc_self hp.2))]
  f_int := integrable_sumDensity
  f_one := by
    have hs : (fun x => ∫ y, sumDensity x y) =
        (Set.Icc (0 : ℝ) 1).indicator fun x => x + 1 / 2 := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, integral_sumDensity_section hx]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ y, sumDensity x y = 0 := fun y => Set.indicator_of_notMem (fun h => hx h.1) _
        simp [h0]
    rw [integral_prod _ integrable_sumDensity]
    change ∫ x, ∫ y, sumDensity x y = 1
    rw [hs, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const, integral_id]
    norm_num

/-- **p. 272** (Krishna), an instance with dependence: under the joint density `x + y` on the unit
square the marginal density of `X` is `x + 1/2`, and `X` and `Y` are not independent. -/
theorem sumDist_not_indep :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, sumDist.margX x = x + 1 / 2) ∧
      ¬ IndepFun Prod.fst Prod.snd sumDist.law := by
  have hX : ∀ x ∈ Set.Icc (0 : ℝ) 1, sumDist.margX x = x + 1 / 2 := fun x hx =>
    integral_sumDensity_section hx
  refine ⟨hX, fun h => ?_⟩
  have hz : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hS : (1 / 4 : ℝ) ∈ openSupport ((1 : ℝ) : EReal) := by rwa [openSupport_coe]
  have h1 := sumDist.indepFun_iff.mp h _ hS _ hS
  have hY : sumDist.margY (1 / 4) = 1 / 4 + 1 / 2 := by
    rw [← integral_sumDensity_section (Set.Ioo_subset_Icc_self hz)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change sumDensity x (1 / 4) = sumDensity (1 / 4) x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [sumDensity, sumDensity,
        Set.indicator_of_mem (Set.mk_mem_prod hx (Set.Ioo_subset_Icc_self hz)),
        Set.indicator_of_mem (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hz) hx),
        add_comm]
    · rw [sumDensity, sumDensity, Set.indicator_of_notMem fun h => hx h.1,
        Set.indicator_of_notMem fun h => hx h.2]
  have hf : sumDist.f (1 / 4) (1 / 4) = 1 / 4 + 1 / 4 := by
    change sumDensity (1 / 4) (1 / 4) = _
    rw [sumDensity, Set.indicator_of_mem
      (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hz) (Set.Ioo_subset_Icc_self hz))]
  rw [hf, hX _ (Set.Ioo_subset_Icc_self hz), hY] at h1
  norm_num at h1

end JointDist

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# One player's signal and the others' signals

Tools for independent draws `(X_i)_{i ∈ ι}`, used throughout Krishna, *Auction Theory*:

* `measurePreserving_own_others`: the pair (own signal, others' signals) has the product law, so
  expectations are iterated integrals, first over the others' signals (`integral_own_others`,
  `lintegral_own_others`);
* `ae_ne_of_ne`: ties between independent draws without atoms have probability zero.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- For independent signals, player `i`'s signal and the vector of the others' signals are
independent, with their original laws. -/
theorem measurePreserving_own_others (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : ι) :
    MeasurePreserving (fun x : ∀ j, X j => (x i, fun j : {j // j ≠ i} => x j)) (Measure.pi μ)
      ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd X fun j => j = i)
      (Measure.pi μ) ((Measure.pi fun j : {j // j = i} => μ j).prod
        (Measure.pi fun j : {j // ¬ j = i} => μ j)) := by
    convert measurePreserving_piEquivPiSubtypeProd μ (fun j => j = i)
  have h2 := measurePreserving_piUnique (ι := {j // j = i}) (fun j => μ j)
  exact (h2.prod (MeasurePreserving.id (Measure.pi fun j : {j // ¬ j = i} => μ j))).comp h1

/-- Expectations of nonnegative functions of independent signals, integrating first over the
others' signals. -/
theorem lintegral_own_others (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {h : X i × (∀ j : {j // j ≠ i}, X j) → ENNReal} (hh : Measurable h) :
    ∫⁻ x, h (x i, fun j : {j // j ≠ i} => x j) ∂(Measure.pi μ) =
      ∫⁻ t, ∫⁻ y, h (t, y) ∂(Measure.pi fun j : {j // j ≠ i} => μ j) ∂(μ i) := by
  rw [(measurePreserving_own_others μ i).lintegral_comp hh, lintegral_prod _ hh.aemeasurable]

/-- Expectations of functions of independent signals, integrating first over the others'
signals. -/
theorem integral_own_others (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {h : X i × (∀ j : {j // j ≠ i}, X j) → ℝ}
    (hh : Integrable h ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j))) :
    ∫ x, h (x i, fun j : {j // j ≠ i} => x j) ∂(Measure.pi μ) =
      ∫ t, ∫ y, h (t, y) ∂(Measure.pi fun j : {j // j ≠ i} => μ j) ∂(μ i) := by
  have hp := measurePreserving_own_others μ i
  rw [← integral_prod _ hh, ← hp.map_eq, integral_map hp.measurable.aemeasurable]
  rw [hp.map_eq]
  exact hh.aestronglyMeasurable

omit [DecidableEq ι] in
/-- Independent real draws from laws without atoms are almost surely different. -/
theorem ae_ne_of_ne (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] {i j : ι} (hij : i ≠ j) :
    ∀ᵐ x ∂(Measure.pi μ), x i ≠ x j := by
  classical
  have hp := measurePreserving_own_others μ i
  have hs : MeasurableSet {p : ℝ × ({j // j ≠ i} → ℝ) | p.1 = p.2 ⟨j, hij.symm⟩} :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply _).comp measurable_snd)
  have h0 : ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j))
      {p : ℝ × ({j // j ≠ i} → ℝ) | p.1 = p.2 ⟨j, hij.symm⟩} = 0 := by
    rw [Measure.measure_prod_null hs]
    refine Filter.Eventually.of_forall fun t => ?_
    have := Measure.pi_hyperplane (fun j : {j // j ≠ i} => μ j) ⟨j, hij.symm⟩ t
    simpa [Set.preimage, eq_comm] using this
  rw [← hp.measure_preimage hs.nullMeasurableSet] at h0
  rw [ae_iff]
  simpa using h0

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Order statistics: definition and distribution functions

Krishna, *Auction Theory*, Appendix C, pp. 281-282.

* `orderStat k x` is the `k`-th highest of the numbers `x i`, `i ∈ ι`, for any finite index type
  `ι`; `k` counts from `1`, as in the book (`Y₁ ≥ Y₂ ≥ ⋯`). `exists_orderStat_rearrangement`
  shows that these numbers are a decreasing rearrangement of the `x i`.
* `orderStatLaw μ n k` is the law of `Y_k` for `n` independent draws from `μ`
  (`map_orderStat_pi`: the same for every index type with `n` elements), and
  `orderStatCDF μ n k` is its distribution function, the book's `F_k^{(n)}`.
* The distribution function of every order statistic (`orderStatCDF_eq_sum`), (C.1), (C.2), the
  relation between sample sizes `n` and `n - 1`, and monotonicity in first-order stochastic
  dominance, for every `k`.

The distribution functions are proved for an arbitrary probability measure `μ` on `ℝ`; densities
are in `OrderStatisticsLaws`.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Definition -/

/-- Krishna, p. 281: the `k`-th highest value `Y_k` of a finite family, `k = 1, 2, …`: the least
number exceeded by fewer than `k` members of the family. It is `0` when `k = 0` or `k` is larger
than the size of the family. -/
noncomputable def orderStat (k : ℕ) (x : ι → ℝ) : ℝ :=
  sInf {y : ℝ | (Finset.univ.filter fun i => y < x i).card < k}

/-- Krishna, p. 282: the vector `(Y₁, …, Y_n)`, indexed from `0`. -/
noncomputable def orderStats (n : ℕ) (x : ι → ℝ) : Fin n → ℝ :=
  fun k => orderStat (k + 1) x

/-- For a decreasing vector, at most `k` entries exceed `y` iff entry `k` (from `0`) does not. -/
theorem orderStat_card_lt_iff_of_antitone {n : ℕ} {z : Fin n → ℝ} (hz : Antitone z) (k : Fin n)
    (y : ℝ) : (Finset.univ.filter fun i => y < z i).card < k + 1 ↔ z k ≤ y := by
  constructor
  · intro h
    by_contra hy
    rw [not_le] at hy
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun i => y < z i := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hy.trans_le (hz hi)⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    have hsub : (Finset.univ.filter fun i => y < z i) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_Iio]
      by_contra hki
      exact absurd ((hz (not_lt.1 hki)).trans h) (not_le.2 (Finset.mem_filter.1 hi).2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- The number of members above `y` does not depend on how the family is indexed. -/
theorem orderStat_card_comp_equiv (e : κ ≃ ι) (x : ι → ℝ) (y : ℝ) :
    (Finset.univ.filter fun j => y < x (e j)).card = (Finset.univ.filter fun i => y < x i).card :=
  Finset.card_equiv e (by simp)

/-- Order statistics do not depend on how the family is indexed. -/
theorem orderStat_comp_equiv (e : κ ≃ ι) (k : ℕ) (x : ι → ℝ) :
    orderStat k (fun j => x (e j)) = orderStat k x := by
  unfold orderStat
  simp only [orderStat_card_comp_equiv e x]

/-- If `e` arranges the family in decreasing order, the order statistics are its entries. -/
theorem orderStat_eq_of_antitone {n : ℕ} (e : Fin n ≃ ι) {x : ι → ℝ}
    (h : Antitone fun j => x (e j)) (k : Fin n) : orderStat (k + 1) x = x (e k) := by
  rw [← orderStat_comp_equiv e]
  unfold orderStat
  simp only [orderStat_card_lt_iff_of_antitone h]
  exact csInf_Ici

/-- A decreasing vector is the vector of its own order statistics. -/
theorem orderStats_eq_self {n : ℕ} {z : Fin n → ℝ} (hz : Antitone z) : orderStats n z = z :=
  funext fun k => orderStat_eq_of_antitone (Equiv.refl _) hz k

/-- Every finite family can be arranged in decreasing order. -/
theorem exists_antitone_equiv {n : ℕ} (hn : Fintype.card ι = n) (x : ι → ℝ) :
    ∃ e : Fin n ≃ ι, Antitone fun j => x (e j) := by
  have e₀ : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨(Tuple.sort fun j => -x (e₀ j)).trans e₀, fun i j hij => ?_⟩
  have := Tuple.monotone_sort (fun j => -x (e₀ j)) hij
  simp only [Function.comp_apply] at this
  simp only [Equiv.trans_apply]
  linarith

/-- **Order statistics** (Krishna, p. 281). The order statistics of `n` numbers are a
rearrangement of them, and `Y₁ ≥ Y₂ ≥ ⋯ ≥ Y_n`. -/
theorem exists_orderStat_rearrangement {n : ℕ} (hn : Fintype.card ι = n) (x : ι → ℝ) :
    Antitone (orderStats n x) ∧ ∃ e : Fin n ≃ ι, ∀ k, orderStats n x k = x (e k) := by
  obtain ⟨e, he⟩ := exists_antitone_equiv hn x
  have h : ∀ k, orderStats n x k = x (e k) := orderStat_eq_of_antitone e he
  exact ⟨fun i j hij => by rw [h, h]; exact he hij, e, h⟩

/-- The `k`-th highest value is at most `y` iff fewer than `k` members of the family exceed
`y`. -/
theorem orderStat_le_iff {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (x : ι → ℝ) (y : ℝ) :
    orderStat k x ≤ y ↔ (Finset.univ.filter fun i => y < x i).card < k := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [orderStat_eq_of_antitone e he ⟨m, by omega⟩, ← orderStat_card_comp_equiv e,
    ← orderStat_card_lt_iff_of_antitone he ⟨m, by omega⟩]

/-- Order statistics decrease in their rank. -/
theorem orderStat_anti {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Fintype.card ι)
    (x : ι → ℝ) : orderStat k x ≤ orderStat j x := by
  rw [orderStat_le_iff (hj.trans hjk) hkn]
  exact ((orderStat_le_iff hj (hjk.trans hkn) x _).1 le_rfl).trans_le hjk

/-- Every order statistic is one of the values. -/
theorem exists_orderStat_eq {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (x : ι → ℝ) :
    ∃ i, orderStat k x = x i := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ⟨_, orderStat_eq_of_antitone e he ⟨m, by omega⟩⟩

/-- Order statistics increase with the values. -/
theorem orderStat_mono {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) {x x' : ι → ℝ}
    (h : ∀ i, x i ≤ x' i) : orderStat k x ≤ orderStat k x' := by
  rw [orderStat_le_iff hk hkn]
  refine lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_)
    ((orderStat_le_iff hk hkn x' _).1 le_rfl)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.trans_le (h i)⟩

/-- Krishna, p. 281: the event `Y₁ ≤ y` is the event that every value is at most `y`. -/
theorem orderStat_one_le_iff [Nonempty ι] (x : ι → ℝ) (y : ℝ) :
    orderStat 1 x ≤ y ↔ ∀ i, x i ≤ y := by
  rw [orderStat_le_iff le_rfl Fintype.card_pos, Nat.lt_one_iff, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  simp

/-- `Y₁ < y` iff every value is below `y`. -/
theorem orderStat_one_lt_iff [Nonempty ι] (x : ι → ℝ) (y : ℝ) :
    orderStat 1 x < y ↔ ∀ i, x i < y := by
  constructor
  · exact fun h i => ((orderStat_one_le_iff x _).1 le_rfl i).trans_lt h
  · intro h
    obtain ⟨i, hi⟩ := exists_orderStat_eq le_rfl Fintype.card_pos x
    exact hi ▸ h i

/-- Every value is at most the highest. -/
theorem le_orderStat_one (x : ι → ℝ) (i : ι) : x i ≤ orderStat 1 x := by
  have : Nonempty ι := ⟨i⟩
  exact (orderStat_one_le_iff x _).1 le_rfl i

/-- A largest value is the highest order statistic. -/
theorem orderStat_one_eq_of_forall_le {x : ι → ℝ} {i : ι} (h : ∀ j, x j ≤ x i) :
    orderStat 1 x = x i := by
  have : Nonempty ι := ⟨i⟩
  exact le_antisymm ((orderStat_one_le_iff x _).2 h) (le_orderStat_one x i)

/-- The highest order statistic is the maximum. -/
theorem orderStat_one_eq_sup' [Nonempty ι] (x : ι → ℝ) :
    orderStat 1 x = Finset.univ.sup' Finset.univ_nonempty x :=
  eq_of_forall_ge_iff fun y => by simp [orderStat_one_le_iff]

/-- For a single value, the highest order statistic is that value. -/
theorem orderStat_one_unique [Unique ι] (x : ι → ℝ) : orderStat 1 x = x default :=
  orderStat_one_eq_of_forall_le fun j => by rw [Unique.eq_default j]

/-- If `i` has a highest value, the second-highest value is the highest among the others. -/
theorem orderStat_two_eq_of_forall_le [DecidableEq ι] {x : ι → ℝ} {i : ι}
    (h : ∀ j, x j ≤ x i) (hn : 2 ≤ Fintype.card ι) :
    orderStat 2 x = orderStat 1 fun j : {j // j ≠ i} => x j := by
  have hcard : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by simp
  have hne : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (by omega)
  refine eq_of_forall_ge_iff fun y => ?_
  rw [orderStat_le_iff (by norm_num) hn, orderStat_one_le_iff]
  constructor
  · intro hc j
    by_contra hj
    rw [not_le] at hj
    have hsub : ({i, j.1} : Finset ι) ⊆ Finset.univ.filter fun l => y < x l := by
      intro l hl
      rw [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.trans_le (h _)⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair j.2.symm] at this
    omega
  · intro hj
    have hsub : (Finset.univ.filter fun l => y < x l) ⊆ {i} := by
      intro l hl
      rw [Finset.mem_singleton]
      by_contra hli
      exact absurd (hj ⟨l, hli⟩) (not_le.2 (Finset.mem_filter.1 hl).2)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega

/-! ### Measurability -/

/-- Order statistics are measurable functions of the values. -/
theorem measurable_orderStat (k : ℕ) : Measurable (orderStat k : (ι → ℝ) → ℝ) := by
  by_cases h : 1 ≤ k ∧ k ≤ Fintype.card ι
  · refine measurable_of_Iic fun y => ?_
    have hset : (orderStat k : (ι → ℝ) → ℝ) ⁻¹' Set.Iic y =
        {x | (∑ i, if y < x i then 1 else 0) < k} := by
      ext x
      rw [Set.mem_preimage, Set.mem_Iic, orderStat_le_iff h.1 h.2, Finset.card_filter]
      rfl
    rw [hset]
    refine measurableSet_lt (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  · have : (orderStat k : (ι → ℝ) → ℝ) = fun _ => 0 := by
      funext x
      unfold orderStat
      rcases Nat.lt_or_ge k 1 with hk | hk
      · obtain rfl : k = 0 := by omega
        simp
      · have hk' : Fintype.card ι < k := not_le.1 fun h' => h ⟨hk, h'⟩
        have : {y : ℝ | (Finset.univ.filter fun i => y < x i).card < k} = Set.univ :=
          Set.eq_univ_of_forall fun y => (Finset.card_le_univ _).trans_lt hk'
        rw [this, Real.sInf_univ]
    rw [this]
    exact measurable_const

/-- The vector of order statistics is a measurable function of the values. -/
theorem measurable_orderStats (n : ℕ) : Measurable (orderStats n : (ι → ℝ) → Fin n → ℝ) :=
  measurable_pi_iff.2 fun k => measurable_orderStat (k + 1)

/-! ### Laws -/

/-- Krishna, p. 281: the law of the `k`-th highest of `n` independent draws from `μ`. -/
noncomputable def orderStatLaw (μ : Measure ℝ) (n k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin n => μ).map (orderStat k)

/-- Krishna, p. 281: the distribution function `F_k^{(n)}` of the `k`-th highest of `n`
independent draws from `μ`. -/
noncomputable def orderStatCDF (μ : Measure ℝ) (n k : ℕ) (y : ℝ) : ℝ :=
  (orderStatLaw μ n k).real (Set.Iic y)

/-- Relabelling independent draws from one law preserves their joint law. -/
theorem orderStat_measurePreserving_equiv (μ : Measure ℝ) [SigmaFinite μ] (e : κ ≃ ι) :
    MeasurePreserving (fun (x : ι → ℝ) j => x (e j)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  have hm : Measurable fun (x : ι → ℝ) j => x (e j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : ι → ℝ) j => x (e j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => s (e.symm i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h j => by simpa using h (e j)⟩
  rw [this, Measure.pi_pi]
  exact e.symm.prod_comp fun j => μ (s j)

/-- The law of an order statistic of independent draws depends only on their number, not on the
index type. -/
theorem map_orderStat_pi (μ : Measure ℝ) [SigmaFinite μ] {n : ℕ} (hn : Fintype.card ι = n)
    (k : ℕ) : (Measure.pi fun _ : ι => μ).map (orderStat k) = orderStatLaw μ n k := by
  have e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  have hp := orderStat_measurePreserving_equiv μ e
  unfold orderStatLaw
  rw [← hp.map_eq, Measure.map_map (measurable_orderStat k) hp.measurable]
  congr 1
  funext x
  exact (orderStat_comp_equiv e k x).symm

/-- The law of an order statistic is a probability measure. -/
theorem isProbabilityMeasure_orderStatLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (n k : ℕ) :
    IsProbabilityMeasure (orderStatLaw μ n k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_orderStat k).aemeasurable).2 inferInstance

/-- `F_k^{(n)}(y)` is the probability of the event `Y_k ≤ y`. -/
theorem orderStatCDF_eq (μ : Measure ℝ) [SigmaFinite μ] {n : ℕ} (hn : Fintype.card ι = n)
    (k : ℕ) (y : ℝ) :
    orderStatCDF μ n k y = (Measure.pi fun _ : ι => μ).real {x | orderStat k x ≤ y} := by
  rw [orderStatCDF, ← map_orderStat_pi μ hn, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_orderStat k) measurableSet_Iic]
  rfl

/-! ### Distribution functions -/

omit [Fintype κ] in
/-- The probability that exactly the draws in `S` exceed `y`. -/
theorem orderStat_measure_filter_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ)
    (S : Finset ι) :
    (Measure.pi fun _ : ι => μ).real {x | (Finset.univ.filter fun i => y < x i) = S} =
      μ.real (Set.Iic y) ^ (Fintype.card ι - S.card) * (1 - μ.real (Set.Iic y)) ^ S.card := by
  classical
  have hset : {x : ι → ℝ | (Finset.univ.filter fun i => y < x i) = S} =
      Set.univ.pi fun i => if i ∈ S then Set.Ioi y else Set.Iic y := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_univ_pi]
    refine forall_congr' fun i => ?_
    split_ifs with hi <;> simp [hi]
  have hcompl : μ.real (Set.Ioi y) = 1 - μ.real (Set.Iic y) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have : ∀ i, (μ (if i ∈ S then Set.Ioi y else Set.Iic y)).toReal =
      if i ∈ S then 1 - μ.real (Set.Iic y) else μ.real (Set.Iic y) := by
    intro i
    split_ifs
    · exact hcompl
    · rfl
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, mul_comm]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

/-- **Distribution of the `k`-th highest of `n` draws**: `Y_k ≤ y` iff fewer than `k` draws exceed
`y`, so `F_k(y) = ∑_{j < k} C(n, j) F(y)^{n-j} (1 - F(y))^j`. (The book gives `k = 1` and `2`.) -/
theorem orderStatCDF_eq_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (y : ℝ) :
    orderStatCDF μ n k y = ∑ j ∈ Finset.range k,
      (n.choose j : ℝ) * (μ.real (Set.Iic y) ^ (n - j) * (1 - μ.real (Set.Iic y)) ^ j) := by
  classical
  have hn : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [orderStatCDF_eq μ hn]
  have hset : {x : Fin n → ℝ | orderStat k x ≤ y} =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card < k),
        {x : Fin n → ℝ | (Finset.univ.filter fun i => y < x i) = S} := by
    ext x
    simp [orderStat_le_iff hk (hn.symm ▸ hkn)]
  have hmeas : ∀ S : Finset (Fin n),
      MeasurableSet {x : Fin n → ℝ | (Finset.univ.filter fun i => y < x i) = S} := by
    intro S
    have : {x : Fin n → ℝ | (Finset.univ.filter fun i => y < x i) = S} =
        ⋂ i, {x : Fin n → ℝ | y < x i ↔ i ∈ S} := by
      ext x
      simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ S
    · simpa [hi] using measurableSet_lt measurable_const (measurable_pi_apply i)
    · simpa [hi] using measurableSet_le (measurable_pi_apply i) measurable_const
  rw [hset, measureReal_biUnion_finset
    (fun S _ T _ hST => Set.disjoint_left.2 fun x hx hx' => hST (hx.symm.trans hx'))
    fun S _ => hmeas S]
  simp only [orderStat_measure_filter_eq, Fintype.card_fin]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun S : Finset (Fin n) => S.card < k) (t := Finset.range k)
    (g := Finset.card) (fun S hS => Finset.mem_range.2 (Finset.mem_filter.1 hS).2)
    (fun S => μ.real (Set.Iic y) ^ (n - S.card) * (1 - μ.real (Set.Iic y)) ^ S.card)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Finset.mem_range.1 hj
  have hfilter : (Finset.univ.filter fun S : Finset (Fin n) => S.card < k).filter
      (fun S => S.card = j) = Finset.powersetCard j Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    omega
  rw [hfilter, Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **(C.1)** (Krishna, p. 281), for any probability measure: `F₁(y) = F(y)^n`. -/
theorem orderStatCDF_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    orderStatCDF μ n 1 y = μ.real (Set.Iic y) ^ n := by
  rw [orderStatCDF_eq_sum μ le_rfl hn]
  simp

/-- **(C.2)** (Krishna, p. 282), first line, for any probability measure:
`F₂(y) = F(y)^n + n F(y)^{n-1} (1 - F(y))`, the probability that all draws are at most `y` plus
the probability that exactly one exceeds `y`. -/
theorem orderStatCDF_two' (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF μ n 2 y = μ.real (Set.Iic y) ^ n +
      n * μ.real (Set.Iic y) ^ (n - 1) * (1 - μ.real (Set.Iic y)) := by
  rw [orderStatCDF_eq_sum μ (by norm_num) hn, Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- **(C.2)** (Krishna, p. 282), for any probability measure:
`F₂(y) = n F(y)^{n-1} - (n-1) F(y)^n`. -/
theorem orderStatCDF_two (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF μ n 2 y =
      n * μ.real (Set.Iic y) ^ (n - 1) - (n - 1) * μ.real (Set.Iic y) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [orderStatCDF_two' μ hn, Nat.add_sub_cancel, pow_succ]
  ring

/-- Krishna, p. 282, for any probability measure:
`F₂^{(n)}(y) = n F₁^{(n-1)}(y) - (n-1) F₁^{(n)}(y)`. -/
theorem orderStatCDF_two_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (y : ℝ) : orderStatCDF μ n 2 y =
      n * orderStatCDF μ (n - 1) 1 y - (n - 1) * orderStatCDF μ n 1 y := by
  rw [orderStatCDF_two μ hn, orderStatCDF_one μ (by omega), orderStatCDF_one μ (by omega)]

/-! ### First-order stochastic dominance -/

/-- The polynomial `∑_{j < k} C(n, j) p^{n-j} (1-p)^j`: the chance of fewer than `k` failures in
`n` trials with success probability `p`. -/
noncomputable def orderStatPoly (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (n.choose j : ℝ) * (p ^ (n - j) * (1 - p) ^ j)

/-- Conditioning on the last trial. -/
theorem orderStatPoly_succ (n k : ℕ) (p : ℝ) : orderStatPoly (n + 1) (k + 1) p =
    p * orderStatPoly n (k + 1) p + (1 - p) * orderStatPoly n k p := by
  induction k with
  | zero => simp [orderStatPoly, pow_succ, mul_comm]
  | succ k ih =>
    have h1 : orderStatPoly (n + 1) (k + 1 + 1) p = orderStatPoly (n + 1) (k + 1) p +
        ((n + 1).choose (k + 1) : ℝ) * (p ^ (n + 1 - (k + 1)) * (1 - p) ^ (k + 1)) :=
      Finset.sum_range_succ _ _
    have h2 : orderStatPoly n (k + 1 + 1) p = orderStatPoly n (k + 1) p +
        (n.choose (k + 1) : ℝ) * (p ^ (n - (k + 1)) * (1 - p) ^ (k + 1)) :=
      Finset.sum_range_succ _ _
    have h3 : orderStatPoly n (k + 1) p = orderStatPoly n k p +
        (n.choose k : ℝ) * (p ^ (n - k) * (1 - p) ^ k) := Finset.sum_range_succ _ _
    have h4 : p * ((n.choose (k + 1) : ℝ) * (p ^ (n - (k + 1)) * (1 - p) ^ (k + 1))) =
        (n.choose (k + 1) : ℝ) * (p ^ (n - k) * (1 - p) ^ (k + 1)) := by
      rcases Nat.lt_or_ge k n with hk | hk
      · have : n - k = n - (k + 1) + 1 := by omega
        rw [this, pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    rw [h1, ih, h2, mul_add p, h4, h3, Nat.choose_succ_succ, Nat.add_sub_add_right, pow_succ]
    push_cast
    ring

/-- Fewer than `k` failures become more likely when the success probability rises. -/
theorem orderStatPoly_mono (n k : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    orderStatPoly n k p ≤ orderStatPoly n k q := by
  induction n generalizing k with
  | zero =>
    refine (Finset.sum_congr rfl fun j _ => ?_).le
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [Nat.choose_eq_zero_of_lt hj]
  | succ n ih =>
    rcases k with _ | k
    · simp [orderStatPoly]
    · rw [orderStatPoly_succ, orderStatPoly_succ]
      have hstep : orderStatPoly n k p ≤ orderStatPoly n (k + 1) p := by
        unfold orderStatPoly
        rw [Finset.sum_range_succ]
        have : 0 ≤ (n.choose k : ℝ) * (p ^ (n - k) * (1 - p) ^ k) :=
          mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _))
        linarith
      nlinarith [mul_le_mul_of_nonneg_left (ih (k + 1)) (hp.trans hpq),
        mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.2 hq),
        mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 hstep)]

/-- Krishna, pp. 281-282, for all order statistics and all laws: if `μ` first-order stochastically
dominates `ν`, each order statistic of `n` draws from `μ` dominates that of `n` draws from `ν`.
The book states `k = 1` and `k = 2`. -/
theorem orderStatCDF_le_of_cdf_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ y, μ.real (Set.Iic y) ≤ ν.real (Set.Iic y)) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (y : ℝ) : orderStatCDF μ n k y ≤ orderStatCDF ν n k y := by
  rw [orderStatCDF_eq_sum μ hk hkn, orderStatCDF_eq_sum ν hk hkn]
  exact orderStatPoly_mono n k measureReal_nonneg (h y) measureReal_le_one

/-! ### The book's distributions -/

/-- `F(y)` is the probability of `X ≤ y`. -/
theorem orderStat_law_real_Iic (D : ValueDist) (y : ℝ) : D.law.real (Set.Iic y) = D.F y := by
  rw [measureReal_def, ValueDist.law, withDensity_apply _ measurableSet_Iic, ValueDist.F,
    ← ofReal_integral_eq_lintegral_ofReal D.f_int.integrableOn
      (Filter.Eventually.of_forall D.f_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun x => D.f_nonneg x)]

/-- **(C.1)** (Krishna, p. 281). The highest of `n ≥ 1` independent draws from `F` has
distribution function `F₁(y) = F(y)^n`. -/
theorem equation_C_1 (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    orderStatCDF D.law n 1 y = D.F y ^ n := by
  have := D.isProbabilityMeasure_law
  rw [orderStatCDF_one _ hn, orderStat_law_real_Iic]

/-- **(C.2)** (Krishna, p. 282). The second-highest of `n ≥ 2` independent draws from `F` has
distribution function `F₂(y) = F(y)^n + n F(y)^{n-1}(1 - F(y)) = n F(y)^{n-1} - (n-1) F(y)^n`. -/
theorem equation_C_2 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF D.law n 2 y = D.F y ^ n + n * D.F y ^ (n - 1) * (1 - D.F y) ∧
      orderStatCDF D.law n 2 y = n * D.F y ^ (n - 1) - (n - 1) * D.F y ^ n := by
  have := D.isProbabilityMeasure_law
  rw [← orderStat_law_real_Iic]
  exact ⟨orderStatCDF_two' _ hn y, orderStatCDF_two _ hn y⟩

/-- Krishna, p. 282: `F₂^{(n)}(y) = n F₁^{(n-1)}(y) - (n-1) F₁^{(n)}(y)`. -/
theorem claim_C_a (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    orderStatCDF D.law n 2 y =
      n * orderStatCDF D.law (n - 1) 1 y - (n - 1) * orderStatCDF D.law n 1 y := by
  have := D.isProbabilityMeasure_law
  exact orderStatCDF_two_eq_one _ hn y

/-- Krishna, pp. 281-282: if `F` stochastically dominates `G` (`F ≤ G`), then `F₁` dominates `G₁`
and `F₂` dominates `G₂`; in fact this holds for every order statistic. -/
theorem claim_C_b (D E : ValueDist) (h : ∀ y, D.F y ≤ E.F y) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (y : ℝ) : orderStatCDF D.law n k y ≤ orderStatCDF E.law n k y := by
  have := D.isProbabilityMeasure_law
  have := E.isProbabilityMeasure_law
  refine orderStatCDF_le_of_cdf_le _ _ (fun y => ?_) hk hkn y
  rw [orderStat_law_real_Iic, orderStat_law_real_Iic]
  exact h y

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Order statistics: densities, the joint law of the two highest, and conditional laws

Krishna, *Auction Theory*, Appendix C, pp. 281-283.

For draws from a law without atoms the highest value is attained once, and conditional on bidder
`i` having it, the others' values are independent draws restricted to lie below. This gives the
joint law of `(Y₁, Y₂)` for any law without atoms (`lintegral_orderStat_one_two`), and from it

* the densities of `Y₁` and `Y₂`, (C.3), (C.4) and (C.5) (`map` of the product measure equals
  `volume.withDensity`), and `E[Y₂^{(n)}] = n E[Y₁^{(n-1)}] - (n-1) E[Y₁^{(n)}]`;
* the joint density of `(Y₁, Y₂)`;
* (C.6): the regular conditional law of `Y₂^{(n)}` given `Y₁^{(n)} = y` is the law of
  `Y₁^{(n-1)}` conditional on the event `Y₁^{(n-1)} < y`, with the density printed in the book.

The identity between expectations needs a finite mean, which the book leaves implicit; the
version `lintegral_orderStat_two` for nonnegative functions does not.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-! ### Draws from a law without atoms -/

/-- If ties have probability zero, exactly one member of the family is highest, so an
expectation splits according to who is highest. -/
theorem lintegral_eq_sum_strictMax [Nonempty ι] {P : Measure (ι → ℝ)}
    (hP : ∀ i j, i ≠ j → ∀ᵐ x ∂P, x i ≠ x j) {h : (ι → ℝ) → ENNReal} (hh : Measurable h) :
    ∫⁻ x, h x ∂P =
      ∑ i, ∫⁻ x, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator h x ∂P := by
  have hmeas : ∀ i, MeasurableSet {x : ι → ℝ | ∀ j, j ≠ i → x j < x i} := by
    intro i
    have : {x : ι → ℝ | ∀ j, j ≠ i → x j < x i} =
        ⋂ j, ⋂ (_ : j ≠ i), {x : ι → ℝ | x j < x i} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  rw [← lintegral_finsetSum _ fun i _ => hh.indicator (hmeas i)]
  refine lintegral_congr_ae ?_
  have hall : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x h => absurd hij h
    · filter_upwards [hP i j hij] with x hx _ using hx
  filter_upwards [hall] with x hx
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hlt : ∀ j, j ≠ i → x j < x i := fun j hj =>
    lt_of_le_of_ne (hi j (Finset.mem_univ j)) (hx j i hj)
  rw [Finset.sum_eq_single i]
  · exact (Set.indicator_of_mem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hlt h).symm
  · intro j _ hj
    refine Set.indicator_of_notMem (fun hmem => ?_) h
    exact lt_asymm (hlt j hj) (hmem i hj.symm)
  · exact fun h => absurd (Finset.mem_univ i) h

/-- For independent draws from a law without atoms, the highest value is `n` times the draw of
one bidder on the event that the others' draws are lower. -/
theorem lintegral_orderStat_one (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (hn : Fintype.card ι = n) (h1 : 1 ≤ n) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g (orderStat 1 x) ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ y, (n * μ (Set.Iic y) ^ (n - 1)) * g y ∂μ := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine (lintegral_eq_sum_strictMax (fun i j hij => ae_ne_of_ne (fun _ => μ) hij)
    (hg.comp (measurable_orderStat 1))).trans ?_
  have hterm : ∀ i : ι, ∫⁻ x, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
      (g ∘ orderStat 1) x ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ y, μ (Set.Iic y) ^ (n - 1) * g y ∂μ := by
    intro i
    have hB : MeasurableSet {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1} := by
      have : {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1} =
          ⋂ j, {p : ℝ × ({j // j ≠ i} → ℝ) | p.2 j < p.1} := by ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun j =>
        measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
    have hsplit := lintegral_own_others (fun _ : ι => μ) i
      (h := {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1}.indicator fun p => g p.1)
      ((hg.comp measurable_fst).indicator hB)
    have hcongr : ∀ x : ι → ℝ, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
        (g ∘ orderStat 1) x = {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1}.indicator
          (fun p => g p.1) (x i, fun j : {j // j ≠ i} => x j) := by
      intro x
      by_cases hx : ∀ j, j ≠ i → x j < x i
      · rw [Set.indicator_of_mem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_mem (s := {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1})
            (fun j => hx j j.2), Function.comp_apply, orderStat_one_eq_of_forall_le (i := i)]
        intro j
        rcases eq_or_ne j i with rfl | hj
        · exact le_rfl
        · exact (hx j hj).le
      · rw [Set.indicator_of_notMem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_notMem (s := {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1})]
        exact fun h => hx fun j hj => h ⟨j, hj⟩
    simp only [hcongr]
    rw [hsplit]
    refine lintegral_congr fun y => ?_
    have hset : ∀ z : {j // j ≠ i} → ℝ,
        {p : ℝ × ({j // j ≠ i} → ℝ) | ∀ j, p.2 j < p.1}.indicator (fun p => g p.1) (y, z) =
          (Set.univ.pi fun _ => Set.Iio y).indicator (fun _ => g y) z := by
      intro z
      simp [Set.indicator]
    simp only [hset]
    rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Iio),
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, mul_comm]
    congr 2
    · exact measure_congr Iio_ae_eq_Iic
    · simp [hn]
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  simp only [mul_assoc]

/-- **Joint law of `(Y₁, Y₂)`** for `n ≥ 2` independent draws from a law without atoms: one of the
`n` bidders draws `y₁`, and `y₂` is the highest of `n - 1` further draws, restricted to
`y₂ < y₁`. -/
theorem lintegral_orderStat_one_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n)
    {g : ℝ × ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x, g (orderStat 1 x, orderStat 2 x) ∂(Measure.pi fun _ : ι => μ) =
      n * ∫⁻ y, ∫⁻ z in Set.Iio y, g (y, z) ∂(orderStatLaw μ (n - 1) 1) ∂μ := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine (lintegral_eq_sum_strictMax (fun i j hij => ae_ne_of_ne (fun _ => μ) hij)
    (hg.comp ((measurable_orderStat 1).prodMk (measurable_orderStat 2)))).trans ?_
  have hterm : ∀ i : ι, ∫⁻ x, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
      (g ∘ fun x => (orderStat 1 x, orderStat 2 x)) x ∂(Measure.pi fun _ : ι => μ) =
      ∫⁻ y, ∫⁻ z in Set.Iio y, g (y, z) ∂(orderStatLaw μ (n - 1) 1) ∂μ := by
    intro i
    have hcard : Fintype.card {j // j ≠ i} = n - 1 := by simp [hn]
    have hne : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (by omega)
    have hB : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hmap : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2) :=
      measurable_fst.prodMk ((measurable_orderStat 1).comp measurable_snd)
    have hsplit := lintegral_own_others (fun _ : ι => μ) i
      (h := ({p : ℝ × ℝ | p.2 < p.1}.indicator g) ∘
        fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2))
      ((hg.indicator hB).comp hmap)
    have hcongr : ∀ x : ι → ℝ, {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}.indicator
        (g ∘ fun x => (orderStat 1 x, orderStat 2 x)) x =
          (({p : ℝ × ℝ | p.2 < p.1}.indicator g) ∘
            fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2))
              (x i, fun j : {j // j ≠ i} => x j) := by
      intro x
      simp only [Function.comp_apply]
      by_cases hx : ∀ j, j ≠ i → x j < x i
      · have hle : ∀ j, x j ≤ x i := by
          intro j
          rcases eq_or_ne j i with rfl | hj
          · exact le_rfl
          · exact (hx j hj).le
        rw [Set.indicator_of_mem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_mem (s := {p : ℝ × ℝ | p.2 < p.1})
            ((orderStat_one_lt_iff (fun j : {j // j ≠ i} => x j) _).2 fun j => hx j j.2),
          Function.comp_apply, orderStat_one_eq_of_forall_le hle,
          orderStat_two_eq_of_forall_le hle (hn ▸ h2)]
      · rw [Set.indicator_of_notMem (s := {x : ι → ℝ | ∀ j, j ≠ i → x j < x i}) hx,
          Set.indicator_of_notMem (s := {p : ℝ × ℝ | p.2 < p.1})]
        exact fun h => hx fun j hj => (orderStat_one_lt_iff _ _).1 h ⟨j, hj⟩
    simp only [hcongr]
    rw [hsplit]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_indicator measurableSet_Iio, ← map_orderStat_pi μ hcard]
    have hgy : Measurable fun z => g (y, z) := hg.comp measurable_prodMk_left
    rw [lintegral_map (hgy.indicator measurableSet_Iio) (measurable_orderStat 1)]
    rfl
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]

/-- **Law of `Y₁`** for a law without atoms: density `n F(y)^{n-1}` with respect to the law of one
draw. -/
theorem orderStatLaw_one (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (hn : 1 ≤ n) :
    orderStatLaw μ n 1 = μ.withDensity fun y => n * μ (Set.Iic y) ^ (n - 1) := by
  refine Measure.ext fun s hs => ?_
  have h := lintegral_orderStat_one μ (Fintype.card_fin n) hn
    (measurable_const.indicator hs : Measurable (s.indicator fun _ => (1 : ENNReal)))
  rw [← lintegral_map (measurable_const.indicator hs) (measurable_orderStat 1),
    lintegral_indicator_const hs, one_mul] at h
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  refine h.trans (lintegral_congr fun y => ?_)
  by_cases hy : y ∈ s <;> simp [hy]

/-- **Relation between sample sizes** (Krishna, p. 282), as an identity between measures and for any
probability measure: the law of `Y₂^{(n)}` plus `n - 1` times the law of `Y₁^{(n)}` is `n` times
the law of `Y₁^{(n-1)}`. -/
theorem orderStatLaw_two_add (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) :
    orderStatLaw μ n 2 + ((n - 1 : ℕ) : ENNReal) • orderStatLaw μ n 1 =
      (n : ENNReal) • orderStatLaw μ (n - 1) 1 := by
  have := isProbabilityMeasure_orderStatLaw μ n 1
  have := isProbabilityMeasure_orderStatLaw μ n 2
  have := isProbabilityMeasure_orderStatLaw μ (n - 1) 1
  have : IsFiniteMeasure (((n - 1 : ℕ) : ENNReal) • orderStatLaw μ n 1) :=
    Measure.smul_finite _ (by simp)
  refine Measure.ext_of_Iic _ _ fun y => ?_
  have h := orderStatCDF_two_eq_one μ hn y
  simp only [orderStatCDF, measureReal_def] at h
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, h, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Krishna, p. 282, for nonnegative functions and without any integrability assumption:
`E[g(Y₂^{(n)})] + (n-1) E[g(Y₁^{(n)})] = n E[g(Y₁^{(n-1)})]`. -/
theorem lintegral_orderStat_two (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ x : Fin n → ℝ, g (orderStat 2 x) ∂(Measure.pi fun _ => μ) +
      ((n - 1 : ℕ) : ENNReal) * ∫⁻ x : Fin n → ℝ, g (orderStat 1 x) ∂(Measure.pi fun _ => μ) =
      n * ∫⁻ x : Fin (n - 1) → ℝ, g (orderStat 1 x) ∂(Measure.pi fun _ => μ) := by
  have h := congrArg (fun P => ∫⁻ y, g y ∂P) (orderStatLaw_two_add μ hn)
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, orderStatLaw,
    lintegral_map hg (measurable_orderStat _)] at h
  exact h

/-- Order statistics of draws with a finite mean have a finite mean. -/
theorem integrable_orderStat {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) (k : ℕ) :
    Integrable (fun x : ι → ℝ => orderStat k x) (Measure.pi fun _ => μ) := by
  by_cases h : 1 ≤ k ∧ k ≤ Fintype.card ι
  · have hsum : Integrable (fun x : ι → ℝ => ∑ i, |x i|) (Measure.pi fun _ => μ) := by
      refine integrable_finsetSum _ fun i _ => ?_
      exact ((measurePreserving_eval (fun _ : ι => μ) i).integrable_comp
        hμ.aestronglyMeasurable).2 hμ |>.abs
    refine hsum.mono' (measurable_orderStat k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨i, hi⟩ := exists_orderStat_eq h.1 h.2 x
    rw [hi, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  · have hzero : (fun x : ι → ℝ => orderStat k x) = fun _ => 0 := by
      funext x
      rcases Nat.lt_or_ge k 1 with hk | hk
      · obtain rfl : k = 0 := by omega
        simp [orderStat]
      · have hk' : Fintype.card ι < k := not_le.1 fun h' => h ⟨hk, h'⟩
        have : {y : ℝ | (Finset.univ.filter fun i => y < x i).card < k} = Set.univ :=
          Set.eq_univ_of_forall fun y => (Finset.card_le_univ _).trans_lt hk'
        rw [orderStat, this, Real.sInf_univ]
    rw [hzero]
    exact integrable_zero _ _ _

/-- Krishna, p. 282, for any probability measure with a finite mean:
`E[Y₂^{(n)}] = n E[Y₁^{(n-1)}] - (n-1) E[Y₁^{(n)}]`. -/
theorem integral_orderStat_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => x) μ) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, orderStat 2 x ∂(Measure.pi fun _ => μ) =
      n * ∫ x : Fin (n - 1) → ℝ, orderStat 1 x ∂(Measure.pi fun _ => μ) -
        (n - 1) * ∫ x : Fin n → ℝ, orderStat 1 x ∂(Measure.pi fun _ => μ) := by
  have hint : ∀ m k, Integrable (fun y => y) (orderStatLaw μ m k) := fun m k =>
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_orderStat k).aemeasurable).2 (integrable_orderStat hμ k)
  have hE : ∀ m k, ∫ y, y ∂(orderStatLaw μ m k) =
      ∫ x : Fin m → ℝ, orderStat k x ∂(Measure.pi fun _ => μ) := fun m k =>
    integral_map (measurable_orderStat k).aemeasurable measurable_id.aestronglyMeasurable
  have h := congrArg (fun P => ∫ y, y ∂P) (orderStatLaw_two_add μ hn)
  rw [integral_add_measure (hint n 2) ((hint n 1).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, hE, hE, hE, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul, Nat.cast_sub (by omega)] at h
  push_cast at h
  linarith

/-! ### The law of `Y₂` given `Y₁` -/

/-- The law `ν` conditional on the event that the variable is below `y`, as a function of `y`.
It is the zero measure if the event has probability zero. -/
noncomputable def condBelow (ν : Measure ℝ) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun y := ProbabilityTheory.cond ν (Set.Iio y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [ProbabilityTheory.cond_apply measurableSet_Iio]
    refine Measurable.mul (Measurable.inv ?_) ?_
    · exact Monotone.measurable fun a b hab => measure_mono (Set.Iio_subset_Iio hab)
    · exact Monotone.measurable fun a b hab =>
        measure_mono (Set.inter_subset_inter_left s (Set.Iio_subset_Iio hab))

/-- `condBelow ν y` is `ν` conditional on `(-∞, y)`. -/
theorem condBelow_apply (ν : Measure ℝ) (y : ℝ) :
    condBelow ν y = ProbabilityTheory.cond ν (Set.Iio y) := rfl

/-- `condBelow ν` is a finite kernel. -/
theorem isFiniteKernel_condBelow (ν : Measure ℝ) :
    ProbabilityTheory.IsFiniteKernel (condBelow ν) := by
  refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
  rw [condBelow_apply, ProbabilityTheory.cond_apply measurableSet_Iio, Set.inter_univ]
  exact ENNReal.inv_mul_le_one _

/-- The probability that `n - 1` draws are all below `y`. -/
theorem orderStatLaw_one_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    orderStatLaw μ m 1 (Set.Iio y) = μ (Set.Iic y) ^ m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [orderStatLaw, Measure.map_apply (measurable_orderStat 1) measurableSet_Iio]
  have : (orderStat 1 : (Fin m → ℝ) → ℝ) ⁻¹' Set.Iio y = Set.univ.pi fun _ => Set.Iio y := by
    ext x
    simp [orderStat_one_lt_iff]
  rw [this, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    measure_congr Iio_ae_eq_Iic]

/-- **The law of `(Y₁, Y₂)` disintegrated**: `Y₁^{(n)}` has its own law, and given
`Y₁^{(n)} = y`, `Y₂^{(n)}` has the law of `Y₁^{(n-1)}` conditional on `Y₁^{(n-1)} < y`. -/
theorem map_orderStat_one_two_eq_compProd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    (Measure.pi fun _ : ι => μ).map (fun x => (orderStat 1 x, orderStat 2 x)) =
      ((Measure.pi fun _ : ι => μ).map (orderStat 1)).compProd
        (condBelow (orderStatLaw μ (n - 1) 1)) := by
  have := isFiniteKernel_condBelow (orderStatLaw μ (n - 1) 1)
  have := isProbabilityMeasure_orderStatLaw μ (n - 1) 1
  have hm : Measurable fun x : ι → ℝ => (orderStat 1 x, orderStat 2 x) :=
    (measurable_orderStat 1).prodMk (measurable_orderStat 2)
  refine Measure.ext fun s hs => ?_
  have h12 := lintegral_orderStat_one_two μ hn h2
    (measurable_const.indicator hs : Measurable (s.indicator fun _ => (1 : ENNReal)))
  rw [← lintegral_map (measurable_const.indicator hs) hm, lintegral_indicator_const hs,
    one_mul] at h12
  rw [h12, Measure.compProd_apply hs, lintegral_map
    (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs) (measurable_orderStat 1),
    lintegral_orderStat_one μ hn (by omega)
      (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun y => ?_
  have hsy : MeasurableSet (Prod.mk y ⁻¹' s) := measurable_prodMk_left hs
  have hleft : ∫⁻ z in Set.Iio y, s.indicator (fun _ => (1 : ENNReal)) (y, z)
      ∂(orderStatLaw μ (n - 1) 1) = orderStatLaw μ (n - 1) 1 (Set.Iio y ∩ Prod.mk y ⁻¹' s) := by
    have : ∀ z, s.indicator (fun _ => (1 : ENNReal)) (y, z) =
        (Prod.mk y ⁻¹' s).indicator (fun _ => (1 : ENNReal)) z := fun z => rfl
    simp only [this]
    rw [lintegral_indicator_const hsy, one_mul, Measure.restrict_apply hsy, Set.inter_comm]
  rw [hleft, condBelow_apply, ProbabilityTheory.cond_apply measurableSet_Iio,
    ← orderStatLaw_one_Iio μ (by omega : 1 ≤ n - 1) y, mul_assoc, ← mul_assoc _ _⁻¹]
  rcases eq_or_ne (orderStatLaw μ (n - 1) 1 (Set.Iio y)) 0 with h0 | h0
  · rw [measure_mono_null Set.inter_subset_left h0]
    simp
  · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- **(C.6)** (Krishna, p. 283), for any law without atoms. The regular conditional law of
`Y₂^{(n)}` given `Y₁^{(n)} = y` is, for almost every `y` in the law of `Y₁^{(n)}`, the law of
`Y₁^{(n-1)}` conditional on the event `Y₁^{(n-1)} < y`. -/
theorem condDistrib_orderStat_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    ∀ᵐ y ∂(orderStatLaw μ n 1),
      ProbabilityTheory.condDistrib (orderStat 2) (orderStat 1) (Measure.pi fun _ : ι => μ) y =
        ProbabilityTheory.cond (orderStatLaw μ (n - 1) 1) (Set.Iio y) := by
  have := isFiniteKernel_condBelow (orderStatLaw μ (n - 1) 1)
  rw [← map_orderStat_pi μ hn]
  exact ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_orderStat 1).aemeasurable (measurable_orderStat 2).aemeasurable
    (map_orderStat_one_two_eq_compProd μ hn h2)

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Densities of the two highest order statistics

Krishna, *Auction Theory*, Appendix C, pp. 281-283, for draws from a distribution `F` with density
`f` on `[0, ω]` (`ValueDist`).

* `highestPDF`, `secondPDF`, `topPairPDF`, `secondCondPDF`: the book's formulas for the densities
  of `Y₁`, of `Y₂`, of `(Y₁, Y₂)`, and of `Y₂` given `Y₁ = y`.
* `claim_C_c`, `equation_C_3`, `claim_C_f`, `claim_C_g`: these are densities of the laws of the
  random variables, not only derivatives of distribution functions.
* `equation_C_4`, `equation_C_5`, `claim_C_d` (expectations) and `equation_C_6`.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {ι : Type*} [Fintype ι]

attribute [local instance] ValueDist.isProbabilityMeasure_law

/-! ### Preliminaries on `F` and `f` -/

/-- The law of a value distribution has no atoms. -/
theorem orderStat_nullSingletonClass_law (D : ValueDist) : NullSingletonClass D.law := by
  unfold ValueDist.law
  infer_instance

/-- The density is measurable: it is continuous away from `0` and `ω`. -/
theorem orderStat_measurable_f (D : ValueDist) : Measurable D.f := by
  refine measurable_of_measurable_on_compl_finite ({0, D.ω.toReal} : Set ℝ) (Set.toFinite _) ?_
  refine Continuous.measurable (continuous_iff_continuousAt.2 ?_)
  rintro ⟨x, hx⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  refine ContinuousAt.comp (f := Subtype.val) (g := D.f) ?_ continuous_subtype_val.continuousAt
  have hzero : ∀ U : Set ℝ, IsOpen U → x ∈ U → (∀ y ∈ U, D.f y = 0) → ContinuousAt D.f x := by
    intro U hU hxU h0
    exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) fun y hy => (h0 y hy).symm)
  have hopen1 : IsOpen {y : ℝ | (y : EReal) < D.ω} :=
    isOpen_lt continuous_coe_real_ereal continuous_const
  have hopen2 : IsOpen {y : ℝ | D.ω < (y : EReal)} :=
    isOpen_lt continuous_const continuous_coe_real_ereal
  rcases lt_or_gt_of_ne hx.1 with hneg | hpos
  · exact hzero (Set.Iio 0) isOpen_Iio hneg fun y hy => D.f_zero y (Or.inl hy)
  · rcases lt_trichotomy (x : EReal) D.ω with h | h | h
    · exact D.f_cont.continuousAt ((isOpen_Ioi.inter hopen1).mem_nhds ⟨hpos, h⟩)
    · exact absurd (by rw [← h, EReal.toReal_coe]) hx.2
    · exact hzero _ hopen2 h fun y hy => D.f_zero y (Or.inr hy)

/-- `0 ≤ F`. -/
theorem orderStat_F_nonneg (D : ValueDist) (y : ℝ) : 0 ≤ D.F y :=
  integral_nonneg fun x => D.f_nonneg x

/-- `F ≤ 1`. -/
theorem orderStat_F_le_one (D : ValueDist) (y : ℝ) : D.F y ≤ 1 := by
  have := D.isProbabilityMeasure_law
  rw [← orderStat_law_real_Iic]
  exact measureReal_le_one

/-- `F` is increasing. -/
theorem orderStat_F_mono (D : ValueDist) : Monotone D.F := by
  have := D.isProbabilityMeasure_law
  intro a b hab
  rw [← orderStat_law_real_Iic, ← orderStat_law_real_Iic]
  exact measureReal_mono (Set.Iic_subset_Iic.2 hab)

/-- The probability of `X ≤ y` as an extended real. -/
theorem orderStat_law_Iic (D : ValueDist) (y : ℝ) :
    D.law (Set.Iic y) = ENNReal.ofReal (D.F y) := by
  have := D.isProbabilityMeasure_law
  rw [← orderStat_law_real_Iic, ofReal_measureReal]

/-- Integrals against the law of `X` as integrals against the density. -/
theorem orderStat_lintegral_law (D : ValueDist) {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂D.law = ∫⁻ y, ENNReal.ofReal (D.f y) * g y := by
  rw [ValueDist.law, lintegral_withDensity_eq_lintegral_mul _
    (orderStat_measurable_f D).ennreal_ofReal hg]
  rfl

/-! ### The book's formulas -/

/-- Krishna, p. 281: `f₁^{(n)}(y) = n F(y)^{n-1} f(y)`. -/
noncomputable def highestPDF (D : ValueDist) (n : ℕ) (y : ℝ) : ℝ :=
  n * D.F y ^ (n - 1) * D.f y

/-- Krishna, (C.3), p. 282: `f₂^{(n)}(y) = n (n-1) (1 - F(y)) F(y)^{n-2} f(y)`. -/
noncomputable def secondPDF (D : ValueDist) (n : ℕ) (y : ℝ) : ℝ :=
  n * (n - 1) * (1 - D.F y) * D.F y ^ (n - 2) * D.f y

/-- Krishna, p. 283: the joint density `n (n-1) f(y₁) f(y₂) F(y₂)^{n-2}` of `(Y₁, Y₂)` if
`y₁ ≥ y₂`, and `0` otherwise. -/
noncomputable def topPairPDF (D : ValueDist) (n : ℕ) (y₁ y₂ : ℝ) : ℝ :=
  if y₂ ≤ y₁ then n * (n - 1) * D.f y₁ * D.f y₂ * D.F y₂ ^ (n - 2) else 0

/-- Krishna, p. 283: the density `(n-1) f(z) F(z)^{n-2} / F(y)^{n-1}` of `Y₂` given `Y₁ = y` if
`y ≥ z`, and `0` otherwise. -/
noncomputable def secondCondPDF (D : ValueDist) (n : ℕ) (y z : ℝ) : ℝ :=
  if z ≤ y then (n - 1) * D.f z * D.F z ^ (n - 2) / D.F y ^ (n - 1) else 0

/-- The density of `Y₁` is measurable. -/
theorem measurable_highestPDF (D : ValueDist) (n : ℕ) : Measurable (highestPDF D n) :=
  (measurable_const.mul ((orderStat_F_mono D).measurable.pow_const _)).mul
    (orderStat_measurable_f D)

/-- The density of `Y₂` is measurable. -/
theorem measurable_secondPDF (D : ValueDist) (n : ℕ) : Measurable (secondPDF D n) :=
  ((measurable_const.mul (measurable_const.sub (orderStat_F_mono D).measurable)).mul
    ((orderStat_F_mono D).measurable.pow_const _)).mul (orderStat_measurable_f D)

/-- The density of `Y₁` is nonnegative. -/
theorem highestPDF_nonneg (D : ValueDist) (n : ℕ) (y : ℝ) : 0 ≤ highestPDF D n y :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (orderStat_F_nonneg D y) _))
    (D.f_nonneg y)

/-- The density of `Y₂` is nonnegative. -/
theorem secondPDF_nonneg (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : 0 ≤ secondPDF D n y := by
  have h1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1)
    (sub_nonneg.2 (orderStat_F_le_one D y))) (pow_nonneg (orderStat_F_nonneg D y) _))
    (D.f_nonneg y)

/-- **(C.4)** (Krishna, p. 282): `f₂^{(n)}(y) = n f₁^{(n-1)}(y) - (n-1) f₁^{(n)}(y)`. -/
theorem equation_C_4 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    secondPDF D n y = n * highestPDF D (n - 1) y - (n - 1) * highestPDF D n y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  have h3 : m + 2 - 2 = m := by omega
  simp only [secondPDF, highestPDF, h1, h2, h3, pow_succ]
  push_cast
  ring

/-- **(C.5)** (Krishna, p. 282): `f₂^{(n)}(y) = n (1 - F(y)) f₁^{(n-1)}(y)`. -/
theorem equation_C_5 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    secondPDF D n y = n * (1 - D.F y) * highestPDF D (n - 1) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  have h3 : m + 2 - 2 = m := by omega
  simp only [secondPDF, highestPDF, h1, h2, h3]
  push_cast
  ring

/-! ### They are densities -/

/-- **Density of `Y₁`** (Krishna, p. 281): the law of the highest of `n ≥ 1` independent draws from
`F` has density `n F(y)^{n-1} f(y)`. -/
theorem claim_C_c (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) :
    orderStatLaw D.law n 1 = volume.withDensity fun y => ENNReal.ofReal (highestPDF D n y) := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  have hF := (orderStat_F_mono D).measurable
  have hm : Measurable fun y => (n : ENNReal) * ENNReal.ofReal (D.F y) ^ (n - 1) :=
    measurable_const.mul (hF.ennreal_ofReal.pow_const _)
  rw [orderStatLaw_one _ hn]
  simp only [orderStat_law_Iic]
  rw [ValueDist.law, ← withDensity_mul _ (orderStat_measurable_f D).ennreal_ofReal hm]
  congr 1
  funext y
  rw [Pi.mul_apply, highestPDF, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (orderStat_F_nonneg D y) _)), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_pow (orderStat_F_nonneg D y), ENNReal.ofReal_natCast, mul_comm]

/-- **(C.3)** (Krishna, p. 282): the law of the second-highest of `n ≥ 2` independent draws from
`F` has density `n (n-1) (1 - F(y)) F(y)^{n-2} f(y)`. -/
theorem equation_C_3 (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) :
    orderStatLaw D.law n 2 = volume.withDensity fun y => ENNReal.ofReal (secondPDF D n y) := by
  have := D.isProbabilityMeasure_law
  have := isProbabilityMeasure_orderStatLaw D.law n 1
  have hadd := orderStatLaw_two_add D.law hn
  have hdens : (volume.withDensity fun y => ENNReal.ofReal (secondPDF D n y)) +
      ((n - 1 : ℕ) : ENNReal) • orderStatLaw D.law n 1 =
        (n : ENNReal) • orderStatLaw D.law (n - 1) 1 := by
    rw [claim_C_c D (by omega), claim_C_c D (by omega),
      ← withDensity_smul _ (measurable_highestPDF D n).ennreal_ofReal,
      ← withDensity_smul _ (measurable_highestPDF D (n - 1)).ennreal_ofReal,
      ← withDensity_add_left (measurable_secondPDF D n).ennreal_ofReal]
    congr 1
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (secondPDF_nonneg D (by omega) y) (mul_nonneg (by positivity) (highestPDF_nonneg D n y)),
      equation_C_4 D hn, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  refine Measure.ext fun s hs => ?_
  have h := congrArg (fun P => P s) (hadd.trans hdens.symm)
  simp only [Measure.add_apply] at h
  exact (ENNReal.add_left_inj (by
    rw [Measure.smul_apply, smul_eq_mul]; finiteness)).1 h

/-- Expectations of functions of `Y₁` are integrals against the density `n F^{n-1} f`. -/
theorem integral_orderStat_one_eq (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h1 : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ x, φ (orderStat 1 x) ∂(Measure.pi fun _ : ι => D.law) = ∫ y, highestPDF D n y * φ y := by
  have := D.isProbabilityMeasure_law
  rw [← integral_map (measurable_orderStat 1).aemeasurable hφ.aestronglyMeasurable,
    map_orderStat_pi _ hn, claim_C_c D h1, integral_withDensity_eq_integral_toReal_smul
      (measurable_highestPDF D n).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (highestPDF_nonneg D n _), smul_eq_mul]

/-- Expectations of functions of `Y₂` are integrals against the density (C.3). -/
theorem integral_orderStat_two_eq (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ x, φ (orderStat 2 x) ∂(Measure.pi fun _ : ι => D.law) = ∫ y, secondPDF D n y * φ y := by
  have := D.isProbabilityMeasure_law
  rw [← integral_map (measurable_orderStat 2).aemeasurable hφ.aestronglyMeasurable,
    map_orderStat_pi _ hn, equation_C_3 D h2, integral_withDensity_eq_integral_toReal_smul
      (measurable_secondPDF D n).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (secondPDF_nonneg D (one_le_two.trans h2) _), smul_eq_mul]

/-- **Expectations** (Krishna, p. 282): if `E[X]` is finite,
`E[Y₂^{(n)}] = n E[Y₁^{(n-1)}] - (n-1) E[Y₁^{(n)}]`. -/
theorem claim_C_d (D : ValueDist) (hD : Integrable fun x => x * D.f x) {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, orderStat 2 x ∂(Measure.pi fun _ => D.law) =
      n * ∫ x : Fin (n - 1) → ℝ, orderStat 1 x ∂(Measure.pi fun _ => D.law) -
        (n - 1) * ∫ x : Fin n → ℝ, orderStat 1 x ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  refine integral_orderStat_two ?_ hn
  rw [ValueDist.law, integrable_withDensity_iff (orderStat_measurable_f D).ennreal_ofReal (by simp)]
  simpa only [ENNReal.toReal_ofReal (D.f_nonneg _)] using hD

/-- If `ω` is finite, the mean is finite. -/
theorem orderStat_integrable_mean (D : ValueDist) (h : D.ω ≠ ⊤) :
    Integrable fun x => x * D.f x := by
  have hbot : D.ω ≠ ⊥ := (EReal.bot_lt_zero.trans D.ω_pos).ne'
  refine (D.f_int.const_mul D.ω.toReal).mono'
    (measurable_id.mul (orderStat_measurable_f D)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖x * D.f x‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (D.f_nonneg x)]
  by_cases hx : x < 0 ∨ D.ω < (x : EReal)
  · rw [D.f_zero x hx]; simp
  · rw [not_or, not_lt, not_lt] at hx
    refine mul_le_mul_of_nonneg_right ?_ (D.f_nonneg x)
    rw [abs_of_nonneg hx.1, ← EReal.coe_le_coe_iff, EReal.coe_toReal h hbot]
    exact hx.2

/-- The joint density of `(Y₁, Y₂)` is measurable. -/
theorem measurable_topPairPDF (D : ValueDist) (n : ℕ) :
    Measurable fun p : ℝ × ℝ => topPairPDF D n p.1 p.2 := by
  have hf := orderStat_measurable_f D
  have hF := (orderStat_F_mono D).measurable
  refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
  exact ((measurable_const.mul (hf.comp measurable_fst)).mul (hf.comp measurable_snd)).mul
    ((hF.comp measurable_snd).pow_const _)

/-- **Joint density of `(Y₁, Y₂)`** (Krishna, p. 283): the law of the two highest of `n ≥ 2`
independent draws has density `n (n-1) f(y₁) f(y₂) F(y₂)^{n-2}` on `y₁ ≥ y₂`. -/
theorem claim_C_f (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    (Measure.pi fun _ : ι => D.law).map (fun x => (orderStat 1 x, orderStat 2 x)) =
      volume.withDensity fun p : ℝ × ℝ => ENNReal.ofReal (topPairPDF D n p.1 p.2) := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  have hm : Measurable fun x : ι → ℝ => (orderStat 1 x, orderStat 2 x) :=
    (measurable_orderStat 1).prodMk (measurable_orderStat 2)
  have hf := orderStat_measurable_f D
  refine Measure.ext fun s hs => ?_
  have hg : Measurable (s.indicator fun _ : ℝ × ℝ => (1 : ENNReal)) :=
    measurable_const.indicator hs
  have h12 := lintegral_orderStat_one_two D.law hn h2 hg
  rw [← lintegral_map hg hm, lintegral_indicator_const hs, one_mul] at h12
  have hinner : ∀ y, Measurable fun z => s.indicator (fun _ : ℝ × ℝ => (1 : ENNReal)) (y, z) :=
    fun y => hg.comp measurable_prodMk_left
  rw [h12, withDensity_apply _ hs, ← lintegral_indicator hs, Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_topPairPDF D n).ennreal_ofReal.indicator hs).aemeasurable]
  have hin : Measurable fun y => ∫⁻ z in Set.Iio y,
      s.indicator (fun _ : ℝ × ℝ => (1 : ENNReal)) (y, z) ∂(orderStatLaw D.law (n - 1) 1) := by
    have := isProbabilityMeasure_orderStatLaw D.law (n - 1) 1
    simp only [← lintegral_indicator measurableSet_Iio]
    have hB : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    exact (hg.indicator hB).lintegral_prod_right'
  rw [orderStat_lintegral_law D hin, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_indicator measurableSet_Iio, claim_C_c D (by omega : 1 ≤ n - 1),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_highestPDF D (n - 1)).ennreal_ofReal
      ((hinner y).indicator measurableSet_Iio),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ, z ≠ y := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with z hz
  rw [Pi.mul_apply]
  by_cases hs' : (y, z) ∈ s
  · rw [Set.indicator_of_mem hs']
    rcases lt_or_ge z y with hzy | hzy
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hzy), Set.indicator_of_mem hs', mul_one,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (D.f_nonneg y),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      simp only [highestPDF, topPairPDF, hzy.le, ↓reduceIte, Nat.cast_sub (by omega : 1 ≤ n)]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (by simpa using hzy)]
      have : ¬ z ≤ y := fun h => hz (le_antisymm h hzy)
      simp [topPairPDF, this]
  · rw [Set.indicator_of_notMem hs']
    have : (Set.Iio y).indicator
        (fun z => s.indicator (fun _ : ℝ × ℝ => (1 : ENNReal)) (y, z)) z = 0 := by
      by_cases hzy : z ∈ Set.Iio y
      · rw [Set.indicator_of_mem hzy, Set.indicator_of_notMem hs']
      · rw [Set.indicator_of_notMem hzy]
    rw [this]
    simp

/-! ### Conditional densities -/

/-- Krishna, p. 283: the ratio of the joint density of `(Y₁, Y₂)` and the density of `Y₁`, where
the latter is positive. -/
theorem claim_C_e (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : highestPDF D n y ≠ 0)
    (z : ℝ) : topPairPDF D n y z / highestPDF D n y = secondCondPDF D n y z := by
  have hf : D.f y ≠ 0 := fun h => hy (by simp [highestPDF, h])
  have hF : D.F y ≠ 0 := fun h => hy (by
    have : n - 1 ≠ 0 := by omega
    simp [highestPDF, h, this])
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold topPairPDF highestPDF secondCondPDF
  split_ifs
  · field_simp
  · simp

/-- **Density of `Y₁^{(n-1)}` conditional on `Y₁^{(n-1)} < y`** (Krishna, p. 283): it is
`(n-1) f(z) F(z)^{n-2} / F(y)^{n-1}` for `z ≤ y`, whenever `F(y) > 0`. -/
theorem claim_C_g (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < D.F y) :
    ProbabilityTheory.cond (orderStatLaw D.law (n - 1) 1) (Set.Iio y) =
      volume.withDensity fun z => ENNReal.ofReal (secondCondPDF D n y z) := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  have hpow : 0 < D.F y ^ (n - 1) := pow_pos hy _
  have hmc : Measurable fun z => ENNReal.ofReal (highestPDF D (n - 1) z) :=
    (measurable_highestPDF D (n - 1)).ennreal_ofReal
  refine Measure.ext fun s hs => ?_
  rw [ProbabilityTheory.cond_apply measurableSet_Iio, orderStatLaw_one_Iio _ (by omega),
    orderStat_law_Iic, ← ENNReal.ofReal_pow hy.le, claim_C_c D (by omega),
    withDensity_apply _ (measurableSet_Iio.inter hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurableSet_Iio.inter hs), ← lintegral_indicator hs,
    ← lintegral_const_mul' _ _ (by simp [hpow]), ← ENNReal.ofReal_inv_of_pos hpow]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ, z ≠ y := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with z hz
  by_cases hs' : z ∈ s
  · rw [Set.indicator_of_mem hs']
    rcases lt_or_ge z y with hzy | hzy
    · rw [Set.indicator_of_mem (s := Set.Iio y ∩ s) ⟨hzy, hs'⟩,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hpow.le)]
      congr 1
      have : n - 1 - 1 = n - 2 := by omega
      simp only [highestPDF, secondCondPDF, hzy.le, ↓reduceIte, this,
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.2 hzy))]
      have : ¬ z ≤ y := fun h => hz (le_antisymm h hzy)
      simp [secondCondPDF, this]
  · rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem fun h => hs' h.2, mul_zero]

/-- The density of `Y₁` is positive at almost every value of `Y₁`. -/
theorem ae_highestPDF_pos (D : ValueDist) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ y ∂(orderStatLaw D.law n 1), 0 < highestPDF D n y := by
  rw [claim_C_c D hn, ae_withDensity_iff (measurable_highestPDF D n).ennreal_ofReal]
  exact Filter.Eventually.of_forall fun y hy => not_le.1 fun h => hy (ENNReal.ofReal_of_nonpos h)

/-- **(C.6)** (Krishna, p. 283). For almost every value `y` of `Y₁^{(n)}`, the conditional law of
`Y₂^{(n)}` given `Y₁^{(n)} = y`

* is the law of `Y₁^{(n-1)}` conditional on the event `Y₁^{(n-1)} < y`, and
* has the density `f_{1,2}^{(n)}(y, z) / f₁^{(n)}(y) = (n-1) f(z) F(z)^{n-2} / F(y)^{n-1}` for
  `z ≤ y`, and `0` otherwise. -/
theorem equation_C_6 (D : ValueDist) {n : ℕ} (hn : Fintype.card ι = n) (h2 : 2 ≤ n) :
    ∀ᵐ y ∂(orderStatLaw D.law n 1),
      ProbabilityTheory.condDistrib (orderStat 2) (orderStat 1)
          (Measure.pi fun _ : ι => D.law) y =
        ProbabilityTheory.cond (orderStatLaw D.law (n - 1) 1) (Set.Iio y) ∧
      ProbabilityTheory.condDistrib (orderStat 2) (orderStat 1)
          (Measure.pi fun _ : ι => D.law) y =
        volume.withDensity (fun z => ENNReal.ofReal (secondCondPDF D n y z)) ∧
      ∀ z, topPairPDF D n y z / highestPDF D n y = secondCondPDF D n y z := by
  have := D.isProbabilityMeasure_law
  have := orderStat_nullSingletonClass_law D
  filter_upwards [condDistrib_orderStat_two D.law hn h2, ae_highestPDF_pos D (by omega)]
    with y hy hpos
  have hF : 0 < D.F y := by
    refine (orderStat_F_nonneg D y).lt_of_ne fun h => hpos.ne' ?_
    have : n - 1 ≠ 0 := by omega
    simp [highestPDF, ← h, this]
  exact ⟨hy, hy.trans (claim_C_g D h2 hF), claim_C_e D h2 hpos.ne'⟩

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The joint density of all order statistics

Krishna, *Auction Theory*, Appendix C, pp. 282-284.

* `map_orderStats_of_symmetric`: if the joint law `P` of `(X₁, …, X_n)` is symmetric and gives ties
  probability zero, the law of `(Y₁, …, Y_n)` is `n!` times `P` restricted to `y₁ ≥ ⋯ ≥ y_n`. No
  density is needed.
* `claim_C_h`: if `P` has a symmetric density `f`, then `(Y₁, …, Y_n)` has the density
  `n! f(y₁, …, y_n)` on `y₁ ≥ ⋯ ≥ y_n`, and `0` elsewhere (symmetric nonindependent variables).
* `claim_C_i`: for independent draws the density is `n! f(y₁) ⋯ f(y_n)` on the same set.

The two highest of symmetric nonindependent variables and their conditional laws belong to
Appendix D and Chapter 6; `lintegral_eq_sum_strictMax` and `map_orderStats_of_symmetric` are the
tools for them.
-/

namespace Krishna.Foundations

open MeasureTheory

attribute [local instance] ValueDist.isProbabilityMeasure_law

/-- The set of decreasing vectors is measurable. -/
theorem measurableSet_antitone_vec (n : ℕ) : MeasurableSet {y : Fin n → ℝ | Antitone y} := by
  have : {y : Fin n → ℝ | Antitone y} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {y : Fin n → ℝ | y j ≤ y i} := by
    ext y; simp [Antitone]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

/-- The set of strictly decreasing vectors is measurable. -/
theorem measurableSet_strictAnti_vec (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictAnti y} := by
  have : {y : Fin n → ℝ | StrictAnti y} =
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {y : Fin n → ℝ | y j < y i} := by
    ext y; simp [StrictAnti]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

/-- **Order statistics of symmetric variables** (Krishna, pp. 283-284), without densities. If the
joint law `P` of `(X₁, …, X_n)` is unchanged by permutations of the variables and ties have
probability zero, the law of `(Y₁, …, Y_n)` is `n! P` restricted to `y₁ ≥ ⋯ ≥ y_n`: each of the
`n!` orderings of the variables is equally likely. -/
theorem map_orderStats_of_symmetric {n : ℕ} (P : Measure (Fin n → ℝ))
    (hsymm : ∀ σ : Equiv.Perm (Fin n), P.map (fun x i => x (σ i)) = P)
    (hties : ∀ i j, i ≠ j → ∀ᵐ x ∂P, x i ≠ x j) :
    P.map (orderStats n) =
      (n.factorial : ENNReal) • P.restrict {y : Fin n → ℝ | Antitone y} := by
  have hperm : ∀ σ : Equiv.Perm (Fin n), Measurable fun (x : Fin n → ℝ) i => x (σ i) := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  have hall : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x h => absurd hij h
    · filter_upwards [hties i j hij] with x hx _ using hx
  have hstrict : ∀ x : Fin n → ℝ, (∀ i j, i ≠ j → x i ≠ x j) → ∀ σ : Equiv.Perm (Fin n),
      Antitone (fun i => x (σ i)) → StrictAnti fun i => x (σ i) := by
    intro x hx σ hσ
    exact hσ.strictAnti_of_injective fun i j hij => by
      by_contra hne
      exact hx (σ i) (σ j) (fun h => hne (σ.injective h)) hij
  refine Measure.ext fun s hs => ?_
  set A : Set (Fin n → ℝ) := {y | StrictAnti y} with hA
  have hAm : MeasurableSet A := measurableSet_strictAnti_vec n
  -- the event `Y ∈ s` is, up to ties, the disjoint union over permutations
  have hunion : (orderStats n : (Fin n → ℝ) → Fin n → ℝ) ⁻¹' s =ᵐ[P]
      ⋃ σ : Equiv.Perm (Fin n), (fun (x : Fin n → ℝ) i => x (σ i)) ⁻¹' (A ∩ s) := by
    filter_upwards [hall] with x hx
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨σ, hσ⟩ := exists_antitone_equiv (Fintype.card_fin n) x
      refine Set.mem_iUnion.2 ⟨σ, hstrict x hx σ hσ, ?_⟩
      have : orderStats n x = fun i => x (σ i) :=
        funext fun k => orderStat_eq_of_antitone σ hσ k
      have h' : orderStats n x ∈ s := h
      rwa [this] at h'
    · obtain ⟨σ, hσ, hσs⟩ := Set.mem_iUnion.1 h
      have : orderStats n x = fun i => x (σ i) :=
        funext fun k => orderStat_eq_of_antitone σ (StrictAnti.antitone hσ) k
      change orderStats n x ∈ s
      rw [this]
      exact hσs
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : Equiv.Perm (Fin n) =>
      (fun (x : Fin n → ℝ) i => x (σ i)) ⁻¹' (A ∩ s)) := by
    intro σ τ hστ
    refine Set.disjoint_left.2 fun x hσ hτ => hστ ?_
    have h1 : StrictAnti fun i => x (σ i) := hσ.1
    have h2 : StrictAnti fun i => x (τ i) := hτ.1
    have hinj : Function.Injective x := by
      intro i j hij
      have := h1.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
      exact σ.symm.injective this
    have heq : (fun i => x (σ i)) = fun i => x (τ i) := by
      rw [← orderStats_eq_self h1.antitone, ← orderStats_eq_self h2.antitone]
      funext k
      exact (orderStat_comp_equiv σ _ x).trans (orderStat_comp_equiv τ _ x).symm
    exact Equiv.ext fun i => hinj (congrFun heq i)
  have hanti : A =ᵐ[P] {y : Fin n → ℝ | Antitone y} := by
    filter_upwards [hall] with x hx
    exact propext ⟨fun h => StrictAnti.antitone h, fun h => hstrict x hx (Equiv.refl _) h⟩
  rw [Measure.map_apply (measurable_orderStats n) hs, measure_congr hunion,
    measure_iUnion hdisj fun σ => hperm σ (hAm.inter hs)]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      P ((fun (x : Fin n → ℝ) i => x (σ i)) ⁻¹' (A ∩ s)) = P (A ∩ s) := by
    intro σ
    rw [← Measure.map_apply (hperm σ) (hAm.inter hs), hsymm σ]
  simp only [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_comm s]
  congr 1
  exact measure_congr (hanti.inter (Filter.EventuallyEq.refl _ s))

/-- Lebesgue measure is unchanged by permuting coordinates. -/
theorem volume_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (volume : Measure (Fin n → ℝ)).map (fun x i => x (σ i)) = volume :=
  (orderStat_measurePreserving_equiv volume σ).map_eq

/-- **Order statistics for symmetric nonindependent variables** (Krishna, pp. 283-284). If
`(X₁, …, X_n)` has a joint density `f` that is a symmetric function of its arguments, then
`(Y₁, …, Y_n)` has the density `n! f(y₁, …, y_n)` if `y₁ ≥ ⋯ ≥ y_n`, and `0` otherwise. -/
theorem claim_C_h {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) x, f (fun i => x (σ i)) = f x) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map (orderStats n) =
      volume.withDensity fun y => ENNReal.ofReal
        (Set.indicator {y : Fin n → ℝ | Antitone y} (fun y => n.factorial * f y) y) := by
  have hperm : ∀ σ : Equiv.Perm (Fin n), Measurable fun (x : Fin n → ℝ) i => x (σ i) := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  rw [map_orderStats_of_symmetric]
  · rw [restrict_withDensity (measurableSet_antitone_vec n),
      ← withDensity_indicator (measurableSet_antitone_vec n),
      ← withDensity_smul _ (hf.ennreal_ofReal.indicator (measurableSet_antitone_vec n))]
    congr 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hy : y ∈ {y : Fin n → ℝ | Antitone y}
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp
  · intro σ
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (hperm σ) hs, withDensity_apply _ (hperm σ hs), withDensity_apply _ hs]
    conv_rhs => rw [← volume_map_perm σ]
    rw [setLIntegral_map hs hf.ennreal_ofReal (hperm σ)]
    simp only [hsymm]
  · intro i j hij
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact ae_ne_of_ne (fun _ => (volume : Measure ℝ)) hij

/-- The joint law of independent draws from `F` has density `f(x₁) ⋯ f(x_n)`. -/
theorem pi_law_eq_withDensity {ι : Type*} [Fintype ι] (D : ValueDist) :
    (Measure.pi fun _ : ι => D.law) =
      volume.withDensity fun x : ι → ℝ => ENNReal.ofReal (∏ i, D.f (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hind : ∀ x : ι → ℝ, (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, D.f (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator D.f (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) D.f).symm
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi D.f),
        ENNReal.ofReal_zero]
  have hnn : ∀ i t, 0 ≤ (s i).indicator D.f t := fun i t =>
    Set.indicator_nonneg (fun t _ => D.f_nonneg t) t
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  simp only [hind]
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod fun i => D.f_int.indicator (hs i))
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hnn i _),
    integral_fintype_prod_eq_prod (fun i => (s i).indicator D.f),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ValueDist.law, withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal D.f_int.integrableOn
      (Filter.Eventually.of_forall D.f_nonneg)]

/-- **Joint density of the order statistics** (Krishna, p. 282): for `n` independent draws from `F`,
`(Y₁, …, Y_n)` has the density `n! f(y₁) f(y₂) ⋯ f(y_n)` if `y₁ ≥ ⋯ ≥ y_n`, and `0`
otherwise. -/
theorem claim_C_i (D : ValueDist) (n : ℕ) :
    (Measure.pi fun _ : Fin n => D.law).map (orderStats n) =
      volume.withDensity fun y => ENNReal.ofReal
        (Set.indicator {y : Fin n → ℝ | Antitone y} (fun y => n.factorial * ∏ i, D.f (y i)) y) := by
  rw [pi_law_eq_withDensity]
  refine claim_C_h (Finset.measurable_prod _ fun i _ =>
    (orderStat_measurable_f D).comp (measurable_pi_apply i)) fun σ x => ?_
  exact Equiv.prod_comp σ fun i => D.f (x i)

/-- The order statistics of independent draws from a law without atoms, without densities: `n!`
times the law of the draws, restricted to decreasing vectors. -/
theorem map_orderStats_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).map (orderStats n) = (n.factorial : ENNReal) •
      (Measure.pi fun _ : Fin n => μ).restrict {y : Fin n → ℝ | Antitone y} :=
  map_orderStats_of_symmetric _ (fun σ => (orderStat_measurePreserving_equiv μ σ).map_eq)
    fun _ _ hij => ae_ne_of_ne (fun _ => μ) hij

/-- The distribution function of a value distribution takes the value `1/2`. -/
theorem orderStat_exists_F_eq_half (D : ValueDist) : ∃ m, D.F m = 1 / 2 := by
  have hcont : Continuous D.F := by
    have h0 : Continuous fun x => (∫ t in (0 : ℝ)..x, D.f t) + ∫ t in Set.Iic (0 : ℝ), D.f t :=
      (intervalIntegral.continuous_primitive (fun a b => D.f_int.intervalIntegrable) 0).add
        continuous_const
    refine h0.congr fun y => ?_
    rw [← intervalIntegral.integral_Iic_sub_Iic D.f_int.integrableOn D.f_int.integrableOn,
      sub_add_cancel]
    rfl
  have hF : ∀ x, ProbabilityTheory.cdf D.law x = D.F x := fun x => by
    rw [ProbabilityTheory.cdf_eq_real, orderStat_law_real_Iic]
  obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot D.law).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop D.law).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  rw [hF] at ha hb
  exact mem_range_of_exists_le_of_exists_ge hcont ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-- Krishna, p. 282: the order statistics of independent draws are not independent. For `n ≥ 2`
draws from `F`, the joint law of `(Y₁, Y₂)` is not the product of the laws of `Y₁` and `Y₂`. -/
theorem claim_C_j (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n => D.law).map (fun x => (orderStat 1 x, orderStat 2 x)) ≠
      (orderStatLaw D.law n 1).prod (orderStatLaw D.law n 2) := by
  have := isProbabilityMeasure_orderStatLaw D.law n 1
  have := isProbabilityMeasure_orderStatLaw D.law n 2
  intro h
  obtain ⟨m, hm⟩ := orderStat_exists_F_eq_half D
  have hpow : (n : ℝ) + 1 < 2 ^ n := by
    have : ∀ k : ℕ, 2 ≤ k → k + 1 < 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k _ ih => rw [pow_succ]; omega
    exact_mod_cast this n hn
  -- `Y₁ ≤ m < Y₂` is impossible, but would have positive probability under independence
  have h' := congrArg (fun P => P (Set.Iic m ×ˢ Set.Ioi m)) h
  simp only [Measure.prod_prod] at h'
  rw [Measure.map_apply ((measurable_orderStat 1).prodMk (measurable_orderStat 2))
    (measurableSet_Iic.prod measurableSet_Ioi)] at h'
  have hempty : (fun x : Fin n → ℝ => (orderStat 1 x, orderStat 2 x)) ⁻¹'
      (Set.Iic m ×ˢ Set.Ioi m) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : orderStat 1 x ≤ m := hx.1
    have h2 : m < orderStat 2 x := hx.2
    have := orderStat_anti (j := 1) (k := 2) le_rfl one_le_two (by simpa using hn) x
    linarith
  rw [hempty, measure_empty] at h'
  have h1 : (orderStatLaw D.law n 1).real (Set.Iic m) = D.F m ^ n :=
    equation_C_1 D (one_le_two.trans hn) m
  have h2 : (orderStatLaw D.law n 2).real (Set.Iic m) =
      n * D.F m ^ (n - 1) - (n - 1) * D.F m ^ n := (equation_C_2 D hn m).2
  rcases mul_eq_zero.1 h'.symm with h0 | h0
  · rw [measureReal_def, h0, hm] at h1
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    simp only [ENNReal.toReal_zero] at h1
    linarith
  · have hc : (orderStatLaw D.law n 2).real (Set.Ioi m) = 0 := by rw [measureReal_def, h0]; rfl
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h2, hm] at hc
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, one_div, inv_pow, inv_pow] at hc
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    rw [pow_succ] at hc hpow
    field_simp at hc
    push_cast at hc hpow
    nlinarith

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Affiliated functions

Krishna, *Auction Theory*, Appendix D, pp. 285-286: the affiliation inequality (D.1), stated for a
real function on any lattice, so that one definition serves `ℝ × ℝ`, `ι → ℝ` and `ℝ × (Fin n → ℝ)`.

* `AffiliatedOn S f` is (D.1) for points of `S`; `Affiliated f` is (D.1) everywhere. A density on
  a product of intervals `S`, extended by zero, satisfies the second iff it satisfies the first.
* Rules: products of affiliated functions, products of functions of one variable (independence),
  nondecreasing coordinatewise transformations, indicators of sublattices.
* The pairwise criterion: a positive function on a product of intervals is affiliated iff (D.1)
  holds when only two coordinates vary.
-/

namespace Krishna.Foundations

variable {α β ι : Type*}

/-- **Equation (D.1)** (Krishna, p. 285), on the whole lattice: `f x * f y` is at most the
product of the values of `f` at the join and at the meet. For `ι → ℝ` the join and the meet are
the component-wise maximum and minimum. -/
def Affiliated [Lattice α] (f : α → ℝ) : Prop :=
  ∀ x y, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)

/-- **Equation (D.1)** (Krishna, p. 285), for points of a set `S`, such as the product of
intervals on which the density lives. -/
def AffiliatedOn [Lattice α] (S : Set α) (f : α → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x * f y ≤ f (x ⊔ y) * f (x ⊓ y)

/-- The inequality on the whole lattice restricts to any set. -/
theorem Affiliated.affiliatedOn [Lattice α] {f : α → ℝ} (h : Affiliated f) (S : Set α) :
    AffiliatedOn S f :=
  fun x _ y _ => h x y

/-- The inequality on the whole lattice is the inequality on the set of all points. -/
theorem affiliatedOn_univ [Lattice α] {f : α → ℝ} :
    AffiliatedOn Set.univ f ↔ Affiliated f :=
  ⟨fun h x y => h x trivial y trivial, fun h => h.affiliatedOn _⟩

/-- Affiliation on a set passes to subsets. -/
theorem AffiliatedOn.mono [Lattice α] {S T : Set α} {f : α → ℝ} (h : AffiliatedOn T f)
    (hST : S ⊆ T) : AffiliatedOn S f :=
  fun x hx y hy => h x (hST hx) y (hST hy)

/-- Krishna, p. 285: a nonnegative function that is affiliated on a sublattice, in particular on
a product of intervals, remains affiliated when it is extended by zero. -/
theorem AffiliatedOn.indicator [Lattice α] {S : Set α} {f : α → ℝ} (h : AffiliatedOn S f)
    (hS : IsSublattice S) (hf : ∀ x ∈ S, 0 ≤ f x) : Affiliated (S.indicator f) := by
  intro x y
  have h0 : ∀ z, 0 ≤ S.indicator f z := fun z => Set.indicator_nonneg hf z
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hS.supClosed hx hy), Set.indicator_of_mem (hS.infClosed hx hy)]
      exact h x hx y hy
    · rw [Set.indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (h0 _) (h0 _)
  · rw [Set.indicator_of_notMem hx, zero_mul]
    exact mul_nonneg (h0 _) (h0 _)

/-- The extension by zero is affiliated iff the function is affiliated on the sublattice. -/
theorem affiliated_indicator_iff [Lattice α] {S : Set α} {f : α → ℝ} (hS : IsSublattice S)
    (hf : ∀ x ∈ S, 0 ≤ f x) : Affiliated (S.indicator f) ↔ AffiliatedOn S f := by
  refine ⟨fun h x hx y hy => ?_, fun h => h.indicator hS hf⟩
  have := h x y
  rwa [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
    Set.indicator_of_mem (hS.supClosed hx hy), Set.indicator_of_mem (hS.infClosed hx hy)] at this

/-- A product of sets of real numbers (or of any chains) is a sublattice. -/
theorem isSublattice_pi_linearOrder {γ : ι → Type*} [∀ i, LinearOrder (γ i)]
    (s : Set ι) (I : ∀ i, Set (γ i)) : IsSublattice (s.pi I) :=
  ⟨supClosed_pi fun _ _ => LinearOrder.supClosed _,
    infClosed_pi fun _ _ => LinearOrder.infClosed _⟩

/-- A product of two sublattices is a sublattice. -/
theorem isSublattice_prod_set [Lattice α] [Lattice β] {S : Set α} {T : Set β}
    (hS : IsSublattice S) (hT : IsSublattice T) : IsSublattice (S ×ˢ T) :=
  ⟨fun _ hx _ hy => ⟨hS.supClosed hx.1 hy.1, hT.supClosed hx.2 hy.2⟩,
    fun _ hx _ hy => ⟨hS.infClosed hx.1 hy.1, hT.infClosed hx.2 hy.2⟩⟩

/-- An order interval of a lattice is a sublattice. -/
theorem isSublattice_Icc [Lattice α] (a b : α) : IsSublattice (Set.Icc a b) :=
  ⟨fun _ hx _ hy => ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩,
    fun _ hx _ hy => ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩

/-- Every function of one real variable is affiliated, with equality in (D.1). -/
theorem affiliated_eq_of_linearOrder [LinearOrder α] (f : α → ℝ) (x y : α) :
    f (x ⊔ y) * f (x ⊓ y) = f x * f y := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h, mul_comm]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- Every function on a chain is affiliated. -/
theorem affiliated_of_linearOrder [LinearOrder α] (f : α → ℝ) : Affiliated f :=
  fun x y => (affiliated_eq_of_linearOrder f x y).ge

/-- A constant multiple of an affiliated function is affiliated. -/
theorem Affiliated.const_mul [Lattice α] {f : α → ℝ} (h : Affiliated f) (c : ℝ) :
    Affiliated fun x => c * f x := by
  intro x y
  have := mul_le_mul_of_nonneg_left (h x y) (mul_self_nonneg c)
  calc c * f x * (c * f y) = c * c * (f x * f y) := by ring
    _ ≤ c * c * (f (x ⊔ y) * f (x ⊓ y)) := this
    _ = _ := by ring

/-- The product of nonnegative affiliated functions is affiliated. -/
theorem Affiliated.mul [Lattice α] {f g : α → ℝ} (hf : Affiliated f) (hg : Affiliated g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) : Affiliated fun x => f x * g x := by
  intro x y
  calc f x * g x * (f y * g y) = f x * f y * (g x * g y) := by ring
    _ ≤ f (x ⊔ y) * f (x ⊓ y) * (g (x ⊔ y) * g (x ⊓ y)) :=
      mul_le_mul (hf x y) (hg x y) (mul_nonneg (hg0 _) (hg0 _)) (mul_nonneg (hf0 _) (hf0 _))
    _ = _ := by ring

/-- A finite product of nonnegative affiliated functions is affiliated. -/
theorem affiliated_finset_prod {κ : Type*} [Lattice α] (s : Finset κ) {f : κ → α → ℝ}
    (hf : ∀ k ∈ s, Affiliated (f k)) (hf0 : ∀ k ∈ s, ∀ x, 0 ≤ f k x) :
    Affiliated fun x => ∏ k ∈ s, f k x := by
  intro x y
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k hk => mul_nonneg (hf0 k hk _) (hf0 k hk _)) ?_
  exact fun k hk => hf k hk x y

/-- Affiliation is preserved by composition with a map that preserves joins and meets. -/
theorem Affiliated.comp [Lattice α] [Lattice β] {f : β → ℝ} (h : Affiliated f) {φ : α → β}
    (hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) (hinf : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    Affiliated fun x => f (φ x) := by
  intro x y
  simp only [hsup, hinf]
  exact h _ _

/-- **Independence implies affiliation** (Krishna, p. 285, consequence of (D.1)): a product of
functions of single coordinates satisfies (D.1) with equality. -/
theorem affiliated_of_independent [Fintype ι] {γ : ι → Type*} [∀ i, LinearOrder (γ i)]
    (f : ∀ i, γ i → ℝ) : Affiliated fun x : ∀ i, γ i => ∏ i, f i (x i) := by
  intro x y
  refine le_of_eq ?_
  simp only [← Finset.prod_mul_distrib, Pi.sup_apply, Pi.inf_apply]
  exact Finset.prod_congr rfl fun i _ => (affiliated_eq_of_linearOrder (f i) _ _).symm

/-- Two independent variables: `f x * g y` is affiliated. -/
theorem affiliated_of_independent_two [LinearOrder α] [LinearOrder β] (f : α → ℝ) (g : β → ℝ) :
    Affiliated fun p : α × β => f p.1 * g p.2 := by
  intro x y
  have h1 := affiliated_eq_of_linearOrder f x.1 y.1
  have h2 := affiliated_eq_of_linearOrder g x.2 y.2
  refine le_of_eq ?_
  calc f x.1 * g x.2 * (f y.1 * g y.2) = f x.1 * f y.1 * (g x.2 * g y.2) := by ring
    _ = f (x.1 ⊔ y.1) * f (x.1 ⊓ y.1) * (g (x.2 ⊔ y.2) * g (x.2 ⊓ y.2)) := by rw [h1, h2]
    _ = _ := by simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]; ring

/-- **Monotone transformations.** If each `φ i` is nondecreasing, then `f ∘ φ` (coordinatewise)
is affiliated whenever `f` is. -/
theorem Affiliated.comp_monotone {γ δ : ι → Type*} [∀ i, LinearOrder (γ i)]
    [∀ i, Lattice (δ i)] {f : (∀ i, δ i) → ℝ} (h : Affiliated f) {φ : ∀ i, γ i → δ i}
    (hφ : ∀ i, Monotone (φ i)) : Affiliated fun x : ∀ i, γ i => f fun i => φ i (x i) :=
  h.comp (fun x y => funext fun i => (hφ i).map_sup (x i) (y i))
    fun x y => funext fun i => (hφ i).map_inf (x i) (y i)

/-- The density of increasing functions `Z i = φ i (X i)` of affiliated variables, which is
`f (ψ z) * ∏ i, w i (z i)` with `ψ i` the inverse of `φ i` and `w i ≥ 0` its derivative, is
affiliated. -/
theorem Affiliated.change_of_variables [Fintype ι] {f : (ι → ℝ) → ℝ} (h : Affiliated f)
    (hf : ∀ x, 0 ≤ f x) {ψ : ι → ℝ → ℝ} (hψ : ∀ i, Monotone (ψ i)) {w : ι → ℝ → ℝ}
    (hw : ∀ i t, 0 ≤ w i t) :
    Affiliated fun z : ι → ℝ => f (fun i => ψ i (z i)) * ∏ i, w i (z i) :=
  (h.comp_monotone hψ).mul (affiliated_of_independent w) (fun _ => hf _)
    fun _ => Finset.prod_nonneg fun i _ => hw i _

/-- The indicator of a sublattice is affiliated. -/
theorem affiliated_indicator_one [Lattice α] {S : Set α} (hS : IsSublattice S) :
    Affiliated (S.indicator fun _ => (1 : ℝ)) :=
  AffiliatedOn.indicator (fun _ _ _ _ => le_rfl) hS fun _ _ => zero_le_one

/-! ### The pairwise criterion -/

/-- Supermodularity on a product of chains, from two coordinates to one coordinate against
many: if `g` has increasing differences in each pair of coordinates, then the gain from raising
coordinate `i` is nondecreasing in the other coordinates. -/
theorem supermodular_raise_one [Finite ι] [DecidableEq ι] {I : ι → Set ℝ} {g : (ι → ℝ) → ℝ}
    (hg : ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, x i ≤ s → x j ≤ t →
      g (Function.update x i s) + g (Function.update x j t) ≤
        g (Function.update (Function.update x i s) j t) + g x)
    {u b : ι → ℝ} (hu : u ∈ Set.univ.pi I) (hb : b ∈ Set.univ.pi I) (hub : u ≤ b) (i : ι)
    (hi : b i = u i) {s : ℝ} (hs : s ∈ I i) (his : u i ≤ s) :
    g (Function.update u i s) + g b ≤ g (Function.update b i s) + g u := by
  cases nonempty_fintype ι
  have key : ∀ T : Finset ι, g (Function.update u i s) + g (T.piecewise b u) ≤
      g (Function.update (T.piecewise b u) i s) + g u := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have hTi : T.piecewise b u i = u i := by
        by_cases h : i ∈ T <;> simp [h, hi]
      by_cases hij : i = j
      · subst hij
        have : (insert i T).piecewise b u = T.piecewise b u := by
          rw [Finset.piecewise_insert, hi, ← hTi, Function.update_eq_self]
        rw [this]
        exact ih
      · have hmem : T.piecewise b u ∈ Set.univ.pi I := by
          intro k _
          by_cases h : k ∈ T
          · simpa [h] using hb k trivial
          · simpa [h] using hu k trivial
        have hTj : T.piecewise b u j = u j := by simp [hj]
        have := hg _ hmem i j hij s hs (b j) (hb j trivial) (hTi.trans_le his)
          (hTj.trans_le (hub j))
        rw [Finset.piecewise_insert, Function.update_comm (Ne.symm hij)]
        linarith
  simpa using key Finset.univ

/-- Supermodularity on a product of chains follows from increasing differences in each pair of
coordinates. -/
theorem supermodular_of_pairwise [Finite ι] [DecidableEq ι] {I : ι → Set ℝ} {g : (ι → ℝ) → ℝ}
    (hg : ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, x i ≤ s → x j ≤ t →
      g (Function.update x i s) + g (Function.update x j t) ≤
        g (Function.update (Function.update x i s) j t) + g x)
    {a b : ι → ℝ} (ha : a ∈ Set.univ.pi I) (hb : b ∈ Set.univ.pi I) :
    g a + g b ≤ g (a ⊔ b) + g (a ⊓ b) := by
  cases nonempty_fintype ι
  have hL := isSublattice_pi_linearOrder Set.univ I
  have hu := hL.infClosed ha hb
  have key : ∀ T : Finset ι, g (T.piecewise a (a ⊓ b)) + g b ≤
      g (T.piecewise a (a ⊓ b) ⊔ b) + g (a ⊓ b) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [add_comm]
    | insert j T hj ih =>
      set c := T.piecewise a (a ⊓ b) with hc
      have hcj : c j = a j ⊓ b j := by simp [hc, hj]
      have hcm : c ∈ Set.univ.pi I := by
        intro k _
        by_cases h : k ∈ T
        · simpa [hc, h] using ha k trivial
        · simpa [hc, h] using hu k trivial
      rw [Finset.piecewise_insert, ← hc]
      rcases le_total (a j) (b j) with h | h
      · have : Function.update c j (a j) = c := by
          rw [show a j = c j by rw [hcj, inf_eq_left.2 h], Function.update_eq_self]
        rw [this]
        exact ih
      · have hcb : (c ⊔ b) j = c j := by
          rw [Pi.sup_apply, hcj, inf_eq_right.2 h, sup_idem]
        have h1 := supermodular_raise_one hg hcm (hL.supClosed hcm hb) le_sup_left j hcb
          (ha j trivial) (hcj.trans_le inf_le_left)
        have h2 : Function.update c j (a j) ⊔ b = Function.update (c ⊔ b) j (a j) := by
          ext k
          by_cases hk : k = j
          · subst hk
            simp [h]
          · simp [hk]
        rw [h2]
        linarith
  simpa using key Finset.univ

/-- A positive function is affiliated on a sublattice iff its logarithm is supermodular there
(Krishna, footnote 1, p. 285). -/
theorem affiliatedOn_iff_log_supermodular [Lattice α] {S : Set α} {f : α → ℝ}
    (hS : IsSublattice S) (hf : ∀ x ∈ S, 0 < f x) :
    AffiliatedOn S f ↔ ∀ x ∈ S, ∀ y ∈ S,
      Real.log (f x) + Real.log (f y) ≤ Real.log (f (x ⊔ y)) + Real.log (f (x ⊓ y)) := by
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have h1 := hf x hx
  have h2 := hf y hy
  have h3 := hf _ (hS.supClosed hx hy)
  have h4 := hf _ (hS.infClosed hx hy)
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
    Real.log_le_log_iff (mul_pos h1 h2) (mul_pos h3 h4)]

/-- **Pairwise criterion for affiliation.** A function that is positive on a product of sets of
reals, such as a product of intervals, is affiliated there iff (D.1) holds for every two points
that are obtained from a common point by raising one coordinate each. Positivity is needed. -/
theorem affiliatedOn_pi_iff_pairwise [Finite ι] [DecidableEq ι] {I : ι → Set ℝ}
    {f : (ι → ℝ) → ℝ} (hf : ∀ x ∈ Set.univ.pi I, 0 < f x) :
    AffiliatedOn (Set.univ.pi I) f ↔
      ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → ∀ s ∈ I i, ∀ t ∈ I j, x i ≤ s → x j ≤ t →
        f (Function.update x i s) * f (Function.update x j t) ≤
          f (Function.update (Function.update x i s) j t) * f x := by
  have hup : ∀ x ∈ Set.univ.pi I, ∀ i, ∀ s ∈ I i, Function.update x i s ∈ Set.univ.pi I := by
    intro x hx i s hs k _
    by_cases hk : k = i
    · subst hk
      simpa using hs
    · simpa [hk] using hx k trivial
  constructor
  · intro h x hx i j hij s hs t ht hxs hxt
    have := h _ (hup x hx i s hs) _ (hup x hx j t ht)
    have e1 : Function.update x i s ⊔ Function.update x j t =
        Function.update (Function.update x i s) j t := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [Ne.symm hij, hxt]
      · by_cases hk' : k = i
        · subst hk'
          simp [hij, hxs]
        · simp [hk, hk']
    have e2 : Function.update x i s ⊓ Function.update x j t = x := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [Ne.symm hij, hxt]
      · by_cases hk' : k = i
        · subst hk'
          simp [hij, hxs]
        · simp [hk, hk']
    rwa [e1, e2] at this
  · intro h
    rw [affiliatedOn_iff_log_supermodular (isSublattice_pi_linearOrder _ _) hf]
    intro x hx y hy
    refine supermodular_of_pairwise (g := fun x => Real.log (f x)) ?_ hx hy
    intro x hx i j hij s hs t ht hxs hxt
    have h1 := hf _ (hup x hx i s hs)
    have h2 := hf _ (hup x hx j t ht)
    have h3 := hf _ (hup _ (hup x hx i s hs) j t ht)
    have h4 := hf x hx
    rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne',
      Real.log_le_log_iff (mul_pos h1 h2) (mul_pos h3 h4)]
    exact h x hx i j hij s hs t ht hxs hxt

/-- **Two variables** (Krishna, p. 286, first display): (D.1) for a function of two real variables
is `f (x', y) * f (x, y') ≤ f (x, y) * f (x', y')` for `x ≤ x'` and `y ≤ y'`. No positivity is
needed. The first variable may itself be a vector on one side of the equivalence, see
`Affiliated.cross_le`. -/
theorem affiliated_prod_iff [LinearOrder α] [LinearOrder β] {f : α × β → ℝ} :
    Affiliated f ↔ ∀ x x' y y', x ≤ x' → y ≤ y' →
      f (x', y) * f (x, y') ≤ f (x, y) * f (x', y') := by
  constructor
  · intro h x x' y y' hx hy
    have := h (x', y) (x, y')
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hx, sup_eq_right.2 hy, inf_eq_right.2 hx,
      inf_eq_left.2 hy] at this
    linarith
  · rintro h ⟨x, y⟩ ⟨x', y'⟩
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x x' with hx | hx <;> rcases le_total y y' with hy | hy
    · simp [hx, hy, mul_comm]
    · have := h x x' y' y hx hy
      simp only [sup_eq_right.2 hx, sup_eq_left.2 hy, inf_eq_left.2 hx, inf_eq_right.2 hy]
      linarith
    · have := h x' x y y' hx hy
      simp only [sup_eq_left.2 hx, sup_eq_right.2 hy, inf_eq_right.2 hx, inf_eq_left.2 hy]
      linarith
    · simp [hx, hy]

/-- The cross inequality for a (vector) conditioning variable `x ≤ x'` and any second variable
`y ≤ y'` (Krishna, pp. 286-287). -/
theorem Affiliated.cross_le [Lattice α] [Lattice β] {f : α × β → ℝ} (h : Affiliated f)
    {x x' : α} {y y' : β} (hx : x ≤ x') (hy : y ≤ y') :
    f (x', y) * f (x, y') ≤ f (x, y) * f (x', y') := by
  have := h (x', y) (x, y')
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hx, sup_eq_right.2 hy, inf_eq_right.2 hx,
    inf_eq_left.2 hy] at this
  linarith

/-- The two-point inequality with a monotone first argument: for `x ≤ x'`,
`f (x, y) * f (x', z) ≤ f (x, y ⊓ z) * f (x', y ⊔ z)`. -/
theorem Affiliated.slice_le [Lattice α] [Lattice β] {f : α × β → ℝ} (h : Affiliated f)
    {x x' : α} (hx : x ≤ x') (y z : β) :
    f (x, y) * f (x', z) ≤ f (x', y ⊔ z) * f (x, y ⊓ z) := by
  have := h (x, y) (x', z)
  rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hx, inf_eq_left.2 hx] at this

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Affiliation and the cross derivatives of the log density

Krishna, *Auction Theory*, Appendix D, p. 285: for a density that is positive and twice
continuously differentiable in the interior of a product of intervals, (D.1) is equivalent to
(D.2), `∂² ln f / ∂xᵢ ∂xⱼ ≥ 0` for all `i ≠ j`.

* `equation_D_2_iff`: the equivalence on a product of open intervals.
* `equation_D_2_iff_closure`: (D.1) on the closed product of intervals, for a density that is
  continuous up to the boundary, where it may vanish.
* `affiliated_prod_iff_deriv`: the case of two variables.
-/

namespace Krishna.Foundations

/-- The cross second derivative `∂² g / ∂xⱼ ∂xᵢ` of a function of several real variables. -/
noncomputable def crossDeriv {ι : Type*} [DecidableEq ι] (g : (ι → ℝ) → ℝ) (i j : ι)
    (x : ι → ℝ) : ℝ :=
  deriv (fun t => deriv (fun s => g (Function.update (Function.update x i s) j t)) (x i)) (x j)

/-- Two variables: a `C²` function on an open rectangle has increasing differences iff its cross
derivative is nonnegative. -/
theorem increasing_differences_iff_deriv {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    (hA' : A.OrdConnected) (hB' : B.OrdConnected) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (A ×ˢ B)) :
    (∀ s ∈ A, ∀ s' ∈ A, ∀ t ∈ B, ∀ t' ∈ B, s ≤ s' → t ≤ t' →
      φ (s', t) + φ (s, t') ≤ φ (s', t') + φ (s, t)) ↔
    ∀ s ∈ A, ∀ t ∈ B, 0 ≤ deriv (fun t => deriv (fun s => φ (s, t)) s) t := by
  have hAB : IsOpen (A ×ˢ B) := hA.prod hB
  have hd : ∀ s ∈ A, ∀ t ∈ B,
      HasDerivAt (fun s => φ (s, t)) (fderiv ℝ φ (s, t) (1, 0)) s := by
    intro s hs t ht
    have h1 : HasFDerivAt φ (fderiv ℝ φ (s, t)) (s, t) :=
      ((hφ.differentiableOn (by norm_num)).differentiableAt
        (hAB.mem_nhds ⟨hs, ht⟩)).hasFDerivAt
    exact h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have hG : DifferentiableOn ℝ (fun p => fderiv ℝ φ p (1, 0)) (A ×ˢ B) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ φ) (A ×ˢ B) :=
      hφ.fderiv_of_isOpen hAB (by norm_num)
    exact (h1.differentiableOn (by norm_num)).clm_apply (differentiableOn_const _)
  have hd2 : ∀ s ∈ A, ∀ t ∈ B, DifferentiableAt ℝ (fun t => fderiv ℝ φ (s, t) (1, 0)) t := by
    intro s hs t ht
    exact ((hG (s, t) ⟨hs, ht⟩).differentiableAt (hAB.mem_nhds ⟨hs, ht⟩)).comp t
      ((differentiableAt_const s).prodMk differentiableAt_id)
  have hcross : ∀ s ∈ A, ∀ t ∈ B, deriv (fun t => deriv (fun s => φ (s, t)) s) t =
      deriv (fun t => fderiv ℝ φ (s, t) (1, 0)) t := by
    intro s hs t ht
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hB.mem_nhds ht] with t' ht'
    exact (hd s hs t' ht').deriv
  constructor
  · intro h s hs t ht
    rw [hcross s hs t ht]
    have hmono : MonotoneOn (fun t => fderiv ℝ φ (s, t) (1, 0)) B := by
      intro t₁ h₁ t₂ h₂ h12
      have hdiff := (hd s hs t₂ h₂).sub (hd s hs t₁ h₁)
      have hm : MonotoneOn (fun s => φ (s, t₂) - φ (s, t₁)) A := by
        intro s₁ hs₁ s₂ hs₂ hss
        have := h s₁ hs₁ s₂ hs₂ t₁ h₁ t₂ h₂ hss h12
        simp only
        linarith
      have h0 : 0 ≤ derivWithin (fun s => φ (s, t₂) - φ (s, t₁)) A s := hm.derivWithin_nonneg
      rw [derivWithin_of_isOpen hA hs] at h0
      have h1 : deriv (fun s => φ (s, t₂) - φ (s, t₁)) s = _ := hdiff.deriv
      rw [h1] at h0
      simp only
      linarith
    have h0 : 0 ≤ derivWithin (fun t => fderiv ℝ φ (s, t) (1, 0)) B t := hmono.derivWithin_nonneg
    rwa [derivWithin_of_isOpen hB ht] at h0
  · intro h s hs s' hs' t ht t' ht' hss htt
    have hmono : ∀ r ∈ A, MonotoneOn (fun t => fderiv ℝ φ (r, t) (1, 0)) B := by
      intro r hr
      refine monotoneOn_of_deriv_nonneg hB'.convex
        (fun t ht => (hd2 r hr t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd2 r hr t (interior_subset ht)).differentiableWithinAt) fun t ht => ?_
      rw [← hcross r hr t (interior_subset ht)]
      exact h r hr t (interior_subset ht)
    have hm : MonotoneOn (fun s => φ (s, t') - φ (s, t)) A := by
      refine monotoneOn_of_deriv_nonneg hA'.convex
        (fun r hr => ((hd r hr t' ht').sub (hd r hr t ht)).continuousAt.continuousWithinAt)
        (fun r hr => ((hd r (interior_subset hr) t' ht').sub
          (hd r (interior_subset hr) t ht)).differentiableAt.differentiableWithinAt)
        fun r hr => ?_
      have hr' := interior_subset hr
      have h1 : deriv (fun s => φ (s, t') - φ (s, t)) r = _ :=
        ((hd r hr' t' ht').sub (hd r hr' t ht)).deriv
      rw [h1, sub_nonneg]
      exact hmono r hr' ht ht' htt
    have := hm hs hs' hss
    simp only at this
    linarith

/-- **(D.1) ⇔ (D.2)** (Krishna, p. 285), on a product `U` of open intervals, bounded or not: a
positive `C²` function is affiliated on `U` iff all off-diagonal second derivatives of its
logarithm are nonnegative on `U`. -/
theorem equation_D_2_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Set ℝ}
    (hI : ∀ i, IsOpen (I i)) (hI' : ∀ i, (I i).OrdConnected) {f : (ι → ℝ) → ℝ}
    (hf : ∀ x ∈ Set.univ.pi I, 0 < f x) (hC : ContDiffOn ℝ 2 f (Set.univ.pi I)) :
    AffiliatedOn (Set.univ.pi I) f ↔
      ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → 0 ≤ crossDeriv (fun x => Real.log (f x)) i j x := by
  have hup : ∀ x ∈ Set.univ.pi I, ∀ i, ∀ s ∈ I i, Function.update x i s ∈ Set.univ.pi I := by
    intro x hx i s hs k _
    by_cases hk : k = i
    · subst hk
      simpa using hs
    · simpa [hk] using hx k trivial
  have hlog : ContDiffOn ℝ 2 (fun x => Real.log (f x)) (Set.univ.pi I) :=
    hC.log fun x hx => (hf x hx).ne'
  -- the two-variable section through `x`
  have hsec : ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j →
      ((∀ s ∈ I i, ∀ s' ∈ I i, ∀ t ∈ I j, ∀ t' ∈ I j, s ≤ s' → t ≤ t' →
        Real.log (f (Function.update (Function.update x i s') j t)) +
            Real.log (f (Function.update (Function.update x i s) j t')) ≤
          Real.log (f (Function.update (Function.update x i s') j t')) +
            Real.log (f (Function.update (Function.update x i s) j t))) ↔
      ∀ s ∈ I i, ∀ t ∈ I j, 0 ≤ deriv (fun t => deriv (fun s =>
        Real.log (f (Function.update (Function.update x i s) j t))) s) t) := by
    intro x hx i j hij
    refine increasing_differences_iff_deriv (hI i) (hI j) (hI' i) (hI' j)
      (φ := fun p => Real.log (f (Function.update (Function.update x i p.1) j p.2))) ?_
    refine hlog.comp (g := fun x => Real.log (f x)) ?_
      (fun p hp => hup _ (hup x hx i _ hp.1) j _ hp.2)
    refine ContDiff.contDiffOn (contDiff_pi.2 fun k => ?_)
    by_cases hk : k = j
    · subst hk
      simpa using contDiff_snd
    · by_cases hk' : k = i
      · subst hk'
        simpa [hij] using contDiff_fst
      · simpa [hk, hk'] using contDiff_const
  rw [affiliatedOn_pi_iff_pairwise hf]
  have hpos : ∀ a ∈ Set.univ.pi I, ∀ b ∈ Set.univ.pi I, ∀ c ∈ Set.univ.pi I,
      ∀ d ∈ Set.univ.pi I, (f a * f b ≤ f c * f d ↔
        Real.log (f a) + Real.log (f b) ≤ Real.log (f c) + Real.log (f d)) := by
    intro a ha b hb c hc d hd
    rw [← Real.log_mul (hf a ha).ne' (hf b hb).ne', ← Real.log_mul (hf c hc).ne' (hf d hd).ne',
      Real.log_le_log_iff (mul_pos (hf a ha) (hf b hb)) (mul_pos (hf c hc) (hf d hd))]
  constructor
  · intro h x hx i j hij
    have := (hsec x hx i j hij).1 ?_ (x i) (hx i trivial) (x j) (hx j trivial)
    · exact this
    · intro s hs s' hs' t ht t' ht' hss htt
      set z := Function.update (Function.update x i s) j t with hz
      have hzm : z ∈ Set.univ.pi I := hup _ (hup x hx i s hs) j t ht
      have hzi : z i = s := by simp [hz, hij]
      have hzj : z j = t := by simp [hz]
      have h1 := h z hzm i j hij s' hs' t' ht' (hzi.trans_le hss) (hzj.trans_le htt)
      have e1 : Function.update z i s' = Function.update (Function.update x i s') j t := by
        rw [hz, Function.update_comm hij.symm, Function.update_idem]
      have e2 : Function.update z j t' = Function.update (Function.update x i s) j t' := by
        rw [hz, Function.update_idem]
      rw [e2, e1, Function.update_idem] at h1
      exact (hpos _ (hup _ (hup x hx i s' hs') j t ht) _ (hup _ (hup x hx i s hs) j t' ht') _
        (hup _ (hup x hx i s' hs') j t' ht') _ hzm).1 h1
  · intro h x hx i j hij s hs t ht hxs hxt
    have h1 := (hsec x hx i j hij).2 ?_ (x i) (hx i trivial) s hs (x j) (hx j trivial) t ht hxs hxt
    · rw [Function.update_eq_self, Function.update_eq_self] at h1
      have e1 : Function.update (Function.update x i s) j (x j) = Function.update x i s := by
        rw [Function.update_comm hij, Function.update_eq_self]
      rw [e1] at h1
      exact (hpos _ (hup x hx i s hs) _ (hup x hx j t ht) _ (hup _ (hup x hx i s hs) j t ht) _
        hx).2 h1
    · intro s hs t ht
      have := h _ (hup _ (hup x hx i s hs) j t ht) i j hij
      simp only [crossDeriv] at this
      have e1 : Function.update (Function.update x i s) j t i = s := by simp [hij]
      have e2 : Function.update (Function.update x i s) j t j = t := by simp
      rw [e1, e2] at this
      refine this.trans_eq ?_
      congr 1
      funext t'
      congr 1
      funext s'
      have e3 : Function.update (Function.update (Function.update x i s) j t) i s' =
          Function.update (Function.update x i s') j t := by
        rw [Function.update_comm hij.symm, Function.update_idem]
      rw [e3, Function.update_idem]

/-- The affiliation inequality extends from a set to its closure by continuity, so that nothing
need be assumed about the density at the boundary beyond continuity. -/
theorem AffiliatedOn.closure {α : Type*} [Lattice α] [TopologicalSpace α] [ContinuousSup α]
    [ContinuousInf α] {S : Set α} (hS : IsSublattice S) {f : α → ℝ}
    (hf : ContinuousOn f (_root_.closure S)) (h : AffiliatedOn S f) :
    AffiliatedOn (_root_.closure S) f := by
  intro x hx y hy
  have hxy : (x, y) ∈ _root_.closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  have hne : (nhdsWithin (x, y) (S ×ˢ S)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxy
  have cl : IsClosed (_root_.closure S) := isClosed_closure
  have hsup : x ⊔ y ∈ _root_.closure S :=
    map_mem_closure₂ continuous_sup hx hy fun a ha b hb => hS.supClosed ha hb
  have hinf : x ⊓ y ∈ _root_.closure S :=
    map_mem_closure₂ continuous_inf hx hy fun a ha b hb => hS.infClosed ha hb
  have t : ∀ φ : α × α → α, Continuous φ → φ (x, y) ∈ _root_.closure S →
      (∀ p ∈ S ×ˢ S, φ p ∈ S) →
      Filter.Tendsto (fun p => f (φ p)) (nhdsWithin (x, y) (S ×ˢ S)) (nhds (f (φ (x, y)))) := by
    intro φ hφ hmem hmaps
    refine (hf _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact hφ.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact subset_closure (hmaps p hp)
  refine le_of_tendsto_of_tendsto
    ((t Prod.fst continuous_fst hx fun p hp => hp.1).mul
      (t Prod.snd continuous_snd hy fun p hp => hp.2))
    ((t (fun p => p.1 ⊔ p.2) continuous_sup hsup fun p hp => hS.supClosed hp.1 hp.2).mul
      (t (fun p => p.1 ⊓ p.2) continuous_inf hinf fun p hp => hS.infClosed hp.1 hp.2)) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact h p.1 hp.1 p.2 hp.2

/-- **(D.1) ⇔ (D.2) on closed intervals** (Krishna, p. 285): (D.1) on the whole product of
intervals `closure U` is equivalent to (D.2) in its interior `U`, when `f` is positive and `C²` in
`U` and continuous up to the boundary. The density may vanish on the boundary. -/
theorem equation_D_2_iff_closure {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Set ℝ}
    (hI : ∀ i, IsOpen (I i)) (hI' : ∀ i, (I i).OrdConnected) {f : (ι → ℝ) → ℝ}
    (hf : ∀ x ∈ Set.univ.pi I, 0 < f x) (hC : ContDiffOn ℝ 2 f (Set.univ.pi I))
    (hc : ContinuousOn f (closure (Set.univ.pi I))) :
    AffiliatedOn (closure (Set.univ.pi I)) f ↔
      ∀ x ∈ Set.univ.pi I, ∀ i j, i ≠ j → 0 ≤ crossDeriv (fun x => Real.log (f x)) i j x := by
  have : ContinuousSup (ι → ℝ) := ⟨continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).sup ((continuous_apply i).comp continuous_snd)⟩
  have : ContinuousInf (ι → ℝ) := ⟨continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).inf ((continuous_apply i).comp continuous_snd)⟩
  rw [← equation_D_2_iff hI hI' hf hC]
  exact ⟨fun h => h.mono subset_closure, fun h => h.closure (isSublattice_pi_linearOrder _ _) hc⟩

/-- **(D.1) ⇔ (D.2) for two variables** (Krishna, p. 285), for a function on `ℝ × ℝ`. -/
theorem affiliated_prod_iff_deriv {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    (hA' : A.OrdConnected) (hB' : B.OrdConnected) {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ A ×ˢ B, 0 < f p) (hC : ContDiffOn ℝ 2 f (A ×ˢ B)) :
    AffiliatedOn (A ×ˢ B) f ↔ ∀ s ∈ A, ∀ t ∈ B,
      0 ≤ deriv (fun t => deriv (fun s => Real.log (f (s, t))) s) t := by
  have hS : IsSublattice (A ×ˢ B) :=
    isSublattice_prod_set ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
      ⟨LinearOrder.supClosed _, LinearOrder.infClosed _⟩
  rw [← increasing_differences_iff_deriv hA hB hA' hB' (φ := fun p => Real.log (f p))
    (hC.log fun x hx => (hf x hx).ne'), affiliatedOn_iff_log_supermodular hS hf]
  constructor
  · intro h s hs s' hs' t ht t' ht' hss htt
    have := h (s', t) ⟨hs', ht⟩ (s, t') ⟨hs, ht'⟩
    rwa [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hss, sup_eq_right.2 htt,
      inf_eq_right.2 hss, inf_eq_left.2 htt] at this
  · rintro h ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total s s' with h1 | h1 <;> rcases le_total t t' with h2 | h2
    · simp [h1, h2, add_comm]
    · have := h s hs s' hs' t' ht' t ht h1 h2
      simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      linarith
    · have := h s' hs' s hs t ht t' ht' h1 h2
      simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      linarith
    · simp [h1, h2]

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The four functions theorem on product spaces, and the affiliation order on measures

Krishna, *Auction Theory*, Appendix D, pp. 285-288, uses without proof that affiliation passes to
marginals and that conditional expectations of nondecreasing functions are monotone. Both follow
from the four functions theorem of Ahlswede and Daykin for product measures on `ℝⁿ` (Karlin and
Rinott, 1980), which is proved here. Mathlib has it for finite distributive lattices only.

* `AffLE μ ν` ("`ν` dominates `μ` in the affiliation order") says that the four functions
  inequality holds with `μ` under the smaller and `ν` under the larger points.
  `AffiliatedLaw μ` is `AffLE μ μ`.
* `affiliatedLaw_of_linearOrder`, `AffLE.prod`, `AffLE.pi`: any measure on a chain, and products.
* `AffLE.withDensity`, `AffLE.restrict`, `AffLE.map`: densities, sets, images.
* `AffLE.integral_mul_le`, `AffLE.integral_div_le`: means of nondecreasing functions are ordered
  (Holley's inequality). Only integrability is assumed, not boundedness.
* `AffiliatedLaw.integral_mul_integral_le`: the FKG inequality.
-/

namespace Krishna.Foundations

open MeasureTheory
open scoped ENNReal

variable {α β : Type*}

/-- The affiliation order on measures on a lattice: the four functions inequality holds with `μ`
attached to the points `x` and `x ⊓ y`, and `ν` to the points `y` and `x ⊔ y`. For measures with
densities `p` and `q` with respect to a product measure it follows from
`p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)`, see `AffLE.withDensity`; for two distributions on the line this
is likelihood ratio dominance. -/
def AffLE [Lattice α] [MeasurableSpace α] (μ ν : Measure α) : Prop :=
  ∀ f₁ f₂ f₃ f₄ : α → ℝ≥0∞, Measurable f₁ → Measurable f₂ → Measurable f₃ → Measurable f₄ →
    (∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) →
    (∫⁻ x, f₁ x ∂μ) * ∫⁻ x, f₂ x ∂ν ≤ (∫⁻ x, f₃ x ∂ν) * ∫⁻ x, f₄ x ∂μ

/-- A measure is affiliated if it satisfies the four functions inequality. This holds for the law
of affiliated random variables in the sense of (D.1), see `affiliatedLaw_withDensity`. -/
def AffiliatedLaw [Lattice α] [MeasurableSpace α] (μ : Measure α) : Prop :=
  AffLE μ μ

/-- The two-point inequality behind the one-dimensional case: `a, b ≤ c` and `a b ≤ c d` give
`a + b ≤ c + d`. -/
theorem fourFunctions_add_le {a b c d : ℝ≥0∞} (hac : a ≤ c) (hbc : b ≤ c)
    (h : a * b ≤ c * d) : a + b ≤ c + d := by
  by_cases hc : c = ∞
  · simp [hc]
  by_cases hd : d = ∞
  · simp [hd]
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hc hac
  have hb : b ≠ ∞ := ne_top_of_le_ne_top hc hbc
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  lift d to NNReal using hd
  norm_cast at *
  rcases eq_or_lt_of_le (zero_le (a := c)) with h0 | h0
  · subst h0
    have ha : a = 0 := le_antisymm hac (zero_le (a := a))
    have hb : b = 0 := le_antisymm hbc (zero_le (a := b))
    simp [ha, hb]
  · have h1 : (a : ℝ) ≤ c := by exact_mod_cast hac
    have h2 : (b : ℝ) ≤ c := by exact_mod_cast hbc
    have h3 : (a : ℝ) * b ≤ c * d := by exact_mod_cast h
    have h4 : (0 : ℝ) < c := by exact_mod_cast h0
    have : (a : ℝ) + b ≤ c + d := by
      by_contra hcon
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    exact_mod_cast this

/-- **Four functions theorem in dimension one**: every measure on a chain is affiliated. -/
theorem affiliatedLaw_of_linearOrder [LinearOrder α] [MeasurableSpace α] (μ : Measure α) :
    AffiliatedLaw μ := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h
  have expand : ∀ f g : α → ℝ≥0∞, Measurable f → Measurable g →
      ∫⁻ x, ∫⁻ y, (f x * g y + f y * g x) ∂μ ∂μ =
        2 * ((∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ) := by
    intro f g hf hg
    have inner : ∀ x, ∫⁻ y, (f x * g y + f y * g x) ∂μ =
        f x * (∫⁻ y, g y ∂μ) + (∫⁻ y, f y ∂μ) * g x := fun x => by
      rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg,
        lintegral_mul_const _ hf]
    simp only [inner]
    rw [lintegral_add_left (hf.mul_const _), lintegral_mul_const _ hf,
      lintegral_const_mul _ hg, two_mul]
  have key : ∫⁻ x, ∫⁻ y, (f₁ x * f₂ y + f₁ y * f₂ x) ∂μ ∂μ ≤
      ∫⁻ x, ∫⁻ y, (f₃ x * f₄ y + f₃ y * f₄ x) ∂μ ∂μ := by
    refine lintegral_mono fun x => lintegral_mono fun y => ?_
    have main : ∀ x y : α, x ≤ y →
        f₁ x * f₂ y + f₁ y * f₂ x ≤ f₃ y * f₄ x + f₃ x * f₄ y := by
      intro x y hxy
      have e1 := h x y
      have e2 := h y x
      rw [sup_eq_right.2 hxy, inf_eq_left.2 hxy] at e1
      rw [sup_eq_left.2 hxy, inf_eq_right.2 hxy] at e2
      refine fourFunctions_add_le e1 e2 ?_
      have e3 := h x x
      have e4 := h y y
      rw [sup_idem, inf_idem] at e3 e4
      calc f₁ x * f₂ y * (f₁ y * f₂ x) = f₁ x * f₂ x * (f₁ y * f₂ y) := by ring
        _ ≤ f₃ x * f₄ x * (f₃ y * f₄ y) := mul_le_mul' e3 e4
        _ = _ := by ring
    rcases le_total x y with hxy | hxy
    · exact (main x y hxy).trans_eq (add_comm _ _)
    · exact (add_comm _ _).trans_le (main y x hxy)
  rw [expand _ _ h₁ h₂, expand _ _ h₃ h₄] at key
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- Two measures on a lattice are ordered if almost every point of the first lies below almost
every point of the second. -/
theorem AffLE.of_forall_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, x ≤ y) : AffLE μ ν := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [← lintegral_mul_const _ h₁, mul_comm (∫⁻ x, f₃ x ∂ν), ← lintegral_mul_const _ h₄]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  rw [← lintegral_const_mul _ h₂, ← lintegral_const_mul _ h₃]
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hxy
  have := hf x y
  rwa [sup_eq_right.2 hxy, inf_eq_left.2 hxy, mul_comm (f₃ y)] at this

/-- The affiliation order is preserved by independent products. -/
theorem AffLE.prod [Lattice α] [MeasurableSpace α] [Lattice β] [MeasurableSpace β]
    {μ ν : Measure α} {μ' ν' : Measure β} [SFinite μ'] [SFinite ν'] (h : AffLE μ ν)
    (h' : AffLE μ' ν') : AffLE (μ.prod μ') (ν.prod ν') := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [lintegral_prod _ h₁.aemeasurable, lintegral_prod _ h₂.aemeasurable,
    lintegral_prod _ h₃.aemeasurable, lintegral_prod _ h₄.aemeasurable]
  refine h _ _ _ _ h₁.lintegral_prod_right' h₂.lintegral_prod_right' h₃.lintegral_prod_right'
    h₄.lintegral_prod_right' fun x x' => ?_
  exact h' _ _ _ _ (h₁.comp measurable_prodMk_left) (h₂.comp measurable_prodMk_left)
    (h₃.comp measurable_prodMk_left) (h₄.comp measurable_prodMk_left)
    fun y y' => hf (x, y) (x', y')

/-- The affiliation order is preserved by measurable maps that preserve joins and meets. In
particular marginals of affiliated laws, and coordinatewise nondecreasing transformations of
affiliated variables, are affiliated. -/
theorem AffLE.map [Lattice α] [MeasurableSpace α] [Lattice β] [MeasurableSpace β]
    {μ ν : Measure α} (h : AffLE μ ν) {φ : α → β} (hφ : Measurable φ)
    (hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) (hinf : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) :
    AffLE (μ.map φ) (ν.map φ) := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [lintegral_map h₁ hφ, lintegral_map h₂ hφ, lintegral_map h₃ hφ, lintegral_map h₄ hφ]
  refine h _ _ _ _ (h₁.comp hφ) (h₂.comp hφ) (h₃.comp hφ) (h₄.comp hφ) fun x y => ?_
  simp only [hsup, hinf]
  exact hf _ _

/-- **Four functions theorem on `ℝⁿ`** (used in Krishna, Appendix D, without statement), for a
product of measures on chains, or on any lattices where the inequality is known. -/
theorem AffLE.pi_fin {n : ℕ} {γ : Fin n → Type*} [∀ i, Lattice (γ i)]
    [∀ i, MeasurableSpace (γ i)] {μ ν : ∀ i, Measure (γ i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, AffLE (μ i) (ν i)) :
    AffLE (Measure.pi μ) (Measure.pi ν) := by
  induction n with
  | zero =>
    refine AffLE.of_forall_le (Filter.Eventually.of_forall fun x =>
      Filter.Eventually.of_forall fun y => ?_)
    exact fun i => i.elim0
  | succ n ih =>
    have h2 := (h 0).prod (ih fun j => h (Fin.succAbove 0 j))
    have e1 := (measurePreserving_piFinSuccAbove μ 0).symm.map_eq
    have e2 := (measurePreserving_piFinSuccAbove ν 0).symm.map_eq
    rw [← e1, ← e2]
    have e3 : ∀ z, (MeasurableEquiv.piFinSuccAbove γ 0).symm z = Fin.insertNth 0 z.1 z.2 :=
      fun _ => rfl
    refine h2.map (MeasurableEquiv.measurable _) (fun x y => ?_) fun x y => ?_
    all_goals
      rw [e3, e3, e3]
      funext i
      revert i
      rw [Fin.forall_iff_succAbove 0]
      refine ⟨?_, fun j => ?_⟩
      · simp only [Pi.sup_apply, Pi.inf_apply, Fin.insertNth_apply_same]
        rfl
      · simp only [Pi.sup_apply, Pi.inf_apply, Fin.insertNth_apply_succAbove]
        rfl

/-- **Four functions theorem on `ℝ^ι`**, for a finite index type. -/
theorem AffLE.pi {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, Lattice (γ i)]
    [∀ i, MeasurableSpace (γ i)] {μ ν : ∀ i, Measure (γ i)} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, AffLE (μ i) (ν i)) :
    AffLE (Measure.pi μ) (Measure.pi ν) := by
  let e := (Fintype.equivFin ι).symm
  have h2 := AffLE.pi_fin (μ := fun i => μ (e i)) (ν := fun i => ν (e i)) fun i => h (e i)
  rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft ν e).map_eq]
  refine h2.map (MeasurableEquiv.measurable _) (fun x y => ?_) fun x y => ?_
  all_goals
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- A product of σ-finite measures on chains is affiliated: independent variables are
affiliated. -/
theorem affiliatedLaw_pi {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, LinearOrder (γ i)]
    [∀ i, MeasurableSpace (γ i)] (μ : ∀ i, Measure (γ i)) [∀ i, SigmaFinite (μ i)] :
    AffiliatedLaw (Measure.pi μ) :=
  AffLE.pi fun i => affiliatedLaw_of_linearOrder (μ i)

/-- **Nondecreasing transformations preserve affiliation** (Krishna, p. 285, consequence of
(D.1)): if `X` has an affiliated law then so has the vector of the `φ i (X i)`, for nondecreasing
`φ i`, which need not be continuous or strictly increasing. -/
theorem AffiliatedLaw.map_monotone {ι : Type*} {μ : Measure (ι → ℝ)} (h : AffiliatedLaw μ)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, Monotone (φ i)) :
    AffiliatedLaw (μ.map fun x i => φ i (x i)) :=
  AffLE.map h (measurable_pi_iff.2 fun i => (hφ i).measurable.comp (measurable_pi_apply i))
    (fun x y => funext fun i => (hφ i).map_sup (x i) (y i))
    fun x y => funext fun i => (hφ i).map_inf (x i) (y i)

/-- Lebesgue measure on `ℝ^ι` is affiliated. -/
theorem affiliatedLaw_volume_pi (ι : Type*) [Fintype ι] :
    AffiliatedLaw (volume : Measure (ι → ℝ)) :=
  affiliatedLaw_pi fun _ => volume

/-- The product of two affiliated laws is affiliated. -/
theorem AffiliatedLaw.prod [Lattice α] [MeasurableSpace α] [Lattice β] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] (h : AffiliatedLaw μ) (h' : AffiliatedLaw ν) :
    AffiliatedLaw (μ.prod ν) :=
  AffLE.prod h h'

/-- Lebesgue measure on the plane is affiliated. -/
theorem affiliatedLaw_volume_prod : AffiliatedLaw (volume : Measure (ℝ × ℝ)) :=
  (affiliatedLaw_of_linearOrder volume).prod (affiliatedLaw_of_linearOrder volume)

/-- Densities that satisfy the two-function form of (D.1) order the measures. -/
theorem AffLE.withDensity [Lattice α] [MeasurableSpace α] {μ ν : Measure α} (h : AffLE μ ν)
    {p q : α → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (hpq : ∀ x y, p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)) :
    AffLE (μ.withDensity p) (ν.withDensity q) := by
  intro f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hp h₁,
    lintegral_withDensity_eq_lintegral_mul _ hq h₂,
    lintegral_withDensity_eq_lintegral_mul _ hq h₃,
    lintegral_withDensity_eq_lintegral_mul _ hp h₄]
  refine h _ _ _ _ (hp.mul h₁) (hq.mul h₂) (hq.mul h₃) (hp.mul h₄) fun x y => ?_
  simp only [Pi.mul_apply]
  calc p x * f₁ x * (q y * f₂ y) = p x * q y * (f₁ x * f₂ y) := by ring
    _ ≤ q (x ⊔ y) * p (x ⊓ y) * (f₃ (x ⊔ y) * f₄ (x ⊓ y)) := mul_le_mul' (hpq x y) (hf x y)
    _ = _ := by ring

/-- Real densities `p`, `q ≥ 0` with `p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)` order the measures. -/
theorem AffLE.withDensity_ofReal [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hpq : ∀ x y, p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)) :
    AffLE (μ.withDensity fun x => ENNReal.ofReal (p x))
      (ν.withDensity fun x => ENNReal.ofReal (q x)) := by
  refine h.withDensity hp.ennreal_ofReal hq.ennreal_ofReal fun x y => ?_
  rw [← ENNReal.ofReal_mul (hp0 _), ← ENNReal.ofReal_mul (hq0 _)]
  exact ENNReal.ofReal_le_ofReal (hpq x y)

/-- **Affiliated variables have an affiliated law**: if the density `f` with respect to an
affiliated reference measure, such as Lebesgue measure on `ℝⁿ`, satisfies (D.1), then the law
satisfies the four functions inequality. -/
theorem affiliatedLaw_withDensity [Lattice α] [MeasurableSpace α] {μ : Measure α}
    (h : AffiliatedLaw μ) {f : α → ℝ} (hf : Affiliated f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) : AffiliatedLaw (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
  AffLE.withDensity_ofReal h hfm hfm hf0 hf0 hf

/-- The strong set order: the join of a point of `S` and a point of `T` is in `T`, and their meet
is in `S`. Intervals whose endpoints are ordered satisfy it. -/
def StrongSetLE [Lattice α] (S T : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, x ⊔ y ∈ T ∧ x ⊓ y ∈ S

/-- A set is below itself in the strong set order iff it is a sublattice. -/
theorem strongSetLE_self_iff [Lattice α] {S : Set α} : StrongSetLE S S ↔ IsSublattice S :=
  ⟨fun h => ⟨fun _ hx _ hy => (h _ hx _ hy).1, fun _ hx _ hy => (h _ hx _ hy).2⟩,
    fun h _ hx _ hy => ⟨h.supClosed hx hy, h.infClosed hx hy⟩⟩

/-- Closed boxes increase in the strong set order with both endpoints. -/
theorem strongSetLE_Icc [Lattice α] {a b a' b' : α} (ha : a ≤ a') (hb : b ≤ b') :
    StrongSetLE (Set.Icc a b) (Set.Icc a' b') := fun _ hx _ hy =>
  ⟨⟨le_sup_of_le_right hy.1, sup_le (hx.2.trans hb) hy.2⟩,
    ⟨le_inf hx.1 (ha.trans hy.1), inf_le_of_left_le hx.2⟩⟩

/-- Lower sets `{y | y ≤ b}` increase in the strong set order with `b`. -/
theorem strongSetLE_Iic [Lattice α] {b b' : α} (hb : b ≤ b') :
    StrongSetLE (Set.Iic b) (Set.Iic b') := fun _ hx _ hy =>
  ⟨sup_le (hx.trans hb) hy, inf_le_of_left_le hx⟩

/-- Upper sets `{y | a ≤ y}` increase in the strong set order with `a`. -/
theorem strongSetLE_Ici [Lattice α] {a a' : α} (ha : a ≤ a') :
    StrongSetLE (Set.Ici a) (Set.Ici a') := fun _ hx _ hy =>
  ⟨le_sup_of_le_right hy, le_inf hx (ha.trans hy)⟩

/-- Any set `{y | y ≤ b}` is below the whole space: dropping an upper bound raises the set. -/
theorem strongSetLE_Iic_univ [Lattice α] (b : α) : StrongSetLE (Set.Iic b) Set.univ :=
  fun _ hx _ _ => ⟨trivial, inf_le_of_left_le hx⟩

/-- The whole space is below any set `{y | a ≤ y}`. -/
theorem strongSetLE_univ_Ici [Lattice α] (a : α) : StrongSetLE Set.univ (Set.Ici a) :=
  fun _ _ _ hy => ⟨le_sup_of_le_right hy, trivial⟩

/-- On a chain, `{y | y < b}` increases in the strong set order with `b`. -/
theorem strongSetLE_Iio [LinearOrder α] {b b' : α} (hb : b ≤ b') :
    StrongSetLE (Set.Iio b) (Set.Iio b') := fun _ hx _ hy =>
  ⟨max_lt (lt_of_lt_of_le hx hb) hy, inf_lt_of_left_lt hx⟩

/-- On a chain, `{y | y < b}` is below the whole space. -/
theorem strongSetLE_Iio_univ [LinearOrder α] (b : α) : StrongSetLE (Set.Iio b) Set.univ :=
  fun _ hx _ _ => ⟨trivial, inf_lt_of_left_lt hx⟩

/-- On a chain, `{y | a < y}` increases in the strong set order with `a`. -/
theorem strongSetLE_Ioi [LinearOrder α] {a a' : α} (ha : a ≤ a') :
    StrongSetLE (Set.Ioi a) (Set.Ioi a') := fun _ hx _ hy =>
  ⟨lt_sup_of_lt_right hy, lt_min hx (ha.trans_lt hy)⟩

/-- Products of ordered sets are ordered: boxes with sides of any kind, some of them closed, some
open, some unbounded. -/
theorem StrongSetLE.pi {ι : Type*} {γ : ι → Type*} [∀ i, Lattice (γ i)] {S T : ∀ i, Set (γ i)}
    (h : ∀ i, StrongSetLE (S i) (T i)) : StrongSetLE (Set.univ.pi S) (Set.univ.pi T) :=
  fun _ hx _ hy => ⟨fun i _ => (h i _ (hx i trivial) _ (hy i trivial)).1,
    fun i _ => (h i _ (hx i trivial) _ (hy i trivial)).2⟩

/-- Products of two ordered sets are ordered. -/
theorem StrongSetLE.prod [Lattice α] [Lattice β] {S T : Set α} {S' T' : Set β}
    (h : StrongSetLE S T) (h' : StrongSetLE S' T') : StrongSetLE (S ×ˢ S') (T ×ˢ T') :=
  fun _ hx _ hy => ⟨⟨(h _ hx.1 _ hy.1).1, (h' _ hx.2 _ hy.2).1⟩,
    ⟨(h _ hx.1 _ hy.1).2, (h' _ hx.2 _ hy.2).2⟩⟩

/-- Conditioning on sets that are ordered in the strong set order preserves the affiliation
order. -/
theorem AffLE.restrict [Lattice α] [MeasurableSpace α] {μ ν : Measure α} (h : AffLE μ ν)
    {S T : Set α} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : StrongSetLE S T) :
    AffLE (μ.restrict S) (ν.restrict T) := by
  have e : ∀ (ρ : Measure α) (U : Set α), MeasurableSet U →
      ρ.restrict U = ρ.withDensity (U.indicator 1) := fun ρ U hU =>
    (withDensity_indicator_one hU).symm
  rw [e μ S hS, e ν T hT]
  refine h.withDensity (measurable_one.indicator hS) (measurable_one.indicator hT) fun x y => ?_
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ T
    · simp [hx, hy, (hST x hx y hy).1, (hST x hx y hy).2]
    · simp [hy]
  · simp [hx]

/-! ### Means of nondecreasing functions -/

/-- Holley's inequality for nonnegative functions: `φ` under the lower measure `μ`, carried by `S`,
and `ψ` under the higher measure `ν`, carried by `T`, with `φ x ≤ ψ (x ⊔ y)`. -/
theorem AffLE.lintegral_mul_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {S T : Set α} (hST : StrongSetLE S T) (hSm : MeasurableSet S)
    (hTm : MeasurableSet T) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) {φ ψ : α → ℝ≥0∞}
    (hφψ : ∀ x ∈ S, ∀ y ∈ T, φ x ≤ ψ (x ⊔ y)) (hφ : Measurable φ) (hψ : Measurable ψ) :
    (∫⁻ x, φ x ∂μ) * ν Set.univ ≤ (∫⁻ x, ψ x ∂ν) * μ Set.univ := by
  have e1 : ∀ (ρ : Measure α) (U : Set α) (g : α → ℝ≥0∞), (∀ᵐ x ∂ρ, x ∈ U) →
      ∫⁻ x, U.indicator g x ∂ρ = ∫⁻ x, g x ∂ρ :=
    fun ρ U g hρ => lintegral_congr_ae (hρ.mono fun x hx => Set.indicator_of_mem hx _)
  have := h (S.indicator φ) (T.indicator 1) (T.indicator ψ) (S.indicator 1)
    (hφ.indicator hSm) (measurable_one.indicator hTm) (hψ.indicator hTm)
    (measurable_one.indicator hSm) fun x y => by
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ T
        · simpa [hx, hy, (hST x hx y hy).1, (hST x hx y hy).2] using hφψ x hx y hy
        · simp [hy]
      · simp [hx]
  rw [e1 μ S _ hμ, e1 ν T _ hν, e1 ν T _ hν, e1 μ S _ hμ] at this
  simpa using this

/-- Truncation from below does not increase the absolute value. -/
theorem affiliation_abs_max_le (t : ℝ) (n : ℕ) : ‖max t (-n)‖ ≤ |t| := by
  rw [Real.norm_eq_abs, abs_le]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨(neg_abs_le _).trans (le_max_left _ _),
    max_le (le_abs_self _) (by linarith [abs_nonneg t])⟩

/-- Truncations from below converge. -/
theorem affiliation_tendsto_max (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => max t (-n)) Filter.atTop (nhds t) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-t)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact (max_eq_left (by linarith)).symm

/-- **Ordered means of two functions** (Holley's inequality), without division: `γ` is averaged
under the lower measure, carried by `S`, and `δ` under the higher one, carried by `T`. Both need
only be integrable. -/
theorem AffLE.integral_mul_le_of_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S T : Set α}
    (hST : StrongSetLE S T) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) {γ δ : α → ℝ}
    (hγδ : ∀ x ∈ S, ∀ y ∈ T, γ x ≤ δ (x ⊔ y)) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγμ : Integrable γ μ) (hδν : Integrable δ ν) :
    (∫ x, γ x ∂μ) * ν.real Set.univ ≤ (∫ x, δ x ∂ν) * μ.real Set.univ := by
  -- bounded below: shift to nonnegative functions
  have hi : ∀ (n : ℕ) (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Integrable g ρ →
      Integrable (fun x => max (g x) (-n)) ρ :=
    fun n ρ g _ hρ => hρ.sup (integrable_const _)
  have bdd : ∀ n : ℕ, (∫ x, max (γ x) (-n) ∂μ) * ν.real Set.univ ≤
      (∫ x, max (δ x) (-n) ∂ν) * μ.real Set.univ := by
    intro n
    have hm : ∀ g : α → ℝ, Measurable g → Measurable fun x => max (g x) (-n) + n :=
      fun g hg => (hg.max measurable_const).add_const _
    have e : ∀ (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Measurable g →
        Integrable g ρ → (∫⁻ x, ENNReal.ofReal (max (g x) (-n) + n) ∂ρ).toReal =
          (∫ x, max (g x) (-n) ∂ρ) + n * ρ.real Set.univ := by
      intro ρ g _ hg hρ
      rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => ?_)
        (hm g hg).aestronglyMeasurable, integral_add (hi n ρ g hρ) (integrable_const _),
        integral_const, smul_eq_mul, mul_comm (n : ℝ)]
      simp only [Pi.zero_apply]
      linarith [le_max_right (g x) (-(n : ℝ))]
    have fin : ∀ (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Integrable g ρ →
        ∫⁻ x, ENNReal.ofReal (max (g x) (-n) + n) ∂ρ ≠ ∞ := fun ρ g _ hρ =>
      ((hi n ρ g hρ).add (integrable_const _)).lintegral_lt_top.ne
    have := h.lintegral_mul_le hST hSm hTm hμ hν
      (φ := fun x => ENNReal.ofReal (max (γ x) (-n) + n))
      (ψ := fun x => ENNReal.ofReal (max (δ x) (-n) + n))
      (fun x hx y hy => ENNReal.ofReal_le_ofReal
        (by linarith [max_le_max_right (-(n : ℝ)) (hγδ x hx y hy)]))
      (hm γ hγm).ennreal_ofReal (hm δ hδm).ennreal_ofReal
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (fin ν δ hδν) (measure_ne_top _ _)) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, e μ γ hγm hγμ, e ν δ hδm hδν] at this
    simp only [measureReal_def] at this ⊢
    nlinarith
  have lim : ∀ (ρ : Measure α) (g : α → ℝ), [IsFiniteMeasure ρ] → Measurable g →
      Integrable g ρ → Filter.Tendsto (fun n : ℕ => ∫ x, max (g x) (-n) ∂ρ) Filter.atTop
        (nhds (∫ x, g x ∂ρ)) := by
    intro ρ g _ hg hρ
    exact tendsto_integral_of_dominated_convergence (fun x => |g x|)
      (fun n => (hg.max measurable_const).aestronglyMeasurable) hρ.abs
      (fun n => Filter.Eventually.of_forall fun x => affiliation_abs_max_le _ _)
      (Filter.Eventually.of_forall fun x => affiliation_tendsto_max _)
  exact le_of_tendsto_of_tendsto' ((lim μ γ hγm hγμ).mul_const _)
    ((lim ν δ hδm hδν).mul_const _) bdd

/-- Ordered means of two functions, as averages over measures that are not zero. -/
theorem AffLE.integral_div_le_of_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S T : Set α}
    (hST : StrongSetLE S T) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ T) {γ δ : α → ℝ}
    (hγδ : ∀ x ∈ S, ∀ y ∈ T, γ x ≤ δ (x ⊔ y)) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγμ : Integrable γ μ) (hδν : Integrable δ ν) (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) :
    (∫ x, γ x ∂μ) / μ.real Set.univ ≤ (∫ x, δ x ∂ν) / ν.real Set.univ := by
  have pos : ∀ ρ : Measure α, [IsFiniteMeasure ρ] → ρ ≠ 0 → 0 < ρ.real Set.univ := fun ρ _ hρ =>
    ENNReal.toReal_pos (by simpa using hρ) (measure_ne_top _ _)
  rw [div_le_div_iff₀ (pos μ hμ0) (pos ν hν0)]
  exact h.integral_mul_le_of_le hST hSm hTm hμ hν hγδ hγm hδm hγμ hδν

/-- **Means of nondecreasing functions are ordered** (Holley's inequality), in the form without
division: `γ` need only be integrable, and nondecreasing on a sublattice `S` that carries both
measures, such as a product of intervals. -/
theorem AffLE.integral_mul_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) {γ : α → ℝ}
    (hγ : MonotoneOn γ S) (hγm : Measurable γ) (hγμ : Integrable γ μ) (hγν : Integrable γ ν) :
    (∫ x, γ x ∂μ) * ν.real Set.univ ≤ (∫ x, γ x ∂ν) * μ.real Set.univ :=
  h.integral_mul_le_of_le (strongSetLE_self_iff.2 hS) hSm hSm hμ hν
    (fun _ hx _ hy => hγ hx (hS.supClosed hx hy) le_sup_left) hγm hγm hγμ hγν

/-- **Conditional means are ordered**: the version with averages, for measures that are not
zero. -/
theorem AffLE.integral_div_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) {γ : α → ℝ}
    (hγ : MonotoneOn γ S) (hγm : Measurable γ) (hγμ : Integrable γ μ) (hγν : Integrable γ ν)
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) :
    (∫ x, γ x ∂μ) / μ.real Set.univ ≤ (∫ x, γ x ∂ν) / ν.real Set.univ :=
  h.integral_div_le_of_le (strongSetLE_self_iff.2 hS) hSm hSm hμ hν
    (fun _ hx _ hy => hγ hx (hS.supClosed hx hy) le_sup_left) hγm hγm hγμ hγν hμ0 hν0

/-- Nonincreasing functions: the means are ordered the other way. -/
theorem AffLE.integral_div_le_of_antitone [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : AffLE μ ν) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) {γ : α → ℝ}
    (hγ : AntitoneOn γ S) (hγm : Measurable γ) (hγμ : Integrable γ μ) (hγν : Integrable γ ν)
    (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) :
    (∫ x, γ x ∂ν) / ν.real Set.univ ≤ (∫ x, γ x ∂μ) / μ.real Set.univ := by
  have := h.integral_div_le hS hSm hμ hν (γ := fun x => -γ x) hγ.neg hγm.neg hγμ.neg hγν.neg
    hμ0 hν0
  rw [integral_neg, integral_neg, neg_div, neg_div] at this
  linarith

/-- **FKG inequality** (Krishna, notes on Appendix D, p. 288), without normalisation: two
nondecreasing functions of affiliated variables are nonnegatively correlated. -/
theorem AffiliatedLaw.integral_mul_integral_le [Lattice α] [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (h : AffiliatedLaw μ) {S : Set α} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hμ : ∀ᵐ x ∂μ, x ∈ S) {γ δ : α → ℝ} (hγ : MonotoneOn γ S)
    (hδ : MonotoneOn δ S) (hγm : Measurable γ) (hδm : Measurable δ) (hγi : Integrable γ μ)
    (hδi : Integrable δ μ) (hγδ : Integrable (fun x => γ x * δ x) μ) :
    (∫ x, γ x ∂μ) * ∫ x, δ x ∂μ ≤ (∫ x, γ x * δ x ∂μ) * μ.real Set.univ := by
  -- a nonnegative weight `δ` gives a larger measure in the affiliation order
  have nonneg : ∀ d : α → ℝ, MonotoneOn d S → Measurable d → (∀ x, 0 ≤ d x) → Integrable d μ →
      Integrable (fun x => γ x * d x) μ →
      (∫ x, γ x ∂μ) * ∫ x, d x ∂μ ≤ (∫ x, γ x * d x ∂μ) * μ.real Set.univ := by
    intro d hd hdm hd0 hdi hγd
    have hS1 : μ.restrict S = μ := Measure.restrict_eq_self_of_ae_mem hμ
    have h1 : AffLE μ (μ.withDensity fun x => ENNReal.ofReal (S.indicator d x)) := by
      have h2 := (AffLE.restrict h hSm hSm (strongSetLE_self_iff.2 hS)).withDensity
        (p := S.indicator 1) (q := fun x => ENNReal.ofReal (S.indicator d x))
        (measurable_one.indicator hSm) (hdm.indicator hSm).ennreal_ofReal fun x y => by
          by_cases hx : x ∈ S
          · by_cases hy : y ∈ S
            · simpa [hx, hy, hS.supClosed hx hy, hS.infClosed hx hy] using
                ENNReal.ofReal_le_ofReal (hd hy (hS.supClosed hx hy) le_sup_right)
            · simp [hy]
          · simp [hx]
      rwa [withDensity_indicator_one hSm, hS1, hS1] at h2
    have e0 : (fun x => ENNReal.ofReal (S.indicator d x)) =ᵐ[μ] fun x => ENNReal.ofReal (d x) :=
      hμ.mono fun x hx => by simp [hx]
    rw [withDensity_congr_ae e0] at h1
    have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (d x)) :=
      isFiniteMeasure_withDensity_ofReal hdi.2
    have e1 : ∀ g : α → ℝ, ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (d x)) =
        ∫ x, g x * d x ∂μ := by
      intro g
      rw [integral_withDensity_eq_integral_toReal_smul hdm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hd0 x), mul_comm]
    have e2 : Integrable γ (μ.withDensity fun x => ENNReal.ofReal (d x)) := by
      rw [integrable_withDensity_iff_integrable_smul' hdm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hγd.congr (Filter.Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hd0 x), mul_comm]
    have := h1.integral_mul_le hS hSm hμ
      ((withDensity_absolutelyContinuous μ _).ae_le hμ) hγ hγm hγi e2
    have e3 := e1 fun _ => 1
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at e3
    rwa [e1, e3] at this
  have trunc : ∀ n : ℕ, (∫ x, γ x ∂μ) * ∫ x, max (δ x) (-n) ∂μ ≤
      (∫ x, γ x * max (δ x) (-n) ∂μ) * μ.real Set.univ := by
    intro n
    have i1 : Integrable (fun x => max (δ x) (-n)) μ := hδi.sup (integrable_const _)
    have i2 : Integrable (fun x => γ x * max (δ x) (-n)) μ := by
      refine (hγδ.abs.add (hγi.abs.mul_const (n : ℝ))).mono'
        (hγm.mul (hδm.max measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (δ x), le_max_left (δ x) (-(n : ℝ))],
        max_le (by linarith [le_abs_self (δ x)]) (by linarith [abs_nonneg (δ x)])⟩
    have := nonneg (fun x => max (δ x) (-n) + n)
      (fun x hx y hy hxy => by linarith [max_le_max_right (-(n : ℝ)) (hδ hx hy hxy)])
      ((hδm.max measurable_const).add_const _)
      (fun x => by linarith [le_max_right (δ x) (-(n : ℝ))]) (i1.add (integrable_const _))
      ((i2.add (hγi.mul_const (n : ℝ))).congr
        (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring))
    have e1 : ∫ x, (max (δ x) (-n) + n) ∂μ = (∫ x, max (δ x) (-n) ∂μ) + n * μ.real Set.univ := by
      rw [integral_add i1 (integrable_const _), integral_const, smul_eq_mul, mul_comm (n : ℝ)]
    have e2 : ∫ x, γ x * (max (δ x) (-n) + n) ∂μ =
        (∫ x, γ x * max (δ x) (-n) ∂μ) + (∫ x, γ x ∂μ) * n := by
      rw [← integral_mul_const, ← integral_add i2 (hγi.mul_const _)]
      simp only [mul_add]
    rw [e1, e2] at this
    nlinarith
  have l1 : Filter.Tendsto (fun n : ℕ => ∫ x, max (δ x) (-n) ∂μ) Filter.atTop
      (nhds (∫ x, δ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |δ x|)
      (fun n => (hδm.max measurable_const).aestronglyMeasurable) hδi.abs
      (fun n => Filter.Eventually.of_forall fun x => affiliation_abs_max_le _ _)
      (Filter.Eventually.of_forall fun x => affiliation_tendsto_max _)
  have l2 : Filter.Tendsto (fun n : ℕ => ∫ x, γ x * max (δ x) (-n) ∂μ) Filter.atTop
      (nhds (∫ x, γ x * δ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |γ x * δ x|)
      (fun n => (hγm.mul (hδm.max measurable_const)).aestronglyMeasurable) hγδ.abs
      (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => (affiliation_tendsto_max _).const_mul _)
    rw [norm_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (affiliation_abs_max_le _ _) (abs_nonneg _)
  exact le_of_tendsto_of_tendsto' (l1.const_mul _) (l2.mul_const _) trunc

/-- Conditional means given sets, for an affiliated law `μ`: if `S` is below `T` in the strong set
order, for instance if `S` and `T` are boxes with ordered endpoints, and both have positive
probability, then `E[γ(X) | X ∈ S] ≤ E[γ(X) | X ∈ T]`. -/
theorem AffiliatedLaw.integral_cond_le [Lattice α] [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (h : AffiliatedLaw μ) {S T : Set α} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : StrongSetLE S T) (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) {γ : α → ℝ}
    (hγ : Monotone γ) (hγm : Measurable γ) (hγS : IntegrableOn γ S μ) (hγT : IntegrableOn γ T μ) :
    ∫ x, γ x ∂(ProbabilityTheory.cond μ S) ≤ ∫ x, γ x ∂(ProbabilityTheory.cond μ T) := by
  have := (AffLE.restrict h hS hT hST).integral_div_le (S := Set.univ)
    ⟨supClosed_univ, infClosed_univ⟩ MeasurableSet.univ (by simp) (by simp) (hγ.monotoneOn _) hγm
    hγS hγT (by simpa using hμS) (by simpa using hμT)
  simpa [ProbabilityTheory.cond, integral_smul_measure, div_eq_inv_mul, measureReal_def] using this

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Marginals of affiliated densities

Krishna, *Auction Theory*, Appendix D, pp. 285-287. The book uses throughout that a subset of
affiliated variables is affiliated. Here:

* `integral_mul_integral_le_of_four`: the four functions theorem for real functions.
* `Affiliated.integral_right`: integrating out some variables leaves an affiliated density;
  `AffiliatedOn.integral_right` allows slices that are not integrable outside a set.
* `Affiliated.integral_Iic_right`: the density of `X` times the conditional distribution function
  of the vector `Y`, `(x, b) ↦ ∫_{y ≤ b} f (x, y) dy`, is affiliated in `(x, b)`.
* `Affiliated.marginal_pi`: the marginal density of the coordinates in a set `p` of a density on
  `ℝ^ι`.
* `map_fst_withDensity_prod`: the integral is the density of the marginal law.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {α β : Type*}

/-- **Four functions theorem for real functions**: only the two dominating functions need be
integrable. -/
theorem integral_mul_integral_le_of_four [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) (n₁ : ∀ x, 0 ≤ f₁ x) (n₂ : ∀ x, 0 ≤ f₂ x)
    (n₃ : ∀ x, 0 ≤ f₃ x) (n₄ : ∀ x, 0 ≤ f₄ x) (i₃ : Integrable f₃ ν) (i₄ : Integrable f₄ μ)
    (hf : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫ x, f₁ x ∂μ) * ∫ x, f₂ x ∂ν ≤ (∫ x, f₃ x ∂ν) * ∫ x, f₄ x ∂μ := by
  have := h _ _ _ _ h₁.ennreal_ofReal h₂.ennreal_ofReal h₃.ennreal_ofReal h₄.ennreal_ofReal
    fun x y => by
      rw [← ENNReal.ofReal_mul (n₁ _), ← ENNReal.ofReal_mul (n₃ _)]
      exact ENNReal.ofReal_le_ofReal (hf x y)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top i₃.lintegral_lt_top.ne
    i₄.lintegral_lt_top.ne) this
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  rwa [integral_eq_lintegral_of_nonneg_ae (.of_forall n₁) h₁.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall n₂) h₂.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall n₃) h₃.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall n₄) h₄.aestronglyMeasurable]

/-- **Marginals of affiliated densities are affiliated**, on a sublattice `D` of points where the
marginal density is finite. -/
theorem AffiliatedOn.integral_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ} {D : Set α}
    (hD : IsSublattice D) (hf : AffiliatedOn (D ×ˢ Set.univ) f) (hfm : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) (hi : ∀ x ∈ D, Integrable (fun y => f (x, y)) ν) :
    AffiliatedOn D fun x => ∫ y, f (x, y) ∂ν := by
  intro x hx x' hx'
  have m : ∀ x, Measurable fun y => f (x, y) := fun x => hfm.comp measurable_prodMk_left
  exact integral_mul_integral_le_of_four hν (m _) (m _) (m _) (m _) (fun _ => hf0 _)
    (fun _ => hf0 _) (fun _ => hf0 _) (fun _ => hf0 _) (hi _ (hD.supClosed hx hx'))
    (hi _ (hD.infClosed hx hx')) fun y y' => hf (x, y) ⟨hx, trivial⟩ (x', y') ⟨hx', trivial⟩

/-- **Marginals of affiliated densities are affiliated** (used in Krishna, Appendix D, and
throughout Chapter 6). The variables that are integrated out live in any space `β` whose reference
measure is affiliated: `ℝ`, `ι → ℝ` with Lebesgue measure, or products of these. -/
theorem Affiliated.integral_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hi : ∀ x, Integrable (fun y => f (x, y)) ν) : Affiliated fun x => ∫ y, f (x, y) ∂ν :=
  affiliatedOn_univ.1 (AffiliatedOn.integral_right hν ⟨supClosed_univ, infClosed_univ⟩
    (hf.affiliatedOn _) hfm hf0 fun x _ => hi x)

/-- Integrating out the first variable. -/
theorem Affiliated.integral_left [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {μ : Measure α} (hμ : AffiliatedLaw μ) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hi : ∀ y, Integrable (fun x => f (x, y)) μ) : Affiliated fun y => ∫ x, f (x, y) ∂μ :=
  Affiliated.integral_right hμ (f := fun p : β × α => f p.swap)
    (hf.comp (φ := Prod.swap) (fun _ _ => rfl) fun _ _ => rfl) (hfm.comp measurable_swap)
    (fun _ => hf0 _) hi

/-- Two families of densities `f (x, ·)`, integrated over a sublattice `S`: affiliation of
`x ↦ ∫_S f (x, y) dy`, the density of `X` on the event that the other variables are in `S`. -/
theorem Affiliated.setIntegral_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {S : Set β}
    (hS : IsSublattice S) (hSm : MeasurableSet S)
    (hi : ∀ x, IntegrableOn (fun y => f (x, y)) S ν) :
    Affiliated fun x => ∫ y in S, f (x, y) ∂ν :=
  hf.integral_right (AffLE.restrict hν hSm hSm (strongSetLE_self_iff.2 hS)) hfm hf0 hi

/-- **The conditional distribution function and affiliation**: `(x, b) ↦ ∫_{y ≤ b} f (x, y) dy`
is affiliated in `(x, b)` jointly, where `b` may be a vector of bounds. -/
theorem Affiliated.integral_Iic_right [Lattice α] [MeasurableSpace α] [Lattice β]
    [MeasurableSpace β] {ν : Measure β} (hν : AffiliatedLaw ν) {f : α × β → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hIic : ∀ b : β, MeasurableSet (Set.Iic b))
    (hi : ∀ x, Integrable (fun y => f (x, y)) ν) :
    Affiliated fun p : α × β => ∫ y in Set.Iic p.2, f (p.1, y) ∂ν := by
  rintro ⟨x, b⟩ ⟨x', b'⟩
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
  simp only [← integral_indicator (hIic _)]
  have m : ∀ x b, Measurable ((Set.Iic b).indicator fun y => f (x, y)) := fun x b =>
    (hfm.comp measurable_prodMk_left).indicator (hIic b)
  have n : ∀ x b y, 0 ≤ (Set.Iic b).indicator (fun y => f (x, y)) y := fun x b =>
    Set.indicator_nonneg fun _ _ => hf0 _
  refine integral_mul_integral_le_of_four hν (m _ _) (m _ _) (m _ _) (m _ _) (n _ _) (n _ _)
    (n _ _) (n _ _) ((hi _).indicator (hIic _)) ((hi _).indicator (hIic _)) fun y y' => ?_
  by_cases hy : y ≤ b
  · by_cases hy' : y' ≤ b'
    · rw [Set.indicator_of_mem (show y ∈ Set.Iic b from hy),
        Set.indicator_of_mem (show y' ∈ Set.Iic b' from hy'),
        Set.indicator_of_mem (show y ⊔ y' ∈ Set.Iic (b ⊔ b') from sup_le_sup hy hy'),
        Set.indicator_of_mem (show y ⊓ y' ∈ Set.Iic (b ⊓ b') from inf_le_inf hy hy')]
      exact hf (x, y) (x', y')
    · rw [Set.indicator_of_notMem (show y' ∉ Set.Iic b' from hy'), mul_zero]
      exact mul_nonneg (n _ _ _) (n _ _ _)
  · rw [Set.indicator_of_notMem (show y ∉ Set.Iic b from hy), zero_mul]
    exact mul_nonneg (n _ _ _) (n _ _ _)

/-- The point of `ℝ^ι` with coordinates `z` in `p` and `y` outside `p`. -/
def glueCoords {ι : Type*} (p : ι → Prop) [DecidablePred p] (q : ({i // p i} → ℝ) ×
    ({i // ¬p i} → ℝ)) (i : ι) : ℝ :=
  if h : p i then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩

/-- Gluing coordinates is measurable. -/
theorem measurable_glueCoords {ι : Type*} (p : ι → Prop) [DecidablePred p] :
    Measurable (glueCoords p) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : p i
  · simp only [glueCoords, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [glueCoords, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd

/-- An affiliated density on `ℝ^ι` is affiliated as a function of the two groups of coordinates
in `p` and outside `p`. -/
theorem Affiliated.glue {ι : Type*} (p : ι → Prop) [DecidablePred p] {f : (ι → ℝ) → ℝ}
    (hf : Affiliated f) : Affiliated fun q => f (glueCoords p q) := by
  refine hf.comp (φ := glueCoords p) (fun x y => ?_) fun x y => ?_
  all_goals
    ext i
    by_cases h : p i <;> simp [glueCoords, h]

/-- **A subset of affiliated variables is affiliated**, for a density on `ℝ^ι`: the marginal
density of the coordinates in `p`. -/
theorem Affiliated.marginal_pi {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {f : (ι → ℝ) → ℝ} (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : ∀ z, Integrable fun y : {i // ¬p i} → ℝ => f (glueCoords p (z, y))) :
    Affiliated fun z : {i // p i} → ℝ =>
      ∫ y : {i // ¬p i} → ℝ, f (glueCoords p (z, y)) :=
  (hf.glue p).integral_right (affiliatedLaw_volume_pi _) (hfm.comp (measurable_glueCoords p))
    (fun _ => hf0 _) hi

/-- The marginal law of a law with a density has the integrated density. -/
theorem map_fst_withDensity_prod [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ENNReal} (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst = μ.withDensity fun x => ∫⁻ y, f (x, y) ∂ν := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    lintegral_prod _ (hf.indicator (measurable_fst hs)).aemeasurable]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

/-- The marginal law of an affiliated density `f` has the density `x ↦ ∫ f (x, y) dy`, when all
slices are integrable. -/
theorem map_fst_withDensity_ofReal [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {f : α × β → ℝ} (hfm : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) (hi : ∀ x, Integrable (fun y => f (x, y)) ν) :
    ((μ.prod ν).withDensity fun p => ENNReal.ofReal (f p)).map Prod.fst =
      μ.withDensity fun x => ENNReal.ofReal (∫ y, f (x, y) ∂ν) := by
  rw [map_fst_withDensity_prod hfm.ennreal_ofReal]
  congr 1
  funext x
  rw [ofReal_integral_eq_lintegral_ofReal (hi x) (.of_forall fun _ => hf0 _)]

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Affiliation of a signal and the order statistics of the others

Krishna, *Auction Theory*, Appendix D, p. 286 (and Chapter 6, p. 88). With `n = m + 1` variables
`X₁, ..., Xₙ`, indexed from `0`, let `Y₁ ≥ ... ≥ Yₘ` be the others in decreasing order.

* `orderStatDensity f`: the function `m! f (x, y₁, ..., yₘ)` for `y₁ ≥ ... ≥ yₘ`, and `0` otherwise.
* `affiliated_orderStatDensity`: it is affiliated when `f` is.
* `map_orderStat_withDensity`: for symmetric `f` it is the joint density of `X₁, Y₁, ..., Yₘ`,
  for any function `s` that lists the coordinates in decreasing order (`IsDecreasingSort s`).
* `firstOrderStatDensity`: the joint density of `X₁` and `Y₁`, which is affiliated.
-/

namespace Krishna.Foundations

open MeasureTheory
open scoped ENNReal

/-- The function `s` lists the coordinates of each vector in decreasing order. -/
def IsDecreasingSort {m : ℕ} (s : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  ∀ y, Antitone (s y) ∧ ∃ σ : Equiv.Perm (Fin m), s y = y ∘ σ

/-- The coordinates of `y` in decreasing order: the order statistics `y₁ ≥ y₂ ≥ ... ≥ yₘ`. -/
noncomputable def decreasingSort {m : ℕ} (y : Fin m → ℝ) : Fin m → ℝ :=
  y ∘ Tuple.sort fun i => -y i

/-- `decreasingSort` lists the coordinates in decreasing order. -/
theorem isDecreasingSort_decreasingSort (m : ℕ) : IsDecreasingSort (decreasingSort (m := m)) := by
  refine fun y => ⟨fun i j hij => ?_, _, rfl⟩
  have := Tuple.monotone_sort (fun i => -y i) hij
  simpa [decreasingSort] using this

/-- Two decreasing rearrangements of a vector are equal. -/
theorem antitone_rearrangement_unique {m : ℕ} {y : Fin m → ℝ} {σ τ : Equiv.Perm (Fin m)}
    (hσ : Antitone (y ∘ σ)) (hτ : Antitone (y ∘ τ)) : y ∘ σ = y ∘ τ := by
  have := Tuple.unique_monotone (f := fun i => -y i) (σ := σ) (τ := τ)
    (fun i j h => neg_le_neg (hσ h)) fun i j h => neg_le_neg (hτ h)
  funext i
  simpa using congrFun this i

/-- A decreasing sort does nothing to a decreasing vector. -/
theorem IsDecreasingSort.eq_self {m : ℕ} {s : (Fin m → ℝ) → Fin m → ℝ} (hs : IsDecreasingSort s)
    {y : Fin m → ℝ} (hy : Antitone y) : s y = y := by
  obtain ⟨h, σ, hσ⟩ := hs y
  rw [hσ] at h ⊢
  exact antitone_rearrangement_unique (τ := 1) h (by simpa using hy)

/-- A decreasing sort does not depend on the order of the coordinates. -/
theorem IsDecreasingSort.comp_perm {m : ℕ} {s : (Fin m → ℝ) → Fin m → ℝ}
    (hs : IsDecreasingSort s) (y : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) : s (y ∘ τ) = s y := by
  obtain ⟨h, σ, hσ⟩ := hs y
  obtain ⟨h', σ', hσ'⟩ := hs (y ∘ τ)
  rw [hσ] at h ⊢
  rw [hσ'] at h' ⊢
  exact antitone_rearrangement_unique (y := y) (σ := τ * σ') (τ := σ)
    (by simpa [Function.comp_assoc] using h') h

/-- The set of decreasing vectors is closed. -/
theorem measurableSet_antitone (m : ℕ) : MeasurableSet {y : Fin m → ℝ | Antitone y} := by
  have : {y : Fin m → ℝ | Antitone y} = ⋂ (i : Fin m) (j : Fin m) (_ : i ≤ j), {y | y j ≤ y i} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [this]
  exact .iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

/-- The set of decreasing vectors is a sublattice. -/
theorem isSublattice_antitone (m : ℕ) : IsSublattice {y : Fin m → ℝ | Antitone y} :=
  ⟨fun _ hx _ hy _ _ h => sup_le_sup (hx h) (hy h), fun _ hx _ hy _ _ h => inf_le_inf (hx h) (hy h)⟩

/-- Every decreasing sort is measurable. -/
theorem IsDecreasingSort.measurable {m : ℕ} {s : (Fin m → ℝ) → Fin m → ℝ}
    (hs : IsDecreasingSort s) : Measurable s := by
  have mp : ∀ σ : Equiv.Perm (Fin m), Measurable fun y : Fin m → ℝ => y ∘ σ := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  intro B hB
  have : s ⁻¹' B = ⋃ σ : Equiv.Perm (Fin m),
      ((fun y => y ∘ σ) ⁻¹' {y | Antitone y} ∩ (fun y => y ∘ σ) ⁻¹' B) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    obtain ⟨h, σ, hσ⟩ := hs y
    constructor
    · intro hy
      exact ⟨σ, hσ ▸ h, hσ ▸ hy⟩
    · rintro ⟨τ, h1, h2⟩
      rw [hσ] at h ⊢
      rwa [antitone_rearrangement_unique h h1]
  rw [this]
  exact .iUnion fun σ => (mp σ (measurableSet_antitone m)).inter (mp σ hB)

/-- Ties have probability zero under Lebesgue measure. -/
theorem ae_injective_pi (m : ℕ) : ∀ᵐ y : Fin m → ℝ, Function.Injective y := by
  have h : ∀ i j : Fin m, i ≠ j → ∀ᵐ y : Fin m → ℝ, y i ≠ y j := by
    intro i j hij
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i - LinearMap.proj j
    have hne : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have h1 : L (Pi.single i 1) = 0 := by
        have : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
        exact this
      simp [L, Ne.symm hij] at h1
    have h0 := Measure.addHaar_submodule (volume : Measure (Fin m → ℝ)) _ hne
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) h0
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hy
    simp [L, hy]
  have h' : ∀ᵐ y : Fin m → ℝ, ∀ i j : Fin m, i ≠ j → y i ≠ y j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using h i j hij
  filter_upwards [h'] with y hy i j hij
  by_contra hne
  exact hy i j hne hij

/-- Permuting the coordinates preserves Lebesgue measure. -/
theorem measurePreserving_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun y : Fin m → ℝ => y ∘ σ) volume volume := by
  have := measurePreserving_arrowCongr' (fun _ : Fin m => (volume : Measure ℝ))
    (fun _ : Fin m => (volume : Measure ℝ)) σ.symm (MeasurableEquiv.refl ℝ)
    fun _ => MeasurePreserving.id _
  exact this

/-- **Folding**: the integral of a symmetric function over `ℝᵐ` is `m!` times its integral over
the decreasing vectors. -/
theorem lintegral_eq_factorial_mul {m : ℕ} {k : (Fin m → ℝ) → ℝ≥0∞} (hk : Measurable k)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) y, k (y ∘ σ) = k y) :
    ∫⁻ y, k y = m.factorial * ∫⁻ y in {y : Fin m → ℝ | Antitone y}, k y := by
  set A := {y : Fin m → ℝ | Antitone y} with hA
  have hAm : MeasurableSet A := measurableSet_antitone m
  have h1 : ∫⁻ y, k y = ∫⁻ y, ∑ σ : Equiv.Perm (Fin m), A.indicator k (y ∘ σ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_injective_pi m] with y hy
    obtain ⟨h, σ, hσ⟩ := isDecreasingSort_decreasingSort m y
    rw [hσ] at h
    rw [Finset.sum_eq_single σ, Set.indicator_of_mem (show y ∘ σ ∈ A from h), hsym]
    · intro τ _ hτ
      refine Set.indicator_of_notMem (fun hmem => hτ ?_) _
      have := antitone_rearrangement_unique hmem h
      ext i
      exact congrArg _ (hy (congrFun this i))
    · simp
  have h2 : ∀ σ : Equiv.Perm (Fin m), ∫⁻ y, A.indicator k (y ∘ σ) = ∫⁻ y in A, k y := by
    intro σ
    rw [(measurePreserving_comp_perm σ).lintegral_comp (hk.indicator hAm),
      lintegral_indicator hAm]
  have mσ : ∀ σ : Equiv.Perm (Fin m), Measurable fun y : Fin m → ℝ => A.indicator k (y ∘ σ) :=
    fun σ => (hk.indicator hAm).comp (measurePreserving_comp_perm σ).measurable
  rw [h1, lintegral_finsetSum _ fun σ _ => mσ σ, Finset.sum_congr rfl fun σ _ => h2 σ]
  simp [Fintype.card_perm]

/-- Folding for nonnegative real functions. -/
theorem integral_eq_factorial_mul {m : ℕ} {k : (Fin m → ℝ) → ℝ} (hk : Measurable k)
    (hk0 : ∀ y, 0 ≤ k y) (hsym : ∀ (σ : Equiv.Perm (Fin m)) y, k (y ∘ σ) = k y) :
    ∫ y, k y = m.factorial * ∫ y in {y : Fin m → ℝ | Antitone y}, k y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hk0) hk.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hk0) hk.aestronglyMeasurable,
    lintegral_eq_factorial_mul hk.ennreal_ofReal fun σ y => by rw [hsym]]
  simp [ENNReal.toReal_mul]

open Classical in
/-- **The joint density of `X₁, Y₁, ..., Yₘ`** (Krishna, p. 286): `m! f (x, y₁, ..., yₘ)` when
`y₁ ≥ ... ≥ yₘ` and `0` otherwise, for the density `f` of `m + 1` variables. -/
noncomputable def orderStatDensity {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ)
    (p : ℝ × (Fin m → ℝ)) : ℝ :=
  if Antitone p.2 then m.factorial * f (Fin.cons p.1 p.2) else 0

/-- Joining a first coordinate preserves joins. -/
theorem fin_cons_sup {m : ℕ} (p q : ℝ × (Fin m → ℝ)) :
    (Fin.cons (p ⊔ q).1 (p ⊔ q).2 : Fin (m + 1) → ℝ) =
      (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) ⊔ (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Joining a first coordinate preserves meets. -/
theorem fin_cons_inf {m : ℕ} (p q : ℝ × (Fin m → ℝ)) :
    (Fin.cons (p ⊓ q).1 (p ⊓ q).2 : Fin (m + 1) → ℝ) =
      (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) ⊓ (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Joining a first coordinate is measurable. -/
theorem measurable_fin_cons (m : ℕ) :
    Measurable fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- An affiliated density on `ℝᵐ⁺¹` is affiliated as a function of the first coordinate and the
vector of the others. -/
theorem Affiliated.fin_cons {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Affiliated f) :
    Affiliated fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2) :=
  hf.comp (φ := fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ))
    fin_cons_sup fin_cons_inf

/-- The density of `X₁, Y₁, ..., Yₘ` is nonnegative. -/
theorem orderStatDensity_nonneg {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (p : ℝ × (Fin m → ℝ)) : 0 ≤ orderStatDensity f p := by
  unfold orderStatDensity
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (hf0 _)
  · exact le_rfl

/-- The density of `X₁, Y₁, ..., Yₘ` is measurable. -/
theorem measurable_orderStatDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hfm : Measurable f) :
    Measurable (orderStatDensity f) :=
  Measurable.ite (measurable_snd (measurableSet_antitone m))
    ((hfm.comp (measurable_fin_cons m)).const_mul _) measurable_const

/-- **`X₁, Y₁, ..., Yₙ₋₁` are affiliated** (Krishna, p. 286): their joint density satisfies (D.1)
when the density of `X₁, ..., Xₙ` does. -/
theorem affiliated_orderStatDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Affiliated f)
    (hf0 : ∀ x, 0 ≤ f x) : Affiliated (orderStatDensity f) := by
  have h1 : IsSublattice ((Set.univ : Set ℝ) ×ˢ {y : Fin m → ℝ | Antitone y}) :=
    isSublattice_prod_set ⟨supClosed_univ, infClosed_univ⟩ (isSublattice_antitone m)
  have h2 := ((hf.fin_cons.const_mul (m.factorial : ℝ)).affiliatedOn
    ((Set.univ : Set ℝ) ×ˢ {y : Fin m → ℝ | Antitone y})).indicator h1
    fun p _ => mul_nonneg (Nat.cast_nonneg _) (hf0 _)
  convert h2 using 1
  funext p
  by_cases hp : Antitone p.2 <;> simp [orderStatDensity, hp, Set.indicator]

/-- **The density formula for `X₁, Y₁, ..., Yₙ₋₁`** (Krishna, p. 286): if the density `f` of
`X₁, ..., Xₙ` is symmetric in the last `n - 1` variables, then `orderStatDensity f` is the density
of the first variable and the others in decreasing order. -/
theorem map_orderStat_withDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hfm : Measurable f)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) x y,
      f (Fin.cons x (y ∘ σ)) = f (Fin.cons x y))
    {s : (Fin m → ℝ) → Fin m → ℝ} (hs : IsDecreasingSort s) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map (fun x => (x 0, s (Fin.tail x))) =
      volume.withDensity fun p => ENNReal.ofReal (orderStatDensity f p) := by
  have ht : Measurable fun x : Fin (m + 1) → ℝ => (x 0, Fin.tail x) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply j.succ)
  have hT : Measurable fun x : Fin (m + 1) → ℝ => (x 0, s (Fin.tail x)) :=
    (measurable_fst.prodMk (hs.measurable.comp measurable_snd)).comp ht
  have hF := (hfm.comp (measurable_fin_cons m)).ennreal_ofReal
  have hG := (measurable_orderStatDensity hfm).ennreal_ofReal
  have hH : ∀ {h : ℝ × (Fin m → ℝ) → ℝ≥0∞}, Measurable h → Measurable fun p : ℝ × (Fin m → ℝ) =>
      ENNReal.ofReal (f (Fin.cons p.1 p.2)) * h (p.1, s p.2) := fun hh =>
    hF.mul (hh.comp (measurable_fst.prodMk (hs.measurable.comp measurable_snd)))
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [lintegral_map hh hT, lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal
    (g := fun x : Fin (m + 1) → ℝ => h (x 0, s (Fin.tail x))) (hh.comp hT),
    lintegral_withDensity_eq_lintegral_mul _ hG hh]
  have e1 : ∫⁻ x : Fin (m + 1) → ℝ, ((fun x => ENNReal.ofReal (f x)) *
      fun x : Fin (m + 1) → ℝ => h (x 0, s (Fin.tail x))) x =
      ∫⁻ p : ℝ × (Fin m → ℝ), ENNReal.ofReal (f (Fin.cons p.1 p.2)) * h (p.1, s p.2) := by
    have mp : MeasurePreserving (fun x : Fin (m + 1) → ℝ => (x 0, Fin.tail x)) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    rw [← mp.lintegral_comp (hH hh)]
    refine lintegral_congr fun x => ?_
    simp [Fin.cons_self_tail]
  rw [e1, Measure.volume_eq_prod, lintegral_prod _ (hH hh).aemeasurable,
    lintegral_prod _ (hG.mul hh).aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm : Measurable fun y : Fin m → ℝ => ENNReal.ofReal (f (Fin.cons x y)) * h (x, s y) :=
    (hF.comp measurable_prodMk_left).mul (hh.comp (measurable_const.prodMk hs.measurable))
  rw [lintegral_eq_factorial_mul hm fun σ y => by rw [hsym, hs.comp_perm],
    ← lintegral_indicator (measurableSet_antitone m), ← lintegral_const_mul _
      (hm.indicator (measurableSet_antitone m))]
  refine lintegral_congr fun y => ?_
  by_cases hy : Antitone y
  · simp only [Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte, Pi.mul_apply, orderStatDensity,
      hs.eq_self hy]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  · simp [Set.indicator, hy, orderStatDensity]

/-- The joint density of `X₁` and the largest `Y₁` of the other `k + 1` variables: the density
of `X₁, Y₁, ..., Yₖ₊₁` with `y₂, ..., yₖ₊₁` integrated out. -/
noncomputable def firstOrderStatDensity {k : ℕ} (f : (Fin (k + 2) → ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ z : Fin k → ℝ, orderStatDensity f (p.1, Fin.cons p.2 z)

/-- The three-block density `(x, y), z ↦ g (x, y, z)` is affiliated. -/
theorem affiliated_orderStatDensity_blocks {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Affiliated f) (hf0 : ∀ x, 0 ≤ f x) :
    Affiliated fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
      orderStatDensity f (q.1.1, Fin.cons q.1.2 q.2) := by
  refine (affiliated_orderStatDensity hf hf0).comp
    (φ := fun q : (ℝ × ℝ) × (Fin k → ℝ) => (q.1.1, (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ)))
    (fun p q => ?_) fun p q => ?_
  · exact Prod.ext rfl (fin_cons_sup (p.1.2, p.2) (q.1.2, q.2))
  · exact Prod.ext rfl (fin_cons_inf (p.1.2, p.2) (q.1.2, q.2))

/-- The three-block density is measurable. -/
theorem measurable_orderStatDensity_blocks {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hfm : Measurable f) : Measurable fun q : (ℝ × ℝ) × (Fin k → ℝ) =>
      orderStatDensity f (q.1.1, Fin.cons q.1.2 q.2) :=
  (measurable_orderStatDensity hfm).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

/-- **`X₁` and `Y₁` are affiliated** (Krishna, pp. 88 and 286), on a sublattice `D` of the plane,
such as the product of the intervals, where the joint density is finite. -/
theorem affiliatedOn_firstOrderStatDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {D : Set (ℝ × ℝ)}
    (hD : IsSublattice D) (hi : ∀ p ∈ D, Integrable fun z : Fin k → ℝ =>
      f (Fin.cons p.1 (Fin.cons p.2 z : Fin (k + 1) → ℝ))) :
    AffiliatedOn D (firstOrderStatDensity f) := by
  refine AffiliatedOn.integral_right (affiliatedLaw_volume_pi (Fin k)) hD
    ((affiliated_orderStatDensity_blocks hf hf0).affiliatedOn _)
    (measurable_orderStatDensity_blocks hfm) (fun _ => orderStatDensity_nonneg hf0 _) ?_
  intro p hp
  refine ((hi p hp).const_mul ((k + 1).factorial : ℝ)).mono'
    ((measurable_orderStatDensity_blocks hfm).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (orderStatDensity_nonneg hf0 _)]
  unfold orderStatDensity
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (hf0 _)

/-- **`X₁` and `Y₁` are affiliated** (Krishna, pp. 88 and 286), when their joint density is finite
everywhere. -/
theorem affiliated_firstOrderStatDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : ∀ x y : ℝ, Integrable fun z : Fin k → ℝ =>
      f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ))) :
    Affiliated (firstOrderStatDensity f) :=
  affiliatedOn_univ.1 (affiliatedOn_firstOrderStatDensity hf hfm hf0
    ⟨supClosed_univ, infClosed_univ⟩ fun _ _ => hi _ _)

/-- The first coordinate of a decreasing sort is the maximum. -/
theorem IsDecreasingSort.apply_zero {k : ℕ} {s : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    (hs : IsDecreasingSort s) (y : Fin (k + 1) → ℝ) :
    s y 0 = Finset.univ.sup' Finset.univ_nonempty y := by
  obtain ⟨h, σ, hσ⟩ := hs y
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ => ?_)
  · rw [hσ]
    exact Finset.le_sup' y (Finset.mem_univ (σ 0))
  · have := h (Fin.zero_le (σ.symm i))
    rw [hσ] at this ⊢
    simpa using this

/-- **`firstOrderStatDensity f` is the joint density of `X₁` and `Y₁ = max (X₂, ..., Xₙ)`**
(Krishna, pp. 88 and 286), when it is finite. -/
theorem map_firstOrderStat_withDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hsym : ∀ (σ : Equiv.Perm (Fin (k + 1))) x y,
      f (Fin.cons x (y ∘ σ)) = f (Fin.cons x y))
    (hi : ∀ x y : ℝ, Integrable fun z : Fin k → ℝ =>
      orderStatDensity f (x, Fin.cons y z)) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x 0, Finset.univ.sup' Finset.univ_nonempty (Fin.tail x))) =
      volume.withDensity fun p => ENNReal.ofReal (firstOrderStatDensity f p) := by
  have hs := isDecreasingSort_decreasingSort (k + 1)
  have hr : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => (p.1, p.2 0) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hT : Measurable fun x : Fin (k + 2) → ℝ => (x 0, decreasingSort (Fin.tail x)) :=
    (measurable_pi_apply 0).prodMk (hs.measurable.comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.succ))
  have hG := (measurable_orderStatDensity hfm).ennreal_ofReal
  have hB := (measurable_orderStatDensity_blocks hfm).ennreal_ofReal
  have e0 : (fun x : Fin (k + 2) → ℝ =>
      (x 0, Finset.univ.sup' Finset.univ_nonempty (Fin.tail x))) =
      (fun p : ℝ × (Fin (k + 1) → ℝ) => (p.1, p.2 0)) ∘
        fun x : Fin (k + 2) → ℝ => (x 0, decreasingSort (Fin.tail x)) := by
    funext x
    simp only [Function.comp_apply, hs.apply_zero]
  have e1 : (fun p => ENNReal.ofReal (firstOrderStatDensity f p)) = fun p : ℝ × ℝ =>
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (orderStatDensity f (p.1, Fin.cons p.2 z)) := by
    funext p
    rw [firstOrderStatDensity, ofReal_integral_eq_lintegral_ofReal (hi _ _)
      (.of_forall fun _ => orderStatDensity_nonneg hf0 _)]
  have hL : Measurable fun p : ℝ × ℝ =>
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (orderStatDensity f (p.1, Fin.cons p.2 z)) :=
    hB.lintegral_prod_right'
  rw [e0, ← Measure.map_map hr hT, map_orderStat_withDensity hfm hsym hs, e1]
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have hh' : Measurable fun p : ℝ × (Fin (k + 1) → ℝ) => h (p.1, p.2 0) := hh.comp hr
  rw [lintegral_map hh hr, lintegral_withDensity_eq_lintegral_mul _ hG hh',
    lintegral_withDensity_eq_lintegral_mul _ hL hh, Measure.volume_eq_prod,
    lintegral_prod _ (hG.mul hh').aemeasurable, Measure.volume_eq_prod,
    lintegral_prod _ (hL.mul hh).aemeasurable]
  refine lintegral_congr fun x => ?_
  have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hm : Measurable fun q : ℝ × (Fin k → ℝ) =>
      ENNReal.ofReal (orderStatDensity f (x, Fin.cons q.1 q.2)) * h (x, q.1) :=
    (hB.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
      (hh.comp (measurable_const.prodMk measurable_fst))
  have e2 := mp.lintegral_comp hm
  simp only [Fin.cons_self_tail] at e2
  simp only [Pi.mul_apply]
  rw [e2, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hy : Measurable fun z : Fin k → ℝ =>
      ENNReal.ofReal (orderStatDensity f (x, Fin.cons y z)) :=
    hB.comp (measurable_prodMk_left (x := (x, y)))
  exact lintegral_mul_const (h (x, y)) hy

/-- The usual formula for the joint density of `X₁` and `Y₁`: `n - 1` choices of the variable
that attains the maximum, and the remaining ones below it,
`g (x, y) = (n - 1) ∫_{z ≤ y} f (x, y, z) dz`. -/
theorem firstOrderStatDensity_eq {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) x y z, f (Fin.cons x
      (Fin.cons y (z ∘ σ) : Fin (k + 1) → ℝ)) = f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)))
    (x y : ℝ) : firstOrderStatDensity f (x, y) =
      (k + 1) * ∫ z in {z : Fin k → ℝ | ∀ i, z i ≤ y},
        f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) := by
  have hB : MeasurableSet {z : Fin k → ℝ | ∀ i, z i ≤ y} := by
    rw [Set.ofPred_forall]
    exact .iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  have hm : Measurable fun z : Fin k → ℝ => f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ)) :=
    hfm.comp ((measurable_fin_cons (k + 1)).comp (measurable_const.prodMk
      ((measurable_fin_cons k).comp measurable_prodMk_left)))
  rw [← integral_indicator hB, integral_eq_factorial_mul (hm.indicator hB)
    (Set.indicator_nonneg fun _ _ => hf0 _), ← integral_indicator (measurableSet_antitone k),
    ← integral_const_mul, ← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    have key : Antitone (Fin.cons y z : Fin (k + 1) → ℝ) ↔ (∀ i, z i ≤ y) ∧ Antitone z := by
      constructor
      · intro h
        exact ⟨fun i => by simpa using h (Fin.zero_le i.succ),
          fun i j hij => by simpa using h (Fin.succ_le_succ_iff.2 hij)⟩
      · rintro ⟨h1, h2⟩ i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · intro _
          simpa using h1 j
        · intro h
          exact absurd h (by simp)
        · intro h
          simpa using h2 (Fin.succ_le_succ_iff.1 h)
    by_cases h1 : ∀ i, z i ≤ y <;> by_cases h2 : Antitone z <;>
      simp [orderStatDensity, key, h1, h2, Set.indicator, Nat.factorial_succ, mul_assoc]
  · intro σ z
    have : (∀ i, (z ∘ σ) i ≤ y) ↔ ∀ i, z i ≤ y :=
      ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
    simp only [Set.indicator, Set.mem_ofPred_eq, this, hsym]

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditional distributions of affiliated variables

Krishna, *Auction Theory*, Appendix D, pp. 286-287. The joint density is `f (x, y)`; the
conditioning variable `x` is in any lattice `α`, so that `α = ℝ` is the case of two variables and
`α = ι → ℝ` or `α = ℝ × ℝ` the case of several conditioning variables, which the book treats in
one paragraph at the end of p. 287. The density is extended by zero outside the product of
intervals, so all integrals are over the whole space.

* `condMass`, `condDensity`, `condCdf`: the marginal density of `X`, the conditional density
  `f (y | x)` and the conditional distribution function `F (y | x)`.
* `equation_D_3`, `equation_D_4`, with the converses on products of sets where `f > 0`.
* `condDensity_likelihood_ratio_monotoneOn`, `condDensity_hazard_rate_le`,
  `condDensity_reverse_hazard_rate_le`, `condCdf_antitone`: the four stochastic orders.

No continuity or positivity of `f` is assumed: ratios are compared where the denominators are
positive, and each inequality is also given without division.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {α β : Type*}

/-- The marginal density of `X` at `x`: the integral of the joint density over `y`. -/
noncomputable def condMass [MeasureSpace β] (f : α × β → ℝ) (x : α) : ℝ :=
  ∫ y, f (x, y)

/-- Krishna, p. 286: the conditional density `f (y | x)` of `Y` given `X = x`. -/
noncomputable def condDensity [MeasureSpace β] (f : α × β → ℝ) (x : α) (y : β) : ℝ :=
  f (x, y) / condMass f x

/-- Krishna, p. 286: the conditional distribution function `F (y | x)`. For a vector `y` it is
the probability that all coordinates are at most those of `y`. -/
noncomputable def condCdf [MeasureSpace β] [Preorder β] (f : α × β → ℝ) (x : α) (y : β) : ℝ :=
  ∫ t in Set.Iic y, condDensity f x t

/-- The marginal density is nonnegative. -/
theorem condMass_nonneg [MeasureSpace β] {f : α × β → ℝ} (hf0 : ∀ p, 0 ≤ f p) (x : α) :
    0 ≤ condMass f x :=
  integral_nonneg fun _ => hf0 _

/-- The conditional density is nonnegative. -/
theorem condDensity_nonneg [MeasureSpace β] {f : α × β → ℝ} (hf0 : ∀ p, 0 ≤ f p) (x : α) (y : β) :
    0 ≤ condDensity f x y :=
  div_nonneg (hf0 _) (condMass_nonneg hf0 x)

/-- The conditional density is integrable when the slice is. -/
theorem integrable_condDensity [MeasureSpace β] {f : α × β → ℝ} {x : α}
    (hi : Integrable fun y => f (x, y)) : Integrable (condDensity f x) :=
  hi.div_const _

/-- The conditional density integrates to one where the marginal density is positive. -/
theorem integral_condDensity [MeasureSpace β] {f : α × β → ℝ} {x : α} (hx : 0 < condMass f x) :
    ∫ y, condDensity f x y = 1 := by
  simp only [condDensity]
  rw [integral_div]
  exact div_self hx.ne'

/-- The joint density is the conditional density times the marginal density. -/
theorem condDensity_mul_condMass [MeasureSpace β] {f : α × β → ℝ} {x : α}
    (hx : 0 < condMass f x) (y : β) : condDensity f x y * condMass f x = f (x, y) :=
  div_mul_cancel₀ _ hx.ne'

/-- The conditional density of several variables given another is affiliated. -/
theorem Affiliated.condDensity [Lattice α] [Lattice β] [MeasureSpace β] {f : α × β → ℝ}
    (hf : Affiliated f) (x : α) : Affiliated (condDensity f x) := by
  have h1 : Affiliated fun y => f (x, y) :=
    hf.comp (φ := fun y => (x, y)) (fun y z => by simp) fun y z => by simp
  have h2 := h1.const_mul (condMass f x)⁻¹
  convert h2 using 1
  funext y
  simp only [Krishna.Foundations.condDensity]
  rw [div_eq_inv_mul]

/-- **Equation (D.3)** (Krishna, p. 286): the ratio `f (x, y') / f (x, y)` is nondecreasing in `x`,
for `y ≤ y'`, where the denominators are positive. -/
theorem equation_D_3 [Lattice α] [Lattice β] {f : α × β → ℝ} (hf : Affiliated f) {x x' : α}
    {y y' : β} (hx : x ≤ x') (hy : y ≤ y') (h0 : 0 < f (x, y)) (h0' : 0 < f (x', y)) :
    f (x, y') / f (x, y) ≤ f (x', y') / f (x', y) := by
  rw [div_le_div_iff₀ h0 h0']
  linarith [hf.cross_le hx hy]

/-- **Equation (D.3)** is equivalent to (D.1), for two variables whose density is positive on a
product of sets (Krishna, p. 286). -/
theorem equation_D_3_iff {A B : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : ∀ x ∈ A, ∀ y ∈ B, 0 < f (x, y)) :
    AffiliatedOn (A ×ˢ B) f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x ≤ x' → y ≤ y' →
      f (x, y') / f (x, y) ≤ f (x', y') / f (x', y) := by
  constructor
  · intro h x hx x' hx' y hy y' hy' hxx hyy
    have := h (x', y) ⟨hx', hy⟩ (x, y') ⟨hx, hy'⟩
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxx, sup_eq_right.2 hyy, inf_eq_right.2 hxx,
      inf_eq_left.2 hyy] at this
    rw [div_le_div_iff₀ (hf x hx y hy) (hf x' hx' y hy)]
    linarith
  · rintro h ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    simp only at hx hy hx' hy'
    rw [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x x' with h1 | h1 <;> rcases le_total y y' with h2 | h2
    · simp [h1, h2, mul_comm]
    · have := h x hx x' hx' y' hy' y hy h1 h2
      rw [div_le_div_iff₀ (hf x hx y' hy') (hf x' hx' y' hy')] at this
      simp only [sup_eq_right.2 h1, sup_eq_left.2 h2, inf_eq_left.2 h1, inf_eq_right.2 h2]
      linarith
    · have := h x' hx' x hx y hy y' hy' h1 h2
      rw [div_le_div_iff₀ (hf x' hx' y hy) (hf x hx y hy)] at this
      simp only [sup_eq_left.2 h1, sup_eq_right.2 h2, inf_eq_right.2 h1, inf_eq_left.2 h2]
      linarith
    · simp [h1, h2]

/-- The likelihood ratio inequality for conditional densities, without division:
`f (y | x') f (y' | x) ≤ f (y | x) f (y' | x')` for `x ≤ x'` and `y ≤ y'`. -/
theorem condDensity_cross_le [Lattice α] [Lattice β] [MeasureSpace β] {f : α × β → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} {y y' : β} (hx : x ≤ x') (hy : y ≤ y') :
    condDensity f x' y * condDensity f x y' ≤ condDensity f x y * condDensity f x' y' := by
  have h := hf.cross_le hx hy
  have h0 := mul_nonneg (inv_nonneg.2 (condMass_nonneg hf0 x))
    (inv_nonneg.2 (condMass_nonneg hf0 x'))
  have := mul_le_mul_of_nonneg_left h h0
  simp only [condDensity, div_eq_mul_inv]
  linarith

/-- **Equation (D.4)** (Krishna, p. 287): `f (y | x') / f (y | x) ≤ f (y' | x') / f (y' | x)` for
`x ≤ x'` and `y ≤ y'`, where the denominators are positive. -/
theorem equation_D_4 [Lattice α] [Lattice β] [MeasureSpace β] {f : α × β → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} {y y' : β} (hx : x ≤ x') (hy : y ≤ y')
    (h0 : 0 < condDensity f x y) (h0' : 0 < condDensity f x y') :
    condDensity f x' y / condDensity f x y ≤ condDensity f x' y' / condDensity f x y' := by
  rw [div_le_div_iff₀ h0 h0']
  linarith [condDensity_cross_le hf hf0 hx hy]

/-- **Equation (D.4)** is equivalent to (D.1) (Krishna, pp. 286-287), for two variables whose
density is positive on a product of sets and has positive marginal density. -/
theorem equation_D_4_iff {A B : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : ∀ x ∈ A, ∀ y ∈ B, 0 < f (x, y))
    (hm : ∀ x ∈ A, 0 < condMass f x) :
    AffiliatedOn (A ×ˢ B) f ↔ ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ B, ∀ y' ∈ B, x ≤ x' → y ≤ y' →
      condDensity f x' y / condDensity f x y ≤ condDensity f x' y' / condDensity f x y' := by
  rw [equation_D_3_iff hf]
  refine forall₂_congr fun x hx => forall₂_congr fun x' hx' => forall₂_congr fun y hy =>
    forall₂_congr fun y' hy' => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have p : ∀ x ∈ A, ∀ y ∈ B, 0 < condDensity f x y := fun x hx y hy =>
    div_pos (hf x hx y hy) (hm x hx)
  rw [div_le_div_iff₀ (hf x hx y hy) (hf x' hx' y hy),
    div_le_div_iff₀ (p x hx y hy) (p x hx y' hy')]
  simp only [condDensity]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (condMass f x') (condMass f x),
    div_le_div_iff_of_pos_right (mul_pos (hm x hx) (hm x' hx')), mul_comm (f (x', y)),
    mul_comm (f (x', y'))]

/-- **Monotone likelihood ratio property** (Krishna, p. 287): for `x ≤ x'` the likelihood ratio
`f (· | x') / f (· | x)` is nondecreasing, where the denominator is positive. -/
theorem condDensity_likelihood_ratio_monotoneOn [Lattice α] [Lattice β] [MeasureSpace β]
    {f : α × β → ℝ} (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') :
    MonotoneOn (fun y => condDensity f x' y / condDensity f x y)
      {y | 0 < condDensity f x y} :=
  fun _ hy _ hy' hyy => equation_D_4 hf hf0 hx hyy hy hy'

/-- The hazard rate comparison without division: for `x ≤ x'`,
`f (y | x') P(Y > y | x) ≤ f (y | x) P(Y > y | x')`. -/
theorem condDensity_mul_integral_Ioi_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (y : ℝ) :
    condDensity f x' y * ∫ t in Set.Ioi y, condDensity f x t ≤
      condDensity f x y * ∫ t in Set.Ioi y, condDensity f x' t := by
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_condDensity hi).const_mul _).integrableOn
    ((integrable_condDensity hi').const_mul _).integrableOn measurableSet_Ioi fun t ht => ?_
  exact condDensity_cross_le hf hf0 hx (le_of_lt ht)

/-- The reverse hazard rate comparison without division: for `x ≤ x'`,
`f (y | x) F (y | x') ≤ f (y | x') F (y | x)`. -/
theorem condDensity_mul_condCdf_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (y : ℝ) :
    condDensity f x y * condCdf f x' y ≤ condDensity f x' y * condCdf f x y := by
  unfold condCdf
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((integrable_condDensity hi').const_mul _).integrableOn
    ((integrable_condDensity hi).const_mul _).integrableOn measurableSet_Iic fun t ht => ?_
  have := condDensity_cross_le hf hf0 hx (show t ≤ y from ht)
  linarith

/-- `P(Y > y | x) = 1 - F (y | x)`. -/
theorem integral_Ioi_condDensity {f : α × ℝ → ℝ} {x : α} (hi : Integrable fun y => f (x, y))
    (hm : 0 < condMass f x) (y : ℝ) :
    ∫ t in Set.Ioi y, condDensity f x t = 1 - condCdf f x y := by
  have := integral_add_compl (measurableSet_Iic (a := y)) (integrable_condDensity hi)
  rw [integral_condDensity hm, Set.compl_Iic] at this
  unfold condCdf
  linarith

/-- The conditional distribution function is between `0` and `1`. -/
theorem condCdf_mem_Icc {f : α × ℝ → ℝ} (hf0 : ∀ p, 0 ≤ f p) {x : α}
    (hi : Integrable fun y => f (x, y)) (hm : 0 < condMass f x) (y : ℝ) :
    condCdf f x y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Iic fun t _ => condDensity_nonneg hf0 x t, ?_⟩
  have h1 := integral_Ioi_condDensity hi hm y
  have h2 : 0 ≤ ∫ t in Set.Ioi y, condDensity f x t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => condDensity_nonneg hf0 x t
  linarith

/-- **First-order stochastic dominance** (Krishna, p. 287): `F (y | x') ≤ F (y | x)` for
`x ≤ x'`. -/
theorem condCdf_antitone [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p)
    {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (hm : 0 < condMass f x) (hm' : 0 < condMass f x')
    (y : ℝ) : condCdf f x' y ≤ condCdf f x y := by
  -- integrate the hazard rate comparison over `s ≤ y`
  have key : ∀ s ≤ y, condDensity f x' s * ∫ t in Set.Ioi y, condDensity f x t ≤
      condDensity f x s * ∫ t in Set.Ioi y, condDensity f x' t := by
    intro s hs
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on ((integrable_condDensity hi).const_mul _).integrableOn
      ((integrable_condDensity hi').const_mul _).integrableOn measurableSet_Ioi fun t ht => ?_
    exact condDensity_cross_le hf hf0 hx (hs.trans (le_of_lt ht))
  have h2 : (∫ s in Set.Iic y, condDensity f x' s) * ∫ t in Set.Ioi y, condDensity f x t ≤
      (∫ s in Set.Iic y, condDensity f x s) * ∫ t in Set.Ioi y, condDensity f x' t := by
    rw [← integral_mul_const, ← integral_mul_const]
    exact setIntegral_mono_on ((integrable_condDensity hi').mul_const _).integrableOn
      ((integrable_condDensity hi).mul_const _).integrableOn measurableSet_Iic key
  rw [integral_Ioi_condDensity hi hm, integral_Ioi_condDensity hi' hm'] at h2
  change condCdf f x' y * _ ≤ condCdf f x y * _ at h2
  linarith

/-- **Hazard rate dominance** (Krishna, p. 287): the hazard rate
`λ (y | x) = f (y | x) / (1 - F (y | x))` is nonincreasing in `x`, at every `y` with `F (y | x) < 1`
(then also `F (y | x') < 1`, by `condCdf_antitone`). -/
theorem condDensity_hazard_rate_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (hm : 0 < condMass f x) (hm' : 0 < condMass f x')
    {y : ℝ} (hy : condCdf f x y < 1) :
    condDensity f x' y / (1 - condCdf f x' y) ≤ condDensity f x y / (1 - condCdf f x y) := by
  have h1 := condCdf_antitone hf hf0 hx hi hi' hm hm' y
  rw [div_le_div_iff₀ (by linarith) (by linarith), ← integral_Ioi_condDensity hi hm,
    ← integral_Ioi_condDensity hi' hm']
  exact condDensity_mul_integral_Ioi_le hf hf0 hx hi hi' y

/-- **Reverse hazard rate dominance** (Krishna, p. 287, and equation (6.1), p. 88): the reverse
hazard rate `σ (y | x) = f (y | x) / F (y | x)` is nondecreasing in `x`, at every `y` with
`0 < F (y | x')` (then also `0 < F (y | x)`, by `condCdf_antitone`). -/
theorem condDensity_reverse_hazard_rate_le [Lattice α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') (hi : Integrable fun y => f (x, y))
    (hi' : Integrable fun y => f (x', y)) (hm : 0 < condMass f x) (hm' : 0 < condMass f x')
    {y : ℝ} (hy : 0 < condCdf f x' y) :
    condDensity f x y / condCdf f x y ≤ condDensity f x' y / condCdf f x' y := by
  have h1 := condCdf_antitone hf hf0 hx hi hi' hm hm' y
  rw [div_le_div_iff₀ (by linarith) hy]
  exact condDensity_mul_condCdf_le hf hf0 hx hi hi' y

/-- **The conditional laws are ordered**: for `x ≤ x'` the law of the (vector) `Y` given `X = x'`
dominates its law given `X = x` in the affiliation order. All comparisons of conditional
expectations follow from this. -/
theorem affLE_condDensity [Lattice α] [MeasurableSpace α] [Lattice β] [MeasureSpace β]
    (hβ : AffiliatedLaw (volume : Measure β)) {f : α × β → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') :
    AffLE (volume.withDensity fun y => ENNReal.ofReal (condDensity f x y))
      (volume.withDensity fun y => ENNReal.ofReal (condDensity f x' y)) := by
  have m : ∀ x, Measurable (condDensity f x) := fun x =>
    (hfm.comp measurable_prodMk_left).div_const _
  refine AffLE.withDensity_ofReal hβ (m _) (m _) (condDensity_nonneg hf0 _)
    (condDensity_nonneg hf0 _) fun y y' => ?_
  have h0 := mul_nonneg (inv_nonneg.2 (condMass_nonneg hf0 x))
    (inv_nonneg.2 (condMass_nonneg hf0 x'))
  have := mul_le_mul_of_nonneg_left (hf.slice_le hx y y') h0
  simp only [condDensity, div_eq_mul_inv]
  linarith

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditional expectations of affiliated variables

Krishna, *Auction Theory*, Appendix D, p. 288, and equation (6.2), p. 88.

* `condMean`, `condMean_mono`: `E[γ(Y) | X = x]` is nondecreasing in `x`; `condMean_id_mono` is the
  regression line of the book. `X` and `Y` may be vectors.
* `condMeanOn`, `condMeanOn_mono`: `E[γ(X, Y) | X = x, Y ∈ S]`, nondecreasing in `x` and in the set
  `S` in the strong set order, such as `{y | y < b}` or a box. This is the form used for auctions:
  some variables are fixed at given values, others are in boxes.
* `boxMean`, `boxMean_mono`: `E[γ(X) | aᵢ ≤ Xᵢ ≤ bᵢ for all i]` for all endpoints in the extended
  reals with `aᵢ ≤ bᵢ`, nondecreasing in every endpoint. If `aᵢ = bᵢ` the event has probability
  zero and the conditional density given `Xᵢ = aᵢ` is used, so that a side of the box may shrink to
  a point or grow from one.
* `covariance_nonneg_of_affiliated`: affiliated variables are nonnegatively correlated.

Everywhere `γ` is measurable and integrable, not bounded, and need be nondecreasing only on a set
that carries the variables. The conditioning event must have positive probability (or positive
density): that is the hypothesis `0 < ...`.
-/

namespace Krishna.Foundations

open MeasureTheory

variable {α β ι : Type*}

/-! ### Means with respect to densities -/

/-- Means with respect to a density `p ≥ 0`, as integrals over the reference measure. -/
theorem integral_withDensity_ofReal_eq [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (γ : α → ℝ) :
    ∫ x, γ x ∂(μ.withDensity fun x => ENNReal.ofReal (p x)) = ∫ x, γ x * p x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hp0 x), mul_comm]

/-- Integrability with respect to a density `p ≥ 0`. -/
theorem integrable_withDensity_ofReal_iff [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (γ : α → ℝ) :
    Integrable γ (μ.withDensity fun x => ENNReal.ofReal (p x)) ↔
      Integrable (fun x => γ x * p x) μ := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hp0 x), mul_comm]

/-- **Ratios of integrals are ordered.** If `p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)`, `p` lives on `S`,
`q` lives on `T`, and `γ x ≤ δ (x ⊔ y)` for `x ∈ S` and `y ∈ T`, then the average of `γ` with the
weight `p` is at most the average of `δ` with the weight `q`. All the results below are cases of
this one. -/
theorem AffLE.weighted_mean_le [Lattice α] [MeasurableSpace α] {μ ν : Measure α}
    (h : AffLE μ ν) {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x)
    (hq0 : ∀ x, 0 ≤ q x) (hpq : ∀ x y, p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)) {S T : Set α}
    (hST : StrongSetLE S T) (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hpS : ∀ᵐ x ∂μ, x ∉ S → p x = 0) (hqT : ∀ᵐ x ∂ν, x ∉ T → q x = 0) {γ δ : α → ℝ}
    (hγδ : ∀ x ∈ S, ∀ y ∈ T, γ x ≤ δ (x ⊔ y)) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγi : Integrable (fun x => γ x * p x) μ) (hδi : Integrable (fun x => δ x * q x) ν)
    (hp1 : 0 < ∫ x, p x ∂μ) (hq1 : 0 < ∫ x, q x ∂ν) :
    (∫ x, γ x * p x ∂μ) / ∫ x, p x ∂μ ≤ (∫ x, δ x * q x ∂ν) / ∫ x, q x ∂ν := by
  have ip : Integrable p μ := not_imp_comm.1 integral_undef hp1.ne'
  have iq : Integrable q ν := not_imp_comm.1 integral_undef hq1.ne'
  have f1 : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (p x)) :=
    isFiniteMeasure_withDensity_ofReal ip.2
  have f2 : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (q x)) :=
    isFiniteMeasure_withDensity_ofReal iq.2
  have mass : ∀ (ρ : Measure α) (r : α → ℝ), Measurable r → (∀ x, 0 ≤ r x) →
      (ρ.withDensity fun x => ENNReal.ofReal (r x)).real Set.univ = ∫ x, r x ∂ρ := by
    intro ρ r hr hr0
    have := integral_withDensity_ofReal_eq (μ := ρ) hr hr0 fun _ => 1
    simpa using this
  have ne : ∀ (ρ : Measure α) (r : α → ℝ), Measurable r → (∀ x, 0 ≤ r x) → 0 < ∫ x, r x ∂ρ →
      ρ.withDensity (fun x => ENNReal.ofReal (r x)) ≠ 0 := by
    intro ρ r hr hr0 hpos h0
    have := mass ρ r hr hr0
    rw [h0] at this
    simp only [measureReal_zero, Pi.zero_apply] at this
    exact hpos.ne this
  have carry : ∀ (ρ : Measure α) (r : α → ℝ) (U : Set α), Measurable r →
      (∀ᵐ x ∂ρ, x ∉ U → r x = 0) →
      ∀ᵐ x ∂(ρ.withDensity fun x => ENNReal.ofReal (r x)), x ∈ U := by
    intro ρ r U hr hU
    rw [ae_withDensity_iff hr.ennreal_ofReal]
    filter_upwards [hU] with x hx hne
    by_contra hxU
    exact hne (by simp [hx hxU])
  have := (h.withDensity_ofReal hp hq hp0 hq0 hpq).integral_div_le_of_le hST hSm hTm
    (carry μ p S hp hpS) (carry ν q T hq hqT) hγδ hγm hδm
    ((integrable_withDensity_ofReal_iff hp hp0 γ).2 hγi)
    ((integrable_withDensity_ofReal_iff hq hq0 δ).2 hδi) (ne μ p hp hp0 hp1) (ne ν q hq hq0 hq1)
  rwa [integral_withDensity_ofReal_eq hp hp0, integral_withDensity_ofReal_eq hq hq0,
    mass μ p hp hp0, mass ν q hq hq0] at this

/-! ### Conditioning on the value of some variables -/

/-- Krishna, p. 288: `E[γ(Y) | X = x]`, through the conditional density. -/
noncomputable def condMean [MeasureSpace β] (f : α × β → ℝ) (γ : β → ℝ) (x : α) : ℝ :=
  ∫ y, γ y * condDensity f x y

/-- `E[γ(X, Y) | X = x, Y ∈ S]`, through the conditional density of `Y` given `X = x`: some
variables are fixed and the others are restricted to a set. -/
noncomputable def condMeanOn [MeasureSpace β] (f γ : α × β → ℝ) (x : α) (S : Set β) : ℝ :=
  (∫ y in S, γ (x, y) * f (x, y)) / ∫ y in S, f (x, y)

/-- `E[γ(Y) | X = x]` is the case of no restriction on `Y`. -/
theorem condMean_eq_condMeanOn [MeasureSpace β] (f : α × β → ℝ) (γ : β → ℝ) (x : α) :
    condMean f γ x = condMeanOn f (fun p => γ p.2) x Set.univ := by
  simp only [condMean, condMeanOn, condDensity, condMass, Measure.restrict_univ, mul_div_assoc']
  rw [integral_div]

/-- **Monotone conditional expectations, some variables fixed and the others in a set**
(Krishna, p. 288, and Chapters 6 and 7). If `(X, Y)` are affiliated and `γ` is nondecreasing on a
set `D` that carries them, then `E[γ(X, Y) | X = x, Y ∈ S]` is nondecreasing in `x` and in `S`: it
rises when `x ≤ x'` and `S` is below `S'` in the strong set order. Examples of such sets are
`{y | y < b}` and `{y | y < b'}` with `b ≤ b'`, the same sublattice twice, and boxes with ordered
endpoints. `X` and `Y` may be vectors. -/
theorem condMeanOn_mono [Lattice α] [MeasurableSpace α] [Lattice β] [MeasureSpace β]
    (hβ : AffiliatedLaw (volume : Measure β)) {f γ : α × β → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {D : Set (α × β)} (hD : IsSublattice D)
    (hDm : MeasurableSet D) (hfD : ∀ p, p ∉ D → f p = 0) (hγ : MonotoneOn γ D)
    (hγm : Measurable γ) {x x' : α} (hx : x ≤ x') {S S' : Set β} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') (hSS : StrongSetLE S S')
    (hi : IntegrableOn (fun y => γ (x, y) * f (x, y)) S)
    (hi' : IntegrableOn (fun y => γ (x', y) * f (x', y)) S')
    (hpos : 0 < ∫ y in S, f (x, y)) (hpos' : 0 < ∫ y in S', f (x', y)) :
    condMeanOn f γ x S ≤ condMeanOn f γ x' S' := by
  have hst : StrongSetLE {y | (x, y) ∈ D} {y | (x', y) ∈ D} := by
    intro y hy y' hy'
    have h1 := hD.supClosed hy hy'
    have h2 := hD.infClosed hy hy'
    rw [Prod.mk_sup_mk, sup_eq_right.2 hx] at h1
    rw [Prod.mk_inf_mk, inf_eq_left.2 hx] at h2
    exact ⟨h1, h2⟩
  refine (AffLE.restrict hβ hS hS' hSS).weighted_mean_le (S := {y | (x, y) ∈ D})
    (T := {y | (x', y) ∈ D}) (p := fun y => f (x, y)) (q := fun y => f (x', y))
    (γ := fun y => γ (x, y)) (δ := fun y => γ (x', y)) (hfm.comp measurable_prodMk_left)
    (hfm.comp measurable_prodMk_left) (fun _ => hf0 _) (fun _ => hf0 _) (hf.slice_le hx) hst
    (measurable_prodMk_left hDm) (measurable_prodMk_left hDm)
    (.of_forall fun y hy => hfD _ hy) (.of_forall fun y hy => hfD _ hy) ?_
    (hγm.comp measurable_prodMk_left) (hγm.comp measurable_prodMk_left) hi hi' hpos hpos'
  intro y hy y' hy'
  exact hγ hy (hst y hy y' hy').1 (Prod.mk_le_mk.2 ⟨hx, le_sup_left⟩)

/-- **`E[γ(Y) | X = x]` is nondecreasing in `x`** (Krishna, p. 288, and equation (6.2), p. 88), for
`γ` nondecreasing on a sublattice `S`, any set of reals when `Y` is one variable, that carries
`Y`. The conditioning variable may be a vector. -/
theorem condMean_mono [Lattice α] [MeasurableSpace α] [Lattice β] [MeasureSpace β]
    (hβ : AffiliatedLaw (volume : Measure β)) {f : α × β → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {S : Set β} (hS : IsSublattice S)
    (hSm : MeasurableSet S) (hfS : ∀ x y, y ∉ S → f (x, y) = 0) {γ : β → ℝ}
    (hγ : MonotoneOn γ S) (hγm : Measurable γ) {x x' : α} (hx : x ≤ x')
    (hi : Integrable fun y => γ y * f (x, y)) (hi' : Integrable fun y => γ y * f (x', y))
    (hm : 0 < condMass f x) (hm' : 0 < condMass f x') :
    condMean f γ x ≤ condMean f γ x' := by
  rw [condMean_eq_condMeanOn, condMean_eq_condMeanOn]
  refine condMeanOn_mono hβ hf hfm hf0 (D := Set.univ ×ˢ S)
    (isSublattice_prod_set ⟨supClosed_univ, infClosed_univ⟩ hS) (MeasurableSet.univ.prod hSm)
    (fun p hp => hfS p.1 p.2 fun h => hp ⟨trivial, h⟩) (fun p hp q hq hpq => hγ hp.2 hq.2 hpq.2)
    (hγm.comp measurable_snd) hx .univ .univ
    (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩) ?_ ?_ ?_ ?_
  · simpa using hi
  · simpa using hi'
  · simpa [condMass] using hm
  · simpa [condMass] using hm'

/-- Two real variables: `E[γ(Y) | X = x]` is nondecreasing in `x` (Krishna, p. 288, and
(6.2), p. 88). -/
theorem condMean_mono_real [Lattice α] [MeasurableSpace α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {γ : ℝ → ℝ} (hγ : Monotone γ) {x x' : α}
    (hx : x ≤ x') (hi : Integrable fun y => γ y * f (x, y))
    (hi' : Integrable fun y => γ y * f (x', y)) (hm : 0 < condMass f x)
    (hm' : 0 < condMass f x') : condMean f γ x ≤ condMean f γ x' :=
  condMean_mono (affiliatedLaw_of_linearOrder volume) hf hfm hf0
    ⟨supClosed_univ, infClosed_univ⟩ .univ (fun _ _ h => absurd trivial h) (hγ.monotoneOn _)
    hγ.measurable hx hi hi' hm hm'

/-- **The regression line has a nonnegative slope** (Krishna, p. 288): `E[Y | X = x]` is
nondecreasing in `x`. -/
theorem condMean_id_mono [Lattice α] [MeasurableSpace α] {f : α × ℝ → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x')
    (hi : Integrable fun y => y * f (x, y)) (hi' : Integrable fun y => y * f (x', y))
    (hm : 0 < condMass f x) (hm' : 0 < condMass f x') :
    condMean f id x ≤ condMean f id x' :=
  condMean_mono_real hf hfm hf0 monotone_id hx hi hi' hm hm'

/-- `E[γ(X, Y) | X = x, Y < b]` is nondecreasing in `(x, b)`, for one real variable `Y`, such as the
highest signal of the others. -/
theorem condMeanOn_Iio_mono [Lattice α] [MeasurableSpace α] {f γ : α × ℝ → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p) {D : Set (α × ℝ)}
    (hD : IsSublattice D) (hDm : MeasurableSet D) (hfD : ∀ p, p ∉ D → f p = 0)
    (hγ : MonotoneOn γ D) (hγm : Measurable γ) {x x' : α} (hx : x ≤ x') {b b' : ℝ} (hb : b ≤ b')
    (hi : IntegrableOn (fun y => γ (x, y) * f (x, y)) (Set.Iio b))
    (hi' : IntegrableOn (fun y => γ (x', y) * f (x', y)) (Set.Iio b'))
    (hpos : 0 < ∫ y in Set.Iio b, f (x, y)) (hpos' : 0 < ∫ y in Set.Iio b', f (x', y)) :
    condMeanOn f γ x (Set.Iio b) ≤ condMeanOn f γ x' (Set.Iio b') :=
  condMeanOn_mono (affiliatedLaw_of_linearOrder volume) hf hfm hf0 hD hDm hfD hγ hγm hx
    measurableSet_Iio measurableSet_Iio (strongSetLE_Iio hb) hi hi' hpos hpos'

/-! ### Conditioning on boxes, with endpoints that may coincide or be infinite -/

/-- The reference measure for the event `a ≤ Xᵢ ≤ b`: Lebesgue measure on the interval if
`a < b`, and the unit mass at the point if `a = b`. -/
noncomputable def sideMeasure (a b : EReal) : Measure ℝ :=
  if a = b then Measure.dirac a.toReal else volume.restrict {x : ℝ | a ≤ x ∧ (x : EReal) ≤ b}

/-- The reference measure for the event `aᵢ ≤ Xᵢ ≤ bᵢ` for all `i`. -/
noncomputable def boxMeasure [Fintype ι] (a b : ι → EReal) : Measure (ι → ℝ) :=
  Measure.pi fun i => sideMeasure (a i) (b i)

/-- Krishna, p. 288: `E[γ(X) | a₁ ≤ X₁ ≤ b₁, ..., aₙ ≤ Xₙ ≤ bₙ]` for variables with density `f`.
When `aᵢ = bᵢ` this is the conditional expectation given `Xᵢ = aᵢ`, through the conditional
density. -/
noncomputable def boxMean [Fintype ι] (f γ : (ι → ℝ) → ℝ) (a b : ι → EReal) : ℝ :=
  (∫ x, γ x * f x ∂(boxMeasure a b)) / ∫ x, f x ∂(boxMeasure a b)

/-- The two endpoints of an interval of real numbers, possibly unbounded, possibly one point. -/
def IsSide (a b : EReal) : Prop :=
  a ≤ b ∧ a ≠ ⊤ ∧ b ≠ ⊥

/-- Real endpoints in the right order are the endpoints of an interval. -/
theorem isSide_coe {a b : ℝ} (h : a ≤ b) : IsSide a b :=
  ⟨EReal.coe_le_coe_iff.2 h, EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- An interval with extended real endpoints is measurable. -/
theorem measurableSet_side (a b : EReal) :
    MeasurableSet {x : ℝ | a ≤ x ∧ (x : EReal) ≤ b} :=
  (measurableSet_le measurable_const measurable_coe_real_ereal).inter
    (measurableSet_le measurable_coe_real_ereal measurable_const)

/-- The reference measure of one side is σ-finite. -/
theorem sigmaFinite_sideMeasure (a b : EReal) : SigmaFinite (sideMeasure a b) := by
  unfold sideMeasure
  split_ifs <;> infer_instance

/-- **One side of the box**: the reference measures rise with both endpoints, including the
passage between a point and an interval. -/
theorem affLE_sideMeasure {a b a' b' : EReal} (h : IsSide a b) (h' : IsSide a' b') (ha : a ≤ a')
    (hb : b ≤ b') : AffLE (sideMeasure a b) (sideMeasure a' b') := by
  have real : ∀ c d : EReal, IsSide c d → c = d → ((c.toReal : ℝ) : EReal) = c := fun c d hc hcd =>
    EReal.coe_toReal hc.2.1 (hcd ▸ hc.2.2)
  have side : ∀ c d : EReal, c ≠ d →
      ∀ᵐ x ∂(sideMeasure c d), c ≤ ((x : ℝ) : EReal) ∧ ((x : ℝ) : EReal) ≤ d := by
    intro c d hcd
    simp only [sideMeasure, hcd, ↓reduceIte]
    exact ae_restrict_mem (measurableSet_side c d)
  by_cases e : a = b
  · have e1 : sideMeasure a b = Measure.dirac a.toReal := by simp [sideMeasure, e]
    rw [e1]
    refine AffLE.of_forall_le ?_
    rw [ae_dirac_eq, Filter.eventually_pure]
    by_cases e' : a' = b'
    · have e2 : sideMeasure a' b' = Measure.dirac a'.toReal := by simp [sideMeasure, e']
      rw [e2, ae_dirac_eq, Filter.eventually_pure, ← EReal.coe_le_coe_iff, real a b h e,
        real a' b' h' e']
      exact ha
    · filter_upwards [side a' b' e'] with y hy
      rw [← EReal.coe_le_coe_iff, real a b h e]
      exact ha.trans hy.1
  · by_cases e' : a' = b'
    · have e2 : sideMeasure a' b' = Measure.dirac a'.toReal := by simp [sideMeasure, e']
      rw [e2]
      refine AffLE.of_forall_le ?_
      filter_upwards [side a b e] with x hx
      rw [ae_dirac_eq, Filter.eventually_pure, ← EReal.coe_le_coe_iff, real a' b' h' e', e']
      exact hx.2.trans hb
    · simp only [sideMeasure, e, e', ↓reduceIte]
      refine AffLE.restrict (affiliatedLaw_of_linearOrder volume) (measurableSet_side _ _)
        (measurableSet_side _ _) fun x hx y hy => ?_
      rcases le_total x y with hxy | hxy
      · rw [sup_eq_right.2 hxy, inf_eq_left.2 hxy]
        exact ⟨hy, hx⟩
      · have hxy' := EReal.coe_le_coe_iff.2 hxy
        rw [sup_eq_left.2 hxy, inf_eq_right.2 hxy]
        exact ⟨⟨hy.1.trans hxy', hx.2.trans hb⟩, ⟨ha.trans hy.1, hxy'.trans hx.2⟩⟩

/-- **The reference measures of boxes rise with every endpoint.** -/
theorem affLE_boxMeasure [Fintype ι] {a b a' b' : ι → EReal} (h : ∀ i, IsSide (a i) (b i))
    (h' : ∀ i, IsSide (a' i) (b' i)) (ha : a ≤ a') (hb : b ≤ b') :
    AffLE (boxMeasure a b) (boxMeasure a' b') := by
  have s1 : ∀ i, SigmaFinite (sideMeasure (a i) (b i)) := fun i => sigmaFinite_sideMeasure _ _
  have s2 : ∀ i, SigmaFinite (sideMeasure (a' i) (b' i)) := fun i => sigmaFinite_sideMeasure _ _
  exact AffLE.pi fun i => affLE_sideMeasure (h i) (h' i) (ha i) (hb i)

/-- **Conditional expectations given a box are nondecreasing in every endpoint** (Krishna, p. 288,
stated there without proof). If `X₁, ..., Xₙ` are affiliated with density `f` and `γ` is
nondecreasing on a product of intervals (or any sublattice) `D` that carries them, then
`E[γ(X) | aᵢ ≤ Xᵢ ≤ bᵢ for all i]` rises when any of the endpoints rises. Endpoints may be infinite,
and `aᵢ = bᵢ` is conditioning on the value of `Xᵢ`. Both conditioning events must have positive
probability (positive marginal density in the directions in which the box is a point). -/
theorem boxMean_mono [Fintype ι] {f γ : (ι → ℝ) → ℝ} (hf : Affiliated f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {D : Set (ι → ℝ)} (hD : IsSublattice D) (hDm : MeasurableSet D)
    (hfD : ∀ x, x ∉ D → f x = 0) (hγ : MonotoneOn γ D) (hγm : Measurable γ)
    {a b a' b' : ι → EReal} (h : ∀ i, IsSide (a i) (b i)) (h' : ∀ i, IsSide (a' i) (b' i))
    (ha : a ≤ a') (hb : b ≤ b') (hi : Integrable (fun x => γ x * f x) (boxMeasure a b))
    (hi' : Integrable (fun x => γ x * f x) (boxMeasure a' b'))
    (hpos : 0 < ∫ x, f x ∂(boxMeasure a b)) (hpos' : 0 < ∫ x, f x ∂(boxMeasure a' b')) :
    boxMean f γ a b ≤ boxMean f γ a' b' :=
  (affLE_boxMeasure h h' ha hb).weighted_mean_le hfm hfm hf0 hf0 hf (strongSetLE_self_iff.2 hD)
    hDm hDm (.of_forall hfD) (.of_forall hfD)
    (fun _ hx _ hy => hγ hx (hD.supClosed hx hy) le_sup_left) hγm hγm hi hi' hpos hpos'

/-- The same statement as monotonicity of a function of the pair of endpoint vectors, on the set
of boxes that have positive probability and on which `γ` is integrable. -/
theorem boxMean_monotoneOn [Fintype ι] {f γ : (ι → ℝ) → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {D : Set (ι → ℝ)} (hD : IsSublattice D)
    (hDm : MeasurableSet D) (hfD : ∀ x, x ∉ D → f x = 0) (hγ : MonotoneOn γ D)
    (hγm : Measurable γ) :
    MonotoneOn (fun p : (ι → EReal) × (ι → EReal) => boxMean f γ p.1 p.2)
      {p | (∀ i, IsSide (p.1 i) (p.2 i)) ∧ 0 < (∫ x, f x ∂(boxMeasure p.1 p.2)) ∧
        Integrable (fun x => γ x * f x) (boxMeasure p.1 p.2)} :=
  fun _ hp _ hq hpq => boxMean_mono hf hfm hf0 hD hDm hfD hγ hγm hp.1 hq.1 hpq.1 hpq.2 hp.2.2
    hq.2.2 hp.2.1 hq.2.1

/-- A box with `aᵢ < bᵢ` for all `i` has the restriction of Lebesgue measure as its reference
measure. -/
theorem boxMeasure_eq_restrict [Fintype ι] {a b : ι → ℝ} (h : ∀ i, a i < b i) :
    boxMeasure (fun i => (a i : EReal)) (fun i => (b i : EReal)) =
      volume.restrict (Set.Icc a b) := by
  have e : ∀ i, sideMeasure (a i) (b i) = volume.restrict (Set.Icc (a i) (b i)) := by
    intro i
    have : (a i : EReal) ≠ b i := fun he => (h i).ne (EReal.coe_injective he)
    simp only [sideMeasure, this, ↓reduceIte, EReal.coe_le_coe_iff]
    rfl
  simp only [boxMeasure, e]
  rw [← Measure.restrict_pi_pi, Set.pi_univ_Icc, volume_pi]

/-- For a box with `aᵢ < bᵢ` for all `i`, `boxMean` is the elementary conditional expectation
`E[γ(X); X ∈ box] / P(X ∈ box)`. -/
theorem boxMean_eq [Fintype ι] (f γ : (ι → ℝ) → ℝ) {a b : ι → ℝ} (h : ∀ i, a i < b i) :
    boxMean f γ (fun i => (a i : EReal)) (fun i => (b i : EReal)) =
      (∫ x in Set.Icc a b, γ x * f x) / ∫ x in Set.Icc a b, f x := by
  rw [boxMean, boxMeasure_eq_restrict h]

/-- A box that is a single point gives the value of `γ` there, where the density is positive. -/
theorem boxMean_point [Fintype ι] {f γ : (ι → ℝ) → ℝ} (a : ι → ℝ) (hfa : f a ≠ 0) :
    boxMean f γ (fun i => (a i : EReal)) (fun i => (a i : EReal)) = γ a := by
  have e : boxMeasure (fun i => (a i : EReal)) (fun i => (a i : EReal)) = Measure.dirac a := by
    simp only [boxMeasure, sideMeasure, ↓reduceIte, EReal.toReal_coe]
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [Measure.dirac_apply' _ (hs _), Set.indicator, Pi.one_apply, Finset.prod_boole]
    congr 1
    simp
  rw [boxMean, e, integral_dirac, integral_dirac, mul_div_assoc, div_self hfa, mul_one]

open Classical in
/-- **The bullet of p. 288 with real endpoints** `xᵢ' < xᵢ''`: the density is nonnegative on
a product of intervals that contains both boxes and positive in its interior, and `γ` is
nondecreasing there and integrable against the density. Nothing is assumed about the boxes
themselves, and the density may vanish on the boundary. -/
theorem boxMean_mono_of_pos [Fintype ι] {f γ : (ι → ℝ) → ℝ} {I : ι → Set ℝ}
    (hI : ∀ i, MeasurableSet (I i)) (hf : AffiliatedOn (Set.univ.pi I) f) (hfm : Measurable f)
    (hfn : ∀ x ∈ Set.univ.pi I, 0 ≤ f x)
    (hfpos : ∀ x ∈ Set.univ.pi fun i => interior (I i), 0 < f x)
    (hfi : IntegrableOn f (Set.univ.pi I))
    (hγ : MonotoneOn γ (Set.univ.pi I)) (hγm : Measurable γ)
    (hγi : IntegrableOn (fun x => γ x * f x) (Set.univ.pi I)) {a b a' b' : ι → ℝ}
    (h : ∀ i, a i < b i) (h' : ∀ i, a' i < b' i) (hab : Set.Icc a b ⊆ Set.univ.pi I)
    (hab' : Set.Icc a' b' ⊆ Set.univ.pi I) (ha : a ≤ a') (hb : b ≤ b') :
    (∫ x in Set.Icc a b, γ x * f x) / ∫ x in Set.Icc a b, f x ≤
      (∫ x in Set.Icc a' b', γ x * f x) / ∫ x in Set.Icc a' b', f x := by
  have hL := isSublattice_pi_linearOrder Set.univ I
  have hDm : MeasurableSet (Set.univ.pi I) := .univ_pi hI
  set g := (Set.univ.pi I).indicator f with hg
  have hg0 : ∀ x, 0 ≤ g x := Set.indicator_nonneg hfn
  have e : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I → ∀ x ∈ Set.Icc c d, g x = f x :=
    fun hcd x hx => Set.indicator_of_mem (hcd hx) f
  have pos : ∀ {c d : ι → ℝ}, (∀ i, c i < d i) → Set.Icc c d ⊆ Set.univ.pi I →
      0 < ∫ x in Set.Icc c d, f x := by
    intro c d hcd hsub
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hfn x (hsub hx)) (hfi.mono_set hsub)]
    have hopen : IsOpen (Set.univ.pi fun i => Set.Ioo (c i) (d i)) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hne : (Set.univ.pi fun i => Set.Ioo (c i) (d i)).Nonempty :=
      Set.univ_pi_nonempty_iff.2 fun i => Set.nonempty_Ioo.2 (hcd i)
    refine (hopen.measure_pos volume hne).trans_le (measure_mono fun x hx => ⟨?_, ?_⟩)
    · refine (hfpos x fun i _ => ?_).ne'
      refine interior_maximal (fun t ht => ?_) isOpen_Ioo (hx i trivial)
      have hmem : Function.update c i t ∈ Set.Icc c d := by
        refine ⟨fun k => ?_, fun k => ?_⟩ <;> by_cases hk : k = i
        · subst hk
          simpa using ht.1.le
        · simp [hk]
        · subst hk
          simpa using ht.2.le
        · simpa [hk] using (hcd k).le
      simpa using hsub hmem i trivial
    · exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩
  have key := boxMean_mono (hf.indicator hL hfn)
    (hfm.indicator hDm) hg0 hL hDm (fun x hx => Set.indicator_of_notMem hx f) hγ hγm
    (a := fun i => (a i : EReal)) (b := fun i => (b i : EReal)) (a' := fun i => (a' i : EReal))
    (b' := fun i => (b' i : EReal)) (fun i => isSide_coe (h i).le) (fun i => isSide_coe (h' i).le)
    (fun i => EReal.coe_le_coe_iff.2 (ha i)) (fun i => EReal.coe_le_coe_iff.2 (hb i))
  rw [boxMean_eq _ _ h, boxMean_eq _ _ h', boxMeasure_eq_restrict h, boxMeasure_eq_restrict h']
    at key
  have c1 : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I →
      ∫ x in Set.Icc c d, g x = ∫ x in Set.Icc c d, f x :=
    fun hcd => setIntegral_congr_fun measurableSet_Icc (e hcd)
  have c2 : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I →
      ∫ x in Set.Icc c d, γ x * g x = ∫ x in Set.Icc c d, γ x * f x :=
    fun hcd => setIntegral_congr_fun measurableSet_Icc fun x hx => by
      simp only [e hcd x hx]
  have c3 : ∀ {c d : ι → ℝ}, Set.Icc c d ⊆ Set.univ.pi I →
      IntegrableOn (fun x => γ x * g x) (Set.Icc c d) := fun hcd =>
    (hγi.mono_set hcd).congr_fun (fun x hx => by simp only [e hcd x hx]) measurableSet_Icc
  have := key (c3 hab) (c3 hab') (by rw [← hg, c1 hab]; exact pos h hab)
    (by rw [← hg, c1 hab']; exact pos h' hab')
  rwa [← hg, c1 hab, c1 hab', c2 hab, c2 hab'] at this

/-- The law with density `f`, conditioned on a set `S`: the conditional expectation is the ratio
of integrals. -/
theorem integral_cond_withDensity [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {S : Set α} (hS : MeasurableSet S) (γ : α → ℝ) :
    ∫ x, γ x ∂(ProbabilityTheory.cond (μ.withDensity fun x => ENNReal.ofReal (f x)) S) =
      (∫ x in S, γ x * f x ∂μ) / ∫ x in S, f x ∂μ := by
  have e1 := integral_withDensity_ofReal_eq (μ := μ.restrict S) hfm hf0 γ
  have e2 := integral_withDensity_ofReal_eq (μ := μ.restrict S) hfm hf0 fun _ => 1
  rw [← restrict_withDensity hS] at e1 e2
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at e2
  rw [ProbabilityTheory.cond, integral_smul_measure, e1, ← e2, smul_eq_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]
  simp [measureReal_def]

/-! ### Correlation -/

/-- **Nondecreasing functions of affiliated variables are nonnegatively correlated** (Krishna,
p. 288, and the notes, FKG inequality): for a law with affiliated density `f`,
`E[γ(X)] E[δ(X)] ≤ E[γ(X) δ(X)]`. -/
theorem affiliated_integral_mul_le [Lattice α] [MeasurableSpace α] {μ : Measure α}
    (hμ : AffiliatedLaw μ) {f : α → ℝ} (hf : Affiliated f) (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x ∂μ = 1) {D : Set α} (hD : IsSublattice D)
    (hDm : MeasurableSet D) (hfD : ∀ x, x ∉ D → f x = 0) {γ δ : α → ℝ} (hγ : MonotoneOn γ D)
    (hδ : MonotoneOn δ D) (hγm : Measurable γ) (hδm : Measurable δ)
    (hγi : Integrable (fun x => γ x * f x) μ) (hδi : Integrable (fun x => δ x * f x) μ)
    (hγδ : Integrable (fun x => γ x * δ x * f x) μ) :
    (∫ x, γ x * f x ∂μ) * ∫ x, δ x * f x ∂μ ≤ ∫ x, γ x * δ x * f x ∂μ := by
  have ip : Integrable f μ := not_imp_comm.1 integral_undef (by rw [hf1]; exact one_ne_zero)
  have f1 : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal ip.2
  have hae : ∀ᵐ x ∂(μ.withDensity fun x => ENNReal.ofReal (f x)), x ∈ D := by
    rw [ae_withDensity_iff hfm.ennreal_ofReal]
    refine .of_forall fun x hne => ?_
    by_contra hx
    exact hne (by simp [hfD x hx])
  have := (affiliatedLaw_withDensity hμ hf hfm hf0).integral_mul_integral_le hD hDm hae hγ hδ hγm
    hδm ((integrable_withDensity_ofReal_iff hfm hf0 _).2 hγi)
    ((integrable_withDensity_ofReal_iff hfm hf0 _).2 hδi)
    ((integrable_withDensity_ofReal_iff hfm hf0 _).2 hγδ)
  have mass := integral_withDensity_ofReal_eq (μ := μ) hfm hf0 fun _ => 1
  simp only [integral_const, smul_eq_mul, mul_one, one_mul, hf1] at mass
  simpa only [integral_withDensity_ofReal_eq hfm hf0, mass, mul_one] using this

/-- **Affiliated random variables are nonnegatively correlated** (Krishna, p. 288): if `(X, Y)` has
an affiliated density `f` and finite second moments, then `Cov(X, Y) ≥ 0`. -/
theorem covariance_nonneg_of_affiliated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hXm : Measurable X) (hYm : Measurable Y) {f : ℝ × ℝ → ℝ} (hf : Affiliated f)
    (hfm : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hlaw : P.map (fun ω => (X ω, Y ω)) = volume.withDensity fun p => ENNReal.ofReal (f p)) :
    0 ≤ ProbabilityTheory.covariance X Y P := by
  have hXY : Measurable fun ω => (X ω, Y ω) := hXm.prodMk hYm
  have h1 : AffiliatedLaw (P.map fun ω => (X ω, Y ω)) := by
    rw [hlaw]
    exact affiliatedLaw_withDensity affiliatedLaw_volume_prod hf hfm hf0
  have : IsProbabilityMeasure (P.map fun ω => (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).2 inferInstance
  have m : ∀ g : ℝ × ℝ → ℝ, Measurable g → (Integrable g (P.map fun ω => (X ω, Y ω)) ↔
      Integrable (fun ω => g (X ω, Y ω)) P) := fun g hg =>
    integrable_map_measure hg.aestronglyMeasurable hXY.aemeasurable
  have key := h1.integral_mul_integral_le (S := Set.univ) ⟨supClosed_univ, infClosed_univ⟩ .univ
    (by simp) (γ := Prod.fst) (δ := Prod.snd) (monotone_fst.monotoneOn _)
    (monotone_snd.monotoneOn _) measurable_fst measurable_snd
    ((m _ measurable_fst).2 (hX.integrable one_le_two))
    ((m _ measurable_snd).2 (hY.integrable one_le_two))
    ((m _ (measurable_fst.mul measurable_snd)).2 (hX.integrable_mul hY))
  rw [integral_map hXY.aemeasurable measurable_fst.aestronglyMeasurable,
    integral_map hXY.aemeasurable measurable_snd.aestronglyMeasurable,
    integral_map (f := fun p : ℝ × ℝ => p.1 * p.2) hXY.aemeasurable
      (measurable_fst.mul measurable_snd).aestronglyMeasurable] at key
  rw [ProbabilityTheory.covariance_eq_sub hX hY]
  simp only [probReal_univ, mul_one] at key
  simp only [Pi.mul_apply]
  linarith

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of affiliated densities, and correlation without affiliation

Instances for Krishna, *Auction Theory*, Appendix D, pp. 285-288, including the signal
distributions of Examples 6.1 and 6.2 (pp. 90 and 96).

* `squareDensity`: `(4/5) (1 + x y)` on the unit square, a density that satisfies every hypothesis
  of the results on two variables, with dependent variables.
* `affiliated_sharedNoise`: the density of `X₁ = S₁ + T`, `X₂ = S₂ + T` in Example 6.2.
* `affiliated_antitone_max`: a nonincreasing function of the highest coordinate is affiliated; this
  gives the density of the signals in Example 6.1.
* `affiliated_commonValue`: signals that are independent given a common value `V`, each affiliated
  with `V`, are affiliated (the "mineral rights" model of p. 90).
* `correlation_not_affiliation`: positive correlation does not imply affiliation.
-/

namespace Krishna.Foundations

open MeasureTheory

/-! ### A density on the unit square -/

/-- The unit square. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The unit square is measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

/-- The unit square is a sublattice. -/
theorem isSublattice_unitSquare : IsSublattice unitSquare :=
  isSublattice_prod_set (isSublattice_Icc _ _) (isSublattice_Icc _ _)

/-- Integrals of products over the unit square. -/
theorem integral_unitSquare_mul (g h : ℝ → ℝ) :
    ∫ p in unitSquare, g p.1 * h p.2 = (∫ x in (0 : ℝ)..1, g x) * ∫ y in (0 : ℝ)..1, h y := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_prod_mul g h _ _

/-- Continuous functions are integrable over the unit square. -/
theorem integrableOn_unitSquare {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g unitSquare :=
  hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- The density `(4/5) (1 + x y)` on the unit square, zero elsewhere. -/
noncomputable def squareDensity : ℝ × ℝ → ℝ :=
  unitSquare.indicator fun p => 4 / 5 * (1 + p.1 * p.2)

/-- `squareDensity` is nonnegative. -/
theorem squareDensity_nonneg (p : ℝ × ℝ) : 0 ≤ squareDensity p :=
  Set.indicator_nonneg (fun p hp => by
    have := mul_nonneg hp.1.1 hp.2.1
    positivity) p

/-- `squareDensity` is measurable. -/
theorem measurable_squareDensity : Measurable squareDensity :=
  Measurable.indicator (by fun_prop) measurableSet_unitSquare

/-- `squareDensity` integrates to one. -/
theorem integral_squareDensity : ∫ p, squareDensity p = 1 := by
  rw [squareDensity, integral_indicator measurableSet_unitSquare]
  have e : ∀ p : ℝ × ℝ, 4 / 5 * (1 + p.1 * p.2) =
      (fun _ => (4 / 5 : ℝ)) p.1 * (fun _ => 1) p.2 + (fun x => 4 / 5 * x) p.1 * id p.2 := by
    intro p
    simp only [id]
    ring
  simp only [e]
  rw [integral_add (integrableOn_unitSquare (by fun_prop)) (integrableOn_unitSquare (by fun_prop)),
    integral_unitSquare_mul (fun _ => 4 / 5) fun _ => 1,
    integral_unitSquare_mul (fun x => 4 / 5 * x) id]
  have c : ∫ x in (0 : ℝ)..1, 4 / 5 * x = 2 / 5 := by
    rw [intervalIntegral.integral_const_mul (4 / 5 : ℝ) fun x => x, integral_id]
    norm_num
  rw [c]
  simp only [id, integral_id, intervalIntegral.integral_const]
  norm_num

/-- `squareDensity` is affiliated. -/
theorem affiliated_squareDensity : Affiliated squareDensity := by
  refine AffiliatedOn.indicator ?_ isSublattice_unitSquare fun p hp => ?_
  · refine (Affiliated.const_mul ?_ _).affiliatedOn _ |>.mono subset_rfl |> fun h => h
    exact affiliated_prod_iff.2 fun x x' y y' hx hy => by
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
  · have := mul_nonneg hp.1.1 hp.2.1
    positivity

/-- The variables with density `squareDensity` are dependent: (D.1) is strict at some points. -/
theorem squareDensity_strict : squareDensity (1, 0) * squareDensity (0, 1) <
    squareDensity (0, 0) * squareDensity (1, 1) := by
  have h : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      squareDensity (a, b) = 4 / 5 * (1 + a * b) :=
    fun a ha b hb => Set.indicator_of_mem (show (a, b) ∈ unitSquare from ⟨ha, hb⟩) _
  rw [h 1 (by simp) 0 (by simp), h 0 (by simp) 1 (by simp), h 0 (by simp) 0 (by simp),
    h 1 (by simp) 1 (by simp)]
  norm_num

/-- The slices of `squareDensity` are integrable. -/
theorem integrable_squareDensity_slice (x : ℝ) : Integrable fun y => squareDensity (x, y) := by
  have hm : Measurable fun y => squareDensity (x, y) :=
    measurable_squareDensity.comp measurable_prodMk_left
  refine Integrable.mono' (g := (Set.Icc (0 : ℝ) 1).indicator fun _ => 2)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    hm.aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (squareDensity_nonneg _)]
  by_cases h : (x, y) ∈ unitSquare
  · rw [squareDensity, Set.indicator_of_mem h, Set.indicator_of_mem h.2]
    have h1 := h.1
    have h2 := h.2
    simp only [Set.mem_Icc] at h1 h2
    nlinarith
  · rw [squareDensity, Set.indicator_of_notMem h]
    exact Set.indicator_nonneg (fun _ _ => zero_le_two) y

/-- The marginal density of `squareDensity` is `(4/5) (1 + x / 2)` on `[0, 1]`, so that the
hypotheses of the results on conditional distributions hold for all `x` in `[0, 1]`. -/
theorem condMass_squareDensity {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    condMass squareDensity x = 4 / 5 * (1 + x / 2) := by
  have e : (fun y => squareDensity (x, y)) =
      (Set.Icc (0 : ℝ) 1).indicator fun y => 4 / 5 * (1 + x * y) := by
    funext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, squareDensity,
        Set.indicator_of_mem (show (x, y) ∈ unitSquare from ⟨hx, hy⟩)]
    · rw [Set.indicator_of_notMem hy, squareDensity,
        Set.indicator_of_notMem (show (x, y) ∉ unitSquare from fun h => hy h.2)]
  rw [condMass, e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num
  ring

/-- All the comparisons hold for this density, with nothing left to assume: the conditional
distribution function falls and the conditional mean rises with the conditioning variable. -/
theorem squareDensity_comparisons {x x' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x') (hx' : x' ≤ 1) :
    (∀ y, condCdf squareDensity x' y ≤ condCdf squareDensity x y) ∧
      condMean squareDensity id x ≤ condMean squareDensity id x' := by
  have m : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) 1 → 0 < condMass squareDensity z := fun {z} hz => by
    rw [condMass_squareDensity hz]
    linarith [hz.1]
  have h1 := m ⟨hx, hxx.trans hx'⟩
  have h2 := m ⟨hx.trans hxx, hx'⟩
  have i : ∀ z, Integrable fun y => y * squareDensity (z, y) := by
    intro z
    refine (integrable_squareDensity_slice z).mono'
      (measurable_id.mul (measurable_squareDensity.comp
        measurable_prodMk_left)).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (squareDensity_nonneg _)]
    by_cases h : (z, y) ∈ unitSquare
    · refine mul_le_of_le_one_left (squareDensity_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.2.1], h.2.2⟩
    · simp [squareDensity, h]
  exact ⟨condCdf_antitone affiliated_squareDensity squareDensity_nonneg hxx
      (integrable_squareDensity_slice _) (integrable_squareDensity_slice _) h1 h2,
    condMean_id_mono affiliated_squareDensity measurable_squareDensity squareDensity_nonneg hxx
      (i _) (i _) h1 h2⟩

/-- The same function of two variables as a function on `ℝ²` in coordinates. -/
theorem affiliated_one_add_mul : AffiliatedOn (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
    fun x => 1 + x 0 * x 1 := by
  have h : Affiliated fun p : ℝ × ℝ => 1 + p.1 * p.2 :=
    affiliated_prod_iff.2 fun x x' y y' hx hy => by
      nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)]
  exact (h.comp (φ := fun x : Fin 2 → ℝ => (x 0, x 1)) (fun _ _ => rfl)
    fun _ _ => rfl).affiliatedOn _

/-- (D.2) holds for `1 + x₁ x₂` on the open square: an instance of `equation_D_2_iff`. -/
theorem crossDeriv_one_add_mul_nonneg :
    ∀ x ∈ Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1, ∀ i j, i ≠ j →
      0 ≤ crossDeriv (fun x : Fin 2 → ℝ => Real.log (1 + x 0 * x 1)) i j x := by
  refine (equation_D_2_iff (fun _ => isOpen_Ioo) (fun _ => Set.ordConnected_Ioo)
    (fun x hx => ?_) (ContDiff.contDiffOn (by fun_prop))).1
    (affiliated_one_add_mul.mono (Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self))
  have := mul_pos (hx 0 trivial).1 (hx 1 trivial).1
  linarith

/-- An instance of the result on boxes with nothing left to assume: for the density proportional
to `1 + x₁ x₂` on the unit square, the mean of `x₁ + x₂` given a box is nondecreasing in all four
endpoints. -/
theorem boxMean_one_add_mul {a b a' b' : Fin 2 → ℝ} (h : ∀ i, a i < b i) (h' : ∀ i, a' i < b' i)
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, b' i ≤ 1) (ha : a ≤ a') (hb : b ≤ b') :
    (∫ x in Set.Icc a b, (x 0 + x 1) * (1 + x 0 * x 1)) / ∫ x in Set.Icc a b, (1 + x 0 * x 1) ≤
      (∫ x in Set.Icc a' b', (x 0 + x 1) * (1 + x 0 * x 1)) /
        ∫ x in Set.Icc a' b', (1 + x 0 * x 1) := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine boxMean_mono_of_pos (I := fun _ => Set.Icc (0 : ℝ) 1) (f := fun x => 1 + x 0 * x 1)
    (γ := fun x => x 0 + x 1) (fun _ => measurableSet_Icc) affiliated_one_add_mul (by fun_prop)
    (fun x hx => ?_) (fun x hx => ?_) (ContinuousOn.integrableOn_compact hc (by fun_prop))
    (fun x _ y _ hxy => add_le_add (hxy 0) (hxy 1)) (by fun_prop)
    (ContinuousOn.integrableOn_compact hc (by fun_prop)) h h' (fun x hx i _ => ?_)
    (fun x hx i _ => ?_) ha hb
  · have := mul_nonneg (hx 0 trivial).1 (hx 1 trivial).1
    linarith
  · have := mul_nonneg (interior_subset (hx 0 trivial)).1 (interior_subset (hx 1 trivial)).1
    linarith
  · exact ⟨(h0 i).trans (hx.1 i), (hx.2 i).trans ((hb i).trans (h1 i))⟩
  · exact ⟨(h0 i).trans ((ha i).trans (hx.1 i)), (hx.2 i).trans (h1 i)⟩

/-! ### The signals of Examples 6.1 and 6.2 -/

/-- The points `((x₁, x₂), t)` with `0 ≤ t ≤ 1` and `0 ≤ xᵢ - t ≤ 1`, the support of
`(S₁ + T, S₂ + T, T)` for `S₁, S₂, T` in the unit interval. -/
def sharedNoiseSet : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ q.2 ≤ q.1.1 ∧ q.1.1 ≤ q.2 + 1 ∧ q.2 ≤ q.1.2 ∧ q.1.2 ≤ q.2 + 1}

/-- The support is a sublattice. -/
theorem isSublattice_sharedNoiseSet : IsSublattice sharedNoiseSet := by
  constructor
  · rintro ⟨⟨a, b⟩, t⟩ ⟨h1, h2, h3, h4, h5, h6⟩ ⟨⟨a', b'⟩, t'⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    simp only at *
    refine ⟨le_sup_of_le_left h1, sup_le h2 k2, sup_le_sup h3 k3, ?_, sup_le_sup h5 k5, ?_⟩
    · exact sup_le (h4.trans (by gcongr; exact le_sup_left))
        (k4.trans (by gcongr; exact le_sup_right))
    · exact sup_le (h6.trans (by gcongr; exact le_sup_left))
        (k6.trans (by gcongr; exact le_sup_right))
  · rintro ⟨⟨a, b⟩, t⟩ ⟨h1, h2, h3, h4, h5, h6⟩ ⟨⟨a', b'⟩, t'⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    simp only at *
    refine ⟨le_inf h1 k1, inf_le_of_left_le h2, inf_le_inf h3 k3, ?_, inf_le_inf h5 k5, ?_⟩
    · change min a a' ≤ min t t' + 1
      rw [← min_add_add_right]
      exact min_le_min h4 k4
    · change min b b' ≤ min t t' + 1
      rw [← min_add_add_right]
      exact min_le_min h6 k6

/-- The joint density of `X₁ = S₁ + T` and `X₂ = S₂ + T` in Example 6.2 (Krishna, p. 96), with
`S₁, S₂, T` independent and uniform on `[0, 1]`: the integral of the joint density with `T` over the
values of `T`, which is the length of the interval of `t` with `0 ≤ t ≤ 1` and
`0 ≤ xᵢ - t ≤ 1`. -/
noncomputable def sharedNoiseDensity (p : ℝ × ℝ) : ℝ :=
  max (min 1 (min p.1 p.2) - max 0 (max (p.1 - 1) (p.2 - 1))) 0

/-- `sharedNoiseDensity` is the marginal of the uniform density on `sharedNoiseSet`. -/
theorem sharedNoiseDensity_eq (p : ℝ × ℝ) : sharedNoiseDensity p =
    ∫ t, sharedNoiseSet.indicator (fun _ => (1 : ℝ)) (p, t) := by
  have e : (fun t => sharedNoiseSet.indicator (fun _ => (1 : ℝ)) (p, t)) =
      (Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2))).indicator fun _ => 1 := by
    funext t
    have : (p, t) ∈ sharedNoiseSet ↔
        t ∈ Set.Icc (max 0 (max (p.1 - 1) (p.2 - 1))) (min 1 (min p.1 p.2)) := by
      simp only [sharedNoiseSet, Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff,
        sub_le_iff_le_add]
      tauto
    by_cases h : (p, t) ∈ sharedNoiseSet
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (this.2 h')]
  rw [e, integral_indicator measurableSet_Icc]
  simp [sharedNoiseDensity, measureReal_def, ENNReal.toReal_ofReal']

/-- **The signals of Example 6.2 are affiliated** (Krishna, p. 96, claimed there without
calculation). -/
theorem affiliated_sharedNoise : Affiliated sharedNoiseDensity := by
  have hm : MeasurableSet sharedNoiseSet := by
    have : sharedNoiseSet = {q | 0 ≤ q.2} ∩ ({q | q.2 ≤ 1} ∩ ({q | q.2 ≤ q.1.1} ∩
        ({q | q.1.1 ≤ q.2 + 1} ∩ ({q | q.2 ≤ q.1.2} ∩ {q | q.1.2 ≤ q.2 + 1})))) := rfl
    rw [this]
    refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))) <;>
      exact measurableSet_le (by fun_prop) (by fun_prop)
  have hfm : Measurable (sharedNoiseSet.indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator hm
  have h0 : ∀ q, 0 ≤ sharedNoiseSet.indicator (fun _ => (1 : ℝ)) q :=
    Set.indicator_nonneg fun _ _ => zero_le_one
  have h := (affiliated_indicator_one isSublattice_sharedNoiseSet).integral_right
    (affiliatedLaw_of_linearOrder (volume : Measure ℝ)) hfm h0 fun p => by
      refine Integrable.mono' (g := (Set.Icc (0 : ℝ) 1).indicator fun _ => 1)
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
        (hfm.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (h0 _)]
      by_cases ht : (p, t) ∈ sharedNoiseSet
      · rw [Set.indicator_of_mem ht,
          Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.1⟩)]
      · rw [Set.indicator_of_notMem ht]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  convert h using 1
  funext p
  exact sharedNoiseDensity_eq p

/-- **A nonincreasing function of the highest signal is affiliated.** If `h ≥ 0` is nonincreasing
on `C`, then `x ↦ h (max x₁, ..., xₙ)` satisfies (D.1) for vectors with coordinates in `C`. -/
theorem affiliated_antitone_max {ι : Type*} [Fintype ι] [Nonempty ι] {C : Set ℝ} {h : ℝ → ℝ}
    (hh : AntitoneOn h C) (h0 : ∀ z ∈ C, 0 ≤ h z) :
    AffiliatedOn (Set.univ.pi fun _ : ι => C)
      fun x => h (Finset.univ.sup' Finset.univ_nonempty x) := by
  have mem : ∀ x ∈ Set.univ.pi fun _ : ι => C,
      Finset.univ.sup' Finset.univ_nonempty x ∈ C := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) x
    rw [hi]
    exact hx i trivial
  have hL : IsSublattice (Set.univ.pi fun _ : ι => C) := isSublattice_pi_linearOrder _ _
  have main : ∀ x ∈ Set.univ.pi fun _ : ι => C, ∀ y ∈ Set.univ.pi fun _ : ι => C,
      Finset.univ.sup' Finset.univ_nonempty x ≤ Finset.univ.sup' Finset.univ_nonempty y →
      h (Finset.univ.sup' Finset.univ_nonempty x) * h (Finset.univ.sup' Finset.univ_nonempty y) ≤
        h (Finset.univ.sup' Finset.univ_nonempty (x ⊔ y)) *
          h (Finset.univ.sup' Finset.univ_nonempty (x ⊓ y)) := by
    intro x hx y hy hxy
    have e1 : Finset.univ.sup' Finset.univ_nonempty (x ⊔ y) =
        Finset.univ.sup' Finset.univ_nonempty y := by
      refine le_antisymm (Finset.sup'_le _ _ fun i hi => sup_le ?_ ?_)
        (Finset.sup'_mono_fun fun i _ => le_sup_right)
      · exact (Finset.le_sup' x hi).trans hxy
      · exact Finset.le_sup' y hi
    have e2 : Finset.univ.sup' Finset.univ_nonempty (x ⊓ y) ≤
        Finset.univ.sup' Finset.univ_nonempty x :=
      Finset.sup'_mono_fun fun i _ => inf_le_left
    rw [e1, mul_comm]
    exact mul_le_mul_of_nonneg_left (hh (mem _ (hL.infClosed hx hy)) (mem x hx) e2)
      (h0 _ (mem y hy))
  intro x hx y hy
  rcases le_total (Finset.univ.sup' Finset.univ_nonempty x)
    (Finset.univ.sup' Finset.univ_nonempty y) with hxy | hxy
  · exact main x hx y hy hxy
  · have := main y hy x hx hxy
    rw [sup_comm, inf_comm]
    linarith

/-- **The signals of Example 6.1 are affiliated** (Krishna, p. 90): their joint density is
`(4 - z²) / (16 z²)` with `z = max (x₁, x₂, x₃)`, for signals in `(0, 2]`. -/
theorem affiliated_mineralRights : AffiliatedOn (Set.univ.pi fun _ : Fin 3 => Set.Ioc (0 : ℝ) 2)
    fun x => (4 - (Finset.univ.sup' Finset.univ_nonempty x) ^ 2) /
      (16 * (Finset.univ.sup' Finset.univ_nonempty x) ^ 2) := by
  refine affiliated_antitone_max (h := fun z => (4 - z ^ 2) / (16 * z ^ 2)) ?_ ?_
  · intro z hz w hw hzw
    have h1 := pow_pos hz.1 2
    have h2 := pow_le_pow_left₀ hz.1.le hzw 2
    simp only
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (h1.trans_le h2)) (mul_pos (by norm_num) h1)]
    nlinarith
  · intro z hz
    have h2 := pow_le_pow_left₀ hz.1.le hz.2 2
    exact div_nonneg (by linarith) (by positivity)

/-- **Signals that are independent given a common value** (the mineral rights model, Krishna,
p. 90). If `V` has density `g` and given `V = v` the signals are independent with densities
`h i (· , v)`, each affiliated in `(xᵢ, v)`, then the signals have an affiliated joint density. -/
theorem affiliated_commonValue {ι : Type*} [Fintype ι] {g : ℝ → ℝ} {h : ι → ℝ × ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (hh : ∀ i, Affiliated (h i))
    (hhm : ∀ i, Measurable (h i)) (hh0 : ∀ i p, 0 ≤ h i p)
    (hi : ∀ x : ι → ℝ, Integrable fun v => g v * ∏ i, h i (x i, v)) :
    Affiliated fun x : ι → ℝ => ∫ v, g v * ∏ i, h i (x i, v) := by
  have h1 : Affiliated fun q : (ι → ℝ) × ℝ => g q.2 * ∏ i, h i (q.1 i, q.2) := by
    refine Affiliated.mul ((affiliated_of_linearOrder g).comp (φ := Prod.snd) (fun _ _ => rfl)
      fun _ _ => rfl) (affiliated_finset_prod _ (fun i _ => (hh i).comp
        (φ := fun q : (ι → ℝ) × ℝ => (q.1 i, q.2)) (fun _ _ => rfl) fun _ _ => rfl)
        fun i _ _ => hh0 i _) (fun _ => hg0 _) fun _ => Finset.prod_nonneg fun i _ => hh0 i _
  refine h1.integral_right (affiliatedLaw_of_linearOrder (volume : Measure ℝ)) ?_
    (fun _ => mul_nonneg (hg0 _) (Finset.prod_nonneg fun i _ => hh0 i _)) hi
  refine (hg.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (hhm i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

/-! ### Correlation without affiliation -/

/-- **Positive correlation does not imply affiliation** (Krishna, p. 87, calls affiliation a strong
form of positive correlation). On the unit square take the density `1 + φ x * φ y` with
`φ t = -5/6 + 3 t - 2 t²`, which is not monotone and has mean zero. The two variables are uniform
on `[0, 1]` and have covariance `(1/12)²`, but the density is not affiliated. -/
theorem correlation_not_affiliation : ∃ f : ℝ × ℝ → ℝ, (∀ p, 0 ≤ f p) ∧ Measurable f ∧
    (∀ p, p ∉ unitSquare → f p = 0) ∧ ∫ p, f p = 1 ∧
    (∫ p, p.1 * f p) * (∫ p, p.2 * f p) < ∫ p, p.1 * p.2 * f p ∧ ¬Affiliated f := by
  set φ : ℝ → ℝ := fun t => -5 / 6 + 3 * t - 2 * t ^ 2 with hφ
  have hφc : Continuous φ := by fun_prop
  have i0 : ∫ t in (0 : ℝ)..1, φ t = 0 := by
    simp only [hφ]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_id,
      intervalIntegral.integral_const]
    norm_num
  have i1 : ∫ t in (0 : ℝ)..1, t * φ t = 1 / 12 := by
    have e : ∀ t : ℝ, t * φ t = -5 / 6 * t + 3 * t ^ 2 - 2 * t ^ 3 := fun t => by
      simp only [hφ]
      ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow, integral_id]
    norm_num
  set f : ℝ × ℝ → ℝ := unitSquare.indicator fun p => 1 + φ p.1 * φ p.2 with hf
  -- integrals against products
  have key : ∀ g h : ℝ → ℝ, Continuous g → Continuous h → ∫ p, g p.1 * h p.2 * f p =
      (∫ x in (0 : ℝ)..1, g x) * (∫ y in (0 : ℝ)..1, h y) +
        (∫ x in (0 : ℝ)..1, g x * φ x) * ∫ y in (0 : ℝ)..1, h y * φ y := by
    intro g h hg hh
    have e : (fun p : ℝ × ℝ => g p.1 * h p.2 * f p) = unitSquare.indicator fun p =>
        g p.1 * h p.2 + (fun x => g x * φ x) p.1 * (fun y => h y * φ y) p.2 := by
      funext p
      by_cases hp : p ∈ unitSquare
      · rw [hf, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        ring
      · rw [hf, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
    rw [e, integral_indicator measurableSet_unitSquare, integral_add
      (integrableOn_unitSquare (by fun_prop)) (integrableOn_unitSquare (by fun_prop)),
      integral_unitSquare_mul g h,
      integral_unitSquare_mul (fun x => g x * φ x) fun y => h y * φ y]
  have c1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have c2 : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by rw [integral_id]; norm_num
  have k0 := key (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  have k1 := key (fun x => x) (fun _ => 1) continuous_id continuous_const
  have k2 := key (fun _ => 1) (fun x => x) continuous_const continuous_id
  have k3 := key (fun x => x) (fun x => x) continuous_id continuous_id
  simp only [one_mul, mul_one, c1, c2, i0, i1] at k0 k1 k2 k3
  have val : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, f (a, b) = 1 + φ a * φ b :=
    fun a ha b hb => Set.indicator_of_mem (show (a, b) ∈ unitSquare from ⟨ha, hb⟩) _
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ 1 := by
    intro t ht
    simp only [hφ, abs_le]
    constructor <;> nlinarith [ht.1, ht.2, sq_nonneg (t - 3 / 4), mul_nonneg ht.1
      (sub_nonneg.2 ht.2)]
  refine ⟨f, Set.indicator_nonneg fun p hp => ?_, ?_, fun p hp => Set.indicator_of_notMem hp _,
    ?_, ?_, fun h => ?_⟩
  · have h1 := abs_le.1 (hb _ hp.1)
    have h2 := abs_le.1 (hb _ hp.2)
    nlinarith [mul_nonneg (neg_le_iff_add_nonneg.1 h1.1) (neg_le_iff_add_nonneg.1 h2.1),
      mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2)]
  · exact Measurable.indicator (by fun_prop) measurableSet_unitSquare
  · rw [k0]
    norm_num
  · rw [k1, k2, k3]
    norm_num
  · have := affiliated_prod_iff.1 h 0 (3 / 4) (3 / 4) 1 (by norm_num) (by norm_num)
    rw [val _ (by norm_num) _ (by norm_num), val _ (by norm_num) _ (by norm_num),
      val _ (by norm_num) _ (by norm_num), val _ (by norm_num) _ (by norm_num)] at this
    simp only [hφ] at this
    norm_num at this

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Games of incomplete information

Krishna, *Auction Theory*, Appendix F, pp. 295-298.

* `SignalStructure X`: a common prior on signal profiles `x ∈ ×_j X_j` (any measurable spaces),
  and for each player `i` and signal `t` the conditional law of the profile given `X_i = t`.
  `IncompleteGame A X` adds payoffs `u_i(a, x)`. A strategy is a function `X_i → A_i`.
* Dominance, dominant and undominated strategies, dominant strategy equilibrium, with the book's
  requirement of a strict inequality somewhere (`Dominates`, `IsDominant`, `IsUndominated`).
* Bayesian-Nash equilibrium (F.1), ex ante optimality (F.2), `equation_F_2` ((F.1) implies (F.2)),
  and the almost-sure converse `equation_F_1_ae`.
* Ex post equilibrium: Nash equilibrium of `G(x)` for every `x`, robustness to the prior, and the
  inclusions between the three sets of equilibria.
* `SignalStructure.indep`: independent signals; `exists_signalStructure`: any prior on standard
  Borel signal spaces has conditional laws.

Choices the book leaves open:

1. (F.1) is required for *every* `x_i`, so it depends on the version of the conditional law at
   signals of probability zero. The version is part of the structure, and each `post i t` is
   concentrated on profiles with `x_i = t`.
2. Expected payoffs are Bochner integrals, which are `0` for functions that are not integrable.
   Results that compare expectations assume that the payoffs involved are integrable.
3. The converse needs measurable deviations: the interim payoff of every action must be
   approximated by actions from one countable set. This holds if `A_i` is countable, or if interim
   payoffs are continuous in the action.
-/

namespace Krishna.Foundations

open MeasureTheory

/-! ### Games -/

/-- Krishna, p. 295: a game consists of players `ι`, action sets `A i`, and payoffs
`u_i : ×_j A_j → ℝ`. This is MWG's normal form. -/
abbrev Game (ι : Type*) (A : ι → Type*) := MWG.NoncooperativeGames.NormalForm ι A

variable {ι : Type*} [DecidableEq ι] {A X : ι → Type*}

/-- Krishna, p. 295: a Nash equilibrium of a game. This is MWG's definition. -/
abbrev IsNash (G : Game ι A) (a : ∀ i, A i) : Prop :=
  MWG.SimultaneousMoveGames.IsNashEquilibrium G a

/-- **Nash equilibrium** (Krishna, p. 295): `u_i(a*) ≥ u_i(a_i, a*_{-i})` for all `i` and
`a_i`. -/
theorem isNash_iff (G : Game ι A) (a : ∀ i, A i) :
    IsNash G a ↔ ∀ i (b : A i), G.payoff i (Function.update a i b) ≤ G.payoff i a := Iff.rfl

/-! ### Signals and games of incomplete information -/

variable [∀ i, MeasurableSpace (X i)]

variable (P : Measure (∀ j, X j)) (i : ι) (K : ProbabilityTheory.Kernel (X i) (∀ j, X j)) in
/-- `K` is a version of the conditional law of the signal profile given player `i`'s signal under
the prior `P`: given the signal `t`, the profile has `x_i = t`, and averaging `K` over the law of
`X_i` gives back `P`. -/
structure IsPosterior : Prop where
  markov : ProbabilityTheory.IsMarkovKernel K
  own : ∀ t, ∀ᵐ x ∂(K t), x i = t
  average : (P.map fun x => x i).bind K = P

variable (X) in
/-- The informational part of a game of incomplete information (Krishna, pp. 295-296): the
distribution of the signals `X = (X_i)`, and the conditional law of `X` given `X_i = t`. -/
structure SignalStructure where
  prior : Measure (∀ j, X j)
  prior_prob : IsProbabilityMeasure prior
  post : ∀ i, ProbabilityTheory.Kernel (X i) (∀ j, X j)
  post_spec : ∀ i, IsPosterior prior i (post i)

variable (A X) in
/-- **Game of incomplete information** (Krishna, p. 295): players `ι`, action sets `A i`, signal
sets `X i`, payoffs `u_i(a, x)`, and a distribution of the signals. -/
structure IncompleteGame where
  signals : SignalStructure X
  payoff : ι → (∀ j, A j) → (∀ j, X j) → ℝ

omit [DecidableEq ι] [∀ i, MeasurableSpace (X i)] in
/-- Krishna, p. 296: the actions `α(x) = (α_i(x_i))_i` played at the signal profile `x` under the
strategies `α_i : X_i → A_i`. -/
def playAt (α : ∀ i, X i → A i) (x : ∀ j, X j) : ∀ j, A j := fun j => α j (x j)

omit [∀ i, MeasurableSpace (X i)] in
/-- When player `i` switches to `α'`, only his action changes. -/
theorem playAt_update (α : ∀ i, X i → A i) (i : ι) (α' : X i → A i) (x : ∀ j, X j) :
    playAt (Function.update α i α') x = Function.update (playAt α x) i (α' (x i)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [playAt]
  · simp [playAt, Function.update_of_ne hj]

omit [∀ i, MeasurableSpace (X i)] in
/-- Playing one's own strategy. -/
theorem playAt_update_self (α : ∀ i, X i → A i) (i : ι) (x : ∀ j, X j) :
    Function.update (playAt α x) i (α i (x i)) = playAt α x :=
  Function.update_eq_self i (playAt α x)

omit [DecidableEq ι] in
/-- The law of iterated expectations: conditional expectations given `X_i` exist and average to
the unconditional expectation. -/
theorem IsPosterior.integral_eq {P : Measure (∀ j, X j)} {i : ι}
    {K : ProbabilityTheory.Kernel (X i) (∀ j, X j)} (hK : IsPosterior P i K)
    {h : (∀ j, X j) → ℝ} (hh : Integrable h P) :
    Integrable (fun t => ∫ x, h x ∂(K t)) (P.map fun x => x i) ∧
      ∫ x, h x ∂P = ∫ t, ∫ x, h x ∂(K t) ∂(P.map fun x => x i) := by
  have := hK.markov
  have hh' : Integrable h ((P.map fun x => x i).bind K) := by rwa [hK.average]
  refine ⟨?_, ?_⟩
  · have h2 := hh'
    rw [Measure.comp_eq_comp_const_apply] at h2
    simpa using h2.integral_comp
  · conv_lhs => rw [← hK.average]
    have h2 := hh'
    rw [Measure.comp_eq_comp_const_apply] at h2 ⊢
    simpa using ProbabilityTheory.Kernel.integral_comp h2

namespace IncompleteGame

variable (G : IncompleteGame A X)

omit [DecidableEq ι] in
/-- The distribution of the signals. -/
abbrev prior : Measure (∀ j, X j) := G.signals.prior

omit [DecidableEq ι] in
/-- The conditional law of the signal profile given player `i`'s signal. -/
abbrev post (i : ι) : ProbabilityTheory.Kernel (X i) (∀ j, X j) := G.signals.post i

omit [DecidableEq ι] in
/-- The prior is a probability measure. -/
theorem prior_prob : IsProbabilityMeasure G.prior := G.signals.prior_prob

omit [DecidableEq ι] in
/-- `G.post i` is a version of the conditional law given player `i`'s signal. -/
theorem post_spec (i : ι) : IsPosterior G.prior i (G.post i) := G.signals.post_spec i

/-- Krishna, p. 297: the game `G(x)` with payoffs `u_i(·, x)`, in which the signals `x` are
known. -/
def gameAt (x : ∀ j, X j) : Game ι A where
  payoff i a := G.payoff i a x

/-- The payoff of player `i` at the signals `x` if he plays `a` and the others follow `α`. -/
def devPayoff (α : ∀ i, X i → A i) (i : ι) (a : A i) (x : ∀ j, X j) : ℝ :=
  G.payoff i (Function.update (playAt α x) i a) x

/-- **Interim expected payoff** (Krishna, (F.1), p. 296): `E[u_i(a, α_{-i}(X_{-i}), X) | X_i = t]`,
player `i`'s expected payoff from the action `a` when his signal is `t` and the others follow
`α`. -/
noncomputable def interim (α : ∀ i, X i → A i) (i : ι) (t : X i) (a : A i) : ℝ :=
  ∫ x, G.devPayoff α i a x ∂(G.post i t)

/-- **Ex ante expected payoff** (Krishna, (F.2), p. 296): `E[u_i(α(X), X)]`. -/
noncomputable def exAnte (α : ∀ i, X i → A i) (i : ι) : ℝ :=
  ∫ x, G.payoff i (playAt α x) x ∂G.prior

/-- **Bayesian-Nash equilibrium** (Krishna, (F.1), p. 296): for every player `i`, every signal `t`
and every action `a`, `E[u_i(α(X), X) | X_i = t] ≥ E[u_i(a, α_{-i}(X_{-i}), X) | X_i = t]`. -/
def IsBNE (α : ∀ i, X i → A i) : Prop :=
  ∀ i (t : X i) (a : A i), G.interim α i t a ≤ G.interim α i t (α i t)

/-- (F.1) for the signals `t ∈ T i` only. It is used when signals are modelled as real numbers but
the book's signal space is an interval such as `[0, ω]`. -/
def IsBNEOn (T : ∀ i, Set (X i)) (α : ∀ i, X i → A i) : Prop :=
  ∀ i, ∀ t ∈ T i, ∀ a : A i, G.interim α i t a ≤ G.interim α i t (α i t)

/-- A Bayesian-Nash equilibrium satisfies (F.1) on every set of signals. -/
theorem isBNE_iff_isBNEOn_univ (α : ∀ i, X i → A i) :
    G.IsBNE α ↔ G.IsBNEOn (fun _ => Set.univ) α :=
  ⟨fun h i t _ a => h i t a, fun h i t a => h i t (Set.mem_univ t) a⟩

/-- **Ex ante optimality** (Krishna, (F.2), p. 296): no player gains in ex ante expected payoff by
another strategy. Alternative strategies are those whose expected payoff exists. -/
def IsExAnteEq (α : ∀ i, X i → A i) : Prop :=
  ∀ i (α' : X i → A i),
    Integrable (fun x => G.payoff i (playAt (Function.update α i α') x) x) G.prior →
      G.exAnte (Function.update α i α') i ≤ G.exAnte α i

/-- The interim payoff of every action exists when the others follow `α`. -/
def InterimIntegrable (α : ∀ i, X i → A i) : Prop :=
  ∀ i (t : X i) (a : A i), Integrable (G.devPayoff α i a) (G.post i t)

/-! ### Interim and ex ante payoffs -/

/-- Given the signal `t`, only the action at `t` matters. -/
theorem interim_eq (α : ∀ i, X i → A i) (i : ι) (α' : X i → A i) (t : X i) :
    G.interim α i t (α' t) =
      ∫ x, G.payoff i (playAt (Function.update α i α') x) x ∂(G.post i t) := by
  refine integral_congr_ae ?_
  filter_upwards [(G.post_spec i).own t] with x hx
  rw [devPayoff, playAt_update, hx]

/-- The interim payoff in equilibrium is `E[u_i(α(X), X) | X_i = t]`. -/
theorem interim_self (α : ∀ i, X i → A i) (i : ι) (t : X i) :
    G.interim α i t (α i t) = ∫ x, G.payoff i (playAt α x) x ∂(G.post i t) := by
  rw [interim_eq, Function.update_eq_self]

/-- Averaging interim payoffs over the signal gives the ex ante payoff. -/
theorem exAnte_update_eq (α : ∀ i, X i → A i) (i : ι) (α' : X i → A i)
    (h : Integrable (fun x => G.payoff i (playAt (Function.update α i α') x) x) G.prior) :
    Integrable (fun t => G.interim α i t (α' t)) (G.prior.map fun x => x i) ∧
      G.exAnte (Function.update α i α') i =
        ∫ t, G.interim α i t (α' t) ∂(G.prior.map fun x => x i) := by
  simp only [interim_eq]
  exact (G.post_spec i).integral_eq h

/-- (F.1) implies (F.2) if (F.1) holds on sets of signals that have probability one. -/
theorem equation_F_2_on {T : ∀ i, Set (X i)} {α : ∀ i, X i → A i} (h : G.IsBNEOn T α)
    (hT : ∀ i, ∀ᵐ t ∂(G.prior.map fun x => x i), t ∈ T i)
    (hα : ∀ i, Integrable (fun x => G.payoff i (playAt α x) x) G.prior) : G.IsExAnteEq α := by
  intro i α' hα'
  have h1 := G.exAnte_update_eq α i α' hα'
  have h2 := G.exAnte_update_eq α i (α i) (by rw [Function.update_eq_self]; exact hα i)
  rw [Function.update_eq_self] at h2
  rw [h1.2, h2.2]
  exact integral_mono_ae h1.1 h2.1 ((hT i).mono fun t ht => h i t ht (α' t))

/-- **(F.1) implies (F.2)** (Krishna, p. 296): a Bayesian-Nash equilibrium is optimal ex ante. -/
theorem equation_F_2 {α : ∀ i, X i → A i} (h : G.IsBNE α)
    (hα : ∀ i, Integrable (fun x => G.payoff i (playAt α x) x) G.prior) : G.IsExAnteEq α :=
  G.equation_F_2_on ((G.isBNE_iff_isBNEOn_univ α).1 h)
    (fun _ => Filter.Eventually.of_forall fun t => Set.mem_univ t) hα

/-- One deviation: if `α` is optimal ex ante, a fixed action `d` is no better than `α i t` at almost
every signal `t`. -/
theorem interim_le_ae_of_isExAnteEq {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior) (d : A i)
    (hd : Integrable (G.devPayoff α i d) G.prior) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), G.interim α i t d ≤ G.interim α i t (α i t) := by
  classical
  have hpost := G.post_spec i
  have hset : ∀ (s : Set (X i)) (g : (∀ j, X j) → ℝ), MeasurableSet s → Integrable g G.prior →
      ∫ t in s, ∫ x, g x ∂(G.post i t) ∂(G.prior.map fun x => x i) =
        ∫ x in (fun x : ∀ j, X j => x i) ⁻¹' s, g x ∂G.prior := by
    intro s g hs hg
    have hsm : MeasurableSet ((fun x : ∀ j, X j => x i) ⁻¹' s) := measurable_pi_apply i hs
    rw [← integral_indicator hsm, (hpost.integral_eq (hg.indicator hsm)).2,
      ← integral_indicator hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ s
    · simp only [Set.indicator_of_mem ht]
      refine integral_congr_ae ?_
      filter_upwards [hpost.own t] with x hx
      rw [Set.indicator_of_mem]
      simpa [hx] using ht
    · simp only [Set.indicator_of_notMem ht]
      refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hpost.own t] with x hx
      rw [Set.indicator_of_notMem]
      · rfl
      · simpa [hx] using ht
  simp only [interim_self]
  refine ae_le_of_forall_setIntegral_le (hpost.integral_eq hd).1 (hpost.integral_eq hα).1
    fun s hs _ => ?_
  simp only [interim]
  rw [hset s _ hs hd, hset s _ hs hα]
  have hsm : MeasurableSet ((fun x : ∀ j, X j => x i) ⁻¹' s) := measurable_pi_apply i hs
  -- deviate to `d` at the signals in `s`
  have hdev : (fun x => G.payoff i (playAt (Function.update α i (s.piecewise (fun _ => d) (α i)))
      x) x) = ((fun x : ∀ j, X j => x i) ⁻¹' s).piecewise (G.devPayoff α i d)
        (fun x => G.payoff i (playAt α x) x) := by
    funext x
    rw [playAt_update]
    by_cases hx : x i ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hx,
        Set.piecewise_eq_of_mem _ _ _ (show x ∈ (fun x : ∀ j, X j => x i) ⁻¹' s from hx)]
      rfl
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx,
        Set.piecewise_eq_of_notMem _ _ _ (show x ∉ (fun x : ∀ j, X j => x i) ⁻¹' s from hx),
        playAt_update_self]
  have hle := h i (s.piecewise (fun _ => d) (α i)) (by
    rw [hdev]; exact Integrable.piecewise hsm hd.integrableOn hα.integrableOn)
  rw [exAnte, exAnte, hdev, integral_piecewise hsm hd.integrableOn hα.integrableOn,
    ← integral_add_compl hsm hα] at hle
  linarith

/-- **(F.2) implies (F.1) almost surely** (Krishna, p. 296): if `α` is optimal ex ante, then (F.1)
can fail only for signals `t` of player `i` in a set of probability zero.

The exceptional set must serve all actions at once, so the interim payoff of every action is
assumed to be approximated by that of actions in one countable set `D`, almost surely. -/
theorem equation_F_1_ae {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior) {D : Set (A i)}
    (hD : D.Countable) (hint : ∀ d ∈ D, Integrable (G.devPayoff α i d) G.prior)
    (happrox : ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, ∀ ε > 0, ∃ d ∈ D,
      G.interim α i t a - ε ≤ G.interim α i t d) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, G.interim α i t a ≤ G.interim α i t (α i t) := by
  have hall : ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ d ∈ D,
      G.interim α i t d ≤ G.interim α i t (α i t) :=
    (ae_ball_iff hD).2 fun d hd => G.interim_le_ae_of_isExAnteEq h i hα d (hint d hd)
  filter_upwards [hall, happrox] with t ht hap a
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d, hd, hle⟩ := hap a ε hε
  linarith [ht d hd]

/-- The almost-sure converse when player `i` has countably many actions. -/
theorem equation_F_1_ae_countable {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    [Countable (A i)] (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior)
    (hint : ∀ d, Integrable (G.devPayoff α i d) G.prior) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, G.interim α i t a ≤ G.interim α i t (α i t) :=
  G.equation_F_1_ae h i hα (Set.countable_univ) (fun d _ => hint d)
    (Filter.Eventually.of_forall fun _ a _ hε => ⟨a, Set.mem_univ a, sub_le_self _ hε.le⟩)

/-- The almost-sure converse when the actions form a separable space and interim payoffs are
continuous in the action. -/
theorem equation_F_1_ae_continuous {α : ∀ i, X i → A i} (h : G.IsExAnteEq α) (i : ι)
    [TopologicalSpace (A i)] [TopologicalSpace.SeparableSpace (A i)]
    (hα : Integrable (fun x => G.payoff i (playAt α x) x) G.prior)
    (hint : ∀ d, Integrable (G.devPayoff α i d) G.prior)
    (hcont : ∀ᵐ t ∂(G.prior.map fun x => x i), Continuous (G.interim α i t)) :
    ∀ᵐ t ∂(G.prior.map fun x => x i), ∀ a, G.interim α i t a ≤ G.interim α i t (α i t) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (A i)
  refine G.equation_F_1_ae h i hα hDc (fun d _ => hint d) ?_
  filter_upwards [hcont] with t ht a ε hε
  obtain ⟨d, hdD, hd⟩ := hDd.exists_mem_open (isOpen_lt continuous_const ht)
    ⟨a, sub_lt_self (G.interim α i t a) hε⟩
  exact ⟨d, hdD, le_of_lt hd⟩

/-! ### Dominant strategies -/

/-- **Dominance** (Krishna, p. 296): `α` (weakly) dominates `α'` if for all signals `x` and all
actions `a_{-i}` of the others it does at least as well, and strictly better for some `x` and
`a_{-i}`. The coordinate `a i` of the profile `a` is irrelevant. -/
def Dominates (i : ι) (α α' : X i → A i) : Prop :=
  (∀ x a, G.payoff i (Function.update a i (α' (x i))) x ≤
      G.payoff i (Function.update a i (α (x i))) x) ∧
    ∃ x a, G.payoff i (Function.update a i (α' (x i))) x <
      G.payoff i (Function.update a i (α (x i))) x

/-- **Dominant strategy** (Krishna, p. 296): it dominates every other strategy. -/
def IsDominant (i : ι) (α : X i → A i) : Prop := ∀ α', α' ≠ α → G.Dominates i α α'

/-- **Dominant strategy equilibrium** (Krishna, p. 296): every player's strategy is dominant. -/
def IsDominantEq (α : ∀ i, X i → A i) : Prop := ∀ i, G.IsDominant i (α i)

/-- **Undominated strategy** (Krishna, p. 296): no strategy dominates it. -/
def IsUndominated (i : ι) (α : X i → A i) : Prop := ¬ ∃ α', G.Dominates i α' α

/-- A strategy that is optimal whatever the signals and the others' actions. Unlike the book's
dominance this does not require a strict inequality anywhere. -/
def IsAlwaysOptimal (i : ι) (α : X i → A i) : Prop :=
  ∀ x a (b : A i), G.payoff i (Function.update a i b) x ≤
    G.payoff i (Function.update a i (α (x i))) x

variable {G}

/-- A dominant strategy is optimal whatever the signals and the others' actions. -/
theorem IsDominant.isAlwaysOptimal {i : ι} {α : X i → A i} (h : G.IsDominant i α) :
    G.IsAlwaysOptimal i α := by
  classical
  intro x a b
  by_cases hb : b = α (x i)
  · rw [hb]
  · have hne : Function.update α (x i) b ≠ α := fun h' => hb (by
      have := congrFun h' (x i)
      rwa [Function.update_self] at this)
    have := (h _ hne).1 x a
    rwa [Function.update_self] at this

/-- The book's dominant strategies are the always-optimal ones that are not payoff equivalent to any
other strategy. -/
theorem isDominant_iff {i : ι} {α : X i → A i} :
    G.IsDominant i α ↔ G.IsAlwaysOptimal i α ∧ ∀ α', α' ≠ α →
      ∃ x a, G.payoff i (Function.update a i (α' (x i))) x ≠
        G.payoff i (Function.update a i (α (x i))) x := by
  constructor
  · intro h
    refine ⟨h.isAlwaysOptimal, fun α' hα' => ?_⟩
    obtain ⟨x, a, hlt⟩ := (h α' hα').2
    exact ⟨x, a, hlt.ne⟩
  · rintro ⟨h, hne⟩ α' hα'
    obtain ⟨x, a, hxa⟩ := hne α' hα'
    exact ⟨fun x a => h x a _, x, a, (h x a _).lt_of_ne hxa⟩

/-- Two strategies cannot dominate each other. -/
theorem Dominates.asymm {i : ι} {α α' : X i → A i} (h : G.Dominates i α α') :
    ¬ G.Dominates i α' α := by
  rintro ⟨h1, -⟩
  obtain ⟨x, a, hlt⟩ := h.2
  exact absurd (h1 x a) (not_le.2 hlt)

/-- A player has at most one dominant strategy. -/
theorem IsDominant.unique {i : ι} {α α' : X i → A i} (h : G.IsDominant i α)
    (h' : G.IsDominant i α') : α = α' := by
  by_contra hne
  exact (h α' (Ne.symm hne)).asymm (h' α hne)

/-- An always-optimal strategy is undominated. -/
theorem IsAlwaysOptimal.isUndominated {i : ι} {α : X i → A i} (h : G.IsAlwaysOptimal i α) :
    G.IsUndominated i α := by
  rintro ⟨α', -, x, a, hlt⟩
  exact absurd (h x a (α' (x i))) (not_le.2 hlt)

/-- A dominant strategy is undominated. -/
theorem IsDominant.isUndominated {i : ι} {α : X i → A i} (h : G.IsDominant i α) :
    G.IsUndominated i α := h.isAlwaysOptimal.isUndominated

/-! ### Ex post equilibria -/

variable (G) in
/-- The no-regret property (Krishna, p. 297): for all `x`, `α_i(x_i)` is optimal for `i` against
`α_{-i}(x_{-i})` even if he knows all the signals. -/
def NoRegret (α : ∀ i, X i → A i) : Prop :=
  ∀ i x (a : A i), G.payoff i (Function.update (playAt α x) i a) x ≤ G.payoff i (playAt α x) x

variable (G) in
/-- **Ex post equilibrium** (Krishna, p. 297): a Bayesian-Nash equilibrium without regret. -/
def IsExPost (α : ∀ i, X i → A i) : Prop := G.IsBNE α ∧ G.NoRegret α

variable (G) in
/-- **Undominated equilibrium** (Krishna, p. 297): a Bayesian-Nash equilibrium in undominated
strategies. -/
def IsUndominatedEq (α : ∀ i, X i → A i) : Prop :=
  G.IsBNE α ∧ ∀ i, G.IsUndominated i (α i)

/-- Krishna, p. 297: no regret means that for every `x` the actions `α(x)` are a Nash equilibrium
of the game `G(x)`. -/
theorem claim_F_a {α : ∀ i, X i → A i} :
    G.NoRegret α ↔ ∀ x, IsNash (G.gameAt x) (playAt α x) :=
  ⟨fun h x i a => h i x a, fun h i x a => h x i a⟩

/-- A profile without regret is a Bayesian-Nash equilibrium, and so an ex post equilibrium, provided
interim payoffs exist. -/
theorem NoRegret.isExPost {α : ∀ i, X i → A i} (h : G.NoRegret α)
    (hint : G.InterimIntegrable α) : G.IsExPost α := by
  refine ⟨fun i t a => ?_, h⟩
  refine integral_mono_ae (hint i t a) (hint i t (α i t)) ?_
  filter_upwards [(G.post_spec i).own t] with x hx
  have := h i x a
  rwa [← playAt_update_self α i x, hx, Function.update_idem] at this

/-- **Robustness** (Krishna, p. 297): an ex post equilibrium remains one when the signals have
another distribution `S`, provided interim payoffs exist under `S`. -/
theorem claim_F_b {α : ∀ i, X i → A i} (h : G.IsExPost α) (S : SignalStructure X)
    (hint : InterimIntegrable ⟨S, G.payoff⟩ α) : IsExPost ⟨S, G.payoff⟩ α :=
  NoRegret.isExPost (G := ⟨S, G.payoff⟩) h.2 hint

/-- If every player's strategy is optimal whatever the others do, there is no regret. -/
theorem noRegret_of_isAlwaysOptimal {α : ∀ i, X i → A i}
    (h : ∀ i, G.IsAlwaysOptimal i (α i)) : G.NoRegret α := by
  intro i x a
  have := h i x (playAt α x) a
  rwa [playAt_update_self] at this

/-- **Every dominant strategy equilibrium is an ex post equilibrium** (Krishna, p. 297), provided
interim payoffs exist. The strict inequality in the definition of dominance is not used. -/
theorem claim_F_c {α : ∀ i, X i → A i} (h : G.IsDominantEq α) (hint : G.InterimIntegrable α) :
    G.IsExPost α :=
  (noRegret_of_isAlwaysOptimal fun i => (h i).isAlwaysOptimal).isExPost hint

/-- Krishna, p. 297: every ex post equilibrium is a Bayesian-Nash equilibrium. -/
theorem claim_F_d {α : ∀ i, X i → A i} (h : G.IsExPost α) : G.IsBNE α := h.1

/-- A dominant strategy equilibrium is an undominated equilibrium. -/
theorem IsDominantEq.isUndominatedEq {α : ∀ i, X i → A i} (h : G.IsDominantEq α)
    (hint : G.InterimIntegrable α) : G.IsUndominatedEq α :=
  ⟨(claim_F_c h hint).1, fun i => (h i).isUndominated⟩

/-- Interim payoffs exist if payoffs are bounded and measurable and strategies are measurable. -/
theorem interimIntegrable_of_bounded [∀ i, MeasurableSpace (A i)] {α : ∀ i, X i → A i}
    (hα : ∀ i, Measurable (α i))
    (hu : ∀ i, Measurable fun p : (∀ j, A j) × (∀ j, X j) => G.payoff i p.1 p.2) {C : ℝ}
    (hC : ∀ i a x, |G.payoff i a x| ≤ C) : G.InterimIntegrable α := by
  intro i t a
  have := (G.post_spec i).markov
  have hplay : Measurable fun x : ∀ j, X j => playAt α x :=
    measurable_pi_iff.2 fun j => (hα j).comp (measurable_pi_apply j)
  have hm : Measurable (G.devPayoff α i a) :=
    (hu i).comp ((measurable_update_left.comp hplay).prodMk measurable_id)
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC i _ _)

/-- With finitely many signals all expected payoffs exist. -/
theorem interimIntegrable_of_finite [Finite ι] [∀ i, Finite (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (α : ∀ i, X i → A i) : G.InterimIntegrable α := by
  intro i t a
  have := (G.post_spec i).markov
  exact Integrable.of_finite

variable (G) in
/-- **The chain of inclusions** (Krishna, p. 297), when payoffs exist for every profile (here:
finitely many signals; in general see `claim_F_c`): dominant strategy equilibria are ex post
equilibria, and these are Bayesian-Nash equilibria. -/
theorem claim_F_e [Finite ι] [∀ i, Finite (X i)] [∀ i, MeasurableSingletonClass (X i)] :
    {α | G.IsDominantEq α} ⊆ {α | G.IsExPost α} ∧ {α | G.IsExPost α} ⊆ {α | G.IsBNE α} :=
  ⟨fun α h => claim_F_c h (interimIntegrable_of_finite α), fun _ h => h.1⟩

/-! ### Interim dominance -/

variable (G) in
/-- **Interim dominance** (Krishna, p. 298): `α` is never worse than `α'` in interim expected
payoff, whatever strategies `β` the others use, and strictly better against some `β`. -/
def InterimDominates (i : ι) (α α' : X i → A i) : Prop :=
  (∀ (β : ∀ j, X j → A j) t, G.interim β i t (α' t) ≤ G.interim β i t (α t)) ∧
    ∃ (β : ∀ j, X j → A j) (t : X i), G.interim β i t (α' t) < G.interim β i t (α t)

/-- Krishna, p. 298, with finitely many signals: dominance implies interim dominance if the strict
inequality occurs at a profile that has positive probability given the player's own signal. -/
theorem claim_F_f [Finite ι] [∀ i, Finite (X i)] [∀ i, MeasurableSingletonClass (X i)] {i : ι}
    {α α' : X i → A i} (h : G.Dominates i α α')
    (hpos : ∃ x a, G.payoff i (Function.update a i (α' (x i))) x <
      G.payoff i (Function.update a i (α (x i))) x ∧ G.post i (x i) {x} ≠ 0) :
    G.InterimDominates i α α' := by
  have hint : ∀ β : ∀ j, X j → A j, G.InterimIntegrable β := fun β =>
    interimIntegrable_of_finite β
  have hle : ∀ (β : ∀ j, X j → A j) t, ∀ᵐ x ∂(G.post i t),
      G.devPayoff β i (α' t) x ≤ G.devPayoff β i (α t) x := by
    intro β t
    filter_upwards [(G.post_spec i).own t] with x hx
    have := h.1 x (playAt β x)
    rwa [hx] at this
  refine ⟨fun β t => integral_mono_ae (hint β i t _) (hint β i t _) (hle β t), ?_⟩
  obtain ⟨x, a, hlt, hx⟩ := hpos
  refine ⟨fun j _ => a j, x i, ?_⟩
  refine (integral_mono_ae (hint _ i _ _) (hint _ i _ _) (hle _ _)).lt_of_ne fun heq => ?_
  have hae := (integral_eq_iff_of_ae_le (hint _ i _ _) (hint _ i _ _) (hle _ _)).1 heq
  refine hx (measure_mono_null (fun y hy => ?_) (ae_iff.1 hae))
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact hlt.ne

end IncompleteGame

/-! ### Existence of signal structures -/

omit [DecidableEq ι] in
/-- For any prior on standard Borel signal spaces, conditional laws of the signals given each
player's own signal exist, concentrated on `x_i = t` for *every* `t`. -/
theorem exists_signalStructure [Countable ι] [∀ i, StandardBorelSpace (X i)]
    (P : Measure (∀ j, X j)) (hP : IsProbabilityMeasure P) :
    ∃ S : SignalStructure X, S.prior = P := by
  classical
  have hne : Nonempty (∀ j, X j) := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)
  have x₀ := hne.some
  have key : ∀ i, ∃ K : ProbabilityTheory.Kernel (X i) (∀ j, X j), IsPosterior P i K := by
    intro i
    have hi : Measurable fun x : ∀ j, X j => x i := measurable_pi_apply i
    set K₀ := ProbabilityTheory.condDistrib id (fun x : ∀ j, X j => x i) P with hK₀
    have hcomp : (P.map fun x => x i).compProd K₀ = P.map fun x => (x i, x) :=
      ProbabilityTheory.compProd_map_condDistrib hi.aemeasurable aemeasurable_id
    have hdiag : MeasurableSet {p : X i × (∀ j, X j) | p.2 i = p.1} :=
      measurableSet_eq_fun (hi.comp measurable_snd) measurable_fst
    have hown : ∀ᵐ t ∂(P.map fun x => x i), ∀ᵐ x ∂(K₀ t), x i = t := by
      refine Measure.ae_ae_of_ae_compProd 
        (p := fun p : X i × (∀ j, X j) => p.2 i = p.1) ?_
      have hpair : Measurable fun x : ∀ j, X j => (x i, x) := hi.prodMk measurable_id
      rw [hcomp, ae_map_iff hpair.aemeasurable hdiag]
      exact Filter.Eventually.of_forall fun x => rfl
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hown)
    have hdirac : Measurable fun t : X i => Function.update x₀ i t := measurable_update x₀
    let K := ProbabilityTheory.Kernel.piecewise hNm.compl K₀
      (ProbabilityTheory.Kernel.deterministic _ hdirac)
    have hKin : ∀ t ∉ N, K t = K₀ t := fun t ht => by
      simp only [K, ProbabilityTheory.Kernel.piecewise_apply, Set.mem_compl_iff, ht,
        not_false_eq_true, ↓reduceIte]
    have hKout : ∀ t ∈ N, K t = Measure.dirac (Function.update x₀ i t) := fun t ht => by
      simp only [K, ProbabilityTheory.Kernel.piecewise_apply, Set.mem_compl_iff, ht,
        not_true_eq_false, ↓reduceIte, ProbabilityTheory.Kernel.deterministic_apply]
    refine ⟨K, inferInstance, fun t => ?_, ?_⟩
    · by_cases ht : t ∈ N
      · rw [hKout t ht, ae_dirac_iff (measurableSet_eq_fun hi measurable_const)]
        exact Function.update_self i t x₀
      · rw [hKin t ht]
        by_contra hcon
        exact ht (hN hcon)
    · have hae : K =ᵐ[P.map fun x => x i] K₀ := by
        have : ∀ᵐ t ∂(P.map fun x => x i), t ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
        filter_upwards [this] with t ht using hKin t ht
      rw [Measure.bind_congr_right hae, ← Measure.snd_compProd, hcomp, Measure.snd,
        Measure.map_map measurable_snd
          (hi.prodMk measurable_id : Measurable fun x : ∀ j, X j => (x i, x))]
      exact Measure.map_id
  choose K hK using key
  exact ⟨⟨P, hP, K, hK⟩, rfl⟩

/-! ### Independent signals -/

/-- With independent signals, player `i` with signal `t` believes that the others' signals have
their prior laws: draw a profile and replace its `i`-th coordinate by `t`. -/
noncomputable def indepPost [Fintype ι] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) : ProbabilityTheory.Kernel (X i) (∀ j, X j) where
  toFun t := (Measure.pi μ).map fun x => Function.update x i t
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm : Measurable fun p : X i × (∀ j, X j) => Function.update p.2 i p.1 :=
      measurable_update'.comp measurable_swap
    have : ∀ t : X i, (Measure.pi μ).map (fun x => Function.update x i t) s =
        Measure.pi μ (Prod.mk t ⁻¹' ((fun p : X i × (∀ j, X j) =>
          Function.update p.2 i p.1) ⁻¹' s)) := fun t => by
      rw [Measure.map_apply measurable_update_left hs]
      rfl
    simp only [this]
    exact measurable_measure_prodMk_left (hm hs)

/-- The belief of player `i` with signal `t` under independent signals. -/
theorem indepPost_apply [Fintype ι] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) (t : X i) :
    indepPost μ i t = (Measure.pi μ).map fun x => Function.update x i t := rfl

/-- The beliefs under independent signals are conditional laws of the product prior. -/
theorem isPosterior_indepPost [Fintype ι] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    IsPosterior (Measure.pi μ) i (indepPost μ i) := by
  refine ⟨⟨fun t => ?_⟩, fun t => ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff measurable_update_left.aemeasurable).2 inferInstance
  · have hs : MeasurableSet {x : ∀ j, X j | x i = t} :=
      measurable_pi_apply i (measurableSet_singleton t)
    rw [indepPost_apply, ae_map_iff measurable_update_left.aemeasurable hs]
    exact Filter.Eventually.of_forall fun x => Function.update_self i t x
  · rw [(measurePreserving_eval μ i).map_eq]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (indepPost μ i).aemeasurable]
    have hbox : ∀ t, indepPost μ i t (Set.univ.pi s) =
        (s i).indicator (fun _ => ∏ j ∈ Finset.univ.erase i, μ j (s j)) t := by
      intro t
      rw [indepPost_apply, Measure.map_apply measurable_update_left (MeasurableSet.univ_pi hs)]
      by_cases ht : t ∈ s i
      · have hset : (fun x : ∀ j, X j => Function.update x i t) ⁻¹' Set.univ.pi s =
            Set.univ.pi (Function.update s i Set.univ) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_univ_pi]
          refine forall_congr' fun j => ?_
          by_cases hj : j = i
          · subst hj; simp [ht]
          · simp [Function.update_of_ne hj]
        rw [hset, Measure.pi_pi, Set.indicator_of_mem ht,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, measure_univ,
          one_mul]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · rw [Set.indicator_of_notMem ht]
        refine measure_mono_null (fun x hx => ?_) measure_empty
        exact absurd (by simpa using hx i (Set.mem_univ i)) ht
    simp only [hbox]
    rw [lintegral_indicator_const (hs i), mul_comm, Finset.mul_prod_erase _ (fun j => μ j (s j))
      (Finset.mem_univ i)]

/-- **Independent signals**: player `i`'s signal has the law `μ i`, and the signals are
independent. -/
noncomputable def SignalStructure.indep [Fintype ι] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] : SignalStructure X where
  prior := Measure.pi μ
  prior_prob := inferInstance
  post := indepPost μ
  post_spec := isPosterior_indepPost μ

variable (ι) in
/-- Independent signals drawn from one distribution `F` with density `f` on `[0, ω]`, the
informational part of the symmetric private values model. -/
noncomputable def iidSignals [Fintype ι] (D : ValueDist) :
    SignalStructure fun _ : ι => ℝ :=
  have := D.isProbabilityMeasure_law
  SignalStructure.indep fun _ : ι => D.law

/-- With independent signals the interim payoff of player `i` with signal `t` integrates over the
others' signals with their prior laws. -/
theorem IncompleteGame.interim_indep [Fintype ι] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (u : ι → (∀ j, A j) → (∀ j, X j) → ℝ) (α : ∀ i, X i → A i) (i : ι) (t : X i) (a : A i)
    (hm : Measurable fun x => u i (Function.update (playAt α x) i a) x) :
    IncompleteGame.interim ⟨SignalStructure.indep μ, u⟩ α i t a =
      ∫ x, u i (Function.update (playAt α x) i a) (Function.update x i t) ∂(Measure.pi μ) := by
  refine (integral_map measurable_update_left.aemeasurable hm.aestronglyMeasurable).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hplay : Function.update (playAt α (Function.update x i t)) i a =
      Function.update (playAt α x) i a := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, playAt]
  change u i (Function.update (playAt α (Function.update x i t)) i a) _ = _
  rw [hplay]

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Affiliated signals: order statistics, stochastic orders, and beliefs

Krishna, *Auction Theory*, Appendix D, pp. 285-288, joined to Appendices A, B, C and F, in the form
used in Chapters 6-8.

* **Order statistics.** `orderStats` is a decreasing sort, so the joint laws of one bidder's
  signal and the order statistics of the others' signals have the densities of
  `AffiliationOrderStatistics`. The bidder is `i : ι`, the others are `{j // j ≠ i}`, and the joint
  density `f` on `ι → ℝ` is symmetric. `reindexDensity e f` is `f` with the bidders numbered by `e`;
  any numbering gives the same result.
* **Stochastic orders.** `condValueDist` is the conditional distribution of `Y` given `X = x` as a
  `ValueDist`, and `condValueDist_likelihoodRatioDominates` the order of Appendix B. The conditional
  objects of `JointDist` agree with those of Appendix D.
* **Beliefs.** `densitySignals f` is the `SignalStructure` with joint density `f`. For every signal
  `t` with positive marginal density, expectations given `X i = t` are integrals against the
  conditional density (`integral_densitySignals_post`), the highest signal of the others has the
  density `g(· | t)` (`map_orderStat_one_densitySignals_post`), and with affiliated signals
  interim expectations of nondecreasing functions are nondecreasing in `t`.
-/

namespace Krishna.Foundations

open MeasureTheory
open scoped ENNReal

/-! ### Order statistics of all the variables but one -/

/-- The vector of order statistics lists the coordinates in decreasing order. -/
theorem isDecreasingSort_orderStats (m : ℕ) :
    IsDecreasingSort (orderStats m : (Fin m → ℝ) → Fin m → ℝ) := by
  intro y
  obtain ⟨h, e, he⟩ := exists_orderStat_rearrangement (Fintype.card_fin m) y
  exact ⟨h, e, funext he⟩

/-- A joint density that does not depend on the order of its arguments (Krishna, pp. 88 and
286). -/
def SymmetricDensity {ι : Type*} (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι) x, f (fun j => x (σ j)) = f x

/-- The joint density with the variables numbered by `e`. -/
def reindexDensity {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) (f : (ι → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  f fun j => z (e.symm j)

/-- Renumbering preserves affiliation. -/
theorem Affiliated.reindexDensity {ι : Type*} {n : ℕ} {f : (ι → ℝ) → ℝ} (hf : Affiliated f)
    (e : Fin n ≃ ι) : Affiliated (reindexDensity e f) :=
  hf.comp (φ := fun (z : Fin n → ℝ) j => z (e.symm j)) (fun _ _ => rfl) fun _ _ => rfl

/-- Renumbering preserves measurability. -/
theorem measurable_reindexDensity {ι : Type*} {n : ℕ} {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (e : Fin n ≃ ι) : Measurable (reindexDensity e f) :=
  hf.comp (measurable_pi_iff.2 fun j => measurable_pi_apply (e.symm j))

/-- A renumbered symmetric density is symmetric. -/
theorem SymmetricDensity.reindexDensity {ι : Type*} {n : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : SymmetricDensity f) (e : Fin n ≃ ι) : SymmetricDensity (reindexDensity e f) := by
  intro σ z
  have := hf ((e.symm.trans σ).trans e) fun j => z (e.symm j)
  simpa [Krishna.Foundations.reindexDensity] using this

/-- A symmetric density of `m + 1` variables is symmetric in the last `m`. -/
theorem SymmetricDensity.fin_cons {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : SymmetricDensity f)
    (σ : Equiv.Perm (Fin m)) (x : ℝ) (y : Fin m → ℝ) :
    f (Fin.cons x (y ∘ σ)) = f (Fin.cons x y) := by
  rw [← hf (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons x y)]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · simp

/-- The profile in which bidder `i` has the signal `p.1` and the others the signals `p.2`. -/
def joinSignal {ι : Type*} [DecidableEq ι] (i : ι) (p : ℝ × ({j // j ≠ i} → ℝ)) (j : ι) : ℝ :=
  if h : j = i then p.1 else p.2 ⟨j, h⟩

/-- Bidder `i`'s own signal in the joined profile. -/
@[simp] theorem joinSignal_self {ι : Type*} [DecidableEq ι] (i : ι)
    (p : ℝ × ({j // j ≠ i} → ℝ)) : joinSignal i p i = p.1 := by
  simp [joinSignal]

/-- The others' signals in the joined profile. -/
@[simp] theorem joinSignal_others {ι : Type*} [DecidableEq ι] (i : ι)
    (p : ℝ × ({j // j ≠ i} → ℝ)) (j : {j // j ≠ i}) : joinSignal i p j = p.2 j := by
  simp [joinSignal, j.2]

/-- Splitting a profile and joining it again changes nothing. -/
theorem joinSignal_split {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    joinSignal i (x i, fun j : {j // j ≠ i} => x j) = x := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [joinSignal, h]

/-- Joining signals is measurable. -/
theorem measurable_joinSignal {ι : Type*} [DecidableEq ι] (i : ι) :
    Measurable (joinSignal i) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · simp only [joinSignal, h, ↓reduceDIte]
    exact measurable_fst
  · simp only [joinSignal, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd

/-- The joint density as a function of bidder `i`'s signal and the vector of the others'
signals. -/
def ownOthersDensity {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι)
    (p : ℝ × ({j // j ≠ i} → ℝ)) : ℝ :=
  f (joinSignal i p)

/-- Splitting off one variable preserves affiliation. -/
theorem Affiliated.ownOthersDensity {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Affiliated f) (i : ι) : Affiliated (ownOthersDensity f i) := by
  refine hf.comp (φ := joinSignal i) (fun x y => ?_) fun x y => ?_
  all_goals
    ext j
    by_cases h : j = i <;> simp [joinSignal, h]

/-- Splitting off one variable preserves measurability. -/
theorem measurable_ownOthersDensity {ι : Type*} [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) : Measurable (ownOthersDensity f i) :=
  hf.comp (measurable_joinSignal i)

/-- For a symmetric density all numberings of the bidders agree: bidder `i` can be put first, and
the others numbered by any `d`. -/
theorem SymmetricDensity.reindexDensity_cons {ι : Type*} [DecidableEq ι] {m : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : SymmetricDensity f) (e : Fin (m + 1) ≃ ι) (i : ι)
    (d : Fin m ≃ {j // j ≠ i}) (t : ℝ) (y : {j // j ≠ i} → ℝ) :
    Krishna.Foundations.reindexDensity e f (Fin.cons t fun k => y (d k)) =
      ownOthersDensity f i (t, y) := by
  have hbij : Function.Bijective (Fin.cons i fun k => (d k : ι) : Fin (m + 1) → ι) := by
    constructor
    · intro a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simp
      · intro h
        exact absurd h.symm (by simpa using (d b).2)
      · intro h
        exact absurd h (by simpa using (d a).2)
      · intro h
        have h' : d a = d b := Subtype.ext (by simpa using h)
        rw [d.injective h']
    · intro j
      by_cases h : j = i
      · exact ⟨0, by simp [h]⟩
      · exact ⟨(d.symm ⟨j, h⟩).succ, by simp⟩
  let e' := Equiv.ofBijective _ hbij
  have h0 : e' 0 = i := rfl
  have hs : ∀ k, e' (Fin.succ k) = d k := fun _ => rfl
  rw [Krishna.Foundations.reindexDensity, ownOthersDensity,
    ← hf (e.symm.trans e') (joinSignal i (t, y))]
  congr 1
  funext j
  simp only [Equiv.trans_apply]
  refine Fin.cases ?_ (fun k => ?_) (e.symm j)
  · rw [h0]
    simp
  · rw [hs]
    simp

/-- The law with density `g ∘ T`, for a measure preserving `T`, is carried by `T` to the law with
density `g`. -/
theorem map_withDensity_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity fun x => g (T x)).map T = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs, hT.setLIntegral_comp_preimage hs hg]

/-- The joint law of one bidder's signal and the vector of the others' signals. -/
theorem map_ownOthers_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x : ι → ℝ => (x i, fun j : {j // j ≠ i} => x j)) =
      volume.withDensity fun p => ENNReal.ofReal (ownOthersDensity f i p) := by
  have h := map_withDensity_of_measurePreserving
    (measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i)
    (measurable_ownOthersDensity hf i).ennreal_ofReal
  simp only [ownOthersDensity, joinSignal_split] at h
  exact h

/-- **The density of `X₁, Y₁, ..., Yₙ₋₁`** (Krishna, p. 286), with the order statistics of
Appendix C. -/
theorem map_orderStats_tail_withDensity {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Measurable f)
    (hs : SymmetricDensity f) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x 0, orderStats m (Fin.tail x))) =
      volume.withDensity fun p => ENNReal.ofReal (orderStatDensity f p) :=
  map_orderStat_withDensity hf hs.fin_cons (isDecreasingSort_orderStats m)

/-- Numbering the others preserves Lebesgue measure. -/
theorem measurePreserving_renumber {κ : Type*} [Fintype κ] {m : ℕ} (d : Fin m ≃ κ) :
    MeasurePreserving (fun (y : κ → ℝ) k => y (d k)) volume volume :=
  volume_preserving_arrowCongr' d.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)

/-- **The joint density of bidder `i`'s signal and the order statistics of the others' signals**
(Krishna, pp. 88 and 286), for a symmetric joint density of `m + 1` signals. The result does not
depend on `i` or on the numbering `e`. -/
theorem map_orderStats_others_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hs : SymmetricDensity f) (e : Fin (m + 1) ≃ ι) (i : ι) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x i, orderStats m fun j : {j // j ≠ i} => x j)) =
      volume.withDensity fun p =>
        ENNReal.ofReal (orderStatDensity (reindexDensity e f) p) := by
  have hcard : Fintype.card {j // j ≠ i} = m := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  let d : Fin m ≃ {j // j ≠ i} := (Fintype.equivFinOfCardEq hcard).symm
  set g := reindexDensity e f with hg
  have hgm : Measurable g := measurable_reindexDensity hf e
  -- number the others
  have hT : MeasurePreserving (fun x : ι → ℝ =>
      (Fin.cons (x i) fun k => x (d k) : Fin (m + 1) → ℝ)) volume volume := by
    have h1 := measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i
    have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_renumber d)
    have h3 : MeasurePreserving (fun p : ℝ × (Fin m → ℝ) =>
        (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ)) (volume.prod volume) volume := by
      have := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      convert this using 1
      funext p
      exact (Fin.insertNth_zero' p.1 p.2).symm
    exact h3.comp (h2.comp h1)
  have hfg : ∀ x : ι → ℝ, f x = g (Fin.cons (x i) fun k => x (d k)) := by
    intro x
    rw [hg, hs.reindexDensity_cons e i d (x i) fun j => x j, ownOthersDensity, joinSignal_split]
  have h4 := map_withDensity_of_measurePreserving hT hgm.ennreal_ofReal
  simp only [← hfg] at h4
  have hso := (isDecreasingSort_orderStats m).measurable
  have hS : Measurable fun x : Fin (m + 1) → ℝ => (x 0, orderStats m (Fin.tail x)) :=
    (measurable_pi_apply 0).prodMk (hso.comp
      (measurable_pi_iff.2 fun j => measurable_pi_apply j.succ))
  rw [← map_orderStats_tail_withDensity hgm (hs.reindexDensity e), ← h4,
    Measure.map_map hS hT.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, Fin.cons_zero, Fin.tail_cons]
  refine Prod.ext rfl (funext fun k => ?_)
  exact (orderStat_comp_equiv d (k + 1) fun j : {j // j ≠ i} => x j).symm

/-- **The signal of bidder `i` and the order statistics of the others are affiliated**
(Krishna, pp. 88 and 286): the density in `map_orderStats_others_withDensity` satisfies (D.1). -/
theorem affiliated_orderStats_others {ι : Type*} {m : ℕ} {f : (ι → ℝ) → ℝ} (hf : Affiliated f)
    (hf0 : ∀ x, 0 ≤ f x) (e : Fin (m + 1) ≃ ι) :
    Affiliated (orderStatDensity (reindexDensity e f)) :=
  affiliated_orderStatDensity (hf.reindexDensity e) fun _ => hf0 _

/-! ### The highest signal of the others, for one given signal -/

/-- The density of `(X₁, Y₁)` is nonnegative. -/
theorem firstOrderStatDensity_nonneg {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (p : ℝ × ℝ) : 0 ≤ firstOrderStatDensity f p :=
  integral_nonneg fun _ => orderStatDensity_nonneg hf0 _

/-- The density of `(X₁, Y₁)` is measurable. -/
theorem measurable_firstOrderStatDensity {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ}
    (hf : Measurable f) : Measurable (firstOrderStatDensity f) :=
  ((measurable_orderStatDensity_blocks hf).stronglyMeasurable.integral_prod_right').measurable

/-- Folding for one given value `x` of the first variable: integrals of functions of the highest
of the others are integrals against `firstOrderStatDensity f (x, ·)`. -/
theorem lintegral_orderStat_one_slice {k : ℕ} {f : (Fin (k + 2) → ℝ) → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hs : SymmetricDensity f) {x : ℝ}
    (hi : Integrable fun y : Fin (k + 1) → ℝ => f (Fin.cons x y)) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (f (Fin.cons x y)) * h (orderStat 1 y) =
      ∫⁻ t, ENNReal.ofReal (firstOrderStatDensity f (x, t)) * h t := by
  have hso := isDecreasingSort_orderStats (k + 1)
  have h1 : ∀ y : Fin (k + 1) → ℝ, orderStat 1 y = orderStats (k + 1) y 0 := fun y => by
    simp [orderStats]
  have hfx : Measurable fun y : Fin (k + 1) → ℝ => ENNReal.ofReal (f (Fin.cons x y)) :=
    (hf.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)).ennreal_ofReal
  have hG : Measurable fun y : Fin (k + 1) → ℝ => ENNReal.ofReal (orderStatDensity f (x, y)) :=
    ((measurable_orderStatDensity hf).comp measurable_prodMk_left).ennreal_ofReal
  have hm : Measurable fun y : Fin (k + 1) → ℝ =>
      ENNReal.ofReal (f (Fin.cons x y)) * h (orderStats (k + 1) y 0) :=
    hfx.mul (hh.comp ((measurable_pi_apply 0).comp hso.measurable))
  have hA := measurableSet_antitone (k + 1)
  -- fold a function of the sorted vector
  have fold : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (f (Fin.cons x y)) * φ (orderStats (k + 1) y 0) =
        ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (orderStatDensity f (x, y)) * φ (y 0) := by
    intro φ hφ
    have hm : Measurable fun y : Fin (k + 1) → ℝ =>
        ENNReal.ofReal (f (Fin.cons x y)) * φ (orderStats (k + 1) y 0) :=
      hfx.mul (hφ.comp ((measurable_pi_apply 0).comp hso.measurable))
    rw [lintegral_eq_factorial_mul hm fun σ y => by rw [hs.fin_cons, hso.comp_perm],
      ← lintegral_indicator hA, ← lintegral_const_mul _ (hm.indicator hA)]
    refine lintegral_congr fun y => ?_
    by_cases hy : Antitone y
    · simp only [Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte, orderStatDensity,
        hso.eq_self hy]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    · simp [Set.indicator, hy, orderStatDensity]
  -- split off the highest
  have split : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      ∫⁻ y : Fin (k + 1) → ℝ, ENNReal.ofReal (orderStatDensity f (x, y)) * φ (y 0) =
        ∫⁻ t, (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (orderStatDensity f (x, Fin.cons t z))) * φ t := by
    intro φ hφ
    have mp : MeasurePreserving (fun y : Fin (k + 1) → ℝ => (y 0, Fin.tail y)) volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hq : Measurable fun q : ℝ × (Fin k → ℝ) =>
        ENNReal.ofReal (orderStatDensity f (x, Fin.cons q.1 q.2)) :=
      hG.comp (measurable_fin_cons k)
    have hqφ : Measurable fun q : ℝ × (Fin k → ℝ) =>
        ENNReal.ofReal (orderStatDensity f (x, Fin.cons q.1 q.2)) * φ q.1 :=
      hq.mul (hφ.comp measurable_fst)
    have e2 := mp.lintegral_comp hqφ
    simp only [Fin.cons_self_tail] at e2
    rw [e2, Measure.volume_eq_prod, lintegral_prod _ hqφ.aemeasurable]
    refine lintegral_congr fun t => ?_
    have hqt : Measurable fun z : Fin k → ℝ =>
        ENNReal.ofReal (orderStatDensity f (x, Fin.cons t z)) := hq.comp measurable_prodMk_left
    exact lintegral_mul_const (φ t) hqt
  simp only [h1]
  rw [fold hh, split hh]
  -- the inner integral is finite for almost every `t`
  have hfin : ∫⁻ t, ∫⁻ z : Fin k → ℝ,
      ENNReal.ofReal (orderStatDensity f (x, Fin.cons t z)) ≠ ∞ := by
    have a := fold (φ := fun _ => 1) measurable_const
    have b := split (φ := fun _ => 1) measurable_const
    simp only [mul_one] at a b
    rw [← b, ← a]
    exact hi.lintegral_lt_top.ne
  have hmeas : Measurable fun q : ℝ × (Fin k → ℝ) => orderStatDensity f (x, Fin.cons q.1 q.2) :=
    (measurable_orderStatDensity hf).comp (measurable_const.prodMk (measurable_fin_cons k))
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hmeas.ennreal_ofReal.lintegral_prod_right' hfin] with t ht
  have hit : Integrable fun z : Fin k → ℝ => orderStatDensity f (x, Fin.cons t z) :=
    ⟨(hmeas.comp measurable_prodMk_left).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => orderStatDensity_nonneg hf0 _)]⟩
  rw [firstOrderStatDensity, ofReal_integral_eq_lintegral_ofReal hit
    (.of_forall fun _ => orderStatDensity_nonneg hf0 _)]

/-- The same for bidder `i` and the others `{j // j ≠ i}`. -/
theorem lintegral_orderStat_one_others {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) (i : ι) {t : ℝ}
    (hi : Integrable fun y => ownOthersDensity f i (t, y)) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : {j // j ≠ i} → ℝ, ENNReal.ofReal (ownOthersDensity f i (t, y)) * h (orderStat 1 y) =
      ∫⁻ s, ENNReal.ofReal (firstOrderStatDensity (reindexDensity e f) (t, s)) * h s := by
  have hcard : Fintype.card {j // j ≠ i} = k + 1 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  let d : Fin (k + 1) ≃ {j // j ≠ i} := (Fintype.equivFinOfCardEq hcard).symm
  have hd := measurePreserving_renumber d
  have key := hs.reindexDensity_cons e i d t
  have hgm := measurable_reindexDensity hf e
  have hgx : Measurable fun y : Fin (k + 1) → ℝ => reindexDensity e f (Fin.cons t y) :=
    hgm.comp ((measurable_fin_cons (k + 1)).comp measurable_prodMk_left)
  have hi' : Integrable fun y : Fin (k + 1) → ℝ => reindexDensity e f (Fin.cons t y) := by
    rw [← hd.integrable_comp hgx.aestronglyMeasurable]
    exact hi.congr (.of_forall fun y => (key y).symm)
  have hso : Measurable fun y : Fin (k + 1) → ℝ => orderStat 1 y := by
    have := (measurable_pi_apply 0).comp (isDecreasingSort_orderStats (k + 1)).measurable
    simpa [orderStats, Function.comp_def] using this
  have hm : Measurable fun y : Fin (k + 1) → ℝ =>
      ENNReal.ofReal (reindexDensity e f (Fin.cons t y)) * h (orderStat 1 y) :=
    hgx.ennreal_ofReal.mul (hh.comp hso)
  rw [← lintegral_orderStat_one_slice hgm (fun _ => hf0 _) (hs.reindexDensity e) hi' hh,
    ← hd.lintegral_comp hm]
  refine lintegral_congr fun y => ?_
  rw [key y, orderStat_comp_equiv d 1 y]

/-- The marginal density of bidder `i`'s signal is the marginal of the density of `(Xᵢ, Y₁)`. -/
theorem condMass_firstOrderStatDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) (i : ι) {t : ℝ}
    (hi : Integrable fun y => ownOthersDensity f i (t, y)) :
    condMass (firstOrderStatDensity (reindexDensity e f)) t =
      condMass (ownOthersDensity f i) t := by
  have h := lintegral_orderStat_one_others hf hf0 hs e i hi (h := fun _ => 1) measurable_const
  simp only [mul_one] at h
  have m1 := (measurable_firstOrderStatDensity (measurable_reindexDensity hf e)).comp
    (measurable_prodMk_left (x := t))
  have h0 : ∀ s, 0 ≤ firstOrderStatDensity (reindexDensity e f) (t, s) := fun _ =>
    firstOrderStatDensity_nonneg (fun _ => hf0 _) _
  have h0' : ∀ y, 0 ≤ ownOthersDensity f i (t, y) := fun _ => hf0 _
  rw [condMass, condMass, integral_eq_lintegral_of_nonneg_ae (.of_forall h0)
      m1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h0') hi.aestronglyMeasurable, h]

/-- The highest of the others' signals is a measurable function of the profile. -/
theorem measurable_orderStat_one_others {κ : Type*} [Fintype κ] [Nonempty κ] :
    Measurable fun y : κ → ℝ => orderStat 1 y := by
  simp only [orderStat_one_eq_sup']
  have h : Measurable (Finset.univ.sup' Finset.univ_nonempty fun (i : κ) (y : κ → ℝ) => y i) :=
    Finset.measurable_sup' _ fun i _ => measurable_pi_apply i
  convert h using 1
  funext y
  rw [Finset.sup'_apply]

/-- **The joint density of bidder `i`'s signal and the highest signal `Y₁` of the others**
(Krishna, pp. 88 and 286), for a symmetric joint density of `k + 2` signals. -/
theorem map_orderStat_one_others_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hs : SymmetricDensity f) (e : Fin (k + 2) ≃ ι) (i : ι) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map
        (fun x => (x i, orderStat 1 fun j : {j // j ≠ i} => x j)) =
      volume.withDensity fun p =>
        ENNReal.ofReal (firstOrderStatDensity (reindexDensity e f) p) := by
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hgm := measurable_ownOthersDensity hf i
  have hF := measurable_firstOrderStatDensity (measurable_reindexDensity hf e)
  have hT := measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i
  have hS : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2) :=
    measurable_fst.prodMk (measurable_orderStat_one_others.comp measurable_snd)
  have hgi : Integrable (ownOthersDensity f i) (volume.prod volume) := by
    have := (hT.integrable_comp hgm.aestronglyMeasurable).1
      (hfi.congr (.of_forall fun x => by simp [ownOthersDensity, joinSignal_split]))
    exact this
  have e0 : (fun x : ι → ℝ => (x i, orderStat 1 fun j : {j // j ≠ i} => x j)) =
      (fun p : ℝ × ({j // j ≠ i} → ℝ) => (p.1, orderStat 1 p.2)) ∘
        fun x : ι → ℝ => (x i, fun j : {j // j ≠ i} => x j) := rfl
  rw [e0, ← Measure.map_map hS hT.measurable, map_ownOthers_withDensity hf i]
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  have hhS : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => h (p.1, orderStat 1 p.2) := hh.comp hS
  rw [lintegral_map hh hS, lintegral_withDensity_eq_lintegral_mul _ hgm.ennreal_ofReal hhS,
    lintegral_withDensity_eq_lintegral_mul _ hF.ennreal_ofReal hh, Measure.volume_eq_prod,
    lintegral_prod _ (hgm.ennreal_ofReal.mul hhS).aemeasurable, Measure.volume_eq_prod,
    lintegral_prod _ (hF.ennreal_ofReal.mul hh).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hgi.prod_right_ae] with t ht
  exact lintegral_orderStat_one_others hf hf0 hs e i ht (h := fun s => h (t, s))
    (hh.comp measurable_prodMk_left)

/-- **Bidder `i`'s signal and the highest signal of the others are affiliated** (Krishna, pp. 88
and 286), when their joint density is finite. -/
theorem affiliated_orderStat_one_others {ι : Type*} {k : ℕ} {f : (ι → ℝ) → ℝ}
    (hf : Affiliated f) (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (e : Fin (k + 2) ≃ ι)
    (hi : ∀ x y : ℝ, Integrable fun z : Fin k → ℝ =>
      reindexDensity e f (Fin.cons x (Fin.cons y z : Fin (k + 1) → ℝ))) :
    Affiliated (firstOrderStatDensity (reindexDensity e f)) :=
  affiliated_firstOrderStatDensity (hf.reindexDensity e) (measurable_reindexDensity hfm e)
    (fun _ => hf0 _) hi

/-! ### Conditional distributions as value distributions -/

/-- **The conditional distribution of `Y` given `X = x` as a distribution on `[0, ω]`** in the sense
of Appendix A. The hypotheses concern only the slice `f (x, ·)`: it is integrable, positive and
continuous on the interior of `[0, ω]`, and zero outside `[0, ω]`. The conditioning variable `x` may
be a vector. -/
noncomputable def condValueDist {α : Type*} (f : α × ℝ → ℝ) (x : α) (ω : EReal) (hω : 0 < ω)
    (h0 : ∀ y, 0 ≤ f (x, y)) (hpos : ∀ y ∈ openSupport ω, 0 < f (x, y))
    (hzero : ∀ y, y ∉ closedSupport ω → f (x, y) = 0)
    (hc : ContinuousOn (fun y => f (x, y)) (openSupport ω))
    (hi : Integrable fun y => f (x, y)) : ValueDist :=
  have hm : 0 < condMass f x := by
    refine (integral_pos_iff_support_of_nonneg h0 hi).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (fun y hy => (hpos y hy).ne' :
      openSupport ω ⊆ Function.support fun y => f (x, y)))
    exact (isOpen_openSupport _).measure_pos _ (openSupport_nonempty hω)
  { ω := ω
    f := condDensity f x
    ω_pos := hω
    f_nonneg := fun y => div_nonneg (h0 y) hm.le
    f_pos := fun y h1 h2 => div_pos (hpos y ⟨h1, h2⟩) hm
    f_zero := fun y hy => by
      rw [condDensity, hzero y fun h => hy.elim (fun h1 => absurd h.1 (not_le.2 h1))
        fun h1 => absurd h.2 (not_le.2 h1), zero_div]
    f_cont := hc.div_const _
    f_int := hi.div_const _
    f_one := integral_condDensity hm }

/-- A value distribution whose density is the conditional density has the conditional
distribution function, and its expectations are the conditional expectations. Every
`condValueDist` is of this kind, with `hD := rfl`. -/
theorem valueDist_cond_eq {α : Type*} {f : α × ℝ → ℝ} {x : α} {D : ValueDist}
    (hD : D.f = condDensity f x) :
    D.F = condCdf f x ∧ D.mean = condMean f id x ∧
      ∀ γ : ℝ → ℝ, ∫ y, γ y ∂D.law = condMean f γ x := by
  have h : ∀ γ : ℝ → ℝ, ∫ y, γ y ∂D.law = condMean f γ x := fun γ => by
    rw [D.integral_law, hD]
    rfl
  exact ⟨funext fun y => by rw [ValueDist.F, hD]; rfl, h id, h⟩

/-- **Likelihood ratio dominance of the conditional distributions** (Krishna, p. 287, in the
language of Appendix B): if `X` (possibly a vector) and `Y` are affiliated and `x ≤ x'`, then the
distribution of `Y` given `X = x'` dominates that given `X = x` in terms of the likelihood ratio. -/
theorem likelihoodRatioDominates_of_affiliated {α : Type*} [Lattice α] {f : α × ℝ → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') {D D' : ValueDist}
    (hD : D.f = condDensity f x) (hD' : D'.f = condDensity f x') (hω : D'.ω = D.ω) :
    D'.LikelihoodRatioDominates D := by
  rw [ValueDist.likelihoodRatioDominates_iff_mul hω]
  intro y _ z _ hyz
  rw [hD, hD']
  have := condDensity_cross_le hf hf0 hx hyz.le
  linarith

/-- **All four stochastic orders** (Krishna, p. 287) for the conditional distributions of
affiliated variables, as statements about value distributions. -/
theorem condValueDist_orders_of_affiliated {α : Type*} [Lattice α] {f : α × ℝ → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') {D D' : ValueDist}
    (hD : D.f = condDensity f x) (hD' : D'.f = condDensity f x') (hω : D'.ω = D.ω) :
    D'.LikelihoodRatioDominates D ∧ D'.HazardRateDominates D ∧
      D'.ReverseHazardRateDominates D ∧ D'.FirstOrderDominates D := by
  have h := likelihoodRatioDominates_of_affiliated hf hf0 hx hD hD' hω
  exact ⟨h, h.hazardRateDominates hω, h.reverseHazardRateDominates hω,
    (h.hazardRateDominates hω).firstOrderDominates hω⟩

/-- `condValueDist_orders_of_affiliated` for the distributions constructed by `condValueDist`:
only the hypotheses that make the two conditional laws value distributions are left. -/
theorem condValueDist_likelihoodRatioDominates {α : Type*} [Lattice α] {f : α × ℝ → ℝ}
    (hf : Affiliated f) (hf0 : ∀ p, 0 ≤ f p) {x x' : α} (hx : x ≤ x') {ω : EReal} (hω : 0 < ω)
    (hpos : ∀ y ∈ openSupport ω, 0 < f (x, y)) (hpos' : ∀ y ∈ openSupport ω, 0 < f (x', y))
    (hzero : ∀ y, y ∉ closedSupport ω → f (x, y) = 0)
    (hzero' : ∀ y, y ∉ closedSupport ω → f (x', y) = 0)
    (hc : ContinuousOn (fun y => f (x, y)) (openSupport ω))
    (hc' : ContinuousOn (fun y => f (x', y)) (openSupport ω))
    (hi : Integrable fun y => f (x, y)) (hi' : Integrable fun y => f (x', y)) :
    (condValueDist f x' ω hω (fun _ => hf0 _) hpos' hzero' hc' hi').LikelihoodRatioDominates
      (condValueDist f x ω hω (fun _ => hf0 _) hpos hzero hc hi) :=
  likelihoodRatioDominates_of_affiliated hf hf0 hx rfl rfl rfl

namespace JointDist

/-- The joint density of `J` as a function on the plane. -/
def pairDensity (J : JointDist) (p : ℝ × ℝ) : ℝ := J.f p.1 p.2

/-- The conditional objects of Appendix A (`JointDist`) and of Appendix D are the same. -/
theorem cond_eq (J : JointDist) (x : ℝ) :
    condMass J.pairDensity x = J.margX x ∧
      Krishna.Foundations.condDensity J.pairDensity x = J.condDensity x ∧
      Krishna.Foundations.condMean J.pairDensity id x = J.condMean x ∧
      ∀ γ : ℝ → ℝ, Krishna.Foundations.condMean J.pairDensity γ x = J.condExpect γ x :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- **The four stochastic orders for a joint distribution** (Krishna, p. 287): if the joint density
of `J` is affiliated and `x ≤ x'` are interior points with finite marginal density, then
`F (· | x')` dominates `F (· | x)` in all four orders of Appendix B. -/
theorem condDist_orders_of_affiliated (J : JointDist) (hJ : Affiliated J.pairDensity) {x x' : ℝ}
    (hx : x ∈ openSupport J.ωX) (hx' : x' ∈ openSupport J.ωX) (hi : Integrable (J.f x))
    (hi' : Integrable (J.f x')) (hxx : x ≤ x') :
    (J.condDist x' hx' hi').LikelihoodRatioDominates (J.condDist x hx hi) ∧
      (J.condDist x' hx' hi').HazardRateDominates (J.condDist x hx hi) ∧
      (J.condDist x' hx' hi').ReverseHazardRateDominates (J.condDist x hx hi) ∧
      (J.condDist x' hx' hi').FirstOrderDominates (J.condDist x hx hi) :=
  condValueDist_orders_of_affiliated hJ (fun _ => J.f_nonneg _ _) hxx rfl rfl rfl

end JointDist

/-! ### The signal structure of a joint density -/

/-- The marginal density of a measurable joint density is measurable. -/
theorem measurable_condMass {α β : Type*} [MeasurableSpace α] [MeasureSpace β]
    [SFinite (volume : Measure β)] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (condMass f) :=
  (hf.stronglyMeasurable.integral_prod_right').measurable

/-- The signals with positive marginal density. For other signals the conditional density has no
meaning. Positivity includes finiteness of the integral. -/
def positiveSignals {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι) : Set ℝ :=
  {t | 0 < condMass (ownOthersDensity f i) t}

/-- The set of signals with positive marginal density is measurable. -/
theorem measurableSet_positiveSignals {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) : MeasurableSet (positiveSignals f i) :=
  measurableSet_lt measurable_const (measurable_condMass (measurable_ownOthersDensity hf i))

/-- Where the marginal density is positive, the slice of the joint density is integrable. -/
theorem integrable_of_mem_positiveSignals {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) :
    Integrable fun y => ownOthersDensity f i (t, y) :=
  not_imp_comm.1 integral_undef (ne_of_gt ht)

/-- The law of the profile given `X i = t`: the others' signals have the conditional density. -/
noncomputable def densityBelief {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (i : ι)
    (t : ℝ) : Measure (ι → ℝ) :=
  (volume.withDensity fun y => ENNReal.ofReal (condDensity (ownOthersDensity f i) t y)).map
    fun y => joinSignal i (t, y)

/-- The conditional laws depend measurably on the signal. -/
theorem measurable_densityBelief {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) : Measurable (densityBelief f i) := by
  have hg := measurable_ownOthersDensity hf i
  have hd : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) =>
      ENNReal.ofReal (condDensity (ownOthersDensity f i) p.1 p.2) :=
    (hg.div ((measurable_condMass hg).comp measurable_fst)).ennreal_ofReal
  have hj : ∀ t, Measurable fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y) := fun t =>
    (measurable_joinSignal i).comp measurable_prodMk_left
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : ∀ t, densityBelief f i t s = ∫⁻ y, ((joinSignal i ⁻¹' s).indicator fun p =>
      ENNReal.ofReal (condDensity (ownOthersDensity f i) p.1 p.2)) (t, y) := by
    intro t
    rw [densityBelief, Measure.map_apply (hj t) hs, withDensity_apply _ (hj t hs),
      ← lintegral_indicator (hj t hs)]
    rfl
  simp only [e]
  exact (hd.indicator (measurable_joinSignal i hs)).lintegral_prod_right'

/-- Joining a given own signal is a measurable embedding. -/
theorem measurableEmbedding_joinSignal {ι : Type*} [DecidableEq ι] (i : ι) (t : ℝ) :
    MeasurableEmbedding fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y) := by
  refine ⟨fun y z h => ?_, (measurable_joinSignal i).comp measurable_prodMk_left, fun s hs => ?_⟩
  · funext j
    have := congrFun h j
    simpa using this
  · have : (fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y)) '' s =
        {x | x i = t} ∩ (fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by simp, by simpa using hy⟩
      · rintro ⟨h1, h2⟩
        refine ⟨_, h2, ?_⟩
        have h3 : x i = t := h1
        rw [← h3]
        exact joinSignal_split i x
    rw [this]
    have ho : Measurable fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j :=
      measurable_pi_iff.2 fun j => measurable_pi_apply j.1
    exact (measurable_pi_apply i (measurableSet_singleton t)).inter (ho hs)

/-- The conditional law given `X i = t` as a kernel. At signals without positive marginal density,
which have probability zero, it is the unit mass at the constant profile `t`. -/
noncomputable def densityPost {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (hf : Measurable f) (i : ι) : ProbabilityTheory.Kernel ℝ (ι → ℝ) :=
  open Classical in
  ProbabilityTheory.Kernel.piecewise (measurableSet_positiveSignals hf i)
    ⟨densityBelief f i, measurable_densityBelief hf i⟩
    (ProbabilityTheory.Kernel.deterministic (fun t _ => t)
      (measurable_pi_iff.2 fun _ => measurable_id))

/-- The kernel at a signal with positive marginal density. -/
theorem densityPost_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) :
    densityPost f hf i t = densityBelief f i t := by
  simp only [densityPost, ProbabilityTheory.Kernel.piecewise_apply, ht, ↓reduceIte]
  rfl

/-- The kernel at the other signals. -/
theorem densityPost_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) {i : ι} {t : ℝ} (ht : t ∉ positiveSignals f i) :
    densityPost f hf i t = Measure.dirac fun _ => t := by
  simp only [densityPost, ProbabilityTheory.Kernel.piecewise_apply, ht, ↓reduceIte,
    ProbabilityTheory.Kernel.deterministic_apply]

/-- Integrals of nonnegative functions against the conditional law. -/
theorem lintegral_densityBelief {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (i : ι) (t : ℝ) {h : (ι → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(densityBelief f i t) =
      ∫⁻ y, ENNReal.ofReal (condDensity (ownOthersDensity f i) t y) * h (joinSignal i (t, y)) := by
  have hj : Measurable fun y : {j // j ≠ i} → ℝ => joinSignal i (t, y) :=
    (measurable_joinSignal i).comp measurable_prodMk_left
  have hd : Measurable fun y => condDensity (ownOthersDensity f i) t y :=
    ((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).div_const _
  have hhj : Measurable fun y : {j // j ≠ i} → ℝ => h (joinSignal i (t, y)) := hh.comp hj
  rw [densityBelief, lintegral_map hh hj, lintegral_withDensity_eq_lintegral_mul _
    hd.ennreal_ofReal hhj]
  rfl

/-- **The conditional laws built from the density are conditional laws of the prior.** -/
theorem isPosterior_densityPost {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1) (i : ι) :
    IsPosterior (X := fun _ : ι => ℝ) (volume.withDensity fun x => ENNReal.ofReal (f x)) i
      (densityPost f hf i) := by
  have hg := measurable_ownOthersDensity hf i
  have hg0 : ∀ p, 0 ≤ ownOthersDensity f i p := fun _ => hf0 _
  have hfi : Integrable f := not_imp_comm.1 integral_undef (by rw [hf1]; exact one_ne_zero)
  have hei : Measurable fun x : ι → ℝ => x i := measurable_pi_apply i
  refine ⟨⟨fun t => ?_⟩, fun t => ?_, ?_⟩
  · by_cases ht : t ∈ positiveSignals f i
    · rw [densityPost_of_mem hf ht]
      refine ⟨?_⟩
      have h := lintegral_densityBelief hf i t (h := fun _ => 1) measurable_const
      simp only [lintegral_const, one_mul, mul_one] at h
      rw [h, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_condDensity (integrable_of_mem_positiveSignals ht))
        (.of_forall fun y => condDensity_nonneg hg0 t y), integral_condDensity ht,
        ENNReal.ofReal_one]
    · rw [densityPost_of_notMem hf ht]
      infer_instance
  · have hs : MeasurableSet {x : ι → ℝ | x i = t} := hei (measurableSet_singleton t)
    by_cases ht : t ∈ positiveSignals f i
    · rw [densityPost_of_mem hf ht, densityBelief,
        ae_map_iff (measurableEmbedding_joinSignal i t).measurable.aemeasurable hs]
      exact .of_forall fun y => by simp
    · rw [densityPost_of_notMem hf ht, ae_dirac_iff hs]
  · have hT := measurePreserving_own_others (fun _ : ι => (volume : Measure ℝ)) i
    have hgi : Integrable (ownOthersDensity f i) (volume.prod volume) :=
      (hT.integrable_comp hg.aestronglyMeasurable).1
        (hfi.congr (.of_forall fun x => by simp [ownOthersDensity, joinSignal_split]))
    have hmap : (volume.withDensity fun x => ENNReal.ofReal (f x)).map (fun x : ι → ℝ => x i) =
        volume.withDensity fun t => ∫⁻ y, ENNReal.ofReal (ownOthersDensity f i (t, y)) := by
      rw [← map_fst_withDensity_prod hg.ennreal_ofReal, ← Measure.volume_eq_prod,
        ← map_ownOthers_withDensity hf i, Measure.map_map measurable_fst hT.measurable]
      rfl
    refine Measure.ext_of_lintegral _ fun h hh => ?_
    have hK : Measurable fun t => ∫⁻ x, h x ∂(densityPost f hf i t) :=
      hh.lintegral_kernel
    have hjh : Measurable fun p : ℝ × ({j // j ≠ i} → ℝ) => h (joinSignal i p) :=
      hh.comp (measurable_joinSignal i)
    rw [Measure.lintegral_bind (densityPost f hf i).aemeasurable hh.aemeasurable, hmap,
      lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal.lintegral_prod_right' hK,
      lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hh]
    have hR : ∫⁻ x, ((fun x => ENNReal.ofReal (f x)) * h) x =
        ∫⁻ t, ∫⁻ y, ENNReal.ofReal (ownOthersDensity f i (t, y)) * h (joinSignal i (t, y)) := by
      have := lintegral_own_others (fun _ : ι => (volume : Measure ℝ)) i
        (hg.ennreal_ofReal.mul hjh)
      simp only [Pi.mul_apply, ownOthersDensity, joinSignal_split] at this
      exact this
    rw [hR]
    refine lintegral_congr_ae ?_
    filter_upwards [hgi.prod_right_ae] with t hti
    have hM := ofReal_integral_eq_lintegral_ofReal hti (.of_forall fun y => hg0 (t, y))
    simp only [Pi.mul_apply]
    rw [← hM]
    have hgt : Measurable fun y => ownOthersDensity f i (t, y) := hg.comp measurable_prodMk_left
    by_cases ht : t ∈ positiveSignals f i
    · have hc : Measurable fun y => ENNReal.ofReal (condDensity (ownOthersDensity f i) t y) *
          h (joinSignal i (t, y)) :=
        (hgt.div_const _).ennreal_ofReal.mul (hjh.comp measurable_prodMk_left)
      rw [densityPost_of_mem hf ht, lintegral_densityBelief hf i t hh, ← lintegral_const_mul _ hc]
      refine lintegral_congr fun y => ?_
      have h1 : 0 ≤ ∫ y, ownOthersDensity f i (t, y) := integral_nonneg fun _ => hg0 _
      rw [← mul_assoc, ← ENNReal.ofReal_mul h1, mul_comm (∫ y, ownOthersDensity f i (t, y))]
      congr 2
      exact condDensity_mul_condMass ht y
    · have h0 : ∫ y, ownOthersDensity f i (t, y) = 0 :=
        le_antisymm (not_lt.1 ht) (integral_nonneg fun _ => hg0 _)
      rw [h0, ENNReal.ofReal_zero, zero_mul]
      have h2 := (integral_eq_zero_iff_of_nonneg (fun y => hg0 (t, y)) hti).1 h0
      refine (lintegral_eq_zero_of_ae_eq_zero ?_).symm
      filter_upwards [h2] with y hy
      simp only [Pi.zero_apply] at hy ⊢
      rw [hy, ENNReal.ofReal_zero, zero_mul]

/-- **The signal structure with joint density `f`** (Krishna, pp. 87-88 and 295-296). The beliefs of
bidder `i` with signal `t` are given by the conditional density at every `t` with positive marginal
density. -/
noncomputable def densitySignals {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1) :
    SignalStructure fun _ : ι => ℝ where
  prior := volume.withDensity fun x => ENNReal.ofReal (f x)
  prior_prob := by
    have hfi : Integrable f := not_imp_comm.1 integral_undef (by rw [hf1]; exact one_ne_zero)
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hf0), hf1, ENNReal.ofReal_one]
  post := densityPost f hf
  post_spec := isPosterior_densityPost hf hf0 hf1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {hf : Measurable f}
  {hf0 : ∀ x, 0 ≤ f x} {hf1 : ∫ x, f x = 1}

/-- **Expectations given `X i = t` are integrals against the conditional density**, for every `t`
with positive marginal density and every function `h` of the profile. -/
theorem integral_densitySignals_post {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i)
    (h : (ι → ℝ) → ℝ) :
    ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t) =
      ∫ y, h (joinSignal i (t, y)) * condDensity (ownOthersDensity f i) t y := by
  change ∫ x, h x ∂(densityPost f hf i t) = _
  rw [densityPost_of_mem hf ht, densityBelief, (measurableEmbedding_joinSignal i t).integral_map]
  exact integral_withDensity_ofReal_eq
    (((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).div_const _)
    (fun y => condDensity_nonneg (fun _ => hf0 _) t y) _

/-- Integrability given `X i = t`. -/
theorem integrable_densitySignals_post_iff {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i)
    (h : (ι → ℝ) → ℝ) :
    Integrable h ((densitySignals f hf hf0 hf1).post i t) ↔
      Integrable fun y => h (joinSignal i (t, y)) * ownOthersDensity f i (t, y) := by
  change Integrable h (densityPost f hf i t) ↔ _
  rw [densityPost_of_mem hf ht, densityBelief,
    (measurableEmbedding_joinSignal i t).integrable_map_iff]
  refine (integrable_withDensity_ofReal_iff
    (((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).div_const _)
    (fun y => condDensity_nonneg (fun _ => hf0 _) t y) _).trans ?_
  have hm : condMass (ownOthersDensity f i) t ≠ 0 := ne_of_gt ht
  have e : (fun y => (h ∘ fun y => joinSignal i (t, y)) y *
      (ownOthersDensity f i (t, y) / condMass (ownOthersDensity f i) t)) =
      fun y => h (joinSignal i (t, y)) * ownOthersDensity f i (t, y) *
        (condMass (ownOthersDensity f i) t)⁻¹ := by
    funext y
    simp only [Function.comp_apply]
    ring
  change Integrable (fun y => (h ∘ fun y => joinSignal i (t, y)) y *
      (ownOthersDensity f i (t, y) / condMass (ownOthersDensity f i) t)) ↔ _
  rw [e]
  exact integrable_mul_const_iff (IsUnit.mk0 _ (inv_ne_zero hm)) _

/-- The same expectation as a ratio of integrals, the form in which `condMeanOn_mono` applies. -/
theorem integral_densitySignals_post_eq_condMeanOn {i : ι} {t : ℝ}
    (ht : t ∈ positiveSignals f i) (h : (ι → ℝ) → ℝ) :
    ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t) =
      condMeanOn (ownOthersDensity f i) (fun p => h (joinSignal i p)) t Set.univ := by
  rw [integral_densitySignals_post ht, condMeanOn, Measure.restrict_univ, ← integral_div]
  simp only [condDensity, condMass, mul_div_assoc]

/-- On the event that the others' signals lie in `S`, for instance the event that bidder `i` wins:
`E[h(X); X₋ᵢ ∈ S | X i = t]`. -/
theorem setIntegral_densitySignals_post {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i)
    (h : (ι → ℝ) → ℝ) {S : Set ({j // j ≠ i} → ℝ)} (hS : MeasurableSet S) :
    ∫ x in (fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j) ⁻¹' S, h x
        ∂((densitySignals f hf hf0 hf1).post i t) =
      ∫ y in S, h (joinSignal i (t, y)) * condDensity (ownOthersDensity f i) t y := by
  have hm : Measurable fun (x : ι → ℝ) (j : {j // j ≠ i}) => x j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  rw [← integral_indicator (hm hS), integral_densitySignals_post ht, ← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ S <;> simp [Set.indicator, hy]

/-- **Interim payoffs under a joint density** (Krishna, (F.1), p. 296, as used in Chapter 6): the
payoff of bidder `i` with signal `t` from the action `a` is the integral over the others' signals
`y` against their conditional density given `t`. -/
theorem interim_densitySignals {A : ι → Type*} (u : ι → (∀ j, A j) → (ι → ℝ) → ℝ)
    (α : ∀ i, ℝ → A i) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) (a : A i) :
    IncompleteGame.interim ⟨densitySignals f hf hf0 hf1, u⟩ α i t a =
      ∫ y, u i (Function.update (fun j => α j (joinSignal i (t, y) j)) i a) (joinSignal i (t, y)) *
        condDensity (ownOthersDensity f i) t y :=
  integral_densitySignals_post (hf := hf) (hf0 := hf0) (hf1 := hf1) ht _

/-- **Interim expectations are nondecreasing in the signal** (Krishna, p. 288 and (6.2)): with
affiliated signals, `E[h(X) | X i = t]` is nondecreasing in `t` for `h` nondecreasing on a
sublattice `D` that carries the signals. -/
theorem integral_densitySignals_post_mono (hfa : Affiliated f) {D : Set (ι → ℝ)}
    (hD : IsSublattice D) (hDm : MeasurableSet D) (hfD : ∀ x, x ∉ D → f x = 0)
    {h : (ι → ℝ) → ℝ} (hh : MonotoneOn h D) (hhm : Measurable h) {i : ι} {t t' : ℝ}
    (ht : t ∈ positiveSignals f i) (ht' : t' ∈ positiveSignals f i) (htt : t ≤ t')
    (hi : Integrable h ((densitySignals f hf hf0 hf1).post i t))
    (hi' : Integrable h ((densitySignals f hf hf0 hf1).post i t')) :
    ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t) ≤
      ∫ x, h x ∂((densitySignals f hf hf0 hf1).post i t') := by
  rw [integral_densitySignals_post_eq_condMeanOn ht, integral_densitySignals_post_eq_condMeanOn ht']
  have jsup : ∀ p q, joinSignal i (p ⊔ q) = joinSignal i p ⊔ joinSignal i q := fun p q => by
    ext j
    by_cases h : j = i <;> simp [joinSignal, h]
  have jinf : ∀ p q, joinSignal i (p ⊓ q) = joinSignal i p ⊓ joinSignal i q := fun p q => by
    ext j
    by_cases h : j = i <;> simp [joinSignal, h]
  have jmono : ∀ p q, p ≤ q → joinSignal i p ≤ joinSignal i q := fun p q hpq => by
    rw [← sup_eq_right, ← jsup, sup_eq_right.2 hpq]
  refine condMeanOn_mono (affiliatedLaw_volume_pi _) (hfa.ownOthersDensity i)
    (measurable_ownOthersDensity hf i) (fun _ => hf0 _) (D := joinSignal i ⁻¹' D)
    ⟨fun p hp q hq => ?_, fun p hp q hq => ?_⟩ (measurable_joinSignal i hDm)
    (fun p hp => hfD _ hp) (fun p hp q hq hpq => hh hp hq (jmono p q hpq))
    (hhm.comp (measurable_joinSignal i)) htt .univ .univ
    (strongSetLE_self_iff.2 ⟨supClosed_univ, infClosed_univ⟩) ?_ ?_ ?_ ?_
  · rw [Set.mem_preimage, jsup]
    exact hD.supClosed hp hq
  · rw [Set.mem_preimage, jinf]
    exact hD.infClosed hp hq
  · simpa using (integrable_densitySignals_post_iff ht h).1 hi
  · simpa using (integrable_densitySignals_post_iff ht' h).1 hi'
  · simpa [condMass, positiveSignals] using ht
  · simpa [condMass, positiveSignals] using ht'

/-- **The law of the highest signal of the others given `X i = t`** (Krishna, p. 88, `G(· | x)` and
`g(· | x)`), for a symmetric joint density: it has the conditional density `g(· | t)` computed from
the joint density of `(X₁, Y₁)`, for every `t` with positive marginal density. -/
theorem map_orderStat_one_densitySignals_post {k : ℕ} (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) :
    ((densitySignals f hf hf0 hf1).post i t).map
        (fun x => orderStat 1 fun j : {j // j ≠ i} => x j) =
      volume.withDensity fun s =>
        ENNReal.ofReal (condDensity (firstOrderStatDensity (reindexDensity e f)) t s) := by
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hi := integrable_of_mem_positiveSignals ht
  have hY : Measurable fun x : ι → ℝ => orderStat 1 fun j : {j // j ≠ i} => x j :=
    measurable_orderStat_one_others.comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)
  have hF := (measurable_firstOrderStatDensity (measurable_reindexDensity hf e)).comp
    (measurable_prodMk_left (x := t))
  have hc := condMass_firstOrderStatDensity hf hf0 hs e i hi
  have hm : 0 < condMass (ownOthersDensity f i) t := ht
  have div : ∀ a : ℝ, ENNReal.ofReal (a / condMass (ownOthersDensity f i) t) =
      ENNReal.ofReal (condMass (ownOthersDensity f i) t)⁻¹ * ENNReal.ofReal a := fun a => by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), div_eq_inv_mul]
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  change ∫⁻ s, h s ∂((densityPost f hf i t).map _) = _
  have hhY : Measurable fun x : ι → ℝ => h (orderStat 1 fun j : {j // j ≠ i} => x j) := hh.comp hY
  have hFc : Measurable fun s =>
      ENNReal.ofReal (condDensity (firstOrderStatDensity (reindexDensity e f)) t s) :=
    (hF.div_const _).ennreal_ofReal
  rw [densityPost_of_mem hf ht, lintegral_map hh hY, lintegral_densityBelief hf i t hhY,
    lintegral_withDensity_eq_lintegral_mul _ hFc hh]
  have h1 := lintegral_orderStat_one_others hf hf0 hs e i hi hh
  have mL : Measurable fun y => ENNReal.ofReal (ownOthersDensity f i (t, y)) *
      h (orderStat 1 y) :=
    ((measurable_ownOthersDensity hf i).comp measurable_prodMk_left).ennreal_ofReal.mul
      (hh.comp measurable_orderStat_one_others)
  have mR : Measurable fun s =>
      ENNReal.ofReal (firstOrderStatDensity (reindexDensity e f) (t, s)) * h s :=
    hF.ennreal_ofReal.mul hh
  have h2 := congrArg (ENNReal.ofReal (condMass (ownOthersDensity f i) t)⁻¹ * ·) h1
  rw [← lintegral_const_mul _ mL, ← lintegral_const_mul _ mR] at h2
  refine Eq.trans (lintegral_congr fun y => ?_) (h2.trans (lintegral_congr fun s => ?_))
  · simp only [joinSignal_others]
    rw [condDensity, div, mul_assoc]
  · simp only [Pi.mul_apply, condDensity]
    rw [hc, div, mul_assoc]

/-- `E[φ(Y₁) | X i = t]` is `condMean` of the joint density of `(X₁, Y₁)`. -/
theorem integral_orderStat_one_densitySignals_post {k : ℕ} (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) {φ : ℝ → ℝ}
    (hφ : Measurable φ) :
    ∫ x, φ (orderStat 1 fun j : {j // j ≠ i} => x j) ∂((densitySignals f hf hf0 hf1).post i t) =
      condMean (firstOrderStatDensity (reindexDensity e f)) φ t := by
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hY : Measurable fun x : ι → ℝ => orderStat 1 fun j : {j // j ≠ i} => x j :=
    measurable_orderStat_one_others.comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)
  have h := integral_map (μ := (densitySignals f hf hf0 hf1).post i t) hY.aemeasurable
    (f := φ) hφ.aestronglyMeasurable
  rw [← h, map_orderStat_one_densitySignals_post hs e ht]
  exact integral_withDensity_ofReal_eq (((measurable_firstOrderStatDensity
    (measurable_reindexDensity hf e)).comp measurable_prodMk_left).div_const _)
    (fun s => condDensity_nonneg (firstOrderStatDensity_nonneg fun _ => hf0 _) t s) φ

/-- `G(y | t) = P(Y₁ ≤ y | X i = t)` is `condCdf` of the joint density of `(X₁, Y₁)`. -/
theorem measureReal_orderStat_one_densitySignals_post {k : ℕ} (hs : SymmetricDensity f)
    (e : Fin (k + 2) ≃ ι) {i : ι} {t : ℝ} (ht : t ∈ positiveSignals f i) (y : ℝ) :
    ((densitySignals f hf hf0 hf1).post i t).real
        {x | orderStat 1 (fun j : {j // j ≠ i} => x j) ≤ y} =
      condCdf (firstOrderStatDensity (reindexDensity e f)) t y := by
  have h := integral_orderStat_one_densitySignals_post (hf := hf) (hf0 := hf0) (hf1 := hf1) hs e ht
    (φ := (Set.Iic y).indicator 1) (measurable_one.indicator measurableSet_Iic)
  have hne : Nonempty {j // j ≠ i} := by
    refine Fintype.card_pos_iff.1 ?_
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    simp [← this]
  have hY : Measurable fun x : ι → ℝ => orderStat 1 fun j : {j // j ≠ i} => x j :=
    measurable_orderStat_one_others.comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)
  have hset : MeasurableSet {x : ι → ℝ | orderStat 1 (fun j : {j // j ≠ i} => x j) ≤ y} :=
    hY measurableSet_Iic
  rw [condCdf, ← integral_indicator measurableSet_Iic, ← integral_indicator_one hset]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hsy : s ∈ Set.Iic y
    · simp [hsy]
    · simp [hsy]

/-! ### An instance -/

/-- The density `(4/5)(1 + x₀ x₁)` on the unit square, as a density of a profile of two signals. -/
noncomputable def pairSquareDensity (x : Fin 2 → ℝ) : ℝ := squareDensity (x 0, x 1)

/-- `squareDensity` does not depend on the order of its arguments. -/
theorem squareDensity_swap (a b : ℝ) : squareDensity (b, a) = squareDensity (a, b) := by
  have h : (b, a) ∈ unitSquare ↔ (a, b) ∈ unitSquare := and_comm
  by_cases hs : (a, b) ∈ unitSquare
  · rw [squareDensity, Set.indicator_of_mem hs, Set.indicator_of_mem (h.2 hs)]
    ring
  · rw [squareDensity, Set.indicator_of_notMem hs, Set.indicator_of_notMem (h.not.2 hs)]

/-- **The hypotheses on the joint density hold for a density with dependent signals**: it is
affiliated, measurable, nonnegative, symmetric, and integrates to one. -/
theorem pairSquareDensity_spec :
    Affiliated pairSquareDensity ∧ Measurable pairSquareDensity ∧ (∀ x, 0 ≤ pairSquareDensity x) ∧
      SymmetricDensity pairSquareDensity ∧ ∫ x, pairSquareDensity x = 1 := by
  refine ⟨affiliated_squareDensity.comp (φ := fun x : Fin 2 → ℝ => (x 0, x 1)) (fun _ _ => rfl)
    fun _ _ => rfl, measurable_squareDensity.comp
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)), fun _ => squareDensity_nonneg _,
    fun σ x => ?_, ?_⟩
  · have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
    have h : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by omega
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [pairSquareDensity, h0, h1]
    · simp only [pairSquareDensity, h0, h1]
      exact squareDensity_swap _ _
  · rw [← integral_squareDensity]
    exact (volume_preserving_finTwoArrow ℝ).integral_comp
      (MeasurableEquiv.finTwoArrow).measurableEmbedding squareDensity

/-- Every signal in `[0, 1]` has positive marginal density in this example, for both bidders. -/
theorem mem_positiveSignals_pairSquareDensity (i : Fin 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ∈ positiveSignals pairSquareDensity i := by
  have hcard : Fintype.card {j // j ≠ i} = 1 := by simp
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  have e : ∀ y : {j // j ≠ i} → ℝ,
      ownOthersDensity pairSquareDensity i (t, y) = squareDensity (t, y default) := by
    intro y
    have hd : ∀ j : {j // j ≠ i}, y j = y default := fun j => by rw [Subsingleton.elim j default]
    fin_cases i
    · simp [ownOthersDensity, pairSquareDensity, joinSignal, hd]
    · simp only [ownOthersDensity, pairSquareDensity, joinSignal, hd]
      exact squareDensity_swap _ _
  have h1 : condMass (ownOthersDensity pairSquareDensity i) t = condMass squareDensity t := by
    simp only [condMass, e]
    have h := (volume_preserving_funUnique {j // j ≠ i} ℝ).integral_comp
      (MeasurableEquiv.funUnique _ _).measurableEmbedding fun s => squareDensity (t, s)
    convert h
    rfl
  rw [positiveSignals, Set.mem_ofPred_eq, h1, condMass_squareDensity ht]
  linarith [ht.1]

end Krishna.Foundations

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Games of incomplete information: MWG's Bayesian games, and examples

Krishna, *Auction Theory*, Appendix F, pp. 295-298.

* With finitely many signals, ex ante optimality (F.2) is MWG's Bayesian Nash equilibrium
  (Definition 8.E.1), interim payoffs are MWG's (8.E.2) at signals with positive probability, and
  (F.1) at those signals is MWG's Proposition 8.E.1. Every MWG Bayesian game with a prior arises
  in this way (`exists_toMWG_eq`).
* Two-player examples with binary actions and signals: a dominant strategy equilibrium
  (`matchGame`), an ex post equilibrium that is not in dominant strategies (`coordGame`), and a
  Bayesian-Nash equilibrium that is not ex post (`guessGame`), so both inclusions on p. 297 are
  strict in general.
* `claim_F_g`: with payoff-equivalent actions a strategy can be optimal against everything and
  still not dominant in the book's sense.
* `claim_F_h`: interim dominance is not weaker than the book's dominance as printed on p. 298:
  the strict inequality may occur only at signals of probability zero.
-/

namespace Krishna.Foundations

open MeasureTheory

/-! ### MWG's Bayesian games -/

namespace IncompleteGame

variable {ι : Type*} [DecidableEq ι] {A X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The Bayesian game of MWG, Section 8.E, with the same payoffs and prior probabilities. -/
noncomputable def toMWG (G : IncompleteGame A X) :
    MWG.SimultaneousMoveGames.BayesianGame ι A X where
  prior x := G.prior.real {x}
  payoff := G.payoff

variable [Fintype ι] [∀ i, Fintype (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (G : IncompleteGame A X)

/-- The prior probabilities are a probability vector. -/
theorem toMWG_isPrior : G.toMWG.IsPrior := by
  have := G.prior_prob
  refine ⟨fun x => measureReal_nonneg, ?_⟩
  change ∑ x, G.prior.real {x} = 1
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Ex ante payoffs are MWG's (8.E.1). -/
theorem exAnte_eq_expectedPayoff (α : ∀ i, X i → A i) (i : ι) :
    G.exAnte α i = G.toMWG.expectedPayoff α i := by
  have := G.prior_prob
  rw [exAnte, integral_fintype Integrable.of_finite]
  rfl

/-- With finitely many signals, ex ante optimality (F.2) is MWG's Definition 8.E.1. -/
theorem isExAnteEq_iff_toMWG (α : ∀ i, X i → A i) : G.IsExAnteEq α ↔ G.toMWG.IsBNE α := by
  have := G.prior_prob
  rw [MWG.SimultaneousMoveGames.BayesianGame.isBNE_iff]
  refine forall_congr' fun i => forall_congr' fun α' => ?_
  rw [exAnte_eq_expectedPayoff, exAnte_eq_expectedPayoff]
  exact ⟨fun h => h Integrable.of_finite, fun h _ => h⟩

/-- Player `i`'s signal is `t` with MWG's probability. -/
theorem prior_map_singleton (i : ι) [∀ i, DecidableEq (X i)] (t : X i) :
    (G.prior.map fun x => x i).real {t} = G.toMWG.typeProb i t := by
  have := G.prior_prob
  rw [measureReal_def, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton t),
    ← measureReal_def]
  change _ = ∑ x ∈ _, G.prior.real {x}
  rw [sum_measureReal_singleton]
  congr 1
  ext x
  simp

/-- Interim payoffs at signals with positive probability are MWG's (8.E.2). -/
theorem interim_eq_condPayoff [∀ i, DecidableEq (X i)] (α : ∀ i, X i → A i) (i : ι) (t : X i)
    (ht : 0 < G.toMWG.typeProb i t) (a : A i) :
    G.interim α i t a = G.toMWG.condPayoff α i t a := by
  have := G.prior_prob
  have := (G.post_spec i).markov
  have hi : Measurable fun x : ∀ j, X j => x i := measurable_pi_apply i
  -- `P{x} = P(X_i = t) · post{x}` for profiles with `x_i = t`
  have hpost : ∀ x : ∀ j, X j, x i = t →
      G.prior.real {x} = G.toMWG.typeProb i t * (G.post i t).real {x} := by
    intro x hx
    have hbind : G.prior {x} = ∫⁻ s, G.post i s {x} ∂(G.prior.map fun x => x i) := by
      conv_lhs => rw [← (G.post_spec i).average]
      exact Measure.bind_apply (measurableSet_singleton x) (G.post i).aemeasurable
    have hzero : ∀ s, s ≠ t → G.post i s {x} = 0 := by
      intro s hs
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 ((G.post_spec i).own s))
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact fun h => hs (h.symm.trans hx)
    rw [lintegral_fintype, Finset.sum_eq_single t (fun s _ hs => by rw [hzero s hs, zero_mul])
      (fun h => absurd (Finset.mem_univ t) h)] at hbind
    rw [measureReal_def, hbind, ENNReal.toReal_mul, mul_comm, ← prior_map_singleton]
    rfl
  have hzero' : ∀ x : ∀ j, X j, x i ≠ t → (G.post i t).real {x} = 0 := by
    intro x hx
    rw [measureReal_def, measure_mono_null (fun y hy => ?_) (ae_iff.1 ((G.post_spec i).own t)),
      ENNReal.toReal_zero]
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hx
  rw [interim, integral_fintype Integrable.of_finite,
    MWG.SimultaneousMoveGames.BayesianGame.condPayoff, eq_div_iff ht.ne', Finset.sum_mul,
    MWG.SimultaneousMoveGames.BayesianGame.typeGain, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · change _ = G.prior.real {x} * G.payoff i _ x
    rw [hpost x hx, smul_eq_mul]
    change _ * G.payoff i (Function.update (playAt α x) i a) x * _ =
      _ * G.payoff i (Function.update (playAt α x) i a) x
    ring
  · rw [hzero' x hx, zero_smul, zero_mul]

/-- **Bridge to MWG, Proposition 8.E.1.** With finitely many signals, `α` is a Bayesian Nash
equilibrium of the MWG game iff (F.1) holds at every signal that has positive probability. -/
theorem toMWG_isBNE_iff [∀ i, DecidableEq (X i)] (α : ∀ i, X i → A i) :
    G.toMWG.IsBNE α ↔ ∀ i (t : X i), 0 < G.toMWG.typeProb i t → ∀ a,
      G.interim α i t a ≤ G.interim α i t (α i t) := by
  rw [G.toMWG.proposition_8_E_1 G.toMWG_isPrior]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun ht =>
    forall_congr' fun a => ?_
  rw [G.interim_eq_condPayoff α i t ht, G.interim_eq_condPayoff α i t ht]

/-- If every signal of every player has positive probability, the two definitions of Bayesian-Nash
equilibrium agree. In general Krishna's implies MWG's. -/
theorem isBNE_iff_toMWG [∀ i, DecidableEq (X i)] (α : ∀ i, X i → A i) :
    (G.IsBNE α → G.toMWG.IsBNE α) ∧
      ((∀ i t, 0 < G.toMWG.typeProb i t) → (G.IsBNE α ↔ G.toMWG.IsBNE α)) := by
  refine ⟨fun h => (G.toMWG_isBNE_iff α).2 fun i t _ a => h i t a, fun hpos => ?_⟩
  exact ⟨fun h => (G.toMWG_isBNE_iff α).2 fun i t _ a => h i t a,
    fun h i t a => (G.toMWG_isBNE_iff α).1 h i t (hpos i t) a⟩

/-- Every Bayesian game of MWG with a prior distribution is the game of an `IncompleteGame`. -/
theorem exists_toMWG_eq (M : MWG.SimultaneousMoveGames.BayesianGame ι A X) (hM : M.IsPrior) :
    ∃ G : IncompleteGame A X, G.toMWG = M := by
  set P : Measure (∀ j, X j) := ∑ x, ENNReal.ofReal (M.prior x) • Measure.dirac x with hP
  have hsing : ∀ x, P {x} = ENNReal.ofReal (M.prior x) := by
    intro x
    rw [hP, Measure.finsetSum_apply, Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · exact fun h => absurd (Finset.mem_univ x) h
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp only [hsing]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hM.1 x, hM.2, ENNReal.ofReal_one]
  obtain ⟨S, hS⟩ := exists_signalStructure P hprob
  refine ⟨⟨S, M.payoff⟩, ?_⟩
  have : (fun x => S.prior.real {x}) = M.prior := by
    funext x
    rw [hS, measureReal_def, hsing, ENNReal.toReal_ofReal (hM.1 x)]
  unfold toMWG
  rw [this]

end IncompleteGame

/-! ### Examples with two players, two signals and two actions -/

/-- A signal that is `true` with probability `p`. -/
noncomputable def bernoulliSignal (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- It is a probability measure for `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliSignal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliSignal p) := by
  refine ⟨?_⟩
  simp [bernoulliSignal, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]

/-- Expectations with respect to a binary signal. -/
theorem integral_bernoulliSignal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : Bool → ℝ) :
    ∫ b, g b ∂(bernoulliSignal p) = p * g true + (1 - p) * g false := by
  rw [bernoulliSignal, integral_add_measure (Integrable.of_finite.smul_measure (by simp))
    (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (sub_nonneg.2 h1), smul_eq_mul, smul_eq_mul]

/-- Two independent binary signals: player `false`'s is `true` with probability `1/2`, player
`true`'s with probability `p`. -/
noncomputable def binarySignals (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    SignalStructure (fun _ : Bool => Bool) :=
  have : ∀ i : Bool, IsProbabilityMeasure (bernoulliSignal (if i then p else 1 / 2)) := fun i => by
    cases i
    · exact isProbabilityMeasure_bernoulliSignal (by norm_num) (by norm_num)
    · exact isProbabilityMeasure_bernoulliSignal h0 h1
  SignalStructure.indep fun i : Bool => bernoulliSignal (if i then p else 1 / 2)

/-- The interim payoff of player `false` with binary signals, when the payoff does not depend on his
own signal. -/
theorem interim_binarySignals {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (u : Bool → (Bool → Bool) → (Bool → Bool) → ℝ) (α : Bool → Bool → Bool) (t a : Bool)
    (g : Bool → ℝ)
    (hg : ∀ x : Bool → Bool,
      u false (Function.update (playAt α x) false a) (Function.update x false t) = g (x true)) :
    IncompleteGame.interim ⟨binarySignals p h0 h1, u⟩ α false t a =
      p * g true + (1 - p) * g false := by
  have : ∀ i : Bool, IsProbabilityMeasure (bernoulliSignal (if i then p else 1 / 2)) := fun i => by
    cases i
    · exact isProbabilityMeasure_bernoulliSignal (by norm_num) (by norm_num)
    · exact isProbabilityMeasure_bernoulliSignal h0 h1
  refine (IncompleteGame.interim_indep _ u α false t a (measurable_of_finite _)).trans ?_
  simp only [hg]
  have hev := measurePreserving_eval
    (fun i : Bool => bernoulliSignal (if i then p else 1 / 2)) true
  have := integral_map (μ := Measure.pi fun i : Bool => bernoulliSignal (if i then p else 1 / 2))
    (measurable_pi_apply true).aemeasurable (f := g)
    (measurable_of_finite g).aestronglyMeasurable
  refine this.symm.trans ?_
  have hmap : (Measure.pi fun i : Bool => bernoulliSignal (if i then p else 1 / 2)).map
      (fun x => x true) = bernoulliSignal p := by simpa using hev.map_eq
  rw [hmap]
  exact integral_bernoulliSignal h0 h1 g

/-- Each player wants to match his own signal: `u_i(a, x) = 1` if `a_i = x_i`, else `0`. -/
noncomputable def matchGame : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) where
  signals := binarySignals (1 / 2) (by norm_num) (by norm_num)
  payoff i a x := if a i = x i then 1 else 0

/-- A game with a dominant strategy equilibrium: reporting one's own signal dominates every other
strategy in `matchGame`. It is also an ex post and an undominated equilibrium. -/
theorem matchGame_isDominantEq : matchGame.IsDominantEq (fun _ t => t) ∧
    matchGame.IsExPost (fun _ t => t) ∧ matchGame.IsUndominatedEq (fun _ t => t) := by
  have h : matchGame.IsDominantEq (fun _ t => t) := by
    intro i α' hα'
    refine ⟨fun x a => ?_, ?_⟩
    · simp only [matchGame, Function.update_self, ↓reduceIte]
      split_ifs <;> norm_num
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 hα'
      refine ⟨fun _ => t, fun _ => t, ?_⟩
      simp only [matchGame, Function.update_self, ↓reduceIte, ht]
      norm_num
  exact ⟨h, IncompleteGame.claim_F_c h (IncompleteGame.interimIntegrable_of_finite _),
    h.isUndominatedEq (IncompleteGame.interimIntegrable_of_finite _)⟩

/-- Both players want to choose the same action, whatever the signals. -/
noncomputable def coordGame : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) where
  signals := binarySignals (1 / 2) (by norm_num) (by norm_num)
  payoff _ a _ := if a false = a true then 1 else 0

/-- The first inclusion on p. 297 can be strict: in `coordGame` both playing `true` is an ex post
equilibrium but not a dominant strategy equilibrium. -/
theorem claim_F_e_strict_left :
    coordGame.IsExPost (fun _ _ => true) ∧ ¬ coordGame.IsDominantEq (fun _ _ => true) := by
  constructor
  · refine IncompleteGame.NoRegret.isExPost ?_ (IncompleteGame.interimIntegrable_of_finite _)
    intro i x a
    simp only [coordGame, playAt, ↓reduceIte]
    split_ifs <;> norm_num
  · intro h
    have := (h false).isAlwaysOptimal (fun _ => true) (fun _ => false) false
    simp [coordGame] at this
    norm_num at this

/-- Player `false` wants to guess the signal of player `true`. -/
noncomputable def guessGame : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) where
  signals := binarySignals (1 / 2) (by norm_num) (by norm_num)
  payoff i a x := if i = false ∧ a false = x true then 1 else 0

/-- The second inclusion on p. 297 can be strict: in `guessGame` always guessing `true` is a
Bayesian-Nash equilibrium, since each guess is right with probability `1/2`, but not an ex post
equilibrium. -/
theorem claim_F_e_strict_right :
    guessGame.IsBNE (fun _ _ => true) ∧ ¬ guessGame.IsExPost (fun _ _ => true) := by
  constructor
  · intro i t a
    cases i
    · have hval : ∀ b : Bool, guessGame.interim (fun _ _ => true) false t b = 1 / 2 := by
        intro b
        refine (interim_binarySignals _ _ _ _ t b (fun s => if b = s then 1 else 0)
          fun x => ?_).trans ?_
        · simp
        · cases b <;> norm_num
      rw [hval, hval]
    · refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
      simp [IncompleteGame.devPayoff, guessGame]
  · rintro ⟨-, h⟩
    have := h false (fun _ => false) false
    simp [guessGame, playAt] at this
    norm_num at this

/-- Dominance in the book's sense (Krishna, p. 296) needs a strict inequality against *every* other
strategy. When all actions give the same payoff every strategy is optimal whatever the others do,
so every profile is an ex post equilibrium, but no strategy is dominant. -/
theorem claim_F_g (S : SignalStructure (fun _ : Bool => Bool)) :
    let G : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) := ⟨S, fun _ _ _ => 0⟩
    (∀ i α, G.IsAlwaysOptimal i α) ∧ (∀ α, G.IsExPost α) ∧ ∀ i α, ¬ G.IsDominant i α := by
  intro G
  refine ⟨fun i α x a b => le_rfl, fun α => IncompleteGame.NoRegret.isExPost
    (fun i x a => le_rfl) (IncompleteGame.interimIntegrable_of_finite _), fun i α h => ?_⟩
  have hne : (fun t => !(α t)) ≠ α := fun h' => by simpa using congrFun h' true
  obtain ⟨x, a, hlt⟩ := (h _ hne).2
  exact lt_irrefl _ hlt

/-- Krishna, p. 298, calls interim dominance weaker than dominance. As printed this fails: here
player `true`'s signal is surely `false`, and player `false` gains from the action `true` only if
that signal is `true`. The action `true` dominates `false`, but the interim payoffs are equal. For
the corrected statement see `IncompleteGame.claim_F_f`. -/
theorem claim_F_h_printed_false :
    let G : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) :=
      ⟨binarySignals 0 le_rfl zero_le_one,
        fun i a x => if i = false ∧ a false = true ∧ x true = true then 1 else 0⟩
    G.Dominates false (fun _ => true) (fun _ => false) ∧
      ¬ G.InterimDominates false (fun _ => true) (fun _ => false) := by
  intro G
  refine ⟨⟨fun x a => ?_, fun _ => true, fun _ => true, ?_⟩, ?_⟩
  · simp only [G, Function.update_self]
    split_ifs <;> simp_all
  · simp [G]
  · rintro ⟨-, β, t, hlt⟩
    have h1 : G.interim β false t true = 0 := by
      refine (interim_binarySignals le_rfl zero_le_one _ β t true (fun s => if s then 1 else 0)
        fun x => ?_).trans ?_
      · simp
      · norm_num
    have h2 : G.interim β false t false = 0 := by
      refine (interim_binarySignals le_rfl zero_le_one _ β t false (fun _ => 0)
        fun x => ?_).trans ?_
      · simp
      · norm_num
    rw [h1, h2] at hlt
    exact lt_irrefl _ hlt

/-- Interim dominance does not imply dominance (Krishna, p. 298): the action `true` gives player
`false` the payoff `3` or `-1` with equal chances and `false` gives `0`. -/
theorem claim_F_i :
    let G : IncompleteGame (fun _ : Bool => Bool) (fun _ : Bool => Bool) :=
      ⟨binarySignals (1 / 2) (by norm_num) (by norm_num),
        fun i a x => if i = false ∧ a false = true then (if x true then 3 else -1) else 0⟩
    G.InterimDominates false (fun _ => true) (fun _ => false) ∧
      ¬ G.Dominates false (fun _ => true) (fun _ => false) := by
  intro G
  have h1 : ∀ β t, G.interim β false t true = 1 := by
    intro β t
    refine (interim_binarySignals _ _ _ β t true (fun s => if s then 3 else -1)
      fun x => ?_).trans ?_
    · simp
    · norm_num
  have h2 : ∀ β t, G.interim β false t false = 0 := by
    intro β t
    refine (interim_binarySignals _ _ _ β t false (fun _ => 0) fun x => ?_).trans ?_
    · simp
    · norm_num
  refine ⟨⟨fun β t => ?_, fun _ _ => true, true, ?_⟩, fun h => ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h1, h2]; norm_num
  · have := h.1 (fun _ => false) (fun _ => false)
    simp [G] at this
    norm_num at this

end Krishna.Foundations

set_option linter.style.longLine false
#print axioms Krishna.Foundations.ValueDist
#print axioms Krishna.Foundations.ValueDist.mk
#print axioms Krishna.Foundations.ValueDist.ω
#print axioms Krishna.Foundations.ValueDist.f
#print axioms Krishna.Foundations.ValueDist.ω_pos
#print axioms Krishna.Foundations.ValueDist.f_nonneg
#print axioms Krishna.Foundations.ValueDist.f_pos
#print axioms Krishna.Foundations.ValueDist.f_zero
#print axioms Krishna.Foundations.ValueDist.f_cont
#print axioms Krishna.Foundations.ValueDist.f_int
#print axioms Krishna.Foundations.ValueDist.f_one
#print axioms Krishna.Foundations.ValueDist.law
#print axioms Krishna.Foundations.ValueDist.F
#print axioms Krishna.Foundations.ValueDist.isProbabilityMeasure_law
#print axioms Krishna.Foundations.openSupport
#print axioms Krishna.Foundations.closedSupport
#print axioms Krishna.Foundations.upperEnd
#print axioms Krishna.Foundations.mem_openSupport
#print axioms Krishna.Foundations.mem_closedSupport
#print axioms Krishna.Foundations.openSupport_top
#print axioms Krishna.Foundations.openSupport_coe
#print axioms Krishna.Foundations.closedSupport_top
#print axioms Krishna.Foundations.closedSupport_coe
#print axioms Krishna.Foundations.openSupport_subset_closedSupport
#print axioms Krishna.Foundations.isOpen_openSupport
#print axioms Krishna.Foundations.measurableSet_openSupport
#print axioms Krishna.Foundations.ordConnected_openSupport
#print axioms Krishna.Foundations.ordConnected_closedSupport
#print axioms Krishna.Foundations.openSupport_convex
#print axioms Krishna.Foundations.closedSupport_convex
#print axioms Krishna.Foundations.upperEnd_top
#print axioms Krishna.Foundations.upperEnd_coe
#print axioms Krishna.Foundations.exists_real_between
#print axioms Krishna.Foundations.openSupport_nonempty
#print axioms Krishna.Foundations.eventually_upperEnd
#print axioms Krishna.Foundations.upperEnd_neBot
#print axioms Krishna.Foundations.upperEnd_isCountablyGenerated
#print axioms Krishna.Foundations.exists_seq_upperEnd
#print axioms Krishna.Foundations.closedSupport_ae_eq_openSupport
#print axioms Krishna.Foundations.aecover_openSupport
#print axioms Krishna.Foundations.ValueDist.f_aemeasurable
#print axioms Krishna.Foundations.ValueDist.f_continuousOn
#print axioms Krishna.Foundations.ValueDist.f_pos_of_mem
#print axioms Krishna.Foundations.ValueDist.f_ae_eq_indicator
#print axioms Krishna.Foundations.ValueDist.law_absolutelyContinuous
#print axioms Krishna.Foundations.ValueDist.noAtoms_law
#print axioms Krishna.Foundations.ValueDist.law_apply
#print axioms Krishna.Foundations.ValueDist.law_real_apply
#print axioms Krishna.Foundations.ValueDist.F_eq_measureReal
#print axioms Krishna.Foundations.ValueDist.law_Iic
#print axioms Krishna.Foundations.ValueDist.F_eq_cdf
#print axioms Krishna.Foundations.ValueDist.ae_mem_openSupport
#print axioms Krishna.Foundations.ValueDist.F_nonneg
#print axioms Krishna.Foundations.ValueDist.F_le_one
#print axioms Krishna.Foundations.ValueDist.F_mono
#print axioms Krishna.Foundations.ValueDist.F_sub_F
#print axioms Krishna.Foundations.ValueDist.F_continuous
#print axioms Krishna.Foundations.ValueDist.F_eq_zero
#print axioms Krishna.Foundations.ValueDist.F_zero
#print axioms Krishna.Foundations.ValueDist.F_eq_one
#print axioms Krishna.Foundations.ValueDist.F_eq_integral
#print axioms Krishna.Foundations.ValueDist.F_tendsto_atTop
#print axioms Krishna.Foundations.ValueDist.F_tendsto_upperEnd
#print axioms Krishna.Foundations.ValueDist.F_tendsto_zero
#print axioms Krishna.Foundations.ValueDist.F_strictMonoOn
#print axioms Krishna.Foundations.ValueDist.F_strictMonoOn_of_lt
#print axioms Krishna.Foundations.ValueDist.F_pos
#print axioms Krishna.Foundations.ValueDist.F_lt_one
#print axioms Krishna.Foundations.ValueDist.one_sub_F_pos
#print axioms Krishna.Foundations.ValueDist.F_mem_Ioo
#print axioms Krishna.Foundations.ValueDist.hasDerivAt_F
#print axioms Krishna.Foundations.ValueDist.hasDerivAt_F_of_ne
#print axioms Krishna.Foundations.ValueDist.deriv_F
#print axioms Krishna.Foundations.ValueDist.law_real_Ioc
#print axioms Krishna.Foundations.ValueDist.law_real_Iio
#print axioms Krishna.Foundations.ValueDist.law_real_Ioi
#print axioms Krishna.Foundations.ValueDist.law_real_Ici
#print axioms Krishna.Foundations.ValueDist.law_Ioi
#print axioms Krishna.Foundations.ValueDist.integral_f_Ioi
#print axioms Krishna.Foundations.ValueDist.law_eq_of_F_eq
#print axioms Krishna.Foundations.ValueDist.integral_law
#print axioms Krishna.Foundations.ValueDist.integrable_law_iff
#print axioms Krishna.Foundations.ValueDist.setIntegral_law
#print axioms Krishna.Foundations.ValueDist.integral_law_openSupport
#print axioms Krishna.Foundations.ValueDist.lintegral_law
#print axioms Krishna.Foundations.ValueDist.mean
#print axioms Krishna.Foundations.ValueDist.mean_eq
#print axioms Krishna.Foundations.ValueDist.integrable_of_bounded
#print axioms Krishna.Foundations.ValueDist.integrable_id_of_finite
#print axioms Krishna.Foundations.ValueDist.intervalIntegrable_id_mul_f
#print axioms Krishna.Foundations.ValueDist.lintegral_id_eq_tail
#print axioms Krishna.Foundations.ValueDist.mean_eq_integral_tail
#print axioms Krishna.Foundations.ValueDist.condBelow
#print axioms Krishna.Foundations.ValueDist.condMeanBelow
#print axioms Krishna.Foundations.ValueDist.setIntegral_law_Iio
#print axioms Krishna.Foundations.ValueDist.condBelow_eq_cond
#print axioms Krishna.Foundations.ValueDist.condMeanBelow_eq_cond
#print axioms Krishna.Foundations.ValueDist.F_mul_condMeanBelow
#print axioms Krishna.Foundations.ValueDist.integral_id_mul_f
#print axioms Krishna.Foundations.ValueDist.equation_A_2
#print axioms Krishna.Foundations.ValueDist.figure_A_1
#print axioms Krishna.Foundations.ValueDist.condMeanBelow_eq
#print axioms Krishna.Foundations.ValueDist.condMeanBelow_mem_Ioo
#print axioms Krishna.Foundations.ValueDist.quantile
#print axioms Krishna.Foundations.ValueDist.exists_F_eq
#print axioms Krishna.Foundations.ValueDist.quantile_mem
#print axioms Krishna.Foundations.ValueDist.F_quantile
#print axioms Krishna.Foundations.ValueDist.F_injOn
#print axioms Krishna.Foundations.ValueDist.quantile_F
#print axioms Krishna.Foundations.ValueDist.quantile_strictMonoOn
#print axioms Krishna.Foundations.ValueDist.quantile_le_iff
#print axioms Krishna.Foundations.ValueDist.quantile_continuousOn
#print axioms Krishna.Foundations.ValueDist.hasDerivAt_quantile
#print axioms Krishna.Foundations.ValueDist.map_F_law
#print axioms Krishna.Foundations.ValueDist.map_quantile
#print axioms Krishna.Foundations.ValueDist.ofCDF_aux
#print axioms Krishna.Foundations.ValueDist.ofCDF
#print axioms Krishna.Foundations.ValueDist.F_eq_of_hasDerivAt
#print axioms Krishna.Foundations.ValueDist.ofCDF_f
#print axioms Krishna.Foundations.ValueDist.ofCDF_F
#print axioms Krishna.Foundations.ValueDist.uniformDist
#print axioms Krishna.Foundations.ValueDist.uniformDist_ω
#print axioms Krishna.Foundations.ValueDist.uniformDist_f
#print axioms Krishna.Foundations.ValueDist.uniformDist_F
#print axioms Krishna.Foundations.ValueDist.uniformDist_mean
#print axioms Krishna.Foundations.ValueDist.uniformDist_condMeanBelow
#print axioms Krishna.Foundations.ValueDist.powerDist
#print axioms Krishna.Foundations.ValueDist.powerDist_ω
#print axioms Krishna.Foundations.ValueDist.powerDist_f
#print axioms Krishna.Foundations.ValueDist.powerDist_F
#print axioms Krishna.Foundations.ValueDist.powerDist_mean
#print axioms Krishna.Foundations.ValueDist.powerDist_condMeanBelow
#print axioms Krishna.Foundations.ValueDist.expDist
#print axioms Krishna.Foundations.ValueDist.expDist_ω
#print axioms Krishna.Foundations.ValueDist.expDist_f
#print axioms Krishna.Foundations.ValueDist.expDist_F
#print axioms Krishna.Foundations.tailSupport
#print axioms Krishna.Foundations.measurableSet_tailSupport
#print axioms Krishna.Foundations.tailSupport_subset
#print axioms Krishna.Foundations.Ioc_subset_tailSupport
#print axioms Krishna.Foundations.mem_openSupport_of_mem_Ioc
#print axioms Krishna.Foundations.ValueDist.hazardRate
#print axioms Krishna.Foundations.ValueDist.hazardRate_nonneg
#print axioms Krishna.Foundations.ValueDist.hazardRate_pos
#print axioms Krishna.Foundations.ValueDist.hazardRate_continuousOn
#print axioms Krishna.Foundations.ValueDist.hazardRate_eq_limit
#print axioms Krishna.Foundations.ValueDist.hasDerivAt_log_one_sub_F
#print axioms Krishna.Foundations.ValueDist.integral_hazardRate
#print axioms Krishna.Foundations.ValueDist.equation_A_3
#print axioms Krishna.Foundations.ValueDist.equation_A_4
#print axioms Krishna.Foundations.ValueDist.F_eq_of_hazardRate_eq
#print axioms Krishna.Foundations.ValueDist.ofHazardRate
#print axioms Krishna.Foundations.ValueDist.exists_dist_of_hazardRate
#print axioms Krishna.Foundations.ValueDist.integral_mul_exp_neg
#print axioms Krishna.Foundations.ValueDist.density_of_nonneg_hazardRate
#print axioms Krishna.Foundations.ValueDist.hazardRate_unbounded
#print axioms Krishna.Foundations.ValueDist.hazardRate_tendsto_atTop
#print axioms Krishna.Foundations.ValueDist.expDist_hazardRate
#print axioms Krishna.Foundations.ValueDist.hazardRate_tendsto_printed_false
#print axioms Krishna.Foundations.ValueDist.lintegral_inv_hazardRate
#print axioms Krishna.Foundations.ValueDist.mean_eq_integral_inv_hazardRate
#print axioms Krishna.Foundations.ValueDist.F_of_const_hazardRate
#print axioms Krishna.Foundations.ValueDist.expDist_mean
#print axioms Krishna.Foundations.ValueDist.reverseHazardRate
#print axioms Krishna.Foundations.ValueDist.reverseHazardRate_nonneg
#print axioms Krishna.Foundations.ValueDist.reverseHazardRate_pos
#print axioms Krishna.Foundations.ValueDist.reverseHazardRate_continuousOn
#print axioms Krishna.Foundations.ValueDist.hasDerivAt_log_F
#print axioms Krishna.Foundations.ValueDist.integral_reverseHazardRate
#print axioms Krishna.Foundations.ValueDist.equation_A_5
#print axioms Krishna.Foundations.ValueDist.eventually_openSupport_zero
#print axioms Krishna.Foundations.ValueDist.equation_A_6
#print axioms Krishna.Foundations.ValueDist.setIntegral_tailSupport_eq
#print axioms Krishna.Foundations.ValueDist.tendsto_tailSupport_zero
#print axioms Krishna.Foundations.ValueDist.exists_dist_of_reverseHazardRate
#print axioms Krishna.Foundations.ValueDist.density_of_nonneg_reverseHazardRate
#print axioms Krishna.Foundations.oscHazard
#print axioms Krishna.Foundations.oscPrimitive
#print axioms Krishna.Foundations.oscHazard_ge_one
#print axioms Krishna.Foundations.oscHazard_continuousOn
#print axioms Krishna.Foundations.hasDerivAt_oscPrimitive
#print axioms Krishna.Foundations.oscHazard_integral
#print axioms Krishna.Foundations.tendsto_inv_one_sub
#print axioms Krishna.Foundations.oscPrimitive_ge
#print axioms Krishna.Foundations.hazardRate_tendsto_printed_false_finite
#print axioms Krishna.Foundations.condExpDensity
#print axioms Krishna.Foundations.condExpDensity_mul_marginal
#print axioms Krishna.Foundations.iterated_expectation_general
#print axioms Krishna.Foundations.JointDist
#print axioms Krishna.Foundations.JointDist.mk
#print axioms Krishna.Foundations.JointDist.ωX
#print axioms Krishna.Foundations.JointDist.ωY
#print axioms Krishna.Foundations.JointDist.f
#print axioms Krishna.Foundations.JointDist.ωX_pos
#print axioms Krishna.Foundations.JointDist.ωY_pos
#print axioms Krishna.Foundations.JointDist.f_nonneg
#print axioms Krishna.Foundations.JointDist.f_pos
#print axioms Krishna.Foundations.JointDist.f_zero
#print axioms Krishna.Foundations.JointDist.f_cont
#print axioms Krishna.Foundations.JointDist.f_int
#print axioms Krishna.Foundations.JointDist.f_one
#print axioms Krishna.Foundations.JointDist.law
#print axioms Krishna.Foundations.JointDist.f_ofReal_aemeasurable
#print axioms Krishna.Foundations.JointDist.isProbabilityMeasure_law
#print axioms Krishna.Foundations.JointDist.integral_law
#print axioms Krishna.Foundations.JointDist.setIntegral_law
#print axioms Krishna.Foundations.JointDist.integrable_law_iff
#print axioms Krishna.Foundations.JointDist.law_real_apply
#print axioms Krishna.Foundations.JointDist.prob_rectangle
#print axioms Krishna.Foundations.JointDist.margX
#print axioms Krishna.Foundations.JointDist.margY
#print axioms Krishna.Foundations.JointDist.swap
#print axioms Krishna.Foundations.JointDist.swap_margX
#print axioms Krishna.Foundations.JointDist.swap_margY
#print axioms Krishna.Foundations.JointDist.margX_eq
#print axioms Krishna.Foundations.JointDist.margX_nonneg
#print axioms Krishna.Foundations.JointDist.margY_nonneg
#print axioms Krishna.Foundations.JointDist.integrable_margX
#print axioms Krishna.Foundations.JointDist.integrable_margY
#print axioms Krishna.Foundations.JointDist.integral_margX
#print axioms Krishna.Foundations.JointDist.integral_margY
#print axioms Krishna.Foundations.JointDist.map_fst_law
#print axioms Krishna.Foundations.JointDist.map_swap_law
#print axioms Krishna.Foundations.JointDist.map_snd_law
#print axioms Krishna.Foundations.JointDist.margX_pos
#print axioms Krishna.Foundations.JointDist.margY_pos
#print axioms Krishna.Foundations.JointDist.ae_margX_pos
#print axioms Krishna.Foundations.JointDist.margDistX
#print axioms Krishna.Foundations.JointDist.f_uncurry_zero
#print axioms Krishna.Foundations.JointDist.indepFun_iff
#print axioms Krishna.Foundations.JointDist.product
#print axioms Krishna.Foundations.JointDist.product_margX
#print axioms Krishna.Foundations.JointDist.product_margY
#print axioms Krishna.Foundations.JointDist.product_indepFun
#print axioms Krishna.Foundations.JointDist.condDensity
#print axioms Krishna.Foundations.JointDist.condMean
#print axioms Krishna.Foundations.JointDist.condExpect
#print axioms Krishna.Foundations.JointDist.condDensity_nonneg
#print axioms Krishna.Foundations.JointDist.condDist
#print axioms Krishna.Foundations.JointDist.condDist_mean
#print axioms Krishna.Foundations.JointDist.condDensity_of_indep
#print axioms Krishna.Foundations.JointDist.margY_expect
#print axioms Krishna.Foundations.JointDist.iterated_expectation_fun
#print axioms Krishna.Foundations.JointDist.iterated_expectation
#print axioms Krishna.Foundations.JointDist.condExpect_aestronglyMeasurable
#print axioms Krishna.Foundations.JointDist.condExpect_eq_condExp
#print axioms Krishna.Foundations.ValueDist.FirstOrderDominates
#print axioms Krishna.Foundations.ValueDist.firstOrderDominates_iff
#print axioms Krishna.Foundations.ValueDist.firstOrderDominates_of_openSupport
#print axioms Krishna.Foundations.ValueDist.FirstOrderDominates.refl
#print axioms Krishna.Foundations.ValueDist.FirstOrderDominates.trans
#print axioms Krishna.Foundations.ValueDist.FirstOrderDominates.openSupport_subset
#print axioms Krishna.Foundations.ValueDist.FirstOrderDominates.coupling
#print axioms Krishna.Foundations.ValueDist.FirstOrderDominates.integral_mono
#print axioms Krishna.Foundations.ValueDist.FirstOrderDominates.mean_le
#print axioms Krishna.Foundations.ValueDist.firstOrderDominates_of_integral
#print axioms Krishna.Foundations.ValueDist.integral_eq_tail
#print axioms Krishna.Foundations.ValueDist.integral_sub_integral_eq
#print axioms Krishna.Foundations.ValueDist.HazardRateDominates
#print axioms Krishna.Foundations.ValueDist.HazardRateDominates.refl
#print axioms Krishna.Foundations.ValueDist.HazardRateDominates.trans
#print axioms Krishna.Foundations.ValueDist.HazardRateDominates.firstOrderDominates
#print axioms Krishna.Foundations.ValueDist.ReverseHazardRateDominates
#print axioms Krishna.Foundations.ValueDist.ReverseHazardRateDominates.refl
#print axioms Krishna.Foundations.ValueDist.ReverseHazardRateDominates.trans
#print axioms Krishna.Foundations.ValueDist.ReverseHazardRateDominates.firstOrderDominates
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates.refl
#print axioms Krishna.Foundations.ValueDist.likelihoodRatioDominates_iff_monotoneOn
#print axioms Krishna.Foundations.ValueDist.likelihoodRatioDominates_iff_mul
#print axioms Krishna.Foundations.ValueDist.likelihoodRatioDominates_iff_up
#print axioms Krishna.Foundations.ValueDist.likelihoodRatioDominates_iff_down
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates.trans
#print axioms Krishna.Foundations.ValueDist.ae_mem_or_f_eq_zero
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates.one_sub_div
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates.hazardRateDominates
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates.F_div
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates.reverseHazardRateDominates
#print axioms Krishna.Foundations.ValueDist.figure_B_2
#print axioms Krishna.Foundations.ValueDist.LikelihoodRatioDominates.single_crossing
#print axioms Krishna.Foundations.spread_supergradient
#print axioms Krishna.Foundations.meanPreservingSpread_of_coupling
#print axioms Krishna.Foundations.tailMean
#print axioms Krishna.Foundations.collapse
#print axioms Krishna.Foundations.collapse_measurable
#print axioms Krishna.Foundations.tailMean_mul
#print axioms Krishna.Foundations.le_tailMean
#print axioms Krishna.Foundations.collapse_ae
#print axioms Krishna.Foundations.collapse_split
#print axioms Krishna.Foundations.collapse_mean
#print axioms Krishna.Foundations.integrable_min
#print axioms Krishna.Foundations.min_le_collapse
#print axioms Krishna.Foundations.min_collapse_eq
#print axioms Krishna.Foundations.collapse_pos
#print axioms Krishna.Foundations.isMWGDist_collapse
#print axioms Krishna.Foundations.collapse_tendsto
#print axioms Krishna.Foundations.tendsto_excess
#print axioms Krishna.Foundations.exists_truncated_coupling
#print axioms Krishna.Foundations.cutAt
#print axioms Krishna.Foundations.cutAt_eq
#print axioms Krishna.Foundations.abs_cutAt_le
#print axioms Krishna.Foundations.cutAt_error
#print axioms Krishna.Foundations.exists_coupling_of_min
#print axioms Krishna.Foundations.meanPreservingSpread_of_min
#print axioms Krishna.Foundations.ValueDist.IsSpreadOf
#print axioms Krishna.Foundations.ValueDist.SecondOrderDominates
#print axioms Krishna.Foundations.ValueDist.SecondOrderDominates.refl
#print axioms Krishna.Foundations.ValueDist.SecondOrderDominates.trans
#print axioms Krishna.Foundations.ValueDist.IsSpreadOf.mean_eq
#print axioms Krishna.Foundations.ValueDist.concave_aestronglyMeasurable
#print axioms Krishna.Foundations.ValueDist.exists_supergradient
#print axioms Krishna.Foundations.ValueDist.IsSpreadOf.secondOrderDominates
#print axioms Krishna.Foundations.ValueDist.integral_min
#print axioms Krishna.Foundations.ValueDist.IntegralCondition
#print axioms Krishna.Foundations.ValueDist.IntegralCondition.all
#print axioms Krishna.Foundations.ValueDist.tendsto_integral_min
#print axioms Krishna.Foundations.ValueDist.tendsto_integral_gap
#print axioms Krishna.Foundations.ValueDist.mean_eq_iff_of_finite
#print axioms Krishna.Foundations.ValueDist.SecondOrderDominates.mean_eq
#print axioms Krishna.Foundations.ValueDist.SecondOrderDominates.integralCondition
#print axioms Krishna.Foundations.ValueDist.IntegralCondition.isSpreadOf
#print axioms Krishna.Foundations.ValueDist.secondOrderDominates_iff_isSpreadOf
#print axioms Krishna.Foundations.ValueDist.secondOrderDominates_iff_integralCondition
#print axioms Krishna.Foundations.ValueDist.secondOrderDominates_iff_of_finite
#print axioms Krishna.Foundations.ValueDist.ofUnitCDF
#print axioms Krishna.Foundations.ValueDist.ofUnitCDF_ω
#print axioms Krishna.Foundations.ValueDist.ofUnitCDF_f
#print axioms Krishna.Foundations.ValueDist.ofUnitCDF_F
#print axioms Krishna.Foundations.ValueDist.reverseOnlyDist
#print axioms Krishna.Foundations.ValueDist.hazardOnlyDist
#print axioms Krishna.Foundations.ValueDist.figure_B_2_strict_reverse
#print axioms Krishna.Foundations.ValueDist.figure_B_2_strict_hazard
#print axioms Krishna.Foundations.ValueDist.powerDist_likelihoodRatioDominates
#print axioms Krishna.Foundations.ValueDist.peakedDist
#print axioms Krishna.Foundations.ValueDist.peakedDist_secondOrderDominates
#print axioms Krishna.Foundations.JointDist.sumDensity
#print axioms Krishna.Foundations.JointDist.integral_sumDensity_section
#print axioms Krishna.Foundations.JointDist.integrable_sumDensity
#print axioms Krishna.Foundations.JointDist.sumDist
#print axioms Krishna.Foundations.JointDist.sumDist_not_indep
#print axioms Krishna.Foundations.measurePreserving_own_others
#print axioms Krishna.Foundations.lintegral_own_others
#print axioms Krishna.Foundations.integral_own_others
#print axioms Krishna.Foundations.ae_ne_of_ne
#print axioms Krishna.Foundations.orderStat
#print axioms Krishna.Foundations.orderStats
#print axioms Krishna.Foundations.orderStat_card_lt_iff_of_antitone
#print axioms Krishna.Foundations.orderStat_card_comp_equiv
#print axioms Krishna.Foundations.orderStat_comp_equiv
#print axioms Krishna.Foundations.orderStat_eq_of_antitone
#print axioms Krishna.Foundations.orderStats_eq_self
#print axioms Krishna.Foundations.exists_antitone_equiv
#print axioms Krishna.Foundations.exists_orderStat_rearrangement
#print axioms Krishna.Foundations.orderStat_le_iff
#print axioms Krishna.Foundations.orderStat_anti
#print axioms Krishna.Foundations.exists_orderStat_eq
#print axioms Krishna.Foundations.orderStat_mono
#print axioms Krishna.Foundations.orderStat_one_le_iff
#print axioms Krishna.Foundations.orderStat_one_lt_iff
#print axioms Krishna.Foundations.le_orderStat_one
#print axioms Krishna.Foundations.orderStat_one_eq_of_forall_le
#print axioms Krishna.Foundations.orderStat_one_eq_sup'
#print axioms Krishna.Foundations.orderStat_one_unique
#print axioms Krishna.Foundations.orderStat_two_eq_of_forall_le
#print axioms Krishna.Foundations.measurable_orderStat
#print axioms Krishna.Foundations.measurable_orderStats
#print axioms Krishna.Foundations.orderStatLaw
#print axioms Krishna.Foundations.orderStatCDF
#print axioms Krishna.Foundations.orderStat_measurePreserving_equiv
#print axioms Krishna.Foundations.map_orderStat_pi
#print axioms Krishna.Foundations.isProbabilityMeasure_orderStatLaw
#print axioms Krishna.Foundations.orderStatCDF_eq
#print axioms Krishna.Foundations.orderStat_measure_filter_eq
#print axioms Krishna.Foundations.orderStatCDF_eq_sum
#print axioms Krishna.Foundations.orderStatCDF_one
#print axioms Krishna.Foundations.orderStatCDF_two'
#print axioms Krishna.Foundations.orderStatCDF_two
#print axioms Krishna.Foundations.orderStatCDF_two_eq_one
#print axioms Krishna.Foundations.orderStatPoly
#print axioms Krishna.Foundations.orderStatPoly_succ
#print axioms Krishna.Foundations.orderStatPoly_mono
#print axioms Krishna.Foundations.orderStatCDF_le_of_cdf_le
#print axioms Krishna.Foundations.orderStat_law_real_Iic
#print axioms Krishna.Foundations.equation_C_1
#print axioms Krishna.Foundations.equation_C_2
#print axioms Krishna.Foundations.claim_C_a
#print axioms Krishna.Foundations.claim_C_b
#print axioms Krishna.Foundations.lintegral_eq_sum_strictMax
#print axioms Krishna.Foundations.lintegral_orderStat_one
#print axioms Krishna.Foundations.lintegral_orderStat_one_two
#print axioms Krishna.Foundations.orderStatLaw_one
#print axioms Krishna.Foundations.orderStatLaw_two_add
#print axioms Krishna.Foundations.lintegral_orderStat_two
#print axioms Krishna.Foundations.integrable_orderStat
#print axioms Krishna.Foundations.integral_orderStat_two
#print axioms Krishna.Foundations.condBelow
#print axioms Krishna.Foundations.condBelow_apply
#print axioms Krishna.Foundations.isFiniteKernel_condBelow
#print axioms Krishna.Foundations.orderStatLaw_one_Iio
#print axioms Krishna.Foundations.map_orderStat_one_two_eq_compProd
#print axioms Krishna.Foundations.condDistrib_orderStat_two
#print axioms Krishna.Foundations.orderStat_nullSingletonClass_law
#print axioms Krishna.Foundations.orderStat_measurable_f
#print axioms Krishna.Foundations.orderStat_F_nonneg
#print axioms Krishna.Foundations.orderStat_F_le_one
#print axioms Krishna.Foundations.orderStat_F_mono
#print axioms Krishna.Foundations.orderStat_law_Iic
#print axioms Krishna.Foundations.orderStat_lintegral_law
#print axioms Krishna.Foundations.highestPDF
#print axioms Krishna.Foundations.secondPDF
#print axioms Krishna.Foundations.topPairPDF
#print axioms Krishna.Foundations.secondCondPDF
#print axioms Krishna.Foundations.measurable_highestPDF
#print axioms Krishna.Foundations.measurable_secondPDF
#print axioms Krishna.Foundations.highestPDF_nonneg
#print axioms Krishna.Foundations.secondPDF_nonneg
#print axioms Krishna.Foundations.equation_C_4
#print axioms Krishna.Foundations.equation_C_5
#print axioms Krishna.Foundations.claim_C_c
#print axioms Krishna.Foundations.equation_C_3
#print axioms Krishna.Foundations.integral_orderStat_one_eq
#print axioms Krishna.Foundations.integral_orderStat_two_eq
#print axioms Krishna.Foundations.claim_C_d
#print axioms Krishna.Foundations.orderStat_integrable_mean
#print axioms Krishna.Foundations.measurable_topPairPDF
#print axioms Krishna.Foundations.claim_C_f
#print axioms Krishna.Foundations.claim_C_e
#print axioms Krishna.Foundations.claim_C_g
#print axioms Krishna.Foundations.ae_highestPDF_pos
#print axioms Krishna.Foundations.equation_C_6
#print axioms Krishna.Foundations.measurableSet_antitone_vec
#print axioms Krishna.Foundations.measurableSet_strictAnti_vec
#print axioms Krishna.Foundations.map_orderStats_of_symmetric
#print axioms Krishna.Foundations.volume_map_perm
#print axioms Krishna.Foundations.claim_C_h
#print axioms Krishna.Foundations.pi_law_eq_withDensity
#print axioms Krishna.Foundations.claim_C_i
#print axioms Krishna.Foundations.map_orderStats_pi
#print axioms Krishna.Foundations.orderStat_exists_F_eq_half
#print axioms Krishna.Foundations.claim_C_j
#print axioms Krishna.Foundations.Affiliated
#print axioms Krishna.Foundations.AffiliatedOn
#print axioms Krishna.Foundations.Affiliated.affiliatedOn
#print axioms Krishna.Foundations.affiliatedOn_univ
#print axioms Krishna.Foundations.AffiliatedOn.mono
#print axioms Krishna.Foundations.AffiliatedOn.indicator
#print axioms Krishna.Foundations.affiliated_indicator_iff
#print axioms Krishna.Foundations.isSublattice_pi_linearOrder
#print axioms Krishna.Foundations.isSublattice_prod_set
#print axioms Krishna.Foundations.isSublattice_Icc
#print axioms Krishna.Foundations.affiliated_eq_of_linearOrder
#print axioms Krishna.Foundations.affiliated_of_linearOrder
#print axioms Krishna.Foundations.Affiliated.const_mul
#print axioms Krishna.Foundations.Affiliated.mul
#print axioms Krishna.Foundations.affiliated_finset_prod
#print axioms Krishna.Foundations.Affiliated.comp
#print axioms Krishna.Foundations.affiliated_of_independent
#print axioms Krishna.Foundations.affiliated_of_independent_two
#print axioms Krishna.Foundations.Affiliated.comp_monotone
#print axioms Krishna.Foundations.Affiliated.change_of_variables
#print axioms Krishna.Foundations.affiliated_indicator_one
#print axioms Krishna.Foundations.supermodular_raise_one
#print axioms Krishna.Foundations.supermodular_of_pairwise
#print axioms Krishna.Foundations.affiliatedOn_iff_log_supermodular
#print axioms Krishna.Foundations.affiliatedOn_pi_iff_pairwise
#print axioms Krishna.Foundations.affiliated_prod_iff
#print axioms Krishna.Foundations.Affiliated.cross_le
#print axioms Krishna.Foundations.Affiliated.slice_le
#print axioms Krishna.Foundations.crossDeriv
#print axioms Krishna.Foundations.increasing_differences_iff_deriv
#print axioms Krishna.Foundations.equation_D_2_iff
#print axioms Krishna.Foundations.AffiliatedOn.closure
#print axioms Krishna.Foundations.equation_D_2_iff_closure
#print axioms Krishna.Foundations.affiliated_prod_iff_deriv
#print axioms Krishna.Foundations.AffLE
#print axioms Krishna.Foundations.AffiliatedLaw
#print axioms Krishna.Foundations.fourFunctions_add_le
#print axioms Krishna.Foundations.affiliatedLaw_of_linearOrder
#print axioms Krishna.Foundations.AffLE.of_forall_le
#print axioms Krishna.Foundations.AffLE.prod
#print axioms Krishna.Foundations.AffLE.map
#print axioms Krishna.Foundations.AffLE.pi_fin
#print axioms Krishna.Foundations.AffLE.pi
#print axioms Krishna.Foundations.affiliatedLaw_pi
#print axioms Krishna.Foundations.AffiliatedLaw.map_monotone
#print axioms Krishna.Foundations.affiliatedLaw_volume_pi
#print axioms Krishna.Foundations.AffiliatedLaw.prod
#print axioms Krishna.Foundations.affiliatedLaw_volume_prod
#print axioms Krishna.Foundations.AffLE.withDensity
#print axioms Krishna.Foundations.AffLE.withDensity_ofReal
#print axioms Krishna.Foundations.affiliatedLaw_withDensity
#print axioms Krishna.Foundations.StrongSetLE
#print axioms Krishna.Foundations.strongSetLE_self_iff
#print axioms Krishna.Foundations.strongSetLE_Icc
#print axioms Krishna.Foundations.strongSetLE_Iic
#print axioms Krishna.Foundations.strongSetLE_Ici
#print axioms Krishna.Foundations.strongSetLE_Iic_univ
#print axioms Krishna.Foundations.strongSetLE_univ_Ici
#print axioms Krishna.Foundations.strongSetLE_Iio
#print axioms Krishna.Foundations.strongSetLE_Iio_univ
#print axioms Krishna.Foundations.strongSetLE_Ioi
#print axioms Krishna.Foundations.StrongSetLE.pi
#print axioms Krishna.Foundations.StrongSetLE.prod
#print axioms Krishna.Foundations.AffLE.restrict
#print axioms Krishna.Foundations.AffLE.lintegral_mul_le
#print axioms Krishna.Foundations.affiliation_abs_max_le
#print axioms Krishna.Foundations.affiliation_tendsto_max
#print axioms Krishna.Foundations.AffLE.integral_mul_le_of_le
#print axioms Krishna.Foundations.AffLE.integral_div_le_of_le
#print axioms Krishna.Foundations.AffLE.integral_mul_le
#print axioms Krishna.Foundations.AffLE.integral_div_le
#print axioms Krishna.Foundations.AffLE.integral_div_le_of_antitone
#print axioms Krishna.Foundations.AffiliatedLaw.integral_mul_integral_le
#print axioms Krishna.Foundations.AffiliatedLaw.integral_cond_le
#print axioms Krishna.Foundations.integral_mul_integral_le_of_four
#print axioms Krishna.Foundations.AffiliatedOn.integral_right
#print axioms Krishna.Foundations.Affiliated.integral_right
#print axioms Krishna.Foundations.Affiliated.integral_left
#print axioms Krishna.Foundations.Affiliated.setIntegral_right
#print axioms Krishna.Foundations.Affiliated.integral_Iic_right
#print axioms Krishna.Foundations.glueCoords
#print axioms Krishna.Foundations.measurable_glueCoords
#print axioms Krishna.Foundations.Affiliated.glue
#print axioms Krishna.Foundations.Affiliated.marginal_pi
#print axioms Krishna.Foundations.map_fst_withDensity_prod
#print axioms Krishna.Foundations.map_fst_withDensity_ofReal
#print axioms Krishna.Foundations.IsDecreasingSort
#print axioms Krishna.Foundations.decreasingSort
#print axioms Krishna.Foundations.isDecreasingSort_decreasingSort
#print axioms Krishna.Foundations.antitone_rearrangement_unique
#print axioms Krishna.Foundations.IsDecreasingSort.eq_self
#print axioms Krishna.Foundations.IsDecreasingSort.comp_perm
#print axioms Krishna.Foundations.measurableSet_antitone
#print axioms Krishna.Foundations.isSublattice_antitone
#print axioms Krishna.Foundations.IsDecreasingSort.measurable
#print axioms Krishna.Foundations.ae_injective_pi
#print axioms Krishna.Foundations.measurePreserving_comp_perm
#print axioms Krishna.Foundations.lintegral_eq_factorial_mul
#print axioms Krishna.Foundations.integral_eq_factorial_mul
#print axioms Krishna.Foundations.orderStatDensity
#print axioms Krishna.Foundations.fin_cons_sup
#print axioms Krishna.Foundations.fin_cons_inf
#print axioms Krishna.Foundations.measurable_fin_cons
#print axioms Krishna.Foundations.Affiliated.fin_cons
#print axioms Krishna.Foundations.orderStatDensity_nonneg
#print axioms Krishna.Foundations.measurable_orderStatDensity
#print axioms Krishna.Foundations.affiliated_orderStatDensity
#print axioms Krishna.Foundations.map_orderStat_withDensity
#print axioms Krishna.Foundations.firstOrderStatDensity
#print axioms Krishna.Foundations.affiliated_orderStatDensity_blocks
#print axioms Krishna.Foundations.measurable_orderStatDensity_blocks
#print axioms Krishna.Foundations.affiliatedOn_firstOrderStatDensity
#print axioms Krishna.Foundations.affiliated_firstOrderStatDensity
#print axioms Krishna.Foundations.IsDecreasingSort.apply_zero
#print axioms Krishna.Foundations.map_firstOrderStat_withDensity
#print axioms Krishna.Foundations.firstOrderStatDensity_eq
#print axioms Krishna.Foundations.condMass
#print axioms Krishna.Foundations.condDensity
#print axioms Krishna.Foundations.condCdf
#print axioms Krishna.Foundations.condMass_nonneg
#print axioms Krishna.Foundations.condDensity_nonneg
#print axioms Krishna.Foundations.integrable_condDensity
#print axioms Krishna.Foundations.integral_condDensity
#print axioms Krishna.Foundations.condDensity_mul_condMass
#print axioms Krishna.Foundations.Affiliated.condDensity
#print axioms Krishna.Foundations.equation_D_3
#print axioms Krishna.Foundations.equation_D_3_iff
#print axioms Krishna.Foundations.condDensity_cross_le
#print axioms Krishna.Foundations.equation_D_4
#print axioms Krishna.Foundations.equation_D_4_iff
#print axioms Krishna.Foundations.condDensity_likelihood_ratio_monotoneOn
#print axioms Krishna.Foundations.condDensity_mul_integral_Ioi_le
#print axioms Krishna.Foundations.condDensity_mul_condCdf_le
#print axioms Krishna.Foundations.integral_Ioi_condDensity
#print axioms Krishna.Foundations.condCdf_mem_Icc
#print axioms Krishna.Foundations.condCdf_antitone
#print axioms Krishna.Foundations.condDensity_hazard_rate_le
#print axioms Krishna.Foundations.condDensity_reverse_hazard_rate_le
#print axioms Krishna.Foundations.affLE_condDensity
#print axioms Krishna.Foundations.integral_withDensity_ofReal_eq
#print axioms Krishna.Foundations.integrable_withDensity_ofReal_iff
#print axioms Krishna.Foundations.AffLE.weighted_mean_le
#print axioms Krishna.Foundations.condMean
#print axioms Krishna.Foundations.condMeanOn
#print axioms Krishna.Foundations.condMean_eq_condMeanOn
#print axioms Krishna.Foundations.condMeanOn_mono
#print axioms Krishna.Foundations.condMean_mono
#print axioms Krishna.Foundations.condMean_mono_real
#print axioms Krishna.Foundations.condMean_id_mono
#print axioms Krishna.Foundations.condMeanOn_Iio_mono
#print axioms Krishna.Foundations.sideMeasure
#print axioms Krishna.Foundations.boxMeasure
#print axioms Krishna.Foundations.boxMean
#print axioms Krishna.Foundations.IsSide
#print axioms Krishna.Foundations.isSide_coe
#print axioms Krishna.Foundations.measurableSet_side
#print axioms Krishna.Foundations.sigmaFinite_sideMeasure
#print axioms Krishna.Foundations.affLE_sideMeasure
#print axioms Krishna.Foundations.affLE_boxMeasure
#print axioms Krishna.Foundations.boxMean_mono
#print axioms Krishna.Foundations.boxMean_monotoneOn
#print axioms Krishna.Foundations.boxMeasure_eq_restrict
#print axioms Krishna.Foundations.boxMean_eq
#print axioms Krishna.Foundations.boxMean_point
#print axioms Krishna.Foundations.boxMean_mono_of_pos
#print axioms Krishna.Foundations.integral_cond_withDensity
#print axioms Krishna.Foundations.affiliated_integral_mul_le
#print axioms Krishna.Foundations.covariance_nonneg_of_affiliated
#print axioms Krishna.Foundations.unitSquare
#print axioms Krishna.Foundations.measurableSet_unitSquare
#print axioms Krishna.Foundations.isSublattice_unitSquare
#print axioms Krishna.Foundations.integral_unitSquare_mul
#print axioms Krishna.Foundations.integrableOn_unitSquare
#print axioms Krishna.Foundations.squareDensity
#print axioms Krishna.Foundations.squareDensity_nonneg
#print axioms Krishna.Foundations.measurable_squareDensity
#print axioms Krishna.Foundations.integral_squareDensity
#print axioms Krishna.Foundations.affiliated_squareDensity
#print axioms Krishna.Foundations.squareDensity_strict
#print axioms Krishna.Foundations.integrable_squareDensity_slice
#print axioms Krishna.Foundations.condMass_squareDensity
#print axioms Krishna.Foundations.squareDensity_comparisons
#print axioms Krishna.Foundations.affiliated_one_add_mul
#print axioms Krishna.Foundations.crossDeriv_one_add_mul_nonneg
#print axioms Krishna.Foundations.boxMean_one_add_mul
#print axioms Krishna.Foundations.sharedNoiseSet
#print axioms Krishna.Foundations.isSublattice_sharedNoiseSet
#print axioms Krishna.Foundations.sharedNoiseDensity
#print axioms Krishna.Foundations.sharedNoiseDensity_eq
#print axioms Krishna.Foundations.affiliated_sharedNoise
#print axioms Krishna.Foundations.affiliated_antitone_max
#print axioms Krishna.Foundations.affiliated_mineralRights
#print axioms Krishna.Foundations.affiliated_commonValue
#print axioms Krishna.Foundations.correlation_not_affiliation
#print axioms Krishna.Foundations.Game
#print axioms Krishna.Foundations.IsNash
#print axioms Krishna.Foundations.isNash_iff
#print axioms Krishna.Foundations.IsPosterior
#print axioms Krishna.Foundations.IsPosterior.mk
#print axioms Krishna.Foundations.IsPosterior.markov
#print axioms Krishna.Foundations.IsPosterior.own
#print axioms Krishna.Foundations.IsPosterior.average
#print axioms Krishna.Foundations.SignalStructure
#print axioms Krishna.Foundations.SignalStructure.mk
#print axioms Krishna.Foundations.SignalStructure.prior
#print axioms Krishna.Foundations.SignalStructure.prior_prob
#print axioms Krishna.Foundations.SignalStructure.post
#print axioms Krishna.Foundations.SignalStructure.post_spec
#print axioms Krishna.Foundations.IncompleteGame
#print axioms Krishna.Foundations.IncompleteGame.mk
#print axioms Krishna.Foundations.IncompleteGame.signals
#print axioms Krishna.Foundations.IncompleteGame.payoff
#print axioms Krishna.Foundations.playAt
#print axioms Krishna.Foundations.playAt_update
#print axioms Krishna.Foundations.playAt_update_self
#print axioms Krishna.Foundations.IsPosterior.integral_eq
#print axioms Krishna.Foundations.IncompleteGame.prior
#print axioms Krishna.Foundations.IncompleteGame.post
#print axioms Krishna.Foundations.IncompleteGame.prior_prob
#print axioms Krishna.Foundations.IncompleteGame.post_spec
#print axioms Krishna.Foundations.IncompleteGame.gameAt
#print axioms Krishna.Foundations.IncompleteGame.devPayoff
#print axioms Krishna.Foundations.IncompleteGame.interim
#print axioms Krishna.Foundations.IncompleteGame.exAnte
#print axioms Krishna.Foundations.IncompleteGame.IsBNE
#print axioms Krishna.Foundations.IncompleteGame.IsBNEOn
#print axioms Krishna.Foundations.IncompleteGame.isBNE_iff_isBNEOn_univ
#print axioms Krishna.Foundations.IncompleteGame.IsExAnteEq
#print axioms Krishna.Foundations.IncompleteGame.InterimIntegrable
#print axioms Krishna.Foundations.IncompleteGame.interim_eq
#print axioms Krishna.Foundations.IncompleteGame.interim_self
#print axioms Krishna.Foundations.IncompleteGame.exAnte_update_eq
#print axioms Krishna.Foundations.IncompleteGame.equation_F_2_on
#print axioms Krishna.Foundations.IncompleteGame.equation_F_2
#print axioms Krishna.Foundations.IncompleteGame.interim_le_ae_of_isExAnteEq
#print axioms Krishna.Foundations.IncompleteGame.equation_F_1_ae
#print axioms Krishna.Foundations.IncompleteGame.equation_F_1_ae_countable
#print axioms Krishna.Foundations.IncompleteGame.equation_F_1_ae_continuous
#print axioms Krishna.Foundations.IncompleteGame.Dominates
#print axioms Krishna.Foundations.IncompleteGame.IsDominant
#print axioms Krishna.Foundations.IncompleteGame.IsDominantEq
#print axioms Krishna.Foundations.IncompleteGame.IsUndominated
#print axioms Krishna.Foundations.IncompleteGame.IsAlwaysOptimal
#print axioms Krishna.Foundations.IncompleteGame.IsDominant.isAlwaysOptimal
#print axioms Krishna.Foundations.IncompleteGame.isDominant_iff
#print axioms Krishna.Foundations.IncompleteGame.Dominates.asymm
#print axioms Krishna.Foundations.IncompleteGame.IsDominant.unique
#print axioms Krishna.Foundations.IncompleteGame.IsAlwaysOptimal.isUndominated
#print axioms Krishna.Foundations.IncompleteGame.IsDominant.isUndominated
#print axioms Krishna.Foundations.IncompleteGame.NoRegret
#print axioms Krishna.Foundations.IncompleteGame.IsExPost
#print axioms Krishna.Foundations.IncompleteGame.IsUndominatedEq
#print axioms Krishna.Foundations.IncompleteGame.claim_F_a
#print axioms Krishna.Foundations.IncompleteGame.NoRegret.isExPost
#print axioms Krishna.Foundations.IncompleteGame.claim_F_b
#print axioms Krishna.Foundations.IncompleteGame.noRegret_of_isAlwaysOptimal
#print axioms Krishna.Foundations.IncompleteGame.claim_F_c
#print axioms Krishna.Foundations.IncompleteGame.claim_F_d
#print axioms Krishna.Foundations.IncompleteGame.IsDominantEq.isUndominatedEq
#print axioms Krishna.Foundations.IncompleteGame.interimIntegrable_of_bounded
#print axioms Krishna.Foundations.IncompleteGame.interimIntegrable_of_finite
#print axioms Krishna.Foundations.IncompleteGame.claim_F_e
#print axioms Krishna.Foundations.IncompleteGame.InterimDominates
#print axioms Krishna.Foundations.IncompleteGame.claim_F_f
#print axioms Krishna.Foundations.exists_signalStructure
#print axioms Krishna.Foundations.indepPost
#print axioms Krishna.Foundations.indepPost_apply
#print axioms Krishna.Foundations.isPosterior_indepPost
#print axioms Krishna.Foundations.SignalStructure.indep
#print axioms Krishna.Foundations.iidSignals
#print axioms Krishna.Foundations.IncompleteGame.interim_indep
#print axioms Krishna.Foundations.isDecreasingSort_orderStats
#print axioms Krishna.Foundations.SymmetricDensity
#print axioms Krishna.Foundations.reindexDensity
#print axioms Krishna.Foundations.Affiliated.reindexDensity
#print axioms Krishna.Foundations.measurable_reindexDensity
#print axioms Krishna.Foundations.SymmetricDensity.reindexDensity
#print axioms Krishna.Foundations.SymmetricDensity.fin_cons
#print axioms Krishna.Foundations.joinSignal
#print axioms Krishna.Foundations.joinSignal_self
#print axioms Krishna.Foundations.joinSignal_others
#print axioms Krishna.Foundations.joinSignal_split
#print axioms Krishna.Foundations.measurable_joinSignal
#print axioms Krishna.Foundations.ownOthersDensity
#print axioms Krishna.Foundations.Affiliated.ownOthersDensity
#print axioms Krishna.Foundations.measurable_ownOthersDensity
#print axioms Krishna.Foundations.SymmetricDensity.reindexDensity_cons
#print axioms Krishna.Foundations.map_withDensity_of_measurePreserving
#print axioms Krishna.Foundations.map_ownOthers_withDensity
#print axioms Krishna.Foundations.map_orderStats_tail_withDensity
#print axioms Krishna.Foundations.measurePreserving_renumber
#print axioms Krishna.Foundations.map_orderStats_others_withDensity
#print axioms Krishna.Foundations.affiliated_orderStats_others
#print axioms Krishna.Foundations.firstOrderStatDensity_nonneg
#print axioms Krishna.Foundations.measurable_firstOrderStatDensity
#print axioms Krishna.Foundations.lintegral_orderStat_one_slice
#print axioms Krishna.Foundations.lintegral_orderStat_one_others
#print axioms Krishna.Foundations.condMass_firstOrderStatDensity
#print axioms Krishna.Foundations.measurable_orderStat_one_others
#print axioms Krishna.Foundations.map_orderStat_one_others_withDensity
#print axioms Krishna.Foundations.affiliated_orderStat_one_others
#print axioms Krishna.Foundations.condValueDist
#print axioms Krishna.Foundations.valueDist_cond_eq
#print axioms Krishna.Foundations.likelihoodRatioDominates_of_affiliated
#print axioms Krishna.Foundations.condValueDist_orders_of_affiliated
#print axioms Krishna.Foundations.condValueDist_likelihoodRatioDominates
#print axioms Krishna.Foundations.JointDist.pairDensity
#print axioms Krishna.Foundations.JointDist.cond_eq
#print axioms Krishna.Foundations.JointDist.condDist_orders_of_affiliated
#print axioms Krishna.Foundations.measurable_condMass
#print axioms Krishna.Foundations.positiveSignals
#print axioms Krishna.Foundations.measurableSet_positiveSignals
#print axioms Krishna.Foundations.integrable_of_mem_positiveSignals
#print axioms Krishna.Foundations.densityBelief
#print axioms Krishna.Foundations.measurable_densityBelief
#print axioms Krishna.Foundations.measurableEmbedding_joinSignal
#print axioms Krishna.Foundations.densityPost
#print axioms Krishna.Foundations.densityPost_of_mem
#print axioms Krishna.Foundations.densityPost_of_notMem
#print axioms Krishna.Foundations.lintegral_densityBelief
#print axioms Krishna.Foundations.isPosterior_densityPost
#print axioms Krishna.Foundations.densitySignals
#print axioms Krishna.Foundations.integral_densitySignals_post
#print axioms Krishna.Foundations.integrable_densitySignals_post_iff
#print axioms Krishna.Foundations.integral_densitySignals_post_eq_condMeanOn
#print axioms Krishna.Foundations.setIntegral_densitySignals_post
#print axioms Krishna.Foundations.interim_densitySignals
#print axioms Krishna.Foundations.integral_densitySignals_post_mono
#print axioms Krishna.Foundations.map_orderStat_one_densitySignals_post
#print axioms Krishna.Foundations.integral_orderStat_one_densitySignals_post
#print axioms Krishna.Foundations.measureReal_orderStat_one_densitySignals_post
#print axioms Krishna.Foundations.pairSquareDensity
#print axioms Krishna.Foundations.squareDensity_swap
#print axioms Krishna.Foundations.pairSquareDensity_spec
#print axioms Krishna.Foundations.mem_positiveSignals_pairSquareDensity
#print axioms Krishna.Foundations.IncompleteGame.toMWG
#print axioms Krishna.Foundations.IncompleteGame.toMWG_isPrior
#print axioms Krishna.Foundations.IncompleteGame.exAnte_eq_expectedPayoff
#print axioms Krishna.Foundations.IncompleteGame.isExAnteEq_iff_toMWG
#print axioms Krishna.Foundations.IncompleteGame.prior_map_singleton
#print axioms Krishna.Foundations.IncompleteGame.interim_eq_condPayoff
#print axioms Krishna.Foundations.IncompleteGame.toMWG_isBNE_iff
#print axioms Krishna.Foundations.IncompleteGame.isBNE_iff_toMWG
#print axioms Krishna.Foundations.IncompleteGame.exists_toMWG_eq
#print axioms Krishna.Foundations.bernoulliSignal
#print axioms Krishna.Foundations.isProbabilityMeasure_bernoulliSignal
#print axioms Krishna.Foundations.integral_bernoulliSignal
#print axioms Krishna.Foundations.binarySignals
#print axioms Krishna.Foundations.interim_binarySignals
#print axioms Krishna.Foundations.matchGame
#print axioms Krishna.Foundations.matchGame_isDominantEq
#print axioms Krishna.Foundations.coordGame
#print axioms Krishna.Foundations.claim_F_e_strict_left
#print axioms Krishna.Foundations.guessGame
#print axioms Krishna.Foundations.claim_F_e_strict_right
#print axioms Krishna.Foundations.claim_F_g
#print axioms Krishna.Foundations.claim_F_h_printed_false
#print axioms Krishna.Foundations.claim_F_i
