/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.WinnersCurse
import KrishnaLinkagePrinciple.IndependentEquivalence

/-!
# The all-pay auction with interdependent values

Krishna, *Auction Theory*, §7.3 (pp. 110-111).

* `allPay`: every bidder pays his own bid and the highest bidder wins.
* `mimicPay_allPay`, `mimicPay_firstPrice`: `M^AP(z, x) = β^AP(z)` and
  `M^I(z, x) = G(z | x) β^I(z)`.
* `highestCdf_antitone`, `claim_7_payment_linkage_firstPrice`: affiliation makes `G(z | ·)`
  nonincreasing, so `M^I(z, ·)` is nonincreasing and `M₂^I(x, x) ≤ 0`.
* `claim_7_allPay_firstPrice`: an all-pay auction with a symmetric and increasing equilibrium has at
  least the expected revenue of the first-price auction; strictly more if `G(z | ·)` is strictly
  decreasing (`claim_7_allPay_firstPrice_strict`).
* `claim_7_allPay_equilibrium`: if `v(·, y) g(y | ·)` is nondecreasing, then
  `β^AP(x) = ∫₀ˣ v(y, y) g(y | y) dy` is a symmetric and increasing equilibrium, against all bids.
* `claim_7_allPay_lower_bound`: every symmetric and increasing equilibrium bids at least `β^AP`.

The book's strict inequalities `M₂^I < 0` and "greater" fail for independent signals: see the module
`LinkageExamples`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

variable {k : ℕ} {M : SymmetricModel k} {A : Format (Fin (k + 2))} {β : ℝ → ℝ} {v : ℝ → ℝ → ℝ}

/-- **The sealed-bid all-pay auction** (Krishna, p. 110): the highest bidder wins and every bidder
pays his own bid. A negative bid is the decision not to take part: it loses and costs nothing. -/
def allPay (ι : Type*) : Format ι where
  reserve := 0
  payWin b i := max (b i) 0
  payLose b i := max (b i) 0

theorem allPay_payment (b : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    (allPay _).payment b i = max (b i) 0 := by
  simp only [Format.payment, allPay]; ring

theorem allPay_isMeasurable : (allPay (Fin (k + 2))).IsMeasurable :=
  ⟨fun i => (measurable_pi_apply i).max measurable_const,
    fun i => (measurable_pi_apply i).max measurable_const⟩

/-- **`M^AP(z, x) = β^AP(z)`** (Krishna, p. 110). Hence `M₂^AP = 0`. -/
theorem mimicPay_allPay (i : Fin (k + 2)) {z x : ℝ} (hβ : 0 ≤ β z) :
    mimicPay M (allPay _) β i z x = β z := by
  have := (M.signals.post_spec i).markov
  simp only [mimicPay, allPay_payment, Function.update_self, max_eq_left hβ, integral_const,
    probReal_univ, one_smul]

/-- **`M^I(z, x) = G(z | x) β^I(z)`** (Krishna, pp. 110-111). -/
theorem mimicPay_firstPrice (h : IsIncreasingEq M (firstPrice _ 0) β) (i : Fin (k + 2)) {z x : ℝ}
    (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) :
    mimicPay M (firstPrice _ 0) β i z x = M.highestCdf x z * β z := by
  rw [mimicPay_eq_mul_winPrice (fun _ _ => rfl) h.strict h.sold hx hz i]
  rcases (SymmetricModel.highestCdf_nonneg x z).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [winPrice_firstPrice 0 β i hx h0]

/-- **Affiliation implies that `G(z | ·)` is nonincreasing** (Krishna, p. 111). -/
theorem highestCdf_antitone {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (h : x ≤ x')
    (z : ℝ) : M.highestCdf x' z ≤ M.highestCdf x z := by
  have p1 := M.isProbabilityMeasure_highestLaw hx
  have p2 := M.isProbabilityMeasure_highestLaw hx'
  have hm : Monotone ((Set.Ioi z).indicator fun _ => (1 : ℝ)) := fun a b hab => by
    by_cases ha : a ∈ Set.Ioi z
    · have hb : b ∈ Set.Ioi z := lt_of_lt_of_le ha hab
      rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem ha]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) b
  have hi : ∀ t ∈ M.types, Integrable ((Set.Ioi z).indicator fun _ => (1 : ℝ)) (M.highestLaw t) :=
    fun t ht => by
      have := M.isProbabilityMeasure_highestLaw ht
      exact (integrable_const _).indicator measurableSet_Ioi
  have key := SymmetricModel.equation_6_2 hm hx hx' h (hi x hx) (hi x' hx')
  rw [integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Set.compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at key
  unfold SymmetricModel.highestCdf
  linarith

/-- **The payment linkage in the first-price auction** (Krishna, p. 111): `M^I(z, ·)` is
nonincreasing, and so `M₂^I(x, x) ≤ 0`. The book prints `< 0`. -/
theorem claim_7_payment_linkage_firstPrice (h : IsIncreasingEq M (firstPrice _ 0) β)
    (i : Fin (k + 2)) (hty : ∀ x ∈ openSupport M.ω, x ∈ M.types) :
    (∀ z ∈ closedSupport M.ω, ∀ x ∈ M.types, ∀ x' ∈ M.types, x ≤ x' →
      mimicPay M (firstPrice _ 0) β i z x' ≤ mimicPay M (firstPrice _ 0) β i z x) ∧
    ∀ x ∈ openSupport M.ω, deriv (fun y => mimicPay M (firstPrice _ 0) β i x y) x ≤ 0 := by
  have key : ∀ z ∈ closedSupport M.ω, ∀ x ∈ M.types, ∀ x' ∈ M.types, x ≤ x' →
      mimicPay M (firstPrice _ 0) β i z x' ≤ mimicPay M (firstPrice _ 0) β i z x := by
    intro z hz x hx x' hx' hxx
    rw [mimicPay_firstPrice h i hx hz, mimicPay_firstPrice h i hx' hz]
    exact mul_le_mul_of_nonneg_right (highestCdf_antitone hx hx' hxx z) (h.sold z hz)
  refine ⟨key, fun x hx => ?_⟩
  have hoc := openSupport_subset_closedSupport M.ω
  by_cases hd : DifferentiableAt ℝ (fun y => mimicPay M (firstPrice _ 0) β i x y) x
  · have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi x) (fun h => lt_irrefl x h)).1
      hd.hasDerivAt.hasDerivWithinAt
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport M.ω).mem_nhds hx)] with y hy hyo
    have hxy : x < y := hy
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (key x (hoc hx) x (hty x hx) y (hty y hyo) hxy.le)) (sub_pos.2 hxy).le
  · rw [deriv_zero_of_not_differentiableAt hd]

/-! ### The first-price payment is below the diagonal integral -/

/-- `G(x | x) L(y | x) ≤ G(y | y)` for `0 < y ≤ x`: `G(x | x) ≤ G(x | y)`, and the reverse hazard
rate `g(t | y) / G(t | y)` is at most `g(t | t) / G(t | t)` for `t ≥ y`. -/
theorem highestCdf_mul_kernel_le (hR : M.FirstPriceRegular) {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x)
    (hx : x ∈ M.types) (hy : y ∈ openSupport M.ω) :
    M.highestCdf y x * rateKernel M.hazard y x ≤ M.highestCdf y y := by
  have hyt := hR.types y hy
  have hxc := M.types_subset hx
  have hx0 := hy0.trans_le hyx
  have hrI := hR.isRate.int y x hy0 hyx (SymmetricModel.mem_bidDomain_of_types hR hx)
  have iG : IntervalIntegrable (M.highestDensity y) volume 0 x :=
    (SymmetricModel.integrable_highestDensity hyt).intervalIntegrable
  have hsub : Set.uIcc y x ⊆ Set.uIcc 0 x := by
    rw [Set.uIcc_of_le hyx, Set.uIcc_of_le hx0.le]; exact Set.Icc_subset_Icc_left hy0.le
  have aG := (iG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
    hsub
  have aP := hrI.absolutelyContinuousOnInterval_intervalIntegral (c := y) Set.left_mem_uIcc
  set F : ℝ → ℝ := fun z => (∫ s in (0 : ℝ)..z, M.highestDensity y s) *
    Real.exp (-∫ t in y..z, M.hazard t)
  have hF := aG.mul (ac_exp aP.neg)
  have hd : ∀ᵐ z, z ∈ Set.uIcc y x → HasDerivAt F ((M.highestDensity y z -
      M.hazard z * M.highestCdf y z) * Real.exp (-∫ t in y..z, M.hazard t)) z := by
    filter_upwards [iG.ae_hasDerivAt_integral, hrI.ae_hasDerivAt_integral] with z h1 h2 hz
    have hz0 : 0 < z := by rw [Set.uIcc_of_le hyx] at hz; exact hy0.trans_le hz.1
    refine ((h1 (hsub hz) 0 Set.left_mem_uIcc).mul
      (h2 hz y Set.left_mem_uIcc).neg.exp).congr_deriv ?_
    rw [SymmetricModel.highestCdf_eq_interval hyt hz0.le]
    simp only [Pi.neg_apply]
    ring
  obtain ⟨-, h2⟩ := ac_integral_eq_sub (F := F) hF hd
  have hnp : F x - F y ≤ 0 := by
    rw [← h2, intervalIntegral.integral_of_le hyx, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun z hz => ?_
    have hzo := mem_open_of_lt (hy0.trans hz.1) hz.2 hxc
    have e1 := SymmetricModel.equation_6_1_le hyt (hR.types z hzo) (hR.finite z hzo) hz.1.le
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (Real.exp_pos _).le
    rw [SymmetricModel.hazard, div_mul_eq_mul_div, le_div_iff₀ (hR.cdf_pos z hzo)]
    exact e1
  have e1 : F y = M.highestCdf y y := by
    simp only [F, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
    exact (SymmetricModel.highestCdf_eq_interval hyt hy0.le).symm
  have e2 : F x = M.highestCdf y x * rateKernel M.hazard y x := by
    simp only [F, rateKernel, SymmetricModel.highestCdf_eq_interval hyt hx0.le]
  linarith

/-- **The payment of the first-price auction is at most the all-pay bid**:
`G(x | x) β^I(x) ≤ ∫₀ˣ v(y, y) g(y | y) dy`. -/
theorem firstPrice_payment_le (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ openSupport M.ω)
    (hi : IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x)) :
    M.highestCdf x x * M.firstPriceBid v x ≤ ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ∧
      ((∀ y ∈ Set.Ioo 0 x, 0 < v y y) → (∀ y ∈ Set.Ioo 0 x, M.highestCdf x x < M.highestCdf y x) →
        M.highestCdf x x * M.firstPriceBid v x <
          ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y) := by
  have hxt := hR.types x hx
  have hxd := SymmetricModel.mem_bidDomain_of_types hR hxt
  have hoc := openSupport_subset_closedSupport M.ω
  have hr := hR.isRate
  have hV := hv.monotoneOn_diag.mono (SymmetricModel.bidDomain_subset (M := M))
  have hV0 : ∀ y ∈ M.bidDomain, 0 ≤ v y y := fun y hy =>
    hv.diag_nonneg y (SymmetricModel.bidDomain_subset hy)
  have hsub : ∀ {y : ℝ}, y ∈ Set.Ioc 0 x → y ∈ openSupport M.ω := fun hy =>
    ⟨hy.1, lt_of_le_of_lt (by exact_mod_cast hy.2) hx.2⟩
  have hib := (hr.integrableOn_bid hV hV0 hx.1 hxd).const_mul (M.highestCdf x x)
  have e1 : M.highestCdf x x * M.firstPriceBid v x = ∫ y in Set.Ioc 0 x,
      M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x)) := by
    rw [SymmetricModel.firstPriceBid_eq_rateBid hxd, rateBid, hr.integral_rateLaw hx.1 hxd,
      integral_const_mul]
  have e2 : ∀ y ∈ Set.Ioc 0 x, v y y * M.highestDensity y y -
      M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x)) =
        v y y * M.hazard y * (M.highestCdf y y - M.highestCdf x x * rateKernel M.hazard y x) :=
    fun y hy => by
      have hG := hR.cdf_pos y (hsub hy)
      rw [show M.highestDensity y y = M.hazard y * M.highestCdf y y by
        rw [SymmetricModel.hazard, div_mul_cancel₀ _ hG.ne']]
      ring
  have h3 : ∀ y ∈ Set.Ioc 0 x, M.highestCdf x x * rateKernel M.hazard y x ≤ M.highestCdf y y :=
    fun y hy => (mul_le_mul_of_nonneg_right (highestCdf_antitone (hR.types y (hsub hy)) hxt hy.2 x)
      (rateKernel_pos _ _ _).le).trans (highestCdf_mul_kernel_le hR hy.1 hy.2 hxt (hsub hy))
  have h4 : ∀ y ∈ Set.Ioc 0 x, 0 ≤ v y y * M.highestDensity y y -
      M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x)) := fun y hy => by
    rw [e2 y hy]
    exact mul_nonneg (mul_nonneg (hv.diag_nonneg y (hoc (hsub hy)))
      (hR.hazard_pos (hsub hy)).le) (sub_nonneg.2 (h3 y hy))
  constructor
  · rw [e1]
    exact setIntegral_mono_on hib hi measurableSet_Ioc fun y hy => sub_nonneg.1 (h4 y hy)
  · intro hvp hGs
    rw [e1, ← sub_pos, ← integral_sub hi hib]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall h4)) (hi.sub hib)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo 0 x) fun y hy => ?_)
    · rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.2 hx.1
    · have hy' := Set.Ioo_subset_Ioc_self hy
      refine ⟨ne_of_gt ?_, hy'⟩
      change 0 < v y y * M.highestDensity y y -
        M.highestCdf x x * (v y y * (M.hazard y * rateKernel M.hazard y x))
      rw [e2 y hy']
      refine mul_pos (mul_pos (hvp y hy) (hR.hazard_pos (hsub hy'))) (sub_pos.2 ?_)
      exact (mul_lt_mul_of_pos_right (hGs y hy) (rateKernel_pos _ _ _)).trans_le
        (highestCdf_mul_kernel_le hR hy.1 hy.2.le hxt (hsub hy'))

/-! ### The ranking -/

/-- **The all-pay auction yields at least the revenue of the first-price auction** (Krishna, p. 111)
if it has a symmetric and increasing equilibrium `β`. No differentiability is needed, and no
condition at the signal `0`. Moreover every type pays more on average in the all-pay auction, and
bids at least `∫₀ˣ v(y, y) g(y | y) dy`. The book claims a strict ranking; see
`claim_7_allPay_firstPrice_strict` and `claim_7_allPay_strict_printed_false`. -/
theorem claim_7_allPay_firstPrice (h : IsIncreasingEq M (allPay _) β) (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤ M.expRevenue (allPay _) β ∧
      ∀ x ∈ openSupport M.ω, M.highestCdf x x * M.firstPriceBid v x ≤ β x ∧
        IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) ∧
        ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ≤ β x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s := h.sold
  have hI := firstPrice_isIncreasingEq hv hR hd
  have h1 : ∀ x ∈ openSupport M.ω,
      IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) ∧
        ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ≤ β x := by
    intro x hx
    have := integral_le_payment (h.isIncentive hv 0) hv hR
      (fun y hy => by rw [mimicPay_allPay 0 (hβ0 y (hoc hy))]; exact hβ0 y (hoc hy))
      (fun z _ y hy _ => by
        rw [mimicPay_allPay 0 (hβ0 y (hoc hy)), mimicPay_allPay 0 (hβ0 y (hoc hy))]) hx
    rwa [mimicPay_allPay 0 (hβ0 x (hoc hx))] at this
  have h2 : ∀ x ∈ openSupport M.ω, M.highestCdf x x * M.firstPriceBid v x ≤ β x := fun x hx =>
    (firstPrice_payment_le hv hR hx (h1 x hx).1).1.trans (h1 x hx).2
  refine ⟨expRevenue_mono h hI fun i x hx hxo => ?_, fun x hx => ⟨h2 x hx, h1 x hx⟩⟩
  rw [mimicPay_firstPrice hI i hx (hoc hxo), mimicPay_allPay i (hβ0 x (hoc hxo))]
  exact h2 x hxo

/-- **The strict ranking** (Krishna, p. 111): if `G(z | ·)` is strictly decreasing, the all-pay
auction yields strictly more expected revenue than the first-price auction. -/
theorem claim_7_allPay_firstPrice_strict (h : IsIncreasingEq M (allPay _) β)
    (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω))
    (hG : ∀ x ∈ openSupport M.ω, ∀ y ∈ Set.Ioo 0 x, M.highestCdf x x < M.highestCdf y x) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) < M.expRevenue (allPay _) β := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hβ0 : ∀ s ∈ closedSupport M.ω, 0 ≤ β s := h.sold
  have hI := firstPrice_isIncreasingEq hv hR hd
  obtain ⟨iA, eA⟩ := h.expRevenue_eq
  obtain ⟨iB, eB⟩ := hI.expRevenue_eq
  have h1 := (claim_7_allPay_firstPrice h hv hR hd).2
  have h2 : ∀ i : Fin (k + 2), ∀ x ∈ M.types, x ∈ openSupport M.ω →
      mimicPay M (firstPrice _ 0) (M.firstPriceBid v) i x x < mimicPay M (allPay _) β i x x := by
    intro i x hx hxo
    rw [mimicPay_firstPrice hI i hx (hoc hxo), mimicPay_allPay i (hβ0 x (hoc hxo))]
    obtain ⟨-, h3, h4⟩ := h1 x hxo
    refine ((firstPrice_payment_le hv hR hxo h3).2 (fun y hy => ?_) (hG x hxo)).trans_le h4
    have hyc := mem_closed_of_le hy.1.le hy.2.le (hoc hxo)
    have := hd M.zero_mem_closedSupport hyc hy.1
    simpa only [hv.zero] using this
  rw [eA, eB]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have hP := M.isProbabilityMeasure_law
  have hQ : IsProbabilityMeasure (M.law.map fun x => x i) :=
    (M.law.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have hae : ∀ᵐ x ∂(M.law.map fun x => x i),
      mimicPay M (firstPrice _ 0) (M.firstPriceBid v) i x x < mimicPay M (allPay _) β i x x :=
    (ae_signal_open M i).mono fun x hx => h2 i x hx.1 hx.2
  rw [← sub_pos, ← integral_sub (iA i) (iB i),
    integral_pos_iff_support_of_nonneg_ae (hae.mono fun x hx => (sub_pos.2 hx).le)
      ((iA i).sub (iB i))]
  refine pos_iff_ne_zero.2 fun h0 => hQ.ne_zero _ ?_
  refine ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 ?_)
  filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 h0] with x h3 h4
  exact h4 (sub_pos.2 h3).ne'

/-! ### The equilibrium of the all-pay auction -/

/-- **`β^AP(x) = ∫₀ˣ v(y, y) g(y | y) dy`** (Krishna, p. 111). -/
noncomputable def allPayBid (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y

/-- **The hypothesis for the all-pay auction** (Krishna, p. 111): `v(·, y) g(y | ·)` is
nondecreasing. All signals in `(0, ω)` are types, and `g(y | y) > 0` there. -/
structure AllPayRegular (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) : Prop where
  types : ∀ t ∈ openSupport M.ω, t ∈ M.types
  posDiag : M.HasPosDiag
  mono : ∀ x ∈ M.types, ∀ x' ∈ M.types, x ≤ x' → ∀ y ∈ openSupport M.ω,
    v x y * M.highestDensity x y ≤ v x' y * M.highestDensity x' y

theorem AllPayRegular.density_pos (hR : AllPayRegular M v) {y : ℝ} (hy : y ∈ openSupport M.ω) :
    0 < M.highestDensity y y := by
  have h1 : 0 < M.pairMass y y := hR.posDiag y hy
  have h2 : 0 < M.marg y := hR.types y hy
  unfold SymmetricModel.highestDensity
  positivity

/-- The integral defining `β^AP` is finite. -/
theorem integrableOn_allPay (hv : M.IsReducedValue v) (hR : AllPayRegular M v) {c : ℝ}
    (hc : c ∈ closedSupport M.ω) :
    IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 c) := by
  have hoc := openSupport_subset_closedSupport M.ω
  rcases hc.1.eq_or_lt with h0 | hc0
  · rw [← h0, Set.Ioc_self]; exact integrableOn_empty
  set e : ℝ → ℝ := fun y => (closedSupport M.ω).indicator (fun y => v y y) y *
    M.highestDensity y y with he
  have hem : Measurable e := (measurable_indicator_of_monotoneOn
    hv.monotoneOn_diag).mul (measurable_density_diag M)
  have ee : ∀ y ∈ openSupport M.ω, e y = v y y * M.highestDensity y y := fun y hy => by
    simp only [he, Set.indicator_of_mem (hoc hy)]
  -- the integral over `(0, z]` is at most `v(c, c)` for `z < c`
  have key : ∀ z ∈ Set.Ioo 0 c, IntegrableOn e (Set.Ioc 0 z) ∧
      ∫ y in Set.Ioc 0 z, ‖e y‖ ≤ v c c := by
    intro z hz
    have hzo := mem_open_of_lt hz.1 hz.2 hc
    have hzt := hR.types z hzo
    have hsub : ∀ y ∈ Set.Ioc 0 z, y ∈ openSupport M.ω := fun y hy =>
      ⟨hy.1, lt_of_le_of_lt (by exact_mod_cast hy.2) hzo.2⟩
    have hgi := (SymmetricModel.integrable_highestDensity hzt).const_mul (v c c)
    have hle : ∀ y ∈ Set.Ioc 0 z, ‖e y‖ ≤ v c c * M.highestDensity z y := by
      intro y hy
      have hyo := hsub y hy
      have hyt := hR.types y hyo
      have hg0 := SymmetricModel.highestDensity_nonneg hzt y
      rw [ee y hyo, Real.norm_of_nonneg (mul_nonneg (hv.diag_nonneg y (hoc hyo))
        (hR.density_pos hyo).le)]
      refine (hR.mono y hyt z hzt hy.2 y hyo).trans (mul_le_mul_of_nonneg_right ?_ hg0)
      exact hv.mono z (hoc hzo) c hc y (hoc hyo) c hc hz.2.le (hy.2.trans hz.2.le)
    have hi : IntegrableOn e (Set.Ioc 0 z) := hgi.integrableOn.mono' hem.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall hle))
    refine ⟨hi, (setIntegral_mono_on hi.norm hgi.integrableOn measurableSet_Ioc hle).trans ?_⟩
    have := M.isProbabilityMeasure_highestLaw hzt
    have h1 : ∫ y in Set.Ioc 0 z, M.highestDensity z y = M.highestCdf z z := by
      rw [SymmetricModel.highestCdf_eq_interval hzt hz.1.le,
        intervalIntegral.integral_of_le hz.1.le]
    rw [integral_const_mul, h1]
    exact mul_le_of_le_one_right (hv.nonneg hc hc) measureReal_le_one
  have hseq : Tendsto (fun j : ℕ => c - c / ((j + 1 : ℕ) + 1)) atTop (nhds c) := by
    have h1 := (tendsto_nhdsWithin_iff.1 (IsRate.tendsto_div_nat hc0)).1
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_sub c
    rw [sub_zero] at h2
    exact h2
  have hmem : ∀ j : ℕ, c - c / ((j + 1 : ℕ) + 1) ∈ Set.Ioo 0 c := fun j => by
    have h1 : (1 : ℝ) < ((j + 1 : ℕ) + 1 : ℝ) := by
      push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    exact ⟨sub_pos.2 (div_lt_self hc0 h1), sub_lt_self _ (by positivity)⟩
  have hint : IntegrableOn e (Set.Ioc 0 c) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := v c c)
      (fun j => (key _ (hmem j)).1) hseq (.of_forall fun j => (key _ (hmem j)).2)
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint ⊢
  exact hint.congr_fun (fun y hy => ee y (mem_open_of_lt hy.1 hy.2 hc)) measurableSet_Ioo

/-- `β^AP` is nonnegative and strictly increasing on `[0, ω]`, with `β^AP(0) = 0`. -/
theorem allPayBid_properties (hv : M.IsReducedValue v) (hR : AllPayRegular M v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    allPayBid M v 0 = 0 ∧ StrictMonoOn (allPayBid M v) (closedSupport M.ω) ∧
      (∀ x ∈ closedSupport M.ω, 0 ≤ allPayBid M v x) ∧
      ∀ c ∈ closedSupport M.ω, ContinuousOn (allPayBid M v) (Set.Icc 0 c) := by
  have h0 : allPayBid M v 0 = 0 := by
    rw [allPayBid, Set.Ioc_self, setIntegral_empty]
  have h1 : StrictMonoOn (allPayBid M v) (closedSupport M.ω) := by
    intro a ha b hb hab
    have hi := integrableOn_allPay hv hR hb
    have hsplit : allPayBid M v b = allPayBid M v a +
        ∫ y in Set.Ioc a b, v y y * M.highestDensity y y := by
      unfold allPayBid
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set (Set.Ioc_subset_Ioc_right hab.le))
        (hi.mono_set (Set.Ioc_subset_Ioc_left ha.1)), Set.Ioc_union_Ioc_eq_Ioc ha.1 hab.le]
    have hpos : ∀ y ∈ Set.Ioo a b, 0 < v y y * M.highestDensity y y := fun y hy => by
      have hyo := mem_open_of_lt (ha.1.trans_lt hy.1) hy.2 hb
      have h2 := hd M.zero_mem_closedSupport (openSupport_subset_closedSupport _ hyo) hyo.1
      simp only [hv.zero] at h2
      exact mul_pos h2 (hR.density_pos hyo)
    rw [hsplit, integral_Ioc_eq_integral_Ioo]
    refine lt_add_of_pos_right _ ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun y hy => (hpos y hy).le))
      (hi.mono_set (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left ha.1)))]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo a b) fun y hy => ⟨(hpos y hy).ne', hy⟩)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  refine ⟨h0, h1, fun x hx => ?_, fun c hc => ?_⟩
  · rw [← h0]; exact h1.monotoneOn M.zero_mem_closedSupport hx hx.1
  · have hi := integrableOn_allPay hv hR hc
    have h2 : IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Icc 0 c) := by
      rwa [integrableOn_Icc_iff_integrableOn_Ioc]
    exact intervalIntegral.continuousOn_primitive h2

/-- The profit of a type `x` who bids `β^AP(z)` is largest at `z = x`. -/
theorem allPay_mimic_le (hv : M.IsReducedValue v) (hR : AllPayRegular M v) {x z : ℝ}
    (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) :
    winValue M v z x - allPayBid M v z ≤ winValue M v x x - allPayBid M v x := by
  have hxc := M.types_subset hx
  have hoc := openSupport_subset_closedSupport M.ω
  set D : ℝ → ℝ := fun y => v x y * M.highestDensity x y - v y y * M.highestDensity y y
  have hU : ∀ c ∈ closedSupport M.ω, IntegrableOn D (Set.Ioc 0 c) ∧
      winValue M v c x - allPayBid M v c = ∫ y in Set.Ioc 0 c, D y := fun c hc => by
    have i1 := (integrable_v_density hv hx).integrableOn (s := Set.Ioc 0 c)
    have i2 := integrableOn_allPay hv hR hc
    refine ⟨i1.sub i2, ?_⟩
    rw [winValue, SymmetricModel.setIntegral_highestLaw hx measurableSet_Ioc, allPayBid]
    exact (integral_sub i1 i2).symm
  rw [(hU z hz).2, (hU x hxc).2]
  rcases le_total z x with h | h
  · have hi := (hU x hxc).1
    rw [← Set.Ioc_union_Ioc_eq_Ioc hz.1 h, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Set.Ioc_subset_Ioc_right h))
      (hi.mono_set (Set.Ioc_subset_Ioc_left hz.1))]
    refine le_add_of_nonneg_right ?_
    rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun y hy => sub_nonneg.2 ?_
    have hyo := mem_open_of_lt (hz.1.trans_lt hy.1) hy.2 hxc
    exact hR.mono y (hR.types y hyo) x hx hy.2.le y hyo
  · have hi := (hU z hz).1
    rw [← Set.Ioc_union_Ioc_eq_Ioc hxc.1 h, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Set.Ioc_subset_Ioc_right h))
      (hi.mono_set (Set.Ioc_subset_Ioc_left hxc.1))]
    refine add_le_of_nonpos_right ?_
    rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun y hy => sub_nonpos.2 ?_
    have hyo := mem_open_of_lt (hxc.1.trans_lt hy.1) hy.2 hz
    exact hR.mono x hx y (hR.types y hyo) hy.1.le y hyo

/-- **The equilibrium of the all-pay auction** (Krishna, p. 111): if `v(·, y) g(y | ·)` is
nondecreasing, then `β^AP(x) = ∫₀ˣ v(y, y) g(y | y) dy` is a symmetric and increasing equilibrium.
It is optimal against all bids, not only against bids in the range of `β^AP`. -/
theorem claim_7_allPay_equilibrium (hv : M.IsReducedValue v) (hR : AllPayRegular M v)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.IsSymmetricEq (allPay _) (allPayBid M v) ∧
      IsIncreasingEq M (allPay _) (allPayBid M v) := by
  obtain ⟨h0, hβ, hβ0, hβc⟩ := allPayBid_properties hv hR hd
  have h0c := M.zero_mem_closedSupport
  have hbd : ∀ b : Fin (k + 2) → ℝ, (∀ j, 0 ≤ b j) → ∀ i,
      0 ≤ (allPay _).payment b i ∧ (allPay _).payment b i ≤ b i := fun b hb i => by
    rw [allPay_payment, max_eq_left (hb i)]; exact ⟨hb i, le_rfl⟩
  suffices hE : M.IsSymmetricEq (allPay _) (allPayBid M v) from
    ⟨hE, isIncreasingEq_of_bounds allPay_isMeasurable hbd hβ hβ0 hβ0 hE⟩
  intro i x hx b
  have hP := (M.signals.post_spec i).markov
  have hxc := M.types_subset hx
  set β := allPayBid M v with hβdef
  -- the profit from the bid `β(z)`
  have hU : ∀ z ∈ closedSupport M.ω, (M.auction (allPay _)).interim (fun _ => β) i x (β z) =
      winValue M v z x - β z := fun z hz => by
    rw [interim_eq hv hβ hβ0 hx hz i, mimicPay_allPay i (hβ0 z hz)]
    simp only [allPay_payment, Function.update_self]
    exact integrable_const _
  have hU0 : 0 ≤ winValue M v x x - β x := by
    have := allPay_mimic_le hv hR hx h0c
    rwa [winValue, Set.Ioc_self, setIntegral_empty, ← hβdef, h0, sub_zero] at this
  change (M.auction (allPay _)).interim (fun _ => β) i x b ≤
    (M.auction (allPay _)).interim (fun _ => β) i x (β x)
  rw [hU x hxc]
  have hpay : ∀ y : Fin (k + 2) → ℝ, (M.auction (allPay _)).devPayoff (fun _ => β) i b y =
      winProb 0 (Function.update (fun j => β (y j)) i b) i * M.val i y - max b 0 := fun y => by
    refine ((allPay _).payoff_eq _ i (M.val i y)).trans ?_
    rw [allPay_payment]
    change winProb 0 (Function.update (fun j => β (y j)) i b) i * M.val i y -
      max (Function.update (fun j => β (y j)) i b i) 0 = _
    rw [Function.update_self]
  -- negative bids lose and cost nothing
  rcases lt_or_ge b 0 with hb | hb
  · refine le_trans (le_of_eq ?_) hU0
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    rw [hpay y, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul,
      max_eq_right hb.le, sub_zero]
    rfl
  by_cases hex : ∃ c ∈ closedSupport M.ω, b ≤ β c
  · -- the bid is in the range of `β`
    obtain ⟨c, hc, hbc⟩ := hex
    obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hc.1 (hβc c hc)
      (show b ∈ Set.Icc (β 0) (β c) from ⟨by rw [h0]; exact hb, hbc⟩)
    have hzc := mem_closed_of_le hz.1 hz.2 hc
    rw [← hzb, hU z hzc]
    exact allPay_mimic_le hv hR hx hzc
  · -- the bid is above the range of `β`
    push Not at hex
    obtain ⟨hvi, hve⟩ := SymmetricModel.integrable_v hv hx
    have hvali := integrable_val_post hx i
    have hvale : ∫ y, M.val i y ∂(M.signals.post i x) = ∫ s, v x s ∂(M.highestLaw x) :=
      (M.integral_post hx i M.u).trans hve.symm
    have h1 : (M.auction (allPay _)).interim (fun _ => β) i x b ≤
        max (∫ s, v x s ∂(M.highestLaw x) - b) 0 := by
      by_cases hi : Integrable (fun y => (M.auction (allPay _)).devPayoff (fun _ => β) i b y)
          (M.signals.post i x)
      · refine le_max_of_le_left ?_
        rw [← hvale]
        have h2 : (∫ y, M.val i y ∂(M.signals.post i x)) - b =
            ∫ y, (M.val i y - b) ∂(M.signals.post i x) := by
          rw [integral_sub hvali (integrable_const b), integral_const, probReal_univ, one_smul]
        rw [h2]
        refine integral_mono_ae hi (hvali.sub (integrable_const b)) ?_
        filter_upwards [M.ae_post_mem_cube hx i] with y hy
        rw [hpay y, max_eq_left hb]
        have h3 : 0 ≤ M.val i y := M.u_nonneg ((ownFirst_mem_cube i).2 hy)
        exact sub_le_sub_right (mul_le_of_le_one_left h3 (winProb_le_one _ _ _)) b
      · exact le_max_of_le_right (le_of_eq (integral_undef hi))
    refine h1.trans (max_le ?_ hU0)
    obtain ⟨z, m, hzS, hz⟩ := SymmetricModel.exists_seq_cofinal ⟨0, h0c⟩
    have hlim : Tendsto (fun n => winValue M v (z n) x) atTop
        (nhds (∫ s, v x s ∂(M.highestLaw x))) := by
      unfold winValue
      simp only [← integral_indicator measurableSet_Ioc]
      refine tendsto_integral_of_dominated_convergence (fun s => |v x s|)
        (fun n => hvi.aestronglyMeasurable.indicator measurableSet_Ioc) hvi.abs
        (fun n => .of_forall fun s => ?_) ?_
      · rw [Real.norm_eq_abs]
        simp only [Set.indicator]
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      · filter_upwards [M.ae_highestLaw hx, measure_eq_zero_iff_ae_notMem.1
          (M.highestLaw_absolutelyContinuous x (measure_singleton m)),
          measure_eq_zero_iff_ae_notMem.1
          (M.highestLaw_absolutelyContinuous x (measure_singleton (0 : ℝ)))] with s hs hm hs0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hz s hs.1 hm] with n hn
        exact (Set.indicator_of_mem (show s ∈ Set.Ioc 0 (z n) from
          ⟨lt_of_le_of_ne hs.1.1 fun h => hs0 h.symm, hn⟩) (v x)).symm
    refine le_of_tendsto (hlim.sub_const b) (.of_forall fun n => ?_)
    have h4 := allPay_mimic_le hv hR hx (hzS n)
    have h5 := hex (z n) (hzS n)
    linarith

/-- Every symmetric and increasing equilibrium of the all-pay auction bids at least
`∫₀ˣ v(y, y) g(y | y) dy`, without any further hypothesis. -/
theorem claim_7_allPay_lower_bound (h : IsIncreasingEq M (allPay _) β) (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    ∀ x ∈ openSupport M.ω, allPayBid M v x ≤ β x := fun x hx =>
  ((claim_7_allPay_firstPrice h hv hR hd).2 x hx).2.2

end Krishna.LinkagePrinciple
