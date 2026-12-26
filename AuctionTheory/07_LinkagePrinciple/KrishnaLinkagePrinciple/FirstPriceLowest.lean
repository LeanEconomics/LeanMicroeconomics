/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.DiagonalRates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Linkage without differentiability: the first-price auction is the lowest

Krishna, *Auction Theory*, §7.1 (pp. 107-108), applies Proposition 7.1 to the first-price auction,
whose expected price `W^I(z, x) = β^I(z)` does not depend on the true signal, `W₂^I = 0`. For this
comparison no differentiability is needed, and no condition at the signal `0`.

* `firstPriceBid_le_price`: let `W(z, x) ≥ 0` be the expected price on winning of a type `x` who
  acts like `z`, let choosing `z = x` be optimal, and let `W(z, x)` be nondecreasing in `x`. Then
  `W(x, x) ≥ β^I(x)` for every `0 < x < ω`.
* `firstPrice_revenue_le`: hence every auction in which only the winner pays, and whose expected
  price is nondecreasing in the true signal, has at least the revenue of the first-price auction.
* `integral_le_payment`: the companion for expected payments `M(z, x)` nondecreasing in `x`:
  `M(x, x) ≥ ∫₀ˣ v(y, y) g(y | y) dy`, the payment in the all-pay auction (§7.3).
* `price_growth`, `payment_growth`: what the incentive constraints and the linkage give for two
  signals `z < x`; they replace the first-order conditions.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-! ### Two facts about monotone functions -/

/-- A nondecreasing function whose derivative, where it exists, is almost everywhere at least
`e ≥ 0` grows at least by the integral of `e`. -/
theorem integral_le_of_growth {ω : EReal} {n e : ℝ → ℝ} (hn : MonotoneOn n (openSupport ω))
    (he : Measurable e) (he0 : ∀ z ∈ openSupport ω, 0 ≤ e z)
    (hd : ∀ᵐ z, z ∈ openSupport ω → ∀ d, HasDerivAt n d z → e z ≤ d) {a b : ℝ}
    (ha : a ∈ openSupport ω) (hab : a ≤ b) (hb : b ∈ openSupport ω) :
    IntervalIntegrable e volume a b ∧ ∫ z in a..b, e z ≤ n b - n a := by
  have hsub : Set.Icc a b ⊆ openSupport ω := fun z hz =>
    ⟨ha.1.trans_le hz.1, lt_of_le_of_lt (by exact_mod_cast hz.2) hb.2⟩
  have hm : MonotoneOn n (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]; exact hn.mono hsub
  have hi := hm.intervalIntegrable_deriv
  have hle : ∀ᵐ z ∂(volume.restrict (Set.Icc a b)), 0 ≤ e z ∧ e z ≤ deriv n z := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hn.ae_differentiableWithinAt_of_mem, hd] with z h1 h2 hz
    have hzo := hsub hz
    have h3 := (h1 hzo).differentiableAt ((isOpen_openSupport ω).mem_nhds hzo)
    exact ⟨he0 z hzo, h2 hzo _ h3.hasDerivAt⟩
  have hie : IntervalIntegrable e volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hi ⊢
    refine hi.mono' he.aestronglyMeasurable (hle.mono fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  refine ⟨hie, (intervalIntegral.integral_mono_ae_restrict hab hie hi
    (hle.mono fun z hz => hz.2)).trans ?_⟩
  have h4 := hm.intervalIntegral_deriv_mem_uIcc
  rw [Set.uIcc_of_le (sub_nonneg.2 (hn ha hb hab))] at h4
  exact h4.2

/-- **Comparison with the differential equation `β' = r (V - β)`.** Let `V ≥ 0` be nondecreasing.
If `m ≥ 0` is nondecreasing and `m' ≥ r (V - m)` almost everywhere where `m` is differentiable,
then `m` is at least the solution `β(x) = ∫₀ˣ V dL(· | x)`. -/
theorem rateBid_le_of_growth {ω : EReal} {C : Set ℝ} {r V m : ℝ → ℝ} (hr : IsRate C r)
    (hoC : openSupport ω ⊆ C) (hV : MonotoneOn V C) (hV0 : ∀ y ∈ C, 0 ≤ V y)
    (hm : MonotoneOn m (openSupport ω))
    (hm0 : ∀ y ∈ openSupport ω, 0 ≤ m y)
    (hd : ∀ᵐ z, z ∈ openSupport ω → ∀ d, HasDerivAt m d z → r z * (V z - m z) ≤ d) {b : ℝ}
    (hb : b ∈ openSupport ω) : rateBid r V b ≤ m b := by
  have hbC := hoC hb
  -- the measurable version of the density
  have hmono : ∀ {s t : ℝ}, s ∈ openSupport ω → s ≤ t → t ≤ b → t ∈ openSupport ω :=
    fun hs h1 h2 => ⟨hs.1.trans_le h1, lt_of_le_of_lt (by exact_mod_cast h2) hb.2⟩
  have key : ∀ a ∈ Set.Ioo 0 b, rateBid r V b ≤ rateKernel r a b * V b + m b := by
    intro a ha
    have hao : a ∈ openSupport ω := mem_open_of_lt ha.1 ha.2 (openSupport_subset_closedSupport _ hb)
    have haC := hoC hao
    have hsub : Set.uIcc a b ⊆ openSupport ω := by
      rw [Set.uIcc_of_le ha.2.le]; exact fun z hz => hmono hao hz.1 hz.2
    set F : ℝ → ℝ := fun y => rateKernel r y b * m y
    have hFm : MonotoneOn F (Set.uIcc a b) := fun s hs t ht hst => by
      have hs' := hsub hs
      have ht' := hsub ht
      rw [Set.uIcc_of_le ha.2.le] at ht
      exact mul_le_mul (hr.kernel_mono hs'.1 hst ht.2 hbC) (hm hs' ht' hst) (hm0 s hs')
        (rateKernel_pos _ _ _).le
    have hi := hFm.intervalIntegrable_deriv
    have hint : IntervalIntegrable (fun s => V s * (r s * rateKernel r s b)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le]
      exact (hr.integrableOn_bid hV hV0 (ha.1.trans ha.2) hbC).mono_set
        (Set.Ioc_subset_Ioc_left ha.1.le)
    have hle : ∀ᵐ z ∂(volume.restrict (Set.Icc a b)),
        V z * (r z * rateKernel r z b) ≤ deriv F z := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hm.ae_differentiableWithinAt_of_mem, hd,
        (hr.kernel_ac ha.1 ha.2.le le_rfl hbC).2] with z h1 h2 h3 hz
      rw [← Set.uIcc_of_le ha.2.le] at hz
      have hzo := hsub hz
      have h4 := ((h1 hzo).differentiableAt ((isOpen_openSupport ω).mem_nhds hzo)).hasDerivAt
      have h5 : HasDerivAt F _ z := (h3 hz).mul h4
      rw [h5.deriv]
      have h6 := mul_le_mul_of_nonneg_left (h2 hzo _ h4) (rateKernel_pos r z b).le
      linarith
    have h7 := intervalIntegral.integral_mono_ae_restrict ha.2.le hint hi hle
    have h8 := hFm.intervalIntegral_deriv_mem_uIcc
    rw [Set.uIcc_of_le (sub_nonneg.2 (hFm Set.left_mem_uIcc Set.right_mem_uIcc ha.2.le))] at h8
    have e1 : rateBid r V b = rateKernel r a b * rateBid r V a +
        ∫ s in a..b, V s * (r s * rateKernel r s b) := by
      rw [hr.rateBid_eq hV hV0 ha.1 ha.2.le hbC, mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 := (hsub hs).1
      have := hr.kernel_mul hs0 ha.1 (ha.1.trans ha.2) (hoC (hsub hs)) haC hbC
      change rateKernel r a b * (V s * r s * Real.exp (∫ t in a..s, r t)) = _
      rw [← this, show rateKernel r s a = Real.exp (∫ t in a..s, r t) by
        rw [rateKernel, intervalIntegral.integral_symm, neg_neg]]
      ring
    have h9 : rateBid r V a ≤ V b := (hr.rateBid_le hV hV0 haC).trans (hV haC hbC ha.2.le)
    have h10 : F b = m b := by simp only [F, rateKernel_self, one_mul]
    have h11 : 0 ≤ F a := mul_nonneg (rateKernel_pos _ _ _).le (hm0 a hao)
    have h12 := mul_le_mul_of_nonneg_left h9 (rateKernel_pos r a b).le
    rw [e1]
    linarith [h8.2]
  have hlim := ((hr.tendsto_kernel hb.1 hbC).mul_const (V b)).add_const (m b)
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha using key a ha)

/-- The integral over `(a, x]` tends to the integral over `(0, x]` as `a → 0`. -/
theorem tendsto_integral_left {e : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hi : IntegrableOn e (Set.Ioc 0 x))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (nhds 0)) (hm : ∀ j, a j ∈ Set.Icc 0 x) :
    Tendsto (fun j => ∫ z in (a j)..x, e z) atTop (nhds (∫ z in Set.Ioc 0 x, e z)) := by
  rw [← intervalIntegral.integral_of_le hx]
  have hi' : IntegrableOn e (Set.uIcc 0 x) := by
    rwa [Set.uIcc_of_le hx, integrableOn_Icc_iff_integrableOn_Ioc]
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi' 0 Set.left_mem_uIcc
  refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ha, .of_forall fun j => ?_⟩)
  rw [Set.uIcc_of_le hx]
  exact hm j

/-! ### The incentive constraints for two signals -/

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- For `z < x`, the event `z < Y₁ ≤ x` is worth at least `v(z, z)` to the type `z`. -/
theorem winValue_growth (hv : M.IsReducedValue v) {z x : ℝ} (hz : z ∈ M.types)
    (hzx : z ≤ x) :
    v z z * (M.highestCdf z x - M.highestCdf z z) ≤ winValue M v x z - winValue M v z z := by
  have hzc := M.types_subset hz
  have hi := (SymmetricModel.integrable_v hv hz).1
  have e1 : winValue M v x z - winValue M v z z = ∫ s in Set.Ioc z x, v z s ∂(M.highestLaw z) := by
    have h := setIntegral_union (μ := M.highestLaw z) (f := v z) (Set.Ioc_disjoint_Ioc_of_le
      (a := (0 : ℝ)) (d := x) (le_refl z)) measurableSet_Ioc hi.integrableOn hi.integrableOn
    rw [Set.Ioc_union_Ioc_eq_Ioc hzc.1 hzx] at h
    unfold winValue
    linarith
  have := M.isProbabilityMeasure_highestLaw hz
  have e2 : M.highestCdf z x - M.highestCdf z z = (M.highestLaw z).real (Set.Ioc z x) := by
    unfold SymmetricModel.highestCdf
    rw [← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 hzx) measurableSet_Iic]
  rw [e1, e2, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_ae_restrict (integrable_const _).integrableOn hi.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (M.ae_highestLaw hz)] with s hs hs'
  exact hv.mono z hzc z hzc z hzc s hs'.1 le_rfl hs.1.le

/-- **Growth of the expected payment.** If acting truthfully is optimal and the payment `N(x, ·)` is
nondecreasing in the true signal, then `N(x, x) ≥ N(z, z) + v(z, z) (G(x | z) - G(z | z))` for
`z ≤ x`. -/
theorem payment_growth {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) (hv : M.IsReducedValue v) {z x : ℝ}
    (hz : z ∈ M.types) (hx : x ∈ closedSupport M.ω) (hzx : z ≤ x) (hN : N x z ≤ N x x) :
    N z z + v z z * (M.highestCdf z x - M.highestCdf z z) ≤ N x x := by
  have h1 := h z hz x hx
  have h2 := winValue_growth hv hz hzx
  linarith

/-- **Growth of the expected price on winning**: for `z ≤ x`, `W(x, x)` is at least the average of
`W(z, z)` and `v(z, z)` with the weights `G(z | z) / G(x | z)` and `1 - G(z | z) / G(x | z)`. -/
theorem price_growth {W : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) {z x : ℝ}
    (h1 : winValue M v x z - M.highestCdf z x * W x z ≤
      winValue M v z z - M.highestCdf z z * W z z) (hz : z ∈ M.types)
    (hzx : z ≤ x) (hG : 0 < M.highestCdf z z) (hW : W x z ≤ W x x) :
    W z z + (v z z - W z z) * ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x) ≤
      W x x := by
  have h2 := winValue_growth hv hz hzx
  have h3 : 0 < M.highestCdf z x := hG.trans_le (SymmetricModel.highestCdf_mono hz hzx)
  have h4 : W z z + (v z z - W z z) * ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x) ≤
      W x z := by
    rw [← sub_nonneg]
    have e : W x z - (W z z + (v z z - W z z) *
        ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x)) =
        (M.highestCdf z x * W x z - M.highestCdf z z * W z z -
          v z z * (M.highestCdf z x - M.highestCdf z z)) / M.highestCdf z x := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) h3.le
  exact h4.trans hW

/-! ### Measurability on the diagonal -/

theorem measurable_marg (M : SymmetricModel k) : Measurable M.marg := by
  have h : Measurable fun a : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons a.1 a.2) :=
    M.f_meas.comp (measurable_fin_cons (k + 1))
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

theorem measurable_pairE_uncurry (M : SymmetricModel k) :
    Measurable fun p : ℝ × ℝ => M.pairE p.1 p.2 := by
  have hc : Measurable fun a : (ℝ × ℝ) × (Fin k → ℝ) =>
      (Fin.cons a.1.1 (Fin.cons a.1.2 a.2 : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) :=
    (measurable_fin_cons (k + 1)).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fin_cons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hs : MeasurableSet {a : (ℝ × ℝ) × (Fin k → ℝ) | a.2 ≤ fun _ => a.1.2} :=
    measurableSet_le measurable_snd
      (Measurable.of_eval fun _ => measurable_snd.comp measurable_fst)
  have h := ((M.measurable_fE.comp hc).indicator hs).lintegral_prod_right' (ν := volume)
  refine (congrArg Measurable (funext fun p => ?_)).mp h
  rw [SymmetricModel.pairE, ← lintegral_indicator measurableSet_Iic]
  rfl

theorem measurable_density_diag (M : SymmetricModel k) :
    Measurable fun y => M.highestDensity y y := by
  have h : Measurable fun y => M.pairMass y y := by
    simp only [M.pairMass_eq_toReal]
    exact ((measurable_pairE_uncurry M).comp (measurable_id.prodMk measurable_id)).ennreal_toReal
  exact (h.const_mul _).div (measurable_marg M)

/-! ### The linkage principle against the first-price auction -/

/-- `G(x | z) → G(z | z)` as `x → z`. -/
theorem tendsto_highestCdf_diag {z : ℝ} (hz : z ∈ M.types) (hz0 : 0 < z) :
    Tendsto (fun x => M.highestCdf z x) (nhds z) (nhds (M.highestCdf z z)) := by
  have hi := SymmetricModel.integrable_highestDensity hz
  have h : Continuous fun x => ∫ s in (0 : ℝ)..x, M.highestDensity z s :=
    intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0
  have h1 := h.tendsto z
  rw [← SymmetricModel.highestCdf_eq_interval hz hz0.le] at h1
  refine h1.congr' ?_
  filter_upwards [lt_mem_nhds hz0] with x hx using
    (SymmetricModel.highestCdf_eq_interval hz hx.le).symm

/-- **The linkage principle against the first-price auction** (Krishna, pp. 106-108). Let
`W(z, x) ≥ 0` be the expected price, conditional on winning, of a type `x` who acts like `z`. If
acting truthfully is optimal and `W(z, x)` is nondecreasing in the true signal `x` (only
`W(x, z) ≤ W(x, x)` for `z ≤ x` is used), then `W(x, x) ≥ β^I(x)` for all
`0 < x < ω`. No differentiability, no continuity, and no condition at the signal `0` are needed. -/
theorem firstPriceBid_le_price {W : ℝ → ℝ → ℝ}
    (h : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x →
      winValue M v x z - M.highestCdf z x * W x z ≤ winValue M v z z - M.highestCdf z z * W z z)
    (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hW0 : ∀ x ∈ openSupport M.ω, 0 ≤ W x x)
    (hW : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x → W x z ≤ W x x) :
    ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ W x x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hdiag : MonotoneOn (fun y => v y y) (closedSupport M.ω) := hv.monotoneOn_diag
  set m : ℝ → ℝ := fun x => min (W x x) (v x x) with hm
  -- the two-signal inequality for `m`
  have hstep : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x →
      0 ≤ (M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x ∧
      m z + (v z z - m z) * ((M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x) ≤ m x := by
    intro z hz x hx hzx
    have hzt := hR.types z hz
    have hG := hR.cdf_pos z hz
    have h1 := SymmetricModel.highestCdf_mono hzt hzx
    have h3 := price_growth hv (h z hz x hx hzx) hzt hzx hG (hW z hz x hx hzx)
    set q := (M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x
    have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 h1) (hG.trans_le h1).le
    have hq1 : q ≤ 1 := (div_le_one (hG.trans_le h1)).2 (by linarith)
    have h4 : m z ≤ W z z := min_le_left _ _
    have h5 : m z ≤ v z z := min_le_right _ _
    refine ⟨hq0, le_min ?_ ?_⟩
    · nlinarith
    · exact le_trans (by nlinarith) (hdiag (hoc hz) (hoc hx) hzx)
  have hmono : MonotoneOn m (openSupport M.ω) := fun z hz x hx hzx => by
    obtain ⟨h1, h2⟩ := hstep z hz x hx hzx
    have h5 : m z ≤ v z z := min_le_right _ _
    nlinarith [mul_nonneg (sub_nonneg.2 h5) h1]
  have hd : ∀ᵐ z, z ∈ openSupport M.ω → ∀ d, HasDerivAt m d z →
      M.hazard z * (v z z - m z) ≤ d := by
    filter_upwards [ae_diag_growth hR] with z hφ hz d hdz
    obtain ⟨φ, hφ1, hφ2⟩ := hφ hz
    have hzt := hR.types z hz
    have hG := hR.cdf_pos z hz
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi z) (fun h => lt_irrefl z h)).1
      hdz.hasDerivWithinAt
    have h2 := (hφ1.div ((tendsto_highestCdf_diag hzt hz.1).mono_left nhdsWithin_le_nhds)
      hG.ne').mul_const (v z z - m z)
    refine le_of_tendsto_of_tendsto h2 h1 ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport M.ω).mem_nhds hz)] with x hx hxo
    have hzx : z < x := hx
    obtain ⟨-, h3⟩ := hstep z hz x hxo hzx.le
    have hGx : 0 < M.highestCdf z x := hG.trans_le (SymmetricModel.highestCdf_mono hzt hzx.le)
    have h4 := hφ2 x hzx
    have h5 : 0 ≤ v z z - m z := sub_nonneg.2 (min_le_right _ _)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hzx)]
    have h6 : φ x / M.highestCdf z x * (x - z) ≤
        (M.highestCdf z x - M.highestCdf z z) / M.highestCdf z x := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h4 hGx.le
    have h7 := mul_le_mul_of_nonneg_left h6 h5
    calc _ = (v z z - m z) * (φ x / M.highestCdf z x * (x - z)) := by
          simp only [Pi.div_apply]; ring
      _ ≤ m x - m z := by linarith
  intro x hx
  have hxd := SymmetricModel.mem_bidDomain_of_types hR (hR.types x hx)
  rw [SymmetricModel.firstPriceBid_eq_rateBid hxd]
  refine (rateBid_le_of_growth (ω := M.ω) hR.isRate
    (fun y hy => SymmetricModel.mem_bidDomain_of_types hR (hR.types y hy))
    (hdiag.mono SymmetricModel.bidDomain_subset)
    (fun y hy => hv.diag_nonneg y (SymmetricModel.bidDomain_subset hy)) hmono
    (fun y hy => le_min (hW0 y hy) (hv.diag_nonneg y (hoc hy))) hd hx).trans (min_le_left _ _)

/-- **Every auction with nondecreasing linkage is at least as good as the first-price auction**
(Krishna, pp. 107-108): let `A` be an auction in which only the winner pays, `β` a symmetric and
increasing equilibrium of `A`, and let the expected price `W^A(z, x)` be nonnegative and
nondecreasing in `x`. Then the first-price auction yields at most the expected revenue of `A`, and
in `A` every type expects to pay at least the first-price bid on winning. -/
theorem firstPrice_revenue_le {A : Format (Fin (k + 2))} {β : ℝ → ℝ} (hA : IsIncreasingEq M A β)
    (hI : IsIncreasingEq M (firstPrice _ 0) (M.firstPriceBid v)) (pA : ∀ b i, A.payLose b i = 0)
    (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hW0 : ∀ i, ∀ x ∈ openSupport M.ω, 0 ≤ winPrice M A β i x x)
    (hW : ∀ i, ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x →
      winPrice M A β i x z ≤ winPrice M A β i x x) :
    M.expRevenue (firstPrice _ 0) (M.firstPriceBid v) ≤ M.expRevenue A β ∧
      ∀ i, ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ winPrice M A β i x x := by
  have e := fun (i : Fin (k + 2)) {x z : ℝ} (hx : x ∈ M.types) (hz : z ∈ closedSupport M.ω) =>
    mimicPay_eq_mul_winPrice pA hA.strict hA.sold hx hz i
  have key : ∀ i, ∀ x ∈ openSupport M.ω, M.firstPriceBid v x ≤ winPrice M A β i x x := fun i =>
    firstPriceBid_le_price (fun x hxo z hzo _ => by
      have hx := hR.types x hxo
      have hz := openSupport_subset_closedSupport _ hzo
      have := hA.incentive hv i hx hz
      rwa [e i hx hz, e i hx (M.types_subset hx)] at this) hv hR (hW0 i) (hW i)
  refine ⟨expRevenue_mono hA hI fun i x hx hxo => ?_, key⟩
  have hxc := M.types_subset hx
  have hG := hR.cdf_pos x hxo
  rw [e i hx hxc, mimicPay_eq_mul_winPrice (fun _ _ => rfl) hI.strict hI.sold hx hxc i]
  refine mul_le_mul_of_nonneg_left ?_ hG.le
  have : winPrice M (firstPrice _ 0) (M.firstPriceBid v) i x x = M.firstPriceBid v x := by
    rw [winPrice, winning_probability hx i x]
    simp only [firstPrice, Function.update_self]
    rw [setIntegral_const, winning_probability hx i x, smul_eq_mul, mul_div_cancel_left₀ _ hG.ne']
  rw [this]
  exact key i x hxo

/-- **The companion for expected payments** (Krishna, p. 110): let `N(z, x) ≥ 0` be the expected
payment of a type `x` who acts like `z`. If acting truthfully is optimal and `N(z, x)` is
nondecreasing in the true signal (only `N(x, z) ≤ N(x, x)` for `z ≤ x` is used), then
`N(x, x) ≥ ∫₀ˣ v(y, y) g(y | y) dy`, the bid in the all-pay auction. In particular this
integral is finite. -/
theorem integral_le_payment {N : ℝ → ℝ → ℝ} (h : IsIncentive M v N) (hv : M.IsReducedValue v)
    (hR : M.FirstPriceRegular) (hN0 : ∀ x ∈ openSupport M.ω, 0 ≤ N x x)
    (hN : ∀ z ∈ openSupport M.ω, ∀ x ∈ openSupport M.ω, z ≤ x → N x z ≤ N x x)
    {x : ℝ} (hx : x ∈ openSupport M.ω) :
    IntegrableOn (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) ∧
      ∫ y in Set.Ioc 0 x, v y y * M.highestDensity y y ≤ N x x := by
  have hoc := openSupport_subset_closedSupport M.ω
  have hsub : ∀ {a : ℝ}, 0 < a → a ≤ x → a ∈ openSupport M.ω := fun h1 h2 =>
    ⟨h1, lt_of_le_of_lt (by exact_mod_cast h2) hx.2⟩
  set n : ℝ → ℝ := fun y => N y y with hn
  set e : ℝ → ℝ := fun y => (closedSupport M.ω).indicator (fun y => v y y) y *
    M.highestDensity y y with he
  have hem : Measurable e := (measurable_indicator_of_monotoneOn
    hv.monotoneOn_diag).mul (measurable_density_diag M)
  have ee : ∀ y ∈ openSupport M.ω, e y = v y y * M.highestDensity y y := fun y hy => by
    simp only [he, Set.indicator_of_mem (hoc hy)]
  have hg0 : ∀ y ∈ openSupport M.ω, 0 ≤ M.highestDensity y y := fun y hy =>
    SymmetricModel.highestDensity_nonneg (hR.types y hy) y
  have he0 : ∀ y ∈ openSupport M.ω, 0 ≤ e y := fun y hy => by
    rw [ee y hy]; exact mul_nonneg (hv.diag_nonneg y (hoc hy)) (hg0 y hy)
  have hstep : ∀ z ∈ openSupport M.ω, ∀ y ∈ openSupport M.ω, z ≤ y →
      n z + v z z * (M.highestCdf z y - M.highestCdf z z) ≤ n y := fun z hz y hy hzy =>
    payment_growth h hv (hR.types z hz) (hoc hy) hzy (hN z hz y hy hzy)
  have hmono : MonotoneOn n (openSupport M.ω) := fun z hz y hy hzy => by
    have h1 := hstep z hz y hy hzy
    have h2 := SymmetricModel.highestCdf_mono (hR.types z hz) hzy
    nlinarith [mul_nonneg (hv.diag_nonneg z (hoc hz)) (sub_nonneg.2 h2)]
  have hd : ∀ᵐ z, z ∈ openSupport M.ω → ∀ d, HasDerivAt n d z → e z ≤ d := by
    filter_upwards [ae_diag_growth hR] with z hφ hz d hdz
    obtain ⟨φ, hφ1, hφ2⟩ := hφ hz
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi z) (fun h => lt_irrefl z h)).1
      hdz.hasDerivWithinAt
    rw [ee z hz]
    refine le_of_tendsto_of_tendsto (hφ1.const_mul (v z z)) h1 ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport M.ω).mem_nhds hz)] with y hy hyo
    have hzy : z < y := hy
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hzy), mul_assoc]
    have h3 := mul_le_mul_of_nonneg_left (hφ2 y hzy) (hv.diag_nonneg z (hoc hz))
    linarith [hstep z hz y hyo hzy.le]
  -- the bound on `[a, x]`, then `a → 0`
  have key : ∀ a ∈ Set.Ioc 0 x, IntervalIntegrable e volume a x ∧ ∫ z in a..x, e z ≤ n x :=
    fun a ha => by
      have hao := hsub ha.1 ha.2
      obtain ⟨h1, h2⟩ := integral_le_of_growth hmono hem he0 hd hao ha.2 hx
      exact ⟨h1, h2.trans (sub_le_self _ (hN0 a hao))⟩
  have hseq := IsRate.tendsto_div_nat hx.1
  have hmem : ∀ j : ℕ, x / (j + 1) ∈ Set.Ioc 0 x := fun j =>
    ⟨by have := hx.1; positivity, div_le_self hx.1.le (by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])⟩
  have hint : IntegrableOn e (Set.Ioc 0 x) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (l := atTop) (I := n x)
      (a := fun j : ℕ => x / (j + 1)) (fun j => ?_) (tendsto_nhdsWithin_iff.1 hseq).1
      (.of_forall fun j => ?_)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hmem j).2).1 (key _ (hmem j)).1
    · refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_))
        ((intervalIntegral.integral_of_le (hmem j).2).symm.trans_le (key _ (hmem j)).2)
      exact Real.norm_of_nonneg (he0 z (hsub ((hmem j).1.trans hz.1) hz.2))
  have hcongr : Set.EqOn e (fun y => v y y * M.highestDensity y y) (Set.Ioc 0 x) := fun y hy =>
    ee y (hsub hy.1 hy.2)
  refine ⟨hint.congr_fun hcongr measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hcongr]
  exact le_of_tendsto (tendsto_integral_left hx.1.le hint (tendsto_nhdsWithin_iff.1 hseq).1
    fun j => ⟨(hmem j).1.le, (hmem j).2⟩) (.of_forall fun j => (key _ (hmem j)).2)

end Krishna.LinkagePrinciple
