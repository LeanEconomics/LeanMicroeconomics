/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.HazardRates
import KrishnaInterdependentValues.RateDistribution
import KrishnaInterdependentValues.SealedBidGames

/-!
# The first-price auction with interdependent values

Krishna, *Auction Theory*, §6.4 (pp. 94-96).

* `SymmetricModel.firstPriceBid`: `β^I(x) = ∫₀ˣ v(y, y) dL(y | x)`.
* `lossCdf_isDistribution`: `L(· | x)` is a distribution function on `[0, x]`.
* `equation_6_6`: the differential equation, almost everywhere in general and at every interior
  point with continuity.
* `proposition_6_3`: `β^I` is a symmetric equilibrium, against all bids, inside or outside the range
  of `β^I`, and for every type, including `0` and `ω`.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- The signals `x` in `[0, ω]` for which `g(t | t) / G(t | t)` is integrable up to `x`, so that
`L(· | x)` in (6.7) is a distribution function on `(0, x]`. Under `FirstPriceRegular` it contains
all `x` in `[0, ω)` and all types (`mem_bidDomain_of_types`); the only point that can be missing is
`ω`. -/
def bidDomain (M : SymmetricModel k) : Set ℝ :=
  {x | x ∈ closedSupport M.ω ∧ (0 < x → IntervalIntegrable M.hazard volume (x / 2) x)}

theorem bidDomain_subset : M.bidDomain ⊆ closedSupport M.ω := fun _ hx => hx.1

theorem mem_bidDomain_of_types (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ M.types) :
    x ∈ M.bidDomain :=
  ⟨M.types_subset hx, fun h => hR.hazard_int _ _ (half_pos h) (half_le_self h.le) hx⟩

theorem mem_bidDomain_of_le (hR : M.FirstPriceRegular) {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hx : x ∈ M.bidDomain) : y ∈ M.bidDomain := by
  rcases hyx.eq_or_lt with rfl | hyx
  · exact hx
  rcases hy.eq_or_lt with rfl | hy
  · exact ⟨M.zero_mem_closedSupport, fun h => absurd h (lt_irrefl _)⟩
  · exact mem_bidDomain_of_types hR (hR.types y (mem_open_of_lt hy hyx hx.1))

/-- If a point of `[0, ω]` is not in the domain, it is `ω`; everything below it is in the domain. -/
theorem mem_bidDomain_of_lt (hR : M.FirstPriceRegular) {y x : ℝ} (hy : 0 ≤ y) (hyx : y < x)
    (hx : x ∈ closedSupport M.ω) : y ∈ M.bidDomain := by
  rcases hy.eq_or_lt with rfl | hy
  · exact ⟨M.zero_mem_closedSupport, fun h => absurd h (lt_irrefl _)⟩
  · exact mem_bidDomain_of_types hR (hR.types y (mem_open_of_lt hy hyx hx))

theorem FirstPriceRegular.isRate (hR : M.FirstPriceRegular) : IsRate M.bidDomain M.hazard where
  mem_of_le hy hyx hx := mem_bidDomain_of_le hR hy hyx hx
  mem_nonneg _ hx := hx.1.1
  nonneg _ ht := let ⟨h0, _, hx, h⟩ := ht
    hazard_nonneg_of_types (hR.types _ (mem_open_of_lt h0 h hx.1))
  int a b ha hab hb := by
    have hb0 := ha.trans_le hab
    have h1 := hb.2 hb0
    rcases le_or_gt (b / 2) a with h | h
    · refine h1.mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (half_le_self hb0.le)]
      exact Set.Icc_subset_Icc_left h
    · exact (hR.hazard_int a (b / 2) ha h.le (hR.types _
        (mem_open_of_lt (half_pos hb0) (half_lt_self hb0) hb.1))).trans h1
  div _ hx hx0 := hazard_not_integrable hR hx0 hx.1

/-- **`L(y | x)`** (Krishna, equation (6.7), p. 95):
`L(y | x) = exp (-∫_y^x g(t | t) / G(t | t) dt)` for `0 < y ≤ x`. -/
noncomputable def lossCdf (M : SymmetricModel k) (y x : ℝ) : ℝ := rateCdf M.hazard y x

/-- **Equation (6.7)** (Krishna, p. 95). -/
theorem equation_6_7 {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    M.lossCdf y x = Real.exp (-∫ t in y..x, M.highestDensity t t / M.highestCdf t t) := by
  rcases hyx.eq_or_lt with rfl | h
  · simp [lossCdf, rateCdf, not_le.2 hy]
  · simp only [lossCdf, rateCdf, not_le.2 hy, not_le.2 h, ↓reduceIte, rateKernel, hazard]

/-- The law on `[0, x]` with distribution function `L(· | x)`. -/
noncomputable def lossLaw (M : SymmetricModel k) (x : ℝ) : Measure ℝ := rateLaw M.hazard x

/-- **`L(· | x)` is a distribution function with support `[0, x]`** (Krishna, p. 95), for every
type `x > 0`, and every `x` in `bidDomain`; and `L(· | x')` stochastically dominates `L(· | x)` if
`x < x'`. -/
theorem lossCdf_isDistribution (hR : M.FirstPriceRegular) {x : ℝ} (hx0 : 0 < x)
    (hx : x ∈ M.bidDomain) :
    IsProbabilityMeasure (M.lossLaw x) ∧ (∀ᵐ y ∂(M.lossLaw x), y ∈ Set.Ioc 0 x) ∧
      (∀ y, (M.lossLaw x).real (Set.Iic y) = M.lossCdf y x) ∧
      Tendsto (fun y => M.lossCdf y x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ x' ∈ M.bidDomain, x ≤ x' → ∀ y, M.lossCdf y x' ≤ M.lossCdf y x := by
  obtain ⟨h1, h2, h3⟩ := hR.isRate.rateLaw_cdf hx0 hx
  refine ⟨h1, h2, h3, ?_, fun x' hx' h y => hR.isRate.rateCdf_antitone hx0 h hx' y⟩
  refine (hR.isRate.tendsto_kernel hx0 hx).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx0] with y hy
  simp only [lossCdf, rateCdf, not_le.2 hy.1, not_le.2 hy.2, ↓reduceIte]

open Classical in
/-- **The equilibrium strategy of the first-price auction** (Krishna, Proposition 6.3, p. 94):
`β^I(x) = ∫₀ˣ v(y, y) dL(y | x)`, the mean of `v(y, y)` under the law `L(· | x)`. If
`∫_y^ω g(t | t) / G(t | t) dt = ∞`, then `L(· | ω)` is the unit mass at `ω`, so that
`β^I(ω) = v(ω, ω)`; this signal has probability zero. -/
noncomputable def firstPriceBid (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ M.bidDomain then ∫ y, v y y ∂(M.lossLaw x) else v x x

/-- The formula of Proposition 6.3, in particular for all types. -/
theorem firstPriceBid_eq {x : ℝ} (hx : x ∈ M.bidDomain) :
    M.firstPriceBid v x = ∫ y, v y y ∂(M.lossLaw x) := by
  simp only [firstPriceBid, hx, ↓reduceIte]

theorem firstPriceBid_eq_rateBid {x : ℝ} (hx : x ∈ M.bidDomain) :
    M.firstPriceBid v x = rateBid M.hazard (fun y => v y y) x := firstPriceBid_eq hx

theorem firstPriceBid_of_notMem {x : ℝ} (hx : x ∉ M.bidDomain) : M.firstPriceBid v x = v x x := by
  simp only [firstPriceBid, hx, ↓reduceIte]

theorem IsReducedValue.diag_nonneg (hv : M.IsReducedValue v) :
    ∀ y ∈ closedSupport M.ω, 0 ≤ v y y := fun _ hy => hv.nonneg hy hy

/-- **Properties of `β^I`** (Krishna, pp. 94-95): `β(0) = 0`, `0 ≤ β(x) ≤ v(x, x)`, and `β` is
nondecreasing; it is strictly increasing and `β(x) < v(x, x)` for types `x > 0` if `v(x, x)` is
strictly increasing. -/
theorem firstPriceBid_properties (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    M.firstPriceBid v 0 = 0 ∧
    (∀ x ∈ closedSupport M.ω, 0 ≤ M.firstPriceBid v x ∧ M.firstPriceBid v x ≤ v x x) ∧
    MonotoneOn (M.firstPriceBid v) (closedSupport M.ω) ∧
    (StrictMonoOn (fun x => v x x) (closedSupport M.ω) →
      StrictMonoOn (M.firstPriceBid v) (closedSupport M.ω) ∧
      ∀ x ∈ M.bidDomain, 0 < x → M.firstPriceBid v x < v x x) := by
  have hr := hR.isRate
  have hW := hv.monotoneOn_diag
  have hW0 := hv.diag_nonneg
  have hW' := hW.mono (bidDomain_subset (M := M))
  have hW0' : ∀ y ∈ M.bidDomain, 0 ≤ v y y := fun y hy => hW0 y hy.1
  have h0 : (0 : ℝ) ∈ M.bidDomain :=
    ⟨M.zero_mem_closedSupport, fun h => absurd h (lt_irrefl _)⟩
  have hbd : ∀ x ∈ closedSupport M.ω, 0 ≤ M.firstPriceBid v x ∧ M.firstPriceBid v x ≤ v x x :=
    fun x hx => by
      by_cases h : x ∈ M.bidDomain
      · rw [firstPriceBid_eq_rateBid h]
        exact ⟨hr.rateBid_nonneg hW0' h, hr.rateBid_le hW' hW0' h⟩
      · rw [firstPriceBid_of_notMem h]; exact ⟨hW0 x hx, le_rfl⟩
  refine ⟨by rw [firstPriceBid_eq_rateBid h0]; exact IsRate.rateBid_zero _ _, hbd,
    fun x hx y hy hxy => ?_, fun hd => ⟨fun x hx y hy hxy => ?_, fun x hx hx0 => ?_⟩⟩
  · by_cases h : y ∈ M.bidDomain
    · have h' := mem_bidDomain_of_le hR hx.1 hxy h
      rw [firstPriceBid_eq_rateBid h, firstPriceBid_eq_rateBid h']
      exact hr.rateBid_monotoneOn hW' hW0' h' h hxy
    · rw [firstPriceBid_of_notMem h]
      exact (hbd x hx).2.trans (hW hx hy hxy)
  · by_cases h : y ∈ M.bidDomain
    · have h' := mem_bidDomain_of_le hR hx.1 hxy.le h
      rw [firstPriceBid_eq_rateBid h, firstPriceBid_eq_rateBid h']
      exact hr.rateBid_strictMonoOn (fun t ht => let ⟨p0, _, hx, hl⟩ := ht
        hR.hazard_pos (mem_open_of_lt p0 hl hx.1)) (hd.mono bidDomain_subset) hW0' h' h hxy
    · rw [firstPriceBid_of_notMem h]
      exact (hbd x hx).2.trans_lt (hd hx hy hxy)
  · rw [firstPriceBid_eq_rateBid hx]
    exact hr.rateBid_lt (hd.mono bidDomain_subset) hW0' hx0 hx

/-- **Equation (6.6)** (Krishna, p. 94): `β'(x) = (v(x, x) - β(x)) g(x | x) / G(x | x)`. Without
continuity assumptions it holds at almost every `x`, and `β` is absolutely continuous on compact
intervals of `(0, ω)`, or `(0, ω]` if `ω` is a type. It holds at every `0 < x < ω` if
`g(x | x) / G(x | x)` and `v(x, x)` are continuous. -/
theorem equation_6_6 (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) :
    (∀ a b, 0 < a → a < b → b ∈ M.bidDomain →
      AbsolutelyContinuousOnInterval (M.firstPriceBid v) a b ∧
      ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt (M.firstPriceBid v)
        ((v x x - M.firstPriceBid v x) * (M.highestDensity x x / M.highestCdf x x)) x) ∧
    (ContinuousOn M.hazard (openSupport M.ω) → ContinuousOn (fun x => v x x) (openSupport M.ω) →
      ∀ x ∈ openSupport M.ω, HasDerivAt (M.firstPriceBid v)
        ((v x x - M.firstPriceBid v x) * (M.highestDensity x x / M.highestCdf x x)) x) := by
  have hW' := hv.monotoneOn_diag.mono (bidDomain_subset (M := M))
  have hW0' : ∀ y ∈ M.bidDomain, 0 ≤ v y y := fun y hy => hv.diag_nonneg y hy.1
  have hloc : ∀ x ∈ openSupport M.ω,
      M.firstPriceBid v =ᶠ[nhds x] rateBid M.hazard fun y => v y y := fun x hx => by
    filter_upwards [(isOpen_openSupport M.ω).mem_nhds hx] with y hy
    exact firstPriceBid_eq_rateBid (mem_bidDomain_of_types hR (hR.types y hy))
  have hop : ∀ x ∈ openSupport M.ω, x ∈ M.bidDomain := fun x hx =>
    mem_bidDomain_of_types hR (hR.types x hx)
  refine ⟨fun a b ha hab hb => ?_, fun h1 h2 x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hR.isRate.rateBid_ae_hasDerivAt hW' hW0' ha hab hb
    refine ⟨h1.congr fun x hx => ?_, ?_⟩
    · rw [Set.uIcc_of_le hab.le] at hx
      exact (firstPriceBid_eq_rateBid (mem_bidDomain_of_le hR (ha.le.trans hx.1) hx.2 hb)).symm
    · filter_upwards [h2, measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) b)]
        with x hx hne hxI
      have hxI' := hxI
      rw [Set.uIcc_of_le hab.le] at hxI'
      have hxo := mem_open_of_lt (ha.trans_le hxI'.1) (lt_of_le_of_ne hxI'.2 hne) hb.1
      refine ((hx hxI).congr_of_eventuallyEq (hloc x hxo)).congr_deriv ?_
      rw [firstPriceBid_eq_rateBid (hop x hxo)]
      exact mul_comm _ _
  · have hsub : innerPart M.bidDomain ⊆ openSupport M.ω := fun t ht =>
      let ⟨p0, _, hx, hl⟩ := ht
      mem_open_of_lt p0 hl hx.1
    have hxi : x ∈ innerPart M.bidDomain := by
      obtain ⟨y, hy1, hy2⟩ := exists_real_between hx.2
      exact mem_innerPart hx.1 hy1 (hop y ⟨hx.1.trans hy1, hy2⟩)
    refine ((hR.isRate.rateBid_hasDerivAt hW' hW0' (h1.mono hsub) (h2.mono hsub)
      hxi).congr_of_eventuallyEq (hloc x hx)).congr_deriv ?_
    rw [firstPriceBid_eq_rateBid (hop x hx)]
    exact mul_comm _ _

/-! ### Integrals over the highest signal of the others -/

/-- `v(t, Y₁)` is integrable given `X₁ = t`, with mean `E[V₁ | X₁ = t]`. -/
theorem integrable_v (hv : M.IsReducedValue v) {t : ℝ} (ht : t ∈ M.types) :
    Integrable (v t) (M.highestLaw t) ∧
      ∫ s, v t s ∂(M.highestLaw t) = ∫ w, M.u (Fin.cons t w) ∂(M.belief t) := by
  obtain ⟨h1, h2⟩ := M.integral_mul_highest ht M.u_meas (fun _ hx => M.u_nonneg hx) M.u_symm
    (M.integrable_u_belief ht) (aestronglyMeasurable_const (b := (1 : ℝ)))
  simp only [one_mul] at h1 h2
  have he : M.condVal M.u t =ᵐ[M.highestLaw t] v t :=
    (M.ae_highestLaw ht).mono fun s hs => (hv.eq_condVal t s hs.2).symm
  exact ⟨(h2.1 (M.integrable_u_belief ht)).congr he, by rw [h1]; exact (integral_congr_ae he).symm⟩

theorem closed_ae_eq_Ioc {z : ℝ} (hz : z ∈ closedSupport M.ω) (t : ℝ) :
    ({s | s ∈ closedSupport M.ω ∧ s < z} : Set ℝ) =ᵐ[M.highestLaw t] Set.Ioc 0 z := by
  have h0 := M.highestLaw_absolutelyContinuous t (measure_singleton 0)
  have h1 := M.highestLaw_absolutelyContinuous t (measure_singleton z)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, measure_eq_zero_iff_ae_notMem.1 h1] with s
      h2 h3
  refine propext ⟨fun h => ⟨lt_of_le_of_ne h.1.1 fun h' => h2 h'.symm, h.2.le⟩, fun h => ?_⟩
  exact ⟨mem_closed_of_le h.1.le h.2 hz, lt_of_le_of_ne h.2 h3⟩

/-- `Π(z, x)` (Krishna, p. 95): the expected profit of a bidder with signal `x` who bids like a
bidder with signal `z`. -/
noncomputable def mimicProfit (M : SymmetricModel k) (v : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 z, (v x s - M.firstPriceBid v z) ∂(M.highestLaw x)

theorem highestCdf_eq_interval {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : 0 ≤ z) :
    M.highestCdf x z = ∫ s in (0 : ℝ)..z, M.highestDensity x s := by
  have h0 := highestCdf_of_nonpos hx le_rfl
  rw [highestCdf_eq_integral hx] at h0 ⊢
  rw [intervalIntegral.integral_of_le hz, ← Set.Iic_union_Ioc_eq_Iic hz,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_highestDensity hx).integrableOn (integrable_highestDensity hx).integrableOn, h0,
    zero_add]

theorem mimicProfit_eq (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types) {z : ℝ} (hz : 0 ≤ z) :
    M.mimicProfit v x z = (∫ s in (0 : ℝ)..z, v x s * M.highestDensity x s) -
      M.firstPriceBid v z * M.highestCdf x z := by
  have hi := (integrableOn_highestLaw_iff hx MeasurableSet.univ _).1 (integrable_v hv
      hx).1.integrableOn
  rw [integrableOn_univ] at hi
  rw [mimicProfit, setIntegral_highestLaw hx measurableSet_Ioc, highestCdf_eq_interval hx hz,
    intervalIntegral.integral_of_le hz, intervalIntegral.integral_of_le hz, ← integral_const_mul,
    ← integral_sub hi.integrableOn ((integrable_highestDensity hx).const_mul _).integrableOn]
  exact integral_congr_ae (.of_forall fun s => by simp only [sub_mul])

/-- **The derivative of `Π(z, x)`** (Krishna, p. 95) for almost every `z`. -/
theorem mimicProfit_ae_hasDerivAt (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ∈ M.bidDomain) :
    AbsolutelyContinuousOnInterval (M.mimicProfit v x) a b ∧
      ∀ᵐ z, z ∈ Set.uIcc a b → HasDerivAt (M.mimicProfit v x)
        ((v x z - M.firstPriceBid v z) * M.highestDensity x z -
          M.hazard z * (v z z - M.firstPriceBid v z) * M.highestCdf x z) z := by
  have hi := (integrableOn_highestLaw_iff hx MeasurableSet.univ _).1 (integrable_v hv
      hx).1.integrableOn
  rw [integrableOn_univ] at hi
  have hb0 := ha.trans hab
  have iN : IntervalIntegrable (fun s => v x s * M.highestDensity x s) volume 0 b :=
    hi.intervalIntegrable
  have iG : IntervalIntegrable (M.highestDensity x) volume 0 b :=
    (integrable_highestDensity hx).intervalIntegrable
  have hsub : Set.uIcc a b ⊆ Set.uIcc 0 b := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hb0.le]; exact Set.Icc_subset_Icc_left ha.le
  have aN := (iN.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
      hsub
  have aG := (iG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc).mono
      hsub
  obtain ⟨aB, dB⟩ := (equation_6_6 hv hR).1 a b ha hab hb
  set F : ℝ → ℝ := fun z => (∫ s in (0 : ℝ)..z, v x s * M.highestDensity x s) -
    M.firstPriceBid v z * ∫ s in (0 : ℝ)..z, M.highestDensity x s
  have hF : ∀ z, 0 ≤ z → M.mimicProfit v x z = F z := fun z hz => by
    rw [mimicProfit_eq hv hx hz, highestCdf_eq_interval hx hz]
  have hFac : AbsolutelyContinuousOnInterval F a b := aN.sub (aB.mul aG)
  rw [Set.uIcc_of_le hab.le] at hsub ⊢
  refine ⟨hFac.congr fun z hz => (hF z ?_).symm, ?_⟩
  · rw [Set.uIcc_of_le hab.le] at hz; exact ha.le.trans hz.1
  filter_upwards [iN.ae_hasDerivAt_integral, iG.ae_hasDerivAt_integral, dB] with z h1 h2 h3 hz
  have hz' : z ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab.le]
  have hz0 := ha.trans_le hz.1
  have d := (h1 (hsub hz) 0 Set.left_mem_uIcc).sub ((h3 hz').mul (h2 (hsub hz) 0 Set.left_mem_uIcc))
  refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [highestCdf_eq_interval hx hz0.le, hazard]
    ring
  · filter_upwards [lt_mem_nhds hz0] with y hy using hF y hy.le

/-- The sign of the derivative: `Π(·, x)` is nondecreasing on `(0, x]` and nonincreasing on
`[x, ω]`. This is where affiliation is used. -/
theorem mimicProfit_mono (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ∈ M.bidDomain) :
    (b ≤ x → M.mimicProfit v x a ≤ M.mimicProfit v x b) ∧
      (x ≤ a → M.mimicProfit v x b ≤ M.mimicProfit v x a) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have hxc := M.types_subset hx
  obtain ⟨h1, h2⟩ := mimicProfit_ae_hasDerivAt hv hR hx ha hab hb
  obtain ⟨h3, h4⟩ := ac_integral_eq_sub h1 h2
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at h4
  have hprop := firstPriceBid_properties hv hR
  have hfin : ∀ᵐ z, M.FiniteAt x z := (ae_pairE_ne_top hx).mono fun z hz => M.finiteAt_iff.2 hz
  constructor
  · intro hbx
    rw [← sub_nonneg, ← h4]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hfin] with z hz hzf
    have hzo := mem_open_of_lt (ha.trans hz.1) hz.2 hb.1
    have hzc := openSupport_subset_closedSupport _ hzo
    have hzx := hz.2.le.trans hbx
    have e1 := equation_6_1_ge hx (hR.types z hzo) hzf hzx
    have hG := hR.cdf_pos z hzo
    have e2 : M.hazard z * M.highestCdf x z ≤ M.highestDensity x z := by
      rw [hazard, div_mul_eq_mul_div, div_le_iff₀ hG]; exact e1
    have e3 := hv.mono z hzc x hxc z hzc z hzc hzx le_rfl
    have e4 := (hprop.2.1 z hzc).2
    have e5 := highestDensity_nonneg hx z
    change 0 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 e4),
      mul_le_mul_of_nonneg_right e3 e5]
  · intro hxa
    rw [← sub_nonpos, ← h4]
    refine setIntegral_nonpos_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hzo := mem_open_of_lt (ha.trans hz.1) hz.2 hb.1
    have hzc := openSupport_subset_closedSupport _ hzo
    have hzx := hxa.trans hz.1.le
    have e1 := equation_6_1_le hx (hR.types z hzo) (hR.finite z hzo) hzx
    have hG := hR.cdf_pos z hzo
    have e2 : M.highestDensity x z ≤ M.hazard z * M.highestCdf x z := by
      rw [hazard, div_mul_eq_mul_div, le_div_iff₀ hG]; exact e1
    have e3 := hv.mono x hxc z hzc z hzc z hzc hzx le_rfl
    have e4 := (hprop.2.1 z hzc).2
    have e5 := highestDensity_nonneg hx z
    change _ ≤ 0
    nlinarith [mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 e4),
      mul_le_mul_of_nonneg_right e3 e5]

theorem tendsto_highestCdf_zero {x : ℝ} (hx : x ∈ M.types) :
    Tendsto (fun n : ℕ => M.highestCdf x (1 / (n + 1))) atTop (nhds 0) := by
  have hc : Continuous fun z => ∫ s in (0 : ℝ)..z, M.highestDensity x s :=
    intervalIntegral.continuous_primitive
      (fun _ _ => (integrable_highestDensity hx).intervalIntegrable) 0
  have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [intervalIntegral.integral_same] at h
  refine h.congr fun n => ?_
  exact (highestCdf_eq_interval hx (by positivity)).symm

/-- **`Π(z, x)` is maximised by `z = x`** (Krishna, p. 96), for every type `x` and all `z` in
`[0, ω]`. -/
theorem mimicProfit_le (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular) {x : ℝ}
    (hx : x ∈ M.types) {z : ℝ} (hz : z ∈ closedSupport M.ω) :
    M.mimicProfit v x z ≤ M.mimicProfit v x x := by
  have hxc := M.types_subset hx
  have := M.isProbabilityMeasure_highestLaw hx
  have hprop := firstPriceBid_properties hv hR
  have hzero : ∀ x, M.mimicProfit v x 0 = 0 := fun x => by simp [mimicProfit]
  have hxd := mem_bidDomain_of_types hR hx
  -- a bidder who bids like a bidder with the signal `ω` that is not in the domain
  by_cases hzd : z ∈ M.bidDomain
  swap
  · have hxz : x < z := by
      by_contra hc
      exact hzd (mem_bidDomain_of_le hR hz.1 (not_lt.1 hc) hxd)
    have hz0 := hxc.1.trans_lt hxz
    have hP := M.isProbabilityMeasure_highestLaw hx
    have hvi := (integrable_v hv hx).1
    have hbz := hv.monotoneOn_diag hxc hz hxz.le
    have hbx := (hprop.2.1 x hxc).2.trans hbz
    have hi : ∀ c : ℝ, Integrable (fun s => v x s - c) (M.highestLaw x) := fun c =>
      hvi.sub (integrable_const c)
    rw [mimicProfit, mimicProfit, firstPriceBid_of_notMem hzd,
      ← Set.Ioc_union_Ioc_eq_Ioc hxc.1 hxz.le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi _).integrableOn (hi _).integrableOn]
    have e1 : ∫ s in Set.Ioc x z, (v x s - v z z) ∂(M.highestLaw x) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioc fun s hs => sub_nonpos.2
        (hv.mono x hxc z hz s (mem_closed_of_le (hxc.1.trans hs.1.le) hs.2 hz) z hz hxz.le hs.2)
    have e2 : ∫ s in Set.Ioc 0 x, (v x s - v z z) ∂(M.highestLaw x) ≤
        ∫ s in Set.Ioc 0 x, (v x s - M.firstPriceBid v x) ∂(M.highestLaw x) :=
      integral_mono (hi _).integrableOn (hi _).integrableOn fun s => sub_le_sub_left hbx _
    linarith
  rcases le_total z x with h | h
  · rcases hz.1.eq_or_lt with h0 | hz0
    · subst h0
      rcases h.eq_or_lt with h0 | hx0
      · rw [← h0]
      rw [hzero]
      have hlim : Tendsto (fun n : ℕ => -(v x x * M.highestCdf x (1 / (n + 1)))) atTop (nhds 0) :=
          by
        simpa using ((tendsto_highestCdf_zero hx).const_mul (v x x)).neg
      refine le_of_tendsto hlim ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hx0]
        with n hn
      have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
      have hnc := mem_closed_of_le hn0.le hn.le hxc
      refine le_trans ?_ ((mimicProfit_mono hv hR hx hn0 hn.le hxd).1 le_rfl)
      rw [mimicProfit_eq hv hx hn0.le, neg_le_sub_iff_le_add]
      have e1 : M.firstPriceBid v (1 / (n + 1)) ≤ v x x :=
        (hprop.2.1 _ hnc).2.trans (hv.monotoneOn_diag hnc hxc hn.le)
      have e2 : 0 ≤ ∫ s in (0 : ℝ)..(1 / (n + 1)), v x s * M.highestDensity x s := by
        rw [intervalIntegral.integral_of_le hn0.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs => mul_nonneg
          (hv.nonneg hxc (mem_closed_of_le hs.1.le hs.2 hnc)) (highestDensity_nonneg hx s)
      have e3 := mul_le_mul_of_nonneg_right e1 (M.highestCdf_nonneg x (1 / (n + 1)))
      linarith
    · exact (mimicProfit_mono hv hR hx hz0 h hxd).1 le_rfl
  · rcases hxc.1.eq_or_lt with h0 | hx0
    · subst h0
      rcases h.eq_or_lt with h0 | hz0
      · rw [← h0]
      rw [hzero]
      have hlim : Tendsto (fun n : ℕ => v 0 z * M.highestCdf 0 (1 / (n + 1))) atTop (nhds 0) := by
        simpa using (tendsto_highestCdf_zero hx).const_mul (v 0 z)
      refine ge_of_tendsto hlim ?_
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hz0]
        with n hn
      have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
      have hnc := mem_closed_of_le hn0.le hn.le hz
      refine le_trans ((mimicProfit_mono hv hR hx hn0 hn.le hzd).2 hn0.le) ?_
      have hi := (integrableOn_highestLaw_iff hx MeasurableSet.univ _).1
        (integrable_v hv hx).1.integrableOn
      rw [integrableOn_univ] at hi
      rw [mimicProfit_eq hv hx hn0.le]
      have e2 : ∫ s in (0 : ℝ)..(1 / (n + 1)), v 0 s * M.highestDensity 0 s ≤
          v 0 z * M.highestCdf 0 (1 / (n + 1)) := by
        rw [highestCdf_eq_interval hx hn0.le, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hn0.le, intervalIntegral.integral_of_le hn0.le]
        refine setIntegral_mono_on hi.integrableOn
          ((integrable_highestDensity hx).const_mul _).integrableOn measurableSet_Ioc fun s hs => ?_
        exact mul_le_mul_of_nonneg_right (hv.mono 0 hxc 0 hxc s
          (mem_closed_of_le hs.1.le hs.2 hnc) z hz le_rfl (hs.2.trans hn.le))
          (highestDensity_nonneg hx s)
      have e3 := mul_nonneg (hprop.2.1 _ hnc).1 (M.highestCdf_nonneg 0 (1 / (n + 1)))
      linarith
    · exact (mimicProfit_mono hv hR hx hx0 h hzd).2 le_rfl

/-- The expected profit in the first-price auction when the others follow `β^I`. -/
theorem firstPrice_interim (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) {x : ℝ} (hx : x ∈ M.types)
    (i : Fin (k + 2)) {b : ℝ} (hb : 0 ≤ b) :
    (M.auction (firstPrice _ 0)).interim (fun _ => M.firstPriceBid v) i x b =
      ∫ s in M.below (M.firstPriceBid v) b, (v x s - b) ∂(M.highestLaw x) := by
  have := M.isProbabilityMeasure_highestLaw hx
  exact (interim_eq_setIntegral (firstPrice_paysByHighest 0) hv
    ((firstPriceBid_properties hv hR).2.2.2 hd).1 hx i hb (integrable_const b).integrableOn).2

/-- The interim payoff of the bid `β(z)` is `Π(z, x)`. -/
theorem firstPrice_interim_bid (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) {x : ℝ} (hx : x ∈ M.types)
    (i : Fin (k + 2)) {z : ℝ} (hz : z ∈ closedSupport M.ω) :
    (M.auction (firstPrice _ 0)).interim (fun _ => M.firstPriceBid v) i x (M.firstPriceBid v z) =
      M.mimicProfit v x z := by
  have hprop := firstPriceBid_properties hv hR
  rw [firstPrice_interim hv hR hd hx i (hprop.2.1 z hz).1, below_eq (hprop.2.2.2 hd).1 hz]
  exact setIntegral_congr_set (closed_ae_eq_Ioc hz x)

/-- A nonempty set of reals contains an increasing sequence that passes every point of the set but
possibly the greatest. -/
theorem exists_seq_cofinal {S : Set ℝ} (hS : S.Nonempty) :
    ∃ (z : ℕ → ℝ) (m : ℝ), (∀ n, z n ∈ S) ∧ ∀ s ∈ S, s ≠ m → ∀ᶠ n in atTop, s ≤ z n := by
  by_cases hb : BddAbove S
  · obtain ⟨z, -, hz, hzS⟩ := exists_seq_tendsto_sSup hS hb
    refine ⟨z, sSup S, hzS, fun s hs hne => ?_⟩
    have : s < sSup S := lt_of_le_of_ne (le_csSup hb hs) hne
    exact (hz.eventually_const_lt this).mono fun n hn => hn.le
  · have h : ∀ n : ℕ, ∃ z ∈ S, (n : ℝ) < z := fun n => by
      by_contra hc
      push Not at hc
      exact hb ⟨n, fun z hz => hc z hz⟩
    choose z hzS hz using h
    refine ⟨z, 0, hzS, fun s _ _ => ?_⟩
    filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
    exact (Nat.le_ceil s).trans ((Nat.cast_le.2 hn).trans (hz n).le)

/-- **Proposition 6.3** (Krishna, pp. 94-96). In the first-price auction
`β^I(x) = ∫₀ˣ v(y, y) dL(y | x)`, with `L` from (6.7), is a symmetric equilibrium: when the others
follow `β^I`, the bid `β^I(x)` is optimal for a bidder with signal `x` against all alternative bids,
whether or not they are in the range of `β^I`. It is assumed that `v(x, x)` is strictly increasing
and that the regularity conditions `FirstPriceRegular` hold. Neither the densities nor `v` have to
be continuous. -/
theorem proposition_6_3 (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    (hd : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) :
    M.IsSymmetricEq (firstPrice _ 0) (M.firstPriceBid v) := by
  intro i x hx b
  have hxc := M.types_subset hx
  have hprop := firstPriceBid_properties hv hR
  obtain ⟨hβ, -⟩ := hprop.2.2.2 hd
  have hP := M.isProbabilityMeasure_highestLaw hx
  set β := M.firstPriceBid v
  have h0c := M.zero_mem_closedSupport
  have h00 : 0 ≤ M.mimicProfit v x x := by
    have := mimicProfit_le hv hR hx h0c
    rwa [mimicProfit, Set.Ioc_self, setIntegral_empty] at this
  change (M.auction (firstPrice _ 0)).interim (fun _ => β) i x b ≤
    (M.auction (firstPrice _ 0)).interim (fun _ => β) i x (β x)
  rw [firstPrice_interim_bid hv hR hd hx i hxc]
  rcases lt_or_ge b 0 with hb | hb
  · rw [interim_of_lt_reserve (firstPrice_paysByHighest 0) _ i x hb]; exact h00
  rw [firstPrice_interim hv hR hd hx i hb]
  set S := M.below β b
  have hSm : MeasurableSet S := measurableSet_below hβ.monotoneOn b
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, setIntegral_empty]; exact h00
  obtain ⟨z, m, hzS, hz⟩ := exists_seq_cofinal hne
  have hvi := (integrable_v hv hx).1
  -- the loss from `b` instead of `β(z n)` is at most the integral over the signals above `z n`
  have hle : ∀ n, ∫ s in S, (v x s - b) ∂(M.highestLaw x) ≤
      M.mimicProfit v x x + ∫ s, (S ∩ Set.Ioi (z n)).indicator (v x) s ∂(M.highestLaw x) := by
    intro n
    have hzc := (hzS n).1
    have hz0 := (hprop.2.1 _ hzc).1
    have hsplit : S = {s | s ∈ closedSupport M.ω ∧ s < z n} ∪ (S ∩ Set.Ici (z n)) := by
      ext s
      constructor
      · intro hs
        rcases lt_or_ge s (z n) with h | h
        exacts [Or.inl ⟨hs.1, h⟩, Or.inr ⟨hs, h⟩]
      · rintro (hs | hs)
        exacts [⟨hs.1, (hβ hs.1 hzc hs.2).trans (hzS n).2⟩, hs.1]
    have hA : MeasurableSet {s | s ∈ closedSupport M.ω ∧ s < z n} :=
      (measurableSet_closedSupport _).inter measurableSet_Iio
    have hdisj : Disjoint {s | s ∈ closedSupport M.ω ∧ s < z n} (S ∩ Set.Ici (z n)) :=
      Set.disjoint_left.2 fun s h1 h2 => absurd h1.2 (not_lt.2 h2.2)
    have hi1 : Integrable (fun s => v x s - β (z n)) (M.highestLaw x) :=
      hvi.sub (integrable_const _)
    have hi2 : Integrable (fun s => v x s - b) (M.highestLaw x) := hvi.sub (integrable_const _)
    have hae : (S ∩ Set.Ici (z n) : Set ℝ) =ᵐ[M.highestLaw x] (S ∩ Set.Ioi (z n) : Set ℝ) :=
      by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1
          (M.highestLaw_absolutelyContinuous x (measure_singleton (z n)))] with s hs
        exact propext ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 fun h' => hs h'.symm⟩,
          fun h => ⟨h.1, Set.mem_Ici.2 (le_of_lt (Set.mem_Ioi.1 h.2))⟩⟩
    calc ∫ s in S, (v x s - b) ∂(M.highestLaw x)
        ≤ ∫ s in S, (v x s - β (z n)) ∂(M.highestLaw x) :=
          integral_mono hi2.integrableOn hi1.integrableOn fun s => by
            have := (hzS n).2; simp only; linarith
      _ = (∫ s in {s | s ∈ closedSupport M.ω ∧ s < z n}, (v x s - β (z n)) ∂(M.highestLaw x)) +
          ∫ s in S ∩ Set.Ici (z n), (v x s - β (z n)) ∂(M.highestLaw x) := by
        conv_lhs => rw [hsplit]
        exact setIntegral_union hdisj (hSm.inter measurableSet_Ici) hi1.integrableOn
          hi1.integrableOn
      _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [setIntegral_congr_set (closed_ae_eq_Ioc hzc x)]
          exact mimicProfit_le hv hR hx hzc
        · rw [setIntegral_congr_set hae, integral_indicator (hSm.inter measurableSet_Ioi)]
          exact integral_mono hi1.integrableOn hvi.integrableOn fun s => sub_le_self _ hz0
  have hlim : Tendsto (fun n => ∫ s, (S ∩ Set.Ioi (z n)).indicator (v x) s ∂(M.highestLaw x)) atTop
      (nhds (∫ _, (0 : ℝ) ∂(M.highestLaw x))) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖v x s‖)
      (fun n => hvi.1.indicator (hSm.inter measurableSet_Ioi)) hvi.norm
      (fun n => .of_forall fun s => norm_indicator_le_norm_self _ _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (M.highestLaw_absolutelyContinuous x (measure_singleton m))] with s hs
    refine tendsto_const_nhds.congr' ?_
    by_cases hsS : s ∈ S
    · filter_upwards [hz s hsS hs] with n hn
      exact (Set.indicator_of_notMem (fun h => absurd h.2 (not_lt.2 hn)) _).symm
    · exact .of_forall fun n => (Set.indicator_of_notMem (fun h => hsS h.1) _).symm
  rw [integral_zero] at hlim
  simpa using ge_of_tendsto' (hlim.const_add (M.mimicProfit v x x)) hle

end SymmetricModel

end Krishna.InterdependentValues
