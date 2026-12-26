/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.UniformSignals
import KrishnaInterdependentValues.FirstPriceEquilibrium
import KrishnaInterdependentValues.IndependentSignals

/-!
# Problem 8.1: the first-price auction with a reserve price and affiliated private values

Krishna, *Auction Theory*, p. 125. The model is that of §6.4 with private values, `u(x) = x₁`.

* `reserveStrategy`: the strategy `β(x, r) = x - ∫_r^x L(y | x) dy` of (8.4) for `x ≥ r`. A bidder
  with `x < r` stays out; this is represented by the bid `x` below the reserve price.
* `equation_8_4`: the formula (8.4), and `β(x, r) = E[max(r, Y)]` for `Y` with the distribution
  function `L(· | x)`.
* `problem_8_1`: the strategy is a symmetric equilibrium.

The proof uses the auction without a reserve price in which the object is worth `max(r, x) - r` to a
bidder with signal `x`: the bids above `r` in the auction with the reserve price `r` are the bids of
that auction plus `r`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues
open Krishna.InterdependentValues Krishna.InterdependentValues.SymmetricModel

variable {k : ℕ}

/-- The value above the reserve price. -/
noncomputable def excessValue (r x : ℝ) : ℝ := max r x - r

theorem excessValue_of_ge {r x : ℝ} (h : r ≤ x) : excessValue r x = x - r := by
  rw [excessValue, max_eq_right h]

theorem excessValue_of_le {r x : ℝ} (h : x ≤ r) : excessValue r x = 0 := by
  rw [excessValue, max_eq_left h, sub_self]

theorem excessValue_bounds {r x : ℝ} (hr : 0 ≤ r) : 0 ≤ excessValue r x ∧
    excessValue r x ≤ |x| := by
  rcases le_total r x with h | h
  · rw [excessValue_of_ge h]
    exact ⟨by linarith, by linarith [le_abs_self x]⟩
  · rw [excessValue_of_le h]
    exact ⟨le_rfl, abs_nonneg x⟩

theorem excessValue_mono (r : ℝ) : Monotone (excessValue r) := fun _ _ h =>
  sub_le_sub_right (max_le_max_left r h) r

theorem measurable_excessValue (r : ℝ) (k : ℕ) :
    Measurable fun x : Fin (k + 2) → ℝ => excessValue r (x 0) := by
  have h : Measurable (excessValue r) := (measurable_const.max measurable_id).sub_const r
  have h0 : Measurable fun x : Fin (k + 2) → ℝ => x 0 := measurable_pi_apply 0
  exact h.comp h0

/-- The symmetric model with private values in which the object is worth `max(r, x) - r` to a bidder
with signal `x`. The signals are those of `M`. -/
noncomputable def excessModel (M : SymmetricModel k) (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0)
    {r : ℝ} (hr : 0 ≤ r) : SymmetricModel k where
  ω := M.ω
  f := M.f
  u x := excessValue r (x 0)
  ω_pos := M.ω_pos
  f_meas := M.f_meas
  f_nonneg := M.f_nonneg
  f_one := M.f_one
  f_symm := M.f_symm
  f_aff := M.f_aff
  f_zero := M.f_zero
  u_meas := measurable_excessValue r k
  u_symm σ x y := by simp only [Fin.cons_zero]
  u_mono x _ y _ hxy := excessValue_mono r (hxy 0)
  u_zero := excessValue_of_le hr
  u_int := by
    refine M.u_int.mono ((measurable_excessValue r k).mul M.f_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ cube (k + 2) M.ω
    · obtain ⟨h0, h1⟩ := excessValue_bounds (x := x 0) hr
      rw [norm_mul, norm_mul, hu x hx, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [M.f_zero x hx, mul_zero, mul_zero]
  u_int_slice t ht := by
    have hm : Measurable fun w : Fin (k + 1) → ℝ => (Fin.cons t w : Fin (k + 2) → ℝ) :=
      (measurable_fin_cons (k + 1)).comp measurable_prodMk_left
    have hg := ((measurable_excessValue r k).mul M.f_meas).comp hm
    refine (M.u_int_slice t ht).mono hg.aestronglyMeasurable (.of_forall fun w => ?_)
    by_cases hx : (Fin.cons t w : Fin (k + 2) → ℝ) ∈ cube (k + 2) M.ω
    · obtain ⟨h0, h1⟩ := excessValue_bounds (x := (Fin.cons t w : Fin (k + 2) → ℝ) 0) hr
      rw [norm_mul, norm_mul, hu _ hx, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [M.f_zero _ hx, mul_zero, mul_zero]

variable {M : SymmetricModel k} {r : ℝ}

theorem excessModel_reduced (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r) :
    (excessModel M hu hr).IsReducedValue fun x _ => excessValue r x := by
  refine ⟨fun t s h => ?_, fun _ _ _ _ _ _ _ _ h _ => excessValue_mono r h,
    excessValue_of_le hr⟩
  have hp : 0 < (excessModel M hu hr).pairMass t s := h
  have : (excessModel M hu hr).condVal (excessModel M hu hr).u t s =
      (excessModel M hu hr).condVal (fun _ => excessValue r t) t s :=
    condVal_congr fun z _ _ => by
      change excessValue r ((Fin.cons t _ : Fin (k + 2) → ℝ) 0) = _
      rw [Fin.cons_zero]
  rw [this, condVal, integral_const_mul]
  exact (mul_div_cancel_right₀ _ hp.ne').symm

theorem excessModel_regular (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r)
    (hR : M.FirstPriceRegular) : (excessModel M hu hr).FirstPriceRegular where
  types := hR.types
  cdf_pos := hR.cdf_pos
  finite := hR.finite
  hazard_int := hR.hazard_int

/-- The bid of (8.4) without the reserve price: the mean of `max(r, y) - r` under `L(· | x)`. -/
noncomputable def excessBid (M : SymmetricModel k) (r x : ℝ) : ℝ :=
  M.firstPriceBid (fun x _ => excessValue r x) x

/-- **The strategy in Problem 8.1** (Krishna, equation (8.4), p. 125). For `x ≥ r` it is
`β(x, r) = E[max(r, Y)]`, where `Y` has the distribution function `L(· | x)`; `equation_8_4` has the
formula of the text. A bidder with `x < r` does not participate: his bid `x` is below the reserve
price. -/
noncomputable def reserveStrategy (M : SymmetricModel k) (r x : ℝ) : ℝ :=
  if x < r then x else r + excessBid M r x

theorem reserveStrategy_of_lt {x : ℝ} (h : x < r) : reserveStrategy M r x = x := by
  simp only [reserveStrategy, h, ↓reduceIte]

theorem reserveStrategy_of_ge {x : ℝ} (h : r ≤ x) :
    reserveStrategy M r x = r + excessBid M r x := by
  simp only [reserveStrategy, not_lt.2 h, ↓reduceIte]

/-- **Equation (8.4)** (Krishna, p. 125): `β(x, r) = x - ∫_r^x L(y | x) dy` for `x ≥ r`. -/
theorem equation_8_4 (hR : M.FirstPriceRegular) (hr : 0 < r) {x : ℝ} (hrx : r ≤ x)
    (hx : x ∈ M.bidDomain) :
    reserveStrategy M r x = x - ∫ y in r..x, M.lossCdf y x ∧
      reserveStrategy M r x = ∫ y, max r y ∂(M.lossLaw x) := by
  have hx0 := hr.trans_le hrx
  obtain ⟨hP, hs, hc⟩ := hR.isRate.rateLaw_cdf hx0 hx
  have hP' : IsProbabilityMeasure (M.lossLaw x) := hP
  have h1 : excessBid M r x = ∫ y, excessValue r y ∂(M.lossLaw x) := firstPriceBid_eq hx
  have hm : Measurable (excessValue r) := (measurable_const.max measurable_id).sub_const r
  have hmem : ∀ᵐ y ∂(M.lossLaw x), excessValue r y ∈ Set.Icc 0 (x - r) :=
    hs.mono fun y hy => ⟨(excessValue_bounds hr.le).1, by
      rw [← excessValue_of_ge hrx]; exact excessValue_mono r hy.2⟩
  have hint : Integrable (excessValue r) (M.lossLaw x) :=
    (integrable_const (x - r)).mono' hm.aestronglyMeasurable
      (hmem.mono fun y hy => by rw [Real.norm_of_nonneg hy.1]; exact hy.2)
  have h2 : ∫ y, excessValue r y ∂(M.lossLaw x) =
      ∫ p in (0 : ℝ)..x - r, (1 - M.lossCdf (p + r) x) := by
    refine integral_of_cdf hm (sub_nonneg.2 hrx) hmem fun p hp => ?_
    refine Eq.trans ?_ (hc (p + r))
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, excessValue, tsub_le_iff_right, sup_le_iff,
      and_iff_right_iff_imp]
    exact fun _ => by linarith [hp.1]
  have hi : IntervalIntegrable (fun y => M.lossCdf y x) volume r x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrx]
    have hmo : Monotone fun y => M.lossCdf y x := fun a b hab => by
      change rateCdf _ _ _ ≤ rateCdf _ _ _
      rw [← hc, ← hc]
      exact measureReal_mono (Set.Iic_subset_Iic.2 hab)
    refine (integrable_const (1 : ℝ)).mono' hmo.measurable.aestronglyMeasurable
      (.of_forall fun y => ?_)
    change ‖rateCdf _ _ _‖ ≤ 1
    rw [← hc, Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  constructor
  · rw [reserveStrategy_of_ge hrx, h1, h2,
      intervalIntegral.integral_comp_add_right (fun y => 1 - M.lossCdf y x) r, zero_add,
      sub_add_cancel, intervalIntegral.integral_sub intervalIntegrable_const hi]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [reserveStrategy_of_ge hrx, h1]
    simp only [excessValue] at hint ⊢
    have h3 : Integrable (fun y => max r y) (M.lossLaw x) :=
      (hint.add (integrable_const r)).congr (.of_forall fun y => by
        change max r y - r + r = max r y
        ring)
    rw [integral_sub h3 (integrable_const r)]
    simp

theorem excessBid_bounds (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r)
    (hR : M.FirstPriceRegular) {x : ℝ} (hx : x ∈ closedSupport M.ω) :
    0 ≤ excessBid M r x ∧ excessBid M r x ≤ excessValue r x :=
  (firstPriceBid_properties (excessModel_reduced hu hr) (excessModel_regular hu hr hR)).2.1 x hx

theorem excessBid_monotone (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 ≤ r)
    (hR : M.FirstPriceRegular) : MonotoneOn (excessBid M r) (closedSupport M.ω) :=
  (firstPriceBid_properties (excessModel_reduced hu hr) (excessModel_regular hu hr hR)).2.2.1

theorem excessBid_strict (hR : M.FirstPriceRegular) (hr : 0 < r) :
    StrictMonoOn (excessBid M r) {x | x ∈ closedSupport M.ω ∧ r ≤ x} := by
  have hrate := hR.isRate
  have hW : MonotoneOn (excessValue r) M.bidDomain := (excessValue_mono r).monotoneOn _
  have hW0 : ∀ y ∈ M.bidDomain, 0 ≤ excessValue r y := fun y _ => (excessValue_bounds hr.le).1
  have heq : ∀ x ∈ M.bidDomain, excessBid M r x = rateBid M.hazard (excessValue r) x :=
    fun x hx => firstPriceBid_eq_rateBid hx
  have hlt : ∀ x ∈ M.bidDomain, r < x → rateBid M.hazard (excessValue r) x < x - r :=
    fun x hx hrx => by
      have h := hrate.rateBid_le_mix hW hW0 hr hrx.le hx
      rw [excessValue_of_le le_rfl, excessValue_of_ge hrx.le, zero_mul, zero_add] at h
      have h1 := mul_pos (sub_pos.2 hrx) (rateKernel_pos M.hazard r x)
      linarith
  rintro x ⟨hx, hrx⟩ y ⟨hy, -⟩ hxy
  have hry := hrx.trans_lt hxy
  by_cases hyd : y ∈ M.bidDomain
  · have hxd := mem_bidDomain_of_le hR hx.1 hxy.le hyd
    have hx0 := hr.trans_le hrx
    obtain ⟨h1, h2⟩ := hrate.rateBid_sub hW hW0 hx0 hxy hyd
    rw [heq x hxd, heq y hyd, ← sub_pos, ← h2]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on h1 (fun t ht => ?_) hxy
    have htd := mem_bidDomain_of_le hR (hx0.trans ht.1).le ht.2.le hyd
    have hrt := hrx.trans_lt ht.1
    refine mul_pos (hR.hazard_pos (mem_open_of_lt (hx0.trans ht.1) ht.2 hy)) ?_
    rw [excessValue_of_ge hrt.le]
    exact sub_pos.2 (hlt t htd hrt)
  · have e : excessBid M r y = y - r := by
      rw [← excessValue_of_ge hry.le]
      exact firstPriceBid_of_notMem hyd
    have hle : excessBid M r x ≤ x - r := by
      by_cases hxd : x ∈ M.bidDomain
      · rw [heq x hxd, ← excessValue_of_ge hrx]
        exact hrate.rateBid_le hW hW0 hxd
      · rw [← excessValue_of_ge hrx]
        exact (firstPriceBid_of_notMem hxd).le
    rw [e]
    linarith

/-- **The strategy is increasing.** -/
theorem reserveStrategy_strictMonoOn (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hr : 0 < r)
    (hR : M.FirstPriceRegular) : StrictMonoOn (reserveStrategy M r) (closedSupport M.ω) := by
  intro x hx y hy hxy
  rcases lt_or_ge x r with h | h
  · rw [reserveStrategy_of_lt h]
    rcases lt_or_ge y r with h' | h'
    · rwa [reserveStrategy_of_lt h']
    · rw [reserveStrategy_of_ge h']
      linarith [(excessBid_bounds hu hr.le hR hy).1]
  · rw [reserveStrategy_of_ge h, reserveStrategy_of_ge (h.trans hxy.le)]
    exact add_lt_add_right (excessBid_strict hR hr ⟨hx, h⟩ ⟨hy, h.trans hxy.le⟩ hxy) r

/-- In the auction without a reserve price no bid gives more than the best imitation of another
type, also if the strategy of the others is constant for low signals. -/
theorem deviation_le_mimic {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v) (hR : M.FirstPriceRegular)
    {x : ℝ} (hx : x ∈ M.types) (b : ℝ) :
    ∫ s in M.below (M.firstPriceBid v) b, (v x s - b) ∂(M.highestLaw x) ≤
      M.mimicProfit v x x := by
  have hprop := firstPriceBid_properties hv hR
  have hβ := hprop.2.2.1
  have hP := M.isProbabilityMeasure_highestLaw hx
  set β := M.firstPriceBid v
  have h00 : 0 ≤ M.mimicProfit v x x := by
    have := mimicProfit_le hv hR hx M.zero_mem_closedSupport
    rwa [mimicProfit, Set.Ioc_self, setIntegral_empty] at this
  set S := M.below β b
  have hSm : MeasurableSet S := measurableSet_below hβ b
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, setIntegral_empty]; exact h00
  obtain ⟨z, m, hzS, hz⟩ := exists_seq_cofinal hne
  have hvi := (integrable_v hv hx).1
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
        exacts [⟨hs.1, (hβ hs.1 hzc hs.2.le).trans_lt (hzS n).2⟩, hs.1]
    have hdisj : Disjoint {s | s ∈ closedSupport M.ω ∧ s < z n} (S ∩ Set.Ici (z n)) :=
      Set.disjoint_left.2 fun s h1 h2 => absurd h1.2 (not_lt.2 h2.2)
    have hi1 : Integrable (fun s => v x s - β (z n)) (M.highestLaw x) :=
      hvi.sub (integrable_const _)
    have hi2 : Integrable (fun s => v x s - b) (M.highestLaw x) := hvi.sub (integrable_const _)
    have hae : (S ∩ Set.Ici (z n) : Set ℝ) =ᵐ[M.highestLaw x] (S ∩ Set.Ioi (z n) : Set ℝ) := by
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

/-- **Problem 8.1** (Krishna, p. 125). In the first-price auction with the reserve price `r > 0` and
affiliated private values it is a symmetric equilibrium that bidders with values `x < r` do not
participate, and bidders with values `x ≥ r` bid `β(x, r) = x - ∫_r^x L(y | x) dy`: the strategy is
optimal against all alternative bids. The reserve price need not be small, and `ω` may be
infinite. -/
theorem problem_8_1 (hu : ∀ x ∈ cube (k + 2) M.ω, M.u x = x 0) (hR : M.FirstPriceRegular)
    (hr : 0 < r) (hrω : r ∈ closedSupport M.ω) :
    M.IsSymmetricEq (firstPrice _ r) (reserveStrategy M r) ∧
      (∀ x < r, reserveStrategy M r x < r) ∧
      ∀ x ∈ M.bidDomain, r ≤ x → r ≤ reserveStrategy M r x ∧
        reserveStrategy M r x = x - ∫ y in r..x, M.lossCdf y x := by
  have hv := isReducedValue_private hu
  have hv' := excessModel_reduced hu hr.le
  have hR' := excessModel_regular hu hr.le hR
  have hβ := reserveStrategy_strictMonoOn hu hr hR
  refine ⟨fun i t ht b => ?_, fun x hx => by rwa [reserveStrategy_of_lt hx], fun x hx hrx =>
    ⟨?_, (equation_8_4 hR hr hrx hx).1⟩⟩
  swap
  · rw [reserveStrategy_of_ge hrx]
    linarith [(excessBid_bounds hu hr.le hR hx.1).1]
  have hP := M.isProbabilityMeasure_highestLaw ht
  have htc := M.types_subset ht
  have hint : ∀ b, r ≤ b → (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t b
      = ∫ s in M.below (reserveStrategy M r) b, (t - b) ∂(M.highestLaw t) := fun b hb =>
    (interim_eq_setIntegral (firstPrice_paysByHighest r) hv hβ ht i hb
      (integrable_const b).integrableOn).2
  have hout : ∀ b < r,
      (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t b = 0 := fun b hb =>
    interim_of_lt_reserve (firstPrice_paysByHighest r) _ i t hb
  change _ ≤ (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t
    (reserveStrategy M r t)
  rcases lt_or_ge t r with htr | htr
  · rw [reserveStrategy_of_lt htr, hout t htr]
    rcases lt_or_ge b r with hb | hb
    · rw [hout b hb]
    · rw [hint b hb]
      exact integral_nonpos fun s => by change t - b ≤ 0; linarith
  · -- the profit is that of the bid minus `r` in the auction with the values `max(r, x) - r`
    have hown : (M.auction (firstPrice _ r)).interim (fun _ => reserveStrategy M r) i t
        (reserveStrategy M r t) =
        (excessModel M hu hr.le).mimicProfit (fun x _ => excessValue r x) t t := by
      have h0 := (excessBid_bounds hu hr.le hR htc).1
      rw [hint _ (by rw [reserveStrategy_of_ge htr]; linarith), below_eq hβ htc,
        setIntegral_congr_set (closed_ae_eq_Ioc htc t), mimicProfit, excessValue_of_ge htr,
        reserveStrategy_of_ge htr]
      change _ = ∫ s in Set.Ioc 0 t, (t - r - excessBid M r t) ∂(M.highestLaw t)
      congr 1
      funext s
      ring
    rw [hown]
    have h00 : 0 ≤ (excessModel M hu hr.le).mimicProfit (fun x _ => excessValue r x) t t := by
      have := mimicProfit_le hv' hR' ht M.zero_mem_closedSupport
      rwa [mimicProfit, Set.Ioc_self, setIntegral_empty] at this
    rcases lt_trichotomy b r with hb | hb | hb
    · rw [hout b hb]; exact h00
    · have hrb : reserveStrategy M r r = r := by
        have h := excessBid_bounds hu hr.le hR hrω
        rw [excessValue_of_le le_rfl] at h
        rw [reserveStrategy_of_ge le_rfl, le_antisymm h.2 h.1, add_zero]
      refine le_trans (le_of_eq ?_) (mimicProfit_le hv' hR' ht hrω)
      have h := excessBid_bounds hu hr.le hR hrω
      rw [excessValue_of_le le_rfl] at h
      have h1 : excessBid M r r = 0 := le_antisymm h.2 h.1
      rw [hint b hb.ge, hb, ← congrArg (M.below (reserveStrategy M r)) hrb, below_eq hβ hrω,
        setIntegral_congr_set (closed_ae_eq_Ioc hrω t), mimicProfit, excessValue_of_ge htr]
      change _ = ∫ s in Set.Ioc 0 r, (t - r - excessBid M r r) ∂(M.highestLaw t)
      rw [h1]
      simp only [sub_zero]
    · refine le_trans (le_of_eq ?_) (deviation_le_mimic hv' hR' ht (b - r))
      rw [hint b hb.le, excessValue_of_ge htr]
      have hset : M.below (reserveStrategy M r) b = M.below (excessBid M r) (b - r) := by
        ext s
        refine and_congr_right fun hs => ?_
        rcases lt_or_ge s r with h | h
        · have h1 := excessBid_bounds hu hr.le hR hs
          rw [excessValue_of_le h.le] at h1
          rw [reserveStrategy_of_lt h, le_antisymm h1.2 h1.1]
          exact ⟨fun _ => sub_pos.2 hb, fun _ => h.trans hb⟩
        · rw [reserveStrategy_of_ge h, lt_sub_iff_add_lt']
      rw [hset]
      change _ = ∫ s in M.below (excessBid M r) (b - r), (t - r - (b - r)) ∂(M.highestLaw t)
      congr 1
      funext s
      ring

end Krishna.Asymmetries
