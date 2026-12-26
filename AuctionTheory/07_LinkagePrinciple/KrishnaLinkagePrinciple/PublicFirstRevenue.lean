/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaLinkagePrinciple.PublicFirstPrice

/-!
# Public information in first-price auctions: the revenue

Krishna, *Auction Theory*, §7.2 (pp. 108-109): "the revelation of public information raises revenue
in a first-price auction."

* `exists_measurable_publicBid`: the bids `β̂^I(s, x)` are jointly measurable in `(s, x)`.
* `claim_7_public_firstPrice`: the expected revenue with public information is at least the revenue
  without, and type by type the expected price on winning is at least `β^I(x)`.
-/

namespace Krishna.LinkagePrinciple

open MeasureTheory Filter Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

namespace PublicModel

variable {k : ℕ} {P : PublicModel k} {M : SymmetricModel k} {V : ℝ → ℝ → ℝ → ℝ}

theorem continuousAt_publicBid (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular) {s : ℝ} (hs : s ∈ P.states) {x : ℝ}
    (hx : x ∈ openSupport P.ω) : ContinuousAt (P.publicBid V s) x := by
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hx.2
  have hxc := EReal.coe_lt_coe_iff.1 hc1
  have hco : c ∈ openSupport P.ω := ⟨hx.1.trans hxc, hc2⟩
  have h1 := ((SymmetricModel.equation_6_6 (hV s hs) (hR s hs)).1 (x / 2) c (half_pos hx.1)
    ((half_lt_self hx.1).trans hxc)
    (SymmetricModel.mem_bidDomain_of_types (hR s hs) ((hR s hs).types c hco))).1.continuousOn
  have h2 := h1.continuousAt (x := x) (by
    rw [Set.uIcc_of_le ((half_lt_self hx.1).trans hxc).le]
    exact Icc_mem_nhds (half_lt_self hx.1) hxc)
  exact h2.congr (.of_forall fun y => (publicBid_of_mem hs y).symm)

/-- The bids `β̂^I(s, x)` with public information are measurable in the public signal and the own
signal jointly: they are nondecreasing and continuous in `x`, and measurable in `s`. -/
theorem exists_measurable_publicBid (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    ∃ B : ℝ × ℝ → ℝ, Measurable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ s ∈ P.states, ∀ x ∈ openSupport P.ω, B (s, x) = P.publicBid V s x := by
  classical
  have hoc := openSupport_subset_closedSupport P.ω
  set E : ℝ × ℝ → ENNReal := fun p => ⨆ q : ℚ,
    if (q : ℝ) ∈ openSupport P.ω ∧ (q : ℝ) < p.2 then ENNReal.ofReal (P.publicBid V p.1 q) else 0
    with hE
  have hEm : Measurable E := by
    refine Measurable.iSup fun q => ?_
    by_cases hq : (q : ℝ) ∈ openSupport P.ω
    · simp only [hq, true_and]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        ((measurable_publicBid_state hV hR hst hq).comp measurable_fst).ennreal_ofReal
        measurable_const
    · simp only [hq, false_and, ↓reduceIte]; exact measurable_const
  refine ⟨fun p => (E p).toReal, hEm.ennreal_toReal, fun p => ENNReal.toReal_nonneg,
    fun s hs x hx => ?_⟩
  have hmono := ((claim_7_publicBid hV hR hst).2.1 s hs).monotoneOn
  suffices E (s, x) = ENNReal.ofReal (P.publicBid V s x) by
    simp only [this, ENNReal.toReal_ofReal (publicBid_nonneg hV hR s (hoc hx))]
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · split_ifs with hq
    · exact ENNReal.ofReal_le_ofReal (hmono (hoc hq.1) (hoc hx) hq.2.le)
    · exact bot_le
  · refine le_of_forall_lt fun c hc => ?_
    have hcont : ContinuousAt (fun y => ENNReal.ofReal (P.publicBid V s y)) x :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_publicBid hV hR hs hx)
    obtain ⟨l, hl, hl2⟩ := exists_Ioc_subset_of_mem_nhds (hcont (lt_mem_nhds hc)) ⟨0, hx.1⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hl hx.1)
    have hqo : (q : ℝ) ∈ openSupport P.ω :=
      ⟨(le_max_right _ _).trans_lt hq1, (EReal.coe_lt_coe_iff.2 hq2).trans hx.2⟩
    have h1 : c < ENNReal.ofReal (P.publicBid V s q) :=
      hl2 ⟨(le_max_left _ _).trans_lt hq1, hq2.le⟩
    refine h1.trans_le (le_trans (le_of_eq ?_) (le_iSup _ q))
    simp only [hqo, hq2, and_self, ↓reduceIte]

/-- **Public information raises the revenue of the first-price auction** (Krishna, pp. 108-109).
With `β̂^I(s, x)` the equilibrium bids given the public signal (`claim_7_publicBid`), the expected
revenue `E[R(S)]` is at least the expected revenue of the first-price auction without public
information; and for each type `x` the expected price on winning is at least `β^I(x)`. -/
theorem claim_7_public_firstPrice (h : P.IsHidden M) {v : ℝ → ℝ → ℝ} (hv : M.IsReducedValue v)
    (hstM : StrictMonoOn (fun x => v x x) (closedSupport M.ω)) (hRM : M.FirstPriceRegular)
    (hV : ∀ s hs, (P.given s hs).IsReducedValue (V s))
    (hR : ∀ s hs, (P.given s hs).FirstPriceRegular)
    (hst : ∀ s ∈ P.states, StrictMonoOn (fun x => V s x x) (closedSupport P.ω)) :
    M.firstPriceRevenue v ≤
        P.publicRevenue (fun s hs => (P.given s hs).firstPriceRevenue (V s)) ∧
      ∀ x ∈ openSupport P.ω, M.firstPriceBid v x ≤ P.publicPrice M V x x := by
  refine ⟨?_, fun x hx => claim_7_publicPrice_ge h hv hV hR hst hRM hx⟩
  have hoc := openSupport_subset_closedSupport P.ω
  obtain ⟨B, hBm, hB0, hB⟩ := exists_measurable_publicBid hV hR hst
  set a : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    if SymmetricModel.topOther x < x 0 then B (s, x 0) else 0 with ha
  have ham : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => a p.1 p.2 := by
    have h0 : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    exact Measurable.ite (measurableSet_lt
      (SymmetricModel.measurable_topOther.comp measurable_snd) h0)
      (hBm.comp (measurable_fst.prodMk h0)) measurable_const
  have ha0 : ∀ s x, 0 ≤ a s x := fun s x => by
    simp only [ha]; split_ifs
    exacts [hB0 _, le_rfl]
  set g : ℝ → (Fin (k + 2) → ℝ) → ℝ := fun s x =>
    P.states.indicator (fun s => a s x * P.f s x) s with hgdef
  have hgon : ∀ s ∈ P.states, ∀ x, g s x = a s x * P.f s x := fun s hs x =>
    Set.indicator_of_mem hs _
  have hgoff : ∀ s, s ∉ P.states → ∀ x, g s x = 0 := fun s hs x => Set.indicator_of_notMem hs _
  have hg : Measurable fun p : ℝ × (Fin (k + 2) → ℝ) => g p.1 p.2 :=
    (ham.mul P.f_meas).indicator (measurable_fst (P.measurableSet_states))
  have hg0 : ∀ s x, 0 ≤ g s x := fun s x => Set.indicator_nonneg
    (fun s _ => mul_nonneg (ha0 s x) (P.f_nonneg s x)) s
  -- a type `ω` has probability zero
  have htop : ∀ᵐ t : ℝ, t ∈ closedSupport P.ω → t ∈ openSupport P.ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℝ)),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) P.ω.toReal)] with t h0 h1 ht
    refine ⟨lt_of_le_of_ne ht.1 fun h' => h0 h'.symm, lt_of_le_of_ne ht.2 fun h' => h1 ?_⟩
    rw [Set.mem_singleton_iff, ← h', EReal.toReal_coe]
  have htop' : ∀ᵐ x : Fin (k + 2) → ℝ, x 0 ∈ closedSupport P.ω → x 0 ∈ openSupport P.ω :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin (k + 2) => (volume : Measure ℝ)) 0).ae htop
  have hae : ∀ s hs, ∀ᵐ x, SymmetricModel.payIf ((P.given s hs).firstPay (V s)) x * P.f s x =
      g s x := fun s hs => by
    filter_upwards [htop'] with x hx
    rw [hgon s hs]
    by_cases hc : s ∈ closedSupport P.ωS ∧ x ∈ cube (k + 2) P.ω
    swap
    · rw [P.f_zero s x hc, mul_zero, mul_zero]
    congr 1
    simp only [ha, SymmetricModel.payIf]
    split_ifs with hlt
    · have hxc := mem_cube.1 hc.2 0
      rw [hB s hs _ (hx hxc), publicBid_of_mem hs]
      exact Set.indicator_of_mem (show x 0 ∈ closedSupport (P.given s hs).ω from hxc) _
    · rfl
  have hq := SymmetricModel.measurable_firstPay hv hRM
  have hbM : ∀ x : Fin (k + 2) → ℝ, 0 ≤ SymmetricModel.payIf (M.firstPay v) x := fun x =>
    SymmetricModel.payIf_nonneg (SymmetricModel.firstPay_nonneg hv hRM) x
  refine (revenue_le_public (gM := fun x => SymmetricModel.payIf (M.firstPay v) x * M.f x) hg hg0
    hgoff (fun s => ?_) (fun s hs => ?_)
    ((SymmetricModel.measurable_payIf hq).mul M.f_meas)
    (fun x => mul_nonneg (hbM x) (M.f_nonneg x)) ?_ ?_).2.2
  · by_cases hs : s ∈ P.states
    swap
    · simp only [hgoff s hs, ENNReal.ofReal_zero, lintegral_zero]; exact bot_le
    obtain ⟨i1, i2⟩ := SymmetricModel.firstPay_le_secondPay (hV s hs) (hR s hs)
    exact lintegral_payment_le hs (hV s hs) (hR s hs).hasPosDiag (hg0 s) i1 i2 (hae s hs)
  · rw [SymmetricModel.firstPriceRevenue_eq (hV s hs) (hR s hs) (hst s hs), mul_assoc,
      integral_law_given]
    congr 1
    exact integral_congr_ae (hae s hs)
  · rw [SymmetricModel.firstPriceRevenue_eq hv hRM hstM, integral_law_model]
  · filter_upwards [htop] with t ht
    by_cases htc : t ∈ closedSupport P.ω
    swap
    · have : ∀ w : Fin (k + 1) → ℝ, M.f (Fin.cons t w) = 0 := fun w =>
        M.f_zero _ fun hc => htc (h.ω_eq ▸ (cons_mem_cube.1 hc).1)
      simp only [this, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
      exact bot_le
    have hto := ht htc
    have hoM : t ∈ openSupport M.ω := h.ω_eq ▸ hto
    have htM := hRM.types t hoM
    have hS := measurableSet_rivalsBelow k t
    have hm' : 0 < ∫ w in rivalsBelow k t, M.f (Fin.cons t w) := by
      rw [← highestCdf_mul_marg htM]; exact mul_pos (hRM.cdf_pos t hoM) htM
    have hb0 : 0 ≤ M.firstPriceBid v t :=
      ((SymmetricModel.firstPriceBid_properties hv hRM).2.1 t (h.ω_eq ▸ htc)).1
    -- the left side is the bid times the mass of winning
    have eL : ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (SymmetricModel.payIf (M.firstPay v)
        (Fin.cons t w) * M.f (Fin.cons t w)) =
        ENNReal.ofReal (M.firstPriceBid v t * ∫ w in rivalsBelow k t, M.f (Fin.cons t w)) := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        ((M.integrable_cons_f htM).integrableOn.const_mul _)
        (.of_forall fun w => mul_nonneg hb0 (M.f_nonneg _)), ← lintegral_indicator hS]
      refine lintegral_congr fun w => ?_
      by_cases hw : orderStat 1 w < t
      · rw [Set.indicator_of_mem (show w ∈ rivalsBelow k t from hw)]
        simp only [SymmetricModel.payIf, SymmetricModel.topOther_cons, Fin.cons_zero, hw,
          ↓reduceIte, SymmetricModel.firstPay, Set.indicator_of_mem
            (show t ∈ closedSupport M.ω from h.ω_eq ▸ htc)]
      · rw [Set.indicator_of_notMem (show w ∉ rivalsBelow k t from hw)]
        simp only [SymmetricModel.payIf, SymmetricModel.topOther_cons, Fin.cons_zero, hw,
          ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
    have hi := h.integrable_publicBid hV hR hst hRM hto
    have eR : ∫⁻ w : Fin (k + 1) → ℝ, ∫⁻ s, ENNReal.ofReal (g s (Fin.cons t w)) =
        ENNReal.ofReal (∫ s, P.publicBid V s t * P.wonMass s t t) := by
      have hgt : Measurable fun q : (Fin (k + 1) → ℝ) × ℝ =>
          ENNReal.ofReal (g q.2 (Fin.cons t q.1)) :=
        (hg.comp ((measurable_state_cons t).comp measurable_swap)).ennreal_ofReal
      rw [lintegral_lintegral_swap hgt.aemeasurable,
        ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s =>
          mul_nonneg (publicBid_nonneg hV hR s htc) (wonMass_nonneg _ _ _))]
      refine lintegral_congr_ae ?_
      filter_upwards [(h.integrable_slice htM).1.prod_right_ae] with s hs
      by_cases hsS : s ∈ P.states
      · rw [wonMass, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          (hs.integrableOn.const_mul _) (.of_forall fun w =>
            mul_nonneg (publicBid_nonneg hV hR s htc) (P.f_nonneg _ _)), ← lintegral_indicator hS]
        refine lintegral_congr fun w => ?_
        rw [hgon s hsS]
        by_cases hw : orderStat 1 w < t
        · rw [Set.indicator_of_mem (show w ∈ rivalsBelow k t from hw)]
          simp only [ha, SymmetricModel.topOther_cons, Fin.cons_zero, hw, ↓reduceIte,
            hB s hsS t hto]
        · rw [Set.indicator_of_notMem (show w ∉ rivalsBelow k t from hw)]
          simp only [ha, SymmetricModel.topOther_cons, Fin.cons_zero, hw, ↓reduceIte, zero_mul,
            ENNReal.ofReal_zero]
      · simp only [hgoff s hsS, publicBid_of_notMem hsS, zero_mul, ENNReal.ofReal_zero,
          lintegral_zero]
    rw [eL, eR]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := claim_7_publicPrice_ge h hv hV hR hst hRM hto
    rwa [publicPrice, le_div_iff₀ hm'] at key

end PublicModel

end Krishna.LinkagePrinciple
