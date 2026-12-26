/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMechanismDesign.BilateralTrade

/-!
# The VCG mechanism for bilateral trade

Krishna, *Auction Theory*, the proof of Proposition 5.7 (pp. 79-80).

* `tradeVCG T`: trade iff `V > C`; then the buyer pays `max {C, v̲}` and the seller receives
  `min {V, c̄}`. `tradeVCG_eq_vcg`: these are the payments (5.22).
* `tradeVCG_dominant`: truth-telling is a weakly dominant strategy for both agents.
  `tradeVCG_isRegular`, `tradeVCG_properties`: the mechanism is efficient, incentive compatible and
  individually rational.
* `claim_5_trade_payoffs`: the types with a positive expected payoff. A buyer with a value
  `v > v̲` need not have one (`buyer_payoff_printed_false`).
* `claim_5_trade_deficit`: the deficit is `min {V, c̄} - max {C, v̲}`. It equals `V - C` only if
  `V ≤ c̄` and `C ≥ v̲` (`trade_deficit_printed_false`).
* `claim_5_trade_other`: every other efficient, incentive compatible and individually rational
  mechanism has at least the expected deficit of the VCG mechanism.
-/

namespace Krishna.MechanismDesign

open MeasureTheory Krishna.Foundations

/-- **p. 79** (Krishna): the VCG mechanism for bilateral trade. If `V ≤ C` there is no trade and no
payment. If `V > C` the good is traded, the buyer pays `max {C, v̲}` and the seller receives
`min {V, c̄}`. -/
noncomputable def tradeVCG (T : TradeEnv) : TradeMechanism where
  p v c := if c < v then 1 else 0
  P v c := if c < v then max c T.vlo else 0
  R v c := if c < v then min v T.chi else 0

variable {T : TradeEnv}

/-- The mechanism on p. 79 is the VCG mechanism (5.22) for the trade problem. -/
theorem tradeVCG_eq_vcg {x : Fin 2 → ℝ} (hx : T.toEnv.IsProfile x) :
    (tradeVCG T).toDirect.Q x = (vcg T.toEnv tradeRule).Q x ∧
      (tradeVCG T).toDirect.M x = (vcg T.toEnv tradeRule).M x := by
  have h0 : x 0 ∈ Set.Icc T.vlo T.vhi := hx 0
  have h1 := TradeEnv.mem_X_one.1 (hx 1)
  have hiff : -x 1 < x 0 ↔ 0 < x 0 + x 1 := by constructor <;> intro h <;> linarith
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · simp only [TradeMechanism.toDirect, tradeVCG, vcg, vcgAt, tradeRule, hiff]
  · have hw := welfare_tradeRule x
    have e0 := welfare_eq_add tradeRule 0 x
    have e1 := welfare_eq_add tradeRule 1 x
    have hr : ∀ i, tradeRule x i = if 0 < x 0 + x 1 then 1 else 0 := fun _ => rfl
    rw [hw, hr] at e0 e1
    fin_cases i
    · change (if -x 1 < x 0 then max (-x 1) T.vlo else 0) = _
      rw [equation_5_22]
      change _ = welfare tradeRule (Function.update x 0 T.vlo) - welfareOthers tradeRule 0 x
      rw [welfare_tradeRule]
      simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
      by_cases h : 0 < x 0 + x 1
      · simp only [hiff, h, ↓reduceIte] at e0 ⊢
        rw [max_eq_left h.le] at e0
        rcases max_cases (-x 1) T.vlo with h2 | h2 <;>
          rcases max_cases (T.vlo + x 1) 0 with h3 | h3 <;> linarith [h2.1, h2.2, h3.1, h3.2]
      · simp only [hiff, h, ↓reduceIte] at e0 ⊢
        rw [max_eq_right (not_lt.1 h)] at e0
        rw [max_eq_right (by linarith [h0.1, not_lt.1 h])]
        linarith
    · change -(if -x 1 < x 0 then min (x 0) T.chi else 0) = _
      rw [equation_5_22]
      change _ = welfare tradeRule (Function.update x 1 (-T.chi)) - welfareOthers tradeRule 1 x
      rw [welfare_tradeRule]
      simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
      by_cases h : 0 < x 0 + x 1
      · simp only [hiff, h, ↓reduceIte] at e1 ⊢
        rw [max_eq_left h.le] at e1
        rcases min_cases (x 0) T.chi with h2 | h2 <;>
          rcases max_cases (x 0 + -T.chi) 0 with h3 | h3 <;> linarith [h2.1, h2.2, h3.1, h3.2]
      · simp only [hiff, h, ↓reduceIte] at e1 ⊢
        rw [max_eq_right (not_lt.1 h)] at e1
        rw [max_eq_right (by linarith [h1.2, not_lt.1 h])]
        linarith

/-- The gain of a buyer who reports his value `v ≥ v̲`, and of a seller who reports her cost
`c ≤ c̄`. -/
theorem tradeVCG_gain {v c : ℝ} :
    (tradeVCG T).p v c * v - (tradeVCG T).P v c = (if c < v then v - max c T.vlo else 0) ∧
      (tradeVCG T).R v c - (tradeVCG T).p v c * c =
        if c < v then min v T.chi - c else 0 := by
  simp only [tradeVCG]
  split_ifs <;> simp

/-- **p. 80** (Krishna): it is a weakly dominant strategy for the buyer to announce his value and
for the seller to announce her cost: this is optimal against every report of the other agent. -/
theorem tradeVCG_dominant {v c : ℝ} (hv : T.vlo ≤ v) (hc : c ≤ T.chi) (z t : ℝ) :
    (tradeVCG T).p z t * v - (tradeVCG T).P z t ≤ (tradeVCG T).p v t * v - (tradeVCG T).P v t ∧
      (tradeVCG T).R t z - (tradeVCG T).p t z * c ≤
        (tradeVCG T).R t c - (tradeVCG T).p t c * c := by
  constructor
  · rw [tradeVCG_gain.1]
    simp only [tradeVCG]
    split_ifs with h1 h2 h2
    · linarith
    · linarith [le_max_left t T.vlo]
    · rw [zero_mul, sub_zero]
      exact sub_nonneg.2 (max_le h2.le hv)
    · simp
  · rw [tradeVCG_gain.2]
    simp only [tradeVCG]
    split_ifs with h1 h2 h2
    · linarith
    · linarith [min_le_left t T.chi]
    · rw [zero_mul, sub_zero]
      exact sub_nonneg.2 (le_min h2.le hc)
    · simp

theorem measurable_tradeVCG (T : TradeEnv) :
    (Measurable fun x : ℝ × ℝ => (tradeVCG T).p x.1 x.2) ∧
      (Measurable fun x : ℝ × ℝ => (tradeVCG T).P x.1 x.2) ∧
      Measurable fun x : ℝ × ℝ => (tradeVCG T).R x.1 x.2 := by
  have hs : MeasurableSet {x : ℝ × ℝ | x.2 < x.1} := measurableSet_lt measurable_snd measurable_fst
  exact ⟨Measurable.ite hs measurable_const measurable_const,
    Measurable.ite hs (measurable_snd.max measurable_const) measurable_const,
    Measurable.ite hs (measurable_fst.min measurable_const) measurable_const⟩

/-- The payments of the VCG mechanism are bounded. -/
theorem tradeVCG_bound {v c : ℝ} (hv : v ∈ Set.Icc T.vlo T.vhi) (hc : c ∈ Set.Icc T.clo T.chi) :
    ‖(tradeVCG T).P v c‖ ≤ |T.vlo| + |T.vhi| + |T.clo| + |T.chi| ∧
      ‖(tradeVCG T).R v c‖ ≤ |T.vlo| + |T.vhi| + |T.clo| + |T.chi| := by
  have h1 := abs_nonneg T.vlo
  have h2 := abs_nonneg T.vhi
  have h3 := abs_nonneg T.clo
  have h4 := abs_nonneg T.chi
  have h5 : |v| ≤ |T.vlo| + |T.vhi| := (abs_le_max_abs_abs hv.1 hv.2).trans
    (max_le (by linarith) (by linarith))
  have h6 : |c| ≤ |T.clo| + |T.chi| := (abs_le_max_abs_abs hc.1 hc.2).trans
    (max_le (by linarith) (by linarith))
  simp only [tradeVCG, Real.norm_eq_abs]
  constructor
  · split_ifs
    · exact abs_max_le_max_abs_abs.trans (max_le (by linarith) (by linarith))
    · rw [abs_zero]; linarith
  · split_ifs
    · exact abs_min_le_max_abs_abs.trans (max_le (by linarith) (by linarith))
    · rw [abs_zero]; linarith

theorem tradeVCG_isRegular (T : TradeEnv) : (tradeVCG T).IsRegular T := by
  have := T.probV
  have := T.probC
  obtain ⟨m1, m2, m3⟩ := measurable_tradeVCG T
  have hae : ∀ᵐ x ∂(T.μV.prod T.μC), x.1 ∈ Set.Icc T.vlo T.vhi ∧ x.2 ∈ Set.Icc T.clo T.chi :=
    (Measure.quasiMeasurePreserving_fst.ae T.carriedV).and
      (Measure.quasiMeasurePreserving_snd.ae T.carriedC)
  refine ⟨m1, fun v _ c _ => ?_, fun v hv => ?_, fun c hc => ?_, ?_, ?_⟩
  · simp only [tradeVCG]; split_ifs <;> simp
  · exact Integrable.of_bound (m2.comp measurable_prodMk_left).aestronglyMeasurable _
      (T.carriedC.mono fun c hc => (tradeVCG_bound hv hc).1)
  · exact Integrable.of_bound (m3.comp measurable_prodMk_right).aestronglyMeasurable _
      (T.carriedV.mono fun v hv => (tradeVCG_bound hv hc).2)
  · exact Integrable.of_bound m2.aestronglyMeasurable _
      (hae.mono fun x hx => (tradeVCG_bound hx.1 hx.2).1)
  · exact Integrable.of_bound m3.aestronglyMeasurable _
      (hae.mono fun x hx => (tradeVCG_bound hx.1 hx.2).2)

/-- The integrals that define the expected payoffs exist. -/
theorem trade_payoff_integrable {M : TradeMechanism} (hM : M.IsRegular T) :
    (∀ v, ∀ z ∈ Set.Icc T.vlo T.vhi, Integrable (fun c => M.p z c * v - M.P z c) T.μC) ∧
      ∀ c, ∀ z ∈ Set.Icc T.clo T.chi, Integrable (fun v => M.R v z - M.p v z * c) T.μV :=
  ⟨fun v z hz => ((TradeMechanism.integrable_p_buyer hM hz).mul_const v).sub (hM.buyerInt z hz),
    fun c z hz => (hM.sellerInt z hz).sub
      ((TradeMechanism.integrable_p_seller hM hz).mul_const c)⟩

/-- **p. 80** (Krishna): the VCG mechanism for bilateral trade is efficient, incentive compatible
and individually rational. -/
theorem tradeVCG_properties (T : TradeEnv) :
    (tradeVCG T).IsEfficient T ∧ (tradeVCG T).IsIC T ∧ (tradeVCG T).IsIR T := by
  obtain ⟨i1, i2⟩ := trade_payoff_integrable (tradeVCG_isRegular T)
  refine ⟨fun v _ c _ h => by simp only [tradeVCG, h, ↓reduceIte], ⟨fun v hv z hz => ?_,
    fun c hc z hz => ?_⟩, ⟨fun v hv => ?_, fun c hc => ?_⟩⟩
  · exact integral_mono (i1 v z hz) (i1 v v hv) fun t =>
      (tradeVCG_dominant hv.1 (le_refl T.chi) z t).1
  · exact integral_mono (i2 c z hz) (i2 c c hc) fun t =>
      (tradeVCG_dominant (le_refl T.vlo) hc.2 z t).2
  · refine integral_nonneg fun c => ?_
    change 0 ≤ (tradeVCG T).p v c * v - (tradeVCG T).P v c
    rw [tradeVCG_gain.1]
    split_ifs with h
    · exact sub_nonneg.2 (max_le h.le hv.1)
    · exact le_rfl
  · refine integral_nonneg fun v => ?_
    change 0 ≤ (tradeVCG T).R v c - (tradeVCG T).p v c * c
    rw [tradeVCG_gain.2]
    split_ifs with h
    · exact sub_nonneg.2 (le_min h.le hc.2)
    · exact le_rfl

/-- **p. 80** (Krishna), corrected: in the VCG mechanism a buyer with value `v` has a positive
expected payoff iff `v > v̲` and `v > c̲`, and otherwise the payoff `0`; a seller with cost `c` has
a positive expected payoff iff `c < c̄` and `c < v̄`, and otherwise the payoff `0`. -/
theorem claim_5_trade_payoffs :
    (∀ v ∈ Set.Icc T.vlo T.vhi,
      (T.vlo < v ∧ T.clo < v → 0 < (tradeVCG T).buyerPayoff T v v) ∧
        (¬ (T.vlo < v ∧ T.clo < v) → (tradeVCG T).buyerPayoff T v v = 0)) ∧
      ∀ c ∈ Set.Icc T.clo T.chi,
        (c < T.chi ∧ c < T.vhi → 0 < (tradeVCG T).sellerPayoff T c c) ∧
          (¬ (c < T.chi ∧ c < T.vhi) → (tradeVCG T).sellerPayoff T c c = 0) := by
  obtain ⟨i1, i2⟩ := trade_payoff_integrable (tradeVCG_isRegular T)
  refine ⟨fun v hv => ⟨fun h => ?_, fun h => ?_⟩, fun c hc => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hnn : ∀ c, 0 ≤ (tradeVCG T).p v c * v - (tradeVCG T).P v c := fun c => by
      rw [tradeVCG_gain.1]
      split_ifs with h'
      · exact sub_nonneg.2 (max_le h'.le hv.1)
      · exact le_rfl
    refine (integral_pos_iff_support_of_nonneg hnn (i1 v v hv)).2 ?_
    refine (T.fullC T.clo (min v T.chi) le_rfl (lt_min h.2 T.c_lt) (min_le_right _ _)).trans_le
      (measure_mono fun c hc => ?_)
    have hcv : c < v := hc.2.trans_le (min_le_left _ _)
    rw [Function.mem_support, tradeVCG_gain.1]
    simp only [hcv, ↓reduceIte]
    exact (sub_pos.2 (max_lt hcv h.1)).ne'
  · refine integral_eq_zero_of_ae (T.carriedC.mono fun c hc => ?_)
    change (tradeVCG T).p v c * v - (tradeVCG T).P v c = 0
    rw [tradeVCG_gain.1]
    split_ifs with h'
    · have hv' : v = T.vlo := by
        by_contra hne
        exact h ⟨lt_of_le_of_ne hv.1 (Ne.symm hne), hc.1.trans_lt h'⟩
      rw [max_eq_right (hv' ▸ h'.le), hv', sub_self]
    · rfl
  · have hnn : ∀ v, 0 ≤ (tradeVCG T).R v c - (tradeVCG T).p v c * c := fun v => by
      rw [tradeVCG_gain.2]
      split_ifs with h'
      · exact sub_nonneg.2 (le_min h'.le hc.2)
      · exact le_rfl
    refine (integral_pos_iff_support_of_nonneg hnn (i2 c c hc)).2 ?_
    refine (T.fullV (max c T.vlo) T.vhi (le_max_right _ _) (max_lt h.2 T.v_lt) le_rfl).trans_le
      (measure_mono fun v hv => ?_)
    have hcv : c < v := (le_max_left _ _).trans_lt hv.1
    rw [Function.mem_support, tradeVCG_gain.2]
    simp only [hcv, ↓reduceIte]
    exact (sub_pos.2 (lt_min hcv h.1)).ne'
  · refine integral_eq_zero_of_ae (T.carriedV.mono fun v hv => ?_)
    change (tradeVCG T).R v c - (tradeVCG T).p v c * c = 0
    rw [tradeVCG_gain.2]
    split_ifs with h'
    · have hc' : c = T.chi := by
        by_contra hne
        exact h ⟨lt_of_le_of_ne hc.2 hne, h'.trans_le hv.2⟩
      rw [min_eq_right (hc' ▸ h'.le), hc', sub_self]
    · rfl

/-- **p. 80** (Krishna), as printed, is false: a buyer with a value `v > v̲` need not have a
positive expected payoff. If `V` is uniform on `[0, 1]` and `C` on `[1/2, 3/2]`, the value `1/4`
never trades. (Similarly for the seller.) -/
theorem buyer_payoff_printed_false : ∃ T : TradeEnv, T.vlo < T.chi ∧ T.clo < T.vhi ∧
    ∃ v ∈ Set.Icc T.vlo T.vhi, T.vlo < v ∧ (tradeVCG T).buyerPayoff T v v = 0 := by
  have hv : (1 / 4 : ℝ) ∈ Set.Icc (uniformTrade 0 (1 / 2)).vlo (uniformTrade 0 (1 / 2)).vhi := by
    constructor <;> norm_num [uniformTrade]
  refine ⟨uniformTrade 0 (1 / 2), by norm_num [uniformTrade], by norm_num [uniformTrade], 1 / 4,
    hv, by norm_num [uniformTrade], (claim_5_trade_payoffs.1 _ hv).2 fun h => ?_⟩
  have h2 : (1 / 2 : ℝ) < 1 / 4 := h.2
  norm_num at h2

/-- **p. 80** (Krishna), corrected: when there is trade the VCG mechanism has the deficit
`R - P = min {V, c̄} - max {C, v̲}`. If `v̲ < c̄` it is never negative, and it is positive unless
`V = v̲` or `C = c̄`. It is at most the gain from trade `V - C`, with equality iff `V ≤ c̄` and
`C ≥ v̲`. Without trade there are no payments. -/
theorem claim_5_trade_deficit (h1 : T.vlo < T.chi) {v c : ℝ} (hv : v ∈ Set.Icc T.vlo T.vhi)
    (hc : c ∈ Set.Icc T.clo T.chi) :
    (v ≤ c → (tradeVCG T).P v c = 0 ∧ (tradeVCG T).R v c = 0) ∧
      (c < v → (tradeVCG T).R v c - (tradeVCG T).P v c = min v T.chi - max c T.vlo ∧
        0 ≤ (tradeVCG T).R v c - (tradeVCG T).P v c ∧
        (T.vlo < v → c < T.chi → 0 < (tradeVCG T).R v c - (tradeVCG T).P v c) ∧
        (tradeVCG T).R v c - (tradeVCG T).P v c ≤ v - c ∧
        ((tradeVCG T).R v c - (tradeVCG T).P v c = v - c ↔ v ≤ T.chi ∧ T.vlo ≤ c)) := by
  refine ⟨fun h => by simp only [tradeVCG, not_lt.2 h, ↓reduceIte, and_self], fun h => ?_⟩
  have h0 : (tradeVCG T).R v c - (tradeVCG T).P v c = min v T.chi - max c T.vlo := by
    simp only [tradeVCG, h, ↓reduceIte]
  rw [h0]
  have h2 := min_le_left v T.chi
  have h3 := le_max_left c T.vlo
  refine ⟨rfl, sub_nonneg.2 (max_le (le_min h.le hc.2) (le_min hv.1 h1.le)),
    fun h4 h5 => sub_pos.2 (max_lt (lt_min h h5) (lt_min h4 h1)), by linarith,
    fun h4 => ⟨?_, ?_⟩, fun h4 => by rw [min_eq_left h4.1, max_eq_left h4.2]⟩
  · have : min v T.chi = v := by linarith
    exact min_eq_left_iff.1 this
  · have : max c T.vlo = c := by linarith
    exact max_eq_left_iff.1 this

/-- **p. 80** (Krishna), as printed, is false: when `V > C` the deficit need not be `V - C`. If `V`
is uniform on `[1/2, 3/2]` and `C` on `[0, 1]`, then at `V = 3/2` and `C = 0` the buyer pays `1/2`
and the seller receives `1`, a deficit of `1/2`, while `V - C = 3/2`. At `V = 1/2` and `C = 0` there
is trade and no deficit. -/
theorem trade_deficit_printed_false : ∃ T : TradeEnv, T.vlo < T.chi ∧ T.clo < T.vhi ∧
    (∃ v ∈ Set.Icc T.vlo T.vhi, ∃ c ∈ Set.Icc T.clo T.chi, c < v ∧
      (tradeVCG T).R v c - (tradeVCG T).P v c = 1 / 2 ∧ v - c = 3 / 2) ∧
    ∃ v ∈ Set.Icc T.vlo T.vhi, ∃ c ∈ Set.Icc T.clo T.chi, c < v ∧
      (tradeVCG T).R v c = (tradeVCG T).P v c := by
  refine ⟨uniformTrade (1 / 2) 0, by norm_num [uniformTrade], by norm_num [uniformTrade],
    ⟨3 / 2, by constructor <;> norm_num [uniformTrade], 0,
      by constructor <;> norm_num [uniformTrade], by norm_num, ?_, by norm_num⟩,
    1 / 2, by constructor <;> norm_num [uniformTrade], 0,
      by constructor <;> norm_num [uniformTrade], by norm_num, ?_⟩
  · norm_num [tradeVCG, uniformTrade]
  · norm_num [tradeVCG, uniformTrade]

/-- **p. 80** (Krishna): every efficient, incentive compatible and individually rational mechanism
has at least the expected deficit of the VCG mechanism, which is positive. -/
theorem claim_5_trade_other {M : TradeMechanism} (h1 : T.vlo < T.chi) (h2 : T.clo < T.vhi)
    (hM : M.IsRegular T) (heff : M.IsEfficient T) (hIC : M.IsIC T) (hIR : M.IsIR T) :
    0 < ∫ x, (tradeVCG T).R x.1 x.2 ∂(T.μV.prod T.μC) -
          ∫ x, (tradeVCG T).P x.1 x.2 ∂(T.μV.prod T.μC) ∧
      ∫ x, (tradeVCG T).R x.1 x.2 ∂(T.μV.prod T.μC) -
          ∫ x, (tradeVCG T).P x.1 x.2 ∂(T.μV.prod T.μC) ≤
        ∫ x, M.R x.1 x.2 ∂(T.μV.prod T.μC) - ∫ x, M.P x.1 x.2 ∂(T.μV.prod T.μC) := by
  have h := trade_revenue_le h1 h2 hM heff hIC hIR
  have hV : (tradeVCG T).toDirect.revenue T.toEnv = (vcg T.toEnv tradeRule).revenue T.toEnv :=
    (DirectMechanism.congr_ae fun i z hz => (T.toEnv.ae_isProfile_update hz).mono fun y hy =>
      ⟨congrFun (tradeVCG_eq_vcg hy).1 i, congrFun (tradeVCG_eq_vcg hy).2 i⟩).2.2
  rw [← hV, TradeMechanism.toDirect_revenue hM,
    TradeMechanism.toDirect_revenue (tradeVCG_isRegular T)] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

end Krishna.MechanismDesign
