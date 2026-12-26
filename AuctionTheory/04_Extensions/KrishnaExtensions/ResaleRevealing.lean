/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.ResaleModel
import KrishnaPrivateValues.HighestRivalValue

/-!
# Resale when the bids reveal the values

Krishna, *Auction Theory*, §4.4 (pp. 55-56). If the bidding strategies are strictly increasing, the
announced bids reveal the values, and the bidder who makes the offer asks for the value of the
rival whenever there is a gain from trade (`sellerRevealing`, `buyerRevealing`).

* `equation_4_29`, `equation_4_29_buyer`: the expected payment of a bidder who behaves as if his
  value were `z`, net of what he pays and receives for resale.
* `sellerRevealing_isEq`, `buyerRevealing_isEq`: if the two values have the same distribution, then
  the symmetric equilibrium strategies `E[X | X < x]` of the first-price auction, followed by these
  offers, are an equilibrium with resale, and it is efficient. So the conditions of Proposition 4.6
  can be met, and the assumption that the distributions differ is what makes efficiency impossible.
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-- The projection of a value on `[0, w]`; it makes the strategies below well defined for all real
numbers. -/
noncomputable def clampValue (w x : ℝ) : ℝ := max 0 (min x w)

theorem clampValue_eq {w x : ℝ} (hx : x ∈ Set.Icc 0 w) : clampValue w x = x := by
  rw [clampValue, min_eq_left hx.2, max_eq_right hx.1]

theorem clampValue_mem {w : ℝ} (hw : 0 ≤ w) (x : ℝ) : clampValue w x ∈ Set.Icc 0 w :=
  ⟨le_max_left _ _, max_le hw (min_le_right _ _)⟩

theorem clampValue_measurable (w : ℝ) : Measurable (clampValue w) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- The strategies on p. 55 (Krishna): after the bid `c` of the rival, whose value must be `φ_j(c)`,
the winner offers to sell at the price `φ_j(c)` if this is above his own value. Otherwise he asks
for his own value, which the rival rejects. Offers up to the own value are accepted. -/
noncomputable def sellerRevealing (β : Fin 2 → ℝ → ℝ) (w : ℝ) : ResaleProfile where
  bid := β
  offer i x _ c := max (clampValue w x) (poolBot (β (rival i)) w c)
  accept _ x _ _ p := if p ≤ x then 1 else 0

/-- The corresponding strategies if the loser makes the offer (p. 57): he offers to buy at the price
`φ_j(c)` if this is below his own value, and offers his own value otherwise. -/
noncomputable def buyerRevealing (β : Fin 2 → ℝ → ℝ) (w : ℝ) : ResaleProfile where
  bid := β
  offer i x _ c := min (clampValue w x) (poolBot (β (rival i)) w c)
  accept _ x _ _ p := if x ≤ p then 1 else 0

theorem sellerRevealing_rational (β : Fin 2 → ℝ → ℝ) (w : ℝ) :
    (sellerRevealing β w).BuyerRational := fun _ x _ _ p => by
  constructor
  · intro h; simp only [sellerRevealing, h.le, ↓reduceIte]
  · intro h; simp only [sellerRevealing, not_le.2 h, ↓reduceIte]

theorem buyerRevealing_rational (β : Fin 2 → ℝ → ℝ) (w : ℝ) :
    (buyerRevealing β w).OwnerRational := fun _ x _ _ p => by
  constructor
  · intro h; simp only [buyerRevealing, h.le, ↓reduceIte]
  · intro h; simp only [buyerRevealing, not_le.2 h, ↓reduceIte]

variable {w : ℝ} {β : Fin 2 → ℝ → ℝ}

theorem sellerRevealing_admissible (hw : 0 ≤ w) (hβ : ∀ i, Measurable (β i))
    (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x) : (sellerRevealing β w).IsAdmissible w where
  bid_meas := hβ
  offer_meas i := ((clampValue_measurable w).comp measurable_fst).max
    ((poolBot_mono hw).measurable.comp measurable_snd.snd)
  accept_meas _ := Measurable.ite (measurableSet_le measurable_snd.snd.snd measurable_fst)
    measurable_const measurable_const
  bid_nonneg := h0
  offer_mem i x _ c := ⟨(clampValue_mem hw x).1.trans (le_max_left _ _),
    max_le (clampValue_mem hw x).2 (poolBot_mem hw c).2⟩
  accept_mem _ x _ _ p := by
    simp only [sellerRevealing]
    split_ifs <;> constructor <;> norm_num

theorem buyerRevealing_admissible (hw : 0 ≤ w) (hβ : ∀ i, Measurable (β i))
    (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x) : (buyerRevealing β w).IsAdmissible w where
  bid_meas := hβ
  offer_meas i := ((clampValue_measurable w).comp measurable_fst).min
    ((poolBot_mono hw).measurable.comp measurable_snd.snd)
  accept_meas _ := Measurable.ite (measurableSet_le measurable_fst measurable_snd.snd.snd)
    measurable_const measurable_const
  bid_nonneg := h0
  offer_mem i x _ c := ⟨le_min (clampValue_mem hw x).1 (poolBot_mem hw c).1,
    (min_le_left _ _).trans (clampValue_mem hw x).2⟩
  accept_mem _ x _ _ p := by
    simp only [buyerRevealing]
    split_ifs <;> constructor <;> norm_num

/-- A strictly increasing strategy reveals the value. -/
theorem poolBot_eq {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Icc 0 w)) {x : ℝ}
    (hx : x ∈ Set.Icc 0 w) : poolBot g w (g x) = x := by
  refine le_antisymm (poolBot_le hg.monotoneOn hx) ?_
  by_contra! hlt
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  have hu0 := (poolBot_mem (g := g) (hx.1.trans hx.2) (g x)).1.trans hu1.le
  exact (hg ⟨hu0, hu2.le.trans hx.2⟩ hx hu2).ne (eq_of_poolBot_lt hg.monotoneOn hx hu1 hu2.le)

/-! ### Net payments -/

/-- What bidder `i` pays on balance if he behaves as if his value were `z` and the rival's value is
`t`, when the winner makes the offer: his bid minus the price that he receives if he wins, and the
price that he pays for the object if he loses and accepts the rival's offer. -/
noncomputable def sellerPaymentIntegrand (s : ResaleProfile) (i j : Fin 2) (z t : ℝ) : ℝ :=
  pairWin 0 (s.bid i z) (s.bid j t) * (s.bid i z -
      s.accept j t (s.bid j t) (s.bid i z) (s.offer i z (s.bid i z) (s.bid j t)) *
        s.offer i z (s.bid i z) (s.bid j t)) +
    pairWin 0 (s.bid j t) (s.bid i z) *
      (s.accept i z (s.bid i z) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i z)) *
        s.offer j t (s.bid j t) (s.bid i z))

/-- What bidder `i` pays on balance if he behaves as if his value were `z` and the rival's value is
`t`, when the loser makes the offer. -/
noncomputable def buyerPaymentIntegrand (s : ResaleProfile) (i j : Fin 2) (z t : ℝ) : ℝ :=
  pairWin 0 (s.bid i z) (s.bid j t) * (s.bid i z -
      s.accept i z (s.bid i z) (s.bid j t) (s.offer j t (s.bid j t) (s.bid i z)) *
        s.offer j t (s.bid j t) (s.bid i z)) +
    pairWin 0 (s.bid j t) (s.bid i z) *
      (s.accept j t (s.bid j t) (s.bid i z) (s.offer i z (s.bid i z) (s.bid j t)) *
        s.offer i z (s.bid i z) (s.bid j t))

/-- The expected net payment `m_i(z)` (Krishna, p. 55) when the winner makes the offer. -/
noncomputable def sellerPayment (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (z : ℝ) : ℝ :=
  ∫ t, sellerPaymentIntegrand s i j z t ∂E.law

/-- The expected net payment `m_i(z)` when the loser makes the offer. -/
noncomputable def buyerPayment (E : ValueDist) (s : ResaleProfile) (i j : Fin 2) (z : ℝ) : ℝ :=
  ∫ t, buyerPaymentIntegrand s i j z t ∂E.law

/-- The payoff is the value of the object if one owns it in the end, minus the net payment. -/
theorem sellerIntegrand_eq (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) :
    sellerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t =
      x * sellerOwner s i j x t - sellerPaymentIntegrand s i j x t := by
  unfold sellerIntegrand sellerOwner sellerPaymentIntegrand; ring

theorem buyerIntegrand_eq (s : ResaleProfile) (i j : Fin 2) (x t : ℝ) :
    buyerIntegrand s i j x (s.bid i x) (s.offer i x (s.bid i x)) t =
      x * buyerOwner s i j x t - buyerPaymentIntegrand s i j x t := by
  unfold buyerIntegrand buyerOwner buyerPaymentIntegrand; ring

/-- A payment of `b` whenever the rival's value is below `y`, corrected by transfers `g(t)` at the
values between `y` and `z`. -/
theorem integral_transfers (E : ValueDist) {y z b : ℝ} {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : ∀ᵐ t ∂E.law, h t = (Set.Iio y).indicator (fun _ => b) t -
      (Set.Ioo z y).indicator g t + (Set.Ioo y z).indicator g t) :
    ∫ t, h t ∂E.law = E.F y * b - ∫ t in z..y, g t * E.f t := by
  have := E.isProbabilityMeasure_law
  have hint : ∀ a c, Integrable ((Set.Ioo a c).indicator g) E.law := fun a c =>
    (integrable_indicator_iff measurableSet_Ioo).2
      ((hg.continuousOn.integrableOn_Icc (a := a) (b := c)).mono_set Set.Ioo_subset_Icc_self)
  have hval : ∀ a c, a ≤ c → ∫ t, (Set.Ioo a c).indicator g t ∂E.law =
      ∫ t in a..c, g t * E.f t := fun a c hac => by
    rw [integral_indicator measurableSet_Ioo, E.setIntegral_law _ measurableSet_Ioo,
      intervalIntegral.integral_of_le hac, integral_Ioc_eq_integral_Ioo]
  have hemp : ∀ a c, c ≤ a → ∫ t, (Set.Ioo a c).indicator g t ∂E.law = 0 := fun a c hac => by
    rw [Set.Ioo_eq_empty (not_lt.2 hac)]; simp
  have h1 : Integrable ((Set.Iio y).indicator fun _ => b) E.law :=
    (integrable_const b).indicator measurableSet_Iio
  have e1 := integral_add (h1.sub (hint z y)) (hint y z)
  have e2 := integral_sub h1 (hint z y)
  simp only [Pi.sub_apply] at e1
  rw [integral_congr_ae hh, e1, e2, integral_indicator measurableSet_Iio, setIntegral_const,
    E.law_real_Iio, smul_eq_mul]
  rcases le_total z y with hzy | hzy
  · rw [hval z y hzy, hemp y z hzy, add_zero]
  · rw [hemp z y hzy, hval y z hzy, intervalIntegral.integral_symm y z]
    ring

theorem ae_Ioo_of_width {E : ValueDist} (hw : E.ω = (w : EReal)) :
    ∀ᵐ t ∂E.law, t ∈ Set.Ioo 0 w := by
  have := E.ae_mem_openSupport
  rwa [hw, openSupport_coe] at this

theorem ae_ne_point (E : ValueDist) (x : ℝ) : ∀ᵐ t ∂E.law, t ≠ x := by
  have := E.noAtoms_law
  exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)

/-- **Equation (4.29)** (Krishna, p. 55). Let the strategies be strictly increasing, with resale at
the price offered by the winner. If bidder `i` behaves as if his value were `z`, and `y` is the
value at which the rival makes the same bid, `y = φ_j(β_i(z))`, then his expected net payment is
`F_j(y) β_i(z) - ∫_z^y max {z, t} f_j(t) dt`. -/
theorem equation_4_29 {E : ValueDist} (hw : E.ω = (w : EReal))
    (hβ : ∀ i, StrictMonoOn (β i) (Set.Icc 0 w)) (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x)
    (i : Fin 2) {y z : ℝ} (hy : y ∈ Set.Icc 0 w) (hz : z ∈ Set.Icc 0 w)
    (hyz : β (rival i) y = β i z) :
    sellerPayment E (sellerRevealing β w) i (rival i) z =
      E.F y * β i z - ∫ t in z..y, max z t * E.f t := by
  refine integral_transfers E (continuous_const.max continuous_id) ?_
  filter_upwards [ae_Ioo_of_width hw, ae_ne_point E y, ae_ne_point E z] with t ht hty htz
  have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
  simp only [sellerPaymentIntegrand, sellerRevealing, rival_rival, clampValue_eq hz,
    clampValue_eq htI, poolBot_eq (hβ i) hz, poolBot_eq (hβ (rival i)) htI]
  rcases lt_or_gt_of_ne hty with h1 | h1
  · have h2 : β (rival i) t < β i z := hyz ▸ hβ (rival i) htI hy h1
    rw [pairWin_of_gt (h0 i z hz) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
  · have h2 : β i z < β (rival i) t := hyz ▸ hβ (rival i) hy htI h1
    rw [pairWin_of_gt (h0 (rival i) t htI) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
    · simp [h3, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]

/-- **Equation (4.29) if the loser makes the offer** (Krishna, p. 57): the resale price is the
smaller of the two values. -/
theorem equation_4_29_buyer {E : ValueDist} (hw : E.ω = (w : EReal))
    (hβ : ∀ i, StrictMonoOn (β i) (Set.Icc 0 w)) (h0 : ∀ i, ∀ x ∈ Set.Icc 0 w, 0 ≤ β i x)
    (i : Fin 2) {y z : ℝ} (hy : y ∈ Set.Icc 0 w) (hz : z ∈ Set.Icc 0 w)
    (hyz : β (rival i) y = β i z) :
    buyerPayment E (buyerRevealing β w) i (rival i) z =
      E.F y * β i z - ∫ t in z..y, min z t * E.f t := by
  refine integral_transfers E (continuous_const.min continuous_id) ?_
  filter_upwards [ae_Ioo_of_width hw, ae_ne_point E y, ae_ne_point E z] with t ht hty htz
  have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
  simp only [buyerPaymentIntegrand, buyerRevealing, rival_rival, clampValue_eq hz,
    clampValue_eq htI, poolBot_eq (hβ i) hz, poolBot_eq (hβ (rival i)) htI]
  rcases lt_or_gt_of_ne hty with h1 | h1
  · have h2 : β (rival i) t < β i z := hyz ▸ hβ (rival i) htI hy h1
    rw [pairWin_of_gt (h0 i z hz) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
  · have h2 : β i z < β (rival i) t := hyz ▸ hβ (rival i) hy htI h1
    rw [pairWin_of_gt (h0 (rival i) t htI) h2, pairWin_of_lt h2]
    rcases lt_or_gt_of_ne htz with h3 | h3
    · simp [h1, h3, h3.le, not_lt.2 h1.le]
    · simp [h3, not_le.2 h3, not_lt.2 h3.le, not_lt.2 h1.le]

/-! ### The symmetric case -/

variable {E : ValueDist}

/-- The strategies of the symmetric first-price auction, `β(x) = E[X | X < x]`, for both bidders. -/
noncomputable def symmetricBids (E : ValueDist) : Fin 2 → ℝ → ℝ := fun _ => E.condMeanBelow

theorem symmetricBids_strictMonoOn (hw : E.ω = (w : EReal)) (i : Fin 2) :
    StrictMonoOn (symmetricBids E i) (Set.Icc 0 w) := by
  have := condMean_strictMonoOn E
  rwa [hw, closedSupport_coe] at this

/-- `∫_{t < z} (t - b) dF = F(z) (β(z) - b)`. -/
theorem integral_win_below (E : ValueDist) {z : ℝ} (hz : 0 ≤ z) (b : ℝ) :
    ∫ t, (Set.Iio z).indicator (fun t => t - b) t ∂E.law =
      E.F z * (E.condMeanBelow z - b) := by
  rw [integral_indicator measurableSet_Iio, E.setIntegral_law_Iio _ hz]
  have h1 : ∀ t, (t - b) * E.f t = t * E.f t - b * E.f t := fun t => by ring
  simp only [h1]
  rw [intervalIntegral.integral_sub (E.intervalIntegrable_id_mul_f 0 z)
    ((E.f_int.intervalIntegrable).const_mul b), intervalIntegral.integral_const_mul,
    ← E.F_eq_integral]
  rcases hz.eq_or_lt with h | h
  · rw [← h, E.F_zero]; simp
  · rw [mul_sub, E.F_mul_condMeanBelow h]; ring

/-- Winning at the bid `b` and reselling the object at the rival's value is not profitable. -/
theorem symmetric_win_nonpos (hw : E.ω = (w : EReal)) (hw0 : 0 ≤ w) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t, pairWin 0 b (E.condMeanBelow t) * (t - b) ∂E.law ≤ 0 := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  set z := poolBot E.condMeanBelow w b with hz
  have hzI : z ∈ Set.Icc 0 w := poolBot_mem hw0 b
  have hbdd : BddAbove {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ E.condMeanBelow t < b)} :=
    ⟨w, fun _ ht => ht.1.2⟩
  have hbelow : ∀ t, 0 < t → t < z → E.condMeanBelow t < b := fun t ht0 htz => by
    have hne : {t | t ∈ Set.Icc 0 w ∧ (t = 0 ∨ E.condMeanBelow t < b)}.Nonempty :=
      ⟨0, ⟨le_rfl, hw0⟩, Or.inl rfl⟩
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup hne htz
    rcases hu.2 with h | h
    · linarith
    · exact (condMean_monotone E htu.le).trans_lt h
  have habove : ∀ t, z < t → t ≤ w → b < E.condMeanBelow t := fun t hzt htw => by
    obtain ⟨u, hu1, hu2⟩ := exists_between hzt
    have huI : u ∈ Set.Icc 0 w := ⟨hzI.1.trans hu1.le, hu2.le.trans htw⟩
    refine lt_of_le_of_lt ?_ (hs huI ⟨huI.1.trans hu2.le, htw⟩ hu2)
    by_contra! hn
    exact absurd (le_csSup hbdd ⟨huI, Or.inr hn⟩) (not_le.2 hu1)
  have h1 : ∫ t, pairWin 0 b (E.condMeanBelow t) * (t - b) ∂E.law =
      ∫ t, (Set.Iio z).indicator (fun t => t - b) t ∂E.law := by
    refine integral_congr_ae ?_
    filter_upwards [ae_Ioo_of_width hw, ae_ne_point E z] with t ht htz
    rcases lt_or_gt_of_ne htz with h2 | h2
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio z from h2),
        pairWin_of_gt hb (hbelow t ht.1 h2), one_mul]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iio z from not_lt.2 h2.le),
        pairWin_of_lt (habove t h2 ht.2.le), zero_mul]
  rw [h1, integral_win_below E hzI.1]
  refine mul_nonpos_of_nonneg_of_nonpos (E.F_nonneg z) (sub_nonpos.2 ?_)
  rcases hzI.1.eq_or_lt with h2 | h2
  · rw [← h2, condMean_of_nonpos E le_rfl]; exact hb
  · refine le_of_tendsto ((condMean_continuous E).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio z))) ?_
    filter_upwards [Ioo_mem_nhdsLT h2] with t ht using (hbelow t ht.1 ht.2).le

/-- At the equilibrium bid the expected profit from winning and reselling is zero. -/
theorem symmetric_win_self (hw : E.ω = (w : EReal)) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    ∫ t, pairWin 0 (E.condMeanBelow x) (E.condMeanBelow t) * (t - E.condMeanBelow x) ∂E.law =
      0 := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  have h1 : ∫ t, pairWin 0 (E.condMeanBelow x) (E.condMeanBelow t) *
      (t - E.condMeanBelow x) ∂E.law =
      ∫ t, (Set.Iio x).indicator (fun t => t - E.condMeanBelow x) t ∂E.law := by
    refine integral_congr_ae ?_
    filter_upwards [ae_Ioo_of_width hw, ae_ne_point E x] with t ht htx
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    rcases lt_or_gt_of_ne htx with h2 | h2
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio x from h2),
        pairWin_of_gt (condMean_nonneg E x) (hs htI hx h2), one_mul]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iio x from not_lt.2 h2.le),
        pairWin_of_lt (hs hx htI h2), zero_mul]
  rw [h1, integral_win_below E hx.1, sub_self, mul_zero]

/-- At most one of the bidders wins. -/
theorem pairWin_add_le (b : ℝ) {c : ℝ} (hc : 0 ≤ c) : pairWin 0 b c + pairWin 0 c b ≤ 1 := by
  rcases lt_or_ge b 0 with h | h
  · rw [pairWin_of_lt_reserve h, zero_add]; exact pairWin_le_one _ _ _
  · exact (pairWin_add h hc).le

/-- **Comparing payoffs in the symmetric case.** A bidder with value `x` gets at most what he would
get by buying the object at the rival's value `t` if `x > t`, plus the profit `t - b` from winning
the object and reselling it at the price `t`; and his equilibrium payoff attains this bound. -/
theorem symmetric_optimal (hw : E.ω = (w : EReal)) (hw0 : 0 ≤ w) {x : ℝ} (hx : x ∈ Set.Icc 0 w)
    {b : ℝ} {g h : ℝ → ℝ} (hg : Integrable g E.law)
    (hgle : ∀ᵐ t ∂E.law, g t ≤ max (x - t) 0 + pairWin 0 b (E.condMeanBelow t) * (t - b))
    (hh : ∀ᵐ t ∂E.law, h t = max (x - t) 0 +
      pairWin 0 (E.condMeanBelow x) (E.condMeanBelow t) * (t - E.condMeanBelow x)) :
    ∫ t, g t ∂E.law ≤ ∫ t, h t ∂E.law := by
  have := E.isProbabilityMeasure_law
  have hid : Integrable (fun t : ℝ => t) E.law :=
    E.integrable_id_of_finite (by rw [hw]; exact EReal.coe_lt_top w)
  have hm : Measurable E.condMeanBelow := (condMean_continuous E).measurable
  have h1 : Integrable (fun t => max (x - t) 0) E.law :=
    ((integrable_const x).sub hid).sup (integrable_const 0)
  have h2 : ∀ b, Integrable (fun t => pairWin 0 b (E.condMeanBelow t) * (t - b)) E.law :=
    fun b => (hid.sub (integrable_const b)).bdd_mul
      ((measurable_pairWin 0).comp (measurable_const.prodMk hm)).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pairWin_nonneg _ _ _)]
        exact pairWin_le_one _ _ _)
  rw [integral_congr_ae hh, integral_add h1 (h2 _), symmetric_win_self hw hx]
  refine (integral_mono_ae hg (h1.add (h2 b)) hgle).trans ?_
  have e1 := integral_add h1 (h2 b)
  simp only [Pi.add_apply]
  rw [e1]
  refine add_le_add_right ?_ _
  rcases lt_or_ge b 0 with hb | hb
  · simp [pairWin_of_lt_reserve hb]
  · exact symmetric_win_nonpos hw hw0 hb

theorem symmetric_width_pos (hw : E.ω = (w : EReal)) : 0 < w := by
  have := E.ω_pos; rw [hw] at this; exact_mod_cast this

/-- **The symmetric equilibrium with resale, offers by the winner.** -/
theorem sellerRevealing_isEq (hw : E.ω = (w : EReal)) :
    (sellerRevealing (symmetricBids E) w).IsAdmissible w ∧
      IsSellerOfferEq (fun _ => E) w (sellerRevealing (symmetricBids E) w) := by
  have hw0 := (symmetric_width_pos hw).le
  have hadm := sellerRevealing_admissible (β := symmetricBids E) hw0
    (fun _ => (condMean_continuous E).measurable) fun _ x _ => condMean_nonneg E x
  refine ⟨hadm, sellerRevealing_rational _ _, fun i j hij x hx b q hq hqw => ?_⟩
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  refine symmetric_optimal hw hw0 hx (b := b) (sellerIntegrand_integrable hadm E i j hx b hq hqw)
    ?_ ?_
  · filter_upwards [ae_Ioo_of_width hw] with t ht
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    have h1 := pairWin_add_le b (condMean_nonneg E t)
    have h2 := pairWin_nonneg 0 b (E.condMeanBelow t)
    have h3 := pairWin_nonneg 0 (E.condMeanBelow t) b
    have h4 := le_max_left (x - t) 0
    have h5 := le_max_right (x - t) 0
    simp only [sellerIntegrand, sellerRevealing, symmetricBids, clampValue_eq htI]
    set p := max t (poolBot E.condMeanBelow w b) with hp
    have h6 : t ≤ p := le_max_left _ _
    have h7 : (if p ≤ x then (1 : ℝ) else 0) * (x - p) ≤ max (x - t) 0 := by
      split_ifs <;> linarith
    have h8 : (if q (E.condMeanBelow t) ≤ t then (1 : ℝ) else 0) * q (E.condMeanBelow t) +
        (1 - if q (E.condMeanBelow t) ≤ t then (1 : ℝ) else 0) * x - b ≤
          max (x - t) 0 + (t - b) := by
      split_ifs <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left h7 h3, mul_le_mul_of_nonneg_left h8 h2,
      mul_le_mul_of_nonneg_right h1 h5]
  · filter_upwards [ae_Ioo_of_width hw, ae_ne_point E x] with t ht htx
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    simp only [sellerIntegrand, sellerRevealing, symmetricBids, clampValue_eq htI,
      clampValue_eq hx, poolBot_eq hs htI, poolBot_eq hs hx]
    rcases lt_or_gt_of_ne htx with h2 | h2
    · rw [pairWin_of_gt (condMean_nonneg E x) (hs htI hx h2), pairWin_of_lt (hs htI hx h2),
        max_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_left (sub_pos.2 h2).le]
      ring
    · rw [pairWin_of_gt (condMean_nonneg E t) (hs hx htI h2), pairWin_of_lt (hs hx htI h2),
        max_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_right (sub_neg.2 h2).le]
      ring

/-- **The symmetric equilibrium with resale, offers by the loser.** -/
theorem buyerRevealing_isEq (hw : E.ω = (w : EReal)) :
    (buyerRevealing (symmetricBids E) w).IsAdmissible w ∧
      IsBuyerOfferEq (fun _ => E) w (buyerRevealing (symmetricBids E) w) := by
  have hw0 := (symmetric_width_pos hw).le
  have hadm := buyerRevealing_admissible (β := symmetricBids E) hw0
    (fun _ => (condMean_continuous E).measurable) fun _ x _ => condMean_nonneg E x
  refine ⟨hadm, buyerRevealing_rational _ _, fun i j hij x hx b q hq hqw => ?_⟩
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  refine symmetric_optimal hw hw0 hx (b := b) (buyerIntegrand_integrable hadm E i j hx b hq hqw)
    ?_ ?_
  · filter_upwards [ae_Ioo_of_width hw] with t ht
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    have h1 := pairWin_add_le b (condMean_nonneg E t)
    have h2 := pairWin_nonneg 0 b (E.condMeanBelow t)
    have h3 := pairWin_nonneg 0 (E.condMeanBelow t) b
    have h4 := le_max_left (x - t) 0
    have h5 := le_max_right (x - t) 0
    simp only [buyerIntegrand, buyerRevealing, symmetricBids, clampValue_eq htI]
    set p := min t (poolBot E.condMeanBelow w b) with hp
    have h6 : p ≤ t := min_le_left _ _
    have h7 : (if t ≤ q (E.condMeanBelow t) then (1 : ℝ) else 0) * (x - q (E.condMeanBelow t)) ≤
        max (x - t) 0 := by
      split_ifs <;> linarith
    have h8 : (if x ≤ p then (1 : ℝ) else 0) * p + (1 - if x ≤ p then (1 : ℝ) else 0) * x - b ≤
        max (x - t) 0 + (t - b) := by
      split_ifs <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left h7 h3, mul_le_mul_of_nonneg_left h8 h2,
      mul_le_mul_of_nonneg_right h1 h5]
  · filter_upwards [ae_Ioo_of_width hw, ae_ne_point E x] with t ht htx
    have htI : t ∈ Set.Icc 0 w := ⟨ht.1.le, ht.2.le⟩
    simp only [buyerIntegrand, buyerRevealing, symmetricBids, clampValue_eq htI,
      clampValue_eq hx, poolBot_eq hs htI, poolBot_eq hs hx]
    rcases lt_or_gt_of_ne htx with h2 | h2
    · rw [pairWin_of_gt (condMean_nonneg E x) (hs htI hx h2), pairWin_of_lt (hs htI hx h2),
        min_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_left (sub_pos.2 h2).le]
      ring
    · rw [pairWin_of_gt (condMean_nonneg E t) (hs hx htI h2), pairWin_of_lt (hs hx htI h2),
        min_eq_left h2.le, ite_eq_right (not_le.2 h2), max_eq_right (sub_neg.2 h2).le]
      ring

theorem ae_pi_mem (hw : E.ω = (w : EReal)) :
    ∀ᵐ x ∂(@Measure.pi (Fin 2) (fun _ => ℝ) _ _ fun _ => E.law), ∀ i, x i ∈ Set.Icc 0 w := by
  have hlaw := E.isProbabilityMeasure_law
  refine ae_all_iff.2 fun i => ?_
  have h1 := (measurePreserving_eval (fun _ : Fin 2 => E.law) i).quasiMeasurePreserving.ae
    (ae_Ioo_of_width hw)
  filter_upwards [h1] with x hx using ⟨hx.1.le, hx.2.le⟩

/-- The symmetric equilibrium with offers by the winner is efficient. -/
theorem sellerRevealing_efficient (hw : E.ω = (w : EReal)) :
    IsResaleEfficient (fun _ => E) (sellerRevealing (symmetricBids E) w)
      (sellerOwner (sellerRevealing (symmetricBids E) w)) := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  filter_upwards [ae_pi_mem hw] with x hx
  refine ⟨⟨0, condMean_nonneg E _⟩, fun i j _ hpos => ?_⟩
  by_contra! hn
  simp only [sellerOwner, sellerRevealing, symmetricBids, clampValue_eq (hx i),
    clampValue_eq (hx j), poolBot_eq hs (hx i), poolBot_eq hs (hx j)] at hpos
  rw [pairWin_of_lt (hs (hx i) (hx j) hn), max_eq_left hn.le, ite_eq_right (not_le.2 hn)] at hpos
  simp at hpos

/-- The symmetric equilibrium with offers by the loser is efficient. -/
theorem buyerRevealing_efficient (hw : E.ω = (w : EReal)) :
    IsResaleEfficient (fun _ => E) (buyerRevealing (symmetricBids E) w)
      (buyerOwner (buyerRevealing (symmetricBids E) w)) := by
  have hs : StrictMonoOn E.condMeanBelow (Set.Icc 0 w) := symmetricBids_strictMonoOn hw 0
  filter_upwards [ae_pi_mem hw] with x hx
  refine ⟨⟨0, condMean_nonneg E _⟩, fun i j _ hpos => ?_⟩
  by_contra! hn
  simp only [buyerOwner, buyerRevealing, symmetricBids, clampValue_eq (hx i),
    clampValue_eq (hx j), poolBot_eq hs (hx i), poolBot_eq hs (hx j)] at hpos
  rw [pairWin_of_lt (hs (hx i) (hx j) hn), min_eq_left hn.le, ite_eq_right (not_le.2 hn)] at hpos
  simp at hpos

end Krishna.Extensions
