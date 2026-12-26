/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.ZeroPriceExample
import KrishnaMultiunitPrivate.EfficientStrategies
import KrishnaMultiunitRevenue.PayoffEquivalence

/-!
# Zero and positive revenues in Example 13.1

Krishna, *Auction Theory*, p. 203: "in Example 13.1, the revenue from a uniform-price auction was
zero, whereas the revenue from the discriminatory or Vickrey auctions was positive".

* `integrable_formatPay`: payments are integrable if bids are bounded.
* `discriminatory_revenue_ne_zero`, `discriminatory_revenue_pos`: for any numbers of bidders and
  units, no equilibrium of a discriminatory auction has zero revenue. No equilibrium is known in
  closed form for Example 13.1, so the statement is about all of them.
* `vickrey_revenue_pos`: positive bids give a positive revenue in the Vickrey auction.
* `claim_14_example_13_1`: the statement quoted above.
-/

namespace Krishna.MultiunitRevenue

open MeasureTheory Krishna.Foundations Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {K : ℕ} {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {β : ∀ i, X i → BidVec K}

/-- The payments are measurable functions of the signals. -/
theorem measurable_formatPay {A : MultiunitFormat ι K} (hA : A.IsMeasurable)
    (hβ : ∀ i, Measurable (β i)) (i : ι) :
    Measurable fun x : ∀ j, X j => (ofFormat A).pay (playAt β x) i := by
  have hg : Measurable fun (x : ∀ j, X j) (j : ι) => (playAt β x j).1 :=
    measurable_pi_iff.2 fun j =>
      measurable_subtype_coe.comp ((hβ j).comp (measurable_pi_apply j))
  exact measurable_tieAverage hg fun S => (hA i _).comp hg

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- If the bids are bounded, the payments in the three auctions are integrable. -/
theorem integrable_formatPay (hβ : ∀ i, Measurable (β i)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i t k, (β i t).1 k ≤ C) (i : ι) :
    Integrable (fun x => (ofFormat (discriminatory ι K)).pay (playAt β x) i) (Measure.pi μ) ∧
      Integrable (fun x => (ofFormat (uniformPrice ι K)).pay (playAt β x) i) (Measure.pi μ) ∧
        Integrable (fun x => (ofFormat (vickrey ι K)).pay (playAt β x) i) (Measure.pi μ) := by
  have h := fun x : ∀ j, X j => fun S : Finset (ι × Fin K) =>
    pay_bounds (b := playAt β x) hC0 (fun j k => hC j (x j) k) i (units_le S i)
  refine ⟨?_, ?_, ?_⟩
  · exact Integrable.of_bound (measurable_formatPay discriminatory_isMeasurable hβ
      i).aestronglyMeasurable (K * C) (Filter.Eventually.of_forall fun x =>
        abs_tieAverage_le fun S _ => (h x S).1)
  · exact Integrable.of_bound (measurable_formatPay uniformPrice_isMeasurable hβ
      i).aestronglyMeasurable (K * C) (Filter.Eventually.of_forall fun x =>
        abs_tieAverage_le fun S _ => (h x S).2.1)
  · exact Integrable.of_bound (measurable_formatPay vickrey_isMeasurable hβ
      i).aestronglyMeasurable (K * C) (Filter.Eventually.of_forall fun x =>
        abs_tieAverage_le fun S _ => (h x S).2.2)

omit [Nontrivial ι] [∀ i, IsProbabilityMeasure (μ i)] in
/-- A nonnegative revenue that is not almost surely zero has a positive mean. -/
theorem expRevenue_pos {A : AuctionForm ι K fun _ => BidVec K}
    (hi : ∀ i, Integrable (fun x => A.pay (playAt β x) i) (Measure.pi μ))
    (h0 : ∀ x, 0 ≤ ∑ i, A.pay (playAt β x) i)
    (h1 : ¬ ∀ᵐ x ∂(Measure.pi μ), ∑ i, A.pay (playAt β x) i = 0) : 0 < expRevenue A μ β := by
  refine lt_of_le_of_ne (integral_nonneg h0) fun h => h1 ?_
  exact (integral_eq_zero_iff_of_nonneg h0 (integrable_finsetSum _ fun i _ => hi i)).1 h.symm

omit [Nontrivial ι] in
theorem single_le_totalValue {y : Fin K → ℝ} (h0 : ∀ k, 0 ≤ y k) {n : ℕ} {k : Fin K}
    (hk : (k : ℕ) < n) : y k ≤ totalValue y n := by
  have h := Finset.single_le_sum (f := fun k : Fin K => if (k : ℕ) < n then y k else 0)
    (fun k _ => by split_ifs; exacts [h0 k, le_rfl]) (Finset.mem_univ k)
  simp only [hk, ↓reduceIte] at h
  exact h

/-! ### The discriminatory auction -/

/-- If nobody pays anything in the discriminatory auction, all bids are zero. -/
theorem discriminatory_bids_zero (b : ι → BidVec K)
    (h : ∑ i, (ofFormat (discriminatory ι K)).pay b i = 0) (j : ι) (k : Fin K) :
    (b j).1 k = 0 := by
  have hn : ∀ i, ∀ S : Finset (ι × Fin K), 0 ≤ totalValue (b i).1 (units S i) := fun i S =>
    totalValue_nonneg (b i).2.2 _
  have h1 : ∀ i, (ofFormat (discriminatory ι K)).pay b i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_tieAverage fun S _ => hn i S).1 h i
      (Finset.mem_univ i)
  have h2 : ∀ S, IsWinning (fun j => (b j).1) S → ∀ i, totalValue (b i).1 (units S i) = 0 :=
    fun S hS i => by
      by_contra hne
      refine (h1 i).not_gt ?_
      have h3 := tieAverage_lt (b := fun j => (b j).1) (f := fun _ => 0)
        (g := fun S => totalValue (b i).1 (units S i)) (fun S _ => hn i S)
          ⟨S, hS, lt_of_le_of_ne (hn i S) (Ne.symm hne)⟩
      rwa [tieAverage_const] at h3
  obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
  have hK := Fin.pos k
  have h3 : ∀ s ∈ S, (b s.1).1 s.2 ≤ 0 := fun s hs => by
    have hu : 0 < units S s.1 := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩
    refine ((b s.1).2.1 (Fin.le_def.2 (Nat.zero_le _) : (⟨0, hK⟩ : Fin K) ≤ s.2)).trans ?_
    exact (single_le_totalValue (b s.1).2.2 hu).trans_eq (h2 S hS s.1)
  refine le_antisymm ?_ ((b j).2.2 k)
  by_cases hjk : (j, k) ∈ S
  · exact h3 _ hjk
  · obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by rw [hS.card]; exact hK)
    exact (hS.le s hs (j, k) hjk).trans (h3 s hs)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- If all rivals bid `0`, the competing bids are `0`. -/
theorem competing_eq_zero {b : ι → Fin K → ℝ} {i : ι} (h : ∀ j, j ≠ i → ∀ k, b j k = 0)
    (k : Fin K) : competing b i k = 0 := by
  obtain ⟨c, hc⟩ := exists_orderStat_eq (k := k + 1) (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
    fun c : {j // j ≠ i} × Fin K => b c.1 c.2
  exact hc.trans (h c.1.1 c.1.2 c.2)

/-- **p. 203** (Krishna), for any numbers of bidders and units: if almost all types of some bidder
have a positive value for the units, there is no equilibrium of the discriminatory auction in which
the revenue is almost surely zero. All bids would be zero, and then a small positive bid for all
units would be profitable. -/
theorem discriminatory_revenue_ne_zero [∀ i, MeasurableSingletonClass (X i)]
    {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    (heq : ((ofFormat (discriminatory ι K)).game (SignalStructure.indep μ) val).IsBNE β) {i : ι}
    (hpos : ∀ᵐ t ∂(μ i), 0 < totalValue (val i t).1 K) :
    ¬ ∀ᵐ x ∂(Measure.pi μ), ∑ i, (ofFormat (discriminatory ι K)).pay (playAt β x) i = 0 := by
  intro h
  have hz : ∀ᵐ x ∂(Measure.pi μ), ∀ j k, (β j (x j)).1 k = 0 := h.mono fun x hx =>
    discriminatory_bids_zero (playAt β x) hx
  obtain ⟨x₀, hx₀, hv⟩ :=
    (hz.and ((measurePreserving_eval μ i).quasiMeasurePreserving.ae hpos)).exists
  set t := x₀ i with ht
  set V := totalValue (val i t).1 K with hV
  have hv0 : 0 < V := hv
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0
      exact absurd hv0 (by rw [hV, totalValue_zero]; exact lt_irrefl _)
    · exact h0
  rw [ofFormat_game] at heq
  have hint := fun a => interim_eq_integral discriminatory_isMeasurable μ hval hβ i t a
  -- the payoff when all bids are zero
  set v := (discriminatory ι K).payoff (fun _ _ => 0) i (totalValue (val i t).1) with hvdef
  have hown : ((discriminatory ι K).privateGame (SignalStructure.indep μ) val).interim β i t
      (β i t) = v := by
    rw [hint]
    have h1 : ∀ᵐ x ∂(Measure.pi μ), (discriminatory ι K).payoff (bidsWith (playAt β x) i (β i t)) i
        (totalValue (val i t).1) = v := by
      filter_upwards [hz] with x hx
      have h2 : bidsWith (playAt β x) i (β i t) = fun _ _ => 0 := by
        funext j k
        by_cases hj : j = i
        · subst hj
          rw [bidsWith_self]
          exact hx₀ j k
        · rw [bidsWith_of_ne _ hj]
          exact hx j k
      rw [h2]
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hlt : v < V := by
    have h0 : ∀ n, totalValue (fun _ : Fin K => (0 : ℝ)) n = 0 := fun n => by simp [totalValue]
    rw [hvdef, MultiunitFormat.payoff, ← tieAverage_const (fun _ : ι => fun _ : Fin K => (0 : ℝ)) V]
    refine tieAverage_lt (fun S _ => ?_) ?_
    · change _ - totalValue (fun _ : Fin K => (0 : ℝ)) _ ≤ V
      rw [h0, sub_zero]
      exact Finset.sum_le_sum fun k _ => by
        have := (val i t).2.2 k
        have h3 := k.2
        split_ifs <;> first | exact le_rfl | exact this
    · obtain ⟨S, hS, hu⟩ := exists_isWinning_le (b := fun _ : ι => fun _ : Fin K => (0 : ℝ))
        (fun _ _ _ _ => le_rfl) (i := i) (k := ⟨0, hK⟩)
          (competing_eq_zero (fun _ _ _ => rfl) _).ge
      refine ⟨S, hS, ?_⟩
      have hu0 : units S i = 0 := Nat.le_zero.1 hu
      change _ - totalValue (fun _ : Fin K => (0 : ℝ)) _ < V
      rw [h0, hu0, totalValue_zero, sub_zero]
      exact hv0
  -- a small bid for all units
  have hdev : ∀ ε : ℝ, 0 < ε → V - K * ε ≤ v := fun ε hε => by
    set a : BidVec K := ⟨fun _ => ε, fun _ _ _ => le_rfl, fun _ => hε.le⟩ with ha
    refine le_of_eq_of_le ?_ ((heq i t a).trans_eq hown)
    rw [hint]
    have h1 : ∀ᵐ x ∂(Measure.pi μ), (discriminatory ι K).payoff (bidsWith (playAt β x) i a) i
        (totalValue (val i t).1) = V - K * ε := by
      filter_upwards [hz] with x hx
      have hc : ∀ k, competing (bidsWith (playAt β x) i a) i k = 0 := competing_eq_zero
        fun j hj k => by rw [bidsWith_of_ne _ hj]; exact hx j k
      rw [MultiunitFormat.payoff_eq_of_units (n := K) _ (fun S hS => ?_)]
      · change V - totalValue (bidsWith (playAt β x) i a i) K = _
        rw [bidsWith_self, totalValue_eq_sum_fin _ le_rfl]
        simp [ha]
      · by_contra hne
        have hu := lt_of_le_of_ne (units_le S i) hne
        have h2 := hS.le_competing (bidsWith_antitone (playAt β x) i a) (k := ⟨units S i, hu⟩)
          le_rfl
        rw [hc, bidsWith_self] at h2
        exact absurd h2 (not_le.2 hε)
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := hdev ((V - v) / (2 * K)) (div_pos (sub_pos.2 hlt) (by linarith))
  have h2 : (K : ℝ) * ((V - v) / (2 * K)) = (V - v) / 2 := by field_simp
  rw [h2] at h1
  linarith

/-- **p. 203** (Krishna): the expected revenue in an equilibrium of the discriminatory auction with
bounded bids is positive. -/
theorem discriminatory_revenue_pos [∀ i, MeasurableSingletonClass (X i)]
    {val : ∀ i, X i → BidVec K} (hval : ∀ i, Measurable (val i)) (hβ : ∀ i, Measurable (β i))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i t k, (β i t).1 k ≤ C)
    (heq : ((ofFormat (discriminatory ι K)).game (SignalStructure.indep μ) val).IsBNE β) {i : ι}
    (hpos : ∀ᵐ t ∂(μ i), 0 < totalValue (val i t).1 K) :
    0 < expRevenue (ofFormat (discriminatory ι K)) μ β :=
  expRevenue_pos (fun i => (integrable_formatPay hβ hC0 hC i).1)
    (fun x => Finset.sum_nonneg fun i _ => le_tieAverage fun _ _ =>
      totalValue_nonneg (playAt β x i).2.2 _)
    (discriminatory_revenue_ne_zero hval hβ heq hpos)

/-! ### The Vickrey auction -/

/-- If all bids are positive, the revenue in the Vickrey auction is positive. -/
theorem vickrey_revenue_pos (hK : 0 < K) (b : ι → BidVec K) (h : ∀ j k, 0 < (b j).1 k) :
    0 < ∑ i, (ofFormat (vickrey ι K)).pay b i := by
  have hc : ∀ i k, 0 < competing (fun j => (b j).1) i k := fun i k => by
    obtain ⟨c, hc⟩ := exists_orderStat_eq (k := k + 1) (by omega)
      ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids i))
      fun c : {j // j ≠ i} × Fin K => (b c.1).1 c.2
    exact (h c.1.1 c.2).trans_eq hc.symm
  change 0 < ∑ i, tieAverage (fun j => (b j).1) fun S =>
    totalValue (fun k => competing (fun j => (b j).1) i (Fin.rev k)) (units S i)
  rw [← tieAverage_sum]
  refine (tieAverage_const (fun j => (b j).1) 0).symm.trans_lt ?_
  have hpos : ∀ S, IsWinning (fun j => (b j).1) S → 0 < ∑ i,
      totalValue (fun k => competing (fun j => (b j).1) i (Fin.rev k)) (units S i) := fun S hS => by
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by rw [hS.card]; exact hK)
    have hu : 0 < units S s.1 := Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩
    refine Finset.sum_pos' (fun i _ => totalValue_nonneg (fun k => (hc i _).le) _)
      ⟨s.1, Finset.mem_univ _, ?_⟩
    exact (hc s.1 (Fin.rev ⟨0, hK⟩)).trans_le (single_le_totalValue
      (y := fun k => competing (fun j => (b j).1) s.1 (Fin.rev k)) (fun k => (hc _ _).le)
        (k := ⟨0, hK⟩) hu)
  obtain ⟨S, hS⟩ := exists_isWinning fun j => (b j).1
  exact tieAverage_lt (fun S hS => (hpos S hS).le) ⟨S, hS, hpos S hS⟩

/-! ### Example 13.1 -/

/-- **p. 203** (Krishna): "in Example 13.1, the revenue from a uniform-price auction was zero,
whereas the revenue from the discriminatory or Vickrey auctions was positive". The strategies
`(x_1, 0)` are the equilibrium of `example_13_1`, and truthful bidding is the equilibrium of the
Vickrey auction. For the discriminatory auction the statement holds for every equilibrium with
bounded bids. -/
theorem claim_14_example_13_1 :
    expRevenue (ofFormat (uniformPrice (Fin 2) 2)) (fun _ => uniformValues 2)
        (fun _ => zeroSecond) = 0 ∧
      0 < expRevenue (ofFormat (vickrey (Fin 2) 2)) (fun _ => uniformValues 2)
        (fun _ => valueBid) ∧
      ∀ β : Fin 2 → valueSet 1 2 → BidVec 2, (∀ i, Measurable (β i)) →
        (∃ C, ∀ i t k, (β i t).1 k ≤ C) →
        ((ofFormat (discriminatory (Fin 2) 2)).game (symmetricSignals (Fin 2) (uniformValues 2)
          (uniformValues_isValueLaw 2).2) fun _ => valueBid).IsBNE β →
        0 < expRevenue (ofFormat (discriminatory (Fin 2) 2)) (fun _ => uniformValues 2) β := by
  have := (uniformValues_isValueLaw 2).2
  have hpos : ∀ᵐ t : valueSet 1 2 ∂(uniformValues 2), ∀ k, 0 < t.1 k :=
    (ae_of_ae_map measurable_subtype_coe.aemeasurable
      (uniformValues_isValueLaw 2).1.ae_mem_Ioo).mono fun _ h k => (h.2 k).1
  refine ⟨?_, ?_, fun β hβ hC heq => ?_⟩
  · refine integral_eq_zero_of_ae (example_13_1_ae.mono fun x hx => ?_)
    exact (example_13_1_outcome hx).2.2
  · have hv := fun _ : Fin 2 => measurable_valueBid (ω := 1) (K := 2)
    have hx : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => uniformValues 2), ∀ i k, 0 < (x i).1 k :=
      ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin 2 => uniformValues 2)
        i).quasiMeasurePreserving.ae hpos
    refine expRevenue_pos (fun i => (integrable_formatPay hv zero_le_one
      (fun _ t k => (t.2.2 k).2) i).2.2) (fun x => Finset.sum_nonneg fun i _ =>
        le_tieAverage fun S _ => totalValue_nonneg (fun k => competing_nonneg
          (fun j => (playAt (fun _ => valueBid) x j).2.2) _ _) _) fun h => ?_
    obtain ⟨x, h1, h2⟩ := (h.and hx).exists
    exact (vickrey_revenue_pos two_pos (playAt (fun _ : Fin 2 => valueBid) x) h2).ne' h1
  · obtain ⟨C, hC⟩ := hC
    refine discriminatory_revenue_pos (fun _ => measurable_valueBid) hβ (abs_nonneg C)
      (fun i t k => (hC i t k).trans (le_abs_self C)) heq (i := 0) (hpos.mono fun t ht => ?_)
    exact (ht 0).trans_le (single_le_totalValue (fun k => (ht k).le) (k := 0) two_pos)

end Krishna.MultiunitRevenue
