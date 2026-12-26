/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.VickreyAuction

/-!
# Comparing bid vectors in the uniform-price auction

Tools for Krishna, *Auction Theory*, §13.4 (pp. 190-196).

* `lt_clearingPrice_iff`, `le_clearingPrice_iff`: the clearing price in terms of the number of bids
  above a given level. `IsWinning.clearingPrice_le`, `IsWinning.le_clearingPrice`: the bids for the
  units won and lost.
* `uniformPrice_payoff_eq`: the payoff as a sum of `x_k - p` over the units won.
* `uniformPrice_payoff_congr`: bids that lie on the same side of the clearing price give the same
  payoff.
* `uniformPrice_payoff_le_of_units`: comparison of two profiles unit by unit.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} [Fintype ι] {K : ℕ}

/-! ### The clearing price -/

/-- The number of bids that are at least `q`. -/
noncomputable def bidsAtLeast (b : ι → Fin K → ℝ) (q : ℝ) : ℕ :=
  (Finset.univ.filter fun c : ι × Fin K => q ≤ b c.1 c.2).card

/-- The number of bids above `q`. -/
noncomputable def bidsAbove (b : ι → Fin K → ℝ) (q : ℝ) : ℕ :=
  (Finset.univ.filter fun c : ι × Fin K => q < b c.1 c.2).card

theorem lt_clearingPrice_iff [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) (q : ℝ) :
    q < clearingPrice b ↔ K + 1 ≤ bidsAbove b q :=
  lt_orderStat_iff (by omega) (succ_le_card_bids hK) _ q

theorem le_clearingPrice_iff [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) (q : ℝ) :
    q ≤ clearingPrice b ↔ K + 1 ≤ bidsAtLeast b q :=
  le_orderStat_iff (by omega) (succ_le_card_bids hK) _ q

/-- The clearing price increases with the bids. -/
theorem clearingPrice_mono [Nontrivial ι] (hK : 0 < K) {b b' : ι → Fin K → ℝ}
    (h : ∀ j k, b j k ≤ b' j k) : clearingPrice b ≤ clearingPrice b' := by
  have h1 := (le_clearingPrice_iff hK b _).1 le_rfl
  refine (le_clearingPrice_iff hK b' _).2 (h1.trans (Finset.card_le_card fun c hc => ?_))
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.trans (h _ _)⟩

/-- The clearing price is one of the bids. -/
theorem exists_eq_clearingPrice [Nontrivial ι] (hK : 0 < K) (b : ι → Fin K → ℝ) :
    ∃ j k, b j k = clearingPrice b := by
  obtain ⟨c, hc⟩ := exists_orderStat_eq (k := K + 1) (by omega) (succ_le_card_bids hK)
    fun c : ι × Fin K => b c.1 c.2
  exact ⟨c.1, c.2, hc.symm⟩

theorem clearingPrice_nonneg [Nontrivial ι] (hK : 0 < K) {b : ι → Fin K → ℝ}
    (h : ∀ j k, 0 ≤ b j k) : 0 ≤ clearingPrice b := by
  obtain ⟨j, k, hjk⟩ := exists_eq_clearingPrice hK b
  exact (h j k).trans_eq hjk

variable [DecidableEq ι] [Nontrivial ι]

/-- A bid for a unit won is at least the clearing price. -/
theorem IsWinning.clearingPrice_le {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : (k : ℕ) < units S i) :
    clearingPrice b ≤ b i k := by
  obtain ⟨l, hl, hlS⟩ := exists_won_ge h
  exact ((hS.clearingPrice_spec (Fin.pos k)).2.1 _ hlS).trans (hb i hl)

/-- A bid for a unit that is not won is at most the clearing price. -/
theorem IsWinning.le_clearingPrice {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {i : ι} {k : Fin K} (h : units S i ≤ k) :
    b i k ≤ clearingPrice b := by
  obtain ⟨l, hl, hlS⟩ := exists_lost_le h
  exact (hb i hl).trans ((hS.clearingPrice_spec (Fin.pos k)).1 _ hlS)

/-! ### Payoffs -/

omit [Nontrivial ι] in
/-- The payoff of a bidder with the values `x` in a uniform-price auction: on each unit won he
gains his marginal value less the clearing price. -/
theorem uniformPrice_payoff_eq (b : ι → Fin K → ℝ) (i : ι) (x : Fin K → ℝ) :
    (uniformPrice ι K).payoff b i (totalValue x) =
      tieAverage b fun S => totalValue (fun k => x k - clearingPrice b) (units S i) :=
  tieAverage_congr fun S _ => by
    have h : ((units S i : ℕ) : ℝ) * clearingPrice b =
        totalValue (fun _ : Fin K => clearingPrice b) (units S i) := by
      rw [totalValue_eq_sum_fin _ (units_le S i)]
      simp
    change totalValue x (units S i) - (units S i : ℝ) * clearingPrice b = _
    rw [h, totalValue_sub_totalValue]

/-- Suppose that two bid profiles have the same bids above the clearing price of the first one, and
the same bids that are equal to it. Then they lead to the same price, the same winning bids and
the same payoffs. -/
theorem uniformPrice_payoff_congr {b b' : ι → Fin K → ℝ} {p : ℝ}
    (hp : clearingPrice b = p) (h1 : ∀ j k, p < b j k ↔ p < b' j k)
    (h2 : ∀ j k, p ≤ b j k ↔ p ≤ b' j k) (i : ι) (x : Fin K → ℝ) :
    clearingPrice b' = p ∧ (∀ S, IsWinning b S ↔ IsWinning b' S) ∧
      (uniformPrice ι K).payoff b' i (totalValue x) =
        (uniformPrice ι K).payoff b i (totalValue x) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : b = b' := funext fun j => funext fun k => k.elim0
    subst this
    exact ⟨hp, fun _ => Iff.rfl, rfl⟩
  have e1 : (Finset.univ.filter fun c : ι × Fin K => p < b' c.1 c.2) =
      Finset.univ.filter fun c : ι × Fin K => p < b c.1 c.2 :=
    Finset.filter_congr fun c _ => (h1 _ _).symm
  have e2 : (Finset.univ.filter fun c : ι × Fin K => p ≤ b' c.1 c.2) =
      Finset.univ.filter fun c : ι × Fin K => p ≤ b c.1 c.2 :=
    Finset.filter_congr fun c _ => (h2 _ _).symm
  have c1 : (Finset.univ.filter fun c : ι × Fin K => p < b c.1 c.2).card < K + 1 := by
    by_contra h
    exact absurd ((lt_clearingPrice_iff hK b p).2 (not_lt.1 h)) (not_lt.2 hp.le)
  have c2 : K + 1 ≤ (Finset.univ.filter fun c : ι × Fin K => p ≤ b c.1 c.2).card :=
    (le_clearingPrice_iff hK b p).1 hp.ge
  have hp' : clearingPrice b' = p :=
    orderStat_eq_of_card (by omega) (succ_le_card_bids hK) (by rwa [e2]) (by rwa [e1])
  have hw : ∀ S, IsWinning b S ↔ IsWinning b' S := fun S => by
    rw [isWinning_iff_of_threshold (q := p) (by omega) (by omega),
      isWinning_iff_of_threshold (q := p) (by rw [e1]; omega) (by rw [e2]; omega)]
    simp only [h1, h2]
  refine ⟨hp', hw, ?_⟩
  rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq, hp, hp']
  have hws : winningSets b' = winningSets b := by
    ext S
    rw [mem_winningSets, mem_winningSets, hw]
  rw [tieAverage, tieAverage, hws]

/-- Comparison unit by unit: if for all ways of breaking the ties at the profiles `b` and `b'`, the
gain on each unit is at `b` at most the one at `b'`, up to an error `e`, then this holds for the
payoffs. -/
theorem uniformPrice_payoff_le_of_units {b b' : ι → Fin K → ℝ} {i : ι} {x : Fin K → ℝ} {e : ℝ}
    (h : ∀ S S', IsWinning b S → IsWinning b' S' → ∀ k : Fin K,
      (if (k : ℕ) < units S i then x k - clearingPrice b else 0) ≤
        (if (k : ℕ) < units S' i then x k - clearingPrice b' else 0) + e) :
    (uniformPrice ι K).payoff b i (totalValue x) ≤
      (uniformPrice ι K).payoff b' i (totalValue x) + K * e := by
  rw [uniformPrice_payoff_eq, uniformPrice_payoff_eq]
  refine tieAverage_le fun S hS => ?_
  rw [← sub_le_iff_le_add]
  refine le_tieAverage fun S' hS' => ?_
  rw [sub_le_iff_le_add]
  calc totalValue (fun k => x k - clearingPrice b) (units S i)
      ≤ ∑ k : Fin K, ((if (k : ℕ) < units S' i then x k - clearingPrice b' else 0) + e) :=
        Finset.sum_le_sum fun k _ => h S S' hS hS' k
    _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [totalValue]

/-- A bidder who never bids above his values does not lose money, whatever the others do. -/
theorem uniformPrice_payoff_nonneg {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι}
    {x : Fin K → ℝ} (h : ∀ k, b i k ≤ x k) :
    0 ≤ (uniformPrice ι K).payoff b i (totalValue x) := by
  rw [uniformPrice_payoff_eq]
  refine le_tieAverage fun S hS => Finset.sum_nonneg fun k _ => ?_
  split_ifs with hk
  · exact sub_nonneg.2 ((hS.clearingPrice_le hb hk).trans (h k))
  · exact le_rfl

/-- If all bids of a bidder are below the clearing price, he gets nothing. -/
theorem uniformPrice_payoff_eq_zero {b : ι → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i : ι}
    (x : Fin K → ℝ) (h : ∀ k, b i k < clearingPrice b) :
    (uniformPrice ι K).payoff b i (totalValue x) = 0 := by
  rw [uniformPrice_payoff_eq]
  refine tieAverage_eq fun S hS => Finset.sum_eq_zero fun k _ => ?_
  exact ite_eq_right fun hk => absurd (hS.clearingPrice_le hb hk) (not_le.2 (h k))

end Krishna.MultiunitPrivate
