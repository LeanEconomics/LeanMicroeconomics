/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.OpenAuctions
import KrishnaMultiunitPrivate.SealedBidExample

/-!
# The course of the Ausubel auction in the example

Krishna, *Auction Theory*, pp. 180-182 and Figure 12.4.

The text reads off the units sold at the price `p` from the residual supply `s^{-i}(p)`. By (12.1)
and (12.2) a bidder whose bid is `p` still demands the unit at the price `p`, so that `s^{-i}` jumps
only just above `p`, and `s^{-1}(20) = 0`, not `1` as on p. 181
(`example_12_residualSupply_printed_false`). The numbers of the text are the values of the residual
supply just above the respective price, `supplyAbove` (`example_12_supplyAbove`,
`residualSupply_eventually`), and this is what is clinched in the auction (`clinched_const`).

`example_12_ausubel`: the prices `20`, `24`, `28`, `32` are reached one after the other, with the
sales that are described in the text, and the auction is over at `32`. `example_12_ausubel_payment`:
the bidders pay `72`, `32` and `60` as in the Vickrey auction.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

variable {ι : Type*} {K : ℕ} [Fintype ι] [DecidableEq ι]

/-- The residual supply facing bidder `i` just above the price `p`: `K` less the number of the other
bidders' bids that exceed `p`. -/
noncomputable def supplyAbove (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) : ℕ :=
  K - (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => p < b c.1 c.2).card

/-- `supplyAbove b i p` is the limit from the right of the residual supply (12.2) at `p`. -/
theorem residualSupply_eventually (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) :
    ∀ᶠ q in nhdsWithin p (Set.Ioi p), residualSupply b i q = supplyAbove b i p := by
  have h1 : ∀ᶠ q in nhdsWithin p (Set.Ioi p), ∀ c : {j // j ≠ i} × Fin K,
      p < b c.1 c.2 → q ≤ b c.1 c.2 := by
    rw [Filter.eventually_all]
    intro c
    by_cases hc : p < b c.1 c.2
    · filter_upwards [Ioo_mem_nhdsGT hc] with q hq _
      exact hq.2.le
    · exact Filter.Eventually.of_forall fun q h => absurd h hc
  filter_upwards [h1, self_mem_nhdsWithin] with q hq hpq
  rw [residualSupply, sum_demand_others, supplyAbove]
  congr 2
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => lt_of_lt_of_le hpq h, hq c⟩

theorem residualSupply_le_supplyAbove (b : ι → Fin K → ℝ) (i : ι) (p : ℝ) :
    residualSupply b i p ≤ supplyAbove b i p := by
  rw [residualSupply, sum_demand_others, supplyAbove]
  exact Nat.sub_le_sub_left (Finset.card_le_card fun c hc =>
    Finset.mem_filter.2 ⟨Finset.mem_univ c, (Finset.mem_filter.1 hc).2.le⟩) K

/-- Below the price `p` at most `s^{-i}(p)` units are clinched. -/
theorem supplyAbove_le_residualSupply (b : ι → Fin K → ℝ) (i : ι) {p q : ℝ} (h : q < p) :
    supplyAbove b i q ≤ residualSupply b i p := by
  rw [residualSupply, sum_demand_others, supplyAbove]
  exact Nat.sub_le_sub_left (Finset.card_le_card fun c hc =>
    Finset.mem_filter.2 ⟨Finset.mem_univ c, h.trans_le (Finset.mem_filter.1 hc).2⟩) K

/-- **pp. 181-182** (Krishna): if the bidders follow bid vectors, then after an event at the price
`p` every bidder has clinched as many units as the residual supply just above `p`. -/
theorem clinched_const (b : ι → BidVec K) (i : ι) {t : ℕ}
    (hne : (openClaims (ascendingPath (fun j => constStrategy (b j)) t)).Nonempty) :
    clinched (ascendingPath (fun j => constStrategy (b j)) (t + 1)) i =
      supplyAbove (fun j => (b j).1) i
        (ascendingPath (fun j => constStrategy (b j)) (t + 1)).price := by
  obtain ⟨-, h⟩ := clockPath_const_all (plan := ascendingPlan fun j => constStrategy (b j)) (p := 0)
    (y := fun c => (b c.1).1 c.2) (fun s c => rfl) (fun c => (b c.1).2.2 c.2) (t := t) hne
  rw [clinched, supplyAbove]
  congr 2
  ext c
  simp only [rivalWins, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h (c.1.1, c.2)

omit [DecidableEq ι] in
/-- If the bidders follow bid vectors, there is an event at every bid up to the final price, and it
is not later than the last event. -/
theorem exists_event [Nontrivial ι] (hK : 0 < K) (b : ι → BidVec K) (c : ι × Fin K)
    (hc : (b c.1).1 c.2 ≤ clearingPrice fun j => (b j).1) :
    ∃ t < ascendingEnd fun j => constStrategy (b j),
      (openClaims (ascendingPath (fun j => constStrategy (b j)) t)).Nonempty ∧
        (ascendingPath (fun j => constStrategy (b j)) (t + 1)).price = (b c.1).1 c.2 := by
  classical
  set σ : ι → ClockStrategy ι K := fun j => constStrategy (b j) with hσ
  have h0 := zero_lt_ascendingEnd hK σ
  have hend : ascendingEnd σ - 1 + 1 = ascendingEnd σ := by omega
  have h2 : K < (openClaims (ascendingPath σ (ascendingEnd σ - 1))).card :=
    lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart ι K 0) (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨-, h4⟩ := clockPath_const_all (plan := ascendingPlan σ) (p := 0)
    (y := fun c => (b c.1).1 c.2) (fun s c => rfl) (fun c => (b c.1).2.2 c.2)
    (t := ascendingEnd σ - 1) (Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le K) h2))
  rw [hend] at h4
  have h5 : c ∉ openClaims (ascendingPath σ (ascendingEnd σ)) := fun h =>
    absurd ((h4 c).1 h) (not_lt.2 (hc.trans (ascending_const hK b).2.ge))
  have hex : ∃ t, c ∉ openClaims (ascendingPath σ t) := ⟨_, h5⟩
  classical
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have h6 := Nat.find_spec hex
    rw [h] at h6
    exact h6 (by change c ∈ openClaims (clockStart ι K 0); simp [openClaims_start])
  have h7 : c ∈ openClaims (ascendingPath σ t) := by
    by_contra h
    exact Nat.find_min hex (by omega) h
  have h8 : c ∉ openClaims (ascendingPath σ (t + 1)) := ht ▸ Nat.find_spec hex
  refine ⟨t, ?_, ⟨c, h7⟩, ?_⟩
  · have := Nat.find_min' hex h5
    omega
  · exact ((clockPath_const (J := Set.univ) (s₀ := clockStart ι K 0) (plan := ascendingPlan σ)
      (y := fun c => (b c.1).1 c.2) (fun s c _ => rfl) (fun c _ => (b c.1).2.2 c.2)
      (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t).2.1 c trivial h7 h8).symm

/-! ### The example -/

/-- The bids of the example as elements of the set of bid vectors. -/
def exampleBidVec (i : Fin 3) : BidVec 6 :=
  ⟨exampleBids i, exampleBids_antitone i, exampleBids_nonneg i⟩

/-- **pp. 181-182** (Krishna): "`s^{-1}(20) = 1`", "`s^{-1}(24) = 2`", "`s^{-1}(28) = 3`",
"`s^{-3}(28) = 1`", "`s^{-2}(32) = 1`" and "`s^{-3}(32) = 2`" are all false for the residual supply
as defined by (12.1) and (12.2). The values are `0, 1, 2, 0, 0, 1`. -/
theorem example_12_residualSupply_printed_false :
    residualSupply exampleBids 0 20 = 0 ∧ residualSupply exampleBids 0 24 = 1 ∧
      residualSupply exampleBids 0 28 = 2 ∧ residualSupply exampleBids 2 28 = 0 ∧
        residualSupply exampleBids 1 32 = 0 ∧ residualSupply exampleBids 2 32 = 1 := by
  have h := example_12_residualSupply
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (h 0 20).trans (by decide)
  · exact_mod_cast (h 0 24).trans (by decide)
  · exact_mod_cast (h 0 28).trans (by decide)
  · exact_mod_cast (h 2 28).trans (by decide)
  · exact_mod_cast (h 1 32).trans (by decide)
  · exact_mod_cast (h 2 32).trans (by decide)

/-- The residual supply just above a price in the example, in terms of natural numbers. -/
theorem supplyAbove_example (i : Fin 3) (p : ℕ) :
    supplyAbove exampleBids i p = 6 - (Finset.univ.filter fun c : {j // j ≠ i} × Fin 6 =>
      p < exampleBidsNat c.1 c.2).card := by
  simp only [supplyAbove, exampleBids, Nat.cast_lt]

/-- **pp. 181-182** (Krishna): the numbers of units clinched by bidders 1, 2, 3 at the prices `20`,
`24`, `28` and `32`: `(1, 0, 0)`, `(2, 0, 0)`, `(3, 0, 1)` and `(3, 1, 2)`. -/
theorem example_12_supplyAbove :
    (∀ i, supplyAbove exampleBids i 20 = (![1, 0, 0] : Fin 3 → ℕ) i) ∧
      (∀ i, supplyAbove exampleBids i 24 = (![2, 0, 0] : Fin 3 → ℕ) i) ∧
        (∀ i, supplyAbove exampleBids i 28 = (![3, 0, 1] : Fin 3 → ℕ) i) ∧
          ∀ i, supplyAbove exampleBids i 32 = (![3, 1, 2] : Fin 3 → ℕ) i := by
  have h := supplyAbove_example
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact_mod_cast (h i 20).trans (by revert i; decide)
  · exact_mod_cast (h i 24).trans (by revert i; decide)
  · exact_mod_cast (h i 28).trans (by revert i; decide)
  · exact_mod_cast (h i 32).trans (by revert i; decide)

/-- **pp. 181-182** (Krishna), Figure 12.4: the course of the Ausubel auction. Nothing is clinched
at prices below `20`; the units clinched change only at the prices `20`, `24`, `28` and `32`, which
are all reached; the totals clinched by the three bidders are then `(1, 0, 0)`, `(2, 0, 0)`, `(3, 0,
1)` and `(3, 1, 2)`; and `32` is the final price. -/
theorem example_12_ausubel :
    let σ : Fin 3 → ClockStrategy (Fin 3) 6 := fun j => constStrategy (exampleBidVec j)
    (∀ t < ascendingEnd σ, ∀ i, clinched (ascendingPath σ (t + 1)) i =
      if (ascendingPath σ (t + 1)).price < 20 then 0
      else if (ascendingPath σ (t + 1)).price < 24 then (![1, 0, 0] : Fin 3 → ℕ) i
      else if (ascendingPath σ (t + 1)).price < 28 then (![2, 0, 0] : Fin 3 → ℕ) i
      else if (ascendingPath σ (t + 1)).price < 32 then (![3, 0, 1] : Fin 3 → ℕ) i
      else (![3, 1, 2] : Fin 3 → ℕ) i) ∧
    (∀ p ∈ ({20, 24, 28, 32} : Set ℝ), ∃ t < ascendingEnd σ,
      (ascendingPath σ (t + 1)).price = p) ∧
    endPrice σ = 32 := by
  intro σ
  have hend : endPrice σ = 32 :=
    (ascending_const (by norm_num) exampleBidVec).2.trans example_12_price
  obtain ⟨s20, s24, s28, s32⟩ := example_12_supplyAbove
  refine ⟨fun t ht i => ?_, fun p hp => ?_, hend⟩
  · have hne : (openClaims (ascendingPath σ t)).Nonempty := Finset.card_pos.1
      (lt_of_le_of_lt (Nat.zero_le _)
        (lt_card_of_lt_stopRound (ascendingPlan σ) (clockStart (Fin 3) 6 0) ht))
    have hle : (ascendingPath σ (t + 1)).price ≤ 32 := hend ▸
      clockPath_price_mono (ascendingPlan σ) (clockStart (Fin 3) 6 0) (Nat.succ_le_of_lt ht)
    have h := clinched_const exampleBidVec i hne
    change clinched (ascendingPath σ (t + 1)) i = supplyAbove exampleBids i _ at h
    change _ = supplyAbove exampleBids i (ascendingPath σ (t + 1)).price at h
    rw [h]
    generalize (ascendingPath σ (t + 1)).price = p at hle
    have hmono : ∀ p q : ℝ, p ≤ q → supplyAbove exampleBids i p ≤ supplyAbove exampleBids i q :=
      fun p q hpq => Nat.sub_le_sub_left (Finset.card_le_card fun c hc =>
        Finset.mem_filter.2 ⟨Finset.mem_univ c, hpq.trans_lt (Finset.mem_filter.1 hc).2⟩) 6
    -- between two of the prices the residual supply does not change
    have hstep : ∀ (m n : ℕ), (∀ i : Fin 3, 6 - (Finset.univ.filter fun c =>
        n ≤ exampleCompetingNat i c).card = 6 - (Finset.univ.filter fun c :
          {j // j ≠ i} × Fin 6 => m < exampleBidsNat c.1 c.2).card) → (m : ℝ) ≤ p → p < n →
            supplyAbove exampleBids i p = supplyAbove exampleBids i m := fun m n hmn h1 h2 => by
      refine le_antisymm ?_ (hmono _ _ h1)
      refine (supplyAbove_le_residualSupply _ _ h2).trans_eq ?_
      rw [example_12_residualSupply, supplyAbove_example, hmn i]
    split_ifs with h1 h2 h3 h4
    · refine Nat.eq_zero_of_le_zero ((supplyAbove_le_residualSupply _ _ h1).trans_eq ?_)
      have h20 : ∀ i : Fin 3, 6 - (Finset.univ.filter fun k =>
          20 ≤ exampleCompetingNat i k).card = 0 := by decide
      exact_mod_cast (example_12_residualSupply i 20).trans (h20 i)
    · rw [← s20 i]
      exact_mod_cast hstep 20 24 (by decide) (by push_cast; linarith) (by push_cast; linarith)
    · rw [← s24 i]
      exact_mod_cast hstep 24 28 (by decide) (by push_cast; linarith) (by push_cast; linarith)
    · rw [← s28 i]
      exact_mod_cast hstep 28 32 (by decide) (by push_cast; linarith) (by push_cast; linarith)
    · rw [← s32 i, le_antisymm hle (not_lt.1 h4)]
  · have key : ∀ (c : Fin 3 × Fin 6) (n : ℕ), exampleBidsNat c.1 c.2 = n → n ≤ 32 →
        ∃ t < ascendingEnd σ, (ascendingPath σ (t + 1)).price = (n : ℝ) := by
      intro c n hc hn
      have h1 : (exampleBidVec c.1).1 c.2 = (n : ℝ) := by
        change ((exampleBidsNat c.1 c.2 : ℕ) : ℝ) = n
        rw [hc]
      obtain ⟨t, ht, -, hp⟩ := exists_event (by norm_num) exampleBidVec c (by
        refine le_of_eq_of_le h1 (le_of_le_of_eq ?_ example_12_price.symm)
        exact_mod_cast hn)
      exact ⟨t, ht, hp.trans h1⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact_mod_cast key (1, 2) 20 (by decide) (by norm_num)
    · exact_mod_cast key (2, 2) 24 (by decide) (by norm_num)
    · exact_mod_cast key (1, 1) 28 (by decide) (by norm_num)
    · exact_mod_cast key (0, 3) 32 (by decide) (by norm_num)

/-- **pp. 181-182** (Krishna): in the Ausubel auction bidders 1, 2, 3 get `3`, `1`, `2` units, and
they pay `72`, `32` and `60`, the same as in the Vickrey auction. -/
theorem example_12_ausubel_payment {S : Finset (Fin 3 × Fin 6)}
    (hS : S ∈ ascendingSales fun j => constStrategy (exampleBidVec j)) :
    units S = ![3, 1, 2] ∧
      ausubelPay (fun j => constStrategy (exampleBidVec j)) 0 (units S 0) = 72 ∧
        ausubelPay (fun j => constStrategy (exampleBidVec j)) 1 (units S 1) = 32 ∧
          ausubelPay (fun j => constStrategy (exampleBidVec j)) 2 (units S 2) = 60 := by
  have hpay := fun i => ausubelPay_eq (y := exampleBidVec) (i := i) (fun j _ => rfl) hS
    (by norm_num)
  rw [(ascending_const (by norm_num) exampleBidVec).1, mem_winningSets] at hS
  have hu := example_12_units hS
  obtain ⟨h0, h1, h2⟩ := example_12_vickrey
  rw [example_12_payment] at h0 h1 h2
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [hpay 0, hu]; exact h0
  · rw [hpay 1, hu]; exact h1
  · rw [hpay 2, hu]; exact h2

end Krishna.MultiunitPrivate
