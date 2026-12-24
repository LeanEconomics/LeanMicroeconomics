/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.SealedBidAuctions
import Mathlib.Data.Fintype.Sum

/-!
# The numerical example of Chapter 12

Krishna, *Auction Theory*, §12.1 (pp. 175-179): six units, three bidders with the bids
`(50, 47, 40, 32, 15, 5)`, `(42, 28, 20, 12, 7, 3)` and `(45, 35, 24, 14, 9, 6)`.

Bidder 1 of the text is bidder `0` here. The winning bids, the vectors of competing bids, the
market-clearing price, the payments of all bidders in the three auctions, and the residual supply
functions of Figures 12.3 and 12.4 are computed exactly.
-/

namespace Krishna.MultiunitPrivate

open Krishna.Foundations

/-- The bids of the example as natural numbers. -/
def exampleBidsNat : Fin 3 → Fin 6 → ℕ :=
  ![![50, 47, 40, 32, 15, 5], ![42, 28, 20, 12, 7, 3], ![45, 35, 24, 14, 9, 6]]

/-- Krishna, p. 175: the bids of the example. -/
def exampleBids : Fin 3 → Fin 6 → ℝ := fun i k => exampleBidsNat i k

theorem exampleBids_antitone (i : Fin 3) : Antitone (exampleBids i) := fun k l hkl => by
  have : ∀ i : Fin 3, ∀ k l : Fin 6, k ≤ l → exampleBidsNat i l ≤ exampleBidsNat i k := by decide
  exact Nat.cast_le.2 (this i k l hkl)

theorem exampleBids_nonneg (i : Fin 3) (k : Fin 6) : 0 ≤ exampleBids i k := Nat.cast_nonneg _

/-- The winning bids of the example. -/
def exampleWinners : Finset (Fin 3 × Fin 6) := {(0, 0), (0, 1), (2, 0), (1, 0), (0, 2), (2, 1)}

/-- **p. 175** (Krishna): the six highest bids are `b_1^1, b_2^1, b_1^3, b_1^2, b_3^1, b_2^3`. There
are no ties, so there is no other set of winning bids. -/
theorem example_12_winning (S : Finset (Fin 3 × Fin 6)) :
    IsWinning exampleBids S ↔ S = exampleWinners := by
  have h1 : ∀ c : Fin 3 × Fin 6, (35 : ℝ) < exampleBids c.1 c.2 ↔ 35 < exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  have h2 : ∀ c : Fin 3 × Fin 6, (35 : ℝ) ≤ exampleBids c.1 c.2 ↔ 35 ≤ exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  rw [isWinning_iff_of_threshold (q := 35) (by simp only [h1]; decide) (by simp only [h2]; decide)]
  simp only [h1, h2]
  constructor
  · rintro ⟨hc, -, h⟩
    refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) (by rw [hc]; decide)
    have : ∀ c : Fin 3 × Fin 6, 35 ≤ exampleBidsNat c.1 c.2 → c ∈ exampleWinners := by decide
    exact this c (h c hc')
  · rintro rfl
    decide

/-- **p. 175** (Krishna): bidder 1 is awarded three units, bidder 2 one, and bidder 3 two. -/
theorem example_12_units {S : Finset (Fin 3 × Fin 6)} (h : IsWinning exampleBids S) :
    units S = ![3, 1, 2] := by
  rw [example_12_winning] at h
  subst h
  decide

/-- The vectors of competing bids of the example, as natural numbers. -/
def exampleCompetingNat : Fin 3 → Fin 6 → ℕ :=
  ![![45, 42, 35, 28, 24, 20], ![50, 47, 45, 40, 35, 32], ![50, 47, 42, 40, 32, 28]]

/-- **p. 178** (Krishna): the vectors of competing bids. For bidder 1 it is
`(45, 42, 35, 28, 24, 20)`. -/
theorem example_12_competing (i : Fin 3) (k : Fin 6) :
    competing exampleBids i k = exampleCompetingNat i k := by
  refine orderStat_eq_of_card (by omega)
    ((Nat.succ_le_of_lt k.2).trans (le_card_rivalBids (K := 6) i)) ?_ ?_
  · simp only [exampleBids, Nat.cast_le]
    revert i k
    decide
  · simp only [exampleBids, Nat.cast_lt]
    revert i k
    decide

/-- **p. 178** (Krishna): the market-clearing price is `32`. -/
theorem example_12_price : clearingPrice exampleBids = 32 := by
  have h1 : ∀ c : Fin 3 × Fin 6, (32 : ℝ) < exampleBids c.1 c.2 ↔ 32 < exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  have h2 : ∀ c : Fin 3 × Fin 6, (32 : ℝ) ≤ exampleBids c.1 c.2 ↔ 32 ≤ exampleBidsNat c.1 c.2 :=
    fun c => by unfold exampleBids; exact_mod_cast Iff.rfl
  refine orderStat_eq_of_card (by omega) (by decide) ?_ ?_
  · simp only [h2]; decide
  · simp only [h1]; decide

/-- The payments in the example, for all three auctions and all three bidders. -/
theorem example_12_payment (A : MultiunitFormat (Fin 3) 6) (i : Fin 3) :
    A.payment exampleBids i = A.pay exampleBids i ((![3, 1, 2] : Fin 3 → ℕ) i) :=
  tieAverage_eq fun S hS => by rw [example_12_units hS]

/-- **p. 176** (Krishna): in the discriminatory auction bidder 1 pays `50 + 47 + 40 = 137`. Bidder 2
pays `42` and bidder 3 pays `80`. -/
theorem example_12_discriminatory :
    (discriminatory (Fin 3) 6).payment exampleBids 0 = 137 ∧
      (discriminatory (Fin 3) 6).payment exampleBids 1 = 42 ∧
        (discriminatory (Fin 3) 6).payment exampleBids 2 = 80 := by
  simp only [example_12_payment, discriminatory, totalValue, Fin.sum_univ_six, exampleBids,
    exampleBidsNat]
  norm_num

/-- **p. 178** (Krishna): in the uniform-price auction bidder 1 pays `3 · 32 = 96`. Bidder 2 pays
`32` and bidder 3 pays `64`. -/
theorem example_12_uniform :
    (uniformPrice (Fin 3) 6).payment exampleBids 0 = 96 ∧
      (uniformPrice (Fin 3) 6).payment exampleBids 1 = 32 ∧
        (uniformPrice (Fin 3) 6).payment exampleBids 2 = 64 := by
  simp only [example_12_payment, uniformPrice, example_12_price]
  norm_num

/-- **p. 179** (Krishna): in the Vickrey auction bidder 1 pays `b_3^2 + b_3^3 + b_2^2`, which is
`20 + 24 + 28 = 72`. Bidder 2 pays `32` and bidder 3 pays `28 + 32 = 60`. -/
theorem example_12_vickrey :
    (vickrey (Fin 3) 6).payment exampleBids 0 = 72 ∧
      (vickrey (Fin 3) 6).payment exampleBids 1 = 32 ∧
        (vickrey (Fin 3) 6).payment exampleBids 2 = 60 := by
  simp only [example_12_payment, vickrey, totalValue, Fin.sum_univ_six, example_12_competing,
    exampleCompetingNat, Fin.rev]
  norm_num

/-- **p. 179** (Krishna): if bidder 1 were absent, two of his three units would go to bidder 2 and
one to bidder 3: the others would then get three units each instead of one and two. -/
theorem example_12_absent :
    IsEfficientAlloc (fun i : Fin 2 => exampleBids i.succ) ![3, 3] := by
  rw [isEfficientAlloc_iff (fun i => exampleBids_antitone _) fun i => exampleBids_nonneg _]
  refine ⟨{(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)}, ⟨by decide, ?_⟩, by decide⟩
  simp only [exampleBids, Nat.cast_le]
  decide

/-- The residual supply functions of the example, (12.2), in terms of natural numbers. -/
theorem example_12_residualSupply (i : Fin 3) (p : ℕ) :
    residualSupply exampleBids i p =
      6 - (Finset.univ.filter fun k => p ≤ exampleCompetingNat i k).card := by
  rw [(equation_12_3 exampleBids i p).1, demand_eq_card]
  simp only [example_12_competing, Nat.cast_le]

end Krishna.MultiunitPrivate
