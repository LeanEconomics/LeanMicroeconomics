/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.NashEquilibrium
import Mathlib.Basic.NNReal.Basic

/-!
# Auctions and the war of attrition

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.3 (p. 18): Example 18.1,
Exercises 18.2 and 18.3, Example 18.4 and Exercise 18.5.

* **Sealed-bid auctions** (Example 18.1). Players are `Fin n` (O&R's player `k` is `k - 1`),
  bids are nonnegative reals (`NNReal`), valuations satisfy `v₁ > v₂ > ⋯ > vₙ > 0`
  (`IsAuctionValuation`, with the instance `isAuctionValuation_example`). The winner is the
  player with the lowest index among the highest bidders (`IsWinner`, for bids in any linear
  order; `isWinner_iff_isLeast`, `existsUnique_isWinner`, `winner`). The winner pays his own
  bid in the first-price auction (`firstPriceU`, `firstPricePayoff`, `firstPriceAuction`) and
  the highest bid of the other players in the second-price auction (`highestOtherBid`,
  `secondPriceU`, `secondPricePayoff`, `secondPriceAuction`; `claim_2_3_d`, `claim_2_3_e`).
  The payoff functions are general in the valuation and bid profiles, for reuse in the
  Bayesian version (Example 27.1).
* **Exercise 18.2** (first price, `n ≥ 2`, players `Fin (n + 2)`): `b` is a Nash equilibrium
  iff `b₁ = max_{j ≥ 2} bⱼ` and `v₂ ≤ b₁ ≤ v₁` (`exercise_18_2_1`, with the max written out in
  `exercise_18_2_1_explicit`), and in every equilibrium player 1 wins (`exercise_18_2_2`).
* **Exercise 18.3** (second price): bidding `vᵢ` is weakly dominant in the book's inline sense
  (`StrategicGame.IsWeaklyDominantAction`, `exercise_18_3_1`), and also in the stronger sense
  of Definition 62.1 when `n ≥ 2` (`exercise_18_3_1_strict`), which fails with one bidder
  (`exercise_18_3_1_strict_one_bidder_false`); Nash equilibria are the profiles
  in which each player gets `max(vᵢ - max_{j ≠ i} bⱼ, 0)` (`secondPrice_isNash_iff`); there is
  an equilibrium won by player 2 (`exercise_18_3_2`).
* **War of attrition** (Example 18.4, Exercise 18.5): concession times in `NNReal`
  (`attritionU`, `warOfAttritionPayoff`, `warOfAttrition`). The Nash equilibria are exactly
  `{(0, t₂) : t₂ ≥ v₁} ∪ {(t₁, 0) : t₁ ≥ v₂}` (`exercise_18_5_2_set`); in particular one player
  concedes at once (`exercise_18_5_2`) and `(t, t)` is never an equilibrium
  (`exercise_18_5_no_tie`).

Departures (see `docs/corrections.md`): the book does not state the auction payoffs (we use
valuation minus payment for the winner and `0` for the others, as in Example 27.1); Exercises
18.2 and 18.3 [2] need `n ≥ 2`; "weakly dominant" in Exercise 18.3 is the book's inline notion,
weaker than Definition 62.1, whose version we also prove.
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Payoff games and weak dominance -/

/-- In a payoff game, `a*` is a Nash equilibrium iff no unilateral deviation raises the
deviator's payoff. -/
theorem StrategicGame.isNashEquilibrium_ofPayoff_iff_le [DecidableEq ι] (N : NormalForm ι A)
    (a : Profile A) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium a ↔
      ∀ i (x : A i), N.payoff i (update a i x) ≤ N.payoff i a := by
  rw [StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- **Exercise 18.3** (O&R, p. 18). The book's inline notion of a *weakly dominant* action:
player `i`'s outcome when he plays `x` is at least as good as when he plays any other action,
regardless of the actions of the other players. (Definition 62.1 additionally requires a strict
improvement against some profile; see `exercise_18_3_1_strict`.) -/
def StrategicGame.IsWeaklyDominantAction (G : StrategicGame ι A) (i : ι) (x : A i) : Prop :=
  ∀ a b : Profile A, others a i = others b i → a i = x → G.pref i a b

/-- Weak dominance with `Function.update`: `(a₋ᵢ, x) ≿ᵢ (a₋ᵢ, y)` for all `a` and `y`. -/
theorem StrategicGame.isWeaklyDominantAction_iff_update [DecidableEq ι] (G : StrategicGame ι A)
    (i : ι) (x : A i) :
    G.IsWeaklyDominantAction i x ↔ ∀ (a : Profile A) (y : A i),
      G.pref i (update a i x) (update a i y) := by
  constructor
  · intro h a y
    exact h _ _ (by rw [others_update, others_update]) (update_self i x a)
  · intro h a b hab ha
    have := h a (b i)
    rwa [← ha, update_eq_self, ← eq_update_of_others_eq hab.symm] at this

/-! ### The winner of a sealed-bid auction (Example 18.1) -/

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- **Example 18.1** (O&R, p. 18). Player `i` wins the auction with bids `b`: the object is
given to the player with the lowest index among those who submit the highest bid, i.e. `bᵢ` is
a highest bid and every player with a lower index bids strictly less. -/
def IsWinner (b : Fin n → β) (i : Fin n) : Prop :=
  (∀ j, b j ≤ b i) ∧ ∀ j, j < i → b j < b i

/-- **Example 18.1** (O&R, p. 18). The winner is the least element of the set of highest
bidders. -/
theorem isWinner_iff_isLeast (b : Fin n → β) (i : Fin n) :
    IsWinner b i ↔ IsLeast {j | ∀ k, b k ≤ b j} i := by
  constructor
  · rintro ⟨hmax, hlt⟩
    refine ⟨hmax, fun j hj => ?_⟩
    by_contra h
    exact absurd (hj i) (not_le.mpr (hlt j (not_le.mp h)))
  · rintro ⟨hmax, hleast⟩
    refine ⟨hmax, fun j hj => lt_of_le_of_ne (hmax j) fun he => ?_⟩
    exact absurd (hleast (show ∀ k, b k ≤ b j from fun k => (hmax k).trans_eq he.symm))
      (not_le.mpr hj)

/-- There is at most one winner. -/
theorem IsWinner.unique {b : Fin n → β} {i k : Fin n} (hi : IsWinner b i) (hk : IsWinner b k) :
    i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact absurd (hk.2 i h) (not_lt.mpr (hi.1 k))
  · exact h
  · exact absurd (hi.2 k h) (not_lt.mpr (hk.1 i))

/-- With at least one player there is a winner. -/
theorem exists_isWinner [NeZero n] (b : Fin n → β) : ∃ i, IsWinner b i := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hne : (Finset.univ.filter fun j => ∀ k, b k ≤ b j).Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun k => hm k (Finset.mem_univ k)⟩⟩
  refine ⟨_, (isWinner_iff_isLeast b _).mpr
    ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩⟩
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- **Example 18.1** (O&R, p. 18). With at least one player the winner exists and is unique,
and it is the lowest index among the highest bidders. -/
theorem example_18_1 [NeZero n] (b : Fin n → β) :
    (∃! i, IsWinner b i) ∧ ∀ i, IsWinner b i ↔ IsLeast {j | ∀ k, b k ≤ b j} i := by
  obtain ⟨i, hi⟩ := exists_isWinner b
  exact ⟨⟨i, hi, fun k hk => hk.unique hi⟩, isWinner_iff_isLeast b⟩

/-- The winner `w(b)` of the auction with bids `b` (at least one player). -/
noncomputable def winner [NeZero n] (b : Fin n → β) : Fin n := (exists_isWinner b).choose

/-- `w(b)` wins. -/
theorem isWinner_winner [NeZero n] (b : Fin n → β) : IsWinner b (winner b) :=
  (exists_isWinner b).choose_spec

/-- `i` wins iff `i = w(b)`. -/
theorem isWinner_iff_eq_winner [NeZero n] {b : Fin n → β} {i : Fin n} :
    IsWinner b i ↔ i = winner b :=
  ⟨fun h => h.unique (isWinner_winner b), fun h => h ▸ isWinner_winner b⟩

/-- Player `i` wins after changing his bid to `x` iff `x` is at least every other bid and
exceeds the bids of all players with lower index. -/
theorem isWinner_update_self_iff (b : Fin n → β) (i : Fin n) (x : β) :
    IsWinner (update b i x) i ↔ (∀ j, j ≠ i → b j ≤ x) ∧ ∀ j, j < i → b j < x := by
  unfold IsWinner
  simp only [update_self]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simpa [update_of_ne hj] using h1 j
    · simpa [update_of_ne hj.ne] using h2 j hj
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp
      · rw [update_of_ne hj]
        exact h1 j hj
    · rw [update_of_ne hj.ne]
      exact h2 j hj

/-! ### The highest bid of the other players -/

variable [OrderBot β]

/-- **Claim** (O&R, §2.3, p. 18). `max_{j ≠ i} bⱼ`, the highest bid submitted by the players
other than `i` (`⊥`, i.e. `0` for nonnegative bids, if there is no other player). This is the
price `(univ.erase i).sup b` of MWG's Vickrey auction (`MWG.SimultaneousMoveGames.vickrey`). -/
def highestOtherBid (b : Fin n → β) (i : Fin n) : β := (Finset.univ.erase i).sup b

/-- Every other bid is at most `max_{j ≠ i} bⱼ`. -/
theorem le_highestOtherBid (b : Fin n → β) {i j : Fin n} (h : j ≠ i) :
    b j ≤ highestOtherBid b i :=
  Finset.le_sup (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)

/-- `max_{j ≠ i} bⱼ ≤ x` iff every other bid is at most `x`. -/
theorem highestOtherBid_le_iff (b : Fin n → β) (i : Fin n) (x : β) :
    highestOtherBid b i ≤ x ↔ ∀ j, j ≠ i → b j ≤ x := by
  unfold highestOtherBid
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- `max_{j ≠ i} bⱼ` does not depend on `i`'s own bid. -/
theorem highestOtherBid_update_self (b : Fin n → β) (i : Fin n) (x : β) :
    highestOtherBid (update b i x) i = highestOtherBid b i :=
  Finset.sup_congr rfl fun _ hj => update_of_ne (Finset.ne_of_mem_erase hj) x b

/-- With another player, `max_{j ≠ i} bⱼ` is the bid of some other player. -/
theorem exists_eq_highestOtherBid (b : Fin n → β) {i : Fin n} (h : ∃ j, j ≠ i) :
    ∃ j, j ≠ i ∧ b j = highestOtherBid b i := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase i)
    ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩ b
  exact ⟨j, Finset.ne_of_mem_erase hj, he.symm⟩

/-! ### First-price and second-price auctions -/

/-- **Example 18.1** (O&R, p. 18). The valuations `v₁ > v₂ > ⋯ > vₙ > 0`. -/
def IsAuctionValuation (v : Fin n → ℝ) : Prop := StrictAnti v ∧ ∀ i, 0 < v i

/-- An instance of the hypotheses of Example 18.1: `vᵢ = n - i` (indices from `0`). -/
theorem isAuctionValuation_example (n : ℕ) :
    IsAuctionValuation fun i : Fin n => (n : ℝ) - i := by
  refine ⟨fun a b hab => ?_, fun i => ?_⟩
  · have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  · have : (i : ℝ) < n := by exact_mod_cast i.isLt
    linarith

open Classical in
/-- **Example 18.1** (O&R, p. 18). Player `i`'s payoff in the *first-price* auction with
valuations `v` and bids `b`: `vᵢ - bᵢ` if `i` wins (the winner pays his bid), `0` otherwise.
(The book does not state the payoff; this is the reading of Example 27.1.) -/
noncomputable def firstPriceU (v : Fin n → ℝ) (b : Fin n → NNReal) (i : Fin n) : ℝ :=
  if IsWinner b i then v i - b i else 0

open Classical in
/-- **Claim** (O&R, §2.3, p. 18). Player `i`'s payoff in the *second-price* auction: the
winner pays the highest bid among those submitted by the other players,
`vᵢ - max_{j ≠ i} bⱼ`; the others get `0`. This is the payoff of Example 27.1 in state `v`. -/
noncomputable def secondPriceU (v : Fin n → ℝ) (b : Fin n → NNReal) (i : Fin n) : ℝ :=
  if IsWinner b i then v i - highestOtherBid b i else 0

/-- **Example 18.1** (O&R, p. 18). The first-price auction as a payoff game: actions are
nonnegative bids. -/
noncomputable def firstPricePayoff (v : Fin n → ℝ) : NormalForm (Fin n) fun _ => NNReal where
  payoff i b := firstPriceU v b i

/-- **Exercise 18.2** (O&R, p. 18). The first-price auction as a strategic game. -/
noncomputable def firstPriceAuction (v : Fin n → ℝ) : StrategicGame (Fin n) fun _ => NNReal :=
  StrategicGame.ofPayoff (firstPricePayoff v)

/-- **Claim** (O&R, §2.3, p. 18). The second-price auction as a payoff game. -/
noncomputable def secondPricePayoff (v : Fin n → ℝ) : NormalForm (Fin n) fun _ => NNReal where
  payoff i b := secondPriceU v b i

/-- **Exercise 18.3** (O&R, p. 18). The second-price auction as a strategic game. -/
noncomputable def secondPriceAuction (v : Fin n → ℝ) : StrategicGame (Fin n) fun _ => NNReal :=
  StrategicGame.ofPayoff (secondPricePayoff v)

variable {v : Fin n → ℝ} {b : Fin n → NNReal} {i : Fin n}

/-- The winner of the first-price auction gets `vᵢ - bᵢ`. -/
theorem firstPriceU_of_isWinner (h : IsWinner b i) : firstPriceU v b i = v i - b i := by
  simp [firstPriceU, h]

/-- A loser of the first-price auction gets `0`. -/
theorem firstPriceU_of_not_isWinner (h : ¬IsWinner b i) : firstPriceU v b i = 0 := by
  simp [firstPriceU, h]

/-- The winner of the second-price auction gets `vᵢ - max_{j ≠ i} bⱼ`. -/
theorem secondPriceU_of_isWinner (h : IsWinner b i) :
    secondPriceU v b i = v i - highestOtherBid b i := by
  simp [secondPriceU, h]

/-- A loser of the second-price auction gets `0`. -/
theorem secondPriceU_of_not_isWinner (h : ¬IsWinner b i) : secondPriceU v b i = 0 := by
  simp [secondPriceU, h]

/-- **Example 18.1** (O&R, p. 18). First-price payoffs with the winner function. -/
theorem example_18_1_firstPrice [NeZero n] (v : Fin n → ℝ) (b : Fin n → NNReal) (i : Fin n) :
    firstPriceU v b i = if i = winner b then v i - b i else 0 := by
  by_cases h : i = winner b
  · rw [firstPriceU_of_isWinner (isWinner_iff_eq_winner.mpr h)]
    simp [h]
  · rw [firstPriceU_of_not_isWinner (mt isWinner_iff_eq_winner.mp h)]
    simp [h]

/-- **Claim** (O&R, §2.3, p. 18). The second-price auction: the winner `i` pays the highest bid
among the other players, `max_{j ≠ i} bⱼ` (the greatest bid of another player when there is
one), and every other player gets `0`. -/
theorem claim_2_3_d (v : Fin n → ℝ) (b : Fin n → NNReal) {i : Fin n} (hi : IsWinner b i)
    (h : ∃ j, j ≠ i) :
    secondPriceU v b i = v i - highestOtherBid b i ∧
      (∀ k, k ≠ i → secondPriceU v b k = 0) ∧
      IsGreatest {p | ∃ j, j ≠ i ∧ b j = p} (highestOtherBid b i) := by
  refine ⟨secondPriceU_of_isWinner hi, fun k hk => ?_, ?_, ?_⟩
  · exact secondPriceU_of_not_isWinner fun hk' => hk (hk'.unique hi)
  · exact exists_eq_highestOtherBid b h
  · rintro p ⟨j, hj, rfl⟩
    exact le_highestOtherBid b hj

/-- **Claim** (O&R, §2.3, p. 18). If only one player `i` submits the highest bid, then `i` wins
and the price is the second-highest bid: the greatest bid below `bᵢ`. -/
theorem claim_2_3_e (b : Fin n → NNReal) {i : Fin n} (hi : ∀ j, j ≠ i → b j < b i)
    (h : ∃ j, j ≠ i) :
    IsWinner b i ∧ IsGreatest {p | ∃ j, b j = p ∧ p < b i} (highestOtherBid b i) := by
  refine ⟨⟨fun j => ?_, fun j hj => hi j hj.ne⟩, ?_, ?_⟩
  · by_cases hj : j = i
    · rw [hj]
    · exact (hi j hj).le
  · obtain ⟨j, hj, he⟩ := exists_eq_highestOtherBid b h
    exact ⟨j, he, he ▸ hi j hj⟩
  · rintro p ⟨j, rfl, hj⟩
    exact le_highestOtherBid b fun h' => (h' ▸ hj).false

/-- **Claim** (O&R, §2.3, p. 18). If the highest bid is submitted by more than one player, the
price in the second-price auction is the highest bid. -/
theorem claim_2_3_e_tie (b : Fin n → NNReal) {i : Fin n} (hi : IsWinner b i)
    (htie : ∃ j, j ≠ i ∧ b j = b i) : highestOtherBid b i = b i := by
  obtain ⟨j, hj, he⟩ := htie
  exact le_antisymm ((highestOtherBid_le_iff b i _).mpr fun k _ => hi.1 k)
    (he ▸ le_highestOtherBid b hj)

/-! ### Exercise 18.2: the first-price auction -/

/-- Nash equilibrium of the first-price auction: no bidder gains by changing his bid. -/
theorem firstPriceAuction_isNash_iff (v : Fin n → ℝ) (b : Fin n → NNReal) :
    (firstPriceAuction v).IsNashEquilibrium b ↔
      ∀ i x, firstPriceU v (update b i x) i ≤ firstPriceU v b i :=
  StrategicGame.isNashEquilibrium_ofPayoff_iff_le _ _

/-- **Exercise 18.2** (O&R, p. 18). The first-price auction is a strategic game whose
preferences are represented by the payoffs `firstPriceU`. -/
theorem exercise_18_2_1_game (v : Fin n → ℝ) :
    (firstPriceAuction v).IsPayoffRep fun i b => firstPriceU v b i :=
  StrategicGame.ofPayoff_isPayoffRep _

/-- A positive player index is at least `1` (player 2). -/
theorem auction_one_le_of_ne_zero {m : ℕ} {i : Fin (m + 2)} (hi : i ≠ 0) : 1 ≤ i := by
  rw [Fin.le_def, Fin.val_one]
  have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  omega

/-- A positive player index is positive. -/
theorem auction_pos_of_ne_zero {m : ℕ} {i : Fin (m + 2)} (hi : i ≠ 0) : 0 < i := by
  rw [Fin.lt_def, Fin.val_zero]
  have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  omega

/-- **Exercise 18.2** (O&R, p. 18), with the maximum written out. With `n ≥ 2` bidders
(`Fin (n + 2)`, O&R's players `1, 2` are `0, 1`), `b` is a Nash equilibrium of the first-price
auction iff player 1's bid is a highest bid, matched by some other player, and
`v₂ ≤ b₁ ≤ v₁`. -/
theorem exercise_18_2_1_explicit {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v)
    (b : Fin (n + 2) → NNReal) :
    (firstPriceAuction v).IsNashEquilibrium b ↔
      (∀ j, b j ≤ b 0) ∧ (∃ j, j ≠ 0 ∧ b j = b 0) ∧ v 1 ≤ b 0 ∧ (b 0 : ℝ) ≤ v 0 := by
  rw [firstPriceAuction_isNash_iff]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_isWinner b
    have hw0 : w = 0 := by
      by_contra hne
      have hpos : (0 : Fin (n + 2)) < w := auction_pos_of_ne_zero hne
      have h1 := h w 0
      have hnw : ¬IsWinner (update b w 0) w := by
        rw [isWinner_update_self_iff]
        rintro ⟨-, h2⟩
        exact absurd (h2 0 hpos) (not_lt.mpr zero_le)
      rw [firstPriceU_of_not_isWinner hnw, firstPriceU_of_isWinner hw] at h1
      have h2 := h 0 (b w)
      have hw0' : IsWinner (update b 0 (b w)) 0 := by
        rw [isWinner_update_self_iff]
        exact ⟨fun j _ => hw.1 j, fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩
      have hn0 : ¬IsWinner b 0 := fun h0 => hne (h0.unique hw).symm
      rw [firstPriceU_of_isWinner hw0', firstPriceU_of_not_isWinner hn0, update_self] at h2
      have hv' : v w < v 0 := hv.1 hpos
      linarith
    subst hw0
    have hb0 : (0 : ℝ) ≤ b 0 := (b 0).coe_nonneg
    -- `b₁ ≤ v₁`: otherwise bid `0`
    have hle : (b 0 : ℝ) ≤ v 0 := by
      have h1 := h 0 0
      rw [firstPriceU_of_isWinner hw] at h1
      by_cases hx : IsWinner (update b 0 0) 0
      · rw [firstPriceU_of_isWinner hx, update_self, NNReal.coe_zero] at h1
        linarith [hv.2 0]
      · rw [firstPriceU_of_not_isWinner hx] at h1
        linarith
    -- `b₁` is matched: otherwise lower the bid to `max_{j ≥ 2} bⱼ`
    have hM : highestOtherBid b 0 = b 0 := by
      refine le_antisymm ((highestOtherBid_le_iff b 0 _).mpr fun j _ => hw.1 j) ?_
      by_contra hlt
      rw [not_le] at hlt
      have hx : IsWinner (update b 0 (highestOtherBid b 0)) 0 := by
        rw [isWinner_update_self_iff]
        exact ⟨fun j hj => le_highestOtherBid b hj,
          fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩
      have h1 := h 0 (highestOtherBid b 0)
      rw [firstPriceU_of_isWinner hx, firstPriceU_of_isWinner hw, update_self] at h1
      have : ((highestOtherBid b 0 : NNReal) : ℝ) < b 0 := NNReal.coe_lt_coe.mpr hlt
      linarith
    obtain ⟨k, hk0, hk⟩ := exists_eq_highestOtherBid b (exists_ne (0 : Fin (n + 2)))
    refine ⟨hw.1, ⟨k, hk0, hk.trans hM⟩, ?_, hle⟩
    -- `v₂ ≤ b₁`: otherwise player 2 outbids player 1
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    have hr0 : 0 ≤ r := hb0.trans hr1.le
    have hc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
    have h10 : (1 : Fin (n + 2)) ≠ 0 := fun h' => by simp at h'
    have hx : IsWinner (update b 1 r.toNNReal) 1 := by
      rw [isWinner_update_self_iff]
      have hlt' : b 0 < r.toNNReal := by
        rw [← NNReal.coe_lt_coe, hc]
        exact hr1
      exact ⟨fun j _ => (hw.1 j).trans hlt'.le, fun j _ => (hw.1 j).trans_lt hlt'⟩
    have hn1 : ¬IsWinner b 1 := fun h1 => h10 (h1.unique hw)
    have h1 := h 1 r.toNNReal
    rw [firstPriceU_of_isWinner hx, firstPriceU_of_not_isWinner hn1, update_self, hc] at h1
    linarith
  · rintro ⟨hmax, ⟨k, hk0, hk⟩, hv1, hv0⟩ i x
    have hw : IsWinner b 0 := ⟨hmax, fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩
    by_cases hi : i = 0
    · subst hi
      rw [firstPriceU_of_isWinner hw]
      by_cases hx : IsWinner (update b 0 x) 0
      · rw [firstPriceU_of_isWinner hx, update_self]
        have h1 : b 0 ≤ x := by
          rw [← hk]
          exact ((isWinner_update_self_iff _ _ _).mp hx).1 k hk0
        have : (b 0 : ℝ) ≤ x := NNReal.coe_le_coe.mpr h1
        linarith
      · rw [firstPriceU_of_not_isWinner hx]
        linarith
    · have hpos : 0 < i := auction_pos_of_ne_zero hi
      have hni : ¬IsWinner b i := fun h' => hi (h'.unique hw)
      rw [firstPriceU_of_not_isWinner hni]
      by_cases hx : IsWinner (update b i x) i
      · rw [firstPriceU_of_isWinner hx, update_self]
        have h0x : (b 0 : ℝ) < x :=
          NNReal.coe_lt_coe.mpr (((isWinner_update_self_iff _ _ _).mp hx).2 0 hpos)
        have hvi : v i ≤ v 1 := hv.1.antitone (auction_one_le_of_ne_zero hi)
        linarith
      · rw [firstPriceU_of_not_isWinner hx]

/-- **Exercise 18.2** (O&R, p. 18). With `n ≥ 2` bidders, `b` is a Nash equilibrium of the
first-price auction iff `b₁ = max_{j ≥ 2} bⱼ` and `v₂ ≤ b₁ ≤ v₁`. -/
theorem exercise_18_2_1 {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v)
    (b : Fin (n + 2) → NNReal) :
    (firstPriceAuction v).IsNashEquilibrium b ↔
      b 0 = highestOtherBid b 0 ∧ v 1 ≤ b 0 ∧ (b 0 : ℝ) ≤ v 0 := by
  rw [exercise_18_2_1_explicit hv]
  constructor
  · rintro ⟨hmax, ⟨k, hk0, hk⟩, h1, h2⟩
    exact ⟨le_antisymm (hk ▸ le_highestOtherBid b hk0)
      ((highestOtherBid_le_iff b 0 _).mpr fun j _ => hmax j), h1, h2⟩
  · rintro ⟨hM, h1, h2⟩
    refine ⟨fun j => ?_, ?_, h1, h2⟩
    · by_cases hj : j = 0
      · rw [hj]
      · exact (le_highestOtherBid b hj).trans_eq hM.symm
    · obtain ⟨k, hk0, hk⟩ := exists_eq_highestOtherBid b (exists_ne (0 : Fin (n + 2)))
      exact ⟨k, hk0, hk.trans hM.symm⟩

/-- **Exercise 18.2** (O&R, p. 18). In every Nash equilibrium of the first-price auction
(`n ≥ 2`), player 1 obtains the object. -/
theorem exercise_18_2_2 {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v)
    {b : Fin (n + 2) → NNReal} (h : (firstPriceAuction v).IsNashEquilibrium b) :
    IsWinner b 0 :=
  ⟨((exercise_18_2_1_explicit hv b).mp h).1,
    fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩

/-- An instance of Exercise 18.2: with valuations `(2, 1)`, both bidding `1` is an
equilibrium. -/
theorem exercise_18_2_example :
    (firstPriceAuction fun i : Fin 2 => (2 : ℝ) - i).IsNashEquilibrium fun _ => 1 := by
  refine (exercise_18_2_1_explicit (n := 0) (isAuctionValuation_example 2) _).mpr
    ⟨fun _ => le_rfl, ⟨1, by decide, rfl⟩, ?_, ?_⟩ <;> norm_num

/-! ### Exercise 18.3: the second-price auction -/

/-- In the second-price auction, the winner after a change of bid pays `max_{j ≠ i} bⱼ`. -/
theorem secondPriceU_update_of_isWinner {x : NNReal} (h : IsWinner (update b i x) i) :
    secondPriceU v (update b i x) i = v i - highestOtherBid b i := by
  rw [secondPriceU_of_isWinner h, highestOtherBid_update_self]

/-- Whatever player `i` bids, his payoff is at most `max(vᵢ - max_{j ≠ i} bⱼ, 0)`. -/
theorem secondPriceU_update_le (x : NNReal) :
    secondPriceU v (update b i x) i ≤ max (v i - highestOtherBid b i) 0 := by
  by_cases h : IsWinner (update b i x) i
  · rw [secondPriceU_update_of_isWinner h]
    exact le_max_left _ _
  · rw [secondPriceU_of_not_isWinner h]
    exact le_max_right _ _

/-- Bidding one's valuation `vᵢ ≥ 0` yields `max(vᵢ - max_{j ≠ i} bⱼ, 0)`. -/
theorem secondPriceU_update_truthful (hvi : 0 ≤ v i) :
    secondPriceU v (update b i (v i).toNNReal) i = max (v i - highestOtherBid b i) 0 := by
  have hc : ((v i).toNNReal : ℝ) = v i := Real.coe_toNNReal _ hvi
  by_cases h : IsWinner (update b i (v i).toNNReal) i
  · rw [secondPriceU_update_of_isWinner h]
    have hp : highestOtherBid b i ≤ (v i).toNNReal :=
      (highestOtherBid_le_iff b i _).mpr ((isWinner_update_self_iff _ _ _).mp h).1
    have : ((highestOtherBid b i : NNReal) : ℝ) ≤ v i := hc ▸ NNReal.coe_le_coe.mpr hp
    rw [max_eq_left (by linarith)]
  · rw [secondPriceU_of_not_isWinner h]
    have hp : (v i).toNNReal ≤ highestOtherBid b i := by
      by_contra hlt
      rw [not_le] at hlt
      refine h ((isWinner_update_self_iff _ _ _).mpr ⟨fun j hj => ?_, fun j hj => ?_⟩)
      · exact (le_highestOtherBid b hj).trans hlt.le
      · exact (le_highestOtherBid b hj.ne).trans_lt hlt
    have : v i ≤ ((highestOtherBid b i : NNReal) : ℝ) := hc ▸ NNReal.coe_le_coe.mpr hp
    rw [max_eq_right (by linarith)]

/-- Nash equilibria of the second-price auction (nonnegative valuations): `b` is a Nash
equilibrium iff every player gets `max(vᵢ - max_{j ≠ i} bⱼ, 0)`, the most he can get given the
others' bids. -/
theorem secondPrice_isNash_iff (hv : ∀ i, 0 ≤ v i) (b : Fin n → NNReal) :
    (secondPriceAuction v).IsNashEquilibrium b ↔
      ∀ i, max (v i - highestOtherBid b i) 0 ≤ secondPriceU v b i := by
  rw [secondPriceAuction, StrategicGame.isNashEquilibrium_ofPayoff_iff_le]
  constructor
  · intro h i
    have := h i (v i).toNNReal
    change secondPriceU v (update b i (v i).toNNReal) i ≤ secondPriceU v b i at this
    rwa [secondPriceU_update_truthful (hv i)] at this
  · intro h i x
    exact (secondPriceU_update_le x).trans (h i)

/-- **Exercise 18.3** (O&R, p. 18). In the second-price auction, bidding his valuation
`vᵢ ≥ 0` is a weakly dominant action of player `i` in the book's sense: his payoff when he bids
`vᵢ` is at least as high as when he submits any other bid, whatever the others bid. -/
theorem exercise_18_3_1 (v : Fin n → ℝ) (i : Fin n) (hvi : 0 ≤ v i) :
    (secondPriceAuction v).IsWeaklyDominantAction i (v i).toNNReal := by
  rw [StrategicGame.isWeaklyDominantAction_iff_update]
  intro a y
  change secondPriceU v (update a i y) i ≤ secondPriceU v (update a i (v i).toNNReal) i
  rw [secondPriceU_update_truthful hvi]
  exact secondPriceU_update_le y

/-- **Exercise 18.3** (O&R, p. 18), for the valuations of Example 18.1. -/
theorem exercise_18_3_1_valuation (hv : IsAuctionValuation v) (i : Fin n) :
    (secondPriceAuction v).IsWeaklyDominantAction i (v i).toNNReal :=
  exercise_18_3_1 v i (hv.2 i).le

/-- **Exercise 18.3** (O&R, p. 18), in the sense of Definition 62.1. With `n ≥ 2` bidders,
bidding `vᵢ` is strictly better than any other bid `x` against some profile of the others'
bids. -/
theorem exercise_18_3_1_strict (v : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (hvi : 0 ≤ v i)
    (x : NNReal) (hx : x ≠ (v i).toNNReal) :
    ∃ b : Fin (n + 2) → NNReal, Strict ((secondPriceAuction v).pref i)
      (update b i (v i).toNNReal) (update b i x) := by
  have hc : ((v i).toNNReal : ℝ) = v i := Real.coe_toNNReal _ hvi
  obtain ⟨j, hj⟩ := exists_ne i
  have hconst : ∀ c : NNReal, highestOtherBid (fun _ => c) i = c := fun c =>
    le_antisymm ((highestOtherBid_le_iff _ i c).mpr fun _ _ => le_rfl)
      (le_highestOtherBid (fun _ => c) hj)
  suffices ∃ b : Fin (n + 2) → NNReal,
      secondPriceU v (update b i x) i < secondPriceU v (update b i (v i).toNNReal) i by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb.le, not_le.mpr hb⟩
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · obtain ⟨c, hxc, hcw⟩ := exists_between hlt
    refine ⟨fun _ => c, ?_⟩
    have hlose : ¬IsWinner (update (fun _ => c) i x) i := by
      rw [isWinner_update_self_iff]
      rintro ⟨h1, -⟩
      exact absurd (h1 j hj) (not_le.mpr hxc)
    have hwin : IsWinner (update (fun _ => c) i (v i).toNNReal) i :=
      (isWinner_update_self_iff _ _ _).mpr ⟨fun _ _ => hcw.le, fun _ _ => hcw⟩
    rw [secondPriceU_of_not_isWinner hlose, secondPriceU_update_of_isWinner hwin, hconst]
    have : (c : ℝ) < v i := hc ▸ NNReal.coe_lt_coe.mpr hcw
    linarith
  · obtain ⟨c, hwc, hcx⟩ := exists_between hlt
    refine ⟨fun _ => c, ?_⟩
    have hwin : IsWinner (update (fun _ => c) i x) i :=
      (isWinner_update_self_iff _ _ _).mpr ⟨fun _ _ => hcx.le, fun _ _ => hcx⟩
    have hlose : ¬IsWinner (update (fun _ => c) i (v i).toNNReal) i := by
      rw [isWinner_update_self_iff]
      rintro ⟨h1, -⟩
      exact absurd (h1 j hj) (not_le.mpr hwc)
    rw [secondPriceU_of_not_isWinner hlose, secondPriceU_update_of_isWinner hwin, hconst]
    have : v i < (c : ℝ) := hc ▸ NNReal.coe_lt_coe.mpr hwc
    linarith

/-- **Exercise 18.3** (O&R, p. 18), one bidder. With `n = 1` the single bidder wins at price
`0` whatever he bids, so he is indifferent between bidding `v₁` and any bid `x`: against no
profile is bidding `v₁` strictly better. -/
theorem exercise_18_3_1_one_bidder_indifferent (v : Fin 1 → ℝ) (b : Fin 1 → NNReal)
    (x : NNReal) :
    ¬Strict ((secondPriceAuction v).pref 0) (update b 0 (v 0).toNNReal) (update b 0 x) := by
  have hpay : ∀ c : Fin 1 → NNReal, secondPriceU v c 0 = v 0 := by
    intro c
    have hw : IsWinner c 0 :=
      ⟨fun j => by rw [Subsingleton.elim j 0], fun j hj => (Fin.not_lt_zero j hj).elim⟩
    have hp : highestOtherBid c 0 = 0 :=
      le_antisymm ((highestOtherBid_le_iff c 0 0).mpr fun j hj =>
        absurd (Subsingleton.elim j 0) hj) zero_le
    rw [secondPriceU_of_isWinner hw, hp, NNReal.coe_zero, sub_zero]
  rintro ⟨-, h⟩
  apply h
  change secondPriceU v (update b 0 (v 0).toNNReal) 0 ≤ secondPriceU v (update b 0 x) 0
  rw [hpay, hpay]

/-- **Exercise 18.3** (O&R, p. 18). The Definition 62.1 form of `exercise_18_3_1_strict` fails
with a single bidder (`n = 1`): bidding `v₁` is weakly dominant (`exercise_18_3_1`) but not
strictly better than another bid against any profile (`v₁ = 0`, `x = 1`). -/
theorem exercise_18_3_1_strict_one_bidder_false :
    ¬∀ (v : Fin 1 → ℝ) (i : Fin 1), 0 ≤ v i → ∀ x : NNReal, x ≠ (v i).toNNReal →
      ∃ b : Fin 1 → NNReal, Strict ((secondPriceAuction v).pref i)
        (update b i (v i).toNNReal) (update b i x) := by
  intro h
  obtain ⟨b, hb⟩ := h (fun _ => 0) 0 le_rfl 1 (by simp)
  exact exercise_18_3_1_one_bidder_indifferent (fun _ => 0) b 1 hb

/-- **Exercise 18.3** (O&R, p. 18). With `n ≥ 2` bidders the second-price auction has an
("inefficient") Nash equilibrium in which the winner is not player 1: player 2 bids `v₁ + 1`
and everybody else bids `0`. -/
theorem exercise_18_3_2 {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v) :
    ∃ b : Fin (n + 2) → NNReal, (secondPriceAuction v).IsNashEquilibrium b ∧
      IsWinner b 1 ∧ ¬IsWinner b 0 := by
  set B : NNReal := (v 0).toNNReal + 1 with hB
  have hBv : (B : ℝ) = v 0 + 1 := by
    rw [hB, NNReal.coe_add, Real.coe_toNNReal _ (hv.2 0).le, NNReal.coe_one]
  have hBpos : 0 < B := add_pos_of_nonneg_of_pos zero_le one_pos
  set b : Fin (n + 2) → NNReal := update (fun _ => 0) 1 B with hb
  have hb1 : b 1 = B := update_self _ _ _
  have hbj : ∀ j, j ≠ 1 → b j = 0 := fun j hj => update_of_ne hj _ _
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fun h' => by simp at h'
  have hw : IsWinner b 1 := by
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hj : j = 1
      · rw [hj]
      · rw [hbj j hj]
        exact zero_le
    · rw [hbj j hj.ne, hb1]
      exact hBpos
  refine ⟨b, (secondPrice_isNash_iff (fun i => (hv.2 i).le) b).mpr fun i => ?_, hw,
    fun h0 => h10 (hw.unique h0)⟩
  by_cases hi : i = 1
  · subst hi
    have hp : highestOtherBid b 1 = 0 :=
      le_antisymm ((highestOtherBid_le_iff b 1 0).mpr fun j hj => (hbj j hj).le) zero_le
    rw [secondPriceU_of_isWinner hw, hp, NNReal.coe_zero]
    exact max_le le_rfl (by linarith [hv.2 1])
  · have hni : ¬IsWinner b i := fun h' => hi (h'.unique hw)
    rw [secondPriceU_of_not_isWinner hni]
    have hp : B ≤ highestOtherBid b i := hb1 ▸ le_highestOtherBid b (Ne.symm hi)
    have hp' : v 0 + 1 ≤ ((highestOtherBid b i : NNReal) : ℝ) := hBv ▸ NNReal.coe_le_coe.mpr hp
    have hvi : v i ≤ v 0 := hv.1.antitone (Fin.zero_le i)
    exact max_le (by linarith) le_rfl

/-! ### Example 18.4 and Exercise 18.5: a war of attrition -/

/-- **Example 18.4** (O&R, p. 18). The payoff of a player with value `vᵢ` who concedes at time
`s` when the other concedes at time `s'`: if he concedes first he loses `s`; if the other
concedes first he gets the object at time `s'`, `vᵢ - s'`; if they concede simultaneously the
object is split, `vᵢ / 2 - s`. -/
noncomputable def attritionU (vi s s' : ℝ) : ℝ :=
  if s < s' then -s else if s' < s then vi - s' else vi / 2 - s

/-- **Example 18.4** (O&R, p. 18). The war of attrition as a payoff game: two players (O&R's
players `1, 2` are `0, 1`) with values `v₁, v₂`, choosing concession times `tᵢ ∈ [0, ∞)`. -/
noncomputable def warOfAttritionPayoff (v : Fin 2 → ℝ) : NormalForm (Fin 2) fun _ => NNReal where
  payoff i t := if i = 0 then attritionU (v 0) (t 0) (t 1) else attritionU (v 1) (t 1) (t 0)

/-- **Exercise 18.5** (O&R, p. 18). The war of attrition as a strategic game. -/
noncomputable def warOfAttrition (v : Fin 2 → ℝ) : StrategicGame (Fin 2) fun _ => NNReal :=
  StrategicGame.ofPayoff (warOfAttritionPayoff v)

/-- The player who concedes first loses his concession time. -/
theorem attritionU_of_lt {vi s s' : ℝ} (h : s < s') : attritionU vi s s' = -s := by
  simp only [attritionU, h, ↓reduceIte]

/-- If the other player concedes first, at `s'`, the payoff is `vᵢ - s'`. -/
theorem attritionU_of_gt {vi s s' : ℝ} (h : s' < s) : attritionU vi s s' = vi - s' := by
  simp only [attritionU, not_lt.mpr h.le, h, ↓reduceIte]

/-- Simultaneous concession at `s` splits the object: `vᵢ / 2 - s`. -/
theorem attritionU_self (vi s : ℝ) : attritionU vi s s = vi / 2 - s := by
  simp [attritionU]

/-- Player 1's payoff at `(t₁, t₂)`. -/
@[simp] theorem warOfAttritionPayoff_zero (v : Fin 2 → ℝ) (x y : NNReal) :
    (warOfAttritionPayoff v).payoff 0 (prof2 x y) = attritionU (v 0) x y := rfl

/-- Player 2's payoff at `(t₁, t₂)`. -/
@[simp] theorem warOfAttritionPayoff_one (v : Fin 2 → ℝ) (x y : NNReal) :
    (warOfAttritionPayoff v).payoff 1 (prof2 x y) = attritionU (v 1) y x := rfl

/-- **Example 18.4** (O&R, p. 18). The payoffs: if player 1 concedes first, at `t₁ < t₂`, he
gets `-t₁` and player 2 gets `v₂ - t₁` (and symmetrically); if both concede at `t` each gets
`vᵢ / 2 - t`. -/
theorem example_18_4 (v : Fin 2 → ℝ) (x y : NNReal) :
    ((x : ℝ) < y → (warOfAttritionPayoff v).payoff 0 (prof2 x y) = -x ∧
        (warOfAttritionPayoff v).payoff 1 (prof2 x y) = v 1 - x) ∧
      ((y : ℝ) < x → (warOfAttritionPayoff v).payoff 0 (prof2 x y) = v 0 - y ∧
        (warOfAttritionPayoff v).payoff 1 (prof2 x y) = -y) ∧
      (x = y → (warOfAttritionPayoff v).payoff 0 (prof2 x y) = v 0 / 2 - x ∧
        (warOfAttritionPayoff v).payoff 1 (prof2 x y) = v 1 / 2 - y) := by
  simp only [warOfAttritionPayoff_zero, warOfAttritionPayoff_one]
  refine ⟨fun h => ⟨attritionU_of_lt h, attritionU_of_gt h⟩,
    fun h => ⟨attritionU_of_gt h, attritionU_of_lt h⟩, ?_⟩
  rintro rfl
  exact ⟨attritionU_self _ _, attritionU_self _ _⟩

/-- **Exercise 18.5** (O&R, p. 18). The war of attrition is a strategic game whose preferences
are represented by the payoffs of Example 18.4. -/
theorem exercise_18_5_1 (v : Fin 2 → ℝ) :
    (warOfAttrition v).IsPayoffRep (warOfAttritionPayoff v).payoff :=
  StrategicGame.ofPayoff_isPayoffRep _

/-- Best responses in the war of attrition: against a concession time `s'`, the time `s` is
optimal for a player with value `vᵢ > 0` iff he outlasts the other at a time `s'` not exceeding
his value, or concedes at once when `s' ≥ vᵢ`. -/
theorem attritionU_best_iff {vi : ℝ} (hv : 0 < vi) (s s' : NNReal) :
    (∀ r : NNReal, attritionU vi r s' ≤ attritionU vi s s') ↔
      (s' < s ∧ (s' : ℝ) ≤ vi) ∨ (s = 0 ∧ vi ≤ s') := by
  have hs := s.coe_nonneg
  have hs' := s'.coe_nonneg
  constructor
  · intro h
    have h0 := h 0
    have h1 := h (s' + 1)
    rw [NNReal.coe_add, NNReal.coe_one, attritionU_of_gt (by linarith)] at h1
    rw [NNReal.coe_zero] at h0
    rcases lt_trichotomy (s : ℝ) s' with hlt | heq | hgt
    · rw [attritionU_of_lt hlt] at h0 h1
      rw [attritionU_of_lt (by linarith)] at h0
      right
      refine ⟨?_, by linarith⟩
      have : (s : ℝ) = 0 := by linarith
      exact NNReal.coe_eq_zero.mp this
    · rw [heq, attritionU_self] at h1
      linarith
    · rw [attritionU_of_gt hgt] at h0 h1
      left
      refine ⟨NNReal.coe_lt_coe.mp hgt, ?_⟩
      rcases hs'.lt_or_eq with hpos | hzero
      · rw [attritionU_of_lt hpos] at h0
        linarith
      · rw [← hzero]
        exact hv.le
  · rintro (⟨hlt, hle⟩ | ⟨rfl, hle⟩) r
    · rw [attritionU_of_gt (NNReal.coe_lt_coe.mpr hlt)]
      rcases lt_trichotomy (r : ℝ) s' with h | h | h
      · rw [attritionU_of_lt h]
        linarith [r.coe_nonneg]
      · rw [h, attritionU_self]
        linarith
      · rw [attritionU_of_gt h]
    · have hpos : (0 : ℝ) < s' := lt_of_lt_of_le hv hle
      rw [NNReal.coe_zero, attritionU_of_lt hpos]
      rcases lt_trichotomy (r : ℝ) s' with h | h | h
      · rw [attritionU_of_lt h]
        linarith [r.coe_nonneg]
      · rw [h, attritionU_self]
        linarith
      · rw [attritionU_of_gt h]
        linarith

/-- **Exercise 18.5** (O&R, p. 18). `(t₁, t₂)` is a Nash equilibrium of the war of attrition
iff player 1 concedes at once and `t₂ ≥ v₁`, or player 2 concedes at once and `t₁ ≥ v₂`. -/
theorem warOfAttrition_isNash_prof2_iff {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) (x y : NNReal) :
    (warOfAttrition v).IsNashEquilibrium (prof2 x y) ↔
      (x = 0 ∧ v 0 ≤ y) ∨ (y = 0 ∧ v 1 ≤ x) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  change ((∀ x' : NNReal, attritionU (v 0) x' y ≤ attritionU (v 0) x y) ∧
    ∀ y' : NNReal, attritionU (v 1) y' x ≤ attritionU (v 1) y x) ↔ _
  rw [attritionU_best_iff (hv 0), attritionU_best_iff (hv 1)]
  constructor
  · rintro ⟨⟨hyx, -⟩ | h0, ⟨hxy, -⟩ | h1⟩
    · exact absurd hyx (not_lt.mpr hxy.le)
    · exact Or.inr h1
    · exact Or.inl h0
    · exact Or.inl h0
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · have hy : (0 : ℝ) < y := lt_of_lt_of_le (hv 0) h
      refine ⟨Or.inr ⟨rfl, h⟩, Or.inl ⟨NNReal.coe_pos.mp hy, ?_⟩⟩
      rw [NNReal.coe_zero]
      exact (hv 1).le
    · have hx : (0 : ℝ) < x := lt_of_lt_of_le (hv 1) h
      refine ⟨Or.inl ⟨NNReal.coe_pos.mp hx, ?_⟩, Or.inr ⟨rfl, h⟩⟩
      rw [NNReal.coe_zero]
      exact (hv 0).le

/-- **Exercise 18.5** (O&R, p. 18). The set of Nash equilibria of the war of attrition is
`{(0, t₂) : t₂ ≥ v₁} ∪ {(t₁, 0) : t₁ ≥ v₂}`. -/
theorem exercise_18_5_2_set {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) :
    {t | (warOfAttrition v).IsNashEquilibrium t} =
      {t | t 0 = 0 ∧ v 0 ≤ t 1} ∪ {t | t 1 = 0 ∧ v 1 ≤ t 0} := by
  ext t
  have := warOfAttrition_isNash_prof2_iff hv (t 0) (t 1)
  rw [← eq_prof2 t] at this
  exact this

/-- **Exercise 18.5** (O&R, p. 18). In every Nash equilibrium of the war of attrition one of
the players concedes immediately. -/
theorem exercise_18_5_2 {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) {t : Profile fun _ : Fin 2 => NNReal}
    (h : (warOfAttrition v).IsNashEquilibrium t) : t 0 = 0 ∨ t 1 = 0 := by
  have h' : t ∈ {t | (warOfAttrition v).IsNashEquilibrium t} := h
  rw [exercise_18_5_2_set hv] at h'
  rcases h' with h' | h'
  · exact Or.inl h'.1
  · exact Or.inr h'.1

/-- **Exercise 18.5** (O&R, p. 18). Simultaneous concession is never an equilibrium; in
particular `(0, 0)` is not. -/
theorem exercise_18_5_no_tie {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) (s : NNReal) :
    ¬(warOfAttrition v).IsNashEquilibrium (prof2 s s) := by
  rw [warOfAttrition_isNash_prof2_iff hv]
  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
  · rw [NNReal.coe_zero] at h
    linarith [hv 0]
  · rw [NNReal.coe_zero] at h
    linarith [hv 1]

/-- An instance of Exercise 18.5: with values `v₁ = v₂ = 1`, `(0, 1)` is a Nash equilibrium. -/
theorem exercise_18_5_example :
    (warOfAttrition fun _ => 1).IsNashEquilibrium (prof2 (0 : NNReal) (1 : NNReal)) :=
  (warOfAttrition_isNash_prof2_iff (fun _ => one_pos) 0 1).mpr
    (Or.inl ⟨rfl, by rw [NNReal.coe_one]⟩)

end OR.StrategicGames
