/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Ex post equilibria of a second-price auction with common values

Problem 9.6(b) of Börgers, *An Introduction to the Theory of Mechanism Design* (p. 163). Two agents
observe signals `x` and `y`; the object is worth `x + y` to both. In a second-price auction with
minimum bid zero the higher bid wins and pays the lower bid. A tie is broken by a lottery in which
the bidder wins with a fixed probability `ρ` strictly between zero and one.

* `expost_auction_iff`: a pair of bidding strategies is an ex post equilibrium if and only if for
  every pair of signals the common value lies between the two bids.
* `problem_9_b`: all ex post equilibria for arbitrary sets of signals. With `φ x = b₁ x - x` and
  `ψ y = b₂ y - y` the condition is that `ψ` is a generalised inverse of `φ`.
* `problem_9_b_interval`: for signals in `[0, 1]` a strategy `b₁` is part of an equilibrium if and
  only if `φ`, truncated to `[0, 1]`, is increasing; `problem_9_b_reply` lists all replies `b₂`.
* `problem_9_b_symmetric`: the only symmetric equilibrium is to bid twice the own signal;
  `problem_9_b_linear` and `problem_9_b_degenerate` give other equilibria.
-/

namespace Borgers.VotingInterdependence

/-- The payoff of a bidder in the second-price auction for an object of value `v`: `b` is the own
bid, `b'` the bid of the other agent and `ρ` the probability to win a tie. -/
noncomputable def expostAuctionPayoff (ρ v b b' : ℝ) : ℝ :=
  if b' < b then v - b' else if b < b' then 0 else ρ * (v - b')

/-- Ex post equilibrium of the second-price auction with minimum bid zero for signals in `X` and
`Y`: bids are nonnegative, and for every pair of signals the bid of each agent is optimal among all
nonnegative bids given the bid of the other agent. -/
def IsExPostAuctionEquilibrium (ρ : ℝ) (X Y : Set ℝ) (b₁ b₂ : ℝ → ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ b₁ x) ∧ (∀ y ∈ Y, 0 ≤ b₂ y) ∧ ∀ x ∈ X, ∀ y ∈ Y, ∀ d, 0 ≤ d →
    expostAuctionPayoff ρ (x + y) d (b₂ y) ≤ expostAuctionPayoff ρ (x + y) (b₁ x) (b₂ y) ∧
    expostAuctionPayoff (1 - ρ) (x + y) d (b₁ x) ≤
      expostAuctionPayoff (1 - ρ) (x + y) (b₂ y) (b₁ x)

/-- A nonnegative bid `b` is optimal against `b'` if and only if it wins when the value is above
`b'` and loses when the value is below `b'`. -/
theorem expost_auction_best {ρ v b b' : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hv : 0 ≤ v) :
    (∀ d, 0 ≤ d → expostAuctionPayoff ρ v d b' ≤ expostAuctionPayoff ρ v b b') ↔
      (b' < v → b' < b) ∧ (v < b' → b < b') := by
  unfold expostAuctionPayoff
  constructor
  · intro h
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · by_contra hb
      have h2 := h (max 0 (b' + 1)) (le_max_left _ _)
      have h3 : b' < max 0 (b' + 1) := lt_max_of_lt_right (by linarith)
      simp only [h3, hb, ↓reduceIte] at h2
      split_ifs at h2
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hlt)]
    · by_contra hb
      have h2 := h 0 le_rfl
      have h3 : ¬ b' < 0 := by linarith
      have h4 : (0 : ℝ) < b' := by linarith
      simp only [h3, h4, hb, ↓reduceIte] at h2
      split_ifs at h2
      · linarith
      · nlinarith [mul_pos h0 (sub_pos.2 hlt)]
  · rintro ⟨h2, h3⟩ d -
    rcases lt_trichotomy b' v with h | rfl | h
    · have h4 := h2 h
      simp only [h4, ↓reduceIte]
      split_ifs
      · linarith
      · linarith
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h)]
    · split_ifs <;> simp
    · have h4 := h3 h
      simp only [h4, h4.asymm, ↓reduceIte]
      split_ifs
      · linarith
      · linarith
      · nlinarith [mul_pos h0 (sub_pos.2 h)]

/-- **Problem 9.6(b)**, first step: bidding strategies form an ex post equilibrium if and only if
for every pair of signals the common value lies between the lower and the higher bid. -/
theorem expost_auction_iff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {X Y : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y) (b₁ b₂ : ℝ → ℝ) :
    IsExPostAuctionEquilibrium ρ X Y b₁ b₂ ↔
      (∀ x ∈ X, 0 ≤ b₁ x) ∧ (∀ y ∈ Y, 0 ≤ b₂ y) ∧ ∀ x ∈ X, ∀ y ∈ Y,
        min (b₁ x) (b₂ y) ≤ x + y ∧ x + y ≤ max (b₁ x) (b₂ y) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
  have hv : 0 ≤ x + y := add_nonneg (hX x hx) (hY y hy)
  have e : (∀ d, 0 ≤ d →
      expostAuctionPayoff ρ (x + y) d (b₂ y) ≤ expostAuctionPayoff ρ (x + y) (b₁ x) (b₂ y) ∧
      expostAuctionPayoff (1 - ρ) (x + y) d (b₁ x) ≤
        expostAuctionPayoff (1 - ρ) (x + y) (b₂ y) (b₁ x)) ↔
      ((b₂ y < x + y → b₂ y < b₁ x) ∧ (x + y < b₂ y → b₁ x < b₂ y)) ∧
      ((b₁ x < x + y → b₁ x < b₂ y) ∧ (x + y < b₁ x → b₂ y < b₁ x)) := by
    rw [← expost_auction_best h0 h1 hv, ← expost_auction_best (sub_pos.2 h1) (by linarith) hv]
    exact ⟨fun h => ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩,
      fun h d hd => ⟨h.1 d hd, h.2 d hd⟩⟩
  rw [e, min_le_iff, le_max_iff]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4, h5⟩
    constructor
    · by_contra h
      rw [not_or, not_le, not_le] at h
      exact absurd (h3 h.2) (h5 h.1).asymm
    · by_contra h
      rw [not_or, not_le, not_le] at h
      exact absurd (h2 h.2) (h4 h.1).asymm
  · rintro ⟨h2, h3⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
    · exact h.trans_le (h3.resolve_right (not_le.2 h))
    · exact (h2.resolve_right (not_le.2 h)).trans_lt h
    · exact h.trans_le (h3.resolve_left (not_le.2 h))
    · exact (h2.resolve_left (not_le.2 h)).trans_lt h

/-- **Problem 9.6(b)** (Börgers, p. 163): all ex post equilibria, for arbitrary sets of nonnegative
signals. Nonnegative strategies form an equilibrium if and only if, for all signals `x` and `y`,
`y < b₁ x - x` implies `b₂ y - y ≤ x` and `b₁ x - x < y` implies `x ≤ b₂ y - y`: the function
`b₂ y - y` is a generalised inverse of the function `b₁ x - x`. -/
theorem problem_9_b {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {X Y : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y) (b₁ b₂ : ℝ → ℝ) :
    IsExPostAuctionEquilibrium ρ X Y b₁ b₂ ↔
      (∀ x ∈ X, 0 ≤ b₁ x) ∧ (∀ y ∈ Y, 0 ≤ b₂ y) ∧ ∀ x ∈ X, ∀ y ∈ Y,
        (y < b₁ x - x → b₂ y - y ≤ x) ∧ (b₁ x - x < y → x ≤ b₂ y - y) := by
  rw [expost_auction_iff h0 h1 hX hY]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  rw [min_le_iff, le_max_iff]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h2 with h2 | h2 <;> linarith
    · rcases h3 with h3 | h3 <;> linarith
  · rintro ⟨h2, h3⟩
    constructor
    · by_contra h
      rw [not_or, not_le, not_le] at h
      linarith [h2 (by linarith), h.2]
    · by_contra h
      rw [not_or, not_le, not_le] at h
      linarith [h3 (by linarith), h.2]

/-- **Problem 9.6(b)**, the equilibrium replies for signals in `[0, 1]`: given a nonnegative `b₁`,
the strategies `b₂` which form an equilibrium with it are those for which `b₂ y - y` is an upper
bound of the signals `x` with `b₁ x - x < y` and a lower bound of those with `y < b₁ x - x`. -/
theorem problem_9_b_reply {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (b₁ b₂ : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b₁ x) :
    IsExPostAuctionEquilibrium ρ (Set.Icc 0 1) (Set.Icc 0 1) b₁ b₂ ↔
      ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b₂ y ∧
        b₂ y - y ∈ upperBounds {x ∈ Set.Icc (0 : ℝ) 1 | b₁ x - x < y} ∧
        b₂ y - y ∈ lowerBounds {x ∈ Set.Icc (0 : ℝ) 1 | y < b₁ x - x} := by
  rw [problem_9_b h0 h1 (fun x hx => hx.1) (fun y hy => hy.1)]
  constructor
  · rintro ⟨-, h2, h3⟩ y hy
    exact ⟨h2 y hy, fun x hx => (h3 x hx.1 y hy).2 hx.2, fun x hx => (h3 x hx.1 y hy).1 hx.2⟩
  · intro h
    exact ⟨hb, fun y hy => (h y hy).1, fun x hx y hy =>
      ⟨fun h' => (h y hy).2.2 ⟨hx, h'⟩, fun h' => (h y hy).2.1 ⟨hx, h'⟩⟩⟩

/-- **Problem 9.6(b)**, the equilibrium strategies for signals in `[0, 1]`: a nonnegative strategy
`b₁` is part of an ex post equilibrium if and only if the function `b₁ x - x`, truncated to
`[0, 1]`, is increasing. -/
theorem problem_9_b_interval {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (b₁ : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b₁ x) :
    (∃ b₂, IsExPostAuctionEquilibrium ρ (Set.Icc 0 1) (Set.Icc 0 1) b₁ b₂) ↔
      MonotoneOn (fun x => max 0 (min 1 (b₁ x - x))) (Set.Icc 0 1) := by
  constructor
  · rintro ⟨b₂, h⟩ x hx x' hx' hxx
    rcases hxx.eq_or_lt with rfl | hlt
    · exact le_rfl
    by_contra hc
    rw [not_le] at hc
    obtain ⟨y, hy1, hy2⟩ := exists_between hc
    have hy0 : 0 < y := (le_max_left _ _).trans_lt hy1
    have hy3 : b₁ x' - x' < y ∨ 1 < y := by
      have := (le_max_right _ _).trans_lt hy1
      rcases min_lt_iff.1 this with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hy4 : y < 1 ∧ y < b₁ x - x := by
      rcases lt_max_iff.1 hy2 with h | h
      · exact absurd h hy0.asymm
      · exact lt_min_iff.1 h
    have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0.le, hy4.1.le⟩
    have h2 := ((problem_9_b h0 h1 (fun x hx => hx.1) (fun y hy => hy.1) b₁ b₂).1 h).2.2
    have h3 := (h2 x hx y hyI).1 hy4.2
    have h4 := (h2 x' hx' y hyI).2 (hy3.resolve_right hy4.1.asymm)
    linarith
  · intro hm
    refine ⟨fun y => y + sSup (insert 0 {x ∈ Set.Icc (0 : ℝ) 1 | b₁ x - x < y}), ?_⟩
    have hbdd : ∀ y, BddAbove (insert 0 {x ∈ Set.Icc (0 : ℝ) 1 | b₁ x - x < y}) := by
      refine fun y => ⟨1, ?_⟩
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.2
    refine (problem_9_b_reply h0 h1 b₁ _ hb).2 fun y hy => ⟨?_, ?_, ?_⟩
    · exact add_nonneg hy.1 (le_csSup (hbdd y) (Set.mem_insert _ _))
    · intro x hx
      rw [add_sub_cancel_left]
      exact le_csSup (hbdd y) (Set.mem_insert_of_mem _ hx)
    · intro x hx
      rw [add_sub_cancel_left]
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro x' (rfl | hx')
      · exact hx.1.1
      · by_contra hlt
        rw [not_le] at hlt
        have h2 := hm hx.1 hx'.1 hlt.le
        have h3 : max 0 (min 1 (b₁ x' - x')) ≤ y :=
          max_le hy.1 ((min_le_right _ _).trans hx'.2.le)
        have h4 := (le_max_right _ _).trans (h2.trans h3)
        rcases min_le_iff.1 h4 with h5 | h5
        · have h6 : y = 1 := le_antisymm hy.2 h5
          have h7 : max 0 (min 1 (b₁ x' - x')) < y := by
            refine max_lt (by linarith) ?_
            exact (min_le_right _ _).trans_lt hx'.2
          have h8 : y ≤ max 0 (min 1 (b₁ x - x)) :=
            le_max_of_le_right (le_min h6.le hx.2.le)
          exact absurd (h8.trans h2) (not_le.2 h7)
        · exact absurd hx.2 (not_lt.2 h5)

/-- **Problem 9.6(b)**, symmetric equilibria: with a common set of signals the only strategy which
forms an ex post equilibrium with itself is to bid twice the own signal. -/
theorem problem_9_b_symmetric {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {X : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (b : ℝ → ℝ) :
    IsExPostAuctionEquilibrium ρ X X b b ↔ ∀ x ∈ X, b x = 2 * x := by
  rw [expost_auction_iff h0 h1 hX hX]
  constructor
  · rintro ⟨-, -, h⟩ x hx
    have h2 := h x hx x hx
    rw [min_self, max_self] at h2
    linarith [h2.1, h2.2]
  · intro h
    have hnn : ∀ x ∈ X, 0 ≤ b x := fun x hx => by
      rw [h x hx]
      linarith [hX x hx]
    refine ⟨hnn, hnn, fun x hx y hy => ?_⟩
    rw [h x hx, h y hy, min_le_iff, le_max_iff]
    constructor
    · rcases le_total x y with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases le_total x y with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

/-- **Problem 9.6(b)**, a family of asymmetric equilibria: for every `l > 0` the strategies
`(1 + l) x` and `(1 + 1 / l) y` form an ex post equilibrium. -/
theorem problem_9_b_linear {ρ l : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hl : 0 < l) {X Y : Set ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hY : ∀ y ∈ Y, 0 ≤ y) :
    IsExPostAuctionEquilibrium ρ X Y (fun x => (1 + l) * x) (fun y => (1 + 1 / l) * y) := by
  refine (problem_9_b h0 h1 hX hY _ _).2 ⟨fun x hx => ?_, fun y hy => ?_, fun x _ y _ => ?_⟩
  · have := hX x hx
    positivity
  · have := hY y hy
    positivity
  · have e : (1 + 1 / l) * y - y = y / l := by ring
    have e' : (1 + l) * x - x = x * l := by ring
    rw [e, e', div_le_iff₀ hl, le_div_iff₀ hl]
    exact ⟨le_of_lt, le_of_lt⟩

/-- **Problem 9.6(b)**, degenerate equilibria: agent 1 bids at least the highest possible value and
agent 2 bids zero, for signals in `[0, 1]`. Agent 1 always gets the object for free. -/
theorem problem_9_b_degenerate {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (b₁ : ℝ → ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, x + 1 ≤ b₁ x) :
    IsExPostAuctionEquilibrium ρ (Set.Icc 0 1) (Set.Icc 0 1) b₁ (fun _ => 0) := by
  refine (problem_9_b h0 h1 (fun x hx => hx.1) (fun y hy => hy.1) _ _).2
    ⟨fun x hx => ?_, fun _ _ => le_rfl, fun x hx y hy => ⟨fun _ => ?_, fun h => ?_⟩⟩
  · linarith [hb x hx, hx.1]
  · linarith [hx.1, hy.1]
  · linarith [hb x hx, hy.2]

end Borgers.VotingInterdependence
