/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantExamples.TradeDominant

/-!
# Problem (e) of Chapter 4: the higher of two named values

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.6, Problem (e) (p. 94).

Buyer and seller name their values. The agent with the higher value gets the good and pays the lower
of the two values to the other agent. If the values are equal, a randomly chosen agent gets the good
and pays his or her own value. In particular a seller who keeps the good pays the buyer.

* `namingTrade κ` is the mechanism if in the case of a draw the buyer is chosen with probability
  `κ`: `κ = 1/2` is the mechanism of the problem, `κ = 1` and `κ = 0` are the two outcomes of the
  random choice (`namingTrade_average`).
* `problem_4_e`: the budget is exactly balanced at every type vector. The mechanism is not dominant
  strategy incentive-compatible, for any nondegenerate intervals of types: the agent who does not
  get the good receives the value that he or she has named, and gains by naming a higher one
  (`problem_4_e_seller_gain`, `problem_4_e_buyer_gain`). It is not ex post individually rational
  either, unless the buyer's types are above the seller's: a seller with `θ_S > θ_B > 0` pays for
  the good that she owns. The buyer's constraint holds.
-/

namespace Borgers.DominantExamples

open Borgers.BayesianExamples (TradeMechanism)

variable {lo hi : Fin 2 → ℝ}

/-- The mechanism of Problem (e), if a draw is decided in favour of the buyer with probability `κ`.
The buyer gets the good with probability `q`; the winner pays the lower value `min {θ_S, θ_B}` to
the other agent, so that the expected transfer from the buyer to the seller is
`q min {θ_S, θ_B} - (1 - q) min {θ_S, θ_B}`. -/
noncomputable def namingTrade (κ : ℝ) : TradeMechanism where
  q θ := if θ 0 < θ 1 then 1 else if θ 1 < θ 0 then 0 else κ
  tS θ := if θ 0 < θ 1 then θ 0 else if θ 1 < θ 0 then -θ 1 else κ * θ 0 - (1 - κ) * θ 0
  tB θ := if θ 0 < θ 1 then θ 0 else if θ 1 < θ 0 then -θ 1 else κ * θ 1 - (1 - κ) * θ 1

theorem namingTrade_buyer (κ : ℝ) {θ : Fin 2 → ℝ} (h : θ 0 < θ 1) :
    (namingTrade κ).q θ = 1 ∧ (namingTrade κ).tS θ = θ 0 ∧ (namingTrade κ).tB θ = θ 0 := by
  simp [namingTrade, h]

theorem namingTrade_seller (κ : ℝ) {θ : Fin 2 → ℝ} (h : θ 1 < θ 0) :
    (namingTrade κ).q θ = 0 ∧ (namingTrade κ).tS θ = -θ 1 ∧ (namingTrade κ).tB θ = -θ 1 := by
  simp [namingTrade, h, h.not_gt]

theorem namingTrade_draw (κ : ℝ) {θ : Fin 2 → ℝ} (h : θ 0 = θ 1) : (namingTrade κ).q θ = κ ∧
    (namingTrade κ).tS θ = (2 * κ - 1) * θ 1 ∧ (namingTrade κ).tB θ = (2 * κ - 1) * θ 1 := by
  simp only [namingTrade, h, lt_irrefl, ↓reduceIte, true_and]
  constructor <;> ring

/-- The mechanism for the probability `κ` is the average of the two mechanisms in which a draw is
decided in favour of the buyer, or of the seller. -/
theorem namingTrade_average (κ : ℝ) (θ : Fin 2 → ℝ) :
    (namingTrade κ).q θ = κ * (namingTrade 1).q θ + (1 - κ) * (namingTrade 0).q θ ∧
      (namingTrade κ).tS θ = κ * (namingTrade 1).tS θ + (1 - κ) * (namingTrade 0).tS θ ∧
      (namingTrade κ).tB θ = κ * (namingTrade 1).tB θ + (1 - κ) * (namingTrade 0).tB θ := by
  have e := fun κ => @namingTrade_buyer κ θ
  have e' := fun κ => @namingTrade_seller κ θ
  have e'' := fun κ => @namingTrade_draw κ θ
  rcases lt_trichotomy (θ 0) (θ 1) with h | h | h
  · rw [(e κ h).1, (e κ h).2.1, (e κ h).2.2, (e 1 h).1, (e 1 h).2.1, (e 1 h).2.2, (e 0 h).1,
      (e 0 h).2.1, (e 0 h).2.2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [(e'' κ h).1, (e'' κ h).2.1, (e'' κ h).2.2, (e'' 1 h).1, (e'' 1 h).2.1, (e'' 1 h).2.2,
      (e'' 0 h).1, (e'' 0 h).2.1, (e'' 0 h).2.2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [(e' κ h).1, (e' κ h).2.1, (e' κ h).2.2, (e' 1 h).1, (e' 1 h).2.1, (e' 1 h).2.2, (e' 0 h).1,
      (e' 0 h).2.1, (e' 0 h).2.2]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Problem (e), exact budget balance (Börgers, p. 94): it holds at all pairs of named values,
whatever the outcome of a draw. -/
theorem problem_4_e_balanced (lo hi : Fin 2 → ℝ) (κ : ℝ) :
    IsExactlyBalanced lo hi (namingTrade κ).toDirect fun _ => 0 := by
  refine isBalanced_trade_iff.2 fun θ _ => ?_
  rcases lt_trichotomy (θ 0) (θ 1) with h | h | h
  · rw [(namingTrade_buyer κ h).2.1, (namingTrade_buyer κ h).2.2]
  · rw [(namingTrade_draw κ h).2.1, (namingTrade_draw κ h).2.2]
  · rw [(namingTrade_seller κ h).2.1, (namingTrade_seller κ h).2.2]

/-- Problem (e), the seller's incentives: if the buyer names `b`, a seller with value `x < b` sells
the good at the price that she names herself. If she names `z` with `x < z < b` instead of `x`, she
gains `z - x`. -/
theorem problem_4_e_seller_gain (κ : ℝ) {x z b : ℝ} (h1 : x < z) (h2 : z < b) :
    (namingTrade κ).tS ![z, b] + (1 - (namingTrade κ).q ![z, b]) * x =
      (namingTrade κ).tS ![x, b] + (1 - (namingTrade κ).q ![x, b]) * x + (z - x) := by
  obtain ⟨a1, a2, -⟩ := namingTrade_buyer κ (θ := ![z, b]) (by simpa using h2)
  obtain ⟨b1, b2, -⟩ := namingTrade_buyer κ (θ := ![x, b]) (by simpa using h1.trans h2)
  rw [a1, a2, b1, b2]
  simp only [Matrix.cons_val_zero]
  ring

/-- Problem (e), the buyer's incentives: if the seller names `s`, a buyer with value `x < s`
receives the value that he names himself. If he names `z` with `x < z < s` instead of `x`, he gains
`z - x`. -/
theorem problem_4_e_buyer_gain (κ : ℝ) {x z s : ℝ} (h1 : x < z) (h2 : z < s) :
    x * (namingTrade κ).q ![s, z] - (namingTrade κ).tB ![s, z] =
      x * (namingTrade κ).q ![s, x] - (namingTrade κ).tB ![s, x] + (z - x) := by
  obtain ⟨a1, -, a2⟩ := namingTrade_seller κ (θ := ![s, z]) (by simpa using h2)
  obtain ⟨b1, -, b2⟩ := namingTrade_seller κ (θ := ![s, x]) (by simpa using h1.trans h2)
  rw [a1, a2, b1, b2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Problem (e), dominant strategies (Börgers, p. 94): the mechanism is not dominant strategy
incentive-compatible, for any intervals of types with more than one element and any treatment of
draws. If the intervals overlap, both agents have type vectors at which they gain by a false
report. -/
theorem problem_4_e_not_dsic (h0 : lo 0 < hi 0) (h1 : lo 1 < hi 1) (κ : ℝ) :
    ¬IsDSIC lo hi (namingTrade κ).toDirect := by
  intro h
  obtain ⟨i0, i1⟩ := isDSIC_trade_iff.1 h
  rcases lt_or_ge (lo 0) (hi 1) with h2 | h2
  · obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min h0 h2)
    have hz3 := hz2.trans_le (min_le_left _ _)
    have hz4 := hz2.trans_le (min_le_right _ _)
    have := i0 (hi 1) ⟨h1.le, le_rfl⟩ (lo 0) ⟨le_rfl, h0.le⟩ z ⟨hz1.le, hz3.le⟩
    rw [problem_4_e_seller_gain κ hz1 hz4] at this
    linarith
  · obtain ⟨z, hz1, hz2⟩ := exists_between h1
    have := i1 (hi 0) ⟨h0.le, le_rfl⟩ (lo 1) ⟨le_rfl, h1.le⟩ z ⟨hz1.le, hz2.le⟩
    rw [problem_4_e_buyer_gain κ hz1 (hz2.trans (h2.trans_lt h0))] at this
    linarith

/-- Problem (e), the utilities from participation: for the seller, over the value of keeping the
good, `0` if she sells and `-θ_B` if she does not; for the buyer `θ_B - θ_S` if he buys and `θ_B` if
he does not. In a draw they are `-(1 - κ) θ_B` and `(1 - κ) θ_B`. -/
theorem problem_4_e_utilities (κ : ℝ) (θ : Fin 2 → ℝ) :
    (θ 0 < θ 1 → (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ = 0 ∧
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ = θ 1 - θ 0) ∧
    (θ 1 < θ 0 → (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ = -θ 1 ∧
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ = θ 1) ∧
    (θ 0 = θ 1 → (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ = -((1 - κ) * θ 1) ∧
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ = (1 - κ) * θ 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := namingTrade_buyer κ h
    rw [a1, a2, a3]
    constructor <;> ring
  · obtain ⟨a1, a2, a3⟩ := namingTrade_seller κ h
    rw [a1, a2, a3]
    constructor <;> ring
  · obtain ⟨a1, a2, a3⟩ := namingTrade_draw κ h
    rw [a1, a2, a3, h]
    constructor <;> ring

/-- Problem (e), individual rationality (Börgers, p. 94), for nonnegative values: the buyer never
loses by participation, but the seller's constraint is violated whenever `θ_S > θ_B > 0`. So the
mechanism is not ex post individually rational if `lo_B < hi_S`. If `hi_S < lo_B`, so that the buyer
always gets the good, it is. -/
theorem problem_4_e_rationality (hlo : ∀ i, 0 ≤ lo i) (hl : ∀ i, lo i < hi i) {κ : ℝ}
    (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    (∀ θ, IsTypeProfile lo hi θ → 0 ≤ expostUtility (namingTrade κ).toDirect θ 1) ∧
      (∀ θ, IsTypeProfile lo hi θ → θ 1 < θ 0 → 0 < θ 1 →
        expostUtility (namingTrade κ).toDirect θ 0 < 0) ∧
      (lo 1 < hi 0 → ¬IsExPostIR lo hi (namingTrade κ).toDirect) ∧
      (hi 0 < lo 1 → IsExPostIR lo hi (namingTrade κ).toDirect) := by
  have hS : ∀ θ : Fin 2 → ℝ, expostUtility (namingTrade κ).toDirect θ 0 =
      (namingTrade κ).tS θ - θ 0 * (namingTrade κ).q θ := fun θ => by
    rw [(trade_expostUtility _ θ).1]; ring
  have hB : ∀ θ : Fin 2 → ℝ, expostUtility (namingTrade κ).toDirect θ 1 =
      θ 1 * (namingTrade κ).q θ - (namingTrade κ).tB θ := fun θ => (trade_expostUtility _ θ).2
  have b1 : ∀ θ, IsTypeProfile lo hi θ → 0 ≤ expostUtility (namingTrade κ).toDirect θ 1 := by
    intro θ hθ
    have h0 : 0 ≤ θ 1 := (hlo 1).trans (hθ 1).1
    obtain ⟨a1, a2, a3⟩ := problem_4_e_utilities κ θ
    rw [hB]
    rcases lt_trichotomy (θ 0) (θ 1) with h | h | h
    · rw [(a1 h).2]; linarith
    · rw [(a3 h).2]; exact mul_nonneg (sub_nonneg.2 hκ.2) h0
    · rw [(a2 h).2]; exact h0
  have b2 : ∀ θ, IsTypeProfile lo hi θ → θ 1 < θ 0 → 0 < θ 1 →
      expostUtility (namingTrade κ).toDirect θ 0 < 0 := fun θ _ h h0 => by
    rw [hS, ((problem_4_e_utilities κ θ).2.1 h).1]; linarith
  refine ⟨b1, b2, fun h h' => ?_, fun h θ hθ => Fin.forall_fin_two.2 ⟨?_, b1 θ hθ⟩⟩
  · obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min h (hl 1))
    have hp : IsTypeProfile lo hi ![hi 0, b] := trade_isTypeProfile_mk.2
      ⟨⟨(hl 0).le, le_rfl⟩, ⟨hb1.le, (hb2.trans_le (min_le_right _ _)).le⟩⟩
    have h1 := b2 _ hp (by simpa using hb2.trans_le (min_le_left _ _))
      (by simpa using (hlo 1).trans_lt hb1)
    exact (h' _ hp 0).not_gt h1
  · have h1 : θ 0 < θ 1 := (hθ 0).2.trans_lt (h.trans_le (hθ 1).1)
    rw [hS, ((problem_4_e_utilities κ θ).1 h1).1]

/-- **Problem (e)** (Börgers, p. 94). Let the values be nonnegative and let `lo_B < hi_S`, so that
the seller may have the higher value. Of the three conditions the mechanism satisfies only ex post
exact budget balance; it is neither dominant strategy incentive-compatible nor ex post individually
rational. This is true for a fair draw, `κ = 1/2`, and for every other probability `κ` with which
the buyer is chosen. -/
theorem problem_4_e (hlo : ∀ i, 0 ≤ lo i) (hl : ∀ i, lo i < hi i) (h : lo 1 < hi 0) {κ : ℝ}
    (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    ¬IsDSIC lo hi (namingTrade κ).toDirect ∧ ¬IsExPostIR lo hi (namingTrade κ).toDirect ∧
      IsExactlyBalanced lo hi (namingTrade κ).toDirect fun _ => 0 :=
  ⟨problem_4_e_not_dsic (hl 0) (hl 1) κ, (problem_4_e_rationality hlo hl hκ).2.2.1 h,
    problem_4_e_balanced lo hi κ⟩

/-- Problem (e) with types in `[0, 1]` and a fair draw, an instance of all assumptions. -/
theorem problem_4_e_unit_interval :
    ¬IsDSIC (fun _ => 0) (fun _ => 1) (namingTrade (1 / 2)).toDirect ∧
      ¬IsExPostIR (fun _ => 0) (fun _ => 1) (namingTrade (1 / 2)).toDirect ∧
      IsExactlyBalanced (fun _ => 0) (fun _ => 1) (namingTrade (1 / 2)).toDirect fun _ => 0 :=
  problem_4_e (fun _ => le_rfl) (fun _ => zero_lt_one) zero_lt_one (by norm_num)

end Borgers.DominantExamples
