/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.BreakEvenStrategies
import KrishnaEnglishEfficiency.ValuationExamples
import Mathlib.Tactic.FinCases

/-!
# Lemma 9.1 as printed

Krishna, *Auction Theory*, pp. 131 and 137.

Both the argument for Proposition 9.1 and Lemma 9.1 ask for functions `φ_i` that satisfy the
break-even conditions at the prices `p ≤ min_i φ_i⁻¹(ω_i)`, and claim that their inverses form an
equilibrium. Above this price nothing is assumed, and the claim fails
(`lemma_9_1_printed_false`): a bidder with the highest signal can stay on and win against
opponents who leave too early. In the corrected `lemma_9_1` the conditions continue to hold, above
that price, for the bidders who have not reached their highest signals.
-/

namespace Krishna.EnglishEfficiency

/-- Two bidders with `v_1 = x_1 + x_2 / 2`, `v_2 = x_1 / 2 + x_2`, `ω_1 = 1` and `ω_2 = 2`. -/
noncomputable def unevenValuations : Valuations (Fin 2) :=
  Valuations.linear (fun i j => if i = j then 1 else 1/2) ![1, 2]
    (fun i => by fin_cases i <;> simp) (fun i j => by split_ifs <;> norm_num) (fun i => by simp)

/-- The formulas for these valuations. -/
theorem unevenValuations_v (x : Fin 2 → ℝ) :
    unevenValuations.v 0 x = x 0 + 1/2 * x 1 ∧ unevenValuations.v 1 x = 1/2 * x 0 + x 1 := by
  constructor <;> simp [unevenValuations, Valuations.linear, Fin.sum_univ_two]

/-- The average crossing condition holds. -/
theorem unevenValuations_averageCrossing : unevenValuations.AverageCrossing := by
  refine (averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2 fun i j hij x _ _ _ => ?_
  simp only [unevenValuations, Valuations.linear, hij, ↓reduceIte]
  norm_num

/-- Functions `φ_1`, `φ_2` that satisfy the break-even conditions up to the price `3/2`, at which
`φ_1` reaches `ω_1 = 1`; from then on `φ_2` rises steeply to `ω_2 = 2`. -/
noncomputable def steepPath (p : ℝ) : Fin 2 → ℝ :=
  ![min (2/3 * p) 1, min (max (2/3 * p) (10 * p - 14)) 2]

/-- **Lemma 9.1 is false as printed** (Krishna, pp. 131-132, 137). There are valuations that satisfy
the average crossing condition and functions `φ_i` that are continuous, start at `0`, increase
strictly until they reach `ω_i`, and satisfy the break-even conditions at all prices up to
`min_i φ_i⁻¹(ω_i)`, whose inverses `β_i` do not form an ex post equilibrium of the two-bidder
English auction. -/
theorem lemma_9_1_printed_false :
    ∃ (V : Valuations (Fin 2)) (φ : ℝ → Fin 2 → ℝ), V.AverageCrossing ∧ Continuous φ ∧ φ 0 = 0 ∧
      (∀ p, 0 ≤ p → φ p ∈ V.box) ∧
      (∀ i p q, 0 ≤ p → p < q → φ p i < V.ω i → φ p i < φ q i) ∧
      (∀ p, 0 ≤ p → (∀ q, 0 ≤ q → q < p → ∀ i, φ q i < V.ω i) → ∀ j, V.v j (φ p) = p) ∧
      (∃ β : Fin 2 → ℝ → ℝ, ∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 ≤ β i t ∧ φ (β i t) i = t ∧
        ∀ p, 0 ≤ p → p < β i t → φ p i < t) ∧
      ∀ β : Fin 2 → ℝ → ℝ, (∀ i, ∀ t ∈ Set.Icc 0 (V.ω i), 0 ≤ β i t ∧ φ (β i t) i = t ∧
        ∀ p, 0 ≤ p → p < β i t → φ p i < t) →
          ¬ IsExPostEquilibrium V fun i t _ _ => β i t := by
  have h0 : ∀ p, steepPath p 0 = min (2/3 * p) 1 := fun p => rfl
  have h1 : ∀ p, steepPath p 1 = min (max (2/3 * p) (10 * p - 14)) 2 := fun p => rfl
  have w0 : unevenValuations.ω 0 = 1 := rfl
  have w1 : unevenValuations.ω 1 = 2 := rfl
  refine ⟨unevenValuations, steepPath, unevenValuations_averageCrossing, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun p : ℝ => min (2/3 * p) 1
      fun_prop
    · change Continuous fun p : ℝ => min (max (2/3 * p) (10 * p - 14)) 2
      fun_prop
  · funext i
    fin_cases i
    · change min (2/3 * (0 : ℝ)) 1 = 0
      norm_num
    · change min (max (2/3 * (0 : ℝ)) (10 * 0 - 14)) 2 = 0
      norm_num
  · intro p hp
    constructor
    · intro i
      fin_cases i
      · change (0 : ℝ) ≤ min (2/3 * p) 1
        exact le_min (by linarith) zero_le_one
      · change (0 : ℝ) ≤ min (max (2/3 * p) (10 * p - 14)) 2
        exact le_min (le_max_of_le_left (by linarith)) zero_le_two
    · intro i
      fin_cases i
      · exact min_le_right _ _
      · exact min_le_right _ _
  · intro i p q hp hpq hlt
    fin_cases i
    · change steepPath p 0 < steepPath q 0
      change steepPath p 0 < 1 at hlt
      rw [h0] at hlt ⊢
      rw [h0]
      rcases min_lt_iff.1 hlt with h | h
      · rw [min_eq_left h.le]
        exact lt_min (by linarith) h
      · exact absurd h (lt_irrefl _)
    · change steepPath p 1 < steepPath q 1
      change steepPath p 1 < 2 at hlt
      rw [h1] at hlt ⊢
      rw [h1]
      rcases min_lt_iff.1 hlt with h | h
      · rw [min_eq_left h.le]
        exact lt_min (max_lt_max (by linarith) (by linarith)) h
      · exact absurd h (lt_irrefl _)
  · intro p hp hq j
    have hp32 : p ≤ 3/2 := by
      by_contra hlt
      have := hq (3/2) (by norm_num) (not_le.1 hlt) 0
      rw [h0, w0] at this
      norm_num at this
    have e0 : steepPath p 0 = 2/3 * p := by rw [h0]; exact min_eq_left (by linarith)
    have e1 : steepPath p 1 = 2/3 * p := by
      rw [h1, max_eq_left (by linarith)]; exact min_eq_left (by linarith)
    obtain ⟨v0, v1⟩ := unevenValuations_v (steepPath p)
    rw [e0, e1] at v0 v1
    fin_cases j
    · exact v0.trans (by ring)
    · exact v1.trans (by ring)
  · refine ⟨fun i t => if i = 0 then 3/2 * t else if t ≤ 1 then 3/2 * t else (t + 14) / 10,
      fun i t ht => ?_⟩
    fin_cases i
    · have ht1 : t ≤ 1 := ht.2
      simp only [Fin.zero_eta, ↓reduceIte]
      refine ⟨by linarith [ht.1], ?_, fun p hp hpt => ?_⟩
      · rw [h0, min_eq_left (by linarith)]; ring
      · rw [h0]; exact min_lt_of_left_lt (by linarith)
    · have ht2 : t ≤ 2 := ht.2
      simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      by_cases ht1 : t ≤ 1
      · simp only [ht1, ↓reduceIte]
        refine ⟨by linarith [ht.1], ?_, fun p hp hpt => ?_⟩
        · rw [h1, max_eq_left (by linarith), min_eq_left (by linarith)]; ring
        · rw [h1]; exact min_lt_of_left_lt (max_lt (by linarith) (by linarith))
      · simp only [ht1, ↓reduceIte]
        rw [not_le] at ht1
        refine ⟨by linarith, ?_, fun p hp hpt => ?_⟩
        · rw [h1, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
        · rw [h1]; exact min_lt_of_left_lt (max_lt (by linarith) (by linarith))
  · intro β hβ heq
    rw [twoBidder_equilibrium (Fintype.card_fin 2)] at heq
    -- the bids at the signals `(1, 2)` are `3/2` and `8/5`
    have b0 : β 0 1 = 3/2 := by
      obtain ⟨g0, g1, g2⟩ := hβ 0 1 ⟨zero_le_one, le_of_eq w0.symm⟩
      refine le_antisymm ?_ ?_
      · by_contra hlt
        have := g2 (3/2) (by norm_num) (not_le.1 hlt)
        rw [h0] at this
        norm_num at this
      · rw [h0] at g1
        have := g1 ▸ min_le_left (2/3 * β 0 1) 1
        linarith
    have b1 : β 1 2 = 8/5 := by
      obtain ⟨g0, g1, g2⟩ := hβ 1 2 ⟨zero_le_two, le_of_eq w1.symm⟩
      have hle : β 1 2 ≤ 8/5 := by
        by_contra hlt
        have := g2 (8/5) (by norm_num) (not_le.1 hlt)
        rw [h1] at this
        norm_num at this
      refine le_antisymm hle ?_
      rw [h1] at g1
      have := g1 ▸ min_le_left (max (2/3 * β 1 2) (10 * β 1 2 - 14)) 2
      rcases le_max_iff.1 this with h | h <;> linarith
    have hx : ![1, 2] ∈ unevenValuations.box := by
      constructor
      · intro i; fin_cases i
        · exact zero_le_one
        · exact zero_le_two
      · exact le_refl _
    have hdev := heq ![1, 2] hx 0 2 zero_le_two
    set b : Fin 2 → ℝ := fun k => max (β k (![1, 2] k)) 0 with hb
    have hb0 : b 0 = 3/2 := by
      change max (β 0 1) 0 = 3/2
      rw [b0]; norm_num
    have hb1 : b 1 = 8/5 := by
      change max (β 1 2) 0 = 8/5
      rw [b1]; norm_num
    have hr : rivalBid b 0 = 8/5 := by
      rw [rivalBid_two (Fintype.card_fin 2) b (j := 1) (by decide), hb1]
    have hr' : rivalBid (Function.update b 0 2) 0 = 8/5 := by
      rw [rivalBid_two (Fintype.card_fin 2) _ (j := 1) (by decide),
        Function.update_of_ne (by decide), hb1]
    have hn : (0 : Fin 2) ∉ highBidders b := by
      rw [mem_highBidders]
      intro h
      have := h 1
      rw [hb0, hb1] at this
      norm_num at this
    have hw : (0 : Fin 2) ∈ highBidders (Function.update b 0 2) := by
      rw [mem_highBidders]
      intro k
      fin_cases k
      · exact le_rfl
      · change Function.update b 0 2 1 ≤ Function.update b 0 2 0
        rw [Function.update_of_ne (by decide), Function.update_self, hb1]
        norm_num
    simp only [secondPricePayoff, hn, hw, ↓reduceIte] at hdev
    rw [hr', (unevenValuations_v _).1] at hdev
    have hpos : (0 : ℝ) < (highBidders (Function.update b 0 2)).card := by
      exact_mod_cast Finset.card_pos.2 ⟨0, hw⟩
    rw [div_le_iff₀ hpos] at hdev
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdev
    norm_num at hdev

end Krishna.EnglishEfficiency
