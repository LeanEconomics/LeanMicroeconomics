/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaChoquetUtility.AnscombeAumannTheorem

/-!
# Betting on events, and hedging

Gilboa, *Theory of Decision under Uncertainty*, Section 16.1 (p. 209) and Section 16.4 (p. 214).

* With two outcomes a preference is a ranking of events. A monotone ranking is represented by a
  capacity, which is only ordinal, and it may violate de Finetti's cancellation axiom.
* The unknown coin: a decision maker with the capacity `v(H) = v(T) = .4` prefers a bet on a coin
  with known probabilities to a bet on either side of the unknown coin.
* The example of p. 214: the acts `(0, 100)` and `(100, 0)` are indifferent, but mixing the first
  one with `(100, 0)` hedges, so Independence fails.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S : Type*} [Fintype S]

/-! ### Rankings of events -/

/-- **A monotone ranking of events is represented by a capacity** (Gilboa, p. 209): the ranking is
complete and transitive, larger events are weakly better, and `S` is strictly better than `∅`. -/
theorem claim_16_1_event_ranking {Q : Finset S → Finset S → Prop} (hQ : IsPreference Q)
    (hm : ∀ A B : Finset S, A ⊆ B → Q B A) (hn : StrictPart Q Finset.univ ∅) :
    ∃ v : Finset S → ℝ, IsCapacity v ∧ ∀ A B, Q A B ↔ v B ≤ v A := by
  classical
  -- count the events that are weakly worse
  let w : Finset S → ℝ := fun A => ((Finset.univ.filter fun B => Q A B).card : ℝ)
  have hw1 : ∀ A B, Q A B → w B ≤ w A := fun A B h => by
    refine Nat.cast_le.2 (Finset.card_le_card fun C hC => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact hQ.trans _ _ _ h hC
  have hw2 : ∀ A B, ¬ Q A B → w A < w B := fun A B h => by
    have hBA := (hQ.complete A B).resolve_left h
    refine Nat.cast_lt.2 (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun C hC => ?_).2
      ⟨B, ?_, ?_⟩))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      exact hQ.trans _ _ _ hBA hC
    · simpa using hQ.refl B
    · simpa using h
  have hw : ∀ A B, Q A B ↔ w B ≤ w A := fun A B =>
    ⟨hw1 A B, fun h => by_contra fun hn => not_lt.2 h (hw2 A B hn)⟩
  have hd : 0 < w Finset.univ - w ∅ := sub_pos.2 (hw2 _ _ hn.2)
  refine ⟨fun A => (w A - w ∅) / (w Finset.univ - w ∅), ⟨by simp, fun A B hAB => ?_,
    div_self hd.ne'⟩, fun A B => ?_⟩
  · exact div_le_div_of_nonneg_right (sub_le_sub_right (hw1 _ _ (hm A B hAB)) _) hd.le
  · rw [hw, div_le_div_iff_of_pos_right hd, sub_le_sub_iff_right]

/-- **The representation is only ordinal** (Gilboa, p. 209): a strictly increasing transformation
that fixes `0` and `1` gives another capacity with the same ranking of events. -/
theorem claim_16_1_ordinal {v : Finset S → ℝ} (hv : IsCapacity v) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Icc 0 1)) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    IsCapacity (fun A => g (v A)) ∧ ∀ A B, v B ≤ v A ↔ g (v B) ≤ g (v A) :=
  ⟨⟨by rw [hv.empty, h0], fun A B hAB =>
    hg.monotoneOn (hv.mem_Icc A) (hv.mem_Icc B) (hv.mono A B hAB), by rw [hv.univ, h1]⟩,
    fun A B => (hg.le_iff_le (hv.mem_Icc B) (hv.mem_Icc A)).symm⟩

/-- The representing capacity is not unique if some event has a value strictly between `0` and `1`
(Gilboa, p. 209). -/
theorem claim_16_1_not_unique {v : Finset S → ℝ} (hv : IsCapacity v) {A : Finset S}
    (h0 : 0 < v A) (h1 : v A < 1) :
    ∃ v' : Finset S → ℝ, IsCapacity v' ∧ (∀ B C, v C ≤ v B ↔ v' C ≤ v' B) ∧ v' ≠ v := by
  have hg : StrictMonoOn (fun x : ℝ => x ^ 2) (Set.Icc 0 1) := fun a ha b _ hab =>
    pow_lt_pow_left₀ hab ha.1 two_ne_zero
  obtain ⟨h2, h3⟩ := claim_16_1_ordinal hv hg (by norm_num) (by norm_num)
  refine ⟨_, h2, h3, fun h => ?_⟩
  have h4 : v A ^ 2 = v A := congrFun h A
  nlinarith

/-- De Finetti's **cancellation** axiom for a ranking of events (Gilboa, p. 209): a common disjoint
part of two events does not matter. -/
def EventCancellation [DecidableEq S] (Q : Finset S → Finset S → Prop) : Prop :=
  ∀ A B C : Finset S, Disjoint A C → Disjoint B C → (Q A B ↔ Q (A ∪ C) (B ∪ C))

omit [Fintype S] in
/-- A ranking represented by a probability satisfies cancellation. -/
theorem eventCancellation_probSet [DecidableEq S] (p : S → ℝ) :
    EventCancellation fun A B => probSet p B ≤ probSet p A := by
  intro A B C hA hB
  dsimp only
  rw [probSet_additive p A C hA, probSet_additive p B C hB, add_le_add_iff_right]

/-- Thirtieths of the capacity of an urn with balls of three colours, `0` having the known
probability `1/3`. -/
def urnWeight (A : Finset (Fin 3)) : ℕ :=
  if A = Finset.univ then 30 else if A = {1, 2} then 20 else
    if 0 ∈ A then (if A.card = 1 then 10 else 15) else 6 * A.card

/-- A capacity on three states with `v{0} = 1/3`, `v{1} = v{2} = 1/5`, `v{0, 1} = v{0, 2} = 1/2`
and `v{1, 2} = 2/3`. -/
noncomputable def urnCapacity (A : Finset (Fin 3)) : ℝ := (urnWeight A : ℝ) / 30

theorem urnCapacity_isCapacity : IsCapacity urnCapacity := by
  have h : ∀ A B : Finset (Fin 3), A ⊆ B → urnWeight A ≤ urnWeight B := by decide
  refine ⟨?_, fun A B hAB => ?_, ?_⟩
  · have : urnWeight ∅ = 0 := by decide
    rw [urnCapacity, this]
    norm_num
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (h A B hAB)) (by norm_num)
  · have : urnWeight Finset.univ = 30 := by decide
    rw [urnCapacity, this]
    norm_num

theorem urnCapacity_lt_iff (A B : Finset (Fin 3)) :
    urnCapacity A < urnCapacity B ↔ urnWeight A < urnWeight B := by
  rw [urnCapacity, urnCapacity, div_lt_div_iff_of_pos_right (by norm_num), Nat.cast_lt]

/-- **The ranking of events may violate cancellation** (Gilboa, p. 209), although it is monotone:
for `urnCapacity` the event `{0}` is better than `{1}`, but `{1, 2}` is better than `{0, 2}`. -/
theorem claim_16_1_cancellation_fails :
    IsCapacity urnCapacity ∧ urnCapacity {1} < urnCapacity {0} ∧
    urnCapacity ({0} ∪ {2}) < urnCapacity ({1} ∪ {2}) ∧
    ¬ EventCancellation fun A B => urnCapacity B ≤ urnCapacity A := by
  have h1 : urnCapacity {1} < urnCapacity {0} := (urnCapacity_lt_iff _ _).2 (by decide)
  have h2 : urnCapacity ({0} ∪ {2}) < urnCapacity ({1} ∪ {2}) :=
    (urnCapacity_lt_iff _ _).2 (by decide)
  exact ⟨urnCapacity_isCapacity, h1, h2, fun h =>
    not_le.2 h2 ((h {0} {1} {2} (by decide) (by decide)).1 h1.le)⟩

/-! ### The unknown coin -/

/-- The utility of the examples: `100` for the outcome `true` and `0` for `false`. -/
def prizeUtility (x : Bool) : ℝ := if x then 100 else 0

/-- The bet on the side `s` of the coin: the prize if the state is `s`. -/
noncomputable def coinBet (s : Fin 2) : Act (Fin 2) Bool := betAct true false {s}

/-- The lottery that pays the prize with probability one half. -/
noncomputable def fairLottery : SimpleLottery Bool :=
  Mix ⟨1 / 2, by norm_num, by norm_num⟩ (PureLottery true) (PureLottery false)

theorem fairLottery_utility : ExpectedUtility prizeUtility fairLottery = 50 := by
  rw [fairLottery, expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
  norm_num [prizeUtility]

theorem coinBet_value (s : Fin 2) : choquetValue coinCapacity prizeUtility (coinBet s) = 40 := by
  have h := claim_16_1_unknown_coin
  rw [coinBet, choquetValue_betAct h.1 (by norm_num [prizeUtility])]
  have : coinCapacity {s} = 2 / 5 := by simp [coinCapacity]
  rw [this]
  norm_num [prizeUtility]

/-- **The known and the unknown coin** (Gilboa, pp. 208-209): with `v(H) = v(T) = .4` the bets on
the two sides of the unknown coin are indifferent, and a bet on a coin with known probabilities
`1/2` is strictly better than both. -/
theorem claim_16_1_known_coin (s : Fin 2) :
    choquetValue coinCapacity prizeUtility (coinBet 0) =
      choquetValue coinCapacity prizeUtility (coinBet 1) ∧
    choquetValue coinCapacity prizeUtility (coinBet s) <
      choquetValue coinCapacity prizeUtility (constAct (Fin 2) fairLottery) := by
  rw [coinBet_value, coinBet_value, coinBet_value, choquetValue_const claim_16_1_unknown_coin.1,
    fairLottery_utility]
  norm_num

/-! ### Hedging -/

/-- **Hedging** (Gilboa, p. 214): with two symmetric states of value `.4` the acts `f = (0, 100)`
and `g = (100, 0)` are indifferent and not comonotonic; `½ f + ½ g` pays `(50, 50)`, while
`½ g + ½ g = g`. The first is strictly better, so Independence fails for `h = g`. -/
theorem claim_16_4_hedging :
    let R : Act (Fin 2) Bool → Act (Fin 2) Bool → Prop := fun f g =>
      choquetValue coinCapacity prizeUtility g ≤ choquetValue coinCapacity prizeUtility f
    let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
    utilityOf prizeUtility (coinBet 1) = ![0, 100] ∧
    utilityOf prizeUtility (coinBet 0) = ![100, 0] ∧
    IndiffPart R (coinBet 1) (coinBet 0) ∧ ¬ ActComonotonic R (coinBet 1) (coinBet 0) ∧
    utilityOf prizeUtility (Mix half (coinBet 1) (coinBet 0)) = ![50, 50] ∧
    Mix half (coinBet 0) (coinBet 0) = coinBet 0 ∧
    StrictPart R (Mix half (coinBet 1) (coinBet 0)) (Mix half (coinBet 0) (coinBet 0)) ∧
    ¬ ActIndependence R := by
  intro R half
  have hR : IsChoquetRep coinCapacity prizeUtility R :=
    ⟨claim_16_1_unknown_coin.1, ⟨true, false, by norm_num [prizeUtility]⟩, fun _ _ => Iff.rfl⟩
  have u1 : utilityOf prizeUtility (coinBet 1) = ![0, 100] := by
    rw [coinBet, utilityOf_betAct]
    funext s
    fin_cases s <;> simp [prizeUtility]
  have u0 : utilityOf prizeUtility (coinBet 0) = ![100, 0] := by
    rw [coinBet, utilityOf_betAct]
    funext s
    fin_cases s <;> simp [prizeUtility]
  have um : utilityOf prizeUtility (Mix half (coinBet 1) (coinBet 0)) = ![50, 50] := by
    rw [utilityOf_mix, u1, u0]
    funext s
    fin_cases s <;> norm_num [half]
  have hv : choquetValue coinCapacity prizeUtility (Mix half (coinBet 1) (coinBet 0)) = 50 := by
    have e : (![50, 50] : Fin 2 → ℝ) = fun _ => 50 := by
      funext s
      fin_cases s <;> rfl
    rw [choquetValue, um, e, choquet_const hR.capacity.empty hR.capacity.univ]
  have hs : StrictPart R (Mix half (coinBet 1) (coinBet 0)) (Mix half (coinBet 0) (coinBet 0)) := by
    rw [hR.strict_iff, hv, mix_self, coinBet_value]
    norm_num
  have hi : IndiffPart R (coinBet 1) (coinBet 0) := by
    constructor <;> rw [hR.represents, coinBet_value, coinBet_value]
  refine ⟨u1, u0, hi, ?_, um, mix_self _ _, hs, fun h => hs.2 ?_⟩
  · rw [hR.comonotonic_iff, u1, u0]
    exact fun h => h ⟨1, 0, by simp, by simp⟩
  · exact (h _ _ (coinBet 0) half (by norm_num [half]) (by norm_num [half])).1 hi.2

/-- **An instance for Theorem 8 that is not covered by Theorem 7**: the preference of the unknown
coin satisfies the axioms of Schmeidler but not those of Anscombe and Aumann. -/
theorem schmeidler_not_anscombeAumann :
    SchmeidlerAxioms (fun f g : Act (Fin 2) Bool =>
      choquetValue coinCapacity prizeUtility g ≤ choquetValue coinCapacity prizeUtility f) ∧
    ¬ AnscombeAumannAxioms (fun f g : Act (Fin 2) Bool =>
      choquetValue coinCapacity prizeUtility g ≤ choquetValue coinCapacity prizeUtility f) :=
  ⟨(theorem_8_instance claim_16_1_unknown_coin.1 ⟨true, false, by norm_num [prizeUtility]⟩).2,
    fun h => claim_16_4_hedging.2.2.2.2.2.2.2 h.independence⟩

end Gilboa.ChoquetUtility
