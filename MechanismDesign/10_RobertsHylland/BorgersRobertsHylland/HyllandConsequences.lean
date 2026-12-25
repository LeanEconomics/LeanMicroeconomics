/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandTheorem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Hylland's theorem: equivalence, consequences and the role of the hypotheses

Börgers, Proposition 10.12 (p. 196), in the direct form.

* `hylland_iff`: with at least three candidates the rules with dominant strategy incentive
  compatibility and positive unanimity are exactly the random dictatorships.
* `hylland_iff_both`: the same with the book's pair of conditions; negative unanimity follows from
  the other two (`hylland_negative_of_positive`).
* `hylland_negative_not_sufficient`: negative unanimity cannot replace positive unanimity.
* `hylland_two_candidates_false`: with two candidates the theorem fails.
* `hylland_book_direct`: the case of the book, two agents and three candidates, with one number `p`.
* `hylland_payoff_types`: the theorem for a reduced direct mechanism in which agents report payoff
  types, several of which may have the same utility function.
* `hylland_deterministic`: a rule without randomisation has a dictator.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*}

/-- With at least three candidates, a rule is dominant strategy incentive-compatible and
satisfies positive unanimity if and only if it is a random dictatorship. -/
theorem hylland_iff [Fintype I] [DecidableEq I] [Fintype C] (hC : 3 ≤ Fintype.card C)
    (φ : DecisionScheme I C) :
    HyllandDSIC φ ∧ HyllandPositiveUnanimity φ ↔ IsRandomDictatorship φ :=
  ⟨fun h => hylland_theorem hC h.1 h.2,
    fun h => ⟨hylland_converse_dsic h, hylland_converse_positive h⟩⟩

/-- Negative unanimity follows from incentive compatibility and positive unanimity. -/
theorem hylland_negative_of_positive [Finite I] [DecidableEq I] [Fintype C]
    (hC : 3 ≤ Fintype.card C) {φ : DecisionScheme I C} (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) : HyllandNegativeUnanimity φ := by
  have := Fintype.ofFinite I
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  exact hylland_converse_negative (hylland_theorem hC hφ hU)

/-- **Proposition 10.12** (Börgers, p. 196), direct form with both unanimity conditions of the
book, for any finite number of agents and any finite set of at least three candidates. -/
theorem hylland_iff_both [Fintype I] [DecidableEq I] [Fintype C] (hC : 3 ≤ Fintype.card C)
    {φ : DecisionScheme I C} (hφ : HyllandDSIC φ) :
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ↔ IsRandomDictatorship φ :=
  ⟨fun h => hylland_theorem hC hφ h.1,
    fun h => ⟨hylland_converse_positive h, hylland_negative_of_positive hC hφ
      (hylland_converse_positive h)⟩⟩

/-- A random dictatorship of two agents has the form (10.11) with one number `p`. -/
theorem randomDictatorship_two_iff [Fintype C] {φ : DecisionScheme (Fin 2) C} [DecidableEq C] :
    IsRandomDictatorship φ ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ (u : Fin 2 → StrictUtility C) (a b : C), IsBestCandidate (u 0).1 a →
        IsBestCandidate (u 1).1 b → (φ u).1 = pairLottery a b p := by
  have hform : ∀ (q : Fin 2 → ℝ) (u : Fin 2 → StrictUtility C) (a b : C),
      IsBestCandidate (u 0).1 a → IsBestCandidate (u 1).1 b → q 1 = 1 - q 0 →
      dictatorshipProb q (fun i => (u i).1) = pairLottery a b (q 0) := by
    intro q u a b ha hb hq
    funext x
    have h0 : IsBestCandidate (u 0).1 x ↔ x = a :=
      ⟨fun h => bestCandidate_unique (u 0).2 h ha, fun h => h ▸ ha⟩
    have h1 : IsBestCandidate (u 1).1 x ↔ x = b :=
      ⟨fun h => bestCandidate_unique (u 1).2 h hb, fun h => h ▸ hb⟩
    simp only [dictatorshipProb, Fin.sum_univ_two, h0, h1, pairLottery, hq, mul_ite, mul_one,
      mul_zero]
  constructor
  · rintro ⟨q, hq0, hq1, hφ⟩
    rw [Fin.sum_univ_two] at hq1
    refine ⟨q 0, hq0 0, by linarith [hq0 1], fun u a b ha hb => ?_⟩
    rw [← hform q u a b ha hb (by linarith)]
    exact funext (hφ u)
  · rintro ⟨p, hp0, hp1, hφ⟩
    refine ⟨![p, 1 - p], ?_, by simp [Fin.sum_univ_two], fun u x => ?_⟩
    · intro i
      fin_cases i
      · exact hp0
      · exact sub_nonneg.2 hp1
    · have : Nonempty C := ⟨x⟩
      obtain ⟨a, ha⟩ := exists_bestCandidate (u 0).1
      obtain ⟨b, hb⟩ := exists_bestCandidate (u 1).1
      rw [hφ u a b ha hb, hform ![p, 1 - p] u a b ha hb (by simp)]
      simp

/-- **Proposition 10.12** (Börgers, p. 196) in the setting of the book, two agents and three
candidates, direct form: an incentive-compatible rule satisfies positive and negative unanimity if
and only if there is `p ∈ [0, 1]` such that the best candidate of agent 1 is chosen with
probability `p` and that of agent 2 with probability `1 - p`. -/
theorem hylland_book_direct {φ : DecisionScheme (Fin 2) (Fin 3)} (hφ : HyllandDSIC φ) :
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ (u : Fin 2 → StrictUtility (Fin 3)) (a b : Fin 3), IsBestCandidate (u 0).1 a →
        IsBestCandidate (u 1).1 b → (φ u).1 = pairLottery a b p :=
  (hylland_iff_both (by simp) hφ).trans randomDictatorship_two_iff

/-- **Hylland's theorem for payoff types.** Agent `i` reports a payoff type in `Θ i`, and
every utility function without ties belongs to some payoff type (the assumption on p. 195). An
incentive-compatible rule with positive unanimity is a random dictatorship; in particular payoff
types with the same utility function are treated alike. -/
theorem hylland_payoff_types [Fintype I] [DecidableEq I] [Fintype C] (hC : 3 ≤ Fintype.card C)
    {Θ : I → Type*} (U : ∀ i, Θ i → StrictUtility C) (hU : ∀ i, Function.Surjective (U i))
    {G : (∀ i, Θ i) → CandidateLottery C}
    (hG : ∀ i θ (θ' : Θ i), lotteryUtility (U i (θ i)).1 (G (Function.update θ i θ')).1 ≤
      lotteryUtility (U i (θ i)).1 (G θ).1)
    (hpos : ∀ θ x, (∀ i, IsBestCandidate (U i (θ i)).1 x) → (G θ).1 x = 1) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ θ x, (G θ).1 x = dictatorshipProb p (fun i => (U i (θ i)).1) x := by
  classical
  have hsel : ∀ s : ∀ i, StrictUtility C → Θ i, (∀ i v, U i (s i v) = v) →
      IsRandomDictatorship fun u : I → StrictUtility C => G fun i => s i (u i) := by
    intro s hs
    refine hylland_theorem hC (fun i u v => ?_) fun u x hx => hpos _ x fun i => by
      rw [hs]
      exact hx i
    have h1 := hG i (fun j => s j (u j)) (s i v)
    rw [hs] at h1
    convert h1 using 4
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  choose s₀ hs₀ using hU
  obtain ⟨p, hp0, hp1, hp⟩ := hsel s₀ hs₀
  refine ⟨p, hp0, hp1, fun θ x => ?_⟩
  have hs : ∀ i v, U i (Function.update (s₀ i) (U i (θ i)) (θ i) v) = v := by
    intro i v
    rcases eq_or_ne v (U i (θ i)) with rfl | hv
    · rw [Function.update_self]
    · rw [Function.update_of_ne hv, hs₀]
  obtain ⟨q, -, -, hq⟩ := hsel (fun i => Function.update (s₀ i) (U i (θ i)) (θ i)) hs
  have hpq : p = q := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
    have hother : ∀ (c d : C), c ≠ d → ∀ i, ∃ v : StrictUtility C, IsBestCandidate v.1 c ∧
        v ≠ U i (θ i) := by
      intro c d hcd i
      by_cases h : nearPair c d 1 = U i (θ i)
      · refine ⟨nearPair c d 2, nearPair_best hcd 2, fun h' => ?_⟩
        have h1 := congrFun (congrArg Subtype.val (h.trans h'.symm)) c
        rw [nearPair_val c d one_pos, nearPair_val c d two_pos, nearPairFun_left,
          nearPairFun_left] at h1
        norm_num at h1
      · exact ⟨nearPair c d 1, nearPair_best hcd 1, h⟩
    choose f hf hf' using hother
    funext i
    have h1 : ∀ r : I → ℝ, dictatorshipProb r
        (fun j => (if j = i then f a b hab j else f b a hab.symm j).1) a = r i := by
      intro r
      unfold dictatorshipProb
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, hf]
      · intro j _ hj
        have : ¬ IsBestCandidate (f b a hab.symm j).1 a := fun h' =>
          hab (bestCandidate_unique (f b a hab.symm j).2 h' (hf b a hab.symm j))
        simp only [hj, ↓reduceIte, this]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    rw [← h1 p, ← h1 q, ← hp fun j => if j = i then f a b hab j else f b a hab.symm j,
      ← hq fun j => if j = i then f a b hab j else f b a hab.symm j]
    have he : (fun j => s₀ j (if j = i then f a b hab j else f b a hab.symm j)) =
        fun j => Function.update (s₀ j) (U j (θ j)) (θ j)
          (if j = i then f a b hab j else f b a hab.symm j) := by
      funext j
      have hne : (if j = i then f a b hab j else f b a hab.symm j) ≠ U j (θ j) := by
        split_ifs
        · exact hf' a b hab j
        · exact hf' b a hab.symm j
      rw [Function.update_of_ne hne]
    exact congrArg (fun θ' => (G θ').1 a) he
  have h2 := hq (fun i => U i (θ i)) x
  simp only [Function.update_self] at h2
  rw [h2, hpq]

/-- The lottery that chooses the candidate `c` for certain. -/
def pointLottery [Fintype C] [DecidableEq C] (c : C) : CandidateLottery C :=
  ⟨fun x => if x = c then 1 else 0, fun x => by
    dsimp only
    split_ifs <;> norm_num, by simp⟩

theorem pointLottery_utility [Fintype C] [DecidableEq C] (u : C → ℝ) (c : C) :
    lotteryUtility u (pointLottery c).1 = u c := by
  simp [lotteryUtility, pointLottery]

/-- A rule without randomisation that satisfies the hypotheses of Hylland's theorem has a dictator:
the case of Proposition 8.1 (Börgers, p. 143) with von Neumann-Morgenstern utility functions. -/
theorem hylland_deterministic [Finite I] [DecidableEq I] [Fintype C]
    (hC : 3 ≤ Fintype.card C) {φ : DecisionScheme I C} (hφ : HyllandDSIC φ)
    (hU : HyllandPositiveUnanimity φ) (hdet : ∀ u, ∃ x, (φ u).1 x = 1) :
    ∃ i, ∀ (u : I → StrictUtility C) (x : C), IsBestCandidate (u i).1 x → (φ u).1 x = 1 := by
  classical
  have := Fintype.ofFinite I
  obtain ⟨p, hp0, hp1, hp⟩ := hylland_theorem hC hφ hU
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < p i := by
    by_contra hcon
    push Not at hcon
    linarith [Finset.sum_nonpos hcon]
  have h1 : (φ fun j => if j = i then nearPair a b 1 else nearPair b a 1).1 a = p i := by
    rw [hp]
    unfold dictatorshipProb
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, nearPair_best hab 1]
    · intro j _ hj
      have : ¬ IsBestCandidate (nearPair b a 1).1 a := fun h' =>
        hab (bestCandidate_unique (nearPair b a 1).2 h' (nearPair_best hab.symm 1))
      simp only [hj, ↓reduceIte, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  obtain ⟨x, hx⟩ := hdet fun j => if j = i then nearPair a b 1 else nearPair b a 1
  have hpi : p i = 1 := by
    rcases eq_or_ne a x with rfl | hax
    · rw [← h1, hx]
    · rw [lottery_eq_zero_of_eq_one hx hax] at h1
      exact absurd h1 hi.ne
  refine ⟨i, fun u x hx => le_antisymm (lottery_le_one _ _) ?_⟩
  rw [hp]
  have h2 := Finset.single_le_sum (f := fun j => if IsBestCandidate (u j).1 x then p j else 0)
    (fun j _ => by split_ifs <;> [exact hp0 j; exact le_rfl]) (Finset.mem_univ i)
  simp only [hx, ↓reduceIte, hpi] at h2
  exact h2

open Classical in
/-- Two agents, two candidates: candidate 0 is chosen if both agents prefer it, and candidate 1
otherwise. -/
noncomputable def consensusScheme : DecisionScheme (Fin 2) (Fin 2) := fun u =>
  if (u 0).1 1 < (u 0).1 0 ∧ (u 1).1 1 < (u 1).1 0 then pointLottery 0 else pointLottery 1

/-- **Hylland's theorem fails with two candidates**: the rule that chooses candidate 0 only by
consensus is dominant strategy incentive-compatible, satisfies positive and negative unanimity, and
is not a random dictatorship. -/
theorem hylland_two_candidates_false : HyllandDSIC consensusScheme ∧
    HyllandPositiveUnanimity consensusScheme ∧ HyllandNegativeUnanimity consensusScheme ∧
    ¬ IsRandomDictatorship consensusScheme := by
  classical
  have h01 : ∀ v : StrictUtility (Fin 2), v.1 0 ≠ v.1 1 := fun v h => by simpa using v.2 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i u v
    fin_cases i
    · simp only [consensusScheme, Fin.zero_eta, Function.update_self, Fin.isValue]
      split_ifs with h1 h2 h2 <;> simp only [pointLottery_utility, le_refl]
      · exact not_lt.1 fun h => h2 ⟨h, h1.2⟩
      · exact h2.1.le
    · simp only [consensusScheme, Fin.mk_one, Function.update_self, Fin.isValue]
      split_ifs with h1 h2 h2 <;> simp only [pointLottery_utility, le_refl]
      · exact not_lt.1 fun h => h2 ⟨h1.1, h⟩
      · exact h2.2.le
  · intro u x hx
    unfold consensusScheme
    fin_cases x
    · have h0 := lt_of_le_of_ne (hx 0 1) (h01 (u 0)).symm
      have h1 := lt_of_le_of_ne (hx 1 1) (h01 (u 1)).symm
      dsimp only [Fin.zero_eta] at h0 h1
      simp [h0, h1, pointLottery]
    · have h0 : ¬ (u 0).1 1 < (u 0).1 0 := not_lt.2 (hx 0 0)
      simp [h0, pointLottery]
  · intro u x hx
    unfold consensusScheme
    fin_cases x
    · have h0 : ¬ (u 0).1 1 < (u 0).1 0 := not_lt.2 (hx 0 1)
      simp [h0, pointLottery]
    · have h0 := lt_of_le_of_ne (hx 0 0) (h01 (u 0)).symm
      have h1 := lt_of_le_of_ne (hx 1 0) (h01 (u 1)).symm
      dsimp only [Fin.mk_one] at h0 h1
      simp [h0, h1, pointLottery]
  · rintro ⟨p, -, hp1, hp⟩
    have hb0 : IsBestCandidate (nearPair (0 : Fin 2) 1 1).1 0 := nearPair_best (by decide) 1
    have hb1 : IsBestCandidate (nearPair (1 : Fin 2) 0 1).1 1 := nearPair_best (by decide) 1
    have hn0 : ¬ IsBestCandidate (nearPair (1 : Fin 2) 0 1).1 0 := fun h =>
      absurd (bestCandidate_unique (nearPair (1 : Fin 2) 0 1).2 h hb1) (by decide)
    have hlt : ¬ (nearPair (1 : Fin 2) 0 1).1 1 < (nearPair (1 : Fin 2) 0 1).1 0 :=
      not_lt.2 (hb1 0)
    have h1 := hp ![nearPair 0 1 1, nearPair 1 0 1] 0
    have h2 := hp ![nearPair 1 0 1, nearPair 0 1 1] 0
    simp only [consensusScheme, dictatorshipProb, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hlt, and_false, false_and, ↓reduceIte, hb0, hn0, pointLottery] at h1 h2
    rw [Fin.sum_univ_two] at hp1
    norm_num at h1 h2
    linarith

open Classical in
/-- Two agents, three candidates: a pair of candidates is drawn at random, and the member of the
pair that agent 1 prefers is chosen. -/
noncomputable def randomPairScheme : DecisionScheme (Fin 2) (Fin 3) := fun u =>
  ⟨fun x => 1 / 3 * ∑ y, if (u 0).1 y < (u 0).1 x then 1 else 0,
    fun x => mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num), by
    have h : ∀ x y : Fin 3, x ≠ y → ((if (u 0).1 y < (u 0).1 x then 1 else 0) : ℝ) +
        (if (u 0).1 x < (u 0).1 y then 1 else 0) = 1 := by
      intro x y hxy
      rcases lt_or_gt_of_ne fun e => hxy ((u 0).2 e) with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_gt]
    simp only [Fin.sum_univ_three, lt_irrefl, ↓reduceIte]
    linarith [h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)]⟩

/-- **Negative unanimity cannot replace positive unanimity**: the rule `randomPairScheme` is
dominant strategy incentive-compatible and satisfies negative unanimity, but not positive
unanimity, and it is not a random dictatorship. -/
theorem hylland_negative_not_sufficient : HyllandDSIC randomPairScheme ∧
    HyllandNegativeUnanimity randomPairScheme ∧ ¬ HyllandPositiveUnanimity randomPairScheme ∧
    ¬ IsRandomDictatorship randomPairScheme := by
  classical
  have hpos : ¬ HyllandPositiveUnanimity randomPairScheme := by
    intro h
    have h1 := h (fun _ => nearPair 0 1 1) 0 fun _ => nearPair_best (by decide) 1
    simp only [randomPairScheme, Fin.sum_univ_three, lt_irrefl, ↓reduceIte] at h1
    split_ifs at h1 <;> norm_num at h1
  refine ⟨?_, ?_, hpos, fun h => hpos (hylland_converse_positive h)⟩
  · intro i u v
    fin_cases i
    · have h : ∀ x y : Fin 3, x ≠ y →
          (u 0).1 x * (if v.1 y < v.1 x then 1 else 0) +
            (u 0).1 y * (if v.1 x < v.1 y then 1 else 0) ≤
          (u 0).1 x * (if (u 0).1 y < (u 0).1 x then 1 else 0) +
            (u 0).1 y * (if (u 0).1 x < (u 0).1 y then 1 else 0) := by
        intro x y hxy
        have h1 : (u 0).1 x ≠ (u 0).1 y := fun e => hxy ((u 0).2 e)
        have h2 : v.1 x ≠ v.1 y := fun e => hxy (v.2 e)
        rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
          simp [h1, h2, h1.not_gt, h2.not_gt, h1.le]
      simp only [lotteryUtility, randomPairScheme, Fin.sum_univ_three, Fin.zero_eta,
        Function.update_self, lt_irrefl, ↓reduceIte]
      linarith [h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)]
    · simp [randomPairScheme]
  · intro u x hx
    have h : ∀ y, ¬ (u 0).1 y < (u 0).1 x := fun y => not_lt.2 (hx 0 y)
    simp [randomPairScheme, h]

/-- A concrete instance: with two agents, three candidates and equal weights the hypotheses of
Hylland's theorem hold, and when agent 1 ranks candidate 0 and agent 2 candidate 1 first, each
of these two is chosen with probability `1 / 2`. -/
theorem hylland_instance : ∃ φ : DecisionScheme (Fin 2) (Fin 3), HyllandDSIC φ ∧
    HyllandPositiveUnanimity φ ∧ HyllandNegativeUnanimity φ ∧
    (φ ![nearPair 0 1 1, nearPair 1 2 1]).1 = pairLottery 0 1 (1 / 2) := by
  have hr := randomDictatorship_isRandomDictatorship (C := Fin 3) (p := fun _ : Fin 2 => 1 / 2)
    (fun _ => by norm_num) (by norm_num)
  refine ⟨_, hylland_converse_dsic hr, hylland_converse_positive hr,
    hylland_converse_negative hr, ?_⟩
  have hb0 : IsBestCandidate (nearPair (0 : Fin 3) 1 1).1 0 := nearPair_best (by decide) 1
  have hb1 : IsBestCandidate (nearPair (1 : Fin 3) 2 1).1 1 := nearPair_best (by decide) 1
  have h0 : ∀ x, IsBestCandidate (nearPair (0 : Fin 3) 1 1).1 x ↔ x = 0 := fun x =>
    ⟨fun h => bestCandidate_unique (nearPair (0 : Fin 3) 1 1).2 h hb0, fun h => h ▸ hb0⟩
  have h1 : ∀ x, IsBestCandidate (nearPair (1 : Fin 3) 2 1).1 x ↔ x = 1 := fun x =>
    ⟨fun h => bestCandidate_unique (nearPair (1 : Fin 3) 2 1).2 h hb1, fun h => h ▸ hb1⟩
  funext x
  simp only [randomDictatorship, dictatorshipProb, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, h0, h1, pairLottery, mul_ite, mul_one, mul_zero]
  norm_num

end Borgers.RobertsHylland
