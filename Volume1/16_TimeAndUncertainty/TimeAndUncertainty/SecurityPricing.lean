/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.PresentValue

/-!
# Viable security prices equal the present value of future dividends

Kreps I, Lemma 16.11(a) and Problem 16.5, pp. 411–412 and 433. Buying one unit
at a trading contingency and holding it through every successor is a legitimate plan.
Its state-price value gives formula (16.4), including zero-value defunct securities.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

open Classical in
/-- Buy one unit of a security at `n`, then retain it throughout that node's subtree. -/
noncomputable def buyAndHold (T : EventTree N) (n : N) (s : S) (m : N) (t : S) : ℝ :=
  if t = s ∧ n ∈ ancestry T m then 1 else 0

open Classical in
/-- The buy-and-hold plan changes its position exactly once. -/
theorem buyAndHold_change (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (s t : S) :
    positionChange A (buyAndHold T n s) m t = if m = n ∧ t = s then 1 else 0 := by
  by_cases hs : t = s
  · subst t
    cases hp : T.predecessor m with
    | none =>
      have hm := T.root_unique m hp
      subst m
      simp [positionChange, inherited, ht, T.root_predecessor, buyAndHold, ancestry_root,
        eq_comm]
    | some p =>
      by_cases hm : n = m
      · subst n
        have hn := not_mem_predecessor_ancestry T hp
        simp [positionChange, inherited, ht, hp, buyAndHold, self_mem_ancestry, hn]
      · simp [positionChange, inherited, ht, hp, buyAndHold, ancestry_step T hp,
          hm, Ne.symm hm]
  · unfold positionChange inherited
    rw [ht]
    cases T.predecessor m <;> simp [buyAndHold, hs]

/-- Buying at a permitted trading contingency and never changing the position is legitimate. -/
theorem buyAndHold_legitimate (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {n : N} {s : S} (h : A.trades n s) :
    Legitimate A (buyAndHold T n s) := by
  classical
  intro m t hmt
  apply sub_eq_zero.mp
  change positionChange A (buyAndHold T n s) m t = 0
  rw [buyAndHold_change T A ht]
  split_ifs with he
  · rcases he with ⟨rfl, rfl⟩
    exact (hmt h).elim
  · rfl

variable [Fintype N] [Fintype S]

/-- **Lemma 16.11(a), formula (16.4):** every positive pricing vector gives the same
present-value price for each security at every contingency where it trades. -/
theorem lemma_16_11a_formula (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) {n : N} {s : S} (h : A.trades n s) :
    A.price n s = presentValuePrice T A π n s := by
  classical
  have hy := buyAndHold_legitimate T A ht h
  have he := hπ.2 _ ((mem_transferSpace A _).mpr ⟨buyAndHold T n s, hy, rfl⟩)
  rw [transfer_presentValue_identity T A ht] at he
  simp [buyAndHold_change T A ht, ite_and, Finset.sum_ite_irrel] at he
  unfold presentValuePrice
  apply (eq_div_iff (hπ.1 n).ne').mpr
  linarith

omit [Fintype S] in
/-- A nonnegative dividend stream has positive future value exactly when some strict
successor pays a positive dividend; no positive payout is required at the current node. -/
theorem futureDividendValue_pos_iff (T : EventTree N) (A : Securities N S)
    {π : N → ℝ} (hπ : ∀ n, 0 < π n) (hd : ∀ n s, 0 ≤ A.dividend n s) (n : N) (s : S) :
    0 < futureDividendValue T A π n s ↔
      ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s := by
  classical
  have hn : ∀ m ∈ (Finset.univ : Finset N),
      0 ≤ if StrictDescendant T n m then π m * A.dividend m s else 0 := by
    intro m _
    split_ifs
    · exact mul_nonneg (hπ m).le (hd m s)
    · exact le_rfl
  rw [futureDividendValue, Finset.sum_pos_iff_of_nonneg hn]
  constructor
  · rintro ⟨m, _, hm⟩
    by_cases h : StrictDescendant T n m
    · refine ⟨m, h, ?_⟩
      simp only [h, ite_true] at hm
      exact (mul_pos_iff_of_pos_left (hπ m)).mp hm
    · simp [h] at hm
  · rintro ⟨m, hm, hdpos⟩
    exact ⟨m, Finset.mem_univ m, by simp [hm, mul_pos (hπ m) hdpos]⟩

/-- **Lemma 16.11(a), positivity:** a viable security has positive price precisely
when it pays at some strict successor. Defunct securities have zero value. -/
theorem lemma_16_11a_positive (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hd : ∀ n s, 0 ≤ A.dividend n s) {n : N} {s : S} (h : A.trades n s) :
    0 < A.price n s ↔ ∃ m, StrictDescendant T n m ∧ 0 < A.dividend m s := by
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  rw [lemma_16_11a_formula T A ht hπ h, presentValuePrice,
    div_pos_iff_of_pos_right (hπ.1 n)]
  exact futureDividendValue_pos_iff T A hπ.1 hd n s

/-- Formula (16.4) implies nonnegative prices at all trading contingencies. -/
theorem viable_security_price_nonnegative (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (hv : Viable A)
    (hd : ∀ n s, 0 ≤ A.dividend n s) {n : N} {s : S} (h : A.trades n s) :
    0 ≤ A.price n s := by
  classical
  obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
  rw [lemma_16_11a_formula T A ht hπ h, presentValuePrice]
  apply div_nonneg _ (hπ.1 n).le
  apply Finset.sum_nonneg
  intro m _
  split_ifs
  · exact mul_nonneg (hπ.1 m).le (hd m s)
  · exact le_rfl

end Kreps.TimeAndUncertainty
