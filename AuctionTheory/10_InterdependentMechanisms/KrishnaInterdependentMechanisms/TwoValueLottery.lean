/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentMechanisms.TwoValueEnvironment

/-!
# A mechanism with several equilibria

Krishna, *Auction Theory*, Problem 10.2, p. 154.

* `problemMechanism`: the mechanism of the problem.
* `problem_10_2_a`: it is incentive compatible and individually rational; expected payoffs are
  zero.
* `problem_10_2_b`: its expected revenue in the truthful equilibrium is `18`, the expected highest
  value.
* `problem_10_2_c`: all equilibria, also in mixed strategies. A buyer with the value `10` always
  reports it. A buyer with the value `20` may report `10` with any probability, as long as at most
  one of the two buyers does so. `problem_10_2_c_pure`: there are three equilibria in pure
  strategies.
* `problem_10_2_c_participation`: in every other equilibrium than the truthful one, one buyer has a
  negative expected payoff.
-/

namespace Krishna.InterdependentMechanisms

open Krishna.Foundations Krishna.MechanismDesign

/-- **The mechanism of Problem 10.2** (Krishna, p. 154). Payments are expected payments over the
random choice of the winner. If both report `20`, one of them, chosen at random, gets the object and
pays `20`. If both report `10`, the one who gets it pays `19` and the other pays `9`, which is `14`
on average. If the reports differ, the buyer who reports `20` gets the object and pays `20`, and the
other receives `6`. -/
noncomputable def problemMechanism : Mechanism TwoTypes where
  alloc b i := if b 0 = b 1 then 1 / 2 else if b i = 1 then 1 else 0
  pay b i := if b 0 = b 1 then (if b i = 1 then 1 / 2 * 20 else 1 / 2 * 19 + 1 / 2 * 9)
    else if b i = 1 then 20 else -6

/-- The payoffs when buyer `i` reports `a`, the other reports `b`, and the values are `s`, `t`. -/
theorem problemMechanism_payoff (i a b s t : Fin 2) :
    outcomePayoff problemMechanism twoValues i (profileOf i a b) (profileOf i s t) =
      if a = b then (if a = 1 then tenTwenty s / 2 - 10 else tenTwenty s / 2 - 14)
        else if a = 1 then tenTwenty s - 20 else 6 := by
  have h : (profileOf i a b 0 = profileOf i a b 1) ↔ a = b := by
    revert i a b
    decide
  have h2 : profileOf i a b i = a := ite_eq_left rfl
  rw [outcomePayoff, twoValues_profileOf, ite_eq_left rfl]
  simp only [problemMechanism, h, h2]
  split_ifs <;> ring

variable (h0 : 0 ≤ (2 / 5 : ℝ)) (h1 : (2 / 5 : ℝ) ≤ 1)

/-- The expected payoff of buyer `i` with the value `s` who reports `a`, when the others tell the
truth. -/
theorem problem_10_2_interim (i s a : Fin 2) :
    interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues (truthful TwoTypes) i s a =
      if s = 0 ∧ a = 1 then -7 else 0 := by
  rw [sameLaw_interim]
  simp only [playAt_truthful, update_profileOf, problemMechanism_payoff, Fin.sum_univ_two]
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  rcases h01 s with rfl | rfl <;> rcases h01 a with rfl | rfl <;> norm_num [tenTwenty]

/-- **Problem 10.2(a)** (Krishna, p. 154). The mechanism is incentive compatible and individually
rational: truth-telling is a Bayesian-Nash equilibrium, and all expected payoffs are zero. A buyer
with the value `20` is indifferent between his two reports. -/
theorem problem_10_2_a :
    IsBayesEq (sameLaw (2 / 5) h0 h1) problemMechanism twoValues (truthful TwoTypes) ∧
      ∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues
        (truthful TwoTypes) i s s = 0 := by
  have hz : ∀ i s, interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues
      (truthful TwoTypes) i s s = 0 := by
    intro i s
    rw [problem_10_2_interim]
    refine ite_eq_right fun h => ?_
    exact zero_ne_one (h.1.symm.trans h.2)
  refine ⟨fun i s b => ?_, hz⟩
  refine le_of_le_of_eq ?_ (hz i s).symm
  rw [problem_10_2_interim]
  split_ifs <;> norm_num

/-- **Problem 10.2(b)** (Krishna, p. 154). The expected revenue in the truthful equilibrium is `18`,
the expected highest value. -/
theorem problem_10_2_b :
    revenue (sameLaw (2 / 5) h0 h1) problemMechanism (truthful TwoTypes) = 18 ∧
      surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
  have hs : surplus (sameLaw (2 / 5) h0 h1) twoValues = 18 := by
    rw [sameLaw_surplus]; norm_num
  refine ⟨?_, hs⟩
  rw [← hs]
  refine revenue_eq_surplus (fun x => ⟨⟨fun i => ?_, ?_⟩, fun i hi k => ?_⟩)
    (problem_10_2_a h0 h1).2
  · simp only [problemMechanism]
    split_ifs <;> norm_num
  · simp only [problemMechanism, playAt_truthful, Fin.sum_univ_two]
    have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (x 0) with h | h <;> rcases h01 (x 1) with h' | h' <;> norm_num [h, h']
  · have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    simp only [problemMechanism, playAt_truthful] at hi
    unfold twoValues tenTwenty
    rcases h01 (x 0) with h | h <;> rcases h01 (x 1) with h' | h' <;>
      rcases h01 i with rfl | rfl <;> rcases h01 k with rfl | rfl <;>
        first
          | (norm_num [h, h']; done)
          | norm_num [h, h'] at hi

/-! ### All equilibria -/

/-- The probability of the report `b` for a buyer who reports `10` with probability `w`. -/
def reportWeight (w : ℝ) (b : Fin 2) : ℝ := if b = 0 then w else 1 - w

/-- The expected payoff of buyer `i` with the value `s` from the report `a`, when the other buyer
reports `10` with probability `w t` if his value is `t`. -/
noncomputable def mixedPayoff (i s a : Fin 2) (w : Fin 2 → ℝ) : ℝ :=
  ∑ t, (if s = t then 2 / 5 else 1 - 2 / 5) * ∑ b, reportWeight (w t) b *
    outcomePayoff problemMechanism twoValues i (profileOf i a b) (profileOf i s t)

/-- **Equilibrium in mixed strategies.** `r i s` is the probability with which buyer `i` with the
value `s` reports `10`. Every report that is made with positive probability is a best one. -/
def IsMixedEq (r : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i s, 0 ≤ r i s ∧ r i s ≤ 1) ∧
    ∀ i s a, 0 < reportWeight (r i s) a → ∀ b, mixedPayoff i s b (r (1 - i)) ≤
      mixedPayoff i s a (r (1 - i))

/-- The payoffs from both reports at both values. -/
theorem mixedPayoff_eq (i : Fin 2) (w : Fin 2 → ℝ) :
    mixedPayoff i 0 0 w = 6 - 15 * (2 / 5 * w 0 + 3 / 5 * w 1) ∧
      mixedPayoff i 0 1 w = -5 - 5 * (2 / 5 * w 0 + 3 / 5 * w 1) ∧
      mixedPayoff i 1 0 w = 6 - 10 * (3 / 5 * w 0 + 2 / 5 * w 1) ∧
      mixedPayoff i 1 1 w = 0 := by
  simp only [mixedPayoff, reportWeight, problemMechanism_payoff, Fin.sum_univ_two, tenTwenty,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Problem 10.2(c)** (Krishna, p. 154): yes. The equilibria are the following: buyers with the
value `10` report it, and at most one of the buyers reports `10` with positive probability when his
value is `20`. That probability is arbitrary. -/
theorem problem_10_2_c (r : Fin 2 → Fin 2 → ℝ) : IsMixedEq r ↔
    (∀ i s, 0 ≤ r i s ∧ r i s ≤ 1) ∧ (∀ i, r i 0 = 1) ∧ (r 0 1 = 0 ∨ r 1 1 = 0) := by
  unfold IsMixedEq
  refine and_congr_right fun hr => ?_
  have w0 : ∀ w, reportWeight w 0 = w := fun w => rfl
  have w1 : ∀ w, reportWeight w 1 = 1 - w := fun w => rfl
  constructor
  · intro h
    have hlow : ∀ i, r i 0 = 1 := by
      intro i
      by_contra hne
      have h2 := h i 0 1 (by rw [w1]; linarith [lt_of_le_of_ne (hr i 0).2 hne]) 0
      rw [(mixedPayoff_eq i _).1, (mixedPayoff_eq i _).2.1] at h2
      linarith [(hr (1 - i) 0).2, (hr (1 - i) 1).2]
    refine ⟨hlow, ?_⟩
    by_contra hne
    rw [not_or] at hne
    have h2 := h 0 1 0 (by rw [w0]; exact lt_of_le_of_ne (hr 0 1).1 (Ne.symm hne.1)) 1
    rw [(mixedPayoff_eq 0 _).2.2.1, (mixedPayoff_eq 0 _).2.2.2, hlow] at h2
    have h3 : 0 < r 1 1 := lt_of_le_of_ne (hr 1 1).1 (Ne.symm hne.2)
    have h4 : r (1 - 0) 1 = r 1 1 := rfl
    linarith
  · rintro ⟨hlow, hhigh⟩ i s a ha b
    obtain ⟨e1, e2, e3, e4⟩ := mixedPayoff_eq i (r (1 - i))
    have h5 := (hr (1 - i) 1)
    have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    rw [hlow] at e1 e2 e3
    rcases h01 s with rfl | rfl <;> rcases h01 a with rfl | rfl <;>
      rcases h01 b with rfl | rfl
    · exact le_rfl
    · linarith
    · rw [w1, hlow, sub_self] at ha
      exact absurd ha (lt_irrefl _)
    · exact le_rfl
    · exact le_rfl
    · -- buyer `i` reports `10` at the value `20`, so the other does not
      rw [w0] at ha
      have h6 : r (1 - i) 1 = 0 := by
        rcases h01 i with rfl | rfl
        · exact hhigh.resolve_left ha.ne'
        · exact hhigh.resolve_right ha.ne'
      rw [e3, e4, h6]
      norm_num
    · rw [e3, e4]
      linarith
    · exact le_rfl

/-- Pure strategies as mixed strategies. -/
theorem isBayesEq_iff_isMixedEq (β : ∀ i, TwoTypes i → TwoTypes i) :
    IsBayesEq (sameLaw (2 / 5) h0 h1) problemMechanism twoValues β ↔
      IsMixedEq fun i s => if β i s = 0 then 1 else 0 := by
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hw : ∀ i (s a : Fin 2), reportWeight (if β i s = 0 then 1 else 0) a =
      if a = β i s then 1 else 0 := by
    intro i s a
    unfold reportWeight
    rcases h01 (β i s) with h | h <;> rcases h01 a with rfl | rfl <;> norm_num [h]
  have hpay : ∀ i (s a : Fin 2), mixedPayoff i s a (fun s => if β (1 - i) s = 0 then 1 else 0) =
      interimPayoff (sameLaw (2 / 5) h0 h1) problemMechanism twoValues β i s a := by
    intro i s a
    rw [sameLaw_interim, mixedPayoff]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    simp only [hw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact ite_eq_left rfl
    · rw [Function.update_of_ne hj]
      obtain rfl : j = 1 - i := by omega
      change (if _ then _ else _) = β (1 - i) (if _ then _ else _)
      rw [ite_eq_right hj, ite_eq_right hj]
  constructor
  · refine fun h => ⟨fun i s => by dsimp only; split_ifs <;> norm_num, fun i s a ha b => ?_⟩
    rw [hw] at ha
    have : a = β i s := by
      by_contra hne
      rw [ite_eq_right hne] at ha
      exact lt_irrefl _ ha
    rw [hpay, hpay, this]
    exact h i s b
  · intro h i s b
    have h2 := h.2 i s (β i s) (by rw [hw, ite_eq_left rfl]; exact one_pos) b
    rwa [hpay, hpay] at h2

/-- **Problem 10.2(c), pure strategies** (Krishna, p. 154). Strategies are a Bayesian-Nash
equilibrium if and only if both buyers report the value `10` truthfully, and at least one of them
reports the value `20` truthfully. So there are two equilibria that are not truthful: in each of
them one buyer always reports `10`. -/
theorem problem_10_2_c_pure (β : ∀ i, TwoTypes i → TwoTypes i) :
    IsBayesEq (sameLaw (2 / 5) h0 h1) problemMechanism twoValues β ↔
      (∀ i, β i 0 = 0) ∧ (β 0 1 = 1 ∨ β 1 1 = 1) := by
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have h2 : ∀ z : Fin 2, (if z = 0 then (1 : ℝ) else 0) = 0 ↔ z = 1 := by
    intro z
    rcases h01 z with rfl | rfl <;> norm_num
  have h3 : ∀ z : Fin 2, (if z = 0 then (1 : ℝ) else 0) = 1 ↔ z = 0 := by
    intro z
    rcases h01 z with rfl | rfl <;> norm_num
  rw [isBayesEq_iff_isMixedEq, problem_10_2_c]
  simp only [h2, h3]
  exact and_iff_right fun i s => by split_ifs <;> norm_num

/-- **The other equilibria violate individual rationality.** If the other buyer reports `10` with
probability `w` at the value `20`, a truthful buyer with the value `10` has the expected payoff
`-9 w`. So the truthful equilibrium is the only one in which both buyers want to participate. -/
theorem problem_10_2_c_participation {r : Fin 2 → Fin 2 → ℝ} (h : IsMixedEq r) :
    (∀ i, mixedPayoff i 0 0 (r (1 - i)) = -9 * r (1 - i) 1) ∧
      ((∀ i, 0 ≤ mixedPayoff i 0 0 (r (1 - i))) ↔ ∀ i, r i 1 = 0) := by
  obtain ⟨hr, hlow, -⟩ := (problem_10_2_c r).1 h
  have hp : ∀ i, mixedPayoff i 0 0 (r (1 - i)) = -9 * r (1 - i) 1 := by
    intro i
    rw [(mixedPayoff_eq i _).1, hlow]
    ring
  refine ⟨hp, fun h2 i => ?_, fun h2 i => by rw [hp, h2, mul_zero]⟩
  have h3 := h2 (1 - i)
  rw [hp, sub_sub_cancel] at h3
  linarith [(hr i 1).1]

end Krishna.InterdependentMechanisms
