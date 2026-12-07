/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.EventTree
import TimeAndUncertainty.Viability

/-!
# Summing cash flows on an event tree

Kreps I, Lemma 16.11 and Problem 16.5, pp. 411–412 and 433. Holdings telescope into
past changes. Exchanging the finite sums then expresses the value of all cash flows
in terms of each trading increment and the strictly future dividends of that security.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- The change in holdings at a node, after paying inherited dividends. -/
def positionChange (A : Securities N S) (y : N → S → ℝ) (n : N) (s : S) : ℝ :=
  y n s - inherited A y n s

/-- A legitimate plan has zero position change where a security cannot trade. -/
theorem positionChange_zero {A : Securities N S} {y : N → S → ℝ}
    (hy : Legitimate A y) {n : N} {s : S} (h : ¬ A.trades n s) :
    positionChange A y n s = 0 := by
  simp [positionChange, hy n s h]

/-- Holdings telescope into changes along the actual ancestral chain. -/
theorem positionChange_sum_ancestry [DecidableEq N] (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (y : N → S → ℝ) (n : N) (s : S) :
    ∑ m ∈ (ancestry T n).toFinset, positionChange A y m s = y n s := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      have hn := T.root_unique n hp
      subst n
      simp [ancestry_root, positionChange, inherited, ht, T.root_predecessor]
    | some p =>
      have hn : n ∉ (ancestry T p).toFinset := by
        simpa using not_mem_predecessor_ancestry T hp
      rw [ancestry_step T hp, List.toFinset_cons, Finset.sum_insert hn,
        ih p (T.earlier n p hp)]
      simp [positionChange, inherited, ht, hp]

variable [Fintype N]

open Classical in
/-- Inherited holdings sum precisely the changes at strict predecessor contingencies. -/
theorem inherited_eq_sum (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (y : N → S → ℝ) (n : N) (s : S) :
    inherited A y n s = ∑ m, if StrictDescendant T m n then positionChange A y m s else 0 := by
  classical
  cases hp : T.predecessor n with
  | none =>
    have hn := T.root_unique n hp
    subst n
    simp [inherited, ht, T.root_predecessor, not_strictDescendant_root]
  | some p =>
    simp only [inherited, ht, hp, Option.elim_some, strictDescendant_step T hp]
    rw [← positionChange_sum_ancestry T A ht y p s]
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp

/-- The undiscounted state-price value of strictly future dividends. -/
noncomputable def futureDividendValue (T : EventTree N) (A : Securities N S)
    (π : N → ℝ) (n : N) (s : S) : ℝ := by
  classical
  exact ∑ m, if StrictDescendant T n m then π m * A.dividend m s else 0

/-- Formula (16.4): divide future dividend value by the current contingency price. -/
noncomputable def presentValuePrice (T : EventTree N) (A : Securities N S)
    (π : N → ℝ) (n : N) (s : S) : ℝ := futureDividendValue T A π n s / π n

/-- Reordering dividend payments by the trades that created the inherited positions. -/
theorem weighted_inherited_dividends (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (π : N → ℝ) (y : N → S → ℝ) (s : S) :
    (∑ n, π n * (inherited A y n s * A.dividend n s)) =
      ∑ m, positionChange A y m s * futureDividendValue T A π m s := by
  classical
  simp only [inherited_eq_sum T A ht, futureDividendValue, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring

variable [Fintype S]

/-- The finite-tree telescoping identity behind Lemma 16.11 and Problem 16.5. -/
theorem transfer_presentValue_identity (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (π : N → ℝ) (y : N → S → ℝ) :
    π ⬝ᵥ transfer A y = ∑ n, ∑ s, positionChange A y n s *
      (futureDividendValue T A π n s - π n * A.price n s) := by
  classical
  calc
    π ⬝ᵥ transfer A y = ∑ s, ((∑ n, π n * (inherited A y n s * A.dividend n s)) -
        ∑ n, π n * A.price n s * positionChange A y n s) := by
      simp only [dotProduct, transfer, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro n _
      unfold positionChange
      ring
    _ = ∑ s, ∑ n, positionChange A y n s *
        (futureDividendValue T A π n s - π n * A.price n s) := by
      simp only [weighted_inherited_dividends T A ht, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro n _
      ring
    _ = _ := Finset.sum_comm

/-- **Lemma 16.11(b), orthogonality:** the source's present-value formula prices every
legitimate portfolio at zero, even when securities trade only at selected contingencies. -/
theorem presentValue_pricing (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    (hq : ∀ n s, A.trades n s → A.price n s = presentValuePrice T A π n s) :
    π ∈ PricingVectors (transferSpace A) := by
  refine ⟨hπ, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_transferSpace A x).mp hx
  rw [transfer_presentValue_identity T A ht]
  apply Finset.sum_eq_zero
  intro n _
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : A.trades n s
  · rw [hq n s h, presentValuePrice, mul_div_cancel₀ _ (hπ n).ne', sub_self, mul_zero]
  · rw [positionChange_zero hy h, zero_mul]

/-- **Lemma 16.11(b):** the present-value construction gives an economically viable market. -/
theorem lemma_16_11b (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    (hq : ∀ n s, A.trades n s → A.price n s = presentValuePrice T A π n s) :
    Viable A ∧ π ∈ PricingVectors (transferSpace A) := by
  let : Nonempty N := ⟨T.root⟩
  have hp := presentValue_pricing T A ht hπ hq
  exact ⟨viable_of_pricing hp, hp⟩

end Kreps.TimeAndUncertainty
