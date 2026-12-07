/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.TreeTransfers

/-!
# Cash-flow values within an event subtree

Kreps I, Proposition 16.13, pp. 414–416. Extending trading at present-value prices
preserves every originally legitimate plan's cash flows. A portfolio restricted to
one successor subtree has zero total state-price value, giving the liquidation
identity used in the successor-rank argument.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {N S : Type*}

/-- An ancestor of an ancestor is an ancestor on the primitive predecessor tree. -/
theorem ancestry_trans (T : EventTree N) {a b c : N}
    (hab : a ∈ ancestry T b) (hbc : b ∈ ancestry T c) : a ∈ ancestry T c := by
  induction c using (measure T.date).wf.induction with
  | h c ih =>
    cases hp : T.predecessor c with
    | none =>
      have hc := T.root_unique c hp
      subst c
      have hb : b = T.root := by simpa [ancestry_root] using hbc
      exact hb ▸ hab
    | some p =>
      rw [ancestry_step T hp, List.mem_cons] at hbc ⊢
      rcases hbc with rfl | hb
      · exact (List.mem_cons.mp (ancestry_step T hp ▸ hab))
      · exact Or.inr (ih p (T.earlier c p hp) hb)

/-- Strict ancestral order strictly increases the date rank. -/
theorem strictDescendant_date_lt (T : EventTree N) {n m : N}
    (h : StrictDescendant T n m) : T.date n < T.date m := by
  cases hp : T.predecessor m with
  | none =>
    have hm := T.root_unique m hp
    subst m
    exact (not_strictDescendant_root T n h).elim
  | some p =>
    exact (ancestor_date_le T ((strictDescendant_step T hp n).mp h)).trans_lt
      (T.earlier m p hp)

/-- Distinct immediate successors cannot lie in each other's subtrees. -/
theorem siblings_ancestry_iff (T : EventTree N) {n m p : N}
    (hn : T.predecessor n = some p) (hm : T.predecessor m = some p) :
    n ∈ ancestry T m ↔ n = m := by
  rw [ancestry_step T hm, List.mem_cons]
  exact ⟨fun h => h.resolve_right (not_mem_predecessor_ancestry T hn), Or.inl⟩

open Classical in
/-- Keep a portfolio only in the selected subtree, including its initial node. -/
noncomputable def cutPortfolio (T : EventTree N) (n : N) (y : N → S → ℝ)
    (m : N) (s : S) : ℝ := if n ∈ ancestry T m then y m s else 0

open Classical in
/-- Cutting a portfolio removes precisely the holdings entering the subtree's first node. -/
theorem inherited_cutPortfolio (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (y : N → S → ℝ) (s : S) :
    inherited A (cutPortfolio T n y) m s =
      if StrictDescendant T n m then inherited A y m s else 0 := by
  cases hp : T.predecessor m with
  | none => simp [inherited, ht, hp]
  | some p => simp [inherited, ht, hp, cutPortfolio, strictDescendant_step T hp]

variable [Fintype S]

/-- The value of inherited securities, including the dividend just paid at that node. -/
def inheritedValue (A : Securities N S) (y : N → S → ℝ) (n : N) : ℝ :=
  ∑ s, inherited A y n s * (A.price n s + A.dividend n s)

open Classical in
/-- Cutting removes the subtree-entry liquidation value and otherwise preserves its cash flows. -/
theorem cutPortfolio_transfer (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (y : N → S → ℝ) :
    transfer A (cutPortfolio T n y) m =
      (if n ∈ ancestry T m then transfer A y m else 0) -
        (if m = n then inheritedValue A y m else 0) := by
  classical
  by_cases hm : m = n
  · subst m
    simp only [transfer, inherited_cutPortfolio T A ht, StrictDescendant,
      ne_eq, not_true_eq_false, and_false, ite_false, cutPortfolio, self_mem_ancestry,
      ite_true, inheritedValue]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · by_cases hn : n ∈ ancestry T m
    · simp [transfer, inherited_cutPortfolio T A ht, cutPortfolio, StrictDescendant,
        hn, hm, Ne.symm hm]
    · simp [transfer, inherited_cutPortfolio T A ht, cutPortfolio, StrictDescendant, hn, hm]

variable [Fintype N]

/-- Extend every trading opportunity, quoting the present value of the original dividends. -/
noncomputable def tradingExtension (T : EventTree N) (A : Securities N S) (π : N → ℝ) :
    Securities N S := { A with trades := fun _ _ => True, price := presentValuePrice T A π }

/-- The chosen positive state-price vector prices every portfolio in the extended market. -/
theorem tradingExtension_pricing (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n) :
    π ∈ PricingVectors (transferSpace (tradingExtension T A π)) := by
  apply presentValue_pricing T (tradingExtension T A π) ht hπ
  intro n s _
  rfl

/-- Extended prices agree wherever trades occur, so every original legitimate plan has
exactly the same cash flows after trading opportunities are extended. -/
theorem tradingExtension_transfer (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) {y : N → S → ℝ} (hy : Legitimate A y) :
    transfer (tradingExtension T A π) y = transfer A y := by
  funext n
  apply Finset.sum_congr rfl
  intro s _
  change presentValuePrice T A π n s * (inherited A y n s - y n s) +
      inherited A y n s * A.dividend n s =
    A.price n s * (inherited A y n s - y n s) + inherited A y n s * A.dividend n s
  by_cases hs : A.trades n s
  · rw [lemma_16_11a_formula T A ht hπ hs]
  · rw [hy n s hs]
    simp

/-- Extending trading opportunities at the derived prices cannot remove an attainable transfer. -/
theorem tradingExtension_space_le (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) :
    transferSpace A ≤ transferSpace (tradingExtension T A π) := by
  intro ξ hξ
  obtain ⟨y, hy, he⟩ := (mem_transferSpace _ _).mp hξ
  exact (mem_transferSpace _ _).mpr ⟨y, fun _ _ h => (h trivial).elim,
    (tradingExtension_transfer T A ht hπ hy).trans he⟩

/-- In a complete market the trading extension leaves the entire attainable space unchanged. -/
theorem tradingExtension_space_eq (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A))
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1) :
    transferSpace (tradingExtension T A π) = transferSpace A := by
  let : Nonempty N := ⟨T.root⟩
  apply le_antisymm ?_ (tradingExtension_space_le T A ht hπ)
  intro ξ hξ
  exact (complete_mem_iff hπ hd ξ).mpr ((tradingExtension_pricing T A ht hπ.1).2 ξ hξ)

open Classical in
/-- The state-price value of all cash flows in a node's subtree, including that node. -/
noncomputable def subtreeValue (T : EventTree N) (π ξ : N → ℝ) (n : N) : ℝ :=
  ∑ m, if n ∈ ancestry T m then π m * ξ m else 0

/-- Subtree valuation is additive in the transfer stream. -/
theorem subtreeValue_add (T : EventTree N) (π ξ η : N → ℝ) (n : N) :
    subtreeValue T π (ξ + η) n = subtreeValue T π ξ n + subtreeValue T π η n := by
  classical
  simp only [subtreeValue, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp

open Classical in
/-- A single payment contributes exactly when its node lies in the selected subtree. -/
theorem subtreeValue_single (T : EventTree N) (π : N → ℝ) (n m : N) (a : ℝ) :
    subtreeValue T π (Pi.single m a) n =
      if n ∈ ancestry T m then π m * a else 0 := by
  classical
  unfold subtreeValue
  have he : ∀ k, (if n ∈ ancestry T k then π k * (Pi.single m a : N → ℝ) k else 0) =
      if k = m then (if n ∈ ancestry T k then π k * a else 0) else 0 := by
    intro k
    by_cases hk : k = m <;> simp [hk]
  simp_rw [he]
  simp

open Classical in
/-- A root-financed unit claim affects exactly its own immediate-successor subtree. -/
theorem subtreeValue_root_claim (T : EventTree N) (π : N → ℝ) (a : ℝ) {n m p : N}
    (hn : T.predecessor n = some p) (hm : T.predecessor m = some p) :
    subtreeValue T π (Pi.single T.root a + Pi.single m 1) n =
      if n = m then π m else 0 := by
  have hnr : n ≠ T.root := by
    intro he
    rw [he, T.root_predecessor] at hn
    cases hn
  rw [subtreeValue_add, subtreeValue_single, subtreeValue_single]
  simp [ancestry_root, hnr, siblings_ancestry_iff T hn hm]

/-- The subtree's cash-flow value equals the value of the securities entering its first node.
This derives the liquidation identity from the primitive cash-flow and present-value formulas. -/
theorem subtree_value_eq_inherited (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) {π : N → ℝ} (hπ : ∀ n, 0 < π n)
    (y : N → S → ℝ) (n : N) :
    subtreeValue T π (transfer (tradingExtension T A π) y) n =
      π n * inheritedValue (tradingExtension T A π) y n := by
  classical
  have hp := tradingExtension_pricing T A ht hπ
  have hl : Legitimate (tradingExtension T A π) (cutPortfolio T n y) :=
    fun _ _ h => (h trivial).elim
  have hz := hp.2 _ ((mem_transferSpace _ _).mpr ⟨cutPortfolio T n y, hl, rfl⟩)
  simp only [dotProduct, cutPortfolio_transfer T (tradingExtension T A π) ht,
    mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib] at hz
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
  exact sub_eq_zero.mp hz

end Kreps.TimeAndUncertainty
