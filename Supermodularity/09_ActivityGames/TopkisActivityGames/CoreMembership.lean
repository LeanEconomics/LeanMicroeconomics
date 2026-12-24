/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Data.Finset.Sum
import TopkisActivityGames.SelectionGame

/-!
# Membership in the core of an activity selection game

Topkis, *Supermodularity and Complementarity*, Section 5.5.4 (pp. 255-256): a minimum cut decides
whether a feasible payoff vector `y` is in the core of an activity selection game.

The nodes of the network are the players, the activities, a source and a sink. The network is the
one of the selection problem of Section 3.7.3 (project 05) with the set `ι ⊕ A` of players and
activities, the return `-y i` for "selecting" player `i`, the return `r j` for activity `j`, and
the cost `M` if a private activity is selected without its owner. The capacities are those of the
book, `claim_5_5_4_network`; an edge from a node to itself, where the book has no edge, is never in
a cut.

* `coreGap`: the book's `h(y, S, X)`; `claim_5_5_4_gap_value`: `f(S)` is the payoff of `S` plus the
  maximum of `h(y, S, X)` over `X`.
* `claim_5_5_4_core_iff`: `y` is in the core if and only if `h ≤ 0` everywhere.
* `claim_5_5_4_cut_capacity`, `claim_5_5_4_cut_iff`: the capacity of a cut, and minimum cuts as
  maximizers of `h`.
* `theorem_5_5_1`, `theorem_5_5_1_iff`: the membership theorem.
* `claim_5_5_4_trading_membership`: the test for the trading game.
-/

namespace Topkis.ActivityGames

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics Topkis.ConvexGames
open Topkis.NetworksPlanning

variable {ι A : Type*}

/-- The returns in the network of p. 255 as a selection problem: `-y i` for player `i` and `r j` for
activity `j`. -/
def memberReturns (y : ι → ℝ) (r : A → ℝ) : ι ⊕ A → ℝ := Sum.elim (fun i => -y i) r

/-- The costs in the network of p. 255 as a selection problem: `b j k` for two activities, and `M`
for a private activity without its owner. -/
def memberCosts [DecidableEq ι] (o : A → Option ι) (b : A → A → ℝ) (M : ℝ) : ι ⊕ A → ι ⊕ A → ℝ
  | Sum.inr j, Sum.inr k => b j k
  | Sum.inr j, Sum.inl i => if o j = some i then M else 0
  | Sum.inl _, _ => 0

/-- The **network for the membership problem** (Topkis, p. 255); the source is `Sum.inr false` and
the sink is `Sum.inr true`. -/
noncomputable def membershipNetwork [DecidableEq ι] (o : A → Option ι) (y : ι → ℝ) (r : A → ℝ)
    (b : A → A → ℝ) (M : ℝ) : (ι ⊕ A) ⊕ Bool → (ι ⊕ A) ⊕ Bool → ℝ :=
  selectionNetwork (memberReturns y r) (memberCosts o b M)

/-- The set `S ∪ X ∪ {s}` of nodes. -/
def memberCut [DecidableEq ι] [DecidableEq A] (S : Finset ι) (X : Finset A) :
    Finset ((ι ⊕ A) ⊕ Bool) := addSource (S.disjSum X)

variable [DecidableEq ι]

/-- **The capacities of the network** (Topkis, p. 255), for a player `i` and activities `j`, `k`. -/
theorem claim_5_5_4_network (o : A → Option ι) (y : ι → ℝ) (r : A → ℝ) (b : A → A → ℝ) (M : ℝ)
    (i i' : ι) (j k : A) :
    (y i < 0 → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inl i)) = -y i) ∧
    (0 ≤ y i → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inl i)) = 0) ∧
    (0 < y i → membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inr true) = y i) ∧
    (y i ≤ 0 → membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inr true) = 0) ∧
    (0 < r j → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inr j)) = r j) ∧
    (r j ≤ 0 → membershipNetwork o y r b M (Sum.inr false) (Sum.inl (Sum.inr j)) = 0) ∧
    (r j < 0 → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inr true) = -r j) ∧
    (0 ≤ r j → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inr true) = 0) ∧
    membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr k)) = b j k ∧
    (o j = some i → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) = M) ∧
    (o j ≠ some i → membershipNetwork o y r b M (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl i)) = 0) ∧
    membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i')) = 0 ∧
    membershipNetwork o y r b M (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := by
  simp only [membershipNetwork, selectionNetwork, memberReturns, memberCosts, Sum.elim_inl,
    Sum.elim_inr, neg_neg, and_true, true_and]
  exact ⟨fun h => by simp [h], fun h => by simp [not_lt.2 h], fun h => by simp [h],
    fun h => by simp [not_lt.2 h], fun h => by simp [h], fun h => by simp [not_lt.2 h],
    fun h => by simp [h], fun h => by simp [not_lt.2 h], fun h => by simp [h],
    fun h => by simp [h]⟩

variable [Fintype A]

/-- The number of selected private activities whose owners are outside `S`, times `M`; the function
`h(y, S, X)` of p. 255 is the profit of the selection `X` minus the payoff of `S` minus this
penalty. -/
def coreGap [DecidableEq A] (o : A → Option ι) (r : A → ℝ) (b : A → A → ℝ) (M : ℝ) (y : ι → ℝ)
    (S : Finset ι) (X : Finset A) : ℝ :=
  -∑ i ∈ S, y i + ∑ j ∈ X, r j - ∑ j ∈ X, ∑ k ∈ Xᶜ, b j k - (X \ available o S).card * M

variable [DecidableEq A] {o : A → Option ι} {r : A → ℝ} {b : A → A → ℝ} {M : ℝ} {y : ι → ℝ}

/-- `h(y, S, X)` in terms of the profit in the selection problem. -/
theorem coreGap_eq (S : Finset ι) (X : Finset A) : coreGap o r b M y S X =
    selectionProfit r b X - ∑ i ∈ S, y i - (X \ available o S).card * M := by
  rw [coreGap, selectionProfit, edgeCapacity]
  ring

/-- For selections from the available activities there is no penalty. -/
theorem coreGap_available {S : Finset ι} {X : Finset A} (hX : X ⊆ available o S) :
    coreGap o r b M y S X = selectionProfit r b X - ∑ i ∈ S, y i := by
  rw [coreGap_eq, Finset.sdiff_eq_empty_iff_subset.2 hX]
  simp

/-- `h(y, ∅, ∅) = 0` (Topkis, p. 256). -/
theorem coreGap_empty : coreGap o r b M y ∅ ∅ = 0 := by
  simp [coreGap]

/-- `h(y, S, X)` is at most the value of `S` minus its payoff. -/
theorem coreGap_le (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M) (S : Finset ι)
    (X : Finset A) : coreGap o r b M y S X ≤
      charFn o (selectionReturn r b) (selectionLevels A) S - ∑ i ∈ S, y i := by
  rw [claim_5_5_4_charFn]
  by_cases hX : X ⊆ available o S
  · rw [coreGap_available hX]
    exact sub_le_sub_right (le_maxProfit r b hX) _
  · have h1 : (1 : ℝ) ≤ (X \ available o S).card := by
      exact_mod_cast Finset.card_pos.2 (Finset.sdiff_nonempty.2 hX)
    have h2 := sum_le_positive r X
    have h3 := edgeCapacity_nonneg hb X Xᶜ
    have h4 := le_maxProfit r b (Finset.empty_subset (available o S))
    have h5 : selectionProfit r b ∅ = 0 := by simp [selectionProfit, edgeCapacity]
    have h6 : 0 ≤ ∑ j with 0 < r j, r j :=
      Finset.sum_nonneg fun j hj => (Finset.mem_filter.1 hj).2.le
    have h7 : M ≤ (X \ available o S).card * M := le_mul_of_one_le_left (h6.trans hM.le) h1
    rw [coreGap_eq, selectionProfit]
    linarith

/-- **The value of a coalition from `h`** (Topkis, p. 256): `f(S)` is the payoff of `S` plus the
maximum of `h(y, S, X)` over all selections `X`, available to `S` or not. -/
theorem claim_5_5_4_gap_value (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (S : Finset ι) : IsGreatest (Set.range (coreGap o r b M y S))
      (charFn o (selectionReturn r b) (selectionLevels A) S - ∑ i ∈ S, y i) := by
  refine ⟨?_, by rintro _ ⟨X, rfl⟩; exact coreGap_le hb hM S X⟩
  obtain ⟨X, hX⟩ := optimalSelections_nonempty r b (available o S)
  exact ⟨X, by rw [coreGap_available hX.1, claim_5_5_4_charFn, maxProfit_eq hX]⟩

/-- A coalition accepts the payoff vector if and only if `h(y, S, X) ≤ 0` for each selection `X`
(Topkis, p. 256). -/
theorem claim_5_5_4_accept_iff (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (S : Finset ι) : charFn o (selectionReturn r b) (selectionLevels A) S ≤ ∑ i ∈ S, y i ↔
      ∀ X, coreGap o r b M y S X ≤ 0 := by
  have h := claim_5_5_4_gap_value (o := o) (y := y) hb hM S
  constructor
  · intro h1 X
    linarith [h.2 ⟨X, rfl⟩]
  · intro h1
    obtain ⟨X, hX⟩ := h.1
    linarith [h1 X]

variable [Fintype ι]

/-- **The core from `h`** (Topkis, p. 256): a feasible payoff vector is in the core if and only if
`h(y, S, X) ≤ 0` for all coalitions `S` and all selections `X`. -/
theorem claim_5_5_4_core_iff (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (hy : ∑ i, y i = charFn o (selectionReturn r b) (selectionLevels A) Finset.univ) :
    y ∈ core (charFn o (selectionReturn r b) (selectionLevels A)) ↔
      ∀ S X, coreGap o r b M y S X ≤ 0 := by
  constructor
  · exact fun h S => (claim_5_5_4_accept_iff hb hM S).1 (h.2 S (Finset.subset_univ S))
  · exact fun h => ⟨hy, fun S _ => (claim_5_5_4_accept_iff hb hM S).2 (h S)⟩

/-- `h(y, S, X)` is the profit of the selection `S ∪ X` in the selection problem of the network. -/
theorem memberProfit_eq (S : Finset ι) (X : Finset A) :
    selectionProfit (memberReturns y r) (memberCosts o b M) (S.disjSum X) =
      coreGap o r b M y S X := by
  have hcompl : (S.disjSum X)ᶜ = Sᶜ.disjSum Xᶜ := by
    ext a
    rcases a with i | j <;> simp
  have h1 : ∑ j ∈ X, ∑ i ∈ Sᶜ, (if o j = some i then M else 0) =
      (X \ available o S).card * M := by
    have h2 : ∀ j ∈ X, ∑ i ∈ Sᶜ, (if o j = some i then M else 0) =
        if j ∈ available o S then 0 else M := fun j _ => by
      cases ho : o j with
      | none =>
        have : j ∈ available o S := mem_available.2 fun i hi => by simp [ho] at hi
        simp [this]
      | some k =>
        have : j ∈ available o S ↔ k ∈ S := by simp [mem_available, ho]
        by_cases hk : k ∈ S <;> simp [this, hk]
    rw [Finset.sum_congr rfl h2, Finset.sdiff_eq_filter, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ available o S <;> simp [hj]
  rw [selectionProfit, edgeCapacity, hcompl]
  simp only [Finset.sum_disjSum, memberReturns, memberCosts, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_neg_distrib, Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, h1,
    coreGap]
  ring

/-- **The capacity of a cut** (Topkis, p. 256): a constant minus `h(y, S, X)`. -/
theorem claim_5_5_4_cut_capacity (S : Finset ι) (X : Finset A) :
    cutCapacity (membershipNetwork o y r b M) (memberCut S X) =
      ∑ i with y i < 0, -y i + ∑ j with 0 < r j, r j - coreGap o r b M y S X := by
  rw [membershipNetwork, memberCut, claim_3_7_equation_1, memberProfit_eq]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Finset.sum_filter, memberReturns, Sum.elim_inl, Sum.elim_inr, neg_pos]
  congr!

omit [Fintype A] [Fintype ι] in
/-- **Each cut** in the network is `S ∪ X ∪ {s}` for a coalition `S` and a selection `X`. -/
theorem claim_5_5_4_cuts [Finite A] [Finite ι] {Z : Finset ((ι ⊕ A) ⊕ Bool)} :
    IsCut (Sum.inr false) (Sum.inr true) Z ↔ ∃ S X, Z = memberCut S X := by
  constructor
  · intro h
    obtain ⟨W, rfl⟩ := cut_eq_addSource h
    exact ⟨W.toLeft, W.toRight, by rw [memberCut, Finset.toLeft_disjSum_toRight]⟩
  · rintro ⟨S, X, rfl⟩
    exact addSource_isCut _

/-- **Minimum cuts** (Topkis, p. 256): `S ∪ X ∪ {s}` is a minimum cut if and only if `(S, X)`
maximizes `h(y, S, X)` over all coalitions and all selections. -/
theorem claim_5_5_4_cut_iff (S : Finset ι) (X : Finset A) :
    memberCut S X ∈ minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true) ↔
      ∀ S' X', coreGap o r b M y S' X' ≤ coreGap o r b M y S X := by
  constructor
  · rintro ⟨-, h⟩ S' X'
    have h1 := h _ (claim_5_5_4_cuts.2 ⟨S', X', rfl⟩)
    rw [claim_5_5_4_cut_capacity, claim_5_5_4_cut_capacity] at h1
    linarith
  · intro h
    refine ⟨claim_5_5_4_cuts.2 ⟨S, X, rfl⟩, fun Z hZ => ?_⟩
    obtain ⟨S', X', rfl⟩ := claim_5_5_4_cuts.1 hZ
    rw [claim_5_5_4_cut_capacity, claim_5_5_4_cut_capacity]
    linarith [h S' X']

/-- At a minimum cut `h(y, S', X') ≥ 0` (Topkis, p. 256). -/
theorem claim_5_5_4_gap_nonneg {S : Finset ι} {X : Finset A}
    (h : memberCut S X ∈ minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true)) :
    0 ≤ coreGap o r b M y S X := by
  rw [← coreGap_empty (o := o) (r := r) (b := b) (M := M) (y := y)]
  exact (claim_5_5_4_cut_iff S X).1 h ∅ ∅

/-- **Theorem 5.5.1** (Topkis, p. 256): let `y` be a feasible payoff vector and `S' ∪ X' ∪ {s}` a
minimum cut in the network of p. 255, where `M` exceeds the sum of the positive returns. If
`h(y, S', X') = 0` then `y` is in the core. If `h(y, S', X') > 0` then the coalition `S'` receives
less than `f(S')`, and `y` is not in the core. -/
theorem theorem_5_5_1 (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (hy : ∑ i, y i = charFn o (selectionReturn r b) (selectionLevels A) Finset.univ)
    {S' : Finset ι} {X' : Finset A} (hcut : memberCut S' X' ∈
      minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true)) :
    (coreGap o r b M y S' X' = 0 →
      y ∈ core (charFn o (selectionReturn r b) (selectionLevels A))) ∧
      (0 < coreGap o r b M y S' X' →
        ∑ i ∈ S', y i < charFn o (selectionReturn r b) (selectionLevels A) S' ∧
          y ∉ core (charFn o (selectionReturn r b) (selectionLevels A))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [claim_5_5_4_core_iff hb hM hy]
    exact fun S X => h ▸ (claim_5_5_4_cut_iff S' X').1 hcut S X
  · refine ⟨by linarith [coreGap_le (o := o) (y := y) hb hM S' X'], fun hc => ?_⟩
    exact absurd h (not_lt.2 ((claim_5_5_4_core_iff hb hM hy).1 hc S' X'))

/-- **Theorem 5.5.1** as an equivalence, with the size of the violation (Topkis, p. 256): the payoff
vector is in the core if and only if `h(y, S', X') = 0` at the minimum cut, and in all cases
`f(S')` is the payoff of `S'` plus `h(y, S', X')`. -/
theorem theorem_5_5_1_iff (hb : ∀ j k, 0 ≤ b j k) (hM : ∑ j with 0 < r j, r j < M)
    (hy : ∑ i, y i = charFn o (selectionReturn r b) (selectionLevels A) Finset.univ)
    {S' : Finset ι} {X' : Finset A} (hcut : memberCut S' X' ∈
      minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true)) :
    (y ∈ core (charFn o (selectionReturn r b) (selectionLevels A)) ↔
      coreGap o r b M y S' X' = 0) ∧
      charFn o (selectionReturn r b) (selectionLevels A) S' =
        ∑ i ∈ S', y i + coreGap o r b M y S' X' := by
  obtain ⟨h1, h2⟩ := theorem_5_5_1 hb hM hy hcut
  refine ⟨⟨fun h => ?_, h1⟩, ?_⟩
  · by_contra h0
    exact (h2 (lt_of_le_of_ne (claim_5_5_4_gap_nonneg hcut) (Ne.symm h0))).2 h
  · obtain ⟨X, hX⟩ := (claim_5_5_4_gap_value (o := o) (y := y) hb hM S').1
    have h3 := (claim_5_5_4_cut_iff S' X').1 hcut S' X
    have h4 := coreGap_le (o := o) (y := y) hb hM S' X'
    linarith

/-- The network has a minimum cut of the form `S' ∪ X' ∪ {s}`, so Theorem 5.5.1 decides the
membership problem for each feasible payoff vector. -/
theorem claim_5_5_4_cut_exists (o : A → Option ι) (y : ι → ℝ) (r : A → ℝ) (b : A → A → ℝ)
    (M : ℝ) : ∃ (S' : Finset ι) (X' : Finset A), memberCut S' X' ∈
      minCuts (membershipNetwork o y r b M) (Sum.inr false) (Sum.inr true) := by
  obtain ⟨Z, hZ⟩ := minCuts_nonempty (membershipNetwork o y r b M)
    (s := Sum.inr false) (t := Sum.inr true) (by simp)
  obtain ⟨S, X, rfl⟩ := claim_5_5_4_cuts.1 hZ.1
  exact ⟨S, X, hZ⟩

omit [Fintype A] [DecidableEq A] in
/-- **The membership problem for the trading game** (Topkis, p. 244, on the construction of Deng
and Papadimitriou): the test of Theorem 5.5.1 for the trading game of Section 5.3.4 as an activity
selection game. If the total return is distributed by `y`, then `y` is in the core of the trading
game if and only if `h(y, S', X') = 0` at a minimum cut. -/
theorem claim_5_5_4_trading_membership {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : κ → Finset ι} (hQ : ∀ k, (Q k).Nonempty) {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) {M : ℝ}
    (hM : ∑ k, ρ k < M) {y : ι → ℝ} (hy : ∑ i, y i = ∑ k, ρ k) {S' : Finset ι}
    {X' : Finset (κ ⊕ ι)} (hcut : memberCut S' X' ∈ minCuts
      (membershipNetwork tradingOwner y (tradingReturns ρ) (tradingCosts Q ρ) M)
        (Sum.inr false) (Sum.inr true)) :
    y ∈ core (fun S : Finset ι => ∑ k with Q k ⊆ S, ρ k) ↔
      coreGap tradingOwner (tradingReturns ρ) (tradingCosts Q ρ) M y S' X' = 0 := by
  obtain ⟨h1, h2⟩ := claim_5_5_4_trading hQ hρ
  have hf := funext h2
  have hM' : ∑ a with 0 < tradingReturns (ι := ι) ρ a, tradingReturns ρ a < M := by
    refine lt_of_le_of_lt (le_of_eq ?_) hM
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [tradingReturns, lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases (hρ k).eq_or_lt with h | h
    · simp [← h]
    · simp [h]
  have hy' : ∑ i, y i = charFn tradingOwner (selectionReturn (tradingReturns ρ)
      (tradingCosts Q ρ)) (selectionLevels (κ ⊕ ι)) Finset.univ := by
    rw [h2, hy]
    simp
  rw [← hf]
  exact (theorem_5_5_1_iff h1.cost_nonneg hM' hy' hcut).1

end Topkis.ActivityGames
