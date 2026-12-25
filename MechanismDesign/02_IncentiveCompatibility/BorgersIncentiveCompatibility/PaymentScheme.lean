/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.CyclicalMonotonicity
import BorgersIncentiveCompatibility.OrderedTypes
import Mathlib.Data.Set.Finite.Range

/-!
# Implementability on one-dimensional type spaces

Börgers, Section 5.6 (pp. 106-108), Proposition 5.6: on a one-dimensional type space every monotone
decision rule is implementable. The module follows the book's payment scheme: the range of the rule
is a ladder `a 0, …, a n` of strictly increasing alternatives, the step `τ` from `a k` to `a (k+1)`
is the infimum of its value to the types which receive `a (k+1)`, and a type pays the sum of the
steps up to its own alternative.

The book simplifies by assuming that no two alternatives in the range are indifferent. Here the
ladder contains one member of each indifference class, so no simplification is needed. The scheme
does not need the boundedness of the type space (Definition 5.9): every infimum is bounded below by
the value of the step to any type on the rung below. The restriction to finite sets of alternatives
is not needed for the proposition either, because implementability is a property of the finite sets
of types; see `proposition_5_6_general`.
-/

namespace Borgers.IncentiveCompatibility

variable {A Θ : Type*}

/-- The range of the rule `q`, up to indifference, is the ladder `a 0, …, a n` of strictly
increasing alternatives, and `κ θ` is the rung of the type `θ` (Börgers, p. 107, where the ladder is
`a¹, …, aⁿ`). -/
structure IsLadder (R : A → A → Prop) (q : Θ → A) (n : ℕ) (a : ℕ → A) (κ : Θ → ℕ) : Prop where
  strict : ∀ i j, i < j → j ≤ n → StrictPart R (a j) (a i)
  attained : ∀ k ≤ n, ∃ θ, κ θ = k
  index_le : ∀ θ, κ θ ≤ n
  indiff : ∀ θ, IndiffPart R (q θ) (a (κ θ))

/-- A nonempty finite set has a lowest member in a complete and transitive order. -/
theorem IsCompleteTransitive.exists_lowest {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (S : Finset A) (hS : S.Nonempty) : ∃ m ∈ S, ∀ s ∈ S, R s m := by
  classical
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image (fun x => (S.filter fun b => R x b).card) hS
  refine ⟨m, hm, fun s hs => ?_⟩
  by_contra h
  have hms := hR.strict_of_not h
  refine absurd (hmin s hs) (not_le.2 (Finset.card_lt_card ?_))
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨m, Finset.mem_filter.2 ⟨hm, hR.refl m⟩, fun h' => h (Finset.mem_filter.1 h').2⟩
  · intro b hb
    have hb := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨hb.1, hR.transitive _ _ _ hms.1 hb.2⟩

/-- Every nonempty finite set of alternatives is, up to indifference, a strictly increasing list. -/
theorem IsCompleteTransitive.exists_list {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (S : Finset A) (hS : S.Nonempty) : ∃ (n : ℕ) (a : ℕ → A), (∀ k ≤ n, a k ∈ S) ∧
      (∀ i j, i < j → j ≤ n → StrictPart R (a j) (a i)) ∧
        ∀ s ∈ S, ∃ k ≤ n, IndiffPart R s (a k) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨m, hm, hlow⟩ := hR.exists_lowest S hS
    by_cases hT : (S.filter fun s => ¬ R m s).Nonempty
    · have hsub : (S.filter fun s => ¬ R m s) ⊂ S :=
        Finset.filter_ssubset.2 ⟨m, hm, fun h => h (hR.refl m)⟩
      obtain ⟨n, a, ha, hstr, hcov⟩ := ih _ hsub hT
      have hmem : ∀ k ≤ n, a k ∈ S ∧ ¬ R m (a k) := fun k hk => Finset.mem_filter.1 (ha k hk)
      refine ⟨n + 1, fun k => if k = 0 then m else a (k - 1), ?_, ?_, ?_⟩
      · intro k hk
        by_cases h0 : k = 0
        · simpa [h0] using hm
        · simpa [h0] using (hmem (k - 1) (by omega)).1
      · intro i j hij hj
        have hj0 : j ≠ 0 := by omega
        by_cases h0 : i = 0
        · have := hmem (j - 1) (by omega)
          simpa [h0, hj0] using ⟨hlow _ this.1, this.2⟩
        · simpa [h0, hj0] using hstr (i - 1) (j - 1) (by omega) (by omega)
      · intro s hs
        by_cases h : R m s
        · exact ⟨0, by omega, by simpa using ⟨hlow s hs, h⟩⟩
        · obtain ⟨k, hk, hk'⟩ := hcov s (Finset.mem_filter.2 ⟨hs, h⟩)
          exact ⟨k + 1, by omega, by simpa using hk'⟩
    · refine ⟨0, fun _ => m, fun _ _ => hm, fun i j hij hj => by omega, fun s hs => ?_⟩
      refine ⟨0, le_rfl, hlow s hs, ?_⟩
      by_contra h
      exact hT ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩

/-- Every rule with finite range has a ladder. -/
theorem exists_ladder [Nonempty Θ] {R : A → A → Prop} (hR : IsCompleteTransitive R) (q : Θ → A)
    (hq : (Set.range q).Finite) : ∃ n a κ, IsLadder R q n a κ := by
  obtain ⟨n, a, ha, hstr, hcov⟩ := hR.exists_list hq.toFinset (by
    obtain ⟨θ⟩ := ‹Nonempty Θ›
    exact ⟨q θ, by simp⟩)
  have h1 : ∀ θ, ∃ k ≤ n, IndiffPart R (q θ) (a k) := fun θ => hcov (q θ) (by simp)
  choose κ hκ hκ' using h1
  refine ⟨n, a, κ, hstr, fun k hk => ?_, hκ, hκ'⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, q θ = a k := by simpa using ha k hk
  refine ⟨θ, ?_⟩
  have h2 := hκ' θ
  rw [hθ] at h2
  rcases lt_trichotomy (κ θ) k with h | h | h
  · exact absurd h2.2 (hstr _ _ h hk).2
  · exact h
  · exact absurd h2.1 (hstr _ _ h (hκ θ)).2

/-- **The step (5.26)** (Börgers, p. 107): the infimum, over the types on rung `k + 1`, of the value
of `a (k + 1)` instead of `a k`. -/
noncomputable def ladderStep (u : A → Θ → ℝ) (a : ℕ → A) (κ : Θ → ℕ) (k : ℕ) : ℝ :=
  sInf {x | ∃ θ, κ θ = k + 1 ∧ x = u (a (k + 1)) θ - u (a k) θ}

/-- **The transfers (5.28)** (Börgers, p. 107): the sum of the steps up to the own rung. -/
noncomputable def ladderTransfer (u : A → Θ → ℝ) (a : ℕ → A) (κ : Θ → ℕ) (θ : Θ) : ℝ :=
  ∑ k ∈ Finset.range (κ θ), ladderStep u a κ k

/-- **Display (5.25)** (Börgers, p. 107): types on higher rungs are higher types. -/
theorem equation_5_25 {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {θ θ' : Θ} (h : κ θ < κ θ') : HigherType u R θ' θ := by
  have hne : θ' ≠ θ := by
    rintro rfl
    exact lt_irrefl _ h
  refine (hΘ θ' θ hne).resolve_right fun h' => ?_
  refine (hL.strict _ _ h (hL.index_le θ')).2 ?_
  exact hR.transitive _ _ _ (hL.indiff θ).2 (hR.transitive _ _ _ (hq _ _ h') (hL.indiff θ').1)

/-- The infimum in (5.26) is over a nonempty set which is bounded below. The bound is the value of
the step to a type on the rung below; the book uses the boundedness of the type space instead. -/
theorem ladderStep_wellDefined {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {k : ℕ} (hk : k < n) :
    {x | ∃ θ, κ θ = k + 1 ∧ x = u (a (k + 1)) θ - u (a k) θ}.Nonempty ∧
      BddBelow {x | ∃ θ, κ θ = k + 1 ∧ x = u (a (k + 1)) θ - u (a k) θ} := by
  obtain ⟨θ₁, h₁⟩ := hL.attained (k + 1) hk
  obtain ⟨θ₀, h₀⟩ := hL.attained k hk.le
  refine ⟨⟨_, θ₁, h₁, rfl⟩, u (a (k + 1)) θ₀ - u (a k) θ₀, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact ((equation_5_25 hR hΘ hq hL (by omega : κ θ₀ < κ θ)).1 _ _
    (hL.strict _ _ (Nat.lt_succ_self k) hk)).le

/-- **Display (5.27)**, first line (Börgers, p. 107): types on lower rungs value the step at most at
its price. -/
theorem equation_5_27_a {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {k : ℕ} (hk : k < n) {θ : Θ} (hθ : κ θ < k + 1) :
    u (a (k + 1)) θ - u (a k) θ ≤ ladderStep u a κ k := by
  refine le_csInf (ladderStep_wellDefined hR hΘ hq hL hk).1 ?_
  rintro _ ⟨θ', hθ', rfl⟩
  exact ((equation_5_25 hR hΘ hq hL (by omega : κ θ < κ θ')).1 _ _
    (hL.strict _ _ (Nat.lt_succ_self k) hk)).le

/-- **Display (5.27)**, second line (Börgers, p. 107): types on the same or higher rungs value the
step at least at its price. -/
theorem equation_5_27_b {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) {k : ℕ} (hk : k < n) {θ : Θ} (hθ : k + 1 ≤ κ θ) :
    ladderStep u a κ k ≤ u (a (k + 1)) θ - u (a k) θ := by
  have hw := ladderStep_wellDefined hR hΘ hq hL hk
  rcases hθ.eq_or_lt with h | h
  · exact csInf_le hw.2 ⟨θ, h.symm, rfl⟩
  · obtain ⟨θ₁, h₁⟩ := hL.attained (k + 1) hk
    refine (csInf_le hw.2 ⟨θ₁, h₁, rfl⟩).trans ?_
    exact ((equation_5_25 hR hΘ hq hL (by omega : κ θ₁ < κ θ)).1 _ _
      (hL.strict _ _ (Nat.lt_succ_self k) hk)).le

/-- **Display (5.29)** (Börgers, p. 108), both directions: among the rungs of the ladder, with the
sums of the steps as prices, the own rung is optimal for every type. -/
theorem equation_5_29 {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) (θ : Θ) {m : ℕ} (hm : m ≤ n) :
    u (a m) θ - ∑ k ∈ Finset.range m, ladderStep u a κ k ≤
      u (a (κ θ)) θ - ∑ k ∈ Finset.range (κ θ), ladderStep u a κ k := by
  rcases le_total (κ θ) m with h | h
  · induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hκ ih =>
      have h1 := ih (by omega)
      have h2 := equation_5_27_a hR hΘ hq hL (by omega : m < n) (by omega : κ θ < m + 1)
      rw [Finset.sum_range_succ]
      linarith
  · have key : ∀ j, m ≤ j → j ≤ κ θ → u (a m) θ - ∑ k ∈ Finset.range m, ladderStep u a κ k ≤
        u (a j) θ - ∑ k ∈ Finset.range j, ladderStep u a κ k := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hmj ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := equation_5_27_b hR hΘ hq hL
          (by have := hL.index_le θ; omega : j < n) (by omega : j + 1 ≤ κ θ)
        rw [Finset.sum_range_succ]
        linarith
    exact key _ h le_rfl

/-- **The payment scheme of Proposition 5.6** (Börgers, pp. 107-108): for a monotone rule on a
one-dimensional type space, the transfers (5.28) along any ladder of the rule make it
incentive-compatible. Neither boundedness nor strict rankings in the range of the rule are used. -/
theorem proposition_5_6_transfer {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) {n : ℕ} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q n a κ) :
    IsIncentiveCompatible u q (ladderTransfer u a κ) := by
  intro θ θ'
  rcases eq_or_ne θ θ' with rfl | hne
  · exact le_rfl
  have hI : ∀ b b', IndiffPart R b b' → u b θ = u b' θ := by
    intro b b' hb
    rcases hΘ θ θ' hne with h | h
    · linarith [(h.2 b b' hb).1, (h.2 b b' hb).2]
    · linarith [(h.2 b b' hb).2]
  rw [hI _ _ (hL.indiff θ), hI _ _ (hL.indiff θ')]
  exact equation_5_29 hR hΘ hq hL θ (hL.index_le θ')

/-- The case `n = 1` of the proof of Proposition 5.6 (Börgers, p. 107): if the ladder has a single
rung, the transfers are zero. -/
theorem claim_5_6_single_rung {u : A → Θ → ℝ} {R : A → A → Prop} {q : Θ → A} {a : ℕ → A}
    {κ : Θ → ℕ} (hL : IsLadder R q 0 a κ) (θ : Θ) : ladderTransfer u a κ θ = 0 := by
  have := hL.index_le θ
  simp [ladderTransfer, Nat.le_zero.1 this]

/-- The proof of Proposition 5.6 for rules with finite range: a ladder exists, and its transfers
implement the rule. -/
theorem proposition_5_6_scheme [Nonempty Θ] {u : A → Θ → ℝ} {R : A → A → Prop}
    (hR : IsCompleteTransitive R) (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q)
    (hfin : (Set.range q).Finite) :
    ∃ n a κ, IsLadder R q n a κ ∧ IsIncentiveCompatible u q (ladderTransfer u a κ) := by
  obtain ⟨n, a, κ, hL⟩ := exists_ladder hR q hfin
  exact ⟨n, a, κ, hL, proposition_5_6_transfer hR hΘ hq hL⟩

/-- **Proposition 5.6 without finiteness and boundedness** (Börgers, p. 107; the text on p. 106
announces the case of infinitely many alternatives): on every type space which is one-dimensional
with respect to `R`, a rule which is monotone with respect to `R` is implementable. -/
theorem proposition_5_6_general {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) {q : Θ → A} (hq : MonotoneWrt u R q) : Implementable u q := by
  refine implementable_iff_finite_subsets.2 fun F => ?_
  rcases isEmpty_or_nonempty F with _ | _
  · exact ⟨fun _ => 0, fun θ => isEmptyElim θ⟩
  have hΘ' : OneDimensional (fun a (θ : F) => u a θ) R :=
    fun θ θ' hne => hΘ θ θ' fun h => hne (Subtype.ext h)
  have hq' : MonotoneWrt (fun a (θ : F) => u a θ) R (fun θ => q θ) := fun θ θ' h => hq θ θ' h
  obtain ⟨n, a, κ, -, h⟩ := proposition_5_6_scheme hR hΘ' hq' (Set.finite_range _)
  exact ⟨_, h⟩

/-- **Proposition 5.6** (Börgers, p. 107). Let the set of alternatives be finite and let the type
space be bounded and one-dimensional with respect to the complete and transitive order `R`. Then
every decision rule which is monotone with respect to `R` is implementable. The hypotheses of
finiteness and boundedness are those of the book; `proposition_5_6_general` does without them. -/
theorem proposition_5_6 [Finite A] {u : A → Θ → ℝ} {R : A → A → Prop}
    (hR : IsCompleteTransitive R) (_hb : BoundedTypeSpace u) (hΘ : OneDimensional u R) {q : Θ → A}
    (hq : MonotoneWrt u R q) : Implementable u q :=
  proposition_5_6_general hR hΘ hq

/-- Text after Proposition 5.5 (Börgers, p. 106) and on pp. 103-104: on a one-dimensional type space
implementability, cyclical monotonicity, weak monotonicity and monotonicity with respect to `R` are
equivalent. -/
theorem claim_5_6_equivalences {u : A → Θ → ℝ} {R : A → A → Prop} (hR : IsCompleteTransitive R)
    (hΘ : OneDimensional u R) (q : Θ → A) :
    (Implementable u q ↔ MonotoneWrt u R q) ∧ (CyclicallyMonotone u q ↔ MonotoneWrt u R q) ∧
      (WeaklyMonotone u q ↔ MonotoneWrt u R q) := by
  have h : Implementable u q ↔ MonotoneWrt u R q :=
    ⟨fun h => proposition_5_4 hR (proposition_5_1 h), proposition_5_6_general hR hΘ⟩
  exact ⟨h, by rw [← proposition_5_2, h], proposition_5_5 hR hΘ q⟩

/-- If the utilities of all types lie between two common bounds, the type space is bounded in the
sense of Definition 5.9 (Börgers, p. 106). -/
theorem boundedTypeSpace_of_abs_le {u : A → Θ → ℝ} {C : ℝ} (h : ∀ a θ, |u a θ| ≤ C) :
    BoundedTypeSpace u := by
  refine ⟨2 * |C| + 1, by positivity, fun a a' θ => ?_⟩
  have h1 := abs_le.1 ((h a θ).trans (le_abs_self C))
  have h2 := abs_le.1 ((h a' θ).trans (le_abs_self C))
  exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩

end Borgers.IncentiveCompatibility
