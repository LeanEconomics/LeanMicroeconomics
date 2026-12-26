/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.NashExamples

/-!
# Independence of the axioms, and the role of the domain

Chambers and Echenique, *Revealed Preference Theory*, §10.1 and §10.5 (pp. 144-146, 156).

* With one player, persistence under expansion is condition gamma of social choice theory, and
  condition alpha and the line property of persistence under contraction are independent of it and
  of each other. (Persistence under expansion does not follow from the other two:
  `claim_10_1_pareto_not_nash`.)
* Theorem 10.3 needs single-valued choice.
* Theorem 10.5 needs a line-closed domain.
* A choice function with one budget is always rationalizable (p. 156).
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice Relation

/-- With one player every nonempty set is a game form. -/
theorem isGameForm_of_unique {ι : Type*} {A : ι → Type*} [Unique ι] {B : Set (∀ i, A i)}
    (h : B.Nonempty) : IsGameForm B :=
  isGameForm_of_deviates (i := default) (s := h.some) h fun _ _ j hj =>
    absurd (Subsingleton.elim j default) hj

/-- With one player, persistence under expansion is condition gamma (p. 156): an element chosen
from two sets is chosen from their union. -/
theorem claim_10_5_gamma {ι : Type*} {A : ι → Type*} [Unique ι] (c : ChoiceFunction (∀ i, A i)) :
    PersistentExpansion c ↔ ∀ B B' : Set (∀ i, A i), B.Nonempty → B'.Nonempty →
      c.choice B ∩ c.choice B' ⊆ c.choice (B ∪ B') := by
  have hU : ∀ S S' : ∀ i, Set (A i),
      Set.univ.pi (fun i => S i ∪ S' i) = Set.univ.pi S ∪ Set.univ.pi S' := by
    intro S S'
    ext s
    simp only [Set.mem_union, Set.mem_univ_pi, Unique.forall_iff]
  constructor
  · intro h B B' hB hB'
    obtain ⟨S, hS, rfl⟩ := isGameForm_of_unique hB
    obtain ⟨S', hS', rfl⟩ := isGameForm_of_unique hB'
    rw [← hU]
    exact h S S' hS hS'
  · intro h S S' hS hS'
    rw [hU]
    exact h _ _ (isGameForm_pi hS).nonempty (isGameForm_pi hS').nonempty

/-- One player with strategies 0, 1, 2 who rejects 1 whenever 0 is available. -/
def gammaAlphaChoice : ChoiceFunction (Fin 1 → Fin 3) :=
  formChoice (fun B => {s | s ∈ B ∧ ¬ (s 0 = 1 ∧ ∃ t ∈ B, t 0 = 0)}) fun B hB => by
    refine ⟨?_, fun s hs => hs.1⟩
    by_cases h : ∃ t ∈ B, t 0 = 0
    · obtain ⟨t, ht, h0⟩ := h
      exact ⟨t, ht, fun h' => absurd (h0.symm.trans h'.1) (by decide)⟩
    · obtain ⟨t, ht⟩ := hB.nonempty
      exact ⟨t, ht, fun h' => h h'.2⟩

/-- The second property of persistence under contraction does not follow from the first together
with persistence under expansion. -/
theorem claim_10_1_line_contraction_independent : ObservesAllForms gammaAlphaChoice ∧
    PersistentExpansion gammaAlphaChoice ∧ gammaAlphaChoice.ConditionAlpha ∧
      ¬ LineContraction gammaAlphaChoice := by
  refine ⟨fun _ => Iff.rfl, ?_, ?_, fun h => ?_⟩
  · rw [claim_10_5_gamma]
    rintro B B' - - s ⟨h1, h2⟩
    refine ⟨Or.inl h1.1, ?_⟩
    rintro ⟨hs, t, ht | ht, h0⟩
    exacts [h1.2 ⟨hs, t, ht, h0⟩, h2.2 ⟨hs, t, ht, h0⟩]
  · rintro B - B' - hsub s ⟨h1, hs⟩
    exact ⟨hs, fun ⟨h, t, ht, h0⟩ => h1.2 ⟨h, t, hsub ht, h0⟩⟩
  · have hm : (![1] : Fin 1 → Fin 3) ∈ gammaAlphaChoice.choice Set.univ := by
      refine h {![1], ![2]} (isGameForm_of_unique ⟨![1], by simp⟩) Set.univ isGameForm_univ
        ⟨0, fun s _ t _ j hj => absurd (Subsingleton.elim j 0) hj⟩ (Set.subset_univ _)
        ⟨![2], ⟨trivial, by simp⟩, by simp⟩ ⟨by simp, ?_⟩
      rintro ⟨-, t, rfl | rfl, h0⟩
      exacts [absurd h0 (by decide), absurd h0 (by decide)]
    exact hm.2 ⟨rfl, ![0], trivial, rfl⟩

/-- One player with strategies 0, 1, 2 who rejects 1 when 0 is available and 2 is not. -/
def gammaLineChoice : ChoiceFunction (Fin 1 → Fin 3) :=
  formChoice (fun B => {s | s ∈ B ∧ ¬ (s 0 = 1 ∧ (∃ t ∈ B, t 0 = 0) ∧ ∀ t ∈ B, t 0 ≠ 2)})
    fun B hB => by
      refine ⟨?_, fun s hs => hs.1⟩
      by_cases h : ∃ t ∈ B, t 0 = 0
      · obtain ⟨t, ht, h0⟩ := h
        exact ⟨t, ht, fun h' => absurd (h0.symm.trans h'.1) (by decide)⟩
      · obtain ⟨t, ht⟩ := hB.nonempty
        exact ⟨t, ht, fun h' => h h'.2.1⟩

/-- Condition alpha does not follow from persistence under expansion and the second property of
persistence under contraction. -/
theorem claim_10_1_alpha_independent : ObservesAllForms gammaLineChoice ∧
    PersistentExpansion gammaLineChoice ∧ LineContraction gammaLineChoice ∧
      ¬ gammaLineChoice.ConditionAlpha := by
  refine ⟨fun _ => Iff.rfl, ?_, ?_, fun h => ?_⟩
  · rw [claim_10_5_gamma]
    rintro B B' - - s ⟨h1, h2⟩
    refine ⟨Or.inl h1.1, ?_⟩
    rintro ⟨hs, ⟨t, ht | ht, h0⟩, h3⟩
    exacts [h1.2 ⟨hs, ⟨t, ht, h0⟩, fun u hu => h3 u (Or.inl hu)⟩,
      h2.2 ⟨hs, ⟨t, ht, h0⟩, fun u hu => h3 u (Or.inr hu)⟩]
  · rintro B - B' - - hsub ⟨t, ht, htB⟩ s hs
    refine ⟨hsub hs.1, fun ⟨h1, ⟨u, hu, hu0⟩, h2⟩ => ?_⟩
    -- `B'` offers 0 and 1 only, so the element of `B` chosen from `B'` is 0
    have h3 : t 0 = 0 := by
      have a1 : t 0 ≠ 1 := fun h => ht.2 ⟨h, ⟨u, hu, hu0⟩, h2⟩
      have a2 := h2 t ht.1
      lia
    exact hs.2 ⟨h1, ⟨t, htB, h3⟩, fun v hv => h2 v (hsub hv)⟩
  · have hm := h {![0], ![1]} (isGameForm_of_unique ⟨![0], by simp⟩) Set.univ isGameForm_univ
      (Set.subset_univ _) (a := ![1]) ⟨⟨trivial, fun h' => h'.2.2 ![2] trivial rfl⟩, by simp⟩
    refine hm.2 ⟨rfl, ⟨![0], by simp, rfl⟩, ?_⟩
    rintro t (rfl | rfl) <;> decide

/-! ### Theorem 10.3 needs single-valued choice -/

/-- Two agents: `(0, 1)` dominates `(0, 0)`, `(1, 0)` is not comparable with these, and `(1, 1)`
is worst. -/
def paretoPayoff (i : Fin 2) (s : Fin 2 → Fin 2) : ℕ :=
  if s 0 = 0 then (if s 1 = 0 then 1 else 2) else if s 1 = 0 then (if i = 0 then 0 else 3) else 0

/-- All Pareto undominated profiles of a game form. -/
def paretoChoice : ChoiceFunction (Fin 2 → Fin 2) :=
  formChoice (fun B => {s | s ∈ B ∧ ¬ ∃ t ∈ B,
    ParetoDominates (fun i => payoffPref (paretoPayoff i)) t s}) fun B hB => by
      refine ⟨?_, fun s hs => hs.1⟩
      obtain ⟨s, hs, hmax⟩ := Set.exists_max_image B (fun s => paretoPayoff 0 s + paretoPayoff 1 s)
        (Set.toFinite B) hB.nonempty
      refine ⟨s, hs, fun ⟨t, ht, h1, i, h2⟩ => ?_⟩
      have a := hmax t ht
      have b0 : paretoPayoff 0 s ≤ paretoPayoff 0 t := h1 0
      have b1 : paretoPayoff 1 s ≤ paretoPayoff 1 t := h1 1
      have h3 := not_le.1 h2.2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at h3 <;> lia

/-- Without `|c(S)| = 1` Theorem 10.3 fails (p. 145): a Pareto rationalizable joint choice function
that is not team rationalizable. -/
theorem theorem_10_3_single_valued_needed : ObservesAllForms paretoChoice ∧
    ParetoRationalizable (Fin 2) paretoChoice ∧ ¬ TeamRationalizable paretoChoice := by
  refine ⟨fun _ => Iff.rfl, ⟨_, fun i => payoffPref_isPreference _, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨V, hV, h⟩
  have hd : Deviates (A := fun _ : Fin 2 => Fin 2) 1 ![0, 0] ![0, 1] := by
    unfold Deviates
    decide
  have hd' : Deviates (A := fun _ : Fin 2 => Fin 2) 0 ![0, 0] ![1, 0] := by
    unfold Deviates
    decide
  have h1 : (![0, 0] : Fin 2 → Fin 2) ∈ paretoChoice.choice {![0, 0], ![1, 0]} := by
    refine ⟨by simp, ?_⟩
    rintro ⟨t, rfl | rfl, ht⟩ <;> revert ht <;> unfold ParetoDominates StrictPart payoffPref <;>
      decide
  have h2 : (![1, 0] : Fin 2 → Fin 2) ∈ paretoChoice.choice Set.univ := by
    refine ⟨trivial, ?_⟩
    rintro ⟨t, -, ht⟩
    revert t
    unfold ParetoDominates StrictPart payoffPref
    decide
  have h3 : (![0, 0] : Fin 2 → Fin 2) ∉ paretoChoice.choice {![0, 0], ![0, 1]} := by
    refine fun hm => hm.2 ⟨![0, 1], by simp, ?_⟩
    unfold ParetoDominates StrictPart payoffPref
    decide
  rw [h _ (isGameForm_pair hd')] at h1
  rw [h _ isGameForm_univ] at h2
  rw [h _ (isGameForm_pair hd)] at h3
  refine h3 ⟨by simp, ?_⟩
  rintro t (rfl | rfl)
  · exact hV.refl _
  · exact hV.trans _ _ _ (h1.2 _ (by simp)) (h2.2 _ trivial)

/-! ### Theorem 10.5 needs a line-closed domain -/

/-- Three observed forms: all profiles, and the two lines of player 1. From the lines both profiles
are chosen, from the whole form only those in which player 1 plays 1. -/
def openDomainChoice : ChoiceFunction (Fin 2 → Fin 2) where
  budgets := {B | B = Set.univ ∨ ∃ a : Fin 2, B = {s | s 0 = a}}
  choice B := {s | s ∈ B ∧ (B = Set.univ → s 1 = 1)}
  budget_nonempty := by
    rintro B (rfl | ⟨a, rfl⟩)
    exacts [Set.univ_nonempty, ⟨fun _ => a, rfl⟩]
  choice_nonempty := by
    rintro B (rfl | ⟨a, rfl⟩)
    exacts [⟨![0, 1], trivial, fun _ => rfl⟩, ⟨![a, 1], rfl, fun _ => rfl⟩]
  choice_subset := fun _ _ _ hs => hs.1

/-- Line-closedness cannot be dropped from Theorem 10.5 (p. 146): this joint choice function
satisfies N-congruence and is not strongly Nash rationalizable by preferences. -/
theorem theorem_10_5_line_closed_needed : IsJoint openDomainChoice ∧ NCongruent openDomainChoice ∧
    ¬ LineClosed openDomainChoice ∧
    ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R openDomainChoice := by
  have hne : ∀ a : Fin 2, ({s | s 0 = a} : Set (Fin 2 → Fin 2)) ≠ Set.univ := fun a h => by
    have h0 : (![a + 1, 0] : Fin 2 → Fin 2) 0 = a := h.symm.subset (Set.mem_univ _)
    exact (show ∀ a : Fin 2, (![a + 1, 0] : Fin 2 → Fin 2) 0 ≠ a by decide) a h0
  have hN : NCongruent openDomainChoice := by
    rintro B (rfl | ⟨a, rfl⟩) s hs hT
    · refine ⟨trivial, fun _ => ?_⟩
      by_contra h1
      -- player 0 has no revealed comparison from `s`, except with `s` itself
      have key : ∀ t, TransGen (NashRevealed openDomainChoice 0) s t → s 1 ≠ 1 → t = s := by
        intro t ht
        refine claim_1_3_transGen_eq_inter.1 ht (fun x y => x 1 ≠ 1 → y = x)
          (fun x y z hxy hyz hx => ?_) ?_
        · obtain rfl := hxy hx
          exact hyz hx
        · rintro x y ⟨hd, D, rfl | ⟨b, rfl⟩, hx, hy, hc⟩ hx1
          · exact absurd (hc.2 rfl) hx1
          · exact hd.eq (Eq.trans hy (Eq.symm hx))
      have := key (Function.update s 0 (s 0 + 1)) (hT 0 _ trivial fun j hj =>
        Function.update_of_ne hj _ _) h1
      have h0 := congrFun this 0
      simp at h0
    · exact ⟨hs, fun h => absurd h (hne a)⟩
  have hR : ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R openDomainChoice := by
    rintro ⟨R, hR, h⟩
    have key : ∀ a b : Fin 2, a ≠ b → ¬ R 0 ![a, 0] ![b, 0] := by
      intro a b hab hr
      have hl : (![a, 0] : Fin 2 → Fin 2) ∈ openDomainChoice.choice {s | s 0 = a} :=
        ⟨rfl, fun h => absurd h (hne a)⟩
      rw [h _ (Or.inr ⟨a, rfl⟩)] at hl
      have hu : (![a, 0] : Fin 2 → Fin 2) ∈ openDomainChoice.choice Set.univ := by
        rw [h _ (Or.inl rfl)]
        refine ⟨trivial, fun i t _ hd => ?_⟩
        fin_cases i
        · by_cases hta : t 0 = a
          · rw [hd.eq hta]
            exact (hR 0).refl _
          · have : t = ![b, 0] := by
              funext j
              fin_cases j
              · change t 0 = b
                lia
              · exact hd 1 (by decide)
            rw [this]
            exact hr
        · exact hl.2 1 t (hd 0 (by decide)) hd
      exact absurd (show (0 : Fin 2) = 1 from hu.2 rfl) (by decide)
    exact ((hR 0).complete ![0, 0] ![1, 0]).elim (key 0 1 (by decide)) (key 1 0 (by decide))
  refine ⟨?_, hN, fun hl => hR ((theorem_10_5 hl).2 hN), hR⟩
  rintro B (rfl | ⟨a, rfl⟩)
  · exact isGameForm_univ
  · exact isGameForm_of_deviates (i := 1) (s := ![a, 0]) ⟨![a, 0], rfl⟩ fun t ht j hj => by
      obtain rfl : j = 0 := by lia
      exact ht

/-- "A choice function defined only on one budget is always rationalizable" (p. 156), by a
preference relation. -/
theorem claim_10_5_one_budget {X : Type*} (c : ChoiceFunction X) (h : c.budgets.Subsingleton) :
    ∃ R, IsPreference R ∧ c.StronglyRationalizes R := by
  rcases c.budgets.eq_empty_or_nonempty with he | ⟨B, hB⟩
  · exact ⟨_, isPreference_true X, fun D hD => absurd hD (by simp [he])⟩
  · refine ⟨fun x y => y ∈ c.choice B → x ∈ c.choice B, ⟨fun x y => by tauto,
      fun x y z h1 h2 h3 => h1 (h2 h3)⟩, fun D hD => ?_⟩
    obtain rfl := h hB hD
    obtain ⟨z, hz⟩ := c.choice_nonempty _ hB
    exact Set.Subset.antisymm (fun x hx => ⟨c.choice_subset _ hB hx, fun _ _ _ => hx⟩)
      fun x hx => hx.2 z (c.choice_subset _ hB hz) hz

end CE.Games
