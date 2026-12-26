/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEAbstractChoice.WeakAxiomTheorems
import Mathlib.Data.Set.Finite.Lattice

/-!
# Game forms, joint choice functions and Nash rationalization

Chambers and Echenique, *Revealed Preference Theory*, §10.1 (pp. 143-145): definitions and the
claims of the text around them.

The players are the elements of a type `ι`, player `i` has the global strategy set `A i`, and a
strategy profile is an element of `∀ i, A i`. A game form is a product of nonempty sets. A joint
choice function is a choice function of Chapter 2 whose budgets are game forms; its values are
therefore nonempty. Preferences are complete and transitive relations over all strategy profiles.
A unilateral deviation `(s_i', s_-i)` from `s` inside `S` is a profile of `S` that agrees with `s`
except possibly for player `i`; `isNash_iff_update` gives the form of the book.

The set of game forms is not a lattice as printed on p. 144: two disjoint game forms have no lower
bound. Meets exist for intersecting forms, joins always.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice

variable {ι : Type*} {A : ι → Type*}

/-- `B` is a **game form** (p. 143): a product of nonempty strategy sets. -/
def IsGameForm (B : Set (∀ i, A i)) : Prop :=
  ∃ S : ∀ i, Set (A i), (∀ i, (S i).Nonempty) ∧ B = Set.univ.pi S

/-- `t` is of the form `(t_i, s_-i)`: only player `i` may have changed strategy. -/
def Deviates (i : ι) (s t : ∀ i, A i) : Prop := ∀ j, j ≠ i → t j = s j

/-- `s` is a **Nash equilibrium** of the game with strategy profiles `B` and preferences `R`
(p. 143). -/
def IsNash (R : ι → (∀ i, A i) → (∀ i, A i) → Prop) (B : Set (∀ i, A i)) (s : ∀ i, A i) : Prop :=
  s ∈ B ∧ ∀ i, ∀ t ∈ B, Deviates i s t → R i s t

/-- The budgets of a **joint choice function** (p. 143) are game forms. -/
def IsJoint (c : ChoiceFunction (∀ i, A i)) : Prop := ∀ B ∈ c.budgets, IsGameForm B

/-- Choice is observed from all game forms (p. 144): `Σ = 𝒮`. -/
def ObservesAllForms (c : ChoiceFunction (∀ i, A i)) : Prop := ∀ B, B ∈ c.budgets ↔ IsGameForm B

/-- `R` **strongly Nash rationalizes** `c` (pp. 143-144). -/
def StronglyNash (R : ι → (∀ i, A i) → (∀ i, A i) → Prop)
    (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, c.choice B = {s | IsNash R B s}

/-- `R` **weakly Nash rationalizes** `c` (p. 144). -/
def WeaklyNash (R : ι → (∀ i, A i) → (∀ i, A i) → Prop)
    (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, c.choice B ⊆ {s | IsNash R B s}

/-- `B` is a **line** (p. 144): at most one player has a real choice. -/
def IsLine (B : Set (∀ i, A i)) : Prop := ∃ i, ∀ s ∈ B, ∀ t ∈ B, Deviates i s t

/-- **Persistence under expansion** (p. 144). -/
def PersistentExpansion (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ S S' : ∀ i, Set (A i), (∀ i, (S i).Nonempty) → (∀ i, (S' i).Nonempty) →
    c.choice (Set.univ.pi S) ∩ c.choice (Set.univ.pi S') ⊆
      c.choice (Set.univ.pi fun i => S i ∪ S' i)

/-- The second property of persistence under contraction (p. 144); the larger form is a line. -/
def LineContraction (c : ChoiceFunction (∀ i, A i)) : Prop :=
  ∀ B ∈ c.budgets, ∀ B' ∈ c.budgets, IsLine B' → B ⊆ B' → (c.choice B' ∩ B).Nonempty →
    c.choice B ⊆ c.choice B'

/-- **Persistence under contraction** (p. 144). The first property is condition alpha of
Chapter 2, as the book notes. -/
def PersistentContraction (c : ChoiceFunction (∀ i, A i)) : Prop :=
  c.ConditionAlpha ∧ LineContraction c

/-! ### Basic facts -/

variable {c : ChoiceFunction (∀ i, A i)} {R : ι → (∀ i, A i) → (∀ i, A i) → Prop}

theorem Deviates.refl (i : ι) (s : ∀ i, A i) : Deviates i s s := fun _ _ => rfl

theorem Deviates.symm {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) : Deviates i t s :=
  fun j hj => (h j hj).symm

theorem Deviates.trans {i : ι} {s t u : ∀ i, A i} (h : Deviates i s t) (h' : Deviates i t u) :
    Deviates i s u := fun j hj => (h' j hj).trans (h j hj)

/-- Two profiles that differ only for player `i`, and agree for `i`, are equal. -/
theorem Deviates.eq {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) (hi : t i = s i) : t = s := by
  funext j
  by_cases hj : j = i
  · subst hj
    exact hi
  · exact h j hj

/-- The definition of Nash equilibrium in the notation of the book:
`(s_i, s_-i) ≽_i (s_i', s_-i)` for all `s_i' ∈ S_i`. -/
theorem isNash_iff_update [DecidableEq ι] (S : ∀ i, Set (A i)) (s : ∀ i, A i) :
    IsNash R (Set.univ.pi S) s ↔ (∀ i, s i ∈ S i) ∧
      ∀ i, ∀ a ∈ S i, R i s (Function.update s i a) := by
  simp only [IsNash, Set.mem_univ_pi]
  refine and_congr_right fun hs => forall_congr' fun i => ⟨fun h a ha => ?_, fun h t ht hd => ?_⟩
  · refine h _ (fun j => ?_) fun j hj => Function.update_of_ne hj _ _
    by_cases hj : j = i
    · subst hj
      simpa using ha
    · simpa [Function.update_of_ne hj] using hs j
  · have : t = Function.update s i (t i) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj, hd j hj]
    rw [this]
    exact h _ (ht i)

theorem IsGameForm.nonempty {B : Set (∀ i, A i)} (h : IsGameForm B) : B.Nonempty := by
  obtain ⟨S, hS, rfl⟩ := h
  exact Set.univ_pi_nonempty_iff.2 hS

/-- A product of nonempty strategy sets is a game form. -/
theorem isGameForm_pi {S : ∀ i, Set (A i)} (h : ∀ i, (S i).Nonempty) :
    IsGameForm (Set.univ.pi S) := ⟨S, h, rfl⟩

/-- A nonempty set of profiles that differ only for one player is a game form. -/
theorem isGameForm_of_deviates {B : Set (∀ i, A i)} (hB : B.Nonempty) {i : ι} {s : ∀ i, A i}
    (h : ∀ t ∈ B, Deviates i s t) : IsGameForm B := by
  refine ⟨fun j => {a | ∃ t ∈ B, t j = a}, fun j => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hB
    exact ⟨t j, t, ht, rfl⟩
  · ext u
    rw [Set.mem_univ_pi]
    refine ⟨fun hu j => ⟨u, hu, rfl⟩, fun hu => ?_⟩
    obtain ⟨t, ht, hti⟩ := hu i
    have hd : Deviates i t u := by
      intro j hj
      obtain ⟨t', ht', e⟩ := hu j
      rw [← e, h t' ht' j hj, h t ht j hj]
    rwa [hd.eq hti.symm]

/-- The two-element form `{s_i, s_i'} × ∏_{j ≠ i} {s_j}` is the pair of the two profiles. -/
theorem isGameForm_pair {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) :
    IsGameForm ({s, t} : Set (∀ i, A i)) := by
  refine isGameForm_of_deviates ⟨s, by simp⟩ (i := i) (s := s) ?_
  rintro u (rfl | rfl)
  exacts [Deviates.refl _ _, h]

/-- The same pair, written as the product of the book. -/
theorem pair_eq_pi [DecidableEq ι] {i : ι} {s t : ∀ i, A i} (h : Deviates i s t) :
    ({s, t} : Set (∀ i, A i)) =
      Set.univ.pi (Function.update (fun j => ({s j} : Set (A j))) i {s i, t i}) := by
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ_pi]
  constructor
  · rintro (rfl | rfl) j <;> by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
    · subst hj
      simp
    · simp [Function.update_of_ne hj, h j hj]
  · intro hu
    have hd : Deviates i s u := fun j hj => by simpa [Function.update_of_ne hj] using hu j
    have hi := hu i
    simp only [Function.update_self, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    exact hi.imp hd.eq (h.symm.trans hd).eq

/-- The line `S_i × ∏_{j ≠ i} {s_j}` through a profile of `B`. -/
def lineThrough (i : ι) (s : ∀ i, A i) (B : Set (∀ i, A i)) : Set (∀ i, A i) :=
  {t | t ∈ B ∧ Deviates i s t}

/-- The line through `s`, written as the product of the book (p. 146). -/
theorem lineThrough_eq_pi [DecidableEq ι] {i : ι} {s : ∀ i, A i} {S : ∀ i, Set (A i)}
    (hs : ∀ i, s i ∈ S i) : lineThrough i s (Set.univ.pi S) =
      Set.univ.pi fun j => if j = i then S j else {s j} := by
  ext t
  simp only [lineThrough, Set.mem_ofPred_eq, Set.mem_univ_pi]
  constructor
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · simpa [hj] using h1 j
    · simpa [hj] using h2 j hj
  · intro h
    have hd : Deviates i s t := fun j hj => by simpa [hj] using h j
    refine ⟨fun j => ?_, hd⟩
    by_cases hj : j = i
    · simpa [hj] using h j
    · rw [hd j hj]
      exact hs j

theorem isGameForm_lineThrough {i : ι} {s : ∀ i, A i} {B : Set (∀ i, A i)} (hs : s ∈ B) :
    IsGameForm (lineThrough i s B) :=
  isGameForm_of_deviates ⟨s, hs, Deviates.refl _ _⟩ fun _ ht => ht.2

theorem isLine_of_deviates {B : Set (∀ i, A i)} {i : ι} {s : ∀ i, A i}
    (h : ∀ t ∈ B, Deviates i s t) : IsLine B :=
  ⟨i, fun t ht u hu => (h t ht).symm.trans (h u hu)⟩

/-- A line in the words of the book (p. 144): for some `i`, every `S_j` with `j ≠ i` is a
singleton. (The book prints `S_i` for `S_j`.) -/
theorem claim_10_1_isLine_iff {S : ∀ i, Set (A i)} (h : ∀ i, (S i).Nonempty) :
    IsLine (Set.univ.pi S) ↔ ∃ i, ∀ j, j ≠ i → ∃ a, S j = {a} := by
  classical
  refine exists_congr fun i => ⟨fun hl j hj => ?_, fun hl s hs t ht j hj => ?_⟩
  · choose s hs using h
    refine ⟨s j, Set.eq_singleton_iff_unique_mem.2 ⟨hs j, fun a ha => ?_⟩⟩
    have := hl s (Set.mem_univ_pi.2 hs) (Function.update s j a) (Set.mem_univ_pi.2 fun k => by
      by_cases hk : k = j
      · subst hk
        simpa using ha
      · simpa [Function.update_of_ne hk] using hs k) j hj
    simpa using this
  · obtain ⟨a, ha⟩ := hl j hj
    have h1 := Set.mem_univ_pi.1 hs j
    have h2 := Set.mem_univ_pi.1 ht j
    rw [ha] at h1 h2
    exact h2.trans h1.symm

/-! ### Claims of the text -/

/-- Strong Nash rationalization implies weak Nash rationalization (p. 144). -/
theorem StronglyNash.weakly (h : StronglyNash R c) : WeaklyNash R c := fun B hB => (h B hB).subset

/-- "Weak Nash rationalizability by weak orders has no empirical content" (p. 144). -/
theorem claim_10_1_weak_no_content (c : ChoiceFunction (∀ i, A i)) :
    ∃ R : ι → (∀ i, A i) → (∀ i, A i) → Prop, (∀ i, IsPreference (R i)) ∧ WeaklyNash R c :=
  ⟨fun _ _ _ => True, fun _ => isPreference_true _, fun B hB _ hs =>
    ⟨c.choice_subset B hB hs, fun _ _ _ _ => trivial⟩⟩

/-- With one player Nash rationalization is the strong rationalization of Chapter 2 (p. 144:
"a line can be understood as a single-agent decision problem"). -/
theorem claim_10_1_one_player [Unique ι] :
    StronglyNash R c ↔ c.StronglyRationalizes (R default) := by
  refine forall₂_congr fun B hB => ?_
  have : {s | IsNash R B s} = {s | s ∈ B ∧ ∀ t ∈ B, R default s t} := by
    ext s
    refine and_congr_right fun _ => ⟨fun h t ht => h default t ht fun j hj =>
      absurd (Subsingleton.elim _ _) hj, fun h i t ht _ => ?_⟩
    rw [Subsingleton.elim i default]
    exact h t ht
  rw [this]

/-- The join of two game forms (p. 144): `∏ (S_i ∪ S_i')` is the least game form that contains
both. -/
theorem claim_10_1_join {S S' : ∀ i, Set (A i)} (h : ∀ i, (S i).Nonempty)
    (h' : ∀ i, (S' i).Nonempty) :
    IsGameForm (Set.univ.pi fun i => S i ∪ S' i) ∧
      Set.univ.pi S ⊆ Set.univ.pi (fun i => S i ∪ S' i) ∧
      Set.univ.pi S' ⊆ Set.univ.pi (fun i => S i ∪ S' i) ∧
      ∀ B, IsGameForm B → Set.univ.pi S ⊆ B → Set.univ.pi S' ⊆ B →
        Set.univ.pi (fun i => S i ∪ S' i) ⊆ B := by
  refine ⟨isGameForm_pi fun i => (h i).inl, Set.pi_mono fun i _ => Set.subset_union_left,
    Set.pi_mono fun i _ => Set.subset_union_right, ?_⟩
  rintro _ ⟨T, -, rfl⟩ h1 h2
  have k1 := (Set.univ_pi_subset_univ_pi_iff.1 h1).resolve_right fun ⟨i, hi⟩ => (h i).ne_empty hi
  have k2 := (Set.univ_pi_subset_univ_pi_iff.1 h2).resolve_right fun ⟨i, hi⟩ => (h' i).ne_empty hi
  exact Set.pi_mono fun i _ => Set.union_subset (k1 i) (k2 i)

/-- The meet of two game forms that intersect (p. 144): their intersection is a game form, hence
the largest one contained in both. -/
theorem claim_10_1_meet {B B' : Set (∀ i, A i)} (hB : IsGameForm B) (hB' : IsGameForm B')
    (h : (B ∩ B').Nonempty) : IsGameForm (B ∩ B') := by
  obtain ⟨S, -, rfl⟩ := hB
  obtain ⟨S', -, rfl⟩ := hB'
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨fun i => S i ∩ S' i, fun i => ⟨s i, h1 i trivial, h2 i trivial⟩, ?_⟩
  ext t
  simp only [Set.mem_inter_iff, Set.mem_univ_pi, forall_and]

/-- **False as printed** (p. 144): under inclusion the game forms, which are nonempty, are not a
lattice. Two disjoint game forms have no common lower bound. -/
theorem claim_10_1_lattice_printed_false :
    ∃ B B' : Set (Fin 2 → Fin 2), IsGameForm B ∧ IsGameForm B' ∧
      ¬ ∃ D, IsGameForm D ∧ D ⊆ B ∧ D ⊆ B' := by
  have h : ∀ s : Fin 2 → Fin 2, IsGameForm {s} := fun s =>
    isGameForm_of_deviates (i := 0) (s := s) ⟨s, rfl⟩ fun t ht => by
      rw [Set.mem_singleton_iff.1 ht]
      exact Deviates.refl _ _
  refine ⟨{![0, 0]}, {![1, 1]}, h _, h _, ?_⟩
  rintro ⟨D, hD, h1, h2⟩
  obtain ⟨s, hs⟩ := hD.nonempty
  have := (Set.mem_singleton_iff.1 (h1 hs)).symm.trans (Set.mem_singleton_iff.1 (h2 hs))
  exact absurd (congrFun this 0) (by decide)

end CE.Games
