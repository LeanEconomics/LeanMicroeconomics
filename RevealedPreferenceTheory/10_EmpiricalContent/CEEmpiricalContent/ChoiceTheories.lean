/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEEmpiricalContent.RationalChoice
import CEAbstractChoice.WeakAxiomTheorems

/-!
# Choice theories as theories of relational structures

Chambers and Echenique, *Revealed Preference Theory*, Section 13.3 (pp. 194-195): the languages
`{∈, ∉, c, c̃}` and `{∈, ∉, c, c̃, ⊆, ⊈}`, choice functions as structures, choice theories,
Example 13.4, and the congruence axiom and the weak axiom of revealed preference as UNCAF axioms.

The domain of the structure of a choice function on `X` is the disjoint union of `X` and the
family of budgets. The symbols `∈, ∉, c, c̃` relate an alternative to a budget, and `⊆, ⊈` relate
two budgets; all other pairs are unrelated. A structure has a nonempty domain, so the set of
alternatives is assumed to be nonempty.
-/

namespace CE.EmpiricalContent

open CE.Foundations CE.AbstractChoice Relation

universe u

/-- The language `{∈, ∉, c, c̃}` (p. 195), with symbols `0, 1, 2, 3` in this order. -/
abbrev choiceLang : Language := binLang (Fin 4)

/-- The language `{∈, ∉, c, c̃, ⊆, ⊈}` (p. 195), with symbols `0, …, 5` in this order. -/
abbrev choiceLangSub : Language := binLang (Fin 6)

variable {X Y : Type u}

/-- The relations `∈, ∉, c, c̃, ⊆, ⊈` of a choice function. -/
def choiceRelSub (c : ChoiceFunction X) (R : Fin 6) : X ⊕ c.budgets → X ⊕ c.budgets → Prop
  | .inl a, .inr B => ![a ∈ B.1, a ∉ B.1, a ∈ c.choice B.1, a ∉ c.choice B.1, False, False] R
  | .inr B, .inr B' => ![False, False, False, False, B.1 ⊆ B'.1, ¬ B.1 ⊆ B'.1] R
  | _, _ => False

/-- The relations `∈, ∉, c, c̃` of a choice function. -/
def choiceRel (c : ChoiceFunction X) (R : Fin 4) : X ⊕ c.budgets → X ⊕ c.budgets → Prop
  | .inl a, .inr B => ![a ∈ B.1, a ∉ B.1, a ∈ c.choice B.1, a ∉ c.choice B.1] R
  | _, _ => False

/-- The structure of a choice function in the language `{∈, ∉, c, c̃}` (p. 195). -/
abbrev choiceStr [Nonempty X] (c : ChoiceFunction X) : RelStructure.{u} choiceLang :=
  binStr (X ⊕ c.budgets) (choiceRel c)

/-- The structure of a choice function in the language `{∈, ∉, c, c̃, ⊆, ⊈}` (p. 195). -/
abbrev choiceStrSub [Nonempty X] (c : ChoiceFunction X) : RelStructure.{u} choiceLangSub :=
  binStr (X ⊕ c.budgets) (choiceRelSub c)

/-- The choice theory of a class `P` of choice functions (p. 195): the structures isomorphic to
the structure of a member of the class. -/
def choiceTheory (P : ∀ X : Type u, ChoiceFunction X → Prop) : Theory.{u} choiceLang where
  mem M := ∃ (X : Type u) (_ : Nonempty X) (c : ChoiceFunction X),
    P X c ∧ Isomorphic (choiceStr c) M
  iso_closed _ _ h := fun ⟨X, hX, c, hc, hi⟩ => ⟨X, hX, c, hc, hi.trans h⟩

/-- The same in the language with set containment. -/
def choiceTheorySub (P : ∀ X : Type u, ChoiceFunction X → Prop) : Theory.{u} choiceLangSub where
  mem M := ∃ (X : Type u) (_ : Nonempty X) (c : ChoiceFunction X),
    P X c ∧ Isomorphic (choiceStrSub c) M
  iso_closed _ _ h := fun ⟨X, hX, c, hc, hi⟩ => ⟨X, hX, c, hc, hi.trans h⟩

/-- `T_choice`, the theory of all choice functions (p. 195). -/
def allChoice : Theory.{u} choiceLang := choiceTheory fun _ _ => True

/-- `T'_choice`, the theory of all choice functions in the language with containment (p. 195). -/
def allChoiceSub : Theory.{u} choiceLangSub := choiceTheorySub fun _ _ => True

theorem choiceStr_mem_all [Nonempty X] (c : ChoiceFunction X) : allChoice.mem (choiceStr c) :=
  ⟨X, inferInstance, c, trivial, Isomorphic.refl _⟩

theorem choiceStrSub_mem_all [Nonempty X] (c : ChoiceFunction X) :
    allChoiceSub.mem (choiceStrSub c) :=
  ⟨X, inferInstance, c, trivial, Isomorphic.refl _⟩

/-! ### Isomorphic choice functions -/

/-- An isomorphism of the structures of two choice functions comes from a bijection of the
alternatives that carries budgets to budgets and choices to choices. -/
theorem choice_iso [Nonempty X] [Nonempty Y] {c : ChoiceFunction X} {c' : ChoiceFunction Y}
    (h : Isomorphic (choiceStr c) (choiceStr c')) : ∃ e : X ≃ Y,
      ∀ B ∈ c.budgets, ∃ B' ∈ c'.budgets, (∀ a, a ∈ B ↔ e a ∈ B') ∧
        ∀ a, a ∈ c.choice B ↔ e a ∈ c'.choice B' := by
  obtain ⟨η, hη⟩ : ∃ η : X ⊕ c.budgets ≃ Y ⊕ c'.budgets, ∀ R a b,
      choiceRel c R a b ↔ choiceRel c' R (η a) (η b) := bin_isomorphic_iff.1 h
  have key : ∀ (a : X) (B : c.budgets), a ∈ B.1 →
      ∃ b B', η (.inl a) = .inl b ∧ η (.inr B) = .inr B' := by
    intro a B ha
    have h1 : choiceRel c' 0 (η (.inl a)) (η (.inr B)) := (hη 0 (.inl a) (.inr B)).1 ha
    rcases h2 : η (.inl a) with b | b <;> rcases h3 : η (.inr B) with B' | B' <;>
      rw [h2, h3] at h1
    · exact h1.elim
    · exact ⟨b, B', rfl, rfl⟩
    · exact h1.elim
    · exact h1.elim
  have key' : ∀ (b : Y) (B : c'.budgets), b ∈ B.1 → ∃ B', η.symm (.inr B) = .inr B' := by
    intro b B hb
    have h1 : choiceRel c 0 (η.symm (.inl b)) (η.symm (.inr B)) := by
      refine (hη 0 _ _).2 ?_
      rw [η.apply_symm_apply, η.apply_symm_apply]
      exact hb
    rcases h2 : η.symm (.inl b) with a | a <;> rcases h3 : η.symm (.inr B) with B' | B' <;>
      rw [h2, h3] at h1
    · exact h1.elim
    · exact ⟨B', rfl⟩
    · exact h1.elim
    · exact h1.elim
  have hB : ∀ B : c.budgets, ∃ B', η (.inr B) = .inr B' := fun B => by
    obtain ⟨a, ha⟩ := c.budget_nonempty B.1 B.2
    obtain ⟨-, B', -, h⟩ := key a B ha
    exact ⟨B', h⟩
  have hB' : ∀ B : c'.budgets, ∃ B', η.symm (.inr B) = .inr B' := fun B => by
    obtain ⟨a, ha⟩ := c'.budget_nonempty B.1 B.2
    exact key' a B ha
  have ha : ∀ a : X, ∃ b, η (.inl a) = .inl b := by
    intro a
    rcases h2 : η (.inl a) with b | B
    · exact ⟨b, rfl⟩
    · obtain ⟨B', h3⟩ := hB' B
      rw [← h2, η.symm_apply_apply] at h3
      cases h3
  have hb : ∀ b : Y, ∃ a, η.symm (.inl b) = .inl a := by
    intro b
    rcases h2 : η.symm (.inl b) with a | B
    · exact ⟨a, rfl⟩
    · obtain ⟨B', h3⟩ := hB B
      rw [← h2, η.apply_symm_apply] at h3
      cases h3
  choose f hf using ha
  choose g hg using hb
  refine ⟨⟨f, g, fun a => ?_, fun b => ?_⟩, fun B hBc => ?_⟩
  · have : (Sum.inl (g (f a)) : X ⊕ c.budgets) = .inl a := by
      rw [← hg, ← hf, η.symm_apply_apply]
    exact Sum.inl.inj this
  · have : (Sum.inl (f (g b)) : Y ⊕ c'.budgets) = .inl b := by
      rw [← hf, ← hg, η.apply_symm_apply]
    exact Sum.inl.inj this
  · obtain ⟨B', h3⟩ := hB ⟨B, hBc⟩
    refine ⟨B'.1, B'.2, fun a => ?_, fun a => ?_⟩
    · have h4 := hη 0 (.inl a) (.inr ⟨B, hBc⟩)
      rw [hf, h3] at h4
      exact h4
    · have h4 := hη 2 (.inl a) (.inr ⟨B, hBc⟩)
      rw [hf, h3] at h4
      exact h4

/-- An isomorphism in the language with containment is one in the smaller language. -/
theorem choice_iso_of_sub [Nonempty X] [Nonempty Y] {c : ChoiceFunction X}
    {c' : ChoiceFunction Y} (h : Isomorphic (choiceStrSub c) (choiceStrSub c')) :
    Isomorphic (choiceStr c) (choiceStr c') := by
  have red : ∀ {Z : Type u} (d : ChoiceFunction Z) (R : Fin 4) (a b : Z ⊕ d.budgets),
      choiceRel d R a b ↔ choiceRelSub d (Fin.castLE (by decide) R) a b := by
    intro Z d R a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases R <;> exact Iff.rfl
  obtain ⟨η, hη⟩ := bin_isomorphic_iff.1 h
  exact bin_isomorphic_iff.2 ⟨η, fun R a b =>
    ((red c R a b).trans (hη _ a b)).trans (red c' R _ _).symm⟩

/-- Strong rationalization is carried along an isomorphism. -/
theorem stronglyRationalizes_of_iso [Nonempty X] [Nonempty Y] {c : ChoiceFunction X}
    {c' : ChoiceFunction Y} (h : Isomorphic (choiceStr c) (choiceStr c')) : ∃ e : X ≃ Y,
      ∀ R : Y → Y → Prop, c'.StronglyRationalizes R →
        c.StronglyRationalizes fun a b => R (e a) (e b) := by
  obtain ⟨e, he⟩ := choice_iso h
  refine ⟨e, fun R hR B hB => ?_⟩
  obtain ⟨B', hB', h1, h2⟩ := he B hB
  ext a
  rw [h2, hR B' hB']
  refine ⟨fun ⟨h3, h4⟩ => ⟨(h1 a).2 h3, fun b hb => h4 _ ((h1 b).1 hb)⟩,
    fun ⟨h3, h4⟩ => ⟨(h1 a).1 h3, fun b hb => ?_⟩⟩
  have : R (e a) (e (e.symm b)) := h4 (e.symm b) ((h1 _).2 (by rwa [e.apply_symm_apply]))
  rwa [e.apply_symm_apply] at this

/-! ### Choice functions observed on part of the data -/

/-- What is seen of a choice function `c` when only the alternatives in `S` and the budgets in
`𝓑` are observed. -/
def subChoice (c : ChoiceFunction X) (S : Set X) (𝓑 : Set (Set X)) (h𝓑 : 𝓑 ⊆ c.budgets)
    (hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c.choice B) : ChoiceFunction S where
  budgets := {D | ∃ B ∈ 𝓑, D = {a : S | a.1 ∈ B}}
  choice D := {a | ∃ B ∈ 𝓑, D = {a : S | a.1 ∈ B} ∧ a.1 ∈ c.choice B}
  budget_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨a, haS, ha⟩ := hne B hB
    exact ⟨⟨a, haS⟩, c.choice_subset B (h𝓑 hB) ha⟩
  choice_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨a, haS, ha⟩ := hne B hB
    exact ⟨⟨a, haS⟩, B, hB, rfl, ha⟩
  choice_subset := by
    rintro _ - a ⟨B, hB, rfl, ha⟩
    exact c.choice_subset B (h𝓑 hB) ha

theorem subChoice_choice (c : ChoiceFunction X) {S : Set X} {𝓑 : Set (Set X)}
    (h𝓑 : 𝓑 ⊆ c.budgets) (hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c.choice B)
    (hinj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B ↔ a ∈ B') → B = B') {B : Set X} (hB : B ∈ 𝓑)
    (a : S) : a ∈ (subChoice c S 𝓑 h𝓑 hne).choice {a : S | a.1 ∈ B} ↔ a.1 ∈ c.choice B := by
  refine ⟨fun ⟨B', hB', h1, h2⟩ => ?_, fun h => ⟨B, hB, rfl, h⟩⟩
  have : B = B' := hinj B hB B' hB' fun b hb => by
    have := congrArg (fun D => (⟨b, hb⟩ : S) ∈ D) h1
    exact Iff.of_eq this
  rwa [this]

/-- If the observed alternatives distinguish the observed budgets, then what is seen of `c` is
contained in the structure of `c`. -/
theorem subChoice_embeds (c : ChoiceFunction X) {S : Set X} [Nonempty X] [Nonempty S]
    {𝓑 : Set (Set X)} (h𝓑 : 𝓑 ⊆ c.budgets) (hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c.choice B)
    (hinj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B ↔ a ∈ B') → B = B') :
    Embeds (choiceStr (subChoice c S 𝓑 h𝓑 hne)) (choiceStr c) ∧
      ((∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B → a ∈ B') → B ⊆ B') →
        Embeds (choiceStrSub (subChoice c S 𝓑 h𝓑 hne)) (choiceStrSub c)) := by
  have hg : ∀ D : (subChoice c S 𝓑 h𝓑 hne).budgets, ∃ B ∈ 𝓑, D.1 = {a : S | a.1 ∈ B} :=
    fun D => D.2
  choose g hg𝓑 hgD using hg
  let f : S ⊕ (subChoice c S 𝓑 h𝓑 hne).budgets → X ⊕ c.budgets :=
    Sum.map Subtype.val fun D => ⟨g D, h𝓑 (hg𝓑 D)⟩
  have hf : Function.Injective f := by
    refine Subtype.val_injective.sumMap fun D D' h => ?_
    have h' : g D = g D' := congrArg Subtype.val h
    exact Subtype.ext (by rw [hgD D, hgD D', h'])
  have h0 : ∀ (a : S) (D : (subChoice c S 𝓑 h𝓑 hne).budgets), a ∈ D.1 ↔ a.1 ∈ g D := by
    intro a D
    nth_rw 1 [hgD D]
    exact Iff.rfl
  have h2 : ∀ (a : S) (D : (subChoice c S 𝓑 h𝓑 hne).budgets),
      a ∈ (subChoice c S 𝓑 h𝓑 hne).choice D.1 ↔ a.1 ∈ c.choice (g D) := by
    intro a D
    nth_rw 1 [hgD D]
    exact subChoice_choice c h𝓑 hne hinj (hg𝓑 D) a
  constructor
  · refine bin_embeds_iff.2 ⟨f, hf, fun R a b hab => ?_⟩
    rcases a with a | a <;> rcases b with D | D <;> try exact hab.elim
    fin_cases R
    · exact (h0 a D).1 hab
    · exact fun h => hab ((h0 a D).2 h)
    · exact (h2 a D).1 hab
    · exact fun h => hab ((h2 a D).2 h)
  · intro hsub
    refine bin_embeds_iff.2 ⟨f, hf, fun R a b hab => ?_⟩
    rcases a with a | D <;> rcases b with D' | D' <;> try exact hab.elim
    · fin_cases R
      · exact (h0 a D').1 hab
      · exact fun h => hab ((h0 a D').2 h)
      · exact (h2 a D').1 hab
      · exact fun h => hab ((h2 a D').2 h)
      · exact hab.elim
      · exact hab.elim
    · fin_cases R
      · exact hab.elim
      · exact hab.elim
      · exact hab.elim
      · exact hab.elim
      · exact hsub _ (hg𝓑 D) _ (hg𝓑 D') fun a haS ha =>
          (h0 ⟨a, haS⟩ D').1 (hab ((h0 ⟨a, haS⟩ D).2 ha))
      · exact fun h => hab fun a ha => (h0 a D').2 (h ((h0 a D).1 ha))

/-! ### Congruence and the weak axiom are UNCAF axioms -/

/-- The formula `x ≽ y` or `x ≻ y` of the revealed preference pair, seen at the budget `E`:
`x ∈ E ∧ y ∈ E ∧ c(x, E)`, with `c̃(y, E)` added in the strict case. -/
def revealedAtoms {V : Type} (strict : Bool) (x y E : V) : List (Atom choiceLang V) :=
  binAtom 0 x E :: binAtom 0 y E :: binAtom 2 x E ::
    (if strict = true then [binAtom 3 y E] else [])

/-- The congruence axiom for cycles of length `m + 1` whose links are weak or strict (p. 191).
The variables `(i, 0)` are the alternatives and `(i, 1)` the budgets. -/
noncomputable def congruenceAxiom (m : ℕ) (s : Fin (m + 1) → Bool) : UncafAxiom choiceLang :=
  mkAxiom (V := Fin (m + 1) × Fin 2)
    ((List.finRange (m + 1)).flatMap fun i => revealedAtoms (s i) (i, 0) (i + 1, 0) (i, 1))
    (by simp [List.finRange_succ, revealedAtoms])

/-- The revealed preference relations of a structure. -/
def strRevealed (M : RelStructure.{u} choiceLang) (x y : M.carrier) : Prop :=
  ∃ E, M.bin 0 x E ∧ M.bin 0 y E ∧ M.bin 2 x E

/-- The strict revealed preference relation of a structure. -/
def strStrictlyRevealed (M : RelStructure.{u} choiceLang) (x y : M.carrier) : Prop :=
  ∃ E, M.bin 0 x E ∧ M.bin 0 y E ∧ M.bin 2 x E ∧ M.bin 3 y E

theorem revealedAtoms_holds (M : RelStructure.{u} choiceLang) {V : Type} (v : V → M.carrier)
    (b : Bool) (x y E : V) : (∀ a ∈ revealedAtoms b x y E, atomHolds M v a) ↔
      M.bin 0 (v x) (v E) ∧ M.bin 0 (v y) (v E) ∧ M.bin 2 (v x) (v E) ∧
        (b = true → M.bin 3 (v y) (v E)) := by
  unfold revealedAtoms
  cases b <;> simp [binAtom_holds]

theorem congruenceAxiom_trueIn (m : ℕ) (s : Fin (m + 1) → Bool)
    (M : RelStructure.{u} choiceLang) : (congruenceAxiom m s).TrueIn M ↔
      ¬ ∃ x : Fin (m + 1) → M.carrier, ∀ i, if s i = true then
        strStrictlyRevealed M (x i) (x (i + 1)) else strRevealed M (x i) (x (i + 1)) := by
  unfold congruenceAxiom
  rw [mkAxiom_trueIn, not_exists]
  simp only [List.mem_flatMap, List.mem_finRange, true_and, forall_exists_index]
  have hcomm : ∀ v : Fin (m + 1) × Fin 2 → M.carrier,
      (∀ a i, a ∈ revealedAtoms (s i) (i, (0 : Fin 2)) (i + 1, 0) (i, 1) → atomHolds M v a) ↔
        ∀ i, M.bin 0 (v (i, 0)) (v (i, 1)) ∧ M.bin 0 (v (i + 1, 0)) (v (i, 1)) ∧
          M.bin 2 (v (i, 0)) (v (i, 1)) ∧ (s i = true → M.bin 3 (v (i + 1, 0)) (v (i, 1))) :=
    fun v => ⟨fun h i => (revealedAtoms_holds M v _ _ _ _).1 fun a ha => h a i ha,
      fun h a i ha => (revealedAtoms_holds M v _ _ _ _).2 (h i) a ha⟩
  constructor
  · intro h x hx
    have hE : ∀ i, ∃ E, M.bin 0 (x i) E ∧ M.bin 0 (x (i + 1)) E ∧ M.bin 2 (x i) E ∧
        (s i = true → M.bin 3 (x (i + 1)) E) := by
      intro i
      have := hx i
      split_ifs at this with hi
      · obtain ⟨E, h1, h2, h3, h4⟩ := this
        exact ⟨E, h1, h2, h3, fun _ => h4⟩
      · obtain ⟨E, h1, h2, h3⟩ := this
        exact ⟨E, h1, h2, h3, fun h => absurd h hi⟩
    choose E hE using hE
    exact h (fun p => if p.2 = 0 then x p.1 else E p.1) ((hcomm _).2 fun i => by simpa using hE i)
  · intro h v hv
    refine h (fun i => v (i, 0)) fun i => ?_
    obtain ⟨h1, h2, h3, h4⟩ := (hcomm v).1 hv i
    split_ifs with hi
    · exact ⟨_, h1, h2, h3, h4 hi⟩
    · exact ⟨_, h1, h2, h3⟩

/-- The list of the congruence axioms. -/
def congruenceAxioms : Set (UncafAxiom choiceLang) :=
  {φ | ∃ (m : ℕ) (s : Fin (m + 1) → Bool), (∃ i, s i = true) ∧ φ = congruenceAxiom m s}

theorem choiceStr_member [Nonempty X] {c : ChoiceFunction X} {x E : X ⊕ c.budgets}
    (h : choiceRel c 0 x E) : ∃ a B, x = .inl a ∧ E = .inr B ∧ a ∈ B.1 := by
  rcases x with a | a <;> rcases E with B | B <;> try exact h.elim
  exact ⟨a, B, rfl, rfl, h⟩

/-- The relations of the structure of a choice function are its revealed preference pair. -/
theorem choiceStr_revealed [Nonempty X] (c : ChoiceFunction X) (x y : X ⊕ c.budgets) :
    (strRevealed (choiceStr c) x y ↔ ∃ a b, x = .inl a ∧ y = .inl b ∧ c.Revealed a b) ∧
      (strStrictlyRevealed (choiceStr c) x y ↔
        ∃ a b, x = .inl a ∧ y = .inl b ∧ c.StrictlyRevealed a b) := by
  constructor
  · constructor
    · rintro ⟨E, h1, h2, h3⟩
      obtain ⟨a, B, rfl, rfl, ha⟩ := choiceStr_member h1
      obtain ⟨b, B', rfl, hB, hb⟩ := choiceStr_member h2
      cases hB
      exact ⟨a, b, rfl, rfl, B.1, B.2, ha, hb, h3⟩
    · rintro ⟨a, b, rfl, rfl, B, hB, h1, h2, h3⟩
      exact ⟨.inr ⟨B, hB⟩, h1, h2, h3⟩
  · constructor
    · rintro ⟨E, h1, h2, h3, h4⟩
      obtain ⟨a, B, rfl, rfl, ha⟩ := choiceStr_member h1
      obtain ⟨b, B', rfl, hB, hb⟩ := choiceStr_member h2
      cases hB
      exact ⟨a, b, rfl, rfl, B.1, B.2, ha, hb, h3, h4⟩
    · rintro ⟨a, b, rfl, rfl, B, hB, h1, h2, h3, h4⟩
      exact ⟨.inr ⟨B, hB⟩, h1, h2, h3, h4⟩

/-- **Congruence is UNCAF** (p. 191): a choice function is congruent iff all congruence axioms
are true in its structure. -/
theorem claim_13_1_congruence_uncaf [Nonempty X] (c : ChoiceFunction X) :
    (theoryOf congruenceAxioms).mem (choiceStr c) ↔ c.Congruent := by
  have h0 : c.Congruent ↔
      AcyclicPair (fun x y => c.Revealed x y ∨ c.StrictlyRevealed x y) c.StrictlyRevealed := by
    have : (fun x y => c.Revealed x y ∨ c.StrictlyRevealed x y) = c.Revealed := by
      funext x y
      exact propext ⟨fun h => h.elim id (c.revealed_isOrderPair x y), Or.inl⟩
    rw [this]
    exact Iff.rfl
  rw [h0, acyclic_iff_no_mixed_cycle]
  constructor
  · rintro h ⟨m, s, x, hs, hx⟩
    refine (congruenceAxiom_trueIn m s _).1 (h _ ⟨m, s, hs, rfl⟩) ⟨fun i => .inl (x i), fun i => ?_⟩
    have := hx i
    split_ifs at this ⊢
    · exact (choiceStr_revealed c _ _).2.2 ⟨_, _, rfl, rfl, this⟩
    · exact (choiceStr_revealed c _ _).1.2 ⟨_, _, rfl, rfl, this⟩
  · rintro h φ ⟨m, s, hs, rfl⟩
    refine (congruenceAxiom_trueIn m s _).2 fun ⟨x, hx⟩ => ?_
    have hy : ∀ i, ∃ a, x i = .inl a := by
      intro i
      have := hx i
      split_ifs at this
      · obtain ⟨a, _, ha, _⟩ := (choiceStr_revealed c _ _).2.1 this
        exact ⟨a, ha⟩
      · obtain ⟨a, _, ha, _⟩ := (choiceStr_revealed c _ _).1.1 this
        exact ⟨a, ha⟩
    choose y hy using hy
    refine h ⟨m, s, y, hs, fun i => ?_⟩
    have := hx i
    split_ifs at this ⊢
    · obtain ⟨a, b, ha, hb, hab⟩ := (choiceStr_revealed c _ _).2.1 this
      rw [hy] at ha hb
      cases ha
      cases hb
      exact hab
    · obtain ⟨a, b, ha, hb, hab⟩ := (choiceStr_revealed c _ _).1.1 this
      rw [hy] at ha hb
      cases ha
      cases hb
      exact hab

/-- A choice theory singled out by UNCAF axioms among all choice functions: membership of the
structure of a choice function, and equality with the relative empirical content. -/
theorem choiceTheory_of_axioms {P : ∀ X : Type u, ChoiceFunction X → Prop}
    {Φ : Set (UncafAxiom choiceLang)}
    (h : ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      (theoryOf Φ).mem (choiceStr c) ↔ P X c) :
    choiceTheory P = (theoryOf Φ).inter allChoice ∧
      (∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
        (choiceTheory P).mem (choiceStr c) ↔ P X c) ∧
        (ec (choiceTheory P)).inter allChoice = choiceTheory P := by
  have h1 : choiceTheory P = (theoryOf Φ).inter allChoice := by
    refine theory_ext fun M => ⟨?_, ?_⟩
    · rintro ⟨X, hX, c, hc, hi⟩
      exact ⟨(theoryOf Φ).iso_closed _ _ hi ((h X c).2 hc), X, hX, c, trivial, hi⟩
    · rintro ⟨hM, X, hX, c, -, hi⟩
      exact ⟨X, hX, c, (h X c).1 ((theoryOf Φ).iso_closed _ _ hi.symm hM), hi⟩
  refine ⟨h1, fun X _ c => ?_, ?_⟩
  · rw [h1]
    exact ⟨fun hM => (h X c).1 hM.1, fun hc => ⟨(h X c).2 hc, choiceStr_mem_all c⟩⟩
  · have hsub : (choiceTheory P).Sub allChoice := fun M ⟨X, hX, c, _, hi⟩ => ⟨X, hX, c, trivial, hi⟩
    rw [← claim_13_1_display_13_2]
    exact (claim_13_1_relative_iff _ _ hsub).2 ⟨Φ, h1⟩

/-- The theory of choice functions strongly rationalized by a preference relation. -/
def preferenceChoice : Theory.{u} choiceLang :=
  choiceTheory fun _ c => ∃ R, IsPreference R ∧ c.StronglyRationalizes R

/-- The congruence axiom characterizes the empirical content of maximizing a preference relation
(p. 194), and this theory makes no non-falsifiable claims relative to the theory of choice. -/
theorem claim_13_3_congruence :
    preferenceChoice.{u} = (theoryOf congruenceAxioms).inter allChoice ∧
      (ec preferenceChoice.{u}).inter allChoice = preferenceChoice := by
  have := choiceTheory_of_axioms (Φ := congruenceAxioms)
    (P := fun (X : Type u) (c : ChoiceFunction X) => ∃ R, IsPreference R ∧ c.StronglyRationalizes R)
    fun X _ c => (claim_13_1_congruence_uncaf c).trans (theorem_2_6 c).symm
  exact ⟨this.1, this.2.2⟩

/-- The weak axiom of revealed preference in the language `{∈, ∉, c, c̃}`:
`∀ x y E F ¬ (x ∈ E ∧ y ∈ E ∧ c(x, E) ∧ y ∈ F ∧ x ∈ F ∧ c(y, F) ∧ c̃(x, F))`. -/
noncomputable def warpAxiom : UncafAxiom choiceLang :=
  mkAxiom (V := Fin 4) (revealedAtoms false 0 1 2 ++ revealedAtoms true 1 0 3)
    (by simp [revealedAtoms])

theorem warpAxiom_trueIn (M : RelStructure.{u} choiceLang) : warpAxiom.TrueIn M ↔
    ∀ x y, strRevealed M x y → ¬ strStrictlyRevealed M y x := by
  unfold warpAxiom
  rw [mkAxiom_trueIn]
  simp only [List.mem_append, or_imp, forall_and, revealedAtoms_holds]
  constructor
  · rintro h x y ⟨E, h1, h2, h3⟩ ⟨F, h4, h5, h6, h7⟩
    exact h ![x, y, E, F] ⟨⟨h1, h2, h3, by simp⟩, h4, h5, h6, fun _ => h7⟩
  · rintro h v ⟨⟨h1, h2, h3, -⟩, h4, h5, h6, h7⟩
    exact h _ _ ⟨_, h1, h2, h3⟩ ⟨_, h4, h5, h6, h7 trivial⟩

/-- **The weak axiom is an UNCAF axiom** (p. 196). -/
theorem claim_13_3_warp_uncaf [Nonempty X] (c : ChoiceFunction X) :
    (theoryOf {warpAxiom}).mem (choiceStr c) ↔ c.WeakAxiom := by
  change (∀ φ ∈ ({warpAxiom} : Set (UncafAxiom choiceLang)), φ.TrueIn (choiceStr c)) ↔ _
  rw [Set.forall_mem_singleton, warpAxiom_trueIn]
  constructor
  · exact fun h x y h1 h2 => h _ _ ((choiceStr_revealed c _ _).1.2 ⟨x, y, rfl, rfl, h1⟩)
      ((choiceStr_revealed c _ _).2.2 ⟨y, x, rfl, rfl, h2⟩)
  · intro h x y h1 h2
    obtain ⟨a, b, rfl, rfl, hab⟩ := (choiceStr_revealed c _ _).1.1 h1
    obtain ⟨b', a', hb, ha, hba⟩ := (choiceStr_revealed c _ _).2.1 h2
    cases ha
    cases hb
    exact h _ _ hab hba

/-! ### Example 13.4 -/

/-- The observations of Example 13.4 (p. 194). The objects `0, 1, 2` are the alternatives
`x, y, z`; the objects `3, 4, 5` are the budgets `A, B, D`. -/
def exampleRel (R : Fin 4) (a b : Fin 6) : Prop :=
  ![(a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 4) ∨ (a = 0 ∧ b = 5) ∨
      (a = 2 ∧ b = 5), False, (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5),
    a = 0 ∧ b = 5] R

/-- The data set of Example 13.4. -/
def exampleData : Dataset.{0} choiceLang :=
  ⟨binStr (Fin 6) exampleRel, inferInstanceAs (Finite (Fin 6))⟩

/-- **Example 13.4** (Chambers-Echenique, p. 194): `x, y` are feasible in `A`, `y, z` in `B` and
`x, z` in `D`; `x` is chosen from `A`, `y` from `B`, `z` from `D`, and `x` is not chosen from
`D`. These data refute the maximization of a preference relation. -/
theorem example_13_4 : Falsifies exampleData preferenceChoice := by
  rintro ⟨M, hM, h⟩
  rw [claim_13_3_congruence.1] at hM
  obtain ⟨f, -, hr⟩ := bin_embeds_iff.1 h
  have hr' : ∀ (R : Fin 4) (a b : Fin 6), exampleRel R a b → M.bin R (f a) (f b) := hr
  have h1 := (congruenceAxiom_trueIn 2 ![false, false, true] M).1 (hM.1 _ ⟨2, _, ⟨2, rfl⟩, rfl⟩)
  refine h1 ⟨![f (0 : Fin 6), f (1 : Fin 6), f (2 : Fin 6)], fun i => ?_⟩
  fin_cases i
  · exact ⟨f (3 : Fin 6), hr' 0 0 3 (by simp [exampleRel]),
      hr' 0 1 3 (by simp [exampleRel]),
      hr' 2 0 3 (by simp [exampleRel])⟩
  · exact ⟨f (4 : Fin 6), hr' 0 1 4 (by simp [exampleRel]),
      hr' 0 2 4 (by simp [exampleRel]),
      hr' 2 1 4 (by simp [exampleRel])⟩
  · exact ⟨f (5 : Fin 6), hr' 0 2 5 (by simp [exampleRel]),
      hr' 0 0 5 (by simp [exampleRel]),
      hr' 2 2 5 (by simp [exampleRel]),
      hr' 3 0 5 (by simp [exampleRel])⟩

end CE.EmpiricalContent
