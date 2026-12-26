/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEEmpiricalContent.ChoiceTheories

/-!
# Theories of choice without non-falsifiable claims

Chambers and Echenique, *Revealed Preference Theory*, Section 13.3 (pp. 195-196): Theorem 13.5,
Corollary 13.6 and Proposition 13.7.

The definition of a rich theory on p. 195 lets the new alternative belong to no budget at all.
With that definition Theorem 13.5 is false (`theorem_13_5_printed_false`). The proof uses that the
new alternative can be added to one chosen budget and to no other; with this definition (`Rich`)
the theorem holds (`theorem_13_5`, `theorem_13_5_greatest`). In Proposition 13.7 the right-hand
side must be `T_R` instead of `ec(T_R)`.
-/

namespace CE.EmpiricalContent

open CE.Foundations CE.AbstractChoice Relation

universe u

variable {X : Type u}

/-! ### Adding an alternative that is never chosen -/

/-- The budget `B` after a new alternative `none` has been added to the budget `E` only. -/
def extendBudget (E B : Set X) : Set (Option X) :=
  {a | (∃ x ∈ B, a = some x) ∨ (a = none ∧ B = E)}

theorem some_mem_extendBudget {E B : Set X} {x : X} : some x ∈ extendBudget E B ↔ x ∈ B := by
  simp [extendBudget]

theorem none_mem_extendBudget {E B : Set X} : none ∈ extendBudget E B ↔ B = E := by
  simp [extendBudget]

theorem extendBudget_injective {E B B' : Set X} (h : extendBudget E B = extendBudget E B') :
    B = B' := by
  ext x
  rw [← some_mem_extendBudget (E := E), h, some_mem_extendBudget]

/-- The choice function `c*` of the proof of Theorem 13.5 (p. 195): a new alternative is added to
the budget `E` and to no other budget, and it is never chosen. -/
def addAt (c : ChoiceFunction X) (E : Set X) : ChoiceFunction (Option X) where
  budgets := {D | ∃ B ∈ c.budgets, D = extendBudget E B}
  choice D := {a | ∃ B ∈ c.budgets, D = extendBudget E B ∧ ∃ x ∈ c.choice B, a = some x}
  budget_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨x, hx⟩ := c.budget_nonempty B hB
    exact ⟨some x, some_mem_extendBudget.2 hx⟩
  choice_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨x, hx⟩ := c.choice_nonempty B hB
    exact ⟨some x, B, hB, rfl, x, hx, rfl⟩
  choice_subset := by
    rintro _ - _ ⟨B, hB, rfl, x, hx, rfl⟩
    exact some_mem_extendBudget.2 (c.choice_subset B hB hx)

theorem addAt_choice (c : ChoiceFunction X) (E : Set X) {B : Set X} (hB : B ∈ c.budgets)
    (a : Option X) :
    a ∈ (addAt c E).choice (extendBudget E B) ↔ ∃ x ∈ c.choice B, a = some x := by
  refine ⟨fun ⟨B', _, h, hx⟩ => ?_, fun h => ⟨B, hB, rfl, h⟩⟩
  rwa [extendBudget_injective h]

/-- A theory of choice is **rich** (corrected definition, p. 195): to any budget of any of its
choice functions, and to that budget only, one can add a new alternative that is never chosen. -/
def Rich (T : Theory.{u} choiceLang) : Prop :=
  ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X), T.mem (choiceStr c) →
    ∀ E ∈ c.budgets, T.mem (choiceStr (addAt c E))

/-- The definition of rich as printed (p. 195): there are a new alternative and a choice function
`c'` in the theory on the enlarged set with `Σ = {E ∩ X : E ∈ Σ'}` and `c'(E) = c(E ∩ X)`. -/
def PrintedRich (T : Theory.{u} choiceLang) : Prop :=
  ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X), T.mem (choiceStr c) →
    ∃ c' : ChoiceFunction (Option X), T.mem (choiceStr c') ∧
      c.budgets = {E | ∃ E' ∈ c'.budgets, E = some ⁻¹' E'} ∧
        ∀ E' ∈ c'.budgets, c'.choice E' = some '' c.choice (some ⁻¹' E')

/-- A theory of choice satisfies condition alpha if all its choice functions do (p. 195). -/
def SatisfiesAlpha (T : Theory.{u} choiceLang) : Prop :=
  ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X), T.mem (choiceStr c) → c.ConditionAlpha

/-- For choice functions with a budget the corrected condition implies the printed one. -/
theorem claim_13_3_rich_printed {T : Theory.{u} choiceLang} (hT : Rich T) [Nonempty X]
    (c : ChoiceFunction X) (hc : T.mem (choiceStr c)) (hne : c.budgets.Nonempty) :
    ∃ c' : ChoiceFunction (Option X), T.mem (choiceStr c') ∧
      c.budgets = {E | ∃ E' ∈ c'.budgets, E = some ⁻¹' E'} ∧
        ∀ E' ∈ c'.budgets, c'.choice E' = some '' c.choice (some ⁻¹' E') := by
  obtain ⟨E, hE⟩ := hne
  have hpre : ∀ B : Set X, some ⁻¹' extendBudget E B = B := fun B => by
    ext x
    exact some_mem_extendBudget
  refine ⟨addAt c E, hT X c hc E hE, ?_, ?_⟩
  · ext B
    constructor
    · exact fun hB => ⟨_, ⟨B, hB, rfl⟩, (hpre B).symm⟩
    · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
      rwa [hpre]
  · rintro _ ⟨B, hB, rfl⟩
    rw [hpre]
    ext a
    rw [addAt_choice c E hB]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

/-! ### Theorem 13.5 -/

/-- **Theorem 13.5** (Chambers-Echenique, p. 195), first part, with the corrected definition of
rich: if `T` is rich, satisfies condition alpha and makes no non-falsifiable claims relative to
the theory of choice, then all its choice functions satisfy the weak axiom. -/
theorem theorem_13_5 {T : Theory.{u} choiceLang} (hr : Rich T) (ha : SatisfiesAlpha T)
    (he : (ec T).inter allChoice = T) [Nonempty X] (c : ChoiceFunction X)
    (hc : T.mem (choiceStr c)) : c.WeakAxiom := by
  rintro x y ⟨E, hE, hxE, hyE, hxc⟩ ⟨F, hF, hyF, hxF, hyc, hxn⟩
  have hEF : F ≠ E := by
    rintro rfl
    exact hxn hxc
  let c' := addAt c E
  let S : Set (Option X) := {a | a = some x ∨ a = some y ∨ a = none}
  let 𝓑 : Set (Set (Option X)) := {D | D = extendBudget E E ∨ D = extendBudget E F}
  have h𝓑 : 𝓑 ⊆ c'.budgets := by
    rintro _ (rfl | rfl)
    · exact ⟨E, hE, rfl⟩
    · exact ⟨F, hF, rfl⟩
  have hne : ∀ B ∈ 𝓑, ∃ a ∈ S, a ∈ c'.choice B := by
    rintro _ (rfl | rfl)
    · exact ⟨some x, Or.inl rfl, (addAt_choice c E hE _).2 ⟨x, hxc, rfl⟩⟩
    · exact ⟨some y, Or.inr (Or.inl rfl), (addAt_choice c E hF _).2 ⟨y, hyc, rfl⟩⟩
  have hnE : (none : Option X) ∈ extendBudget E E := none_mem_extendBudget.2 rfl
  have hnF : (none : Option X) ∉ extendBudget E F := fun h => hEF (none_mem_extendBudget.1 h)
  have hnS : (none : Option X) ∈ S := Or.inr (Or.inr rfl)
  have hinj : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, (∀ a ∈ S, a ∈ B ↔ a ∈ B') → B = B' := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h
    · rfl
    · exact absurd ((h none hnS).1 hnE) hnF
    · exact absurd ((h none hnS).2 hnE) hnF
    · rfl
  have : Nonempty S := ⟨⟨none, hnS⟩⟩
  have hmem : T.mem (choiceStr (subChoice c' S 𝓑 h𝓑 hne)) := by
    rw [← he]
    exact ⟨mem_ec_of_embeds (subChoice_embeds c' h𝓑 hne hinj).1 (hr X c hc E hE),
      choiceStr_mem_all _⟩
  have hE𝓑 : extendBudget E E ∈ 𝓑 := Or.inl rfl
  have hF𝓑 : extendBudget E F ∈ 𝓑 := Or.inr rfl
  have h1 := ha _ _ hmem {a : S | a.1 ∈ extendBudget E F} ⟨_, hF𝓑, rfl⟩
    {a : S | a.1 ∈ extendBudget E E} ⟨_, hE𝓑, rfl⟩ ?_
      (show (⟨some x, Or.inl rfl⟩ : S) ∈ _ from
        ⟨(subChoice_choice c' h𝓑 hne hinj hE𝓑 _).2 ((addAt_choice c E hE _).2 ⟨x, hxc, rfl⟩),
          some_mem_extendBudget.2 hxF⟩)
  · obtain ⟨x', hx', h2⟩ :=
      (addAt_choice c E hF _).1 ((subChoice_choice c' h𝓑 hne hinj hF𝓑 _).1 h1)
    cases h2
    exact hxn hx'
  · rintro ⟨a, rfl | rfl | rfl⟩ h
    · exact some_mem_extendBudget.2 hxE
    · exact some_mem_extendBudget.2 hyE
    · exact hnE

/-- The theory of the choice functions that satisfy the weak axiom of revealed preference. -/
def warpTheory : Theory.{u} choiceLang := choiceTheory fun _ c => c.WeakAxiom

theorem warpTheory_facts : warpTheory.{u} = (theoryOf {warpAxiom}).inter allChoice ∧
    (∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      warpTheory.mem (choiceStr c) ↔ c.WeakAxiom) ∧
      (ec warpTheory.{u}).inter allChoice = warpTheory :=
  choiceTheory_of_axioms (P := fun X (c : ChoiceFunction X) => c.WeakAxiom)
    fun _ _ c => claim_13_3_warp_uncaf c

theorem warpTheory_rich : Rich warpTheory.{u} := by
  intro X _ c hc E hE
  rw [warpTheory_facts.2.1] at hc ⊢
  rintro a b ⟨_, ⟨B, hB, rfl⟩, h1, h2, h3⟩ ⟨_, ⟨B', hB', rfl⟩, h4, h5, h6, h7⟩
  obtain ⟨x, hx, rfl⟩ := (addAt_choice c E hB _).1 h3
  obtain ⟨y, hy, rfl⟩ := (addAt_choice c E hB' _).1 h6
  exact hc x y ⟨B, hB, some_mem_extendBudget.1 h1, some_mem_extendBudget.1 h2, hx⟩
    ⟨B', hB', some_mem_extendBudget.1 h4, some_mem_extendBudget.1 h5, hy,
      fun h => h7 ((addAt_choice c E hB' _).2 ⟨x, h, rfl⟩)⟩

/-- **Theorem 13.5** (Chambers-Echenique, p. 195), second part, with the corrected definition of
rich: the class of choice functions satisfying the weak axiom is the greatest theory that is
rich, satisfies condition alpha and makes no non-falsifiable claims relative to choice theory. -/
theorem theorem_13_5_greatest :
    (Rich warpTheory.{u} ∧ SatisfiesAlpha warpTheory.{u} ∧
      (ec warpTheory.{u}).inter allChoice = warpTheory) ∧
      ∀ T : Theory.{u} choiceLang, Rich T → SatisfiesAlpha T → (ec T).inter allChoice = T →
        T.Sub warpTheory := by
  refine ⟨⟨warpTheory_rich, fun X _ c hc => ?_, warpTheory_facts.2.2⟩, fun T hr ha he M hM => ?_⟩
  · exact (theorem_2_10_necessity ((warpTheory_facts.2.1 X c).1 hc)).1
  · have hM' := hM
    rw [← he] at hM'
    obtain ⟨-, X, hX, c, -, hi⟩ := hM'
    exact ⟨X, hX, c, theorem_13_5 hr ha he c (T.iso_closed _ _ hi.symm hM), hi⟩

/-! ### The printed definition of rich -/

/-- A violation of the weak axiom at the budgets `B'` and `B` in which `B'` has an element
outside `B`; the axiom rules this out. -/
noncomputable def nestedAxiom : UncafAxiom choiceLang :=
  mkAxiom (V := Fin 5) ((revealedAtoms false 0 1 2 ++ revealedAtoms true 1 0 3) ++
    [binAtom 0 4 2, binAtom 1 4 3]) (by simp)

/-- The property expressed by `nestedAxiom`: the weak axiom may fail only at nested budgets. -/
def NestedWeakAxiom (c : ChoiceFunction X) : Prop :=
  ∀ B' ∈ c.budgets, ∀ B ∈ c.budgets, ∀ x ∈ B, ∀ y ∈ B', x ∈ c.choice B' → y ∈ c.choice B →
    x ∉ c.choice B → B' ⊆ B

theorem nestedAxiom_iff [Nonempty X] (c : ChoiceFunction X) :
    (theoryOf {nestedAxiom}).mem (choiceStr c) ↔ NestedWeakAxiom c := by
  change (∀ φ ∈ ({nestedAxiom} : Set (UncafAxiom choiceLang)), φ.TrueIn (choiceStr c)) ↔ _
  rw [Set.forall_mem_singleton]
  unfold nestedAxiom
  rw [mkAxiom_trueIn]
  simp only [List.mem_append, or_imp, forall_and, revealedAtoms_holds, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, binAtom_holds]
  constructor
  · intro h B' hB' B hB x hx y hy hxc hyc hxn s hs
    by_contra hsB
    exact h ![.inl x, .inl y, .inr ⟨B', hB'⟩, .inr ⟨B, hB⟩, .inl s]
      ⟨⟨⟨c.choice_subset B' hB' hxc, hy, hxc, by simp⟩,
        c.choice_subset B hB hyc, hx, hyc, fun _ => hxn⟩, hs, hsB⟩
  · rintro h v ⟨⟨⟨h1, h2, h3, -⟩, h4, h5, h6, h7⟩, h8, h9⟩
    have h7' := h7 trivial
    obtain ⟨x, B', hx, hB', hxB'⟩ := choiceStr_member (x := v 0) (E := v 2) h1
    obtain ⟨y, B, hy, hB, hyB⟩ := choiceStr_member (x := v 1) (E := v 3) h4
    obtain ⟨s, B'', hs, hB'', hsB⟩ := choiceStr_member (x := v 4) (E := v 2) h8
    rw [hx, hB'] at h3
    rw [hy, hB'] at h2
    rw [hx, hB] at h5 h7'
    rw [hy, hB] at h6
    rw [hs, hB] at h9
    rw [hB'] at hB''
    cases hB''
    exact h9 (h _ B'.2 _ B.2 x h5 y h2 h3 h6 h7' hsB)

/-- The theory of the choice functions with `NestedWeakAxiom`. -/
def nestedTheory : Theory.{u} choiceLang := choiceTheory fun _ c => NestedWeakAxiom c

theorem nestedTheory_facts : nestedTheory.{u} = (theoryOf {nestedAxiom}).inter allChoice ∧
    (∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      nestedTheory.mem (choiceStr c) ↔ NestedWeakAxiom c) ∧
      (ec nestedTheory.{u}).inter allChoice = nestedTheory :=
  choiceTheory_of_axioms (P := fun X (c : ChoiceFunction X) => NestedWeakAxiom c)
    fun _ _ c => nestedAxiom_iff c

/-- A new alternative that belongs to no budget. -/
def addIsolated (c : ChoiceFunction X) : ChoiceFunction (Option X) where
  budgets := {D | ∃ B ∈ c.budgets, D = some '' B}
  choice D := some '' c.choice (some ⁻¹' D)
  budget_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    exact (c.budget_nonempty B hB).image _
  choice_nonempty := by
    rintro _ ⟨B, hB, rfl⟩
    rw [Set.preimage_image_eq _ (Option.some_injective X)]
    exact (c.choice_nonempty B hB).image _
  choice_subset := by
    rintro _ ⟨B, hB, rfl⟩
    rw [Set.preimage_image_eq _ (Option.some_injective X)]
    exact Set.image_mono (c.choice_subset B hB)

theorem nestedTheory_printedRich : PrintedRich nestedTheory.{u} := by
  intro X _ c hc
  have hpre : ∀ B : Set X, some ⁻¹' (some '' B) = B :=
    fun B => Set.preimage_image_eq _ (Option.some_injective X)
  refine ⟨addIsolated c, ?_, ?_, fun _ _ => rfl⟩
  · rw [nestedTheory_facts.2.1] at hc ⊢
    rintro _ ⟨B', hB', rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h1 h2 h3
    change some x ∈ some '' c.choice (some ⁻¹' (some '' B')) at h1
    change some y ∈ some '' c.choice (some ⁻¹' (some '' B)) at h2
    change some x ∉ some '' c.choice (some ⁻¹' (some '' B)) at h3
    rw [hpre, (Option.some_injective X).mem_set_image] at h1 h2 h3
    exact Set.image_mono (hc B' hB' B hB x hx y hy h1 h2 h3)
  · ext B
    constructor
    · exact fun hB => ⟨_, ⟨B, hB, rfl⟩, (hpre B).symm⟩
    · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
      rwa [hpre]

theorem nestedTheory_alpha : SatisfiesAlpha nestedTheory.{u} := by
  intro X _ c hc B hB B' hB' hBB x ⟨hx, hxB⟩
  rw [nestedTheory_facts.2.1] at hc
  by_contra hn
  obtain ⟨y, hy⟩ := c.choice_nonempty B hB
  have h := hc B' hB' B hB x hxB y (hBB (c.choice_subset B hB hy)) hx hy hn
  rw [Set.Subset.antisymm h hBB] at hx
  exact hn hx

/-- The choice function of a relation on a family of budgets that have best elements. -/
def bestChoice (R : X → X → Prop) (𝓑 : Set (Set X))
    (h : ∀ B ∈ 𝓑, ∃ x ∈ B, ∀ y ∈ B, R x y) : ChoiceFunction X where
  budgets := 𝓑
  choice B := {x | x ∈ B ∧ ∀ y ∈ B, R x y}
  budget_nonempty B hB := (h B hB).imp fun _ hx => hx.1
  choice_nonempty B hB := (h B hB).imp fun _ hx => hx
  choice_subset _ _ _ hx := hx.1

theorem bestChoice_rationalizes (R : X → X → Prop) (𝓑 : Set (Set X))
    (h : ∀ B ∈ 𝓑, ∃ x ∈ B, ∀ y ∈ B, R x y) :
    (bestChoice R 𝓑 h).StronglyRationalizes R := fun _ _ => rfl

/-- The choice function with alternatives `x = 0`, `y = 1`, `w = 2`, budgets `{x, y}` and
`{x, y, w}`, and choices `{x, y}` and `{y}`. -/
def nestedChoice : ChoiceFunction (Fin 3) where
  budgets := {B | B = {0, 1} ∨ B = Set.univ}
  choice B := {a | a = 1 ∨ (a = 0 ∧ 2 ∉ B)}
  budget_nonempty := by
    rintro _ (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨0, trivial⟩
  choice_nonempty _ _ := ⟨1, Or.inl rfl⟩
  choice_subset := by
    rintro _ (rfl | rfl)
    · rintro a (rfl | ⟨rfl, -⟩) <;> simp
    · exact fun _ _ => trivial

theorem nestedChoice_facts : nestedTheory.mem (choiceStr nestedChoice) ∧
    ¬ nestedChoice.WeakAxiom := by
  constructor
  · rw [nestedTheory_facts.2.1]
    rintro _ (rfl | rfl) _ (rfl | rfl) x hx y hy h1 h2 h3
    · exact subset_rfl
    · exact Set.subset_univ _
    · exact absurd (h1.elim Or.inl fun h => absurd trivial h.2) h3
    · exact subset_rfl
  · intro h
    refine h 0 1 ⟨{0, 1}, Or.inl rfl, by simp, by simp, Or.inr ⟨rfl, by simp⟩⟩
      ⟨Set.univ, Or.inr rfl, trivial, trivial, Or.inl rfl, ?_⟩
    rintro (h | h)
    · exact absurd h (by decide)
    · exact h.2 trivial

/-- **Theorem 13.5 is false with the printed definition of rich** (p. 195): `nestedTheory` is
rich as printed, satisfies condition alpha and makes no non-falsifiable claims, but one of its
members violates the weak axiom. It also strictly contains the theory of the weak axiom, which
therefore is not maximal. -/
theorem theorem_13_5_printed_false : ∃ T : Theory.{0} choiceLang,
    PrintedRich T ∧ SatisfiesAlpha T ∧ (ec T).inter allChoice = T ∧
      (∃ c : ChoiceFunction (Fin 3), T.mem (choiceStr c) ∧ ¬ c.WeakAxiom) ∧
        warpTheory.Sub T ∧ ¬ T.Sub warpTheory := by
  refine ⟨nestedTheory, nestedTheory_printedRich, nestedTheory_alpha, nestedTheory_facts.2.2,
    ⟨nestedChoice, nestedChoice_facts⟩, ?_, fun h => ?_⟩
  · rintro M ⟨X, hX, c, hc, hi⟩
    refine ⟨X, hX, c, fun B' hB' B hB x hx y hy h1 h2 h3 => ?_, hi⟩
    exact absurd ⟨B, hB, c.choice_subset B hB h2, hx, h2, h3⟩
      (hc x y ⟨B', hB', c.choice_subset B' hB' h1, hy, h1⟩)
  · exact nestedChoice_facts.2 ((warpTheory_facts.2.1 _ _).1 (h _ nestedChoice_facts.1))

/-! ### Choice theories given by a class of relations -/

/-- `T_R` (p. 196), for a class `𝓡` of binary relations: the choice functions strongly
rationalized by a member of the class. -/
def relTheory (𝓡 : ∀ X : Type u, (X → X → Prop) → Prop) : Theory.{u} choiceLang :=
  choiceTheory fun X c => ∃ R, 𝓡 X R ∧ c.StronglyRationalizes R

/-- `T_R` in the language with set containment. -/
def relTheorySub (𝓡 : ∀ X : Type u, (X → X → Prop) → Prop) : Theory.{u} choiceLangSub :=
  choiceTheorySub fun X c => ∃ R, 𝓡 X R ∧ c.StronglyRationalizes R

/-- A relation on `X` extended to a new alternative that is worse than all others. -/
def addWorst (R : X → X → Prop) : Option X → Option X → Prop
  | some x, some y => R x y
  | some _, none => True
  | none, none => True
  | none, some _ => False

theorem addWorst_rationalizes {R : X → X → Prop} {c : ChoiceFunction X}
    (h : c.StronglyRationalizes R) (E : Set X) :
    (addAt c E).StronglyRationalizes (addWorst R) := by
  rintro _ ⟨B, hB, rfl⟩
  ext a
  rw [addAt_choice c E hB, h B hB]
  constructor
  · rintro ⟨x, ⟨hx, hxR⟩, rfl⟩
    refine ⟨some_mem_extendBudget.2 hx, fun b hb => ?_⟩
    cases b with
    | none => exact trivial
    | some y => exact hxR y (some_mem_extendBudget.1 hb)
  · rintro ⟨ha, haR⟩
    cases a with
    | none =>
      obtain ⟨y, hy⟩ := c.budget_nonempty B hB
      exact (haR _ (some_mem_extendBudget.2 hy)).elim
    | some x =>
      exact ⟨x, ⟨some_mem_extendBudget.1 ha, fun y hy => haR _ (some_mem_extendBudget.2 hy)⟩, rfl⟩

/-- Three alternatives `x = 0`, `y = 1`, `w = 2` of which `w` is better than `x`, and all other
pairs are indifferent. -/
def threeRel (a b : ULift.{u} (Fin 3)) : Prop := ¬ (a.down = 0 ∧ b.down = 2)

/-- The choice function of `threeRel` on `{x, y}` and `{x, y, w}`. -/
def threeChoice : ChoiceFunction (ULift.{u} (Fin 3)) :=
  bestChoice threeRel {B | B = {a | a.down ≠ 2} ∨ B = Set.univ} (by
    rintro B (rfl | rfl)
    · exact ⟨⟨1⟩, (by decide : (1 : Fin 3) ≠ 2), fun _ _ h => absurd h.1 (by decide)⟩
    · exact ⟨⟨1⟩, trivial, fun _ _ h => absurd h.1 (by decide)⟩)

theorem threeChoice_not_warp : ¬ threeChoice.{u}.WeakAxiom := by
  intro h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine h ⟨0⟩ ⟨1⟩ ⟨{a | a.down ≠ 2}, Or.inl rfl, h02, h12, h02, fun b hb h' => hb h'.2⟩
    ⟨Set.univ, Or.inr rfl, trivial, trivial, ⟨trivial, fun b _ h' => absurd h'.1 (by decide)⟩, ?_⟩
  exact fun h' => h'.2 ⟨2⟩ trivial ⟨rfl, rfl⟩

/-- The argument of Corollary 13.6: a class of relations that is closed under renaming the
alternatives and under adding a worst alternative, and that contains `threeRel`, gives a theory
of choice with non-falsifiable claims. -/
theorem relTheory_ne {𝓡 : ∀ X : Type u, (X → X → Prop) → Prop}
    (hiso : ∀ (X Y : Type u) (e : X ≃ Y) R, 𝓡 Y R → 𝓡 X fun a b => R (e a) (e b))
    (hworst : ∀ (X : Type u) R, 𝓡 X R → 𝓡 (Option X) (addWorst R)) (hthree : 𝓡 _ threeRel) :
    (ec (relTheory 𝓡)).inter allChoice ≠ relTheory 𝓡 := by
  have hmem : ∀ (X : Type u) [Nonempty X] (c : ChoiceFunction X),
      (relTheory 𝓡).mem (choiceStr c) ↔ ∃ R, 𝓡 X R ∧ c.StronglyRationalizes R := by
    intro X _ c
    constructor
    · rintro ⟨Y, hY, c', ⟨R, hR, hc'⟩, hi⟩
      obtain ⟨e, he⟩ := stronglyRationalizes_of_iso hi.symm
      exact ⟨_, hiso _ _ e R hR, he R hc'⟩
    · exact fun h => ⟨X, inferInstance, c, h, Isomorphic.refl _⟩
  intro he
  refine threeChoice_not_warp.{u} (theorem_13_5 (T := relTheory 𝓡) ?_ ?_ he _ ?_)
  · intro X _ c hc E _
    rw [hmem] at hc ⊢
    obtain ⟨R, hR, hcR⟩ := hc
    exact ⟨_, hworst X R hR, addWorst_rationalizes hcR E⟩
  · intro X _ c hc B hB B' hB' hBB x hx
    obtain ⟨R, -, hcR⟩ := (hmem X c).1 hc
    rw [hcR B' hB'] at hx
    rw [hcR B hB]
    exact ⟨hx.2, fun y hy => hx.1.2 y (hBB hy)⟩
  · exact (hmem _ _).2 ⟨_, hthree, bestChoice_rationalizes _ _ _⟩

/-- The class of all complete binary relations. -/
def completeClass (X : Type u) (R : X → X → Prop) : Prop := CompleteRel R

/-- The class of all complete and quasitransitive binary relations. -/
def quasiClass (X : Type u) (R : X → X → Prop) : Prop := CompleteRel R ∧ Quasitransitive R

/-- The class of the complete relations whose strict part is the intersection of the strict parts
of two linear orders: 2-Pareto rationalizability. -/
def paretoClass (X : Type u) (R : X → X → Prop) : Prop :=
  CompleteRel R ∧ ∃ R₁ R₂ : X → X → Prop, IsStrictPreference R₁ ∧ IsStrictPreference R₂ ∧
    ∀ a b, StrictPart R a b ↔ StrictPart R₁ a b ∧ StrictPart R₂ a b

theorem addWorst_complete {R : X → X → Prop} (h : CompleteRel R) : CompleteRel (addWorst R) := by
  rintro (_ | a) (_ | b)
  · exact Or.inl trivial
  · exact Or.inr trivial
  · exact Or.inl trivial
  · exact h a b

theorem addWorst_strict_iff {R : X → X → Prop} (a b : Option X) :
    StrictPart (addWorst R) a b ↔ ∃ x, a = some x ∧ ∀ y, b = some y → StrictPart R x y := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [StrictPart, addWorst]

theorem addWorst_strictPreference {R : X → X → Prop} (h : IsStrictPreference R) :
    IsStrictPreference (addWorst R) := by
  refine ⟨addWorst_complete h.complete, ?_, ?_⟩
  · rintro (_ | a) (_ | b) (_ | c) h1 h2
    all_goals first | exact trivial | exact h1.elim | exact h2.elim | exact h.trans _ _ _ h1 h2
  · rintro (_ | a) (_ | b) hne h1 h2
    · exact hne rfl
    · exact h1
    · exact h2
    · exact h.antisymm a b (fun h' => hne (congrArg some h')) h1 h2

/-- Two linear orders on three alternatives with `threeRel` as their Pareto relation: the
rankings `y, w, x` and `w, x, y`. -/
theorem threeRel_pareto : paretoClass _ threeRel.{u} := by
  let f₁ : ULift.{u} (Fin 3) → Fin 3 := fun a => ![2, 0, 1] a.down
  let f₂ : ULift.{u} (Fin 3) → Fin 3 := fun a => ![1, 2, 0] a.down
  have hlin : ∀ f : ULift.{u} (Fin 3) → Fin 3, Function.Injective f →
      IsStrictPreference fun a b => f a ≤ f b := fun f hf =>
    ⟨fun a b => le_total _ _, fun a b c => le_trans, fun a b hne h1 h2 =>
      hne (hf (le_antisymm h1 h2))⟩
  have h1 : Function.Injective f₁ := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg ULift.up ((by decide : Function.Injective ![(2 : Fin 3), 0, 1]) h)
  have h2 : Function.Injective f₂ := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg ULift.up ((by decide : Function.Injective ![(1 : Fin 3), 2, 0]) h)
  refine ⟨?_, _, _, hlin f₁ h1, hlin f₂ h2, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩
    change ¬ (a = 0 ∧ b = 2) ∨ ¬ (b = 0 ∧ a = 2)
    revert a b
    decide
  · rintro ⟨a⟩ ⟨b⟩
    change (¬ (a = 0 ∧ b = 2) ∧ ¬ ¬ (b = 0 ∧ a = 2)) ↔
      ((![(2 : Fin 3), 0, 1] a ≤ ![(2 : Fin 3), 0, 1] b ∧
        ¬ ![(2 : Fin 3), 0, 1] b ≤ ![(2 : Fin 3), 0, 1] a) ∧
      (![(1 : Fin 3), 2, 0] a ≤ ![(1 : Fin 3), 2, 0] b ∧
        ¬ ![(1 : Fin 3), 2, 0] b ≤ ![(1 : Fin 3), 2, 0] a))
    revert a b
    decide

/-- Relations of the third class are quasitransitive. -/
theorem quasiClass_of_pareto {R : X → X → Prop} (h : paretoClass X R) : quasiClass X R := by
  obtain ⟨hc, R₁, R₂, h1, h2, hs⟩ := h
  refine ⟨hc, fun a b c hab hbc => ?_⟩
  rw [hs] at hab hbc ⊢
  exact ⟨h1.trans.quasitransitive _ _ _ hab.1 hbc.1, h2.trans.quasitransitive _ _ _ hab.2 hbc.2⟩

/-- **Corollary 13.6** (Chambers-Echenique, p. 196), first class: complete relations. -/
theorem corollary_13_6_complete :
    (ec (relTheory completeClass.{u})).inter allChoice ≠ relTheory completeClass :=
  relTheory_ne (fun _ _ _ _ h _ _ => h _ _) (fun _ _ h => addWorst_complete h) threeRel_pareto.1

/-- **Corollary 13.6** (Chambers-Echenique, p. 196), second class: complete and quasitransitive
relations. -/
theorem corollary_13_6_quasitransitive :
    (ec (relTheory quasiClass.{u})).inter allChoice ≠ relTheory quasiClass := by
  refine relTheory_ne (fun _ _ _ _ h => ⟨fun a b => h.1 _ _, fun a b c => h.2 _ _ _⟩)
    (fun _ R h => ⟨addWorst_complete h.1, fun a b c hab hbc => ?_⟩)
    (quasiClass_of_pareto threeRel_pareto)
  rw [addWorst_strict_iff] at hab hbc ⊢
  obtain ⟨x, rfl, hx⟩ := hab
  obtain ⟨y, rfl, hy⟩ := hbc
  exact ⟨x, rfl, fun z hz => h.2 _ _ _ (hx y rfl) (hy z hz)⟩

/-- **Corollary 13.6** (Chambers-Echenique, p. 196), third class: 2-Pareto rationalizability. -/
theorem corollary_13_6_pareto :
    (ec (relTheory paretoClass.{u})).inter allChoice ≠ relTheory paretoClass := by
  refine relTheory_ne ?_ ?_ threeRel_pareto
  · rintro X Y e R ⟨hc, R₁, R₂, h1, h2, hs⟩
    have hlin : ∀ Q : Y → Y → Prop, IsStrictPreference Q →
        IsStrictPreference fun a b => Q (e a) (e b) := fun Q hQ =>
      ⟨fun _ _ => hQ.complete _ _, fun _ _ _ => hQ.trans _ _ _,
        fun a b hne => hQ.antisymm _ _ fun h => hne (e.injective h)⟩
    exact ⟨fun _ _ => hc _ _, _, _, hlin _ h1, hlin _ h2, fun a b => hs _ _⟩
  · rintro X R ⟨hc, R₁, R₂, h1, h2, hs⟩
    refine ⟨addWorst_complete hc, _, _, addWorst_strictPreference h1,
      addWorst_strictPreference h2, fun a b => ?_⟩
    rw [addWorst_strict_iff, addWorst_strict_iff, addWorst_strict_iff]
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨⟨x, rfl, fun y hy => ((hs _ _).1 (hx y hy)).1⟩,
        x, rfl, fun y hy => ((hs _ _).1 (hx y hy)).2⟩
    · rintro ⟨⟨x, rfl, hx⟩, x', hx', hx2⟩
      cases hx'
      exact ⟨x, rfl, fun y hy => (hs _ _).2 ⟨hx y hy, hx2 y hy⟩⟩

/-! ### Proposition 13.7 -/

/-- The relation `≽*` on `ℤ₊ ∪ {ω}` (p. 196): the usual order on the integers, and `ω = none` is
indifferent to everything. -/
def starRel : Option ℕ → Option ℕ → Prop
  | some n, some m => m ≤ n
  | _, _ => True

theorem starRel_complete : CompleteRel starRel := by
  rintro (_ | n) (_ | m)
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact le_total m n

/-- The choice function `(X, Σ, c)` of the proof of Proposition 13.7: all sets of two elements,
and the whole set. -/
def starChoice : ChoiceFunction (Option ℕ) :=
  bestChoice starRel {B | (∃ a b, a ≠ b ∧ B = {a, b}) ∨ B = Set.univ} (by
    rintro B (⟨a, b, -, rfl⟩ | rfl)
    · have hr : ∀ a, starRel a a := fun a => (starRel_complete a a).elim id id
      rcases starRel_complete a b with h | h
      · refine ⟨a, by simp, ?_⟩
        rintro y (rfl | rfl)
        · exact hr _
        · exact h
      · refine ⟨b, by simp, ?_⟩
        rintro y (rfl | rfl)
        · exact h
        · exact hr _
    · exact ⟨none, trivial, fun y _ => trivial⟩)

/-- The values of the choice function in the proof (p. 196): `c(X) = {ω}`,
`c({i, ω}) = {i, ω}`, and `c({i, j}) = {j}` for `j > i`. -/
theorem claim_13_3_star_choice : starChoice.choice Set.univ = {none} ∧
    (∀ i : ℕ, starChoice.choice {some i, none} = {some i, none}) ∧
      ∀ i j : ℕ, i < j → starChoice.choice {some i, some j} = {some j} := by
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · ext a
    constructor
    · rintro ⟨-, h⟩
      cases a with
      | none => rfl
      | some n =>
        have : n + 1 ≤ n := h (some (n + 1)) trivial
        lia
    · rintro rfl
      exact ⟨trivial, fun _ _ => trivial⟩
  · ext a
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rintro b hb
    rcases h with rfl | rfl <;> rcases hb with rfl | rfl
    · exact le_refl i
    all_goals exact trivial
  · ext a
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · have : j ≤ i := h (some j) (by simp)
        lia
      · rfl
    · rintro rfl
      refine ⟨by simp, ?_⟩
      rintro b (rfl | rfl)
      · exact hij.le
      · exact le_refl j

/-- The observed alternatives `1, 2, ω` in the proof of Proposition 13.7. -/
def starAlternatives : Set (Option ℕ) := {a | a = some 1 ∨ a = some 2 ∨ a = none}

/-- The observed budgets in the proof of Proposition 13.7. -/
def starBudgets : Set (Set (Option ℕ)) :=
  {B | B = {some 1, some 2} ∨ B = {some 2, none} ∨ B = Set.univ}

theorem starBudgets_sub : starBudgets ⊆ starChoice.budgets := by
  rintro _ (rfl | rfl | rfl)
  · exact Or.inl ⟨_, _, by simp, rfl⟩
  · exact Or.inl ⟨_, _, by simp, rfl⟩
  · exact Or.inr rfl

theorem starBudgets_choice :
    ∀ B ∈ starBudgets, ∃ a ∈ starAlternatives, a ∈ starChoice.choice B := by
  obtain ⟨h1, h2, h3⟩ := claim_13_3_star_choice
  rintro _ (rfl | rfl | rfl)
  · exact ⟨some 2, Or.inr (Or.inl rfl), by rw [h3 1 2 (by lia)]; rfl⟩
  · exact ⟨none, Or.inr (Or.inr rfl), by rw [h2 2]; simp⟩
  · exact ⟨none, Or.inr (Or.inr rfl), by rw [h1]; rfl⟩

/-- The choice function `(X', Σ', c')` of the proof of Proposition 13.7. -/
def starSeen : ChoiceFunction starAlternatives :=
  subChoice starChoice starAlternatives starBudgets starBudgets_sub starBudgets_choice

theorem starBudgets_mono : ∀ B ∈ starBudgets, ∀ B' ∈ starBudgets,
    (∀ a ∈ starAlternatives, a ∈ B → a ∈ B') → B ⊆ B' := by
  have hsmall : ∀ B : Set (Option ℕ), B ⊆ starAlternatives → ∀ B' : Set (Option ℕ),
      (∀ a ∈ starAlternatives, a ∈ B → a ∈ B') → B ⊆ B' := fun B hB B' h a ha => h a (hB ha) ha
  rintro _ (rfl | rfl | rfl) B' hB' h
  · refine hsmall _ ?_ B' h
    rintro a (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · refine hsmall _ ?_ B' h
    rintro a (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rcases hB' with rfl | rfl | rfl
    · have := h none (Or.inr (Or.inr rfl)) trivial
      simp at this
    · have := h (some 1) (Or.inl rfl) trivial
      simp at this
    · exact subset_rfl

theorem starBudgets_inj : ∀ B ∈ starBudgets, ∀ B' ∈ starBudgets,
    (∀ a ∈ starAlternatives, a ∈ B ↔ a ∈ B') → B = B' := fun B hB B' hB' h =>
  Set.Subset.antisymm (starBudgets_mono B hB B' hB' fun a ha => (h a ha).1)
    (starBudgets_mono B' hB' B hB fun a ha => (h a ha).2)

/-- No binary relation strongly rationalizes `c'` (p. 196): it would rank `2` above `1` and
above `ω`. -/
theorem starSeen_not_rationalizable : ¬ starSeen.StronglyRationalizable := by
  rintro ⟨R, hR⟩
  obtain ⟨h1, h2, h3⟩ := claim_13_3_star_choice
  have hch := fun B (hB : B ∈ starBudgets) a =>
    subChoice_choice starChoice starBudgets_sub starBudgets_choice starBudgets_inj hB a
  have m1 : ({some 1, some 2} : Set (Option ℕ)) ∈ starBudgets := Or.inl rfl
  have m2 : ({some 2, none} : Set (Option ℕ)) ∈ starBudgets := Or.inr (Or.inl rfl)
  have m3 : (Set.univ : Set (Option ℕ)) ∈ starBudgets := Or.inr (Or.inr rfl)
  let two : starAlternatives := ⟨some 2, Or.inr (Or.inl rfl)⟩
  have c1 : two ∈ starSeen.choice {a | a.1 ∈ ({some 1, some 2} : Set (Option ℕ))} :=
    (hch _ m1 two).2 (by rw [h3 1 2 (by lia)]; rfl)
  have c2 : two ∈ starSeen.choice {a | a.1 ∈ ({some 2, none} : Set (Option ℕ))} :=
    (hch _ m2 two).2 (by rw [h2 2]; exact Or.inl rfl)
  rw [hR _ ⟨_, m1, rfl⟩] at c1
  rw [hR _ ⟨_, m2, rfl⟩] at c2
  have c3 : two ∈ starSeen.choice {a | a.1 ∈ (Set.univ : Set (Option ℕ))} := by
    rw [hR _ ⟨_, m3, rfl⟩]
    refine ⟨trivial, ?_⟩
    rintro ⟨a, rfl | rfl | rfl⟩ -
    · exact c1.2 _ (Or.inl rfl)
    · exact c1.2 _ (Or.inr rfl)
    · exact c2.2 _ (Or.inr rfl)
  have := (hch _ m3 two).1 c3
  rw [h1] at this
  cases this

/-- **Proposition 13.7** (Chambers-Echenique, p. 196), with `T_R` on the right-hand side: if
`≽*` belongs to the class `𝓡`, then `T_R` makes non-falsifiable claims even in the language that
can express set containment. -/
theorem proposition_13_7 {𝓡 : ∀ X : Type, (X → X → Prop) → Prop} (h : 𝓡 _ starRel) :
    (ec (relTheorySub 𝓡)).inter allChoiceSub ≠ relTheorySub 𝓡 := by
  intro he
  have : Nonempty starAlternatives := ⟨⟨none, Or.inr (Or.inr rfl)⟩⟩
  have hmem : (relTheorySub 𝓡).mem (choiceStrSub starSeen) := by
    rw [← he]
    refine ⟨mem_ec_of_embeds ((subChoice_embeds starChoice starBudgets_sub starBudgets_choice
      starBudgets_inj).2 starBudgets_mono) ?_, choiceStrSub_mem_all _⟩
    exact ⟨_, inferInstance, starChoice, ⟨_, h, bestChoice_rationalizes _ _ _⟩, Isomorphic.refl _⟩
  obtain ⟨Y, hY, c', ⟨R, -, hc'⟩, hi⟩ := hmem
  obtain ⟨e, he'⟩ := stronglyRationalizes_of_iso (choice_iso_of_sub hi).symm
  exact starSeen_not_rationalizable ⟨_, he' R hc'⟩

/-- Proposition 13.7 as printed (p. 196), with `ec(T_R)` on the right-hand side, is true for a
reason unrelated to the theory: the empirical content contains structures, such as a budget with
no recorded choice, that are not choice functions. -/
theorem proposition_13_7_as_printed {𝓡 : ∀ X : Type, (X → X → Prop) → Prop} (h : 𝓡 _ starRel) :
    (ec (relTheorySub 𝓡)).inter allChoiceSub ≠ ec (relTheorySub 𝓡) := by
  intro he
  let M : RelStructure.{0} choiceLangSub := binStr Bool fun R a b => R = 0 ∧ a = true ∧ b = false
  have hM : (ec (relTheorySub 𝓡)).mem M := by
    refine mem_ec_of_embeds (N := choiceStrSub starChoice) (bin_embeds_iff.2
      ⟨fun b : Bool => if b = true then .inl none else .inr ⟨Set.univ, Or.inr rfl⟩, ?_, ?_⟩)
      ⟨_, inferInstance, starChoice, ⟨_, h, bestChoice_rationalizes _ _ _⟩, Isomorphic.refl _⟩
    · rintro (_ | _) (_ | _) hab
      · rfl
      · simp at hab
      · simp at hab
      · rfl
    · rintro R a b ⟨rfl, rfl, rfl⟩
      exact Set.mem_univ (none : Option ℕ)
  rw [← he] at hM
  obtain ⟨-, X, hX, c, -, hi⟩ := hM
  obtain ⟨η, hη⟩ : ∃ η : X ⊕ c.budgets ≃ Bool, ∀ R a b,
      choiceRelSub c R a b ↔ (R = 0 ∧ η a = true ∧ η b = false) := bin_isomorphic_iff.1 hi
  have h1 : choiceRelSub c 0 (η.symm true) (η.symm false) := (hη 0 _ _).2 (by simp)
  have h2 : ∃ B : Set X, B ∈ c.budgets := by
    rcases h3 : η.symm true with a | a <;> rcases h4 : η.symm false with B | B <;>
      rw [h3, h4] at h1
    · exact h1.elim
    · exact ⟨B.1, B.2⟩
    · exact h1.elim
    · exact ⟨B.1, B.2⟩
  obtain ⟨B, hB⟩ := h2
  obtain ⟨a, ha⟩ := c.choice_nonempty B hB
  have := (hη 2 (.inl a) (.inr ⟨B, hB⟩)).1 ha
  exact absurd this.1 (by decide)

/-- The order on `ℤ₊ ∪ {ω}` with `ω` above all integers. -/
def starTop : Option ℕ → Option ℕ → Prop
  | some n, some m => m ≤ n
  | none, _ => True
  | some _, none => False

/-- `≽*` belongs to the three classes of Corollary 13.6: it is the Pareto relation of the usual
order of the integers with `ω` at the bottom and with `ω` at the top. -/
theorem claim_13_3_star_classes :
    completeClass _ starRel ∧ quasiClass _ starRel ∧ paretoClass _ starRel := by
  have h : paretoClass _ starRel := by
    refine ⟨starRel_complete, addWorst (fun n m : ℕ => m ≤ n), starTop, ?_, ?_, ?_⟩
    · exact addWorst_strictPreference ⟨fun a b => le_total b a, fun a b c h1 h2 => h2.trans h1,
        fun a b hne h1 h2 => hne (le_antisymm h2 h1)⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro (_ | a) (_ | b)
        · exact Or.inl trivial
        · exact Or.inl trivial
        · exact Or.inr trivial
        · exact le_total b a
      · rintro (_ | a) (_ | b) (_ | c) h1 h2
        all_goals first
          | exact trivial
          | exact h1.elim
          | exact h2.elim
          | exact le_trans (α := ℕ) h2 h1
      · rintro (_ | a) (_ | b) hne h1 h2
        · exact hne rfl
        · exact h2
        · exact h1
        · exact hne (congrArg some (le_antisymm (α := ℕ) h2 h1))
    · rintro (_ | a) (_ | b) <;> simp [StrictPart, starRel, starTop, addWorst]
  exact ⟨h.1, quasiClass_of_pareto h, h⟩

/-- None of the theories of Corollary 13.6 is equivalent to its empirical content, even when set
containment can be expressed (p. 196). -/
theorem claim_13_3_containment_not_enough :
    (ec (relTheorySub.{0} completeClass)).inter allChoiceSub ≠ relTheorySub completeClass ∧
      (ec (relTheorySub.{0} quasiClass)).inter allChoiceSub ≠ relTheorySub quasiClass ∧
        (ec (relTheorySub.{0} paretoClass)).inter allChoiceSub ≠ relTheorySub paretoClass :=
  ⟨proposition_13_7 claim_13_3_star_classes.1, proposition_13_7 claim_13_3_star_classes.2.1,
    proposition_13_7 claim_13_3_star_classes.2.2⟩

end CE.EmpiricalContent
