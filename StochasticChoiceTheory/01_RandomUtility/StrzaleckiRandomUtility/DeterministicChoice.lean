/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import Mathlib.Analysis.Real.Cardinality
import StrzaleckiRandomUtility.StochasticChoice

/-!
# Deterministic choice

Strzalecki, *Stochastic Choice Theory*, Section 1.2 (pp. 4-6): choice functions, Sen's condition
alpha (Axiom 1.1), Proposition 1.2 and its version for a domain that contains only pairs and
triples, choice correspondences, utility functions, and Proposition 1.3.

Departure: the text says that a comparison of utility differences can always be reversed by another
utility function for the same preference. This is false if one of the two intervals contains the
other; `claim_1_2_intensity` has the exact condition.
-/

namespace Strzalecki.RandomUtility

variable {X : Type*}

/-! ### Choice functions and Proposition 1.2 -/

/-- A single-valued **choice function** (Strzalecki, p. 4): it selects an element from every
menu. -/
structure ChoiceFunction (X : Type*) where
  /-- the chosen alternative `χ(A)` -/
  choice : Menu X → X
  mem : ∀ A : Menu X, choice A ∈ A.1

/-- **Axiom 1.1, Sen's α** (Strzalecki, p. 5): if `x ∈ A ⊆ B` and `x` is chosen from `B`, then `x`
is chosen from `A`. -/
def SenAlpha (χ : ChoiceFunction X) : Prop :=
  ∀ A B : Menu X, A.1 ⊆ B.1 → ∀ x ∈ A.1, x = χ.choice B → x = χ.choice A

/-- The relation `R` **represents** the choice function `χ` (Strzalecki, p. 4): `χ(A)` is the
highest ranked element of `A`, for every menu `A`. -/
def RepresentsChoice (R : X → X → Prop) (χ : ChoiceFunction X) : Prop :=
  ∀ A : Menu X, ∀ y ∈ A.1, R (χ.choice A) y

/-- **Proposition 1.2 for a smaller domain** (Strzalecki, p. 5): the domain `D` of the choice
function `c` may be any family of menus that contains all pairs and all triples. Sen's α holds on
`D` iff some strict preference represents `c` on `D`, and that preference is unique. -/
theorem claim_1_2_pairs_triples [DecidableEq X] {D : Set (Finset X)} {c : Finset X → X}
    (hc : ∀ A ∈ D, c A ∈ A) (h2 : ∀ x y, x ≠ y → {x, y} ∈ D)
    (h3 : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → {x, y, z} ∈ D) :
    ((∀ A ∈ D, ∀ B ∈ D, A ⊆ B → ∀ x ∈ A, x = c B → x = c A) ↔
      ∃ R : X → X → Prop, CE.Foundations.IsStrictPreference R ∧ ∀ A ∈ D, ∀ y ∈ A, R (c A) y) ∧
    ∀ R S : X → X → Prop, CE.Foundations.IsStrictPreference R →
      CE.Foundations.IsStrictPreference S → (∀ A ∈ D, ∀ y ∈ A, R (c A) y) →
        (∀ A ∈ D, ∀ y ∈ A, S (c A) y) → R = S := by
  constructor
  · constructor
    · intro hα
      let R : X → X → Prop := fun x y => x = y ∨ c {x, y} = x
      have hsub : ∀ {x y : X} {A : Finset X}, A ∈ D → x ∈ A → y ∈ A → x ≠ y → c A = x →
          c {x, y} = x := by
        intro x y A hA hx hy hxy h
        refine (hα {x, y} (h2 x y hxy) A hA ?_ x (by simp) h.symm).symm
        exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
      refine ⟨R, ⟨fun x y => ?_, fun x y z hxy hyz => ?_, fun x y hne hxy hyx => ?_⟩, ?_⟩
      · by_cases hxy : x = y
        · exact Or.inl (Or.inl hxy)
        · have h := hc {x, y} (h2 x y hxy)
          rw [Finset.mem_insert, Finset.mem_singleton] at h
          refine h.imp Or.inr fun h => Or.inr ?_
          rwa [Finset.pair_comm]
      · by_cases h1 : x = y
        · exact h1 ▸ hyz
        by_cases h4 : y = z
        · exact h4 ▸ hxy
        by_cases h5 : x = z
        · exact Or.inl h5
        have hxy := hxy.resolve_left h1
        have hyz := hyz.resolve_left h4
        have hT := h3 x y z h1 h4 h5
        have h := hc _ hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inr (hsub hT (by simp) (by simp) h5 h)
        · have := hsub hT (x := y) (y := x) (by simp) (by simp) (Ne.symm h1) h
          rw [Finset.pair_comm, hxy] at this
          exact absurd this h1
        · have := hsub hT (x := z) (y := y) (by simp) (by simp) (Ne.symm h4) h
          rw [Finset.pair_comm, hyz] at this
          exact absurd this h4
      · have hxy := hxy.resolve_left hne
        have hyx := hyx.resolve_left (Ne.symm hne)
        rw [Finset.pair_comm, hxy] at hyx
        exact hne hyx
      · intro A hA y hy
        by_cases h : c A = y
        · exact Or.inl h
        · exact Or.inr (hsub hA (hc A hA) hy h rfl)
    · rintro ⟨R, hR, hrep⟩ A hA B hB hAB x hx hxB
      by_contra hne
      refine hR.antisymm x (c A) hne ?_ (hrep A hA x hx)
      rw [hxB]
      exact hrep B hB _ (hAB (hc A hA))
  · have key : ∀ R S : X → X → Prop, CE.Foundations.IsStrictPreference R →
        CE.Foundations.IsStrictPreference S → (∀ A ∈ D, ∀ y ∈ A, R (c A) y) →
          (∀ A ∈ D, ∀ y ∈ A, S (c A) y) → ∀ x y, R x y → S x y := by
      intro R S hR hS h h' x y hxy
      by_cases hne : x = y
      · subst hne
        exact (hS.complete x x).elim id id
      have hD := h2 x y hne
      have hm := hc _ hD
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · have := h' _ hD y (by simp)
        rwa [hm] at this
      · have := h _ hD x (by simp)
        rw [hm] at this
        exact absurd this (hR.antisymm x y hne hxy)
    intro R S hR hS h h'
    funext x y
    exact propext ⟨key R S hR hS h h' x y, key S R hS hR h' h x y⟩

/-- **Proposition 1.2** (Strzalecki, p. 5). A choice function satisfies Sen's α iff there is a
strict preference that represents it, and that preference is unique. The set `X` is arbitrary. -/
theorem proposition_1_2 (χ : ChoiceFunction X) :
    (SenAlpha χ ↔ ∃ R, CE.Foundations.IsStrictPreference R ∧ RepresentsChoice R χ) ∧
      ∀ R S, CE.Foundations.IsStrictPreference R → CE.Foundations.IsStrictPreference S →
        RepresentsChoice R χ → RepresentsChoice S χ → R = S := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let c : Finset X → X := fun A => if h : A.Nonempty then χ.choice ⟨A, h⟩ else x₀
    have hcA : ∀ A : Menu X, c A.1 = χ.choice A := fun A => dite_eq_left A.2
    obtain ⟨h1, h2⟩ := claim_1_2_pairs_triples (D := {A | A.Nonempty}) (c := c)
      (fun A hA => by rw [hcA ⟨A, hA⟩]; exact χ.mem ⟨A, hA⟩)
      (fun x y _ => Finset.insert_nonempty _ _) fun x y z _ _ _ => Finset.insert_nonempty _ _
    have h3 : ∀ R : X → X → Prop,
        RepresentsChoice R χ ↔ ∀ A ∈ {A : Finset X | A.Nonempty}, ∀ y ∈ A, R (c A) y :=
      fun R => ⟨fun h A hA y hy => by rw [hcA ⟨A, hA⟩]; exact h ⟨A, hA⟩ y hy,
        fun h A y hy => by rw [← hcA A]; exact h A.1 A.2 y hy⟩
    have h4 : SenAlpha χ ↔ ∀ A ∈ {A : Finset X | A.Nonempty}, ∀ B ∈ {A : Finset X | A.Nonempty},
        A ⊆ B → ∀ x ∈ A, x = c B → x = c A :=
      ⟨fun h A hA B hB => by rw [hcA ⟨A, hA⟩, hcA ⟨B, hB⟩]; exact h ⟨A, hA⟩ ⟨B, hB⟩,
        fun h A B => by rw [← hcA A, ← hcA B]; exact h A.1 A.2 B.1 B.2⟩
    simp only [h3, h4]
    exact ⟨h1, h2⟩
  · have hX' : IsEmpty X := not_nonempty_iff.1 hX
    refine ⟨⟨fun _ => ⟨fun _ _ => True, ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩,
      fun _ y => isEmptyElim y⟩, fun _ _ _ _ x => isEmptyElim x⟩, fun R S _ _ _ _ => ?_⟩
    funext x
    exact isEmptyElim x

/-- **There are choice functions that no strict preference represents** (Strzalecki, p. 5): on
`{0, 1, 2}` choose `1` from `{0, 1, 2}` and the smallest number from every other menu. -/
theorem claim_1_2_irrational : ∃ χ : ChoiceFunction (Fin 3),
    ¬ ∃ R, CE.Foundations.IsStrictPreference R ∧ RepresentsChoice R χ := by
  refine ⟨⟨fun A => if A.1 = {0, 1} then 0 else if A.1 = {0, 1, 2} then 1 else A.1.min' A.2,
    fun A => ?_⟩, fun h => ?_⟩
  · split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · exact A.1.min'_mem A.2
  · have h1 := (proposition_1_2 _).1.2 h ⟨{0, 1}, by simp⟩ ⟨{0, 1, 2}, by simp⟩ (by decide) 1
      (by decide) (by decide)
    exact absurd h1 (by decide)

/-- Every alternative of an arbitrary set is on top of some strict preference. -/
theorem exists_top_strictPreference (x : X) : ∃ R : StrictPreference X, ∀ y, R.1 x y := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  refine ⟨⟨fun a b => a = x ∨ (b ≠ x ∧ a ≤ b), ?_, ?_, ?_⟩, fun y => Or.inl rfl⟩
  · intro a b
    by_cases ha : a = x
    · exact Or.inl (Or.inl ha)
    by_cases hb : b = x
    · exact Or.inr (Or.inl hb)
    exact (le_total a b).imp (fun h => Or.inr ⟨hb, h⟩) fun h => Or.inr ⟨ha, h⟩
  · rintro a b c (rfl | ⟨hb, hab⟩) hbc
    · exact Or.inl rfl
    · obtain ⟨hc, hbc⟩ := hbc.resolve_left hb
      exact Or.inr ⟨hc, hab.trans hbc⟩
  · rintro a b hne (rfl | ⟨hb, hab⟩) hba
    · exact (hba.resolve_left (Ne.symm hne)).1 rfl
    · exact hne (le_antisymm hab (hba.resolve_left hb).2)

/-- **With preferences that depend on the menu every choice function can be explained**
(Strzalecki, p. 5), so the model without menu dependence has content. -/
theorem claim_1_2_menu_dependent (χ : ChoiceFunction X) :
    ∃ R : Menu X → StrictPreference X, ∀ A : Menu X, ∀ y ∈ A.1, (R A).1 (χ.choice A) y := by
  choose R hR using fun A : Menu X => exists_top_strictPreference (χ.choice A)
  exact ⟨R, fun A y _ => hR A y⟩

/-! ### Choice correspondences -/

/-- **Choice correspondences** (Strzalecki, p. 5). Let `c(A)` be a nonempty subset of `A` for every
menu `A`. Then `c` selects the best elements of a complete and transitive preference iff it
satisfies Sen's α and Sen's β, and iff it satisfies the weak axiom of revealed preference. -/
theorem claim_1_2_correspondence [DecidableEq X] {c : Finset X → Finset X} (hs : ∀ A, c A ⊆ A)
    (hn : ∀ A : Finset X, A.Nonempty → (c A).Nonempty) :
    List.TFAE [
      ∃ R : X → X → Prop, CE.Foundations.IsPreference R ∧
        ∀ (A : Finset X) (x : X), x ∈ c A ↔ x ∈ A ∧ ∀ y ∈ A, R x y,
      (∀ A B : Finset X, A ⊆ B → ∀ x ∈ A, x ∈ c B → x ∈ c A) ∧
        ∀ A B : Finset X, A ⊆ B → ∀ x ∈ c A, ∀ y ∈ c A, y ∈ c B → x ∈ c B,
      ∀ A B : Finset X, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x ∈ c A → y ∈ c B → x ∈ c B] := by
  have hpair : ∀ {x y : X} {A : Finset X}, x ∈ A → y ∈ A → {x, y} ⊆ A := fun hx hy =>
    Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)
  tfae_have 1 → 3 := by
    rintro ⟨R, hR, h⟩ A B x hx y hy hxA hyB
    rw [Finset.mem_inter] at hx hy
    exact (h B x).2 ⟨hx.2, fun z hz =>
      hR.trans x y z (((h A x).1 hxA).2 y hy.1) (((h B y).1 hyB).2 z hz)⟩
  tfae_have 3 → 2 := by
    intro h
    refine ⟨fun A B hAB x hx hxB => ?_, fun A B hAB x hx y hy hyB => ?_⟩
    · obtain ⟨y, hy⟩ := hn A ⟨x, hx⟩
      exact h B A x (Finset.mem_inter.2 ⟨hAB hx, hx⟩) y
        (Finset.mem_inter.2 ⟨hAB (hs A hy), hs A hy⟩) hxB hy
    · exact h A B x (Finset.mem_inter.2 ⟨hs A hx, hAB (hs A hx)⟩) y
        (Finset.mem_inter.2 ⟨hs A hy, hs B hyB⟩) hx hyB
  tfae_have 2 → 1 := by
    rintro ⟨hα, hβ⟩
    refine ⟨fun x y => x ∈ c {x, y}, ⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩, fun A x => ?_⟩
    · obtain ⟨z, hz⟩ := hn {x, y} (Finset.insert_nonempty _ _)
      have h := hs _ hz
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr (by rwa [Finset.pair_comm])
    · have hx : x ∈ ({x, y, z} : Finset X) := by simp
      have hy : y ∈ ({x, y, z} : Finset X) := by simp
      have hz : z ∈ ({x, y, z} : Finset X) := by simp
      have h1 : y ∈ c {x, y, z} → x ∈ c {x, y, z} := fun h =>
        hβ {x, y} _ (hpair hx hy) x hxy y (hα _ _ (hpair hx hy) y (by simp) h) h
      have h2 : z ∈ c {x, y, z} → y ∈ c {x, y, z} := fun h =>
        hβ {y, z} _ (hpair hy hz) y hyz z (hα _ _ (hpair hy hz) z (by simp) h) h
      refine hα {x, z} _ (hpair hx hz) x (by simp) ?_
      obtain ⟨w, hw⟩ := hn {x, y, z} (Finset.insert_nonempty _ _)
      have h := hs _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact hw
      · exact h1 hw
      · exact h1 (h2 hw)
    · constructor
      · exact fun hx => ⟨hs A hx, fun y hy => hα _ _ (hpair (hs A hx) hy) x (by simp) hx⟩
      · rintro ⟨hx, h⟩
        obtain ⟨z, hz⟩ := hn A ⟨x, hx⟩
        have hsub := hpair hx (hs A hz)
        exact hβ {x, z} A hsub x (h z (hs A hz)) z (hα _ _ hsub z (by simp) hz) hz
  tfae_finish

/-! ### Utility functions -/

/-- **On a finite or countable set every preference has a utility function** (Strzalecki, p. 6). -/
theorem claim_1_2_utility_exists [Countable X] {R : X → X → Prop}
    (h : CE.Foundations.IsPreference R) : ∃ U : X → ℝ, CE.Foundations.Represents U R :=
  CE.Foundations.theorem_1_1_countable h

/-- **Lexicographic preferences on the plane have no utility function** (Strzalecki, p. 6). -/
theorem claim_1_2_lexicographic :
    CE.Foundations.IsStrictPreference (fun x y : ℝ × ℝ => y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 ≤ x.2)) ∧
      ¬ ∃ U : ℝ × ℝ → ℝ,
        CE.Foundations.Represents U fun x y => y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 ≤ x.2) := by
  constructor
  · refine ⟨fun x y => ?_, fun x y z hxy hyz => ?_, fun x y hne hxy hyx => ?_⟩
    · rcases lt_trichotomy x.1 y.1 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact (le_total y.2 x.2).imp (fun h' => Or.inr ⟨h.symm, h'⟩) fun h' => Or.inr ⟨h, h'⟩
      · exact Or.inl (Or.inl h)
    · rcases hxy with h | ⟨h, h'⟩ <;> rcases hyz with g | ⟨g, g'⟩
      · exact Or.inl (g.trans h)
      · exact Or.inl (g ▸ h)
      · exact Or.inl (h ▸ g)
      · exact Or.inr ⟨g.trans h, g'.trans h'⟩
    · rcases hxy with h | ⟨h, h'⟩ <;> rcases hyx with g | ⟨g, g'⟩
      · exact lt_asymm h g
      · exact absurd g h.ne'
      · exact absurd h g.ne'
      · exact hne (Prod.ext g (le_antisymm g' h'))
  · rintro ⟨U, hU⟩
    have h1 : ∀ t : ℝ, U (t, 0) < U (t, 1) := by
      intro t
      refine not_le.1 fun h => ?_
      have := (hU (t, 0) (t, 1)).2 h
      norm_num at this
    choose q hq1 hq2 using fun t => exists_rat_btwn (h1 t)
    have key : StrictMono q := by
      intro s t hst
      have h2 : U (s, 1) ≤ U (t, 0) := (hU (t, 0) (s, 1)).1 (Or.inl hst)
      exact_mod_cast (hq2 s).trans (h2.trans_lt (hq1 t))
    exact not_countable (α := ℝ) key.injective.countable

/-- **Monotone transformations of a utility represent the same preference** (Strzalecki, p. 6). -/
theorem claim_1_2_monotone_transform {R : X → X → Prop} {U : X → ℝ}
    (h : CE.Foundations.Represents U R) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.range U)) :
    CE.Foundations.Represents (φ ∘ U) R := fun x y =>
  (h x y).trans (hφ.le_iff_le (Set.mem_range_self y) (Set.mem_range_self x)).symm

/-- **Proposition 1.3, ordinal uniqueness** (Strzalecki, p. 6). `U₁` and `U₂` represent the same
preference on `X` iff `U₂ = φ ∘ U₁` for a strictly increasing function `φ` on the range of `U₁`. -/
theorem proposition_1_3 (U₁ U₂ : X → ℝ) :
    (∃ R : X → X → Prop, CE.Foundations.IsPreference R ∧ CE.Foundations.Represents U₁ R ∧
      CE.Foundations.Represents U₂ R) ↔
      ∃ φ : Set.range U₁ → ℝ, StrictMono φ ∧ ∀ x, U₂ x = φ ⟨U₁ x, Set.mem_range_self x⟩ := by
  constructor
  · rintro ⟨R, -, h1, h2⟩
    have hle : ∀ x y, U₁ y ≤ U₁ x ↔ U₂ y ≤ U₂ x := fun x y => (h1 x y).symm.trans (h2 x y)
    have hs : ∀ r : Set.range U₁, U₁ r.2.choose = r.1 := fun r => r.2.choose_spec
    refine ⟨fun r => U₂ r.2.choose, fun r s hrs => ?_, fun x => ?_⟩
    · refine not_le.1 fun h => ?_
      have h3 := (hle _ _).2 h
      rw [hs, hs] at h3
      exact absurd h3 (not_le.2 hrs)
    · have h3 := hs ⟨U₁ x, Set.mem_range_self x⟩
      exact le_antisymm ((hle _ _).1 h3.ge) ((hle _ _).1 h3.le)
  · rintro ⟨φ, hφ, h⟩
    have h1 := CE.Foundations.represents_self U₁
    refine ⟨_, h1.isPreference, h1, fun x y => ?_⟩
    rw [h, h, hφ.le_iff_le]
    exact Iff.rfl

/-- **Utility differences have no meaning, corrected** (Strzalecki, p. 6). Let `x ≻ y` and `z ≻ w`.
Some utility function for the same preference as `u` gives `z` over `w` a strictly larger
difference than `x` over `y` iff `z ≻ x` or `y ≻ w`, that is, unless `x ≽ z ≻ w ≽ y`. -/
theorem claim_1_2_intensity (u : X → ℝ) {x y z w : X} (hxy : u y < u x) (hzw : u w < u z) :
    (∃ U : X → ℝ, (∀ a b, U a ≤ U b ↔ u a ≤ u b) ∧ U x - U y < U z - U w) ↔
      u x < u z ∨ u w < u y := by
  constructor
  · rintro ⟨U, hU, h⟩
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have h1 := (hU _ _).2 hn.1
    have h2 := (hU _ _).2 hn.2
    linarith
  · obtain ⟨M, hM, hM0⟩ : ∃ M : ℝ, u x - u y < M ∧ 0 < M :=
      ⟨u x - u y + 1, by linarith, by linarith⟩
    suffices h : u x < u z ∨ u w < u y →
        ∃ φ : ℝ → ℝ, StrictMono φ ∧ φ (u x) - φ (u y) < φ (u z) - φ (u w) by
      intro h'
      obtain ⟨φ, hφ, h1⟩ := h h'
      exact ⟨φ ∘ u, fun a b => hφ.le_iff_le, h1⟩
    rintro (h | h)
    · refine ⟨fun t => if u z ≤ t then t + M else t, fun s t hst => ?_, ?_⟩
      · dsimp only
        split_ifs <;> linarith
      · dsimp only
        rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 (hxy.trans h)), ite_eq_left le_rfl,
          ite_eq_right (not_le.2 hzw)]
        linarith
    · refine ⟨fun t => if t ≤ u w then t - M else t, fun s t hst => ?_, ?_⟩
      · dsimp only
        split_ifs <;> linarith
      · dsimp only
        rw [ite_eq_right (not_le.2 (h.trans hxy)), ite_eq_right (not_le.2 h),
          ite_eq_right (not_le.2 hzw), ite_eq_left le_rfl]
        linarith

/-- **As printed the claim is false** (Strzalecki, p. 6): on `{0, 1, 2, 3}` with `u(i) = i` the
difference of `3` over `0` is larger than that of `2` over `1`, and this is so for every utility
function of the same preference. -/
theorem claim_1_2_intensity_printed_false : ∃ (u : Fin 4 → ℝ) (x y z w : Fin 4),
    u z - u w < u x - u y ∧ u y < u x ∧ u w < u z ∧ ∀ U : Fin 4 → ℝ,
      (∀ i j, U i ≤ U j ↔ u i ≤ u j) → U z - U w < U x - U y := by
  refine ⟨fun i => ((i : ℕ) : ℝ), 3, 0, 2, 1, by norm_num, by norm_num, by norm_num,
    fun U hU => ?_⟩
  have h1 : U 2 < U 3 := not_le.1 fun h => absurd ((hU 3 2).1 h) (by norm_num)
  have h2 : U 0 < U 1 := not_le.1 fun h => absurd ((hU 1 0).1 h) (by norm_num)
  linarith

end Strzalecki.RandomUtility
