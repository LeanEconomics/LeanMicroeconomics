/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SequentialDictatorship

/-!
# Social preference functions and the literal independence axiom

Kreps I, Assumption 8.1, Definition 8.2, Proposition 8.3, pp. 167–171.
The printed one-direction independence condition implies standard pairwise independence.
Arrow's theorem therefore holds under either formulation. See the corrections inventory
for the distinction when individuals can be indifferent.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*}

/-- **Assumption 8.1**, rational social rankings on all rational profiles. -/
abbrev SocialPreference (F : Profile H X → X → X → Prop) : Prop :=
  IsSWF (RationalProfiles H X) F

/-- **Definition 8.2(a)**, unanimous strict preference determines strict social preference. -/
abbrev Unanimity (F : Profile H X → X → X → Prop) : Prop :=
  Paretian (RationalProfiles H X) F

/-- **Definition 8.2(b), literally printed**, agreement on one ordered comparison suffices. -/
def PrintedIIA (F : Profile H X → X → X → Prop) : Prop :=
  ∀ p ∈ RationalProfiles H X, ∀ q ∈ RationalProfiles H X, ∀ x y,
    (∀ h, p h x y ↔ q h x y) → (F p x y ↔ F q x y)

/-- **Definition 8.2(c)**, a dictator determines every strict social comparison. -/
abbrev Dictatorship (F : Profile H X → X → X → Prop) : Prop :=
  Dictatorial (RationalProfiles H X) F

/-- The literal printed condition implies the usual two-direction independence condition. -/
theorem printedIIA_pairwise {F : Profile H X → X → X → Prop} (h : PrintedIIA F) :
    PairwiseIndependent (RationalProfiles H X) F := by
  intro p hp q hq x y hagree
  exact ⟨h p hp q hq x y (fun i => (hagree i).1),
    h p hp q hq y x (fun i => (hagree i).2)⟩

/-- **Proposition 8.3**, using the literal condition printed in Definition 8.2(b). -/
theorem proposition_8_3 [Finite H] {F : Profile H X → X → X → Prop}
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hF : SocialPreference F)
    (hU : Unanimity F) (hI : PrintedIIA F) : Dictatorship F :=
  proposition_21_C_1 hX (Or.inl rfl) hF hU (printedIIA_pairwise hI)

/-- Arrow's result also holds with the usual pairwise reading of independence. -/
theorem proposition_8_3_pairwise [Finite H] {F : Profile H X → X → X → Prop}
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hF : SocialPreference F)
    (hU : Unanimity F) (hI : PairwiseIndependent (RationalProfiles H X) F) :
    Dictatorship F := proposition_21_C_1 hX (Or.inl rfl) hF hU hI

/-- **Problem 8.1(a)**, adopting one individual's ranking satisfies all printed axioms. -/
theorem problem_8_1a (h : H) :
    SocialPreference (dictatorSWF (X := X) h) ∧
      Unanimity (dictatorSWF (X := X) h) ∧ PrintedIIA (dictatorSWF (X := X) h) :=
  ⟨fun _ hp => hp h, fun _ _ _ _ hs => hs h, fun _ _ _ _ _ _ hs => hs h⟩

/-- **Problem 8.1(b)**, sequential dictatorship has rationality, unanimity and pairwise IIA. -/
theorem problem_8_1b {n : ℕ} (hn : 0 < n) :
    SocialPreference (lexRel (n := n) (X := X)) ∧
      Unanimity (lexRel (n := n) (X := X)) ∧
      PairwiseIndependent (RationalProfiles (Fin n) X) lexRel := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact ⟨exercise_21_C_3_rational, exercise_21_C_3_arrow.1, exercise_21_C_3_arrow.2.1⟩

end Kreps.SocialChoiceEfficiency
