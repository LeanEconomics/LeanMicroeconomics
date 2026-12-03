/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.StrictPreference

/-!
# Preference relation prerequisites

Selected proofs from MWG Chapter 1 at commit 1d3b13b, using the attributed
Kreps Chapter 1 definitions in this independent chapter namespace.
-/

namespace Kreps.SocialChoiceEfficiency.PreferenceRelations

variable {X : Type*}

/-- **Proposition 1.B.1(i)** (MWG, p. 7). For rational `≿`, strict preference is irreflexive
and transitive. -/
theorem proposition_1_B_1_i {r : X → X → Prop} (hr : Rational r) :
    (∀ x, ¬Strict r x x) ∧ (∀ x y z, Strict r x y → Strict r y z → Strict r x z) := by
  refine ⟨fun x h => h.2 h.1, fun x y z hxy hyz => ⟨hr.2 x y z hxy.1 hyz.1, fun hzx => ?_⟩⟩
  exact hyz.2 (hr.2 z x y hzx hxy.1)

/-- **Proposition 1.B.1(ii)** (MWG, p. 7). For rational `≿`, indifference is reflexive,
transitive and symmetric. -/
theorem proposition_1_B_1_ii {r : X → X → Prop} (hr : Rational r) :
    (∀ x, Indifferent r x x) ∧
      (∀ x y z, Indifferent r x y → Indifferent r y z → Indifferent r x z) ∧
      (∀ x y, Indifferent r x y → Indifferent r y x) := by
  refine ⟨fun x => ⟨complete_refl hr.1 x, complete_refl hr.1 x⟩, ?_, ?_⟩
  · exact fun x y z hxy hyz => ⟨hr.2 x y z hxy.1 hyz.1, hr.2 z y x hyz.2 hxy.2⟩
  · exact fun x y h => ⟨h.2, h.1⟩


/-- The three rankings in the Condorcet example. -/
def condorcetRank (i a : Fin 3) : ℕ :=
  ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]] i a

end Kreps.SocialChoiceEfficiency.PreferenceRelations
