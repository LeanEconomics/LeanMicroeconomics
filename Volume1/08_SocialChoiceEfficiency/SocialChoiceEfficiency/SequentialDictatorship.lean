/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.Arrow

/-!
# Sequential dictatorship

Kreps I, Problem 8.1(b), pp. 194–195. Selected proofs adapted from MWG Chapter 21
at commit 1d3b13b. The pairwise independence convention is documented separately
from the stronger one-direction condition printed in Definition 8.2(b).
-/

namespace Kreps.SocialChoiceEfficiency

variable {X : Type*}

/-- **Exercise 21.C.3** (MWG, p. 812). The lexical dictatorship with agents ordered
`0, 1, …, n - 1`: `x` is socially at least as good as `y` iff, for every `k`, if all agents
before `k` are indifferent between `x` and `y`, then `x ≿ₖ y`. -/
def lexRel {n : ℕ} (p : Profile (Fin n) X) (x y : X) : Prop :=
  ∀ k : Fin n, (∀ j < k, Indifferent (p j) x y) → p k x y

/-- **Exercise 21.C.3** (MWG, p. 812). The lexical dictatorship is a social welfare functional
on `𝓡^I`: the social relation is complete and transitive. -/
theorem exercise_21_C_3_rational {n : ℕ} : IsSWF (RationalProfiles (Fin n) X) lexRel := by
  intro p hp
  refine ⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    simp only [lexRel, not_forall] at h1
    obtain ⟨k, hk, hnk⟩ := h1
    refine h2 fun k' hk' => ?_
    rcases lt_trichotomy k' k with h | h | h
    · exact (hk k' h).2
    · subst h
      exact ((hp k').1 x y).resolve_left hnk
    · exact absurd (hk' k h).2 hnk
  · intro k hk
    have claim : ∀ m : ℕ, ∀ j : Fin n, j.val = m → j < k →
        Indifferent (p j) x y ∧ Indifferent (p j) y z := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro j hj hjk
        have prev : ∀ i < j, Indifferent (p i) x y ∧ Indifferent (p i) y z := fun i hi =>
          ih i.val (by rw [← hj]; exact hi) i rfl (lt_trans hi hjk)
        have hxyj : p j x y := hxy j fun i hi => (prev i hi).1
        have hyzj : p j y z := hyz j fun i hi => (prev i hi).2
        have hxz := hk j hjk
        have ht := (hp j).2
        exact ⟨⟨hxyj, ht y z x hyzj hxz.2⟩, ⟨hyzj, ht z x y hxz.2 hxyj⟩⟩
    have hxyk : p k x y := hxy k fun j hj => (claim j.val j rfl hj).1
    have hyzk : p k y z := hyz k fun j hj => (claim j.val j rfl hj).2
    exact (hp k).2 x y z hxyk hyzk

/-- **Exercise 21.C.3** (MWG, p. 812). The lexical dictatorship (with at least one agent) is
Paretian and pairwise independent on `𝓡^I`, and agent `0` is a dictator: all the hypotheses of
Arrow's theorem hold. -/
theorem exercise_21_C_3_arrow {n : ℕ} [NeZero n] :
    Paretian (RationalProfiles (Fin n) X) lexRel ∧
      PairwiseIndependent (RationalProfiles (Fin n) X) lexRel ∧
      IsDictator (RationalProfiles (Fin n) X) lexRel 0 := by
  refine ⟨fun p _ x y hall => ⟨fun k _ => (hall k).1, fun h => (hall 0).2 (h 0 fun j hj =>
    absurd hj (Fin.not_lt_zero j))⟩, fun p _ p' _ x y hag => ?_, fun p _ x y h0 => ?_⟩
  · have e : ∀ j, (Indifferent (p j) x y ↔ Indifferent (p' j) x y) ∧
        (Indifferent (p j) y x ↔ Indifferent (p' j) y x) := fun j => by
      refine ⟨?_, ?_⟩ <;> simp only [Indifferent, (hag j).1, (hag j).2]
    refine ⟨⟨fun h k hk => (hag k).1.1 (h k fun j hj => (e j).1.2 (hk j hj)),
      fun h k hk => (hag k).1.2 (h k fun j hj => (e j).1.1 (hk j hj))⟩,
      ⟨fun h k hk => (hag k).2.1 (h k fun j hj => (e j).2.2 (hk j hj)),
      fun h k hk => (hag k).2.2 (h k fun j hj => (e j).2.1 (hk j hj))⟩⟩
  · refine ⟨fun k hk => ?_, fun h => h0.2 (h 0 fun j hj => absurd hj (Fin.not_lt_zero j))⟩
    by_cases hk0 : k = 0
    · subst hk0
      exact h0.1
    · exact absurd (hk 0 (Fin.pos_iff_ne_zero.2 hk0)).2 h0.2

/-- **Exercise 21.C.3** (MWG, p. 812). The social preference of the lexical dictatorship need
not be identical to the preference of any individual: with agent `0` having `0 ∼ 1 ≻ 2` and
agent `1` having `2 ≻ 1 ≻ 0`, the social preference is `1 ≻ 0 ≻ 2`. -/
theorem exercise_21_C_3_not_identical :
    let p : Profile (Fin 2) (Fin 3) := fun i => natPref (![![2, 2, 1], ![0, 1, 2]] i)
    ∀ h, lexRel p ≠ p h := by
  intro p h he
  have h10 : ¬lexRel p 0 1 := by
    intro hl
    have := hl 1 fun j hj => by
      have : j = 0 := by omega
      subst this
      simp [p, Indifferent, natPref]
    simp [p, natPref] at this
  have h02 : lexRel p 0 2 := by
    intro k _
    fin_cases k
    · simp [p, natPref]
    · simp [p, Indifferent, natPref] at *
  fin_cases h
  · exact h10 (by rw [he]; simp [p, natPref])
  · have := he ▸ h02
    simp [p, natPref] at this

end Kreps.SocialChoiceEfficiency
