/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SinglePeakedDomain
import SocialChoiceEfficiency.SocialPreference

/-!
# The printed majority rule and two alternatives

Kreps I, p. 171 and Problem 8.2. The rule counts weak votes and compares twice
that count with society's size. Its literal independence, completeness, unanimity
and lack of a dictator are proved on the full rational domain. With only two
alternatives, completeness and reflexivity also give transitivity.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*} [Fintype H]

/-- The printed majority relation is complete for every rational profile. -/
theorem krepsMajority_complete {p : Profile H X} (hr : ∀ h, Rational (p h)) :
    Complete (KrepsMajority p) := by
  classical
  intro x y
  have hcount := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun h => p h x y)
  have hle : (Finset.univ.filter fun h => ¬p h x y).card ≤
      (Finset.univ.filter fun h => p h y x).card := by
    apply Finset.card_le_card
    intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr h).1 y x |>.resolve_right
      (Finset.mem_filter.mp hh).2⟩
  simp only [Finset.card_univ] at hcount
  unfold KrepsMajority
  omega

/-- The weak-vote rule satisfies exactly the one-direction independence printed in the book. -/
theorem krepsMajority_printedIIA : PrintedIIA (KrepsMajority (H := H) (X := X)) := by
  classical
  intro p _ q _ x y hs
  have he : (Finset.univ.filter fun h => p h x y) =
      Finset.univ.filter fun h => q h x y := by ext h; simp [hs h]
  simp only [KrepsMajority, he]

/-- Unanimous strict preferences become strict social preferences in a nonempty society. -/
theorem krepsMajority_unanimity [Nonempty H] :
    Unanimity (KrepsMajority (H := H) (X := X)) := by
  classical
  intro p _ x y hp
  have hf : (Finset.univ.filter fun h => p h x y) = Finset.univ := by
    ext h; simp [(hp h).1]
  have hg : (Finset.univ.filter fun h => p h y x) = ∅ := by
    ext h; simp [(hp h).2]
  have hn := Fintype.card_pos (α := H)
  simp only [Strict, KrepsMajority, hf, hg, Finset.card_univ, Finset.card_empty]
  omega

/-- With at least two people and two alternatives, the printed rule has no dictator. -/
theorem krepsMajority_not_dictatorial (hn : 2 ≤ Fintype.card H) {x y : X} (hxy : x ≠ y) :
    ¬Dictatorship (KrepsMajority (H := H) (X := X)) := by
  classical
  rintro ⟨i, hi⟩
  let p : Profile H X := fun h => natPref
    (fun z => if z = x then (if h = i then 1 else 0) else (if h = i then 0 else 1))
  have hp : p ∈ RationalProfiles H X := fun _ => natPref_rational _
  have hstrict : Strict (p i) x y := by simp [p, natPref, Strict, hxy.symm]
  have hs := hi p hp x y hstrict
  have he : (Finset.univ.filter fun h => p h y x) = Finset.univ.erase i := by
    ext h
    by_cases hh : h = i
    · subst h
      simp [p, natPref, hxy.symm]
    · simp [p, natPref, hxy.symm, hh]
  have hcard : (Finset.univ.erase i).card = Fintype.card H - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  apply hs.2
  simp only [KrepsMajority, he, hcard]
  omega

/-- Two alternatives leave no room for a transitivity cycle. -/
theorem complete_two_rational (r : Fin 2 → Fin 2 → Prop) (hc : Complete r) : Rational r := by
  refine ⟨hc, fun x y z hxy hyz => ?_⟩
  have hr := complete_refl hc
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- **Problem 8.2**, two-alternative majority satisfies the axioms without a dictator. -/
theorem problem_8_2 :
    SocialPreference (KrepsMajority (H := Fin 3) (X := Fin 2)) ∧
      Unanimity (KrepsMajority (H := Fin 3) (X := Fin 2)) ∧
      PrintedIIA (KrepsMajority (H := Fin 3) (X := Fin 2)) ∧
      ¬Dictatorship (KrepsMajority (H := Fin 3) (X := Fin 2)) :=
  ⟨fun _ hp => complete_two_rational _ (krepsMajority_complete hp),
    krepsMajority_unanimity, krepsMajority_printedIIA,
    krepsMajority_not_dictatorial (by decide) (x := (0 : Fin 2)) (y := 1) (by decide)⟩

/-- The weighted version of the book's weak-vote comparison. -/
noncomputable def WeightedKrepsMajority (a : H → ℝ) (p : Profile H X) (x y : X) : Prop :=
  by classical exact (∑ h, a h) ≤ 2 * ∑ h ∈ Finset.univ.filter (fun h => p h x y), a h

/-- The p. 172 footnote: a person holding over half the weight is a dictator. -/
theorem weighted_majority_dictator (a : H → ℝ) (ha : ∀ h, 0 ≤ a h)
    (i : H) (hi : (∑ h, a h) < 2 * a i) :
    IsDictator (RationalProfiles H X) (WeightedKrepsMajority a) i := by
  classical
  intro p _ x y hs
  have hxy : a i ≤ ∑ h ∈ Finset.univ.filter (fun h => p h x y), a h :=
    Finset.single_le_sum (fun h _ => ha h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩)
  have hnot : a i ≤ ∑ h ∈ Finset.univ.filter (fun h => ¬p h y x), a h :=
    Finset.single_le_sum (fun h _ => ha h) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩)
  have htotal := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => p h y x) a
  change (∑ h, a h) ≤ 2 * (∑ h ∈ Finset.univ.filter (fun h => p h x y), a h) ∧
    ¬(∑ h, a h) ≤ 2 * (∑ h ∈ Finset.univ.filter (fun h => p h y x), a h)
  constructor <;> linarith

end Kreps.SocialChoiceEfficiency
