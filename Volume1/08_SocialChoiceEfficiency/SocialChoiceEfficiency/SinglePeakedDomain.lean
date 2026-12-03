/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SinglePeaked
import Mathlib.Order.Preorder.Finite

/-!
# Kreps's single-peaked domain

Kreps I, Definition 8.4 and Proposition 8.5, p. 173, and Problem 8.3(a).
The no-valley condition does not assume a global peak exists. Restriction to each
three-element menu supplies a peak and reduces transitivity to the finite case.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H X : Type*}

/-- **Definition 8.4**, each middle alternative beats at least one of its two neighbors. -/
def NoValley [LinearOrder X] (r : X → X → Prop) : Prop :=
  ∀ x y z, z < y → y < x → Strict r y x ∨ Strict r y z

/-- A rational preference attains a best element on any finite nonempty menu. -/
theorem rational_best_finite {r : X → X → Prop} (hr : Rational r)
    {A : Set X} (hA : A.Finite) (hne : A.Nonempty) : ∃ x ∈ A, ∀ y ∈ A, r x y := by
  let : LE X := ⟨fun x y => r y x⟩
  let : IsTrans X (· ≤ ·) := ⟨fun _ _ _ hxy hyz => hr.2 _ _ _ hyz hxy⟩
  obtain ⟨x, hx, hmax⟩ := hA.exists_maximal hne
  exact ⟨x, hx, fun y hy => (hr.1 x y).elim id (hmax hy)⟩

/-- A no-valley preference's best alternative is a peak whenever distinct alternatives tie less. -/
theorem noValley_isPeak [LinearOrder X] {r : X → X → Prop}
    (hn : NoIndifference r) (hv : NoValley r) {b : X} (hb : ∀ y, r b y) :
    IsPeak r b := by
  intro y z
  constructor
  · intro hzb hyz
    rcases hzb.eq_or_lt with rfl | hzb
    · exact ⟨hb y, fun hyb => (ne_of_lt hyz) (hn _ _ hyb (hb y))⟩
    · exact (hv b z y hyz hzb).resolve_left (fun h => h.2 (hb z))
  · intro hbz hzy
    rcases hbz.eq_or_lt with rfl | hbz
    · exact ⟨hb y, fun hyb => (ne_of_gt hzy) (hn _ _ hyb (hb y))⟩
    · exact (hv y z b hbz hzy).resolve_right (fun h => h.2 (hb z))

/-- On finite nonempty sets, Kreps's no-valley definition supplies the usual peak. -/
theorem noValley_singlePeaked [LinearOrder X] [Finite X] [Nonempty X]
    {r : X → X → Prop} (hr : Rational r) (hn : NoIndifference r) (hv : NoValley r) :
    SinglePeaked r := by
  obtain ⟨b, -, hb⟩ := rational_best_finite hr (Set.toFinite Set.univ) Set.univ_nonempty
  exact ⟨hr, b, noValley_isPeak hn hv (fun y => hb y (Set.mem_univ _))⟩

/-- Majority is transitive on the no-valley domain, including infinite alternative sets. -/
theorem noValley_majority_rational [LinearOrder X] [Fintype H]
    (hodd : Odd (Fintype.card H)) {p : Profile H X}
    (hr : ∀ h, Rational (p h)) (hn : ∀ h, NoIndifference (p h))
    (hv : ∀ h, NoValley (p h)) : Rational (majorityRel p) := by
  classical
  refine ⟨majorityRel_complete p, fun x y z hxy hyz => ?_⟩
  let A : Finset X := {x, y, z}
  let T := {t : X // t ∈ A}
  let a : T := ⟨x, by simp [A]⟩
  let b : T := ⟨y, by simp [A]⟩
  let c : T := ⟨z, by simp [A]⟩
  have : Nonempty T := ⟨a⟩
  let q : Profile H T := fun i v w => p i v.val w.val
  have hqr : ∀ i, Rational (q i) := fun i =>
    ⟨fun v w => (hr i).1 v w, fun v w t => (hr i).2 v w t⟩
  have hqn : ∀ i, NoIndifference (q i) := fun i v w h1 h2 =>
    Subtype.ext (hn i v w h1 h2)
  have hqv : ∀ i, NoValley (q i) := fun i v w t h1 h2 => hv i v w t h1 h2
  have hq : q ∈ StrictSinglePeakedProfiles H T := fun i =>
    ⟨noValley_singlePeaked (hqr i) (hqn i) (hqv i), hqn i⟩
  have hm := ((proposition_21_D_2 (X := T) hodd).1 q hq).2 a b c
  exact hm hxy hyz

/-- The weak-vote counting rule printed on p. 171, with ties counting for both alternatives. -/
noncomputable def KrepsMajority [Fintype H] (p : Profile H X) (x y : X) : Prop :=
  by classical exact Fintype.card H ≤ 2 * (Finset.univ.filter fun h => p h x y).card

/-- On antisymmetric rational profiles the two usual pairwise-majority formulas agree. -/
theorem krepsMajority_iff [Fintype H] {p : Profile H X}
    (hr : ∀ h, Rational (p h)) (hn : ∀ h, NoIndifference (p h)) (x y : X) :
    KrepsMajority p x y ↔ majorityRel p x y := by
  classical
  by_cases he : x = y
  · subst he
    simp [KrepsMajority, majorityRel, Strict, complete_refl (hr _).1]
    omega
  have hf : (Finset.univ.filter fun h => p h x y) =
      Finset.univ.filter fun h => Strict (p h) x y := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change p h x y ↔ p h x y ∧ ¬p h y x
    exact ⟨fun hw => ⟨hw, fun hw' => he (hn h x y hw hw')⟩, And.left⟩
  have hg : (Finset.univ.filter fun h => ¬p h x y) =
      Finset.univ.filter fun h => Strict (p h) y x := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      proposition_1_9a (hr h).1]
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun h => p h x y)
  rw [hg, Finset.card_univ] at hc
  simp only [KrepsMajority, majorityRel_iff]
  rw [← hf]
  omega

/-- **Proposition 8.5**, odd societies have rational majority on Kreps's single-peaked domain. -/
theorem proposition_8_5 [LinearOrder X] [Fintype H] (hodd : Odd (Fintype.card H))
    {p : Profile H X} (hr : ∀ h, Rational (p h)) (hn : ∀ h, NoIndifference (p h))
    (hv : ∀ h, NoValley (p h)) : Rational (KrepsMajority p) := by
  have he : KrepsMajority p = majorityRel p := by
    funext x y
    exact propext (krepsMajority_iff hr hn x y)
  rw [he]
  exact noValley_majority_rational hodd hr hn hv

end Kreps.SocialChoiceEfficiency
