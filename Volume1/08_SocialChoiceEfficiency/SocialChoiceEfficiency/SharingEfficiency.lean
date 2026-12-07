/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingTransfers

/-!
# Efficiency and strict improvements in syndicates

Kreps I, pp. 187–191 and Problem 8.8(c). Supporting weights, and the zero-weight
results, turn any weak Pareto improvement into the existence of a strict improvement
for every household. Both resource-only and nonnegative-consumption domains are covered.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S]

/-- Feasible net consumption with the text's optional nonnegativity constraint. -/
def SharingDomain (w : S → ℝ) (nonnegativeNet : Prop) : Set (SyndicateAllocation H S) :=
  {x | ∀ s, x s ∈ StateFeasible (w s) nonnegativeNet}

/-- The two principal formulations are particular cases of the full optional-constraint model. -/
theorem sharingDomain_eq (w : S → ℝ) (b : Prop) (U : H → ℝ → ℝ) (π : H → S → ℝ) :
    SharingDomain w b = SyndicateFeasible w 0 U π False b False := by
  ext x
  simp only [SharingDomain, StateFeasible, SyndicateFeasible, SyndicateResources,
    Set.mem_ofPred_eq, false_implies, and_true, true_and]
  aesop

/-- Every nonzero nonnegative weighted optimum is Pareto efficient in this sharing problem. -/
theorem sharing_maximum_efficient [Nonempty S] (w : S → ℝ) (U : H → ℝ → ℝ)
    (π : H → S → ℝ) (hU : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s)
    (b : Prop) {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0)
    {x : SyndicateAllocation H S} (hx : x ∈ SharingDomain w b)
    (hm : ∀ y ∈ SharingDomain w b, SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x) :
    ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h)) (SharingDomain w b) x := by
  by_cases hb : b
  · have he : b = True := propext ⟨fun _ => trivial, fun _ => hb⟩
    subst he
    exact problem_8_8b w U π hU hπ ha hne hx hm
  · have he : b = False := propext ⟨hb, False.elim⟩
    subst he
    have hpos : ∀ h, 0 < a h := by
      intro h
      by_contra hn
      have hz := le_antisymm (not_lt.mp hn) (ha h)
      exact problem_8_8a w U π hU hπ ha hne hz hx hm
    exact positive_weights_efficient hpos hx hm

/-- Convexity and utility concavity hold on either principal sharing domain. -/
theorem sharingDomain_concavity (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hπ : ∀ h s, 0 ≤ π h s) (b : Prop) :
    Convex ℝ (SharingDomain (H := H) w b) ∧
      ∀ h, ConcaveOn ℝ (SharingDomain w b) (SyndicateUtility U π h) := by
  rw [sharingDomain_eq w b U π]
  exact proposition_8_11 w 0 U π hU hπ False b False

/-- Absence of a strict improvement for every household already implies full efficiency. -/
theorem sharing_weak_efficient [Nonempty S] (w : S → ℝ) (U : H → ℝ → ℝ)
    (π : H → S → ℝ) (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hUm : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s) (b : Prop)
    {x : SyndicateAllocation H S} (hx : x ∈ SharingDomain w b)
    (hweak : ¬∃ y ∈ SharingDomain w b,
      StrictlyParetoDominates (fun h => UtilityPref (SyndicateUtility U π h)) y x) :
    ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h)) (SharingDomain w b) x := by
  obtain ⟨hc, hu⟩ := sharingDomain_concavity w U π hUc (fun h s => (hπ h s).le) b
  have hno : ¬∃ v ∈ DownwardUtilities (SharingDomain w b) (SyndicateUtility U π),
      ∀ h, SyndicateUtility U π h x < v h := by
    rintro ⟨v, ⟨y, hy, hv⟩, hstrict⟩
    apply hweak
    refine ⟨y, hy, fun h => ?_⟩
    have hlt := (hstrict h).trans_le (hv h)
    exact ⟨hlt.le, not_le.mpr hlt⟩
  obtain ⟨a, ha, hne, hmax⟩ := weak_frontier_support (proposition_8_10_convex hc hu)
    (fun _ hv _ hw => downwardUtilities_down hv hw)
    (show UtilityImputation (SyndicateUtility U π) x ∈
      DownwardUtilities (SharingDomain w b) (SyndicateUtility U π) from
      ⟨x, hx, fun _ => le_rfl⟩) hno
  exact sharing_maximum_efficient w U π hUm hπ b ha hne hx
    (fun y hy => hmax _ ⟨y, hy, fun _ => le_rfl⟩)

/-- **Problem 8.8(c)**, any dominated sharing rule admits an improvement for every household. -/
theorem problem_8_8c [Nonempty S] (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hUm : ∀ h, StrictMono (U h))
    (hπ : ∀ h s, 0 < π h s) (b : Prop) {x y : SyndicateAllocation H S}
    (hx : x ∈ SharingDomain w b) (hy : y ∈ SharingDomain w b)
    (hdom : ParetoDominates (fun h => UtilityPref (SyndicateUtility U π h)) y x) :
    ∃ z ∈ SharingDomain w b,
      StrictlyParetoDominates (fun h => UtilityPref (SyndicateUtility U π h)) z x := by
  by_contra hn
  exact (sharing_weak_efficient w U π hUc hUm hπ b hx hn).2 y hy hdom

end Kreps.SocialChoiceEfficiency
