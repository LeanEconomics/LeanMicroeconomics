/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingEfficiency

/-!
# Invariance of efficient sharing under common beliefs

Kreps I, p. 191, third conclusion and Problem 8.10. Concavity supplies supporting
weights, while the transfer argument makes every weighted maximum efficient,
including weights with zero entries. Thus the whole frontier, not only a fixed
weighted maximization problem, is independent of the common positive probabilities.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S] [Nonempty H] [Nonempty S]

/-- Supporting weights characterize efficient sharing on both principal domains. -/
theorem sharing_efficient_iff_weights (w : S → ℝ) (U : H → ℝ → ℝ)
    (π : H → S → ℝ) (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hUm : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s) (b : Prop)
    {x : SyndicateAllocation H S} (hx : x ∈ SharingDomain w b) :
    ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h)) (SharingDomain w b) x ↔
      ∃ a : H → ℝ, (∀ h, 0 ≤ a h) ∧ a ≠ 0 ∧
        ∀ y ∈ SharingDomain w b, SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x := by
  constructor
  · intro he
    obtain ⟨hc, hu⟩ := sharingDomain_concavity w U π hUc (fun h s => (hπ h s).le) b
    exact proposition_8_10_weights (proposition_8_10_convex hc hu) he
  · rintro ⟨a, ha, hne, hm⟩
    exact sharing_maximum_efficient w U π hUm hπ b ha hne hx hm

/-- **Problem 8.10**, the efficient frontier is invariant to common positive beliefs. -/
theorem common_beliefs_efficient_iff (w : S → ℝ) (U : H → ℝ → ℝ)
    (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h)) (hUm : ∀ h, StrictMono (U h))
    (π ρ : S → ℝ) (hπ : ∀ s, 0 < π s) (hρ : ∀ s, 0 < ρ s) (b : Prop)
    {x : SyndicateAllocation H S} :
    ParetoEfficient (fun h => UtilityPref (SyndicateUtility U (fun _ => π) h))
      (SharingDomain w b) x ↔
    ParetoEfficient (fun h => UtilityPref (SyndicateUtility U (fun _ => ρ) h))
      (SharingDomain w b) x := by
  by_cases hx : x ∈ SharingDomain w b
  · rw [sharing_efficient_iff_weights w U (fun _ => π) hUc hUm (fun _ => hπ) b hx,
      sharing_efficient_iff_weights w U (fun _ => ρ) hUc hUm (fun _ => hρ) b hx]
    exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ =>
      common_beliefs_optimum_iff w U a π ρ hπ hρ b hx
  · exact ⟨fun h => (hx h.1).elim, fun h => (hx h.1).elim⟩

end Kreps.SocialChoiceEfficiency
