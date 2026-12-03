/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingEfficiency
import Mathlib.Topology.Order.Compact

/-!
# Existence with nonnegative consumption

Kreps I, p. 188. Nonnegative total resources give a nonempty compact allocation
set, so every continuous weighted objective attains a maximum. With increasing
utilities and nonnegative nonzero weights, all these maxima are Pareto efficient.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S]

omit [Fintype S] in
/-- Nonnegative consumptions under the resource constraint are bounded by total resources. -/
theorem sharing_consumption_bound {w : S → ℝ} {x : SyndicateAllocation H S}
    (hx : x ∈ SharingDomain w True) (s : S) (h : H) : 0 ≤ x s h ∧ x s h ≤ w s :=
  ⟨(hx s).2 trivial h, (Finset.single_le_sum (fun j _ => (hx s).2 trivial j)
    (Finset.mem_univ h)).trans (hx s).1⟩

omit [Fintype S] in
/-- The sharing constraints define a closed set of allocations. -/
theorem sharingDomain_isClosed (w : S → ℝ) : IsClosed (SharingDomain (H := H) w True) := by
  have he : SharingDomain (H := H) w True = ⋂ s,
      ({x : SyndicateAllocation H S | ∑ h, x s h ≤ w s} ∩ ⋂ h, {x | 0 ≤ x s h}) := by
    ext x
    simp [SharingDomain, StateFeasible]
  rw [he]
  apply isClosed_iInter
  intro s
  refine (isClosed_le (by fun_prop) continuous_const).inter ?_
  exact isClosed_iInter fun h => isClosed_le continuous_const (by fun_prop)

omit [Fintype S] in
/-- The nonnegative sharing domain is compact, including when total resources are infeasible. -/
theorem sharingDomain_isCompact (w : S → ℝ) : IsCompact (SharingDomain (H := H) w True) := by
  have hbox : IsCompact {x : SyndicateAllocation H S | ∀ s h, x s h ∈ Set.Icc 0 (w s)} :=
    isCompact_pi_infinite fun s => isCompact_pi_infinite fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset (sharingDomain_isClosed w)
    (fun x hx s h => sharing_consumption_bound hx s h)

omit [Fintype S] in
/-- Nonnegative total resources make zero consumption feasible. -/
theorem sharingDomain_nonempty {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) :
    (SharingDomain (H := H) w True).Nonempty := by
  exact ⟨0, fun s => ⟨by simpa using hw s, by simp⟩⟩

/-- The weighted social objective is continuous when all prize utilities are continuous. -/
theorem syndicateWelfare_continuous (U : H → ℝ → ℝ) (π : H → S → ℝ) (a : H → ℝ)
    (hU : ∀ h, Continuous (U h)) : Continuous (SyndicateWelfare U π a) := by
  unfold SyndicateWelfare
  exact continuous_finsetSum _ fun h _ =>
    continuous_const.mul (syndicateUtility_continuous U π hU h)

/-- The nonnegative problem has a solution for every welfare weight vector. -/
theorem nonnegative_sharing_maximum {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (U : H → ℝ → ℝ) (π : H → S → ℝ) (a : H → ℝ) (hU : ∀ h, Continuous (U h)) :
    ∃ x ∈ SharingDomain w True, ∀ y ∈ SharingDomain w True,
      SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x := by
  obtain ⟨x, hx, hmax⟩ := (sharingDomain_isCompact (H := H) w).exists_isMaxOn
    (sharingDomain_nonempty hw) (syndicateWelfare_continuous U π a hU).continuousOn
  exact ⟨x, hx, hmax⟩

/-- Every chosen nonzero nonnegative weighting supplies an efficient allocation. -/
theorem nonnegative_sharing_efficient_exists [Nonempty S] {w : S → ℝ}
    (hw : ∀ s, 0 ≤ w s) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hUc : ∀ h, Continuous (U h)) (hUm : ∀ h, StrictMono (U h))
    (hπ : ∀ h s, 0 < π h s) {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0) :
    ∃ x, ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h))
      (SharingDomain w True) x := by
  obtain ⟨x, hx, hmax⟩ := nonnegative_sharing_maximum hw U π a hUc
  exact ⟨x, sharing_maximum_efficient w U π hUm hπ True ha hne hx hmax⟩

end Kreps.SocialChoiceEfficiency
