/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingEfficiency

/-!
# Binding resource constraints

Kreps I, pp. 188–191. Strictly increasing utility for a positively weighted
household rules out waste in each state, with or without nonnegative consumption.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S]

omit [Fintype S] in
/-- A statewise optimum uses all resources whenever some coefficient is positive. -/
theorem state_maximum_binding (U : H → ℝ → ℝ) (c : H → ℝ)
    {i : H} (hi : 0 < c i) (hU : StrictMono (U i)) (w : ℝ) (b : Prop)
    {v : H → ℝ} (hv : v ∈ StateFeasible w b)
    (hm : ∀ z ∈ StateFeasible w b, (∑ h, c h * U h (z h)) ≤ ∑ h, c h * U h (v h)) :
    ∑ h, v h = w := by
  classical
  apply le_antisymm hv.1
  by_contra hn
  have hd : 0 < w - ∑ h, v h := sub_pos.mpr (lt_of_not_ge hn)
  let z := Function.update v i (v i + (w - ∑ h, v h))
  have hzsum : (∑ h, z h) = w := by
    dsimp [z]
    rw [state_sum_update (fun (_ : H) (t : ℝ) => t)]
    ring
  have hz : z ∈ StateFeasible w b := by
    refine ⟨hzsum.le, fun hb h => ?_⟩
    by_cases he : h = i
    · subst he
      simpa [z] using add_nonneg (hv.2 hb h) hd.le
    · simpa [z, he] using hv.2 hb h
  have hmax := hm z hz
  dsimp [z] at hmax
  rw [state_sum_update (fun h t => c h * U h t)] at hmax
  have hg := mul_lt_mul_of_pos_left (hU (lt_add_of_pos_right (v i) hd)) hi
  linarith

/-- Every weighted optimal allocation exhausts state resources. -/
theorem sharing_maximum_binding (w : S → ℝ) (U : H → ℝ → ℝ) (π : H → S → ℝ)
    (hU : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s) (b : Prop)
    {a : H → ℝ} (ha : ∀ h, 0 ≤ a h) (hne : a ≠ 0)
    {x : SyndicateAllocation H S} (hx : x ∈ SharingDomain w b)
    (hm : ∀ y ∈ SharingDomain w b, SyndicateWelfare U π a y ≤ SyndicateWelfare U π a x) :
    ∀ s, ∑ h, x s h = w s := by
  obtain ⟨i, hi⟩ := nonzero_weights_positive ha hne
  intro s
  exact state_maximum_binding U (fun h => a h * π h s) (mul_pos hi (hπ i s))
    (hU i) (w s) b (hx s) ((proposition_8_12 w U π a b hx).mp hm s)

/-- An efficient sharing rule exhausts resources in every state. -/
theorem sharing_efficient_binding [Nonempty H] (w : S → ℝ) (U : H → ℝ → ℝ)
    (π : H → S → ℝ) (hUc : ∀ h, ConcaveOn ℝ Set.univ (U h))
    (hUm : ∀ h, StrictMono (U h)) (hπ : ∀ h s, 0 < π h s) (b : Prop)
    {x : SyndicateAllocation H S}
    (hx : ParetoEfficient (fun h => UtilityPref (SyndicateUtility U π h))
      (SharingDomain w b) x) : ∀ s, ∑ h, x s h = w s := by
  obtain ⟨hc, hu⟩ := sharingDomain_concavity w U π hUc (fun h s => (hπ h s).le) b
  obtain ⟨a, ha, hne, hm⟩ := proposition_8_10_weights (proposition_8_10_convex hc hu) hx
  exact sharing_maximum_binding w U π hUm hπ b ha hne hx.1 hm

end Kreps.SocialChoiceEfficiency
