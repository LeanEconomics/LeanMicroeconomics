/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.Menus

/-!
# Immediate rewards and testable restrictions of stable choice

Kreps I, §7.3, pp. 155–156. These arguments use a complete transitive preference
over joint meal/reward outcomes. No numerical, additive or separable representation
is assumed. The outcome type is arbitrary; only the observed menus are finite.
-/

namespace Kreps.DynamicChoice

variable {X : Type*}

/-- Standard first-stage preference compares attainable joint outcomes from two menus. -/
def JointMenuPreference (R : X × ℝ → X × ℝ → Prop)
    (a b : Menu X × ℝ) : Prop :=
  ∃ x ∈ a.1.1, ∀ y ∈ b.1.1, R (x, a.2) (y, b.2)

/-- Holding the eventual outcome fixed, strictly more immediate reward is strictly better. -/
def MoreRewardBetter (R : X × ℝ → X × ℝ → Prop) : Prop :=
  ∀ x r q, q < r → Strict R (x, r) (x, q)

/-- Rational joint preferences attain a best outcome in every observed finite nonempty menu. -/
theorem joint_best_exists {R : X × ℝ → X × ℝ → Prop} (hR : Rational R)
    (s : Menu X) (r : ℝ) : ∃ x ∈ s.1, ∀ y ∈ s.1, R (x, r) (y, r) := by
  have hr : Rational (fun x y : X => R (x, r) (y, r)) :=
    ⟨fun x y => hR.1 (x, r) (y, r), fun x y z => hR.2 (x, r) (y, r) (z, r)⟩
  exact prefChoice_finiteNonempty hr (s.1 : Set X) s.1.finite_toSet s.2

/-- First-stage preference is complete without any utility representation. -/
theorem jointMenuPreference_complete {R : X × ℝ → X × ℝ → Prop} (hR : Rational R) :
    Complete (JointMenuPreference R) := by
  intro a b
  obtain ⟨x, hx, hmax⟩ := joint_best_exists hR a.1 a.2
  obtain ⟨y, hy, hmax'⟩ := joint_best_exists hR b.1 b.2
  rcases hR.1 (x, a.2) (y, b.2) with h | h
  · exact Or.inl ⟨x, hx, fun z hz => hR.2 _ _ _ h (hmax' z hz)⟩
  · exact Or.inr ⟨y, hy, fun z hz => hR.2 _ _ _ h (hmax z hz)⟩

/-- Transitivity of joint preferences transfers to menu/reward pairs. -/
theorem jointMenuPreference_transitive {R : X × ℝ → X × ℝ → Prop}
    (hR : TransitivePref R) : TransitivePref (JointMenuPreference R) := by
  rintro a b c ⟨x, hx, hxy⟩ ⟨y, hy, hyz⟩
  exact ⟨x, hx, fun z hz => hR _ _ _ (hxy y hy) (hyz z hz)⟩

/-- The induced first-stage preference is rational. -/
theorem jointMenuPreference_rational {R : X × ℝ → X × ℝ → Prop} (hR : Rational R) :
    Rational (JointMenuPreference R) :=
  ⟨jointMenuPreference_complete hR, jointMenuPreference_transitive hR.2⟩

/-- Increasing the available menu at the same reward cannot hurt under stable preferences. -/
theorem jointMenuPreference_subset {R : X × ℝ → X × ℝ → Prop} (hR : Rational R)
    {s t : Menu X} (hst : t.1 ⊆ s.1) (r : ℝ) : JointMenuPreference R (s, r) (t, r) := by
  obtain ⟨x, hx, hmax⟩ := joint_best_exists hR s r
  exact ⟨x, hx, fun y hy => hmax y (hst hy)⟩

/-- Choosing the first menu at a fixed reward implies indifference to its union with the second. -/
theorem jointMenuPreference_union {R : X × ℝ → X × ℝ → Prop} (hR : Rational R)
    {s t : Menu X} {r : ℝ} (hst : JointMenuPreference R (s, r) (t, r)) :
    Indifferent (JointMenuPreference R) (s, r) (menuUnion s t, r) := by
  classical
  constructor
  · obtain ⟨x, hx, hmax⟩ := joint_best_exists hR s r
    obtain ⟨z, hz, hzt⟩ := hst
    refine ⟨x, hx, ?_⟩
    intro y hy
    rcases Finset.mem_union.mp hy with hys | hyt
    · exact hmax y hys
    · exact hR.2 _ _ _ (hmax z hz) (hzt y hyt)
  · exact jointMenuPreference_subset hR Finset.subset_union_left r

/-- More immediate reward strictly improves any fixed menu, even with arbitrary interactions. -/
theorem jointMenuPreference_reward_strict {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) (s : Menu X) {r q : ℝ} (hqr : q < r) :
    Strict (JointMenuPreference R) (s, r) (s, q) := by
  constructor
  · obtain ⟨x, hx, hmax⟩ := joint_best_exists hR s q
    exact ⟨x, hx, fun y hy => hR.2 _ _ _ (hm x r q hqr).1 (hmax y hy)⟩
  · rintro ⟨x, hx, hmax⟩
    exact (hm x r q hqr).2 (hmax x hx)

/-- **§7.3**, p. 155: the two observations involving costly flexibility contradict stability. -/
theorem costly_flexibility_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} {r ε : ℝ}
    (hε : 0 < ε) (hfirst : JointMenuPreference R (s, r) (t, r)) :
    ¬JointMenuPreference R (menuUnion s t, r - ε) (s, r) := by
  intro hsecond
  have hsame := (jointMenuPreference_union hR hfirst).1
  have hstrict := jointMenuPreference_reward_strict hR hm (menuUnion s t)
    (sub_lt_self r hε)
  exact hstrict.2 (jointMenuPreference_transitive hR.2 _ _ _ hsecond hsame)

/-- **§7.3**, pp. 155–156: paying to restrict a future menu contradicts stable joint preference. -/
theorem costly_restriction_joint_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} (hst : t.1 ⊆ s.1)
    {r ε : ℝ} (hε : 0 < ε) : ¬JointMenuPreference R (t, r - ε) (s, r) := by
  intro hchoice
  have hsame := jointMenuPreference_subset hR hst r
  have hstrict := jointMenuPreference_reward_strict hR hm t (sub_lt_self r hε)
  exact hstrict.2 (jointMenuPreference_transitive hR.2 _ _ _ hchoice hsame)

/-- The literal observed choices in two feasible pairs imply the first inconsistency. -/
theorem observed_costly_flexibility_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} {r ε : ℝ} (hε : 0 < ε)
    (hfirst : (s, r) ∈ PrefChoice (JointMenuPreference R) {(s, r), (t, r)})
    (hsecond : (menuUnion s t, r - ε) ∈ PrefChoice (JointMenuPreference R)
      {(menuUnion s t, r - ε), (s, r)}) : False :=
  costly_flexibility_inconsistent hR hm hε (hfirst.2 _ (by simp))
    (hsecond.2 _ (by simp))

/-- Choosing the costly restriction from the literal feasible pair also yields a contradiction. -/
theorem observed_costly_restriction_inconsistent {R : X × ℝ → X × ℝ → Prop}
    (hR : Rational R) (hm : MoreRewardBetter R) {s t : Menu X} (hst : t.1 ⊆ s.1)
    {r ε : ℝ} (hε : 0 < ε)
    (hchoice : (t, r - ε) ∈ PrefChoice (JointMenuPreference R) {(t, r - ε), (s, r)}) :
    False := costly_restriction_joint_inconsistent hR hm hst hε (hchoice.2 _ (by simp))

/-- Reward-only utility witnesses consistency of the primitive joint-preference hypotheses. -/
theorem joint_reward_hypotheses_witness :
    Rational (UtilityPref (fun p : X × ℝ => p.2)) ∧
      MoreRewardBetter (UtilityPref (fun p : X × ℝ => p.2)) := by
  refine ⟨proposition_1_3a _, ?_⟩
  intro x r q hqr
  exact ⟨hqr.le, not_le.mpr hqr⟩

end Kreps.DynamicChoice
