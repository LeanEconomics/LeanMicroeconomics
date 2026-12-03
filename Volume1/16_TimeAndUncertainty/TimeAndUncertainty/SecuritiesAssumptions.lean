/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.RollingClaims

/-!
# Assumption 16.5 and concrete claim structures

Kreps I, Assumption 16.5 and the contingent-claim examples, pp. 403–404. The
ex-dividend convention is already part of `transfer`. The remaining restrictions
are nonnegative dividends, no trading at terminal contingencies and earlier trading
before every nonzero payout. Terminal means having no strict future contingency;
on the book's finite information trees these are exactly the final-date nodes.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*}

/-- Assumption 16.5 on an event tree, retaining the already implemented ex-dividend convention. -/
def BookSecurities (T : EventTree N) (A : Securities N S) : Prop :=
  A.predecessor = T.predecessor ∧ (∀ n s, 0 ≤ A.dividend n s) ∧
    (∀ n s, A.trades n s → ∃ m, StrictDescendant T n m) ∧
    (∀ n s, A.dividend n s ≠ 0 → ∃ m, StrictDescendant T m n ∧ A.trades m s)

/-- A nonzero root dividend is excluded by the required earlier trading opportunity. -/
theorem bookSecurities_root_dividend {T : EventTree N} {A : Securities N S}
    (h : BookSecurities T A) (s : S) : A.dividend T.root s = 0 := by
  by_contra hn
  obtain ⟨m, hm, _⟩ := h.2.2.2 T.root s hn
  exact not_strictDescendant_root T m hm

/-- Full contingent claims satisfy every restriction in Assumption 16.5. -/
theorem fullClaims_bookSecurities (T : EventTree (Option N)) (hr : T.root = none)
    (q : N → ℝ) : BookSecurities T (fullClaims T q) := by
  classical
  have hs : ∀ s : N, StrictDescendant T none (some s) := by
    intro s
    exact ⟨hr ▸ root_mem_ancestry T (some s), by simp⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [fullClaims]
    split_ifs <;> norm_num
  · intro n s hn
    change n = none at hn
    subst n
    exact ⟨some s, hs s⟩
  · intro n s hn
    have he : n = some s := by
      by_contra he
      simp [fullClaims, he] at hn
    subst n
    exact ⟨none, hs s, rfl⟩

/-- Rolling claims satisfy every restriction in Assumption 16.5. -/
theorem rollingClaims_bookSecurities (T : EventTree (Option N)) (hr : T.root = none)
    (q : N → ℝ) : BookSecurities T (rollingClaims T q) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    simp only [rollingClaims]
    split_ifs <;> norm_num
  · intro n s hn
    change T.predecessor (some s) = some n at hn
    exact ⟨some s, (strictDescendant_step T hn n).mpr (self_mem_ancestry T n)⟩
  · intro n s hn
    have he : n = some s := by
      by_contra he
      simp [rollingClaims, he] at hn
    subst n
    obtain ⟨p, hp⟩ := fullClaims_predecessor T hr s
    exact ⟨p, (strictDescendant_step T hp p).mpr (self_mem_ancestry T p), hp⟩

end Kreps.TimeAndUncertainty
