/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.SecurityPricing

/-!
# Transfers along the edges of an event tree

Kreps I, complete contingent-claim constructions, pp. 413–414 and Problem 16.6,
p. 433. Local unit transfers can be chained into root-to-node claims. The cash
flows of a buy-and-hold plan are also recorded directly, including its initial cost.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*}

/-- Every contingency descends from the unique initial contingency. -/
theorem root_mem_ancestry (T : EventTree N) (n : N) : T.root ∈ ancestry T n := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      rw [T.root_unique n hp]
      exact self_mem_ancestry T T.root
    | some p =>
      rw [ancestry_step T hp]
      exact List.mem_cons_of_mem _ (ih p (T.earlier n p hp))

open Classical in
/-- A buy-and-hold portfolio is inherited exactly at strict successor contingencies. -/
theorem buyAndHold_inherited (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (s t : S) :
    inherited A (buyAndHold T n s) m t =
      if t = s ∧ StrictDescendant T n m then 1 else 0 := by
  cases hp : T.predecessor m with
  | none =>
    have hm := T.root_unique m hp
    subst m
    simp [inherited, ht, T.root_predecessor, not_strictDescendant_root]
  | some p =>
    simp [inherited, ht, hp, buyAndHold, strictDescendant_step T hp]

variable [Fintype S]

open Classical in
/-- The plan pays its purchase price once and receives its strict-future dividends. -/
theorem buyAndHold_transfer (T : EventTree N) (A : Securities N S)
    (ht : A.predecessor = T.predecessor) (n m : N) (s : S) :
    transfer A (buyAndHold T n s) m =
      (if m = n then -A.price m s else 0) +
        (if StrictDescendant T n m then A.dividend m s else 0) := by
  classical
  have he : ∀ t, A.price m t *
      (inherited A (buyAndHold T n s) m t - buyAndHold T n s m t) =
      -A.price m t * positionChange A (buyAndHold T n s) m t := by
    intro t
    unfold positionChange
    ring
  unfold transfer
  simp_rw [he, buyAndHold_change T A ht, buyAndHold_inherited T A ht]
  by_cases hm : m = n <;> by_cases hd : StrictDescendant T n m <;>
    simp [hm, hd, Finset.sum_add_distrib, ite_and, mul_ite, ite_mul]

/-- Negative-cost unit transfers along every edge generate all negative-cost root claims. -/
theorem root_claims_of_edge_claims [DecidableEq N] (T : EventTree N)
    (M : Submodule ℝ (N → ℝ))
    (he : ∀ n p, T.predecessor n = some p →
      ∃ a : ℝ, a < 0 ∧ Pi.single p a + Pi.single n 1 ∈ M) :
    ∀ n, n ≠ T.root → ∃ a : ℝ, a < 0 ∧ Pi.single T.root a + Pi.single n 1 ∈ M := by
  intro n
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    intro hn
    cases hp : T.predecessor n with
    | none => exact (hn (T.root_unique n hp)).elim
    | some p =>
      obtain ⟨a, ha, ham⟩ := he n p hp
      by_cases hpr : p = T.root
      · exact ⟨a, ha, hpr ▸ ham⟩
      · obtain ⟨b, hb, hbm⟩ := ih p (T.earlier n p hp) hpr
        refine ⟨(-a) * b, mul_neg_of_pos_of_neg (neg_pos.mpr ha) hb, ?_⟩
        have hm := M.add_mem (M.smul_mem (-a) hbm) ham
        have hid : (-a) • ((Pi.single T.root b : N → ℝ) + Pi.single p 1) +
            (Pi.single p a + Pi.single n 1) =
            Pi.single T.root ((-a) * b) + Pi.single n 1 := by
          funext m
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs <;> ring
        rwa [hid] at hm

end Kreps.TimeAndUncertainty
