/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.Information

/-!
# Finite event trees and ancestral holdings

Kreps I, §16.1 and Lemma 16.11, pp. 386–388 and 411–412. The primitive tree data
consist of the root, immediate predecessor, and a decreasing date rank. Acyclicity and
ancestral decompositions are proved from these data, not assumed as pricing identities.
-/

namespace Kreps.TimeAndUncertainty

variable {N : Type*}

/-- The immediate-predecessor representation of a finite information tree. -/
structure EventTree (N : Type*) where
  root : N
  predecessor : N → Option N
  date : N → ℕ
  root_predecessor : predecessor root = none
  root_unique : ∀ n, predecessor n = none → n = root
  earlier : ∀ n p, predecessor n = some p → date p < date n

/-- A node's ancestry, ordered from that node back to the root. -/
def ancestry (T : EventTree N) (n : N) : List N :=
  n :: (match _h : T.predecessor n with
    | none => []
    | some p => ancestry T p)
termination_by T.date n
decreasing_by exact T.earlier n p _h

/-- At the root, the ancestry consists solely of the root. -/
theorem ancestry_root (T : EventTree N) : ancestry T T.root = [T.root] := by
  rw [ancestry, T.root_predecessor]

/-- At a nonroot node, ancestry consists of that node and its predecessor's ancestry. -/
theorem ancestry_step (T : EventTree N) {n p : N} (h : T.predecessor n = some p) :
    ancestry T n = n :: ancestry T p := by
  rw [ancestry, h]

/-- Every ancestor has date no later than its descendant. -/
theorem ancestor_date_le (T : EventTree N) {n m : N} (h : m ∈ ancestry T n) :
    T.date m ≤ T.date n := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    cases hp : T.predecessor n with
    | none =>
      have hn := T.root_unique n hp
      subst n
      have hm : m = T.root := by simpa [ancestry_root] using h
      rw [hm]
    | some p =>
      rw [ancestry_step T hp, List.mem_cons] at h
      rcases h with he | hm
      · subst m
        exact le_rfl
      · exact (ih p (T.earlier n p hp) hm).trans (T.earlier n p hp).le

/-- No node can occur in its predecessor's ancestry. -/
theorem not_mem_predecessor_ancestry (T : EventTree N) {n p : N}
    (h : T.predecessor n = some p) : n ∉ ancestry T p := by
  intro hn
  exact (not_le_of_gt (T.earlier n p h)) (ancestor_date_le T hn)

/-- A node's ancestry never repeats a contingency. -/
theorem ancestry_nodup (T : EventTree N) (n : N) : (ancestry T n).Nodup := by
  induction n using (measure T.date).wf.induction with
  | h n ih =>
    rw [ancestry]
    cases hp : T.predecessor n with
    | none => simp
    | some p =>
      exact List.nodup_cons.mpr ⟨not_mem_predecessor_ancestry T hp, ih p (T.earlier n p hp)⟩

/-- Every node is in its own ancestry. -/
theorem self_mem_ancestry (T : EventTree N) (n : N) : n ∈ ancestry T n := by
  rw [ancestry]
  exact List.mem_cons_self

/-- Strict descendants are the successor contingencies appearing in formula (16.4). -/
def StrictDescendant (T : EventTree N) (n m : N) : Prop := n ∈ ancestry T m ∧ n ≠ m

/-- Strict ancestry at a node is precisely ancestry at its immediate predecessor. -/
theorem strictDescendant_step (T : EventTree N) {m p : N}
    (h : T.predecessor m = some p) (n : N) :
    StrictDescendant T n m ↔ n ∈ ancestry T p := by
  rw [StrictDescendant, ancestry_step T h, List.mem_cons]
  constructor
  · rintro ⟨he | hm, hn⟩
    · exact (hn he).elim
    · exact hm
  · intro hn
    refine ⟨Or.inr hn, ?_⟩
    rintro rfl
    exact not_mem_predecessor_ancestry T h hn

/-- There are no strict ancestors of a root. -/
theorem not_strictDescendant_root (T : EventTree N) (n : N) :
    ¬ StrictDescendant T n T.root := by
  simp [StrictDescendant, ancestry_root]

end Kreps.TimeAndUncertainty
