/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.EventTree

/-!
# From information partitions to a predecessor tree

Kreps I, §16.1, pp. 386–388. The tree used in the security-pricing proofs is built
from the primitive refining information partitions. No descendant or pricing identities
are imposed as extra axioms on the information structure.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- The preceding date, available for each positive date. -/
def precedingDate (t : Fin (T + 1)) : Fin (T + 1) :=
  ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩

/-- The preceding date is weakly earlier, including the convention at date0. -/
theorem precedingDate_le (t : Fin (T + 1)) : precedingDate t ≤ t := Nat.sub_le _ _

/-- At a positive date, the preceding date is strictly earlier. -/
theorem precedingDate_lt {t : Fin (T + 1)} (h : 0 < t.val) : precedingDate t < t := by
  change t.val - 1 < t.val
  omega

/-- The unique immediate predecessor obtained by passing to the preceding information cell. -/
def informationPredecessor (I : InformationStructure Ω T) (f : Contingency I) :
    Option (Contingency I) :=
  if 0 < f.1.val then
    some ⟨precedingDate f.1, ancestor I (precedingDate_le f.1) f.2⟩
  else none

/-- A date0 contingency has no predecessor. -/
theorem informationPredecessor_root (I : InformationStructure Ω T) (ω : Ω) :
    informationPredecessor I ⟨0, Quotient.mk _ ω⟩ = none := by
  simp [informationPredecessor]

/-- Every contingency with no predecessor is the unique initial information cell. -/
theorem informationPredecessor_none (I : InformationStructure Ω T) (ω : Ω)
    (f : Contingency I) (h : informationPredecessor I f = none) :
    f = ⟨0, Quotient.mk _ ω⟩ := by
  rcases f with ⟨t, q⟩
  have ht : t = 0 := by
    by_contra ht
    have hp : 0 < t.val := by
      have : t.val ≠ 0 := fun he => ht (Fin.ext he)
      omega
    simp [informationPredecessor, hp] at h
  subst t
  congr 1
  exact initial_unique I q (Quotient.mk _ ω)

/-- The predecessor constructed from information partitions has strictly smaller date. -/
theorem informationPredecessor_earlier (I : InformationStructure Ω T)
    (f g : Contingency I) (h : informationPredecessor I f = some g) : g.1.val < f.1.val := by
  unfold informationPredecessor at h
  split_ifs at h with hp
  · have he := Option.some.inj h
    rw [← he]
    exact precedingDate_lt hp

/-- The book's information partitions produce the exact event-tree primitives used in
Lemma 16.11. The arbitrary state chooses a representative of the unique root cell only. -/
def informationEventTree (I : InformationStructure Ω T) (ω : Ω) : EventTree (Contingency I) where
  root := ⟨0, Quotient.mk _ ω⟩
  predecessor := informationPredecessor I
  date := fun f => f.1.val
  root_predecessor := informationPredecessor_root I ω
  root_unique := informationPredecessor_none I ω
  earlier := informationPredecessor_earlier I

/-- The root information contingency does not depend on which state represents its cell. -/
theorem informationEventTree_root_independent (I : InformationStructure Ω T) (ω ν : Ω) :
    (informationEventTree I ω).root = (informationEventTree I ν).root := by
  change (⟨0, Quotient.mk _ ω⟩ : Contingency I) = ⟨0, Quotient.mk _ ν⟩
  congr 1
  exact initial_unique I _ _

/-- Finite states and a finite time horizon yield a finite contingent-commodity index set. -/
theorem contingency_finite [Finite Ω] (I : InformationStructure Ω T) : Finite (Contingency I) := by
  infer_instance

end Kreps.TimeAndUncertainty
