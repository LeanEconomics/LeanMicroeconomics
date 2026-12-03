/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.InformationTree
import Mathlib.Data.Setoid.Basic

/-!
# The literal information tree of Figure 16.1

Kreps I, Figure 16.1, p. 388. States are indexed from zero here, so index three is
the printed state ω₄. Every row specifies the least state index in each information
cell. The five rows retain dates even when the cells do not change.
-/

namespace Kreps.TimeAndUncertainty

/-- Figure 16.1's five information partitions, read from the sixteen ordered leaves. -/
def figure16Cell : Fin 5 → Fin 16 → Fin 16 :=
  ![fun _ => 0,
    ![0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 11, 11, 11, 11, 11],
    ![0, 0, 0, 3, 3, 5, 5, 5, 8, 8, 8, 11, 11, 11, 11, 11],
    ![0, 0, 0, 3, 3, 5, 6, 6, 8, 8, 8, 11, 12, 13, 13, 13],
    id]

/-- The literal partitions satisfy initial ignorance, terminal revelation and no forgetting. -/
def figure16Information : InformationStructure (Fin 16) 4 where
  information t := Setoid.ker (figure16Cell t)
  initial := fun _ _ => rfl
  terminal := fun _ _ => Iff.rfl
  refines := by
    change ∀ (s t : Fin 5), s ≤ t → ∀ ω ν,
      figure16Cell t ω = figure16Cell t ν → figure16Cell s ω = figure16Cell s ν
    decide

/-- Decidable membership in the literal finite information cells. -/
@[instance_reducible, instance]
def figure16_decidable (t : Fin 5) : DecidableRel (figure16Information.information t).r :=
  fun ω ν => inferInstanceAs (Decidable (figure16Cell t ω = figure16Cell t ν))

/-- The drawing is an instance of the same event-tree primitives as the general pricing proof. -/
def figure16Tree : EventTree (Contingency figure16Information) :=
  informationEventTree figure16Information 0

/-- The five dates contain exactly 1, 3, 5, 8 and 16 contingencies. -/
theorem figure16_cell_counts (t : Fin 5) :
    Fintype.card (Quotient (figure16Information.information t)) = ![1, 3, 5, 8, 16] t := by
  trans Fintype.card (Set.range (figure16Cell t))
  · exact Fintype.card_congr (Setoid.quotientKerEquivRange (figure16Cell t))
  · fin_cases t <;> decide

/-- The source's total of thirty-three nodes counts the actual date-tagged quotient cells. -/
theorem figure16_node_count : Fintype.card (Contingency figure16Information) = 33 := by
  rw [Fintype.card_sigma]
  simp_rw [figure16_cell_counts]
  decide

/-- The printed ω₄ history: no new information between dates two and three. -/
theorem figure16_omega4_history :
    (fun t => figure16Cell t 3) = ![0, 0, 3, 3, 3] ∧
      (∀ ω, figure16Cell 2 ω = figure16Cell 2 3 ↔ ω = 3 ∨ ω = 4) ∧
      (∀ ω, figure16Cell 3 ω = figure16Cell 3 3 ↔ ω = 3 ∨ ω = 4) := by
  decide

end Kreps.TimeAndUncertainty
