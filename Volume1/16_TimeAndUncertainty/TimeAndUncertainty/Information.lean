/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.FinancialMarkets
import Mathlib.Data.Fintype.Quotient

/-!
# Dates, information and contingencies

Kreps I, §16.1, pp. 386–388. A finite information partition is represented by its
indistinguishability equivalence relation. Contingencies retain their date tag, even
when no new information arrives. Refinement defines a unique ancestor at any earlier date.
-/

namespace Kreps.TimeAndUncertainty

variable {Ω : Type*} {T : ℕ}

/-- The three primitive information assumptions of §16.1. -/
structure InformationStructure (Ω : Type*) (T : ℕ) where
  information : Fin (T + 1) → Setoid Ω
  initial : ∀ ω ν, (information 0).r ω ν
  terminal : ∀ ω ν, (information (Fin.last T)).r ω ν ↔ ω = ν
  refines : ∀ s t, s ≤ t → ∀ ω ν, (information t).r ω ν → (information s).r ω ν

/-- A time-stamped contingency, as required by the convention on p. 388. -/
abbrev Contingency (I : InformationStructure Ω T) :=
  (t : Fin (T + 1)) × Quotient (I.information t)

/-- The earlier contingency containing a given later contingency. -/
def ancestor (I : InformationStructure Ω T) {s t : Fin (T + 1)} (hst : s ≤ t) :
    Quotient (I.information t) → Quotient (I.information s) :=
  Quotient.map id (fun ω ν h => I.refines s t hst ω ν h)

/-- Passing to an earlier date sends a state's cell to the earlier cell of that same state. -/
theorem ancestor_mk (I : InformationStructure Ω T) {s t : Fin (T + 1)} (hst : s ≤ t)
    (ω : Ω) : ancestor I hst (Quotient.mk _ ω) = Quotient.mk _ ω := rfl

/-- The ancestor operation composes, so agents never forget information. -/
theorem ancestor_trans (I : InformationStructure Ω T) {r s t : Fin (T + 1)}
    (hrs : r ≤ s) (hst : s ≤ t) (q : Quotient (I.information t)) :
    ancestor I hrs (ancestor I hst q) = ancestor I (hrs.trans hst) q := by
  induction q using Quotient.inductionOn
  rfl

/-- There is only one initial information cell. -/
theorem initial_unique (I : InformationStructure Ω T)
    (x y : Quotient (I.information 0)) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound (I.initial _ _)

/-- Terminal contingencies distinguish precisely the states of nature. -/
def terminalEquiv (I : InformationStructure Ω T) :
    Quotient (I.information (Fin.last T)) ≃ Ω where
  toFun := Quotient.lift id (fun ω ν h => (I.terminal ω ν).mp h)
  invFun := Quotient.mk _
  left_inv q := by induction q using Quotient.inductionOn; rfl
  right_inv _ := rfl

/-- Date tagging prevents an unchanged information cell from merging different dates. -/
theorem contingency_dates_distinct (I : InformationStructure Ω T) {s t : Fin (T + 1)}
    (h : s ≠ t) (x : Quotient (I.information s)) (y : Quotient (I.information t)) :
    (⟨s, x⟩ : Contingency I) ≠ ⟨t, y⟩ := fun he => h (congrArg Sigma.fst he)

/-- The containing cell at an earlier date is unique; the formulation does not choose
representative states as extra economic data. -/
theorem ancestor_unique (I : InformationStructure Ω T) {s t : Fin (T + 1)}
    (hst : s ≤ t) (q : Quotient (I.information t)) :
    ∃! c : Quotient (I.information s),
      ∀ ω, Quotient.mk (I.information t) ω = q → Quotient.mk (I.information s) ω = c := by
  refine ⟨ancestor I hst q, ?_, ?_⟩
  · intro ω hω
    rw [← hω]
    rfl
  · intro c hc
    induction q using Quotient.inductionOn with
    | _ ω => exact (hc ω rfl).symm

end Kreps.TimeAndUncertainty
