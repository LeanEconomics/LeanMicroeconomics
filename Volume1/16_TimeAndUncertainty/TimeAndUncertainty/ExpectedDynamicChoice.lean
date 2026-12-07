/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ExpectedUtility
import TimeAndUncertainty.HypotheticalPreferences

/-!
# Realized-state choice under expected utility

Kreps I, p. 402. At a terminal contingency, changing its consumption changes
expected utility only through that state's realized path. Unrealized consumption
cannot reverse the conditional ranking. The literal square-root example violates
this property, even allowing distinct arbitrary path utilities for its two states.
-/

namespace Kreps.TimeAndUncertainty

open scoped BigOperators

variable {Ω K : Type*} {T : ℕ}

/-- The information cell at the last date contains just its realized state. -/
theorem terminal_inCell_iff (I : InformationStructure Ω T) (ω ν : Ω) :
    InCell I (stateContingency I ω (Fin.last T)) ν ↔ ν = ω := by
  constructor
  · intro he
    change (⟨Fin.last T, Quotient.mk _ ν⟩ : Contingency I) =
      ⟨Fin.last T, Quotient.mk _ ω⟩ at he
    have hq : Quotient.mk (I.information (Fin.last T)) ν = Quotient.mk _ ω :=
      eq_of_heq (Sigma.mk.inj he).2
    exact (I.terminal ν ω).mp (Quotient.exact hq)
  · rintro rfl
    rfl

variable [Fintype Ω]

/-- A terminal consumption replacement changes only the realized state's expected-utility term. -/
theorem expected_terminal_replacement (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x : Contingency I → K → ℝ)
    (ω : Ω) (v : K → ℝ) :
    expectedUtility I p U (replaceContingency I x (stateContingency I ω (Fin.last T)) v) -
      expectedUtility I p U x =
      p ω * (U (Function.update (statePath I x ω) (Fin.last T) v) - U (statePath I x ω)) := by
  classical
  simp only [expectedUtility, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ω]
  · have hc : InCell I (stateContingency I ω (Fin.last T)) ω := rfl
    simp only [statePath_replaceContingency, hc, ite_true]
    change p ω * U (Function.update (statePath I x ω) (Fin.last T) v) -
      p ω * U (statePath I x ω) = _
    ring
  · intro ν _ hν
    simp [statePath_replaceContingency, terminal_inCell_iff, hν]
  · simp

/-- With positive state probability, conditional ranking is exactly realized path ranking. -/
theorem expected_terminal_ranking (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x : Contingency I → K → ℝ)
    (ω : Ω) (v : K → ℝ) (hp : 0 < p ω) :
    expectedUtility I p U x <
      expectedUtility I p U (replaceContingency I x (stateContingency I ω (Fin.last T)) v) ↔
      U (statePath I x ω) < U (Function.update (statePath I x ω) (Fin.last T) v) := by
  rw [← sub_pos, expected_terminal_replacement, mul_pos_iff_of_pos_left hp, sub_pos]

/-- In expected utility, changing unrealized parts of a plan cannot change the realized gain. -/
theorem expected_terminal_gain_independent (I : InformationStructure Ω T) (p : Ω → ℝ)
    (U : (Fin (T + 1) → K → ℝ) → ℝ) (x y : Contingency I → K → ℝ)
    (ω : Ω) (v : K → ℝ) (hxy : statePath I x ω = statePath I y ω) :
    expectedUtility I p U (replaceContingency I x (stateContingency I ω (Fin.last T)) v) -
      expectedUtility I p U x =
      expectedUtility I p U (replaceContingency I y (stateContingency I ω (Fin.last T)) v) -
        expectedUtility I p U y := by
  rw [expected_terminal_replacement, expected_terminal_replacement, hxy]

/-- Additive state-path utilities, permitting arbitrary distinct utilities in the two states. -/
noncomputable def additivePathUtility (F G : (Fin 4 → ℝ) → ℝ) (x : Fin 6 → ℝ) : ℝ :=
  F ![x 0, x 1, x 2, x 3] + G ![x 0, x 1, x 4, x 5]

/-- The literal hypothetical-preference ranking has no additive state-path representation,
even after an arbitrary increasing transformation of utility. Expected utility is a special case. -/
theorem hypothetical_not_additive_paths :
    ¬ ∃ F G : (Fin 4 → ℝ) → ℝ,
      ∀ x y : Fin 6 → ℝ, x ∈ Set.Ici 0 → y ∈ Set.Ici 0 →
        (hypotheticalUtility x ≤ hypotheticalUtility y ↔
          additivePathUtility F G x ≤ additivePathUtility F G y) := by
  rintro ⟨F, G, h⟩
  have hn : ∀ a : ℝ, 0 ≤ a → (![0, 0, 0, 1, a, 0] : Fin 6 → ℝ) ∈ Set.Ici 0 ∧
      (![0, 0, 2, 0, a, 0] : Fin 6 → ℝ) ∈ Set.Ici 0 := by
    intro a ha
    constructor <;> intro i <;> fin_cases i <;> simp [ha]
  have h1 : additivePathUtility F G ![0, 0, 0, 1, 0, 0] <
      additivePathUtility F G ![0, 0, 2, 0, 0, 0] := by
    apply lt_of_not_ge
    intro he
    exact (not_le_of_gt hypothetical_preference_reversal.1)
      ((h _ _ (hn 0 le_rfl).2 (hn 0 le_rfl).1).mpr he)
  have h2 : additivePathUtility F G ![0, 0, 2, 0, 8, 0] <
      additivePathUtility F G ![0, 0, 0, 1, 8, 0] := by
    apply lt_of_not_ge
    intro he
    exact (not_le_of_gt hypothetical_preference_reversal.2)
      ((h _ _ (hn 8 (by norm_num)).1 (hn 8 (by norm_num)).2).mpr he)
  simp [additivePathUtility] at h1 h2
  linarith

end Kreps.TimeAndUncertainty
