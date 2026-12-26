/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.Mechanisms
import Mathlib.Analysis.Real.Sqrt

/-!
# Pure and mixed equilibria: an example

Laffont and Martimort, footnote 3 (p. 237): "We focus on pure-strategy equilibria for the sake of
simplicity, but without loss of generality."

For the revelation principle this is correct (`footnote_6_3` in `Mechanisms`). For unique
implementation, Definition 6.5, it is not: a mechanism can have exactly one pure equilibrium, with
the first-best outcome, and also a mixed equilibrium with other outcomes. The example has surplus
`S(q) = 2√q`, cost `q` and three messages for each party. If both use one of the first two messages,
nothing is produced and one party pays 1 to the other, as in matching pennies.

The mechanisms that the book constructs do not have this defect
(`proposition_6_2_mixed` in `NashFirstBest`).
-/

namespace Incentives.NonVerifiability

/-- The mechanism of the example, in the order (output, transfer). The message `none` asks for the
first-best allocation `(1, 1)`; the messages `some b` play matching pennies. -/
noncomputable def penniesMech : TwoPartyMechanism (Option Bool) (Option Bool) (ℝ × ℝ)
  | none, none => (1, 1)
  | none, some _ => (0, -1 / 2)
  | some _, none => (0, 0)
  | some a, some b => (0, if a = b then 1 else -1)

/-- The mixed strategy that uses the two messages `some b` with probability one half each. -/
noncomputable def penniesMix : Option Bool → ℝ
  | none => 0
  | some _ => 1 / 2

/-- The utilities of the example: `S(q) = 2√q`, `C(q) = q`, one state. -/
noncomputable def penniesEnv : Env Unit (ℝ × ℝ) := quasi (fun q _ => 2 * √q) (fun q _ => q)

theorem pennies_nash_iff (i j : Option Bool) :
    IsNash penniesEnv penniesMech () i j ↔ i = none ∧ j = none := by
  constructor
  · rintro ⟨h1, h2⟩
    have a0 := h1 none
    have a1 := h1 (some true)
    have a2 := h1 (some false)
    have b1 := h2 (some true)
    have b2 := h2 (some false)
    rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;>
      simp [penniesEnv, penniesMech, quasi] at a0 a1 a2 b1 b2 ⊢ <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> rcases k with _ | _ | _ <;>
      simp [penniesEnv, penniesMech, quasi] <;> linarith

theorem pennies_mixedNash : IsMixedNash penniesEnv penniesMech () penniesMix penniesMix := by
  have hw : penniesMix ∈ weights (Option Bool) := by
    refine ⟨fun i => ?_, ?_⟩
    · rcases i with _ | _ <;> simp [penniesMix]
    · simp [penniesMix, Fintype.sum_option]
  refine ⟨hw, hw, fun k => ?_, fun k => ?_⟩ <;> rcases k with _ | _ | _ <;>
    (simp [mixedValue, penniesMix, penniesEnv, penniesMech, quasi, Fintype.sum_option]
     try linarith)

/-- **Footnote 3** (Laffont-Martimort, p. 237): for unique implementation the restriction to pure
strategies is not without loss of generality. The mechanism `penniesMech` uniquely implements the
first-best allocation `q = 1`, `t = 1` in the sense of Definition 6.5, but it also has a mixed
equilibrium in which nothing is ever produced. -/
theorem footnote_6_3_unique_printed_false :
    (∀ q, 0 ≤ q → 2 * √q - q ≤ 2 * √1 - 1) ∧
      UniquelyImplements penniesEnv penniesMech (fun _ => (1, 1)) ∧
      IsMixedNash penniesEnv penniesMech () penniesMix penniesMix ∧
      ∀ i j, 0 < penniesMix i → 0 < penniesMix j → (penniesMech i j).1 = 0 := by
  refine ⟨fun q hq => ?_, fun _ => ⟨none, none, (pennies_nash_iff _ _).2 ⟨rfl, rfl⟩, rfl,
    fun i j h => (pennies_nash_iff i j).1 h⟩, pennies_mixedNash, fun i j hi hj => ?_⟩
  · rw [Real.sqrt_one]
    linarith [Real.sq_sqrt hq, sq_nonneg (√q - 1)]
  · rcases i with _ | _ <;> rcases j with _ | _ <;> simp [penniesMix, penniesMech] at hi hj ⊢

end Incentives.NonVerifiability
