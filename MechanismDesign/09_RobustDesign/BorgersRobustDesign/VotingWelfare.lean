/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.DominanceOrder
import BorgersRobustDesign.VotingModel

/-!
# Voting revisited: welfare

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 197, 200): the
three welfare functions of the section, in the ranking `RanksAbove` of Definition 10.16.

* Interim and ex post Pareto welfare (Definition 10.15) in the voting model:
  `ranksAbove_interim_iff`, `ranksAbove_expost_iff`.
* `equityWelfare`: ex post equity (Definition 10.21); `ranksAbove_equity_iff`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility)

universe w

variable {ι : Type*} {Θ : ι → Type*} {T : ι → Type w} {S S' : ι → Type*} {C : Type*}

/-- **Definition 10.21** (Börgers, p. 200): ex post equity. The welfare of a candidate is
`equityOf`, the welfare of a lottery over candidates is the expected value. -/
noncomputable def equityWelfare (U : (i : ι) → Θ i → StrictUtility C) :
    WelfareFunction.{w} Θ C Unit :=
  fun _ 𝒯 G τ _ => expect (G.outcome τ) (equityOf fun i => typeUtility U 𝒯 i (τ i))

variable [Fintype ι] [DecidableEq ι] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {M : Mechanism S C} {σ : StrategyProfile T S} {M' : Mechanism S' C} {σ' : StrategyProfile T S'}

/-- Ex post Pareto welfare in the voting model. -/
theorem exPostParetoWelfare_voting (τ : (i : ι) → T i) (i : ι) :
    exPostParetoWelfare (votingUtility U) _ 𝒯 (directOf 𝒯 M σ) τ i =
      expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i (τ i)) := rfl

/-- The ranking by ex post Pareto welfare in the voting model. -/
theorem ranksAbove_expost_iff :
    RanksAbove (exPostParetoWelfare (votingUtility U)) 𝒯 M' σ' M σ ↔
      (∀ τ i, expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i (τ i)) ≤
        expect (M'.outcomeAt σ' τ) (typeUtility U 𝒯 i (τ i))) ∧
      ∃ τ i, expect (M.outcomeAt σ τ) (typeUtility U 𝒯 i (τ i)) <
        expect (M'.outcomeAt σ' τ) (typeUtility U 𝒯 i (τ i)) := by
  unfold RanksAbove Dominates
  refine and_congr_right fun h => exists_congr fun τ => ?_
  rw [Pi.lt_def]
  exact and_iff_right (h τ)

/-- The ranking by interim Pareto welfare in the voting model: no type of any agent loses, and some
type gains. -/
theorem ranksAbove_interim_iff :
    RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 M' σ' M σ ↔
      (∀ i x, interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) ≤
        interimUtility (votingUtility U) 𝒯 M' σ' i x (σ' i x)) ∧
      ∃ i x, interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) <
        interimUtility (votingUtility U) 𝒯 M' σ' i x (σ' i x) := by
  have key : ∀ i x, ∃ τ : (i : ι) → T i, τ i = x := fun i x =>
    ⟨Function.update (fun j => (𝒯.nonempty j).some) i x, Function.update_self _ _ _⟩
  have h1 : (∀ τ, interimParetoWelfare (votingUtility U) _ 𝒯 (directOf 𝒯 M σ) τ ≤
      interimParetoWelfare (votingUtility U) _ 𝒯 (directOf 𝒯 M' σ') τ) ↔
      ∀ i x, interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) ≤
        interimUtility (votingUtility U) 𝒯 M' σ' i x (σ' i x) := by
    constructor
    · intro h i x
      obtain ⟨τ, rfl⟩ := key i x
      have := h τ i
      rwa [interimParetoWelfare_directOf, interimParetoWelfare_directOf] at this
    · intro h τ i
      rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf]
      exact h i (τ i)
  unfold RanksAbove Dominates
  rw [h1]
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    obtain ⟨i, hi⟩ := (Pi.lt_def.1 hτ).2
    rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf] at hi
    exact ⟨i, τ i, hi⟩
  · rintro ⟨i, x, hx⟩
    obtain ⟨τ, rfl⟩ := key i x
    refine ⟨τ, Pi.lt_def.2 ⟨h1.2 h τ, i, ?_⟩⟩
    rwa [interimParetoWelfare_directOf, interimParetoWelfare_directOf]

/-- The ranking by ex post equity. -/
theorem ranksAbove_equity_iff :
    RanksAbove (equityWelfare U) 𝒯 M' σ' M σ ↔
      (∀ τ, expect (M.outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) ≤
        expect (M'.outcomeAt σ' τ) (equityOf fun i => typeUtility U 𝒯 i (τ i))) ∧
      ∃ τ, expect (M.outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) <
        expect (M'.outcomeAt σ' τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) := by
  unfold RanksAbove Dominates
  refine and_congr (forall_congr' fun τ => ⟨fun h => h (), fun h _ => h⟩)
    (exists_congr fun τ => ?_)
  rw [Pi.lt_def]
  exact ⟨fun h => h.2.elim fun _ h => h, fun h => ⟨fun _ => h.le, (), h⟩⟩

end Borgers.RobustDesign
