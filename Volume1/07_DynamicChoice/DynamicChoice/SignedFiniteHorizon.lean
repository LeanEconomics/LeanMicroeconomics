/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedOptimality

/-!
# Signed finite-horizon verification

Kreps I, Proposition A6.5, p. 497. Once the terminal history determines utility,
conservation and unimprovability both imply optimality. Only one finite uniform
utility bound is required, and terminal utility can have an infinite value on the
other side. The proof uses finite iteration, without an infinite-horizon limit assumption.
-/

namespace Kreps.DynamicChoice

open MeasureTheory
open scoped NNReal

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- A uniform one-sided path-utility bound passes to every conditional strategy value. -/
theorem signedPathValues_one_sided_bound (D : SignedPathProblem Ω H P)
    (u : Ω → EReal) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal))) :
    (∀ σ t h, -((K : ℝ) : EReal) ≤ signedPathValue D u σ t h) ∨
      (∀ σ t h, signedPathValue D u σ t h ≤ ((K : ℝ) : EReal)) := by
  rcases hb with hl | hu
  · left
    intro σ t h
    have hv := extendedExpectation_mono (D.path σ t h) hl
    simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hv
  · right
    intro σ t h
    have hv := extendedExpectation_mono (D.path σ t h) hu
    simpa only [signedPathValue, extendedExpectation_const] using hv

omit [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)] in
/-- Once utility is determined, all strategies have the same terminal-history value. -/
theorem signed_terminal_value (D : SignedPathProblem Ω H P) (u : Ω → EReal)
    (T : ℕ) (terminal : H T → EReal) (hu : ∀ ω, u ω = terminal (D.history T ω))
    (σ : P) (h : H T) : signedPathValue D u σ T h = terminal h := by
  have he : u = fun ω => terminal (D.history T ω) := funext hu
  rw [he]
  exact observed_expectation D σ T h terminal

/-- **Proposition A6.5**: a conserving signed strategy is optimal before the terminal date. -/
theorem signed_conserving_optimal_finite (D : SignedPathProblem Ω H P)
    (u : Ω → EReal) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (T : ℕ) (terminal : H T → EReal) (hu : ∀ ω, u ω = terminal (D.history T ω))
    {σ : P} (hσ : SignedConserving D u σ) {t : ℕ} (ht : t ≤ T) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  let : Nonempty P := ⟨σ⟩
  have hv : (∀ s k, -((K : ℝ) : EReal) ≤ signedOptimalValue D u s k) ∨
      (∀ s k, signedOptimalValue D u s k ≤ ((K : ℝ) : EReal)) := by
    rcases signedPathValues_one_sided_bound D u K hb with hl | hu'
    · exact Or.inl fun s k => (hl σ s k).trans (le_iSup (fun π => signedPathValue D u π s k) σ)
    · exact Or.inr fun s k => iSup_le fun π => hu' π s k
  have hT : signedOptimalValue D u T = terminal := by
    funext k
    simp only [signedOptimalValue, signed_terminal_value D u T terminal hu, iSup_const]
  have hi := signed_conservation_iterates D σ (signedOptimalValue D u) K hv hσ (T - t) t h
  rw [Nat.add_sub_of_le ht, hT] at hi
  have he : u = fun ω => terminal (D.history T ω) := funext hu
  unfold signedPathValue
  nth_rw 1 [he]
  exact hi.symm

/-- **Proposition A6.5**: an unimprovable signed strategy is optimal before the terminal date. -/
theorem signed_unimprovable_optimal_finite (D : SignedPathProblem Ω H P)
    (u : Ω → EReal) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (T : ℕ) (terminal : H T → EReal) (hu : ∀ ω, u ω = terminal (D.history T ω))
    {σ : P} (hσ : SignedUnimprovable D u σ) {t : ℕ} (ht : t ≤ T) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : (∀ s k, -((K : ℝ) : EReal) ≤ signedPathValue D u σ s k) ∨
      (∀ s k, signedPathValue D u σ s k ≤ ((K : ℝ) : EReal)) := by
    rcases signedPathValues_one_sided_bound D u K hb with hl | hu'
    · exact Or.inl (hl σ)
    · exact Or.inr (hu' σ)
  have hT : signedPathValue D u σ T = terminal :=
    funext (signed_terminal_value D u T terminal hu σ)
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  apply iSup_le
  intro π
  have hi := signed_no_improvement_iterates D π (signedPathValue D u σ) K hv (hσ π) (T - t) t h
  rw [Nat.add_sub_of_le ht, hT] at hi
  have he : u = fun ω => terminal (D.history T ω) := funext hu
  change extendedExpectation (D.path π t h) u ≤ _
  nth_rw 1 [he]
  exact hi

end Kreps.DynamicChoice
