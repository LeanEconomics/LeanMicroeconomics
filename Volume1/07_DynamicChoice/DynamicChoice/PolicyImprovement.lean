/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.SignedOptimality
import DynamicChoice.AlmostSureConvergence

/-!
# Almost-sure transience and signed policy improvement

Kreps I, Definition A6.9 and Proposition A6.10, pp. 517–518. The definitions retain
the book's strategy-specific full-probability qualification. The theorems below
require a global upper bound for upper transience, or a global lower bound for
lower transience. These are explicit repairs: the source's bound on the limiting
utility only on the strategy's full-probability set does not bound its envelopes.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} {H : ℕ → Type*} {P : Type*}
  [MeasurableSpace Ω] [∀ t, MeasurableSpace (H t)]
  [∀ t, Countable (H t)] [∀ t, MeasurableSingletonClass (H t)]

/-- Definition A6.9: upper envelopes converge on a strategy-specific full-probability set. -/
def UpperTransient (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ t h, ∃ K : ℝ≥0, ∀ᵐ ω ∂D.path σ t h,
    u ω ≤ ((K : ℝ) : EReal) ∧
      Tendsto (fun n => upperHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω))

/-- Definition A6.9: lower envelopes converge on a strategy-specific full-probability set. -/
def LowerTransient (D : SignedPathProblem Ω H P) (u : Ω → EReal) (σ : P) : Prop :=
  ∀ t h, ∃ K : ℝ≥0, ∀ᵐ ω ∂D.path σ t h,
    -((K : ℝ) : EReal) ≤ u ω ∧
      Tendsto (fun n => lowerHistoryEnvelope D.record u n ω) atTop (𝓝 (u ω))

/-- One-step improvement iterates through every finite block of deviations. -/
theorem signed_improvement_iterates (D : SignedPathProblem Ω H P) (π : P)
    (v : (t : ℕ) → H t → EReal) (K : ℝ≥0)
    (hb : (∀ t h, -((K : ℝ) : EReal) ≤ v t h) ∨ (∀ t h, v t h ≤ ((K : ℝ) : EReal)))
    (hc : ∀ t h, v t h ≤ extendedExpectation (D.next π t h) (v (t + 1)))
    (n t : ℕ) (h : H t) :
    v t h ≤ extendedExpectation (D.path π t h) (fun ω => v (t + n) (D.history (t + n) ω)) := by
  induction n generalizing t h with
  | zero => exact (observed_expectation D π t h (v t)).ge
  | succ n ih =>
      let f : Ω → EReal := fun ω => v (t + (n + 1)) (D.history (t + (n + 1)) ω)
      have hm : Measurable f := (measurable_of_countable _).comp (D.history_measurable _)
      have ht : extendedExpectation ((D.path π (t + 1) ∘ₖ D.next π t) h) f =
          extendedExpectation (D.next π t h) (fun k =>
            extendedExpectation (D.path π (t + 1) k) f) := by
        rcases hb with hl | hu
        · exact extendedExpectation_comp_lower _ _ _ hm K (fun ω => hl _ _)
        · exact extendedExpectation_comp_upper _ _ _ hm K (fun ω => hu _ _)
      rw [D.tower] at ht
      rw [ht]
      apply le_trans (hc t h) (extendedExpectation_mono _ ?_)
      intro k
      have he : f = fun ω => v ((t + 1) + n) (D.history ((t + 1) + n) ω) :=
        congrArg (fun m => fun ω => v m (D.history m ω)) (by omega)
      rw [he]
      exact ih (t + 1) k

/-- A6.10(a), with a global upper utility bound supporting reverse monotone convergence. -/
theorem proposition_A6_10a_of_upper_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal)) {σ π : P} (ht : UpperTransient D u π)
    (hi : ∀ t h, signedPathValue D u σ t h ≤
      extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)))
    (t : ℕ) (h : H t) : signedPathValue D u σ t h ≤ signedPathValue D u π t h := by
  have hv : ∀ s k, signedPathValue D u σ s k ≤ ((K : ℝ) : EReal) := by
    intro s k
    have hp := extendedExpectation_mono (D.path σ s k) hb
    simpa only [signedPathValue, extendedExpectation_const] using hp
  obtain ⟨_, htr⟩ := ht t h
  have hlim := extendedExpectation_tendsto_antitone_ae (D.path π t h)
    (fun n => upperEnvelope_measurable D u (t + n)) hu K
    (fun n ω => upperHistoryEnvelope_le D.record u hb (t + n) ω) hb
    (fun ω i j hij => upperHistoryEnvelope_antitone D.record hh u ω
      (Nat.add_le_add_left hij t)) (htr.mono fun ω hω => by
        simpa only [Function.comp_def, Nat.add_comm] using
          hω.2.comp (tendsto_add_atTop_nat t))
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  exact (signed_improvement_iterates D π (signedPathValue D u σ) K (Or.inr hv)
    hi n t h).trans (extendedExpectation_mono _ fun ω =>
      signedPathValue_le_upperEnvelope D u σ (t + n) ω)

/-- A6.10(b), with a global lower utility bound supporting monotone convergence. -/
theorem proposition_A6_10b_of_lower_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω) {σ π : P} (ht : LowerTransient D u π)
    (hi : ∀ t h, extendedExpectation (D.next π t h) (signedPathValue D u σ (t + 1)) ≤
      signedPathValue D u σ t h)
    (t : ℕ) (h : H t) : signedPathValue D u π t h ≤ signedPathValue D u σ t h := by
  have hv : ∀ s k, -((K : ℝ) : EReal) ≤ signedPathValue D u σ s k := by
    intro s k
    have hp := extendedExpectation_mono (D.path σ s k) hb
    simpa only [signedPathValue, ← EReal.coe_neg, extendedExpectation_const] using hp
  obtain ⟨_, htr⟩ := ht t h
  have hlim := extendedExpectation_tendsto_monotone_ae (D.path π t h)
    (fun n => lowerEnvelope_measurable D u (t + n)) hu K
    (fun _ _ => le_iInf fun η => le_iInf fun _ => hb η) hb
    (fun ω i j hij => lowerHistoryEnvelope_monotone D.record hh u ω
      (Nat.add_le_add_left hij t)) (htr.mono fun ω hω => by
        simpa only [Function.comp_def, Nat.add_comm] using
          hω.2.comp (tendsto_add_atTop_nat t))
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  exact (extendedExpectation_mono _ fun ω =>
    lowerEnvelope_le_signedPathValue D u σ (t + n) ω).trans
      (signed_no_improvement_iterates D π (signedPathValue D u σ) K (Or.inl hv) hi n t h)

/-- A6.10(c), under the same global lower bound, compares every lower-transient alternative. -/
theorem proposition_A6_10c_of_lower_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, -((K : ℝ) : EReal) ≤ u ω) {σ π : P} (hσ : SignedUnimprovable D u σ)
    (ht : LowerTransient D u π) (t : ℕ) (h : H t) :
    signedPathValue D u π t h ≤ signedPathValue D u σ t h :=
  proposition_A6_10b_of_lower_bound D hh hu K hb ht (hσ π) t h

/-- A6.10(d), with a global upper bound: conserving upper-transient strategies are optimal. -/
theorem proposition_A6_10d_of_upper_bound (D : SignedPathProblem Ω H P)
    (hh : HistoryRefines D.record) {u : Ω → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : ∀ ω, u ω ≤ ((K : ℝ) : EReal)) {σ : P} (ht : UpperTransient D u σ)
    (hσ : SignedConserving D u σ) (t : ℕ) (h : H t) :
    signedPathValue D u σ t h = signedOptimalValue D u t h := by
  have hv : ∀ s k, signedOptimalValue D u s k ≤ ((K : ℝ) : EReal) := by
    intro s k
    apply iSup_le
    intro π
    have hp := extendedExpectation_mono (D.path π s k) hb
    simpa only [signedPathValue, extendedExpectation_const] using hp
  obtain ⟨_, htr⟩ := ht t h
  have hlim := extendedExpectation_tendsto_antitone_ae (D.path σ t h)
    (fun n => upperEnvelope_measurable D u (t + n)) hu K
    (fun n ω => upperHistoryEnvelope_le D.record u hb (t + n) ω) hb
    (fun ω i j hij => upperHistoryEnvelope_antitone D.record hh u ω
      (Nat.add_le_add_left hij t)) (htr.mono fun ω hω => by
        simpa only [Function.comp_def, Nat.add_comm] using
          hω.2.comp (tendsto_add_atTop_nat t))
  apply le_antisymm (le_iSup (fun π => signedPathValue D u π t h) σ)
  change signedOptimalValue D u t h ≤ extendedExpectation (D.path σ t h) u
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  rw [signed_conservation_iterates D σ (signedOptimalValue D u) K (Or.inr hv) hσ n t h]
  exact extendedExpectation_mono _ fun ω =>
    iSup_le fun π => signedPathValue_le_upperEnvelope D u π (t + n) ω

end Kreps.DynamicChoice
