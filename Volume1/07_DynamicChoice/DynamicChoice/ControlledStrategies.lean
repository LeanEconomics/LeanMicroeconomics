/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.TrajectoryPasting

/-!
# Feasible contingent strategies and constructed Bellman equations

Kreps I, Appendix 6, pp. 489–495. At each partial history the decision maker chooses
an admissible probability law for the next observed coordinate. Coordinates may include
both the chosen action and the resulting signal, so action-dependent history is retained.
Feasibility is imposed separately at every history. Pasting is proved from this definition.
-/

namespace Kreps.DynamicChoice

open MeasureTheory ProbabilityTheory Preorder
open scoped NNReal

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)]

/-- A feasible pure contingent plan chooses an admissible probability law at every history. -/
def HistoryStrategy (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1)))) :=
  (t : ℕ) → (h : PartialHistory X t) →
    {μ : Measure (X (t + 1)) // IsProbabilityMeasure μ ∧ μ ∈ F t h}

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Nonempty action sets at every history produce a feasible contingent strategy. -/
theorem historyStrategy_nonempty
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ) : Nonempty (HistoryStrategy F) := by
  classical
  refine ⟨fun t h => ⟨Classical.choose (hF t h), ?_⟩⟩
  exact (Classical.choose_spec (hF t h)).symm

/-- Countable partial histories make every feasible strategy's transition law measurable. -/
noncomputable def strategyKernel
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (σ : HistoryStrategy F) (t : ℕ) : Kernel (PartialHistory X t) (X (t + 1)) where
  toFun := fun h => (σ t h).val
  measurable' := measurable_of_countable _

/-- Feasible strategy kernels are probability kernels by construction. -/
theorem strategyKernel_isMarkov
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (σ : HistoryStrategy F) (t : ℕ) : IsMarkovKernel (strategyKernel F σ t) :=
  ⟨fun h => (σ t h).property.1⟩

attribute [instance] strategyKernel_isMarkov

/-- The feasible controlled environment with all conditional path laws constructed. -/
noncomputable def controlledProblem
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1)))) :
    SignedPathProblem (∀ n, X n) (PartialHistory X) (HistoryStrategy F) :=
  trajectoryProblem (strategyKernel F)

/-- Follow the initial plan through the current action and then the observed continuation. -/
noncomputable def pasteHistoryStrategy
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F) :
    HistoryStrategy F := fun n h =>
  if hn : t + 1 ≤ n then c (frestrictLe₂ hn h) n h else π n h

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Pasting leaves the current transition law unchanged. -/
theorem pasteHistoryStrategy_current
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F)
    (h : PartialHistory X t) : pasteHistoryStrategy F π t c t h = π t h := by
  simp [pasteHistoryStrategy]

omit [∀ n, Countable (X n)] [∀ n, MeasurableSingletonClass (X n)] in
/-- Every extension follows precisely the continuation selected at the observed next history. -/
theorem pasteHistoryStrategy_extension
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F)
    {n : ℕ} (hn : t + 1 ≤ n) (h : PartialHistory X n) (k : PartialHistory X (t + 1))
    (he : frestrictLe₂ hn h = k) : pasteHistoryStrategy F π t c n h = c k n h := by
  simp only [pasteHistoryStrategy, dite_eq_left hn, he]

/-- The pasted strategy induces exactly the selected continuation's infinite-history law. -/
theorem pasteHistoryStrategy_continuation
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (π : HistoryStrategy F) (t : ℕ) (c : PartialHistory X (t + 1) → HistoryStrategy F)
    (k : PartialHistory X (t + 1)) :
    conditionalPathLaw (strategyKernel F (pasteHistoryStrategy F π t c)) (t + 1) k =
      conditionalPathLaw (strategyKernel F (c k)) (t + 1) k := by
  apply conditionalPathLaw_congr_on_extensions
  intro n hn h he
  change (pasteHistoryStrategy F π t c n h).val = (c k n h).val
  rw [pasteHistoryStrategy_extension F π t c hn h k he]

/-- The controlled strategy space is closed under the exact kernel pasting used by Bellman. -/
theorem controlledProblem_pasting
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1)))) :
    KernelPasting (controlledProblem F) := by
  intro π t c
  refine ⟨pasteHistoryStrategy F π t c, ?_⟩
  have hp : (controlledProblem F).path (pasteHistoryStrategy F π t c) (t + 1) =
      continuationKernel (controlledProblem F) t c := by
    ext k : 1
    exact pasteHistoryStrategy_continuation F π t c k
  have hn : (controlledProblem F).next (pasteHistoryStrategy F π t c) t =
      (controlledProblem F).next π t := by
    ext h : 1
    apply partialTrajectory_one_step_congr
    change (pasteHistoryStrategy F π t c t h).val = (π t h).val
    rw [pasteHistoryStrategy_current]
  rw [← (controlledProblem F).tower, hp, hn]

/-- **Proposition A6.1** from primitive feasible transition laws, with no assumed pasting axiom. -/
theorem controlled_bellman
    (F : (t : ℕ) → PartialHistory X t → Set (Measure (X (t + 1))))
    (hF : ∀ t h, ∃ μ ∈ F t h, IsProbabilityMeasure μ)
    {u : (∀ n, X n) → EReal} (hu : Measurable u) (K : ℝ≥0)
    (hb : (∀ ω, -((K : ℝ) : EReal) ≤ u ω) ∨ (∀ ω, u ω ≤ ((K : ℝ) : EReal)))
    (t : ℕ) (h : PartialHistory X t) :
    signedOptimalValue (controlledProblem F) u t h =
      ⨆ π, extendedExpectation ((controlledProblem F).next π t h)
        (signedOptimalValue (controlledProblem F) u (t + 1)) := by
  let : Nonempty (HistoryStrategy F) := historyStrategy_nonempty F hF
  exact bellman_signed (controlledProblem F) (controlledProblem_pasting F) hu K hb t h

end Kreps.DynamicChoice
