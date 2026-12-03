/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.ClassicalDemand.IntegrabilityBasic

/-!
Attributed local copy of
  Volume1/10_ExpenditureMinimization/ExpenditureMinimization/CandidateExpenditure.lean
at commit 5fcb2da. Only namespaces, imports, documentation and layout are adapted.

# Recovering upper contours from a candidate expenditure function

Kreps I, Proposition 10.15, pp. 249–250. The target set is arbitrary in these results,
so in particular it can be the book's interval `[0, v̄)`, with finite or infinite upper
endpoint. Every result follows from properties of the expenditure function itself.
Attainment is proved by supporting-hyperplane separation, with no differentiability
assumption on expenditure.
-/

namespace Kreps.ClassicDemandTheory.Expenditure

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- The price-section properties of a candidate expenditure function in Proposition 10.15. -/
structure RegularPriceSection (E : (Fin k → ℝ) → ℝ) : Prop where
  /-- Continuity at strictly positive prices. -/
  continuous : ContinuousOn E (posPrices k)
  /-- Concavity in prices. -/
  concave : ConcaveOn ℝ (posPrices k) E
  /-- Homogeneity of degree one. -/
  homogeneous : HD1OnPos E
  /-- Monotonicity in prices. -/
  monotone : MonotoneOnPos E

/-- Equation (10.5), the recovered upper contour at a fixed target utility. -/
abbrev RecoveredContour := @ClassicalDemand.recoveredSet

/-- **Proposition 10.15:** every recovered contour is closed, convex and comprehensive. -/
theorem proposition_10_15_geometry (E : (Fin k → ℝ) → ℝ) :
    IsClosed (RecoveredContour E) ∧ Convex ℝ (RecoveredContour E) ∧
      ∀ x ∈ RecoveredContour E, ∀ y, x ≤ y → y ∈ RecoveredContour E :=
  ⟨isClosed_recoveredSet E, convex_recoveredSet E,
    fun _ hx _ hxy => recoveredSet_upward hx hxy⟩

/-- **Proposition 10.15:** the candidate expenditure is attained on its recovered contour. -/
theorem proposition_10_15_attainment {E : (Fin k → ℝ) → ℝ}
    (hE : RegularPriceSection E) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ∃ x ∈ RecoveredContour E, p ⬝ᵥ x = E p ∧
      ∀ y ∈ RecoveredContour E, p ⬝ᵥ x ≤ p ⬝ᵥ y := by
  obtain ⟨hne, heq⟩ := proposition_3_H_1_general hE.concave hE.continuous
    hE.homogeneous hE.monotone hp
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx.1, ?_, hx.2⟩
  exact (supportFn_eq_of_mem_argmin hx).symm.trans heq

/-- **Proposition 10.15:** strict increase in target utility gives strictly nested contours. -/
theorem proposition_10_15_nesting {E F : (Fin k → ℝ) → ℝ}
    (hE : RegularPriceSection E) (hlt : ∀ p, StrictlyPositive p → E p < F p) :
    RecoveredContour F ⊂ RecoveredContour E := by
  refine ⟨fun x hx => ⟨hx.1, fun p hp => (hlt p hp).le.trans (hx.2 p hp)⟩, ?_⟩
  intro hsub
  obtain ⟨x, hx, heq, _⟩ := proposition_10_15_attainment hE (p := 1) (fun _ => one_pos)
  have hbad := (hsub hx).2 1 (fun _ => one_pos)
  rw [heq] at hbad
  exact (not_le_of_gt (hlt 1 (fun _ => one_pos))) hbad

/-- **Proposition 10.15:** unbounded expenditure eventually excludes each fixed bundle. -/
theorem proposition_10_15_exclusion (e : (Fin k → ℝ) → ℝ → ℝ) (I : Set ℝ)
    (hunbounded : ∀ p, StrictlyPositive p → ∀ K : ℝ, ∃ v ∈ I, K < e p v)
    (x : Fin k → ℝ) : ∃ v ∈ I, x ∉ RecoveredContour (fun p => e p v) := by
  obtain ⟨v, hv, hlt⟩ := hunbounded 1 (fun _ => one_pos) ((1 : Fin k → ℝ) ⬝ᵥ x)
  exact ⟨v, hv, fun hx => (not_le_of_gt hlt) (hx.2 1 (fun _ => one_pos))⟩

end Kreps.ClassicDemandTheory.Expenditure
