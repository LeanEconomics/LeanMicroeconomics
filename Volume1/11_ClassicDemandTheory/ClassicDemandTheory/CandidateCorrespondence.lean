/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.CandidateRecovery

/-!
# Completing the indirect-utility correspondence

Kreps I, Problem 11.5, p. 287. The normalized unbounded range used in Proposition
11.8 is made explicit. Primitive continuous locally nonsatiated utility produces a
candidate indirect utility; the recovery satisfies the missing nonsatiation condition.
For monotone quasiconcave utility, the two constructions are inverse on consumption
bundles. The entire nonnegative target range and zero normalization are included.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure

variable {k : ℕ}

/-- Normalized unbounded primitive utility generates the candidate indirect-utility properties. -/
theorem candidateIndirect_of_utility {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0)
    (hunbounded : ∀ B : ℝ, ∃ x ∈ nonnegOrthant k, B < u x) :
    CandidateIndirect (indirectUtility u) := by
  refine ⟨indirectUtility_continuousOn_nonnegative hu, ?_, ?_, ?_, ?_,
    indirectUtility_quasiconvex_nonnegative hu, ?_, ?_⟩
  · intro p hp y hy z _ hyz
    exact proposition_3_D_3_ii_wealth (representsOn_utilityPref _ u) hu hl hp hy hyz
  · intro p q hp hq hpq y hy
    exact proposition_3_D_3_ii_prices hu hp hq hpq hy
  · intro p q hp hpq y hy
    exact indirectUtility_strict_prices hu hl hp hpq hy
  · intro p y _ _ a ha
    exact proposition_3_D_3_i u p y ha
  · intro p hp
    exact (exp_indirectUtility_zero_wealth u hp).trans hu0
  · intro p hp B
    obtain ⟨x, hx, hBx⟩ := hunbounded B
    refine ⟨p ⬝ᵥ x, Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).le (hx i)), ?_⟩
    exact hBx.trans_le (le_indirectUtility hu hp ⟨hx, le_rfl⟩)

/-- **Problem 11.5:** recovery followed by indirect utility is the identity, with all
regularity, normalization, exact range and local nonsatiation proved from the candidate. -/
theorem problem_11_5_forward {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    (hJ : IndirectJacksonCondition V) :
    ContinuousOn (IndirectRecoveredUtility V) (nonnegOrthant k) ∧
      MonotoneOn (IndirectRecoveredUtility V) (nonnegOrthant k) ∧
      QuasiconcaveOn ℝ (nonnegOrthant k) (IndirectRecoveredUtility V) ∧
      LocallyNonsatiated (nonnegOrthant k) (utilityPref (IndirectRecoveredUtility V)) ∧
      IndirectRecoveredUtility V 0 = 0 ∧
      (IndirectRecoveredUtility V) '' nonnegOrthant k = Set.Ici 0 ∧
      ∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
        indirectUtility (IndirectRecoveredUtility V) p y = V p y := by
  have hr := problem_11_5_recovered_properties h
  exact ⟨(proposition_11_9 h).mpr hJ,
    candidateUtility_monotone (incomeInverse_candidateSystem h),
    candidateUtility_quasiconcave (incomeInverse_candidateSystem h),
    hr.1, hr.2.1, hr.2.2, fun _ hp _ hy => indirectRecoveredUtility_indirect h hp hy⟩

/-- **Problem 11.5:** indirect utility followed by recovery returns the original continuous
monotone quasiconcave utility, with the normalization and unbounded range made explicit. -/
theorem problem_11_5_reverse {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) (hm : MonotoneOn u (nonnegOrthant k))
    (hq : QuasiconcaveOn ℝ (nonnegOrthant k) u)
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) (hu0 : u 0 = 0)
    (hunbounded : ∀ B : ℝ, ∃ x ∈ nonnegOrthant k, B < u x) :
    CandidateIndirect (indirectUtility u) ∧ IndirectJacksonCondition (indirectUtility u) ∧
      ∀ x ∈ nonnegOrthant k, IndirectRecoveredUtility (indirectUtility u) x = u x := by
  have h := candidateIndirect_of_utility hu hl hu0 hunbounded
  refine ⟨h, proposition_11_9_necessary hu, fun x hx => ?_⟩
  have hrec := indirectRecoveredUtility_greatest h hx
  have horig := proposition_11_7 hu hm hq hx
  exact le_antisymm (horig.2 hrec.1.2) (hrec.2 ⟨hx, horig.1⟩)

end Kreps.ClassicDemandTheory
