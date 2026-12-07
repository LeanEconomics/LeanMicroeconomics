/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingEfficiency
import Mathlib.Analysis.Convex.Jensen

/-!
# Risk-neutral absorption

Kreps I, p. 191, fourth conclusion and Problem 8.10. A risk-neutral household
without a lower bound can insure any strictly risk-averse household at its mean
consumption. This preserves expected utility for the insurer and raises that of
the insured household whenever its original consumption varies across states.
Household-specific optional nonnegativity constraints preserve the printed scope.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H] [Fintype S]

/-- The sharing domain when nonnegativity may apply separately to each household. -/
def MixedSharingDomain (w : S → ℝ) (bounded : H → Prop) : Set (SyndicateAllocation H S) :=
  {x | (∀ s, ∑ h, x s h ≤ w s) ∧ ∀ h, bounded h → ∀ s, 0 ≤ x s h}

/-- Insure one household at its mean, with another absorbing its fluctuations. -/
noncomputable def InsuredSharing (π : S → ℝ) (x : SyndicateAllocation H S) (i j : H) :
    SyndicateAllocation H S := fun s =>
  SharingTransfer (x s) i j ((∑ t, π t * x t i) - x s i)

omit [Fintype H] in
/-- The insured household receives its mean in every state. -/
theorem insuredSharing_insured (π : S → ℝ) (x : SyndicateAllocation H S)
    {i j : H} (hij : i ≠ j) (s : S) :
    InsuredSharing π x i j s i = ∑ t, π t * x t i := by
  classical
  simp [InsuredSharing, SharingTransfer, hij]

omit [Fintype H] in
/-- The insurer receives the residual risk of the insured household. -/
theorem insuredSharing_insurer (π : S → ℝ) (x : SyndicateAllocation H S)
    (i j : H) (s : S) :
    InsuredSharing π x i j s j = x s j - ((∑ t, π t * x t i) - x s i) := by
  classical
  simp [InsuredSharing, SharingTransfer]

omit [Fintype H] in
/-- Other households' state consumptions remain fixed. -/
theorem insuredSharing_other (π : S → ℝ) (x : SyndicateAllocation H S)
    {i j h : H} (hi : h ≠ i) (hj : h ≠ j) (s : S) :
    InsuredSharing π x i j s h = x s h := by
  classical
  simp [InsuredSharing, SharingTransfer, hi, hj]

/-- Insurance preserves all household-specific lower bounds when the insurer is unbounded. -/
theorem insuredSharing_feasible (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    {w : S → ℝ} {B : H → Prop} {x : SyndicateAllocation H S}
    {i j : H} (hij : i ≠ j) (hj : ¬B j) (hx : x ∈ MixedSharingDomain w B) :
    InsuredSharing π x i j ∈ MixedSharingDomain w B := by
  classical
  constructor
  · intro s
    simpa [InsuredSharing, sharingTransfer_sum _ hij] using hx.1 s
  · intro h hh s
    have hhj : h ≠ j := by intro he; subst h; exact hj hh
    by_cases hhi : h = i
    · subst h
      rw [insuredSharing_insured π x hij s]
      exact Finset.sum_nonneg fun t _ => mul_nonneg (hπ t) (hx.2 i hh t)
    · rw [insuredSharing_other π x hhi hhj s]
      exact hx.2 h hh s

omit [Fintype H] in
/-- The insurer's expected consumption does not change under full insurance. -/
theorem insuredSharing_insurer_mean (π : S → ℝ) (hπ : ∑ s, π s = 1)
    (x : SyndicateAllocation H S) (i j : H) :
    (∑ s, π s * InsuredSharing π x i j s j) = ∑ s, π s * x s j := by
  simp_rw [insuredSharing_insurer, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ, one_mul]
  ring

omit [Fintype H] in
/-- Expected affine utility depends only on expected consumption. -/
theorem expected_affine_utility (π : S → ℝ) (hπ : ∑ s, π s = 1)
    (v : S → ℝ) (a b : ℝ) :
    (∑ s, π s * (a * v s + b)) = a * (∑ s, π s * v s) + b := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hπ, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- **Problem 8.10**, every risk-averse member receives constant consumption at efficiency. -/
theorem risk_neutral_absorption (w : S → ℝ) (B : H → Prop) (j : H) (hj : ¬B j)
    (U : H → ℝ → ℝ) (π : S → ℝ) (hπ : ∀ s, 0 < π s) (hπsum : ∑ s, π s = 1)
    (hU : ∀ i, i ≠ j → StrictConcaveOn ℝ Set.univ (U i))
    (a b : ℝ) (hneutral : ∀ t, U j t = a * t + b)
    {x : SyndicateAllocation H S}
    (he : ParetoEfficient (fun h => UtilityPref (SyndicateUtility U (fun _ => π) h))
      (MixedSharingDomain w B) x) :
    ∀ i, i ≠ j → ∀ s t, x s i = x t i := by
  intro i hij s t
  by_contra hn
  let y := InsuredSharing π x i j
  have hy : y ∈ MixedSharingDomain w B :=
    insuredSharing_feasible π (fun s => (hπ s).le) hij hj he.1
  have hmean : SyndicateUtility U (fun _ => π) j y =
      SyndicateUtility U (fun _ => π) j x := by
    simp only [SyndicateUtility, hneutral]
    rw [expected_affine_utility π hπsum, expected_affine_utility π hπsum]
    rw [show (∑ s, π s * y s j) = ∑ s, π s * x s j from
      insuredSharing_insurer_mean π hπsum x i j]
  have hstrict : SyndicateUtility U (fun _ => π) i x <
      SyndicateUtility U (fun _ => π) i y := by
    have hjensen := (hU i hij).lt_map_sum (fun s _ => hπ s) hπsum
      (fun s _ => Set.mem_univ (x s i)) ⟨s, Finset.mem_univ s, t, Finset.mem_univ t, hn⟩
    have heq : SyndicateUtility U (fun _ => π) i y = U i (∑ t, π t * x t i) := by
      simp only [SyndicateUtility, y, insuredSharing_insured π x hij]
      rw [← Finset.sum_mul, hπsum, one_mul]
    rw [heq]
    simpa only [smul_eq_mul, SyndicateUtility] using hjensen
  apply he.2 y hy
  refine ⟨fun h => ?_, i, hstrict.le, not_le.mpr hstrict⟩
  by_cases hhj : h = j
  · subst h
    exact hmean.ge
  · by_cases hhi : h = i
    · subst h
      exact hstrict.le
    · exact le_of_eq (Finset.sum_congr rfl fun s _ => by
        rw [show y s h = x s h from insuredSharing_other π x hhi hhj s])

end Kreps.SocialChoiceEfficiency
