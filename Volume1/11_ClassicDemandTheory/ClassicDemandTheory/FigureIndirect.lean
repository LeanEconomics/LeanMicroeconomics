/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.ExpenditureInverse
import ClassicDemandTheory.Expenditure.FigureUtility

/-!
# The literal Chapter 10 continuity counterexample in indirect utility

Kreps I, p. 274, recalling Figure 10.2, pp. 251–252. Attributed whole-file
copies preserve the exact parabolic contour family. The general expenditure
inverse proves all candidate indirect-utility hypotheses and exact recovery of
the original discontinuous utility. Every consumer optimum avoids the meeting
point; changing its value in [2,4] preserves actual indirect utility.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Expenditure Filter Topology

/-- The candidate indirect utility obtained by inverting the literal Figure 10.2 expenditure. -/
noncomputable def FigureIndirect : (Fin 2 → ℝ) → ℝ → ℝ := ExpenditureInverse FigureExpenditure

/-- The literal example satisfies every Proposition 11.8 candidate hypothesis, including joint
continuity and zero income. -/
theorem figureIndirect_candidate : CandidateIndirect FigureIndirect :=
  expenditureInverse_candidate figure_candidateSystem

/-- The inverse is exactly the actual indirect utility of the discontinuous Figure 10.2 utility. -/
theorem figureIndirect_actual {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : indirectUtility FigureUtility p y = FigureIndirect p y :=
  expenditureInverse_indirect figure_candidateSystem hp hy

/-- Equations (11.5)–(11.6) recover exactly the original Chapter 10 figure utility on every
nonnegative bundle. -/
theorem figureIndirect_recovery {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) :
    IndirectRecoveredUtility FigureIndirect x = FigureUtility x :=
  expenditureInverse_recovered figure_candidateSystem hx

/-- The literal indirect-utility construction fails continuity despite all candidate hypotheses. -/
theorem figureIndirect_not_continuous_recovery :
    ¬ ContinuousOn (IndirectRecoveredUtility FigureIndirect) (nonnegOrthant 2) := by
  intro h
  exact figure_utility_not_continuous (h.congr fun x hx => (figureIndirect_recovery hx).symm)

/-- At (1,0), utility four is approached from the left by values tending to two, so lower
semicontinuity fails. -/
theorem figure_not_lowerSemicontinuous_meeting :
    ¬ LowerSemicontinuousWithinAt FigureUtility (nonnegOrthant 2) ![1, 0] := by
  intro hu
  have hpath : Tendsto (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (𝓝[<] 1)
      (𝓝[nonnegOrthant 2] ![1, 0]) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht i
      fin_cases i
      · exact ht.1.le
      · exact le_rfl
  have hev := hpath.eventually (hu 3 (by
    change (3 : ℝ) < FigureUtility ![1, 0]
    rw [figure_utility_meeting_point]
    norm_num))
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, htu⟩ := (hI.and hev).exists
  change 3 < FigureUtility ![t, 0] at htu
  rw [figure_utility_axis_left ht.1.le ht.2] at htu
  linarith [ht.2]

/-- The discontinuity is never a solution of the consumer problem at strictly positive prices,
at any income. -/
theorem figure_meeting_not_consumer_optimal {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    (y : ℝ) : (![1, 0] : Fin 2 → ℝ) ∉ walrasianDemand FigureUtility p y := by
  intro hx
  have hbudget : p 0 ≤ y := by simpa [dotProduct, Fin.sum_univ_two] using hx.1.2
  have hy : 0 ≤ y := (hp 0).le.trans hbudget
  have he := indirectUtility_eq_of_mem hx
  rw [figureIndirect_actual hp hy, figure_utility_meeting_point] at he
  have hbound := (expenditureInverse_le_iff figure_candidateSystem hp hy
    (by norm_num : (0 : ℝ) ≤ 4)).mp (show FigureIndirect p y ≤ 4 by rw [he])
  linarith [figure_cost_below_meeting hp]

/-- Every positive-price nonnegative-income budget has an optimizer avoiding the discontinuity
and attaining the exact inverse utility. -/
theorem figureIndirect_avoiding_maximizer {p : Fin 2 → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : ∃ x ∈ walrasianDemand FigureUtility p y,
      x ≠ ![1, 0] ∧ FigureUtility x = FigureIndirect p y := by
  obtain ⟨x, hx, hval⟩ := indirectRecoveredUtility_attainment figureIndirect_candidate hp hy
  have hx' : x ∈ walrasianDemand FigureUtility p y := by
    refine ⟨hx.1, fun z hz => ?_⟩
    rw [← figureIndirect_recovery hz.1, ← figureIndirect_recovery hx.1.1]
    exact hx.2 z hz
  refine ⟨x, hx', ?_, ?_⟩
  · intro he
    exact figure_meeting_not_consumer_optimal hp y (he ▸ hx')
  · rw [← figureIndirect_recovery hx.1.1]
    exact hval

/-- Assigning any value at most four to the meeting point preserves indirect utility, in
particular every reassignment in the source interval [2,4]. -/
theorem figure_override_indirect {r : ℝ} (hr : r ≤ 4) {p : Fin 2 → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    indirectUtility (FigureUtilityWithValue r) p y = FigureIndirect p y := by
  classical
  obtain ⟨x, hx, hne, hval⟩ := figureIndirect_avoiding_maximizer hp hy
  have hlu : ∀ z, FigureUtilityWithValue r z ≤ FigureUtility z := by
    intro z
    unfold FigureUtilityWithValue
    split_ifs with he
    · simpa only [he, figure_utility_meeting_point] using hr
    · exact le_rfl
  have hxe : FigureUtilityWithValue r x = FigureUtility x := by
    simp only [FigureUtilityWithValue, ite_eq_right hne]
  have hx' : x ∈ walrasianDemand (FigureUtilityWithValue r) p y :=
    ⟨hx.1, fun z hz => (hlu z).trans ((hx.2 z hz).trans_eq hxe.symm)⟩
  exact (indirectUtility_eq_of_mem hx').trans (hxe.trans hval)

/-- **Counterexample, p. 274:** all candidate indirect-utility hypotheses hold, but the literal
recovered utility is discontinuous. -/
theorem figure_indirect_counterexample :
    CandidateIndirect FigureIndirect ∧
      (∀ x ∈ nonnegOrthant 2, IndirectRecoveredUtility FigureIndirect x = FigureUtility x) ∧
      ¬ ContinuousOn (IndirectRecoveredUtility FigureIndirect) (nonnegOrthant 2) :=
  ⟨figureIndirect_candidate, fun _ hx => figureIndirect_recovery hx,
    figureIndirect_not_continuous_recovery⟩

end Kreps.ClassicDemandTheory
