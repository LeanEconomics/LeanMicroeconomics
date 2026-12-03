/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.IndirectProperties
import ClassicDemandTheory.Expenditure.CandidateUtility
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Inverting a candidate indirect utility

Kreps I, Proposition 11.8, pp. 272–274. The inverse income is constructed as the
infimum of incomes reaching a target. Continuity and unbounded strict increase prove
that the infimum is attained and is the unique inverse. Its expenditure properties
are derived from the primitive candidate indirect-utility assumptions.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure Filter Topology
open scoped NNReal

variable {k : ℕ}

/-- **Proposition 11.8:** the primitive assumptions on a normalized candidate indirect utility. -/
structure CandidateIndirect (V : (Fin k → ℝ) → ℝ → ℝ) : Prop where
  /-- Joint continuity, including zero income. -/
  continuous : ContinuousOn (fun q : (Fin k → ℝ) × ℝ => V q.1 q.2)
    (NonnegativeIncomeDomain k)
  /-- Strict increase in nonnegative income at each strictly positive price. -/
  income_strictMono : ∀ p, StrictlyPositive p → StrictMonoOn (V p) (Set.Ici 0)
  /-- Weakly higher prices cannot raise utility. -/
  prices_antitone : ∀ p q, StrictlyPositive p → StrictlyPositive q → p ≤ q →
    ∀ y, 0 ≤ y → V q y ≤ V p y
  /-- Strict increases of every price lower utility at positive income. -/
  prices_strict : ∀ p q, StrictlyPositive p → (∀ i, p i < q i) →
    ∀ y, 0 < y → V q y < V p y
  /-- Joint degree-zero homogeneity. -/
  homogeneous : ∀ p y, StrictlyPositive p → 0 ≤ y → ∀ a, 0 < a → V (a • p) (a * y) = V p y
  /-- Convex sublevel sets on the full price-income domain. -/
  quasiconvex : QuasiconvexOn ℝ (NonnegativeIncomeDomain k) (fun q => V q.1 q.2)
  /-- Normalization at zero income. -/
  zero : ∀ p, StrictlyPositive p → V p 0 = 0
  /-- Utility is unbounded as income increases. -/
  unbounded : ∀ p, StrictlyPositive p → ∀ K : ℝ, ∃ y, 0 ≤ y ∧ K < V p y

/-- The expenditure candidate is the infimum income needed to reach the given target. -/
noncomputable def IncomeInverse (V : (Fin k → ℝ) → ℝ → ℝ) (p : Fin k → ℝ) (v : ℝ) : ℝ :=
  sInf {y | 0 ≤ y ∧ v ≤ V p y}

/-- Every nonnegative target has a nonnegative income producing exactly that utility. -/
theorem candidateIndirect_surjective {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v : ℝ} (hv : 0 ≤ v) :
    ∃ y, 0 ≤ y ∧ V p y = v := by
  obtain ⟨b, hb, hvb⟩ := h.unbounded p hp v
  have hc : ContinuousOn (V p) (Set.Ici 0) :=
    h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hp, hy⟩)
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hb
    (hc.mono fun _ hy => hy.1) (show v ∈ Set.Icc (V p 0) (V p b) by
      rw [h.zero p hp]; exact ⟨hv, hvb.le⟩)
  exact ⟨y, hy.1, heq⟩

/-- The infimum construction agrees with every nonnegative exact inverse income. -/
theorem incomeInverse_eq_of_value {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v y : ℝ}
    (hy : 0 ≤ y) (hyv : V p y = v) : IncomeInverse V p v = y := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hy, hyv.ge⟩, ?_⟩
  intro z hz
  exact ((h.income_strictMono p hp).le_iff_le hy hz.1).mp (hyv.trans_le hz.2)

/-- The constructed inverse is nonnegative and attains its target. -/
theorem incomeInverse_spec {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ IncomeInverse V p v ∧ V p (IncomeInverse V p v) = v := by
  obtain ⟨y, hy, hyv⟩ := candidateIndirect_surjective h hp hv
  rw [incomeInverse_eq_of_value h hp hy hyv]
  exact ⟨hy, hyv⟩

/-- The value function and constructed income inverse undo each other on feasible incomes. -/
theorem incomeInverse_value {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    IncomeInverse V p (V p y) = y := incomeInverse_eq_of_value h hp hy rfl

/-- A target is below indirect utility exactly when its inverse income is affordable. -/
theorem incomeInverse_le_iff {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) :
    IncomeInverse V p v ≤ y ↔ v ≤ V p y := by
  have hs := incomeInverse_spec h hp hv
  simpa only [hs.2] using ((h.income_strictMono p hp).le_iff_le hs.1 hy).symm

/-- The inverse income is strictly increasing with the target. -/
theorem incomeInverse_strictMono {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (IncomeInverse V p) (Set.Ici 0) := by
  intro v hv w hw hvw
  have hv' := incomeInverse_spec h hp hv
  have hw' := incomeInverse_spec h hp hw
  apply ((h.income_strictMono p hp).lt_iff_lt hv'.1 hw'.1).mp
  rw [hv'.2, hw'.2]
  exact hvw

/-- A candidate indirect utility is nonnegative at nonnegative income. -/
theorem candidateIndirect_nonnegative {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ V p y := by
  rw [← h.zero p hp]
  exact (h.income_strictMono p hp).monotoneOn (by simp) hy hy

/-- The inverse income is continuous on its entire nonnegative target domain. -/
theorem incomeInverse_continuous {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    ContinuousOn (IncomeInverse V p) (Set.Ici 0) := by
  let f : ℝ≥0 → ℝ≥0 := fun v => ⟨IncomeInverse V p v, (incomeInverse_spec h hp v.2).1⟩
  have hm : Monotone f := fun v w hvw =>
    (incomeInverse_strictMono h hp).monotoneOn v.2 w.2 hvw
  have hs : Function.Surjective f := by
    intro y
    refine ⟨⟨V p y, candidateIndirect_nonnegative h hp y.2⟩, ?_⟩
    apply Subtype.ext
    exact incomeInverse_value h hp y.2
  have hc := continuous_subtype_val.comp (hm.continuous_of_surjective hs)
  exact continuousOn_iff_continuous_domRestrict.mpr hc

/-- Quasiconvexity of indirect utility makes inverse income concave in prices. -/
theorem incomeInverse_concave {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) : ConcaveOn ℝ (posPrices k) (fun p => IncomeInverse V p v) := by
  refine ⟨exp_convex_strictlyPositive k, ?_⟩
  intro p hp q hq a b ha hb hab
  have hpi := incomeInverse_spec h hp hv
  have hqi := incomeInverse_spec h hq hv
  have hprice := (exp_convex_strictlyPositive k) hp hq ha hb hab
  have hy : 0 ≤ a * IncomeInverse V p v + b * IncomeInverse V q v :=
    add_nonneg (mul_nonneg ha hpi.1) (mul_nonneg hb hqi.1)
  have hqv := h.quasiconvex v (x := (p, IncomeInverse V p v))
    (y := (q, IncomeInverse V q v)) ⟨⟨hp, hpi.1⟩, hpi.2.le⟩
    ⟨⟨hq, hqi.1⟩, hqi.2.le⟩ ha hb hab
  have hs := incomeInverse_spec h hprice hv
  apply ((h.income_strictMono _ hprice).le_iff_le hy hs.1).mp
  rw [hs.2]
  exact hqv.2

/-- The inverse income is homogeneous of degree one in prices. -/
theorem incomeInverse_homogeneous {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) : HD1OnPos (fun p => IncomeInverse V p v) := by
  intro p hp a ha
  have hs := incomeInverse_spec h hp hv
  apply incomeInverse_eq_of_value h (fun i => mul_pos ha (hp i)) (mul_nonneg ha.le hs.1)
  exact (h.homogeneous p _ hp hs.1 a ha).trans hs.2

/-- The inverse income is nondecreasing in prices. -/
theorem incomeInverse_monotone_prices {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) : MonotoneOnPos (fun p => IncomeInverse V p v) := by
  intro p q hp hpq
  have hq : StrictlyPositive q := fun i => (hp i).trans_le (hpq i)
  have hs := incomeInverse_spec h hq hv
  apply (incomeInverse_le_iff h hp hv hs.1).mpr
  exact hs.2.symm.trans_le (h.prices_antitone p q hp hq hpq _ hs.1)

/-- **Proof of Proposition 11.8:** the inverse satisfies all Chapter 10 expenditure assumptions. -/
theorem incomeInverse_candidateSystem {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    CandidateSystem (IncomeInverse V) (Set.Ici 0) := by
  refine ⟨by simp, fun _ hv => hv, fun _ _ _ hw => hw.1,
    fun v hv => ⟨v + 1, by change 0 ≤ v at hv; change 0 ≤ v + 1; linarith,
      by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hc := incomeInverse_concave h hv
    exact ⟨hc.continuousOn (relations_isOpen_strictlyPositive k), hc,
      incomeInverse_homogeneous h hv, incomeInverse_monotone_prices h hv⟩
  · intro p hp
    exact incomeInverse_continuous h hp
  · intro p hp
    exact incomeInverse_strictMono h hp
  · intro p hp
    exact incomeInverse_eq_of_value h hp (le_refl 0) (h.zero p hp)
  · intro p hp K
    let y := max K 0 + 1
    have hy : 0 ≤ y := by dsimp [y]; positivity
    refine ⟨V p y, candidateIndirect_nonnegative h hp hy, ?_⟩
    rw [incomeInverse_value h hp hy]
    dsimp [y]
    linarith [le_max_left K 0]

end Kreps.ClassicDemandTheory
