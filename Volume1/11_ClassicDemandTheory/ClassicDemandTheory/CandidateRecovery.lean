/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.CandidateInverse
import ClassicDemandTheory.IndirectRecovery
import ClassicDemandTheory.Expenditure.JacksonRecovery

/-!
# Recovery from a candidate indirect utility

Kreps I, Propositions 11.8–11.9 and Problems 11.4–11.5, pp. 272–274 and 287.
The literal all-price contours and attained maximum are connected to the Chapter 10
construction through the inverse income, whose properties are already derived.
Jackson's condition gives continuity, and the additional nonsatiation and exact-range
proofs supply the missing parts of the utility/indirect-utility correspondence.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice Expenditure Filter Topology

variable {k : ℕ}

/-- **Equation (11.5):** every positive price must make the reference bundle reach the target. -/
def IndirectContour (V : (Fin k → ℝ) → ℝ → ℝ) (v : ℝ) : Set (Fin k → ℝ) :=
  {x | x ∈ nonnegOrthant k ∧ ∀ p, StrictlyPositive p → v ≤ V p (p ⬝ᵥ x)}

/-- The supremum-based Chapter 10 construction, identified below with equation (11.6). -/
noncomputable def IndirectRecoveredUtility (V : (Fin k → ℝ) → ℝ → ℝ) : (Fin k → ℝ) → ℝ :=
  CandidateUtility (IncomeInverse V) (Set.Ici 0)

/-- The literal all-price contour equals the contour recovered from inverse income. -/
theorem indirectContour_eq_recovered {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) :
    IndirectContour V v = RecoveredContour (fun p => IncomeInverse V p v) := by
  ext x
  constructor
  · rintro ⟨hx, hcost⟩
    exact ⟨hx, fun p hp => (incomeInverse_le_iff h hp hv
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i))).mpr (hcost p hp)⟩
  · rintro ⟨hx, hcost⟩
    exact ⟨hx, fun p hp => (incomeInverse_le_iff h hp hv
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i))).mp (hcost p hp)⟩

/-- **Proposition 11.8:** the literal recovered contours are closed, convex and comprehensive. -/
theorem indirectContour_geometry {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {v : ℝ} (hv : 0 ≤ v) :
    IsClosed (IndirectContour V v) ∧ Convex ℝ (IndirectContour V v) ∧
      ∀ x ∈ IndirectContour V v, ∀ z, x ≤ z → z ∈ IndirectContour V v := by
  rw [indirectContour_eq_recovered h hv]
  exact proposition_10_15_geometry _

/-- **Equation (11.6):** the maximum over all real target levels is attained. -/
theorem indirectRecoveredUtility_greatest {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IsGreatest {v | x ∈ IndirectContour V v} (IndirectRecoveredUtility V x) := by
  have hs := incomeInverse_candidateSystem h
  have hu := (candidateUtility_greatest hs hx).1
  have hu0 : 0 ≤ IndirectRecoveredUtility V x := hu.1
  refine ⟨?_, ?_⟩
  · change x ∈ IndirectContour V (IndirectRecoveredUtility V x)
    rw [indirectContour_eq_recovered h hu0]
    exact hu.2
  · intro v hv
    by_cases hv0 : 0 ≤ v
    · apply (candidateUtility_greatest hs hx).2
      change x ∈ IndirectContour V v at hv
      rw [indirectContour_eq_recovered h hv0] at hv
      exact ⟨hv0, hv⟩
    · exact (le_of_not_ge hv0).trans hu0

/-- The construction is exactly the supremum expression printed in equation (11.6). -/
theorem indirectRecoveredUtility_eq_sSup {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V)
    {x : Fin k → ℝ} (hx : x ∈ nonnegOrthant k) :
    IndirectRecoveredUtility V x = sSup {v | x ∈ IndirectContour V v} :=
  (indirectRecoveredUtility_greatest h hx).csSup_eq.symm

/-- **Proposition 11.8:** recovered utility never exceeds candidate utility on a budget. -/
theorem indirectRecoveredUtility_budget_bound {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) {p : Fin k → ℝ} (hp : StrictlyPositive p) {y : ℝ}
    {x : Fin k → ℝ} (hx : x ∈ budgetSet p y) : IndirectRecoveredUtility V x ≤ V p y := by
  have hu := (indirectRecoveredUtility_greatest h hx.1).1.2 p hp
  have hc : 0 ≤ p ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx.1 i)
  exact hu.trans ((h.income_strictMono p hp).monotoneOn hc (hc.trans hx.2) hx.2)

/-- **Proposition 11.8:** separation gives an affordable bundle attaining candidate utility. -/
theorem indirectRecoveredUtility_attainment {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ∈ walrasianDemand (IndirectRecoveredUtility V) p y,
      IndirectRecoveredUtility V x = V p y := by
  have hv := candidateIndirect_nonnegative h hp hy
  have hs := incomeInverse_candidateSystem h
  obtain ⟨x, hx, hcost, _⟩ := proposition_10_15_attainment (hs.price (V p y) hv) hp
  rw [incomeInverse_value h hp hy] at hcost
  have hb : x ∈ budgetSet p y := ⟨hx.1, hcost.le⟩
  have hval : V p y ≤ IndirectRecoveredUtility V x :=
    (candidateUtility_greatest hs hx.1).2 ⟨hv, hx⟩
  have heq := le_antisymm (indirectRecoveredUtility_budget_bound h hp hb) hval
  exact ⟨x, ⟨hb, fun z hz => (indirectRecoveredUtility_budget_bound h hp hz).trans heq.ge⟩,
    heq⟩

/-- **Proposition 11.8:** the constructed utility generates the original indirect utility. -/
theorem indirectRecoveredUtility_indirect {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) {p : Fin k → ℝ} (hp : StrictlyPositive p)
    {y : ℝ} (hy : 0 ≤ y) : indirectUtility (IndirectRecoveredUtility V) p y = V p y := by
  obtain ⟨x, hx, hval⟩ := indirectRecoveredUtility_attainment h hp hy
  exact (indirectUtility_eq_of_mem hx).trans hval

/-- **Proposition 11.8:** the full regularity, attained maximum and exact value recovery. -/
theorem proposition_11_8 {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    (∀ v, 0 ≤ v → IsClosed (IndirectContour V v) ∧ Convex ℝ (IndirectContour V v) ∧
      ∀ x ∈ IndirectContour V v, ∀ z, x ≤ z → z ∈ IndirectContour V v) ∧
    (∀ x ∈ nonnegOrthant k, IsGreatest {v | x ∈ IndirectContour V v}
      (IndirectRecoveredUtility V x)) ∧
    UpperSemicontinuous (fun x : nonnegOrthant k => IndirectRecoveredUtility V x.val) ∧
    QuasiconcaveOn ℝ (nonnegOrthant k) (IndirectRecoveredUtility V) ∧
    MonotoneOn (IndirectRecoveredUtility V) (nonnegOrthant k) ∧
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
      ∃ x ∈ walrasianDemand (IndirectRecoveredUtility V) p y,
        IndirectRecoveredUtility V x = V p y) ∧
    (∀ p, StrictlyPositive p → ∀ y, 0 ≤ y →
      indirectUtility (IndirectRecoveredUtility V) p y = V p y) :=
  ⟨fun _ hv => indirectContour_geometry h hv, fun _ hx => indirectRecoveredUtility_greatest h hx,
    candidateUtility_upperSemicontinuous (incomeInverse_candidateSystem h),
    candidateUtility_quasiconcave (incomeInverse_candidateSystem h),
    candidateUtility_monotone (incomeInverse_candidateSystem h),
    fun _ hp _ hy => indirectRecoveredUtility_attainment h hp hy,
    fun _ hp _ hy => indirectRecoveredUtility_indirect h hp hy⟩

/-- Intermediate weak form of Jackson's condition, with positive target and weak conclusion. -/
def WeakIndirectJacksonCondition (V : (Fin k → ℝ) → ℝ → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∀ v, 0 < v → ∀ ε, 0 < ε →
    (∀ p, StrictlyPositive p → v + ε ≤ V p (p ⬝ᵥ x)) →
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ p, StrictlyPositive p → v ≤ V p (a * (p ⬝ᵥ x))

/-- **Proposition 11.9, necessity:** continuous primitive utility implies Jackson's condition.
Local nonsatiation is not needed for this implication. -/
theorem indirectJackson_weak_necessary {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : WeakIndirectJacksonCondition (indirectUtility u) := by
  intro x hx v _ ε hε hcost
  have hxu : v + ε ≤ HullUtility u x := by
    have hc := (hull_mem_iff_indirectUtility hu (v + ε) hx).mpr hcost
    rw [hullUtility_upperContour hu] at hc
    exact hc.2
  have hbetter : v < HullUtility u x := by linarith
  obtain ⟨a, ha0, ha1, ha⟩ := finite_scale_down (hullUtility_continuous hu)
    (fun _ : Unit => x) (fun _ => hx) (fun _ => hbetter)
  refine ⟨a, ha0, ha1, fun p hp => ?_⟩
  have hax : a • x ∈ nonnegOrthant k := fun i => mul_nonneg ha0.le (hx i)
  have hc : a • x ∈ ComprehensiveConvexHull (empConstraintSet u v) := by
    rw [hullUtility_upperContour hu]
    exact ⟨hax, (ha ()).le⟩
  simpa only [dotProduct_smul, smul_eq_mul] using
    (hull_mem_iff_indirectUtility hu v hax).mp hc p hp

/-- Jackson's candidate indirect-utility condition is exactly its inverse-expenditure condition. -/
theorem indirectJackson_iff {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    WeakIndirectJacksonCondition V ↔ JacksonCondition (IncomeInverse V) (Set.Ici 0) := by
  constructor
  · intro hJ x hx v _ hv w hw hvw hcontour
    rw [← indirectContour_eq_recovered h hw] at hcontour
    obtain ⟨a, ha0, ha1, ha⟩ := hJ x hx v hv (w - v) (sub_pos.mpr hvw)
      (fun p hp => by simpa only [add_sub_cancel] using hcontour.2 p hp)
    refine ⟨a, ha0, ha1, ?_⟩
    rw [← indirectContour_eq_recovered h hv.le]
    exact ⟨fun i => mul_nonneg ha0.le (hx i), fun p hp => by
      simpa only [dotProduct_smul, smul_eq_mul] using ha p hp⟩
  · intro hJ x hx v hv ε hε hcost
    have hw : 0 ≤ v + ε := by linarith
    have hc : x ∈ RecoveredContour (fun p => IncomeInverse V p (v + ε)) := by
      rw [← indirectContour_eq_recovered h hw]
      exact ⟨hx, hcost⟩
    obtain ⟨a, ha0, ha1, ha⟩ := hJ x hx v hv.le hv (v + ε) hw (by linarith) hc
    rw [← indirectContour_eq_recovered h hv.le] at ha
    exact ⟨a, ha0, ha1, fun p hp => by
      simpa only [dotProduct_smul, smul_eq_mul] using ha.2 p hp⟩

/-- **Proposition 11.9 and Problem 11.4:** Jackson's condition precisely gives continuity
of the utility recovered from a candidate indirect utility. -/
theorem recovered_continuous_iff_weakJackson {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    ContinuousOn (IndirectRecoveredUtility V) (nonnegOrthant k) ↔ WeakIndirectJacksonCondition V :=
  (candidateUtility_continuous_iff_jackson (incomeInverse_candidateSystem h)).trans
    (indirectJackson_iff h).symm

/-- **Problem 11.5:** recovery also supplies local nonsatiation, the zero normalization and
the exact unbounded target range, completing the missing regularity and range obligations. -/
theorem problem_11_5_recovered_properties {V : (Fin k → ℝ) → ℝ → ℝ}
    (h : CandidateIndirect V) :
    LocallyNonsatiated (nonnegOrthant k) (utilityPref (IndirectRecoveredUtility V)) ∧
      IndirectRecoveredUtility V 0 = 0 ∧
      (IndirectRecoveredUtility V) '' nonnegOrthant k = Set.Ici 0 :=
  ⟨candidateUtility_locallyNonsatiated (incomeInverse_candidateSystem h),
    candidateUtility_zero (incomeInverse_candidateSystem h),
    candidateUtility_range (incomeInverse_candidateSystem h)⟩

/-- **Equation (11.7):** every nonnegative target, a strict slack, and a single contraction
that leaves utility strictly above the target at every positive price (Kreps I, p. 274). -/
def IndirectJacksonCondition (V : (Fin k → ℝ) → ℝ → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant k, ∀ v, 0 ≤ v → ∀ ε, 0 < ε →
    (∀ p, StrictlyPositive p → v + ε ≤ V p (p ⬝ᵥ x)) →
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ p, StrictlyPositive p → v < V p (a * (p ⬝ᵥ x))

/-- The strict, zero-inclusive printed condition is equivalent to the intermediate weak one. -/
theorem indirectJackson_iff_weak {V : (Fin k → ℝ) → ℝ → ℝ} :
    IndirectJacksonCondition V ↔ WeakIndirectJacksonCondition V := by
  constructor
  · intro h x hx v hv ε hε hcost
    obtain ⟨a, ha0, ha1, ha⟩ := h x hx v hv.le ε hε hcost
    exact ⟨a, ha0, ha1, fun p hp => (ha p hp).le⟩
  · intro h x hx v hv ε hε hcost
    obtain ⟨a, ha0, ha1, ha⟩ := h x hx (v + ε / 2) (by linarith)
      (ε / 2) (by linarith) (fun p hp => by linarith [hcost p hp])
    exact ⟨a, ha0, ha1, fun p hp => by linarith [ha p hp]⟩

/-- **Proposition 11.9, necessity:** continuous primitive utility implies the exact strict
condition (11.7), including target zero. Local nonsatiation is not needed here. -/
theorem proposition_11_9_necessary {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) : IndirectJacksonCondition (indirectUtility u) :=
  indirectJackson_iff_weak.mpr (indirectJackson_weak_necessary hu)

/-- **Proposition 11.9 and Problem 11.4:** the exact condition (11.7) is necessary and
sufficient for continuity of recovered utility (Kreps I, pp. 274, 287). -/
theorem proposition_11_9 {V : (Fin k → ℝ) → ℝ → ℝ} (h : CandidateIndirect V) :
    ContinuousOn (IndirectRecoveredUtility V) (nonnegOrthant k) ↔ IndirectJacksonCondition V :=
  (recovered_continuous_iff_weakJackson h).trans indirectJackson_iff_weak.symm

end Kreps.ClassicDemandTheory
