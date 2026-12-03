/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.JacksonRecovery

/-!
# Expenditure under weaker continuity assumptions

Kreps I, Problems 10.3, 10.4 and 10.6, p. 256. Upper semicontinuity closes utility
constraints and gives attained minimizers and jointly lower semicontinuous expenditure.
Local insatiability separately gives upper semicontinuity of expenditure. The consumer
identities use only upper semicontinuity plus local insatiability. The compact-budget
attainment argument adapts the attributed local `ClassicalDemand.ExpBasic` proof of
`exercise_3_E_3`, with its continuity hypothesis weakened. The parameter limit proof
and separation of the two semicontinuity directions are new extensions.
-/

namespace Kreps.ExpenditureMinimization
open ClassicalDemand ConsumerChoice Filter Topology
variable {k : ℕ}

/-- Upper semicontinuity alone closes the joint utility constraint. -/
theorem upperSemicontinuous_constraint_graph {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) :
    IsClosed {z : (Fin k → ℝ) × ℝ | z.1 ∈ empConstraintSet u z.2} :=
  (upperSemicontinuousOn_iff_isClosed_hypograph (exp_isClosed_nonnegOrthant k)).mp hu

/-- Upper semicontinuity alone closes each upper contour. -/
theorem upperSemicontinuous_closed_contour {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) (v : ℝ) :
    IsClosed (empConstraintSet u v) :=
  (upperSemicontinuous_constraint_graph hu).preimage
    (by fun_prop : Continuous (fun x : Fin k → ℝ => (x, v)))

/-- Problems 10.3–10.4: upper semicontinuous utility suffices for expenditure attainment. -/
theorem upperSemicontinuous_expenditure_attained {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hne : (empConstraintSet u v).Nonempty) :
    (HicksianDemand u p v).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  let S := budgetSet p (p ⬝ᵥ x₀) ∩ empConstraintSet u v
  have hS : IsCompact S :=
    (isCompact_budgetSet hp _).inter_right (upperSemicontinuous_closed_contour hu v)
  have hSne : S.Nonempty := ⟨x₀, ⟨hx₀.1, le_rfl⟩, hx₀⟩
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hSne
    (by fun_prop : Continuous (fun y : Fin k → ℝ => p ⬝ᵥ y)).continuousOn
  refine ⟨x, hx.2, fun y hy => ?_⟩
  by_cases hb : p ⬝ᵥ y ≤ p ⬝ᵥ x₀
  · exact hmin ⟨⟨hy.1, hb⟩, hy⟩
  · exact hx.1.2.trans (le_of_not_ge hb)

/-- The feasible expenditure domain, with no continuity or insatiability built in. -/
abbrev FeasibleExpenditureDomain (u : (Fin k → ℝ) → ℝ) :=
  {z : (Fin k → ℝ) × ℝ // StrictlyPositive z.1 ∧ (empConstraintSet u z.2).Nonempty}

/-- Problems 10.3–10.4: upper semicontinuous utility gives joint lower semicontinuity
of expenditure on all feasible targets, including the zero target. -/
theorem upperSemicontinuous_expenditure_lower {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) :
    LowerSemicontinuous (fun z : FeasibleExpenditureDomain u =>
      expenditure u z.val.1 z.val.2) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  apply isSeqClosed_iff_isClosed.mp
  intro z z₀ hz ht
  have hp := z₀.property.1
  have hp_lim : Tendsto (fun n => (z n).val.1) atTop (𝓝 z₀.val.1) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp ht
  have hv_lim : Tendsto (fun n => (z n).val.2) atTop (𝓝 z₀.val.2) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp ht
  have hp_event : ∀ᶠ n in atTop, ∀ i, z₀.val.1 i / 2 ≤ (z n).val.1 i := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.tendsto.comp hp_lim).eventually
      (eventually_ge_nhds (half_lt_self (hp i)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp_event
  choose x hx using fun n => upperSemicontinuous_expenditure_attained hu
    (z n).property.1 (z n).property.2
  have hcost : ∀ n, (z n).val.1 ⬝ᵥ x n ≤ r := by
    intro n
    rw [← expenditure_eq_of_mem (hx n)]
    exact hz n
  have hbound : ∀ n, x (n + N) ∈ budgetSet z₀.val.1 (2 * r) := by
    intro n
    refine ⟨(hx _).1.1, ?_⟩
    have hcomp : z₀.val.1 ⬝ᵥ x (n + N) ≤ 2 * ((z (n + N)).val.1 ⬝ᵥ x (n + N)) := by
      rw [dotProduct, dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hpi := hN (n + N) (Nat.le_add_left N n) i
      have hxi := (hx (n + N)).1.1 i
      nlinarith
    exact hcomp.trans (mul_le_mul_of_nonneg_left (hcost _) (by norm_num))
  obtain ⟨x₀, hx₀, φ, hφ, hxt⟩ := (isCompact_budgetSet hp (2 * r)).tendsto_subseq hbound
  have htN : Tendsto (fun n : ℕ => φ n + N) atTop atTop :=
    Filter.tendsto_add_atTop_nat N |>.comp hφ.tendsto_atTop
  have hfeas : x₀ ∈ empConstraintSet u z₀.val.2 :=
    (upperSemicontinuous_constraint_graph hu).mem_of_tendsto
      (hxt.prodMk_nhds (hv_lim.comp htN))
      (Eventually.of_forall fun n => (hx (φ n + N)).1)
  have hdot : Tendsto (fun n => (z (φ n + N)).val.1 ⬝ᵥ x (φ n + N))
      atTop (𝓝 (z₀.val.1 ⬝ᵥ x₀)) := by
    have hc : Continuous (fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.2) := by
      fun_prop
    exact hc.continuousAt.tendsto.comp ((hp_lim.comp htN).prodMk_nhds hxt)
  have hr : z₀.val.1 ⬝ᵥ x₀ ≤ r := le_of_tendsto hdot
    (Eventually.of_forall fun n => hcost (φ n + N))
  exact (supportFn_le (exp_bddBelow hp _) hfeas).trans hr

/-- Local insatiability supplies a strictly feasible target at arbitrarily close cost,
without a continuity assumption on utility. -/
theorem locallyNonsatiated_strict_feasible_cost {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    {v r : ℝ} (hne : (empConstraintSet u v).Nonempty) (hr : expenditure u p v < r) :
    ∃ y ∈ nonnegOrthant k, v < u y ∧ p ⬝ᵥ y < r := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt (hne.image _) hr
  have ho : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < r} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho x hxr
  obtain ⟨y, hy, hd, hu⟩ := hl x hx.1 (δ / 2) (half_pos hδ)
  have hxy : dist y x < δ :=
    (dist_le_euclidDist y x).trans_lt (hd.trans_lt (half_lt_self hδ))
  exact ⟨y, hy, hx.2.trans_lt (lt_of_not_ge hu.2), hball hxy⟩

/-- Problems 10.4 and 10.6: local insatiability alone gives joint upper semicontinuity
of expenditure on the feasible parameter domain. -/
theorem locallyNonsatiated_expenditure_upper {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    UpperSemicontinuous (fun z : FeasibleExpenditureDomain u =>
      expenditure u z.val.1 z.val.2) := by
  intro z r hr
  obtain ⟨y, hy, hvy, hyr⟩ := locallyNonsatiated_strict_feasible_cost hl z.property.2 hr
  have hc : Continuous (fun q : FeasibleExpenditureDomain u => q.val.1 ⬝ᵥ y) := by
    fun_prop
  have hv : Continuous (fun q : FeasibleExpenditureDomain u => q.val.2) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds hyr),
    hv.continuousAt.eventually (eventually_lt_nhds hvy)] with q hqr hqv
  exact (supportFn_le (exp_bddBelow q.property.1 _) ⟨hy, hqv.le⟩).trans_lt hqr

/-- Problems 10.4 and 10.6: upper semicontinuity and local insatiability of utility
together give jointly continuous expenditure, even if utility is discontinuous. -/
theorem upperSemicontinuous_locallyNonsatiated_expenditure_continuous
    {u : (Fin k → ℝ) → ℝ} (hu : UpperSemicontinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) :
    Continuous (fun z : FeasibleExpenditureDomain u => expenditure u z.val.1 z.val.2) :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨upperSemicontinuous_expenditure_lower hu, locallyNonsatiated_expenditure_upper hl⟩

/-- **Problem 10.3:** on the book's entire normalized nonnegative target domain,
upper semicontinuous unbounded utility gives continuous price sections and joint
lower semicontinuity. -/
theorem problem_10_3 {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k))
    (hunbounded : ∀ v : ℝ, ∃ x ∈ nonnegOrthant k, v < u x) :
    (∀ v : ℝ, ContinuousOn (fun p => expenditure u p v) (posPrices k)) ∧
      LowerSemicontinuous (fun z : {z : (Fin k → ℝ) × ℝ //
        StrictlyPositive z.1 ∧ 0 ≤ z.2} => expenditure u z.val.1 z.val.2) := by
  refine ⟨fun v => proposition_10_3a_value u v, ?_⟩
  let F : {z : (Fin k → ℝ) × ℝ // StrictlyPositive z.1 ∧ 0 ≤ z.2} →
      FeasibleExpenditureDomain u := fun z => ⟨z.val, z.property.1, by
        obtain ⟨x, hx, hvx⟩ := hunbounded z.val.2
        exact ⟨x, hx, hvx.le⟩⟩
  have hc : Continuous F := continuous_subtype_val.subtype_mk _
  have hcomp := (upperSemicontinuous_expenditure_lower hu).comp (g := F) hc
  exact hcomp

/-- Upper semicontinuity suffices for a consumer optimum on every nonnegative budget. -/
theorem upperSemicontinuous_consumer_attained {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    (walrasianDemand u p y).Nonempty := by
  obtain ⟨x, hx, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    ⟨0, zero_mem_budgetSet p hy⟩ (isCompact_budgetSet hp y) (hu.mono fun _ hx => hx.1)
  exact ⟨x, hx, hmax⟩

/-- **Problem 10.6, upper semicontinuous case:** expenditure needed for achieved utility
can be less than income in the absence of local insatiability. -/
theorem problem_10_6_upper_consumer_inequality {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    expenditure u p (indirectUtility u p y) ≤ y := by
  obtain ⟨x, hx⟩ := upperSemicontinuous_consumer_attained hu hp hy
  have hv := indirectUtility_eq_of_mem hx
  exact (supportFn_le (exp_bddBelow hp _) ⟨hx.1.1, hv.le⟩).trans hx.1.2

/-- **Problem 10.6, upper semicontinuous case:** utility achieved at the expenditure budget
can exceed the target; the valid general conclusion is the weak inequality. -/
theorem problem_10_6_upper_expenditure_inequality {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : (empConstraintSet u v).Nonempty) :
    v ≤ indirectUtility u p (expenditure u p v) := by
  obtain ⟨x, hx⟩ := upperSemicontinuous_expenditure_attained hu hp hv
  obtain ⟨y, hy⟩ := upperSemicontinuous_consumer_attained hu hp (expenditure_nonneg u hp v)
  have hxb : x ∈ budgetSet p (expenditure u p v) :=
    ⟨hx.1.1, (expenditure_eq_of_mem hx).ge⟩
  rw [indirectUtility_eq_of_mem hy]
  exact hx.1.2.trans (hy.2 x hxb)

/-- **Problem 10.6, upper semicontinuous and locally insatiable case:** the complete
consumer-to-expenditure pair of identities survives, including zero income. -/
theorem problem_10_6_upper_locallyNonsatiated {u : (Fin k → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    HicksianDemand u p (indirectUtility u p y) = walrasianDemand u p y ∧
      expenditure u p (indirectUtility u p y) = y := by
  obtain ⟨x, hx⟩ := upperSemicontinuous_consumer_attained hu hp hy
  have hxp := proposition_3_E_1_i (representsOn_utilityPref _ u) hl hx
  have hv := indirectUtility_eq_of_mem hx
  have he : expenditure u p (indirectUtility u p y) = y := by rw [hv]; exact hxp.2
  refine ⟨?_, he⟩
  ext z
  constructor
  · intro hz
    have hzy : p ⬝ᵥ z = y := (expenditure_eq_of_mem hz).symm.trans he
    refine ⟨⟨hz.1.1, hzy.le⟩, fun w hw => ?_⟩
    have hzx : u x ≤ u z := by simpa only [hv] using hz.1.2
    exact (hx.2 w hw).trans hzx
  · intro hz
    rw [indirectUtility_eq_of_mem hz]
    exact (proposition_3_E_1_i (representsOn_utilityPref _ u) hl hz).1

end Kreps.ExpenditureMinimization
