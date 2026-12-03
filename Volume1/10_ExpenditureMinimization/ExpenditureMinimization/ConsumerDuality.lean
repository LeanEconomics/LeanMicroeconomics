/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ExpenditureMinimization.Basic

/-!
# Consumer and expenditure duality including the zero-income boundary

Kreps I, Proposition 10.18, pp. 254–255. The imported MWG expenditure-to-consumer
identities require a target strictly above zero-bundle utility. The lemmas here prove
the endpoint separately and supply the full half-closed target interval in Kreps.
-/

namespace Kreps.ExpenditureMinimization

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- At zero income the unique feasible bundle is the unique utility maximizer. -/
theorem walrasianDemand_zero (u : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) : walrasianDemand u p 0 = {0} := by
  ext x
  change (x ∈ budgetSet p 0 ∧ ∀ y ∈ budgetSet p 0, u y ≤ u x) ↔ x ∈ ({0} : Set _)
  rw [budgetSet_zero_wealth hp]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩

/-- **Proposition 10.18, first pair:** consumer demand is Hicksian demand at achieved utility,
and the minimum required expenditure equals income, including zero income. -/
theorem proposition_10_18_consumer {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {y : ℝ} (hy : 0 ≤ y) :
    HicksianDemand u p (indirectUtility u p y) = walrasianDemand u p y ∧
      ExpenditureFunction u p (indirectUtility u p y) = y :=
  ⟨(equation_3_E_4_right (representsOn_utilityPref _ u) hu hl hp hy).symm,
    equation_3_E_1_left (representsOn_utilityPref _ u) hu hl hp hy⟩

/-- **Proposition 10.18, second pair:** expenditure recovers demand and target utility,
including the endpoint `v = u 0`. -/
theorem proposition_10_18_expenditure {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : AdmissibleTarget u v) :
    walrasianDemand u p (ExpenditureFunction u p v) = HicksianDemand u p v ∧
      indirectUtility u p (ExpenditureFunction u p v) = v := by
  rcases hv.1.eq_or_lt with heq | hlt
  · rw [← heq, proposition_10_4b_zero u hp, walrasianDemand_zero u hp,
      hicksianDemand_below_zero hp le_rfl]
    exact ⟨rfl, exp_indirectUtility_zero_wealth u hp⟩
  · obtain ⟨x, hx, hvx⟩ := hv.2
    exact ⟨(equation_3_E_4_left (representsOn_utilityPref _ u) hu hl hp hlt
      ⟨x, hx, hvx.le⟩).symm, equation_3_E_1_right hu hp hlt ⟨x, hx, hvx.le⟩⟩

/-- **Problem 10.8, forward implication:** continuity alone takes a modified
expenditure minimizer to a modified consumer optimum. -/
theorem modified_expenditure_implies_consumer {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p x : Fin k → ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant k)
    (hm : x ∈ HicksianDemand u p (u x)) : x ∈ walrasianDemand u p (p ⬝ᵥ x) := by
  by_cases hz : x = 0
  · subst x
    simp [walrasianDemand_zero u hp]
  refine ⟨⟨hx, le_rfl⟩, fun y hy => ?_⟩
  by_contra hn
  obtain ⟨a, ha0, ha1, hau⟩ := exp_exists_scale_down hu hy.1 (lt_of_not_ge hn)
  have hmin := hm.2 (a • y) ⟨fun i => mul_nonneg ha0.le (hy.1 i), hau.le⟩
  rw [dotProduct_smul, smul_eq_mul] at hmin
  have hlt := exp_dotProduct_pos hp hx hz
  have hle := mul_le_mul_of_nonneg_left hy.2 ha0.le
  nlinarith

/-- **Problem 10.8:** local insatiability gives equivalence of the two modified problems
at their reference bundle. -/
theorem problem_10_8 {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u)) {p x : Fin k → ℝ}
    (hp : StrictlyPositive p) (hx : x ∈ nonnegOrthant k) :
    x ∈ HicksianDemand u p (u x) ↔ x ∈ walrasianDemand u p (p ⬝ᵥ x) := by
  constructor
  · exact modified_expenditure_implies_consumer hu hp hx
  · intro hm
    exact (proposition_3_E_1_i (representsOn_utilityPref _ u) hl hm).1

/-- **Problem 10.6, continuous case:** expenditure-to-consumer duality does not
require local insatiability. The admissible interval includes zero-bundle utility. -/
theorem problem_10_6_continuous_expenditure {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k)) {p : Fin k → ℝ}
    (hp : StrictlyPositive p) {v : ℝ} (hv : AdmissibleTarget u v) :
    walrasianDemand u p (ExpenditureFunction u p v) = HicksianDemand u p v ∧
      indirectUtility u p (ExpenditureFunction u p v) = v := by
  rcases hv.1.eq_or_lt with heq | hlt
  · rw [← heq, proposition_10_4b_zero u hp, walrasianDemand_zero u hp,
      hicksianDemand_below_zero hp le_rfl]
    exact ⟨rfl, exp_indirectUtility_zero_wealth u hp⟩
  have hne : ∃ x ∈ nonnegOrthant k, v ≤ u x :=
    hv.2.imp fun x hx => ⟨hx.1, hx.2.le⟩
  have he := equation_3_E_1_right hu hp hlt hne
  refine ⟨?_, he⟩
  ext x
  constructor
  · intro hx
    have hux : u x = v := (indirectUtility_eq_of_mem hx).symm.trans he
    refine ⟨⟨hx.1.1, hux.ge⟩, fun y hy => ?_⟩
    exact hx.1.2.trans (supportFn_le (exp_bddBelow hp v) hy)
  · intro hx
    change x ∈ walrasianDemand u p (expenditure u p v)
    rw [expenditure_eq_of_mem hx]
    exact (proposition_3_E_1_ii hu hp hlt hx).1

/-- **Problem 10.8, failed converse:** constant utility is continuous; the positive
reference bundle solves the modified consumer problem but not expenditure minimization. -/
theorem modified_consumer_not_expenditure :
    Continuous (fun _ : Fin 1 → ℝ => (0 : ℝ)) ∧
      (fun _ : Fin 1 => (1 : ℝ)) ∈
        walrasianDemand (fun _ => 0) (fun _ => 1) 1 ∧
      (fun _ : Fin 1 => (1 : ℝ)) ∉
        HicksianDemand (fun _ => 0) (fun _ => 1) 0 := by
  refine ⟨continuous_const, ⟨⟨fun _ => zero_le_one, ?_⟩, fun _ _ => le_rfl⟩, ?_⟩
  · norm_num [dotProduct]
  · intro h
    have hh := h.2 0 ⟨fun _ => le_rfl, le_rfl⟩
    norm_num [dotProduct] at hh

end Kreps.ExpenditureMinimization
