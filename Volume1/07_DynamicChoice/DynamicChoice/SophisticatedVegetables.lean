/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import DynamicChoice.VegetableConsumption
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sophisticated vegetable consumption

Kreps I, Problem 7.1(e), p. 163. Anticipating acquired future tastes reduces the
initial problem to maximizing a rational function. Its maximizer is specified exactly
as a root of a cubic and is certified to lie between 22 and 23.
-/

namespace Kreps.DynamicChoice

open Set

/-- Cubic determining the sophisticated consumer's first asparagus consumption. -/
def sophisticatedVegetablePolynomial (a : ℝ) : ℝ :=
  125000 + 2500 * a - 300 * a ^ 2 - 3 * a ^ 3

/-- The exact cubic has a root in the certified one-dollar interval. -/
theorem sophisticatedVegetable_root_exists :
    ∃ a ∈ Icc (22 : ℝ) 23, sophisticatedVegetablePolynomial a = 0 := by
  have hc : Continuous sophisticatedVegetablePolynomial := by
    unfold sophisticatedVegetablePolynomial
    fun_prop
  exact intermediate_value_Icc' (by norm_num : (22 : ℝ) ≤ 23) hc.continuousOn
    (by norm_num [sophisticatedVegetablePolynomial])

/-- The exact optimal first-period asparagus amount. -/
noncomputable def sophisticatedAsparagus : ℝ :=
  Classical.choose sophisticatedVegetable_root_exists

/-- The selected root satisfies both the equation and its certified bounds. -/
theorem sophisticatedAsparagus_spec :
    sophisticatedAsparagus ∈ Icc (22 : ℝ) 23 ∧
      sophisticatedVegetablePolynomial sophisticatedAsparagus = 0 :=
  Classical.choose_spec sophisticatedVegetable_root_exists

/-- The reduced product of consumptions, up to a positive constant. -/
noncomputable def sophisticatedVegetableProduct (a : ℝ) : ℝ :=
  a * (25 + a) * (100 - a) ^ 3 / (50 + a) ^ 2

/-- An algebraic factorization determines the cubic's sign on both sides of its root. -/
theorem sophisticatedVegetablePolynomial_difference (x a : ℝ) :
    sophisticatedVegetablePolynomial x - sophisticatedVegetablePolynomial a =
      (x - a) * (2500 - 300 * (x + a) - 3 * (x ^ 2 + x * a + a ^ 2)) := by
  unfold sophisticatedVegetablePolynomial
  ring

/-- The polynomial's cofactor is strictly negative for all nonnegative alternatives. -/
theorem sophisticatedVegetable_cofactor_neg {x : ℝ} (hx : 0 ≤ x) :
    2500 - 300 * (x + sophisticatedAsparagus) -
      3 * (x ^ 2 + x * sophisticatedAsparagus + sophisticatedAsparagus ^ 2) < 0 := by
  have ha := sophisticatedAsparagus_spec.1.1
  have hxa : 0 ≤ x * sophisticatedAsparagus := mul_nonneg hx (by linarith)
  nlinarith [sq_nonneg x, sq_nonneg sophisticatedAsparagus]

/-- Derivative of the reduced objective with all rational factors explicit. -/
theorem sophisticatedVegetableProduct_hasDerivAt {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt sophisticatedVegetableProduct
      ((100 - a) ^ 2 * sophisticatedVegetablePolynomial a / (50 + a) ^ 3) a := by
  have hn : 50 + a ≠ 0 := by linarith
  convert (((hasDerivAt_id a).mul ((hasDerivAt_id a).const_add 25)).mul
    (((hasDerivAt_id a).const_sub 100).pow 3)).div
    (((hasDerivAt_id a).const_add 50).pow 2) (pow_ne_zero 2 hn) using 1
  · rfl
  · dsimp [sophisticatedVegetablePolynomial]
    field_simp
    ring

/-- The reduced objective has a global maximum at the selected cubic root. -/
theorem sophisticatedVegetableProduct_optimal {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 100) :
    sophisticatedVegetableProduct x ≤
      sophisticatedVegetableProduct sophisticatedAsparagus := by
  obtain ⟨ha0, ha1⟩ := sophisticatedAsparagus_spec.1
  have hz := sophisticatedAsparagus_spec.2
  have hder := @sophisticatedVegetableProduct_hasDerivAt
  have hc : ContinuousOn sophisticatedVegetableProduct (Icc (0 : ℝ) 100) := by
    intro a ha
    exact (hder ha.1).continuousAt.continuousWithinAt
  rcases le_total x sophisticatedAsparagus with h | h
  · have hm : MonotoneOn sophisticatedVegetableProduct (Icc (0 : ℝ) sophisticatedAsparagus) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun a => (100 - a) ^ 2 * sophisticatedVegetablePolynomial a / (50 + a) ^ 3)
        (hc.mono (by intro a ha'; exact ⟨ha'.1, ha'.2.trans (by linarith)⟩)) ?_ ?_
      · intro a ha'
        exact (hder (interior_subset ha').1).hasDerivWithinAt
      · intro a ha'
        have ham := interior_subset ha'
        have hp : 0 ≤ sophisticatedVegetablePolynomial a := by
          have hf := sophisticatedVegetablePolynomial_difference a sophisticatedAsparagus
          rw [hz, sub_zero] at hf
          rw [hf]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ham.2)
            (sophisticatedVegetable_cofactor_neg ham.1).le
        exact div_nonneg (mul_nonneg (sq_nonneg _) hp)
          (pow_nonneg (add_nonneg (by norm_num) ham.1) _)
    exact hm ⟨hx.1, h⟩ ⟨by linarith, le_rfl⟩ h
  · have hm : AntitoneOn sophisticatedVegetableProduct (Icc sophisticatedAsparagus 100) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun a => (100 - a) ^ 2 * sophisticatedVegetablePolynomial a / (50 + a) ^ 3)
        (hc.mono (by intro a ha'; exact ⟨by linarith [ha'.1], ha'.2⟩)) ?_ ?_
      · intro a ha'
        exact (hder (by linarith [(interior_subset ha').1])).hasDerivWithinAt
      · intro a ha'
        have ham := interior_subset ha'
        have han : 0 ≤ a := by linarith [ham.1]
        have hp : sophisticatedVegetablePolynomial a ≤ 0 := by
          have hf := sophisticatedVegetablePolynomial_difference a sophisticatedAsparagus
          rw [hz, sub_zero] at hf
          rw [hf]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ham.1)
            (sophisticatedVegetable_cofactor_neg han).le
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hp) (by positivity)
    exact hm ⟨le_rfl, by linarith⟩ ⟨h, hx.2⟩ h

/-- The full consumption plan induced by initial choices and the later self's optimum. -/
noncomputable def sophisticatedSequentialPlan (a b s : ℝ) : Fin 4 → ℝ :=
  ![a, futureVegetables a s 0, b, futureVegetables a s 1]

/-- The sophisticated optimum, with savings twice initial broccoli consumption. -/
noncomputable def sophisticatedVegetables : Fin 4 → ℝ :=
  sophisticatedSequentialPlan sophisticatedAsparagus ((100 - sophisticatedAsparagus) / 3)
    (2 * (100 - sophisticatedAsparagus) / 3)

/-- The induced plan spends exactly the initial consumption plus savings. -/
theorem sophisticatedSequentialPlan_budget {a : ℝ} (ha : 0 ≤ a) (b s : ℝ) :
    (∑ i, sophisticatedSequentialPlan a b s i) = a + b + s := by
  have hf := futureVegetables_budget ha s
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hf
  change futureVegetables a s 0 + futureVegetables a s 1 = s at hf
  simp [sophisticatedSequentialPlan, Fin.sum_univ_succ]
  linarith

/-- The exact sophisticated plan has positive consumption in all four coordinates. -/
theorem sophisticatedVegetables_pos : ∀ i, 0 < sophisticatedVegetables i := by
  obtain ⟨ha0, ha1⟩ := sophisticatedAsparagus_spec.1
  have hf := futureVegetables_pos (a := sophisticatedAsparagus)
    (s := 2 * (100 - sophisticatedAsparagus) / 3) (by linarith) (by linarith)
  intro i
  fin_cases i
  · change 0 < sophisticatedAsparagus
    linarith
  · exact hf 0
  · change 0 < (100 - sophisticatedAsparagus) / 3
    linarith
  · exact hf 1

/-- The sophisticated plan exhausts the original 100-dollar budget. -/
theorem sophisticatedVegetables_budget : (∑ i, sophisticatedVegetables i) = 100 := by
  unfold sophisticatedVegetables
  rw [sophisticatedSequentialPlan_budget (by linarith [sophisticatedAsparagus_spec.1.1])]
  ring

/-- A polynomial identity gives the optimal broccoli/savings split for each initial asparagus. -/
theorem broccoli_savings_product_bound {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    b * s ^ 2 ≤ 4 * (b + s) ^ 3 / 27 := by
  have h := mul_nonneg (sq_nonneg (s - 2 * b)) (show 0 ≤ 4 * s + b by linarith)
  nlinarith

/-- Full-plan consumption products reduce to the one-variable objective. -/
theorem sophisticatedSequentialPlan_product_bound {a b s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) (hbudget : a + b + s ≤ 100) :
    (∏ i, sophisticatedSequentialPlan a b s i) ≤
      (100 / 27) * sophisticatedVegetableProduct a := by
  have hn : 50 + a ≠ 0 := by linarith
  have hc : (b + s) ^ 3 ≤ (100 - a) ^ 3 := by
    gcongr
    linarith
  have hbs : b * s ^ 2 ≤ 4 * (100 - a) ^ 3 / 27 :=
    (broccoli_savings_product_bound hb hs).trans (by linarith)
  have hf : 0 ≤ 25 * a * (25 + a) / (50 + a) ^ 2 := by positivity
  have hp := mul_le_mul_of_nonneg_left hbs hf
  convert hp using 1 <;>
    simp [sophisticatedSequentialPlan, futureVegetables, Fin.prod_univ_succ,
      sophisticatedVegetableProduct]
  all_goals field_simp
  all_goals ring

/-- The chosen broccoli/savings split attains the reduced product bound. -/
theorem sophisticatedVegetables_product : (∏ i, sophisticatedVegetables i) =
    (100 / 27) * sophisticatedVegetableProduct sophisticatedAsparagus := by
  have hn : 50 + sophisticatedAsparagus ≠ 0 := by
    linarith [sophisticatedAsparagus_spec.1.1]
  simp [sophisticatedVegetables, sophisticatedSequentialPlan, futureVegetables,
    Fin.prod_univ_succ, sophisticatedVegetableProduct]
  field_simp
  ring

/-- Under stable logarithmic tastes, comparing products compares total utility. -/
theorem stableVegetableUtility_product_order (x y : Fin 4 → ℝ)
    (hy : ∀ i, 0 < y i) (hp : (∏ i, x i) ≤ ∏ i, y i) :
    extendedLogUtility stableVegetableWeights x ≤
      extendedLogUtility stableVegetableWeights y := by
  classical
  by_cases hx : ∀ i, 0 < x i
  · have hlog := Real.log_le_log (Finset.prod_pos (fun i _ => hx i)) hp
    rw [Real.log_prod (fun i _ => (hx i).ne'), Real.log_prod (fun i _ => (hy i).ne')]
      at hlog
    simpa [extendedLogUtility, hx, hy, logAllocationUtility, stableVegetableWeights]
      using EReal.coe_le_coe hlog
  · simp [extendedLogUtility, hx]

/-- Problem 7.1(e): the exact cubic-root plan is globally optimal for the sophisticated self. -/
theorem problem_7_1e {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hbudget : a + b + s ≤ 100) :
    extendedLogUtility stableVegetableWeights (sophisticatedSequentialPlan a b s) ≤
      extendedLogUtility stableVegetableWeights sophisticatedVegetables := by
  apply stableVegetableUtility_product_order _ _ sophisticatedVegetables_pos
  rw [sophisticatedVegetables_product]
  exact (sophisticatedSequentialPlan_product_bound ha hb hs hbudget).trans
    (mul_le_mul_of_nonneg_left
      (sophisticatedVegetableProduct_optimal ⟨ha, by linarith⟩) (by norm_num))

end Kreps.DynamicChoice
