/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Aggregation.HomotheticCounterexample
import Aggregation.FirmAggregation
import Aggregation.TwoPointReplication
import Aggregation.ExcessDemand
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Consumer and production geometry for Figure 13.1

Kreps I, pp. 318–319. The book gives qualitative curves, not equations. This
explicit polynomial construction realizes the nonconvexity and two interior
tangencies at equal prices. Utility is continuous, monotone and locally
nonsatiated. The production set is closed, permits inaction and free disposal,
and has no free output. Both complete optimizer sets have exactly two points.
The original endowment/excess-demand API and the existing 100-agent replication
theorems are applied to these derived optimizer sets.
-/

namespace Kreps.Aggregation.FigureGeometry
open ClassicalDemand ConsumerChoice Production

/-- The local frontier has two equal-profit tangencies at input quantities one and three. -/
noncomputable def polynomial (t : ℝ) : ℝ := t + (9 - ((t - 1) * (t - 3)) ^ 2) / 32
/-- Cap the polynomial input at four to obtain a continuous nondecreasing production frontier. -/
noncomputable def frontier (t : ℝ) : ℝ := polynomial (min t 4)

/-- The polynomial frontier has the displayed exact derivative. -/
theorem polynomial_derivative (t : ℝ) :
    HasDerivAt polynomial (1 - (t - 1) * (t - 2) * (t - 3) / 8) t := by
  have h := (hasDerivAt_id t).add
    (((hasDerivAt_const t (9 : ℝ)).sub
      ((((hasDerivAt_id t).sub_const 1).mul ((hasDerivAt_id t).sub_const 3)).pow 2)).div_const 32)
  convert h using 1
  · funext s
    rfl
  · dsimp
    ring

/-- The frontier polynomial is increasing throughout the interval containing both tangencies. -/
theorem polynomial_monotone : MonotoneOn polynomial (Set.Icc 0 4) := by
  apply (strictMonoOn_of_deriv_pos (convex_Icc 0 4) (by unfold polynomial; fun_prop) ?_).monotoneOn
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 4 := interior_subset ht
  rw [(polynomial_derivative t).deriv]
  have hb : (t - 1) * (t - 2) * (t - 3) ≤ 6 := by
    by_cases h1 : t ≤ 1
    · have h23 : 0 ≤ (t - 2) * (t - 3) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hn := mul_nonpos_of_nonpos_of_nonneg (by linarith : t - 1 ≤ 0) h23
      nlinarith
    · by_cases h2 : t ≤ 2
      · have hb : (t - 1) * (2 - t) * (3 - t) ≤ 1 * 1 * 2 := by
          gcongr <;> linarith
        nlinarith
      · by_cases h3 : t ≤ 3
        · have hn := mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ t - 2))
            (by linarith : t - 3 ≤ 0)
          linarith
        · have hb : (t - 1) * (t - 2) * (t - 3) ≤ 3 * 2 * 1 := by
            gcongr <;> linarith [ht'.2]
          norm_num at hb ⊢
          exact hb
  linarith

/-- The extended frontier is continuous. -/
theorem frontier_continuous : Continuous frontier := by unfold frontier polynomial; fun_prop

/-- Larger nonnegative inputs weakly expand attainable output. -/
theorem frontier_monotone : MonotoneOn frontier (Set.Ici 0) := by
  intro s hs t ht hst
  apply polynomial_monotone
  · exact ⟨le_min hs (by norm_num), min_le_right _ _⟩
  · exact ⟨le_min ht (by norm_num), min_le_right _ _⟩
  · exact min_le_min hst le_rfl

/-- Exact frontier values at the origin, the two tangencies, their midpoint and the cap. -/
theorem frontier_values : frontier 0 = 0 ∧ frontier 1 = 1 + 9 / 32 ∧
    frontier 3 = 3 + 9 / 32 ∧ frontier 2 = 2 + 8 / 32 ∧ frontier 4 = 4 := by
  norm_num [frontier, polynomial]

/-- At equal input/output prices, profit is bounded by 9/32 globally. -/
theorem frontier_profit_bound (t : ℝ) : frontier t - t ≤ 9 / 32 := by
  have hm := min_le_left t (4 : ℝ)
  have hs := sq_nonneg ((min t 4 - 1) * (min t 4 - 3))
  dsimp [frontier, polynomial]
  nlinarith

/-- Only input quantities one and three attain the upper profit bound. -/
theorem frontier_profit_equality (t : ℝ) (he : frontier t - t = 9 / 32) : t = 1 ∨ t = 3 := by
  have hm := min_le_left t (4 : ℝ)
  have hs := sq_nonneg ((min t 4 - 1) * (min t 4 - 3))
  have hm' : min t 4 = t := by dsimp [frontier, polynomial] at he; nlinarith
  have hz : ((t - 1) * (t - 3)) ^ 2 = 0 := by
    dsimp [frontier, polynomial] at he
    rw [hm'] at he
    nlinarith
  rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hz) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Continuous monotone utility with the nonconvex indifference-curve geometry of Figure
13.1(a). -/
noncomputable def utility (x : Fin 2 → ℝ) : ℝ := frontier (x 0) + x 1

/-- The consumer utility is continuous on the full commodity space. -/
theorem utility_continuous : Continuous utility :=
  (frontier_continuous.comp (continuous_apply 0)).add (continuous_apply 1)

/-- The consumer utility is nondecreasing on the nonnegative orthant. -/
theorem utility_monotone : MonotoneOn utility (nonnegOrthant 2) := by
  intro x hx y hy hxy
  exact add_le_add (frontier_monotone (hx 0) (hy 0) (hxy 0)) (hxy 1)

/-- The consumer satisfies the existing local-nonsatiation definition. -/
theorem utility_locallyNonsatiated :
    LocallyNonsatiated (nonnegOrthant 2) (utilityPref utility) := by
  apply exercise_3_B_1b_orthant (by norm_num)
  intro x hx y hy hxy
  have h : utility x < utility y := add_lt_add_of_le_of_lt
    (frontier_monotone (hx 0) (hy 0) (hxy 0).le) (hxy 1)
  exact ⟨h.le, not_le.mpr h⟩

/-- At prices (1,1) and income four, utility cannot exceed 4+9/32. -/
theorem utility_budget_bound {x : Fin 2 → ℝ} (hx : x ∈ budgetSet ![1, 1] 4) :
    utility x ≤ 4 + 9 / 32 := by
  have hb : x 0 + x 1 ≤ 4 := by simpa [dotProduct, Fin.sum_univ_two] using hx.2
  dsimp [utility]
  linarith [frontier_profit_bound (x 0)]

/-- The two interior bundles (1,3) and (3,1) both maximize utility. -/
theorem consumer_endpoints : ![1, 3] ∈ walrasianDemand utility ![1, 1] 4 ∧
    ![3, 1] ∈ walrasianDemand utility ![1, 1] 4 := by
  have hu : utility ![1, 3] = 4 + 9 / 32 ∧ utility ![3, 1] = 4 + 9 / 32 := by
    norm_num [utility, frontier, polynomial]
  constructor
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro y hy
      rw [hu.1]
      exact utility_budget_bound hy
  · refine ⟨⟨?_, by norm_num [dotProduct, Fin.sum_univ_two]⟩, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro y hy
      rw [hu.2]
      exact utility_budget_bound hy



/-- The complete Marshallian demand correspondence consists of exactly the two interior bundles,
not merely a set containing them. -/
theorem consumer_demand : walrasianDemand utility ![1, 1] 4 = {![1, 3], ![3, 1]} := by
  ext x
  constructor
  · intro hx
    have hb : x 0 + x 1 ≤ 4 := by simpa [dotProduct, Fin.sum_univ_two] using hx.1.2
    have hu : 4 + 9 / 32 ≤ utility x := by
      have h := hx.2 _ consumer_endpoints.1.1
      norm_num [utility, frontier, polynomial] at h ⊢
      exact h
    have he : frontier (x 0) - x 0 = 9 / 32 := by
      have h := frontier_profit_bound (x 0)
      dsimp [utility] at hu
      linarith
    rcases frontier_profit_equality (x 0) he with h0 | h0
    · have h1 : x 1 = 3 := by
        dsimp [utility] at hu
        rw [h0, frontier_values.2.1] at hu
        linarith
      have hx' : x = ![1, 3] := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hx']
    · have h1 : x 1 = 1 := by
        dsimp [utility] at hu
        rw [h0, frontier_values.2.2.1] at hu
        linarith
      have hx' : x = ![3, 1] := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hx']
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact consumer_endpoints.1
    · exact consumer_endpoints.2

/-- Demand is nonconvex at equal prices. -/
theorem consumer_demand_not_convex : ¬ Convex ℝ (walrasianDemand utility ![1, 1] 4) := by
  intro h
  have hm := h consumer_endpoints.1 consumer_endpoints.2
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • (![1, 3] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![3, 1] = ![2, 2] := by
    ext i; fin_cases i <;> norm_num
  rw [he, consumer_demand] at hm
  norm_num [Matrix.vecCons_inj] at hm

/-- Feasible netputs lie southwest of the frontier: the first coordinate is a nonpositive input
and the second is output. -/
def technology : Set (Fin 2 → ℝ) := {z | z 0 ≤ 0 ∧ z 1 ≤ frontier (-z 0)}

/-- The production set is closed. -/
theorem technology_closed : IsClosed technology :=
  (isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_le (continuous_apply 1) (frontier_continuous.comp (continuous_apply 0).neg))

/-- The firm can choose inactivity. -/
theorem technology_inaction : InactionPossible technology := by
  change (0 : ℝ) ≤ 0 ∧ 0 ≤ frontier (-0)
  norm_num [frontier, polynomial]

/-- The production set satisfies the existing free-disposal definition. -/
theorem technology_freeDisposal : FreeDisposal technology := by
  intro z hz w hw
  refine ⟨(hw 0).trans hz.1, (hw 1).trans (hz.2.trans ?_)⟩
  exact frontier_monotone (show 0 ≤ -z 0 by linarith [hz.1])
    (show 0 ≤ -w 0 by linarith [hw 0, hz.1])
    (neg_le_neg (hw 0))

/-- Nonnegative feasible netput vectors must be zero; positive output requires input. -/
theorem technology_noFreeLunch : NoFreeLunch technology := by
  intro z hz hnonneg
  have h0 : z 0 = 0 := le_antisymm hz.1 (hnonneg 0)
  have h1 : z 1 = 0 := by
    have h := hz.2
    rw [h0, neg_zero, frontier_values.1] at h
    exact le_antisymm h (hnonneg 1)
  ext i; fin_cases i <;> simp [h0, h1]

/-- Every feasible netput plan earns at most 9/32 at equal prices. -/
theorem production_profit_bound {z : Fin 2 → ℝ} (hz : z ∈ technology) :
    ![1, 1] ⬝ᵥ z ≤ 9 / 32 := by
  have h := frontier_profit_bound (-z 0)
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  linarith [hz.2]

/-- Two second-quadrant netput plans attain maximal profit at equal prices. -/
theorem producer_endpoints :
    ![-1, 1 + 9 / 32] ∈ supply technology ![1, 1] ∧
      ![-3, 3 + 9 / 32] ∈ supply technology ![1, 1] := by
  constructor
  · refine ⟨?_, fun z hz => ?_⟩
    · norm_num [technology, frontier, polynomial]
    · have h := production_profit_bound hz
      norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
      exact h
  · refine ⟨?_, fun z hz => ?_⟩
    · norm_num [technology, frontier, polynomial]
    · have h := production_profit_bound hz
      norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
      exact h

/-- The full supply correspondence is exactly the two specified input/output plans. -/
theorem producer_supply : supply technology ![1, 1] =
    {![-1, 1 + 9 / 32], ![-3, 3 + 9 / 32]} := by
  ext z
  constructor
  · intro hz
    have hprofit : (9 : ℝ) / 32 ≤ z 0 + z 1 := by
      have h := hz.2 _ producer_endpoints.1.1
      norm_num [dotProduct, Fin.sum_univ_two] at h ⊢
      exact h
    have he : frontier (-z 0) - (-z 0) = 9 / 32 := by
      have h := frontier_profit_bound (-z 0)
      linarith [hz.1.2]
    have hp : z 0 + z 1 = 9 / 32 := by
      have h := production_profit_bound hz.1
      norm_num [dotProduct, Fin.sum_univ_two] at h
      linarith
    rcases frontier_profit_equality (-z 0) he with h0 | h0
    · have heq : z = ![-1, 1 + 9 / 32] := by
        ext i
        fin_cases i <;> norm_num at * <;> linarith
      simp [heq]
    · have heq : z = ![-3, 3 + 9 / 32] := by
        ext i
        fin_cases i <;> norm_num at * <;> linarith
      simp [heq]
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact producer_endpoints.1
    · exact producer_endpoints.2

/-- The producer's optimal netput correspondence is nonconvex. -/
theorem producer_supply_not_convex : ¬ Convex ℝ (supply technology ![1, 1]) := by
  intro h
  have hm := h producer_endpoints.1 producer_endpoints.2
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • (![-1, 1 + 9 / 32] : Fin 2 → ℝ) +
      (1 / 2 : ℝ) • ![-3, 3 + 9 / 32] = ![-2, 2 + 9 / 32] := by
    ext i; fin_cases i <;> norm_num
  rw [he, producer_supply] at hm
  norm_num [Matrix.vecCons_inj] at hm

/-- The midpoint of the two efficient plans is infeasible, proving technological nonconvexity. -/
theorem technology_not_convex : ¬ Convex ℝ technology := by
  intro h
  have hm := h producer_endpoints.1.1 producer_endpoints.2.1
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hh := hm.2
  norm_num [frontier, polynomial] at hh



/-- The consumer's upper contour is nonconvex, so preferences are not convex. -/
theorem utility_not_quasiconcave : ¬ QuasiconcaveOn ℝ (nonnegOrthant 2) utility := by
  intro h
  have ha : ![1, 3] ∈ {x ∈ nonnegOrthant 2 | 4 + 9 / 32 ≤ utility x} :=
    ⟨consumer_endpoints.1.1.1, by norm_num [utility, frontier, polynomial]⟩
  have hb : ![3, 1] ∈ {x ∈ nonnegOrthant 2 | 4 + 9 / 32 ≤ utility x} :=
    ⟨consumer_endpoints.2.1.1, by norm_num [utility, frontier, polynomial]⟩
  have hm := h _ ha hb (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hh := hm.2
  norm_num [utility, frontier, polynomial] at hh

/-- Below the cap, the extended frontier retains the polynomial derivative. -/
theorem frontier_derivative {t : ℝ} (ht : t < 4) :
    HasDerivAt frontier (1 - (t - 1) * (t - 2) * (t - 3) / 8) t := by
  apply (polynomial_derivative t).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds ht] with x hx
  simp only [frontier, min_eq_left hx.le]

/-- Both optima have marginal output per input equal to the unit price ratio. -/
theorem common_tangencies : HasDerivAt frontier 1 1 ∧ HasDerivAt frontier 1 3 := by
  constructor
  · convert frontier_derivative (by norm_num : (1 : ℝ) < 4) using 1; norm_num
  · convert frontier_derivative (by norm_num : (3 : ℝ) < 4) using 1; norm_num

/-- The displayed curve lies in the nonnegative orthant and is exactly an indifference curve at
the maximizing utility level. -/
theorem indifference_curve {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    ![t, 4 + 9 / 32 - polynomial t] ∈ nonnegOrthant 2 ∧
      utility ![t, 4 + 9 / 32 - polynomial t] = 4 + 9 / 32 := by
  constructor
  · intro i
    fin_cases i
    · exact ht
    · change 0 ≤ 4 + 9 / 32 - polynomial t
      dsimp [polynomial]
      nlinarith [sq_nonneg ((t - 1) * (t - 3))]
  · simp only [utility, Matrix.cons_val_zero, Matrix.cons_val_one, frontier, min_eq_left ht4]
    ring

open scoped Pointwise in
/-- One hundred consumers with the actual derived demand set have exactly 101 aggregate choices. -/
theorem actual_hundred_consumer_count :
    (∑ _i : Fin 100, walrasianDemand utility ![1, 1] 4).ncard = 101 := by
  simp only [consumer_demand]
  apply example_100_consumers_101_points
  norm_num [Matrix.vecCons_inj]

open scoped Pointwise in
/-- One hundred firms with the actual derived supply set have exactly 101 aggregate netput
choices. -/
theorem actual_hundred_firm_count :
    (∑ _i : Fin 100, supply technology ![1, 1]).ncard = 101 := by
  simp only [producer_supply]
  apply example_100_consumers_101_points
  norm_num [Matrix.vecCons_inj]

open scoped Pointwise in
/-- The actual consumer per-capita aggregate is exactly the source's hundredth-step grid. -/
theorem actual_hundred_consumer_grid :
    (100 : ℝ)⁻¹ • (∑ _i : Fin 100, walrasianDemand utility ![1, 1] 4) =
      Set.range (fun a : Fin 101 => ((a : ℝ) / 100) • (![1, 3] : Fin 2 → ℝ) +
        (1 - (a : ℝ) / 100) • ![3, 1]) := by
  simp only [consumer_demand]
  exact example_100_consumers_perCapita _ _



/-- The unit positive-price vector in the existing endowment-economy API. -/
def equalPrices : Consumer.PositivePrices 2 := ⟨![1, 1], by intro i; fin_cases i <;> norm_num⟩

/-- Endowment (2,2), whose value at unit prices is income four. -/
def endowment : Consumer.NonnegativeOrthant 2 := ⟨![2, 2], by intro i; fin_cases i <;> norm_num⟩

/-- The original endowment-demand model agrees exactly with the full consumer optimization
problem used above. -/
theorem endowment_demand_iff (x : Consumer.NonnegativeOrthant 2) :
    x ∈ EndowmentDemand (fun v => utility v.val) equalPrices endowment ↔
      x.val ∈ walrasianDemand utility ![1, 1] 4 := by
  have hb (v : Consumer.NonnegativeOrthant 2) :
      v ∈ Consumer.BudgetSet equalPrices (endowmentWealth equalPrices endowment) ↔
        ![1, 1] ⬝ᵥ v.val ≤ 4 := by
    norm_num [Consumer.BudgetSet, Consumer.Expenditure, endowmentWealth,
      equalPrices, endowment, dotProduct, Fin.sum_univ_two]
    rfl
  change x ∈ Consumer.MarshallianDemand _ _ _ ↔ _
  rw [Consumer.mem_marshallianDemand_iff]
  constructor
  · rintro ⟨hbudget, hopt⟩
    refine ⟨⟨x.property, (hb x).mp hbudget⟩, ?_⟩
    intro z hz
    exact hopt ⟨z, hz.1⟩ ((hb ⟨z, hz.1⟩).mpr hz.2)
  · rintro ⟨hbudget, hopt⟩
    refine ⟨(hb x).mpr hbudget.2, ?_⟩
    intro z hz
    exact hopt z.val ⟨z.property, (hb z).mp hz⟩

/-- Subtracting the actual endowment gives exactly net trades (-1,1) and (1,-1). -/
theorem consumer_excess_demand :
    ExcessDemand (fun v => utility v.val) equalPrices endowment = {![-1, 1], ![1, -1]} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have he := (endowment_demand_iff x).mp hx
    rw [consumer_demand] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he
    · left
      change x.val - endowment.val = ![-1, 1]
      rw [he]
      ext i; fin_cases i <;> norm_num [endowment]
    · right
      change x.val - endowment.val = ![1, -1]
      rw [he]
      ext i; fin_cases i <;> norm_num [endowment]
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · refine ⟨⟨![1, 3], consumer_endpoints.1.1.1⟩,
        (endowment_demand_iff _).mpr consumer_endpoints.1, ?_⟩
      ext i; fin_cases i <;> norm_num [endowment]
    · refine ⟨⟨![3, 1], consumer_endpoints.2.1.1⟩,
        (endowment_demand_iff _).mpr consumer_endpoints.2, ?_⟩
      ext i; fin_cases i <;> norm_num [endowment]

/-- The original excess-demand correspondence is nonconvex at the specified endowment and
prices. -/
theorem consumer_excess_demand_not_convex :
    ¬ Convex ℝ (ExcessDemand (fun v => utility v.val) equalPrices endowment) := by
  rw [consumer_excess_demand]
  intro h
  have ha : (![-1, 1] : Fin 2 → ℝ) ∈ ({![-1, 1], ![1, -1]} : Set (Fin 2 → ℝ)) :=
    Or.inl rfl
  have hb : (![1, -1] : Fin 2 → ℝ) ∈ ({![-1, 1], ![1, -1]} : Set (Fin 2 → ℝ)) :=
    Or.inr rfl
  have hm := h ha hb
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.vecCons_inj] at hm

end Kreps.Aggregation.FigureGeometry
