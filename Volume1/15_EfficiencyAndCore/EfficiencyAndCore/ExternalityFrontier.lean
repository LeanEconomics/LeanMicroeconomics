/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ExternalityBasic
import EfficiencyAndCore.LogPlanner
import EfficiencyAndCore.UtilitySeparation

/-!
# The complete efficient set of the logarithmic externality economy

Kreps I, Problem 15.11(a), p. 385. Welfare weights include both endpoints. The supporting
weights argument adapts Chapter 8 Proposition 8.10; clipped rational formulas give allocations.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

open scoped BigOperators

/-- Full allocation feasibility in the literal two-person exchange economy. -/
def feasibleSet : Set (Fin 2 → Fin 2 → ℝ) :=
  {x | FeasiblePlan economy (x, Empty.elim)}

/-- Pareto efficiency evaluates each person's entire-allocation utility. -/
def Efficient (x : Fin 2 → Fin 2 → ℝ) : Prop :=
  x ∈ feasibleSet ∧ ∀ y ∈ feasibleSet,
    ¬ ((∀ h, utility h x ≤ utility h y) ∧ ∃ h, utility h x < utility h y)

/-- The exchange resource set is convex, including possible disposal. -/
theorem feasible_convex : Convex ℝ feasibleSet := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨?_, fun f => nomatch f⟩, ?_⟩
  · intro h i
    exact add_nonneg (mul_nonneg ha (hx.1.1 h i)) (mul_nonneg hb (hy.1.1 h i))
  · intro i
    have hxi := hx.2 i
    have hyi := hy.2 i
    fin_cases i <;> simp [economy, Fin.sum_univ_two] at hxi hyi ⊢ <;>
      nlinarith [mul_le_mul_of_nonneg_left hxi ha, mul_le_mul_of_nonneg_left hyi hb]

/-- Concavity of `log(1+x)` on the nonnegative half-line, in scalar coordinates. -/
theorem log_mix {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log (x + 1) + b * Real.log (y + 1) ≤ Real.log (a * x + b * y + 1) := by
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (show 0 < x + 1 by linarith) (show 0 < y + 1 by linarith) ha hb hab
  have he : a * (x + 1) + b * (y + 1) = a * x + b * y + 1 := by nlinarith
  simpa only [smul_eq_mul, he] using hh

/-- Both literal utilities are concave on the full feasible set. -/
theorem utility_concave (h : Fin 2) : ConcaveOn ℝ feasibleSet (utility h) := by
  refine ⟨feasible_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  have h00 := log_mix (hx.1.1 0 0) (hy.1.1 0 0) ha hb hab
  have h01 := log_mix (hx.1.1 0 1) (hy.1.1 0 1) ha hb hab
  have h10 := log_mix (hx.1.1 1 0) (hy.1.1 1 0) ha hb hab
  have h11 := log_mix (hx.1.1 1 1) (hy.1.1 1 1) ha hb hab
  fin_cases h <;> simp [utility, ownUtility] <;> nlinarith

/-- Every efficient allocation admits nonnegative nonzero supporting welfare weights.
This is the Chapter 8 supporting-weights proof specialized to the literal externalities. -/
theorem efficient_weights {x : Fin 2 → Fin 2 → ℝ} (hx : Efficient x) :
    ∃ w : Fin 2 → ℝ, (∀ h, 0 ≤ w h) ∧ w ≠ 0 ∧
      ∀ y ∈ feasibleSet, ∑ h, w h * utility h y ≤ ∑ h, w h * utility h x := by
  let U : Set (Fin 2 → ℝ) := {v | ∃ y ∈ feasibleSet, ∀ h, v h ≤ utility h y}
  have hU : Convex ℝ U := by
    rintro v ⟨y, hy, hv⟩ w ⟨z, hz, hw⟩ a b ha hb hab
    refine ⟨a • y + b • z, feasible_convex hy hz ha hb hab, fun i => ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (hv i) ha)
      (mul_le_mul_of_nonneg_left (hw i) hb)).trans ((utility_concave i).2 hy hz ha hb hab)
  have hfront : (fun h => utility h x) ∈ UtilitySeparation.paretoFrontier U := by
    refine ⟨⟨x, hx.1, fun _ => le_rfl⟩, ?_⟩
    rintro ⟨v, ⟨y, hy, hv⟩, hw, h, hh⟩
    exact hx.2 y hy ⟨fun i => (hw i).trans (hv i), h, hh.trans_le (hv h)⟩
  obtain ⟨w, hw, hne, hmax⟩ := UtilitySeparation.proposition_16_E_2_ii hU
    (by rintro v ⟨y, hy, hv⟩ z hz; exact ⟨y, hy, fun i => (hz i).trans (hv i)⟩) hfront
  exact ⟨w, hw, hne, fun y hy => hmax _ ⟨y, hy, fun _ => le_rfl⟩⟩

/-- Alice's two planner coordinates, including every zero-weight boundary case. -/
noncomputable def plannerAllocation (A B : ℝ) : Fin 2 → Fin 2 → ℝ :=
  splitAllocation (logPlanner (A + B / 2) B) (logPlanner A B)

/-- The two-person planner formula is always physically feasible. -/
theorem planner_feasible (A B : ℝ) : plannerAllocation A B ∈ feasibleSet :=
  split_feasible (logPlanner_bounds _ _) (logPlanner_bounds _ _)

/-- A feasible allocation's first consumer coordinates belong to the Edgeworth box. -/
theorem feasible_alice_bounds {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet) :
    x 0 0 ∈ Set.Icc (0 : ℝ) 4 ∧ x 0 1 ∈ Set.Icc (0 : ℝ) 4 := by
  have h0 := hx.2 0
  have h1 := hx.2 1
  norm_num [economy, Fin.sum_univ_two] at h0 h1
  exact ⟨⟨hx.1.1 0 0, by linarith [hx.1.1 1 0]⟩,
    ⟨hx.1.1 0 1, by linarith [hx.1.1 1 1]⟩⟩

/-- Filling Bob's unused resources weakly raises his utility and leaves Alice unchanged. -/
theorem fill_disposal {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet) (h : Fin 2) :
    utility h x ≤ utility h (splitAllocation (x 0 0) (x 0 1)) := by
  have h0 := hx.2 0
  have h1 := hx.2 1
  norm_num [economy, Fin.sum_univ_two] at h0 h1
  have hl0 := Real.log_le_log (show 0 < x 1 0 + 1 by linarith [hx.1.1 1 0])
    (show x 1 0 + 1 ≤ 4 - x 0 0 + 1 by linarith)
  have hl1 := Real.log_le_log (show 0 < x 1 1 + 1 by linarith [hx.1.1 1 1])
    (show x 1 1 + 1 ≤ 4 - x 0 1 + 1 by linarith)
  fin_cases h <;> simp [utility, ownUtility, splitAllocation]
  linarith

/-- Welfare on a split allocation separates into the two scalar planning problems. -/
theorem split_welfare (A B a b : ℝ) :
    A * utility 0 (splitAllocation a b) + B * utility 1 (splitAllocation a b) =
      ((A + B / 2) * Real.log (a + 1) + B * Real.log (5 - a)) +
        (A * Real.log (b + 1) + B * Real.log (5 - b)) := by
  have ha : 4 - a + 1 = 5 - a := by ring
  have hb : 4 - b + 1 = 5 - b := by ring
  simp [utility, ownUtility, splitAllocation, ha, hb]
  ring

/-- The clipped planner maximizes every nonnegative nonzero weighted welfare sum. -/
theorem planner_max {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet) :
    A * utility 0 x + B * utility 1 x ≤
      A * utility 0 (plannerAllocation A B) + B * utility 1 (plannerAllocation A B) := by
  have hs := feasible_alice_bounds hx
  have h0 := logPlanner_max (show 0 ≤ A + B / 2 by positivity) hB
    (show 0 < (A + B / 2) + B by linarith) hs.1
  have h1 := logPlanner_max hA hB hAB hs.2
  calc
    _ ≤ A * utility 0 (splitAllocation (x 0 0) (x 0 1)) +
        B * utility 1 (splitAllocation (x 0 0) (x 0 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left (fill_disposal hx 0) hA)
        (mul_le_mul_of_nonneg_left (fill_disposal hx 1) hB)
    _ ≤ _ := by rw [split_welfare]; unfold plannerAllocation; rw [split_welfare]; linarith

/-- Changing either of Alice's planner coordinates strictly lowers weighted welfare. -/
theorem planner_strict_alice {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet)
    (hne : x 0 0 ≠ logPlanner (A + B / 2) B ∨ x 0 1 ≠ logPlanner A B) :
    A * utility 0 x + B * utility 1 x <
      A * utility 0 (plannerAllocation A B) + B * utility 1 (plannerAllocation A B) := by
  have hs := feasible_alice_bounds hx
  have hAp : 0 ≤ A + B / 2 := by positivity
  have hApB : 0 < (A + B / 2) + B := by linarith
  have h0 := logPlanner_max hAp hB hApB hs.1
  have h1 := logPlanner_max hA hB hAB hs.2
  have hf := add_le_add (mul_le_mul_of_nonneg_left (fill_disposal hx 0) hA)
    (mul_le_mul_of_nonneg_left (fill_disposal hx 1) hB)
  rw [split_welfare] at hf
  unfold plannerAllocation
  rw [split_welfare]
  rcases hne with hn | hn
  · have hh := logPlanner_strict hAp hB hApB hs.1 hn
    linarith
  · have hh := logPlanner_strict hA hB hAB hs.2 hn
    linarith

/-- The planner is the unique maximizer even at zero welfare weights. -/
theorem planner_unique {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    {x : Fin 2 → Fin 2 → ℝ} (hx : x ∈ feasibleSet)
    (hmax : A * utility 0 (plannerAllocation A B) + B * utility 1 (plannerAllocation A B) ≤
      A * utility 0 x + B * utility 1 x) : x = plannerAllocation A B := by
  have he0 : x 0 0 = logPlanner (A + B / 2) B := by
    by_contra hn
    exact (not_lt_of_ge hmax) (planner_strict_alice hA hB hAB hx (Or.inl hn))
  have he1 : x 0 1 = logPlanner A B := by
    by_contra hn
    exact (not_lt_of_ge hmax) (planner_strict_alice hA hB hAB hx (Or.inr hn))
  have hc0 := hx.2 0
  have hc1 := hx.2 1
  norm_num [economy, Fin.sum_univ_two] at hc0 hc1
  have hu0 : utility 0 x = utility 0 (plannerAllocation A B) := by
    simp [utility, ownUtility, plannerAllocation, splitAllocation, he0, he1]
  have h10 : x 1 0 = 4 - x 0 0 ∧ x 1 1 = 4 - x 0 1 := by
    by_cases hBp : 0 < B
    · have hutil : utility 1 (plannerAllocation A B) ≤ utility 1 x := by
        rw [hu0] at hmax
        nlinarith
      have hlog0 := Real.log_le_log (show 0 < x 1 0 + 1 by linarith [hx.1.1 1 0])
        (show x 1 0 + 1 ≤ 4 - x 0 0 + 1 by linarith)
      have hlog1 := Real.log_le_log (show 0 < x 1 1 + 1 by linarith [hx.1.1 1 1])
        (show x 1 1 + 1 ≤ 4 - x 0 1 + 1 by linarith)
      have hs : utility 1 (plannerAllocation A B) =
          utility 1 (splitAllocation (x 0 0) (x 0 1)) := by rw [he0, he1]; rfl
      rw [hs] at hutil
      simp only [utility, ownUtility, splitAllocation, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ite_true] at hutil
      constructor
      · by_contra hn
        have hh := Real.log_lt_log (show 0 < x 1 0 + 1 by linarith [hx.1.1 1 0])
          (show x 1 0 + 1 < 4 - x 0 0 + 1 by
            rcases lt_or_eq_of_le (show x 1 0 ≤ 4 - x 0 0 by linarith) with hl | he
            · linarith
            · exact False.elim (hn he))
        linarith
      · by_contra hn
        have hh := Real.log_lt_log (show 0 < x 1 1 + 1 by linarith [hx.1.1 1 1])
          (show x 1 1 + 1 < 4 - x 0 1 + 1 by
            rcases lt_or_eq_of_le (show x 1 1 ≤ 4 - x 0 1 by linarith) with hl | he
            · linarith
            · exact False.elim (hn he))
        linarith
    · have hB0 : B = 0 := by linarith
      have hApos : 0 < A := by linarith
      have hp : logPlanner A 0 = 4 := by
        simp only [logPlanner, add_zero, sub_zero]
        rw [mul_div_cancel_right₀ _ hApos.ne']
        norm_num
      rw [hB0, zero_div, add_zero, hp] at he0
      rw [hB0, hp] at he1
      constructor <;> linarith [hx.1.1 1 0, hx.1.1 1 1]
  funext h i
  fin_cases h <;> fin_cases i <;> simp [plannerAllocation, splitAllocation, ← he0, ← he1,
    h10.1, h10.2]

/-- Every member of the clipped planner family is efficient, including its endpoint cases. -/
theorem planner_efficient {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) :
    Efficient (plannerAllocation A B) := by
  refine ⟨planner_feasible A B, ?_⟩
  rintro y hy ⟨hw, h, hh⟩
  have he := planner_unique hA hB hAB hy
    (add_le_add (mul_le_mul_of_nonneg_left (hw 0) hA)
      (mul_le_mul_of_nonneg_left (hw 1) hB))
  rw [he] at hh
  exact lt_irrefl _ hh

/-- **Problem 15.11(a):** the entire efficient set, in exact boundary-inclusive formulas. -/
theorem problem_15_11a (x : Fin 2 → Fin 2 → ℝ) :
    Efficient x ↔ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < A + B ∧ x = plannerAllocation A B := by
  constructor
  · intro hx
    obtain ⟨w, hw, hne, hmax⟩ := efficient_weights hx
    have hpos : 0 < w 0 + w 1 := by
      by_contra hn
      apply hne
      funext i
      fin_cases i <;> simp <;> linarith [hw 0, hw 1]
    refine ⟨w 0, w 1, hw 0, hw 1, hpos, planner_unique (hw 0) (hw 1) hpos hx.1 ?_⟩
    simpa [Fin.sum_univ_two] using hmax _ (planner_feasible (w 0) (w 1))
  · rintro ⟨A, B, hA, hB, hAB, rfl⟩
    exact planner_efficient hA hB hAB

end Kreps.EfficiencyAndCore.ExternalityExample
