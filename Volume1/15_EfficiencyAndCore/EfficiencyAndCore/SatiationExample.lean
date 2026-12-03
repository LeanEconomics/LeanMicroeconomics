/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.QuasiEquilibrium

/-!
# The literal Alice–Bob example of Problem 15.2

Kreps I, Problem 15.2, pp. 383–384. Alice has square-root utility and endowment `(2,0)`.
Bob has the printed cubic utility and endowment `(1,3)`. At prices `(1,1)` both consume
`(1,1)`, leaving resources unused. Giving Alice `(2,2)` is a strict Pareto improvement.
Bob's local satiation explains why Proposition 15.2 does not apply.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

/-- Alice's square-root utility in the printed example. -/
noncomputable def aliceUtility (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0) + Real.sqrt (x 1)

/-- Bob's printed one-good cubic summand. -/
def bobCubic (t : ℝ) : ℝ := t ^ 3 - 9 * t ^ 2 + 15 * t

/-- Bob's utility, the sum of his cubic evaluations of both goods. -/
def bobUtility (x : Fin 2 → ℝ) : ℝ := bobCubic (x 0) + bobCubic (x 1)

/-- The exact economy in Problem 15.2; consumer `0` is Alice and `1` is Bob. -/
noncomputable def aliceBobEconomy : Economy (Fin 2) Empty 2 where
  consumption := fun _ => nonnegOrthant 2
  utility := ![aliceUtility, bobUtility]
  endowment := ![![2, 0], ![1, 3]]
  endowment_mem := by intro h; fin_cases h <;> intro i <;> fin_cases i <;> norm_num
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The example satisfies the chapter's standing assumptions, including continuity. -/
theorem aliceBobEconomy_standing : Standing aliceBobEconomy := by
  refine ⟨fun _ => rfl, ?_, fun f => nomatch f⟩
  intro h
  fin_cases h
  · exact ((continuous_apply 0).sqrt.add (continuous_apply 1).sqrt).continuousOn
  · change ContinuousOn (fun x : Fin 2 → ℝ => bobCubic (x 0) + bobCubic (x 1)) _
    unfold bobCubic
    fun_prop

/-- On Alice's budget of two units, the square-root sum is bounded by two. -/
theorem alice_budget_bound {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 2) : aliceUtility x ≤ 2 := by
  have ha := Real.sq_sqrt (hx 0)
  have hb' := Real.sq_sqrt (hx 1)
  have h0 := Real.sqrt_nonneg (x 0)
  have h1 := Real.sqrt_nonneg (x 1)
  have hd := sq_nonneg (Real.sqrt (x 0) - Real.sqrt (x 1))
  unfold aliceUtility
  nlinarith

/-- The cubic's local maximum is seven on the entire interval relevant to Bob's budget. -/
theorem bob_cubic_bound {t : ℝ} (ht : t ≤ 4) : bobCubic t ≤ 7 := by
  have hp : 0 ≤ (t - 1) ^ 2 * (7 - t) := mul_nonneg (sq_nonneg _) (by linarith)
  unfold bobCubic
  nlinarith

/-- Bob's utility is at most fourteen throughout his budget set at prices `(1,1)`. -/
theorem bob_budget_bound {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 4) : bobUtility x ≤ 14 := by
  have h0 : x 0 ≤ 4 := by linarith [hx 1]
  have h1 : x 1 ≤ 4 := by linarith [hx 0]
  unfold bobUtility
  linarith [bob_cubic_bound h0, bob_cubic_bound h1]

/-- Alice's maximizer on her printed budget is unique. -/
theorem alice_budget_unique {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 2) (hu : 2 ≤ aliceUtility x) : x = ![1, 1] := by
  have ha := Real.sq_sqrt (hx 0)
  have hb' := Real.sq_sqrt (hx 1)
  have h0 := Real.sqrt_nonneg (x 0)
  have h1 := Real.sqrt_nonneg (x 1)
  have heq : Real.sqrt (x 0) + Real.sqrt (x 1) = 2 :=
    le_antisymm (alice_budget_bound hx hb) hu
  have hs0 : Real.sqrt (x 0) = 1 := by
    nlinarith [sq_nonneg (Real.sqrt (x 0) - 1), sq_nonneg (Real.sqrt (x 1) - 1)]
  have hs1 : Real.sqrt (x 1) = 1 := by linarith
  ext i
  fin_cases i
  · change x 0 = 1
    nlinarith
  · change x 1 = 1
    nlinarith

/-- The value seven is attained by Bob's cubic only at one within his budget range. -/
theorem bob_cubic_unique {t : ℝ} (ht : t ≤ 4) (hu : bobCubic t = 7) : t = 1 := by
  have hf : (t - 1) ^ 2 * (7 - t) = 0 := by unfold bobCubic at hu; nlinarith
  have hs : (t - 1) ^ 2 = 0 := (mul_eq_zero.mp hf).resolve_right (by linarith)
  nlinarith [sq_nonneg (t - 1)]

/-- Bob's maximizer on his printed budget is unique despite his local satiation. -/
theorem bob_budget_unique {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (hb : x 0 + x 1 ≤ 4) (hu : 14 ≤ bobUtility x) : x = ![1, 1] := by
  have h0 : x 0 ≤ 4 := by linarith [hx 1]
  have h1 : x 1 ≤ 4 := by linarith [hx 0]
  have hc0 := bob_cubic_bound h0
  have hc1 := bob_cubic_bound h1
  have he0 : bobCubic (x 0) = 7 := by unfold bobUtility at hu; linarith
  have he1 : bobCubic (x 1) = 7 := by unfold bobUtility at hu; linarith
  ext i
  fin_cases i
  · exact bob_cubic_unique h0 he0
  · exact bob_cubic_unique h1 he1

/-- **Problem 15.2(a):** at prices `(1,1)`, both consumers optimally choose `(1,1)`. -/
theorem problem_15_2a :
    WalrasianEquilibrium aliceBobEconomy ![1, 1] (fun _ => ![1, 1]) Empty.elim := by
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h i
    fin_cases i <;> norm_num
  · intro h
    fin_cases h <;> norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two]
  · intro h y hy hb
    fin_cases h
    · have hbudget : y 0 + y 1 ≤ 2 := by
        norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
        exact hb
      convert alice_budget_bound hy hbudget using 1 <;> norm_num [aliceBobEconomy, aliceUtility]
    · have hbudget : y 0 + y 1 ≤ 4 := by
        norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
        exact hb
      convert bob_budget_bound hy hbudget using 1 <;>
        norm_num [aliceBobEconomy, bobUtility, bobCubic]
  · intro i
    fin_cases i <;> norm_num [aliceBobEconomy, Fin.sum_univ_two]

/-- The displayed consumption allocation is the only equilibrium allocation at `(1,1)`. -/
theorem aliceBob_equilibrium_unique {x : Fin 2 → Fin 2 → ℝ} {z : Empty → Fin 2 → ℝ}
    (he : WalrasianEquilibrium aliceBobEconomy ![1, 1] x z) : x = fun _ => ![1, 1] := by
  funext h
  have hb := he.budget h
  have ho := he.consumer_optimal h ![1, 1] (by
    intro i; fin_cases i <;> norm_num [aliceBobEconomy]) (by
    fin_cases h <;> norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two])
  fin_cases h
  · apply alice_budget_unique (he.consumption_mem 0)
    · norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
      exact hb
    · norm_num [aliceBobEconomy, aliceUtility] at ho
      exact ho
  · apply bob_budget_unique (he.consumption_mem 1)
    · norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb
      exact hb
    · norm_num [aliceBobEconomy, bobUtility, bobCubic] at ho
      exact ho

/-- Giving Alice all of the unused goods while retaining Bob's bundle is feasible. -/
theorem aliceBob_improvement_feasible :
    SociallyFeasible aliceBobEconomy ![![2, 2], ![1, 1]] := by
  refine ⟨?_, Empty.elim, (fun f => nomatch f), ?_⟩
  · intro h i
    fin_cases h <;> fin_cases i <;> norm_num [aliceBobEconomy]
  · intro i
    fin_cases i <;> norm_num [aliceBobEconomy, Fin.sum_univ_two]

/-- The feasible improvement makes Alice strictly better off and leaves Bob indifferent. -/
theorem aliceBob_improvement_dominates :
    ParetoDominates aliceBobEconomy ![![2, 2], ![1, 1]] (fun _ => ![1, 1]) := by
  have hs : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  constructor
  · intro h
    fin_cases h
    · simp [aliceBobEconomy, aliceUtility]
      linarith
    · exact le_rfl
  · refine ⟨0, ?_⟩
    simp [aliceBobEconomy, aliceUtility]
    linarith

/-- **Problem 15.2(b):** the exhibited equilibrium allocation is not Pareto efficient. -/
theorem problem_15_2b : ¬ ParetoEfficient aliceBobEconomy (fun _ => ![1, 1]) := by
  intro he
  exact he.2 _ aliceBob_improvement_feasible aliceBob_improvement_dominates

/-- **Problem 15.2(c):** Bob is not locally insatiable, as his unspent equilibrium wealth
also certifies directly through the budget-exhaustion theorem of Chapter 14. -/
theorem problem_15_2c :
    ¬ LocallyInsatiableOn (aliceBobEconomy.consumption 1) (aliceBobEconomy.utility 1) := by
  intro hu
  have hb := proposition_14_4b problem_15_2a hu
  norm_num [wealth, aliceBobEconomy, dotProduct, Fin.sum_univ_two] at hb

end Kreps.EfficiencyAndCore
