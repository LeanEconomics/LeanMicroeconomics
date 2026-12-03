/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GeneralEquilibrium.BoundedEquilibriumExistence

/-!
# Why the bounded game uses maximized profits

Kreps I, Problem 14.7, p. 356. A one-consumer, one-firm, one-good economy satisfies every
primitive assumption of Proposition 14.9: `X=[0,2]`, `e=1`, `u(x)=x`, `Z=[-2,0]`, full ownership.
At price one the firm's feasible action `z=-2` would give the consumer wealth `-1`, making
the modified constraint empty. Maximized profit is zero and the original budget is nonempty.
Thus the proposed replacement destroys a hypothesis needed for Proposition 14.8 away from
equilibrium, even in an economy satisfying all the bounded-economy assumptions.
-/

namespace Kreps.GeneralEquilibrium

/-- The compact one-good economy used to test the modified constraint in Problem 14.7. -/
def lossActionEconomy : Economy Unit Unit 1 where
  consumption := fun _ => Set.Icc 0 2
  utility := fun _ x => x 0
  endowment := fun _ _ => 1
  endowment_mem := by intro h; constructor <;> intro i <;> norm_num
  production := fun _ => Set.Icc (fun _ => -2) 0
  production_nonempty := by intro f; exact ⟨0, by constructor <;> intro i <;> norm_num⟩
  share := fun _ _ => 1
  share_nonneg := by intros; norm_num
  share_sum := by intro f; simp

/-- The example satisfies every hypothesis of the bounded-economy existence theorem. -/
theorem lossActionEconomy_hyp : BoundedEconomyHyp lossActionEconomy := by
  constructor
  · intro h; exact isCompact_Icc
  · intro h; exact convex_Icc _ _
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩
    intro y hy
    have hb : ∀ i, |y i - 1| < 1 := by
      intro i
      have hi := norm_le_pi_norm (y - fun _ : Fin 1 => (1 : ℝ)) i
      have hd : ‖y - fun _ : Fin 1 => (1 : ℝ)‖ < 1 := by
        simpa only [Metric.mem_ball, dist_eq_norm, lossActionEconomy] using hy
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hi.trans_lt hd
    constructor
    · intro i
      change (0 : ℝ) ≤ y i
      have hi := (abs_lt.mp (hb i)).1
      linarith
    · intro i
      change y i ≤ (2 : ℝ)
      have hi := (abs_lt.mp (hb i)).2
      linarith
  · intro h; exact (continuous_apply 0).continuousOn
  · intro h
    change QuasiconcaveOn ℝ (Set.Icc (0 : Fin 1 → ℝ) 2) (fun x => x 0)
    simpa only [dotProduct, Fin.sum_univ_one, one_mul] using
      dotProduct_quasiconcave (convex_Icc (0 : Fin 1 → ℝ) 2) (fun _ => 1)
  · intro f; exact isCompact_Icc
  · intro f; exact convex_Icc _ _
  · intro f; constructor <;> intro i <;> norm_num

/-- The example has a Walrasian equilibrium by the primitive existence theorem. -/
theorem lossActionEconomy_equilibrium :
    ∃ p ∈ priceSimplex 1, ∃ x z, WalrasianEquilibrium lossActionEconomy p x z :=
  proposition_14_9 lossActionEconomy_hyp (by norm_num)

/-- The firm is allowed to undertake the loss-making action `-2`. -/
theorem lossAction_feasible : (fun _ : Fin 1 => (-2 : ℝ)) ∈ lossActionEconomy.production () := by
  constructor <;> intro i <;> norm_num

/-- The profit-maximizing firm instead chooses zero production and earns zero profit. -/
theorem lossAction_maximizedProfit :
    boundedProfit lossActionEconomy () (fun _ => 1) = 0 := by
  have hz : (0 : Fin 1 → ℝ) ∈ lossActionEconomy.production () :=
    lossActionEconomy_hyp.production_zero ()
  have hm : ∀ y ∈ lossActionEconomy.production (), (fun _ => (1 : ℝ)) ⬝ᵥ y ≤
      (fun _ => (1 : ℝ)) ⬝ᵥ (0 : Fin 1 → ℝ) := by
    intro y hy
    simpa only [dotProduct, Fin.sum_univ_one, one_mul, Pi.zero_apply] using hy.2 0
  simpa only [dotProduct_zero] using boundedProfit_eq_of_max lossActionEconomy_hyp hz hm

/-- The original game gives the consumer wealth exactly one. -/
theorem lossAction_original_wealth_one :
    boundedWealth lossActionEconomy () (fun _ => 1) = 1 := by
  simp only [boundedWealth, Fintype.sum_unique]
  rw [lossAction_maximizedProfit]
  norm_num [lossActionEconomy, dotProduct]

/-- With maximized profits, the consumer's wealth is one and her endowment is affordable. -/
theorem lossAction_original_budget_nonempty :
    (linearBudget (lossActionEconomy.consumption ())
      (boundedWealth lossActionEconomy ()) (fun _ => 1)).Nonempty := by
  refine ⟨fun _ => 1, lossActionEconomy.endowment_mem (), ?_⟩
  exact endowment_value_le_boundedWealth lossActionEconomy_hyp () _

/-- Problem 14.7: using the firm's current feasible action instead of its maximized profit
can make the consumer's budget set empty, invalidating the nonempty-constraint hypothesis. -/
theorem problem_14_7_current_profit_budget_empty :
    {y : Fin 1 → ℝ | y ∈ lossActionEconomy.consumption () ∧
      (fun _ => (1 : ℝ)) ⬝ᵥ y ≤
        wealth lossActionEconomy (fun _ => 1) (fun _ _ => -2) ()} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hl : 0 ≤ y 0 := hy.1.1 0
  have hb := hy.2
  norm_num [wealth, lossActionEconomy, dotProduct, Fin.sum_univ_one] at hb
  linarith

end Kreps.GeneralEquilibrium
