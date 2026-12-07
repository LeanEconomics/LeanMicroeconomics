/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.ConstrainedWelfare
import TimeAndUncertainty.GeneralEquilibrium.Basic

/-!
# The constrained welfare theorem with firms

Kreps I, Problem 16.13, p. 436, extending Definition 16.14 and Proposition 16.15,
pp. 422–423. The underlying economy is the attributed Chapter 14 Economy, with
its original consumption and production sets, endowments and ownership shares.
Net trades and firm plans belong to one fixed subspace. Prices are a linear
functional there; firms maximize profit and consumers receive their ownership
shares of those profits. Aggregate clearing permits free disposal.

The welfare proof requires constrained local insatiability and nonnegative
subspace prices, but no convexity or positive commodity-price assumption. The
full-subspace model is proved equivalent to the existing Chapter 14 equilibrium.
With no firms it is equivalent to the existing constrained exchange model. This
is an all-markets-at-once result; dynamic financing and the firms meta-proposition
in Problem 16.15 remain separate obligations.
-/

namespace Kreps.TimeAndUncertainty

open Kreps.TimeAndUncertainty.GeneralEquilibrium

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Feasible subspace net trades in the existing Chapter 14 consumption space, after adding the
original endowment. -/
def constrainedConsumptionSet (E : Economy H F k) (M : Submodule ℝ (Fin k → ℝ))
    (h : H) : Set M := {m | E.endowment h + (m : Fin k → ℝ) ∈ E.consumption h}

/-- The original consumer utility evaluated at endowment plus a subspace net trade. -/
def constrainedNetUtility (E : Economy H F k) (M : Submodule ℝ (Fin k → ℝ))
    (h : H) (m : M) : ℝ := E.utility h (E.endowment h + (m : Fin k → ℝ))

/-- Endogenous profit income using exactly the original economy's ownership shares. -/
noncomputable def constrainedProfitIncome (E : Economy H F k)
    {M : Submodule ℝ (Fin k → ℝ)} (p : M →ₗ[ℝ] ℝ) (z : F → M) (h : H) : ℝ :=
  ∑ f, E.share h f * p (z f)

variable (E : Economy H F k) (M : Submodule ℝ (Fin k → ℝ))
  (p : M →ₗ[ℝ] ℝ) (m : H → M) (z : F → M)

/-- Problem 16.13 production extension: consumers and firms trade in the same fixed subspace,
maximize at the same linear price, distribute profits by original shares, and clear with
free disposal. -/
structure ConstrainedProductionEquilibrium : Prop where
  consumption_mem : ∀ h, m h ∈ constrainedConsumptionSet E M h
  budget : ∀ h, p (m h) ≤ constrainedProfitIncome E p z h
  consumer_optimal : ∀ h v, v ∈ constrainedConsumptionSet E M h →
    p v ≤ constrainedProfitIncome E p z h →
    constrainedNetUtility E M h v ≤ constrainedNetUtility E M h (m h)
  production_mem : ∀ f, (z f : Fin k → ℝ) ∈ E.production f
  firm_optimal : ∀ f (v : M), (v : Fin k → ℝ) ∈ E.production f → p v ≤ p (z f)
  clearing : ∀ i, ∑ h, (m h : Fin k → ℝ) i ≤ ∑ f, (z f : Fin k → ℝ) i

/-- Full ownership of each firm makes total profit income equal aggregate firm profit. -/
theorem constrained_profit_income_sum :
    (∑ h, constrainedProfitIncome E p z h) = ∑ f, p (z f) := by
  simp only [constrainedProfitIncome]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, E.share_sum, one_mul]

/-- Constrained local insatiability forces every feasible weak improvement to cost at least the
consumer's full profit income. -/
theorem constrained_weak_improvement_cost {N : Type*} [Fintype N]
    {M : Submodule ℝ (N → ℝ)} {X : Set M} {u : M → ℝ} {p : M →ₗ[ℝ] ℝ}
    {m x : M} {income : ℝ} (hl : ConstrainedLNS X u)
    (ho : ∀ v ∈ X, p v ≤ income → u v ≤ u m) (hx : x ∈ X) (hu : u m ≤ u x) :
    income ≤ p x := by
  by_contra hn
  have ho' : IsOpen {v : M | p v < income} :=
    isOpen_lt p.continuous_of_finiteDimensional continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho' x (lt_of_not_ge hn)
  obtain ⟨v, hv, hd, hu'⟩ := hl x hx ε hε
  exact (not_lt_of_ge (ho v hv (hb hd).le)) (hu.trans_lt hu')

/-- Problem 16.13, p. 436: the first constrained welfare theorem with firms, arbitrary
production sets and original private ownership. No feasible constrained
production/allocation Pareto dominates equilibrium. -/
theorem problem_16_13_production (he : ConstrainedProductionEquilibrium E M p m z)
    (hp : NonnegativePrice p)
    (hl : ∀ h, ConstrainedLNS (constrainedConsumptionSet E M h) (constrainedNetUtility E M h))
    {v : H → M} {w : F → M} (hv : ∀ h, v h ∈ constrainedConsumptionSet E M h)
    (hw : ∀ f, (w f : Fin k → ℝ) ∈ E.production f)
    (hc : ∀ i, ∑ h, (v h : Fin k → ℝ) i ≤ ∑ f, (w f : Fin k → ℝ) i) :
    ¬ ((∀ h, constrainedNetUtility E M h (m h) ≤ constrainedNetUtility E M h (v h)) ∧
      ∃ h, constrainedNetUtility E M h (m h) < constrainedNetUtility E M h (v h)) := by
  rintro ⟨hweak, j, hj⟩
  have hcost (h : H) : constrainedProfitIncome E p z h ≤ p (v h) :=
    constrained_weak_improvement_cost (hl h) (he.consumer_optimal h) (hv h) (hweak h)
  have hstrict : constrainedProfitIncome E p z j < p (v j) := by
    by_contra hn
    exact (not_lt_of_ge (he.consumer_optimal j (v j) (hv j) (le_of_not_gt hn))) hj
  have htotal : (∑ f, p (z f)) < ∑ h, p (v h) := by
    rw [← constrained_profit_income_sum E M p z]
    exact Finset.sum_lt_sum (fun h _ => hcost h) ⟨j, Finset.mem_univ _, hstrict⟩
  have hmono : (∑ h, p (v h)) ≤ ∑ f, p (w f) := by
    have hpos : ∀ i, 0 ≤ (((∑ f, w f) - ∑ h, v h : M) : Fin k → ℝ) i := by
      intro i
      simpa using sub_nonneg.mpr (hc i)
    have h := hp ((∑ f, w f) - ∑ h, v h) hpos
    simpa only [map_sub, map_sum, sub_nonneg] using h
  have hprofit : (∑ f, p (w f)) ≤ ∑ f, p (z f) :=
    Finset.sum_le_sum (fun f _ => he.firm_optimal f (w f) (hw f))
  exact (not_lt_of_ge (hmono.trans hprofit)) htotal

/-- Restrict an ordinary commodity-price vector to a linear functional on the tradable subspace. -/
noncomputable def commoditySubspacePrice (q : Fin k → ℝ) : M →ₗ[ℝ] ℝ where
  toFun v := q ⬝ᵥ (v : Fin k → ℝ)
  map_add' v w := by simp [dotProduct_add]
  map_smul' a v := by simp [dotProduct_smul]

/-- Nonnegative commodity prices induce a nonnegative linear price on every subspace. -/
theorem commoditySubspacePrice_nonnegative {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) :
    NonnegativePrice (commoditySubspacePrice M q) := by
  intro v hv
  change 0 ≤ ∑ i, q i * (v : Fin k → ℝ) i
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hv i))

/-- Every Chapter 14 equilibrium whose net trades and production lie in the subspace is an
equilibrium of the constrained production model. -/
theorem walrasian_to_constrainedProduction {q : Fin k → ℝ}
    (he : WalrasianEquilibrium E q
      (fun h => E.endowment h + (m h : Fin k → ℝ)) (fun f => (z f : Fin k → ℝ))) :
    ConstrainedProductionEquilibrium E M (commoditySubspacePrice M q) m z := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem,
    (fun f v hv => he.firm_optimal f v hv), ?_⟩
  · intro h
    have hb := he.budget h
    change q ⬝ᵥ (m h : Fin k → ℝ) ≤ ∑ f, E.share h f * (q ⬝ᵥ (z f : Fin k → ℝ))
    simpa only [wealth, dotProduct_add, add_le_add_iff_left] using hb
  · intro h v hv hb
    apply he.consumer_optimal h _ hv
    simp only [dotProduct_add, wealth, add_le_add_iff_left]
    exact hb
  · intro i
    have hi := he.clearing i
    simpa only [Pi.add_apply, Finset.sum_add_distrib, add_le_add_iff_left] using hi

/-- With every commodity tradable, a constrained production equilibrium is an actual Chapter 14
Walrasian equilibrium. -/
theorem constrainedProduction_top_to_walrasian {q : Fin k → ℝ}
    {m : H → (⊤ : Submodule ℝ (Fin k → ℝ))} {z : F → (⊤ : Submodule ℝ (Fin k → ℝ))}
    (he : ConstrainedProductionEquilibrium E ⊤ (commoditySubspacePrice ⊤ q) m z) :
    WalrasianEquilibrium E q
      (fun h => E.endowment h + (m h : Fin k → ℝ)) (fun f => (z f : Fin k → ℝ)) := by
  refine ⟨he.consumption_mem, ?_, ?_, he.production_mem, ?_, ?_⟩
  · intro h
    have hb := he.budget h
    change q ⬝ᵥ (m h : Fin k → ℝ) ≤ ∑ f, E.share h f * (q ⬝ᵥ (z f : Fin k → ℝ)) at hb
    simpa only [wealth, dotProduct_add, add_le_add_iff_left] using hb
  · intro h y hy hb
    let v : (⊤ : Submodule ℝ (Fin k → ℝ)) := ⟨y - E.endowment h, Submodule.mem_top⟩
    have hv : E.endowment h + (v : Fin k → ℝ) = y := by dsimp [v]; abel
    have hc : v ∈ constrainedConsumptionSet E ⊤ h := by
      change E.endowment h + (v : Fin k → ℝ) ∈ E.consumption h
      rw [hv]
      exact hy
    have hbudget : commoditySubspacePrice ⊤ q v ≤ constrainedProfitIncome E
        (commoditySubspacePrice ⊤ q) z h := by
      change q ⬝ᵥ (y - E.endowment h) ≤ ∑ f, E.share h f * (q ⬝ᵥ (z f : Fin k → ℝ))
      rw [dotProduct_sub]
      exact sub_le_iff_le_add.mpr (by simpa only [wealth, add_comm] using hb)
    have hh := he.consumer_optimal h v hc hbudget
    simpa only [constrainedNetUtility, hv] using hh
  · intro f y hy
    exact he.firm_optimal f ⟨y, Submodule.mem_top⟩ hy
  · intro i
    simpa only [Pi.add_apply, Finset.sum_add_distrib, add_le_add_iff_left] using he.clearing i

/-- The full-subspace model is equivalent to the existing Chapter 14 equilibrium definition,
with the exact original budgets, ownership, production and clearing. -/
theorem constrainedProduction_top_iff {q : Fin k → ℝ}
    {m : H → (⊤ : Submodule ℝ (Fin k → ℝ))} {z : F → (⊤ : Submodule ℝ (Fin k → ℝ))} :
    ConstrainedProductionEquilibrium E ⊤ (commoditySubspacePrice ⊤ q) m z ↔
      WalrasianEquilibrium E q
        (fun h => E.endowment h + (m h : Fin k → ℝ)) (fun f => (z f : Fin k → ℝ)) :=
  ⟨constrainedProduction_top_to_walrasian E, walrasian_to_constrainedProduction E ⊤ m z⟩

/-- Ordinary local insatiability transports to endowment-relative net trades in the full
subspace. -/
theorem constrainedLNS_top_of_local_insatiability (h : H)
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    ConstrainedLNS (constrainedConsumptionSet E ⊤ h) (constrainedNetUtility E ⊤ h) := by
  intro v hv ε hε
  obtain ⟨y, hy, hd, hu'⟩ := hu (E.endowment h + (v : Fin k → ℝ)) hv ε hε
  let w : (⊤ : Submodule ℝ (Fin k → ℝ)) := ⟨y - E.endowment h, Submodule.mem_top⟩
  have hw : E.endowment h + (w : Fin k → ℝ) = y := by dsimp [w]; abel
  refine ⟨w, ?_, ?_, ?_⟩
  · change E.endowment h + (w : Fin k → ℝ) ∈ E.consumption h
    rwa [hw]
  · change ‖y - E.endowment h - (v : Fin k → ℝ)‖ < ε
    rw [dist_eq_norm] at hd
    convert hd using 1
    congr 1
    abel
  · change E.utility h (E.endowment h + (v : Fin k → ℝ)) <
      E.utility h (E.endowment h + (w : Fin k → ℝ))
    rwa [hw]

/-- With no firms and orthant consumption spaces, the production model is equivalent to the
existing Definition 16.14 constrained exchange model. -/
theorem constrainedProduction_no_firms (E : Economy H Empty k)
    (M : Submodule ℝ (Fin k → ℝ)) (p : M →ₗ[ℝ] ℝ) (m : H → M) (z : Empty → M)
    (hX : ∀ h, E.consumption h = {x | ∀ i, 0 ≤ x i}) :
    ConstrainedProductionEquilibrium E M p m z ↔
      ConstrainedEquilibrium M E.endowment (constrainedNetUtility E M) p m := by
  have hfeas (h : H) (v : M) :
      v ∈ constrainedConsumptionSet E M h ↔ v ∈ netTradeSet M (E.endowment h) := by
    simp only [constrainedConsumptionSet, hX, Set.mem_ofPred, Pi.add_apply, netTradeSet]
  constructor
  · intro he
    refine ⟨fun h => (hfeas h _).mp (he.consumption_mem h), ?_, ?_, ?_⟩
    · intro h
      simpa [constrainedProfitIncome] using he.budget h
    · intro h v hv hb
      exact he.consumer_optimal h v ((hfeas h v).mpr hv)
        (by simpa [constrainedProfitIncome] using hb)
    · simpa using he.clearing
  · intro he
    refine ⟨fun h => (hfeas h _).mpr (he.feasible h), ?_, ?_,
      (fun f => nomatch f), (fun f => nomatch f), ?_⟩
    · intro h
      simpa [constrainedProfitIncome] using he.budget h
    · intro h v hv hb
      exact he.optimal h v ((hfeas h v).mp hv)
        (by simpa [constrainedProfitIncome] using hb)
    · simpa using he.clearing

end Kreps.TimeAndUncertainty
