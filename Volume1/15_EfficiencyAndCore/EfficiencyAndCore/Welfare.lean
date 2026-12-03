/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.GeneralEquilibrium.Basic
import EfficiencyAndCore.ClassicalDemand.Basic

/-!
# Welfare and supporting prices

Kreps I, Assumption 15.1, Proposition 15.2 and equations (15.1)–(15.2), pp. 359–362.
The economy, endogenous wealth and equilibrium definitions are the local Chapter 14 copies.
Prices may have zero coordinates. Feasibility uses the book's free-disposal inequality.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Assumption 15.1 together with the orthant consumption convention. -/
def Standing (E : Economy H F k) : Prop :=
  (∀ h, E.consumption h = ConsumerChoice.nonnegOrthant k) ∧
    (∀ h, ContinuousOn (E.utility h) (E.consumption h)) ∧
      ∀ f, IsClosed (E.production f)

/-- A strict Pareto improvement: everyone weakly gains and someone strictly gains. -/
def ParetoDominates (E : Economy H F k) (y x : H → Fin k → ℝ) : Prop :=
  (∀ h, E.utility h (x h) ≤ E.utility h (y h)) ∧
    ∃ h, E.utility h (x h) < E.utility h (y h)

/-- Pareto efficiency within the socially feasible allocations, p. 360. -/
def ParetoEfficient (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ y, SociallyFeasible E y → ¬ ParetoDominates E y x

/-- The aggregate production-feasibility set permits negative coordinates, p. 359. -/
def AggregateFeasible (E : Economy H F k) : Set (Fin k → ℝ) :=
  {y | ∃ z : F → Fin k → ℝ, (∀ f, z f ∈ E.production f) ∧
    ∀ i, y i ≤ (∑ h, E.endowment h i) + ∑ f, z f i}

/-- The aggregate bundle of a feasible consumption allocation is technologically feasible. -/
theorem sociallyFeasible_sum {E : Economy H F k} {x} (hx : SociallyFeasible E x) :
    (∑ h, x h) ∈ AggregateFeasible E := by
  obtain ⟨_, z, hz, hc⟩ := hx
  exact ⟨z, hz, by simpa using hc⟩

/-- Local insatiability supplies a better bundle without crossing a strict budget bound. -/
theorem better_cheaper {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hu : LocallyInsatiableOn X u) {p x : Fin k → ℝ} {w : ℝ}
    (hx : x ∈ X) (hw : p ⬝ᵥ x < w) :
    ∃ y ∈ X, p ⬝ᵥ y < w ∧ u x < u y := by
  have ho : IsOpen {y : Fin k → ℝ | p ⬝ᵥ y < w} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho x hw
  obtain ⟨y, hy, hd, hu'⟩ := hu x hx ε hε
  exact ⟨y, hy, hb hd, hu'⟩

/-- A weakly preferred bundle cannot cost less than equilibrium wealth, p. 361. -/
theorem weakly_preferred_cost {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) {y : Fin k → ℝ}
    (hy : y ∈ E.consumption h) (hbetter : E.utility h (x h) ≤ E.utility h y) :
    wealth E p z h ≤ p ⬝ᵥ y := by
  by_contra hn
  obtain ⟨y', hy', hb, hs⟩ := better_cheaper hu hy (lt_of_not_ge hn)
  exact (not_lt_of_ge (he.consumer_optimal h y' hy' hb.le)) (hbetter.trans_lt hs)

/-- A strictly preferred bundle costs strictly more than equilibrium wealth, p. 361. -/
theorem strictly_preferred_cost {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {h : H} {y : Fin k → ℝ}
    (hy : y ∈ E.consumption h) (hbetter : E.utility h (x h) < E.utility h y) :
    wealth E p z h < p ⬝ᵥ y := by
  by_contra hn
  exact (not_lt_of_ge (he.consumer_optimal h y hy (le_of_not_gt hn))) hbetter

/-- Nonnegative prices preserve the coordinatewise feasibility order. -/
theorem dot_mono {p a b : Fin k → ℝ} (hp : 0 ≤ p) (hab : a ≤ b) :
    p ⬝ᵥ a ≤ p ⬝ᵥ b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (hp i)

/-- **Equation (15.1):** aggregate feasible goods cannot exceed aggregate equilibrium wealth. -/
theorem equation_15_1 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p) {y : Fin k → ℝ}
    (hy : y ∈ AggregateFeasible E) : p ⬝ᵥ y ≤ ∑ h, wealth E p z h := by
  obtain ⟨z', hz', hc⟩ := hy
  have hbound : y ≤ (∑ h, E.endowment h) + ∑ f, z' f := by
    intro i
    simpa using hc i
  calc p ⬝ᵥ y ≤ p ⬝ᵥ ((∑ h, E.endowment h) + ∑ f, z' f) := dot_mono hp hbound
    _ = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z' f := by
      rw [dotProduct_add, dotProduct_sum, dotProduct_sum]
    _ ≤ (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f :=
      add_le_add le_rfl (Finset.sum_le_sum fun f _ => he.firm_optimal f _ (hz' f))
    _ = _ := (aggregate_wealth E p z).symm

/-- **Equation (15.2):** any Pareto-improving allocation costs more than total wealth. -/
theorem equation_15_2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {y}
    (hy : ∀ h, y h ∈ E.consumption h) (hd : ParetoDominates E y x) :
    (∑ h, wealth E p z h) < p ⬝ᵥ (∑ h, y h) := by
  rw [dotProduct_sum]
  obtain ⟨hw, h, hh⟩ := hd
  exact Finset.sum_lt_sum (fun h _ => weakly_preferred_cost he (hu h) (hy h) (hw h))
    ⟨h, Finset.mem_univ h, strictly_preferred_cost he (hy h) hh⟩

/-- **Proposition 15.2:** every nonnegative-price equilibrium with locally insatiable
consumers is Pareto efficient. No convexity or strict positivity of prices is needed. -/
theorem proposition_15_2 {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    ParetoEfficient E x := by
  refine ⟨he.sociallyFeasible, fun y hy hd => ?_⟩
  exact (not_lt_of_ge (equation_15_1 he hp (sociallyFeasible_sum hy)))
    (equation_15_2 he hu hy.1 hd)

/-- The Euclidean local-insatiability definition used in demand theory implies the
ambient-metric definition used by Chapter 14. -/
theorem locallyInsatiable_of_demand {X : Set (Fin k → ℝ)} {u}
    (hu : ClassicalDemand.LocallyNonsatiated X (ClassicalDemand.utilityPref u)) :
    LocallyInsatiableOn X u := by
  intro x hx ε hε
  obtain ⟨y, hy, hd, hs⟩ := hu x hx (ε / 2) (half_pos hε)
  refine ⟨y, hy, (ClassicalDemand.dist_le_euclidDist y x).trans_lt ?_, ?_⟩
  · exact hd.trans_lt (half_lt_self hε)
  · exact lt_of_not_ge hs.2

/-- The reverse bridge; the equivalent finite-dimensional norms preserve local insatiability. -/
theorem demand_locallyNonsatiated {X : Set (Fin k → ℝ)} {u}
    (hu : LocallyInsatiableOn X u) :
    ClassicalDemand.LocallyNonsatiated X (ClassicalDemand.utilityPref u) := by
  intro x hx ε hε
  have hd : 0 < Real.sqrt k + 1 := by positivity
  obtain ⟨y, hy, hdist, hbetter⟩ := hu x hx (ε / (Real.sqrt k + 1)) (div_pos hε hd)
  refine ⟨y, hy, ?_, hbetter.le, not_le_of_gt hbetter⟩
  have hmul := (lt_div_iff₀ hd).mp hdist
  have he := ClassicalDemand.euclidDist_le_sqrt_mul_dist y x
  nlinarith [dist_nonneg (x := y) (y := x)]

end Kreps.EfficiencyAndCore
