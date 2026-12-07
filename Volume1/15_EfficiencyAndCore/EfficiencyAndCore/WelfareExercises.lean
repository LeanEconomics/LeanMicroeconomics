/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Redistribution

/-!
# Feasibility conventions in welfare economics

Kreps I, p. 362 and Problem 15.1, p. 383. Restricting aggregate bundles to the orthant
does not change any feasible allocation or welfare conclusion. It does remove the direct
downward-comprehensiveness proof that an arbitrary separating normal is nonnegative.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Exact resource feasibility, excluding disposal. -/
def ExactlyFeasible (E : Economy H F k) (x : H → Fin k → ℝ) : Prop :=
  (∀ h, x h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ, (∀ f, z f ∈ E.production f) ∧
    (∑ h, x h) = (∑ h, E.endowment h) + ∑ f, z f

/-- Exact resource feasibility implies the book's disposal feasibility. -/
theorem exactlyFeasible_sociallyFeasible {E : Economy H F k} {x}
    (hx : ExactlyFeasible E x) : SociallyFeasible E x := by
  obtain ⟨hm, z, hz, he⟩ := hx
  refine ⟨hm, z, hz, fun i => ?_⟩
  have hh := congrFun he i
  simpa only [Finset.sum_apply, Pi.add_apply] using hh.le

/-- With exact resource feasibility, the technological value bound needs no sign restriction. -/
theorem exact_feasible_value {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {y} (hy : ExactlyFeasible E y) :
    p ⬝ᵥ (∑ h, y h) ≤ ∑ h, wealth E p z h := by
  obtain ⟨_, z', hz', hc⟩ := hy
  rw [hc, dotProduct_add, dotProduct_sum, dotProduct_sum, aggregate_wealth]
  exact add_le_add_right (Finset.sum_le_sum fun f _ => he.firm_optimal f _ (hz' f)) _

/-- The first welfare theorem with exact resource equality permits arbitrary real prices,
as noted on p. 362. Both the equilibrium allocation and comparison set use exact feasibility. -/
theorem first_welfare_exact {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hxe : ExactlyFeasible E x)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    ExactlyFeasible E x ∧ ∀ y, ExactlyFeasible E y → ¬ ParetoDominates E y x := by
  exact ⟨hxe, fun y hy hd => (not_lt_of_ge (exact_feasible_value he hy))
    (equation_15_2 he hu hy.1 hd)⟩

/-- The proposed replacement for the aggregate set in Problem 15.1. -/
def NonnegativeAggregateFeasible (E : Economy H F k) : Set (Fin k → ℝ) :=
  nonnegOrthant k ∩ AggregateFeasible E

/-- Restricting the aggregate set leaves feasible allocations exactly unchanged. -/
theorem problem_15_1_feasibility {E : Economy H F k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k) (x : H → Fin k → ℝ) :
    SociallyFeasible E x ↔ (∀ h, x h ∈ E.consumption h) ∧
      (∑ h, x h) ∈ NonnegativeAggregateFeasible E := by
  constructor
  · intro hx
    refine ⟨hx.1, (fun i => ?_), sociallyFeasible_sum hx⟩
    simp only [Finset.sum_apply]
    exact Finset.sum_nonneg fun h _ => (hX h ▸ hx.1 h) i
  · rintro ⟨hm, _, z, hz, hc⟩
    exact ⟨hm, z, hz, by simpa using hc⟩

/-- The restricted aggregate set remains convex under convex technologies. -/
theorem convex_nonnegativeAggregateFeasible (E : Economy H F k)
    (hY : ∀ f, Convex ℝ (E.production f)) : Convex ℝ (NonnegativeAggregateFeasible E) :=
  (convex_nonnegOrthant k).inter (convex_aggregateFeasible E hY)

/-- Problem 15.1's first-welfare value inequality is simply a restriction of the original. -/
theorem problem_15_1_value {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p) {y}
    (hy : y ∈ NonnegativeAggregateFeasible E) : p ⬝ᵥ y ≤ ∑ h, wealth E p z h :=
  equation_15_1 he hp hy.2

/-- The second welfare theorem still holds with the restricted feasible-allocation definition.
Its proof can use the original downward-comprehensive aggregate set to obtain positive signs. -/
theorem problem_15_1_second [Nonempty H] {E : Economy H F k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hY : ∀ f, Convex ℝ (E.production f))
    (hc : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ}
    (hxm : ∀ h, x h ∈ E.consumption h)
    (hxf : (∑ h, x h) ∈ NonnegativeAggregateFeasible E)
    (hx : ∀ y, (∀ h, y h ∈ E.consumption h) →
      (∑ h, y h) ∈ NonnegativeAggregateFeasible E → ¬ ParetoDominates E y x) :
    ∃ E' : Economy H F k, E'.consumption = E.consumption ∧ E'.utility = E.utility ∧
      E'.production = E.production ∧ (∑ h, E'.endowment h) = (∑ h, E.endowment h) ∧
      ∃ (p : Fin k → ℝ) (z : F → Fin k → ℝ), 0 ≤ p ∧ QuasiEquilibrium E' p x z := by
  apply proposition_15_6 hX hY hc hu
  refine ⟨(problem_15_1_feasibility hX x).mpr ⟨hxm, hxf⟩, fun y hy => ?_⟩
  exact hx y hy.1 ((problem_15_1_feasibility hX y).mp hy).2

/-- A separating normal for the restricted singleton feasible set need not be nonnegative:
utility `x₁-x₂` is continuous, linear and locally insatiable, and `(1,-1)` separates its
strict improvements over zero from the nonnegative feasible set `{0}`. -/
theorem problem_15_1_negative_normal :
    (∀ y : Fin 2 → ℝ, y ∈ ({0} : Set (Fin 2 → ℝ)) → ![1, -1] ⬝ᵥ y ≤ 0) ∧
    (∀ y : Fin 2 → ℝ, 0 < y 0 - y 1 → 0 < ![1, -1] ⬝ᵥ y) ∧
    ¬ (0 : Fin 2 → ℝ) ≤ ![1, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    simp [hy]
  · intro y hy
    simpa [dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hy
  · intro hp
    have hh := hp 1
    norm_num at hh

/-- Aggregate bundles arising from ordinary Pareto improvements: weak gains for all,
and a strict gain for at least one consumer, in contrast with `StrictlyPreferredAggregates`. -/
def ParetoImprovingAggregates (E : Economy H F k) (x : H → Fin k → ℝ) :
    Set (Fin k → ℝ) :=
  {v | ∃ y : H → Fin k → ℝ, (∀ h, y h ∈ E.consumption h) ∧
    ParetoDominates E y x ∧ v = ∑ h, y h}

/-- Strict improvement for everyone implies ordinary Pareto improvement in a nonempty economy. -/
theorem strictlyPreferred_subset_pareto [Nonempty H] (E : Economy H F k) (x) :
    StrictlyPreferredAggregates E x ⊆ ParetoImprovingAggregates E x := by
  rintro v ⟨y, hy, hv⟩
  exact ⟨y, fun h => (hy h).1,
    ⟨fun h => (hy h).2.le, Classical.arbitrary H, (hy _).2⟩, hv⟩

/-- **Problem 15.3:** under local insatiability, the same weak hyperplanes support the
ordinary and strict Pareto-improvement sets. The strict set is convenient because its
convexity follows directly from convex preferences, without additional limiting arguments. -/
theorem problem_15_3 [Nonempty H] (E : Economy H F k)
    (hc : ∀ h, ClassicalDemand.PrefConvex (E.consumption h)
      (ClassicalDemand.utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (x) :
    Convex ℝ (StrictlyPreferredAggregates E x) ∧
      ∀ p : Fin k → ℝ, ∀ s : ℝ,
        (∀ v ∈ ParetoImprovingAggregates E x, s ≤ p ⬝ᵥ v) ↔
          (∀ v ∈ StrictlyPreferredAggregates E x, s ≤ p ⬝ᵥ v) := by
  refine ⟨convex_strictlyPreferredAggregates E hc x, fun p s => ⟨?_, ?_⟩⟩
  · intro hs v hv
    exact hs v (strictlyPreferred_subset_pareto E x hv)
  · rintro hs v ⟨y, hy, hd, rfl⟩
    exact support_on_weak_improvements hu hs hy hd.1

end Kreps.EfficiencyAndCore
