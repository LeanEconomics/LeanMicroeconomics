/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.QuasiEquilibrium
import EfficiencyAndCore.SeparationSupport

/-!
# Supporting prices for efficient allocations

Kreps I, Proposition 15.6, pp. 364–366. Convex production and convex preferences
separate feasible aggregates from strict Pareto improvements. Local insatiability extends
the supporting inequality to weak improvements. Redistribution is developed separately.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- Aggregate bundles that strictly improve every consumer's utility, p. 364. -/
def StrictlyPreferredAggregates (E : Economy H F k) (x : H → Fin k → ℝ) :
    Set (Fin k → ℝ) :=
  {v | ∃ y : H → Fin k → ℝ, (∀ h, y h ∈ E.consumption h ∧
    E.utility h (x h) < E.utility h (y h)) ∧ v = ∑ h, y h}

/-- Convex preferences make strict upper contour sets convex, without continuity. -/
theorem convex_strict_contour {X : Set (Fin k → ℝ)} {u : (Fin k → ℝ) → ℝ}
    (hc : PrefConvex X (utilityPref u)) (t : ℝ) :
    Convex ℝ {y | y ∈ X ∧ t < u y} := by
  intro y hy z hz a b ha hb hab
  rcases le_total (u y) (u z) with h | h
  · have hm := hc y hy.1 ⟨hy.1, le_rfl⟩ ⟨hz.1, h⟩ ha hb hab
    exact ⟨hm.1, hy.2.trans_le hm.2⟩
  · have hm := hc z hz.1 ⟨hy.1, h⟩ ⟨hz.1, le_rfl⟩ ha hb hab
    exact ⟨hm.1, hz.2.trans_le hm.2⟩

/-- The strict Pareto-improvement aggregate set is convex under convex preferences. -/
theorem convex_strictlyPreferredAggregates (E : Economy H F k)
    (hc : ∀ h, PrefConvex (E.consumption h) (utilityPref (E.utility h))) (x) :
    Convex ℝ (StrictlyPreferredAggregates E x) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  refine ⟨fun h => a • y h + b • z h,
    fun h => convex_strict_contour (hc h) _ (hy h) (hz h) ha hb hab, ?_⟩
  rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]

/-- Convex individual technologies make the disposal-comprehensive aggregate set convex. -/
theorem convex_aggregateFeasible (E : Economy H F k)
    (hc : ∀ f, Convex ℝ (E.production f)) : Convex ℝ (AggregateFeasible E) := by
  rintro y ⟨z, hz, hy⟩ y' ⟨z', hz', hy'⟩ a b ha hb hab
  refine ⟨fun f => a • z f + b • z' f,
    fun f => hc f (hz f) (hz' f) ha hb hab, fun i => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hy i) ha
  have h2 := mul_le_mul_of_nonneg_left (hy' i) hb
  have he : a * (∑ h, E.endowment h i) + b * (∑ h, E.endowment h i) =
      ∑ h, E.endowment h i := by rw [← add_mul, hab, one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  nlinarith

/-- Aggregate technological feasibility is comprehensive below, even for negative bundles. -/
theorem aggregateFeasible_downward {E : Economy H F k} {a b : Fin k → ℝ}
    (ha : a ∈ AggregateFeasible E) (hb : b ≤ a) : b ∈ AggregateFeasible E := by
  obtain ⟨z, hz, hc⟩ := ha
  exact ⟨z, hz, fun i => (hb i).trans (hc i)⟩

/-- Pareto efficiency separates strict improvements from aggregate feasible resources. -/
theorem efficient_disjoint_strictAggregates [Nonempty H] {E : Economy H F k} {x}
    (hx : ParetoEfficient E x) :
    Disjoint (StrictlyPreferredAggregates E x) (AggregateFeasible E) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hc⟩
  apply hx.2 y ⟨fun h => (hy h).1, z, hz, by simpa using hc⟩
  exact ⟨fun h => (hy h).2.le, Classical.arbitrary H, (hy _).2⟩

/-- Local insatiability extends a supporting inequality from strict to weak improvements.
The proof uses an open budget neighborhood in the finite product allocation space. -/
theorem support_on_weak_improvements {E : Economy H F k} {x : H → Fin k → ℝ}
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) {p : Fin k → ℝ} {s : ℝ}
    (hs : ∀ v ∈ StrictlyPreferredAggregates E x, s ≤ p ⬝ᵥ v)
    {y : H → Fin k → ℝ} (hy : ∀ h, y h ∈ E.consumption h)
    (hbetter : ∀ h, E.utility h (x h) ≤ E.utility h (y h)) : s ≤ p ⬝ᵥ ∑ h, y h := by
  by_contra hn
  have hopen : IsOpen {v : H → Fin k → ℝ | p ⬝ᵥ (∑ h, v h) < s} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen y (lt_of_not_ge hn)
  have hex : ∀ h, ∃ z ∈ E.consumption h, dist z (y h) < ε ∧
      E.utility h (y h) < E.utility h z := fun h => hu h (y h) (hy h) ε hε
  choose z hz hd hi using hex
  have hball : dist z y < ε := (dist_pi_lt_iff hε).mpr hd
  have hval := hb hball
  have hsupport := hs (∑ h, z h) ⟨z, fun h => ⟨hz h, (hbetter h).trans_lt (hi h)⟩, rfl⟩
  exact (not_lt_of_ge hsupport) hval

/-- A nonzero weakly separating price supports an efficient allocation and each firm's plan.
This derives the supporting hyperplane from primitive convexity and local insatiability. -/
theorem efficient_supporting_prices [Nonempty H] {E : Economy H F k}
    (hY : ∀ f, Convex ℝ (E.production f))
    (hc : ∀ h, PrefConvex (E.consumption h) (utilityPref (E.utility h)))
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {x : H → Fin k → ℝ} (hx : ParetoEfficient E x) :
    ∃ (p : Fin k → ℝ) (z : F → Fin k → ℝ), p ≠ 0 ∧ 0 ≤ p ∧
      (∀ f, z f ∈ E.production f) ∧
      (∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i) ∧
      (∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f) ∧
      (∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
        p ⬝ᵥ x h ≤ p ⬝ᵥ y) ∧
      (∑ h, p ⬝ᵥ x h) = (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f := by
  classical
  obtain ⟨hxm, z, hz, hclear⟩ := hx.1
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k
      let h : H := Classical.arbitrary H
      obtain ⟨y, _, _, hb⟩ := hu h (x h) (hxm h) 1 zero_lt_one
      have heq : y = x h := funext fun i => i.elim0
      exact (lt_irrefl _ (heq ▸ hb)).elim
    · exact hk
  have hne : (StrictlyPreferredAggregates E x).Nonempty := by
    have hex := fun h => hu h (x h) (hxm h) 1 zero_lt_one
    choose y hym _ hyb using hex
    exact ⟨_, y, fun h => ⟨hym h, hyb h⟩, rfl⟩
  obtain ⟨p, hp, s, hsp, hsf⟩ := SeparationSupport.theorem_M_G_2_ii hk
    (convex_strictlyPreferredAggregates E hc x) (convex_aggregateFeasible E hY)
    hne ⟨_, sociallyFeasible_sum hx.1⟩ (efficient_disjoint_strictAggregates hx)
  have hstar : p ⬝ᵥ (∑ h, x h) = s := le_antisymm
    (hsf _ (sociallyFeasible_sum hx.1)) (support_on_weak_improvements hu hsp hxm (fun _ => le_rfl))
  have hp0 : 0 ≤ p := by
    intro i
    by_contra hn
    have hneg : p i < 0 := lt_of_not_ge hn
    have hbelow : (∑ h, x h) - Pi.single i 1 ≤ ∑ h, x h := by
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    have hv := hsf _ (aggregateFeasible_downward (sociallyFeasible_sum hx.1) hbelow)
    rw [dotProduct_sub, dotProduct_single, mul_one, hstar] at hv
    linarith
  have havail : (∑ h, E.endowment h) + ∑ f, z f ∈ AggregateFeasible E :=
    ⟨z, hz, fun i => by simp⟩
  have htotal : p ⬝ᵥ ((∑ h, E.endowment h) + ∑ f, z f) = s := by
    refine le_antisymm (hsf _ havail) ?_
    rw [← hstar]
    apply dot_mono hp0
    intro i
    simpa using hclear i
  refine ⟨p, z, hp, hp0, hz, hclear, ?_, ?_, ?_⟩
  · intro f y hy
    have hmem : (∑ h, E.endowment h) + ∑ j, Function.update z f y j ∈
        AggregateFeasible E := by
      refine ⟨Function.update z f y, ?_, fun i => by simp⟩
      intro j
      by_cases hj : j = f
      · subst j; simpa using hy
      · rw [Function.update_of_ne hj]; exact hz j
    have hv := hsf _ hmem
    rw [← htotal, dotProduct_add, dotProduct_add] at hv
    simp only [dotProduct_sum] at hv
    rw [← Finset.add_sum_erase _ (fun j => p ⬝ᵥ Function.update z f y j) (Finset.mem_univ f),
      ← Finset.add_sum_erase _ (fun j => p ⬝ᵥ z j) (Finset.mem_univ f)] at hv
    have hrest : (∑ j ∈ Finset.univ.erase f, p ⬝ᵥ Function.update z f y j) =
        ∑ j ∈ Finset.univ.erase f, p ⬝ᵥ z j :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self] at hv
    linarith
  · intro h y hy hi
    have hv := support_on_weak_improvements hu hsp (y := Function.update x h y)
      (fun j => by
        by_cases hj : j = h
        · subst j; simpa using hy
        · rw [Function.update_of_ne hj]; exact hxm j)
      (fun j => by
        by_cases hj : j = h
        · subst j; simpa using hi.le
        · rw [Function.update_of_ne hj])
    rw [← hstar, dotProduct_sum, dotProduct_sum,
      ← Finset.add_sum_erase _ (fun j => p ⬝ᵥ Function.update x h y j) (Finset.mem_univ h),
      ← Finset.add_sum_erase _ (fun j => p ⬝ᵥ x j) (Finset.mem_univ h)] at hv
    have hrest : (∑ j ∈ Finset.univ.erase h, p ⬝ᵥ Function.update x h y j) =
        ∑ j ∈ Finset.univ.erase h, p ⬝ᵥ x j :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self] at hv
    linarith
  · rw [← dotProduct_sum, hstar, ← htotal, dotProduct_add, dotProduct_sum, dotProduct_sum]

end Kreps.EfficiencyAndCore
