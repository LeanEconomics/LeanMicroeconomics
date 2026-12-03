/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.CoreConvergence

/-!
# Debreu–Scarf with positive aggregate endowment

Kreps I, Proposition 15.11, pp. 373–377. Only the aggregate commodity endowment is
strictly positive. Individual endowments and equilibrium wealth may be zero. Positive
aggregate wealth supplies one consumer who rules out zero prices; full equilibrium for
all consumers then follows from strictly positive prices and continuity.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- Feasibility in the one-replica economy is feasibility in the base economy. -/
theorem feasible_of_replica_one {E : Economy H Empty k} {x : H → Fin k → ℝ}
    (hx : SociallyFeasible (replica E 1) (typeAllocation x 1)) : SociallyFeasible E x := by
  refine ⟨fun h => hx.1 (h, 0), Empty.elim, (fun f => nomatch f), fun i => ?_⟩
  obtain ⟨z, _, hc⟩ := hx.2
  simpa [replica, typeAllocation, Fintype.sum_prod_type] using hc i

/-- Strong product-order increase gives local insatiability when there is at least one good. -/
theorem product_increase_locally_insatiable (hk : 0 < k) {u : (Fin k → ℝ) → ℝ}
    (hm : ∀ a ∈ nonnegOrthant k, ∀ b ∈ nonnegOrthant k, a ≤ b → a ≠ b → u a < u b) :
    LocallyInsatiableOn (nonnegOrthant k) u := by
  intro x hx ε hε
  let y : Fin k → ℝ := fun i => x i + ε / 2
  have hy : y ∈ nonnegOrthant k := fun i => by dsimp [y]; linarith [hx i]
  refine ⟨y, hy, ?_, hm x hx y hy (fun i => by dsimp [y]; linarith) ?_⟩
  · apply (dist_pi_lt_iff hε).mpr
    intro i
    simpa [y, Real.dist_eq, abs_of_pos hε] using half_lt_self hε
  · intro heq
    have hh := congrFun heq ⟨0, hk⟩
    dsimp [y] at hh
    linarith

/-- Positive social endowment ensures that some household has positive wealth, even if
other households have zero endowment. -/
theorem exists_positive_exchange_wealth {E : Economy H Empty k} {p : Fin k → ℝ}
    (hp : 0 ≤ p) (hne : p ≠ 0) (he : ∀ i, 0 < ∑ h, E.endowment h i) :
    ∃ h, 0 < wealth E p Empty.elim h := by
  have htotal : 0 < p ⬝ᵥ ∑ h, E.endowment h :=
    positive_bundle_value hp hne (by simpa only [Finset.sum_apply] using he)
  rw [dotProduct_sum] at htotal
  by_contra hn
  push Not at hn
  have hle : ∑ h, p ⬝ᵥ E.endowment h ≤ 0 :=
    Finset.sum_nonpos fun h _ => by simpa [wealth] using hn h
  linarith

/-- A zero-priced good contradicts quasi-equilibrium when one consumer has positive
wealth and strictly increasing continuous preferences. -/
theorem quasi_prices_positive {E : Economy H Empty k} {p x}
    (hq : QuasiEquilibrium E p x Empty.elim) (hp : 0 ≤ p)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hm : ∀ h a, a ∈ nonnegOrthant k → ∀ b ∈ nonnegOrthant k,
      a ≤ b → a ≠ b → E.utility h a < E.utility h b)
    (he : ∀ i, 0 < ∑ h, E.endowment h i) : ∀ i, 0 < p i := by
  obtain ⟨h, hw⟩ := exists_positive_exchange_wealth hp hq.price_ne_zero he
  intro i
  by_contra hn
  have hi : p i = 0 := le_antisymm (le_of_not_gt hn) (hp i)
  have hxm : x h ∈ nonnegOrthant k := hX h ▸ hq.consumption_mem h
  have hym : x h + Pi.single i 1 ∈ nonnegOrthant k := by
    intro j
    by_cases hj : j = i
    · subst j; simp; linarith [hxm i]
    · simpa [hj] using hxm j
  have hle : x h ≤ x h + Pi.single i 1 := by
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  have hne : x h ≠ x h + Pi.single i 1 := by
    intro heq
    have hh := congrFun heq i
    simp at hh
  have hb := hm h (x h) hxm _ hym hle hne
  have hv := proposition_15_4_individual hq (hX h) (hc h) hw ((hX h).symm ▸ hym) hb
  rw [dotProduct_add, dotProduct_single, hi, zero_mul, add_zero] at hv
  exact (not_lt_of_ge (hq.budget h)) hv

/-- Strictly positive prices upgrade quasi-equilibrium for monotone continuous utilities,
including consumers with zero wealth. -/
theorem quasi_positive_prices_equilibrium {E : Economy H Empty k} {p x}
    (hq : QuasiEquilibrium E p x Empty.elim) (hp : ∀ i, 0 < p i)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k)) :
    WalrasianEquilibrium E p x Empty.elim := by
  refine ⟨hq.consumption_mem, hq.budget, ?_, hq.production_mem, hq.firm_optimal, hq.clearing⟩
  intro h y hy hbudget
  by_contra hn
  have hb : E.utility h (x h) < E.utility h y := lt_of_not_ge hn
  have hym : y ∈ nonnegOrthant k := hX h ▸ hy
  have hxm : x h ∈ nonnegOrthant k := hX h ▸ hq.consumption_mem h
  have hyne : y ≠ 0 := by
    intro heq
    have hv := hm h (fun _ => le_rfl) hxm hxm
    rw [heq] at hb
    exact (not_lt_of_ge hv) hb
  have hcost : 0 < p ⬝ᵥ y := by
    rw [dotProduct_comm]
    exact positive_bundle_value hym hyne hp
  obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX h ▸ hc h) hym hb
  have hmem : a • y ∈ E.consumption h := by
    rw [hX h]
    exact fun i => mul_nonneg ha0.le (hym i)
  have hv := hq.support h (a • y) hmem hau
  rw [dotProduct_smul, smul_eq_mul] at hv
  nlinarith

/-- **Proposition 15.11 (Debreu–Scarf):** continuous, nondecreasing strictly convex
preferences and strictly positive aggregate endowment give strictly positive equilibrium
prices for every allocation in all replica cores. Individual endowments may vanish. -/
theorem proposition_15_11 [Nonempty H] {E : Economy H Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hc : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k))
    (hsc : ∀ h, PrefStrictlyConvex (nonnegOrthant k) (utilityPref (E.utility h)))
    (he : ∀ i, 0 < ∑ h, E.endowment h i) {x : H → Fin k → ℝ}
    (hx : ∀ N, 1 ≤ N → ExchangeCore (replica E N) (typeAllocation x N)) :
    ∃ p : Fin k → ℝ, (∀ i, 0 < p i) ∧ WalrasianEquilibrium E p x Empty.elim := by
  have hxf := feasible_of_replica_one (hx 1 le_rfl).1
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst k
    refine ⟨0, (fun i => i.elim0), hxf.1, ?_, ?_,
      (fun f => nomatch f), (fun f => nomatch f), fun i => i.elim0⟩
    · intro h; simp [wealth]
    · intro h y hy hb
      have heq : y = x h := funext fun i => i.elim0
      rw [heq]
  · have hincr : ∀ h a, a ∈ nonnegOrthant k → ∀ b ∈ nonnegOrthant k,
        a ≤ b → a ≠ b → E.utility h a < E.utility h b :=
      fun h _ ha _ hb hab hne => problem_15_9 (hsc h) (hm h) ha hb hab hne
    have hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h) := by
      intro h
      rw [hX h]
      exact product_increase_locally_insatiable hk (hincr h)
    obtain ⟨p, hp, hq⟩ := all_replica_cores_quasi hu hxf hx
    have hpos := quasi_prices_positive hq hp hX hc hincr he
    exact ⟨p, hpos, quasi_positive_prices_equilibrium hq hpos hX hc hm⟩

end Kreps.EfficiencyAndCore
