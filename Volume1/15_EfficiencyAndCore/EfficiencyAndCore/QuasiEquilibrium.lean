/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Welfare

/-!
# Quasi-equilibrium and budget balance

Kreps I, Definition 15.3 and Propositions 15.4–15.5, pp. 362–364.
The nonzero-price requirement is explicit. Proposition 15.4's printed forward implication
needs this qualification; `zeroPrice_counterexample` exhibits the omitted case.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators Topology
open Filter

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

variable (E : Economy H F k) (p : Fin k → ℝ) (x : H → Fin k → ℝ)
  (z : F → Fin k → ℝ)

/-- **Definition 15.3:** a nonzero supporting price with budget feasibility and weak
exclusion of strictly preferred bundles. -/
structure QuasiEquilibrium : Prop where
  /-- A supporting hyperplane must be nontrivial. -/
  price_ne_zero : p ≠ 0
  /-- Each consumption bundle lies in its consumption set. -/
  consumption_mem : ∀ h, x h ∈ E.consumption h
  /-- Condition (a), production feasibility. -/
  production_mem : ∀ f, z f ∈ E.production f
  /-- Condition (a), profit maximization. -/
  firm_optimal : ∀ f y, y ∈ E.production f → p ⬝ᵥ y ≤ p ⬝ᵥ z f
  /-- Condition (b), consumer budgets. -/
  budget : ∀ h, p ⬝ᵥ x h ≤ wealth E p z h
  /-- Condition (c), strictly better bundles cost at least wealth. -/
  support : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
    wealth E p z h ≤ p ⬝ᵥ y
  /-- Condition (d), market clearing with disposal. -/
  clearing : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i

variable {E p x z}

/-- **Proposition 15.4, forward direction (corrected):** nonzero equilibrium prices
give quasi-equilibrium. See the zero-price counterexample below. -/
theorem proposition_15_4_forward {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F →
    Fin k → ℝ}
    (he : WalrasianEquilibrium E p x z) (hp : p ≠ 0) : QuasiEquilibrium E p x z :=
  ⟨hp, he.consumption_mem, he.production_mem, he.firm_optimal, he.budget,
    fun _ _ hy hb => (strictly_preferred_cost he hy hb).le, he.clearing⟩

/-- Local insatiability of one consumer supplies the omitted nonzero-price hypothesis. -/
theorem proposition_15_4_forward_of_insatiable {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k
    → ℝ} {z : F → Fin k → ℝ}
    (he : WalrasianEquilibrium E p x z) {h : H}
    (hu : LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    QuasiEquilibrium E p x z :=
  proposition_15_4_forward he (proposition_14_4c he hu.globally)

/-- Continuity preserves a strict utility improvement after a small proportional shrink.
Adapted from MWG `exp_exists_scale_down`, commit `1d3b13b`, Chapter 3 `ExpBasic.lean`. -/
theorem scale_down_improvement {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (ConsumerChoice.nonnegOrthant k)) {y : Fin k → ℝ}
    (hy : y ∈ ConsumerChoice.nonnegOrthant k) {t : ℝ} (ht : t < u y) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ t < u (a • y) := by
  have hpath : Tendsto (fun a : ℝ => a • y) (𝓝[<] 1)
      (𝓝[ConsumerChoice.nonnegOrthant k] y) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hlim : Tendsto (fun a : ℝ => a • y) (𝓝 1) (𝓝 ((1 : ℝ) • y)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha i
      exact mul_nonneg ha.1.le (hy i)
  have hlim := ((hu y hy).tendsto.comp hpath).eventually (lt_mem_nhds ht)
  have hI : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨a, ha, hlt⟩ := (hI.and hlim).exists
  exact ⟨a, ha.1, ha.2, hlt⟩

/-- **Proposition 15.4, individual converse:** positive wealth makes the supporting
inequality strict, using continuity and the orthant domain. -/
theorem proposition_15_4_individual {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z :
    F → Fin k → ℝ}
    (he : QuasiEquilibrium E p x z) {h : H}
    (hX : E.consumption h = ConsumerChoice.nonnegOrthant k)
    (hu : ContinuousOn (E.utility h) (E.consumption h))
    (hw : 0 < wealth E p z h) {y : Fin k → ℝ} (hy : y ∈ E.consumption h)
    (hbetter : E.utility h (x h) < E.utility h y) : wealth E p z h < p ⬝ᵥ y := by
  have hge := he.support h y hy hbetter
  by_contra hn
  have heq : p ⬝ᵥ y = wealth E p z h := le_antisymm (le_of_not_gt hn) hge
  obtain ⟨a, ha0, ha1, hau⟩ := scale_down_improvement (hX ▸ hu) (hX ▸ hy) hbetter
  have hmem : a • y ∈ E.consumption h := by
    rw [hX]
    exact fun i => mul_nonneg ha0.le ((hX ▸ hy) i)
  have hs := he.support h (a • y) hmem hau
  rw [dotProduct_smul, smul_eq_mul, heq] at hs
  nlinarith

/-- **Proposition 15.4, converse:** positive consumer wealth turns quasi-equilibrium
into equilibrium under the chapter's continuous-utility orthant assumptions. -/
theorem proposition_15_4_converse {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F
    → Fin k → ℝ}
    (he : QuasiEquilibrium E p x z)
    (hX : ∀ h, E.consumption h = ConsumerChoice.nonnegOrthant k)
    (hu : ∀ h, ContinuousOn (E.utility h) (E.consumption h))
    (hw : ∀ h, 0 < wealth E p z h) : WalrasianEquilibrium E p x z := by
  refine ⟨he.consumption_mem, he.budget, ?_, he.production_mem,
    he.firm_optimal, he.clearing⟩
  intro h y hy hb
  by_contra hn
  exact (not_lt_of_ge hb)
    (proposition_15_4_individual he (hX h) (hu h) (hw h) hy (lt_of_not_ge hn))

/-- **Proposition 15.5(a):** support alone forces expenditure to cover wealth. -/
theorem proposition_15_5a {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F → Fin k
    → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y) : ∀ h, wealth E p z h ≤ p ⬝ᵥ x h := by
  intro h
  by_contra hn
  obtain ⟨y, hy, hb, hi⟩ := better_cheaper (hu h) (hx h) (lt_of_not_ge hn)
  exact (not_lt_of_ge (hs h y hy hi)) hb

/-- The aggregate inequality in Proposition 15.5(a). -/
theorem proposition_15_5a_aggregate {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z :
    F → Fin k → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y) :
    (∑ h, p ⬝ᵥ E.endowment h) + ∑ f, p ⬝ᵥ z f ≤ ∑ h, p ⬝ᵥ x h := by
  rw [← aggregate_wealth E p z]
  exact Finset.sum_le_sum fun h _ => proposition_15_5a hx hu hs h

/-- A finite collection of nonnegative budget gaps summing to at most zero vanishes. -/
theorem budgets_of_aggregate {a b : H → ℝ} (h : ∀ h, a h ≤ b h)
    (hs : ∑ h, b h ≤ ∑ h, a h) : ∀ h, b h ≤ a h := by
  intro j
  by_contra hn
  have hlt : ∑ h, a h < ∑ h, b h := Finset.sum_lt_sum (fun j _ => h j)
    ⟨j, Finset.mem_univ j, lt_of_not_ge hn⟩
  exact (not_lt_of_ge hs) hlt

/-- **Proposition 15.5(b):** nonnegative prices and physical feasibility recover budgets. -/
theorem proposition_15_5b {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F → Fin k
    → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y) (hp : 0 ≤ p)
    (hc : ∀ i, ∑ h, x h i ≤ (∑ h, E.endowment h i) + ∑ f, z f i) :
    ∀ h, p ⬝ᵥ x h ≤ wealth E p z h := by
  apply budgets_of_aggregate (proposition_15_5a hx hu hs)
  rw [aggregate_wealth, ← dotProduct_sum, ← dotProduct_sum,
    ← dotProduct_sum, ← dotProduct_add]
  exact dot_mono hp (by intro i; simpa using hc i)

/-- **Proposition 15.5(c):** exact market clearing recovers budgets for arbitrary prices. -/
theorem proposition_15_5c {E : Economy H F k} {p : Fin k → ℝ} {x : H → Fin k → ℝ} {z : F → Fin k
    → ℝ}
    (hx : ∀ h, x h ∈ E.consumption h)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (hs : ∀ h y, y ∈ E.consumption h → E.utility h (x h) < E.utility h y →
      wealth E p z h ≤ p ⬝ᵥ y)
    (hc : (∑ h, x h) = (∑ h, E.endowment h) + ∑ f, z f) :
    ∀ h, p ⬝ᵥ x h ≤ wealth E p z h := by
  apply budgets_of_aggregate (proposition_15_5a hx hu hs)
  rw [aggregate_wealth, ← dotProduct_sum, hc, dotProduct_add,
    dotProduct_sum, dotProduct_sum]

/-- A constant-utility exchange economy satisfying Assumption 15.1. -/
def satiatedEconomy : Economy Unit Empty 1 where
  consumption := fun _ => ConsumerChoice.nonnegOrthant 1
  utility := fun _ _ => 0
  endowment := fun _ => 0
  endowment_mem := fun _ _ => le_rfl
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- The zero-price counterexample obeys all standing continuity and closedness assumptions. -/
theorem satiatedEconomy_standing : Standing satiatedEconomy :=
  ⟨fun _ => rfl, fun _ => continuousOn_const, fun f => nomatch f⟩

/-- **Correction to Proposition 15.4:** the source permits zero-price equilibria, while
Definition 15.3 excludes them. Constant continuous utilities witness the missing hypothesis. -/
theorem zeroPrice_counterexample :
    WalrasianEquilibrium satiatedEconomy 0 (fun _ => 0) Empty.elim ∧
      ¬ QuasiEquilibrium satiatedEconomy 0 (fun _ => 0) Empty.elim := by
  refine ⟨?_, fun h => h.price_ne_zero rfl⟩
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h
    exact fun _ => le_rfl
  · intro h
    simp [wealth, satiatedEconomy]
  · intro h y hy hb
    exact le_rfl
  · intro i
    simp [satiatedEconomy]

end Kreps.EfficiencyAndCore
