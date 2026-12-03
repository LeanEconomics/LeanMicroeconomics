/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.Core
import EfficiencyAndCore.Averaging

/-!
# Replica economies and equal treatment

Kreps I, Proposition 15.10, pp. 371–372, and Problems 15.8–15.9, pp. 384–385.
The proof uses the coalition of worst-treated members and averages across each type.
Strict convexity suffices: continuity, monotonicity and local insatiability are not assumed.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice
  Kreps.EfficiencyAndCore.ClassicalDemand Kreps.EfficiencyAndCore.PreferenceProperties
open scoped BigOperators

variable {H : Type*} [Fintype H] {k : ℕ}

/-- The `N`-replica pure-exchange economy, with identical primitives for each type. -/
def replica (E : Economy H Empty k) (N : ℕ) : Economy (H × Fin N) Empty k where
  consumption := fun i => E.consumption i.1
  utility := fun i => E.utility i.1
  endowment := fun i => E.endowment i.1
  endowment_mem := fun i => E.endowment_mem i.1
  production := Empty.elim
  production_nonempty := fun f => nomatch f
  share := fun _ => Empty.elim
  share_nonneg := fun _ f => nomatch f
  share_sum := fun f => nomatch f

/-- Equal treatment requires identical bundles for every copy of a consumer type. -/
def EqualTreatment {N : ℕ} (x : H × Fin N → Fin k → ℝ) : Prop :=
  ∀ h m n, x (h, m) = x (h, n)

/-- The allocation assigning the original type bundle to every replica. -/
def typeAllocation (x : H → Fin k → ℝ) (N : ℕ) : H × Fin N → Fin k → ℝ :=
  fun i => x i.1

omit [Fintype H] in
/-- Type allocations have the equal-treatment property by construction. -/
theorem typeAllocation_equalTreatment (x : H → Fin k → ℝ) (N : ℕ) :
    EqualTreatment (typeAllocation x N) := fun _ _ _ => rfl

/-- **Proposition 15.10:** every core allocation in a replica economy has equal treatment
when each type has strictly convex preferences on the orthant. -/
theorem proposition_15_10 (E : Economy H Empty k)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hsc : ∀ h, PrefStrictlyConvex (nonnegOrthant k) (utilityPref (E.utility h)))
    {N : ℕ} {x : H × Fin N → Fin k → ℝ} (hx : ExchangeCore (replica E N) x) :
    EqualTreatment x := by
  classical
  intro h₀ m n
  by_contra hne
  have hxX : ∀ i, x i ∈ nonnegOrthant k := fun i => hX i.1 ▸ hx.1.1 i
  have hN : (0 : ℝ) < N := by exact_mod_cast (Fin.pos m)
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨m, Finset.mem_univ m⟩
  have hcardN : ((Finset.univ : Finset (Fin N)).card : ℝ) = N := by simp
  have hworst : ∀ h, ∃ w : Fin N, ∀ j, E.utility h (x (h, w)) ≤ E.utility h (x (h, j)) := by
    intro h
    obtain ⟨w, _, hw⟩ := exists_worst ((representsOn_utilityPref (nonnegOrthant k) (E.utility
    h)).rationalOn)
      Finset.univ huniv (fun j => x (h, j)) (fun j _ => hxX (h, j))
    exact ⟨w, fun j => hw j (Finset.mem_univ j)⟩
  choose w hw using hworst
  let xhat : H → Fin k → ℝ := fun h => (N : ℝ)⁻¹ • ∑ j, x (h, j)
  have hweak : ∀ h, xhat h ∈ nonnegOrthant k ∧
      E.utility h (x (h, w h)) ≤ E.utility h (xhat h) := by
    intro h
    have hh := avg_pref (hsc h) (hxX (h, w h)) Finset.univ huniv (fun j => x (h, j))
      (fun j _ => ⟨hxX (h, j), hw h j⟩)
    simpa only [hcardN, xhat, utilityPref] using hh
  have hstrict : E.utility h₀ (x (h₀, w h₀)) < E.utility h₀ (xhat h₀) := by
    have hh := avg_strict (hsc h₀) (hxX (h₀, w h₀)) Finset.univ (fun j => x (h₀, j))
      (fun j _ => ⟨hxX (h₀, j), hw h₀ j⟩) (Finset.mem_univ m) (Finset.mem_univ n) hne
    exact lt_of_not_ge (by simpa only [hcardN, xhat, utilityPref] using hh.2)
  let e : H ↪ H × Fin N := ⟨fun h => (h, w h), fun a b hab => (Prod.ext_iff.mp hab).1⟩
  let S : Finset (H × Fin N) := Finset.univ.map e
  have hmem : ∀ h, (h, w h) ∈ S := fun h => Finset.mem_map_of_mem e (Finset.mem_univ h)
  have hS : ∀ i ∈ S, i = (i.1, w i.1) := by
    intro i hi
    obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hi
    rfl
  apply hx.2 S
  refine ⟨⟨(h₀, w h₀), hmem h₀⟩, (fun i => xhat i.1), ?_, ?_,
    (h₀, w h₀), hmem h₀, hstrict⟩
  · refine ⟨fun i _ => (hX i.1).symm ▸ (hweak i.1).1, Empty.elim,
      (fun f => nomatch f), fun i => ?_⟩
    simp only [S, Finset.sum_map, e, replica, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    change (∑ h, xhat h i) ≤ ∑ h, E.endowment h i
    obtain ⟨z, _, hc⟩ := hx.1.2
    have htot : (∑ h, ∑ j, x (h, j) i) ≤ (N : ℝ) * ∑ h, E.endowment h i := by
      have hh := hc i
      simpa only [Fintype.sum_prod_type, replica, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero] using hh
    have hb := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hN.le)
    simpa only [xhat, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum,
      ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] using hb
  · intro i hi
    rw [hS i hi]
    exact (hweak i.1).2

/-- **Problem 15.8:** strict convexity gives identical choices for identical consumers
at the same budget; the proof uses only their common budget and utility function. -/
theorem identical_budget_unique {u : (Fin k → ℝ) → ℝ}
    (hsc : PrefStrictlyConvex (nonnegOrthant k) (utilityPref u))
    {p a b : Fin k → ℝ} {w : ℝ} (ha : a ∈ nonnegOrthant k) (hb : b ∈ nonnegOrthant k)
    (hba : p ⬝ᵥ a ≤ w) (hbb : p ⬝ᵥ b ≤ w)
    (hoptA : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ w → u y ≤ u a)
    (hoptB : ∀ y ∈ nonnegOrthant k, p ⬝ᵥ y ≤ w → u y ≤ u b) : a = b := by
  by_contra hn
  have hmid := hsc a ha a ha b hb le_rfl (hoptB a ha hba) hn (1 / 2)
    (by norm_num) (by norm_num)
  have hm : (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b ∈ nonnegOrthant k :=
    convex_nonnegOrthant k ha hb (by norm_num) (by norm_num) (by norm_num)
  have hmBudget : p ⬝ᵥ ((1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b) ≤ w := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  exact hmid.2 (hoptA _ hm hmBudget)

/-- **Problem 15.8, replica form:** a Walrasian equilibrium has equal treatment without
invoking the core, local insatiability, or any other type's behavior. -/
theorem problem_15_8 (E : Economy H Empty k)
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hsc : ∀ h, PrefStrictlyConvex (nonnegOrthant k) (utilityPref (E.utility h)))
    {N : ℕ} {p x z} (he : WalrasianEquilibrium (replica E N) p x z) : EqualTreatment x := by
  intro h m n
  apply identical_budget_unique (hsc h)
    (hX h ▸ he.consumption_mem (h, m)) (hX h ▸ he.consumption_mem (h, n))
    (he.budget (h, m))
  · simpa only [wealth, replica] using he.budget (h, n)
  · intro y hy hb
    exact he.consumer_optimal (h, m) y ((hX h).symm ▸ hy) hb
  · intro y hy hb
    exact he.consumer_optimal (h, n) y ((hX h).symm ▸ hy) hb

/-- **Problem 15.9:** a nondecreasing strictly quasiconcave utility is strictly increasing
in the product order on the nonnegative orthant. -/
theorem problem_15_9 {u : (Fin k → ℝ) → ℝ}
    (hsc : PrefStrictlyConvex (nonnegOrthant k) (utilityPref u))
    (hm : MonotoneOn u (nonnegOrthant k)) {a b : Fin k → ℝ}
    (ha : a ∈ nonnegOrthant k) (hb : b ∈ nonnegOrthant k) (hab : a ≤ b) (hne : a ≠ b) :
    u a < u b := by
  have hs := hsc a ha a ha b hb le_rfl (hm ha hb hab) hne (1 / 2)
    (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b ∈ nonnegOrthant k :=
    convex_nonnegOrthant k ha hb (by norm_num) (by norm_num) (by norm_num)
  have hle : (1 / 2 : ℝ) • a + (1 - 1 / 2 : ℝ) • b ≤ b := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hab i]
  exact (lt_of_not_ge hs.2).trans_le (hm hmid hb hle)

/-- Replicating an exchange equilibrium preserves prices and each type's consumption,
as asserted on p. 372. -/
theorem replica_equilibrium {E : Economy H Empty k} {p x z}
    (he : WalrasianEquilibrium E p x z) (N : ℕ) :
    WalrasianEquilibrium (replica E N) p (typeAllocation x N) Empty.elim := by
  refine ⟨fun i => he.consumption_mem i.1, ?_, ?_,
    (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro i
    simpa [wealth, replica, typeAllocation] using he.budget i.1
  · intro i y hy hb
    apply he.consumer_optimal i.1 y hy
    simpa [wealth, replica] using hb
  · intro i
    have hc := he.clearing i
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hc
    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    simpa only [Fintype.sum_prod_type, typeAllocation, replica, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hm

/-- A nonnegative-price equilibrium remains in every replica core under local
insatiability, p. 372. -/
theorem equilibrium_in_all_replica_cores {E : Economy H Empty k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) (N : ℕ) :
    ExchangeCore (replica E N) (typeAllocation x N) :=
  proposition_15_8 (replica_equilibrium he N) hp (fun i => hu i.1)

end Kreps.EfficiencyAndCore
