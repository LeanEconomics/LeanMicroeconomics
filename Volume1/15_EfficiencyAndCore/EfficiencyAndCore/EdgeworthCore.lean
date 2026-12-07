/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.QuasiOnlyExample
import EfficiencyAndCore.Core

/-!
# The two-consumer core in an Edgeworth box

Kreps I, pp. 367, 370, interpreting Figure 14.2(b). For nondecreasing preferences,
the core is exactly the efficient set between the two endowment indifference curves.
The figure supplies no numerical utility formula, so the criterion is stated generally.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

variable {k : ℕ}

/-- Singleton coalitions cannot block an individually rational allocation when disposal
cannot improve on their own endowment. -/
theorem singleton_not_blocks {E : Economy (Fin 2) Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k))
    {x : Fin 2 → Fin k → ℝ} (hir : ∀ h, E.utility h (E.endowment h) ≤ E.utility h (x h))
    (h : Fin 2) : ¬ Blocks E (fun _ => Empty.elim) {h} x := by
  rintro ⟨_, y, hy, _, j, hj, hb⟩
  have heq : j = h := Finset.mem_singleton.mp hj
  subst j
  have hy' := (exchangeCoalitionFeasible_iff _ _ _).mp hy
  have hle : y h ≤ E.endowment h := by intro i; simpa using hy'.2 i
  have hv := hm h (hX h ▸ hy'.1 h (by simp)) (hX h ▸ E.endowment_mem h) hle
  exact (not_lt_of_ge (hv.trans (hir h))) hb

/-- The exact mathematical content of the shaded core segment in Figure 14.2(b):
efficiency plus both endowment utility lower bounds, under nondecreasing preferences. -/
theorem twoConsumer_core_iff {E : Economy (Fin 2) Empty k}
    (hX : ∀ h, E.consumption h = nonnegOrthant k)
    (hm : ∀ h, MonotoneOn (E.utility h) (nonnegOrthant k)) (x : Fin 2 → Fin k → ℝ) :
    ExchangeCore E x ↔ ParetoEfficient E x ∧
      ∀ h, E.utility h (E.endowment h) ≤ E.utility h (x h) := by
  constructor
  · intro hx
    exact ⟨exchangeCore_pareto hx, exchangeCore_individuallyRational hx⟩
  · rintro ⟨hpe, hir⟩
    refine ⟨hpe.1, fun S hb => ?_⟩
    have hS : S = Finset.univ ∨ S = {0} ∨ S = {1} := by
      obtain ⟨j, hj⟩ := hb.1
      fin_cases j
      · change 0 ∈ S at hj
        by_cases h1 : 1 ∈ S
        · left; ext h; fin_cases h <;> simp [hj, h1]
        · right; left; ext h; fin_cases h <;> simp [hj, h1]
      · change 1 ∈ S at hj
        by_cases h0 : 0 ∈ S
        · left; ext h; fin_cases h <;> simp [hj, h0]
        · right; right; ext h; fin_cases h <;> simp [hj, h0]
    rcases hS with rfl | rfl | rfl
    · obtain ⟨_, y, hy, hw, j, hj, hs⟩ := hb
      have hy' := (exchangeCoalitionFeasible_iff _ _ _).mp hy
      apply hpe.2 y ⟨fun h => hy'.1 h (Finset.mem_univ _), Empty.elim,
        (fun f => nomatch f), by simpa using hy'.2⟩
      exact ⟨fun h => hw h (Finset.mem_univ _), j, hs⟩
    · exact singleton_not_blocks hX hm hir 0 hb
    · exact singleton_not_blocks hX hm hir 1 hb

/-- The boundary example has nondecreasing preferences for both consumers. -/
theorem quasiOnly_monotone : ∀ h,
    MonotoneOn (quasiOnlyEconomy.utility h) (nonnegOrthant 2) := by
  intro h a ha b hb hab
  fin_cases h
  · exact add_le_add (Real.sqrt_le_sqrt (hab 0)) (hab 1)
  · exact hab 0

/-- An explicit non-equilibrium core point, validating the strict distinction made on p. 370. -/
theorem core_need_not_be_walrasian :
    ExchangeCore quasiOnlyEconomy quasiOnlyAllocation ∧
      ∀ p : Fin 2 → ℝ, ¬ WalrasianEquilibrium quasiOnlyEconomy p
        quasiOnlyAllocation Empty.elim := by
  refine ⟨(twoConsumer_core_iff (fun _ => rfl) quasiOnly_monotone _).mpr
    ⟨quasiOnly_pareto, fun h => le_rfl⟩, fun p => ?_⟩
  exact problem_15_4_no_redistribution quasiOnlyEconomy rfl rfl p Empty.elim

end Kreps.EfficiencyAndCore
