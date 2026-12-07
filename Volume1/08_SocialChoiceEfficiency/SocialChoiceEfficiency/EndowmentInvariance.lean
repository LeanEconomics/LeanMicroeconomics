/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import SocialChoiceEfficiency.SharingEfficiency

/-!
# Endowment decomposition and efficient net outcomes

Kreps I, p. 191, second conclusion and Problem 8.10. After subtracting private
endowments from net consumption, resource feasibility depends only on the sum
of venture income and private endowments. Private lower bounds and participation
constraints are intentionally absent in the two principal domains of this result.
-/

namespace Kreps.SocialChoiceEfficiency

variable {H S : Type*} [Fintype H]

/-- The inverse change of variables identifies original shares and net-consumption feasibility. -/
theorem net_consumption_feasible_iff (z : S → ℝ) (e x : SyndicateAllocation H S) (b : Prop) :
    x ∈ SharingDomain (fun s => z s + ∑ h, e s h) b ↔
      (∀ s, ∑ h, (x s h - e s h) ≤ z s) ∧ (b → ∀ s h, 0 ≤ x s h) := by
  simp only [SharingDomain, StateFeasible, Set.mem_ofPred_eq, Finset.sum_sub_distrib]
  constructor
  · intro hx
    exact ⟨fun s => by linarith [(hx s).1], fun hb s => (hx s).2 hb⟩
  · rintro ⟨hx, hn⟩ s
    exact ⟨by linarith [hx s], fun hb => hn hb s⟩

/-- **Problem 8.10**, equal total endowments give exactly the same net-outcome frontier. -/
theorem endowment_frontier_invariant (z z' : S → ℝ) (e e' : SyndicateAllocation H S)
    (htotal : ∀ s, z s + ∑ h, e s h = z' s + ∑ h, e' s h) (b : Prop)
    (p : H → SyndicateAllocation H S → SyndicateAllocation H S → Prop) :
    ParetoFrontier p (SharingDomain (fun s => z s + ∑ h, e s h) b) =
      ParetoFrontier p (SharingDomain (fun s => z' s + ∑ h, e' s h) b) := by
  rw [funext htotal]

end Kreps.SocialChoiceEfficiency
