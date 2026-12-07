/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.QuasiEquilibrium

/-!
# Coalitions, the core and production rights

Kreps I, Definition 15.7 and Propositions 15.8–15.9, pp. 367–370.
Blocking requires weak improvement for every coalition member and strict improvement for one.
The five production-rights rules of pp. 369–370 are kept distinct.
-/

namespace Kreps.EfficiencyAndCore

open Kreps.EfficiencyAndCore.GeneralEquilibrium
open scoped BigOperators

variable {H F : Type*} [Fintype H] [Fintype F] {k : ℕ}

/-- A coalition's aggregate fraction of each firm's shares. -/
noncomputable def coalitionShare (E : Economy H F k) (S : Finset H) (f : F) : ℝ :=
  ∑ h ∈ S, E.share h f

/-- Feasibility for a coalition endowed with a scaled copy of each firm's technology. -/
def CoalitionFeasible (E : Economy H F k) (capacity : Finset H → F → ℝ)
    (S : Finset H) (y : H → Fin k → ℝ) : Prop :=
  (∀ h ∈ S, y h ∈ E.consumption h) ∧ ∃ z : F → Fin k → ℝ,
    (∀ f, z f ∈ E.production f) ∧ ∀ i,
      (∑ h ∈ S, y h i) ≤ (∑ h ∈ S, E.endowment h i) + ∑ f, capacity S f * z f i

/-- A nonempty coalition blocks an allocation when it can weakly improve everyone's
utility and strictly improve at least one member's utility. -/
def Blocks (E : Economy H F k) (capacity : Finset H → F → ℝ)
    (S : Finset H) (x : H → Fin k → ℝ) : Prop :=
  S.Nonempty ∧ ∃ y, CoalitionFeasible E capacity S y ∧
    (∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h)) ∧
      ∃ h ∈ S, E.utility h (x h) < E.utility h (y h)

/-- The core relative to the specified coalition production rights. -/
def InCore (E : Economy H F k) (capacity : Finset H → F → ℝ)
    (x : H → Fin k → ℝ) : Prop :=
  SociallyFeasible E x ∧ ∀ S, ¬ Blocks E capacity S x

/-- **Definition 15.7(a):** coalition feasibility in a pure-exchange economy. -/
def ExchangeCoalitionFeasible (E : Economy H Empty k) (S : Finset H)
    (y : H → Fin k → ℝ) : Prop :=
  (∀ h ∈ S, y h ∈ E.consumption h) ∧
    ∀ i, (∑ h ∈ S, y h i) ≤ ∑ h ∈ S, E.endowment h i

/-- With no firms, the general coalition feasibility definition is exactly Definition 15.7(a). -/
theorem exchangeCoalitionFeasible_iff (E : Economy H Empty k) (S : Finset H) (y) :
    CoalitionFeasible E (fun _ => Empty.elim) S y ↔ ExchangeCoalitionFeasible E S y := by
  constructor
  · rintro ⟨hy, z, hz, hc⟩
    exact ⟨hy, by simpa using hc⟩
  · rintro ⟨hy, hc⟩
    exact ⟨hy, Empty.elim, (fun f => nomatch f), by simpa using hc⟩

/-- **Definition 15.7(b):** the pure-exchange core. -/
def ExchangeCore (E : Economy H Empty k) (x : H → Fin k → ℝ) : Prop :=
  InCore E (fun _ => Empty.elim) x

/-- The book's contrapositive definition of the exchange core equals absence of blocking. -/
theorem definition_15_7 (E : Economy H Empty k) (x) :
    ExchangeCore E x ↔ SociallyFeasible E x ∧
      ∀ S : Finset H, S.Nonempty → ∀ y, ExchangeCoalitionFeasible E S y →
        (∀ h ∈ S, E.utility h (x h) ≤ E.utility h (y h)) →
          ∀ h ∈ S, E.utility h (y h) ≤ E.utility h (x h) := by
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun S hS y hy hw h hh => ?_⟩
    by_contra hb
    exact hn S ⟨hS, y, (exchangeCoalitionFeasible_iff E S y).mpr hy,
      hw, h, hh, lt_of_not_ge hb⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun S hb => ?_⟩
    obtain ⟨hS, y, hy, hw, h, hh, hb⟩ := hb
    exact (not_lt_of_ge (hn S hS y ((exchangeCoalitionFeasible_iff E S y).mp hy)
      hw h hh)) hb

/-- Aggregate wealth of a coalition, including its shares of equilibrium profits. -/
theorem coalition_wealth (E : Economy H F k) (S : Finset H) (p : Fin k → ℝ) (z) :
    (∑ h ∈ S, wealth E p z h) = (∑ h ∈ S, p ⬝ᵥ E.endowment h) +
      ∑ f, coalitionShare E S f * (p ⬝ᵥ z f) := by
  simp only [wealth, Finset.sum_add_distrib, coalitionShare]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => (Finset.sum_mul ..).symm

/-- Value bound for coalition production plans whenever scaled profits do not exceed
the coalition's ownership income. -/
theorem coalition_value_bound {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    {capacity : Finset H → F → ℝ} {S : Finset H} {y}
    (hy : CoalitionFeasible E capacity S y)
    (hc : ∀ f, 0 ≤ capacity S f)
    (hprofit : ∀ f, capacity S f * (p ⬝ᵥ z f) ≤
      coalitionShare E S f * (p ⬝ᵥ z f)) :
    (∑ h ∈ S, p ⬝ᵥ y h) ≤ ∑ h ∈ S, wealth E p z h := by
  obtain ⟨_, z', hz', hphysical⟩ := hy
  have hb : (∑ h ∈ S, y h) ≤ (∑ h ∈ S, E.endowment h) +
      ∑ f, capacity S f • z' f := by
    intro i
    simpa using hphysical i
  have hv := dot_mono hp hb
  simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hv
  rw [coalition_wealth]
  refine hv.trans (add_le_add le_rfl (Finset.sum_le_sum fun f _ => ?_))
  exact (mul_le_mul_of_nonneg_left (he.firm_optimal f _ (hz' f)) (hc f)).trans (hprofit f)

/-- The common separating-value proof of core membership, pp. 368–370. -/
theorem equilibrium_inCore {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    {capacity : Finset H → F → ℝ} (hc : ∀ S f, 0 ≤ capacity S f)
    (hprofit : ∀ S f, capacity S f * (p ⬝ᵥ z f) ≤
      coalitionShare E S f * (p ⬝ᵥ z f)) : InCore E capacity x := by
  refine ⟨he.sociallyFeasible, fun S hb => ?_⟩
  obtain ⟨_, y, hy, hw, h, hh, hs⟩ := hb
  have hlt : (∑ h ∈ S, wealth E p z h) < ∑ h ∈ S, p ⬝ᵥ y h :=
    Finset.sum_lt_sum (fun h hh => weakly_preferred_cost he (hu h) (hy.1 h hh) (hw h hh))
      ⟨h, hh, strictly_preferred_cost he (hy.1 h hh) hs⟩
  exact (not_lt_of_ge (coalition_value_bound he hp hy (hc S) (hprofit S))) hlt

/-- **Proposition 15.8 / Problem 15.5:** a nonnegative-price exchange equilibrium with
locally insatiable consumers belongs to the core defined by weak blocking. -/
theorem proposition_15_8 {E : Economy H Empty k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) : ExchangeCore E x :=
  equilibrium_inCore he hp hu (fun _ f => nomatch f) (fun _ f => nomatch f)

/-- Core membership implies Pareto efficiency through the coalition of the whole. -/
theorem exchangeCore_pareto {E : Economy H Empty k} {x} (hx : ExchangeCore E x) :
    ParetoEfficient E x := by
  classical
  refine ⟨hx.1, fun y hy hd => ?_⟩
  obtain ⟨hw, h, hh⟩ := hd
  obtain ⟨hmem, z, hz, hc⟩ := hy
  apply hx.2 Finset.univ
  refine ⟨⟨h, Finset.mem_univ h⟩, y, ?_, ?_, h, Finset.mem_univ h, hh⟩
  · exact ⟨fun h _ => hmem h, z, hz, by simpa using hc⟩
  · exact fun h _ => hw h

/-- Individual rationality is forced by singleton coalitions. -/
theorem exchangeCore_individuallyRational {E : Economy H Empty k} {x}
    (hx : ExchangeCore E x) (h : H) : E.utility h (E.endowment h) ≤ E.utility h (x h) := by
  classical
  by_contra hn
  have hs : E.utility h (x h) < E.utility h (E.endowment h) := lt_of_not_ge hn
  apply hx.2 {h}
  refine ⟨Finset.singleton_nonempty h, E.endowment, ?_, ?_, h, by simp, hs⟩
  · exact ⟨fun j _ => E.endowment_mem j, Empty.elim, (fun f => nomatch f), by simp⟩
  · intro j hj
    have hjh := Finset.mem_singleton.mp hj
    subst j
    exact hs.le

/-- Rule 1, p. 369: only the grand coalition can use production. -/
noncomputable def ruleOne : Finset H → F → ℝ := by
  classical
  exact fun S _ => if S = Finset.univ then 1 else 0

/-- Rule 2, p. 369: every coalition has access to every firm's full technology. -/
def ruleTwo : Finset H → F → ℝ := fun _ _ => 1

/-- Rule 3, p. 369: a coalition can use a firm only if it owns all shares. -/
noncomputable def ruleThree (E : Economy H F k) : Finset H → F → ℝ := fun S f =>
  if coalitionShare E S f = 1 then 1 else 0

/-- Rule 4, p. 369: a strict majority of shares gives control of the whole firm. -/
noncomputable def ruleFour (E : Economy H F k) : Finset H → F → ℝ := fun S f =>
  if 1 / 2 < coalitionShare E S f then 1 else 0

/-- Rule 5, p. 369: a coalition uses each technology scaled by its shareholding. -/
noncomputable def ruleFive (E : Economy H F k) : Finset H → F → ℝ := coalitionShare E

/-- Coalition shares are nonnegative. -/
theorem coalitionShare_nonneg (E : Economy H F k) (S : Finset H) (f : F) :
    0 ≤ coalitionShare E S f := Finset.sum_nonneg fun h _ => E.share_nonneg h f

/-- The grand coalition owns each entire firm. -/
theorem coalitionShare_univ (E : Economy H F k) (f : F) :
    coalitionShare E Finset.univ f = 1 := E.share_sum f

/-- **Proposition 15.9(a), rule 1:** profit income cannot decrease coalition purchasing power. -/
theorem proposition_15_9a_one {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f) : InCore E ruleOne x := by
  apply equilibrium_inCore he hp hu
  · intro S f
    unfold ruleOne
    split_ifs <;> norm_num
  · intro S f
    unfold ruleOne
    split_ifs with hS
    · simp [hS, coalitionShare_univ]
    · simpa using mul_nonneg (coalitionShare_nonneg E S f) (equilibrium_profit_nonneg he (h0 f))

/-- **Proposition 15.9(a), rule 3:** full ownership permits exactly the profits already owned. -/
theorem proposition_15_9a_three {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f) : InCore E (ruleThree E) x := by
  apply equilibrium_inCore he hp hu
  · intro S f
    unfold ruleThree
    split_ifs <;> norm_num
  · intro S f
    unfold ruleThree
    split_ifs with hS
    · simp [hS]
    · simpa using mul_nonneg (coalitionShare_nonneg E S f) (equilibrium_profit_nonneg he (h0 f))

/-- **Proposition 15.9(a), rule 5:** proportional production rights preserve core membership. -/
theorem proposition_15_9a_five {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h)) :
    InCore E (ruleFive E) x :=
  equilibrium_inCore he hp hu (coalitionShare_nonneg E) (fun _ _ => le_rfl)

/-- Profit maximizers under constant returns and an available zero plan earn zero profit. -/
theorem crs_profit_zero {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) {f : F} (h0 : 0 ∈ E.production f)
    (hcrs : ∀ y ∈ E.production f, ∀ a : ℝ, 0 ≤ a → a • y ∈ E.production f) :
    p ⬝ᵥ z f = 0 := by
  have hn := equilibrium_profit_nonneg he h0
  have htwo := he.firm_optimal f (2 • z f)
    (hcrs (z f) (he.production_mem f) 2 (by norm_num))
  rw [dotProduct_smul, smul_eq_mul] at htwo
  linarith

/-- **Proposition 15.9(b):** under constant returns, every nonnegative capacity rule
preserves core membership; in particular this covers all five printed rules. -/
theorem proposition_15_9b {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f)
    (hcrs : ∀ f y, y ∈ E.production f → ∀ a : ℝ, 0 ≤ a → a • y ∈ E.production f)
    (capacity : Finset H → F → ℝ) (hc : ∀ S f, 0 ≤ capacity S f) :
    InCore E capacity x := by
  apply equilibrium_inCore he hp hu hc
  intro S f
  simp [crs_profit_zero he (h0 f) (hcrs f)]

/-- **Proposition 15.9(b), all five printed rules:** constant returns permits every rule
without an additional production-rights hypothesis. -/
theorem proposition_15_9b_all {E : Economy H F k} {p x z}
    (he : WalrasianEquilibrium E p x z) (hp : 0 ≤ p)
    (hu : ∀ h, LocallyInsatiableOn (E.consumption h) (E.utility h))
    (h0 : ∀ f, 0 ∈ E.production f)
    (hcrs : ∀ f y, y ∈ E.production f → ∀ a : ℝ, 0 ≤ a → a • y ∈ E.production f) :
    InCore E ruleOne x ∧ InCore E ruleTwo x ∧ InCore E (ruleThree E) x ∧
      InCore E (ruleFour E) x ∧ InCore E (ruleFive E) x := by
  refine ⟨proposition_15_9a_one he hp hu h0, ?_, proposition_15_9a_three he hp hu h0,
    ?_, proposition_15_9a_five he hp hu⟩
  · exact proposition_15_9b he hp hu h0 hcrs ruleTwo (fun _ _ => zero_le_one)
  · apply proposition_15_9b he hp hu h0 hcrs (ruleFour E)
    intro S f
    unfold ruleFour
    split_ifs <;> norm_num

end Kreps.EfficiencyAndCore
