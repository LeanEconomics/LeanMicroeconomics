/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.ProfitContinuity
import Mathlib.Topology.Algebra.Order.UpperLower

/-!
# Identification of production technologies from profit

Kreps, Propositions 9.16–9.17 and Corollaries 9.18–9.19, pp. 213–216.
The profit function is extended-real valued throughout. Strictly positive prices
identify closed convex disposal technology whenever profit is finite at one such
price. Allowing all nonnegative prices removes this qualification.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- The closed free-disposal convex hull of Definition 9.15. -/
def ClosedFreeDisposalHull (Z : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  closure (FreeDisposalHull Z)

/-- A technology is contained in its closed disposal hull. -/
theorem subset_closedFreeDisposalHull (Z : Set (Fin k → ℝ)) : Z ⊆ ClosedFreeDisposalHull Z :=
  (subset_freeDisposalHull Z).trans subset_closure

/-- The closed disposal hull is closed and convex. -/
theorem closedFreeDisposalHull_geometry (Z : Set (Fin k → ℝ)) :
    IsClosed (ClosedFreeDisposalHull Z) ∧ Convex ℝ (ClosedFreeDisposalHull Z) :=
  ⟨isClosed_closure, (convex_freeDisposalHull Z).closure⟩

/-- Closure preserves free disposal. -/
theorem freeDisposal_closure {Z : Set (Fin k → ℝ)} (hZ : FreeDisposal Z) :
    FreeDisposal (closure Z) := by
  have hl : IsLowerSet Z := fun _ _ hle hz => hZ _ hz _ hle
  intro z hz z' hz'
  exact hl.closure hz' hz

/-- The closed disposal hull has free disposal. -/
theorem closedFreeDisposalHull_disposal (Z : Set (Fin k → ℝ)) :
    FreeDisposal (ClosedFreeDisposalHull Z) :=
  freeDisposal_closure (freeDisposal_freeDisposalHull Z)

/-- Set inclusion weakly increases the extended profit function, including infinite values. -/
theorem profitFn_mono {Z W : Set (Fin k → ℝ)} (hZW : Z ⊆ W) (p : Fin k → ℝ) :
    profitFn Z p ≤ profitFn W p := profitFn_le fun _ hz => le_profitFn (hZW hz)

/-- A closed convex disposal technology already equals its closed disposal hull. -/
theorem closedFreeDisposalHull_eq {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) : ClosedFreeDisposalHull Z = Z :=
  Set.Subset.antisymm (closure_minimal (freeDisposalHull_min Set.Subset.rfl hc hfd) hcl)
    (subset_closedFreeDisposalHull Z)

/-- Taking the closed free-disposal convex hull preserves every nonnegative-price profit. -/
theorem profitFn_closedFreeDisposalHull (Z : Set (Fin k → ℝ)) {p : Fin k → ℝ}
    (hp : 0 ≤ p) : profitFn (ClosedFreeDisposalHull Z) p = profitFn Z p := by
  have hge := profitFn_mono (subset_closedFreeDisposalHull Z) p
  by_cases hb : BddAbove ((fun z => p ⬝ᵥ z) '' Z)
  · rcases Z.eq_empty_or_nonempty with hZ | hne
    · subst hZ
      simp [ClosedFreeDisposalHull, FreeDisposalHull, profitFn]
    have hbnd : ClosedFreeDisposalHull Z ⊆ {z | p ⬝ᵥ z ≤ profit Z p} :=
      closure_minimal (profit_bound_freeDisposalHull hp
        (fun z hz => le_csSup hb ⟨z, hz, rfl⟩))
        (isClosed_le (by fun_prop) continuous_const)
    apply le_antisymm _ hge
    rw [profitFn_eq_coe hne hb]
    exact profitFn_le fun z hz => EReal.coe_le_coe_iff.mpr (hbnd hz)
  · rw [profitFn_eq_top hb] at hge ⊢
    exact le_antisymm le_top hge

/-- Proposition 9.16: equality of closed disposal hulls implies equality of profit functions. -/
theorem proposition_9_16 {Z W : Set (Fin k → ℝ)}
    (heq : ClosedFreeDisposalHull Z = ClosedFreeDisposalHull W)
    {p : Fin k → ℝ} (hp : 0 ≤ p) : profitFn Z p = profitFn W p := by
  rw [← profitFn_closedFreeDisposalHull Z hp, heq, profitFn_closedFreeDisposalHull W hp]

/-- Corollary 9.19: all nonnegative prices identify precisely the closed disposal hull. -/
theorem corollary_9_19 (Z W : Set (Fin k → ℝ)) :
    ClosedFreeDisposalHull Z = ClosedFreeDisposalHull W ↔
      ∀ p : Fin k → ℝ, 0 ≤ p → profitFn Z p = profitFn W p := by
  constructor
  · intro h p hp
    exact proposition_9_16 h hp
  · intro h
    rw [proposition_5_C_1_iii_nonneg (closedFreeDisposalHull_geometry Z).1
      (closedFreeDisposalHull_geometry Z).2 (closedFreeDisposalHull_disposal Z),
      proposition_5_C_1_iii_nonneg (closedFreeDisposalHull_geometry W).1
      (closedFreeDisposalHull_geometry W).2 (closedFreeDisposalHull_disposal W)]
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hz p hp
    · rw [profitFn_closedFreeDisposalHull W hp, ← h p hp,
        ← profitFn_closedFreeDisposalHull Z hp]
      exact hz p hp
    · rw [profitFn_closedFreeDisposalHull Z hp, h p hp,
        ← profitFn_closedFreeDisposalHull W hp]
      exact hz p hp

/-- Positive prices identify the hull if the common profit is finite at one positive price. -/
theorem closedFreeDisposalHull_eq_of_positive_profit {Z W : Set (Fin k → ℝ)}
    (heq : ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = profitFn W p)
    {p₀ : Fin k → ℝ} (hp₀ : StrictlyPositive p₀)
    (hfinite : profitFn Z p₀ < ⊤) : ClosedFreeDisposalHull Z = ClosedFreeDisposalHull W := by
  have hbZ : BddAbove ((fun z => p₀ ⬝ᵥ z) '' ClosedFreeDisposalHull Z) := by
    apply profitFn_lt_top_iff.mp
    rwa [profitFn_closedFreeDisposalHull Z (fun i => (hp₀ i).le)]
  have hbW : BddAbove ((fun z => p₀ ⬝ᵥ z) '' ClosedFreeDisposalHull W) := by
    apply profitFn_lt_top_iff.mp
    rw [profitFn_closedFreeDisposalHull W (fun i => (hp₀ i).le), ← heq p₀ hp₀]
    exact hfinite
  rw [proposition_5_C_1_iii (closedFreeDisposalHull_geometry Z).1
    (closedFreeDisposalHull_geometry Z).2 (closedFreeDisposalHull_disposal Z) hp₀ hbZ,
    proposition_5_C_1_iii (closedFreeDisposalHull_geometry W).1
    (closedFreeDisposalHull_geometry W).2 (closedFreeDisposalHull_disposal W) hp₀ hbW]
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro hz p hp
  · rw [profitFn_closedFreeDisposalHull W (fun i => (hp i).le), ← heq p hp,
      ← profitFn_closedFreeDisposalHull Z (fun i => (hp i).le)]
    exact hz p hp
  · rw [profitFn_closedFreeDisposalHull Z (fun i => (hp i).le), heq p hp,
      ← profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
    exact hz p hp

/-- Proposition 9.17: different hulls have different profits, except when both are infinite
at every strictly positive price. -/
theorem proposition_9_17 {Z W : Set (Fin k → ℝ)}
    (hneq : ClosedFreeDisposalHull Z ≠ ClosedFreeDisposalHull W) :
    (∃ p : Fin k → ℝ, StrictlyPositive p ∧ profitFn Z p ≠ profitFn W p) ∨
      ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = ⊤ ∧ profitFn W p = ⊤ := by
  by_cases h : ∃ p : Fin k → ℝ, StrictlyPositive p ∧ profitFn Z p ≠ profitFn W p
  · exact Or.inl h
  have heq : ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = profitFn W p := by
    intro p hp
    by_contra hn
    exact h ⟨p, hp, hn⟩
  right
  intro p hp
  have htop : profitFn Z p = ⊤ := by
    by_contra ht
    exact hneq (closedFreeDisposalHull_eq_of_positive_profit heq hp (lt_top_iff_ne_top.mpr ht))
  exact ⟨htop, (heq p hp).symm.trans htop⟩

/-- Corollary 9.18, recovery of a closed convex free-disposal technology from finite profit. -/
theorem corollary_9_18_recovery {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hfin : FinitePositiveProfit Z) :
    Z = {z | ∀ p : Fin k → ℝ, StrictlyPositive p →
      ((p ⬝ᵥ z : ℝ) : EReal) ≤ profitFn Z p} :=
  proposition_5_C_1_iii hcl hc hfd (p₀ := 1) (fun _ => one_pos) (hfin 1 (fun _ => one_pos))

/-- Problem 9.8: positive-price profit dominance identifies hull inclusion whenever the
larger technology has a finite profit at some positive price. -/
theorem problem_9_8 {Z W : Set (Fin k → ℝ)} {p₀ : Fin k → ℝ}
    (hp₀ : StrictlyPositive p₀) (hW : profitFn W p₀ < ⊤) :
    ClosedFreeDisposalHull Z ⊆ ClosedFreeDisposalHull W ↔
      ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p ≤ profitFn W p := by
  constructor
  · intro h p hp
    rw [← profitFn_closedFreeDisposalHull Z (fun i => (hp i).le),
      ← profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
    exact profitFn_mono h p
  · intro h z hz
    have hb : BddAbove ((fun z => p₀ ⬝ᵥ z) '' ClosedFreeDisposalHull W) := by
      apply profitFn_lt_top_iff.mp
      rwa [profitFn_closedFreeDisposalHull W (fun i => (hp₀ i).le)]
    rw [proposition_5_C_1_iii (closedFreeDisposalHull_geometry W).1
      (closedFreeDisposalHull_geometry W).2 (closedFreeDisposalHull_disposal W) hp₀ hb]
    intro p hp
    have hbound := le_profitFn (p := p) hz
    rw [profitFn_closedFreeDisposalHull Z (fun i => (hp i).le)] at hbound
    rw [profitFn_closedFreeDisposalHull W (fun i => (hp i).le)]
    exact hbound.trans (h p hp)

/-- A supporting vector is feasible in a recovered closed convex disposal technology. -/
theorem profitSubgradient_iff_supply {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hfin : FinitePositiveProfit Z)
    {p z : Fin k → ℝ} : ProfitSubgradient Z p z ↔ z ∈ supply Z p := by
  constructor
  · intro h
    have hz : z ∈ Z := by rw [corollary_9_18_recovery hcl hc hfd hfin]; exact h.2
    exact (proposition_9_3_subgradient hz).mpr h
  · intro h
    exact (proposition_9_3_subgradient h.1).mp h

/-- Corollary 9.18: the technology is the closed disposal hull of all its profit subgradients. -/
theorem corollary_9_18_subgradient_hull {Z : Set (Fin k → ℝ)} (hcl : IsClosed Z)
    (hc : Convex ℝ Z) (hfd : FreeDisposal Z) (hne : Z.Nonempty)
    (hfin : FinitePositiveProfit Z) :
    Z = ClosedFreeDisposalHull
      {z | ∃ p : Fin k → ℝ, StrictlyPositive p ∧ ProfitSubgradient Z p z} := by
  let S := {z | ∃ p : Fin k → ℝ, StrictlyPositive p ∧ ProfitSubgradient Z p z}
  have hsub : S ⊆ Z := by
    rintro z ⟨p, _, hz⟩
    exact ((profitSubgradient_iff_supply hcl hc hfd hfin).mp hz).1
  have heq : ∀ p : Fin k → ℝ, StrictlyPositive p → profitFn Z p = profitFn S p := by
    intro p hp
    obtain ⟨z, hz⟩ := supply_nonempty_of_locally_finite hcl hne
      (finitePositiveProfit_eventually hfin hp)
    apply le_antisymm
    · rw [profitFn_eq_of_mem_supply hz]
      exact le_profitFn (p := p) ⟨p, hp, (proposition_9_3_subgradient hz.1).mp hz⟩
    · exact profitFn_mono hsub p
  exact (closedFreeDisposalHull_eq hcl hc hfd).symm.trans
    (closedFreeDisposalHull_eq_of_positive_profit heq (p₀ := 1) (fun _ => one_pos)
      (profitFn_lt_top_iff.mpr (hfin 1 (fun _ => one_pos))))

end Kreps.CompetitiveFirms
