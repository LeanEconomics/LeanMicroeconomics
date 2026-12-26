/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGeneralEquilibrium.SonnenscheinMantelDebreu
import MWGPositiveEquilibriumTheory.SMDTwoGoods

/-!
# Strictly convex preferences in Proposition 17.E.3 of Mas-Colell, Whinston and Green

`mwg_17_E_3_strictly_convex` restates `proposition_17_E_3` of the project
`17_PositiveEquilibriumTheory` (Mas-Colell, Whinston and Green, p. 602) with **strictly convex**
instead of convex preferences, in the vocabulary of that project. It is the form of the
Sonnenschein-Mantel-Debreu theorem of Chambers and Echenique, p. 130, on the price cone `P_ε`, with
continuous utility functions instead of preference relations.
-/

namespace CE.GeneralEquilibrium

open MWG.ConsumerChoice MWG.ClassicalDemand MWG.GeneralEquilibriumExamples
open MWG.PositiveEquilibriumTheory (pEps pEps_pos unitPEps unitPEps_isCompact unitPEps_subset
  pEps_normalize smd_demand_eq demandFn_eq indivExcessDemand excessDemand)

/-- **Proposition 17.E.3** of Mas-Colell, Whinston and Green (p. 602) with strictly convex
preferences: if `z` is continuous on `P_ε`, homogeneous of degree zero and satisfies Walras' law
there, then there is an exchange economy with `L` consumers (consumption sets `ℝ^L_+`, endowments
`≫ 0`, continuous, strongly monotone utilities representing strictly convex preferences) whose
demand at each `p ∈ P_ε` is single valued and whose aggregate excess demand is `z` on `P_ε`. -/
theorem mwg_17_E_3_strictly_convex {L : ℕ} {ε : ℝ} (hε : 0 < ε) {z : (Fin L → ℝ) → Fin L → ℝ}
    (hc : ContinuousOn z (pEps L ε)) (hH : ∀ p ∈ pEps L ε, ∀ α : ℝ, 0 < α → z (α • p) = z p)
    (hW : ∀ p ∈ pEps L ε, p ⬝ᵥ z p = 0) :
    ∃ E : ExchangeEconomy (Fin L) L, (∀ i, E.X i = nonnegOrthant L) ∧
      (∀ i, StrictlyPositive (E.ω i)) ∧
      (∀ i, Continuous (E.u i) ∧ UtilityStronglyMonotone (E.u i) ∧
        PrefStrictlyConvex (nonnegOrthant L) (utilityPref (E.u i))) ∧
      ∀ p ∈ pEps L ε, (∀ i, ∃ x, E.demand i p = {x}) ∧ excessDemand E p = z p := by
  have hsub : unitPEps L ε ⊆ pEps L ε := unitPEps_subset hε
  obtain ⟨u, ω, ζ, hu, hω, hζ⟩ := smd_utilities (unitPEps_isCompact L ε)
    (fun p hp => ⟨fun l => pEps_pos hε (hsub hp) l, hp.2.1⟩) (hc.mono hsub)
    fun p hp => hW p (hsub hp)
  let E : ExchangeEconomy (Fin L) L :=
    ExchangeEconomy.ofOrthant (fun i x => u i (x - ω)) fun _ => ω
  refine ⟨E, fun _ => rfl, fun _ => hω, fun i => ⟨(hu i).1.comp (by fun_prop), ?_, ?_⟩,
    fun p hp => ?_⟩
  · intro x _ y _ hxy hne
    have hlt : u i (x - ω) < u i (y - ω) :=
      (hu i).2.2 (sub_lt_sub_right (lt_of_le_of_ne hxy hne.symm) ω)
    exact ⟨hlt.le, not_le.2 hlt⟩
  · intro x _ y _ w _ hy hw hne t h0 h1
    have h := (hu i).2.1 (y - ω) (w - ω) (fun h => hne (sub_left_injective h)) t h0 h1
    have e : t • (y - ω) + (1 - t) • (w - ω) = t • y + (1 - t) • w - ω := by module
    rw [e] at h
    have hlt : u i (x - ω) < u i (t • y + (1 - t) • w - ω) := lt_of_le_of_lt (le_min hy hw) h
    exact ⟨hlt.le, not_le.2 hlt⟩
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact ⟨fun i => i.elim0, funext fun l => l.elim0⟩
    obtain ⟨ht, hq, hpe⟩ := pEps_normalize hL hε hp
    set t := √(p ⬝ᵥ p)
    set q := t⁻¹ • p with hqdef
    obtain ⟨hsum, hi⟩ := hζ q hq
    have hdem : ∀ i, E.demand i p = {ω + ζ i q} := by
      intro i
      have h := smd_demand_eq (u := u i) (ω := ω) (p := q) ht (fun y hy => by
        by_cases hy' : y = ζ i q
        · exact ⟨by rw [hy'], fun _ => hy'⟩
        · exact ⟨((hi i).2.2 y hy hy').le, fun h => absurd ((hi i).2.2 y hy hy') (not_lt.2 h)⟩)
        (hi i).1 (hi i).2.1
      rw [← hpe] at h
      exact h
    refine ⟨fun i => ⟨_, hdem i⟩, ?_⟩
    rw [excessDemand]
    simp only [indivExcessDemand, demandFn_eq E (hdem _)]
    have hωE : ∀ i, E.ω i = ω := fun _ => rfl
    simp only [hωE, add_sub_cancel_left]
    rw [hsum, hqdef]
    exact hH p hp _ (inv_pos.2 ht)

end CE.GeneralEquilibrium
