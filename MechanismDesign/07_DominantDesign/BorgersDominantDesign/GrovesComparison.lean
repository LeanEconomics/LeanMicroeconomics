/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersDominantDesign.VCGMechanisms
import MWGMechanismDesign.BudgetBalance

/-!
# Relation to the Groves mechanisms of Mas-Colell, Whinston and Green

The definitions of Chapter 7 of Börgers and of Section 23.C of MWG agree up to the sign of the
transfers: MWG's transfers are received, those of Börgers are paid. With this, Green and Laffont's
theorem (MWG, Proposition 23.C.5) gives Corollary 7.1 on the unrestricted domain, and MWG's
Proposition 23.C.6 gives an impossibility result for balanced budgets.
-/

namespace Borgers.DominantDesign

variable {ι A : Type*} {Θ : ι → Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Efficiency in Definition 7.3 is condition (23.C.7) of MWG. -/
theorem isEfficient_iff_efficientProject [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} :
    IsEfficient u q ↔ MWG.MechanismDesign.EfficientProject u q := Iff.rfl

/-- Dominant strategy incentive compatibility is strategy-proofness in the quasilinear environment
of MWG, with received transfers `-t`. -/
theorem isDSIC_iff_strategyProof {u : (i : ι) → A → Θ i → ℝ} {q : ((i : ι) → Θ i) → A}
    {t : ι → ((i : ι) → Θ i) → ℝ} :
    IsDSIC u q t ↔ MWG.MechanismDesign.StrategyProof
      (MWG.MechanismDesign.qlU u fun _ => 0) (fun θ => (q θ, fun i => -t i θ)) := by
  simp only [IsDSIC, MWG.MechanismDesign.StrategyProof, MWG.MechanismDesign.qlU, zero_add,
    sub_eq_add_neg]
  exact ⟨fun h i θ x => h θ i x, fun h θ i x => h i θ x⟩

/-- VCG transfers are the Groves transfers of MWG with the opposite sign. -/
theorem hasVCGTransfers_iff_groves [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ} :
    HasVCGTransfers u q t ↔ ∃ h : (i : ι) → ((j : ι) → Θ j) → ℝ,
      MWG.MechanismDesign.IndepOwn h ∧
        ∀ θ i, -t i θ = MWG.MechanismDesign.grovesTransfer u q h θ i := by
  constructor
  · intro H
    choose τ hτ using H
    refine ⟨fun i θ => -τ i (others i θ), fun i θ x => by simp, fun θ i => ?_⟩
    simp only [MWG.MechanismDesign.grovesTransfer, hτ i θ]
    ring
  · rintro ⟨h, hh, ht⟩ i
    obtain ⟨τ, hτ⟩ := (exists_others_iff i (h i)).1 (hh i)
    refine ⟨fun η => -τ η, fun θ => ?_⟩
    have := ht θ i
    simp only [MWG.MechanismDesign.grovesTransfer, hτ θ] at this
    linarith

/-- **Corollary 7.1 on the unrestricted domain** (Green and Laffont): if every vector of utilities
of the alternatives is possible for every agent, then every dominant strategy incentive-compatible
mechanism with an efficient rule is a VCG mechanism. Neither finiteness of `A` nor any structure of
the type spaces is needed. -/
theorem corollary_7_1_unrestricted [Fintype ι] {u : (i : ι) → A → Θ i → ℝ}
    (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A} {t : ι → ((i : ι) → Θ i) → ℝ}
    (hIC : IsDSIC u q t) (hq : IsEfficient u q) : IsVCG u q t := by
  obtain ⟨h, hh, ht⟩ := MWG.MechanismDesign.proposition_23_C_5 (fun _ => 0) hu hq
    (isDSIC_iff_strategyProof.1 hIC)
  exact ⟨hq, hasVCGTransfers_iff_groves.2 ⟨h, hh, fun θ i => congrFun (ht θ) i⟩⟩

/-- On the unrestricted domain with at least two agents and two alternatives no efficient rule can
be implemented in dominant strategies with a balanced budget (Green and Laffont; MWG, Proposition
23.C.6): the welfare of an efficient rule is never of the form in Proposition 7.10. -/
theorem no_balanced_dsic_unrestricted [Fintype ι] (hN : 2 ≤ Fintype.card ι) {a b : A} (hab : a ≠ b)
    {u : (i : ι) → A → Θ i → ℝ} (hu : UnrestrictedDomain u) {q : ((i : ι) → Θ i) → A}
    (hq : IsEfficient u q) : ¬ ∃ t, IsDSIC u q t ∧ IsBudgetBalanced t := by
  rintro ⟨t, hIC, hb⟩
  refine MWG.MechanismDesign.proposition_23_C_6 hN hab (fun _ => 0) hu hq
    (isDSIC_iff_strategyProof.1 hIC) fun θ => ?_
  simp [hb θ]

/-- An instance of the condition of Proposition 7.10 (MWG, Exercise 23.C.10(b)): with at least three
agents and utilities `gᵢ(θᵢ) a - a² / 2` of a real decision `a`, the efficient rule is the mean of
the `gᵢ(θᵢ)`, and it is implementable in dominant strategies with a balanced budget. -/
theorem balanced_quadratic_instance [Fintype ι] (hN : 3 ≤ Fintype.card ι)
    (g : (i : ι) → Θ i → ℝ) :
    IsEfficient (MWG.MechanismDesign.quadV g) (fun θ => (∑ i, g i (θ i)) / Fintype.card ι) ∧
      ∃ t, IsDSIC (MWG.MechanismDesign.quadV g) (fun θ => (∑ i, g i (θ i)) / Fintype.card ι) t ∧
        IsBudgetBalanced t := by
  obtain ⟨h, t, ht, hb⟩ := MWG.MechanismDesign.exercise_23_C_10b hN g fun _ => 0
  refine ⟨h, fun i θ => -t θ i, isDSIC_iff_strategyProof.2 (by simpa using ht), fun θ => ?_⟩
  simp [hb θ]

end Borgers.DominantDesign
