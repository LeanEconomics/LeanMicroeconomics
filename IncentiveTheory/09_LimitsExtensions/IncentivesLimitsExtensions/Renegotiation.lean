/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.ExPostBargaining

/-!
# Renegotiation in the two-period model: separating and pooling contracts (Section 9.4)

Laffont and Martimort, pp. 338-341. The model of Chapter 2 is repeated twice with the same type and
the discount factor `δ`. A long-term contract consists of one menu for each period.

* `BasicModel.Separating`, `BasicModel.Pooling`: the two classes of renegotiation-proof contracts.
  Renegotiation-proofness is the absence of a Pareto-improving offer in period 2, given what the
  principal has learned.
* `separating_iff_outputs`: after separation this means efficient outputs in period 2.
* `equation_9_34`, `equation_9_35`, `equation_9_37`: the value of each class, attained by the
  contract of the book, with every constraint checked.
* `equation_9_38`, `proposition_9_3`: the comparison and the critical discount factor `δ₀`.
* `proposition_9_3_threshold_gt_one`: `δ₀ > 1`.
* `claim_9_full_commitment`: the full-commitment optimum is not renegotiation-proof.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-- A long-term contract: a menu for each of the two periods (Laffont-Martimort, p. 339). -/
structure LongContract where
  /-- The menu of period 1. -/
  first : Menu ℝ
  /-- The menu of period 2. -/
  second : Menu ℝ

namespace LongContract

variable (M : BasicModel) (δ : ℝ) (K : LongContract)

/-- The intertemporal rent of the efficient type. -/
def rentL : ℝ :=
  (K.first.te - M.θL * K.first.qe) + δ * (K.second.te - M.θL * K.second.qe)

/-- The intertemporal rent of the inefficient type. -/
def rentH : ℝ :=
  (K.first.ti - M.θH * K.first.qi) + δ * (K.second.ti - M.θH * K.second.qi)

/-- The principal's intertemporal payoff. -/
def value : ℝ := M.payoff K.first + δ * M.payoff K.second

/-- Outputs are nonnegative. -/
def Nonneg : Prop :=
  (0 ≤ K.first.qe ∧ 0 ≤ K.first.qi) ∧ 0 ≤ K.second.qe ∧ 0 ≤ K.second.qi

/-- Feasibility with full commitment: intertemporal incentive and participation constraints of both
types. -/
structure Commitment : Prop where
  nonneg : K.Nonneg
  equation_9_32 : K.rentL M δ ≥ K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi)
  incentive_high : K.rentH M δ ≥ K.rentL M δ - M.Δθ * (K.first.qe + δ * K.second.qe)
  equation_9_33 : 0 ≤ K.rentH M δ
  participation_low : 0 ≤ K.rentL M δ

/-- `(q, t)` cannot be renegotiated when the type `θ` is known: no other agreement is at least as
good for both parties and better for one. -/
def KnownProof (θ q t : ℝ) : Prop :=
  ¬ ∃ q' t', 0 ≤ q' ∧ M.S q - t ≤ M.S q' - t' ∧ t - θ * q ≤ t' - θ * q' ∧
    (M.S q - t < M.S q' - t' ∨ t - θ * q < t' - θ * q')

/-- **Separating renegotiation-proof contracts** (Laffont-Martimort, p. 339): the type is revealed
in period 1, and the contract of each type for period 2 cannot be renegotiated. -/
def Separating : Prop :=
  K.Commitment M δ ∧ KnownProof M M.θL K.second.qe K.second.te ∧
    KnownProof M M.θH K.second.qi K.second.ti

/-- `m` cannot be renegotiated when the principal believes that the type is efficient with
probability `b`: it is best for him among all incentive compatible menus that leave each type at
least the rent that `m` promises. -/
def BeliefProof (b : ℝ) (m : Menu ℝ) : Prop :=
  IsBest (Menu.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q)
    (exPost (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi))) (Menu.payoff M.S M.S b) m

/-- **Pooling renegotiation-proof contracts** (Laffont-Martimort, p. 340): one contract for both
types in period 1, a menu for period 2 that cannot be renegotiated at the prior belief, and the
participation constraints. -/
structure Pooling : Prop where
  nonneg : K.Nonneg
  pooled : K.first.te = K.first.ti ∧ K.first.qe = K.first.qi
  proof_second : BeliefProof M M.ν K.second
  participation_high : 0 ≤ K.rentH M δ
  participation_low : 0 ≤ K.rentL M δ

variable {M δ K}

/-- After separation, renegotiation-proofness means efficient outputs in period 2, for both types
(Laffont-Martimort, p. 339). -/
theorem separating_iff_outputs : K.Separating M δ ↔
    K.Commitment M δ ∧ K.second.qe = M.qL ∧ K.second.qi = M.qH := by
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, (claim_6_efficient_bargaining le_rfl h.nonneg.2.1).1.1 h1,
      (claim_6_efficient_bargaining M.θ_lt.le h.nonneg.2.2).1.1 h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, (claim_6_efficient_bargaining le_rfl h.nonneg.2.1).1.2 h1,
      (claim_6_efficient_bargaining M.θ_lt.le h.nonneg.2.2).1.2 h2⟩

variable (M)

/-- **(9.34)**: `V(q, q̄) = ν (S(q) - θL q) + (1 - ν) (S(q̄) - θH q̄ - ν/(1-ν) Δθ q̄)`. -/
noncomputable def staticValue (q y : ℝ) : ℝ :=
  M.ν * (M.S q - M.θL * q) + (1 - M.ν) * (M.S y - M.θH * y - M.ν / (1 - M.ν) * M.Δθ * y)

theorem staticValue_eq (q y : ℝ) : staticValue M q y =
    M.ν * (M.S q - M.θL * q) + ((1 - M.ν) * (M.S y - M.θH * y) - M.ν * M.Δθ * y) := by
  have := M.one_sub_ν_pos.ne'
  unfold staticValue
  field_simp

theorem staticValue_virtual (q y : ℝ) : staticValue M q y =
    M.ν * (M.S q - M.θL * q) + (1 - M.ν) * (M.S y - M.cV * y) := by
  simp only [staticValue, BasicModel.cV]; ring

theorem staticValue_pool (q : ℝ) : staticValue M q q = M.S q - M.θH * q := by
  rw [staticValue_eq, BasicModel.Δθ]; ring

/-- **(9.34)** (Laffont-Martimort, p. 340). For implementable outputs `0 ≤ q̄ ≤ q`, `V(q, q̄)` is
the largest payoff of the principal among the incentive feasible static menus with these outputs. -/
theorem equation_9_34 {q y : ℝ} (hy : 0 ≤ y) (hyq : y ≤ q) :
    (∃ m, M.IncentiveFeasible m ∧ m.qe = q ∧ m.qi = y ∧ M.payoff m = staticValue M q y) ∧
      ∀ m, M.IncentiveFeasible m → m.qe = q → m.qi = y → M.payoff m ≤ staticValue M q y := by
  have hΔ := M.Δθ_pos
  constructor
  · refine ⟨⟨M.Δθ * y + M.θL * q, q, 0 + M.θH * y, y⟩, ?_, rfl, rfl, ?_⟩
    · refine (BasicModel.equation_2_20_23 (hy.trans hyq) hy).2 ⟨by linarith, ?_, ?_, le_rfl⟩
      · have := mul_le_mul_of_nonneg_left hyq hΔ.le
        linarith
      · exact mul_nonneg hΔ.le hy
    · rw [staticValue_eq]; simp only [BasicModel.payoff, Menu.payoff]; ring
  · rintro m hm rfl rfl
    have h1 := (BasicModel.equation_2_18.2 hm).1
    have h2 := hm.2.2.2
    simp only at h2
    have h3 := mul_le_mul_of_nonneg_left h1 M.ν_pos.le
    have h4 := mul_nonneg M.one_sub_ν_pos.le h2
    rw [staticValue_eq, BasicModel.equation_2_19]
    linarith

variable {M}

/-- The principal's payoff under (9.32) and (9.33). -/
theorem value_le
    (h1 : K.rentL M δ ≥ K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi))
    (h2 : 0 ≤ K.rentH M δ) :
    K.value M δ ≤ staticValue M K.first.qe K.first.qi +
        δ * staticValue M K.second.qe K.second.qi ∧
      (K.value M δ = staticValue M K.first.qe K.first.qi +
          δ * staticValue M K.second.qe K.second.qi ↔
        K.rentH M δ = 0 ∧ K.rentL M δ = M.Δθ * (K.first.qi + δ * K.second.qi)) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have e : K.value M δ = staticValue M K.first.qe K.first.qi +
      δ * staticValue M K.second.qe K.second.qi -
      (M.ν * (K.rentL M δ - K.rentH M δ - M.Δθ * (K.first.qi + δ * K.second.qi)) +
        K.rentH M δ) := by
    simp only [value, staticValue_eq, BasicModel.payoff, Menu.payoff, rentL, rentH]
    ring
  have h3 := mul_nonneg hν.le (sub_nonneg.2 (show K.rentH M δ + M.Δθ * (K.first.qi +
    δ * K.second.qi) ≤ K.rentL M δ from h1))
  refine ⟨by rw [e]; linarith, fun h => ?_, fun ⟨h4, h5⟩ => by rw [e, h4, h5]; ring⟩
  have h4 : K.rentH M δ = 0 := by linarith
  refine ⟨h4, ?_⟩
  have h5 : M.ν * (K.rentL M δ - (K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi))) = 0 := by
    linarith
  have := (mul_eq_zero.1 h5).resolve_left hν.ne'
  linarith

theorem staticValue_le {q y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) :
    staticValue M q y ≤ staticValue M M.qL y ∧ staticValue M q y ≤ staticValue M q M.qSB ∧
      (q ≠ M.qL → staticValue M q y < staticValue M M.qL y) ∧
      (y ≠ M.qSB → staticValue M q y < staticValue M q M.qSB) := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  simp only [staticValue_virtual]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (M.qL_spec.2 q hq) hν.le]
  · linarith [mul_le_mul_of_nonneg_left (M.qSB_spec.2 y hy) hν'.le]
  · linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.θL).max_strict M.qL_spec hq h) hν]
  · linarith [mul_lt_mul_of_pos_left ((M.surplus.net M.cV).max_strict M.qSB_spec hy h) hν']

variable (M δ)

/-- The optimal separating contract of p. 340. In period 2 the efficient type is promised the rent
`Δθ q̄*` and the inefficient type zero. -/
noncomputable def separatingContract : LongContract :=
  ⟨M.sbMenu, ⟨M.Δθ * M.qH + M.θL * M.qL, M.qL, M.θH * M.qH, M.qH⟩⟩

/-- The optimal pooling contract of p. 341. -/
noncomputable def poolingContract : LongContract :=
  ⟨⟨M.θH * M.qH, M.qH, M.θH * M.qH, M.qH⟩, M.sbMenu⟩

/-- **(9.35)** (Laffont-Martimort, p. 340): the value of the best separating contract. -/
noncomputable def separatingValue : ℝ :=
  staticValue M M.qL M.qSB + δ * staticValue M M.qL M.qH

/-- **(9.37)** (Laffont-Martimort, p. 341): the value of the best pooling contract. -/
noncomputable def poolingValue : ℝ :=
  staticValue M M.qH M.qH + δ * staticValue M M.qL M.qSB

variable {M δ}

/-- **The optimal separating contract, (9.35)** (Laffont-Martimort, pp. 339-340). Among all
separating renegotiation-proof contracts, `separatingContract` is optimal, and its value is `V^S`. A
separating renegotiation-proof contract is optimal iff (9.32) and (9.33) bind and the first-period
outputs are `q̲*` and `q̄^SB`. The other two constraints are satisfied. -/
theorem equation_9_35 (hδ : 0 ≤ δ) :
    IsBest (Separating M δ) (value M δ) (separatingContract M) ∧
      (separatingContract M).value M δ = separatingValue M δ ∧
      ∀ K : LongContract, IsBest (Separating M δ) (value M δ) K ↔ K.Separating M δ ∧
        K.first.qe = M.qL ∧ K.first.qi = M.qSB ∧ K.rentH M δ = 0 ∧
          K.rentL M δ = M.Δθ * (M.qSB + δ * M.qH) := by
  have hΔ := M.Δθ_pos
  have hS := M.qSB_spec.1
  have hH := M.qH_spec.1
  have hSL := BasicModel.qSB_lt_qL (M := M)
  have hHL := M.claim_2_firstBest_order.1
  have hf : (separatingContract M).Separating M δ := by
    refine separating_iff_outputs.2 ⟨⟨⟨⟨M.qL_nonneg, hS⟩, M.qL_nonneg, hH⟩, ?_, ?_, ?_, ?_⟩,
      rfl, rfl⟩
    all_goals simp only [rentL, rentH, separatingContract, BasicModel.sbMenu]
    · apply le_of_eq; ring
    · have h1 := mul_le_mul_of_nonneg_left hSL.1 hΔ.le
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHL hδ) hΔ.le
      linarith
    · apply le_of_eq; ring
    · have h1 := mul_nonneg hΔ.le hS
      have h2 := mul_nonneg hδ (mul_nonneg hΔ.le hH)
      linarith
  have hv : (separatingContract M).value M δ = separatingValue M δ := by
    simp only [value, separatingValue, staticValue_eq, BasicModel.payoff, Menu.payoff,
      separatingContract, BasicModel.sbMenu]
    ring
  have hbound : ∀ K : LongContract, K.Separating M δ → K.value M δ ≤ separatingValue M δ ∧
      (separatingValue M δ ≤ K.value M δ → K.first.qe = M.qL ∧ K.first.qi = M.qSB ∧
        K.rentH M δ = 0 ∧ K.rentL M δ = M.Δθ * (M.qSB + δ * M.qH)) := by
    intro K hK
    obtain ⟨hc, e1, e2⟩ := separating_iff_outputs.1 hK
    obtain ⟨h1, h2⟩ := value_le hc.equation_9_32 hc.equation_9_33
    obtain ⟨a1, -, a3, -⟩ := staticValue_le (M := M) hc.nonneg.1.1 hc.nonneg.1.2
    obtain ⟨-, b2, -, b4⟩ := staticValue_le (M := M) M.qL_nonneg hc.nonneg.1.2
    rw [e1, e2] at h1 h2
    unfold separatingValue
    refine ⟨by linarith, fun h => ?_⟩
    have c1 : K.first.qe = M.qL := by by_contra hne; linarith [a3 hne]
    have c2 : K.first.qi = M.qSB := by by_contra hne; linarith [b4 hne]
    have c3 := h2.1 (le_antisymm h1 (by rw [c1, c2]; exact h))
    exact ⟨c1, c2, c3.1, by rw [c3.2, c2]⟩
  have hbest : IsBest (Separating M δ) (value M δ) (separatingContract M) :=
    ⟨hf, fun K hK => by rw [hv]; exact (hbound K hK).1⟩
  refine ⟨hbest, hv, fun K => ⟨fun h => ⟨h.1, (hbound K h.1).2 (hv ▸ h.2 _ hf)⟩, ?_⟩⟩
  rintro ⟨h, h1, h2, h3, h4⟩
  obtain ⟨hc, e1, e2⟩ := separating_iff_outputs.1 h
  refine ⟨h, fun K' hK' => (hbound K' hK').1.trans (le_of_eq ?_)⟩
  have := (value_le hc.equation_9_32 hc.equation_9_33).2.2 ⟨h3, by rw [h4, h2, e2]⟩
  rw [this, h1, h2, e1, e2, separatingValue]

/-- The optimal static menu cannot be renegotiated at the prior belief (Laffont-Martimort, p. 341).
-/
theorem sbMenu_beliefProof : BeliefProof M M.ν M.sbMenu := by
  have h := M.sbMenu_optimal
  have hf := h.1
  refine ⟨⟨hf.1, hf.2.1, le_rfl, le_rfl⟩, fun m hm => h.2 m ⟨hm.1, hm.2.1, ?_, ?_⟩⟩
  · exact hf.2.2.1.trans hm.2.2.1
  · exact hf.2.2.2.trans hm.2.2.2

/-- **(9.36)** (Laffont-Martimort, p. 340). In a pooling contract the intertemporal rents satisfy
`U̲ ≥ Ū + Δθ (q + δ q̄₂)`, where `q̄₂` is the second-period output of the inefficient type. -/
theorem equation_9_36 (hδ : 0 ≤ δ) (h : K.Pooling M δ) :
    K.rentL M δ ≥ K.rentH M δ + M.Δθ * (K.first.qi + δ * K.second.qi) := by
  have h1 := h.proof_second.1.2.1.1
  have h2 := mul_le_mul_of_nonneg_left h1 hδ
  simp only [rentL, rentH, h.pooled.1, h.pooled.2, BasicModel.Δθ]
  linarith

/-- **The optimal pooling contract, (9.37)** (Laffont-Martimort, pp. 340-341). Among all pooling
renegotiation-proof contracts, with any menu for period 2 that is renegotiation-proof,
`poolingContract` is optimal, and its value is `V^P`. Every optimal one has the first-period output
`q̄*` and, if `δ > 0`, the second-period outputs `q̲*` and `q̄^SB`. -/
theorem equation_9_37 (hδ : 0 ≤ δ) :
    IsBest (Pooling M δ) (value M δ) (poolingContract M) ∧
      (poolingContract M).value M δ = poolingValue M δ ∧
      ∀ K : LongContract, IsBest (Pooling M δ) (value M δ) K →
        K.first.qe = M.qH ∧ K.first.qi = M.qH ∧ K.rentH M δ = 0 ∧
          (0 < δ → K.second.qe = M.qL ∧ K.second.qi = M.qSB) := by
  have hΔ := M.Δθ_pos
  have hS := M.qSB_spec.1
  have hH := M.qH_spec.1
  have hf : (poolingContract M).Pooling M δ := by
    refine ⟨⟨⟨hH, hH⟩, M.qL_nonneg, hS⟩, ⟨rfl, rfl⟩, sbMenu_beliefProof, ?_, ?_⟩
    all_goals simp only [rentL, rentH, poolingContract, BasicModel.sbMenu]
    · apply le_of_eq; ring
    · have h1 := mul_nonneg hΔ.le hH
      have h2 := mul_nonneg hδ (mul_nonneg hΔ.le hS)
      simp only [BasicModel.Δθ] at h1 h2 ⊢
      linarith
  have hv : (poolingContract M).value M δ = poolingValue M δ := by
    simp only [value, poolingValue, staticValue_eq, BasicModel.payoff, Menu.payoff,
      poolingContract, BasicModel.sbMenu, BasicModel.Δθ]
    ring
  have hbound : ∀ K : LongContract, K.Pooling M δ → K.value M δ ≤ poolingValue M δ ∧
      (poolingValue M δ ≤ K.value M δ → K.first.qe = M.qH ∧ K.first.qi = M.qH ∧
        K.rentH M δ = 0 ∧ (0 < δ → K.second.qe = M.qL ∧ K.second.qi = M.qSB)) := by
    intro K hK
    obtain ⟨h1, h2⟩ := value_le (equation_9_36 hδ hK) hK.participation_high
    have hq := hK.nonneg.1.2
    rw [hK.pooled.2, staticValue_pool] at h1 h2
    have h3 := M.qH_spec.2 _ hq
    simp only at h3
    obtain ⟨a1, -, a3, -⟩ := staticValue_le (M := M) hK.nonneg.2.1 hK.nonneg.2.2
    obtain ⟨-, b2, -, b4⟩ := staticValue_le (M := M) M.qL_nonneg hK.nonneg.2.2
    have h4 := mul_le_mul_of_nonneg_left (a1.trans b2) hδ
    rw [poolingValue, staticValue_pool]
    refine ⟨by linarith, fun h => ?_⟩
    have c1 : K.first.qi = M.qH := by
      by_contra hne
      linarith [(M.surplus.net M.θH).max_strict M.qH_spec hq hne]
    have h5 := (h2.1 (by rw [c1] at h1 ⊢; linarith)).1
    refine ⟨hK.pooled.2.trans c1, c1, h5, fun hδ' => ?_⟩
    have h6 : staticValue M M.qL M.qSB ≤ staticValue M K.second.qe K.second.qi := by
      by_contra hne
      push Not at hne
      linarith [mul_lt_mul_of_pos_left hne hδ']
    exact ⟨by by_contra hne; linarith [a3 hne], by by_contra hne; linarith [b4 hne]⟩
  have hbest : IsBest (Pooling M δ) (value M δ) (poolingContract M) :=
    ⟨hf, fun K hK => by rw [hv]; exact (hbound K hK).1⟩
  exact ⟨hbest, hv, fun K h => (hbound K h.1).2 (hv ▸ h.2 _ hf)⟩

variable (M)

/-- **(9.38)** (Laffont-Martimort, p. 341). Both `V(q̄*, q̄*)` and `V(q̲*, q̄*)` are at most
`V(q̲*, q̄^SB)`; strictly less if `q̄* > 0`. -/
theorem equation_9_38 : max (staticValue M M.qH M.qH) (staticValue M M.qL M.qH) ≤
      staticValue M M.qL M.qSB ∧
    (0 < M.qH → staticValue M M.qH M.qH < staticValue M M.qL M.qH ∧
      staticValue M M.qL M.qH < staticValue M M.qL M.qSB) := by
  have hH := M.qH_spec.1
  obtain ⟨a1, -, a3, -⟩ := staticValue_le (M := M) hH hH
  obtain ⟨-, b2, -, b4⟩ := staticValue_le (M := M) M.qL_nonneg hH
  exact ⟨max_le (a1.trans b2) b2, fun h => ⟨a3 (M.qH_lt_qL h).ne,
    b4 (BasicModel.claim_2_downward.2 h).ne'⟩⟩

/-- **(9.39)**: the critical discount factor. -/
noncomputable def criticalDiscount : ℝ :=
  (staticValue M M.qL M.qSB - staticValue M M.qH M.qH) /
    (staticValue M M.qL M.qSB - staticValue M M.qL M.qH)

/-- **Proposition 9.3** (Laffont-Martimort, p. 341). Assume `q̄* > 0`, without which (9.39) is
`0/0`. The threshold `δ₀` of (9.39) is positive. The best separating renegotiation-proof contract
gives the principal at least as much as the best pooling one iff `δ ≤ δ₀`, and strictly more iff `δ
< δ₀`. -/
theorem proposition_9_3 (hq : 0 < M.qH) : 0 < criticalDiscount M ∧
    ∀ δ, 0 ≤ δ → ∀ KS KP : LongContract, IsBest (Separating M δ) (value M δ) KS →
      IsBest (Pooling M δ) (value M δ) KP →
        (KP.value M δ ≤ KS.value M δ ↔ δ ≤ criticalDiscount M) ∧
          (KP.value M δ < KS.value M δ ↔ δ < criticalDiscount M) := by
  obtain ⟨h1, h2⟩ := (equation_9_38 M).2 hq
  have hd : 0 < staticValue M M.qL M.qSB - staticValue M M.qL M.qH := by linarith
  refine ⟨div_pos (by linarith) hd, fun δ hδ KS KP hS hP => ?_⟩
  have eS : KS.value M δ = separatingValue M δ := by
    rw [← (equation_9_35 hδ).2.1]
    exact le_antisymm ((equation_9_35 hδ).1.2 _ hS.1) (hS.2 _ (equation_9_35 hδ).1.1)
  have eP : KP.value M δ = poolingValue M δ := by
    rw [← (equation_9_37 hδ).2.1]
    exact le_antisymm ((equation_9_37 hδ).1.2 _ hP.1) (hP.2 _ (equation_9_37 hδ).1.1)
  rw [eS, eP, criticalDiscount, le_div_iff₀ hd, lt_div_iff₀ hd, separatingValue, poolingValue]
  constructor <;> constructor <;> intro h <;> linarith

/-- **The threshold exceeds one**: `δ₀ = 1 + (V(q̲*, q̄*) - V(q̄*, q̄*)) / (V(q̲*, q̄^SB) - V(q̲*,
q̄*)) > 1`. So for every discount factor `δ ≤ 1` separation is strictly better than pooling; pooling
can only be optimal when the second period is longer than the first (footnote 14, p. 341). -/
theorem proposition_9_3_threshold_gt_one (hq : 0 < M.qH) : 1 < criticalDiscount M ∧
    criticalDiscount M = 1 + (staticValue M M.qL M.qH - staticValue M M.qH M.qH) /
      (staticValue M M.qL M.qSB - staticValue M M.qL M.qH) ∧
    ∀ δ, 0 ≤ δ → δ ≤ 1 → poolingValue M δ < separatingValue M δ := by
  obtain ⟨h1, h2⟩ := (equation_9_38 M).2 hq
  have hd : 0 < staticValue M M.qL M.qSB - staticValue M M.qL M.qH := by linarith
  have h3 : 1 < criticalDiscount M := by
    rw [criticalDiscount, lt_div_iff₀ hd]; linarith
  refine ⟨h3, ?_, fun δ h0 hδ => ?_⟩
  · rw [criticalDiscount]
    field_simp
    ring
  · have h4 := hδ.trans_lt h3
    rw [criticalDiscount, lt_div_iff₀ hd] at h4
    simp only [poolingValue, separatingValue]
    linarith

/-- **Full commitment and renegotiation** (Laffont-Martimort, pp. 338-339). With full commitment the
repetition of the optimal static menu is optimal. If `q̄* > 0`, it is not renegotiation-proof once
the types are separated. If the inefficient type's second-period output is raised to the efficient
level with his rent kept at zero, the efficient type strictly prefers to lie in period 1 (`δ > 0`).
-/
theorem claim_9_full_commitment {δ : ℝ} (hδ : 0 ≤ δ) :
    IsBest (Commitment M δ) (value M δ) ⟨M.sbMenu, M.sbMenu⟩ ∧
      (0 < M.qH → ¬ Separating M δ ⟨M.sbMenu, M.sbMenu⟩ ∧
        (0 < δ → rentL M δ ⟨M.sbMenu, M.sbMenu⟩ <
          rentH M δ ⟨M.sbMenu, ⟨M.sbMenu.te, M.sbMenu.qe, M.θH * M.qH, M.qH⟩⟩ +
            M.Δθ * (M.qSB + δ * M.qH))) := by
  have hΔ := M.Δθ_pos
  have hS := M.qSB_spec.1
  have hSL := BasicModel.qSB_lt_qL (M := M)
  refine ⟨⟨⟨⟨⟨M.qL_nonneg, hS⟩, M.qL_nonneg, hS⟩, ?_, ?_, ?_, ?_⟩, fun K hK => ?_⟩,
    fun hq => ⟨fun h => ?_, fun hδ' => ?_⟩⟩
  · simp only [rentL, rentH, BasicModel.sbMenu]; apply le_of_eq; ring
  · simp only [rentL, rentH, BasicModel.sbMenu]
    have h1 := mul_le_mul_of_nonneg_left hSL.1 hΔ.le
    have h2 := mul_le_mul_of_nonneg_left h1 hδ
    linarith
  · simp only [rentH, BasicModel.sbMenu]; apply le_of_eq; ring
  · simp only [rentL, BasicModel.sbMenu]
    have h1 := mul_nonneg hΔ.le hS
    have h2 := mul_nonneg hδ h1
    linarith
  · have h1 := (value_le hK.equation_9_32 hK.equation_9_33).1
    obtain ⟨a1, -, -, -⟩ := staticValue_le (M := M) hK.nonneg.1.1 hK.nonneg.1.2
    obtain ⟨-, b2, -, -⟩ := staticValue_le (M := M) M.qL_nonneg hK.nonneg.1.2
    obtain ⟨c1, -, -, -⟩ := staticValue_le (M := M) hK.nonneg.2.1 hK.nonneg.2.2
    obtain ⟨-, d2, -, -⟩ := staticValue_le (M := M) M.qL_nonneg hK.nonneg.2.2
    have h2 := mul_le_mul_of_nonneg_left (c1.trans d2) hδ
    have h3 : value M δ ⟨M.sbMenu, M.sbMenu⟩ =
        staticValue M M.qL M.qSB + δ * staticValue M M.qL M.qSB := by
      simp only [value, staticValue_eq, BasicModel.payoff, Menu.payoff, BasicModel.sbMenu]
      ring
    rw [h3]
    linarith
  · have h1 := (separating_iff_outputs.1 h).2.2
    exact (BasicModel.claim_2_downward.2 hq).ne h1
  · have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (BasicModel.claim_2_downward.2 hq) hδ') hΔ
    simp only [rentL, rentH, BasicModel.sbMenu]
    linarith

end LongContract

end Incentives.LimitsExtensions
