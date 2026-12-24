/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.BasicModel

/-!
# Ex ante contracting with limited liability: Propositions 3.4 and 3.5

Laffont and Martimort, Section 3.6 (pp. 124-127) and Appendix 3.3 (pp. 144-146). The agent accepts
the contract before he learns his type (3.80), and is protected by limited liability of extent `l`,
either on rents, (3.77), (3.78), or on transfers, (3.75), (3.76).

* `LiabilityRents`, `LiabilityTransfers`: feasible contracts, with both incentive constraints.
* `proposition_3_4_optimal_iff` and `proposition_3_4_first`, `_second`, `_third`: Proposition 3.4
  for every real `l`, as printed, with the ex ante rent `max(0, ν Δθ q̄L - l)`.
* `proposition_3_5_first`, `_second`, `_third`: Proposition 3.5, with the first threshold corrected,
  for every real `l`. In all regimes the ex ante participation constraint binds
  (`proposition_3_5_rent`).

Corrections. In Proposition 3.5 (and on p. 145) the first best is attained iff
`l ≥ -(ν θ + (1 - ν) θ̄) q̄*`, not iff `l ≥ -(ν θ q* + (1 - ν) θ̄ q̄*)`: the printed threshold
ignores that (3.76), (3.79) and (3.80) together require `l ≥ -(ν θ + (1 - ν) θ̄) q̄`; see
`proposition_3_5_printed_false`. In the first regimes the constraint (3.79) need not bind: the rents
are not unique there. On p. 144 the condition `q̄ ≥ q̄*` should be `q̄ ≤ q̄*`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- The expected rent `ν U_e + (1 - ν) U_i`. -/
def expectedRent (B : BasicModel) (K : RentContract ℝ) : ℝ := B.ν * K.Ue + (1 - B.ν) * K.Ui

/-- The principal's payoff (2.19) in the basic model. -/
def liabilityPayoff (B : BasicModel) (K : RentContract ℝ) : ℝ :=
  B.ν * (B.S K.qe - B.θL * K.qe - K.Ue) + (1 - B.ν) * (B.S K.qi - B.θH * K.qi - K.Ui)

/-- Feasible contracts with limited liability on rents: nonnegative outputs, incentive constraints
((3.79) and that of the inefficient type), (3.80), (3.77) and (3.78). -/
def LiabilityRents (B : BasicModel) (l : ℝ) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (K.Ui + B.Δθ * K.qi ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe ≤ K.Ui) ∧
    0 ≤ expectedRent B K ∧ -l ≤ K.Ue ∧ -l ≤ K.Ui

/-- Feasible contracts with limited liability on transfers: as before, with (3.75) and (3.76), that
is, (3.140) and (3.141), in place of (3.77) and (3.78). -/
def LiabilityTransfers (B : BasicModel) (l : ℝ) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (K.Ui + B.Δθ * K.qi ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe ≤ K.Ui) ∧
    0 ≤ expectedRent B K ∧ -l ≤ K.Ue + B.θL * K.qe ∧ -l ≤ K.Ui + B.θH * K.qi

variable {B : BasicModel} {l : ℝ}

theorem liabilityPayoff_eq (K : RentContract ℝ) : liabilityPayoff B K =
    B.ν * (B.S K.qe - B.θL * K.qe) + (1 - B.ν) * (B.S K.qi - B.θH * K.qi) - expectedRent B K := by
  unfold liabilityPayoff expectedRent; ring

/-- The monotonicity condition `q̄ ≤ q`. -/
theorem ic_order {K : RentContract ℝ} (h1 : K.Ui + B.Δθ * K.qi ≤ K.Ue)
    (h2 : K.Ue - B.Δθ * K.qe ≤ K.Ui) : K.qi ≤ K.qe :=
  le_of_mul_le_mul_left (by linarith) B.Δθ_pos

/-- **Limited liability on rents, general form.** If `ys ≤ q̄*` is the strict maximiser of
`S(y) - θ̄ y - (ν/(1 - ν)) Δθ max(l/(ν Δθ), y)`, a contract is optimal iff the outputs are `q*`,
`ys`, the expected rent is `max(0, ν Δθ ys - l)`, and the contract is feasible. -/
theorem proposition_3_4_optimal_iff {ys : ℝ}
    (hy : StrictMax (kinkObj B.S B.θH (B.ν / (1 - B.ν) * B.Δθ) (l / (B.ν * B.Δθ))) ys)
    (hle : ys ≤ B.qH) {K : RentContract ℝ} :
    IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔ LiabilityRents B l K ∧ K.qe = B.qL ∧
      K.qi = ys ∧ expectedRent B K = max 0 (B.ν * B.Δθ * ys - l) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hνD := mul_pos hν hD
  have hyL : ys ≤ B.qL := hle.trans BasicModel.claim_2_firstBest_order.1
  have hkink : ∀ y, (1 - B.ν) * (B.S y - B.θH * y) - max 0 (B.ν * B.Δθ * y - l) =
      (1 - B.ν) * kinkObj B.S B.θH (B.ν / (1 - B.ν) * B.Δθ) (l / (B.ν * B.Δθ)) y + l := by
    intro y
    have e : B.ν * B.Δθ * max (l / (B.ν * B.Δθ)) y = l + max 0 (B.ν * B.Δθ * y - l) := by
      rw [mul_max_of_nonneg _ _ hνD.le, mul_div_cancel₀ _ hνD.ne', ← max_add_add_left]
      congr 1 <;> ring
    have e2 : max 0 (B.ν * B.Δθ * y - l) = B.ν * B.Δθ * max (l / (B.ν * B.Δθ)) y - l := by
      rw [e]; ring
    rw [e2]; unfold kinkObj; field_simp; ring
  have hrent : ∀ K, LiabilityRents B l K → max 0 (B.ν * B.Δθ * K.qi - l) ≤ expectedRent B K := by
    rintro K ⟨-, ⟨h1, -⟩, h2, -, h3⟩
    refine max_le h2 ?_
    have := mul_le_mul_of_nonneg_left h1 hν.le
    unfold expectedRent; linarith
  have bound : ∀ K, LiabilityRents B l K → liabilityPayoff B K ≤
        B.ν * (B.S B.qL - B.θL * B.qL) + ((1 - B.ν) * (B.S ys - B.θH * ys) -
          max 0 (B.ν * B.Δθ * ys - l)) ∧
      (B.ν * (B.S B.qL - B.θL * B.qL) + ((1 - B.ν) * (B.S ys - B.θH * ys) -
          max 0 (B.ν * B.Δθ * ys - l)) ≤ liabilityPayoff B K →
        K.qe = B.qL ∧ K.qi = ys ∧ expectedRent B K = max 0 (B.ν * B.Δθ * ys - l)) := by
    intro K hK
    have h1 := hrent K hK
    have h2 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
    have h3 := mul_le_mul_of_nonneg_left (hy.le hK.1.2) hn.le
    have h4 := hkink K.qi
    have h5 := hkink ys
    simp only at h2
    rw [liabilityPayoff_eq]
    refine ⟨by linarith, fun he => ?_⟩
    have c1 : K.qe = B.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec hK.1.1 hne) hν
      linarith
    have c2 : K.qi = ys := hy.eq hK.1.2 (le_of_mul_le_mul_left (by linarith) hn)
    rw [c2] at h1 h4
    exact ⟨c1, c2, le_antisymm (by rw [c1, c2] at he; linarith) h1⟩
  -- a feasible contract that attains the bound
  set E := max 0 (B.ν * B.Δθ * ys - l) with hE
  have hE0 : 0 ≤ E := le_max_left _ _
  have hE1 : B.ν * B.Δθ * ys - l ≤ E := le_max_right _ _
  have m0 := mul_nonneg hD.le hy.1
  have m1 := mul_le_mul_of_nonneg_left hyL hD.le
  have hc : LiabilityRents B l ⟨E + (1 - B.ν) * (B.Δθ * ys), B.qL, E - B.ν * (B.Δθ * ys), ys⟩ := by
    refine ⟨⟨B.qL_nonneg, hy.1⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · unfold expectedRent; simp only; linarith
    · simp only; linarith
    · simp only; linarith
  have hv : liabilityPayoff B ⟨E + (1 - B.ν) * (B.Δθ * ys), B.qL, E - B.ν * (B.Δθ * ys), ys⟩ =
      B.ν * (B.S B.qL - B.θL * B.qL) + ((1 - B.ν) * (B.S ys - B.θH * ys) - E) := by
    unfold liabilityPayoff; ring
  constructor
  · intro h
    have := h.2 _ hc
    rw [hv] at this
    exact ⟨h.1, (bound K h.1).2 this⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
    rw [liabilityPayoff_eq, h2, h3, h4]; ring

/-- **Proposition 3.4, first item** (Laffont-Martimort, p. 125): `l ≥ ν Δθ q̄*`. The first best is
attained: a contract is optimal iff it is feasible with first-best outputs and zero expected rent.
The contract with the rents of Section 2.12.1, `(1 - ν) Δθ q̄*` and `-ν Δθ q̄*`, is optimal. -/
theorem proposition_3_4_first (h : B.ν * B.Δθ * B.qH ≤ l) :
    (∀ K, IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔ LiabilityRents B l K ∧ K.qe = B.qL ∧
      K.qi = B.qH ∧ expectedRent B K = 0) ∧
    IsBest (LiabilityRents B l) (liabilityPayoff B)
      ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ := by
  have hνD := mul_pos B.ν_pos B.Δθ_pos
  have hk := (mul_pos B.odds_pos B.Δθ_pos).le
  have hy := kink_high B.surplus.concaveFn hk B.qH_spec ((le_div_iff₀' hνD).2 h)
  have key : ∀ K, IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔ LiabilityRents B l K ∧
      K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0 := fun K => by
    rw [proposition_3_4_optimal_iff hy le_rfl, max_eq_left (by linarith)]
  refine ⟨key, (key _).2 ⟨⟨⟨B.qL_nonneg, B.qH_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩⟩
  · simp only; linarith
  · simp only
    linarith [mul_le_mul_of_nonneg_left (BasicModel.claim_2_firstBest_order (M := B)).1 B.Δθ_pos.le]
  · unfold expectedRent; simp only; linarith
  · have := mul_nonneg B.Δθ_pos.le B.qH_nonneg
    simp only; linarith
  · simp only; linarith
  · unfold expectedRent; simp only; ring

/-- **Proposition 3.4, second item, with (3.81)** (Laffont-Martimort, p. 125):
`ν Δθ q̄SB ≤ l ≤ ν Δθ q̄*`. The optimal contract is unique; `l = ν Δθ q̄L`, and (3.79), (3.80),
(3.78) bind. -/
theorem proposition_3_4_second (h1 : B.ν * B.Δθ * B.qSB ≤ l) (h2 : l ≤ B.ν * B.Δθ * B.qH)
    {K : RentContract ℝ} : IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔
      K.qe = B.qL ∧ l = B.ν * B.Δθ * K.qi ∧ K.Ui = -l ∧ K.Ue = K.Ui + B.Δθ * K.qi := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hνD := mul_pos hν hD
  have hk := (mul_pos B.odds_pos hD).le
  have t1 := (le_div_iff₀' hνD).2 h1
  have t2 := (div_le_iff₀' hνD).2 h2
  have hy := kink_mid B.surplus.concaveFn (T := l / (B.ν * B.Δθ)) hk B.qSB_spec t1 fun x h0 hx =>
    conc_deriv_gt B.surplus.concaveFn B.qH_spec h0 (hx.trans_le t2)
  have e : B.ν * B.Δθ * (l / (B.ν * B.Δθ)) = l := mul_div_cancel₀ _ hνD.ne'
  rw [proposition_3_4_optimal_iff hy t2, e, sub_self, max_self]
  constructor
  · rintro ⟨⟨-, ⟨a1, -⟩, -, -, a2⟩, b1, b2, b3⟩
    have b4 : l = B.ν * B.Δθ * K.qi := by rw [b2, e]
    have c1 := mul_le_mul_of_nonneg_left a1 hν.le
    unfold expectedRent at b3
    have c2 : K.Ui = -l := by linarith
    refine ⟨b1, b4, c2, ?_⟩
    have : B.ν * K.Ue = B.ν * (K.Ui + B.Δθ * K.qi) := by linarith
    exact mul_left_cancel₀ hν.ne' this
  · rintro ⟨b1, b2, b3, b4⟩
    have b5 : K.qi = l / (B.ν * B.Δθ) := by rw [eq_div_iff hνD.ne']; linarith
    have b6 : 0 ≤ K.qi := by rw [b5]; exact hy.1
    have b7 : K.qi ≤ K.qe := by
      rw [b5, b1]; exact t2.trans BasicModel.claim_2_firstBest_order.1
    have b8 := mul_nonneg hD.le b6
    have b9 := mul_le_mul_of_nonneg_left b7 hD.le
    have b10 : expectedRent B K = 0 := by
      unfold expectedRent; rw [b4, b3]; linarith
    exact ⟨⟨⟨b6.trans b7, b6⟩, ⟨b4.ge, by linarith⟩, b10.ge, by linarith, by linarith⟩, b1, b5, b10⟩

/-- **Proposition 3.4, third item** (Laffont-Martimort, pp. 125-126): `l < ν Δθ q̄SB`. The optimal
contract is unique, with the second-best output of the case of ex post participation constraints;
(3.79) and (3.78) bind and the agent's ex ante rent is `-l + ν Δθ q̄SB > 0`. -/
theorem proposition_3_4_third (h : l < B.ν * B.Δθ * B.qSB) {K : RentContract ℝ} :
    (IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔
      K.qe = B.qL ∧ K.qi = B.qSB ∧ K.Ui = -l ∧ K.Ue = -l + B.Δθ * B.qSB) ∧
    (IsBest (LiabilityRents B l) (liabilityPayoff B) K →
      expectedRent B K = -l + B.ν * B.Δθ * B.qSB ∧ 0 < expectedRent B K) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hνD := mul_pos hν hD
  have hk := (mul_pos B.odds_pos hD).le
  have t1 := (div_le_iff₀' hνD).2 h.le
  have hy := kink_low B.surplus.concaveFn hk B.qSB_spec t1
  have hSB : B.qSB ≤ B.qH := conc_anti B.surplus.concaveFn B.θH_lt_cV.le B.qH_spec B.qSB_spec
  have hr : max 0 (B.ν * B.Δθ * B.qSB - l) = B.ν * B.Δθ * B.qSB - l :=
    max_eq_right (by linarith)
  have main := proposition_3_4_optimal_iff hy hSB (K := K)
  rw [hr] at main
  refine ⟨?_, fun hK => ?_⟩
  · rw [main]
    constructor
    · rintro ⟨⟨-, ⟨a1, -⟩, -, -, a2⟩, b1, b2, b3⟩
      rw [b2] at a1
      have c1 := mul_le_mul_of_nonneg_left a1 hν.le
      unfold expectedRent at b3
      have c2 : K.Ui = -l := by linarith
      refine ⟨b1, b2, c2, ?_⟩
      have : B.ν * K.Ue = B.ν * (-l + B.Δθ * B.qSB) := by rw [c2] at b3; linarith
      exact mul_left_cancel₀ hν.ne' this
    · rintro ⟨b1, b2, b3, b4⟩
      have b8 := mul_nonneg hD.le B.qSB_nonneg
      have b9 := mul_le_mul_of_nonneg_left
        (hSB.trans (BasicModel.claim_2_firstBest_order (M := B)).1) hD.le
      have b10 : expectedRent B K = B.ν * B.Δθ * B.qSB - l := by
        unfold expectedRent; rw [b4, b3]; ring
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, b1, b2, b10⟩
      · rw [b1]; exact B.qL_nonneg
      · rw [b2]; exact B.qSB_nonneg
      · rw [b2, b3, b4]
      · rw [b1, b3, b4]; linarith
      · rw [b10]; linarith
      · rw [b4]; linarith
      · rw [b3]
  · have := (main.1 hK).2.2.2
    exact ⟨by rw [this]; ring, by rw [this]; linarith⟩

/-- The expected marginal cost `ν θ + (1 - ν) θ̄`. -/
def meanCost (B : BasicModel) : ℝ := B.ν * B.θL + (1 - B.ν) * B.θH

theorem meanCost_pos : 0 < meanCost B :=
  add_pos (mul_pos B.ν_pos B.θL_pos) (mul_pos B.one_sub_ν_pos B.θH_pos)

/-- **(3.79), (3.80), (3.84)** (Laffont-Martimort, pp. 124-126): the expected rent under limited
liability on transfers is at least `max(0, -l - (ν θ + (1 - ν) θ̄) q̄)`. -/
theorem equation_3_84 {K : RentContract ℝ} (h : LiabilityTransfers B l K) :
    0 ≤ expectedRent B K ∧ -l - meanCost B * K.qi ≤ expectedRent B K := by
  obtain ⟨-, ⟨h1, -⟩, h2, -, h3⟩ := h
  refine ⟨h2, ?_⟩
  have := mul_le_mul_of_nonneg_left h1 B.ν_pos.le
  unfold BasicModel.Δθ at this
  unfold expectedRent meanCost; linarith

/-- `S(q) - θ q` strictly decreases above the efficient output. -/
theorem value_strictAnti {c b : ℝ} (hb : OutputMax (fun x => B.S x - c * x) b) {x y : ℝ}
    (hx : b ≤ x) (hxy : x < y) : B.S y - c * y < B.S x - c * x := by
  have hc := (B.surplus.concaveFn.sub_linear c).strictConcaveOn
  by_contra hcon
  rw [not_lt] at hcon
  have hb0 : 0 ≤ b := hb.1
  rcases hx.lt_or_eq with h | rfl
  · have h3 := conc_strict B.surplus.concaveFn hb (hb0.trans (hx.trans hxy.le)) (h.trans hxy).ne'
    have hyb : 0 < y - b := by linarith
    have v1 : 0 < (y - x) / (y - b) := div_pos (by linarith) hyb
    have v2 : 0 < (x - b) / (y - b) := div_pos (by linarith) hyb
    have hs := hc.2 hb0 (hb0.trans (hx.trans hxy.le)) (h.trans hxy).ne v1 v2
      (by field_simp; ring)
    have e : ((y - x) / (y - b)) • b + ((x - b) / (y - b)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e] at hs
    simp only [smul_eq_mul] at hs
    have w3 : (x - b) / (y - b) = 1 - (y - x) / (y - b) := by field_simp; ring
    rw [w3] at hs
    nlinarith [mul_pos v1 (sub_pos.2 h3)]
  · exact absurd (conc_strict B.surplus.concaveFn hb (hb0.trans hxy.le) hxy.ne') (not_lt.2 hcon)

/-- **Proposition 3.5, first item, with the corrected threshold** (Laffont-Martimort, p. 126):
`l ≥ -(ν θ + (1 - ν) θ̄) q̄*`. The first best is attained: a contract is optimal iff it is feasible
with first-best outputs and zero expected rent, and such a contract exists. -/
theorem proposition_3_5_first (h : -(meanCost B * B.qH) ≤ l) :
    (∀ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ LiabilityTransfers B l K ∧
      K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0) ∧
    IsBest (LiabilityTransfers B l) (liabilityPayoff B)
      ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hHL := (BasicModel.claim_2_firstBest_order (M := B)).1
  have hc : LiabilityTransfers B l
      ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ := by
    have a1 := mul_le_mul_of_nonneg_left hHL hD.le
    have a2 := mul_le_mul_of_nonneg_left hHL B.θL_pos.le
    unfold meanCost at h
    refine ⟨⟨B.qL_nonneg, B.qH_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · unfold expectedRent; simp only; linarith
    · simp only; unfold BasicModel.Δθ; linarith
    · simp only; unfold BasicModel.Δθ; linarith
  have hr : expectedRent B ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ = 0 := by
    unfold expectedRent; ring
  have bound : ∀ K, LiabilityTransfers B l K → liabilityPayoff B K ≤
      B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S B.qH - B.θH * B.qH) ∧
      (B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S B.qH - B.θH * B.qH) ≤
        liabilityPayoff B K → K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0) := by
    intro K hK
    have h1 := hK.2.2.1
    have h2 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
    have h3 := mul_le_mul_of_nonneg_left (B.qH_spec.2 K.qi hK.1.2) hn.le
    simp only at h2 h3
    rw [liabilityPayoff_eq]
    refine ⟨by linarith, fun he => ⟨?_, ?_, by linarith⟩⟩
    · by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec hK.1.1 hne) hν
      linarith
    · by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec hK.1.2 hne) hn
      linarith
  have key : ∀ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔
      LiabilityTransfers B l K ∧ K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0 := by
    intro K
    constructor
    · intro hK
      have := hK.2 _ hc
      rw [liabilityPayoff_eq, hr, sub_zero] at this
      exact ⟨hK.1, (bound K hK.1).2 this⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
      rw [liabilityPayoff_eq, h2, h3, h4, sub_zero]
  exact ⟨key, (key _).2 ⟨hc, rfl, rfl, hr⟩⟩

/-- **Proposition 3.5, second item, with (3.82)** (Laffont-Martimort, p. 126), for the corrected
range `-(ν θ + (1 - ν) θ̄) q* ≤ l ≤ -(ν θ + (1 - ν) θ̄) q̄*`. The optimal contract is unique:
`q = q*`, `l = -(ν θ + (1 - ν) θ̄) q̄L`, and (3.79), (3.80), (3.76) bind. The output `q̄L` lies
between `q̄*` and `q*`: it is distorted upwards. -/
theorem proposition_3_5_second (h1 : -(meanCost B * B.qL) ≤ l) (h2 : l ≤ -(meanCost B * B.qH))
    {K : RentContract ℝ} :
    (IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K.qe = B.qL ∧
      l = -(meanCost B * K.qi) ∧ K.Ui + B.θH * K.qi = -l ∧ K.Ue = K.Ui + B.Δθ * K.qi) ∧
    (l = -(meanCost B * K.qi) → B.qH ≤ K.qi ∧ K.qi ≤ B.qL ∧
      (l < -(meanCost B * B.qH) → B.qH < K.qi) ∧ (-(meanCost B * B.qL) < l → K.qi < B.qL)) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hm := meanCost_pos (B := B)
  set p := -l / meanCost B with hp
  have ep : meanCost B * p = -l := mul_div_cancel₀ _ hm.ne'
  have p1 : B.qH ≤ p := (le_div_iff₀' hm).2 (by linarith)
  have p2 : p ≤ B.qL := (div_le_iff₀' hm).2 (by linarith)
  have p0 : 0 ≤ p := B.qH_nonneg.trans p1
  have hmdef : meanCost B = B.ν * B.θL + (1 - B.ν) * B.θH := rfl
  let K₀ : RentContract ℝ := ⟨-l - B.θH * p + B.Δθ * p, B.qL, -l - B.θH * p, p⟩
  have hr : expectedRent B K₀ = 0 := by
    unfold expectedRent; simp only [K₀]; unfold BasicModel.Δθ
    rw [hmdef] at ep; linarith
  have hc : LiabilityTransfers B l K₀ := by
    have a1 := mul_le_mul_of_nonneg_left p2 hD.le
    have a2 := mul_le_mul_of_nonneg_left p2 B.θL_pos.le
    refine ⟨⟨B.qL_nonneg, p0⟩, ⟨le_rfl, ?_⟩, hr.ge, ?_, ?_⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; unfold BasicModel.Δθ; linarith
    · simp only [K₀]; linarith
  have bound : ∀ K, LiabilityTransfers B l K → liabilityPayoff B K ≤
      B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S p - B.θH * p) ∧
      (B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S p - B.θH * p) ≤ liabilityPayoff B K →
        K = K₀) := by
    intro K hK
    obtain ⟨r1, r2⟩ := equation_3_84 hK
    have q1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
    simp only at q1
    have low : K.qi ≠ p →
        (1 - B.ν) * (B.S K.qi - B.θH * K.qi) - expectedRent B K <
          (1 - B.ν) * (B.S p - B.θH * p) := by
      intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have a1 := mul_lt_mul_of_pos_left (B.surplus.strictMonoOn hK.1.2 p0 hlt) hn
        have a2 := mul_lt_mul_of_pos_left hlt (mul_pos hν B.θL_pos)
        rw [hmdef] at r2 ep
        linarith
      · have := mul_lt_mul_of_pos_left (value_strictAnti B.qH_spec p1 hgt) hn
        linarith
    rw [liabilityPayoff_eq]
    refine ⟨?_, fun he => ?_⟩
    · rcases eq_or_ne K.qi p with h | h
      · rw [h]; linarith
      · linarith [low h]
    · have c2 : K.qi = p := by
        by_contra h
        linarith [low h]
      have c1 : K.qe = B.qL := by
        by_contra hne
        have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec hK.1.1 hne) hν
        rw [c2] at he
        linarith
      rw [c1, c2] at he
      have c3 : expectedRent B K = 0 := by linarith
      obtain ⟨-, ⟨d1, -⟩, -, -, d2⟩ := hK
      rw [c2] at d1 d2
      have d3 := mul_le_mul_of_nonneg_left d1 hν.le
      unfold expectedRent at c3
      unfold expectedRent at hr
      simp only [K₀] at hr
      have d4 : K.Ui = -l - B.θH * p := by linarith
      have d5 : B.ν * K.Ue = B.ν * (-l - B.θH * p + B.Δθ * p) := by rw [d4] at c3; linarith
      have d6 := mul_left_cancel₀ hν.ne' d5
      obtain ⟨a, b, c, d⟩ := K
      simp only at c1 c2 d4 d6
      simp only [K₀, c1, c2, d4, d6]
  have hv : liabilityPayoff B K₀ =
      B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S p - B.θH * p) := by
    rw [liabilityPayoff_eq, hr, sub_zero]
  have hchar : IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K = K₀ := by
    constructor
    · intro hK
      have := hK.2 _ hc
      rw [hv] at this
      exact (bound K hK.1).2 this
    · rintro rfl
      exact ⟨hc, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩
  constructor
  · rw [hchar]
    constructor
    · rintro rfl
      exact ⟨rfl, by change l = -(meanCost B * p); rw [ep]; ring, by simp only [K₀]; ring, rfl⟩
    · rintro ⟨a1, a2, a3, a4⟩
      have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
      obtain ⟨a, b, c, d⟩ := K
      simp only at a1 a3 a4 a5
      subst a5
      simp only [K₀, RentContract.mk.injEq, and_true]
      exact ⟨by linarith, a1, by linarith⟩
  · intro h
    have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
    rw [a5]
    exact ⟨p1, p2, fun h => (lt_div_iff₀' hm).2 (by linarith),
      fun h => (div_lt_iff₀' hm).2 (by linarith)⟩

/-- **Proposition 3.5, third item, with (3.83)** (Laffont-Martimort, p. 126):
`l < -(ν θ + (1 - ν) θ̄) q*`. The optimal contract is unique: both types produce `qL` with
`l = -(ν θ + (1 - ν) θ̄) qL` and receive the transfer `-l`; (3.75), (3.76), (3.79), (3.80) bind, and
`qL` exceeds both first-best outputs. Because `S' > 0` there is no further regime with a positive
rent. -/
theorem proposition_3_5_third (h : l < -(meanCost B * B.qL)) {K : RentContract ℝ} :
    (IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K.qe = K.qi ∧
      l = -(meanCost B * K.qi) ∧ K.Ue + B.θL * K.qe = -l ∧ K.Ui + B.θH * K.qi = -l) ∧
    (l = -(meanCost B * K.qi) → B.qL < K.qi) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hm := meanCost_pos (B := B)
  set p := -l / meanCost B with hp
  have ep : meanCost B * p = -l := mul_div_cancel₀ _ hm.ne'
  have p2 : B.qL < p := (lt_div_iff₀' hm).2 (by linarith)
  have hHL := (BasicModel.claim_2_firstBest_order (M := B)).1
  have p0 : 0 ≤ p := B.qL_nonneg.trans p2.le
  have hmdef : meanCost B = B.ν * B.θL + (1 - B.ν) * B.θH := rfl
  let K₀ : RentContract ℝ := ⟨-l - B.θL * p, p, -l - B.θH * p, p⟩
  have hr : expectedRent B K₀ = 0 := by
    unfold expectedRent; simp only [K₀]
    rw [hmdef] at ep; linarith
  have hc : LiabilityTransfers B l K₀ := by
    refine ⟨⟨p0, p0⟩, ⟨?_, ?_⟩, hr.ge, ?_, ?_⟩
    · simp only [K₀]; unfold BasicModel.Δθ; linarith
    · simp only [K₀]; unfold BasicModel.Δθ; linarith
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith
  have hv : liabilityPayoff B K₀ = B.S p + l := by
    rw [liabilityPayoff_eq, hr, sub_zero]
    simp only [K₀]
    rw [hmdef] at ep; linarith
  have bound : ∀ K, LiabilityTransfers B l K → liabilityPayoff B K ≤ B.S p + l ∧
      (B.S p + l ≤ liabilityPayoff B K → K = K₀) := by
    intro K hK
    obtain ⟨r1, r2⟩ := equation_3_84 hK
    have hord := ic_order hK.2.1.1 hK.2.1.2
    have hpe : B.S p + l =
        B.ν * (B.S p - B.θL * p) + (1 - B.ν) * (B.S p - B.θH * p) := by
      rw [hmdef] at ep; linarith
    rw [liabilityPayoff_eq]
    rcases lt_or_ge K.qi p with hlt | hge
    · have hstrict : B.ν * (B.S K.qe - B.θL * K.qe) + (1 - B.ν) * (B.S K.qi - B.θH * K.qi) -
          expectedRent B K < B.S p + l := by
        rw [hmdef] at r2
        rcases le_total B.qL K.qi with h1 | h1
        · have a1 : B.S K.qe - B.θL * K.qe ≤ B.S K.qi - B.θL * K.qi := by
            rcases hord.lt_or_eq with h2 | h2
            · exact (value_strictAnti B.qL_spec h1 h2).le
            · rw [h2]
          have a2 := mul_le_mul_of_nonneg_left a1 hν.le
          have a3 := B.surplus.strictMonoOn hK.1.2 p0 hlt
          linarith
        · have a1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
          simp only at a1
          have a2 := mul_lt_mul_of_pos_left (B.surplus.strictMonoOn B.qL_nonneg p0 p2) hν
          have a3 := mul_lt_mul_of_pos_left (B.surplus.strictMonoOn hK.1.2 p0 hlt) hn
          have a4 := mul_le_mul_of_nonneg_left h1 (mul_pos hν B.θL_pos).le
          linarith
      exact ⟨hstrict.le, fun he => absurd he (not_le.2 hstrict)⟩
    · have b1 : p ≤ K.qe := hge.trans hord
      have a1 : K.qe ≠ p → B.S K.qe - B.θL * K.qe < B.S p - B.θL * p := fun hne =>
        value_strictAnti B.qL_spec p2.le (lt_of_le_of_ne b1 (Ne.symm hne))
      have a2 : K.qi ≠ p → B.S K.qi - B.θH * K.qi < B.S p - B.θH * p := fun hne =>
        value_strictAnti B.qH_spec (hHL.trans p2.le) (lt_of_le_of_ne hge (Ne.symm hne))
      have a3 : B.S K.qe - B.θL * K.qe ≤ B.S p - B.θL * p := by
        rcases eq_or_ne K.qe p with h | h
        · rw [h]
        · exact (a1 h).le
      have a4 : B.S K.qi - B.θH * K.qi ≤ B.S p - B.θH * p := by
        rcases eq_or_ne K.qi p with h | h
        · rw [h]
        · exact (a2 h).le
      have a5 := mul_le_mul_of_nonneg_left a3 hν.le
      have a6 := mul_le_mul_of_nonneg_left a4 hn.le
      rw [hpe]
      refine ⟨by linarith, fun he => ?_⟩
      have c1 : K.qe = p := by
        by_contra hne
        linarith [mul_lt_mul_of_pos_left (a1 hne) hν]
      have c2 : K.qi = p := by
        by_contra hne
        linarith [mul_lt_mul_of_pos_left (a2 hne) hn]
      rw [c1, c2] at he
      have c3 : expectedRent B K = 0 := by linarith
      obtain ⟨-, -, -, d1, d2⟩ := hK
      rw [c1] at d1
      rw [c2] at d2
      have d3 := mul_le_mul_of_nonneg_left d1 hν.le
      have d4 := mul_le_mul_of_nonneg_left d2 hn.le
      unfold expectedRent at c3
      rw [hmdef] at ep
      have d5 : B.ν * K.Ue = B.ν * (-l - B.θL * p) := by linarith
      have d6 : (1 - B.ν) * K.Ui = (1 - B.ν) * (-l - B.θH * p) := by linarith
      have d7 := mul_left_cancel₀ hν.ne' d5
      have d8 := mul_left_cancel₀ hn.ne' d6
      obtain ⟨a, b, c, d⟩ := K
      simp only at c1 c2 d7 d8
      simp only [K₀, c1, c2, d7, d8]
  have hchar : IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K = K₀ := by
    constructor
    · intro hK
      have := hK.2 _ hc
      rw [hv] at this
      exact (bound K hK.1).2 this
    · rintro rfl
      exact ⟨hc, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩
  constructor
  · rw [hchar]
    constructor
    · rintro rfl
      exact ⟨rfl, by change l = -(meanCost B * p); rw [ep]; ring, by simp only [K₀]; ring,
        by simp only [K₀]; ring⟩
    · rintro ⟨a1, a2, a3, a4⟩
      have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
      obtain ⟨a, b, c, d⟩ := K
      simp only at a1 a3 a4 a5
      subst a1; subst a5
      simp only [K₀, RentContract.mk.injEq, and_true, true_and]
      exact ⟨by linarith, by linarith⟩
  · intro h
    have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
    rw [a5]; exact p2

/-- With limited liability on transfers the agent never gets an ex ante rent: (3.80) binds at every
optimal contract, for every `l`; and an optimal contract exists. -/
theorem proposition_3_5_rent : (∃ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K) ∧
    ∀ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K → expectedRent B K = 0 := by
  have hm := meanCost_pos (B := B)
  have hmdef : meanCost B = B.ν * B.θL + (1 - B.ν) * B.θH := rfl
  have e1 : meanCost B * (-l / meanCost B) = -l := mul_div_cancel₀ _ hm.ne'
  rcases le_total (-(meanCost B * B.qH)) l with h | h
  · obtain ⟨h1, h2⟩ := proposition_3_5_first h
    exact ⟨⟨_, h2⟩, fun K hK => ((h1 K).1 hK).2.2.2⟩
  · rcases le_or_gt (-(meanCost B * B.qL)) l with h' | h'
    · refine ⟨⟨⟨-l - B.θH * (-l / meanCost B) + B.Δθ * (-l / meanCost B), B.qL,
        -l - B.θH * (-l / meanCost B), -l / meanCost B⟩, (proposition_3_5_second h' h).1.2
          ⟨rfl, by simp only; rw [e1]; ring, by simp only; ring, rfl⟩⟩, fun K hK => ?_⟩
      obtain ⟨-, a1, a2, a3⟩ := (proposition_3_5_second h' h).1.1 hK
      rw [hmdef] at a1
      unfold expectedRent
      rw [a3]; unfold BasicModel.Δθ
      linarith
    · refine ⟨⟨⟨-l - B.θL * (-l / meanCost B), -l / meanCost B, -l - B.θH * (-l / meanCost B),
        -l / meanCost B⟩, (proposition_3_5_third h').1.2
          ⟨rfl, by simp only; rw [e1]; ring, by simp only; ring, by simp only; ring⟩⟩,
        fun K hK => ?_⟩
      obtain ⟨a0, a1, a2, a3⟩ := (proposition_3_5_third h').1.1 hK
      rw [a0] at a2
      rw [hmdef] at a1
      have b1 : K.Ue = -l - B.θL * K.qi := by linarith
      have b2 : K.Ui = -l - B.θH * K.qi := by linarith
      unfold expectedRent
      rw [b1, b2]; linarith

/-- **Proposition 3.5 as printed is false** (Laffont-Martimort, p. 126). With `S(q) = 100 q/(1 +
q)`, costs 1 and 4 and `ν = 1/2` the first-best outputs are 9 and 4. For `l = -11` the printed
condition `l ≥ -(ν θ q* + (1 - ν) θ̄ q̄*) = -25/2` holds, but at every optimal contract the output
of the inefficient type is `22/5`, not 4. -/
theorem proposition_3_5_printed_false : ∃ B : BasicModel, B.qL = 9 ∧ B.qH = 4 ∧
    -(B.ν * B.θL * B.qL + (1 - B.ν) * B.θH * B.qH) ≤ -11 ∧
    (∃ K, IsBest (LiabilityTransfers B (-11)) (liabilityPayoff B) K) ∧
    ∀ K, IsBest (LiabilityTransfers B (-11)) (liabilityPayoff B) K → K.qi = 22 / 5 := by
  let B := BasicModel.satModel 1 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : B.qL = 9 := ((BasicModel.equation_2_4 (M := B) (by norm_num)).2
    (by norm_num [B, BasicModel.satModel])).symm
  have h2 : B.qH = 4 := ((BasicModel.equation_2_5 (M := B) (by norm_num)).2
    (by norm_num [B, BasicModel.satModel])).symm
  have hm : meanCost B = 5 / 2 := by norm_num [meanCost, B, BasicModel.satModel]
  refine ⟨B, h1, h2, ?_, proposition_3_5_rent.1, fun K hK => ?_⟩
  · rw [h1, h2]; norm_num [B, BasicModel.satModel]
  · have := ((proposition_3_5_second (B := B) (l := -11) (by rw [hm, h1]; norm_num)
      (by rw [hm, h2]; norm_num)).1.1 hK).2.1
    rw [hm] at this
    linarith

end Incentives.ParticipationConstraints
