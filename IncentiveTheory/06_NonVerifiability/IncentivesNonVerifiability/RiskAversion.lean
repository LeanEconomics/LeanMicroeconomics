/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.IncentiveContracts
import IncentivesNonVerifiability.SubgamePerfectImplementation

/-!
# Risk aversion

Laffont and Martimort, Section 6.6 (pp. 251-252) with Figure 6.10.

* `box_split_iff`: the exact condition under which first-best outputs with given utilities `UL`,
  `UH` of the agent in the two states can be implemented by a box with (6.11)-(6.16): `UH - UL <
  WH`.
* `claim_6_riskAverse_agent`: with a risk-averse agent, Nash and subgame perfect implementation give
  the first best with full insurance, and every incentive contract is worse.
* `claim_6_riskAverse_principal_no_contract`: with a risk-averse principal, waiting and making an
  offer ex post is worse than the best contract.
* `equation_6_27_28`: the first best with a risk-averse principal; `claim_6_insurance_optimal`: it
  is optimal among all allocation rules; `claim_6_riskAverse_principal_incentive`: the incentive
  contract attains it (bridge to Section 2.12.2).
* `equations_6_29_to_6_34`: the sets `E` and `F` of Figure 6.10 are nonempty, and the box implements
  the first best uniquely.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

variable {M : BasicModel}

/-- The rule with first-best outputs that gives the agent utility `UL` in state `θL` and `UH` in
state `θH`. -/
noncomputable def splitRule (M : BasicModel) (UL UH : ℝ) : Bool → ℝ × ℝ :=
  twoStateRule (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH)

/-- For large outputs the surplus `S(q) - θH q` is below any given number. -/
theorem surplus_unbounded_below (M : BasicModel) (K : ℝ) :
    ∃ q, M.qH < q ∧ M.S q - M.θH * q < K := by
  have h0 : 0 < M.qH + 1 := by linarith [M.qH_nonneg]
  have h1 : M.S' (M.qH + 1) < M.θH := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · exact absurd ((BasicModel.equation_2_5 h0).2 e.symm) (by linarith)
    · have a1 := (M.surplus.net M.θH).le_tangent h0 M.qH_nonneg
      have a2 := M.qH_spec.2 _ h0.le
      simp only at a1 a2
      linarith
  set d := M.θH - M.S' (M.qH + 1) with hd
  have hd0 : 0 < d := sub_pos.2 h1
  set B := M.S (M.qH + 1) - M.θH * (M.qH + 1) - K with hB
  have hz : 0 < |B| / d + 1 := by positivity
  refine ⟨M.qH + 1 + (|B| / d + 1), by linarith, ?_⟩
  have a1 := (M.surplus.net M.θH).le_tangent h0 (x := M.qH + 1 + (|B| / d + 1)) (by linarith)
  have a2 : d * (|B| / d + 1) = |B| + d := by field_simp
  have a3 := le_abs_self B
  linarith

/-- **When is a division of the surplus implementable?** With `qL > 0`, punishments with
(6.11)-(6.16) and nonnegative outputs exist for the first-best outputs and the agent's utilities
`UL`, `UH` iff `UH - UL` is less than the first-best surplus in state `θH`. -/
theorem box_split_iff (hL : 0 < M.qL) {UL UH : ℝ} :
    (∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ BoxConditions (basicEnv M)
      (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH) h1 h2) ↔
        UH - UL < M.S M.qH - M.θH * M.qH := by
  refine (box_exists_iff (S := fun q _ => M.S q) (C := fun q b => costOf M b * q)
    (Q := Set.Ici 0)).trans ⟨?_, fun h => ⟨⟨0, Set.mem_Ici.2 le_rfl, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨⟨q, h0, h1, h2⟩, -⟩
    have h0 : 0 ≤ q := h0
    simp only [costOf] at h1 h2
    have h3 : q < M.qL := by
      by_contra hc
      nlinarith [M.θ_lt, not_lt.1 hc]
    have h4 : 0 ≤ M.S q - M.θL * q := by
      rcases h0.eq_or_lt with h | h
      · rw [← h, M.surplus.zero]; simp
      · have a1 := M.surplus.sub_deriv_mul_pos h
        have a2 := M.surplus.anti h (h.trans h3) h3
        rw [(BasicModel.equation_2_4 (h.trans h3)).1 rfl] at a2
        nlinarith
    linarith
  · have := mul_lt_mul_of_pos_right M.θ_lt hL
    simp only [costOf]; linarith
  · simp only [costOf, M.surplus.zero]; linarith
  · obtain ⟨q, h1, h2⟩ := surplus_unbounded_below M (M.S M.qL - M.θL * M.qL - UL + UH)
    refine ⟨q, Set.mem_Ici.2 (M.qH_nonneg.trans h1.le), ?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h1 (sub_pos.2 M.θ_lt)
      simp only [costOf]; linarith
    · simp only [costOf]; linarith

/-- **p. 251** (Laffont-Martimort), for risk aversion of either or both parties. If trade is
valuable in state `θH` and the agent's utility gain is not larger there than in state `θL`, a box
implements the rule uniquely for all strictly increasing utility functions, also in mixed
strategies. -/
theorem claim_6_any_split (hH : 0 < M.qH) {UL UH : ℝ} (h : UH ≤ UL) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
      UniquelyImplements ((basicEnv M).transform v u)
        (boxMech (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH) h1 h2) (splitRule M UL UH) ∧
      ∀ θ (σa σp : Bool → ℝ), IsMixedNash ((basicEnv M).transform v u)
        (boxMech (M.qL, M.θL * M.qL + UL) (M.qH, M.θH * M.qH + UH) h1 h2) θ σa σp ↔
          σa = Pi.single θ 1 ∧ σp = Pi.single θ 1 := by
  obtain ⟨h1, h2, a1, a2, hB⟩ := (box_split_iff (hH.trans (BasicModel.qH_lt_qL hH))
    (UL := UL) (UH := UH)).2 (by linarith [bestSurplus_high_pos hH])
  exact ⟨h1, h2, a1, a2, fun v u hv hu =>
    ⟨(hB.transform hv hu).unique.2, fun θ _ _ => (hB.transform hv hu).unique_mixed θ⟩⟩

/-! ### A risk-averse agent -/

/-- The first best with a risk-averse agent: any rule `a` with nonnegative outputs that the agent
accepts ex ante, incentive compatible or not, gives the principal at most the first-best expected
surplus. -/
theorem claim_6_riskAverse_agent_bound {u u' : ℝ → ℝ} (hu : UtilityFn u u') {a : Bool → ℝ × ℝ}
    (hq : ∀ b, 0 ≤ (a b).1)
    (hp : 0 ≤ M.ν * u ((basicEnv M).U true (a true)) +
      (1 - M.ν) * u ((basicEnv M).U false (a false))) :
    M.ν * (basicEnv M).V true (a true) + (1 - M.ν) * (basicEnv M).V false (a false) ≤
      M.firstBestValue := by
  have h1 := hp.trans (hu.jensen M.ν_pos M.ν_lt _ _).1
  rw [← hu.zero] at h1
  have h2 := hu.strictMono.le_iff_le.1 h1
  have h3 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ (hq true)) M.ν_pos.le
  have h4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ (hq false)) M.one_sub_ν_pos.le
  simp only [basicEnv, quasi, costOf] at h2 h3 h4 ⊢
  unfold BasicModel.firstBestValue
  linarith

/-- **Section 6.6.1** (Laffont-Martimort, p. 251). A risk-averse agent, with valuable trade in both
states. The first-best rule gives him utility 0 in both states, that is full insurance, and the
principal the first-best expected surplus. A box implements it uniquely in Nash equilibrium and a
three-stage mechanism uniquely in subgame perfect equilibrium. Every incentive compatible contract
that he accepts ex ante gives the principal strictly less. -/
theorem claim_6_riskAverse_agent (hH : 0 < M.qH) {u u' : ℝ → ℝ} (hu : UtilityFn u u') :
    (∀ θ, ((basicEnv M).transform id u).U θ (firstBestRule M θ) = 0) ∧
    M.ν * (basicEnv M).V true (firstBestRule M true) +
      (1 - M.ν) * (basicEnv M).V false (firstBestRule M false) = M.firstBestValue ∧
    (∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ UniquelyImplements ((basicEnv M).transform id u)
      (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2) (firstBestRule M)) ∧
    (∃ x y : Bool → ℝ × ℝ, SPEUniquelyImplements ((basicEnv M).transform id u)
      (challengeGame (fun _ => false) (firstBestRule M) x y) (firstBestRule M)) ∧
    ∀ m : Menu ℝ, M.ExAnteFeasible (BasicModel.exAnteU M.ν u) m →
      M.payoff m < M.firstBestValue := by
  refine ⟨fun θ => ?_, ?_, ?_, ?_, fun m hm => claim_6_riskAverse_inefficient hu hH hm⟩
  · cases θ <;>
      simp only [Env.transform, basicEnv, quasi, firstBestRule, twoStateRule, costOf, sub_self,
        hu.zero]
  · simp only [basicEnv, quasi, firstBestRule, twoStateRule, BasicModel.firstBestValue]
  · obtain ⟨h1, h2, ⟨a1, -⟩, ⟨a2, -⟩, hB, -⟩ := proposition_6_2 hH
    exact ⟨h1, h2, a1.le, a2.le, (hB.transform strictMono_id hu.strictMono).unique.2⟩
  · obtain ⟨x, y, -, h⟩ := claim_6_spe_basic hH
    exact ⟨x, y, h id u strictMono_id hu.strictMono⟩

/-! ### A risk-averse principal -/

/-- **Section 6.6.2** (Laffont-Martimort, p. 251). Without a contract the principal obtains by ex
post offers the whole surplus, `WL` or `WH`. If he is risk-averse this is strictly worse than
receiving the first-best expected surplus for sure, as soon as `θL` is a state with valuable trade.
-/
theorem claim_6_riskAverse_principal_no_contract (hH : 0 < M.qH) {v v' : ℝ → ℝ}
    (hv : UtilityFn v v') :
    M.ν * v (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * v (M.S M.qH - M.θH * M.qH) <
      v M.firstBestValue :=
  (hv.jensen M.ν_pos M.ν_lt _ _).2 (bestSurplus_lt hH).ne'

/-- **(6.27), (6.28)** (Laffont-Martimort, p. 251). The transfers `tL`, `tH` at which the principal
gets the same payoff in both states and the agent's ex ante constraint binds are unique; the agent's
utilities are `(1 - ν)(WL - WH) > 0` and `-ν(WL - WH) < 0`, and the principal gets the expected
surplus. -/
theorem equation_6_27_28 (hH : 0 < M.qH) {tL tH : ℝ} :
    let D := M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)
    ((M.S M.qL - tL = M.S M.qH - tH ∧
      M.ν * (tL - M.θL * M.qL) + (1 - M.ν) * (tH - M.θH * M.qH) = 0) ↔
        tL - M.θL * M.qL = (1 - M.ν) * D ∧ tH - M.θH * M.qH = -M.ν * D) ∧
      0 < (1 - M.ν) * D ∧ -M.ν * D < 0 ∧
      M.S M.qL - (M.θL * M.qL + (1 - M.ν) * D) = M.firstBestValue ∧
      M.S M.qH - (M.θH * M.qH + -M.ν * D) = M.firstBestValue := by
  intro D
  have hD : 0 < D := sub_pos.2 (bestSurplus_lt hH)
  refine ⟨?_, mul_pos M.one_sub_ν_pos hD, by nlinarith [mul_pos M.ν_pos hD], ?_, ?_⟩
  · rw [← BasicModel.equation_2_71_72 (M := M) (Ue := tL - M.θL * M.qL) (Ui := tH - M.θH * M.qH)]
    refine and_congr_left fun _ => ?_
    constructor <;> intro h <;> linarith
  · simp only [D, BasicModel.firstBestValue]; ring
  · simp only [D, BasicModel.firstBestValue]; ring

/-- The first-best rule with a risk-averse principal: the utilities of (6.27), (6.28). -/
noncomputable def insuranceRule (M : BasicModel) : Bool → ℝ × ℝ :=
  splitRule M ((1 - M.ν) * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)))
    (-M.ν * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)))

/-- **p. 251** (Laffont-Martimort). The rule given by (6.27), (6.28) is optimal for the risk-averse
principal among all rules with nonnegative outputs that a risk-neutral agent accepts ex ante,
incentive compatible or not: it gives the sure payoff `firstBestValue`, and no other rule gives
more. -/
theorem claim_6_insurance_optimal {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    (∀ θ, (basicEnv M).V θ (insuranceRule M θ) = M.firstBestValue) ∧
    M.ν * (basicEnv M).U true (insuranceRule M true) +
      (1 - M.ν) * (basicEnv M).U false (insuranceRule M false) = 0 ∧
    ∀ a : Bool → ℝ × ℝ, (∀ b, 0 ≤ (a b).1) →
      0 ≤ M.ν * (basicEnv M).U true (a true) + (1 - M.ν) * (basicEnv M).U false (a false) →
      M.ν * v ((basicEnv M).V true (a true)) + (1 - M.ν) * v ((basicEnv M).V false (a false)) ≤
        v M.firstBestValue := by
  refine ⟨fun θ => ?_, ?_, fun a hq hp => (hv.jensen M.ν_pos M.ν_lt _ _).1.trans
    (hv.strictMono.monotone ?_)⟩
  · cases θ <;>
      simp only [basicEnv, quasi, insuranceRule, splitRule, twoStateRule,
        BasicModel.firstBestValue] <;> ring
  · simp only [basicEnv, quasi, insuranceRule, splitRule, twoStateRule, costOf]; ring
  · have h3 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ (hq true)) M.ν_pos.le
    have h4 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ (hq false)) M.one_sub_ν_pos.le
    simp only [basicEnv, quasi, costOf] at hp h3 h4 ⊢
    unfold BasicModel.firstBestValue
    linarith

/-- **p. 251** (Laffont-Martimort), from Section 2.12.2: with a risk-averse principal and a
risk-neutral agent the incentive contract that makes the agent residual claimant is the only optimal
one; its allocations are those of (6.27), (6.28). -/
theorem claim_6_riskAverse_principal_incentive {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    IsBest (M.ExAnteFeasible (exAnte M.ν 0))
        (fun m => M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti))
        ⟨M.S M.qL - M.firstBestValue, M.qL, M.S M.qH - M.firstBestValue, M.qH⟩ ∧
      insuranceRule M true = (M.qL, M.S M.qL - M.firstBestValue) ∧
      insuranceRule M false = (M.qH, M.S M.qH - M.firstBestValue) := by
  refine ⟨(BasicModel.proposition_2_5 hv).2 rfl, ?_, ?_⟩
  · simp only [insuranceRule, splitRule, twoStateRule, BasicModel.firstBestValue]
    congr 1; ring
  · simp only [insuranceRule, splitRule, twoStateRule, BasicModel.firstBestValue]
    congr 1; ring

/-- **(6.29)-(6.34) and Figure 6.10** (Laffont-Martimort, p. 252). For transfers `tL`, `tH` solving
(6.27), (6.28), the set `E` of allocations with (6.29)-(6.31) and the set `F` of those with
(6.32)-(6.34) contain points with nonnegative output. Each pair of such points gives a box that
implements the first-best rule uniquely in Nash equilibrium, for every strictly increasing `v` and
`u`. -/
theorem equations_6_29_to_6_34 (hH : 0 < M.qH) {tL tH : ℝ} (h27 : M.S M.qL - tL = M.S M.qH - tH)
    (h28 : M.ν * (tL - M.θL * M.qL) + (1 - M.ν) * (tH - M.θH * M.qH) = 0) :
    let E : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.2 - M.θL * x.1 < tL - M.θL * M.qL ∧
      tL - M.θH * M.qL < x.2 - M.θH * x.1 ∧ M.S x.1 - x.2 < M.S M.qH - tH}
    let F : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.2 - M.θH * x.1 < tH - M.θH * M.qH ∧
      tH - M.θL * M.qH < x.2 - M.θL * x.1 ∧ M.S x.1 - x.2 < M.S M.qL - tL}
    E.Nonempty ∧ F.Nonempty ∧ ∀ x1 ∈ E, ∀ x2 ∈ F, ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
      UniquelyImplements ((basicEnv M).transform v u) (boxMech (M.qL, tL) (M.qH, tH) x1 x2)
        (twoStateRule (M.qL, tL) (M.qH, tH)) := by
  intro E F
  obtain ⟨h1, h2, h3, -, -⟩ := equation_6_27_28 (M := M) hH (tL := tL) (tH := tH)
  obtain ⟨e1, e2⟩ := h1.1 ⟨h27, h28⟩
  obtain ⟨x1, x2, a1, a2, hB⟩ := (box_split_iff (hH.trans (BasicModel.qH_lt_qL hH))
    (UL := tL - M.θL * M.qL) (UH := tH - M.θH * M.qH)).2
      (by linarith [bestSurplus_high_pos hH])
  rw [add_sub_cancel, add_sub_cancel] at hB
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  simp only [basicEnv, quasi, costOf] at b1 b2 b3 b4 b5 b6
  refine ⟨⟨x1, a1, b2, b6, b3⟩, ⟨x2, a2, b4, b5, b1⟩, fun y1 hy1 y2 hy2 v u hv hu => ?_⟩
  obtain ⟨-, c1, c2, c3⟩ := hy1
  obtain ⟨-, d1, d2, d3⟩ := hy2
  have hB : BoxConditions (basicEnv M) (M.qL, tL) (M.qH, tH) y1 y2 := ⟨d3, c1, c3, d1, d2, c2⟩
  exact (hB.transform hv hu).unique.2

/-- An instance of the utility functions of this module (constant absolute risk aversion). -/
theorem claim_6_utility_instance :
    UtilityFn (fun x => (1 - Real.exp (-1 * x)) / 1) fun x => Real.exp (-1 * x) :=
  caraUtility one_pos

end Incentives.NonVerifiability
