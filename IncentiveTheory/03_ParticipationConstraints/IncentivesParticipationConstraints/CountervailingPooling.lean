/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.ThreeTypes

/-!
# Countervailing incentives with three types

Laffont and Martimort, p. 113: with more than two types and type-dependent reservation utilities, an
intermediate type may attract both the more efficient and the less efficient type; the two
distortions conflict with the monotonicity of outputs, and intermediate types are pooled. The book
gives no formal statement. Here it is proved in the three-type model of Section 3.2, when the
reservation utilities are `0`, `0` and `-R` with `R` large: the least efficient type has a worse
outside option, so the intermediate type's participation constraint is the one that matters.

* `claim_3_countervailing_three_iff`: for `νL ≥ νH` a menu is optimal among all feasible menus iff
  it is `attractMenu`: the participation constraint of the intermediate type binds, and he attracts
  both other types.
* `claim_3_countervailing_pooling`: if `νL - νH > νM`, the intermediate and the least efficient type
  are pooled, although this can never happen under the monotone hazard rate property when the
  reservation utilities are equal; `claim_3_countervailing_pooling_instance`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

namespace ThreeTypeModel

variable (M : ThreeTypeModel)

/-- Feasible menus when the least efficient type has the reservation utility `-R`. -/
def LowFeasible (R : ℝ) (m : TriMenu) : Prop :=
  (0 ≤ m.qL ∧ 0 ≤ m.qM ∧ 0 ≤ m.qH) ∧ M.IC m ∧ 0 ≤ M.UL m ∧ 0 ≤ M.UM m ∧ -R ≤ M.UH m

/-- The virtual cost of the intermediate type when he attracts both other types: a higher output
raises the rent of the efficient type and lowers that of the least efficient type. -/
noncomputable def cAttract : ℝ := M.θM + (M.νL - M.νH) / M.νM * M.Δθ

/-- The outputs of the intermediate and the least efficient type. -/
noncomputable def attractOutputs : ℝ × ℝ := orderedMax M.S M.νM M.νH M.cAttract M.θH

/-- The optimal menu: the rents are `Δθ qM`, `0` and `-Δθ qM`. -/
noncomputable def attractMenu : TriMenu :=
  ⟨M.θL * output M.S M.θL + M.Δθ * M.attractOutputs.1, output M.S M.θL,
    M.θM * M.attractOutputs.1, M.attractOutputs.1,
    M.θH * M.attractOutputs.2 - M.Δθ * M.attractOutputs.1, M.attractOutputs.2⟩

variable {M}

theorem attract_cost (h : M.νH ≤ M.νL) : M.θL ≤ M.cAttract ∧ M.θL ≤ M.θH := by
  have hd := M.Δθ_pos
  have := mul_nonneg (div_nonneg (sub_nonneg.2 h) M.νM_pos.le) hd.le
  unfold cAttract θM θH
  constructor <;> linarith

theorem attract_order (h : M.νH ≤ M.νL) : 0 ≤ M.attractOutputs.2 ∧
    M.attractOutputs.2 ≤ M.attractOutputs.1 ∧ M.attractOutputs.1 ≤ output M.S M.θL := by
  obtain ⟨h1, h2⟩ := attract_cost h
  have ho := (ordered_max M.conc M.νM_pos M.νH_pos (attain_of_le h1) (attain_of_le h2)).1
  refine ⟨ho.1, ho.2, ?_⟩
  have hx := conc_spec M.conc M.attain
  unfold attractOutputs
  rcases le_or_gt M.cAttract M.θH with hc | hc
  · rw [orderedMax_sep hc]
    exact conc_anti M.conc h1 hx (conc_spec M.conc (attain_of_le h1))
  · rw [orderedMax_pool hc]
    have hl := h2.trans (poolCost_between M.νM_pos M.νH_pos hc).1.le
    exact conc_anti M.conc hl hx (conc_spec M.conc (attain_of_le hl))

/-- **An intermediate type who attracts both neighbours** (Laffont-Martimort, p. 113). Let the
reservation utilities be `0`, `0` and `-R` with `R ≥ Δθ q*`, and `νL ≥ νH`. A menu is optimal among
all incentive-feasible menus iff it is `attractMenu`; there the participation constraint of the
intermediate type and the incentive constraints of both other types towards him bind. -/
theorem claim_3_countervailing_three_iff (h : M.νH ≤ M.νL) {R : ℝ}
    (hR : M.Δθ * output M.S M.θL ≤ R) {m : TriMenu} :
    IsBest (M.LowFeasible R) M.payoff m ↔ m = M.attractMenu := by
  have hd := M.Δθ_pos.le
  obtain ⟨c1, c2⟩ := attract_cost h
  obtain ⟨o0, o1, o2⟩ := attract_order h
  have r1 : M.UL M.attractMenu = M.Δθ * M.attractOutputs.1 := by unfold UL attractMenu; ring
  have r2 : M.UM M.attractMenu = 0 := by unfold UM attractMenu; ring
  have r3 : M.UH M.attractMenu = -(M.Δθ * M.attractOutputs.1) := by unfold UH attractMenu; ring
  have hf : M.LowFeasible R M.attractMenu := by
    have a0 := mul_nonneg hd o0
    have a1 := mul_le_mul_of_nonneg_left o1 hd
    have a2 := mul_le_mul_of_nonneg_left o2 hd
    refine ⟨⟨o0.trans (o1.trans o2), o0.trans o1, o0⟩, claim_3_local_global.2 ?_, ?_, ?_, ?_⟩
    · rw [r1, r2, r3]
      simp only [attractMenu]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [r1]; linarith
    · rw [r2]
    · rw [r3]; linarith
  have hL := conc_strictMax M.conc M.attain
  have hO := (ordered_max M.conc M.νM_pos M.νH_pos (attain_of_le c1) (attain_of_le c2)).2
  -- the payoff in terms of the slacks of the three constraints
  have key : ∀ m', M.payoff m' = M.νL * (M.S m'.qL - M.θL * m'.qL) +
      (M.νM * (M.S m'.qM - M.cAttract * m'.qM) + M.νH * (M.S m'.qH - M.θH * m'.qH)) -
      (M.νL * (M.UL m' - (M.UM m' + M.Δθ * m'.qM)) +
        M.νH * (M.UH m' - (M.UM m' - M.Δθ * m'.qM)) + M.UM m') := fun m' => by
    have h1 := M.νM_pos.ne'
    rw [payoff_eq]
    unfold cAttract; field_simp
    linear_combination (-(M.UM m')) * M.sum_eq
  have hb : ∀ m', M.LowFeasible R m' → M.payoff m' ≤ M.payoff M.attractMenu ∧
      (M.payoff M.attractMenu ≤ M.payoff m' → m' = M.attractMenu) := by
    intro m' hm'
    obtain ⟨⟨n1, n2, n3⟩, hic, -, u2, -⟩ := hm'
    obtain ⟨⟨i1, -⟩, -, i5, -⟩ := equation_3_1_6.1 hic
    have s1 := mul_nonneg M.νL_pos.le (sub_nonneg.2 i1)
    have s2 := mul_nonneg M.νH_pos.le (sub_nonneg.2 i5)
    have e1 := mul_le_mul_of_nonneg_left (hL.le n1) M.νL_pos.le
    have e2 := hO m'.qM m'.qH n3 (equation_3_11 hic).2
    have hv := key M.attractMenu
    rw [r1, r2, r3] at hv
    simp only [attractMenu] at hv
    change M.payoff M.attractMenu = _ at hv
    have e3 := e2.1
    have e4 := e2.2
    change _ ≤ M.νM * (M.S M.attractOutputs.1 - M.cAttract * M.attractOutputs.1) +
      M.νH * (M.S M.attractOutputs.2 - M.θH * M.attractOutputs.2) at e3
    change M.νM * (M.S M.attractOutputs.1 - M.cAttract * M.attractOutputs.1) +
      M.νH * (M.S M.attractOutputs.2 - M.θH * M.attractOutputs.2) ≤ _ → m'.qM =
        M.attractOutputs.1 ∧ m'.qH = M.attractOutputs.2 at e4
    have hk := key m'
    refine ⟨by linarith, fun he => ?_⟩
    have q1 := hL.eq n1 (le_of_mul_le_mul_left (by linarith) M.νL_pos)
    obtain ⟨q2, q3⟩ := e4 (by linarith)
    have t1 := (mul_eq_zero.1 (by linarith : M.νL * (M.UL m' - (M.UM m' + M.Δθ * m'.qM)) =
      0)).resolve_left M.νL_pos.ne'
    have t2 := (mul_eq_zero.1 (by linarith : M.νH * (M.UH m' - (M.UM m' - M.Δθ * m'.qM)) =
      0)).resolve_left M.νH_pos.ne'
    have t3 : M.UM m' = 0 := by linarith
    obtain ⟨tL, qL, tM, qM, tH, qH⟩ := m'
    simp only [UL, UM, UH] at q1 q2 q3 t1 t2 t3
    subst q1
    unfold attractMenu
    rw [← q2, ← q3]
    simp only [TriMenu.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  constructor
  · intro hm; exact (hb m hm.1).2 (hm.2 _ hf)
  · rintro rfl; exact ⟨hf, fun m' hm' => (hb m' hm').1⟩

/-- **Pooling caused by countervailing incentives** (Laffont-Martimort, p. 113). In the same model
let `νL - νH > νM`. At the optimum the intermediate type's output, distorted downwards because he
attracts the efficient type, would fall below that of the least efficient type; so the two types are
pooled, at the output for the average of their virtual costs. If `νH < νL` but `νL - νH < νM` they
are separated whenever the intermediate output is positive. -/
theorem claim_3_countervailing_pooling (h : M.νH ≤ M.νL) {R : ℝ}
    (hR : M.Δθ * output M.S M.θL ≤ R) {m : TriMenu} (hm : IsBest (M.LowFeasible R) M.payoff m) :
    (M.νM < M.νL - M.νH → m.qM = m.qH ∧
      m.qM = output M.S (poolCost M.νM M.νH M.cAttract M.θH)) ∧
    (M.νL - M.νH < M.νM → m.qM = output M.S M.cAttract ∧ m.qH = output M.S M.θH ∧
      (0 < m.qM → m.qH < m.qM)) := by
  have hd := M.Δθ_pos
  have hM := M.νM_pos
  obtain ⟨c1, c2⟩ := attract_cost h
  rw [(claim_3_countervailing_three_iff h hR).1 hm]
  simp only [attractMenu, attractOutputs]
  constructor
  · intro hlt
    have hc : M.θH < M.cAttract := by
      have := mul_lt_mul_of_pos_right ((one_lt_div hM).2 hlt) hd
      unfold cAttract θH θM; linarith
    rw [orderedMax_pool hc]
    exact ⟨rfl, rfl⟩
  · intro hlt
    have hc : M.cAttract < M.θH := by
      have := mul_lt_mul_of_pos_right ((div_lt_one hM).2 hlt) hd
      unfold cAttract θH θM; linarith
    rw [orderedMax_sep hc.le]
    exact ⟨rfl, rfl, fun h0 => conc_strictAnti M.conc hc (conc_spec M.conc (attain_of_le c1))
      (conc_spec M.conc (attain_of_le c2)) h0⟩

/-- Instance: `S(q) = 2√q`, costs 1, 2, 3 and probabilities `6/10, 3/10, 1/10`. The monotone hazard
rate property holds, so with equal reservation utilities all outputs differ; but with
the reservation utilities `0, 0, -1` the two less efficient types are pooled, at an output `q > 0`
with `S'(q) = 7/2`. -/
theorem claim_3_countervailing_pooling_instance : ∃ M : ThreeTypeModel, M.MonotoneHazard ∧
    (∀ m, M.Optimal m → m.qH < m.qM ∧ m.qM < m.qL) ∧
    ∀ m, IsBest (M.LowFeasible 1) M.payoff m → m.qM = m.qH ∧ m.qM = 4 / 49 := by
  have h1 : (0 : ℝ) < 6 / 10 := by norm_num
  have h2 : (0 : ℝ) < 3 / 10 := by norm_num
  have h3 : (0 : ℝ) < 1 / 10 := by norm_num
  set M := sqrtThree (6 / 10) (3 / 10) (1 / 10) h1 h2 h3 (by norm_num) with hMdef
  have hz : M.MonotoneHazard := by norm_num [MonotoneHazard, hMdef, sqrtThree]
  have hout : ∀ c : ℝ, 0 < c → output M.S (1 / c) = c ^ 2 := fun c hc =>
    conc_eq_of_foc M.conc (by positivity) (by
      change 1 / √(c ^ 2) = 1 / c
      rw [Real.sqrt_sq hc.le])
  refine ⟨M, hz, fun m hm => ?_, fun m hm => ?_⟩
  · have hp := (claim_3_inada_positive sqrtSurplus.2.1 hm).2.1
    obtain ⟨-, -, h, -⟩ := proposition_3_1_separating (definition_3_1.2 hz).1 hm
    exact ⟨(h hp).2.1, (h hp).1⟩
  · have hR : M.Δθ * output M.S M.θL ≤ 1 := by
      have := hout 1 one_pos
      rw [show (1 : ℝ) / 1 = M.θL by norm_num [hMdef, sqrtThree]] at this
      rw [this]; norm_num [hMdef, sqrtThree]
    obtain ⟨e1, e2⟩ := (claim_3_countervailing_pooling (M := M)
      (by norm_num [hMdef, sqrtThree]) hR hm).1 (by norm_num [hMdef, sqrtThree])
    refine ⟨e1, ?_⟩
    rw [e2, show poolCost M.νM M.νH M.cAttract M.θH = 1 / (2 / 7) by
      norm_num [hMdef, sqrtThree, poolCost, cAttract, θM, θH], hout _ (by norm_num)]
    norm_num

end ThreeTypeModel

end Incentives.ParticipationConstraints
