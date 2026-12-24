/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.RenegotiationProof

/-!
# Separating, pooling and semi-separating contracts in the renegotiation game (Section 9.4)

Laffont and Martimort, pp. 338-342. The game is that of `RenegotiationProof`.

* `LongContract.separating_iff_equilibrium`, `LongContract.pooling_iff_equilibrium`: the two classes
  of the book are exactly the contracts that have an equilibrium without renegotiation, with
  truthful reports and with one option in period 1.
* `PartialContract.feasible_equilibrium`: semi-separating contracts have such an equilibrium, with a
  random choice of the efficient type and beliefs by Bayes' rule.
* `LongContract.claim_9_commitment_not_proof`, `LongContract.claim_9_commitment_not_truthful`: the
  full-commitment contract is renegotiated, and then truthful reports are not an equilibrium.
* `LongContract.claim_9_commitment_renegotiated`: an equilibrium of it with renegotiation, and the
  renegotiation-proof contract that replaces it; `commitment_renegotiated_example`: numbers.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-- A single pair, promised to both types. -/
def flatMenu (x : ℝ × ℝ) : Menu ℝ := ⟨x.1, x.2, x.1, x.2⟩

variable {M : BasicModel}

/-- If the efficient type has positive probability, he does not produce less than the first best
after renegotiation. -/
theorem beliefProof_low {b : ℝ} {m : Menu ℝ} (hb : 0 < b) (h : LongContract.BeliefProof M b m) :
    M.qL ≤ m.qe := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := stage_feasible_iff.1 h.1
  simp only [typeRent] at h3 h4
  by_contra hc
  have hlt := not_le.1 hc
  have h5 := mul_lt_mul_of_pos_left hlt M.Δθ_pos
  have h6 := (M.surplus.net M.θL).max_strict M.qL_spec h1 hlt.ne
  have h7 := h.2 ⟨m.te + M.θL * (M.qL - m.qe), M.qL, m.ti, m.qi⟩ (stage_feasible_iff.2
    ⟨⟨M.qL_nonneg, h2⟩, ⟨by simp only [typeRent]; linarith, by
      simp only [typeRent, BasicModel.Δθ] at h5 ⊢; linarith⟩, by simp only [typeRent]; linarith,
      le_rfl⟩)
  rw [stage_payoff, stage_payoff] at h7
  have h8 := mul_lt_mul_of_pos_left h6 hb
  linarith

/-- If the principal is sure that the type is inefficient, this type's output is the first best. -/
theorem beliefProof_zero {m : Menu ℝ} (h : LongContract.BeliefProof M 0 m) : m.qi = M.qH := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := stage_feasible_iff.1 h.1
  simp only [typeRent] at h3 h4
  by_contra hc
  have h6 := (M.surplus.net M.θH).max_strict M.qH_spec h2 hc
  have hH := M.qH_nonneg
  rcases le_total (m.te - M.θL * m.qe) (m.ti + M.θH * (M.qH - m.qi) - M.θL * M.qH) with h5 | h5
  · have h7 := h.2 ⟨m.ti + M.θH * (M.qH - m.qi), M.qH, m.ti + M.θH * (M.qH - m.qi), M.qH⟩
      (stage_feasible_iff.2 ⟨⟨hH, hH⟩, ⟨le_rfl, le_rfl⟩, h5, by simp only [typeRent]; linarith⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith
  · have h7 := h.2 ⟨m.te, m.qe, m.ti + M.θH * (M.qH - m.qi), M.qH⟩
      (stage_feasible_iff.2 ⟨⟨h1, hH⟩, ⟨h5, by simp only [typeRent]; linarith⟩, le_rfl,
        by simp only [typeRent]; linarith⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith

/-- If the principal is sure that the type is efficient, this type's output is the first best. -/
theorem beliefProof_one {m : Menu ℝ} (h : LongContract.BeliefProof M 1 m) : m.qe = M.qL := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := stage_feasible_iff.1 h.1
  simp only [typeRent] at h3 h4
  by_contra hc
  have h6 := (M.surplus.net M.θL).max_strict M.qL_spec h1 hc
  have hL := M.qL_nonneg
  rcases le_total (m.ti - M.θH * m.qi) (m.te + M.θL * (M.qL - m.qe) - M.θH * M.qL) with h5 | h5
  · have h7 := h.2 ⟨m.te + M.θL * (M.qL - m.qe), M.qL, m.te + M.θL * (M.qL - m.qe), M.qL⟩
      (stage_feasible_iff.2 ⟨⟨hL, hL⟩, ⟨le_rfl, le_rfl⟩, by simp only [typeRent]; linarith, h5⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith
  · have h7 := h.2 ⟨m.te + M.θL * (M.qL - m.qe), M.qL, m.ti, m.qi⟩
      (stage_feasible_iff.2 ⟨⟨hL, h2⟩, ⟨by simp only [typeRent]; linarith, h5⟩,
        by simp only [typeRent]; linarith, le_rfl⟩)
    rw [stage_payoff, stage_payoff] at h7
    linarith

/-- For a principal who knows that the type is efficient, a single pair is renegotiation-proof iff
no other agreement is better for one party and not worse for the other. -/
theorem known_low_iff {x : ℝ × ℝ} (hx : 0 ≤ x.2) :
    LongContract.BeliefProof M 1 (flatMenu x) ↔ LongContract.KnownProof M M.θL x.2 x.1 := by
  refine Iff.trans ⟨beliefProof_one, fun h => ⟨stage_feasible_iff.2 ⟨⟨hx, hx⟩, ⟨le_rfl, le_rfl⟩,
    le_rfl, le_rfl⟩, fun m hm => ?_⟩⟩ (claim_6_efficient_bargaining le_rfl hx).1.symm
  obtain ⟨⟨h1, -⟩, -, h2, -⟩ := stage_feasible_iff.1 hm
  have h3 := M.qL_spec.2 _ h1
  change x.2 = M.qL at h
  simp only [typeRent, flatMenu] at h2 h3
  rw [stage_payoff, stage_payoff]
  simp only [flatMenu]
  rw [h] at h2 ⊢
  linarith

/-- The same for a principal who knows that the type is inefficient. -/
theorem known_high_iff {x : ℝ × ℝ} (hx : 0 ≤ x.2) :
    LongContract.BeliefProof M 0 (flatMenu x) ↔ LongContract.KnownProof M M.θH x.2 x.1 := by
  refine Iff.trans ⟨beliefProof_zero, fun h => ⟨stage_feasible_iff.2 ⟨⟨hx, hx⟩, ⟨le_rfl, le_rfl⟩,
    le_rfl, le_rfl⟩, fun m hm => ?_⟩⟩ (claim_6_efficient_bargaining M.θ_lt.le hx).1.symm
  obtain ⟨⟨-, h1⟩, -, -, h2⟩ := stage_feasible_iff.1 hm
  have h3 := M.qH_spec.2 _ h1
  change x.2 = M.qH at h
  simp only [typeRent, flatMenu] at h2 h3
  rw [stage_payoff, stage_payoff]
  simp only [flatMenu]
  rw [h] at h2 ⊢
  linarith

/-- A single promised pair is the best reply if nothing is offered. -/
theorem bestReply_single {θ : ℝ} {a : Bool} {x y : ℝ × ℝ} :
    BestReply θ {y} ∅ a x ↔ a = false ∧ x = y := by
  constructor
  · intro h
    cases a
    · exact ⟨rfl, h.1⟩
    · exact h.1.elim
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun z hz => hz.elim (fun h => (congrArg (typeRent θ) h).le) fun h => h.elim⟩

/-- The final menu if a single pair was promised and there is no renegotiation. -/
theorem final_single {I : Type*} [Fintype I] {δ : ℝ} {C : OptionContract I} {E : Continuation I}
    (h : C.IsEquilibrium M δ E) {i : I} (hi : E.offer i = ∅) {x : ℝ × ℝ} (hx : C.menu i = {x}) :
    OptionContract.final E i = flatMenu x := by
  have h1 := (h.stage i).low _ (h.stage i).offer
  have h2 := (h.stage i).high _ (h.stage i).offer
  rw [hi, hx, bestReply_single] at h1 h2
  simp only [OptionContract.final, hi, StageReply.outcome, h1.2, h2.2, flatMenu]

/-- Truthful reports: the efficient type chooses `true`, the inefficient type `false`. -/
def truthL (i : Bool) : ℝ := if i then 1 else 0

/-- Truthful reports of the inefficient type. -/
def truthH (i : Bool) : ℝ := if i then 0 else 1

/-- Truthful reports reveal the type. -/
theorem truth_belief {β : Bool → ℝ} (h : OptionContract.BeliefEq M truthL truthH β) :
    β true = 1 ∧ β false = 0 := by
  have h1 := (h true).2
  have h2 := (h false).2
  simp only [truthL, truthH, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
    zero_add] at h1 h2
  exact ⟨mul_right_cancel₀ M.ν_pos.ne' (h1.trans (one_mul _).symm),
    (mul_eq_zero.1 h2).resolve_right M.one_sub_ν_pos.ne'⟩

namespace LongContract

variable (M) (δ : ℝ) (K : LongContract)

/-- A long-term contract as options: the agent reports his type in period 1, and one pair per type
is promised for period 2. -/
def reportOptions : OptionContract Bool where
  t i := if i then K.first.te else K.first.ti
  q i := if i then K.first.qe else K.first.qi
  menu i := if i then {(K.second.te, K.second.qe)} else {(K.second.ti, K.second.qi)}

/-- A pooling contract as an option: one contract in period 1 and the promise of a menu. -/
def poolOption : OptionContract Unit where
  t _ := K.first.te
  q _ := K.first.qe
  menu _ := {(K.second.te, K.second.qe), (K.second.ti, K.second.qi)}

variable {M δ K}

theorem reportOptions_valid : K.reportOptions.Valid ↔ K.Nonneg := by
  simp only [OptionContract.Valid, Bool.forall_bool, reportOptions, Nonneg, ↓reduceIte,
    Bool.false_eq_true, Set.mem_singleton_iff, forall_eq]
  tauto

/-- The final menus if the contract is not renegotiated. -/
def reportFinal (K : LongContract) (i : Bool) : Menu ℝ :=
  if i then flatMenu (K.second.te, K.second.qe) else flatMenu (K.second.ti, K.second.qi)

theorem reportOptions_reports (hK : K.Nonneg) :
    K.reportOptions.ReportEq M δ truthL truthH K.reportFinal ↔ K.Commitment M δ := by
  constructor
  · intro h
    have h1 := h.reportL true (by simp [truthL]) false
    have h2 := h.reportH false (by simp [truthH]) true
    have h3 := h.acceptL true (by simp [truthL])
    have h4 := h.acceptH false (by simp [truthH])
    simp only [OptionContract.optionRentL, OptionContract.optionRentH, typeRent, reportOptions,
      reportFinal, flatMenu, ↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4
    refine ⟨hK, ?_, ?_, ?_, ?_⟩ <;> simp only [rentL, rentH, BasicModel.Δθ] <;> linarith
  · rintro ⟨-, h1, h2, h3, h4⟩
    simp only [rentL, rentH, BasicModel.Δθ] at h1 h2 h3 h4
    refine ⟨⟨?_, by simp [truthL]⟩, ⟨?_, by simp [truthH]⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Bool.forall_bool, truthL, truthH, OptionContract.optionRentL,
        OptionContract.optionRentH, typeRent, reportOptions, reportFinal, flatMenu, ↓reduceIte,
        Bool.false_eq_true, lt_self_iff_false, zero_lt_one, le_refl, zero_le_one, true_and,
        and_true, false_implies, forall_const] <;> linarith

/-- **Separating contracts** (Laffont-Martimort, p. 339). A contract is separating and
renegotiation-proof in the sense of the book iff the game that follows has an equilibrium in which
both types report truthfully in period 1 and the principal never renegotiates. The principal's
payoff is the same. -/
theorem separating_iff_equilibrium : K.Separating M δ ↔ K.Nonneg ∧
    ∃ E : Continuation Bool, K.reportOptions.IsEquilibrium M δ E ∧
      OptionContract.NoRenegotiation E ∧ E.σL = truthL ∧ E.σH = truthH ∧
      K.reportOptions.value M δ E = K.value M δ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hK := h1.nonneg
    obtain ⟨E, a1, a2, a3, a4, -, a5⟩ := OptionContract.proof_equilibrium
      (β := truthL) (reportOptions_valid.2 hK) ((reportOptions_reports hK).2 h1)
      (fun i => by cases i <;> norm_num [truthL, truthH])
      (fun i => by cases i <;> exact bestReply_single.2 ⟨rfl, rfl⟩)
      (fun i => by cases i <;> exact bestReply_single.2 ⟨rfl, rfl⟩)
      (fun i => by
        cases i
        · exact (known_high_iff hK.2.2).2 h3
        · exact (known_low_iff hK.2.1).2 h2)
    refine ⟨hK, E, a1, a2, a3, a4, ?_⟩
    simp only [OptionContract.value, a3, a4, a5, OptionContract.reportValue, Fintype.sum_bool,
      truthL, truthH, reportOptions, reportFinal, flatMenu, value, BasicModel.payoff, Menu.payoff,
      ↓reduceIte, Bool.false_eq_true]
    ring
  · rintro ⟨hK, E, h1, h2, h3, h4, -⟩
    have hf : OptionContract.final E = K.reportFinal := by
      funext i
      cases i
      · exact final_single h1 (h2 _) rfl
      · exact final_single h1 (h2 _) rfl
    have hr := h1.reports
    have hb := h1.beliefs
    rw [h3, h4] at hr hb
    rw [hf] at hr
    obtain ⟨b1, b2⟩ := truth_belief hb
    have hp := fun i => stage_beliefProof (h1.beliefs i).1 (reportOptions_valid.2 hK i).2
      (h1.stage i)
    have p1 : BeliefProof M (E.β true) (OptionContract.final E true) := hp true
    have p2 : BeliefProof M (E.β false) (OptionContract.final E false) := hp false
    rw [hf, b1] at p1
    rw [hf, b2] at p2
    exact ⟨(reportOptions_reports hK).1 hr, (known_low_iff hK.2.1).1 p1,
      (known_high_iff hK.2.2).1 p2⟩

/-- **Pooling contracts** (Laffont-Martimort, p. 340). A contract with one option in period 1 is
pooling and renegotiation-proof in the sense of the book iff the game that follows has an
equilibrium in which the principal does not renegotiate and each type takes his pair in period 2. -/
theorem pooling_iff_equilibrium : K.Pooling M δ ↔
    K.Nonneg ∧ (K.first.te = K.first.ti ∧ K.first.qe = K.first.qi) ∧
      ∃ E : Continuation Unit, K.poolOption.IsEquilibrium M δ E ∧
        OptionContract.NoRenegotiation E ∧ OptionContract.final E = (fun _ => K.second) ∧
        K.poolOption.value M δ E = K.value M δ := by
  have hV : K.Nonneg → K.poolOption.Valid := by
    rintro ⟨⟨h1, -⟩, h2, h3⟩ -
    refine ⟨h1, fun x hx => ?_⟩
    rcases hx with rfl | rfl
    · exact h2
    · exact h3
  constructor
  · rintro ⟨hK, h1, h2, h3, h4⟩
    obtain ⟨-, ⟨i1, i2⟩, -⟩ := stage_feasible_iff.1 h2.1
    obtain ⟨E, a1, a2, a3, a4, -, a5⟩ := OptionContract.proof_equilibrium (M := M) (δ := δ)
      (σL := fun _ => 1) (σH := fun _ => 1) (β := fun _ => M.ν) (m := fun _ => K.second) (hV hK)
      ⟨⟨fun _ => zero_le_one, by simp⟩, ⟨fun _ => zero_le_one, by simp⟩, fun _ _ _ => le_rfl,
        fun _ _ _ => le_rfl, fun _ _ => h4, fun _ _ => by
          simp only [rentH, ← h1.1, ← h1.2] at h3
          exact h3⟩
      (fun _ => ⟨⟨M.ν_pos.le, M.ν_lt.le⟩, by ring⟩)
      (fun _ => ⟨Or.inl rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact le_rfl
        · exact i1
        · exact hy.elim⟩)
      (fun _ => ⟨Or.inr rfl, fun y hy => by
        rcases hy with (rfl | rfl) | hy
        · exact i2
        · exact le_rfl
        · exact hy.elim⟩)
      (fun _ => h2)
    refine ⟨hK, h1, E, a1, a2, a5, ?_⟩
    simp only [OptionContract.value, a3, a4, a5, OptionContract.reportValue,
      Finset.univ_unique, Finset.sum_singleton, poolOption, value, BasicModel.payoff,
      Menu.payoff, ← h1.1, ← h1.2]
    ring
  · rintro ⟨hK, h1, E, a1, -, a3, -⟩
    have sL := a1.reports.probL.2
    have sH := a1.reports.probH.2
    simp only [Finset.univ_unique, Finset.sum_singleton] at sL sH
    have hb := (a1.beliefs ()).2
    have hr := a1.reports
    rw [a3] at hr
    have uL := hr.acceptL () (by rw [show E.σL () = 1 from sL]; exact one_pos)
    have uH := hr.acceptH () (by rw [show E.σH () = 1 from sH]; exact one_pos)
    rw [show E.σL () = 1 from sL, show E.σH () = 1 from sH] at hb
    have hp : BeliefProof M (E.β ()) (OptionContract.final E ()) :=
      stage_beliefProof (a1.beliefs ()).1 (hV hK ()).2 (a1.stage ())
    rw [a3, show E.β () = M.ν by linarith] at hp
    refine ⟨hK, h1, hp, ?_, uL⟩
    simp only [rentH, ← h1.1, ← h1.2]
    exact uH

/-! ### The full-commitment contract is renegotiated -/

/-- **The full-commitment contract is not renegotiation-proof** (Laffont-Martimort, pp. 338-339).
The second-best menu, repeated with truthful reports, is not renegotiation-proof, whatever the
beliefs, if the first-best output of the inefficient type is positive: after the report `false` the
principal gains by a higher output of one of the types. So the principal renegotiates in every
equilibrium. -/
theorem claim_9_commitment_not_proof (hH : 0 < M.qH) :
    (∀ β : Bool → ℝ, 0 ≤ β false →
      ¬ (reportOptions ⟨M.sbMenu, M.sbMenu⟩).RenegotiationProof M β) ∧
    ∀ E, (reportOptions ⟨M.sbMenu, M.sbMenu⟩).IsEquilibrium M δ E →
      ¬ OptionContract.NoRenegotiation E := by
  have hS : M.qSB < M.qH := BasicModel.claim_2_downward.2 hH
  have h1 : ∀ β : Bool → ℝ, 0 ≤ β false →
      ¬ (reportOptions ⟨M.sbMenu, M.sbMenu⟩).RenegotiationProof M β := by
    intro β hβ h
    obtain ⟨m, hL, hH', hm⟩ := h false
    have e1 : (m.te, m.qe) = (M.sbMenu.ti, M.qSB) := (bestReply_single.1 hL).2
    have e2 : (m.ti, m.qi) = (M.sbMenu.ti, M.qSB) := (bestReply_single.1 hH').2
    rcases hβ.eq_or_lt with h0 | h0
    · rw [← h0] at hm
      exact hS.ne ((congrArg Prod.snd e2).symm.trans (beliefProof_zero hm))
    · have h2 := beliefProof_low h0 hm
      rw [show m.qe = M.qSB from congrArg Prod.snd e1] at h2
      exact absurd (hS.trans (BasicModel.qH_lt_qL hH)) h2.not_gt
  refine ⟨h1, fun E hE hn => h1 E.β (hE.beliefs false).1.1 ?_⟩
  exact OptionContract.proof_of_noRenegotiation (reportOptions_valid.2 ⟨⟨M.qL_nonneg, M.qSB_nonneg⟩,
    M.qL_nonneg, M.qSB_nonneg⟩) hE hn

/-- **Truthful reports break down** (Laffont-Martimort, p. 338). After the full-commitment contract
no equilibrium has truthful reports: the report `false` would reveal the inefficient type, the
principal would raise his output to the first best, and the efficient type would report `false` to
get the higher rent. -/
theorem claim_9_commitment_not_truthful (hδ : 0 < δ) (hH : 0 < M.qH) {E : Continuation Bool}
    (hE : (reportOptions ⟨M.sbMenu, M.sbMenu⟩).IsEquilibrium M δ E) :
    ¬ (E.σL = truthL ∧ E.σH = truthH) := by
  rintro ⟨h1, h2⟩
  have hV : (reportOptions ⟨M.sbMenu, M.sbMenu⟩).Valid := reportOptions_valid.2
    ⟨⟨M.qL_nonneg, M.qSB_nonneg⟩, M.qL_nonneg, M.qSB_nonneg⟩
  have hS : M.qSB < M.qH := BasicModel.claim_2_downward.2 hH
  have hb := hE.beliefs
  have hr := hE.reports
  rw [h1, h2] at hb hr
  obtain ⟨b1, b2⟩ := truth_belief hb
  have p2 : BeliefProof M (E.β false) (OptionContract.final E false) :=
    stage_beliefProof (hE.beliefs false).1 (hV false).2 (hE.stage false)
  have p1 : BeliefProof M (E.β true) (OptionContract.final E true) :=
    stage_beliefProof (hE.beliefs true).1 (hV true).2 (hE.stage true)
  rw [b2] at p2
  rw [b1] at p1
  have q2 := beliefProof_zero p2
  obtain ⟨⟨n1, -⟩, -⟩ := stage_feasible_iff.1 p1.1
  obtain ⟨-, ⟨i1, -⟩, -⟩ := stage_feasible_iff.1 p2.1
  -- the inefficient type keeps at least the promised rent
  have r2 : typeRent M.θH (M.sbMenu.ti, M.sbMenu.qi) ≤ typeRent M.θH
      ((OptionContract.final E false).ti, (OptionContract.final E false).qi) :=
    ((hE.stage false).high _ (hE.stage false).offer).2 _ (Or.inl rfl)
  -- after the report `true` the principal cannot gain, so the efficient type's rent is as promised
  have hem : StageOffer ∅ := ⟨Set.finite_empty, fun _ h => h.elim⟩
  have e1 : (E.reply true ∅).xL = (M.sbMenu.te, M.sbMenu.qe) :=
    (bestReply_single.1 ((hE.stage true).low ∅ hem)).2
  have r1 := (hE.stage true).best ∅ hem
  rw [b1, stage_payoff, stage_payoff] at r1
  simp only [StageReply.outcome, e1] at r1
  have s1 := M.qL_spec.2 _ n1
  have t1 := hr.reportL true (by simp [truthL]) false
  simp only [OptionContract.optionRentL, typeRent, reportOptions, ↓reduceIte,
    Bool.false_eq_true] at t1 i1 r2
  simp only [OptionContract.final, StageReply.outcome] at t1 i1 r2 q2 s1
  simp only [BasicModel.sbMenu] at t1 r1 r2
  have u1 : (E.reply true (E.offer true)).xL.1 - M.θL * (E.reply true (E.offer true)).xL.2 ≤
      M.Δθ * M.qSB := by linarith
  have u2 : M.Δθ * M.qH ≤ (E.reply false (E.offer false)).xL.1 -
      M.θL * (E.reply false (E.offer false)).xL.2 := by
    rw [q2] at i1 r2
    simp only [BasicModel.Δθ]
    linarith
  have u3 := mul_lt_mul_of_pos_left hS M.Δθ_pos
  have u4 := mul_lt_mul_of_pos_left (u1.trans_lt (u3.trans_le u2)) hδ
  simp only [BasicModel.Δθ] at t1 u4
  linarith

/-- **An equilibrium with renegotiation, and the renegotiation-proof contract that replaces it.**
After the full-commitment contract both types may choose the inefficient type's option. The
principal then has the prior belief and offers the second-best menu, which both types accept, and he
gains strictly. The substituted contract of `OptionContract.footnote_9_12` promises this menu from
the start; it is renegotiation-proof and gives the same payoff, the first-period pooling payoff plus
`δ` times the second-best payoff. -/
theorem claim_9_commitment_renegotiated (hδ : 0 ≤ δ) (hH : 0 < M.qH) :
    ∃ E : Continuation Bool, (reportOptions ⟨M.sbMenu, M.sbMenu⟩).IsEquilibrium M δ E ∧
      E.β false = M.ν ∧ E.σL false = 1 ∧ E.σH false = 1 ∧
      ((E.reply false (E.offer false)).acceptL = true ∧
        (E.reply false (E.offer false)).acceptH = true) ∧
      OptionContract.final E false = M.sbMenu ∧
      M.payoff (flatMenu (M.sbMenu.ti, M.sbMenu.qi)) < M.payoff (OptionContract.final E false) ∧
      ((reportOptions ⟨M.sbMenu, M.sbMenu⟩).renegotiated E).RenegotiationProof M E.β ∧
      ∃ E', ((reportOptions ⟨M.sbMenu, M.sbMenu⟩).renegotiated E).IsEquilibrium M δ E' ∧
        OptionContract.NoRenegotiation E' ∧ OptionContract.final E' = OptionContract.final E ∧
        ((reportOptions ⟨M.sbMenu, M.sbMenu⟩).renegotiated E).value M δ E' =
          (M.S M.qSB - M.θH * M.qSB) + δ * M.payoff M.sbMenu := by
  have hS : M.qSB < M.qL := (BasicModel.claim_2_downward.2 hH).trans (BasicModel.qH_lt_qL hH)
  have hV : (reportOptions ⟨M.sbMenu, M.sbMenu⟩).Valid := reportOptions_valid.2
    ⟨⟨M.qL_nonneg, M.qSB_nonneg⟩, M.qL_nonneg, M.qSB_nonneg⟩
  have hΔ := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  have hΔ' := mul_lt_mul_of_pos_left hS M.Δθ_pos
  have hd := mul_nonneg hδ hΔ
  have hd' := mul_le_mul_of_nonneg_left hΔ'.le hδ
  simp only [BasicModel.Δθ] at hΔ hΔ' hd hd'
  obtain ⟨E, a1, a2, a3, a4, a5, a6, a7⟩ := OptionContract.option_equilibrium (M := M) (δ := δ)
    (C := reportOptions ⟨M.sbMenu, M.sbMenu⟩) (σL := truthH) (σH := truthH)
    (β := fun i => if i then 1 else M.ν)
    (m := fun i => if i then flatMenu (M.sbMenu.te, M.sbMenu.qe) else M.sbMenu)
    (O := fun i => if i then ∅ else {(M.sbMenu.te, M.sbMenu.qe), (M.sbMenu.ti, M.sbMenu.qi)})
    (aL := fun i => !i) (aH := fun i => !i) hV
    (by
      refine ⟨⟨?_, by simp [truthH]⟩, ⟨?_, by simp [truthH]⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Bool.forall_bool, truthH, OptionContract.optionRentL,
          OptionContract.optionRentH, typeRent, reportOptions, flatMenu, ↓reduceIte,
          Bool.false_eq_true, lt_self_iff_false, zero_lt_one, le_refl, zero_le_one, true_and,
          and_true, false_implies, forall_const, BasicModel.sbMenu, BasicModel.Δθ] <;> linarith)
    (by
      intro i
      cases i
      · exact ⟨⟨M.ν_pos.le, M.ν_lt.le⟩, by simp [truthH]⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by simp [truthH]⟩)
    (by
      intro i
      cases i
      · refine ⟨(Set.finite_singleton _).insert _, fun x hx => ?_⟩
        rcases hx with rfl | rfl
        · exact M.qL_nonneg
        · exact M.qSB_nonneg
      · exact ⟨Set.finite_empty, fun _ h => h.elim⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inl rfl, fun y hy => ?_⟩
        rcases hy with rfl | rfl | rfl <;>
          simp only [typeRent, ↓reduceIte, Bool.false_eq_true, BasicModel.sbMenu,
            BasicModel.Δθ] <;> linarith
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inr rfl, fun y hy => ?_⟩
        rcases hy with rfl | rfl | rfl <;>
          simp only [typeRent, ↓reduceIte, Bool.false_eq_true, BasicModel.sbMenu,
            BasicModel.Δθ] <;> linarith
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · refine ⟨_, rfl, ?_⟩
        simp only [typeRent, ↓reduceIte, Bool.false_eq_true, BasicModel.sbMenu, BasicModel.Δθ]
        linarith
      · exact ⟨_, rfl, le_rfl⟩)
    (by
      intro i
      cases i
      · exact ⟨_, rfl, le_rfl⟩
      · exact ⟨_, rfl, le_rfl⟩)
    (by
      intro i
      cases i
      · exact sbMenu_beliefProof
      · exact (known_low_iff M.qL_nonneg).2 ((claim_6_efficient_bargaining le_rfl
          M.qL_nonneg).1.2 rfl))
  obtain ⟨-, b2, E', c1, c2, -, -, -, c6, -, -, c9⟩ := OptionContract.footnote_9_12 hV a1
  have hf : OptionContract.final E false = M.sbMenu := by rw [a6]; rfl
  refine ⟨E, a1, by rw [a4]; rfl, by rw [a2]; rfl, by rw [a3]; rfl, ?_, hf, ?_, b2, E', c1, c2, c6,
    ?_⟩
  · have := a7 false
    rw [a5]
    exact this
  · rw [hf]
    have h1 := (M.surplus.net M.θL).max_strict M.qL_spec M.qSB_nonneg hS.ne
    have h2 := mul_lt_mul_of_pos_left h1 M.ν_pos
    simp only [BasicModel.payoff, Menu.payoff, flatMenu, BasicModel.sbMenu, BasicModel.Δθ]
    linarith
  · rw [c9]
    simp only [OptionContract.value, a2, a3, a6, OptionContract.reportValue, Fintype.sum_bool,
      truthH, reportOptions, BasicModel.payoff, Menu.payoff, ↓reduceIte, Bool.false_eq_true]
    simp only [BasicModel.sbMenu]
    ring

/-- The hypotheses of the last three theorems hold in a concrete model, `S(q) = 2 √q` with the costs
`1` and `2` and equal probabilities. There `q̄^SB = 1/9`, `q̄* = 1/4` and `q̲* = 1`, and without
discounting the renegotiated contract gives the principal `4/9 + 2/3 = 10/9`. -/
theorem commitment_renegotiated_example :
    ∃ N : BasicModel, 0 < N.qH ∧ N.qSB = 1 / 9 ∧ N.qH = 1 / 4 ∧ N.qL = 1 ∧
      (N.S N.qSB - N.θH * N.qSB) + 1 * N.payoff N.sbMenu = 10 / 9 := by
  set N := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num) with hN
  have hout : ∀ c : ℝ, 0 < c → output N.S c = 1 / c ^ 2 := fun c hc =>
    sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have hS : ∀ c : ℝ, 0 < c → N.S (1 / c ^ 2) = 2 / c := by
    intro c hc
    have : N.S (1 / c ^ 2) = 2 * √(1 / c ^ 2) := rfl
    rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hc.le]
    ring
  have hν : N.ν = 1 / 2 := rfl
  have hL : N.θL = 1 := rfl
  have hH : N.θH = 2 := rfl
  have hc : N.cV = 3 := by rw [BasicModel.cV, BasicModel.Δθ, hν, hL, hH]; norm_num
  have q1 : N.qL = 1 / 1 ^ 2 := by rw [BasicModel.qL, hL, hout 1 one_pos]
  have q2 : N.qH = 1 / 2 ^ 2 := by rw [BasicModel.qH, hH, hout 2 two_pos]
  have q3 : N.qSB = 1 / 3 ^ 2 := by rw [BasicModel.qSB, hc, hout 3 three_pos]
  refine ⟨N, by rw [q2]; norm_num, by rw [q3]; norm_num, by rw [q2]; norm_num,
    by rw [q1]; norm_num, ?_⟩
  simp only [BasicModel.payoff, Menu.payoff, BasicModel.sbMenu, BasicModel.Δθ, hν, hL, hH]
  rw [q1, q3, hS 1 one_pos, hS 3 three_pos]
  norm_num

end LongContract

namespace PartialContract

/-- A semi-separating contract as options: the option `true` reveals the efficient type, the option
`false` is the pool. The whole transfer after revelation is paid in period 1. -/
def partialOptions (K : PartialContract) : OptionContract Bool where
  t i := if i then K.tx else K.ty
  q i := if i then K.x1 else K.y1
  menu i := if i then {(0, K.x2)} else {(K.m.te, K.m.qe), (K.m.ti, K.m.qi)}

/-- **Semi-separating contracts** (Laffont-Martimort, p. 342). A feasible semi-separating contract
has an equilibrium in which the efficient type reveals himself with probability `α` and joins the
pool otherwise, the inefficient type joins the pool, and the principal never renegotiates. The
principal's payoff is the same. -/
theorem feasible_equilibrium {δ α : ℝ} {K : PartialContract} (hδ : 0 ≤ δ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (h : K.Feasible M δ α) :
    ∃ E : Continuation Bool, K.partialOptions.IsEquilibrium M δ E ∧
      OptionContract.NoRenegotiation E ∧ E.σL true = α ∧ E.σH true = 0 ∧
      E.β true = 1 ∧ E.β false = poolBelief M.ν α ∧
      K.partialOptions.value M δ E = K.value M δ α := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hd : 0 < 1 - M.ν * α := by nlinarith
  obtain ⟨⟨n1, n2⟩, ⟨i1, i2⟩, -⟩ := stage_feasible_iff.1 h.pool.1
  have hy := mul_nonneg M.Δθ_pos.le h.nonneg.2
  have hq := mul_nonneg hδ (mul_nonneg M.Δθ_pos.le n2)
  have hi := mul_le_mul_of_nonneg_left i1 hδ
  have hj : 0 ≤ K.rentJoin M δ := by
    have := h.high
    simp only [rentHigh, rentJoin, typeRent, BasicModel.Δθ] at *
    linarith
  obtain ⟨E, a1, a2, a3, a4, a5, a6⟩ := OptionContract.proof_equilibrium (M := M) (δ := δ)
    (C := K.partialOptions) (σL := fun i => if i then α else 1 - α) (σH := truthH)
    (β := fun i => if i then 1 else poolBelief M.ν α)
    (m := fun i => if i then flatMenu (0, K.x2) else K.m)
    (by
      intro i
      cases i
      · refine ⟨h.nonneg.2, fun x hx => ?_⟩
        rcases hx with rfl | rfl
        · exact n1
        · exact n2
      · refine ⟨h.nonneg.1.1, fun x hx => ?_⟩
        rw [show x = (0, K.x2) from hx]
        exact h.nonneg.1.2)
    (by
      have e1 := h.reveal
      have e2 := h.join
      have e3 := h.high
      have e4 := h.honest
      simp only [rentHigh, rentJoin, rentReveal, BasicModel.Δθ] at e1 e2 e3 e4 hj
      refine ⟨⟨?_, by simp⟩, ⟨?_, by simp [truthH]⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Bool.forall_bool, truthH, OptionContract.optionRentL,
          OptionContract.optionRentH, typeRent, partialOptions, flatMenu, ↓reduceIte,
          Bool.false_eq_true, lt_self_iff_false, zero_lt_one, le_refl, zero_le_one, true_and,
          and_true, false_implies, forall_const, sub_pos]
      · exact ⟨by linarith, h0⟩
      · exact ⟨fun h2 => by linarith [e2 h2], fun h2 => by linarith [e1 h2]⟩
      · linarith
      · exact ⟨fun _ => by linarith, fun h2 => by linarith [e1 h2]⟩
      · linarith)
    (by
      intro i
      cases i
      · refine ⟨⟨div_nonneg (mul_nonneg hν.le (by linarith)) hd.le,
          (div_le_one hd).2 (by linarith)⟩, ?_⟩
        simp only [truthH, poolBelief, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
      · exact ⟨⟨zero_le_one, le_rfl⟩, by simp [truthH]⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inl rfl, fun y hy => ?_⟩
        rcases hy with (rfl | rfl) | hy
        · exact le_rfl
        · exact i1
        · exact hy.elim
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · refine ⟨Or.inr rfl, fun y hy => ?_⟩
        rcases hy with (rfl | rfl) | hy
        · exact i2
        · exact le_rfl
        · exact hy.elim
      · exact bestReply_single.2 ⟨rfl, rfl⟩)
    (by
      intro i
      cases i
      · exact h.pool
      · exact (known_low_iff h.nonneg.1.2).2 h.known)
  refine ⟨E, a1, a2, by rw [a3]; rfl, by rw [a4]; rfl, by rw [a5]; rfl, by rw [a5]; rfl, ?_⟩
  simp only [OptionContract.value, a3, a4, a6, OptionContract.reportValue, Fintype.sum_bool,
    truthH, partialOptions, flatMenu, value, ↓reduceIte, Bool.false_eq_true]
  ring

end PartialContract

end Incentives.LimitsExtensions
