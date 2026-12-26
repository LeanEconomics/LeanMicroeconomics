/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.BasicModel
import MWGPrincipalAgent.Screen

/-!
# Proposition 2.1: the asymmetric information optimal contract

Laffont and Martimort, Sections 2.7.1, 2.7.2, 2.8, 2.9 and 2.13 (pp. 49-56, 70-71).

* `proposition_2_1_optimal_iff`: a menu is optimal among all incentive feasible menus iff it is
  `BasicModel.sbMenu`: first-best output for the efficient type, output `qSB` maximising
  `S(q) - (θH + ν/(1 - ν) Δθ) q` for the inefficient type, rents `Δθ qSB` and `0`. Existence and
  uniqueness follow, and corners (`qSB = 0`, shut-down) are included.
* `proposition_2_1`: the printed statement, when (2.28) has a positive solution;
  `proposition_2_1_foc`: from given solutions of the first-order conditions;
  `claim_2_downward`: the distortion is strict also at a corner.
* `equation_2_24_25`, `equation_2_26`, `equation_2_27`, `claim_2_reducedProgram`,
  `claim_2_binding`: the relevant and the neglected constraints.
* `claim_2_implement_firstBest`, `claim_2_marginal_tradeoff`: Section 2.7.2.
* `claim_2_incentive_pareto`, `claim_2_not_profit_max`: Section 2.8; `equation_2_33`: Section 2.9.
* `claim_2_renegotiation`, `claim_2_reneging`: Section 2.13.
* `optimal_iff_mwg`: the program is the screening program of MWG, Section 14.C.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable (M : BasicModel)

/-- The second-best menu of Proposition 2.1: `te = θL qL + Δθ qSB`, `ti = θH qSB`. -/
noncomputable def sbMenu : Menu ℝ := ⟨M.θL * M.qL + M.Δθ * M.qSB, M.qL, M.θH * M.qSB, M.qSB⟩

theorem prog_argMax_iff (J : ℝ → ℝ) (q : ℝ) : M.prog.ArgMax J q ↔ OutputMax J q := Iff.rfl

theorem prog_privateValues : M.prog.PrivateValues 1 :=
  ⟨zero_le_one, fun q _ => by simp only [prog, Menu.program]; ring⟩

theorem prog_dom {u : ℝ} : ∀ q ∈ M.prog.X, u ≤ u + M.prog.Φ q := by
  intro q hq
  have := mul_nonneg M.Δθ_pos.le (Set.mem_Ici.1 hq)
  simp only [prog, Menu.program, Δθ] at this ⊢
  linarith

/-- The virtual surplus of the program is `(1 - ν)(S(q) - cV q)`. -/
theorem prog_virtual (q : ℝ) : M.prog.virtual q = (1 - M.ν) * (M.S q - M.cV * q) := by
  have := M.one_sub_ν_pos.ne'
  simp only [Program.virtual, Program.virtualWith, prog, Menu.program, cV, Δθ]
  field_simp
  ring

theorem prog_virtual_max_iff {q : ℝ} : M.prog.ArgMax M.prog.virtual q ↔ q = M.qSB := by
  rw [prog_argMax_iff, funext M.prog_virtual, outputMax_const_mul_iff M.one_sub_ν_pos]
  exact ⟨fun h => (M.surplus.output_eq h).symm, fun h => h ▸ M.qSB_spec⟩

theorem prog_We_max_iff {q : ℝ} : M.prog.ArgMax M.prog.We q ↔ q = M.qL :=
  ⟨fun h => (M.surplus.output_eq h).symm, fun h => h ▸ M.qL_spec⟩

theorem prog_Wi_max_iff {q : ℝ} : M.prog.ArgMax M.prog.Wi q ↔ q = M.qH :=
  ⟨fun h => (M.surplus.output_eq h).symm, fun h => h ▸ M.qH_spec⟩

variable {M}

/-- **Proposition 2.1** (Laffont-Martimort, p. 51), complete form. A menu is optimal among all
incentive feasible menus iff it is `sbMenu`. This contains existence and uniqueness of the
optimum, all constraints (2.9)-(2.12), and the corner case `qSB = 0`. -/
theorem proposition_2_1_optimal_iff {m : Menu ℝ} : M.Optimal m ↔ m = M.sbMenu := by
  have h := Program.optimal_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues M.prog_dom
    (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) (ue := 0) (ui := 0)
  rw [optimal_iff_rent, h, prog_virtual_max_iff, prog_We_max_iff]
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only [Menu.toRent, sbMenu, prog, Menu.program, Menu.mk.injEq, Δθ]
  constructor
  · rintro ⟨rfl, rfl, h1, h2⟩
    exact ⟨by linarith, rfl, by linarith, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, by ring, by ring⟩

/-- An optimal menu exists and is unique. -/
theorem proposition_2_1_existsUnique : ∃! m, M.Optimal m :=
  ⟨M.sbMenu, proposition_2_1_optimal_iff.2 rfl, fun _ h => proposition_2_1_optimal_iff.1 h⟩

/-- The second-best menu is optimal. -/
theorem sbMenu_optimal : M.Optimal M.sbMenu := proposition_2_1_optimal_iff.2 rfl

/-- **Downward distortion** (Laffont-Martimort, p. 51). `qSB ≤ qH`, and `qSB < qH` whenever the
first-best output `qH` is positive, also when the second best is a corner. -/
theorem claim_2_downward : M.qSB ≤ M.qH ∧ (0 < M.qH → M.qSB < M.qH) :=
  ⟨M.surplus.output_anti M.θH_lt_cV.le M.qH_spec M.qSB_spec,
    fun h => M.surplus.output_strictAnti M.θH_lt_cV M.qH_spec M.qSB_spec h⟩

/-- `qSB ≤ qL`, strictly when `qL > 0`. -/
theorem qSB_lt_qL : M.qSB ≤ M.qL ∧ (0 < M.qL → M.qSB < M.qL) :=
  ⟨claim_2_downward.1.trans claim_2_firstBest_order.1,
    fun h => claim_2_downward.1.trans_lt (claim_2_firstBest_order.2 h)⟩

/-- The second-best output of the inefficient type is positive iff `S'` exceeds the virtual cost
somewhere, that is, iff (2.28) has a positive solution. -/
theorem qSB_pos_iff : (0 < M.qSB ↔ ∃ a, 0 < a ∧ M.cV < M.S' a) ∧
    (0 < M.qSB ↔ ∃ q, 0 < q ∧ M.S' q = M.cV) := by
  refine ⟨M.surplus.output_pos_iff M.qSB_spec, fun h => ⟨_, h, ?_⟩, ?_⟩
  · exact (M.surplus.output_iff_foc h).1 M.qSB_spec
  · rintro ⟨q, hq, hd⟩
    rw [show M.qSB = q from M.surplus.output_eq_of_foc hq hd]; exact hq

/-- **(2.28)** (Laffont-Martimort, p. 51), at a positive second-best output. -/
theorem equation_2_28 (h : 0 < M.qSB) :
    M.S' M.qSB = M.θH + M.ν / (1 - M.ν) * M.Δθ :=
  (M.surplus.output_iff_foc h).1 M.qSB_spec

/-- **(2.27)** (Laffont-Martimort, p. 50): the expected marginal efficiency cost equals the expected
marginal cost of the rent. -/
theorem equation_2_27 (h : 0 < M.qSB) :
    (1 - M.ν) * (M.S' M.qSB - M.θH) = M.ν * M.Δθ := by
  have := M.one_sub_ν_pos.ne'
  rw [equation_2_28 h]; field_simp; ring

/-- **Proposition 2.1** (Laffont-Martimort, p. 51), as printed. If (2.28) has a positive solution,
then an optimal menu `m` has: the first-best output for the efficient type; an output `qi < qH` with
(2.28) for the inefficient type; the rent `Δθ qi > 0` for the efficient type and no rent for the
inefficient one; and transfers `te = θL qL + Δθ qi`, `ti = θH qi`. The outputs satisfy
`0 < qi < qH < qe`. -/
theorem proposition_2_1 (hint : ∃ q, 0 < q ∧ M.S' q = M.θH + M.ν / (1 - M.ν) * M.Δθ)
    {m : Menu ℝ} (hm : M.Optimal m) :
    (m.qe = M.qL ∧ M.S' m.qe = M.θL) ∧
      (0 < m.qi ∧ m.qi < M.qH ∧ M.qH < m.qe ∧
        M.S' m.qi = M.θH + M.ν / (1 - M.ν) * M.Δθ) ∧
      (m.te - M.θL * m.qe = M.Δθ * m.qi ∧ 0 < M.Δθ * m.qi ∧ m.ti - M.θH * m.qi = 0) ∧
      m.te = M.θL * M.qL + M.Δθ * m.qi ∧ m.ti = M.θH * m.qi := by
  have h0 : 0 < M.qSB := qSB_pos_iff.2.2 hint
  have hH : 0 < M.qH := h0.trans_le claim_2_downward.1
  have hL : 0 < M.qL := hH.trans (qH_lt_qL hH)
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  refine ⟨⟨rfl, (equation_2_4 hL).1 rfl⟩, ⟨h0, claim_2_downward.2 hH, qH_lt_qL hH,
    equation_2_28 h0⟩, ⟨?_, mul_pos M.Δθ_pos h0, ?_⟩, rfl, rfl⟩
  · simp only [sbMenu]; ring
  · simp only [sbMenu]; ring

/-- **Proposition 2.1** (Laffont-Martimort, p. 51), sufficiency of the first-order conditions: if
`q > 0`, `qb > 0` satisfy (2.26) and (2.28), then the menu with the printed transfers is the unique
optimal menu. -/
theorem proposition_2_1_foc {q qb : ℝ} (hq : 0 < q) (hqb : 0 < qb) (h1 : M.S' q = M.θL)
    (h2 : M.S' qb = M.θH + M.ν / (1 - M.ν) * M.Δθ) {m : Menu ℝ} :
    M.Optimal m ↔ m = ⟨M.θL * q + M.Δθ * qb, q, M.θH * qb, qb⟩ := by
  rw [proposition_2_1_optimal_iff, sbMenu, show M.qL = q from M.surplus.output_eq_of_foc hq h1,
    show M.qSB = qb from M.surplus.output_eq_of_foc hqb h2]

/-- **(2.24), (2.25)** (Laffont-Martimort, p. 50). At an optimal menu the efficient type's incentive
constraint and the inefficient type's participation constraint bind: `Ue = Δθ qi`, `Ui = 0`. -/
theorem equation_2_24_25 {m : Menu ℝ} (hm : M.Optimal m) :
    m.te - M.θL * m.qe = M.Δθ * m.qi ∧ m.ti - M.θH * m.qi = 0 := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  constructor <;> simp only [sbMenu] <;> ring

/-- **(2.26)** (Laffont-Martimort, p. 50). No distortion for the efficient type. -/
theorem equation_2_26 {m : Menu ℝ} (hm : M.Optimal m) :
    m.qe = M.qL ∧ (0 < m.qe → M.S' m.qe = M.θL) := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  exact ⟨rfl, fun h => (equation_2_4 h).1 rfl⟩

/-- **The neglected constraints** (Laffont-Martimort, pp. 49-51). At an optimal menu with positive
efficient output, the inefficient type's incentive constraint (2.10) is strictly slack; the
efficient type's participation constraint (2.11) is strictly slack iff the inefficient type
produces. -/
theorem claim_2_binding {m : Menu ℝ} (hm : M.Optimal m) :
    (0 < m.qe → m.te - M.θH * m.qe < m.ti - M.θH * m.qi) ∧
      (0 < m.te - M.θL * m.qe ↔ 0 < m.qi) := by
  obtain ⟨h1, h2⟩ := equation_2_24_25 hm
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  rw [h1, h2]
  refine ⟨fun h => ?_, mul_pos_iff_of_pos_left M.Δθ_pos⟩
  have := mul_lt_mul_of_pos_left (qSB_lt_qL.2 h) M.Δθ_pos
  simp only [sbMenu, Δθ] at this ⊢
  linarith

/-- **p. 49** (Laffont-Martimort). (2.22) is implied by (2.20) and (2.23): an incentive constraint
of the efficient type and participation of the inefficient type imply participation of the
efficient type, strictly when the inefficient type produces. -/
theorem claim_2_participation_implied {Ue Ui qi : ℝ} (hq : 0 ≤ qi) (h1 : Ue ≥ Ui + M.Δθ * qi)
    (h2 : Ui ≥ 0) : Ue ≥ 0 ∧ (0 < qi → 0 < Ue) := by
  have := mul_nonneg M.Δθ_pos.le hq
  exact ⟨by linarith, fun h => by linarith [mul_pos M.Δθ_pos h]⟩

/-- **The reduced program (P')** (Laffont-Martimort, p. 50). Every incentive feasible menu earns at
most `ν (S(qe) - θL qe) + (1 - ν)(S(qi) - θH qi) - ν Δθ qi`, with equality iff (2.20) and (2.23)
bind. -/
theorem claim_2_reducedProgram {m : Menu ℝ} (hf : M.IncentiveFeasible m) :
    M.payoff m ≤ M.ν * (M.S m.qe - M.θL * m.qe) + (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
        M.ν * M.Δθ * m.qi ∧
      (M.payoff m = M.ν * (M.S m.qe - M.θL * m.qe) + (1 - M.ν) * (M.S m.qi - M.θH * m.qi) -
        M.ν * M.Δθ * m.qi ↔
          m.te - M.θL * m.qe = M.Δθ * m.qi ∧ m.ti - M.θH * m.qi = 0) := by
  have h1 := (equation_2_18.2 hf).1
  have h2 := (definition_2_2.1 hf).2.2.2
  have a := mul_nonneg M.ν_pos.le (sub_nonneg.2 h1)
  have b := mul_nonneg M.one_sub_ν_pos.le h2
  rw [equation_2_19]
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have ha : M.ν * ((m.te - M.θL * m.qe) - M.Δθ * m.qi) = 0 := by linarith
    have hb : (1 - M.ν) * (m.ti - M.θH * m.qi) = 0 := by linarith
    have ha' := (mul_eq_zero.1 ha).resolve_left M.ν_pos.ne'
    have hb' := (mul_eq_zero.1 hb).resolve_left M.one_sub_ν_pos.ne'
    exact ⟨by linarith, hb'⟩
  · rintro ⟨h3, h4⟩; rw [h3, h4]; ring

/-- **Section 2.7.2** (Laffont-Martimort, pp. 51-52). Among the incentive feasible menus with the
first-best outputs, the efficient type gets at least the rent `Δθ qH`; the menu `(B*, C)` attains
it. -/
theorem claim_2_implement_firstBest :
    M.IncentiveFeasible ⟨M.θL * M.qL + M.Δθ * M.qH, M.qL, M.θH * M.qH, M.qH⟩ ∧
      ∀ te ti, M.IncentiveFeasible ⟨te, M.qL, ti, M.qH⟩ →
        M.Δθ * M.qH ≤ te - M.θL * M.qL ∧
          M.payoff ⟨te, M.qL, ti, M.qH⟩ ≤
            M.payoff ⟨M.θL * M.qL + M.Δθ * M.qH, M.qL, M.θH * M.qH, M.qH⟩ := by
  have hord := claim_2_firstBest_order (M := M)
  have hmul := mul_le_mul_of_nonneg_left hord.1 M.Δθ_pos.le
  have hnn := mul_nonneg M.Δθ_pos.le M.qH_nonneg
  have hf : M.IncentiveFeasible ⟨M.θL * M.qL + M.Δθ * M.qH, M.qL, M.θH * M.qH, M.qH⟩ := by
    refine definition_2_2.2 ⟨⟨M.qL_nonneg, M.qH_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [Δθ] at hmul hnn ⊢ <;> linarith
  refine ⟨hf, fun te ti h => ⟨(equation_2_18.2 h).1, ?_⟩⟩
  refine (claim_2_reducedProgram h).1.trans_eq ?_
  refine ((claim_2_reducedProgram hf).2.2 ⟨?_, ?_⟩).symm <;> simp only <;> ring

/-- **p. 52** (Laffont-Martimort). Starting from the first-best output `qH > 0` of the inefficient
type, a small reduction of his output has a zero first-order effect on allocative efficiency, while
the expected rent falls at rate `ν Δθ`: the derivative of the reduced objective at `qH` is
`-ν Δθ < 0`. -/
theorem claim_2_marginal_tradeoff (h : 0 < M.qH) :
    HasDerivAt (fun q => (1 - M.ν) * (M.S q - M.θH * q)) 0 M.qH ∧
      HasDerivAt (fun q => (1 - M.ν) * (M.S q - M.θH * q) - M.ν * M.Δθ * q)
        (-(M.ν * M.Δθ)) M.qH ∧ -(M.ν * M.Δθ) < 0 := by
  have h1 := ((M.surplus.net M.θH).deriv _ h).const_mul (1 - M.ν)
  rw [(equation_2_5 h).1 rfl, sub_self, mul_zero] at h1
  refine ⟨h1, ?_, neg_neg_of_pos (mul_pos M.ν_pos M.Δθ_pos)⟩
  have h2 := h1.sub ((hasDerivAt_id M.qH).const_mul (M.ν * M.Δθ))
  rw [mul_one, zero_sub] at h2
  exact h2

/-- **Section 2.8** (Laffont-Martimort, p. 55). The optimal allocation is incentive Pareto optimal:
no incentive feasible menu gives the principal and both types of agent at least as much, except the
optimal menu itself. -/
theorem claim_2_incentive_pareto {m m' : Menu ℝ} (hm : M.Optimal m) (hf : M.IncentiveFeasible m')
    (hP : M.payoff m ≤ M.payoff m') : m' = m := by
  have : M.Optimal m' := ⟨hf, fun x hx => (hm.2 x hx).trans hP⟩
  rw [proposition_2_1_optimal_iff.1 hm, proposition_2_1_optimal_iff.1 this]

/-- **Section 2.8** (Laffont-Martimort, p. 54). The optimal contract does not maximise the expected
social value of trade when the inefficient first-best output is positive. -/
theorem claim_2_not_profit_max {m : Menu ℝ} (hm : M.Optimal m) (h : 0 < M.qH) :
    M.ν * (M.S m.qe - M.θL * m.qe) + (1 - M.ν) * (M.S m.qi - M.θH * m.qi) <
      M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH) := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  have := (M.surplus.net M.θH).max_strict M.qH_spec M.qSB_nonneg (claim_2_downward.2 h).ne
  have := mul_lt_mul_of_pos_left this M.one_sub_ν_pos
  simp only [sbMenu] at this ⊢
  linarith

/-- **(2.33)** (Laffont-Martimort, p. 56). If consumers equate marginal utility to price,
`p = S'(q)`, then price equals marginal cost for the efficient firm, and for the inefficient firm it
is the virtual marginal cost `θH + ν/(1 - ν) Δθ`, strictly above marginal cost. -/
theorem equation_2_33 {m : Menu ℝ} (hm : M.Optimal m) (h : 0 < m.qi) :
    M.S' m.qe = M.θL ∧ M.S' m.qi = M.θH + M.ν / (1 - M.ν) * M.Δθ ∧ M.θH < M.S' m.qi := by
  obtain rfl := proposition_2_1_optimal_iff.1 hm
  have h0 : 0 < M.qSB := h
  have h1 : M.S' M.qSB = M.cV := equation_2_28 h0
  refine ⟨(equation_2_4 (h0.trans_le qSB_lt_qL.1)).1 rfl, h1, ?_⟩
  simp only [sbMenu]
  rw [h1]; exact M.θH_lt_cV

/-- **Section 2.13.1, renegotiation** (Laffont-Martimort, p. 70). Once the inefficient type has
revealed himself, replacing his contract by the efficient one `(θH qH, qH)` strictly benefits the
principal and leaves that type at zero utility. But if this is anticipated, the efficient type
strictly prefers to announce `θH`: truthful revelation breaks down. -/
theorem claim_2_renegotiation (h : 0 < M.qH) :
    M.S M.sbMenu.qi - M.sbMenu.ti < M.S M.qH - M.θH * M.qH ∧
      M.θH * M.qH - M.θH * M.qH = M.sbMenu.ti - M.θH * M.sbMenu.qi ∧
      M.sbMenu.te - M.θL * M.sbMenu.qe < M.θH * M.qH - M.θL * M.qH := by
  have h1 := (M.surplus.net M.θH).max_strict M.qH_spec M.qSB_nonneg (claim_2_downward.2 h).ne
  have h2 := mul_lt_mul_of_pos_left (claim_2_downward.2 h) M.Δθ_pos
  simp only [sbMenu, Δθ] at h1 h2 ⊢
  exact ⟨h1, by ring, by linarith⟩

/-- **Section 2.13.2, reneging** (Laffont-Martimort, p. 71). If the principal, having learned the
type, replaces the contract by the complete information one of the announced type, he gains
whichever type is announced (weakly for the efficient type), but the efficient type anticipating
this strictly prefers to announce `θH`. -/
theorem claim_2_reneging (h : 0 < M.qH) :
    M.S M.sbMenu.qe - M.sbMenu.te ≤ M.S M.qL - M.θL * M.qL ∧
      M.S M.sbMenu.qi - M.sbMenu.ti < M.S M.qH - M.θH * M.qH ∧
      M.θL * M.qL - M.θL * M.qL < M.θH * M.qH - M.θL * M.qH := by
  refine ⟨?_, (claim_2_renegotiation h).1, ?_⟩
  · have := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
    simp only [sbMenu]; linarith
  · have := mul_pos M.Δθ_pos h
    unfold Δθ at this; linarith

/-- **Bridge to MWG, Section 14.C.** The basic model is the two-type screening program of MWG
(problem (14.C.10)) in which MWG's high-productivity state is the efficient type: the two notions of
optimal contract coincide. -/
theorem optimal_iff_mwg {m : Menu ℝ} : M.Optimal m ↔
    MWG.PrincipalAgent.Screen.IsOpt ⟨M.S, M.S, fun q θ => θ * q, M.θH, M.θL, M.ν, 0⟩
      ⟨m.te, m.qe, m.ti, m.qi⟩ := by
  have hfe : ∀ m : Menu ℝ, M.IncentiveFeasible m ↔
      MWG.PrincipalAgent.Screen.Feas ⟨M.S, M.S, fun q θ => θ * q, M.θH, M.θL, M.ν, 0⟩
        ⟨m.te, m.qe, m.ti, m.qi⟩ := fun m =>
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ => ⟨h1, h2, h6, h5, h3, h4⟩,
      fun ⟨h1, h2, h6, h5, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨(hfe m).1 h1, fun K hK => h2 ⟨K.wH, K.eH, K.wL, K.eL⟩ ((hfe _).2 hK)⟩,
    fun ⟨h1, h2⟩ => ⟨(hfe m).2 h1, fun m' hm' => h2 ⟨m'.te, m'.qe, m'.ti, m'.qi⟩ ((hfe m').1 hm')⟩⟩

end BasicModel

end Incentives.RentExtraction
