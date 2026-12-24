/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.RandomSurplus
import IncentivesRentExtraction.ShutDown

/-!
# The optimal contract with a random surplus, and shut-down (Section 7.2.1, Proposition 7.1)

Laffont and Martimort, pp. 261-262.

* `optimal_quality_iff`, `equation_7_13_7_16`: the optimum among all feasible menus: the outputs of
  pure adverse selection, and the rents `Δθ q̄ + π₀ψ/Δπ` and `π₀ψ/Δπ`;
* menus that may exclude a type, with the excluded type free to pick the other contract:
  `value_exclusion_le`, `serve_iff`;
* `proposition_7_1`: what the model supports. Outputs are those of pure adverse selection, each
  served type gets the additional rent `π₀ψ/Δπ`, and serving both types is optimal less often as
  long as `π₀ψ/Δπ ≤ Δθ q*`;
* `proposition_7_1_printed_false`: allocative distortions need not be greater, and without
  `π₀ψ/Δπ ≤ Δθ q*` moral hazard can even remove the shut-down of the inefficient type;
* `claim_7_shutdown_printed_false`: the displayed condition of p. 262 omits the disutility of effort
  and charges the limited liability rent of both types to the inefficient type.
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

namespace QualityModel

variable (M : QualityModel)

/-- **The optimum among all feasible menus** (Laffont-Martimort, pp. 260-262). A menu is optimal
under (7.1)-(7.10) iff it is feasible, has the outputs of pure adverse selection, and leaves the
rents (7.13) and (7.14). -/
theorem optimal_quality_iff (m : QualityMenu) : M.Optimal m ↔ M.Feasible m ∧
    m.e.q = M.pureAS.qL ∧ m.i.q = M.pureAS.qSB ∧
      m.e.payoff M.B M.θL true = M.pureAS.Δθ * m.i.q + llRent M.B ∧
      m.i.payoff M.B M.θH true = llRent M.B := by
  rw [optimal_iff_rents, Program.optimal_iff (P := M.pureAS.prog) M.pureAS.ν_pos M.pureAS.ν_lt
    M.pureAS.prog_privateValues M.pureAS.prog_dom, BasicModel.prog_virtual_max_iff,
    BasicModel.prog_We_max_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => ?_
  simp only [rents, BasicModel.prog, Menu.program, BasicModel.Δθ]
  constructor <;> intro h <;> linarith

/-- The optimal menu with the minimal payment differential for both types. -/
noncomputable def sbQuality : QualityMenu :=
  M.ofRents ⟨M.pureAS.Δθ * M.pureAS.qSB + llRent M.B, M.pureAS.qL, llRent M.B, M.pureAS.qSB⟩

theorem qSB_le_qL : M.pureAS.qSB ≤ M.pureAS.qL :=
  BasicModel.claim_2_downward.1.trans BasicModel.claim_2_firstBest_order.1

/-- An optimal menu exists. -/
theorem sbQuality_optimal : M.Optimal M.sbQuality := by
  have hd := M.pureAS.Δθ_pos
  have h1 := mul_nonneg hd.le M.pureAS.qSB_nonneg
  have h2 := mul_le_mul_of_nonneg_left M.qSB_le_qL hd.le
  have hf : M.Feasible M.sbQuality := by
    refine M.ofRents_feasible ⟨⟨M.pureAS.qL_nonneg, M.pureAS.qSB_nonneg⟩, ⟨?_, ?_⟩, ?_, le_rfl⟩ <;>
      simp only [BasicModel.prog, Menu.program, BasicModel.Δθ] at h1 h2 ⊢ <;> linarith
  refine (M.optimal_quality_iff _).2 ⟨hf, rfl, rfl, ?_, ?_⟩
  · exact qualityContractOf_payoff ..
  · exact qualityContractOf_payoff ..

/-- **(7.11)-(7.14)** (Laffont-Martimort, p. 261). At every optimal menu the efficient type's
adverse selection constraint and the inefficient type's limited liability constraint (7.10) bind,
the inefficient type receives exactly the minimal payment differential, and the rents are the sums
of the adverse selection rent and the limited liability rent. The other constraints of the full
problem hold because the menu is feasible. -/
theorem equation_7_13_7_14 {m : QualityMenu} (h : M.Optimal m) :
    m.e.payoff M.B M.θL true = m.i.payoff M.B M.θL true ∧
      m.i.tl = M.θH * m.i.q ∧ m.i.th - m.i.tl = M.B.psi / M.B.dp ∧
      m.e.payoff M.B M.θL true = M.pureAS.Δθ * m.i.q + llRent M.B ∧
      m.i.payoff M.B M.θH true = llRent M.B := by
  obtain ⟨hf, -, -, h1, h2⟩ := (M.optimal_quality_iff m).1 h
  obtain ⟨-, ⟨-, g2⟩, -, -, h6⟩ := (M.feasible_iff m).1 hf
  obtain ⟨h3, h4⟩ := quality_rent_eq g2 h6 h2
  refine ⟨?_, h3, by linarith, h1, h2⟩
  rw [h1, ← h2]
  simp only [quality_payoff_true, BasicModel.Δθ, pureAS]
  ring

/-- **(7.15), (7.16)** (Laffont-Martimort, p. 262). First-order conditions at positive outputs; the
efficient type's output is the first best, the inefficient type's is below it. -/
theorem equation_7_15_7_16 {m : QualityMenu} (h : M.Optimal m) :
    (0 < m.e.q → M.B.p1 * M.Sh' m.e.q + (1 - M.B.p1) * M.Sl' m.e.q = M.θL) ∧
      (0 < m.i.q → M.B.p1 * M.Sh' m.i.q + (1 - M.B.p1) * M.Sl' m.i.q =
        M.θH + M.ν / (1 - M.ν) * (M.θH - M.θL)) ∧
      m.i.q ≤ M.pureAS.qH ∧ (0 < M.pureAS.qH → m.i.q < M.pureAS.qH) := by
  obtain ⟨-, h1, h2, -, -⟩ := (M.optimal_quality_iff m).1 h
  refine ⟨fun h0 => (BasicModel.equation_2_4 (M := M.pureAS) h0).1 h1, fun h0 => ?_, ?_, ?_⟩
  · rw [h2] at h0 ⊢
    exact (M.pureAS.surplus.output_iff_foc h0).1 M.pureAS.qSB_spec
  · rw [h2]; exact BasicModel.claim_2_downward.1
  · rw [h2]; exact BasicModel.claim_2_downward.2

/-- **Footnote 6** (Laffont-Martimort, p. 262). Under the Inada condition for one of the two
benefits the output of the inefficient type is positive. -/
theorem footnote_7_6 (h : Inada M.Sh' ∨ Inada M.Sl') : 0 < M.pureAS.qSB := by
  refine BasicModel.qSB_pos_iff.1.2 ?_
  have h1 := M.B.p1_pos
  have h2 : 0 < 1 - M.B.p1 := sub_pos.2 M.B.p1_lt_one
  rcases h with h | h
  · obtain ⟨a, ha, hc⟩ := h.exists_gt (M.pureAS.cV / M.B.p1)
    refine ⟨a, ha, ?_⟩
    rw [div_lt_iff₀ h1] at hc
    have := mul_pos h2 (M.low.pos a ha)
    change M.pureAS.cV < M.B.p1 * M.Sh' a + (1 - M.B.p1) * M.Sl' a
    linarith
  · obtain ⟨a, ha, hc⟩ := h.exists_gt (M.pureAS.cV / (1 - M.B.p1))
    refine ⟨a, ha, ?_⟩
    rw [div_lt_iff₀ h2] at hc
    have := mul_pos h1 (M.high.pos a ha)
    change M.pureAS.cV < M.B.p1 * M.Sh' a + (1 - M.B.p1) * M.Sl' a
    linarith

/-- **p. 261, corrected.** The text says that both types must be given the same payment
differential. That holds for the inefficient type only: when he produces, the efficient type's
limited liability constraint is slack, and there is an optimal menu with a larger differential for
the efficient type. -/
theorem claim_7_same_differential_printed_false (h : 0 < M.pureAS.qSB) :
    ∃ m, M.Optimal m ∧ M.B.psi / M.B.dp < m.e.th - m.e.tl := by
  have hp := M.B.p1_pos
  have hs := M.sbQuality_optimal
  obtain ⟨hf, h1, h2, h3, h4⟩ := (M.optimal_quality_iff _).1 hs
  obtain ⟨hq, ⟨g1, g2⟩, h5, h6, h7⟩ := (M.feasible_iff _).1 hf
  have hA : 0 < M.pureAS.Δθ * M.pureAS.qSB := mul_pos M.pureAS.Δθ_pos h
  set A := M.pureAS.Δθ * M.pureAS.qSB with hAdef
  have hpay : ∀ c : QualityContract, QualityContract.payoff M.B
      ⟨c.th + A * (1 - M.B.p1) / M.B.p1, c.tl - A, c.q⟩ M.θL true = c.payoff M.B M.θL true := by
    intro c
    rw [quality_payoff_true, quality_payoff_true, QualityContract.pay, QualityContract.pay]
    field_simp
    ring
  refine ⟨⟨⟨M.sbQuality.e.th + A * (1 - M.B.p1) / M.B.p1, M.sbQuality.e.tl - A, M.sbQuality.e.q⟩,
    M.sbQuality.i⟩, ?_, ?_⟩
  · have hB : 0 ≤ A * (1 - M.B.p1) / M.B.p1 :=
      div_nonneg (mul_nonneg hA.le (sub_pos.2 M.B.p1_lt_one).le) hp.le
    have htl : M.sbQuality.e.tl - M.θL * M.sbQuality.e.q = A := by
      simp only [sbQuality, ofRents, qualityContractOf]; ring
    refine (M.optimal_quality_iff _).2 ⟨(M.feasible_iff _).2 ⟨hq, ⟨?_, g2⟩, ?_, ?_, h7⟩,
      h1, h2, ?_, h4⟩
    · simp only; linarith
    · simp only [hpay]; exact h5
    · simp only; linarith
    · simp only [hpay]; exact h3
  · have hB : 0 ≤ A * (1 - M.B.p1) / M.B.p1 :=
      div_nonneg (mul_nonneg hA.le (sub_pos.2 M.B.p1_lt_one).le) hp.le
    simp only
    linarith

/-- The principal's payoff at an optimal menu. -/
theorem profit_optimal {m : QualityMenu} (h : M.Optimal m) :
    M.profit m = M.ν * (M.meanS M.pureAS.qL - M.θL * M.pureAS.qL) +
      (1 - M.ν) * (M.meanS M.pureAS.qSB - M.pureAS.cV * M.pureAS.qSB) - llRent M.B - M.B.psi := by
  obtain ⟨-, h1, h2, h3, h4⟩ := (M.optimal_quality_iff m).1 h
  have hν : 1 - M.ν ≠ 0 := (sub_pos.2 M.ν_lt).ne'
  simp only [quality_payoff_true] at h3 h4
  have e1 : m.e.pay M.B = M.pureAS.Δθ * m.i.q + llRent M.B + M.θL * m.e.q + M.B.psi := by linarith
  have e2 : m.i.pay M.B = llRent M.B + M.θH * m.i.q + M.B.psi := by linarith
  simp only [profit, e1, e2, h1, h2, BasicModel.cV, BasicModel.Δθ, pureAS]
  field_simp
  ring

/-! ### Exclusion of a type -/

/-- The payoff from an optional contract; staying out gives zero. -/
def optPayoff (θ : ℝ) (x : Bool) : Option QualityContract → ℝ
  | none => 0
  | some c => c.payoff M.B θ x

/-- The principal's gain from an optional contract carried out with effort. -/
def optGain : Option QualityContract → ℝ
  | none => 0
  | some c => M.meanS c.q - c.pay M.B

/-- The individual constraints on a contract taken by type `θ`: nonnegative output, obedience,
limited liability. -/
def OptAdmissible (θ : ℝ) : Option QualityContract → Prop
  | none => True
  | some c => 0 ≤ c.q ∧ M.B.psi / M.B.dp ≤ c.th - c.tl ∧ 0 ≤ c.tl - θ * c.q

/-- Feasible menus when types may be excluded: every type may take the other type's contract, with
any effort, or stay out. -/
def OptFeasible (ce ci : Option QualityContract) : Prop :=
  (M.OptAdmissible M.θL ce ∧ M.OptAdmissible M.θH ci) ∧
    ((∀ x, M.optPayoff M.θL x ci ≤ M.optPayoff M.θL true ce) ∧
      0 ≤ M.optPayoff M.θL true ce) ∧
    (∀ x, M.optPayoff M.θH x ce ≤ M.optPayoff M.θH true ci) ∧ 0 ≤ M.optPayoff M.θH true ci

/-- The principal's payoff from an optional menu. -/
def optProfit (ce ci : Option QualityContract) : ℝ :=
  M.ν * M.optGain ce + (1 - M.ν) * M.optGain ci

/-- The output of the efficient type when the inefficient one is excluded. It exceeds the first best
when the limited liability rent is larger than `Δθ q*`, because the excluded type must not be
attracted by that rent. -/
noncomputable def qShut : ℝ := max M.pureAS.qL (llRent M.B / M.pureAS.Δθ)

/-- The value of serving both types. -/
noncomputable def valueBoth : ℝ := M.profit M.sbQuality

/-- The value of serving the efficient type only. -/
noncomputable def valueShut : ℝ :=
  M.ν * (M.meanS M.qShut - M.θL * M.qShut - llRent M.B - M.B.psi)

theorem both_feasible_iff (m : QualityMenu) : M.OptFeasible (some m.e) (some m.i) ↔
    M.Feasible m := by
  rw [feasible_iff]
  have e1 : m.i.payoff M.B M.θL true = m.i.payoff M.B M.θH true + M.pureAS.Δθ * m.i.q := by
    simp only [quality_payoff_true, BasicModel.Δθ, pureAS]; ring
  have e2 : m.e.payoff M.B M.θH true = m.e.payoff M.B M.θL true - M.pureAS.Δθ * m.e.q := by
    simp only [quality_payoff_true, BasicModel.Δθ, pureAS]; ring
  simp only [OptFeasible, OptAdmissible, optPayoff]
  constructor
  · rintro ⟨⟨⟨q1, g1, l1⟩, q2, g2, l2⟩, ⟨h1, -⟩, h2, -⟩
    exact ⟨⟨q1, q2⟩, ⟨g1, g2⟩, ⟨e1 ▸ h1 true, e2 ▸ h2 true⟩, l1, l2⟩
  · rintro ⟨⟨q1, q2⟩, ⟨g1, g2⟩, ⟨h1, h2⟩, l1, l2⟩
    have hr := llRent_nonneg M.B
    exact ⟨⟨⟨q1, g1, l1⟩, q2, g2, l2⟩,
      ⟨fun x => (quality_no_joint_deviation g2 _ x).trans (e1 ▸ h1),
        hr.trans (quality_rent_lower g1 l1)⟩,
      fun x => (quality_no_joint_deviation g1 _ x).trans (e2 ▸ h2),
      hr.trans (quality_rent_lower g2 l2)⟩

/-- The menu that serves the efficient type only. -/
noncomputable def shutContract : QualityContract :=
  qualityContractOf M.B M.θL (llRent M.B) M.qShut

theorem shut_feasible : M.OptFeasible (some M.shutContract) none := by
  have hr := llRent_nonneg M.B
  have hd := M.pureAS.Δθ_pos
  have hq : llRent M.B ≤ M.pureAS.Δθ * M.qShut := by
    have h := le_max_right M.pureAS.qL (llRent M.B / M.pureAS.Δθ)
    rw [div_le_iff₀ hd] at h
    simpa [qShut, mul_comm] using h
  have hpay : M.shutContract.payoff M.B M.θL true = llRent M.B := qualityContractOf_payoff ..
  have hpay' : M.shutContract.payoff M.B M.θH true = llRent M.B - M.pureAS.Δθ * M.qShut := by
    rw [← hpay]
    simp only [quality_payoff_true, BasicModel.Δθ, pureAS, shutContract, qualityContractOf]
    ring
  refine ⟨⟨⟨M.pureAS.qL_nonneg.trans (le_max_left _ _), qualityContractOf_gap .., ?_⟩, trivial⟩,
    ⟨fun _ => ?_, ?_⟩, fun x => ?_, le_rfl⟩
  · simp [shutContract, qualityContractOf]
  · simpa [optPayoff, hpay] using hr
  · simpa [optPayoff, hpay] using hr
  · refine (quality_no_joint_deviation (qualityContractOf_gap ..) _ x).trans ?_
    change M.shutContract.payoff M.B M.θH true ≤ 0
    rw [hpay']; linarith

theorem shut_profit : M.optProfit (some M.shutContract) none = M.valueShut := by
  have hpay : M.shutContract.payoff M.B M.θL true = llRent M.B := qualityContractOf_payoff ..
  rw [quality_payoff_true] at hpay
  have : M.shutContract.pay M.B = llRent M.B + M.θL * M.qShut + M.B.psi := by
    have : M.shutContract.q = M.qShut := rfl
    rw [this] at hpay; linarith
  simp only [optProfit, optGain, this, valueShut, mul_zero, add_zero]
  rw [show M.shutContract.q = M.qShut from rfl]
  ring

/-- **The optimum over all menus, exclusion included.** The principal's payoff never exceeds the
largest of: serving both types, serving the efficient type only, and not contracting. All three are
attained (`sbQuality_optimal`, `both_feasible_iff`, `shut_feasible`, `shut_profit`). -/
theorem value_exclusion_le {ce ci : Option QualityContract} (h : M.OptFeasible ce ci) :
    M.optProfit ce ci ≤ max (max M.valueBoth M.valueShut) 0 := by
  have hr := llRent_nonneg M.B
  have hd := M.pureAS.Δθ_pos
  have hψ := M.B.psi_pos
  have hν := M.ν_pos
  have hν1 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  rcases ce with _ | ce <;> rcases ci with _ | ci
  · simp [optProfit, optGain]
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨⟨-, q2, g2, l2⟩, ⟨h1, -⟩, -⟩ := h
    have h3 := h1 true
    have h4 := quality_rent_lower g2 l2
    simp only [optPayoff, quality_payoff_true] at h3
    rw [quality_payoff_true] at h4
    have h5 : M.pureAS.Δθ * ci.q ≤ 0 := by
      simp only [BasicModel.Δθ, pureAS]; nlinarith
    have h6 : ci.q = 0 := le_antisymm (by by_contra hc; nlinarith [mul_pos hd (not_le.1 hc)]) q2
    have h7 : M.meanS 0 = 0 := M.meanS_surplus.zero
    simp only [optProfit, optGain, mul_zero, zero_add, h6, h7] at h4 ⊢
    nlinarith
  · refine le_trans ?_ ((le_max_right M.valueBoth _).trans (le_max_left _ _))
    obtain ⟨⟨⟨q1, g1, l1⟩, -⟩, -, h2, -⟩ := h
    have h3 := h2 true
    have h4 := quality_rent_lower g1 l1
    simp only [optPayoff, quality_payoff_true] at h3
    rw [quality_payoff_true] at h4
    have h5 : llRent M.B / M.pureAS.Δθ ≤ ce.q := by
      rw [div_le_iff₀ hd]; simp only [BasicModel.Δθ, pureAS]; nlinarith
    have hW : M.meanS ce.q - M.θL * ce.q ≤ M.meanS M.qShut - M.θL * M.qShut := by
      rcases le_total (llRent M.B / M.pureAS.Δθ) M.pureAS.qL with hc | hc
      · rw [qShut, max_eq_left hc]
        exact M.pureAS.qL_spec.2 _ q1
      · rw [qShut, max_eq_right hc]
        rcases h5.lt_or_eq with hlt | heq
        · exact ((M.meanS_surplus.net M.θL).lt_of_max_lt M.pureAS.qL_spec hc hlt).le
        · rw [heq]
    simp only [optProfit, optGain, valueShut, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) hν.le
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    exact M.sbQuality_optimal.2 ⟨ce, ci⟩ ((M.both_feasible_iff ⟨ce, ci⟩).1 h)

/-- **The exact shut-down condition** (Laffont-Martimort, p. 262, corrected). Serving both types is
at least as good as serving the efficient type only iff the surplus of the inefficient type, net of
the disutility of effort and of his own limited liability rent, covers the adverse selection rent
of the efficient type, after adding the cost `W(q*) - W(qShut)` of excluding him. -/
theorem serve_iff : M.valueShut ≤ M.valueBoth ↔
    0 ≤ (1 - M.ν) * (M.meanS M.pureAS.qSB - M.θH * M.pureAS.qSB - M.B.psi - llRent M.B) -
      M.ν * (M.pureAS.Δθ * M.pureAS.qSB) +
      M.ν * ((M.meanS M.pureAS.qL - M.θL * M.pureAS.qL) -
        (M.meanS M.qShut - M.θL * M.qShut)) := by
  have hν : 1 - M.ν ≠ 0 := (sub_pos.2 M.ν_lt).ne'
  have e : (1 - M.ν) * (M.meanS M.pureAS.qSB - M.pureAS.cV * M.pureAS.qSB) =
      (1 - M.ν) * (M.meanS M.pureAS.qSB - M.θH * M.pureAS.qSB) -
        M.ν * (M.pureAS.Δθ * M.pureAS.qSB) := by
    simp only [BasicModel.cV, pureAS]
    field_simp
    ring
  rw [valueBoth, M.profit_optimal M.sbQuality_optimal, valueShut, e]
  constructor <;> intro h <;> linarith

/-- The exact condition when the limited liability rent does not exceed `Δθ q*`. -/
theorem serve_iff_small (h : llRent M.B ≤ M.pureAS.Δθ * M.pureAS.qL) :
    M.valueShut ≤ M.valueBoth ↔ M.ν * (M.pureAS.Δθ * M.pureAS.qSB) ≤
      (1 - M.ν) * (M.meanS M.pureAS.qSB - M.θH * M.pureAS.qSB - M.B.psi - llRent M.B) := by
  have hq : M.qShut = M.pureAS.qL :=
    max_eq_left (by rw [div_le_iff₀ M.pureAS.Δθ_pos]; linarith)
  rw [serve_iff, hq]
  constructor <;> intro h <;> linarith

/-- With observable effort (pure adverse selection, each contract costing the principal the
disutility of effort): the value of serving both types minus that of excluding the inefficient. -/
theorem pure_serve_iff (hW : 0 ≤ M.meanS M.pureAS.qL - M.θL * M.pureAS.qL - M.B.psi) :
    IsBest (M.pureAS.ExFeasible 0 M.B.psi) M.pureAS.exPayoff (M.pureAS.exBoth 0 M.B.psi) ↔
      M.ν * (M.pureAS.Δθ * M.pureAS.qSB) ≤
        (1 - M.ν) * (M.meanS M.pureAS.qSB - M.θH * M.pureAS.qSB - M.B.psi) := by
  have hν : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  rw [(BasicModel.equation_2_32 (M := M.pureAS) (U0 := 0) (F := M.B.psi)
    (by simpa using M.B.psi_pos.le) (by rw [zero_add]; exact hW)).2]
  change M.ν / (1 - M.ν) * M.pureAS.Δθ * M.pureAS.qSB + (0 + M.B.psi) ≤
    M.meanS M.pureAS.qSB - M.θH * M.pureAS.qSB ↔ _
  have e : M.ν / (1 - M.ν) * M.pureAS.Δθ * M.pureAS.qSB =
      M.ν * (M.pureAS.Δθ * M.pureAS.qSB) / (1 - M.ν) := by ring
  rw [e, ← le_sub_iff_add_le, div_le_iff₀ hν]
  constructor <;> intro h <;> linarith

/-- **Proposition 7.1** (Laffont-Martimort, p. 262), the precise claim of the model of Section
7.2.1. Compared with pure adverse selection (observable effort), (1) at every optimal menu that
serves both types the outputs are the same; (2) both types get the additional rent `π₀ψ/Δπ`, which
is also exactly what the principal loses; (3) if that rent is at most `Δθ q*`, serving both types is
optimal under moral hazard only if it is optimal without it. -/
theorem proposition_7_1 {m : QualityMenu} (h : M.Optimal m) :
    (m.e.q = M.pureAS.sbMenu.qe ∧ m.i.q = M.pureAS.sbMenu.qi) ∧
      (m.e.payoff M.B M.θL true =
          (M.pureAS.sbMenu.te - M.θL * M.pureAS.sbMenu.qe) + llRent M.B ∧
        m.i.payoff M.B M.θH true =
          (M.pureAS.sbMenu.ti - M.θH * M.pureAS.sbMenu.qi) + llRent M.B) ∧
      M.profit m = M.pureAS.payoff M.pureAS.sbMenu - M.B.psi - llRent M.B ∧
      (llRent M.B ≤ M.pureAS.Δθ * M.pureAS.qL →
        0 ≤ M.meanS M.pureAS.qL - M.θL * M.pureAS.qL - M.B.psi → M.valueShut ≤ M.valueBoth →
        IsBest (M.pureAS.ExFeasible 0 M.B.psi) M.pureAS.exPayoff
          (M.pureAS.exBoth 0 M.B.psi)) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := (M.optimal_quality_iff m).1 h
  obtain ⟨b1, b2⟩ := BasicModel.equation_2_24_25 (BasicModel.sbMenu_optimal (M := M.pureAS))
  have b2' : M.pureAS.sbMenu.ti - M.θH * M.pureAS.sbMenu.qi = 0 := b2
  have b1' : M.pureAS.sbMenu.te - M.θL * M.pureAS.sbMenu.qe = M.pureAS.Δθ * M.pureAS.qSB := b1
  have hν : 1 - M.ν ≠ 0 := (sub_pos.2 M.ν_lt).ne'
  refine ⟨⟨h1, h2⟩, ⟨by rw [h3, b1', h2], by rw [h4, b2', zero_add]⟩, ?_, fun hr hW hs => ?_⟩
  · have e1 : M.pureAS.sbMenu.te = M.pureAS.Δθ * M.pureAS.qSB + M.θL * M.pureAS.qL := by
      have : M.pureAS.sbMenu.qe = M.pureAS.qL := rfl
      rw [this] at b1'; linarith
    have e2 : M.pureAS.sbMenu.ti = M.θH * M.pureAS.qSB := by
      have : M.pureAS.sbMenu.qi = M.pureAS.qSB := rfl
      rw [this] at b2'; linarith
    rw [M.profit_optimal h, BasicModel.payoff, Menu.payoff, e1, e2]
    change _ = M.ν * (M.meanS M.pureAS.qL - _) + (1 - M.ν) * (M.meanS M.pureAS.qSB - _) - _ - _
    simp only [BasicModel.cV, BasicModel.Δθ]
    change _ + (1 - M.ν) * (M.meanS M.pureAS.qSB -
      (M.θH + M.ν / (1 - M.ν) * (M.θH - M.θL)) * M.pureAS.qSB) - _ - _ = _
    simp only [show M.pureAS.θH = M.θH from rfl, show M.pureAS.θL = M.θL from rfl]
    field_simp
    ring
  · rw [M.pure_serve_iff hW]
    have := (M.serve_iff_small hr).1 hs
    have := mul_nonneg (sub_pos.2 M.ν_lt).le (llRent_nonneg M.B)
    linarith

/-! ### Numerical examples -/

/-- A family of examples: `θL = 1`, `θH = 11/10`, `ν = 9/10` and expected benefit `20√q` with
effort, for arbitrary probabilities and disutility of effort. -/
noncomputable def rootExample (B : Binary) : QualityModel where
  Sh := fun q => (21 - B.p1) / 2 * (2 * √q)
  Sh' := fun q => (21 - B.p1) / 2 * (1 / √q)
  Sl := fun q => (20 - B.p1) / 2 * (2 * √q)
  Sl' := fun q => (20 - B.p1) / 2 * (1 / √q)
  B := B
  θL := 1
  θH := 11 / 10
  ν := 9 / 10
  high := surplus_scale sqrtSurplus.1 (by linarith [B.p1_lt_one])
  low := surplus_scale sqrtSurplus.1 (by linarith [B.p1_lt_one])
  better := fun q hq => by have := Real.sqrt_pos.2 hq; nlinarith
  θL_pos := one_pos
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  attain := ⟨400, by norm_num, by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith⟩

theorem rootExample_meanS (B : Binary) (q : ℝ) : (rootExample B).meanS q = 20 * √q := by
  simp only [meanS, rootExample]; ring

theorem rootExample_meanS' (B : Binary) (q : ℝ) : (rootExample B).meanS' q = 10 / √q := by
  simp only [meanS', rootExample]; ring

theorem rootExample_values (B : Binary) : (rootExample B).pureAS.qL = 100 ∧
    (rootExample B).pureAS.qSB = 25 ∧ (rootExample B).pureAS.Δθ = 1 / 10 ∧
      (rootExample B).pureAS.qH = (100 / 11) ^ 2 := by
  have hd : (rootExample B).pureAS.Δθ = 1 / 10 := by
    simp only [BasicModel.Δθ, pureAS, rootExample]; norm_num
  have hc : (rootExample B).pureAS.cV = 2 := by
    simp only [BasicModel.cV, hd]; simp only [pureAS, rootExample]; norm_num
  have hs := (rootExample B).meanS_surplus
  refine ⟨hs.output_eq_of_foc (by norm_num) ?_, ?_, hd, hs.output_eq_of_foc (by positivity) ?_⟩
  · rw [rootExample_meanS', show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change _ = (1 : ℝ); norm_num
  · unfold BasicModel.qSB
    rw [hc]
    refine hs.output_eq_of_foc (by norm_num) ?_
    rw [rootExample_meanS', show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [rootExample_meanS', Real.sqrt_sq (by norm_num)]
    change _ = (11 / 10 : ℝ); norm_num

/-- In the examples the expected benefit at a perfect square. -/
theorem rootExample_sq (B : Binary) {x : ℝ} (hx : 0 ≤ x) :
    (rootExample B).meanS (x ^ 2) = 20 * x := by
  rw [rootExample_meanS, Real.sqrt_sq hx]

/-- The exact condition for serving both types in the examples. -/
theorem rootExample_serve (B : Binary) (h : llRent B ≤ 10) :
    (rootExample B).valueShut ≤ (rootExample B).valueBoth ↔ B.psi + llRent B ≤ 50 := by
  obtain ⟨h1, h2, h3, -⟩ := rootExample_values B
  rw [serve_iff_small _ (by rw [h1, h3]; change llRent B ≤ _; linarith), h2, h3,
    show (25 : ℝ) = 5 ^ 2 by norm_num, rootExample_sq B (by norm_num)]
  change 9 / 10 * _ ≤ (1 - 9 / 10) * (20 * 5 - 11 / 10 * _ - B.psi - llRent B) ↔ _
  constructor <;> intro h <;> linarith

/-- **The displayed condition of p. 262 is not the shut-down condition.** The book requires
`(1 - ν)(E S(q̄) - θ̄ q̄) - ν Δθ q̄ > π₀ψ/Δπ`. In the first example it holds although excluding the
inefficient type is strictly better; in the second it fails although serving him is strictly
better. In both the limited liability rent is below `Δθ q*`. -/
theorem claim_7_shutdown_printed_false :
    (∃ M : QualityModel, llRent M.B ≤ M.pureAS.Δθ * M.pureAS.qL ∧
      0 < (1 - M.ν) * (M.meanS M.pureAS.qSB - M.θH * M.pureAS.qSB) -
        M.ν * (M.pureAS.Δθ * M.pureAS.qSB) - llRent M.B ∧ M.valueBoth < M.valueShut) ∧
    ∃ M : QualityModel, llRent M.B ≤ M.pureAS.Δθ * M.pureAS.qL ∧
      (1 - M.ν) * (M.meanS M.pureAS.qSB - M.θH * M.pureAS.qSB) -
        M.ν * (M.pureAS.Δθ * M.pureAS.qSB) - llRent M.B < 0 ∧ M.valueShut ≤ M.valueBoth := by
  let B1 : Binary := ⟨0, 1 / 2, 60, le_rfl, by norm_num, by norm_num, by norm_num⟩
  let B2 : Binary := ⟨1 / 4, 1 / 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have r1 : llRent B1 = 0 := by simp [llRent, B1]
  have r2 : llRent B2 = 6 := by norm_num [llRent, Binary.dp, B2]
  refine ⟨⟨rootExample B1, ?_, ?_, ?_⟩, ⟨rootExample B2, ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := rootExample_values B1
    rw [h1, h3]; change llRent B1 ≤ _; rw [r1]; norm_num
  · obtain ⟨h1, h2, h3, -⟩ := rootExample_values B1
    rw [h2, h3, show (25 : ℝ) = 5 ^ 2 by norm_num, rootExample_sq B1 (by norm_num)]
    change 0 < (1 - 9 / 10) * (20 * 5 - 11 / 10 * _) - 9 / 10 * _ - llRent B1
    rw [r1]; norm_num
  · rw [← not_le, rootExample_serve B1 (by rw [r1]; norm_num), r1]; norm_num [B1]
  · obtain ⟨h1, h2, h3, -⟩ := rootExample_values B2
    rw [h1, h3]; change llRent B2 ≤ _; rw [r2]; norm_num
  · obtain ⟨h1, h2, h3, -⟩ := rootExample_values B2
    rw [h2, h3, show (25 : ℝ) = 5 ^ 2 by norm_num, rootExample_sq B2 (by norm_num)]
    change (1 - 9 / 10) * (20 * 5 - 11 / 10 * _) - 9 / 10 * _ - llRent B2 < 0
    rw [r2]; norm_num
  · rw [rootExample_serve B2 (by rw [r2]; norm_num), r2]; norm_num [B2]

/-- **Proposition 7.1 as printed is false** (Laffont-Martimort, p. 262). (1) There is a model in
which serving both types is optimal with and without moral hazard, limited liability costs the
principal a positive rent, and yet no output differs from pure adverse selection. (2) There is a
model in which excluding the inefficient type is optimal with observable effort but not under moral
hazard: the limited liability rent of the efficient type would attract the excluded type, so
exclusion would need an output above the first best. -/
theorem proposition_7_1_printed_false :
    (∃ M : QualityModel, 0 < llRent M.B ∧ M.valueShut ≤ M.valueBoth ∧ 0 < M.valueBoth ∧
      IsBest (M.pureAS.ExFeasible 0 M.B.psi) M.pureAS.exPayoff (M.pureAS.exBoth 0 M.B.psi) ∧
      ∀ m, M.Optimal m → m.e.q = M.pureAS.sbMenu.qe ∧ m.i.q = M.pureAS.sbMenu.qi) ∧
    ∃ M : QualityModel, 0 < M.valueBoth ∧ M.valueShut < M.valueBoth ∧
      ¬ IsBest (M.pureAS.ExFeasible 0 M.B.psi) M.pureAS.exPayoff
        (M.pureAS.exBoth 0 M.B.psi) := by
  let B1 : Binary := ⟨1 / 4, 1 / 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let B2 : Binary := ⟨1 / 5, 19 / 20, 54, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have r1 : llRent B1 = 6 := by norm_num [llRent, Binary.dp, B1]
  have r2 : llRent B2 = 72 / 5 := by norm_num [llRent, Binary.dp, B2]
  have W : ∀ B, (rootExample B).meanS (rootExample B).pureAS.qL -
      (rootExample B).θL * (rootExample B).pureAS.qL = 100 := by
    intro B
    rw [(rootExample_values B).1, show (100 : ℝ) = 10 ^ 2 by norm_num,
      rootExample_sq B (by norm_num)]
    change 20 * 10 - (1 : ℝ) * _ = _; norm_num
  have V : ∀ B, (rootExample B).valueBoth = 95 - llRent B - B.psi := by
    intro B
    obtain ⟨-, h2, h3, -⟩ := rootExample_values B
    have hc : (rootExample B).pureAS.cV = 2 := by
      simp only [BasicModel.cV, h3]; simp only [pureAS, rootExample]; norm_num
    rw [valueBoth, profit_optimal _ (sbQuality_optimal _), W, h2, hc,
      show (25 : ℝ) = 5 ^ 2 by norm_num, rootExample_sq B (by norm_num)]
    change 9 / 10 * _ + (1 - 9 / 10) * _ - llRent B - B.psi = _
    ring
  have hs1 : (rootExample B1).valueShut ≤ (rootExample B1).valueBoth :=
    (rootExample_serve B1 (by rw [r1]; norm_num)).2 (by rw [r1]; norm_num [B1])
  refine ⟨⟨rootExample B1, ?_, hs1, ?_, ?_, ?_⟩, ⟨rootExample B2, ?_, ?_, ?_⟩⟩
  · change 0 < llRent B1; rw [r1]; norm_num
  · rw [V, r1]; norm_num [B1]
  · obtain ⟨h1, h2, h3, -⟩ := rootExample_values B1
    refine (proposition_7_1 _ (sbQuality_optimal _)).2.2.2 ?_ ?_ hs1
    · rw [h1, h3]; change llRent B1 ≤ _; rw [r1]; norm_num
    · rw [W]; change (0 : ℝ) ≤ 100 - 6; norm_num
  · exact fun m hm => (proposition_7_1 _ hm).1
  · rw [V, r2]; norm_num [B2]
  · obtain ⟨h1, h2, h3, -⟩ := rootExample_values B2
    have hq : (rootExample B2).qShut = 12 ^ 2 := by
      have : (rootExample B2).B = B2 := rfl
      rw [qShut, h1, h3, this, r2]; norm_num
    rw [V, valueShut, hq, rootExample_sq B2 (by norm_num)]
    change 9 / 10 * (20 * 12 - 1 * 12 ^ 2 - llRent B2 - B2.psi) < _
    rw [r2]; norm_num [B2]
  · rw [pure_serve_iff _ (by rw [W]; change (0 : ℝ) ≤ 100 - 54; norm_num)]
    obtain ⟨h1, h2, h3, -⟩ := rootExample_values B2
    rw [h2, h3, show (25 : ℝ) = 5 ^ 2 by norm_num, rootExample_sq B2 (by norm_num)]
    change ¬ 9 / 10 * _ ≤ (1 - 9 / 10) * (20 * 5 - 11 / 10 * _ - (54 : ℝ))
    norm_num

end QualityModel

end Incentives.MixedModels
