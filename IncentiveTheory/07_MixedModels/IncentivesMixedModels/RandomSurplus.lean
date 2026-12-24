/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OptimalContract
import IncentivesMoralHazard.LimitedLiability

/-!
# Random surplus and screening (Section 7.2.1)

Laffont and Martimort, pp. 258-262. The agent knows his marginal cost before contracting. He then
exerts an effort that raises the probability of a good of high quality. He is risk neutral and
protected by limited liability. A contract for one type is a triple `(t_h, t_l, q)`.

* the constraints (7.1)-(7.10) with every joint deviation (lie and shirk): `QualityMenu.Feasible`;
* the optimum among all feasible menus, (7.11)-(7.16): `optimal_quality_iff`;
* the rents of adverse selection and moral hazard add up.

Departures. `u_l` on p. 261 is `t_l - θ q` (the book prints `t_h`), so the limited liability
constraint that matters for the efficient type is (7.8). The two types need not receive the same
payment differential: only the expected payment of the efficient type is determined.
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

/-- A positive combination of two surplus functions is a surplus function. -/
theorem surplus_combine {S S' T T' : ℝ → ℝ} {a b : ℝ} (h : SurplusFn S S') (k : SurplusFn T T')
    (ha : 0 < a) (hb : 0 < b) :
    SurplusFn (fun q => a * S q + b * T q) (fun q => a * S' q + b * T' q) where
  zero := by simp [h.zero, k.zero]
  cont := (h.cont.const_smul a).add (k.cont.const_smul b)
  deriv := fun q hq => ((h.deriv q hq).const_mul a).add ((k.deriv q hq).const_mul b)
  pos := fun q hq => add_pos (mul_pos ha (h.pos q hq)) (mul_pos hb (k.pos q hq))
  anti := fun _ hx _ hy hxy =>
    add_lt_add (mul_lt_mul_of_pos_left (h.anti hx hy hxy) ha)
      (mul_lt_mul_of_pos_left (k.anti hx hy hxy) hb)

/-- A positive multiple of a surplus function is a surplus function. -/
theorem surplus_scale {S S' : ℝ → ℝ} {a : ℝ} (h : SurplusFn S S') (ha : 0 < a) :
    SurplusFn (fun q => a * S q) (fun q => a * S' q) where
  zero := by simp [h.zero]
  cont := h.cont.const_smul a
  deriv := fun q hq => (h.deriv q hq).const_mul a
  pos := fun q hq => mul_pos ha (h.pos q hq)
  anti := fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (h.anti hx hy hxy) ha

/-- **Section 7.2.1** (Laffont-Martimort, pp. 258-259). The model: the benefit is `Sh q` with
probability `B.p1` when the agent exerts effort and `B.p0` when he does not, and `Sl q` otherwise;
`B.psi` is the disutility of effort. `attain` only says that the efficient type's first-best output
exists. The book's Inada condition is not needed here. -/
structure QualityModel where
  /-- The benefit of a good of high quality. -/
  Sh : ℝ → ℝ
  /-- Its derivative. -/
  Sh' : ℝ → ℝ
  /-- The benefit of a good of low quality. -/
  Sl : ℝ → ℝ
  /-- Its derivative. -/
  Sl' : ℝ → ℝ
  /-- The probabilities of high quality and the disutility of effort. -/
  B : Binary
  /-- The efficient type. -/
  θL : ℝ
  /-- The inefficient type. -/
  θH : ℝ
  /-- The probability of the efficient type. -/
  ν : ℝ
  high : SurplusFn Sh Sh'
  low : SurplusFn Sl Sl'
  better : ∀ q, 0 < q → Sl q < Sh q
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ B.p1 * Sh' b + (1 - B.p1) * Sl' b < θL

/-- A contract for one type: a payment for each quality and an output. -/
structure QualityContract where
  /-- The payment for a good of high quality. -/
  th : ℝ
  /-- The payment for a good of low quality. -/
  tl : ℝ
  /-- The output. -/
  q : ℝ

/-- A direct mechanism: a contract for the efficient and one for the inefficient type. -/
structure QualityMenu where
  /-- The contract of the efficient type. -/
  e : QualityContract
  /-- The contract of the inefficient type. -/
  i : QualityContract

/-- The payoff of an agent with cost `θ` and effort `x` under the contract `c`. -/
def QualityContract.payoff (B : Binary) (c : QualityContract) (θ : ℝ) (x : Bool) : ℝ :=
  B.prob x * c.th + (1 - B.prob x) * c.tl - θ * c.q - B.disutility x

/-- The expected payment when the agent exerts effort. -/
def QualityContract.pay (B : Binary) (c : QualityContract) : ℝ :=
  B.p1 * c.th + (1 - B.p1) * c.tl

/-- The limited liability rent `π₀ψ/Δπ` of pure moral hazard. -/
noncomputable def llRent (B : Binary) : ℝ := B.p0 * B.psi / B.dp

theorem llRent_nonneg (B : Binary) : 0 ≤ llRent B :=
  div_nonneg (mul_nonneg B.p0_nonneg B.psi_pos.le) B.dp_pos.le

theorem llRent_eq (B : Binary) : llRent B = B.p1 * (B.psi / B.dp) - B.psi := by
  have h := B.dp_pos.ne'
  have h1 : B.p1 = B.p0 + B.dp := by simp [Binary.dp]
  rw [llRent, h1]
  field_simp
  ring

/-- The moral hazard constraints (7.2) and (7.4): obedience is a lower bound on the payment
differential, whatever the type. -/
theorem quality_obedient_iff {B : Binary} {c : QualityContract} {θ : ℝ} :
    c.payoff B θ false ≤ c.payoff B θ true ↔ B.psi / B.dp ≤ c.th - c.tl := by
  rw [div_le_iff₀ B.dp_pos]
  simp only [QualityContract.payoff, Binary.prob, Binary.disutility, Binary.dp]
  constructor <;> intro h <;> simp at h ⊢ <;> nlinarith

/-- If a contract induces effort from one type, effort is also the best choice of any type that
picks it. So a lie is never combined with shirking in this model. -/
theorem quality_no_joint_deviation {B : Binary} {c : QualityContract}
    (h : B.psi / B.dp ≤ c.th - c.tl) (θ : ℝ) (x : Bool) :
    c.payoff B θ x ≤ c.payoff B θ true := by
  cases x
  · exact quality_obedient_iff.2 h
  · exact le_rfl

theorem quality_payoff_true {B : Binary} {c : QualityContract} {θ : ℝ} :
    c.payoff B θ true = c.pay B - θ * c.q - B.psi := by
  simp [QualityContract.payoff, QualityContract.pay, Binary.prob, Binary.disutility]

/-- Limited liability and obedience leave every type at least the rent `π₀ψ/Δπ`. -/
theorem quality_rent_lower {B : Binary} {c : QualityContract} {θ : ℝ}
    (h : B.psi / B.dp ≤ c.th - c.tl) (hl : 0 ≤ c.tl - θ * c.q) :
    llRent B ≤ c.payoff B θ true := by
  rw [quality_payoff_true, llRent_eq, QualityContract.pay]
  nlinarith [mul_le_mul_of_nonneg_left h B.p1_pos.le]

/-- The rent is `π₀ψ/Δπ` only with the minimal differential and a binding (7.10). -/
theorem quality_rent_eq {B : Binary} {c : QualityContract} {θ : ℝ}
    (h : B.psi / B.dp ≤ c.th - c.tl) (hl : 0 ≤ c.tl - θ * c.q)
    (he : c.payoff B θ true = llRent B) :
    c.tl = θ * c.q ∧ c.th = θ * c.q + B.psi / B.dp := by
  rw [quality_payoff_true, llRent_eq, QualityContract.pay] at he
  have h1 := B.p1_pos
  have h2 : 0 ≤ B.p1 * (c.th - c.tl - B.psi / B.dp) := mul_nonneg h1.le (by linarith)
  have h3 : c.tl = θ * c.q := by nlinarith
  have h4 : B.p1 * (c.th - c.tl - B.psi / B.dp) = 0 := by nlinarith
  have h5 := (mul_eq_zero.1 h4).resolve_left h1.ne'
  exact ⟨h3, by linarith⟩

/-- The contract with output `q`, the minimal payment differential and rent `U`. -/
noncomputable def qualityContractOf (B : Binary) (θ U q : ℝ) : QualityContract :=
  ⟨θ * q + (U - llRent B) + B.psi / B.dp, θ * q + (U - llRent B), q⟩

theorem qualityContractOf_payoff (B : Binary) (θ U q : ℝ) :
    (qualityContractOf B θ U q).payoff B θ true = U := by
  rw [quality_payoff_true, QualityContract.pay]
  simp only [qualityContractOf, llRent_eq]
  ring

theorem qualityContractOf_gap (B : Binary) (θ U q : ℝ) :
    B.psi / B.dp ≤ (qualityContractOf B θ U q).th - (qualityContractOf B θ U q).tl := by
  simp [qualityContractOf]

namespace QualityModel

variable (M : QualityModel)

/-- The expected benefit when the agent exerts effort. -/
def meanS (q : ℝ) : ℝ := M.B.p1 * M.Sh q + (1 - M.B.p1) * M.Sl q

/-- The expected marginal benefit when the agent exerts effort. -/
def meanS' (q : ℝ) : ℝ := M.B.p1 * M.Sh' q + (1 - M.B.p1) * M.Sl' q

theorem meanS_surplus : SurplusFn M.meanS M.meanS' :=
  surplus_combine M.high M.low M.B.p1_pos (sub_pos.2 M.B.p1_lt_one)

/-- The pure adverse selection model of Chapter 2 with the expected benefit as surplus: effort is
observable. Its outputs `qL`, `qH`, `qSB` are the book's `q*`, `q̄*` and `q̄^SB`. -/
def pureAS : BasicModel where
  S := M.meanS
  S' := M.meanS'
  θL := M.θL
  θH := M.θH
  ν := M.ν
  surplus := M.meanS_surplus
  θL_pos := M.θL_pos
  θ_lt := M.θ_lt
  ν_pos := M.ν_pos
  ν_lt := M.ν_lt
  attain := M.attain

/-- **Constraints (7.1)-(7.10)** (Laffont-Martimort, p. 260). A type compares truth and effort with
every pair (announcement, effort); ex post payments cover the production cost. -/
def Feasible (m : QualityMenu) : Prop :=
  (0 ≤ m.e.q ∧ 0 ≤ m.i.q) ∧
    ((∀ x, m.i.payoff M.B M.θL x ≤ m.e.payoff M.B M.θL true) ∧
      ∀ x, m.e.payoff M.B M.θL x ≤ m.e.payoff M.B M.θL true) ∧
    ((∀ x, m.e.payoff M.B M.θH x ≤ m.i.payoff M.B M.θH true) ∧
      ∀ x, m.i.payoff M.B M.θH x ≤ m.i.payoff M.B M.θH true) ∧
    (0 ≤ m.e.payoff M.B M.θL true ∧ 0 ≤ m.i.payoff M.B M.θH true) ∧
    (0 ≤ m.e.th - M.θL * m.e.q ∧ 0 ≤ m.e.tl - M.θL * m.e.q) ∧
    0 ≤ m.i.th - M.θH * m.i.q ∧ 0 ≤ m.i.tl - M.θH * m.i.q

/-- The principal's expected payoff when both types exert effort. -/
def profit (m : QualityMenu) : ℝ :=
  M.ν * (M.meanS m.e.q - m.e.pay M.B) + (1 - M.ν) * (M.meanS m.i.q - m.i.pay M.B)

/-- An optimal menu: feasible, and at least as good as every feasible menu. -/
def Optimal (m : QualityMenu) : Prop := IsBest M.Feasible M.profit m

/-- Equivalent form of the constraints: only the payment differentials, the two adverse selection
constraints with effort, and the limited liability constraints for low quality matter. -/
theorem feasible_iff (m : QualityMenu) : M.Feasible m ↔
    (0 ≤ m.e.q ∧ 0 ≤ m.i.q) ∧
      (M.B.psi / M.B.dp ≤ m.e.th - m.e.tl ∧ M.B.psi / M.B.dp ≤ m.i.th - m.i.tl) ∧
      (m.i.payoff M.B M.θH true + M.pureAS.Δθ * m.i.q ≤ m.e.payoff M.B M.θL true ∧
        m.e.payoff M.B M.θL true - M.pureAS.Δθ * m.e.q ≤ m.i.payoff M.B M.θH true) ∧
      0 ≤ m.e.tl - M.θL * m.e.q ∧ 0 ≤ m.i.tl - M.θH * m.i.q := by
  have e1 : m.i.payoff M.B M.θL true = m.i.payoff M.B M.θH true + M.pureAS.Δθ * m.i.q := by
    simp only [quality_payoff_true, BasicModel.Δθ, pureAS]; ring
  have e2 : m.e.payoff M.B M.θH true = m.e.payoff M.B M.θL true - M.pureAS.Δθ * m.e.q := by
    simp only [quality_payoff_true, BasicModel.Δθ, pureAS]; ring
  have hx : 0 < M.B.psi / M.B.dp := div_pos M.B.psi_pos M.B.dp_pos
  constructor
  · rintro ⟨hq, ⟨h1, h2⟩, ⟨h3, h4⟩, -, ⟨-, h5⟩, -, h6⟩
    exact ⟨hq, ⟨quality_obedient_iff.1 (h2 false), quality_obedient_iff.1 (h4 false)⟩,
      ⟨e1 ▸ h1 true, e2 ▸ h3 true⟩, h5, h6⟩
  · rintro ⟨hq, ⟨g1, g2⟩, ⟨h1, h2⟩, h5, h6⟩
    have hr := llRent_nonneg M.B
    refine ⟨hq, ⟨fun x => (quality_no_joint_deviation g2 _ x).trans (e1 ▸ h1),
      quality_no_joint_deviation g1 _⟩, ⟨fun x => (quality_no_joint_deviation g1 _ x).trans
        (e2 ▸ h2), quality_no_joint_deviation g2 _⟩,
      ⟨hr.trans (quality_rent_lower g1 h5), hr.trans (quality_rent_lower g2 h6)⟩,
      ⟨by linarith, h5⟩, by linarith, h6⟩

/-- The rents and outputs of a menu. -/
def rents (m : QualityMenu) : RentContract ℝ :=
  ⟨m.e.payoff M.B M.θL true, m.e.q, m.i.payoff M.B M.θH true, m.i.q⟩

/-- A feasible menu gives rents and outputs that are feasible in the pure adverse selection
program in which every type has the reservation utility `π₀ψ/Δπ`. -/
theorem rents_feasible {m : QualityMenu} (h : M.Feasible m) :
    M.pureAS.prog.Feasible (exPost (llRent M.B) (llRent M.B)) (M.rents m) := by
  obtain ⟨hq, ⟨g1, g2⟩, ⟨h1, h2⟩, h5, h6⟩ := (M.feasible_iff m).1 h
  refine ⟨hq, ⟨?_, ?_⟩, quality_rent_lower g1 h5, quality_rent_lower g2 h6⟩
  · simp only [rents, BasicModel.prog, Menu.program, pureAS, BasicModel.Δθ] at h1 ⊢
    linarith
  · simp only [rents, BasicModel.prog, Menu.program, pureAS, BasicModel.Δθ] at h2 ⊢
    linarith

/-- The menu with the minimal payment differentials and given rents and outputs. -/
noncomputable def ofRents (K : RentContract ℝ) : QualityMenu :=
  ⟨qualityContractOf M.B M.θL K.Ue K.qe, qualityContractOf M.B M.θH K.Ui K.qi⟩

theorem rents_ofRents (K : RentContract ℝ) : M.rents (M.ofRents K) = K := by
  simp only [rents, ofRents, qualityContractOf_payoff]
  rfl

theorem ofRents_feasible {K : RentContract ℝ}
    (h : M.pureAS.prog.Feasible (exPost (llRent M.B) (llRent M.B)) K) :
    M.Feasible (M.ofRents K) := by
  obtain ⟨hq, ⟨h1, h2⟩, h3, h4⟩ := h
  refine (M.feasible_iff _).2 ⟨hq, ⟨qualityContractOf_gap .., qualityContractOf_gap ..⟩, ?_, ?_, ?_⟩
  · simp only [ofRents, qualityContractOf_payoff]
    simp only [BasicModel.prog, Menu.program, pureAS] at h1 h2
    simp only [qualityContractOf, BasicModel.Δθ, pureAS]
    constructor <;> linarith
  · simp only [ofRents, qualityContractOf]; linarith
  · simp only [ofRents, qualityContractOf]; linarith

/-- The principal's payoff is the pure adverse selection payoff net of the disutility of effort. -/
theorem profit_eq (m : QualityMenu) :
    M.profit m = M.pureAS.prog.payoff (M.rents m) - M.B.psi := by
  simp only [profit, rents, Program.payoff, BasicModel.prog, Menu.program, quality_payoff_true,
    pureAS]
  ring

/-- An optimal menu is a feasible menu whose rents and outputs solve the pure adverse selection
program with reservation utility `π₀ψ/Δπ`. -/
theorem optimal_iff_rents (m : QualityMenu) : M.Optimal m ↔ M.Feasible m ∧
    M.pureAS.prog.IsOptimal (exPost (llRent M.B) (llRent M.B)) (M.rents m) := by
  constructor
  · rintro ⟨hf, hm⟩
    refine ⟨hf, M.rents_feasible hf, fun K hK => ?_⟩
    have := hm _ (M.ofRents_feasible hK)
    rw [profit_eq, profit_eq, rents_ofRents] at this
    linarith
  · rintro ⟨hf, -, hm⟩
    refine ⟨hf, fun m' hm' => ?_⟩
    have := hm _ (M.rents_feasible hm')
    rw [profit_eq, profit_eq]
    linarith

end QualityModel

end Incentives.MixedModels
