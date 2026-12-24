import IncentivesRentExtraction.OptimalContract
import IncentivesMoralHazard.LimitedLiability
import IncentivesRentExtraction.ShutDown
import IncentivesRentExtraction.RevelationPrinciple
import IncentivesMoralHazard.RiskAversion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import IncentivesMoralHazard.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import IncentivesRentExtraction.BasicModel
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The extended Revelation Principle (Section 7.2.2) and false moral hazard (Section 7.2.4)

Laffont and Martimort, pp. 263-265 and 274. An agent with a type privately chooses a message and an
effort.

* `extended_revelation_principle`: any mechanism, with any best choice of message and effort, is
  replicated by a direct mechanism with a recommended effort, in which every type is truthful and
  obedient, also against joint deviations; types, messages, efforts, outcomes and utilities are
  arbitrary;
* `proposition_7_2`: the book's version, with a probability of high quality `π(θ, e)`;
* `equation_7_21_7_22`: truth and obedience are equivalent to truth for the indirect utility;
* `claim_7_false_moral_hazard`: when the observable `q = Q(θ, e)` determines the effort, the model
  is one of pure adverse selection.
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

variable {Θ Msg A E : Type*}

/-- `mstar θ` and `estar θ` are a best message and effort of type `θ` in the mechanism `g`. -/
def BestMessageEffort (u : Θ → A → E → ℝ) (g : Mechanism Msg A) (mstar : Θ → Msg)
    (estar : Θ → E) : Prop :=
  ∀ θ m x, u θ (g m) x ≤ u θ (g (mstar θ)) (estar θ)

/-- A direct mechanism with recommended efforts is truthful and obedient when no type gains from any
pair of a report and an effort. -/
def TruthfulObedient (u : Θ → A → E → ℝ) (g : DirectMechanism Θ A) (rec : Θ → E) : Prop :=
  ∀ θ θ' x, u θ (g θ') x ≤ u θ (g θ) (rec θ)

/-- Truth and obedience: the agent's best message is his type and his best effort is the
recommended one. -/
theorem truthfulObedient_iff {u : Θ → A → E → ℝ} {g : DirectMechanism Θ A} {rec : Θ → E} :
    TruthfulObedient u g rec ↔ BestMessageEffort u g id rec := Iff.rfl

/-- **The extended Revelation Principle** (Laffont-Martimort, pp. 263-264; Myerson). For any
mechanism and any selection of best messages and efforts, the direct mechanism `g ∘ mstar` with
recommendation `estar` is truthful and obedient, and gives the same outcome and effort type by type.
So the principal's payoff, whatever it depends on, is the same. -/
theorem extended_revelation_principle {u : Θ → A → E → ℝ} {g : Mechanism Msg A} {mstar : Θ → Msg}
    {estar : Θ → E} (h : BestMessageEffort u g mstar estar) :
    TruthfulObedient u (g ∘ mstar) estar ∧
      ∀ (V : Θ → A → E → ℝ) θ,
        V θ ((g ∘ mstar) θ) (estar θ) = V θ (g (mstar θ)) (estar θ) :=
  ⟨fun θ θ' x => h θ (mstar θ') x, fun _ _ => rfl⟩

/-- The agent's payoff with payments `th`, `tl`, output `q`, effort `x` and a probability of high
quality `p θ x` that depends on type and effort. -/
def typedPayoff {T : Set ℝ} (p : T → Bool → ℝ) (ψ : ℝ) (θ : T) (c : QualityContract)
    (x : Bool) : ℝ :=
  p θ x * c.th + (1 - p θ x) * c.tl - θ * c.q - if x then ψ else 0

/-- **Proposition 7.2** (Laffont-Martimort, p. 264), with (7.17)-(7.20). If the messages `mstar θ`
and efforts `estar θ` are best choices in the mechanism `(th, tl, q)`, there is a direct mechanism
with the same payments and outputs, in which no type gains by any combination of a report and an
effort over truth and the recommended effort. -/
theorem proposition_7_2 {T : Set ℝ} {p : T → Bool → ℝ} {ψ : ℝ} {th tl q : Msg → ℝ} {mstar : T → Msg}
    {estar : T → Bool}
    (h : ∀ (θ : T) (m : Msg) (x : Bool),
      p θ (estar θ) * th (mstar θ) + (1 - p θ (estar θ)) * tl (mstar θ) - θ * q (mstar θ) -
          (if estar θ then ψ else 0) ≥
        p θ x * th m + (1 - p θ x) * tl m - θ * q m - if x then ψ else 0) :
    ∃ dh dl dq : T → ℝ,
      (∀ θ, dh θ = th (mstar θ) ∧ dl θ = tl (mstar θ) ∧ dq θ = q (mstar θ)) ∧
      ∀ (θ θ' : T) (x : Bool),
        p θ (estar θ) * dh θ + (1 - p θ (estar θ)) * dl θ - θ * dq θ -
            (if estar θ then ψ else 0) ≥
          p θ x * dh θ' + (1 - p θ x) * dl θ' - θ * dq θ' - if x then ψ else 0 :=
  ⟨th ∘ mstar, tl ∘ mstar, q ∘ mstar, fun _ => ⟨rfl, rfl, rfl⟩,
    (extended_revelation_principle (u := typedPayoff p ψ)
      (g := fun m => ⟨th m, tl m, q m⟩) (mstar := mstar) (estar := estar) h).1⟩

/-- **The indirect utility (7.21)** (Laffont-Martimort, p. 265): the best payoff over the two
efforts. -/
def indirect (u : Θ → A → Bool → ℝ) (θ : Θ) (a : A) : ℝ := max (u θ a false) (u θ a true)

theorem le_indirect (u : Θ → A → Bool → ℝ) (θ : Θ) (a : A) (x : Bool) :
    u θ a x ≤ indirect u θ a := by
  cases x
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **(7.21), (7.22)** (Laffont-Martimort, p. 265). A direct mechanism with recommended efforts is
truthful and obedient iff each recommended effort is a best effort for the truthful type and the
mechanism is truthful for the indirect utility. In particular a mechanism is truthful for the
indirect utility iff some recommendation makes it truthful and obedient. -/
theorem equation_7_21_7_22 {u : Θ → A → Bool → ℝ} {g : DirectMechanism Θ A} :
    (∀ rec, TruthfulObedient u g rec ↔
      (∀ θ, u θ (g θ) (rec θ) = indirect u θ (g θ)) ∧ Truthful (indirect u) g) ∧
    (Truthful (indirect u) g ↔ ∃ rec, TruthfulObedient u g rec) := by
  have key : ∀ rec, TruthfulObedient u g rec ↔
      (∀ θ, u θ (g θ) (rec θ) = indirect u θ (g θ)) ∧ Truthful (indirect u) g := by
    intro rec
    constructor
    · intro h
      have h1 : ∀ θ, u θ (g θ) (rec θ) = indirect u θ (g θ) := fun θ =>
        le_antisymm (le_indirect ..) (max_le (h θ θ false) (h θ θ true))
      exact ⟨h1, fun θ θ' => (max_le (h θ θ' false) (h θ θ' true)).trans_eq (h1 θ)⟩
    · rintro ⟨h1, h2⟩ θ θ' x
      exact (le_indirect u θ (g θ') x).trans ((h2 θ θ').trans_eq (h1 θ).symm)
  refine ⟨key, fun h => ?_, fun ⟨rec, h⟩ => ((key rec).1 h).2⟩
  have hex : ∀ θ, ∃ x, u θ (g θ) x = indirect u θ (g θ) := fun θ => by
    rcases max_choice (u θ (g θ) false) (u θ (g θ) true) with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  choose rec hrec using hex
  exact ⟨rec, (key rec).2 ⟨hrec, h⟩⟩

/-- **False moral hazard** (Laffont-Martimort, p. 274). The observable is `q = Q θ x`, and `Ei θ q`
is the only effort with which type `θ` produces `q`. The agent reports, and must then deliver the
observable `q` attached to his report. Truth together with the only effort that delivers the target
is a best choice among all reports and efforts that deliver the target reported iff the menu is
truthful in the pure adverse selection model with disutility `ψ (Ei θ q)`. -/
theorem claim_7_false_moral_hazard {X : Type*} {Q : Θ → X → ℝ} {Ei : Θ → ℝ → X}
    (hE : ∀ θ x q, Q θ x = q ↔ x = Ei θ q) (ψ : X → ℝ) (t q : Θ → ℝ) :
    (∀ θ θ' x, Q θ x = q θ' → t θ' - ψ x ≤ t θ - ψ (Ei θ (q θ))) ↔
      Truthful (fun θ (a : ℝ × ℝ) => a.1 - ψ (Ei θ a.2)) (fun θ => (t θ, q θ)) := by
  constructor
  · intro h θ θ'
    exact h θ θ' _ ((hE θ _ _).2 rfl)
  · intro h θ θ' x hx
    rw [(hE θ x _).1 hx]
    exact h θ θ'

/-- The two examples of the section satisfy the hypothesis of `claim_7_false_moral_hazard`: the cost
`C = θ - e` and, for a positive type, the income `q = θ e`. -/
theorem claim_7_false_moral_hazard_examples :
    (∀ θ x C : ℝ, θ - x = C ↔ x = θ - C) ∧
      ∀ θ : Set.Ioi (0 : ℝ), ∀ x q : ℝ, (θ : ℝ) * x = q ↔ x = q / θ := by
  refine ⟨fun θ x C => ⟨fun h => by linarith, fun h => by linarith⟩, fun θ x q => ?_⟩
  have : (θ : ℝ) ≠ 0 := (Set.mem_Ioi.1 θ.2).ne'
  rw [eq_div_iff this, mul_comm]

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Insurance with adverse selection and moral hazard: the model (Section 7.2.3)

Laffont and Martimort, pp. 265-272. A monopoly insures agents who differ in their risk and who can
raise the probability of no accident by an effort. In the names, `p0`, `p1` are the low-risk agent's
probabilities of no accident (`π(θ, 0)`, `π(θ, 1)`) and `r0`, `r1` the high-risk agent's.

* contracts, all participation and incentive constraints (7.23)-(7.31) with joint deviations, and
  the same constraints in utility levels (7.33)-(7.37);
* the reduction of the full problem to one variable, the risk `g` borne by the low-risk agent:
  `insurance_lower`, `insurance_feasible`, `insurance_optimal_iff`;
* existence and uniqueness of the optimal menu: `insurance_existsUnique`.

Departures.
* The low-risk agent's adverse selection constraint, which the book leaves out, holds at the
  solution under the condition `π(θ̄, 1) ≤ π(θ, 0)` of p. 270. Without that condition it can fail,
  because the low-risk agent may lie and shirk: see the next module.
* The high-risk agent's participation constraint is not automatically slack: it is the upper bound
  `g ≤ u(w) - u(w - d)`.
-/

namespace Incentives.MixedModels

open Incentives.MoralHazard

/-- **Section 7.2.3** (Laffont-Martimort, pp. 265-267). The insurance model. `gap` is the book's
(7.32), `stake` is (7.27) for the low-risk agent; the high-risk half of (7.27) follows. -/
structure InsuranceModel where
  /-- The utility of wealth. -/
  U : Utility
  /-- Initial wealth. -/
  w : ℝ
  /-- The damage. -/
  d : ℝ
  /-- The disutility of effort. -/
  ψ : ℝ
  /-- The probability of a high-risk agent. -/
  ν : ℝ
  /-- Low risk, no effort: probability of no accident. -/
  p0 : ℝ
  /-- Low risk, effort. -/
  p1 : ℝ
  /-- High risk, no effort. -/
  r0 : ℝ
  /-- High risk, effort. -/
  r1 : ℝ
  riskAverse : U.RiskAverse
  w_mem : w ∈ U.transfers
  wd_mem : w - d ∈ U.transfers
  ψ_pos : 0 < ψ
  ν_pos : 0 < ν
  ν_lt : ν < 1
  r0_nonneg : 0 ≤ r0
  r_lt : r0 < r1
  p_lt : p0 < p1
  risk : r1 < p1
  p1_lt : p1 < 1
  gap : p1 - p0 < r1 - r0
  stake : ψ / (p1 - p0) ≤ U.u w - U.u (w - d)

/-- An insurance contract: the premium paid without an accident and the indemnity after one. -/
structure InsuranceContract where
  /-- The payment `t_n` requested when there is no accident. -/
  tn : ℝ
  /-- The payment `t_a` given after an accident. -/
  ta : ℝ

/-- A direct mechanism: one contract for each risk. -/
structure InsuranceMenu where
  /-- The contract of the high-risk agent. -/
  hi : InsuranceContract
  /-- The contract of the low-risk agent. -/
  lo : InsuranceContract

/-- A menu in ex post utility levels: `hi` and `lo` are the pairs `(u_n, u_a)` of the two risks. -/
structure LevelMenu where
  /-- The utility levels of the high-risk agent without and with an accident. -/
  H : Pair
  /-- The utility levels of the low-risk agent. -/
  L : Pair

/-- `g` minimises `f` on `[a, b]`. -/
def MinOn (f : ℝ → ℝ) (a b g : ℝ) : Prop := g ∈ Set.Icc a b ∧ ∀ y ∈ Set.Icc a b, f g ≤ f y

/-- A strictly convex continuous function has exactly one minimiser on a compact interval. -/
theorem minOn_existsUnique {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hs : StrictConvexOn ℝ (Set.Icc a b) f) :
    ∃! g, MinOn f a b g := by
  obtain ⟨g, hg, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hc
  exact ⟨g, ⟨hg, fun y hy => hm hy⟩, fun g' hg' =>
    hs.eq_of_isMinOn (fun y hy => hg'.2 y hy) hm hg'.1 hg⟩

namespace InsuranceModel

variable (M : InsuranceModel)

/-- The final wealth without and with an accident. -/
def wealth (c : InsuranceContract) : Pair := ⟨M.w - c.tn, M.w - M.d + c.ta⟩

/-- The ex post utility levels of a contract. -/
def levels (c : InsuranceContract) : Pair := (M.wealth c).map M.U.u

/-- The ex post utility levels of a menu. -/
def levelMenu (m : InsuranceMenu) : LevelMenu := ⟨M.levels m.hi, M.levels m.lo⟩

/-- The low-risk agent's probability of no accident. -/
def pLow (e : Bool) : ℝ := if e then M.p1 else M.p0

/-- The high-risk agent's probability of no accident. -/
def pHigh (e : Bool) : ℝ := if e then M.r1 else M.r0

/-- The disutility of effort. -/
def cost (e : Bool) : ℝ := if e then M.ψ else 0

/-- The low-risk agent's utility from utility levels `x` and effort `e`. -/
def vLow (x : Pair) (e : Bool) : ℝ := x.mean (M.pLow e) - M.cost e

/-- The high-risk agent's utility from utility levels `x` and effort `e`. -/
def vHigh (x : Pair) (e : Bool) : ℝ := x.mean (M.pHigh e) - M.cost e

/-- The levels without insurance. -/
def autarky : Pair := ⟨M.U.u M.w, M.U.u (M.w - M.d)⟩

/-- **(7.25)**: the high-risk agent's utility without insurance, at his best effort. -/
def reserveHigh : ℝ := max (M.vHigh M.autarky false) (M.vHigh M.autarky true)

/-- **(7.26)**: the low-risk agent's utility without insurance, at his best effort. -/
def reserveLow : ℝ := max (M.vLow M.autarky false) (M.vLow M.autarky true)

/-- **All the constraints** (7.23)-(7.31) in utility levels: participation of both risks, and for
each risk truth with effort is at least as good as every pair (announcement, effort). -/
def LevelFeasible (x : LevelMenu) : Prop :=
  (x.H.InSet M.U.levels ∧ x.L.InSet M.U.levels) ∧
    (M.reserveHigh ≤ M.vHigh x.H true ∧ M.reserveLow ≤ M.vLow x.L true) ∧
    ((∀ e, M.vHigh x.H e ≤ M.vHigh x.H true) ∧ ∀ e, M.vLow x.L e ≤ M.vLow x.L true) ∧
    (∀ e, M.vHigh x.L e ≤ M.vHigh x.H true) ∧ ∀ e, M.vLow x.H e ≤ M.vLow x.L true

/-- Feasible menus of contracts. -/
def Feasible (m : InsuranceMenu) : Prop :=
  ((M.wealth m.hi).InSet M.U.transfers ∧ (M.wealth m.lo).InSet M.U.transfers) ∧
    M.LevelFeasible (M.levelMenu m)

/-- The insurer's expected profit when both risks exert effort. -/
def profit (m : InsuranceMenu) : ℝ :=
  M.ν * (M.r1 * m.hi.tn - (1 - M.r1) * m.hi.ta) +
    (1 - M.ν) * (M.p1 * m.lo.tn - (1 - M.p1) * m.lo.ta)

/-- An optimal menu does at least as well as every feasible menu. -/
def Optimal (m : InsuranceMenu) : Prop :=
  M.Feasible m ∧ ∀ m', M.Feasible m' → M.profit m' ≤ M.profit m

/-- The expected wealth left to the agents, as a function of utility levels. -/
def levelCost (x : LevelMenu) : ℝ :=
  M.ν * (x.H.map M.U.h).mean M.r1 + (1 - M.ν) * (x.L.map M.U.h).mean M.p1

/-- A menu of utility levels solves the insurer's problem when it is feasible and leaves the least
expected wealth to the agents. -/
def LevelOptimal (x : LevelMenu) : Prop :=
  M.LevelFeasible x ∧ ∀ y, M.LevelFeasible y → M.levelCost x ≤ M.levelCost y

/-- The menu of contracts with given utility levels. -/
def ofLevels (x : LevelMenu) : InsuranceMenu :=
  ⟨⟨M.w - M.U.h x.H.hi, M.U.h x.H.lo - (M.w - M.d)⟩,
    ⟨M.w - M.U.h x.L.hi, M.U.h x.L.lo - (M.w - M.d)⟩⟩

theorem levelMenu_ofLevels {x : LevelMenu} (hH : x.H.InSet M.U.levels)
    (hL : x.L.InSet M.U.levels) : M.levelMenu (M.ofLevels x) = x := by
  obtain ⟨⟨a, b⟩, c, d⟩ := x
  simp only [levelMenu, levels, wealth, ofLevels, Pair.map, sub_sub_cancel, add_sub_cancel]
  rw [M.U.u_h a hH.1, M.U.u_h b hH.2, M.U.u_h c hL.1, M.U.u_h d hL.2]

theorem ofLevels_feasible {x : LevelMenu} (h : M.LevelFeasible x) :
    M.Feasible (M.ofLevels x) := by
  refine ⟨?_, by rw [M.levelMenu_ofLevels h.1.1 h.1.2]; exact h⟩
  simp only [Pair.InSet, wealth, ofLevels, sub_sub_cancel, add_sub_cancel]
  exact ⟨⟨M.U.h_mem _ h.1.1.1, M.U.h_mem _ h.1.1.2⟩, M.U.h_mem _ h.1.2.1, M.U.h_mem _ h.1.2.2⟩

/-- **p. 268, corrected.** The insurer's expected profit is the initial wealth, less the expected
damage, less the expected wealth left to the agents. (In the first display of p. 268 the signs
inside the brackets are wrong; those of problem (P') are right.) -/
theorem profit_eq {m : InsuranceMenu} (h : M.Feasible m) :
    M.profit m = M.w - M.ν * (M.d * (1 - M.r1)) - (1 - M.ν) * (M.d * (1 - M.p1)) -
      M.levelCost (M.levelMenu m) := by
  simp only [profit, levelCost, levelMenu, levels, wealth, Pair.map, Pair.mean]
  have e1 : M.U.h (M.U.u (M.w - m.hi.tn)) = _ := M.U.h_u _ h.1.1.1
  have e2 : M.U.h (M.U.u (M.w - M.d + m.hi.ta)) = _ := M.U.h_u _ h.1.1.2
  have e3 : M.U.h (M.U.u (M.w - m.lo.tn)) = _ := M.U.h_u _ h.1.2.1
  have e4 : M.U.h (M.U.u (M.w - M.d + m.lo.ta)) = _ := M.U.h_u _ h.1.2.2
  rw [e1, e2, e3, e4]
  ring

/-- **The change of variables** (Laffont-Martimort, p. 267): a menu is optimal iff its utility
levels solve the problem in levels. -/
theorem optimal_iff_levels (m : InsuranceMenu) : M.Optimal m ↔
    M.Feasible m ∧ M.LevelOptimal (M.levelMenu m) := by
  constructor
  · rintro ⟨hf, hm⟩
    refine ⟨hf, hf.2, fun y hy => ?_⟩
    have h1 := hm _ (M.ofLevels_feasible hy)
    rw [M.profit_eq hf, M.profit_eq (M.ofLevels_feasible hy),
      M.levelMenu_ofLevels hy.1.1 hy.1.2] at h1
    linarith
  · rintro ⟨hf, -, hm⟩
    refine ⟨hf, fun m' hm' => ?_⟩
    have h1 := hm _ hm'.2
    rw [M.profit_eq hf, M.profit_eq hm']
    linarith

/-! ### Elementary facts -/

theorem dp_pos : 0 < M.p1 - M.p0 := sub_pos.2 M.p_lt

theorem dr_pos : 0 < M.r1 - M.r0 := sub_pos.2 M.r_lt

/-- The low-risk agent is the better risk also without effort: `π(θ̄, 0) < π(θ, 0)`. -/
theorem r0_lt_p0 : M.r0 < M.p0 := by linarith [M.gap, M.risk]

theorem r1_pos : 0 < M.r1 := M.r0_nonneg.trans_lt M.r_lt

theorem p1_pos : 0 < M.p1 := M.r1_pos.trans M.risk

theorem r1_lt : M.r1 < 1 := M.risk.trans M.p1_lt

/-- The least differential of utilities that induces effort from the low-risk agent. -/
noncomputable def kLow : ℝ := M.ψ / (M.p1 - M.p0)

/-- The least differential of utilities that induces effort from the high-risk agent. -/
noncomputable def kHigh : ℝ := M.ψ / (M.r1 - M.r0)

/-- The differential of utilities without insurance, `u(w) - u(w - d)`. -/
def stakeGap : ℝ := M.U.u M.w - M.U.u (M.w - M.d)

theorem kHigh_pos : 0 < M.kHigh := div_pos M.ψ_pos M.dr_pos

/-- **p. 267.** Under (7.32) effort is easier to induce from the high-risk agent. -/
theorem kHigh_lt_kLow : M.kHigh < M.kLow := div_lt_div_of_pos_left M.ψ_pos M.dp_pos M.gap

theorem kLow_pos : 0 < M.kLow := M.kHigh_pos.trans M.kHigh_lt_kLow

theorem kLow_le_stake : M.kLow ≤ M.stakeGap := M.stake

theorem stakeGap_pos : 0 < M.stakeGap := M.kLow_pos.trans_le M.kLow_le_stake

theorem kLow_mul : M.kLow * (M.p1 - M.p0) = M.ψ := div_mul_cancel₀ _ M.dp_pos.ne'

theorem kHigh_mul : M.kHigh * (M.r1 - M.r0) = M.ψ := div_mul_cancel₀ _ M.dr_pos.ne'

/-- **(7.29), (7.36)**: the low-risk agent exerts effort iff the differential is at least
`ψ/Δπ(θ)`. -/
theorem low_effort_iff (x : Pair) : M.vLow x false ≤ M.vLow x true ↔ M.kLow ≤ x.hi - x.lo := by
  rw [kLow, div_le_iff₀ M.dp_pos]
  simp only [vLow, pLow, cost, Pair.mean, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- **(7.28), (7.35)**: the high-risk agent exerts effort iff the differential is at least
`ψ/Δπ(θ̄)`. -/
theorem high_effort_iff (x : Pair) : M.vHigh x false ≤ M.vHigh x true ↔ M.kHigh ≤ x.hi - x.lo := by
  rw [kHigh, div_le_iff₀ M.dr_pos]
  simp only [vHigh, pHigh, cost, Pair.mean, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- **p. 266.** Both risks exert effort without insurance, so (7.25) and (7.26) are the payoffs with
effort; and the low-risk agent's reservation utility is higher. -/
theorem claim_7_reservation : M.reserveHigh = M.vHigh M.autarky true ∧
    M.reserveLow = M.vLow M.autarky true ∧ M.reserveHigh < M.reserveLow := by
  have hg : M.autarky.hi - M.autarky.lo = M.stakeGap := rfl
  have h1 : M.reserveHigh = M.vHigh M.autarky true :=
    max_eq_right ((M.high_effort_iff _).2 (hg ▸ (M.kHigh_lt_kLow.le.trans M.kLow_le_stake)))
  have h2 : M.reserveLow = M.vLow M.autarky true :=
    max_eq_right ((M.low_effort_iff _).2 (hg ▸ M.kLow_le_stake))
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have := mul_pos (sub_pos.2 M.risk) M.stakeGap_pos
  simp only [vHigh, vLow, pHigh, pLow, cost, Pair.mean, ↓reduceIte, stakeGap, autarky] at this ⊢
  nlinarith

/-- The expected utility of consumption of the low-risk agent without insurance, `U₀ + ψ`. -/
def base : ℝ := M.autarky.mean M.p1

theorem base_eq : M.base = M.reserveLow + M.ψ := by
  rw [M.claim_7_reservation.2.1]; simp [vLow, pLow, cost, base]

theorem reserveHigh_eq :
    M.reserveHigh + M.ψ = M.base - (M.p1 - M.r1) * M.stakeGap := by
  rw [M.claim_7_reservation.1]
  simp only [vHigh, pHigh, cost, base, stakeGap, Pair.mean, autarky, ↓reduceIte]
  ring

/-- **(7.39)-(7.42)** (Laffont-Martimort, pp. 272-273). The menu in which the low-risk agent bears
the risk `g`: he gets his reservation utility, the high-risk agent bears the least risk that induces
effort, and he is indifferent between the two contracts. -/
noncomputable def menuAt (g : ℝ) : LevelMenu :=
  ⟨⟨M.base - (M.p1 - M.r1) * g + (1 - M.r1) * M.kHigh, M.base - (M.p1 - M.r1) * g - M.r1 * M.kHigh⟩,
    ⟨M.base + (1 - M.p1) * g, M.base - M.p1 * g⟩⟩

/-- The formulas (7.39)-(7.42) in the book's notation. -/
theorem equation_7_39_7_42 (g : ℝ) :
    (M.menuAt g).L.hi = M.reserveLow + M.ψ + (1 - M.p1) * g ∧
      (M.menuAt g).L.lo = M.reserveLow + M.ψ - M.p1 * g ∧
      (M.menuAt g).H.hi = M.reserveLow + M.ψ + (1 - M.r1) * (M.ψ / (M.r1 - M.r0)) -
        (M.p1 - M.r1) * g ∧
      (M.menuAt g).H.lo = M.reserveLow + M.ψ - M.r1 * (M.ψ / (M.r1 - M.r0)) -
        (M.p1 - M.r1) * g := by
  simp only [menuAt, base_eq, kHigh]
  refine ⟨trivial, trivial, by ring, by ring⟩

theorem menuAt_mean (g : ℝ) : (M.menuAt g).L.mean M.p1 = M.base ∧
    (M.menuAt g).H.mean M.r1 = M.base - (M.p1 - M.r1) * g ∧
    (M.menuAt g).L.mean M.r1 = M.base - (M.p1 - M.r1) * g ∧
    (M.menuAt g).L.hi - (M.menuAt g).L.lo = g ∧
    (M.menuAt g).H.hi - (M.menuAt g).H.lo = M.kHigh := by
  simp only [menuAt, Pair.mean]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- For `g` between `ψ/Δπ(θ)` and `u(w) - u(w - d)` all utility levels lie between those without
insurance; hence they are in the domain. -/
theorem menuAt_between {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    (M.autarky.lo ≤ (M.menuAt g).L.lo ∧ (M.menuAt g).L.lo ≤ (M.menuAt g).L.hi ∧
      (M.menuAt g).L.hi ≤ M.autarky.hi) ∧
    M.autarky.lo ≤ (M.menuAt g).H.lo ∧ (M.menuAt g).H.lo ≤ (M.menuAt g).H.hi ∧
      (M.menuAt g).H.hi ≤ (M.menuAt g).L.hi := by
  have hp := M.p1_pos
  have hr := M.r1_pos
  have hp1 : 0 < 1 - M.p1 := sub_pos.2 M.p1_lt
  have hr1 : 0 < 1 - M.r1 := sub_pos.2 M.r1_lt
  have hk := M.kHigh_pos
  have hkk : M.kHigh ≤ g := M.kHigh_lt_kLow.le.trans h1
  have hpr := sub_pos.2 M.risk
  have hb : M.base = M.autarky.lo + M.p1 * M.stakeGap ∧
      M.base = M.autarky.hi - (1 - M.p1) * M.stakeGap := by
    simp only [base, stakeGap, Pair.mean, autarky]; constructor <;> ring
  have e1 := mul_le_mul_of_nonneg_left h2 hp.le
  have e2 := mul_le_mul_of_nonneg_left h2 hp1.le
  have e3 := mul_le_mul_of_nonneg_left hkk hr.le
  have e4 := mul_le_mul_of_nonneg_left hkk hr1.le
  have e5 := mul_le_mul_of_nonneg_left h2 hpr.le
  have e6 := mul_le_mul_of_nonneg_left (hkk.trans h2) hr.le
  simp only [menuAt]
  refine ⟨⟨by linarith [hb.1], by linarith, by linarith [hb.2]⟩, ?_, by linarith, by linarith⟩
  linarith [hb.1]

theorem autarky_mem : M.autarky.InSet M.U.levels := ⟨M.U.u_mem _ M.w_mem, M.U.u_mem _ M.wd_mem⟩

theorem menuAt_mem {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    (M.menuAt g).H.InSet M.U.levels ∧ (M.menuAt g).L.InSet M.U.levels := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := M.menuAt_between h1 h2
  have hm := M.autarky_mem
  have key : ∀ v, M.autarky.lo ≤ v → v ≤ M.autarky.hi → v ∈ M.U.levels :=
    fun v h h' => M.U.mem_of_between hm.2 hm.1 h h'
  exact ⟨⟨key _ (b1.trans b2) (b3.trans a3), key _ b1 (b2.trans (b3.trans a3))⟩,
    key _ (a1.trans a2) a3, key _ a1 (a2.trans a3)⟩

/-- **Feasibility of the menus (7.39)-(7.42) in the full problem.** For
`ψ/Δπ(θ) ≤ g ≤ u(w) - u(w - d)` the menu satisfies every constraint, joint deviations included,
provided
`(π(θ, 0) - π(θ̄, 1)) ψ/Δπ(θ̄) + ψ ≤ (π(θ, 1) - π(θ̄, 1)) g`, which is the statement that the
low-risk agent does not gain by lying and shirking. -/
theorem insurance_feasible_iff {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    M.LevelFeasible (M.menuAt g) ↔
      M.ψ + (M.p0 - M.r1) * M.kHigh ≤ (M.p1 - M.r1) * g := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := M.menuAt_mean g
  have hs := mul_le_mul_of_nonneg_left h2 (sub_pos.2 M.risk).le
  have e : (M.menuAt g).H.mean M.p0 = M.base - (M.p1 - M.r1) * g + (M.p0 - M.r1) * M.kHigh := by
    rw [← m5, ← m2]; simp only [Pair.mean]; ring
  have e' : (M.menuAt g).H.mean M.p1 = M.base - (M.p1 - M.r1) * g + (M.p1 - M.r1) * M.kHigh := by
    rw [← m5, ← m2]; simp only [Pair.mean]; ring
  constructor
  · rintro ⟨-, -, -, -, h⟩
    have := h false
    simp only [vLow, pLow, cost, ↓reduceIte, Bool.false_eq_true, m1, e] at this
    linarith
  · intro h
    have hL := (M.low_effort_iff (M.menuAt g).L).2 (by rw [m4]; exact h1)
    have hH := (M.high_effort_iff (M.menuAt g).H).2 (by rw [m5])
    have hHL := (M.high_effort_iff (M.menuAt g).L).2
      (by rw [m4]; exact M.kHigh_lt_kLow.le.trans h1)
    have htr : M.vHigh (M.menuAt g).L true = M.vHigh (M.menuAt g).H true := by
      simp only [vHigh, pHigh, ↓reduceIte, m2, m3]
    refine ⟨M.menuAt_mem h1 h2, ⟨?_, ?_⟩, ⟨Bool.forall_bool.2 ⟨hH, le_rfl⟩,
      Bool.forall_bool.2 ⟨hL, le_rfl⟩⟩, Bool.forall_bool.2 ⟨hHL.trans htr.le, htr.le⟩,
      Bool.forall_bool.2 ⟨?_, ?_⟩⟩
    · have := M.reserveHigh_eq
      simp only [vHigh, pHigh, cost, ↓reduceIte, m2]
      linarith
    · have := M.base_eq
      simp only [vLow, pLow, cost, ↓reduceIte, m1]
      linarith
    · simp only [vLow, pLow, cost, ↓reduceIte, Bool.false_eq_true, m1, e]
      linarith
    · have := mul_le_mul_of_nonneg_left (M.kHigh_lt_kLow.le.trans h1) (sub_pos.2 M.risk).le
      simp only [vLow, pLow, cost, ↓reduceIte, m1, e']
      linarith

/-- **The omitted constraint (7.31)** holds at all the menus (7.39)-(7.42) when
`π(θ̄, 1) ≤ π(θ, 0)`, the condition of p. 270. -/
theorem insurance_feasible (hsc : M.r1 ≤ M.p0) {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    M.LevelFeasible (M.menuAt g) := by
  refine (M.insurance_feasible_iff h1 h2).2 ?_
  have e1 := M.kLow_mul
  have e2 := mul_le_mul_of_nonneg_left M.kHigh_lt_kLow.le (sub_nonneg.2 hsc)
  have e3 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 M.risk).le
  nlinarith

/-- The expected wealth left to the agents by the menu (7.39)-(7.42). -/
noncomputable def riskCost (g : ℝ) : ℝ := M.levelCost (M.menuAt g)

/-- The cheapest way to leave a mean utility of at least `m` and a differential of at least `g > 0`:
the pair with exactly this mean and differential. -/
theorem cheapest_pair {U : Utility} (hU : U.RiskAverse) {p m g : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hg : 0 < g) (hb : (⟨m + (1 - p) * g, m - p * g⟩ : Pair).InSet U.levels) {v : Pair}
    (hv : v.InSet U.levels) (h1 : g ≤ v.hi - v.lo) (h2 : m ≤ v.mean p) :
    ((⟨m + (1 - p) * g, m - p * g⟩ : Pair).map U.h).mean p ≤ (v.map U.h).mean p ∧
      ((v.map U.h).mean p ≤ ((⟨m + (1 - p) * g, m - p * g⟩ : Pair).map U.h).mean p →
        v = ⟨m + (1 - p) * g, m - p * g⟩) := by
  let B : Binary := ⟨0, p, p * g, le_rfl, hp0, hp1, mul_pos hp0 hg⟩
  have hd : B.psi / B.dp = g := by
    change p * g / (p - 0) = g
    rw [sub_zero, mul_div_cancel_left₀ _ hp0.ne']
  have hbind : B.binding (m - p * g) = ⟨m + (1 - p) * g, m - p * g⟩ := by
    simp only [Binary.binding, hd]
    change (⟨m - p * g + p * g + (1 - p) * g, m - p * g + p * g - p * g⟩ : Pair) = _
    congr 1 <;> ring
  have hf : B.LevelFeasible U (m - p * g) v := by
    refine ⟨hv, B.level_ic_iff.2 (hd.symm ▸ h1), ?_⟩
    change m - p * g ≤ v.mean p - p * g
    linarith
  have h := Binary.binding_cheapest (B := B) (U := U) (U0 := m - p * g) (by rw [hbind]; exact hb) hf
  have hc : B.secondBestCost U (m - p * g) =
      ((⟨m + (1 - p) * g, m - p * g⟩ : Pair).map U.h).mean p := by
    rw [B.secondBestCost_eq, Binary.bindingContract, hbind]
  rw [hc, hbind] at h
  exact ⟨h.1, h.2 hU⟩

/-- The constraints of the reduced problem (P') of p. 268, (7.34)-(7.37), with the high-risk agent's
participation constraint (7.25). The low-risk agent's adverse selection constraint is left out. -/
def ReducedFeasible (x : LevelMenu) : Prop :=
  (x.H.InSet M.U.levels ∧ x.L.InSet M.U.levels) ∧
    (M.reserveHigh ≤ M.vHigh x.H true ∧ M.reserveLow ≤ M.vLow x.L true) ∧
    (M.kHigh ≤ x.H.hi - x.H.lo ∧ M.kLow ≤ x.L.hi - x.L.lo) ∧
    x.L.mean M.r1 ≤ x.H.mean M.r1

/-- **(7.33)-(7.37)** (Laffont-Martimort, pp. 267-268). The full constraints imply the reduced ones.
By (7.32) the high-risk agent exerts effort also when he takes the other contract, so (7.30) is
exactly (7.34): the full constraints are the reduced ones and the low-risk agent's constraint
(7.31). -/
theorem equation_7_33_7_37 (x : LevelMenu) : M.LevelFeasible x ↔
    M.ReducedFeasible x ∧ ∀ e, M.vLow x.H e ≤ M.vLow x.L true := by
  have key : M.vHigh x.L true ≤ M.vHigh x.H true ↔ x.L.mean M.r1 ≤ x.H.mean M.r1 := by
    simp only [vHigh, pHigh, cost, ↓reduceIte]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨m, p, ⟨eH, eL⟩, iH, iL⟩
    exact ⟨⟨m, p, ⟨(M.high_effort_iff _).1 (eH false), (M.low_effort_iff _).1 (eL false)⟩,
      key.1 (iH true)⟩, iL⟩
  · rintro ⟨⟨m, p, ⟨gH, gL⟩, i⟩, iL⟩
    have h1 := (M.high_effort_iff x.L).2 (M.kHigh_lt_kLow.le.trans gL)
    exact ⟨m, p, ⟨Bool.forall_bool.2 ⟨(M.high_effort_iff _).2 gH, le_rfl⟩,
      Bool.forall_bool.2 ⟨(M.low_effort_iff _).2 gL, le_rfl⟩⟩,
      Bool.forall_bool.2 ⟨h1.trans (key.2 i), key.2 i⟩, iL⟩

/-- The menus (7.39)-(7.42) satisfy the reduced constraints. -/
theorem menuAt_reduced {g : ℝ} (h1 : M.kLow ≤ g) (h2 : g ≤ M.stakeGap) :
    M.ReducedFeasible (M.menuAt g) := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := M.menuAt_mean g
  have hs := mul_le_mul_of_nonneg_left h2 (sub_pos.2 M.risk).le
  have hr := M.reserveHigh_eq
  have hb := M.base_eq
  refine ⟨M.menuAt_mem h1 h2, ⟨?_, ?_⟩, ⟨m5.ge, by rw [m4]; exact h1⟩, by rw [m2, m3]⟩
  · simp only [vHigh, pHigh, cost, ↓reduceIte, m2]; linarith
  · simp only [vLow, pLow, cost, ↓reduceIte, m1]; linarith

/-- **The lower bound.** Every menu that satisfies the reduced constraints costs at least as much as
one of the menus (7.39)-(7.42) with `ψ/Δπ(θ) ≤ g ≤ u(w) - u(w - d)`, and strictly more unless it is
that menu. -/
theorem insurance_lower {x : LevelMenu} (hx : M.ReducedFeasible x) :
    ∃ g, M.kLow ≤ g ∧ g ≤ M.stakeGap ∧ M.riskCost g ≤ M.levelCost x ∧
      (M.levelCost x ≤ M.riskCost g → x = M.menuAt g) := by
  obtain ⟨⟨mH, mL⟩, ⟨pH, pL⟩, ⟨gH, gL⟩, hIH⟩ := hx
  have hpr := sub_pos.2 M.risk
  set y := x.L.hi - x.L.lo with hy
  have h1 : M.kLow ≤ min y M.stakeGap := le_min gL M.kLow_le_stake
  have h2 : min y M.stakeGap ≤ M.stakeGap := min_le_right _ _
  have hb := M.menuAt_mem h1 h2
  have hmL : M.base ≤ x.L.mean M.p1 := by
    have := M.base_eq
    simp only [vLow, pLow, cost, ↓reduceIte] at pL
    linarith
  have hrL : x.L.mean M.r1 = x.L.mean M.p1 - (M.p1 - M.r1) * y := by
    rw [hy]; simp only [Pair.mean]; ring
  have hmH : M.base - (M.p1 - M.r1) * min y M.stakeGap ≤ x.H.mean M.r1 := by
    have h3 := M.reserveHigh_eq
    simp only [vHigh, pHigh, cost, ↓reduceIte] at pH
    rcases le_total y M.stakeGap with hc | hc
    · rw [min_eq_left hc]; linarith
    · rw [min_eq_right hc]; linarith
  obtain ⟨cH, uH⟩ := cheapest_pair M.riskAverse M.r1_pos M.r1_lt M.kHigh_pos hb.1 mH gH hmH
  obtain ⟨cL, uL⟩ := cheapest_pair M.riskAverse M.p1_pos M.p1_lt (M.kLow_pos.trans_le h1) hb.2 mL
    (min_le_left _ _) hmL
  have hν := M.ν_pos
  have hν1 := sub_pos.2 M.ν_lt
  have cH' := mul_le_mul_of_nonneg_left cH hν.le
  have cL' := mul_le_mul_of_nonneg_left cL hν1.le
  refine ⟨min y M.stakeGap, h1, h2, add_le_add cH' cL', fun hle => ?_⟩
  have hle' : M.ν * (x.H.map M.U.h).mean M.r1 + (1 - M.ν) * (x.L.map M.U.h).mean M.p1 ≤
    M.ν * ((M.menuAt (min y M.stakeGap)).H.map M.U.h).mean M.r1 +
      (1 - M.ν) * ((M.menuAt (min y M.stakeGap)).L.map M.U.h).mean M.p1 := hle
  have h5 := uH (le_of_mul_le_mul_left (by
    change _ ≤ M.ν * ((M.menuAt (min y M.stakeGap)).H.map M.U.h).mean M.r1
    have : (1 - M.ν) * ((M.menuAt (min y M.stakeGap)).L.map M.U.h).mean M.p1 ≤ _ := cL'
    linarith) hν)
  have h6 := uL (le_of_mul_le_mul_left (by
    change _ ≤ (1 - M.ν) * ((M.menuAt (min y M.stakeGap)).L.map M.U.h).mean M.p1
    have : M.ν * ((M.menuAt (min y M.stakeGap)).H.map M.U.h).mean M.r1 ≤ _ := cH'
    linarith) hν1)
  obtain ⟨H, L⟩ := x
  exact congrArg₂ LevelMenu.mk h5 h6

/-- **The full problem is the one-variable problem** (Laffont-Martimort, p. 273). If
`π(θ̄, 1) ≤ π(θ, 0)`, a menu is optimal among all feasible menus iff it is the menu (7.39)-(7.42)
for a `g` that minimises the cost on `[ψ/Δπ(θ), u(w) - u(w - d)]`. The upper bound, absent from the
book, is the high-risk agent's participation constraint. -/
theorem insurance_optimal_iff (hsc : M.r1 ≤ M.p0) (x : LevelMenu) : M.LevelOptimal x ↔
    ∃ g, MinOn M.riskCost M.kLow M.stakeGap g ∧ x = M.menuAt g := by
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨g, h1, h2, -, h4⟩ := M.insurance_lower ((M.equation_7_33_7_37 _).1 hf).1
    have hg := h4 (hm _ (M.insurance_feasible hsc h1 h2))
    refine ⟨g, ⟨⟨h1, h2⟩, fun y hy => ?_⟩, hg⟩
    have := hm _ (M.insurance_feasible hsc hy.1 hy.2)
    rwa [hg] at this
  · rintro ⟨g, ⟨⟨h1, h2⟩, hm⟩, rfl⟩
    refine ⟨M.insurance_feasible hsc h1 h2, fun y hy => ?_⟩
    obtain ⟨g', h1', h2', h3, -⟩ := M.insurance_lower ((M.equation_7_33_7_37 _).1 hy).1
    exact (hm g' ⟨h1', h2'⟩).trans h3

/-- The solutions of the reduced problem (P'), for all parameters: the menus (7.39)-(7.42) at the
minimiser of the cost. -/
theorem reduced_optimal_iff (x : LevelMenu) :
    (M.ReducedFeasible x ∧ ∀ y, M.ReducedFeasible y → M.levelCost x ≤ M.levelCost y) ↔
      ∃ g, MinOn M.riskCost M.kLow M.stakeGap g ∧ x = M.menuAt g := by
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨g, h1, h2, -, h4⟩ := M.insurance_lower hf
    have hg := h4 (hm _ (M.menuAt_reduced h1 h2))
    refine ⟨g, ⟨⟨h1, h2⟩, fun y hy => ?_⟩, hg⟩
    have := hm _ (M.menuAt_reduced hy.1 hy.2)
    rwa [hg] at this
  · rintro ⟨g, ⟨⟨h1, h2⟩, hm⟩, rfl⟩
    refine ⟨M.menuAt_reduced h1 h2, fun y hy => ?_⟩
    obtain ⟨g', h1', h2', h3, -⟩ := M.insurance_lower hy
    exact (hm g' ⟨h1', h2'⟩).trans h3

/-! ### Existence and uniqueness -/

/-- The expected wealth `p h(m + (1-p) g) + (1-p) h(m - p g)` is strictly convex along two affine
functions of `g`, one of which is not constant. -/
theorem riskCost_strictConvex : StrictConvexOn ℝ (Set.Icc M.kLow M.stakeGap) M.riskCost := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have mx := M.menuAt_mem hx.1 hx.2
  have my := M.menuAt_mem hy.1 hy.2
  have hh := M.U.h_convex
  have hν := M.ν_pos
  have hν1 := sub_pos.2 M.ν_lt
  have hp := M.p1_pos
  have hp1 := sub_pos.2 M.p1_lt
  have hr := M.r1_pos
  have hr1 := sub_pos.2 M.r1_lt
  have c1 := hh.2 mx.1.1 my.1.1 ha.le hb.le hab
  have c2 := hh.2 mx.1.2 my.1.2 ha.le hb.le hab
  have c3 := M.riskAverse.2 mx.2.1 my.2.1 (by
    simp only [menuAt]; intro h; exact hxy (mul_left_cancel₀ hp1.ne' (by linarith))) ha hb hab
  have c4 := hh.2 mx.2.2 my.2.2 ha.le hb.le hab
  have hb' : b = 1 - a := by linarith
  have e1 : a • (M.menuAt x).H.hi + b • (M.menuAt y).H.hi = (M.menuAt (a • x + b • y)).H.hi := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  have e2 : a • (M.menuAt x).H.lo + b • (M.menuAt y).H.lo = (M.menuAt (a • x + b • y)).H.lo := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  have e3 : a • (M.menuAt x).L.hi + b • (M.menuAt y).L.hi = (M.menuAt (a • x + b • y)).L.hi := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  have e4 : a • (M.menuAt x).L.lo + b • (M.menuAt y).L.lo = (M.menuAt (a • x + b • y)).L.lo := by
    simp only [menuAt, smul_eq_mul, hb']; ring
  rw [e1] at c1
  rw [e2] at c2
  rw [e3] at c3
  rw [e4] at c4
  simp only [riskCost, levelCost, Pair.map, Pair.mean, smul_eq_mul] at c1 c2 c3 c4 ⊢
  have d1 := mul_le_mul_of_nonneg_left c1 (mul_pos hν hr).le
  have d2 := mul_le_mul_of_nonneg_left c2 (mul_pos hν hr1).le
  have d3 := mul_lt_mul_of_pos_left c3 (mul_pos hν1 hp)
  have d4 := mul_le_mul_of_nonneg_left c4 (mul_pos hν1 hp1).le
  linarith

theorem riskCost_continuousOn : ContinuousOn M.riskCost (Set.Icc M.kLow M.stakeGap) := by
  have hc := M.U.h_continuousOn
  have key : ∀ f : ℝ → ℝ, Continuous f → (∀ g ∈ Set.Icc M.kLow M.stakeGap, f g ∈ M.U.levels) →
      ContinuousOn (fun g => M.U.h (f g)) (Set.Icc M.kLow M.stakeGap) :=
    fun f hf hm => hc.comp hf.continuousOn hm
  have k1 := key (fun g => (M.menuAt g).H.hi) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).1.1
  have k2 := key (fun g => (M.menuAt g).H.lo) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).1.2
  have k3 := key (fun g => (M.menuAt g).L.hi) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).2.1
  have k4 := key (fun g => (M.menuAt g).L.lo) (by simp only [menuAt]; fun_prop)
    fun g hg => (M.menuAt_mem hg.1 hg.2).2.2
  exact ((((k1.const_smul M.r1).add (k2.const_smul (1 - M.r1))).const_smul M.ν).add
    (((k3.const_smul M.p1).add (k4.const_smul (1 - M.p1))).const_smul (1 - M.ν)))

/-- The risk `Δu^SB` borne by the low-risk agent exists and is unique. No concavity assumption is
needed: the insurer's objective is always strictly concave in the risk. -/
theorem risk_existsUnique : ∃! g, MinOn M.riskCost M.kLow M.stakeGap g :=
  minOn_existsUnique M.kLow_le_stake M.riskCost_continuousOn M.riskCost_strictConvex

/-- **Existence and uniqueness of the optimal menu of insurance contracts** among all feasible
menus, when `π(θ̄, 1) ≤ π(θ, 0)`. -/
theorem insurance_existsUnique (hsc : M.r1 ≤ M.p0) : ∃! m, M.Optimal m := by
  obtain ⟨g, hg, huniq⟩ := M.risk_existsUnique
  have hx : M.LevelOptimal (M.menuAt g) := (M.insurance_optimal_iff hsc _).2 ⟨g, hg, rfl⟩
  have hf := M.ofLevels_feasible hx.1
  refine ⟨M.ofLevels (M.menuAt g), (M.optimal_iff_levels _).2 ⟨hf, ?_⟩, fun m hm => ?_⟩
  · rw [M.levelMenu_ofLevels hx.1.1.1 hx.1.1.2]; exact hx
  · obtain ⟨hf', ho⟩ := (M.optimal_iff_levels _).1 hm
    obtain ⟨g', hg', he⟩ := (M.insurance_optimal_iff hsc _).1 ho
    rw [huniq g' hg'] at he
    rw [← he]
    have e1 : M.U.h (M.U.u (M.w - m.hi.tn)) = _ := M.U.h_u _ hf'.1.1.1
    have e2 : M.U.h (M.U.u (M.w - M.d + m.hi.ta)) = _ := M.U.h_u _ hf'.1.1.2
    have e3 : M.U.h (M.U.u (M.w - m.lo.tn)) = _ := M.U.h_u _ hf'.1.2.1
    have e4 : M.U.h (M.U.u (M.w - M.d + m.lo.ta)) = _ := M.U.h_u _ hf'.1.2.2
    obtain ⟨⟨a, b⟩, c, d⟩ := m
    simp only [ofLevels, levelMenu, levels, wealth, Pair.map] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
    simp

end InsuranceModel

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Insurance with adverse selection and moral hazard: the optimum (Section 7.2.3)

Laffont and Martimort, pp. 268-274. The marginal cost of utility is `dh`, the derivative of the
inverse utility `h`.

* the first-order condition (7.44) and the exact conditions under which the constraint (7.43) and
  the high-risk agent's participation constraint are slack: `equation_7_44`,
  `equation_7_43_slack_iff`, `participation_slack_iff`; (7.45) is sufficient: `equation_7_45`;
* the pure moral hazard contracts and (7.38);
* pure adverse selection (effort verifiable) solved among all its feasible menus, (7.47);
* the comparison of the risk borne by the low-risk agent: `claim_7_more_risk`.

Corrections. The counterexamples are in `InsuranceExamples`.
* `Δu^SB > Δu^AS` needs `h'` strictly convex. With `u = √`, `h'` is affine and the two risks can be
  equal (`claim_7_more_risk_printed_false`).
* The high-risk agent's participation constraint can bind (`participation_slack_printed_false`).
* Without `π(θ̄, 1) ≤ π(θ, 0)` the solution of the reduced problem can violate the omitted
  constraint (7.31): the low-risk agent lies and shirks (`claim_7_joint_deviation`).
-/

namespace Incentives.MixedModels

open Incentives.MoralHazard

/-! ### Convex functions on an interval -/

/-- A convex function lies above its tangent. -/
theorem convex_tangent {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {x y f' : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) (hd : HasDerivAt f f' x) : f x + f' * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have := hf.le_slope_of_hasDerivAt hx hy h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hf.slope_le_of_hasDerivAt hy hx h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- The minimum of a convex differentiable function on an interval in terms of its slope. -/
theorem minOn_iff_slope {f f' : ℝ → ℝ} {a b g : ℝ} (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hg : g ∈ Set.Icc a b) :
    MinOn f a b g ↔ (g < b → 0 ≤ f' g) ∧ (a < g → f' g ≤ 0) := by
  constructor
  · rintro ⟨-, hm⟩
    constructor
    · intro hlt
      by_contra hneg
      obtain ⟨y, hy, hyb⟩ : ∃ y, f y < f g ∧ y ∈ Set.Ioo g b := by
        have h1 := (hasDerivAt_iff_tendsto_slope.1 (hd g hg)).eventually
          (gt_mem_nhds (not_le.1 hneg))
        have h2 : ∀ᶠ y in nhdsWithin g (Set.Ioi g), slope f g y < 0 :=
          h1.filter_mono (nhdsWithin_mono _ fun y hy => (ne_of_gt hy : y ≠ g))
        obtain ⟨y, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT hlt)).exists
        rw [slope_def_field, div_neg_iff] at h3
        rcases h3 with h3 | h3
        · exact absurd h3.2 (by linarith [h4.1])
        · exact ⟨y, by linarith [h3.1], h4⟩
      exact absurd (hm y ⟨hg.1.trans hyb.1.le, hyb.2.le⟩) (not_le.2 hy)
    · intro hlt
      by_contra hpos
      obtain ⟨y, hy, hyb⟩ : ∃ y, f y < f g ∧ y ∈ Set.Ioo a g := by
        have h1 := (hasDerivAt_iff_tendsto_slope.1 (hd g hg)).eventually
          (lt_mem_nhds (not_le.1 hpos))
        have h2 : ∀ᶠ y in nhdsWithin g (Set.Iio g), 0 < slope f g y :=
          h1.filter_mono (nhdsWithin_mono _ fun y hy => (ne_of_lt hy : y ≠ g))
        obtain ⟨y, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT hlt)).exists
        rw [slope_def_field, div_pos_iff] at h3
        rcases h3 with h3 | h3
        · exact absurd h3.2 (by linarith [h4.2])
        · exact ⟨y, by linarith [h3.1], h4⟩
      exact absurd (hm y ⟨hyb.1.le, hyb.2.le.trans hg.2⟩) (not_le.2 hy)
  · rintro ⟨h1, h2⟩
    refine ⟨hg, fun y hy => ?_⟩
    have ht := convex_tangent hf hg hy (hd g hg)
    rcases lt_trichotomy g y with h | rfl | h
    · nlinarith [h1 (h.trans_le hy.2)]
    · exact le_rfl
    · nlinarith [h2 (hy.1.trans_lt h)]

namespace InsuranceModel

variable (M : InsuranceModel) {dh : ℝ → ℝ}

/-- `dh` is the derivative of the inverse utility at interior levels, and the levels without
insurance are interior. -/
structure Smooth (M : InsuranceModel) (dh : ℝ → ℝ) : Prop where
  deriv : ∀ v ∈ interior M.U.levels, HasDerivAt M.U.h (dh v) v
  inner : M.autarky.InSet (interior M.U.levels)

/-- With a differentiable utility of wealth, `dh = 1/u'(h)`. -/
theorem smooth_of_marginal {du : ℝ → ℝ} (hdu : M.U.HasMarginal du)
    (hi : M.autarky.InSet (interior M.U.levels)) : M.Smooth fun v => 1 / du (M.U.h v) :=
  ⟨fun _ hv => M.U.hasDerivAt_h hdu hv, hi⟩

variable {M}

theorem Smooth.mem (hs : M.Smooth dh) {v : ℝ} (h1 : M.autarky.lo ≤ v) (h2 : v ≤ M.autarky.hi) :
    v ∈ interior M.U.levels :=
  (M.U.levels_convex.interior.ordConnected).out hs.inner.2 hs.inner.1 ⟨h1, h2⟩

/-- `h' > 0`. -/
theorem Smooth.pos (hs : M.Smooth dh) {v : ℝ} (hv : v ∈ interior M.U.levels) : 0 < dh v := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
  have hw : v - ε / 2 ∈ interior M.U.levels := hb (by
    rw [Metric.mem_ball, Real.dist_eq, show v - ε / 2 - v = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have h1 := convex_tangent M.U.h_convex (interior_subset hv) (interior_subset hw) (hs.deriv v hv)
  have h2 := M.U.h_strictMono (interior_subset hw) (interior_subset hv) (by linarith)
  nlinarith

/-- `h'` is strictly increasing. -/
theorem Smooth.lt (hs : M.Smooth dh) {v w : ℝ} (hv : v ∈ interior M.U.levels)
    (hw : w ∈ interior M.U.levels) (h : v < w) : dh v < dh w :=
  Utility.deriv_lt_of_strictConvex M.riskAverse (interior_subset hv) (interior_subset hw) h
    (hs.deriv v hv) (hs.deriv w hw)

variable (M)

/-- The derivative of the expected wealth left to the agents with respect to the risk `g` of the
low-risk agent. -/
noncomputable def riskSlope (dh : ℝ → ℝ) (g : ℝ) : ℝ :=
  (1 - M.ν) * (M.p1 * (1 - M.p1)) * (dh (M.menuAt g).L.hi - dh (M.menuAt g).L.lo) -
    M.ν * (M.p1 - M.r1) * (M.r1 * dh (M.menuAt g).H.hi + (1 - M.r1) * dh (M.menuAt g).H.lo)

variable {M}

theorem Smooth.menuAt_mem (hs : M.Smooth dh) {g : ℝ} (hg : g ∈ Set.Icc M.kLow M.stakeGap) :
    (M.menuAt g).H.InSet (interior M.U.levels) ∧ (M.menuAt g).L.InSet (interior M.U.levels) := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := M.menuAt_between hg.1 hg.2
  exact ⟨⟨hs.mem (b1.trans b2) (b3.trans a3), hs.mem b1 (b2.trans (b3.trans a3))⟩,
    hs.mem (a1.trans a2) a3, hs.mem a1 (a2.trans a3)⟩

theorem Smooth.riskCost_deriv (hs : M.Smooth dh) {g : ℝ} (hg : g ∈ Set.Icc M.kLow M.stakeGap) :
    HasDerivAt M.riskCost (M.riskSlope dh g) g := by
  obtain ⟨m1, m2⟩ := hs.menuAt_mem hg
  have key : ∀ (c a : ℝ) (f : ℝ → ℝ), (∀ x, f x = c + a * x) → f g ∈ interior M.U.levels →
      HasDerivAt (fun x => M.U.h (f x)) (dh (f g) * a) g := by
    intro c a f hf hm
    have h1 : HasDerivAt f a g := by
      rw [funext hf]
      simpa using ((hasDerivAt_id g).const_mul a).const_add c
    exact (hs.deriv _ hm).comp g h1
  have k1 := key (M.base + (1 - M.r1) * M.kHigh) (-(M.p1 - M.r1)) (fun x => (M.menuAt x).H.hi)
    (fun x => by simp only [menuAt]; ring) m1.1
  have k2 := key (M.base - M.r1 * M.kHigh) (-(M.p1 - M.r1)) (fun x => (M.menuAt x).H.lo)
    (fun x => by simp only [menuAt]; ring) m1.2
  have k3 := key M.base (1 - M.p1) (fun x => (M.menuAt x).L.hi)
    (fun x => by simp only [menuAt]) m2.1
  have k4 := key M.base (-M.p1) (fun x => (M.menuAt x).L.lo)
    (fun x => by simp only [menuAt]; ring) m2.2
  have := (((k1.const_mul M.r1).add (k2.const_mul (1 - M.r1))).const_mul M.ν).add
    (((k3.const_mul M.p1).add (k4.const_mul (1 - M.p1))).const_mul (1 - M.ν))
  refine this.congr_deriv ?_
  simp only [riskSlope]
  ring

theorem Smooth.min_iff (hs : M.Smooth dh) {g : ℝ} (hg : g ∈ Set.Icc M.kLow M.stakeGap) :
    MinOn M.riskCost M.kLow M.stakeGap g ↔
      (g < M.stakeGap → 0 ≤ M.riskSlope dh g) ∧ (M.kLow < g → M.riskSlope dh g ≤ 0) :=
  minOn_iff_slope M.riskCost_strictConvex.convexOn (fun _ hx => hs.riskCost_deriv hx) hg

/-- The printed form of the first-order condition. -/
theorem riskSlope_zero_iff {g : ℝ} : M.riskSlope dh g = 0 ↔
    dh (M.menuAt g).L.hi - dh (M.menuAt g).L.lo =
      M.ν / (1 - M.ν) * ((M.p1 - M.r1) / (M.p1 * (1 - M.p1))) *
        (M.r1 * dh (M.menuAt g).H.hi + (1 - M.r1) * dh (M.menuAt g).H.lo) := by
  have h1 := (sub_pos.2 M.ν_lt).ne'
  have h2 := M.p1_pos.ne'
  have h3 := (sub_pos.2 M.p1_lt).ne'
  rw [riskSlope, sub_eq_zero]
  field_simp

/-- **(7.44)** (Laffont-Martimort, p. 273). A risk strictly between the two bounds is optimal iff it
satisfies the first-order condition. -/
theorem equation_7_44 (hs : M.Smooth dh) {g : ℝ} (h1 : M.kLow < g) (h2 : g < M.stakeGap) :
    MinOn M.riskCost M.kLow M.stakeGap g ↔
      dh (M.menuAt g).L.hi - dh (M.menuAt g).L.lo =
        M.ν / (1 - M.ν) * ((M.p1 - M.r1) / (M.p1 * (1 - M.p1))) *
          (M.r1 * dh (M.menuAt g).H.hi + (1 - M.r1) * dh (M.menuAt g).H.lo) := by
  rw [hs.min_iff ⟨h1.le, h2.le⟩, ← riskSlope_zero_iff]
  constructor
  · rintro ⟨h, h'⟩; exact le_antisymm (h' h1) (h h2)
  · intro h; exact ⟨fun _ => h.ge, fun _ => h.le⟩

/-- **When (7.43) is slack.** The low-risk agent's moral hazard constraint is slack at the optimum
iff the cost falls with the risk at `ψ/Δπ(θ)`. -/
theorem equation_7_43_slack_iff (hs : M.Smooth dh) {g : ℝ}
    (hg : MinOn M.riskCost M.kLow M.stakeGap g) (hlt : M.kLow < M.stakeGap) :
    M.kLow < g ↔ M.riskSlope dh M.kLow < 0 := by
  have hk : M.kLow ∈ Set.Icc M.kLow M.stakeGap := ⟨le_rfl, hlt.le⟩
  constructor
  · intro h
    by_contra hc
    have : MinOn M.riskCost M.kLow M.stakeGap M.kLow :=
      (hs.min_iff hk).2 ⟨fun _ => not_lt.1 hc, fun h' => absurd h' (lt_irrefl _)⟩
    exact h.ne (M.risk_existsUnique.unique this hg)
  · intro h
    refine lt_of_le_of_ne hg.1.1 fun he => ?_
    rw [← he] at hg
    exact absurd (((hs.min_iff hk).1 hg).1 hlt) (not_le.2 h)

/-- **When the high-risk agent's participation constraint is slack** (Laffont-Martimort, p. 272,
corrected: the book states that it always is, and refers to (7.26) instead of (7.25)). It is slack
iff the low-risk agent keeps some insurance, `g < u(w) - u(w - d)`, which holds iff the cost
increases with the risk at the no-insurance contract. -/
theorem participation_slack_iff (hs : M.Smooth dh) {g : ℝ}
    (hg : MinOn M.riskCost M.kLow M.stakeGap g) (hlt : M.kLow < M.stakeGap) :
    (M.reserveHigh < M.vHigh (M.menuAt g).H true ↔ g < M.stakeGap) ∧
      (g < M.stakeGap ↔ 0 < M.riskSlope dh M.stakeGap) := by
  have hk : M.stakeGap ∈ Set.Icc M.kLow M.stakeGap := ⟨hlt.le, le_rfl⟩
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have h1 := M.reserveHigh_eq
    have h2 := (M.menuAt_mean g).2.1
    have h3 := sub_pos.2 M.risk
    simp only [vHigh, pHigh, cost, ↓reduceIte, h2]
    constructor
    · intro h; by_contra hc; nlinarith [not_lt.1 hc]
    · intro h; nlinarith
  · by_contra hc
    have : MinOn M.riskCost M.kLow M.stakeGap M.stakeGap :=
      (hs.min_iff hk).2 ⟨fun h' => absurd h' (lt_irrefl _), fun _ => not_lt.1 hc⟩
    exact h.ne (M.risk_existsUnique.unique hg this)
  · refine lt_of_le_of_ne hg.1.2 fun he => ?_
    rw [he] at hg
    exact absurd (((hs.min_iff hk).1 hg).2 hlt) (not_le.2 h)

/-! ### Pure moral hazard -/

variable (M)

/-- The moral hazard problem with a known low-risk agent. -/
noncomputable def binLow (h : 0 ≤ M.p0) : Binary := ⟨M.p0, M.p1, M.ψ, h, M.p_lt, M.p1_lt, M.ψ_pos⟩

/-- The moral hazard problem with a known high-risk agent. -/
noncomputable def binHigh : Binary := ⟨M.r0, M.r1, M.ψ, M.r0_nonneg, M.r_lt, M.r1_lt, M.ψ_pos⟩

theorem p0_nonneg : 0 ≤ M.p0 := M.r0_nonneg.trans M.r0_lt_p0.le

/-- The levels `A^MH` of the high-risk agent under pure moral hazard. -/
noncomputable def levelsA : Pair :=
  ⟨M.reserveHigh + M.ψ + (1 - M.r1) * M.ψ / (M.r1 - M.r0),
    M.reserveHigh + M.ψ - M.r1 * M.ψ / (M.r1 - M.r0)⟩

/-- The levels `B^MH` of the low-risk agent under pure moral hazard. -/
noncomputable def levelsB : Pair :=
  ⟨M.reserveLow + M.ψ + (1 - M.p1) * M.ψ / (M.p1 - M.p0),
    M.reserveLow + M.ψ - M.p1 * M.ψ / (M.p1 - M.p0)⟩

theorem levelsB_eq : M.levelsB = (M.menuAt M.kLow).L := by
  simp only [levelsB, menuAt, base_eq, kLow, mul_div_assoc]

theorem levelsA_eq : M.levelsA = (M.menuAt M.stakeGap).H := by
  simp only [levelsA, menuAt, kHigh, mul_div_assoc, M.reserveHigh_eq]

/-- **Pure moral hazard** (Laffont-Martimort, pp. 270-271). When the risk of the agent is known, the
levels `A^MH` and `B^MH` are the unique cheapest ones that induce effort and participation; both
give partial insurance only. -/
theorem claim_7_pure_moral_hazard :
    ((M.binHigh).IsCostMin M.U M.reserveHigh (M.levelsA.map M.U.h) ∧
      ∀ c, (M.binHigh).IsCostMin M.U M.reserveHigh c → c = M.levelsA.map M.U.h) ∧
    ((M.binLow M.p0_nonneg).IsCostMin M.U M.reserveLow (M.levelsB.map M.U.h) ∧
      ∀ c, (M.binLow M.p0_nonneg).IsCostMin M.U M.reserveLow c → c = M.levelsB.map M.U.h) ∧
    M.levelsA.lo < M.levelsA.hi ∧ M.levelsB.lo < M.levelsB.hi := by
  have e1 : (M.binHigh).binding M.reserveHigh = M.levelsA := by
    simp only [Binary.binding, binHigh, Binary.dp, levelsA, mul_div_assoc]
  have e2 : (M.binLow M.p0_nonneg).binding M.reserveLow = M.levelsB := by
    simp only [Binary.binding, binLow, Binary.dp, levelsB, mul_div_assoc]
  have b1 := (M.menuAt_mem M.kLow_le_stake le_rfl).1
  have b2 := (M.menuAt_mem le_rfl M.kLow_le_stake).2
  rw [← levelsA_eq, ← e1] at b1
  rw [← levelsB_eq, ← e2] at b2
  have h1 := Binary.proposition_4_4 M.riskAverse b1
  have h2 := Binary.proposition_4_4 M.riskAverse b2
  simp only [Binary.bindingContract, e1] at h1
  simp only [Binary.bindingContract, e2] at h2
  refine ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩, ?_, ?_⟩
  · have := (M.menuAt_mean M.stakeGap).2.2.2.2
    rw [levelsA_eq]; linarith [M.kHigh_pos]
  · have := (M.menuAt_mean M.kLow).2.2.2.1
    rw [levelsB_eq]; linarith [M.kLow_pos]

/-- **(7.38)** (Laffont-Martimort, p. 271). What the high-risk agent gains by taking `B^MH` with
effort. With the book's weak inequality (7.27) the gain is only nonnegative; it is positive iff
(7.27) is strict for the low-risk agent. In that case the pair of pure moral hazard contracts is not
incentive compatible. -/
theorem equation_7_38 :
    M.vHigh M.levelsB true =
        M.reserveLow - (M.p1 - M.r1) * M.ψ / (M.p1 - M.p0) ∧
      M.vHigh M.levelsA true = M.reserveHigh ∧
      M.reserveLow - M.reserveHigh = (M.p1 - M.r1) * (M.U.u M.w - M.U.u (M.w - M.d)) ∧
      M.vHigh M.levelsA true ≤ M.vHigh M.levelsB true ∧
      (M.vHigh M.levelsA true < M.vHigh M.levelsB true ↔ M.kLow < M.stakeGap) ∧
      (M.kLow < M.stakeGap → ¬ M.LevelFeasible ⟨M.levelsA, M.levelsB⟩) := by
  have h3 := sub_pos.2 M.risk
  have hr := M.reserveHigh_eq
  have hb := M.base_eq
  have e1 : M.vHigh M.levelsB true = M.reserveLow - (M.p1 - M.r1) * M.kLow := by
    rw [levelsB_eq]
    simp only [vHigh, pHigh, cost, ↓reduceIte, (M.menuAt_mean M.kLow).2.2.1]
    linarith
  have e2 : M.vHigh M.levelsA true = M.reserveHigh := by
    rw [levelsA_eq]
    simp only [vHigh, pHigh, cost, ↓reduceIte, (M.menuAt_mean M.stakeGap).2.1]
    linarith
  have e3 : M.reserveLow - M.reserveHigh = (M.p1 - M.r1) * M.stakeGap := by linarith
  have e4 : M.vHigh M.levelsA true < M.vHigh M.levelsB true ↔ M.kLow < M.stakeGap := by
    rw [e1, e2]
    constructor
    · intro h; by_contra hc; nlinarith [not_lt.1 hc]
    · intro h; nlinarith
  refine ⟨?_, e2, e3, ?_, e4, fun h hf => ?_⟩
  · rw [e1, kLow, mul_div_assoc]
  · rw [e1, e2]; nlinarith [M.kLow_le_stake]
  · exact absurd (hf.2.2.2.1 true) (not_le.2 (e4.2 h))

variable {M}

/-- **(7.45)** (Laffont-Martimort, p. 273), "we let the reader check". The printed condition at the
pure moral hazard levels implies that (7.43) is slack at the optimum. -/
theorem equation_7_45 (hs : M.Smooth dh) {g : ℝ} (hg : MinOn M.riskCost M.kLow M.stakeGap g)
    (hlt : M.kLow < M.stakeGap)
    (h : dh M.levelsB.hi - dh M.levelsB.lo <
      M.ν / (1 - M.ν) * ((M.p1 - M.r1) / (M.p1 * (1 - M.p1))) *
        (M.r1 * dh M.levelsA.hi + (1 - M.r1) * dh M.levelsA.lo)) : M.kLow < g := by
  rw [equation_7_43_slack_iff hs hg hlt]
  have h1 := sub_pos.2 M.ν_lt
  have h2 := M.p1_pos
  have h3 := sub_pos.2 M.p1_lt
  have h4 := sub_pos.2 M.risk
  have hk : M.kLow ∈ Set.Icc M.kLow M.stakeGap := ⟨le_rfl, hlt.le⟩
  have hG : M.stakeGap ∈ Set.Icc M.kLow M.stakeGap := ⟨hlt.le, le_rfl⟩
  have m1 := (hs.menuAt_mem hk).1
  have m2 := (hs.menuAt_mem hG).1
  rw [levelsB_eq, levelsA_eq] at h
  have hmul := mul_lt_mul_of_pos_left hlt h4
  have d1 := hs.lt m2.1 m1.1 (by simp only [menuAt]; linarith)
  have d2 := hs.lt m2.2 m1.2 (by simp only [menuAt]; linarith)
  have d3 := mul_lt_mul_of_pos_left d1 M.r1_pos
  have d4 := mul_lt_mul_of_pos_left d2 (sub_pos.2 M.r1_lt)
  have h5 := mul_lt_mul_of_pos_left h (mul_pos h1 (mul_pos h2 h3))
  have e : (1 - M.ν) * (M.p1 * (1 - M.p1)) *
      (M.ν / (1 - M.ν) * ((M.p1 - M.r1) / (M.p1 * (1 - M.p1))) *
        (M.r1 * dh (M.menuAt M.stakeGap).H.hi + (1 - M.r1) * dh (M.menuAt M.stakeGap).H.lo)) =
      M.ν * (M.p1 - M.r1) *
        (M.r1 * dh (M.menuAt M.stakeGap).H.hi + (1 - M.r1) * dh (M.menuAt M.stakeGap).H.lo) := by
    have := h1.ne'
    have := h2.ne'
    have := h3.ne'
    field_simp
  rw [e] at h5
  have h6 := mul_lt_mul_of_pos_left (add_lt_add d3 d4) (mul_pos M.ν_pos h4)
  simp only [riskSlope]
  linarith

/-- **p. 269 and p. 271: second-order and first-order losses.** Moving the low-risk agent along his
indifference curve, the insurer's expected cost of his contract has derivative
`p(1-p)(h'(u_n) - h'(u_a))` in the risk `g`: it vanishes at full insurance and is positive at the
pure moral hazard contract `B^MH`. -/
theorem claim_7_first_order_loss (hs : M.Smooth dh) {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ M.stakeGap) :
    HasDerivAt (fun x => ((M.menuAt x).L.map M.U.h).mean M.p1)
        (M.p1 * (1 - M.p1) * (dh (M.menuAt g).L.hi - dh (M.menuAt g).L.lo)) g ∧
      (g = 0 → M.p1 * (1 - M.p1) * (dh (M.menuAt g).L.hi - dh (M.menuAt g).L.lo) = 0) ∧
      (0 < g → 0 < M.p1 * (1 - M.p1) * (dh (M.menuAt g).L.hi - dh (M.menuAt g).L.lo)) := by
  have hp := M.p1_pos
  have hp1 := sub_pos.2 M.p1_lt
  have hb : M.base = M.autarky.lo + M.p1 * M.stakeGap ∧
      M.base = M.autarky.hi - (1 - M.p1) * M.stakeGap := by
    simp only [base, stakeGap, Pair.mean, autarky]; constructor <;> ring
  have e1 := mul_le_mul_of_nonneg_left h1 hp.le
  have e2 := mul_le_mul_of_nonneg_left h1 hp1.le
  have e3 := mul_nonneg hp.le h0
  have e4 := mul_nonneg hp1.le h0
  have m1 : (M.menuAt g).L.hi ∈ interior M.U.levels :=
    hs.mem (by simp only [menuAt]; linarith [hb.1]) (by simp only [menuAt]; linarith [hb.2])
  have m2 : (M.menuAt g).L.lo ∈ interior M.U.levels :=
    hs.mem (by simp only [menuAt]; linarith [hb.1]) (by simp only [menuAt]; linarith [hb.2])
  refine ⟨?_, fun h => by simp [menuAt, h], fun h => ?_⟩
  · have a1 : HasDerivAt (fun x => (M.menuAt x).L.hi) (1 - M.p1) g := by
      simpa [menuAt] using ((hasDerivAt_id g).const_mul (1 - M.p1)).const_add M.base
    have a2 : HasDerivAt (fun x => (M.menuAt x).L.lo) (-M.p1) g := by
      simpa [menuAt] using ((hasDerivAt_id g).const_mul M.p1).const_sub M.base
    have := (((hs.deriv _ m1).comp g a1).const_mul M.p1).add
      (((hs.deriv _ m2).comp g a2).const_mul (1 - M.p1))
    refine this.congr_deriv ?_
    ring
  · exact mul_pos (mul_pos hp hp1) (sub_pos.2 (hs.lt m2 m1 (by simp only [menuAt]; linarith)))

/-! ### Pure adverse selection -/

variable (M)

/-- **Pure adverse selection** (Laffont-Martimort, pp. 268-269): effort is verifiable and required,
so the constraints are participation and truth with effort. -/
def ASFeasible (x : LevelMenu) : Prop :=
  (x.H.InSet M.U.levels ∧ x.L.InSet M.U.levels) ∧
    (M.reserveHigh ≤ M.vHigh x.H true ∧ M.reserveLow ≤ M.vLow x.L true) ∧
    M.vHigh x.L true ≤ M.vHigh x.H true ∧ M.vLow x.H true ≤ M.vLow x.L true

/-- An optimal menu under pure adverse selection. -/
def ASOptimal (x : LevelMenu) : Prop :=
  M.ASFeasible x ∧ ∀ y, M.ASFeasible y → M.levelCost x ≤ M.levelCost y

/-- Full insurance for the high-risk agent, who is indifferent between the contracts; the low-risk
agent bears the risk `g` and gets his reservation utility. -/
def menuAS (g : ℝ) : LevelMenu :=
  ⟨Pair.const (M.base - (M.p1 - M.r1) * g), ⟨M.base + (1 - M.p1) * g, M.base - M.p1 * g⟩⟩

/-- The expected wealth left to the agents by `menuAS g`. -/
def riskCostAS (g : ℝ) : ℝ := M.levelCost (M.menuAS g)

/-- The derivative of `riskCostAS`. -/
def riskSlopeAS (dh : ℝ → ℝ) (g : ℝ) : ℝ :=
  (1 - M.ν) * (M.p1 * (1 - M.p1)) * (dh (M.menuAS g).L.hi - dh (M.menuAS g).L.lo) -
    M.ν * (M.p1 - M.r1) * dh (M.base - (M.p1 - M.r1) * g)

theorem menuAS_between {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ M.stakeGap) :
    (M.autarky.lo ≤ M.base - (M.p1 - M.r1) * g ∧ M.base - (M.p1 - M.r1) * g ≤ M.autarky.hi) ∧
      (M.autarky.lo ≤ M.base + (1 - M.p1) * g ∧ M.base + (1 - M.p1) * g ≤ M.autarky.hi) ∧
      M.autarky.lo ≤ M.base - M.p1 * g ∧ M.base - M.p1 * g ≤ M.autarky.hi := by
  have hp := M.p1_pos
  have hp1 := sub_pos.2 M.p1_lt
  have hb : M.base = M.autarky.lo + M.p1 * M.stakeGap ∧
      M.base = M.autarky.hi - (1 - M.p1) * M.stakeGap := by
    simp only [base, stakeGap, Pair.mean, autarky]; constructor <;> ring
  have e1 := mul_le_mul_of_nonneg_left h1 hp.le
  have e2 := mul_le_mul_of_nonneg_left h1 hp1.le
  have e3 := mul_nonneg hp.le h0
  have e4 := mul_nonneg hp1.le h0
  have e5 := mul_nonneg M.r1_pos.le h0
  have e6 := mul_nonneg (sub_pos.2 M.risk).le h0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hb.1, hb.2]

theorem menuAS_mem {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ M.stakeGap) :
    (M.menuAS g).H.InSet M.U.levels ∧ (M.menuAS g).L.InSet M.U.levels := by
  obtain ⟨a, b, c⟩ := M.menuAS_between h0 h1
  have key : ∀ v, M.autarky.lo ≤ v ∧ v ≤ M.autarky.hi → v ∈ M.U.levels :=
    fun v h => M.U.mem_of_between M.autarky_mem.2 M.autarky_mem.1 h.1 h.2
  exact ⟨⟨key _ a, key _ a⟩, key _ b, key _ c⟩

theorem menuAS_mean (g : ℝ) : (M.menuAS g).L.mean M.p1 = M.base ∧
    (M.menuAS g).L.mean M.r1 = M.base - (M.p1 - M.r1) * g := by
  simp only [menuAS, Pair.mean]
  constructor <;> ring

theorem menuAS_feasible {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ M.stakeGap) :
    M.ASFeasible (M.menuAS g) := by
  obtain ⟨m1, m2⟩ := M.menuAS_mean g
  have hr := M.reserveHigh_eq
  have hb := M.base_eq
  have e1 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 M.risk).le
  have e2 := mul_nonneg (sub_pos.2 M.risk).le h0
  refine ⟨M.menuAS_mem h0 h1, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [vHigh, pHigh, cost, ↓reduceIte, menuAS, Pair.mean_const]; linarith
  · simp only [vLow, pLow, cost, ↓reduceIte, m1]; linarith
  · simp only [vHigh, pHigh, cost, ↓reduceIte, m2]
    simp only [menuAS, Pair.mean_const, le_refl]
  · simp only [vLow, pLow, cost, ↓reduceIte, m1]
    simp only [menuAS, Pair.mean_const]; linarith

/-- Full insurance is the cheapest way to leave a mean utility of at least `m`. -/
theorem cheapest_const {U : Utility} (hU : U.RiskAverse) {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm : m ∈ U.levels) {v : Pair} (hv : v.InSet U.levels) (h : m ≤ v.mean p) :
    U.h m ≤ (v.map U.h).mean p ∧ ((v.map U.h).mean p ≤ U.h m → v = Pair.const m) := by
  obtain ⟨j1, j2⟩ := U.jensen_pair hp0.le hp1.le hv
  have h1 := (U.h_le_iff hm j1).2 h
  refine ⟨h1.trans j2, fun hle => ?_⟩
  have heq : v.hi = v.lo := by
    by_contra hne
    linarith [hU.jensen_pair_lt hp0 hp1 hv hne]
  have h2 : v.mean p = m := le_antisymm ((U.h_le_iff j1 hm).1 (j2.trans hle)) h
  obtain ⟨a, b⟩ := v
  obtain rfl : a = b := heq
  have : a = m := by rw [← h2]; simp only [Pair.mean]; ring
  rw [this]; rfl

/-- Every feasible menu of the pure adverse selection problem costs at least as much as one of the
menus `menuAS g`, and strictly more unless it is that menu. -/
theorem as_lower {x : LevelMenu} (hx : M.ASFeasible x) :
    ∃ g, 0 ≤ g ∧ g ≤ M.stakeGap ∧ M.riskCostAS g ≤ M.levelCost x ∧
      (M.levelCost x ≤ M.riskCostAS g → x = M.menuAS g) := by
  obtain ⟨⟨mH, mL⟩, ⟨pH, pL⟩, iH, -⟩ := hx
  have hpr := sub_pos.2 M.risk
  have hG := M.stakeGap_pos
  set y := x.L.hi - x.L.lo with hy
  have h1 : 0 ≤ max 0 (min y M.stakeGap) := le_max_left _ _
  have h2 : max 0 (min y M.stakeGap) ≤ M.stakeGap := max_le hG.le (min_le_right _ _)
  have hb := M.menuAS_mem h1 h2
  have hmL : M.base ≤ x.L.mean M.p1 := by
    have := M.base_eq
    simp only [vLow, pLow, cost, ↓reduceIte] at pL
    linarith
  have hrL : x.L.mean M.r1 = x.L.mean M.p1 - (M.p1 - M.r1) * y := by
    rw [hy]; simp only [Pair.mean]; ring
  have hmH : M.base - (M.p1 - M.r1) * max 0 (min y M.stakeGap) ≤ x.H.mean M.r1 := by
    have h3 := M.reserveHigh_eq
    simp only [vHigh, pHigh, cost, ↓reduceIte] at pH iH
    rcases le_total y 0 with h0 | h0
    · rw [max_eq_left ((min_le_left _ _).trans h0)]; nlinarith
    · rw [max_eq_right (le_min h0 hG.le)]
      rcases le_total y M.stakeGap with hc | hc
      · rw [min_eq_left hc]; linarith
      · rw [min_eq_right hc]; linarith
  obtain ⟨cH, uH⟩ := cheapest_const M.riskAverse M.r1_pos M.r1_lt hb.1.1 mH hmH
  have hLL : (((M.menuAS (max 0 (min y M.stakeGap))).L.map M.U.h).mean M.p1 ≤
      (x.L.map M.U.h).mean M.p1) ∧ ((x.L.map M.U.h).mean M.p1 ≤
        ((M.menuAS (max 0 (min y M.stakeGap))).L.map M.U.h).mean M.p1 →
          x.L = (M.menuAS (max 0 (min y M.stakeGap))).L) := by
    rcases le_or_gt y 0 with h0 | h0
    · have e0 : max 0 (min y M.stakeGap) = 0 := max_eq_left ((min_le_left _ _).trans h0)
      have e1 : (M.menuAS (max 0 (min y M.stakeGap))).L = Pair.const M.base := by
        rw [e0]; simp [menuAS, Pair.const]
      rw [e1] at hb ⊢
      have := cheapest_const M.riskAverse M.p1_pos M.p1_lt hb.2.1 mL hmL
      rwa [show ((Pair.const M.base).map M.U.h).mean M.p1 = M.U.h M.base from
        Pair.mean_const M.p1 (M.U.h M.base)]
    · have e0 : max 0 (min y M.stakeGap) = min y M.stakeGap :=
        max_eq_right (le_min h0.le hG.le)
      rw [e0] at hb ⊢
      exact cheapest_pair M.riskAverse M.p1_pos M.p1_lt (lt_min h0 hG) hb.2 mL
        (min_le_left _ _) hmL
  obtain ⟨cL, uL⟩ := hLL
  set g := max 0 (min y M.stakeGap)
  have hν := M.ν_pos
  have hν1 := sub_pos.2 M.ν_lt
  have cH' := mul_le_mul_of_nonneg_left cH hν.le
  have cL' := mul_le_mul_of_nonneg_left cL hν1.le
  have hcost : M.riskCostAS g = M.ν * M.U.h (M.base - (M.p1 - M.r1) * g) +
      (1 - M.ν) * ((M.menuAS g).L.map M.U.h).mean M.p1 := by
    have : ((M.menuAS g).H.map M.U.h).mean M.r1 = M.U.h (M.base - (M.p1 - M.r1) * g) :=
      Pair.mean_const M.r1 (M.U.h (M.base - (M.p1 - M.r1) * g))
    rw [riskCostAS, levelCost, this]
  refine ⟨g, h1, h2, by rw [hcost]; exact add_le_add cH' cL', fun hle => ?_⟩
  rw [hcost, levelCost] at hle
  change M.ν * M.U.h (M.base - (M.p1 - M.r1) * g) ≤ _ at cH'
  have h5 := uH (le_of_mul_le_mul_left (by
    change _ ≤ M.ν * M.U.h (M.base - (M.p1 - M.r1) * g); linarith) hν)
  have h6 := uL (le_of_mul_le_mul_left (by linarith) hν1)
  obtain ⟨H, L⟩ := x
  exact congrArg₂ LevelMenu.mk h5 h6

/-- **The optimum under pure adverse selection** among all its feasible menus: the high-risk agent
is fully insured, and the low-risk agent bears the risk that minimises `riskCostAS` on
`[0, u(w) - u(w - d)]`. -/
theorem as_optimal_iff (x : LevelMenu) : M.ASOptimal x ↔
    ∃ g, MinOn M.riskCostAS 0 M.stakeGap g ∧ x = M.menuAS g := by
  constructor
  · rintro ⟨hf, hm⟩
    obtain ⟨g, h1, h2, -, h4⟩ := M.as_lower hf
    have hg := h4 (hm _ (M.menuAS_feasible h1 h2))
    refine ⟨g, ⟨⟨h1, h2⟩, fun y hy => ?_⟩, hg⟩
    have := hm _ (M.menuAS_feasible hy.1 hy.2)
    rwa [hg] at this
  · rintro ⟨g, ⟨⟨h1, h2⟩, hm⟩, rfl⟩
    refine ⟨M.menuAS_feasible h1 h2, fun y hy => ?_⟩
    obtain ⟨g', h1', h2', h3, -⟩ := M.as_lower hy
    exact (hm g' ⟨h1', h2'⟩).trans h3

/-- **p. 274, strengthened.** Under pure adverse selection the insurer's objective is strictly
concave in the risk without any restriction on the difference between the types. -/
theorem riskCostAS_strictConvex :
    StrictConvexOn ℝ (Set.Icc 0 M.stakeGap) M.riskCostAS := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have mx := M.menuAS_mem hx.1 hx.2
  have my := M.menuAS_mem hy.1 hy.2
  have hh := M.U.h_convex
  have hν := M.ν_pos
  have hν1 := sub_pos.2 M.ν_lt
  have hp := M.p1_pos
  have hp1 := sub_pos.2 M.p1_lt
  have c1 := hh.2 mx.1.1 my.1.1 ha.le hb.le hab
  have c3 := M.riskAverse.2 mx.2.1 my.2.1 (by
    simp only [menuAS]; intro h; exact hxy (mul_left_cancel₀ hp1.ne' (by linarith))) ha hb hab
  have c4 := hh.2 mx.2.2 my.2.2 ha.le hb.le hab
  have hb' : b = 1 - a := by linarith
  have e1 : a • (M.menuAS x).H.hi + b • (M.menuAS y).H.hi = (M.menuAS (a • x + b • y)).H.hi := by
    simp only [menuAS, Pair.const, smul_eq_mul, hb']; ring
  have e3 : a • (M.menuAS x).L.hi + b • (M.menuAS y).L.hi = (M.menuAS (a • x + b • y)).L.hi := by
    simp only [menuAS, smul_eq_mul, hb']; ring
  have e4 : a • (M.menuAS x).L.lo + b • (M.menuAS y).L.lo = (M.menuAS (a • x + b • y)).L.lo := by
    simp only [menuAS, smul_eq_mul, hb']; ring
  rw [e1] at c1
  rw [e3] at c3
  rw [e4] at c4
  have hH : ∀ z, ((M.menuAS z).H.map M.U.h).mean M.r1 = M.U.h (M.menuAS z).H.hi := fun z =>
    Pair.mean_const M.r1 _
  simp only [riskCostAS, levelCost, hH]
  simp only [Pair.map, Pair.mean, smul_eq_mul] at c1 c3 c4 ⊢
  have d1 := mul_le_mul_of_nonneg_left c1 hν.le
  have d3 := mul_lt_mul_of_pos_left c3 (mul_pos hν1 hp)
  have d4 := mul_le_mul_of_nonneg_left c4 (mul_pos hν1 hp1).le
  linarith

theorem riskCostAS_continuousOn : ContinuousOn M.riskCostAS (Set.Icc 0 M.stakeGap) := by
  have key : ∀ f : ℝ → ℝ, Continuous f → (∀ g ∈ Set.Icc 0 M.stakeGap, f g ∈ M.U.levels) →
      ContinuousOn (fun g => M.U.h (f g)) (Set.Icc 0 M.stakeGap) :=
    fun f hf hm => M.U.h_continuousOn.comp hf.continuousOn hm
  have k1 := key (fun g => (M.menuAS g).H.hi) (by simp only [menuAS, Pair.const]; fun_prop)
    fun g hg => (M.menuAS_mem hg.1 hg.2).1.1
  have k3 := key (fun g => (M.menuAS g).L.hi) (by simp only [menuAS]; fun_prop)
    fun g hg => (M.menuAS_mem hg.1 hg.2).2.1
  have k4 := key (fun g => (M.menuAS g).L.lo) (by simp only [menuAS]; fun_prop)
    fun g hg => (M.menuAS_mem hg.1 hg.2).2.2
  exact ((((k1.const_smul M.r1).add (k1.const_smul (1 - M.r1))).const_smul M.ν).add
    (((k3.const_smul M.p1).add (k4.const_smul (1 - M.p1))).const_smul (1 - M.ν)))

/-- The risk `Δu^AS` of pure adverse selection exists and is unique. -/
theorem as_existsUnique : ∃! g, MinOn M.riskCostAS 0 M.stakeGap g :=
  minOn_existsUnique M.stakeGap_pos.le M.riskCostAS_continuousOn M.riskCostAS_strictConvex

variable {M}

theorem Smooth.as_mem (hs : M.Smooth dh) {g : ℝ} (hg : g ∈ Set.Icc 0 M.stakeGap) :
    M.base - (M.p1 - M.r1) * g ∈ interior M.U.levels ∧
      (M.menuAS g).L.InSet (interior M.U.levels) := by
  obtain ⟨a, b, c⟩ := M.menuAS_between hg.1 hg.2
  exact ⟨hs.mem a.1 a.2, hs.mem b.1 b.2, hs.mem c.1 c.2⟩

theorem Smooth.riskCostAS_deriv (hs : M.Smooth dh) {g : ℝ} (hg : g ∈ Set.Icc 0 M.stakeGap) :
    HasDerivAt M.riskCostAS (M.riskSlopeAS dh g) g := by
  obtain ⟨m1, m2⟩ := hs.as_mem hg
  have a1 : HasDerivAt (fun x => M.base - (M.p1 - M.r1) * x) (-(M.p1 - M.r1)) g := by
    simpa using ((hasDerivAt_id g).const_mul (M.p1 - M.r1)).const_sub M.base
  have a2 : HasDerivAt (fun x => M.base + (1 - M.p1) * x) (1 - M.p1) g := by
    simpa using ((hasDerivAt_id g).const_mul (1 - M.p1)).const_add M.base
  have a3 : HasDerivAt (fun x => M.base - M.p1 * x) (-M.p1) g := by
    simpa using ((hasDerivAt_id g).const_mul M.p1).const_sub M.base
  have k1 := (hs.deriv _ m1).comp g a1
  have k2 := (hs.deriv _ m2.1).comp g a2
  have k3 := (hs.deriv _ m2.2).comp g a3
  have := (((k1.const_mul M.r1).add (k1.const_mul (1 - M.r1))).const_mul M.ν).add
    (((k2.const_mul M.p1).add (k3.const_mul (1 - M.p1))).const_mul (1 - M.ν))
  refine this.congr_deriv ?_
  simp only [riskSlopeAS, menuAS]
  ring

theorem Smooth.as_min_iff (hs : M.Smooth dh) {g : ℝ} (hg : g ∈ Set.Icc 0 M.stakeGap) :
    MinOn M.riskCostAS 0 M.stakeGap g ↔
      (g < M.stakeGap → 0 ≤ M.riskSlopeAS dh g) ∧ (0 < g → M.riskSlopeAS dh g ≤ 0) :=
  minOn_iff_slope M.riskCostAS_strictConvex.convexOn (fun _ hx => hs.riskCostAS_deriv hx) hg

/-- **(7.47)** (Laffont-Martimort, p. 274). Under pure adverse selection the low-risk agent bears a
positive risk, and when he keeps some insurance the risk satisfies the first-order condition. -/
theorem equation_7_47 (hs : M.Smooth dh) {g : ℝ} (hg : MinOn M.riskCostAS 0 M.stakeGap g) :
    0 < g ∧ (g < M.stakeGap → dh (M.menuAS g).L.hi - dh (M.menuAS g).L.lo =
      M.ν / (1 - M.ν) * ((M.p1 - M.r1) / (M.p1 * (1 - M.p1))) *
        dh (M.reserveLow + M.ψ - (M.p1 - M.r1) * g)) := by
  have hpos : 0 < g := by
    refine lt_of_le_of_ne hg.1.1 fun he => ?_
    subst he
    have h1 := ((hs.as_min_iff hg.1).1 hg).1 M.stakeGap_pos
    have h2 := mul_pos (mul_pos M.ν_pos (sub_pos.2 M.risk)) (hs.pos (hs.as_mem hg.1).1)
    have h3 : (M.menuAS 0).L.hi = (M.menuAS 0).L.lo := by simp [menuAS]
    rw [riskSlopeAS, h3, sub_self, mul_zero] at h1
    linarith
  refine ⟨hpos, fun hlt => ?_⟩
  obtain ⟨h1, h2⟩ := (hs.as_min_iff hg.1).1 hg
  have h := le_antisymm (h2 hpos) (h1 hlt)
  have d1 := (sub_pos.2 M.ν_lt).ne'
  have d2 := M.p1_pos.ne'
  have d3 := (sub_pos.2 M.p1_lt).ne'
  rw [riskSlopeAS, sub_eq_zero, base_eq] at h
  field_simp
  linarith

/-- The two slopes differ by the Jensen gap of `h'` at the high-risk agent's utility levels. -/
theorem slope_compare (g : ℝ) : M.riskSlope dh g = M.riskSlopeAS dh g -
    M.ν * (M.p1 - M.r1) * (M.r1 * dh (M.menuAt g).H.hi + (1 - M.r1) * dh (M.menuAt g).H.lo -
      dh (M.base - (M.p1 - M.r1) * g)) := by
  simp only [riskSlope, riskSlopeAS, menuAt, menuAS]
  ring

/-- **(7.46)** (Laffont-Martimort, p. 273), Jensen's inequality for `h'` at the high-risk agent's
levels: weak when `h'` is convex, strict when it is strictly convex. -/
theorem equation_7_46 (hs : M.Smooth dh) {g : ℝ} (hg : g ∈ Set.Icc M.kLow M.stakeGap) :
    (ConvexOn ℝ (interior M.U.levels) dh → dh (M.base - (M.p1 - M.r1) * g) ≤
      M.r1 * dh (M.menuAt g).H.hi + (1 - M.r1) * dh (M.menuAt g).H.lo) ∧
    (StrictConvexOn ℝ (interior M.U.levels) dh → dh (M.base - (M.p1 - M.r1) * g) <
      M.r1 * dh (M.menuAt g).H.hi + (1 - M.r1) * dh (M.menuAt g).H.lo) := by
  have m := (hs.menuAt_mem hg).1
  have e := (M.menuAt_mean g).2.1
  simp only [Pair.mean] at e
  constructor <;> intro hc
  · have := hc.2 m.1 m.2 M.r1_pos.le (sub_pos.2 M.r1_lt).le (by ring)
    simp only [smul_eq_mul, e] at this
    exact this
  · have hne : (M.menuAt g).H.hi ≠ (M.menuAt g).H.lo := by
      have := (M.menuAt_mean g).2.2.2.2
      have := M.kHigh_pos
      intro h; linarith
    have := hc.2 m.1 m.2 hne M.r1_pos (sub_pos.2 M.r1_lt) (by ring)
    simp only [smul_eq_mul, e] at this
    exact this

/-- **The low-risk agent bears more risk with moral hazard than under pure adverse selection**
(Laffont-Martimort, p. 274), comparing the two optima. If `h'` is convex he bears at least as much;
if `h'` is strictly convex, and he keeps some insurance under pure adverse selection, he bears
strictly more. The high-risk agent, fully insured under pure adverse selection, bears the risk
`ψ/Δπ(θ̄)`. -/
theorem claim_7_more_risk (hs : M.Smooth dh) {gAS gSB : ℝ}
    (hA : MinOn M.riskCostAS 0 M.stakeGap gAS) (hS : MinOn M.riskCost M.kLow M.stakeGap gSB) :
    (ConvexOn ℝ (interior M.U.levels) dh → gAS ≤ gSB) ∧
      (StrictConvexOn ℝ (interior M.U.levels) dh → gAS < M.stakeGap → gAS < gSB) ∧
      (M.menuAS gAS).H.hi = (M.menuAS gAS).H.lo ∧
      0 < (M.menuAt gSB).H.hi - (M.menuAt gSB).H.lo := by
  have hsub : ∀ g ∈ Set.Icc M.kLow M.stakeGap, g ∈ Set.Icc 0 M.stakeGap :=
    fun g hg => ⟨M.kLow_pos.le.trans hg.1, hg.2⟩
  have hw := mul_pos M.ν_pos (sub_pos.2 M.risk)
  have hmono : gSB < gAS → M.riskSlopeAS dh gSB < M.riskSlopeAS dh gAS := fun h =>
    Utility.deriv_lt_of_strictConvex M.riskCostAS_strictConvex (hsub _ hS.1) hA.1 h
      (hs.riskCostAS_deriv (hsub _ hS.1)) (hs.riskCostAS_deriv hA.1)
  refine ⟨fun hc => ?_, fun hc hlt => ?_, rfl, ?_⟩
  · by_contra hcon
    have h1 := not_le.1 hcon
    have h2 := ((hs.min_iff hS.1).1 hS).1 (h1.trans_le hA.1.2)
    have h3 := ((hs.as_min_iff hA.1).1 hA).2 ((M.kLow_pos.trans_le hS.1.1).trans h1)
    have h4 := mul_nonneg hw.le (sub_nonneg.2 ((equation_7_46 hs hS.1).1 hc))
    rw [slope_compare] at h2
    linarith [hmono h1]
  · by_contra hcon
    have h1 := not_lt.1 hcon
    have h2 := ((hs.min_iff hS.1).1 hS).1 (h1.trans_lt hlt)
    have h3 := ((hs.as_min_iff hA.1).1 hA).2 (M.kLow_pos.trans_le (hS.1.1.trans h1))
    have h4 := mul_pos hw (sub_pos.2 ((equation_7_46 hs hS.1).2 hc))
    rw [slope_compare] at h2
    rcases h1.lt_or_eq with h5 | h5
    · linarith [hmono h5]
    · rw [← h5] at h3; linarith
  · rw [(M.menuAt_mean gSB).2.2.2.2]; exact M.kHigh_pos

/-- **p. 271.** At the optimum the high-risk agent is indifferent between the two contracts, and the
low-risk agent strictly prefers his own when `π(θ̄, 1) < π(θ, 0)`. The low-risk agent bears at least
the risk of pure moral hazard, `g ≥ ψ/Δπ(θ)`, with the same expected utility. -/
theorem claim_7_strict_preference (hsc : M.r1 < M.p0) {g : ℝ} (h1 : M.kLow ≤ g) :
    M.vHigh (M.menuAt g).L true = M.vHigh (M.menuAt g).H true ∧
      ∀ e, M.vLow (M.menuAt g).H e < M.vLow (M.menuAt g).L true := by
  obtain ⟨m1, m2, m3, -, m5⟩ := M.menuAt_mean g
  refine ⟨by simp only [vHigh, pHigh, ↓reduceIte, m2, m3], Bool.forall_bool.2 ⟨?_, ?_⟩⟩
  · have e : (M.menuAt g).H.mean M.p0 = M.base - (M.p1 - M.r1) * g + (M.p0 - M.r1) * M.kHigh := by
      rw [← m5, ← m2]; simp only [Pair.mean]; ring
    have e1 := M.kLow_mul
    have e2 := mul_lt_mul_of_pos_left M.kHigh_lt_kLow (sub_pos.2 hsc)
    have e3 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 M.risk).le
    simp only [vLow, pLow, cost, ↓reduceIte, Bool.false_eq_true, m1, e]
    nlinarith
  · have e' : (M.menuAt g).H.mean M.p1 =
        M.base - (M.p1 - M.r1) * g + (M.p1 - M.r1) * M.kHigh := by
      rw [← m5, ← m2]; simp only [Pair.mean]; ring
    have := mul_lt_mul_of_pos_left (M.kHigh_lt_kLow.trans_le h1) (sub_pos.2 M.risk)
    simp only [vLow, pLow, cost, ↓reduceIte, m1, e']
    linarith

end InsuranceModel

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Insurance: single crossing and examples (Section 7.2.3)

Laffont and Martimort, pp. 270-274.

* single crossing of the indifference curves with endogenous effort: `claim_7_single_crossing` when
  `π(θ, 0) > π(θ̄, 1)`, and `claim_7_single_crossing_fails` without this condition (this is also the
  failure of the Spence-Mirrlees property announced on p. 265);
* `claim_7_indifference_slopes`: the slopes of the indifference curves;
* with `u = √`: the high-risk agent's participation constraint can bind
  (`participation_slack_printed_false`), the risk of the low-risk agent can be the same with and
  without moral hazard (`claim_7_more_risk_printed_false`), and the solution of the reduced problem
  can violate the low-risk agent's constraint (7.31) (`claim_7_joint_deviation`);
* with a logarithmic utility every hypothesis of the comparison theorem holds and all constraints
  that the book treats as slack are slack: `logInsurance_spec`.
-/

namespace Incentives.MixedModels

open Incentives.MoralHazard

namespace InsuranceModel

variable (M : InsuranceModel)

/-- The low-risk agent's utility from levels `x` at his best effort. -/
def bestLow (x : Pair) : ℝ := max (M.vLow x false) (M.vLow x true)

/-- The high-risk agent's utility from levels `x` at his best effort. -/
def bestHigh (x : Pair) : ℝ := max (M.vHigh x false) (M.vHigh x true)

/-- **Single crossing** (Laffont-Martimort, p. 270). If `π(θ, 0) > π(θ̄, 1)` and a riskier contract
is at least as good for the high-risk agent, the low-risk agent strictly prefers it, each at his
best effort. Hence two different contracts are never on the same indifference curve of both agents:
the curves cross at most once. -/
theorem claim_7_single_crossing (hsc : M.r1 < M.p0) :
    (∀ x y : Pair, y.hi - y.lo < x.hi - x.lo → M.bestHigh y ≤ M.bestHigh x →
      M.bestLow y < M.bestLow x) ∧
    ∀ x y : Pair, M.bestHigh x = M.bestHigh y → M.bestLow x = M.bestLow y → x = y := by
  have key : ∀ x y : Pair, y.hi - y.lo < x.hi - x.lo → M.bestHigh y ≤ M.bestHigh x →
      M.bestLow y < M.bestLow x := by
    intro x y hg h
    have hr := M.r_lt
    have hp := M.p_lt
    have hD : 0 < (x.hi - x.lo) - (y.hi - y.lo) := by linarith
    have a1 : M.bestLow y - y.lo + M.p0 * ((x.hi - x.lo) - (y.hi - y.lo)) ≤
        M.bestLow x - x.lo := by
      have h1 : M.vLow x false ≤ M.bestLow x := le_max_left _ _
      have h2 : M.vLow x true ≤ M.bestLow x := le_max_right _ _
      simp only [vLow, pLow, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] at h1 h2
      have h3 : M.bestLow y ≤ M.bestLow x - x.lo + y.lo -
          M.p0 * ((x.hi - x.lo) - (y.hi - y.lo)) := by
        refine max_le ?_ ?_ <;>
          simp only [vLow, pLow, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
      linarith
    have a2 : M.bestHigh x - x.lo ≤
        M.bestHigh y - y.lo + M.r1 * ((x.hi - x.lo) - (y.hi - y.lo)) := by
      have h1 : M.vHigh y false ≤ M.bestHigh y := le_max_left _ _
      have h2 : M.vHigh y true ≤ M.bestHigh y := le_max_right _ _
      simp only [vHigh, pHigh, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] at h1 h2
      have h3 : M.bestHigh x ≤ M.bestHigh y - y.lo + x.lo +
          M.r1 * ((x.hi - x.lo) - (y.hi - y.lo)) := by
        refine max_le ?_ ?_ <;>
          simp only [vHigh, pHigh, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
      linarith
    nlinarith
  refine ⟨key, fun x y hH hL => ?_⟩
  rcases lt_trichotomy (y.hi - y.lo) (x.hi - x.lo) with h | h | h
  · exact absurd hL (key x y h hH.symm.le).ne'
  · have e : ∀ z : Pair, M.bestLow z = z.lo + max (M.p0 * (z.hi - z.lo))
        (M.p1 * (z.hi - z.lo) - M.ψ) := by
      intro z
      rw [← max_add_add_left, bestLow]
      simp only [vLow, pLow, cost, Pair.mean, ↓reduceIte, Bool.false_eq_true]
      congr 1 <;> ring
    rw [e, e, h] at hL
    have hlo : x.lo = y.lo := by linarith
    have hhi : x.hi = y.hi := by linarith
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp only at hlo hhi
    rw [hlo, hhi]
  · exact absurd hL (key y x h hH.le).ne

/-- **Slopes of the indifference curves** (Laffont-Martimort, pp. 269-270). In the plane of the
utility after an accident and the utility without an accident, a curve on which a positive
probability `p` of no accident gives the constant expected utility `c` is a line with slope
`-(1 - p)/p`. The curve of each agent is flatter with effort than without, and with effort the
low-risk agent's curve is flatter than the high-risk agent's. -/
theorem claim_7_indifference_slopes (hr : 0 < M.r0) :
    (∀ (p c : ℝ) (x : Pair), 0 < p →
      (x.mean p = c ↔ x.hi = c / p + -((1 - p) / p) * x.lo)) ∧
      (1 - M.p1) / M.p1 < (1 - M.p0) / M.p0 ∧ (1 - M.r1) / M.r1 < (1 - M.r0) / M.r0 ∧
      (1 - M.p1) / M.p1 < (1 - M.r1) / M.r1 := by
  have key : ∀ a b : ℝ, 0 < a → a < b → (1 - b) / b < (1 - a) / a := fun a b h0 h => by
    rw [div_lt_div_iff₀ (h0.trans h) h0]; linarith
  have h1 := M.gap
  have h2 := M.risk
  refine ⟨fun p c x hp => ?_, key _ _ (by linarith) M.p_lt, key _ _ hr M.r_lt,
    key _ _ (hr.trans M.r_lt) h2⟩
  have e : c / p + -((1 - p) / p) * x.lo = (c - (1 - p) * x.lo) / p := by ring
  rw [e, eq_div_iff hp.ne', Pair.mean]
  constructor <;> intro h <;> linarith

end InsuranceModel

/-- The utility `√t` on `[0, ∞)`, with inverse `v²`. -/
noncomputable def rootUtility : Utility where
  transfers := Set.Ici 0
  levels := Set.Ici 0
  u := Real.sqrt
  h := fun v => v ^ 2
  transfers_convex := convex_Ici _
  u_mem := fun _ _ => Real.sqrt_nonneg _
  h_mem := fun v _ => sq_nonneg v
  h_u := fun _ ht => Real.sq_sqrt ht
  u_h := fun _ hv => Real.sqrt_sq hv
  h_strictMono := fun _ hv _ _ hvw => pow_lt_pow_left₀ hvw hv two_ne_zero
  h_convex := (strictConvexOn_pow (n := 2) le_rfl).convexOn

theorem rootUtility_riskAverse : rootUtility.RiskAverse := strictConvexOn_pow (n := 2) le_rfl

/-- Insurance with `u = √`, wealth `4` and damage `3`: utilities `2` and `1` without insurance. -/
noncomputable def rootInsurance (p0 p1 r0 r1 ψ ν : ℝ) (hψ : 0 < ψ) (h0 : 0 < ν) (h1 : ν < 1)
    (hr0 : 0 ≤ r0) (hr : r0 < r1) (hp : p0 < p1) (hrp : r1 < p1) (hp1 : p1 < 1)
    (hg : p1 - p0 < r1 - r0) (hs : ψ / (p1 - p0) ≤ 1) : InsuranceModel where
  U := rootUtility
  w := 4
  d := 3
  ψ := ψ
  ν := ν
  p0 := p0
  p1 := p1
  r0 := r0
  r1 := r1
  riskAverse := rootUtility_riskAverse
  w_mem := by change (0 : ℝ) ≤ 4; norm_num
  wd_mem := by change (0 : ℝ) ≤ 4 - 3; norm_num
  ψ_pos := hψ
  ν_pos := h0
  ν_lt := h1
  r0_nonneg := hr0
  r_lt := hr
  p_lt := hp
  risk := hrp
  p1_lt := hp1
  gap := hg
  stake := by
    have e1 : rootUtility.u 4 = 2 := by
      change √4 = 2; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have e2 : rootUtility.u (4 - 3) = 1 := by change √(4 - 3) = 1; norm_num
    rw [e1, e2]; linarith

/-- The first family of examples: `π(θ, ·) = (2/5, 3/5)`, `π(θ̄, ·) = (1/10, 2/5)`, `ψ = 1/10`. -/
noncomputable def rootInsuranceA (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : InsuranceModel :=
  rootInsurance (2 / 5) (3 / 5) (1 / 10) (2 / 5) (1 / 10) ν (by norm_num) h0 h1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The second example: `π(θ, ·) = (1/5, 1/2)`, `π(θ̄, ·) = (0, 2/5)`, `ψ = 3/25`, `ν = 1/10`. Here
`π(θ, 0) < π(θ̄, 1)`. -/
noncomputable def rootInsuranceB : InsuranceModel :=
  rootInsurance (1 / 5) (1 / 2) 0 (2 / 5) (3 / 25) (1 / 10) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem rootUtility_four : rootUtility.u 4 = 2 := by
  change √4 = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem rootUtility_one : rootUtility.u (4 - 3) = 1 := by
  change √(4 - 3) = 1
  norm_num

theorem rootUtility_deriv : ∀ v ∈ interior rootUtility.levels,
    HasDerivAt rootUtility.h (2 * v) v := fun v _ => by
  change HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v
  simpa using hasDerivAt_pow 2 v

theorem rootUtility_inner {v : ℝ} (h : 0 < v) : v ∈ interior rootUtility.levels := by
  change v ∈ interior (Set.Ici (0 : ℝ))
  rw [interior_Ici]; exact h

theorem rootInsuranceA_smooth (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) :
    (rootInsuranceA ν h0 h1).Smooth fun v => 2 * v :=
  ⟨rootUtility_deriv,
    rootUtility_inner (by change 0 < rootUtility.u 4; rw [rootUtility_four]; norm_num),
    rootUtility_inner (by change 0 < rootUtility.u (4 - 3); rw [rootUtility_one]; norm_num)⟩

theorem rootInsuranceB_smooth : rootInsuranceB.Smooth fun v => 2 * v :=
  ⟨rootUtility_deriv,
    rootUtility_inner (by change 0 < rootUtility.u 4; rw [rootUtility_four]; norm_num),
    rootUtility_inner (by change 0 < rootUtility.u (4 - 3); rw [rootUtility_one]; norm_num)⟩

theorem rootInsuranceA_values (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) :
    (rootInsuranceA ν h0 h1).kLow = 1 / 2 ∧ (rootInsuranceA ν h0 h1).stakeGap = 1 ∧
      (rootInsuranceA ν h0 h1).base = 8 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · change (1 / 10 : ℝ) / (3 / 5 - 2 / 5) = _; norm_num
  · change rootUtility.u 4 - rootUtility.u (4 - 3) = 1
    rw [rootUtility_four, rootUtility_one]; norm_num
  · change 3 / 5 * rootUtility.u 4 + (1 - 3 / 5) * rootUtility.u (4 - 3) = _
    rw [rootUtility_four, rootUtility_one]; norm_num

theorem rootInsuranceB_values : rootInsuranceB.kLow = 2 / 5 ∧ rootInsuranceB.stakeGap = 1 ∧
    rootInsuranceB.base = 3 / 2 ∧ rootInsuranceB.kHigh = 3 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (3 / 25 : ℝ) / (1 / 2 - 1 / 5) = _; norm_num
  · change rootUtility.u 4 - rootUtility.u (4 - 3) = 1
    rw [rootUtility_four, rootUtility_one]; norm_num
  · change 1 / 2 * rootUtility.u 4 + (1 - 1 / 2) * rootUtility.u (4 - 3) = _
    rw [rootUtility_four, rootUtility_one]; norm_num
  · change (3 / 25 : ℝ) / (2 / 5 - 0) = _; norm_num

/-- With `u = √` the slope of the cost is affine and does not depend on the risk that the high-risk
agent bears. -/
theorem root_slope (M : InsuranceModel) (g : ℝ) : M.riskSlope (fun v => 2 * v) g =
    2 * ((1 - M.ν) * (M.p1 * (1 - M.p1)) * g -
      M.ν * (M.p1 - M.r1) * (M.base - (M.p1 - M.r1) * g)) ∧
    M.riskSlopeAS (fun v => 2 * v) g = M.riskSlope (fun v => 2 * v) g := by
  simp only [InsuranceModel.riskSlope, InsuranceModel.riskSlopeAS, InsuranceModel.menuAt,
    InsuranceModel.menuAS]
  constructor <;> ring

/-- **The high-risk agent's participation constraint can bind** (Laffont-Martimort, p. 272: "note
first that the participation constraint is slack"). In this example every assumption of the section
holds, with (7.27) strict and `π(θ̄, 1) ≤ π(θ, 0)`, and at the unique optimum the low-risk agent
gets no insurance at all and the high-risk agent only his reservation utility. -/
theorem participation_slack_printed_false : ∃ M : InsuranceModel, M.r1 ≤ M.p0 ∧
    M.kLow < M.stakeGap ∧ M.LevelOptimal (M.menuAt M.stakeGap) ∧
      (M.menuAt M.stakeGap).L = M.autarky ∧
      M.vHigh (M.menuAt M.stakeGap).H true = M.reserveHigh := by
  let M := rootInsuranceA (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, h3⟩ := rootInsuranceA_values (1 / 2) (by norm_num) (by norm_num)
  have hlt : M.kLow < M.stakeGap := by rw [h1, h2]; norm_num
  have hsc : M.r1 ≤ M.p0 := by change (2 / 5 : ℝ) ≤ 2 / 5; norm_num
  have hmin : MinOn M.riskCost M.kLow M.stakeGap M.stakeGap := by
    refine ((rootInsuranceA_smooth _ _ _).min_iff ⟨hlt.le, le_rfl⟩).2
      ⟨fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
    rw [(root_slope M _).1, h2, h3]
    change 2 * ((1 - 1 / 2) * (3 / 5 * (1 - 3 / 5)) * 1 -
      1 / 2 * (3 / 5 - 2 / 5) * (8 / 5 - (3 / 5 - 2 / 5) * (1 : ℝ))) ≤ 0
    norm_num
  refine ⟨M, hsc, hlt, (M.insurance_optimal_iff hsc _).2 ⟨_, hmin, rfl⟩, ?_, ?_⟩
  · have e1 : (M.menuAt M.stakeGap).L.hi = M.autarky.hi := by
      simp only [InsuranceModel.menuAt, InsuranceModel.base, InsuranceModel.stakeGap, Pair.mean,
        InsuranceModel.autarky]; ring
    have e2 : (M.menuAt M.stakeGap).L.lo = M.autarky.lo := by
      simp only [InsuranceModel.menuAt, InsuranceModel.base, InsuranceModel.stakeGap, Pair.mean,
        InsuranceModel.autarky]; ring
    exact congrArg₂ Pair.mk e1 e2
  · have := M.reserveHigh_eq
    simp only [InsuranceModel.vHigh, InsuranceModel.pHigh, InsuranceModel.cost, ↓reduceIte,
      (M.menuAt_mean M.stakeGap).2.1]
    linarith

/-- **`Δu^SB > Δu^AS` fails when `h'` is convex but not strictly** (Laffont-Martimort, p. 274). With
`u = √`, `h'` is linear, all constraints treated as slack in the book are slack, and the low-risk
agent bears exactly the same risk with and without moral hazard. -/
theorem claim_7_more_risk_printed_false : ∃ M : InsuranceModel, ∃ dh : ℝ → ℝ, ∃ g : ℝ,
    M.Smooth dh ∧ ConvexOn ℝ (interior M.U.levels) dh ∧ M.r1 ≤ M.p0 ∧ M.kLow < g ∧
      g < M.stakeGap ∧ MinOn M.riskCost M.kLow M.stakeGap g ∧
      MinOn M.riskCostAS 0 M.stakeGap g := by
  let M := rootInsuranceA (2 / 5) (by norm_num) (by norm_num)
  have hs := rootInsuranceA_smooth (2 / 5) (by norm_num) (by norm_num)
  obtain ⟨h1, h2, h3⟩ := rootInsuranceA_values (2 / 5) (by norm_num) (by norm_num)
  have g1 : M.kLow < 4 / 5 := by rw [h1]; norm_num
  have g2 : (4 / 5 : ℝ) < M.stakeGap := by rw [h2]; norm_num
  have hz : M.riskSlope (fun v => 2 * v) (4 / 5) = 0 := by
    rw [(root_slope M _).1, h3]
    change 2 * ((1 - 2 / 5) * (3 / 5 * (1 - 3 / 5)) * (4 / 5) -
      2 / 5 * (3 / 5 - 2 / 5) * (8 / 5 - (3 / 5 - 2 / 5) * (4 / 5 : ℝ))) = 0
    norm_num
  refine ⟨M, _, 4 / 5, hs, ?_, ?_, g1, g2, ?_, ?_⟩
  · exact ⟨M.U.levels_convex.interior, fun x _ y _ a b _ _ _ => by
      simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩
  · change (2 / 5 : ℝ) ≤ 2 / 5; norm_num
  · exact (hs.min_iff ⟨g1.le, g2.le⟩).2 ⟨fun _ => hz.ge, fun _ => hz.le⟩
  · refine (hs.as_min_iff ⟨by norm_num, g2.le⟩).2 ?_
    rw [(root_slope M _).2]
    exact ⟨fun _ => hz.ge, fun _ => hz.le⟩

/-- **The omitted constraint can fail** (Laffont-Martimort, p. 268: "neglecting the other
constraints which will be checked only ex post"). In this example all numbered assumptions
(7.25)-(7.32) hold but `π(θ, 0) < π(θ̄, 1)`. The unique solution of the reduced problem is not
feasible: the low-risk agent would rather take the contract of the high-risk agent and exert no
effort, although he would not take it with effort. -/
theorem claim_7_joint_deviation : ∃ M : InsuranceModel, M.p0 < M.r1 ∧ M.kLow < M.stakeGap ∧
    ∃ x, (M.ReducedFeasible x ∧ ∀ y, M.ReducedFeasible y → M.levelCost x ≤ M.levelCost y) ∧
      ¬ M.LevelFeasible x ∧ M.vLow x.L true < M.vLow x.H false ∧
      M.vLow x.H true ≤ M.vLow x.L true := by
  let M := rootInsuranceB
  obtain ⟨h1, h2, h3, h4⟩ : M.kLow = 2 / 5 ∧ M.stakeGap = 1 ∧ M.base = 3 / 2 ∧
    M.kHigh = 3 / 10 := rootInsuranceB_values
  have hlt : M.kLow < M.stakeGap := by rw [h1, h2]; norm_num
  have hmin : MinOn M.riskCost M.kLow M.stakeGap M.kLow := by
    refine (rootInsuranceB_smooth.min_iff ⟨le_rfl, hlt.le⟩).2
      ⟨fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩
    rw [(root_slope M _).1, h1, h3]
    change (0 : ℝ) ≤ 2 * ((1 - 1 / 10) * (1 / 2 * (1 - 1 / 2)) * (2 / 5) -
      1 / 10 * (1 / 2 - 2 / 5) * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5)))
    norm_num
  have e1 : M.vLow (M.menuAt M.kLow).L true = 3 / 2 - 3 / 25 := by
    simp only [InsuranceModel.vLow, InsuranceModel.pLow, InsuranceModel.cost, ↓reduceIte,
      (M.menuAt_mean M.kLow).1, h3]
    rfl
  have e2 : M.vLow (M.menuAt M.kLow).H false = 7 / 5 := by
    simp only [InsuranceModel.vLow, InsuranceModel.pLow, InsuranceModel.cost, ↓reduceIte,
      Bool.false_eq_true, InsuranceModel.menuAt, Pair.mean, h1, h3, h4]
    change 1 / 5 * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) + (1 - 2 / 5) * (3 / 10)) +
      (1 - 1 / 5) * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) - 2 / 5 * (3 / 10)) - 0 = (7 / 5 : ℝ)
    norm_num
  have e3 : M.vLow (M.menuAt M.kLow).H true = 3 / 2 - 1 / 100 - 3 / 25 := by
    simp only [InsuranceModel.vLow, InsuranceModel.pLow, InsuranceModel.cost, ↓reduceIte,
      InsuranceModel.menuAt, Pair.mean, h1, h3, h4]
    change 1 / 2 * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) + (1 - 2 / 5) * (3 / 10)) +
      (1 - 1 / 2) * (3 / 2 - (1 / 2 - 2 / 5) * (2 / 5) - 2 / 5 * (3 / 10)) - 3 / 25 = (_ : ℝ)
    norm_num
  refine ⟨M, by change (1 / 5 : ℝ) < 2 / 5; norm_num, hlt, M.menuAt M.kLow,
    (M.reduced_optimal_iff _).2 ⟨_, hmin, rfl⟩, fun h => ?_, ?_, ?_⟩
  · have := h.2.2.2.2 false
    rw [e1, e2] at this; norm_num at this
  · rw [e1, e2]; norm_num
  · rw [e1, e3]; norm_num

/-- **Single crossing fails without `π(θ, 0) > π(θ̄, 1)`** (Laffont-Martimort, p. 265: the indirect
utility can fail to satisfy the Spence-Mirrlees property). In the same example two different
contracts lie on the same indifference curve of both agents. -/
theorem claim_7_single_crossing_fails : ∃ M : InsuranceModel, ∃ x y : Pair,
    x.InSet M.U.levels ∧ y.InSet M.U.levels ∧ x ≠ y ∧ M.bestHigh x = M.bestHigh y ∧
      M.bestLow x = M.bestLow y := by
  have hH : ∀ a b : ℝ, rootInsuranceB.bestHigh ⟨a, b⟩ =
      max (0 * a + (1 - 0) * b - 0) (2 / 5 * a + (1 - 2 / 5) * b - 3 / 25) := fun _ _ => rfl
  have hL : ∀ a b : ℝ, rootInsuranceB.bestLow ⟨a, b⟩ =
      max (1 / 5 * a + (1 - 1 / 5) * b - 0) (1 / 2 * a + (1 - 1 / 2) * b - 3 / 25) :=
    fun _ _ => rfl
  refine ⟨rootInsuranceB, ⟨13 / 10, 1⟩, ⟨37 / 25, 22 / 25⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by change (0 : ℝ) ≤ _; norm_num, by change (0 : ℝ) ≤ _; norm_num⟩
  · exact ⟨by change (0 : ℝ) ≤ _; norm_num, by change (0 : ℝ) ≤ _; norm_num⟩
  · intro h
    have := congrArg Pair.lo h
    norm_num at this
  · rw [hH, hH, max_eq_left (by norm_num), max_eq_right (by norm_num)]; norm_num
  · rw [hL, hL, max_eq_left (by norm_num), max_eq_right (by norm_num)]; norm_num

/-! ### A logarithmic example -/

/-- Insurance with `u(t) = log(1 + t)`, `w = d = e - 1`, the probabilities of `rootInsuranceA`, and
`ν = 9/20`. -/
noncomputable def logInsurance : InsuranceModel where
  U := logUtility
  w := Real.exp 1 - 1
  d := Real.exp 1 - 1
  ψ := 1 / 10
  ν := 9 / 20
  p0 := 2 / 5
  p1 := 3 / 5
  r0 := 1 / 10
  r1 := 2 / 5
  riskAverse := logUtility_riskAverse
  w_mem := by
    change -1 < Real.exp 1 - 1
    linarith [Real.exp_pos 1]
  wd_mem := by
    change -1 < Real.exp 1 - 1 - (Real.exp 1 - 1)
    linarith
  ψ_pos := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  r0_nonneg := by norm_num
  r_lt := by norm_num
  p_lt := by norm_num
  risk := by norm_num
  p1_lt := by norm_num
  gap := by norm_num
  stake := by
    change _ ≤ Real.log (1 + (Real.exp 1 - 1)) - Real.log (1 + (Real.exp 1 - 1 - (Real.exp 1 - 1)))
    rw [add_sub_cancel, Real.log_exp, sub_self, add_zero, Real.log_one]
    norm_num

theorem logInsurance_values : logInsurance.kLow = 1 / 2 ∧ logInsurance.stakeGap = 1 ∧
    logInsurance.base = 3 / 5 ∧ logInsurance.kHigh = 1 / 3 := by
  have e1 : logUtility.u (Real.exp 1 - 1) = 1 := by
    change Real.log (1 + (Real.exp 1 - 1)) = 1
    rw [add_sub_cancel, Real.log_exp]
  have e2 : logUtility.u (Real.exp 1 - 1 - (Real.exp 1 - 1)) = 0 := by
    change Real.log (1 + (Real.exp 1 - 1 - (Real.exp 1 - 1))) = 0
    rw [sub_self, add_zero, Real.log_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 / 10 : ℝ) / (3 / 5 - 2 / 5) = _; norm_num
  · change logUtility.u (Real.exp 1 - 1) - logUtility.u (Real.exp 1 - 1 - (Real.exp 1 - 1)) = 1
    rw [e1, e2]; norm_num
  · change 3 / 5 * logUtility.u (Real.exp 1 - 1) +
      (1 - 3 / 5) * logUtility.u (Real.exp 1 - 1 - (Real.exp 1 - 1)) = _
    rw [e1, e2]; norm_num
  · change (1 / 10 : ℝ) / (2 / 5 - 1 / 10) = _; norm_num

theorem logInsurance_smooth : logInsurance.Smooth Real.exp := by
  have h : interior logInsurance.U.levels = Set.univ := interior_univ
  exact ⟨fun v _ => (Real.hasDerivAt_exp v).sub_const 1, by rw [h]; trivial, by rw [h]; trivial⟩

/-- **The comparison theorem is not vacuous.** In the logarithmic example `h' = exp` is strictly
convex, `π(θ̄, 1) ≤ π(θ, 0)`, the constraints (7.43) and (7.25) are slack at the unique optimum, and
the low-risk agent bears strictly more risk than under pure adverse selection. -/
theorem logInsurance_spec : logInsurance.r1 ≤ logInsurance.p0 ∧
    StrictConvexOn ℝ (interior logInsurance.U.levels) Real.exp ∧
    ∃ gAS gSB, MinOn logInsurance.riskCostAS 0 logInsurance.stakeGap gAS ∧
      MinOn logInsurance.riskCost logInsurance.kLow logInsurance.stakeGap gSB ∧
      0 < gAS ∧ gAS < gSB ∧ logInsurance.kLow < gSB ∧ gSB < logInsurance.stakeGap := by
  obtain ⟨v1, v2, v3, v4⟩ := logInsurance_values
  have hs := logInsurance_smooth
  have hc : StrictConvexOn ℝ (interior logInsurance.U.levels) Real.exp := by
    have h : interior logInsurance.U.levels = Set.univ := interior_univ
    rw [h]; exact strictConvexOn_exp
  have hlt : logInsurance.kLow < logInsurance.stakeGap := by rw [v1, v2]; norm_num
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have pw : ∀ (x c : ℝ) (n : ℕ), n ≠ 0 → 0 < c → Real.exp (n * x) < c ^ n → Real.exp x < c := by
    intro x c n hn hc0 h
    rw [Real.exp_nat_mul] at h
    exact lt_of_pow_lt_pow_left₀ n hc0.le h
  have x5 : Real.exp (1 / 2) < 83 / 50 := pw _ _ 2 two_ne_zero (by norm_num) (by
    rw [show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num]; norm_num; linarith)
  have three : Real.exp 3 < 201 / 10 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ e2 (Real.exp_pos 1).le (by norm_num)
      _ < 201 / 10 := by norm_num
  have x3 : Real.exp (3 / 10) < 34 / 25 := pw _ _ 10 (by norm_num) (by norm_num) (by
    rw [show ((10 : ℕ) : ℝ) * (3 / 10) = 3 by norm_num]
    exact three.trans (by norm_num))
  have x6 : Real.exp (3 / 5) < 183 / 100 := pw _ _ 5 (by norm_num) (by norm_num) (by
    rw [show ((5 : ℕ) : ℝ) * (3 / 5) = 3 by norm_num]
    exact three.trans (by norm_num))
  have x8 : Real.exp (4 / 5) - Real.exp (3 / 10) < 9 / 10 := by
    have : Real.exp (4 / 5) = Real.exp (3 / 10) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos (3 / 10), Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  have y5 : 13 / 8 ≤ Real.exp (1 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    norm_num at this ⊢; linarith
  obtain ⟨gAS, hA, -⟩ := logInsurance.as_existsUnique
  obtain ⟨gSB, hS, -⟩ := logInsurance.risk_existsUnique
  have hk : logInsurance.kLow < gSB := by
    rw [InsuranceModel.equation_7_43_slack_iff hs hS hlt]
    have hj := (InsuranceModel.equation_7_46 hs (g := logInsurance.kLow)
      ⟨le_rfl, hlt.le⟩).1 hc.convexOn
    have e0 : logInsurance.base - (logInsurance.p1 - logInsurance.r1) * logInsurance.kLow =
        1 / 2 := by
      rw [v3, v1]; change 3 / 5 - (3 / 5 - 2 / 5) * (1 / 2) = (1 / 2 : ℝ); norm_num
    rw [e0] at hj
    have l1 : (logInsurance.menuAt logInsurance.kLow).L.hi = 4 / 5 := by
      simp only [InsuranceModel.menuAt, v3, v1]
      change 3 / 5 + (1 - 3 / 5) * (1 / 2) = (4 / 5 : ℝ); norm_num
    have l2 : (logInsurance.menuAt logInsurance.kLow).L.lo = 3 / 10 := by
      simp only [InsuranceModel.menuAt, v3, v1]
      change 3 / 5 - 3 / 5 * (1 / 2) = (3 / 10 : ℝ); norm_num
    rw [InsuranceModel.riskSlope, l1, l2]
    have n1 : (1 - logInsurance.ν) * (logInsurance.p1 * (1 - logInsurance.p1)) = 33 / 250 := by
      change (1 - 9 / 20) * (3 / 5 * (1 - 3 / 5)) = (_ : ℝ); norm_num
    have n2 : logInsurance.ν * (logInsurance.p1 - logInsurance.r1) = 9 / 100 := by
      change 9 / 20 * (3 / 5 - 2 / 5) = (_ : ℝ); norm_num
    rw [n1, n2]
    linarith
  have hG : gSB < logInsurance.stakeGap := by
    rw [(InsuranceModel.participation_slack_iff hs hS hlt).2]
    have l1 : (logInsurance.menuAt logInsurance.stakeGap).L.hi = 1 := by
      simp only [InsuranceModel.menuAt, v3, v2]
      change 3 / 5 + (1 - 3 / 5) * 1 = (1 : ℝ); norm_num
    have l2 : (logInsurance.menuAt logInsurance.stakeGap).L.lo = 0 := by
      simp only [InsuranceModel.menuAt, v3, v2]
      change 3 / 5 - 3 / 5 * 1 = (0 : ℝ); norm_num
    have l3 : (logInsurance.menuAt logInsurance.stakeGap).H.hi = 3 / 5 := by
      simp only [InsuranceModel.menuAt, v3, v2, v4]
      change 3 / 5 - (3 / 5 - 2 / 5) * 1 + (1 - 2 / 5) * (1 / 3) = (3 / 5 : ℝ); norm_num
    have l4 : (logInsurance.menuAt logInsurance.stakeGap).H.lo ≤ 3 / 5 := by
      simp only [InsuranceModel.menuAt, v3, v2, v4]
      change 3 / 5 - (3 / 5 - 2 / 5) * 1 - 2 / 5 * (1 / 3) ≤ (3 / 5 : ℝ); norm_num
    have l5 := (Real.exp_le_exp.2 l4).trans_lt x6
    rw [InsuranceModel.riskSlope, l1, l2, l3, Real.exp_zero]
    change 0 < (1 - 9 / 20) * (3 / 5 * (1 - 3 / 5)) * (Real.exp 1 - 1) -
      9 / 20 * (3 / 5 - 2 / 5) * (2 / 5 * Real.exp (3 / 5) + (1 - 2 / 5) * _)
    nlinarith
  have hw := InsuranceModel.claim_7_more_risk hs hA hS
  have hAG : gAS < logInsurance.stakeGap := (hw.1 hc.convexOn).trans_lt hG
  exact ⟨by change (2 / 5 : ℝ) ≤ 2 / 5; norm_num, hc, gAS, gSB, hA, hS,
    (InsuranceModel.equation_7_47 hs hA).1, hw.2.1 hc hAG, hk, hG⟩

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# When is the marginal cost of utility convex? (Footnote 9, p. 273)

Laffont and Martimort, p. 273. For a utility `u` with inverse `h`, `h' = 1/u'(h)`. The footnote says
that `h'` is convex when prudence is less than three times risk aversion, `p_u < 3 r_u`, and that
this holds for every utility with constant relative risk aversion.

* `footnote_7_9`: `p_u < 3 r_u` makes `h'` strictly convex, `p_u = 3 r_u` makes it affine at the
  margin, and `p_u > 3 r_u` makes it strictly concave;
* `footnote_7_9_crra`: with constant relative risk aversion `ρ > 0` the condition holds iff
  `ρ > 1/2`;
* `footnote_7_9_printed_false`: for `ρ = 1/3` the condition fails and `h'` is not convex.
-/

namespace Incentives.MixedModels

open Incentives.MoralHazard

/-- The absolute risk aversion `-u''/u'`. -/
noncomputable def riskAversionCoeff (u1 u2 : ℝ → ℝ) (x : ℝ) : ℝ := -u2 x / u1 x

/-- The absolute prudence `-u'''/u''`. -/
noncomputable def prudenceCoeff (u2 u3 : ℝ → ℝ) (x : ℝ) : ℝ := -u3 x / u2 x

/-- A utility on an open interval `X` with three derivatives `u1 > 0`, `u2 < 0`, `u3`, and its
inverse `h` on the open interval `J` of utility levels. -/
structure ThriceUtility (X J : Set ℝ) (u u1 u2 u3 h : ℝ → ℝ) : Prop where
  convex : Convex ℝ J
  isOpen : IsOpen J
  h_mem : ∀ v ∈ J, h v ∈ X
  d1 : ∀ x ∈ X, HasDerivAt u (u1 x) x
  d2 : ∀ x ∈ X, HasDerivAt u1 (u2 x) x
  d3 : ∀ x ∈ X, HasDerivAt u2 (u3 x) x
  pos : ∀ x ∈ X, 0 < u1 x
  neg : ∀ x ∈ X, u2 x < 0
  dh : ∀ v ∈ J, HasDerivAt h (1 / u1 (h v)) v

namespace ThriceUtility

variable {X J : Set ℝ} {u u1 u2 u3 h : ℝ → ℝ}

/-- The second derivative of `h` is `-u''/u'³`. -/
theorem second (H : ThriceUtility X J u u1 u2 u3 h) {v : ℝ} (hv : v ∈ J) :
    HasDerivAt (fun v => 1 / u1 (h v)) (-u2 (h v) / u1 (h v) ^ 3) v := by
  have hx := H.h_mem v hv
  have hne := (H.pos _ hx).ne'
  have := (((H.d2 _ hx).comp v (H.dh v hv)).inv hne)
  simp only [one_div]
  refine this.congr_deriv ?_
  simp only [Function.comp]
  field_simp

/-- The third derivative of `h` is `(3 u''² - u' u''')/u'⁵`. -/
theorem third (H : ThriceUtility X J u u1 u2 u3 h) {v : ℝ} (hv : v ∈ J) :
    HasDerivAt (fun v => -u2 (h v) / u1 (h v) ^ 3)
      ((3 * u2 (h v) ^ 2 - u1 (h v) * u3 (h v)) / u1 (h v) ^ 5) v := by
  have hx := H.h_mem v hv
  have hne := (H.pos _ hx).ne'
  have a := ((H.d3 _ hx).comp v (H.dh v hv)).neg
  have b := ((H.d2 _ hx).comp v (H.dh v hv)).pow 3
  have := a.div b (pow_ne_zero 3 hne)
  refine this.congr_deriv ?_
  simp only [Function.comp, Pi.neg_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- The sign of the third derivative of `h` is the sign of `3 r_u - p_u`. -/
theorem sign (H : ThriceUtility X J u u1 u2 u3 h) {x : ℝ} (hx : x ∈ X) :
    (prudenceCoeff u2 u3 x < 3 * riskAversionCoeff u1 u2 x ↔ 0 < 3 * u2 x ^ 2 - u1 x * u3 x) ∧
      (3 * riskAversionCoeff u1 u2 x < prudenceCoeff u2 u3 x ↔
        3 * u2 x ^ 2 - u1 x * u3 x < 0) := by
  have h1 := H.pos x hx
  have h2 := H.neg x hx
  have e : 3 * riskAversionCoeff u1 u2 x - prudenceCoeff u2 u3 x =
      (3 * u2 x ^ 2 - u1 x * u3 x) / (u1 x * -u2 x) := by
    have := h1.ne'
    have := h2.ne
    simp only [riskAversionCoeff, prudenceCoeff]
    field_simp
    ring
  have h3 : 0 < u1 x * -u2 x := mul_pos h1 (neg_pos.2 h2)
  constructor
  · rw [← sub_pos, e, div_pos_iff_of_pos_right h3]
  · rw [← sub_neg, e, div_neg_iff]
    constructor
    · rintro (h | h)
      · exact absurd h.2 (not_lt.2 h3.le)
      · exact h.1
    · exact fun h => Or.inr ⟨h, h3⟩

end ThriceUtility

/-- **Footnote 9** (Laffont-Martimort, p. 273), first claim, "we let the reader check". If
`p_u < 3 r_u` everywhere, the marginal cost of utility `h' = 1/u'(h)` is strictly convex. If
`p_u > 3 r_u` everywhere, it is strictly concave. -/
theorem footnote_7_9 {X J : Set ℝ} {u u1 u2 u3 h : ℝ → ℝ} (H : ThriceUtility X J u u1 u2 u3 h) :
    ((∀ x ∈ X, prudenceCoeff u2 u3 x < 3 * riskAversionCoeff u1 u2 x) →
      StrictConvexOn ℝ J fun v => 1 / u1 (h v)) ∧
    ((∀ x ∈ X, 3 * riskAversionCoeff u1 u2 x < prudenceCoeff u2 u3 x) →
      StrictConcaveOn ℝ J fun v => 1 / u1 (h v)) := by
  have hc : ContinuousOn (fun v => 1 / u1 (h v)) J :=
    fun v hv => (H.second hv).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun v => -u2 (h v) / u1 (h v) ^ 3) J :=
    fun v hv => (H.third hv).continuousAt.continuousWithinAt
  have hd : ∀ v ∈ J, deriv (fun v => 1 / u1 (h v)) v = -u2 (h v) / u1 (h v) ^ 3 :=
    fun v hv => (H.second hv).deriv
  have hi : interior J = J := H.isOpen.interior_eq
  constructor
  · intro hp
    refine StrictMonoOn.strictConvexOn_of_deriv H.convex hc ?_
    rw [hi]
    have : StrictMonoOn (fun v => -u2 (h v) / u1 (h v) ^ 3) J := by
      refine strictMonoOn_of_deriv_pos H.convex hc2 fun v hv => ?_
      rw [hi] at hv
      rw [(H.third hv).deriv]
      have hx := H.h_mem v hv
      exact div_pos ((H.sign hx).1.1 (hp _ hx)) (pow_pos (H.pos _ hx) 5)
    exact fun a ha b hb hab => by rw [hd a ha, hd b hb]; exact this ha hb hab
  · intro hp
    refine StrictAntiOn.strictConcaveOn_of_deriv H.convex hc ?_
    rw [hi]
    have : StrictAntiOn (fun v => -u2 (h v) / u1 (h v) ^ 3) J := by
      refine strictAntiOn_of_deriv_neg H.convex hc2 fun v hv => ?_
      rw [hi] at hv
      rw [(H.third hv).deriv]
      have hx := H.h_mem v hv
      exact div_neg_of_neg_of_pos ((H.sign hx).2.1 (hp _ hx)) (pow_pos (H.pos _ hx) 5)
    exact fun a ha b hb hab => by rw [hd a ha, hd b hb]; exact this ha hb hab

/-- **Footnote 9** (Laffont-Martimort, p. 273), second claim, corrected. A utility with constant
relative risk aversion `ρ > 0` has marginal utility `x^(-ρ)`. Its risk aversion is `ρ/x`, its
prudence `(ρ + 1)/x`, and the condition `p_u < 3 r_u` holds iff `ρ > 1/2`; it is reversed iff
`ρ < 1/2`. -/
theorem footnote_7_9_crra {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x ^ (-ρ)) (-ρ * x ^ (-ρ - 1)) x ∧
      HasDerivAt (fun x : ℝ => -ρ * x ^ (-ρ - 1)) (ρ * (ρ + 1) * x ^ (-ρ - 2)) x ∧
      riskAversionCoeff (fun x => x ^ (-ρ)) (fun x => -ρ * x ^ (-ρ - 1)) x = ρ / x ∧
      prudenceCoeff (fun x => -ρ * x ^ (-ρ - 1)) (fun x => ρ * (ρ + 1) * x ^ (-ρ - 2)) x =
        (ρ + 1) / x ∧
      ((ρ + 1) / x < 3 * (ρ / x) ↔ 1 / 2 < ρ) ∧ (3 * (ρ / x) < (ρ + 1) / x ↔ ρ < 1 / 2) := by
  have p0 := Real.rpow_pos_of_pos hx (-ρ)
  have e1 : x ^ (-ρ - 1) = x ^ (-ρ) / x := by rw [Real.rpow_sub_one hx.ne']
  have e2 : x ^ (-ρ - 2) = x ^ (-ρ) / x ^ 2 := by
    rw [Real.rpow_sub hx]; norm_num
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hx.ne'), ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Real.hasDerivAt_rpow_const (p := -ρ - 1)
      (Or.inl hx.ne')).const_mul (-ρ)).congr_deriv ?_
    rw [show -ρ - 1 - 1 = -ρ - 2 by ring]; ring
  · simp only [riskAversionCoeff, e1]
    field_simp
  · simp only [prudenceCoeff, e1, e2]
    field_simp
  · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hx]
    constructor <;> intro h <;> linarith
  · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hx]
    constructor <;> intro h <;> linarith

/-- The utility `u(x) = (3/2) x^(2/3)` on `x > 0`, with constant relative risk aversion `1/3`, and
its inverse `h(v) = (2v/3)^(3/2)`. -/
theorem thirdRoot_utility : ThriceUtility (Set.Ioi 0) (Set.Ioi 0)
    (fun x => 3 / 2 * x ^ (2 / 3 : ℝ)) (fun x => x ^ (-(1 / 3) : ℝ))
    (fun x => -(1 / 3) * x ^ (-(1 / 3) - 1 : ℝ))
    (fun x => 1 / 3 * (1 / 3 + 1) * x ^ (-(1 / 3) - 2 : ℝ))
    (fun v => (2 / 3 * v) ^ (3 / 2 : ℝ)) := by
  refine ⟨convex_Ioi 0, isOpen_Ioi, fun v hv => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => Real.rpow_pos_of_pos hx _, fun x hx => ?_, fun v hv => ?_⟩
  · exact Real.rpow_pos_of_pos (mul_pos (by norm_num) hv) _
  · refine ((Real.hasDerivAt_rpow_const (p := 2 / 3)
      (Or.inl (ne_of_gt hx))).const_mul (3 / 2)).congr_deriv ?_
    rw [show (2 / 3 - 1 : ℝ) = -(1 / 3) by norm_num]; ring
  · exact (footnote_7_9_crra (ρ := 1 / 3) (by norm_num) hx).1
  · exact (footnote_7_9_crra (ρ := 1 / 3) (by norm_num) hx).2.1
  · have := Real.rpow_pos_of_pos (show (0 : ℝ) < x from hx) (-(1 / 3) - 1)
    linarith
  · have hw : (0 : ℝ) < 2 / 3 * v := mul_pos (by norm_num) hv
    have h1 : HasDerivAt (fun v : ℝ => 2 / 3 * v) (2 / 3) v := by
      simpa using (hasDerivAt_id v).const_mul (2 / 3 : ℝ)
    refine (h1.rpow_const (p := 3 / 2) (Or.inl hw.ne')).congr_deriv ?_
    rw [← Real.rpow_mul hw.le, one_div, ← Real.rpow_neg hw.le]
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
      show (-(3 / 2 * -(1 / 3)) : ℝ) = 1 / 2 by norm_num]
    ring

/-- **Footnote 9 as printed is false** (Laffont-Martimort, p. 273): it says that `p_u < 3 r_u`, and
hence the convexity of `h'`, holds for every utility with constant relative risk aversion. With
relative risk aversion `1/3` the inequality is reversed everywhere and `h'` is not convex. -/
theorem footnote_7_9_printed_false : ∃ u1 u2 u3 h : ℝ → ℝ,
    ThriceUtility (Set.Ioi 0) (Set.Ioi 0) (fun x => 3 / 2 * x ^ (2 / 3 : ℝ)) u1 u2 u3 h ∧
      (∀ x : ℝ, 0 < x → x * riskAversionCoeff u1 u2 x = 1 / 3) ∧
      (∀ x : ℝ, 0 < x → 3 * riskAversionCoeff u1 u2 x < prudenceCoeff u2 u3 x) ∧
      ¬ ConvexOn ℝ (Set.Ioi 0) fun v => 1 / u1 (h v) := by
  have hr : ∀ x : ℝ, 0 < x → _ := fun x hx => footnote_7_9_crra (ρ := 1 / 3) (by norm_num) hx
  have h3 : ∀ x : ℝ, 0 < x → 3 * riskAversionCoeff (fun x => x ^ (-(1 / 3) : ℝ))
      (fun x => -(1 / 3) * x ^ (-(1 / 3) - 1 : ℝ)) x <
        prudenceCoeff (fun x => -(1 / 3) * x ^ (-(1 / 3) - 1 : ℝ))
          (fun x => 1 / 3 * (1 / 3 + 1) * x ^ (-(1 / 3) - 2 : ℝ)) x := by
    intro x hx
    rw [(hr x hx).2.2.1, (hr x hx).2.2.2.1]
    exact (hr x hx).2.2.2.2.2.2 (by norm_num)
  refine ⟨_, _, _, _, thirdRoot_utility, fun x hx => ?_, h3, fun hc => ?_⟩
  · rw [(hr x hx).2.2.1, mul_div_cancel₀ _ hx.ne']
  · have hs := (footnote_7_9 thirdRoot_utility).2 h3
    have one : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 one_pos
    have two : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 two_pos
    have a := hc.2 one two (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have b := hs.2 one two (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    exact absurd a (not_le.2 b)

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The disutility of effort in models of false moral hazard (Section 7.2.4)

Laffont and Martimort, p. 275: `ψ' > 0`, `ψ'' > 0`, `ψ''' ≥ 0`. Mimicking a less efficient type can
require a negative effort, so `ψ` has to be defined there. `EffortCost ψ ψ'` asks for a disutility
on the whole line whose derivative is nonnegative, increasing and convex. This covers the book's
assumptions on the line (`expEffort`) and also a disutility that is zero for `e ≤ 0`, where the
agent can always inflate the cost for free (`quadraticEffort`).
-/

namespace Incentives.MixedModels

/-- The disutility of effort `ψ` with derivative `ψ'` nonnegative, weakly increasing and convex on
the real line. -/
structure EffortCost (ψ ψ' : ℝ → ℝ) : Prop where
  deriv : ∀ e, HasDerivAt ψ (ψ' e) e
  nonneg : ∀ e, 0 ≤ ψ' e
  mono : Monotone ψ'
  convex : ConvexOn ℝ Set.univ ψ'

namespace EffortCost

variable {ψ ψ' : ℝ → ℝ}

theorem continuous_deriv (h : EffortCost ψ ψ') : Continuous ψ' :=
  continuousOn_univ.1 (h.convex.continuousOn isOpen_univ)

theorem monotone (h : EffortCost ψ ψ') : Monotone ψ :=
  monotone_of_hasDerivAt_nonneg h.deriv h.nonneg

/-- A marginal disutility that has started to increase keeps increasing strictly. -/
theorem lt_of_lt (h : EffortCost ψ ψ') {a b c : ℝ} (hab : ψ' a < ψ' b) (hbc : b < c) :
    ψ' b < ψ' c := by
  have hlt : a < b := by
    by_contra hc
    exact absurd (h.mono (not_lt.1 hc)) (not_le.2 hab)
  have := h.convex.slope_mono_adjacent (Set.mem_univ a) (Set.mem_univ c) hlt hbc
  have h1 : 0 < (ψ' b - ψ' a) / (b - a) := div_pos (by linarith) (by linarith)
  have h2 := h1.trans_le this
  rw [div_pos_iff_of_pos_right (by linarith)] at h2
  linarith

/-- If the marginal disutility is lower somewhere than at `b`, it is lower at every point to the
left of `b`. -/
theorem lt_of_exists (h : EffortCost ψ ψ') {b c : ℝ} (ha : ∃ a, ψ' a < ψ' b) (hc : c < b) :
    ψ' c < ψ' b := by
  obtain ⟨a, ha⟩ := ha
  rcases lt_or_ge (ψ' a) (ψ' c) with h1 | h1
  · exact h.lt_of_lt h1 hc
  · exact h1.trans_lt ha

/-- Increments of the marginal disutility over intervals of length `d ≥ 0` increase. -/
theorem increment_mono (h : EffortCost ψ ψ') {d : ℝ} (hd : 0 ≤ d) :
    Monotone fun e => ψ' e - ψ' (e - d) := by
  intro x y hxy
  rcases hd.eq_or_lt with rfl | hd
  · simp
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hD : 0 < y - x + d := by linarith
  have p1 : 0 ≤ (y - x) / (y - x + d) := div_nonneg (by linarith) hD.le
  have p2 : 0 ≤ d / (y - x + d) := div_nonneg hd.le hD.le
  have e3 : (y - x) / (y - x + d) + d / (y - x + d) = 1 := by field_simp
  have a1 := h.convex.2 (Set.mem_univ (x - d)) (Set.mem_univ y) p1 p2 e3
  have a2 := h.convex.2 (Set.mem_univ (x - d)) (Set.mem_univ y) p2 p1 (by rw [add_comm, e3])
  simp only [smul_eq_mul] at a1 a2
  have e1 : (y - x) / (y - x + d) * (x - d) + d / (y - x + d) * y = x := by
    field_simp; ring
  have e2 : d / (y - x + d) * (x - d) + (y - x) / (y - x + d) * y = y - d := by
    field_simp; ring
  rw [e1] at a1
  rw [e2] at a2
  have : (y - x) / (y - x + d) * (ψ' (x - d) + ψ' y) + d / (y - x + d) * (ψ' (x - d) + ψ' y) =
      ψ' (x - d) + ψ' y := by rw [← add_mul, e3, one_mul]
  simp only
  linarith

/-- For `0 ≤ ρ ≤ 1` the function `ψ'(e) - ρ ψ'(ρ e)` is increasing. -/
theorem scaled_mono (h : EffortCost ψ ψ') {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    MonotoneOn (fun e => ψ' e - ρ * ψ' (ρ * e)) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have k1 : ρ * x ≤ x := by nlinarith
  have k2 : ρ * (y - x) ≤ y - x := by nlinarith
  have s1 := h.increment_mono (d := ρ * (y - x)) (mul_nonneg h0.le (by linarith))
    (show ρ * y ≤ x + ρ * (y - x) by nlinarith)
  simp only [show ρ * y - ρ * (y - x) = ρ * x by ring, add_sub_cancel_right] at s1
  have s2 := h.mono (show x + ρ * (y - x) ≤ y by linarith)
  have s3 : 0 ≤ ψ' (ρ * y) - ψ' (ρ * x) :=
    sub_nonneg.2 (h.mono (mul_le_mul_of_nonneg_left hxy h0.le))
  simp only
  nlinarith

end EffortCost

/-- A function with an increasing derivative is minimal exactly where the derivative vanishes. -/
theorem min_iff_deriv_zero {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hm : Monotone f')
    (x : ℝ) : (∀ y, f x ≤ f y) ↔ f' x = 0 := by
  constructor
  · intro h
    exact IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall h) (hd x)
  · intro h0 y
    have hc : ConvexOn ℝ Set.univ f := by
      refine Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt) ?_
      rwa [show deriv f = f' from funext fun x => (hd x).deriv]
    rcases lt_trichotomy x y with h | rfl | h
    · have := hc.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) h (hd x)
      rw [h0, slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
      linarith
    · exact le_rfl
    · have := hc.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) h (hd x)
      rw [h0, slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
      linarith

/-- A quadratic disutility `e²/2` for positive efforts and zero for negative ones. -/
theorem quadraticEffort : EffortCost (fun e => max e 0 ^ 2 / 2) (fun e => max e 0) where
  deriv := by
    intro e
    rcases lt_trichotomy e 0 with h | rfl | h
    · have : (fun e : ℝ => max e 0 ^ 2 / 2) =ᶠ[nhds e] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h] with x hx
        rw [max_eq_right hx.le]; norm_num
      rw [max_eq_right h.le]
      exact (hasDerivAt_const e (0 : ℝ)).congr_of_eventuallyEq this
    · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
      have hO : (fun x : ℝ => max (0 + x) 0 ^ 2 / 2 - max 0 0 ^ 2 / 2 - x • (0 : ℝ)) =O[nhds 0]
          fun x : ℝ => x ^ 2 := by
        refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
        simp only [zero_add, max_self, smul_zero, sub_zero, one_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (by simpa using div_nonneg (sq_nonneg (max x 0)) zero_le_two),
          abs_of_nonneg (sq_nonneg x)]
        rcases le_total x 0 with h | h
        · rw [max_eq_right h]; nlinarith [sq_nonneg x]
        · rw [max_eq_left h]; nlinarith [sq_nonneg x]
      exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
    · have : (fun e : ℝ => max e 0 ^ 2 / 2) =ᶠ[nhds e] fun e => e ^ 2 / 2 := by
        filter_upwards [lt_mem_nhds h] with x hx
        rw [max_eq_left hx.le]
      rw [max_eq_left h.le]
      refine HasDerivAt.congr_of_eventuallyEq ?_ this
      have := (hasDerivAt_pow 2 e).div_const 2
      refine this.congr_deriv ?_
      norm_num
  nonneg := fun e => le_max_right _ _
  mono := fun _ _ h => max_le_max_right 0 h
  convex := (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)

/-- The exponential disutility `exp e - 1`: all derivatives are positive, as in the book. -/
theorem expEffort : EffortCost (fun e => Real.exp e - 1) Real.exp where
  deriv := fun e => (Real.hasDerivAt_exp e).sub_const 1
  nonneg := fun e => (Real.exp_pos e).le
  mono := Real.exp_monotone
  convex := convexOn_exp

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The procurement model (Section 7.2.4, Example 1)

Laffont and Martimort, pp. 275-278. One unit is produced at the observable cost `C = θ - e`. A
contract is a net transfer and a cost target; the disutility of type `θ` is `ψ(θ - C)`.

* `procurement_optimal_iff`: the unique optimum among all menus that satisfy (7.48)-(7.51), with
  (7.52), (7.53) derived, existence of the efforts, and `ē^SB < e*`;
* `procurement_random`: random contracts do not help (footnote 11). The proof does not use
  `ψ''' ≥ 0`;
* the nonlinear schedule of p. 278: `claim_7_tariff`.

Corrections.
* (7.49): the last expression should be `U - Φ(θ̄ - C)`, with the inefficient type's `θ̄`.
* pp. 277-278: the transfer net of cost falls with the cost, so the slopes of the schedule are
  `-ψ'(e*)` and `-ψ'(ē^SB)`; and its middle part is the efficient type's indifference curve
  `Φ(ē^SB) + ψ(θ - C)`. The printed schedule does not implement the optimum
  (`claim_7_tariff_printed_false`).
* No schedule that implements the optimum is differentiable at `C̄^SB` (`footnote_7_12`).
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction

/-- **The procurement model** (Laffont-Martimort, p. 275): the value `S` of the unit, two types, and
a disutility of effort. `eStar` is the first-best effort, `ψ'(e*) = 1`; it is not the least marginal
disutility. -/
structure ProcurementModel where
  /-- The value of the unit. -/
  S : ℝ
  /-- The efficient type. -/
  θL : ℝ
  /-- The inefficient type. -/
  θH : ℝ
  /-- The probability of the efficient type. -/
  ν : ℝ
  /-- The disutility of effort. -/
  ψ : ℝ → ℝ
  /-- The marginal disutility of effort. -/
  ψ' : ℝ → ℝ
  /-- The first-best effort. -/
  eStar : ℝ
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  effort : EffortCost ψ ψ'
  first : ψ' eStar = 1
  below : ∃ e, ψ' e < 1

/-- The book's assumptions hold for the exponential disutility, with `e* = 0`. -/
noncomputable def expProcurement : ProcurementModel where
  S := 10
  θL := 1
  θH := 2
  ν := 1 / 2
  ψ := fun e => Real.exp e - 1
  ψ' := Real.exp
  eStar := 0
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  effort := expEffort
  first := Real.exp_zero
  below := ⟨-1, by rw [Real.exp_lt_one_iff]; norm_num⟩

/-- The quadratic disutility `e²/2` for `e ≥ 0`, with `e* = 1`. -/
noncomputable def quadraticProcurement : ProcurementModel where
  S := 10
  θL := 2
  θH := 3
  ν := 1 / 2
  ψ := fun e => max e 0 ^ 2 / 2
  ψ' := fun e => max e 0
  eStar := 1
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  effort := quadraticEffort
  first := max_eq_left zero_le_one
  below := ⟨0, by simp⟩

namespace ProcurementModel

variable (M : ProcurementModel)

/-- The difference `Δθ` between the types. -/
def Δθ : ℝ := M.θH - M.θL

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt

theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

/-- `Φ(e) = ψ(e) - ψ(e - Δθ)`: what the efficient type saves by reaching the cost of an inefficient
type who exerts effort `e`. -/
def Phi (e : ℝ) : ℝ := M.ψ e - M.ψ (e - M.Δθ)

/-- The derivative of `Φ`. -/
def Phi' (e : ℝ) : ℝ := M.ψ' e - M.ψ' (e - M.Δθ)

/-- **p. 275.** `Φ` is differentiable, nonnegative, increasing and convex. -/
theorem claim_7_Phi : (∀ e, HasDerivAt M.Phi (M.Phi' e) e) ∧ (∀ e, 0 ≤ M.Phi e) ∧
    Monotone M.Phi ∧ ConvexOn ℝ Set.univ M.Phi := by
  have hd : ∀ e, HasDerivAt M.Phi (M.Phi' e) e := fun e => by
    have h1 : HasDerivAt (fun e => M.ψ (e - M.Δθ)) (M.ψ' (e - M.Δθ)) e :=
      (M.effort.deriv (e - M.Δθ)).comp_sub_const e M.Δθ
    exact (M.effort.deriv e).sub h1
  have h0 : ∀ e, 0 ≤ M.Phi' e := fun e =>
    sub_nonneg.2 (M.effort.mono (by linarith [M.Δθ_pos]))
  refine ⟨hd, fun e => sub_nonneg.2 (M.effort.monotone (by linarith [M.Δθ_pos])),
    monotone_of_hasDerivAt_nonneg hd h0, ?_⟩
  refine Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt) ?_
  rw [show deriv M.Phi = M.Phi' from funext fun x => (hd x).deriv]
  exact M.effort.increment_mono M.Δθ_pos.le

/-! ### Menus -/

/-- **(7.48)-(7.51)** (Laffont-Martimort, p. 275). A menu gives each type a net transfer (`te`,
`ti`) and a cost target (`qe`, `qi`); it is feasible when both types are truthful and participate.
-/
def Feasible (m : Menu ℝ) : Prop :=
  m.Feasible Set.univ (fun C => M.ψ (M.θL - C)) (fun C => M.ψ (M.θH - C)) (exPost 0 0)

/-- The principal's expected payoff `S - t - C`. -/
def payoff (m : Menu ℝ) : ℝ := m.payoff (fun C => M.S - C) (fun C => M.S - C) M.ν

/-- An optimal menu does at least as well as every feasible menu. -/
def Optimal (m : Menu ℝ) : Prop := IsBest M.Feasible M.payoff m

/-- **(7.48)-(7.51) in rents** (Laffont-Martimort, p. 275), corrected: the mimicking rent in (7.49)
is `Φ(θ̄ - C)`, not `Φ(θ - C)`. -/
theorem equation_7_48_7_51 (m : Menu ℝ) :
    let UL := m.te - M.ψ (M.θL - m.qe)
    let UH := m.ti - M.ψ (M.θH - m.qi)
    m.ti - M.ψ (M.θL - m.qi) = UH + M.Phi (M.θH - m.qi) ∧
      m.te - M.ψ (M.θH - m.qe) = UL - M.Phi (M.θH - m.qe) ∧
      (M.Feasible m ↔ UL ≥ UH + M.Phi (M.θH - m.qi) ∧ UH ≥ UL - M.Phi (M.θH - m.qe) ∧
        UL ≥ 0 ∧ UH ≥ 0) := by
  have e : ∀ C, M.Phi (M.θH - C) = M.ψ (M.θH - C) - M.ψ (M.θL - C) := fun C => by
    rw [Phi, show M.θH - C - M.Δθ = M.θL - C by simp only [Δθ]; ring]
  simp only [e]
  refine ⟨by ring, by ring, ?_⟩
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨trivial, trivial⟩, ⟨by linarith, by linarith⟩, h3, h4⟩

/-- **(7.49) as printed is false** (Laffont-Martimort, p. 275): the inefficient type's payoff from
the efficient type's contract is not `U - Φ(θ - C)`. -/
theorem equation_7_49_printed_false : ∃ M : ProcurementModel, ∃ m : Menu ℝ,
    m.te - M.ψ (M.θH - m.qe) ≠ (m.te - M.ψ (M.θL - m.qe)) - M.Phi (M.θL - m.qe) := by
  refine ⟨expProcurement, ⟨0, 0, 0, 0⟩, ?_⟩
  have h1 : Real.exp 0 = 1 := Real.exp_zero
  have h2 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h4 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero)
    linarith
  simp only [expProcurement, Phi, Δθ]
  norm_num
  intro h
  nlinarith

/-- **The Spence-Mirrlees property** (Laffont-Martimort, p. 276). In the plane of cost and transfer
the indifference curve `t = U + ψ(θ - C)` has the slope `-ψ'(θ - C)`. At every cost the efficient
type's curve is at most as steep, and strictly less steep where the inefficient type's marginal
disutility is not minimal. -/
theorem claim_7_procurement_single_crossing (θ U C : ℝ) :
    HasDerivAt (fun C => U + M.ψ (θ - C)) (-M.ψ' (θ - C)) C ∧
      M.ψ' (M.θL - C) ≤ M.ψ' (M.θH - C) ∧
      ((∃ e, M.ψ' e < M.ψ' (M.θH - C)) → M.ψ' (M.θL - C) < M.ψ' (M.θH - C)) :=
  ⟨((M.effort.deriv (θ - C)).comp_const_sub θ C).const_add U,
    M.effort.mono (sub_le_sub_right M.θ_lt.le C),
    fun h => M.effort.lt_of_exists h (sub_lt_sub_right M.θ_lt C)⟩

/-- **Complete information** (Laffont-Martimort, p. 276). For a type `θ` that receives his
reservation utility, the cost target is optimal iff the effort is `e*`, the same for all types. -/
theorem claim_7_procurement_firstBest (θ C : ℝ) :
    (∀ x, M.S - x - M.ψ (θ - x) ≤ M.S - C - M.ψ (θ - C)) ↔ θ - C = M.eStar := by
  have hd : ∀ e, HasDerivAt (fun e => M.ψ e - e) (M.ψ' e - 1) e := fun e =>
    (M.effort.deriv e).sub (hasDerivAt_id e)
  have hm : Monotone fun e => M.ψ' e - 1 := fun _ _ h => sub_le_sub_right (M.effort.mono h) 1
  have key := min_iff_deriv_zero hd hm (θ - C)
  have h1 : (∀ x, M.S - x - M.ψ (θ - x) ≤ M.S - C - M.ψ (θ - C)) ↔
      ∀ y, M.ψ (θ - C) - (θ - C) ≤ M.ψ y - y := by
    constructor
    · intro h y
      have := h (θ - y)
      rw [sub_sub_cancel] at this
      linarith
    · intro h x
      have := h (θ - x)
      linarith
  rw [h1, key, sub_eq_zero]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := M.effort.lt_of_exists (b := M.eStar) (by rw [M.first]; exact M.below) hl
      rw [h, M.first] at this; exact lt_irrefl _ this
    · have := M.effort.lt_of_exists (b := θ - C) (by rw [h]; exact M.below) hl
      rw [h, M.first] at this; exact lt_irrefl _ this
  · intro h; rw [h, M.first]

/-! ### The effort of the inefficient type -/

/-- The virtual cost of the inefficient type's effort. -/
def virtualCost (e : ℝ) : ℝ := (1 - M.ν) * (M.ψ e - e) + M.ν * M.Phi e

/-- Its derivative. -/
def virtualCost' (e : ℝ) : ℝ := (1 - M.ν) * (M.ψ' e - 1) + M.ν * M.Phi' e

theorem virtualCost_deriv (e : ℝ) : HasDerivAt M.virtualCost (M.virtualCost' e) e :=
  (((M.effort.deriv e).sub (hasDerivAt_id e)).const_mul _).add ((M.claim_7_Phi.1 e).const_mul _)

theorem virtualCost'_mono : Monotone M.virtualCost' := fun _ _ h =>
  add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right (M.effort.mono h) 1) M.one_sub_ν_pos.le)
    (mul_le_mul_of_nonneg_left (M.effort.increment_mono M.Δθ_pos.le h) M.ν_pos.le)

/-- At a solution of (7.53) the marginal disutility is not minimal. -/
theorem below_of_zero {e : ℝ} (h : M.virtualCost' e = 0) : ∃ a, M.ψ' a < M.ψ' e := by
  by_contra hc
  have hc' : ∀ a, M.ψ' e ≤ M.ψ' a := fun a => not_lt.1 fun ha => hc ⟨a, ha⟩
  obtain ⟨b, hb⟩ := M.below
  have h1 : M.Phi' e ≤ 0 := sub_nonpos.2 (hc' _)
  have h2 : M.ψ' e < 1 := (hc' b).trans_lt hb
  have h3 := mul_neg_of_pos_of_neg M.one_sub_ν_pos (sub_neg.2 h2)
  have h4 := mul_nonpos_of_nonneg_of_nonpos M.ν_pos.le h1
  rw [virtualCost'] at h
  linarith

/-- **Existence and uniqueness of `ē^SB`**, the solution of (7.53). -/
theorem effort_existsUnique : ∃! e, M.virtualCost' e = 0 := by
  have hν := M.one_sub_ν_pos
  have hcont : Continuous M.virtualCost' :=
    ((M.effort.continuous_deriv.sub continuous_const).const_smul (1 - M.ν)).add
      ((M.effort.continuous_deriv.sub
        (M.effort.continuous_deriv.comp (continuous_id.sub continuous_const))).const_smul M.ν)
  obtain ⟨b, hb⟩ := M.below
  have hhi : 0 ≤ M.virtualCost' M.eStar := by
    have h1 : 0 ≤ M.Phi' M.eStar := sub_nonneg.2 (M.effort.mono (by linarith [M.Δθ_pos]))
    rw [virtualCost', M.first, sub_self, mul_zero, zero_add]
    exact mul_nonneg M.ν_pos.le h1
  have hlo : ∃ a, M.virtualCost' a < 0 := by
    by_contra hc
    have hc' : ∀ a, 0 ≤ M.virtualCost' a := fun a => not_lt.1 fun ha => hc ⟨a, ha⟩
    set c := (1 - M.ν) * (1 - M.ψ' b) / M.ν with hcdef
    have hcpos : 0 < c := div_pos (mul_pos hν (sub_pos.2 hb)) M.ν_pos
    have step : ∀ e ≤ b, c ≤ M.ψ' e - M.ψ' (e - M.Δθ) := by
      intro e he
      have h1 := hc' e
      have h2 := M.effort.mono he
      rw [hcdef, div_le_iff₀ M.ν_pos]
      have h3 := mul_le_mul_of_nonneg_left h2 hν.le
      simp only [virtualCost', Phi'] at h1
      nlinarith
    have iter : ∀ n : ℕ, M.ψ' (b - n * M.Δθ) ≤ M.ψ' b - n * c := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := step (b - n * M.Δθ) (by nlinarith [M.Δθ_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        have h2 : b - n * M.Δθ - M.Δθ = b - ((n + 1 : ℕ) : ℝ) * M.Δθ := by push_cast; ring
        rw [h2] at h1
        push_cast at h1 ⊢
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (M.ψ' b / c)
    rw [div_lt_iff₀ hcpos] at hn
    linarith [iter n, M.effort.nonneg (b - n * M.Δθ)]
  obtain ⟨a, ha⟩ := hlo
  have hle : a ≤ M.eStar := by
    by_contra h
    linarith [M.virtualCost'_mono (not_le.1 h).le]
  obtain ⟨e, -, he⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨ha.le, hhi⟩
  have strict : ∀ x y, M.virtualCost' x = 0 → M.virtualCost' y = 0 → ¬ x < y := by
    intro x y hx hy hlt
    have h1 := M.effort.lt_of_exists (M.below_of_zero hy) hlt
    have h2 := M.effort.increment_mono M.Δθ_pos.le hlt.le
    have h3 := mul_lt_mul_of_pos_left (sub_lt_sub_right h1 1) hν
    have h4 := mul_le_mul_of_nonneg_left h2 M.ν_pos.le
    simp only [virtualCost', Phi'] at hx hy h4
    linarith
  exact ⟨e, he, fun y hy => by
    rcases lt_trichotomy y e with h | h | h
    · exact absurd h (strict _ _ hy he)
    · exact h
    · exact absurd h (strict _ _ he hy)⟩

/-- The second-best effort of the inefficient type. -/
noncomputable def eSB : ℝ := M.effort_existsUnique.exists.choose

theorem eSB_spec : M.virtualCost' M.eSB = 0 := M.effort_existsUnique.exists.choose_spec

theorem eSB_eq {e : ℝ} (h : M.virtualCost' e = 0) : e = M.eSB :=
  M.effort_existsUnique.unique h M.eSB_spec

/-- **(7.53)** (Laffont-Martimort, p. 276). -/
theorem equation_7_53 : M.ψ' M.eSB = 1 - M.ν / (1 - M.ν) * M.Phi' M.eSB := by
  have h := M.eSB_spec
  have := M.one_sub_ν_pos.ne'
  rw [virtualCost'] at h
  field_simp
  linarith

/-- **`ē^SB < e*`** (Laffont-Martimort, p. 276), and the marginal disutility lies strictly between
zero and one; `Φ'(ē^SB) > 0`. -/
theorem claim_7_effort_below : M.eSB < M.eStar ∧ 0 < M.Phi' M.eSB ∧ 0 < M.ψ' M.eSB ∧
    M.ψ' M.eSB < 1 := by
  have hb := M.below_of_zero M.eSB_spec
  have h1 : 0 < M.Phi' M.eSB :=
    sub_pos.2 (M.effort.lt_of_exists hb (by linarith [M.Δθ_pos]))
  have h2 : M.ψ' M.eSB < 1 := by
    rw [M.equation_7_53]
    linarith [mul_pos (div_pos M.ν_pos M.one_sub_ν_pos) h1]
  refine ⟨?_, h1, ?_, h2⟩
  · by_contra hc
    have := M.effort.mono (not_lt.1 hc)
    rw [M.first] at this
    linarith
  · obtain ⟨a, ha⟩ := hb
    exact (M.effort.nonneg a).trans_lt ha

/-- If effort has no marginal cost at zero, the inefficient type's effort is positive. -/
theorem eSB_pos (h : M.ψ' 0 = 0) : 0 < M.eSB := by
  by_contra hc
  have := M.effort.mono (not_lt.1 hc)
  linarith [M.claim_7_effort_below.2.2.1]

/-! ### The optimal menu -/

/-- The two-type program of the model, with cost targets as outputs. -/
def prog : Program ℝ :=
  Menu.program Set.univ (fun C => M.S - C) (fun C => M.S - C) (fun C => M.ψ (M.θL - C))
    (fun C => M.ψ (M.θH - C)) M.ν

/-- The second-best menu: `C = θ - e*`, `C̄ = θ̄ - ē^SB`, `U = Φ(ē^SB)`, `Ū = 0`. -/
noncomputable def sbMenu : Menu ℝ :=
  ⟨M.ψ M.eStar + M.Phi M.eSB, M.θL - M.eStar, M.ψ M.eSB, M.θH - M.eSB⟩

/-- **The optimum of the procurement model** (Laffont-Martimort, p. 276). Among all menus that
satisfy (7.48)-(7.51), the second-best menu is the only optimal one. In particular (7.48) and (7.51)
bind and the other two constraints hold. -/
theorem procurement_optimal_iff (m : Menu ℝ) : M.Optimal m ↔ m = M.sbMenu := by
  have hpv : M.prog.PrivateValues 1 :=
    ⟨zero_le_one, fun q _ => by simp only [prog, Menu.program]; ring⟩
  have hdom : ∀ q ∈ M.prog.X, (0 : ℝ) ≤ 0 + M.prog.Φ q := fun q _ => by
    have := M.effort.monotone (sub_le_sub_right M.θ_lt.le q)
    simp only [prog, Menu.program]
    linarith
  have h1 : M.Optimal m ↔ M.prog.IsOptimal (exPost 0 0)
      (m.toRent (fun C => M.ψ (M.θL - C)) (fun C => M.ψ (M.θH - C))) :=
    Menu.isOptimal_iff ..
  rw [h1, Program.optimal_iff (P := M.prog) M.ν_pos M.ν_lt hpv hdom]
  have a1 : M.prog.ArgMax M.prog.We m.qe ↔ M.θL - m.qe = M.eStar := by
    rw [← M.claim_7_procurement_firstBest M.θL m.qe]
    exact ⟨fun h x => h.2 x trivial, fun h => ⟨trivial, fun x _ => h x⟩⟩
  have hv : ∀ C, M.prog.virtual C = (1 - M.ν) * (M.S - M.θH) - M.virtualCost (M.θH - C) := by
    intro C
    simp only [Program.virtual, Program.virtualWith, prog, Menu.program, virtualCost, Phi]
    rw [show M.θH - C - M.Δθ = M.θL - C by simp only [Δθ]; ring]
    ring
  have a2 : M.prog.ArgMax M.prog.virtual m.qi ↔ M.θH - m.qi = M.eSB := by
    have key := min_iff_deriv_zero M.virtualCost_deriv M.virtualCost'_mono (M.θH - m.qi)
    have : M.prog.ArgMax M.prog.virtual m.qi ↔
        ∀ y, M.virtualCost (M.θH - m.qi) ≤ M.virtualCost y := by
      constructor
      · intro h y
        have := h.2 (M.θH - y) trivial
        rw [hv, hv, sub_sub_cancel] at this
        linarith
      · intro h
        exact ⟨trivial, fun x _ => by rw [hv, hv]; linarith [h (M.θH - x)]⟩
    rw [this, key]
    exact ⟨M.eSB_eq, fun h => h ▸ M.eSB_spec⟩
  change M.prog.ArgMax M.prog.We m.qe ∧ M.prog.ArgMax M.prog.virtual m.qi ∧ _ ∧ _ ↔ _
  rw [a1, a2]
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only [Menu.toRent, sbMenu, prog, Menu.program, Menu.mk.injEq]
  constructor
  · rintro ⟨h3, h4, h5, h6⟩
    have e1 : M.θL - qi = M.eSB - M.Δθ := by simp only [Δθ]; linarith
    rw [h3, h4, e1] at h5
    rw [h4] at h6
    simp only [Phi]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have e1 : M.θL - (M.θH - M.eSB) = M.eSB - M.Δθ := by simp only [Δθ]; ring
    rw [e1, sub_sub_cancel, sub_sub_cancel]
    simp only [Phi]
    exact ⟨trivial, trivial, by ring, by ring⟩

/-- Existence and uniqueness of the optimal menu. -/
theorem procurement_existsUnique : ∃! m, M.Optimal m :=
  ⟨M.sbMenu, (M.procurement_optimal_iff _).2 rfl, fun _ h => (M.procurement_optimal_iff _).1 h⟩

/-- **(7.52), (7.53) and the rents** (Laffont-Martimort, p. 276), at every optimal menu: the efforts
`e = θ - C` and `ē = θ̄ - C̄` satisfy the first-order conditions, `U = Φ(ē)`, `Ū = 0`. -/
theorem equation_7_52_7_53 {m : Menu ℝ} (h : M.Optimal m) :
    M.ψ' (M.θL - m.qe) = 1 ∧
      M.ψ' (M.θH - m.qi) = 1 - M.ν / (1 - M.ν) * M.Phi' (M.θH - m.qi) ∧
      M.θH - m.qi < M.θL - m.qe ∧
      m.te - M.ψ (M.θL - m.qe) = M.Phi (M.θH - m.qi) ∧ m.ti - M.ψ (M.θH - m.qi) = 0 := by
  rw [(M.procurement_optimal_iff m).1 h]
  simp only [sbMenu, sub_sub_cancel]
  exact ⟨M.first, M.equation_7_53, M.claim_7_effort_below.1, by ring, by ring⟩

theorem sbMenu_payoff : M.payoff M.sbMenu =
    M.S - M.ν * (M.θL - M.eStar + M.ψ M.eStar + M.Phi M.eSB) -
      (1 - M.ν) * (M.θH - M.eSB + M.ψ M.eSB) := by
  simp only [payoff, Menu.payoff, sbMenu]
  ring

/-! ### Random contracts -/

/-- **Random contracts do not help, whatever the sign of `ψ'''`.** The costs assigned to the two
types are random, with laws `μL` and `μH`; `tL`, `tH` are the expected transfers. If the efficient
type does not gain by taking the other lottery and the inefficient type participates, the principal
gets at most the payoff computed from efforts `eL` and `eH` that minimise `ψ(e) - e` and
`(1 - ν)(ψ(e) - e) + ν Φ(e)`. No property of `ψ` is used. -/
theorem random_contracts_bound {S θL θH ν eL eH tL tH : ℝ} {ψ : ℝ → ℝ} (h0 : 0 < ν)
    (hL : ∀ e, ψ eL - eL ≤ ψ e - e)
    (hH : ∀ e, (1 - ν) * (ψ eH - eH) + ν * (ψ eH - ψ (eH - (θH - θL))) ≤
      (1 - ν) * (ψ e - e) + ν * (ψ e - ψ (e - (θH - θL))))
    {μL μH : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure μL]
    [MeasureTheory.IsProbabilityMeasure μH]
    (iL : MeasureTheory.Integrable (fun C => C) μL)
    (iLψ : MeasureTheory.Integrable (fun C => ψ (θL - C)) μL)
    (iH : MeasureTheory.Integrable (fun C => C) μH)
    (iHL : MeasureTheory.Integrable (fun C => ψ (θL - C)) μH)
    (iHH : MeasureTheory.Integrable (fun C => ψ (θH - C)) μH)
    (ic : tH - ∫ C, ψ (θL - C) ∂μH ≤ tL - ∫ C, ψ (θL - C) ∂μL)
    (pc : 0 ≤ tH - ∫ C, ψ (θH - C) ∂μH) :
    ν * (S - tL - ∫ C, C ∂μL) + (1 - ν) * (S - tH - ∫ C, C ∂μH) ≤
      S - ν * (θL - eL + ψ eL + (ψ eH - ψ (eH - (θH - θL)))) - (1 - ν) * (θH - eH + ψ eH) := by
  have b1 : θL + (ψ eL - eL) ≤ (∫ C, C ∂μL) + ∫ C, ψ (θL - C) ∂μL := by
    rw [← MeasureTheory.integral_add iL iLψ]
    have := MeasureTheory.integral_mono (μ := μL)
      (MeasureTheory.integrable_const (θL + (ψ eL - eL))) (iL.add iLψ)
      (fun C => by simp only [Pi.add_apply]; linarith [hL (θL - C)])
    simpa using this
  have b2 : (1 - ν) * θH + ((1 - ν) * (ψ eH - eH) + ν * (ψ eH - ψ (eH - (θH - θL)))) ≤
      (1 - ν) * ((∫ C, C ∂μH) + ∫ C, ψ (θH - C) ∂μH) +
        ν * ((∫ C, ψ (θH - C) ∂μH) - ∫ C, ψ (θL - C) ∂μH) := by
    have f1 := (iH.add iHH).const_mul (1 - ν)
    have f2 := (iHH.sub iHL).const_mul ν
    have e : (∫ C, ((1 - ν) * (C + ψ (θH - C)) + ν * (ψ (θH - C) - ψ (θL - C))) ∂μH) =
        (1 - ν) * ((∫ C, C ∂μH) + ∫ C, ψ (θH - C) ∂μH) +
          ν * ((∫ C, ψ (θH - C) ∂μH) - ∫ C, ψ (θL - C) ∂μH) := by
      rw [← MeasureTheory.integral_add iH iHH, ← MeasureTheory.integral_sub iHH iHL,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_add f1 f2
    rw [← e]
    have := MeasureTheory.integral_mono (μ := μH)
      (MeasureTheory.integrable_const
        ((1 - ν) * θH + ((1 - ν) * (ψ eH - eH) + ν * (ψ eH - ψ (eH - (θH - θL))))))
      (f1.add f2)
      (fun C => by
        have := hH (θH - C)
        rw [show θH - C - (θH - θL) = θL - C by ring] at this
        simp only [Pi.add_apply, Pi.sub_apply]
        linarith)
    simpa using this
  have b3 := mul_le_mul_of_nonneg_left b1 h0.le
  have b4 := mul_le_mul_of_nonneg_left ic h0.le
  nlinarith

/-- **Footnote 11** (Laffont-Martimort, p. 275). Stochastic mechanisms are never better than the
optimal deterministic menu. By `random_contracts_bound` the condition `ψ''' ≥ 0` is not what this
needs; here it is used for the existence and uniqueness of `ē^SB`. -/
theorem procurement_random {tL tH : ℝ} {μL μH : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure μL] [MeasureTheory.IsProbabilityMeasure μH]
    (iL : MeasureTheory.Integrable (fun C => C) μL)
    (iLψ : MeasureTheory.Integrable (fun C => M.ψ (M.θL - C)) μL)
    (iH : MeasureTheory.Integrable (fun C => C) μH)
    (iHL : MeasureTheory.Integrable (fun C => M.ψ (M.θL - C)) μH)
    (iHH : MeasureTheory.Integrable (fun C => M.ψ (M.θH - C)) μH)
    (ic : tH - ∫ C, M.ψ (M.θL - C) ∂μH ≤ tL - ∫ C, M.ψ (M.θL - C) ∂μL)
    (pc : 0 ≤ tH - ∫ C, M.ψ (M.θH - C) ∂μH) :
    M.ν * (M.S - tL - ∫ C, C ∂μL) + (1 - M.ν) * (M.S - tH - ∫ C, C ∂μH) ≤
      M.payoff M.sbMenu := by
  rw [sbMenu_payoff]
  refine random_contracts_bound M.ν_pos ?_
    ((min_iff_deriv_zero M.virtualCost_deriv M.virtualCost'_mono M.eSB).2 M.eSB_spec)
    iL iLψ iH iHL iHH ic pc
  refine (min_iff_deriv_zero (f := fun e => M.ψ e - e) (f' := fun e => M.ψ' e - 1)
    (fun e => (M.effort.deriv e).sub (hasDerivAt_id e))
    (fun _ _ h => sub_le_sub_right (M.effort.mono h) 1) M.eStar).2 ?_
  rw [M.first, sub_self]

/-! ### The nonlinear schedule -/

/-- A schedule `T(C)` of net transfers implements the second best when each type, free to choose any
cost, finds his cost target optimal and gets the transfer of the optimal menu. -/
def Implements (T : ℝ → ℝ) : Prop :=
  (T M.sbMenu.qe = M.sbMenu.te ∧ T M.sbMenu.qi = M.sbMenu.ti) ∧
    (∀ C, T C - M.ψ (M.θL - C) ≤ T M.sbMenu.qe - M.ψ (M.θL - M.sbMenu.qe)) ∧
    ∀ C, T C - M.ψ (M.θH - C) ≤ T M.sbMenu.qi - M.ψ (M.θH - M.sbMenu.qi)

/-- The schedule of p. 278 with the right signs: slope `-ψ'(e*) = -1` up to the efficient type's
target, then his indifference curve, then slope `-ψ'(ē^SB)`. -/
noncomputable def tariff (C : ℝ) : ℝ :=
  if C ≤ M.sbMenu.qe then M.sbMenu.te - M.ψ' M.eStar * (C - M.sbMenu.qe)
  else if C ≤ M.sbMenu.qi then M.Phi M.eSB + M.ψ (M.θL - C)
  else M.sbMenu.ti - M.ψ' M.eSB * (C - M.sbMenu.qi)

/-- `ψ` lies above its tangents. -/
theorem psi_tangent (e x : ℝ) : M.ψ e + M.ψ' e * (x - e) ≤ M.ψ x := by
  have hd : ∀ y, HasDerivAt (fun y => M.ψ y - M.ψ' e * y) (M.ψ' y - M.ψ' e) y := fun y =>
    ((M.effort.deriv y).sub ((hasDerivAt_id y).const_mul (M.ψ' e))).congr_deriv (by rw [mul_one])
  have := (min_iff_deriv_zero hd (fun _ _ h => sub_le_sub_right (M.effort.mono h) _) e).2
    (sub_self _) x
  linarith

theorem target_lt : M.sbMenu.qe < M.sbMenu.qi := by
  have := M.claim_7_effort_below.1
  have := M.θ_lt
  simp only [sbMenu]; linarith

/-- **The nonlinear schedule** (Laffont-Martimort, p. 278), corrected. The schedule `tariff`
implements the second best, and the efficient type is indifferent among all costs between the two
targets. -/
theorem claim_7_tariff : M.Implements M.tariff ∧
    ∀ C, M.sbMenu.qe ≤ C → C ≤ M.sbMenu.qi →
      M.tariff C - M.ψ (M.θL - C) = M.Phi M.eSB := by
  have hlt := M.target_lt
  have eL : M.θL - M.sbMenu.qe = M.eStar := by simp [sbMenu]
  have eH : M.θH - M.sbMenu.qi = M.eSB := by simp [sbMenu]
  have eHL : M.θL - M.sbMenu.qi = M.eSB - M.Δθ := by simp only [sbMenu, Δθ]; ring
  have tL : M.tariff M.sbMenu.qe = M.sbMenu.te := by simp [tariff]
  have tH : M.tariff M.sbMenu.qi = M.sbMenu.ti := by
    simp only [tariff, not_le.2 hlt, ↓reduceIte, le_refl, eHL, Phi]
    simp only [sbMenu]; ring
  have vL : M.sbMenu.te - M.ψ M.eStar = M.Phi M.eSB := by simp only [sbMenu]; ring
  have vH : M.sbMenu.ti - M.ψ M.eSB = 0 := by simp only [sbMenu]; ring
  have hΦ := M.claim_7_Phi
  have phiC : ∀ C, M.ψ (M.θH - C) = M.ψ (M.θL - C) + M.Phi (M.θH - C) := fun C => by
    rw [Phi, show M.θH - C - M.Δθ = M.θL - C by simp only [Δθ]; ring]; ring
  have bL : ∀ C, M.tariff C - M.ψ (M.θL - C) ≤ M.Phi M.eSB := by
    intro C
    unfold tariff
    split_ifs with h1 h2
    · have := M.psi_tangent M.eStar (M.θL - C)
      have e : M.θL - C - M.eStar = -(C - M.sbMenu.qe) := by rw [← eL]; ring
      rw [e] at this
      linarith
    · linarith
    · have h3 := not_le.1 h2
      have := M.psi_tangent (M.eSB - M.Δθ) (M.θL - C)
      have e : M.θL - C - (M.eSB - M.Δθ) = -(C - M.sbMenu.qi) := by rw [← eHL]; ring
      rw [e] at this
      have h4 := M.claim_7_effort_below.2.1
      have h5 := mul_pos h4 (sub_pos.2 h3)
      simp only [Phi', Phi] at h5 ⊢
      nlinarith
  refine ⟨⟨⟨tL, tH⟩, fun C => ?_, fun C => ?_⟩, fun C h1 h2 => ?_⟩
  · rw [tL, eL, vL]; exact bL C
  · rw [tH, eH, vH]
    by_cases h : C ≤ M.sbMenu.qi
    · have h1 := bL C
      have h2 := hΦ.2.2.1 (show M.eSB ≤ M.θH - C by rw [← eH]; linarith)
      rw [phiC]; linarith
    · have h0 : ¬ C ≤ M.sbMenu.qe := fun hc => h (hc.trans hlt.le)
      simp only [tariff, h, h0, ↓reduceIte]
      have := M.psi_tangent M.eSB (M.θH - C)
      have e : M.θH - C - M.eSB = -(C - M.sbMenu.qi) := by rw [← eH]; ring
      rw [e] at this
      linarith
  · rcases h1.eq_or_lt with h | h
    · rw [← h, tL, eL, vL]
    · simp only [tariff, not_le.2 h, h2, ↓reduceIte]; ring

/-- **Slopes of an implementing schedule** (Laffont-Martimort, p. 277), with the sign of a transfer
net of cost: if `T` implements the second best and is differentiable at the efficient type's target,
its slope there is `-1`, so this type bears the full cost of a cost overrun. The schedule `tariff`
has at the inefficient type's target the right-hand derivative `-ψ'(ē^SB)`, strictly between `-1`
and `0`. -/
theorem claim_7_tariff_slopes :
    (∀ T d, M.Implements T → HasDerivAt T d M.sbMenu.qe → d = -1) ∧
      HasDerivWithinAt M.tariff (-M.ψ' M.eSB) (Set.Ici M.sbMenu.qi) M.sbMenu.qi ∧
      -1 < -M.ψ' M.eSB ∧ -M.ψ' M.eSB < 0 := by
  have he := M.claim_7_effort_below.2.2
  refine ⟨fun T d hT hd => ?_, ?_, by linarith [he.2], by linarith [he.1]⟩
  · have h1 : HasDerivAt (fun C => M.ψ (M.θL - C)) (-M.ψ' (M.θL - M.sbMenu.qe)) M.sbMenu.qe :=
      (M.effort.deriv _).comp_const_sub M.θL M.sbMenu.qe
    have h2 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hT.2.1) (hd.sub h1)
    have h3 : M.θL - M.sbMenu.qe = M.eStar := by simp [sbMenu]
    rw [h3, M.first] at h2
    linarith
  · have h1 : HasDerivWithinAt (fun C => M.sbMenu.ti - M.ψ' M.eSB * (C - M.sbMenu.qi))
        (-M.ψ' M.eSB) (Set.Ici M.sbMenu.qi) M.sbMenu.qi := by
      have := (((hasDerivAt_id M.sbMenu.qi).sub_const M.sbMenu.qi).const_mul
        (M.ψ' M.eSB)).const_sub M.sbMenu.ti
      simpa using this.hasDerivWithinAt
    refine h1.congr (fun C hC => ?_) ?_
    · rcases (Set.mem_Ici.1 hC).eq_or_lt with h | h
      · rw [← h, M.claim_7_tariff.1.1.2]; simp
      · simp only [tariff, not_le.2 h, not_le.2 (M.target_lt.trans h), ↓reduceIte]
    · rw [M.claim_7_tariff.1.1.2]; simp

/-- **Footnote 12** (Laffont-Martimort, p. 277), sharpened: no schedule that implements the second
best is differentiable at the inefficient type's cost target, because the efficient type is
indifferent between the two contracts and his indifference curve is flatter there. -/
theorem footnote_7_12 {T : ℝ → ℝ} (hT : M.Implements T) :
    ¬ DifferentiableAt ℝ T M.sbMenu.qi := by
  intro h
  have hd := h.hasDerivAt
  have eH : M.θH - M.sbMenu.qi = M.eSB := by simp [sbMenu]
  have eHL : M.θL - M.sbMenu.qi = M.eSB - M.Δθ := by simp only [sbMenu, Δθ]; ring
  have key : ∀ θ, HasDerivAt (fun C => M.ψ (θ - C)) (-M.ψ' (θ - M.sbMenu.qi)) M.sbMenu.qi :=
    fun θ => (M.effort.deriv _).comp_const_sub θ M.sbMenu.qi
  have h1 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hT.2.2)
    (hd.sub (key M.θH))
  have hval : T M.sbMenu.qi - M.ψ (M.θL - M.sbMenu.qi) =
      T M.sbMenu.qe - M.ψ (M.θL - M.sbMenu.qe) := by
    rw [hT.1.1, hT.1.2, eHL]
    simp only [sbMenu, Phi, sub_sub_cancel]; ring
  have h2 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall
    (fun C => (hT.2.1 C).trans hval.ge)) (hd.sub (key M.θL))
  rw [eH] at h1
  rw [eHL] at h2
  have := M.claim_7_effort_below.2.1
  simp only [Phi'] at this
  linarith

/-- The schedule as printed on p. 278, with slopes `+ψ'(e*)` and `+ψ'(ē^SB)` and the middle part
`ψ(θ - C)`. -/
noncomputable def printedTariff (C : ℝ) : ℝ :=
  if C ≤ M.sbMenu.qe then M.sbMenu.te + M.ψ' M.eStar * (C - M.sbMenu.qe)
  else if C ≤ M.sbMenu.qi then M.ψ (M.θL - C)
  else M.sbMenu.ti + M.ψ' M.eSB * (C - M.sbMenu.qi)

/-- **The printed schedule never implements the second best** (Laffont-Martimort, p. 278): with it
the inefficient type strictly gains by a cost above his target. -/
theorem claim_7_tariff_printed_false : ¬ M.Implements M.printedTariff := by
  intro h
  have h1 := h.2.2 (M.sbMenu.qi + 1)
  rw [h.1.2] at h1
  have h2 : ¬ M.sbMenu.qi + 1 ≤ M.sbMenu.qi := by linarith
  have h3 : ¬ M.sbMenu.qi + 1 ≤ M.sbMenu.qe := by linarith [M.target_lt]
  simp only [printedTariff, h2, h3, ↓reduceIte, add_sub_cancel_left, mul_one] at h1
  have h4 := M.effort.monotone (show M.θH - (M.sbMenu.qi + 1) ≤ M.θH - M.sbMenu.qi by linarith)
  linarith [M.claim_7_effort_below.2.2.1]

end ProcurementModel

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The income taxation model (Section 7.2.4, Example 2)

Laffont and Martimort, pp. 278-280. An agent with productivity `θ` and effort `e` earns the
observable income `q = θ e`, pays the tax `τ` and has the utility `q - τ - ψ(q/θ)`. The government
maximises a concave social welfare function subject to incentive compatibility and its budget.

* `taxation_existsUnique`, `taxation_optimal_iff`: the unique optimum among all feasible tax menus;
* `equation_7_57_7_62`: the multipliers and the first-order conditions, derived;
* `claim_7_taxation_optimum`: the budget and (7.54) bind, the most productive agent has the
  first-best effort, the other agent less, and the utilities differ;
* `claim_7_taxation_firstBest`: complete information;
* `taxSchedule_implements`, `claim_7_marginal_tax`, `claim_7_marginal_tax_kink`: the income tax.

Corrections.
* (7.55): the last expression should be `Ū - Φ(ē θ̄/θ)`.
* (7.62): the argument of `Φ'` is the effort of the *less* productive agent.
* The first-order condition for an income tax is `θ (1 - τ'(θe)) = ψ'(e)`, not `θ - τ'(θe) = ψ'(e)`.
* No tax that implements the optimum is differentiable at the income of the less productive agent;
  the marginal tax rate there is a one-sided derivative.
-/

namespace Incentives.MixedModels

/-- A function on `[a, ∞)` that is largest at `a` has a nonpositive right-hand derivative there. -/
theorem right_deriv_nonpos {f : ℝ → ℝ} {d a : ℝ} (hd : HasDerivWithinAt f d (Set.Ioi a) a)
    (h : ∀ x, a < x → f x ≤ f a) : d ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).1 hd
  refine le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h x hx)) (sub_pos.2 hx).le

/-- A function on `(-∞, a]` that is largest at `a`, among the points near `a`, has a nonnegative
left-hand derivative there. -/
theorem left_deriv_nonneg {f : ℝ → ℝ} {d a b : ℝ} (hb : b < a)
    (hd : HasDerivWithinAt f d (Set.Iio a) a) (h : ∀ x, b < x → x < a → f x ≤ f a) : 0 ≤ d := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Iio)).1 hd
  have hev : ∀ᶠ x in nhdsWithin a (Set.Iio a), b < x :=
    nhdsWithin_le_nhds (lt_mem_nhds hb)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, hev] with x hx hbx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 (h x hbx hx)) (sub_neg.2 hx).le

/-- **The taxation model** (Laffont-Martimort, p. 278). `θL < θH` are the productivities, `ν` is the
probability of the high one, `G` the social welfare function with a positive, strictly decreasing
derivative. Every type wants to exert some effort (`ψ'(0) < θL`), and some effort is excessive. -/
structure TaxModel where
  /-- The low productivity. -/
  θL : ℝ
  /-- The high productivity. -/
  θH : ℝ
  /-- The probability of the high productivity. -/
  ν : ℝ
  /-- The disutility of effort. -/
  ψ : ℝ → ℝ
  /-- The marginal disutility of effort. -/
  ψ' : ℝ → ℝ
  /-- The social welfare function. -/
  G : ℝ → ℝ
  /-- Its derivative. -/
  G' : ℝ → ℝ
  θL_pos : 0 < θL
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  effort : EffortCost ψ ψ'
  start : ψ' 0 < θL
  attain : ∃ e, θH ≤ ψ' e
  G_deriv : ∀ x, HasDerivAt G (G' x) x
  G'_pos : ∀ x, 0 < G' x
  G'_anti : StrictAnti G'

/-- An example: `ψ(e) = e²/2`, productivities `1` and `2`, `G(U) = -exp(-U)`. -/
noncomputable def expTax : TaxModel where
  θL := 1
  θH := 2
  ν := 1 / 2
  ψ := fun e => max e 0 ^ 2 / 2
  ψ' := fun e => max e 0
  G := fun x => -Real.exp (-x)
  G' := fun x => Real.exp (-x)
  θL_pos := by norm_num
  θ_lt := by norm_num
  ν_pos := by norm_num
  ν_lt := by norm_num
  effort := quadraticEffort
  start := by norm_num
  attain := ⟨2, le_max_left _ _⟩
  G_deriv := fun x => by
    have := ((hasDerivAt_id x).neg.exp).neg
    refine this.congr_deriv ?_
    simp
  G'_pos := fun x => Real.exp_pos _
  G'_anti := fun _ _ h => Real.exp_lt_exp.2 (neg_lt_neg h)

/-- A tax menu: income and tax intended for the high and the low productivity. -/
structure TaxMenu where
  /-- The income of the highly productive agent. -/
  qH : ℝ
  /-- His tax. -/
  τH : ℝ
  /-- The income of the less productive agent. -/
  qL : ℝ
  /-- His tax. -/
  τL : ℝ

namespace TaxModel

variable (M : TaxModel)

theorem θH_pos : 0 < M.θH := M.θL_pos.trans M.θ_lt

theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

/-- The ratio `θ/θ̄` of the productivities. -/
noncomputable def ρ : ℝ := M.θL / M.θH

theorem ρ_pos : 0 < M.ρ := div_pos M.θL_pos M.θH_pos

theorem ρ_lt : M.ρ < 1 := (div_lt_one M.θH_pos).2 M.θ_lt

theorem ρ_mul : M.ρ * M.θH = M.θL := div_mul_cancel₀ _ M.θH_pos.ne'

/-- `Φ(e) = ψ(e) - ψ(e θ/θ̄)`: the effort cost that the productive agent saves when he earns the
income of an agent of low productivity with effort `e`. -/
noncomputable def Phi (e : ℝ) : ℝ := M.ψ e - M.ψ (M.ρ * e)

/-- The derivative of `Φ`. -/
noncomputable def Phi' (e : ℝ) : ℝ := M.ψ' e - M.ρ * M.ψ' (M.ρ * e)

theorem psi_scaled_deriv (e : ℝ) :
    HasDerivAt (fun e => M.ψ (M.ρ * e)) (M.ρ * M.ψ' (M.ρ * e)) e := by
  have h1 : HasDerivAt (fun e : ℝ => M.ρ * e) M.ρ e := by
    simpa using (hasDerivAt_id e).const_mul M.ρ
  exact ((M.effort.deriv (M.ρ * e)).comp e h1).congr_deriv (mul_comm _ _)

theorem Phi_deriv (e : ℝ) : HasDerivAt M.Phi (M.Phi' e) e :=
  (M.effort.deriv e).sub (M.psi_scaled_deriv e)

theorem Phi'_ge {e : ℝ} (he : 0 ≤ e) : (1 - M.ρ) * M.ψ' e ≤ M.Phi' e := by
  have h1 := M.effort.mono (show M.ρ * e ≤ e by nlinarith [M.ρ_lt])
  have h2 := mul_le_mul_of_nonneg_left h1 M.ρ_pos.le
  rw [Phi']; linarith

theorem Phi'_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ M.Phi' e :=
  (mul_nonneg (sub_pos.2 M.ρ_lt).le (M.effort.nonneg e)).trans (M.Phi'_ge he)

theorem Phi_zero : M.Phi 0 = 0 := by simp [Phi]

/-- **p. 279.** `Φ` is increasing and convex on the efforts `e ≥ 0`. -/
theorem claim_7_tax_Phi : MonotoneOn M.Phi (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) M.Phi := by
  have hc : ContinuousOn M.Phi (Set.Ici 0) :=
    fun e _ => (M.Phi_deriv e).continuousAt.continuousWithinAt
  constructor
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
      (fun e _ => (M.Phi_deriv e).differentiableAt.differentiableWithinAt) fun e he => ?_
    rw [interior_Ici] at he
    rw [(M.Phi_deriv e).deriv]; exact M.Phi'_nonneg (le_of_lt he)
  · refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hc
      (fun e _ => (M.Phi_deriv e).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici, show deriv M.Phi = M.Phi' from funext fun e => (M.Phi_deriv e).deriv]
    exact (M.effort.scaled_mono M.ρ_pos M.ρ_lt.le).mono Set.Ioi_subset_Ici_self

theorem Phi_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ M.Phi e := by
  rw [← M.Phi_zero]; exact M.claim_7_tax_Phi.1 (Set.mem_Ici.2 le_rfl) he he

/-! ### First-best efforts -/

/-- The surplus `θ e - ψ(e)`. -/
def surplus (θ e : ℝ) : ℝ := θ * e - M.ψ e

/-- For a productivity between `θ` and `θ̄` there is exactly one effort with `ψ'(e) = θ`. It is
positive and is the only maximiser of the surplus. -/
theorem first_existsUnique {θ : ℝ} (h1 : M.θL ≤ θ) (h2 : θ ≤ M.θH) :
    ∃ e, 0 < e ∧ M.ψ' e = θ ∧ (∀ x, M.surplus θ x ≤ M.surplus θ e) ∧
      (∀ x, M.surplus θ e ≤ M.surplus θ x → x = e) ∧ ∀ x, M.ψ' x = θ → x = e := by
  obtain ⟨b, hb⟩ := M.attain
  have h0 : M.ψ' 0 < θ := M.start.trans_le h1
  have hb0 : 0 ≤ b := by
    by_contra hc
    linarith [M.effort.mono (not_le.1 hc).le]
  obtain ⟨e, he, hψ⟩ := intermediate_value_Icc hb0 M.effort.continuous_deriv.continuousOn
    ⟨h0.le, h2.trans hb⟩
  have hu : ∀ x, M.ψ' x = θ → x = e := by
    intro x hx
    rcases lt_trichotomy x e with h | h | h
    · exact absurd (M.effort.lt_of_exists ⟨0, by rw [hψ]; exact h0⟩ h) (by rw [hx, hψ]; simp)
    · exact h
    · exact absurd (M.effort.lt_of_exists ⟨0, by rw [hx]; exact h0⟩ h) (by rw [hx, hψ]; simp)
  have hd : ∀ x, HasDerivAt (fun x => M.ψ x - θ * x) (M.ψ' x - θ) x := fun x =>
    ((M.effort.deriv x).sub ((hasDerivAt_id x).const_mul θ)).congr_deriv (by rw [mul_one])
  have hm : Monotone fun x => M.ψ' x - θ := fun _ _ h => sub_le_sub_right (M.effort.mono h) θ
  have hbest := (min_iff_deriv_zero hd hm e).2 (sub_eq_zero.2 hψ)
  refine ⟨e, lt_of_le_of_ne he.1 fun h => ?_, hψ, fun x => ?_, fun x hx => ?_, hu⟩
  · rw [← h] at hψ; exact h0.ne hψ
  · have := hbest x
    simp only [surplus]; linarith
  · refine hu x (sub_eq_zero.1 ((min_iff_deriv_zero hd hm x).1 fun y => ?_))
    have := hbest y
    simp only [surplus] at hx
    linarith

/-- The first-best effort `ē*` of the high productivity. -/
noncomputable def eHs : ℝ := (M.first_existsUnique M.θ_lt.le le_rfl).choose

/-- The first-best effort `e*` of the low productivity. -/
noncomputable def eLs : ℝ := (M.first_existsUnique le_rfl M.θ_lt.le).choose

theorem eHs_spec : 0 < M.eHs ∧ M.ψ' M.eHs = M.θH ∧
    (∀ x, M.surplus M.θH x ≤ M.surplus M.θH M.eHs) ∧
    (∀ x, M.surplus M.θH M.eHs ≤ M.surplus M.θH x → x = M.eHs) ∧ ∀ x, M.ψ' x = M.θH → x = M.eHs :=
  (M.first_existsUnique M.θ_lt.le le_rfl).choose_spec

theorem eLs_spec : 0 < M.eLs ∧ M.ψ' M.eLs = M.θL ∧
    (∀ x, M.surplus M.θL x ≤ M.surplus M.θL M.eLs) ∧
    (∀ x, M.surplus M.θL M.eLs ≤ M.surplus M.θL x → x = M.eLs) ∧ ∀ x, M.ψ' x = M.θL → x = M.eLs :=
  (M.first_existsUnique le_rfl M.θ_lt.le).choose_spec

theorem eLs_lt : M.eLs < M.eHs := by
  by_contra h
  have := M.effort.mono (not_lt.1 h)
  rw [M.eHs_spec.2.1, M.eLs_spec.2.1] at this
  exact absurd M.θ_lt (not_lt.2 this)

/-! ### Tax menus -/

/-- The utility of an agent of productivity `θ` who earns `q` and pays `τ`. -/
noncomputable def utility (θ q τ : ℝ) : ℝ := q - τ - M.ψ (q / θ)

/-- A feasible tax menu: nonnegative incomes, the incentive constraints (7.54) and (7.55), and the
government's budget. -/
def Feasible (m : TaxMenu) : Prop :=
  (0 ≤ m.qH ∧ 0 ≤ m.qL) ∧
    (M.utility M.θH m.qL m.τL ≤ M.utility M.θH m.qH m.τH ∧
      M.utility M.θL m.qH m.τH ≤ M.utility M.θL m.qL m.τL) ∧
    0 ≤ M.ν * m.τH + (1 - M.ν) * m.τL

/-- Social welfare `ν G(Ū) + (1 - ν) G(U)`. -/
noncomputable def welfare (m : TaxMenu) : ℝ :=
  M.ν * M.G (M.utility M.θH m.qH m.τH) + (1 - M.ν) * M.G (M.utility M.θL m.qL m.τL)

/-- An optimal menu is feasible and gives at least the welfare of every feasible menu. -/
def Optimal (m : TaxMenu) : Prop :=
  M.Feasible m ∧ ∀ x, M.Feasible x → M.welfare x ≤ M.welfare m

/-- **(7.54)-(7.56)** (Laffont-Martimort, pp. 278-279), with (7.55) corrected: the constraints in
terms of the utilities `Ū`, `U` and the efforts `ē = q̄/θ̄`, `e = q/θ`. -/
theorem equation_7_54_7_56 (m : TaxMenu) :
    let UH := M.utility M.θH m.qH m.τH
    let UL := M.utility M.θL m.qL m.τL
    let eH := m.qH / M.θH
    let eL := m.qL / M.θL
    M.utility M.θH m.qL m.τL = UL + M.Phi eL ∧
      M.utility M.θL m.qH m.τH = UH - M.Phi (eH * (M.θH / M.θL)) ∧
      M.ν * m.τH + (1 - M.ν) * m.τL = M.ν * (M.θH * eH - M.ψ eH) +
        (1 - M.ν) * (M.θL * eL - M.ψ eL) - (M.ν * UH + (1 - M.ν) * UL) ∧
      (M.Feasible m ↔ (0 ≤ eH ∧ 0 ≤ eL) ∧ UH ≥ UL + M.Phi eL ∧
        UL ≥ UH - M.Phi (eH * (M.θH / M.θL)) ∧
        M.ν * (M.θH * eH - M.ψ eH) + (1 - M.ν) * (M.θL * eL - M.ψ eL) ≥
          M.ν * UH + (1 - M.ν) * UL) := by
  have hH := M.θH_pos
  have hL := M.θL_pos
  have a1 : M.utility M.θH m.qL m.τL =
      M.utility M.θL m.qL m.τL + M.Phi (m.qL / M.θL) := by
    have : M.ρ * (m.qL / M.θL) = m.qL / M.θH := by simp only [ρ]; field_simp
    simp only [utility, Phi, this]; ring
  have a2 : M.utility M.θL m.qH m.τH =
      M.utility M.θH m.qH m.τH - M.Phi (m.qH / M.θH * (M.θH / M.θL)) := by
    have e1 : m.qH / M.θH * (M.θH / M.θL) = m.qH / M.θL := by field_simp
    have e2 : M.ρ * (m.qH / M.θL) = m.qH / M.θH := by simp only [ρ]; field_simp
    simp only [utility, Phi, e1, e2]; ring
  have a3 : M.ν * m.τH + (1 - M.ν) * m.τL = M.ν * (M.θH * (m.qH / M.θH) - M.ψ (m.qH / M.θH)) +
      (1 - M.ν) * (M.θL * (m.qL / M.θL) - M.ψ (m.qL / M.θL)) -
        (M.ν * M.utility M.θH m.qH m.τH + (1 - M.ν) * M.utility M.θL m.qL m.τL) := by
    rw [mul_div_cancel₀ _ hH.ne', mul_div_cancel₀ _ hL.ne']
    simp only [utility]; ring
  refine ⟨a1, a2, a3, ?_⟩
  have b1 : 0 ≤ m.qH / M.θH ↔ 0 ≤ m.qH :=
    ⟨fun h => by simpa [mul_div_cancel₀ _ hH.ne'] using mul_nonneg hH.le h,
      fun h => div_nonneg h hH.le⟩
  have b2 : 0 ≤ m.qL / M.θL ↔ 0 ≤ m.qL :=
    ⟨fun h => by simpa [mul_div_cancel₀ _ hL.ne'] using mul_nonneg hL.le h,
      fun h => div_nonneg h hL.le⟩
  rw [Feasible, a1, a2, a3, b1, b2, sub_nonneg, and_assoc (a := M.utility M.θL m.qL m.τL + _ ≤ _)]

/-- **(7.55) as printed is false** (Laffont-Martimort, p. 278): the less productive agent's payoff
from the other contract is not `Ū - Φ(ē)`. -/
theorem equation_7_55_printed_false : ∃ M : TaxModel, ∃ m : TaxMenu,
    M.utility M.θL m.qH m.τH ≠ M.utility M.θH m.qH m.τH - M.Phi (m.qH / M.θH) := by
  refine ⟨expTax, ⟨2, 0, 0, 0⟩, ?_⟩
  simp only [utility, Phi, ρ, expTax]
  norm_num

/-! ### The reduced problem -/

/-- The total surplus per head when the productive agent has his first-best effort and the other
agent the effort `e`. -/
noncomputable def resources (e : ℝ) : ℝ :=
  M.ν * M.surplus M.θH M.eHs + (1 - M.ν) * M.surplus M.θL e

/-- The utility `Ū` when the budget and (7.54) bind. -/
noncomputable def UH (e : ℝ) : ℝ := M.resources e + (1 - M.ν) * M.Phi e

/-- The utility `U` when the budget and (7.54) bind. -/
noncomputable def UL (e : ℝ) : ℝ := M.resources e - M.ν * M.Phi e

/-- Welfare as a function of the effort `e` of the less productive agent. -/
noncomputable def W (e : ℝ) : ℝ := M.ν * M.G (M.UH e) + (1 - M.ν) * M.G (M.UL e)

theorem G_tangent (a x : ℝ) : M.G x ≤ M.G a + M.G' a * (x - a) ∧
    (M.G a + M.G' a * (x - a) ≤ M.G x → x = a) := by
  have hd : ∀ y, HasDerivAt (fun y => M.G' a * y - M.G y) (M.G' a - M.G' y) y := fun y =>
    (((hasDerivAt_id y).const_mul _).sub (M.G_deriv y)).congr_deriv (by rw [mul_one])
  have hm : Monotone fun y => M.G' a - M.G' y := fun _ _ h =>
    sub_le_sub_left (M.G'_anti.antitone h) _
  have h1 := (min_iff_deriv_zero hd hm a).2 (sub_self _)
  refine ⟨by linarith [h1 x], fun h => ?_⟩
  have h2 := (min_iff_deriv_zero hd hm x).1 fun y => by linarith [h1 y]
  exact (M.G'_anti.injective (sub_eq_zero.1 h2)).symm

theorem G_mono : Monotone M.G := monotone_of_hasDerivAt_nonneg M.G_deriv fun x => (M.G'_pos x).le

/-- Among utilities with mean at most `R` and difference at least `D ≥ 0`, welfare is largest, only,
at mean `R` and difference `D`. -/
theorem welfare_bound {R D x y : ℝ} (hD : 0 ≤ D) (h1 : M.ν * x + (1 - M.ν) * y ≤ R)
    (h2 : D ≤ x - y) :
    M.ν * M.G x + (1 - M.ν) * M.G y ≤
        M.ν * M.G (R + (1 - M.ν) * D) + (1 - M.ν) * M.G (R - M.ν * D) ∧
      (M.ν * M.G (R + (1 - M.ν) * D) + (1 - M.ν) * M.G (R - M.ν * D) ≤
        M.ν * M.G x + (1 - M.ν) * M.G y → x = R + (1 - M.ν) * D ∧ y = R - M.ν * D) := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  set a := R + (1 - M.ν) * D with ha
  set b := R - M.ν * D with hb
  have hab : b ≤ a := by rw [ha, hb]; linarith
  have tx := M.G_tangent a x
  have ty := M.G_tangent b y
  have hg := M.G'_anti.antitone hab
  have ga := M.G'_pos a
  have e1 : M.ν * (x - a) + (1 - M.ν) * (y - b) ≤ 0 := by rw [ha, hb]; linarith
  have e2 : y - b ≤ x - a := by rw [ha, hb]; linarith
  have e3 : y - b ≤ 0 := by nlinarith
  have k1 := mul_nonneg ga.le (neg_nonneg.2 e1)
  have k2 := mul_nonneg (mul_nonneg n1.le (sub_nonneg.2 hg)) (neg_nonneg.2 e3)
  have key : M.ν * (M.G' a * (x - a)) + (1 - M.ν) * (M.G' b * (y - b)) ≤ 0 := by linarith
  have t1 := mul_le_mul_of_nonneg_left tx.1 n0.le
  have t2 := mul_le_mul_of_nonneg_left ty.1 n1.le
  refine ⟨by linarith, fun h => ⟨tx.2 ?_, ty.2 ?_⟩⟩
  · exact le_of_mul_le_mul_left (by linarith) n0
  · exact le_of_mul_le_mul_left (by linarith) n1

/-- Every feasible menu gives at most the welfare `W(e)` at the effort of its less productive agent,
and strictly less unless the productive agent's effort is first best and the budget and (7.54) bind.
-/
theorem taxation_bound {m : TaxMenu} (h : M.Feasible m) :
    0 ≤ m.qL / M.θL ∧ M.welfare m ≤ M.W (m.qL / M.θL) ∧
      (M.W (m.qL / M.θL) ≤ M.welfare m → m.qH / M.θH = M.eHs ∧
        M.utility M.θH m.qH m.τH = M.UH (m.qL / M.θL) ∧
        M.utility M.θL m.qL m.τL = M.UL (m.qL / M.θL)) := by
  obtain ⟨-, -, -, hi⟩ := M.equation_7_54_7_56 m
  obtain ⟨⟨-, h2⟩, h3, -, h5⟩ := hi.1 h
  have hs := mul_le_mul_of_nonneg_left (M.eHs_spec.2.2.1 (m.qH / M.θH)) M.ν_pos.le
  have hR : M.ν * M.utility M.θH m.qH m.τH + (1 - M.ν) * M.utility M.θL m.qL m.τL ≤
      M.resources (m.qL / M.θL) := by
    simp only [resources, surplus] at hs ⊢; linarith
  obtain ⟨b1, b2⟩ := M.welfare_bound (M.Phi_nonneg h2) hR (by linarith)
  refine ⟨h2, b1, fun hw => ?_⟩
  obtain ⟨c1, c2⟩ := b2 hw
  refine ⟨M.eHs_spec.2.2.2.1 _ (le_of_mul_le_mul_left ?_ M.ν_pos), c1, c2⟩
  rw [c1, c2] at h5
  simp only [resources, surplus] at h5 ⊢
  linarith

/-- The menu with the first-best effort for the productive agent, effort `e` for the other agent,
and binding budget and (7.54). -/
noncomputable def menuAt (e : ℝ) : TaxMenu :=
  ⟨M.θH * M.eHs, M.θH * M.eHs - M.ψ M.eHs - M.UH e, M.θL * e, M.θL * e - M.ψ e - M.UL e⟩

theorem menuAt_values (e : ℝ) : (M.menuAt e).qH / M.θH = M.eHs ∧ (M.menuAt e).qL / M.θL = e ∧
    M.utility M.θH (M.menuAt e).qH (M.menuAt e).τH = M.UH e ∧
    M.utility M.θL (M.menuAt e).qL (M.menuAt e).τL = M.UL e := by
  have e1 : (M.menuAt e).qH / M.θH = M.eHs := mul_div_cancel_left₀ _ M.θH_pos.ne'
  have e2 : (M.menuAt e).qL / M.θL = e := mul_div_cancel_left₀ _ M.θL_pos.ne'
  refine ⟨e1, e2, ?_, ?_⟩
  · simp only [utility, e1]; simp only [menuAt]; ring
  · simp only [utility, e2]; simp only [menuAt]; ring

theorem menuAt_feasible {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ M.eLs) : M.Feasible (M.menuAt e) := by
  obtain ⟨-, -, -, hi⟩ := M.equation_7_54_7_56 (M.menuAt e)
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values e
  rw [v1, v2, v3, v4] at hi
  have hr : 1 ≤ M.θH / M.θL := (one_le_div M.θL_pos).2 M.θ_lt.le
  have h2 : e ≤ M.eHs * (M.θH / M.θL) :=
    (h1.trans M.eLs_lt.le).trans (le_mul_of_one_le_right M.eHs_spec.1.le hr)
  have h3 := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans h2)) h2
  refine hi.2 ⟨⟨M.eHs_spec.1.le, h0⟩, ?_, ?_, ?_⟩
  · simp only [UH, UL]; linarith
  · simp only [UH, UL]; linarith
  · simp only [UH, UL, resources, surplus]; linarith

/-! ### The effort of the less productive agent -/

theorem surplus_deriv (θ e : ℝ) : HasDerivAt (M.surplus θ) (θ - M.ψ' e) e :=
  (((hasDerivAt_id e).const_mul θ).sub (M.effort.deriv e)).congr_deriv (by rw [mul_one])

theorem resources_deriv (e : ℝ) :
    HasDerivAt M.resources ((1 - M.ν) * (M.θL - M.ψ' e)) e :=
  ((M.surplus_deriv M.θL e).const_mul (1 - M.ν)).const_add _

/-- The derivative of `W`. -/
theorem W_deriv (e : ℝ) : HasDerivAt M.W ((1 - M.ν) *
    ((M.θL - M.ψ' e) * (M.ν * M.G' (M.UH e) + (1 - M.ν) * M.G' (M.UL e)) -
      M.ν * (M.G' (M.UL e) - M.G' (M.UH e)) * M.Phi' e)) e := by
  have h1 : HasDerivAt M.UH ((1 - M.ν) * (M.θL - M.ψ' e) + (1 - M.ν) * M.Phi' e) e :=
    (M.resources_deriv e).add ((M.Phi_deriv e).const_mul _)
  have h2 : HasDerivAt M.UL ((1 - M.ν) * (M.θL - M.ψ' e) - M.ν * M.Phi' e) e :=
    (M.resources_deriv e).sub ((M.Phi_deriv e).const_mul _)
  refine ((((M.G_deriv _).comp e h1).const_mul M.ν).add
    (((M.G_deriv _).comp e h2).const_mul (1 - M.ν))).congr_deriv ?_
  ring

/-- **Existence and uniqueness** of the effort of the less productive agent. -/
theorem effort_existsUnique : ∃! e, 0 ≤ e ∧ ∀ x, 0 ≤ x → M.W x ≤ M.W e := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  have hcont : Continuous M.W := continuous_iff_continuousAt.2 fun e => (M.W_deriv e).continuousAt
  obtain ⟨e, he, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 M.eLs_spec.1.le) hcont.continuousOn
  have hbest : ∀ x, 0 ≤ x → M.W x ≤ M.W e := by
    intro x hx
    rcases le_total x M.eLs with h | h
    · exact hmax ⟨hx, h⟩
    · refine le_trans ?_ (hmax ⟨M.eLs_spec.1.le, le_rfl⟩)
      have h1 := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 M.eLs_spec.1.le) (Set.mem_Ici.2 hx) h
      have h2 := mul_le_mul_of_nonneg_left (M.eLs_spec.2.2.1 x) n1.le
      refine (M.welfare_bound (M.Phi_nonneg M.eLs_spec.1.le) ?_ ?_).1
      · simp only [UH, UL, resources]; linarith
      · simp only [UH, UL]; linarith
  refine ⟨e, ⟨he.1, hbest⟩, ?_⟩
  have strict : ∀ a b, 0 ≤ a → a < b → (∀ x, 0 ≤ x → M.W x ≤ M.W a) →
      (∀ x, 0 ≤ x → M.W x ≤ M.W b) → False := by
    intro a b ha hab hA hB
    have hb : 0 ≤ b := ha.trans hab.le
    have hW : M.W a = M.W b := le_antisymm (hB a ha) (hA b hb)
    have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have ψc : ConvexOn ℝ Set.univ M.ψ := by
      refine Monotone.convexOn_univ_of_deriv (fun x => (M.effort.deriv x).differentiableAt) ?_
      rw [show deriv M.ψ = M.ψ' from funext fun x => (M.effort.deriv x).deriv]
      exact M.effort.mono
    set m := 1 / 2 * a + 1 / 2 * b with hm
    have hm0 : 0 ≤ m := by rw [hm]; linarith
    have c1 := ψc.2 (Set.mem_univ a) (Set.mem_univ b) hp hp hs
    have c2 := ψc.2 (Set.mem_univ (M.ρ * a)) (Set.mem_univ (M.ρ * b)) hp hp hs
    have c3 := M.claim_7_tax_Phi.2.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hp hp hs
    simp only [smul_eq_mul] at c1 c2 c3
    rw [show 1 / 2 * (M.ρ * a) + 1 / 2 * (M.ρ * b) = M.ρ * m by rw [hm]; ring] at c2
    rw [← hm] at c1 c3
    have hS : 1 / 2 * M.surplus M.θL a + 1 / 2 * M.surplus M.θL b ≤ M.surplus M.θL m := by
      simp only [surplus]; rw [hm]; rw [hm] at c1; linarith
    have uH : 1 / 2 * M.UH a + 1 / 2 * M.UH b ≤ M.UH m := by
      have e1 : ∀ x, M.UH x = M.ν * M.surplus M.θH M.eHs +
          (1 - M.ν) * (M.θL * x - M.ψ (M.ρ * x)) := fun x => by
        simp only [UH, resources, surplus, Phi]; ring
      have := mul_le_mul_of_nonneg_left c2 n1.le
      rw [e1, e1, e1]
      have e2 : M.θL * m = 1 / 2 * (M.θL * a) + 1 / 2 * (M.θL * b) := by rw [hm]; ring
      rw [e2]; linarith
    have uL : 1 / 2 * M.UL a + 1 / 2 * M.UL b ≤ M.UL m := by
      have k1 := mul_le_mul_of_nonneg_left hS n1.le
      have k2 := mul_le_mul_of_nonneg_left c3 n0.le
      simp only [UL, resources]; linarith
    have key : ∀ x y, 1 / 2 * M.G x + 1 / 2 * M.G y ≤ M.G (1 / 2 * x + 1 / 2 * y) ∧
        (M.G (1 / 2 * x + 1 / 2 * y) ≤ 1 / 2 * M.G x + 1 / 2 * M.G y → x = y) := by
      intro x y
      have t1 := M.G_tangent (1 / 2 * x + 1 / 2 * y) x
      have t2 := M.G_tangent (1 / 2 * x + 1 / 2 * y) y
      set g := M.G' (1 / 2 * x + 1 / 2 * y)
      have e1 : g * (x - (1 / 2 * x + 1 / 2 * y)) + g * (y - (1 / 2 * x + 1 / 2 * y)) = 0 := by
        ring
      refine ⟨by linarith [t1.1, t2.1], fun h => ?_⟩
      have := t1.2 (by linarith [t2.1])
      linarith
    have kH := key (M.UH a) (M.UH b)
    have kL := key (M.UL a) (M.UL b)
    have gH := kH.1.trans (M.G_mono uH)
    have gL := kL.1.trans (M.G_mono uL)
    have hmid := hA m hm0
    have pH := mul_le_mul_of_nonneg_left gH n0.le
    have pL := mul_le_mul_of_nonneg_left gL n1.le
    simp only [W] at hW hmid
    have eqH := kH.2 (by
      have h1 := M.G_mono uH
      refine h1.trans (le_of_mul_le_mul_left ?_ n0)
      linarith)
    have eqL := kL.2 (by
      have h1 := M.G_mono uL
      refine h1.trans (le_of_mul_le_mul_left ?_ n1)
      linarith)
    have eR : M.surplus M.θL a = M.surplus M.θL b := by
      have : (1 - M.ν) * M.surplus M.θL a = (1 - M.ν) * M.surplus M.θL b := by
        simp only [UH, UL, resources] at eqH eqL
        linear_combination M.ν * eqH + (1 - M.ν) * eqL
      exact mul_left_cancel₀ n1.ne' this
    have eΦ : M.Phi a = M.Phi b := by simp only [UH, UL] at eqH eqL; linarith
    have hmono : MonotoneOn (fun x => M.Phi x - (1 - M.ρ) * M.ψ x) (Set.Ici 0) := by
      have hd : ∀ x, HasDerivAt (fun x => M.Phi x - (1 - M.ρ) * M.ψ x)
          (M.Phi' x - (1 - M.ρ) * M.ψ' x) x := fun x =>
        (M.Phi_deriv x).sub ((M.effort.deriv x).const_mul _)
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact sub_nonneg.2 (M.Phi'_ge (le_of_lt hx))
    have h1 := hmono (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hab.le
    simp only [eΦ] at h1
    simp only [surplus] at eR
    have h2 : M.ψ b - M.ψ a = M.θL * (b - a) := by linarith
    have h3 : 0 < (1 - M.ρ) * (M.ψ b - M.ψ a) := by
      rw [h2]; exact mul_pos (sub_pos.2 M.ρ_lt) (mul_pos M.θL_pos (sub_pos.2 hab))
    linarith
  rintro y ⟨hy0, hy⟩
  rcases lt_trichotomy y e with h | h | h
  · exact (strict _ _ hy0 h hy hbest).elim
  · exact h
  · exact (strict _ _ he.1 h hbest hy).elim

/-- The second-best effort `e^SB` of the less productive agent. -/
noncomputable def eSB : ℝ := M.effort_existsUnique.exists.choose

theorem eSB_spec : 0 ≤ M.eSB ∧ ∀ x, 0 ≤ x → M.W x ≤ M.W M.eSB :=
  M.effort_existsUnique.exists.choose_spec

/-- **(7.62) and its consequences** (Laffont-Martimort, p. 280), with the argument of `Φ'`
corrected: the effort is positive, satisfies the first-order condition, and is below the first best;
the utilities differ, and `Φ` and `Φ'` are positive at this effort. -/
theorem equation_7_62 : 0 < M.eSB ∧
    M.ψ' M.eSB = M.θL - M.ν * (M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB)) /
      (M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB)) * M.Phi' M.eSB ∧
    M.eSB < M.eLs ∧ M.ψ' M.eSB < M.θL ∧ 0 < M.Phi' M.eSB ∧ 0 < M.Phi M.eSB ∧
    M.UL M.eSB < M.UH M.eSB := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  obtain ⟨h0, hm⟩ := M.eSB_spec
  have hpos : 0 < M.eSB := by
    refine lt_of_le_of_ne h0 fun h => ?_
    have hd := M.W_deriv 0
    have e : M.UL 0 = M.UH 0 := by simp only [UL, UH, M.Phi_zero]; ring
    have h1 := right_deriv_nonpos (hd.hasDerivWithinAt (s := Set.Ioi 0)) fun x hx => by
      have := hm x hx.le
      rwa [← h] at this
    rw [e, sub_self, mul_zero, zero_mul, sub_zero] at h1
    have h2 : 0 < (1 - M.ν) * ((M.θL - M.ψ' 0) *
        (M.ν * M.G' (M.UH 0) + (1 - M.ν) * M.G' (M.UH 0))) := by
      refine mul_pos n1 (mul_pos (sub_pos.2 M.start) ?_)
      have := M.G'_pos (M.UH 0)
      have := mul_pos n0 this
      have := mul_pos n1 (M.G'_pos (M.UH 0))
      linarith
    exact absurd h1 (not_le.2 h2)
  have hz : (1 - M.ν) * ((M.θL - M.ψ' M.eSB) *
      (M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB)) -
        M.ν * (M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB)) * M.Phi' M.eSB) = 0 := by
    refine IsLocalMax.hasDerivAt_eq_zero ?_ (M.W_deriv M.eSB)
    filter_upwards [lt_mem_nhds hpos] with x hx using hm x hx.le
  have hz' := (mul_eq_zero.1 hz).resolve_left n1.ne'
  have hμ : 0 < M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB) :=
    add_pos (mul_pos n0 (M.G'_pos _)) (mul_pos n1 (M.G'_pos _))
  have hΦ' : 0 < M.Phi' M.eSB := by
    refine lt_of_le_of_ne (M.Phi'_nonneg h0) fun h => ?_
    rw [← h, mul_zero, sub_zero] at hz'
    have h1 := (mul_eq_zero.1 hz').resolve_right hμ.ne'
    have h2 := M.Phi'_ge h0
    have h3 : M.ψ' M.eSB = M.θL := by linarith
    rw [← h, h3] at h2
    exact absurd h2 (not_le.2 (mul_pos (sub_pos.2 M.ρ_lt) M.θL_pos))
  have hΦ : 0 < M.Phi M.eSB := by
    refine lt_of_le_of_ne (M.Phi_nonneg h0) fun h => hΦ'.ne' ?_
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (M.Phi_deriv M.eSB)
    filter_upwards [lt_mem_nhds hpos] with x hx
    rw [← h]; exact M.Phi_nonneg hx.le
  have hU : M.UL M.eSB < M.UH M.eSB := by simp only [UL, UH]; linarith
  have hG : 0 < M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB) := sub_pos.2 (M.G'_anti hU)
  have hf : M.ψ' M.eSB = M.θL - M.ν * (M.G' (M.UL M.eSB) - M.G' (M.UH M.eSB)) /
      (M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB)) * M.Phi' M.eSB := by
    rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', div_eq_iff hμ.ne']
    linarith
  have hlt : M.ψ' M.eSB < M.θL := by
    rw [hf]
    linarith [mul_pos (div_pos (mul_pos n0 hG) hμ) hΦ']
  refine ⟨hpos, hf, ?_, hlt, hΦ', hΦ, hU⟩
  by_contra hc
  have := M.effort.mono (not_lt.1 hc)
  rw [M.eLs_spec.2.1] at this
  linarith

/-! ### The optimal menu -/

/-- The second-best tax menu. -/
noncomputable def sbMenu : TaxMenu := M.menuAt M.eSB

/-- **The optimal tax menu** (Laffont-Martimort, pp. 279-280). `sbMenu` is the only menu that is
optimal among all feasible ones. The constraint (7.55), left out by the book for the reader to
check, holds at it. -/
theorem taxation_optimal_iff (m : TaxMenu) : M.Optimal m ↔ m = M.sbMenu := by
  obtain ⟨h0, hm⟩ := M.eSB_spec
  have hle := M.equation_7_62.2.2.1.le
  have hf : M.Feasible M.sbMenu := M.menuAt_feasible h0 hle
  have hW : M.welfare M.sbMenu = M.W M.eSB := by
    obtain ⟨-, -, v3, v4⟩ := M.menuAt_values M.eSB
    simp only [welfare, sbMenu, v3, v4, W]
  constructor
  · rintro ⟨hF, hbest⟩
    obtain ⟨b0, b1, b2⟩ := M.taxation_bound hF
    have h1 := hbest _ hf
    rw [hW] at h1
    have he : m.qL / M.θL = M.eSB := by
      refine M.effort_existsUnique.unique ⟨b0, fun x hx => ?_⟩ M.eSB_spec
      exact ((hm x hx).trans h1).trans b1
    rw [he] at b1 b2
    obtain ⟨c1, c2, c3⟩ := b2 h1
    have d1 : m.qH = M.θH * M.eHs := by
      rw [← c1, mul_div_cancel₀ _ M.θH_pos.ne']
    have d2 : m.qL = M.θL * M.eSB := by
      rw [← he, mul_div_cancel₀ _ M.θL_pos.ne']
    simp only [utility, c1] at c2
    simp only [utility, he] at c3
    obtain ⟨qH, τH, qL, τL⟩ := m
    simp only at d1 d2 c2 c3
    simp only [sbMenu, menuAt, TaxMenu.mk.injEq]
    exact ⟨d1, by linarith, d2, by linarith⟩
  · rintro rfl
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨b0, b1, -⟩ := M.taxation_bound hx
    rw [hW]
    exact b1.trans (hm _ b0)

/-- Existence and uniqueness of the optimal tax menu. -/
theorem taxation_existsUnique : ∃! m, M.Optimal m :=
  ⟨M.sbMenu, (M.taxation_optimal_iff _).2 rfl, fun _ h => (M.taxation_optimal_iff _).1 h⟩

/-- **The second-best taxation optimum** (Laffont-Martimort, pp. 279-280), derived at every optimal
menu: the budget and (7.54) bind, (7.55) is slack, `ψ'(ē) = θ̄`, the effort of the less productive
agent is positive but below its first-best value, and the productive agent is better off. -/
theorem claim_7_taxation_optimum {m : TaxMenu} (h : M.Optimal m) :
    M.ν * m.τH + (1 - M.ν) * m.τL = 0 ∧
      M.utility M.θH m.qH m.τH = M.utility M.θH m.qL m.τL ∧
      M.utility M.θL m.qH m.τH < M.utility M.θL m.qL m.τL ∧
      M.ψ' (m.qH / M.θH) = M.θH ∧ 0 < m.qL / M.θL ∧ m.qL / M.θL < M.eLs ∧
      M.utility M.θL m.qL m.τL < M.utility M.θH m.qH m.τH := by
  rw [(M.taxation_optimal_iff m).1 h]
  obtain ⟨h1, -, h3, -, h5, -, h6⟩ := M.equation_7_62
  obtain ⟨a1, a2, a3, -⟩ := M.equation_7_54_7_56 M.sbMenu
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  change M.utility M.θH M.sbMenu.qH M.sbMenu.τH = _ at v3
  change M.utility M.θL M.sbMenu.qL M.sbMenu.τL = _ at v4
  rw [v2, v4] at a1
  rw [v1, v3] at a2
  rw [v1, v2, v3, v4] at a3
  rw [v1, v2, v3, v4, a1, a2, a3]
  refine ⟨?_, ?_, ?_, M.eHs_spec.2.1, h1, h3, h6⟩
  · simp only [UH, UL, resources, surplus]; ring
  · simp only [UH, UL]; ring
  · have hr : 1 ≤ M.θH / M.θL := (one_le_div M.θL_pos).2 M.θ_lt.le
    have h2 : M.eSB < M.eHs * (M.θH / M.θL) :=
      (h3.trans M.eLs_lt).trans_le (le_mul_of_one_le_right M.eHs_spec.1.le hr)
    have hc := M.claim_7_tax_Phi.2.le_slope_of_hasDerivAt (Set.mem_Ici.2 h1.le)
      (Set.mem_Ici.2 (h1.le.trans h2.le)) h2 (M.Phi_deriv M.eSB)
    have h7 := h5.trans_le hc
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 h2)] at h7
    simp only [UH, UL]; linarith

/-- **(7.57)-(7.61)** (Laffont-Martimort, p. 279). There are multipliers `μ` of the budget (7.56)
and `λ` of (7.54), both positive, for which the first-order conditions hold at the optimum. They are
given by (7.59) and (7.60). -/
theorem equation_7_57_7_61 :
    let gH := M.G' (M.UH M.eSB)
    let gL := M.G' (M.UL M.eSB)
    ∃ μ l : ℝ, M.ν * gH = μ * M.ν - l ∧ (1 - M.ν) * gL = μ * (1 - M.ν) + l ∧
      μ = M.ν * gH + (1 - M.ν) * gL ∧ l = M.ν * (1 - M.ν) * (gL - gH) ∧ 0 < μ ∧ 0 < l ∧
      M.ψ' M.eHs = M.θH ∧ μ * (1 - M.ν) * (M.θL - M.ψ' M.eSB) = l * M.Phi' M.eSB := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  obtain ⟨-, hf, -, -, -, -, hU⟩ := M.equation_7_62
  have hG := sub_pos.2 (M.G'_anti hU)
  have hμ : 0 < M.ν * M.G' (M.UH M.eSB) + (1 - M.ν) * M.G' (M.UL M.eSB) :=
    add_pos (mul_pos n0 (M.G'_pos _)) (mul_pos n1 (M.G'_pos _))
  refine ⟨_, _, by ring, by ring, rfl, rfl, hμ, mul_pos (mul_pos n0 n1) hG, M.eHs_spec.2.1, ?_⟩
  rw [hf]
  field_simp
  ring

/-- **Complete information** (Laffont-Martimort, p. 280). When only the budget constrains the
government, the unique optimum equalises the utilities and gives both agents their first-best
efforts, `ψ'(ē*) = θ̄` and `ψ'(e*) = θ`. -/
theorem claim_7_taxation_firstBest {UH UL eH eL : ℝ}
    (hb : M.ν * UH + (1 - M.ν) * UL ≤
      M.ν * M.surplus M.θH eH + (1 - M.ν) * M.surplus M.θL eL) :
    M.ν * M.G UH + (1 - M.ν) * M.G UL ≤ M.G (M.resources M.eLs) ∧
      (M.ν * M.G UH + (1 - M.ν) * M.G UL = M.G (M.resources M.eLs) ↔
        UH = M.resources M.eLs ∧ UL = M.resources M.eLs ∧ eH = M.eHs ∧ eL = M.eLs) := by
  have n0 := M.ν_pos
  have n1 := M.one_sub_ν_pos
  have s1 := mul_le_mul_of_nonneg_left (M.eHs_spec.2.2.1 eH) n0.le
  have s2 := mul_le_mul_of_nonneg_left (M.eLs_spec.2.2.1 eL) n1.le
  set c := M.resources M.eLs with hc
  have hR : M.ν * M.surplus M.θH M.eHs + (1 - M.ν) * M.surplus M.θL M.eLs = c := rfl
  have t1 := M.G_tangent c UH
  have t2 := M.G_tangent c UL
  have u1 := mul_le_mul_of_nonneg_left t1.1 n0.le
  have u2 := mul_le_mul_of_nonneg_left t2.1 n1.le
  have k := mul_nonneg (M.G'_pos c).le
    (show 0 ≤ c - (M.ν * UH + (1 - M.ν) * UL) by linarith)
  refine ⟨by linarith, ⟨fun h => ?_, ?_⟩⟩
  · have e1 := t1.2 (le_of_mul_le_mul_left (by linarith) n0)
    have e2 := t2.2 (le_of_mul_le_mul_left (by linarith) n1)
    rw [e1, e2] at hb
    exact ⟨e1, e2, M.eHs_spec.2.2.2.1 _ (le_of_mul_le_mul_left (by linarith) n0),
      M.eLs_spec.2.2.2.1 _ (le_of_mul_le_mul_left (by linarith) n1)⟩
  · rintro ⟨rfl, h2, -, -⟩
    rw [h2]; ring

/-! ### The income tax -/

/-- An income tax `T(q)` implements the second best when each agent, free to choose any income
`q ≥ 0`, finds the income of the optimal menu best and pays the tax of the optimal menu. -/
def Implements (T : ℝ → ℝ) : Prop :=
  (T M.sbMenu.qH = M.sbMenu.τH ∧ T M.sbMenu.qL = M.sbMenu.τL) ∧
    (∀ q, 0 ≤ q → M.utility M.θH q (T q) ≤ M.UH M.eSB) ∧
    ∀ q, 0 ≤ q → M.utility M.θL q (T q) ≤ M.UL M.eSB

/-- The lowest tax that implements the second best: it leaves each agent at most his second-best
utility at every income. -/
noncomputable def taxSchedule (q : ℝ) : ℝ :=
  q - min (M.UL M.eSB + M.ψ (q / M.θL)) (M.UH M.eSB + M.ψ (q / M.θH))

theorem scaled_eq (q : ℝ) : M.ρ * (q / M.θL) = q / M.θH := by
  have := M.θL_pos.ne'
  have := M.θH_pos.ne'
  simp only [ρ]; field_simp

theorem sb_incomes : M.sbMenu.qL = M.θL * M.eSB ∧ M.sbMenu.qH = M.θH * M.eHs ∧
    0 < M.sbMenu.qL ∧ M.sbMenu.qL < M.sbMenu.qH := by
  obtain ⟨h1, -, h3, -⟩ := M.equation_7_62
  refine ⟨rfl, rfl, mul_pos M.θL_pos h1, ?_⟩
  change M.θL * M.eSB < M.θH * M.eHs
  exact mul_lt_mul M.θ_lt (h3.trans M.eLs_lt).le h1 M.θH_pos.le

/-- Up to the income of the less productive agent the schedule follows his indifference curve, and
from there on the one of the productive agent. -/
theorem taxSchedule_eq {q : ℝ} (hq : 0 ≤ q) :
    (q ≤ M.sbMenu.qL → M.taxSchedule q = q - (M.UL M.eSB + M.ψ (q / M.θL))) ∧
      (M.sbMenu.qL ≤ q → M.taxSchedule q = q - (M.UH M.eSB + M.ψ (q / M.θH))) := by
  have h0 := M.equation_7_62.1.le
  have hx : 0 ≤ q / M.θL := div_nonneg hq M.θL_pos.le
  have hU : M.UH M.eSB = M.UL M.eSB + M.Phi M.eSB := by simp only [UH, UL]; ring
  have hΦ : M.ψ (q / M.θL) = M.ψ (q / M.θH) + M.Phi (q / M.θL) := by
    simp only [Phi, M.scaled_eq]; ring
  constructor <;> intro h
  · have h1 : q / M.θL ≤ M.eSB := by
      rw [div_le_iff₀ M.θL_pos, mul_comm]; exact h
    have := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 h0) h1
    rw [taxSchedule, min_eq_left (by linarith)]
  · have h1 : M.eSB ≤ q / M.θL := by
      rw [le_div_iff₀ M.θL_pos, mul_comm]; exact h
    have := M.claim_7_tax_Phi.1 (Set.mem_Ici.2 h0) (Set.mem_Ici.2 hx) h1
    rw [taxSchedule, min_eq_right (by linarith)]

/-- **The optimum can be implemented by an income tax** (Laffont-Martimort, p. 280). -/
theorem taxSchedule_implements : M.Implements M.taxSchedule := by
  obtain ⟨-, -, h3, h4⟩ := M.sb_incomes
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  refine ⟨⟨?_, ?_⟩, fun q _ => ?_, fun q _ => ?_⟩
  · rw [(M.taxSchedule_eq (h3.trans h4).le).2 h4.le, v1]
    simp only [sbMenu, menuAt]; ring
  · rw [(M.taxSchedule_eq h3.le).1 le_rfl, v2]
    simp only [sbMenu, menuAt]; ring
  · have := min_le_right (M.UL M.eSB + M.ψ (q / M.θL)) (M.UH M.eSB + M.ψ (q / M.θH))
    simp only [utility, taxSchedule]; linarith
  · have := min_le_left (M.UL M.eSB + M.ψ (q / M.θL)) (M.UH M.eSB + M.ψ (q / M.θH))
    simp only [utility, taxSchedule]; linarith

theorem psi_income_deriv {θ : ℝ} (q : ℝ) :
    HasDerivAt (fun q => M.ψ (q / θ)) (M.ψ' (q / θ) / θ) q := by
  have h1 : HasDerivAt (fun q : ℝ => q / θ) (1 / θ) q := (hasDerivAt_id q).div_const θ
  exact ((M.effort.deriv (q / θ)).comp q h1).congr_deriv (by ring)

/-- **The first-order condition for an income tax** (Laffont-Martimort, p. 280), corrected. An agent
of productivity `θ` who is best off at an income `q > 0` where the tax is differentiable has
`θ (1 - τ'(q)) = ψ'(q/θ)`. The printed condition `θ - τ'(q) = ψ'(q/θ)` holds only if `τ'(q) = 0` or
`θ = 1`. -/
theorem claim_7_income_tax_foc {T : ℝ → ℝ} {θ q d : ℝ} (hθ : 0 < θ) (hq : 0 < q)
    (hd : HasDerivAt T d q) (hbest : ∀ x, 0 ≤ x → M.utility θ x (T x) ≤ M.utility θ q (T q)) :
    θ * (1 - d) = M.ψ' (q / θ) ∧ (θ - d = M.ψ' (q / θ) ↔ d = 0 ∨ θ = 1) := by
  have h1 : HasDerivAt (fun x => M.utility θ x (T x)) (1 - d - M.ψ' (q / θ) / θ) q :=
    ((hasDerivAt_id q).sub hd).sub (M.psi_income_deriv q)
  have h2 := IsLocalMax.hasDerivAt_eq_zero (by
    filter_upwards [lt_mem_nhds hq] with x hx using hbest x hx.le) h1
  have h3 : θ * (1 - d) = M.ψ' (q / θ) := by
    field_simp at h2; linarith
  refine ⟨h3, ?_⟩
  rw [← h3]
  constructor
  · intro h
    have : d * (θ - 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).imp id fun h => by linarith
  · rintro (rfl | rfl) <;> ring

/-- **Marginal tax rates** (Laffont-Martimort, p. 280). For *every* tax that implements the second
best: the marginal rate is zero at the income of the productive agent, if it exists there; and at
the income of the less productive agent a right-hand marginal rate is positive. -/
theorem claim_7_marginal_tax {T : ℝ → ℝ} (hT : M.Implements T) :
    (∀ d, HasDerivAt T d M.sbMenu.qH → d = 0) ∧
      ∀ d, HasDerivWithinAt T d (Set.Ioi M.sbMenu.qL) M.sbMenu.qL →
        1 - M.ψ' (M.ρ * M.eSB) / M.θH ≤ d ∧ 0 < d := by
  obtain ⟨-, -, h3, h4⟩ := M.sb_incomes
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  change M.utility M.θH M.sbMenu.qH M.sbMenu.τH = _ at v3
  change M.utility M.θL M.sbMenu.qL M.sbMenu.τL = _ at v4
  have hH := M.θH_pos
  constructor
  · intro d hd
    have := (M.claim_7_income_tax_foc hH (h3.trans h4) hd fun x hx => by
      rw [hT.1.1, v3]; exact hT.2.1 x hx).1
    rw [v1, M.eHs_spec.2.1] at this
    have h5 : M.θH * d = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left hH.ne'
  · intro d hd
    have a1 := (M.equation_7_54_7_56 M.sbMenu).1
    rw [v2, v4] at a1
    have hU : M.UH M.eSB = M.UL M.eSB + M.Phi M.eSB := by simp only [UH, UL]; ring
    have h1 : HasDerivWithinAt (fun x => M.utility M.θH x (T x))
        (1 - d - M.ψ' (M.sbMenu.qL / M.θH) / M.θH) (Set.Ioi M.sbMenu.qL) M.sbMenu.qL :=
      ((hasDerivAt_id _).hasDerivWithinAt.sub hd).sub (M.psi_income_deriv _).hasDerivWithinAt
    have h2 := right_deriv_nonpos h1 fun x hx => by
      rw [hT.1.2, a1, ← hU]; exact hT.2.1 x (h3.trans hx).le
    rw [show M.sbMenu.qL / M.θH = M.ρ * M.eSB by rw [← v2, M.scaled_eq]] at h2
    refine ⟨by linarith, ?_⟩
    have h5 : M.ψ' (M.ρ * M.eSB) < M.θH := by
      have := M.effort.mono (show M.ρ * M.eSB ≤ M.eSB by
        nlinarith [M.ρ_lt, M.equation_7_62.1])
      linarith [M.equation_7_62.2.2.2.1, M.θ_lt]
    linarith [(div_lt_one hH).2 h5]

/-- **The kink at the income of the less productive agent** (Laffont-Martimort, p. 280). No tax that
implements the second best is differentiable there, so the `τ'(q)` of the text does not exist. The
schedule `taxSchedule` has the left-hand marginal rate `1 - ψ'(e^SB)/θ`, the value that the text has
in mind, strictly between zero and one, and the marginal rate zero at the top. -/
theorem claim_7_marginal_tax_kink :
    (∀ T, M.Implements T → ¬ DifferentiableAt ℝ T M.sbMenu.qL) ∧
      HasDerivWithinAt M.taxSchedule (1 - M.ψ' M.eSB / M.θL) (Set.Iio M.sbMenu.qL) M.sbMenu.qL ∧
      0 < 1 - M.ψ' M.eSB / M.θL ∧ 1 - M.ψ' M.eSB / M.θL < 1 ∧
      HasDerivAt M.taxSchedule 0 M.sbMenu.qH := by
  obtain ⟨-, -, h3, h4⟩ := M.sb_incomes
  obtain ⟨v1, v2, v3, v4⟩ := M.menuAt_values M.eSB
  change M.sbMenu.qH / M.θH = _ at v1
  change M.sbMenu.qL / M.θL = _ at v2
  change M.utility M.θL M.sbMenu.qL M.sbMenu.τL = _ at v4
  have hH := M.θH_pos
  have hL := M.θL_pos
  obtain ⟨k1, kf, -, k4, k5, -⟩ := M.equation_7_62
  have hψ : 0 < M.ψ' M.eSB := by
    have := mul_nonneg M.ρ_pos.le (M.effort.nonneg (M.ρ * M.eSB))
    rw [Phi'] at k5; linarith
  refine ⟨fun T hT hdiff => ?_, ?_, by linarith [(div_lt_one hL).2 k4],
    by linarith [div_pos hψ hL], ?_⟩
  · have hd := hdiff.hasDerivAt
    have a1 := (M.claim_7_income_tax_foc hL h3 hd fun x hx => by
      rw [hT.1.2, v4]; exact hT.2.2 x hx).1
    have a2 := (M.claim_7_marginal_tax hT).2 _ hd.hasDerivWithinAt
    rw [v2] at a1
    have e1 : deriv T M.sbMenu.qL = 1 - M.ψ' M.eSB / M.θL := by
      field_simp; linarith
    rw [e1] at a2
    have e2 : M.ψ' M.eSB / M.θL ≤ M.ψ' (M.ρ * M.eSB) / M.θH := by linarith [a2.1]
    rw [div_le_div_iff₀ hL hH, ← M.ρ_mul] at e2
    have e3 : M.ψ' M.eSB ≤ M.ρ * M.ψ' (M.ρ * M.eSB) := by nlinarith
    rw [Phi'] at k5; linarith
  · have h1 : HasDerivAt (fun q => q - (M.UL M.eSB + M.ψ (q / M.θL)))
        (1 - M.ψ' (M.sbMenu.qL / M.θL) / M.θL) M.sbMenu.qL :=
      (hasDerivAt_id _).sub ((M.psi_income_deriv _).const_add _)
    rw [v2] at h1
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ((M.taxSchedule_eq h3.le).1 le_rfl)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds h3)] with x hx hx0
    exact (M.taxSchedule_eq hx0.le).1 (le_of_lt hx)
  · have h1 : HasDerivAt (fun q => q - (M.UH M.eSB + M.ψ (q / M.θH)))
        (1 - M.ψ' (M.sbMenu.qH / M.θH) / M.θH) M.sbMenu.qH :=
      (hasDerivAt_id _).sub ((M.psi_income_deriv _).const_add _)
    rw [v1, M.eHs_spec.2.1, div_self hH.ne', sub_self] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h4] with x hx
    exact (M.taxSchedule_eq (h3.trans hx).le).2 hx.le

end TaxModel

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Moral hazard followed by adverse selection (Sections 7.3.1 and 7.3.2)

Laffont and Martimort, pp. 280-283. The agent first chooses an effort that raises the probability of
the low cost `θ`, then learns his cost, then reports it. Contracts are written in rents,
`K = (U, q, Ū, q̄)`.

* `strategy_iff`: effort followed by a truthful report beats every joint plan of effort and reports
  iff (7.66), (7.67) and the effort constraint (7.68) hold; `mixed_revelation`: every mechanism can
  be replaced by such a contract;
* `equation_7_63`, `firstBest_bound`: the first best;
* `proposition_7_3`: with a risk-neutral agent the residual-claimant contract attains it, also for a
  risk-averse principal; `claim_7_risk_averse_no_firstBest`: with a risk-averse agent nothing does.

Correction. In Proposition 7.3 "before risk aversion" should read "before adverse selection".
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

/-- **The model** (Laffont-Martimort, p. 281): the surplus function and the two costs of the basic
model, and an effort that raises the probability of the low cost from `ν₀ = p0` to `ν₁ = p1` at the
disutility `ψ`. -/
structure MixedModel where
  /-- The principal's surplus. -/
  S : ℝ → ℝ
  /-- The marginal surplus. -/
  S' : ℝ → ℝ
  /-- The low cost. -/
  θL : ℝ
  /-- The high cost. -/
  θH : ℝ
  /-- The effort technology. -/
  effort : Binary
  surplus : SurplusFn S S'
  θL_pos : 0 < θL
  θ_lt : θL < θH
  attain : ∃ b, 0 < b ∧ S' b < θL

/-- An example: `S(q) = 2√q`, costs `1` and `2`, probabilities `1/4` and `1/2`. -/
noncomputable def sqrtMixed (ψ : ℝ) (h : 0 < ψ) : MixedModel where
  S := fun q => 2 * √q
  S' := fun q => 1 / √q
  θL := 1
  θH := 2
  effort := ⟨1 / 4, 1 / 2, ψ, by norm_num, by norm_num, by norm_num, h⟩
  surplus := sqrtSurplus.1
  θL_pos := one_pos
  θ_lt := by norm_num
  attain := sqrtSurplus.2.2.exists_lt one_pos

/-- The same example with effort necessary for a low cost: `ν₀ = 0`. -/
noncomputable def sqrtMixedZero (ψ : ℝ) (h : 0 < ψ) : MixedModel where
  S := fun q => 2 * √q
  S' := fun q => 1 / √q
  θL := 1
  θH := 2
  effort := ⟨0, 1 / 2, ψ, le_rfl, by norm_num, by norm_num, h⟩
  surplus := sqrtSurplus.1
  θL_pos := one_pos
  θ_lt := by norm_num
  attain := sqrtSurplus.2.2.exists_lt one_pos

namespace MixedModel

variable (M : MixedModel)

/-- The pure adverse selection model when the agent exerts effort. -/
def base : BasicModel :=
  ⟨M.S, M.S', M.θL, M.θH, M.effort.p1, M.surplus, M.θL_pos, M.θ_lt, M.effort.p1_pos,
    M.effort.p1_lt_one, M.attain⟩

/-- The cost difference. -/
def Δθ : ℝ := M.θH - M.θL

/-- The first-best output `q*` at the low cost. -/
noncomputable def qL : ℝ := output M.S M.θL

/-- The first-best output `q̄*` at the high cost. -/
noncomputable def qH : ℝ := output M.S M.θH

/-- The surplus at the low cost. -/
def surplusL (q : ℝ) : ℝ := M.S q - M.θL * q

/-- The surplus at the high cost. -/
def surplusH (q : ℝ) : ℝ := M.S q - M.θH * q

/-- The reward `ψ/Δν` for a low cost that makes effort worthwhile. -/
noncomputable def reward : ℝ := M.effort.psi / M.effort.dp

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt

theorem reward_pos : 0 < M.reward := div_pos M.effort.psi_pos M.effort.dp_pos

theorem dp_mul_reward : M.effort.dp * M.reward = M.effort.psi :=
  mul_div_cancel₀ _ M.effort.dp_pos.ne'

theorem qL_spec : OutputMax M.surplusL M.qL := M.base.qL_spec

theorem qH_spec : OutputMax M.surplusH M.qH := M.base.qH_spec

theorem surplusL_eq (q : ℝ) : M.surplusL q = M.surplusH q + M.Δθ * q := by
  simp only [surplusL, surplusH, Δθ]; ring

theorem surplusL_concave : ConcaveFn M.surplusL fun q => M.S' q - M.θL := M.surplus.net M.θL

theorem surplusH_concave : ConcaveFn M.surplusH fun q => M.S' q - M.θH := M.surplus.net M.θH

theorem qH_le_qL : M.qH ≤ M.qL := M.base.claim_2_firstBest_order.1

/-- The surplus difference lies between `Δθ q̄*` and `Δθ q*`; and `W̄* ≥ 0`. -/
theorem surplus_gap : M.Δθ * M.qH ≤ M.surplusL M.qL - M.surplusH M.qH ∧
    M.surplusL M.qL - M.surplusH M.qH ≤ M.Δθ * M.qL ∧ 0 ≤ M.surplusH M.qH := by
  have h1 := M.qL_spec.2 _ M.qH_spec.1
  have h2 := M.qH_spec.2 _ M.qL_spec.1
  have h3 := M.qH_spec.2 0 le_rfl
  rw [M.surplusL_eq M.qH] at h1
  have h4 := M.surplusL_eq M.qL
  have h5 : M.surplusH 0 = 0 := by simp [surplusH, M.surplus.zero]
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Strategies of the agent -/

/-- The rent of an agent with the low (`true`) or high (`false`) cost who reports the low or the
high cost. -/
def rentOf (K : RentContract ℝ) : Bool → Bool → ℝ
  | true, true => K.Ue
  | true, false => K.Ui + M.Δθ * K.qi
  | false, true => K.Ue - M.Δθ * K.qe
  | false, false => K.Ui

/-- The expected utility of the plan "effort `e`, then report `r(θ)`", with utility `u` of the rent.
-/
def planValue (u : ℝ → ℝ) (K : RentContract ℝ) (e : Bool) (r : Bool → Bool) : ℝ :=
  M.effort.prob e * u (M.rentOf K true (r true)) +
    (1 - M.effort.prob e) * u (M.rentOf K false (r false)) - M.effort.disutility e

/-- **Joint deviations** (Laffont-Martimort, pp. 281-283). Exerting effort and reporting truthfully
is a best plan, among all combinations of an effort and a report for each cost, iff the adverse
selection constraints (7.66) and (7.67) and the effort constraint `u(U) - u(Ū) ≥ ψ/Δν` hold. Risk
neutrality (`u = id`) gives (7.68), a risk-averse agent (7.72). -/
theorem strategy_iff {u : ℝ → ℝ} (hu : StrictMono u) (K : RentContract ℝ) :
    (∀ e r, M.planValue u K e r ≤ M.planValue u K true id) ↔
      K.Ue ≥ K.Ui + M.Δθ * K.qi ∧ K.Ui ≥ K.Ue - M.Δθ * K.qe ∧ u K.Ue - u K.Ui ≥ M.reward := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hd := M.effort.dp_pos
  have hψ := M.dp_mul_reward
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := h true fun _ => false
      simp only [planValue, rentOf, id] at this
      have h1 : M.effort.prob true * u (K.Ui + M.Δθ * K.qi) ≤ M.effort.prob true * u K.Ue := by
        linarith
      exact hu.le_iff_le.1 (le_of_mul_le_mul_left h1 p1)
    · have := h true fun _ => true
      simp only [planValue, rentOf, id] at this
      have h1 : (1 - M.effort.prob true) * u (K.Ue - M.Δθ * K.qe) ≤
          (1 - M.effort.prob true) * u K.Ui := by linarith
      exact hu.le_iff_le.1 (le_of_mul_le_mul_left h1 p2)
    · have := h false id
      simp only [planValue, rentOf, id, Binary.prob, Binary.disutility, ↓reduceIte,
        Bool.false_eq_true] at this
      refine le_of_mul_le_mul_left ?_ hd
      rw [hψ, Binary.dp]; linarith
  · rintro ⟨h1, h2, h3⟩ e r
    have a1 : u (M.rentOf K true (r true)) ≤ u K.Ue := by
      cases r true
      · exact hu.monotone h1
      · exact le_rfl
    have a2 : u (M.rentOf K false (r false)) ≤ u K.Ui := by
      cases r false
      · exact le_rfl
      · exact hu.monotone h2
    have b := M.effort.prob_mem e
    have k1 := mul_le_mul_of_nonneg_left a1 b.1
    have k2 := mul_le_mul_of_nonneg_left a2 (sub_pos.2 b.2).le
    have k3 := mul_le_mul_of_nonneg_left h3 hd.le
    rw [hψ, Binary.dp] at k3
    cases e
    · simp only [planValue, rentOf, id, Binary.prob, Binary.disutility, ↓reduceIte,
        Bool.false_eq_true] at k1 k2 ⊢
      linarith
    · simp only [planValue, rentOf, id, Binary.prob, Binary.disutility, ↓reduceIte] at k1 k2 ⊢
      linarith

/-- **The revelation principle** (Laffont-Martimort, p. 281). Take any mechanism with messages `m`,
transfers `t(m)` and outputs `q(m)`, and a plan "effort, then message `a(θ)`" that is best for the
agent among all plans. The contract in rents with the same transfers and outputs satisfies the
three constraints of `strategy_iff`, and gives the agent the same expected utility. -/
theorem mixed_revelation {Msg : Type*} {u : ℝ → ℝ} (hu : StrictMono u) (t q : Msg → ℝ)
    (a : Bool → Msg)
    (hbest : ∀ e (b : Bool → Msg),
      M.effort.prob e * u (t (b true) - M.θL * q (b true)) +
          (1 - M.effort.prob e) * u (t (b false) - M.θH * q (b false)) - M.effort.disutility e ≤
        M.effort.prob true * u (t (a true) - M.θL * q (a true)) +
          (1 - M.effort.prob true) * u (t (a false) - M.θH * q (a false)) -
            M.effort.disutility true) :
    let K : RentContract ℝ := ⟨t (a true) - M.θL * q (a true), q (a true),
      t (a false) - M.θH * q (a false), q (a false)⟩
    K.Ue ≥ K.Ui + M.Δθ * K.qi ∧ K.Ui ≥ K.Ue - M.Δθ * K.qe ∧ u K.Ue - u K.Ui ≥ M.reward := by
  intro K
  refine (M.strategy_iff hu K).1 fun e r => ?_
  have h1 : M.rentOf K true (r true) = t (a (r true)) - M.θL * q (a (r true)) := by
    cases r true
    · simp only [rentOf, K, Δθ]; ring
    · rfl
  have h2 : M.rentOf K false (r false) = t (a (r false)) - M.θH * q (a (r false)) := by
    cases r false
    · rfl
    · simp only [rentOf, K, Δθ]; ring
  have := hbest e fun θ => a (r θ)
  rw [planValue, h1, h2]
  exact this

/-! ### The first best -/

/-- The principal's expected payoff from the contract `K` when the agent's effort is `e`. -/
def payoff (e : Bool) (K : RentContract ℝ) : ℝ :=
  M.effort.prob e * (M.surplusL K.qe - K.Ue) + (1 - M.effort.prob e) * (M.surplusH K.qi - K.Ui)

/-- The first-best value with effort, `ν₁ W* + (1 - ν₁) W̄* - ψ`, for a risk-neutral agent. -/
noncomputable def firstBestValue : ℝ :=
  M.effort.p1 * M.surplusL M.qL + (1 - M.effort.p1) * M.surplusH M.qH - M.effort.psi

/-- **(7.63)** (Laffont-Martimort, p. 282): the condition under which effort is socially optimal. -/
def EffortEfficient : Prop :=
  M.effort.psi < M.effort.dp * (M.surplusL M.qL - M.surplusH M.qH)

/-- **(7.63)**: it says that the first-best value with effort exceeds the one without, and that the
reward `ψ/Δν` is below `W* - W̄*`. Then `ψ/Δν < Δθ q*`, and `0 < q*`. -/
theorem equation_7_63 :
    (M.EffortEfficient ↔ M.effort.p0 * M.surplusL M.qL + (1 - M.effort.p0) * M.surplusH M.qH <
      M.firstBestValue) ∧
    (M.EffortEfficient ↔ M.reward < M.surplusL M.qL - M.surplusH M.qH) ∧
    (M.EffortEfficient → M.reward < M.Δθ * M.qL ∧ 0 < M.qL ∧ M.qH < M.qL) := by
  have h2 : M.EffortEfficient ↔ M.reward < M.surplusL M.qL - M.surplusH M.qH := by
    rw [EffortEfficient, reward, div_lt_iff₀ M.effort.dp_pos, mul_comm]
  refine ⟨?_, h2, fun h => ?_⟩
  · simp only [EffortEfficient, firstBestValue, Binary.dp]
    constructor <;> intro h <;> linarith
  · have h3 := (h2.1 h).trans_le M.surplus_gap.2.1
    have h4 : 0 < M.qL := pos_of_mul_pos_right (M.reward_pos.trans h3) M.Δθ_pos.le
    exact ⟨h3, h4, M.base.claim_2_firstBest_order.2 h4⟩

/-- **The first best is an upper bound.** When (7.63) holds, no contract that a risk-neutral agent
accepts, at whatever effort, gives the principal more than the first-best value. No incentive
constraint is imposed. -/
theorem firstBest_bound (h63 : M.EffortEfficient) {e : Bool} {K : RentContract ℝ}
    (hq : 0 ≤ K.qe ∧ 0 ≤ K.qi)
    (hpc : 0 ≤ M.effort.prob e * K.Ue + (1 - M.effort.prob e) * K.Ui - M.effort.disutility e) :
    M.payoff e K ≤ M.firstBestValue := by
  have b := M.effort.prob_mem e
  have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hq.1) b.1
  have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hq.2) (sub_pos.2 b.2).le
  have k3 := (M.equation_7_63.1.1 h63).le
  cases e
  · simp only [payoff, Binary.prob, Binary.disutility, ↓reduceIte, Bool.false_eq_true]
      at k1 k2 hpc ⊢
    linarith
  · simp only [payoff, firstBestValue, Binary.prob, Binary.disutility, ↓reduceIte] at k1 k2 hpc ⊢
    linarith

/-- The contract that makes the agent residual claimant for the fee `T`: `t* = S(q*) - T`,
`t̄* = S(q̄*) - T`. -/
noncomputable def residual (T : ℝ) : RentContract ℝ :=
  ⟨M.surplusL M.qL - T, M.qL, M.surplusH M.qH - T, M.qH⟩

/-- **Proposition 7.3** (Laffont-Martimort, pp. 282-283). Under (7.63), when the agent is risk
neutral, the residual-claimant contract with the fee `T = ν₁ W* + (1 - ν₁) W̄* - ψ` makes truthful
reports strictly better than lies and effort strictly better than no effort. It is a best plan among
all joint deviations, participation binds, and the principal gets the first-best value `T` in each
state of nature. -/
theorem proposition_7_3 (h63 : M.EffortEfficient) :
    let K := M.residual M.firstBestValue
    K.Ue > K.Ui + M.Δθ * K.qi ∧ K.Ui > K.Ue - M.Δθ * K.qe ∧ K.Ue - K.Ui > M.reward ∧
      (∀ e r, M.planValue id K e r ≤ M.planValue id K true id) ∧
      M.planValue id K true id = 0 ∧
      M.surplusL K.qe - K.Ue = M.firstBestValue ∧ M.surplusH K.qi - K.Ui = M.firstBestValue ∧
      M.payoff true K = M.firstBestValue := by
  intro K
  obtain ⟨-, h2, h3⟩ := M.equation_7_63
  obtain ⟨-, -, hlt⟩ := h3 h63
  have hr := h2.1 h63
  have s1 := M.surplusL_concave.max_strict M.qL_spec M.qH_spec.1 hlt.ne
  have s2 := M.surplusH_concave.max_strict M.qH_spec M.qL_spec.1 hlt.ne'
  have e1 := M.surplusL_eq M.qL
  rw [M.surplusL_eq M.qH] at s1
  have c1 : K.Ue > K.Ui + M.Δθ * K.qi := by
    change M.surplusH M.qH - _ + M.Δθ * M.qH < M.surplusL M.qL - _; linarith
  have c2 : K.Ui > K.Ue - M.Δθ * K.qe := by
    change M.surplusL M.qL - _ - M.Δθ * M.qL < M.surplusH M.qH - _; linarith
  have c3 : K.Ue - K.Ui > M.reward := by
    change M.reward < M.surplusL M.qL - _ - (M.surplusH M.qH - _); linarith
  refine ⟨c1, c2, c3, (M.strategy_iff strictMono_id K).2 ⟨c1.le, c2.le, c3.le⟩, ?_, ?_, ?_, ?_⟩
  · simp only [planValue, rentOf, id, K, residual, firstBestValue, Binary.prob, Binary.disutility,
      ↓reduceIte]
    ring
  · simp only [K, residual]; ring
  · simp only [K, residual]; ring
  · simp only [payoff, K, residual]; ring

/-- **A risk-averse principal** (Laffont-Martimort, p. 283). For a concave increasing utility `v` of
the principal, no contract that the risk-neutral agent accepts gives more than `v(T)` in
expectation, and the residual-claimant contract gives `v(T)`. -/
theorem claim_7_risk_averse_principal (h63 : M.EffortEfficient) {v : ℝ → ℝ}
    (hc : ConcaveOn ℝ Set.univ v) (hm : Monotone v) :
    (∀ e (K : RentContract ℝ), 0 ≤ K.qe ∧ 0 ≤ K.qi →
      0 ≤ M.effort.prob e * K.Ue + (1 - M.effort.prob e) * K.Ui - M.effort.disutility e →
      M.effort.prob e * v (M.surplusL K.qe - K.Ue) +
        (1 - M.effort.prob e) * v (M.surplusH K.qi - K.Ui) ≤ v M.firstBestValue) ∧
    M.effort.prob true * v (M.surplusL (M.residual M.firstBestValue).qe -
        (M.residual M.firstBestValue).Ue) +
      (1 - M.effort.prob true) * v (M.surplusH (M.residual M.firstBestValue).qi -
        (M.residual M.firstBestValue).Ui) = v M.firstBestValue := by
  refine ⟨fun e K hq hpc => ?_, ?_⟩
  · have b := M.effort.prob_mem e
    have h1 := hc.2 (Set.mem_univ (M.surplusL K.qe - K.Ue))
      (Set.mem_univ (M.surplusH K.qi - K.Ui)) b.1 (sub_pos.2 b.2).le (by ring)
    simp only [smul_eq_mul] at h1
    exact h1.trans (hm (M.firstBest_bound h63 hq hpc))
  · obtain ⟨-, -, -, -, -, h1, h2, -⟩ := M.proposition_7_3 h63
    rw [h1, h2]; ring

/-- **The agent's risk aversion** (Laffont-Martimort, p. 283). With a risk-averse agent, `u(0) = 0`,
every contract that he accepts and that makes him exert effort gives the principal strictly less
than `ν₁ W* + (1 - ν₁) W̄* - h(ψ)`, the first-best value with effort. -/
theorem claim_7_risk_averse_no_firstBest {U : Utility} (hU : U.RiskAverse) (hn : U.Normalized)
    {K : RentContract ℝ} (hq : 0 ≤ K.qe ∧ 0 ≤ K.qi)
    (ht : K.Ue ∈ U.transfers ∧ K.Ui ∈ U.transfers) (hic : U.u K.Ue - U.u K.Ui ≥ M.reward)
    (hpc : 0 ≤ M.effort.p1 * U.u K.Ue + (1 - M.effort.p1) * U.u K.Ui - M.effort.psi) :
    M.payoff true K <
      M.effort.p1 * M.surplusL M.qL + (1 - M.effort.p1) * M.surplusH M.qH -
        U.h M.effort.psi := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  let v : Pair := ⟨U.u K.Ue, U.u K.Ui⟩
  have hv : v.InSet U.levels := ⟨U.u_mem _ ht.1, U.u_mem _ ht.2⟩
  have hne : v.hi ≠ v.lo := by
    intro h
    have h' : U.u K.Ue = U.u K.Ui := h
    have := M.reward_pos
    linarith
  have j := hU.jensen_pair_lt p1 M.effort.p1_lt_one hv hne
  have hmem := (U.jensen_pair p1.le M.effort.p1_lt_one.le hv).1
  have hle : M.effort.psi ≤ v.mean M.effort.p1 := by
    simp only [Pair.mean, v]; linarith
  have hψ := U.mem_of_between hn.zero_level hmem M.effort.psi_pos.le hle
  have h1 := (U.h_le_iff hψ hmem).2 hle
  have e1 : (v.map U.h).mean M.effort.p1 = M.effort.p1 * K.Ue + (1 - M.effort.p1) * K.Ui := by
    simp only [Pair.mean, Pair.map, v, U.h_u _ ht.1, U.h_u _ ht.2]
  rw [e1] at j
  have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hq.1) p1.le
  have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hq.2) p2.le
  simp only [payoff, Binary.prob, ↓reduceIte]
  linarith

/-! ### The values in the example -/

/-- In the example `q* = 1`, `q̄* = 1/4`, `W* = 1`, `W̄* = 1/2`; the second-best output of pure
adverse selection is `1/9`; `ψ/Δν = 4ψ`; and (7.63) holds iff `ψ < 1/8`. -/
theorem sqrtMixed_values {ψ : ℝ} (h : 0 < ψ) : (sqrtMixed ψ h).qL = 1 ∧ (sqrtMixed ψ h).qH = 1 / 4 ∧
    (sqrtMixed ψ h).base.qSB = 1 / 9 ∧ (sqrtMixed ψ h).Δθ = 1 ∧
    (sqrtMixed ψ h).reward = 4 * ψ ∧ (sqrtMixed ψ h).surplusL 1 = 1 ∧
    (sqrtMixed ψ h).surplusH (1 / 4) = 1 / 2 ∧ ((sqrtMixed ψ h).EffortEfficient ↔ ψ < 1 / 8) := by
  have o : ∀ c : ℝ, 0 < c → output (fun q => 2 * √q) c = 1 / c ^ 2 := fun c hc =>
    sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have a1 : (sqrtMixed ψ h).qL = 1 := by
    change output (fun q => 2 * √q) 1 = 1
    rw [o 1 one_pos]; norm_num
  have a2 : (sqrtMixed ψ h).qH = 1 / 4 := by
    change output (fun q => 2 * √q) 2 = 1 / 4
    rw [o 2 two_pos]; norm_num
  have a3 : (sqrtMixed ψ h).base.qSB = 1 / 9 := by
    have : (sqrtMixed ψ h).base.cV = 3 := by
      simp only [BasicModel.cV, BasicModel.Δθ, base, sqrtMixed]; norm_num
    rw [BasicModel.qSB, this]
    change output (fun q => 2 * √q) 3 = 1 / 9
    rw [o 3 three_pos]; norm_num
  have a4 : (sqrtMixed ψ h).Δθ = 1 := by simp only [Δθ, sqrtMixed]; norm_num
  have a5 : (sqrtMixed ψ h).reward = 4 * ψ := by
    simp only [reward, Binary.dp, sqrtMixed]; ring
  have a6 : (sqrtMixed ψ h).surplusL 1 = 1 := by
    simp only [surplusL, sqrtMixed, Real.sqrt_one]; norm_num
  have a7 : (sqrtMixed ψ h).surplusH (1 / 4) = 1 / 2 := by
    have : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [surplusH, sqrtMixed, this]; norm_num
  refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
  rw [(equation_7_63 _).2.1, a1, a2, a5, a6, a7]
  constructor <;> intro h <;> linarith

end MixedModel

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Effort, screening and limited liability (Section 7.3.3)

Laffont and Martimort, pp. 283-285. A risk-neutral agent with no wealth chooses an unobservable
effort, learns his cost, and must have a nonnegative rent for each cost. This is the full-commitment
benchmark for models in which the principal cannot commit.

* `LimitedFeasible`: the constraints (7.64)-(7.69); `equation_7_69_slack`: (7.69) is implied, with
  slack at least `ν₀ ψ/Δν`;
* `limited_optimal_iff`: the unique optimum among all feasible contracts, for all parameters:
  `Ū = 0`, `U = max(Δθ q̄, ψ/Δν)`, `q = max(q*, ψ/(ΔνΔθ))`, and `q̄` is `ψ/(ΔνΔθ)` moved into the
  interval from the second-best output of pure adverse selection to the first-best one;
* `proposition_7_4`: the three regimes; `proposition_7_4_fourth_regime`: the regime that the list
  omits;
* `limited_firstBest`: when the first best is attained;
* `noEffort_optimal`, `claim_7_fourth_regime_no_effort`: the optimal contract without effort, and
  why the fourth regime never arises when the principal chooses the effort;
* `proposition_7_5`: a precise form of the comparison with pure adverse selection.

Corrections.
* Proposition 7.4: at the common endpoint `ψ/Δν = Δθ q̄*` of the second and third regimes the output
  is first best, not distorted. For `ψ/Δν > Δθ q*`, (7.67) binds and the output of the low-cost
  agent is distorted upward. (7.63) excludes this.
* p. 283: limited liability does not make the first best impossible when `ν₀ = 0` and the third
  regime applies.
* Proposition 7.5: in the first regime nothing changes, and without (7.63) a distortion can appear
  that pure adverse selection does not have.
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

namespace MixedModel

variable (M : MixedModel)

/-- **(7.64)-(7.69)** (Laffont-Martimort, p. 283). -/
structure LimitedFeasible (K : RentContract ℝ) : Prop where
  qe_nonneg : 0 ≤ K.qe
  qi_nonneg : 0 ≤ K.qi
  equation_7_64 : 0 ≤ K.Ue
  equation_7_65 : 0 ≤ K.Ui
  equation_7_66 : K.Ue ≥ K.Ui + M.Δθ * K.qi
  equation_7_67 : K.Ui ≥ K.Ue - M.Δθ * K.qe
  equation_7_68 : K.Ue - K.Ui ≥ M.reward
  equation_7_69 : 0 ≤ M.effort.p1 * K.Ue + (1 - M.effort.p1) * K.Ui - M.effort.psi

/-- An optimal contract that induces effort: best among all feasible contracts. -/
def LimitedOptimal (K : RentContract ℝ) : Prop := IsBest M.LimitedFeasible (M.payoff true) K

/-- **The ex ante participation constraint is redundant.** Limited liability and the effort
constraint leave the agent at least the expected rent `ν₀ ψ/Δν`. -/
theorem equation_7_69_slack {K : RentContract ℝ} (h1 : 0 ≤ K.Ui) (h2 : K.Ue - K.Ui ≥ M.reward) :
    M.effort.p0 * M.reward ≤ M.effort.p1 * K.Ue + (1 - M.effort.p1) * K.Ui - M.effort.psi := by
  have h3 := M.dp_mul_reward
  have h4 := mul_le_mul_of_nonneg_left h2 M.effort.p1_pos.le
  rw [Binary.dp] at h3
  nlinarith

/-- The output at which the adverse selection rent is just the reward needed for effort. -/
noncomputable def effortOutput : ℝ := M.reward / M.Δθ

theorem effortOutput_pos : 0 < M.effortOutput := div_pos M.reward_pos M.Δθ_pos

theorem effortOutput_mul : M.Δθ * M.effortOutput = M.reward := mul_div_cancel₀ _ M.Δθ_pos.ne'

theorem effortOutput_le_iff (q : ℝ) : M.effortOutput ≤ q ↔ M.reward ≤ M.Δθ * q := by
  rw [effortOutput, div_le_iff₀ M.Δθ_pos, mul_comm]

theorem effortOutput_lt_iff (q : ℝ) : M.effortOutput < q ↔ M.reward < M.Δθ * q := by
  rw [effortOutput, div_lt_iff₀ M.Δθ_pos, mul_comm]

/-- The second-best output `q̄^SB(ν₁)` of pure adverse selection, (7.70). -/
noncomputable def qSB : ℝ := M.base.qSB

/-- The surplus at the high cost net of the rent it costs. -/
def virtualH (q : ℝ) : ℝ := (1 - M.effort.p1) * M.surplusH q - M.effort.p1 * (M.Δθ * q)

theorem virtualH_eq (q : ℝ) :
    M.virtualH q = (1 - M.effort.p1) * (M.S q - M.base.cV * q) := by
  have h : (1 - M.effort.p1) * M.base.cV = (1 - M.effort.p1) * M.θH + M.effort.p1 * M.Δθ := by
    have := (sub_pos.2 M.effort.p1_lt_one).ne'
    simp only [BasicModel.cV, BasicModel.Δθ, base, Δθ]
    field_simp
  simp only [virtualH, surplusH]
  linear_combination q * h

theorem qSB_spec : OutputMax (fun q => M.S q - M.base.cV * q) M.qSB := M.base.qSB_spec

theorem qSB_nonneg : 0 ≤ M.qSB := M.qSB_spec.1

/-- `q̄^SB(ν₁) ≤ q̄*`, strictly if `q̄* > 0`. -/
theorem qSB_le_qH : M.qSB ≤ M.qH ∧ (0 < M.qH → M.qSB < M.qH) :=
  ⟨M.surplus.output_anti M.base.θH_lt_cV.le M.qH_spec M.qSB_spec,
    fun h => M.surplus.output_strictAnti M.base.θH_lt_cV M.qH_spec M.qSB_spec h⟩

/-- **(7.70)** (Laffont-Martimort, p. 284). -/
theorem equation_7_70 (h : 0 < M.qSB) :
    M.S' M.qSB = M.θH + M.effort.p1 / (1 - M.effort.p1) * M.Δθ :=
  (M.surplus.output_iff_foc h).1 M.qSB_spec

/-- The optimal output at the high cost: `ψ/(ΔνΔθ)` moved into the interval `[q̄^SB(ν₁), q̄*]`. -/
noncomputable def qiOpt : ℝ := max M.qSB (min M.effortOutput M.qH)

/-- The optimal output at the low cost. -/
noncomputable def qeOpt : ℝ := max M.qL M.effortOutput

/-- The optimal contract with effort. -/
noncomputable def limitedContract : RentContract ℝ :=
  ⟨max (M.Δθ * M.qiOpt) M.reward, M.qeOpt, 0, M.qiOpt⟩

theorem qiOpt_mem : M.qSB ≤ M.qiOpt ∧ M.qiOpt ≤ M.qH :=
  ⟨le_max_left _ _, max_le M.qSB_le_qH.1 (min_le_right _ _)⟩

theorem virtualH_lt {q x y : ℝ} (hq : M.qSB ≤ x) (h : x < y) (hx : x = q) :
    M.virtualH y < M.virtualH q := by
  subst hx
  rw [virtualH_eq, virtualH_eq]
  exact mul_lt_mul_of_pos_left ((M.surplus.net M.base.cV).lt_of_max_lt M.qSB_spec hq h)
    (sub_pos.2 M.effort.p1_lt_one)

/-- The reduced objective in the output of the high-cost agent has the unique maximiser `qiOpt`. -/
theorem qiOpt_best {q : ℝ} (hq : 0 ≤ q) :
    let J : ℝ → ℝ := fun q =>
      (1 - M.effort.p1) * M.surplusH q - M.effort.p1 * max (M.Δθ * q) M.reward
    J q ≤ J M.qiOpt ∧ (J M.qiOpt ≤ J q → q = M.qiOpt) := by
  intro J
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have j1 : ∀ x, J x ≤ M.virtualH x := fun x =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) p1.le) _
  have j2 : ∀ x, J x ≤ (1 - M.effort.p1) * M.surplusH x - M.effort.p1 * M.reward := fun x =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) p1.le) _
  have j3 : ∀ x, M.effortOutput ≤ x → J x = M.virtualH x := fun x h => by
    simp only [J, virtualH, max_eq_left ((M.effortOutput_le_iff x).1 h)]
  have j4 : ∀ x, x ≤ M.effortOutput →
      J x = (1 - M.effort.p1) * M.surplusH x - M.effort.p1 * M.reward := fun x h => by
    have : M.Δθ * x ≤ M.reward := by
      rw [← M.effortOutput_mul]; exact mul_le_mul_of_nonneg_left h M.Δθ_pos.le
    simp only [J, max_eq_right this]
  suffices h : q ≠ M.qiOpt → J q < J M.qiOpt by
    by_cases he : q = M.qiOpt
    · rw [he]; exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨(h he).le, fun h' => absurd (h he) (not_lt.2 h')⟩
  intro hne
  have hH := M.qSB_le_qH.1
  have up : ∀ x y, 0 ≤ x → x < y → y ≤ M.qH →
      (1 - M.effort.p1) * M.surplusH x < (1 - M.effort.p1) * M.surplusH y := fun x y h0 h h' =>
    mul_lt_mul_of_pos_left (M.surplusH_concave.lt_of_lt_max M.qH_spec h0 h h') p2
  rcases le_or_gt M.effortOutput M.qSB with h1 | h1
  · have e : M.qiOpt = M.qSB := max_eq_left ((min_le_left _ _).trans h1)
    rw [e] at hne ⊢
    rw [j3 _ h1]
    refine (j1 q).trans_lt ?_
    rw [virtualH_eq, virtualH_eq]
    exact mul_lt_mul_of_pos_left
      ((M.surplus.net M.base.cV).max_strict M.qSB_spec hq hne) p2
  · rcases le_or_gt M.effortOutput M.qH with h2 | h2
    · have e : M.qiOpt = M.effortOutput := by
        rw [qiOpt, min_eq_left h2, max_eq_right h1.le]
      rw [e] at hne ⊢
      rcases lt_or_gt_of_ne hne with h3 | h3
      · rw [j4 _ le_rfl]
        exact (j2 q).trans_lt (sub_lt_sub_right (up _ _ hq h3 h2) _)
      · rw [j3 _ le_rfl]
        exact (j1 q).trans_lt (M.virtualH_lt h1.le h3 rfl)
    · have e : M.qiOpt = M.qH := by rw [qiOpt, min_eq_right h2.le, max_eq_right hH]
      rw [e] at hne ⊢
      rw [j4 _ h2.le]
      exact (j2 q).trans_lt (sub_lt_sub_right (mul_lt_mul_of_pos_left
        (M.surplusH_concave.max_strict M.qH_spec hq hne) p2) _)

/-- Outputs of the low-cost agent that are at least `ψ/(ΔνΔθ)`: `qeOpt` is the unique best one. -/
theorem qeOpt_best {q : ℝ} (h : M.effortOutput ≤ q) :
    M.surplusL q ≤ M.surplusL M.qeOpt ∧ (M.surplusL M.qeOpt ≤ M.surplusL q → q = M.qeOpt) := by
  have hq : 0 ≤ q := M.effortOutput_pos.le.trans h
  suffices hs : q ≠ M.qeOpt → M.surplusL q < M.surplusL M.qeOpt by
    by_cases he : q = M.qeOpt
    · rw [he]; exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨(hs he).le, fun h' => absurd (hs he) (not_lt.2 h')⟩
  intro hne
  rcases le_total M.effortOutput M.qL with h1 | h1
  · have e : M.qeOpt = M.qL := max_eq_left h1
    rw [e] at hne ⊢
    exact M.surplusL_concave.max_strict M.qL_spec hq hne
  · have e : M.qeOpt = M.effortOutput := max_eq_right h1
    rw [e] at hne ⊢
    exact M.surplusL_concave.lt_of_max_lt M.qL_spec h1 (lt_of_le_of_ne h (Ne.symm hne))

theorem limitedContract_feasible : M.LimitedFeasible M.limitedContract := by
  have h0 : 0 ≤ M.qiOpt := M.qSB_nonneg.trans M.qiOpt_mem.1
  have hx := M.reward_pos
  have h1 : M.reward ≤ M.Δθ * M.qeOpt := (M.effortOutput_le_iff _).1 (le_max_right _ _)
  have h2 : M.Δθ * M.qiOpt ≤ M.Δθ * M.qeOpt :=
    mul_le_mul_of_nonneg_left ((M.qiOpt_mem.2.trans M.qH_le_qL).trans (le_max_left _ _))
      M.Δθ_pos.le
  have h3 : M.reward ≤ M.limitedContract.Ue := le_max_right _ _
  have h4 : M.limitedContract.Ue - M.limitedContract.Ui ≥ M.reward := by
    change M.reward ≤ M.limitedContract.Ue - 0; linarith
  refine ⟨M.qL_spec.1.trans (le_max_left _ _), h0, hx.le.trans h3, le_rfl, ?_, ?_, h4, ?_⟩
  · change 0 + M.Δθ * M.qiOpt ≤ _
    rw [zero_add]; exact le_max_left _ _
  · change max (M.Δθ * M.qiOpt) M.reward - M.Δθ * M.qeOpt ≤ 0
    exact sub_nonpos.2 (max_le h2 h1)
  · exact (mul_nonneg M.effort.p0_nonneg hx.le).trans (M.equation_7_69_slack le_rfl h4)

/-- **The optimal contract with effort, limited liability and private information**
(Laffont-Martimort, pp. 283-284), for all parameter values: among all contracts that satisfy
(7.64)-(7.69) the only optimal one is `limitedContract`. -/
theorem limited_optimal_iff (K : RentContract ℝ) :
    M.LimitedOptimal K ↔ K = M.limitedContract := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hf := M.limitedContract_feasible
  have key : ∀ x, M.LimitedFeasible x → M.payoff true x ≤ M.payoff true M.limitedContract ∧
      (M.payoff true M.limitedContract ≤ M.payoff true x → x = M.limitedContract) := by
    rintro ⟨Ue, qe, Ui, qi⟩ h
    have h2 := h.qi_nonneg
    have h4 := h.equation_7_65
    have h5 := h.equation_7_66
    have h6 := h.equation_7_67
    have h7 := h.equation_7_68
    simp only at h2 h4 h5 h6 h7
    have hU : max (M.Δθ * qi) M.reward ≤ Ue := max_le (by linarith) (by linarith)
    have hqe : M.effortOutput ≤ qe := (M.effortOutput_le_iff _).2 (by linarith)
    obtain ⟨a1, a2⟩ := M.qiOpt_best h2
    obtain ⟨b1, b2⟩ := M.qeOpt_best hqe
    have k1 := mul_le_mul_of_nonneg_left b1 p1.le
    have k2 := mul_le_mul_of_nonneg_left hU p1.le
    have k3 := mul_nonneg p2.le h4
    simp only at a1 a2
    simp only [payoff, limitedContract, Binary.prob, ↓reduceIte]
    refine ⟨by linarith, fun hw => ?_⟩
    have c1 := a2 (by linarith)
    have c2 := b2 (le_of_mul_le_mul_left (by linarith) p1)
    have c3 : Ui = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith) p2) h4
    have c4 : Ue = max (M.Δθ * qi) M.reward :=
      le_antisymm (le_of_mul_le_mul_left (by linarith) p1) hU
    rw [c4, c1, c2, c3]
  constructor
  · exact fun h => (key K h.1).2 (h.2 _ hf)
  · rintro rfl
    exact ⟨hf, fun x hx => (key x hx).1⟩

/-- Existence and uniqueness of the optimal contract. -/
theorem limited_existsUnique : ∃! K, M.LimitedOptimal K :=
  ⟨_, (M.limited_optimal_iff _).2 rfl, fun _ h => (M.limited_optimal_iff _).1 h⟩

/-- **Proposition 7.4** (Laffont-Martimort, p. 284), at the optimal contract `K`. In all regimes
(7.65) binds.

1. `ψ/Δν ≤ Δθ q̄^SB(ν₁)`: (7.66) binds, `q = q*`, `q̄ = q̄^SB(ν₁)`.
2. `Δθ q̄^SB(ν₁) ≤ ψ/Δν ≤ Δθ q̄*`: (7.66) and (7.68) bind, `q = q*`, `q̄ = ψ/(ΔθΔν)`; this is below
   `q̄*` iff `ψ/Δν < Δθ q̄*`.
3. `Δθ q̄* ≤ ψ/Δν ≤ Δθ q*`: (7.68) binds and both outputs are first best. -/
theorem proposition_7_4 {K : RentContract ℝ} (h : M.LimitedOptimal K) : K.Ui = 0 ∧
    (M.reward ≤ M.Δθ * M.qSB →
      K.Ue = K.Ui + M.Δθ * K.qi ∧ K.qe = M.qL ∧ K.qi = M.qSB) ∧
    (M.Δθ * M.qSB ≤ M.reward → M.reward ≤ M.Δθ * M.qH →
      K.Ue = K.Ui + M.Δθ * K.qi ∧ K.Ue - K.Ui = M.reward ∧ K.qe = M.qL ∧
        K.qi = M.effort.psi / (M.Δθ * M.effort.dp) ∧
        (K.qi < M.qH ↔ M.reward < M.Δθ * M.qH)) ∧
    (M.Δθ * M.qH ≤ M.reward → M.reward ≤ M.Δθ * M.qL →
      K.Ue - K.Ui = M.reward ∧ K.qe = M.qL ∧ K.qi = M.qH) := by
  rw [(M.limited_optimal_iff K).1 h]
  have hH := M.qSB_le_qH.1
  have hL := M.qH_le_qL
  have hD := M.Δθ_pos
  have hge : ∀ q, M.Δθ * q ≤ M.reward → q ≤ M.effortOutput := fun q h => by
    rw [← M.effortOutput_mul] at h; exact le_of_mul_le_mul_left h hD
  have hz : M.effortOutput = M.effort.psi / (M.Δθ * M.effort.dp) := by
    rw [effortOutput, reward, div_div, mul_comm]
  refine ⟨rfl, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have z1 := (M.effortOutput_le_iff _).2 h1
    have e1 : M.qiOpt = M.qSB := max_eq_left ((min_le_left _ _).trans z1)
    have e2 : M.qeOpt = M.qL := max_eq_left ((z1.trans hH).trans hL)
    simp only [limitedContract, e1, e2, max_eq_left h1, zero_add, and_self]
  · have z1 := hge _ h1
    have z2 := (M.effortOutput_le_iff _).2 h2
    have e1 : M.qiOpt = M.effortOutput := by rw [qiOpt, min_eq_left z2, max_eq_right z1]
    have e2 : M.qeOpt = M.qL := max_eq_left (z2.trans hL)
    simp only [limitedContract, e1, e2, M.effortOutput_mul, max_self, zero_add, sub_zero, ← hz,
      true_and]
    exact M.effortOutput_lt_iff _
  · have z1 := hge _ h1
    have z2 := (M.effortOutput_le_iff _).2 h2
    have e1 : M.qiOpt = M.qH := by rw [qiOpt, min_eq_right z1, max_eq_right hH]
    have e2 : M.qeOpt = M.qL := max_eq_left z2
    simp only [limitedContract, e1, e2, max_eq_right h1, sub_zero, and_self]

/-- **The regime missing in Proposition 7.4** (Laffont-Martimort, p. 284). If `ψ/Δν > Δθ q*`,
(7.65), (7.67) and (7.68) bind; the high-cost agent produces the first-best output and the low-cost
agent more than the first-best output. Under (7.63) this cannot happen. -/
theorem proposition_7_4_fourth_regime :
    (M.EffortEfficient → M.reward < M.Δθ * M.qL) ∧
      ∀ K, M.LimitedOptimal K → M.Δθ * M.qL < M.reward →
        K.Ui = 0 ∧ K.Ui = K.Ue - M.Δθ * K.qe ∧ K.Ue - K.Ui = M.reward ∧
          K.qe = M.effort.psi / (M.Δθ * M.effort.dp) ∧ M.qL < K.qe ∧ K.qi = M.qH := by
  refine ⟨fun h => (M.equation_7_63.2.2 h).1, fun K h h1 => ?_⟩
  rw [(M.limited_optimal_iff K).1 h]
  have hD := M.Δθ_pos
  have z1 : M.qL < M.effortOutput := by
    rw [← M.effortOutput_mul] at h1; exact lt_of_mul_lt_mul_left h1 hD.le
  have hz : M.effortOutput = M.effort.psi / (M.Δθ * M.effort.dp) := by
    rw [effortOutput, reward, div_div, mul_comm]
  have e1 : M.qiOpt = M.qH := by
    rw [qiOpt, min_eq_right (M.qH_le_qL.trans z1.le), max_eq_right M.qSB_le_qH.1]
  have e2 : M.qeOpt = M.effortOutput := max_eq_right z1.le
  have h2 : M.Δθ * M.qH ≤ M.reward :=
    (mul_le_mul_of_nonneg_left M.qH_le_qL hD.le).trans h1.le
  simp only [limitedContract, e1, e2, max_eq_right h2, M.effortOutput_mul]
  exact ⟨trivial, (sub_self _).symm, sub_zero _, hz, z1, trivial⟩

/-- **Proposition 7.4 as printed fails at `ψ/Δν = Δθ q̄*`** (Laffont-Martimort, p. 284): the second
regime includes this value and claims `q̄ < q̄*`, but there the output is first best. The example
satisfies (7.63). -/
theorem proposition_7_4_printed_false : ∃ M : MixedModel, M.EffortEfficient ∧ 0 < M.qH ∧
    M.Δθ * M.qSB ≤ M.reward ∧ M.reward ≤ M.Δθ * M.qH ∧
      ∀ K, M.LimitedOptimal K → ¬ K.qi < M.qH := by
  have h : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨-, a2, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values h
  refine ⟨sqrtMixed _ h, a8.2 (by norm_num), by rw [a2]; norm_num, ?_, ?_, fun K hK => ?_⟩
  · rw [qSB, a3, a4, a5]; norm_num
  · rw [a2, a4, a5]; norm_num
  · have := ((sqrtMixed _ h).proposition_7_4 hK).2.2.1 (by rw [qSB, a3, a4, a5]; norm_num)
      (by rw [a2, a4, a5]; norm_num)
    rw [this.2.2.2.2, a2, a4, a5]; norm_num

/-- **The three regimes occur under (7.63)**, and the fourth occurs without it: in the example they
are `ψ ≤ 1/36`, `1/36 ≤ ψ ≤ 1/16`, `1/16 ≤ ψ < 1/8`, and `ψ > 1/4`. -/
theorem proposition_7_4_regimes_occur : (∃ M : MixedModel, M.EffortEfficient ∧
      M.reward < M.Δθ * M.qSB) ∧
    (∃ M : MixedModel, M.EffortEfficient ∧ M.Δθ * M.qSB < M.reward ∧ M.reward < M.Δθ * M.qH) ∧
    (∃ M : MixedModel, M.EffortEfficient ∧ M.Δθ * M.qH < M.reward) ∧
    ∃ M : MixedModel, M.Δθ * M.qL < M.reward := by
  refine ⟨⟨sqrtMixed (1 / 40) (by norm_num), ?_⟩, ⟨sqrtMixed (1 / 20) (by norm_num), ?_⟩,
    ⟨sqrtMixed (1 / 10) (by norm_num), ?_⟩, ⟨sqrtMixed 1 (by norm_num), ?_⟩⟩
  · obtain ⟨-, -, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 40) (by norm_num)
    refine ⟨a8.2 (by norm_num), ?_⟩
    rw [qSB, a3, a4, a5]; norm_num
  · obtain ⟨-, a2, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 20) (by norm_num)
    refine ⟨a8.2 (by norm_num), ?_, ?_⟩
    · rw [qSB, a3, a4, a5]; norm_num
    · rw [a2, a4, a5]; norm_num
  · obtain ⟨-, a2, -, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 10) (by norm_num)
    refine ⟨a8.2 (by norm_num), ?_⟩
    rw [a2, a4, a5]; norm_num
  · obtain ⟨a1, -, -, a4, a5, -⟩ := sqrtMixed_values (ψ := 1) (by norm_num)
    rw [a1, a4, a5]; norm_num

/-! ### Comparison with the first best -/

/-- **Limited liability and the first best** (Laffont-Martimort, p. 283). Every feasible contract
gives the principal at most the first-best value minus `ν₀ ψ/Δν`. Under (7.63) the optimum reaches
the first best iff `ν₀ = 0` and `ψ/Δν ≥ Δθ q̄*`. -/
theorem limited_firstBest :
    (∀ K, M.LimitedFeasible K →
      M.payoff true K ≤ M.firstBestValue - M.effort.p0 * M.reward) ∧
    (M.EffortEfficient → (M.payoff true M.limitedContract = M.firstBestValue ↔
      M.effort.p0 = 0 ∧ M.Δθ * M.qH ≤ M.reward)) := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hx := M.dp_mul_reward
  rw [Binary.dp] at hx
  have key : ∀ K, M.LimitedFeasible K →
      M.payoff true K ≤ M.firstBestValue - M.effort.p0 * M.reward ∧
      (M.payoff true K = M.firstBestValue - M.effort.p0 * M.reward →
        K.qi = M.qH ∧ K.Ui = 0 ∧ K.Ue = M.reward) := by
    intro K h
    have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h.qe_nonneg) p1.le
    have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ h.qi_nonneg) p2.le
    have h5 := h.equation_7_65
    have h7 := h.equation_7_68
    have k3 := mul_le_mul_of_nonneg_left (show M.reward ≤ K.Ue by linarith) p1.le
    have k4 := mul_nonneg p2.le h5
    simp only [payoff, firstBestValue, Binary.prob, ↓reduceIte]
    refine ⟨by linarith, fun hw => ?_⟩
    have c1 : K.Ui = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith) p2) h5
    refine ⟨?_, c1, le_antisymm (le_of_mul_le_mul_left (by linarith) p1) (by linarith)⟩
    by_contra hne
    have := mul_lt_mul_of_pos_left
      (M.surplusH_concave.max_strict M.qH_spec h.qi_nonneg hne) p2
    linarith
  refine ⟨fun K h => (key K h).1, fun h63 => ⟨fun h => ?_, ?_⟩⟩
  · have hf := M.limitedContract_feasible
    have k := key _ hf
    have h0 := mul_nonneg M.effort.p0_nonneg M.reward_pos.le
    have h1 : M.effort.p0 * M.reward = 0 := le_antisymm (by linarith [k.1]) h0
    obtain ⟨c1, c2, c3⟩ := k.2 (by rw [h, h1, sub_zero])
    refine ⟨(mul_eq_zero.1 h1).resolve_right M.reward_pos.ne', ?_⟩
    have := hf.equation_7_66
    rw [c1, c2, c3, zero_add] at this
    exact this
  · rintro ⟨h0, h1⟩
    obtain ⟨e0, -, -, e⟩ := M.proposition_7_4 ((M.limited_optimal_iff _).2 rfl)
    obtain ⟨e1, e2, e3⟩ := e h1 (M.equation_7_63.2.2 h63).1.le
    rw [e0, sub_zero] at e1
    rw [h0, sub_zero] at hx
    simp only [payoff, e0, e1, e2, e3, firstBestValue, Binary.prob, ↓reduceIte]
    linarith

/-- **p. 283, "no longer optimal", is false in general**: with `ν₀ = 0` limited liability can cost
the principal nothing although the agent has no wealth. -/
theorem claim_7_limited_liability_printed_false : ∃ M : MixedModel, M.EffortEfficient ∧
    M.payoff true M.limitedContract = M.firstBestValue := by
  have h : (0 : ℝ) < 1 / 5 := by norm_num
  obtain ⟨a1, a2, -, a4, -, a6, a7, -⟩ := sqrtMixed_values h
  have b5 : (sqrtMixedZero _ h).reward = 2 / 5 := by
    simp only [reward, Binary.dp, sqrtMixedZero]; norm_num
  have b1 : (sqrtMixedZero _ h).qL = 1 := a1
  have b2 : (sqrtMixedZero _ h).qH = 1 / 4 := a2
  have b4 : (sqrtMixedZero _ h).Δθ = 1 := a4
  have b6 : (sqrtMixedZero _ h).surplusL 1 = 1 := a6
  have b7 : (sqrtMixedZero _ h).surplusH (1 / 4) = 1 / 2 := a7
  have h63 : (sqrtMixedZero _ h).EffortEfficient := by
    rw [(equation_7_63 _).2.1, b1, b2, b5, b6, b7]; norm_num
  exact ⟨_, h63, ((limited_firstBest _).2 h63).2 ⟨rfl, by rw [b2, b4, b5]; norm_num⟩⟩

/-! ### The optimal contract without effort -/

/-- The constraints when the principal does not induce effort: limited liability, truthful reports,
and the agent prefers no effort. -/
def NoEffortFeasible (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (0 ≤ K.Ue ∧ 0 ≤ K.Ui) ∧
    (K.Ue ≥ K.Ui + M.Δθ * K.qi ∧ K.Ui ≥ K.Ue - M.Δθ * K.qe) ∧ K.Ue - K.Ui ≤ M.reward

/-- The virtual cost of the high-cost agent at the probability `ν₀`. -/
noncomputable def costZero : ℝ := M.θH + M.effort.p0 / (1 - M.effort.p0) * M.Δθ

/-- The output of the high-cost agent without effort. -/
noncomputable def qiZero : ℝ := min (output M.S M.costZero) M.effortOutput

/-- The optimal contract without effort. -/
noncomputable def noEffortContract : RentContract ℝ := ⟨M.Δθ * M.qiZero, M.qL, 0, M.qiZero⟩

/-- **The optimum without effort.** The high-cost agent produces the second-best output at the
probability `ν₀`, unless the rent `Δθ q̄` would then induce effort: it is at most `ψ/(ΔνΔθ)`. -/
theorem noEffort_optimal : IsBest M.NoEffortFeasible (M.payoff false) M.noEffortContract := by
  have p2 := sub_pos.2 M.effort.p0_lt_one
  have p0 := M.effort.p0_nonneg
  have hc : M.θH ≤ M.costZero :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg p0 p2.le) M.Δθ_pos.le)
  have hs : OutputMax (fun q => M.S q - M.costZero * q) (output M.S M.costZero) :=
    M.surplus.output_spec (M.base.attain_of_le (M.θ_lt.le.trans hc))
  have hle : M.qiZero ≤ M.qL :=
    ((min_le_left _ _).trans (M.surplus.output_anti hc M.qH_spec hs)).trans M.qH_le_qL
  have h0 : 0 ≤ M.qiZero := le_min hs.1 M.effortOutput_pos.le
  have hD := M.Δθ_pos
  have hv : ∀ q, (1 - M.effort.p0) * M.surplusH q - M.effort.p0 * (M.Δθ * q) =
      (1 - M.effort.p0) * (M.S q - M.costZero * q) := fun q => by
    have : (1 - M.effort.p0) * M.costZero = (1 - M.effort.p0) * M.θH + M.effort.p0 * M.Δθ := by
      simp only [costZero]; field_simp
    simp only [surplusH]
    linear_combination q * this
  refine ⟨⟨⟨M.qL_spec.1, h0⟩, ⟨mul_nonneg hD.le h0, le_rfl⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [noEffortContract]
  · have := mul_le_mul_of_nonneg_left hle hD.le
    simp only [noEffortContract]; linarith
  · simp only [noEffortContract, sub_zero]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans M.effortOutput_mul.le
  · rintro ⟨Ue, qe, Ui, qi⟩ ⟨⟨h1, h2⟩, ⟨-, h4⟩, ⟨h5, -⟩, h7⟩
    simp only at h1 h2 h4 h5 h7
    have hz : qi ≤ M.effortOutput := by
      have : M.Δθ * qi ≤ M.Δθ * M.effortOutput := by rw [M.effortOutput_mul]; linarith
      exact le_of_mul_le_mul_left this hD
    have hJ : M.S qi - M.costZero * qi ≤ M.S M.qiZero - M.costZero * M.qiZero := by
      rcases le_total (output M.S M.costZero) M.effortOutput with h | h
      · rw [qiZero, min_eq_left h]; exact hs.2 _ h2
      · rw [qiZero, min_eq_right h]
        rcases hz.eq_or_lt with h' | h'
        · rw [h']
        · exact ((M.surplus.net M.costZero).lt_of_lt_max hs h2 h' h).le
    have k1 := mul_le_mul_of_nonneg_left hJ p2.le
    rw [← hv, ← hv] at k1
    have k2 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h1) p0
    have k3 := mul_le_mul_of_nonneg_left h5 p0
    simp only [payoff, noEffortContract, Binary.prob, Bool.false_eq_true, ↓reduceIte]
    linarith

/-- **Whether effort is worth inducing.** Among all contracts, with or without effort,
`limitedContract` is best iff its payoff is at least that of `noEffortContract`. (7.63) alone does
not decide this. -/
theorem limited_effort_choice :
    ((∀ K, M.LimitedFeasible K → M.payoff true K ≤ M.payoff true M.limitedContract) ∧
      ∀ K, M.NoEffortFeasible K → M.payoff false K ≤ M.payoff true M.limitedContract) ↔
    M.payoff false M.noEffortContract ≤ M.payoff true M.limitedContract :=
  ⟨fun h => h.2 _ M.noEffort_optimal.1, fun h =>
    ⟨((M.limited_optimal_iff _).2 rfl).2, fun K hK => (M.noEffort_optimal.2 K hK).trans h⟩⟩

/-- **The fourth regime never arises when the principal chooses the effort.** If `ψ/Δν > Δθ q*`, the
best contract without effort is strictly better than the best contract with effort. -/
theorem claim_7_fourth_regime_no_effort (h : M.Δθ * M.qL < M.reward) :
    M.payoff true M.limitedContract < M.payoff false M.noEffortContract := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hD := M.Δθ_pos
  have hx := M.reward_pos
  obtain ⟨g1, g2, g3⟩ := M.surplus_gap
  have hq := M.qH_spec.1
  have hle : M.Δθ * M.qH ≤ M.Δθ * M.qL := mul_le_mul_of_nonneg_left M.qH_le_qL hD.le
  have hf : M.NoEffortFeasible ⟨M.Δθ * M.qH, M.qL, 0, M.qH⟩ := by
    refine ⟨⟨M.qL_spec.1, hq⟩, ⟨mul_nonneg hD.le hq, le_rfl⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp only <;>
      linarith
  refine lt_of_lt_of_le ?_ (M.noEffort_optimal.2 _ hf)
  have k0 := mul_nonneg M.effort.p0_nonneg
    (show 0 ≤ M.surplusL M.qL - M.Δθ * M.qH - M.surplusH M.qH by linarith)
  have h1 : M.payoff true M.limitedContract < M.surplusH M.qH := by
    have hc := M.limitedContract_feasible
    have a1 := M.qL_spec.2 _ hc.qe_nonneg
    have a2 := M.qH_spec.2 _ hc.qi_nonneg
    have a3 := hc.equation_7_65
    have a4 := hc.equation_7_68
    have k1 := mul_lt_mul_of_pos_left
      (show M.surplusL M.limitedContract.qe - M.limitedContract.Ue < M.surplusH M.qH by linarith) p1
    have k2 := mul_le_mul_of_nonneg_left
      (show M.surplusH M.limitedContract.qi - M.limitedContract.Ui ≤ M.surplusH M.qH by linarith)
      p2.le
    simp only [payoff, Binary.prob, ↓reduceIte]
    linarith
  refine h1.trans_le ?_
  simp only [payoff, Binary.prob, Bool.false_eq_true, ↓reduceIte]
  linarith

/-! ### Comparison with pure adverse selection -/

/-- **Proposition 7.5, precise form** (Laffont-Martimort, p. 285). Let (7.63) hold. Compared with
the optimal contract of pure adverse selection at the same probability `ν₁`, which has the outputs
`q*`, `q̄^SB(ν₁)` and the rents `Δθ q̄^SB(ν₁)`, `0`:

* the output at the low cost is the same (first best), the output at the high cost lies between
  `q̄^SB(ν₁)` and `q̄*`, and the surplus is at least as high;
* the rents are at least as high;
* if `ψ/Δν ≤ Δθ q̄^SB(ν₁)` the two contracts are the same;
* if `ψ/Δν > Δθ q̄^SB(ν₁)` the rent is strictly higher, and the output is strictly higher when
  `q̄* > 0`. -/
theorem proposition_7_5 (h63 : M.EffortEfficient) {K : RentContract ℝ} (h : M.LimitedOptimal K) :
    (K.qe = M.qL ∧ M.qSB ≤ K.qi ∧ K.qi ≤ M.qH ∧ M.surplusH M.qSB ≤ M.surplusH K.qi) ∧
      (K.Ui = 0 ∧ M.Δθ * M.qSB ≤ K.Ue) ∧
      (M.reward ≤ M.Δθ * M.qSB → K = ⟨M.Δθ * M.qSB, M.qL, 0, M.qSB⟩) ∧
      (M.Δθ * M.qSB < M.reward → M.Δθ * M.qSB < K.Ue ∧ (0 < M.qH → M.qSB < K.qi)) := by
  have hr := (M.equation_7_63.2.2 h63).1
  obtain ⟨e0, r1, -, -⟩ := M.proposition_7_4 h
  have hf := h.1
  rw [(M.limited_optimal_iff K).1 h] at *
  obtain ⟨m1, m2⟩ := M.qiOpt_mem
  have e2 : M.limitedContract.qe = M.qL := max_eq_left ((M.effortOutput_le_iff _).2 hr.le)
  have hU : M.Δθ * M.qiOpt ≤ M.limitedContract.Ue := le_max_left _ _
  refine ⟨⟨e2, m1, m2, ?_⟩, ⟨e0, (mul_le_mul_of_nonneg_left m1 M.Δθ_pos.le).trans hU⟩,
    fun h1 => ?_, fun h1 => ⟨h1.trans_le (le_max_right _ _), fun h2 => ?_⟩⟩
  · rcases m1.eq_or_lt with h' | h'
    · exact (congrArg M.surplusH h').le
    · exact (M.surplusH_concave.lt_of_lt_max M.qH_spec M.qSB_nonneg h' m2).le
  · obtain ⟨a1, -, a3⟩ := r1 h1
    have a3' : M.qiOpt = M.qSB := a3
    have a2' : M.qeOpt = M.qL := e2
    simp only [limitedContract, a3', a2', max_eq_left h1]
  · have z1 : M.qSB < M.effortOutput := by
      rw [← M.effortOutput_mul] at h1; exact lt_of_mul_lt_mul_left h1 M.Δθ_pos.le
    exact (lt_min z1 (M.qSB_le_qH.2 h2)).trans_le (le_max_right _ _)

/-- The contract used as the benchmark in `proposition_7_5` is the optimum of pure adverse selection
with limited liability: it is best among all contracts that satisfy (7.64)-(7.67). -/
theorem proposition_7_5_benchmark :
    M.base.prog.IsOptimal (exPost 0 0) ⟨M.Δθ * M.qSB, M.qL, 0, M.qSB⟩ := by
  have := M.base.sbMenu_optimal
  rw [M.base.optimal_iff_rent] at this
  have e : M.base.sbMenu.toRent (fun q => M.base.θL * q) (fun q => M.base.θH * q) =
      ⟨M.Δθ * M.qSB, M.qL, 0, M.qSB⟩ := by
    simp only [BasicModel.sbMenu, Menu.toRent, RentContract.mk.injEq]
    exact ⟨by change _ = M.base.Δθ * M.base.qSB; ring, rfl, by ring, rfl⟩
  rwa [e] at this

/-- **Proposition 7.5 as an unconditional statement is false** (Laffont-Martimort, p. 285). First,
without (7.63) the need to induce effort distorts the output of the low-cost agent, which pure
adverse selection leaves at the first best. Second, under (7.63) the mixed model can coincide with
pure adverse selection, with neither less distortion nor higher rents. -/
theorem proposition_7_5_printed_false :
    (∃ M : MixedModel, ∀ K, M.LimitedOptimal K → M.qL < K.qe) ∧
      ∃ M : MixedModel, M.EffortEfficient ∧ 0 < M.qSB ∧
        ∀ K, M.LimitedOptimal K → K.qi = M.qSB ∧ K.Ue = M.Δθ * M.qSB := by
  constructor
  · obtain ⟨a1, -, -, a4, a5, -⟩ := sqrtMixed_values (ψ := 1) (by norm_num)
    exact ⟨_, fun K hK => ((sqrtMixed 1 _).proposition_7_4_fourth_regime.2 K hK
      (by rw [a1, a4, a5]; norm_num)).2.2.2.2.1⟩
  · obtain ⟨-, -, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 40) (by norm_num)
    have h63 := a8.2 (by norm_num)
    refine ⟨_, h63, by rw [qSB, a3]; norm_num, fun K hK => ?_⟩
    rw [((sqrtMixed (1 / 40) _).proposition_7_5 h63 hK).2.2.1
      (by rw [qSB, a3, a4, a5]; norm_num)]
    exact ⟨rfl, rfl⟩

end MixedModel

end Incentives.MixedModels

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Moral hazard followed by non-verifiability (Section 7.4)

Laffont and Martimort, pp. 285-288. A risk-averse agent chooses an unobservable effort; then both
parties observe the cost `θ`, which no court can verify.

* `pureMoralHazard_optimal_iff`: the optimal contract when `θ` is verifiable, (7.72)-(7.75), for all
  feasible contracts;
* `claim_7_no_contract`: without a contract the agent exerts no effort (hold-up);
* `RevelationGame`: the game of Figure 7.8; `equation_7_76_7_81`: under (7.76)-(7.81) truth is a
  strictly dominant report for the agent, and truth by both is the unique Nash equilibrium for each
  `θ`, also in mixed strategies;
* `claim_7_sets_nonempty`: the sets `E` and `F` of Figure 7.7 are not empty;
* `claim_7_nonverifiability`: non-verifiability costs nothing beyond moral hazard.

Corrections.
* (7.75): `Ū^MH < 0` needs `ν₀ > 0`; for `ν₀ = 0` this rent is zero.
* p. 288: the pair `(t̂₂, q̂₂)` has to satisfy (7.77), (7.78) and (7.80), not (7.81).
* p. 287: signing no contract is dominated iff `Δν(W* - W̄*)` exceeds the cost of the moral hazard
  contract; (7.63) is not enough (`claim_7_no_contract_printed_false`).
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

namespace MixedModel

variable (M : MixedModel)

/-! ### Pure moral hazard -/

/-- **(7.72), (7.73)** (Laffont-Martimort, p. 286): the contracts in rents that make the agent exert
effort and that he accepts, when `θ` is verifiable. -/
def EffortFeasible (U : Utility) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (K.Ue ∈ U.transfers ∧ K.Ui ∈ U.transfers) ∧
    U.u K.Ue - U.u K.Ui ≥ M.reward ∧
    0 ≤ M.effort.p1 * U.u K.Ue + (1 - M.effort.p1) * U.u K.Ui - M.effort.psi

/-- The moral hazard contract: first-best outputs and the rents (7.74), (7.75). -/
noncomputable def hazardContract (U : Utility) : RentContract ℝ :=
  ⟨U.h (M.effort.psi + (1 - M.effort.p1) * M.reward), M.qL,
    U.h (M.effort.psi - M.effort.p1 * M.reward), M.qH⟩

/-- The two utility levels of the moral hazard contract are attainable. -/
def LevelsAttained (U : Utility) : Prop :=
  M.effort.psi + (1 - M.effort.p1) * M.reward ∈ U.levels ∧
    M.effort.psi - M.effort.p1 * M.reward ∈ U.levels

theorem effortFeasible_iff (U : Utility) (K : RentContract ℝ) : M.EffortFeasible U K ↔
    (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ M.effort.IncentiveFeasible U 0 ⟨K.Ue, K.Ui⟩ := by
  have h := M.effort.level_ic_iff (v := (⟨K.Ue, K.Ui⟩ : Pair).map U.u)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ Iff.rfl
  exact h.symm

theorem hazardContract_eq (U : Utility) :
    (⟨(M.hazardContract U).Ue, (M.hazardContract U).Ui⟩ : Pair) =
      M.effort.bindingContract U 0 := by
  simp only [hazardContract, Binary.bindingContract, Binary.binding, Pair.map, reward, zero_add]

/-- **The optimal contract of pure moral hazard** (Laffont-Martimort, p. 286). For a risk-averse
agent with `u(0) = 0`, among all contracts that satisfy (7.72) and (7.73), the only optimal one has
the first-best outputs and the rents (7.74), (7.75). -/
theorem pureMoralHazard_optimal_iff {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U)
    (K : RentContract ℝ) :
    IsBest (M.EffortFeasible U) (M.payoff true) K ↔ K = M.hazardContract U := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hb : (M.effort.binding 0).InSet U.levels := by
    simp only [Binary.binding, zero_add]; exact hl
  obtain ⟨c1, c2, -⟩ := Binary.proposition_4_4 hU hb
  have hf : M.EffortFeasible U (M.hazardContract U) := by
    rw [effortFeasible_iff, hazardContract_eq]
    exact ⟨⟨M.qL_spec.1, M.qH_spec.1⟩, c1.1⟩
  have key : ∀ x, M.EffortFeasible U x → M.payoff true x ≤ M.payoff true (M.hazardContract U) ∧
      (M.payoff true (M.hazardContract U) ≤ M.payoff true x → x = M.hazardContract U) := by
    intro x hx
    obtain ⟨hq, hi⟩ := (M.effortFeasible_iff U x).1 hx
    have h1 := c1.2 _ hi
    rw [← hazardContract_eq] at h1
    simp only [Pair.mean] at h1
    have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ hq.1) p1.le
    have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ hq.2) p2.le
    have e1 : (M.hazardContract U).qe = M.qL := rfl
    have e2 : (M.hazardContract U).qi = M.qH := rfl
    simp only [payoff, Binary.prob, ↓reduceIte, e1, e2]
    refine ⟨by linarith, fun hw => ?_⟩
    have d1 : x.qe = M.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (M.surplusL_concave.max_strict M.qL_spec hq.1 hne) p1
      linarith
    have d2 : x.qi = M.qH := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (M.surplusH_concave.max_strict M.qH_spec hq.2 hne) p2
      linarith
    have d3 := c2 ⟨x.Ue, x.Ui⟩ ⟨hi, fun c' hc' => by
      refine le_trans ?_ (c1.2 _ hc')
      rw [← hazardContract_eq]
      simp only [Pair.mean]
      linarith⟩
    rw [← hazardContract_eq] at d3
    obtain ⟨Ue, qe, Ui, qi⟩ := x
    simp only [Pair.mk.injEq] at d1 d2 d3
    rw [d1, d2, d3.1, d3.2]
    rfl
  constructor
  · exact fun h => (key K h.1).2 (h.2 _ hf)
  · rintro rfl
    exact ⟨hf, fun x hx => (key x hx).1⟩

/-- **(7.74), (7.75)** (Laffont-Martimort, p. 286), at every optimal contract: (7.72) and (7.73)
bind; `U^MH = h(ψ + (1 - ν₁)ψ/Δν) > 0`; `Ū^MH = h(ψ - ν₁ψ/Δν)` is negative iff `ν₀ > 0` and zero iff
`ν₀ = 0`; the outputs are first best. -/
theorem equation_7_74_7_75 {U : Utility} (hU : U.RiskAverse) (hn : U.Normalized)
    (hl : M.LevelsAttained U) {K : RentContract ℝ}
    (h : IsBest (M.EffortFeasible U) (M.payoff true) K) :
    (U.u K.Ue - U.u K.Ui = M.reward ∧
        M.effort.p1 * U.u K.Ue + (1 - M.effort.p1) * U.u K.Ui - M.effort.psi = 0) ∧
      (K.Ue = U.h (M.effort.psi + (1 - M.effort.p1) * M.reward) ∧ 0 < K.Ue) ∧
      (K.Ui = U.h (M.effort.psi - M.effort.p1 * M.reward) ∧ (K.Ui < 0 ↔ 0 < M.effort.p0) ∧
        (K.Ui = 0 ↔ M.effort.p0 = 0)) ∧ K.qe = M.qL ∧ K.qi = M.qH := by
  rw [(M.pureMoralHazard_optimal_iff hU hl K).1 h]
  have hx := M.dp_mul_reward
  have hr := M.reward_pos
  rw [Binary.dp] at hx
  have e : M.effort.psi - M.effort.p1 * M.reward = -(M.effort.p0 * M.reward) := by linarith
  have h1 := U.h_lt_iff hn.zero_level hl.1
  have h2 := U.h_lt_iff hl.2 hn.zero_level
  have h3 := U.h_lt_iff hn.zero_level hl.2
  rw [hn.h_zero] at h1 h2 h3
  have a : 0 < M.effort.psi + (1 - M.effort.p1) * M.reward :=
    add_pos M.effort.psi_pos (mul_pos (sub_pos.2 M.effort.p1_lt_one) hr)
  have i1 : (M.hazardContract U).Ui < 0 ↔ 0 < M.effort.p0 := by
    change U.h _ < 0 ↔ _
    rw [h2, e, neg_lt_zero, mul_pos_iff_of_pos_right hr]
  refine ⟨?_, ⟨rfl, h1.2 a⟩, ⟨rfl, i1, ?_⟩, rfl, rfl⟩
  · simp only [hazardContract, U.u_h _ hl.1, U.u_h _ hl.2]
    exact ⟨by ring, by ring⟩
  · constructor
    · intro h0
      by_contra hne
      have := i1.2 (lt_of_le_of_ne M.effort.p0_nonneg (Ne.symm hne))
      linarith
    · intro h0
      change U.h _ = 0
      rw [e, h0, zero_mul, neg_zero, hn.h_zero]

/-- **(7.75) as printed is false for `ν₀ = 0`** (Laffont-Martimort, p. 286): the low rent is then
zero. The utility is logarithmic. -/
theorem equation_7_75_printed_false : ∃ M : MixedModel, ∃ U : Utility, U.RiskAverse ∧
    U.Normalized ∧ M.LevelsAttained U ∧ (M.hazardContract U).Ui = 0 := by
  let M := sqrtMixedZero 1 one_pos
  have hl : M.LevelsAttained logUtility := ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨M, logUtility, logUtility_riskAverse, logUtility_normalized, hl, ?_⟩
  exact (M.equation_7_74_7_75 logUtility_riskAverse logUtility_normalized hl
    ((M.pureMoralHazard_optimal_iff logUtility_riskAverse hl _).2 rfl)).2.2.1.2.2.2 rfl

/-- **Effort observable or not** (Laffont-Martimort, p. 285). If effort were observable, the
principal would get `ν₁ W* + (1 - ν₁) W̄* - h(ψ)`. With unobservable effort his payoff is
`ν₁ W* + (1 - ν₁) W̄*` minus the second-best cost of Chapter 4, which is strictly less. -/
theorem claim_7_hazard_payoff {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U) :
    M.payoff true (M.hazardContract U) = M.effort.p1 * M.surplusL M.qL +
        (1 - M.effort.p1) * M.surplusH M.qH - M.effort.secondBestCost U 0 ∧
      U.h M.effort.psi < M.effort.secondBestCost U 0 := by
  have hb : (M.effort.binding 0).InSet U.levels := by
    simp only [Binary.binding, zero_add]; exact hl
  have h1 := (Binary.equation_4_34 hU hb).1
  rw [zero_add] at h1
  refine ⟨?_, h1⟩
  rw [Binary.secondBestCost_eq, ← hazardContract_eq]
  simp only [payoff, Pair.mean, Binary.prob, ↓reduceIte, hazardContract]
  ring

/-- **The moral hazard contract and adverse selection** (Laffont-Martimort, p. 287). If the agent
alone knew `θ`, the contract with the rents `U`, `Ū` and the first-best outputs would be truthful
iff `Δθ q̄* ≤ U - Ū ≤ Δθ q*`. -/
theorem claim_7_hazard_truthful (U Ub : ℝ) :
    (U ≥ Ub + M.Δθ * M.qH ∧ Ub ≥ U - M.Δθ * M.qL) ↔
      M.Δθ * M.qH ≤ U - Ub ∧ U - Ub ≤ M.Δθ * M.qL := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### No contract: the hold-up problem -/

/-- **Ex post bargaining** (Laffont-Martimort, p. 287). When the principal makes a
take-it-or-leave-it offer `(t, q)` to an agent whose cost `θ` he observes, and the agent accepts
every offer with a nonnegative rent, the only best offer is the first-best output with a zero rent.
-/
theorem claim_7_ex_post_offer {t q : ℝ} (hq : 0 ≤ q) :
    (0 ≤ t - M.θL * q → M.S q - t ≤ M.surplusL M.qL ∧
      (M.S q - t = M.surplusL M.qL ↔ q = M.qL ∧ t = M.θL * M.qL)) ∧
    (0 ≤ t - M.θH * q → M.S q - t ≤ M.surplusH M.qH ∧
      (M.S q - t = M.surplusH M.qH ↔ q = M.qH ∧ t = M.θH * M.qH)) := by
  constructor
  · intro h
    have h1 := M.qL_spec.2 _ hq
    simp only [surplusL] at h1
    refine ⟨by simp only [surplusL]; linarith, fun he => ?_, ?_⟩
    · have e : q = M.qL := by
        by_contra hne
        have := M.surplusL_concave.max_strict M.qL_spec hq hne
        simp only [surplusL] at this he; linarith
      rw [e] at h he
      simp only [surplusL] at he
      exact ⟨e, by linarith⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro h
    have h1 := M.qH_spec.2 _ hq
    simp only [surplusH] at h1
    refine ⟨by simp only [surplusH]; linarith, fun he => ?_, ?_⟩
    · have e : q = M.qH := by
        by_contra hne
        have := M.surplusH_concave.max_strict M.qH_spec hq hne
        simp only [surplusH] at this he; linarith
      rw [e] at h he
      simp only [surplusH] at he
      exact ⟨e, by linarith⟩
    · rintro ⟨rfl, rfl⟩; rfl

/-- The principal's payoff when no contract is signed: first-best trade at the probability `ν₀`. -/
noncomputable def noContractPayoff : ℝ :=
  M.effort.p0 * M.surplusL M.qL + (1 - M.effort.p0) * M.surplusH M.qH

/-- **The hold-up problem** (Laffont-Martimort, p. 287). Without a contract the agent anticipates a
zero rent for each cost, and strictly prefers no effort. The principal's payoff is then
`ν₀ W* + (1 - ν₀) W̄*`. The moral hazard contract is strictly better iff `Δν(W* - W̄*)` exceeds
its cost `ν₁ U^MH + (1 - ν₁) Ū^MH`. -/
theorem claim_7_no_contract {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U) :
    (M.planValue U.u ⟨0, M.qL, 0, M.qH⟩ true id < M.planValue U.u ⟨0, M.qL, 0, M.qH⟩ false id) ∧
      M.payoff false ⟨0, M.qL, 0, M.qH⟩ = M.noContractPayoff ∧
      (M.noContractPayoff < M.payoff true (M.hazardContract U) ↔
        M.effort.secondBestCost U 0 < M.effort.dp * (M.surplusL M.qL - M.surplusH M.qH)) := by
  have hψ := M.effort.psi_pos
  refine ⟨?_, ?_, ?_⟩
  · simp only [planValue, rentOf, id, Binary.disutility, Bool.false_eq_true, ↓reduceIte]
    linarith
  · simp only [payoff, noContractPayoff, Binary.prob, Bool.false_eq_true, ↓reduceIte, sub_zero]
  · rw [(M.claim_7_hazard_payoff hU hl).1, noContractPayoff, Binary.dp]
    constructor <;> intro h <;> linarith

/-- **p. 287 needs more than (7.63)**: in this example effort is socially optimal, but signing no
contract is strictly better for the principal than the moral hazard contract, although `u` satisfies
all assumptions. The utility is logarithmic, `ψ = 6/50`. -/
theorem claim_7_no_contract_printed_false : ∃ M : MixedModel, ∃ U : Utility, U.RiskAverse ∧
    U.Normalized ∧ M.LevelsAttained U ∧ M.EffortEfficient ∧
      M.payoff true (M.hazardContract U) < M.noContractPayoff := by
  have h : (0 : ℝ) < 6 / 50 := by norm_num
  obtain ⟨a1, a2, -, -, a5, a6, a7, a8⟩ := sqrtMixed_values h
  let M := sqrtMixed (6 / 50) h
  have hl : M.LevelsAttained logUtility := ⟨Set.mem_univ _, Set.mem_univ _⟩
  refine ⟨M, logUtility, logUtility_riskAverse, logUtility_normalized, hl, a8.2 (by norm_num), ?_⟩
  have e1 : M.qL = 1 := a1
  have e2 : M.qH = 1 / 4 := a2
  have e5 : M.reward = 4 * (6 / 50) := a5
  have e6 : M.surplusL 1 = 1 := a6
  have e7 : M.surplusH (1 / 4) = 1 / 2 := a7
  have q0 : M.effort.p0 = 1 / 4 := rfl
  have q1 : M.effort.p1 = 1 / 2 := rfl
  have q2 : M.effort.psi = 6 / 50 := rfl
  have b1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 25 by norm_num)
  have b2 := Real.add_one_le_exp (-(3 / 25) : ℝ)
  simp only [payoff, noContractPayoff, hazardContract, Binary.prob, ↓reduceIte, e1, e2, e5, e6, e7,
    q0, q1, q2, logUtility]
  rw [show (6 / 50 + (1 - 1 / 2) * (4 * (6 / 50)) : ℝ) = 9 / 25 by norm_num,
    show (6 / 50 - 1 / 2 * (4 * (6 / 50)) : ℝ) = -(3 / 25) by norm_num]
  linarith

end MixedModel

/-! ### The game of Figure 7.8 -/

/-- **The game of Figure 7.8** (Laffont-Martimort, p. 288): the pairs (transfer, output) after the
reports "both `θ`", "both `θ̄`", "agent `θ̄`, principal `θ`" (`t1`, `q1`) and "agent `θ`, principal
`θ̄`" (`t2`, `q2`). -/
structure RevelationGame where
  /-- The transfer when both report the low cost. -/
  tL : ℝ
  /-- The output when both report the low cost. -/
  qL : ℝ
  /-- The transfer when both report the high cost. -/
  tH : ℝ
  /-- The output when both report the high cost. -/
  qH : ℝ
  /-- The transfer `t̂₁`. -/
  t1 : ℝ
  /-- The output `q̂₁`. -/
  q1 : ℝ
  /-- The transfer `t̂₂`. -/
  t2 : ℝ
  /-- The output `q̂₂`. -/
  q2 : ℝ

namespace RevelationGame

variable (G : RevelationGame)

/-- The outcome after the agent's report `a` and the principal's report `p` (`true` for the low
cost). -/
def outcome : Bool → Bool → ℝ × ℝ
  | true, true => (G.tL, G.qL)
  | false, false => (G.tH, G.qH)
  | false, true => (G.t1, G.q1)
  | true, false => (G.t2, G.q2)

/-- The agent's rent at the cost `θ`. -/
def rent (θ : ℝ) (a p : Bool) : ℝ := (G.outcome a p).1 - θ * (G.outcome a p).2

/-- The principal's payoff. -/
def profit (S : ℝ → ℝ) (a p : Bool) : ℝ := S (G.outcome a p).2 - (G.outcome a p).1

/-- A Nash equilibrium of the game at the cost `θ`. -/
def IsNash (S : ℝ → ℝ) (θ : ℝ) (a p : Bool) : Prop :=
  (∀ a', G.rent θ a' p ≤ G.rent θ a p) ∧ ∀ p', G.profit S a p' ≤ G.profit S a p

/-- Expected value of a function of the reports when they are `true` with probabilities `x` and `y`.
-/
def mix (f : Bool → Bool → ℝ) (x y : ℝ) : ℝ :=
  x * (y * f true true + (1 - y) * f true false) +
    (1 - x) * (y * f false true + (1 - y) * f false false)

/-- A Nash equilibrium in mixed strategies, for a utility `u` of the agent and `v` of the principal.
-/
def IsMixedNash (S u v : ℝ → ℝ) (θ x y : ℝ) : Prop :=
  (x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1) ∧
    (∀ x' ∈ Set.Icc (0 : ℝ) 1, mix (fun a p => u (G.rent θ a p)) x' y ≤
      mix (fun a p => u (G.rent θ a p)) x y) ∧
    ∀ y' ∈ Set.Icc (0 : ℝ) 1, mix (fun a p => v (G.profit S a p)) x y' ≤
      mix (fun a p => v (G.profit S a p)) x y

/-- **(7.76)-(7.81)** (Laffont-Martimort, p. 288). -/
structure Truthful (S : ℝ → ℝ) (θL θH : ℝ) : Prop where
  equation_7_76 : G.tL - θL * G.qL > G.t1 - θL * G.q1
  equation_7_77 : S G.qL - G.tL > S G.q2 - G.t2
  equation_7_78 : G.tH - θH * G.qH > G.t2 - θH * G.q2
  equation_7_79 : S G.qH - G.tH > S G.q1 - G.t1
  equation_7_80 : G.tH - θL * G.qH < G.t2 - θL * G.q2
  equation_7_81 : G.tL - θH * G.qL < G.t1 - θH * G.q1

/-- **The game implements truth** (Laffont-Martimort, p. 288). Under (7.76)-(7.81), for each cost
the truthful report is strictly dominant for the agent, and truthful reports by both are the only
Nash equilibrium. They are also the only equilibrium in mixed strategies, for all strictly
increasing utilities of the two parties. -/
theorem equation_7_76_7_81 {S : ℝ → ℝ} {θL θH : ℝ} (h : G.Truthful S θL θH) :
    ((∀ p, G.rent θL false p < G.rent θL true p) ∧ ∀ p, G.rent θH true p < G.rent θH false p) ∧
      ((∀ a p, G.IsNash S θL a p ↔ a = true ∧ p = true) ∧
        ∀ a p, G.IsNash S θH a p ↔ a = false ∧ p = false) ∧
      ∀ u v : ℝ → ℝ, StrictMono u → StrictMono v →
        (∀ x y, G.IsMixedNash S u v θL x y ↔ x = 1 ∧ y = 1) ∧
        ∀ x y, G.IsMixedNash S u v θH x y ↔ x = 0 ∧ y = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have dL : ∀ p, G.rent θL false p < G.rent θL true p := Bool.forall_bool.2 ⟨h5, h1⟩
  have dH : ∀ p, G.rent θH true p < G.rent θH false p := Bool.forall_bool.2 ⟨h3, h6⟩
  have pL : G.profit S true false < G.profit S true true := h2
  have pH : G.profit S false true < G.profit S false false := h4
  refine ⟨⟨dL, dH⟩, ⟨fun a p => ⟨fun hn => ?_, ?_⟩, fun a p => ⟨fun hn => ?_, ?_⟩⟩,
    fun u v hu hv => ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_⟩⟩⟩
  · cases a
    · exact absurd (hn.1 true) (not_le.2 (dL p))
    · cases p
      · exact absurd (hn.2 true) (not_le.2 pL)
      · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Bool.forall_bool.2 ⟨(dL true).le, le_rfl⟩, Bool.forall_bool.2 ⟨pL.le, le_rfl⟩⟩
  · cases a
    · cases p
      · exact ⟨rfl, rfl⟩
      · exact absurd (hn.2 false) (not_le.2 pH)
    · exact absurd (hn.1 false) (not_le.2 (dH p))
  · rintro ⟨rfl, rfl⟩
    exact ⟨Bool.forall_bool.2 ⟨le_rfl, (dH false).le⟩, Bool.forall_bool.2 ⟨le_rfl, pH.le⟩⟩
  · rintro ⟨⟨⟨x0, x1⟩, y0, y1⟩, ha, hp⟩
    have a1 := hu (dL true)
    have a2 := hu (dL false)
    have k := ha 1 ⟨zero_le_one, le_rfl⟩
    simp only [mix] at k
    have ex : x = 1 := by
      by_contra hne
      have hx : 0 < 1 - x := sub_pos.2 (lt_of_le_of_ne x1 hne)
      have g : 0 < y * (u (G.rent θL true true) - u (G.rent θL false true)) +
          (1 - y) * (u (G.rent θL true false) - u (G.rent θL false false)) := by
        rcases y0.eq_or_lt with rfl | hy
        · linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hy (sub_pos.2 a1))
            (mul_nonneg (sub_nonneg.2 y1) (sub_pos.2 a2).le)
      nlinarith [mul_pos hx g]
    refine ⟨ex, ?_⟩
    have k' := hp 1 ⟨zero_le_one, le_rfl⟩
    simp only [mix, ex] at k'
    by_contra hne
    have := mul_pos (sub_pos.2 (lt_of_le_of_ne y1 hne)) (sub_pos.2 (hv pL))
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩, fun x' hx => ?_, fun y' hy => ?_⟩
    · have := mul_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 (hu (dL true))).le
      simp only [mix]; linarith
    · have := mul_nonneg (sub_nonneg.2 hy.2) (sub_pos.2 (hv pL)).le
      simp only [mix]; linarith
  · rintro ⟨⟨⟨x0, x1⟩, y0, y1⟩, ha, hp⟩
    have a1 := hu (dH true)
    have a2 := hu (dH false)
    have k := ha 0 ⟨le_rfl, zero_le_one⟩
    simp only [mix] at k
    have ex : x = 0 := by
      by_contra hne
      have hx : 0 < x := lt_of_le_of_ne x0 (Ne.symm hne)
      have g : 0 < y * (u (G.rent θH false true) - u (G.rent θH true true)) +
          (1 - y) * (u (G.rent θH false false) - u (G.rent θH true false)) := by
        rcases y0.eq_or_lt with rfl | hy
        · linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hy (sub_pos.2 a1))
            (mul_nonneg (sub_nonneg.2 y1) (sub_pos.2 a2).le)
      nlinarith [mul_pos hx g]
    refine ⟨ex, ?_⟩
    have k' := hp 0 ⟨le_rfl, zero_le_one⟩
    simp only [mix, ex] at k'
    by_contra hne
    have := mul_pos (lt_of_le_of_ne y0 (Ne.symm hne)) (sub_pos.2 (hv pH))
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, fun x' hx => ?_, fun y' hy => ?_⟩
    · have := mul_nonneg hx.1 (sub_pos.2 (hu (dH false))).le
      simp only [mix]; linarith
    · have := mul_nonneg hy.1 (sub_pos.2 (hv pH)).le
      simp only [mix]; linarith

end RevelationGame

namespace MixedModel

variable (M : MixedModel)

/-- **The sets `E` and `F` are not empty** (Laffont-Martimort, p. 288), "we let the reader check".
For every contract with the first-best outputs and rents `U > Ū`, if `q* > 0`, there are punishments
`(t̂₁, q̂₁)` with (7.76), (7.79), (7.81) and `(t̂₂, q̂₂)` with (7.77), (7.78), (7.80), with
nonnegative outputs. -/
theorem claim_7_sets_nonempty {U Ub : ℝ} (hU : Ub < U) (hq : 0 < M.qL) :
    ∃ t1 q1 t2 q2 : ℝ, 0 ≤ q1 ∧ 0 ≤ q2 ∧
      (⟨U + M.θL * M.qL, M.qL, Ub + M.θH * M.qH, M.qH, t1, q1, t2, q2⟩ :
        RevelationGame).Truthful M.S M.θL M.θH := by
  have hD := M.Δθ_pos
  have hW := M.surplus_gap.2.2
  set ε := min (M.Δθ * M.qL) (U - Ub) / 2 with hε
  have m0 : 0 < min (M.Δθ * M.qL) (U - Ub) := lt_min (mul_pos hD hq) (sub_pos.2 hU)
  have m1 : ε < M.Δθ * M.qL := by linarith [min_le_left (M.Δθ * M.qL) (U - Ub)]
  have m2 : ε < U - Ub := by linarith [min_le_right (M.Δθ * M.qL) (U - Ub)]
  have m3 : 0 < ε := by linarith
  obtain ⟨b, hb, hb'⟩ := M.attain
  set c := M.S b - M.S' b * b with hc
  have hk : 0 < M.θH - M.S' b := by linarith [M.θ_lt]
  -- `S(q) - θ̄ q` is below any level for large `q`
  set q2 := max (M.qH + (ε + 1) / M.Δθ)
    ((c - Ub + ε + |M.surplusL M.qL - U| + 1) / (M.θH - M.S' b)) with hq2
  have q2a : M.qH + (ε + 1) / M.Δθ ≤ q2 := le_max_left _ _
  have q2b : c - Ub + ε + |M.surplusL M.qL - U| + 1 ≤ q2 * (M.θH - M.S' b) :=
    (div_le_iff₀ hk).1 (le_max_right _ _)
  have q20 : 0 ≤ q2 := (add_nonneg M.qH_spec.1 (div_pos (by linarith) hD).le).trans q2a
  have q2c : M.Δθ * M.qH + (ε + 1) ≤ M.Δθ * q2 := by
    have := mul_le_mul_of_nonneg_left q2a hD.le
    rwa [mul_add, mul_div_cancel₀ _ hD.ne'] at this
  have q2d : M.S q2 ≤ c + M.S' b * q2 := by
    have := M.surplus.concaveFn.le_tangent hb q20
    rw [hc]; linarith
  have q2e := neg_abs_le (M.surplusL M.qL - U)
  refine ⟨U - ε, 0, M.θH * q2 + Ub - ε, q2, le_rfl, q20, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; linarith
  · simp only [surplusL] at q2b q2e ⊢; linarith
  · simp only; linarith
  · simp only [M.surplus.zero]
    simp only [surplusH] at hW; linarith
  · simp only [Δθ] at q2c ⊢; linarith
  · simp only [Δθ] at m1 ⊢; linarith

/-- **An upper bound for every mechanism** (Laffont-Martimort, p. 285). Whatever game is played
after the cost is known, let it lead to the transfer `t(θ)` and the output `q(θ)`. If the agent
anticipates this and finds effort at least as good as no effort, and accepts, the principal's payoff
is at most that of the moral hazard contract. -/
theorem claim_7_mechanism_bound {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U)
    {t q : Bool → ℝ} (hq : ∀ θ, 0 ≤ q θ)
    (ht : t true - M.θL * q true ∈ U.transfers ∧ t false - M.θH * q false ∈ U.transfers)
    (heff : M.effort.p0 * U.u (t true - M.θL * q true) +
        (1 - M.effort.p0) * U.u (t false - M.θH * q false) ≤
      M.effort.p1 * U.u (t true - M.θL * q true) +
        (1 - M.effort.p1) * U.u (t false - M.θH * q false) - M.effort.psi)
    (hpc : 0 ≤ M.effort.p1 * U.u (t true - M.θL * q true) +
        (1 - M.effort.p1) * U.u (t false - M.θH * q false) - M.effort.psi) :
    M.effort.p1 * (M.S (q true) - t true) + (1 - M.effort.p1) * (M.S (q false) - t false) ≤
      M.payoff true (M.hazardContract U) := by
  have hb := ((M.pureMoralHazard_optimal_iff hU hl _).2 rfl).2
    ⟨t true - M.θL * q true, q true, t false - M.θH * q false, q false⟩
    ⟨⟨hq _, hq _⟩, ht, by
      change M.reward ≤ _
      rw [reward, div_le_iff₀ M.effort.dp_pos, Binary.dp]; linarith, hpc⟩
  refine le_trans (le_of_eq ?_) hb
  simp only [payoff, surplusL, surplusH, Binary.prob, ↓reduceIte]
  ring

/-- **Non-verifiability costs nothing beyond moral hazard** (Laffont-Martimort, pp. 285-288). For a
risk-averse agent, and `q* > 0`, there is a game of the form of Figure 7.8 in which, for each cost,
truthful reports are the unique Nash equilibrium, and whose equilibrium outcomes are those of the
optimal moral hazard contract. Anticipating them, the agent accepts and is willing to exert
effort. By `claim_7_mechanism_bound` no mechanism gives the principal more. -/
theorem claim_7_nonverifiability {U : Utility} (hU : U.RiskAverse) (hl : M.LevelsAttained U)
    (hq : 0 < M.qL) : ∃ G : RevelationGame, (0 ≤ G.q1 ∧ 0 ≤ G.q2) ∧
      (∀ a p, G.IsNash M.S M.θL a p ↔ a = true ∧ p = true) ∧
      (∀ a p, G.IsNash M.S M.θH a p ↔ a = false ∧ p = false) ∧
      M.EffortFeasible U ⟨G.rent M.θL true true, G.qL, G.rent M.θH false false, G.qH⟩ ∧
      M.effort.p1 * G.profit M.S true true + (1 - M.effort.p1) * G.profit M.S false false =
        M.payoff true (M.hazardContract U) := by
  have hbest := (M.pureMoralHazard_optimal_iff hU hl _).2 rfl
  have hlt : (M.hazardContract U).Ui < (M.hazardContract U).Ue := by
    refine (U.h_lt_iff hl.2 hl.1).2 ?_
    have := M.reward_pos
    linarith
  obtain ⟨t1, q1, t2, q2, h1, h2, hT⟩ := M.claim_7_sets_nonempty hlt hq
  obtain ⟨-, ⟨n1, n2⟩, -⟩ := RevelationGame.equation_7_76_7_81 _ hT
  refine ⟨_, ⟨h1, h2⟩, n1, n2, ?_, ?_⟩
  · simp only [RevelationGame.rent, RevelationGame.outcome, add_sub_cancel_right]
    exact hbest.1
  · simp only [RevelationGame.profit, RevelationGame.outcome, payoff, surplusL, surplusH,
      Binary.prob, ↓reduceIte]
    simp only [hazardContract]
    ring

/-- The hypotheses of this section hold in an example: `S(q) = 2√q` and a logarithmic utility. -/
theorem nonverifiability_instance : 0 < (sqrtMixed (1 / 20) (by norm_num)).qL ∧
    logUtility.RiskAverse ∧ logUtility.Normalized ∧
    (sqrtMixed (1 / 20) (by norm_num)).LevelsAttained logUtility := by
  refine ⟨?_, logUtility_riskAverse, logUtility_normalized, Set.mem_univ _, Set.mem_univ _⟩
  rw [(sqrtMixed_values (ψ := 1 / 20) (by norm_num)).1]
  exact one_pos

end MixedModel

end Incentives.MixedModels

set_option linter.style.longLine false
#print axioms Incentives.MixedModels.surplus_combine
#print axioms Incentives.MixedModels.surplus_scale
#print axioms Incentives.MixedModels.QualityModel
#print axioms Incentives.MixedModels.QualityModel.mk
#print axioms Incentives.MixedModels.QualityModel.Sh
#print axioms Incentives.MixedModels.QualityModel.Sh'
#print axioms Incentives.MixedModels.QualityModel.Sl
#print axioms Incentives.MixedModels.QualityModel.Sl'
#print axioms Incentives.MixedModels.QualityModel.B
#print axioms Incentives.MixedModels.QualityModel.θL
#print axioms Incentives.MixedModels.QualityModel.θH
#print axioms Incentives.MixedModels.QualityModel.ν
#print axioms Incentives.MixedModels.QualityModel.high
#print axioms Incentives.MixedModels.QualityModel.low
#print axioms Incentives.MixedModels.QualityModel.better
#print axioms Incentives.MixedModels.QualityModel.θL_pos
#print axioms Incentives.MixedModels.QualityModel.θ_lt
#print axioms Incentives.MixedModels.QualityModel.ν_pos
#print axioms Incentives.MixedModels.QualityModel.ν_lt
#print axioms Incentives.MixedModels.QualityModel.attain
#print axioms Incentives.MixedModels.QualityContract
#print axioms Incentives.MixedModels.QualityContract.mk
#print axioms Incentives.MixedModels.QualityContract.th
#print axioms Incentives.MixedModels.QualityContract.tl
#print axioms Incentives.MixedModels.QualityContract.q
#print axioms Incentives.MixedModels.QualityMenu
#print axioms Incentives.MixedModels.QualityMenu.mk
#print axioms Incentives.MixedModels.QualityMenu.e
#print axioms Incentives.MixedModels.QualityMenu.i
#print axioms Incentives.MixedModels.QualityContract.payoff
#print axioms Incentives.MixedModels.QualityContract.pay
#print axioms Incentives.MixedModels.llRent
#print axioms Incentives.MixedModels.llRent_nonneg
#print axioms Incentives.MixedModels.llRent_eq
#print axioms Incentives.MixedModels.quality_obedient_iff
#print axioms Incentives.MixedModels.quality_no_joint_deviation
#print axioms Incentives.MixedModels.quality_payoff_true
#print axioms Incentives.MixedModels.quality_rent_lower
#print axioms Incentives.MixedModels.quality_rent_eq
#print axioms Incentives.MixedModels.qualityContractOf
#print axioms Incentives.MixedModels.qualityContractOf_payoff
#print axioms Incentives.MixedModels.qualityContractOf_gap
#print axioms Incentives.MixedModels.QualityModel.meanS
#print axioms Incentives.MixedModels.QualityModel.meanS'
#print axioms Incentives.MixedModels.QualityModel.meanS_surplus
#print axioms Incentives.MixedModels.QualityModel.pureAS
#print axioms Incentives.MixedModels.QualityModel.Feasible
#print axioms Incentives.MixedModels.QualityModel.profit
#print axioms Incentives.MixedModels.QualityModel.Optimal
#print axioms Incentives.MixedModels.QualityModel.feasible_iff
#print axioms Incentives.MixedModels.QualityModel.rents
#print axioms Incentives.MixedModels.QualityModel.rents_feasible
#print axioms Incentives.MixedModels.QualityModel.ofRents
#print axioms Incentives.MixedModels.QualityModel.rents_ofRents
#print axioms Incentives.MixedModels.QualityModel.ofRents_feasible
#print axioms Incentives.MixedModels.QualityModel.profit_eq
#print axioms Incentives.MixedModels.QualityModel.optimal_iff_rents
#print axioms Incentives.MixedModels.QualityModel.optimal_quality_iff
#print axioms Incentives.MixedModels.QualityModel.sbQuality
#print axioms Incentives.MixedModels.QualityModel.qSB_le_qL
#print axioms Incentives.MixedModels.QualityModel.sbQuality_optimal
#print axioms Incentives.MixedModels.QualityModel.equation_7_13_7_14
#print axioms Incentives.MixedModels.QualityModel.equation_7_15_7_16
#print axioms Incentives.MixedModels.QualityModel.footnote_7_6
#print axioms Incentives.MixedModels.QualityModel.claim_7_same_differential_printed_false
#print axioms Incentives.MixedModels.QualityModel.profit_optimal
#print axioms Incentives.MixedModels.QualityModel.optPayoff
#print axioms Incentives.MixedModels.QualityModel.optGain
#print axioms Incentives.MixedModels.QualityModel.OptAdmissible
#print axioms Incentives.MixedModels.QualityModel.OptFeasible
#print axioms Incentives.MixedModels.QualityModel.optProfit
#print axioms Incentives.MixedModels.QualityModel.qShut
#print axioms Incentives.MixedModels.QualityModel.valueBoth
#print axioms Incentives.MixedModels.QualityModel.valueShut
#print axioms Incentives.MixedModels.QualityModel.both_feasible_iff
#print axioms Incentives.MixedModels.QualityModel.shutContract
#print axioms Incentives.MixedModels.QualityModel.shut_feasible
#print axioms Incentives.MixedModels.QualityModel.shut_profit
#print axioms Incentives.MixedModels.QualityModel.value_exclusion_le
#print axioms Incentives.MixedModels.QualityModel.serve_iff
#print axioms Incentives.MixedModels.QualityModel.serve_iff_small
#print axioms Incentives.MixedModels.QualityModel.pure_serve_iff
#print axioms Incentives.MixedModels.QualityModel.proposition_7_1
#print axioms Incentives.MixedModels.QualityModel.rootExample
#print axioms Incentives.MixedModels.QualityModel.rootExample_meanS
#print axioms Incentives.MixedModels.QualityModel.rootExample_meanS'
#print axioms Incentives.MixedModels.QualityModel.rootExample_values
#print axioms Incentives.MixedModels.QualityModel.rootExample_sq
#print axioms Incentives.MixedModels.QualityModel.rootExample_serve
#print axioms Incentives.MixedModels.QualityModel.claim_7_shutdown_printed_false
#print axioms Incentives.MixedModels.QualityModel.proposition_7_1_printed_false
#print axioms Incentives.MixedModels.BestMessageEffort
#print axioms Incentives.MixedModels.TruthfulObedient
#print axioms Incentives.MixedModels.truthfulObedient_iff
#print axioms Incentives.MixedModels.extended_revelation_principle
#print axioms Incentives.MixedModels.typedPayoff
#print axioms Incentives.MixedModels.proposition_7_2
#print axioms Incentives.MixedModels.indirect
#print axioms Incentives.MixedModels.le_indirect
#print axioms Incentives.MixedModels.equation_7_21_7_22
#print axioms Incentives.MixedModels.claim_7_false_moral_hazard
#print axioms Incentives.MixedModels.claim_7_false_moral_hazard_examples
#print axioms Incentives.MixedModels.InsuranceModel
#print axioms Incentives.MixedModels.InsuranceModel.mk
#print axioms Incentives.MixedModels.InsuranceModel.U
#print axioms Incentives.MixedModels.InsuranceModel.w
#print axioms Incentives.MixedModels.InsuranceModel.d
#print axioms Incentives.MixedModels.InsuranceModel.ψ
#print axioms Incentives.MixedModels.InsuranceModel.ν
#print axioms Incentives.MixedModels.InsuranceModel.p0
#print axioms Incentives.MixedModels.InsuranceModel.p1
#print axioms Incentives.MixedModels.InsuranceModel.r0
#print axioms Incentives.MixedModels.InsuranceModel.r1
#print axioms Incentives.MixedModels.InsuranceModel.riskAverse
#print axioms Incentives.MixedModels.InsuranceModel.w_mem
#print axioms Incentives.MixedModels.InsuranceModel.wd_mem
#print axioms Incentives.MixedModels.InsuranceModel.ψ_pos
#print axioms Incentives.MixedModels.InsuranceModel.ν_pos
#print axioms Incentives.MixedModels.InsuranceModel.ν_lt
#print axioms Incentives.MixedModels.InsuranceModel.r0_nonneg
#print axioms Incentives.MixedModels.InsuranceModel.r_lt
#print axioms Incentives.MixedModels.InsuranceModel.p_lt
#print axioms Incentives.MixedModels.InsuranceModel.risk
#print axioms Incentives.MixedModels.InsuranceModel.p1_lt
#print axioms Incentives.MixedModels.InsuranceModel.gap
#print axioms Incentives.MixedModels.InsuranceModel.stake
#print axioms Incentives.MixedModels.InsuranceContract
#print axioms Incentives.MixedModels.InsuranceContract.mk
#print axioms Incentives.MixedModels.InsuranceContract.tn
#print axioms Incentives.MixedModels.InsuranceContract.ta
#print axioms Incentives.MixedModels.InsuranceMenu
#print axioms Incentives.MixedModels.InsuranceMenu.mk
#print axioms Incentives.MixedModels.InsuranceMenu.hi
#print axioms Incentives.MixedModels.InsuranceMenu.lo
#print axioms Incentives.MixedModels.LevelMenu
#print axioms Incentives.MixedModels.LevelMenu.mk
#print axioms Incentives.MixedModels.LevelMenu.H
#print axioms Incentives.MixedModels.LevelMenu.L
#print axioms Incentives.MixedModels.MinOn
#print axioms Incentives.MixedModels.minOn_existsUnique
#print axioms Incentives.MixedModels.InsuranceModel.wealth
#print axioms Incentives.MixedModels.InsuranceModel.levels
#print axioms Incentives.MixedModels.InsuranceModel.levelMenu
#print axioms Incentives.MixedModels.InsuranceModel.pLow
#print axioms Incentives.MixedModels.InsuranceModel.pHigh
#print axioms Incentives.MixedModels.InsuranceModel.cost
#print axioms Incentives.MixedModels.InsuranceModel.vLow
#print axioms Incentives.MixedModels.InsuranceModel.vHigh
#print axioms Incentives.MixedModels.InsuranceModel.autarky
#print axioms Incentives.MixedModels.InsuranceModel.reserveHigh
#print axioms Incentives.MixedModels.InsuranceModel.reserveLow
#print axioms Incentives.MixedModels.InsuranceModel.LevelFeasible
#print axioms Incentives.MixedModels.InsuranceModel.Feasible
#print axioms Incentives.MixedModels.InsuranceModel.profit
#print axioms Incentives.MixedModels.InsuranceModel.Optimal
#print axioms Incentives.MixedModels.InsuranceModel.levelCost
#print axioms Incentives.MixedModels.InsuranceModel.LevelOptimal
#print axioms Incentives.MixedModels.InsuranceModel.ofLevels
#print axioms Incentives.MixedModels.InsuranceModel.levelMenu_ofLevels
#print axioms Incentives.MixedModels.InsuranceModel.ofLevels_feasible
#print axioms Incentives.MixedModels.InsuranceModel.profit_eq
#print axioms Incentives.MixedModels.InsuranceModel.optimal_iff_levels
#print axioms Incentives.MixedModels.InsuranceModel.dp_pos
#print axioms Incentives.MixedModels.InsuranceModel.dr_pos
#print axioms Incentives.MixedModels.InsuranceModel.r0_lt_p0
#print axioms Incentives.MixedModels.InsuranceModel.r1_pos
#print axioms Incentives.MixedModels.InsuranceModel.p1_pos
#print axioms Incentives.MixedModels.InsuranceModel.r1_lt
#print axioms Incentives.MixedModels.InsuranceModel.kLow
#print axioms Incentives.MixedModels.InsuranceModel.kHigh
#print axioms Incentives.MixedModels.InsuranceModel.stakeGap
#print axioms Incentives.MixedModels.InsuranceModel.kHigh_pos
#print axioms Incentives.MixedModels.InsuranceModel.kHigh_lt_kLow
#print axioms Incentives.MixedModels.InsuranceModel.kLow_pos
#print axioms Incentives.MixedModels.InsuranceModel.kLow_le_stake
#print axioms Incentives.MixedModels.InsuranceModel.stakeGap_pos
#print axioms Incentives.MixedModels.InsuranceModel.kLow_mul
#print axioms Incentives.MixedModels.InsuranceModel.kHigh_mul
#print axioms Incentives.MixedModels.InsuranceModel.low_effort_iff
#print axioms Incentives.MixedModels.InsuranceModel.high_effort_iff
#print axioms Incentives.MixedModels.InsuranceModel.claim_7_reservation
#print axioms Incentives.MixedModels.InsuranceModel.base
#print axioms Incentives.MixedModels.InsuranceModel.base_eq
#print axioms Incentives.MixedModels.InsuranceModel.reserveHigh_eq
#print axioms Incentives.MixedModels.InsuranceModel.menuAt
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_39_7_42
#print axioms Incentives.MixedModels.InsuranceModel.menuAt_mean
#print axioms Incentives.MixedModels.InsuranceModel.menuAt_between
#print axioms Incentives.MixedModels.InsuranceModel.autarky_mem
#print axioms Incentives.MixedModels.InsuranceModel.menuAt_mem
#print axioms Incentives.MixedModels.InsuranceModel.insurance_feasible_iff
#print axioms Incentives.MixedModels.InsuranceModel.insurance_feasible
#print axioms Incentives.MixedModels.InsuranceModel.riskCost
#print axioms Incentives.MixedModels.InsuranceModel.cheapest_pair
#print axioms Incentives.MixedModels.InsuranceModel.ReducedFeasible
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_33_7_37
#print axioms Incentives.MixedModels.InsuranceModel.menuAt_reduced
#print axioms Incentives.MixedModels.InsuranceModel.insurance_lower
#print axioms Incentives.MixedModels.InsuranceModel.insurance_optimal_iff
#print axioms Incentives.MixedModels.InsuranceModel.reduced_optimal_iff
#print axioms Incentives.MixedModels.InsuranceModel.riskCost_strictConvex
#print axioms Incentives.MixedModels.InsuranceModel.riskCost_continuousOn
#print axioms Incentives.MixedModels.InsuranceModel.risk_existsUnique
#print axioms Incentives.MixedModels.InsuranceModel.insurance_existsUnique
#print axioms Incentives.MixedModels.convex_tangent
#print axioms Incentives.MixedModels.minOn_iff_slope
#print axioms Incentives.MixedModels.InsuranceModel.Smooth
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.mk
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.deriv
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.inner
#print axioms Incentives.MixedModels.InsuranceModel.smooth_of_marginal
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.mem
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.pos
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.lt
#print axioms Incentives.MixedModels.InsuranceModel.riskSlope
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.menuAt_mem
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.riskCost_deriv
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.min_iff
#print axioms Incentives.MixedModels.InsuranceModel.riskSlope_zero_iff
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_44
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_43_slack_iff
#print axioms Incentives.MixedModels.InsuranceModel.participation_slack_iff
#print axioms Incentives.MixedModels.InsuranceModel.binLow
#print axioms Incentives.MixedModels.InsuranceModel.binHigh
#print axioms Incentives.MixedModels.InsuranceModel.p0_nonneg
#print axioms Incentives.MixedModels.InsuranceModel.levelsA
#print axioms Incentives.MixedModels.InsuranceModel.levelsB
#print axioms Incentives.MixedModels.InsuranceModel.levelsB_eq
#print axioms Incentives.MixedModels.InsuranceModel.levelsA_eq
#print axioms Incentives.MixedModels.InsuranceModel.claim_7_pure_moral_hazard
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_38
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_45
#print axioms Incentives.MixedModels.InsuranceModel.claim_7_first_order_loss
#print axioms Incentives.MixedModels.InsuranceModel.ASFeasible
#print axioms Incentives.MixedModels.InsuranceModel.ASOptimal
#print axioms Incentives.MixedModels.InsuranceModel.menuAS
#print axioms Incentives.MixedModels.InsuranceModel.riskCostAS
#print axioms Incentives.MixedModels.InsuranceModel.riskSlopeAS
#print axioms Incentives.MixedModels.InsuranceModel.menuAS_between
#print axioms Incentives.MixedModels.InsuranceModel.menuAS_mem
#print axioms Incentives.MixedModels.InsuranceModel.menuAS_mean
#print axioms Incentives.MixedModels.InsuranceModel.menuAS_feasible
#print axioms Incentives.MixedModels.InsuranceModel.cheapest_const
#print axioms Incentives.MixedModels.InsuranceModel.as_lower
#print axioms Incentives.MixedModels.InsuranceModel.as_optimal_iff
#print axioms Incentives.MixedModels.InsuranceModel.riskCostAS_strictConvex
#print axioms Incentives.MixedModels.InsuranceModel.riskCostAS_continuousOn
#print axioms Incentives.MixedModels.InsuranceModel.as_existsUnique
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.as_mem
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.riskCostAS_deriv
#print axioms Incentives.MixedModels.InsuranceModel.Smooth.as_min_iff
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_47
#print axioms Incentives.MixedModels.InsuranceModel.slope_compare
#print axioms Incentives.MixedModels.InsuranceModel.equation_7_46
#print axioms Incentives.MixedModels.InsuranceModel.claim_7_more_risk
#print axioms Incentives.MixedModels.InsuranceModel.claim_7_strict_preference
#print axioms Incentives.MixedModels.InsuranceModel.bestLow
#print axioms Incentives.MixedModels.InsuranceModel.bestHigh
#print axioms Incentives.MixedModels.InsuranceModel.claim_7_single_crossing
#print axioms Incentives.MixedModels.InsuranceModel.claim_7_indifference_slopes
#print axioms Incentives.MixedModels.rootUtility
#print axioms Incentives.MixedModels.rootUtility_riskAverse
#print axioms Incentives.MixedModels.rootInsurance
#print axioms Incentives.MixedModels.rootInsuranceA
#print axioms Incentives.MixedModels.rootInsuranceB
#print axioms Incentives.MixedModels.rootUtility_four
#print axioms Incentives.MixedModels.rootUtility_one
#print axioms Incentives.MixedModels.rootUtility_deriv
#print axioms Incentives.MixedModels.rootUtility_inner
#print axioms Incentives.MixedModels.rootInsuranceA_smooth
#print axioms Incentives.MixedModels.rootInsuranceB_smooth
#print axioms Incentives.MixedModels.rootInsuranceA_values
#print axioms Incentives.MixedModels.rootInsuranceB_values
#print axioms Incentives.MixedModels.root_slope
#print axioms Incentives.MixedModels.participation_slack_printed_false
#print axioms Incentives.MixedModels.claim_7_more_risk_printed_false
#print axioms Incentives.MixedModels.claim_7_joint_deviation
#print axioms Incentives.MixedModels.claim_7_single_crossing_fails
#print axioms Incentives.MixedModels.logInsurance
#print axioms Incentives.MixedModels.logInsurance_values
#print axioms Incentives.MixedModels.logInsurance_smooth
#print axioms Incentives.MixedModels.logInsurance_spec
#print axioms Incentives.MixedModels.riskAversionCoeff
#print axioms Incentives.MixedModels.prudenceCoeff
#print axioms Incentives.MixedModels.ThriceUtility
#print axioms Incentives.MixedModels.ThriceUtility.mk
#print axioms Incentives.MixedModels.ThriceUtility.convex
#print axioms Incentives.MixedModels.ThriceUtility.isOpen
#print axioms Incentives.MixedModels.ThriceUtility.h_mem
#print axioms Incentives.MixedModels.ThriceUtility.d1
#print axioms Incentives.MixedModels.ThriceUtility.d2
#print axioms Incentives.MixedModels.ThriceUtility.d3
#print axioms Incentives.MixedModels.ThriceUtility.pos
#print axioms Incentives.MixedModels.ThriceUtility.neg
#print axioms Incentives.MixedModels.ThriceUtility.dh
#print axioms Incentives.MixedModels.ThriceUtility.second
#print axioms Incentives.MixedModels.ThriceUtility.third
#print axioms Incentives.MixedModels.ThriceUtility.sign
#print axioms Incentives.MixedModels.footnote_7_9
#print axioms Incentives.MixedModels.footnote_7_9_crra
#print axioms Incentives.MixedModels.thirdRoot_utility
#print axioms Incentives.MixedModels.footnote_7_9_printed_false
#print axioms Incentives.MixedModels.EffortCost
#print axioms Incentives.MixedModels.EffortCost.mk
#print axioms Incentives.MixedModels.EffortCost.deriv
#print axioms Incentives.MixedModels.EffortCost.nonneg
#print axioms Incentives.MixedModels.EffortCost.mono
#print axioms Incentives.MixedModels.EffortCost.convex
#print axioms Incentives.MixedModels.EffortCost.continuous_deriv
#print axioms Incentives.MixedModels.EffortCost.monotone
#print axioms Incentives.MixedModels.EffortCost.lt_of_lt
#print axioms Incentives.MixedModels.EffortCost.lt_of_exists
#print axioms Incentives.MixedModels.EffortCost.increment_mono
#print axioms Incentives.MixedModels.EffortCost.scaled_mono
#print axioms Incentives.MixedModels.min_iff_deriv_zero
#print axioms Incentives.MixedModels.quadraticEffort
#print axioms Incentives.MixedModels.expEffort
#print axioms Incentives.MixedModels.ProcurementModel
#print axioms Incentives.MixedModels.ProcurementModel.mk
#print axioms Incentives.MixedModels.ProcurementModel.S
#print axioms Incentives.MixedModels.ProcurementModel.θL
#print axioms Incentives.MixedModels.ProcurementModel.θH
#print axioms Incentives.MixedModels.ProcurementModel.ν
#print axioms Incentives.MixedModels.ProcurementModel.ψ
#print axioms Incentives.MixedModels.ProcurementModel.ψ'
#print axioms Incentives.MixedModels.ProcurementModel.eStar
#print axioms Incentives.MixedModels.ProcurementModel.θ_lt
#print axioms Incentives.MixedModels.ProcurementModel.ν_pos
#print axioms Incentives.MixedModels.ProcurementModel.ν_lt
#print axioms Incentives.MixedModels.ProcurementModel.effort
#print axioms Incentives.MixedModels.ProcurementModel.first
#print axioms Incentives.MixedModels.ProcurementModel.below
#print axioms Incentives.MixedModels.expProcurement
#print axioms Incentives.MixedModels.quadraticProcurement
#print axioms Incentives.MixedModels.ProcurementModel.Δθ
#print axioms Incentives.MixedModels.ProcurementModel.Δθ_pos
#print axioms Incentives.MixedModels.ProcurementModel.one_sub_ν_pos
#print axioms Incentives.MixedModels.ProcurementModel.Phi
#print axioms Incentives.MixedModels.ProcurementModel.Phi'
#print axioms Incentives.MixedModels.ProcurementModel.claim_7_Phi
#print axioms Incentives.MixedModels.ProcurementModel.Feasible
#print axioms Incentives.MixedModels.ProcurementModel.payoff
#print axioms Incentives.MixedModels.ProcurementModel.Optimal
#print axioms Incentives.MixedModels.ProcurementModel.equation_7_48_7_51
#print axioms Incentives.MixedModels.ProcurementModel.equation_7_49_printed_false
#print axioms Incentives.MixedModels.ProcurementModel.claim_7_procurement_single_crossing
#print axioms Incentives.MixedModels.ProcurementModel.claim_7_procurement_firstBest
#print axioms Incentives.MixedModels.ProcurementModel.virtualCost
#print axioms Incentives.MixedModels.ProcurementModel.virtualCost'
#print axioms Incentives.MixedModels.ProcurementModel.virtualCost_deriv
#print axioms Incentives.MixedModels.ProcurementModel.virtualCost'_mono
#print axioms Incentives.MixedModels.ProcurementModel.below_of_zero
#print axioms Incentives.MixedModels.ProcurementModel.effort_existsUnique
#print axioms Incentives.MixedModels.ProcurementModel.eSB
#print axioms Incentives.MixedModels.ProcurementModel.eSB_spec
#print axioms Incentives.MixedModels.ProcurementModel.eSB_eq
#print axioms Incentives.MixedModels.ProcurementModel.equation_7_53
#print axioms Incentives.MixedModels.ProcurementModel.claim_7_effort_below
#print axioms Incentives.MixedModels.ProcurementModel.eSB_pos
#print axioms Incentives.MixedModels.ProcurementModel.prog
#print axioms Incentives.MixedModels.ProcurementModel.sbMenu
#print axioms Incentives.MixedModels.ProcurementModel.procurement_optimal_iff
#print axioms Incentives.MixedModels.ProcurementModel.procurement_existsUnique
#print axioms Incentives.MixedModels.ProcurementModel.equation_7_52_7_53
#print axioms Incentives.MixedModels.ProcurementModel.sbMenu_payoff
#print axioms Incentives.MixedModels.ProcurementModel.random_contracts_bound
#print axioms Incentives.MixedModels.ProcurementModel.procurement_random
#print axioms Incentives.MixedModels.ProcurementModel.Implements
#print axioms Incentives.MixedModels.ProcurementModel.tariff
#print axioms Incentives.MixedModels.ProcurementModel.psi_tangent
#print axioms Incentives.MixedModels.ProcurementModel.target_lt
#print axioms Incentives.MixedModels.ProcurementModel.claim_7_tariff
#print axioms Incentives.MixedModels.ProcurementModel.claim_7_tariff_slopes
#print axioms Incentives.MixedModels.ProcurementModel.footnote_7_12
#print axioms Incentives.MixedModels.ProcurementModel.printedTariff
#print axioms Incentives.MixedModels.ProcurementModel.claim_7_tariff_printed_false
#print axioms Incentives.MixedModels.right_deriv_nonpos
#print axioms Incentives.MixedModels.left_deriv_nonneg
#print axioms Incentives.MixedModels.TaxModel
#print axioms Incentives.MixedModels.TaxModel.mk
#print axioms Incentives.MixedModels.TaxModel.θL
#print axioms Incentives.MixedModels.TaxModel.θH
#print axioms Incentives.MixedModels.TaxModel.ν
#print axioms Incentives.MixedModels.TaxModel.ψ
#print axioms Incentives.MixedModels.TaxModel.ψ'
#print axioms Incentives.MixedModels.TaxModel.G
#print axioms Incentives.MixedModels.TaxModel.G'
#print axioms Incentives.MixedModels.TaxModel.θL_pos
#print axioms Incentives.MixedModels.TaxModel.θ_lt
#print axioms Incentives.MixedModels.TaxModel.ν_pos
#print axioms Incentives.MixedModels.TaxModel.ν_lt
#print axioms Incentives.MixedModels.TaxModel.effort
#print axioms Incentives.MixedModels.TaxModel.start
#print axioms Incentives.MixedModels.TaxModel.attain
#print axioms Incentives.MixedModels.TaxModel.G_deriv
#print axioms Incentives.MixedModels.TaxModel.G'_pos
#print axioms Incentives.MixedModels.TaxModel.G'_anti
#print axioms Incentives.MixedModels.expTax
#print axioms Incentives.MixedModels.TaxMenu
#print axioms Incentives.MixedModels.TaxMenu.mk
#print axioms Incentives.MixedModels.TaxMenu.qH
#print axioms Incentives.MixedModels.TaxMenu.τH
#print axioms Incentives.MixedModels.TaxMenu.qL
#print axioms Incentives.MixedModels.TaxMenu.τL
#print axioms Incentives.MixedModels.TaxModel.θH_pos
#print axioms Incentives.MixedModels.TaxModel.one_sub_ν_pos
#print axioms Incentives.MixedModels.TaxModel.ρ
#print axioms Incentives.MixedModels.TaxModel.ρ_pos
#print axioms Incentives.MixedModels.TaxModel.ρ_lt
#print axioms Incentives.MixedModels.TaxModel.ρ_mul
#print axioms Incentives.MixedModels.TaxModel.Phi
#print axioms Incentives.MixedModels.TaxModel.Phi'
#print axioms Incentives.MixedModels.TaxModel.psi_scaled_deriv
#print axioms Incentives.MixedModels.TaxModel.Phi_deriv
#print axioms Incentives.MixedModels.TaxModel.Phi'_ge
#print axioms Incentives.MixedModels.TaxModel.Phi'_nonneg
#print axioms Incentives.MixedModels.TaxModel.Phi_zero
#print axioms Incentives.MixedModels.TaxModel.claim_7_tax_Phi
#print axioms Incentives.MixedModels.TaxModel.Phi_nonneg
#print axioms Incentives.MixedModels.TaxModel.surplus
#print axioms Incentives.MixedModels.TaxModel.first_existsUnique
#print axioms Incentives.MixedModels.TaxModel.eHs
#print axioms Incentives.MixedModels.TaxModel.eLs
#print axioms Incentives.MixedModels.TaxModel.eHs_spec
#print axioms Incentives.MixedModels.TaxModel.eLs_spec
#print axioms Incentives.MixedModels.TaxModel.eLs_lt
#print axioms Incentives.MixedModels.TaxModel.utility
#print axioms Incentives.MixedModels.TaxModel.Feasible
#print axioms Incentives.MixedModels.TaxModel.welfare
#print axioms Incentives.MixedModels.TaxModel.Optimal
#print axioms Incentives.MixedModels.TaxModel.equation_7_54_7_56
#print axioms Incentives.MixedModels.TaxModel.equation_7_55_printed_false
#print axioms Incentives.MixedModels.TaxModel.resources
#print axioms Incentives.MixedModels.TaxModel.UH
#print axioms Incentives.MixedModels.TaxModel.UL
#print axioms Incentives.MixedModels.TaxModel.W
#print axioms Incentives.MixedModels.TaxModel.G_tangent
#print axioms Incentives.MixedModels.TaxModel.G_mono
#print axioms Incentives.MixedModels.TaxModel.welfare_bound
#print axioms Incentives.MixedModels.TaxModel.taxation_bound
#print axioms Incentives.MixedModels.TaxModel.menuAt
#print axioms Incentives.MixedModels.TaxModel.menuAt_values
#print axioms Incentives.MixedModels.TaxModel.menuAt_feasible
#print axioms Incentives.MixedModels.TaxModel.surplus_deriv
#print axioms Incentives.MixedModels.TaxModel.resources_deriv
#print axioms Incentives.MixedModels.TaxModel.W_deriv
#print axioms Incentives.MixedModels.TaxModel.effort_existsUnique
#print axioms Incentives.MixedModels.TaxModel.eSB
#print axioms Incentives.MixedModels.TaxModel.eSB_spec
#print axioms Incentives.MixedModels.TaxModel.equation_7_62
#print axioms Incentives.MixedModels.TaxModel.sbMenu
#print axioms Incentives.MixedModels.TaxModel.taxation_optimal_iff
#print axioms Incentives.MixedModels.TaxModel.taxation_existsUnique
#print axioms Incentives.MixedModels.TaxModel.claim_7_taxation_optimum
#print axioms Incentives.MixedModels.TaxModel.equation_7_57_7_61
#print axioms Incentives.MixedModels.TaxModel.claim_7_taxation_firstBest
#print axioms Incentives.MixedModels.TaxModel.Implements
#print axioms Incentives.MixedModels.TaxModel.taxSchedule
#print axioms Incentives.MixedModels.TaxModel.scaled_eq
#print axioms Incentives.MixedModels.TaxModel.sb_incomes
#print axioms Incentives.MixedModels.TaxModel.taxSchedule_eq
#print axioms Incentives.MixedModels.TaxModel.taxSchedule_implements
#print axioms Incentives.MixedModels.TaxModel.psi_income_deriv
#print axioms Incentives.MixedModels.TaxModel.claim_7_income_tax_foc
#print axioms Incentives.MixedModels.TaxModel.claim_7_marginal_tax
#print axioms Incentives.MixedModels.TaxModel.claim_7_marginal_tax_kink
#print axioms Incentives.MixedModels.MixedModel
#print axioms Incentives.MixedModels.MixedModel.mk
#print axioms Incentives.MixedModels.MixedModel.S
#print axioms Incentives.MixedModels.MixedModel.S'
#print axioms Incentives.MixedModels.MixedModel.θL
#print axioms Incentives.MixedModels.MixedModel.θH
#print axioms Incentives.MixedModels.MixedModel.effort
#print axioms Incentives.MixedModels.MixedModel.surplus
#print axioms Incentives.MixedModels.MixedModel.θL_pos
#print axioms Incentives.MixedModels.MixedModel.θ_lt
#print axioms Incentives.MixedModels.MixedModel.attain
#print axioms Incentives.MixedModels.sqrtMixed
#print axioms Incentives.MixedModels.sqrtMixedZero
#print axioms Incentives.MixedModels.MixedModel.base
#print axioms Incentives.MixedModels.MixedModel.Δθ
#print axioms Incentives.MixedModels.MixedModel.qL
#print axioms Incentives.MixedModels.MixedModel.qH
#print axioms Incentives.MixedModels.MixedModel.surplusL
#print axioms Incentives.MixedModels.MixedModel.surplusH
#print axioms Incentives.MixedModels.MixedModel.reward
#print axioms Incentives.MixedModels.MixedModel.Δθ_pos
#print axioms Incentives.MixedModels.MixedModel.reward_pos
#print axioms Incentives.MixedModels.MixedModel.dp_mul_reward
#print axioms Incentives.MixedModels.MixedModel.qL_spec
#print axioms Incentives.MixedModels.MixedModel.qH_spec
#print axioms Incentives.MixedModels.MixedModel.surplusL_eq
#print axioms Incentives.MixedModels.MixedModel.surplusL_concave
#print axioms Incentives.MixedModels.MixedModel.surplusH_concave
#print axioms Incentives.MixedModels.MixedModel.qH_le_qL
#print axioms Incentives.MixedModels.MixedModel.surplus_gap
#print axioms Incentives.MixedModels.MixedModel.rentOf
#print axioms Incentives.MixedModels.MixedModel.planValue
#print axioms Incentives.MixedModels.MixedModel.strategy_iff
#print axioms Incentives.MixedModels.MixedModel.mixed_revelation
#print axioms Incentives.MixedModels.MixedModel.payoff
#print axioms Incentives.MixedModels.MixedModel.firstBestValue
#print axioms Incentives.MixedModels.MixedModel.EffortEfficient
#print axioms Incentives.MixedModels.MixedModel.equation_7_63
#print axioms Incentives.MixedModels.MixedModel.firstBest_bound
#print axioms Incentives.MixedModels.MixedModel.residual
#print axioms Incentives.MixedModels.MixedModel.proposition_7_3
#print axioms Incentives.MixedModels.MixedModel.claim_7_risk_averse_principal
#print axioms Incentives.MixedModels.MixedModel.claim_7_risk_averse_no_firstBest
#print axioms Incentives.MixedModels.MixedModel.sqrtMixed_values
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.mk
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.qe_nonneg
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.qi_nonneg
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.equation_7_64
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.equation_7_65
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.equation_7_66
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.equation_7_67
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.equation_7_68
#print axioms Incentives.MixedModels.MixedModel.LimitedFeasible.equation_7_69
#print axioms Incentives.MixedModels.MixedModel.LimitedOptimal
#print axioms Incentives.MixedModels.MixedModel.equation_7_69_slack
#print axioms Incentives.MixedModels.MixedModel.effortOutput
#print axioms Incentives.MixedModels.MixedModel.effortOutput_pos
#print axioms Incentives.MixedModels.MixedModel.effortOutput_mul
#print axioms Incentives.MixedModels.MixedModel.effortOutput_le_iff
#print axioms Incentives.MixedModels.MixedModel.effortOutput_lt_iff
#print axioms Incentives.MixedModels.MixedModel.qSB
#print axioms Incentives.MixedModels.MixedModel.virtualH
#print axioms Incentives.MixedModels.MixedModel.virtualH_eq
#print axioms Incentives.MixedModels.MixedModel.qSB_spec
#print axioms Incentives.MixedModels.MixedModel.qSB_nonneg
#print axioms Incentives.MixedModels.MixedModel.qSB_le_qH
#print axioms Incentives.MixedModels.MixedModel.equation_7_70
#print axioms Incentives.MixedModels.MixedModel.qiOpt
#print axioms Incentives.MixedModels.MixedModel.qeOpt
#print axioms Incentives.MixedModels.MixedModel.limitedContract
#print axioms Incentives.MixedModels.MixedModel.qiOpt_mem
#print axioms Incentives.MixedModels.MixedModel.virtualH_lt
#print axioms Incentives.MixedModels.MixedModel.qiOpt_best
#print axioms Incentives.MixedModels.MixedModel.qeOpt_best
#print axioms Incentives.MixedModels.MixedModel.limitedContract_feasible
#print axioms Incentives.MixedModels.MixedModel.limited_optimal_iff
#print axioms Incentives.MixedModels.MixedModel.limited_existsUnique
#print axioms Incentives.MixedModels.MixedModel.proposition_7_4
#print axioms Incentives.MixedModels.MixedModel.proposition_7_4_fourth_regime
#print axioms Incentives.MixedModels.MixedModel.proposition_7_4_printed_false
#print axioms Incentives.MixedModels.MixedModel.proposition_7_4_regimes_occur
#print axioms Incentives.MixedModels.MixedModel.limited_firstBest
#print axioms Incentives.MixedModels.MixedModel.claim_7_limited_liability_printed_false
#print axioms Incentives.MixedModels.MixedModel.NoEffortFeasible
#print axioms Incentives.MixedModels.MixedModel.costZero
#print axioms Incentives.MixedModels.MixedModel.qiZero
#print axioms Incentives.MixedModels.MixedModel.noEffortContract
#print axioms Incentives.MixedModels.MixedModel.noEffort_optimal
#print axioms Incentives.MixedModels.MixedModel.limited_effort_choice
#print axioms Incentives.MixedModels.MixedModel.claim_7_fourth_regime_no_effort
#print axioms Incentives.MixedModels.MixedModel.proposition_7_5
#print axioms Incentives.MixedModels.MixedModel.proposition_7_5_benchmark
#print axioms Incentives.MixedModels.MixedModel.proposition_7_5_printed_false
#print axioms Incentives.MixedModels.MixedModel.EffortFeasible
#print axioms Incentives.MixedModels.MixedModel.hazardContract
#print axioms Incentives.MixedModels.MixedModel.LevelsAttained
#print axioms Incentives.MixedModels.MixedModel.effortFeasible_iff
#print axioms Incentives.MixedModels.MixedModel.hazardContract_eq
#print axioms Incentives.MixedModels.MixedModel.pureMoralHazard_optimal_iff
#print axioms Incentives.MixedModels.MixedModel.equation_7_74_7_75
#print axioms Incentives.MixedModels.MixedModel.equation_7_75_printed_false
#print axioms Incentives.MixedModels.MixedModel.claim_7_hazard_payoff
#print axioms Incentives.MixedModels.MixedModel.claim_7_hazard_truthful
#print axioms Incentives.MixedModels.MixedModel.claim_7_ex_post_offer
#print axioms Incentives.MixedModels.MixedModel.noContractPayoff
#print axioms Incentives.MixedModels.MixedModel.claim_7_no_contract
#print axioms Incentives.MixedModels.MixedModel.claim_7_no_contract_printed_false
#print axioms Incentives.MixedModels.RevelationGame
#print axioms Incentives.MixedModels.RevelationGame.mk
#print axioms Incentives.MixedModels.RevelationGame.tL
#print axioms Incentives.MixedModels.RevelationGame.qL
#print axioms Incentives.MixedModels.RevelationGame.tH
#print axioms Incentives.MixedModels.RevelationGame.qH
#print axioms Incentives.MixedModels.RevelationGame.t1
#print axioms Incentives.MixedModels.RevelationGame.q1
#print axioms Incentives.MixedModels.RevelationGame.t2
#print axioms Incentives.MixedModels.RevelationGame.q2
#print axioms Incentives.MixedModels.RevelationGame.outcome
#print axioms Incentives.MixedModels.RevelationGame.rent
#print axioms Incentives.MixedModels.RevelationGame.profit
#print axioms Incentives.MixedModels.RevelationGame.IsNash
#print axioms Incentives.MixedModels.RevelationGame.mix
#print axioms Incentives.MixedModels.RevelationGame.IsMixedNash
#print axioms Incentives.MixedModels.RevelationGame.Truthful
#print axioms Incentives.MixedModels.RevelationGame.Truthful.mk
#print axioms Incentives.MixedModels.RevelationGame.Truthful.equation_7_76
#print axioms Incentives.MixedModels.RevelationGame.Truthful.equation_7_77
#print axioms Incentives.MixedModels.RevelationGame.Truthful.equation_7_78
#print axioms Incentives.MixedModels.RevelationGame.Truthful.equation_7_79
#print axioms Incentives.MixedModels.RevelationGame.Truthful.equation_7_80
#print axioms Incentives.MixedModels.RevelationGame.Truthful.equation_7_81
#print axioms Incentives.MixedModels.RevelationGame.equation_7_76_7_81
#print axioms Incentives.MixedModels.MixedModel.claim_7_sets_nonempty
#print axioms Incentives.MixedModels.MixedModel.claim_7_mechanism_bound
#print axioms Incentives.MixedModels.MixedModel.claim_7_nonverifiability
#print axioms Incentives.MixedModels.MixedModel.nonverifiability_instance
