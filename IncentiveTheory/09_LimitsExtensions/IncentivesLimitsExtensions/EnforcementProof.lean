/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.EnforcementRegimes

/-!
# Enforcement-proof contracts without loss of generality (Proposition 9.2)

Laffont and Martimort, pp. 335-337. The book argues Proposition 9.2 only inside the class of
enforcement-proof contracts. Here a mechanism has arbitrary messages, and either type may comply
with or refuse the contract that he has chosen; after a refusal the court enforces it with
probability `p` and imposes a penalty of at most the agent's assets `l`; otherwise nothing is
produced or paid.

* `CourtMechanism`, `CourtMechanism.IsBestPlan`: mechanisms and the agent's plans.
* `EnforcementModel.proposition_9_2`: a mechanism in which some type refuses can be replaced by an
  enforcement-proof contract that is at least as good for the principal, provided that no
  refused contract, once enforced with its penalty, costs the agent more than `l/(1-p)`. This holds
  in particular when his total loss is bounded by his assets, as in (9.24)
  (`EnforcementModel.claim_9_endogenous_penalty`).
* `proposition_9_2_printed_false`: without such a bound the first sentence of the proposition is
  false. An unlimited payment stipulated in a contract that is meant to be refused is a harsher
  punishment than the court's penalty.
* `EnforcementModel.proposition_9_2_threat`: the second sentence.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- A mechanism with messages `Msg`: a transfer, an output and a penalty for refusing to execute the
contract, for each message. -/
structure CourtMechanism (Msg : Type*) where
  /-- The transfer. -/
  t : Msg → ℝ
  /-- The output. -/
  q : Msg → ℝ
  /-- The penalty imposed by the court after a refusal. -/
  P : Msg → ℝ

namespace CourtMechanism

variable {Msg : Type*} (C : CourtMechanism Msg)

/-- The payoff of an agent with the cost `θ` who sends the message `m` and complies (`d = true`) or
refuses (`d = false`), when the court enforces with probability `p`. -/
def agent (p θ : ℝ) (m : Msg) (d : Bool) : ℝ :=
  if d then C.t m - θ * C.q m else p * (C.t m - θ * C.q m - C.P m)

/-- The principal's payoff from the same behaviour; he receives the share `τ` of the penalty. -/
def principal (S : ℝ → ℝ) (p τ : ℝ) (m : Msg) (d : Bool) : ℝ :=
  if d then S (C.q m) - C.t m else p * (S (C.q m) - C.t m + τ * C.P m)

/-- The plan "message `a θ`, compliance `d θ`" is best for both types, and the agent accepts the
mechanism ex ante. -/
def IsBestPlan (p ν θL θH : ℝ) (aL aH : Msg) (dL dH : Bool) : Prop :=
  (∀ m d, C.agent p θL m d ≤ C.agent p θL aL dL) ∧
    (∀ m d, C.agent p θH m d ≤ C.agent p θH aH dH) ∧
    0 ≤ ν * C.agent p θL aL dL + (1 - ν) * C.agent p θH aH dH

/-- A contract that the type `θ` refuses costs him at most `l/(1-p)` when the court enforces it and
imposes the penalty. -/
def BoundedLoss (p l θ : ℝ) (m : Msg) (d : Bool) : Prop :=
  d = false → -(l / (1 - p)) ≤ C.t m - θ * C.q m - C.P m

end CourtMechanism

namespace EnforcementModel

variable (E : EnforcementModel)

/-- The principal's ex ante payoff from a mechanism with a plan, including the cost
`(1-ν) c(p)` of the court. -/
def courtPayoff {Msg : Type*} (C : CourtMechanism Msg) (p τ : ℝ) (aL aH : Msg) (dL dH : Bool) : ℝ :=
  E.base.ν * C.principal E.base.S p τ aL dL +
    (1 - E.base.ν) * (C.principal E.base.S p τ aH dH - E.c p)

/-- **Proposition 9.2, first sentence** (Laffont-Martimort, p. 337), with the condition it needs.
Take any mechanism whose penalties respect (9.25), a probability `p < 1` of enforcement, and a best
plan of the agent, in which either type may refuse the contract. If the refused contracts satisfy
the bound `BoundedLoss`, there is an enforcement-proof contract with the same `p`, feasible in
program (P), that gives the principal at least as much. The new contract pays each type the expected
payoff he had and asks for the expected output. -/
theorem proposition_9_2 {Msg : Type*} (C : CourtMechanism Msg) {p τ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hτ : τ ≤ 1) (hq : ∀ m, 0 ≤ C.q m) (hP : ∀ m, 0 ≤ C.P m ∧ C.P m ≤ E.l)
    {aL aH : Msg} {dL dH : Bool}
    (hplan : C.IsBestPlan p E.base.ν E.base.θL E.base.θH aL aH dL dH)
    (hH : C.BoundedLoss p E.l E.base.θH aH dH) :
    ∃ K : EnforcedContract, E.Feasible K ∧ K.p = p ∧
      E.courtPayoff C p τ aL aH dL dH ≤ E.payoff K := by
  obtain ⟨hL', hH', hpc⟩ := hplan
  have h1p : 0 < 1 - p := by linarith
  -- the probability that the contract is executed
  set k : Bool → ℝ := fun d => if d then 1 else p with hk
  have hk0 : ∀ d, 0 ≤ k d := by intro d; cases d <;> simp [hk, hp0]
  have hk1 : ∀ d, k d ≤ 1 := by intro d; cases d <;> simp [hk, hp1.le]
  have hshift : ∀ θ θ' m d, C.agent p θ m d = C.agent p θ' m d + (θ' - θ) * (k d * C.q m) := by
    intro θ θ' m d
    cases d <;> simp only [CourtMechanism.agent, hk, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hprin : ∀ θ m d, C.principal E.base.S p τ m d ≤
      E.base.S (k d * C.q m) - θ * (k d * C.q m) - C.agent p θ m d := by
    intro θ m d
    have hS : k d * E.base.S (C.q m) ≤ E.base.S (k d * C.q m) := by
      have := E.base.surplus.concaveFn.strictConcaveOn.concaveOn.2 (Set.mem_Ici.2 (hq m))
        (Set.mem_Ici.2 le_rfl) (hk0 d) (sub_nonneg.2 (hk1 d)) (by ring)
      simpa [E.base.surplus.zero] using this
    cases d
    · simp only [CourtMechanism.agent, CourtMechanism.principal, hk, Bool.false_eq_true,
        ↓reduceIte] at hS ⊢
      have := mul_nonneg hp0 (mul_nonneg (sub_nonneg.2 hτ) (hP m).1)
      linarith
    · simp only [CourtMechanism.agent, CourtMechanism.principal, hk, ↓reduceIte] at hS ⊢
      linarith
  have hUi : -(p * E.l / (1 - p)) ≤ C.agent p E.base.θH aH dH := by
    cases dH
    · have h1 := mul_le_mul_of_nonneg_left (hH rfl) hp0
      simp only [CourtMechanism.agent, Bool.false_eq_true, ↓reduceIte]
      have e : p * E.l / (1 - p) = p * (E.l / (1 - p)) := by ring
      linarith
    · have h1 := hH' aH false
      simp only [CourtMechanism.agent, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [← neg_div, div_le_iff₀ h1p]
      nlinarith [mul_le_mul_of_nonneg_left (hP aH).2 hp0]
  refine ⟨⟨C.agent p E.base.θL aL dL, k dL * C.q aL, C.agent p E.base.θH aH dH, k dH * C.q aH, p,
    E.l⟩, ⟨mul_nonneg (hk0 _) (hq _), mul_nonneg (hk0 _) (hq _), ⟨hp0, hp1⟩, hUi, le_rfl, ?_, ?_,
      hpc⟩, rfl, ?_⟩
  · have h1 := hL' aH dH
    rw [hshift E.base.θL E.base.θH] at h1
    exact h1
  · have h1 := hH' aL dL
    rw [hshift E.base.θH E.base.θL] at h1
    simp only [BasicModel.Δθ]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hprin E.base.θL aL dL) E.base.ν_pos.le
    have h2 := mul_le_mul_of_nonneg_left (hprin E.base.θH aH dH) E.base.one_sub_ν_pos.le
    simp only [courtPayoff, payoff, WL, WH]
    linarith

/-- **Endogenous penalties, (9.24)** (Laffont-Martimort, p. 335): if the penalty is bounded by the
rent plus the assets, `P ≤ Ū + l`, the total loss is at most `l`, and the condition of
`proposition_9_2` holds. -/
theorem claim_9_endogenous_penalty {Msg : Type*} (C : CourtMechanism Msg) {p θ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) {m : Msg} {d : Bool} (h : C.P m ≤ (C.t m - θ * C.q m) + E.l) :
    C.BoundedLoss p E.l θ m d := by
  intro _
  have h1p : 0 < 1 - p := by linarith
  have h1 : E.l ≤ E.l / (1 - p) := by
    rw [le_div_iff₀ h1p]; nlinarith [E.l_pos]
  linarith

/-- **Proposition 9.2, second sentence** (Laffont-Martimort, p. 337). On the path of an optimal
enforcement-proof contract the high-cost agent complies, so the court does not intervene; and
yet, when `q̄* > 0`, the principal gets strictly more than from every self-enforcing contract. -/
theorem proposition_9_2_threat (hq : 0 < E.base.qH) : (∃ K, E.Optimal K) ∧
    ∀ K, E.Optimal K → 0 < K.p ∧ K.Ui ≥ K.p * (K.Ui - K.P) ∧ 0 ≤ K.Ue ∧ K.Ui < 0 ∧
      ∀ m, E.base.IncentiveFeasible m → E.base.payoff m < E.payoff K := by
  refine ⟨?_, fun K hK => ?_⟩
  · obtain ⟨p, -, -, h⟩ := E.exists_optimal
    exact ⟨_, h⟩
  · obtain ⟨h1, -, -, -, h2, h3, -⟩ := E.optimal_properties hq hK
    refine ⟨h1, (equation_9_22_23 hK.1.p_mem.2).2 hK.1.equation_9_23, (E.footnote_9_8 hK.1).1, h2,
      fun m hm => ?_⟩
    exact (E.base.sbMenu_optimal.2 m hm).trans_lt h3

end EnforcementModel

/-- The cost of enforcement used in the counterexample. -/
theorem quadraticEnforcement_scaled : EnforcementCost (fun p => 1 / 100 * (p ^ 2 / (1 - p) ^ 2))
    (fun p => 1 / 100 * (2 * p / (1 - p) ^ 3)) :=
  (EnforcementModel.scaleCost (sqrtEnforcement (1 / 2) 1 (by norm_num) (by norm_num) one_pos)
    (1 / 100) (by norm_num)).cost

/-- The model of the counterexample: `S(q) = 2√q`, costs `1` and `2`, `ν = 3/4`,
`c(p) = p²/(100 (1-p)²)` and assets `1/200`. -/
noncomputable def courtExample : EnforcementModel :=
  ⟨BasicModel.sqrtModel (3 / 4) (by norm_num) (by norm_num), _, _, 1 / 200,
    quadraticEnforcement_scaled, by norm_num⟩

/-- The mechanism of the counterexample. After the message `false` the contract stipulates a large
payment by the agent. -/
noncomputable def courtExampleMechanism : CourtMechanism Bool where
  t := fun m => if m then 13 / 12 else 1 / 200
  q := fun m => if m then 1 else 1 / 4
  P := fun _ => 1 / 200

/-- **Proposition 9.2 is false for exogenous penalties when a contract may stipulate any payment**
(Laffont-Martimort, p. 337). In `courtExample`, with the penalty bounded by the assets as in (9.25),
there is a mechanism in which the high-cost agent refuses his contract, so that the court enforces
it half of the time, and which gives the principal strictly more than every enforcement-proof
contract with any probability of enforcement, even if he receives no share of the penalty. -/
theorem proposition_9_2_printed_false :
    courtExampleMechanism.IsBestPlan (1 / 2) courtExample.base.ν courtExample.base.θL
        courtExample.base.θH true false true false ∧
      (∀ m, 0 ≤ courtExampleMechanism.P m ∧ courtExampleMechanism.P m ≤ courtExample.l) ∧
      ∀ K, courtExample.Feasible K → courtExample.payoff K <
        courtExample.courtPayoff courtExampleMechanism (1 / 2) 0 true false true false := by
  have hν : courtExample.base.ν = 3 / 4 := rfl
  have hL : courtExample.base.θL = 1 := rfl
  have hH : courtExample.base.θH = 2 := rfl
  have hl : courtExample.l = 1 / 200 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun K hK => ?_⟩
  · rw [hL]
    intro m d
    cases m <;> cases d <;> norm_num [CourtMechanism.agent, courtExampleMechanism]
  · rw [hH]
    intro m d
    cases m <;> cases d <;> norm_num [CourtMechanism.agent, courtExampleMechanism]
  · rw [hν, hL, hH]
    norm_num [CourtMechanism.agent, courtExampleMechanism]
  · intro m
    rw [hl]
    norm_num [courtExampleMechanism]
  · have h1 := (courtExample.enforced_bound hK).1
    have h2 := (courtExample.enforcedValue_le (p := K.p)).1
    have hqL : courtExample.base.qL = 1 :=
      sqrtSurplus.1.output_eq_of_foc one_pos (by simp [BasicModel.sqrtModel, courtExample])
    have hcV : courtExample.base.cV = 5 := by
      simp only [BasicModel.cV, BasicModel.Δθ, hν, hL, hH]; norm_num
    have hqS : courtExample.base.qSB = 1 / 25 := by
      unfold BasicModel.qSB
      rw [hcV]
      refine sqrtSurplus.1.output_eq_of_foc (by norm_num) ?_
      rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hS : ∀ q, courtExample.base.S q = 2 * √q := fun _ => rfl
    have hself : courtExample.selfValue = 4 / 5 := by
      rw [EnforcementModel.selfValue_eq, hqL, hqS, BasicModel.Δθ, hν]
      simp only [EnforcementModel.WL, EnforcementModel.WH, hS, hL, hH, Real.sqrt_one]
      rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hc : ∀ p, courtExample.c p = 1 / 100 * (p ^ 2 / (1 - p) ^ 2) := fun _ => rfl
    have hp := hK.p_mem
    have h1p : 0 < 1 - K.p := by linarith [hp.2]
    have h3 : courtExample.relief K.p - (1 - courtExample.base.ν) * courtExample.c K.p ≤
        1 / 400 := by
      have e1 : courtExample.relief K.p = 1 / 200 * (K.p / (1 - K.p)) := by
        simp only [EnforcementModel.relief, hl]; ring
      have e2 : courtExample.c K.p = 1 / 100 * (K.p / (1 - K.p)) ^ 2 := by rw [hc, div_pow]
      rw [e1, e2, hν]
      nlinarith [sq_nonneg (K.p / (1 - K.p) - 1)]
    have h4 : courtExample.courtPayoff courtExampleMechanism (1 / 2) 0 true false true false =
        12950 / 16000 := by
      have e1 : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [EnforcementModel.courtPayoff, CourtMechanism.principal, courtExampleMechanism, hS,
        hc, hν, Bool.false_eq_true, ↓reduceIte, Real.sqrt_one, e1]
      norm_num
    rw [h4]
    linarith

end Incentives.LimitsExtensions
