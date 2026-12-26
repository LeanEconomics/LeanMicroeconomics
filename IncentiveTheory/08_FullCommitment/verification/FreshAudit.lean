import IncentivesRentExtraction.OptimalContract
import IncentivesMoralHazard.Signals
import IncentivesMoralHazardConstraints.PromisedUtility
import Mathlib.Topology.Order.OrderClosed
import IncentivesMoralHazard.Quadratic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Group.FunctionSeries
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Twice-repeated adverse selection: the model

Laffont and Martimort, Section 8.2 (pp. 292-299). The basic model of Chapter 2 is played twice. The
agent learns his marginal cost of period 1, then that of period 2, which may be correlated with
the first. The principal commits to a mechanism: outputs and transfers of both periods as functions
of the messages sent so far. Nonlinear tariffs `t₁(q₁), t₂(q₁, q₂)` and direct mechanisms are
special cases. A strategy of the agent chooses the first message as a function of the first type and
the second message as a function of both types, so that every joint deviation is allowed.

* `DynModel`, `Mechanism`, `Play`, `utility`, `profit`, `Equilibrium`, `RiskAverseEquilibrium`.
* `claim_8_revelation`: the revelation principle under full commitment (pp. 290, 293, 297).
* `loss`: the loss of social value from an output, used to characterise the optima.
-/

namespace Incentives.FullCommitment

open Incentives.RentExtraction

/-- **Section 8.2** (Laffont-Martimort, pp. 292-297). The basic model of Chapter 2 repeated twice,
with discount factor `δ > 0` (possibly above one). The first cost is `θL` with probability `M.ν`;
after the first cost `i` (`true` for `θL`) the second cost is `θL` with probability `p i`. -/
structure DynModel where
  M : BasicModel
  δ : ℝ
  p : Bool → ℝ
  δ_pos : 0 < δ
  p_nonneg : ∀ i, 0 ≤ p i
  p_le_one : ∀ i, p i ≤ 1

/-- A long-term mechanism with messages in `A` at date 1 and in `B` at date 2: transfers and outputs
of each period as functions of the messages sent so far. -/
structure Mechanism (A B : Type*) where
  t1 : A → ℝ
  q1 : A → ℝ
  t2 : A → B → ℝ
  q2 : A → B → ℝ

/-- A strategy of the agent: a first message for each first type and a second message for each pair
of types. -/
structure Play (A B : Type*) where
  first : Bool → A
  second : Bool → Bool → B

/-- All outputs of the mechanism are nonnegative. -/
def Mechanism.Nonneg {A B : Type*} (c : Mechanism A B) : Prop :=
  (∀ a, 0 ≤ c.q1 a) ∧ ∀ a b, 0 ≤ c.q2 a b

namespace DynModel

variable (D : DynModel) {A B : Type*}

/-- The marginal cost of a type: `θL` for `true`, `θH` for `false`. -/
def cost (i : Bool) : ℝ := if i then D.M.θL else D.M.θH

/-- The probability of the first type. -/
def prob1 (i : Bool) : ℝ := if i then D.M.ν else 1 - D.M.ν

/-- The probability of the second type `j` after the first type `i`. -/
def prob2 (i j : Bool) : ℝ := if j then D.p i else 1 - D.p i

/-- The payoff of period 1 for type `i` who sends `a`. -/
def pay1 (c : Mechanism A B) (i : Bool) (a : A) : ℝ := c.t1 a - D.cost i * c.q1 a

/-- The payoff of period 2 for second type `j` after messages `a`, `b`. -/
def pay2 (c : Mechanism A B) (j : Bool) (a : A) (b : B) : ℝ := c.t2 a b - D.cost j * c.q2 a b

/-- The expected payoff of period 2 for first type `i` who sent `a` and sends `ρ j` at date 2. -/
def cont (c : Mechanism A B) (i : Bool) (a : A) (ρ : Bool → B) : ℝ :=
  D.p i * D.pay2 c true a (ρ true) + (1 - D.p i) * D.pay2 c false a (ρ false)

/-- The intertemporal expected utility of first type `i`. -/
def utility (c : Mechanism A B) (i : Bool) (a : A) (ρ : Bool → B) : ℝ :=
  D.pay1 c i a + D.δ * D.cont c i a ρ

/-- The strategy `σ` is optimal for the agent, among all strategies. -/
def Equilibrium (c : Mechanism A B) (σ : Play A B) : Prop :=
  ∀ i a ρ, D.utility c i a ρ ≤ D.utility c i (σ.first i) (σ.second i)

/-- Participation at the interim stage, in expected terms over the relationship: (8.3)-(8.4). -/
def Interim (c : Mechanism A B) (σ : Play A B) : Prop :=
  ∀ i, 0 ≤ D.utility c i (σ.first i) (σ.second i)

/-- Participation in every period and state: the payoffs that occur with positive probability on the
path are nonnegative, as required by the utility function (8.6) of an agent infinitely risk averse
below zero wealth. -/
def EveryPeriod (c : Mechanism A B) (σ : Play A B) : Prop :=
  (∀ i, 0 ≤ D.pay1 c i (σ.first i)) ∧
    ∀ i j, 0 < D.prob2 i j → 0 ≤ D.pay2 c j (σ.first i) (σ.second i j)

/-- The strategy `σ` is optimal for an agent with the utility function (8.6): only deviations that
give a negative payoff with probability zero are worth considering. -/
def RiskAverseEquilibrium (c : Mechanism A B) (σ : Play A B) : Prop :=
  ∀ i a ρ, 0 ≤ D.pay1 c i a → (∀ j, 0 < D.prob2 i j → 0 ≤ D.pay2 c j a (ρ j)) →
    D.utility c i a ρ ≤ D.utility c i (σ.first i) (σ.second i)

theorem Equilibrium.riskAverse {D : DynModel} {c : Mechanism A B} {σ : Play A B}
    (h : D.Equilibrium c σ) : D.RiskAverseEquilibrium c σ := fun i a ρ _ _ => h i a ρ

/-- The principal's expected discounted profit when the agent plays `σ`. -/
def profit (c : Mechanism A B) (σ : Play A B) : ℝ :=
  D.M.ν * (D.M.S (c.q1 (σ.first true)) - c.t1 (σ.first true) + D.δ *
    (D.p true * (D.M.S (c.q2 (σ.first true) (σ.second true true)) -
        c.t2 (σ.first true) (σ.second true true)) +
      (1 - D.p true) * (D.M.S (c.q2 (σ.first true) (σ.second true false)) -
        c.t2 (σ.first true) (σ.second true false)))) +
  (1 - D.M.ν) * (D.M.S (c.q1 (σ.first false)) - c.t1 (σ.first false) + D.δ *
    (D.p false * (D.M.S (c.q2 (σ.first false) (σ.second false true)) -
        c.t2 (σ.first false) (σ.second false true)) +
      (1 - D.p false) * (D.M.S (c.q2 (σ.first false) (σ.second false false)) -
        c.t2 (σ.first false) (σ.second false false))))

/-- The first-period output of first type `i` on the path. -/
def out1 (c : Mechanism A B) (σ : Play A B) (i : Bool) : ℝ := c.q1 (σ.first i)

/-- The second-period output on the path after types `i`, `j`. -/
def out2 (c : Mechanism A B) (σ : Play A B) (i j : Bool) : ℝ := c.q2 (σ.first i) (σ.second i j)

/-- The truthful strategy in a direct mechanism. -/
def truth : Play Bool Bool := ⟨id, fun _ => id⟩

/-- The direct mechanism that plays `σ` for the agent. -/
def direct (c : Mechanism A B) (σ : Play A B) : Mechanism Bool Bool where
  t1 i := c.t1 (σ.first i)
  q1 i := c.q1 (σ.first i)
  t2 i j := c.t2 (σ.first i) (σ.second i j)
  q2 i j := c.q2 (σ.first i) (σ.second i j)

/-- **The revelation principle under full commitment** (Laffont-Martimort, pp. 290, 293, 297). Any
mechanism and any optimal strategy of the agent can be replaced by a direct mechanism in which the
agent reports what he learns at each date, telling the truth is optimal, and all payoffs of the
agent and the profit are the same. The same holds for the agent of (8.6). -/
theorem claim_8_revelation {c : Mechanism A B} {σ : Play A B} :
    (D.Equilibrium c σ → D.Equilibrium (direct c σ) truth) ∧
    (D.RiskAverseEquilibrium c σ → D.RiskAverseEquilibrium (direct c σ) truth) ∧
    D.profit (direct c σ) truth = D.profit c σ ∧
    (∀ i, D.utility (direct c σ) i (truth.first i) (truth.second i) =
      D.utility c i (σ.first i) (σ.second i)) ∧
    (D.EveryPeriod (direct c σ) truth ↔ D.EveryPeriod c σ) :=
  ⟨fun h i a ρ => h i (σ.first a) fun j => σ.second a (ρ j),
    fun h i a ρ h1 h2 => h i (σ.first a) (fun j => σ.second a (ρ j)) h1 h2,
    rfl, fun _ => rfl, Iff.rfl⟩

/-- Deviations in a direct mechanism: if the second report is best answered by the truth after every
first report, only the first report has to be checked. -/
theorem equilibrium_of_truth {c : Mechanism Bool Bool}
    (h2 : ∀ j a b, D.pay2 c j a b ≤ D.pay2 c j a j)
    (h1 : ∀ i a, D.utility c i a id ≤ D.utility c i i id) : D.Equilibrium c truth := by
  intro i a ρ
  refine le_trans ?_ (h1 i a)
  have e1 := mul_le_mul_of_nonneg_left (h2 true a (ρ true)) (D.p_nonneg i)
  have e2 := mul_le_mul_of_nonneg_left (h2 false a (ρ false)) (sub_nonneg.2 (D.p_le_one i))
  have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) D.δ_pos.le
  simp only [utility, cont, id]
  linarith

/-- The loss of social value `S(q) - k q` from producing `q` instead of the best output. -/
noncomputable def loss (k q : ℝ) : ℝ :=
  (D.M.S (output D.M.S k) - k * output D.M.S k) - (D.M.S q - k * q)

variable {D}

theorem loss_nonneg {k q : ℝ} (hk : D.M.θL ≤ k) (hq : 0 ≤ q) : 0 ≤ D.loss k q :=
  sub_nonneg.2 ((D.M.surplus.output_spec (D.M.attain_of_le hk)).2 q hq)

theorem loss_eq_zero {k q : ℝ} (hk : D.M.θL ≤ k) (hq : 0 ≤ q) :
    D.loss k q = 0 ↔ q = output D.M.S k := by
  constructor
  · intro h
    by_contra hne
    have := (D.M.surplus.net k).max_strict (D.M.surplus.output_spec (D.M.attain_of_le hk)) hq hne
    simp only [loss] at h; linarith
  · rintro rfl; simp [loss]

end DynModel

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Perfectly correlated types

Laffont and Martimort, Section 8.2.1 (pp. 293-295). The type is the same in both periods.

* `proposition_8_1`: no mechanism, however it uses the history, earns more than twice the static
  optimum (`1 + δ` times), and the mechanisms that reach this value are characterised.
* `proposition_8_1_attained`, `claim_8_repeated_tariff`: the static contract repeated twice reaches
  it, as a direct mechanism and as a nonlinear tariff `t₁(q₁), t₂(q₁, q₂)`.
* `equation_8_1_8_2`: the incentive constraints (8.1)-(8.2).
* `claim_8_rent_timing`: Remark 1, the timing of the rents is not determined.
* `claim_8_remark_2`, `claim_8_remark_2_printed_false`: Remark 2. With participation in every
  period the outputs are the same. The inefficient type's rents are then determined, but, against
  the text, those of the efficient type are not.
* `claim_8_commitment`: the contract is not sequentially optimal, and undoing it would destroy
  incentives.
-/

namespace Incentives.FullCommitment

open Incentives.RentExtraction

/-- **Section 8.2.1** (Laffont-Martimort, p. 293): the second cost equals the first one. -/
def perfect (M : BasicModel) (δ : ℝ) (hδ : 0 < δ) : DynModel :=
  ⟨M, δ, fun i => if i then 1 else 0, hδ, fun i => by cases i <;> simp,
    fun i => by cases i <;> simp⟩

namespace DynModel

variable {A B : Type*} {M : BasicModel} {δ : ℝ} {hδ : 0 < δ}

@[simp] theorem perfect_cost_true : (perfect M δ hδ).cost true = M.θL := rfl
@[simp] theorem perfect_cost_false : (perfect M δ hδ).cost false = M.θH := rfl
@[simp] theorem perfect_M : (perfect M δ hδ).M = M := rfl
@[simp] theorem perfect_δ : (perfect M δ hδ).δ = δ := rfl
@[simp] theorem perfect_p_true : (perfect M δ hδ).p true = 1 := rfl
@[simp] theorem perfect_p_false : (perfect M δ hδ).p false = 0 := rfl

/-- With perfect correlation the payoff of type `i` from `a`, `b` is
`t₁ - θ q₁ + δ (t₂ - θ q₂)` (p. 293). -/
theorem perfect_utility (c : Mechanism A B) (i : Bool) (a : A) (ρ : Bool → B) :
    (perfect M δ hδ).utility c i a ρ =
      (perfect M δ hδ).pay1 c i a + δ * (perfect M δ hδ).pay2 c i a (ρ i) := by
  cases i <;> simp [utility, cont, perfect]

/-- **(8.1)-(8.2)** (Laffont-Martimort, p. 294). In a direct mechanism that does not use the second
report, truth-telling is optimal iff the rents satisfy the two printed constraints. -/
theorem equation_8_1_8_2 (t1 q1 t2 q2 : Bool → ℝ) :
    (perfect M δ hδ).Equilibrium (⟨t1, q1, fun i _ => t2 i, fun i _ => q2 i⟩ : Mechanism Bool Bool)
        truth ↔
      (t1 false - M.θH * q1 false + δ * (t2 false - M.θH * q2 false)) +
          M.Δθ * (q1 false + δ * q2 false) ≤
        t1 true - M.θL * q1 true + δ * (t2 true - M.θL * q2 true) ∧
      (t1 true - M.θL * q1 true + δ * (t2 true - M.θL * q2 true)) -
          M.Δθ * (q1 true + δ * q2 true) ≤
        t1 false - M.θH * q1 false + δ * (t2 false - M.θH * q2 false) := by
  constructor
  · intro h
    have h1 := h true false id
    have h2 := h false true id
    simp only [perfect_utility, pay1, pay2, perfect_cost_true, perfect_cost_false,
      truth, id] at h1 h2
    unfold BasicModel.Δθ
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ i a ρ
    unfold BasicModel.Δθ at h1 h2
    simp only [perfect_utility, pay1, pay2, truth, id]
    cases i <;> cases a <;> simp only [perfect_cost_true, perfect_cost_false] <;>
      linarith

variable (M δ) in
/-- `(1 + δ)` times the value of the optimal static contract (Proposition 2.1). -/
noncomputable def value81 : ℝ :=
  (1 + δ) * (M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB))

/-- The value is `1 + δ` times the payoff of the static optimum of Chapter 2. -/
theorem value81_eq {m : Menu ℝ} (hm : M.Optimal m) : value81 M δ = (1 + δ) * M.payoff m := by
  rw [BasicModel.proposition_2_1_optimal_iff.1 hm, BasicModel.equation_2_19]
  have := M.one_sub_ν_pos.ne'
  simp only [value81, BasicModel.sbMenu, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- The profit falls short of the static value by losses of social value and slacks. -/
theorem perfect_profit (c : Mechanism A B) (σ : Play A B) :
    value81 M δ - (perfect M δ hδ).profit c σ =
      M.ν * ((perfect M δ hδ).loss M.θL (out1 c σ true) +
        δ * (perfect M δ hδ).loss M.θL (out2 c σ true true)) +
      (1 - M.ν) * ((perfect M δ hδ).loss M.cV (out1 c σ false) +
        δ * (perfect M δ hδ).loss M.cV (out2 c σ false false)) +
      M.ν * ((perfect M δ hδ).utility c true (σ.first true) (σ.second true) -
        (perfect M δ hδ).utility c true (σ.first false) fun _ => σ.second false false) +
      (perfect M δ hδ).utility c false (σ.first false) (σ.second false) := by
  have := M.one_sub_ν_pos.ne'
  simp only [perfect_utility, value81, profit, loss, pay1, pay2, perfect_cost_true,
    perfect_cost_false, perfect_M, perfect_δ, perfect_p_true, perfect_p_false, out1, out2,
    BasicModel.qL, BasicModel.qSB, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- **Proposition 8.1** (Laffont-Martimort, pp. 294-295), against **all** long-term mechanisms. With
perfectly correlated types no mechanism with nonnegative outputs that the agent accepts gives more
than `1 + δ` times the static optimum. It gives exactly that iff the efficient type produces `qL`
in both periods, the inefficient type `qSB` in both periods, the efficient type is indifferent to
mimicking, that is, has the rent `Δθ (1 + δ) qSB`, and the inefficient type has no rent. -/
theorem proposition_8_1 {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : (perfect M δ hδ).Equilibrium c σ) (hp : (perfect M δ hδ).Interim c σ) :
    (perfect M δ hδ).profit c σ ≤ value81 M δ ∧
    ((perfect M δ hδ).profit c σ = value81 M δ ↔
      (out1 c σ true = M.qL ∧ out2 c σ true true = M.qL) ∧
      (out1 c σ false = M.qSB ∧ out2 c σ false false = M.qSB) ∧
      (perfect M δ hδ).utility c true (σ.first true) (σ.second true) =
        M.Δθ * ((1 + δ) * M.qSB) ∧
      (perfect M δ hδ).utility c false (σ.first false) (σ.second false) = 0) := by
  set D := perfect M δ hδ with hD
  have hcV : M.θL ≤ M.cV := (M.θ_lt.trans M.θH_lt_cV).le
  have n1 : 0 ≤ D.loss M.θL (out1 c σ true) := loss_nonneg le_rfl (hc.1 _)
  have n2 : 0 ≤ D.loss M.θL (out2 c σ true true) := loss_nonneg le_rfl (hc.2 _ _)
  have n3 : 0 ≤ D.loss M.cV (out1 c σ false) := loss_nonneg hcV (hc.1 _)
  have n4 : 0 ≤ D.loss M.cV (out2 c σ false false) := loss_nonneg hcV (hc.2 _ _)
  have e1 : D.loss M.θL (out1 c σ true) = 0 ↔ out1 c σ true = M.qL := loss_eq_zero le_rfl (hc.1 _)
  have e2 : D.loss M.θL (out2 c σ true true) = 0 ↔ out2 c σ true true = M.qL :=
    loss_eq_zero le_rfl (hc.2 _ _)
  have e3 : D.loss M.cV (out1 c σ false) = 0 ↔ out1 c σ false = M.qSB :=
    loss_eq_zero hcV (hc.1 _)
  have e4 : D.loss M.cV (out2 c σ false false) = 0 ↔ out2 c σ false false = M.qSB :=
    loss_eq_zero hcV (hc.2 _ _)
  have h0 := he true (σ.first false) fun _ => σ.second false false
  have hH := hp false
  have hid := perfect_profit (M := M) (hδ := hδ) c σ
  rw [← hD] at hid
  -- the payoff from mimicking
  have hm : (D.utility c true (σ.first false) fun _ => σ.second false false) =
      D.utility c false (σ.first false) (σ.second false) +
        M.Δθ * (out1 c σ false + δ * out2 c σ false false) := by
    simp only [hD, perfect_utility, pay1, pay2, perfect_cost_true, perfect_cost_false, out1, out2,
      BasicModel.Δθ]
    ring
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  set s := D.utility c true (σ.first true) (σ.second true) with hs
  set u := D.utility c false (σ.first false) (σ.second false) with hu
  rw [hm] at hid h0
  set l1 := D.loss M.θL (out1 c σ true)
  set l2 := D.loss M.θL (out2 c σ true true)
  set l3 := D.loss M.cV (out1 c σ false)
  set l4 := D.loss M.cV (out2 c σ false false)
  have t1 := mul_nonneg hν.le (add_nonneg n1 (mul_nonneg hδ.le n2))
  have t2 := mul_nonneg hν'.le (add_nonneg n3 (mul_nonneg hδ.le n4))
  have t3 := mul_nonneg hν.le (sub_nonneg.2 h0)
  refine ⟨by linarith, ⟨fun h => ?_, ?_⟩⟩
  · have z1 : l1 + δ * l2 = 0 := by
      have : M.ν * (l1 + δ * l2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hν.ne'
    have z2 : l3 + δ * l4 = 0 := by
      have : (1 - M.ν) * (l3 + δ * l4) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hν'.ne'
    have z3 : s - (u + M.Δθ * (out1 c σ false + δ * out2 c σ false false)) = 0 := by
      have : M.ν * (s - (u + M.Δθ * (out1 c σ false + δ * out2 c σ false false))) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left hν.ne'
    have z4 : u = 0 := by linarith
    have k2 := mul_nonneg hδ.le n2
    have k4 := mul_nonneg hδ.le n4
    have w2 : l2 = 0 := (mul_eq_zero.1 (by linarith : δ * l2 = 0)).resolve_left hδ.ne'
    have w4 : l4 = 0 := (mul_eq_zero.1 (by linarith : δ * l4 = 0)).resolve_left hδ.ne'
    have o3 := e3.1 (by linarith)
    have o4 := e4.1 w4
    refine ⟨⟨e1.1 (by linarith), e2.1 w2⟩, ⟨o3, o4⟩, ?_, z4⟩
    rw [z4, o3, o4] at z3; linarith
  · rintro ⟨⟨o1, o2⟩, ⟨o3, o4⟩, o5, o6⟩
    have : value81 M δ - D.profit c σ = 0 := by
      rw [hid, e1.2 o1, e2.2 o2, e3.2 o3, e4.2 o4, o5, o6, o3, o4]; ring
    linarith

variable (M) in
/-- The direct mechanism that repeats the static optimal menu, with the efficient type's rent
`x` in period 1 and `y` in period 2. -/
noncomputable def repeated (x y : ℝ) : Mechanism Bool Bool where
  t1 i := if i then M.θL * M.qL + x else M.θH * M.qSB
  q1 i := if i then M.qL else M.qSB
  t2 i _ := if i then M.θL * M.qL + y else M.θH * M.qSB
  q2 i _ := if i then M.qL else M.qSB

theorem repeated_nonneg (x y : ℝ) : (repeated M x y).Nonneg := by
  refine ⟨fun a => ?_, fun a b => ?_⟩ <;> cases a <;>
    simp [repeated, M.qL_nonneg, M.qSB_nonneg]

/-- Any split `x + δ y = Δθ (1 + δ) qSB` of the efficient type's rent over the periods gives an
optimal contract. -/
theorem repeated_optimal {x y : ℝ} (hxy : x + δ * y = M.Δθ * ((1 + δ) * M.qSB)) :
    (perfect M δ hδ).Equilibrium (repeated M x y) truth ∧
      (perfect M δ hδ).Interim (repeated M x y) truth ∧
      (perfect M δ hδ).profit (repeated M x y) truth = value81 M δ := by
  have hord : M.qSB ≤ M.qL := M.qSB_lt_qL.1
  have hΔ := M.Δθ_pos
  have he : (perfect M δ hδ).Equilibrium (repeated M x y) truth := by
    refine (equation_8_1_8_2 (fun i => if i then M.θL * M.qL + x else M.θH * M.qSB)
      (fun i => if i then M.qL else M.qSB) (fun i => if i then M.θL * M.qL + y else M.θH * M.qSB)
      (fun i => if i then M.qL else M.qSB)).2 ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    have := mul_nonneg hΔ.le (mul_nonneg (by linarith : 0 ≤ 1 + δ) (sub_nonneg.2 hord))
    constructor <;> nlinarith
  have hu : ∀ i, (perfect M δ hδ).utility (repeated M x y) i (truth.first i) (truth.second i) =
      if i then M.Δθ * ((1 + δ) * M.qSB) else 0 := by
    intro i
    cases i <;> simp only [perfect_utility, pay1, pay2, truth, id, repeated,
      perfect_cost_true, perfect_cost_false, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hi : (perfect M δ hδ).Interim (repeated M x y) truth := by
    intro i
    rw [hu i]
    cases i
    · simp
    · simp only [ite_true]
      exact mul_nonneg hΔ.le (mul_nonneg (by linarith) M.qSB_nonneg)
  refine ⟨he, hi, ((proposition_8_1 (repeated_nonneg x y) he hi).2).2 ?_⟩
  refine ⟨by simp [out1, out2, repeated, truth], by simp [out1, out2, repeated, truth], ?_, ?_⟩
  · simpa using hu true
  · simpa using hu false

/-- **Proposition 8.1** (Laffont-Martimort, p. 294), existence: the optimal static contract of
Proposition 2.1 repeated in each period is accepted, truthful and optimal. -/
theorem proposition_8_1_attained :
    (perfect M δ hδ).Equilibrium (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth ∧
      (perfect M δ hδ).Interim (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth ∧
      (perfect M δ hδ).profit (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth = value81 M δ ∧
      (∀ i j, (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)).t1 i =
          (if i then M.sbMenu.te else M.sbMenu.ti) ∧
        (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)).t2 i j =
          (if i then M.sbMenu.te else M.sbMenu.ti)) := by
  obtain ⟨h1, h2, h3⟩ := repeated_optimal (M := M) (hδ := hδ) (x := M.Δθ * M.qSB)
    (y := M.Δθ * M.qSB) (by ring)
  exact ⟨h1, h2, h3, fun i j => ⟨rfl, rfl⟩⟩

/-- **(8.5)** (Laffont-Martimort, p. 295): at a positive output the common output of both periods
solves `S'(q) = θH + ν/(1 - ν) Δθ`, and it is below the first best. -/
theorem equation_8_5 (h : 0 < M.qSB) :
    M.S' M.qSB = M.θH + M.ν / (1 - M.ν) * M.Δθ ∧ M.qSB < M.qH ∧ M.S' M.qL = M.θL := by
  have h2 : 0 < M.qH := h.trans_le BasicModel.claim_2_downward.1
  have h3 : 0 < M.qL := h.trans_le BasicModel.qSB_lt_qL.1
  exact ⟨BasicModel.equation_2_28 h, BasicModel.claim_2_downward.2 h2,
    (BasicModel.equation_2_4 h3).1 rfl⟩

variable (M) in
open Classical in
/-- The static nonlinear tariff: the transfers of the optimal menu at its two outputs and no
payment for any other output. -/
noncomputable def tariff (q : ℝ) : ℝ :=
  if q = M.qL then M.sbMenu.te else if q = M.qSB then M.sbMenu.ti else 0

/-- Facing the static tariff each type's best output is the one intended for it. -/
theorem tariff_best {q : ℝ} (hq : 0 ≤ q) :
    tariff M q - M.θL * q ≤ tariff M M.qL - M.θL * M.qL ∧
      tariff M q - M.θH * q ≤ tariff M M.qSB - M.θH * M.qSB ∧
      tariff M M.qL = M.sbMenu.te ∧ tariff M M.qSB = M.sbMenu.ti := by
  have hΔ := M.Δθ_pos
  have hs := M.qSB_nonneg
  have hL := M.qL_nonneg
  have k := mul_nonneg hΔ.le hs
  have o := mul_nonneg hΔ.le (sub_nonneg.2 M.qSB_lt_qL.1)
  have e1 : tariff M M.qL = M.sbMenu.te := by simp [tariff]
  have e2 : tariff M M.qSB = M.sbMenu.ti := by
    by_cases h : M.qSB = M.qL
    · have h0 : M.qL = 0 := by
        by_contra hne
        exact (M.qSB_lt_qL.2 (lt_of_le_of_ne hL (Ne.symm hne))).ne h
      rw [h, e1]; simp [BasicModel.sbMenu, h, h0]
    · simp [tariff, h]
  refine ⟨?_, ?_, e1, e2⟩
  · rw [e1]
    unfold tariff
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]; simp only [BasicModel.sbMenu, BasicModel.Δθ] at *; linarith
    · have := mul_nonneg M.θL_pos.le hq
      simp only [BasicModel.sbMenu]; linarith
  · rw [e2]
    unfold tariff
    split_ifs with h1 h2
    · rw [h1]; simp only [BasicModel.sbMenu, BasicModel.Δθ] at *; linarith
    · rw [h2]
    · have := mul_nonneg M.θH_pos.le hq
      simp only [BasicModel.sbMenu]; linarith

/-- **The nonlinear tariffs of p. 293** (Laffont-Martimort). The optimum is also reached when the
principal offers the same static tariff in each period and the agent chooses any nonnegative
outputs `q₁` and `q₂`: messages are outputs. -/
theorem claim_8_repeated_tariff :
    ∃ (c : Mechanism {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q})
      (σ : Play {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q}),
      (∀ a b, c.q1 a = a ∧ c.q2 a b = b ∧ c.t1 a = tariff M a ∧ c.t2 a b = tariff M b) ∧
      (perfect M δ hδ).Equilibrium c σ ∧ (perfect M δ hδ).Interim c σ ∧
      (perfect M δ hδ).profit c σ = value81 M δ := by
  set c : Mechanism {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q} :=
    ⟨fun a => tariff M a, fun a => a, fun _ b => tariff M b, fun _ b => b⟩ with hc
  set qq : Bool → {q : ℝ // 0 ≤ q} := fun i =>
    if i then ⟨M.qL, M.qL_nonneg⟩ else ⟨M.qSB, M.qSB_nonneg⟩ with hqq
  set σ : Play {q : ℝ // 0 ≤ q} {q : ℝ // 0 ≤ q} := ⟨qq, fun i _ => qq i⟩ with hσ
  obtain ⟨-, -, e1, e2⟩ := tariff_best (M := M) M.qL_nonneg
  have he : (perfect M δ hδ).Equilibrium c σ := by
    intro i a ρ
    have k1 := tariff_best (M := M) a.2
    have k2 := tariff_best (M := M) (ρ i).2
    simp only [perfect_utility, pay1, pay2, hc, hσ, hqq]
    cases i <;> simp only [perfect_cost_true, perfect_cost_false]
    · exact add_le_add k1.2.1 (mul_le_mul_of_nonneg_left k2.2.1 hδ.le)
    · exact add_le_add k1.1 (mul_le_mul_of_nonneg_left k2.1 hδ.le)
  have hu : ∀ i, (perfect M δ hδ).utility c i (σ.first i) (σ.second i) =
      if i then M.Δθ * ((1 + δ) * M.qSB) else 0 := by
    intro i
    cases i <;> simp only [perfect_utility, pay1, pay2, hc, hσ, hqq,
      perfect_cost_true, perfect_cost_false, Bool.false_eq_true, ↓reduceIte, e1, e2,
      BasicModel.sbMenu] <;> ring
  have hi : (perfect M δ hδ).Interim c σ := by
    intro i
    rw [hu i]
    cases i
    · simp
    · simp only [ite_true]
      exact mul_nonneg M.Δθ_pos.le (mul_nonneg (by linarith) M.qSB_nonneg)
  refine ⟨c, σ, fun a b => ⟨rfl, rfl, rfl, rfl⟩, he, hi, ?_⟩
  refine ((proposition_8_1 ⟨fun a => a.2, fun _ b => b.2⟩ he hi).2).2
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · simpa using hu true
  · simpa using hu false

/-- **Remark 1** (Laffont-Martimort, p. 295): the intertemporal distribution of the rents is not
determined. For every number `x` there is an optimal contract that gives the efficient type the
rent `x` in period 1. -/
theorem claim_8_rent_timing (x : ℝ) : ∃ c : Mechanism Bool Bool, c.Nonneg ∧
    (perfect M δ hδ).Equilibrium c truth ∧ (perfect M δ hδ).Interim c truth ∧
    (perfect M δ hδ).profit c truth = value81 M δ ∧ (perfect M δ hδ).pay1 c true true = x := by
  obtain ⟨h1, h2, h3⟩ := repeated_optimal (M := M) (hδ := hδ) (x := x)
    (y := (M.Δθ * ((1 + δ) * M.qSB) - x) / δ) (by field_simp; ring)
  exact ⟨_, repeated_nonneg _ _, h1, h2, h3, by simp [pay1, repeated]⟩

/-- **Remark 2** (Laffont-Martimort, p. 295), corrected. When the agent's payoff must be nonnegative
in each period, the value and the outputs are those of Proposition 8.1. An accepted contract is
optimal iff its outputs are those of Proposition 8.1, the inefficient type gets zero in **each**
period, and the efficient type's payoffs `U₁`, `U₂` satisfy `U₁ + δ U₂ = Δθ (1 + δ) qSB`. Only this
sum is determined for the efficient type. -/
theorem claim_8_remark_2 {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : (perfect M δ hδ).Equilibrium c σ) (hp : (perfect M δ hδ).EveryPeriod c σ) :
    (perfect M δ hδ).profit c σ ≤ value81 M δ ∧
    ((perfect M δ hδ).profit c σ = value81 M δ ↔
      (out1 c σ true = M.qL ∧ out2 c σ true true = M.qL) ∧
      (out1 c σ false = M.qSB ∧ out2 c σ false false = M.qSB) ∧
      (perfect M δ hδ).pay1 c true (σ.first true) +
          δ * (perfect M δ hδ).pay2 c true (σ.first true) (σ.second true true) =
        M.Δθ * ((1 + δ) * M.qSB) ∧
      (perfect M δ hδ).pay1 c false (σ.first false) = 0 ∧
      (perfect M δ hδ).pay2 c false (σ.first false) (σ.second false false) = 0) := by
  have hi : (perfect M δ hδ).Interim c σ := fun i => by
    rw [perfect_utility]
    exact add_nonneg (hp.1 i) (mul_nonneg hδ.le (hp.2 i i (by cases i <;> simp [prob2])))
  obtain ⟨h1, h2⟩ := proposition_8_1 hc he hi
  refine ⟨h1, h2.trans ?_⟩
  rw [perfect_utility, perfect_utility]
  have a1 := hp.1 false
  have a2 := hp.2 false false (by simp [prob2])
  have a3 := mul_nonneg hδ.le a2
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    exact ⟨by linarith, (mul_eq_zero.1 (by linarith :
      δ * (perfect M δ hδ).pay2 c false (σ.first false) (σ.second false false) = 0)).resolve_left
      hδ.ne'⟩
  · rintro ⟨h, h'⟩; rw [h, h']; ring

/-- A split of the efficient type's rent with nonnegative parts gives nonnegative payoffs in every
period. -/
theorem repeated_everyPeriod {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (perfect M δ hδ).EveryPeriod (repeated M x y) truth := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · cases i <;> simp [pay1, repeated, truth, hx]
  · cases i <;> cases j <;> simp [prob2] at h <;> simp [pay2, repeated, truth, hy]

/-- The contract of Remark 2: the rent `Δθ qSB` in each period for the efficient type and
nothing for the inefficient type is optimal and never gives the agent a negative payoff. -/
theorem claim_8_remark_2_attained :
    (perfect M δ hδ).EveryPeriod (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) truth ∧
      (∀ i, (perfect M δ hδ).pay1 (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) i i =
        if i then M.Δθ * M.qSB else 0) ∧
      ∀ i, (perfect M δ hδ).pay2 (repeated M (M.Δθ * M.qSB) (M.Δθ * M.qSB)) i i i =
        if i then M.Δθ * M.qSB else 0 := by
  have h := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  refine ⟨repeated_everyPeriod h h, fun i => ?_, fun i => ?_⟩ <;> cases i <;>
    simp [pay1, pay2, repeated]

/-- **Remark 2 as printed is false** (Laffont-Martimort, p. 295): the text says that with
participation in each period the distribution of the rents over time is completely determined, with
`Δθ qSB` for the efficient type in each period. Paying the whole rent in period 1 is accepted in
every period, truthful and optimal too. -/
theorem claim_8_remark_2_printed_false (h : 0 < M.qSB) :
    ∃ c : Mechanism Bool Bool, c.Nonneg ∧ (perfect M δ hδ).Equilibrium c truth ∧
      (perfect M δ hδ).EveryPeriod c truth ∧
      (perfect M δ hδ).profit c truth = value81 M δ ∧
      (perfect M δ hδ).pay1 c true true ≠ M.Δθ * M.qSB := by
  have k := mul_pos M.Δθ_pos h
  obtain ⟨h1, -, h3⟩ := repeated_optimal (M := M) (hδ := hδ) (x := M.Δθ * ((1 + δ) * M.qSB))
    (y := 0) (by ring)
  refine ⟨_, repeated_nonneg _ _, h1, repeated_everyPeriod ?_ le_rfl, h3, ?_⟩
  · exact mul_nonneg M.Δθ_pos.le (mul_nonneg (by linarith) h.le)
  · have e : (perfect M δ hδ).pay1 (repeated M (M.Δθ * ((1 + δ) * M.qSB)) 0) true true =
        M.Δθ * ((1 + δ) * M.qSB) := by simp [pay1, repeated]
    rw [e]
    intro h'
    have := mul_pos hδ k
    nlinarith

include hδ in
/-- **The role of commitment** (Laffont-Martimort, p. 295). After an inefficient type's first period
both parties know the type. Moving to the first-best output `qH` at a transfer that leaves the
agent indifferent would raise the principal's profit of period 2, so the optimal contract is not
sequentially optimal. But a contract that will be revised in this way gives the efficient type
strictly more than his rent for pretending to be inefficient, so it is not incentive compatible
at the rents of Proposition 8.1. -/
theorem claim_8_commitment (h : 0 < M.qH) :
    M.S M.qSB - M.θH * M.qSB < M.S M.qH - M.θH * M.qH ∧
      M.Δθ * ((1 + δ) * M.qSB) < M.Δθ * (M.qSB + δ * M.qH) := by
  have h1 := BasicModel.claim_2_renegotiation h
  have h2 := BasicModel.claim_2_downward.2 h
  refine ⟨h1.1, mul_lt_mul_of_pos_left ?_ M.Δθ_pos⟩
  have := mul_lt_mul_of_pos_left h2 hδ
  linarith

/-- A concrete instance: `S(q) = 2√q`, costs 1 and 2, `ν = 1/2`, `δ = 1`. The outputs are positive:
`qL = 1` and `qSB = 1/9`. -/
theorem perfect_instance : ∃ M : BasicModel, 0 < M.qSB ∧ M.qL = 1 ∧ M.qSB = 1 / 9 := by
  refine ⟨BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num), ?_⟩
  have h1 := (sqrtSurplus.1).output_eq_of_foc (sqrtSurplus_output (c := 1) one_pos).1
    (sqrtSurplus_output one_pos).2
  have h2 := (sqrtSurplus.1).output_eq_of_foc (sqrtSurplus_output (c := 3) (by norm_num)).1
    (sqrtSurplus_output (by norm_num)).2
  have e : (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)).qSB = 1 / 9 := by
    have : (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)).cV = 3 := by
      norm_num [BasicModel.cV, BasicModel.Δθ, BasicModel.sqrtModel]
    unfold BasicModel.qSB
    rw [this]
    exact h2.trans (by norm_num)
  exact ⟨by rw [e]; norm_num, h1.trans (by norm_num), e⟩

end DynModel

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Independent types

Laffont and Martimort, Section 8.2.2 (pp. 296-297). The costs of the two periods are independent
and the risk-neutral agent accepts the contract when he knows the first one.

* `claim_8_independent`: against all long-term mechanisms, period 1 has the outputs of interim
  contracting (`qL`, `qSB`) and period 2 those of ex ante contracting, the first best (`qL`, `qH`).
  The expected rent is `ν Δθ qSB`.
* `claim_8_independent_attained`: the optimum exists, also when the agent may leave before period 2
  if the continuation gives him a negative expected payoff (the Remark on p. 296).
-/

namespace Incentives.FullCommitment

open Incentives.RentExtraction

namespace DynModel

variable {A B : Type*} {D : DynModel}

theorem cost_true (D : DynModel) : D.cost true = D.M.θL := rfl

theorem cost_false (D : DynModel) : D.cost false = D.M.θH := rfl

variable (D) in
/-- The value of the optimal contract with independent types: interim contracting in period 1 and
ex ante contracting in period 2. -/
noncomputable def valueIndep : ℝ :=
  D.M.ν * (D.M.S D.M.qL - D.M.θL * D.M.qL) + (1 - D.M.ν) * (D.M.S D.M.qSB - D.M.cV * D.M.qSB) +
    D.δ * (D.p true * (D.M.S D.M.qL - D.M.θL * D.M.qL) +
      (1 - D.p true) * (D.M.S D.M.qH - D.M.θH * D.M.qH))

/-- The profit falls short of the value by losses of social value and slacks. -/
theorem independent_profit (hind : D.p false = D.p true) (c : Mechanism A B) (σ : Play A B) :
    D.valueIndep - D.profit c σ =
      D.M.ν * D.loss D.M.θL (out1 c σ true) + (1 - D.M.ν) * D.loss D.M.cV (out1 c σ false) +
      D.δ * (D.M.ν * (D.p true * D.loss D.M.θL (out2 c σ true true) +
          (1 - D.p true) * D.loss D.M.θH (out2 c σ true false)) +
        (1 - D.M.ν) * (D.p true * D.loss D.M.θL (out2 c σ false true) +
          (1 - D.p true) * D.loss D.M.θH (out2 c σ false false))) +
      D.M.ν * (D.utility c true (σ.first true) (σ.second true) -
        D.utility c true (σ.first false) (σ.second false)) +
      D.utility c false (σ.first false) (σ.second false) := by
  have := D.M.one_sub_ν_pos.ne'
  simp only [valueIndep, utility, cont, profit, loss, pay1, pay2, cost_true, cost_false, hind, out1,
    out2, BasicModel.qL, BasicModel.qH, BasicModel.qSB, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- A product of nonnegative factors vanishes; the factor vanishes if the weight is positive. -/
theorem weight_zero {w x : ℝ} (h : w * x = 0) (hw : 0 < w) : x = 0 :=
  (mul_eq_zero.1 h).resolve_left hw.ne'

/-- **Section 8.2.2** (Laffont-Martimort, p. 296), against **all** long-term mechanisms. With
independent types no mechanism with nonnegative outputs that the agent accepts at the interim stage
earns more than `valueIndep`. It earns that iff period 1 has the outputs `qL` and `qSB` of the
static interim contract, period 2 has the first-best outputs `qL` and `qH` after either first type
(where they have positive probability), the efficient first type has the expected rent `Δθ qSB` and
the inefficient first type none. The expected rent is then `ν Δθ qSB`. -/
theorem claim_8_independent (hind : D.p false = D.p true) {c : Mechanism A B} {σ : Play A B}
    (hc : c.Nonneg) (he : D.Equilibrium c σ) (hp : D.Interim c σ) :
    D.profit c σ ≤ D.valueIndep ∧
    (D.profit c σ = D.valueIndep ↔
      (out1 c σ true = D.M.qL ∧ out1 c σ false = D.M.qSB) ∧
      (0 < D.p true → ∀ i, out2 c σ i true = D.M.qL) ∧
      (D.p true < 1 → ∀ i, out2 c σ i false = D.M.qH) ∧
      D.utility c true (σ.first true) (σ.second true) = D.M.Δθ * D.M.qSB ∧
      D.utility c false (σ.first false) (σ.second false) = 0) := by
  have hcV : D.M.θL ≤ D.M.cV := (D.M.θ_lt.trans D.M.θH_lt_cV).le
  have hH : D.M.θL ≤ D.M.θH := D.M.θ_lt.le
  have hid := independent_profit hind c σ
  have h0 := he true (σ.first false) (σ.second false)
  have hF := hp false
  have hm : D.utility c true (σ.first false) (σ.second false) =
      D.utility c false (σ.first false) (σ.second false) + D.M.Δθ * out1 c σ false := by
    simp only [utility, cont, pay1, pay2, cost_true, cost_false, hind, out1, BasicModel.Δθ]
    ring
  rw [hm] at hid h0
  have hν := D.M.ν_pos
  have hν' := D.M.one_sub_ν_pos
  have hδ := D.δ_pos
  have p0 := D.p_nonneg true
  have p1 := sub_nonneg.2 (D.p_le_one true)
  have n1 : 0 ≤ D.loss D.M.θL (out1 c σ true) := loss_nonneg le_rfl (hc.1 _)
  have n2 : 0 ≤ D.loss D.M.cV (out1 c σ false) := loss_nonneg hcV (hc.1 _)
  have m1 : ∀ i, 0 ≤ D.loss D.M.θL (out2 c σ i true) := fun i => loss_nonneg le_rfl (hc.2 _ _)
  have m2 : ∀ i, 0 ≤ D.loss D.M.θH (out2 c σ i false) := fun i => loss_nonneg hH (hc.2 _ _)
  have e1 : ∀ i, D.loss D.M.θL (out2 c σ i true) = 0 ↔ out2 c σ i true = D.M.qL := fun i =>
    loss_eq_zero le_rfl (hc.2 _ _)
  have e2 : ∀ i, D.loss D.M.θH (out2 c σ i false) = 0 ↔ out2 c σ i false = D.M.qH := fun i =>
    loss_eq_zero hH (hc.2 _ _)
  have t1 := mul_nonneg hν.le n1
  have t2 := mul_nonneg hν'.le n2
  have a1 := mul_nonneg p0 (m1 true)
  have a2 := mul_nonneg p1 (m2 true)
  have a3 := mul_nonneg p0 (m1 false)
  have a4 := mul_nonneg p1 (m2 false)
  have t3 := mul_nonneg hδ.le (add_nonneg (mul_nonneg hν.le (add_nonneg a1 a2))
    (mul_nonneg hν'.le (add_nonneg a3 a4)))
  have t4 := mul_nonneg hν.le (sub_nonneg.2 h0)
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have z1 := weight_zero (by linarith) hν (x := D.loss D.M.θL (out1 c σ true))
    have z2 := weight_zero (by linarith) hν' (x := D.loss D.M.cV (out1 c σ false))
    have z3 := weight_zero (le_antisymm (by linarith) t3) hδ
    have z4 := weight_zero (le_antisymm (by linarith) t4) hν
    have b1 := mul_nonneg hν.le (add_nonneg a1 a2)
    have b2 := mul_nonneg hν'.le (add_nonneg a3 a4)
    have y1 := weight_zero (le_antisymm (by linarith) b1) hν
    have y2 := weight_zero (le_antisymm (by linarith) b2) hν'
    have o1 := (loss_eq_zero le_rfl (hc.1 _)).1 z1
    have o2 := (loss_eq_zero hcV (hc.1 _)).1 z2
    refine ⟨⟨o1, o2⟩, fun hp' i => ?_, fun hp' i => ?_, ?_, by linarith⟩
    · cases i
      · exact (e1 _).1 (weight_zero (by linarith) hp')
      · exact (e1 _).1 (weight_zero (by linarith) hp')
    · cases i
      · exact (e2 _).1 (weight_zero (by linarith) (sub_pos.2 hp'))
      · exact (e2 _).1 (weight_zero (by linarith) (sub_pos.2 hp'))
    · have : out1 c σ false = D.M.qSB := o2
      rw [this] at z4; linarith
  · rintro ⟨⟨o1, o2⟩, o3, o4, o5, o6⟩
    have k1 : ∀ i, D.p true * D.loss D.M.θL (out2 c σ i true) = 0 := fun i => by
      rcases p0.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e1 _).2 (o3 h i), mul_zero]
    have k2 : ∀ i, (1 - D.p true) * D.loss D.M.θH (out2 c σ i false) = 0 := fun i => by
      rcases p1.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e2 _).2 (o4 (sub_pos.1 h) i), mul_zero]
    have k3 := (loss_eq_zero (D := D) le_rfl (hc.1 _)).2 o1
    have k4 := (loss_eq_zero (D := D) hcV (hc.1 _)).2 o2
    change D.loss D.M.θL (out1 c σ true) = 0 at k3
    change D.loss D.M.cV (out1 c σ false) = 0 at k4
    rw [k1, k1, k2, k2, k3, k4, o5, o6, o2] at hid
    linarith

variable (D) in
/-- The static second-best menu in period 1, followed in period 2 by the first-best outputs with
transfers whose expected rent is zero. -/
noncomputable def sellSecond : Mechanism Bool Bool where
  t1 i := if i then D.M.θL * D.M.qL + D.M.Δθ * D.M.qSB else D.M.θH * D.M.qSB
  q1 i := if i then D.M.qL else D.M.qSB
  t2 _ j := if j then D.M.θL * D.M.qL + (1 - D.p true) * (D.M.Δθ * D.M.qH)
    else D.M.θH * D.M.qH - D.p true * (D.M.Δθ * D.M.qH)
  q2 _ j := if j then D.M.qL else D.M.qH

/-- **Section 8.2.2** (Laffont-Martimort, p. 296), existence, and the Remark on the same page. The
contract `sellSecond` is truthful and optimal. The agent's expected payoff of period 2 is zero after
every report, so the result is the same when a risk-neutral agent can leave before period 2. -/
theorem claim_8_independent_attained (hind : D.p false = D.p true) :
    D.sellSecond.Nonneg ∧ D.Equilibrium D.sellSecond truth ∧ D.Interim D.sellSecond truth ∧
      (∀ i, D.cont D.sellSecond i i id = 0) ∧ D.profit D.sellSecond truth = D.valueIndep := by
  have hΔ := D.M.Δθ_pos
  have hsL := mul_nonneg hΔ.le (sub_nonneg.2 (BasicModel.qSB_lt_qL (M := D.M)).1)
  have hHL := mul_nonneg hΔ.le (sub_nonneg.2 (BasicModel.claim_2_firstBest_order (M := D.M)).1)
  have hs := mul_nonneg hΔ.le D.M.qSB_nonneg
  have hθ : D.M.Δθ = D.M.θH - D.M.θL := rfl
  have hHL' := hHL
  rw [hθ] at hHL'
  have hn : D.sellSecond.Nonneg := by
    refine ⟨fun a => ?_, fun a b => ?_⟩
    · cases a <;> simp [sellSecond, D.M.qL_nonneg, D.M.qSB_nonneg]
    · cases b <;> simp [sellSecond, D.M.qL_nonneg, D.M.qH_nonneg]
  have hcont : ∀ i a, D.cont D.sellSecond i a id = 0 := by
    intro i a
    have : D.p i = D.p true := by cases i; exacts [hind, rfl]
    simp only [cont, pay2, sellSecond, id, this, cost_true, cost_false,
      Bool.false_eq_true, ↓reduceIte]
    ring
  have h1 : ∀ i a, D.pay1 D.sellSecond i a = if i then (if a then D.M.Δθ * D.M.qSB
      else D.M.Δθ * D.M.qSB) else (if a then D.M.Δθ * D.M.qSB - D.M.Δθ * D.M.qL else 0) := by
    intro i a
    cases i <;> cases a <;> simp only [pay1, sellSecond, cost_true, cost_false,
      Bool.false_eq_true, ↓reduceIte, hθ] <;> ring
  have he : D.Equilibrium D.sellSecond truth := by
    refine equilibrium_of_truth D (fun j a b => ?_) fun i a => ?_
    · cases j <;> cases b <;> simp only [pay2, sellSecond, cost_true, cost_false,
        Bool.false_eq_true, ↓reduceIte, hθ] <;> linarith
    · simp only [utility, hcont, mul_zero, add_zero, h1]
      cases i <;> cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hu : ∀ i, D.utility D.sellSecond i (truth.first i) (truth.second i) =
      if i then D.M.Δθ * D.M.qSB else 0 := by
    intro i
    have : D.utility D.sellSecond i (truth.first i) (truth.second i) =
      D.pay1 D.sellSecond i i + D.δ * D.cont D.sellSecond i i id := rfl
    rw [this, hcont, h1]; cases i <;> simp
  have hi : D.Interim D.sellSecond truth := by
    intro i; rw [hu]; cases i <;> simp [hs]
  refine ⟨hn, he, hi, fun i => hcont i i, ((claim_8_independent hind hn he hi).2).2 ?_⟩
  refine ⟨⟨by simp [out1, sellSecond, truth], by simp [out1, sellSecond, truth]⟩,
    fun _ i => by simp [out2, sellSecond, truth], fun _ i => by simp [out2, sellSecond, truth],
    ?_, ?_⟩
  · simpa using hu true
  · simpa using hu false

end DynModel

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Imperfectly correlated types

Laffont and Martimort, Section 8.2.3 (pp. 297-300): Proposition 8.2. The agent is infinitely risk
averse below zero wealth (8.6), so his payoff must be nonnegative in every period and state.

* `proposition_8_2`: an upper bound on the profit of **every** long-term mechanism, and the
  mechanisms that reach it.
* `proposition_8_2_attained`, `proposition_8_2_condition`: the bound is reached iff the first-period
  rent `Δθ qSB` covers the differential of the second-period rents, the condition that the text
  assumes on p. 300.
* `claim_8_11_slack`, `claim_8_11_iff`, `claim_8_11_can_bind`: the neglected constraint (8.11) is
  slack under positive correlation and for an agent with utility (8.6), but not for a merely
  risk-neutral agent when the correlation is negative enough.
* `equation_8_16`, `equation_8_16_printed_false`: the expected rent.
* `claim_8_period2_rents`: constraints (8.7)-(8.8) need not bind after an efficient report.
-/

namespace Incentives.FullCommitment

open Incentives.RentExtraction

namespace DynModel

variable {A B : Type*} {D : DynModel}

variable (D) in
/-- The virtual cost of the second-period output after two inefficient draws, the right-hand side
of (8.15). -/
noncomputable def c2 : ℝ :=
  D.M.θH + (D.p false / (1 - D.p false) +
    D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ

variable (D) in
/-- The second-period output after two inefficient draws, the book's `q̄₂ᴰ(θ̄)`. -/
noncomputable def q2D : ℝ := output D.M.S D.c2

theorem θH_le_c2 (h : D.p false < 1) : D.M.θH ≤ D.c2 := by
  have h1 := D.p_nonneg false
  have h2 := D.p_nonneg true
  have h3 := sub_pos.2 h
  have h4 := D.M.one_sub_ν_pos
  have h5 := D.M.ν_pos.le
  have h6 := D.M.Δθ_pos.le
  have : 0 ≤ (D.p false / (1 - D.p false) +
    D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ := by positivity
  unfold c2; linarith

theorem q2D_spec (h : D.p false < 1) : OutputMax (fun x => D.M.S x - D.c2 * x) D.q2D :=
  D.M.surplus.output_spec (D.M.attain_of_le (D.M.θ_lt.le.trans (θH_le_c2 h)))

theorem q2D_nonneg (h : D.p false < 1) : 0 ≤ D.q2D := (q2D_spec h).1

theorem q2D_le (h : D.p false < 1) : D.q2D ≤ D.M.qH :=
  D.M.surplus.output_anti (θH_le_c2 h) D.M.qH_spec (q2D_spec h)

variable (D) in
/-- The value of the optimal long-term contract of Proposition 8.2. -/
noncomputable def value82 : ℝ :=
  D.M.ν * (D.M.S D.M.qL - D.M.θL * D.M.qL + D.δ * (D.p true * (D.M.S D.M.qL - D.M.θL * D.M.qL) +
      (1 - D.p true) * (D.M.S D.M.qH - D.M.θH * D.M.qH))) +
  (1 - D.M.ν) * (D.M.S D.M.qSB - D.M.cV * D.M.qSB +
    D.δ * (D.p false * (D.M.S D.M.qL - D.M.θL * D.M.qL) +
      (1 - D.p false) * (D.M.S D.q2D - D.c2 * D.q2D)))

/-- The profit falls short of the value by losses of social value and slacks. The mimicking
strategies are: report as an inefficient type in both periods. -/
theorem correlated_profit (hp : D.p false < 1) (c : Mechanism A B) (σ : Play A B) :
    D.value82 - D.profit c σ =
      D.M.ν * D.loss D.M.θL (out1 c σ true) + (1 - D.M.ν) * D.loss D.M.cV (out1 c σ false) +
      D.δ * (D.M.ν * (D.p true * D.loss D.M.θL (out2 c σ true true) +
          (1 - D.p true) * D.loss D.M.θH (out2 c σ true false)) +
        (1 - D.M.ν) * (D.p false * D.loss D.M.θL (out2 c σ false true) +
          (1 - D.p false) * D.loss D.c2 (out2 c σ false false))) +
      D.M.ν * (D.utility c true (σ.first true) (σ.second true) -
        D.utility c true (σ.first false) fun _ => σ.second false false) +
      (1 - D.M.ν) * (D.utility c false (σ.first false) (σ.second false) -
        D.utility c false (σ.first false) fun _ => σ.second false false) +
      (D.pay1 c false (σ.first false) +
        D.δ * D.pay2 c false (σ.first false) (σ.second false false)) := by
  have := D.M.one_sub_ν_pos.ne'
  have := (sub_pos.2 hp).ne'
  simp only [value82, utility, cont, profit, loss, pay1, pay2, cost_true, cost_false, out1,
    out2, BasicModel.qL, BasicModel.qH, BasicModel.qSB, q2D, c2, BasicModel.cV, BasicModel.Δθ]
  field_simp; ring

/-- The payoffs from reporting an inefficient type in both periods. -/
theorem mimic_utility (c : Mechanism A B) (σ : Play A B) :
    (D.utility c true (σ.first false) fun _ => σ.second false false) =
      D.pay1 c false (σ.first false) +
        D.δ * D.pay2 c false (σ.first false) (σ.second false false) +
        D.M.Δθ * (out1 c σ false + D.δ * D.p true * out2 c σ false false) ∧
    (D.utility c false (σ.first false) fun _ => σ.second false false) =
      D.pay1 c false (σ.first false) +
        D.δ * D.pay2 c false (σ.first false) (σ.second false false) +
        D.M.Δθ * (D.δ * D.p false * out2 c σ false false) := by
  constructor <;>
    simp only [utility, cont, pay1, pay2, cost_true, cost_false, out1, out2, BasicModel.Δθ] <;> ring

/-- **Proposition 8.2** (Laffont-Martimort, pp. 299-300), against **all** long-term mechanisms and
for the weakest equilibrium condition, that of an agent with the utility function (8.6). No
mechanism earns more than `value82`. An accepted mechanism earns that iff

* efficient draws produce the first-best output `qL` in both periods;
* in period 1 the inefficient type produces `qSB`, the solution of (8.14);
* in period 2 the inefficient type produces the first best `qH` after an efficient first draw and
  `q2D`, the solution of (8.15), after an inefficient one;
* the efficient first type has the intertemporal rent `Δθ (qSB + δ ν₂(θL) q2D)`, that is, (8.10)
  binds; the inefficient first type has `δ ν₂(θH) Δθ q2D`, and his payoffs of period 1 (8.13) and of
  a second inefficient draw (8.7) are zero.

The statements about second-period outputs are for draws of positive probability. -/
theorem proposition_8_2 (hp : D.p false < 1) {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : D.RiskAverseEquilibrium c σ) (hpart : D.EveryPeriod c σ) :
    D.profit c σ ≤ D.value82 ∧
    (D.profit c σ = D.value82 ↔
      (out1 c σ true = D.M.qL ∧ out1 c σ false = D.M.qSB) ∧
      ((0 < D.p true → out2 c σ true true = D.M.qL) ∧
        (D.p true < 1 → out2 c σ true false = D.M.qH)) ∧
      ((0 < D.p false → out2 c σ false true = D.M.qL) ∧ out2 c σ false false = D.q2D) ∧
      D.utility c true (σ.first true) (σ.second true) =
        D.M.Δθ * (D.M.qSB + D.δ * D.p true * D.q2D) ∧
      D.utility c false (σ.first false) (σ.second false) = D.M.Δθ * (D.δ * D.p false * D.q2D) ∧
      D.pay1 c false (σ.first false) = 0 ∧
      D.pay2 c false (σ.first false) (σ.second false false) = 0) := by
  have hcV : D.M.θL ≤ D.M.cV := (D.M.θ_lt.trans D.M.θH_lt_cV).le
  have hH : D.M.θL ≤ D.M.θH := D.M.θ_lt.le
  have hc2 : D.M.θL ≤ D.c2 := hH.trans (θH_le_c2 hp)
  have hid := correlated_profit hp c σ
  obtain ⟨hm1, hm2⟩ := mimic_utility (D := D) c σ
  have hν := D.M.ν_pos
  have hν' := D.M.one_sub_ν_pos
  have hδ := D.δ_pos
  have p0 := D.p_nonneg true
  have p1 := sub_nonneg.2 (D.p_le_one true)
  have r0 := D.p_nonneg false
  have r1 := sub_pos.2 hp
  have hΔ := D.M.Δθ_pos
  have k1 := hpart.1 false
  have k2 := hpart.2 false false (by simpa [prob2] using hp)
  have k3 := mul_nonneg hδ.le k2
  -- the mimicking strategies never give a negative payoff
  have g1 : 0 ≤ D.pay1 c true (σ.first false) := by
    have : D.pay1 c true (σ.first false) = D.pay1 c false (σ.first false) +
        D.M.Δθ * c.q1 (σ.first false) := by
      simp only [pay1, cost_true, cost_false, BasicModel.Δθ]; ring
    rw [this]; exact add_nonneg k1 (mul_nonneg hΔ.le (hc.1 _))
  have g2 : 0 ≤ D.pay2 c true (σ.first false) (σ.second false false) := by
    have : D.pay2 c true (σ.first false) (σ.second false false) =
        D.pay2 c false (σ.first false) (σ.second false false) +
        D.M.Δθ * c.q2 (σ.first false) (σ.second false false) := by
      simp only [pay2, cost_true, cost_false, BasicModel.Δθ]; ring
    rw [this]; exact add_nonneg k2 (mul_nonneg hΔ.le (hc.2 _ _))
  have g3 : ∀ j, 0 ≤ D.pay2 c j (σ.first false) (σ.second false false) := by
    intro j; cases j; exacts [k2, g2]
  have h0 := he true (σ.first false) (fun _ => σ.second false false) g1 fun j _ => g3 j
  have h1 := he false (σ.first false) (fun _ => σ.second false false) k1 fun j _ => g3 j
  rw [hm1] at hid h0
  rw [hm2] at hid h1
  have n1 : 0 ≤ D.loss D.M.θL (out1 c σ true) := loss_nonneg le_rfl (hc.1 _)
  have n2 : 0 ≤ D.loss D.M.cV (out1 c σ false) := loss_nonneg hcV (hc.1 _)
  have m1 : ∀ i, 0 ≤ D.loss D.M.θL (out2 c σ i true) := fun i => loss_nonneg le_rfl (hc.2 _ _)
  have m2 : 0 ≤ D.loss D.M.θH (out2 c σ true false) := loss_nonneg hH (hc.2 _ _)
  have m3 : 0 ≤ D.loss D.c2 (out2 c σ false false) := loss_nonneg hc2 (hc.2 _ _)
  have d1 : D.loss D.M.θL (out1 c σ true) = 0 ↔ out1 c σ true = D.M.qL :=
    loss_eq_zero le_rfl (hc.1 _)
  have d2 : D.loss D.M.cV (out1 c σ false) = 0 ↔ out1 c σ false = D.M.qSB :=
    loss_eq_zero hcV (hc.1 _)
  have e1 : ∀ i, D.loss D.M.θL (out2 c σ i true) = 0 ↔ out2 c σ i true = D.M.qL := fun i =>
    loss_eq_zero le_rfl (hc.2 _ _)
  have e2 : D.loss D.M.θH (out2 c σ true false) = 0 ↔ out2 c σ true false = D.M.qH :=
    loss_eq_zero hH (hc.2 _ _)
  have e3 : D.loss D.c2 (out2 c σ false false) = 0 ↔ out2 c σ false false = D.q2D :=
    loss_eq_zero hc2 (hc.2 _ _)
  have t1 := mul_nonneg hν.le n1
  have t2 := mul_nonneg hν'.le n2
  have a1 := mul_nonneg p0 (m1 true)
  have a2 := mul_nonneg p1 m2
  have a3 := mul_nonneg r0 (m1 false)
  have a4 := mul_nonneg r1.le m3
  have b1 := mul_nonneg hν.le (add_nonneg a1 a2)
  have b2 := mul_nonneg hν'.le (add_nonneg a3 a4)
  have t3 := mul_nonneg hδ.le (add_nonneg b1 b2)
  have t4 := mul_nonneg hν.le (sub_nonneg.2 h0)
  have t5 := mul_nonneg hν'.le (sub_nonneg.2 h1)
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have z1 := d1.1 (weight_zero (le_antisymm (by linarith) t1) hν)
    have z2 := d2.1 (weight_zero (le_antisymm (by linarith) t2) hν')
    have z3 := weight_zero (le_antisymm (by linarith) t3) hδ
    have z4 := weight_zero (le_antisymm (by linarith) t4) hν
    have z5 := weight_zero (le_antisymm (by linarith) t5) hν'
    have y1 := weight_zero (le_antisymm (by linarith) b1) hν
    have y2 := weight_zero (le_antisymm (by linarith) b2) hν'
    have w0 : D.pay1 c false (σ.first false) = 0 := le_antisymm (by linarith) k1
    have w1 := weight_zero (le_antisymm (by linarith) k3) hδ
    have w2 := e3.1 (weight_zero (le_antisymm (by linarith) a4) r1)
    refine ⟨⟨z1, z2⟩, ⟨fun hp' => (e1 _).1 (weight_zero (le_antisymm (by linarith) a1) hp'),
      fun hp' => e2.1 (weight_zero (le_antisymm (by linarith) a2) (sub_pos.2 hp'))⟩,
      ⟨fun hp' => (e1 _).1 (weight_zero (le_antisymm (by linarith) a3) hp'), w2⟩, ?_, ?_, w0, w1⟩
    · rw [w0, w1, z2, w2] at z4; linarith
    · rw [w0, w1, w2] at z5; linarith
  · rintro ⟨⟨o1, o2⟩, ⟨o3, o4⟩, ⟨o5, o6⟩, o7, o8, o9, o10⟩
    have f1 : D.p true * D.loss D.M.θL (out2 c σ true true) = 0 := by
      rcases p0.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e1 _).2 (o3 h), mul_zero]
    have f2 : (1 - D.p true) * D.loss D.M.θH (out2 c σ true false) = 0 := by
      rcases p1.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [e2.2 (o4 (sub_pos.1 h)), mul_zero]
    have f3 : D.p false * D.loss D.M.θL (out2 c σ false true) = 0 := by
      rcases r0.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [(e1 _).2 (o5 h), mul_zero]
    rw [f1, f2, f3, d1.2 o1, d2.2 o2, e3.2 o6, o7, o8, o9, o10, o2, o6] at hid
    linarith

variable (D) in
/-- The first-period payoff of the efficient type when (8.10) and (8.13) bind (p. 300). The printed
expression lacks the factor `ν₂(θL)` in the second term. -/
noncomputable def rent1 : ℝ :=
  D.M.Δθ * D.M.qSB + D.δ * D.p true * (D.M.Δθ * (D.q2D - D.M.qH))

variable (D) in
/-- The direct mechanism of Proposition 8.2. After an efficient first report, the payment `y` is
moved from period 1 to period 2 (the book has `y = 0`). -/
noncomputable def screen (y : ℝ) : Mechanism Bool Bool where
  t1 i := if i then D.M.θL * D.M.qL + (D.rent1 - D.δ * y) else D.M.θH * D.M.qSB
  q1 i := if i then D.M.qL else D.M.qSB
  t2 i j := if i then (if j then D.M.θL * D.M.qL + D.M.Δθ * D.M.qH + y else D.M.θH * D.M.qH + y)
    else (if j then D.M.θL * D.M.qL + D.M.Δθ * D.q2D else D.M.θH * D.q2D)
  q2 i j := if j then D.M.qL else (if i then D.M.qH else D.q2D)

variable (D) in
/-- **The condition of p. 300**: the first-period rent `Δθ qSB` is at least the expected
differential of the second-period rents. -/
def RentCovers : Prop := D.δ * D.p true * (D.M.qH - D.q2D) ≤ D.M.qSB

theorem rent1_nonneg_iff : 0 ≤ D.rent1 ↔ D.RentCovers := by
  have : D.rent1 = D.M.Δθ * (D.M.qSB - D.δ * D.p true * (D.M.qH - D.q2D)) := by
    unfold rent1; ring
  rw [this, mul_nonneg_iff_of_pos_left D.M.Δθ_pos, sub_nonneg, RentCovers]

/-- The payoffs in the mechanism `screen y`. -/
theorem screen_pay (y : ℝ) :
    (∀ i, D.pay1 (D.screen y) i true =
      if i then D.rent1 - D.δ * y else D.rent1 - D.δ * y - D.M.Δθ * D.M.qL) ∧
    (∀ i, D.pay1 (D.screen y) i false = if i then D.M.Δθ * D.M.qSB else 0) ∧
    (∀ b, D.pay2 (D.screen y) true true b = D.M.Δθ * D.M.qH + y) ∧
    (∀ b, D.pay2 (D.screen y) true false b = D.M.Δθ * D.q2D) ∧
    (∀ b, D.pay2 (D.screen y) false true b =
      if b then D.M.Δθ * D.M.qH + y - D.M.Δθ * D.M.qL else y) ∧
    (∀ b, D.pay2 (D.screen y) false false b =
      if b then D.M.Δθ * D.q2D - D.M.Δθ * D.M.qL else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro b <;> cases b <;>
    simp only [pay1, pay2, screen, cost_true, cost_false, Bool.false_eq_true, ↓reduceIte,
      BasicModel.Δθ] <;> ring

/-- In `screen y` the truth is the best second report after every first report, and the utilities
from truthful second reports are as stated. -/
theorem screen_second (hp : D.p false < 1) (y : ℝ) :
    (∀ j a b, D.pay2 (D.screen y) j a b ≤ D.pay2 (D.screen y) j a j) ∧
    (∀ i, D.utility (D.screen y) i true id = (if i then D.rent1 else D.rent1 - D.M.Δθ * D.M.qL) +
      D.δ * D.p i * (D.M.Δθ * D.M.qH)) ∧
    (∀ i, D.utility (D.screen y) i false id = (if i then D.M.Δθ * D.M.qSB else 0) +
      D.δ * D.p i * (D.M.Δθ * D.q2D)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := screen_pay (D := D) y
  have hΔ := D.M.Δθ_pos.le
  have k1 := mul_le_mul_of_nonneg_left (BasicModel.claim_2_firstBest_order (M := D.M)).1 hΔ
  have k2 := mul_le_mul_of_nonneg_left (q2D_le hp) hΔ
  refine ⟨fun j a b => ?_, fun i => ?_, fun i => ?_⟩
  · cases j <;> cases a <;> simp only [h3, h4, h5, h6, le_refl] <;> cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, le_refl] <;> linarith
  · simp only [utility, cont, id, h1, h3, h5]
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  · simp only [utility, cont, id, h2, h4, h6]
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem screen_nonneg (hp : D.p false < 1) (y : ℝ) : (D.screen y).Nonneg := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · cases a <;> simp [screen, D.M.qL_nonneg, D.M.qSB_nonneg]
  · cases a <;> cases b <;> simp [screen, D.M.qL_nonneg, D.M.qH_nonneg, q2D_nonneg hp]

theorem rent1_le (hp : D.p false < 1) : D.rent1 ≤ D.M.Δθ * D.M.qSB := by
  have h1 := mul_nonneg D.δ_pos.le (D.p_nonneg true)
  have h2 := mul_nonneg D.M.Δθ_pos.le (sub_nonneg.2 (q2D_le hp))
  have := mul_nonneg h1 h2
  unfold rent1; linarith

/-- The mechanism `screen y` is truthful for an agent with the utility function (8.6), it is
accepted in every period, and it reaches the bound, for each `y` with `0 ≤ δ y ≤ rent1`. -/
theorem screen_optimal (hp : D.p false < 1) {y : ℝ} (hy : 0 ≤ y) (hy' : D.δ * y ≤ D.rent1) :
    D.RiskAverseEquilibrium (D.screen y) truth ∧ D.EveryPeriod (D.screen y) truth ∧
      D.profit (D.screen y) truth = D.value82 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := screen_pay (D := D) y
  obtain ⟨s1, s2, s3⟩ := screen_second (D := D) hp y
  have hΔ := D.M.Δθ_pos
  have hr := rent1_le hp
  have hδy := mul_nonneg D.δ_pos.le hy
  have hSL := BasicModel.qSB_lt_qL (M := D.M)
  have kq := mul_nonneg hΔ.le D.M.qH_nonneg
  have kd := mul_nonneg hΔ.le (q2D_nonneg hp)
  have ks := mul_nonneg hΔ.le D.M.qSB_nonneg
  have hle : ∀ i a ρ, D.utility (D.screen y) i a ρ ≤ D.utility (D.screen y) i a id := by
    intro i a ρ
    have e1 := mul_le_mul_of_nonneg_left (s1 true a (ρ true)) (D.p_nonneg i)
    have e2 := mul_le_mul_of_nonneg_left (s1 false a (ρ false)) (sub_nonneg.2 (D.p_le_one i))
    have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) D.δ_pos.le
    simp only [utility, cont, id]
    linarith
  have he : D.RiskAverseEquilibrium (D.screen y) truth := by
    intro i a ρ g1 _
    refine (hle i a ρ).trans ?_
    change _ ≤ D.utility (D.screen y) i i id
    cases i <;> cases a
    · exact le_rfl
    · -- an inefficient type who claims to be efficient loses money in period 1
      rw [h1] at g1
      simp only [Bool.false_eq_true, ↓reduceIte] at g1
      have hq : D.M.qL ≤ D.M.qSB := le_of_mul_le_mul_left (by linarith) hΔ
      have hL0 : D.M.qL = 0 := by
        by_contra hne
        exact absurd (hSL.2 (lt_of_le_of_ne D.M.qL_nonneg (Ne.symm hne))) (not_lt.2 hq)
      have hH0 : D.M.qH = 0 := le_antisymm
        ((BasicModel.claim_2_firstBest_order (M := D.M)).1.trans hL0.le) D.M.qH_nonneg
      have hS0 : D.M.qSB = 0 := le_antisymm (hSL.1.trans hL0.le) D.M.qSB_nonneg
      have hD0 : D.q2D = 0 := le_antisymm ((q2D_le hp).trans hH0.le) (q2D_nonneg hp)
      rw [s2, s3]
      simp [rent1, hL0, hH0, hS0, hD0]
    · rw [s2, s3]; simp only [↓reduceIte, rent1]; linarith
    · exact le_rfl
  have hq : D.EveryPeriod (D.screen y) truth := by
    refine ⟨fun i => ?_, fun i j _ => ?_⟩
    · cases i <;> simp only [truth, id, h1, h2, Bool.false_eq_true, ↓reduceIte, le_refl]
      linarith
    · cases i <;> cases j <;>
        simp only [truth, id, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte, le_refl] <;> linarith
  refine ⟨he, hq, ((proposition_8_2 hp (screen_nonneg hp y) he hq).2).2 ?_⟩
  refine ⟨⟨rfl, rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change D.utility (D.screen y) true true id = _
    rw [s2]; simp only [↓reduceIte, rent1]; ring
  · change D.utility (D.screen y) false false id = _
    rw [s3]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · change D.pay1 (D.screen y) false false = 0
    rw [h2]; simp
  · change D.pay2 (D.screen y) false false false = 0
    rw [h6]; simp

/-- **Proposition 8.2** (Laffont-Martimort, pp. 299-300), existence. Under the condition of p. 300,
which the text assumes, the contract with all of (8.7), (8.8), (8.10) and (8.13) binding is optimal
among all long-term mechanisms. -/
theorem proposition_8_2_attained (hp : D.p false < 1) (h : D.RentCovers) :
    D.RiskAverseEquilibrium (D.screen 0) truth ∧ D.EveryPeriod (D.screen 0) truth ∧
      D.profit (D.screen 0) truth = D.value82 :=
  screen_optimal hp le_rfl (by rw [mul_zero]; exact rent1_nonneg_iff.2 h)

/-- **The condition of p. 300 is necessary** (when the second draw of an efficient first type is
random): if some accepted mechanism reaches `value82`, the condition holds. So the solution printed
in Proposition 8.2 is the optimal one exactly under this condition. -/
theorem proposition_8_2_condition (hp : D.p false < 1) (hp' : D.p true < 1) {c : Mechanism A B}
    {σ : Play A B} (hc : c.Nonneg) (he : D.RiskAverseEquilibrium c σ) (hq : D.EveryPeriod c σ)
    (h : D.profit c σ = D.value82) : D.RentCovers := by
  obtain ⟨-, ⟨-, o4⟩, -, o7, -⟩ := ((proposition_8_2 hp hc he hq).2).1 h
  have k1 := hq.1 true
  have k2 := hq.2 true false (by simpa [prob2] using hp')
  have k3 : 0 ≤ D.pay2 c true (σ.first true) (σ.second true false) := by
    have : D.pay2 c true (σ.first true) (σ.second true false) =
        D.pay2 c false (σ.first true) (σ.second true false) +
        D.M.Δθ * c.q2 (σ.first true) (σ.second true false) := by
      simp only [pay2, cost_true, cost_false, BasicModel.Δθ]; ring
    rw [this]; exact add_nonneg k2 (mul_nonneg D.M.Δθ_pos.le (hc.2 _ _))
  have := he true (σ.first true) (fun _ => σ.second true false) k1
    fun j _ => by cases j; exacts [k2, k3]
  have e : (D.utility c true (σ.first true) fun _ => σ.second true false) =
      D.pay1 c true (σ.first true) +
        D.δ * (D.pay2 c false (σ.first true) (σ.second true false) +
          D.p true * (D.M.Δθ * out2 c σ true false)) := by
    simp only [utility, cont, pay1, pay2, cost_true, cost_false, out2, BasicModel.Δθ]; ring
  rw [e, o7, o4 hp'] at this
  have k4 := mul_nonneg D.δ_pos.le k2
  refine le_of_mul_le_mul_left ?_ D.M.Δθ_pos
  linarith

/-- **Footnote 6** (Laffont-Martimort, p. 300): the condition holds for every small enough discount
factor, when `qSB > 0`. The outputs do not depend on `δ`. -/
theorem footnote_8_6 (hp : D.p false < 1) (h : D.δ * D.M.qH ≤ D.M.qSB) : D.RentCovers := by
  refine le_trans ?_ h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ D.δ_pos.le
  have h1 := mul_le_mul_of_nonneg_right (D.p_le_one true) (sub_nonneg.2 (q2D_le hp))
  linarith [q2D_nonneg hp]

/-- **The neglected constraint (8.11)** (Laffont-Martimort, p. 299: the check is left to the
reader). For an agent who is risk neutral also after deviations, the contract of Proposition 8.2 is
truthful iff `δ (ν₂(θH) - ν₂(θL)) (qH - q2D) ≤ qL - qSB`. -/
theorem claim_8_11_iff (hp : D.p false < 1) :
    D.Equilibrium (D.screen 0) truth ↔
      D.δ * (D.p false - D.p true) * (D.M.qH - D.q2D) ≤ D.M.qL - D.M.qSB := by
  obtain ⟨s1, s2, s3⟩ := screen_second (D := D) hp 0
  have hΔ := D.M.Δθ_pos
  constructor
  · intro h
    have := h false true id
    change D.utility (D.screen 0) false true id ≤ D.utility (D.screen 0) false false id at this
    rw [s2, s3] at this
    simp only [Bool.false_eq_true, ↓reduceIte, rent1] at this
    refine le_of_mul_le_mul_left ?_ hΔ
    linarith
  · intro h
    refine equilibrium_of_truth D s1 fun i a => ?_
    have h' := mul_le_mul_of_nonneg_left h hΔ.le
    cases i <;> cases a <;> simp only [le_refl, s2, s3, Bool.false_eq_true, ↓reduceIte, rent1] <;>
      linarith

/-- **(8.11) is slack under nonnegative correlation** (Laffont-Martimort, pp. 297 and 299), the case
`ν₂(θL) ≥ ν₂(θH)` that includes independent types. -/
theorem claim_8_11_slack (hp : D.p false < 1) (h : D.p false ≤ D.p true) :
    D.Equilibrium (D.screen 0) truth := by
  rw [claim_8_11_iff hp]
  have h1 := mul_nonneg (mul_nonneg D.δ_pos.le (sub_nonneg.2 h)) (sub_nonneg.2 (q2D_le hp))
  have := (BasicModel.qSB_lt_qL (M := D.M)).1
  linarith

/-- For a risk-neutral agent the condition of `claim_8_11_iff` is necessary for **any** mechanism to
reach the value of Proposition 8.2: when it fails (which requires negative correlation) the
constraint (8.11) is relevant and the printed solution is not available. -/
theorem claim_8_11_necessary (hp : D.p false < 1) (hp' : D.p true < 1) {c : Mechanism A B}
    {σ : Play A B} (hc : c.Nonneg) (he : D.Equilibrium c σ) (hq : D.EveryPeriod c σ)
    (h : D.profit c σ = D.value82) :
    D.δ * (D.p false - D.p true) * (D.M.qH - D.q2D) ≤ D.M.qL - D.M.qSB := by
  have hΔ := D.M.Δθ_pos
  rcases le_or_gt (D.p false) (D.p true) with hle | hlt
  · have h1 := mul_nonneg (mul_nonneg D.δ_pos.le (sub_nonneg.2 hle)) (sub_nonneg.2 (q2D_le hp))
    have := (BasicModel.qSB_lt_qL (M := D.M)).1
    linarith
  obtain ⟨⟨o1, -⟩, ⟨-, o4⟩, -, o7, o8, -⟩ := ((proposition_8_2 hp hc he.riskAverse hq).2).1 h
  -- the inefficient type mimics the efficient one and then always reports an inefficient draw
  have h1 := he false (σ.first true) (σ.second true)
  have h2 := he true (σ.first true) fun _ => σ.second true false
  rw [o7] at h2
  rw [o8] at h1
  have o1' : c.q1 (σ.first true) = D.M.qL := o1
  have o4' : c.q2 (σ.first true) (σ.second true false) = D.M.qH := o4 hp'
  set x := D.pay2 c true (σ.first true) (σ.second true true) with hx
  set z := D.pay2 c false (σ.first true) (σ.second true false) with hz
  have e1 : D.utility c false (σ.first true) (σ.second true) =
      D.pay1 c true (σ.first true) - D.M.Δθ * D.M.qL +
        D.δ * (D.p false * x + (1 - D.p false) * z) := by
    simp only [utility, cont, pay1, cost_true, cost_false, BasicModel.Δθ, o1', hx, hz]; ring
  have e2 : D.pay1 c true (σ.first true) + D.δ * (D.p true * x + (1 - D.p true) * z) =
      D.M.Δθ * (D.M.qSB + D.δ * D.p true * D.q2D) := o7
  -- period 2 incentive compatibility after an efficient report
  have e3 : D.δ * D.p true * (z + D.M.Δθ * D.M.qH) ≤ D.δ * D.p true * x := by
    have : (D.utility c true (σ.first true) fun _ => σ.second true false) =
        D.pay1 c true (σ.first true) + D.δ * (D.p true * (z + D.M.Δθ * D.M.qH) +
          (1 - D.p true) * z) := by
      simp only [utility, cont, pay2, cost_true, cost_false, BasicModel.Δθ, hz, o4']; ring
    rw [this] at h2; linarith
  refine le_of_mul_le_mul_left ?_ hΔ
  rcases (D.p_nonneg true).eq_or_lt with h0 | h0
  · have h3 := he false (σ.first true) fun _ => σ.second true false
    have : (D.utility c false (σ.first true) fun _ => σ.second true false) =
        D.pay1 c true (σ.first true) - D.M.Δθ * D.M.qL +
          D.δ * (D.p false * (z + D.M.Δθ * D.M.qH) + (1 - D.p false) * z) := by
      simp only [utility, cont, pay1, pay2, cost_true, cost_false, BasicModel.Δθ, hz, o1', o4']
      ring
    rw [this, o8] at h3
    rw [← h0] at e2 ⊢
    linarith
  · have e4 : z + D.M.Δθ * D.M.qH ≤ x := le_of_mul_le_mul_left e3 (mul_pos D.δ_pos h0)
    have e5 := mul_le_mul_of_nonneg_left e4 (mul_nonneg D.δ_pos.le (sub_nonneg.2 hlt.le))
    linarith

/-- **(8.14)-(8.15)** (Laffont-Martimort, p. 299) and `S'(qH) = θH`: the first-order conditions at
positive outputs, and the comparison with the first best. -/
theorem equation_8_14_8_15 (hp : D.p false < 1) :
    (0 < D.M.qSB → D.M.S' D.M.qSB = D.M.θH + D.M.ν / (1 - D.M.ν) * D.M.Δθ) ∧
    (0 < D.q2D → D.M.S' D.q2D = D.M.θH + (D.p false / (1 - D.p false) +
      D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ) ∧
    (0 < D.M.qH → D.M.S' D.M.qH = D.M.θH ∧ D.M.qSB < D.M.qH) ∧
    (0 < D.M.qH → 0 < D.p true ∨ 0 < D.p false → D.q2D < D.M.qH) := by
  refine ⟨fun h => BasicModel.equation_2_28 h,
    fun h => (D.M.surplus.output_iff_foc h).1 (q2D_spec hp),
    fun h => ⟨(BasicModel.equation_2_5 h).1 rfl, BasicModel.claim_2_downward.2 h⟩, fun h h' => ?_⟩
  refine D.M.surplus.output_strictAnti ?_ D.M.qH_spec (q2D_spec hp) h
  have h1 := D.p_nonneg false
  have h2 := D.p_nonneg true
  have h3 := sub_pos.2 hp
  have h4 := D.M.one_sub_ν_pos
  have h5 := D.M.ν_pos
  have h6 := D.M.Δθ_pos
  have : 0 < (D.p false / (1 - D.p false) +
      D.M.ν * D.p true / ((1 - D.M.ν) * (1 - D.p false))) * D.M.Δθ := by
    refine mul_pos ?_ h6
    rcases h' with h' | h'
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  unfold c2; linarith

/-- **(8.10)-(8.13)** (Laffont-Martimort, pp. 298-299). In a direct mechanism with (8.7) and (8.8)
binding the first-period incentive constraints for truthful second reports are (8.10) and (8.11),
and participation in period 1 is (8.12) and (8.13). -/
theorem equation_8_10_8_13 {t1 q1 : Bool → ℝ} {q2 : Bool → Bool → ℝ} {c : Mechanism Bool Bool}
    (hc : c = ⟨t1, q1, fun i j => if j then D.M.θL * q2 i true + D.M.Δθ * q2 i false
      else D.M.θH * q2 i false, q2⟩) :
    (D.utility c true false id ≤ D.utility c true true id ↔
      D.pay1 c false false + D.M.Δθ * q1 false + D.δ * D.p true * D.M.Δθ * q2 false false ≤
        D.pay1 c true true + D.δ * D.p true * D.M.Δθ * q2 true false) ∧
    (D.utility c false true id ≤ D.utility c false false id ↔
      D.pay1 c true true - D.M.Δθ * q1 true + D.δ * D.p false * D.M.Δθ * q2 true false ≤
        D.pay1 c false false + D.δ * D.p false * D.M.Δθ * q2 false false) := by
  subst hc
  simp only [utility, cont, pay1, pay2, id, cost_true, cost_false, Bool.false_eq_true, ↓reduceIte,
    BasicModel.Δθ]
  constructor <;> constructor <;> intro h <;> linarith

variable (D) in
/-- **(8.9)** (Laffont-Martimort, p. 298): the principal's profit of period 2 when (8.7) and (8.8)
bind, as a function of the outputs. -/
def V2 (i : Bool) (x y : ℝ) : ℝ :=
  D.p i * (D.M.S x - D.M.θL * x) + (1 - D.p i) * (D.M.S y - D.M.θH * y) - D.p i * (D.M.Δθ * y)

/-- **(8.9)** (Laffont-Martimort, p. 298): in period 2 after the report `i`, whatever the transfers
that satisfy (8.7) and (8.8), the principal's profit is at most `V2`, with equality iff the
constraints bind (for draws of positive probability). -/
theorem equation_8_9 (i : Bool) {x y U2L U2H : ℝ} (h7 : 0 ≤ U2H) (h8 : U2H + D.M.Δθ * y ≤ U2L) :
    D.p i * (D.M.S x - D.M.θL * x - U2L) + (1 - D.p i) * (D.M.S y - D.M.θH * y - U2H) ≤
      D.V2 i x y ∧
    (U2H = 0 → U2L = D.M.Δθ * y →
      D.p i * (D.M.S x - D.M.θL * x - U2L) + (1 - D.p i) * (D.M.S y - D.M.θH * y - U2H) =
        D.V2 i x y) := by
  have h1 := mul_le_mul_of_nonneg_left h8 (D.p_nonneg i)
  unfold V2
  refine ⟨by linarith, ?_⟩
  rintro rfl rfl; ring

/-- **(8.16)** (Laffont-Martimort, p. 300), corrected. In every optimal mechanism the agent's
expected rent over both periods is
`Δθ (ν₁ qSB + δ (ν₁ ν₂(θL) q2D + (1 - ν₁) ν₂(θH) q2D))`, with the **distorted** output
`q2D = q̄₂(θ̄)` in both terms of period 2. -/
theorem equation_8_16 (hp : D.p false < 1) {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg)
    (he : D.RiskAverseEquilibrium c σ) (hq : D.EveryPeriod c σ) (h : D.profit c σ = D.value82) :
    D.M.ν * D.utility c true (σ.first true) (σ.second true) +
        (1 - D.M.ν) * D.utility c false (σ.first false) (σ.second false) =
      D.M.Δθ * (D.M.ν * D.M.qSB + D.δ * (D.M.ν * D.p true * D.q2D +
        (1 - D.M.ν) * D.p false * D.q2D)) := by
  obtain ⟨-, -, -, o7, o8, -⟩ := ((proposition_8_2 hp hc he hq).2).1 h
  rw [o7, o8]; ring

/-- **(8.16) as printed is false** (Laffont-Martimort, p. 300). It has the first-best output
`q̄₂(θ) = qH` in the first term of period 2. This exceeds the rent of every optimal mechanism,
because the first-period payment takes back the difference. -/
theorem equation_8_16_printed_false (hp : D.p false < 1) (hp' : 0 < D.p true) (hH : 0 < D.M.qH)
    {c : Mechanism A B} {σ : Play A B} (hc : c.Nonneg) (he : D.RiskAverseEquilibrium c σ)
    (hq : D.EveryPeriod c σ) (h : D.profit c σ = D.value82) :
    D.M.ν * D.utility c true (σ.first true) (σ.second true) +
        (1 - D.M.ν) * D.utility c false (σ.first false) (σ.second false) <
      D.M.Δθ * (D.M.ν * D.M.qSB + D.δ * (D.M.ν * D.p true * D.M.qH +
        (1 - D.M.ν) * D.p false * D.q2D)) := by
  rw [equation_8_16 hp hc he hq h]
  have h1 := (equation_8_14_8_15 hp).2.2.2 hH (Or.inl hp')
  have h2 := mul_lt_mul_of_pos_left h1
    (mul_pos (mul_pos D.M.Δθ_pos D.δ_pos) (mul_pos D.M.ν_pos hp'))
  linarith

/-- **(8.7)-(8.8) need not bind after an efficient first report** (Laffont-Martimort, p. 298). The
text says that they bind for every first report. When the condition of p. 300 holds strictly, the
principal can pay some of the efficient type's rent in period 2 instead of period 1: another optimal
mechanism gives a positive payoff to a second inefficient draw. After an inefficient first report
they do bind, by `proposition_8_2`. -/
theorem claim_8_period2_rents (hp : D.p false < 1)
    (h : D.δ * D.p true * (D.M.qH - D.q2D) < D.M.qSB) :
    ∃ c : Mechanism Bool Bool, c.Nonneg ∧ D.RiskAverseEquilibrium c truth ∧ D.EveryPeriod c truth ∧
      D.profit c truth = D.value82 ∧ 0 < D.pay2 c false true false := by
  have hr : 0 < D.rent1 := by
    have : D.rent1 = D.M.Δθ * (D.M.qSB - D.δ * D.p true * (D.M.qH - D.q2D)) := by
      unfold rent1; ring
    rw [this]; exact mul_pos D.M.Δθ_pos (sub_pos.2 h)
  have hy := div_pos hr D.δ_pos
  obtain ⟨h1, h2, h3⟩ := screen_optimal (D := D) hp (y := D.rent1 / D.δ) hy.le
    (by rw [mul_div_cancel₀ _ D.δ_pos.ne'])
  refine ⟨_, screen_nonneg hp _, h1, h2, h3, ?_⟩
  rw [(screen_pay (D := D) _).2.2.2.2.1]; simpa using hy

/-- **Independent draws** (Laffont-Martimort, p. 300): with `ν₂(θL) = ν₂(θH) = ν₁` the average of
the marginal surplus over the first report is that of the static second best, `θH + ν₁/(1 - ν₁)
Δθ`. -/
theorem claim_8_average_marginal_surplus (h1 : D.p true = D.M.ν) (h2 : D.p false = D.M.ν)
    (hH : 0 < D.M.qH) (h : 0 < D.q2D) :
    D.M.ν * D.M.S' D.M.qH + (1 - D.M.ν) * D.M.S' D.q2D =
      D.M.θH + D.M.ν / (1 - D.M.ν) * D.M.Δθ := by
  have hν := D.M.one_sub_ν_pos.ne'
  have hp : D.p false < 1 := h2 ▸ D.M.ν_lt
  rw [((equation_8_14_8_15 hp).2.2.1 hH).1, (equation_8_14_8_15 hp).2.1 h, h1, h2]
  field_simp; ring

/-- **Perfect correlation** (Laffont-Martimort, p. 300): with `ν₂(θH) = 0` and `ν₂(θL) = 1` the
second-period output after two inefficient draws is the static second best, as in Section 8.2.1. -/
theorem claim_8_perfect_limit (h1 : D.p true = 1) (h2 : D.p false = 0) : D.q2D = D.M.qSB := by
  have : D.c2 = D.M.cV := by
    unfold c2 BasicModel.cV; rw [h1, h2]; simp
  unfold q2D BasicModel.qSB; rw [this]

variable (D) in
/-- The smallest rent of period 1 that satisfies (8.10) with (8.13) binding. -/
def neededRent (x yL yH : ℝ) : ℝ := D.M.Δθ * x + D.δ * D.p true * D.M.Δθ * (yH - yL)

/-- **p. 300** (Laffont-Martimort): lowering the second-period output `yH = q̄₂(θ̄)` or raising
`yL = q̄₂(θ)` relaxes the incentive constraint (8.10) of the efficient type. -/
theorem claim_8_relax (h : 0 < D.p true) (x : ℝ) {yL yL' yH yH' : ℝ} (h1 : yL ≤ yL')
    (h2 : yH' ≤ yH) (h3 : yL < yL' ∨ yH' < yH) :
    D.neededRent x yL' yH' < D.neededRent x yL yH := by
  have k := mul_pos (mul_pos D.δ_pos h) D.M.Δθ_pos
  have : yH' - yL' < yH - yL := by rcases h3 with h3 | h3 <;> linarith
  have := mul_lt_mul_of_pos_left this k
  unfold neededRent; linarith

/-- The model with `S(q) = 2√q`, costs 1 and 2 and `ν₁ = 1/2`. -/
noncomputable def sqrtDyn (δ pL pH : ℝ) (h : 0 < δ) (h1 : 0 ≤ pL ∧ pL ≤ 1) (h2 : 0 ≤ pH ∧ pH ≤ 1) :
    DynModel :=
  ⟨BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num), δ, fun i => if i then pL else pH, h,
    fun i => by cases i <;> simp [h1.1, h2.1], fun i => by cases i <;> simp [h1.2, h2.2]⟩

/-- The outputs of `sqrtDyn`: `qL = 1`, `qH = 1/4`, `qSB = 1/9` and `q2D = 1/c²` with the virtual
cost `c` of (8.15). -/
theorem sqrtDyn_outputs {δ pL pH : ℝ} (h : 0 < δ) (h1 : 0 ≤ pL ∧ pL ≤ 1) (h2 : 0 ≤ pH ∧ pH ≤ 1)
    (h3 : pH < 1) :
    (sqrtDyn δ pL pH h h1 h2).M.qL = 1 ∧ (sqrtDyn δ pL pH h h1 h2).M.qH = 1 / 4 ∧
      (sqrtDyn δ pL pH h h1 h2).M.qSB = 1 / 9 ∧
      (sqrtDyn δ pL pH h h1 h2).c2 = 2 + (pH + pL) / (1 - pH) ∧
      (sqrtDyn δ pL pH h h1 h2).q2D = 1 / (2 + (pH + pL) / (1 - pH)) ^ 2 := by
  have key : ∀ {c : ℝ}, 0 < c → output (fun q => 2 * √q) c = 1 / c ^ 2 := fun hc =>
    (sqrtSurplus.1).output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have hc : (sqrtDyn δ pL pH h h1 h2).c2 = 2 + (pH + pL) / (1 - pH) := by
    have := (sub_pos.2 h3).ne'
    norm_num [c2, sqrtDyn, BasicModel.sqrtModel, BasicModel.Δθ]
    field_simp
  have hcV : (sqrtDyn δ pL pH h h1 h2).M.cV = 3 := by
    norm_num [BasicModel.cV, BasicModel.Δθ, sqrtDyn, BasicModel.sqrtModel]
  refine ⟨(key one_pos).trans (by norm_num), (key (c := 2) (by norm_num)).trans (by norm_num), ?_,
    hc, ?_⟩
  · unfold BasicModel.qSB; rw [hcV]; exact (key (c := 3) (by norm_num)).trans (by norm_num)
  · unfold q2D; rw [hc]
    exact key (add_pos_of_pos_of_nonneg two_pos
      (div_nonneg (add_nonneg h2.1 h1.1) (sub_nonneg.2 h2.2)))

/-- An instance of Proposition 8.2 with positive correlation: `ν₂(θL) = 3/4 > ν₂(θH) = 1/2`,
`δ = 1/2`. The condition of p. 300 and (8.11) hold. -/
theorem proposition_8_2_instance : ∃ D : DynModel, 0 < D.p false ∧ D.p false < D.p true ∧
    D.p true < 1 ∧ 0 < D.q2D ∧ D.RentCovers ∧ D.Equilibrium (D.screen 0) truth ∧
    D.profit (D.screen 0) truth = D.value82 := by
  set D := sqrtDyn (1 / 2) (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) with hD
  obtain ⟨-, e2, e3, -, e5⟩ := sqrtDyn_outputs (δ := 1 / 2) (pL := 3 / 4) (pH := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hD] at e2 e3 e5
  have p1 : D.p false = 1 / 2 := rfl
  have p2 : D.p true = 3 / 4 := rfl
  have p3 : D.δ = 1 / 2 := rfl
  have hr : D.RentCovers := by
    unfold RentCovers; rw [p2, p3, e2, e3, e5]; norm_num
  exact ⟨D, by rw [p1]; norm_num, by rw [p1, p2]; norm_num, by rw [p2]; norm_num,
    by rw [e5]; norm_num, hr, claim_8_11_slack (by rw [p1]; norm_num) (by rw [p1, p2]; norm_num),
    (proposition_8_2_attained (by rw [p1]; norm_num) hr).2.2⟩

/-- **(8.11) can bind** (Laffont-Martimort, p. 299: "we let the reader check"). With negative
correlation, `ν₂(θL) = 1/100 < ν₂(θH) = 1/2`, and `δ = 20`, the condition of p. 300 holds but the
contract of Proposition 8.2 violates (8.11), and no mechanism that is incentive compatible for a
risk-neutral agent reaches its value. -/
theorem claim_8_11_can_bind : ∃ D : DynModel, D.RentCovers ∧ ¬ D.Equilibrium (D.screen 0) truth ∧
    ∀ c : Mechanism Bool Bool, ∀ σ, c.Nonneg → D.Equilibrium c σ → D.EveryPeriod c σ →
      D.profit c σ < D.value82 := by
  set D := sqrtDyn 20 (1 / 100) (1 / 2) (by norm_num) (by norm_num) (by norm_num) with hD
  obtain ⟨e1, e2, e3, -, e5⟩ := sqrtDyn_outputs (δ := 20) (pL := 1 / 100) (pH := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hD] at e1 e2 e3 e5
  have p1 : D.p false = 1 / 2 := rfl
  have p2 : D.p true = 1 / 100 := rfl
  have p3 : D.δ = 20 := rfl
  have hp : D.p false < 1 := by rw [p1]; norm_num
  have hno : ¬ D.δ * (D.p false - D.p true) * (D.M.qH - D.q2D) ≤ D.M.qL - D.M.qSB := by
    rw [p1, p2, p3, e1, e2, e3, e5]; norm_num
  refine ⟨D, ?_, fun h => hno ((claim_8_11_iff hp).1 h), fun c σ hc he hq => ?_⟩
  · unfold RentCovers; rw [p2, p3, e2, e3, e5]; norm_num
  · refine lt_of_le_of_ne (proposition_8_2 hp hc he.riskAverse hq).1 fun h => hno ?_
    exact claim_8_11_necessary hp (by rw [p2]; norm_num) hc he hq h

end DynModel

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Permanent and correlated outputs under moral hazard

The moral hazard counterparts of permanent and of correlated types, from the introduction.

Laffont and Martimort, footnote 3 (pp. 290-291): the moral hazard counterpart of permanent types.
The agent chooses effort once; the output that results is repeated in every one of `N` periods. The
optimal contract is a static contract: the payments are the same in all periods, and they are those
of Chapter 4 for the disutility `ψ` and the reservation utility divided by the sum of the discount
factors, which is also the weight of the returns.

Page 291: with outputs correlated over time, the sufficient statistic theorem of Section 4.7.1
implies that the first output is used in the compensation of period 2
(`claim_8_correlated_outputs`). -/

namespace Incentives.FullCommitment

open Incentives.MoralHazard

/-- The technology of Chapter 4 with the disutility of effort divided by `D`. -/
noncomputable def perPeriod (B : Binary) {D : ℝ} (hD : 0 < D) : Binary :=
  ⟨B.p0, B.p1, B.psi / D, B.p0_nonneg, B.p0_lt_p1, B.p1_lt_one, div_pos B.psi_pos hD⟩

/-- Contracts in utility levels when one effort fixes the output of all `N` periods: the levels are
available, effort is better than no effort over the whole relationship, and the agent gets `U0`. -/
def PermanentFeasible (B : Binary) (U : Utility) (δ U0 : ℝ) {N : ℕ} (x : Fin N → Pair) : Prop :=
  (∀ t, (x t).InSet U.levels) ∧
    ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean B.p0 ≤
      ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean B.p1 - B.psi ∧
    U0 ≤ ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean B.p1 - B.psi

/-- **Footnote 3** (Laffont-Martimort, pp. 290-291). With one initial effort and a permanent output,
let `D = 1 + δ + ⋯ + δ^(N-1)`. The static second-best contract of Chapter 4 for the disutility `ψ/D`
and the reservation utility `U0/D`, paid in every period, is feasible and costs the least among
**all** contracts whose payments may change over time. The least discounted cost is `D` times the
static second-best cost, and the discounted returns are `D` times the static returns. -/
theorem footnote_8_3 (B : Binary) (U : Utility) {δ U0 : ℝ} (h0 : 0 < δ) {N : ℕ} {D : ℝ}
    (hD : 0 < D) (hDs : ∑ t : Fin N, δ ^ (t : ℕ) = D)
    (hb : ((perPeriod B hD).binding (U0 / D)).InSet U.levels) :
    PermanentFeasible B U δ U0 (fun _ : Fin N => (perPeriod B hD).binding (U0 / D)) ∧
      ∑ t : Fin N, δ ^ (t : ℕ) * (((perPeriod B hD).binding (U0 / D)).map U.h).mean B.p1 =
        D * (perPeriod B hD).secondBestCost U (U0 / D) ∧
      (∀ x : Fin N → Pair, PermanentFeasible B U δ U0 x →
        D * (perPeriod B hD).secondBestCost U (U0 / D) ≤
          ∑ t : Fin N, δ ^ (t : ℕ) * ((x t).map U.h).mean B.p1) ∧
      ∀ S : Pair, ∑ t : Fin N, δ ^ (t : ℕ) * S.mean B.p1 = D * S.mean B.p1 := by
  have hconst : ∀ a : ℝ, ∑ t : Fin N, δ ^ (t : ℕ) * a = D * a := fun a => by
    rw [← Finset.sum_mul, hDs]
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  set y := (perPeriod B hD).binding (U0 / D) with hy
  have m1 : y.mean B.p1 = B.psi / D + U0 / D := by
    simp only [hy, Binary.binding, perPeriod, Pair.mean]; ring
  have m0 : y.mean B.p1 - y.mean B.p0 = B.psi / D := by
    rw [Pair.mean_sub_mean]
    simp only [hy, Binary.binding, perPeriod, Binary.dp]
    have : B.p1 - B.p0 ≠ 0 := hd.ne'
    field_simp
    ring
  have e1 : D * (B.psi / D) = B.psi := mul_div_cancel₀ _ hD.ne'
  have e2 : D * (U0 / D) = U0 := mul_div_cancel₀ _ hD.ne'
  refine ⟨⟨fun _ => hb, ?_, ?_⟩, hconst _, fun x hx => ?_, fun S => hconst _⟩
  · rw [hconst, hconst]
    have : D * (y.mean B.p1 - y.mean B.p0) = B.psi := by rw [m0, e1]
    linarith
  · rw [hconst, m1, mul_add, e1, e2]; linarith
  · obtain ⟨h1, h2, h3⟩ := hx
    -- the average levels over time
    let w : Fin N → ℝ := fun t => δ ^ (t : ℕ) / D
    have hw0 : ∀ t ∈ Finset.univ, 0 ≤ w t := fun t _ => (div_pos (pow_pos h0 _) hD).le
    have hw1 : ∑ t, w t = 1 := by
      simp only [w, ← Finset.sum_div, hDs]; exact div_self hD.ne'
    let z : Pair := ⟨∑ t, w t * (x t).hi, ∑ t, w t * (x t).lo⟩
    have hzL : z.InSet U.levels :=
      ⟨U.levels_convex.sum_mem hw0 hw1 fun t _ => (h1 t).1,
        U.levels_convex.sum_mem hw0 hw1 fun t _ => (h1 t).2⟩
    have hzm : ∀ p, D * z.mean p = ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean p := by
      intro p
      simp only [z, w, Pair.mean, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp
    have hzf : z.mean (perPeriod B hD).p0 ≤ z.mean (perPeriod B hD).p1 - (perPeriod B hD).psi ∧
        U0 / D ≤ z.mean (perPeriod B hD).p1 - (perPeriod B hD).psi := by
      change z.mean B.p0 ≤ z.mean B.p1 - B.psi / D ∧ U0 / D ≤ z.mean B.p1 - B.psi / D
      constructor <;> refine le_of_mul_le_mul_left ?_ hD <;> rw [mul_sub, e1, hzm]
      · rw [hzm]; exact h2
      · rw [e2]; exact h3
    have hcheap := (Binary.binding_cheapest hb ⟨hzL, hzf.1, hzf.2⟩).1
    refine (mul_le_mul_of_nonneg_left hcheap hD.le).trans ?_
    have j1 := U.h_convex.map_sum_le hw0 hw1 fun t _ => (h1 t).1
    have j2 := U.h_convex.map_sum_le hw0 hw1 fun t _ => (h1 t).2
    simp only [smul_eq_mul] at j1 j2
    have k1 := mul_le_mul_of_nonneg_left j1 hp.le
    have k2 := mul_le_mul_of_nonneg_left j2 hq.le
    refine (mul_le_mul_of_nonneg_left (add_le_add k1 k2) hD.le).trans (le_of_eq ?_)
    simp only [w, Pair.mean, Pair.map, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp

/-- The outputs of the two periods `(q₂, q₁)` when effort matters in period 2: the first output is
high with probability `m`, and the second one is then high with probability `f0 q₁` without effort
and `f1 q₁` with effort. The outputs are correlated when these depend on `q₁`. -/
def correlatedOutputs (m : ℝ) (f0 f1 : Bool → ℝ) (hm : 0 ≤ m ∧ m ≤ 1)
    (h0 : ∀ s, 0 ≤ f0 s ∧ f0 s ≤ 1) (h1 : ∀ s, 0 ≤ f1 s ∧ f1 s ≤ 1) :
    InfoStructure (Bool × Bool) where
  p0 := fun y => (if y.2 then m else 1 - m) * (if y.1 then f0 y.2 else 1 - f0 y.2)
  p1 := fun y => (if y.2 then m else 1 - m) * (if y.1 then f1 y.2 else 1 - f1 y.2)
  p0_nonneg := fun y => by
    have a := sub_nonneg.2 hm.2
    have b := sub_nonneg.2 (h0 y.2).2
    refine mul_nonneg ?_ ?_ <;> split_ifs <;>
      first | exact hm.1 | exact a | exact (h0 _).1 | exact b
  p1_nonneg := fun y => by
    have a := sub_nonneg.2 hm.2
    have b := sub_nonneg.2 (h1 y.2).2
    refine mul_nonneg ?_ ?_ <;> split_ifs <;>
      first | exact hm.1 | exact a | exact (h1 _).1 | exact b
  p0_sum := by simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]; ring
  p1_sum := by simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]; ring

/-- **Correlated outputs** (Laffont-Martimort, p. 291): "a simple corollary of the Sufficient
Statistics Theorem of Section 4.7.1 that the current performances should be used in future
compensations". Consider the least-cost contract that induces the effort of period 2, planned at the
start, with payments that may depend on both outputs. At an interior optimum the payment of period 2
ignores the first output if and only if the second output is independent of the first one, with and
without effort. -/
theorem claim_8_correlated_outputs {U : Utility} (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {m : ℝ} {f0 f1 : Bool → ℝ} (hm : 0 < m ∧ m < 1)
    (h0 : ∀ s, 0 ≤ f0 s) (h01 : ∀ s, f0 s < f1 s) (h1 : ∀ s, f1 s < 1) {U0 psi : ℝ}
    (hpsi : 0 < psi) {t : Bool × Bool → ℝ}
    (ht : (correlatedOutputs m f0 f1 ⟨hm.1.le, hm.2.le⟩
      (fun s => ⟨h0 s, ((h01 s).trans (h1 s)).le⟩)
      (fun s => ⟨(h0 s).trans (h01 s).le, (h1 s).le⟩)).IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) :
    (∀ q s s', t (q, s) = t (q, s')) ↔ f0 true = f0 false ∧ f1 true = f1 false := by
  have hf1 : ∀ s, 0 < f1 s := fun s => (h0 s).trans_lt (h01 s)
  have hq : ∀ s, 0 < 1 - f1 s := fun s => sub_pos.2 (h1 s)
  have hm' := sub_pos.2 hm.2
  set Q := correlatedOutputs m f0 f1 ⟨hm.1.le, hm.2.le⟩
      (fun s => ⟨h0 s, ((h01 s).trans (h1 s)).le⟩)
      (fun s => ⟨(h0 s).trans (h01 s).le, (h1 s).le⟩) with hQ
  have hp : ∀ y, 0 < Q.p1 y := by
    rintro ⟨_ | _, _ | _⟩ <;> simp only [hQ, correlatedOutputs, ↓reduceIte, Bool.false_eq_true]
    · exact mul_pos hm' (hq _)
    · exact mul_pos hm.1 (hq _)
    · exact mul_pos hm' (hf1 _)
    · exact mul_pos hm.1 (hf1 _)
  have key := InfoStructure.proposition_4_7_iff hU hdu hp hpsi ht hint
  have l1 : ∀ s, Q.lr (true, s) = 1 - f0 s / f1 s := by
    intro s
    have := (hf1 s).ne'
    have := hm.1.ne'
    cases s <;> simp only [InfoStructure.lr, hQ, correlatedOutputs, ↓reduceIte,
      Bool.false_eq_true] <;> field_simp
  have l2 : ∀ s, Q.lr (false, s) = 1 - (1 - f0 s) / (1 - f1 s) := by
    intro s
    have := (hq s).ne'
    have := hm.1.ne'
    cases s <;> simp only [InfoStructure.lr, hQ, correlatedOutputs, ↓reduceIte,
      Bool.false_eq_true] <;> field_simp
  constructor
  · intro h
    have a1 := (key true).1 (h true) true false
    have a2 := (key false).1 (h false) true false
    rw [l1, l1, sub_right_inj, div_eq_div_iff (hf1 _).ne' (hf1 _).ne'] at a1
    rw [l2, l2, sub_right_inj, div_eq_div_iff (hq _).ne' (hq _).ne'] at a2
    -- `a1`: f0 T f1 F = f0 F f1 T; `a2`: the same for the complements
    have e1 : f0 true - f0 false = f1 true - f1 false := by linarith
    have e2 : (f1 true - f1 false) * (f1 false - f0 false) = 0 := by
      have : f0 true = f1 true - f1 false + f0 false := by linarith
      rw [this] at a1; linarith
    have e3 := (mul_eq_zero.1 e2).resolve_right (sub_pos.2 (h01 false)).ne'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e0, e1⟩ q
    refine (key q).2 fun s s' => ?_
    have f : ∀ s, f0 s = f0 false ∧ f1 s = f1 false := fun s => by
      cases s
      · exact ⟨rfl, rfl⟩
      · exact ⟨e0, e1⟩
    cases q
    · rw [l2, l2, (f s).1, (f s).2, (f s').1, (f s').2]
    · rw [l1, l1, (f s).1, (f s).2, (f s').1, (f s').2]

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Twice-repeated moral hazard: the model and the recursive program

Laffont and Martimort, Sections 8.4.1-8.4.3 (pp. 301-307). A long-term contract fixes six transfers
`t₁(q₁)`, `t₂(q₁, q₂)`. The agent chooses effort in period 1 and, after each first output, in
period 2.

* `Long`, `Plan`, `agentValue`, `IncentiveFeasible`, `IsOptimal`: the full problem, with **all**
  effort strategies of the agent as deviations.
* `equation_8_17_8_18`: these constraints are equivalent to (8.17) and (8.18).
* `existsUnique_optimal`: existence and uniqueness of the optimal contract for a risk-averse agent.
* `claim_8_recursive`: the reduction to the program (P') in promised utilities (pp. 303-305), proved
  for the full problem.
* `claim_8_sequential`: sequential optimality and renegotiation-proofness (Section 8.4.3).
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- **A long-term contract** (Laffont-Martimort, p. 302), in transfers or in utility levels: the
values of period 1 contingent on `q₁`, and those of period 2 after a high and after a low `q₁`. -/
@[ext] structure Long where
  /-- The values of period 1. -/
  one : Pair
  /-- The values of period 2 after a high first output. -/
  hi : Pair
  /-- The values of period 2 after a low first output. -/
  lo : Pair

/-- An effort strategy of the agent: effort in period 1, and in period 2 after each output. -/
structure Plan where
  /-- Effort in period 1. -/
  one : Bool
  /-- Effort in period 2 after a high first output. -/
  hi : Bool
  /-- Effort in period 2 after a low first output. -/
  lo : Bool

namespace Long

/-- Apply a function to all six values. -/
def map (f : ℝ → ℝ) (x : Long) : Long := ⟨x.one.map f, x.hi.map f, x.lo.map f⟩

/-- All six values lie in a set. -/
def InSet (s : Set ℝ) (x : Long) : Prop := x.one.InSet s ∧ x.hi.InSet s ∧ x.lo.InSet s

theorem map_h_map_u {U : Utility} {c : Long} (hc : c.InSet U.transfers) :
    (c.map U.u).map U.h = c := by
  ext1
  · exact Binary.map_h_map_u hc.1
  · exact Binary.map_h_map_u hc.2.1
  · exact Binary.map_h_map_u hc.2.2

theorem map_u_map_h {U : Utility} {v : Long} (hv : v.InSet U.levels) :
    (v.map U.h).map U.u = v := by
  ext1
  · exact Binary.map_u_map_h hv.1
  · exact Binary.map_u_map_h hv.2.1
  · exact Binary.map_u_map_h hv.2.2

theorem InSet.map_u {U : Utility} {c : Long} (hc : c.InSet U.transfers) :
    (c.map U.u).InSet U.levels :=
  ⟨⟨U.u_mem _ hc.1.1, U.u_mem _ hc.1.2⟩, ⟨U.u_mem _ hc.2.1.1, U.u_mem _ hc.2.1.2⟩,
    ⟨U.u_mem _ hc.2.2.1, U.u_mem _ hc.2.2.2⟩⟩

theorem InSet.map_h {U : Utility} {v : Long} (hv : v.InSet U.levels) :
    (v.map U.h).InSet U.transfers :=
  ⟨⟨U.h_mem _ hv.1.1, U.h_mem _ hv.1.2⟩, ⟨U.h_mem _ hv.2.1.1, U.h_mem _ hv.2.1.2⟩,
    ⟨U.h_mem _ hv.2.2.1, U.h_mem _ hv.2.2.2⟩⟩

end Long

/-- High effort in both periods and after every output. -/
def Plan.high : Plan := ⟨true, true, true⟩

variable (B : Binary) (U : Utility) (δ U0 : ℝ)

/-- The expected discounted value of the payments or utilities `x` when the agent follows `e`. -/
def pdv (e : Plan) (x : Long) : ℝ :=
  x.one.mean (B.prob e.one) + δ * (B.prob e.one * x.hi.mean (B.prob e.hi) +
    (1 - B.prob e.one) * x.lo.mean (B.prob e.lo))

/-- The expected discounted disutility of the strategy `e`. -/
def effortCost (e : Plan) : ℝ :=
  B.disutility e.one + δ * (B.prob e.one * B.disutility e.hi +
    (1 - B.prob e.one) * B.disutility e.lo)

/-- The agent's intertemporal expected utility from the utility levels `v` and the strategy `e`
(p. 301): `E[u(t₁) - ψ(e₁) + δ (u(t₂) - ψ(e₂))]`. -/
def agentValue (v : Long) (e : Plan) : ℝ := pdv B δ e v - effortCost B δ e

/-- **Incentive-feasible long-term contracts** (Laffont-Martimort, pp. 302-303): admissible
transfers for which high effort in both periods is a best strategy among **all** effort strategies,
and the agent accepts at date 0. The book has reservation utility `U0 = 0`. -/
def IncentiveFeasible (c : Long) : Prop :=
  c.InSet U.transfers ∧ (∀ e, agentValue B δ (c.map U.u) e ≤ agentValue B δ (c.map U.u) .high) ∧
    U0 ≤ agentValue B δ (c.map U.u) .high

/-- The same constraints on the utility levels. -/
def LevelFeasible (v : Long) : Prop :=
  v.InSet U.levels ∧ (∀ e, agentValue B δ v e ≤ agentValue B δ v .high) ∧
    U0 ≤ agentValue B δ v .high

/-- The principal's expected discounted profit from the returns `S`, the contract `c` and the effort
strategy `e` (p. 302). -/
def profit (S : Pair) (c : Long) (e : Plan) : ℝ :=
  (S.mean (B.prob e.one) + δ * (B.prob e.one * S.mean (B.prob e.hi) +
    (1 - B.prob e.one) * S.mean (B.prob e.lo))) - pdv B δ e c

/-- **The principal's problem (P)** (Laffont-Martimort, p. 303): `c` maximises the profit among
**all** contracts that induce high effort in both periods. -/
def IsOptimal (S : Pair) (c : Long) : Prop :=
  IncentiveFeasible B U δ U0 c ∧
    ∀ c', IncentiveFeasible B U δ U0 c' → profit B δ S c' .high ≤ profit B δ S c .high

/-- Utility levels that satisfy the constraints at least expected cost. -/
def IsLevelMin (v : Long) : Prop :=
  LevelFeasible B U δ U0 v ∧
    ∀ w, LevelFeasible B U δ U0 w → pdv B δ .high (v.map U.h) ≤ pdv B δ .high (w.map U.h)

variable {B U δ U0}

theorem IncentiveFeasible.levels {c : Long} (hc : IncentiveFeasible B U δ U0 c) :
    LevelFeasible B U δ U0 (c.map U.u) := ⟨hc.1.map_u, hc.2⟩

theorem LevelFeasible.contract {v : Long} (hv : LevelFeasible B U δ U0 v) :
    IncentiveFeasible B U δ U0 (v.map U.h) := by
  refine ⟨hv.1.map_h, ?_⟩
  rw [Long.map_u_map_h hv.1]; exact hv.2

/-- **The change of variables** (Laffont-Martimort, pp. 302-303): a contract is optimal iff its
utility levels have least cost, whatever the returns. -/
theorem isOptimal_iff_level {S : Pair} {c : Long} (hc : c.InSet U.transfers) :
    IsOptimal B U δ U0 S c ↔ IsLevelMin B U δ U0 (c.map U.u) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.levels, fun w hw => ?_⟩
    have := h2 _ hw.contract
    rw [Long.map_h_map_u hc]
    unfold profit at this; linarith
  · rintro ⟨h1, h2⟩
    have h1' := h1.contract
    rw [Long.map_h_map_u hc] at h1'
    refine ⟨h1', fun c' hc' => ?_⟩
    have := h2 _ hc'.levels
    rw [Long.map_h_map_u hc, Long.map_h_map_u hc'.1] at this
    unfold profit; linarith

theorem isOptimal_map_h {S : Pair} {v : Long} (hv : v.InSet U.levels) :
    IsOptimal B U δ U0 S (v.map U.h) ↔ IsLevelMin B U δ U0 v := by
  rw [isOptimal_iff_level hv.map_h, Long.map_u_map_h hv]

/-- The agent's value from high effort after a first output: the promised utility
`π₁ ū₂ + (1 - π₁) u̲₂ - ψ` (p. 303). -/
def promise (B : Binary) (x : Pair) : ℝ := x.mean B.p1 - B.psi

theorem agentValue_high (v : Long) : agentValue B δ v .high =
    B.p1 * (v.one.hi + δ * promise B v.hi) + (1 - B.p1) * (v.one.lo + δ * promise B v.lo) -
      B.psi := by
  simp only [agentValue, pdv, effortCost, Plan.high, Binary.prob, Binary.disutility, ite_true,
    promise, Pair.mean]
  ring

/-- **(8.17)-(8.18)** (Laffont-Martimort, pp. 302-303). High effort in both periods is a best
strategy among all eight effort strategies iff the second-period spread is at least `ψ / Δπ` after
each first output and the first-period spread, continuation values included, is at least
`ψ / Δπ`. -/
theorem equation_8_17_8_18 (hδ : 0 < δ) {v : Long} :
    (∀ e, agentValue B δ v e ≤ agentValue B δ v .high) ↔
      (B.psi / B.dp ≤ v.hi.hi - v.hi.lo ∧ B.psi / B.dp ≤ v.lo.hi - v.lo.lo) ∧
      B.psi / B.dp ≤ (v.one.hi + δ * v.hi.mean B.p1) - (v.one.lo + δ * v.lo.mean B.p1) := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  have hdp : B.dp = B.p1 - B.p0 := rfl
  constructor
  · intro h
    have h1 := h ⟨true, false, true⟩
    have h2 := h ⟨true, true, false⟩
    have h3 := h ⟨false, true, true⟩
    simp only [agentValue, pdv, effortCost, Plan.high, Binary.prob, Binary.disutility,
      Bool.false_eq_true, ↓reduceIte, Pair.mean] at h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [div_le_iff₀ hd, hdp]
    · refine le_of_mul_le_mul_left ?_ (mul_pos hδ hp); linarith
    · refine le_of_mul_le_mul_left ?_ (mul_pos hδ hq); linarith
    · simp only [Pair.mean]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩ ⟨a, b, c⟩
    rw [div_le_iff₀ hd, hdp] at h1 h2 h3
    -- period 2: high effort is best after each output
    have key : ∀ x : Pair, B.psi ≤ (x.hi - x.lo) * (B.p1 - B.p0) → ∀ e,
        x.mean (B.prob e) - B.disutility e ≤ promise B x := by
      intro x hx e
      cases e <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true,
        ↓reduceIte, promise, Pair.mean, le_refl]
      linarith
    have k1 := key v.hi h1 b
    have k2 := key v.lo h2 c
    have hpr := B.prob_mem a
    have m1 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hδ.le hpr.1)
    have m2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hδ.le (sub_nonneg.2 hpr.2.le))
    have e1 : agentValue B δ v ⟨a, b, c⟩ ≤ v.one.mean (B.prob a) - B.disutility a +
        δ * (B.prob a * promise B v.hi + (1 - B.prob a) * promise B v.lo) := by
      simp only [agentValue, pdv, effortCost]; linarith
    refine e1.trans ?_
    rw [agentValue_high]
    cases a
    · simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte, promise,
        Pair.mean] at *
      linarith
    · simp only [Binary.prob, Binary.disutility, ite_true, Pair.mean]
      linarith

/-- The constraints (8.17)-(8.19) of the program (P), in terms of the promised utilities. -/
theorem levelFeasible_iff (hδ : 0 < δ) {v : Long} : LevelFeasible B U δ U0 v ↔
    v.InSet U.levels ∧
      (B.psi / B.dp ≤ v.hi.hi - v.hi.lo ∧ B.psi / B.dp ≤ v.lo.hi - v.lo.lo) ∧
      B.psi / B.dp ≤ (v.one.hi + δ * promise B v.hi) - (v.one.lo + δ * promise B v.lo) ∧
      U0 + B.psi ≤ B.p1 * (v.one.hi + δ * promise B v.hi) +
        (1 - B.p1) * (v.one.lo + δ * promise B v.lo) := by
  unfold LevelFeasible
  rw [equation_8_17_8_18 hδ, agentValue_high]
  refine and_congr_right fun _ => ?_
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · unfold promise; constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-! ### Existence and uniqueness -/

/-- The two-period problem as a static problem with six outcomes (the period, the first output and
the second output) and eight efforts, the multi-task view of the Remark on p. 302. -/
noncomputable def longTable (B : Binary) (δ : ℝ) (hδ : 0 < δ) :
    EffortTable Plan (Option Bool × Bool) where
  p e i := (match i with
    | (none, b) => if b then B.prob e.one else 1 - B.prob e.one
    | (some true, b) => δ * (B.prob e.one * if b then B.prob e.hi else 1 - B.prob e.hi)
    | (some false, b) => δ * ((1 - B.prob e.one) * if b then B.prob e.lo else 1 - B.prob e.lo)) /
      (1 + δ)
  psi e := effortCost B δ e / (1 + δ)
  p_nonneg e i := by
    have h1 := B.prob_mem e.one
    have h2 := B.prob_mem e.hi
    have h3 := B.prob_mem e.lo
    refine div_nonneg ?_ (by linarith)
    rcases i with ⟨_ | (_ | _), b⟩ <;> cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first
        | exact h1.1
        | exact sub_nonneg.2 h1.2.le
        | exact mul_nonneg hδ.le (mul_nonneg h1.1 h2.1)
        | exact mul_nonneg hδ.le (mul_nonneg h1.1 (sub_nonneg.2 h2.2.le))
        | exact mul_nonneg hδ.le (mul_nonneg (sub_nonneg.2 h1.2.le) h3.1)
        | exact mul_nonneg hδ.le (mul_nonneg (sub_nonneg.2 h1.2.le) (sub_nonneg.2 h3.2.le))
  p_sum e := by
    have : (1 + δ) ≠ 0 := by positivity
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte]
    field_simp; ring

/-- The six values as a function of the outcome. -/
def Long.toFun (x : Long) (i : Option Bool × Bool) : ℝ :=
  match i with
  | (none, b) => x.one.toFun b
  | (some true, b) => x.hi.toFun b
  | (some false, b) => x.lo.toFun b

/-- The inverse of `Long.toFun`. -/
def Long.ofFun (f : Option Bool × Bool → ℝ) : Long :=
  ⟨⟨f (none, true), f (none, false)⟩, ⟨f (some true, true), f (some true, false)⟩,
    ⟨f (some false, true), f (some false, false)⟩⟩

theorem Long.ofFun_toFun (x : Long) : Long.ofFun x.toFun = x := rfl

theorem Long.toFun_ofFun (f : Option Bool × Bool → ℝ) : (Long.ofFun f).toFun = f := by
  funext i; rcases i with ⟨_ | (_ | _), b⟩ <;> cases b <;> rfl

theorem Long.toFun_map (x : Long) (f : ℝ → ℝ) : (x.map f).toFun = fun i => f (x.toFun i) := by
  funext i; rcases i with ⟨_ | (_ | _), b⟩ <;> cases b <;> rfl

theorem longTable_mean (hδ : 0 < δ) (e : Plan) (x : Long) :
    (longTable B δ hδ).mean e x.toFun = pdv B δ e x / (1 + δ) := by
  have : (1 + δ) ≠ 0 := by positivity
  simp only [EffortTable.mean, longTable, Fintype.sum_prod_type, Fintype.sum_option,
    Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Long.toFun, Pair.toFun, pdv,
    Pair.mean]
  field_simp

theorem levelFeasible_iff_table (hδ : 0 < δ) {v : Long} : LevelFeasible B U δ U0 v ↔
    (longTable B δ hδ).LevelFeasible U (U0 / (1 + δ)) .high v.toFun := by
  have h0 : (0 : ℝ) < 1 + δ := by positivity
  have e1 : ∀ e, (longTable B δ hδ).mean e v.toFun - (longTable B δ hδ).psi e =
      agentValue B δ v e / (1 + δ) := fun e => by
    rw [longTable_mean]; simp only [longTable, agentValue]; ring
  unfold LevelFeasible EffortTable.LevelFeasible
  simp only [e1, div_le_div_iff_of_pos_right h0]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    rcases i with ⟨_ | (_ | _), b⟩ <;> cases b
    exacts [h1.2, h1.1, h3.2, h3.1, h2.2, h2.1]
  · intro h
    exact ⟨⟨h (none, true), h (none, false)⟩, ⟨h (some true, true), h (some true, false)⟩,
      ⟨h (some false, true), h (some false, false)⟩⟩

theorem isLevelMin_iff_table (hδ : 0 < δ) {v : Long} : IsLevelMin B U δ U0 v ↔
    (longTable B δ hδ).IsLevelMin U (U0 / (1 + δ)) .high v.toFun := by
  have h0 : (0 : ℝ) < 1 + δ := by positivity
  have e2 : ∀ w : Long, (longTable B δ hδ).mean .high (fun i => U.h (w.toFun i)) =
      pdv B δ .high (w.map U.h) / (1 + δ) := fun w => by
    rw [← longTable_mean hδ, Long.toFun_map]
  unfold IsLevelMin EffortTable.IsLevelMin
  rw [levelFeasible_iff_table hδ]
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · have := h (Long.ofFun w) ((levelFeasible_iff_table hδ).2 (by rwa [Long.toFun_ofFun]))
    have e3 := e2 (Long.ofFun w)
    rw [Long.toFun_ofFun] at e3
    rw [e2, e3, div_le_div_iff_of_pos_right h0]; exact this
  · have := h w.toFun ((levelFeasible_iff_table hδ).1 hw)
    rwa [e2, e2, div_le_div_iff_of_pos_right h0] at this

theorem longTable_pos (hδ : 0 < δ) (i : Option Bool × Bool) :
    0 < (longTable B δ hδ).p .high i := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have h0 : (0 : ℝ) < 1 + δ := by positivity
  rcases i with ⟨_ | (_ | _), b⟩ <;> cases b <;>
    simp only [longTable, Plan.high, Binary.prob, Bool.false_eq_true, ↓reduceIte] <;>
    positivity

/-- **Existence and uniqueness of the optimal long-term contract** (used without proof on
pp. 304-306). For a strictly risk-averse agent, if some contract induces high effort in both periods
then exactly one does so optimally. It does not depend on the returns `S`. -/
theorem existsUnique_optimal (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hδ : 0 < δ)
    (hf : ∃ c, IncentiveFeasible B U δ U0 c) (S : Pair) : ∃! c, IsOptimal B U δ U0 S c := by
  obtain ⟨c0, hc0⟩ := hf
  obtain ⟨f, hv⟩ := EffortTable.exists_isLevelMin (E := longTable B δ hδ) (U0 := U0 / (1 + δ)) hU
    hcl (k := .high) (longTable_pos hδ) ⟨_, (levelFeasible_iff_table hδ).1 hc0.levels⟩
  have hv' : IsLevelMin B U δ U0 (Long.ofFun f) :=
    (isLevelMin_iff_table hδ).2 (by rwa [Long.toFun_ofFun])
  refine ⟨(Long.ofFun f).map U.h, (isOptimal_map_h hv'.1.1).2 hv', fun c hc => ?_⟩
  have h1 := (isLevelMin_iff_table hδ).1 ((isOptimal_iff_level hc.1.1).1 hc)
  have h2 := EffortTable.isLevelMin_unique hU (longTable_pos hδ) h1 hv
  rw [← Long.map_h_map_u hc.1.1, ← h2, Long.ofFun_toFun]

theorem isLevelMin_unique (hU : U.RiskAverse) (hδ : 0 < δ) {v w : Long}
    (hv : IsLevelMin B U δ U0 v) (hw : IsLevelMin B U δ U0 w) : v = w := by
  have := EffortTable.isLevelMin_unique hU (longTable_pos hδ) ((isLevelMin_iff_table hδ).1 hv)
    ((isLevelMin_iff_table hδ).1 hw)
  rw [← Long.ofFun_toFun v, this, Long.ofFun_toFun]

/-! ### The recursive program -/

/-- The levels of a second-period contract that satisfies (8.17), and those of the binding contract
with the same promise. -/
theorem binding_available {x : Pair} (hx : x.InSet U.levels) (h : B.psi / B.dp ≤ x.hi - x.lo) :
    B.LevelFeasible U (promise B x) x ∧ promise B x ∈ SecondBest.promises B U := by
  refine ⟨⟨hx, Binary.level_ic_iff.2 h, le_rfl⟩, ?_⟩
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have h1 := mul_le_mul_of_nonneg_left h hp.le
  have h2 := mul_le_mul_of_nonneg_left h hq.le
  have h3 := mul_nonneg hp.le B.spread_pos.le
  have h4 := mul_nonneg hq.le B.spread_pos.le
  have e : x.mean B.p1 = x.lo + B.p1 * (x.hi - x.lo) := by unfold Pair.mean; ring
  constructor
  · refine U.mem_of_between hx.2 hx.1 ?_ ?_ <;> simp only [Binary.binding, promise] <;> linarith
  · refine U.mem_of_between hx.2 hx.1 ?_ ?_ <;> simp only [Binary.binding, promise] <;> linarith

theorem promise_binding (B : Binary) (x : ℝ) : promise B (B.binding x) = x :=
  (B.binding_constraints x).2

/-- **The constraints of the program (P')** (Laffont-Martimort, pp. 304-305): first-period levels
`v` and promises `xH`, `xL` that can be kept, with the first-period incentive constraint (8.25) and
the intertemporal participation constraint (8.26). -/
def PromiseFeasible (B : Binary) (U : Utility) (δ U0 : ℝ) (v : Pair) (xH xL : ℝ) : Prop :=
  v.InSet U.levels ∧ (xH ∈ SecondBest.promises B U ∧ xL ∈ SecondBest.promises B U) ∧
    B.psi / B.dp ≤ (v.hi + δ * xH) - (v.lo + δ * xL) ∧
    U0 + B.psi ≤ B.p1 * (v.hi + δ * xH) + (1 - B.p1) * (v.lo + δ * xL)

/-- The expected cost in (P'): `E[h(u₁)] + δ E[C₂(u₂(q₁))]`, with the second-best cost (8.23) of the
static model as a function of the promise. -/
noncomputable def promiseCost (B : Binary) (U : Utility) (δ : ℝ) (v : Pair) (xH xL : ℝ) : ℝ :=
  (v.map U.h).mean B.p1 + δ * (B.p1 * B.secondBestCost U xH + (1 - B.p1) * B.secondBestCost U xL)

/-- The levels of the long-term contract with first-period levels `v` and the binding continuation
contracts (8.21)-(8.22) for the promises `xH`, `xL`. -/
noncomputable def recursive (B : Binary) (v : Pair) (xH xL : ℝ) : Long :=
  ⟨v, B.binding xH, B.binding xL⟩

theorem recursive_cost (v : Pair) (xH xL : ℝ) :
    pdv B δ .high ((recursive B v xH xL).map U.h) = promiseCost B U δ v xH xL := rfl

theorem recursive_feasible (hδ : 0 < δ) {v : Pair} {xH xL : ℝ} :
    LevelFeasible B U δ U0 (recursive B v xH xL) ↔ PromiseFeasible B U δ U0 v xH xL := by
  rw [levelFeasible_iff hδ]
  simp only [recursive, promise_binding, Long.InSet, PromiseFeasible, B.binding_spread, le_refl,
    and_self, true_and, SecondBest.promises, Set.mem_ofPred_eq, and_assoc]

/-- Replacing the second-period contracts by the binding ones with the same promises keeps all
constraints and does not raise the cost. For a risk-averse agent it lowers the cost unless they were
binding already. -/
theorem to_recursive (hδ : 0 < δ) {w : Long} (hw : LevelFeasible B U δ U0 w) :
    PromiseFeasible B U δ U0 w.one (promise B w.hi) (promise B w.lo) ∧
      promiseCost B U δ w.one (promise B w.hi) (promise B w.lo) ≤ pdv B δ .high (w.map U.h) ∧
      (U.RiskAverse → pdv B δ .high (w.map U.h) ≤
        promiseCost B U δ w.one (promise B w.hi) (promise B w.lo) →
        w = recursive B w.one (promise B w.hi) (promise B w.lo)) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := (levelFeasible_iff hδ).1 hw
  obtain ⟨f1, m1⟩ := binding_available h1.2.1 h2
  obtain ⟨f2, m2⟩ := binding_available h1.2.2 h3
  have c1 := Binary.binding_cheapest m1 f1
  have c2 := Binary.binding_cheapest m2 f2
  have hp := mul_pos hδ B.p1_pos
  have hq := mul_pos hδ (sub_pos.2 B.p1_lt_one)
  have k1 := mul_le_mul_of_nonneg_left c1.1 hp.le
  have k2 := mul_le_mul_of_nonneg_left c2.1 hq.le
  have e : pdv B δ .high (w.map U.h) = (w.one.map U.h).mean B.p1 +
      δ * (B.p1 * (w.hi.map U.h).mean B.p1 + (1 - B.p1) * (w.lo.map U.h).mean B.p1) := rfl
  refine ⟨⟨h1.1, ⟨m1, m2⟩, h4, h5⟩, by rw [e]; unfold promiseCost; linarith, fun hU hle => ?_⟩
  rw [e] at hle
  unfold promiseCost at hle
  have r1 := c1.2 hU (le_of_mul_le_mul_left (by linarith) hp)
  have r2 := c2.2 hU (le_of_mul_le_mul_left (by linarith) hq)
  ext1
  · rfl
  · exact r1
  · exact r2

/-- **The recursive program** (Laffont-Martimort, pp. 303-305), as a theorem about the full problem
(P). For a risk-averse agent a contract, in utility levels, is optimal among all long-term contracts
iff its second-period contracts are the binding static ones (8.21)-(8.22) for the promises that they
give, and its first-period levels and promises solve (P'). In particular (8.17) and (8.20) bind
after both outputs, and second-period utilities matter only through the promise. -/
theorem claim_8_recursive (hU : U.RiskAverse) (hδ : 0 < δ) {w : Long} :
    IsLevelMin B U δ U0 w ↔
      (w.hi = B.binding (promise B w.hi) ∧ w.lo = B.binding (promise B w.lo)) ∧
      PromiseFeasible B U δ U0 w.one (promise B w.hi) (promise B w.lo) ∧
      ∀ v xH xL, PromiseFeasible B U δ U0 v xH xL →
        promiseCost B U δ w.one (promise B w.hi) (promise B w.lo) ≤ promiseCost B U δ v xH xL := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨r1, r2, r3⟩ := to_recursive hδ h1
    have e := r3 hU (by
      have := h2 _ ((recursive_feasible hδ).2 r1)
      rwa [recursive_cost] at this)
    refine ⟨⟨congrArg Long.hi e, congrArg Long.lo e⟩, r1, fun v xH xL hv => r2.trans ?_⟩
    have := h2 _ ((recursive_feasible hδ).2 hv)
    rwa [recursive_cost] at this
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have e : w = recursive B w.one (promise B w.hi) (promise B w.lo) := by
      ext1; exacts [rfl, h1, h2]
    refine ⟨by rw [e]; exact (recursive_feasible hδ).2 h3, fun w' hw' => ?_⟩
    obtain ⟨r1, r2, -⟩ := to_recursive hδ hw'
    have := h4 _ _ _ r1
    rw [e, recursive_cost]
    exact this.trans r2

/-- **Sequential optimality and renegotiation-proofness** (Laffont-Martimort, Section 8.4.3, p.
307). After each first output `q₁` the continuation of the optimal long-term contract is the unique
cheapest contract, among all second-period contracts, that induces effort and keeps the promise
`u₂(q₁)`: no other continuation is better for the principal and as good for the agent. -/
theorem claim_8_sequential (hU : U.RiskAverse) (hδ : 0 < δ) {S : Pair} {c : Long}
    (hc : IsOptimal B U δ U0 S c) :
    (∀ t, B.IncentiveFeasible U (promise B (c.hi.map U.u)) t →
      c.hi.mean B.p1 ≤ t.mean B.p1 ∧ (t.mean B.p1 ≤ c.hi.mean B.p1 → t = c.hi)) ∧
    ∀ t, B.IncentiveFeasible U (promise B (c.lo.map U.u)) t →
      c.lo.mean B.p1 ≤ t.mean B.p1 ∧ (t.mean B.p1 ≤ c.lo.mean B.p1 → t = c.lo) := by
  have hL := (isOptimal_iff_level hc.1.1).1 hc
  obtain ⟨⟨e1, e2⟩, ⟨-, ⟨m1, m2⟩, -⟩, -⟩ := (claim_8_recursive hU hδ).1 hL
  have key : ∀ x : Pair, x.InSet U.transfers →
      x.map U.u = B.binding (promise B (x.map U.u)) →
      promise B (x.map U.u) ∈ SecondBest.promises B U →
      ∀ t, B.IncentiveFeasible U (promise B (x.map U.u)) t →
        x.mean B.p1 ≤ t.mean B.p1 ∧ (t.mean B.p1 ≤ x.mean B.p1 → t = x) := by
    intro x hx e m t ht
    have hcost : x.mean B.p1 = B.secondBestCost U (promise B (x.map U.u)) := by
      rw [Binary.secondBestCost_eq, Binary.bindingContract, ← e, Binary.map_h_map_u hx]
    have hb := Binary.binding_cheapest m ht.levels
    rw [Binary.map_h_map_u ht.1] at hb
    rw [hcost]
    refine ⟨hb.1, fun h => ?_⟩
    have := hb.2 hU h
    rw [← Binary.map_h_map_u ht.1, this, ← e, Binary.map_h_map_u hx]
  exact ⟨key c.hi hc.1.1.2.1 e1 m1, key c.lo hc.1.1.2.2 e2 m2⟩

/-- **(8.21)-(8.24)** (Laffont-Martimort, p. 304): the value of the second-period problem for a
promise `x` is `V₂(x) = π₁ S̄ + (1 - π₁) S̲ - C₂(x)`, and it is attained by the binding levels. -/
theorem equation_8_21_8_24 {x : ℝ} (hx : x ∈ SecondBest.promises B U) (S : Pair) :
    B.IncentiveFeasible U x (B.bindingContract U x) ∧
      B.profit S true (B.bindingContract U x) = S.mean B.p1 - B.secondBestCost U x ∧
      (∀ t, B.IncentiveFeasible U x t →
        B.profit S true t ≤ S.mean B.p1 - B.secondBestCost U x) ∧
      (B.binding x).hi = B.psi + x + (1 - B.p1) * (B.psi / B.dp) ∧
      (B.binding x).lo = B.psi + x - B.p1 * (B.psi / B.dp) := by
  have h := Binary.binding_isCostMin hx
  refine ⟨h.1, ?_, fun t ht => ?_, by simp only [Binary.binding]; ring,
    by simp only [Binary.binding]; ring⟩
  · rw [Binary.profit_eq]; rfl
  · have := h.2 t ht
    rw [Binary.profit_eq]
    exact sub_le_sub_left this _

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Memory and the martingale property

Laffont and Martimort, Section 8.4.2 (pp. 305-306): Proposition 8.3. All statements are about the
full problem (P) of `TwoPeriodContract`.

* `foc_direction`: first-order conditions of the full problem, derived by feasible variations.
* `equation_8_36`: the martingale property of the marginal cost of utility.
* `proposition_8_3`: memory, the martingale property, the binding constraints.
* `equation_8_27_8_35`: the multipliers of (P'), their signs and the printed first-order conditions.
* `claim_8_33_printed_false`: the printed direction of the comparison of promises (p. 306).
* `claim_8_covary`: first-period utilities and promises covary positively.
* `claim_8_effort_valuable`: high effort in both periods is optimal when `S̄ - S̲` is large.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- The marginal cost `h'(v) = 1 / u'(h(v))` of the utility level `v`. -/
noncomputable def marginalCost (U : Utility) (du : ℝ → ℝ) (v : ℝ) : ℝ := 1 / du (U.h v)

/-- Move the utility levels `w` by `ε` in the direction `d`. -/
def Long.shift (w : Long) (ε : ℝ) (d : Long) : Long :=
  ⟨⟨w.one.hi + ε * d.one.hi, w.one.lo + ε * d.one.lo⟩,
    ⟨w.hi.hi + ε * d.hi.hi, w.hi.lo + ε * d.hi.lo⟩,
    ⟨w.lo.hi + ε * d.lo.hi, w.lo.lo + ε * d.lo.lo⟩⟩

variable {B : Binary} {U : Utility} {δ U0 : ℝ} {du : ℝ → ℝ}

/-- The derivative of the expected cost at `w` in the direction `d`. -/
noncomputable def costSlope (B : Binary) (U : Utility) (δ : ℝ) (du : ℝ → ℝ) (w d : Long) : ℝ :=
  pdv B δ .high ⟨⟨marginalCost U du w.one.hi * d.one.hi, marginalCost U du w.one.lo * d.one.lo⟩,
    ⟨marginalCost U du w.hi.hi * d.hi.hi, marginalCost U du w.hi.lo * d.hi.lo⟩,
    ⟨marginalCost U du w.lo.hi * d.lo.hi, marginalCost U du w.lo.lo * d.lo.lo⟩⟩

theorem hasDerivAt_h_line (hdu : U.HasMarginal du) {a : ℝ} (ha : a ∈ interior U.levels) (b : ℝ) :
    HasDerivAt (fun ε => U.h (a + ε * b)) (marginalCost U du a * b) 0 := by
  have h1 := U.hasDerivAt_h hdu ha
  have h2 : HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have h1' : HasDerivAt U.h (marginalCost U du a) (a + 0 * b) := by
    rw [zero_mul, add_zero]; exact h1
  exact h1'.comp 0 h2

theorem hasDerivAt_cost (hdu : U.HasMarginal du) {w : Long} (hw : w.InSet (interior U.levels))
    (d : Long) : HasDerivAt (fun ε => pdv B δ .high ((w.shift ε d).map U.h))
      (costSlope B U δ du w d) 0 := by
  have a1 := hasDerivAt_h_line hdu hw.1.1 d.one.hi
  have a2 := hasDerivAt_h_line hdu hw.1.2 d.one.lo
  have a3 := hasDerivAt_h_line hdu hw.2.1.1 d.hi.hi
  have a4 := hasDerivAt_h_line hdu hw.2.1.2 d.hi.lo
  have a5 := hasDerivAt_h_line hdu hw.2.2.1 d.lo.hi
  have a6 := hasDerivAt_h_line hdu hw.2.2.2 d.lo.lo
  exact ((a1.const_mul B.p1).add (a2.const_mul (1 - B.p1))).add
    (((((a3.const_mul B.p1).add (a4.const_mul (1 - B.p1))).const_mul B.p1).add
      (((a5.const_mul B.p1).add (a6.const_mul (1 - B.p1))).const_mul (1 - B.p1))).const_mul δ)

/-- A function that does not fall to the right of `0` has a nonnegative derivative there. -/
theorem deriv_nonneg_of_right {g : ℝ → ℝ} {D : ℝ} (hg : HasDerivAt g D 0)
    (h : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), g 0 ≤ g ε) : 0 ≤ D := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ))
    (by simp)).1 hg.hasDerivWithinAt
  refine ge_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with ε h2 h3
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (le_of_lt h3))

theorem shift_zero (w d : Long) : w.shift 0 d = w := by simp [Long.shift]

/-- **First-order conditions by feasible variations.** If `w` has least cost in a set `F` of utility
levels and moving a little from `w` in the direction `d` stays in `F`, then the cost does not fall
in the direction `d`. -/
theorem foc_direction (hdu : U.HasMarginal du) {F : Long → Prop} {w d : Long}
    (hw : w.InSet (interior U.levels))
    (hmin : ∀ v, F v → pdv B δ .high (w.map U.h) ≤ pdv B δ .high (v.map U.h))
    (hF : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), F (w.shift ε d)) : 0 ≤ costSlope B U δ du w d := by
  refine deriv_nonneg_of_right (hasDerivAt_cost hdu hw d) ?_
  filter_upwards [hF] with ε h
  rw [shift_zero]; exact hmin _ h

/-- Small moves keep interior levels available. -/
theorem eventually_levels {w : Long} (hw : w.InSet (interior U.levels)) (d : Long) :
    ∀ᶠ ε in nhds 0, (w.shift ε d).InSet U.levels := by
  have key : ∀ {a : ℝ}, a ∈ interior U.levels →
      ∀ b, ∀ᶠ ε in nhds (0 : ℝ), a + ε * b ∈ U.levels := by
    intro a ha b
    have hc : ContinuousAt (fun ε : ℝ => a + ε * b) 0 := by fun_prop
    refine hc.eventually_mem ?_
    simpa using mem_interior_iff_mem_nhds.1 ha
  filter_upwards [key hw.1.1 d.one.hi, key hw.1.2 d.one.lo, key hw.2.1.1 d.hi.hi,
    key hw.2.1.2 d.hi.lo, key hw.2.2.1 d.lo.hi, key hw.2.2.2 d.lo.lo] with ε h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

/-- Pay one unit of utility more after a high first output now, and `1/δ` less in the next period.
-/
noncomputable def delayHi (δ s : ℝ) : Long := ⟨⟨s, 0⟩, ⟨-(s / δ), -(s / δ)⟩, ⟨0, 0⟩⟩

/-- The same after a low first output. -/
noncomputable def delayLo (δ s : ℝ) : Long := ⟨⟨0, s⟩, ⟨0, 0⟩, ⟨-(s / δ), -(s / δ)⟩⟩

theorem delayHi_feasible (hδ : 0 < δ) {w : Long} (hw : LevelFeasible B U δ U0 w)
    (hi : w.InSet (interior U.levels)) (s : ℝ) :
    ∀ᶠ ε in nhds 0, LevelFeasible B U δ U0 (w.shift ε (delayHi δ s)) := by
  obtain ⟨-, ⟨h2, h3⟩, h4, h5⟩ := (levelFeasible_iff hδ).1 hw
  filter_upwards [eventually_levels hi (delayHi δ s)] with ε h
  have e : ∀ x y : ℝ, x + ε * s + δ * (y + ε * -(s / δ)) = x + δ * y := fun x y => by
    field_simp; ring
  refine (levelFeasible_iff hδ).2 ⟨h, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Long.shift, delayHi, promise, Pair.mean, mul_zero, add_zero] at *
  · linarith
  · exact h3
  · have := e w.one.hi (B.p1 * w.hi.hi + (1 - B.p1) * w.hi.lo - B.psi); linarith
  · have := e w.one.hi (B.p1 * w.hi.hi + (1 - B.p1) * w.hi.lo - B.psi)
    refine h5.trans_eq ?_
    rw [← this]; ring

theorem delayLo_feasible (hδ : 0 < δ) {w : Long} (hw : LevelFeasible B U δ U0 w)
    (hi : w.InSet (interior U.levels)) (s : ℝ) :
    ∀ᶠ ε in nhds 0, LevelFeasible B U δ U0 (w.shift ε (delayLo δ s)) := by
  obtain ⟨-, ⟨h2, h3⟩, h4, h5⟩ := (levelFeasible_iff hδ).1 hw
  filter_upwards [eventually_levels hi (delayLo δ s)] with ε h
  have e : ∀ x y : ℝ, x + ε * s + δ * (y + ε * -(s / δ)) = x + δ * y := fun x y => by
    field_simp; ring
  refine (levelFeasible_iff hδ).2 ⟨h, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Long.shift, delayLo, promise, Pair.mean, mul_zero, add_zero] at *
  · exact h2
  · linarith
  · have := e w.one.lo (B.p1 * w.lo.hi + (1 - B.p1) * w.lo.lo - B.psi); linarith
  · have := e w.one.lo (B.p1 * w.lo.hi + (1 - B.p1) * w.lo.lo - B.psi)
    refine h5.trans_eq ?_
    rw [← this]; ring

theorem costSlope_delayHi (hδ : 0 < δ) (w : Long) (s : ℝ) : costSlope B U δ du w (delayHi δ s) =
    s * B.p1 * (marginalCost U du w.one.hi - (w.hi.map (marginalCost U du)).mean B.p1) := by
  simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, delayHi, Pair.mean, Pair.map]
  field_simp; ring

theorem costSlope_delayLo (hδ : 0 < δ) (w : Long) (s : ℝ) : costSlope B U δ du w (delayLo δ s) =
    s * (1 - B.p1) *
      (marginalCost U du w.one.lo - (w.lo.map (marginalCost U du)).mean B.p1) := by
  simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, delayLo, Pair.mean, Pair.map]
  field_simp; ring

/-- **(8.36) and (8.34)-(8.35)** (Laffont-Martimort, pp. 305-306), the martingale property: at the
optimal long-term contract the marginal cost of the agent's utility of period 1 equals the expected
marginal cost of period 2, after each first output. -/
theorem equation_8_36 (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    marginalCost U du w.one.hi = (w.hi.map (marginalCost U du)).mean B.p1 ∧
      marginalCost U du w.one.lo = (w.lo.map (marginalCost U du)).mean B.p1 := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have a := fun s => foc_direction (d := delayHi δ s) hdu hi hw.2
    ((delayHi_feasible hδ hw.1 hi s).filter_mono nhdsWithin_le_nhds)
  have b := fun s => foc_direction (d := delayLo δ s) hdu hi hw.2
    ((delayLo_feasible hδ hw.1 hi s).filter_mono nhdsWithin_le_nhds)
  simp only [costSlope_delayHi hδ, costSlope_delayLo hδ] at a b
  constructor <;> refine le_antisymm ?_ ?_
  · refine sub_nonpos.1 (le_of_mul_le_mul_left ?_ hp); linarith [a (-1)]
  · refine sub_nonneg.1 (le_of_mul_le_mul_left ?_ hp); linarith [a 1]
  · refine sub_nonpos.1 (le_of_mul_le_mul_left ?_ hq); linarith [b (-1)]
  · refine sub_nonneg.1 (le_of_mul_le_mul_left ?_ hq); linarith [b 1]

theorem marginalCost_lt_iff (hU : U.RiskAverse) (hdu : U.HasMarginal du) {v w : ℝ}
    (hv : v ∈ interior U.levels) (hw : w ∈ interior U.levels) :
    marginalCost U du v < marginalCost U du w ↔ v < w := Utility.inv_marginal_lt_iff hU hdu hv hw

theorem marginalCost_pos (hdu : U.HasMarginal du) {v : ℝ} (hv : v ∈ interior U.levels) :
    0 < marginalCost U du v := Utility.inv_marginal_pos hdu hv

/-- The marginal cost of a promise, `C₂'(x) = E[h'(ũ₂)]`, increases strictly in the promise
(footnote 7, p. 306). -/
theorem footnote_8_7 (hU : U.RiskAverse) (hdu : U.HasMarginal du) {x y : ℝ}
    (hx : (B.binding x).InSet (interior U.levels)) (hy : (B.binding y).InSet (interior U.levels)) :
    ((B.binding x).map (marginalCost U du)).mean B.p1 <
      ((B.binding y).map (marginalCost U du)).mean B.p1 ↔ x < y := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have key : ∀ {x y : ℝ}, (B.binding x).InSet (interior U.levels) →
      (B.binding y).InSet (interior U.levels) → x < y →
      ((B.binding x).map (marginalCost U du)).mean B.p1 <
        ((B.binding y).map (marginalCost U du)).mean B.p1 := by
    intro x y hx hy h
    have h1 := (marginalCost_lt_iff hU hdu hx.1 hy.1).2 (by simp only [Binary.binding]; linarith)
    have h2 := (marginalCost_lt_iff hU hdu hx.2 hy.2).2 (by simp only [Binary.binding]; linarith)
    exact add_lt_add (mul_lt_mul_of_pos_left h1 hp) (mul_lt_mul_of_pos_left h2 hq)
  refine ⟨fun h => ?_, key hx hy⟩
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with h' | h'
  · rw [h'] at h; exact lt_irrefl _ h
  · exact lt_asymm h (key hy hx h')

/-- **Memory** (Laffont-Martimort, p. 306): at the optimal contract a high first output is rewarded
in both periods. -/
theorem claim_8_memory (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    w.one.lo < w.one.hi ∧ promise B w.lo < promise B w.hi := by
  obtain ⟨⟨e1, e2⟩, -, -⟩ := (claim_8_recursive hU hδ).1 hw
  obtain ⟨m1, m2⟩ := equation_8_36 hdu hδ hw hi
  obtain ⟨-, -, h4, -⟩ := (levelFeasible_iff hδ).1 hw.1
  have i1 := hi.2.1
  have i2 := hi.2.2
  rw [e1] at i1 m1
  rw [e2] at i2 m2
  have hiff : w.one.lo < w.one.hi ↔ promise B w.lo < promise B w.hi := by
    rw [← marginalCost_lt_iff hU hdu hi.1.2 hi.1.1, m1, m2, footnote_8_7 hU hdu i2 i1]
  have h : w.one.lo < w.one.hi := by
    by_contra hcon
    have h1 := not_lt.1 (fun h => hcon (hiff.2 h))
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    linarith [B.spread_pos, not_lt.1 hcon]
  exact ⟨h, hiff.1 h⟩

/-- If `w` has least cost in a set `F` that contains all feasible contracts with the same second
period, and rewards success in period 1, then (8.25) and (8.26) bind. -/
theorem binding_of_min (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    {F : Long → Prop} (hw : LevelFeasible B U δ U0 w)
    (hF : ∀ v, LevelFeasible B U δ U0 v → promise B v.hi = promise B w.hi →
      promise B v.lo = promise B w.lo → F v)
    (hmin : ∀ v, F v → pdv B δ .high (w.map U.h) ≤ pdv B δ .high (v.map U.h))
    (hi : w.InSet (interior U.levels)) (hmem : w.one.lo < w.one.hi) :
    (w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) = B.psi / B.dp ∧
      agentValue B δ w .high = U0 := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  obtain ⟨-, ⟨h2, h3⟩, h4, h5⟩ := (levelFeasible_iff hδ).1 hw
  have c1 := marginalCost_pos hdu hi.1.1
  have c2 := marginalCost_pos hdu hi.1.2
  have hc := (marginalCost_lt_iff hU hdu hi.1.2 hi.1.1).2 hmem
  have hsmall : ∀ {a b : ℝ} (s : ℝ), a < b → ∀ᶠ ε in nhds (0 : ℝ), a ≤ b + ε * s := by
    intro a b s hab
    have hc : ContinuousAt (fun ε : ℝ => b + ε * s) 0 := by fun_prop
    exact (hc.eventually (lt_mem_nhds (by simpa using hab))).mono fun _ h => h.le
  constructor
  · refine le_antisymm (not_lt.1 fun hlt => ?_) h4
    set d : Long := ⟨⟨-(1 - B.p1), B.p1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ with hd
    have := foc_direction (d := d) (F := F) hdu hi hmin (by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [eventually_levels hi d, hsmall (-1) hlt] with ε g1 g2
      refine hF _ ((levelFeasible_iff hδ).2 ⟨g1, ⟨?_, ?_⟩, ?_, ?_⟩)
        (by simp [hd, Long.shift]) (by simp [hd, Long.shift]) <;>
        simp only [hd, Long.shift, promise, Pair.mean, mul_zero, add_zero] at *
      · exact h2
      · exact h3
      · linarith
      · linarith)
    simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, hd, Pair.mean, mul_zero,
      add_zero] at this
    have h6 := mul_lt_mul_of_pos_left hc (mul_pos hp hq)
    linarith
  · have h5' := h5
    rw [agentValue_high]
    refine le_antisymm (not_lt.1 fun hlt => ?_) (by linarith)
    set d : Long := ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ with hd
    have := foc_direction (d := d) (F := F) hdu hi hmin (by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [eventually_levels hi d, hsmall (-1) hlt] with ε g1 g2
      refine hF _ ((levelFeasible_iff hδ).2 ⟨g1, ⟨?_, ?_⟩, ?_, ?_⟩)
        (by simp [hd, Long.shift]) (by simp [hd, Long.shift]) <;>
        simp only [hd, Long.shift, promise, Pair.mean, mul_zero, add_zero] at *
      · exact h2
      · exact h3
      · linarith
      · linarith)
    simp only [costSlope, pdv, Plan.high, Binary.prob, ↓reduceIte, hd, Pair.mean, mul_zero,
      add_zero] at this
    have h6 := mul_pos hp c1
    have h7 := mul_pos hq c2
    linarith

/-- The first-period incentive constraint (8.25) and the participation constraint (8.26) bind at the
optimum (Laffont-Martimort, p. 305). -/
theorem claim_8_binding (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    (w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) = B.psi / B.dp ∧
      agentValue B δ w .high = U0 :=
  binding_of_min hU hdu hδ hw.1 (fun _ h _ _ => h) hw.2 hi (claim_8_memory hU hdu hδ hw hi).1

/-- **Proposition 8.3** (Laffont-Martimort, p. 306). Let the agent be strictly risk averse and let
`c` be the optimal long-term contract of the full problem (P), with interior utility levels
`w = u(c)`. Then the contract has memory: after a high first output the utility of period 1, the
promised utility and both utility levels of period 2 are higher. The martingale property
`h'(u₁(q₁)) = E[h'(ũ₂(q₁))]` holds after both outputs. All incentive constraints and the
participation constraint bind. -/
theorem proposition_8_3 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {S : Pair}
    {c : Long} (hc : IsOptimal B U δ U0 S c) (hi : (c.map U.u).InSet (interior U.levels)) :
    let w := c.map U.u
    (w.one.lo < w.one.hi ∧ promise B w.lo < promise B w.hi ∧ w.lo.hi < w.hi.hi ∧
      w.lo.lo < w.hi.lo) ∧
    (marginalCost U du w.one.hi = (w.hi.map (marginalCost U du)).mean B.p1 ∧
      marginalCost U du w.one.lo = (w.lo.map (marginalCost U du)).mean B.p1) ∧
    (w.hi.hi - w.hi.lo = B.psi / B.dp ∧ w.lo.hi - w.lo.lo = B.psi / B.dp ∧
      (w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) = B.psi / B.dp ∧
      agentValue B δ w .high = U0) := by
  intro w
  have hw : IsLevelMin B U δ U0 w := (isOptimal_iff_level hc.1.1).1 hc
  obtain ⟨⟨e1, e2⟩, -, -⟩ := (claim_8_recursive hU hδ).1 hw
  obtain ⟨m1, m2⟩ := claim_8_memory hU hdu hδ hw hi
  obtain ⟨b1, b2⟩ := claim_8_binding hU hdu hδ hw hi
  refine ⟨⟨m1, m2, ?_, ?_⟩, equation_8_36 hdu hδ hw hi, ⟨?_, ?_, b1, b2⟩⟩
  · rw [e1, e2]; simp only [Binary.binding]; linarith
  · rw [e1, e2]; simp only [Binary.binding]; linarith
  · rw [e1]; exact B.binding_spread _
  · rw [e2]; exact B.binding_spread _

/-- For a utility function that takes every value, such as `log(1 + t)`, interiority is automatic
and the optimal contract exists: Proposition 8.3 has no hypothesis left. -/
theorem proposition_8_3_univ (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hdu : U.HasMarginal du)
    (hL : U.levels = Set.univ) (hδ : 0 < δ) (S : Pair) :
    ∃ c, IsOptimal B U δ U0 S c ∧ (∀ c', IsOptimal B U δ U0 S c' → c' = c) ∧
      (c.map U.u).one.lo < (c.map U.u).one.hi ∧
      promise B (c.map U.u).lo < promise B (c.map U.u).hi ∧
      marginalCost U du (c.map U.u).one.hi =
        ((c.map U.u).hi.map (marginalCost U du)).mean B.p1 ∧
      marginalCost U du (c.map U.u).one.lo =
        ((c.map U.u).lo.map (marginalCost U du)).mean B.p1 := by
  have hall : ∀ x : Long, x.InSet (interior U.levels) := fun x => by
    simp [Long.InSet, Pair.InSet, hL]
  -- repeating a static contract is feasible
  have hf : ∃ c, IncentiveFeasible B U δ U0 c := by
    refine ⟨_, ((recursive_feasible (B := B) (U := U) (U0 := U0) hδ (v := B.binding U0)
      (xH := 0) (xL := 0)).2 ⟨by simp [Pair.InSet, hL], ?_, ?_, ?_⟩).contract⟩
    · simp [SecondBest.promises, Pair.InSet, hL]
    · have := B.binding_spread U0; linarith
    · have := (B.binding_constraints U0).2; unfold Pair.mean at this; linarith
  obtain ⟨c, hc, huniq⟩ := existsUnique_optimal hU hcl hδ hf S
  obtain ⟨⟨m1, m2, -⟩, ⟨m3, m4⟩, -⟩ := proposition_8_3 hU hdu hδ hc (hall _)
  exact ⟨c, hc, huniq, m1, m2, m3, m4⟩

/-- **(8.27)-(8.35)** (Laffont-Martimort, p. 305). At the optimum the multipliers
`λ = π₁(1 - π₁)(h'(ū₁) - h'(u̲₁))` of (8.25) and `μ = E[h'(ũ₁)]` of (8.26) are positive and satisfy
the printed first-order conditions, where the marginal cost of a promise is
`C₂'(u₂(q₁)) = E[h'(ũ₂(q₁))]`. -/
theorem equation_8_27_8_35 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    let h' := marginalCost U du
    let C' := fun x => ((B.binding x).map h').mean B.p1
    let lam := B.p1 * (1 - B.p1) * (h' w.one.hi - h' w.one.lo)
    let mu := B.p1 * h' w.one.hi + (1 - B.p1) * h' w.one.lo
    0 < lam ∧ 0 < mu ∧
      B.p1 * h' w.one.hi = lam + mu * B.p1 ∧ (1 - B.p1) * h' w.one.lo = -lam + mu * (1 - B.p1) ∧
      B.p1 * C' (promise B w.hi) = lam + mu * B.p1 ∧
      (1 - B.p1) * C' (promise B w.lo) = -lam + mu * (1 - B.p1) ∧
      lam = B.p1 * (1 - B.p1) * (C' (promise B w.hi) - C' (promise B w.lo)) ∧
      HasDerivAt (B.secondBestCost U) (C' (promise B w.hi)) (promise B w.hi) ∧
      HasDerivAt (B.secondBestCost U) (C' (promise B w.lo)) (promise B w.lo) := by
  intro h' C' lam mu
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  obtain ⟨⟨e1, e2⟩, -, -⟩ := (claim_8_recursive hU hδ).1 hw
  obtain ⟨m1, m2⟩ := equation_8_36 hdu hδ hw hi
  have hc := (marginalCost_lt_iff hU hdu hi.1.2 hi.1.1).2 (claim_8_memory hU hdu hδ hw hi).1
  have k1 : C' (promise B w.hi) = h' w.one.hi := by
    simp only [C', h']; rw [← e1]; exact m1.symm
  have k2 : C' (promise B w.lo) = h' w.one.lo := by
    simp only [C', h']; rw [← e2]; exact m2.symm
  have i1 := hi.2.1
  have i2 := hi.2.2
  rw [e1] at i1
  rw [e2] at i2
  refine ⟨mul_pos (mul_pos hp hq) (sub_pos.2 hc), add_pos (mul_pos hp (marginalCost_pos hdu hi.1.1))
    (mul_pos hq (marginalCost_pos hdu hi.1.2)), by ring, by ring, by rw [k1]; ring,
    by rw [k2]; ring,
    by rw [k1, k2], ?_, ?_⟩
  · exact (SecondBest.cost_hasDerivAt hdu i1).1
  · exact (SecondBest.cost_hasDerivAt hdu i2).1

/-- **The comparison printed on p. 306 is reversed** (Laffont-Martimort): the text deduces from
`λ ≥ 0` in (8.33) that the promise after a high first output is at most the one after a low output,
and then excludes equality. The opposite strict inequality holds, as the conclusion of the same
paragraph says. -/
theorem claim_8_33_printed_false (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    {w : Long} (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    ¬ promise B w.hi ≤ promise B w.lo := not_le.2 (claim_8_memory hU hdu hδ hw hi).2

/-- **Page 306** (Laffont-Martimort): the first-period utilities and the promised utilities covary
positively over the first output. -/
theorem claim_8_covary (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsLevelMin B U δ U0 w) (hi : w.InSet (interior U.levels)) :
    let x : Pair := ⟨promise B w.hi, promise B w.lo⟩
    let prod : Pair := ⟨w.one.hi * x.hi, w.one.lo * x.lo⟩
    0 < prod.mean B.p1 - w.one.mean B.p1 * x.mean B.p1 := by
  intro x prod
  obtain ⟨m1, m2⟩ := claim_8_memory hU hdu hδ hw hi
  have e : prod.mean B.p1 - w.one.mean B.p1 * x.mean B.p1 =
      B.p1 * (1 - B.p1) * ((w.one.hi - w.one.lo) * (x.hi - x.lo)) := by
    simp only [prod, Pair.mean]; ring
  rw [e]
  exact mul_pos (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)) (mul_pos (sub_pos.2 m1) (sub_pos.2 m2))

/-! ### When high effort in both periods is optimal -/

/-- The agent's utility levels average at least the discounted effort cost per unit of time, so that
the expected payments of any accepted contract are at least `(1 + δ) h(0)`, whatever the effort
strategy, when the reservation utility is zero. -/
theorem payment_lower_bound (hδ : 0 < δ) (h0 : (0 : ℝ) ∈ U.levels) {c : Long} {e : Plan}
    (hc : c.InSet U.transfers) (hv : 0 ≤ agentValue B δ (c.map U.u) e) :
    (1 + δ) * U.h 0 ≤ pdv B δ e c := by
  have hd : (0 : ℝ) < 1 + δ := by positivity
  set E := longTable B δ hδ
  set v := (c.map U.u).toFun with hvdef
  have hvL : ∀ i, v i ∈ U.levels := by
    intro i
    have := hc.map_u
    rcases i with ⟨_ | (_ | _), b⟩ <;> cases b
    exacts [this.1.2, this.1.1, this.2.2.2, this.2.2.1, this.2.1.2, this.2.1.1]
  have h1 := InfoStructure.jensen (P := E.pair e e) hvL
  have e1 : ∑ i, (E.pair e e).p1 i * v i = pdv B δ e (c.map U.u) / (1 + δ) := longTable_mean hδ e _
  have e2 : (E.pair e e).levelCost U v = pdv B δ e c / (1 + δ) := by
    have : (fun i => U.h (v i)) = c.toFun := by
      rw [← Long.toFun_map, Long.map_h_map_u hc]
    unfold InfoStructure.levelCost
    calc ∑ i, (E.pair e e).p1 i * U.h (v i) = E.mean e fun i => U.h (v i) := rfl
      _ = _ := by rw [this]; exact longTable_mean hδ e _
  rw [e1, e2] at h1
  have hcost : 0 ≤ effortCost B δ e := by
    have hpr := B.prob_mem e.one
    have hd : ∀ b, 0 ≤ B.disutility b := fun b => by
      cases b <;> simp [Binary.disutility, B.psi_pos.le]
    exact add_nonneg (hd _) (mul_nonneg hδ.le (add_nonneg (mul_nonneg hpr.1 (hd _))
      (mul_nonneg (sub_nonneg.2 hpr.2.le) (hd _))))
  have h2 : 0 ≤ pdv B δ e (c.map U.u) / (1 + δ) := by
    refine div_nonneg ?_ hd.le
    unfold agentValue at hv; linarith
  have h3 := ((U.h_le_iff h0 h1.1).2 h2).trans h1.2
  rw [le_div_iff₀ hd] at h3
  linarith

/-- **"Effort is extremely valuable"** (Laffont-Martimort, p. 302), made precise: when the return
differential `S̄ - S̲` is large enough, the contract that is optimal among those inducing high
effort in both periods is optimal for the principal among **all** contracts, whatever effort
strategy each of them induces. -/
theorem claim_8_effort_valuable (hδ : 0 < δ) (h0 : (0 : ℝ) ∈ U.levels) {c : Long}
    (hc : IncentiveFeasible B U δ 0 c)
    (hmin : ∀ c', IncentiveFeasible B U δ 0 c' → pdv B δ .high c ≤ pdv B δ .high c') :
    ∃ K, ∀ S : Pair, K ≤ S.hi - S.lo → IsOptimal B U δ 0 S c ∧
      ∀ c' e, c'.InSet U.transfers →
        (∀ e', agentValue B δ (c'.map U.u) e' ≤ agentValue B δ (c'.map U.u) e) →
        0 ≤ agentValue B δ (c'.map U.u) e → profit B δ S c' e ≤ profit B δ S c .high := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  -- the least weight of an effort decision
  set k := min 1 (min (δ * B.p1) (δ * (1 - B.p1))) with hk
  have hk0 : 0 < k := lt_min one_pos (lt_min (mul_pos hδ hp) (mul_pos hδ hq))
  have hk1 : k ≤ 1 := min_le_left _ _
  have hk2 : k ≤ δ * B.p1 := (min_le_right _ _).trans (min_le_left _ _)
  have hk3 : k ≤ δ * (1 - B.p1) := (min_le_right _ _).trans (min_le_right _ _)
  set G := pdv B δ .high c - (1 + δ) * U.h 0 with hG
  have hG0 : 0 ≤ G := sub_nonneg.2 (payment_lower_bound hδ h0 hc.1 hc.2.2)
  refine ⟨G / (k * B.dp), fun S hS => ?_⟩
  have hD : 0 ≤ S.hi - S.lo := (div_nonneg hG0 (mul_pos hk0 hd).le).trans hS
  rw [div_le_iff₀ (mul_pos hk0 hd)] at hS
  set X := B.dp * (S.hi - S.lo) with hX
  have hX0 : 0 ≤ X := mul_nonneg hd.le hD
  have hS' : G ≤ k * X := by rw [hX]; linarith
  refine ⟨⟨hc, fun c' hc' => by unfold profit; linarith [hmin c' hc']⟩, fun c' e h1 h2 h3 => ?_⟩
  by_cases he : e = .high
  · subst he
    unfold profit; linarith [hmin c' ⟨h1, h2, h3⟩]
  have hlow := payment_lower_bound hδ h0 h1 h3
  -- the loss of expected returns
  have hpr := B.prob_mem e.one
  have key : ∀ b, S.mean (B.prob b) = S.mean B.p1 - if b then 0 else X := by
    intro b; cases b <;> simp [Binary.prob, hX, Binary.dp, Pair.mean]; ring
  have hloss : k * X ≤ (S.mean B.p1 + δ * S.mean B.p1) -
      (S.mean (B.prob e.one) + δ * (B.prob e.one * S.mean (B.prob e.hi) +
        (1 - B.prob e.one) * S.mean (B.prob e.lo))) := by
    have j1 := mul_le_mul_of_nonneg_right hk1 hX0
    have j2 := mul_le_mul_of_nonneg_right hk2 hX0
    have j3 := mul_le_mul_of_nonneg_right hk3 hX0
    have j4 := mul_nonneg (mul_nonneg hδ.le hp.le) hX0
    have j5 := mul_nonneg (mul_nonneg hδ.le hq.le) hX0
    have j6 := mul_nonneg (mul_nonneg hδ.le hpr.1) hX0
    have j7 := mul_nonneg (mul_nonneg hδ.le (sub_nonneg.2 hpr.2.le)) hX0
    rw [key, key, key]
    obtain ⟨a, b, d⟩ := e
    cases a <;> cases b <;> cases d <;>
      simp only [Binary.prob, Bool.false_eq_true, ↓reduceIte] at * <;>
      first
        | exact absurd rfl he
        | linarith
  have e0 : S.mean B.p1 + δ * S.mean B.p1 = S.mean (B.prob Plan.high.one) +
      δ * (B.prob Plan.high.one * S.mean (B.prob Plan.high.hi) +
        (1 - B.prob Plan.high.one) * S.mean (B.prob Plan.high.lo)) := by
    simp only [Plan.high, Binary.prob, ↓reduceIte]; ring
  rw [e0] at hloss
  unfold profit
  linarith

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Reneging on the contract

Laffont and Martimort, Section 8.4.4 (pp. 308-310), for a general risk-averse agent. The agent can
leave at the beginning of period 2, so the promised utilities must be nonnegative, (8.43).

* `equation_8_43`: with the option to leave added to all effort deviations, a contract keeps the
  agent and induces high effort iff it satisfies (8.17), (8.18) and (8.43).
* `equation_8_46_8_49`: the first-order conditions when (8.43) binds after a low output, with
  `λ > 0` and `μ > 0`, the exercise of p. 309.
* `claim_8_reneging_binds`, `claim_8_reneging_violated`: if the marginal cost `h'` is convex, as in
  the quadratic example, (8.43) binds after a low output, and the full-commitment optimum violates
  it.

The quadratic example and Proposition 8.4 are in `QuadraticContract`.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

variable (B : Binary) (U : Utility) (δ : ℝ)

/-- A strategy of an agent who may leave: effort in period 1 and, after each first output, `none` to
leave with zero utility or `some e` to stay with effort `e`. -/
structure ExitPlan where
  /-- Effort in period 1. -/
  one : Bool
  /-- The choice after a high first output. -/
  hi : Option Bool
  /-- The choice after a low first output. -/
  lo : Option Bool

/-- The agent's payoff of period 2 from the levels `x` and a choice. -/
def stayValue (x : Pair) : Option Bool → ℝ
  | none => 0
  | some e => x.mean (B.prob e) - B.disutility e

/-- The agent's expected utility when he may leave. -/
def exitValue (v : Long) (e : ExitPlan) : ℝ :=
  v.one.mean (B.prob e.one) - B.disutility e.one +
    δ * (B.prob e.one * stayValue B v.hi e.hi + (1 - B.prob e.one) * stayValue B v.lo e.lo)

/-- Staying with high effort in both periods. -/
def ExitPlan.high : ExitPlan := ⟨true, some true, some true⟩

/-- Utility levels feasible when the agent can walk away: the constraints of the full-commitment
problem with zero reservation utility and (8.43). -/
def RenegeFeasible (v : Long) : Prop :=
  LevelFeasible B U δ 0 v ∧ 0 ≤ promise B v.hi ∧ 0 ≤ promise B v.lo

/-- The utility levels of the optimal renegation-proof contract. -/
def IsRenegeMin (v : Long) : Prop :=
  RenegeFeasible B U δ v ∧
    ∀ w, RenegeFeasible B U δ w → pdv B δ .high (v.map U.h) ≤ pdv B δ .high (w.map U.h)

variable {B U δ} {du : ℝ → ℝ}

theorem exitValue_stay (v : Long) (e : Plan) :
    exitValue B δ v ⟨e.one, some e.hi, some e.lo⟩ = agentValue B δ v e := by
  simp only [exitValue, stayValue, agentValue, pdv, effortCost]; ring

/-- **(8.43)** (Laffont-Martimort, p. 308). Let the agent choose effort and whether to leave after
the first output. Staying with high effort in both periods is a best strategy and is accepted iff
the full-commitment constraints hold and both promised utilities are nonnegative. -/
theorem equation_8_43 (hδ : 0 < δ) {v : Long} (hv : v.InSet U.levels) :
    ((∀ e, exitValue B δ v e ≤ exitValue B δ v .high) ∧ 0 ≤ exitValue B δ v .high) ↔
      RenegeFeasible B U δ v := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hhigh : exitValue B δ v .high = agentValue B δ v .high := exitValue_stay v .high
  have ht : ∀ x : Pair, stayValue B x (some true) = promise B x := fun x => by
    simp [stayValue, promise, Binary.prob, Binary.disutility]
  have hs : ∀ x : Pair, x.mean B.p1 - B.disutility true = promise B x := fun x => by
    simp [promise, Binary.disutility]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hv, fun e => ?_, by rw [← hhigh]; exact h2⟩, ?_, ?_⟩
    · rw [← exitValue_stay v e, ← hhigh]; exact h1 _
    · have := h1 ⟨true, none, some true⟩
      simp only [exitValue, ExitPlan.high, stayValue, Binary.prob, ↓reduceIte] at this
      rw [hs, hs, hs] at this
      exact le_of_mul_le_mul_left (by linarith) (mul_pos hδ hp)
    · have := h1 ⟨true, some true, none⟩
      simp only [exitValue, ExitPlan.high, stayValue, Binary.prob, ↓reduceIte] at this
      rw [hs, hs, hs] at this
      exact le_of_mul_le_mul_left (by linarith) (mul_pos hδ hq)
  · rintro ⟨⟨-, h1, h2⟩, h3, h4⟩
    refine ⟨fun e => ?_, by rw [hhigh]; exact h2⟩
    -- a choice at date 2 gives at most the value of the best effort
    have key : ∀ x : Pair, 0 ≤ promise B x →
        ∀ o, ∃ b, stayValue B x o ≤ stayValue B x (some b) := by
      intro x hx o
      cases o with
      | none => exact ⟨true, by rw [ht]; exact hx⟩
      | some b => exact ⟨b, le_rfl⟩
    obtain ⟨b1, k1⟩ := key _ h3 e.hi
    obtain ⟨b2, k2⟩ := key _ h4 e.lo
    have hpr := B.prob_mem e.one
    have m1 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hδ.le hpr.1)
    have m2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg hδ.le (sub_nonneg.2 hpr.2.le))
    have : exitValue B δ v e ≤ exitValue B δ v ⟨e.one, some b1, some b2⟩ := by
      unfold exitValue; linarith
    rw [hhigh]
    exact this.trans ((exitValue_stay v ⟨e.one, b1, b2⟩).trans_le (h1 _))

variable (B U δ) in
/-- **The renegation-proof problem** (Laffont-Martimort, pp. 308-309) in transfers: admissible
contracts for which staying with high effort in both periods is a best strategy among all strategies
of effort and exit, and is accepted. -/
def ExitFeasible (c : Long) : Prop :=
  c.InSet U.transfers ∧ (∀ e, exitValue B δ (c.map U.u) e ≤ exitValue B δ (c.map U.u) .high) ∧
    0 ≤ exitValue B δ (c.map U.u) .high

variable (B U δ) in
/-- `c` maximises the profit among all contracts that keep the agent and induce high effort. -/
def IsExitOptimal (S : Pair) (c : Long) : Prop :=
  ExitFeasible B U δ c ∧
    ∀ c', ExitFeasible B U δ c' → profit B δ S c' .high ≤ profit B δ S c .high

theorem exitFeasible_iff (hδ : 0 < δ) {c : Long} (hc : c.InSet U.transfers) :
    ExitFeasible B U δ c ↔ RenegeFeasible B U δ (c.map U.u) := by
  rw [← equation_8_43 hδ hc.map_u]
  exact and_iff_right hc

/-- The change of variables for the renegation-proof problem. -/
theorem isExitOptimal_iff (hδ : 0 < δ) {S : Pair} {c : Long} (hc : c.InSet U.transfers) :
    IsExitOptimal B U δ S c ↔ IsRenegeMin B U δ (c.map U.u) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(exitFeasible_iff hδ hc).1 h1, fun w hw => ?_⟩
    have hL : w.InSet U.levels := hw.1.1
    have := h2 (w.map U.h) ((exitFeasible_iff hδ hL.map_h).2 (by rwa [Long.map_u_map_h hL]))
    rw [Long.map_h_map_u hc]
    unfold profit at this; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(exitFeasible_iff hδ hc).2 h1, fun c' hc' => ?_⟩
    have := h2 _ ((exitFeasible_iff hδ hc'.1).1 hc')
    rw [Long.map_h_map_u hc, Long.map_h_map_u hc'.1] at this
    unfold profit; linarith

/-- After each first output the continuation of the optimal renegation-proof contract is the binding
static contract for its promise. -/
theorem renege_recursive (hU : U.RiskAverse) (hδ : 0 < δ) {w : Long} (hw : IsRenegeMin B U δ w) :
    w.hi = B.binding (promise B w.hi) ∧ w.lo = B.binding (promise B w.lo) := by
  obtain ⟨r1, -, r3⟩ := to_recursive hδ hw.1.1
  have e := r3 hU (by
    have := hw.2 _ ⟨(recursive_feasible hδ).2 r1, by
      simp only [recursive, promise_binding]; exact hw.1.2.1, by
      simp only [recursive, promise_binding]; exact hw.1.2.2⟩
    rwa [recursive_cost] at this)
  exact ⟨congrArg Long.hi e, congrArg Long.lo e⟩

theorem delay_promise (hδ : 0 < δ) (w : Long) (ε s : ℝ) :
    promise B (w.shift ε (delayHi δ s)).hi = promise B w.hi - ε * s / δ ∧
      promise B (w.shift ε (delayHi δ s)).lo = promise B w.lo ∧
      promise B (w.shift ε (delayLo δ s)).hi = promise B w.hi ∧
      promise B (w.shift ε (delayLo δ s)).lo = promise B w.lo - ε * s / δ := by
  simp only [promise, Long.shift, delayHi, delayLo, Pair.mean, mul_zero, add_zero, true_and]
  exact ⟨by field_simp; ring, by field_simp; ring⟩

/-- Rewards can always be delayed after a first output; they can be advanced when the promise is
positive. -/
theorem renege_variations (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsRenegeMin B U δ w) (hi : w.InSet (interior U.levels)) :
    (marginalCost U du w.one.hi ≤ (w.hi.map (marginalCost U du)).mean B.p1 ∧
      marginalCost U du w.one.lo ≤ (w.lo.map (marginalCost U du)).mean B.p1) ∧
    (0 < promise B w.hi →
      marginalCost U du w.one.hi = (w.hi.map (marginalCost U du)).mean B.p1) ∧
    (0 < promise B w.lo →
      marginalCost U du w.one.lo = (w.lo.map (marginalCost U du)).mean B.p1) := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hsm : ∀ {a : ℝ}, 0 < a → ∀ᶠ ε in nhds (0 : ℝ), 0 ≤ a - ε * 1 / δ := by
    intro a ha
    have hc : ContinuousAt (fun ε : ℝ => a - ε * 1 / δ) 0 := by fun_prop
    exact (hc.eventually (lt_mem_nhds (by simpa using ha))).mono fun _ h => h.le
  have a1 : marginalCost U du w.one.hi ≤ (w.hi.map (marginalCost U du)).mean B.p1 := by
    have := foc_direction (d := delayHi δ (-1)) hdu hi hw.2 (by
      filter_upwards [(delayHi_feasible hδ hw.1.1 hi (-1)).filter_mono nhdsWithin_le_nhds, hpos]
        with ε h1 h2
      obtain ⟨e1, e2, -, -⟩ := delay_promise (B := B) hδ w ε (-1)
      refine ⟨h1, ?_, by rw [e2]; exact hw.1.2.2⟩
      have := div_pos h2 hδ
      rw [e1, mul_neg, mul_one, neg_div]; linarith [hw.1.2.1])
    rw [costSlope_delayHi hδ] at this
    refine sub_nonpos.1 (le_of_mul_le_mul_left ?_ hp); linarith
  have a2 : marginalCost U du w.one.lo ≤ (w.lo.map (marginalCost U du)).mean B.p1 := by
    have := foc_direction (d := delayLo δ (-1)) hdu hi hw.2 (by
      filter_upwards [(delayLo_feasible hδ hw.1.1 hi (-1)).filter_mono nhdsWithin_le_nhds, hpos]
        with ε h1 h2
      obtain ⟨-, -, e1, e2⟩ := delay_promise (B := B) hδ w ε (-1)
      refine ⟨h1, by rw [e1]; exact hw.1.2.1, ?_⟩
      have := div_pos h2 hδ
      rw [e2, mul_neg, mul_one, neg_div]; linarith [hw.1.2.2])
    rw [costSlope_delayLo hδ] at this
    refine sub_nonpos.1 (le_of_mul_le_mul_left ?_ hq); linarith
  refine ⟨⟨a1, a2⟩, fun h => le_antisymm a1 ?_, fun h => le_antisymm a2 ?_⟩
  · have := foc_direction (d := delayHi δ 1) hdu hi hw.2 (by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [delayHi_feasible hδ hw.1.1 hi 1, hsm h] with ε h1 h2
      obtain ⟨e1, e2, -, -⟩ := delay_promise (B := B) hδ w ε 1
      exact ⟨h1, by rw [e1]; exact h2, by rw [e2]; exact hw.1.2.2⟩)
    rw [costSlope_delayHi hδ] at this
    refine sub_nonneg.1 (le_of_mul_le_mul_left ?_ hp); linarith
  · have := foc_direction (d := delayLo δ 1) hdu hi hw.2 (by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [delayLo_feasible hδ hw.1.1 hi 1, hsm h] with ε h1 h2
      obtain ⟨-, -, e1, e2⟩ := delay_promise (B := B) hδ w ε 1
      exact ⟨h1, by rw [e1]; exact hw.1.2.1, by rw [e2]; exact h2⟩)
    rw [costSlope_delayLo hδ] at this
    refine sub_nonneg.1 (le_of_mul_le_mul_left ?_ hq); linarith

/-- **(8.46)-(8.49)** (Laffont-Martimort, p. 309). Suppose that (8.43) binds after a low first
output. Then the optimal renegation-proof contract promises a positive utility after a high output,
still rewards success in period 1, and satisfies the martingale property (8.49) after a success.
Both (8.44) and (8.45) bind, and their multipliers `λ` and `μ` are positive (the exercise of p.
309). -/
theorem equation_8_46_8_49 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {w : Long}
    (hw : IsRenegeMin B U δ w) (hi : w.InSet (interior U.levels)) (hlo : promise B w.lo = 0) :
    let h' := marginalCost U du
    let C' := fun x => ((B.binding x).map h').mean B.p1
    let lam := B.p1 * (1 - B.p1) * (h' w.one.hi - h' w.one.lo)
    let mu := B.p1 * h' w.one.hi + (1 - B.p1) * h' w.one.lo
    (0 < promise B w.hi ∧ w.one.lo < w.one.hi) ∧ (0 < lam ∧ 0 < mu) ∧
      (-(B.p1 * h' w.one.hi) + lam + mu * B.p1 = 0 ∧
        -((1 - B.p1) * h' w.one.lo) - lam + mu * (1 - B.p1) = 0 ∧
        -(B.p1 * C' (promise B w.hi)) + lam + mu * B.p1 = 0) ∧
      h' w.one.hi = C' (promise B w.hi) ∧
      w.one.hi + δ * promise B w.hi - w.one.lo = B.psi / B.dp ∧
      B.p1 * (w.one.hi + δ * promise B w.hi) + (1 - B.p1) * w.one.lo = B.psi := by
  intro h' C' lam mu
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  obtain ⟨e1, e2⟩ := renege_recursive hU hδ hw
  obtain ⟨⟨a1, a2⟩, a3, -⟩ := renege_variations hdu hδ hw hi
  obtain ⟨-, -, h4, h5⟩ := (levelFeasible_iff hδ).1 hw.1.1
  have i1 := hi.2.1
  have i2 := hi.2.2
  rw [e1] at i1 a1
  rw [e2] at i2 a2
  rw [hlo] at i2 a2 h4 h5
  have hx : 0 < promise B w.hi := by
    refine lt_of_le_of_ne hw.1.2.1 fun h => ?_
    rw [← h] at h4 h5 i1 a1
    -- the first-period reward alone would be as high as in the static contract
    have h6 : (B.binding 0).hi ≤ w.one.hi := by
      have := mul_le_mul_of_nonneg_left h4 hq.le
      simp only [Binary.binding]; linarith
    have h7 : h' (B.binding 0).hi ≤ h' w.one.hi := by
      rcases h6.eq_or_lt with h6 | h6
      · rw [h6]
      · exact ((marginalCost_lt_iff hU hdu i1.1 hi.1.1).2 h6).le
    have h8 := (marginalCost_lt_iff hU hdu i1.2 i1.1).2 (B.binding_lt 0)
    have h9 : ((B.binding 0).map (marginalCost U du)).mean B.p1 =
        B.p1 * h' (B.binding 0).hi + (1 - B.p1) * h' (B.binding 0).lo := rfl
    rw [h9] at a1
    have := mul_lt_mul_of_pos_left h8 hq
    linarith
  have m := a3 hx
  rw [e1] at m
  have hmem : w.one.lo < w.one.hi := by
    by_contra hcon
    have h6 : h' w.one.hi ≤ h' w.one.lo := by
      rcases (not_lt.1 hcon).eq_or_lt with h | h
      · rw [h]
      · exact ((marginalCost_lt_iff hU hdu hi.1.1 hi.1.2).2 h).le
    have := (footnote_8_7 (B := B) hU hdu i2 i1).2 hx
    linarith
  obtain ⟨b1, b2⟩ := binding_of_min hU hdu hδ hw.1.1
    (F := RenegeFeasible B U δ) (fun v hv h1 h2 => ⟨hv, by rw [h1]; exact hw.1.2.1,
      by rw [h2]; exact hw.1.2.2⟩) hw.2 hi hmem
  rw [agentValue_high, hlo] at b2
  rw [hlo] at b1
  have hc := (marginalCost_lt_iff hU hdu hi.1.2 hi.1.1).2 hmem
  refine ⟨⟨hx, hmem⟩, ⟨mul_pos (mul_pos hp hq) (sub_pos.2 hc),
    add_pos (mul_pos hp (marginalCost_pos hdu hi.1.1)) (mul_pos hq (marginalCost_pos hdu hi.1.2))⟩,
    ⟨by ring, by ring, ?_⟩, m, by linarith, by linarith⟩
  have m' : C' (promise B w.hi) = h' w.one.hi := m.symm
  rw [m']; ring

/-- The expected marginal cost of the binding contract is at least the marginal cost at the mean,
when the marginal cost is convex. -/
theorem marginalCost_jensen (hconv : ConvexOn ℝ (interior U.levels) (marginalCost U du)) {x : ℝ}
    (hx : (B.binding x).InSet (interior U.levels)) :
    x + B.psi ∈ interior U.levels ∧
      marginalCost U du (x + B.psi) ≤ ((B.binding x).map (marginalCost U du)).mean B.p1 := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have e : B.p1 * (B.binding x).hi + (1 - B.p1) * (B.binding x).lo = x + B.psi := by
    simp only [Binary.binding]; ring
  have h1 := hconv.1 hx.1 hx.2 hp.le hq.le (by ring)
  have h2 := hconv.2 hx.1 hx.2 hp.le hq.le (by ring)
  simp only [smul_eq_mul, e] at h1 h2
  exact ⟨h1, h2⟩

/-- When both promises are nonnegative and the participation constraint (with zero reservation
utility) binds, the first-period utility after a failure is below `ψ`; a convex marginal cost and
the martingale property would put it above. -/
theorem no_nonneg_promise (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (interior U.levels) (marginalCost U du)) {w : Long}
    (hi : w.InSet (interior U.levels)) (e : w.lo = B.binding (promise B w.lo))
    (hm : marginalCost U du w.one.lo = (w.lo.map (marginalCost U du)).mean B.p1)
    (h1 : 0 ≤ promise B w.lo) (h2 : 0 ≤ promise B w.hi) (hmem : w.one.lo < w.one.hi)
    (hpc : agentValue B δ w .high = 0) : False := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have i2 := hi.2.2
  rw [e] at i2 hm
  obtain ⟨j1, j2⟩ := marginalCost_jensen hconv i2
  rw [← hm] at j2
  have hle : promise B w.lo + B.psi ≤ w.one.lo := by
    by_contra hcon
    exact absurd ((marginalCost_lt_iff hU hdu hi.1.2 j1).2 (not_le.1 hcon)) (not_lt.2 j2)
  rw [agentValue_high] at hpc
  have k1 := mul_nonneg hp.le (mul_nonneg hδ.le h2)
  have k2 := mul_nonneg hq.le (mul_nonneg hδ.le h1)
  have k3 := mul_lt_mul_of_pos_left hmem hp
  linarith

/-- **p. 308** (Laffont-Martimort), for every agent with a convex marginal cost `h'` (in particular
the quadratic one): the optimal full-commitment contract promises a **negative** utility after a low
first output, so it violates (8.43). -/
theorem claim_8_reneging_violated (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (interior U.levels) (marginalCost U du)) {w : Long}
    (hw : IsLevelMin B U δ 0 w) (hi : w.InSet (interior U.levels)) : promise B w.lo < 0 := by
  by_contra hcon
  have h1 := not_lt.1 hcon
  obtain ⟨m1, m2⟩ := claim_8_memory hU hdu hδ hw hi
  exact no_nonneg_promise hU hdu hδ hconv hi ((claim_8_recursive hU hδ).1 hw).1.2
    (equation_8_36 hdu hδ hw hi).2 h1 (h1.trans m2.le) m1 (claim_8_binding hU hdu hδ hw hi).2

/-- **p. 308** (Laffont-Martimort), for every agent with a convex marginal cost: the constraint
(8.43) binds after a low first output, so the continuation is then the static contract of Chapter 4
with zero reservation utility. -/
theorem claim_8_reneging_binds (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ (interior U.levels) (marginalCost U du)) {w : Long}
    (hw : IsRenegeMin B U δ w) (hi : w.InSet (interior U.levels)) :
    promise B w.lo = 0 ∧ w.lo = B.binding 0 := by
  have h0 : promise B w.lo = 0 := by
    by_contra hne
    have hpos : 0 < promise B w.lo := lt_of_le_of_ne hw.1.2.2 (Ne.symm hne)
    obtain ⟨e1, e2⟩ := renege_recursive hU hδ hw
    obtain ⟨⟨a1, -⟩, a3, a4⟩ := renege_variations hdu hδ hw hi
    obtain ⟨-, -, h4, -⟩ := (levelFeasible_iff hδ).1 hw.1.1
    have i1 := hi.2.1
    have i2 := hi.2.2
    have m2 := a4 hpos
    -- failure cannot be rewarded, neither now nor later
    have hmem : w.one.lo < w.one.hi := by
      by_contra hcon
      have hge : marginalCost U du w.one.hi ≤ marginalCost U du w.one.lo := by
        rcases (not_lt.1 hcon).eq_or_lt with h | h
        · rw [h]
        · exact ((marginalCost_lt_iff hU hdu hi.1.1 hi.1.2).2 h).le
      have hle : promise B w.hi ≤ promise B w.lo := by
        by_contra hgt
        have hgt := not_le.1 hgt
        have := a3 (hpos.trans hgt)
        rw [this, m2, e1, e2] at hge
        rw [e1] at i1
        rw [e2] at i2
        exact absurd ((footnote_8_7 (B := B) hU hdu i2 i1).2 hgt) (not_lt.2 hge)
      have := mul_le_mul_of_nonneg_left hle hδ.le
      linarith [B.spread_pos, not_lt.1 hcon]
    have hb := binding_of_min hU hdu hδ hw.1.1
      (F := RenegeFeasible B U δ) (fun v hv h1 h2 => ⟨hv, by rw [h1]; exact hw.1.2.1,
        by rw [h2]; exact hw.1.2.2⟩) hw.2 hi hmem
    exact no_nonneg_promise hU hdu hδ hconv hi e2 m2 hw.1.2.2 hw.1.2.1 hmem hb.2
  have := (renege_recursive hU hδ hw).2
  exact ⟨h0, by rwa [h0] at this⟩

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The quadratic example with two periods

Laffont and Martimort, (8.37)-(8.42) (p. 307), (8.50) and Proposition 8.4 (pp. 308-310), for
`h(u) = u + r u² / 2` on its increasing range `u ≥ -1/r`.

* `equation_8_37_8_42`: the optimal full-commitment contract in closed form, optimal among all
  long-term contracts and unique.
* `claim_8_renege_formulas`: the optimal renegation-proof contract of p. 309, likewise.
* `proposition_8_4`: the comparison of the two.

The proofs write the cost difference with any feasible contract as a sum of squares plus the slacks
of the constraints weighted by nonnegative multipliers.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

variable (B : Binary) (δ : ℝ)

/-- The part `ψ / (Δπ (1 + δ))` of the static reward that is paid in each period. -/
noncomputable def smoothed : ℝ := B.psi / (B.dp * (1 + δ))

/-- **The levels (8.37)-(8.42)** (Laffont-Martimort, p. 307) of the full-commitment contract. -/
noncomputable def commitLevels : Long :=
  ⟨⟨B.psi + (1 - B.p1) * smoothed B δ, B.psi - B.p1 * smoothed B δ⟩,
    ⟨B.psi + (1 - B.p1) * smoothed B δ + (1 - B.p1) * (B.psi / B.dp),
      B.psi + (1 - B.p1) * smoothed B δ - B.p1 * (B.psi / B.dp)⟩,
    ⟨B.psi - B.p1 * smoothed B δ + (1 - B.p1) * (B.psi / B.dp),
      B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)⟩⟩

/-- **The levels of p. 309** (Laffont-Martimort) of the renegation-proof contract. -/
noncomputable def renegeLevels : Long :=
  ⟨⟨B.psi + (1 - B.p1) * smoothed B δ, B.psi - B.p1 * (B.psi / B.dp)⟩,
    ⟨B.psi + (1 - B.p1) * smoothed B δ + (1 - B.p1) * (B.psi / B.dp),
      B.psi + (1 - B.p1) * smoothed B δ - B.p1 * (B.psi / B.dp)⟩,
    ⟨B.psi + (1 - B.p1) * (B.psi / B.dp), B.psi - B.p1 * (B.psi / B.dp)⟩⟩

/-- The weighted squared distance of two long-term contracts. -/
def sqDist (w v : Long) : ℝ :=
  pdv B δ .high ⟨⟨(w.one.hi - v.one.hi) ^ 2, (w.one.lo - v.one.lo) ^ 2⟩,
    ⟨(w.hi.hi - v.hi.hi) ^ 2, (w.hi.lo - v.hi.lo) ^ 2⟩,
    ⟨(w.lo.hi - v.lo.hi) ^ 2, (w.lo.lo - v.lo.lo) ^ 2⟩⟩

variable {B δ} {r : ℝ}

theorem smoothed_spec (hδ : 0 < δ) : 0 < smoothed B δ ∧
    B.psi / B.dp = (1 + δ) * smoothed B δ ∧ smoothed B δ < B.psi / B.dp := by
  have hd := B.dp_pos
  have h0 : 0 < smoothed B δ := div_pos B.psi_pos (mul_pos hd (by linarith))
  have h1 : B.psi / B.dp = (1 + δ) * smoothed B δ := by unfold smoothed; field_simp
  refine ⟨h0, h1, ?_⟩
  rw [h1]; linarith [mul_pos hδ h0]

theorem sqDist_spec (hδ : 0 < δ) (w v : Long) :
    0 ≤ sqDist B δ w v ∧ (sqDist B δ w v ≤ 0 → w = v) := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have e : sqDist B δ w v = B.p1 * (w.one.hi - v.one.hi) ^ 2 +
      (1 - B.p1) * (w.one.lo - v.one.lo) ^ 2 +
      (δ * B.p1 * B.p1 * (w.hi.hi - v.hi.hi) ^ 2 +
        δ * B.p1 * (1 - B.p1) * (w.hi.lo - v.hi.lo) ^ 2) +
      (δ * (1 - B.p1) * B.p1 * (w.lo.hi - v.lo.hi) ^ 2 +
        δ * (1 - B.p1) * (1 - B.p1) * (w.lo.lo - v.lo.lo) ^ 2) := by
    simp only [sqDist, pdv, Plan.high, Binary.prob, ↓reduceIte, Pair.mean]; ring
  have k1 := mul_nonneg hp.le (sq_nonneg (w.one.hi - v.one.hi))
  have k2 := mul_nonneg hq.le (sq_nonneg (w.one.lo - v.one.lo))
  have k3 := mul_nonneg (mul_pos (mul_pos hδ hp) hp).le (sq_nonneg (w.hi.hi - v.hi.hi))
  have k4 := mul_nonneg (mul_pos (mul_pos hδ hp) hq).le (sq_nonneg (w.hi.lo - v.hi.lo))
  have k5 := mul_nonneg (mul_pos (mul_pos hδ hq) hp).le (sq_nonneg (w.lo.hi - v.lo.hi))
  have k6 := mul_nonneg (mul_pos (mul_pos hδ hq) hq).le (sq_nonneg (w.lo.lo - v.lo.lo))
  rw [e]
  refine ⟨by linarith, fun h => ?_⟩
  have z : ∀ {a x y : ℝ}, 0 < a → a * (x - y) ^ 2 ≤ 0 → x = y := fun ha hx =>
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (le_of_mul_le_mul_left (by linarith) ha) (sq_nonneg _)))
  ext
  · exact z hp (by linarith)
  · exact z hq (by linarith)
  · exact z (mul_pos (mul_pos hδ hp) hp) (by linarith)
  · exact z (mul_pos (mul_pos hδ hp) hq) (by linarith)
  · exact z (mul_pos (mul_pos hδ hq) hp) (by linarith)
  · exact z (mul_pos (mul_pos hδ hq) hq) (by linarith)

/-- The cost of any contract against the levels (8.37)-(8.42): squares plus weighted slacks. -/
theorem commit_cost_identity (hr : 0 < r) (hδ : 0 < δ) (w : Long) :
    pdv B δ .high (w.map (quadUtility r hr).h) -
        pdv B δ .high ((commitLevels B δ).map (quadUtility r hr).h) =
      r / 2 * sqDist B δ w (commitLevels B δ) +
      (1 + r * B.psi) * (B.p1 * (w.one.hi + δ * promise B w.hi) +
        (1 - B.p1) * (w.one.lo + δ * promise B w.lo) - B.psi) +
      B.p1 * (1 - B.p1) * r * smoothed B δ * ((w.one.hi + δ * promise B w.hi) -
        (w.one.lo + δ * promise B w.lo) - B.psi / B.dp) +
      δ * B.p1 * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.hi.hi - w.hi.lo - B.psi / B.dp) +
      δ * (1 - B.p1) * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.lo.hi - w.lo.lo - B.psi / B.dp) := by
  simp only [sqDist, commitLevels, (smoothed_spec (B := B) hδ).2.1, quadUtility, pdv, Plan.high,
    Binary.prob, ↓reduceIte, Pair.mean, Long.map, Pair.map, promise]
  ring

/-- The cost of any contract against the renegation-proof levels of p. 309. -/
theorem renege_cost_identity (hr : 0 < r) (hδ : 0 < δ) (w : Long) :
    pdv B δ .high (w.map (quadUtility r hr).h) -
        pdv B δ .high ((renegeLevels B δ).map (quadUtility r hr).h) =
      r / 2 * sqDist B δ w (renegeLevels B δ) +
      (1 + r * B.psi - r * (B.p1 * (1 - B.p1) * (B.psi / B.dp - smoothed B δ))) *
        (B.p1 * (w.one.hi + δ * promise B w.hi) +
          (1 - B.p1) * (w.one.lo + δ * promise B w.lo) - B.psi) +
      B.p1 * (1 - B.p1) * r * ((1 - B.p1) * smoothed B δ + B.p1 * (B.psi / B.dp)) *
        ((w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) - B.psi / B.dp) +
      δ * B.p1 * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.hi.hi - w.hi.lo - B.psi / B.dp) +
      δ * (1 - B.p1) * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.lo.hi - w.lo.lo - B.psi / B.dp) +
      δ * ((1 - B.p1) * r * B.p1 * (B.psi / B.dp)) * promise B w.lo := by
  simp only [sqDist, renegeLevels, (smoothed_spec (B := B) hδ).2.1, quadUtility, pdv, Plan.high,
    Binary.prob, ↓reduceIte, Pair.mean, Long.map, Pair.map, promise]
  ring

theorem commit_promises (hδ : 0 < δ) :
    promise B (commitLevels B δ).hi = (1 - B.p1) * smoothed B δ ∧
      promise B (commitLevels B δ).lo = -(B.p1 * smoothed B δ) ∧
      promise B (renegeLevels B δ).hi = (1 - B.p1) * smoothed B δ ∧
      promise B (renegeLevels B δ).lo = 0 := by
  simp only [commitLevels, renegeLevels, (smoothed_spec (B := B) hδ).2.1, promise, Pair.mean]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The levels (8.37)-(8.42) are feasible iff they lie in the range of the utility function, that is
iff the lowest of them does. -/
theorem commit_feasible (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)) :
    LevelFeasible B (quadUtility r hr) δ 0 (commitLevels B δ) := by
  obtain ⟨h0, h1, -⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have a1 := mul_pos hp h0
  have a2 := mul_pos hq h0
  have a3 := mul_pos hp B.spread_pos
  have a4 := mul_pos hq B.spread_pos
  obtain ⟨e1, e2, -, -⟩ := commit_promises (B := B) hδ
  rw [levelFeasible_iff hδ, e1, e2]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [commitLevels, quadUtility, Set.mem_Ici]
  any_goals linarith

theorem renege_feasible (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * (B.psi / B.dp)) :
    RenegeFeasible B (quadUtility r hr) δ (renegeLevels B δ) := by
  obtain ⟨h0, h1, -⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have a1 := mul_pos hp h0
  have a2 := mul_pos hq h0
  have a3 := mul_pos hp B.spread_pos
  have a4 := mul_pos hq B.spread_pos
  obtain ⟨-, -, e1, e2⟩ := commit_promises (B := B) hδ
  unfold RenegeFeasible
  rw [levelFeasible_iff hδ, e1, e2]
  refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_, ?_⟩, a2.le, le_rfl⟩ <;>
    simp only [renegeLevels, quadUtility, Set.mem_Ici]
  any_goals linarith
  · exact le_of_eq (by rw [h1]; ring)
  · exact le_of_eq (by rw [h1]; ring)

/-- **(8.37)-(8.42)** (Laffont-Martimort, p. 307). For quadratic `h` with all levels in its
increasing range, the levels (8.37)-(8.42) are the unique optimum of the full problem (P) in
utility levels. The hypothesis `-1/r ≤ u̲₂(q̲)` is implicit in the book. -/
theorem commit_isLevelMin (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)) {w : Long} :
    IsLevelMin B (quadUtility r hr) δ 0 w ↔ w = commitLevels B δ := by
  obtain ⟨h0, -, -⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hf := commit_feasible hr hδ hrange
  have key : ∀ v, LevelFeasible B (quadUtility r hr) δ 0 v →
      r / 2 * sqDist B δ v (commitLevels B δ) ≤ pdv B δ .high (v.map (quadUtility r hr).h) -
        pdv B δ .high ((commitLevels B δ).map (quadUtility r hr).h) := by
    intro v hv
    obtain ⟨-, ⟨c1, c2⟩, c3, c4⟩ := (levelFeasible_iff hδ).1 hv
    rw [commit_cost_identity hr hδ]
    have m0 : 0 < 1 + r * B.psi := add_pos one_pos (mul_pos hr B.psi_pos)
    have m2 := mul_pos (mul_pos (mul_pos hp hq) hr) B.spread_pos
    have k1 := mul_nonneg m0.le (sub_nonneg.2 ((zero_add B.psi).symm.trans_le c4))
    have k2 := mul_nonneg (mul_pos (mul_pos (mul_pos hp hq) hr) h0).le (sub_nonneg.2 c3)
    have k3 := mul_nonneg (mul_pos (mul_pos hδ hp) m2).le (sub_nonneg.2 c1)
    have k4 := mul_nonneg (mul_pos (mul_pos hδ hq) m2).le (sub_nonneg.2 c2)
    linarith
  constructor
  · intro hw
    have h1 := key w hw.1
    have h2 := hw.2 _ hf
    refine (sqDist_spec (B := B) hδ w _).2 (le_of_mul_le_mul_left ?_ (half_pos hr))
    linarith
  · rintro rfl
    refine ⟨hf, fun v hv => ?_⟩
    have := key v hv
    have := mul_nonneg (half_pos hr).le (sqDist_spec (B := B) hδ v (commitLevels B δ)).1
    linarith

/-- **The renegation-proof contract of p. 309** (Laffont-Martimort), in utility levels: the unique
optimum under (8.17), (8.18), (8.43) and participation. -/
theorem renege_isMin (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * (B.psi / B.dp)) {w : Long} :
    IsRenegeMin B (quadUtility r hr) δ w ↔ w = renegeLevels B δ := by
  obtain ⟨h0, -, hlt⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hf := renege_feasible hr hδ hrange
  have m0 : 0 < 1 + r * B.psi - r * (B.p1 * (1 - B.p1) * (B.psi / B.dp - smoothed B δ)) := by
    have k1 := mul_le_mul_of_nonneg_left hrange hr.le
    rw [mul_neg, mul_one_div_cancel hr.ne'] at k1
    have k2 := mul_pos hr (mul_pos (mul_pos hp hq) h0)
    have k3 := mul_pos hr (mul_pos (mul_pos hp hp) B.spread_pos)
    linarith
  have key : ∀ v, RenegeFeasible B (quadUtility r hr) δ v →
      r / 2 * sqDist B δ v (renegeLevels B δ) ≤ pdv B δ .high (v.map (quadUtility r hr).h) -
        pdv B δ .high ((renegeLevels B δ).map (quadUtility r hr).h) := by
    rintro v ⟨hv, -, c5⟩
    obtain ⟨-, ⟨c1, c2⟩, c3, c4⟩ := (levelFeasible_iff hδ).1 hv
    rw [renege_cost_identity hr hδ]
    have m1 := mul_pos (mul_pos (mul_pos hp hq) hr)
      (add_pos (mul_pos hq h0) (mul_pos hp B.spread_pos))
    have m2 := mul_pos (mul_pos (mul_pos hp hq) hr) B.spread_pos
    have k1 := mul_nonneg m0.le (sub_nonneg.2 ((zero_add B.psi).symm.trans_le c4))
    have k2 := mul_nonneg m1.le (sub_nonneg.2 c3)
    have k3 := mul_nonneg (mul_pos (mul_pos hδ hp) m2).le (sub_nonneg.2 c1)
    have k4 := mul_nonneg (mul_pos (mul_pos hδ hq) m2).le (sub_nonneg.2 c2)
    have k5 := mul_nonneg (mul_pos hδ (mul_pos (mul_pos (mul_pos hq hr) hp) B.spread_pos)).le c5
    linarith
  constructor
  · intro hw
    have h1 := key w hw.1
    have h2 := hw.2 _ hf
    refine (sqDist_spec (B := B) hδ w _).2 (le_of_mul_le_mul_left ?_ (half_pos hr))
    linarith
  · rintro rfl
    refine ⟨hf, fun v hv => ?_⟩
    have := key v hv
    have := mul_nonneg (half_pos hr).le (sqDist_spec (B := B) hδ v (renegeLevels B δ)).1
    linarith

/-- **(8.37)-(8.42)** (Laffont-Martimort, p. 307), for contracts in transfers: `c` is optimal among
all long-term contracts iff its utilities are those printed, and such a contract exists. -/
theorem equation_8_37_8_42 (hr : 0 < r) (hδ : 0 < δ) (S : Pair)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)) :
    IsOptimal B (quadUtility r hr) δ 0 S ((commitLevels B δ).map (quadUtility r hr).h) ∧
      ∀ c, IsOptimal B (quadUtility r hr) δ 0 S c ↔ c.InSet (quadUtility r hr).transfers ∧
        c.map (quadUtility r hr).u = commitLevels B δ := by
  have h := (commit_isLevelMin (B := B) hr hδ hrange (w := commitLevels B δ)).2 rfl
  refine ⟨(isOptimal_map_h h.1.1).2 h, fun c => ⟨fun hc => ⟨hc.1.1, ?_⟩, fun hc => ?_⟩⟩
  · exact (commit_isLevelMin hr hδ hrange).1 ((isOptimal_iff_level hc.1.1).1 hc)
  · rw [isOptimal_iff_level hc.1, hc.2]; exact h

/-- **The solution of p. 309 and (8.50)** (Laffont-Martimort): `c` is optimal among all contracts
that keep an agent who may leave iff its utilities are those printed, and such a contract exists.
After a first success the utility of period 1 is the expected utility of period 2. -/
theorem claim_8_renege_formulas (hr : 0 < r) (hδ : 0 < δ) (S : Pair)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * (B.psi / B.dp)) :
    IsExitOptimal B (quadUtility r hr) δ S ((renegeLevels B δ).map (quadUtility r hr).h) ∧
      (∀ c, IsExitOptimal B (quadUtility r hr) δ S c ↔ c.InSet (quadUtility r hr).transfers ∧
        c.map (quadUtility r hr).u = renegeLevels B δ) ∧
      (renegeLevels B δ).one.hi = promise B (renegeLevels B δ).hi + B.psi ∧
      (renegeLevels B δ).one.hi = (renegeLevels B δ).hi.mean B.p1 := by
  have h := (renege_isMin (B := B) hr hδ hrange (w := renegeLevels B δ)).2 rfl
  have hL : (renegeLevels B δ).InSet (quadUtility r hr).levels := h.1.1.1
  refine ⟨(isExitOptimal_iff hδ hL.map_h).2 (by rwa [Long.map_u_map_h hL]),
    fun c => ⟨fun hc => ⟨hc.1.1, ?_⟩, fun hc => ?_⟩, ?_, ?_⟩
  · exact (renege_isMin hr hδ hrange).1 ((isExitOptimal_iff hδ hc.1.1).1 hc)
  · rw [isExitOptimal_iff hδ hc.1, hc.2]; exact h
  · rw [(commit_promises hδ).2.2.1]; simp only [renegeLevels]; ring
  · simp only [renegeLevels, Pair.mean]; ring

/-- **Proposition 8.4** (Laffont-Martimort, p. 310). Let `h` be quadratic, `cD` optimal among all
long-term contracts and `cR` optimal among those that keep an agent who may leave in period 2. Both
give the same utilities in period 1 after a high output and in period 2 after a high first output.
After a low first output the renegation-proof contract gives less in period 1 and more in period 2,
and the full-commitment contract violates (8.43). The hypothesis puts all levels in the increasing
range of `h`. -/
theorem proposition_8_4 (hr : 0 < r) (hδ : 0 < δ) {S : Pair} {cD cR : Long}
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp))
    (hD : IsOptimal B (quadUtility r hr) δ 0 S cD)
    (hR : IsExitOptimal B (quadUtility r hr) δ S cR) :
    let uD := cD.map (quadUtility r hr).u
    let uR := cR.map (quadUtility r hr).u
    (uR.one.hi = uD.one.hi ∧ uR.hi = uD.hi) ∧
      uR.one.lo < uD.one.lo ∧ uD.lo.hi < uR.lo.hi ∧ uD.lo.lo < uR.lo.lo ∧
      promise B uR.lo = 0 ∧ promise B uD.lo = -(B.p1 * B.psi / (B.dp * (1 + δ))) ∧
      promise B uD.lo < 0 := by
  intro uD uR
  obtain ⟨h0, -, hlt⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have a1 := mul_pos hp h0
  have a2 := mul_lt_mul_of_pos_left hlt hp
  have e1 : uD = commitLevels B δ := (((equation_8_37_8_42 hr hδ S hrange).2 cD).1 hD).2
  have e2 : uR = renegeLevels B δ :=
    (((claim_8_renege_formulas hr hδ S (by linarith)).2.1 cR).1 hR).2
  obtain ⟨-, p1, -, p2⟩ := commit_promises (B := B) hδ
  rw [e1, e2, p1, p2]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, rfl, ?_, by linarith⟩
  · simp only [commitLevels, renegeLevels]; linarith
  · simp only [commitLevels, renegeLevels]; linarith
  · simp only [commitLevels, renegeLevels]; linarith
  · unfold smoothed; ring

/-- The marginal cost of the quadratic agent is `h'(v) = 1 + r v`: it is convex, so the results of
`Reneging` for convex marginal costs apply to it. -/
theorem quad_marginalCost (hr : 0 < r) {v : ℝ} (hv : v ∈ (quadUtility r hr).levels) :
    marginalCost (quadUtility r hr) (fun x => 1 / Real.sqrt (1 + 2 * r * x)) v = 1 + r * v := by
  have h1 := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hv) hr.le
  rw [mul_neg, mul_one_div_cancel hr.ne'] at h1
  have e : 1 + 2 * r * (v + r * v ^ 2 / 2) = (1 + r * v) ^ 2 := by ring
  simp only [marginalCost, quadUtility, one_div_one_div]
  rw [e, Real.sqrt_sq (by linarith)]

theorem quad_marginalCost_convex (hr : 0 < r) :
    ConvexOn ℝ (interior (quadUtility r hr).levels)
      (marginalCost (quadUtility r hr) fun x => 1 / Real.sqrt (1 + 2 * r * x)) := by
  have hc : Convex ℝ (interior (quadUtility r hr).levels) :=
    (quadUtility r hr).levels_convex.interior
  refine ⟨hc, fun x hx y hy a b ha hb hab => ?_⟩
  rw [quad_marginalCost hr (interior_subset hx), quad_marginalCost hr (interior_subset hy),
    quad_marginalCost hr (interior_subset (hc hx hy ha hb hab))]
  refine le_of_eq ?_
  simp only [smul_eq_mul]
  linear_combination -hab

/-- The hypotheses of Proposition 8.4 hold for a concrete technology: with `π₀ = 1/4`, `π₁ = 3/4`,
`ψ = 1`, `r = 1/4` and `δ = 1/2` both optimal contracts exist. -/
theorem proposition_8_4_instance (S : Pair) : ∃ B : Binary, ∃ cD cR,
    IsOptimal B (quadUtility (1 / 4) (by norm_num)) (1 / 2) 0 S cD ∧
      IsExitOptimal B (quadUtility (1 / 4) (by norm_num)) (1 / 2) S cR ∧
      -(1 / (1 / 4 : ℝ)) ≤ B.psi - B.p1 * smoothed B (1 / 2) - B.p1 * (B.psi / B.dp) := by
  let B : Binary := ⟨1 / 4, 3 / 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h : -(1 / (1 / 4 : ℝ)) ≤ B.psi - B.p1 * smoothed B (1 / 2) - B.p1 * (B.psi / B.dp) := by
    simp only [B, smoothed, Binary.dp]; norm_num
  have h' : -(1 / (1 / 4 : ℝ)) ≤ B.psi - B.p1 * (B.psi / B.dp) := by
    simp only [B, Binary.dp]; norm_num
  exact ⟨B, _, _, (equation_8_37_8_42 _ (by norm_num) S h).1,
    (claim_8_renege_formulas _ (by norm_num) S h').1, h⟩

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hidden saving

Laffont and Martimort, Section 8.4.5 (pp. 310-313). The agent can save or borrow at the interest
rate `1 + R = 1/δ` without being observed, after he sees the first output and before he chooses
effort in period 2.

* `equation_8_51`: at the optimal contract of Proposition 8.3 a small positive saving is profitable.
* `equation_8_52`, `equation_8_53_8_54`: the agent's saving decision, and the replacement of any
  contract by a saving-proof one, for all joint deviations in effort and saving.
* `savingProof_iff`: the constraint (8.56) and the first-period constraint are equivalent to all
  joint deviations being unprofitable.
* `claim_8_double_deviation`, `claim_8_slack`: the agent who shirks saves, `s₀ > 0`, and the
  second-period incentive constraint is slack.
* `claim_8_slack_printed_false`: the printed bound `ψ / (δ Δπ)` on the spread is too large.
* `claim_8_saving_not_sequential`, `claim_8_saving_cost`: the optimal contract with saving is not
  sequentially optimal, and saving-proofness costs the principal strictly.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

variable (B : Binary) (U : Utility) (δ : ℝ)

/-- Saving `s` out of `t1` keeps all consumption levels admissible. -/
def CanSave (t1 : ℝ) (t2 : Pair) (s : ℝ) : Prop :=
  t1 - s ∈ U.transfers ∧ t2.hi + s / δ ∈ U.transfers ∧ t2.lo + s / δ ∈ U.transfers

/-- The agent's utility from the first output on, when he saves `s` (borrows if `s < 0`) and chooses
effort `e` in period 2: `u(t₁ - s) + δ E[u(t₂ + s/δ)] - δ ψ(e)` (pp. 310-312). -/
noncomputable def saveValue (t1 : ℝ) (t2 : Pair) (s : ℝ) (e : Bool) : ℝ :=
  U.u (t1 - s) + δ * ((t2.map fun t => U.u (t + s / δ)).mean (B.prob e) - B.disutility e)

/-- A strategy of effort and saving: effort in period 1, then saving and effort after each output.
-/
structure SavingPlan where
  /-- Effort in period 1. -/
  one : Bool
  /-- Saving after a high first output. -/
  sHi : ℝ
  /-- Effort in period 2 after a high first output. -/
  hi : Bool
  /-- Saving after a low first output. -/
  sLo : ℝ
  /-- Effort in period 2 after a low first output. -/
  lo : Bool

/-- The savings of a strategy are possible under the contract `c`. -/
def SavingPlan.Possible (c : Long) (P : SavingPlan) : Prop :=
  CanSave U δ c.one.hi c.hi P.sHi ∧ CanSave U δ c.one.lo c.lo P.sLo

/-- The agent's expected utility from a contract and a strategy of effort and saving. -/
noncomputable def savingValue (c : Long) (P : SavingPlan) : ℝ :=
  B.prob P.one * saveValue B U δ c.one.hi c.hi P.sHi P.hi +
    (1 - B.prob P.one) * saveValue B U δ c.one.lo c.lo P.sLo P.lo - B.disutility P.one

/-- `P` is a best strategy under `c` among all strategies of effort and saving. -/
def BestReply (c : Long) (P : SavingPlan) : Prop :=
  P.Possible U δ c ∧ ∀ P', P'.Possible U δ c → savingValue B U δ c P' ≤ savingValue B U δ c P

/-- High effort in both periods and no saving. -/
def SavingPlan.high : SavingPlan := ⟨true, 0, true, 0, true⟩

/-- **Saving-proof contracts** that induce high effort (p. 311): high effort without saving is a
best strategy among all strategies of effort and saving, and the agent accepts. -/
def SavingProof (U0 : ℝ) (c : Long) : Prop :=
  c.InSet U.transfers ∧ BestReply B U δ c .high ∧ U0 ≤ savingValue B U δ c .high

/-- The contract that pays what the agent consumes under `c` when he saves `sH` and `sL`. -/
noncomputable def absorb (c : Long) (sH sL : ℝ) : Long :=
  ⟨⟨c.one.hi - sH, c.one.lo - sL⟩, ⟨c.hi.hi + sH / δ, c.hi.lo + sH / δ⟩,
    ⟨c.lo.hi + sL / δ, c.lo.lo + sL / δ⟩⟩

variable {B U δ} {du : ℝ → ℝ} {U0 : ℝ}

theorem saveValue_zero (t1 : ℝ) (t2 : Pair) (e : Bool) : saveValue B U δ t1 t2 0 e =
    U.u t1 + δ * ((t2.map U.u).mean (B.prob e) - B.disutility e) := by
  simp [saveValue, Pair.map]

theorem canSave_zero {t1 : ℝ} {t2 : Pair} : CanSave U δ t1 t2 0 ↔
    t1 ∈ U.transfers ∧ t2.InSet U.transfers := by simp [CanSave, Pair.InSet]

theorem savingValue_noSaving (c : Long) (e : Plan) :
    savingValue B U δ c ⟨e.one, 0, e.hi, 0, e.lo⟩ = agentValue B δ (c.map U.u) e := by
  simp only [savingValue, saveValue_zero, agentValue, pdv, effortCost, Long.map, Pair.mean,
    Pair.map]
  ring

/-- Marginal utility decreases strictly on the interior of the transfers. -/
theorem du_anti (hU : U.RiskAverse) (hdu : U.HasMarginal du) {a b : ℝ}
    (ha : a ∈ interior U.transfers) (hb : b ∈ interior U.transfers) (hab : a < b) :
    du b < du a := by
  have := Utility.deriv_lt_of_strictConvex hU.u_strictConcave.neg (interior_subset ha)
    (interior_subset hb) hab (hdu a ha).1.neg (hdu b hb).1.neg
  linarith

theorem saveValue_hasDerivAt (hdu : U.HasMarginal du) (hδ : 0 < δ) {t1 s : ℝ} {t2 : Pair}
    (e : Bool) (h1 : t1 - s ∈ interior U.transfers) (h2 : t2.hi + s / δ ∈ interior U.transfers)
    (h3 : t2.lo + s / δ ∈ interior U.transfers) :
    HasDerivAt (fun s => saveValue B U δ t1 t2 s e)
      (-du (t1 - s) + (t2.map fun t => du (t + s / δ)).mean (B.prob e)) s := by
  have a1 : HasDerivAt (fun s => t1 - s) (-1) s := (hasDerivAt_id' s).const_sub t1
  have a2 : ∀ x : ℝ, HasDerivAt (fun s => x + s / δ) (1 / δ) s := fun x =>
    ((hasDerivAt_id' s).div_const δ).const_add x
  have b1 := (hdu _ h1).1.comp s a1
  have b2 := (hdu _ h2).1.comp s (a2 t2.hi)
  have b3 := (hdu _ h3).1.comp s (a2 t2.lo)
  refine (b1.add ((((b2.const_mul (B.prob e)).add (b3.const_mul (1 - B.prob e))).sub_const
    (B.disutility e)).const_mul δ)).congr_deriv ?_
  simp only [Pair.mean, Pair.map]
  field_simp

/-- A value that increases at zero saving can be raised by a small positive saving. -/
theorem exists_saving {t1 : ℝ} {t2 : Pair} {e : Bool} {D : ℝ}
    (h1 : t1 ∈ interior U.transfers) (h2 : t2.InSet (interior U.transfers))
    (hd : HasDerivAt (fun s => saveValue B U δ t1 t2 s e) D 0) (hD : 0 < D) :
    ∃ s, 0 < s ∧ CanSave U δ t1 t2 s ∧ saveValue B U δ t1 t2 0 e < saveValue B U δ t1 t2 s e := by
  have key : ∀ᶠ s in nhds (0 : ℝ), CanSave U δ t1 t2 s := by
    have c1 : ContinuousAt (fun s : ℝ => t1 - s) 0 := by fun_prop
    have c2 : ∀ x : ℝ, ContinuousAt (fun s : ℝ => x + s / δ) 0 := fun x => by fun_prop
    filter_upwards [c1.eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h1),
      (c2 t2.hi).eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h2.1),
      (c2 t2.lo).eventually_mem (by simpa using mem_interior_iff_mem_nhds.1 h2.2)] with s a b c
    exact ⟨a, b, c⟩
  by_contra hcon
  have := deriv_nonneg_of_right hd.neg (by
    filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s a b
    by_contra h
    exact hcon ⟨s, b, a, by simpa using h⟩)
  linarith

theorem inv_jensen {p a b : ℝ} (h0 : 0 < p) (h1 : p < 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    1 / (p * a + (1 - p) * b) < p * (1 / a) + (1 - p) * (1 / b) := by
  have hq := sub_pos.2 h1
  have hm : 0 < p * a + (1 - p) * b := add_pos (mul_pos h0 ha) (mul_pos hq hb)
  have h2 : 0 < p * (1 - p) * (a - b) ^ 2 :=
    mul_pos (mul_pos h0 hq) (pow_two_pos_of_ne_zero (sub_ne_zero.2 hab))
  have e : p * (1 / a) + (1 - p) * (1 / b) - 1 / (p * a + (1 - p) * b) =
      p * (1 - p) * (a - b) ^ 2 / (a * b * (p * a + (1 - p) * b)) := by
    field_simp; ring
  have := div_pos h2 (mul_pos (mul_pos ha hb) hm)
  linarith

/-- **(8.51)** (Laffont-Martimort, p. 310). Under the optimal contract of Proposition 8.3 the
marginal utility of income is higher in period 2 than in period 1 after each first output, by the
martingale property and Jensen's inequality. So a small positive saving raises the agent's
intertemporal utility. -/
theorem equation_8_51 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {S : Pair}
    {c : Long} (hc : IsOptimal B U δ U0 S c) (hi : (c.map U.u).InSet (interior U.levels)) :
    (0 < -du c.one.hi + (c.hi.map du).mean B.p1 ∧ 0 < -du c.one.lo + (c.lo.map du).mean B.p1) ∧
      (∃ s, 0 < s ∧ CanSave U δ c.one.hi c.hi s ∧
        saveValue B U δ c.one.hi c.hi 0 true < saveValue B U δ c.one.hi c.hi s true) ∧
      ∃ s, 0 < s ∧ CanSave U δ c.one.lo c.lo s ∧
        saveValue B U δ c.one.lo c.lo 0 true < saveValue B U δ c.one.lo c.lo s true := by
  obtain ⟨-, ⟨m1, m2⟩, ⟨b1, b2, -⟩⟩ := proposition_8_3 hU hdu hδ hc hi
  have hT := hc.1.1
  have hu : ∀ {t}, t ∈ U.transfers → marginalCost U du (U.u t) = 1 / du t := fun ht => by
    unfold marginalCost; rw [U.h_u _ ht]
  have hint : ∀ {t}, t ∈ U.transfers → U.u t ∈ interior U.levels → t ∈ interior U.transfers :=
    fun ht h => by have := U.h_mem_interior h; rwa [U.h_u _ ht] at this
  have key : ∀ (t1 : ℝ) (t2 : Pair), t1 ∈ U.transfers → t2.InSet U.transfers →
      U.u t1 ∈ interior U.levels → (t2.map U.u).InSet (interior U.levels) →
      (t2.map U.u).hi - (t2.map U.u).lo = B.psi / B.dp →
      marginalCost U du (U.u t1) = ((t2.map U.u).map (marginalCost U du)).mean B.p1 →
      0 < -du t1 + (t2.map du).mean B.p1 ∧ ∃ s, 0 < s ∧ CanSave U δ t1 t2 s ∧
        saveValue B U δ t1 t2 0 true < saveValue B U δ t1 t2 s true := by
    intro t1 t2 h1 h2 i1 i2 hsp hm
    have j1 := hint h1 i1
    have j2 : t2.InSet (interior U.transfers) := ⟨hint h2.1 i2.1, hint h2.2 i2.2⟩
    have p2 := (hdu _ j2.1).2
    have p3 := (hdu _ j2.2).2
    have hlt : t2.lo < t2.hi := by
      by_contra hcon
      have := U.u_strictMono.monotoneOn h2.1 h2.2 (not_lt.1 hcon)
      have hs := B.spread_pos
      rw [← hsp] at hs
      simp only [Pair.map] at hs; linarith
    have hne : 1 / du t2.hi ≠ 1 / du t2.lo :=
      (one_div_lt_one_div_of_lt p2 (du_anti hU hdu j2.2 j2.1 hlt)).ne'
    have hj := inv_jensen B.p1_pos B.p1_lt_one (one_div_pos.2 p2) (one_div_pos.2 p3) hne
    rw [hu h1] at hm
    have hm' : 1 / du t1 = B.p1 * (1 / du t2.hi) + (1 - B.p1) * (1 / du t2.lo) := by
      rw [hm, ← hu h2.1, ← hu h2.2]; rfl
    rw [← hm', one_div_one_div, one_div_one_div, one_div_one_div] at hj
    have hD : 0 < -du t1 + (t2.map du).mean B.p1 := by
      simp only [Pair.mean, Pair.map]; linarith
    refine ⟨hD, exists_saving j1 j2 (e := true) (saveValue_hasDerivAt hdu hδ true ?_ ?_ ?_) ?_⟩
    · simpa using j1
    · simpa using j2.1
    · simpa using j2.2
    · simpa [Binary.prob] using hD
  obtain ⟨r1, r2⟩ := key _ _ hT.1.1 hT.2.1 hi.1.1 hi.2.1 b1 m1
  obtain ⟨r3, r4⟩ := key _ _ hT.1.2 hT.2.2 hi.1.2 hi.2.2 b2 m2
  exact ⟨⟨r1, r3⟩, r2, r4⟩

/-! ### The saving decision -/

theorem canSave_convex {t1 : ℝ} {t2 : Pair} {x y a b : ℝ} (hx : CanSave U δ t1 t2 x)
    (hy : CanSave U δ t1 t2 y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    CanSave U δ t1 t2 (a * x + b * y) := by
  have hb' : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have := U.transfers_convex hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at this
    rwa [show t1 - (a * x + b * y) = a * (t1 - x) + b * (t1 - y) by rw [hb']; ring]
  · have := U.transfers_convex hx.2.1 hy.2.1 ha hb hab
    simp only [smul_eq_mul] at this
    rwa [show t2.hi + (a * x + b * y) / δ = a * (t2.hi + x / δ) + b * (t2.hi + y / δ) by
      rw [hb']; ring]
  · have := U.transfers_convex hx.2.2 hy.2.2 ha hb hab
    simp only [smul_eq_mul] at this
    rwa [show t2.lo + (a * x + b * y) / δ = a * (t2.lo + x / δ) + b * (t2.lo + y / δ) by
      rw [hb']; ring]

/-- The agent's objective is concave in his saving, strictly so under strict risk aversion (p.
311). -/
theorem saveValue_concave (hδ : 0 < δ) {t1 : ℝ} {t2 : Pair} (e : Bool) {x y a b : ℝ}
    (hx : CanSave U δ t1 t2 x) (hy : CanSave U δ t1 t2 y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * saveValue B U δ t1 t2 x e + b * saveValue B U δ t1 t2 y e ≤
        saveValue B U δ t1 t2 (a * x + b * y) e ∧
      (U.RiskAverse → x ≠ y → a * saveValue B U δ t1 t2 x e + b * saveValue B U δ t1 t2 y e <
        saveValue B U δ t1 t2 (a * x + b * y) e) := by
  have hb' : b = 1 - a := by linarith
  have hpr := B.prob_mem e
  have e1 : t1 - (a * x + b * y) = a * (t1 - x) + b * (t1 - y) := by rw [hb']; ring
  have e2 : ∀ z, z + (a * x + b * y) / δ = a * (z + x / δ) + b * (z + y / δ) := fun z => by
    rw [hb']; ring
  have c1 := U.u_concave.2 hx.1 hy.1 ha.le hb.le hab
  have c2 := U.u_concave.2 hx.2.1 hy.2.1 ha.le hb.le hab
  have c3 := U.u_concave.2 hx.2.2 hy.2.2 ha.le hb.le hab
  simp only [smul_eq_mul, ← e1, ← e2] at c1 c2 c3
  have k2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hδ.le hpr.1)
  have k3 := mul_le_mul_of_nonneg_left c3 (mul_nonneg hδ.le (sub_nonneg.2 hpr.2.le))
  have ed : δ * B.disutility e = a * (δ * B.disutility e) + b * (δ * B.disutility e) := by
    rw [hb']; ring
  constructor
  · simp only [saveValue, Pair.mean, Pair.map]
    linarith
  · intro hU hne
    have c1' := hU.u_strictConcave.2 hx.1 hy.1 (fun h => hne (by linarith)) ha hb hab
    simp only [smul_eq_mul, ← e1] at c1'
    simp only [saveValue, Pair.mean, Pair.map]
    linarith

/-- **(8.52)** (Laffont-Martimort, p. 311): a saving `s*` that is optimal given the effort `e` of
period 2 equalises the marginal utilities of income of the two periods; it is the only optimal
saving, so that saving is deterministic. The book writes the condition for high effort, `e = true`.
-/
theorem equation_8_52 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {t1 s : ℝ}
    {t2 : Pair} {e : Bool} (h1 : t1 - s ∈ interior U.transfers)
    (h2 : t2.hi + s / δ ∈ interior U.transfers) (h3 : t2.lo + s / δ ∈ interior U.transfers)
    (hmax : ∀ s', CanSave U δ t1 t2 s' →
      saveValue B U δ t1 t2 s' e ≤ saveValue B U δ t1 t2 s e) :
    du (t1 - s) = (t2.map fun t => du (t + s / δ)).mean (B.prob e) ∧
      ∀ s', CanSave U δ t1 t2 s' →
        saveValue B U δ t1 t2 s e ≤ saveValue B U δ t1 t2 s' e → s' = s := by
  have hs : CanSave U δ t1 t2 s := ⟨interior_subset h1, interior_subset h2, interior_subset h3⟩
  constructor
  · have hd := saveValue_hasDerivAt (B := B) hdu hδ e h1 h2 h3
    have hloc : IsLocalMax (fun s => saveValue B U δ t1 t2 s e) s := by
      have c1 : ContinuousAt (fun s : ℝ => t1 - s) s := by fun_prop
      have c2 : ∀ x : ℝ, ContinuousAt (fun s : ℝ => x + s / δ) s := fun x => by fun_prop
      filter_upwards [c1.eventually_mem (mem_interior_iff_mem_nhds.1 h1),
        (c2 t2.hi).eventually_mem (mem_interior_iff_mem_nhds.1 h2),
        (c2 t2.lo).eventually_mem (mem_interior_iff_mem_nhds.1 h3)] with s' a b c
      exact hmax s' ⟨a, b, c⟩
    have := hloc.hasDerivAt_eq_zero hd
    linarith
  · intro s' hs' hle
    by_contra hne
    have := (saveValue_concave (B := B) hδ e hs' hs (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)).2 hU hne
    have := hmax _ (canSave_convex hs' hs (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num))
    linarith

/-! ### Saving-proof contracts -/

theorem absorb_canSave {c : Long} {sH sL x : ℝ} :
    (CanSave U δ (absorb δ c sH sL).one.hi (absorb δ c sH sL).hi x ↔
        CanSave U δ c.one.hi c.hi (sH + x)) ∧
      (CanSave U δ (absorb δ c sH sL).one.lo (absorb δ c sH sL).lo x ↔
        CanSave U δ c.one.lo c.lo (sL + x)) := by
  simp only [CanSave, absorb, sub_sub, add_assoc, add_div, and_self]

theorem absorb_value {c : Long} {sH sL x : ℝ} {e : Bool} :
    saveValue B U δ (absorb δ c sH sL).one.hi (absorb δ c sH sL).hi x e =
        saveValue B U δ c.one.hi c.hi (sH + x) e ∧
      saveValue B U δ (absorb δ c sH sL).one.lo (absorb δ c sH sL).lo x e =
        saveValue B U δ c.one.lo c.lo (sL + x) e := by
  simp only [saveValue, absorb, Pair.map, sub_sub, add_assoc, add_div, and_self]

/-- **Saving-proof contracts are without loss of generality, (8.53)-(8.54)** (Laffont-Martimort,
p. 311). Let `P` be the agent's best strategy of effort and saving under any contract `c`. The
contract that pays him directly what he consumes makes the same efforts with zero saving a best
strategy among **all** joint deviations, gives the same consumption and utility, and has the same
expected discounted cost after each first output for every effort of period 2. -/
theorem equation_8_53_8_54 (hδ : 0 < δ) {c : Long} {P : SavingPlan} (hP : BestReply B U δ c P) :
    let c' := absorb δ c P.sHi P.sLo
    c'.InSet U.transfers ∧ BestReply B U δ c' ⟨P.one, 0, P.hi, 0, P.lo⟩ ∧
      savingValue B U δ c' ⟨P.one, 0, P.hi, 0, P.lo⟩ = savingValue B U δ c P ∧
      (∀ p, c'.one.hi + δ * c'.hi.mean p = c.one.hi + δ * c.hi.mean p ∧
        c'.one.lo + δ * c'.lo.mean p = c.one.lo + δ * c.lo.mean p) ∧
      ∀ (S : Pair) (e : Plan), profit B δ S c' e = profit B δ S c e := by
  intro c'
  have hcost : ∀ p, c'.one.hi + δ * c'.hi.mean p = c.one.hi + δ * c.hi.mean p ∧
      c'.one.lo + δ * c'.lo.mean p = c.one.lo + δ * c.lo.mean p := fun p => by
    simp only [c', absorb, Pair.mean]
    constructor <;> field_simp <;> ring
  have hval : ∀ Q : SavingPlan, savingValue B U δ c' Q =
      savingValue B U δ c ⟨Q.one, P.sHi + Q.sHi, Q.hi, P.sLo + Q.sLo, Q.lo⟩ := fun Q => by
    simp only [savingValue, c', absorb_value.1, absorb_value.2]
  refine ⟨?_, ⟨?_, fun Q hQ => ?_⟩, ?_, hcost, fun S e => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hP.1
    exact ⟨⟨a1, b1⟩, ⟨a2, a3⟩, ⟨b2, b3⟩⟩
  · exact ⟨absorb_canSave.1.2 (by rw [add_zero]; exact hP.1.1),
      absorb_canSave.2.2 (by rw [add_zero]; exact hP.1.2)⟩
  · rw [hval, hval]
    simp only [add_zero]
    exact hP.2 _ ⟨absorb_canSave.1.1 hQ.1, absorb_canSave.2.1 hQ.2⟩
  · rw [hval]; simp only [add_zero]
  · have hpdv : ∀ x : Long, pdv B δ e x = B.prob e.one * (x.one.hi + δ * x.hi.mean (B.prob e.hi)) +
        (1 - B.prob e.one) * (x.one.lo + δ * x.lo.mean (B.prob e.lo)) := fun x => by
      simp only [pdv, Pair.mean]; ring
    unfold profit
    rw [hpdv, hpdv, (hcost _).1, (hcost _).2]

/-- **(8.56)** (Laffont-Martimort, p. 312) and the first-period constraint. A contract is
saving-proof iff after each first output high effort without saving is at least as good as
**every** saving with either effort, and the first-period incentive and participation constraints
hold for the resulting utilities. -/
theorem savingProof_iff {c : Long} (hc : c.InSet U.transfers) :
    SavingProof B U δ U0 c ↔
      ((∀ s e, CanSave U δ c.one.hi c.hi s →
          saveValue B U δ c.one.hi c.hi s e ≤ saveValue B U δ c.one.hi c.hi 0 true) ∧
        ∀ s e, CanSave U δ c.one.lo c.lo s →
          saveValue B U δ c.one.lo c.lo s e ≤ saveValue B U δ c.one.lo c.lo 0 true) ∧
      B.psi / B.dp ≤ saveValue B U δ c.one.hi c.hi 0 true - saveValue B U δ c.one.lo c.lo 0 true ∧
      U0 + B.psi ≤ B.p1 * saveValue B U δ c.one.hi c.hi 0 true +
        (1 - B.p1) * saveValue B U δ c.one.lo c.lo 0 true := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  have hdp : B.dp = B.p1 - B.p0 := rfl
  have z1 : CanSave U δ c.one.hi c.hi 0 := canSave_zero.2 ⟨hc.1.1, hc.2.1⟩
  have z2 : CanSave U δ c.one.lo c.lo 0 := canSave_zero.2 ⟨hc.1.2, hc.2.2⟩
  set WH := saveValue B U δ c.one.hi c.hi 0 true with hWH
  set WL := saveValue B U δ c.one.lo c.lo 0 true with hWL
  have hh : savingValue B U δ c .high = B.p1 * WH + (1 - B.p1) * WL - B.psi := by
    simp [savingValue, SavingPlan.high, Binary.prob, Binary.disutility, hWH, hWL]
  unfold SavingProof BestReply
  rw [hh, div_le_iff₀ hd, hdp]
  constructor
  · rintro ⟨-, ⟨-, h1⟩, h2⟩
    refine ⟨⟨fun s e hs => ?_, fun s e hs => ?_⟩, ?_, by linarith⟩
    · have := h1 ⟨true, s, e, 0, true⟩ ⟨hs, z2⟩
      simp only [savingValue, Binary.prob, Binary.disutility, ↓reduceIte] at this
      exact le_of_mul_le_mul_left (by linarith) hp
    · have := h1 ⟨true, 0, true, s, e⟩ ⟨z1, hs⟩
      simp only [savingValue, Binary.prob, Binary.disutility, ↓reduceIte] at this
      exact le_of_mul_le_mul_left (by linarith) hq
    · have := h1 ⟨false, 0, true, 0, true⟩ ⟨z1, z2⟩
      simp only [savingValue, Binary.prob, Binary.disutility, Bool.false_eq_true,
        ↓reduceIte] at this
      linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨hc, ⟨⟨z1, z2⟩, fun P hP => ?_⟩, by linarith⟩
    have hpr := B.prob_mem P.one
    have k1 := mul_le_mul_of_nonneg_left (h1 _ P.hi hP.1) hpr.1
    have k2 := mul_le_mul_of_nonneg_left (h2 _ P.lo hP.2) (sub_nonneg.2 hpr.2.le)
    have : savingValue B U δ c P ≤
        B.prob P.one * WH + (1 - B.prob P.one) * WL - B.disutility P.one := by
      unfold savingValue; linarith
    refine this.trans ?_
    cases P.one <;> simp only [Binary.prob, Binary.disutility, ↓reduceIte, Bool.false_eq_true,
      le_refl]
    linarith

/-- A saving-proof contract satisfies the constraints of the problem without saving. -/
theorem SavingProof.incentiveFeasible {c : Long} (hc : SavingProof B U δ U0 c) :
    IncentiveFeasible B U δ U0 c := by
  have e : savingValue B U δ c .high = agentValue B δ (c.map U.u) .high :=
    savingValue_noSaving c .high
  refine ⟨hc.1, fun e' => ?_, by rw [← e]; exact hc.2.2⟩
  rw [← savingValue_noSaving, ← e]
  exact hc.2.1.2 _ ⟨canSave_zero.2 ⟨hc.1.1.1, hc.1.2.1⟩, canSave_zero.2 ⟨hc.1.1.2, hc.1.2.2⟩⟩

/-- **(8.53) and (8.55)** (Laffont-Martimort, p. 311): a saving-proof contract with interior
transfers equalises expected marginal utilities, `u'(t₁(q₁)) = E[u'(t₂(q₁, q̃₂))]`, that is
`1/h'(u₁) = E[1/h'(ũ₂)]`. -/
theorem equation_8_55 (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {c : Long}
    (hc : SavingProof B U δ U0 c) (hi : c.InSet (interior U.transfers)) :
    (du c.one.hi = (c.hi.map du).mean B.p1 ∧ du c.one.lo = (c.lo.map du).mean B.p1) ∧
      1 / marginalCost U du (U.u c.one.hi) =
        (c.hi.map fun t => 1 / marginalCost U du (U.u t)).mean B.p1 ∧
      1 / marginalCost U du (U.u c.one.lo) =
        (c.lo.map fun t => 1 / marginalCost U du (U.u t)).mean B.p1 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := (savingProof_iff hc.1).1 hc
  have a := (equation_8_52 hU hdu hδ (e := true) (s := 0) (by simpa using hi.1.1)
    (by simpa using hi.2.1.1) (by simpa using hi.2.1.2) fun s hs => h1 s true hs).1
  have b := (equation_8_52 hU hdu hδ (e := true) (s := 0) (by simpa using hi.1.2)
    (by simpa using hi.2.2.1) (by simpa using hi.2.2.2) fun s hs => h2 s true hs).1
  have a' : du c.one.hi = (c.hi.map du).mean B.p1 := by
    simpa [Pair.map, Binary.prob] using a
  have b' : du c.one.lo = (c.lo.map du).mean B.p1 := by
    simpa [Pair.map, Binary.prob] using b
  have hT := hc.1
  have hu : ∀ {t}, t ∈ U.transfers → 1 / marginalCost U du (U.u t) = du t := fun ht => by
    unfold marginalCost; rw [U.h_u _ ht, one_div_one_div]
  refine ⟨⟨a', b'⟩, ?_, ?_⟩
  · rw [hu hT.1.1, a']; simp only [Pair.mean, Pair.map]; rw [hu hT.2.1.1, hu hT.2.1.2]
  · rw [hu hT.1.2, b']; simp only [Pair.mean, Pair.map]; rw [hu hT.2.2.1, hu hT.2.2.2]

/-- **`s₀* > 0`** (Laffont-Martimort, p. 312). Let the second-period contract reward success and
satisfy the saving-proofness condition (8.53). If the agent plans to shirk in period 2, saving pays:
some positive saving beats zero, and every optimal saving `s₀*` is positive. -/
theorem claim_8_double_deviation (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    {t1 : ℝ} {t2 : Pair} (h1 : t1 ∈ interior U.transfers) (h2 : t2.InSet (interior U.transfers))
    (hlt : t2.lo < t2.hi) (hsp : du t1 = (t2.map du).mean B.p1) :
    (∃ s, 0 < s ∧ CanSave U δ t1 t2 s ∧
        saveValue B U δ t1 t2 0 false < saveValue B U δ t1 t2 s false) ∧
      ∀ s0, CanSave U δ t1 t2 s0 → (∀ s, CanSave U δ t1 t2 s →
        saveValue B U δ t1 t2 s false ≤ saveValue B U δ t1 t2 s0 false) → 0 < s0 := by
  have hdlt := du_anti hU hdu h2.2 h2.1 hlt
  have hD : 0 < -du (t1 - 0) + (t2.map fun t => du (t + 0 / δ)).mean (B.prob false) := by
    have := mul_pos (sub_pos.2 B.p0_lt_p1) (sub_pos.2 hdlt)
    simp only [sub_zero, zero_div, add_zero, hsp, Pair.mean, Pair.map, Binary.prob,
      Bool.false_eq_true, ↓reduceIte]
    linarith
  obtain ⟨s, k1, k2, k3⟩ := exists_saving (B := B) (e := false) h1 h2
    (saveValue_hasDerivAt hdu hδ false (by simpa using h1) (by simpa using h2.1)
      (by simpa using h2.2)) hD
  refine ⟨⟨s, k1, k2, k3⟩, fun s0 hs0 hmax => ?_⟩
  by_contra hcon
  have hle := not_lt.1 hcon
  have h5 := hmax s k2
  rcases hle.eq_or_lt with h | h
  · rw [h] at h5; linarith
  · have hpos : 0 < s - s0 := by linarith
    have e : s / (s - s0) * s0 + -s0 / (s - s0) * s = 0 := by field_simp; ring
    have := (saveValue_concave (B := B) hδ false hs0 k2 (a := s / (s - s0)) (b := -s0 / (s - s0))
      (div_pos k1 hpos) (div_pos (by linarith) hpos) (by field_simp; ring)).1
    rw [e] at this
    have hw : s / (s - s0) + -s0 / (s - s0) = 1 := by field_simp; ring
    have hm := mul_le_mul_of_nonneg_left h5 (div_pos k1 hpos).le
    have hb : -s0 / (s - s0) = 1 - s / (s - s0) := by linarith
    rw [hb] at this
    linarith

/-- **The slack second-period incentive constraint** (Laffont-Martimort, p. 312): in a saving-proof
contract the second-period spread is strictly larger than `ψ / Δπ` after both first outputs. The
book prints `ψ / (δ Δπ)`; see `claim_8_slack_printed_false`. -/
theorem claim_8_slack (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ) {c : Long}
    (hc : SavingProof B U δ U0 c) (hi : c.InSet (interior U.transfers)) :
    B.psi / B.dp < U.u c.hi.hi - U.u c.hi.lo ∧ B.psi / B.dp < U.u c.lo.hi - U.u c.lo.lo := by
  obtain ⟨⟨a, b⟩, -⟩ := equation_8_55 hU hdu hδ hc hi
  obtain ⟨⟨h1, h2⟩, -⟩ := (savingProof_iff hc.1).1 hc
  obtain ⟨-, ⟨f1, f2⟩, -⟩ := (levelFeasible_iff hδ).1 hc.incentiveFeasible.levels
  have hd := B.dp_pos
  have hdp : B.dp = B.p1 - B.p0 := rfl
  have key : ∀ (t1 : ℝ) (t2 : Pair), t1 ∈ interior U.transfers → t2.InSet (interior U.transfers) →
      du t1 = (t2.map du).mean B.p1 → B.psi / B.dp ≤ U.u t2.hi - U.u t2.lo →
      (∀ s e, CanSave U δ t1 t2 s → saveValue B U δ t1 t2 s e ≤ saveValue B U δ t1 t2 0 true) →
      B.psi / B.dp < U.u t2.hi - U.u t2.lo := by
    intro t1 t2 i1 i2 hs hf hall
    have hlt : t2.lo < t2.hi := by
      by_contra hcon
      have := U.u_strictMono.monotoneOn (interior_subset i2.1) (interior_subset i2.2)
        (not_lt.1 hcon)
      linarith [B.spread_pos]
    obtain ⟨⟨s, -, k2, k3⟩, -⟩ := claim_8_double_deviation (B := B) hU hdu hδ i1 i2 hlt hs
    have h := k3.trans_le (hall s false k2)
    rw [saveValue_zero, saveValue_zero] at h
    simp only [Pair.mean, Pair.map, Binary.prob, Binary.disutility, Bool.false_eq_true,
      ↓reduceIte] at h
    rw [div_lt_iff₀ hd, hdp]
    refine lt_of_mul_lt_mul_left ?_ hδ.le
    linarith
  exact ⟨key _ _ hi.1.1 hi.2.1 a f1 h1, key _ _ hi.1.2 hi.2.2 b f2 h2⟩

/-- **A contract with saving is not sequentially optimal** (Laffont-Martimort, pp. 312-313). Once
the first output is realised and zero saving has been made, another second-period contract keeps the
promise to the agent, still induces effort, and costs the principal strictly less. -/
theorem claim_8_saving_not_sequential (hU : U.RiskAverse) (hdu : U.HasMarginal du) (hδ : 0 < δ)
    {c : Long} (hc : SavingProof B U δ U0 c) (hi : c.InSet (interior U.transfers)) :
    (∃ t, B.IncentiveFeasible U (promise B (c.hi.map U.u)) t ∧ t.mean B.p1 < c.hi.mean B.p1) ∧
      ∃ t, B.IncentiveFeasible U (promise B (c.lo.map U.u)) t ∧ t.mean B.p1 < c.lo.mean B.p1 := by
  obtain ⟨s1, s2⟩ := claim_8_slack hU hdu hδ hc hi
  have key : ∀ t2 : Pair, t2.InSet U.transfers → B.psi / B.dp < U.u t2.hi - U.u t2.lo →
      ∃ t, B.IncentiveFeasible U (promise B (t2.map U.u)) t ∧ t.mean B.p1 < t2.mean B.p1 := by
    intro t2 ht hs
    have hL : (t2.map U.u).InSet U.levels := ⟨U.u_mem _ ht.1, U.u_mem _ ht.2⟩
    obtain ⟨f, m⟩ := binding_available (B := B) hL hs.le
    have hb := Binary.binding_cheapest m f
    refine ⟨_, (Binary.binding_isCostMin m).1, ?_⟩
    by_contra hcon
    have := hb.2 hU (by rw [Binary.map_h_map_u ht]; exact not_lt.1 hcon)
    have e : (t2.map U.u).hi - (t2.map U.u).lo = B.psi / B.dp := by
      rw [this]; exact B.binding_spread _
    simp only [Pair.map] at e
    linarith
  exact ⟨key _ hc.1.2.1 s1, key _ hc.1.2.2 s2⟩

/-- **p. 312** (Laffont-Martimort): saving "raises the agency cost of implementing a high effort".
Every saving-proof contract that induces high effort gives the principal strictly less than the
optimal contract without saving. -/
theorem claim_8_saving_cost (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hdu : U.HasMarginal du)
    (hδ : 0 < δ) {S : Pair} {c c' : Long} (hc : IsOptimal B U δ U0 S c)
    (hi : (c.map U.u).InSet (interior U.levels)) (hc' : SavingProof B U δ U0 c') :
    profit B δ S c' .high < profit B δ S c .high := by
  refine lt_of_le_of_ne (hc.2 _ hc'.incentiveFeasible) fun h => ?_
  have hopt : IsOptimal B U δ U0 S c' :=
    ⟨hc'.incentiveFeasible, fun d hd => (hc.2 d hd).trans h.ge⟩
  have e : c' = c := (existsUnique_optimal hU hcl hδ ⟨c, hc.1⟩ S).unique hopt hc
  subst e
  obtain ⟨-, ⟨s, -, k1, k2⟩, -⟩ := equation_8_51 hU hdu hδ hc hi
  exact absurd (((savingProof_iff hc'.1).1 hc').1.1 s true k1) (not_le.2 k2)

/-- The continuation contract of the counterexample, for constant absolute risk aversion `1`: it
pays `-log y` in period 1 and `-log (5y/24)` or `-log (27y/8)` in period 2. -/
noncomputable def slackPair (y : ℝ) : Pair := ⟨-Real.log (5 * y / 24), -Real.log (27 * y / 8)⟩

/-- **The printed bound on the spread is false** (Laffont-Martimort, p. 312: "Simplifying, we get
finally `u(t₂(q₁, q̄)) - u(t₂(q₁, q̲)) > ψ / (δ Δπ)`"). With `u(t) = 1 - exp(-t)`, `δ = 1/2`, `π₀ =
0`, `π₁ = 3/4` and `ψ = 3/200` there is a saving-proof contract, accepted with zero reservation
utility, whose spread after a high first output is below `ψ / (δ Δπ)`. The correct bound is `ψ /
Δπ`. -/
theorem claim_8_slack_printed_false : ∃ B : Binary, ∃ c : Long,
    SavingProof B (caraUtility 1 one_pos) (1 / 2) 0 c ∧
      (caraUtility 1 one_pos).u c.hi.hi - (caraUtility 1 one_pos).u c.hi.lo <
        B.psi / (1 / 2 * B.dp) := by
  let B : Binary := ⟨0, 3 / 4, 3 / 200, by norm_num, by norm_num, by norm_num, by norm_num⟩
  set U := caraUtility 1 one_pos with hUdef
  have hT : ∀ t, t ∈ U.transfers := fun t => Set.mem_univ t
  have hu : ∀ t, U.u t = 1 - Real.exp (-t) := fun t => by
    change (1 - Real.exp (-(1 * t))) / 1 = _
    rw [one_mul, div_one]
  -- values in terms of z = exp s
  have hval : ∀ y : ℝ, 0 < y → ∀ s e, saveValue B U (1 / 2) (-Real.log y) (slackPair y) s e =
      1 - y * Real.exp s + 1 / 2 * (1 - (B.prob e * (5 * y / 24) + (1 - B.prob e) * (27 * y / 8)) /
        Real.exp s ^ 2 - B.disutility e) := by
    intro y hy s e
    have hz := Real.exp_pos s
    have e1 : Real.exp (-(-Real.log y - s)) = y * Real.exp s := by
      rw [show -(-Real.log y - s) = Real.log y + s by ring, Real.exp_add, Real.exp_log hy]
    have e2 : ∀ x : ℝ, 0 < x → Real.exp (-(-Real.log x + s / (1 / 2))) = x / Real.exp s ^ 2 := by
      intro x hx
      rw [show -(-Real.log x + s / (1 / 2)) = Real.log x - (s + s) by ring, Real.exp_sub,
        Real.exp_log hx, Real.exp_add, sq]
    simp only [saveValue, hu, slackPair, Pair.mean, Pair.map, e1]
    rw [e2 _ (by positivity), e2 _ (by positivity)]
    ring
  have hzero : ∀ y : ℝ, 0 < y → saveValue B U (1 / 2) (-Real.log y) (slackPair y) 0 true =
      3 / 2 - 3 / 2 * y - 3 / 400 := by
    intro y hy
    rw [hval y hy]
    simp only [B, Binary.prob, Binary.disutility, ↓reduceIte, Real.exp_zero]
    ring
  have hall : ∀ y : ℝ, 1 / 100 ≤ y → ∀ s e, saveValue B U (1 / 2) (-Real.log y) (slackPair y) s e ≤
      saveValue B U (1 / 2) (-Real.log y) (slackPair y) 0 true := by
    intro y hy s e
    have hy0 : 0 < y := by linarith
    have hz := Real.exp_pos s
    rw [hzero y hy0, hval y hy0]
    set z := Real.exp s
    cases e <;> simp only [B, Binary.prob, Binary.disutility, ↓reduceIte, Bool.false_eq_true]
    · have k : 9 / 4 ≤ z + 27 / (16 * z ^ 2) := by
        have : z + 27 / (16 * z ^ 2) - 9 / 4 = (z - 3 / 2) ^ 2 * (z + 3 / 4) / z ^ 2 := by
          field_simp; ring
        have h0 : 0 ≤ (z - 3 / 2) ^ 2 * (z + 3 / 4) / z ^ 2 := by positivity
        linarith
      have k2 := mul_le_mul_of_nonneg_left k hy0.le
      have e3 : y * (z + 27 / (16 * z ^ 2)) = y * z + 1 / 2 * (27 * y / 8 / z ^ 2) := by
        field_simp; ring
      have e4 : (0 * (5 * y / 24) + (1 - 0) * (27 * y / 8)) / z ^ 2 = 27 * y / 8 / z ^ 2 := by ring
      rw [e4]; linarith
    · have k : 3 / 2 ≤ z + 1 / (2 * z ^ 2) := by
        have : z + 1 / (2 * z ^ 2) - 3 / 2 = (z - 1) ^ 2 * (2 * z + 1) / (2 * z ^ 2) := by
          field_simp; ring
        have h0 : 0 ≤ (z - 1) ^ 2 * (2 * z + 1) / (2 * z ^ 2) := by positivity
        linarith
      have k2 := mul_le_mul_of_nonneg_left k hy0.le
      have e3 : y * (z + 1 / (2 * z ^ 2)) = y * z + 1 / 2 * (y / z ^ 2) := by field_simp
      have e4 : (3 / 4 * (5 * y / 24) + (1 - 3 / 4) * (27 * y / 8)) / z ^ 2 = y / z ^ 2 := by ring
      rw [e4]; linarith
  let c : Long := ⟨⟨-Real.log (1 / 100), -Real.log (3 / 100)⟩, slackPair (1 / 100),
    slackPair (3 / 100)⟩
  have hc : c.InSet U.transfers := ⟨⟨hT _, hT _⟩, ⟨hT _, hT _⟩, ⟨hT _, hT _⟩⟩
  refine ⟨B, c, (savingProof_iff hc).2 ⟨⟨fun s e _ => hall _ (by norm_num) s e,
    fun s e _ => hall _ (by norm_num) s e⟩, ?_, ?_⟩, ?_⟩
  · simp only [c]
    rw [hzero _ (by norm_num), hzero _ (by norm_num)]
    simp only [B, Binary.dp]; norm_num
  · simp only [c]
    rw [hzero _ (by norm_num), hzero _ (by norm_num)]
    simp only [B]; norm_num
  · simp only [c, slackPair, hu, neg_neg]
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    simp only [B, Binary.dp]; norm_num

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Expected discounted sums over histories of outputs

The probability tools of Section 8.4.6. A history is the list of past outputs, the oldest first
(`true` for the high output). `p h` is the probability of a high output after the history `h`; it
may depend on `h`, because the agent's effort does.

* `expect p n f`: the expectation of `f` over the histories of length `n`.
* `disc δ p f`: the expected discounted sum `E ∑ δⁿ f(hₙ)`; `Abs δ p f`: it converges absolutely.
* `disc_succ`: the recursion that separates the first period.
* `discN_add_le`: the iteration of a Bellman inequality; `disc_tail`: the tail of the sum.
* `disc_sq_le`: Jensen's inequality for discounted sums.
-/

namespace Incentives.FullCommitment

/-- The part of a function of histories that follows the first output `b`. -/
def after {α : Type} (b : Bool) (f : List Bool → α) : List Bool → α := fun h => f (b :: h)

/-- The part of a function of histories that follows the history `h`. -/
def from' {α : Type} (h : List Bool) (f : List Bool → α) : List Bool → α := fun k => f (h ++ k)

/-- Join a first value and two functions of the later history. -/
def glue {α : Type} (a : α) (f g : List Bool → α) : List Bool → α
  | [] => a
  | true :: h => f h
  | false :: h => g h

/-- The expectation of `f` over the outputs of the first `n` periods. -/
def expect : ℕ → (List Bool → ℝ) → (List Bool → ℝ) → ℝ
  | 0, _, f => f []
  | n + 1, p, f => p [] * expect n (after true p) (after true f) +
      (1 - p []) * expect n (after false p) (after false f)

/-- All values of `p` are probabilities. -/
def IsProb (p : List Bool → ℝ) : Prop := ∀ h, 0 ≤ p h ∧ p h ≤ 1

/-- The expected discounted sum over all periods. -/
noncomputable def disc (δ : ℝ) (p f : List Bool → ℝ) : ℝ := ∑' n, δ ^ n * expect n p f

/-- The expected discounted sum converges absolutely. -/
def Abs (δ : ℝ) (p f : List Bool → ℝ) : Prop :=
  Summable fun n => δ ^ n * expect n p fun h => |f h|

/-- The expected discounted sum over the first `N` periods. -/
def discN (δ : ℝ) (N : ℕ) (p f : List Bool → ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, δ ^ n * expect n p f

variable {δ : ℝ} {p f g : List Bool → ℝ}

theorem IsProb.after (hp : IsProb p) (b : Bool) : IsProb (after b p) := fun h => hp (b :: h)

theorem IsProb.from' (hp : IsProb p) (h : List Bool) : IsProb (from' h p) := fun k => hp (h ++ k)

theorem expect_add (n : ℕ) (p f g : List Bool → ℝ) :
    expect n p (fun h => f h + g h) = expect n p f + expect n p g := by
  induction n generalizing p f g with
  | zero => rfl
  | succ n ih =>
    have e : ∀ b, after b (fun h => f h + g h) = fun h => after b f h + after b g h := fun _ => rfl
    simp only [expect, e, ih]; ring

theorem expect_const_mul (n : ℕ) (p f : List Bool → ℝ) (c : ℝ) :
    expect n p (fun h => c * f h) = c * expect n p f := by
  induction n generalizing p f with
  | zero => rfl
  | succ n ih =>
    have e : ∀ b, after b (fun h => c * f h) = fun h => c * after b f h := fun _ => rfl
    simp only [expect, e, ih]; ring

theorem expect_const (n : ℕ) (p : List Bool → ℝ) (c : ℝ) : expect n p (fun _ => c) = c := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have e : ∀ b, after b (fun _ : List Bool => c) = fun _ => c := fun _ => rfl
    simp only [expect, e, ih]; ring

theorem expect_sub (n : ℕ) (p f g : List Bool → ℝ) :
    expect n p (fun h => f h - g h) = expect n p f - expect n p g := by
  have h1 := expect_add n p f fun h => -1 * g h
  rw [expect_const_mul] at h1
  have e : (fun h => f h - g h) = fun h => f h + -1 * g h := by funext h; ring
  rw [e, h1]; ring

/-- Expectations depend only on the values at histories of the given length. -/
theorem expect_mono_length (hp : IsProb p) {n : ℕ} (h : ∀ k, k.length = n → f k ≤ g k) :
    expect n p f ≤ expect n p g := by
  induction n generalizing p f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have h1 := ih (hp.after true) (f := after true f) (g := after true g) fun k hk =>
      h _ (by simp [hk])
    have h2 := ih (hp.after false) (f := after false f) (g := after false g) fun k hk =>
      h _ (by simp [hk])
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (hp []).1)
      (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (hp []).2))

theorem expect_mono (hp : IsProb p) (n : ℕ) (h : ∀ k, f k ≤ g k) : expect n p f ≤ expect n p g :=
  expect_mono_length hp fun k _ => h k

theorem expect_congr_length {q : List Bool → ℝ} {n : ℕ} (h : ∀ k, k.length = n → f k = g k)
    (hq : ∀ k, k.length < n → p k = q k) : expect n p f = expect n q g := by
  induction n generalizing p q f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have h1 := ih (p := after true p) (q := after true q) (f := after true f) (g := after true g)
      (fun k hk => h _ (by simp [hk])) fun k hk => hq _ (by simpa using hk)
    have h2 := ih (p := after false p) (q := after false q) (f := after false f)
      (g := after false g) (fun k hk => h _ (by simp [hk])) fun k hk => hq _ (by simpa using hk)
    simp only [expect, hq [] (by simp), h1, h2]

theorem expect_nonneg (hp : IsProb p) (n : ℕ) (h : ∀ k, 0 ≤ f k) : 0 ≤ expect n p f := by
  have := expect_mono hp n h
  rwa [expect_const] at this

theorem abs_expect_le (hp : IsProb p) (n : ℕ) (f : List Bool → ℝ) :
    |expect n p f| ≤ expect n p fun h => |f h| := by
  rw [abs_le]
  constructor
  · have := expect_mono hp n (f := fun h => -1 * |f h|) (g := f) fun h => by
      linarith [neg_abs_le (f h)]
    rw [expect_const_mul] at this; linarith
  · exact expect_mono hp n fun h => le_abs_self _

/-- The last output separated: the tower property. -/
theorem expect_succ_last (n : ℕ) (p f : List Bool → ℝ) : expect (n + 1) p f =
    expect n p fun h => p h * f (h ++ [true]) + (1 - p h) * f (h ++ [false]) := by
  induction n generalizing p f with
  | zero => rfl
  | succ n ih =>
    rw [expect, ih, ih]; rfl

theorem abs_term_le (h0 : 0 ≤ δ) (hp : IsProb p) (n : ℕ) (f : List Bool → ℝ) :
    ‖δ ^ n * expect n p f‖ ≤ δ ^ n * expect n p fun h => |f h| := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
  exact mul_le_mul_of_nonneg_left (abs_expect_le hp n f) (pow_nonneg h0 n)

theorem Abs.summable (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) :
    Summable fun n => δ ^ n * expect n p f :=
  Summable.of_norm_bounded hf fun n => abs_term_le h0 hp n f

theorem Abs.mono (h0 : 0 ≤ δ) (hp : IsProb p) (hg : Abs δ p g) (h : ∀ k, |f k| ≤ |g k|) :
    Abs δ p f :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => mul_le_mul_of_nonneg_left (expect_mono hp n h) (pow_nonneg h0 n)) hg

theorem Abs.add (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    Abs δ p fun h => f h + g h := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => ?_) (Summable.add hf hg)
  rw [← mul_add, ← expect_add]
  exact mul_le_mul_of_nonneg_left (expect_mono hp n fun h => abs_add_le _ _) (pow_nonneg h0 n)

theorem Abs.const_mul (hf : Abs δ p f) (c : ℝ) : Abs δ p fun h => c * f h := by
  have : (fun n => δ ^ n * expect n p fun h => |c * f h|) =
      fun n => |c| * (δ ^ n * expect n p fun h => |f h|) := by
    funext n; simp only [abs_mul, expect_const_mul]; ring
  unfold Abs; rw [this]; exact Summable.mul_left _ hf

theorem Abs.sub (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    Abs δ p fun h => f h - g h := by
  have := hf.add h0 hp (hg.const_mul (-1))
  have e : (fun h => f h - g h) = fun h => f h + -1 * g h := by funext h; ring
  rwa [e]

theorem abs_const (h0 : 0 ≤ δ) (h1 : δ < 1) (p : List Bool → ℝ) (c : ℝ) :
    Abs δ p fun _ => c := by
  unfold Abs
  simp only [expect_const]
  exact (summable_geometric_of_lt_one h0 h1).mul_right _

/-- A function that grows at most linearly in the number of periods is absolutely summable, whatever
the probabilities. -/
theorem abs_of_linear (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p) {a b : ℝ}
    (hf : ∀ h, |f h| ≤ a + b * h.length) : Abs δ p f := by
  have s1 := (summable_geometric_of_lt_one h0 h1).mul_right a
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 1 (by
    rwa [Real.norm_eq_abs, abs_of_nonneg h0] : ‖δ‖ < 1)).mul_right b
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => ?_) (s1.add s2)
  have := expect_mono_length hp (n := n) (f := fun h => |f h|) (g := fun _ => a + b * n)
    fun k hk => by rw [← hk]; exact hf k
  rw [expect_const] at this
  refine (mul_le_mul_of_nonneg_left this (pow_nonneg h0 n)).trans_eq ?_
  ring

/-- The same for quadratic growth. -/
theorem abs_of_quadratic (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p) {a b : ℝ}
    (hf : ∀ h, |f h| ≤ a + b * (h.length : ℝ) ^ 2) : Abs δ p f := by
  have s1 := (summable_geometric_of_lt_one h0 h1).mul_right a
  have s2 := (summable_pow_mul_geometric_of_norm_lt_one 2 (by
    rwa [Real.norm_eq_abs, abs_of_nonneg h0] : ‖δ‖ < 1)).mul_right b
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n fun _ => abs_nonneg _))
    (fun n => ?_) (s1.add s2)
  have := expect_mono_length hp (n := n) (f := fun h => |f h|) (g := fun _ => a + b * (n : ℝ) ^ 2)
    fun k hk => by rw [← hk]; exact hf k
  rw [expect_const] at this
  refine (mul_le_mul_of_nonneg_left this (pow_nonneg h0 n)).trans_eq ?_
  ring

theorem disc_add (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    disc δ p (fun h => f h + g h) = disc δ p f + disc δ p g := by
  unfold disc
  rw [← (hf.summable h0 hp).tsum_add (hg.summable h0 hp)]
  exact tsum_congr fun n => by rw [expect_add]; ring

theorem disc_const_mul (p f : List Bool → ℝ) (c : ℝ) :
    disc δ p (fun h => c * f h) = c * disc δ p f := by
  unfold disc
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [expect_const_mul]; ring

theorem disc_sub (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g) :
    disc δ p (fun h => f h - g h) = disc δ p f - disc δ p g := by
  have h1 := disc_add h0 hp hf (hg.const_mul (-1))
  rw [disc_const_mul] at h1
  have e : (fun h => f h - g h) = fun h => f h + -1 * g h := by funext h; ring
  rw [e, h1]; ring

theorem disc_const (h0 : 0 ≤ δ) (h1 : δ < 1) (p : List Bool → ℝ) (c : ℝ) :
    disc δ p (fun _ => c) = c / (1 - δ) := by
  unfold disc
  simp only [expect_const]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]; ring

theorem disc_mono (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) (hg : Abs δ p g)
    (h : ∀ k, f k ≤ g k) : disc δ p f ≤ disc δ p g :=
  (hf.summable h0 hp).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (expect_mono hp n h) (pow_nonneg h0 n))
    (hg.summable h0 hp)

theorem disc_nonneg (h0 : 0 ≤ δ) (hp : IsProb p) (h : ∀ k, 0 ≤ f k) : 0 ≤ disc δ p f :=
  tsum_nonneg fun n => mul_nonneg (pow_nonneg h0 n) (expect_nonneg hp n h)

/-- Absolute convergence passes to the continuations that have positive probability. -/
theorem Abs.after_true (h0 : 0 < δ) (hp : IsProb p) (hf : Abs δ p f) (h : 0 < p []) :
    Abs δ (after true p) (after true f) := by
  have h1 := (summable_nat_add_iff 1).2 hf
  have h2 : Summable fun n => (δ * p []) * (δ ^ n * expect n (after true p) fun h =>
      |after true f h|) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_pos h0 h).le (mul_nonneg
      (pow_nonneg h0.le n) (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))) (fun n => ?_) h1
    have k : 0 ≤ δ ^ (n + 1) * ((1 - p []) * expect n (after false p)
        (after false fun h => |f h|)) :=
      mul_nonneg (pow_nonneg h0.le _) (mul_nonneg (sub_nonneg.2 (hp []).2)
        (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))
    change _ ≤ δ ^ (n + 1) * (p [] * expect n (after true p) (fun h => |after true f h|) +
      (1 - p []) * expect n (after false p) (after false fun h => |f h|))
    rw [pow_succ] at k ⊢
    linarith
  exact (summable_mul_left_iff (mul_pos h0 h).ne').1 h2

theorem Abs.after_false (h0 : 0 < δ) (hp : IsProb p) (hf : Abs δ p f) (h : p [] < 1) :
    Abs δ (after false p) (after false f) := by
  have h' := sub_pos.2 h
  have h1 := (summable_nat_add_iff 1).2 hf
  have h2 : Summable fun n => (δ * (1 - p [])) * (δ ^ n * expect n (after false p) fun h =>
      |after false f h|) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_pos h0 h').le (mul_nonneg
      (pow_nonneg h0.le n) (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))) (fun n => ?_) h1
    have k : 0 ≤ δ ^ (n + 1) * (p [] * expect n (after true p) (after true fun h => |f h|)) :=
      mul_nonneg (pow_nonneg h0.le _) (mul_nonneg (hp []).1
        (expect_nonneg (hp.after _) n fun _ => abs_nonneg _))
    change _ ≤ δ ^ (n + 1) * (p [] * expect n (after true p) (after true fun h => |f h|) +
      (1 - p []) * expect n (after false p) fun h => |after false f h|)
    rw [pow_succ] at k ⊢
    linarith
  exact (summable_mul_left_iff (mul_pos h0 h').ne').1 h2

/-- Absolute convergence of both continuations gives that of the whole sum. -/
theorem Abs.of_after (ht : Abs δ (after true p) (after true f))
    (hf : Abs δ (after false p) (after false f)) : Abs δ p f := by
  refine (summable_nat_add_iff 1).1 ?_
  refine ((Summable.mul_left (δ * p []) ht).add
    (Summable.mul_left (δ * (1 - p [])) hf)).congr fun n => ?_
  simp only [expect]
  have e : ∀ b, after b (fun h => |f h|) = fun h => |after b f h| := fun _ => rfl
  rw [e, e, pow_succ]; ring

/-- **The first period separated.** -/
theorem disc_succ (h0 : 0 < δ) (hp : IsProb p) (hf : Abs δ p f) :
    disc δ p f = f [] + δ * (p [] * disc δ (after true p) (after true f) +
      (1 - p []) * disc δ (after false p) (after false f)) := by
  have hs := hf.summable h0.le hp
  unfold disc
  rw [hs.tsum_eq_zero_add]
  have e0 : δ ^ 0 * expect 0 p f = f [] := by simp [expect]
  rw [e0]
  congr 1
  -- each branch is summable once weighted with its probability
  have key : ∀ (w : ℝ) (b : Bool), 0 ≤ w → (0 < w → Abs δ (after b p) (after b f)) →
      Summable fun n => w * (δ ^ n * expect n (after b p) (after b f)) := by
    intro w b hw h
    rcases hw.eq_or_lt with h' | h'
    · rw [← h']; simp only [zero_mul]; exact summable_zero
    · exact ((h h').summable h0.le (hp.after b)).mul_left w
  have k1 := key (p []) true (hp []).1 fun h => hf.after_true h0 hp h
  have k2 := key (1 - p []) false (sub_nonneg.2 (hp []).2) fun h =>
    hf.after_false h0 hp (sub_pos.1 h)
  rw [← tsum_mul_left (a := p []), ← tsum_mul_left (a := 1 - p []), ← k1.tsum_add k2,
    ← tsum_mul_left]
  exact tsum_congr fun n => by simp only [expect]; rw [pow_succ]; ring

theorem discN_succ (N : ℕ) (p f : List Bool → ℝ) : discN δ (N + 1) p f =
    f [] + δ * (p [] * discN δ N (after true p) (after true f) +
      (1 - p []) * discN δ N (after false p) (after false f)) := by
  unfold discN
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, add_comm]
  congr 1
  · simp [expect]
  · exact Finset.sum_congr rfl fun n _ => by simp only [expect]; rw [pow_succ]; ring

theorem Abs.tendsto_discN (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) :
    Filter.Tendsto (fun N => discN δ N p f) Filter.atTop (nhds (disc δ p f)) :=
  (hf.summable h0 hp).hasSum.tendsto_sum_nat

/-- **Iteration of a Bellman inequality**: if the payoff `g` of a period plus the discounted
expected value of `X` one period later is at most `X`, then the payoffs of `N` periods plus the
discounted expected value of `X` after them are at most `X` at the start. -/
theorem discN_add_le (h0 : 0 ≤ δ) {X : List Bool → ℝ} (hp : IsProb p)
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) ≤ X k) (N : ℕ) :
    discN δ N p f + δ ^ N * expect N p X ≤ X [] := by
  induction N generalizing p f X with
  | zero => simp [discN, expect]
  | succ N ih =>
    have h1 := ih (hp.after true) (f := after true f) (X := after true X) fun k => h (true :: k)
    have h2 := ih (hp.after false) (f := after false f) (X := after false X) fun k => h (false :: k)
    have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 (hp []).1)
    have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (sub_nonneg.2 (hp []).2))
    have h3 := h []
    rw [discN_succ, expect, pow_succ]
    simp only [after, List.nil_append] at *
    linarith

/-- The same with equality. -/
theorem discN_add_eq {X : List Bool → ℝ}
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) = X k) (N : ℕ) :
    discN δ N p f + δ ^ N * expect N p X = X [] := by
  induction N generalizing p f X with
  | zero => simp [discN, expect]
  | succ N ih =>
    have h1 := ih (p := after true p) (f := after true f) (X := after true X) fun k => h (true :: k)
    have h2 := ih (p := after false p) (f := after false f) (X := after false X) fun k =>
      h (false :: k)
    have h3 := h []
    rw [discN_succ, expect, pow_succ]
    simp only [after, List.nil_append] at *
    linear_combination h3 + δ * p [] * h1 + δ * (1 - p []) * h2

/-- A Bellman inequality with vanishing discounted expected values bounds the infinite sum. -/
theorem disc_le_of_bellman (h0 : 0 ≤ δ) {X : List Bool → ℝ} (hp : IsProb p) (hf : Abs δ p f)
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) ≤ X k)
    (hX : Filter.Tendsto (fun N => δ ^ N * expect N p X) Filter.atTop (nhds 0)) :
    disc δ p f ≤ X [] := by
  have := (hf.tendsto_discN h0 hp).add hX
  rw [add_zero] at this
  exact le_of_tendsto' this fun N => discN_add_le h0 hp h N

theorem disc_eq_of_bellman (h0 : 0 ≤ δ) {X : List Bool → ℝ} (hp : IsProb p) (hf : Abs δ p f)
    (h : ∀ k, f k + δ * (p k * X (k ++ [true]) + (1 - p k) * X (k ++ [false])) = X k)
    (hX : Filter.Tendsto (fun N => δ ^ N * expect N p X) Filter.atTop (nhds 0)) :
    disc δ p f = X [] := by
  have := (hf.tendsto_discN h0 hp).add hX
  rw [add_zero] at this
  refine tendsto_nhds_unique this ?_
  simp only [discN_add_eq h]
  exact tendsto_const_nhds

theorem Abs.tendsto_zero (h0 : 0 ≤ δ) (hp : IsProb p) (hf : Abs δ p f) :
    Filter.Tendsto (fun N => δ ^ N * expect N p f) Filter.atTop (nhds 0) :=
  (hf.summable h0 hp).tendsto_atTop_zero

/-- Absolute convergence passes to every later history when all outputs have positive probability.
-/
theorem Abs.from' (h0 : 0 < δ) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f) (k : List Bool) :
    Abs δ (from' k p) (from' k f) := by
  induction k generalizing p f with
  | nil => exact hf
  | cons b k ih =>
    have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
    cases b
    · exact ih (p := after false p) (f := after false f) (fun h => hp _)
        (hf.after_false h0 hq (hp []).2)
    · exact ih (p := after true p) (f := after true f) (fun h => hp _)
        (hf.after_true h0 hq (hp []).1)

/-- The value from the history `k` on satisfies the one-period recursion. -/
theorem disc_from' (h0 : 0 < δ) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f) (k : List Bool) :
    disc δ (from' k p) (from' k f) = f k +
      δ * (p k * disc δ (from' (k ++ [true]) p) (from' (k ++ [true]) f) +
        (1 - p k) * disc δ (from' (k ++ [false]) p) (from' (k ++ [false]) f)) := by
  have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
  have e : ∀ (b : Bool) (x : List Bool → ℝ), after b (from' k x) = from' (k ++ [b]) x :=
    fun b x => by funext j; simp [after, Incentives.FullCommitment.from']
  rw [disc_succ h0 (hq.from' k) (hf.from' h0 hp k), e, e, e, e]
  simp [Incentives.FullCommitment.from']

/-- **The tail**: the discounted expected value from period `N` on vanishes as `N` grows. -/
theorem disc_tail (h0 : 0 < δ) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f) :
    Filter.Tendsto (fun N => δ ^ N * expect N p fun k => disc δ (from' k p) (from' k f))
      Filter.atTop (nhds 0) := by
  have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
  have e := fun N => discN_add_eq (δ := δ) (p := p) (f := f)
    (X := fun k => disc δ (from' k p) (from' k f)) (fun k => (disc_from' h0 hp hf k).symm) N
  have h1 := (hf.tendsto_discN h0.le hq).const_sub (disc δ p f)
  rw [sub_self] at h1
  refine h1.congr fun N => ?_
  have := e N
  have e2 : disc δ (from' [] p) (from' [] f) = disc δ p f := rfl
  rw [e2] at this
  linarith

/-- **Jensen's inequality** for discounted sums: `(E ∑ δⁿ f)² ≤ E ∑ δⁿ f² / (1 - δ)`. -/
theorem disc_sq_le (h0 : 0 < δ) (h1 : δ < 1) (hp : IsProb p) (hf : Abs δ p f)
    (hf2 : Abs δ p fun h => f h ^ 2) :
    disc δ p f ^ 2 ≤ disc δ p (fun h => f h ^ 2) / (1 - δ) := by
  have h1' := sub_pos.2 h1
  have key : ∀ N (p f : List Bool → ℝ), IsProb p →
      discN δ N p f ^ 2 ≤ discN δ N p (fun h => f h ^ 2) / (1 - δ) := by
    intro N
    induction N with
    | zero => intro p f _; simp [discN]
    | succ N ih =>
      intro p f hp
      rw [discN_succ, discN_succ]
      set a := discN δ N (after true p) (after true f)
      set b := discN δ N (after false p) (after false f)
      have k1 := ih (after true p) (after true f) (hp.after true)
      have k2 := ih (after false p) (after false f) (hp.after false)
      have e : ∀ c, after c (fun h => f h ^ 2) = fun h => after c f h ^ 2 := fun _ => rfl
      rw [e, e]
      set A := discN δ N (after true p) fun h => after true f h ^ 2
      set C := discN δ N (after false p) fun h => after false f h ^ 2
      have hw := hp []
      set w := p []
      set x := f []
      rw [le_div_iff₀ h1'] at k1 k2 ⊢
      have m1 := mul_le_mul_of_nonneg_left k1 (mul_nonneg h0.le hw.1)
      have m2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg h0.le (sub_nonneg.2 hw.2))
      -- convexity of the square, first over the output and then over time
      have j1 : 0 ≤ δ * (1 - δ) * (w * (1 - w) * (a - b) ^ 2) :=
        mul_nonneg (mul_pos h0 h1').le
          (mul_nonneg (mul_nonneg hw.1 (sub_nonneg.2 hw.2)) (sq_nonneg _))
      have j2 : 0 ≤ δ * (x - (1 - δ) * (w * a + (1 - w) * b)) ^ 2 :=
        mul_nonneg h0.le (sq_nonneg _)
      nlinarith
  have t1 := (hf.tendsto_discN h0.le hp).pow 2
  have t2 := (hf2.tendsto_discN h0.le hp).div_const (1 - δ)
  exact le_of_tendsto_of_tendsto' t1 t2 fun N => key N p f hp

/-- The square of the value from period `N` on vanishes in discounted expected value. -/
theorem disc_tail_sq (h0 : 0 < δ) (h1 : δ < 1) (hp : ∀ h, 0 < p h ∧ p h < 1) (hf : Abs δ p f)
    (hf2 : Abs δ p fun h => f h ^ 2) :
    Filter.Tendsto (fun N => δ ^ N * expect N p fun k => disc δ (from' k p) (from' k f) ^ 2)
      Filter.atTop (nhds 0) := by
  have hq : IsProb p := fun h => ⟨(hp h).1.le, (hp h).2.le⟩
  have t := (disc_tail h0 hp hf2).mul_const (1 / (1 - δ))
  rw [zero_mul] at t
  refine squeeze_zero (fun N => mul_nonneg (pow_nonneg h0.le N)
    (expect_nonneg hq N fun _ => sq_nonneg _)) (fun N => ?_) t
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0.le N)
  rw [mul_comm, ← expect_const_mul]
  refine expect_mono hq N fun k => ?_
  have := disc_sq_le h0 h1 (hq.from' k) (hf.from' h0 hp k) (hf2.from' h0 hp k)
  rw [div_eq_mul_one_div, mul_comm] at this
  exact this

/-- A quadratic function of promises vanishes in discounted expected value when the promises and
their squares do. -/
theorem quad_tendsto (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p) {W : List Bool → ℝ}
    (t1 : Filter.Tendsto (fun N => δ ^ N * expect N p W) Filter.atTop (nhds 0))
    (t2 : Filter.Tendsto (fun N => δ ^ N * expect N p fun k => W k ^ 2) Filter.atTop (nhds 0))
    (a b c : ℝ) :
    Filter.Tendsto (fun N => δ ^ N * expect N p fun k => a + b * W k + c * W k ^ 2)
      Filter.atTop (nhds 0) := by
  have t0 := (abs_const h0 h1 p a).tendsto_zero h0 hp
  have := (t0.add (t1.const_mul b)).add (t2.const_mul c)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun N => ?_
  rw [expect_add, expect_add, expect_const_mul, expect_const_mul]
  ring

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The infinitely repeated relationship: the sequence problem

Laffont and Martimort, Section 8.4.6 (pp. 313-314). A long-term contract gives utility levels after
every finite history of outputs; the agent chooses effort after every history.

* `LongRun`: the technology, the discount factor and the cost `h` of utility on a convex set of
  levels. `ofUtility` is the model of a utility function of Chapter 4.
* `Contract`, `Effort`, `value`, `Implements`, `Feasible`, `IsOptimal`: the principal's problem,
  against **all** effort strategies of the agent and all contracts.
* `equation_8_57`, `equation_8_58`: the one-period constraints with the promised continuation
  utilities, derived from the sequence problem.
* `implements_of_oneShot`: the one-shot deviation principle.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- An infinitely repeated moral hazard relationship: the technology, the common discount factor and
the cost `h` of giving the agent a utility level, convex on the convex set of available levels. -/
structure LongRun where
  /-- The technology and the disutility of effort. -/
  B : Binary
  /-- The discount factor. -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  /-- The transfer needed for a utility level. -/
  h : ℝ → ℝ
  /-- The available utility levels. -/
  levels : Set ℝ
  h_convex : ConvexOn ℝ levels h

/-- The infinitely repeated relationship with an agent of Chapter 4: `h` is his inverse utility. -/
def LongRun.ofUtility (B : Binary) (U : Utility) (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) : LongRun :=
  ⟨B, δ, h0, h1, U.h, U.levels, U.h_convex⟩

/-- A long-term contract in utility levels: after each history, the levels for the two outputs. -/
abbrev Contract := List Bool → Pair

/-- An effort strategy: an effort after each history. -/
abbrev Effort := List Bool → Bool

/-- High effort after every history. -/
def always : Effort := fun _ => true

namespace LongRun

variable (M : LongRun)

/-- The probability of a high output after each history under the strategy `e`. -/
def pr (e : Effort) : List Bool → ℝ := fun k => M.B.prob (e k)

/-- The agent's expected utility of the period after each history. -/
def flow (v : Contract) (e : Effort) : List Bool → ℝ :=
  fun k => (v k).mean (M.B.prob (e k)) - M.B.disutility (e k)

/-- The principal's expected payment of the period after each history. -/
def pay (v : Contract) (e : Effort) : List Bool → ℝ :=
  fun k => ((v k).map M.h).mean (M.B.prob (e k))

/-- The agent's intertemporal utility `E ∑ δⁿ (uₙ - ψ(eₙ))`. -/
noncomputable def value (v : Contract) (e : Effort) : ℝ := disc M.δ (M.pr e) (M.flow v e)

/-- The expected discounted payments. -/
noncomputable def cost (v : Contract) (e : Effort) : ℝ := disc M.δ (M.pr e) (M.pay v e)

/-- The principal's expected discounted profit from the returns `S`. -/
noncomputable def profit (S : Pair) (v : Contract) (e : Effort) : ℝ :=
  disc M.δ (M.pr e) fun k => S.mean (M.B.prob (e k)) - M.pay v e k

/-- The strategy `e` is a best reply to the contract `v` among **all** effort strategies with a
well-defined intertemporal utility. -/
def Implements (v : Contract) (e : Effort) : Prop :=
  Abs M.δ (M.pr e) (M.flow v e) ∧
    ∀ e', Abs M.δ (M.pr e') (M.flow v e') → M.value v e' ≤ M.value v e

/-- The contract `v` uses available levels, implements `e`, has a well-defined cost and promises the
agent at least `U`. -/
def Feasible (U : ℝ) (v : Contract) (e : Effort) : Prop :=
  (∀ k, (v k).InSet M.levels) ∧ M.Implements v e ∧ Abs M.δ (M.pr e) (M.pay v e) ∧ U ≤ M.value v e

/-- **The principal's problem** (Laffont-Martimort, pp. 313-314) as a sequence problem: `v` gives
the largest profit among **all** long-term contracts that induce high effort after every history and
promise the agent at least `U`. -/
def IsOptimal (S : Pair) (U : ℝ) (v : Contract) : Prop :=
  M.Feasible U v always ∧
    ∀ w, M.Feasible U w always → M.profit S w always ≤ M.profit S v always

/-- The utility that the contract promises after the history `k`: the state variable `U`. -/
noncomputable def promised (v : Contract) (k : List Bool) : ℝ := M.value (from' k v) always

variable {M} {v w : Contract} {e : Effort} {U : ℝ} {S : Pair}

theorem pr_isProb (e : Effort) : IsProb (M.pr e) := fun k =>
  ⟨(M.B.prob_mem (e k)).1, (M.B.prob_mem (e k)).2.le⟩

theorem pr_always : M.pr always = fun _ => M.B.p1 := by
  funext k; simp [pr, always, Binary.prob]

theorem pr_always_mem (k : List Bool) : 0 < M.pr always k ∧ M.pr always k < 1 := by
  rw [pr_always]; exact ⟨M.B.p1_pos, M.B.p1_lt_one⟩

theorem flow_always (v : Contract) (k : List Bool) :
    M.flow v always k = (v k).mean M.B.p1 - M.B.psi := by
  simp [flow, always, Binary.prob, Binary.disutility]

theorem pay_always (v : Contract) (k : List Bool) :
    M.pay v always k = ((v k).map M.h).mean M.B.p1 := by
  simp [pay, always, Binary.prob]

theorem one_sub_pos : 0 < 1 - M.δ := sub_pos.2 M.δ_lt_one

theorem profit_always (h : Abs M.δ (M.pr always) (M.pay v always)) :
    M.profit S v always = S.mean M.B.p1 / (1 - M.δ) - M.cost v always := by
  have e : (fun k => S.mean (M.B.prob (always k)) - M.pay v always k) =
      fun k => S.mean M.B.p1 - M.pay v always k := by
    funext k; simp [always, Binary.prob]
  unfold profit
  rw [e, disc_sub M.δ_pos.le (pr_isProb _) (abs_const M.δ_pos.le M.δ_lt_one _ _) h,
    disc_const M.δ_pos.le M.δ_lt_one]
  rfl

/-- With high effort after every history the returns are fixed, so that the optimal contract has
least cost. -/
theorem isOptimal_iff_cost : M.IsOptimal S U v ↔
    M.Feasible U v always ∧ ∀ w, M.Feasible U w always → M.cost v always ≤ M.cost w always := by
  refine and_congr_right fun hv => forall₂_congr fun w hw => ?_
  rw [profit_always hw.2.2.1, profit_always hv.2.2.1]
  constructor <;> intro h <;> linarith

/-- The agent's utility separated into the first period and the continuation. -/
theorem value_succ (h : Abs M.δ (M.pr e) (M.flow v e)) : M.value v e =
    M.flow v e [] + M.δ * (M.pr e [] * M.value (after true v) (after true e) +
      (1 - M.pr e []) * M.value (after false v) (after false e)) :=
  disc_succ M.δ_pos (pr_isProb e) h

theorem cost_succ (h : Abs M.δ (M.pr e) (M.pay v e)) : M.cost v e =
    M.pay v e [] + M.δ * (M.pr e [] * M.cost (after true v) (after true e) +
      (1 - M.pr e []) * M.cost (after false v) (after false e)) :=
  disc_succ M.δ_pos (pr_isProb e) h

theorem after_always (b : Bool) : after b always = always := rfl

theorem from'_always (k : List Bool) : from' k always = always := rfl

/-- The value of a strategy given by a first effort and a strategy for each first output. -/
theorem value_glue {b : Bool} {e1 e2 : Effort} (h1 : Abs M.δ (M.pr e1) (M.flow (after true v) e1))
    (h2 : Abs M.δ (M.pr e2) (M.flow (after false v) e2)) :
    Abs M.δ (M.pr (glue b e1 e2)) (M.flow v (glue b e1 e2)) ∧
      M.value v (glue b e1 e2) = (v []).mean (M.B.prob b) - M.B.disutility b +
        M.δ * (M.B.prob b * M.value (after true v) e1 +
          (1 - M.B.prob b) * M.value (after false v) e2) := by
  have hA : Abs M.δ (M.pr (glue b e1 e2)) (M.flow v (glue b e1 e2)) :=
    Abs.of_after (p := M.pr (glue b e1 e2)) (f := M.flow v (glue b e1 e2)) h1 h2
  exact ⟨hA, value_succ hA⟩

/-- The value of high effort separated into the first period and the continuation. -/
theorem value_always (h : Abs M.δ (M.pr always) (M.flow v always)) :
    Abs M.δ (M.pr always) (M.flow (after true v) always) ∧
      Abs M.δ (M.pr always) (M.flow (after false v) always) ∧
      M.value v always = (v []).mean M.B.p1 - M.B.psi +
        M.δ * (M.B.p1 * M.value (after true v) always +
          (1 - M.B.p1) * M.value (after false v) always) := by
  have h1 : Abs M.δ (after true (M.pr always)) (after true (M.flow v always)) :=
    h.after_true M.δ_pos (pr_isProb _) (pr_always_mem []).1
  have h2 : Abs M.δ (after false (M.pr always)) (after false (M.flow v always)) :=
    h.after_false M.δ_pos (pr_isProb _) (pr_always_mem []).2
  refine ⟨h1, h2, ?_⟩
  rw [value_succ h, flow_always, pr_always]
  rfl

/-- The cost under high effort separated into the first period and the continuation. -/
theorem cost_always (h : Abs M.δ (M.pr always) (M.pay v always)) :
    Abs M.δ (M.pr always) (M.pay (after true v) always) ∧
      Abs M.δ (M.pr always) (M.pay (after false v) always) ∧
      M.cost v always = ((v []).map M.h).mean M.B.p1 +
        M.δ * (M.B.p1 * M.cost (after true v) always +
          (1 - M.B.p1) * M.cost (after false v) always) := by
  have h1 : Abs M.δ (after true (M.pr always)) (after true (M.pay v always)) :=
    h.after_true M.δ_pos (pr_isProb _) (pr_always_mem []).1
  have h2 : Abs M.δ (after false (M.pr always)) (after false (M.pay v always)) :=
    h.after_false M.δ_pos (pr_isProb _) (pr_always_mem []).2
  refine ⟨h1, h2, ?_⟩
  rw [cost_succ h, pay_always, pr_always]
  rfl

/-- The continuation of a contract that implements high effort implements high effort. -/
theorem Implements.next (h : M.Implements v always) (b : Bool) :
    M.Implements (after b v) always := by
  have hp := M.B.p1_pos
  have hq := sub_pos.2 M.B.p1_lt_one
  have hδ := M.δ_pos
  obtain ⟨a1, a2, hv⟩ := value_always h.1
  cases b
  · refine ⟨a2, fun e' he' => ?_⟩
    obtain ⟨hA, g⟩ := value_glue (b := true) a1 he'
    have h3 := h.2 _ hA
    rw [g, hv] at h3
    simp only [Binary.prob, Binary.disutility, ↓reduceIte] at h3
    refine le_of_mul_le_mul_left ?_ (mul_pos hδ hq)
    linarith
  · refine ⟨a1, fun e' he' => ?_⟩
    obtain ⟨hA, g⟩ := value_glue (b := true) he' a2
    have h3 := h.2 _ hA
    rw [g, hv] at h3
    simp only [Binary.prob, Binary.disutility, ↓reduceIte] at h3
    refine le_of_mul_le_mul_left ?_ (mul_pos hδ hp)
    linarith

theorem Implements.later (h : M.Implements v always) (k : List Bool) :
    M.Implements (from' k v) always := by
  induction k generalizing v with
  | nil => exact h
  | cons b k ih =>
    have e : from' (b :: k) v = from' k (after b v) := rfl
    rw [e]
    exact ih (h.next b)

/-- Promises and the current levels: `U = π₁(ū + δŪ) + (1 - π₁)(u̲ + δU̲) - ψ`, the definition of
the state variable in (8.58). -/
theorem promised_eq (h : Abs M.δ (M.pr always) (M.flow v always)) (k : List Bool) :
    M.promised v k = M.B.p1 * ((v k).hi + M.δ * M.promised v (k ++ [true])) +
      (1 - M.B.p1) * ((v k).lo + M.δ * M.promised v (k ++ [false])) - M.B.psi := by
  have h1 : M.promised v k = M.flow v always k + M.δ * (M.pr always k * M.promised v (k ++ [true]) +
      (1 - M.pr always k) * M.promised v (k ++ [false])) :=
    disc_from' M.δ_pos pr_always_mem h k
  rw [h1, flow_always, pr_always, Pair.mean]; ring

/-- **(8.57)** (Laffont-Martimort, p. 314), derived: if high effort after every history is a best
strategy, then after every history the reward for success, continuation utilities included, is at
least `ψ / Δπ`. -/
theorem equation_8_57 (h : M.Implements v always) (k : List Bool) : M.B.psi / M.B.dp ≤
    ((v k).hi + M.δ * M.promised v (k ++ [true])) -
      ((v k).lo + M.δ * M.promised v (k ++ [false])) := by
  have hd := M.B.dp_pos
  have hdp : M.B.dp = M.B.p1 - M.B.p0 := rfl
  -- it is enough to deviate in one period
  have key : ∀ v : Contract, M.Implements v always → M.B.psi / M.B.dp ≤
      ((v []).hi + M.δ * M.value (after true v) always) -
        ((v []).lo + M.δ * M.value (after false v) always) := by
    intro v h
    obtain ⟨a1, a2, hv⟩ := value_always h.1
    obtain ⟨hA, g⟩ := value_glue (b := false) a1 a2
    have h4 := h.2 _ hA
    rw [g, hv] at h4
    simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte] at h4
    rw [div_le_iff₀ hd, hdp]
    simp only [Pair.mean] at h4
    linarith
  have h1 := key _ (h.later k)
  have e : ∀ b, after b (from' k v) =
      from' (k ++ [b]) v := fun b => by
    funext j; simp [after, from']
  have e2 : from' k v [] = v k := by
    simp [from']
  rw [e, e, e2] at h1
  exact h1

/-- **The one-shot deviation principle.** Let `W` be a system of promises consistent with the levels
`v`, whose discounted expected value vanishes under every strategy, and let the one-period
constraint (8.57) hold after every history. Then high effort after every history is a best strategy
among all strategies, and the contract is worth `W []`. -/
theorem implements_of_oneShot {W : List Bool → ℝ}
    (hA : Abs M.δ (M.pr always) (M.flow v always))
    (hW : ∀ k, W k = M.B.p1 * ((v k).hi + M.δ * W (k ++ [true])) +
      (1 - M.B.p1) * ((v k).lo + M.δ * W (k ++ [false])) - M.B.psi)
    (hIC : ∀ k, M.B.psi / M.B.dp ≤
      ((v k).hi + M.δ * W (k ++ [true])) - ((v k).lo + M.δ * W (k ++ [false])))
    (hlim : ∀ e, Filter.Tendsto (fun N => M.δ ^ N * expect N (M.pr e) W) Filter.atTop (nhds 0)) :
    M.Implements v always ∧ M.value v always = W [] := by
  have hd := M.B.dp_pos
  have hdp : M.B.dp = M.B.p1 - M.B.p0 := rfl
  have hval : M.value v always = W [] := by
    refine disc_eq_of_bellman M.δ_pos.le (pr_isProb _) hA (fun k => ?_) (hlim always)
    rw [flow_always, pr_always, hW k, Pair.mean]; ring
  refine ⟨⟨hA, fun e he => ?_⟩, hval⟩
  rw [hval]
  refine disc_le_of_bellman M.δ_pos.le (pr_isProb _) he (fun k => ?_) (hlim e)
  have h1 := hIC k
  rw [div_le_iff₀ hd, hdp] at h1
  rw [hW k]
  unfold flow pr
  cases e k <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte,
    Pair.mean]
  · linarith
  · exact le_of_eq (by ring)

/-- Promises that grow at most linearly vanish in discounted expected value. -/
theorem tendsto_of_linear {W : List Bool → ℝ} {a b : ℝ} (h : ∀ k, |W k| ≤ a + b * k.length)
    (e : Effort) :
    Filter.Tendsto (fun N => M.δ ^ N * expect N (M.pr e) W) Filter.atTop (nhds 0) :=
  (abs_of_linear M.δ_pos.le M.δ_lt_one (pr_isProb e) h).tendsto_zero M.δ_pos.le (pr_isProb e)

/-- **(8.58)** (Laffont-Martimort, p. 314): a feasible contract meets the participation constraint
of the recursive program with the promise `U`. -/
theorem equation_8_58 (h : M.Feasible U v always) :
    U ≤ M.B.p1 * ((v []).hi + M.δ * M.promised v [true]) +
      (1 - M.B.p1) * ((v []).lo + M.δ * M.promised v [false]) - M.B.psi := by
  have := promised_eq h.2.1.1 []
  simp only [List.nil_append] at this
  rw [← this]; exact h.2.2.2

/-- The continuation of a feasible contract is feasible for the utility it promises. -/
theorem Feasible.later (h : M.Feasible U v always) (k : List Bool) :
    M.Feasible (M.promised v k) (from' k v) always :=
  ⟨fun j => h.1 (k ++ j), h.2.1.later k,
    Abs.from' (p := M.pr always) M.δ_pos pr_always_mem h.2.2.1 k, le_rfl⟩

end LongRun

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The infinite horizon with a quadratic cost of utility

Laffont and Martimort, (8.67)-(8.74) (pp. 315-316). As in the book, `h(u) = u + r u² / 2` and the
promise `U` can be any real number, so that every real utility level is available.

* `quadRun`: the model; `optimalLevels`, `walk`, `optimalContract`: the policy (8.69)-(8.72) and the
  contract that it generates.
* `quad_bellman`: the cost of any one-period choice against the policy, as squares plus a weighted
  slack.
* `quad_cost_ge`: the verification theorem: **every** contract that induces high effort costs at
  least the quadratic function of its promise.
* `equation_8_73`: the value function of the sequence problem is quadratic, and the optimal contract
  exists and is unique. `equation_8_73_printed_false`: the printed coefficients.
* `claim_8_markov`: the Markov property (p. 313), derived.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

theorem quad_convex {r : ℝ} (hr : 0 < r) :
    ConvexOn ℝ Set.univ fun u : ℝ => u + r * u ^ 2 / 2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  have h0 : 0 ≤ r / 2 * (a * b) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (mul_nonneg ha hb)) (sq_nonneg _)
  have e : a * (x + r * x ^ 2 / 2) + b * (y + r * y ^ 2 / 2) -
      (a * x + b * y + r * (a * x + b * y) ^ 2 / 2) = r / 2 * (a * b) * (x - y) ^ 2 := by
    subst hb'; ring
  simp only [smul_eq_mul]
  linarith

/-- The infinitely repeated relationship of p. 315: `h(u) = u + r u² / 2` for every real `u`. -/
noncomputable def quadRun (B : Binary) (r δ : ℝ) (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) : LongRun :=
  ⟨B, δ, h0, h1, fun u => u + r * u ^ 2 / 2, Set.univ, quad_convex hr⟩

variable (B : Binary) (r δ : ℝ)

/-- **(8.71)-(8.72)** with `γ = r (1 - δ)`: the current utility levels for the promise `U`. -/
noncomputable def optimalLevels (U : ℝ) : Pair :=
  ⟨B.psi + U * (1 - δ) + (1 - B.p1) * ((1 - δ) * (B.psi / B.dp)),
    B.psi + U * (1 - δ) - B.p1 * ((1 - δ) * (B.psi / B.dp))⟩

/-- **(8.69)-(8.70)** with `γ = r (1 - δ)`: the change of the promise after each output. -/
noncomputable def shock (b : Bool) : ℝ :=
  if b then (1 - B.p1) * (B.psi / B.dp) else -(B.p1 * (B.psi / B.dp))

/-- The promise after the history `k` when the promise at the start is `U`: a random walk. -/
noncomputable def walk (U : ℝ) : List Bool → ℝ
  | [] => U
  | b :: k => walk (U + shock B b) k

/-- The contract generated by the policy (8.69)-(8.72) from the promise `U`. -/
noncomputable def optimalContract (U : ℝ) : Contract := fun k => optimalLevels B δ (walk B U k)

/-- The least expected discounted cost of the promise `U`. -/
noncomputable def quadCost (U : ℝ) : ℝ :=
  (B.psi + r * B.psi ^ 2 / 2) / (1 - δ) +
    r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2 +
    (1 + r * B.psi) * U + r * (1 - δ) * U ^ 2 / 2

variable {B r δ} {hr : 0 < r} {h0 : 0 < δ} {h1 : δ < 1} {S : Pair} {U : ℝ} {v : Contract}

/-- **The Bellman equation with slacks.** For any current levels `x` and promises `YH`, `YL` that
keep the promise `W`, the cost exceeds `quadCost W` by squared distances from the policy
(8.69)-(8.72) and a multiple of the slack of the incentive constraint (8.57). -/
theorem quad_bellman (h1 : δ < 1) {x : Pair} {YH YL W : ℝ}
    (hW : W = B.p1 * (x.hi + δ * YH) + (1 - B.p1) * (x.lo + δ * YL) - B.psi) :
    (x.map fun u => u + r * u ^ 2 / 2).mean B.p1 +
        δ * (B.p1 * quadCost B r δ YH + (1 - B.p1) * quadCost B r δ YL) =
      quadCost B r δ W +
        (r / 2 * (B.p1 * (x.hi - (optimalLevels B δ W).hi) ^ 2 +
            (1 - B.p1) * (x.lo - (optimalLevels B δ W).lo) ^ 2) +
          δ * (r * (1 - δ)) / 2 * (B.p1 * (YH - (W + shock B true)) ^ 2 +
            (1 - B.p1) * (YL - (W + shock B false)) ^ 2) +
          r * (1 - δ) * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) *
            ((x.hi + δ * YH) - (x.lo + δ * YL) - B.psi / B.dp)) := by
  have hq : 1 - δ ≠ 0 := (sub_pos.2 h1).ne'
  have e : (B.psi + r * B.psi ^ 2 / 2) / (1 - δ) =
      B.psi + r * B.psi ^ 2 / 2 + δ * ((B.psi + r * B.psi ^ 2 / 2) / (1 - δ)) := by
    field_simp; ring
  subst hW
  simp only [quadCost, optimalLevels, shock, Pair.mean, Pair.map, Bool.false_eq_true, ↓reduceIte]
  generalize B.psi / B.dp = s
  linear_combination -e

theorem quad_abs_sq (hF : Abs δ ((quadRun B r δ hr h0 h1).pr always)
      ((quadRun B r δ hr h0 h1).flow v always))
    (hP : Abs δ ((quadRun B r δ hr h0 h1).pr always) ((quadRun B r δ hr h0 h1).pay v always)) :
    Abs δ ((quadRun B r δ hr h0 h1).pr always)
      fun k => (quadRun B r δ hr h0 h1).flow v always k ^ 2 := by
  set M := quadRun B r δ hr h0 h1 with hM
  have hp := LongRun.pr_isProb (M := M) always
  have c1 := abs_const h0.le h1 (M.pr always) (4 / r * B.psi + 2 * B.psi ^ 2)
  have a1 := ((hP.sub h0.le hp hF).const_mul (4 / r)).add h0.le hp c1
  refine a1.mono h0.le hp fun k => ?_
  have hq := sub_pos.2 B.p1_lt_one
  have e1 : M.flow v always k = (v k).mean B.p1 - B.psi := LongRun.flow_always v k
  have e2 : M.pay v always k = ((v k).map fun u => u + r * u ^ 2 / 2).mean B.p1 :=
    LongRun.pay_always v k
  rw [e1, e2, abs_of_nonneg (sq_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  -- the square of the mean is at most the mean of the squares
  have hj : 0 ≤ B.p1 * (1 - B.p1) * ((v k).hi - (v k).lo) ^ 2 :=
    mul_nonneg (mul_pos B.p1_pos hq).le (sq_nonneg _)
  have e3 : 4 / r * (((v k).map fun u => u + r * u ^ 2 / 2).mean B.p1 -
      ((v k).mean B.p1 - B.psi)) + (4 / r * B.psi + 2 * B.psi ^ 2) =
      2 * (B.p1 * (v k).hi ^ 2 + (1 - B.p1) * (v k).lo ^ 2) + 2 * B.psi ^ 2 +
        8 / r * B.psi := by
    simp only [Pair.mean, Pair.map]; field_simp; ring
  rw [e3]
  have h8 : 0 < 8 / r * B.psi := mul_pos (by positivity) B.psi_pos
  have h9 := sq_nonneg ((v k).mean B.p1 + B.psi)
  simp only [Pair.mean] at h9 ⊢
  linarith

/-- Promised utilities vanish in discounted mean square along every contract with a finite cost. -/
theorem quad_transversality (hF : Abs δ ((quadRun B r δ hr h0 h1).pr always)
      ((quadRun B r δ hr h0 h1).flow v always))
    (hP : Abs δ ((quadRun B r δ hr h0 h1).pr always) ((quadRun B r δ hr h0 h1).pay v always)) :
    Filter.Tendsto (fun N => δ ^ N * expect N ((quadRun B r δ hr h0 h1).pr always) fun k =>
      quadCost B r δ ((quadRun B r δ hr h0 h1).promised v k)) Filter.atTop (nhds 0) := by
  have hpos := LongRun.pr_always_mem (M := quadRun B r δ hr h0 h1)
  have t1 := disc_tail (δ := δ) h0 hpos hF
  have t2 := disc_tail_sq (δ := δ) h0 h1 hpos hF (quad_abs_sq hF hP)
  have t3 := quad_tendsto h0.le h1 (LongRun.pr_isProb always) t1 t2
    ((B.psi + r * B.psi ^ 2 / 2) / (1 - δ) +
      r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2) (1 + r * B.psi) (r * (1 - δ) / 2)
  have e : (fun k => quadCost B r δ ((quadRun B r δ hr h0 h1).promised v k)) = fun k =>
      ((B.psi + r * B.psi ^ 2 / 2) / (1 - δ) +
        r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2) +
        (1 + r * B.psi) * (quadRun B r δ hr h0 h1).promised v k +
        r * (1 - δ) / 2 * (quadRun B r δ hr h0 h1).promised v k ^ 2 := by
    funext k; unfold quadCost; ring
  rw [e]
  exact t3

/-- **The verification theorem.** Every contract that induces high effort after every history costs
at least `quadCost W`, where `W` is the utility that it gives. -/
theorem quad_cost_ge (hI : (quadRun B r δ hr h0 h1).Implements v always)
    (hP : Abs δ ((quadRun B r δ hr h0 h1).pr always) ((quadRun B r δ hr h0 h1).pay v always)) :
    quadCost B r δ ((quadRun B r δ hr h0 h1).value v always) ≤
      (quadRun B r δ hr h0 h1).cost v always := by
  set M := quadRun B r δ hr h0 h1 with hM
  have hp := LongRun.pr_isProb (M := M) always
  have hq := sub_pos.2 B.p1_lt_one
  have h1' := sub_pos.2 h1
  have t := (quad_transversality hI.1 hP).neg
  rw [neg_zero] at t
  have key : disc δ (M.pr always) (fun k => -1 * M.pay v always k) ≤
      -quadCost B r δ (M.promised v []) := by
    refine disc_le_of_bellman (X := fun k => -quadCost B r δ (M.promised v k)) h0.le hp
      (hP.const_mul (-1)) (fun k => ?_) (t.congr fun N => ?_)
    · have e1 : M.pay v always k = ((v k).map fun u => u + r * u ^ 2 / 2).mean B.p1 :=
        LongRun.pay_always v k
      have e2 : M.pr always k = B.p1 := congrFun LongRun.pr_always k
      have b := quad_bellman (B := B) (r := r) h1 (LongRun.promised_eq hI.1 k)
      have hic : B.psi / B.dp ≤ ((v k).hi + δ * M.promised v (k ++ [true])) -
        ((v k).lo + δ * M.promised v (k ++ [false])) := LongRun.equation_8_57 hI k
      have k1 : 0 ≤ r / 2 * (B.p1 * ((v k).hi - (optimalLevels B δ (M.promised v k)).hi) ^ 2 +
          (1 - B.p1) * ((v k).lo - (optimalLevels B δ (M.promised v k)).lo) ^ 2) :=
        mul_nonneg (half_pos hr).le (add_nonneg (mul_nonneg B.p1_pos.le (sq_nonneg _))
          (mul_nonneg hq.le (sq_nonneg _)))
      have k2 : 0 ≤ δ * (r * (1 - δ)) / 2 *
          (B.p1 * (M.promised v (k ++ [true]) - (M.promised v k + shock B true)) ^ 2 +
            (1 - B.p1) * (M.promised v (k ++ [false]) - (M.promised v k + shock B false)) ^ 2) :=
        mul_nonneg (half_pos (mul_pos h0 (mul_pos hr h1'))).le (add_nonneg
          (mul_nonneg B.p1_pos.le (sq_nonneg _)) (mul_nonneg hq.le (sq_nonneg _)))
      have k3 := mul_nonneg (mul_pos (mul_pos (mul_pos hr h1') (mul_pos B.p1_pos hq))
        B.spread_pos).le (sub_nonneg.2 hic)
      have b' : ((v k).map fun u => u + r * u ^ 2 / 2).mean B.p1 +
        δ * (B.p1 * quadCost B r δ (M.promised v (k ++ [true])) +
          (1 - B.p1) * quadCost B r δ (M.promised v (k ++ [false]))) = _ := b
      change -1 * M.pay v always k + δ * (M.pr always k *
        -quadCost B r δ (M.promised v (k ++ [true])) + (1 - M.pr always k) *
        -quadCost B r δ (M.promised v (k ++ [false]))) ≤ -quadCost B r δ (M.promised v k)
      rw [e1, e2]
      linarith
    · have e : (fun k => -quadCost B r δ (M.promised v k)) =
          fun k => -1 * quadCost B r δ (M.promised v k) := by funext k; ring
      rw [e, expect_const_mul, mul_left_comm, neg_one_mul]; rfl
  rw [disc_const_mul] at key
  have e : M.cost v always = disc δ (M.pr always) (M.pay v always) := rfl
  have e' : M.promised v [] = M.value v always := rfl
  rw [e'] at key
  rw [e]; linarith

/-! ### The policy attains the bound -/

theorem walk_append (U : ℝ) (k j : List Bool) : walk B U (k ++ j) = walk B (walk B U k) j := by
  induction k generalizing U with
  | nil => rfl
  | cons b k ih => exact ih _

theorem walk_snoc (U : ℝ) (k : List Bool) (b : Bool) :
    walk B U (k ++ [b]) = walk B U k + shock B b := walk_append U k [b]

theorem abs_shock_le (b : Bool) : |shock B b| ≤ B.psi / B.dp := by
  have hs := B.spread_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hp := B.p1_pos
  have k1 := mul_pos hp hs
  have k2 := mul_pos hq hs
  cases b <;> simp only [shock, Bool.false_eq_true, ↓reduceIte, abs_neg]
  · rw [abs_of_pos k1]; linarith
  · rw [abs_of_pos k2]; linarith

theorem abs_walk_le (U : ℝ) (k : List Bool) :
    |walk B U k| ≤ |U| + B.psi / B.dp * k.length := by
  induction k generalizing U with
  | nil => simp [walk]
  | cons b k ih =>
    have h2 := (ih (U + shock B b)).trans
      (add_le_add_left (abs_add_le U (shock B b)) (B.psi / B.dp * k.length))
    have h3 := abs_shock_le (B := B) b
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    change |walk B (U + shock B b) k| ≤ _
    linarith

theorem optimalLevels_spec (W : ℝ) :
    W = B.p1 * ((optimalLevels B δ W).hi + δ * (W + shock B true)) +
        (1 - B.p1) * ((optimalLevels B δ W).lo + δ * (W + shock B false)) - B.psi ∧
      ((optimalLevels B δ W).hi + δ * (W + shock B true)) -
        ((optimalLevels B δ W).lo + δ * (W + shock B false)) = B.psi / B.dp := by
  simp only [optimalLevels, shock, Bool.false_eq_true, ↓reduceIte]
  constructor <;> ring

/-- **The contract (8.69)-(8.72)** induces high effort after every history against all strategies,
gives the agent exactly `U`, keeps the promises of the random walk, and costs `quadCost U`. -/
theorem optimalContract_spec (U : ℝ) :
    (quadRun B r δ hr h0 h1).Implements (optimalContract B δ U) always ∧
      (∀ e, Abs δ ((quadRun B r δ hr h0 h1).pr e)
        ((quadRun B r δ hr h0 h1).flow (optimalContract B δ U) e)) ∧
      Abs δ ((quadRun B r δ hr h0 h1).pr always)
        ((quadRun B r δ hr h0 h1).pay (optimalContract B δ U) always) ∧
      (quadRun B r δ hr h0 h1).value (optimalContract B δ U) always = U ∧
      (quadRun B r δ hr h0 h1).cost (optimalContract B δ U) always = quadCost B r δ U := by
  set M := quadRun B r δ hr h0 h1 with hM
  have hs := B.spread_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hp := B.p1_pos
  have h1' := sub_pos.2 h1
  have hψ := B.psi_pos
  set s := B.psi / B.dp with hsdef
  -- the levels grow at most linearly
  have hlev : ∀ k b, |(optimalContract B δ U k).toFun b| ≤
      (B.psi + |U| + s) + s * k.length := by
    intro k b
    have hw := abs_walk_le (B := B) U k
    have hsh := abs_shock_le (B := B) b
    have e : (optimalContract B δ U k).toFun b =
        B.psi + ((1 - δ) * walk B U k + (1 - δ) * shock B b) := by
      cases b <;> simp only [optimalContract, optimalLevels, Pair.toFun, shock, Bool.false_eq_true,
        ↓reduceIte] <;> ring
    have k1 : |(1 - δ) * walk B U k| ≤ |walk B U k| := by
      rw [abs_mul, abs_of_pos h1']
      have := mul_nonneg h0.le (abs_nonneg (walk B U k)); linarith
    have k2 : |(1 - δ) * shock B b| ≤ |shock B b| := by
      rw [abs_mul, abs_of_pos h1']
      have := mul_nonneg h0.le (abs_nonneg (shock B b)); linarith
    rw [e]
    have k3 := abs_add_le B.psi ((1 - δ) * walk B U k + (1 - δ) * shock B b)
    have k4 := abs_add_le ((1 - δ) * walk B U k) ((1 - δ) * shock B b)
    rw [abs_of_pos hψ] at k3
    linarith
  have hflow : ∀ e, Abs δ (M.pr e) (M.flow (optimalContract B δ U) e) := by
    intro e
    refine abs_of_linear h0.le h1 (LongRun.pr_isProb e) (a := (B.psi + |U| + s) + B.psi) (b := s)
      fun k => ?_
    have a1 := abs_le.1 (hlev k true)
    have a2 := abs_le.1 (hlev k false)
    have hpr := B.prob_mem (e k)
    have hd : 0 ≤ B.disutility (e k) ∧ B.disutility (e k) ≤ B.psi := by
      cases e k <;> simp [Binary.disutility, hψ.le]
    have e1 : M.flow (optimalContract B δ U) e k =
        (optimalContract B δ U k).mean (B.prob (e k)) - B.disutility (e k) := rfl
    simp only [Pair.toFun, Bool.false_eq_true, ↓reduceIte] at a1 a2
    set A := (B.psi + |U| + s) + s * k.length
    have m1 := mul_le_mul_of_nonneg_left a1.2 hpr.1
    have m2 := mul_le_mul_of_nonneg_left a2.2 (sub_nonneg.2 hpr.2.le)
    have m3 := mul_le_mul_of_nonneg_left a1.1 hpr.1
    have m4 := mul_le_mul_of_nonneg_left a2.1 (sub_nonneg.2 hpr.2.le)
    rw [e1, abs_le, Pair.mean]
    constructor <;> linarith
  have hrec : ∀ k, walk B U k =
      B.p1 * ((optimalContract B δ U k).hi + δ * walk B U (k ++ [true])) +
        (1 - B.p1) * ((optimalContract B δ U k).lo + δ * walk B U (k ++ [false])) - B.psi :=
    fun k => by rw [walk_snoc, walk_snoc]; exact (optimalLevels_spec _).1
  obtain ⟨hI, hval⟩ := LongRun.implements_of_oneShot (M := M) (v := optimalContract B δ U)
    (W := walk B U) (hflow always) hrec
    (fun k => by rw [walk_snoc, walk_snoc]; exact (optimalLevels_spec _).2.ge)
    (LongRun.tendsto_of_linear (abs_walk_le U))
  have hpay : Abs δ (M.pr always) (M.pay (optimalContract B δ U) always) := by
    set A := B.psi + |U| + s with hA
    have hA0 : 0 < A := by have := abs_nonneg U; linarith
    refine abs_of_quadratic h0.le h1 (LongRun.pr_isProb always)
      (a := A + r * A ^ 2 + s) (b := s + r * s ^ 2) fun k => ?_
    have e1 : M.pay (optimalContract B δ U) always k =
        ((optimalContract B δ U k).map fun u => u + r * u ^ 2 / 2).mean B.p1 :=
      LongRun.pay_always _ k
    have hn : (k.length : ℝ) ≤ 1 + (k.length : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((k.length : ℝ) - 1), Nat.cast_nonneg (α := ℝ) k.length]
    have hb : ∀ x : ℝ, |x| ≤ A + s * k.length →
        |x + r * x ^ 2 / 2| ≤ A + r * A ^ 2 + s + (s + r * s ^ 2) * (k.length : ℝ) ^ 2 := by
      intro x hx
      have h2 : x ^ 2 ≤ (A + s * k.length) ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
      have h3 : (A + s * k.length) ^ 2 ≤ 2 * A ^ 2 + 2 * (s ^ 2 * (k.length : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (A - s * k.length)]
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (half_pos hr).le
      have h5 := mul_le_mul_of_nonneg_left hn hs.le
      have h6 := abs_add_le x (r * x ^ 2 / 2)
      rw [abs_of_nonneg (by positivity : 0 ≤ r * x ^ 2 / 2)] at h6
      linarith
    have b1 := abs_le.1 (hb _ (hlev k true))
    have b2 := abs_le.1 (hb _ (hlev k false))
    simp only [Pair.toFun, Bool.false_eq_true, ↓reduceIte] at b1 b2
    set K := A + r * A ^ 2 + s + (s + r * s ^ 2) * (k.length : ℝ) ^ 2
    have m1 := mul_le_mul_of_nonneg_left b1.2 hp.le
    have m2 := mul_le_mul_of_nonneg_left b2.2 hq.le
    have m3 := mul_le_mul_of_nonneg_left b1.1 hp.le
    have m4 := mul_le_mul_of_nonneg_left b2.1 hq.le
    rw [e1, abs_le]
    simp only [Pair.mean, Pair.map]
    constructor <;> linarith
  refine ⟨hI, hflow, hpay, hval, ?_⟩
  -- the promises of the contract are those of the walk
  have hprom : ∀ k, M.promised (optimalContract B δ U) k = walk B U k := by
    intro k
    have e : from' k (optimalContract B δ U) = optimalContract B δ (walk B U k) := by
      funext j; simp only [from', optimalContract, walk_append]
    have h := LongRun.implements_of_oneShot (M := M) (v := from' k (optimalContract B δ U))
      (W := from' k (walk B U)) (Abs.from' (p := M.pr always) h0 LongRun.pr_always_mem
        (hflow always) k)
      (fun j => by
        have := hrec (k ++ j)
        simp only [List.append_assoc] at this
        exact this)
      (fun j => by
        have : B.psi / B.dp ≤ ((optimalContract B δ U (k ++ j)).hi +
            δ * walk B U ((k ++ j) ++ [true])) - ((optimalContract B δ U (k ++ j)).lo +
            δ * walk B U ((k ++ j) ++ [false])) := by
          rw [walk_snoc, walk_snoc]; exact (optimalLevels_spec _).2.ge
        simp only [List.append_assoc] at this
        exact this)
      (LongRun.tendsto_of_linear (a := |walk B U k|) (b := s) fun j => by
        simp only [from', walk_append]; exact abs_walk_le _ j)
    have h2 := h.2
    simpa [LongRun.promised, from'] using h2
  have t := quad_transversality (hflow always) hpay
  have hc : disc δ (M.pr always) (M.pay (optimalContract B δ U) always) =
      quadCost B r δ (M.promised (optimalContract B δ U) []) := by
    refine disc_eq_of_bellman (X := fun k => quadCost B r δ (M.promised (optimalContract B δ U) k))
      h0.le (LongRun.pr_isProb always) hpay (fun k => ?_) t
    have e1 : M.pay (optimalContract B δ U) always k =
        ((optimalContract B δ U k).map fun u => u + r * u ^ 2 / 2).mean B.p1 :=
      LongRun.pay_always _ k
    have e2 : M.pr always k = B.p1 := congrFun LongRun.pr_always k
    have b := quad_bellman (B := B) (r := r) h1 (hrec k)
    rw [e1, e2, hprom, hprom, hprom, b, walk_snoc, walk_snoc]
    have e3 := (optimalLevels_spec (B := B) (δ := δ) (walk B U k)).2
    have e4 : optimalContract B δ U k = optimalLevels B δ (walk B U k) := rfl
    rw [e4, e3]; ring
  rw [hprom] at hc
  exact hc

/-! ### The value function and uniqueness -/

/-- One period of the uniqueness argument: if the cost of the period and least continuation costs
`KH`, `KL` do not exceed the bound, the period follows the policy and the continuations have least
cost. -/
theorem quad_step (h0 : 0 < δ) (h1 : δ < 1) (hr : 0 < r) {x : Pair} {YH YL W KH KL : ℝ}
    (hW : W = B.p1 * (x.hi + δ * YH) + (1 - B.p1) * (x.lo + δ * YL) - B.psi)
    (hic : B.psi / B.dp ≤ (x.hi + δ * YH) - (x.lo + δ * YL))
    (g1 : quadCost B r δ YH ≤ KH) (g2 : quadCost B r δ YL ≤ KL)
    (hle : (x.map fun u => u + r * u ^ 2 / 2).mean B.p1 + δ * (B.p1 * KH + (1 - B.p1) * KL) ≤
      quadCost B r δ W) :
    x = optimalLevels B δ W ∧ (YH = W + shock B true ∧ KH ≤ quadCost B r δ YH) ∧
      YL = W + shock B false ∧ KL ≤ quadCost B r δ YL := by
  have hq := sub_pos.2 B.p1_lt_one
  have hp := B.p1_pos
  have h1' := sub_pos.2 h1
  have b := quad_bellman (B := B) (r := r) h1 hW
  have k1 := mul_nonneg hp.le (sq_nonneg (x.hi - (optimalLevels B δ W).hi))
  have k2 := mul_nonneg hq.le (sq_nonneg (x.lo - (optimalLevels B δ W).lo))
  have k3 := mul_nonneg hp.le (sq_nonneg (YH - (W + shock B true)))
  have k4 := mul_nonneg hq.le (sq_nonneg (YL - (W + shock B false)))
  have k5 := mul_nonneg (mul_pos (mul_pos (mul_pos hr h1') (mul_pos hp hq)) B.spread_pos).le
    (sub_nonneg.2 hic)
  have hδp := mul_pos h0 hp
  have hδq := mul_pos h0 hq
  have hδr : 0 < δ * (r * (1 - δ)) / 2 := half_pos (mul_pos h0 (mul_pos hr h1'))
  have m1 := mul_nonneg hδp.le (sub_nonneg.2 g1)
  have m2 := mul_nonneg hδq.le (sub_nonneg.2 g2)
  have n12 := mul_nonneg (half_pos hr).le (add_nonneg k1 k2)
  have n34 := mul_nonneg hδr.le (add_nonneg k3 k4)
  have z : ∀ {a x y : ℝ}, 0 < a → a * (x - y) ^ 2 ≤ 0 → x = y := fun ha hx =>
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (le_of_mul_le_mul_left (by linarith) ha) (sq_nonneg _)))
  have z12 : B.p1 * (x.hi - (optimalLevels B δ W).hi) ^ 2 +
      (1 - B.p1) * (x.lo - (optimalLevels B δ W).lo) ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (by linarith) (half_pos hr)
  have z34 : B.p1 * (YH - (W + shock B true)) ^ 2 +
      (1 - B.p1) * (YL - (W + shock B false)) ^ 2 ≤ 0 :=
    le_of_mul_le_mul_left (by linarith) hδr
  have c1 : KH ≤ quadCost B r δ YH := sub_nonpos.1 (le_of_mul_le_mul_left (by linarith) hδp)
  have c2 : KL ≤ quadCost B r δ YL := sub_nonpos.1 (le_of_mul_le_mul_left (by linarith) hδq)
  refine ⟨?_, ⟨z hp (by linarith), c1⟩, z hq (by linarith), c2⟩
  ext
  · exact z hp (by linarith)
  · exact z hq (by linarith)

/-- The levels of a contract whose cost does not exceed the bound are those of the policy. -/
theorem quad_unique (hI : (quadRun B r δ hr h0 h1).Implements v always)
    (hP : Abs δ ((quadRun B r δ hr h0 h1).pr always) ((quadRun B r δ hr h0 h1).pay v always))
    (hle : (quadRun B r δ hr h0 h1).cost v always ≤
      quadCost B r δ ((quadRun B r δ hr h0 h1).value v always)) (k : List Bool) :
    v k = optimalContract B δ ((quadRun B r δ hr h0 h1).value v always) k := by
  induction k generalizing v with
  | nil =>
    obtain ⟨p1, p2, hc⟩ := LongRun.cost_always (M := quadRun B r δ hr h0 h1) hP
    have g1 := quad_cost_ge (hr := hr) (h0 := h0) (h1 := h1) (hI.next true) p1
    have g2 := quad_cost_ge (hr := hr) (h0 := h0) (h1 := h1) (hI.next false) p2
    exact (quad_step h0 h1 hr (LongRun.promised_eq (M := quadRun B r δ hr h0 h1) hI.1 [])
      (LongRun.equation_8_57 hI []) g1 g2 (hc.symm.trans_le hle)).1
  | cons b k ih =>
    obtain ⟨p1, p2, hc⟩ := LongRun.cost_always (M := quadRun B r δ hr h0 h1) hP
    have g1 := quad_cost_ge (hr := hr) (h0 := h0) (h1 := h1) (hI.next true) p1
    have g2 := quad_cost_ge (hr := hr) (h0 := h0) (h1 := h1) (hI.next false) p2
    obtain ⟨-, ⟨y1, c1⟩, y2, c2⟩ := quad_step h0 h1 hr
      (LongRun.promised_eq (M := quadRun B r δ hr h0 h1) hI.1 [])
      (LongRun.equation_8_57 hI []) g1 g2 (hc.symm.trans_le hle)
    cases b
    · have := ih (hI.next false) p2 c2
      have e : (quadRun B r δ hr h0 h1).value (after false v) always = _ := y2
      rw [e] at this
      exact this
    · have := ih (hI.next true) p1 c1
      have e : (quadRun B r δ hr h0 h1).value (after true v) always = _ := y1
      rw [e] at this
      exact this

/-- `quadCost` increases in the promise wherever `h` increases at the constant level
`ψ + (1 - δ) U` that gives the promise without risk. -/
theorem quadCost_mono (h1 : δ < 1) (hr : 0 < r) (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U)) {W : ℝ}
    (hW : U ≤ W) : quadCost B r δ U ≤ quadCost B r δ W ∧
      (quadCost B r δ W ≤ quadCost B r δ U → W = U) := by
  have h1' := sub_pos.2 h1
  have e : quadCost B r δ W - quadCost B r δ U =
      (W - U) * (1 + r * (B.psi + (1 - δ) * U)) + r * (1 - δ) / 2 * (W - U) ^ 2 := by
    unfold quadCost; ring
  have k1 := mul_nonneg (sub_nonneg.2 hW) hU
  have k2 := mul_nonneg (half_pos (mul_pos hr h1')).le (sq_nonneg (W - U))
  refine ⟨by linarith, fun h => ?_⟩
  have : (W - U) ^ 2 = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith)
    (half_pos (mul_pos hr h1'))) (sq_nonneg _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- **The value function (8.73), corrected, and the optimal contract** (Laffont-Martimort,
pp. 315-316). For quadratic `h` and every promise `U` at which `h` is increasing at `ψ + (1 - δ) U`:
the contract generated by the policy (8.69)-(8.72) is optimal among **all** long-term contracts that
induce high effort after every history against all deviations and give the agent at least `U`; it is
the only optimal contract; and the principal's value is `V(U) = α - β U - γ U² / 2` with
`α = (π₁S̄ + (1 - π₁)S̲ - ψ - rψ²/2) / (1 - δ) - r π₁(1 - π₁)ψ² / (2Δπ²)`, `β = 1 + rψ` and
`γ = r (1 - δ)`. -/
theorem equation_8_73 (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U)) (S : Pair) :
    (quadRun B r δ hr h0 h1).IsOptimal S U (optimalContract B δ U) ∧
      (∀ v, (quadRun B r δ hr h0 h1).IsOptimal S U v ↔ v = optimalContract B δ U) ∧
      (quadRun B r δ hr h0 h1).profit S (optimalContract B δ U) always =
        ((S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2) / (1 - δ) -
          r * (B.p1 * (1 - B.p1)) * B.psi ^ 2 / (2 * B.dp ^ 2)) -
        (1 + r * B.psi) * U - r * (1 - δ) * U ^ 2 / 2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := optimalContract_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1) U
  have hf : (quadRun B r δ hr h0 h1).Feasible U (optimalContract B δ U) always :=
    ⟨fun k => ⟨Set.mem_univ _, Set.mem_univ _⟩, a1, a3, a4.ge⟩
  have hopt : (quadRun B r δ hr h0 h1).IsOptimal S U (optimalContract B δ U) := by
    refine (LongRun.isOptimal_iff_cost (M := quadRun B r δ hr h0 h1)).2 ⟨hf, fun w hw => ?_⟩
    rw [a5]
    exact (quadCost_mono h1 hr hU hw.2.2.2).1.trans
      (quad_cost_ge (hr := hr) (h0 := h0) (h1 := h1) hw.2.1 hw.2.2.1)
  refine ⟨hopt, fun v => ⟨fun hv => ?_, fun h => h ▸ hopt⟩, ?_⟩
  · have hc := (LongRun.isOptimal_iff_cost.1 hv).2 _ hf
    have hv1 := hv.1
    rw [a5] at hc
    have g1 := quad_cost_ge (hr := hr) (h0 := h0) (h1 := h1) hv1.2.1 hv1.2.2.1
    have g2 := quadCost_mono (W := (quadRun B r δ hr h0 h1).value v always) h1 hr hU hv1.2.2.2
    have e := g2.2 (g1.trans hc)
    funext k
    have := quad_unique (hr := hr) (h0 := h0) (h1 := h1) hv1.2.1 hv1.2.2.1 (hc.trans g2.1) k
    rwa [e] at this
  · have h2 := LongRun.profit_always (M := quadRun B r δ hr h0 h1) (S := S) a3
    rw [h2, a5]
    have hq : 1 - δ ≠ 0 := (sub_pos.2 h1).ne'
    have hd := B.dp_pos.ne'
    have e : (quadRun B r δ hr h0 h1).B = B := rfl
    have e' : (quadRun B r δ hr h0 h1).δ = δ := rfl
    rw [e, e']
    unfold quadCost
    field_simp
    ring

/-- **The Markov property** (Laffont-Martimort, p. 313 and footnote 10), derived for the quadratic
model: under the optimal contract the utility levels after any history, and the next promises,
depend on the history only through the utility promised after it, by (8.69)-(8.72). -/
theorem claim_8_markov (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U)) {S : Pair}
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) (k : List Bool) :
    v k = optimalLevels B δ ((quadRun B r δ hr h0 h1).promised v k) ∧
      (∀ b, (quadRun B r δ hr h0 h1).promised v (k ++ [b]) =
        (quadRun B r δ hr h0 h1).promised v k + shock B b) ∧
      (quadRun B r δ hr h0 h1).promised v [] = U := by
  have e := ((equation_8_73 (hr := hr) (h0 := h0) (h1 := h1) hU S).2.1 v).1 hv
  have hprom : ∀ k, (quadRun B r δ hr h0 h1).promised v k = walk B U k := by
    intro k
    have e2 : from' k (optimalContract B δ U) = optimalContract B δ (walk B U k) := by
      funext j; simp only [from', optimalContract, walk_append]
    unfold LongRun.promised
    rw [e, e2]
    exact (optimalContract_spec (hr := hr) (h0 := h0) (h1 := h1) (walk B U k)).2.2.2.1
  refine ⟨by rw [hprom, e]; rfl, fun b => by rw [hprom, hprom, walk_snoc], hprom []⟩

/-- **The printed coefficient `β = 1 + r` is wrong** (Laffont-Martimort, p. 316): unless `ψ = 1` or
`U = 0`, the principal's optimal profit is not `α - (1 + r) U - γ U² / 2` with the printed `α` and
`γ`. -/
theorem equation_8_73_printed_false (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U)) (S : Pair)
    (hψ : B.psi ≠ 1) (hU0 : U ≠ 0) (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) :
    (quadRun B r δ hr h0 h1).profit S v always ≠
      ((S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2) / (1 - δ) -
        r * (B.p1 * (1 - B.p1)) * B.psi ^ 2 / (2 * B.dp ^ 2)) -
      (1 + r) * U - r * (1 - δ) * U ^ 2 / 2 := by
  obtain ⟨-, h2, h3⟩ := equation_8_73 (hr := hr) (h0 := h0) (h1 := h1) hU S
  rw [(h2 v).1 hv, h3]
  intro h
  have : r * U * (B.psi - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact (mul_ne_zero hr.ne' hU0) h
  · exact hψ (sub_eq_zero.1 h)

/-- **The display (8.73) as printed omits `δ α`** (Laffont-Martimort, p. 316). At the promise `U =
0` its right-hand side is `(1 - δ) V(0)`, not `V(0)`. -/
theorem equation_8_73_display_printed_false (S : Pair)
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) :
    let g := r * (1 - δ)
    S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2 - B.p1 * (1 - B.p1) * B.psi ^ 2 / (2 * B.dp ^ 2) *
        ((r * (g / r) ^ 2 + g * δ) / (g / r + δ) ^ 2) =
      (1 - δ) * (quadRun B r δ hr h0 h1).profit S v always := by
  intro g
  have hq : 1 - δ ≠ 0 := (sub_pos.2 h1).ne'
  have hd := B.dp_pos.ne'
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  obtain ⟨-, h2, h3⟩ := equation_8_73 (hr := hr) (h0 := h0) (h1 := h1) hU S
  rw [(h2 v).1 hv, h3]
  have e1 : g / r = 1 - δ := by simp only [g]; field_simp
  rw [e1]
  have e2 : 1 - δ + δ = 1 := by ring
  rw [e2]
  simp only [g]
  field_simp
  ring

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The distribution of promised utilities

Laffont and Martimort, (8.66)-(8.68), Figure 8.4 and (8.75)-(8.76) (pp. 315-319), for the optimal
contract of the quadratic model.

* `equation_8_66_8_68`: the martingale properties of the marginal value, of the promise and of the
  marginal cost of utility.
* `claim_8_expected_promise`, `claim_8_state_count`, `figure_8_4`: the expected promise is constant,
  and a promise depends only on the number of high outputs.
* `claim_8_binomial`: the probability of `n` high outputs, with the printed exponents refuted.
* `equation_8_75_8_76`: the transfers.
* `OutputProcess`, `claim_8_clt`: the central limit theorem for the promises.
* `claim_8_transfers_printed_false`: the transfers have no limit distribution.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints MeasureTheory ProbabilityTheory

variable {B : Binary} {r δ : ℝ} {hr : 0 < r} {h0 : 0 < δ} {h1 : δ < 1} {S : Pair} {U : ℝ}
  {v : Contract}

theorem shock_mean : B.p1 * shock B true + (1 - B.p1) * shock B false = 0 := by
  simp only [shock, Bool.false_eq_true, ↓reduceIte]; ring

/-- The marginal value `V'(U) = -(β + γ U)` of a promise in the quadratic model. -/
noncomputable def marginalValue (B : Binary) (r δ U : ℝ) : ℝ :=
  -(1 + r * B.psi + r * (1 - δ) * U)

/-- `marginalValue` is the derivative of the value function (8.73). -/
theorem marginalValue_hasDerivAt (U : ℝ) :
    HasDerivAt (fun U => -quadCost B r δ U) (marginalValue B r δ U) U := by
  have h2 := (((hasDerivAt_id' U).const_mul (1 + r * B.psi)).add
    ((hasDerivAt_pow 2 U).const_mul (r * (1 - δ) / 2))).const_add
      ((B.psi + r * B.psi ^ 2 / 2) / (1 - δ) + r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2)
  have e : (fun U => -quadCost B r δ U) = fun U => -((B.psi + r * B.psi ^ 2 / 2) / (1 - δ) +
      r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2 +
        ((1 + r * B.psi) * U + r * (1 - δ) / 2 * U ^ 2)) := by
    funext U; unfold quadCost; ring
  rw [e]
  refine h2.neg.congr_deriv ?_
  unfold marginalValue; norm_num; ring

/-- **(8.66)-(8.68)** (Laffont-Martimort, p. 315). Along the optimal contract, after every history:
`V'(U) = E[V'(Ũ)]`, `U = E[Ũ]`, `r (ū - u̲) = γ (Ū - U̲)`, and the marginal cost of the current
utility is minus the marginal value of the promise made with it, which are (8.59)-(8.60) with
(8.62)-(8.63). The current spread is `(1 - δ) ψ / Δπ` (p. 317), and the contract has memory. -/
theorem equation_8_66_8_68 (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) (k : List Bool) :
    let P := (quadRun B r δ hr h0 h1).promised v
    marginalValue B r δ (P k) = B.p1 * marginalValue B r δ (P (k ++ [true])) +
        (1 - B.p1) * marginalValue B r δ (P (k ++ [false])) ∧
      P k = B.p1 * P (k ++ [true]) + (1 - B.p1) * P (k ++ [false]) ∧
      r * ((v k).hi - (v k).lo) = r * (1 - δ) * (P (k ++ [true]) - P (k ++ [false])) ∧
      (1 + r * (v k).hi = -marginalValue B r δ (P (k ++ [true])) ∧
        1 + r * (v k).lo = -marginalValue B r δ (P (k ++ [false]))) ∧
      (v k).hi - (v k).lo = (1 - δ) * (B.psi / B.dp) ∧
      (v k).lo < (v k).hi ∧ P (k ++ [false]) < P (k ++ [true]) := by
  intro P
  obtain ⟨e1, e2, -⟩ := claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv k
  have s := B.spread_pos
  have h1' := sub_pos.2 h1
  have k1 := mul_pos h1' s
  simp only [P, e2, e1, optimalLevels, shock, marginalValue, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by ring, by ring, by ring, ⟨by ring, by ring⟩, by ring, by linarith, by linarith⟩

/-- **p. 317** (Laffont-Martimort): the expected promise at every date, over all histories, is the
initial promise; with the reservation utility `U = 0` it is always zero. -/
theorem claim_8_expected_promise (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) (i : ℕ) :
    expect i (fun _ => B.p1) ((quadRun B r δ hr h0 h1).promised v) = U := by
  induction i with
  | zero => exact (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv []).2.2
  | succ i ih =>
    rw [expect_succ_last]
    refine Eq.trans ?_ ih
    congr 1
    funext k
    exact (equation_8_66_8_68 (hr := hr) (h0 := h0) (h1 := h1) hU hv k).2.1.symm

theorem walk_count (U : ℝ) (k : List Bool) : walk B U k = U +
    k.count true * ((1 - B.p1) * B.psi / B.dp) +
      (k.length - k.count true) * (-(B.p1 * B.psi / B.dp)) := by
  induction k generalizing U with
  | nil => simp [walk]
  | cons b k ih =>
    change walk B (U + shock B b) k = _
    rw [ih]
    cases b <;> simp [shock] <;> ring

/-- **`U(hᵢ) = Uᵢ(n)`** (Laffont-Martimort, p. 318): the promise after a history of `i` outputs with
`n` high ones is `U + n (1 - π₁)ψ/Δπ - (i - n) π₁ψ/Δπ`. -/
theorem claim_8_state_count (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) (k : List Bool) :
    (quadRun B r δ hr h0 h1).promised v k = U + k.count true * ((1 - B.p1) * B.psi / B.dp) +
      (k.length - k.count true) * (-(B.p1 * B.psi / B.dp)) := by
  rw [← walk_count]
  induction k using List.reverseRecOn with
  | nil => exact (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv []).2.2
  | append_singleton k b ih =>
    rw [(claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv k).2.1, ih, walk_snoc]

/-- **Figure 8.4** (Laffont-Martimort, p. 318): the promises up to period 3 from `U = 0`. The book's
histories list the latest output first; the promise does not depend on the order. -/
theorem figure_8_4 (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) :
    let P := (quadRun B r δ hr h0 h1).promised v
    P [] = 0 ∧ P [true] = (1 - B.p1) * B.psi / B.dp ∧ P [false] = -(B.p1 * B.psi / B.dp) ∧
      P [true, true] = 2 * (1 - B.p1) * B.psi / B.dp ∧
      P [true, false] = (1 - 2 * B.p1) * B.psi / B.dp ∧ P [false, true] = P [true, false] ∧
      P [false, false] = -2 * B.p1 * B.psi / B.dp := by
  intro P
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have key := fun k => claim_8_state_count (hr := hr) (h0 := h0) (h1 := h1) hU hv k
  simp only [P, key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- **The binomial distribution** (Laffont-Martimort, p. 318), corrected: the probability of `n`
high outputs in `i` periods is `C(i, n) π₁ⁿ (1 - π₁)^(i - n)`. -/
theorem claim_8_binomial (p : ℝ) (i n : ℕ) :
    expect i (fun _ => p) (fun k => if k.count true = n then 1 else 0) =
      (i.choose n : ℝ) * p ^ n * (1 - p) ^ (i - n) := by
  induction i generalizing n with
  | zero =>
    cases n <;> simp [expect]
  | succ i ih =>
    have e1 : after true (fun k : List Bool => if k.count true = n then (1 : ℝ) else 0) =
        fun k => if k.count true + 1 = n then 1 else 0 := by funext k; simp [after]
    have e2 : after false (fun k : List Bool => if k.count true = n then (1 : ℝ) else 0) =
        fun k => if k.count true = n then 1 else 0 := by funext k; simp [after]
    have e3 : ∀ b, after b (fun _ : List Bool => p) = fun _ => p := fun _ => rfl
    rw [expect, e1, e2, e3, e3, ih]
    cases n with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, expect_const,
        Nat.choose_zero_right, pow_zero, Nat.sub_zero]
      push_cast; ring
    | succ n =>
      simp only [Nat.add_right_cancel_iff, ih, Nat.choose_succ_succ, Nat.add_sub_add_right]
      rcases lt_or_ge i (n + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt h]; push_cast; ring
      · have e4 : i - n = (i - (n + 1)) + 1 := by omega
        rw [e4]; push_cast; ring

/-- **The printed probability is wrong** (Laffont-Martimort, p. 318): `C(i, n) π₁^i (1 - π₁)^(n -
i)` is not the probability of `n` high outputs in `i` periods. -/
theorem claim_8_binomial_printed_false : ∃ (p : ℝ) (i n : ℕ), 0 < p ∧ p < 1 ∧ n ≤ i ∧
    expect i (fun _ => p) (fun k => if k.count true = n then 1 else 0) ≠
      (i.choose n : ℝ) * p ^ i * (1 - p) ^ ((n : ℤ) - i) := by
  refine ⟨1 / 2, 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [claim_8_binomial]
  norm_num [Nat.choose]

/-- **(8.75)-(8.76)** (Laffont-Martimort, p. 318): after a history of `i` outputs with `n` high
ones, starting from `U = 0`, the transfers of the optimal contract are
`h(ψ + (1 - δ)((1 - π₁)ψ/Δπ + Uᵢ(n)))` and `h(ψ + (1 - δ)(-π₁ψ/Δπ + Uᵢ(n)))`. -/
theorem equation_8_75_8_76 (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) (k : List Bool) :
    let h := (quadRun B r δ hr h0 h1).h
    let Ui := k.count true * ((1 - B.p1) * B.psi / B.dp) +
      (k.length - k.count true) * (-(B.p1 * B.psi / B.dp))
    h (v k).hi = h (B.psi + (1 - δ) * ((1 - B.p1) * B.psi / B.dp + Ui)) ∧
      h (v k).lo = h (B.psi + (1 - δ) * (-(B.p1 * B.psi / B.dp) + Ui)) := by
  intro h Ui
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have e := (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv k).1
  rw [claim_8_state_count (hr := hr) (h0 := h0) (h1 := h1) hU hv k] at e
  constructor
  · congr 1; rw [e]; simp only [optimalLevels, Ui]; ring
  · congr 1; rw [e]; simp only [optimalLevels, Ui]; ring

/-! ### The central limit theorem -/

/-- The outputs of successive periods under high effort on a probability space: independent, each
high with probability `p`. -/
structure OutputProcess {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) where
  /-- The output of each period. -/
  q : ℕ → Ω → Bool
  measurable : ∀ i, Measurable (q i)
  indep : iIndepFun q P
  high : ∀ i, P.real (q i ⁻¹' {true}) = p

/-- Such a process exists for every probability `p`. -/
theorem outputProcess_exists {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P),
      Nonempty (OutputProcess P p) := by
  let μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1 - p) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]; simp
  obtain ⟨Ω, m, P, X, hX, hXμ, hi, hP⟩ := exists_iid ℕ μ
  refine ⟨Ω, m, P, hP, ⟨⟨X, hX, hi, fun i => ?_⟩⟩⟩
  rw [measureReal_def, ← Measure.map_apply (hX i) (measurableSet_singleton _), (hXμ i).map_eq]
  simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    MeasurableSpace.measurableSet_top, Measure.dirac_apply', Set.indicator, Set.mem_singleton_iff,
    smul_eq_mul, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, add_zero]
  exact ENNReal.toReal_ofReal hp0

namespace OutputProcess

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}

/-- The history of the first `i` outputs. -/
def hist (Q : OutputProcess P p) (i : ℕ) (ω : Ω) : List Bool :=
  (List.range i).map fun j => Q.q j ω

theorem hist_succ (Q : OutputProcess P p) (i : ℕ) (ω : Ω) :
    Q.hist (i + 1) ω = Q.hist i ω ++ [Q.q i ω] := by simp [hist, List.range_succ]

/-- A function of the first `i` outputs is a measurable function of the vector of these outputs. -/
theorem hist_factor (Q : OutputProcess P p) (i : ℕ) (f : List Bool → ℝ) :
    ∃ g : (Finset.range i → Bool) → ℝ, Measurable g ∧
      (fun ω => f (Q.hist i ω)) = g ∘ fun ω (j : Finset.range i) => Q.q j ω := by
  refine ⟨fun x => f ((List.range i).map fun j =>
    if h : j ∈ Finset.range i then x ⟨j, h⟩ else false), measurable_of_countable _, ?_⟩
  funext ω
  simp only [Function.comp, hist]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have : j ∈ Finset.range i := Finset.mem_range.2 (List.mem_range.1 hj)
  simp [this]

theorem integrable_hist [IsProbabilityMeasure P] (Q : OutputProcess P p) (i : ℕ)
    (f : List Bool → ℝ) : Integrable (fun ω => f (Q.hist i ω)) P := by
  obtain ⟨g, hg, e⟩ := Q.hist_factor i f
  have hm : Measurable fun ω (j : Finset.range i) => Q.q j ω :=
    Measurable.of_eval fun j => Q.measurable j
  rw [e]
  obtain ⟨C, hC⟩ := (Set.finite_range fun x => ‖g x‖).bddAbove
  exact Integrable.of_bound (hg.comp hm).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC ⟨_, rfl⟩)

/-- The expectations over histories of the model are the integrals over this probability space. -/
theorem integral_hist [IsProbabilityMeasure P] (Q : OutputProcess P p) (i : ℕ)
    (f : List Bool → ℝ) : ∫ ω, f (Q.hist i ω) ∂P = expect i (fun _ => p) f := by
  induction i generalizing f with
  | zero => simp [hist, expect]
  | succ i ih =>
    have hm : ∀ b : Bool, Measurable fun x : Bool => if x = b then (1 : ℝ) else 0 := fun b =>
      measurable_of_countable _
    -- the last output is independent of the earlier ones
    have hind : ∀ (b : Bool) (f : List Bool → ℝ),
        ∫ ω, f (Q.hist i ω) * (if Q.q i ω = b then 1 else 0) ∂P =
          (∫ ω, f (Q.hist i ω) ∂P) * ∫ ω, (if Q.q i ω = b then (1 : ℝ) else 0) ∂P := by
      intro b f
      obtain ⟨g, hg, e⟩ := Q.hist_factor i f
      have h1 := Q.indep.indepFun_finset (Finset.range i) {i} (by simp) Q.measurable
      have h2 := h1.comp (φ := g)
        (ψ := fun x : ({i} : Finset ℕ) → Bool => if x ⟨i, by simp⟩ = b then (1 : ℝ) else 0) hg
        (measurable_of_countable _)
      rw [← e] at h2
      exact h2.integral_fun_mul_eq_mul_integral
        (Q.integrable_hist i f).aestronglyMeasurable
        ((hm b).comp (Q.measurable i)).aestronglyMeasurable
    have ht : ∫ ω, (if Q.q i ω = true then (1 : ℝ) else 0) ∂P = p := by
      have h := integral_indicator_one (μ := P) ((Q.measurable i) (measurableSet_singleton true))
      rw [Q.high i] at h
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)) h
      simp [Set.indicator]
    have hf : ∫ ω, (if Q.q i ω = false then (1 : ℝ) else 0) ∂P = 1 - p := by
      have e : (fun ω => if Q.q i ω = false then (1 : ℝ) else 0) =
          fun ω => 1 - if Q.q i ω = true then (1 : ℝ) else 0 := by
        funext ω; cases Q.q i ω <;> simp
      rw [e, integral_sub (integrable_const _), ht]
      · simp
      · exact Integrable.of_bound ((hm true).comp (Q.measurable i)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by cases Q.q i ω <;> simp)
    have e : (fun ω => f (Q.hist (i + 1) ω)) = fun ω =>
        f (Q.hist i ω ++ [true]) * (if Q.q i ω = true then 1 else 0) +
          f (Q.hist i ω ++ [false]) * (if Q.q i ω = false then 1 else 0) := by
      funext ω; rw [hist_succ]; cases Q.q i ω <;> simp
    have hi : ∀ b : Bool, Integrable (fun ω =>
        f (Q.hist i ω ++ [b]) * (if Q.q i ω = b then 1 else 0)) P := fun b =>
      (Q.integrable_hist i fun k => f (k ++ [b])).mul_of_top_left
        (memLp_top_of_bound ((hm b).comp (Q.measurable i)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by split_ifs <;> simp))
    rw [e, integral_add (hi true) (hi false), hind true fun k => f (k ++ [true]),
      hind false fun k => f (k ++ [false]), ht, hf,
      ih fun k => f (k ++ [true]), ih fun k => f (k ++ [false]), expect_succ_last, expect_add]
    have c1 := expect_const_mul i (fun _ => p) (fun k => f (k ++ [true])) p
    have c2 := expect_const_mul i (fun _ => p) (fun k => f (k ++ [false])) (1 - p)
    rw [c1, c2]; ring

theorem walk_hist (Q : OutputProcess P p) (U : ℝ) (i : ℕ) (ω : Ω) :
    walk B U (Q.hist i ω) = U + ∑ j ∈ Finset.range i, shock B (Q.q j ω) := by
  induction i with
  | zero => simp [hist, walk]
  | succ i ih => rw [hist_succ, walk_snoc, ih, Finset.sum_range_succ]; ring

end OutputProcess

/-- The standard deviation `(ψ / Δπ) √(π₁(1 - π₁))` of the change of the promise in one period. -/
noncomputable def shockSd (B : Binary) : ℝ := B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1))

theorem shockSd_pos : 0 < shockSd B :=
  mul_pos B.spread_pos (Real.sqrt_pos.2 (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)))

/-- **The central limit theorem for promises** (Laffont-Martimort, p. 319). Along the optimal
contract from `U = 0`, the promise `Ũᵢ` divided by `(ψ / Δπ) √(π₁(1 - π₁) i)` converges in law to
the standard normal distribution. -/
theorem claim_8_clt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : OutputProcess P B.p1) (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) :
    TendstoInDistribution
      (fun (i : ℕ) ω => (quadRun B r δ hr h0 h1).promised v (Q.hist i ω) /
        (B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1) * i)))
      Filter.atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have hsd := shockSd_pos (B := B)
  let X : ℕ → Ω → ℝ := fun i ω => shock B (Q.q i ω) / shockSd B
  let g : Bool → ℝ := fun b => shock B b / shockSd B
  have hg : Measurable g := measurable_of_countable _
  have hmap : ∀ i, P.map (Q.q i) = P.map (Q.q 0) := by
    intro i
    have hr1 : ∀ j, P (Q.q j ⁻¹' {true}) = ENNReal.ofReal B.p1 := fun j => by
      have h := Q.high j
      rw [measureReal_def] at h
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (Q.q j ⁻¹' {true})), h]
    have hr2 : ∀ j, P (Q.q j ⁻¹' {false}) = 1 - ENNReal.ofReal B.p1 := fun j => by
      have : Q.q j ⁻¹' {false} = (Q.q j ⁻¹' {true})ᶜ := by ext ω; simp
      rw [this, prob_compl_eq_one_sub ((Q.measurable j) (measurableSet_singleton _)), hr1]
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (Q.measurable i) (measurableSet_singleton _),
      Measure.map_apply (Q.measurable 0) (measurableSet_singleton _)]
    cases b
    · rw [hr2, hr2]
    · rw [hr1, hr1]
  have hid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    IdentDistrib.comp ⟨(Q.measurable i).aemeasurable, (Q.measurable 0).aemeasurable, hmap i⟩ hg
  have hind : iIndepFun X P := Q.indep.comp (fun _ => g) fun _ => hg
  -- mean and variance of one shock
  have hint : ∀ f : Bool → ℝ, ∫ ω, f (Q.q 0 ω) ∂P = B.p1 * f true + (1 - B.p1) * f false := by
    intro f
    have := Q.integral_hist 1 fun k => f (k.headD true)
    simpa [OutputProcess.hist, expect, after] using this
  have hm0 : ∫ ω, X 0 ω ∂P = 0 := by
    rw [hint g]
    have := shock_mean (B := B)
    simp only [g]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, this, zero_div]
  have hm1 : ∫ ω, (X 0 ^ 2) ω ∂P = 1 := by
    have e : (fun ω => (X 0 ^ 2) ω) = fun ω => (fun b => g b ^ 2) (Q.q 0 ω) := rfl
    rw [e, hint fun b => g b ^ 2]
    have hs : shockSd B ^ 2 = (B.psi / B.dp) ^ 2 * (B.p1 * (1 - B.p1)) := by
      unfold shockSd
      rw [mul_pow, Real.sq_sqrt (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le]
    simp only [g, div_pow]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq (pow_pos hsd 2).ne', hs]
    simp only [shock, Bool.false_eq_true, ↓reduceIte]; ring
  have h := tendstoInDistribution_inv_sqrt_mul_sum (P := P) (P' := gaussianReal 0 1) (X := X)
    (Y := (id : ℝ → ℝ)) ⟨aemeasurable_id, Measure.map_id⟩ hm0 hm1 hind hid
  have e : (fun (i : ℕ) ω => (quadRun B r δ hr h0 h1).promised v (Q.hist i ω) /
      (B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1) * i))) =
      fun (i : ℕ) ω => (Real.sqrt i)⁻¹ * ∑ k ∈ Finset.range i, X k ω := by
    funext i ω
    rw [claim_8_state_count (hr := hr) (h0 := h0) (h1 := h1) hU hv, ← walk_count, Q.walk_hist,
      zero_add, Real.sqrt_mul (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le, ← mul_assoc,
      ← Finset.sum_div]
    change _ / (shockSd B * Real.sqrt i) = _
    rw [div_mul_eq_div_div]; ring
  rw [e]
  exact h

/-- **The transfers have no limit distribution** (Laffont-Martimort, p. 319: the convergence "allows
also to obtain the convergence of the random transfers `t̄ᵢ` and `t̲ᵢ` towards two limit
distributions"). The spread of the promises grows without bound, and with it that of the transfers:
whatever the current output `b`, the transfer of period `i` converges in law to no random
variable. -/
theorem claim_8_transfers_printed_false {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : OutputProcess P B.p1)
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S 0 v) (b : Bool) :
    ¬ ∃ (T : ℝ → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), TendstoInDistribution
      (fun (i : ℕ) ω => (quadRun B r δ hr h0 h1).h ((v (Q.hist i ω)).toFun b))
      Filter.atTop T (fun _ => P) μ := by
  rintro ⟨T, μ, hμ, hT⟩
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * 0) := by
    have := mul_pos hr B.psi_pos; linarith
  have h1' := sub_pos.2 h1
  have hsd := shockSd_pos (B := B)
  -- the numbers `1 / √i` converge to zero in probability
  have hc : Filter.Tendsto (fun i : ℕ => (Real.sqrt i)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hc' : ∀ a : ℝ, TendstoInMeasure P (fun (i : ℕ) (_ : Ω) => a * (Real.sqrt i)⁻¹) Filter.atTop
      fun _ => (0 : ℝ) := by
    intro a
    refine tendstoInMeasure_of_tendsto_ae (fun i => aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ => ?_)
    simpa using hc.const_mul a
  -- `√(1 + 2 r t) = |1 + r u|`
  set a := 1 + r * B.psi + r * (1 - δ) * shock B b
  have hval : ∀ (i : ℕ) ω, Real.sqrt |1 + 2 * r * (quadRun B r δ hr h0 h1).h
      ((v (Q.hist i ω)).toFun b)| = |a + r * (1 - δ) *
        (quadRun B r δ hr h0 h1).promised v (Q.hist i ω)| := by
    intro i ω
    have e := (claim_8_markov (hr := hr) (h0 := h0) (h1 := h1) hU hv (Q.hist i ω)).1
    set W := (quadRun B r δ hr h0 h1).promised v (Q.hist i ω)
    have e1 : (v (Q.hist i ω)).toFun b = B.psi + W * (1 - δ) + (1 - δ) * shock B b := by
      rw [e]
      cases b <;> simp only [optimalLevels, Pair.toFun, shock, Bool.false_eq_true, ↓reduceIte] <;>
        ring
    have e2 : 1 + 2 * r * (quadRun B r δ hr h0 h1).h ((v (Q.hist i ω)).toFun b) =
        (a + r * (1 - δ) * W) ^ 2 := by
      change 1 + 2 * r * ((v (Q.hist i ω)).toFun b + r * (v (Q.hist i ω)).toFun b ^ 2 / 2) = _
      rw [e1]; simp only [a]; ring
    rw [e2, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  -- scaled by `1 / √i` this has limit zero if the transfers converge
  have l1 := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => x.2 * Real.sqrt |1 + 2 * r * x.1|) (by fun_prop) (hc' 1)
    fun i => aemeasurable_const
  -- and the limit law of `|r (1 - δ) N|` by the central limit theorem
  have l2 := (claim_8_clt (hr := hr) (h0 := h0) (h1 := h1) Q hv
    ).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun x : ℝ × ℝ => |x.2 + r * (1 - δ) * shockSd B * x.1|) (by fun_prop) (hc' a)
    fun i => aemeasurable_const
  have e : (fun (i : ℕ) ω => |a * (Real.sqrt i)⁻¹ + r * (1 - δ) * shockSd B *
      ((quadRun B r δ hr h0 h1).promised v (Q.hist i ω) /
        (B.psi / B.dp * Real.sqrt (B.p1 * (1 - B.p1) * i)))|) =
      fun (i : ℕ) ω => 1 * (Real.sqrt i)⁻¹ * Real.sqrt |1 + 2 * r *
        (quadRun B r δ hr h0 h1).h ((v (Q.hist i ω)).toFun b)| := by
    funext i ω
    rw [hval, Real.sqrt_mul (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le, ← mul_assoc (_ / _)]
    change |a * (Real.sqrt i)⁻¹ + r * (1 - δ) * shockSd B * (_ / (shockSd B * Real.sqrt i))| = _
    rw [one_mul, ← abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (i : ℝ))), ← abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg (i : ℝ)))]
    congr 1
    rw [div_mul_eq_div_div]
    field_simp
  rw [e] at l2
  have huniq := tendstoInDistribution_unique _ l1 l2
  -- the first limit is zero, the second is not
  have m1 : μ.map (fun ω => (0 : ℝ) * Real.sqrt |1 + 2 * r * T ω|) {0} = 1 := by
    simp only [zero_mul]
    rw [Measure.map_const]; simp
  have m2 : (gaussianReal 0 1).map (fun ω => |(0 : ℝ) + r * (1 - δ) * shockSd B * id ω|) {0} =
      0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have e3 : (fun ω : ℝ => |(0 : ℝ) + r * (1 - δ) * shockSd B * id ω|) ⁻¹' {0} = {0} := by
      ext x
      have : r * (1 - δ) * shockSd B ≠ 0 := (mul_pos (mul_pos hr h1') hsd).ne'
      simp [hr.ne', h1'.ne', hsd.ne']
    rw [e3]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  have := congrArg (fun m : Measure ℝ => m {0}) huniq
  simp only at this
  rw [m1, m2] at this
  exact one_ne_zero this

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Patient relationships: Proposition 8.5

Laffont and Martimort, (8.74) and Proposition 8.5 (pp. 316-317): as `δ` goes to one, the principal's
per-period profit converges to the first-best profit `W* = π₁S̄ + (1 - π₁)S̲ - h(ψ)`.

The proposition is proved for **every** convex cost of utility, not only the quadratic one: it is
enough that the utility levels of the static contract of Chapter 4 are interior. The proof uses the
contract `fading`, in which the reward for an output is paid over many periods at a rate that fades
slowly: the levels stay near the static ones and their variance is small. With the fading rate
`ρ = 1` it is the optimal contract of the quadratic model.

* `claim_8_first_best`: the first-best cost, the lower bound for all contracts.
* `fading_spec`: incentive compatibility and cost of the fading contract.
* `proposition_8_5`: the general result, uniform over bounded promises.
* `proposition_8_5_utility`, `proposition_8_5_quadratic`: the agent of Chapter 4 (which includes the
  quadratic utility on its true range `u ≥ -1/r`), and the quadratic model of the book.
* `equation_8_74`, `claim_8_uniform_printed_false`: the per-period value function, and the failure
  of uniform convergence over all promises.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-- The infinitely repeated relationship with cost of utility `h` on the levels `L`. -/
def longRun (B : Binary) (h : ℝ → ℝ) (L : Set ℝ) (hc : ConvexOn ℝ L h) (δ : ℝ) (h0 : 0 < δ)
    (h1 : δ < 1) : LongRun := ⟨B, δ, h0, h1, h, L, hc⟩

variable {B : Binary} {h : ℝ → ℝ} {L : Set ℝ} {hc : ConvexOn ℝ L h} {δ : ℝ} {h0 : 0 < δ}
  {h1 : δ < 1} {S : Pair} {U m : ℝ} {v : Contract}

/-! ### The first best -/

/-- A supporting line of the cost of utility bounds the cost of every contract that gives the agent
at least `U` under high effort, incentive compatible or not. -/
theorem cost_ge_line (hm0 : 0 ≤ m) {c : ℝ} (hline : ∀ w ∈ L, h c + m * (w - c) ≤ h w)
    (hL : ∀ k, (v k).InSet L)
    (hF : Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).flow v always))
    (hP : Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).pay v always))
    (hU : U ≤ (longRun B h L hc δ h0 h1).value v always) :
    (h c + m * (B.psi + (1 - δ) * U - c)) / (1 - δ) ≤ (longRun B h L hc δ h0 h1).cost v always := by
  set M := longRun B h L hc δ h0 h1 with hM
  have hp := LongRun.pr_isProb (M := M) always
  have h1' := sub_pos.2 h1
  have a1 := abs_const h0.le h1 (M.pr always) (h c + m * (B.psi - c))
  have a2 := hF.const_mul m
  have hmono := disc_mono h0.le hp (a1.add h0.le hp a2) hP fun k => by
    have e1 : M.flow v always k = (v k).mean B.p1 - B.psi := LongRun.flow_always v k
    have e2 : M.pay v always k = ((v k).map h).mean B.p1 := LongRun.pay_always v k
    have k1 := mul_le_mul_of_nonneg_left (hline _ (hL k).1) B.p1_pos.le
    have k2 := mul_le_mul_of_nonneg_left (hline _ (hL k).2) (sub_pos.2 B.p1_lt_one).le
    rw [e1, e2]
    simp only [Pair.mean, Pair.map]
    linarith
  rw [disc_add h0.le hp a1 a2, disc_const h0.le h1, disc_const_mul] at hmono
  have e : disc δ (M.pr always) (M.flow v always) = M.value v always := rfl
  have e' : disc δ (M.pr always) (M.pay v always) = M.cost v always := rfl
  rw [e, e'] at hmono
  refine le_trans ?_ hmono
  have := mul_le_mul_of_nonneg_left hU hm0
  have e2 : (h c + m * (B.psi + (1 - δ) * U - c)) / (1 - δ) =
      (h c + m * (B.psi - c)) / (1 - δ) + m * U := by field_simp; ring
  rw [e2]; linarith

/-- **The first-best profit** (Laffont-Martimort, p. 316, "the complete information expected
surplus"). If effort is observed, no contract that gives the agent at least `U` with high effort in
every period costs less than the constant level `c = ψ + (1 - δ) U`, whose cost per period is
`h(c)`; the constant contract is available and gives exactly `U`. For `U = 0` the first-best profit
per period is `W* = π₁S̄ + (1 - π₁)S̲ - h(ψ)`. -/
theorem claim_8_first_best (hm0 : 0 ≤ m) (hcL : B.psi + (1 - δ) * U ∈ L)
    (hline : ∀ w ∈ L, h (B.psi + (1 - δ) * U) + m * (w - (B.psi + (1 - δ) * U)) ≤ h w) :
    (∀ v : Contract, (∀ k, (v k).InSet L) →
      Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).flow v always) →
      Abs δ ((longRun B h L hc δ h0 h1).pr always) ((longRun B h L hc δ h0 h1).pay v always) →
      U ≤ (longRun B h L hc δ h0 h1).value v always →
      h (B.psi + (1 - δ) * U) / (1 - δ) ≤ (longRun B h L hc δ h0 h1).cost v always) ∧
    (List Bool → (Pair.const (B.psi + (1 - δ) * U)).InSet L) ∧
    (longRun B h L hc δ h0 h1).value (fun _ => Pair.const (B.psi + (1 - δ) * U)) always = U ∧
    (longRun B h L hc δ h0 h1).cost (fun _ => Pair.const (B.psi + (1 - δ) * U)) always =
      h (B.psi + (1 - δ) * U) / (1 - δ) := by
  have h1' := (sub_pos.2 h1).ne'
  refine ⟨fun v hL hF hP hU => ?_, fun _ => ⟨hcL, hcL⟩, ?_, ?_⟩
  · have := cost_ge_line hm0 hline hL hF hP hU
    rwa [sub_self, mul_zero, add_zero] at this
  · have e : (longRun B h L hc δ h0 h1).flow (fun _ => Pair.const (B.psi + (1 - δ) * U)) always =
        fun _ => (1 - δ) * U := by
      funext k; rw [LongRun.flow_always, Pair.mean_const]
      change B.psi + (1 - δ) * U - B.psi = _
      ring
    unfold LongRun.value
    rw [e]
    exact (disc_const h0.le h1 _ _).trans (by field_simp)
  · have e : (longRun B h L hc δ h0 h1).pay (fun _ => Pair.const (B.psi + (1 - δ) * U)) always =
        fun _ => h (B.psi + (1 - δ) * U) := by
      funext k; rw [LongRun.pay_always]
      change (Pair.const (h (B.psi + (1 - δ) * U))).mean _ = _
      rw [Pair.mean_const]
    unfold LongRun.cost
    rw [e]
    exact disc_const h0.le h1 _ _

/-! ### The fading contract -/

/-- The credit after a history: each reward or punishment is added, and a share `1 - ρ` of the
credit is lost from one period to the next. -/
noncomputable def fade (B : Binary) (ρ : ℝ) (x : ℝ) : List Bool → ℝ
  | [] => x
  | b :: k => fade B ρ (ρ * (x + shock B b)) k

/-- The contract that pays the share `1 - δρ` of the credit in each period, on top of the constant
level `ψ + (1 - δ) U`. -/
noncomputable def fading (B : Binary) (δ ρ U : ℝ) : Contract := fun k =>
  ⟨B.psi + (1 - δ) * U + (1 - δ * ρ) * (fade B ρ 0 k + shock B true),
    B.psi + (1 - δ) * U + (1 - δ * ρ) * (fade B ρ 0 k + shock B false)⟩

theorem fade_snoc (ρ x : ℝ) (k : List Bool) (b : Bool) :
    fade B ρ x (k ++ [b]) = ρ * (fade B ρ x k + shock B b) := by
  induction k generalizing x with
  | nil => rfl
  | cons a k ih => exact ih _

/-- The credit after the current output stays between the static punishment and reward, scaled by
`1 / (1 - ρ)`. -/
theorem fade_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : List Bool) (b : Bool) :
    -(B.p1 * (B.psi / B.dp)) / (1 - ρ) ≤ fade B ρ 0 k + shock B b ∧
      fade B ρ 0 k + shock B b ≤ (1 - B.p1) * (B.psi / B.dp) / (1 - ρ) := by
  have hq := sub_pos.2 hρ1
  have a1 := mul_pos B.p1_pos B.spread_pos
  have a2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  have hs : ∀ b, -(B.p1 * (B.psi / B.dp)) ≤ shock B b ∧
      shock B b ≤ (1 - B.p1) * (B.psi / B.dp) := by
    intro b
    cases b <;> simp only [shock, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  have e : ∀ a : ℝ, a / (1 - ρ) = a + ρ * (a / (1 - ρ)) := fun a => by field_simp; ring
  have key : ρ * (-(B.p1 * (B.psi / B.dp)) / (1 - ρ)) ≤ fade B ρ 0 k ∧
      fade B ρ 0 k ≤ ρ * ((1 - B.p1) * (B.psi / B.dp) / (1 - ρ)) := by
    induction k using List.reverseRecOn with
    | nil =>
      have k1 := mul_nonneg hρ0 (div_pos a1 hq).le
      have k2 := mul_nonneg hρ0 (div_pos a2 hq).le
      change _ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ _
      rw [neg_div]
      constructor <;> linarith
    | append_singleton k c ih =>
      rw [fade_snoc]
      constructor
      · refine mul_le_mul_of_nonneg_left ?_ hρ0
        rw [e]; exact (add_le_add (hs c).1 ih.1).trans_eq (add_comm _ _)
      · refine mul_le_mul_of_nonneg_left ?_ hρ0
        rw [e]; exact (add_comm _ _).trans_le (add_le_add (hs c).2 ih.2)
  constructor
  · rw [e]; linarith [(hs b).1, key.1]
  · rw [e]; linarith [(hs b).2, key.2]

/-- **The fading contract** is incentive compatible against all strategies and worth exactly `U`. If
its levels stay in an interval `J` of available levels on which `h` is bounded by
`h(ψ) + m (w - ψ) + ε + K (w - ψ)²`, its cost per period exceeds `h(ψ)` by little. -/
theorem fading_spec {ρ ε K lo hi : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hK : 0 ≤ K)
    (hJ : Set.Icc lo hi ⊆ L)
    (hlo : lo ≤ B.psi + (1 - δ) * U + (1 - δ * ρ) * (-(B.p1 * (B.psi / B.dp)) / (1 - ρ)))
    (hhi : B.psi + (1 - δ) * U + (1 - δ * ρ) * ((1 - B.p1) * (B.psi / B.dp) / (1 - ρ)) ≤ hi)
    (hbd : ∀ w ∈ Set.Icc lo hi, h w ≤ h B.psi + m * (w - B.psi) + ε + K * (w - B.psi) ^ 2)
    (hcont : ∃ C, ∀ w ∈ Set.Icc lo hi, |h w| ≤ C) :
    (longRun B h L hc δ h0 h1).Feasible U (fading B δ ρ U) always ∧
      (1 - δ) * (longRun B h L hc δ h0 h1).cost (fading B δ ρ U) always ≤
        h B.psi + ε + m * ((1 - δ) * U) + 2 * K * ((1 - δ) * U) ^ 2 +
          2 * K * (1 - δ * ρ) ^ 2 / (1 - δ * ρ ^ 2) *
            (B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2) := by
  set M := longRun B h L hc δ h0 h1 with hM
  have hp := LongRun.pr_isProb (M := M) always
  have h1' := sub_pos.2 h1
  have hκ : 0 < 1 - δ * ρ := by
    have := mul_le_mul_of_nonneg_left hρ1.le h0.le; linarith
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have hd : 0 < 1 - δ * ρ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hρ2 h0.le; linarith
  set x := fade B ρ 0 with hx
  -- the levels stay in the interval
  have hlev : ∀ k b, (fading B δ ρ U k).toFun b ∈ Set.Icc lo hi := by
    intro k b
    obtain ⟨b1, b2⟩ := fade_bounds (B := B) hρ0 hρ1 k b
    have k1 := mul_le_mul_of_nonneg_left b1 hκ.le
    have k2 := mul_le_mul_of_nonneg_left b2 hκ.le
    have e : (fading B δ ρ U k).toFun b =
        B.psi + (1 - δ) * U + (1 - δ * ρ) * (fade B ρ 0 k + shock B b) := by
      cases b <;> simp [fading, Pair.toFun]
    rw [e]
    exact ⟨by linarith, by linarith⟩
  have hhi' : ∀ k, (fading B δ ρ U k).hi ∈ Set.Icc lo hi := fun k => hlev k true
  have hlo' : ∀ k, (fading B δ ρ U k).lo ∈ Set.Icc lo hi := fun k => hlev k false
  have hpr := B.p1_pos
  have hqr := sub_pos.2 B.p1_lt_one
  have habs : ∀ {a b : ℝ} {D : ℝ}, |a| ≤ D → |b| ≤ D → |B.p1 * a + (1 - B.p1) * b| ≤ D := by
    intro a b D ha hb
    have a1 := abs_le.1 ha
    have a2 := abs_le.1 hb
    rw [abs_le]
    have := mul_le_mul_of_nonneg_left a1.1 hpr.le
    have := mul_le_mul_of_nonneg_left a1.2 hpr.le
    have := mul_le_mul_of_nonneg_left a2.1 hqr.le
    have := mul_le_mul_of_nonneg_left a2.2 hqr.le
    constructor <;> linarith
  have hflow : Abs δ (M.pr always) (M.flow (fading B δ ρ U) always) := by
    refine abs_of_linear h0.le h1 hp (a := max |lo| |hi| + B.psi) (b := 0) fun k => ?_
    have e : M.flow (fading B δ ρ U) always k = (fading B δ ρ U k).mean B.p1 - B.psi :=
      LongRun.flow_always _ k
    have k1 := habs (abs_le_max_abs_abs (hhi' k).1 (hhi' k).2)
      (abs_le_max_abs_abs (hlo' k).1 (hlo' k).2)
    rw [e, zero_mul, add_zero]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos B.psi_pos]
    exact add_le_add_left k1 _
  have hpay : Abs δ (M.pr always) (M.pay (fading B δ ρ U) always) := by
    obtain ⟨C, hC⟩ := hcont
    refine abs_of_linear h0.le h1 hp (a := C) (b := 0) fun k => ?_
    have e : M.pay (fading B δ ρ U) always k = ((fading B δ ρ U k).map h).mean B.p1 :=
      LongRun.pay_always _ k
    rw [e, zero_mul, add_zero]
    exact habs (hC _ (hhi' k)) (hC _ (hlo' k))
  -- bounded credits
  have hxb : ∃ D, ∀ k, |x k| ≤ D + 0 * (k.length : ℝ) := by
    refine ⟨max |-(B.p1 * (B.psi / B.dp)) / (1 - ρ)| |(1 - B.p1) * (B.psi / B.dp) / (1 - ρ)| +
      |shock B true|, fun k => ?_⟩
    obtain ⟨b1, b2⟩ := fade_bounds (B := B) hρ0 hρ1 k true
    have k1 := abs_le_max_abs_abs b1 b2
    have k2 := abs_sub (x k + shock B true) (shock B true)
    rw [add_sub_cancel_right] at k2
    rw [zero_mul, add_zero]; exact k2.trans (add_le_add_left k1 _)
  obtain ⟨D, hD⟩ := hxb
  have hrec : ∀ k, (U + x k) = B.p1 * ((fading B δ ρ U k).hi + δ * (U + x (k ++ [true]))) +
      (1 - B.p1) * ((fading B δ ρ U k).lo + δ * (U + x (k ++ [false]))) - B.psi := by
    intro k
    simp only [hx, fade_snoc, fading, shock, Bool.false_eq_true, ↓reduceIte]; ring
  obtain ⟨hI, hval⟩ := LongRun.implements_of_oneShot (M := M) (v := fading B δ ρ U)
    (W := fun k => U + x k) hflow hrec
    (fun k => by
      refine le_of_eq ?_
      simp only [hx, fade_snoc, fading, shock, Bool.false_eq_true, ↓reduceIte]
      change B.psi / B.dp = _ + δ * _ - (_ + δ * _)
      ring)
    (LongRun.tendsto_of_linear (a := |U| + D) (b := 0) fun k => by
      have := abs_add_le U (x k); have := hD k; linarith)
  have hval' : M.value (fading B δ ρ U) always = U := by
    rw [hval]; simp [hx, fade]
  refine ⟨⟨fun k => ⟨hJ (hhi' k), hJ (hlo' k)⟩, hI, hpay, hval'.ge⟩, ?_⟩
  -- a quadratic function of the credit bounds the cost
  set κ := 1 - δ * ρ with hκdef
  set σ := B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2 with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg (mul_pos hpr hqr).le (sq_nonneg _)
  set b := 2 * K * κ ^ 2 / (1 - δ * ρ ^ 2) with hb
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hd.le
  have hbeq : b * (1 - δ * ρ ^ 2) = 2 * K * κ ^ 2 := by rw [hb]; field_simp
  set g := h B.psi + ε + m * ((1 - δ) * U) + 2 * K * ((1 - δ) * U) ^ 2 + b * σ with hg
  have hlim := quad_tendsto h0.le h1 hp (W := x)
    (LongRun.tendsto_of_linear (M := M) hD always)
    ((abs_of_linear (a := D ^ 2) (b := 0) h0.le h1 hp fun k => by
      have := hD k
      rw [zero_mul, add_zero] at this ⊢
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2).tendsto_zero h0.le hp)
    (g / (1 - δ)) m b
  have hle := disc_le_of_bellman (X := fun k => g / (1 - δ) + m * x k + b * x k ^ 2) h0.le hp hpay
    (fun k => by
      have e1 : M.pay (fading B δ ρ U) always k = ((fading B δ ρ U k).map h).mean B.p1 :=
        LongRun.pay_always _ k
      have e2 : M.pr always k = B.p1 := congrFun LongRun.pr_always k
      have k1 := mul_le_mul_of_nonneg_left (hbd _ (hhi' k)) hpr.le
      have k2 := mul_le_mul_of_nonneg_left (hbd _ (hlo' k)) hqr.le
      have e3 : B.p1 * ((fading B δ ρ U k).hi - B.psi) +
          (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi) = (1 - δ) * U + κ * x k := by
        simp only [fading, shock, Bool.false_eq_true, ↓reduceIte]; ring
      have e4 : B.p1 * ((fading B δ ρ U k).hi - B.psi) ^ 2 +
          (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi) ^ 2 =
            ((1 - δ) * U + κ * x k) ^ 2 + κ ^ 2 * σ := by
        simp only [fading, shock, Bool.false_eq_true, ↓reduceIte, hσ]; ring
      have e5 : ((1 - δ) * U + κ * x k) ^ 2 ≤ 2 * ((1 - δ) * U) ^ 2 + 2 * (κ ^ 2 * x k ^ 2) := by
        nlinarith [sq_nonneg ((1 - δ) * U - κ * x k)]
      have e6 := mul_le_mul_of_nonneg_left e5 hK
      have e7 : 0 ≤ K * (κ ^ 2 * σ) := mul_nonneg hK (mul_nonneg (sq_nonneg _) hσ0)
      have hpaybd : M.pay (fading B δ ρ U) always k ≤ h B.psi + ε + m * ((1 - δ) * U + κ * x k) +
          2 * K * ((1 - δ) * U) ^ 2 + 2 * K * κ ^ 2 * (x k ^ 2 + σ) := by
        rw [e1]
        simp only [Pair.mean, Pair.map]
        have k3 : m * (B.p1 * ((fading B δ ρ U k).hi - B.psi) +
            (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi)) = m * ((1 - δ) * U + κ * x k) := by
          rw [e3]
        have k4 : K * (B.p1 * ((fading B δ ρ U k).hi - B.psi) ^ 2 +
            (1 - B.p1) * ((fading B δ ρ U k).lo - B.psi) ^ 2) =
            K * (((1 - δ) * U + κ * x k) ^ 2 + κ ^ 2 * σ) := by rw [e4]
        linarith
      have e8 : B.p1 * (g / (1 - δ) + m * x (k ++ [true]) + b * x (k ++ [true]) ^ 2) +
          (1 - B.p1) * (g / (1 - δ) + m * x (k ++ [false]) + b * x (k ++ [false]) ^ 2) =
          g / (1 - δ) + m * ρ * x k + b * ρ ^ 2 * (x k ^ 2 + σ) := by
        simp only [hx, fade_snoc, shock, Bool.false_eq_true, ↓reduceIte, hσ]; ring
      have e9 : g / (1 - δ) = g + δ * (g / (1 - δ)) := by field_simp; ring
      rw [e2, e8]
      rw [← hbeq] at hpaybd
      have e10 : m * (κ * x k) = m * x k - δ * (m * ρ * x k) := by rw [hκdef]; ring
      linarith) hlim
  have e : disc δ (M.pr always) (M.pay (fading B δ ρ U) always) =
      M.cost (fading B δ ρ U) always := rfl
  have e0 : x [] = 0 := rfl
  rw [e, e0] at hle
  have h3 : M.cost (fading B δ ρ U) always ≤ g / (1 - δ) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 h1'.le
  rw [mul_div_cancel₀ _ h1'.ne'] at h4
  exact h4

/-! ### The limit -/

/-- A function continuous on a compact interval around `a` is below a line through its value at `a`,
up to `ε` and a multiple of the squared distance. -/
theorem quad_majorant {lo hi a ε : ℝ} (hcont : ContinuousOn h (Set.Icc lo hi)) (h1 : lo < a)
    (h2 : a < hi) (hε : 0 < ε) (m : ℝ) : ∃ K, 0 ≤ K ∧
      ∀ w ∈ Set.Icc lo hi, h w ≤ h a + m * (w - a) + ε + K * (w - a) ^ 2 := by
  have hc2 : ContinuousOn (fun w => h w - h a - m * (w - a)) (Set.Icc lo hi) := by fun_prop
  have ha : ContinuousAt (fun w => h w - h a - m * (w - a)) a :=
    hc2.continuousAt (Icc_mem_nhds h1 h2)
  obtain ⟨η, hη, hη2⟩ := Metric.continuousAt_iff.1 ha ε hε
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨h1.le, h2.le⟩)
  refine ⟨C / η ^ 2, by positivity, fun w hw => ?_⟩
  have k0 : 0 ≤ C / η ^ 2 * (w - a) ^ 2 := by positivity
  rcases lt_or_ge |w - a| η with h | h
  · have := hη2 (by rwa [Real.dist_eq] : dist w a < η)
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).2
    simp only [sub_self, mul_zero] at this
    linarith
  · have k1 := (le_abs_self _).trans (hC w hw)
    have k2 : η ^ 2 ≤ (w - a) ^ 2 := by
      rw [← sq_abs (w - a)]; exact pow_le_pow_left₀ hη.le h 2
    have k3 : C ≤ C / η ^ 2 * (w - a) ^ 2 := by
      have := mul_le_mul_of_nonneg_left k2 (div_nonneg hC0 (sq_nonneg η))
      rwa [div_mul_cancel₀ _ (pow_pos hη 2).ne'] at this
    linarith

/-- A convex function lies above its tangent lines. -/
theorem line_le (hc : ConvexOn ℝ L h) {a : ℝ} (ha : a ∈ L) (hm : HasDerivAt h m a) :
    ∀ w ∈ L, h a + m * (w - a) ≤ h w := by
  intro w hw
  rcases lt_trichotomy w a with hl | hl | hl
  · have := hc.slope_le_of_hasDerivAt hw ha hl hm
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hl)] at this
    linarith
  · rw [hl]; simp
  · have := hc.le_slope_of_hasDerivAt ha hw hl hm
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hl)] at this
    linarith

/-- **Proposition 8.5** (Laffont-Martimort, p. 316), for every convex cost of utility `h`,
differentiable and nondecreasing at `ψ`, whose static second-best levels `B.binding 0` of Chapter 4
are interior. For every `ε > 0` and every bound `K` on the promise there is a discount factor beyond
which, for all promises with `|U| ≤ K`, no long-term contract that induces high effort gives a
per-period profit above the first best `W* = π₁S̄ + (1 - π₁)S̲ - h(ψ)` by more than `ε`, and some
such contract gives at least `W* - ε`. So the optimal per-period profit converges to `W*`, uniformly
over bounded promises. -/
theorem proposition_8_5 (B : Binary) (hc : ConvexOn ℝ L h) (hm : HasDerivAt h m B.psi)
    (hm0 : 0 ≤ m) (hi : (B.binding 0).InSet (interior L)) (S : Pair) {ε : ℝ} (hε : 0 < ε) {K : ℝ}
    (hK : 0 ≤ K) : ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ U, |U| ≤ K →
      (∀ v, (longRun B h L hc δ h0 h1).Feasible U v always →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always ≤ S.mean B.p1 - h B.psi + ε) ∧
      (∃ v, (longRun B h L hc δ h0 h1).Feasible U v always ∧
        S.mean B.p1 - h B.psi - ε ≤ (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always) ∧
      ∀ v, (longRun B h L hc δ h0 h1).IsOptimal S U v →
        |(1 - δ) * (longRun B h L hc δ h0 h1).profit S v always - (S.mean B.p1 - h B.psi)| ≤ ε := by
  have hs := B.spread_pos
  have hpr := B.p1_pos
  have hqr := sub_pos.2 B.p1_lt_one
  set s := B.psi / B.dp with hsdef
  have ps := mul_pos hpr hs
  have qs := mul_pos hqr hs
  -- an interval of interior levels around the static levels
  have eh : (B.binding 0).hi = B.psi + (1 - B.p1) * s := by simp only [Binary.binding]; ring
  have el : (B.binding 0).lo = B.psi - B.p1 * s := by simp only [Binary.binding]; ring
  obtain ⟨η1, hη1, hb1⟩ := Metric.isOpen_iff.1 isOpen_interior _ hi.1
  obtain ⟨η2, hη2, hb2⟩ := Metric.isOpen_iff.1 isOpen_interior _ hi.2
  set η := min η1 η2 / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min hη1 hη2)
  have hconv : Convex ℝ (interior L) := hc.1.interior
  have hhi : B.psi + (1 - B.p1) * s + η ∈ interior L := hb1 (by
    rw [Metric.mem_ball, Real.dist_eq, eh, add_sub_cancel_left, abs_of_pos hη0]
    linarith [min_le_left η1 η2])
  have hlo : B.psi - B.p1 * s - η ∈ interior L := hb2 (by
    rw [Metric.mem_ball, Real.dist_eq, el, sub_sub_cancel_left, abs_neg, abs_of_pos hη0]
    linarith [min_le_right η1 η2])
  have hJ : Set.Icc (B.psi - B.p1 * s - η) (B.psi + (1 - B.p1) * s + η) ⊆ interior L :=
    hconv.ordConnected.out hlo hhi
  have hψL : B.psi ∈ interior L := hJ ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn h (Set.Icc (B.psi - B.p1 * s - η) (B.psi + (1 - B.p1) * s + η)) :=
    ((hc.subset interior_subset hconv).continuousOn isOpen_interior).mono hJ
  obtain ⟨C, hC0, hC⟩ := quad_majorant hcont (a := B.psi) (by linarith) (by linarith)
    (by linarith : (0 : ℝ) < ε / 4) m
  -- the supporting line at `ψ`
  have hline := line_le hc (interior_subset hψL) hm
  set σ := B.p1 * (1 - B.p1) * s ^ 2 with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg (mul_pos hpr hqr).le (sq_nonneg _)
  -- a fading rate that makes the variance small
  set z := min (1 / 2) (ε / (4 * (8 * C * σ + 1))) with hz
  have hCσ : 0 ≤ 8 * C * σ := mul_nonneg (by linarith) hσ0
  have hz0 : 0 < z := lt_min (by norm_num) (div_pos hε (by linarith))
  have hz1 : z ≤ 1 / 2 := min_le_left _ _
  have hz2 : 8 * C * σ * z ≤ ε / 4 := by
    have h2 : z ≤ ε / (4 * (8 * C * σ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h2
    linarith
  set ρ := 1 - z with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  -- how patient the relationship must be
  set d := min z (min (η / (s / z + K + 1)) (ε / (4 * (m * K + 2 * C * K ^ 2 + 1)))) with hd
  have hsz : 0 < s / z := div_pos hs hz0
  have hmK := mul_nonneg hm0 hK
  have hCK : 0 ≤ 2 * C * K ^ 2 := by positivity
  have hd0 : 0 < d := lt_min hz0 (lt_min (div_pos hη0 (by linarith)) (div_pos hε (by linarith)))
  have key : ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ U, |U| ≤ K →
      (∀ v, (longRun B h L hc δ h0 h1).Feasible U v always →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always ≤ S.mean B.p1 - h B.psi + ε) ∧
      ∃ v, (longRun B h L hc δ h0 h1).Feasible U v always ∧
        S.mean B.p1 - h B.psi - ε ≤ (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always := by
    intro δ h0 h1 hδ U hU
    have h1' := sub_pos.2 h1
    have hU' := abs_le.1 hU
    have hy : 1 - δ < d := by linarith
    have d1 : 1 - δ ≤ z := hy.le.trans (min_le_left _ _)
    have d2 : (1 - δ) * (s / z + K + 1) ≤ η := by
      have := hy.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [le_div_iff₀ (by linarith)] at this
    have d3 : (1 - δ) * (4 * (m * K + 2 * C * K ^ 2 + 1)) ≤ ε := by
      have := hy.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by linarith)] at this
    have hprof : ∀ v, (longRun B h L hc δ h0 h1).Feasible U v always →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always =
          S.mean B.p1 - (1 - δ) * (longRun B h L hc δ h0 h1).cost v always := by
      intro v hv
      have := LongRun.profit_always (M := longRun B h L hc δ h0 h1) (S := S) hv.2.2.1
      rw [this]
      change (1 - δ) * (S.mean B.p1 / (1 - δ) - _) = _
      rw [mul_sub, mul_div_cancel₀ _ h1'.ne']
    have hmU : -(m * K) ≤ m * U ∧ m * U ≤ m * K :=
      ⟨by have := mul_le_mul_of_nonneg_left hU'.1 hm0; linarith,
        mul_le_mul_of_nonneg_left hU'.2 hm0⟩
    have hmU1 := mul_le_mul_of_nonneg_left hmU.1 h1'.le
    have hmU2 := mul_le_mul_of_nonneg_left hmU.2 h1'.le
    have hCK' := mul_nonneg h1'.le hCK
    refine ⟨fun v hv => ?_, ?_⟩
    · rw [hprof v hv]
      have := cost_ge_line (h0 := h0) (h1 := h1) (hc := hc) hm0 hline hv.1 hv.2.1.1 hv.2.2.1
        hv.2.2.2
      rw [div_le_iff₀ h1'] at this
      linarith
    · -- the levels of the fading contract stay in the interval
      have hκz : 1 - δ * ρ = z + (1 - δ) * ρ := by rw [hρ]; ring
      have hz' : 1 - ρ = z := by rw [hρ]; ring
      have hκ1 : (1 - δ * ρ) * (1 / z) ≤ 1 + (1 - δ) * (1 / z) := by
        rw [hκz]
        have e : (z + (1 - δ) * ρ) * (1 / z) = 1 + (1 - δ) * (1 / z) * ρ := by field_simp
        rw [e]
        have := mul_le_mul_of_nonneg_left hρ1.le (mul_pos h1' (one_div_pos.2 hz0)).le
        linarith
      have hdev : (1 - δ) * |U| + (1 - δ) * (1 / z) * s ≤ η := by
        have k1 := mul_le_mul_of_nonneg_left hU h1'.le
        have e : (1 - δ) * (s / z + K + 1) = (1 - δ) * (1 / z) * s + (1 - δ) * K + (1 - δ) := by
          ring
        rw [e] at d2; linarith
      have hUabs := abs_le.1 (le_refl (|U|))
      have u1 := mul_le_mul_of_nonneg_left hUabs.1 h1'.le
      have u2 := mul_le_mul_of_nonneg_left hUabs.2 h1'.le
      have w0 : 0 ≤ (1 - δ) * (1 / z) * s := (mul_pos (mul_pos h1' (one_div_pos.2 hz0)) hs).le
      have hp1 := B.p1_lt_one.le
      have g1 : B.p1 * ((1 - δ) * (1 / z) * s) ≤ (1 - δ) * (1 / z) * s := by
        have := mul_le_mul_of_nonneg_right hp1 w0; linarith
      have g2 : (1 - B.p1) * ((1 - δ) * (1 / z) * s) ≤ (1 - δ) * (1 / z) * s := by
        have := mul_nonneg hpr.le w0; linarith
      have g3 := mul_le_mul_of_nonneg_left hκ1 ps.le
      have g4 := mul_le_mul_of_nonneg_left hκ1 qs.le
      have hspec := fading_spec (hc := hc) (h0 := h0) (h1 := h1) (U := U) hρ0 hρ1 hC0
        (hJ.trans interior_subset)
        (by
          rw [hz']
          have e : (1 - δ * ρ) * (-(B.p1 * (B.psi / B.dp)) / z) =
              -(B.p1 * s * ((1 - δ * ρ) * (1 / z))) := by rw [← hsdef]; ring
          rw [e]; linarith)
        (by
          rw [hz']
          have e : (1 - δ * ρ) * ((1 - B.p1) * (B.psi / B.dp) / z) =
              (1 - B.p1) * s * ((1 - δ * ρ) * (1 / z)) := by rw [← hsdef]; ring
          rw [e]; linarith)
        hC (isCompact_Icc.exists_bound_of_continuousOn hcont)
      refine ⟨_, hspec.1, ?_⟩
      rw [hprof _ hspec.1]
      have hcost := hspec.2
      -- the variance term
      have hκ2 : 1 - δ * ρ ≤ 2 * z := by
        rw [hκz]
        have := mul_le_mul_of_nonneg_left hρ1.le h1'.le; linarith
      have hκ0 : 0 ≤ 1 - δ * ρ := by
        rw [hκz]; exact add_nonneg hz0.le (mul_nonneg h1'.le hρ0)
      have hden : z ≤ 1 - δ * ρ ^ 2 := by
        have k1 : δ * ρ ^ 2 ≤ 1 * (ρ * 1) := by
          have : ρ ^ 2 ≤ ρ * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left hρ1.le hρ0
          exact mul_le_mul h1.le this (sq_nonneg _) (by norm_num)
        linarith
      have hvar : 2 * C * (1 - δ * ρ) ^ 2 / (1 - δ * ρ ^ 2) * σ ≤ ε / 4 := by
        have k1 : 2 * C * (1 - δ * ρ) ^ 2 / (1 - δ * ρ ^ 2) ≤ 8 * C * z := by
          rw [div_le_iff₀ (hz0.trans_le hden)]
          have k2 : (1 - δ * ρ) ^ 2 ≤ (2 * z) ^ 2 := pow_le_pow_left₀ hκ0 hκ2 2
          have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 2 * C)
          have k4 := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 8 * C * z)
          linarith
        have := mul_le_mul_of_nonneg_right k1 hσ0
        linarith
      have hsq : 2 * C * ((1 - δ) * U) ^ 2 ≤ (1 - δ) * (2 * C * K ^ 2) := by
        have k1 : U ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hU 2
        have k2 : (1 - δ) ^ 2 ≤ 1 - δ := by
          rw [sq]; have := mul_nonneg h1'.le h0.le; linarith
        have k3 : (1 - δ) ^ 2 * U ^ 2 ≤ (1 - δ) * K ^ 2 :=
          mul_le_mul k2 k1 (sq_nonneg _) h1'.le
        have := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ 2 * C)
        rw [mul_pow]; linarith
      linarith
  refine ⟨d, hd0, fun δ h0 h1 hδ U hU => ?_⟩
  obtain ⟨k1, v0, k2, k3⟩ := key δ h0 h1 hδ U hU
  refine ⟨k1, ⟨v0, k2, k3⟩, fun v hv => ?_⟩
  have k4 := k1 v hv.1
  have k5 := mul_le_mul_of_nonneg_left (hv.2 v0 k2) (sub_pos.2 h1).le
  have k5' : (1 - δ) * (longRun B h L hc δ h0 h1).profit S v0 always ≤
    (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always := k5
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition 8.5 for the agent of Chapter 4**: `h = u⁻¹` on the levels that `u` can take. It
includes the quadratic utility on its true range `u ≥ -1/r`, where the contract (8.69)-(8.72) is not
available. -/
theorem proposition_8_5_utility (B : Binary) (U : Utility) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hi : (B.binding 0).InSet (interior U.levels)) (S : Pair) {ε : ℝ} (hε : 0 < ε) {K : ℝ}
    (hK : 0 ≤ K) : ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ x, |x| ≤ K →
      (∀ v, (LongRun.ofUtility B U δ h0 h1).Feasible x v always →
        (1 - δ) * (LongRun.ofUtility B U δ h0 h1).profit S v always ≤
          S.mean B.p1 - U.h B.psi + ε) ∧
      (∃ v, (LongRun.ofUtility B U δ h0 h1).Feasible x v always ∧
        S.mean B.p1 - U.h B.psi - ε ≤
          (1 - δ) * (LongRun.ofUtility B U δ h0 h1).profit S v always) ∧
      ∀ v, (LongRun.ofUtility B U δ h0 h1).IsOptimal S x v →
        |(1 - δ) * (LongRun.ofUtility B U δ h0 h1).profit S v always -
          (S.mean B.p1 - U.h B.psi)| ≤ ε := by
  have hψ : B.psi ∈ interior U.levels := by
    have a1 := mul_pos B.p1_pos B.spread_pos
    have a2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
    refine U.levels_convex.interior.ordConnected.out hi.2 hi.1 ⟨?_, ?_⟩ <;>
      simp only [Binary.binding] <;> linarith
  exact proposition_8_5 B U.h_convex (U.hasDerivAt_h hdu hψ) (Utility.inv_marginal_pos hdu hψ).le hi
    S hε hK

/-! ### The quadratic model -/

/-- **(8.74), corrected** (Laffont-Martimort, p. 316): the per-period value function of the
quadratic model is `W* - (1 - δ) r π₁(1 - π₁)ψ² / (2Δπ²) - (1 - δ)(1 + rψ) U - r (1 - δ)² U² / 2`.
-/
theorem equation_8_74 {r : ℝ} {hr : 0 < r} (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U)) (S : Pair)
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) :
    (1 - δ) * (quadRun B r δ hr h0 h1).profit S v always =
      (S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2) -
        (1 - δ) * (r * (B.p1 * (1 - B.p1)) * B.psi ^ 2 / (2 * B.dp ^ 2)) -
        (1 - δ) * (1 + r * B.psi) * U - r * (1 - δ) ^ 2 / 2 * U ^ 2 := by
  obtain ⟨-, h2, h3⟩ := equation_8_73 (hr := hr) (h0 := h0) (h1 := h1) hU S
  rw [(h2 v).1 hv, h3]
  have := (sub_pos.2 h1).ne'
  field_simp

/-- **Proposition 8.5 for the quadratic model of the book**, uniformly over bounded promises. -/
theorem proposition_8_5_quadratic (B : Binary) {r : ℝ} (hr : 0 < r) (S : Pair) {ε : ℝ} (hε : 0 < ε)
    {K : ℝ} (hK : 0 ≤ K) : ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ →
      ∀ U, |U| ≤ K → ∀ v, (quadRun B r δ hr h0 h1).IsOptimal S U v →
        |(1 - δ) * (quadRun B r δ hr h0 h1).profit S v always -
          (S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2)| ≤ ε := by
  have hm : HasDerivAt (fun u : ℝ => u + r * u ^ 2 / 2) (1 + r * B.psi) B.psi := by
    have := (hasDerivAt_id' B.psi).add (((hasDerivAt_pow 2 B.psi).const_mul r).div_const 2)
    refine this.congr_deriv ?_
    norm_num; ring
  obtain ⟨d, h1, h2⟩ := proposition_8_5 B (quad_convex hr) hm
    (add_pos one_pos (mul_pos hr B.psi_pos)).le (by simp [Pair.InSet]) S hε hK
  refine ⟨d, h1, fun δ h0 h1 hδ U hU v hv => ?_⟩
  have := (h2 δ h0 h1 hδ U hU).2.2 v hv
  have e : S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2 =
      S.mean B.p1 - (B.psi + r * B.psi ^ 2 / 2) := by ring
  rw [e]; exact this

/-- **"Converges uniformly" is false over all promises** (Laffont-Martimort, p. 316). For every
discount factor the per-period value function is arbitrarily far from the first best at some
positive promises: the convergence is uniform only over bounded sets. -/
theorem claim_8_uniform_printed_false {r : ℝ} {hr : 0 < r} (h0 : 0 < δ) (h1 : δ < 1) (S : Pair)
    (A : ℝ) : ∃ U, 0 < U ∧ ∀ v, (quadRun B r δ hr h0 h1).IsOptimal S U v →
      A < |(1 - δ) * (quadRun B r δ hr h0 h1).profit S v always -
        (S.mean B.p1 - B.psi - r * B.psi ^ 2 / 2)| := by
  have h1' := sub_pos.2 h1
  refine ⟨(|A| + 1) / (1 - δ), div_pos (by positivity) h1', fun v hv => ?_⟩
  set U := (|A| + 1) / (1 - δ) with hUdef
  have e : (1 - δ) * U = |A| + 1 := by rw [hUdef]; field_simp
  have hA := le_abs_self A
  have hA0 := abs_nonneg A
  have hrψ := mul_pos hr B.psi_pos
  have hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U) := by
    rw [e]
    have := mul_pos hr (by linarith [B.psi_pos] : 0 < B.psi + (|A| + 1))
    linarith
  rw [equation_8_74 (hr := hr) (h0 := h0) (h1 := h1) hU S hv]
  have k1 : 0 ≤ (1 - δ) * (r * (B.p1 * (1 - B.p1)) * B.psi ^ 2 / (2 * B.dp ^ 2)) :=
    mul_nonneg h1'.le (div_nonneg (mul_nonneg (mul_nonneg hr.le
      (mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)).le) (sq_nonneg _)) (by positivity))
  have k2 : 0 ≤ r * (1 - δ) ^ 2 / 2 * U ^ 2 := by positivity
  have k3 : (1 - δ) * (1 + r * B.psi) * U = (|A| + 1) * (1 + r * B.psi) := by
    rw [mul_right_comm, e]
  have k4 := mul_pos (by linarith : 0 < |A| + 1) hrψ
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith

/-- **p. 317** (Laffont-Martimort): "the risk borne by the agent in each period is made arbitrarily
close to zero", `ū(U) - u̲(U) = (1 - δ) ψ / Δπ → 0`. -/
theorem claim_8_vanishing_risk (U : ℝ) :
    (∀ δ, (optimalLevels B δ U).hi - (optimalLevels B δ U).lo = (1 - δ) * (B.psi / B.dp)) ∧
      Filter.Tendsto (fun δ => (optimalLevels B δ U).hi - (optimalLevels B δ U).lo)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have e : ∀ δ, (optimalLevels B δ U).hi - (optimalLevels B δ U).lo = (1 - δ) * (B.psi / B.dp) :=
    fun δ => by simp only [optimalLevels]; ring
  refine ⟨e, ?_⟩
  simp only [e]
  have : Continuous fun δ : ℝ => (1 - δ) * (B.psi / B.dp) := by fun_prop
  have h2 := this.tendsto 1
  rw [sub_self, zero_mul] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- **The printed contract leaves the range of the utility function** (Laffont-Martimort, pp.
315-318). The book uses `h(u) = u + r u² / 2` "for all `u` where `h` is increasing", that is `u ≥
-1/r`, and lets the promise be any real number. After enough low outputs the levels (8.71)-(8.72)
fall below `-1/r`, whatever the initial promise. -/
theorem claim_8_range_printed_false {r : ℝ} (h1 : δ < 1) (U : ℝ) :
    ∃ k, (optimalContract B δ U k).lo < -(1 / r) := by
  have h1' := sub_pos.2 h1
  have ps := mul_pos (mul_pos h1' B.p1_pos) B.spread_pos
  have hw : ∀ n : ℕ, ∀ U, walk B U (List.replicate n false) = U - n * (B.p1 * (B.psi / B.dp)) := by
    intro n
    induction n with
    | zero => intro U; simp [walk]
    | succ n ih =>
      intro U
      change walk B (U + shock B false) (List.replicate n false) = _
      rw [ih]; simp only [shock, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.psi + U * (1 - δ) + 1 / r) /
    ((1 - δ) * B.p1 * (B.psi / B.dp)))
  rw [div_lt_iff₀ ps] at hn
  refine ⟨List.replicate n false, ?_⟩
  simp only [optimalContract, optimalLevels, hw]
  linarith

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Is high effort in every period optimal? Appendix 8.1

Laffont and Martimort, Appendix 8.1 (p. 320) and footnote 11. The appendix compares high effort with
one period without effort, and concludes that effort is optimal at every date and promise as soon as
it is optimal in the static relationship. This is false; the module contains the correct statements.

* `equation_8_77`: the condition (8.77), simplified correctly; it depends on the promise.
  `equation_8_77_printed_false`: the printed simplification.
* `claim_8_no_effort_best`, `appendix_8_1`: the best period without effort, which keeps the promise
  `U - ψ` and not `U`, and the exact condition for effort to be better.
* `appendix_8_1_printed_false`: effort is optimal in the static relationship, but a contract that
  asks for no effort in the first period beats the optimal contract with effort in every period.
* `claim_8_effort_not_always`: whatever the returns, high effort after **every** history is never
  optimal when the principal can choose the effort strategy.
* `claim_8_free_effort_bound`, `proposition_8_5_free_effort`: with a free choice of effort,
  Proposition 8.5 holds when `Δπ (S̄ - S̲) ≥ ψ h'(ψ)`.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

variable (B : Binary) (r δ : ℝ)

/-- The value function (8.73), corrected. -/
noncomputable def quadValue (S : Pair) (U : ℝ) : ℝ := S.mean B.p1 / (1 - δ) - quadCost B r δ U

/-- The principal's value of one period without effort followed by the value `quadValue`, when the
current levels are `x` and the promises are `YH`, `YL`. -/
noncomputable def shirkValue (S x : Pair) (YH YL : ℝ) : ℝ :=
  S.mean B.p0 - (x.map fun u => u + r * u ^ 2 / 2).mean B.p0 +
    δ * (B.p0 * quadValue B r δ S YH + (1 - B.p0) * quadValue B r δ S YL)

variable {B r δ} {hr : 0 < r} {h0 : 0 < δ} {h1 : δ < 1} {S : Pair} {U : ℝ} {v : Contract}

/-- The value function is the largest profit of the sequence problem. -/
theorem quadValue_eq (hU : 0 ≤ 1 + r * (B.psi + (1 - δ) * U))
    (hv : (quadRun B r δ hr h0 h1).IsOptimal S U v) :
    (quadRun B r δ hr h0 h1).profit S v always = quadValue B r δ S U := by
  obtain ⟨-, h2, -⟩ := equation_8_73 (hr := hr) (h0 := h0) (h1 := h1) hU S
  obtain ⟨-, -, a3, -, a5⟩ := optimalContract_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1) U
  rw [(h2 v).1 hv]
  exact (LongRun.profit_always (M := quadRun B r δ hr h0 h1) (S := S) a3).trans
    (congrArg (fun x => S.mean B.p1 / (1 - δ) - x) a5)

theorem quadValue_scaled (h1 : δ < 1) (S : Pair) (U : ℝ) : (1 - δ) * quadValue B r δ S U =
    S.mean B.p1 - (B.psi + (1 - δ) * U + r * (B.psi + (1 - δ) * U) ^ 2 / 2) -
      (1 - δ) * (r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2) := by
  have := (sub_pos.2 h1).ne'
  unfold quadValue quadCost
  field_simp
  ring

/-- **(8.77), corrected** (Laffont-Martimort, p. 320). With the continuation of the book (levels
`(1 - δ) U` and the promise `U` again after a period without effort), high effort is strictly better
iff `Δπ ΔS > ψ + rψ²/2 + (1 - δ) r π₁(1 - π₁)ψ²/(2Δπ²) + (1 - δ) r ψ U`. The condition depends on
`U`. -/
theorem equation_8_77 (h1 : δ < 1) (S : Pair) (U : ℝ) :
    shirkValue B r δ S (Pair.const ((1 - δ) * U)) U U < quadValue B r δ S U ↔
      B.psi + r * B.psi ^ 2 / 2 +
          (1 - δ) * (r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2) +
          (1 - δ) * (r * B.psi * U) < B.dp * (S.hi - S.lo) := by
  have h := quadValue_scaled (B := B) (r := r) h1 S U
  have e : shirkValue B r δ S (Pair.const ((1 - δ) * U)) U U = S.mean B.p1 -
      B.dp * (S.hi - S.lo) - ((1 - δ) * U + r * ((1 - δ) * U) ^ 2 / 2) +
      δ * quadValue B r δ S U := by
    simp only [shirkValue, Pair.mean, Pair.map, Pair.const, Binary.dp]; ring
  rw [e]
  constructor <;> intro h2 <;> linarith

/-- **The printed simplification of (8.77) is false** (Laffont-Martimort, p. 320), which replaces
the factor `1 - δ` by `(1 + δ)(1 - δ)²` and "is independent of `U`". For every technology and
discount factor there are returns that satisfy the printed condition and violate (8.77) at `U = 0`;
and whatever the returns, (8.77) is violated at every large promise. -/
theorem equation_8_77_printed_false (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) :
    (∃ S : Pair, B.psi + r * B.psi ^ 2 / 2 + r * (B.p1 * (1 - B.p1)) *
          (B.psi ^ 2 / (2 * B.dp ^ 2)) * (1 + δ) * (1 - δ) ^ 2 < B.dp * (S.hi - S.lo) ∧
        ¬ shirkValue B r δ S (Pair.const ((1 - δ) * 0)) 0 0 < quadValue B r δ S 0) ∧
      ∀ S : Pair, ∃ U0, ∀ U, U0 ≤ U →
        ¬ shirkValue B r δ S (Pair.const ((1 - δ) * U)) U U < quadValue B r δ S U := by
  have hd := B.dp_pos
  have h1' := sub_pos.2 h1
  have hpq := mul_pos B.p1_pos (sub_pos.2 B.p1_lt_one)
  have hψ := B.psi_pos
  set A := r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2 with hA
  have hA0 : 0 < A := half_pos (mul_pos (mul_pos hr hpq) (pow_pos B.spread_pos 2))
  constructor
  · refine ⟨⟨(B.psi + r * B.psi ^ 2 / 2 + (1 - δ) * A) / B.dp, 0⟩, ?_, ?_⟩
    · have e : r * (B.p1 * (1 - B.p1)) * (B.psi ^ 2 / (2 * B.dp ^ 2)) = A := by
        rw [hA]; field_simp
      rw [e, sub_zero, mul_div_cancel₀ _ hd.ne']
      have k : (1 - δ) * A - A * (1 + δ) * (1 - δ) ^ 2 = A * (1 - δ) * δ ^ 2 := by ring
      have := mul_pos (mul_pos hA0 h1') (pow_pos h0 2)
      linarith
    · rw [equation_8_77 h1, sub_zero, mul_div_cancel₀ _ hd.ne']
      simp only [mul_zero, add_zero]
      exact lt_irrefl _
  · intro S
    have hc : 0 < (1 - δ) * (r * B.psi) := mul_pos h1' (mul_pos hr hψ)
    refine ⟨B.dp * (S.hi - S.lo) / ((1 - δ) * (r * B.psi)), fun U hU => ?_⟩
    rw [equation_8_77 h1, not_lt, ← hA]
    rw [div_le_iff₀ hc] at hU
    have := mul_pos h1' hA0
    have : 0 < r * B.psi ^ 2 / 2 := by positivity
    linarith

/-- **The best period without effort.** Among all current levels and continuation promises that give
the agent `U` without effort, the best for the principal are the constant level
`(1 - δ) U + δ ψ` and the constant promise `U - ψ`: they equalise the marginal costs of the two
periods. The book keeps the promise `U`, which does not. -/
theorem claim_8_no_effort_best (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) (S : Pair) {x : Pair}
    {YH YL : ℝ} (hU : B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL) = U) :
    shirkValue B r δ S x YH YL ≤
      shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) := by
  have hp := B.p0_nonneg
  have hq : 0 < 1 - B.p0 := by have := B.p0_lt_p1; have := B.p1_lt_one; linarith
  have h1' := sub_pos.2 h1
  subst hU
  have e : ∀ u, shirkValue B r δ S (Pair.const ((1 - δ) * u + δ * B.psi)) (u - B.psi)
        (u - B.psi) - shirkValue B r δ S x YH YL =
      (1 + r * ((1 - δ) * u + δ * B.psi)) *
        (B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL) - u) +
      r / 2 * (B.p0 * (x.hi - ((1 - δ) * u + δ * B.psi)) ^ 2 +
        (1 - B.p0) * (x.lo - ((1 - δ) * u + δ * B.psi)) ^ 2) +
      δ * (r * (1 - δ)) / 2 * (B.p0 * (YH - (u - B.psi)) ^ 2 +
        (1 - B.p0) * (YL - (u - B.psi)) ^ 2) := by
    intro u
    simp only [shirkValue, quadValue, quadCost, Pair.mean, Pair.map, Pair.const]
    ring
  have := e (B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL))
  rw [sub_self, mul_zero, zero_add] at this
  have k1 := mul_nonneg (half_pos hr).le (add_nonneg
    (mul_nonneg hp (sq_nonneg (x.hi - ((1 - δ) * (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL)) + δ * B.psi))))
    (mul_nonneg hq.le (sq_nonneg (x.lo - ((1 - δ) * (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL)) + δ * B.psi)))))
  have k2 := mul_nonneg (half_pos (mul_pos h0 (mul_pos hr h1'))).le (add_nonneg
    (mul_nonneg hp (sq_nonneg (YH - (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL) - B.psi))))
    (mul_nonneg hq.le (sq_nonneg (YL - (B.p0 * (x.hi + δ * YH) +
      (1 - B.p0) * (x.lo + δ * YL) - B.psi)))))
  linarith

/-- The threshold of `Δπ ΔS` above which effort in the current period is better at the promise `U`.
-/
noncomputable def effortThreshold (B : Binary) (r δ U : ℝ) : ℝ :=
  (1 + r * B.psi) * B.psi - (1 - δ) * (r * B.psi ^ 2 / 2) + (1 - δ) * (r * B.psi * U) +
    (1 - δ) * (r * (B.p1 * (1 - B.p1)) * (B.psi / B.dp) ^ 2 / 2)

theorem shirk_gain (h1 : δ < 1) (S : Pair) (U : ℝ) :
    shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) -
      quadValue B r δ S U = effortThreshold B r δ U - B.dp * (S.hi - S.lo) := by
  have h2 := quadValue_scaled (B := B) (r := r) h1 S (U - B.psi)
  have e : shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) =
      S.mean B.p1 - B.dp * (S.hi - S.lo) -
      (((1 - δ) * U + δ * B.psi) + r * ((1 - δ) * U + δ * B.psi) ^ 2 / 2) +
      δ * quadValue B r δ S (U - B.psi) := by
    simp only [shirkValue, Pair.mean, Pair.map, Pair.const, Binary.dp]; ring
  have e2 : quadValue B r δ S U = quadValue B r δ S (U - B.psi) -
      ((1 + r * B.psi) * B.psi + r * (1 - δ) * (U * B.psi - B.psi ^ 2 / 2)) := by
    unfold quadValue quadCost; ring
  rw [e, e2]
  unfold effortThreshold
  linarith

/-- **Appendix 8.1, corrected** (Laffont-Martimort, p. 320). At the promise `U`, high effort now is
at least as good as **every** way to give the agent `U` without effort in the current period, when
the continuation has the value function (8.73), iff `Δπ ΔS` is at least `effortThreshold`. The
threshold increases without bound in `U`. -/
theorem appendix_8_1 (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) (S : Pair) (U : ℝ) :
    (∀ (x : Pair) (YH YL : ℝ), B.p0 * (x.hi + δ * YH) + (1 - B.p0) * (x.lo + δ * YL) = U →
      shirkValue B r δ S x YH YL ≤ quadValue B r δ S U) ↔
      effortThreshold B r δ U ≤ B.dp * (S.hi - S.lo) := by
  have h := shirk_gain (B := B) (r := r) h1 S U
  constructor
  · intro h2
    have := h2 (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) (by
      simp only [Pair.const]; ring)
    linarith
  · intro h2 x YH YL hx
    have := claim_8_no_effort_best (B := B) hr h0 h1 S hx
    linarith

/-! ### Contracts with a chosen effort strategy -/

/-- **Joining a first period and two continuations.** If the continuations implement `e1` and `e2`,
and the first effort `b` is best given the values that they promise, then the joined contract
implements the joined strategy, against all strategies. -/
theorem implements_glue {M : LongRun} {x : Pair} {b : Bool} {v1 v2 : Contract} {e1 e2 : Effort}
    (h1 : M.Implements v1 e1) (h2 : M.Implements v2 e2)
    (hb : ∀ b', x.mean (M.B.prob b') - M.B.disutility b' + M.δ * (M.B.prob b' * M.value v1 e1 +
        (1 - M.B.prob b') * M.value v2 e2) ≤
      x.mean (M.B.prob b) - M.B.disutility b + M.δ * (M.B.prob b * M.value v1 e1 +
        (1 - M.B.prob b) * M.value v2 e2)) :
    M.Implements (glue x v1 v2) (glue b e1 e2) ∧
      M.value (glue x v1 v2) (glue b e1 e2) = x.mean (M.B.prob b) - M.B.disutility b +
        M.δ * (M.B.prob b * M.value v1 e1 + (1 - M.B.prob b) * M.value v2 e2) := by
  obtain ⟨hA, hv⟩ := LongRun.value_glue (M := M) (v := glue x v1 v2) (b := b) h1.1 h2.1
  have hv' : M.value (glue x v1 v2) (glue b e1 e2) = x.mean (M.B.prob b) - M.B.disutility b +
      M.δ * (M.B.prob b * M.value v1 e1 + (1 - M.B.prob b) * M.value v2 e2) := hv
  refine ⟨⟨hA, fun e' he' => ?_⟩, hv'⟩
  rw [hv']
  refine le_trans ?_ (hb (e' []))
  have h3 := LongRun.value_succ (M := M) (v := glue x v1 v2) (e := e') he'
  have hpr := M.B.prob_mem (e' [])
  have h4 : M.value (glue x v1 v2) e' = x.mean (M.B.prob (e' [])) - M.B.disutility (e' []) +
      M.δ * (M.B.prob (e' []) * M.value v1 (after true e') +
        (1 - M.B.prob (e' [])) * M.value v2 (after false e')) := h3
  rw [h4]
  have f2 : Abs M.δ (M.pr (after false e')) (M.flow v2 (after false e')) :=
    Abs.after_false (p := M.pr e') (f := M.flow (glue x v1 v2) e') M.δ_pos (LongRun.pr_isProb e')
      he' hpr.2
  have k2 : M.value v2 (after false e') ≤ M.value v2 e2 := h2.2 _ f2
  have k1 : M.B.prob (e' []) * M.value v1 (after true e') ≤ M.B.prob (e' []) * M.value v1 e1 := by
    rcases hpr.1.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · have f1 : Abs M.δ (M.pr (after true e')) (M.flow v1 (after true e')) :=
        Abs.after_true (p := M.pr e') (f := M.flow (glue x v1 v2) e') M.δ_pos
          (LongRun.pr_isProb e') he' h
      exact mul_le_mul_of_nonneg_left (h1.2 _ f1) hpr.1
  have k3 := mul_le_mul_of_nonneg_left k2 (sub_pos.2 hpr.2).le
  have k4 := mul_le_mul_of_nonneg_left (add_le_add k1 k3) M.δ_pos.le
  linarith

/-- The profit of a joined contract. -/
theorem profit_glue {M : LongRun} {x : Pair} {b : Bool} {v1 v2 : Contract} {e1 e2 : Effort}
    (h1 : Abs M.δ (M.pr e1) (M.pay v1 e1)) (h2 : Abs M.δ (M.pr e2) (M.pay v2 e2)) (S : Pair) :
    Abs M.δ (M.pr (glue b e1 e2)) (M.pay (glue x v1 v2) (glue b e1 e2)) ∧
      M.profit S (glue x v1 v2) (glue b e1 e2) = S.mean (M.B.prob b) -
        (x.map M.h).mean (M.B.prob b) + M.δ * (M.B.prob b * M.profit S v1 e1 +
          (1 - M.B.prob b) * M.profit S v2 e2) := by
  have hbd : ∀ e : Effort, Abs M.δ (M.pr e) fun k => S.mean (M.B.prob (e k)) := by
    intro e
    refine abs_of_linear M.δ_pos.le M.δ_lt_one (LongRun.pr_isProb e)
      (a := max |S.mean (M.B.prob true)| |S.mean (M.B.prob false)|) (b := 0) fun k => ?_
    rw [zero_mul, add_zero]
    cases e k
    · exact le_max_right _ _
    · exact le_max_left _ _
  have a1 := (hbd e1).sub M.δ_pos.le (LongRun.pr_isProb e1) h1
  have a2 := (hbd e2).sub M.δ_pos.le (LongRun.pr_isProb e2) h2
  have hA : Abs M.δ (M.pr (glue b e1 e2)) fun k => S.mean (M.B.prob (glue b e1 e2 k)) -
      M.pay (glue x v1 v2) (glue b e1 e2) k :=
    Abs.of_after (p := M.pr (glue b e1 e2)) (f := fun k => S.mean (M.B.prob (glue b e1 e2 k)) -
      M.pay (glue x v1 v2) (glue b e1 e2) k) a1 a2
  exact ⟨Abs.of_after (p := M.pr (glue b e1 e2)) (f := M.pay (glue x v1 v2) (glue b e1 e2)) h1 h2,
    disc_succ M.δ_pos (LongRun.pr_isProb _) hA⟩

/-- The contract without effort in the first period, and with the optimal contract for the promise
`U - ψ` afterwards. -/
noncomputable def shirkFirst (B : Binary) (δ U : ℝ) : Contract :=
  glue (Pair.const ((1 - δ) * U + δ * B.psi)) (optimalContract B δ (U - B.psi))
    (optimalContract B δ (U - B.psi))

/-- The contract `shirkFirst` implements no effort in the first period and high effort afterwards,
against all strategies, gives the agent exactly `U`, and its profit differs from the value function
(8.73) by `effortThreshold - Δπ ΔS`. -/
theorem shirkFirst_spec (S : Pair) (U : ℝ) :
    let M := quadRun B r δ hr h0 h1
    M.Feasible U (shirkFirst B δ U) (glue false always always) ∧
      M.value (shirkFirst B δ U) (glue false always always) = U ∧
      M.profit S (shirkFirst B δ U) (glue false always always) =
        quadValue B r δ S U + (effortThreshold B r δ U - B.dp * (S.hi - S.lo)) := by
  intro M
  obtain ⟨a1, -, a3, a4, a5⟩ := optimalContract_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1)
    (U - B.psi)
  have hglue := implements_glue (M := M) (x := Pair.const ((1 - δ) * U + δ * B.psi)) (b := false)
    a1 a1 (fun b' => by
      have e1 : M.value (optimalContract B δ (U - B.psi)) always = U - B.psi := a4
      rw [e1, Pair.mean_const, Pair.mean_const]
      have hψ := B.psi_pos
      change (1 - δ) * U + δ * B.psi - B.disutility b' + δ * (B.prob b' * (U - B.psi) +
        (1 - B.prob b') * (U - B.psi)) ≤ (1 - δ) * U + δ * B.psi - B.disutility false +
        δ * (B.prob false * (U - B.psi) + (1 - B.prob false) * (U - B.psi))
      cases b' <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte] <;>
        linarith)
  have hval : M.value (shirkFirst B δ U) (glue false always always) = U := by
    refine hglue.2.trans ?_
    have e1 : M.value (optimalContract B δ (U - B.psi)) always = U - B.psi := a4
    rw [e1, Pair.mean_const]
    change (1 - δ) * U + δ * B.psi - B.disutility false +
        δ * (B.prob false * (U - B.psi) + (1 - B.prob false) * (U - B.psi)) = U
    simp only [Binary.disutility, Bool.false_eq_true, ↓reduceIte]; ring
  obtain ⟨p1, p2⟩ := profit_glue (M := M) (x := Pair.const ((1 - δ) * U + δ * B.psi)) (b := false)
    a3 a3 S
  refine ⟨⟨fun k => ⟨Set.mem_univ _, Set.mem_univ _⟩, hglue.1, p1, hval.ge⟩, hval, ?_⟩
  have e2 : M.profit S (optimalContract B δ (U - B.psi)) always =
      quadValue B r δ S (U - B.psi) :=
    (LongRun.profit_always (M := M) (S := S) a3).trans
      (congrArg (fun x => S.mean B.p1 / (1 - δ) - x) a5)
  have e3 := shirk_gain (B := B) (r := r) h1 S U
  have e4 : M.profit S (shirkFirst B δ U) (glue false always always) =
      shirkValue B r δ S (Pair.const ((1 - δ) * U + δ * B.psi)) (U - B.psi) (U - B.psi) := by
    refine p2.trans ?_
    rw [e2]; rfl
  rw [e4]; linarith

/-- **Appendix 8.1 and footnote 11 are false as printed** (Laffont-Martimort, pp. 314 and 320: "as
soon as inducing effort in a static relationship is optimal under moral hazard, it remains optimal
at any period in an infinitely repeated relationship"). There are a technology, returns and a
quadratic utility for which inducing effort is strictly optimal in the static relationship, since
`Δπ ΔS` exceeds the static second-best cost of effort, but already at the start, with the
reservation utility zero, asking for no effort in the first period gives strictly more than the
optimal contract with high effort in every period. -/
theorem appendix_8_1_printed_false : ∃ (B : Binary) (S : Pair) (r δ : ℝ) (hr : 0 < r) (h0 : 0 < δ)
    (h1 : δ < 1), B.secondBestCost (quadUtility r hr) 0 - (quadUtility r hr).h 0 <
        B.dp * (S.hi - S.lo) ∧ (B.binding 0).InSet (quadUtility r hr).levels ∧
      ∃ v e, (quadRun B r δ hr h0 h1).Feasible 0 v e ∧
        ∀ w, (quadRun B r δ hr h0 h1).Feasible 0 w always →
          (quadRun B r δ hr h0 h1).profit S w always < (quadRun B r δ hr h0 h1).profit S v e := by
  let B : Binary := ⟨1 / 10, 9 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  -- the static cost is `1 + 1/2 + 9/128`, the dynamic threshold `1 + 1 - 1/4 + 9/256`
  let S : Pair := ⟨2, 0⟩
  have hdp : B.dp = 4 / 5 := by simp only [B, Binary.dp]; norm_num
  refine ⟨B, S, 1, 1 / 2, one_pos, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hdp]
    simp only [Binary.secondBestCost, hdp, B, S, quadUtility]
    norm_num
  · simp only [Binary.binding, hdp, B, quadUtility, Pair.InSet, Set.mem_Ici]
    norm_num
  · obtain ⟨s1, -, s3⟩ := shirkFirst_spec (B := B) (r := 1) (δ := 1 / 2) (hr := one_pos)
      (h0 := by norm_num) (h1 := by norm_num) S 0
    refine ⟨_, _, s1, fun w hw => ?_⟩
    have hU : (0 : ℝ) ≤ 1 + 1 * (B.psi + (1 - 1 / 2) * 0) := by simp only [B]; norm_num
    obtain ⟨o1, -, -⟩ := equation_8_73 (B := B) (r := 1) (δ := 1 / 2) (hr := one_pos)
      (h0 := by norm_num) (h1 := by norm_num) hU S
    refine (o1.2 w hw).trans_lt ?_
    rw [quadValue_eq hU o1, s3]
    have : 0 < effortThreshold B 1 (1 / 2) 0 - B.dp * (S.hi - S.lo) := by
      rw [hdp]
      simp only [effortThreshold, hdp, B, S]
      norm_num
    linarith

/-- **High effort after every history is never optimal with a free choice of effort.** Whatever the
returns, the technology and the discount factor, some contract, with its effort strategy a best
reply, gives the agent `U` and the principal strictly more than the optimal contract with high
effort in every period: after enough successes the promise is so high that a period without effort
is better. -/
theorem claim_8_effort_not_always (S : Pair) (U : ℝ) :
    ∃ v e, (quadRun B r δ hr h0 h1).Feasible U v e ∧
      quadValue B r δ S U < (quadRun B r δ hr h0 h1).profit S v e := by
  set M := quadRun B r δ hr h0 h1 with hM
  have h1' := sub_pos.2 h1
  have hψ := B.psi_pos
  have hstep : 0 < shock B true := by
    simp only [shock, ↓reduceIte]; exact mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  -- replace the continuation after `n` successes
  have key : ∀ n : ℕ, ∀ U, B.dp * (S.hi - S.lo) < effortThreshold B r δ (U + n * shock B true) →
      ∃ v e, M.Implements v e ∧ Abs M.δ (M.pr e) (M.pay v e) ∧ M.value v e = U ∧
        quadValue B r δ S U < M.profit S v e := by
    intro n
    induction n with
    | zero =>
      intro U hU
      obtain ⟨s1, s2, s3⟩ := shirkFirst_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1) S U
      refine ⟨_, _, s1.2.1, s1.2.2.1, s2, ?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero] at hU
      rw [s3]; linarith
    | succ n ih =>
      intro U hU
      obtain ⟨v1, e1, i1, i2, i3, i4⟩ := ih (U + shock B true) (by
        rw [Nat.cast_succ] at hU
        have : U + shock B true + n * shock B true = U + (n + 1) * shock B true := by ring
        rw [this]; exact hU)
      obtain ⟨a1, -, a3, a4, a5⟩ := optimalContract_spec (B := B) (hr := hr) (h0 := h0) (h1 := h1)
        (U + shock B false)
      obtain ⟨sp1, sp2⟩ := optimalLevels_spec (B := B) (δ := δ) U
      have hd := B.dp_pos
      have hglue := implements_glue (M := M) (x := optimalLevels B δ U) (b := true) i1 a1
        (fun b' => by
          have e2 : M.value (optimalContract B δ (U + shock B false)) always =
              U + shock B false := a4
          rw [i3, e2]
          rw [eq_div_iff hd.ne'] at sp2
          change (optimalLevels B δ U).mean (B.prob b') - B.disutility b' +
              δ * (B.prob b' * (U + shock B true) + (1 - B.prob b') * (U + shock B false)) ≤
            (optimalLevels B δ U).mean (B.prob true) - B.disutility true +
              δ * (B.prob true * (U + shock B true) + (1 - B.prob true) * (U + shock B false))
          cases b' <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte,
            Pair.mean, le_refl]
          simp only [Binary.dp] at sp2
          linarith)
      obtain ⟨p1, p2⟩ := profit_glue (M := M) (x := optimalLevels B δ U) (b := true) i2 a3 S
      refine ⟨_, _, hglue.1, p1, ?_, ?_⟩
      · refine hglue.2.trans ?_
        have e2 : M.value (optimalContract B δ (U + shock B false)) always = U + shock B false := a4
        rw [i3, e2]
        change (optimalLevels B δ U).mean (B.prob true) - B.disutility true +
          δ * (B.prob true * (U + shock B true) + (1 - B.prob true) * (U + shock B false)) = U
        simp only [Binary.prob, Binary.disutility, ↓reduceIte, Pair.mean]
        linarith
      · rw [p2]
        have e2 : M.profit S (optimalContract B δ (U + shock B false)) always =
            quadValue B r δ S (U + shock B false) :=
          (LongRun.profit_always (M := M) (S := S) a3).trans
            (congrArg (fun x => S.mean B.p1 / (1 - δ) - x) a5)
        rw [e2]
        have b := quad_bellman (B := B) (r := r) h1 sp1
        rw [sp2] at b
        change _ < S.mean (B.prob true) - ((optimalLevels B δ U).map fun u =>
          u + r * u ^ 2 / 2).mean (B.prob true) + δ * (B.prob true * M.profit S v1 e1 +
            (1 - B.prob true) * quadValue B r δ S (U + shock B false))
        simp only [Binary.prob, ↓reduceIte]
        have k := mul_lt_mul_of_pos_left i4 (mul_pos h0 B.p1_pos)
        have e3 : ∀ W, quadValue B r δ S W = S.mean B.p1 / (1 - δ) - quadCost B r δ W :=
          fun _ => rfl
        have e4 : S.mean B.p1 / (1 - δ) = S.mean B.p1 + δ * (S.mean B.p1 / (1 - δ)) := by
          field_simp; ring
        rw [e3] at k
        rw [e3, e3]
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at b
        linarith
  -- the threshold is exceeded after enough successes
  have hc : 0 < (1 - δ) * (r * B.psi) * shock B true := mul_pos (mul_pos h1' (mul_pos hr hψ)) hstep
  obtain ⟨n, hn⟩ := exists_nat_gt ((B.dp * (S.hi - S.lo) - effortThreshold B r δ U) /
    ((1 - δ) * (r * B.psi) * shock B true))
  rw [div_lt_iff₀ hc] at hn
  obtain ⟨v, e, i1, i2, i3, i4⟩ := key n U (by
    have : effortThreshold B r δ (U + n * shock B true) = effortThreshold B r δ U +
        n * ((1 - δ) * (r * B.psi) * shock B true) := by unfold effortThreshold; ring
    rw [this]; linarith)
  exact ⟨v, e, ⟨fun k => ⟨Set.mem_univ _, Set.mem_univ _⟩, i1, i2, i3.ge⟩, i4⟩

/-! ### Proposition 8.5 with a free choice of effort -/

variable {h : ℝ → ℝ} {L : Set ℝ} {hc : ConvexOn ℝ L h} {m : ℝ}

/-- **An upper bound for every contract and every effort strategy.** If `h` lies above the line
through `h(ψ)` with slope `m ≥ 0`, the per-period profit is at most
`W* - (1 - δ) m U + max(0, m ψ - Δπ ΔS)`. -/
theorem claim_8_free_effort_bound (hm0 : 0 ≤ m) (hline : ∀ w ∈ L, h B.psi + m * (w - B.psi) ≤ h w)
    {e : Effort} (hv : (longRun B h L hc δ h0 h1).Feasible U v e) (S : Pair) :
    (1 - δ) * (longRun B h L hc δ h0 h1).profit S v e ≤ S.mean B.p1 - h B.psi -
      (1 - δ) * (m * U) + max 0 (m * B.psi - B.dp * (S.hi - S.lo)) := by
  set M := longRun B h L hc δ h0 h1 with hM
  obtain ⟨hL, ⟨hF, -⟩, hP, hU⟩ := hv
  have hp := LongRun.pr_isProb (M := M) e
  have h1' := sub_pos.2 h1
  set c := S.mean B.p1 - h B.psi + max 0 (m * B.psi - B.dp * (S.hi - S.lo)) with hcdef
  have a1 := abs_const h0.le h1 (M.pr e) c
  have a2 := hF.const_mul (-m)
  have a3 : Abs δ (M.pr e) fun k => S.mean (B.prob (e k)) := by
    refine abs_of_linear h0.le h1 hp (a := max |S.mean (B.prob true)| |S.mean (B.prob false)|)
      (b := 0) fun k => ?_
    rw [zero_mul, add_zero]
    cases e k
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hmono := disc_mono h0.le hp (a3.sub h0.le hp hP) (a1.add h0.le hp a2) fun k => by
    have hpr := B.prob_mem (e k)
    have k1 := mul_le_mul_of_nonneg_left (hline _ (hL k).1) hpr.1
    have k2 := mul_le_mul_of_nonneg_left (hline _ (hL k).2) (sub_pos.2 hpr.2).le
    have e1 : M.pay v e k = B.prob (e k) * h (v k).hi + (1 - B.prob (e k)) * h (v k).lo := rfl
    have e2 : M.flow v e k = B.prob (e k) * (v k).hi + (1 - B.prob (e k)) * (v k).lo -
        B.disutility (e k) := rfl
    have g1 := le_max_left 0 (m * B.psi - B.dp * (S.hi - S.lo))
    have g2 := le_max_right 0 (m * B.psi - B.dp * (S.hi - S.lo))
    have e3 : S.mean (B.prob (e k)) + m * (B.psi - B.disutility (e k)) ≤
        S.mean B.p1 + max 0 (m * B.psi - B.dp * (S.hi - S.lo)) := by
      cases e k <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte]
      · have : S.mean B.p0 = S.mean B.p1 - B.dp * (S.hi - S.lo) := by
          simp only [Pair.mean, Binary.dp]; ring
        rw [this]; linarith
      · linarith
    rw [e1, e2, hcdef]
    linarith
  rw [disc_add h0.le hp a1 a2, disc_const h0.le h1, disc_const_mul] at hmono
  have e1 : disc δ (M.pr e) (M.flow v e) = M.value v e := rfl
  have e2 : disc δ (M.pr e) (fun k => S.mean (B.prob (e k)) - M.pay v e k) = M.profit S v e := rfl
  rw [e1, e2] at hmono
  have k1 := mul_le_mul_of_nonneg_left hmono h1'.le
  have k2 := mul_le_mul_of_nonneg_left hU (mul_nonneg h1'.le hm0)
  have k3 : (1 - δ) * (c / (1 - δ) + -m * M.value v e) = c - (1 - δ) * m * M.value v e := by
    rw [mul_add, mul_div_cancel₀ _ h1'.ne']; ring
  rw [k3] at k1
  linarith

/-- **Proposition 8.5 when the principal also chooses the effort strategy.** If
`Δπ (S̄ - S̲) ≥ ψ h'(ψ)`, then as `δ` goes to one the largest per-period profit over **all**
contracts and all effort strategies that they implement converges to the first best `W*` with high
effort, uniformly over bounded promises, and contracts with high effort in every period come
arbitrarily close to it. -/
theorem proposition_8_5_free_effort (B : Binary) (hc : ConvexOn ℝ L h) (hm : HasDerivAt h m B.psi)
    (hm0 : 0 ≤ m) (hi : (B.binding 0).InSet (interior L)) (S : Pair)
    (hS : B.psi * m ≤ B.dp * (S.hi - S.lo)) {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K) :
    ∃ d, 0 < d ∧ ∀ δ (h0 : 0 < δ) (h1 : δ < 1), 1 - d < δ → ∀ U, |U| ≤ K →
      (∀ v e, (longRun B h L hc δ h0 h1).Feasible U v e →
        (1 - δ) * (longRun B h L hc δ h0 h1).profit S v e ≤ S.mean B.p1 - h B.psi + ε) ∧
      ∃ v, (longRun B h L hc δ h0 h1).Feasible U v always ∧
        S.mean B.p1 - h B.psi - ε ≤ (1 - δ) * (longRun B h L hc δ h0 h1).profit S v always := by
  obtain ⟨d, hd, H⟩ := proposition_8_5 B hc hm hm0 hi S hε hK
  have a1 := mul_pos B.p1_pos B.spread_pos
  have a2 := mul_pos (sub_pos.2 B.p1_lt_one) B.spread_pos
  have hψ : B.psi ∈ L := by
    refine hc.1.ordConnected.out (interior_subset hi.2) (interior_subset hi.1) ⟨?_, ?_⟩ <;>
      simp only [Binary.binding] <;> linarith
  have hline := line_le hc hψ hm
  have hmK := mul_nonneg hm0 hK
  refine ⟨min d (ε / (m * K + 1)), lt_min hd (div_pos hε (by linarith)),
    fun δ h0 h1 hδ U hU => ⟨fun v e hv => ?_, (H δ h0 h1 ?_ U hU).2.1⟩⟩
  · have h1' := sub_pos.2 h1
    have k := claim_8_free_effort_bound hm0 hline hv S
    rw [max_eq_left (by linarith)] at k
    have k1 : 1 - δ ≤ ε / (m * K + 1) := by
      have := min_le_right d (ε / (m * K + 1)); linarith
    rw [le_div_iff₀ (by linarith)] at k1
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.1 hU).1 hm0) h1'.le
    linarith
  · have := min_le_left d (ε / (m * K + 1)); linarith

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first-order conditions of the recursive program

Laffont and Martimort, (8.59)-(8.66) (pp. 314-315): the multipliers, memory and the martingale
property of the marginal value in the infinitely repeated relationship, for a general cost of
utility. `C` is the least cost of a promise, so that the book's value function is `V = const - C`
and `V' = -C'`.

* `BellmanBound`: `C` satisfies the inequality of the dynamic program (8.57)-(8.58).
* `Attains`: a choice of levels and promises that attains `C` at a promise.
* `envelope`: `C` is differentiable where it is attained by interior levels, with
  `C'(U) = E[h'(ũ)]`; differentiability is derived.
* `equation_8_59_8_66`: the printed conditions, with `λ > 0`, `μ > 0` and memory, derived.
* `equation_8_59_8_66_quadratic`: all hypotheses hold in the quadratic model.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

namespace LongRun

variable (M : LongRun)

/-- The expected cost of the current levels `x` and the promises `YH`, `YL`, valued by `C`. -/
def choiceCost (C : ℝ → ℝ) (x : Pair) (YH YL : ℝ) : ℝ :=
  (x.map M.h).mean M.B.p1 + M.δ * (M.B.p1 * C YH + (1 - M.B.p1) * C YL)

/-- The utility that levels `x` and promises `YH`, `YL` give, the left-hand side of (8.58). -/
def choiceValue (x : Pair) (YH YL : ℝ) : ℝ :=
  M.B.p1 * (x.hi + M.δ * YH) + (1 - M.B.p1) * (x.lo + M.δ * YL) - M.B.psi

/-- A choice of available levels and possible promises that satisfies the incentive constraint
(8.57). -/
def Choice (D : Set ℝ) (x : Pair) (YH YL : ℝ) : Prop :=
  x.InSet M.levels ∧ (YH ∈ D ∧ YL ∈ D) ∧
    M.B.psi / M.B.dp ≤ (x.hi + M.δ * YH) - (x.lo + M.δ * YL)

/-- `C` on the promises `D` is below the cost of every choice of the dynamic program. -/
def BellmanBound (D : Set ℝ) (C : ℝ → ℝ) : Prop := ∀ x YH YL, M.Choice D x YH YL →
  M.choiceValue x YH YL ∈ D ∧ C (M.choiceValue x YH YL) ≤ M.choiceCost C x YH YL

/-- The choice `(x, YH, YL)` is optimal for the promise `U` in the dynamic program. -/
def Attains (D : Set ℝ) (C : ℝ → ℝ) (U : ℝ) (x : Pair) (YH YL : ℝ) : Prop :=
  M.Choice D x YH YL ∧ M.choiceValue x YH YL = U ∧ C U = M.choiceCost C x YH YL

variable {M} {D : Set ℝ} {C : ℝ → ℝ} {dh : ℝ → ℝ} {U : ℝ} {x : Pair} {YH YL : ℝ}

/-- A function between two functions with the same value and derivative at zero is differentiable.
-/
theorem hasDerivAt_squeeze {f g k : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) (hk : HasDerivAt k d 0)
    (e1 : g 0 = f 0) (e2 : k 0 = f 0) (h : ∀ᶠ ε in nhds (0 : ℝ), g ε ≤ f ε ∧ f ε ≤ k ε) :
    HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_isLittleO] at hg hk ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_)
    (hg.norm_left.add hk.norm_left)
  filter_upwards [h] with ε hε
  simp only [Real.norm_eq_abs, smul_eq_mul, one_mul, e1, e2]
  have k1 := neg_abs_le (g ε - f 0 - (ε - 0) * d)
  have k2 := le_abs_self (k ε - f 0 - (ε - 0) * d)
  have k3 := abs_nonneg (g ε - f 0 - (ε - 0) * d)
  have k4 := abs_nonneg (k ε - f 0 - (ε - 0) * d)
  rw [abs_of_nonneg (add_nonneg k3 k4), abs_le]
  constructor <;> linarith [hε.1, hε.2]

theorem eventually_mem_levels {a : ℝ} (ha : a ∈ interior M.levels) (s : ℝ) :
    ∀ᶠ ε in nhds (0 : ℝ), a + ε * s ∈ M.levels := by
  have hc : ContinuousAt (fun ε : ℝ => a + ε * s) 0 := by fun_prop
  refine hc.eventually_mem ?_
  simpa using mem_interior_iff_mem_nhds.1 ha

theorem hasDerivAt_line {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a) (s : ℝ) :
    HasDerivAt (fun ε => f (a + ε * s)) (d * s) 0 := by
  have h2 : HasDerivAt (fun ε : ℝ => a + ε * s) s 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const s).const_add a
  have h1 : HasDerivAt f d (a + 0 * s) := by rw [zero_mul, add_zero]; exact hf
  exact h1.comp 0 h2

/-- **The envelope property** (Laffont-Martimort, p. 315: "using the Envelope Theorem, `V'(U) =
-μ`"), with differentiability derived. If the convex function `C` satisfies the Bellman inequality
and is attained at `U` by interior levels `x`, then `C` is defined around `U` and
`C'(U) = E[h'(x̃)]`. -/
theorem envelope (hC : ConvexOn ℝ D C) (hB : M.BellmanBound D C) (hA : M.Attains D C U x YH YL)
    (hx : x.InSet (interior M.levels)) (h1 : HasDerivAt M.h (dh x.hi) x.hi)
    (h2 : HasDerivAt M.h (dh x.lo) x.lo) :
    D ∈ nhds U ∧ HasDerivAt C ((x.map dh).mean M.B.p1) U := by
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hA
  -- raise both current levels by `ε`
  let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi + ε * 1, x.lo + ε * 1⟩ YH YL
  have hg : HasDerivAt g ((x.map dh).mean M.B.p1) 0 := by
    have := (((hasDerivAt_line h1 1).const_mul M.B.p1).add
      ((hasDerivAt_line h2 1).const_mul (1 - M.B.p1))).add_const
        (M.δ * (M.B.p1 * C YH + (1 - M.B.p1) * C YL))
    refine this.congr_deriv ?_
    simp [Pair.mean, Pair.map]
  have g0 : g 0 = C U := by rw [a5]; simp [g, choiceCost]
  have hev : ∀ᶠ ε in nhds (0 : ℝ), U + ε ∈ D ∧ C (U + ε) ≤ g ε := by
    filter_upwards [eventually_mem_levels hx.1 1, eventually_mem_levels hx.2 1] with ε k1 k2
    have := hB ⟨x.hi + ε * 1, x.lo + ε * 1⟩ YH YL ⟨⟨k1, k2⟩, a2, by simp only; linarith⟩
    have e : M.choiceValue ⟨x.hi + ε * 1, x.lo + ε * 1⟩ YH YL = U + ε := by
      rw [← a4]; simp only [choiceValue]; ring
    rwa [e] at this
  have hneg : Filter.Tendsto (fun ε : ℝ => -ε) (nhds 0) (nhds 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hev' := hneg.eventually hev
  have hD : D ∈ nhds U := by
    have hs : Continuous fun y : ℝ => y - U := by fun_prop
    have hc : Filter.Tendsto (fun y : ℝ => y - U) (nhds U) (nhds 0) := by
      have := hs.tendsto U
      rwa [sub_self] at this
    filter_upwards [hc.eventually hev] with y hy
    simpa using hy.1
  refine ⟨hD, ?_⟩
  have hgn : HasDerivAt (fun ε => 2 * C U - g (-ε)) ((x.map dh).mean M.B.p1) 0 := by
    have hg' : HasDerivAt g ((x.map dh).mean M.B.p1) (-0) := by rw [neg_zero]; exact hg
    refine ((hg'.comp 0 (hasDerivAt_neg 0)).const_sub (2 * C U)).congr_deriv ?_
    ring
  have hf : HasDerivAt (fun ε => C (U + ε)) ((x.map dh).mean M.B.p1) 0 := by
    refine hasDerivAt_squeeze hgn hg (by rw [neg_zero, g0, add_zero]; ring)
      (by rw [g0, add_zero]) ?_
    filter_upwards [hev, hev'] with ε k1 k2
    refine ⟨?_, k1.2⟩
    -- convexity between `U - ε` and `U + ε`
    have := hC.2 k1.1 k2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * (U + ε) + 1 / 2 * (U + -ε) = U by ring] at this
    linarith [k2.2]
  have h3 : HasDerivAt (fun y => C (U + (y - U))) ((x.map dh).mean M.B.p1) U := by
    have hs : HasDerivAt (fun y : ℝ => y - U) 1 U := (hasDerivAt_id' U).sub_const U
    have hf' : HasDerivAt (fun ε => C (U + ε)) ((x.map dh).mean M.B.p1) (U - U) := by
      rw [sub_self]; exact hf
    have h4 := HasDerivAt.comp (h₂ := fun ε => C (U + ε)) (h := fun y : ℝ => y - U) U hf' hs
    exact h4.congr_deriv (mul_one _)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp

/-- **(8.59)-(8.66)** (Laffont-Martimort, pp. 314-315). Let `C` be strictly convex and satisfy the
dynamic program, let `h` be strictly convex and differentiable, and let the optimal levels at the
promise `U` and at the next promises `Ū`, `U̲` be interior. With
`λ = π₁(1 - π₁)(h'(ū) - h'(u̲))` and `μ = E[h'(ũ)]`: `λ > 0`, and `μ > 0` when `h' > 0`;
(8.59)-(8.60) and (8.62)-(8.63) hold with `V' = -C'`; the incentive constraint (8.57) binds;
success is rewarded now and later, `ū > u̲` and `Ū > U̲`; `C'(U) = μ`; and the marginal value is a
martingale, `V'(U) = E[V'(Ũ)]`. -/
theorem equation_8_59_8_66 (hh : StrictConvexOn ℝ M.levels M.h)
    (hd : ∀ y ∈ interior M.levels, HasDerivAt M.h (dh y) y)
    (hC : StrictConvexOn ℝ D C) (hB : M.BellmanBound D C) (hA : M.Attains D C U x YH YL)
    (hx : x.InSet (interior M.levels)) {xH xL : Pair} {Y1 Y2 Y3 Y4 : ℝ}
    (hAH : M.Attains D C YH xH Y1 Y2) (hxH : xH.InSet (interior M.levels))
    (hAL : M.Attains D C YL xL Y3 Y4) (hxL : xL.InSet (interior M.levels)) :
    let p := M.B.p1
    let lam := p * (1 - p) * (dh x.hi - dh x.lo)
    let mu := (x.map dh).mean p
    ∃ dH dL, (HasDerivAt C mu U ∧ HasDerivAt C dH YH ∧ HasDerivAt C dL YL) ∧
      (0 < lam ∧ ((∀ y ∈ interior M.levels, 0 < dh y) → 0 < mu)) ∧
      (p * dH = lam + p * mu ∧ (1 - p) * dL = -lam + (1 - p) * mu) ∧
      (p * dh x.hi = lam + p * mu ∧ (1 - p) * dh x.lo = -lam + (1 - p) * mu) ∧
      mu = p * dH + (1 - p) * dL ∧ lam = p * (1 - p) * (dH - dL) ∧
      (x.hi + M.δ * YH) - (x.lo + M.δ * YL) = M.B.psi / M.B.dp ∧ x.lo < x.hi ∧ YL < YH := by
  intro p lam mu
  have hp : 0 < p := M.B.p1_pos
  have hq : 0 < 1 - p := sub_pos.2 M.B.p1_lt_one
  have hδ := M.δ_pos
  obtain ⟨-, d0⟩ := envelope hC.convexOn hB hA hx (hd _ hx.1) (hd _ hx.2)
  obtain ⟨n1, d1⟩ := envelope hC.convexOn hB hAH hxH (hd _ hxH.1) (hd _ hxH.2)
  obtain ⟨n2, d2⟩ := envelope hC.convexOn hB hAL hxL (hd _ hxL.1) (hd _ hxL.2)
  set dH := (xH.map dh).mean M.B.p1
  set dL := (xL.map dh).mean M.B.p1
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hA
  have hD : ∀ {Y : ℝ}, D ∈ nhds Y → ∀ᶠ ε in nhds (0 : ℝ), Y + ε * -(1 / M.δ) ∈ D := by
    intro Y hY
    have hc : ContinuousAt (fun ε : ℝ => Y + ε * -(1 / M.δ)) 0 := by fun_prop
    refine hc.eventually_mem ?_
    simpa using hY
  -- pay one unit more now and `1 / δ` less in the promise, after a high output
  have e1 : dh x.hi = dH := by
    let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi + ε * 1, x.lo⟩ (YH + ε * -(1 / M.δ)) YL
    have hg : HasDerivAt g (p * dh x.hi - p * dH) 0 := by
      have := (((hasDerivAt_line (hd _ hx.1) 1).const_mul p).add_const ((1 - p) * M.h x.lo)).add
        ((((hasDerivAt_line d1 (-(1 / M.δ))).const_mul p).add_const ((1 - p) * C YL)).const_mul M.δ)
      refine this.congr_deriv ?_
      field_simp; ring
    have hmin : IsLocalMin g 0 := by
      filter_upwards [eventually_mem_levels hx.1 1, hD n1] with ε k1 k2
      have e : x.hi + ε * 1 + M.δ * (YH + ε * -(1 / M.δ)) = x.hi + M.δ * YH := by field_simp; ring
      have := (hB ⟨x.hi + ε * 1, x.lo⟩ (YH + ε * -(1 / M.δ)) YL ⟨⟨k1, a1.2⟩, ⟨k2, a2.2⟩, by
        simp only; rw [e]; exact a3⟩).2
      have e' : M.choiceValue ⟨x.hi + ε * 1, x.lo⟩ (YH + ε * -(1 / M.δ)) YL = U := by
        rw [← a4]; simp only [choiceValue]; rw [e]
      rw [e', a5] at this
      simpa [g] using this
    have := hmin.hasDerivAt_eq_zero hg
    exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : p * (dh x.hi - dH) = 0)).resolve_left hp.ne')
  have e2 : dh x.lo = dL := by
    let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi, x.lo + ε * 1⟩ YH (YL + ε * -(1 / M.δ))
    have hg : HasDerivAt g ((1 - p) * dh x.lo - (1 - p) * dL) 0 := by
      have := (((hasDerivAt_line (hd _ hx.2) 1).const_mul (1 - p)).const_add (p * M.h x.hi)).add
        ((((hasDerivAt_line d2 (-(1 / M.δ))).const_mul (1 - p)).const_add (p * C YH)).const_mul M.δ)
      refine this.congr_deriv ?_
      field_simp; ring
    have hmin : IsLocalMin g 0 := by
      filter_upwards [eventually_mem_levels hx.2 1, hD n2] with ε k1 k2
      have e : x.lo + ε * 1 + M.δ * (YL + ε * -(1 / M.δ)) = x.lo + M.δ * YL := by field_simp; ring
      have := (hB ⟨x.hi, x.lo + ε * 1⟩ YH (YL + ε * -(1 / M.δ)) ⟨⟨a1.1, k1⟩, ⟨a2.1, k2⟩, by
        simp only; rw [e]; exact a3⟩).2
      have e' : M.choiceValue ⟨x.hi, x.lo + ε * 1⟩ YH (YL + ε * -(1 / M.δ)) = U := by
        rw [← a4]; simp only [choiceValue]; rw [e]
      rw [e', a5] at this
      simpa [g] using this
    have := hmin.hasDerivAt_eq_zero hg
    exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : (1 - p) * (dh x.lo - dL) = 0)).resolve_left
      hq.ne')
  -- both marginal costs increase strictly
  have m1 : ∀ {s t}, s ∈ interior M.levels → t ∈ interior M.levels → s < t → dh s < dh t :=
    fun hs ht hst => Utility.deriv_lt_of_strictConvex hh (interior_subset hs) (interior_subset ht)
      hst (hd _ hs) (hd _ ht)
  have mem : x.lo < x.hi ∧ YL < YH := by
    rcases lt_trichotomy YL YH with h | h | h
    · have h3 := Utility.deriv_lt_of_strictConvex hC a2.2 a2.1 h d2 d1
      refine ⟨?_, h⟩
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h4 | h4
      · rw [h4] at e1; linarith
      · have := m1 hx.1 hx.2 h4; linarith
    · have h4 : dH = dL := d1.unique (h ▸ d2)
      have h5 : x.hi = x.lo := by
        rcases lt_trichotomy x.hi x.lo with h6 | h6 | h6
        · have := m1 hx.1 hx.2 h6; linarith
        · exact h6
        · have := m1 hx.2 hx.1 h6; linarith
      rw [h, h5] at a3
      linarith [M.B.spread_pos]
    · have h3 := Utility.deriv_lt_of_strictConvex hC a2.1 a2.2 h d1 d2
      have h5 : x.hi ≤ x.lo := by
        by_contra hcon
        have := m1 hx.2 hx.1 (not_le.1 hcon); linarith
      have := mul_lt_mul_of_pos_left h hδ
      linarith [M.B.spread_pos]
  have hlam := m1 hx.2 hx.1 mem.1
  -- a slack incentive constraint would allow less risk
  have hbind : (x.hi + M.δ * YH) - (x.lo + M.δ * YL) = M.B.psi / M.B.dp := by
    by_contra hne
    have hlt := lt_of_le_of_ne a3 (Ne.symm hne)
    let g : ℝ → ℝ := fun ε => M.choiceCost C ⟨x.hi + ε * -(1 - p), x.lo + ε * p⟩ YH YL
    have hg : HasDerivAt g (p * (1 - p) * (dh x.lo - dh x.hi)) 0 := by
      have := (((hasDerivAt_line (hd _ hx.1) (-(1 - p))).const_mul p).add
        ((hasDerivAt_line (hd _ hx.2) p).const_mul (1 - p))).add_const
          (M.δ * (p * C YH + (1 - p) * C YL))
      refine this.congr_deriv ?_
      ring
    have hmin : IsLocalMin g 0 := by
      have hc : ContinuousAt (fun ε : ℝ => (x.hi + ε * -(1 - p) + M.δ * YH) -
          (x.lo + ε * p + M.δ * YL)) 0 := by fun_prop
      filter_upwards [eventually_mem_levels hx.1 (-(1 - p)), eventually_mem_levels hx.2 p,
        hc.eventually (lt_mem_nhds (by simpa using hlt))] with ε k1 k2 k3
      have := (hB ⟨x.hi + ε * -(1 - p), x.lo + ε * p⟩ YH YL ⟨⟨k1, k2⟩, a2, k3.le⟩).2
      have e' : M.choiceValue ⟨x.hi + ε * -(1 - p), x.lo + ε * p⟩ YH YL = U := by
        rw [← a4]; simp only [choiceValue, p]; ring
      rw [e', a5] at this
      simpa [g] using this
    have := hmin.hasDerivAt_eq_zero hg
    have := mul_pos (mul_pos hp hq) (sub_pos.2 hlam)
    linarith
  have emu : mu = p * dh x.hi + (1 - p) * dh x.lo := rfl
  refine ⟨dH, dL, ⟨d0, d1, d2⟩, ⟨mul_pos (mul_pos hp hq) (sub_pos.2 hlam),
    fun hpos =>
    add_pos (mul_pos hp (hpos _ hx.1)) (mul_pos hq (hpos _ hx.2))⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_,
    hbind, mem⟩
  · rw [← e1, emu]; ring
  · rw [← e2, emu]; ring
  · rw [emu]; ring
  · rw [emu]; ring
  · rw [← e1, ← e2, emu]
  · rw [← e1, ← e2]

end LongRun

/-- **An instance of the dynamic program.** In the quadratic model with every real promise, the
least cost `quadCost` is strictly convex, satisfies the Bellman inequality and is attained at every
promise by the policy (8.69)-(8.72), whose levels are interior. -/
theorem equation_8_59_8_66_quadratic {B : Binary} {r δ : ℝ} (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) :
    StrictConvexOn ℝ Set.univ (quadCost B r δ) ∧
      (quadRun B r δ hr h0 h1).BellmanBound Set.univ (quadCost B r δ) ∧
      ∀ U, (quadRun B r δ hr h0 h1).Attains Set.univ (quadCost B r δ) U (optimalLevels B δ U)
        (U + shock B true) (U + shock B false) := by
  have h1' := sub_pos.2 h1
  have hq := sub_pos.2 B.p1_lt_one
  have hp := B.p1_pos
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩,
    fun x YH YL hx => ⟨Set.mem_univ _, ?_⟩,
    fun U => ⟨⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_⟩, ?_, ?_⟩⟩
  · have hb' : b = 1 - a := by linarith
    have e : a * quadCost B r δ x + b * quadCost B r δ y - quadCost B r δ (a * x + b * y) =
        r * (1 - δ) / 2 * (a * b) * (x - y) ^ 2 := by
      subst hb'; unfold quadCost; ring
    have := mul_pos (mul_pos (half_pos (mul_pos hr h1')) (mul_pos ha hb))
      (pow_two_pos_of_ne_zero (sub_ne_zero.2 hxy))
    simp only [smul_eq_mul]
    linarith
  · have b := quad_bellman (B := B) (r := r) h1 (x := x) (YH := YH) (YL := YL) rfl
    have hic : B.psi / B.dp ≤ (x.hi + δ * YH) - (x.lo + δ * YL) := hx.2.2
    set W := B.p1 * (x.hi + δ * YH) + (1 - B.p1) * (x.lo + δ * YL) - B.psi
    change quadCost B r δ W ≤ (x.map fun u => u + r * u ^ 2 / 2).mean B.p1 +
      δ * (B.p1 * quadCost B r δ YH + (1 - B.p1) * quadCost B r δ YL)
    rw [b]
    have k1 := mul_nonneg (half_pos hr).le (add_nonneg
      (mul_nonneg hp.le (sq_nonneg (x.hi - (optimalLevels B δ W).hi)))
      (mul_nonneg hq.le (sq_nonneg (x.lo - (optimalLevels B δ W).lo))))
    have k2 := mul_nonneg (half_pos (mul_pos h0 (mul_pos hr h1'))).le (add_nonneg
      (mul_nonneg hp.le (sq_nonneg (YH - (W + shock B true))))
      (mul_nonneg hq.le (sq_nonneg (YL - (W + shock B false)))))
    have k3 := mul_nonneg (mul_pos (mul_pos (mul_pos hr h1') (mul_pos hp hq)) B.spread_pos).le
      (sub_nonneg.2 hic)
    linarith
  · exact (optimalLevels_spec (B := B) (δ := δ) U).2.ge
  · exact (optimalLevels_spec (B := B) (δ := δ) U).1.symm
  · obtain ⟨s1, s2⟩ := optimalLevels_spec (B := B) (δ := δ) U
    have b := quad_bellman (B := B) (r := r) h1 s1
    rw [s2] at b
    refine Eq.trans ?_ b.symm
    ring

end Incentives.FullCommitment

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The value function of the infinitely repeated relationship

Laffont and Martimort, pp. 313-315 and footnote 12: the sequence problem has a recursive structure
with the promised utility as the only state variable. The available utility levels form a compact
interval, the boundedness that footnote 12 requires, and `h` is any continuous convex cost.

* `Delivers`, `promises`, `minCost`: the contracts that induce high effort and give exactly `U`, the
  possible promises, and the least cost of a promise.
* `exists_least`: an optimal contract exists (compactness of the set of contracts).
* `minCost_bellman`, `minCost_attains`: the dynamic program (8.57)-(8.58), proved.
* `claim_8_markov_general`: after every history the optimal contract is the optimal contract for the
  promise made; it is unique, so the promise summarises the history.
* `equation_8_59_8_66_general`: the conditions of the book for the true value function.
* `claim_8_participation_binds`: a binding participation constraint.
* `equation_8_59_8_66_instance`: a compact quadratic example in which all hypotheses hold.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

/-! ### Discounted sums -/

theorem disc_continuousOn {X : Type} [TopologicalSpace X] {K : Set X} {F : X → List Bool → ℝ}
    {δ A : ℝ} {p : List Bool → ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hp : IsProb p)
    (hF : ∀ k, ContinuousOn (fun x => F x k) K) (hA : ∀ x ∈ K, ∀ k, |F x k| ≤ A) :
    ContinuousOn (fun x => disc δ p (F x)) K := by
  have hc : ∀ n p (G : X → List Bool → ℝ), (∀ k, ContinuousOn (fun x => G x k) K) →
      ContinuousOn (fun x => expect n p (G x)) K := by
    intro n
    induction n with
    | zero => intro p G hG; exact hG []
    | succ n ih =>
      intro p G hG
      exact (continuousOn_const.mul (ih (after true p) (fun x => after true (G x))
        fun k => hG (true :: k))).add (continuousOn_const.mul (ih (after false p)
          (fun x => after false (G x)) fun k => hG (false :: k)))
  refine continuousOn_tsum (u := fun n => δ ^ n * A)
    (fun n => continuousOn_const.mul (hc n p F hF))
    ((summable_geometric_of_lt_one h0 h1).mul_right A) fun n x hx => ?_
  refine (abs_term_le h0 hp n _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 n))
  have := expect_mono hp n (f := fun k => |F x k|) (g := fun _ => A) (hA x hx)
  rwa [expect_const] at this

/-- A nonnegative function that is positive after one history has a positive discounted sum. -/
theorem disc_pos {δ : ℝ} (h0 : 0 < δ) (k : List Bool) : ∀ {p f : List Bool → ℝ},
    (∀ j, 0 < p j ∧ p j < 1) → Abs δ p f → (∀ j, 0 ≤ f j) → 0 < f k → 0 < disc δ p f := by
  induction k with
  | nil =>
    intro p f hp hf hn hk
    have hp' : IsProb p := fun j => ⟨(hp j).1.le, (hp j).2.le⟩
    rw [disc_succ h0 hp' hf]
    have k1 := disc_nonneg h0.le (hp'.after true) (f := after true f) fun j => hn _
    have k2 := disc_nonneg h0.le (hp'.after false) (f := after false f) fun j => hn _
    exact add_pos_of_pos_of_nonneg hk (mul_nonneg h0.le (add_nonneg (mul_nonneg (hp []).1.le k1)
      (mul_nonneg (sub_pos.2 (hp []).2).le k2)))
  | cons b k ih =>
    intro p f hp hf hn hk
    have hp' : IsProb p := fun j => ⟨(hp j).1.le, (hp j).2.le⟩
    rw [disc_succ h0 hp' hf]
    have k1 := disc_nonneg h0.le (hp'.after true) (f := after true f) fun j => hn _
    have k2 := disc_nonneg h0.le (hp'.after false) (f := after false f) fun j => hn _
    refine add_pos_of_nonneg_of_pos (hn []) (mul_pos h0 ?_)
    cases b
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hp []).1.le k1) (mul_pos (sub_pos.2 (hp []).2)
        (ih (fun j => hp _) (hf.after_false h0 hp' (hp []).2) (fun j => hn _) hk))
    · exact add_pos_of_pos_of_nonneg (mul_pos (hp []).1
        (ih (fun j => hp _) (hf.after_true h0 hp' (hp []).1) (fun j => hn _) hk))
          (mul_nonneg (sub_pos.2 (hp []).2).le k2)

namespace LongRun

/-- The contract `v` uses available levels, induces high effort in every period against all
strategies, has a well-defined cost and gives the agent exactly `U`. -/
def Delivers (M : LongRun) (U : ℝ) (v : Contract) : Prop :=
  (∀ k, (v k).InSet M.levels) ∧ M.Implements v always ∧ Abs M.δ (M.pr always) (M.pay v always) ∧
    M.value v always = U

/-- The utilities that some contract delivers. -/
def promises (M : LongRun) : Set ℝ := {U | ∃ v, M.Delivers U v}

/-- The least cost of delivering `U`; the book's value function is the expected discounted returns
minus this cost. -/
noncomputable def minCost (M : LongRun) (U : ℝ) : ℝ :=
  sInf ((fun v => M.cost v always) '' {v | M.Delivers U v})

/-- `v` delivers `U` at the least cost. -/
def IsLeastCost (M : LongRun) (U : ℝ) (v : Contract) : Prop :=
  M.Delivers U v ∧ ∀ w, M.Delivers U w → M.cost v always ≤ M.cost w always

variable {M : LongRun} {a b U : ℝ} {v w : Contract}

theorem IsLeastCost.cost_eq (h : M.IsLeastCost U v) : M.minCost U = M.cost v always :=
  IsLeast.csInf_eq ⟨⟨v, h.1, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact h.2 w hw⟩

/-- With bounded levels all utilities and costs are well defined, with uniform bounds. -/
theorem flow_pay_bounded (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) :
    ∃ A, ∀ v : Contract, (∀ k, (v k).InSet M.levels) → ∀ e k,
      |M.flow v e k| ≤ A ∧ |M.pay v e k| ≤ A := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hL ▸ hh)
  have hmix : ∀ {q x y D : ℝ}, 0 ≤ q ∧ q ≤ 1 → |x| ≤ D → |y| ≤ D → |q * x + (1 - q) * y| ≤ D := by
    intro q x y D hq hx hy
    have a1 := abs_le.1 hx
    have a2 := abs_le.1 hy
    have := mul_le_mul_of_nonneg_left a1.1 hq.1
    have := mul_le_mul_of_nonneg_left a1.2 hq.1
    have := mul_le_mul_of_nonneg_left a2.1 (sub_nonneg.2 hq.2)
    have := mul_le_mul_of_nonneg_left a2.2 (sub_nonneg.2 hq.2)
    rw [abs_le]; constructor <;> linarith
  refine ⟨max (max |a| |b| + M.B.psi) C, fun v hv e k => ⟨?_, ?_⟩⟩
  · have hv' := hv k
    rw [hL] at hv'
    have k1 := hmix (M.pr_isProb e k) (abs_le_max_abs_abs hv'.1.1 hv'.1.2)
      (abs_le_max_abs_abs hv'.2.1 hv'.2.2)
    refine le_trans ?_ (le_max_left _ _)
    refine (abs_sub _ _).trans (add_le_add k1 ?_)
    have := M.B.psi_pos
    cases e k <;> simp [Binary.disutility, abs_of_pos this, this.le]
  · have hv' := hv k
    rw [hL] at hv'
    exact (hmix (M.pr_isProb e k) (hC _ hv'.1) (hC _ hv'.2)).trans (le_max_right _ _)

theorem abs_flow (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (hv : ∀ k, (v k).InSet M.levels) (e : Effort) :
    Abs M.δ (M.pr e) (M.flow v e) ∧ Abs M.δ (M.pr e) (M.pay v e) := by
  obtain ⟨A, hA⟩ := flow_pay_bounded hL hh
  exact ⟨abs_of_linear (b := 0) M.δ_pos.le M.δ_lt_one (pr_isProb e) fun k => by
      rw [zero_mul, add_zero]; exact (hA v hv e k).1,
    abs_of_linear (b := 0) M.δ_pos.le M.δ_lt_one (pr_isProb e) fun k => by
      rw [zero_mul, add_zero]; exact (hA v hv e k).2⟩

/-- **Existence of an optimal contract** (Laffont-Martimort, footnote 12): with a compact interval
of levels, every possible promise is delivered at a least cost. -/
theorem exists_least (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (hU : U ∈ M.promises) : ∃ v, M.IsLeastCost U v := by
  let toC : (List Bool → ℝ × ℝ) → Contract := fun f k => ⟨(f k).1, (f k).2⟩
  let K : Set (List Bool → ℝ × ℝ) := Set.pi Set.univ fun _ => M.levels ×ˢ M.levels
  have hKc : IsCompact K := by
    refine isCompact_univ_pi fun _ => ?_
    rw [hL]; exact isCompact_Icc.prod isCompact_Icc
  have hKi : ∀ f, f ∈ K ↔ ∀ k, (toC f k).InSet M.levels := fun f =>
    ⟨fun h k => h k (Set.mem_univ k), fun h k _ => h k⟩
  obtain ⟨A, hA⟩ := flow_pay_bounded hL hh
  have c1 : ∀ k : List Bool, Continuous fun f : List Bool → ℝ × ℝ => (f k).1 := fun k =>
    continuous_fst.comp (continuous_apply k)
  have c2 : ∀ k : List Bool, Continuous fun f : List Bool → ℝ × ℝ => (f k).2 := fun k =>
    continuous_snd.comp (continuous_apply k)
  have hval : ∀ e, ContinuousOn (fun f => M.value (toC f) e) K := fun e =>
    disc_continuousOn (F := fun f => M.flow (toC f) e) M.δ_pos.le M.δ_lt_one (pr_isProb e)
      (fun k => (((continuous_const.mul (c1 k)).add (continuous_const.mul (c2 k))).sub
        continuous_const).continuousOn) fun f hf k => (hA _ ((hKi f).1 hf) e k).1
  have hcost : ContinuousOn (fun f => M.cost (toC f) always) K :=
    disc_continuousOn (F := fun f => M.pay (toC f) always) M.δ_pos.le M.δ_lt_one (pr_isProb _)
      (fun k => (continuousOn_const.mul (hh.comp (c1 k).continuousOn fun f hf =>
        ((hKi f).1 hf k).1)).add (continuousOn_const.mul (hh.comp (c2 k).continuousOn fun f hf =>
          ((hKi f).1 hf k).2))) fun f hf k => (hA _ ((hKi f).1 hf) always k).2
  let T : Set (List Bool → ℝ × ℝ) := (⋂ e, {f ∈ K | M.value (toC f) e ≤ M.value (toC f) always}) ∩
    {f ∈ K | M.value (toC f) always = U}
  have hTcl : IsClosed T := by
    refine (isClosed_iInter fun e => hKc.isClosed.isClosed_le (hval e) (hval always)).inter ?_
    exact (hval always).preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton
  have hT : IsCompact T := hKc.of_isClosed_subset hTcl fun f hf => hf.2.1
  have hTi : ∀ f, f ∈ T ↔ M.Delivers U (toC f) := by
    intro f
    constructor
    · intro hf
      have hl := (hKi f).1 hf.2.1
      exact ⟨hl, ⟨(abs_flow hL hh hl _).1, fun e _ => (Set.mem_iInter.1 hf.1 e).2⟩,
        (abs_flow hL hh hl _).2, hf.2.2⟩
    · intro hf
      have hK := (hKi f).2 hf.1
      exact ⟨Set.mem_iInter.2 fun e => ⟨hK, hf.2.1.2 e (abs_flow hL hh hf.1 e).1⟩, hK, hf.2.2.2⟩
  obtain ⟨v0, hv0⟩ := hU
  have hne : T.Nonempty := ⟨fun k => ((v0 k).hi, (v0 k).lo), (hTi _).2 hv0⟩
  obtain ⟨f, hf, hmin⟩ := hT.exists_isMinOn hne (hcost.mono fun f hf => hf.2.1)
  exact ⟨toC f, (hTi f).1 hf, fun w hw =>
    hmin (a := fun k => ((w k).hi, (w k).lo)) ((hTi _).2 hw)⟩

/-- Joining first levels and two contracts that respect the incentive constraint (8.57). -/
theorem delivers_glue {x : Pair} {YH YL : ℝ} (hx : x.InSet M.levels)
    (hic : M.B.psi / M.B.dp ≤ (x.hi + M.δ * YH) - (x.lo + M.δ * YL)) (h1 : M.Delivers YH v)
    (h2 : M.Delivers YL w) : M.Delivers (M.choiceValue x YH YL) (glue x v w) ∧
      M.cost (glue x v w) always = (x.map M.h).mean M.B.p1 +
        M.δ * (M.B.p1 * M.cost v always + (1 - M.B.p1) * M.cost w always) := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  have hg : glue true always always = always := by
    funext k; rcases k with _ | ⟨_ | _, k⟩ <;> rfl
  have hd := M.B.dp_pos
  rw [div_le_iff₀ hd] at hic
  obtain ⟨c1, c2⟩ := implements_glue (M := M) (x := x) (b := true) a2 b2 (fun b' => by
    rw [a4, b4]
    cases b' <;> simp only [Binary.prob, Binary.disutility, Bool.false_eq_true, ↓reduceIte,
      Pair.mean, le_refl]
    simp only [Binary.dp] at hic
    linarith)
  obtain ⟨d1, -⟩ := profit_glue (M := M) (x := x) (b := true) a3 b3 ⟨0, 0⟩
  rw [hg] at c1 c2 d1
  refine ⟨⟨fun k => ?_, c1, d1, ?_⟩, (cost_always d1).2.2⟩
  · rcases k with _ | ⟨_ | _, k⟩
    · exact hx
    · exact b1 k
    · exact a1 k
  · rw [c2, a4, b4]
    simp only [Binary.prob, Binary.disutility, ↓reduceIte, Pair.mean, choiceValue]; ring

/-- The continuation of a contract that delivers `U` delivers the utility that it promises. -/
theorem Delivers.next (h : M.Delivers U v) (c : Bool) :
    M.Delivers (M.promised v [c]) (after c v) := by
  refine ⟨fun k => h.1 _, h.2.1.next c, ?_, rfl⟩
  have := cost_always h.2.2.1
  cases c
  · exact this.2.1
  · exact this.1

theorem Delivers.choice (h : M.Delivers U v) :
    M.Choice M.promises (v []) (M.promised v [true]) (M.promised v [false]) ∧
      M.choiceValue (v []) (M.promised v [true]) (M.promised v [false]) = U := by
  refine ⟨⟨h.1 [], ⟨⟨_, h.next true⟩, ⟨_, h.next false⟩⟩, equation_8_57 h.2.1 []⟩, ?_⟩
  rw [← h.2.2.2]
  exact (promised_eq h.2.1.1 []).symm

/-- **The dynamic program** (8.57)-(8.58) (Laffont-Martimort, p. 314), first half: the least cost of
a promise is at most the cost of every choice of current levels and promises that satisfies (8.57).
-/
theorem minCost_bellman (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) :
    M.BellmanBound M.promises M.minCost := by
  rintro x YH YL ⟨hx, ⟨h1, h2⟩, hic⟩
  obtain ⟨v, hv⟩ := exists_least hL hh h1
  obtain ⟨w, hw⟩ := exists_least hL hh h2
  obtain ⟨hd, hc⟩ := delivers_glue hx hic hv.1 hw.1
  obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, hd⟩
  refine ⟨⟨_, hd⟩, ?_⟩
  rw [hz.cost_eq]
  refine (hz.2 _ hd).trans (le_of_eq ?_)
  rw [hc, choiceCost, hv.cost_eq, hw.cost_eq]

/-- **The dynamic program**, second half: an optimal contract attains the least cost with its first
levels and promises, and its continuations deliver their promises at the least cost. -/
theorem minCost_attains (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (h : M.IsLeastCost U v) :
    M.Attains M.promises M.minCost U (v []) (M.promised v [true]) (M.promised v [false]) ∧
      ∀ c, M.IsLeastCost (M.promised v [c]) (after c v) := by
  obtain ⟨k1, k2⟩ := h.1.choice
  have hb := (minCost_bellman hL hh _ _ _ k1).2
  rw [k2] at hb
  obtain ⟨z1, hz1⟩ := exists_least hL hh k1.2.1.1
  obtain ⟨z2, hz2⟩ := exists_least hL hh k1.2.1.2
  have c1 := hz1.2 _ (h.1.next true)
  have c2 := hz2.2 _ (h.1.next false)
  have hc := (cost_always h.1.2.2.1).2.2
  have hp := mul_pos M.δ_pos M.B.p1_pos
  have hq := mul_pos M.δ_pos (sub_pos.2 M.B.p1_lt_one)
  have m1 := mul_le_mul_of_nonneg_left c1 hp.le
  have m2 := mul_le_mul_of_nonneg_left c2 hq.le
  rw [h.cost_eq, choiceCost, hz1.cost_eq, hz2.cost_eq] at hb
  refine ⟨⟨k1, k2, ?_⟩, fun c => ?_⟩
  · rw [h.cost_eq, choiceCost, hz1.cost_eq, hz2.cost_eq]
    linarith
  · refine ⟨h.1.next c, fun w hw => ?_⟩
    cases c
    · refine le_trans (le_of_mul_le_mul_left ?_ hq) (hz2.2 w hw)
      linarith
    · refine le_trans (le_of_mul_le_mul_left ?_ hp) (hz1.2 w hw)
      linarith

/-- The mixture of two contracts, level by level. -/
def mix (s t : ℝ) (v w : Contract) : Contract := fun k =>
  ⟨s * (v k).hi + t * (w k).hi, s * (v k).lo + t * (w k).lo⟩

/-- A mixture of contracts delivers the mixture of the promises, at a cost not above the mixture of
the costs, and strictly below it if `h` is strictly convex and the contracts differ. -/
theorem delivers_mix (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) {U1 U2 s t : ℝ}
    (h1 : M.Delivers U1 v) (h2 : M.Delivers U2 w) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    M.Delivers (s * U1 + t * U2) (mix s t v w) ∧
      M.cost (mix s t v w) always ≤ s * M.cost v always + t * M.cost w always ∧
      (StrictConvexOn ℝ M.levels M.h → 0 < s → 0 < t → v ≠ w →
        M.cost (mix s t v w) always < s * M.cost v always + t * M.cost w always) := by
  have hl : ∀ k, (mix s t v w k).InSet M.levels := fun k =>
    ⟨M.h_convex.1 (h1.1 k).1 (h2.1 k).1 hs ht hst, M.h_convex.1 (h1.1 k).2 (h2.1 k).2 hs ht hst⟩
  have hδ := M.δ_pos.le
  have hval : ∀ e, M.value (mix s t v w) e = s * M.value v e + t * M.value w e := by
    intro e
    have f1 := (abs_flow hL hh h1.1 e).1
    have f2 := (abs_flow hL hh h2.1 e).1
    unfold value
    rw [← disc_const_mul, ← disc_const_mul,
      ← disc_add hδ (pr_isProb e) (f1.const_mul s) (f2.const_mul t)]
    congr 1
    funext k
    have ht' : t = 1 - s := by linarith
    simp only [flow, mix, Pair.mean, ht']; ring
  have hd : M.Delivers (s * U1 + t * U2) (mix s t v w) := by
    refine ⟨hl, ⟨(abs_flow hL hh hl _).1, fun e _ => ?_⟩, (abs_flow hL hh hl _).2, ?_⟩
    · rw [hval, hval]
      exact add_le_add (mul_le_mul_of_nonneg_left (h1.2.1.2 e (abs_flow hL hh h1.1 e).1) hs)
        (mul_le_mul_of_nonneg_left (h2.2.1.2 e (abs_flow hL hh h2.1 e).1) ht)
    · rw [hval, h1.2.2.2, h2.2.2.2]
  have hp := M.B.p1_pos
  have hq := sub_pos.2 M.B.p1_lt_one
  -- the difference of the payments, period by period
  let g : List Bool → ℝ := fun k => (s * M.pay v always k + t * M.pay w always k) -
    M.pay (mix s t v w) always k
  have hsum := (h1.2.2.1.const_mul s).add hδ (pr_isProb _) (h2.2.2.1.const_mul t)
  have hgA : Abs M.δ (M.pr always) g := hsum.sub hδ (pr_isProb _) hd.2.2.1
  have hgv : disc M.δ (M.pr always) g = s * M.cost v always + t * M.cost w always -
      M.cost (mix s t v w) always := by
    have := disc_sub hδ (pr_isProb _) hsum hd.2.2.1
    rw [disc_add hδ (pr_isProb _) (h1.2.2.1.const_mul s) (h2.2.2.1.const_mul t), disc_const_mul,
      disc_const_mul] at this
    exact this
  have hge : ∀ k, g k = M.B.p1 * (s * M.h (v k).hi + t * M.h (w k).hi -
        M.h (s * (v k).hi + t * (w k).hi)) +
      (1 - M.B.p1) * (s * M.h (v k).lo + t * M.h (w k).lo - M.h (s * (v k).lo + t * (w k).lo)) := by
    intro k
    simp only [g, pay_always, mix, Pair.mean, Pair.map]; ring
  have hcv : ∀ {y z}, y ∈ M.levels → z ∈ M.levels →
      0 ≤ s * M.h y + t * M.h z - M.h (s * y + t * z) := fun hy hz =>
    sub_nonneg.2 (M.h_convex.2 hy hz hs ht hst)
  have hgn : ∀ k, 0 ≤ g k := fun k => by
    rw [hge]
    exact add_nonneg (mul_nonneg hp.le (hcv (h1.1 k).1 (h2.1 k).1))
      (mul_nonneg hq.le (hcv (h1.1 k).2 (h2.1 k).2))
  refine ⟨hd, ?_, fun hsc hs' ht' hne => ?_⟩
  · have := disc_nonneg hδ (pr_isProb (M := M) always) hgn
    linarith
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hcs : ∀ {y z}, y ∈ M.levels → z ∈ M.levels → y ≠ z →
        0 < s * M.h y + t * M.h z - M.h (s * y + t * z) := fun hy hz hyz =>
      sub_pos.2 (hsc.2 hy hz hyz hs' ht' hst)
    have hpos : 0 < g k := by
      rw [hge]
      by_cases h3 : (v k).hi = (w k).hi
      · have h4 : (v k).lo ≠ (w k).lo := fun h4 => hk (Pair.ext h3 h4)
        exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (hcv (h1.1 k).1 (h2.1 k).1))
          (mul_pos hq (hcs (h1.1 k).2 (h2.1 k).2 h4))
      · exact add_pos_of_pos_of_nonneg (mul_pos hp (hcs (h1.1 k).1 (h2.1 k).1 h3))
          (mul_nonneg hq.le (hcv (h1.1 k).2 (h2.1 k).2))
    have := disc_pos M.δ_pos k pr_always_mem hgA hgn hpos
    linarith

/-- **The value function is concave** (Laffont-Martimort, p. 315: "using that `V` is concave"): the
set of possible promises is convex, the least cost is convex, and strictly convex when `h` is. -/
theorem claim_8_value_concave (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels) :
    ConvexOn ℝ M.promises M.minCost ∧
      (StrictConvexOn ℝ M.levels M.h → StrictConvexOn ℝ M.promises M.minCost) := by
  have hconv : Convex ℝ M.promises := by
    rintro x ⟨v, hv⟩ y ⟨w, hw⟩ s t hs ht hst
    exact ⟨_, (delivers_mix hL hh hv hw hs ht hst).1⟩
  refine ⟨⟨hconv, fun x hx y hy s t hs ht hst => ?_⟩,
    fun hsc => ⟨hconv, fun x hx y hy hxy s t hs ht hst => ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_least hL hh hx
    obtain ⟨w, hw⟩ := exists_least hL hh hy
    obtain ⟨m1, m2, -⟩ := delivers_mix hL hh hv.1 hw.1 hs ht hst
    obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, m1⟩
    simp only [smul_eq_mul]
    rw [hz.cost_eq, hv.cost_eq, hw.cost_eq]
    exact (hz.2 _ m1).trans m2
  · obtain ⟨v, hv⟩ := exists_least hL hh hx
    obtain ⟨w, hw⟩ := exists_least hL hh hy
    obtain ⟨m1, -, m3⟩ := delivers_mix hL hh hv.1 hw.1 hs.le ht.le hst
    obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, m1⟩
    simp only [smul_eq_mul]
    rw [hz.cost_eq, hv.cost_eq, hw.cost_eq]
    refine (hz.2 _ m1).trans_lt (m3 hsc hs ht fun e => hxy ?_)
    rw [← hv.1.2.2.2, ← hw.1.2.2.2, e]

/-- **The Markov property** (Laffont-Martimort, p. 314 and p. 317: the promise "summarizes the whole
history"). The least-cost contract is unique, and after every history its continuation is the
least-cost contract for the utility promised there; so two histories with the same promise have the
same continuation. -/
theorem claim_8_markov_general (hL : M.levels = Set.Icc a b) (hh : StrictConvexOn ℝ M.levels M.h)
    (hc : ContinuousOn M.h M.levels) (h : M.IsLeastCost U v) :
    (∀ w, M.IsLeastCost U w → w = v) ∧ (∀ k, M.IsLeastCost (M.promised v k) (from' k v)) ∧
      ∀ j k, M.promised v j = M.promised v k → from' j v = from' k v := by
  have huniq : ∀ {U v w}, M.IsLeastCost U v → M.IsLeastCost U w → w = v := by
    intro U v w h1 h2
    by_contra hne
    obtain ⟨m1, -, m3⟩ := delivers_mix hL hc h2.1 h1.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have m4 := m3 hh (by norm_num) (by norm_num) hne
    rw [show 1 / 2 * U + 1 / 2 * U = U by ring] at m1
    have := h1.2 _ m1
    have := h2.2 _ m1
    linarith
  have hlater : ∀ (k : List Bool) {U v}, M.IsLeastCost U v →
      M.IsLeastCost (M.promised v k) (from' k v) := by
    intro k
    induction k with
    | nil =>
      intro U v hv
      have e : M.promised v [] = U := hv.1.2.2.2
      rw [e]; exact hv
    | cons c k ih => intro U v hv; exact ih ((minCost_attains hL hc hv).2 c)
  refine ⟨fun w hw => huniq h hw, fun k => hlater k h, fun j k hjk => ?_⟩
  have h1 := hlater j h
  rw [hjk] at h1
  exact huniq (hlater k h) h1

/-- **(8.59)-(8.66) for the true value function** (Laffont-Martimort, pp. 314-315). The levels form
a compact interval and `h` is continuous, strictly convex and differentiable. If the least-cost
contract `v` for `U` has interior levels in the first period and after each first output, then the
least cost is differentiable at the three promises and all the conditions of `equation_8_59_8_66`
hold; in particular the marginal value is a martingale, the incentive constraint binds, and success
is rewarded both now and in the future. -/
theorem equation_8_59_8_66_general (hL : M.levels = Set.Icc a b)
    (hh : StrictConvexOn ℝ M.levels M.h) (hc : ContinuousOn M.h M.levels) {dh : ℝ → ℝ}
    (hd : ∀ y ∈ interior M.levels, HasDerivAt M.h (dh y) y) (h : M.IsLeastCost U v)
    (i0 : (v []).InSet (interior M.levels)) (i1 : (v [true]).InSet (interior M.levels))
    (i2 : (v [false]).InSet (interior M.levels)) :
    let p := M.B.p1
    let lam := p * (1 - p) * (dh (v []).hi - dh (v []).lo)
    let mu := ((v []).map dh).mean p
    ∃ dH dL, (HasDerivAt M.minCost mu U ∧ HasDerivAt M.minCost dH (M.promised v [true]) ∧
        HasDerivAt M.minCost dL (M.promised v [false])) ∧
      (0 < lam ∧ ((∀ y ∈ interior M.levels, 0 < dh y) → 0 < mu)) ∧
      (p * dH = lam + p * mu ∧ (1 - p) * dL = -lam + (1 - p) * mu) ∧
      (p * dh (v []).hi = lam + p * mu ∧ (1 - p) * dh (v []).lo = -lam + (1 - p) * mu) ∧
      mu = p * dH + (1 - p) * dL ∧ lam = p * (1 - p) * (dH - dL) ∧
      ((v []).hi + M.δ * M.promised v [true]) - ((v []).lo + M.δ * M.promised v [false]) =
        M.B.psi / M.B.dp ∧ (v []).lo < (v []).hi ∧ M.promised v [false] < M.promised v [true] := by
  obtain ⟨h1, h2⟩ := minCost_attains hL hc h
  exact equation_8_59_8_66 hh hd ((claim_8_value_concave hL hc).2 hh) (minCost_bellman hL hc) h1 i0
    (minCost_attains hL hc (h2 true)).1 i1 (minCost_attains hL hc (h2 false)).1 i2

/-- **The participation constraint binds** (Laffont-Martimort, p. 314). If the least cost increases
at `U`, which is `μ > 0` in the conditions above, the principal's problem with the promise "at least
`U`" has as solutions exactly the least-cost contracts that give `U`. -/
theorem claim_8_participation_binds (hL : M.levels = Set.Icc a b) (hh : ContinuousOn M.h M.levels)
    (hU : U ∈ M.promises) {d : ℝ} (hd : HasDerivAt M.minCost d U) (hd0 : 0 < d) (S : Pair) :
    M.IsOptimal S U v ↔ M.IsLeastCost U v := by
  have hline := line_le (claim_8_value_concave hL hh).1 hU hd
  have hdel : ∀ {w}, M.Feasible U w always → M.Delivers (M.value w always) w := fun hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, rfl⟩
  have hlow : ∀ {w}, M.Feasible U w always →
      M.minCost U + d * (M.value w always - U) ≤ M.cost w always := by
    intro w hw
    obtain ⟨z, hz⟩ := exists_least hL hh ⟨_, hdel hw⟩
    have := hline _ ⟨_, hdel hw⟩
    rw [hz.cost_eq] at this
    exact this.trans (hz.2 _ (hdel hw))
  rw [isOptimal_iff_cost]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz⟩ := exists_least hL hh hU
    have k1 := h2 z ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2.ge⟩
    have k2 := hlow h1
    rw [hz.cost_eq] at k2
    have k3 : M.value v always = U := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) h1.2.2.2
      have := mul_pos hd0 (sub_pos.2 hlt)
      linarith
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, k3⟩, fun w hw => k1.trans (hz.2 w hw)⟩
  · intro h
    refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.ge⟩, fun w hw => ?_⟩
    have k1 := hlow hw
    rw [h.cost_eq] at k1
    have := mul_nonneg hd0.le (sub_nonneg.2 hw.2.2.2)
    linarith

/-- **An instance with compact levels.** For the quadratic cost on the levels `[-R, R]` with `R`
large, the promise zero is possible, and its least-cost contract has interior levels in the first
two periods: all hypotheses of `equation_8_59_8_66_general` hold. -/
theorem equation_8_59_8_66_instance (B : Binary) {r δ : ℝ} (hr : 0 < r) (h0 : 0 < δ) (h1 : δ < 1) :
    ∃ R, 0 < R ∧ ∃ hc : ConvexOn ℝ (Set.Icc (-R) R) (fun u : ℝ => u + r * u ^ 2 / 2),
      ∃ v, (longRun B (fun u : ℝ => u + r * u ^ 2 / 2) (Set.Icc (-R) R) hc δ h0
          h1).IsLeastCost 0 v ∧
        ∀ k ∈ [[], [true], [false]], (v k).InSet (interior (Set.Icc (-R) R)) := by
  set h : ℝ → ℝ := fun u => u + r * u ^ 2 / 2 with hh
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have h1' := sub_pos.2 h1
  have hψ := B.psi_pos
  set x := B.binding 0 with hx
  have hm := lt_min hp hq
  set q := δ * min B.p1 (1 - B.p1) * min B.p1 (1 - B.p1) with hqdef
  have hq0 : 0 < q := mul_pos (mul_pos h0 hm) hm
  -- `h + 1/(2r) ≥ 0`, and a bound on `h` bounds the level
  have hlow : ∀ u, 0 ≤ h u + 1 / (2 * r) := by
    intro u
    have e : h u + 1 / (2 * r) = r / 2 * (u + 1 / r) ^ 2 := by rw [hh]; field_simp; ring
    rw [e]; positivity
  set c0 := (x.map h).mean B.p1 / (1 - δ) + 1 / (2 * r) / (1 - δ) with hc0
  have hc0' : 0 ≤ c0 := by
    rw [hc0, ← add_div]
    refine div_nonneg ?_ h1'.le
    have k1 := mul_nonneg hp.le (hlow x.hi)
    have k2 := mul_nonneg hq.le (hlow x.lo)
    simp only [Pair.mean, Pair.map]; linarith
  set R := 1 + |x.hi| + |x.lo| + 1 / r + 1 + 2 / r * (c0 / q) with hR
  have hcq : 0 ≤ 2 / r * (c0 / q) := by positivity
  have hr' : 0 < 1 / r := by positivity
  have hR0 : 0 < R := by have := abs_nonneg x.hi; have := abs_nonneg x.lo; linarith
  have hc : ConvexOn ℝ (Set.Icc (-R) R) h := (quad_convex hr).subset (Set.subset_univ _)
    (convex_Icc _ _)
  set M := longRun B h (Set.Icc (-R) R) hc δ h0 h1 with hM
  have hcont : ContinuousOn M.h M.levels := by
    have : Continuous h := by rw [hh]; fun_prop
    exact this.continuousOn
  have hlx : ∀ k : List Bool, ((fun _ => x : Contract) k).InSet M.levels := fun _ => by
    have a1 := abs_le.1 (le_refl |x.hi|)
    have a2 := abs_le.1 (le_refl |x.lo|)
    have := abs_nonneg x.hi
    have := abs_nonneg x.lo
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsp : x.hi - x.lo = B.psi / B.dp := by rw [hx]; simp only [Binary.binding]; ring
  have hmean : B.p1 * x.hi + (1 - B.p1) * x.lo = B.psi := by
    rw [hx]; simp only [Binary.binding]; ring
  -- the static contract repeated delivers zero
  obtain ⟨i1, i2⟩ := implements_of_oneShot (M := M) (v := fun _ => x) (W := fun _ => 0)
    (abs_flow (a := -R) (b := R) rfl hcont hlx _).1
    (fun _ => by
      change (0 : ℝ) = B.p1 * (x.hi + δ * 0) + (1 - B.p1) * (x.lo + δ * 0) - B.psi
      linarith)
    (fun _ => by
      change B.psi / B.dp ≤ (x.hi + δ * 0) - (x.lo + δ * 0)
      linarith)
    (tendsto_of_linear (a := 0) (b := 0) fun _ => by simp)
  have hdx : M.Delivers 0 fun _ => x :=
    ⟨hlx, i1, (abs_flow (a := -R) (b := R) rfl hcont hlx _).2, i2⟩
  have hcx : M.cost (fun _ => x) always = (x.map h).mean B.p1 / (1 - δ) := by
    have e : M.pay (fun _ => x) always = fun _ => (x.map h).mean B.p1 := by
      funext k; exact pay_always _ k
    unfold cost
    rw [e]; exact disc_const h0.le h1 _ _
  obtain ⟨v, hv⟩ := exists_least (a := -R) (b := R) rfl hcont ⟨_, hdx⟩
  refine ⟨R, hR0, hc, v, hv, ?_⟩
  -- the nonnegative payments `pay + 1/(2r)`
  let g : List Bool → ℝ := fun k => M.pay v always k + 1 / (2 * r)
  have hpr := pr_isProb (M := M) always
  have hgA : Abs δ (M.pr always) g := hv.1.2.2.1.add h0.le hpr (abs_const h0.le h1 _ _)
  have hg : ∀ k, g k = B.p1 * (h (v k).hi + 1 / (2 * r)) +
      (1 - B.p1) * (h (v k).lo + 1 / (2 * r)) := by
    intro k
    have e : M.pay v always k = ((v k).map h).mean B.p1 := pay_always _ k
    simp only [g, e, Pair.mean, Pair.map]; ring
  have hgn : ∀ k, 0 ≤ g k := fun k => by
    rw [hg]; exact add_nonneg (mul_nonneg hp.le (hlow _)) (mul_nonneg hq.le (hlow _))
  have htot : disc δ (M.pr always) g ≤ c0 := by
    have e : disc δ (M.pr always) g = M.cost v always + 1 / (2 * r) / (1 - δ) :=
      (disc_add h0.le hpr hv.1.2.2.1 (abs_const h0.le h1 _ _)).trans
        (congrArg (M.cost v always + ·) (disc_const h0.le h1 _ _))
    have := hv.2 _ hdx
    rw [e, hc0, ← hcx]; linarith
  have hpv : M.pr always [] = B.p1 := congrFun pr_always []
  -- each of the first three payments is bounded
  have hprm := pr_always_mem (M := M) []
  have hA1 := hgA.after_true h0 hpr hprm.1
  have hA2 := hgA.after_false h0 hpr hprm.2
  have e0 := disc_succ h0 hpr hgA
  have e1 := disc_succ h0 (hpr.after true) hA1
  have e2 := disc_succ h0 (hpr.after false) hA2
  have t1 : g [true] ≤ disc δ (after true (M.pr always)) (after true g) := by
    rw [e1]
    have k1 := disc_nonneg h0.le ((hpr.after true).after true)
      (f := after true (after true g)) fun j => hgn _
    have k2 := disc_nonneg h0.le ((hpr.after true).after false)
      (f := after false (after true g)) fun j => hgn _
    exact le_add_of_nonneg_right (mul_nonneg h0.le (add_nonneg (mul_nonneg (hpr [true]).1 k1)
      (mul_nonneg (sub_nonneg.2 (hpr [true]).2) k2)))
  have t2 : g [false] ≤ disc δ (after false (M.pr always)) (after false g) := by
    rw [e2]
    have k1 := disc_nonneg h0.le ((hpr.after false).after true)
      (f := after true (after false g)) fun j => hgn _
    have k2 := disc_nonneg h0.le ((hpr.after false).after false)
      (f := after false (after false g)) fun j => hgn _
    exact le_add_of_nonneg_right (mul_nonneg h0.le (add_nonneg (mul_nonneg (hpr [false]).1 k1)
      (mul_nonneg (sub_nonneg.2 (hpr [false]).2) k2)))
  rw [hpv] at e0
  have hδp := mul_pos h0 hp
  have hδq := mul_pos h0 hq
  have s1 := mul_le_mul_of_nonneg_left t1 hδp.le
  have s2 := mul_le_mul_of_nonneg_left t2 hδq.le
  have n0 := hgn []
  have n1 := mul_nonneg hδp.le (hgn [true])
  have n2 := mul_nonneg hδq.le (hgn [false])
  have bound : ∀ k ∈ [[], [true], [false]], δ * min B.p1 (1 - B.p1) * g k ≤ c0 := by
    have m1 := min_le_left B.p1 (1 - B.p1)
    have m2 := min_le_right B.p1 (1 - B.p1)
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · have k1 : δ * min B.p1 (1 - B.p1) ≤ 1 :=
        (mul_le_mul h1.le (m1.trans B.p1_lt_one.le) hm.le zero_le_one).trans_eq (one_mul 1)
      have := mul_le_mul_of_nonneg_right k1 n0
      linarith
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m1 h0.le) (hgn [true])
      linarith
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m2 h0.le) (hgn [false])
      linarith
  have hlevel : ∀ {u}, q * (h u + 1 / (2 * r)) ≤ c0 → u ∈ interior (Set.Icc (-R) R) := by
    intro u hu
    have e : h u + 1 / (2 * r) = r / 2 * (u + 1 / r) ^ 2 := by rw [hh]; field_simp; ring
    rw [e, mul_comm, ← le_div_iff₀ hq0] at hu
    have k1 : (u + 1 / r) ^ 2 ≤ 2 / r * (c0 / q) := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / r)
      have e2 : 2 / r * (r / 2 * (u + 1 / r) ^ 2) = (u + 1 / r) ^ 2 := by field_simp
      rwa [e2] at this
    have k2 : |u + 1 / r| ≤ 1 + 2 / r * (c0 / q) := by
      have := sq_nonneg (|u + 1 / r| - 1)
      rw [← sq_abs] at k1
      have := abs_nonneg (u + 1 / r)
      nlinarith
    have k3 := abs_le.1 k2
    have := abs_nonneg x.hi
    have := abs_nonneg x.lo
    rw [interior_Icc]
    constructor <;> linarith
  intro k hk
  have hb := bound k hk
  have k1 := mul_nonneg hp.le (hlow (v k).hi)
  have k2 := mul_nonneg hq.le (hlow (v k).lo)
  have hm0 : 0 ≤ δ * min B.p1 (1 - B.p1) := mul_nonneg h0.le hm.le
  rw [hg] at hb
  constructor <;> refine hlevel (le_trans ?_ hb) <;> rw [hqdef, mul_assoc] <;>
    refine mul_le_mul_of_nonneg_left ?_ hm0
  · have := mul_le_mul_of_nonneg_right (min_le_left B.p1 (1 - B.p1)) (hlow (v k).hi)
    linarith
  · have := mul_le_mul_of_nonneg_right (min_le_right B.p1 (1 - B.p1)) (hlow (v k).lo)
    linarith

end LongRun

end Incentives.FullCommitment

set_option linter.style.longLine false
#print axioms Incentives.FullCommitment.DynModel
#print axioms Incentives.FullCommitment.DynModel.mk
#print axioms Incentives.FullCommitment.DynModel.M
#print axioms Incentives.FullCommitment.DynModel.δ
#print axioms Incentives.FullCommitment.DynModel.p
#print axioms Incentives.FullCommitment.DynModel.δ_pos
#print axioms Incentives.FullCommitment.DynModel.p_nonneg
#print axioms Incentives.FullCommitment.DynModel.p_le_one
#print axioms Incentives.FullCommitment.Mechanism
#print axioms Incentives.FullCommitment.Mechanism.mk
#print axioms Incentives.FullCommitment.Mechanism.t1
#print axioms Incentives.FullCommitment.Mechanism.q1
#print axioms Incentives.FullCommitment.Mechanism.t2
#print axioms Incentives.FullCommitment.Mechanism.q2
#print axioms Incentives.FullCommitment.Play
#print axioms Incentives.FullCommitment.Play.mk
#print axioms Incentives.FullCommitment.Play.first
#print axioms Incentives.FullCommitment.Play.second
#print axioms Incentives.FullCommitment.Mechanism.Nonneg
#print axioms Incentives.FullCommitment.DynModel.cost
#print axioms Incentives.FullCommitment.DynModel.prob1
#print axioms Incentives.FullCommitment.DynModel.prob2
#print axioms Incentives.FullCommitment.DynModel.pay1
#print axioms Incentives.FullCommitment.DynModel.pay2
#print axioms Incentives.FullCommitment.DynModel.cont
#print axioms Incentives.FullCommitment.DynModel.utility
#print axioms Incentives.FullCommitment.DynModel.Equilibrium
#print axioms Incentives.FullCommitment.DynModel.Interim
#print axioms Incentives.FullCommitment.DynModel.EveryPeriod
#print axioms Incentives.FullCommitment.DynModel.RiskAverseEquilibrium
#print axioms Incentives.FullCommitment.DynModel.Equilibrium.riskAverse
#print axioms Incentives.FullCommitment.DynModel.profit
#print axioms Incentives.FullCommitment.DynModel.out1
#print axioms Incentives.FullCommitment.DynModel.out2
#print axioms Incentives.FullCommitment.DynModel.truth
#print axioms Incentives.FullCommitment.DynModel.direct
#print axioms Incentives.FullCommitment.DynModel.claim_8_revelation
#print axioms Incentives.FullCommitment.DynModel.equilibrium_of_truth
#print axioms Incentives.FullCommitment.DynModel.loss
#print axioms Incentives.FullCommitment.DynModel.loss_nonneg
#print axioms Incentives.FullCommitment.DynModel.loss_eq_zero
#print axioms Incentives.FullCommitment.perfect
#print axioms Incentives.FullCommitment.DynModel.perfect_cost_true
#print axioms Incentives.FullCommitment.DynModel.perfect_cost_false
#print axioms Incentives.FullCommitment.DynModel.perfect_M
#print axioms Incentives.FullCommitment.DynModel.perfect_δ
#print axioms Incentives.FullCommitment.DynModel.perfect_p_true
#print axioms Incentives.FullCommitment.DynModel.perfect_p_false
#print axioms Incentives.FullCommitment.DynModel.perfect_utility
#print axioms Incentives.FullCommitment.DynModel.equation_8_1_8_2
#print axioms Incentives.FullCommitment.DynModel.value81
#print axioms Incentives.FullCommitment.DynModel.value81_eq
#print axioms Incentives.FullCommitment.DynModel.perfect_profit
#print axioms Incentives.FullCommitment.DynModel.proposition_8_1
#print axioms Incentives.FullCommitment.DynModel.repeated
#print axioms Incentives.FullCommitment.DynModel.repeated_nonneg
#print axioms Incentives.FullCommitment.DynModel.repeated_optimal
#print axioms Incentives.FullCommitment.DynModel.proposition_8_1_attained
#print axioms Incentives.FullCommitment.DynModel.equation_8_5
#print axioms Incentives.FullCommitment.DynModel.tariff
#print axioms Incentives.FullCommitment.DynModel.tariff_best
#print axioms Incentives.FullCommitment.DynModel.claim_8_repeated_tariff
#print axioms Incentives.FullCommitment.DynModel.claim_8_rent_timing
#print axioms Incentives.FullCommitment.DynModel.claim_8_remark_2
#print axioms Incentives.FullCommitment.DynModel.repeated_everyPeriod
#print axioms Incentives.FullCommitment.DynModel.claim_8_remark_2_attained
#print axioms Incentives.FullCommitment.DynModel.claim_8_remark_2_printed_false
#print axioms Incentives.FullCommitment.DynModel.claim_8_commitment
#print axioms Incentives.FullCommitment.DynModel.perfect_instance
#print axioms Incentives.FullCommitment.DynModel.cost_true
#print axioms Incentives.FullCommitment.DynModel.cost_false
#print axioms Incentives.FullCommitment.DynModel.valueIndep
#print axioms Incentives.FullCommitment.DynModel.independent_profit
#print axioms Incentives.FullCommitment.DynModel.weight_zero
#print axioms Incentives.FullCommitment.DynModel.claim_8_independent
#print axioms Incentives.FullCommitment.DynModel.sellSecond
#print axioms Incentives.FullCommitment.DynModel.claim_8_independent_attained
#print axioms Incentives.FullCommitment.DynModel.c2
#print axioms Incentives.FullCommitment.DynModel.q2D
#print axioms Incentives.FullCommitment.DynModel.θH_le_c2
#print axioms Incentives.FullCommitment.DynModel.q2D_spec
#print axioms Incentives.FullCommitment.DynModel.q2D_nonneg
#print axioms Incentives.FullCommitment.DynModel.q2D_le
#print axioms Incentives.FullCommitment.DynModel.value82
#print axioms Incentives.FullCommitment.DynModel.correlated_profit
#print axioms Incentives.FullCommitment.DynModel.mimic_utility
#print axioms Incentives.FullCommitment.DynModel.proposition_8_2
#print axioms Incentives.FullCommitment.DynModel.rent1
#print axioms Incentives.FullCommitment.DynModel.screen
#print axioms Incentives.FullCommitment.DynModel.RentCovers
#print axioms Incentives.FullCommitment.DynModel.rent1_nonneg_iff
#print axioms Incentives.FullCommitment.DynModel.screen_pay
#print axioms Incentives.FullCommitment.DynModel.screen_second
#print axioms Incentives.FullCommitment.DynModel.screen_nonneg
#print axioms Incentives.FullCommitment.DynModel.rent1_le
#print axioms Incentives.FullCommitment.DynModel.screen_optimal
#print axioms Incentives.FullCommitment.DynModel.proposition_8_2_attained
#print axioms Incentives.FullCommitment.DynModel.proposition_8_2_condition
#print axioms Incentives.FullCommitment.DynModel.footnote_8_6
#print axioms Incentives.FullCommitment.DynModel.claim_8_11_iff
#print axioms Incentives.FullCommitment.DynModel.claim_8_11_slack
#print axioms Incentives.FullCommitment.DynModel.claim_8_11_necessary
#print axioms Incentives.FullCommitment.DynModel.equation_8_14_8_15
#print axioms Incentives.FullCommitment.DynModel.equation_8_10_8_13
#print axioms Incentives.FullCommitment.DynModel.V2
#print axioms Incentives.FullCommitment.DynModel.equation_8_9
#print axioms Incentives.FullCommitment.DynModel.equation_8_16
#print axioms Incentives.FullCommitment.DynModel.equation_8_16_printed_false
#print axioms Incentives.FullCommitment.DynModel.claim_8_period2_rents
#print axioms Incentives.FullCommitment.DynModel.claim_8_average_marginal_surplus
#print axioms Incentives.FullCommitment.DynModel.claim_8_perfect_limit
#print axioms Incentives.FullCommitment.DynModel.neededRent
#print axioms Incentives.FullCommitment.DynModel.claim_8_relax
#print axioms Incentives.FullCommitment.DynModel.sqrtDyn
#print axioms Incentives.FullCommitment.DynModel.sqrtDyn_outputs
#print axioms Incentives.FullCommitment.DynModel.proposition_8_2_instance
#print axioms Incentives.FullCommitment.DynModel.claim_8_11_can_bind
#print axioms Incentives.FullCommitment.perPeriod
#print axioms Incentives.FullCommitment.PermanentFeasible
#print axioms Incentives.FullCommitment.footnote_8_3
#print axioms Incentives.FullCommitment.correlatedOutputs
#print axioms Incentives.FullCommitment.claim_8_correlated_outputs
#print axioms Incentives.FullCommitment.Long
#print axioms Incentives.FullCommitment.Long.mk
#print axioms Incentives.FullCommitment.Long.one
#print axioms Incentives.FullCommitment.Long.hi
#print axioms Incentives.FullCommitment.Long.lo
#print axioms Incentives.FullCommitment.Plan
#print axioms Incentives.FullCommitment.Plan.mk
#print axioms Incentives.FullCommitment.Plan.one
#print axioms Incentives.FullCommitment.Plan.hi
#print axioms Incentives.FullCommitment.Plan.lo
#print axioms Incentives.FullCommitment.Long.map
#print axioms Incentives.FullCommitment.Long.InSet
#print axioms Incentives.FullCommitment.Long.map_h_map_u
#print axioms Incentives.FullCommitment.Long.map_u_map_h
#print axioms Incentives.FullCommitment.Long.InSet.map_u
#print axioms Incentives.FullCommitment.Long.InSet.map_h
#print axioms Incentives.FullCommitment.Plan.high
#print axioms Incentives.FullCommitment.pdv
#print axioms Incentives.FullCommitment.effortCost
#print axioms Incentives.FullCommitment.agentValue
#print axioms Incentives.FullCommitment.IncentiveFeasible
#print axioms Incentives.FullCommitment.LevelFeasible
#print axioms Incentives.FullCommitment.profit
#print axioms Incentives.FullCommitment.IsOptimal
#print axioms Incentives.FullCommitment.IsLevelMin
#print axioms Incentives.FullCommitment.IncentiveFeasible.levels
#print axioms Incentives.FullCommitment.LevelFeasible.contract
#print axioms Incentives.FullCommitment.isOptimal_iff_level
#print axioms Incentives.FullCommitment.isOptimal_map_h
#print axioms Incentives.FullCommitment.promise
#print axioms Incentives.FullCommitment.agentValue_high
#print axioms Incentives.FullCommitment.equation_8_17_8_18
#print axioms Incentives.FullCommitment.levelFeasible_iff
#print axioms Incentives.FullCommitment.longTable
#print axioms Incentives.FullCommitment.Long.toFun
#print axioms Incentives.FullCommitment.Long.ofFun
#print axioms Incentives.FullCommitment.Long.ofFun_toFun
#print axioms Incentives.FullCommitment.Long.toFun_ofFun
#print axioms Incentives.FullCommitment.Long.toFun_map
#print axioms Incentives.FullCommitment.longTable_mean
#print axioms Incentives.FullCommitment.levelFeasible_iff_table
#print axioms Incentives.FullCommitment.isLevelMin_iff_table
#print axioms Incentives.FullCommitment.longTable_pos
#print axioms Incentives.FullCommitment.existsUnique_optimal
#print axioms Incentives.FullCommitment.isLevelMin_unique
#print axioms Incentives.FullCommitment.binding_available
#print axioms Incentives.FullCommitment.promise_binding
#print axioms Incentives.FullCommitment.PromiseFeasible
#print axioms Incentives.FullCommitment.promiseCost
#print axioms Incentives.FullCommitment.recursive
#print axioms Incentives.FullCommitment.recursive_cost
#print axioms Incentives.FullCommitment.recursive_feasible
#print axioms Incentives.FullCommitment.to_recursive
#print axioms Incentives.FullCommitment.claim_8_recursive
#print axioms Incentives.FullCommitment.claim_8_sequential
#print axioms Incentives.FullCommitment.equation_8_21_8_24
#print axioms Incentives.FullCommitment.marginalCost
#print axioms Incentives.FullCommitment.Long.shift
#print axioms Incentives.FullCommitment.costSlope
#print axioms Incentives.FullCommitment.hasDerivAt_h_line
#print axioms Incentives.FullCommitment.hasDerivAt_cost
#print axioms Incentives.FullCommitment.deriv_nonneg_of_right
#print axioms Incentives.FullCommitment.shift_zero
#print axioms Incentives.FullCommitment.foc_direction
#print axioms Incentives.FullCommitment.eventually_levels
#print axioms Incentives.FullCommitment.delayHi
#print axioms Incentives.FullCommitment.delayLo
#print axioms Incentives.FullCommitment.delayHi_feasible
#print axioms Incentives.FullCommitment.delayLo_feasible
#print axioms Incentives.FullCommitment.costSlope_delayHi
#print axioms Incentives.FullCommitment.costSlope_delayLo
#print axioms Incentives.FullCommitment.equation_8_36
#print axioms Incentives.FullCommitment.marginalCost_lt_iff
#print axioms Incentives.FullCommitment.marginalCost_pos
#print axioms Incentives.FullCommitment.footnote_8_7
#print axioms Incentives.FullCommitment.claim_8_memory
#print axioms Incentives.FullCommitment.binding_of_min
#print axioms Incentives.FullCommitment.claim_8_binding
#print axioms Incentives.FullCommitment.proposition_8_3
#print axioms Incentives.FullCommitment.proposition_8_3_univ
#print axioms Incentives.FullCommitment.equation_8_27_8_35
#print axioms Incentives.FullCommitment.claim_8_33_printed_false
#print axioms Incentives.FullCommitment.claim_8_covary
#print axioms Incentives.FullCommitment.payment_lower_bound
#print axioms Incentives.FullCommitment.claim_8_effort_valuable
#print axioms Incentives.FullCommitment.ExitPlan
#print axioms Incentives.FullCommitment.ExitPlan.mk
#print axioms Incentives.FullCommitment.ExitPlan.one
#print axioms Incentives.FullCommitment.ExitPlan.hi
#print axioms Incentives.FullCommitment.ExitPlan.lo
#print axioms Incentives.FullCommitment.stayValue
#print axioms Incentives.FullCommitment.exitValue
#print axioms Incentives.FullCommitment.ExitPlan.high
#print axioms Incentives.FullCommitment.RenegeFeasible
#print axioms Incentives.FullCommitment.IsRenegeMin
#print axioms Incentives.FullCommitment.exitValue_stay
#print axioms Incentives.FullCommitment.equation_8_43
#print axioms Incentives.FullCommitment.ExitFeasible
#print axioms Incentives.FullCommitment.IsExitOptimal
#print axioms Incentives.FullCommitment.exitFeasible_iff
#print axioms Incentives.FullCommitment.isExitOptimal_iff
#print axioms Incentives.FullCommitment.renege_recursive
#print axioms Incentives.FullCommitment.delay_promise
#print axioms Incentives.FullCommitment.renege_variations
#print axioms Incentives.FullCommitment.equation_8_46_8_49
#print axioms Incentives.FullCommitment.marginalCost_jensen
#print axioms Incentives.FullCommitment.no_nonneg_promise
#print axioms Incentives.FullCommitment.claim_8_reneging_violated
#print axioms Incentives.FullCommitment.claim_8_reneging_binds
#print axioms Incentives.FullCommitment.smoothed
#print axioms Incentives.FullCommitment.commitLevels
#print axioms Incentives.FullCommitment.renegeLevels
#print axioms Incentives.FullCommitment.sqDist
#print axioms Incentives.FullCommitment.smoothed_spec
#print axioms Incentives.FullCommitment.sqDist_spec
#print axioms Incentives.FullCommitment.commit_cost_identity
#print axioms Incentives.FullCommitment.renege_cost_identity
#print axioms Incentives.FullCommitment.commit_promises
#print axioms Incentives.FullCommitment.commit_feasible
#print axioms Incentives.FullCommitment.renege_feasible
#print axioms Incentives.FullCommitment.commit_isLevelMin
#print axioms Incentives.FullCommitment.renege_isMin
#print axioms Incentives.FullCommitment.equation_8_37_8_42
#print axioms Incentives.FullCommitment.claim_8_renege_formulas
#print axioms Incentives.FullCommitment.proposition_8_4
#print axioms Incentives.FullCommitment.quad_marginalCost
#print axioms Incentives.FullCommitment.quad_marginalCost_convex
#print axioms Incentives.FullCommitment.proposition_8_4_instance
#print axioms Incentives.FullCommitment.CanSave
#print axioms Incentives.FullCommitment.saveValue
#print axioms Incentives.FullCommitment.SavingPlan
#print axioms Incentives.FullCommitment.SavingPlan.mk
#print axioms Incentives.FullCommitment.SavingPlan.one
#print axioms Incentives.FullCommitment.SavingPlan.sHi
#print axioms Incentives.FullCommitment.SavingPlan.hi
#print axioms Incentives.FullCommitment.SavingPlan.sLo
#print axioms Incentives.FullCommitment.SavingPlan.lo
#print axioms Incentives.FullCommitment.SavingPlan.Possible
#print axioms Incentives.FullCommitment.savingValue
#print axioms Incentives.FullCommitment.BestReply
#print axioms Incentives.FullCommitment.SavingPlan.high
#print axioms Incentives.FullCommitment.SavingProof
#print axioms Incentives.FullCommitment.absorb
#print axioms Incentives.FullCommitment.saveValue_zero
#print axioms Incentives.FullCommitment.canSave_zero
#print axioms Incentives.FullCommitment.savingValue_noSaving
#print axioms Incentives.FullCommitment.du_anti
#print axioms Incentives.FullCommitment.saveValue_hasDerivAt
#print axioms Incentives.FullCommitment.exists_saving
#print axioms Incentives.FullCommitment.inv_jensen
#print axioms Incentives.FullCommitment.equation_8_51
#print axioms Incentives.FullCommitment.canSave_convex
#print axioms Incentives.FullCommitment.saveValue_concave
#print axioms Incentives.FullCommitment.equation_8_52
#print axioms Incentives.FullCommitment.absorb_canSave
#print axioms Incentives.FullCommitment.absorb_value
#print axioms Incentives.FullCommitment.equation_8_53_8_54
#print axioms Incentives.FullCommitment.savingProof_iff
#print axioms Incentives.FullCommitment.SavingProof.incentiveFeasible
#print axioms Incentives.FullCommitment.equation_8_55
#print axioms Incentives.FullCommitment.claim_8_double_deviation
#print axioms Incentives.FullCommitment.claim_8_slack
#print axioms Incentives.FullCommitment.claim_8_saving_not_sequential
#print axioms Incentives.FullCommitment.claim_8_saving_cost
#print axioms Incentives.FullCommitment.slackPair
#print axioms Incentives.FullCommitment.claim_8_slack_printed_false
#print axioms Incentives.FullCommitment.after
#print axioms Incentives.FullCommitment.from'
#print axioms Incentives.FullCommitment.glue
#print axioms Incentives.FullCommitment.expect
#print axioms Incentives.FullCommitment.IsProb
#print axioms Incentives.FullCommitment.disc
#print axioms Incentives.FullCommitment.Abs
#print axioms Incentives.FullCommitment.discN
#print axioms Incentives.FullCommitment.IsProb.after
#print axioms Incentives.FullCommitment.IsProb.from'
#print axioms Incentives.FullCommitment.expect_add
#print axioms Incentives.FullCommitment.expect_const_mul
#print axioms Incentives.FullCommitment.expect_const
#print axioms Incentives.FullCommitment.expect_sub
#print axioms Incentives.FullCommitment.expect_mono_length
#print axioms Incentives.FullCommitment.expect_mono
#print axioms Incentives.FullCommitment.expect_congr_length
#print axioms Incentives.FullCommitment.expect_nonneg
#print axioms Incentives.FullCommitment.abs_expect_le
#print axioms Incentives.FullCommitment.expect_succ_last
#print axioms Incentives.FullCommitment.abs_term_le
#print axioms Incentives.FullCommitment.Abs.summable
#print axioms Incentives.FullCommitment.Abs.mono
#print axioms Incentives.FullCommitment.Abs.add
#print axioms Incentives.FullCommitment.Abs.const_mul
#print axioms Incentives.FullCommitment.Abs.sub
#print axioms Incentives.FullCommitment.abs_const
#print axioms Incentives.FullCommitment.abs_of_linear
#print axioms Incentives.FullCommitment.abs_of_quadratic
#print axioms Incentives.FullCommitment.disc_add
#print axioms Incentives.FullCommitment.disc_const_mul
#print axioms Incentives.FullCommitment.disc_sub
#print axioms Incentives.FullCommitment.disc_const
#print axioms Incentives.FullCommitment.disc_mono
#print axioms Incentives.FullCommitment.disc_nonneg
#print axioms Incentives.FullCommitment.Abs.after_true
#print axioms Incentives.FullCommitment.Abs.after_false
#print axioms Incentives.FullCommitment.Abs.of_after
#print axioms Incentives.FullCommitment.disc_succ
#print axioms Incentives.FullCommitment.discN_succ
#print axioms Incentives.FullCommitment.Abs.tendsto_discN
#print axioms Incentives.FullCommitment.discN_add_le
#print axioms Incentives.FullCommitment.discN_add_eq
#print axioms Incentives.FullCommitment.disc_le_of_bellman
#print axioms Incentives.FullCommitment.disc_eq_of_bellman
#print axioms Incentives.FullCommitment.Abs.tendsto_zero
#print axioms Incentives.FullCommitment.Abs.from'
#print axioms Incentives.FullCommitment.disc_from'
#print axioms Incentives.FullCommitment.disc_tail
#print axioms Incentives.FullCommitment.disc_sq_le
#print axioms Incentives.FullCommitment.disc_tail_sq
#print axioms Incentives.FullCommitment.quad_tendsto
#print axioms Incentives.FullCommitment.LongRun
#print axioms Incentives.FullCommitment.LongRun.mk
#print axioms Incentives.FullCommitment.LongRun.B
#print axioms Incentives.FullCommitment.LongRun.δ
#print axioms Incentives.FullCommitment.LongRun.δ_pos
#print axioms Incentives.FullCommitment.LongRun.δ_lt_one
#print axioms Incentives.FullCommitment.LongRun.h
#print axioms Incentives.FullCommitment.LongRun.levels
#print axioms Incentives.FullCommitment.LongRun.h_convex
#print axioms Incentives.FullCommitment.LongRun.ofUtility
#print axioms Incentives.FullCommitment.Contract
#print axioms Incentives.FullCommitment.Effort
#print axioms Incentives.FullCommitment.always
#print axioms Incentives.FullCommitment.LongRun.pr
#print axioms Incentives.FullCommitment.LongRun.flow
#print axioms Incentives.FullCommitment.LongRun.pay
#print axioms Incentives.FullCommitment.LongRun.value
#print axioms Incentives.FullCommitment.LongRun.cost
#print axioms Incentives.FullCommitment.LongRun.profit
#print axioms Incentives.FullCommitment.LongRun.Implements
#print axioms Incentives.FullCommitment.LongRun.Feasible
#print axioms Incentives.FullCommitment.LongRun.IsOptimal
#print axioms Incentives.FullCommitment.LongRun.promised
#print axioms Incentives.FullCommitment.LongRun.pr_isProb
#print axioms Incentives.FullCommitment.LongRun.pr_always
#print axioms Incentives.FullCommitment.LongRun.pr_always_mem
#print axioms Incentives.FullCommitment.LongRun.flow_always
#print axioms Incentives.FullCommitment.LongRun.pay_always
#print axioms Incentives.FullCommitment.LongRun.one_sub_pos
#print axioms Incentives.FullCommitment.LongRun.profit_always
#print axioms Incentives.FullCommitment.LongRun.isOptimal_iff_cost
#print axioms Incentives.FullCommitment.LongRun.value_succ
#print axioms Incentives.FullCommitment.LongRun.cost_succ
#print axioms Incentives.FullCommitment.LongRun.after_always
#print axioms Incentives.FullCommitment.LongRun.from'_always
#print axioms Incentives.FullCommitment.LongRun.value_glue
#print axioms Incentives.FullCommitment.LongRun.value_always
#print axioms Incentives.FullCommitment.LongRun.cost_always
#print axioms Incentives.FullCommitment.LongRun.Implements.next
#print axioms Incentives.FullCommitment.LongRun.Implements.later
#print axioms Incentives.FullCommitment.LongRun.promised_eq
#print axioms Incentives.FullCommitment.LongRun.equation_8_57
#print axioms Incentives.FullCommitment.LongRun.implements_of_oneShot
#print axioms Incentives.FullCommitment.LongRun.tendsto_of_linear
#print axioms Incentives.FullCommitment.LongRun.equation_8_58
#print axioms Incentives.FullCommitment.LongRun.Feasible.later
#print axioms Incentives.FullCommitment.quad_convex
#print axioms Incentives.FullCommitment.quadRun
#print axioms Incentives.FullCommitment.optimalLevels
#print axioms Incentives.FullCommitment.shock
#print axioms Incentives.FullCommitment.walk
#print axioms Incentives.FullCommitment.optimalContract
#print axioms Incentives.FullCommitment.quadCost
#print axioms Incentives.FullCommitment.quad_bellman
#print axioms Incentives.FullCommitment.quad_abs_sq
#print axioms Incentives.FullCommitment.quad_transversality
#print axioms Incentives.FullCommitment.quad_cost_ge
#print axioms Incentives.FullCommitment.walk_append
#print axioms Incentives.FullCommitment.walk_snoc
#print axioms Incentives.FullCommitment.abs_shock_le
#print axioms Incentives.FullCommitment.abs_walk_le
#print axioms Incentives.FullCommitment.optimalLevels_spec
#print axioms Incentives.FullCommitment.optimalContract_spec
#print axioms Incentives.FullCommitment.quad_step
#print axioms Incentives.FullCommitment.quad_unique
#print axioms Incentives.FullCommitment.quadCost_mono
#print axioms Incentives.FullCommitment.equation_8_73
#print axioms Incentives.FullCommitment.claim_8_markov
#print axioms Incentives.FullCommitment.equation_8_73_printed_false
#print axioms Incentives.FullCommitment.equation_8_73_display_printed_false
#print axioms Incentives.FullCommitment.shock_mean
#print axioms Incentives.FullCommitment.marginalValue
#print axioms Incentives.FullCommitment.marginalValue_hasDerivAt
#print axioms Incentives.FullCommitment.equation_8_66_8_68
#print axioms Incentives.FullCommitment.claim_8_expected_promise
#print axioms Incentives.FullCommitment.walk_count
#print axioms Incentives.FullCommitment.claim_8_state_count
#print axioms Incentives.FullCommitment.figure_8_4
#print axioms Incentives.FullCommitment.claim_8_binomial
#print axioms Incentives.FullCommitment.claim_8_binomial_printed_false
#print axioms Incentives.FullCommitment.equation_8_75_8_76
#print axioms Incentives.FullCommitment.OutputProcess
#print axioms Incentives.FullCommitment.OutputProcess.mk
#print axioms Incentives.FullCommitment.OutputProcess.q
#print axioms Incentives.FullCommitment.OutputProcess.measurable
#print axioms Incentives.FullCommitment.OutputProcess.indep
#print axioms Incentives.FullCommitment.OutputProcess.high
#print axioms Incentives.FullCommitment.outputProcess_exists
#print axioms Incentives.FullCommitment.OutputProcess.hist
#print axioms Incentives.FullCommitment.OutputProcess.hist_succ
#print axioms Incentives.FullCommitment.OutputProcess.hist_factor
#print axioms Incentives.FullCommitment.OutputProcess.integrable_hist
#print axioms Incentives.FullCommitment.OutputProcess.integral_hist
#print axioms Incentives.FullCommitment.OutputProcess.walk_hist
#print axioms Incentives.FullCommitment.shockSd
#print axioms Incentives.FullCommitment.shockSd_pos
#print axioms Incentives.FullCommitment.claim_8_clt
#print axioms Incentives.FullCommitment.claim_8_transfers_printed_false
#print axioms Incentives.FullCommitment.longRun
#print axioms Incentives.FullCommitment.cost_ge_line
#print axioms Incentives.FullCommitment.claim_8_first_best
#print axioms Incentives.FullCommitment.fade
#print axioms Incentives.FullCommitment.fading
#print axioms Incentives.FullCommitment.fade_snoc
#print axioms Incentives.FullCommitment.fade_bounds
#print axioms Incentives.FullCommitment.fading_spec
#print axioms Incentives.FullCommitment.quad_majorant
#print axioms Incentives.FullCommitment.line_le
#print axioms Incentives.FullCommitment.proposition_8_5
#print axioms Incentives.FullCommitment.proposition_8_5_utility
#print axioms Incentives.FullCommitment.equation_8_74
#print axioms Incentives.FullCommitment.proposition_8_5_quadratic
#print axioms Incentives.FullCommitment.claim_8_uniform_printed_false
#print axioms Incentives.FullCommitment.claim_8_vanishing_risk
#print axioms Incentives.FullCommitment.claim_8_range_printed_false
#print axioms Incentives.FullCommitment.quadValue
#print axioms Incentives.FullCommitment.shirkValue
#print axioms Incentives.FullCommitment.quadValue_eq
#print axioms Incentives.FullCommitment.quadValue_scaled
#print axioms Incentives.FullCommitment.equation_8_77
#print axioms Incentives.FullCommitment.equation_8_77_printed_false
#print axioms Incentives.FullCommitment.claim_8_no_effort_best
#print axioms Incentives.FullCommitment.effortThreshold
#print axioms Incentives.FullCommitment.shirk_gain
#print axioms Incentives.FullCommitment.appendix_8_1
#print axioms Incentives.FullCommitment.implements_glue
#print axioms Incentives.FullCommitment.profit_glue
#print axioms Incentives.FullCommitment.shirkFirst
#print axioms Incentives.FullCommitment.shirkFirst_spec
#print axioms Incentives.FullCommitment.appendix_8_1_printed_false
#print axioms Incentives.FullCommitment.claim_8_effort_not_always
#print axioms Incentives.FullCommitment.claim_8_free_effort_bound
#print axioms Incentives.FullCommitment.proposition_8_5_free_effort
#print axioms Incentives.FullCommitment.LongRun.choiceCost
#print axioms Incentives.FullCommitment.LongRun.choiceValue
#print axioms Incentives.FullCommitment.LongRun.Choice
#print axioms Incentives.FullCommitment.LongRun.BellmanBound
#print axioms Incentives.FullCommitment.LongRun.Attains
#print axioms Incentives.FullCommitment.LongRun.hasDerivAt_squeeze
#print axioms Incentives.FullCommitment.LongRun.eventually_mem_levels
#print axioms Incentives.FullCommitment.LongRun.hasDerivAt_line
#print axioms Incentives.FullCommitment.LongRun.envelope
#print axioms Incentives.FullCommitment.LongRun.equation_8_59_8_66
#print axioms Incentives.FullCommitment.equation_8_59_8_66_quadratic
#print axioms Incentives.FullCommitment.disc_continuousOn
#print axioms Incentives.FullCommitment.disc_pos
#print axioms Incentives.FullCommitment.LongRun.Delivers
#print axioms Incentives.FullCommitment.LongRun.promises
#print axioms Incentives.FullCommitment.LongRun.minCost
#print axioms Incentives.FullCommitment.LongRun.IsLeastCost
#print axioms Incentives.FullCommitment.LongRun.IsLeastCost.cost_eq
#print axioms Incentives.FullCommitment.LongRun.flow_pay_bounded
#print axioms Incentives.FullCommitment.LongRun.abs_flow
#print axioms Incentives.FullCommitment.LongRun.exists_least
#print axioms Incentives.FullCommitment.LongRun.delivers_glue
#print axioms Incentives.FullCommitment.LongRun.Delivers.next
#print axioms Incentives.FullCommitment.LongRun.Delivers.choice
#print axioms Incentives.FullCommitment.LongRun.minCost_bellman
#print axioms Incentives.FullCommitment.LongRun.minCost_attains
#print axioms Incentives.FullCommitment.LongRun.mix
#print axioms Incentives.FullCommitment.LongRun.delivers_mix
#print axioms Incentives.FullCommitment.LongRun.claim_8_value_concave
#print axioms Incentives.FullCommitment.LongRun.claim_8_markov_general
#print axioms Incentives.FullCommitment.LongRun.equation_8_59_8_66_general
#print axioms Incentives.FullCommitment.LongRun.claim_8_participation_binds
#print axioms Incentives.FullCommitment.LongRun.equation_8_59_8_66_instance
