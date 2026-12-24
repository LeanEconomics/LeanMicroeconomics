/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OptimalContract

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
