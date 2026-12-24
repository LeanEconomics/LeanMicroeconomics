/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.PromisedUtility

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
