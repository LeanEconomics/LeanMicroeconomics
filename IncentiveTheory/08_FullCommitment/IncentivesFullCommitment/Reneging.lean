/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.Memory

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
