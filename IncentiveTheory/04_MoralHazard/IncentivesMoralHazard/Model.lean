/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Basic

/-!
# Two efforts, two outcomes: contracts, constraints and the choice of effort

Laffont and Martimort, Section 4.2 (pp. 150-154). Effort is 0 or 1, effort 1 costs the agent
`ψ > 0`, and the high output has probability `π₀` or `π₁ > π₀` (`Binary`; fields `p0`, `p1`,
`psi`). A contract is a pair of transfers (`Pair`: `hi` after the high output, `lo` after the
low one).

* `Binary.IC` (4.3), `Binary.PC` (4.4), `Binary.IncentiveFeasible` (**Definition 4.1**), with an
  arbitrary reservation utility `U₀` (the book: `U₀ = 0`; the insurance section and later chapters
  need others), and `Binary.LevelFeasible` (4.24)-(4.25), the same in utility levels.
* `Binary.IsCostMin`: a contract inducing effort at least cost among all incentive-feasible ones.
* `Binary.IsSecondBest`, `Binary.IsFirstBest`: the principal chooses both the contract and the
  effort, with effort unobservable or verifiable. `Binary.effort_choice` compares the two efforts.
* `claim_4_first_best_contract`, `equation_4_9`: the first best costs `h(ψ)`, and effort is
  optimal exactly when `Δπ ΔS ≥ h(ψ)`.

Departures: `π₁ < 1` is assumed (with `π₁ = 1` the low output reveals no effort); `π₀ = 0` is
allowed.
-/

namespace Incentives.MoralHazard

/-- A pair of numbers contingent on the output: transfers, utility levels or returns. -/
@[ext]
structure Pair where
  /-- The value after the high output. -/
  hi : ℝ
  /-- The value after the low output. -/
  lo : ℝ

namespace Pair

/-- The expectation when the high output has probability `p`. -/
def mean (p : ℝ) (x : Pair) : ℝ := p * x.hi + (1 - p) * x.lo

/-- Apply a function in both states. -/
def map (f : ℝ → ℝ) (x : Pair) : Pair := ⟨f x.hi, f x.lo⟩

/-- The same value in both states. -/
def const (a : ℝ) : Pair := ⟨a, a⟩

/-- Both values lie in a set. -/
def InSet (s : Set ℝ) (x : Pair) : Prop := x.hi ∈ s ∧ x.lo ∈ s

@[simp] theorem mean_const (p a : ℝ) : (const a).mean p = a := by simp [mean, const]; ring

theorem mean_sub_mean (p q : ℝ) (x : Pair) :
    x.mean p - x.mean q = (p - q) * (x.hi - x.lo) := by simp [mean]; ring

end Pair

/-- **Jensen's inequality** for a two-point lottery and the inverse utility. -/
theorem Utility.jensen_pair (U : Utility) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {v : Pair}
    (hv : v.InSet U.levels) :
    v.mean p ∈ U.levels ∧ U.h (v.mean p) ≤ (v.map U.h).mean p :=
  ⟨U.levels_convex hv.1 hv.2 h0 (sub_nonneg.2 h1) (by ring),
    U.h_convex.2 hv.1 hv.2 h0 (sub_nonneg.2 h1) (by ring)⟩

/-- **Strict Jensen** for a two-point lottery: a risky payment costs more than its certainty
equivalent. -/
theorem Utility.RiskAverse.jensen_pair_lt {U : Utility} (hU : U.RiskAverse) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) {v : Pair} (hv : v.InSet U.levels) (hne : v.hi ≠ v.lo) :
    U.h (v.mean p) < (v.map U.h).mean p :=
  hU.2 hv.1 hv.2 hne h0 (sub_pos.2 h1) (by ring)

/-- **The effort technology** (pp. 150-151): probabilities `p0 < p1` of the high output without
and with effort, and the disutility `psi` of effort. -/
structure Binary where
  /-- The probability of the high output without effort (the book's `π₀`). -/
  p0 : ℝ
  /-- The probability of the high output with effort (the book's `π₁`). -/
  p1 : ℝ
  /-- The disutility of effort (the book's `ψ`). -/
  psi : ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt_p1 : p0 < p1
  p1_lt_one : p1 < 1
  psi_pos : 0 < psi

/-- A proved instance: `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`. -/
noncomputable def Binary.instanceA : Binary where
  p0 := 1 / 4
  p1 := 1 / 2
  psi := 1
  p0_nonneg := by norm_num
  p0_lt_p1 := by norm_num
  p1_lt_one := by norm_num
  psi_pos := by norm_num

namespace Binary

variable (B : Binary) (U : Utility) (U0 : ℝ)

/-- `Δπ = π₁ - π₀` (p. 151). -/
def dp : ℝ := B.p1 - B.p0

theorem dp_pos : 0 < B.dp := sub_pos.2 B.p0_lt_p1

theorem p1_pos : 0 < B.p1 := B.p0_nonneg.trans_lt B.p0_lt_p1

theorem p0_lt_one : B.p0 < 1 := B.p0_lt_p1.trans B.p1_lt_one

/-- The probability `π(e)` of the high output (p. 151). -/
def prob (e : Bool) : ℝ := if e then B.p1 else B.p0

/-- The disutility `ψ(e)` of effort, with `ψ(0) = 0` (p. 150). -/
def disutility (e : Bool) : ℝ := if e then B.psi else 0

theorem prob_mem (e : Bool) : 0 ≤ B.prob e ∧ B.prob e < 1 := by
  cases e
  · exact ⟨B.p0_nonneg, B.p0_lt_one⟩
  · exact ⟨B.p1_pos.le, B.p1_lt_one⟩

/-- The agent's expected utility from the contract `c` and effort `e`. -/
def agentUtility (c : Pair) (e : Bool) : ℝ := (c.map U.u).mean (B.prob e) - B.disutility e

/-- **The incentive constraint (4.3)** (p. 152). -/
def IC (c : Pair) : Prop := (c.map U.u).mean B.p0 ≤ (c.map U.u).mean B.p1 - B.psi

/-- **The participation constraint (4.4)** (p. 152), with reservation utility `U0`. -/
def PC (c : Pair) : Prop := U0 ≤ (c.map U.u).mean B.p1 - B.psi

/-- **Definition 4.1** (Laffont-Martimort, p. 152). A contract is incentive feasible if it uses
admissible transfers and satisfies the incentive and participation constraints. -/
def IncentiveFeasible (c : Pair) : Prop := c.InSet U.transfers ∧ B.IC U c ∧ B.PC U U0 c

/-- The constraints **(4.24)-(4.25)** (p. 159) on the levels of ex post utility. -/
def LevelFeasible (v : Pair) : Prop :=
  v.InSet U.levels ∧ v.mean B.p0 ≤ v.mean B.p1 - B.psi ∧ U0 ≤ v.mean B.p1 - B.psi

/-- A contract that induces effort at least cost among **all** incentive-feasible contracts. -/
def IsCostMin (c : Pair) : Prop :=
  B.IncentiveFeasible U U0 c ∧ ∀ c', B.IncentiveFeasible U U0 c' → c.mean B.p1 ≤ c'.mean B.p1

/-- The principal's expected payoff **(4.1)-(4.2)** (p. 151) from returns `S`, contract `c` and
effort `e`. -/
def profit (S : Pair) (e : Bool) (c : Pair) : ℝ :=
  B.prob e * (S.hi - c.hi) + (1 - B.prob e) * (S.lo - c.lo)

theorem profit_eq (S : Pair) (e : Bool) (c : Pair) :
    B.profit S e c = S.mean (B.prob e) - c.mean (B.prob e) := by simp [profit, Pair.mean]; ring

/-- The benefit `B = Δπ ΔS` of effort (p. 154). -/
def benefit (S : Pair) : ℝ := B.dp * (S.hi - S.lo)

/-- The program of the principal who wants to induce effort: maximize (4.1) over the
incentive-feasible contracts (Sections 4.3-4.5). -/
def IsOptimalInducing (S c : Pair) : Prop :=
  B.IncentiveFeasible U U0 c ∧
    ∀ c', B.IncentiveFeasible U U0 c' → B.profit S true c' ≤ B.profit S true c

/-- Maximizing (4.1) is minimizing the expected payment, whatever the returns. -/
theorem isOptimalInducing_iff (S c : Pair) :
    B.IsOptimalInducing U U0 S c ↔ B.IsCostMin U U0 c := by
  simp only [IsOptimalInducing, IsCostMin, profit_eq, prob, ite_true]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => ⟨fun h => by linarith,
    fun h => by linarith⟩

/-- With unobservable effort, contract `c` leads to effort `e`: the transfers are admissible, `e` is
a best effort for the agent, and the agent participates. -/
def Induces (e : Bool) (c : Pair) : Prop :=
  c.InSet U.transfers ∧ (∀ e', B.agentUtility U c e' ≤ B.agentUtility U c e) ∧
    U0 ≤ B.agentUtility U c e

/-- With verifiable effort only admissibility and participation matter (Section 4.2.3). -/
def Accepts (e : Bool) (c : Pair) : Prop :=
  c.InSet U.transfers ∧ U0 ≤ B.agentUtility U c e

/-- Inducing effort 1 is Definition 4.1. -/
theorem induces_true_iff (c : Pair) : B.Induces U U0 true c ↔ B.IncentiveFeasible U U0 c := by
  simp only [Induces, IncentiveFeasible, IC, PC, agentUtility, prob, disutility, Bool.forall_bool,
    ite_true, Bool.false_eq_true, ite_false, sub_zero, le_refl, and_true]

/-- An effort and a contract that do at least as well for the principal as every effort and
contract allowed by `F`. -/
def IsOptimalPolicy (F : Bool → Pair → Prop) (S : Pair) (e : Bool) (c : Pair) : Prop :=
  F e c ∧ ∀ e' c', F e' c' → B.profit S e' c' ≤ B.profit S e c

/-- **The second best**: the principal chooses contract and effort, effort being unobservable. -/
def IsSecondBest (S : Pair) (e : Bool) (c : Pair) : Prop :=
  B.IsOptimalPolicy (B.Induces U U0) S e c

/-- **The first best**: the principal chooses contract and effort, effort being verifiable. -/
def IsFirstBest (S : Pair) (e : Bool) (c : Pair) : Prop :=
  B.IsOptimalPolicy (B.Accepts U U0) S e c

variable {B U U0}

/-- The change of variables of p. 159, from transfers to utility levels. -/
theorem IncentiveFeasible.levels {c : Pair} (hc : B.IncentiveFeasible U U0 c) :
    B.LevelFeasible U U0 (c.map U.u) :=
  ⟨⟨U.u_mem _ hc.1.1, U.u_mem _ hc.1.2⟩, hc.2.1, hc.2.2⟩

/-- The change of variables of p. 159, from utility levels to transfers. -/
theorem LevelFeasible.contract {v : Pair} (hv : B.LevelFeasible U U0 v) :
    B.IncentiveFeasible U U0 (v.map U.h) := by
  have h : (v.map U.h).map U.u = v := by
    ext
    · exact U.u_h _ hv.1.1
    · exact U.u_h _ hv.1.2
  refine ⟨⟨U.h_mem _ hv.1.1, U.h_mem _ hv.1.2⟩, ?_, ?_⟩
  · unfold IC; rw [h]; exact hv.2.1
  · unfold PC; rw [h]; exact hv.2.2

theorem map_h_map_u {c : Pair} (hc : c.InSet U.transfers) : (c.map U.u).map U.h = c := by
  ext
  · exact U.h_u _ hc.1
  · exact U.h_u _ hc.2

theorem map_u_map_h {v : Pair} (hv : v.InSet U.levels) : (v.map U.h).map U.u = v := by
  ext
  · exact U.u_h _ hv.1
  · exact U.u_h _ hv.2

/-- **(P) and (P') are equivalent** (p. 159): a contract is cost-minimal among the
incentive-feasible ones exactly when its utility levels satisfy (4.24)-(4.25) and minimize
`π₁ h(ū) + (1 - π₁) h(u̲)` under them. -/
theorem claim_4_change_of_variables {c : Pair} (hc : c.InSet U.transfers) :
    B.IsCostMin U U0 c ↔ B.LevelFeasible U U0 (c.map U.u) ∧
      ∀ v, B.LevelFeasible U U0 v →
        ((c.map U.u).map U.h).mean B.p1 ≤ (v.map U.h).mean B.p1 := by
  rw [map_h_map_u hc]
  constructor
  · exact fun h => ⟨h.1.levels, fun v hv => h.2 _ hv.contract⟩
  · intro h
    refine ⟨⟨hc, h.1.2.1, h.1.2.2⟩, fun c' hc' => ?_⟩
    have := h.2 _ hc'.levels
    rwa [map_h_map_u hc'.1] at this

/-- (4.24) says that the utility spread is at least `ψ / Δπ` (p. 160 and (4.81)). -/
theorem level_ic_iff {v : Pair} :
    v.mean B.p0 ≤ v.mean B.p1 - B.psi ↔ B.psi / B.dp ≤ v.hi - v.lo := by
  rw [div_le_iff₀ B.dp_pos]
  have := v.mean_sub_mean B.p1 B.p0
  unfold dp
  constructor <;> intro h <;> linarith

/-- **Effort choice, abstractly**: with `c1` and `c0` the cheapest contracts that `F` allows for
effort 1 and 0, effort 1 is optimal exactly when the benefit `Δπ ΔS` is at least the extra cost, and
it is the only optimal effort when the inequality is strict; symmetrically for effort 0. -/
theorem effort_choice {F : Bool → Pair → Prop} {c1 c0 : Pair} (h1 : F true c1)
    (h1m : ∀ c, F true c → c1.mean B.p1 ≤ c.mean B.p1) (h0 : F false c0)
    (h0m : ∀ c, F false c → c0.mean B.p0 ≤ c.mean B.p0) (S : Pair) :
    (B.IsOptimalPolicy F S true c1 ↔ c1.mean B.p1 - c0.mean B.p0 ≤ B.benefit S) ∧
    (B.IsOptimalPolicy F S false c0 ↔ B.benefit S ≤ c1.mean B.p1 - c0.mean B.p0) ∧
    (c1.mean B.p1 - c0.mean B.p0 < B.benefit S →
      ∀ e c, B.IsOptimalPolicy F S e c → e = true) ∧
    (B.benefit S < c1.mean B.p1 - c0.mean B.p0 →
      ∀ e c, B.IsOptimalPolicy F S e c → e = false) := by
  have hS : S.mean B.p1 - S.mean B.p0 = B.benefit S := S.mean_sub_mean _ _
  have e1 : ∀ c, B.profit S true c = S.mean B.p1 - c.mean B.p1 := fun c => by
    rw [profit_eq]; rfl
  have e0 : ∀ c, B.profit S false c = S.mean B.p0 - c.mean B.p0 := fun c => by
    rw [profit_eq]; rfl
  refine ⟨⟨fun h => ?_, fun h => ⟨h1, fun e c hc => ?_⟩⟩,
    ⟨fun h => ?_, fun h => ⟨h0, fun e c hc => ?_⟩⟩, fun h e c hc => ?_, fun h e c hc => ?_⟩
  · have := h.2 false c0 h0
    rw [e1, e0] at this; linarith
  · cases e
    · rw [e1, e0]; linarith [h0m c hc]
    · rw [e1, e1]; linarith [h1m c hc]
  · have := h.2 true c1 h1
    rw [e1, e0] at this; linarith
  · cases e
    · rw [e0, e0]; linarith [h0m c hc]
    · rw [e1, e0]; linarith [h1m c hc]
  · cases e
    · have := hc.2 true c1 h1
      rw [e1, e0] at this; linarith [h0m c hc.1]
    · rfl
  · cases e
    · rfl
    · have := hc.2 false c0 h0
      rw [e1, e0] at this; linarith [h1m c hc.1]

/-- A payoff-maximizing effort and contract use the cheapest contract for that effort. -/
theorem IsOptimalPolicy.cost_min {F : Bool → Pair → Prop} {S : Pair} {e : Bool} {c : Pair}
    (h : B.IsOptimalPolicy F S e c) : ∀ c', F e c' → c.mean (B.prob e) ≤ c'.mean (B.prob e) := by
  intro c' hc'
  have := h.2 e c' hc'
  rw [profit_eq, profit_eq] at this
  linarith

/-- **The cheapest way to have a participating agent** with effort `e`: full insurance at utility
`U₀ + ψ(e)` (p. 153). -/
theorem accepts_cost {e : Bool} (hl : U0 + B.disutility e ∈ U.levels) :
    B.Accepts U U0 e (Pair.const (U.h (U0 + B.disutility e))) ∧
      ∀ c, B.Accepts U U0 e c → U.h (U0 + B.disutility e) ≤ c.mean (B.prob e) := by
  refine ⟨⟨⟨U.h_mem _ hl, U.h_mem _ hl⟩, ?_⟩, fun c hc => ?_⟩
  · have : (Pair.const (U.h (U0 + B.disutility e))).map U.u =
        Pair.const (U0 + B.disutility e) := by
      ext <;> exact U.u_h _ hl
    unfold agentUtility
    rw [this, Pair.mean_const]; linarith
  · have hv : (c.map U.u).InSet U.levels := ⟨U.u_mem _ hc.1.1, U.u_mem _ hc.1.2⟩
    obtain ⟨hm, hj⟩ := U.jensen_pair (B.prob_mem e).1 (B.prob_mem e).2.le hv
    rw [map_h_map_u hc.1] at hj
    refine le_trans ((U.h_le_iff hl hm).2 ?_) hj
    have := hc.2
    unfold agentUtility at this
    linarith

/-- For a strictly risk-averse agent full insurance is the only cheapest contract (p. 153),
provided both outputs are possible. -/
theorem accepts_unique (hU : U.RiskAverse) {e : Bool} (h0 : 0 < B.prob e)
    (hl : U0 + B.disutility e ∈ U.levels) {c : Pair} (hc : B.Accepts U U0 e c)
    (hmin : c.mean (B.prob e) ≤ U.h (U0 + B.disutility e)) :
    c = Pair.const (U.h (U0 + B.disutility e)) := by
  have hv : (c.map U.u).InSet U.levels := ⟨U.u_mem _ hc.1.1, U.u_mem _ hc.1.2⟩
  obtain ⟨hm, hj⟩ := U.jensen_pair (B.prob_mem e).1 (B.prob_mem e).2.le hv
  have hge : U0 + B.disutility e ≤ (c.map U.u).mean (B.prob e) := by
    have := hc.2; unfold agentUtility at this; linarith
  have hle := (U.h_le_iff hl hm).2 hge
  have heq : (c.map U.u).hi = (c.map U.u).lo := by
    by_contra hne
    have := hU.jensen_pair_lt h0 (B.prob_mem e).2 hv hne
    rw [map_h_map_u hc.1] at this
    linarith
  have hcc : c.hi = c.lo := by
    rw [← U.h_u _ hc.1.1, ← U.h_u _ hc.1.2]
    exact congrArg U.h heq
  rw [map_h_map_u hc.1] at hj
  have hmc : c.mean (B.prob e) = c.lo := by
    unfold Pair.mean; rw [hcc]; ring
  have hmv : (c.map U.u).mean (B.prob e) = U.u c.lo := by
    unfold Pair.mean; rw [heq]; simp only [Pair.map]; ring
  rw [hmv, U.h_u _ hc.1.2] at hj hle
  have : c.lo = U.h (U0 + B.disutility e) := le_antisymm (by rw [← hmc]; exact hmin) hle
  ext
  · exact hcc.trans this
  · exact this

/-- With no effort to induce, the constant payment `h(U₀)` is the cheapest contract, whether effort
is observable or not (pp. 153, 158 and footnote 14). -/
theorem induces_false_cost (hl : U0 ∈ U.levels) :
    B.Induces U U0 false (Pair.const (U.h U0)) ∧
      ∀ c, B.Induces U U0 false c → U.h U0 ≤ c.mean B.p0 := by
  have h := accepts_cost (B := B) (U := U) (U0 := U0) (e := false) (by simpa [disutility] using hl)
  simp only [disutility, Bool.false_eq_true, ite_false, add_zero, prob] at h
  refine ⟨⟨h.1.1, fun e' => ?_, h.1.2⟩, fun c hc => h.2 c ⟨hc.1, hc.2.2⟩⟩
  have : (Pair.const (U.h U0)).map U.u = Pair.const (U.u (U.h U0)) := rfl
  unfold agentUtility
  rw [this, Pair.mean_const, Pair.mean_const]
  have := B.psi_pos
  cases e' <;> simp [disutility]
  linarith

/-- **The first-best contract** (pp. 153-154): when effort is verifiable the cheapest contract with
effort is the full-insurance payment `t* = h(U₀ + ψ)`, whose expected cost is the first-best cost
`C^FB = h(U₀ + ψ)`; it is the only one if the agent is strictly risk averse. -/
theorem claim_4_first_best_contract (hl : U0 + B.psi ∈ U.levels) :
    B.Accepts U U0 true (Pair.const (U.h (U0 + B.psi))) ∧
    (∀ c, B.Accepts U U0 true c → U.h (U0 + B.psi) ≤ c.mean B.p1) ∧
    (U.RiskAverse → ∀ c, B.Accepts U U0 true c → c.mean B.p1 ≤ U.h (U0 + B.psi) →
      c = Pair.const (U.h (U0 + B.psi))) := by
  have h := accepts_cost (B := B) (U := U) (U0 := U0) (e := true) (by simpa [disutility] using hl)
  simp only [disutility, ite_true, prob] at h
  refine ⟨h.1, h.2, fun hU c hc hm => ?_⟩
  have := accepts_unique hU (e := true) (by simpa [prob] using B.p1_pos)
    (by simpa [disutility] using hl) hc (by simpa [prob, disutility] using hm)
  simpa [disutility] using this

/-- **The first-order conditions (4.5)-(4.6)** (p. 153) of the first-best program hold at every
optimal contract of a strictly risk-averse agent, with the multiplier `λ = 1 / u'(t*) > 0`; hence
the transfers are equal. -/
theorem equation_4_5_4_6 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hl : U0 + B.psi ∈ interior U.levels) {c : Pair} (hc : B.Accepts U U0 true c)
    (hopt : ∀ c', B.Accepts U U0 true c' → c.mean B.p1 ≤ c'.mean B.p1) :
    ∃ lam : ℝ, 0 < lam ∧ -B.p1 + lam * B.p1 * du c.hi = 0 ∧
      -(1 - B.p1) + lam * (1 - B.p1) * du c.lo = 0 ∧ lam = 1 / du c.hi ∧ lam = 1 / du c.lo ∧
      c.hi = c.lo ∧ c.lo = U.h (U0 + B.psi) := by
  obtain ⟨h1, -, h3⟩ := claim_4_first_best_contract (B := B) (U := U) (interior_subset hl)
  have := h3 hU c hc (by simpa using hopt _ h1)
  have hpos := (hdu _ (U.h_mem_interior hl)).2
  subst this
  refine ⟨1 / du (U.h (U0 + B.psi)), one_div_pos.2 hpos, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Pair.const]; field_simp; ring

/-- **(4.7)-(4.9) and Figure 4.2** (pp. 153-154), for a reservation utility `U₀` (the book:
`U₀ = 0`, `h(0) = 0`). With verifiable effort the principal gets
`π₁ S̄ + (1 - π₁) S̲ - h(U₀ + ψ)` with effort and `π₀ S̄ + (1 - π₀) S̲ - h(U₀)` without; effort 1
is optimal exactly when
`Δπ ΔS ≥ h(U₀ + ψ) - h(U₀)`, effort 0 exactly when `Δπ ΔS ≤ h(U₀ + ψ) - h(U₀)`. -/
theorem first_best_effort (hl0 : U0 ∈ U.levels) (hl : U0 + B.psi ∈ U.levels) (S : Pair) :
    B.profit S true (Pair.const (U.h (U0 + B.psi))) = S.mean B.p1 - U.h (U0 + B.psi) ∧
    B.profit S false (Pair.const (U.h U0)) = S.mean B.p0 - U.h U0 ∧
    ((∃ c, B.IsFirstBest U U0 S true c) ↔ U.h (U0 + B.psi) - U.h U0 ≤ B.benefit S) ∧
    ((∃ c, B.IsFirstBest U U0 S false c) ↔ B.benefit S ≤ U.h (U0 + B.psi) - U.h U0) := by
  obtain ⟨h1, h2, -⟩ := claim_4_first_best_contract (B := B) (U := U) hl
  have h := accepts_cost (B := B) (U := U) (U0 := U0) (e := false) (by simpa [disutility] using hl0)
  simp only [disutility, Bool.false_eq_true, ite_false, add_zero, prob] at h
  obtain ⟨k1, k2, k3, k4⟩ := effort_choice (B := B) (F := B.Accepts U U0) h1
    (by simpa using h2) h.1 (by simpa using h.2) S
  simp only [Pair.mean_const] at k1 k2 k3 k4
  refine ⟨by rw [profit_eq, Pair.mean_const]; rfl, by rw [profit_eq, Pair.mean_const]; rfl,
    ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k1.2 h⟩⟩, ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k2.2 h⟩⟩⟩
  · by_contra hcon
    exact absurd (k4 (not_le.1 hcon) _ _ hc) (by simp)
  · by_contra hcon
    exact absurd (k3 (not_le.1 hcon) _ _ hc) (by simp)

/-- **(4.9)** (p. 154), with the book's normalization `u(0) = 0` and zero reservation utility: the
first best has effort 1 if and only if `Δπ ΔS ≥ h(ψ)`. -/
theorem equation_4_9 (hn : U.Normalized) (hl : B.psi ∈ U.levels) (S : Pair) :
    (∃ c, B.IsFirstBest U 0 S true c) ↔ U.h B.psi ≤ B.benefit S := by
  have := (first_best_effort (B := B) hn.zero_level (by simpa using hl) S).2.2.1
  simpa [hn.h_zero] using this

/-- **The second-best choice of effort**: given a cheapest incentive-feasible contract `c`, effort 1
is second-best optimal exactly when `Δπ ΔS` is at least its cost minus `h(U₀)`. -/
theorem second_best_effort (hl0 : U0 ∈ U.levels) {c : Pair} (hc : B.IsCostMin U U0 c) (S : Pair) :
    ((∃ c', B.IsSecondBest U U0 S true c') ↔ c.mean B.p1 - U.h U0 ≤ B.benefit S) ∧
    ((∃ c', B.IsSecondBest U U0 S false c') ↔ B.benefit S ≤ c.mean B.p1 - U.h U0) ∧
    (c.mean B.p1 - U.h U0 ≤ B.benefit S → B.IsSecondBest U U0 S true c) ∧
    (B.benefit S ≤ c.mean B.p1 - U.h U0 →
      B.IsSecondBest U U0 S false (Pair.const (U.h U0))) := by
  have h := induces_false_cost (B := B) (U := U) hl0
  obtain ⟨k1, k2, k3, k4⟩ := effort_choice (B := B) (F := B.Induces U U0)
    ((B.induces_true_iff U U0 c).2 hc.1)
    (fun c' hc' => hc.2 c' ((B.induces_true_iff U U0 c').1 hc')) h.1 (by simpa using h.2) S
  simp only [Pair.mean_const] at k1 k2 k3 k4
  refine ⟨⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k1.2 h⟩⟩, ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨_, k2.2 h⟩⟩,
    k1.2, k2.2⟩
  · by_contra hcon
    exact absurd (k4 (not_le.1 hcon) _ _ hc) (by simp)
  · by_contra hcon
    exact absurd (k3 (not_le.1 hcon) _ _ hc) (by simp)

/-- When no contract induces effort, zero effort at the constant payment `h(U₀)` is second best for
all returns. -/
theorem second_best_of_infeasible (hl0 : U0 ∈ U.levels) (hno : ∀ c, ¬ B.IncentiveFeasible U U0 c)
    (S : Pair) : B.IsSecondBest U U0 S false (Pair.const (U.h U0)) := by
  have h := induces_false_cost (B := B) (U := U) hl0
  refine ⟨h.1, fun e c hc => ?_⟩
  cases e
  · rw [profit_eq, profit_eq, Pair.mean_const]
    have := h.2 c hc
    simp only [prob, Bool.false_eq_true, ite_false]
    linarith
  · exact absurd ((B.induces_true_iff U U0 c).1 hc) (hno c)

/-- The distribution function of output (p. 151): the probability that output is at most `x`. -/
noncomputable def outputCdf (p : ℝ) (q : Pair) (x : ℝ) : ℝ :=
  (if q.hi ≤ x then p else 0) + if q.lo ≤ x then 1 - p else 0

/-- **Effort raises output by first-order stochastic dominance** (p. 151): the probability of an
output of at most `x` is never larger with effort, and strictly smaller at `x = q̲`; every
increasing valuation `v` of output prefers effort. -/
theorem claim_4_fosd {q : Pair} (hq : q.lo < q.hi) :
    (∀ x, outputCdf B.p1 q x ≤ outputCdf B.p0 q x) ∧
    outputCdf B.p1 q q.lo < outputCdf B.p0 q q.lo ∧
    ∀ v : ℝ → ℝ, StrictMono v → (q.map v).mean B.p0 < (q.map v).mean B.p1 := by
  have hp := B.p0_lt_p1
  refine ⟨fun x => ?_, ?_, fun v hv => ?_⟩
  · unfold outputCdf
    split_ifs <;> linarith
  · unfold outputCdf
    simp only [not_le.2 hq, le_refl, ite_true, ite_false]; linarith
  · have h1 := (q.map v).mean_sub_mean B.p1 B.p0
    have h2 : 0 < (B.p1 - B.p0) * ((q.map v).hi - (q.map v).lo) :=
      mul_pos (sub_pos.2 hp) (sub_pos.2 (hv hq))
    linarith

end Binary

end Incentives.MoralHazard
