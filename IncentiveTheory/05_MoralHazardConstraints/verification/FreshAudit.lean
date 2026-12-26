import IncentivesMoralHazard.FiniteRiskAversion
import IncentivesMoralHazard.RiskAversion
import IncentivesMoralHazard.Quadratic
import IncentivesMoralHazard.Model
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import IncentivesMoralHazard.Continuum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Dual.Lemmas
import IncentivesMoralHazard.LimitedLiability
import Mathlib.Analysis.Calculus.LHopital
import IncentivesMoralHazard.InsuranceContracts
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# More than two levels of effort: the program and its solution

Laffont and Martimort, Section 5.2.1 (pp. 187-188). There are finitely many outcomes and an
arbitrary set of efforts (`EffortTable`). The utility of money is the `Utility` of Chapter 4 and
the reservation utility is `U0` (the book: `0`).

* `EffortTable.Induces`, `EffortTable.IsCostMin`: incentive-feasible and cost-minimizing contracts
  for a given effort, compared with every contract that induces it; (5.1)-(5.2).
* `EffortTable.exists_isCostMin`: existence and uniqueness of the optimal contract, for any set of
  efforts; `EffortTable.cost_ge_firstBest`: `C_k^SB ≥ C_k^FB = h(ψ_k)`, strict if an incentive
  constraint binds and the agent is strictly risk averse.
* `farkas`: Farkas' lemma for finitely many linear functionals, proved by elimination.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The technology of p. 187: the probability of each outcome under each effort, and the disutility
of each effort. -/
structure EffortTable (κ ι : Type*) [Fintype ι] where
  /-- The probability of outcome `i` under effort `k` (the book's `π_{ik}`). -/
  p : κ → ι → ℝ
  /-- The disutility of effort `k`. -/
  psi : κ → ℝ
  p_nonneg : ∀ k i, 0 ≤ p k i
  p_sum : ∀ k, ∑ i, p k i = 1

namespace EffortTable

variable {κ ι : Type*} [Fintype ι] (E : EffortTable κ ι) (U : Utility) (U0 : ℝ)

/-- The expectation of `x` under effort `k`. -/
def mean (k : κ) (x : ι → ℝ) : ℝ := ∑ i, E.p k i * x i

/-- The agent's expected utility from the contract `t` under effort `k`. -/
def payoff (t : ι → ℝ) (k : κ) : ℝ := E.mean k (fun i => U.u (t i)) - E.psi k

/-- The contract `t` induces effort `k`: its transfers are admissible, `k` is a best choice of the
agent among all efforts, and the agent participates. -/
def Induces (k : κ) (t : ι → ℝ) : Prop :=
  (∀ i, t i ∈ U.transfers) ∧ (∀ k', E.payoff U t k' ≤ E.payoff U t k) ∧ U0 ≤ E.payoff U t k

/-- The agent accepts the contract `t` when effort `k` can be verified. -/
def Accepts (k : κ) (t : ι → ℝ) : Prop :=
  (∀ i, t i ∈ U.transfers) ∧ U0 ≤ E.payoff U t k

/-- Constraints (5.1)-(5.2) in utility levels. -/
def LevelFeasible (k : κ) (v : ι → ℝ) : Prop :=
  (∀ i, v i ∈ U.levels) ∧ (∀ k', E.mean k' v - E.psi k' ≤ E.mean k v - E.psi k) ∧
    U0 ≤ E.mean k v - E.psi k

/-- `t` induces effort `k` at the least expected payment. -/
def IsCostMin (k : κ) (t : ι → ℝ) : Prop :=
  E.Induces U U0 k t ∧ ∀ t', E.Induces U U0 k t' → E.mean k t ≤ E.mean k t'

/-- `v` solves the program `(P_k)` of p. 187. -/
def IsLevelMin (k : κ) (v : ι → ℝ) : Prop :=
  E.LevelFeasible U U0 k v ∧ ∀ w, E.LevelFeasible U U0 k w →
    E.mean k (fun i => U.h (v i)) ≤ E.mean k (fun i => U.h (w i))

/-- The principal's expected profit with returns `S`, effort `k` and contract `t`. -/
def profit (S : ι → ℝ) (k : κ) (t : ι → ℝ) : ℝ := E.mean k (fun i => S i - t i)

/-- `(k, t)` is second-best optimal: `t` induces `k` and no effort with a contract that induces it
gives the principal more. -/
def IsSecondBest (S : ι → ℝ) (k : κ) (t : ι → ℝ) : Prop :=
  E.Induces U U0 k t ∧ ∀ k' t', E.Induces U U0 k' t' → E.profit S k' t' ≤ E.profit S k t

/-- `(k, t)` is first-best optimal: effort is verifiable. -/
def IsFirstBest (S : ι → ℝ) (k : κ) (t : ι → ℝ) : Prop :=
  E.Accepts U U0 k t ∧ ∀ k' t', E.Accepts U U0 k' t' → E.profit S k' t' ≤ E.profit S k t

variable {E U U0}

theorem mean_const (k : κ) (a : ℝ) : E.mean k (fun _ => a) = a := by
  simp [mean, ← Finset.sum_mul, E.p_sum]

theorem mean_add (k : κ) (x y : ι → ℝ) :
    E.mean k (fun i => x i + y i) = E.mean k x + E.mean k y := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (k : κ) (x y : ι → ℝ) :
    E.mean k (fun i => x i - y i) = E.mean k x - E.mean k y := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul (k : κ) (c : ℝ) (x : ι → ℝ) : E.mean k (fun i => c * x i) = c * E.mean k x := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mean_mono (k : κ) {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : E.mean k x ≤ E.mean k y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (E.p_nonneg k i)

theorem profit_eq (S t : ι → ℝ) (k : κ) : E.profit S k t = E.mean k S - E.mean k t :=
  mean_sub k S t

/-- **Equations (5.1)-(5.2)** (Laffont-Martimort, p. 187): the incentive constraints as printed.
-/
theorem equation_5_1 {k k' : κ} {v : ι → ℝ} :
    E.mean k' v - E.psi k' ≤ E.mean k v - E.psi k ↔
      E.psi k - E.psi k' ≤ ∑ i, (E.p k i - E.p k' i) * v i := by
  simp only [sub_mul, Finset.sum_sub_distrib, mean]
  constructor <;> intro h <;> linarith

/-- The two efforts `k'` and `k` as an information structure of Chapter 4: `k'` is "no effort". -/
def pair (E : EffortTable κ ι) (k' k : κ) : InfoStructure ι where
  p0 := E.p k'
  p1 := E.p k
  p0_nonneg := E.p_nonneg k'
  p1_nonneg := E.p_nonneg k
  p0_sum := E.p_sum k'
  p1_sum := E.p_sum k

/-- One incentive constraint and the participation constraint are the program of Chapter 4. -/
theorem pair_feasible_iff {k' k : κ} {v : ι → ℝ} :
    (E.pair k' k).LevelFeasible U (U0 + E.psi k') (E.psi k - E.psi k') v ↔
      (∀ i, v i ∈ U.levels) ∧ E.mean k' v - E.psi k' ≤ E.mean k v - E.psi k ∧
        U0 ≤ E.mean k v - E.psi k := by
  unfold InfoStructure.LevelFeasible
  simp only [pair, mean]
  refine and_congr_right fun _ => and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

theorem Induces.levels {k : κ} {t : ι → ℝ} (h : E.Induces U U0 k t) :
    E.LevelFeasible U U0 k fun i => U.u (t i) := ⟨fun i => U.u_mem _ (h.1 i), h.2⟩

theorem LevelFeasible.contract {k : κ} {v : ι → ℝ} (h : E.LevelFeasible U U0 k v) :
    E.Induces U U0 k fun i => U.h (v i) := by
  have h1 : (fun i => U.u (U.h (v i))) = v := funext fun i => U.u_h _ (h.1 i)
  refine ⟨fun i => U.h_mem _ (h.1 i), ?_⟩
  simp only [payoff, h1]
  exact h.2

theorem mean_h_u (k : κ) {t : ι → ℝ} (h : ∀ i, t i ∈ U.transfers) :
    E.mean k (fun i => U.h (U.u (t i))) = E.mean k t :=
  congrArg (E.mean k) (funext fun i => U.h_u _ (h i))

/-- The change of variables of p. 187. -/
theorem isCostMin_iff {k : κ} {t : ι → ℝ} (ht : ∀ i, t i ∈ U.transfers) :
    E.IsCostMin U U0 k t ↔ E.IsLevelMin U U0 k fun i => U.u (t i) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.levels, fun w hw => ?_⟩
    rw [mean_h_u k ht]
    exact h2 _ hw.contract
  · rintro ⟨h1, h2⟩
    have h3 := h1.contract
    have h4 : (fun i => U.h (U.u (t i))) = t := funext fun i => U.h_u _ (ht i)
    rw [h4] at h3
    refine ⟨h3, fun t' ht' => ?_⟩
    have := h2 _ ht'.levels
    rwa [mean_h_u k ht, mean_h_u k ht'.1] at this

theorem isLevelMin_iff {k : κ} {v : ι → ℝ} (hv : ∀ i, v i ∈ U.levels) :
    E.IsCostMin U U0 k (fun i => U.h (v i)) ↔ E.IsLevelMin U U0 k v := by
  rw [isCostMin_iff fun i => U.h_mem _ (hv i)]
  have h1 : (fun i => U.u (U.h (v i))) = v := funext fun i => U.u_h _ (hv i)
  rw [h1]

/-- **Page 188**: the second-best cost is at least the first-best cost `h(ψ_k)` (here with
reservation utility `U0`). -/
theorem cost_ge_firstBest {k : κ} {v : ι → ℝ} (hv : E.LevelFeasible U U0 k v)
    (hl : U0 + E.psi k ∈ U.levels) : U.h (U0 + E.psi k) ≤ E.mean k fun i => U.h (v i) := by
  have h := InfoStructure.jensen (P := E.pair k k) hv.1
  refine le_trans ((U.h_le_iff hl h.1).2 ?_) h.2
  have := hv.2.2
  simp only [mean, pair] at this ⊢
  linarith

/-- **Page 188**: the first-best cost of effort `k` is `h(ψ_k)`. -/
theorem firstBest_cost {k : κ} (hl : U0 + E.psi k ∈ U.levels) :
    E.Accepts U U0 k (fun _ => U.h (U0 + E.psi k)) ∧
      ∀ t, E.Accepts U U0 k t → U.h (U0 + E.psi k) ≤ E.mean k t := by
  refine ⟨⟨fun _ => U.h_mem _ hl, ?_⟩, fun t ht => ?_⟩
  · simp only [payoff, U.u_h _ hl, mean_const]; linarith
  · have h := InfoStructure.jensen (P := E.pair k k) fun i => U.u_mem _ (ht.1 i)
    have h2 := (U.h_le_iff hl h.1).2 (by
      have := ht.2
      simp only [payoff, mean, pair] at this ⊢
      linarith)
    have h3 := h2.trans h.2
    rw [← mean_h_u k ht.1]
    exact h3

/-- **Page 188**: if the agent is strictly risk averse, every outcome is possible and an incentive
constraint against an effort with a different disutility binds, then the second-best cost is
strictly above `h(ψ_k)`. -/
theorem cost_gt_firstBest (hU : U.RiskAverse) {k : κ} (hp : ∀ i, 0 < E.p k i) {v : ι → ℝ}
    (hv : E.LevelFeasible U U0 k v) (hl : U0 + E.psi k ∈ U.levels) {k' : κ}
    (hne : E.psi k' ≠ E.psi k) (hbind : E.mean k' v - E.psi k' = E.mean k v - E.psi k) :
    U.h (U0 + E.psi k) < E.mean k fun i => U.h (v i) := by
  have h := InfoStructure.jensen (P := E.pair k k) hv.1
  have h1 : U0 + E.psi k ≤ ∑ i, E.p k i * v i := by
    have := hv.2.2; simp only [mean] at this; linarith
  by_contra hcon
  have h2 : (E.pair k k).levelCost U v ≤ U.h (∑ i, (E.pair k k).p1 i * v i) :=
    le_trans (not_lt.1 hcon) ((U.h_le_iff hl h.1).2 h1)
  have h3 := InfoStructure.jensen_eq hU hp hv.1 h2
  have h4 : v = fun _ => ∑ j, (E.pair k k).p1 j * v j := funext h3
  rw [h4, mean_const, mean_const] at hbind
  exact hne (by linarith)

theorem LevelFeasible.mix {k : κ} {U1 : ℝ} {v w : ι → ℝ} (hv : E.LevelFeasible U U0 k v)
    (hw : E.LevelFeasible U U1 k w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    E.LevelFeasible U (a * U0 + b * U1) k fun i => a * v i + b * w i := by
  have hm : ∀ j, E.mean j (fun i => a * v i + b * w i) = a * E.mean j v + b * E.mean j w :=
    fun j => by rw [mean_add, mean_mul, mean_mul]
  have hb' : b = 1 - a := by linarith
  refine ⟨fun i => U.levels_convex (hv.1 i) (hw.1 i) ha hb hab, fun k' => ?_, ?_⟩
  · rw [hm, hm]
    have h1 := mul_le_mul_of_nonneg_left (hv.2.1 k') ha
    have h2 := mul_le_mul_of_nonneg_left (hw.2.1 k') hb
    subst hb'; linarith
  · rw [hm]
    have h1 := mul_le_mul_of_nonneg_left hv.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2.2 hb
    subst hb'; linarith

theorem levelCost_mix_le (k : κ) {v w : ι → ℝ} (hv : ∀ i, v i ∈ U.levels)
    (hw : ∀ i, w i ∈ U.levels) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    E.mean k (fun i => U.h (a * v i + b * w i)) ≤
      a * E.mean k (fun i => U.h (v i)) + b * E.mean k (fun i => U.h (w i)) := by
  rw [← mean_mul, ← mean_mul, ← mean_add]
  exact mean_mono k fun i => U.h_convex.2 (hv i) (hw i) ha hb hab

theorem levelCost_mix_lt (hU : U.RiskAverse) {k : κ} (hp : ∀ i, 0 < E.p k i) {v w : ι → ℝ}
    (hv : ∀ i, v i ∈ U.levels) (hw : ∀ i, w i ∈ U.levels) (hne : v ≠ w) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) :
    E.mean k (fun i => U.h (a * v i + b * w i)) <
      a * E.mean k (fun i => U.h (v i)) + b * E.mean k (fun i => U.h (w i)) := by
  rw [← mean_mul, ← mean_mul, ← mean_add]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
    (U.h_convex.2 (hv i) (hw i) ha.le hb.le hab) (E.p_nonneg k i)) ⟨j, Finset.mem_univ j, ?_⟩
  exact mul_lt_mul_of_pos_left (hU.2 (hv j) (hw j) hj ha hb hab) (hp j)

/-- The solution of `(P_k)` is unique when the agent is strictly risk averse. -/
theorem isLevelMin_unique (hU : U.RiskAverse) {k : κ} (hp : ∀ i, 0 < E.p k i) {v w : ι → ℝ}
    (hv : E.IsLevelMin U U0 k v) (hw : E.IsLevelMin U U0 k w) : v = w := by
  by_contra hne
  have h1 := levelCost_mix_lt hU hp hv.1.1 hw.1.1 hne (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := hv.1.mix hw.1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * U0 + 1 / 2 * U0 = U0 by ring] at h2
  have h3 := hv.2 _ h2
  have h4 := hw.2 _ hv.1
  linarith

/-- For probabilities `p` that are all positive, the profiles of utility levels with expected value
at least `m` and expected cost at most `K` form a compact set. -/
theorem isCompact_costSublevel (hU : U.RiskAverse) (hcl : U.ClosedSublevels) {k : κ}
    (hp : ∀ i, 0 < E.p k i) {a b : ℝ} (ha : a ∈ U.levels) (hb : b ∈ U.levels) (hab : a < b)
    (m K : ℝ) :
    IsCompact {v : ι → ℝ | (∀ i, v i ∈ U.levels) ∧ m ≤ E.mean k v ∧
      E.mean k (fun i => U.h (v i)) ≤ K} := by
  obtain ⟨k1, k2, c, hk1, hk12, hline⟩ := hU.two_slopes ha hb hab
  have hk : 0 < k2 - k1 := sub_pos.2 hk12
  set A := {v : ι → ℝ | (∀ i, v i ∈ U.levels) ∧ m ≤ E.mean k v ∧
    E.mean k (fun i => U.h (v i)) ≤ K} with hA
  -- the positive parts are bounded, hence so are the levels
  set R := (K + c - k1 * m) / (k2 - k1) with hR
  have hpos : ∀ v ∈ A, E.mean k (fun i => max (v i) 0) ≤ R := by
    rintro v ⟨hv, hm, hK⟩
    have h1 : E.mean k (fun i => (k1 * v i + (k2 - k1) * max (v i) 0) - c) ≤ K := by
      refine le_trans (mean_mono k fun i => ?_) hK
      obtain ⟨h2, h3⟩ := hline _ (hv i)
      rcases le_total (v i) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    rw [mean_sub, mean_add, mean_mul, mean_mul, mean_const] at h1
    rw [hR, le_div_iff₀ hk]
    have := mul_le_mul_of_nonneg_left hm hk1.le
    linarith
  have hup : ∀ v ∈ A, ∀ i, v i ≤ R / E.p k i := fun v hv i => by
    rw [le_div_iff₀ (hp i)]
    have h1 : E.p k i * max (v i) 0 ≤ E.mean k (fun i => max (v i) 0) :=
      Finset.single_le_sum (f := fun i => E.p k i * max (v i) 0)
        (fun j _ => mul_nonneg (hp j).le (le_max_right _ _)) (Finset.mem_univ i)
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (v i) 0) (hp i).le
    linarith [hpos v hv, mul_comm (v i) (E.p k i)]
  have hlow : ∀ v ∈ A, ∀ i, (m - R) / E.p k i ≤ v i := fun v hv i => by
    rw [div_le_iff₀ (hp i)]
    have h1 : E.p k i * (max (v i) 0 - v i) ≤ E.mean k (fun i => max (v i) 0 - v i) :=
      Finset.single_le_sum (f := fun i => E.p k i * (max (v i) 0 - v i))
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (le_max_left _ _))) (Finset.mem_univ i)
    rw [mean_sub] at h1
    have h2 := mul_nonneg (hp i).le (le_max_right (v i) 0)
    linarith [hpos v hv, hv.2.1, mul_comm (v i) (E.p k i)]
  -- the costs are bounded coordinate by coordinate
  set g : ι → ℝ := fun i => k1 * ((m - R) / E.p k i) - c with hg
  set Kb : ι → ℝ := fun i => g i + (K - E.mean k g) / E.p k i with hKb
  have hcap : ∀ v ∈ A, ∀ i, U.h (v i) ≤ Kb i := fun v hv i => by
    have h1 : ∀ j, g j ≤ U.h (v j) := fun j => by
      have h2 := (hline _ (hv.1 j)).1
      have h3 := mul_le_mul_of_nonneg_left (hlow v hv j) hk1.le
      simp only [hg]; linarith
    have h2 : E.p k i * (U.h (v i) - g i) ≤ E.mean k (fun i => U.h (v i) - g i) :=
      Finset.single_le_sum (f := fun j => E.p k j * (U.h (v j) - g j))
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (h1 j))) (Finset.mem_univ i)
    rw [mean_sub] at h2
    have h3 : U.h (v i) - g i ≤ (K - E.mean k g) / E.p k i := by
      rw [le_div_iff₀ (hp i)]; linarith [hv.2.2, mul_comm (U.h (v i) - g i) (E.p k i)]
    simp only [hKb]; linarith
  set D : Set (ι → ℝ) := (Set.univ.pi fun i => {x | x ∈ U.levels ∧ U.h x ≤ Kb i} ∩
    Set.Icc ((m - R) / E.p k i) (R / E.p k i)) with hD
  have hDc : IsCompact D := isCompact_univ_pi fun i => isCompact_Icc.inter_left (hcl (Kb i))
  have hsub : A ⊆ D := fun v hv i _ =>
    ⟨⟨hv.1 i, hcap v hv i⟩, hlow v hv i, hup v hv i⟩
  have hcont : ContinuousOn (fun v : ι → ℝ => E.mean k (fun i => U.h (v i))) D := by
    unfold mean
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    exact U.h_continuousOn.comp (continuous_apply i).continuousOn fun v hv =>
      (hv i (Set.mem_univ i)).1.1
  have hc1 : Continuous fun v : ι → ℝ => E.mean k v := by unfold mean; fun_prop
  have h1 : IsClosed (D ∩ (fun v : ι → ℝ => E.mean k (fun i => U.h (v i))) ⁻¹' Set.Iic K) :=
    hcont.preimage_isClosed_of_isClosed hDc.isClosed isClosed_Iic
  have hAeq : A = D ∩ ((fun v : ι → ℝ => E.mean k (fun i => U.h (v i))) ⁻¹' Set.Iic K) ∩
      {v | m ≤ E.mean k v} := by
    ext v
    refine ⟨fun hv => ⟨⟨hsub hv, hv.2.2⟩, hv.2.1⟩, fun hv => ⟨fun i => ?_, hv.2, hv.1.2⟩⟩
    exact (hv.1.1 i (Set.mem_univ i)).1.1
  rw [hAeq]
  exact (hDc.of_isClosed_subset h1 Set.inter_subset_left).inter_right
    (isClosed_le continuous_const hc1)

/-- **Existence** of a solution of `(P_k)`, for any set of alternative efforts. -/
theorem exists_isLevelMin (hU : U.RiskAverse) (hcl : U.ClosedSublevels) {k : κ}
    (hp : ∀ i, 0 < E.p k i) (hf : ∃ v, E.LevelFeasible U U0 k v) :
    ∃ v, E.IsLevelMin U U0 k v := by
  obtain ⟨v0, hv0⟩ := hf
  by_cases htwo : ∃ a ∈ U.levels, ∃ b ∈ U.levels, a < b
  · obtain ⟨a, ha, b, hb, hab⟩ := htwo
    have hA := isCompact_costSublevel hU hcl hp ha hb hab (U0 + E.psi k)
      (E.mean k (fun i => U.h (v0 i)))
    have hcl2 : IsClosed {v : ι → ℝ | ∀ k', E.mean k' v - E.psi k' ≤ E.mean k v - E.psi k} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k' => isClosed_le ?_ ?_ <;> · unfold mean; fun_prop
    have hB := hA.inter_right hcl2
    have hmem : ∀ v, E.LevelFeasible U U0 k v →
        E.mean k (fun i => U.h (v i)) ≤ E.mean k (fun i => U.h (v0 i)) →
          v ∈ {v : ι → ℝ | (∀ i, v i ∈ U.levels) ∧ U0 + E.psi k ≤ E.mean k v ∧
          E.mean k (fun i => U.h (v i)) ≤ E.mean k (fun i => U.h (v0 i))} ∩
          {v : ι → ℝ | ∀ k', E.mean k' v - E.psi k' ≤ E.mean k v - E.psi k} := by
      intro v hv hc
      have h1 : U0 + E.psi k ≤ E.mean k v := by linarith [hv.2.2]
      exact ⟨⟨hv.1, h1, hc⟩, hv.2.1⟩
    obtain ⟨v, hv, hmin⟩ := hB.exists_isMinOn ⟨v0, hmem v0 hv0 le_rfl⟩
      (f := fun v => E.mean k (fun i => U.h (v i))) (by
        unfold mean
        refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
        exact U.h_continuousOn.comp (continuous_apply i).continuousOn fun v hv => hv.1.1 i)
    refine ⟨v, ⟨hv.1.1, hv.2, by linarith [hv.1.2.1]⟩, fun w hw => ?_⟩
    rcases le_total (E.mean k (fun i => U.h (w i))) (E.mean k (fun i => U.h (v0 i))) with h | h
    · exact hmin (hmem w hw h)
    · exact le_trans (hmin (hmem v0 hv0 le_rfl)) h
  · push Not at htwo
    refine ⟨v0, hv0, fun w hw => le_of_eq ?_⟩
    have : v0 = w := funext fun i => le_antisymm (htwo _ (hw.1 i) _ (hv0.1 i))
      (htwo _ (hv0.1 i) _ (hw.1 i))
    rw [this]

/-- **Existence and uniqueness** of the optimal contract that induces effort `k` (pp. 187-188): it
is enough that some contract induces it. -/
theorem exists_isCostMin (hU : U.RiskAverse) (hcl : U.ClosedSublevels) {k : κ}
    (hp : ∀ i, 0 < E.p k i) (hf : ∃ t, E.Induces U U0 k t) : ∃! t, E.IsCostMin U U0 k t := by
  obtain ⟨t0, ht0⟩ := hf
  obtain ⟨v, hv⟩ := exists_isLevelMin hU hcl hp ⟨_, ht0.levels⟩
  refine ⟨fun i => U.h (v i), (isLevelMin_iff hv.1.1).2 hv, fun s hs => ?_⟩
  have h1 := isLevelMin_unique hU hp ((isCostMin_iff hs.1.1).1 hs) hv
  funext i
  rw [← h1, U.h_u _ (hs.1.1 i)]

end EffortTable

/-- **Farkas' lemma**: a linear functional that is nonnegative wherever the functionals `a j`,
`j ∈ s`, are nonnegative is a combination of them with nonnegative coefficients. -/
theorem farkas {V J : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset J) :
    ∀ (a : J → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ), (∀ z, (∀ j ∈ s, 0 ≤ a j z) → 0 ≤ L z) →
      ∃ c : J → ℝ, (∀ j, 0 ≤ c j) ∧ ∀ z, L z = ∑ j ∈ s, c j * a j z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a L h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun z => ?_⟩
    have h1 := h z (by simp)
    have h2 := h (-z) (by simp)
    rw [map_neg] at h2
    simp only [Finset.sum_empty]; linarith
  | insert k s hk ih =>
    intro a L h
    by_cases h0 : ∀ z, (∀ j ∈ s, 0 ≤ a j z) → 0 ≤ L z
    · obtain ⟨c, hc, hL⟩ := ih a L h0
      refine ⟨fun j => if j = k then 0 else c j, fun j => ?_, fun z => ?_⟩
      · by_cases hj : j = k
        · simp [hj]
        · simpa [hj] using hc j
      · rw [Finset.sum_insert hk, hL z]
        simp only [↓reduceIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have : j ≠ k := fun e => hk (e ▸ hj)
        simp [this]
    · push Not at h0
      obtain ⟨z1, hz1, hL1⟩ := h0
      have hneg : a k z1 < 0 := by
        by_contra hcon
        refine absurd (h z1 fun j hj => ?_) (not_le.2 hL1)
        rcases Finset.mem_insert.1 hj with e | hj
        · rw [e]; exact not_lt.1 hcon
        · exact hz1 j hj
      set d := -(a k z1) with hd
      have hdpos : 0 < d := by rw [hd]; linarith
      -- eliminate the direction `z1`
      let T : (V →ₗ[ℝ] ℝ) → V →ₗ[ℝ] ℝ := fun f => f + (f z1 / d) • a k
      have hT : ∀ f z, T f z = f (z + (a k z / d) • z1) := fun f z => by
        simp only [T, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul]
        ring
      obtain ⟨c, hc, hL⟩ := ih (fun j => T (a j)) (T L) fun z hz => by
        rw [hT]
        refine h _ fun j hj => ?_
        rcases Finset.mem_insert.1 hj with e | hj
        · subst e
          have : a j z + a j z / d * a j z1 = 0 := by
            rw [show a j z1 = -d by rw [hd]; ring]; field_simp; ring
          simp only [map_add, map_smul, smul_eq_mul]
          exact this.ge
        · have := hz j hj
          rwa [hT] at this
      have hq : 0 ≤ (∑ j ∈ s, c j * a j z1 - L z1) / d :=
        div_nonneg (by
          have := Finset.sum_nonneg fun j (hj : j ∈ s) => mul_nonneg (hc j) (hz1 j hj)
          linarith) hdpos.le
      refine ⟨fun j => if j = k then (∑ j ∈ s, c j * a j z1 - L z1) / d else c j,
        fun j => ?_, fun z => ?_⟩
      · by_cases hj : j = k
        · simpa [hj] using hq
        · simpa [hj] using hc j
      · have h1 := hL z
        simp only [T, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
        have h2 : ∑ j ∈ s, c j * (a j z + a j z1 / d * a k z) =
            ∑ j ∈ s, c j * a j z + (∑ j ∈ s, c j * a j z1) / d * a k z := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h2] at h1
        rw [Finset.sum_insert hk]
        have h3 : ∑ j ∈ s, (if j = k then (∑ j ∈ s, c j * a j z1 - L z1) / d else c j) * a j z =
            ∑ j ∈ s, c j * a j z := Finset.sum_congr rfl fun j hj => by
          have : j ≠ k := fun e => hk (e ▸ hj)
          simp [this]
        rw [h3]
        simp only [↓reduceIte]
        rw [sub_div, sub_mul]
        linarith

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# More than two levels of effort: first-order conditions and the choice of effort

Laffont and Martimort, Section 5.2.1 (pp. 187-188).

* `EffortTable.equation_5_3`: at an interior solution of `(P_k)` there are multipliers
  `λ_k^{k'} ≥ 0` with complementary slackness and `μ = E[1/u'] > 0`, so the participation
  constraint binds; `EffortTable.kt_sufficient`: the conditions are sufficient.
* `EffortTable.equation_5_4`: only the local downward constraint binds.
* `EffortTable.claim_5_local_approach`: with finitely many efforts, MLRP between `e_{k-1}` and
  `e_k` and convexity of the distribution function in effort make the program with the single
  constraint against `e_{k-1}` (a program of Chapter 4) equivalent to `(P_k)`.
* `EffortTable.secondBest_iff`, `EffortTable.exists_isSecondBest`: the second-best effort.
* `EffortTable.claim_5_strict_printed_false`: with a risk-neutral agent an incentive constraint may
  bind although the second-best cost equals the first-best cost.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The tangent of the inverse utility at an interior level lies below it. -/
theorem tangent_le {U : Utility} {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v w : ℝ}
    (hv : v ∈ interior U.levels) (hw : w ∈ U.levels) :
    U.h v + 1 / du (U.h v) * (w - v) ≤ U.h w := by
  have hd := U.hasDerivAt_h hdu hv
  have hvL := interior_subset hv
  rcases lt_trichotomy v w with h | h | h
  · have h1 := U.h_convex.le_slope_of_hasDerivAt hvL hw h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · subst h; simp
  · have h1 := U.h_convex.slope_le_of_hasDerivAt hw hvL h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

namespace EffortTable

variable {κ ι : Type*} [Fintype ι] {E : EffortTable κ ι} {U : Utility} {U0 : ℝ}

/-- The expectation under effort `k`, as a linear functional. -/
def meanL (E : EffortTable κ ι) (k : κ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := E.mean k
  map_add' := mean_add k
  map_smul' := mean_mul k

/-- **Equation (5.3)**, sufficiency (Laffont-Martimort, p. 188). Let `s i` be a slope of a line
that supports the inverse utility at `v i` (the slope `1/u'(t_i)` where `u` is differentiable). If
the first-order conditions hold with nonnegative multipliers and complementary slackness, the
feasible profile `v` solves `(P_k)`. -/
theorem kt_sufficient [Fintype κ] {k : κ} {v : ι → ℝ} (hv : E.LevelFeasible U U0 k v)
    {s : ι → ℝ} (hs : ∀ i, ∀ w ∈ U.levels, U.h (v i) + s i * (w - v i) ≤ U.h w)
    {lam : κ → ℝ} {mu : ℝ} (hlam : ∀ k', 0 ≤ lam k') (hmu : 0 ≤ mu)
    (hfoc : ∀ i, E.p k i * s i = mu * E.p k i + ∑ k', lam k' * (E.p k i - E.p k' i))
    (h1 : ∀ k', lam k' * (E.mean k v - E.psi k - (E.mean k' v - E.psi k')) = 0)
    (h2 : mu * (E.mean k v - E.psi k - U0) = 0) : E.IsLevelMin U U0 k v := by
  refine ⟨hv, fun w hw => ?_⟩
  have h3 : E.mean k (fun i => U.h (v i) + s i * (w i - v i)) ≤ E.mean k fun i => U.h (w i) :=
    mean_mono k fun i => hs i _ (hw.1 i)
  rw [mean_add] at h3
  have h4 : E.mean k (fun i => s i * (w i - v i)) =
      mu * (E.mean k w - E.mean k v) +
        ∑ k', lam k' * (E.mean k w - E.mean k v - (E.mean k' w - E.mean k' v)) := by
    simp only [← mean_sub]
    simp only [mean, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hfoc i, add_mul, Finset.sum_mul]
    refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k' _ => by ring)
  have h5 : 0 ≤ mu * (E.mean k w - E.mean k v) := by
    have := mul_nonneg hmu (sub_nonneg.2 hw.2.2)
    linarith
  have h6 : 0 ≤ ∑ k', lam k' * (E.mean k w - E.mean k v - (E.mean k' w - E.mean k' v)) := by
    refine Finset.sum_nonneg fun k' _ => ?_
    have := mul_nonneg (hlam k') (sub_nonneg.2 (hw.2.1 k'))
    linarith [h1 k']
  linarith

/-- **Equation (5.3)** (Laffont-Martimort, p. 188), necessity. At an interior solution of `(P_k)`
there are multipliers `λ_k^{k'} ≥ 0` of the incentive constraints (5.1) and `μ` of the
participation constraint (5.2), with complementary slackness, such that
`1/u'(t_{ik}) = μ + ∑_{k'} λ_k^{k'} (π_{ik} - π_{ik'}) / π_{ik}`. Moreover `μ = E[1/u'] > 0`; hence
the participation constraint binds. No constraint qualification and no strict risk aversion are
needed. -/
theorem equation_5_3 [Fintype κ] {du : ℝ → ℝ} (hdu : U.HasMarginal du) {k : κ}
    (hp : ∀ i, 0 < E.p k i) {v : ι → ℝ} (hv : E.IsLevelMin U U0 k v)
    (hint : ∀ i, v i ∈ interior U.levels) :
    ∃ (lam : κ → ℝ) (mu : ℝ), (∀ k', 0 ≤ lam k') ∧ 0 < mu ∧
      (∀ i, 1 / du (U.h (v i)) = mu + ∑ k', lam k' * ((E.p k i - E.p k' i) / E.p k i)) ∧
      (∀ k', lam k' * (E.mean k v - E.psi k - (E.mean k' v - E.psi k')) = 0) ∧
      E.mean k v - E.psi k = U0 ∧ mu = E.mean k fun i => 1 / du (U.h (v i)) := by
  classical
  set s : ι → ℝ := fun i => 1 / du (U.h (v i)) with hs
  -- the constraints as linear functionals, and their slacks
  let a : Option κ → (ι → ℝ) →ₗ[ℝ] ℝ := fun j => j.elim (E.meanL k) fun k' => E.meanL k - E.meanL k'
  let sl : Option κ → ℝ := fun j => j.elim (E.mean k v - E.psi k - U0)
    fun k' => E.mean k v - E.psi k - (E.mean k' v - E.psi k')
  have hsl : ∀ j, 0 ≤ sl j := fun j => by
    cases j with
    | none => exact sub_nonneg.2 hv.1.2.2
    | some k' => exact sub_nonneg.2 (hv.1.2.1 k')
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => E.mean k fun i => s i * z i
      map_add' := fun x y => by
        rw [← mean_add]; exact congrArg _ (funext fun i => by simp [mul_add])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul, ← mean_mul]
        exact congrArg _ (funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; ring) }
  obtain ⟨c, hc, hL⟩ := farkas (Finset.univ.filter fun j => sl j = 0) a L (by
    intro z hz
    -- move from `v` in the direction `z`
    have hd : HasDerivAt (fun x : ℝ => E.mean k fun i => U.h (v i + x * z i)) (L z) 0 := by
      change HasDerivAt (fun x : ℝ => ∑ i, E.p k i * U.h (v i + x * z i))
        (∑ i, E.p k i * (s i * z i)) 0
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
      have h1 : HasDerivAt (fun x : ℝ => v i + x * z i) (z i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z i)).const_add (v i)
      have h2 : HasDerivAt U.h (s i) (v i + 0 * z i) := by
        rw [zero_mul, add_zero]
        exact U.hasDerivAt_h hdu (hint i)
      exact h2.comp (0 : ℝ) h1
    have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        E.LevelFeasible U U0 k fun i => v i + x * z i := by
      have e1 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, v i + x * z i ∈ U.levels := by
        refine Filter.eventually_all.2 fun i => Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        have hcont : ContinuousAt (fun x : ℝ => v i + x * z i) 0 := by fun_prop
        have := hcont.preimage_mem_nhds (t := interior U.levels)
          (by simpa using isOpen_interior.mem_nhds (hint i))
        filter_upwards [this] with x hx using interior_subset hx
      have e2 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j, 0 ≤ sl j + x * a j z := by
        refine Filter.eventually_all.2 fun j => ?_
        rcases (hsl j).eq_or_lt with h | h
        · filter_upwards [self_mem_nhdsWithin] with x hx
          rw [← h, zero_add]
          exact mul_nonneg (Set.mem_Ioi.1 hx).le (hz j (by simp [← h]))
        · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
          have hcont : ContinuousAt (fun x : ℝ => sl j + x * a j z) 0 := by fun_prop
          have := hcont.eventually (lt_mem_nhds (by simpa using h : (0 : ℝ) < sl j + 0 * a j z))
          filter_upwards [this] with x hx using hx.le
      filter_upwards [e1, e2] with x h1 h2
      have hm : ∀ j, E.mean j (fun i => v i + x * z i) = E.mean j v + x * E.mean j z :=
        fun j => by rw [mean_add, mean_mul]
      refine ⟨h1, fun k' => ?_, ?_⟩
      · have := h2 (some k')
        simp only [sl, a, Option.elim, LinearMap.sub_apply] at this
        change 0 ≤ _ + x * (E.mean k z - E.mean k' z) at this
        rw [hm, hm]; linarith
      · have := h2 none
        simp only [sl, a, Option.elim] at this
        change 0 ≤ _ + x * E.mean k z at this
        rw [hm]; linarith
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
    have := hv.2 _ hx
    rw [smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 (Set.mem_Ioi.1 hx0).le) (sub_nonneg.2 ?_)
    simpa using this)
  -- read the multipliers off coordinate by coordinate
  set c' : Option κ → ℝ := fun j => if sl j = 0 then c j else 0 with hc'
  have hc0 : ∀ j, 0 ≤ c' j := fun j => by
    simp only [hc']; split_ifs
    · exact hc j
    · exact le_rfl
  have hcs : ∀ j, c' j * sl j = 0 := fun j => by
    simp only [hc']; split_ifs with h
    · rw [h, mul_zero]
    · rw [zero_mul]
  have hL2 : ∀ z, L z = c' none * E.mean k z + ∑ k', c' (some k') * (E.mean k z - E.mean k' z) := by
    intro z
    rw [hL z, Finset.sum_filter, Fintype.sum_option]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun k' _ => ?_)
    · simp only [hc']; split_ifs
      · rfl
      · rw [zero_mul]
    · simp only [hc']; split_ifs
      · rfl
      · rw [zero_mul]
  have hsingle : ∀ (j : κ) (i : ι), E.mean j (Pi.single i (1 : ℝ)) = E.p j i := fun j i => by
    simp [mean, Pi.single_apply]
  have hfoc : ∀ i, s i = c' none + ∑ k', c' (some k') * ((E.p k i - E.p k' i) / E.p k i) := by
    intro i
    have h1 := hL2 (Pi.single i 1)
    simp only [hsingle] at h1
    have h2 : L (Pi.single i 1) = E.p k i * s i := by
      change E.mean k (fun j => s j * (Pi.single i (1 : ℝ) : ι → ℝ) j) = _
      simp [mean, Pi.single_apply]
    rw [h2] at h1
    have hpi := (hp i).ne'
    have h3 : ∑ k', c' (some k') * ((E.p k i - E.p k' i) / E.p k i) =
        (∑ k', c' (some k') * (E.p k i - E.p k' i)) / E.p k i := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k' _ => by ring
    rw [h3]
    field_simp
    linarith
  have hmu : c' none = E.mean k s := by
    have h1 := hL2 fun _ => 1
    simp only [mean_const, sub_self, mul_zero, Finset.sum_const_zero, mul_one, add_zero] at h1
    rw [← h1]
    change E.mean k (fun i => s i * 1) = _
    simp
  have hmupos : 0 < c' none := by
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := E.p_sum k
      simp at this
    rw [hmu]
    exact Finset.sum_pos (fun i _ => mul_pos (hp i) (Utility.inv_marginal_pos hdu (hint i)))
      Finset.univ_nonempty
  refine ⟨fun k' => c' (some k'), c' none, fun k' => hc0 _, hmupos, hfoc, fun k' => hcs (some k'),
    ?_, hmu⟩
  have := (mul_eq_zero.1 (hcs none)).resolve_left hmupos.ne'
  change E.mean k v - E.psi k - U0 = 0 at this
  linarith

/-- **Equation (5.4)** (Laffont-Martimort, p. 188): if the only binding incentive constraint is the
one against `k'` (the local downward constraint: `k' = k - 1`), only its multiplier can differ from
zero. -/
theorem equation_5_4 [Finite κ] {du : ℝ → ℝ} (hdu : U.HasMarginal du) {k k' : κ} (hk : k' ≠ k)
    (hp : ∀ i, 0 < E.p k i) {v : ι → ℝ} (hv : E.IsLevelMin U U0 k v)
    (hint : ∀ i, v i ∈ interior U.levels)
    (hslack : ∀ j, j ≠ k → j ≠ k' → E.mean j v - E.psi j < E.mean k v - E.psi k) :
    ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 < mu ∧
      ∀ i, 1 / du (U.h (v i)) = mu + lam * ((E.p k i - E.p k' i) / E.p k i) := by
  have := Fintype.ofFinite κ
  obtain ⟨lam, mu, h1, h2, h3, h4, -, -⟩ := equation_5_3 hdu hp hv hint
  refine ⟨lam k', mu, h1 k', h2, fun i => ?_⟩
  rw [h3 i, Finset.sum_eq_single k']
  · intro j _ hj
    by_cases hjk : j = k
    · subst hjk; simp
    · have := (mul_eq_zero.1 (h4 j)).resolve_right (sub_pos.2 (hslack j hjk hj)).ne'
      rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The choice of effort -/

/-- **Page 188**: the second-best effort `e^SB = arg max_k (∑ᵢ π_{ik} Sᵢ - C_k^SB)`. Let `t k` be a
cost-minimizing contract for every effort `k` that some contract induces. Then effort `k` is
second-best optimal if and only if it can be induced and maximizes expected return net of the
second-best cost among the efforts that can be induced. -/
theorem secondBest_iff {t : κ → ι → ℝ}
    (ht : ∀ k, (∃ s, E.Induces U U0 k s) → E.IsCostMin U U0 k (t k)) (S : ι → ℝ) (k : κ) :
    (∃ s, E.IsSecondBest U U0 S k s) ↔ (∃ s, E.Induces U U0 k s) ∧
      ∀ k', (∃ s, E.Induces U U0 k' s) →
        E.mean k' S - E.mean k' (t k') ≤ E.mean k S - E.mean k (t k) := by
  constructor
  · rintro ⟨s, hs, hopt⟩
    refine ⟨⟨s, hs⟩, fun k' hk' => ?_⟩
    have h1 := hopt k' _ (ht k' hk').1
    have h2 := (ht k ⟨s, hs⟩).2 s hs
    rw [profit_eq, profit_eq] at h1
    linarith
  · rintro ⟨hk, h⟩
    refine ⟨t k, (ht k hk).1, fun k' s hs => ?_⟩
    have h1 := h k' ⟨s, hs⟩
    have h2 := (ht k' ⟨s, hs⟩).2 s hs
    rw [profit_eq, profit_eq]
    linarith

/-- In a second-best optimum the contract minimizes the cost of the effort it induces. -/
theorem IsSecondBest.isCostMin {S : ι → ℝ} {k : κ} {t : ι → ℝ} (h : E.IsSecondBest U U0 S k t) :
    E.IsCostMin U U0 k t :=
  ⟨h.1, fun t' ht' => by have := h.2 k t' ht'; rw [profit_eq, profit_eq] at this; linarith⟩

/-- **Existence** of a second-best optimum with finitely many efforts, when some effort can be
induced (footnote 5: there may be several maximizers). -/
theorem exists_isSecondBest [Finite κ] (hU : U.RiskAverse) (hcl : U.ClosedSublevels)
    (hp : ∀ k i, 0 < E.p k i) (hf : ∃ k t, E.Induces U U0 k t) (S : ι → ℝ) :
    ∃ k t, E.IsSecondBest U U0 S k t := by
  classical
  have h1 : ∀ k, ∃ t, (∃ s, E.Induces U U0 k s) → E.IsCostMin U U0 k t := fun k => by
    by_cases h : ∃ s, E.Induces U U0 k s
    · obtain ⟨t, ht, -⟩ := exists_isCostMin hU hcl (hp k) h
      exact ⟨t, fun _ => ht⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose t ht using h1
  obtain ⟨k0, hk0⟩ := hf
  obtain ⟨k, hk, hmax⟩ := Set.exists_max_image {k | ∃ s, E.Induces U U0 k s}
    (fun k => E.mean k S - E.mean k (t k)) (Set.toFinite _) ⟨k0, hk0⟩
  obtain ⟨s, hs⟩ := (secondBest_iff ht S k).2 ⟨hk, hmax⟩
  exact ⟨k, s, hs⟩

/-- **The first-best effort** (p. 188) maximizes `∑ᵢ π_{ik} Sᵢ - h(ψ_k)`. -/
theorem firstBest_iff (hl : ∀ k, U0 + E.psi k ∈ U.levels) (S : ι → ℝ) (k : κ) :
    (∃ s, E.IsFirstBest U U0 S k s) ↔
      ∀ k', E.mean k' S - U.h (U0 + E.psi k') ≤ E.mean k S - U.h (U0 + E.psi k) := by
  constructor
  · rintro ⟨s, hs, hopt⟩ k'
    have h1 := hopt k' _ (firstBest_cost (hl k')).1
    have h2 := (firstBest_cost (hl k)).2 s hs
    rw [profit_eq, profit_eq, mean_const] at h1
    linarith
  · intro h
    refine ⟨_, (firstBest_cost (hl k)).1, fun k' s hs => ?_⟩
    have h1 := h k'
    have h2 := (firstBest_cost (hl k')).2 s hs
    rw [profit_eq, profit_eq, mean_const]
    linarith

/-! ### Validity of the local approach -/

omit [Fintype ι] in
/-- Abel summation: if the partial sums of `G` over initial segments of `s` are nonnegative, then
`∑ G_i v_i ≤ c ∑ G_i` for nondecreasing `v` bounded by `c`. -/
theorem abel_le [LinearOrder ι] {v : ι → ℝ} (hv : Monotone v) {G : ι → ℝ} (s : Finset ι) :
    ∀ c, (∀ i ∈ s, v i ≤ c) → (∀ q ∈ s, 0 ≤ ∑ i ∈ s.filter (· ≤ q), G i) →
      ∑ i ∈ s, G i * (v i - c) ≤ 0 := by
  induction s using Finset.induction_on_max with
  | empty => intro c _ _; simp
  | insert a s hmax ih =>
    intro c hc hG
    have ha : a ∉ s := fun h => lt_irrefl _ (hmax a h)
    have h1 := ih (v a) (fun i hi => hv (hmax i hi).le) fun q hq => by
      have := hG q (Finset.mem_insert_of_mem hq)
      simpa [Finset.filter_insert, not_le.2 (hmax q hq)] using this
    have h2 : 0 ≤ ∑ i ∈ insert a s, G i := by
      have := hG a (Finset.mem_insert_self a s)
      rwa [Finset.filter_true_of_mem] at this
      intro i hi
      rcases Finset.mem_insert.1 hi with e | hi
      · exact e.le
      · exact (hmax i hi).le
    have h3 : ∑ i ∈ insert a s, G i * (v i - c) =
        ∑ i ∈ s, G i * (v i - v a) + (v a - c) * ∑ i ∈ insert a s, G i := by
      have h4 : ∑ i ∈ s, G i * (v i - c) =
          ∑ i ∈ s, G i * (v i - v a) + (v a - c) * ∑ i ∈ s, G i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h4]; ring
    rw [h3]
    have := mul_nonneg (sub_nonneg.2 (hc a (Finset.mem_insert_self a s))) h2
    linarith

/-- The distribution function of output under effort `k`. -/
def cdf [LinearOrder ι] (E : EffortTable κ ι) (k : κ) (q : ι) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ q), E.p k i

/-- **Page 188** (Grossman and Hart 1983): validity of the local approach with finitely many
efforts and outcomes. Let `e k` be the size of effort `k`. Suppose that the disutility and the
distribution function of output at every output are convex in effort (stated for three efforts), and
that MLRP holds between `e_{k'}` and `e_k`, where `k'` is the effort just below `k`. Let `v` be an
interior solution of the program with the single incentive constraint against `k'`, which is a
program of Chapter 4. Then `v` is nondecreasing and it solves `(P_k)`; and it is the only solution
of `(P_k)`. -/
theorem claim_5_local_approach [LinearOrder ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {e : κ → ℝ} {k k' : κ} (hk : e k' < e k) (hpsi : E.psi k' < E.psi k)
    (hgap : ∀ j, e j ≤ e k' ∨ e k ≤ e j)
    (hcpsi : ∀ a b c, e a ≤ e b → e b ≤ e c →
      (e c - e a) * E.psi b ≤ (e c - e b) * E.psi a + (e b - e a) * E.psi c)
    (hcdf : ∀ a b c q, e a ≤ e b → e b ≤ e c →
      (e c - e a) * E.cdf b q ≤ (e c - e b) * E.cdf a q + (e b - e a) * E.cdf c q)
    (hp : ∀ i, 0 < E.p k i) (hmlrp : (E.pair k' k).MLRP) {v : ι → ℝ}
    (hv : (E.pair k' k).IsLevelMin U (U0 + E.psi k') (E.psi k - E.psi k') v)
    (hint : ∀ i, v i ∈ interior U.levels) :
    Monotone v ∧ E.IsLevelMin U U0 k v ∧ ∀ w, E.IsLevelMin U U0 k w → w = v := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := E.p_sum k
    simp at this
  have hψ : 0 < E.psi k - E.psi k' := sub_pos.2 hpsi
  obtain ⟨lam, mu, hlam, -, hfoc, -⟩ :=
    InfoStructure.equation_4_46_4_48 hU hdu (P := E.pair k' k) hp hψ hv hint
  have hmono : Monotone v := fun i j hij => by
    by_contra hcon
    have h1 := (Utility.inv_marginal_lt_iff hU hdu (hint j) (hint i)).2 (not_le.1 hcon)
    rw [hfoc, hfoc] at h1
    have := mul_le_mul_of_nonneg_left (hmlrp hij) hlam.le
    linarith
  have hbind := InfoStructure.ic_binds hU (P := E.pair k' k) hp hψ hv
  have hb : E.mean k v - E.psi k = E.mean k' v - E.psi k' := by
    rw [InfoStructure.sum_dp_mul] at hbind
    simp only [pair] at hbind
    simp only [mean]; linarith
  -- the agent's utility is concave in effort
  have hconc : ∀ a b c, e a ≤ e b → e b ≤ e c →
      (e c - e b) * E.mean a v + (e b - e a) * E.mean c v ≤ (e c - e a) * E.mean b v := by
    intro a b c hab hbc
    set G : ι → ℝ := fun i =>
      (e c - e b) * E.p a i + (e b - e a) * E.p c i - (e c - e a) * E.p b i with hG
    obtain ⟨m, hm⟩ := Finite.exists_max (α := ι) v
    have h1 := abel_le hmono (G := G) Finset.univ (v m) (fun i _ => hm i) fun q _ => by
      simp only [hG, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have := hcdf a b c q hab hbc
      simp only [cdf] at this
      linarith
    have h2 : ∑ i, G i * (v i - v m) =
        (e c - e b) * E.mean a v + (e b - e a) * E.mean c v - (e c - e a) * E.mean b v := by
      have e1 : ∑ i, G i * (v i - v m) = (e c - e b) * (E.mean a fun i => v i - v m) +
          (e b - e a) * (E.mean c fun i => v i - v m) -
            (e c - e a) * E.mean b fun i => v i - v m := by
        simp only [mean, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [hG]; ring
      rw [e1, mean_sub, mean_sub, mean_sub, mean_const, mean_const, mean_const]; ring
    linarith
  have hic : ∀ j, E.mean j v - E.psi j ≤ E.mean k v - E.psi k := by
    intro j
    rcases hgap j with h | h
    · have h1 := hconc j k' k h hk.le
      have h2 := hcpsi j k' k h hk.le
      have h3 : 0 < e k - e k' := sub_pos.2 hk
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) h3
      have h4 : (e k - e j) * (E.mean k v - E.psi k) = (e k - e j) * (E.mean k' v - E.psi k') := by
        rw [hb]
      linarith
    · have h1 := hconc k' k j hk.le h
      have h2 := hcpsi k' k j hk.le h
      have h3 : 0 < e k - e k' := sub_pos.2 hk
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.1 hcon) h3
      have h4 : (e j - e k) * (E.mean k v - E.psi k) = (e j - e k) * (E.mean k' v - E.psi k') := by
        rw [hb]
      linarith
  have hfeas := pair_feasible_iff.1 hv.1
  have hmin : E.IsLevelMin U U0 k v :=
    ⟨⟨hfeas.1, hic, hfeas.2.2⟩, fun w hw => hv.2 w (pair_feasible_iff.2 ⟨hw.1, hw.2.1 k', hw.2.2⟩)⟩
  exact ⟨hmono, hmin, fun w hw => isLevelMin_unique hU hp hw hmin⟩

end EffortTable

/-! ### Two efforts -/

/-- The two-effort model of Chapter 4 as an effort table. -/
def tableOf {ι : Type*} [Fintype ι] (P : InfoStructure ι) (psi : ℝ) : EffortTable Bool ι where
  p := fun e => if e then P.p1 else P.p0
  psi := fun e => if e then psi else 0
  p_nonneg := fun e i => by cases e; exacts [P.p0_nonneg i, P.p1_nonneg i]
  p_sum := fun e => by cases e; exacts [P.p0_sum, P.p1_sum]

theorem tableOf_feasible_iff {ι : Type*} [Fintype ι] {P : InfoStructure ι} {psi : ℝ} {U : Utility}
    {U0 : ℝ} {v : ι → ℝ} :
    (tableOf P psi).LevelFeasible U U0 true v ↔ P.LevelFeasible U U0 psi v := by
  simp only [EffortTable.LevelFeasible, InfoStructure.LevelFeasible, EffortTable.mean, tableOf,
    Bool.forall_bool, ↓reduceIte, Bool.false_eq_true, sub_zero, le_refl, and_true]

/-- With two efforts the program of p. 187 is that of Chapter 4. -/
theorem tableOf_isLevelMin_iff {ι : Type*} [Fintype ι] {P : InfoStructure ι} {psi : ℝ}
    {U : Utility} {U0 : ℝ} {v : ι → ℝ} :
    (tableOf P psi).IsLevelMin U U0 true v ↔ P.IsLevelMin U U0 psi v := by
  unfold EffortTable.IsLevelMin InfoStructure.IsLevelMin
  simp only [tableOf_feasible_iff]
  rfl

/-- **Page 188, as printed, is false for a risk-neutral agent**, whom the assumption `u'' ≤ 0` of
p. 187 allows: the incentive constraint binds at an optimum of the two-effort model, and the
second-best cost equals the first-best cost. -/
theorem claim_5_strict_printed_false (B : Binary) :
    let E := tableOf B.toInfo B.psi
    ∃ v, E.IsLevelMin riskNeutral 0 true v ∧
      E.mean false v - E.psi false = E.mean true v - E.psi true ∧ E.psi false < E.psi true ∧
      E.mean true (fun i => riskNeutral.h (v i)) = riskNeutral.h (0 + E.psi true) := by
  intro E
  have hb : (B.binding 0).InSet riskNeutral.levels := ⟨Set.mem_univ _, Set.mem_univ _⟩
  have h1 := B.binding_isCostMin (U := riskNeutral) (U0 := 0) hb
  have h2 : B.toInfo.IsCostMin riskNeutral 0 B.psi (B.binding 0).toFun :=
    Binary.isCostMin_iff_info.1 h1
  have h3 : B.toInfo.IsLevelMin riskNeutral 0 B.psi (B.binding 0).toFun :=
    (InfoStructure.isLevelMin_iff (v := (B.binding 0).toFun) fun _ => Set.mem_univ _).1 h2
  have h4 := B.binding_constraints 0
  have h5 : E.mean false (B.binding 0).toFun = (B.binding 0).mean B.p0 := B.toInfo_sum0 _
  have h6 : E.mean true (B.binding 0).toFun = (B.binding 0).mean B.p1 := B.toInfo_sum1 _
  have e0 : E.psi false = 0 := rfl
  have e1 : E.psi true = B.psi := rfl
  refine ⟨(B.binding 0).toFun, tableOf_isLevelMin_iff.2 h3, ?_, by rw [e0, e1]; exact B.psi_pos, ?_⟩
  · rw [h5, h6, e0, e1]; linarith [h4.1]
  · change E.mean true (B.binding 0).toFun = 0 + E.psi true
    rw [h6, e1, B.binding_mean]

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Three efforts and two outcomes: the second-best effort can exceed the first-best effort

Laffont and Martimort, pp. 188-190, Proposition 5.1. Efforts `e₀ < e₁ < e₂` give the high output
with probabilities `π₀ < π₁ < π₂` at disutilities `0 < ψ₁ < ψ₂` (`ThreeEfforts`).

* `ThreeEfforts.equation_5_5`: the first-best effort is `e₁` alone.
* `ThreeEfforts.equation_5_6_5_7`: `e₁` can be induced if and only if its two bounds on the utility
  spread are compatible; `ThreeEfforts.equation_5_8_5_9`: the program for `e₂`.
* `ThreeEfforts.equation_5_10`: the second-best cost of `e₂`, with the unique optimal contract.
* `ThreeEfforts.proposition_5_1`: under (5.5), (5.11) and the failure of (5.6)-(5.7), the first-best
  effort is `e₁` and the second-best effort is `e₂`, among all efforts and contracts;
  `proposition_5_1_instance`: a model where all conditions hold.
* `ThreeEfforts.claim_5_returns_exist_iff`: when such returns exist;
  `claim_5_returns_printed_false`: not always.
* `claim_5_local_approach_instance`: an instance of the local approach of p. 188.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The model of p. 189: three efforts and two outcomes. -/
structure ThreeEfforts where
  /-- The probability of the high output under `e₀`. -/
  p0 : ℝ
  /-- The probability of the high output under `e₁`. -/
  p1 : ℝ
  /-- The probability of the high output under `e₂`. -/
  p2 : ℝ
  /-- The disutility of `e₁`. -/
  psi1 : ℝ
  /-- The disutility of `e₂`. -/
  psi2 : ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt : p0 < p1
  p1_lt : p1 < p2
  p2_lt : p2 < 1
  psi1_pos : 0 < psi1
  psi_lt : psi1 < psi2

namespace ThreeEfforts

variable (M : ThreeEfforts)

/-- The probability of the high output under each effort. -/
def prob (k : Fin 3) : ℝ := ![M.p0, M.p1, M.p2] k

theorem prob_mem (k : Fin 3) : 0 ≤ M.prob k ∧ M.prob k ≤ 1 := by
  have h1 := M.p0_nonneg
  have h2 := M.p0_lt
  have h3 := M.p1_lt
  have h4 := M.p2_lt
  fin_cases k <;> simp only [prob] <;> constructor <;> simp <;> linarith

/-- The model as an effort table; the outcome `true` is the high output. -/
def table : EffortTable (Fin 3) Bool where
  p := fun k b => if b then M.prob k else 1 - M.prob k
  psi := ![0, M.psi1, M.psi2]
  p_nonneg := fun k b => by
    cases b
    · simpa using (M.prob_mem k).2
    · simpa using (M.prob_mem k).1
  p_sum := fun k => by simp

/-- Efforts `e₀` and `e₂` as a model of Chapter 4. -/
def ends : Binary where
  p0 := M.p0
  p1 := M.p2
  psi := M.psi2
  p0_nonneg := M.p0_nonneg
  p0_lt_p1 := M.p0_lt.trans M.p1_lt
  p1_lt_one := M.p2_lt
  psi_pos := M.psi1_pos.trans M.psi_lt

theorem mean_eq (k : Fin 3) (v : Bool → ℝ) :
    M.table.mean k v = M.prob k * v true + (1 - M.prob k) * v false := by
  simp [EffortTable.mean, table]

variable {M} {U : Utility} {U0 : ℝ}

theorem levelFeasible_iff {k : Fin 3} {v : Bool → ℝ} :
    M.table.LevelFeasible U U0 k v ↔ (v true ∈ U.levels ∧ v false ∈ U.levels) ∧
      (M.p0 * v true + (1 - M.p0) * v false ≤
          M.prob k * v true + (1 - M.prob k) * v false - M.table.psi k ∧
        M.p1 * v true + (1 - M.p1) * v false - M.psi1 ≤
          M.prob k * v true + (1 - M.prob k) * v false - M.table.psi k ∧
        M.p2 * v true + (1 - M.p2) * v false - M.psi2 ≤
          M.prob k * v true + (1 - M.prob k) * v false - M.table.psi k) ∧
      U0 ≤ M.prob k * v true + (1 - M.prob k) * v false - M.table.psi k := by
  unfold EffortTable.LevelFeasible
  simp only [mean_eq, Bool.forall_bool, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp only [and_comm (a := v false ∈ U.levels)]
  simp [table, prob]

/-- **Equations (5.6)-(5.7)** (Laffont-Martimort, p. 189). The effort `e₁` is a best choice of the
agent if and only if the utility spread lies between the two bounds. Hence it cannot be induced when
`(ψ₂ - ψ₁)/(π₂ - π₁) < ψ₁/(π₁ - π₀)`; otherwise it can, if every utility level is available. -/
theorem equation_5_6_5_7 :
    (∀ v : Bool → ℝ, M.table.LevelFeasible U U0 1 v →
      M.psi1 / (M.p1 - M.p0) ≤ v true - v false ∧
        v true - v false ≤ (M.psi2 - M.psi1) / (M.p2 - M.p1)) ∧
    ((M.psi2 - M.psi1) / (M.p2 - M.p1) < M.psi1 / (M.p1 - M.p0) →
      ∀ t, ¬ M.table.Induces U U0 1 t) ∧
    (U.levels = Set.univ → M.psi1 / (M.p1 - M.p0) ≤ (M.psi2 - M.psi1) / (M.p2 - M.p1) →
      ∃ t, M.table.Induces U U0 1 t) := by
  have h1 := sub_pos.2 M.p0_lt
  have h2 := sub_pos.2 M.p1_lt
  have key : ∀ v : Bool → ℝ, M.table.LevelFeasible U U0 1 v →
      M.psi1 / (M.p1 - M.p0) ≤ v true - v false ∧
        v true - v false ≤ (M.psi2 - M.psi1) / (M.p2 - M.p1) := by
    intro v hv
    obtain ⟨-, ⟨a, -, b⟩, -⟩ := levelFeasible_iff.1 hv
    simp only [prob, table, Matrix.cons_val_one, Matrix.cons_val_zero] at a b
    rw [div_le_iff₀ h1, le_div_iff₀ h2]
    constructor <;> nlinarith
  refine ⟨key, fun h t ht => ?_, fun hL h => ?_⟩
  · have := key _ ht.levels
    linarith
  · set d := M.psi1 / (M.p1 - M.p0) with hd
    have e1 : d * (M.p1 - M.p0) = M.psi1 := div_mul_cancel₀ _ h1.ne'
    rw [le_div_iff₀ h2] at h
    refine ⟨_, EffortTable.LevelFeasible.contract
      (v := fun b => if b then U0 + M.psi1 + d else U0 + M.psi1 + d - d) (levelFeasible_iff.2 ?_)⟩
    simp only [hL, Set.mem_univ, prob, table, Matrix.cons_val_one, Matrix.cons_val_zero, ite_true,
      Bool.false_eq_true, ite_false, and_self, true_and]
    have h3 : 0 < d := div_pos M.psi1_pos h1
    have h4 : 0 < M.p1 := M.p0_nonneg.trans_lt M.p0_lt
    have h5 := mul_pos h4 h3
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> nlinarith

/-- **Equations (5.8)-(5.9)** (Laffont-Martimort, p. 189): the program for effort `e₂`. -/
theorem equation_5_8_5_9 {v : Bool → ℝ} :
    M.table.LevelFeasible U U0 2 v ↔ (v true ∈ U.levels ∧ v false ∈ U.levels) ∧
      max ((M.psi2 - M.psi1) / (M.p2 - M.p1)) (M.psi2 / (M.p2 - M.p0)) ≤ v true - v false ∧
      U0 ≤ M.p2 * v true + (1 - M.p2) * v false - M.psi2 := by
  have h1 := sub_pos.2 (M.p0_lt.trans M.p1_lt)
  have h2 := sub_pos.2 M.p1_lt
  rw [levelFeasible_iff, max_le_iff, div_le_iff₀ h2, div_le_iff₀ h1]
  have e1 : M.prob 2 = M.p2 := rfl
  have e2 : M.table.psi 2 = M.psi2 := rfl
  rw [e1, e2]
  refine and_congr_right fun _ => and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨a, b, -⟩; constructor <;> nlinarith
  · rintro ⟨a, b⟩; refine ⟨?_, ?_, le_rfl⟩ <;> nlinarith

/-- When `e₁` cannot be induced, the bound (5.8) is the one against `e₀`. -/
theorem slope_lt (h : (M.psi2 - M.psi1) / (M.p2 - M.p1) ≤ M.psi1 / (M.p1 - M.p0)) :
    (M.psi2 - M.psi1) / (M.p2 - M.p1) ≤ M.psi2 / (M.p2 - M.p0) := by
  have h1 := sub_pos.2 (M.p0_lt.trans M.p1_lt)
  have h2 := sub_pos.2 M.p1_lt
  have h3 := sub_pos.2 M.p0_lt
  rw [div_le_div_iff₀ h2 h3] at h
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- **Equation (5.10)** (Laffont-Martimort, p. 189): if `(ψ₂ - ψ₁)/(π₂ - π₁) ≤ ψ₂/(π₂ - π₀)`, the
program for `e₂` is the two-effort program of Chapter 4 with efforts `e₀` and `e₂`. Hence the
contract with both constraints binding is the unique optimal contract that induces `e₂`, at the
printed cost. The two utility levels must be available. -/
theorem equation_5_10 (hU : U.RiskAverse) (hb : (M.ends.binding U0).InSet U.levels)
    (h : (M.psi2 - M.psi1) / (M.p2 - M.p1) ≤ M.psi2 / (M.p2 - M.p0)) :
    M.table.IsCostMin U U0 2 (M.ends.bindingContract U U0).toFun ∧
      (∀ t, M.table.IsCostMin U U0 2 t → t = (M.ends.bindingContract U U0).toFun) ∧
      M.table.mean 2 (M.ends.bindingContract U U0).toFun = M.ends.secondBestCost U U0 ∧
      M.ends.secondBestCost U U0 =
        M.p2 * U.h (U0 + M.psi2 + (1 - M.p2) * (M.psi2 / (M.p2 - M.p0))) +
          (1 - M.p2) * U.h (U0 + M.psi2 - M.p2 * (M.psi2 / (M.p2 - M.p0))) := by
  have hiff : ∀ v : Bool → ℝ, M.table.LevelFeasible U U0 2 v ↔
      M.ends.LevelFeasible U U0 ⟨v true, v false⟩ := by
    intro v
    rw [equation_5_8_5_9, max_eq_right h]
    unfold Binary.LevelFeasible
    rw [M.ends.level_ic_iff]
    rfl
  have hcost : ∀ c : Pair, M.table.mean 2 c.toFun = c.mean M.p2 := fun c => by
    rw [mean_eq]; rfl
  have h44 := M.ends.proposition_4_4 (U0 := U0) hU hb
  have hind : ∀ t : Bool → ℝ, M.table.Induces U U0 2 t →
      M.ends.IncentiveFeasible U U0 ⟨t true, t false⟩ := by
    intro t ht
    have h1 := (hiff _).1 ht.levels
    have h2 := Binary.LevelFeasible.contract h1
    have h3 : (Pair.map U.h ⟨U.u (t true), U.u (t false)⟩) = ⟨t true, t false⟩ := by
      ext
      · exact U.h_u _ (ht.1 true)
      · exact U.h_u _ (ht.1 false)
    rwa [h3] at h2
  have hfun : ∀ t : Bool → ℝ, (Pair.mk (t true) (t false)).toFun = t := fun t => by
    funext b; cases b <;> rfl
  have hfeas : M.table.Induces U U0 2 (M.ends.bindingContract U U0).toFun := by
    have h1 : M.table.LevelFeasible U U0 2 (M.ends.binding U0).toFun :=
      (hiff _).2 (M.ends.binding_levelFeasible hb)
    have h2 := h1.contract
    have h3 : (fun i => U.h ((M.ends.binding U0).toFun i)) =
        (M.ends.bindingContract U U0).toFun := by
      funext b; cases b <;> rfl
    rwa [h3] at h2
  have hmin : M.table.IsCostMin U U0 2 (M.ends.bindingContract U U0).toFun := by
    refine ⟨hfeas, fun t ht => ?_⟩
    have h1 := h44.1.2 _ (hind t ht)
    rw [hcost, ← hfun t, hcost]
    exact h1
  refine ⟨hmin, fun t ht => ?_, ?_, rfl⟩
  · have h1 : M.ends.IsCostMin U U0 ⟨t true, t false⟩ := by
      refine ⟨hind t ht.1, fun c hc => ?_⟩
      have h2 := h44.1.2 c hc
      have h3 := ht.2 _ hfeas
      rw [hcost, ← hfun t, hcost] at h3
      exact h3.trans h2
    rw [← h44.2.1 _ h1, hfun]
  · rw [hcost]; rfl

/-- **Equation (5.5)** (Laffont-Martimort, p. 189): under complete information `e₁` is the only
optimal effort if and only if the returns satisfy (5.5). -/
theorem equation_5_5 (hn : U.Normalized) (h1 : M.psi1 ∈ U.levels) (h2 : M.psi2 ∈ U.levels)
    (S : Pair) :
    (U.h M.psi1 / (M.p1 - M.p0) < S.hi - S.lo ∧
        S.hi - S.lo < (U.h M.psi2 - U.h M.psi1) / (M.p2 - M.p1)) ↔
      (∃ t, M.table.IsFirstBest U 0 S.toFun 1 t) ∧
        ∀ k t, M.table.IsFirstBest U 0 S.toFun k t → k = 1 := by
  have d1 := sub_pos.2 M.p0_lt
  have d2 := sub_pos.2 M.p1_lt
  have hl : ∀ k, (0 : ℝ) + M.table.psi k ∈ U.levels := by
    intro k
    fin_cases k
    · simpa [table] using hn.zero_level
    · simpa [table] using h1
    · simpa [table] using h2
  have hiff := fun k => M.table.firstBest_iff (U := U) (U0 := 0) hl S.toFun k
  have e0 : M.table.psi 0 = 0 := rfl
  have e1 : M.table.psi 1 = M.psi1 := rfl
  have e2 : M.table.psi 2 = M.psi2 := rfl
  have hm : ∀ k, M.table.mean k S.toFun = S.lo + M.prob k * (S.hi - S.lo) := fun k => by
    rw [mean_eq]; simp only [Pair.toFun, ite_true, Bool.false_eq_true, ite_false]; ring
  have q0 : M.prob 0 = M.p0 := rfl
  have q1 : M.prob 1 = M.p1 := rfl
  have q2 : M.prob 2 = M.p2 := rfl
  simp only [hm, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, q0, q1, q2, e0, e1, e2, zero_add, hn.h_zero] at hiff
  rw [div_lt_iff₀ d1, lt_div_iff₀ d2]
  set D := S.hi - S.lo
  obtain ⟨i0, i1, i2⟩ := hiff
  constructor
  · rintro ⟨a, b⟩
    have g1 : ∃ t, M.table.IsFirstBest U 0 S.toFun 1 t :=
      i1.2 (by refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
    refine ⟨g1, fun k t ht => ?_⟩
    fin_cases k
    · have h := i0.1 ⟨t, ht⟩; nlinarith [h.2.1]
    · rfl
    · have h := i2.1 ⟨t, ht⟩; nlinarith [h.2.1]
  · rintro ⟨g1, g2⟩
    have h := i1.1 g1
    constructor
    · by_contra hcon
      obtain ⟨t, ht⟩ := i0.2 (by refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h.2.2, h.1])
      exact absurd (g2 0 t ht) (by decide)
    · by_contra hcon
      obtain ⟨t, ht⟩ := i2.2 (by refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h.2.2, h.1])
      exact absurd (g2 2 t ht) (by decide)

/-- **Proposition 5.1** (Laffont-Martimort, p. 190). Suppose that `e₁` cannot be induced under moral
hazard, that the returns satisfy (5.5), and that they satisfy (5.11), `S̄ - S̲ > C₂^SB/(π₂ - π₀)`.
Then the first-best effort is `e₁` and only `e₁`, while the second-best effort, optimal among all
efforts and all contracts that induce them, is the greater effort `e₂` and only `e₂`. -/
theorem proposition_5_1 (hU : U.RiskAverse) (hn : U.Normalized) (h1 : M.psi1 ∈ U.levels)
    (hb : (M.ends.binding 0).InSet U.levels) {S : Pair}
    (hno : (M.psi2 - M.psi1) / (M.p2 - M.p1) < M.psi1 / (M.p1 - M.p0))
    (h5 : U.h M.psi1 / (M.p1 - M.p0) < S.hi - S.lo ∧
      S.hi - S.lo < (U.h M.psi2 - U.h M.psi1) / (M.p2 - M.p1))
    (h11 : M.ends.secondBestCost U 0 / (M.p2 - M.p0) < S.hi - S.lo) :
    ((∃ t, M.table.IsFirstBest U 0 S.toFun 1 t) ∧
        ∀ k t, M.table.IsFirstBest U 0 S.toFun k t → k = 1) ∧
      M.table.IsSecondBest U 0 S.toFun 2 (M.ends.bindingContract U 0).toFun ∧
      ∀ k t, M.table.IsSecondBest U 0 S.toFun k t →
        k = 2 ∧ t = (M.ends.bindingContract U 0).toFun := by
  have d1 := sub_pos.2 (M.p0_lt.trans M.p1_lt)
  have h2 : M.psi2 ∈ U.levels := by
    have := M.ends.binding_between 0
    rw [zero_add] at this
    exact U.mem_of_between hb.2 hb.1 this.1.le this.2.le
  refine ⟨(equation_5_5 hn h1 h2 S).1 h5, ?_⟩
  obtain ⟨c1, c2, c3, -⟩ := equation_5_10 (M := M) (U0 := 0) hU hb (slope_lt hno.le)
  rw [div_lt_iff₀ d1] at h11
  -- effort `e₀` costs at least nothing
  have h0 : ∀ t, M.table.Induces U 0 0 t → 0 ≤ M.table.mean 0 t := fun t ht => by
    have hl : (0 : ℝ) + M.table.psi 0 ∈ U.levels := by simpa [table] using hn.zero_level
    have := (M.table.firstBest_cost hl).2 t ⟨ht.1, ht.2.2⟩
    simpa [table, hn.h_zero] using this
  have hm : ∀ k, M.table.mean k S.toFun = S.lo + M.prob k * (S.hi - S.lo) := fun k => by
    rw [mean_eq]; simp only [Pair.toFun, ite_true, Bool.false_eq_true, ite_false]; ring
  have q0 : M.prob 0 = M.p0 := rfl
  have q2 : M.prob 2 = M.p2 := rfl
  have hlt : ∀ t, M.table.Induces U 0 0 t → M.table.profit S.toFun 0 t <
      M.table.profit S.toFun 2 (M.ends.bindingContract U 0).toFun := fun t ht => by
    rw [EffortTable.profit_eq, EffortTable.profit_eq, hm, hm, c3, q0, q2]
    have := h0 t ht
    nlinarith
  have hsb : M.table.IsSecondBest U 0 S.toFun 2 (M.ends.bindingContract U 0).toFun := by
    refine ⟨c1.1, fun k t ht => ?_⟩
    fin_cases k
    · exact (hlt t ht).le
    · exact absurd ht (equation_5_6_5_7.2.1 hno t)
    · rw [EffortTable.profit_eq, EffortTable.profit_eq]
      have := c1.2 t ht
      simp only [Fin.reduceFinMk]
      linarith
  refine ⟨hsb, fun k t ht => ?_⟩
  fin_cases k
  · exact absurd (ht.2 2 _ hsb.1) (not_le.2 (hlt t ht.1))
  · exact absurd ht.1 (equation_5_6_5_7.2.1 hno t)
  · exact ⟨rfl, c2 t ht.isCostMin⟩

/-- **Page 190** ("one can find values of `S̄ - S̲` so that (5.5) and (5.11) both hold"): such
returns exist if and only if the two lower bounds are below the upper bound of (5.5). -/
theorem claim_5_returns_exist_iff :
    (∃ D : ℝ, (U.h M.psi1 / (M.p1 - M.p0) < D ∧
        D < (U.h M.psi2 - U.h M.psi1) / (M.p2 - M.p1)) ∧
        M.ends.secondBestCost U 0 / (M.p2 - M.p0) < D) ↔
      U.h M.psi1 / (M.p1 - M.p0) < (U.h M.psi2 - U.h M.psi1) / (M.p2 - M.p1) ∧
        M.ends.secondBestCost U 0 / (M.p2 - M.p0) <
          (U.h M.psi2 - U.h M.psi1) / (M.p2 - M.p1) := by
  constructor
  · rintro ⟨D, ⟨a, b⟩, c⟩; exact ⟨a.trans b, c.trans b⟩
  · rintro ⟨a, b⟩
    obtain ⟨D, h1, h2⟩ := exists_between (max_lt a b)
    exact ⟨D, ⟨(le_max_left _ _).trans_lt h1, h2⟩, (le_max_right _ _).trans_lt h1⟩

end ThreeEfforts

/-- The numbers used to illustrate Proposition 5.1: `π = (1/10, 1/2, 9/10)`, `ψ₁ = 1`,
`ψ₂ = 19/10`. -/
noncomputable def overExample : ThreeEfforts where
  p0 := 1 / 10
  p1 := 1 / 2
  p2 := 9 / 10
  psi1 := 1
  psi2 := 19 / 10
  p0_nonneg := by norm_num
  p0_lt := by norm_num
  p1_lt := by norm_num
  p2_lt := by norm_num
  psi1_pos := by norm_num
  psi_lt := by norm_num

/-- **Proposition 5.1**, a model in which all its conditions hold: `h(u) = u + u²/2`,
`π = (1/10, 1/2, 9/10)`, `ψ₁ = 1`, `ψ₂ = 19/10` and `S̄ - S̲ = 26/5`. The first-best effort is the
intermediate one, and the second-best effort is the highest one. -/
theorem proposition_5_1_instance :
    let U := quadUtility 1 one_pos
    let S : Pair := ⟨26 / 5, 0⟩
    ((∃ t, overExample.table.IsFirstBest U 0 S.toFun 1 t) ∧
        ∀ k t, overExample.table.IsFirstBest U 0 S.toFun k t → k = 1) ∧
      (∃ t, overExample.table.IsSecondBest U 0 S.toFun 2 t) ∧
      ∀ k t, overExample.table.IsSecondBest U 0 S.toFun k t → k = 2 := by
  intro U S
  have hb : (overExample.ends.binding 0).InSet U.levels := by
    constructor <;> change _ ∈ Set.Ici _ <;> rw [Set.mem_Ici] <;>
      simp only [Binary.binding, ThreeEfforts.ends, overExample, Binary.dp] <;> norm_num
  have h := overExample.proposition_5_1 (S := S) (quadUtility_riskAverse one_pos)
    (quadUtility_normalized one_pos)
    (by change _ ∈ Set.Ici _; rw [Set.mem_Ici]; simp only [overExample]; norm_num) hb
    (by simp only [overExample]; norm_num)
    (by simp only [overExample, S, quadUtility]; norm_num)
    (by
      simp only [Binary.secondBestCost, ThreeEfforts.ends, overExample, S, quadUtility,
        Binary.dp]
      norm_num)
  exact ⟨h.1, ⟨_, h.2.1⟩, fun k t ht => (h.2.2 k t ht).1⟩

/-- **Page 190, as printed, needs a condition**: with the same technology and disutilities, where
`e₁` cannot be induced, but the less convex `h(u) = u + u²/200`, no returns satisfy (5.5); hence
none satisfy (5.5) and (5.11). -/
theorem claim_5_returns_printed_false :
    let U := quadUtility (1 / 100) (by norm_num)
    let M := overExample
    (M.psi2 - M.psi1) / (M.p2 - M.p1) < M.psi1 / (M.p1 - M.p0) ∧
      ¬ ∃ D : ℝ, U.h M.psi1 / (M.p1 - M.p0) < D ∧
        D < (U.h M.psi2 - U.h M.psi1) / (M.p2 - M.p1) := by
  refine ⟨by simp only [overExample]; norm_num, ?_⟩
  rintro ⟨D, h1, h2⟩
  have h := h1.trans h2
  simp only [overExample, quadUtility] at h
  norm_num at h

/-- An instance of the local approach of p. 188: efforts `0, 1, 2` with probabilities
`(1/4, 1/2, 5/8)` of the high output and disutilities `(0, 1, 3)`. For logarithmic utility the
program for the highest effort is solved by the program with the local constraint alone. -/
theorem claim_5_local_approach_instance :
    let M : ThreeEfforts := ⟨1 / 4, 1 / 2, 5 / 8, 1, 3, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    ∃ v, (M.table.pair 1 2).IsLevelMin logUtility (0 + M.table.psi 1)
        (M.table.psi 2 - M.table.psi 1) v ∧
      Monotone v ∧ M.table.IsLevelMin logUtility 0 2 v := by
  intro M
  have hp : ∀ i, 0 < M.table.p 2 i := by
    intro i; cases i <;> norm_num [M, ThreeEfforts.table, ThreeEfforts.prob]
  have hψ : 0 < M.table.psi 2 - M.table.psi 1 := by
    norm_num [M, ThreeEfforts.table]
  have hne : (M.table.pair 1 2).p0 ≠ (M.table.pair 1 2).p1 := fun h => by
    have := congrFun h true
    simp [EffortTable.pair, M, ThreeEfforts.table, ThreeEfforts.prob] at this
    norm_num at this
  obtain ⟨v, hv⟩ := InfoStructure.exists_isLevelMin (P := M.table.pair 1 2) (U0 := 0 +
    M.table.psi 1) logUtility_riskAverse logUtility_closed hp hψ
    ((InfoStructure.feasible_iff_of_univ rfl hψ).2 hne)
  have hint : ∀ i, v i ∈ interior logUtility.levels := fun i => by
    change v i ∈ interior Set.univ; simp
  have h := EffortTable.claim_5_local_approach (E := M.table) (U0 := 0) logUtility_riskAverse
    logUtility_marginal (e := fun k => ((k : ℕ) : ℝ)) (k := 2) (k' := 1) (by norm_num)
    (sub_pos.1 hψ) (fun j => by fin_cases j <;> norm_num)
    (fun a b c hab hbc => by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
          | (exfalso; norm_num at hab; done)
          | (exfalso; norm_num at hbc; done)
          | norm_num [M, ThreeEfforts.table])
    (fun a b c q hab hbc => by
      have ht : ∀ k, M.table.cdf k true = 1 := fun k => by
        have : (Finset.univ.filter fun i : Bool => i ≤ true) = Finset.univ := by decide
        rw [EffortTable.cdf, this, M.table.p_sum]
      have hf : ∀ k, M.table.cdf k false = 1 - M.prob k := fun k => by
        have : (Finset.univ.filter fun i : Bool => i ≤ false) = {false} := by decide
        rw [EffortTable.cdf, this]; simp [ThreeEfforts.table]
      cases q
      · rw [hf, hf, hf]
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          first
            | (exfalso; norm_num at hab; done)
            | (exfalso; norm_num at hbc; done)
            | norm_num [M, ThreeEfforts.prob]
      · rw [ht, ht, ht]; linarith)
    hp (by
      intro i j hij
      cases i <;> cases j
      · exact le_rfl
      · simp only [InfoStructure.lr, EffortTable.pair, M, ThreeEfforts.table, ThreeEfforts.prob]
        norm_num
      · exact absurd hij (by decide)
      · exact le_rfl) hv hint
  exact ⟨v, hv, h.1, h.2.1⟩

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two outcomes and a continuum of efforts

Laffont and Martimort, Section 5.2.2 (pp. 190-191). The effort `e ∈ [0, 1]` is the probability of
the high output. The agent is risk neutral with limited liability `t̄, t̲ ≥ 0`.

* `EffortCost`: the assumptions on the disutility `ψ`; instance `circleCost`,
  `ψ(e) = 1 - √(1 - e²)`.
* `EffortCost.equation_5_15`: the first-order condition of the agent is necessary and sufficient
  for efforts in `(0, 1)`; effort `1` is never chosen, and effort `0` is chosen exactly for a
  nonpositive spread of transfers.
* `EffortCost.second_best`: existence and uniqueness of the optimal effort and contract, among all
  contracts and all efforts that are best choices of the agent, with (5.16).
* `EffortCost.first_best`, `EffortCost.equation_5_16_5_17`: `e^SB < e*`, and a positive rent.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The disutility of effort of p. 190 on `[0, 1]`, with its derivatives `ψ'` and `ψ''`: the Inada
conditions `ψ'(0) = 0` and `ψ'(1) = ∞`, `ψ'' > 0` and `ψ''` nondecreasing on `(0, 1)` (implied by
the assumption `ψ''' > 0` of p. 191). -/
structure EffortCost where
  /-- The disutility of effort. -/
  psi : ℝ → ℝ
  /-- Its derivative. -/
  d1 : ℝ → ℝ
  /-- Its second derivative. -/
  d2 : ℝ → ℝ
  psi_zero : psi 0 = 0
  psi_cont : ContinuousOn psi (Set.Icc 0 1)
  d1_zero : d1 0 = 0
  d1_cont : ContinuousOn d1 (Set.Ico 0 1)
  d1_top : Filter.Tendsto d1 (nhdsWithin 1 (Set.Iio 1)) Filter.atTop
  hasDeriv1 : ∀ e ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt psi (d1 e) e
  hasDeriv2 : ∀ e ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt d1 (d2 e) e
  d2_pos : ∀ e ∈ Set.Ioo (0 : ℝ) 1, 0 < d2 e
  d2_mono : MonotoneOn d2 (Set.Ioo 0 1)

namespace EffortCost

variable (C : EffortCost)

theorem d1_strictMono : StrictMonoOn C.d1 (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) C.d1_cont fun e he => ?_
  rw [interior_Ico] at he
  rw [(C.hasDeriv2 e he).deriv]
  exact C.d2_pos e he

theorem d1_pos {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) : 0 < C.d1 e := by
  have := C.d1_strictMono ⟨le_rfl, one_pos⟩ (Set.Ioo_subset_Ico_self he) he.1
  rwa [C.d1_zero] at this

theorem psi_strictConvex : StrictConvexOn ℝ (Set.Icc 0 1) C.psi := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) C.psi_cont ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(C.hasDeriv1 x hx).deriv, (C.hasDeriv1 y hy).deriv]
  exact C.d1_strictMono (Set.Ioo_subset_Ico_self hx) (Set.Ioo_subset_Ico_self hy) hxy

/-- The disutility lies strictly above its tangents. -/
theorem tangent_lt {e e' : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) (he' : e' ∈ Set.Icc (0 : ℝ) 1)
    (hne : e' ≠ e) : C.psi e + C.d1 e * (e' - e) < C.psi e' := by
  have hd := C.hasDeriv1 e he
  have heI := Set.Ioo_subset_Icc_self he
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := C.psi_strictConvex.slope_lt_of_hasDerivAt he' heI h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 h)] at h1
    linarith
  · have h1 := C.psi_strictConvex.lt_slope_of_hasDerivAt heI he' h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- `ψ'` takes every positive value at exactly one effort in `(0, 1)`. -/
theorem exists_d1_eq {x : ℝ} (hx : 0 < x) : ∃ e ∈ Set.Ioo (0 : ℝ) 1, C.d1 e = x := by
  obtain ⟨b, hb1, hb⟩ : ∃ b ∈ Set.Ioo (0 : ℝ) 1, x < C.d1 b := by
    have h1 := C.d1_top.eventually (Filter.eventually_gt_atTop x)
    have h2 : ∀ᶠ e in nhdsWithin (1 : ℝ) (Set.Iio 1), e ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT one_pos
    obtain ⟨b, h3, h4⟩ := (h2.and h1).exists
    exact ⟨b, h3, h4⟩
  have hc : ContinuousOn C.d1 (Set.Icc 0 b) :=
    C.d1_cont.mono fun e he => ⟨he.1, he.2.trans_lt hb1.2⟩
  obtain ⟨e, he, hex⟩ := intermediate_value_Icc hb1.1.le hc
    (show x ∈ Set.Icc (C.d1 0) (C.d1 b) by rw [C.d1_zero]; exact ⟨hx.le, hb.le⟩)
  refine ⟨e, ⟨lt_of_le_of_ne he.1 ?_, he.2.trans_lt hb1.2⟩, hex⟩
  rintro rfl
  rw [C.d1_zero] at hex; exact hx.ne hex

/-- The agent's expected utility `e t̄ + (1 - e) t̲ - ψ(e)`. -/
def agent (c : Pair) (e : ℝ) : ℝ := c.mean e - C.psi e

/-- **(5.12)-(5.14)** (p. 190): the transfers are nonnegative and `e` is a best choice of the agent
in `[0, 1]`. -/
def Feasible (c : Pair) (e : ℝ) : Prop :=
  (0 ≤ c.hi ∧ 0 ≤ c.lo) ∧ e ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e

/-- The principal's expected profit. -/
def value (S c : Pair) (e : ℝ) : ℝ := S.mean e - c.mean e

/-- The solutions of program `(P)` of p. 191. -/
def IsSecondBest (S c : Pair) (e : ℝ) : Prop :=
  C.Feasible c e ∧ ∀ c' e', C.Feasible c' e' → value S c' e' ≤ value S c e

/-- The solutions with verifiable effort: the agent only has to participate. -/
def IsFirstBest (S c : Pair) (e : ℝ) : Prop :=
  ((0 ≤ c.hi ∧ 0 ≤ c.lo) ∧ e ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ C.agent c e) ∧
    ∀ c' e', (0 ≤ c'.hi ∧ 0 ≤ c'.lo) → e' ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ C.agent c' e' →
      value S c' e' ≤ value S c e

variable {C}

/-- Limited liability implies participation. -/
theorem Feasible.participation {c : Pair} {e : ℝ} (h : C.Feasible c e) : 0 ≤ C.agent c e := by
  have h1 := h.2.2 0 ⟨le_rfl, zero_le_one⟩
  have h2 : C.agent c 0 = c.lo := by simp [agent, Pair.mean, C.psi_zero]
  rw [h2] at h1; exact h.1.2.trans h1

/-- **Equation (5.15)** (Laffont-Martimort, p. 190). (i) An effort in `(0, 1)` is a best choice if
and only if `t̄ - t̲ = ψ'(e)`; (ii) effort `0` is a best choice if and only if `t̄ ≤ t̲`; (iii)
effort `1` is never a best choice; (iv) a best choice always exists and is unique. -/
theorem equation_5_15 (c : Pair) :
    (∀ e ∈ Set.Ioo (0 : ℝ) 1, (∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e) ↔
      c.hi - c.lo = C.d1 e) ∧
    ((∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 0) ↔ c.hi ≤ c.lo) ∧
    (¬ ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 1) ∧
    ∃! e, e ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e := by
  have hA : ∀ e, C.agent c e = c.lo + (c.hi - c.lo) * e - C.psi e := fun e => by
    simp only [agent, Pair.mean]; ring
  have p1 : ∀ e ∈ Set.Ioo (0 : ℝ) 1, (∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c e) ↔
      c.hi - c.lo = C.d1 e := by
    intro e he
    constructor
    · intro h
      have hd : HasDerivAt (C.agent c) ((c.hi - c.lo) * 1 - C.d1 e) e := by
        have h1 := (((hasDerivAt_id' e).const_mul (c.hi - c.lo)).const_add c.lo).sub
          (C.hasDeriv1 e he)
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hA x)
      have hloc : IsLocalMax (C.agent c) e := by
        filter_upwards [Icc_mem_nhds he.1 he.2] with x hx using h x hx
      have := hloc.hasDerivAt_eq_zero hd
      linarith
    · intro h e' he'
      rw [hA, hA, h]
      by_cases hne : e' = e
      · rw [hne]
      · linarith [C.tangent_lt he he' hne]
  have p2 : (∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 0) ↔ c.hi ≤ c.lo := by
    constructor
    · intro h
      by_contra hcon
      obtain ⟨e, he, hed⟩ := C.exists_d1_eq (x := (c.hi - c.lo) / 2)
        (by have := not_le.1 hcon; linarith)
      have h1 := h e (Set.Ioo_subset_Icc_self he)
      have h2 := C.tangent_lt he ⟨le_rfl, zero_le_one⟩ he.1.ne
      rw [hA, hA, C.psi_zero] at h1
      rw [C.psi_zero, hed] at h2
      have := mul_pos (sub_pos.2 (not_le.1 hcon)) he.1
      linarith
    · intro h e' he'
      rw [hA, hA, C.psi_zero]
      have h1 : 0 ≤ C.psi e' := by
        rcases he'.1.eq_or_lt with h0 | h0
        · rw [← h0, C.psi_zero]
        · -- the disutility is above its tangent at every smaller effort
          have hhalf : e' / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [he'.2]⟩
          have h2 := C.tangent_lt hhalf he' (by linarith)
          have h5 := C.d1_pos hhalf
          have h6 : 0 ≤ C.psi (e' / 2) := by
            have hmono : MonotoneOn C.psi (Set.Icc 0 1) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) C.psi_cont ?_ ?_
              · rw [interior_Icc]
                exact fun x hx => (C.hasDeriv1 x hx).differentiableAt.differentiableWithinAt
              · rw [interior_Icc]
                exact fun x hx => by rw [(C.hasDeriv1 x hx).deriv]; exact (C.d1_pos hx).le
            have := hmono ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hhalf) hhalf.1.le
            rwa [C.psi_zero] at this
          have h7 := mul_pos h5 (by linarith : 0 < e' - e' / 2)
          linarith
      have := mul_nonneg (sub_nonneg.2 h) he'.1
      linarith
  have p3 : ¬ ∀ e' ∈ Set.Icc (0 : ℝ) 1, C.agent c e' ≤ C.agent c 1 := by
    intro h
    obtain ⟨e, he, hed⟩ := C.exists_d1_eq (x := max (c.hi - c.lo) 0 + 1)
      (by linarith [le_max_right (c.hi - c.lo) 0])
    have h1 := h e (Set.Ioo_subset_Icc_self he)
    have h2 := C.tangent_lt he ⟨zero_le_one, le_rfl⟩ he.2.ne'
    rw [hA, hA] at h1
    rw [hed] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_max_left (c.hi - c.lo) 0) (sub_pos.2 he.2).le
    linarith [he.2]
  refine ⟨p1, p2, p3, ?_⟩
  rcases le_or_gt c.hi c.lo with h | h
  · refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, p2.2 h⟩, ?_⟩
    rintro e ⟨he, hopt⟩
    by_contra hne
    have he0 : 0 < e := lt_of_le_of_ne he.1 (Ne.symm hne)
    rcases he.2.eq_or_lt with h1 | h1
    · subst h1; exact p3 hopt
    · have := (p1 e ⟨he0, h1⟩).1 hopt
      linarith [C.d1_pos ⟨he0, h1⟩]
  · obtain ⟨e, he, hed⟩ := C.exists_d1_eq (sub_pos.2 h)
    refine ⟨e, ⟨Set.Ioo_subset_Icc_self he, (p1 e he).2 hed.symm⟩, ?_⟩
    rintro e' ⟨he', hopt⟩
    have h0 : e' ≠ 0 := by rintro rfl; exact absurd (p2.1 hopt) (not_le.2 h)
    have h1 : e' ≠ 1 := by rintro rfl; exact p3 hopt
    have hI : e' ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne he'.1 h0.symm, lt_of_le_of_ne he'.2 h1⟩
    have h2 := (p1 e' hI).1 hopt
    exact C.d1_strictMono.injOn (Set.Ioo_subset_Ico_self hI) (Set.Ioo_subset_Ico_self he)
      (by rw [← h2, hed])

/-- **Page 191**: limited liability binds after the low output. An effort `e` that is induced is
below `1` and costs at least `e ψ'(e)`, with equality only for the contract `(ψ'(e), 0)`; and that
contract induces it. -/
theorem cost_of_effort {e : ℝ} :
    (∀ c, C.Feasible c e → e < 1 ∧ e * C.d1 e ≤ c.mean e ∧
      (c.mean e ≤ e * C.d1 e → c = ⟨C.d1 e, 0⟩)) ∧
    (e ∈ Set.Ico (0 : ℝ) 1 → C.Feasible ⟨C.d1 e, 0⟩ e) := by
  constructor
  · intro c hc
    obtain ⟨p1, p2, p3, -⟩ := C.equation_5_15 c
    have h1 : e < 1 := lt_of_le_of_ne hc.2.1.2 (by rintro rfl; exact p3 hc.2.2)
    rcases hc.2.1.1.eq_or_lt with h0 | h0
    · subst h0
      have h2 := p2.1 hc.2.2
      have h3 : c.mean 0 = c.lo := by simp [Pair.mean]
      refine ⟨h1, by rw [zero_mul, h3]; exact hc.1.2, fun h => ?_⟩
      rw [zero_mul, h3] at h
      have hlo := le_antisymm h hc.1.2
      ext
      · rw [C.d1_zero]; exact le_antisymm (h2.trans h) hc.1.1
      · exact hlo
    · have h2 := (p1 e ⟨h0, h1⟩).1 hc.2.2
      have h3 : c.mean e = c.lo + e * C.d1 e := by rw [← h2]; simp only [Pair.mean]; ring
      refine ⟨h1, by rw [h3]; linarith [hc.1.2], fun h => ?_⟩
      have hlo : c.lo = 0 := le_antisymm (by linarith) hc.1.2
      ext
      · simp only; linarith
      · exact hlo
  · intro he
    obtain ⟨p1, p2, -, -⟩ := C.equation_5_15 ⟨C.d1 e, 0⟩
    rcases he.1.eq_or_lt with h0 | h0
    · subst h0
      exact ⟨⟨C.d1_zero.ge, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, p2.2 C.d1_zero.le⟩
    · have hI : e ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, he.2⟩
      exact ⟨⟨(C.d1_pos hI).le, le_rfl⟩, Set.Ioo_subset_Icc_self hI, (p1 e hI).2 (sub_zero _)⟩

theorem marginalCost_strictMono :
    StrictMonoOn (fun e => C.d1 e + e * C.d2 e) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have h1 := C.d1_strictMono (Set.Ioo_subset_Ico_self hx) (Set.Ioo_subset_Ico_self hy) hxy
  have h2 := mul_le_mul hxy.le (C.d2_mono hx hy hxy.le) (C.d2_pos x hx).le hy.1.le
  exact add_lt_add_of_lt_of_le h1 h2

/-- **The second-best effort, (5.16)** (Laffont-Martimort, p. 191). When the high output is worth
more, there is exactly one effort `e^SB` in `(0, 1)` with
`ΔS = ψ'(e^SB) + e^SB ψ''(e^SB)`. The contract that pays `ψ'(e^SB)` after the high output and
nothing after the low one is optimal among all contracts and all efforts they induce, and it is the
only optimum. -/
theorem second_best {S : Pair} (hS : S.lo < S.hi) :
    ∃ e ∈ Set.Ioo (0 : ℝ) 1, S.hi - S.lo = C.d1 e + e * C.d2 e ∧
      (∀ e' ∈ Set.Ioo (0 : ℝ) 1, S.hi - S.lo = C.d1 e' + e' * C.d2 e' → e' = e) ∧
      C.IsSecondBest S ⟨C.d1 e, 0⟩ e ∧
      ∀ c e', C.IsSecondBest S c e' → c = ⟨C.d1 e, 0⟩ ∧ e' = e := by
  set D := S.hi - S.lo with hD
  have hDpos : 0 < D := sub_pos.2 hS
  set R : ℝ → ℝ := fun e => S.lo + D * e - e * C.d1 e with hR
  have hval : ∀ e, value S ⟨C.d1 e, 0⟩ e = R e := fun e => by
    simp only [value, Pair.mean, hR, hD]; ring
  -- beyond some effort the reduced profit is below that of no effort
  obtain ⟨a, ha, had⟩ := C.exists_d1_eq hDpos
  have hbeyond : ∀ e, a < e → e < 1 → R e < R 0 := fun e h1 h2 => by
    have h3 := C.d1_strictMono (Set.Ioo_subset_Ico_self ha) ⟨(ha.1.trans h1).le, h2⟩ h1
    rw [had] at h3
    have := mul_lt_mul_of_pos_left h3 (ha.1.trans h1)
    simp only [hR]; linarith
  have hcont : ContinuousOn R (Set.Icc 0 a) := by
    have h1 : ContinuousOn C.d1 (Set.Icc 0 a) :=
      C.d1_cont.mono fun e he => ⟨he.1, he.2.trans_lt ha.2⟩
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).sub
      (continuousOn_id.mul h1)
  obtain ⟨e, heI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ha.1.le⟩ hcont
  have he1 : e < 1 := heI.2.trans_lt ha.2
  have hmax' : ∀ e' ∈ Set.Ico (0 : ℝ) 1, R e' ≤ R e := fun e' he' => by
    rcases le_or_gt e' a with h | h
    · exact hmax ⟨he'.1, h⟩
    · exact (hbeyond e' h he'.2).le.trans (hmax ⟨le_rfl, ha.1.le⟩)
  have hfoc : ∀ e' ∈ Set.Ico (0 : ℝ) 1, (∀ x ∈ Set.Ico (0 : ℝ) 1, R x ≤ R e') →
      e' ∈ Set.Ioo (0 : ℝ) 1 ∧ D = C.d1 e' + e' * C.d2 e' := by
    intro e' he' hopt
    have h0 : 0 < e' := by
      refine lt_of_le_of_ne he'.1 ?_
      rintro rfl
      obtain ⟨x, hx, hxd⟩ := C.exists_d1_eq (half_pos hDpos)
      have h1 := hopt x (Set.Ioo_subset_Ico_self hx)
      simp only [hR, hxd] at h1
      have := mul_pos hDpos hx.1
      linarith
    have hI : e' ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, he'.2⟩
    have hd : HasDerivAt R (D * 1 - (1 * C.d1 e' + e' * C.d2 e')) e' :=
      (((hasDerivAt_id' e').const_mul D).const_add S.lo).sub
        ((hasDerivAt_id' e').mul (C.hasDeriv2 e' hI))
    have hloc : IsLocalMax R e' := by
      filter_upwards [Ioo_mem_nhds hI.1 hI.2] with x hx using hopt x (Set.Ioo_subset_Ico_self hx)
    have := hloc.hasDerivAt_eq_zero hd
    exact ⟨hI, by linarith⟩
  obtain ⟨hI, hD2⟩ := hfoc e ⟨heI.1, he1⟩ hmax'
  have huniq : ∀ e' ∈ Set.Ioo (0 : ℝ) 1, D = C.d1 e' + e' * C.d2 e' → e' = e :=
    fun e' he' h => marginalCost_strictMono.injOn he' hI (h.symm.trans hD2)
  have hupper : ∀ c e', C.Feasible c e' → value S c e' ≤ R e' := fun c e' h => by
    have := (cost_of_effort.1 c h).2.1
    have h2 : S.mean e' = S.lo + D * e' := by simp only [Pair.mean, hD]; ring
    simp only [value, h2, hR]; linarith
  have hfeas := (cost_of_effort (C := C) (e := e)).2 ⟨heI.1, he1⟩
  refine ⟨e, hI, hD2, huniq, ⟨hfeas, fun c' e' h => ?_⟩, fun c e' h => ?_⟩
  · rw [hval]
    exact (hupper c' e' h).trans (hmax' e' ⟨h.2.1.1, (cost_of_effort.1 c' h).1⟩)
  · have h1 := h.2 _ _ hfeas
    rw [hval] at h1
    have h2 := hupper c e' h.1
    have h3 := cost_of_effort.1 c h.1
    have h4 := hfoc e' ⟨h.1.2.1.1, h3.1⟩ fun x hx => (hmax' x hx).trans (h1.trans h2)
    have h5 := huniq e' h4.1 h4.2
    subst h5
    refine ⟨h3.2.2 ?_, rfl⟩
    have h6 : S.mean e' = S.lo + D * e' := by simp only [Pair.mean, hD]; ring
    simp only [value, h6, hR] at h1
    linarith

/-- **The first-best effort, (5.17)** (Laffont-Martimort, p. 191): the only optimal effort when
effort is verifiable is the unique `e*` in `(0, 1)` with `ΔS = ψ'(e*)`. -/
theorem first_best {S : Pair} (hS : S.lo < S.hi) :
    ∃ e ∈ Set.Ioo (0 : ℝ) 1, S.hi - S.lo = C.d1 e ∧
      C.IsFirstBest S (Pair.const (C.psi e)) e ∧ ∀ c e', C.IsFirstBest S c e' → e' = e := by
  obtain ⟨e, he, hed⟩ := C.exists_d1_eq (sub_pos.2 hS)
  have hpsi : 0 ≤ C.psi e := by
    have h1 := (C.equation_5_15 ⟨0, 0⟩).2.1.2 le_rfl e (Set.Ioo_subset_Icc_self he)
    simp only [agent, Pair.mean, C.psi_zero] at h1
    linarith
  have hS' : ∀ x, S.mean x = S.lo + (S.hi - S.lo) * x := fun x => by
    simp only [Pair.mean]; ring
  have hle : ∀ c e', e' ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ C.agent c e' →
      value S c e' ≤ S.lo + (S.hi - S.lo) * e - C.psi e ∧
        (e' ≠ e → value S c e' < S.lo + (S.hi - S.lo) * e - C.psi e) := by
    intro c e' he' ha
    have h1 : value S c e' ≤ S.lo + (S.hi - S.lo) * e' - C.psi e' := by
      simp only [agent] at ha; simp only [value, hS']; linarith
    have h2 : e' ≠ e → value S c e' < S.lo + (S.hi - S.lo) * e - C.psi e := fun hne => by
      have := C.tangent_lt he he' hne
      rw [hed] at this; linarith
    refine ⟨?_, h2⟩
    by_cases hne : e' = e
    · subst hne; exact h1
    · exact (h2 hne).le
  have hv : value S (Pair.const (C.psi e)) e = S.lo + (S.hi - S.lo) * e - C.psi e := by
    simp only [value, hS', Pair.mean_const]
  have hfe : 0 ≤ C.agent (Pair.const (C.psi e)) e := by
    simp only [agent, Pair.mean_const, sub_self, le_refl]
  refine ⟨e, he, hed.symm, ⟨⟨⟨hpsi, hpsi⟩, Set.Ioo_subset_Icc_self he, hfe⟩,
    fun c' e' _ h2 h3 => ?_⟩, fun c e' h => ?_⟩
  · rw [hv]; exact (hle c' e' h2 h3).1
  · by_contra hne
    have h1 := (hle c e' h.1.2.1 h.1.2.2).2 hne
    have h2 := h.2 (Pair.const (C.psi e)) e ⟨hpsi, hpsi⟩ (Set.Ioo_subset_Icc_self he) hfe
    rw [hv] at h2; linarith

/-- **(5.16)-(5.17) and the rent** (Laffont-Martimort, p. 191): every second-best effort is strictly
below every first-best effort, and the agent's rent `e^SB ψ'(e^SB) - ψ(e^SB)` is strictly
positive. -/
theorem equation_5_16_5_17 {S c c' : Pair} (hS : S.lo < S.hi) {eSB eFB : ℝ}
    (h1 : C.IsSecondBest S c eSB) (h2 : C.IsFirstBest S c' eFB) :
    eSB < eFB ∧ C.agent c eSB = eSB * C.d1 eSB - C.psi eSB ∧ 0 < C.agent c eSB := by
  obtain ⟨e, he, hfoc, -, -, hu⟩ := C.second_best hS
  obtain ⟨e', he', hfoc', -, hu'⟩ := C.first_best hS
  obtain ⟨hc, rfl⟩ := hu c eSB h1
  have := hu' c' eFB h2
  subst this
  have hrent : C.agent c eSB = eSB * C.d1 eSB - C.psi eSB := by
    rw [hc]; simp only [agent, Pair.mean]; ring
  refine ⟨?_, hrent, ?_⟩
  · by_contra hcon
    have h3 := C.d1_strictMono.monotoneOn (Set.Ioo_subset_Ico_self he')
      (Set.Ioo_subset_Ico_self he) (not_lt.1 hcon)
    have := mul_pos he.1 (C.d2_pos eSB he)
    linarith
  · rw [hrent]
    have := C.tangent_lt he ⟨le_rfl, zero_le_one⟩ he.1.ne
    rw [C.psi_zero] at this; linarith

end EffortCost

/-- A disutility that satisfies all the assumptions: `ψ(e) = 1 - √(1 - e²)`. -/
noncomputable def circleCost : EffortCost where
  psi := fun e => 1 - Real.sqrt (1 - e ^ 2)
  d1 := fun e => e / Real.sqrt (1 - e ^ 2)
  d2 := fun e => 1 / Real.sqrt (1 - e ^ 2) ^ 3
  psi_zero := by simp
  psi_cont := by fun_prop
  d1_zero := by simp
  d1_cont := by
    refine continuousOn_id.div (by fun_prop) fun e he => ?_
    exact (Real.sqrt_pos.2 (by nlinarith [he.1, he.2])).ne'
  d1_top := by
    have h1 : Filter.Tendsto (fun e : ℝ => Real.sqrt (1 - e ^ 2)) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun e : ℝ => Real.sqrt (1 - e ^ 2) := by fun_prop
        have h2 := this.tendsto 1
        norm_num at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with e he
        exact Real.sqrt_pos.2 (by nlinarith [he.1, he.2])
    have h2 : Filter.Tendsto (fun e : ℝ => e) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      nhdsWithin_le_nhds
    exact h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)
  hasDeriv1 := fun e he => by
    have h0 : 0 < 1 - e ^ 2 := by nlinarith [he.1, he.2]
    have h1 : HasDerivAt (fun e : ℝ => 1 - e ^ 2) (-(2 * e)) e := by
      simpa using ((hasDerivAt_id' e).pow 2).const_sub 1
    have h2 := (h1.sqrt h0.ne').const_sub 1
    have hs := (Real.sqrt_pos.2 h0).ne'
    convert h2 using 1
    field_simp
  hasDeriv2 := fun e he => by
    have h0 : 0 < 1 - e ^ 2 := by nlinarith [he.1, he.2]
    have h1 : HasDerivAt (fun e : ℝ => 1 - e ^ 2) (-(2 * e)) e := by
      simpa using ((hasDerivAt_id' e).pow 2).const_sub 1
    have hs := (Real.sqrt_pos.2 h0).ne'
    have h2 := (hasDerivAt_id' e).div (h1.sqrt h0.ne') hs
    have hsq := Real.sq_sqrt h0.le
    convert h2 using 1
    field_simp
    rw [hsq]; ring
  d2_pos := fun e he => by
    have : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.2 (by nlinarith [he.1, he.2])
    positivity
  d2_mono := fun x hx y hy hxy => by
    have h1 : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2])
    have h2 : Real.sqrt (1 - y ^ 2) ≤ Real.sqrt (1 - x ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hx.1])
    exact one_div_le_one_div_of_le (pow_pos h1 3) (pow_le_pow_left₀ h1.le h2 3)

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A continuum of efforts and of performances: the relaxed problem

Laffont and Martimort, Section 5.2.3 (pp. 191-194). Output lies in `[a, b]`; effort `e ∈ [0, ē]`
gives it the density `f(·|e)`.

* `EffortModel`: densities that are positive and, with their derivative in effort, jointly
  continuous; a convex disutility with the Inada conditions of p. 191.
* `EffortModel.IsSecondBest`, `EffortModel.IsRelaxedBest`: the solutions of the programs `(P)`,
  with all the constraints (5.18), and `(P^R)`, with (5.20) in their place; in contracts, with
  versions in utility levels.
* `EffortModel.equation_5_22`: at a solution of `(P^R)` with a positive effort, participation
  binds and (5.22), (5.25)-(5.27) hold with `λ > 0` and `μ > 0`; the signs are derived.
* `EffortModel.proposition_5_2`: under MLRP the solution of `(P^R)` increases with output.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- The model of Section 5.2.3 (pp. 191-192). -/
structure EffortModel where
  /-- The least output. -/
  a : ℝ
  /-- The greatest output. -/
  b : ℝ
  /-- The greatest effort `ē`. -/
  top : ℝ
  /-- The density of output `q` under effort `e` is `f e q`. -/
  f : ℝ → ℝ → ℝ
  /-- The derivative of the density in effort. -/
  fe : ℝ → ℝ → ℝ
  /-- The disutility of effort. -/
  psi : ℝ → ℝ
  /-- The marginal disutility of effort. -/
  dpsi : ℝ → ℝ
  a_lt : a < b
  top_pos : 0 < top
  f_meas : ∀ e, Measurable (f e)
  fe_meas : ∀ e, Measurable (fe e)
  f_cont : ContinuousOn (fun x : ℝ × ℝ => f x.1 x.2) (Set.Icc 0 top ×ˢ Set.Icc a b)
  fe_cont : ContinuousOn (fun x : ℝ × ℝ => fe x.1 x.2) (Set.Icc 0 top ×ˢ Set.Icc a b)
  f_pos : ∀ e ∈ Set.Icc 0 top, ∀ q ∈ Set.Icc a b, 0 < f e q
  f_mass : ∀ e ∈ Set.Icc 0 top, ∫ q in Set.Icc a b, f e q = 1
  f_deriv : ∀ e ∈ Set.Icc 0 top, ∀ q ∈ Set.Icc a b,
    HasDerivWithinAt (fun x => f x q) (fe e q) (Set.Icc 0 top) e
  psi_zero : psi 0 = 0
  psi_cont : ContinuousOn psi (Set.Icc 0 top)
  psi_convex : ConvexOn ℝ (Set.Icc 0 top) psi
  psi_deriv : ∀ e ∈ Set.Ioo 0 top, HasDerivAt psi (dpsi e) e
  dpsi_zero : dpsi 0 = 0
  dpsi_pos : ∀ e ∈ Set.Ioo 0 top, 0 < dpsi e
  dpsi_top : Filter.Tendsto dpsi (nhdsWithin top (Set.Iio top)) Filter.atTop

namespace EffortModel

variable (M : EffortModel)

/-- Lebesgue measure on the outputs. -/
noncomputable def m : Measure ℝ := volume.restrict (Set.Icc M.a M.b)

/-- The expectation of `x(q)` under effort `e`. -/
noncomputable def ev (x : ℝ → ℝ) (e : ℝ) : ℝ := ∫ q, x q * M.f e q ∂M.m

/-- The derivative of the expectation of `x(q)` in effort, `∫ x f_e`. -/
noncomputable def dev (x : ℝ → ℝ) (e : ℝ) : ℝ := ∫ q, x q * M.fe e q ∂M.m

/-- The agent's utility `U(e)` for a profile `v(q) = u(t(q))` of utility levels. -/
noncomputable def agent (v : ℝ → ℝ) (e : ℝ) : ℝ := M.ev v e - M.psi e

variable {M} {U : Utility} {U0 : ℝ}

theorem ae_of {P : ℝ → Prop} (h : ∀ q ∈ Set.Icc M.a M.b, P q) : ∀ᵐ q ∂M.m, P q :=
  (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall h)

/-- Bounds on the densities and their derivatives. -/
theorem density_bounds (M : EffortModel) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ e ∈ Set.Icc 0 M.top, ∀ q ∈ Set.Icc M.a M.b, c ≤ M.f e q ∧ M.f e q ≤ C ∧ |M.fe e q| ≤ C := by
  have hK : IsCompact (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b).Nonempty :=
    ⟨(0, M.a), ⟨le_rfl, M.top_pos.le⟩, ⟨le_rfl, M.a_lt.le⟩⟩
  obtain ⟨x, hx, hxm⟩ := hK.exists_isMinOn hne M.f_cont
  obtain ⟨y, -, hym⟩ := hK.exists_isMaxOn hne M.f_cont
  obtain ⟨z, -, hzm⟩ := hK.exists_isMaxOn hne M.fe_cont.abs
  refine ⟨M.f x.1 x.2, max (M.f y.1 y.2) |M.fe z.1 z.2|, M.f_pos _ hx.1 _ hx.2,
    lt_of_lt_of_le (M.f_pos _ hx.1 _ hx.2) ((hym hx).trans (le_max_left _ _)),
    fun e he q hq => ⟨hxm (Set.mk_mem_prod he hq), ?_, ?_⟩⟩
  · exact (hym (Set.mk_mem_prod he hq)).trans (le_max_left _ _)
  · exact (hzm (Set.mk_mem_prod he hq)).trans (le_max_right _ _)

/-- An integrable function times a bounded one is integrable. -/
theorem int_mul {x g : ℝ → ℝ} {C : ℝ} (hx : Integrable x M.m) (hg : Measurable g)
    (hC : ∀ q ∈ Set.Icc M.a M.b, |g q| ≤ C) : Integrable (fun q => x q * g q) M.m := by
  refine Integrable.mono' (hx.abs.mul_const C) (hx.1.mul hg.aestronglyMeasurable) ?_
  refine ae_of fun q hq => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC q hq) (abs_nonneg _)

theorem int_f {x : ℝ → ℝ} (hx : Integrable x M.m) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    Integrable (fun q => x q * M.f e q) M.m := by
  obtain ⟨c, C, hc, -, h⟩ := M.density_bounds
  exact int_mul hx (M.f_meas e) (C := C) fun q hq => by
    rw [abs_of_pos (M.f_pos e he q hq)]; exact (h e he q hq).2.1

theorem int_fe {x : ℝ → ℝ} (hx : Integrable x M.m) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    Integrable (fun q => x q * M.fe e q) M.m := by
  obtain ⟨c, C, -, -, h⟩ := M.density_bounds
  exact int_mul hx (M.fe_meas e) (C := C) fun q hq => (h e he q hq).2.2

/-- Integrability against one density is integrability against Lebesgue measure. -/
theorem int_of_f {x : ℝ → ℝ} {e : ℝ} (he : e ∈ Set.Icc 0 M.top)
    (h : Integrable (fun q => x q * M.f e q) M.m) : Integrable x M.m := by
  obtain ⟨c, C, hc, -, hb⟩ := M.density_bounds
  have h1 := int_mul h (M.f_meas e).inv (C := c⁻¹) fun q hq => by
    rw [Pi.inv_apply, abs_of_pos (inv_pos.2 (M.f_pos e he q hq))]
    exact inv_anti₀ hc (hb e he q hq).1
  refine h1.congr (ae_of fun q hq => ?_)
  have := (M.f_pos e he q hq).ne'
  simp only [Pi.inv_apply]; field_simp

theorem const_int (x : ℝ) : Integrable (fun _ => x) M.m := by
  have : Continuous fun _ : ℝ => x := continuous_const
  exact this.continuousOn.integrableOn_Icc

theorem ev_const (x : ℝ) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : M.ev (fun _ => x) e = x := by
  unfold ev
  rw [integral_const_mul]
  have : ∫ q, M.f e q ∂M.m = 1 := M.f_mass e he
  rw [this, mul_one]

theorem ev_add {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.ev (fun q => x q + y q) e = M.ev x e + M.ev y e := by
  unfold ev
  rw [← integral_add (int_f hx he) (int_f hy he)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem ev_mul (c : ℝ) (x : ℝ → ℝ) (e : ℝ) : M.ev (fun q => c * x q) e = c * M.ev x e := by
  unfold ev
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem ev_sub {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.ev (fun q => x q - y q) e = M.ev x e - M.ev y e := by
  unfold ev
  rw [← integral_sub (int_f hx he) (int_f hy he)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem dev_add {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.dev (fun q => x q + y q) e = M.dev x e + M.dev y e := by
  unfold dev
  rw [← integral_add (int_fe hx he) (int_fe hy he)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem dev_mul (c : ℝ) (x : ℝ → ℝ) (e : ℝ) : M.dev (fun q => c * x q) e = c * M.dev x e := by
  unfold dev
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)

theorem ev_mono {x y : ℝ → ℝ} (hx : Integrable x M.m) (hy : Integrable y M.m)
    (h : ∀ᵐ q ∂M.m, x q ≤ y q) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : M.ev x e ≤ M.ev y e := by
  refine integral_mono_ae (int_f hx he) (int_f hy he) ?_
  filter_upwards [h, ae_of (M := M) fun q hq => (M.f_pos e he q hq).le] with q h1 h2
  exact mul_le_mul_of_nonneg_right h1 h2

theorem ev_congr {x y : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, x q = y q) (e : ℝ) : M.ev x e = M.ev y e :=
  integral_congr_ae (by filter_upwards [h] with q hq; rw [hq])

theorem dev_congr {x y : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, x q = y q) (e : ℝ) : M.dev x e = M.dev y e :=
  integral_congr_ae (by filter_upwards [h] with q hq; rw [hq])

/-- The densities are Lipschitz in effort, uniformly in output. -/
theorem f_lipschitz (M : EffortModel) : ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Set.Icc 0 M.top,
    ∀ e' ∈ Set.Icc 0 M.top, ∀ q ∈ Set.Icc M.a M.b, |M.f e' q - M.f e q| ≤ C * |e' - e| := by
  obtain ⟨c, C, -, hC, h⟩ := M.density_bounds
  refine ⟨C, hC, fun e he e' he' q hq => ?_⟩
  have := (convex_Icc 0 M.top).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => M.f x q) (fun x hx => M.f_deriv x hx q hq)
    (fun x hx => (h x hx q hq).2.2) he he'
  simpa [Real.norm_eq_abs] using this

/-- The expectation of an integrable function is Lipschitz in effort. -/
theorem ev_lipschitz {x : ℝ → ℝ} (hx : Integrable x M.m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ e ∈ Set.Icc 0 M.top, ∀ e' ∈ Set.Icc 0 M.top, |M.ev x e' - M.ev x e| ≤ C * |e' - e| := by
  obtain ⟨C, hC, h⟩ := M.f_lipschitz
  refine ⟨C * ∫ q, |x q| ∂M.m, mul_nonneg hC.le (integral_nonneg fun q => abs_nonneg _),
    fun e he e' he' => ?_⟩
  unfold ev
  rw [← integral_sub (int_f hx he') (int_f hx he), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hx.abs.mul_const (C * |e' - e|))
    (ae_of fun q hq => ?_)).trans (le_of_eq ?_)
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h e he e' he' q hq) (abs_nonneg _)
  · rw [integral_mul_const]; ring

theorem ev_continuousOn {x : ℝ → ℝ} (hx : Integrable x M.m) :
    ContinuousOn (M.ev x) (Set.Icc 0 M.top) := by
  obtain ⟨C, hC, h⟩ := ev_lipschitz hx
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun e' he' e he => by
    rw [Real.dist_eq, Real.dist_eq]; exact h e he e' he').continuousOn

/-- **Differentiation under the integral** at interior efforts. -/
theorem ev_hasDerivAt {x : ℝ → ℝ} (hx : Integrable x M.m) {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) :
    HasDerivAt (M.ev x) (M.dev x e) e := by
  obtain ⟨c, C, -, -, h⟩ := M.density_bounds
  have heI := Set.Ioo_subset_Icc_self he
  have hs : Set.Ioo 0 M.top ∈ nhds e := Ioo_mem_nhds he.1 he.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M.m) (x₀ := e)
    (F := fun e q => x q * M.f e q) (F' := fun e q => x q * M.fe e q)
    (bound := fun q => |x q| * C) hs
    (by filter_upwards [hs] with y hy using (int_f hx (Set.Ioo_subset_Icc_self hy)).1)
    (int_f hx heI) (int_fe hx heI).1
    (ae_of fun q hq y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h y (Set.Ioo_subset_Icc_self hy) q hq).2.2 (abs_nonneg _))
    (hx.abs.mul_const C)
    (ae_of fun q hq y hy => ((M.f_deriv y (Set.Ioo_subset_Icc_self hy) q hq).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).const_mul (x q))).2

/-- The density derivatives integrate to zero. -/
theorem dev_const (x : ℝ) {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) : M.dev (fun _ => x) e = 0 := by
  have h1 := ev_hasDerivAt (const_int (M := M) x) he
  have h2 : HasDerivAt (M.ev fun _ => x) 0 e := by
    refine (hasDerivAt_const e x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds he.1 he.2] with y hy using ev_const x (Set.Ioo_subset_Icc_self hy)
  exact h1.unique h2

theorem fe_mass {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) : ∫ q, M.fe e q ∂M.m = 0 := by
  have := dev_const (M := M) 1 he
  simpa [dev] using this

theorem agent_hasDerivAt {v : ℝ → ℝ} (hv : Integrable v M.m) {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) :
    HasDerivAt (M.agent v) (M.dev v e - M.dpsi e) e :=
  (ev_hasDerivAt hv he).sub (M.psi_deriv e he)

/-! ### The programs -/

/-- Admissible contracts: measurable, with expected payment and utility. -/
def Contract (M : EffortModel) (U : Utility) (t : ℝ → ℝ) : Prop :=
  Measurable t ∧ (∀ᵐ q ∂M.m, t q ∈ U.transfers) ∧ Integrable (fun q => U.u (t q)) M.m ∧
    Integrable t M.m

/-- Admissible profiles of utility levels. -/
def Profile (M : EffortModel) (U : Utility) (v : ℝ → ℝ) : Prop :=
  Measurable v ∧ (∀ᵐ q ∂M.m, v q ∈ U.levels) ∧ Integrable v M.m ∧
    Integrable (fun q => U.h (v q)) M.m

/-- The constraints (5.18), against all efforts, and (5.19), on the utilities `v(q) = u(t(q))`. -/
def Global (M : EffortModel) (U0 e : ℝ) (v : ℝ → ℝ) : Prop :=
  e ∈ Set.Icc 0 M.top ∧ (∀ e' ∈ Set.Icc 0 M.top, M.agent v e' ≤ M.agent v e) ∧ U0 ≤ M.agent v e

/-- The constraints (5.20) and (5.19) on the utilities `v(q) = u(t(q))`. As `ψ'(ē) = +∞`, the
effort `ē` cannot satisfy (5.20). -/
def Local (M : EffortModel) (U0 e : ℝ) (v : ℝ → ℝ) : Prop :=
  e ∈ Set.Ico 0 M.top ∧ M.dev v e = M.dpsi e ∧ U0 ≤ M.agent v e

/-- The principal's expected profit. -/
noncomputable def profit (M : EffortModel) (S t : ℝ → ℝ) (e : ℝ) : ℝ := M.ev (fun q => S q - t q) e

/-- **Program `(P)`** (p. 192): `(t, e)` is feasible and at least as profitable as every feasible
pair of a contract and an effort. -/
def IsSecondBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S t : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Contract U t ∧ M.Global U0 e fun q => U.u (t q)) ∧
    ∀ t' e', M.Contract U t' → (M.Global U0 e' fun q => U.u (t' q)) →
      M.profit S t' e' ≤ M.profit S t e

/-- **The relaxed program `(P^R)`** (p. 193). -/
def IsRelaxedBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S t : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Contract U t ∧ M.Local U0 e fun q => U.u (t q)) ∧
    ∀ t' e', M.Contract U t' → (M.Local U0 e' fun q => U.u (t' q)) →
      M.profit S t' e' ≤ M.profit S t e

/-- Program `(P)` in utility levels. -/
def IsLevelSecondBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S v : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Profile U v ∧ M.Global U0 e v) ∧ ∀ w e', M.Profile U w → M.Global U0 e' w →
    M.profit S (fun q => U.h (w q)) e' ≤ M.profit S (fun q => U.h (v q)) e

/-- Program `(P^R)` in utility levels. -/
def IsLevelRelaxedBest (M : EffortModel) (U : Utility) (U0 : ℝ) (S v : ℝ → ℝ) (e : ℝ) : Prop :=
  (M.Profile U v ∧ M.Local U0 e v) ∧ ∀ w e', M.Profile U w → M.Local U0 e' w →
    M.profit S (fun q => U.h (w q)) e' ≤ M.profit S (fun q => U.h (v q)) e

theorem agent_congr {v w : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, v q = w q) (e : ℝ) :
    M.agent v e = M.agent w e := by unfold agent; rw [ev_congr h]

theorem global_congr {v w : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, v q = w q) {e : ℝ} :
    M.Global U0 e v ↔ M.Global U0 e w := by
  unfold Global; simp only [agent_congr h]

theorem local_congr {v w : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, v q = w q) {e : ℝ} :
    M.Local U0 e v ↔ M.Local U0 e w := by
  unfold Local; rw [agent_congr h, dev_congr h]

theorem profit_congr {t s : ℝ → ℝ} (h : ∀ᵐ q ∂M.m, t q = s q) (S : ℝ → ℝ) (e : ℝ) :
    M.profit S t e = M.profit S s e :=
  ev_congr (by filter_upwards [h] with q hq; rw [hq]) e

/-- The utility profile of a contract, in a measurable version. -/
theorem Contract.profile {t : ℝ → ℝ} (ht : M.Contract U t) :
    ∃ v, M.Profile U v ∧ (∀ᵐ q ∂M.m, v q = U.u (t q)) ∧ ∀ᵐ q ∂M.m, U.h (v q) = t q := by
  obtain ⟨hu, hum, hue⟩ := exists_measurable_extension U.transfers_convex U.u_continuousOn
  have h1 : ∀ᵐ q ∂M.m, hu (t q) = U.u (t q) := by
    filter_upwards [ht.2.1] with q hq using hue _ hq
  have h2 : ∀ᵐ q ∂M.m, U.h (hu (t q)) = t q := by
    filter_upwards [h1, ht.2.1] with q j1 j2; rw [j1, U.h_u _ j2]
  refine ⟨fun q => hu (t q), ⟨hum.comp ht.1, ?_, ht.2.2.1.congr ?_, ht.2.2.2.congr ?_⟩, h1, h2⟩
  · filter_upwards [h1, ht.2.1] with q j1 j2; rw [j1]; exact U.u_mem _ j2
  · filter_upwards [h1] with q j using j.symm
  · filter_upwards [h2] with q j using j.symm

/-- The contract of a utility profile, in a measurable version. -/
theorem Profile.contract {v : ℝ → ℝ} (hv : M.Profile U v) :
    ∃ t, M.Contract U t ∧ (∀ᵐ q ∂M.m, v q = U.u (t q)) ∧ ∀ᵐ q ∂M.m, U.h (v q) = t q := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have h1 : ∀ᵐ q ∂M.m, hh (v q) = U.h (v q) := by
    filter_upwards [hv.2.1] with q hq using hhe _ hq
  have h2 : ∀ᵐ q ∂M.m, v q = U.u (hh (v q)) := by
    filter_upwards [h1, hv.2.1] with q j1 j2; rw [j1, U.u_h _ j2]
  refine ⟨fun q => hh (v q), ⟨hhm.comp hv.1, ?_, hv.2.2.1.congr h2, hv.2.2.2.congr ?_⟩, h2, ?_⟩
  · filter_upwards [h1, hv.2.1] with q j1 j2; rw [j1]; exact U.h_mem _ j2
  · filter_upwards [h1] with q j using j.symm
  · filter_upwards [h1] with q j using j.symm

/-- **The change of variables** `v = u(t)` in both programs. -/
theorem levels_iff {S t v : ℝ → ℝ} {e : ℝ} (ht : M.Contract U t) (hv : M.Profile U v)
    (h1 : ∀ᵐ q ∂M.m, v q = U.u (t q)) :
    (M.IsSecondBest U U0 S t e ↔ M.IsLevelSecondBest U U0 S v e) ∧
      (M.IsRelaxedBest U U0 S t e ↔ M.IsLevelRelaxedBest U U0 S v e) := by
  have h2 : ∀ᵐ q ∂M.m, U.h (v q) = t q := by
    filter_upwards [h1, ht.2.1] with q j1 j2; rw [j1, U.h_u _ j2]
  constructor
  · constructor
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨hv, (global_congr h1).2 g⟩, fun w e' hw hg => ?_⟩
      obtain ⟨s, hs, s1, s2⟩ := hw.contract
      rw [profit_congr h2, profit_congr s2]
      exact hopt s e' hs ((global_congr s1).1 hg)
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨ht, (global_congr h1).1 g⟩, fun s e' hs hg => ?_⟩
      obtain ⟨w, hw, s1, s2⟩ := hs.profile
      rw [← profit_congr h2, ← profit_congr s2]
      exact hopt w e' hw ((global_congr s1).2 hg)
  · constructor
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨hv, (local_congr h1).2 g⟩, fun w e' hw hg => ?_⟩
      obtain ⟨s, hs, s1, s2⟩ := hw.contract
      rw [profit_congr h2, profit_congr s2]
      exact hopt s e' hs ((local_congr s1).1 hg)
    · rintro ⟨⟨-, g⟩, hopt⟩
      refine ⟨⟨ht, (local_congr h1).1 g⟩, fun s e' hs hg => ?_⟩
      obtain ⟨w, hw, s1, s2⟩ := hs.profile
      rw [← profit_congr h2, ← profit_congr s2]
      exact hopt w e' hw ((local_congr s1).2 hg)

theorem profit_eq {S t : ℝ → ℝ} (hS : Integrable S M.m) (ht : Integrable t M.m) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) : M.profit S t e = M.ev S e - M.ev t e := ev_sub hS ht he

/-! ### The relaxed problem at a given effort -/

/-- A convex inverse utility has a supporting line at every interior level. -/
theorem exists_support {x : ℝ} (hx : x ∈ interior U.levels) :
    ∃ k : ℝ, ∀ y ∈ U.levels, U.h x + k * (y - x) ≤ U.h y := by
  refine ⟨derivWithin U.h (Set.Ioi x) x, fun y hy => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · have h1 := U.h_convex.rightDeriv_le_slope_of_mem_interior hx hy h
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · subst h; simp
  · have h1 := (U.h_convex.slope_le_leftDeriv_of_mem_interior hy hx h).trans
      (U.h_convex.leftDeriv_le_rightDeriv_of_mem_interior hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith

/-- For a strictly risk-averse agent the supporting line touches only at the level itself. -/
theorem support_lt (hU : U.RiskAverse) {x k : ℝ} (hx : x ∈ U.levels)
    (h : ∀ y ∈ U.levels, U.h x + k * (y - x) ≤ U.h y) {y : ℝ} (hy : y ∈ U.levels) (hne : y ≠ x) :
    U.h x + k * (y - x) < U.h y := by
  have h1 := hU.2 hx hy hne.symm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h2 := h _ (U.levels_convex hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num))
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- If the mean of a profile is not an interior level, the profile is constant. -/
theorem const_of_mean {v : ℝ → ℝ} (hv : M.Profile U v) {e : ℝ} (he : e ∈ Set.Icc 0 M.top)
    (hm : M.ev v e ∉ interior U.levels) : ∀ᵐ q ∂M.m, v q = M.ev v e := by
  set x := M.ev v e with hx
  have hz : M.ev (fun q => v q - x) e = 0 := by
    rw [ev_sub hv.2.2.1 (const_int x) he, ev_const x he, ← hx, sub_self]
  have hi := int_f (hv.2.2.1.sub (const_int x)) he
  have hne : (ae M.m).NeBot := by
    rw [ae_neBot]
    intro h0
    have h1 : ∫ q, M.f e q ∂M.m = 1 := M.f_mass e he
    rw [h0, integral_zero_measure] at h1
    exact zero_ne_one h1
  have hsplit : (∀ y ∈ U.levels, y ≤ x) ∨ ∀ y ∈ U.levels, x ≤ y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨y, hy, h1⟩, z, hz, h2⟩ := hcon
    exact hm (interior_maximal (s := U.levels) (t := Set.Ioo z y)
      (fun w hw => U.mem_of_between hz hy hw.1.le hw.2.le) isOpen_Ioo ⟨h2, h1⟩)
  rcases hsplit with h | h
  · have h1 : ∀ᵐ q ∂M.m, 0 ≤ (x - v q) * M.f e q := by
      filter_upwards [hv.2.1, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
      exact mul_nonneg (sub_nonneg.2 (h _ j1)) j2.le
    have e1 : (fun q => (x - v q) * M.f e q) = fun q => -((v q - x) * M.f e q) := by
      funext q; ring
    have h2 : ∫ q, (x - v q) * M.f e q ∂M.m = 0 := by
      rw [e1, integral_neg]; exact neg_eq_zero.2 hz
    have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 (by rw [e1]; exact hi.neg)).1 h2
    filter_upwards [h3, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
    have := (mul_eq_zero.1 j1).resolve_right j2.ne'
    linarith
  · have h1 : ∀ᵐ q ∂M.m, 0 ≤ (v q - x) * M.f e q := by
      filter_upwards [hv.2.1, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
      exact mul_nonneg (sub_nonneg.2 (h _ j1)) j2.le
    have h3 := (integral_eq_zero_iff_of_nonneg_ae h1 hi).1 hz
    filter_upwards [h3, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
    have := (mul_eq_zero.1 j1).resolve_right j2.ne'
    linarith

theorem m_neBot (M : EffortModel) : (ae M.m).NeBot := by
  rw [ae_neBot]
  intro h0
  have h1 : ∫ q, M.f 0 q ∂M.m = 1 := M.f_mass 0 ⟨le_rfl, M.top_pos.le⟩
  rw [h0, integral_zero_measure] at h1
  exact zero_ne_one h1

/-- **Jensen's inequality**: the mean of a profile is a utility level, and giving it for sure costs
no more; with strict risk aversion it costs as much only if the profile is constant. -/
theorem jensen {v : ℝ → ℝ} (hv : M.Profile U v) {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    M.ev v e ∈ U.levels ∧ U.h (M.ev v e) ≤ M.ev (fun q => U.h (v q)) e ∧
      (U.RiskAverse → M.ev (fun q => U.h (v q)) e ≤ U.h (M.ev v e) →
        ∀ᵐ q ∂M.m, v q = M.ev v e) := by
  have hne := M.m_neBot
  set x := M.ev v e with hx
  by_cases hm : x ∈ interior U.levels
  · obtain ⟨k, hk⟩ := exists_support hm
    have i1 : Integrable (fun q => v q - x) M.m := hv.2.2.1.sub (const_int (M := M) x)
    have i2 : Integrable (fun q => U.h x + k * (v q - x)) M.m :=
      (const_int (U.h x)).add (i1.const_mul k)
    have h1 : M.ev (fun q => U.h x + k * (v q - x)) e = U.h x := by
      rw [ev_add (const_int _) (i1.const_mul k) he, ev_const _ he, ev_mul,
        ev_sub hv.2.2.1 (const_int x) he, ev_const _ he, ← hx, sub_self, mul_zero, add_zero]
    have h2 : ∀ᵐ q ∂M.m, U.h x + k * (v q - x) ≤ U.h (v q) := by
      filter_upwards [hv.2.1] with q hq using hk _ hq
    refine ⟨interior_subset hm, h1 ▸ ev_mono i2 hv.2.2.2 h2 he, fun hU hle => ?_⟩
    have i3 := int_f (hv.2.2.2.sub i2) he
    have h3 : ∀ᵐ q ∂M.m, 0 ≤ (U.h (v q) - (U.h x + k * (v q - x))) * M.f e q := by
      filter_upwards [h2, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2
      exact mul_nonneg (sub_nonneg.2 j1) j2.le
    have h4 : ∫ q, (U.h (v q) - (U.h x + k * (v q - x))) * M.f e q ∂M.m = 0 := by
      have h5 : M.ev (fun q => U.h (v q) - (U.h x + k * (v q - x))) e = _ :=
        ev_sub hv.2.2.2 i2 he
      rw [h1] at h5
      refine le_antisymm ?_ (integral_nonneg_of_ae h3)
      change M.ev _ e ≤ 0
      rw [h5]; linarith
    have h6 := (integral_eq_zero_iff_of_nonneg_ae h3 i3).1 h4
    filter_upwards [h6, hv.2.1, ae_of (M := M) fun q hq => M.f_pos e he q hq] with q j1 j2 j3
    by_contra hcon
    have := support_lt hU (interior_subset hm) hk j2 hcon
    have := (mul_eq_zero.1 j1).resolve_right j3.ne'
    linarith
  · have h := const_of_mean hv he hm
    obtain ⟨q0, h1, h2⟩ := (h.and hv.2.1).exists
    refine ⟨by rw [← hx] at h1; rw [← h1]; exact h2, ?_, fun _ _ => h⟩
    rw [ev_congr (y := fun _ => U.h x) (by filter_upwards [h] with q j; rw [j]), ev_const _ he]

/-- The mixture `s v + (1 - s) y` of a profile with a sure level. -/
theorem Profile.mix {v : ℝ → ℝ} (hv : M.Profile U v) {y s : ℝ} (hy : y ∈ U.levels) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : M.Profile U (fun q => s * v q + (1 - s) * y) ∧
      ∀ e ∈ Set.Icc 0 M.top, M.ev (fun q => U.h (s * v q + (1 - s) * y)) e ≤
        s * M.ev (fun q => U.h (v q)) e + (1 - s) * U.h y := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  have hmeas : Measurable fun q => s * v q + (1 - s) * y := (hv.1.const_mul s).add_const _
  have hlev : ∀ᵐ q ∂M.m, s * v q + (1 - s) * y ∈ U.levels := by
    filter_upwards [hv.2.1] with q hq
    exact U.levels_convex hq hy h0 (sub_nonneg.2 h1) (by ring)
  have hle : ∀ᵐ q ∂M.m, U.h (s * v q + (1 - s) * y) ≤ s * U.h (v q) + (1 - s) * U.h y := by
    filter_upwards [hv.2.1] with q hq
    exact U.h_convex.2 hq hy h0 (sub_nonneg.2 h1) (by ring)
  have hint : Integrable (fun q => U.h (s * v q + (1 - s) * y)) M.m := by
    refine Integrable.mono' (hv.2.2.2.abs.add (const_int |U.h y|)) ?_ ?_
    · refine (hhm.comp hmeas).aestronglyMeasurable.congr ?_
      filter_upwards [hlev] with q hq using hhe _ hq
    · filter_upwards [hv.2.1] with q hq
      have hb : |U.h (s * v q + (1 - s) * y)| ≤ max |U.h (v q)| |U.h y| := by
        rcases le_total (v q) y with h | h
        · exact (Densities.abs_h_le hq hy (by nlinarith) (by nlinarith)).2
        · rw [max_comm]
          exact (Densities.abs_h_le hy hq (by nlinarith) (by nlinarith)).2
      exact hb.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  have i2 : Integrable (fun q => s * U.h (v q) + (1 - s) * U.h y) M.m :=
    (hv.2.2.2.const_mul s).add (const_int _)
  refine ⟨⟨hmeas, hlev, (hv.2.2.1.const_mul s).add (const_int _), hint⟩, fun e he => ?_⟩
  refine (ev_mono hint i2 hle he).trans (le_of_eq ?_)
  rw [ev_add (hv.2.2.2.const_mul s) (const_int _) he, ev_mul, ev_const _ he]

/-- **The relaxed problem at its effort is a problem of Chapter 4.** At a positive effort `e` the
solution of `(P^R)` solves the two-effort problem of Appendix 4.2 with densities `f(·|e)` and
`f(·|e) - c f_e(·|e)` and disutility `c ψ'(e)`, for a small `c > 0`. There the incentive constraint
is the inequality `∫ v f_e ≥ ψ'(e)`: the sign of the multiplier follows, and is not assumed. -/
theorem relaxed_two_effort {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ}
    (hv : M.IsLevelRelaxedBest U U0 S v e) (he0 : 0 < e) :
    ∃ (c : ℝ) (D : Densities ℝ), 0 < c ∧ D.m = M.m ∧ D.f1 = M.f e ∧
      (D.f0 = fun q => M.f e q - c * M.fe e q) ∧
      D.IsLevelMin U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) v ∧
      ∀ w, M.Profile U w → M.Local U0 e w →
        D.LevelFeasible U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) w := by
  obtain ⟨⟨hprof, he, hic, hpc⟩, hopt⟩ := hv
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, he.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨k, C, hk, hC, hb⟩ := M.density_bounds
  have hc : 0 < k / C := div_pos hk hC
  set c := k / C with hcdef
  have hfeint : Integrable (M.fe e) M.m := by
    simpa using int_fe (const_int (M := M) 1) heI
  have hfint : Integrable (M.f e) M.m := by simpa using int_f (const_int (M := M) 1) heI
  let D : Densities ℝ :=
    { m := M.m, f0 := fun q => M.f e q - c * M.fe e q, f1 := M.f e
      f0_meas := (M.f_meas e).sub ((M.fe_meas e).const_mul c), f1_meas := M.f_meas e
      f0_nonneg := ae_of fun q hq => by
        obtain ⟨h1, -, h2⟩ := hb e heI q hq
        have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hc.le
        have h4 : c * C = k := div_mul_cancel₀ _ hC.ne'
        linarith
      f1_pos := ae_of fun q hq => M.f_pos e heI q hq
      f0_mass := by
        rw [integral_sub hfint (hfeint.const_mul c), integral_const_mul, fe_mass hI, mul_zero,
          sub_zero]
        exact M.f_mass e heI
      f1_mass := M.f_mass e heI }
  have hd := M.dpsi_pos e hI
  have hf0 : ∀ w, Integrable w M.m → Integrable (fun q => w q * (M.f e q - c * M.fe e q)) M.m ∧
      ∫ q, w q * (M.f e q - c * M.fe e q) ∂M.m = M.ev w e - c * M.dev w e := by
    intro w hw
    have e1 : (fun q => w q * (M.f e q - c * M.fe e q)) =
        fun q => w q * M.f e q - c * (w q * M.fe e q) := by funext q; ring
    rw [e1]
    refine ⟨(int_f hw heI).sub ((int_fe hw heI).const_mul c), ?_⟩
    rw [integral_sub (int_f hw heI) ((int_fe hw heI).const_mul c), integral_const_mul]; rfl
  have hfeas : ∀ w, D.LevelFeasible U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) w ↔
      M.Profile U w ∧ M.dpsi e ≤ M.dev w e ∧ U0 ≤ M.agent w e := by
    intro w
    constructor
    · rintro ⟨a1, a2, -, a4, a5, a6, a7⟩
      have hw : Integrable w M.m := int_of_f heI a4
      refine ⟨⟨a1, a2, hw, int_of_f heI a5⟩, ?_, ?_⟩
      · change ∫ q, w q * (M.f e q - c * M.fe e q) ∂M.m ≤ M.ev w e - _ at a6
        rw [(hf0 w hw).2] at a6
        exact le_of_mul_le_mul_left (by linarith) hc
      · change _ ≤ M.ev w e - _ at a7
        unfold agent; linarith
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
      refine ⟨a1, a2, (hf0 w a3).1, int_f a3 heI, int_f a4 heI, ?_, ?_⟩
      · change ∫ q, w q * (M.f e q - c * M.fe e q) ∂M.m ≤ M.ev w e - _
        rw [(hf0 w a3).2]
        have := mul_le_mul_of_nonneg_left a5 hc.le
        linarith
      · change _ ≤ M.ev w e - _
        unfold agent at a6; linarith
  refine ⟨c, D, hc, rfl, rfl, rfl, ⟨(hfeas v).2 ⟨hprof, hic.ge, hpc⟩, fun w hw => ?_⟩,
    fun w h1 h2 => (hfeas w).2 ⟨h1, h2.2.1.ge, h2.2.2⟩⟩
  obtain ⟨w1, w2, w3⟩ := (hfeas w).1 hw
  -- slacken the incentive constraint by mixing with the sure mean
  have hdw : 0 < M.dev w e := hd.trans_le w2
  set s := M.dpsi e / M.dev w e with hs
  have hs0 : 0 ≤ s := (div_pos hd hdw).le
  have hs1 : s ≤ 1 := (div_le_one hdw).2 w2
  obtain ⟨j1, j2, -⟩ := jensen w1 heI
  obtain ⟨x1, x2⟩ := w1.mix j1 hs0 hs1
  have k1 := hopt _ e x1 ⟨he, by
      rw [dev_add (w1.2.2.1.const_mul s) (const_int _) heI, dev_mul, dev_const _ hI, add_zero, hs,
        div_mul_cancel₀ _ hdw.ne'], by
      unfold agent
      rw [ev_add (w1.2.2.1.const_mul s) (const_int _) heI, ev_mul, ev_const _ heI]
      unfold agent at w3; linarith⟩
  rw [profit_eq hS x1.2.2.2 heI, profit_eq hS hprof.2.2.2 heI] at k1
  have k2 := x2 e heI
  have k3 := mul_le_mul_of_nonneg_left j2 (sub_nonneg.2 hs1)
  change M.ev (fun q => U.h (v q)) e ≤ M.ev (fun q => U.h (w q)) e
  linarith

/-- **Uniqueness**: two solutions of the relaxed problem with the same positive effort agree almost
everywhere, for a strictly risk-averse agent. -/
theorem relaxed_unique (hU : U.RiskAverse) {S v w : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ}
    (he0 : 0 < e) (hv : M.IsLevelRelaxedBest U U0 S v e) (hw : M.IsLevelRelaxedBest U U0 S w e) :
    ∀ᵐ q ∂M.m, v q = w q := by
  obtain ⟨c, D, -, em, e1, -, hmin, hf⟩ := relaxed_two_effort hS hv he0
  have heI := Set.Ico_subset_Icc_self hv.1.2.1
  have h1 := hw.2 v e hv.1.1 hv.1.2
  rw [profit_eq hS hv.1.1.2.2.2 heI, profit_eq hS hw.1.1.2.2.2 heI] at h1
  have h2 : D.IsLevelMin U (U0 + M.psi e - c * M.dpsi e) (c * M.dpsi e) w := by
    refine ⟨hf w hw.1.1 hw.1.2, fun x hx => le_trans ?_ (hmin.2 x hx)⟩
    rw [em, e1]
    change M.ev (fun q => U.h (w q)) e ≤ M.ev (fun q => U.h (v q)) e
    linarith
  have := Densities.continuum_unique hU hmin h2
  rwa [em] at this

/-- **Equations (5.22) and (5.25)-(5.27)** (Laffont-Martimort, pp. 193-194), in utility levels.
Let `(v, e)` solve the relaxed problem at a positive effort, with interior payments almost
everywhere, and let the agent be strictly risk averse. Then the participation constraint binds and
there are multipliers `λ > 0` of (5.20) and `μ > 0` of (5.19) with
`1/u'(t(q)) = μ + λ f_e(q|e)/f(q|e)`, `μ = E[1/u'(t)]` and `λ ψ'(e) = cov(u(t), 1/u'(t))`. -/
theorem equation_5_22_levels (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (hv : M.IsLevelRelaxedBest U U0 S v e)
    (he0 : 0 < e) (hint : ∀ᵐ q ∂M.m, v q ∈ interior U.levels) :
    M.agent v e = U0 ∧ ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂M.m, 1 / du (U.h (v q)) = mu + lam * (M.fe e q / M.f e q)) ∧
      mu = M.ev (fun q => 1 / du (U.h (v q))) e ∧
      lam * M.dpsi e = M.ev (fun q => v q * (1 / du (U.h (v q)))) e -
        M.ev v e * M.ev (fun q => 1 / du (U.h (v q))) e := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hv.1.2.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨c, D, hc, em, e1, e0, hmin, -⟩ := relaxed_two_effort hS hv he0
  obtain ⟨-, h2, lam, mu, l1, l2, l3, -, l5, l6⟩ :=
    Densities.continuum_foc hU hdu (mul_pos hc (M.dpsi_pos e hI)) hmin (by rw [em]; exact hint)
  rw [em, e1] at h2 l5 l6
  rw [em] at l3
  refine ⟨?_, lam * c, mu, mul_pos l1 hc, l2, ?_, l5, ?_⟩
  · change M.ev v e - _ = _ at h2
    unfold agent; linarith
  · filter_upwards [l3, ae_of (M := M) fun q hq => M.f_pos e heI q hq] with q j1 j2
    rw [j1, Densities.lr, e1, e0]
    ring
  · rw [mul_assoc]; exact l6

/-- **Equations (5.22) and (5.25)-(5.27)** (Laffont-Martimort, pp. 193-194), for the contract. The
relaxed problem `(P^R)` compares `(t, e)` with all contracts and all efforts that satisfy (5.19)
and (5.20). At a solution with a positive effort and interior payments the participation constraint
binds, (5.22) holds almost everywhere with `λ > 0` and `μ > 0`, `μ = E[1/u'(t)]`, and
`λ ψ'(e) = cov(u(t), 1/u'(t)) > 0`. The multipliers and their signs are derived. -/
theorem equation_5_22 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {S t : ℝ → ℝ}
    (hS : Integrable S M.m) {e : ℝ} (ht : M.IsRelaxedBest U U0 S t e) (he0 : 0 < e)
    (hint : ∀ᵐ q ∂M.m, U.u (t q) ∈ interior U.levels) :
    M.ev (fun q => U.u (t q)) e - M.psi e = U0 ∧ ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂M.m, 1 / du (t q) = mu + lam * (M.fe e q / M.f e q)) ∧
      mu = M.ev (fun q => 1 / du (t q)) e ∧
      (∀ᵐ q ∂M.m, lam * (M.fe e q / M.f e q) = 1 / du (t q) - M.ev (fun q => 1 / du (t q)) e) ∧
      lam * M.dpsi e = M.ev (fun q => U.u (t q) * (1 / du (t q))) e -
        M.ev (fun q => U.u (t q)) e * M.ev (fun q => 1 / du (t q)) e ∧
      0 < M.ev (fun q => U.u (t q) * (1 / du (t q))) e -
        M.ev (fun q => U.u (t q)) e * M.ev (fun q => 1 / du (t q)) e := by
  obtain ⟨v, hv, s1, s2⟩ := ht.1.1.profile
  have hmin := (levels_iff ht.1.1 hv s1).2.1 ht
  obtain ⟨h1, lam, mu, l1, l2, l3, l4, l5⟩ := equation_5_22_levels hU hdu hS hmin he0 (by
    filter_upwards [s1, hint] with q j1 j2; rw [j1]; exact j2)
  have a1 : M.ev (fun q => 1 / du (U.h (v q))) e = M.ev (fun q => 1 / du (t q)) e :=
    ev_congr (by filter_upwards [s2] with q j; rw [j]) e
  have a2 : M.ev (fun q => v q * (1 / du (U.h (v q)))) e =
      M.ev (fun q => U.u (t q) * (1 / du (t q))) e :=
    ev_congr (by filter_upwards [s1, s2] with q j j'; rw [j', j]) e
  rw [a1] at l4
  rw [a1, a2, ev_congr s1] at l5
  have l3' : ∀ᵐ q ∂M.m, 1 / du (t q) = mu + lam * (M.fe e q / M.f e q) := by
    filter_upwards [l3, s2] with q j1 j2; rw [← j1, j2]
  refine ⟨?_, lam, mu, l1, l2, l3', l4, ?_, l5, ?_⟩
  · rw [← h1, agent, ev_congr s1]
  · filter_upwards [l3'] with q j; rw [← l4, j]; ring
  · rw [← l5]; exact mul_pos l1 (M.dpsi_pos e ⟨he0, ht.1.2.1.2⟩)

/-- **The monotone likelihood ratio property (5.23)** at effort `e`, on the compact set of
outputs. -/
def MLRP (M : EffortModel) (e : ℝ) : Prop :=
  StrictMonoOn (fun q => M.fe e q / M.f e q) (Set.Icc M.a M.b)

/-- (5.23) in its differential form implies the property. -/
theorem mlrp_of_deriv {e : ℝ} (he : e ∈ Set.Icc 0 M.top)
    (h : ∀ q ∈ Set.Ioo M.a M.b, 0 < deriv (fun q => M.fe e q / M.f e q) q) : M.MLRP e := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ (by rwa [interior_Icc])
  have h1 : ContinuousOn (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b) := by fun_prop
  have h2 : Set.MapsTo (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b)
      (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := fun q hq => ⟨he, hq⟩
  exact (M.fe_cont.comp h1 h2).div (M.f_cont.comp h1 h2) fun q hq => (M.f_pos e he q hq).ne'

/-- **Proposition 5.2** (Laffont-Martimort, p. 194). Under MLRP the solution of the relaxed problem
is strictly increasing in output, outside a null set. -/
theorem proposition_5_2 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {S t : ℝ → ℝ}
    (hS : Integrable S M.m) {e : ℝ} (ht : M.IsRelaxedBest U U0 S t e) (he0 : 0 < e)
    (hint : ∀ᵐ q ∂M.m, U.u (t q) ∈ interior U.levels) (hmlrp : M.MLRP e) :
    ∃ N : Set ℝ, M.m N = 0 ∧ (∀ q ∉ N, ∀ q' ∉ N, q < q' → t q < t q') ∧
      ∀ q ∉ N, ∀ q' ∉ N, q < q' → U.u (t q) < U.u (t q') := by
  obtain ⟨-, lam, mu, l1, -, l3, -⟩ := equation_5_22 hU hdu hS ht he0 hint
  have hgood := l3.and (hint.and (ht.1.1.2.1.and (ae_of (M := M) fun q hq => hq)))
  refine ⟨{q | ¬ (1 / du (t q) = mu + lam * (M.fe e q / M.f e q) ∧
    U.u (t q) ∈ interior U.levels ∧ t q ∈ U.transfers ∧ q ∈ Set.Icc M.a M.b)}, hgood, ?_⟩
  have key : ∀ q q' : ℝ, (1 / du (t q) = mu + lam * (M.fe e q / M.f e q) ∧
      U.u (t q) ∈ interior U.levels ∧ t q ∈ U.transfers ∧ q ∈ Set.Icc M.a M.b) →
      (1 / du (t q') = mu + lam * (M.fe e q' / M.f e q') ∧
      U.u (t q') ∈ interior U.levels ∧ t q' ∈ U.transfers ∧ q' ∈ Set.Icc M.a M.b) → q < q' →
      U.u (t q) < U.u (t q') := by
    rintro q q' ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hlt
    have h := Utility.inv_marginal_lt_iff hU hdu a2 b2
    rw [U.h_u _ a3, U.h_u _ b3, a1, b1, add_lt_add_iff_left, mul_lt_mul_iff_right₀ l1] at h
    exact h.1 (hmlrp a4 b4 hlt)
  constructor <;> intro q hq q' hq' hlt <;> simp only [Set.mem_ofPred_eq, not_not] at hq hq'
  · exact (U.u_strictMono.lt_iff_lt hq.2.2.1 hq'.2.2.1).1 (key q q' hq hq' hlt)
  · exact key q q' hq hq' hlt

end EffortModel

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first-order approach

Laffont and Martimort, Section 5.2.3 (pp. 193-195).

* `EffortModel.equation_5_24`: under MLRP more effort shifts the distribution of output in the
  sense of first-order stochastic dominance.
* `integral_mul_le_of_monotone`: `∫ v G ≤ 0` for `v` nondecreasing outside a null set, when the
  integrals of `G` over initial segments are nonnegative and the whole integral is zero. This
  replaces the integration by parts of (5.28), which needs a differentiable contract;
  `EffortModel.equation_5_28` is the book's formula.
* `EffortModel.agent_concave`: under CCDF the agent's utility is concave in effort for such `v`.
* `EffortModel.proposition_5_3`: under MLRP and CCDF an interior solution of the relaxed problem
  with a positive effort solves the original problem, against all contracts and all efforts, and
  every solution of the original problem solves the relaxed one.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- The upper level sets of a function that is nondecreasing outside a null set are, up to null
sets, final segments. -/
theorem integral_upper_le {a b : ℝ} {G v : ℝ → ℝ}
    (hG : IntegrableOn G (Set.Icc a b)) (h0 : ∫ q in Set.Icc a b, G q = 0)
    (hpart : ∀ q ∈ Set.Icc a b, 0 ≤ ∫ x in Set.Icc a q, G x) {N : Set ℝ}
    (hN : volume.restrict (Set.Icc a b) N = 0)
    (hv : ∀ q ∈ Set.Icc a b, q ∉ N → ∀ q' ∈ Set.Icc a b, q' ∉ N → q < q' → v q ≤ v q') (s : ℝ) :
    ∫ q in Set.Icc a b, (if s < v q then G q else 0) ≤ 0 := by
  have hNae : ∀ᵐ q ∂volume.restrict (Set.Icc a b), q ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have hI : ∀ᵐ q ∂volume.restrict (Set.Icc a b), q ∈ Set.Icc a b :=
    ae_restrict_mem measurableSet_Icc
  set B := {q | q ∈ Set.Icc a b ∧ q ∉ N ∧ s < v q} with hB
  rcases B.eq_empty_or_nonempty with h | h
  · refine le_of_eq ?_
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (Set.Icc a b))]
    refine integral_congr_ae ?_
    filter_upwards [hNae, hI] with q h1 h2
    have : ¬ s < v q := fun h3 => by
      have : q ∈ B := ⟨h2, h1, h3⟩
      rw [h] at this; exact this
    simp [this]
  · have hbdd : BddBelow B := ⟨a, fun q hq => hq.1.1⟩
    set c := sInf B with hc
    have hac : a ≤ c := le_csInf h fun q hq => hq.1.1
    have hcb : c ≤ b := by
      obtain ⟨q, hq⟩ := h
      exact (csInf_le hbdd hq).trans hq.1.2
    have hne : ∀ᵐ q ∂volume.restrict (Set.Icc a b), q ≠ c := by
      refine ae_restrict_of_ae ?_
      exact measure_eq_zero_iff_ae_notMem.1 (by simp : volume {c} = 0)
    have e1 : ∫ q in Set.Icc a b, (if s < v q then G q else 0) =
        ∫ q in Set.Icc a b, (G q - (Set.Icc a c).indicator G q) := by
      refine integral_congr_ae ?_
      filter_upwards [hNae, hI, hne] with q h1 h2 h3
      by_cases hq : s < v q
      · have : q ∈ B := ⟨h2, h1, hq⟩
        have h4 : c < q := lt_of_le_of_ne (csInf_le hbdd this) (Ne.symm h3)
        have h5 : q ∉ Set.Icc a c := fun h => absurd h.2 (not_le.2 h4)
        simp [hq, h5]
      · have h4 : q ≤ c := by
          by_contra hcon
          obtain ⟨x, hx, hxq⟩ := exists_lt_of_csInf_lt h (not_le.1 hcon)
          exact hq (hx.2.2.trans_le (hv x hx.1 hx.2.1 q h2 h1 hxq))
        have h5 : q ∈ Set.Icc a c := ⟨h2.1, h4⟩
        simp [hq, h5]
    have hsub : Set.Icc a b ∩ Set.Icc a c = Set.Icc a c :=
      Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hcb)
    rw [e1, integral_sub hG (hG.indicator measurableSet_Icc), h0,
      setIntegral_indicator measurableSet_Icc, hsub, zero_sub]
    exact neg_nonpos.2 (hpart c ⟨hac, hcb⟩)

/-- The bounded case of `integral_mul_le_of_monotone`, by Fubini's theorem. -/
theorem integral_mul_le_bounded {a b : ℝ} {G v : ℝ → ℝ} (hGm : Measurable G)
    (hG : IntegrableOn G (Set.Icc a b)) (h0 : ∫ q in Set.Icc a b, G q = 0)
    (hpart : ∀ q ∈ Set.Icc a b, 0 ≤ ∫ x in Set.Icc a q, G x) (hvm : Measurable v) {N : Set ℝ}
    (hN : volume.restrict (Set.Icc a b) N = 0)
    (hv : ∀ q ∈ Set.Icc a b, q ∉ N → ∀ q' ∈ Set.Icc a b, q' ∉ N → q < q' → v q ≤ v q') {n : ℝ}
    (hn : ∀ q, -n ≤ v q ∧ v q ≤ n) : ∫ q in Set.Icc a b, v q * G q ≤ 0 := by
  set μ := volume.restrict (Set.Icc a b) with hμ
  set ν := volume.restrict (Set.Ioc (-n) n) with hν
  have hinner : ∀ q, ∫ s, (if s < v q then G q else 0) ∂ν = v q * G q + n * G q := by
    intro q
    have e1 : (fun s => if s < v q then G q else 0) = (Set.Iio (v q)).indicator fun _ => G q := by
      funext s; simp [Set.indicator_apply]
    have e2 : Set.Ioc (-n) n ∩ Set.Iio (v q) = Set.Ioo (-n) (v q) := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (Set.mem_Iio.1 h2).le.trans (hn q).2⟩, h2⟩
    rw [e1, hν, setIntegral_indicator measurableSet_Iio, e2, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (hn q).1]
    ring
  have hint : Integrable (Function.uncurry fun q s => if s < v q then G q else 0) (μ.prod ν) := by
    refine Integrable.mono (hG.comp_fst ν) (Measurable.aestronglyMeasurable ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · exact Measurable.ite (measurableSet_lt measurable_snd (hvm.comp measurable_fst))
        (hGm.comp measurable_fst) measurable_const
    · simp only [Function.uncurry]
      split_ifs
      · exact le_rfl
      · simp
  have hswap := integral_integral_swap hint
  simp only [hinner] at hswap
  have hvG : Integrable (fun q => v q * G q) μ :=
    Densities.bounded_mul_int hvm (C := n) (fun q => abs_le.2 (hn q)) hG
  rw [integral_add hvG (hG.const_mul n), integral_const_mul, h0, mul_zero, add_zero] at hswap
  rw [hswap]
  exact integral_nonpos fun s => integral_upper_le hG h0 hpart hN hv s

/-- **The comparison behind (5.28).** Let `v` be integrable and nondecreasing outside a null set,
and let `G` be bounded with `∫ G = 0` and with nonnegative integrals over all initial segments.
Then `∫ v G ≤ 0`. No differentiability of `v` is needed. -/
theorem integral_mul_le_of_monotone {a b : ℝ} {G v : ℝ → ℝ} (hGm : Measurable G) {C : ℝ}
    (hC : ∀ q ∈ Set.Icc a b, |G q| ≤ C) (h0 : ∫ q in Set.Icc a b, G q = 0)
    (hpart : ∀ q ∈ Set.Icc a b, 0 ≤ ∫ x in Set.Icc a q, G x) (hvm : Measurable v)
    (hvi : IntegrableOn v (Set.Icc a b)) {N : Set ℝ} (hN : volume.restrict (Set.Icc a b) N = 0)
    (hv : ∀ q ∈ Set.Icc a b, q ∉ N → ∀ q' ∈ Set.Icc a b, q' ∉ N → q < q' → v q ≤ v q') :
    ∫ q in Set.Icc a b, v q * G q ≤ 0 := by
  have hae : ∀ᵐ q ∂volume.restrict (Set.Icc a b), |G q| ≤ C :=
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hC)
  have hG : IntegrableOn G (Set.Icc a b) := by
    have hCi : Integrable (fun _ : ℝ => C) (volume.restrict (Set.Icc a b)) := integrable_const C
    exact Integrable.mono' hCi hGm.aestronglyMeasurable hae
  set w : ℕ → ℝ → ℝ := fun n q => max (-(n : ℝ)) (min (v q) n) with hw
  have hwm : ∀ n, Measurable (w n) := fun n =>
    measurable_const.max (hvm.min measurable_const)
  have hle : ∀ n, ∫ q in Set.Icc a b, w n q * G q ≤ 0 := fun n => by
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    refine integral_mul_le_bounded hGm hG h0 hpart (hwm n) hN (fun q h1 h2 q' h3 h4 h5 => ?_)
      (n := n) fun q => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    exact max_le_max le_rfl (min_le_min (hv q h1 h2 q' h3 h4 h5) le_rfl)
  have hlim : Filter.Tendsto (fun n => ∫ q in Set.Icc a b, w n q * G q) Filter.atTop
      (nhds (∫ q in Set.Icc a b, v q * G q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => |v q| * C)
      (fun n => ((hwm n).mul hGm).aestronglyMeasurable) (hvi.abs.mul_const C) (fun n => ?_)
      (Filter.Eventually.of_forall fun q => ?_)
    · filter_upwards [hae] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ hq (abs_nonneg _) (abs_nonneg _)
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only [hw]
      rw [abs_le]
      constructor
      · exact (le_min (neg_abs_le _) (by linarith [abs_nonneg (v q)])).trans (le_max_right _ _)
      · exact max_le (by linarith [abs_nonneg (v q)]) ((min_le_left _ _).trans (le_abs_self _))
    · refine Filter.Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
      obtain ⟨n0, hn0⟩ := exists_nat_ge |v q|
      filter_upwards [Filter.eventually_ge_atTop n0] with n hn
      have h1 : |v q| ≤ n := hn0.trans (by exact_mod_cast hn)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      simp only [hw]
      rw [min_eq_left h3, max_eq_right h2]
  exact le_of_tendsto' hlim hle

namespace EffortModel

variable {M : EffortModel} {U : Utility} {U0 : ℝ}

/-- The distribution function `F(q|e)`. -/
noncomputable def cdf (M : EffortModel) (e q : ℝ) : ℝ := ∫ x in Set.Icc M.a q, M.f e x

/-- **CCDF** (p. 195): the distribution function is convex in effort at every output. As
`F(q̲|e) = 0` and `F(q̄|e) = 1` for all efforts, the strict inequality `F_ee > 0` of the text cannot
hold at the two end points. -/
def CCDF (M : EffortModel) : Prop :=
  ∀ q ∈ Set.Icc M.a M.b, ConvexOn ℝ (Set.Icc 0 M.top) fun e => M.cdf e q

theorem one_ind_int (q : ℝ) : Integrable ((Set.Icc M.a q).indicator fun _ => (1 : ℝ)) M.m :=
  (const_int 1).indicator measurableSet_Icc

theorem cdf_eq_ev {q : ℝ} (hq : q ∈ Set.Icc M.a M.b) (e : ℝ) :
    M.cdf e q = M.ev ((Set.Icc M.a q).indicator fun _ => 1) e := by
  unfold cdf ev m
  have e1 : (fun x => (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * M.f e x) =
      (Set.Icc M.a q).indicator (M.f e) := by
    funext x; by_cases h : x ∈ Set.Icc M.a q <;> simp [h]
  rw [e1, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hq.2)]

theorem cdf_ends {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : M.cdf e M.a = 0 ∧ M.cdf e M.b = 1 := by
  refine ⟨?_, M.f_mass e he⟩
  unfold cdf; simp

theorem slice_continuousOn {e : ℝ} (he : e ∈ Set.Icc 0 M.top) :
    ContinuousOn (M.f e) (Set.Icc M.a M.b) ∧ ContinuousOn (M.fe e) (Set.Icc M.a M.b) := by
  have h1 : ContinuousOn (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b) := by fun_prop
  have h2 : Set.MapsTo (fun q : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc M.a M.b)
      (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := fun q hq => ⟨he, hq⟩
  exact ⟨M.f_cont.comp h1 h2, M.fe_cont.comp h1 h2⟩

/-- **Equation (5.24)** (Laffont-Martimort, p. 193). The derivative in effort of the distribution
function is `F_e(q|e) = ∫ f_e`, and under MLRP it is negative at every output between the least and
the greatest. -/
theorem equation_5_24 {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) (hm : M.MLRP e) {q : ℝ}
    (hq : q ∈ Set.Ioo M.a M.b) :
    HasDerivAt (fun e => M.cdf e q) (∫ x in Set.Icc M.a q, M.fe e x) e ∧
      ∫ x in Set.Icc M.a q, M.fe e x < 0 := by
  have hqI := Set.Ioo_subset_Icc_self hq
  have heI := Set.Ioo_subset_Icc_self he
  have e1 : M.dev ((Set.Icc M.a q).indicator fun _ => 1) e = ∫ x in Set.Icc M.a q, M.fe e x := by
    unfold dev m
    have e1 : (fun x => (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * M.fe e x) =
        (Set.Icc M.a q).indicator (M.fe e) := by
      funext x; by_cases h : x ∈ Set.Icc M.a q <;> simp [h]
    rw [e1, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hq.2.le)]
  constructor
  · have := ev_hasDerivAt (one_ind_int (M := M) q) he
    rw [e1] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e' => cdf_eq_ev hqI e')
  · have hc := (slice_continuousOn heI).2
    have i1 : IntervalIntegrable (M.fe e) volume M.a q :=
      (hc.mono (Set.Icc_subset_Icc_right hq.2.le)).intervalIntegrable_of_Icc hq.1.le
    have i2 : IntervalIntegrable (M.fe e) volume q M.b :=
      (hc.mono (Set.Icc_subset_Icc_left hq.1.le)).intervalIntegrable_of_Icc hq.2.le
    have h0 : (∫ x in M.a..q, M.fe e x) + ∫ x in q..M.b, M.fe e x = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_of_le M.a_lt.le, ← integral_Icc_eq_integral_Ioc]
      exact fe_mass he
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq.1.le]
    rcases le_or_gt (M.fe e q / M.f e q) 0 with h | h
    · have := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun x => -M.fe e x) i1.neg
        (fun x hx => by
          have hxI : x ∈ Set.Icc M.a M.b := ⟨hx.1.le, (hx.2.trans hq.2).le⟩
          have h1 := (hm hxI hqI hx.2).trans_le h
          have h2 := M.f_pos e heI x hxI
          rw [div_lt_iff₀ h2, zero_mul] at h1
          linarith) hq.1
      rw [intervalIntegral.integral_neg] at this
      linarith
    · have := intervalIntegral.intervalIntegral_pos_of_pos_on i2
        (fun x hx => by
          have hxI : x ∈ Set.Icc M.a M.b := ⟨(hq.1.trans hx.1).le, hx.2.le⟩
          have h1 := h.trans (hm hqI hxI hx.1)
          have h2 := M.f_pos e heI x hxI
          rwa [lt_div_iff₀ h2, zero_mul] at h1) hq.2
      linarith

/-- **First-order stochastic dominance** (p. 193): under MLRP a greater effort makes every output
level between the extremes strictly more likely to be exceeded. -/
theorem claim_5_fosd (hm : ∀ e ∈ Set.Ioo 0 M.top, M.MLRP e) {e e' : ℝ}
    (he : e ∈ Set.Icc 0 M.top) (he' : e' ∈ Set.Icc 0 M.top) (hlt : e < e') {q : ℝ}
    (hq : q ∈ Set.Ioo M.a M.b) : 1 - M.cdf e q < 1 - M.cdf e' q := by
  have hqI := Set.Ioo_subset_Icc_self hq
  have h : StrictAntiOn (fun e => M.cdf e q) (Set.Icc 0 M.top) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun x hx => ?_
    · exact (ev_continuousOn (one_ind_int (M := M) q)).congr fun x _ => cdf_eq_ev hqI x
    · rw [interior_Icc] at hx
      obtain ⟨h1, h2⟩ := equation_5_24 hx (hm x hx) hq
      rw [h1.deriv]; exact h2
  linarith [h he he' hlt]

/-- **Equation (5.28)** (Laffont-Martimort, p. 194): integration by parts, for a continuous contract
that is differentiable between the extreme outputs, with an integrable derivative of `u(t(q))`. -/
theorem equation_5_28 {du t dt : ℝ → ℝ} (hdu : U.HasMarginal du) {e : ℝ}
    (he : e ∈ Set.Icc 0 M.top) (hc : ContinuousOn (fun q => U.u (t q)) (Set.Icc M.a M.b))
    (hint : ∀ q ∈ Set.Ioo M.a M.b, t q ∈ interior U.transfers)
    (hd : ∀ q ∈ Set.Ioo M.a M.b, HasDerivAt t (dt q) q)
    (hi : IntervalIntegrable (fun q => du (t q) * dt q) volume M.a M.b) :
    M.agent (fun q => U.u (t q)) e =
      U.u (t M.b) - (∫ q in M.a..M.b, du (t q) * dt q * M.cdf e q) - M.psi e := by
  have hf := (slice_continuousOn he).1
  have hfi : IntervalIntegrable (M.f e) volume M.a M.b := hf.intervalIntegrable_of_Icc M.a_lt.le
  have hF : ∀ q ∈ Set.Icc M.a M.b, M.cdf e q = ∫ x in M.a..q, M.f e x := fun q hq => by
    unfold cdf
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq.1]
  have huI : Set.uIcc M.a M.b = Set.Icc M.a M.b := Set.uIcc_of_le M.a_lt.le
  have hFc : ContinuousOn (fun q => ∫ x in M.a..q, M.f e x) (Set.uIcc M.a M.b) :=
    intervalIntegral.continuousOn_primitive_interval' hfi (by rw [huI]; exact ⟨le_rfl, M.a_lt.le⟩)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := M.a) (b := M.b)
    (u := fun q => U.u (t q)) (v := fun q => ∫ x in M.a..q, M.f e x)
    (u' := fun q => du (t q) * dt q) (v' := M.f e) (by rw [huI]; exact hc) hFc
    (fun q hq => by
      rw [min_eq_left M.a_lt.le, max_eq_right M.a_lt.le] at hq
      exact ((hdu _ (hint q hq)).1).comp q (hd q hq))
    (fun q hq => by
      rw [min_eq_left M.a_lt.le, max_eq_right M.a_lt.le] at hq
      refine intervalIntegral.integral_hasDerivAt_right
        (hfi.mono_set (by rw [huI, Set.uIcc_of_le hq.1.le]; exact Set.Icc_subset_Icc_right hq.2.le))
        ?_ (hf.continuousAt (Icc_mem_nhds hq.1 hq.2))
      exact (M.f_meas e).stronglyMeasurable.stronglyMeasurableAtFilter) hi hfi
  have h1 : M.ev (fun q => U.u (t q)) e = ∫ q in M.a..M.b, U.u (t q) * M.f e q := by
    unfold ev m
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le M.a_lt.le]
  have h2 : ∫ q in M.a..M.b, du (t q) * dt q * M.cdf e q =
      ∫ q in M.a..M.b, du (t q) * dt q * ∫ x in M.a..q, M.f e x :=
    intervalIntegral.integral_congr fun q hq => by
      rw [huI] at hq; simp only [hF q hq]
  have hb := (cdf_ends he).2
  rw [hF M.b ⟨M.a_lt.le, le_rfl⟩] at hb
  unfold agent
  rw [h1, h, h2, hb, intervalIntegral.integral_same, mul_zero, sub_zero, mul_one]

/-- **Concavity of the agent's problem** (p. 195): under CCDF, a profile that is nondecreasing in
output outside a null set gives an expected utility that is concave in effort. -/
theorem agent_concave (hF : M.CCDF) {v : ℝ → ℝ} (hv : M.Profile U v) {N : Set ℝ}
    (hN : M.m N = 0) (hmono : ∀ q ∉ N, ∀ q' ∉ N, q < q' → v q ≤ v q') :
    ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent v) := by
  obtain ⟨c, C, hc, hC, hb⟩ := M.density_bounds
  have key : ConcaveOn ℝ (Set.Icc 0 M.top) (M.ev v) := by
    refine ⟨convex_Icc _ _, fun x hx y hy s r hs hr hsr => ?_⟩
    simp only [smul_eq_mul]
    have hz : s * x + r * y ∈ Set.Icc 0 M.top := (convex_Icc 0 M.top) hx hy hs hr hsr
    set z := s * x + r * y with hzdef
    set G : ℝ → ℝ := fun q => s * M.f x q + r * M.f y q - M.f z q with hG
    have i1 : ∀ {w : ℝ → ℝ}, Integrable w M.m → ∀ e ∈ Set.Icc 0 M.top,
        Integrable (fun q => w q * M.f e q) M.m := fun hw e he => int_f hw he
    have hsplit : ∀ w : ℝ → ℝ, Integrable w M.m →
        ∫ q, w q * G q ∂M.m = s * M.ev w x + r * M.ev w y - M.ev w z := by
      intro w hw
      have e1 : (fun q => w q * G q) = fun q =>
          s * (w q * M.f x q) + r * (w q * M.f y q) - w q * M.f z q := by
        funext q; simp only [hG]; ring
      have i2 : Integrable (fun q => s * (w q * M.f x q) + r * (w q * M.f y q)) M.m :=
        ((i1 hw x hx).const_mul s).add ((i1 hw y hy).const_mul r)
      rw [e1, integral_sub i2 (i1 hw z hz), integral_add ((i1 hw x hx).const_mul s)
        ((i1 hw y hy).const_mul r), integral_const_mul, integral_const_mul]
      rfl
    have hle := integral_mul_le_of_monotone (a := M.a) (b := M.b) (G := G) (v := v)
      (((M.f_meas x).const_mul s).add ((M.f_meas y).const_mul r) |>.sub (M.f_meas z))
      (C := s * C + r * C + C)
      (fun q hq => by
        have h1 := (hb x hx q hq).2.1
        have h2 := (hb y hy q hq).2.1
        have h3 := (hb z hz q hq).2.1
        have p1 := (M.f_pos x hx q hq).le
        have p2 := (M.f_pos y hy q hq).le
        have p3 := (M.f_pos z hz q hq).le
        have m1 := mul_le_mul_of_nonneg_left h1 hs
        have m2 := mul_le_mul_of_nonneg_left h2 hr
        have n1 := mul_nonneg hs p1
        have n2 := mul_nonneg hr p2
        have n3 := mul_nonneg hs hC.le
        have n4 := mul_nonneg hr hC.le
        simp only [hG]
        rw [abs_le]; constructor <;> linarith)
      (by
        have h1 := hsplit (fun _ => 1) (const_int 1)
        simp only [one_mul] at h1
        change ∫ q, G q ∂M.m = 0
        rw [h1, ev_const 1 hx, ev_const 1 hy, ev_const 1 hz]; linarith)
      (fun q hq => by
        have h1 := hsplit _ (one_ind_int (M := M) q)
        rw [← cdf_eq_ev hq, ← cdf_eq_ev hq, ← cdf_eq_ev hq] at h1
        have h2 : ∫ x in Set.Icc M.a q, G x =
            ∫ x, (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * G x ∂M.m := by
          have e1 : (fun x => (Set.Icc M.a q).indicator (fun _ => (1 : ℝ)) x * G x) =
              (Set.Icc M.a q).indicator G := by
            funext x; by_cases h : x ∈ Set.Icc M.a q <;> simp [h]
          unfold m
          rw [e1, setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hq.2)]
        rw [h2, h1]
        have h3 := (hF q hq).2 hx hy hs hr hsr
        simp only [smul_eq_mul] at h3
        linarith)
      hv.1 hv.2.2.1 (N := N) hN (fun q _ h1 q' _ h2 h3 => hmono q h1 q' h2 h3)
    have h1 := hsplit v hv.2.2.1
    change ∫ q, v q * G q ∂M.m ≤ 0 at hle
    linarith
  exact key.sub M.psi_convex

/-- For a concave agent problem the local constraint (5.20) implies the global ones (5.18). -/
theorem global_of_local {v : ℝ → ℝ} (hv : M.Profile U v)
    (hc : ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent v)) {e : ℝ} (hloc : M.Local U0 e v)
    (he0 : 0 < e) : M.Global U0 e v := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hloc.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  refine ⟨heI, fun e' he' => ?_, hloc.2.2⟩
  have hd := agent_hasDerivAt hv.2.2.1 hI
  rw [hloc.2.1, sub_self] at hd
  have hd' := hd.neg
  have hc' := hc.neg
  rcases lt_trichotomy e e' with h | h | h
  · have h1 := hc'.le_slope_of_hasDerivAt heI he' h hd'
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    simp only [Pi.neg_apply] at h1; linarith
  · rw [h]
  · have h1 := hc'.slope_le_of_hasDerivAt he' heI h hd'
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    simp only [Pi.neg_apply] at h1; linarith

/-- The agent never chooses the greatest effort, as `ψ'(ē) = +∞`; and a positive chosen effort
satisfies (5.20). -/
theorem local_of_global {v : ℝ → ℝ} (hv : Integrable v M.m) {e : ℝ} (hg : M.Global U0 e v) :
    e < M.top ∧ (0 < e → M.Local U0 e v) := by
  have hlt : e < M.top := by
    refine lt_of_le_of_ne hg.1.2 ?_
    rintro rfl
    obtain ⟨C, hC, hb⟩ := ev_lipschitz hv
    have h1 := M.dpsi_top.eventually (Filter.eventually_gt_atTop C)
    have h2 : ∀ᶠ x in nhdsWithin M.top (Set.Iio M.top), x ∈ Set.Ioo 0 M.top :=
      Ioo_mem_nhdsLT M.top_pos
    obtain ⟨x, h3, h4⟩ := (h2.and h1).exists
    have hxI := Set.Ioo_subset_Icc_self h3
    have h5 := hg.2.1 x hxI
    have h6 := hb x hxI M.top hg.1
    have h7 := M.psi_convex.le_slope_of_hasDerivAt hxI hg.1 h3.2 (M.psi_deriv x h3)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h3.2)] at h7
    rw [abs_of_pos (sub_pos.2 h3.2)] at h6
    have h8 := mul_lt_mul_of_pos_right h4 (sub_pos.2 h3.2)
    unfold agent at h5
    linarith [(abs_le.1 h6).2]
  refine ⟨hlt, fun he0 => ⟨⟨he0.le, hlt⟩, ?_, hg.2.2⟩⟩
  have hloc : IsLocalMax (M.agent v) e := by
    filter_upwards [Icc_mem_nhds he0 hlt] with x hx using hg.2.1 x hx
  have := hloc.hasDerivAt_eq_zero (agent_hasDerivAt hv ⟨he0, hlt⟩)
  linarith

theorem psi_nonneg {e : ℝ} (he : e ∈ Set.Icc 0 M.top) : 0 ≤ M.psi e := by
  have hmono : MonotoneOn M.psi (Set.Icc 0 M.top) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) M.psi_cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (M.psi_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => by rw [(M.psi_deriv x hx).deriv]; exact (M.dpsi_pos x hx).le
  have := hmono ⟨le_rfl, M.top_pos.le⟩ he he.1
  rwa [M.psi_zero] at this

/-- At zero effort too the derivative of the density integrates to zero. -/
theorem dev_const_zero (x : ℝ) : M.dev (fun _ => x) 0 = 0 := by
  obtain ⟨c, C, -, -, hb⟩ := M.density_bounds
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M.top := ⟨le_rfl, M.top_pos.le⟩
  have hmem : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), e ∈ Set.Ioo 0 M.top :=
    Ioo_mem_nhdsGT M.top_pos
  have hlim : Filter.Tendsto (fun e => M.dev (fun _ => x) e) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.dev (fun _ => x) 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |x| * C)
      (Filter.Eventually.of_forall fun e =>
        ((M.fe_meas e).const_mul x).aestronglyMeasurable) ?_ (const_int _) ?_
    · filter_upwards [hmem] with e he
      refine ae_of fun q hq => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb e (Set.Ioo_subset_Icc_self he) q hq).2.2 (abs_nonneg _)
    · refine ae_of fun q hq => Filter.Tendsto.const_mul x ?_
      have h1 : ContinuousOn (fun e : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc 0 M.top) := by fun_prop
      have h2 : Set.MapsTo (fun e : ℝ => ((e, q) : ℝ × ℝ)) (Set.Icc 0 M.top)
          (Set.Icc 0 M.top ×ˢ Set.Icc M.a M.b) := fun e he => ⟨he, hq⟩
      have h3 := (M.fe_cont.comp h1 h2) 0 h0
      exact h3.tendsto.mono_left (nhdsWithin_le_iff.2
        (Filter.mem_of_superset hmem fun e he => Set.Ioo_subset_Icc_self he))
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hmem] with e he using (dev_const x he).symm

/-- A sure utility level: it satisfies both the local and the global constraints at zero effort. -/
theorem const_feasible {y : ℝ} (hy : y ∈ U.levels) (hU0 : U0 ≤ y) :
    M.Profile U (fun _ => y) ∧ M.Global U0 0 (fun _ => y) ∧ M.Local U0 0 fun _ => y := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M.top := ⟨le_rfl, M.top_pos.le⟩
  have ha : M.agent (fun _ => y) 0 = y := by
    unfold agent; rw [ev_const y h0, M.psi_zero, sub_zero]
  refine ⟨⟨measurable_const, Filter.Eventually.of_forall fun _ => hy, const_int y,
    const_int (U.h y)⟩, ⟨h0, fun e he => ?_, by rw [ha]; exact hU0⟩,
    ⟨le_rfl, M.top_pos⟩, by rw [dev_const_zero, M.dpsi_zero], by rw [ha]; exact hU0⟩
  rw [ha]; unfold agent; rw [ev_const y he]
  linarith [psi_nonneg he]

/-- The relaxed program is a relaxation: whatever satisfies the constraints of `(P)` is matched by
something at least as profitable that satisfies those of `(P^R)`. -/
theorem relaxation {S w : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (hw : M.Profile U w)
    (hg : M.Global U0 e w) : ∃ x, M.Profile U x ∧ M.Local U0 e x ∧ M.Global U0 e x ∧
      M.profit S (fun q => U.h (w q)) e ≤ M.profit S (fun q => U.h (x q)) e ∧
      (U.RiskAverse → M.profit S (fun q => U.h (x q)) e ≤ M.profit S (fun q => U.h (w q)) e →
        ∀ᵐ q ∂M.m, w q = x q) := by
  rcases hg.1.1.eq_or_lt with h | h
  · subst h
    obtain ⟨j1, j2, j3⟩ := jensen hw hg.1
    have hU0 : U0 ≤ M.ev w 0 := by
      have := hg.2.2; unfold agent at this; rwa [M.psi_zero, sub_zero] at this
    obtain ⟨k1, k2, k3⟩ := const_feasible (M := M) (U := U) j1 hU0
    refine ⟨_, k1, k3, k2, ?_, fun hU hle => ?_⟩
    · rw [profit_eq hS hw.2.2.2 hg.1, profit_eq hS k1.2.2.2 hg.1, ev_const _ hg.1]; linarith
    · rw [profit_eq hS hw.2.2.2 hg.1, profit_eq hS k1.2.2.2 hg.1, ev_const _ hg.1] at hle
      exact j3 hU (by linarith)
  · exact ⟨w, hw, (local_of_global hw.2.2.1 hg).2 h, hg, le_rfl,
      fun _ _ => Filter.Eventually.of_forall fun _ => rfl⟩

/-- **Proposition 5.3** (Laffont-Martimort, p. 195): the first-order approach. Let the agent be
strictly risk averse, let the distribution function be convex in effort (CCDF), and let `(t, e)`
solve the relaxed problem `(P^R)`, with a positive effort at which MLRP holds and with interior
payments. Then (i) the agent's expected utility under `t` is concave in effort, and `(t, e)` solves
the original problem `(P)`: it satisfies all constraints (5.18), and no contract that induces any
effort is more profitable; (ii) every solution of `(P)` solves `(P^R)`; (iii) every solution of
`(P)` with the same effort is the contract `t`, up to a null set. -/
theorem proposition_5_3 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hF : M.CCDF)
    {S t : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (ht : M.IsRelaxedBest U U0 S t e) (he0 : 0 < e)
    (hm : M.MLRP e) (hint : ∀ᵐ q ∂M.m, U.u (t q) ∈ interior U.levels) :
    (ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent fun q => U.u (t q)) ∧ M.IsSecondBest U U0 S t e) ∧
      (∀ t' e', M.IsSecondBest U U0 S t' e' → M.IsRelaxedBest U U0 S t' e') ∧
      ∀ t', M.IsSecondBest U U0 S t' e → ∀ᵐ q ∂M.m, t' q = t q := by
  obtain ⟨v, hv, s1, s2⟩ := ht.1.1.profile
  have hmin := (levels_iff (S := S) (e := e) (U0 := U0) ht.1.1 hv s1).2.1 ht
  obtain ⟨N, hN, -, hmono⟩ := proposition_5_2 hU hdu hS ht he0 hint hm
  have hN' : M.m (N ∪ {q | ¬ v q = U.u (t q)}) = 0 := measure_union_null hN s1
  have hconc : ConcaveOn ℝ (Set.Icc 0 M.top) (M.agent v) :=
    agent_concave hF hv hN' fun q hq q' hq' hlt => by
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hq hq'
      rw [hq.2, hq'.2]; exact (hmono q hq.1 q' hq'.1 hlt).le
  have hglob := global_of_local hv hconc hmin.1.2 he0
  have hbest : M.IsLevelSecondBest U U0 S v e := by
    refine ⟨⟨hv, hglob⟩, fun w e' hw hg => ?_⟩
    obtain ⟨x, x1, x2, -, x3, -⟩ := relaxation hS hw hg
    exact x3.trans (hmin.2 x e' x1 x2)
  have hii : ∀ t' e', M.IsSecondBest U U0 S t' e' → M.IsRelaxedBest U U0 S t' e' := by
    intro t' e' h'
    obtain ⟨w, hw, w1, w2⟩ := h'.1.1.profile
    have hw2 := (levels_iff (S := S) (e := e') (U0 := U0) h'.1.1 hw w1).1.1 h'
    refine (levels_iff h'.1.1 hw w1).2.2 ⟨⟨hw, ?_⟩, fun y e'' hy hl => ?_⟩
    · obtain ⟨x, x1, x2, x3, -, x4⟩ := relaxation hS hw hw2.1.2
      exact (local_congr (x4 hU (hw2.2 x e' x1 x3))).2 x2
    · exact (hmin.2 y e'' hy hl).trans (hw2.2 v e hv hglob)
  refine ⟨⟨?_, (levels_iff ht.1.1 hv s1).1.2 hbest⟩, hii, fun t' h' => ?_⟩
  · exact hconc.congr fun x _ => agent_congr s1 x
  · obtain ⟨w, hw, w1, w2⟩ := h'.1.1.profile
    have h2 := (levels_iff (S := S) (e := e) (U0 := U0) h'.1.1 hw w1).2.1 (hii t' e h')
    filter_upwards [relaxed_unique hU hS he0 h2 hmin, w2, s2] with q j1 j2 j3
    rw [← j2, ← j3, j1]

end EffortModel

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The principal's first-order condition for effort

Laffont and Martimort, p. 195, equation (5.29). At a solution of the relaxed problem with a
positive effort, the derivative of the principal's expected profit in effort and the derivative of
the incentive constraint (5.20) satisfy

`∫ (S - t) f_e + λ (∫ u(t) f_ee - ψ'') = 0`,

where `λ` is the multiplier of the incentive constraint (5.20). The text prints the multiplier `μ`
of the participation constraint in its place. `EffortModel.equation_5_29` derives the condition by
varying effort and the contract together, and `EffortModel.equation_5_29_printed_iff` shows when the
printed equation holds.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- Two linear functionals with no nontrivial relation take all pairs of values. -/
theorem exists_dual_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V →ₗ[ℝ] ℝ)
    (h : ∀ a b : ℝ, (∀ z, a * A z + b * B z = 0) → a = 0 ∧ b = 0) (x y : ℝ) :
    ∃ z, A z = x ∧ B z = y := by
  have hr : LinearMap.range (A.prod B) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hfe : ∀ p : ℝ × ℝ, f p = f (1, 0) * p.1 + f (0, 1) * p.2 := fun p => by
      have e : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    obtain ⟨h1, h2⟩ := h (f (1, 0)) (f (0, 1)) fun z => by
      have h3 : f ((A.prod B) z) = 0 := hle ⟨z, rfl⟩
      rw [hfe] at h3; exact h3
    exact hf (LinearMap.ext fun p => by rw [hfe, h1, h2]; simp)
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 hr (x, y)
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

/-- Differentiation under the integral at one point, from a Lipschitz bound at that point. -/
theorem hasDerivAt_integral_of_lip_at {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {F : ℝ → Ω → ℝ} {F' : Ω → ℝ} {x0 : ℝ} {bound : Ω → ℝ} {s : Set ℝ} (hs : s ∈ nhds x0)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (F x) m) (hi : Integrable (F x0) m)
    (hm' : AEStronglyMeasurable F' m)
    (hl : ∀ᵐ q ∂m, ∀ x ∈ s, ‖F x q - F x0 q‖ ≤ bound q * ‖x - x0‖) (hb : Integrable bound m)
    (hd : ∀ᵐ q ∂m, HasDerivAt (fun x => F x q) (F' q) x0) :
    HasDerivAt (fun x => ∫ q, F x q ∂m) (∫ q, F' q ∂m) x0 := by
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hd' : ∀ᵐ q ∂m, HasFDerivAt (fun x => F x q) (L (F' q)) x0 :=
    hd.mono fun x hx => hx.hasFDerivAt
  have hm2 : AEStronglyMeasurable (L ∘ F') m := L.continuous.comp_aestronglyMeasurable hm'
  obtain ⟨h1, key⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hs hm hi hm2 hl hb hd'
  have h2 : Integrable F' m := by
    rw [← integrable_norm_iff hm2] at h1
    refine (integrable_norm_iff hm').1 ?_
    simpa [L, (· ∘ ·)] using! h1
  simp only [Function.comp] at key
  rw [L.integral_comp_comm h2] at key
  exact key.hasDerivAt.congr_deriv (by simp [L])

namespace EffortModel

variable {M : EffortModel} {U : Utility} {U0 : ℝ}

/-- The second derivative in effort of an expectation, for densities that are twice differentiable
in effort with bounded second derivative. -/
theorem dev_hasDerivAt {fee : ℝ → ℝ → ℝ} {C2 : ℝ}
    (hd : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, HasDerivAt (fun x => M.fe x q) (fee x q) x)
    (hb : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, |fee x q| ≤ C2) {e : ℝ}
    (he : e ∈ Set.Ioo 0 M.top) (hm : Measurable (fee e)) {w : ℝ → ℝ} (hw : Integrable w M.m) :
    HasDerivAt (M.dev w) (∫ q, w q * fee e q ∂M.m) e := by
  have hs : Set.Ioo 0 M.top ∈ nhds e := Ioo_mem_nhds he.1 he.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M.m) (x₀ := e)
    (F := fun e q => w q * M.fe e q) (F' := fun e q => w q * fee e q)
    (bound := fun q => |w q| * C2) hs
    (by filter_upwards [hs] with y hy using (int_fe hw (Set.Ioo_subset_Icc_self hy)).1)
    (int_fe hw (Set.Ioo_subset_Icc_self he)) (int_mul hw hm (hb e he)).1
    (ae_of fun q hq y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb y hy q hq) (abs_nonneg _))
    (hw.abs.mul_const C2)
    (ae_of fun q hq y hy => (hd y hy q hq).const_mul (w q))).2

/-- Two variations of the profile that move the participation and the incentive constraint
separately. -/
theorem exists_two_variations {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ}
    (hv : M.IsLevelRelaxedBest U U0 S v e) (he0 : 0 < e)
    (hint : ∀ᵐ q ∂M.m, v q ∈ interior U.levels) :
    ∃ z1 ∈ Densities.variations U v, ∃ z2 ∈ Densities.variations U v,
      M.ev z1 e = 1 ∧ M.dev z1 e = 0 ∧ M.ev z2 e = 0 ∧ M.dev z2 e = 1 := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hv.1.2.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨c, D, -, em, -, -, -, -⟩ := relaxed_two_effort hS hv he0
  have hf1 : Integrable (M.f e) M.m := by simpa using int_f (const_int (M := M) 1) heI
  have hf2 : Integrable (M.fe e) M.m := by simpa using int_fe (const_int (M := M) 1) heI
  have bz : ∀ {f : ℝ → ℝ}, Integrable f D.m → ∀ z ∈ Densities.variations U v,
      Integrable (fun q => z q * f q) D.m := by
    rintro f hf z ⟨hz, n, C, hC, -⟩; exact Densities.bounded_mul_int hz hC hf
  rw [← em] at hf1 hf2
  obtain ⟨A, hA⟩ := Densities.variations_linear (D := D) (U := U) (v := v) (bz hf1)
  obtain ⟨B, hB⟩ := Densities.variations_linear (D := D) (U := U) (v := v) (bz hf2)
  have hrel : ∀ a b : ℝ, (∀ z, a * A z + b * B z = 0) → a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 := Densities.ae_of_variations (D := D) (U := U) (v := v) hv.1.1.1
      (by rw [em]; exact hint) (G := fun q => a * M.f e q + b * M.fe e q)
      (((M.f_meas e).const_mul a).add ((M.fe_meas e).const_mul b))
      (fun z hz => bz ((hf1.const_mul a).add (hf2.const_mul b)) z hz)
      (fun z hz => by
        have h2 := hab ⟨z, hz⟩
        rw [hA, hB, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((bz hf1 z hz).const_mul a) ((bz hf2 z hz).const_mul b)] at h2
        rw [← h2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring))
    rw [em] at h1 hf1 hf2
    have h3 : a * 1 + b * 0 = 0 := by
      have h4 := integral_congr_ae h1
      rw [integral_add (hf1.const_mul a) (hf2.const_mul b), integral_const_mul,
        integral_const_mul, fe_mass hI, integral_zero] at h4
      have h5 : ∫ q, M.f e q ∂M.m = 1 := M.f_mass e heI
      rwa [h5] at h4
    have ha : a = 0 := by linarith
    refine ⟨ha, ?_⟩
    have h6 : b * M.dev v e = 0 := by
      unfold dev
      rw [← integral_const_mul, ← integral_zero ℝ ℝ (μ := M.m)]
      refine integral_congr_ae ?_
      filter_upwards [h1] with q hq
      rw [ha, zero_mul, zero_add] at hq
      calc b * (v q * M.fe e q) = v q * (b * M.fe e q) := by ring
        _ = 0 := by rw [hq, mul_zero]
    rw [hv.1.2.2.1] at h6
    exact (mul_eq_zero.1 h6).resolve_right (M.dpsi_pos e hI).ne'
  obtain ⟨z1, a1, a2⟩ := exists_dual_pair A B hrel 1 0
  obtain ⟨z2, b1, b2⟩ := exists_dual_pair A B hrel 0 1
  rw [hA, em] at a1 b1
  rw [hB, em] at a2 b2
  exact ⟨z1, z1.2, z2, z2.2, a1, a2, b1, b2⟩

/-- A small bounded variation of a profile is a profile, and its cost is differentiable along a
differentiable path of variations and efforts. -/
theorem cost_path {du : ℝ → ℝ} (hdu : U.HasMarginal du) {v : ℝ → ℝ} (hv : M.Profile U v)
    {z1 z2 : ℝ → ℝ} (h1 : z1 ∈ Densities.variations U v) (h2 : z2 ∈ Densities.variations U v)
    {e : ℝ} (he : e ∈ Set.Ioo 0 M.top) {X Y : ℝ → ℝ} {X' Y' : ℝ} (hX : HasDerivAt X X' e)
    (hY : HasDerivAt Y Y' e) (hX0 : X e = 0) (hY0 : Y e = 0) :
    (∀ᶠ x in nhds e, M.Profile U fun q => v q + (X x * z1 q + Y x * z2 q)) ∧
      HasDerivAt (fun x => ∫ q, (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q ∂M.m)
        (∫ q, deriv U.h (v q) * (X' * z1 q + Y' * z2 q) * M.f e q ∂M.m) e := by
  obtain ⟨hh, hhm, hhe⟩ := exists_measurable_extension U.levels_convex U.h_continuousOn
  obtain ⟨m1, n1, C1, b1, s1⟩ := h1
  obtain ⟨m2, n2, C2, b2, s2⟩ := h2
  obtain ⟨cf, Cf, -, hCf, hbf⟩ := M.density_bounds
  set n := max n1 n2
  set C := |C1| + |C2| + 1 with hC
  have hC0 : 0 < C := by positivity
  have c1 : ∀ q, |z1 q| ≤ C := fun q => by
    have := le_abs_self C1; have := abs_nonneg C2; linarith [b1 q]
  have c2 : ∀ q, |z2 q| ≤ C := fun q => by
    have := le_abs_self C2; have := abs_nonneg C1; linarith [b2 q]
  have t1 : ∀ q ∉ Densities.core U v n, z1 q = 0 := fun q hq =>
    s1 q fun h => hq (Densities.core_mono v (le_max_left _ _) h)
  have t2 : ∀ q ∉ Densities.core U v n, z2 q = 0 := fun q hq =>
    s2 q fun h => hq (Densities.core_mono v (le_max_right _ _) h)
  -- the path is Lipschitz at `e`
  have lX := hX.isBigO_sub.bound
  have lY := hY.isBigO_sub.bound
  obtain ⟨KX, lX⟩ := hX.isBigO_sub.isBigOWith
  obtain ⟨KY, lY⟩ := hY.isBigO_sub.isBigOWith
  have lX := lX.bound
  have lY := lY.bound
  set K := |KX| + |KY| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hmove : ∀ᶠ x in nhds e, ∀ q, |X x * z1 q + Y x * z2 q| ≤ 2 * K * C * |x - e| := by
    filter_upwards [lX, lY] with x hx hy q
    rw [hX0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    rw [hY0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hy
    have p0 := abs_nonneg (x - e)
    have hx' : |X x| ≤ K * |x - e| := hx.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self KX, abs_nonneg KY]) p0)
    have hy' : |Y x| ≤ K * |x - e| := hy.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self KY, abs_nonneg KX]) p0)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have q1 := mul_le_mul hx' (c1 q) (abs_nonneg _) (by positivity)
    have q2 := mul_le_mul hy' (c2 q) (abs_nonneg _) (by positivity)
    linarith
  have hδ : 0 < 1 / (n + 1 : ℝ) / 2 := by positivity
  have hsmall : ∀ᶠ x in nhds e, ∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2 := by
    have hc : Filter.Tendsto (fun x => 2 * K * C * |x - e|) (nhds e)
        (nhds (2 * K * C * |e - e|)) := Continuous.tendsto (by fun_prop) _
    rw [sub_self, abs_zero, mul_zero] at hc
    filter_upwards [hmove, hc.eventually (gt_mem_nhds hδ)] with x h3 h4 q
    exact (h3 q).trans h4.le
  -- bounds on the utility levels and their costs
  have hlev : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) → ∀ q, v q ∈ U.levels →
      v q + (X x * z1 q + Y x * z2 q) ∈ U.levels := by
    intro x hx q hq
    by_cases hc : q ∈ Densities.core U v n
    · exact interior_subset (Densities.core_bounds hdu hc
        (by rw [add_sub_cancel_left]; exact hx q)).1
    · rw [t1 q hc, t2 q hc]; simpa using hq
  set L := 4 * (n : ℝ) * (n + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  have hlip : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) → ∀ q,
      |U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)| ≤ L * |X x * z1 q + Y x * z2 q| := by
    intro x hx q
    by_cases hc : q ∈ Densities.core U v n
    · have hball : ∀ y ∈ Metric.closedBall (v q) (1 / (n + 1 : ℝ) / 2),
          HasDerivWithinAt U.h (deriv U.h y) (Metric.closedBall (v q) (1 / (n + 1 : ℝ) / 2)) y ∧
            ‖deriv U.h y‖ ≤ L := fun y hy => by
        rw [Metric.mem_closedBall, Real.dist_eq] at hy
        have := Densities.core_bounds hdu hc hy
        exact ⟨this.2.2.1.hasDerivWithinAt, this.2.2.2⟩
      have h3 := (convex_closedBall (v q) _).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => (hball y hy).1) (fun y hy => (hball y hy).2)
        (Metric.mem_closedBall_self hδ.le)
        (show v q + (X x * z1 q + Y x * z2 q) ∈ Metric.closedBall (v q) _ by
          rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left]; exact hx q)
      rwa [add_sub_cancel_left] at h3
    · rw [t1 q hc, t2 q hc]; simp
  have hwm : ∀ x, Measurable fun q => v q + (X x * z1 q + Y x * z2 q) := fun x =>
    hv.1.add ((m1.const_mul _).add (m2.const_mul _))
  have hsm : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) →
      AEStronglyMeasurable (fun q => U.h (v q + (X x * z1 q + Y x * z2 q))) M.m := by
    intro x hx
    refine (hhm.comp (hwm x)).aestronglyMeasurable.congr ?_
    filter_upwards [hv.2.1] with q hq using hhe _ (hlev x hx q hq)
  have hdiffint : ∀ x, (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) →
      Integrable (fun q => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) M.m := by
    intro x hx
    refine Integrable.mono' (const_int (L * (1 / (n + 1 : ℝ) / 2))) ((hsm x hx).sub hv.2.2.2.1)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    exact (hlip x hx q).trans (mul_le_mul_of_nonneg_left (hx q) hL0)
  constructor
  · filter_upwards [hsmall] with x hx
    refine ⟨hwm x, ?_, ?_, ?_⟩
    · filter_upwards [hv.2.1] with q hq using hlev x hx q hq
    · refine hv.2.2.1.add (Integrable.mono' (const_int (1 / (n + 1 : ℝ) / 2))
        ((m1.const_mul _).add (m2.const_mul _)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => ?_))
      rw [Real.norm_eq_abs]; exact hx q
    · refine ((hdiffint x hx).add hv.2.2.2).congr (Filter.Eventually.of_forall fun q => ?_)
      simp only [Pi.add_apply]; ring
  · have hs : {x | (∀ q, |X x * z1 q + Y x * z2 q| ≤ 1 / (n + 1 : ℝ) / 2) ∧
        (∀ q, |X x * z1 q + Y x * z2 q| ≤ 2 * K * C * |x - e|) ∧ x ∈ Set.Ioo 0 M.top} ∈ nhds e := by
      filter_upwards [hsmall, hmove, Ioo_mem_nhds he.1 he.2] with x h3 h4 h5 using ⟨h3, h4, h5⟩
    have h0 : ∀ q, X e * z1 q + Y e * z2 q = 0 := fun q => by rw [hX0, hY0]; ring
    have hmeas : Measurable fun q => deriv U.h (v q) * (X' * z1 q + Y' * z2 q) * M.f e q :=
      (((measurable_deriv U.h).comp hv.1).mul ((m1.const_mul _).add (m2.const_mul _))).mul
        (M.f_meas e)
    refine hasDerivAt_integral_of_lip_at (m := M.m) (x0 := e)
      (F := fun x q => (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q)
      (F' := fun q => deriv U.h (v q) * (X' * z1 q + Y' * z2 q) * M.f e q)
      (bound := fun _ => L * (2 * K * C) * Cf) hs ?_ ?_ hmeas.aestronglyMeasurable ?_
      (const_int _) ?_
    · intro x hx
      exact (int_f (hdiffint x hx.1) (Set.Ioo_subset_Icc_self hx.2.2)).1
    · exact int_f (hdiffint e fun q => by rw [h0, abs_zero]; exact hδ.le)
        (Set.Ioo_subset_Icc_self he)
    · refine ae_of fun q hq x hx => ?_
      rw [h0 q, add_zero, sub_self, zero_mul, sub_zero, Real.norm_eq_abs, abs_mul,
        abs_of_pos (M.f_pos x (Set.Ioo_subset_Icc_self hx.2.2) q hq), Real.norm_eq_abs]
      have r1 := (hlip x hx.1 q).trans (mul_le_mul_of_nonneg_left (hx.2.1 q) hL0)
      have r2 := (hbf x (Set.Ioo_subset_Icc_self hx.2.2) q hq).2.1
      calc _ ≤ L * (2 * K * C * |x - e|) * Cf :=
            mul_le_mul r1 r2 (M.f_pos x (Set.Ioo_subset_Icc_self hx.2.2) q hq).le (by positivity)
        _ = _ := by ring
    · refine ae_of fun q hq => ?_
      have d1 : HasDerivAt (fun x => X x * z1 q + Y x * z2 q) (X' * z1 q + Y' * z2 q) e :=
        (hX.mul_const _).add (hY.mul_const _)
      have d2 : HasDerivAt (fun x => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q))
          (deriv U.h (v q) * (X' * z1 q + Y' * z2 q)) e := by
        by_cases hc : q ∈ Densities.core U v n
        · have h3 := (Densities.core_bounds hdu hc (y := v q)
            (by rw [sub_self, abs_zero]; exact hδ.le)).2.2.1
          have h4 : HasDerivAt U.h (deriv U.h (v q)) (v q + (X e * z1 q + Y e * z2 q)) := by
            rw [h0, add_zero]; exact h3
          exact (h4.comp e (d1.const_add (v q))).sub_const _
        · simp only [t1 q hc, t2 q hc, mul_zero, add_zero]
          exact hasDerivAt_const _ _
      have d3 := d2.mul ((M.f_deriv e (Set.Ioo_subset_Icc_self he) q hq).hasDerivAt
        (Icc_mem_nhds he.1 he.2))
      refine d3.congr_deriv ?_
      rw [h0 q, add_zero, sub_self, zero_mul, add_zero]

/-- **Equation (5.29), corrected** (Laffont-Martimort, p. 195). Let `(v, e)` solve the relaxed
problem, in utility levels, with a positive effort and interior payments, and let the densities and
the disutility be twice differentiable in effort. Then there are `λ > 0` and `μ > 0` for which
(5.22) holds almost everywhere and the principal's first-order condition for effort is
`∫ (S - t) f_e + λ (∫ u(t) f_ee - ψ'') = 0`, with the multiplier `λ` of the incentive constraint. -/
theorem equation_5_29 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    {S v : ℝ → ℝ} (hS : Integrable S M.m) {e : ℝ} (hv : M.IsLevelRelaxedBest U U0 S v e)
    (he0 : 0 < e) (hint : ∀ᵐ q ∂M.m, v q ∈ interior U.levels) {fee : ℝ → ℝ → ℝ} {C2 d2 : ℝ}
    (hd : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, HasDerivAt (fun x => M.fe x q) (fee x q) x)
    (hb : ∀ x ∈ Set.Ioo 0 M.top, ∀ q ∈ Set.Icc M.a M.b, |fee x q| ≤ C2) (hm : Measurable (fee e))
    (hpsi : HasDerivAt M.dpsi d2 e) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ᵐ q ∂M.m, 1 / du (U.h (v q)) = mu + lam * (M.fe e q / M.f e q)) ∧
      M.dev (fun q => S q - U.h (v q)) e + lam * (∫ q, v q * fee e q ∂M.m - d2) = 0 := by
  have hI : e ∈ Set.Ioo 0 M.top := ⟨he0, hv.1.2.1.2⟩
  have heI := Set.Ioo_subset_Icc_self hI
  obtain ⟨hpc, lam, mu, l1, l2, l3, -, -⟩ := equation_5_22_levels hU hdu hS hv he0 hint
  refine ⟨lam, mu, l1, l2, l3, ?_⟩
  obtain ⟨z1, hz1, z2, hz2, a1, a2, b1, b2⟩ := exists_two_variations hS hv he0 hint
  have iz : ∀ z ∈ Densities.variations U v, Integrable z M.m := by
    rintro z ⟨hz, n, C, hC, -⟩
    simpa using Densities.bounded_mul_int hz hC (const_int (M := M) 1)
  have i1 := iz z1 hz1
  have i2 := iz z2 hz2
  have iv := hv.1.1.2.2.1
  set B := ∫ q, v q * fee e q ∂M.m - d2 with hB
  have hds : ∀ {w : ℝ → ℝ}, Integrable w M.m →
      HasDerivAt (M.dev w) (∫ q, w q * fee e q ∂M.m) e := fun hw => dev_hasDerivAt hd hb hI hm hw
  -- the corrections that keep both constraints binding
  set p : ℝ → ℝ := fun x => U0 + M.psi x - M.ev v x with hp
  set r : ℝ → ℝ := fun x => M.dpsi x - M.dev v x with hr
  have hp0 : p e = 0 := by simp only [hp]; unfold agent at hpc; linarith
  have hr0 : r e = 0 := by simp only [hr]; rw [hv.1.2.2.1, sub_self]
  have hpd : HasDerivAt p 0 e := by
    have := ((M.psi_deriv e hI).const_add U0).sub (ev_hasDerivAt iv hI)
    rwa [hv.1.2.2.1, sub_self] at this
  have hrd : HasDerivAt r (-B) e := (hpsi.sub (hds iv)).congr_deriv (by rw [hB]; ring)
  set Δ : ℝ → ℝ := fun x => M.ev z1 x * M.dev z2 x - M.ev z2 x * M.dev z1 x with hΔ
  have hΔ1 : Δ e = 1 := by simp only [hΔ, a1, a2, b1, b2]; ring
  have hΔd : DifferentiableAt ℝ Δ e :=
    ((ev_hasDerivAt i1 hI).differentiableAt.mul (hds i2).differentiableAt).sub
      ((ev_hasDerivAt i2 hI).differentiableAt.mul (hds i1).differentiableAt)
  set X : ℝ → ℝ := fun x => (p x * M.dev z2 x - r x * M.ev z2 x) / Δ x with hX
  set Y : ℝ → ℝ := fun x => (r x * M.ev z1 x - p x * M.dev z1 x) / Δ x with hY
  have hXd : HasDerivAt X 0 e := by
    have := ((hpd.mul (hds i2)).sub (hrd.mul (ev_hasDerivAt i2 hI))).div hΔd.hasDerivAt
      (by rw [hΔ1]; exact one_ne_zero)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, hp0, hr0, b1, hΔ1]; ring
  have hYd : HasDerivAt Y (-B) e := by
    have := ((hrd.mul (ev_hasDerivAt i1 hI)).sub (hpd.mul (hds i1))).div hΔd.hasDerivAt
      (by rw [hΔ1]; exact one_ne_zero)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, hp0, hr0, a1, hΔ1]; ring
  have hX0 : X e = 0 := by simp only [hX, hp0, hr0]; ring
  have hY0 : Y e = 0 := by simp only [hY, hp0, hr0]; ring
  obtain ⟨hprof, hcost⟩ := cost_path hdu hv.1.1 hz1 hz2 hI hXd hYd hX0 hY0
  -- profit along the path
  set Φ : ℝ → ℝ := fun x => M.ev S x - M.ev (fun q => U.h (v q)) x -
    ∫ q, (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q ∂M.m with hΦ
  have hloc : IsLocalMax Φ e := by
    have hΔn : ∀ᶠ x in nhds e, Δ x ≠ 0 :=
      hΔd.continuousAt.eventually_ne (by rw [hΔ1]; exact one_ne_zero)
    filter_upwards [hprof, hΔn, Ioo_mem_nhds hI.1 hI.2] with x h1 h2 h3
    have hxI := Set.Ioo_subset_Icc_self h3
    have ih := hv.1.1.2.2.2
    have e1 : M.profit S (fun q => U.h (v q + (X x * z1 q + Y x * z2 q))) x = Φ x := by
      rw [profit_eq hS h1.2.2.2 hxI]
      have h4 : M.ev (fun q => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) x = _ :=
        ev_sub h1.2.2.2 ih hxI
      have h5 : ∫ q, (U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) * M.f x q ∂M.m =
        M.ev (fun q => U.h (v q + (X x * z1 q + Y x * z2 q)) - U.h (v q)) x := rfl
      simp only [hΦ]; rw [h5, h4]; ring
    have e2 : M.profit S (fun q => U.h (v q)) e = Φ e := by
      rw [profit_eq hS ih heI]
      simp only [hΦ, hX0, hY0, zero_mul, add_zero, sub_self, integral_zero, sub_zero]
    rw [← e1, ← e2]
    have j1 : Integrable (fun q => X x * z1 q) M.m := i1.const_mul _
    have j2 : Integrable (fun q => Y x * z2 q) M.m := i2.const_mul _
    have j3 : Integrable (fun q => X x * z1 q + Y x * z2 q) M.m := j1.add j2
    refine hv.2 _ x h1 ⟨⟨h3.1.le, h3.2⟩, ?_, ?_⟩
    · rw [dev_add iv j3 hxI, dev_add j1 j2 hxI, dev_mul, dev_mul]
      have e3 : X x * M.dev z1 x + Y x * M.dev z2 x = r x := by
        simp only [hX, hY]; field_simp; simp only [hΔ]; ring
      rw [e3]; simp only [hr]; ring
    · unfold agent
      rw [ev_add iv j3 hxI, ev_add j1 j2 hxI, ev_mul, ev_mul]
      have e3 : X x * M.ev z1 x + Y x * M.ev z2 x = p x := by
        simp only [hX, hY]; field_simp; simp only [hΔ]; ring
      rw [e3]; simp only [hp]; linarith
  have hder := ((ev_hasDerivAt hS hI).sub (ev_hasDerivAt hv.1.1.2.2.2 hI)).sub hcost
  have h0 := hloc.hasDerivAt_eq_zero hder
  -- the marginal cost of utility in the direction `z2` is `λ`
  have hlamz : ∫ q, deriv U.h (v q) * (0 * z1 q + -B * z2 q) * M.f e q ∂M.m = -B * lam := by
    have e1 : (fun q => deriv U.h (v q) * (0 * z1 q + -B * z2 q) * M.f e q) =ᵐ[M.m]
        fun q => -B * (mu * (z2 q * M.f e q) + lam * (z2 q * M.fe e q)) := by
      filter_upwards [l3, hint, ae_of (M := M) fun q hq => (M.f_pos e heI q hq).ne'] with q j1 j2 j3
      rw [(U.hasDerivAt_h hdu j2).deriv, j1]
      field_simp
      ring
    rw [integral_congr_ae e1, integral_const_mul,
      integral_add ((int_f i2 heI).const_mul _) ((int_fe i2 heI).const_mul _), integral_const_mul,
      integral_const_mul]
    change -B * (mu * M.ev z2 e + lam * M.dev z2 e) = _
    rw [b1, b2]; ring
  rw [hlamz] at h0
  have hsub : M.dev (fun q => S q - U.h (v q)) e = M.dev S e - M.dev (fun q => U.h (v q)) e := by
    unfold dev
    rw [← integral_sub (int_fe hS heI) (int_fe hv.1.1.2.2.2 heI)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by simp only; ring)
  rw [hsub]; linarith

/-- **Equation (5.29) as printed**, with `μ` in place of `λ`, holds in the situation of
`equation_5_29` only if the two multipliers are equal or the agent's second-order condition holds
with equality. -/
theorem equation_5_29_printed_iff {A B lam mu : ℝ} (h : A + lam * B = 0) :
    A + mu * B = 0 ↔ mu = lam ∨ B = 0 := by
  constructor
  · intro h2
    have : (mu - lam) * B = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr h3
  · rintro (h2 | h2)
    · rw [h2]; exact h
    · rw [h2] at h ⊢; linarith

end EffortModel

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The first-order approach: a solved model, non-existence and the noise model

Laffont and Martimort, Section 5.2.3 (pp. 192-195).

* `linearModel`: output in `[0, 1]` with density `1 + (e/2)(2 q - 1)`; MLRP and CCDF hold.
* `linearModel_solution`: with `h(v) = v + v²/2` the relaxed problem has a solution with a
  positive effort and interior payments, so that `EffortModel.proposition_5_3` applies;
  `proposition_5_3_instance`.
* `equation_5_29_printed_false`: at this solution (5.29) fails as printed.
* `claim_5_no_optimum`: Mirrlees' observation (p. 192) that an optimal contract need not exist.
* `claim_5_noise_ccdf`, `claim_5_noise_impossible`: Remark 2, p. 195.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard MeasureTheory

/-- An integral over `[0, 1]` from an antiderivative. -/
theorem integral_unit {g G : ℝ → ℝ} (hg : Continuous g) (hG : ∀ q, HasDerivAt G (g q) q) :
    ∫ q in Set.Icc (0 : ℝ) 1, g q = G 1 - G 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hG q) (hg.intervalIntegrable _ _)

/-- A model with MLRP and CCDF: output in `[0, 1]`, density `1 + (e/2)(2 q - 1)` for efforts
`e ∈ [0, 1]`, and disutility `1 - √(1 - e²)`. -/
noncomputable def linearModel : EffortModel where
  a := 0
  b := 1
  top := 1
  f := fun e q => 1 + e / 2 * (2 * q - 1)
  fe := fun _ q => (2 * q - 1) / 2
  psi := circleCost.psi
  dpsi := circleCost.d1
  a_lt := one_pos
  top_pos := one_pos
  f_meas := fun e => by fun_prop
  fe_meas := fun e => by fun_prop
  f_cont := by fun_prop
  fe_cont := by fun_prop
  f_pos := fun e he q hq => by nlinarith [he.1, he.2, hq.1, hq.2, mul_nonneg he.1 hq.1]
  f_mass := fun e _ => by
    rw [integral_unit (G := fun q => q + e / 2 * (q ^ 2 - q)) (by fun_prop) fun q => ?_]
    · norm_num
    · refine ((hasDerivAt_id' q).add ((((hasDerivAt_id' q).pow 2).sub
        (hasDerivAt_id' q)).const_mul (e / 2))).congr_deriv ?_
      norm_num
  f_deriv := fun e _ q _ => by
    refine (((((hasDerivAt_id' e).div_const 2).mul_const (2 * q - 1)).const_add 1).congr_deriv
      ?_).hasDerivWithinAt
    ring
  psi_zero := circleCost.psi_zero
  psi_cont := circleCost.psi_cont
  psi_convex := circleCost.psi_strictConvex.convexOn
  psi_deriv := circleCost.hasDeriv1
  dpsi_zero := circleCost.d1_zero
  dpsi_pos := fun _ he => circleCost.d1_pos he
  dpsi_top := circleCost.d1_top

theorem linearModel_f_bounds {e q : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ linearModel.f e q ∧ linearModel.f e q ≤ 3 / 2 := by
  change 1 / 2 ≤ 1 + e / 2 * (2 * q - 1) ∧ 1 + e / 2 * (2 * q - 1) ≤ 3 / 2
  have h1 := mul_nonneg he.1 hq.1
  have h2 := mul_le_mul he.2 hq.2 hq.1 zero_le_one
  have h3 := mul_nonneg he.1 (sub_nonneg.2 hq.2)
  constructor <;> nlinarith [he.1, he.2]

theorem linearModel_mlrp {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) : linearModel.MLRP e := by
  intro q hq q' hq' hlt
  have h1 := (linearModel_f_bounds he hq).1
  have h2 := (linearModel_f_bounds he hq').1
  change (2 * q - 1) / 2 / linearModel.f e q < (2 * q' - 1) / 2 / linearModel.f e q'
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  change (2 * q - 1) / 2 * (1 + e / 2 * (2 * q' - 1)) < (2 * q' - 1) / 2 * (1 + e / 2 * (2 * q - 1))
  linarith

theorem linearModel_ccdf : linearModel.CCDF := by
  intro q hq
  have h : ∀ e, linearModel.cdf e q = q + e * ((q ^ 2 - q) / 2) := by
    intro e
    have hq0 : 0 ≤ q := hq.1
    change ∫ x in Set.Icc 0 q, (1 + e / 2 * (2 * x - 1)) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => q + e / 2 * (q ^ 2 - q))
        (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · refine ((hasDerivAt_id' x).add ((((hasDerivAt_id' x).pow 2).sub
        (hasDerivAt_id' x)).const_mul (e / 2))).congr_deriv ?_
      norm_num
  refine ⟨convex_Icc _ _, fun x _ y _ s r _ _ hsr => ?_⟩
  simp only [h, smul_eq_mul]
  refine le_of_eq ?_
  linear_combination (-q) * hsr

/-- The likelihood ratio `f_e / f` of the model. -/
noncomputable def linRho (e q : ℝ) : ℝ := linearModel.fe e q / linearModel.f e q

theorem linRho_meas (e : ℝ) : Measurable (linRho e) :=
  (linearModel.fe_meas e).div (linearModel.f_meas e)

theorem linRho_bound {e q : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    |linRho e q| ≤ 1 := by
  have h1 := (linearModel_f_bounds he hq).1
  have h0 : 0 < linearModel.f e q := by linarith
  rw [linRho, abs_div, abs_of_pos h0, div_le_one h0]
  refine le_trans ?_ h1
  change |(2 * q - 1) / 2| ≤ 1 / 2
  rw [abs_le]; constructor <;> linarith [hq.1, hq.2]

theorem linRho_int {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) : Integrable (linRho e) linearModel.m := by
  simpa using EffortModel.int_mul (EffortModel.const_int (M := linearModel) 1) (linRho_meas e)
    fun q hq => linRho_bound he hq

/-- The information of output about effort, `∫ f_e² / f`. -/
noncomputable def linInfo (e : ℝ) : ℝ := linearModel.dev (linRho e) e

theorem linInfo_ge {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) : 1 / 18 ≤ linInfo e := by
  have h1 : ∫ q in Set.Icc (0 : ℝ) 1, (2 * q - 1) ^ 2 / 6 = 1 / 18 := by
    rw [integral_unit (G := fun q => (2 * q - 1) ^ 3 / 36) (by fun_prop) fun q => ?_]
    · norm_num
    · refine (((((hasDerivAt_id' q).const_mul 2).sub_const 1).pow 3).div_const 36).congr_deriv ?_
      norm_num; ring
  rw [← h1]
  refine integral_mono_ae (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    (EffortModel.int_fe (linRho_int he) he) (EffortModel.ae_of (M := linearModel) fun q hq => ?_)
  obtain ⟨h2, h3⟩ := linearModel_f_bounds he hq
  have h0 : 0 < linearModel.f e q := by linarith
  change (2 * q - 1) ^ 2 / 6 ≤ (2 * q - 1) / 2 / linearModel.f e q * ((2 * q - 1) / 2)
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (2 * q - 1))
  nlinarith

theorem linInfo_cont : ContinuousOn linInfo (Set.Icc 0 1) := by
  refine continuousOn_of_dominated (μ := linearModel.m) (bound := fun _ => 1)
    (F := fun e q => linRho e q * linearModel.fe e q)
    (fun e _ => ((linRho_meas e).mul (linearModel.fe_meas e)).aestronglyMeasurable)
    (fun e he => EffortModel.ae_of fun q hq => ?_) (EffortModel.const_int 1)
    (EffortModel.ae_of fun q hq => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    have h2 : |linearModel.fe e q| ≤ 1 := by
      change |(2 * q - 1) / 2| ≤ 1
      have h3 : 0 ≤ q := hq.1
      have h4 : q ≤ 1 := hq.2
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul (linRho_bound he hq) h2 (abs_nonneg _) zero_le_one
    rwa [mul_one] at this
  · refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ fun e he => ?_) ?_
    · exact continuousOn_const
    · change ContinuousOn (fun e => 1 + e / 2 * (2 * q - 1)) _; fun_prop
    · have := (linearModel_f_bounds he hq).1
      exact (by linarith : (0 : ℝ) < linearModel.f e q).ne'
    · exact continuousOn_const

theorem linRho_ev {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) : linearModel.ev (linRho e) e = 0 := by
  rw [← EffortModel.fe_mass (M := linearModel) he]
  refine integral_congr_ae (EffortModel.ae_of fun q hq => ?_)
  have := (linearModel_f_bounds (Set.Ioo_subset_Icc_self he) hq).1
  exact div_mul_cancel₀ _ (by linarith : (0 : ℝ) < linearModel.f e q).ne'

/-- The candidate profile `ψ(e) + (ψ'(e) / I(e)) f_e / f`. -/
noncomputable def linProfile (e q : ℝ) : ℝ :=
  circleCost.psi e + circleCost.d1 e / linInfo e * linRho e q

/-- The least cost of the effort `e` in the relaxed problem. -/
noncomputable def linCost (e : ℝ) : ℝ :=
  circleCost.psi e + circleCost.psi e ^ 2 / 2 + circleCost.d1 e ^ 2 / (2 * linInfo e)

theorem linProfile_meas (e : ℝ) : Measurable (linProfile e) :=
  ((linRho_meas e).const_mul _).const_add _

theorem linRho_mul_ev {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (w : ℝ → ℝ) :
    linearModel.ev (fun q => linRho e q * w q) e = linearModel.dev w e := by
  refine integral_congr_ae (EffortModel.ae_of fun q hq => ?_)
  have := (linearModel_f_bounds he hq).1
  have h0 : linearModel.f e q ≠ 0 := (by linarith : (0 : ℝ) < linearModel.f e q).ne'
  simp only [linRho]; field_simp

theorem linRho_mul_int {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) {w : ℝ → ℝ}
    (hw : Integrable w linearModel.m) : Integrable (fun q => linRho e q * w q) linearModel.m := by
  have := EffortModel.int_mul hw (linRho_meas e) fun q hq => linRho_bound he hq
  exact this.congr (Filter.Eventually.of_forall fun q => mul_comm _ _)

/-- The candidate satisfies both relaxed constraints with equality, at the cost `linCost e`. -/
theorem linProfile_facts {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (linProfile e) linearModel.m ∧
      Integrable (fun q => linProfile e q ^ 2) linearModel.m ∧
      linearModel.ev (linProfile e) e = circleCost.psi e ∧
      linearModel.dev (linProfile e) e = circleCost.d1 e ∧
      linearModel.ev (fun q => linProfile e q ^ 2) e =
        circleCost.psi e ^ 2 + circleCost.d1 e ^ 2 / linInfo e := by
  have heI := Set.Ioo_subset_Icc_self he
  have hI : linInfo e ≠ 0 := (lt_of_lt_of_le (by norm_num) (linInfo_ge heI)).ne'
  have ir := linRho_int heI
  have ic := EffortModel.const_int (M := linearModel) (circleCost.psi e)
  have i1 : Integrable (fun q => circleCost.d1 e / linInfo e * linRho e q) linearModel.m :=
    ir.const_mul _
  have iy : Integrable (linProfile e) linearModel.m := ic.add i1
  have e1 : linearModel.ev (linProfile e) e = circleCost.psi e := by
    unfold linProfile
    rw [EffortModel.ev_add ic i1 heI, EffortModel.ev_mul, linRho_ev he,
      EffortModel.ev_const _ heI, mul_zero, add_zero]
  have e2 : linearModel.dev (linProfile e) e = circleCost.d1 e := by
    unfold linProfile
    rw [EffortModel.dev_add ic i1 heI, EffortModel.dev_mul, EffortModel.dev_const _ he, zero_add]
    exact div_mul_cancel₀ _ hI
  have e3 : (fun q => linProfile e q ^ 2) = fun q => circleCost.psi e * linProfile e q +
      circleCost.d1 e / linInfo e * (linRho e q * linProfile e q) := by
    funext q; simp only [linProfile]; ring
  have j1 := iy.const_mul (circleCost.psi e)
  have j2 := (linRho_mul_int heI iy).const_mul (circleCost.d1 e / linInfo e)
  refine ⟨iy, by rw [e3]; exact j1.add j2, e1, e2, ?_⟩
  rw [e3, EffortModel.ev_add j1 j2 heI, EffortModel.ev_mul, EffortModel.ev_mul,
    linRho_mul_ev heI, e1, e2]
  ring

/-- `linCost e` bounds from below the cost of every profile that satisfies the relaxed
constraints at the effort `e`, and it is the cost of the candidate. -/
theorem linCost_le {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    linearModel.ev (fun q => (quadUtility 1 one_pos).h (linProfile e q)) e = linCost e ∧
    ∀ w, linearModel.Profile (quadUtility 1 one_pos) w → linearModel.Local 0 e w →
      linCost e ≤ linearModel.ev (fun q => (quadUtility 1 one_pos).h (w q)) e := by
  have heI := Set.Ioo_subset_Icc_self he
  obtain ⟨iy, iy2, e1, e2, e3⟩ := linProfile_facts he
  constructor
  · have e4 : (fun q => (quadUtility 1 one_pos).h (linProfile e q)) =
        fun q => linProfile e q + 1 / 2 * linProfile e q ^ 2 := by
      funext q; simp only [quadUtility]; ring
    rw [e4, EffortModel.ev_add iy (iy2.const_mul _) heI, EffortModel.ev_mul, e1, e3, linCost]
    ring
  · intro w hw hl
    have iw := hw.2.2.1
    set c := circleCost.d1 e / linInfo e with hc
    have j1 := iw.const_mul (1 + circleCost.psi e)
    have j2 := (linRho_mul_int heI iw).const_mul c
    have j3 := iy2.const_mul (-(1 / 2))
    have j12 : Integrable (fun q => (1 + circleCost.psi e) * w q + c * (linRho e q * w q))
        linearModel.m := j1.add j2
    have hle := EffortModel.ev_mono (x := fun q => (1 + circleCost.psi e) * w q +
        c * (linRho e q * w q) + -(1 / 2) * linProfile e q ^ 2) (j12.add j3) hw.2.2.2
      (Filter.Eventually.of_forall fun q => by
        have h1 := sq_nonneg (w q - linProfile e q)
        have h2 : linProfile e q = circleCost.psi e + c * linRho e q := rfl
        have h5 : (1 + circleCost.psi e) * w q + c * (linRho e q * w q) =
          (1 + linProfile e q) * w q := by rw [h2]; ring
        simp only [quadUtility]
        rw [h5]
        linarith) heI
    rw [EffortModel.ev_add j12 j3 heI, EffortModel.ev_add j1 j2 heI, EffortModel.ev_mul,
      EffortModel.ev_mul, EffortModel.ev_mul, linRho_mul_ev heI, hl.2.1, e3] at hle
    have h6 : 0 ≤ linearModel.ev w e - circleCost.psi e := hl.2.2
    have h7 : 0 ≤ circleCost.psi e := EffortModel.psi_nonneg (M := linearModel) heI
    have h8 := mul_nonneg h7 h6
    have h9 : c * linearModel.dpsi e = circleCost.d1 e ^ 2 / linInfo e := by
      change circleCost.d1 e / linInfo e * circleCost.d1 e = _; ring
    rw [h9] at hle
    have h10 : circleCost.d1 e ^ 2 / (2 * linInfo e) = circleCost.d1 e ^ 2 / linInfo e / 2 := by
      rw [div_div, mul_comm]
    rw [linCost, h10]
    linarith

/-- The return used in the example. -/
noncomputable def linReturn (q : ℝ) : ℝ := (2 * q - 1) / 24

theorem linReturn_int : Integrable linReturn linearModel.m :=
  (Continuous.continuousOn (by unfold linReturn; fun_prop)).integrableOn_Icc

theorem linReturn_ev (e : ℝ) : linearModel.ev linReturn e = e / 144 := by
  change ∫ q in Set.Icc (0 : ℝ) 1, (2 * q - 1) / 24 * (1 + e / 2 * (2 * q - 1)) = _
  rw [integral_unit (G := fun q => (q ^ 2 - q) / 24 + e / 288 * (2 * q - 1) ^ 3) (by fun_prop)
    fun q => ?_]
  · norm_num; ring
  · refine (((((hasDerivAt_id' q).pow 2).sub (hasDerivAt_id' q)).div_const 24).add
      ((((hasDerivAt_id' q).const_mul 2).sub_const 1 |>.pow 3).const_mul (e / 288))).congr_deriv ?_
    norm_num; ring

theorem circle_bounds {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) :
    e ^ 2 / 2 ≤ circleCost.psi e ∧ circleCost.psi e ≤ e ^ 2 ∧
      (e ≤ 1 / 2 → circleCost.d1 e ≤ 2 * e) := by
  have h0 : 0 ≤ 1 - e ^ 2 := by nlinarith [he.1, he.2]
  have h1 : Real.sqrt (1 - e ^ 2) ≤ 1 - e ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by nlinarith [he.1, he.2])]; nlinarith [sq_nonneg (e ^ 2)]
  have h2 : 1 - e ^ 2 ≤ Real.sqrt (1 - e ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg e]
  refine ⟨?_, ?_, fun h => ?_⟩
  · change _ ≤ 1 - Real.sqrt (1 - e ^ 2); linarith
  · change 1 - Real.sqrt (1 - e ^ 2) ≤ _; linarith
  · change e / Real.sqrt (1 - e ^ 2) ≤ _
    have h3 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - e ^ 2) := by nlinarith [he.1]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [he.1]

/-- **A solved example of the relaxed problem.** With `h(v) = v + v²/2` and the return
`(2 q - 1)/24`, there is a solution with a positive effort, and all its payments are interior. The
profile of utilities is `ψ(e) + (ψ'(e)/I(e)) f_e/f`. -/
theorem linearModel_solution : ∃ e ∈ Set.Ioo (0 : ℝ) 1,
    linearModel.IsLevelRelaxedBest (quadUtility 1 one_pos) 0 linReturn (linProfile e) e ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1, linProfile e q ∈ interior (quadUtility 1 one_pos).levels) ∧
      circleCost.d1 e / linInfo e ≤ 1 / 2 := by
  set J : ℝ → ℝ := fun e => e / 144 - linCost e with hJ
  have hInz : ∀ e ∈ Set.Icc (0 : ℝ) 1, 0 < linInfo e := fun e he =>
    lt_of_lt_of_le (by norm_num) (linInfo_ge he)
  have hcont : ContinuousOn J (Set.Icc 0 (1 / 72)) := by
    have s1 : Set.Icc (0 : ℝ) (1 / 72) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right (by norm_num)
    have s2 : Set.Icc (0 : ℝ) (1 / 72) ⊆ Set.Ico 0 1 := fun x hx =>
      ⟨hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
    have c1 := circleCost.psi_cont.mono s1
    have c2 := circleCost.d1_cont.mono s2
    have c3 := linInfo_cont.mono s1
    refine (Continuous.continuousOn (by fun_prop)).sub ((c1.add ((c1.pow 2).div_const 2)).add
      ((c2.pow 2).div (c3.const_mul 2) fun x hx => ?_))
    have := hInz x (s1 hx); positivity
  have hlow : ∀ e ∈ Set.Icc (0 : ℝ) 1, circleCost.psi e ≤ linCost e := fun e he => by
    have h1 := hInz e he
    have h2 : 0 ≤ circleCost.psi e ^ 2 / 2 := by positivity
    have h3 : 0 ≤ circleCost.d1 e ^ 2 / (2 * linInfo e) := by positivity
    unfold linCost; linarith
  have hJ0 : J 0 = 0 := by
    simp only [hJ, linCost, circleCost.psi_zero, circleCost.d1_zero]; norm_num
  obtain ⟨e, heI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, by norm_num⟩ hcont
  have hall : ∀ x ∈ Set.Icc (0 : ℝ) 1, J x ≤ J e := by
    intro x hx
    rcases le_or_gt x (1 / 72) with h | h
    · exact hmax ⟨hx.1, h⟩
    · refine le_trans ?_ (hJ0 ▸ hmax ⟨le_rfl, by norm_num⟩ : (0 : ℝ) ≤ J e)
      have h1 := hlow x hx
      have h2 := (circle_bounds hx).1
      simp only [hJ]; nlinarith
  have hepos : 0 < e := by
    refine lt_of_le_of_ne heI.1 ?_
    rintro rfl
    have hm : (1 / 10000 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h1 := hall _ hm
    rw [hJ0] at h1
    obtain ⟨b1, b2, b3⟩ := circle_bounds hm
    have b3 := b3 (by norm_num)
    have b4 := linInfo_ge hm
    have b5 : 0 ≤ circleCost.d1 (1 / 10000) := (circleCost.d1_pos (by constructor <;> norm_num)).le
    have h2 : circleCost.d1 (1 / 10000) ^ 2 / (2 * linInfo (1 / 10000)) ≤
        9 * (2 * (1 / 10000)) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h3 := pow_le_pow_left₀ b5 b3 2
      nlinarith
    have h4 : 0 ≤ circleCost.psi (1 / 10000) := le_trans (by norm_num) b1
    have h5 := pow_le_pow_left₀ h4 b2 2
    simp only [hJ, linCost] at h1
    norm_num at h1 h2 h5 b2
    linarith
  have he1 : e < 1 := lt_of_le_of_lt heI.2 (by norm_num)
  have he : e ∈ Set.Ioo (0 : ℝ) 1 := ⟨hepos, he1⟩
  have heII := Set.Ioo_subset_Icc_self he
  obtain ⟨iy, iy2, e1, e2, e3⟩ := linProfile_facts he
  obtain ⟨f1, f2⟩ := linCost_le he
  have hc0 : 0 ≤ circleCost.d1 e / linInfo e := (div_pos (circleCost.d1_pos he) (hInz e heII)).le
  have hc : circleCost.d1 e / linInfo e ≤ 1 / 2 := by
    rw [div_le_iff₀ (hInz e heII)]
    have := (circle_bounds heII).2.2 (heI.2.trans (by norm_num))
    have := linInfo_ge heII
    linarith [heI.2]
  have hint : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      linProfile e q ∈ interior (quadUtility 1 one_pos).levels := by
    intro q hq
    have hlev : interior (quadUtility 1 one_pos).levels = Set.Ioi (-(1 / 1)) := interior_Ici
    rw [hlev, Set.mem_Ioi]
    have h1 := abs_le.1 (linRho_bound heII hq)
    have h2 : 0 ≤ circleCost.psi e := EffortModel.psi_nonneg (M := linearModel) heII
    have h3 := mul_le_mul_of_nonneg_left h1.1 hc0
    unfold linProfile; linarith
  have hcostint : Integrable (fun q => (quadUtility 1 one_pos).h (linProfile e q)) linearModel.m :=
    (iy.add (iy2.const_mul (1 / 2))).congr (Filter.Eventually.of_forall fun q => by
      simp only [quadUtility, Pi.add_apply]; ring)
  have hprof : linearModel.Profile (quadUtility 1 one_pos) (linProfile e) :=
    ⟨linProfile_meas e, EffortModel.ae_of fun q hq => interior_subset (hint q hq), iy, hcostint⟩
  refine ⟨e, he, ⟨⟨hprof, ⟨⟨hepos.le, he1⟩, e2, ?_⟩⟩, fun w e' hw hl => ?_⟩, hint, hc⟩
  · change (0 : ℝ) ≤ linearModel.ev (linProfile e) e - circleCost.psi e
    rw [e1, sub_self]
  · have he' := Set.Ico_subset_Icc_self hl.1
    rw [EffortModel.profit_eq linReturn_int hw.2.2.2 he',
      EffortModel.profit_eq linReturn_int hcostint heII, linReturn_ev, linReturn_ev, f1]
    refine le_trans ?_ (hall e' he')
    simp only [hJ]
    rcases hl.1.1.eq_or_lt with h | h
    · subst h
      obtain ⟨j1, j2, -⟩ := EffortModel.jensen hw he'
      have h1 : 0 ≤ linearModel.ev w 0 := by
        have := hl.2.2
        change (0 : ℝ) ≤ linearModel.ev w 0 - circleCost.psi 0 at this
        rwa [circleCost.psi_zero, sub_zero] at this
      have h2 : 0 ≤ (quadUtility 1 one_pos).h (linearModel.ev w 0) := by
        simp only [quadUtility]; positivity
      have h3 : linCost 0 = 0 := by
        have := hJ0; simp only [hJ] at this; linarith
      rw [h3]; linarith
    · have := (linCost_le ⟨h, hl.1.2⟩).2 w hw hl
      linarith

/-- **An instance of Proposition 5.3.** In the solved example the original problem `(P)`, with all
the incentive constraints (5.18), has a solution with a positive effort; it is the solution of the
relaxed problem, and it is increasing in output. -/
theorem proposition_5_3_instance : ∃ e ∈ Set.Ioo (0 : ℝ) 1, ∃ t : ℝ → ℝ,
    linearModel.IsRelaxedBest (quadUtility 1 one_pos) 0 linReturn t e ∧
      linearModel.IsSecondBest (quadUtility 1 one_pos) 0 linReturn t e ∧
      ∃ N, linearModel.m N = 0 ∧ ∀ q ∉ N, ∀ q' ∉ N, q < q' → t q < t q' := by
  obtain ⟨e, he, hbest, hint, -⟩ := linearModel_solution
  obtain ⟨t, ht, s1, -⟩ := hbest.1.1.contract
  have hr := (EffortModel.levels_iff (S := linReturn) (e := e) (U0 := 0) ht hbest.1.1 s1).2.2 hbest
  have hi : ∀ᵐ q ∂linearModel.m,
      (quadUtility 1 one_pos).u (t q) ∈ interior (quadUtility 1 one_pos).levels := by
    filter_upwards [s1, EffortModel.ae_of (M := linearModel) hint] with q j1 j2
    rw [← j1]; exact j2
  have hm := linearModel_mlrp (Set.Ioo_subset_Icc_self he)
  obtain ⟨N, hN, h1, -⟩ := EffortModel.proposition_5_2 (quadUtility_riskAverse one_pos)
    (quadUtility_marginal one_pos) linReturn_int hr he.1 hi hm
  exact ⟨e, he, t, hr, (EffortModel.proposition_5_3 (quadUtility_riskAverse one_pos)
    (quadUtility_marginal one_pos) linearModel_ccdf linReturn_int hr he.1 hm hi).1.2, N, hN, h1⟩

/-- **Equation (5.29) is false as printed.** In the solved example the multipliers of (5.22) are
determined, the condition with the multiplier `λ` of the incentive constraint holds, and the printed
condition, with the multiplier `μ` of the participation constraint, does not (here `f_ee = 0`). -/
theorem equation_5_29_printed_false : ∃ e ∈ Set.Ioo (0 : ℝ) 1, ∃ v : ℝ → ℝ,
    let U := quadUtility 1 one_pos
    let A := linearModel.dev (fun q => linReturn q - U.h (v q)) e
    linearModel.IsLevelRelaxedBest U 0 linReturn v e ∧
      ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
        (∀ᵐ q ∂linearModel.m, 1 / (1 / Real.sqrt (1 + 2 * 1 * U.h (v q))) =
          mu + lam * (linearModel.fe e q / linearModel.f e q)) ∧
        A + lam * (∫ q, v q * 0 ∂linearModel.m - circleCost.d2 e) = 0 ∧
        A + mu * (∫ q, v q * 0 ∂linearModel.m - circleCost.d2 e) ≠ 0 := by
  obtain ⟨e, he, hbest, hint, hc⟩ := linearModel_solution
  have heI := Set.Ioo_subset_Icc_self he
  refine ⟨e, he, linProfile e, hbest, ?_⟩
  obtain ⟨lam, mu, l1, l2, l3, l4⟩ := EffortModel.equation_5_29 (quadUtility_riskAverse one_pos)
    (quadUtility_marginal one_pos) linReturn_int hbest he.1 (EffortModel.ae_of hint)
    (fee := fun _ _ => 0) (C2 := 0) (d2 := circleCost.d2 e)
    (fun x _ q _ => hasDerivAt_const x ((2 * q - 1) / 2)) (fun _ _ _ _ => by simp)
    measurable_const (circleCost.hasDeriv2 e he)
  refine ⟨lam, mu, l1, l2, l3, l4, fun hcon => ?_⟩
  -- the multipliers are `1 + ψ` and `ψ' / I`
  have h1 : ∀ᵐ q ∂linearModel.m, 1 + linProfile e q = mu + lam * linRho e q := by
    filter_upwards [l3, EffortModel.ae_of (M := linearModel) hint] with q j1 j2
    have hlev : interior (quadUtility 1 one_pos).levels = Set.Ioi (-(1 / 1)) := interior_Ici
    rw [hlev, Set.mem_Ioi] at j2
    have e4 : 1 + 2 * 1 * (quadUtility 1 one_pos).h (linProfile e q) =
        (1 + linProfile e q) ^ 2 := by
      simp only [quadUtility]; ring
    rw [one_div_one_div, e4, Real.sqrt_sq (by linarith)] at j1
    exact j1
  obtain ⟨iy, -, e1, e2, -⟩ := linProfile_facts he
  have ir := linRho_int heI
  have h2 := EffortModel.ev_congr h1 e
  rw [EffortModel.ev_add (EffortModel.const_int 1) iy heI,
    EffortModel.ev_add (EffortModel.const_int mu) (ir.const_mul lam) heI, EffortModel.ev_mul,
    linRho_ev he, EffortModel.ev_const _ heI, EffortModel.ev_const _ heI, e1] at h2
  have h3 := EffortModel.dev_congr h1 e
  rw [EffortModel.dev_add (EffortModel.const_int 1) iy heI,
    EffortModel.dev_add (EffortModel.const_int mu) (ir.const_mul lam) heI, EffortModel.dev_mul,
    EffortModel.dev_const _ he, EffortModel.dev_const _ he, e2] at h3
  have hI : 0 < linInfo e := lt_of_lt_of_le (by norm_num) (linInfo_ge heI)
  have h4 : circleCost.d1 e = lam * linInfo e := by
    have : linearModel.dev (linRho e) e = linInfo e := rfl
    rw [this] at h3; linarith
  rw [h4, mul_div_cancel_right₀ _ hI.ne'] at hc
  have h5 : 0 ≤ circleCost.psi e := EffortModel.psi_nonneg (M := linearModel) heI
  rcases (EffortModel.equation_5_29_printed_iff l4).1 hcon with h6 | h6
  · linarith
  · have := circleCost.d2_pos e he
    simp only [mul_zero, integral_zero] at h6
    linarith

/-! ### An optimal contract need not exist -/

/-- Output on `[0, 1]` with density `2 q` with effort and uniform without: a very low output is
almost conclusive evidence of shirking, as the likelihood ratio is unbounded. -/
noncomputable def mirrleesExample : Densities ℝ where
  m := volume.restrict (Set.Icc 0 1)
  f0 := fun _ => 1
  f1 := fun q => 2 * q
  f0_meas := by fun_prop
  f1_meas := by fun_prop
  f0_nonneg := Filter.Eventually.of_forall fun _ => zero_le_one
  f1_pos := by
    have h1 : ∀ᵐ q ∂volume.restrict (Set.Icc (0 : ℝ) 1), q ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ q ∂volume.restrict (Set.Icc (0 : ℝ) 1), q ≠ 0 :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (by simp : volume {(0 : ℝ)} = 0))
    filter_upwards [h1, h2] with q j1 j2
    have := lt_of_le_of_ne j1.1 (Ne.symm j2)
    positivity
  f0_mass := by simp
  f1_mass := by
    rw [integral_unit (G := fun q => q ^ 2) (by fun_prop) fun q => ?_]
    · norm_num
    · simpa using hasDerivAt_pow 2 q

/-- **Page 192** (Mirrlees): the problem of the principal may have no solution in the class of all
contracts, here in the model of Appendix 4.2 with logarithmic utility. For every `ε > 0` a contract
that punishes very low outputs costs less than the first-best cost plus `ε`; the first-best cost
itself is not attained. -/
theorem claim_5_no_optimum {psi : ℝ} (hpsi : 0 < psi) :
    (∀ ε > 0, ∃ v, mirrleesExample.LevelFeasible logUtility 0 psi v ∧
      ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m < logUtility.h psi + ε) ∧
    (∀ v, mirrleesExample.LevelFeasible logUtility 0 psi v →
      logUtility.h psi < ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m) ∧
    ¬ ∃ v, mirrleesExample.IsLevelMin logUtility 0 psi v := by
  have hlow : ∀ v, mirrleesExample.LevelFeasible logUtility 0 psi v →
      logUtility.h psi < ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m := by
    intro v hv
    obtain ⟨-, -, -, i1, ih, -, hpc⟩ := id hv
    -- the gap between `h` and its tangent at `ψ`
    set g : ℝ → ℝ := fun q => (Real.exp (v q) - Real.exp psi * (1 + (v q - psi))) *
      mirrleesExample.f1 q with hg
    have e1 : g = fun q => logUtility.h (v q) * mirrleesExample.f1 q -
        (Real.exp psi * (v q * mirrleesExample.f1 q) +
          (Real.exp psi * (1 - psi) - 1) * mirrleesExample.f1 q) := by
      funext q; simp only [hg, logUtility]; ring
    have i2 : Integrable (fun q => Real.exp psi * (v q * mirrleesExample.f1 q) +
        (Real.exp psi * (1 - psi) - 1) * mirrleesExample.f1 q) mirrleesExample.m :=
      (i1.const_mul _).add (mirrleesExample.f1_int.const_mul _)
    have hpt : ∀ x : ℝ, x ≠ psi → 0 < Real.exp x - Real.exp psi * (1 + (x - psi)) := fun x hx => by
      have h1 := Real.add_one_lt_exp (sub_ne_zero.2 hx)
      have h2 : Real.exp x = Real.exp psi * Real.exp (x - psi) := by rw [← Real.exp_add]; ring_nf
      have h3 := mul_lt_mul_of_pos_left h1 (Real.exp_pos psi)
      linarith
    have hpos : 0 < ∫ q, g q ∂mirrleesExample.m := by
      refine Densities.integral_pos_of_nonneg_ne ?_ (by rw [e1]; exact ih.sub i2) fun h => ?_
      · filter_upwards [mirrleesExample.f1_pos] with q hq
        by_cases h : v q = psi
        · simp only [hg, h]; simp
        · exact mul_nonneg (hpt _ h).le hq.le
      · refine Densities.LevelFeasible.not_ae_const hpsi hv psi ?_
        filter_upwards [h, mirrleesExample.f1_pos] with q j1 j2
        by_contra hne
        exact (mul_pos (hpt _ hne) j2).ne' j1
    rw [e1, integral_sub ih i2, integral_add (i1.const_mul _) (mirrleesExample.f1_int.const_mul _),
      integral_const_mul, integral_const_mul, mirrleesExample.f1_mass] at hpos
    have h4 := mul_le_mul_of_nonneg_left hpc (Real.exp_pos psi).le
    have h5 : logUtility.h psi = Real.exp psi - 1 := rfl
    rw [h5]; linarith
  have hup : ∀ ε > 0, ∃ v, mirrleesExample.LevelFeasible logUtility 0 psi v ∧
      ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m <
        logUtility.h psi + ε := by
    intro ε hε
    -- a small punishment region `[0, d]`
    have hcont : Filter.Tendsto (fun d : ℝ => Real.exp (psi + psi * d / (1 - d))) (nhds 0)
        (nhds (Real.exp (psi + psi * 0 / (1 - 0)))) := by
      refine ContinuousAt.tendsto (Real.continuous_exp.continuousAt.comp ?_)
      refine continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    simp only [mul_zero, zero_div, add_zero] at hcont
    have h1 := hcont.eventually (gt_mem_nhds (by linarith : Real.exp psi < Real.exp psi + ε))
    have h2 : ∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi 0), d ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT one_pos
    obtain ⟨d, hd, hdε⟩ := (h2.and (h1.filter_mono nhdsWithin_le_nhds)).exists
    have hd1 : 0 < 1 - d := by linarith [hd.2]
    have hd0 := hd.1
    set K := psi / (d * (1 - d)) with hK
    have hK0 : 0 < K := by positivity
    set a := psi + psi * d / (1 - d) with ha
    set v : ℝ → ℝ := fun q => a - K * (Set.Icc 0 d).indicator (fun _ => (1 : ℝ)) q with hv
    have hvm : Measurable v :=
      measurable_const.sub ((measurable_const.indicator measurableSet_Icc).const_mul K)
    have hle : ∀ q, v q ≤ a := fun q => by
      have : 0 ≤ (Set.Icc 0 d).indicator (fun _ => (1 : ℝ)) q :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have := mul_nonneg hK0.le this
      simp only [hv]; linarith
    have hge : ∀ q, a - K ≤ v q := fun q => by
      have : (Set.Icc 0 d).indicator (fun _ => (1 : ℝ)) q ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => zero_le_one) _
      have := mul_le_mul_of_nonneg_left this hK0.le
      simp only [hv]; linarith
    have hb : ∀ q, |v q| ≤ |a - K| + |a| := fun q => by
      rw [abs_le]
      constructor
      · linarith [hge q, neg_abs_le (a - K), abs_nonneg a]
      · linarith [hle q, le_abs_self a, abs_nonneg (a - K)]
    have hbh : ∀ q, |logUtility.h (v q)| ≤ Real.exp a + 1 := fun q => by
      change |Real.exp (v q) - 1| ≤ _
      have h3 := Real.exp_le_exp.2 (hle q)
      have h4 := Real.exp_pos (v q)
      rw [abs_le]; constructor <;> linarith
    have hhm : Measurable fun q => logUtility.h (v q) := (Real.measurable_exp.comp hvm).sub_const 1
    have i0 := Densities.bounded_mul_int hvm hb mirrleesExample.f0_int
    have i1 := Densities.bounded_mul_int hvm hb mirrleesExample.f1_int
    have ih := Densities.bounded_mul_int hhm hbh mirrleesExample.f1_int
    have hind : ∀ f : ℝ → ℝ, Integrable f mirrleesExample.m →
        ∫ q, v q * f q ∂mirrleesExample.m = a * ∫ q, f q ∂mirrleesExample.m -
          K * ∫ q in Set.Icc 0 d, f q := by
      intro f hf
      have e1 : (fun q => v q * f q) = fun q => a * f q - K * (Set.Icc 0 d).indicator f q := by
        funext q
        by_cases h : q ∈ Set.Icc 0 d <;> simp [hv, h]; ring
      have e2 : ∫ q, (Set.Icc 0 d).indicator f q ∂mirrleesExample.m = ∫ q in Set.Icc 0 d, f q := by
        change ∫ q in Set.Icc 0 1, (Set.Icc 0 d).indicator f q = _
        rw [setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc_right hd.2.le)]
      rw [e1, integral_sub (hf.const_mul a) ((hf.indicator measurableSet_Icc).const_mul K),
        integral_const_mul, integral_const_mul, e2]
    have p0 : ∫ q in Set.Icc 0 d, mirrleesExample.f0 q = d := by
      change ∫ q in Set.Icc 0 d, (1 : ℝ) = d
      simp [hd0.le]
    have p1 : ∫ q in Set.Icc 0 d, mirrleesExample.f1 q = d ^ 2 := by
      change ∫ q in Set.Icc 0 d, 2 * q = d ^ 2
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd0.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => q ^ 2)
          (fun q _ => by simpa using hasDerivAt_pow 2 q)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have m0 := hind _ mirrleesExample.f0_int
    have m1 := hind _ mirrleesExample.f1_int
    rw [mirrleesExample.f0_mass, p0] at m0
    rw [mirrleesExample.f1_mass, p1] at m1
    have k1 : a * 1 - K * d ^ 2 = psi := by
      rw [ha, hK]; field_simp; ring
    have k2 : K * d - K * d ^ 2 = psi := by rw [hK]; field_simp
    refine ⟨v, ⟨hvm, Filter.Eventually.of_forall fun _ => Set.mem_univ _, i0, i1, ih, ?_, ?_⟩, ?_⟩
    · rw [m0, m1]; linarith
    · rw [m1, k1, sub_self]
    · have h3 : ∫ q, logUtility.h (v q) * mirrleesExample.f1 q ∂mirrleesExample.m ≤
          ∫ q, logUtility.h a * mirrleesExample.f1 q ∂mirrleesExample.m := by
        refine integral_mono_ae ih (mirrleesExample.f1_int.const_mul _) ?_
        filter_upwards [mirrleesExample.f1_pos] with q hq
        refine mul_le_mul_of_nonneg_right ?_ hq.le
        change Real.exp (v q) - 1 ≤ Real.exp a - 1
        linarith [Real.exp_le_exp.2 (hle q)]
      rw [integral_const_mul, mirrleesExample.f1_mass, mul_one] at h3
      refine lt_of_le_of_lt h3 ?_
      change Real.exp a - 1 < Real.exp psi - 1 + ε
      linarith
  refine ⟨hup, hlow, ?_⟩
  rintro ⟨v, hv, hopt⟩
  obtain ⟨w, hw, hlt⟩ := hup _ (sub_pos.2 (hlow v hv))
  have := hopt w hw
  linarith

/-! ### Remark 2: output equal to effort plus noise -/

/-- **Remark 2** (Laffont-Martimort, p. 195). If output is `e + ε` and `ε` has the distribution
function `G` with density `g`, then `F(q|e) = G(q - e)`, and convexity in effort on `[0, ē]` at
every output makes the density `g` nondecreasing. -/
theorem claim_5_noise_ccdf {G g : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (g x) x) {top : ℝ}
    (htop : 0 < top) (hF : ∀ q, ConvexOn ℝ (Set.Icc 0 top) fun e => G (q - e)) : Monotone g := by
  -- on every interval shorter than `ē`
  have hstep : ∀ x y : ℝ, x ≤ y → y - x < top / 2 → g x ≤ g y := by
    intro x y hxy hlt
    have hd : ∀ e, HasDerivAt (fun e => G (y + top / 4 - e)) (-g (y + top / 4 - e)) e := fun e => by
      have h1 : HasDerivAt (fun e : ℝ => y + top / 4 - e) (-1) e := by
        simpa using (hasDerivAt_id' e).const_sub (y + top / 4)
      exact ((hG (y + top / 4 - e)).comp e h1).congr_deriv (by ring)
    have hmono := (hF (y + top / 4)).monotoneOn_deriv fun e _ => (hd e).differentiableAt
    have h2 := hmono (a := top / 4) (b := y + top / 4 - x) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    rw [(hd _).deriv, (hd _).deriv] at h2
    have e1 : y + top / 4 - top / 4 = y := by ring
    have e2 : y + top / 4 - (y + top / 4 - x) = x := by ring
    rw [e1, e2] at h2; linarith
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (top / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by have := sub_nonneg.2 hxy; positivity) hn
  rw [div_lt_iff₀ (by linarith)] at hn
  have hd0 : 0 ≤ (y - x) / n := div_nonneg (sub_nonneg.2 hxy) hn0.le
  have hdlt : (y - x) / n < top / 2 := by rw [div_lt_iff₀ hn0]; linarith
  have hk : ∀ k : ℕ, g x ≤ g (x + k * ((y - x) / n)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (hstep _ _ ?_ ?_) <;> push_cast <;> linarith
  have := hk n
  rwa [mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at this

/-- **Remark 2, continued.** No noise distribution on the whole line satisfies CCDF: if `G` is
nondecreasing, bounded above and not constant, `F(q|e) = G(q - e)` is not convex in effort on
`[0, ē]` at every output. The assumption that the remark calls stringent cannot be met. -/
theorem claim_5_noise_impossible {G : ℝ → ℝ} (hG : Monotone G) {B : ℝ} (hB : ∀ x, G x ≤ B)
    (hne : ∃ x y, G x ≠ G y) {top : ℝ} (htop : 0 < top) :
    ¬ ∀ q, ConvexOn ℝ (Set.Icc 0 top) fun e => G (q - e) := by
  intro hF
  set d := top / 2 with hd
  have hd0 : 0 < d := half_pos htop
  have hinc : ∀ q, G q - G (q - d) ≤ G (q + d) - G q := by
    intro q
    have h := (hF (q + d)).2 (x := 0) (y := top) ⟨le_rfl, htop.le⟩ ⟨htop.le, le_rfl⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e1 : q + d - (1 / 2 * 0 + 1 / 2 * top) = q := by rw [hd]; ring
    have e2 : q + d - 0 = q + d := by ring
    have e3 : q + d - top = q - d := by rw [hd]; ring
    rw [e1, e2, e3] at h; linarith
  -- some increment is positive
  obtain ⟨q, hq⟩ : ∃ q, G (q - d) < G q := by
    by_contra hcon
    push Not at hcon
    have hper : ∀ (n : ℕ) q, G q ≤ G (q - n * d) := by
      intro n
      induction n with
      | zero => intro q; simp
      | succ n ih =>
        intro q
        refine (ih q).trans ((hcon _).trans (le_of_eq (congrArg G ?_)))
        push_cast; ring
    obtain ⟨x, y, hxy⟩ := hne
    have hall : ∀ x y, G y ≤ G x := fun x y => by
      obtain ⟨n, hn⟩ := exists_nat_ge ((y - x) / d)
      rw [div_le_iff₀ hd0] at hn
      exact (hper n y).trans (hG (by linarith))
    exact hxy (le_antisymm (hall _ _) (hall _ _))
  have hgrow : ∀ n : ℕ, G q - G (q - d) ≤ G (q + (n + 1 : ℕ) * d) - G (q + n * d) ∧
      G q + n * (G q - G (q - d)) ≤ G (q + n * d) := by
    intro n
    induction n with
    | zero => refine ⟨?_, by simp⟩; simpa using hinc q
    | succ n ih =>
      have h1 := hinc (q + (n + 1 : ℕ) * d)
      have e1 : q + (n + 1 : ℕ) * d - d = q + n * d := by push_cast; ring
      have e2 : q + (n + 1 : ℕ) * d + d = q + (n + 1 + 1 : ℕ) * d := by push_cast; ring
      rw [e1, e2] at h1
      refine ⟨ih.1.trans h1, ?_⟩
      have := ih.2
      have := ih.1
      push_cast at *; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - G q) / (G q - G (q - d)))
  rw [div_lt_iff₀ (sub_pos.2 hq)] at hn
  linarith [(hgrow n).2, hB (q + n * d)]

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two tasks

Laffont and Martimort, Section 5.3 (pp. 196-216): the model. The agent performs two tasks, with an
effort in `{0, 1}` on each and independent outcomes; success on task `i` has probability `π₀^i`
without and `π₁^i` with effort. The disutility is `0`, `ψ₁` and `ψ₂` for no, one and two efforts.

* `TwoTasks`: the general (asymmetric) technology, as an effort table with four efforts and four
  outcomes; `SymTasks`: the symmetric case of pp. 197-208.
* `TwoTasks.feasible_iff`: the constraints (5.57)-(5.60); `SymTasks.feasible_sym_iff`: the
  constraints (5.39)-(5.44) on a contract that treats the tasks alike.
* `SymTasks.second_best_choice`, `SymTasks.first_best_choice`: the efforts that the principal
  chooses, as a function of the benefit `Δπ ΔS` and of the least costs of one and two efforts.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- Two tasks with binary efforts and independent outcomes (pp. 196-197 and 209): `a1`, `a2` are the
probabilities `π₀¹`, `π₀²` of success without effort and `b1`, `b2` the probabilities `π₁¹`, `π₁²`
with effort. -/
structure TwoTasks where
  /-- The probability of success on task 1 without effort. -/
  a1 : ℝ
  /-- The probability of success on task 1 with effort. -/
  b1 : ℝ
  /-- The probability of success on task 2 without effort. -/
  a2 : ℝ
  /-- The probability of success on task 2 with effort. -/
  b2 : ℝ
  /-- The disutility of one effort. -/
  psi1 : ℝ
  /-- The disutility of two efforts. -/
  psi2 : ℝ
  a1_nonneg : 0 ≤ a1
  a1_lt : a1 < b1
  b1_lt : b1 < 1
  a2_nonneg : 0 ≤ a2
  a2_lt : a2 < b2
  b2_lt : b2 < 1
  psi1_pos : 0 < psi1
  psi_lt : psi1 < psi2

namespace TwoTasks

variable (T : TwoTasks)

/-- The probability of success on task 1 given the effort on it. -/
def s1 (e : Bool) : ℝ := if e then T.b1 else T.a1

/-- The probability of success on task 2 given the effort on it. -/
def s2 (e : Bool) : ℝ := if e then T.b2 else T.a2

theorem s1_mem (e : Bool) : 0 ≤ T.s1 e ∧ T.s1 e < 1 := by
  have h1 := T.a1_nonneg
  have h2 := T.a1_lt
  have h3 := T.b1_lt
  cases e <;> simp only [s1, Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> linarith

theorem s2_mem (e : Bool) : 0 ≤ T.s2 e ∧ T.s2 e < 1 := by
  have h1 := T.a2_nonneg
  have h2 := T.a2_lt
  have h3 := T.b2_lt
  cases e <;> simp only [s2, Bool.false_eq_true, ite_true, ite_false] <;> constructor <;> linarith

/-- The model as an effort table: the efforts and the outcomes are pairs, one entry per task. -/
def table : EffortTable (Bool × Bool) (Bool × Bool) where
  p := fun e o =>
    (if o.1 then T.s1 e.1 else 1 - T.s1 e.1) * (if o.2 then T.s2 e.2 else 1 - T.s2 e.2)
  psi := fun e => if e.1 && e.2 then T.psi2 else if e.1 || e.2 then T.psi1 else 0
  p_nonneg := fun e o => by
    have h1 := T.s1_mem e.1
    have h2 := T.s2_mem e.2
    refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
  p_sum := fun e => by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring

@[simp] theorem psi_tt : T.table.psi (true, true) = T.psi2 := rfl
@[simp] theorem psi_tf : T.table.psi (true, false) = T.psi1 := rfl
@[simp] theorem psi_ft : T.table.psi (false, true) = T.psi1 := rfl
@[simp] theorem psi_ff : T.table.psi (false, false) = 0 := rfl

/-- The expectation of a payment under an effort pair. -/
theorem mean_eq (e : Bool × Bool) (x : Bool × Bool → ℝ) :
    T.table.mean e x = T.s1 e.1 * T.s2 e.2 * x (true, true) +
      T.s1 e.1 * (1 - T.s2 e.2) * x (true, false) +
      (1 - T.s1 e.1) * T.s2 e.2 * x (false, true) +
      (1 - T.s1 e.1) * (1 - T.s2 e.2) * x (false, false) := by
  simp only [EffortTable.mean, table, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false]
  ring

theorem b1_pos : 0 < T.b1 := T.a1_nonneg.trans_lt T.a1_lt
theorem b2_pos : 0 < T.b2 := T.a2_nonneg.trans_lt T.a2_lt
theorem psi2_pos : 0 < T.psi2 := T.psi1_pos.trans T.psi_lt

theorem p_tt_pos (o : Bool × Bool) : 0 < T.table.p (true, true) o := by
  have h1 := T.b1_pos
  have h2 := T.b2_pos
  have h3 := T.b1_lt
  have h4 := T.b2_lt
  refine mul_pos ?_ ?_ <;> simp only [s1, s2, ite_true] <;> split_ifs <;> linarith

variable {T} {U : Utility} {U0 : ℝ}

/-- **Equations (5.57)-(5.60)** (Laffont-Martimort, p. 209): a profile of utility levels induces
effort on both tasks if and only if the two local incentive constraints, the global one and the
participation constraint hold. -/
theorem feasible_iff {v : Bool × Bool → ℝ} :
    T.table.LevelFeasible U U0 (true, true) v ↔ (∀ o, v o ∈ U.levels) ∧
      T.table.mean (false, true) v - T.psi1 ≤ T.table.mean (true, true) v - T.psi2 ∧
      T.table.mean (true, false) v - T.psi1 ≤ T.table.mean (true, true) v - T.psi2 ∧
      T.table.mean (false, false) v ≤ T.table.mean (true, true) v - T.psi2 ∧
      U0 ≤ T.table.mean (true, true) v - T.psi2 := by
  unfold EffortTable.LevelFeasible
  simp only [Prod.forall, Bool.forall_bool, psi_tt, psi_tf, psi_ft, psi_ff, sub_zero, le_refl]
  tauto

end TwoTasks

/-- The symmetric technology of pp. 197-208: `p0`, `p1` are `π₀`, `π₁`. -/
structure SymTasks where
  /-- The probability of success without effort. -/
  p0 : ℝ
  /-- The probability of success with effort. -/
  p1 : ℝ
  /-- The disutility of one effort. -/
  psi1 : ℝ
  /-- The disutility of two efforts. -/
  psi2 : ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt : p0 < p1
  p1_lt : p1 < 1
  psi1_pos : 0 < psi1
  psi_lt : psi1 < psi2

namespace SymTasks

variable (M : SymTasks)

/-- The symmetric model as a special case of the general one. -/
def two : TwoTasks where
  a1 := M.p0
  b1 := M.p1
  a2 := M.p0
  b2 := M.p1
  psi1 := M.psi1
  psi2 := M.psi2
  a1_nonneg := M.p0_nonneg
  a1_lt := M.p0_lt
  b1_lt := M.p1_lt
  a2_nonneg := M.p0_nonneg
  a2_lt := M.p0_lt
  b2_lt := M.p1_lt
  psi1_pos := M.psi1_pos
  psi_lt := M.psi_lt

/-- The four-outcome model. -/
abbrev table : EffortTable (Bool × Bool) (Bool × Bool) := M.two.table

/-- `Δπ = π₁ - π₀`. -/
def dp : ℝ := M.p1 - M.p0

theorem dp_pos : 0 < M.dp := sub_pos.2 M.p0_lt
theorem p1_pos : 0 < M.p1 := M.p0_nonneg.trans_lt M.p0_lt
theorem psi2_pos : 0 < M.psi2 := M.psi1_pos.trans M.psi_lt

/-- A contract that treats the tasks alike: `x` after two successes, `y` after one, `z` after
none. -/
def sym (x y z : ℝ) (o : Bool × Bool) : ℝ := if o.1 && o.2 then x else if o.1 || o.2 then y else z

@[simp] theorem sym_tt (x y z : ℝ) : sym x y z (true, true) = x := rfl
@[simp] theorem sym_tf (x y z : ℝ) : sym x y z (true, false) = y := rfl
@[simp] theorem sym_ft (x y z : ℝ) : sym x y z (false, true) = y := rfl
@[simp] theorem sym_ff (x y z : ℝ) : sym x y z (false, false) = z := rfl

variable {M} {U : Utility} {U0 : ℝ}

/-- **Equations (5.39)-(5.44)** (Laffont-Martimort, pp. 202-203) for a contract that treats the
tasks alike: the local constraint (5.42), the global constraint (5.43) and the participation
constraint (5.44) on `(ū, û, u̲)`. The coefficient of `u̲` in (5.40) is `(1 - π₁)²`. -/
theorem feasible_sym_iff {x y z : ℝ} :
    M.table.LevelFeasible U U0 (true, true) (sym x y z) ↔
      (x ∈ U.levels ∧ y ∈ U.levels ∧ z ∈ U.levels) ∧
      M.p1 * M.p0 * x + (M.p1 * (1 - M.p0) + M.p0 * (1 - M.p1)) * y +
          (1 - M.p1) * (1 - M.p0) * z - M.psi1 ≤
        M.p1 ^ 2 * x + 2 * M.p1 * (1 - M.p1) * y + (1 - M.p1) ^ 2 * z - M.psi2 ∧
      M.p0 ^ 2 * x + 2 * M.p0 * (1 - M.p0) * y + (1 - M.p0) ^ 2 * z ≤
        M.p1 ^ 2 * x + 2 * M.p1 * (1 - M.p1) * y + (1 - M.p1) ^ 2 * z - M.psi2 ∧
      U0 ≤ M.p1 ^ 2 * x + 2 * M.p1 * (1 - M.p1) * y + (1 - M.p1) ^ 2 * z - M.psi2 := by
  rw [TwoTasks.feasible_iff]
  simp only [TwoTasks.mean_eq, Prod.forall, Bool.forall_bool, sym_tt, sym_tf, sym_ft, sym_ff,
    TwoTasks.s1, TwoTasks.s2, two, ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7, h8⟩
    exact ⟨⟨h4, h2, h1⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨⟨⟨h3, h2⟩, h2, h1⟩, by linarith, by linarith, by linarith, by linarith⟩

/-- The principal's return: `S̄` for a success and `S̲` for a failure on each task. -/
def ret (S : Pair) (o : Bool × Bool) : ℝ := S.toFun o.1 + S.toFun o.2

/-- The expected return of an effort pair: `2 (π₀ S̄ + (1 - π₀) S̲)` and `Δπ ΔS` for each effort. -/
theorem mean_ret (S : Pair) (e : Bool × Bool) :
    M.table.mean e (ret S) = 2 * S.mean M.p0 +
      ((if e.1 then 1 else 0) + if e.2 then 1 else 0) * (M.dp * (S.hi - S.lo)) := by
  rw [TwoTasks.mean_eq]
  obtain ⟨e1, e2⟩ := e
  cases e1 <;> cases e2 <;>
    simp only [ret, Pair.toFun, TwoTasks.s1, TwoTasks.s2, two, Pair.mean, dp, ite_true,
      Bool.false_eq_true, ite_false] <;> ring

/-- **The second-best choice of efforts** (the regions of Figures 5.2, 5.4, 5.5 and 5.6). Let `K₂`
be the least cost of inducing both efforts, `K₁` that of inducing effort on one task, and let no
effort cost nothing. With `B = Δπ ΔS`: both efforts are optimal iff `B ≥ max(K₂/2, K₂ - K₁)`; one
effort is optimal iff `K₁ ≤ B ≤ K₂ - K₁`; none is optimal iff `B ≤ min(K₁, K₂/2)`. Hence one effort
is optimal for some benefit iff `2 K₁ ≤ K₂`. -/
theorem second_best_choice {t : Bool × Bool → Bool × Bool → ℝ} {K1 K2 : ℝ}
    (ht : ∀ e, M.table.IsCostMin U U0 e (t e))
    (h2 : M.table.mean (true, true) (t (true, true)) = K2)
    (h1 : M.table.mean (true, false) (t (true, false)) = K1)
    (h1' : M.table.mean (false, true) (t (false, true)) = K1)
    (h0 : M.table.mean (false, false) (t (false, false)) = 0) (S : Pair) :
    ((∃ s, M.table.IsSecondBest U U0 (ret S) (true, true) s) ↔
        max (K2 / 2) (K2 - K1) ≤ M.dp * (S.hi - S.lo)) ∧
      ((∃ s, M.table.IsSecondBest U U0 (ret S) (true, false) s) ↔
        K1 ≤ M.dp * (S.hi - S.lo) ∧ M.dp * (S.hi - S.lo) ≤ K2 - K1) ∧
      ((∃ s, M.table.IsSecondBest U U0 (ret S) (false, false) s) ↔
        M.dp * (S.hi - S.lo) ≤ min K1 (K2 / 2)) := by
  have hiff := fun k => EffortTable.secondBest_iff (fun e _ => ht e) (ret S) k
  have hf : ∀ e, (∃ s, M.table.Induces U U0 e s) := fun e => ⟨_, (ht e).1⟩
  simp only [hf, true_and, forall_const] at hiff
  simp only [hiff, mean_ret, Prod.forall, Bool.forall_bool, h2, h1, h1', h0, ite_true,
    Bool.false_eq_true, ite_false, max_le_iff, le_min_iff]
  set B := M.dp * (S.hi - S.lo)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The first-best choice of efforts** (Figures 5.1, 5.3, 5.5 and 5.6), with the costs
`C₂^FB = h(ψ₂)` and `C₁^FB = h(ψ₁)`. -/
theorem first_best_choice (hn : U.Normalized) (l1 : M.psi1 ∈ U.levels) (l2 : M.psi2 ∈ U.levels)
    (S : Pair) :
    ((∃ s, M.table.IsFirstBest U 0 (ret S) (true, true) s) ↔
        max (U.h M.psi2 / 2) (U.h M.psi2 - U.h M.psi1) ≤ M.dp * (S.hi - S.lo)) ∧
      ((∃ s, M.table.IsFirstBest U 0 (ret S) (true, false) s) ↔
        U.h M.psi1 ≤ M.dp * (S.hi - S.lo) ∧
          M.dp * (S.hi - S.lo) ≤ U.h M.psi2 - U.h M.psi1) ∧
      ((∃ s, M.table.IsFirstBest U 0 (ret S) (false, false) s) ↔
        M.dp * (S.hi - S.lo) ≤ min (U.h M.psi1) (U.h M.psi2 / 2)) := by
  have e2 : M.table.psi (true, true) = M.psi2 := rfl
  have e1 : M.table.psi (true, false) = M.psi1 := rfl
  have e1' : M.table.psi (false, true) = M.psi1 := rfl
  have e0 : M.table.psi (false, false) = 0 := rfl
  have hl : ∀ k, (0 : ℝ) + M.table.psi k ∈ U.levels := by
    rintro ⟨k1, k2⟩
    cases k1 <;> cases k2
    · rw [e0, zero_add]; exact hn.zero_level
    · rw [e1', zero_add]; exact l1
    · rw [e1, zero_add]; exact l1
    · rw [e2, zero_add]; exact l2
  have hiff := fun k => EffortTable.firstBest_iff hl (ret S) k
  simp only [hiff, mean_ret, Prod.forall, Bool.forall_bool, e2, e1, e1', e0, zero_add, hn.h_zero,
    ite_true, Bool.false_eq_true, ite_false, max_le_iff, le_min_iff]
  set B := M.dp * (S.hi - S.lo)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end SymTasks

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two tasks with a risk-neutral agent protected by limited liability

Laffont and Martimort, Section 5.3.2 (pp. 197-201). Payments are nonnegative. The least costs and
the optimal contracts are found among **all** contracts on the four outcomes.

* `SymTasks.costTwo_isCostMin`: paying only after two successes is optimal for two efforts, at the
  cost of p. 199; it is the only optimal contract when `π₀ > 0`; `SymTasks.costOne_isCostMin`.
* `SymTasks.equation_5_30`, `equation_5_31_5_33`, `equation_5_36`.
* `SymTasks.proposition_5_4` with (5.37) and (5.38): the second-best incremental cost of the second
  task exceeds the first-best one iff `π₀ ψ₂ ≥ (π₁ + π₀) ψ₁`, that is iff the local incentive
  constraint is the binding one.
* `SymTasks.figure_5_2`, `figure_5_2_printed_false`: the range of benefits for which one effort is
  optimal is empty when `ψ₂ < 3 ψ₁`.
* `SymTasks.claim_5_complements_ll`: the case of complements.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The risk-neutral agent who must receive nonnegative payments (5.12)-(5.13). -/
abbrev llAgent : Utility := limitedLiability 0

theorem ll_mem {x : ℝ} : x ∈ llAgent.levels ↔ 0 ≤ x := by
  constructor
  · intro h
    have h2 : -(0 : ℝ) ≤ x := h.2
    simpa using h2
  · exact fun h => ⟨Set.mem_univ _, (by rw [neg_zero]; exact h : -(0 : ℝ) ≤ x)⟩

theorem ll_normalized : llAgent.Normalized := ⟨ll_mem.2 le_rfl, rfl⟩

theorem ll_induces_iff {κ ι : Type*} [Fintype ι] {E : EffortTable κ ι} {U0 : ℝ} {k : κ}
    {t : ι → ℝ} : E.Induces llAgent U0 k t ↔ E.LevelFeasible llAgent U0 k t := Iff.rfl

namespace SymTasks

variable {M : SymTasks} {U0 : ℝ}

/-- The second-best cost of two efforts, p. 199. -/
noncomputable def costTwo (M : SymTasks) : ℝ :=
  M.p1 / M.dp * max (M.psi2 - M.psi1) (M.p1 * M.psi2 / (M.p1 + M.p0))

/-- The second-best cost of one effort, p. 199. -/
noncomputable def costOne (M : SymTasks) : ℝ := M.p1 * M.psi1 / M.dp

/-- **Equations (5.31)-(5.33)** (Laffont-Martimort, pp. 198-199): a payment `x` after two successes,
and nothing otherwise, induces both efforts if and only if it satisfies the local and the global
constraint, that is (5.33). -/
theorem equation_5_31_5_33 {x : ℝ} : M.table.Induces llAgent 0 (true, true) (sym x 0 0) ↔
    1 / M.dp * max ((M.psi2 - M.psi1) / M.p1) (M.psi2 / (M.p1 + M.p0)) ≤ x := by
  have hd := M.dp_pos
  have h1 := M.p1_pos
  have h0 := M.p0_nonneg
  have h3 := M.psi2_pos
  rw [ll_induces_iff, feasible_sym_iff, ll_mem, ll_mem, one_div_mul_eq_div, div_le_iff₀ hd,
    max_le_iff, div_le_iff₀ h1, div_le_iff₀ (by linarith)]
  simp only [dp, le_refl, and_true]
  constructor
  · rintro ⟨-, a, b, -⟩; constructor <;> nlinarith
  · rintro ⟨a, b⟩
    have e1 : x * (M.p1 - M.p0) * (M.p1 + M.p0) = x * (M.p1 ^ 2 - M.p0 ^ 2) := by ring
    have hx : 0 ≤ x := by
      by_contra hcon
      have := mul_pos (sub_pos.2 M.p0_lt) (by linarith : 0 < M.p1 + M.p0)
      nlinarith [not_le.1 hcon]
    have := mul_nonneg hx (sq_nonneg M.p0)
    refine ⟨hx, ?_, ?_, ?_⟩ <;> nlinarith

/-- Shirking on a task costs the agent at most the fraction `Δπ/π₁` of the expected payment; the
three bounds hold with the loss of the payments after failures. -/
theorem shirk_bounds {t : Bool × Bool → ℝ} (ht : ∀ o, 0 ≤ t o) :
    M.p0 * M.table.mean (true, true) t + M.dp * (M.p1 * t (false, true) +
        (1 - M.p1) * t (false, false)) = M.p1 * M.table.mean (false, true) t ∧
      M.p0 * M.table.mean (true, true) t + M.dp * (M.p1 * t (true, false) +
        (1 - M.p1) * t (false, false)) = M.p1 * M.table.mean (true, false) t ∧
      M.p0 ^ 2 * M.table.mean (true, true) t + M.dp * (M.p0 * M.p1 * (t (true, false) +
        t (false, true)) + (M.p1 + M.p0 - 2 * M.p1 * M.p0) * t (false, false)) =
          M.p1 ^ 2 * M.table.mean (false, false) t ∧
      M.p0 * M.table.mean (true, false) t + M.dp * (M.p0 * t (false, true) +
        (1 - M.p0) * t (false, false)) = M.p1 * M.table.mean (false, false) t ∧
      0 ≤ M.p1 * t (false, true) + (1 - M.p1) * t (false, false) ∧
      0 ≤ M.p0 * M.p1 * (t (true, false) + t (false, true)) +
        (M.p1 + M.p0 - 2 * M.p1 * M.p0) * t (false, false) := by
  have h0 := M.p0_nonneg
  have h1 := M.p1_pos
  have h2 := M.p1_lt
  have h3 := M.p0_lt
  have k1 : 0 ≤ M.p1 * (1 - M.p0) := mul_nonneg h1.le (by linarith)
  have k2 : 0 ≤ M.p0 * (1 - M.p1) := mul_nonneg h0 (by linarith)
  simp only [TwoTasks.mean_eq, TwoTasks.s1, TwoTasks.s2, two, dp, ite_true, Bool.false_eq_true,
    ite_false]
  refine ⟨by ring, by ring, by ring, by ring, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg h1.le (ht _)) (mul_nonneg (by linarith) (ht _))
  · exact add_nonneg (mul_nonneg (mul_nonneg h0 h1.le) (add_nonneg (ht _) (ht _)))
      (mul_nonneg (by linarith) (ht _))

theorem costTwo_pos (M : SymTasks) : 0 < M.costTwo :=
  mul_pos (div_pos M.p1_pos M.dp_pos) (lt_of_lt_of_le (sub_pos.2 M.psi_lt) (le_max_left _ _))

/-- **The second-best cost of two efforts** (Laffont-Martimort, pp. 198-199). Among all contracts
with nonnegative payments on the four outcomes, that induce both efforts, the contract that pays
only after two successes is optimal, and its cost is
`C₂^SB = (π₁/Δπ) max(ψ₂ - ψ₁, π₁ ψ₂/(π₁ + π₀))`. If `π₀ > 0` it is the only optimal contract. -/
theorem costTwo_isCostMin (M : SymTasks) :
    let t := sym (M.costTwo / M.p1 ^ 2) 0 0
    M.table.IsCostMin llAgent 0 (true, true) t ∧ M.table.mean (true, true) t = M.costTwo ∧
      (0 < M.p0 → ∀ s, M.table.IsCostMin llAgent 0 (true, true) s → s = t) := by
  intro t
  have hd := M.dp_pos
  have h1 := M.p1_pos
  have h0 := M.p0_nonneg
  have hs : 0 < M.p1 + M.p0 := by linarith
  have hcost : M.table.mean (true, true) t = M.costTwo := by
    simp only [t, TwoTasks.mean_eq, sym_tt, sym_tf, sym_ft, sym_ff, TwoTasks.s1, TwoTasks.s2, two,
      ite_true]
    field_simp; ring
  have hfeas : M.table.Induces llAgent 0 (true, true) t := by
    refine equation_5_31_5_33.2 (le_of_eq ?_)
    have e1 : M.p1 * M.psi2 / (M.p1 + M.p0) = M.p1 * (M.psi2 / (M.p1 + M.p0)) := by ring
    have e2 : M.psi2 - M.psi1 = M.p1 * ((M.psi2 - M.psi1) / M.p1) := by field_simp
    have e3 : max (M.psi2 - M.psi1) (M.p1 * M.psi2 / (M.p1 + M.p0)) =
        M.p1 * max ((M.psi2 - M.psi1) / M.p1) (M.psi2 / (M.p1 + M.p0)) := by
      rw [mul_max_of_nonneg _ _ h1.le, e1, ← e2]
    rw [costTwo, e3]; field_simp
  -- the lower bound, with what is lost by paying after failures
  have hlow : ∀ s, M.table.Induces llAgent 0 (true, true) s →
      M.costTwo ≤ M.table.mean (true, true) s ∧ (0 < M.p0 →
        M.table.mean (true, true) s = M.costTwo →
          s (true, false) = 0 ∧ s (false, true) = 0 ∧ s (false, false) = 0) := by
    intro s hs'
    obtain ⟨hl, ic1, ic2, ic3, -⟩ := TwoTasks.feasible_iff.1 (ll_induces_iff.1 hs')
    have hn : ∀ o, 0 ≤ s o := fun o => ll_mem.1 (hl o)
    obtain ⟨b1, b2, b3, -, c1, c3⟩ := shirk_bounds (M := M) hn
    have c2 : 0 ≤ M.p1 * s (true, false) + (1 - M.p1) * s (false, false) :=
      add_nonneg (mul_nonneg h1.le (hn _)) (mul_nonneg (by linarith [M.p1_lt]) (hn _))
    change _ - M.psi1 ≤ _ - M.psi2 at ic1 ic2
    change _ ≤ _ - M.psi2 at ic3
    set E := M.table.mean (true, true) s
    have g1 := mul_le_mul_of_nonneg_left ic1 h1.le
    have g2 := mul_le_mul_of_nonneg_left ic2 h1.le
    have g3 := mul_le_mul_of_nonneg_left ic3 (sq_nonneg M.p1)
    have l1 := mul_nonneg hd.le c1
    have l2 := mul_nonneg hd.le c2
    have l3 := mul_nonneg hd.le c3
    have r1 : M.p1 * (M.psi2 - M.psi1) ≤ M.dp * E := by unfold dp at *; linarith
    have r3 : M.p1 ^ 2 * M.psi2 ≤ M.dp * (M.p1 + M.p0) * E := by unfold dp at *; linarith
    have hle : M.costTwo ≤ E := by
      rw [costTwo, div_mul_eq_mul_div, div_le_iff₀ hd, mul_max_of_nonneg _ _ h1.le]
      refine max_le (by linarith) ?_
      rw [mul_div_assoc', div_le_iff₀ hs]; linarith
    refine ⟨hle, fun hp0 heq => ?_⟩
    have hq : 0 < 1 - M.p1 := by linarith [M.p1_lt]
    rcases le_total (M.p1 * M.psi2 / (M.p1 + M.p0)) (M.psi2 - M.psi1) with hc | hc
    · have h5 : M.dp * E = M.p1 * (M.psi2 - M.psi1) := by
        rw [heq, costTwo, max_eq_left hc]; field_simp
      have z1 : M.dp * (M.p1 * s (false, true) + (1 - M.p1) * s (false, false)) = 0 := by
        refine le_antisymm ?_ l1; unfold dp at *; linarith
      have z2 : M.dp * (M.p1 * s (true, false) + (1 - M.p1) * s (false, false)) = 0 := by
        refine le_antisymm ?_ l2; unfold dp at *; linarith
      have z1 := (mul_eq_zero.1 z1).resolve_left hd.ne'
      have z2 := (mul_eq_zero.1 z2).resolve_left hd.ne'
      have n1 := mul_nonneg hq.le (hn (false, false))
      have n2 := mul_nonneg h1.le (hn (false, true))
      have n3 := mul_nonneg h1.le (hn (true, false))
      exact ⟨(mul_eq_zero.1 (by linarith : M.p1 * s (true, false) = 0)).resolve_left h1.ne',
        (mul_eq_zero.1 (by linarith : M.p1 * s (false, true) = 0)).resolve_left h1.ne',
        (mul_eq_zero.1 (by linarith : (1 - M.p1) * s (false, false) = 0)).resolve_left hq.ne'⟩
    · have h5 : M.dp * (M.p1 + M.p0) * E = M.p1 ^ 2 * M.psi2 := by
        rw [heq, costTwo, max_eq_right hc]; field_simp
      have z3 : M.dp * (M.p0 * M.p1 * (s (true, false) + s (false, true)) +
          (M.p1 + M.p0 - 2 * M.p1 * M.p0) * s (false, false)) = 0 := by
        refine le_antisymm ?_ l3; unfold dp at *; linarith
      have z3 := (mul_eq_zero.1 z3).resolve_left hd.ne'
      have k0 : 0 < M.p0 * M.p1 := mul_pos hp0 h1
      have k1 : 0 < M.p1 + M.p0 - 2 * M.p1 * M.p0 := by
        have := mul_pos hp0 hq
        have := mul_pos h1 (by linarith [M.p0_lt, M.p1_lt] : 0 < 1 - M.p0)
        linarith
      have n1 := mul_nonneg k1.le (hn (false, false))
      have n2 := mul_nonneg k0.le (hn (false, true))
      have n3 := mul_nonneg k0.le (hn (true, false))
      exact ⟨(mul_eq_zero.1 (by linarith : M.p0 * M.p1 * s (true, false) = 0)).resolve_left k0.ne',
        (mul_eq_zero.1 (by linarith : M.p0 * M.p1 * s (false, true) = 0)).resolve_left k0.ne',
        (mul_eq_zero.1 (by linarith :
          (M.p1 + M.p0 - 2 * M.p1 * M.p0) * s (false, false) = 0)).resolve_left k1.ne'⟩
  refine ⟨⟨hfeas, fun s hs' => by rw [hcost]; exact (hlow s hs').1⟩, hcost, fun hp0 s hs' => ?_⟩
  have h2 : M.table.mean (true, true) s = M.costTwo :=
    le_antisymm (hcost ▸ hs'.2 t hfeas) (hlow s hs'.1).1
  obtain ⟨z1, z2, z3⟩ := (hlow s hs'.1).2 hp0 h2
  have h3 : s (true, true) = M.costTwo / M.p1 ^ 2 := by
    rw [TwoTasks.mean_eq, z1, z2, z3] at h2
    simp only [TwoTasks.s1, TwoTasks.s2, two, ite_true] at h2
    rw [eq_div_iff (by positivity)]; linarith
  funext o
  obtain ⟨o1, o2⟩ := o
  cases o1 <;> cases o2
  · exact z3
  · exact z2
  · exact z1
  · exact h3

/-- **The second-best cost of one effort** (p. 199): the payment `ψ₁/Δπ` after a success on the task
performed, and nothing otherwise, is optimal among all contracts that induce this effort alone. The
agent does not add the other effort. -/
theorem costOne_isCostMin (M : SymTasks) :
    (M.table.IsCostMin llAgent 0 (true, false) (fun o => if o.1 then M.psi1 / M.dp else 0) ∧
      M.table.mean (true, false) (fun o => if o.1 then M.psi1 / M.dp else 0) = M.costOne) ∧
    (M.table.IsCostMin llAgent 0 (false, true) (fun o => if o.2 then M.psi1 / M.dp else 0) ∧
      M.table.mean (false, true) (fun o => if o.2 then M.psi1 / M.dp else 0) = M.costOne) := by
  have hd := M.dp_pos
  have h1 := M.p1_pos
  have h0 := M.p0_nonneg
  have hx : 0 < M.psi1 / M.dp := div_pos M.psi1_pos hd
  have hxd : M.psi1 / M.dp * M.dp = M.psi1 := div_mul_cancel₀ _ hd.ne'
  have e2 : M.table.psi (true, true) = M.psi2 := rfl
  have e1 : M.table.psi (true, false) = M.psi1 := rfl
  have e1' : M.table.psi (false, true) = M.psi1 := rfl
  have e0 : M.table.psi (false, false) = 0 := rfl
  have hc : M.costOne = M.p1 * (M.psi1 / M.dp) := by unfold costOne; ring
  have hpl := M.psi_lt
  have hpp := M.psi1_pos
  have hp0 := mul_nonneg h0 hx.le
  have c1 : M.table.mean (true, false) (fun o => if o.1 then M.psi1 / M.dp else 0) = M.costOne := by
    rw [hc, TwoTasks.mean_eq]
    simp only [TwoTasks.s1, TwoTasks.s2, two, ite_true, Bool.false_eq_true, ite_false]; ring
  have c2 : M.table.mean (false, true) (fun o => if o.2 then M.psi1 / M.dp else 0) = M.costOne := by
    rw [hc, TwoTasks.mean_eq]
    simp only [TwoTasks.s1, TwoTasks.s2, two, ite_true, Bool.false_eq_true, ite_false]; ring
  have hlow : ∀ (e : Bool × Bool) (s : Bool × Bool → ℝ), (e = (true, false) ∨ e = (false, true)) →
      M.table.Induces llAgent 0 e s → M.costOne ≤ M.table.mean e s := by
    intro e s he hs
    have hn : ∀ o, 0 ≤ s o := fun o => ll_mem.1 (hs.1 o)
    have h3 := hs.2.1 (false, false)
    change M.table.mean (false, false) s - _ ≤ M.table.mean e s - _ at h3
    have hb1 := (shirk_bounds (M := M) hn).2.2.2.1
    have hp : 0 ≤ 1 - M.p0 := by linarith [M.p0_lt, M.p1_lt]
    have key : M.p0 * M.table.mean e s ≤ M.p1 * M.table.mean (false, false) s := by
      rcases he with rfl | rfl
      · have := mul_nonneg hd.le (add_nonneg (mul_nonneg h0 (hn (false, true)))
          (mul_nonneg hp (hn (false, false))))
        linarith
      · have := mul_nonneg hd.le (add_nonneg (mul_nonneg h0 (hn (true, false)))
          (mul_nonneg hp (hn (false, false))))
        simp only [TwoTasks.mean_eq, TwoTasks.s1, TwoTasks.s2, two, dp, ite_true,
          Bool.false_eq_true, ite_false] at this ⊢
        linarith
    have he1 : M.table.psi e = M.psi1 := by rcases he with rfl | rfl <;> rfl
    rw [e0, he1, sub_zero] at h3
    have := mul_le_mul_of_nonneg_left h3 h1.le
    rw [costOne, div_le_iff₀ hd]; unfold dp; linarith
  have hxd : M.psi1 / M.dp * (M.p1 - M.p0) = M.psi1 := hxd
  set x := M.psi1 / M.dp
  refine ⟨⟨⟨ll_induces_iff.2 ⟨fun o => ?_, fun k => ?_, ?_⟩,
      fun s hs => by rw [c1]; exact hlow _ s (Or.inl rfl) hs⟩, c1⟩,
    ⟨⟨ll_induces_iff.2 ⟨fun o => ?_, fun k => ?_, ?_⟩,
      fun s hs => by rw [c2]; exact hlow _ s (Or.inr rfl) hs⟩, c2⟩⟩
  · refine ll_mem.2 ?_; dsimp only; split_ifs <;> [exact hx.le; exact le_rfl]
  · rw [c1, hc, e1]
    obtain ⟨k1, k2⟩ := k
    cases k1 <;> cases k2 <;> simp only [TwoTasks.mean_eq, e0, e1, e1', e2, TwoTasks.s1,
      TwoTasks.s2, two, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  · rw [c1, hc, e1]; linarith
  · refine ll_mem.2 ?_; dsimp only; split_ifs <;> [exact hx.le; exact le_rfl]
  · rw [c2, hc, e1']
    obtain ⟨k1, k2⟩ := k
    cases k1 <;> cases k2 <;> simp only [TwoTasks.mean_eq, e0, e1, e1', e2, TwoTasks.s1,
      TwoTasks.s2, two, ite_true, Bool.false_eq_true, ite_false] <;> linarith
  · rw [c2, hc, e1']; linarith

/-- No effort costs nothing. -/
theorem costZero_isCostMin (M : SymTasks) :
    M.table.IsCostMin llAgent 0 (false, false) (fun _ => 0) ∧
      M.table.mean (false, false) (fun _ => 0) = 0 := by
  have h0 : M.table.mean (false, false) (fun _ => 0) = 0 := EffortTable.mean_const _ _
  refine ⟨⟨⟨fun _ => ll_mem.2 le_rfl, fun k => ?_, ?_⟩, fun s hs => ?_⟩, h0⟩
  · change M.table.mean k (fun _ => 0) - _ ≤ M.table.mean (false, false) (fun _ => 0) - 0
    rw [EffortTable.mean_const, EffortTable.mean_const]
    have h1 := M.psi1_pos
    have h2 := M.psi2_pos
    have : 0 ≤ M.table.psi k := by
      obtain ⟨k1, k2⟩ := k
      cases k1 <;> cases k2
      · exact le_rfl
      · exact h1.le
      · exact h1.le
      · exact h2.le
    linarith
  · change 0 ≤ M.table.mean (false, false) (fun _ => 0) - 0
    rw [h0, sub_zero]
  · rw [h0]
    have := EffortTable.mean_mono (E := M.table) (false, false) (x := fun _ => 0) (y := s)
      fun o => ll_mem.1 (hs.1 o)
    rwa [h0] at this

/-- **The second-best choice of efforts under limited liability** (Laffont-Martimort, pp. 199-200),
among all effort pairs and all contracts with nonnegative payments. -/
theorem ll_second_best (M : SymTasks) (S : Pair) :
    ((∃ s, M.table.IsSecondBest llAgent 0 (ret S) (true, true) s) ↔
        max (M.costTwo / 2) (M.costTwo - M.costOne) ≤ M.dp * (S.hi - S.lo)) ∧
      ((∃ s, M.table.IsSecondBest llAgent 0 (ret S) (true, false) s) ↔
        M.costOne ≤ M.dp * (S.hi - S.lo) ∧ M.dp * (S.hi - S.lo) ≤ M.costTwo - M.costOne) ∧
      ((∃ s, M.table.IsSecondBest llAgent 0 (ret S) (false, false) s) ↔
        M.dp * (S.hi - S.lo) ≤ min M.costOne (M.costTwo / 2)) := by
  obtain ⟨a1, a2, -⟩ := M.costTwo_isCostMin
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := M.costOne_isCostMin
  obtain ⟨c1, c2⟩ := M.costZero_isCostMin
  refine second_best_choice (t := fun e => if e = (true, true) then sym (M.costTwo / M.p1 ^ 2) 0 0
    else if e = (true, false) then fun o => if o.1 then M.psi1 / M.dp else 0
    else if e = (false, true) then fun o => if o.2 then M.psi1 / M.dp else 0 else fun _ => 0)
    ?_ ?_ ?_ ?_ ?_ S
  · rintro ⟨e1, e2⟩
    cases e1 <;> cases e2
    · simpa using c1
    · simpa using b3
    · simpa using b1
    · simpa using a1
  · simpa using a2
  · simpa using b2
  · simpa using b4
  · simpa using c2

/-- **Equation (5.30)** (Laffont-Martimort, p. 198): under complete information both efforts are
optimal if and only if `Δπ ΔS ≥ max(ψ₂/2, ψ₂ - ψ₁)`; and for substitutes the binding condition is
the comparison with one effort. -/
theorem equation_5_30 (M : SymTasks) (S : Pair) :
    ((∃ s, M.table.IsFirstBest llAgent 0 (ret S) (true, true) s) ↔
        max (M.psi2 / 2) (M.psi2 - M.psi1) ≤ M.dp * (S.hi - S.lo)) ∧
      ((∃ s, M.table.IsFirstBest llAgent 0 (ret S) (true, false) s) ↔
        M.psi1 ≤ M.dp * (S.hi - S.lo) ∧ M.dp * (S.hi - S.lo) ≤ M.psi2 - M.psi1) ∧
      (2 * M.psi1 < M.psi2 → M.psi2 / 2 < M.psi2 - M.psi1) := by
  have h := first_best_choice (M := M) ll_normalized (ll_mem.2 M.psi1_pos.le)
    (ll_mem.2 M.psi2_pos.le) S
  exact ⟨h.1, h.2.1, fun h => by linarith⟩

/-- **Equation (5.36)** (Laffont-Martimort, p. 200): the second-best cost of one effort exceeds the
first-best cost. The strict inequality needs `π₀ > 0`. -/
theorem equation_5_36 (M : SymTasks) : M.psi1 ≤ M.costOne ∧ (M.psi1 < M.costOne ↔ 0 < M.p0) := by
  have hd := M.dp_pos
  have h1 := M.psi1_pos
  have h0 := M.p0_nonneg
  rw [costOne, le_div_iff₀ hd, lt_div_iff₀ hd]
  unfold dp
  refine ⟨by nlinarith, fun h => ?_, fun h => by nlinarith⟩
  by_contra hcon
  have : M.p0 = 0 := le_antisymm (not_lt.1 hcon) h0
  rw [this] at h; linarith

/-- Which constraint determines the cost (p. 200): the local one iff `π₀ ψ₂ ≥ (π₁ + π₀) ψ₁`. -/
theorem costTwo_eq (M : SymTasks) :
    ((M.p1 + M.p0) * M.psi1 ≤ M.p0 * M.psi2 →
      M.costTwo = M.p1 * (M.psi2 - M.psi1) / M.dp) ∧
    (M.p0 * M.psi2 ≤ (M.p1 + M.p0) * M.psi1 →
      M.costTwo = M.p1 ^ 2 * M.psi2 / ((M.p1 + M.p0) * M.dp)) := by
  have hs : 0 < M.p1 + M.p0 := add_pos_of_pos_of_nonneg M.p1_pos M.p0_nonneg
  have hd := M.dp_pos
  constructor
  · intro h
    rw [costTwo, max_eq_left (by rw [div_le_iff₀ hs]; linarith)]; ring
  · intro h
    rw [costTwo, max_eq_right (by rw [le_div_iff₀ hs]; linarith)]; field_simp

/-- **Equation (5.37)** (Laffont-Martimort, p. 200): if the local constraint is the binding one, the
incremental cost of the second effort is `π₁ (ψ₂ - 2 ψ₁)/Δπ`, at least the first-best one. -/
theorem equation_5_37 (M : SymTasks) (h : (M.p1 + M.p0) * M.psi1 ≤ M.p0 * M.psi2) :
    M.costTwo - M.costOne = M.p1 / M.dp * (M.psi2 - 2 * M.psi1) ∧
      M.psi2 - M.psi1 ≤ M.costTwo - M.costOne := by
  have hd := M.dp_pos
  have e : M.costTwo - M.costOne = M.p1 / M.dp * (M.psi2 - 2 * M.psi1) := by
    rw [M.costTwo_eq.1 h, costOne]; ring
  refine ⟨e, ?_⟩
  rw [e, div_mul_eq_mul_div, le_div_iff₀ hd]
  unfold dp; linarith

/-- **Equation (5.38)** (Laffont-Martimort, p. 200): if the global constraint is the binding one,
the incremental cost of the second effort is below the first-best one. The strict inequality needs
`π₀ > 0`; for `π₀ = 0` the two are equal. -/
theorem equation_5_38 (M : SymTasks) (h : M.p0 * M.psi2 < (M.p1 + M.p0) * M.psi1) :
    M.costTwo - M.costOne =
        M.p1 * (M.p1 * M.psi2 - (M.p1 + M.p0) * M.psi1) / (M.dp * (M.p1 + M.p0)) ∧
      (M.costTwo - M.costOne < M.psi2 - M.psi1 ↔ 0 < M.p0) ∧
      (M.p0 = 0 → M.costTwo - M.costOne = M.psi2 - M.psi1) := by
  have hd := M.dp_pos
  have hs : 0 < M.p1 + M.p0 := add_pos_of_pos_of_nonneg M.p1_pos M.p0_nonneg
  have e : M.costTwo - M.costOne =
      M.p1 * (M.p1 * M.psi2 - (M.p1 + M.p0) * M.psi1) / (M.dp * (M.p1 + M.p0)) := by
    rw [M.costTwo_eq.2 h.le, costOne]; field_simp
  have e2 : (M.psi2 - M.psi1) - (M.costTwo - M.costOne) =
      M.p0 * ((M.p1 + M.p0) * M.psi1 - M.p0 * M.psi2) / (M.dp * (M.p1 + M.p0)) := by
    rw [e]; field_simp; unfold dp; ring
  refine ⟨e, ⟨fun h2 => ?_, fun h2 => ?_⟩, fun h2 => ?_⟩
  · by_contra hcon
    have h3 : M.p0 = 0 := le_antisymm (not_lt.1 hcon) M.p0_nonneg
    rw [h3, zero_mul, zero_div] at e2; linarith
  · have : 0 < M.p0 * ((M.p1 + M.p0) * M.psi1 - M.p0 * M.psi2) / (M.dp * (M.p1 + M.p0)) :=
      div_pos (mul_pos h2 (sub_pos.2 h)) (mul_pos hd hs)
    linarith
  · rw [h2, zero_mul, zero_div] at e2; linarith

/-- **Proposition 5.4** (Laffont-Martimort, p. 201). Let `π₀ > 0`. Under moral hazard and limited
liability the incremental cost of the second effort increases relative to the first best iff
`π₀ ψ₂ > (π₁ + π₀) ψ₁`, when only the local incentive constraints bind at the optimal contract, and
decreases iff `π₀ ψ₂ < (π₁ + π₀) ψ₁`, when only the global one binds. The first case needs tasks
that are more than substitutes, `ψ₂ > 2 ψ₁`. -/
theorem proposition_5_4 (M : SymTasks) (hp : 0 < M.p0) :
    (M.psi2 - M.psi1 < M.costTwo - M.costOne ↔ (M.p1 + M.p0) * M.psi1 < M.p0 * M.psi2) ∧
      (M.costTwo - M.costOne < M.psi2 - M.psi1 ↔ M.p0 * M.psi2 < (M.p1 + M.p0) * M.psi1) ∧
      ((M.p1 + M.p0) * M.psi1 < M.p0 * M.psi2 → 2 * M.psi1 < M.psi2) ∧
      let t := sym (M.costTwo / M.p1 ^ 2) 0 0
      (M.table.mean (true, false) t - M.psi1 = M.table.mean (true, true) t - M.psi2 ↔
          (M.p1 + M.p0) * M.psi1 ≤ M.p0 * M.psi2) ∧
        (M.table.mean (false, false) t = M.table.mean (true, true) t - M.psi2 ↔
          M.p0 * M.psi2 ≤ (M.p1 + M.p0) * M.psi1) := by
  have hd := M.dp_pos
  have h1 := M.p1_pos
  have hs : 0 < M.p1 + M.p0 := by linarith
  have key : ∀ h : (M.p1 + M.p0) * M.psi1 ≤ M.p0 * M.psi2,
      (M.costTwo - M.costOne) - (M.psi2 - M.psi1) =
        (M.p0 * M.psi2 - (M.p1 + M.p0) * M.psi1) / M.dp := fun h => by
    rw [(M.equation_5_37 h).1]; field_simp; unfold dp; ring
  have g1 : (M.p1 + M.p0) * M.psi1 < M.p0 * M.psi2 →
      M.psi2 - M.psi1 < M.costTwo - M.costOne := fun h => by
    have := key h.le
    have := div_pos (sub_pos.2 h) hd
    linarith
  have g2 : M.p0 * M.psi2 < (M.p1 + M.p0) * M.psi1 →
      M.costTwo - M.costOne < M.psi2 - M.psi1 := fun h => (M.equation_5_38 h).2.1.2 hp
  have g3 : (M.p1 + M.p0) * M.psi1 = M.p0 * M.psi2 →
      M.costTwo - M.costOne = M.psi2 - M.psi1 := fun h => by
    have := key h.le
    rw [h, sub_self, zero_div] at this; linarith
  refine ⟨⟨fun h => ?_, g1⟩, ⟨fun h => ?_, g2⟩, fun h => ?_, ?_⟩
  · rcases lt_trichotomy ((M.p1 + M.p0) * M.psi1) (M.p0 * M.psi2) with h2 | h2 | h2
    · exact h2
    · linarith [g3 h2]
    · linarith [g2 h2]
  · rcases lt_trichotomy ((M.p1 + M.p0) * M.psi1) (M.p0 * M.psi2) with h2 | h2 | h2
    · linarith [g1 h2]
    · linarith [g3 h2]
    · exact h2
  · have h2 := mul_lt_mul_of_pos_right M.p0_lt M.psi1_pos
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hp.le
    linarith
  · intro t
    have m1 : M.table.mean (true, true) t = M.costTwo := M.costTwo_isCostMin.2.1
    have m2 : M.table.mean (true, false) t = M.p0 / M.p1 * M.costTwo := by
      simp only [t, TwoTasks.mean_eq, sym_tt, sym_tf, sym_ft, sym_ff, TwoTasks.s1, TwoTasks.s2, two,
        ite_true, Bool.false_eq_true, ite_false]
      field_simp; ring
    have m3 : M.table.mean (false, false) t = (M.p0 / M.p1) ^ 2 * M.costTwo := by
      simp only [t, TwoTasks.mean_eq, sym_tt, sym_tf, sym_ft, sym_ff, TwoTasks.s1, TwoTasks.s2, two,
        Bool.false_eq_true, ite_false]
      field_simp; ring
    rw [m1, m2, m3]
    have q1 : M.p0 / M.p1 * M.costTwo - M.psi1 = M.costTwo - M.psi2 ↔
        M.costTwo = M.p1 * (M.psi2 - M.psi1) / M.dp := by
      rw [eq_div_iff hd.ne']; unfold dp
      constructor
      · intro h; field_simp at h; linarith
      · intro h; field_simp; linarith
    have q2 : (M.p0 / M.p1) ^ 2 * M.costTwo = M.costTwo - M.psi2 ↔
        M.costTwo = M.p1 ^ 2 * M.psi2 / ((M.p1 + M.p0) * M.dp) := by
      rw [eq_div_iff (mul_pos hs hd).ne']; unfold dp
      constructor
      · intro h; field_simp at h; linarith
      · intro h; field_simp; linarith
    have q3 : M.p1 * (M.psi2 - M.psi1) / M.dp = M.p1 ^ 2 * M.psi2 / ((M.p1 + M.p0) * M.dp) ↔
        (M.p1 + M.p0) * M.psi1 = M.p0 * M.psi2 := by
      rw [div_eq_div_iff hd.ne' (mul_pos hs hd).ne']
      constructor
      · intro h
        have h2 : M.p1 * M.dp * ((M.p1 + M.p0) * M.psi1) = M.p1 * M.dp * (M.p0 * M.psi2) := by
          linarith
        exact mul_left_cancel₀ (mul_pos h1 hd).ne' h2
      · intro h; linear_combination (-(M.p1 * M.dp)) * h
    rw [q1, q2]
    refine ⟨⟨fun h => ?_, M.costTwo_eq.1⟩, fun h => ?_, M.costTwo_eq.2⟩
    · by_contra hcon
      have h2 := M.costTwo_eq.2 (not_le.1 hcon).le
      exact hcon (q3.1 (h.symm.trans h2)).le
    · by_contra hcon
      have h2 := M.costTwo_eq.1 (not_le.1 hcon).le
      exact hcon (q3.1 (h2.symm.trans h)).ge

/-- **Figure 5.2** (p. 199): one effort is optimal for some benefit `Δπ ΔS` iff `2 C₁^SB ≤ C₂^SB`.
When the local constraint determines the cost, as the caption of the figure assumes, this holds iff
`3 ψ₁ ≤ ψ₂`; the condition of the caption does not imply it. -/
theorem figure_5_2 (M : SymTasks) (h : (M.p1 + M.p0) * M.psi1 ≤ M.p0 * M.psi2) :
    (∃ B, M.costOne ≤ B ∧ B ≤ M.costTwo - M.costOne) ↔ 3 * M.psi1 ≤ M.psi2 := by
  have hd := M.dp_pos
  have hq : 0 < M.p1 / M.dp := div_pos M.p1_pos hd
  have e1 : M.costOne = M.p1 / M.dp * M.psi1 := by unfold costOne; ring
  rw [(M.equation_5_37 h).1, e1]
  constructor
  · rintro ⟨B, a, b⟩
    have := le_of_mul_le_mul_left (a.trans b) hq
    linarith
  · intro h2
    exact ⟨_, le_rfl, mul_le_mul_of_nonneg_left (by linarith) hq.le⟩

/-- **The case of complements** (Laffont-Martimort, p. 201). If `ψ₂ < 2 ψ₁` the global constraint
determines the cost, `C₂^SB = π₁² ψ₂/((π₁ + π₀) Δπ)`, which exceeds `ψ₂` when `π₀ > 0`. One effort
is never strictly better than both or none. -/
theorem claim_5_complements_ll (M : SymTasks) (h : M.psi2 < 2 * M.psi1) :
    M.costTwo = M.p1 ^ 2 * M.psi2 / ((M.p1 + M.p0) * M.dp) ∧
      (M.psi2 < M.costTwo ↔ 0 < M.p0) ∧ M.costTwo < 2 * M.costOne ∧
      ∀ S, (∃ s, M.table.IsSecondBest llAgent 0 (ret S) (true, true) s) ∨
        ∃ s, M.table.IsSecondBest llAgent 0 (ret S) (false, false) s := by
  have hd := M.dp_pos
  have h1 := M.p1_pos
  have h0 := M.p0_nonneg
  have hs : 0 < M.p1 + M.p0 := by linarith
  have hglob : M.p0 * M.psi2 ≤ (M.p1 + M.p0) * M.psi1 := by
    have h2 := mul_le_mul_of_nonneg_left h.le h0
    have h3 := mul_le_mul_of_nonneg_right M.p0_lt.le M.psi1_pos.le
    linarith
  have e := M.costTwo_eq.2 hglob
  have hsq : M.psi2 < M.costTwo ↔ 0 < M.p0 := by
    rw [e, lt_div_iff₀ (mul_pos hs hd)]
    have e2 : M.psi2 * ((M.p1 + M.p0) * M.dp) = M.p1 ^ 2 * M.psi2 - M.p0 ^ 2 * M.psi2 := by
      unfold dp; ring
    rw [e2]
    constructor
    · intro h3
      by_contra hcon
      have : M.p0 = 0 := le_antisymm (not_lt.1 hcon) h0
      rw [this] at h3; linarith
    · intro h3
      have := mul_pos (pow_pos h3 2) M.psi2_pos
      linarith
  have hlt : M.costTwo < 2 * M.costOne := by
    rw [e, costOne, div_lt_iff₀ (mul_pos hs hd)]
    have e3 : 2 * (M.p1 * M.psi1 / M.dp) * ((M.p1 + M.p0) * M.dp) =
        2 * M.p1 * M.psi1 * (M.p1 + M.p0) := by field_simp
    rw [e3]
    have a1 := mul_lt_mul_of_pos_left h (pow_pos h1 2)
    have a2 := mul_nonneg (mul_nonneg h1.le M.psi1_pos.le) h0
    linarith
  refine ⟨e, hsq, hlt, fun S => ?_⟩
  obtain ⟨c1, -, c3⟩ := M.ll_second_best S
  rcases le_total (M.costTwo / 2) (M.dp * (S.hi - S.lo)) with h4 | h4
  · exact Or.inl (c1.2 (max_le h4 (by linarith)))
  · exact Or.inr (c3.2 (le_min (by linarith) h4))

end SymTasks

/-- The numbers of `figure_5_2_printed_false`: `π₀ = 1/2`, `π₁ = 3/4`, `ψ₁ = 1`, `ψ₂ = 13/5`. -/
noncomputable def figureExample : SymTasks where
  p0 := 1 / 2
  p1 := 3 / 4
  psi1 := 1
  psi2 := 13 / 5
  p0_nonneg := by norm_num
  p0_lt := by norm_num
  p1_lt := by norm_num
  psi1_pos := by norm_num
  psi_lt := by norm_num

/-- **Figure 5.2 is wrong as drawn**: its order of the thresholds,
`C₁^SB ≤ C₂^FB - C₁^FB ≤ C₂^SB - C₁^SB`, and its intermediate region with one effort, do not follow
from the condition `π₀ ψ₂/(π₁ + π₀) ≥ ψ₁` of its caption. For `π₀ = 1/2`, `π₁ = 3/4`, `ψ₁ = 1`,
`ψ₂ = 13/5` the condition holds, but no benefit makes one effort optimal. -/
theorem figure_5_2_printed_false :
    let M := figureExample
    M.psi1 ≤ M.p0 * M.psi2 / (M.p1 + M.p0) ∧ 2 * M.psi1 < M.psi2 ∧
      M.psi2 - M.psi1 < M.costOne ∧
      ∀ S, ¬ ∃ s, M.table.IsSecondBest llAgent 0 (SymTasks.ret S) (true, false) s := by
  intro M
  have h : (M.p1 + M.p0) * M.psi1 ≤ M.p0 * M.psi2 := by simp only [M, figureExample]; norm_num
  refine ⟨by simp only [M, figureExample]; norm_num, by simp only [M, figureExample]; norm_num,
    by simp only [M, figureExample, SymTasks.costOne, SymTasks.dp]; norm_num, fun S hs => ?_⟩
  have h2 := (M.ll_second_best S).2.1.1 hs
  have h3 := (M.figure_5_2 h).1 ⟨_, h2⟩
  simp only [M, figureExample] at h3
  norm_num at h3

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two tasks with a risk-averse agent

Laffont and Martimort, Section 5.3.3 and 5.3.4, Appendices 5.1-5.3 (pp. 201-210 and 227-230): the
optimal contract that induces effort on both tasks, for the inverse utility `h(u) = u + r u²/2`.

* `TwoTasks.contract`: every profile of utility levels on the four outcomes is a constant, plus a
  multiple of the score of each task, plus a multiple of the product of the scores.
* `TwoTasks.contract_isLevelMin`: the sufficient conditions, with the multipliers written in terms
  of the coefficients of the scores; `TwoTasks.contract_cost`.
* `TwoTasks.proposition_5_7`: asymmetric substitutes, with (5.61) and (5.131)-(5.136).
* `SymTasks.proposition_5_5`: the three regimes and their exact boundaries;
  `SymTasks.equation_5_111_5_113`, `equation_5_118_5_120`, `equation_5_124`, `equation_5_126`.

The levels of utility must lie in the domain `u ≥ -1/r` on which `h` increases. The lowest one is
paid after two failures, so this is one condition on the parameters; the book does not state it.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

namespace TwoTasks

variable (T : TwoTasks)

/-- The score of the outcome of task 1: one minus the likelihood ratio of no effort to effort. -/
noncomputable def score1 (o : Bool) : ℝ :=
  if o then (T.b1 - T.a1) / T.b1 else -((T.b1 - T.a1) / (1 - T.b1))

/-- The score of the outcome of task 2. -/
noncomputable def score2 (o : Bool) : ℝ :=
  if o then (T.b2 - T.a2) / T.b2 else -((T.b2 - T.a2) / (1 - T.b2))

/-- The variance of the score of task 1, `(Δπ¹)²/(π₁¹ (1 - π₁¹))`: how informative the outcome of
this task is. -/
noncomputable def info1 : ℝ := (T.b1 - T.a1) ^ 2 / (T.b1 * (1 - T.b1))

/-- The variance of the score of task 2. -/
noncomputable def info2 : ℝ := (T.b2 - T.a2) ^ 2 / (T.b2 * (1 - T.b2))

/-- The profile of utility levels with mean `m` and coefficients `A1`, `A2`, `B` on the scores of
the two tasks and on their product. -/
noncomputable def contract (m A1 A2 B : ℝ) (o : Bool × Bool) : ℝ :=
  m + A1 * T.score1 o.1 + A2 * T.score2 o.2 + B * (T.score1 o.1 * T.score2 o.2)

variable {T}

theorem info1_pos : 0 < T.info1 :=
  div_pos (pow_pos (sub_pos.2 T.a1_lt) 2) (mul_pos T.b1_pos (sub_pos.2 T.b1_lt))

theorem info2_pos : 0 < T.info2 :=
  div_pos (pow_pos (sub_pos.2 T.a2_lt) 2) (mul_pos T.b2_pos (sub_pos.2 T.b2_lt))

theorem score1_facts : T.b1 * T.score1 true = T.b1 - T.a1 ∧
    (1 - T.b1) * T.score1 false = -(T.b1 - T.a1) ∧
    T.a1 * T.score1 true + (1 - T.a1) * T.score1 false = -T.info1 ∧
    T.b1 * T.score1 true ^ 2 + (1 - T.b1) * T.score1 false ^ 2 = T.info1 := by
  have h1 := T.b1_pos.ne'
  have h2 := (sub_pos.2 T.b1_lt).ne'
  simp only [score1, info1, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem score2_facts : T.b2 * T.score2 true = T.b2 - T.a2 ∧
    (1 - T.b2) * T.score2 false = -(T.b2 - T.a2) ∧
    T.a2 * T.score2 true + (1 - T.a2) * T.score2 false = -T.info2 ∧
    T.b2 * T.score2 true ^ 2 + (1 - T.b2) * T.score2 false ^ 2 = T.info2 := by
  have h1 := T.b2_pos.ne'
  have h2 := (sub_pos.2 T.b2_lt).ne'
  simp only [score2, info2, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The agent's expected utility levels from a contract under the four effort pairs. -/
theorem mean_contract (m A1 A2 B : ℝ) :
    T.table.mean (true, true) (T.contract m A1 A2 B) = m ∧
      T.table.mean (false, true) (T.contract m A1 A2 B) = m - A1 * T.info1 ∧
      T.table.mean (true, false) (T.contract m A1 A2 B) = m - A2 * T.info2 ∧
      T.table.mean (false, false) (T.contract m A1 A2 B) =
        m - A1 * T.info1 - A2 * T.info2 + B * (T.info1 * T.info2) := by
  have key : ∀ e : Bool × Bool, T.table.mean e (T.contract m A1 A2 B) =
      m + A1 * (T.s1 e.1 * T.score1 true + (1 - T.s1 e.1) * T.score1 false) +
        A2 * (T.s2 e.2 * T.score2 true + (1 - T.s2 e.2) * T.score2 false) +
        B * ((T.s1 e.1 * T.score1 true + (1 - T.s1 e.1) * T.score1 false) *
          (T.s2 e.2 * T.score2 true + (1 - T.s2 e.2) * T.score2 false)) := fun e => by
    rw [mean_eq]; simp only [contract]; ring
  obtain ⟨p1, p2, p3, -⟩ := T.score1_facts
  obtain ⟨q1, q2, q3, -⟩ := T.score2_facts
  have p4 : T.b1 * T.score1 true + (1 - T.b1) * T.score1 false = 0 := by rw [p1, p2]; ring
  have q4 : T.b2 * T.score2 true + (1 - T.b2) * T.score2 false = 0 := by rw [q1, q2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [key] <;>
    simp only [s1, s2, ite_true, Bool.false_eq_true, ite_false, p3, p4, q3, q4] <;> ring

/-- The covariance of a contract with any profile `w`, from the likelihood ratios. -/
theorem mean_contract_mul (m A1 A2 B : ℝ) (w : Bool × Bool → ℝ) :
    T.table.mean (true, true) (fun o => T.contract m A1 A2 B o * w o) =
      m * T.table.mean (true, true) w +
        A1 * (T.table.mean (true, true) w - T.table.mean (false, true) w) +
        A2 * (T.table.mean (true, true) w - T.table.mean (true, false) w) +
        B * (T.table.mean (true, true) w - T.table.mean (false, true) w -
          T.table.mean (true, false) w + T.table.mean (false, false) w) := by
  obtain ⟨p1, p2, -⟩ := T.score1_facts
  obtain ⟨q1, q2, -⟩ := T.score2_facts
  simp only [mean_eq, contract, s1, s2, ite_true, Bool.false_eq_true, ite_false]
  generalize T.score1 true = u at *
  generalize T.score1 false = u' at *
  generalize T.score2 true = z at *
  generalize T.score2 false = z' at *
  linear_combination
    (A1 * T.b2 * w (true, true) + A1 * (1 - T.b2) * w (true, false) +
      B * T.b2 * z * w (true, true) + B * (1 - T.b2) * z' * w (true, false)) * p1 +
    (A1 * T.b2 * w (false, true) + A1 * (1 - T.b2) * w (false, false) +
      B * T.b2 * z * w (false, true) + B * (1 - T.b2) * z' * w (false, false)) * p2 +
    (A2 * T.b1 * w (true, true) + A2 * (1 - T.b1) * w (false, true) +
      B * (T.b1 - T.a1) * w (true, true) - B * (T.b1 - T.a1) * w (false, true)) * q1 +
    (A2 * T.b1 * w (true, false) + A2 * (1 - T.b1) * w (false, false) +
      B * (T.b1 - T.a1) * w (true, false) - B * (T.b1 - T.a1) * w (false, false)) * q2

variable {r : ℝ} {hr : 0 < r}

/-- The cost of a contract is `h(m)` plus `r/2` times the variance of the utility levels, as in
(5.123). -/
theorem contract_cost (m A1 A2 B : ℝ) :
    T.table.mean (true, true) (fun o => (quadUtility r hr).h (T.contract m A1 A2 B o)) =
      m + r * m ^ 2 / 2 +
        r / 2 * (A1 ^ 2 * T.info1 + A2 ^ 2 * T.info2 + B ^ 2 * (T.info1 * T.info2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := T.mean_contract m A1 A2 B
  have h5 := T.mean_contract_mul m A1 A2 B (T.contract m A1 A2 B)
  rw [h1, h2, h3, h4] at h5
  have e : (fun o => (quadUtility r hr).h (T.contract m A1 A2 B o)) =
      fun o => T.contract m A1 A2 B o +
        r / 2 * (T.contract m A1 A2 B o * T.contract m A1 A2 B o) := by
    funext o; simp only [quadUtility]; ring
  rw [e, EffortTable.mean_add, EffortTable.mean_mul, h5, h1]; ring

/-- The lowest utility is the one after two failures. -/
theorem contract_lowest {m A1 A2 B : ℝ} (hB : B ≤ 0) (h1 : 0 ≤ A1 + B) (h2 : 0 ≤ A2 + B)
    (o : Bool × Bool) : T.contract m A1 A2 B (false, false) ≤ T.contract m A1 A2 B o := by
  have a1 : 0 < T.score1 true := by
    simp only [score1, ite_true]; exact div_pos (sub_pos.2 T.a1_lt) T.b1_pos
  have a2 : 0 < T.score2 true := by
    simp only [score2, ite_true]; exact div_pos (sub_pos.2 T.a2_lt) T.b2_pos
  have b1 : T.score1 false < 0 := by
    simp only [score1, Bool.false_eq_true, ite_false]
    exact neg_lt_zero.2 (div_pos (sub_pos.2 T.a1_lt) (sub_pos.2 T.b1_lt))
  have b2 : T.score2 false < 0 := by
    simp only [score2, Bool.false_eq_true, ite_false]
    exact neg_lt_zero.2 (div_pos (sub_pos.2 T.a2_lt) (sub_pos.2 T.b2_lt))
  have c1 : T.score1 true ≤ 1 := by
    simp only [score1, ite_true]
    rw [div_le_one T.b1_pos]; linarith [T.a1_nonneg]
  have k1 : 0 ≤ (T.score1 true - T.score1 false) * (A1 + B * T.score2 false) :=
    mul_nonneg (by linarith) (by nlinarith)
  have k2 : 0 ≤ (T.score2 true - T.score2 false) * (A2 + B * T.score1 false) :=
    mul_nonneg (by linarith) (by nlinarith)
  have k3 : 0 ≤ (T.score2 true - T.score2 false) * (A2 + B * T.score1 true) :=
    mul_nonneg (by linarith) (by nlinarith)
  obtain ⟨o1, o2⟩ := o
  cases o1 <;> cases o2 <;> simp only [contract] <;> linarith

/-- **The sufficient conditions** for problem `(P)` of p. 209. The multipliers of the local
constraints are `r (A1 + B)` and `r (A2 + B)`, that of the global constraint is `-r B` and that of
the participation constraint is `1 + r ψ₂`. A contract with nonnegative multipliers and
complementary slackness, whose lowest utility is in the domain of `h`, is the only solution, among
all contracts on the four outcomes. -/
theorem contract_isLevelMin {A1 A2 B : ℝ} (hB : B ≤ 0) (h1 : 0 ≤ A1 + B) (h2 : 0 ≤ A2 + B)
    (hl : -(1 / r) ≤ T.contract T.psi2 A1 A2 B (false, false))
    (l1 : T.psi2 - T.psi1 ≤ A1 * T.info1) (l2 : T.psi2 - T.psi1 ≤ A2 * T.info2)
    (lg : T.psi2 ≤ A1 * T.info1 + A2 * T.info2 - B * (T.info1 * T.info2))
    (s1 : (A1 + B) * (A1 * T.info1 - (T.psi2 - T.psi1)) = 0)
    (s2 : (A2 + B) * (A2 * T.info2 - (T.psi2 - T.psi1)) = 0)
    (sg : B * (A1 * T.info1 + A2 * T.info2 - B * (T.info1 * T.info2) - T.psi2) = 0) :
    T.table.IsLevelMin (quadUtility r hr) 0 (true, true) (T.contract T.psi2 A1 A2 B) ∧
      ∀ w, T.table.IsLevelMin (quadUtility r hr) 0 (true, true) w →
        w = T.contract T.psi2 A1 A2 B := by
  set v := T.contract T.psi2 A1 A2 B with hv
  obtain ⟨m1, m2, m3, m4⟩ := T.mean_contract T.psi2 A1 A2 B
  rw [← hv] at m1 m2 m3 m4
  have hfeas : T.table.LevelFeasible (quadUtility r hr) 0 (true, true) v := by
    refine feasible_iff.2 ⟨fun o => Set.mem_Ici.2 (hl.trans (contract_lowest hB h1 h2 o)),
      ?_, ?_, ?_, ?_⟩ <;> simp only [m1, m2, m3, m4] <;> linarith
  have hmin : T.table.IsLevelMin (quadUtility r hr) 0 (true, true) v := by
    refine ⟨hfeas, fun w hw => ?_⟩
    obtain ⟨-, i1, i2, i3, i4⟩ := feasible_iff.1 hw
    have e1 := T.mean_contract_mul T.psi2 A1 A2 B w
    have e2 := T.mean_contract_mul T.psi2 A1 A2 B v
    rw [← hv] at e1 e2
    rw [m1, m2, m3, m4] at e2
    have step : T.table.mean (true, true) (fun o => (quadUtility r hr).h (v o)) +
        ((T.table.mean (true, true) w - T.table.mean (true, true) v) +
          r * (T.table.mean (true, true) (fun o => v o * w o) -
            T.table.mean (true, true) (fun o => v o * v o))) ≤
        T.table.mean (true, true) (fun o => (quadUtility r hr).h (w o)) := by
      rw [← EffortTable.mean_sub, ← EffortTable.mean_sub, ← EffortTable.mean_mul,
        ← EffortTable.mean_add, ← EffortTable.mean_add]
      refine EffortTable.mean_mono _ fun o => ?_
      simp only [quadUtility]
      nlinarith [mul_nonneg hr.le (sq_nonneg (w o - v o))]
    rw [e1, e2, m1] at step
    have hp : 0 ≤ T.table.mean (true, true) w - T.psi2 := by linarith
    have t0 := mul_nonneg (mul_nonneg hr.le T.psi2_pos.le) hp
    have t1 := mul_nonneg (mul_nonneg hr.le h1) (sub_nonneg.2 i1)
    have t2 := mul_nonneg (mul_nonneg hr.le h2) (sub_nonneg.2 i2)
    have t3 := mul_nonneg (mul_nonneg hr.le (neg_nonneg.2 hB)) (sub_nonneg.2 i3)
    have s1' := congrArg (r * ·) s1
    have s2' := congrArg (r * ·) s2
    have sg' := congrArg (r * ·) sg
    simp only [mul_zero] at s1' s2' sg'
    linarith
  exact ⟨hmin, fun w hw => EffortTable.isLevelMin_unique (quadUtility_riskAverse hr) T.p_tt_pos
    hw hmin⟩

/-- **Proposition 5.7** with **(5.61)** (Laffont-Martimort, pp. 209-210 and Appendix 5.3). For
substitutes, `ψ₂ > 2 ψ₁`, and asymmetric tasks, the utility levels (5.133)-(5.136) are the only
solution; the two local incentive constraints and the participation constraint bind and the global
one is slack. In (5.134) the coefficient of task 2 is `-π₁²/Δπ²`. -/
theorem proposition_5_7 (hs : 2 * T.psi1 < T.psi2) {v : Bool × Bool → ℝ}
    (hv : v = fun o => T.psi2 + (T.psi2 - T.psi1) *
      ((if o.1 then (1 - T.b1) / (T.b1 - T.a1) else -(T.b1 / (T.b1 - T.a1))) +
        if o.2 then (1 - T.b2) / (T.b2 - T.a2) else -(T.b2 / (T.b2 - T.a2))))
    (hl : -(1 / r) ≤ v (false, false)) :
    T.table.IsLevelMin (quadUtility r hr) 0 (true, true) v ∧
      (∀ w, T.table.IsLevelMin (quadUtility r hr) 0 (true, true) w → w = v) ∧
      T.table.mean (true, true) (fun o => (quadUtility r hr).h (v o)) =
        T.psi2 + r * T.psi2 ^ 2 / 2 + r * (T.psi2 - T.psi1) ^ 2 / 2 *
          (T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2 + T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2) ∧
      T.table.mean (false, true) v - T.psi1 = T.table.mean (true, true) v - T.psi2 ∧
      T.table.mean (true, false) v - T.psi1 = T.table.mean (true, true) v - T.psi2 ∧
      T.table.mean (true, true) v = T.psi2 ∧
      T.table.mean (false, false) v < T.table.mean (true, true) v - T.psi2 := by
  have p1 := T.b1_pos.ne'
  have p2 := T.b2_pos.ne'
  have q1 := (sub_pos.2 T.b1_lt).ne'
  have q2 := (sub_pos.2 T.b2_lt).ne'
  have d1 := (sub_pos.2 T.a1_lt).ne'
  have d2 := (sub_pos.2 T.a2_lt).ne'
  have hD : 0 < T.psi2 - T.psi1 := sub_pos.2 T.psi_lt
  have i1 := T.info1_pos
  have i2 := T.info2_pos
  have hv2 : v = T.contract T.psi2 ((T.psi2 - T.psi1) / T.info1) ((T.psi2 - T.psi1) / T.info2) 0 :=
    by
      rw [hv]; funext o
      obtain ⟨o1, o2⟩ := o
      cases o1 <;> cases o2 <;> simp only [contract, score1, score2, info1, info2, ite_true,
        Bool.false_eq_true, ite_false] <;> field_simp <;> ring
  have c1 : (T.psi2 - T.psi1) / T.info1 * T.info1 = T.psi2 - T.psi1 := div_mul_cancel₀ _ i1.ne'
  have c2 : (T.psi2 - T.psi1) / T.info2 * T.info2 = T.psi2 - T.psi1 := div_mul_cancel₀ _ i2.ne'
  rw [hv2] at hl ⊢
  obtain ⟨m1, m2, m3, m4⟩ := T.mean_contract T.psi2 ((T.psi2 - T.psi1) / T.info1)
    ((T.psi2 - T.psi1) / T.info2) 0
  obtain ⟨g1, g2⟩ := contract_isLevelMin (T := T) (r := r) (hr := hr)
    (A1 := (T.psi2 - T.psi1) / T.info1) (A2 := (T.psi2 - T.psi1) / T.info2) (B := 0) le_rfl
    (by rw [add_zero]; exact (div_pos hD i1).le) (by rw [add_zero]; exact (div_pos hD i2).le) hl
    c1.ge c2.ge (by rw [c1, c2]; linarith) (by rw [c1]; ring) (by rw [c2]; ring) (by ring)
  refine ⟨g1, g2, ?_, ?_, ?_, m1, ?_⟩
  · rw [contract_cost]
    simp only [info1, info2]; field_simp; ring
  · rw [m1, m2, c1]; ring
  · rw [m1, m3, c2]; ring
  · rw [m1, m4, c1, c2]; linarith

end TwoTasks

namespace SymTasks

variable (M : SymTasks)

/-- The informativeness of each outcome, `Δπ²/(π₁ (1 - π₁))`. -/
noncomputable def info : ℝ := M.dp ^ 2 / (M.p1 * (1 - M.p1))

open Classical in
/-- The coefficient of each score at the optimum: `(ψ₂ - ψ₁)/x` if the local constraints bind and
`ψ₂/(x (x + 2))` if only the global one does, with `x` the informativeness. -/
noncomputable def optA : ℝ :=
  if (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 then (M.psi2 - M.psi1) / M.info
  else M.psi2 / (M.info * (M.info + 2))

open Classical in
/-- The coefficient of the product of the scores at the optimum: `-r` times it is the multiplier of
the global constraint. -/
noncomputable def optB : ℝ :=
  if 2 * M.psi1 ≤ M.psi2 then 0
  else if (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 then (M.psi2 - 2 * M.psi1) / M.info ^ 2
  else -(M.psi2 / (M.info * (M.info + 2)))

/-- The utility levels of the optimal contract that induces effort on both tasks. -/
noncomputable def optLevels : Bool × Bool → ℝ := M.two.contract M.psi2 M.optA M.optA M.optB

variable {M} {r : ℝ} {hr : 0 < r}

theorem info_pos : 0 < M.info :=
  div_pos (pow_pos M.dp_pos 2) (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))

theorem info1_eq : M.two.info1 = M.info := rfl
theorem info2_eq : M.two.info2 = M.info := rfl

/-- The bound of the weak complements, `(Δπ² + 2 π₁ (1 - π₁))/(Δπ² + π₁ (1 - π₁))`, in terms of the
informativeness; it lies between 1 and 2. -/
theorem ratio_eq : (M.info + 2) / (M.info + 1) =
      (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)) / (M.dp ^ 2 + M.p1 * (1 - M.p1)) ∧
    1 < (M.info + 2) / (M.info + 1) ∧ (M.info + 2) / (M.info + 1) < 2 := by
  have h1 := M.p1_pos
  have h2 := sub_pos.2 M.p1_lt
  have h3 := M.dp_pos
  have hx := M.info_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold info; field_simp
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem ratio_mul_le : (M.info + 2) / (M.info + 1) * M.psi1 ≤ M.psi2 ↔
    (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 := by
  have hx := M.info_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), mul_comm M.psi2]

/-- The values of the coefficients in the three regimes. -/
theorem opt_cases :
    (2 * M.psi1 ≤ M.psi2 → M.optA = (M.psi2 - M.psi1) / M.info ∧ M.optB = 0) ∧
    ((M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 → M.psi2 < 2 * M.psi1 →
      M.optA = (M.psi2 - M.psi1) / M.info ∧ M.optB = (M.psi2 - 2 * M.psi1) / M.info ^ 2) ∧
    ((M.info + 1) * M.psi2 < (M.info + 2) * M.psi1 →
      M.optA = M.psi2 / (M.info * (M.info + 2)) ∧
        M.optB = -(M.psi2 / (M.info * (M.info + 2)))) := by
  have hx := M.info_pos
  have h1 := M.psi1_pos
  have h2 := M.psi2_pos
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · have h3 : (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 := by
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ M.info + 1)
      have := mul_pos hx h1
      linarith
    simp only [optA, optB, h, h3, ite_true, and_self]
  · simp only [optA, optB, h, not_le.2 h', ite_true, ite_false, and_self]
  · have h3 : ¬ 2 * M.psi1 ≤ M.psi2 := fun h4 => by
      have := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ M.info + 1)
      have := mul_pos hx h1
      linarith
    simp only [optA, optB, h3, not_le.2 h, ite_false, and_self]

/-- **Proposition 5.5** (Laffont-Martimort, p. 203 and Appendix 5.1). Let
`ρ = (Δπ² + 2 π₁ (1 - π₁))/(Δπ² + π₁ (1 - π₁))`, a number between 1 and 2. If the lowest utility
level is in the domain of `h`, the levels `optLevels` are the only solution of `(P)`, among all
contracts on the four outcomes. The participation constraint binds. The local incentive constraints
bind iff `ψ₂ ≥ ρ ψ₁`, and the global one binds iff `ψ₂ ≤ 2 ψ₁`: hence only the local ones for
`ψ₂ > 2 ψ₁`, both for `ρ ψ₁ ≤ ψ₂ ≤ 2 ψ₁`, only the global one for `ψ₂ < ρ ψ₁`. -/
theorem proposition_5_5 (hl : -(1 / r) ≤ M.optLevels (false, false)) :
    M.table.IsLevelMin (quadUtility r hr) 0 (true, true) M.optLevels ∧
      (∀ w, M.table.IsLevelMin (quadUtility r hr) 0 (true, true) w → w = M.optLevels) ∧
      M.table.mean (true, true) M.optLevels - M.psi2 = 0 ∧
      (M.table.mean (true, false) M.optLevels - M.psi1 =
          M.table.mean (true, true) M.optLevels - M.psi2 ↔
        (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)) / (M.dp ^ 2 + M.p1 * (1 - M.p1)) * M.psi1 ≤ M.psi2) ∧
      (M.table.mean (false, false) M.optLevels =
          M.table.mean (true, true) M.optLevels - M.psi2 ↔ M.psi2 ≤ 2 * M.psi1) := by
  have hx := M.info_pos
  have h1 := M.psi1_pos
  have h2 := M.psi2_pos
  have hD := M.psi_lt
  obtain ⟨m1, -, m3, m4⟩ := M.two.mean_contract M.psi2 M.optA M.optA M.optB
  rw [info2_eq] at m3
  rw [info1_eq, info2_eq] at m4
  rw [← ratio_eq.1, ratio_mul_le]
  have hdp : 0 < M.info * (M.info + 2) := mul_pos hx (by linarith)
  have core : M.optB ≤ 0 ∧ 0 ≤ M.optA + M.optB ∧ M.psi2 - M.psi1 ≤ M.optA * M.info ∧
      M.psi2 ≤ M.optA * M.info + M.optA * M.info - M.optB * (M.info * M.info) ∧
      (M.optA + M.optB) * (M.optA * M.info - (M.psi2 - M.psi1)) = 0 ∧
      M.optB * (M.optA * M.info + M.optA * M.info - M.optB * (M.info * M.info) - M.psi2) = 0 ∧
      (M.optA * M.info = M.psi2 - M.psi1 ↔
        (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2) ∧
      (M.optA * M.info + M.optA * M.info - M.optB * (M.info * M.info) = M.psi2 ↔
        M.psi2 ≤ 2 * M.psi1) := by
    have k1 : (M.psi2 - M.psi1) / M.info * M.info = M.psi2 - M.psi1 := div_mul_cancel₀ _ hx.ne'
    rcases le_or_gt (2 * M.psi1) M.psi2 with h | h
    · obtain ⟨a, b⟩ := M.opt_cases.1 h
      have h3 : (M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 := by
        have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ M.info + 1)
        have := mul_pos hx h1
        linarith
      rw [a, b, k1]
      refine ⟨le_rfl, ?_, le_rfl, by linarith, by ring, by ring, ⟨fun _ => h3, fun _ => rfl⟩,
        ⟨fun h4 => by linarith, fun h4 => by linarith⟩⟩
      rw [add_zero]; exact div_nonneg (by linarith) hx.le
    · rcases le_or_gt ((M.info + 2) * M.psi1) ((M.info + 1) * M.psi2) with h3 | h3
      · obtain ⟨a, b⟩ := M.opt_cases.2.1 h3 h
        have k2 : (M.psi2 - 2 * M.psi1) / M.info ^ 2 * (M.info * M.info) = M.psi2 - 2 * M.psi1 := by
          field_simp
        rw [a, b, k1, k2]
        refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity), ?_, le_rfl,
          by linarith, by ring, by ring, ⟨fun _ => h3, fun _ => rfl⟩,
          ⟨fun h4 => h.le, fun h4 => by linarith⟩⟩
        have e : (M.psi2 - M.psi1) / M.info + (M.psi2 - 2 * M.psi1) / M.info ^ 2 =
            ((M.info + 1) * M.psi2 - (M.info + 2) * M.psi1) / M.info ^ 2 := by
          field_simp; ring
        rw [e]; exact div_nonneg (by linarith) (by positivity)
      · obtain ⟨a, b⟩ := M.opt_cases.2.2 h3
        have hp : 0 < M.psi2 / (M.info * (M.info + 2)) := div_pos h2 hdp
        have k3 : M.psi2 / (M.info * (M.info + 2)) * M.info * (M.info + 2) = M.psi2 := by
          field_simp
        have k4 : M.psi2 - M.psi1 < M.psi2 / (M.info * (M.info + 2)) * M.info := by
          by_contra hcon
          have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by linarith : 0 ≤ M.info + 2)
          linarith
        rw [a, b]
        refine ⟨by linarith, by linarith, k4.le, by linarith, by ring, ?_,
          ⟨fun h4 => absurd h4 k4.ne', fun h4 => absurd h4 (not_le.2 h3)⟩,
          ⟨fun _ => h.le, fun _ => by linarith⟩⟩
        have : M.psi2 / (M.info * (M.info + 2)) * M.info +
          M.psi2 / (M.info * (M.info + 2)) * M.info -
          -(M.psi2 / (M.info * (M.info + 2))) * (M.info * M.info) - M.psi2 = 0 := by linarith
        rw [this, mul_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := core
  obtain ⟨g1, g2⟩ := TwoTasks.contract_isLevelMin (T := M.two) (hr := hr) c1 c2 c2 hl c3 c3 c4 c5
    c5 c6
  refine ⟨g1, g2, sub_eq_zero.2 m1, ?_, ?_⟩
  · unfold optLevels
    rw [m1, m3, ← c7]
    constructor <;> intro h <;> linarith
  · unfold optLevels
    rw [m1, m4, ← c8]
    constructor <;> intro h <;> linarith

/-- The same in transfers: the principal's least expected payment. -/
theorem opt_isCostMin (hl : -(1 / r) ≤ M.optLevels (false, false)) :
    M.table.IsCostMin (quadUtility r hr) 0 (true, true)
      (fun o => (quadUtility r hr).h (M.optLevels o)) := by
  have h := (proposition_5_5 (hr := hr) hl).1
  exact (EffortTable.isLevelMin_iff h.1.1).2 h

/-- **Equations (5.111)-(5.113)** (Laffont-Martimort, p. 228) for substitutes; (5.113) has `ψ₂` in
place of the printed `ψ`. -/
theorem equation_5_111_5_113 (h : 2 * M.psi1 ≤ M.psi2) :
    M.optLevels = sym (M.psi2 + 2 * (M.psi2 - M.psi1) * (1 - M.p1) / M.dp)
      (M.psi2 + (M.psi2 - M.psi1) * (1 - 2 * M.p1) / M.dp)
      (M.psi2 - 2 * (M.psi2 - M.psi1) * M.p1 / M.dp) := by
  obtain ⟨a, b⟩ := M.opt_cases.1 h
  have h1 := M.p1_pos.ne'
  have h2 := (sub_pos.2 M.p1_lt).ne'
  have h3 := M.dp_pos.ne'
  have h4 : M.two.score1 true = M.dp / M.p1 := rfl
  have h5 : M.two.score1 false = -(M.dp / (1 - M.p1)) := rfl
  have h6 : M.two.score2 true = M.dp / M.p1 := rfl
  have h7 : M.two.score2 false = -(M.dp / (1 - M.p1)) := rfl
  funext o
  obtain ⟨o1, o2⟩ := o
  cases o1 <;> cases o2 <;> simp only [optLevels, a, b, TwoTasks.contract, info, h4, h5, h6, h7,
    sym_tt, sym_tf, sym_ft, sym_ff] <;> field_simp <;> ring

/-- **Equations (5.118)-(5.120)** (Laffont-Martimort, p. 228) for strong complements; (5.119) has
the factor `1 - π₁ - π₀` in place of the printed `1 - π₁ + π₀`. -/
theorem equation_5_118_5_120 (h : (M.info + 1) * M.psi2 < (M.info + 2) * M.psi1) :
    M.optLevels = sym
      (M.psi2 + M.psi2 * (M.p1 + M.p0) * (1 - M.p1) ^ 2 /
        (M.dp * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))))
      (M.psi2 + M.psi2 * (1 - M.p1 - M.p0) * M.p1 * (1 - M.p1) /
        (M.dp * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))))
      (M.psi2 - M.psi2 * (2 - M.p1 - M.p0) * M.p1 ^ 2 /
        (M.dp * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)))) := by
  obtain ⟨a, b⟩ := M.opt_cases.2.2 h
  have h1 := M.p1_pos
  have h2 := sub_pos.2 M.p1_lt
  have h3 := M.dp_pos
  have h4 : M.two.score1 true = M.dp / M.p1 := rfl
  have h5 : M.two.score1 false = -(M.dp / (1 - M.p1)) := rfl
  have h6 : M.two.score2 true = M.dp / M.p1 := rfl
  have h7 : M.two.score2 false = -(M.dp / (1 - M.p1)) := rfl
  have h8 : M.p0 = M.p1 - M.dp := by unfold dp; ring
  have h9 : 0 < M.dp ^ 2 + 2 * M.p1 * (1 - M.p1) := by positivity
  have e : M.psi2 / (M.info * (M.info + 2)) = M.psi2 * (M.p1 * (1 - M.p1)) ^ 2 /
      (M.dp ^ 2 * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))) := by
    unfold info; field_simp
  funext o
  obtain ⟨o1, o2⟩ := o
  cases o1 <;> cases o2 <;> simp only [optLevels, a, b, e, TwoTasks.contract, h4, h5, h6, h7,
    sym_tt, sym_tf, sym_ft, sym_ff] <;> rw [h8] <;> field_simp <;> ring

/-- **Equations (5.124) and (5.126)** (Laffont-Martimort, p. 229) with the cost of the intermediate
case, which the book leaves out. The denominator of (5.126) is `2 Δπ² (Δπ² + 2 π₁ (1 - π₁))`. -/
theorem equation_5_124_5_126 :
    let C := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    (2 * M.psi1 ≤ M.psi2 → C = M.psi2 + r * M.psi2 ^ 2 / 2 +
      r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2) ∧
    ((M.info + 2) * M.psi1 ≤ (M.info + 1) * M.psi2 → M.psi2 < 2 * M.psi1 →
      C = M.psi2 + r * M.psi2 ^ 2 / 2 +
        r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 +
        r * (2 * M.psi1 - M.psi2) ^ 2 * (M.p1 * (1 - M.p1)) ^ 2 / (2 * M.dp ^ 4)) ∧
    ((M.info + 1) * M.psi2 < (M.info + 2) * M.psi1 → C = M.psi2 + r * M.psi2 ^ 2 / 2 +
      r * M.psi2 ^ 2 * M.p1 ^ 2 * (1 - M.p1) ^ 2 /
        (2 * M.dp ^ 2 * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1)))) := by
  intro C
  have h1 := M.p1_pos
  have h2 := sub_pos.2 M.p1_lt
  have h3 := M.dp_pos
  have hC : C = M.psi2 + r * M.psi2 ^ 2 / 2 + r / 2 * (M.optA ^ 2 * M.info + M.optA ^ 2 * M.info +
      M.optB ^ 2 * (M.info * M.info)) := TwoTasks.contract_cost _ _ _ _
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := M.opt_cases.1 h
    rw [hC, a, b]; unfold info; field_simp; ring
  · obtain ⟨a, b⟩ := M.opt_cases.2.1 h h'
    rw [hC, a, b]; unfold info; field_simp; ring
  · obtain ⟨a, b⟩ := M.opt_cases.2.2 h
    have h9 : 0 < M.dp ^ 2 + 2 * M.p1 * (1 - M.p1) := by positivity
    have e : M.psi2 / (M.info * (M.info + 2)) = M.psi2 * (M.p1 * (1 - M.p1)) ^ 2 /
        (M.dp ^ 2 * (M.dp ^ 2 + 2 * M.p1 * (1 - M.p1))) := by
      unfold info; field_simp
    rw [hC, a, b, e]; unfold info; field_simp; ring

/-- The technology `π₀ = 1/4`, `π₁ = 1/2`, `ψ₁ = 1`, with any `ψ₂ > 1`. -/
noncomputable def regimeExample (y : ℝ) (hy : 1 < y) : SymTasks where
  p0 := 1 / 4
  p1 := 1 / 2
  psi1 := 1
  psi2 := y
  p0_nonneg := by norm_num
  p0_lt := by norm_num
  p1_lt := by norm_num
  psi1_pos := by norm_num
  psi_lt := hy

/-- **The three regimes of Proposition 5.5 occur**, with all the assumptions satisfied: for
`π₀ = 1/4`, `π₁ = 1/2`, `ψ₁ = 1`, `r = 1/100` the bound is `ρ = 9/5`; `ψ₂ = 3` gives substitutes,
`ψ₂ = 19/10` weak complements and `ψ₂ = 3/2` strong complements. -/
theorem proposition_5_5_instance :
    (∀ (y : ℝ) (hy : 1 < y), (y = 3 ∨ y = 19 / 10 ∨ y = 3 / 2) →
      -(1 / (1 / 100 : ℝ)) ≤ (regimeExample y hy).optLevels (false, false)) ∧
    (regimeExample 3 (by norm_num)).info = 1 / 4 ∧
    (2 : ℝ) * 1 < 3 ∧ ((1 / 4 : ℝ) + 2) / (1 / 4 + 1) * 1 < 19 / 10 ∧ (19 / 10 : ℝ) < 2 * 1 ∧
      (3 / 2 : ℝ) < (1 / 4 + 2) / (1 / 4 + 1) * 1 := by
  have hi : ∀ y hy, (regimeExample y hy).info = 1 / 4 := fun y hy => by
    simp only [info, dp, regimeExample]; norm_num
  have hs1 : ∀ y hy, (regimeExample y hy).two.score1 false = -(1 / 2) := fun y hy => by
    simp only [TwoTasks.score1, two, regimeExample, Bool.false_eq_true, ite_false]; norm_num
  have hs2 : ∀ y hy, (regimeExample y hy).two.score2 false = -(1 / 2) := fun y hy => by
    simp only [TwoTasks.score2, two, regimeExample, Bool.false_eq_true, ite_false]; norm_num
  refine ⟨?_, hi _ _, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rintro y hy (h | h | h)
  · obtain ⟨a, b⟩ := (regimeExample y hy).opt_cases.1 (by simp only [regimeExample]; linarith)
    simp only [optLevels, TwoTasks.contract, a, b, hs1, hs2, hi]
    simp only [regimeExample, h]; norm_num
  · obtain ⟨a, b⟩ := (regimeExample y hy).opt_cases.2.1
      (by rw [hi]; simp only [regimeExample]; linarith) (by simp only [regimeExample]; linarith)
    simp only [optLevels, TwoTasks.contract, a, b, hs1, hs2, hi]
    simp only [regimeExample, h]; norm_num
  · obtain ⟨a, b⟩ := (regimeExample y hy).opt_cases.2.2
      (by rw [hi]; simp only [regimeExample]; linarith)
    simp only [optLevels, TwoTasks.contract, a, b, hs1, hs2, hi]
    simp only [regimeExample, h]; norm_num

end SymTasks

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Which tasks the principal has the agent perform

Laffont and Martimort, Sections 5.3.3-5.3.5 (pp. 204-213), with the inverse utility
`h(u) = u + r u²/2`.

* `TwoTasks.equation_5_62`, `equation_5_63`: the least cost of effort on one task only, among all
  contracts on the four outcomes.
* `TwoTasks.figure_5_7`: the areas of dominance; `TwoTasks.claim_5_noisier`: more noise on task 2
  enlarges the area in which only task 1 is performed.
* `TwoTasks.claim_5_aggregate`: the cost of observing only the aggregate performance.
* `SymTasks.equation_5_45_5_50`: unrelated tasks; `SymTasks.equation_5_51_5_56` and
  `SymTasks.proposition_5_6`: substitutes; `SymTasks.claim_5_economies`: complements.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

variable {r : ℝ} {hr : 0 < r}

/-- One binding incentive constraint: if the covariance with the levels `v` is that of a constant
plus `A ≥ 0` times the score against effort `k'`, and the constraint of `k'` and participation
bind, then `v` has the least cost. -/
theorem quad_isLevelMin_of_score {κ ι : Type*} [Fintype ι] {E : EffortTable κ ι} {k k' : κ}
    {v : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (hv : E.LevelFeasible (quadUtility r hr) 0 k v)
    (hpsi : 0 ≤ E.psi k)
    (hcov : ∀ w, E.mean k (fun i => v i * w i) =
      E.psi k * E.mean k w + A * (E.mean k w - E.mean k' w))
    (h1 : E.mean k v = E.psi k) (h2 : E.mean k' v = E.psi k') :
    E.IsLevelMin (quadUtility r hr) 0 k v := by
  refine ⟨hv, fun w hw => ?_⟩
  have step : E.mean k (fun i => (quadUtility r hr).h (v i)) +
      ((E.mean k w - E.mean k v) + r * (E.mean k (fun i => v i * w i) -
        E.mean k (fun i => v i * v i))) ≤ E.mean k (fun i => (quadUtility r hr).h (w i)) := by
    rw [← EffortTable.mean_sub, ← EffortTable.mean_sub, ← EffortTable.mean_mul,
      ← EffortTable.mean_add, ← EffortTable.mean_add]
    refine EffortTable.mean_mono _ fun o => ?_
    simp only [quadUtility]
    nlinarith [mul_nonneg hr.le (sq_nonneg (w o - v o))]
  rw [hcov, hcov, h1, h2] at step
  have i1 := hw.2.1 k'
  have i2 := hw.2.2
  have t0 := mul_nonneg (mul_nonneg hr.le hpsi) i2
  have t1 := mul_nonneg (mul_nonneg hr.le hA) (sub_nonneg.2 i1)
  linarith

namespace TwoTasks

variable (T : TwoTasks)

/-- The least cost of effort on task 1 only, (5.62). -/
noncomputable def cost1 (r : ℝ) : ℝ :=
  T.psi1 + r * T.psi1 ^ 2 / 2 + r * T.psi1 ^ 2 * (T.b1 * (1 - T.b1)) / (2 * (T.b1 - T.a1) ^ 2)

/-- The least cost of effort on task 2 only, (5.63). -/
noncomputable def cost2 (r : ℝ) : ℝ :=
  T.psi1 + r * T.psi1 ^ 2 / 2 + r * T.psi1 ^ 2 * (T.b2 * (1 - T.b2)) / (2 * (T.b2 - T.a2) ^ 2)

/-- The least cost of effort on both tasks when they are substitutes, (5.61). -/
noncomputable def costBoth (r : ℝ) : ℝ :=
  T.psi2 + r * T.psi2 ^ 2 / 2 + r * (T.psi2 - T.psi1) ^ 2 / 2 *
    (T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2 + T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2)

/-- The utility levels that induce effort on task 1 only. -/
noncomputable def levels1 (o : Bool × Bool) : ℝ := T.psi1 + T.psi1 / T.info1 * T.score1 o.1

/-- The utility levels that induce effort on task 2 only. -/
noncomputable def levels2 (o : Bool × Bool) : ℝ := T.psi1 + T.psi1 / T.info2 * T.score2 o.2

variable {T}

/-- **Equation (5.62)** (Laffont-Martimort, p. 212): the least cost of effort on task 1 only, among
all contracts on the four outcomes. The payment depends on the outcome of task 1 alone, and the
agent does not want to add or to switch to effort on task 2. -/
theorem equation_5_62 (hl : -(1 / r) ≤ T.psi1 - T.psi1 * (T.b1 / (T.b1 - T.a1))) :
    T.table.IsLevelMin (quadUtility r hr) 0 (true, false) T.levels1 ∧
      T.table.mean (true, false) (fun o => (quadUtility r hr).h (T.levels1 o)) = T.cost1 r := by
  obtain ⟨p1, p2, p3, p4⟩ := T.score1_facts
  have hx := T.info1_pos
  have h1 := T.psi1_pos
  have h2 := T.psi_lt
  have hb := T.b1_pos
  have hb' := sub_pos.2 T.b1_lt
  have hd := sub_pos.2 T.a1_lt
  have hA : 0 < T.psi1 / T.info1 := div_pos h1 hx
  have hAx : T.psi1 / T.info1 * T.info1 = T.psi1 := div_mul_cancel₀ _ hx.ne'
  have hf : T.psi1 / T.info1 * T.score1 false = -(T.psi1 * (T.b1 / (T.b1 - T.a1))) := by
    simp only [score1, info1, Bool.false_eq_true, ite_false]; field_simp
  have ht : 0 < T.score1 true := by simp only [score1, ite_true]; exact div_pos hd hb
  have hmean : ∀ e : Bool × Bool, T.table.mean e T.levels1 =
      T.psi1 + T.psi1 / T.info1 * (T.s1 e.1 * T.score1 true + (1 - T.s1 e.1) * T.score1 false) :=
    fun e => by rw [mean_eq]; simp only [levels1]; ring
  have m1 : ∀ e2, T.table.mean (true, e2) T.levels1 = T.psi1 := fun e2 => by
    rw [hmean]; simp only [s1, ite_true]; rw [p1, p2]; ring
  have m0 : ∀ e2, T.table.mean (false, e2) T.levels1 = 0 := fun e2 => by
    rw [hmean]; simp only [s1, Bool.false_eq_true, ite_false]; rw [p3]; linarith
  have hcov : ∀ w, T.table.mean (true, false) (fun o => T.levels1 o * w o) =
      T.table.psi (true, false) * T.table.mean (true, false) w + T.psi1 / T.info1 *
        (T.table.mean (true, false) w - T.table.mean (false, false) w) := fun w => by
    rw [psi_tf]
    simp only [mean_eq, levels1, s1, s2, ite_true, Bool.false_eq_true, ite_false]
    linear_combination T.psi1 / T.info1 *
      ((T.a2 * w (true, true) + (1 - T.a2) * w (true, false)) * p1 +
        (T.a2 * w (false, true) + (1 - T.a2) * w (false, false)) * p2)
  have hfeas : T.table.LevelFeasible (quadUtility r hr) 0 (true, false) T.levels1 := by
    refine ⟨fun o => ?_, fun k => ?_, ?_⟩
    · refine Set.mem_Ici.2 ?_
      unfold levels1
      cases o.1
      · linarith
      · have := mul_pos hA ht
        have h3 : -(1 / r) < 0 := neg_lt_zero.2 (by positivity)
        linarith
    · obtain ⟨k1, k2⟩ := k
      cases k1 <;> cases k2 <;> simp only [m1, m0, psi_tt, psi_tf, psi_ft, psi_ff] <;> linarith
    · rw [m1, psi_tf]; linarith
  have hmin := quad_isLevelMin_of_score hA.le hfeas h1.le hcov (m1 false) (m0 false)
  refine ⟨hmin, ?_⟩
  have e : (fun o => (quadUtility r hr).h (T.levels1 o)) =
      fun o => T.levels1 o + r / 2 * (T.levels1 o * T.levels1 o) := by
    funext o; simp only [quadUtility]; ring
  rw [e, EffortTable.mean_add, EffortTable.mean_mul, hcov, m1, m0, psi_tf]
  unfold cost1 info1; field_simp; ring

/-- **Equation (5.63)** (Laffont-Martimort, p. 212): the least cost of effort on task 2 only. -/
theorem equation_5_63 (hl : -(1 / r) ≤ T.psi1 - T.psi1 * (T.b2 / (T.b2 - T.a2))) :
    T.table.IsLevelMin (quadUtility r hr) 0 (false, true) T.levels2 ∧
      T.table.mean (false, true) (fun o => (quadUtility r hr).h (T.levels2 o)) = T.cost2 r := by
  obtain ⟨p1, p2, p3, p4⟩ := T.score2_facts
  have hx := T.info2_pos
  have h1 := T.psi1_pos
  have h2 := T.psi_lt
  have hb := T.b2_pos
  have hb' := sub_pos.2 T.b2_lt
  have hd := sub_pos.2 T.a2_lt
  have hA : 0 < T.psi1 / T.info2 := div_pos h1 hx
  have hAx : T.psi1 / T.info2 * T.info2 = T.psi1 := div_mul_cancel₀ _ hx.ne'
  have hf : T.psi1 / T.info2 * T.score2 false = -(T.psi1 * (T.b2 / (T.b2 - T.a2))) := by
    simp only [score2, info2, Bool.false_eq_true, ite_false]; field_simp
  have ht : 0 < T.score2 true := by simp only [score2, ite_true]; exact div_pos hd hb
  have hmean : ∀ e : Bool × Bool, T.table.mean e T.levels2 =
      T.psi1 + T.psi1 / T.info2 * (T.s2 e.2 * T.score2 true + (1 - T.s2 e.2) * T.score2 false) :=
    fun e => by rw [mean_eq]; simp only [levels2]; ring
  have m1 : ∀ e1, T.table.mean (e1, true) T.levels2 = T.psi1 := fun e1 => by
    rw [hmean]; simp only [s2, ite_true]; rw [p1, p2]; ring
  have m0 : ∀ e1, T.table.mean (e1, false) T.levels2 = 0 := fun e1 => by
    rw [hmean]; simp only [s2, Bool.false_eq_true, ite_false]; rw [p3]; linarith
  have hcov : ∀ w, T.table.mean (false, true) (fun o => T.levels2 o * w o) =
      T.table.psi (false, true) * T.table.mean (false, true) w + T.psi1 / T.info2 *
        (T.table.mean (false, true) w - T.table.mean (false, false) w) := fun w => by
    rw [psi_ft]
    simp only [mean_eq, levels2, s1, s2, ite_true, Bool.false_eq_true, ite_false]
    linear_combination T.psi1 / T.info2 *
      ((T.a1 * w (true, true) + (1 - T.a1) * w (false, true)) * p1 +
        (T.a1 * w (true, false) + (1 - T.a1) * w (false, false)) * p2)
  have hfeas : T.table.LevelFeasible (quadUtility r hr) 0 (false, true) T.levels2 := by
    refine ⟨fun o => ?_, fun k => ?_, ?_⟩
    · refine Set.mem_Ici.2 ?_
      unfold levels2
      cases o.2
      · linarith
      · have := mul_pos hA ht
        have h3 : -(1 / r) < 0 := neg_lt_zero.2 (by positivity)
        linarith
    · obtain ⟨k1, k2⟩ := k
      cases k1 <;> cases k2 <;> simp only [m1, m0, psi_tt, psi_tf, psi_ft, psi_ff] <;> linarith
    · rw [m1, psi_ft]; linarith
  have hmin := quad_isLevelMin_of_score hA.le hfeas h1.le hcov (m1 false) (m0 false)
  refine ⟨hmin, ?_⟩
  have e : (fun o => (quadUtility r hr).h (T.levels2 o)) =
      fun o => T.levels2 o + r / 2 * (T.levels2 o * T.levels2 o) := by
    funext o; simp only [quadUtility]; ring
  rw [e, EffortTable.mean_add, EffortTable.mean_mul, hcov, m1, m0, psi_ft]
  unfold cost2 info2; field_simp; ring

/-- No effort costs nothing: the constant utility level `0`. -/
theorem zero_isLevelMin {U : Utility} (hn : U.Normalized) :
    T.table.IsLevelMin U 0 (false, false) (fun _ => 0) ∧
      T.table.mean (false, false) (fun _ => U.h 0) = 0 := by
  have h1 := T.psi1_pos
  have h2 := T.psi2_pos
  have h0 : T.table.mean (false, false) (fun _ => U.h 0) = 0 := by
    rw [EffortTable.mean_const, hn.h_zero]
  have hz : 0 + T.table.psi (false, false) = 0 := by rw [psi_ff, add_zero]
  refine ⟨⟨⟨fun _ => hn.zero_level, fun k => ?_, ?_⟩, fun w hw => ?_⟩, h0⟩
  · rw [EffortTable.mean_const, EffortTable.mean_const]
    obtain ⟨k1, k2⟩ := k
    cases k1 <;> cases k2 <;> simp only [psi_tt, psi_tf, psi_ft, psi_ff] <;> linarith
  · rw [EffortTable.mean_const, psi_ff, sub_zero]
  · have := EffortTable.cost_ge_firstBest hw (by rw [hz]; exact hn.zero_level)
    rw [hz, hn.h_zero] at this
    exact h0.le.trans this

/-- The principal's return with asymmetric tasks. -/
def ret (S1 S2 : Pair) (o : Bool × Bool) : ℝ := S1.toFun o.1 + S2.toFun o.2

theorem mean_ret (S1 S2 : Pair) (e : Bool × Bool) :
    T.table.mean e (ret S1 S2) = S1.mean T.a1 + S2.mean T.a2 +
      ((if e.1 then (T.b1 - T.a1) * (S1.hi - S1.lo) else 0) +
        if e.2 then (T.b2 - T.a2) * (S2.hi - S2.lo) else 0) := by
  rw [mean_eq]
  obtain ⟨e1, e2⟩ := e
  cases e1 <;> cases e2 <;>
    simp only [ret, Pair.toFun, s1, s2, Pair.mean, ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- The condition on the lowest utility for two efforts implies those for one effort. -/
theorem lowest_one (hs : 2 * T.psi1 ≤ T.psi2)
    (hl : -(1 / r) ≤ T.psi2 - (T.psi2 - T.psi1) *
      (T.b1 / (T.b1 - T.a1) + T.b2 / (T.b2 - T.a2))) :
    -(1 / r) ≤ T.psi1 - T.psi1 * (T.b1 / (T.b1 - T.a1)) ∧
      -(1 / r) ≤ T.psi1 - T.psi1 * (T.b2 / (T.b2 - T.a2)) := by
  have g1 : 1 ≤ T.b1 / (T.b1 - T.a1) := by
    rw [le_div_iff₀ (sub_pos.2 T.a1_lt)]; linarith [T.a1_nonneg]
  have g2 : 1 ≤ T.b2 / (T.b2 - T.a2) := by
    rw [le_div_iff₀ (sub_pos.2 T.a2_lt)]; linarith [T.a2_nonneg]
  have h1 := T.psi_lt
  have k1 := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 g1)
  have k2 := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 g2)
  have k3 := mul_nonneg (by linarith : 0 ≤ T.psi2 - 2 * T.psi1) (by linarith :
    0 ≤ T.b1 / (T.b1 - T.a1))
  have k4 := mul_nonneg (by linarith : 0 ≤ T.psi2 - 2 * T.psi1) (by linarith :
    0 ≤ T.b2 / (T.b2 - T.a2))
  constructor <;> nlinarith

/-- **Diseconomies of scope**: for substitutes the cost of both efforts exceeds the sum of the
costs of one, `C₂^SB > C¹ + C²` (p. 212). -/
theorem costBoth_gt (hr : 0 < r) (hs : 2 * T.psi1 < T.psi2) :
    T.cost1 r + T.cost2 r < T.costBoth r := by
  have h1 := T.psi1_pos
  have g1 : 0 < T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2 :=
    div_pos (mul_pos T.b1_pos (sub_pos.2 T.b1_lt)) (pow_pos (sub_pos.2 T.a1_lt) 2)
  have g2 : 0 < T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2 :=
    div_pos (mul_pos T.b2_pos (sub_pos.2 T.b2_lt)) (pow_pos (sub_pos.2 T.a2_lt) 2)
  have e1 : T.cost1 r = T.psi1 + r * T.psi1 ^ 2 / 2 +
      r / 2 * T.psi1 ^ 2 * (T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2) := by
    have := (sub_pos.2 T.a1_lt).ne'
    unfold cost1; field_simp
  have e2 : T.cost2 r = T.psi1 + r * T.psi1 ^ 2 / 2 +
      r / 2 * T.psi1 ^ 2 * (T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2) := by
    have := (sub_pos.2 T.a2_lt).ne'
    unfold cost2; field_simp
  rw [e1, e2, costBoth]
  set u := T.b1 * (1 - T.b1) / (T.b1 - T.a1) ^ 2
  set v := T.b2 * (1 - T.b2) / (T.b2 - T.a2) ^ 2
  have q1 : T.psi1 ^ 2 < (T.psi2 - T.psi1) ^ 2 := by nlinarith
  have q2 : (2 * T.psi1) ^ 2 < T.psi2 ^ 2 := by nlinarith
  have k1 := mul_pos (mul_pos hr (sub_pos.2 q1)) (add_pos g1 g2)
  have k2 := mul_pos hr (sub_pos.2 q2)
  have k3 := mul_pos hr (pow_pos h1 2)
  linarith

/-- **Figure 5.7** (Laffont-Martimort, pp. 212-213): the areas of dominance for substitute tasks,
as a function of the benefits `B¹ = Δπ¹ ΔS¹` and `B² = Δπ² ΔS²`, among all efforts and contracts.
The point `A` is `(C¹, C²)` and the point `B` is `(C₂ - C², C₂ - C¹)`. -/
theorem figure_5_7 (hs : 2 * T.psi1 < T.psi2)
    (hl : -(1 / r) ≤ T.psi2 - (T.psi2 - T.psi1) *
      (T.b1 / (T.b1 - T.a1) + T.b2 / (T.b2 - T.a2))) (S1 S2 : Pair) :
    let B1 := (T.b1 - T.a1) * (S1.hi - S1.lo)
    let B2 := (T.b2 - T.a2) * (S2.hi - S2.lo)
    ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (true, true) t) ↔
        T.costBoth r - T.cost2 r ≤ B1 ∧ T.costBoth r - T.cost1 r ≤ B2) ∧
      ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (true, false) t) ↔
        T.cost1 r ≤ B1 ∧ B2 ≤ T.costBoth r - T.cost1 r ∧ T.cost1 r - T.cost2 r ≤ B1 - B2) ∧
      ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (false, true) t) ↔
        T.cost2 r ≤ B2 ∧ B1 ≤ T.costBoth r - T.cost2 r ∧ B1 - B2 ≤ T.cost1 r - T.cost2 r) ∧
      ((∃ t, T.table.IsSecondBest (quadUtility r hr) 0 (ret S1 S2) (false, false) t) ↔
        B1 ≤ T.cost1 r ∧ B2 ≤ T.cost2 r) := by
  intro B1 B2
  obtain ⟨hl1, hl2⟩ := T.lowest_one hs.le hl
  obtain ⟨a1, a2⟩ := T.equation_5_62 (hr := hr) hl1
  obtain ⟨b1, b2⟩ := T.equation_5_63 (hr := hr) hl2
  obtain ⟨c1, -, c2, -⟩ := T.proposition_5_7 (r := r) (hr := hr) hs rfl (by
    simp only [Bool.false_eq_true, ite_false]; linarith)
  obtain ⟨d1, d2⟩ := T.zero_isLevelMin (quadUtility_normalized hr)
  have hgt := T.costBoth_gt hr hs
  let v : Bool × Bool → Bool × Bool → ℝ := fun e =>
    if e = (true, true) then fun o => T.psi2 + (T.psi2 - T.psi1) *
      ((if o.1 then (1 - T.b1) / (T.b1 - T.a1) else -(T.b1 / (T.b1 - T.a1))) +
        if o.2 then (1 - T.b2) / (T.b2 - T.a2) else -(T.b2 / (T.b2 - T.a2)))
    else if e = (true, false) then T.levels1 else if e = (false, true) then T.levels2
    else fun _ => 0
  have hv : ∀ e, T.table.IsLevelMin (quadUtility r hr) 0 e (v e) := by
    rintro ⟨e1, e2⟩
    cases e1 <;> cases e2
    · simpa [v] using d1
    · simpa [v] using b1
    · simpa [v] using a1
    · simpa [v] using c1
  have ht : ∀ e, T.table.IsCostMin (quadUtility r hr) 0 e
      (fun o => (quadUtility r hr).h (v e o)) := fun e =>
    (EffortTable.isLevelMin_iff (hv e).1.1).2 (hv e)
  have hiff := fun k => EffortTable.secondBest_iff (fun e _ => ht e) (ret S1 S2) k
  have hf : ∀ e, (∃ s, T.table.Induces (quadUtility r hr) 0 e s) := fun e => ⟨_, (ht e).1⟩
  have m2 : T.table.mean (true, true) (fun o => (quadUtility r hr).h (v (true, true) o)) =
    T.costBoth r := by unfold costBoth; simpa [v] using c2
  have m1 : T.table.mean (true, false) (fun o => (quadUtility r hr).h (v (true, false) o)) =
    T.cost1 r := by simpa [v] using a2
  have m1' : T.table.mean (false, true) (fun o => (quadUtility r hr).h (v (false, true) o)) =
    T.cost2 r := by simpa [v] using b2
  have m0 : T.table.mean (false, false) (fun o => (quadUtility r hr).h (v (false, false) o)) =
    0 := by simpa [v] using d2
  simp only [hf, true_and, forall_const] at hiff
  simp only [hiff, mean_ret, Prod.forall, Bool.forall_bool, m2, m1, m1', m0, ite_true,
    Bool.false_eq_true, ite_false]
  change (_ ↔ _ ≤ B1 ∧ _ ≤ B2) ∧ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, b⟩, c, d⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **A noisier second task** (Laffont-Martimort, p. 213). Let `T'` differ from `T` only by a larger
variance of the outcome of task 2, with the same effect `Δπ²` of effort. Then the cost of both
efforts increases by more than the cost of effort on task 2 alone; wherever effort on task 1 alone
is optimal it stays so, and wherever both efforts are optimal after the change they were so before.
The areas change strictly: the thresholds of both comparisons move. -/
theorem claim_5_noisier (hr : 0 < r) {T' : TwoTasks} (hs : 2 * T.psi1 < T.psi2)
    (ha1 : T'.a1 = T.a1) (hb1 : T'.b1 = T.b1) (h1 : T'.psi1 = T.psi1) (h2 : T'.psi2 = T.psi2)
    (hd : T'.b2 - T'.a2 = T.b2 - T.a2) (hn : T.b2 * (1 - T.b2) < T'.b2 * (1 - T'.b2)) :
    T'.cost1 r = T.cost1 r ∧ T.cost2 r < T'.cost2 r ∧
      T'.cost2 r - T.cost2 r < T'.costBoth r - T.costBoth r ∧
      ∀ B1 B2 : ℝ,
        ((T.cost1 r ≤ B1 ∧ B2 ≤ T.costBoth r - T.cost1 r ∧ T.cost1 r - T.cost2 r ≤ B1 - B2) →
          T'.cost1 r ≤ B1 ∧ B2 ≤ T'.costBoth r - T'.cost1 r ∧
            T'.cost1 r - T'.cost2 r ≤ B1 - B2) ∧
        ((T'.costBoth r - T'.cost2 r ≤ B1 ∧ T'.costBoth r - T'.cost1 r ≤ B2) →
          T.costBoth r - T.cost2 r ≤ B1 ∧ T.costBoth r - T.cost1 r ≤ B2) := by
  have hdp : 0 < (T.b2 - T.a2) ^ 2 := pow_pos (sub_pos.2 T.a2_lt) 2
  set k := (T'.b2 * (1 - T'.b2) - T.b2 * (1 - T.b2)) / (T.b2 - T.a2) ^ 2 with hk
  have hkpos : 0 < k := div_pos (sub_pos.2 hn) hdp
  have e0 : T'.cost1 r = T.cost1 r := by unfold cost1; rw [ha1, hb1, h1]
  have e1 : T'.cost2 r - T.cost2 r = r / 2 * T.psi1 ^ 2 * k := by
    unfold cost2; rw [hd, h1, hk]; field_simp; ring
  have e2 : T'.costBoth r - T.costBoth r = r / 2 * (T.psi2 - T.psi1) ^ 2 * k := by
    unfold costBoth; rw [hd, h1, h2, ha1, hb1, hk]; field_simp; ring
  have q1 : T.psi1 ^ 2 < (T.psi2 - T.psi1) ^ 2 := by nlinarith [T.psi1_pos]
  have k1 : 0 < r / 2 * T.psi1 ^ 2 * k :=
    mul_pos (mul_pos (by linarith) (pow_pos T.psi1_pos 2)) hkpos
  have k2 := mul_pos (mul_pos (by linarith : 0 < r / 2) (sub_pos.2 q1)) hkpos
  have k3 : r / 2 * T.psi1 ^ 2 * k < r / 2 * (T.psi2 - T.psi1) ^ 2 * k := by linarith
  refine ⟨e0, by linarith, by linarith, fun B1 B2 => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, c⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

/-- **Aggregate measures of performance** (Laffont-Martimort, p. 211). At the optimum the two
intermediate utility levels differ by `Δψ (1/Δπ¹ - 1/Δπ²)`. So a contract that cannot distinguish
which task succeeded reaches the least cost only if `Δπ¹ = Δπ²`; otherwise every such contract that
induces both efforts costs strictly more. -/
theorem claim_5_aggregate (hs : 2 * T.psi1 < T.psi2) {v : Bool × Bool → ℝ}
    (hv : v = fun o => T.psi2 + (T.psi2 - T.psi1) *
      ((if o.1 then (1 - T.b1) / (T.b1 - T.a1) else -(T.b1 / (T.b1 - T.a1))) +
        if o.2 then (1 - T.b2) / (T.b2 - T.a2) else -(T.b2 / (T.b2 - T.a2))))
    (hl : -(1 / r) ≤ v (false, false)) :
    v (true, false) - v (false, true) =
        (T.psi2 - T.psi1) * (1 / (T.b1 - T.a1) - 1 / (T.b2 - T.a2)) ∧
      (v (true, false) = v (false, true) ↔ T.b1 - T.a1 = T.b2 - T.a2) ∧
      (T.b1 - T.a1 < T.b2 - T.a2 → v (false, true) < v (true, false)) ∧
      (T.b1 - T.a1 ≠ T.b2 - T.a2 → ∀ w, T.table.LevelFeasible (quadUtility r hr) 0 (true, true) w →
        w (true, false) = w (false, true) →
          T.costBoth r < T.table.mean (true, true) fun o => (quadUtility r hr).h (w o)) := by
  obtain ⟨g1, g2, g3, -⟩ := T.proposition_5_7 (r := r) (hr := hr) hs hv hl
  have d1 := sub_pos.2 T.a1_lt
  have d2 := sub_pos.2 T.a2_lt
  have hD := sub_pos.2 T.psi_lt
  have e : v (true, false) - v (false, true) =
      (T.psi2 - T.psi1) * (1 / (T.b1 - T.a1) - 1 / (T.b2 - T.a2)) := by
    rw [hv]; simp only [ite_true, Bool.false_eq_true, ite_false]; field_simp; ring
  have e2 : v (true, false) = v (false, true) ↔ T.b1 - T.a1 = T.b2 - T.a2 := by
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right hD.ne', sub_eq_zero,
      one_div, one_div, inv_inj]
  refine ⟨e, e2, fun h => ?_, fun hne w hw hww => ?_⟩
  · have := mul_pos hD (sub_pos.2 (one_div_lt_one_div_of_lt d1 h))
    linarith
  · have h1 := g1.2 w hw
    rw [g3] at h1
    refine lt_of_le_of_ne h1 fun heq => hne (e2.1 ?_)
    have h2 := g2 w ⟨hw, fun w' hw' => by
      rw [← heq]; have := g1.2 w' hw'; rwa [g3] at this⟩
    rw [← h2]; exact hww

/-- The numbers of `figure_5_7_instance`: task 2 has the same effect of effort as task 1 and a
probability of success `q` with effort. -/
noncomputable def asymExample (q : ℝ) (h1 : 1 / 4 ≤ q) (h2 : q < 1) : TwoTasks where
  a1 := 1 / 4
  b1 := 1 / 2
  a2 := q - 1 / 4
  b2 := q
  psi1 := 1
  psi2 := 3
  a1_nonneg := by norm_num
  a1_lt := by norm_num
  b1_lt := by norm_num
  a2_nonneg := by linarith
  a2_lt := by linarith
  b2_lt := h2
  psi1_pos := by norm_num
  psi_lt := by norm_num

/-- The assumptions of Figure 5.7 and of the comparison with a noisier second task hold for
`π₁² = 3/4` and `π₁² = 1/2`, with `r = 1/100`. -/
theorem figure_5_7_instance :
    let T := asymExample (3 / 4) (by norm_num) (by norm_num)
    let T' := asymExample (1 / 2) (by norm_num) (by norm_num)
    2 * T.psi1 < T.psi2 ∧
      -(1 / (1 / 100 : ℝ)) ≤ T.psi2 - (T.psi2 - T.psi1) *
        (T.b1 / (T.b1 - T.a1) + T.b2 / (T.b2 - T.a2)) ∧
      T'.b2 - T'.a2 = T.b2 - T.a2 ∧ T.b2 * (1 - T.b2) < T'.b2 * (1 - T'.b2) := by
  simp only [asymExample]
  norm_num

end TwoTasks

namespace SymTasks

variable (M : SymTasks)

/-- The agency cost per task, `r ψ₁² π₁ (1 - π₁)/(2 Δπ²)`, of (5.47). -/
noncomputable def agency (r : ℝ) : ℝ := r * M.psi1 ^ 2 * (M.p1 * (1 - M.p1)) / (2 * M.dp ^ 2)

variable {M}

/-- **The second-best efforts for symmetric tasks** in all regimes: the least costs are
`h(ψ₁) + r ψ₁² π₁ (1 - π₁)/(2 Δπ²)` for one effort, (5.47)-(5.48), and that of `optLevels` for two;
both efforts are optimal iff `Δπ ΔS ≥ max(C₂/2, C₂ - C₁)`, one iff `C₁ ≤ Δπ ΔS ≤ C₂ - C₁`. -/
theorem quad_second_best (hl : -(1 / r) ≤ M.optLevels (false, false))
    (hl1 : -(1 / r) ≤ M.psi1 - M.psi1 * (M.p1 / M.dp)) (S : Pair) :
    let C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    let C1 := (quadUtility r hr).h M.psi1 + M.agency r
    ((∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, true) s) ↔
        max (C2 / 2) (C2 - C1) ≤ M.dp * (S.hi - S.lo)) ∧
      ((∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, false) s) ↔
        C1 ≤ M.dp * (S.hi - S.lo) ∧ M.dp * (S.hi - S.lo) ≤ C2 - C1) ∧
      ((∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (false, false) s) ↔
        M.dp * (S.hi - S.lo) ≤ min C1 (C2 / 2)) := by
  intro C2 C1
  obtain ⟨a1, a2⟩ := M.two.equation_5_62 (hr := hr) hl1
  obtain ⟨b1, b2⟩ := M.two.equation_5_63 (hr := hr) hl1
  have c1 := (M.proposition_5_5 (hr := hr) hl).1
  obtain ⟨d1, d2⟩ := M.two.zero_isLevelMin (quadUtility_normalized hr)
  have e1 : M.two.cost1 r = C1 := rfl
  have e2 : M.two.cost2 r = C1 := rfl
  let v : Bool × Bool → Bool × Bool → ℝ := fun e =>
    if e = (true, true) then M.optLevels
    else if e = (true, false) then M.two.levels1 else if e = (false, true) then M.two.levels2
    else fun _ => 0
  have hv : ∀ e, M.table.IsLevelMin (quadUtility r hr) 0 e (v e) := by
    rintro ⟨e1, e2⟩
    cases e1 <;> cases e2
    · simpa [v] using d1
    · simpa [v] using b1
    · simpa [v] using a1
    · simpa [v] using c1
  refine second_best_choice (t := fun e o => (quadUtility r hr).h (v e o))
    (fun e => (EffortTable.isLevelMin_iff (hv e).1.1).2 (hv e)) ?_ ?_ ?_ ?_ S
  · simp [v, C2]
  · rw [← e1, ← a2]; simp [v]
  · rw [← e2, ← b2]; simp [v]
  · simpa [v] using d2

/-- **Equations (5.45)-(5.50)** (Laffont-Martimort, pp. 204-205): technologically unrelated tasks,
`ψ₂ = 2 ψ₁`. The first-best costs show participation diseconomies of scope, `C₂^FB = 2 C₁^FB +
r ψ₁²`; the second-best thresholds are the first-best ones plus the agency cost of one task, so that
the range of benefits with one effort has the same length `r ψ₁²`. -/
theorem equation_5_45_5_50 (h : M.psi2 = 2 * M.psi1) :
    let C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    let C1 := (quadUtility r hr).h M.psi1 + M.agency r
    let F2 := (quadUtility r hr).h M.psi2
    let F1 := (quadUtility r hr).h M.psi1
    F1 = M.psi1 + r * M.psi1 ^ 2 / 2 ∧ F2 - F1 = M.psi1 + 3 * r * M.psi1 ^ 2 / 2 ∧
      F2 - 2 * F1 = r * M.psi1 ^ 2 ∧ C2 = F2 + 2 * M.agency r ∧
      C2 - C1 = F2 - F1 + M.agency r ∧ C2 - 2 * C1 = F2 - 2 * F1 := by
  intro C2 C1 F2 F1
  have hd := M.dp_pos
  have e2 : C2 = F2 + 2 * M.agency r := by
    have := (M.equation_5_124_5_126 (hr := hr)).1 h.ge
    simp only [C2, this, F2, quadUtility, agency, h]
    field_simp; ring
  have e1 : C1 = F1 + M.agency r := rfl
  have f1 : F1 = M.psi1 + r * M.psi1 ^ 2 / 2 := rfl
  have f2 : F2 = 2 * M.psi1 + r * (2 * M.psi1) ^ 2 / 2 := by simp only [F2, h, quadUtility]
  refine ⟨f1, ?_, ?_, e2, ?_, ?_⟩ <;> linarith

/-- **Equations (5.51)-(5.56)** (Laffont-Martimort, pp. 206-207): substitutes. The first-best range
of benefits with one effort is nonempty by (5.52); the incremental cost of the second effort is
(5.54), above the cost (5.55) of the first; and the agency part of the incremental cost exceeds the
agency cost of one effort, (5.56), iff `ψ₂ > 2 ψ₁`. In the printed (5.55) and (5.56) the terms
`ψ²/2` stand for `ψ₁²/2`. -/
theorem equation_5_51_5_56 (h : 2 * M.psi1 < M.psi2) :
    let C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
    let C1 := (quadUtility r hr).h M.psi1 + M.agency r
    let F2 := (quadUtility r hr).h M.psi2
    let F1 := (quadUtility r hr).h M.psi1
    2 * F1 < F2 ∧ C2 = F2 + r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 ∧
      C2 - C1 = F2 - F1 + r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
        ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) ∧
      C1 < C2 - C1 ∧ M.agency r < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
        ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) := by
  intro C2 C1 F2 F1
  have hd := M.dp_pos
  have h1 := M.psi1_pos
  have hk : 0 < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 :=
    div_pos (mul_pos hr (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))) (pow_pos hd 2)
  have e2 : C2 = F2 + r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 :=
    (M.equation_5_124_5_126 (hr := hr)).1 h.le
  have ea : M.agency r = r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 * (M.psi1 ^ 2 / 2) := by
    unfold agency; field_simp
  have e1 : C1 = F1 + M.agency r := rfl
  have f1 : F1 = M.psi1 + r * M.psi1 ^ 2 / 2 := rfl
  have f2 : F2 = M.psi2 + r * M.psi2 ^ 2 / 2 := rfl
  have q1 : M.psi1 ^ 2 < (M.psi2 - M.psi1) ^ 2 := by nlinarith
  have q2 : (2 * M.psi1) ^ 2 < M.psi2 ^ 2 := by nlinarith
  have k1 := mul_pos hr (sub_pos.2 q2)
  have k2 := mul_pos hr (pow_pos h1 2)
  have hF : 2 * F1 < F2 := by rw [f1, f2]; linarith
  have e3 : r * (M.psi2 - M.psi1) ^ 2 * (M.p1 * (1 - M.p1)) / M.dp ^ 2 =
      r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 * (M.psi2 - M.psi1) ^ 2 := by ring
  have hag : M.agency r < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
      ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) := by
    rw [ea]; exact mul_lt_mul_of_pos_left (by linarith) hk
  have e4 : C2 - C1 = F2 - F1 + r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
      ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) := by
    rw [e2, e1, e3, ea]; ring
  exact ⟨hF, e2, e4, by rw [e4, e1]; linarith, hag⟩

/-- **Equation (5.56)**: the agency diseconomy of scope appears if and only if the tasks are
substitutes. -/
theorem equation_5_56_iff (hr : 0 < r) :
    M.agency r < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 *
      ((M.psi2 - M.psi1) ^ 2 - M.psi1 ^ 2 / 2) ↔ 2 * M.psi1 < M.psi2 := by
  have hd := M.dp_pos
  have hk : 0 < r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 :=
    div_pos (mul_pos hr (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))) (pow_pos hd 2)
  have ea : M.agency r = r * (M.p1 * (1 - M.p1)) / M.dp ^ 2 * (M.psi1 ^ 2 / 2) := by
    unfold agency; field_simp
  rw [ea, mul_lt_mul_iff_right₀ hk]
  have h1 := M.psi1_pos
  have h2 := M.psi_lt
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Proposition 5.6** (Laffont-Martimort, p. 208). For substitutes, under moral hazard, the
principal induces both efforts for fewer benefits than in the first best: whenever both efforts are
second-best optimal they are first-best optimal, and there are benefits for which they are
first-best but not second-best optimal. The range of benefits with one effort is longer than in the
first best. -/
theorem proposition_5_6 (h : 2 * M.psi1 < M.psi2)
    (hl : -(1 / r) ≤ M.optLevels (false, false)) :
    (∀ S, (∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, true) s) →
        ∃ s, M.table.IsFirstBest (quadUtility r hr) 0 (ret S) (true, true) s) ∧
      (∃ S, (∃ s, M.table.IsFirstBest (quadUtility r hr) 0 (ret S) (true, true) s) ∧
        ¬ ∃ s, M.table.IsSecondBest (quadUtility r hr) 0 (ret S) (true, true) s) ∧
      (quadUtility r hr).h M.psi2 - 2 * (quadUtility r hr).h M.psi1 <
        (M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)) -
          2 * ((quadUtility r hr).h M.psi1 + M.agency r) := by
  have hd := M.dp_pos
  have hr0 : -(1 / r) < 0 := neg_lt_zero.2 (by positivity)
  have l1 : M.psi1 ∈ (quadUtility r hr).levels := Set.mem_Ici.2 (by linarith [M.psi1_pos])
  have l2 : M.psi2 ∈ (quadUtility r hr).levels := Set.mem_Ici.2 (by linarith [M.psi2_pos])
  have hl1 : -(1 / r) ≤ M.psi1 - M.psi1 * (M.p1 / M.dp) := by
    refine (M.two.lowest_one h.le ?_).1
    rw [M.equation_5_111_5_113 h.le, sym_ff] at hl
    refine hl.trans (le_of_eq ?_)
    simp only [two, dp]; ring
  obtain ⟨a, b, c, d, e⟩ := M.equation_5_51_5_56 (hr := hr) h
  have hF := fun S => (M.first_best_choice (quadUtility_normalized hr) l1 l2 S).1
  have hS := fun S => (M.quad_second_best (hr := hr) hl hl1 S).1
  have hag : 0 < M.agency r := div_pos (mul_pos (mul_pos hr (pow_pos M.psi1_pos 2))
    (mul_pos M.p1_pos (sub_pos.2 M.p1_lt))) (by positivity)
  set C2 := M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)
  set F2 := (quadUtility r hr).h M.psi2
  set F1 := (quadUtility r hr).h M.psi1
  refine ⟨fun S hs => (hF S).2 ?_, ⟨⟨(F2 - F1) / M.dp, 0⟩, (hF _).2 ?_, fun hs => ?_⟩, by linarith⟩
  · have h1 := (max_le_iff.1 ((hS S).1 hs)).2
    exact max_le (by linarith) (by linarith)
  · rw [sub_zero, mul_div_cancel₀ _ hd.ne']
    exact max_le (by linarith) le_rfl
  · have h1 := (max_le_iff.1 ((hS _).1 hs)).2
    rw [sub_zero, mul_div_cancel₀ _ hd.ne'] at h1
    linarith

/-- **The remark on complements** (Laffont-Martimort, p. 208): for `ψ₂ < 2 ψ₁`, in both regimes of
Proposition 5.5, the agency cost of inducing both efforts is below twice that of one effort. -/
theorem claim_5_economies (h : M.psi2 < 2 * M.psi1) :
    (M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)) -
      (quadUtility r hr).h M.psi2 < 2 * M.agency r := by
  have hx := M.info_pos
  have h1 := M.psi1_pos
  have h2 := M.psi_lt
  have hd := M.dp_pos
  have hq : 0 < M.p1 * (1 - M.p1) := mul_pos M.p1_pos (sub_pos.2 M.p1_lt)
  have hC : (M.table.mean (true, true) fun o => (quadUtility r hr).h (M.optLevels o)) =
      M.psi2 + r * M.psi2 ^ 2 / 2 + r / 2 * (M.optA ^ 2 * M.info + M.optA ^ 2 * M.info +
        M.optB ^ 2 * (M.info * M.info)) := TwoTasks.contract_cost _ _ _ _
  have hF : (quadUtility r hr).h M.psi2 = M.psi2 + r * M.psi2 ^ 2 / 2 := rfl
  have ea : 2 * M.agency r = r / 2 * (2 * M.psi1 ^ 2 / M.info) := by
    have := M.p1_pos.ne'
    have := (sub_pos.2 M.p1_lt).ne'
    unfold agency info; field_simp
  rw [hC, hF, ea, add_sub_cancel_left]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  rw [lt_div_iff₀ hx]
  rcases le_or_gt ((M.info + 2) * M.psi1) ((M.info + 1) * M.psi2) with h3 | h3
  · obtain ⟨a, b⟩ := M.opt_cases.2.1 h3 h
    rw [a, b]
    generalize M.info = x at *
    have e : (((M.psi2 - M.psi1) / x) ^ 2 * x + ((M.psi2 - M.psi1) / x) ^ 2 * x +
        ((M.psi2 - 2 * M.psi1) / x ^ 2) ^ 2 * (x * x)) * x =
        2 * (M.psi2 - M.psi1) ^ 2 + (M.psi2 - 2 * M.psi1) ^ 2 / x := by field_simp; ring
    rw [e]
    have k1 : (2 * M.psi1 - M.psi2) * (x + 1) ≤ x * M.psi1 := by linarith
    have k2 : (M.psi2 - 2 * M.psi1) ^ 2 / x ≤ (2 * M.psi1 - M.psi2) * M.psi1 := by
      rw [div_le_iff₀ hx]
      have hp : 0 < 2 * M.psi1 - M.psi2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left k1 hp.le, mul_pos hp hp, mul_pos (mul_pos hp hp) hx]
    nlinarith
  · obtain ⟨a, b⟩ := M.opt_cases.2.2 h3
    rw [a, b]
    generalize M.info = x at *
    have e : ((M.psi2 / (x * (x + 2))) ^ 2 * x + (M.psi2 / (x * (x + 2))) ^ 2 * x +
        (-(M.psi2 / (x * (x + 2)))) ^ 2 * (x * x)) * x = M.psi2 ^ 2 / (x + 2) := by
      field_simp; ring
    rw [e, div_lt_iff₀ (by linarith)]
    have := mul_pos hx (pow_pos h1 2)
    nlinarith

end SymTasks

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The interlinking of agrarian contracts

Laffont and Martimort, Section 5.3.5 (pp. 213-216). A tenant chooses an effort in `{0, 1}` and an
investment in `{0, I}`; the investment costs `K = (1 + R) I` in money, so that it enters inside the
utility of consumption.

* `Tenancy`: the technology with the complementarity (5.68).
* `Tenancy.equation_5_64_5_65`: with a verifiable investment the optimal contract is that of
  Chapter 4 shifted up by the cost of the investment.
* `Tenancy.equation_5_69`: at this contract the agent exerts no effort if he does not invest, so
  that (5.66) is more stringent than (5.67).
* `Tenancy.claim_5_interlinking`: with an unverifiable investment the same contract is optimal if
  it satisfies (5.66), and otherwise inducing both choices costs strictly more.
* `claim_5_interlinking_instance`: both cases occur, for a small and for a large cost.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The technology of p. 214: `q11`, `q01`, `q10`, `q00` are the probabilities of the high output
`π(1, I)`, `π(0, I)`, `π(1, 0)`, `π(0, 0)`. Effort and investment both raise the probability, and
the investment raises the effect of effort, (5.68). -/
structure Tenancy where
  /-- `π(1, I)`. -/
  q11 : ℝ
  /-- `π(0, I)`. -/
  q01 : ℝ
  /-- `π(1, 0)`. -/
  q10 : ℝ
  /-- `π(0, 0)`. -/
  q00 : ℝ
  /-- The disutility of effort. -/
  psi : ℝ
  q00_nonneg : 0 ≤ q00
  effort0 : q00 < q10
  invest0 : q00 < q01
  invest1 : q10 < q11
  q11_lt : q11 < 1
  complements : q10 - q00 < q11 - q01
  psi_pos : 0 < psi

/-- A strictly concave function increases less over an interval that lies further to the right. -/
theorem increment_lt_of_strictConcave {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ s f)
    {x y K : ℝ} (hxy : x < y) (hK : 0 < K) (hx : x ∈ s) (hy : y + K ∈ s) :
    f (y + K) - f (x + K) < f y - f x := by
  have hd : 0 < y - x + K := by linarith
  have ha : 0 < (y - x) / (y - x + K) := div_pos (sub_pos.2 hxy) hd
  have hb : 0 < K / (y - x + K) := div_pos hK hd
  have hab : (y - x) / (y - x + K) + K / (y - x + K) = 1 := by field_simp
  have hne : x ≠ y + K := by linarith
  have h1 := hf.2 hx hy hne ha hb hab
  have h2 := hf.2 hx hy hne hb ha (by linarith)
  have e1 : (y - x) / (y - x + K) * x + K / (y - x + K) * (y + K) = x + K := by field_simp; ring
  have e2 : K / (y - x + K) * x + (y - x) / (y - x + K) * (y + K) = y := by field_simp; ring
  simp only [smul_eq_mul, e1, e2] at h1 h2
  have h3 : (y - x) / (y - x + K) * f x + K / (y - x + K) * f x = f x := by
    rw [← add_mul, hab, one_mul]
  have h4 : (y - x) / (y - x + K) * f (y + K) + K / (y - x + K) * f (y + K) = f (y + K) := by
    rw [← add_mul, hab, one_mul]
  linarith

namespace Tenancy

variable (T : Tenancy)

/-- The effort problem given the investment, a model of Chapter 4. -/
def invested : Binary where
  p0 := T.q01
  p1 := T.q11
  psi := T.psi
  p0_nonneg := T.q00_nonneg.trans T.invest0.le
  p0_lt_p1 := by linarith [T.complements, T.effort0]
  p1_lt_one := T.q11_lt
  psi_pos := T.psi_pos

/-- What the tenant keeps after paying the cost `K` of the investment. -/
def net (K : ℝ) (t : Pair) : Pair := t.map fun x => x - K

/-- The contracts with a verifiable investment: (5.64) and (5.65). -/
def Verifiable (U : Utility) (K : ℝ) (t : Pair) : Prop :=
  (net K t).InSet U.transfers ∧
    ((net K t).map U.u).mean T.q01 ≤ ((net K t).map U.u).mean T.q11 - T.psi ∧
    0 ≤ ((net K t).map U.u).mean T.q11 - T.psi

/-- The contracts with an unverifiable investment: also (5.66) and (5.67), the deviations to no
investment, without and with effort. The payments must be admissible without the cost too. -/
def Unverifiable (U : Utility) (K : ℝ) (t : Pair) : Prop :=
  T.Verifiable U K t ∧ t.InSet U.transfers ∧
    (t.map U.u).mean T.q00 ≤ ((net K t).map U.u).mean T.q11 - T.psi ∧
    (t.map U.u).mean T.q10 - T.psi ≤ ((net K t).map U.u).mean T.q11 - T.psi

variable {T} {U : Utility} {K : ℝ}

theorem verifiable_iff {t : Pair} :
    T.Verifiable U K t ↔ T.invested.IncentiveFeasible U 0 (net K t) := Iff.rfl

theorem net_mean (K p : ℝ) (t : Pair) : (net K t).mean p = t.mean p - K := by
  simp only [net, Pair.map, Pair.mean]; ring

/-- The optimal contract with a verifiable investment: that of Chapter 4 plus the cost. -/
noncomputable def verContract (T : Tenancy) (U : Utility) (K : ℝ) : Pair :=
  (T.invested.bindingContract U 0).map fun x => x + K

theorem net_verContract : net K (T.verContract U K) = T.invested.bindingContract U 0 := by
  ext <;> simp [net, verContract, Pair.map]

/-- **The benchmark (5.64)-(5.65)** (Laffont-Martimort, p. 214): with a verifiable investment one
contract, and no other, induces effort at the least cost, which is the cost of Chapter 4 plus the
cost `K` of the investment. -/
theorem equation_5_64_5_65 (hU : U.RiskAverse)
    (hb : (T.invested.binding 0).InSet U.levels) :
    T.Verifiable U K (T.verContract U K) ∧
      (∀ t, T.Verifiable U K t → (T.verContract U K).mean T.q11 ≤ t.mean T.q11) ∧
      (∀ t, T.Verifiable U K t → t.mean T.q11 ≤ (T.verContract U K).mean T.q11 →
        t = T.verContract U K) ∧
      (T.verContract U K).mean T.q11 = T.invested.secondBestCost U 0 + K := by
  obtain ⟨h1, h2, -⟩ := Binary.proposition_4_4 hU hb
  have e : ∀ t : Pair, t.mean T.q11 = (net K t).mean T.invested.p1 + K := fun t => by
    rw [net_mean]; simp [invested]
  have hle : ∀ t, T.Verifiable U K t → (T.verContract U K).mean T.q11 ≤ t.mean T.q11 := by
    intro t ht
    have := h1.2 _ (verifiable_iff.1 ht)
    rw [e, e t, net_verContract]; linarith
  refine ⟨?_, hle, fun t ht hc => ?_, ?_⟩
  · rw [verifiable_iff, net_verContract]; exact h1.1
  · have h3 := h2 (net K t) ⟨verifiable_iff.1 ht, fun c hc' => by
      have := h1.2 c hc'
      rw [e, e (T.verContract U K), net_verContract] at hc
      linarith⟩
    ext
    · have := congrArg Pair.hi h3
      simp only [net, Pair.map] at this
      simp only [verContract, Pair.map]; linarith
    · have := congrArg Pair.lo h3
      simp only [net, Pair.map] at this
      simp only [verContract, Pair.map]; linarith
  · rw [e, net_verContract]; rfl

/-- **Equation (5.69)** (Laffont-Martimort, p. 215). At the contract that is optimal with a
verifiable investment, `u(t̄) - u(t̲) < ψ/Δπ(I) < ψ/Δπ(0)`: the agent who does not invest exerts no
effort, so that the deviation in (5.66) is more attractive than the one in (5.67). The first
inequality uses `t̄ > t̲`, printed as `t̲ > t̲`. -/
theorem equation_5_69 (hU : U.RiskAverse) (hb : (T.invested.binding 0).InSet U.levels)
    (hK : 0 < K) (ht : (T.verContract U K).InSet U.transfers) :
    let t := T.verContract U K
    t.lo < t.hi ∧ U.u t.hi - U.u t.lo < U.u (t.hi - K) - U.u (t.lo - K) ∧
      U.u (t.hi - K) - U.u (t.lo - K) = T.psi / (T.q11 - T.q01) ∧
      T.psi / (T.q11 - T.q01) < T.psi / (T.q10 - T.q00) ∧
      (t.map U.u).mean T.q10 - T.psi < (t.map U.u).mean T.q00 := by
  intro t
  have hlt := (U.h_lt_iff hb.2 hb.1).2 (T.invested.binding_lt 0)
  have h1 : t.lo < t.hi := by
    change U.h (T.invested.binding 0).lo + K < U.h (T.invested.binding 0).hi + K
    linarith
  have e1 : t.hi - K = U.h (T.invested.binding 0).hi := by
    change U.h (T.invested.binding 0).hi + K - K = _; ring
  have e2 : t.lo - K = U.h (T.invested.binding 0).lo := by
    change U.h (T.invested.binding 0).lo + K - K = _; ring
  have h2 := increment_lt_of_strictConcave hU.u_strictConcave (x := t.lo - K) (y := t.hi - K)
    (K := K) (by linarith) hK (by rw [e2]; exact U.h_mem _ hb.2)
    (by rw [sub_add_cancel]; exact ht.1)
  rw [sub_add_cancel, sub_add_cancel] at h2
  have h3 : U.u (t.hi - K) - U.u (t.lo - K) = T.psi / (T.q11 - T.q01) := by
    rw [e1, e2, U.u_h _ hb.1, U.u_h _ hb.2]
    simp only [Binary.binding, invested, Binary.dp]; ring
  have hd := sub_pos.2 T.effort0
  have h4 : T.psi / (T.q11 - T.q01) < T.psi / (T.q10 - T.q00) :=
    div_lt_div_of_pos_left T.psi_pos hd T.complements
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h5 : (T.q10 - T.q00) * (U.u t.hi - U.u t.lo) < T.psi := by
    rw [mul_comm, ← lt_div_iff₀ hd]; linarith
  simp only [Pair.map, Pair.mean]; linarith

/-- **The benefit of interlinking** (Laffont-Martimort, p. 215). If the contract that is optimal
with a verifiable investment satisfies (5.66), it satisfies (5.67) and it stays the only optimal one
when the investment is not verifiable. If it violates (5.66), that is if the double deviation gives
the agent a positive utility, then every contract that induces effort and an unverifiable investment
costs strictly more. -/
theorem claim_5_interlinking (hU : U.RiskAverse) (hb : (T.invested.binding 0).InSet U.levels)
    (hK : 0 < K) (ht : (T.verContract U K).InSet U.transfers) :
    let t := T.verContract U K
    (T.Unverifiable U K t ↔ (t.map U.u).mean T.q00 ≤ 0) ∧
      ((t.map U.u).mean T.q00 ≤ 0 → ∀ s, T.Unverifiable U K s →
        t.mean T.q11 ≤ s.mean T.q11 ∧ (s.mean T.q11 ≤ t.mean T.q11 → s = t)) ∧
      (0 < (t.map U.u).mean T.q00 → ∀ s, T.Unverifiable U K s → t.mean T.q11 < s.mean T.q11) := by
  intro t
  obtain ⟨h1, h2, h3, -⟩ := equation_5_64_5_65 (K := K) hU hb
  have h4 := (equation_5_69 hU hb hK ht).2.2.2.2
  have h5 : ((net K t).map U.u).mean T.q11 - T.psi = 0 := by
    rw [show net K t = T.invested.bindingContract U 0 from net_verContract]
    exact (Binary.proposition_4_4 hU hb).2.2.2.1
  have h6 : T.Unverifiable U K t ↔ (t.map U.u).mean T.q00 ≤ 0 := by
    refine ⟨fun h => h5 ▸ h.2.2.1, fun h => ⟨h1, ht, by rw [h5]; exact h, ?_⟩⟩
    rw [h5]; exact h4.le.trans h
  refine ⟨h6, fun _ s hs => ⟨h2 s hs.1, h3 s hs.1⟩, fun h s hs => ?_⟩
  refine lt_of_le_of_ne (h2 s hs.1) fun heq => ?_
  have h7 := h3 s hs.1 heq.ge
  rw [h7] at hs
  exact absurd (h6.1 hs) (not_le.2 h)

/-- The technology of `claim_5_interlinking_instance`. -/
noncomputable def example1 : Tenancy where
  q11 := 3 / 4
  q01 := 1 / 4
  q10 := 1 / 2
  q00 := 1 / 8
  psi := 1
  q00_nonneg := by norm_num
  effort0 := by norm_num
  invest0 := by norm_num
  invest1 := by norm_num
  q11_lt := by norm_num
  complements := by norm_num
  psi_pos := by norm_num

/-- **Both cases occur** with `u(t) = log(1 + t)`: for every technology, if the cost of the
investment is at least 1 the double deviation is profitable at the contract with a verifiable
investment, and for all small costs it is not. -/
theorem claim_5_interlinking_instance (T : Tenancy) :
    (∀ K, 0 < K → (T.verContract logUtility K).InSet logUtility.transfers) ∧
      (∀ K, 1 ≤ K → 0 < ((T.verContract logUtility K).map logUtility.u).mean T.q00) ∧
      ∃ K0 : ℝ, 0 < K0 ∧ ∀ K, 0 < K → K < K0 →
        ((T.verContract logUtility K).map logUtility.u).mean T.q00 < 0 := by
  have hv : ∀ K, T.verContract logUtility K =
      ⟨Real.exp (T.invested.binding 0).hi - 1 + K, Real.exp (T.invested.binding 0).lo - 1 + K⟩ :=
    fun K => rfl
  have p1 := Real.exp_pos (T.invested.binding 0).hi
  have p2 := Real.exp_pos (T.invested.binding 0).lo
  have h00 := T.q00_nonneg
  have h01 : T.q00 < 1 := by linarith [T.invest1, T.effort0, T.q11_lt]
  refine ⟨fun K hK => ?_, fun K hK => ?_, ?_⟩
  · rw [hv]
    constructor
    · change -1 < Real.exp (T.invested.binding 0).hi - 1 + K; linarith
    · change -1 < Real.exp (T.invested.binding 0).lo - 1 + K; linarith
  · rw [hv]
    have a1 : 0 < Real.log (1 + (Real.exp (T.invested.binding 0).hi - 1 + K)) :=
      Real.log_pos (by linarith)
    have a2 : 0 < Real.log (1 + (Real.exp (T.invested.binding 0).lo - 1 + K)) :=
      Real.log_pos (by linarith)
    change 0 < T.q00 * Real.log _ + (1 - T.q00) * Real.log _
    have := mul_nonneg h00 a1.le
    have := mul_pos (sub_pos.2 h01) a2
    linarith
  · let F : ℝ → ℝ := fun K => T.q00 * Real.log (Real.exp (T.invested.binding 0).hi + K) +
      (1 - T.q00) * Real.log (Real.exp (T.invested.binding 0).lo + K)
    have hF : ContinuousAt F 0 := by
      refine (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log ?_)).add
        (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log ?_))
      · change Real.exp _ + 0 ≠ 0; rw [add_zero]; exact p1.ne'
      · change Real.exp _ + 0 ≠ 0; rw [add_zero]; exact p2.ne'
    have hF0 : F 0 < 0 := by
      simp only [F, add_zero, Real.log_exp]
      obtain ⟨b1, b2⟩ := T.invested.binding_constraints 0
      have b3 := T.invested.binding_lt 0
      have b4 : (T.invested.binding 0).mean T.q01 = 0 := by
        have : (T.invested.binding 0).mean T.q01 =
          (T.invested.binding 0).mean T.invested.p1 - T.invested.psi := b1
        rw [this]; exact b2
      simp only [Pair.mean] at b4
      have := mul_pos (sub_pos.2 T.invest0) (sub_pos.2 b3)
      linarith
    obtain ⟨d, hd, hd2⟩ := Metric.eventually_nhds_iff.1 (hF.eventually_lt_const hF0)
    refine ⟨d, hd, fun K hK hKd => ?_⟩
    have h5 := hd2 (y := K) (by rw [Real.dist_eq, sub_zero, abs_of_pos hK]; exact hKd)
    rw [hv]
    have e1 : 1 + (Real.exp (T.invested.binding 0).hi - 1 + K) =
      Real.exp (T.invested.binding 0).hi + K := by ring
    have e2 : 1 + (Real.exp (T.invested.binding 0).lo - 1 + K) =
      Real.exp (T.invested.binding 0).lo + K := by ring
    change T.q00 * Real.log (1 + _) + (1 - T.q00) * Real.log (1 + _) < 0
    rw [e1, e2]; exact h5

end Tenancy

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Vertical integration and incentives

Laffont and Martimort, Section 5.3.5 (pp. 216-219). A maintenance effort raises the value of an
asset by `V`, which goes to the owner of the asset and cannot be shared. The agent also chooses a
productive effort with a verifiable return. One effort costs `ψ₁`, both cost `ψ₂ > 2 ψ₁`.

* `Ownership.principal`, `Ownership.agent`: the two problems as models of Chapter 4, with the
  disutility `ψ₁` and with the disutility `ψ₂ - ψ₁` and the reservation utility `ψ₁`.
* `Ownership.equation_5_70`, `equation_5_71_5_74`, `equation_5_75`: the least costs under each
  ownership and the rule for the productive effort.
* `Ownership.claim_5_costlier`: productive effort is dearer when the agent owns the asset.
* `Ownership.equation_5_76_5_77` and `Ownership.claim_5_high_powered`: incentives are higher powered
  when the agent owns the asset, for every convex inverse utility and not only for small `r`.
* `Ownership.claim_5_agent_owns`: the agent should own the asset if `V` is large.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The technology of p. 216; the two efforts are substitutes. -/
structure Ownership where
  /-- The probability of the high return without the productive effort. -/
  p0 : ℝ
  /-- The probability of the high return with the productive effort. -/
  p1 : ℝ
  /-- The disutility of one effort. -/
  psi1 : ℝ
  /-- The disutility of both efforts. -/
  psi2 : ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt : p0 < p1
  p1_lt : p1 < 1
  psi1_pos : 0 < psi1
  substitutes : 2 * psi1 < psi2

namespace Ownership

variable (O : Ownership)

/-- The principal owns the asset: the agent does not maintain it, and the productive effort costs
`ψ₁`. -/
def principal : Binary where
  p0 := O.p0
  p1 := O.p1
  psi := O.psi1
  p0_nonneg := O.p0_nonneg
  p0_lt_p1 := O.p0_lt
  p1_lt_one := O.p1_lt
  psi_pos := O.psi1_pos

/-- The agent owns the asset and maintains it: the productive effort costs `ψ₂ - ψ₁` more, and the
utility before this cost must reach `ψ₁`. -/
def agent : Binary where
  p0 := O.p0
  p1 := O.p1
  psi := O.psi2 - O.psi1
  p0_nonneg := O.p0_nonneg
  p0_lt_p1 := O.p0_lt
  p1_lt_one := O.p1_lt
  psi_pos := by linarith [O.substitutes, O.psi1_pos]

/-- The agent's income from the transfers and from his asset. -/
def income (V : ℝ) (t : Pair) : Pair := t.map fun x => x + V

/-- The transfers that induce the productive effort of an agent who owns the asset and maintains it:
(5.71) and (5.72). -/
def AgentFeasible (U : Utility) (V : ℝ) (t : Pair) : Prop :=
  (income V t).InSet U.transfers ∧
    ((income V t).map U.u).mean O.p0 - O.psi1 ≤ ((income V t).map U.u).mean O.p1 - O.psi2 ∧
    0 ≤ ((income V t).map U.u).mean O.p1 - O.psi2

/-- The optimal transfers under the agent's ownership, p. 217. -/
noncomputable def agentContract (U : Utility) (V : ℝ) : Pair :=
  (O.agent.bindingContract U O.psi1).map fun x => x - V

variable {O} {U : Utility} {V r : ℝ}

theorem agentFeasible_iff {t : Pair} :
    O.AgentFeasible U V t ↔ O.agent.IncentiveFeasible U O.psi1 (income V t) := by
  unfold AgentFeasible Binary.IncentiveFeasible Binary.IC Binary.PC
  refine and_congr_right fun _ => and_congr ?_ ?_ <;> simp only [agent] <;>
    constructor <;> intro h <;> linarith

theorem income_agentContract : income V (O.agentContract U V) =
    O.agent.bindingContract U O.psi1 := by
  ext <;> simp [income, agentContract, Pair.map]

theorem income_mean (V p : ℝ) (t : Pair) : (income V t).mean p = t.mean p + V := by
  simp only [income, Pair.map, Pair.mean]; ring

/-- **Equation (5.70)** (Laffont-Martimort, p. 217): when the principal owns the asset, the
productive effort costs `ψ₁ + r ψ₁²/2 + r ψ₁² π₁ (1 - π₁)/(2 Δπ²)`; the first term is printed as
`ψ₁²`. It is induced iff the benefit `Δπ ΔS` covers this cost. -/
theorem equation_5_70 (hr : 0 < r) (hrange : O.p0 / (O.p1 - O.p0) * O.psi1 ≤ 1 / r) (S : Pair) :
    let B := O.principal
    let C := O.psi1 + r * O.psi1 ^ 2 / 2 +
      r * O.psi1 ^ 2 * (O.p1 * (1 - O.p1)) / (2 * (O.p1 - O.p0) ^ 2)
    B.IsCostMin (quadUtility r hr) 0 (B.bindingContract (quadUtility r hr) 0) ∧
      B.secondBestCost (quadUtility r hr) 0 = C ∧
      ((∃ c, B.IsSecondBest (quadUtility r hr) 0 S true c) ↔
        C ≤ (O.p1 - O.p0) * (S.hi - S.lo)) := by
  intro B C
  obtain ⟨h1, h2⟩ := equation_4_37 hr B hrange
  have hn := quadUtility_normalized hr
  refine ⟨h1, h2, ?_⟩
  have h3 := (Binary.second_best_effort hn.zero_level h1 S).1
  rw [hn.h_zero, sub_zero, ← Binary.secondBestCost_eq, h2] at h3
  exact h3

/-- **Equations (5.71)-(5.73)** (Laffont-Martimort, p. 217): when the agent owns the asset and
maintains it, exactly one contract induces the productive effort at the least cost, the two
constraints bind, and the expected transfer is `C₂^SB - V`. -/
theorem equation_5_71_5_73 (hU : U.RiskAverse) (hb : (O.agent.binding O.psi1).InSet U.levels) :
    O.AgentFeasible U V (O.agentContract U V) ∧
      (∀ t, O.AgentFeasible U V t → (O.agentContract U V).mean O.p1 ≤ t.mean O.p1) ∧
      (∀ t, O.AgentFeasible U V t → t.mean O.p1 ≤ (O.agentContract U V).mean O.p1 →
        t = O.agentContract U V) ∧
      (O.agentContract U V).mean O.p1 = O.agent.secondBestCost U O.psi1 - V := by
  obtain ⟨h1, h2, -⟩ := Binary.proposition_4_4 hU hb
  have e : ∀ t : Pair, t.mean O.p1 = (income V t).mean O.agent.p1 - V := fun t => by
    rw [income_mean]; simp [agent]
  refine ⟨?_, fun t ht => ?_, fun t ht hc => ?_, ?_⟩
  · rw [agentFeasible_iff, income_agentContract]; exact h1.1
  · have := h1.2 _ (agentFeasible_iff.1 ht)
    rw [e, e t, income_agentContract]; linarith
  · have h3 := h2 (income V t) ⟨agentFeasible_iff.1 ht, fun c hc' => by
      have := h1.2 c hc'
      rw [e, e (O.agentContract U V), income_agentContract] at hc
      linarith⟩
    ext
    · have := congrArg Pair.hi h3
      simp only [income, Pair.map] at this
      simp only [agentContract, Pair.map]; linarith
    · have := congrArg Pair.lo h3
      simp only [income, Pair.map] at this
      simp only [agentContract, Pair.map]; linarith
  · rw [e, income_agentContract]; rfl

/-- **Equation (5.74)** (Laffont-Martimort, p. 217): the cost `C₂^SB` with quadratic inverse
utility; the first term is `ψ₂`, printed as `ψ₂²`. -/
theorem equation_5_74 (hr : 0 < r) : O.agent.secondBestCost (quadUtility r hr) O.psi1 =
    O.psi2 + r * O.psi2 ^ 2 / 2 +
      r * (O.psi2 - O.psi1) ^ 2 * (O.p1 * (1 - O.p1)) / (2 * (O.p1 - O.p0) ^ 2) := by
  have hd := (sub_pos.2 O.p0_lt).ne'
  simp only [Binary.secondBestCost, quadUtility]
  rw [quad_cost]
  simp only [agent, Binary.dp]
  field_simp; ring

/-- **Maintenance** (pp. 216-217): if `V` is at least the agent's highest income at the optimal
contract, an owner who neglects the asset gets no more than the reservation utility, with or without
the productive effort. So the deviations that (5.71)-(5.72) leave out are not profitable. -/
theorem claim_5_maintenance (hn : U.Normalized) (hb : (O.agent.binding O.psi1).InSet U.levels)
    (hV : U.h (O.agent.binding O.psi1).hi ≤ V)
    (ht : (O.agentContract U V).InSet U.transfers) (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 ≤ c) : ((O.agentContract U V).map U.u).mean p - c ≤ 0 := by
  have h1 : (O.agentContract U V).hi ≤ 0 := sub_nonpos.2 hV
  have h2 : (O.agentContract U V).lo ≤ 0 := by
    have := (U.h_lt_iff hb.2 hb.1).2 (O.agent.binding_lt O.psi1)
    change U.h (O.agent.binding O.psi1).lo - V ≤ 0; linarith
  have u1 := U.u_strictMono.monotoneOn ht.1 hn.1 h1
  have u2 := U.u_strictMono.monotoneOn ht.2 hn.1 h2
  rw [hn.2] at u1 u2
  have a := mul_nonpos_of_nonneg_of_nonpos hp0 u1
  have b := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp1) u2
  simp only [Pair.map, Pair.mean]; linarith

/-- **Equation (5.75)** (Laffont-Martimort, p. 217): without the productive effort, the agent who
owns and maintains the asset accepts a wage if and only if it is at least `h(ψ₁) - V`; and the
principal prefers to induce the productive effort iff `Δπ ΔS ≥ C₂^SB - h(ψ₁)`. -/
theorem equation_5_75 (hl : O.psi1 ∈ U.levels) (S : Pair) :
    (∀ t, t + V ∈ U.transfers → (0 ≤ U.u (t + V) - O.psi1 ↔ U.h O.psi1 - V ≤ t)) ∧
      (S.mean O.p0 - (U.h O.psi1 - V) ≤
          S.mean O.p1 - (O.agent.secondBestCost U O.psi1 - V) ↔
        O.agent.secondBestCost U O.psi1 - U.h O.psi1 ≤ (O.p1 - O.p0) * (S.hi - S.lo)) := by
  constructor
  · intro t ht
    have := U.h_le_iff hl (U.u_mem _ ht)
    rw [U.h_u _ ht] at this
    constructor
    · intro h; linarith [this.2 (by linarith)]
    · intro h; linarith [this.1 (by linarith)]
  · have := S.mean_sub_mean O.p1 O.p0
    constructor <;> intro h <;> linarith

/-- **Productive effort is dearer under the agent's ownership** (p. 218):
`C₂^SB - C₁^FB > C₁^SB`, for the quadratic inverse utility and every `r > 0`. -/
theorem claim_5_costlier (hr : 0 < r) :
    O.psi1 + r * O.psi1 ^ 2 / 2 +
        r * O.psi1 ^ 2 * (O.p1 * (1 - O.p1)) / (2 * (O.p1 - O.p0) ^ 2) <
      O.agent.secondBestCost (quadUtility r hr) O.psi1 - (quadUtility r hr).h O.psi1 := by
  rw [equation_5_74 hr]
  have h1 := O.psi1_pos
  have h2 := O.substitutes
  have hk : 0 < O.p1 * (1 - O.p1) / (2 * (O.p1 - O.p0) ^ 2) :=
    div_pos (mul_pos (O.p0_nonneg.trans_lt O.p0_lt) (sub_pos.2 O.p1_lt))
      (mul_pos two_pos (pow_pos (sub_pos.2 O.p0_lt) 2))
  have q1 : O.psi1 ^ 2 < (O.psi2 - O.psi1) ^ 2 := by nlinarith
  have q2 : (2 * O.psi1) ^ 2 < O.psi2 ^ 2 := by nlinarith
  have k1 := mul_pos (mul_pos hr (sub_pos.2 q1)) hk
  have k2 := mul_pos hr (sub_pos.2 q2)
  have k3 := mul_pos hr (pow_pos h1 2)
  simp only [quadUtility]
  rw [mul_div_assoc (r * O.psi1 ^ 2), mul_div_assoc (r * (O.psi2 - O.psi1) ^ 2)]
  linarith

/-- **Equations (5.76)-(5.77)** (Laffont-Martimort, p. 218): the power of incentives under the two
ownership structures. -/
theorem equation_5_76_5_77 (hr : 0 < r) :
    (O.agentContract (quadUtility r hr) V).hi - (O.agentContract (quadUtility r hr) V).lo =
        (O.psi2 - O.psi1) / (O.p1 - O.p0) * (1 + r * ((1 - 2 * O.p0) * O.psi2 -
          (1 - 2 * O.p1) * O.psi1) / (2 * (O.p1 - O.p0))) ∧
      (O.principal.bindingContract (quadUtility r hr) 0).hi -
          (O.principal.bindingContract (quadUtility r hr) 0).lo =
        O.psi1 / (O.p1 - O.p0) * (1 + r * (1 - 2 * O.p0) * O.psi1 / (2 * (O.p1 - O.p0))) := by
  have hd := (sub_pos.2 O.p0_lt).ne'
  constructor <;> simp only [agentContract, Binary.bindingContract, Binary.binding, Pair.map, agent,
    principal, Binary.dp, quadUtility] <;> field_simp <;> ring

/-- **Higher-powered incentives under the agent's ownership** (p. 218): for every convex inverse
utility, in particular for every `r` and not only for small `r`, the difference between the two
payments is larger when the agent owns the asset. -/
theorem claim_5_high_powered (hb : (O.agent.binding O.psi1).InSet U.levels)
    (hb' : (O.principal.binding 0).InSet U.levels) :
    (O.principal.bindingContract U 0).hi - (O.principal.bindingContract U 0).lo <
      (O.agentContract U V).hi - (O.agentContract U V).lo := by
  have h1 := O.psi1_pos
  have h2 := O.substitutes
  have hd := sub_pos.2 O.p0_lt
  have hq := sub_pos.2 O.p1_lt
  have c1 := O.principal.binding_lt 0
  have c2 := O.agent.binding_lt O.psi1
  have s1 : O.psi1 / (O.p1 - O.p0) < (O.psi2 - O.psi1) / (O.p1 - O.p0) :=
    div_lt_div_of_pos_right (by linarith) hd
  have e1 : (O.principal.binding 0).hi - (O.principal.binding 0).lo = O.psi1 / (O.p1 - O.p0) := by
    simp only [Binary.binding, principal, Binary.dp]; ring
  have e2 : (O.agent.binding O.psi1).hi - (O.agent.binding O.psi1).lo =
      (O.psi2 - O.psi1) / (O.p1 - O.p0) := by
    simp only [Binary.binding, agent, Binary.dp]; ring
  have hhi : (O.principal.binding 0).hi < (O.agent.binding O.psi1).hi := by
    have := mul_lt_mul_of_pos_left s1 hq
    simp only [Binary.binding, principal, agent, Binary.dp]; linarith
  have m1 := (U.h_lt_iff hb'.1 hb.1).2 hhi
  have m2 := (U.h_lt_iff hb'.2 hb'.1).2 c1
  suffices h : U.h (O.principal.binding 0).hi - U.h (O.principal.binding 0).lo <
      U.h (O.agent.binding O.psi1).hi - U.h (O.agent.binding O.psi1).lo by
    change U.h (O.principal.binding 0).hi - U.h (O.principal.binding 0).lo <
      (U.h (O.agent.binding O.psi1).hi - V) - (U.h (O.agent.binding O.psi1).lo - V)
    linarith
  obtain ⟨l1, l2⟩ := hb
  obtain ⟨l3, l4⟩ := hb'
  generalize (O.principal.binding 0).hi = x' at *
  generalize (O.principal.binding 0).lo = x at *
  generalize (O.agent.binding O.psi1).hi = y' at *
  generalize (O.agent.binding O.psi1).lo = y at *
  rcases le_or_gt y x with hyx | hyx
  · have := (U.h_le_iff l2 l4).2 hyx
    linarith
  · -- the chord of the longer interval, further to the right, is steeper
    have k1 := U.h_convex.secant_mono l4 l3 l1 c1.ne' (c1.trans hhi).ne' hhi.le
    have k2 := U.h_convex.secant_mono l1 l4 l2 (c1.trans hhi).ne c2.ne hyx.le
    have k3 : (U.h y' - U.h x) / (y' - x) = (U.h x - U.h y') / (x - y') := by
      rw [← neg_sub (U.h x), ← neg_sub x, neg_div_neg_eq]
    have k4 : (U.h y' - U.h y) / (y' - y) = (U.h y - U.h y') / (y - y') := by
      rw [← neg_sub (U.h y), ← neg_sub y, neg_div_neg_eq]
    have k5 : (U.h x' - U.h x) / (x' - x) ≤ (U.h y' - U.h y) / (y' - y) := by
      rw [k4]; exact (k1.trans k3.le).trans k2
    have k6 : 0 < (U.h x' - U.h x) / (x' - x) := div_pos (sub_pos.2 m2) (sub_pos.2 c1)
    have k7 : (U.h x' - U.h x) / (x' - x) * (x' - x) = U.h x' - U.h x :=
      div_mul_cancel₀ _ (sub_pos.2 c1).ne'
    have k8 : (U.h y' - U.h y) / (y' - y) * (y' - y) = U.h y' - U.h y :=
      div_mul_cancel₀ _ (sub_pos.2 c2).ne'
    have k9 := mul_lt_mul_of_pos_left (by linarith : x' - x < y' - y) k6
    have k10 := mul_le_mul_of_nonneg_right k5 (sub_pos.2 c2).le
    linarith

/-- **The agent should own the asset when `V` is large** (p. 218). If `V` exceeds the cost `C₂^SB`,
the principal's payoff (5.73) or (5.75) under the agent's ownership exceeds what he gets when he
owns the asset, whatever productive effort he then induces. -/
theorem claim_5_agent_owns (hn : U.Normalized)
    (hb : (O.agent.binding O.psi1).InSet U.levels)
    (hb' : (O.principal.binding 0).InSet U.levels)
    (hV : O.agent.secondBestCost U O.psi1 < V) (S : Pair) :
    max (S.mean O.p1 - O.principal.secondBestCost U 0) (S.mean O.p0) <
      max (S.mean O.p1 - (O.agent.secondBestCost U O.psi1 - V))
        (S.mean O.p0 - (U.h O.psi1 - V)) := by
  have h1 := O.psi1_pos
  have h2 := O.substitutes
  -- both costs exceed the first-best cost
  obtain ⟨a1, a2⟩ := O.agent.binding_between O.psi1
  have hm : O.psi1 + O.agent.psi ∈ U.levels := U.mem_of_between hb.2 hb.1 a1.le a2.le
  obtain ⟨a3, a4⟩ := O.principal.binding_between 0
  have hm' : 0 + O.principal.psi ∈ U.levels := U.mem_of_between hb'.2 hb'.1 a3.le a4.le
  have hl1 : O.psi1 ∈ U.levels := by simpa [principal] using hm'
  have j1 : U.h (O.psi1 + O.agent.psi) ≤ O.agent.secondBestCost U O.psi1 := by
    have := (U.jensen_pair O.agent.p1_pos.le O.agent.p1_lt_one.le hb).2
    rwa [Binary.binding_mean] at this
  have j2 : U.h (0 + O.principal.psi) ≤ O.principal.secondBestCost U 0 := by
    have := (U.jensen_pair O.principal.p1_pos.le O.principal.p1_lt_one.le hb').2
    rwa [Binary.binding_mean] at this
  have j3 : U.h O.psi1 < U.h (O.psi1 + O.agent.psi) :=
    (U.h_lt_iff hl1 hm).2 (by linarith [O.agent.psi_pos])
  have j4 : 0 < U.h (0 + O.principal.psi) := by
    have := (U.h_lt_iff hn.zero_level hm').2 (by linarith [O.principal.psi_pos])
    rwa [hn.h_zero] at this
  exact max_lt_max (by linarith) (by linarith)

/-- An instance of the assumptions: `π₀ = 1/4`, `π₁ = 1/2`, `ψ₁ = 1`, `ψ₂ = 3`, `r = 1/50`; the
utility levels of both problems and, for `V = 8`, the transfers of the agent who owns the asset are
in the domain of the utility function. -/
noncomputable def example1 : Ownership where
  p0 := 1 / 4
  p1 := 1 / 2
  psi1 := 1
  psi2 := 3
  p0_nonneg := by norm_num
  p0_lt := by norm_num
  p1_lt := by norm_num
  psi1_pos := by norm_num
  substitutes := by norm_num

theorem example1_levels (hr : (0 : ℝ) < 1 / 50) :
    (example1.agent.binding example1.psi1).InSet (quadUtility (1 / 50) hr).levels ∧
      (example1.principal.binding 0).InSet (quadUtility (1 / 50) hr).levels ∧
      (quadUtility (1 / 50) hr).h (example1.agent.binding example1.psi1).hi ≤ 8 ∧
      (example1.agentContract (quadUtility (1 / 50) hr) 8).InSet
        (quadUtility (1 / 50) hr).transfers := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [example1, agent, principal, agentContract, Binary.bindingContract, Binary.binding,
      Binary.dp, Pair.map, quadUtility, Set.mem_Ici] <;> norm_num

end Ownership

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nonseparable utility and a slack participation constraint

Laffont and Martimort, Section 5.4.1 (pp. 219-222). The agent's utility is `u₀(t)` without and
`u₁(t) < u₀(t)` with effort. With `h₀ = u₀⁻¹` and `g = u₁ ∘ h₀` the constraints are (5.80)-(5.81).

* `NonSep.levelFeasible_iff`: the change of variables; `NonSep.risk`: every feasible contract pays
  more after a success; `NonSep.LevelFeasible.mix`: the feasible set is convex.
* `NonSep.claim_5_optimum`: there is exactly one optimal contract and its incentive constraint
  binds, for all concave `g`.
* `NonSep.claim_5_slope`: the slope of the incentive constraint; the chain of inequalities on p. 221
  has the two derivatives of `g` in the wrong order.
* `logNonSep`, `claim_5_rent`: with `u₀(t) = log(1 + t)` and `u₁(t) = log(1 + t) - k/(1 + t)` and
  `k` large the participation constraint is slack at the optimum: the agent keeps a rent.
* `claim_5_separable`: for `u₁ = u₀ - ψ` it binds, as in Figure 5.8.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- The agent of Section 5.4.1: `U` is his utility `u₀` of transfers without effort, with inverse
`h₀`, and `u1` is his utility with effort. Effort is costly, `u₁` increases, and `u₁` is a concave
transformation of `u₀`. -/
structure NonSep where
  /-- The probability of a success without effort. -/
  p0 : ℝ
  /-- The probability of a success with effort. -/
  p1 : ℝ
  /-- The utility of transfers without effort. -/
  U : Utility
  /-- The utility of transfers with effort. -/
  u1 : ℝ → ℝ
  p0_nonneg : 0 ≤ p0
  p0_lt : p0 < p1
  p1_lt : p1 < 1
  costly : ∀ t ∈ U.transfers, u1 t < U.u t
  mono : StrictMonoOn u1 U.transfers
  concave : ConcaveOn ℝ U.levels fun v => u1 (U.h v)

namespace NonSep

variable (N : NonSep)

/-- The transformation `g = u₁ ∘ h₀`. -/
def g (v : ℝ) : ℝ := N.u1 (N.U.h v)

/-- Incentive-feasible transfers, (5.78)-(5.79). -/
def Feasible (t : Pair) : Prop :=
  t.InSet N.U.transfers ∧ (t.map N.U.u).mean N.p0 ≤ (t.map N.u1).mean N.p1 ∧
    0 ≤ (t.map N.u1).mean N.p1

/-- Incentive-feasible utility levels, (5.80)-(5.81). -/
def LevelFeasible (v : Pair) : Prop :=
  v.InSet N.U.levels ∧ v.mean N.p0 ≤ (v.map N.g).mean N.p1 ∧ 0 ≤ (v.map N.g).mean N.p1

/-- The principal's expected payment for utility levels `v`. -/
def cost (v : Pair) : ℝ := (v.map N.U.h).mean N.p1

/-- `v` solves the program `(P)` of p. 220. -/
def IsOptimal (v : Pair) : Prop := N.LevelFeasible v ∧ ∀ w, N.LevelFeasible w → N.cost v ≤ N.cost w

variable {N}

theorem g_lt {v : ℝ} (hv : v ∈ N.U.levels) : N.g v < v := by
  have := N.costly _ (N.U.h_mem _ hv)
  rwa [N.U.u_h _ hv] at this

theorem g_strictMono : StrictMonoOn N.g N.U.levels := fun _ hv _ hw h =>
  N.mono (N.U.h_mem _ hv) (N.U.h_mem _ hw) (N.U.h_strictMono hv hw h)

theorem p1_pos : 0 < N.p1 := N.p0_nonneg.trans_lt N.p0_lt

/-- **Equations (5.78)-(5.81)** (Laffont-Martimort, p. 219): the change of variables. -/
theorem levelFeasible_iff {t : Pair} (ht : t.InSet N.U.transfers) :
    (N.Feasible t ↔ N.LevelFeasible (t.map N.U.u)) ∧ N.cost (t.map N.U.u) = t.mean N.p1 := by
  have e1 : (t.map N.U.u).map N.g = t.map N.u1 := by
    ext
    · exact congrArg N.u1 (N.U.h_u _ ht.1)
    · exact congrArg N.u1 (N.U.h_u _ ht.2)
  have e2 : (t.map N.U.u).map N.U.h = t := by
    ext
    · exact N.U.h_u _ ht.1
    · exact N.U.h_u _ ht.2
  have e3 : (t.map N.U.u).InSet N.U.levels := ⟨N.U.u_mem _ ht.1, N.U.u_mem _ ht.2⟩
  unfold Feasible LevelFeasible cost
  rw [e1, e2]
  exact ⟨and_congr_left fun _ => iff_of_true ht e3, rfl⟩

/-- Every feasible contract makes the agent bear risk: the incentive constraint lies above the
diagonal in Figure 5.9. -/
theorem risk {v : Pair} (hv : N.LevelFeasible v) : v.lo < v.hi := by
  obtain ⟨hL, h1, -⟩ := hv
  have a1 := g_lt hL.1
  have a2 := g_lt hL.2
  have h0 := N.p0_nonneg
  have h3 : 0 < 1 - N.p0 := by linarith [N.p0_lt, N.p1_lt]
  have k1 := mul_le_mul_of_nonneg_left a1.le h0
  have k2 := mul_lt_mul_of_pos_left a2 h3
  simp only [Pair.map, Pair.mean] at h1
  have k3 : 0 < (N.p1 - N.p0) * (N.g v.hi - N.g v.lo) := by linarith
  have k4 := (mul_pos_iff_of_pos_left (sub_pos.2 N.p0_lt)).1 k3
  exact (g_strictMono.lt_iff_lt hL.2 hL.1).1 (by linarith)

/-- The combination of two contracts. -/
def mix (a b : ℝ) (v w : Pair) : Pair := ⟨a * v.hi + b * w.hi, a * v.lo + b * w.lo⟩

/-- **The feasible set is convex** (p. 220), because `g` is concave. -/
theorem LevelFeasible.mix {v w : Pair} (hv : N.LevelFeasible v) (hw : N.LevelFeasible w) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : N.LevelFeasible (mix a b v w) := by
  have c1 : a * N.g v.hi + b * N.g w.hi ≤ N.g (a * v.hi + b * w.hi) :=
    N.concave.2 hv.1.1 hw.1.1 ha hb hab
  have c2 : a * N.g v.lo + b * N.g w.lo ≤ N.g (a * v.lo + b * w.lo) :=
    N.concave.2 hv.1.2 hw.1.2 ha hb hab
  have k1 := mul_le_mul_of_nonneg_left c1 N.p1_pos.le
  have k2 := mul_le_mul_of_nonneg_left c2 (sub_pos.2 N.p1_lt).le
  have a1 := mul_le_mul_of_nonneg_left hv.2.1 ha
  have a2 := mul_le_mul_of_nonneg_left hw.2.1 hb
  have a3 := mul_nonneg ha hv.2.2
  have a4 := mul_nonneg hb hw.2.2
  simp only [Pair.map, Pair.mean] at a1 a2 a3 a4
  refine ⟨⟨N.U.levels_convex hv.1.1 hw.1.1 ha hb hab, N.U.levels_convex hv.1.2 hw.1.2 ha hb hab⟩,
    ?_, ?_⟩ <;> simp only [NonSep.mix, Pair.map, Pair.mean] <;> linarith

/-- For a strictly concave `g` the feasible set is strictly convex (p. 221): halfway between two
different feasible contracts both constraints hold strictly. -/
theorem claim_5_strictly_convex (hg : StrictConcaveOn ℝ N.U.levels N.g) {v w : Pair}
    (hv : N.LevelFeasible v) (hw : N.LevelFeasible w) (hne : v ≠ w) :
    let m := mix (1 / 2) (1 / 2) v w
    m.mean N.p0 < (m.map N.g).mean N.p1 ∧ 0 < (m.map N.g).mean N.p1 := by
  intro m
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have hq := sub_pos.2 N.p1_lt
  have c1 : 1 / 2 * N.g v.hi + 1 / 2 * N.g w.hi ≤ N.g (1 / 2 * v.hi + 1 / 2 * w.hi) :=
    hg.concaveOn.2 hv.1.1 hw.1.1 h2.le h2.le h3
  have c2 : 1 / 2 * N.g v.lo + 1 / 2 * N.g w.lo ≤ N.g (1 / 2 * v.lo + 1 / 2 * w.lo) :=
    hg.concaveOn.2 hv.1.2 hw.1.2 h2.le h2.le h3
  have key : N.p1 * (1 / 2 * N.g v.hi + 1 / 2 * N.g w.hi) +
      (1 - N.p1) * (1 / 2 * N.g v.lo + 1 / 2 * N.g w.lo) < (m.map N.g).mean N.p1 := by
    change _ < N.p1 * N.g (1 / 2 * v.hi + 1 / 2 * w.hi) +
      (1 - N.p1) * N.g (1 / 2 * v.lo + 1 / 2 * w.lo)
    by_cases h : v.hi = w.hi
    · have h' : v.lo ≠ w.lo := fun h' => hne (Pair.ext h h')
      have c3 : 1 / 2 * N.g v.lo + 1 / 2 * N.g w.lo < N.g (1 / 2 * v.lo + 1 / 2 * w.lo) :=
        hg.2 hv.1.2 hw.1.2 h' h2 h2 h3
      linarith [mul_le_mul_of_nonneg_left c1 N.p1_pos.le, mul_lt_mul_of_pos_left c3 hq]
    · have c3 : 1 / 2 * N.g v.hi + 1 / 2 * N.g w.hi < N.g (1 / 2 * v.hi + 1 / 2 * w.hi) :=
        hg.2 hv.1.1 hw.1.1 h h2 h2 h3
      linarith [mul_lt_mul_of_pos_left c3 N.p1_pos, mul_le_mul_of_nonneg_left c2 hq.le]
  obtain ⟨-, a1, a2⟩ := hv
  obtain ⟨-, a3, a4⟩ := hw
  simp only [Pair.map, Pair.mean] at a1 a2 a3 a4
  have e : m.mean N.p0 = N.p0 * (1 / 2 * v.hi + 1 / 2 * w.hi) +
    (1 - N.p0) * (1 / 2 * v.lo + 1 / 2 * w.lo) := rfl
  constructor
  · rw [e]; linarith
  · linarith

/-- At an optimum the incentive constraint binds: a slack one would let the principal insure the
agent a little more, which raises the expected utility with effort and lowers the cost. -/
theorem IsOptimal.ic_binds (hU : N.U.RiskAverse) {v : Pair} (hv : N.IsOptimal v) :
    v.mean N.p0 = (v.map N.g).mean N.p1 := by
  obtain ⟨hf, hopt⟩ := hv
  refine le_antisymm hf.2.1 (not_lt.1 fun hlt => ?_)
  have hr := risk hf
  have hq := sub_pos.2 N.p1_lt
  set m := v.mean N.p1 with hm
  have hmL : m ∈ N.U.levels := N.U.levels_convex hf.1.1 hf.1.2 N.p1_pos.le hq.le (by ring)
  have hgm : (v.map N.g).mean N.p1 ≤ N.g m :=
    N.concave.2 hf.1.1 hf.1.2 N.p1_pos.le hq.le (by ring)
  have hm0 : 0 < m - v.mean N.p0 := by
    rw [hm, Pair.mean_sub_mean]; exact mul_pos (sub_pos.2 N.p0_lt) (sub_pos.2 hr)
  set s := (v.map N.g).mean N.p1 - v.mean N.p0 with hs
  have hs0 : 0 < s := sub_pos.2 hlt
  -- a step towards full insurance
  set l := s / (s + (m - v.mean N.p0)) with hl
  have hden : 0 < s + (m - v.mean N.p0) := by linarith
  have hl0 : 0 < l := div_pos hs0 hden
  have hl1 : l < 1 := by rw [hl, div_lt_one hden]; linarith
  have hls : l * (m - v.mean N.p0) ≤ s := by
    have : l * (s + (m - v.mean N.p0)) = s := div_mul_cancel₀ _ hden.ne'
    linarith [mul_pos hl0 hs0]
  have hab : 1 - l + l = 1 := by ring
  have c1 : (1 - l) * N.g v.hi + l * N.g m ≤ N.g ((1 - l) * v.hi + l * m) :=
    N.concave.2 hf.1.1 hmL (by linarith) hl0.le hab
  have c2 : (1 - l) * N.g v.lo + l * N.g m ≤ N.g ((1 - l) * v.lo + l * m) :=
    N.concave.2 hf.1.2 hmL (by linarith) hl0.le hab
  have k1 := mul_le_mul_of_nonneg_left c1 N.p1_pos.le
  have k2 := mul_le_mul_of_nonneg_left c2 hq.le
  have k3 := mul_le_mul_of_nonneg_left hgm hl0.le
  have hEg : (v.map N.g).mean N.p1 ≤ ((mix (1 - l) l v (Pair.const m)).map N.g).mean N.p1 := by
    simp only [Pair.map, Pair.mean, mix, Pair.const] at k1 k2 k3 ⊢
    linarith
  have hnew : N.LevelFeasible (mix (1 - l) l v (Pair.const m)) := by
    refine ⟨⟨N.U.levels_convex hf.1.1 hmL (by linarith) hl0.le hab,
      N.U.levels_convex hf.1.2 hmL (by linarith) hl0.le hab⟩, ?_, hf.2.2.trans hEg⟩
    have e : (mix (1 - l) l v (Pair.const m)).mean N.p0 =
        v.mean N.p0 + l * (m - v.mean N.p0) := by
      simp only [Pair.mean, mix, Pair.const]; ring
    rw [e]; linarith
  have hc1 : N.U.h ((1 - l) * v.hi + l * m) < (1 - l) * N.U.h v.hi + l * N.U.h m := by
    refine hU.2 hf.1.1 hmL (fun h => ?_) (by linarith) hl0 hab
    rw [hm, Pair.mean] at h
    have := mul_pos hq (sub_pos.2 hr)
    linarith
  have hc2 : N.U.h ((1 - l) * v.lo + l * m) ≤ (1 - l) * N.U.h v.lo + l * N.U.h m :=
    N.U.h_convex.2 hf.1.2 hmL (by linarith) hl0.le hab
  have hj : N.U.h m ≤ N.cost v := (N.U.jensen_pair N.p1_pos.le N.p1_lt.le hf.1).2
  have h5 := hopt _ hnew
  have k4 := mul_lt_mul_of_pos_left hc1 N.p1_pos
  have k5 := mul_le_mul_of_nonneg_left hc2 hq.le
  have k6 := mul_le_mul_of_nonneg_left hj hl0.le
  simp only [cost, Pair.map, Pair.mean, mix, Pair.const] at h5 k6
  linarith

/-- **The optimal contract** (pp. 220-222), for every concave `g`: if some contract is feasible,
exactly one is optimal, the agent bears risk and the incentive constraint binds. The participation
constraint may be slack. -/
theorem claim_5_optimum (hU : N.U.RiskAverse) (hcl : N.U.ClosedSublevels)
    (hg : ContinuousOn N.g N.U.levels) (hf : ∃ v, N.LevelFeasible v) :
    ∃ v, N.IsOptimal v ∧ (∀ w, N.IsOptimal w → w = v) ∧ v.lo < v.hi ∧
      v.mean N.p0 = (v.map N.g).mean N.p1 := by
  have hq := sub_pos.2 N.p1_lt
  have huniq : ∀ v w, N.IsOptimal v → N.IsOptimal w → v = w := by
    intro v w hv hw
    by_contra hne
    have h2 : (0 : ℝ) < 1 / 2 := by norm_num
    have h3 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    have h4 := hv.2 _ (hv.1.mix hw.1 h2.le h2.le h3)
    have h5 := hw.2 _ hv.1
    have c1 : N.U.h (1 / 2 * v.hi + 1 / 2 * w.hi) ≤ 1 / 2 * N.U.h v.hi + 1 / 2 * N.U.h w.hi :=
      N.U.h_convex.2 hv.1.1.1 hw.1.1.1 h2.le h2.le h3
    have c2 : N.U.h (1 / 2 * v.lo + 1 / 2 * w.lo) ≤ 1 / 2 * N.U.h v.lo + 1 / 2 * N.U.h w.lo :=
      N.U.h_convex.2 hv.1.1.2 hw.1.1.2 h2.le h2.le h3
    simp only [cost, Pair.map, Pair.mean, NonSep.mix] at h4 h5
    by_cases h : v.hi = w.hi
    · have h' : v.lo ≠ w.lo := fun h' => hne (Pair.ext h h')
      have c3 : N.U.h (1 / 2 * v.lo + 1 / 2 * w.lo) < 1 / 2 * N.U.h v.lo + 1 / 2 * N.U.h w.lo :=
        hU.2 hv.1.1.2 hw.1.1.2 h' h2 h2 h3
      linarith [mul_le_mul_of_nonneg_left c1 N.p1_pos.le, mul_lt_mul_of_pos_left c3 hq]
    · have c3 : N.U.h (1 / 2 * v.hi + 1 / 2 * w.hi) < 1 / 2 * N.U.h v.hi + 1 / 2 * N.U.h w.hi :=
        hU.2 hv.1.1.1 hw.1.1.1 h h2 h2 h3
      linarith [mul_lt_mul_of_pos_left c3 N.p1_pos, mul_le_mul_of_nonneg_left c2 hq.le]
  suffices h : ∃ v, N.IsOptimal v by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv, fun w hw => huniq w v hw hv, risk hv.1, hv.ic_binds hU⟩
  obtain ⟨v0, hv0⟩ := hf
  let E : EffortTable Unit Bool :=
    { p := fun _ b => if b then N.p1 else 1 - N.p1
      psi := fun _ => 0
      p_nonneg := fun _ b => by cases b <;> simp [hq.le, N.p1_pos.le]
      p_sum := fun _ => by simp }
  have hp : ∀ b, 0 < E.p () b := fun b => by cases b <;> simp [E, N.p1_pos, N.p1_lt]
  have hE : ∀ x : Bool → ℝ, E.mean () x = N.p1 * x true + (1 - N.p1) * x false := fun x => by
    simp [EffortTable.mean, E]
  have hK := EffortTable.isCompact_costSublevel (E := E) hU hcl hp hv0.1.2 hv0.1.1 (risk hv0) 0
    (N.cost v0)
  set K := {v : Bool → ℝ | (∀ i, v i ∈ N.U.levels) ∧ 0 ≤ E.mean () v ∧
    E.mean () (fun i => N.U.h (v i)) ≤ N.cost v0} with hKdef
  have hev : ∀ b : Bool, ContinuousOn (fun v : Bool → ℝ => v b) K := fun b =>
    (continuous_apply b).continuousOn
  have hgK : ∀ b : Bool, ContinuousOn (fun v : Bool → ℝ => N.g (v b)) K := fun b =>
    hg.comp (hev b) fun v hv => hv.1 b
  have hhK : ∀ b : Bool, ContinuousOn (fun v : Bool → ℝ => N.U.h (v b)) K := fun b =>
    N.U.h_continuousOn.comp (hev b) fun v hv => hv.1 b
  have hG : ContinuousOn (fun v : Bool → ℝ => N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false)) K :=
    (continuousOn_const.mul (hgK true)).add (continuousOn_const.mul (hgK false))
  have hI : ContinuousOn (fun v : Bool → ℝ => N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false) -
      (N.p0 * v true + (1 - N.p0) * v false)) K :=
    hG.sub ((continuousOn_const.mul (hev true)).add (continuousOn_const.mul (hev false)))
  have hc1 := hG.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Ici (a := (0 : ℝ)))
  have hcpt := hK.of_isClosed_subset
    (hI.mono (Set.inter_subset_left (t := _))|>.preimage_isClosed_of_isClosed hc1
      (isClosed_Ici (a := (0 : ℝ)))) (Set.inter_subset_left.trans Set.inter_subset_left)
  have hmem : ∀ w, N.LevelFeasible w → N.cost w ≤ N.cost v0 →
      (fun b : Bool => if b then w.hi else w.lo) ∈ (K ∩ (fun v : Bool → ℝ =>
        N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false)) ⁻¹' Set.Ici 0) ∩ (fun v : Bool → ℝ =>
        N.p1 * N.g (v true) + (1 - N.p1) * N.g (v false) -
          (N.p0 * v true + (1 - N.p0) * v false)) ⁻¹' Set.Ici 0 := by
    intro w hw hc
    have g1 := mul_le_mul_of_nonneg_left (g_lt hw.1.1).le N.p1_pos.le
    have g2 := mul_le_mul_of_nonneg_left (g_lt hw.1.2).le hq.le
    have a1 := hw.2.1
    have a2 := hw.2.2
    simp only [Pair.map, Pair.mean] at a1 a2
    refine ⟨⟨⟨fun b => ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · cases b
      · simpa using hw.1.2
      · simpa using hw.1.1
    · rw [hE]; simp only [ite_true, Bool.false_eq_true, ite_false]; linarith
    · rw [hE]; simpa [cost, Pair.map, Pair.mean] using hc
    · simpa using a2
    · simpa using a1
  obtain ⟨v, hv, hmin⟩ := hcpt.exists_isMinOn ⟨_, hmem v0 hv0 le_rfl⟩
    (((continuousOn_const.mul (hhK true)).add (continuousOn_const.mul (hhK false))).mono
      (Set.inter_subset_left.trans Set.inter_subset_left) :
      ContinuousOn (fun v : Bool → ℝ => N.p1 * N.U.h (v true) + (1 - N.p1) * N.U.h (v false)) _)
  obtain ⟨⟨⟨l, -, hc⟩, pc⟩, ic⟩ := hv
  refine ⟨⟨v true, v false⟩, ⟨⟨l _, l _⟩, sub_nonneg.1 ic, pc⟩, fun w hw => ?_⟩
  rcases le_total (N.cost w) (N.cost v0) with h | h
  · have := hmin (hmem w hw h)
    simpa [cost, Pair.map, Pair.mean] using this
  · rw [hE] at hc
    exact le_trans hc h

/-- **The slope of the incentive constraint** (p. 221). For `v̲ < v̄` concavity gives
`g'(v̄) ≤ g'(v̲)`. Where the curve `v̄ = c(v̲)` of binding incentive constraints is differentiable,
it increases if `(1 - π₀)/(1 - π₁) > g'(v̲)` and `g'(v̄) > π₀/π₁`. The book prints
`(1 - π₀)/(1 - π₁) > g'(v̄) > g'(v̲) > π₀/π₁`, which a concave `g` never satisfies. -/
theorem claim_5_slope {c : ℝ → ℝ} {c' x d1 d2 : ℝ} (hx : x ∈ N.U.levels) (hcx : c x ∈ N.U.levels)
    (hlt : x < c x) (hc : HasDerivAt c c' x) (h1 : HasDerivAt N.g d1 (c x))
    (h2 : HasDerivAt N.g d2 x)
    (hbind : ∀ᶠ y in nhds x, N.p1 * N.g (c y) + (1 - N.p1) * N.g y =
      N.p0 * c y + (1 - N.p0) * y) :
    d1 ≤ d2 ∧ c' * (N.p1 * d1 - N.p0) = 1 - N.p0 - (1 - N.p1) * d2 ∧
      (d2 < (1 - N.p0) / (1 - N.p1) → N.p0 / N.p1 < d1 → 0 < c') := by
  have hq := sub_pos.2 N.p1_lt
  have hL := ((h1.comp x hc).const_mul N.p1).add (h2.const_mul (1 - N.p1))
  have hR := (hc.const_mul N.p0).add ((hasDerivAt_id x).const_mul (1 - N.p0))
  have e : N.p1 * (d1 * c') + (1 - N.p1) * d2 = N.p0 * c' + (1 - N.p0) * 1 :=
    (hL.congr_of_eventuallyEq (Filter.EventuallyEq.symm hbind)).unique hR
  have e2 : c' * (N.p1 * d1 - N.p0) = 1 - N.p0 - (1 - N.p1) * d2 := by linarith
  refine ⟨?_, e2, fun a b => ?_⟩
  · have k1 := N.concave.le_slope_of_hasDerivAt hx hcx hlt h1
    have k2 := N.concave.slope_le_of_hasDerivAt hx hcx hlt h2
    exact k1.trans k2
  · rw [lt_div_iff₀ hq] at a
    rw [div_lt_iff₀ N.p1_pos] at b
    exact (pos_iff_pos_of_mul_pos (by rw [e2]; linarith)).2 (by linarith)

end NonSep

/-- The example `u₀(t) = log(1 + t)`, `u₁(t) = log(1 + t) - k/(1 + t)`: effort hurts a poor agent
more. Here `g(v) = v - k exp(-v)`. -/
noncomputable def logNonSep (p0 p1 k : ℝ) (h0 : 0 ≤ p0) (h01 : p0 < p1) (h1 : p1 < 1)
    (hk : 0 < k) : NonSep where
  p0 := p0
  p1 := p1
  U := logUtility
  u1 := fun t => Real.log (1 + t) - k / (1 + t)
  p0_nonneg := h0
  p0_lt := h01
  p1_lt := h1
  costly := fun t ht => by
    have : 0 < 1 + t := by have := Set.mem_Ioi.1 ht; linarith
    exact sub_lt_self _ (div_pos hk this)
  mono := fun s hs t ht hst => by
    have a : 0 < 1 + s := by have := Set.mem_Ioi.1 hs; linarith
    have h1 := Real.log_lt_log a (by linarith : 1 + s < 1 + t)
    have h2 := div_lt_div_of_pos_left hk a (by linarith : 1 + s < 1 + t)
    simp only; linarith
  concave := by
    have h : ConvexOn ℝ Set.univ fun v : ℝ => k * Real.exp (-v) := by
      refine ConvexOn.smul hk.le ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
      rwa [show a • (-x) + b • (-y) = -(a • x + b • y) by simp only [smul_eq_mul]; ring] at this
    refine ((concaveOn_id convex_univ).sub h).congr fun v _ => ?_
    change v - k * Real.exp (-v) =
      Real.log (1 + (Real.exp v - 1)) - k / (1 + (Real.exp v - 1))
    rw [show 1 + (Real.exp v - 1) = Real.exp v by ring, Real.log_exp, Real.exp_neg]; rfl

theorem logNonSep_g {p0 p1 k : ℝ} (h0 : 0 ≤ p0) (h01 : p0 < p1) (h1 : p1 < 1) (hk : 0 < k)
    (v : ℝ) : (logNonSep p0 p1 k h0 h01 h1 hk).g v = v - k * Real.exp (-v) := by
  change Real.log (1 + (Real.exp v - 1)) - k / (1 + (Real.exp v - 1)) = _
  rw [show 1 + (Real.exp v - 1) = Real.exp v by ring, Real.log_exp, Real.exp_neg]; rfl

/-- **The participation constraint can be slack** (Laffont-Martimort, pp. 221-222; point `B` of
Figure 5.9), proved for `u₁(t) = log(1 + t) - k/(1 + t)`. For every `k` there is exactly one optimal
contract. If `π₀ > 0` and `k ≥ Δπ/(π₀ (1 - π₁))` the agent's expected utility there is strictly
positive: he keeps an ex ante rent although no limited liability protects him. -/
theorem claim_5_rent {p0 p1 k : ℝ} (h0 : 0 ≤ p0) (h01 : p0 < p1) (h1 : p1 < 1) (hk : 0 < k) :
    let N := logNonSep p0 p1 k h0 h01 h1 hk
    ∃ v, N.IsOptimal v ∧ (∀ w, N.IsOptimal w → w = v) ∧
      (0 < p0 → (p1 - p0) / (p0 * (1 - p1)) ≤ k → 0 < (v.map N.g).mean N.p1) := by
  intro N
  have hg : N.g = fun v => v - k * Real.exp (-v) := funext (logNonSep_g h0 h01 h1 hk)
  have hd := sub_pos.2 h01
  have hq := sub_pos.2 h1
  have hp1 : 0 < p1 := h0.trans_lt h01
  have hex : ∃ v, N.LevelFeasible v := by
    -- a bonus of one unit of utility on a high enough base
    set L := max 0 (Real.log (k / (p1 - p0))) with hL
    have hL0 : 0 ≤ L := le_max_left _ _
    have h3 : k * Real.exp (-L) ≤ p1 - p0 := by
      have h4 : k / (p1 - p0) ≤ Real.exp L :=
        (Real.log_le_iff_le_exp (div_pos hk hd)).1 (le_max_right _ _)
      rw [div_le_iff₀ hd] at h4
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos L)]; linarith
    have h5 : k * Real.exp (-(L + 1)) ≤ k * Real.exp (-L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hk.le
    have h6 := mul_le_mul_of_nonneg_left h5 hp1.le
    have h7 : p0 * (L + 1) + (1 - p0) * L ≤ p1 * ((L + 1) - k * Real.exp (-(L + 1))) +
        (1 - p1) * (L - k * Real.exp (-L)) := by linarith
    refine ⟨⟨L + 1, L⟩, ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_, ?_⟩
    · rw [hg]; exact h7
    · rw [hg]
      change 0 ≤ p1 * ((L + 1) - k * Real.exp (-(L + 1))) + (1 - p1) * (L - k * Real.exp (-L))
      linarith
  have hgc : ContinuousOn N.g N.U.levels := by
    rw [hg]
    exact (continuous_id.sub (continuous_const.mul
      (Real.continuous_exp.comp continuous_neg))).continuousOn
  obtain ⟨v, hv, huniq, hlt, hic⟩ :=
    NonSep.claim_5_optimum (N := N) logUtility_riskAverse logUtility_closed hgc hex
  refine ⟨v, hv, huniq, fun hp hkl => lt_of_le_of_ne hv.1.2.2 fun hzero => ?_⟩
  rw [← hzero] at hic
  rw [hg] at hzero
  have e1 : p0 * v.hi + (1 - p0) * v.lo = 0 := hic
  have e2 : 0 = p1 * (v.hi - k * Real.exp (-v.hi)) + (1 - p1) * (v.lo - k * Real.exp (-v.lo)) :=
    hzero
  set x := v.hi - v.lo with hx
  have hx0 : 0 < x := sub_pos.2 hlt
  have e3 : v.lo = -(p0 * x) := by rw [hx]; linarith
  have e4 : v.hi = (1 - p0) * x := by rw [hx]; linarith
  have h2 : 0 < p1 * (k * Real.exp (-v.hi)) := by positivity
  have h3 : (1 - p1) * k * Real.exp (p0 * x) < (p1 - p0) * x := by
    have e5 : Real.exp (-v.lo) = Real.exp (p0 * x) := by rw [e3, neg_neg]
    rw [e5] at e2
    have e6 : p1 * v.hi + (1 - p1) * v.lo = (p1 - p0) * x := by rw [e3, e4]; ring
    linarith
  have h4 := Real.add_one_le_exp (p0 * x)
  rw [div_le_iff₀ (mul_pos hp hq)] at hkl
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hq hk).le
  have h6 := mul_le_mul_of_nonneg_right hkl hx0.le
  have h7 := mul_pos hq hk
  linarith

/-- **The separable benchmark** (Figure 5.8): for `u₁ = u₀ - ψ` the problem is that of Chapter 4,
and at the optimum the participation constraint binds. -/
theorem claim_5_separable {N : NonSep} (B : Binary) (h0 : N.p0 = B.p0) (h1 : N.p1 = B.p1)
    (hu : ∀ t ∈ N.U.transfers, N.u1 t = N.U.u t - B.psi) (hU : N.U.RiskAverse)
    (hb : (B.binding 0).InSet N.U.levels) :
    (∀ v, N.LevelFeasible v ↔ B.LevelFeasible N.U 0 v) ∧ N.IsOptimal (B.binding 0) ∧
      (∀ v, N.IsOptimal v → v = B.binding 0) ∧
      ((B.binding 0).map N.g).mean N.p1 = 0 := by
  have hg : ∀ v ∈ N.U.levels, N.g v = v - B.psi := fun v hv => by
    unfold NonSep.g; rw [hu _ (N.U.h_mem _ hv), N.U.u_h _ hv]
  have hm : ∀ v : Pair, v.InSet N.U.levels → (v.map N.g).mean N.p1 = v.mean B.p1 - B.psi :=
    fun v hv => by
      simp only [Pair.map, Pair.mean, hg _ hv.1, hg _ hv.2, h1]; ring
  have hiff : ∀ v, N.LevelFeasible v ↔ B.LevelFeasible N.U 0 v := fun v => by
    refine and_congr_right fun hv => ?_
    rw [hm v hv, h0]
  have hc : ∀ v, N.cost v = (v.map N.U.h).mean B.p1 := fun v => by unfold NonSep.cost; rw [h1]
  have hopt : N.IsOptimal (B.binding 0) := ⟨(hiff _).2 (Binary.binding_levelFeasible hb),
    fun w hw => by rw [hc, hc]; exact (Binary.binding_cheapest hb ((hiff w).1 hw)).1⟩
  refine ⟨hiff, hopt, fun v hv => ?_, ?_⟩
  · have := hv.2 _ hopt.1
    rw [hc, hc] at this
    exact (Binary.binding_cheapest hb ((hiff v).1 hv.1)).2 hU this
  · rw [hm _ hb]; exact (B.binding_constraints 0).2

/-- An instance of the separable benchmark: `u₀(t) = log(1 + t)` and `u₁ = u₀ - ψ`. -/
noncomputable def sepNonSep (B : Binary) : NonSep where
  p0 := B.p0
  p1 := B.p1
  U := logUtility
  u1 := fun t => logUtility.u t - B.psi
  p0_nonneg := B.p0_nonneg
  p0_lt := B.p0_lt_p1
  p1_lt := B.p1_lt_one
  costly := fun _ _ => sub_lt_self _ B.psi_pos
  mono := fun _ hs _ ht h => sub_lt_sub_right (logUtility.u_strictMono hs ht h) _
  concave := by
    refine ((concaveOn_id convex_univ).sub (convexOn_const B.psi convex_univ)).congr fun v _ => ?_
    change v - B.psi = logUtility.u (logUtility.h v) - B.psi
    rw [logUtility.u_h v (Set.mem_univ _)]

theorem claim_5_separable_instance (B : Binary) :
    ((B.binding 0).map (sepNonSep B).g).mean (sepNonSep B).p1 = 0 :=
  (claim_5_separable (N := sepNonSep B) B rfl rfl (fun _ _ => rfl) logUtility_riskAverse
    ⟨Set.mem_univ _, Set.mem_univ _⟩).2.2.2

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A monetary cost of effort and constant absolute risk aversion

Laffont and Martimort, Section 5.4.2 (pp. 222-224). The agent's utility is `u(t - ψ(e))` with
`u(x) = -exp(-r x)`: there are no wealth effects.

* `riskPremium`, `equation_5_84`: the certainty equivalent of a binary lottery; the two exponents
  of the printed formula have the wrong sign, `equation_5_84_printed_false`.
* `caraPower`: the least power of incentives, in closed form; it exists iff
  `exp(r ψ) < (1 - π₀)/(1 - π₁)`, a condition that the book does not state.
* `caraFeasible_iff`: **the set of incentive-feasible transfer pairs**, for any certainty equivalent
  `w` of the outside option: the difference of the transfers is at least `caraPower` and the
  expected transfer is at least `w + ψ + c(π₁, Δt)`.
* `equation_5_89_5_90`: the unique optimal contract; both constraints bind.
* `claim_5_cara_effort`: the choice of effort; `claim_5_translation`: Remark 2.
* `claim_5_small_risk`, `claim_5_mean_variance`, `claim_5_mean_variance_printed_false`: Remark 3.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

/-- Constant absolute risk aversion, in the form of p. 222. -/
noncomputable def caraU (r x : ℝ) : ℝ := -Real.exp (-(r * x))

/-- The expectation inside the risk premium. -/
noncomputable def premiumArg (r p x : ℝ) : ℝ :=
  p * Real.exp (-(r * ((1 - p) * x))) + (1 - p) * Real.exp (r * (p * x))

/-- The risk premium `c(π, x)` of a lottery with probability `π` of the higher prize and difference
`x` of the prizes. -/
noncomputable def riskPremium (r p x : ℝ) : ℝ := 1 / r * Real.log (premiumArg r p x)

variable {r p : ℝ}

theorem caraU_strictMono (hr : 0 < r) : StrictMono (caraU r) := fun x y h => by
  have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left h hr))
  simp only [caraU]; linarith

/-- The argument of the logarithm is at least one, by `exp y ≥ 1 + y`. -/
theorem one_le_premiumArg (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ) : 1 ≤ premiumArg r p x := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(r * ((1 - p) * x)))) h0
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * (p * x))) (sub_nonneg.2 h1)
  unfold premiumArg; linarith

theorem riskPremium_nonneg (hr : 0 < r) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ) :
    0 ≤ riskPremium r p x :=
  mul_nonneg (one_div_pos.2 hr).le (Real.log_nonneg (one_le_premiumArg h0 h1 x))

theorem riskPremium_zero : riskPremium r p 0 = 0 := by simp [riskPremium, premiumArg]

/-- **Equation (5.84)** (Laffont-Martimort, p. 222), corrected: the certainty equivalent of the
lottery `(a, b; π, 1 - π)` is `π a + (1 - π) b - c(π, a - b)` with
`c(π, x) = (1/r) ln(π exp(-r (1 - π) x) + (1 - π) exp(r π x))`. -/
theorem equation_5_84 (hr : 0 < r) (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b : ℝ) :
    p * caraU r a + (1 - p) * caraU r b =
      caraU r (p * a + (1 - p) * b - riskPremium r p (a - b)) := by
  have hF : 0 < premiumArg r p (a - b) := lt_of_lt_of_le one_pos (one_le_premiumArg h0 h1 _)
  have e : -(r * (p * a + (1 - p) * b - riskPremium r p (a - b))) =
      -(r * (p * a + (1 - p) * b)) + Real.log (premiumArg r p (a - b)) := by
    unfold riskPremium; field_simp; ring
  simp only [caraU]
  have e1 : Real.exp (-(r * a)) = Real.exp (-(r * (p * a + (1 - p) * b))) *
      Real.exp (-(r * ((1 - p) * (a - b)))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(r * b)) = Real.exp (-(r * (p * a + (1 - p) * b))) *
      Real.exp (r * (p * (a - b))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, Real.exp_add, Real.exp_log hF, premiumArg, e1, e2]
  ring

/-- **The printed risk premium is wrong**: with `exp(r (1 - π) x)` and `exp(-r π x)`, as printed on
p. 222, (5.84) fails, for instance for `r = 1`, `π = 1/4`, `a = ln 16`, `b = 0`. The printed formula
is `c(π, -x)`. -/
theorem equation_5_84_printed_false :
    (∀ r p x : ℝ, 1 / r * Real.log (p * Real.exp (r * ((1 - p) * x)) +
      (1 - p) * Real.exp (-(r * (p * x)))) = riskPremium r p (-x)) ∧
    ∃ a b : ℝ, 1 / 4 * caraU 1 a + (1 - 1 / 4) * caraU 1 b ≠
      caraU 1 (1 / 4 * a + (1 - 1 / 4) * b - riskPremium 1 (1 / 4) (-(a - b))) := by
  refine ⟨fun r p x => ?_, 4 * Real.log 2, 0, fun h => ?_⟩
  · unfold riskPremium premiumArg
    rw [show -(r * ((1 - p) * -x)) = r * ((1 - p) * x) by ring,
      show r * (p * -x) = -(r * (p * x)) by ring]
  · rw [equation_5_84 one_pos (by norm_num) (by norm_num)] at h
    have h2 := (caraU_strictMono one_pos).injective h
    have h3 : Real.log (premiumArg 1 (1 / 4) (4 * Real.log 2 - 0)) =
        Real.log (premiumArg 1 (1 / 4) (-(4 * Real.log 2 - 0))) := by
      simp only [riskPremium] at h2; linarith
    have h4 := Real.log_injOn_pos
      (Set.mem_Ioi.2 (lt_of_lt_of_le one_pos (one_le_premiumArg (by norm_num) (by norm_num) _)))
      (Set.mem_Ioi.2 (lt_of_lt_of_le one_pos (one_le_premiumArg (by norm_num) (by norm_num) _))) h3
    have e2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
    have e3 : Real.exp (3 * Real.log 2) = 8 := by
      rw [show 3 * Real.log 2 = Real.log 2 + Real.log 2 + Real.log 2 by ring, Real.exp_add,
        Real.exp_add, e2]; norm_num
    simp only [premiumArg] at h4
    rw [show -(1 * ((1 - 1 / 4) * (4 * Real.log 2 - 0))) = -(3 * Real.log 2) by ring,
      show 1 * (1 / 4 * (4 * Real.log 2 - 0)) = Real.log 2 by ring,
      show -(1 * ((1 - 1 / 4) * -(4 * Real.log 2 - 0))) = 3 * Real.log 2 by ring,
      show 1 * (1 / 4 * -(4 * Real.log 2 - 0)) = -Real.log 2 by ring, Real.exp_neg, Real.exp_neg,
      e2, e3] at h4
    norm_num at h4

theorem premiumArg_hasDerivAt (r p x : ℝ) : HasDerivAt (premiumArg r p)
    (r * p * (1 - p) * (Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x))))) x := by
  have h1 : HasDerivAt (fun x => -(r * ((1 - p) * x))) (-(r * ((1 - p) * 1))) x :=
    (((hasDerivAt_id x).const_mul (1 - p)).const_mul r).neg
  have h2 : HasDerivAt (fun x => r * (p * x)) (r * (p * 1)) x :=
    ((hasDerivAt_id x).const_mul p).const_mul r
  exact ((h1.exp.const_mul p).add (h2.exp.const_mul (1 - p))).congr_deriv (by ring)

/-- **The risk premium increases with the risk** (p. 222): `c(π, ·)` is strictly increasing on
`x ≥ 0`. -/
theorem riskPremium_strictMonoOn (hr : 0 < r) (h0 : 0 < p) (h1 : p < 1) :
    StrictMonoOn (riskPremium r p) (Set.Ici 0) := by
  have hF : StrictMonoOn (premiumArg r p) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (premiumArg_hasDerivAt r p x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(premiumArg_hasDerivAt r p x).deriv]
    have h2 : -(r * ((1 - p) * x)) < r * (p * x) := by
      have := mul_pos hr (mul_pos h0 hx)
      have := mul_pos hr (mul_pos (sub_pos.2 h1) hx)
      linarith
    exact mul_pos (mul_pos (mul_pos hr h0) (sub_pos.2 h1)) (sub_pos.2 (Real.exp_lt_exp.2 h2))
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left (Real.log_lt_log
    (lt_of_lt_of_le one_pos (one_le_premiumArg h0.le h1.le x)) (hF hx hy hxy)) (one_div_pos.2 hr)

/-- The incentive constraint (5.82) and the participation constraint (5.83), for an outside option
with certainty equivalent `w` (`w = 0` in the book until Remark 2). -/
def CaraFeasible (r : ℝ) (B : Binary) (w : ℝ) (t : Pair) : Prop :=
  B.p0 * caraU r t.hi + (1 - B.p0) * caraU r t.lo ≤
      B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi) ∧
    caraU r w ≤ B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi)

/-- Effort can be induced: `exp(r ψ) < (1 - π₀)/(1 - π₁)`. -/
def CaraInducible (r : ℝ) (B : Binary) : Prop :=
  Real.exp (r * B.psi) * (1 - B.p1) < 1 - B.p0

/-- The second-best power of incentives `Δt^SB`, in closed form. -/
noncomputable def caraPower (r : ℝ) (B : Binary) : ℝ :=
  -(1 / r * Real.log ((1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1)) /
    (Real.exp (r * B.psi) * B.p1 - B.p0)))

/-- **Equations (5.85)-(5.86)** (Laffont-Martimort, pp. 222-223): the constraints in certainty
equivalents. -/
theorem equation_5_85_5_86 (hr : 0 < r) (B : Binary) (w : ℝ) (t : Pair) :
    CaraFeasible r B w t ↔
      t.mean B.p0 - riskPremium r B.p0 (t.hi - t.lo) ≤
          t.mean B.p1 - B.psi - riskPremium r B.p1 (t.hi - t.lo) ∧
        w ≤ t.mean B.p1 - B.psi - riskPremium r B.p1 (t.hi - t.lo) := by
  unfold CaraFeasible
  rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, equation_5_84 hr B.p1_pos.le B.p1_lt_one.le,
    (caraU_strictMono hr).le_iff_le, (caraU_strictMono hr).le_iff_le]
  have e : B.p1 * (t.hi - B.psi) + (1 - B.p1) * (t.lo - B.psi) -
      riskPremium r B.p1 (t.hi - B.psi - (t.lo - B.psi)) =
      t.mean B.p1 - B.psi - riskPremium r B.p1 (t.hi - t.lo) := by
    rw [show t.hi - B.psi - (t.lo - B.psi) = t.hi - t.lo by ring]; unfold Pair.mean; ring
  rw [e]; rfl

theorem exp_effort_gt (hr : 0 < r) (B : Binary) : 1 < Real.exp (r * B.psi) :=
  Real.one_lt_exp_iff.2 (mul_pos hr B.psi_pos)

/-- The incentive constraint in terms of `z = exp(-r Δt)`: it is linear. -/
theorem cara_ic_iff (B : Binary) (t : Pair) :
    B.p0 * caraU r t.hi + (1 - B.p0) * caraU r t.lo ≤
        B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi) ↔
      Real.exp (-(r * (t.hi - t.lo))) * (Real.exp (r * B.psi) * B.p1 - B.p0) ≤
        1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := by
  have hL := Real.exp_pos (-(r * t.lo))
  have e1 : caraU r t.hi = -(Real.exp (-(r * t.lo)) * Real.exp (-(r * (t.hi - t.lo)))) := by
    rw [caraU, ← Real.exp_add]; ring_nf
  have e2 : caraU r (t.hi - B.psi) =
      -(Real.exp (-(r * t.lo)) * (Real.exp (-(r * (t.hi - t.lo))) * Real.exp (r * B.psi))) := by
    rw [caraU, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e3 : caraU r (t.lo - B.psi) = -(Real.exp (-(r * t.lo)) * Real.exp (r * B.psi)) := by
    rw [caraU, ← Real.exp_add]; ring_nf
  have e4 : caraU r t.lo = -(Real.exp (-(r * t.lo)) * 1) := by rw [caraU, mul_one]
  rw [e1, e2, e3, e4]
  generalize Real.exp (-(r * t.lo)) = L at *
  generalize Real.exp (-(r * (t.hi - t.lo))) = z
  generalize Real.exp (r * B.psi) = E
  rw [← sub_nonneg, ← sub_nonneg (b := z * (E * B.p1 - B.p0))]
  rw [show B.p1 * -(L * (z * E)) + (1 - B.p1) * -(L * E) -
      (B.p0 * -(L * z) + (1 - B.p0) * -(L * 1)) =
    L * (1 - B.p0 - E * (1 - B.p1) - z * (E * B.p1 - B.p0)) by ring]
  exact mul_nonneg_iff_of_pos_left hL

theorem caraPower_pos (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) : 0 < caraPower r B := by
  have hE := exp_effort_gt hr B
  have hp := B.p1_pos
  have h1 : 0 < Real.exp (r * B.psi) * B.p1 - B.p0 := by
    have := mul_lt_mul_of_pos_right hE hp
    linarith [B.p0_lt_p1]
  have h2 : 0 < 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := sub_pos.2 hi
  have h3 := Real.log_neg (div_pos h2 h1) (by rw [div_lt_one h1]; linarith)
  have := mul_neg_of_pos_of_neg (one_div_pos.2 hr) h3
  unfold caraPower; linarith

/-- **The set of incentive-feasible transfer pairs** (pp. 222-224), for an outside option with
certainty equivalent `w`. If `exp(r ψ) < (1 - π₀)/(1 - π₁)`, a pair is feasible if and only if
`Δt ≥ Δt^SB` and `π₁ t̄ + (1 - π₁) t̲ ≥ w + ψ + c(π₁, Δt)`: the power of incentives does not depend
on `w`, and the agent's wealth moves only the average transfer. Otherwise no pair is feasible. -/
theorem caraFeasible_iff (hr : 0 < r) (B : Binary) (w : ℝ) :
    (CaraInducible r B → ∀ t : Pair, CaraFeasible r B w t ↔ caraPower r B ≤ t.hi - t.lo ∧
        w + B.psi + riskPremium r B.p1 (t.hi - t.lo) ≤ t.mean B.p1) ∧
      (¬ CaraInducible r B → ∀ t, ¬ CaraFeasible r B w t) := by
  have hE := exp_effort_gt hr B
  have h1 : 0 < Real.exp (r * B.psi) * B.p1 - B.p0 := by
    have := mul_lt_mul_of_pos_right hE B.p1_pos
    linarith [B.p0_lt_p1]
  refine ⟨fun hi t => ?_, fun hi t ht => ?_⟩
  · have h2 : 0 < 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := sub_pos.2 hi
    have hpc := (equation_5_85_5_86 hr B w t).1
    have k1 : caraPower r B ≤ t.hi - t.lo ↔
        Real.exp (-(r * (t.hi - t.lo))) * (Real.exp (r * B.psi) * B.p1 - B.p0) ≤
          1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) := by
      rw [← le_div_iff₀ h1, ← Real.le_log_iff_exp_le (div_pos h2 h1)]
      unfold caraPower
      set l := Real.log ((1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1)) /
        (Real.exp (r * B.psi) * B.p1 - B.p0))
      have e : r * (1 / r * l) = l := by field_simp
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left h hr.le
        linarith
      · intro h
        refine le_of_mul_le_mul_left ?_ hr
        linarith
    rw [k1, ← cara_ic_iff B t]
    constructor
    · intro h
      exact ⟨h.1, by linarith [(hpc h).2]⟩
    · rintro ⟨h3, h4⟩
      refine ⟨h3, ?_⟩
      rw [equation_5_84 hr B.p1_pos.le B.p1_lt_one.le, (caraU_strictMono hr).le_iff_le,
        show t.hi - B.psi - (t.lo - B.psi) = t.hi - t.lo by ring]
      unfold Pair.mean at h4; linarith
  · have h2 : 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1) ≤ 0 := sub_nonpos.2 (not_lt.1 hi)
    have := (cara_ic_iff B t).1 ht.1
    have := mul_pos (Real.exp_pos (-(r * (t.hi - t.lo)))) h1
    linarith

/-- **Equations (5.87)-(5.88)** (Laffont-Martimort, p. 223): the incentive constraint is
`Δπ Δt ≥ ψ + c(π₁, Δt) - c(π₀, Δt)`; it holds iff `Δt ≥ Δt^SB`, and `Δt^SB > 0` is the only solution
of the equation. -/
theorem equation_5_87_5_88 (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) :
    0 < caraPower r B ∧
      (∀ x, B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x ≤ B.dp * x ↔ caraPower r B ≤ x) ∧
      ∀ x, B.dp * x = B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x ↔ x = caraPower r B := by
  have hE := exp_effort_gt hr B
  have h1 : 0 < Real.exp (r * B.psi) * B.p1 - B.p0 := by
    have := mul_lt_mul_of_pos_right hE B.p1_pos
    linarith [B.p0_lt_p1]
  have hiff : ∀ x, B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x ≤ B.dp * x ↔
      caraPower r B ≤ x := by
    intro x
    -- a pair with this difference and a high enough mean satisfies the participation constraint
    set m := B.psi + riskPremium r B.p1 x with hm
    have h2 := (caraFeasible_iff hr B 0).1 hi ⟨m + (1 - B.p1) * x, m - B.p1 * x⟩
    have h3 := equation_5_85_5_86 hr B 0 ⟨m + (1 - B.p1) * x, m - B.p1 * x⟩
    have e1 : (⟨m + (1 - B.p1) * x, m - B.p1 * x⟩ : Pair).mean B.p1 = m := by
      simp only [Pair.mean]; ring
    have e0 : (⟨m + (1 - B.p1) * x, m - B.p1 * x⟩ : Pair).mean B.p0 = m - B.dp * x := by
      simp only [Pair.mean, Binary.dp]; ring
    have e2 : m + (1 - B.p1) * x - (m - B.p1 * x) = x := by ring
    simp only [e0, e1, e2] at h2 h3
    rw [h2] at h3
    constructor
    · intro h
      exact (h3.2 ⟨by linarith, by linarith⟩).1
    · intro h
      linarith [(h3.1 ⟨h, by linarith⟩).1]
  refine ⟨caraPower_pos hr hi, hiff, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- equality in the constraint is equality in the linear form
    have hle := (hiff x).1 h.ge
    refine le_antisymm (not_lt.1 fun hlt => ?_) hle
    have hm : (Pair.mk x 0).mean B.p1 - (Pair.mk x 0).mean B.p0 = B.dp * x := by
      simp only [Pair.mean, Binary.dp]; ring
    have e : B.p0 * caraU r x + (1 - B.p0) * caraU r 0 =
        B.p1 * caraU r (x - B.psi) + (1 - B.p1) * caraU r (0 - B.psi) := by
      rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, equation_5_84 hr B.p1_pos.le B.p1_lt_one.le,
        show x - B.psi - (0 - B.psi) = x - 0 by ring, sub_zero]
      congr 1
      simp only [Pair.mean] at hm; linarith
    set D := (caraPower r B : ℝ) with hD
    have hz : Real.exp (-(r * x)) < Real.exp (-(r * D)) :=
      Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hlt hr))
    have i1 := (cara_ic_iff B ⟨D, 0⟩).1 (((caraFeasible_iff hr B
      (D * B.p1 - B.psi - riskPremium r B.p1 D)).1 hi ⟨D, 0⟩).2 ⟨by simp [hD], by
        simp only [Pair.mean, sub_zero]; linarith⟩).1
    simp only [sub_zero] at i1
    have i2 := mul_lt_mul_of_pos_right hz h1
    have e1 : caraU r (x - B.psi) = -(Real.exp (-(r * x)) * Real.exp (r * B.psi)) := by
      rw [caraU, ← Real.exp_add]; ring_nf
    have e3 : caraU r (0 - B.psi) = -Real.exp (r * B.psi) := by rw [caraU]; ring_nf
    have e4 : caraU r 0 = -1 := by simp [caraU]
    rw [e1, e3, e4, caraU] at e
    linarith
  · subst h
    refine le_antisymm ?_ ((hiff _).2 le_rfl)
    -- just below the threshold the constraint fails; pass to the limit
    have hc : ∀ q, 0 ≤ q → q ≤ 1 → Continuous (riskPremium r q) := fun q a b =>
      continuous_const.mul ((continuous_iff_continuousAt.2 fun x =>
        (premiumArg_hasDerivAt r q x).continuousAt).log fun x =>
          (lt_of_lt_of_le one_pos (one_le_premiumArg a b x)).ne')
    have hcl : IsClosed {x : ℝ | B.dp * x ≤ B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x} :=
      isClosed_le (by fun_prop) ((continuous_const.add (hc _ B.p1_pos.le B.p1_lt_one.le)).sub
        (hc _ B.p0_nonneg B.p0_lt_one.le))
    have hsub : Set.Iio (caraPower r B) ⊆
        {x : ℝ | B.dp * x ≤ B.psi + riskPremium r B.p1 x - riskPremium r B.p0 x} := fun x hx =>
      (not_le.1 fun h => absurd ((hiff x).1 h) (not_le.2 hx)).le
    have := closure_minimal hsub hcl
    rw [closure_Iio] at this
    exact this (Set.mem_Iic.2 le_rfl)

/-- The optimal contract (5.89)-(5.90) for an outside option of certainty equivalent `w`. -/
noncomputable def caraContract (r : ℝ) (B : Binary) (w : ℝ) : Pair :=
  ⟨w + B.psi + riskPremium r B.p1 (caraPower r B) + (1 - B.p1) * caraPower r B,
    w + B.psi + riskPremium r B.p1 (caraPower r B) - B.p1 * caraPower r B⟩

/-- **Equations (5.89)-(5.90)** (Laffont-Martimort, p. 223), for any `w`: this contract is feasible,
costs `w + ψ + c(π₁, Δt^SB)`, and is the only one of least cost among all feasible contracts. Both
constraints bind. -/
theorem equation_5_89_5_90 (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) (w : ℝ) :
    CaraFeasible r B w (caraContract r B w) ∧
      (caraContract r B w).mean B.p1 = w + B.psi + riskPremium r B.p1 (caraPower r B) ∧
      (∀ t, CaraFeasible r B w t → (caraContract r B w).mean B.p1 ≤ t.mean B.p1 ∧
        (t.mean B.p1 ≤ (caraContract r B w).mean B.p1 → t = caraContract r B w)) ∧
      B.p1 * caraU r ((caraContract r B w).hi - B.psi) +
        (1 - B.p1) * caraU r ((caraContract r B w).lo - B.psi) = caraU r w ∧
      B.p0 * caraU r (caraContract r B w).hi + (1 - B.p0) * caraU r (caraContract r B w).lo =
        caraU r w := by
  have hD := caraPower_pos hr hi
  have hiff := (caraFeasible_iff hr B w).1 hi
  have e1 : (caraContract r B w).mean B.p1 = w + B.psi + riskPremium r B.p1 (caraPower r B) := by
    simp only [caraContract, Pair.mean]; ring
  have e2 : (caraContract r B w).hi - (caraContract r B w).lo = caraPower r B := by
    simp only [caraContract]; ring
  have hmono := riskPremium_strictMonoOn (p := B.p1) hr B.p1_pos B.p1_lt_one
  refine ⟨(hiff _).2 ⟨e2.ge, by rw [e1, e2]⟩, e1, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hiff t).1 ht
    have h3 := hmono.monotoneOn (Set.mem_Ici.2 hD.le) (Set.mem_Ici.2 (hD.le.trans h1)) h1
    refine ⟨by rw [e1]; linarith, fun h4 => ?_⟩
    rw [e1] at h4
    have h5 : caraPower r B = t.hi - t.lo :=
      hmono.injOn (Set.mem_Ici.2 hD.le) (Set.mem_Ici.2 (hD.le.trans h1)) (by linarith)
    have h6 : t.mean B.p1 = w + B.psi + riskPremium r B.p1 (caraPower r B) :=
      le_antisymm h4 (by rw [h5]; exact h2)
    unfold Pair.mean at h6
    ext
    · simp only [caraContract]; rw [← h6, h5]; ring
    · simp only [caraContract]; rw [← h6, h5]; ring
  · rw [equation_5_84 hr B.p1_pos.le B.p1_lt_one.le,
      show (caraContract r B w).hi - B.psi - ((caraContract r B w).lo - B.psi) =
        (caraContract r B w).hi - (caraContract r B w).lo by ring, e2]
    congr 1
    unfold Pair.mean at e1; linarith
  · rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, e2]
    congr 1
    have h1 := ((equation_5_87_5_88 hr hi).2.2 _).2 rfl
    have h2 := (caraContract r B w).mean_sub_mean B.p1 B.p0
    rw [e2, e1] at h2
    unfold Binary.dp at h1
    unfold Pair.mean at h2
    linarith

/-- **Equation (5.91) and the choice of effort** (Laffont-Martimort, p. 223). Without effort the
least expected transfer is `w`, paid as a constant wage; under complete information effort costs
`w + ψ`. So the principal induces effort in the second best iff `Δπ ΔS ≥ ψ + c(π₁, Δt^SB)` and in
the first best iff `Δπ ΔS ≥ ψ`; the difference is strictly positive. -/
theorem claim_5_cara_effort (hr : 0 < r) {B : Binary} (hi : CaraInducible r B) (w : ℝ) (S : Pair) :
    (∀ t : Pair, caraU r w ≤ B.p0 * caraU r t.hi + (1 - B.p0) * caraU r t.lo → w ≤ t.mean B.p0) ∧
      (∀ t : Pair,
        caraU r w ≤ B.p1 * caraU r (t.hi - B.psi) + (1 - B.p1) * caraU r (t.lo - B.psi) →
          w + B.psi ≤ t.mean B.p1) ∧
      (S.mean B.p0 - w ≤ S.mean B.p1 - (caraContract r B w).mean B.p1 ↔
        B.psi + riskPremium r B.p1 (caraPower r B) ≤ B.benefit S) ∧
      (S.mean B.p0 - w ≤ S.mean B.p1 - (w + B.psi) ↔ B.psi ≤ B.benefit S) ∧
      0 < riskPremium r B.p1 (caraPower r B) := by
  have e : S.mean B.p1 - S.mean B.p0 = B.benefit S := S.mean_sub_mean _ _
  have e1 := (equation_5_89_5_90 hr hi w).2.1
  have hD := caraPower_pos hr hi
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [equation_5_84 hr B.p0_nonneg B.p0_lt_one.le, (caraU_strictMono hr).le_iff_le] at ht
    have := riskPremium_nonneg hr B.p0_nonneg B.p0_lt_one.le (t.hi - t.lo)
    unfold Pair.mean; linarith
  · rw [equation_5_84 hr B.p1_pos.le B.p1_lt_one.le, (caraU_strictMono hr).le_iff_le] at ht
    have := riskPremium_nonneg hr B.p1_pos.le B.p1_lt_one.le (t.hi - B.psi - (t.lo - B.psi))
    unfold Pair.mean; linarith
  · rw [e1]; constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · have := riskPremium_strictMonoOn (p := B.p1) hr B.p1_pos B.p1_lt_one (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hD.le) hD
    rwa [riskPremium_zero] at this

/-- **Remark 2** (Laffont-Martimort, p. 224): with an outside option of certainty equivalent `w` the
optimal transfers are those for `w = 0` plus `w`. More generally the whole feasible set is
translated. -/
theorem claim_5_translation (hr : 0 < r) (B : Binary) (w : ℝ) :
    caraContract r B w = (caraContract r B 0).map (fun x => x + w) ∧
      ∀ t : Pair, CaraFeasible r B 0 t ↔ CaraFeasible r B w (t.map fun x => x + w) := by
  constructor
  · ext <;> simp only [caraContract, Pair.map] <;> ring
  · intro t
    rw [equation_5_85_5_86 hr, equation_5_85_5_86 hr]
    have e : ∀ q, (t.map fun x => x + w).mean q = t.mean q + w := fun q => by
      simp only [Pair.map, Pair.mean]; ring
    have e2 : (t.map fun x => x + w).hi - (t.map fun x => x + w).lo = t.hi - t.lo := by
      simp only [Pair.map]; ring
    rw [e, e, e2]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **Remark 3** (Laffont-Martimort, p. 224): as `r → 0` the risk premium is `r π (1 - π) x²/2` to
the first order. -/
theorem claim_5_small_risk (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℝ) :
    Filter.Tendsto (fun r => riskPremium r p x / r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (p * (1 - p) * x ^ 2 / 2)) := by
  have hpos : ∀ r, 0 < premiumArg r p x := fun r =>
    lt_of_lt_of_le one_pos (one_le_premiumArg h0 h1 x)
  have hF : ∀ r, HasDerivAt (fun r => premiumArg r p x)
      (p * (1 - p) * x * (Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x))))) r := by
    intro r
    have a1 : HasDerivAt (fun r : ℝ => -(r * ((1 - p) * x))) (-(1 * ((1 - p) * x))) r :=
      ((hasDerivAt_id r).mul_const _).neg
    have a2 : HasDerivAt (fun r : ℝ => r * (p * x)) (1 * (p * x)) r :=
      (hasDerivAt_id r).mul_const _
    exact ((a1.exp.const_mul p).add (a2.exp.const_mul (1 - p))).congr_deriv (by ring)
  have hcont : ContinuousAt (fun r => premiumArg r p x) 0 := (hF 0).continuousAt
  have hF0 : premiumArg 0 p x = 1 := by simp [premiumArg]
  have hlog : Filter.Tendsto (fun r => Real.log (premiumArg r p x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have := (hcont.log (hpos 0).ne').tendsto
    rw [hF0, Real.log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsq : Filter.Tendsto (fun r : ℝ => r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun r : ℝ => r ^ 2) (nhds 0) (nhds (0 ^ 2)) :=
      (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hslope : Filter.Tendsto
      (fun r => (Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x)))) / r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have a1 : HasDerivAt (fun r : ℝ => -(r * ((1 - p) * x))) (-(1 * ((1 - p) * x))) 0 :=
      ((hasDerivAt_id 0).mul_const _).neg
    have a2 : HasDerivAt (fun r : ℝ => r * (p * x)) (1 * (p * x)) 0 :=
      (hasDerivAt_id 0).mul_const _
    have a3 : HasDerivAt (fun r => Real.exp (r * (p * x)) - Real.exp (-(r * ((1 - p) * x)))) x 0 :=
      (a2.exp.sub a1.exp).congr_deriv (by simp only [zero_mul, neg_zero, Real.exp_zero]; ring)
    have a4 := (hasDerivAt_iff_tendsto_slope.1 a3).mono_left
      (nhdsWithin_mono 0 (fun y (hy : (0 : ℝ) < y) => hy.ne' : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
    refine a4.congr fun r => ?_
    simp [slope_def_field]
  have key : Filter.Tendsto (fun r => Real.log (premiumArg r p x) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (p * (1 - p) * x ^ 2 / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT
      (f' := fun r => p * (1 - p) * x * (Real.exp (r * (p * x)) -
        Real.exp (-(r * ((1 - p) * x)))) / premiumArg r p x) (g' := fun r => 2 * r)
      (Filter.Eventually.of_forall fun r => (hF r).log (hpos r).ne')
      (Filter.Eventually.of_forall fun r => by simpa using hasDerivAt_pow 2 r)
      ?_ hlog hsq ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero two_ne_zero (ne_of_gt hr)
    · have h2 : Filter.Tendsto (fun r => premiumArg r p x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have := hcont.tendsto
        rw [hF0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h3 := (hslope.const_mul (p * (1 - p) * x / 2)).div h2 one_ne_zero
      rw [show p * (1 - p) * x / 2 * x / 1 = p * (1 - p) * x ^ 2 / 2 by ring] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : r ≠ 0 := ne_of_gt hr
      have := (hpos r).ne'
      simp only [Pi.div_apply]
      field_simp
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  unfold riskPremium; field_simp

/-- **Remark 3**, continued: `Δt^SB → ψ/Δπ` as `r → 0`; in particular effort can be induced for all
small `r`. -/
theorem claim_5_small_risk_power (B : Binary) :
    (∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), CaraInducible r B) ∧
      Filter.Tendsto (fun r => caraPower r B) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (B.psi / B.dp)) := by
  have hd := B.dp_pos
  have hE : HasDerivAt (fun r : ℝ => Real.exp (r * B.psi)) B.psi 0 := by
    have a2 : HasDerivAt (fun r : ℝ => r * B.psi) (1 * B.psi) 0 := (hasDerivAt_id 0).mul_const _
    exact a2.exp.congr_deriv (by simp)
  have hN : HasDerivAt (fun r : ℝ => 1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1))
      (-(B.psi * (1 - B.p1))) 0 := (hE.mul_const _).const_sub _
  have hM : HasDerivAt (fun r : ℝ => Real.exp (r * B.psi) * B.p1 - B.p0) (B.psi * B.p1) 0 :=
    (hE.mul_const _).sub_const _
  have eN : 1 - B.p0 - Real.exp (0 * B.psi) * (1 - B.p1) = B.dp := by
    simp only [zero_mul, Real.exp_zero, Binary.dp]; ring
  have eM : Real.exp (0 * B.psi) * B.p1 - B.p0 = B.dp := by
    simp only [zero_mul, Real.exp_zero, Binary.dp]; ring
  constructor
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h1 : 0 < 1 - B.p0 - Real.exp (0 * B.psi) * (1 - B.p1) := by rw [eN]; exact hd
    filter_upwards [hN.continuousAt.eventually_const_lt h1] with r hr
    exact sub_pos.1 hr
  · have hQ := (hN.div hM (by rw [eM]; exact hd.ne')).log (by
      simp only [Pi.div_apply]; rw [eN, eM]; exact (div_pos hd hd).ne')
    have hQ' : HasDerivAt (fun r : ℝ => Real.log ((1 - B.p0 - Real.exp (r * B.psi) * (1 - B.p1)) /
        (Real.exp (r * B.psi) * B.p1 - B.p0))) (-(B.psi / B.dp)) 0 := by
      refine hQ.congr_deriv ?_
      simp only [Pi.div_apply]
      rw [eN, eM]
      field_simp; ring
    have h4 := (hasDerivAt_iff_tendsto_slope.1 hQ'.neg).mono_left
      (nhdsWithin_mono 0 (fun y (hy : (0 : ℝ) < y) => hy.ne' : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
    rw [neg_neg] at h4
    refine h4.congr fun r => ?_
    have h0 : Real.log ((1 - B.p0 - Real.exp (0 * B.psi) * (1 - B.p1)) /
        (Real.exp (0 * B.psi) * B.p1 - B.p0)) = 0 := by
      rw [eN, eM, div_self hd.ne', Real.log_one]
    simp only [slope_def_field, Pi.neg_apply, h0, caraPower]
    ring

/-- The power of incentives with mean-variance preferences `E t - ψ - (r/2) var t`, corrected. -/
noncomputable def meanVariancePower (r : ℝ) (B : Binary) : ℝ :=
  (1 - Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))) / (r * (1 - B.p1 - B.p0))

/-- **Remark 3, the explicit solution** (Laffont-Martimort, p. 224), corrected. With mean-variance
preferences the binding incentive constraint is
`Δπ x = ψ + r π₁ (1 - π₁) x²/2 - r π₀ (1 - π₀) x²/2`, and
`x = (1 - √(1 - (2 r ψ/Δπ)(1 - π₁ - π₀)))/(r (1 - π₁ - π₀))` solves it when the root exists and
`π₀ + π₁ ≠ 1`; for `π₀ + π₁ = 1` the solution is `ψ/Δπ`. The solution tends to `ψ/Δπ` as `r → 0`. -/
theorem claim_5_mean_variance (B : Binary) :
    (∀ r, 0 < r → 1 - B.p1 - B.p0 ≠ 0 → 0 ≤ 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0) →
      0 < meanVariancePower r B ∧ B.dp * meanVariancePower r B = B.psi +
        r * (B.p1 * (1 - B.p1) * meanVariancePower r B ^ 2 / 2) -
        r * (B.p0 * (1 - B.p0) * meanVariancePower r B ^ 2 / 2)) ∧
      (1 - B.p1 - B.p0 = 0 → ∀ r, B.dp * (B.psi / B.dp) = B.psi +
        r * (B.p1 * (1 - B.p1) * (B.psi / B.dp) ^ 2 / 2) -
        r * (B.p0 * (1 - B.p0) * (B.psi / B.dp) ^ 2 / 2)) ∧
      (1 - B.p1 - B.p0 ≠ 0 → Filter.Tendsto (fun r => meanVariancePower r B)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.psi / B.dp))) := by
  have hd := B.dp_pos
  have hpsi := B.psi_pos
  -- the root in the form without a difference
  have hroot : ∀ r, r ≠ 0 → 1 - B.p1 - B.p0 ≠ 0 →
      0 ≤ 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0) → meanVariancePower r B =
        2 * B.psi / B.dp / (1 + Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))) := by
    intro r hr hs hq
    have h1 := Real.sq_sqrt hq
    have h2 := Real.sqrt_nonneg (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
    unfold meanVariancePower
    set q := Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
    rw [div_eq_div_iff (mul_ne_zero hr hs) (by linarith)]
    linear_combination -h1
  refine ⟨fun r hr hs hq => ?_, fun hs r => ?_, fun hs => ?_⟩
  · have h1 := Real.sq_sqrt hq
    have h2 := Real.sqrt_nonneg (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
    constructor
    · rw [hroot r hr.ne' hs hq]
      exact div_pos (div_pos (by linarith) hd) (by linarith)
    · unfold meanVariancePower
      set q := Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
      have h3 : B.dp * q ^ 2 = B.dp - 2 * r * B.psi * (1 - B.p1 - B.p0) := by
        rw [h1]; field_simp
      have h4 : B.p1 * (1 - B.p1) - B.p0 * (1 - B.p0) = B.dp * (1 - B.p1 - B.p0) := by
        unfold Binary.dp; ring
      have h5 : ∀ y : ℝ, r * (B.p1 * (1 - B.p1) * y ^ 2 / 2) - r * (B.p0 * (1 - B.p0) * y ^ 2 / 2) =
          r * (B.dp * (1 - B.p1 - B.p0)) * y ^ 2 / 2 := fun y => by rw [← h4]; ring
      rw [add_sub_assoc, h5]
      generalize 1 - B.p1 - B.p0 = s at *
      have hr0 := hr.ne'
      field_simp
      linear_combination -h3
  · have h4 : B.p1 * (1 - B.p1) = B.p0 * (1 - B.p0) := by
      have : B.p1 * (1 - B.p1) - B.p0 * (1 - B.p0) = (B.p1 - B.p0) * (1 - B.p1 - B.p0) := by ring
      rw [hs, mul_zero] at this; linarith
    rw [mul_div_cancel₀ _ hd.ne', h4]; ring
  · have hc : ContinuousAt (fun r : ℝ => 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)) 0 := by
      fun_prop
    have h0 : (1 : ℝ) - 2 * 0 * B.psi / B.dp * (1 - B.p1 - B.p0) = 1 := by ring
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < 1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hc.eventually_const_lt (lt_of_lt_of_eq one_pos h0.symm))
    have h5 : Filter.Tendsto (fun r : ℝ => 2 * B.psi / B.dp /
        (1 + Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)))) (nhds 0)
        (nhds (B.psi / B.dp)) := by
      have h6 : ContinuousAt (fun r : ℝ => 2 * B.psi / B.dp /
          (1 + Real.sqrt (1 - 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)))) 0 := by
        refine continuousAt_const.div (continuousAt_const.add hc.sqrt) ?_
        rw [h0, Real.sqrt_one]; norm_num
      have := h6.tendsto
      rw [h0, Real.sqrt_one, show 2 * B.psi / B.dp / (1 + 1) = B.psi / B.dp by ring] at this
      exact this
    refine (h5.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
    exact (hroot r (ne_of_gt hr0) hs hr.le).symm

/-- **The printed solution of Remark 3 is wrong**: `(-1 + √(1 + (2 r ψ/Δπ)(1 - π₁ - π₀)))/(r (1 -
π₁ - π₀))` never solves the binding incentive constraint with mean-variance preferences. -/
theorem claim_5_mean_variance_printed_false (B : Binary) (hr : 0 < r) (hs : 1 - B.p1 - B.p0 ≠ 0)
    (hq : 0 ≤ 1 + 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0)) :
    let x := (-1 + Real.sqrt (1 + 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))) /
      (r * (1 - B.p1 - B.p0))
    B.dp * x ≠ B.psi + r * (B.p1 * (1 - B.p1) * x ^ 2 / 2) -
      r * (B.p0 * (1 - B.p0) * x ^ 2 / 2) := by
  intro x h
  have hd := B.dp_pos
  have h1 := Real.sq_sqrt hq
  set q := Real.sqrt (1 + 2 * r * B.psi / B.dp * (1 - B.p1 - B.p0))
  have h3 : B.dp * q ^ 2 = B.dp + 2 * r * B.psi * (1 - B.p1 - B.p0) := by
    rw [h1]; field_simp
  have h4 : B.p1 * (1 - B.p1) - B.p0 * (1 - B.p0) = B.dp * (1 - B.p1 - B.p0) := by
    unfold Binary.dp; ring
  have hx : r * (1 - B.p1 - B.p0) * x = -1 + q := mul_div_cancel₀ _ (mul_ne_zero hr.ne' hs)
  have h6 : B.dp * x = B.psi - r * (B.dp * (1 - B.p1 - B.p0)) * x ^ 2 / 2 := by
    have h7 : 2 * r * (1 - B.p1 - B.p0) * (B.dp * x) = 2 * r * (1 - B.p1 - B.p0) *
        (B.psi - r * (B.dp * (1 - B.p1 - B.p0)) * x ^ 2 / 2) := by
      have e : q = 1 + r * (1 - B.p1 - B.p0) * x := by linarith
      rw [e] at h3
      linear_combination h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hr.ne') hs) h7
  have h8 : r * (B.dp * (1 - B.p1 - B.p0)) * x ^ 2 = 0 := by
    rw [← h4] at h6 ⊢; linarith
  have h9 : x = 0 := by
    rcases mul_eq_zero.1 h8 with h | h
    · exact absurd h (mul_ne_zero hr.ne' (mul_ne_zero hd.ne' hs))
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  rw [h9] at h6
  have := B.psi_pos
  simp at h6; linarith

/-- An instance: for `π₀ = 1/4`, `π₁ = 1/2`, `ψ = 1`, effort can be induced iff `r < ln(3/2)`. -/
theorem caraInducible_instance (r : ℝ) :
    CaraInducible r Binary.instanceA ↔ r < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  simp only [CaraInducible, Binary.instanceA, mul_one]
  constructor <;> intro h <;> linarith

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Redistribution and moral hazard

Laffont and Martimort, Section 5.5 (pp. 224-226). A government chooses transfers for a population of
identical agents, balances its budget on average, and maximizes the utility of an agent.

* `fullInsurance_best`: with verifiable effort, or without effort, full insurance is the only best
  scheme, (5.94)-(5.95).
* `scheme_iff`: the schemes that induce effort are the competitive insurance contracts of Chapter 4
  with wealth `q̄` and loss `q̄ - q̲`.
* `equation_5_98_5_99`: existence and uniqueness of the optimal scheme; both constraints bind.
* `equation_5_96_5_97`: its multipliers; the printed formula of `λ` lacks a denominator.
* `claim_5_less_effort`: (5.100) is strictly more stringent than (5.102);
  `claim_5_less_effort_instance`: an economy in which effort is only first-best optimal.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

variable {B : Binary} {U : Utility} {q : Pair}

/-- The redistributive schemes that induce effort: admissible transfers, the budget constraint
(5.92) and the incentive constraint (5.93), whose left side has the probability `π₁` twice. -/
def SchemeFeasible (B : Binary) (U : Utility) (q t : Pair) : Prop :=
  t.InSet U.transfers ∧ 0 ≤ B.p1 * (q.hi - t.hi) + (1 - B.p1) * (q.lo - t.lo) ∧
    (t.map U.u).mean B.p0 ≤ (t.map U.u).mean B.p1 - B.psi

/-- A scheme that maximizes the utility of the agents among all schemes that induce effort. -/
def IsBestScheme (B : Binary) (U : Utility) (q t : Pair) : Prop :=
  SchemeFeasible B U q t ∧ ∀ s, SchemeFeasible B U q s →
    (s.map U.u).mean B.p1 - B.psi ≤ (t.map U.u).mean B.p1 - B.psi

/-- **Equations (5.94)-(5.95)** (Laffont-Martimort, p. 225): with a probability `p` of success, a
scheme with a balanced budget gives at most the utility of the average output, and for a risk-averse
agent and `0 < p < 1` only full insurance reaches it. With `p = π₁` this is the scheme with
verifiable effort, with `p = π₀` the one without effort. -/
theorem fullInsurance_best {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hq : q.mean p ∈ U.transfers) :
    ((Pair.const (q.mean p)).map U.u).mean p = U.u (q.mean p) ∧
      (∀ t : Pair, t.InSet U.transfers → t.mean p ≤ q.mean p →
        (t.map U.u).mean p ≤ U.u (q.mean p)) ∧
      (U.RiskAverse → 0 < p → p < 1 → ∀ t : Pair, t.InSet U.transfers → t.mean p ≤ q.mean p →
        U.u (q.mean p) ≤ (t.map U.u).mean p → t = Pair.const (q.mean p)) := by
  have hv : ∀ t : Pair, t.InSet U.transfers → (t.map U.u).InSet U.levels := fun t ht =>
    ⟨U.u_mem _ ht.1, U.u_mem _ ht.2⟩
  have key : ∀ t : Pair, t.InSet U.transfers → t.mean p ≤ q.mean p →
      (t.map U.u).mean p ≤ U.u (q.mean p) := by
    intro t ht hb
    obtain ⟨hm, hj⟩ := U.jensen_pair h0 h1 (hv t ht)
    rw [Binary.map_h_map_u ht] at hj
    refine (U.h_le_iff hm (U.u_mem _ hq)).1 ?_
    rw [U.h_u _ hq]; exact hj.trans hb
  refine ⟨Pair.mean_const _ _, key, fun hU hp hp1 t ht hb hge => ?_⟩
  have heq := le_antisymm (key t ht hb) hge
  have hsame : t.hi = t.lo := by
    by_contra hne
    have hne' : (t.map U.u).hi ≠ (t.map U.u).lo := fun h =>
      hne (by rw [← U.h_u _ ht.1, ← U.h_u _ ht.2]; exact congrArg U.h h)
    have := hU.jensen_pair_lt hp hp1 (hv t ht) hne'
    rw [Binary.map_h_map_u ht, heq, U.h_u _ hq] at this
    linarith
  have h3 : U.u t.lo = U.u (q.mean p) := by
    rw [← heq]; simp only [Pair.map, Pair.mean, hsame]; ring
  have h4 : t.lo = q.mean p := U.u_strictMono.injOn ht.2 hq h3
  ext
  · exact hsame.trans h4
  · exact h4

/-- **Equation (5.94)** (Laffont-Martimort, p. 225): with verifiable effort the first-order
conditions `u'(t̄) = μ` and `u'(t̲) = μ` have a multiplier iff the scheme is full insurance, and the
multiplier is then positive. -/
theorem equation_5_94 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {t : Pair}
    (ht : t.InSet (interior U.transfers)) (hv : (t.map U.u).InSet (interior U.levels)) :
    ((∃ mu, B.p1 * du t.hi = mu * B.p1 ∧ (1 - B.p1) * du t.lo = mu * (1 - B.p1)) ↔ t.hi = t.lo) ∧
      ∀ mu, B.p1 * du t.hi = mu * B.p1 → 0 < mu := by
  have hp := B.p1_pos.ne'
  have hq := (sub_pos.2 B.p1_lt_one).ne'
  have k1 := U.h_u _ (interior_subset ht.1)
  have k2 := U.h_u _ (interior_subset ht.2)
  refine ⟨⟨?_, fun h => ⟨du t.hi, mul_comm _ _, by rw [h, mul_comm]⟩⟩, fun mu h => ?_⟩
  · rintro ⟨mu, h1, h2⟩
    have e1 : du t.hi = mu := mul_left_cancel₀ hp (h1.trans (mul_comm _ _))
    have e2 : du t.lo = mu := mul_left_cancel₀ hq (h2.trans (mul_comm _ _))
    have h3 := (Utility.inv_marginal_eq_iff hU hdu hv.1 hv.2).1 (by
      simp only [Pair.map, k1, k2, e1, e2])
    rw [← k1, ← k2]; exact congrArg U.h h3
  · have e1 : du t.hi = mu := mul_left_cancel₀ hp (h.trans (mul_comm _ _))
    rw [← e1]; exact (hdu _ ht.1).2

/-- **The link with Section 4.10.5** (p. 226): in utility levels, the schemes that induce effort are
the insurance contracts of Chapter 4 for wealth `q̄` and loss `q̄ - q̲`. -/
theorem scheme_iff {t : Pair} (ht : t.InSet U.transfers) :
    (SchemeFeasible B U q t ↔ CompetitiveFeasible B U q.hi (q.hi - q.lo) (t.map U.u)) ∧
      (IsBestScheme B U q t ↔ IsCompetitive B U q.hi (q.hi - q.lo) (t.map U.u)) := by
  have h1 : ∀ s : Pair, s.InSet U.transfers →
      (SchemeFeasible B U q s ↔ CompetitiveFeasible B U q.hi (q.hi - q.lo) (s.map U.u)) := by
    intro s hs
    have e1 : U.h (s.map U.u).hi = s.hi := U.h_u _ hs.1
    have e2 : U.h (s.map U.u).lo = s.lo := U.h_u _ hs.2
    unfold SchemeFeasible CompetitiveFeasible
    rw [e1, e2, Binary.level_ic_iff, sub_sub_cancel]
    constructor
    · rintro ⟨-, a, b⟩; exact ⟨⟨U.u_mem _ hs.1, U.u_mem _ hs.2⟩, b, a⟩
    · rintro ⟨-, a, b⟩; exact ⟨hs, b, a⟩
  refine ⟨h1 t ht, ?_⟩
  unfold IsBestScheme IsCompetitive
  rw [h1 t ht]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h s hs => h _ ((h1 s hs.1).1 hs)⟩
  have hs : (v.map U.h).InSet U.transfers := ⟨U.h_mem _ hv.1.1, U.h_mem _ hv.1.2⟩
  have := h _ ((h1 _ hs).2 (by rw [Binary.map_u_map_h hv.1]; exact hv))
  rwa [Binary.map_u_map_h hv.1] at this

/-- **Equations (5.98)-(5.99)** (Laffont-Martimort, p. 226), with existence and uniqueness. Let
punishments be unbounded, the average output `Q = π₁ q̄ + (1 - π₁) q̲` be an admissible transfer and
the level `u(Q) + (1 - π₁) ψ/Δπ` be available. Then exactly one scheme is best among all schemes
that induce effort. Its budget and incentive constraints bind, `t̄ > t̲`, and the agents get less
than `u(Q) - ψ`, which is what they get with verifiable effort, (5.101). -/
theorem equation_5_98_5_99 (hU : U.RiskAverse) (hdeep : U.DeepPunishment)
    (hQ : q.mean B.p1 ∈ U.transfers)
    (hhi : U.u (q.mean B.p1) + (1 - B.p1) * (B.psi / B.dp) ∈ U.levels) :
    ∃ t, IsBestScheme B U q t ∧ (∀ s, IsBestScheme B U q s → s = t) ∧
      t.mean B.p1 = q.mean B.p1 ∧ U.u t.hi - U.u t.lo = B.psi / B.dp ∧ t.lo < t.hi ∧
      (t.map U.u).mean B.p1 - B.psi < U.u (q.mean B.p1) - B.psi ∧
      ∃ UM, t = B.bindingContract U UM ∧ (B.binding UM).InSet U.levels ∧
        (t.map U.u).mean B.p1 - B.psi = UM := by
  have eQ : q.hi - (q.hi - q.lo) * (1 - B.p1) = q.mean B.p1 := by unfold Pair.mean; ring
  obtain ⟨UM, hb, hC, -⟩ := competitive_exists (B := B) hdeep (w := q.hi) (d := q.hi - q.lo)
    (by rw [eQ]; exact hQ) (by rw [eQ]; exact hhi)
  obtain ⟨h1, h2, h3, h4, h5⟩ := equation_4_87 hU hb hC
  have hin : (B.bindingContract U UM).InSet U.transfers := ⟨U.h_mem _ hb.1, U.h_mem _ hb.2⟩
  have e : (B.bindingContract U UM).map U.u = B.binding UM := Binary.map_u_map_h hb
  have hloss := (claim_4_competitive_loss hU (by rw [eQ]; exact hQ) hb hC).2
  rw [eQ] at hloss
  refine ⟨B.bindingContract U UM, (scheme_iff hin).2.2 (by rw [e]; exact h1), fun s hs => ?_,
    ?_, ?_, (U.h_lt_iff hb.2 hb.1).2 (B.binding_lt UM), by rw [e, h3]; exact hloss,
    UM, rfl, hb, by rw [e]; exact h3⟩
  · have := h2 _ ((scheme_iff hs.1.1).2.1 hs)
    rw [← Binary.map_h_map_u hs.1.1, this]; rfl
  · rw [← Binary.secondBestCost_eq, hC, eQ]
  · have a := congrArg Pair.hi e
    have b := congrArg Pair.lo e
    simp only [Pair.map] at a b
    rw [a, b]; exact h4

/-- **Equations (5.96)-(5.97)** (Laffont-Martimort, pp. 225-226): for marginal utilities
`a = u'(t̄)` and `b = u'(t̲)` with `0 < a < b` (that is `t̄ > t̲`) the two first-order conditions
have exactly one solution, `μ = a b/D > 0` and `λ = π₁ (1 - π₁)(b - a)/(Δπ D) > 0` with
`D = π₁ b + (1 - π₁) a`. The book prints `λ` without `D`; that value solves (5.96) only if
`D = 1`. -/
theorem equation_5_96_5_97 (B : Binary) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let D := B.p1 * b + (1 - B.p1) * a
    let mu := a * b / D
    let lam := B.p1 * (1 - B.p1) * (b - a) / (B.dp * D)
    0 < mu ∧ 0 < lam ∧
      (∀ l m : ℝ, (a * (B.p1 + l * B.dp) = B.p1 * m ∧
        b * (1 - B.p1 - l * B.dp) = (1 - B.p1) * m) ↔ l = lam ∧ m = mu) ∧
      (a * (B.p1 + B.p1 * (1 - B.p1) / B.dp * (b - a) * B.dp) = B.p1 * mu ↔ D = 1) := by
  intro D mu lam
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  have hD : 0 < D := add_pos (mul_pos hp (ha.trans hab)) (mul_pos hq ha)
  have e1 : lam * B.dp * D = B.p1 * (1 - B.p1) * (b - a) := by simp only [lam]; field_simp
  have e2 : mu * D = a * b := div_mul_cancel₀ _ hD.ne'
  have s1 : a * (B.p1 + lam * B.dp) = B.p1 * mu := by
    refine mul_right_cancel₀ hD.ne' ?_
    linear_combination a * e1 - B.p1 * e2
  have s2 : b * (1 - B.p1 - lam * B.dp) = (1 - B.p1) * mu := by
    refine mul_right_cancel₀ hD.ne' ?_
    linear_combination (-b) * e1 - (1 - B.p1) * e2
  refine ⟨div_pos (mul_pos ha (ha.trans hab)) hD,
    div_pos (mul_pos (mul_pos hp hq) (sub_pos.2 hab)) (mul_pos hd hD), fun l m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2⟩
    have k1 : m * D = a * b := by linear_combination (-b) * h1 - a * h2
    have k2 : m = mu := mul_right_cancel₀ hD.ne' (k1.trans e2.symm)
    refine ⟨?_, k2⟩
    rw [k2, ← s1] at h1
    exact mul_right_cancel₀ hd.ne' (add_left_cancel (mul_left_cancel₀ ha.ne' h1))
  · rintro ⟨rfl, rfl⟩; exact ⟨s1, s2⟩
  · rw [← s1]
    have k3 : B.p1 * (1 - B.p1) / B.dp * (b - a) * B.dp = lam * B.dp * D := by
      rw [e1]; field_simp
    rw [k3]
    have hl : 0 < lam * B.dp := mul_pos (div_pos (mul_pos (mul_pos hp hq) (sub_pos.2 hab))
      (mul_pos hd hD)) hd
    constructor
    · intro h
      have h1 := add_left_cancel (mul_left_cancel₀ ha.ne' h)
      exact mul_left_cancel₀ hl.ne' (h1.trans (mul_one _).symm)
    · intro h; rw [h, mul_one]

/-- The multipliers at the optimal scheme are those of `equation_5_96_5_97`: marginal utility is
smaller after a success. -/
theorem scheme_marginals (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {UM : ℝ}
    (hb : (B.binding UM).InSet (interior U.levels)) :
    0 < du (B.bindingContract U UM).hi ∧
      du (B.bindingContract U UM).hi < du (B.bindingContract U UM).lo := by
  have h1 := (hdu _ (U.h_mem_interior hb.1)).2
  have h2 := (hdu _ (U.h_mem_interior hb.2)).2
  have h3 := Utility.inv_marginal_lt hU hdu hb.2 hb.1 (B.binding_lt UM)
  exact ⟨h1, (one_div_lt_one_div h2 h1).1 h3⟩

/-- **Moral hazard reduces effort** (Laffont-Martimort, p. 226). `V₁` is the utility of the agents
at the best scheme that induces effort and `u(π₀ q̄ + (1 - π₀) q̲)` their utility without effort. If
effort is optimal under moral hazard, (5.100), it is strictly optimal in the first best, (5.102). -/
theorem claim_5_less_effort (hU : U.RiskAverse) (hdeep : U.DeepPunishment)
    (hQ : q.mean B.p1 ∈ U.transfers)
    (hhi : U.u (q.mean B.p1) + (1 - B.p1) * (B.psi / B.dp) ∈ U.levels) {t : Pair}
    (ht : IsBestScheme B U q t)
    (h : U.u (q.mean B.p0) ≤ (t.map U.u).mean B.p1 - B.psi) :
    U.u (q.mean B.p0) < U.u (q.mean B.p1) - B.psi := by
  obtain ⟨s, -, hs, -, -, -, hlt, -⟩ := equation_5_98_5_99 hU hdeep hQ hhi
  rw [hs t ht] at h
  exact h.trans_lt hlt

/-- **An economy in which moral hazard removes effort**: `u(t) = log(1 + t)`, `π₀ = 0`, `π₁ = 1/2`,
`ψ = log 2`, outputs `5/2` and `0`. The best scheme that induces effort gives the agents
`log(9/10) < 0`, less than the utility `0` without effort, while with verifiable effort they would
get `log(9/8) > 0`. -/
theorem claim_5_less_effort_instance :
    ∃ (B : Binary) (q : Pair) (t : Pair), IsBestScheme B logUtility q t ∧
      (t.map logUtility.u).mean B.p1 - B.psi = Real.log (9 / 10) ∧
      logUtility.u (q.mean B.p1) - B.psi = Real.log (9 / 8) ∧
      (t.map logUtility.u).mean B.p1 - B.psi < logUtility.u (q.mean B.p0) ∧
      logUtility.u (q.mean B.p0) < logUtility.u (q.mean B.p1) - B.psi := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : Binary := ⟨0, 1 / 2, Real.log 2, le_rfl, by norm_num, by norm_num, hl⟩
  let q : Pair := ⟨5 / 2, 0⟩
  have e2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have e9 : Real.exp (Real.log (9 / 10)) = 9 / 10 := Real.exp_log (by norm_num)
  have hdp : B.dp = 1 / 2 := by simp only [B, Binary.dp]; norm_num
  have hC : B.secondBestCost logUtility (Real.log (9 / 10)) = q.mean B.p1 := by
    rw [secondBestCost_log]
    have a : (B.binding (Real.log (9 / 10))).hi =
        Real.log (9 / 10) + (Real.log 2 + Real.log 2) := by
      simp only [Binary.binding, hdp]; simp only [B]; ring
    have b : (B.binding (Real.log (9 / 10))).lo = Real.log (9 / 10) := by
      simp only [Binary.binding, hdp]; simp only [B]; ring
    rw [a, b, Real.exp_add, Real.exp_add, e2, e9]
    simp only [B, q, Pair.mean]; norm_num
  have hin : ∀ R, (B.binding R).InSet logUtility.levels := fun R => ⟨Set.mem_univ _, Set.mem_univ _⟩
  have eQ : q.hi - (q.hi - q.lo) * (1 - B.p1) = q.mean B.p1 := by unfold Pair.mean; ring
  obtain ⟨h1, -, h3, -⟩ := equation_4_87 (B := B) (w := q.hi) (d := q.hi - q.lo)
    logUtility_riskAverse (hin (Real.log (9 / 10))) (by rw [eQ]; exact hC)
  have e : (B.bindingContract logUtility (Real.log (9 / 10))).map logUtility.u =
    B.binding (Real.log (9 / 10)) := Binary.map_u_map_h (hin _)
  have ht : (B.bindingContract logUtility (Real.log (9 / 10))).InSet logUtility.transfers :=
    ⟨logUtility.h_mem _ (Set.mem_univ _), logUtility.h_mem _ (Set.mem_univ _)⟩
  have u0 : logUtility.u (q.mean B.p0) = 0 := by
    change Real.log (1 + (0 * (5 / 2) + (1 - 0) * 0)) = 0
    norm_num
  have u1 : logUtility.u (q.mean B.p1) - B.psi = Real.log (9 / 8) := by
    change Real.log (1 + (1 / 2 * (5 / 2) + (1 - 1 / 2) * 0)) - Real.log 2 = _
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  refine ⟨B, q, _, (scheme_iff ht).2.2 (by rw [e]; exact h1), by rw [e]; exact h3, u1, ?_, ?_⟩
  · rw [e, h3, u0]; exact Real.log_neg (by norm_num) (by norm_num)
  · rw [u0, u1]; exact Real.log_pos (by norm_num)

end Incentives.MoralHazardConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The second-best cost as a function of the promised utility

The least cost of inducing an effort, as a function of the reservation utility `R` of the agent.
This is the function that a dynamic contract uses, where `R` is a promise.

* `SecondBest.*`: two efforts and two outcomes, for the function `B.secondBestCost U` of Chapter 4:
  strictly increasing, convex, strictly convex under risk aversion, continuous, and differentiable
  with the derivative `E[1/u'(t)]`, the multiplier of the participation constraint.
* `EffortTable.promise_*`: the same for finitely many outcomes and any set of efforts, for any
  selection `v R` of optimal profiles. Where the participation constraint is slack the cost is
  constant, so that strict monotonicity and strict convexity need it to bind.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

namespace SecondBest

variable {B : Binary} {U : Utility}

/-- The promises for which the utility levels (4.32)-(4.33) are available. -/
def promises (B : Binary) (U : Utility) : Set ℝ := {R | (B.binding R).InSet U.levels}

theorem promises_convex (B : Binary) (U : Utility) : Convex ℝ (promises B U) := by
  intro x hx y hy a b ha hb hab
  have hb' : b = 1 - a := by linarith
  constructor
  · have := U.levels_convex hx.1 hy.1 ha hb hab
    convert this using 1
    simp only [Binary.binding, smul_eq_mul, hb']; ring
  · have := U.levels_convex hx.2 hy.2 ha hb hab
    convert this using 1
    simp only [Binary.binding, smul_eq_mul, hb']; ring

/-- If every utility level is available, every promise is. -/
theorem promises_univ (B : Binary) {U : Utility} (h : U.levels = Set.univ) :
    promises B U = Set.univ := by
  ext R; simp [promises, Pair.InSet, h]

/-- The function is the least cost: for every promise the binding contract induces effort, and no
incentive-feasible contract costs less. -/
theorem cost_isLeast {R : ℝ} (hR : R ∈ promises B U) :
    IsLeast {c | ∃ t, B.IncentiveFeasible U R t ∧ c = t.mean B.p1} (B.secondBestCost U R) := by
  have h := Binary.binding_isCostMin hR
  refine ⟨⟨_, h.1, rfl⟩, ?_⟩
  rintro c ⟨t, ht, rfl⟩
  exact h.2 t ht

theorem cost_strictMonoOn : StrictMonoOn (B.secondBestCost U) (promises B U) :=
  fun _ hx _ hy h => secondBestCost_strictMono h hx hy

/-- The binding levels are affine in the promise. -/
theorem binding_mix (B : Binary) (x y : ℝ) {a b : ℝ} (hab : a + b = 1) :
    (B.binding (a * x + b * y)).hi = a * (B.binding x).hi + b * (B.binding y).hi ∧
      (B.binding (a * x + b * y)).lo = a * (B.binding x).lo + b * (B.binding y).lo := by
  have hb' : b = 1 - a := by linarith
  constructor <;> simp only [Binary.binding, hb'] <;> ring

/-- The cost is convex for every convex inverse utility. -/
theorem cost_convexOn : ConvexOn ℝ (promises B U) (B.secondBestCost U) := by
  refine ⟨promises_convex B U, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨e1, e2⟩ := binding_mix B x y hab
  have h1 : U.h (a * (B.binding x).hi + b * (B.binding y).hi) ≤
      a * U.h (B.binding x).hi + b * U.h (B.binding y).hi := U.h_convex.2 hx.1 hy.1 ha hb hab
  have h2 : U.h (a * (B.binding x).lo + b * (B.binding y).lo) ≤
      a * U.h (B.binding x).lo + b * U.h (B.binding y).lo := U.h_convex.2 hx.2 hy.2 ha hb hab
  have k1 := mul_le_mul_of_nonneg_left h1 B.p1_pos.le
  have k2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 B.p1_lt_one).le
  change B.p1 * U.h (B.binding (a * x + b * y)).hi + (1 - B.p1) * U.h (B.binding (a * x + b * y)).lo
    ≤ a * (B.p1 * U.h (B.binding x).hi + (1 - B.p1) * U.h (B.binding x).lo) +
      b * (B.p1 * U.h (B.binding y).hi + (1 - B.p1) * U.h (B.binding y).lo)
  rw [e1, e2]; linarith

/-- The cost is strictly convex for a risk-averse agent. -/
theorem cost_strictConvexOn (hU : U.RiskAverse) :
    StrictConvexOn ℝ (promises B U) (B.secondBestCost U) := by
  refine ⟨promises_convex B U, fun x hx y hy hne a b ha hb hab => ?_⟩
  obtain ⟨e1, e2⟩ := binding_mix B x y hab
  have hne' : (B.binding x).hi ≠ (B.binding y).hi := fun h => hne (by
    simp only [Binary.binding] at h; linarith)
  have h1 : U.h (a * (B.binding x).hi + b * (B.binding y).hi) <
      a * U.h (B.binding x).hi + b * U.h (B.binding y).hi := hU.2 hx.1 hy.1 hne' ha hb hab
  have h2 : U.h (a * (B.binding x).lo + b * (B.binding y).lo) ≤
      a * U.h (B.binding x).lo + b * U.h (B.binding y).lo := U.h_convex.2 hx.2 hy.2 ha.le hb.le hab
  have k1 := mul_lt_mul_of_pos_left h1 B.p1_pos
  have k2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 B.p1_lt_one).le
  change B.p1 * U.h (B.binding (a * x + b * y)).hi + (1 - B.p1) * U.h (B.binding (a * x + b * y)).lo
    < a * (B.p1 * U.h (B.binding x).hi + (1 - B.p1) * U.h (B.binding x).lo) +
      b * (B.p1 * U.h (B.binding y).hi + (1 - B.p1) * U.h (B.binding y).lo)
  rw [e1, e2]; linarith

theorem cost_continuousOn : ContinuousOn (B.secondBestCost U) (promises B U) :=
  (continuousOn_const.mul (U.h_continuousOn.comp (f := fun R => (B.binding R).hi)
    (by unfold Binary.binding; fun_prop) fun _ hR => hR.1)).add
    (continuousOn_const.mul (U.h_continuousOn.comp (f := fun R => (B.binding R).lo)
      (by unfold Binary.binding; fun_prop) fun _ hR => hR.2))

/-- **The derivative of the cost** is `π₁/u'(t̄) + (1 - π₁)/u'(t̲) > 0`, the multiplier of the
participation constraint. -/
theorem cost_hasDerivAt {du : ℝ → ℝ} (hdu : U.HasMarginal du) {R : ℝ}
    (hR : (B.binding R).InSet (interior U.levels)) :
    HasDerivAt (B.secondBestCost U) (B.p1 * (1 / du (B.bindingContract U R).hi) +
      (1 - B.p1) * (1 / du (B.bindingContract U R).lo)) R ∧
      0 < B.p1 * (1 / du (B.bindingContract U R).hi) +
        (1 - B.p1) * (1 / du (B.bindingContract U R).lo) := by
  have g1 : HasDerivAt (fun R => (B.binding R).hi) 1 R := by
    unfold Binary.binding
    exact ((hasDerivAt_id R).add_const _).add_const _
  have g2 : HasDerivAt (fun R => (B.binding R).lo) 1 R := by
    unfold Binary.binding
    exact ((hasDerivAt_id R).add_const _).sub_const _
  have k1 := (U.hasDerivAt_h hdu hR.1).comp R g1
  have k2 := (U.hasDerivAt_h hdu hR.2).comp R g2
  refine ⟨((k1.const_mul B.p1).add (k2.const_mul (1 - B.p1))).congr_deriv
    (by simp only [mul_one]; rfl), ?_⟩
  exact add_pos (mul_pos B.p1_pos (one_div_pos.2 (hdu _ (U.h_mem_interior hR.1)).2))
    (mul_pos (sub_pos.2 B.p1_lt_one) (one_div_pos.2 (hdu _ (U.h_mem_interior hR.2)).2))

/-- For `u(t) = log(1 + t)` all the results hold on the whole line. -/
theorem cost_log_instance (B : Binary) :
    StrictMono (B.secondBestCost logUtility) ∧
      StrictConvexOn ℝ Set.univ (B.secondBestCost logUtility) ∧
      Differentiable ℝ (B.secondBestCost logUtility) := by
  have h : promises B logUtility = Set.univ := promises_univ B rfl
  have h1 := cost_strictMonoOn (B := B) (U := logUtility)
  have h2 := cost_strictConvexOn (B := B) logUtility_riskAverse
  rw [h] at h1 h2
  refine ⟨fun x y hxy => h1 (Set.mem_univ x) (Set.mem_univ y) hxy, h2, fun R => ?_⟩
  exact (cost_hasDerivAt logUtility_marginal (R := R)
    ⟨by change _ ∈ interior Set.univ; simp, by change _ ∈ interior Set.univ; simp⟩).1
    |>.differentiableAt

end SecondBest

namespace EffortTable

variable {κ ι : Type*} [Fintype ι] {E : EffortTable κ ι} {U : Utility} {k : κ}

/-- The promises for which effort `k` can be induced form a convex set, closed downwards. -/
theorem promise_domain (E : EffortTable κ ι) (U : Utility) (k : κ) :
    Convex ℝ {R | ∃ v, E.LevelFeasible U R k v} ∧
      ∀ R R', R ≤ R' → (∃ v, E.LevelFeasible U R' k v) → ∃ v, E.LevelFeasible U R k v := by
  refine ⟨?_, fun R R' h => ?_⟩
  · rintro x ⟨v, hv⟩ y ⟨w, hw⟩ a b ha hb hab
    exact ⟨_, hv.mix hw ha hb hab⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, hv.1, hv.2.1, h.trans hv.2.2⟩

/-- An optimal profile exists for every promise in the domain, for a risk-averse agent. -/
theorem promise_selection (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hp : ∀ i, 0 < E.p k i) :
    ∃ v : ℝ → ι → ℝ, ∀ R, (∃ w, E.LevelFeasible U R k w) → E.IsLevelMin U R k (v R) := by
  classical
  refine ⟨fun R => if h : ∃ w, E.LevelFeasible U R k w then
    (exists_isLevelMin hU hcl hp h).choose else 0, fun R h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact (exists_isLevelMin hU hcl hp h).choose_spec

variable {S : Set ℝ} {v : ℝ → ι → ℝ}

/-- The least cost does not decrease in the promise. -/
theorem promise_monotoneOn (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) :
    MonotoneOn (fun R => E.mean k fun i => U.h (v R i)) S := fun R hR R' hR' h =>
  (hv R hR).2 _ ⟨(hv R' hR').1.1, (hv R' hR').1.2.1, h.trans (hv R' hR').1.2.2⟩

/-- The least cost is convex in the promise, for every convex inverse utility. -/
theorem promise_convexOn (hS : Convex ℝ S) (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) :
    ConvexOn ℝ S (fun R => E.mean k fun i => U.h (v R i)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  exact ((hv _ (hS hx hy ha hb hab)).2 _ ((hv x hx).1.mix (hv y hy).1 ha hb hab)).trans
    (levelCost_mix_le k (hv x hx).1.1 (hv y hy).1.1 ha hb hab)

/-- Where the participation constraint binds, the least cost is strictly convex and strictly
increasing in the promise, for a risk-averse agent. -/
theorem promise_strict (hU : U.RiskAverse) (hp : ∀ i, 0 < E.p k i) (hS : Convex ℝ S)
    (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) (hbind : ∀ R ∈ S, E.mean k (v R) - E.psi k = R) :
    StrictConvexOn ℝ S (fun R => E.mean k fun i => U.h (v R i)) ∧
      StrictMonoOn (fun R => E.mean k fun i => U.h (v R i)) S := by
  have hne : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → v x ≠ v y := fun x hx y hy h h2 => h (by
    rw [← hbind x hx, ← hbind y hy, h2])
  refine ⟨⟨hS, fun x hx y hy h a b ha hb hab => ?_⟩, fun x hx y hy h => ?_⟩
  · exact ((hv _ (hS hx hy ha.le hb.le hab)).2 _
      ((hv x hx).1.mix (hv y hy).1 ha.le hb.le hab)).trans_lt
      (levelCost_mix_lt hU hp (hv x hx).1.1 (hv y hy).1.1 (hne x hx y hy h) ha hb hab)
  · refine lt_of_le_of_ne (promise_monotoneOn hv hx hy h.le) fun heq => hne x hx y hy h.ne ?_
    have hf : E.LevelFeasible U x k (v y) :=
      ⟨(hv y hy).1.1, (hv y hy).1.2.1, h.le.trans (hv y hy).1.2.2⟩
    have heq : E.mean k (fun i => U.h (v x i)) = E.mean k fun i => U.h (v y i) := heq
    exact isLevelMin_unique hU hp (hv x hx) ⟨hf, fun w hw => heq ▸ (hv x hx).2 w hw⟩

/-- **The derivative of the least cost** in the promise is `E[1/u'(t)]` at the optimal contract,
wherever its utility levels are interior: adding a constant to all levels keeps the incentive
constraints, so the cost lies between two functions with this derivative. The participation
constraint then binds. -/
theorem promise_hasDerivAt {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hS : Convex ℝ S)
    (hv : ∀ R ∈ S, E.IsLevelMin U R k (v R)) {R : ℝ} (hR : R ∈ interior S)
    (hint : ∀ i, v R i ∈ interior U.levels) :
    HasDerivAt (fun R => E.mean k fun i => U.h (v R i))
      (E.mean k fun i => 1 / du (U.h (v R i))) R := by
  have hRS := interior_subset hR
  set V : ℝ → ℝ := fun R => E.mean k fun i => U.h (v R i) with hV
  set d := E.mean k fun i => 1 / du (U.h (v R i)) with hd
  -- the cost of the optimal profile shifted by a constant
  set W : ℝ → ℝ := fun x => E.mean k fun i => U.h (v R i + (x - R)) with hW
  have hWd : HasDerivAt W d R := by
    have : ∀ i ∈ Finset.univ, HasDerivAt (fun x => E.p k i * U.h (v R i + (x - R)))
        (E.p k i * (1 / du (U.h (v R i)))) R := by
      intro i _
      have g : HasDerivAt (fun x : ℝ => v R i + (x - R)) 1 R :=
        ((hasDerivAt_id R).sub_const R).const_add _
      have h1 := U.hasDerivAt_h hdu (hint i)
      have e : v R i + (R - R) = v R i := by ring
      rw [← e] at h1
      have h2 := (h1.comp R g).const_mul (E.p k i)
      refine h2.congr_deriv ?_
      rw [mul_one, e]
    exact HasDerivAt.fun_sum this
  have hWR : W R = V R := by simp only [hW, hV, sub_self, add_zero]
  -- near `R` the shifted profile is feasible for the shifted promise
  have hev : ∀ᶠ x in nhds R, x ∈ S ∧ V x ≤ W x := by
    have h1 : ∀ᶠ x in nhds R, ∀ i, v R i + (x - R) ∈ U.levels := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc : ContinuousAt (fun x : ℝ => v R i + (x - R)) R := by fun_prop
      have hn : U.levels ∈ nhds (v R i + (R - R)) := by
        rw [sub_self, add_zero]; exact mem_interior_iff_mem_nhds.1 (hint i)
      exact hc hn
    filter_upwards [h1, mem_interior_iff_mem_nhds.1 hR] with x hx hxS
    refine ⟨hxS, (hv x hxS).2 _ ⟨hx, fun k' => ?_, ?_⟩⟩
    · have := (hv R hRS).1.2.1 k'
      rw [mean_add, mean_add, mean_const, mean_const]; linarith
    · have := (hv R hRS).1.2.2
      rw [mean_add, mean_const]; linarith
  have hrefl : Filter.Tendsto (fun x : ℝ => 2 * R - x) (nhds R) (nhds R) := by
    have : ContinuousAt (fun x : ℝ => 2 * R - x) R := by fun_prop
    have h2 := this.tendsto
    rwa [show 2 * R - R = R by ring] at h2
  have hev2 := hrefl.eventually hev
  have hconv := promise_convexOn hS hv
  have hLd : HasDerivAt (fun x => 2 * V R - W (2 * R - x)) d R := by
    have g : HasDerivAt (fun x : ℝ => 2 * R - x) (-1) R := (hasDerivAt_id R).const_sub _
    have h1 : HasDerivAt W d (2 * R - R) := by rw [show 2 * R - R = R by ring]; exact hWd
    exact ((h1.comp R g).const_sub (2 * V R)).congr_deriv (by ring)
  have hlow : ∀ᶠ x in nhds R, 2 * V R - W (2 * R - x) ≤ V x := by
    filter_upwards [hev, hev2] with x hx hx2
    have h1 := hconv.2 hx.1 hx2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [show 1 / 2 * x + 1 / 2 * (2 * R - x) = R by ring] at h1
    have h2 := hx2.2
    simp only [hV] at h1 h2 ⊢
    linarith
  -- squeeze
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hWd hLd ⊢
  intro c hc
  filter_upwards [hWd hc, hLd hc, hev, hlow] with x h1 h2 h3 h4
  have e : 2 * V R - W (2 * R - R) = V R := by
    rw [show 2 * R - R = R by ring, hWR]; ring
  rw [e] at h2
  rw [hWR] at h1
  rw [Real.norm_eq_abs, abs_le] at h1 h2 ⊢
  exact ⟨by linarith [h2.1], by linarith [h1.2, h3.2]⟩

/-- **All the properties together** when every utility level is available, as for the logarithm or
the exponential on the whole line: if some contract induces effort `k`, every promise can be kept,
the participation constraint always binds, and the least cost is a strictly increasing, strictly
convex and differentiable function on the whole line, with derivative `E[1/u'(t)]`. -/
theorem promise_univ [Finite κ] (hL : U.levels = Set.univ) (hU : U.RiskAverse)
    (hcl : U.ClosedSublevels) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ i, 0 < E.p k i)
    (hf : ∃ R w, E.LevelFeasible U R k w) :
    ∃ v : ℝ → ι → ℝ, (∀ R, E.IsLevelMin U R k (v R) ∧ E.mean k (v R) - E.psi k = R) ∧
      StrictMono (fun R => E.mean k fun i => U.h (v R i)) ∧
      StrictConvexOn ℝ Set.univ (fun R => E.mean k fun i => U.h (v R i)) ∧
      ∀ R, HasDerivAt (fun R => E.mean k fun i => U.h (v R i))
        (E.mean k fun i => 1 / du (U.h (v R i))) R := by
  have := Fintype.ofFinite κ
  obtain ⟨v, hv⟩ := promise_selection (E := E) (k := k) hU hcl hp
  obtain ⟨R0, w, hw⟩ := hf
  have hall : ∀ R, ∃ w, E.LevelFeasible U R k w := fun R => by
    refine ⟨fun i => w i + (R - R0), fun i => by rw [hL]; exact Set.mem_univ _, fun k' => ?_, ?_⟩
    · have := hw.2.1 k'
      rw [mean_add, mean_add, mean_const, mean_const]; linarith
    · have := hw.2.2
      rw [mean_add, mean_const]; linarith
  have hint : ∀ R i, v R i ∈ interior U.levels := fun R i => by simp [hL]
  have hmin : ∀ R, E.IsLevelMin U R k (v R) := fun R => hv R (hall R)
  have hbind : ∀ R, E.mean k (v R) - E.psi k = R := fun R => by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := equation_5_3 hdu hp (hmin R) (hint R)
    exact h
  obtain ⟨h1, h2⟩ := promise_strict hU hp convex_univ (fun R _ => hmin R) fun R _ => hbind R
  exact ⟨v, fun R => ⟨hmin R, hbind R⟩, fun x y h => h2 (Set.mem_univ x) (Set.mem_univ y) h, h1,
    fun R => promise_hasDerivAt hdu convex_univ (fun R _ => hmin R) (by simp) (hint R)⟩

end EffortTable

/-- An instance of `EffortTable.promise_univ` with three efforts: the highest effort of the
technology of Proposition 5.1, with `u(t) = log(1 + t)`. -/
theorem promise_univ_instance :
    ∃ v : ℝ → Bool → ℝ, (∀ R, overExample.table.IsLevelMin logUtility R 2 (v R)) ∧
      StrictMono (fun R => overExample.table.mean 2 fun i => logUtility.h (v R i)) ∧
      StrictConvexOn ℝ Set.univ
        (fun R => overExample.table.mean 2 fun i => logUtility.h (v R i)) := by
  obtain ⟨v, h1, h2, h3, -⟩ := EffortTable.promise_univ (E := overExample.table) (k := 2)
    (U := logUtility) rfl logUtility_riskAverse logUtility_closed logUtility_marginal
    (fun i => by
      cases i
      · norm_num [ThreeEfforts.table, ThreeEfforts.prob, overExample, Matrix.cons_val_two]
      · norm_num [ThreeEfforts.table, ThreeEfforts.prob, overExample, Matrix.cons_val_two])
    ⟨0, fun i => if i then 3 else 0, ThreeEfforts.levelFeasible_iff.2 (by
      simp only [ThreeEfforts.table, ThreeEfforts.prob, overExample]
      refine ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
        norm_num [Matrix.cons_val_two])⟩
  exact ⟨v, fun R => (h1 R).1, h2, h3⟩

end Incentives.MoralHazardConstraints

set_option linter.style.longLine false
#print axioms Incentives.MoralHazardConstraints.EffortTable
#print axioms Incentives.MoralHazardConstraints.EffortTable.mk
#print axioms Incentives.MoralHazardConstraints.EffortTable.p
#print axioms Incentives.MoralHazardConstraints.EffortTable.psi
#print axioms Incentives.MoralHazardConstraints.EffortTable.p_nonneg
#print axioms Incentives.MoralHazardConstraints.EffortTable.p_sum
#print axioms Incentives.MoralHazardConstraints.EffortTable.mean
#print axioms Incentives.MoralHazardConstraints.EffortTable.payoff
#print axioms Incentives.MoralHazardConstraints.EffortTable.Induces
#print axioms Incentives.MoralHazardConstraints.EffortTable.Accepts
#print axioms Incentives.MoralHazardConstraints.EffortTable.LevelFeasible
#print axioms Incentives.MoralHazardConstraints.EffortTable.IsCostMin
#print axioms Incentives.MoralHazardConstraints.EffortTable.IsLevelMin
#print axioms Incentives.MoralHazardConstraints.EffortTable.profit
#print axioms Incentives.MoralHazardConstraints.EffortTable.IsSecondBest
#print axioms Incentives.MoralHazardConstraints.EffortTable.IsFirstBest
#print axioms Incentives.MoralHazardConstraints.EffortTable.mean_const
#print axioms Incentives.MoralHazardConstraints.EffortTable.mean_add
#print axioms Incentives.MoralHazardConstraints.EffortTable.mean_sub
#print axioms Incentives.MoralHazardConstraints.EffortTable.mean_mul
#print axioms Incentives.MoralHazardConstraints.EffortTable.mean_mono
#print axioms Incentives.MoralHazardConstraints.EffortTable.profit_eq
#print axioms Incentives.MoralHazardConstraints.EffortTable.equation_5_1
#print axioms Incentives.MoralHazardConstraints.EffortTable.pair
#print axioms Incentives.MoralHazardConstraints.EffortTable.pair_feasible_iff
#print axioms Incentives.MoralHazardConstraints.EffortTable.Induces.levels
#print axioms Incentives.MoralHazardConstraints.EffortTable.LevelFeasible.contract
#print axioms Incentives.MoralHazardConstraints.EffortTable.mean_h_u
#print axioms Incentives.MoralHazardConstraints.EffortTable.isCostMin_iff
#print axioms Incentives.MoralHazardConstraints.EffortTable.isLevelMin_iff
#print axioms Incentives.MoralHazardConstraints.EffortTable.cost_ge_firstBest
#print axioms Incentives.MoralHazardConstraints.EffortTable.firstBest_cost
#print axioms Incentives.MoralHazardConstraints.EffortTable.cost_gt_firstBest
#print axioms Incentives.MoralHazardConstraints.EffortTable.LevelFeasible.mix
#print axioms Incentives.MoralHazardConstraints.EffortTable.levelCost_mix_le
#print axioms Incentives.MoralHazardConstraints.EffortTable.levelCost_mix_lt
#print axioms Incentives.MoralHazardConstraints.EffortTable.isLevelMin_unique
#print axioms Incentives.MoralHazardConstraints.EffortTable.isCompact_costSublevel
#print axioms Incentives.MoralHazardConstraints.EffortTable.exists_isLevelMin
#print axioms Incentives.MoralHazardConstraints.EffortTable.exists_isCostMin
#print axioms Incentives.MoralHazardConstraints.farkas
#print axioms Incentives.MoralHazardConstraints.tangent_le
#print axioms Incentives.MoralHazardConstraints.EffortTable.meanL
#print axioms Incentives.MoralHazardConstraints.EffortTable.kt_sufficient
#print axioms Incentives.MoralHazardConstraints.EffortTable.equation_5_3
#print axioms Incentives.MoralHazardConstraints.EffortTable.equation_5_4
#print axioms Incentives.MoralHazardConstraints.EffortTable.secondBest_iff
#print axioms Incentives.MoralHazardConstraints.EffortTable.IsSecondBest.isCostMin
#print axioms Incentives.MoralHazardConstraints.EffortTable.exists_isSecondBest
#print axioms Incentives.MoralHazardConstraints.EffortTable.firstBest_iff
#print axioms Incentives.MoralHazardConstraints.EffortTable.abel_le
#print axioms Incentives.MoralHazardConstraints.EffortTable.cdf
#print axioms Incentives.MoralHazardConstraints.EffortTable.claim_5_local_approach
#print axioms Incentives.MoralHazardConstraints.tableOf
#print axioms Incentives.MoralHazardConstraints.tableOf_feasible_iff
#print axioms Incentives.MoralHazardConstraints.tableOf_isLevelMin_iff
#print axioms Incentives.MoralHazardConstraints.claim_5_strict_printed_false
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.mk
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.p0
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.p1
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.p2
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.psi1
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.psi2
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.p0_nonneg
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.p0_lt
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.p1_lt
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.p2_lt
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.psi1_pos
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.psi_lt
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.prob
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.prob_mem
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.table
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.ends
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.mean_eq
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.levelFeasible_iff
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.equation_5_6_5_7
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.equation_5_8_5_9
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.slope_lt
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.equation_5_10
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.equation_5_5
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.proposition_5_1
#print axioms Incentives.MoralHazardConstraints.ThreeEfforts.claim_5_returns_exist_iff
#print axioms Incentives.MoralHazardConstraints.overExample
#print axioms Incentives.MoralHazardConstraints.proposition_5_1_instance
#print axioms Incentives.MoralHazardConstraints.claim_5_returns_printed_false
#print axioms Incentives.MoralHazardConstraints.claim_5_local_approach_instance
#print axioms Incentives.MoralHazardConstraints.EffortCost
#print axioms Incentives.MoralHazardConstraints.EffortCost.mk
#print axioms Incentives.MoralHazardConstraints.EffortCost.psi
#print axioms Incentives.MoralHazardConstraints.EffortCost.d1
#print axioms Incentives.MoralHazardConstraints.EffortCost.d2
#print axioms Incentives.MoralHazardConstraints.EffortCost.psi_zero
#print axioms Incentives.MoralHazardConstraints.EffortCost.psi_cont
#print axioms Incentives.MoralHazardConstraints.EffortCost.d1_zero
#print axioms Incentives.MoralHazardConstraints.EffortCost.d1_cont
#print axioms Incentives.MoralHazardConstraints.EffortCost.d1_top
#print axioms Incentives.MoralHazardConstraints.EffortCost.hasDeriv1
#print axioms Incentives.MoralHazardConstraints.EffortCost.hasDeriv2
#print axioms Incentives.MoralHazardConstraints.EffortCost.d2_pos
#print axioms Incentives.MoralHazardConstraints.EffortCost.d2_mono
#print axioms Incentives.MoralHazardConstraints.EffortCost.d1_strictMono
#print axioms Incentives.MoralHazardConstraints.EffortCost.d1_pos
#print axioms Incentives.MoralHazardConstraints.EffortCost.psi_strictConvex
#print axioms Incentives.MoralHazardConstraints.EffortCost.tangent_lt
#print axioms Incentives.MoralHazardConstraints.EffortCost.exists_d1_eq
#print axioms Incentives.MoralHazardConstraints.EffortCost.agent
#print axioms Incentives.MoralHazardConstraints.EffortCost.Feasible
#print axioms Incentives.MoralHazardConstraints.EffortCost.value
#print axioms Incentives.MoralHazardConstraints.EffortCost.IsSecondBest
#print axioms Incentives.MoralHazardConstraints.EffortCost.IsFirstBest
#print axioms Incentives.MoralHazardConstraints.EffortCost.Feasible.participation
#print axioms Incentives.MoralHazardConstraints.EffortCost.equation_5_15
#print axioms Incentives.MoralHazardConstraints.EffortCost.cost_of_effort
#print axioms Incentives.MoralHazardConstraints.EffortCost.marginalCost_strictMono
#print axioms Incentives.MoralHazardConstraints.EffortCost.second_best
#print axioms Incentives.MoralHazardConstraints.EffortCost.first_best
#print axioms Incentives.MoralHazardConstraints.EffortCost.equation_5_16_5_17
#print axioms Incentives.MoralHazardConstraints.circleCost
#print axioms Incentives.MoralHazardConstraints.EffortModel
#print axioms Incentives.MoralHazardConstraints.EffortModel.mk
#print axioms Incentives.MoralHazardConstraints.EffortModel.a
#print axioms Incentives.MoralHazardConstraints.EffortModel.b
#print axioms Incentives.MoralHazardConstraints.EffortModel.top
#print axioms Incentives.MoralHazardConstraints.EffortModel.f
#print axioms Incentives.MoralHazardConstraints.EffortModel.fe
#print axioms Incentives.MoralHazardConstraints.EffortModel.psi
#print axioms Incentives.MoralHazardConstraints.EffortModel.dpsi
#print axioms Incentives.MoralHazardConstraints.EffortModel.a_lt
#print axioms Incentives.MoralHazardConstraints.EffortModel.top_pos
#print axioms Incentives.MoralHazardConstraints.EffortModel.f_meas
#print axioms Incentives.MoralHazardConstraints.EffortModel.fe_meas
#print axioms Incentives.MoralHazardConstraints.EffortModel.f_cont
#print axioms Incentives.MoralHazardConstraints.EffortModel.fe_cont
#print axioms Incentives.MoralHazardConstraints.EffortModel.f_pos
#print axioms Incentives.MoralHazardConstraints.EffortModel.f_mass
#print axioms Incentives.MoralHazardConstraints.EffortModel.f_deriv
#print axioms Incentives.MoralHazardConstraints.EffortModel.psi_zero
#print axioms Incentives.MoralHazardConstraints.EffortModel.psi_cont
#print axioms Incentives.MoralHazardConstraints.EffortModel.psi_convex
#print axioms Incentives.MoralHazardConstraints.EffortModel.psi_deriv
#print axioms Incentives.MoralHazardConstraints.EffortModel.dpsi_zero
#print axioms Incentives.MoralHazardConstraints.EffortModel.dpsi_pos
#print axioms Incentives.MoralHazardConstraints.EffortModel.dpsi_top
#print axioms Incentives.MoralHazardConstraints.EffortModel.m
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev
#print axioms Incentives.MoralHazardConstraints.EffortModel.dev
#print axioms Incentives.MoralHazardConstraints.EffortModel.agent
#print axioms Incentives.MoralHazardConstraints.EffortModel.ae_of
#print axioms Incentives.MoralHazardConstraints.EffortModel.density_bounds
#print axioms Incentives.MoralHazardConstraints.EffortModel.int_mul
#print axioms Incentives.MoralHazardConstraints.EffortModel.int_f
#print axioms Incentives.MoralHazardConstraints.EffortModel.int_fe
#print axioms Incentives.MoralHazardConstraints.EffortModel.int_of_f
#print axioms Incentives.MoralHazardConstraints.EffortModel.const_int
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_const
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_add
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_mul
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_sub
#print axioms Incentives.MoralHazardConstraints.EffortModel.dev_add
#print axioms Incentives.MoralHazardConstraints.EffortModel.dev_mul
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_mono
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_congr
#print axioms Incentives.MoralHazardConstraints.EffortModel.dev_congr
#print axioms Incentives.MoralHazardConstraints.EffortModel.f_lipschitz
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_lipschitz
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_continuousOn
#print axioms Incentives.MoralHazardConstraints.EffortModel.ev_hasDerivAt
#print axioms Incentives.MoralHazardConstraints.EffortModel.dev_const
#print axioms Incentives.MoralHazardConstraints.EffortModel.fe_mass
#print axioms Incentives.MoralHazardConstraints.EffortModel.agent_hasDerivAt
#print axioms Incentives.MoralHazardConstraints.EffortModel.Contract
#print axioms Incentives.MoralHazardConstraints.EffortModel.Profile
#print axioms Incentives.MoralHazardConstraints.EffortModel.Global
#print axioms Incentives.MoralHazardConstraints.EffortModel.Local
#print axioms Incentives.MoralHazardConstraints.EffortModel.profit
#print axioms Incentives.MoralHazardConstraints.EffortModel.IsSecondBest
#print axioms Incentives.MoralHazardConstraints.EffortModel.IsRelaxedBest
#print axioms Incentives.MoralHazardConstraints.EffortModel.IsLevelSecondBest
#print axioms Incentives.MoralHazardConstraints.EffortModel.IsLevelRelaxedBest
#print axioms Incentives.MoralHazardConstraints.EffortModel.agent_congr
#print axioms Incentives.MoralHazardConstraints.EffortModel.global_congr
#print axioms Incentives.MoralHazardConstraints.EffortModel.local_congr
#print axioms Incentives.MoralHazardConstraints.EffortModel.profit_congr
#print axioms Incentives.MoralHazardConstraints.EffortModel.Contract.profile
#print axioms Incentives.MoralHazardConstraints.EffortModel.Profile.contract
#print axioms Incentives.MoralHazardConstraints.EffortModel.levels_iff
#print axioms Incentives.MoralHazardConstraints.EffortModel.profit_eq
#print axioms Incentives.MoralHazardConstraints.EffortModel.exists_support
#print axioms Incentives.MoralHazardConstraints.EffortModel.support_lt
#print axioms Incentives.MoralHazardConstraints.EffortModel.const_of_mean
#print axioms Incentives.MoralHazardConstraints.EffortModel.m_neBot
#print axioms Incentives.MoralHazardConstraints.EffortModel.jensen
#print axioms Incentives.MoralHazardConstraints.EffortModel.Profile.mix
#print axioms Incentives.MoralHazardConstraints.EffortModel.relaxed_two_effort
#print axioms Incentives.MoralHazardConstraints.EffortModel.relaxed_unique
#print axioms Incentives.MoralHazardConstraints.EffortModel.equation_5_22_levels
#print axioms Incentives.MoralHazardConstraints.EffortModel.equation_5_22
#print axioms Incentives.MoralHazardConstraints.EffortModel.MLRP
#print axioms Incentives.MoralHazardConstraints.EffortModel.mlrp_of_deriv
#print axioms Incentives.MoralHazardConstraints.EffortModel.proposition_5_2
#print axioms Incentives.MoralHazardConstraints.integral_upper_le
#print axioms Incentives.MoralHazardConstraints.integral_mul_le_bounded
#print axioms Incentives.MoralHazardConstraints.integral_mul_le_of_monotone
#print axioms Incentives.MoralHazardConstraints.EffortModel.cdf
#print axioms Incentives.MoralHazardConstraints.EffortModel.CCDF
#print axioms Incentives.MoralHazardConstraints.EffortModel.one_ind_int
#print axioms Incentives.MoralHazardConstraints.EffortModel.cdf_eq_ev
#print axioms Incentives.MoralHazardConstraints.EffortModel.cdf_ends
#print axioms Incentives.MoralHazardConstraints.EffortModel.slice_continuousOn
#print axioms Incentives.MoralHazardConstraints.EffortModel.equation_5_24
#print axioms Incentives.MoralHazardConstraints.EffortModel.claim_5_fosd
#print axioms Incentives.MoralHazardConstraints.EffortModel.equation_5_28
#print axioms Incentives.MoralHazardConstraints.EffortModel.agent_concave
#print axioms Incentives.MoralHazardConstraints.EffortModel.global_of_local
#print axioms Incentives.MoralHazardConstraints.EffortModel.local_of_global
#print axioms Incentives.MoralHazardConstraints.EffortModel.psi_nonneg
#print axioms Incentives.MoralHazardConstraints.EffortModel.dev_const_zero
#print axioms Incentives.MoralHazardConstraints.EffortModel.const_feasible
#print axioms Incentives.MoralHazardConstraints.EffortModel.relaxation
#print axioms Incentives.MoralHazardConstraints.EffortModel.proposition_5_3
#print axioms Incentives.MoralHazardConstraints.exists_dual_pair
#print axioms Incentives.MoralHazardConstraints.hasDerivAt_integral_of_lip_at
#print axioms Incentives.MoralHazardConstraints.EffortModel.dev_hasDerivAt
#print axioms Incentives.MoralHazardConstraints.EffortModel.exists_two_variations
#print axioms Incentives.MoralHazardConstraints.EffortModel.cost_path
#print axioms Incentives.MoralHazardConstraints.EffortModel.equation_5_29
#print axioms Incentives.MoralHazardConstraints.EffortModel.equation_5_29_printed_iff
#print axioms Incentives.MoralHazardConstraints.integral_unit
#print axioms Incentives.MoralHazardConstraints.linearModel
#print axioms Incentives.MoralHazardConstraints.linearModel_f_bounds
#print axioms Incentives.MoralHazardConstraints.linearModel_mlrp
#print axioms Incentives.MoralHazardConstraints.linearModel_ccdf
#print axioms Incentives.MoralHazardConstraints.linRho
#print axioms Incentives.MoralHazardConstraints.linRho_meas
#print axioms Incentives.MoralHazardConstraints.linRho_bound
#print axioms Incentives.MoralHazardConstraints.linRho_int
#print axioms Incentives.MoralHazardConstraints.linInfo
#print axioms Incentives.MoralHazardConstraints.linInfo_ge
#print axioms Incentives.MoralHazardConstraints.linInfo_cont
#print axioms Incentives.MoralHazardConstraints.linRho_ev
#print axioms Incentives.MoralHazardConstraints.linProfile
#print axioms Incentives.MoralHazardConstraints.linCost
#print axioms Incentives.MoralHazardConstraints.linProfile_meas
#print axioms Incentives.MoralHazardConstraints.linRho_mul_ev
#print axioms Incentives.MoralHazardConstraints.linRho_mul_int
#print axioms Incentives.MoralHazardConstraints.linProfile_facts
#print axioms Incentives.MoralHazardConstraints.linCost_le
#print axioms Incentives.MoralHazardConstraints.linReturn
#print axioms Incentives.MoralHazardConstraints.linReturn_int
#print axioms Incentives.MoralHazardConstraints.linReturn_ev
#print axioms Incentives.MoralHazardConstraints.circle_bounds
#print axioms Incentives.MoralHazardConstraints.linearModel_solution
#print axioms Incentives.MoralHazardConstraints.proposition_5_3_instance
#print axioms Incentives.MoralHazardConstraints.equation_5_29_printed_false
#print axioms Incentives.MoralHazardConstraints.mirrleesExample
#print axioms Incentives.MoralHazardConstraints.claim_5_no_optimum
#print axioms Incentives.MoralHazardConstraints.claim_5_noise_ccdf
#print axioms Incentives.MoralHazardConstraints.claim_5_noise_impossible
#print axioms Incentives.MoralHazardConstraints.TwoTasks
#print axioms Incentives.MoralHazardConstraints.TwoTasks.mk
#print axioms Incentives.MoralHazardConstraints.TwoTasks.a1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.b1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.a2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.b2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.a1_nonneg
#print axioms Incentives.MoralHazardConstraints.TwoTasks.a1_lt
#print axioms Incentives.MoralHazardConstraints.TwoTasks.b1_lt
#print axioms Incentives.MoralHazardConstraints.TwoTasks.a2_nonneg
#print axioms Incentives.MoralHazardConstraints.TwoTasks.a2_lt
#print axioms Incentives.MoralHazardConstraints.TwoTasks.b2_lt
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi1_pos
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi_lt
#print axioms Incentives.MoralHazardConstraints.TwoTasks.s1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.s2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.s1_mem
#print axioms Incentives.MoralHazardConstraints.TwoTasks.s2_mem
#print axioms Incentives.MoralHazardConstraints.TwoTasks.table
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi_tt
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi_tf
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi_ft
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi_ff
#print axioms Incentives.MoralHazardConstraints.TwoTasks.mean_eq
#print axioms Incentives.MoralHazardConstraints.TwoTasks.b1_pos
#print axioms Incentives.MoralHazardConstraints.TwoTasks.b2_pos
#print axioms Incentives.MoralHazardConstraints.TwoTasks.psi2_pos
#print axioms Incentives.MoralHazardConstraints.TwoTasks.p_tt_pos
#print axioms Incentives.MoralHazardConstraints.TwoTasks.feasible_iff
#print axioms Incentives.MoralHazardConstraints.SymTasks
#print axioms Incentives.MoralHazardConstraints.SymTasks.mk
#print axioms Incentives.MoralHazardConstraints.SymTasks.p0
#print axioms Incentives.MoralHazardConstraints.SymTasks.p1
#print axioms Incentives.MoralHazardConstraints.SymTasks.psi1
#print axioms Incentives.MoralHazardConstraints.SymTasks.psi2
#print axioms Incentives.MoralHazardConstraints.SymTasks.p0_nonneg
#print axioms Incentives.MoralHazardConstraints.SymTasks.p0_lt
#print axioms Incentives.MoralHazardConstraints.SymTasks.p1_lt
#print axioms Incentives.MoralHazardConstraints.SymTasks.psi1_pos
#print axioms Incentives.MoralHazardConstraints.SymTasks.psi_lt
#print axioms Incentives.MoralHazardConstraints.SymTasks.two
#print axioms Incentives.MoralHazardConstraints.SymTasks.table
#print axioms Incentives.MoralHazardConstraints.SymTasks.dp
#print axioms Incentives.MoralHazardConstraints.SymTasks.dp_pos
#print axioms Incentives.MoralHazardConstraints.SymTasks.p1_pos
#print axioms Incentives.MoralHazardConstraints.SymTasks.psi2_pos
#print axioms Incentives.MoralHazardConstraints.SymTasks.sym
#print axioms Incentives.MoralHazardConstraints.SymTasks.sym_tt
#print axioms Incentives.MoralHazardConstraints.SymTasks.sym_tf
#print axioms Incentives.MoralHazardConstraints.SymTasks.sym_ft
#print axioms Incentives.MoralHazardConstraints.SymTasks.sym_ff
#print axioms Incentives.MoralHazardConstraints.SymTasks.feasible_sym_iff
#print axioms Incentives.MoralHazardConstraints.SymTasks.ret
#print axioms Incentives.MoralHazardConstraints.SymTasks.mean_ret
#print axioms Incentives.MoralHazardConstraints.SymTasks.second_best_choice
#print axioms Incentives.MoralHazardConstraints.SymTasks.first_best_choice
#print axioms Incentives.MoralHazardConstraints.llAgent
#print axioms Incentives.MoralHazardConstraints.ll_mem
#print axioms Incentives.MoralHazardConstraints.ll_normalized
#print axioms Incentives.MoralHazardConstraints.ll_induces_iff
#print axioms Incentives.MoralHazardConstraints.SymTasks.costTwo
#print axioms Incentives.MoralHazardConstraints.SymTasks.costOne
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_31_5_33
#print axioms Incentives.MoralHazardConstraints.SymTasks.shirk_bounds
#print axioms Incentives.MoralHazardConstraints.SymTasks.costTwo_pos
#print axioms Incentives.MoralHazardConstraints.SymTasks.costTwo_isCostMin
#print axioms Incentives.MoralHazardConstraints.SymTasks.costOne_isCostMin
#print axioms Incentives.MoralHazardConstraints.SymTasks.costZero_isCostMin
#print axioms Incentives.MoralHazardConstraints.SymTasks.ll_second_best
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_30
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_36
#print axioms Incentives.MoralHazardConstraints.SymTasks.costTwo_eq
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_37
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_38
#print axioms Incentives.MoralHazardConstraints.SymTasks.proposition_5_4
#print axioms Incentives.MoralHazardConstraints.SymTasks.figure_5_2
#print axioms Incentives.MoralHazardConstraints.SymTasks.claim_5_complements_ll
#print axioms Incentives.MoralHazardConstraints.figureExample
#print axioms Incentives.MoralHazardConstraints.figure_5_2_printed_false
#print axioms Incentives.MoralHazardConstraints.TwoTasks.score1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.score2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.info1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.info2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.contract
#print axioms Incentives.MoralHazardConstraints.TwoTasks.info1_pos
#print axioms Incentives.MoralHazardConstraints.TwoTasks.info2_pos
#print axioms Incentives.MoralHazardConstraints.TwoTasks.score1_facts
#print axioms Incentives.MoralHazardConstraints.TwoTasks.score2_facts
#print axioms Incentives.MoralHazardConstraints.TwoTasks.mean_contract
#print axioms Incentives.MoralHazardConstraints.TwoTasks.mean_contract_mul
#print axioms Incentives.MoralHazardConstraints.TwoTasks.contract_cost
#print axioms Incentives.MoralHazardConstraints.TwoTasks.contract_lowest
#print axioms Incentives.MoralHazardConstraints.TwoTasks.contract_isLevelMin
#print axioms Incentives.MoralHazardConstraints.TwoTasks.proposition_5_7
#print axioms Incentives.MoralHazardConstraints.SymTasks.info
#print axioms Incentives.MoralHazardConstraints.SymTasks.optA
#print axioms Incentives.MoralHazardConstraints.SymTasks.optB
#print axioms Incentives.MoralHazardConstraints.SymTasks.optLevels
#print axioms Incentives.MoralHazardConstraints.SymTasks.info_pos
#print axioms Incentives.MoralHazardConstraints.SymTasks.info1_eq
#print axioms Incentives.MoralHazardConstraints.SymTasks.info2_eq
#print axioms Incentives.MoralHazardConstraints.SymTasks.ratio_eq
#print axioms Incentives.MoralHazardConstraints.SymTasks.ratio_mul_le
#print axioms Incentives.MoralHazardConstraints.SymTasks.opt_cases
#print axioms Incentives.MoralHazardConstraints.SymTasks.proposition_5_5
#print axioms Incentives.MoralHazardConstraints.SymTasks.opt_isCostMin
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_111_5_113
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_118_5_120
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_124_5_126
#print axioms Incentives.MoralHazardConstraints.SymTasks.regimeExample
#print axioms Incentives.MoralHazardConstraints.SymTasks.proposition_5_5_instance
#print axioms Incentives.MoralHazardConstraints.quad_isLevelMin_of_score
#print axioms Incentives.MoralHazardConstraints.TwoTasks.cost1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.cost2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.costBoth
#print axioms Incentives.MoralHazardConstraints.TwoTasks.levels1
#print axioms Incentives.MoralHazardConstraints.TwoTasks.levels2
#print axioms Incentives.MoralHazardConstraints.TwoTasks.equation_5_62
#print axioms Incentives.MoralHazardConstraints.TwoTasks.equation_5_63
#print axioms Incentives.MoralHazardConstraints.TwoTasks.zero_isLevelMin
#print axioms Incentives.MoralHazardConstraints.TwoTasks.ret
#print axioms Incentives.MoralHazardConstraints.TwoTasks.mean_ret
#print axioms Incentives.MoralHazardConstraints.TwoTasks.lowest_one
#print axioms Incentives.MoralHazardConstraints.TwoTasks.costBoth_gt
#print axioms Incentives.MoralHazardConstraints.TwoTasks.figure_5_7
#print axioms Incentives.MoralHazardConstraints.TwoTasks.claim_5_noisier
#print axioms Incentives.MoralHazardConstraints.TwoTasks.claim_5_aggregate
#print axioms Incentives.MoralHazardConstraints.TwoTasks.asymExample
#print axioms Incentives.MoralHazardConstraints.TwoTasks.figure_5_7_instance
#print axioms Incentives.MoralHazardConstraints.SymTasks.agency
#print axioms Incentives.MoralHazardConstraints.SymTasks.quad_second_best
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_45_5_50
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_51_5_56
#print axioms Incentives.MoralHazardConstraints.SymTasks.equation_5_56_iff
#print axioms Incentives.MoralHazardConstraints.SymTasks.proposition_5_6
#print axioms Incentives.MoralHazardConstraints.SymTasks.claim_5_economies
#print axioms Incentives.MoralHazardConstraints.Tenancy
#print axioms Incentives.MoralHazardConstraints.Tenancy.mk
#print axioms Incentives.MoralHazardConstraints.Tenancy.q11
#print axioms Incentives.MoralHazardConstraints.Tenancy.q01
#print axioms Incentives.MoralHazardConstraints.Tenancy.q10
#print axioms Incentives.MoralHazardConstraints.Tenancy.q00
#print axioms Incentives.MoralHazardConstraints.Tenancy.psi
#print axioms Incentives.MoralHazardConstraints.Tenancy.q00_nonneg
#print axioms Incentives.MoralHazardConstraints.Tenancy.effort0
#print axioms Incentives.MoralHazardConstraints.Tenancy.invest0
#print axioms Incentives.MoralHazardConstraints.Tenancy.invest1
#print axioms Incentives.MoralHazardConstraints.Tenancy.q11_lt
#print axioms Incentives.MoralHazardConstraints.Tenancy.complements
#print axioms Incentives.MoralHazardConstraints.Tenancy.psi_pos
#print axioms Incentives.MoralHazardConstraints.increment_lt_of_strictConcave
#print axioms Incentives.MoralHazardConstraints.Tenancy.invested
#print axioms Incentives.MoralHazardConstraints.Tenancy.net
#print axioms Incentives.MoralHazardConstraints.Tenancy.Verifiable
#print axioms Incentives.MoralHazardConstraints.Tenancy.Unverifiable
#print axioms Incentives.MoralHazardConstraints.Tenancy.verifiable_iff
#print axioms Incentives.MoralHazardConstraints.Tenancy.net_mean
#print axioms Incentives.MoralHazardConstraints.Tenancy.verContract
#print axioms Incentives.MoralHazardConstraints.Tenancy.net_verContract
#print axioms Incentives.MoralHazardConstraints.Tenancy.equation_5_64_5_65
#print axioms Incentives.MoralHazardConstraints.Tenancy.equation_5_69
#print axioms Incentives.MoralHazardConstraints.Tenancy.claim_5_interlinking
#print axioms Incentives.MoralHazardConstraints.Tenancy.example1
#print axioms Incentives.MoralHazardConstraints.Tenancy.claim_5_interlinking_instance
#print axioms Incentives.MoralHazardConstraints.Ownership
#print axioms Incentives.MoralHazardConstraints.Ownership.mk
#print axioms Incentives.MoralHazardConstraints.Ownership.p0
#print axioms Incentives.MoralHazardConstraints.Ownership.p1
#print axioms Incentives.MoralHazardConstraints.Ownership.psi1
#print axioms Incentives.MoralHazardConstraints.Ownership.psi2
#print axioms Incentives.MoralHazardConstraints.Ownership.p0_nonneg
#print axioms Incentives.MoralHazardConstraints.Ownership.p0_lt
#print axioms Incentives.MoralHazardConstraints.Ownership.p1_lt
#print axioms Incentives.MoralHazardConstraints.Ownership.psi1_pos
#print axioms Incentives.MoralHazardConstraints.Ownership.substitutes
#print axioms Incentives.MoralHazardConstraints.Ownership.principal
#print axioms Incentives.MoralHazardConstraints.Ownership.agent
#print axioms Incentives.MoralHazardConstraints.Ownership.income
#print axioms Incentives.MoralHazardConstraints.Ownership.AgentFeasible
#print axioms Incentives.MoralHazardConstraints.Ownership.agentContract
#print axioms Incentives.MoralHazardConstraints.Ownership.agentFeasible_iff
#print axioms Incentives.MoralHazardConstraints.Ownership.income_agentContract
#print axioms Incentives.MoralHazardConstraints.Ownership.income_mean
#print axioms Incentives.MoralHazardConstraints.Ownership.equation_5_70
#print axioms Incentives.MoralHazardConstraints.Ownership.equation_5_71_5_73
#print axioms Incentives.MoralHazardConstraints.Ownership.equation_5_74
#print axioms Incentives.MoralHazardConstraints.Ownership.claim_5_maintenance
#print axioms Incentives.MoralHazardConstraints.Ownership.equation_5_75
#print axioms Incentives.MoralHazardConstraints.Ownership.claim_5_costlier
#print axioms Incentives.MoralHazardConstraints.Ownership.equation_5_76_5_77
#print axioms Incentives.MoralHazardConstraints.Ownership.claim_5_high_powered
#print axioms Incentives.MoralHazardConstraints.Ownership.claim_5_agent_owns
#print axioms Incentives.MoralHazardConstraints.Ownership.example1
#print axioms Incentives.MoralHazardConstraints.Ownership.example1_levels
#print axioms Incentives.MoralHazardConstraints.NonSep
#print axioms Incentives.MoralHazardConstraints.NonSep.mk
#print axioms Incentives.MoralHazardConstraints.NonSep.p0
#print axioms Incentives.MoralHazardConstraints.NonSep.p1
#print axioms Incentives.MoralHazardConstraints.NonSep.U
#print axioms Incentives.MoralHazardConstraints.NonSep.u1
#print axioms Incentives.MoralHazardConstraints.NonSep.p0_nonneg
#print axioms Incentives.MoralHazardConstraints.NonSep.p0_lt
#print axioms Incentives.MoralHazardConstraints.NonSep.p1_lt
#print axioms Incentives.MoralHazardConstraints.NonSep.costly
#print axioms Incentives.MoralHazardConstraints.NonSep.mono
#print axioms Incentives.MoralHazardConstraints.NonSep.concave
#print axioms Incentives.MoralHazardConstraints.NonSep.g
#print axioms Incentives.MoralHazardConstraints.NonSep.Feasible
#print axioms Incentives.MoralHazardConstraints.NonSep.LevelFeasible
#print axioms Incentives.MoralHazardConstraints.NonSep.cost
#print axioms Incentives.MoralHazardConstraints.NonSep.IsOptimal
#print axioms Incentives.MoralHazardConstraints.NonSep.g_lt
#print axioms Incentives.MoralHazardConstraints.NonSep.g_strictMono
#print axioms Incentives.MoralHazardConstraints.NonSep.p1_pos
#print axioms Incentives.MoralHazardConstraints.NonSep.levelFeasible_iff
#print axioms Incentives.MoralHazardConstraints.NonSep.risk
#print axioms Incentives.MoralHazardConstraints.NonSep.mix
#print axioms Incentives.MoralHazardConstraints.NonSep.LevelFeasible.mix
#print axioms Incentives.MoralHazardConstraints.NonSep.claim_5_strictly_convex
#print axioms Incentives.MoralHazardConstraints.NonSep.IsOptimal.ic_binds
#print axioms Incentives.MoralHazardConstraints.NonSep.claim_5_optimum
#print axioms Incentives.MoralHazardConstraints.NonSep.claim_5_slope
#print axioms Incentives.MoralHazardConstraints.logNonSep
#print axioms Incentives.MoralHazardConstraints.logNonSep_g
#print axioms Incentives.MoralHazardConstraints.claim_5_rent
#print axioms Incentives.MoralHazardConstraints.claim_5_separable
#print axioms Incentives.MoralHazardConstraints.sepNonSep
#print axioms Incentives.MoralHazardConstraints.claim_5_separable_instance
#print axioms Incentives.MoralHazardConstraints.caraU
#print axioms Incentives.MoralHazardConstraints.premiumArg
#print axioms Incentives.MoralHazardConstraints.riskPremium
#print axioms Incentives.MoralHazardConstraints.caraU_strictMono
#print axioms Incentives.MoralHazardConstraints.one_le_premiumArg
#print axioms Incentives.MoralHazardConstraints.riskPremium_nonneg
#print axioms Incentives.MoralHazardConstraints.riskPremium_zero
#print axioms Incentives.MoralHazardConstraints.equation_5_84
#print axioms Incentives.MoralHazardConstraints.equation_5_84_printed_false
#print axioms Incentives.MoralHazardConstraints.premiumArg_hasDerivAt
#print axioms Incentives.MoralHazardConstraints.riskPremium_strictMonoOn
#print axioms Incentives.MoralHazardConstraints.CaraFeasible
#print axioms Incentives.MoralHazardConstraints.CaraInducible
#print axioms Incentives.MoralHazardConstraints.caraPower
#print axioms Incentives.MoralHazardConstraints.equation_5_85_5_86
#print axioms Incentives.MoralHazardConstraints.exp_effort_gt
#print axioms Incentives.MoralHazardConstraints.cara_ic_iff
#print axioms Incentives.MoralHazardConstraints.caraPower_pos
#print axioms Incentives.MoralHazardConstraints.caraFeasible_iff
#print axioms Incentives.MoralHazardConstraints.equation_5_87_5_88
#print axioms Incentives.MoralHazardConstraints.caraContract
#print axioms Incentives.MoralHazardConstraints.equation_5_89_5_90
#print axioms Incentives.MoralHazardConstraints.claim_5_cara_effort
#print axioms Incentives.MoralHazardConstraints.claim_5_translation
#print axioms Incentives.MoralHazardConstraints.claim_5_small_risk
#print axioms Incentives.MoralHazardConstraints.claim_5_small_risk_power
#print axioms Incentives.MoralHazardConstraints.meanVariancePower
#print axioms Incentives.MoralHazardConstraints.claim_5_mean_variance
#print axioms Incentives.MoralHazardConstraints.claim_5_mean_variance_printed_false
#print axioms Incentives.MoralHazardConstraints.caraInducible_instance
#print axioms Incentives.MoralHazardConstraints.SchemeFeasible
#print axioms Incentives.MoralHazardConstraints.IsBestScheme
#print axioms Incentives.MoralHazardConstraints.fullInsurance_best
#print axioms Incentives.MoralHazardConstraints.equation_5_94
#print axioms Incentives.MoralHazardConstraints.scheme_iff
#print axioms Incentives.MoralHazardConstraints.equation_5_98_5_99
#print axioms Incentives.MoralHazardConstraints.equation_5_96_5_97
#print axioms Incentives.MoralHazardConstraints.scheme_marginals
#print axioms Incentives.MoralHazardConstraints.claim_5_less_effort
#print axioms Incentives.MoralHazardConstraints.claim_5_less_effort_instance
#print axioms Incentives.MoralHazardConstraints.SecondBest.promises
#print axioms Incentives.MoralHazardConstraints.SecondBest.promises_convex
#print axioms Incentives.MoralHazardConstraints.SecondBest.promises_univ
#print axioms Incentives.MoralHazardConstraints.SecondBest.cost_isLeast
#print axioms Incentives.MoralHazardConstraints.SecondBest.cost_strictMonoOn
#print axioms Incentives.MoralHazardConstraints.SecondBest.binding_mix
#print axioms Incentives.MoralHazardConstraints.SecondBest.cost_convexOn
#print axioms Incentives.MoralHazardConstraints.SecondBest.cost_strictConvexOn
#print axioms Incentives.MoralHazardConstraints.SecondBest.cost_continuousOn
#print axioms Incentives.MoralHazardConstraints.SecondBest.cost_hasDerivAt
#print axioms Incentives.MoralHazardConstraints.SecondBest.cost_log_instance
#print axioms Incentives.MoralHazardConstraints.EffortTable.promise_domain
#print axioms Incentives.MoralHazardConstraints.EffortTable.promise_selection
#print axioms Incentives.MoralHazardConstraints.EffortTable.promise_monotoneOn
#print axioms Incentives.MoralHazardConstraints.EffortTable.promise_convexOn
#print axioms Incentives.MoralHazardConstraints.EffortTable.promise_strict
#print axioms Incentives.MoralHazardConstraints.EffortTable.promise_hasDerivAt
#print axioms Incentives.MoralHazardConstraints.EffortTable.promise_univ
#print axioms Incentives.MoralHazardConstraints.promise_univ_instance
