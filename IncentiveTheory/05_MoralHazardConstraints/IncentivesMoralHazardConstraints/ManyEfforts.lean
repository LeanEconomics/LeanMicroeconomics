/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.FiniteRiskAversion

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
