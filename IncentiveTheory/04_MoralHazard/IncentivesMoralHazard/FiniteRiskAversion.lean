/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.FiniteLimitedLiability
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Many outcomes with a risk-averse agent

Laffont and Martimort, Section 4.6.2 (pp. 165-166). The agent is strictly risk averse and every
outcome is possible with effort.

* `exists_isCostMin`, `isCostMin_unique`: the optimal contract exists (closed sublevels of the
  inverse utility suffice) and is unique.
* `ic_binds`, `pc_binds`: both constraints bind, proved without multipliers.
* `equation_4_46_4_48`: at an interior optimum the first-order conditions (4.46) hold with
  `μ = E[1/u'(t)] > 0`, `λ ψ = cov(u(t), 1/u'(t)) > 0`; `kt_sufficient` and `kt_iff`: the
  Kuhn-Tucker conditions characterize the optimum; `claim_4_kuhn_tucker`: two outcomes (p. 159).
* `claim_4_payment_order`, `claim_4_monotone_iff_mlrp`: payments follow the likelihood ratio, and
  are monotone if and only if MLRP holds.
* `section_4_6_2`: the summary for utilities such as `logUtility`; `example_4_6_risk_averse`.
-/

namespace Incentives.MoralHazard

/-- A linear functional that vanishes wherever two others do is a combination of the two. -/
theorem exists_multipliers {V : Type*} [AddCommGroup V] [Module ℝ V] (k f g : V →ₗ[ℝ] ℝ)
    (h : ∀ z, f z = 0 → g z = 0 → k z = 0) : ∃ a b : ℝ, ∀ z, k z = a * f z + b * g z := by
  have h1 : k ∈ Submodule.span ℝ (Set.range ![f, g]) := by
    refine mem_span_of_iInf_ker_le_ker fun z hz => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hz
    exact h z (hz 0) (hz 1)
  have h2 : Set.range ![f, g] = {f, g} := by simp [Matrix.range_cons, Set.pair_comm]
  rw [h2, Submodule.mem_span_pair] at h1
  obtain ⟨a, b, hab⟩ := h1
  exact ⟨a, b, fun z => by rw [← hab]; simp⟩

/-- A strictly convex increasing function lies above two lines of different positive slopes; hence
high utility levels are increasingly expensive. -/
theorem Utility.RiskAverse.two_slopes {U : Utility} (hU : U.RiskAverse) {a b : ℝ}
    (ha : a ∈ U.levels) (hb : b ∈ U.levels) (hab : a < b) :
    ∃ k1 k2 c : ℝ, 0 < k1 ∧ k1 < k2 ∧
      ∀ x ∈ U.levels, k1 * x - c ≤ U.h x ∧ k2 * x - c ≤ U.h x := by
  set m := (a + b) / 2 with hmdef
  have ham : a < m := by rw [hmdef]; linarith
  have hmb : m < b := by rw [hmdef]; linarith
  have hm := U.mem_of_between ha hb ham.le hmb.le
  have h1 : U.h a < U.h m := (U.h_lt_iff ha hm).2 ham
  have h2 : U.h m < U.h b := (U.h_lt_iff hm hb).2 hmb
  have bound : ∀ p q : ℝ, p ∈ U.levels → q ∈ U.levels → p < q → ∀ x ∈ U.levels,
      U.h p + (U.h q - U.h p) / (q - p) * (x - p) - (U.h q - U.h p) ≤ U.h x := by
    intro p q hp hq hpq x hx
    have hd := sub_pos.2 hpq
    have hh := (U.h_lt_iff hp hq).2 hpq
    by_cases hout : x ≤ p ∨ q ≤ x
    · linarith [chord_le U.h_convex hp hq hpq hx hout]
    · push Not at hout
      have e1 : U.h p < U.h x := (U.h_lt_iff hp hx).2 hout.1
      have e2 : (U.h q - U.h p) / (q - p) * (x - p) ≤ U.h q - U.h p := by
        calc (U.h q - U.h p) / (q - p) * (x - p) ≤ (U.h q - U.h p) / (q - p) * (q - p) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_pos (sub_pos.2 hh) hd).le
          _ = _ := div_mul_cancel₀ _ hd.ne'
      linarith
  set k1 := (U.h m - U.h a) / (m - a)
  set k2 := (U.h b - U.h m) / (b - m)
  refine ⟨k1, k2, max (k1 * a - U.h a + (U.h m - U.h a)) (k2 * m - U.h m + (U.h b - U.h m)),
    div_pos (sub_pos.2 h1) (sub_pos.2 ham), hU.slope_strict_mono_adjacent ha hb ham hmb,
    fun x hx => ⟨?_, ?_⟩⟩
  · have e1 := bound a m ha hm ham x hx
    have e2 := le_max_left (k1 * a - U.h a + (U.h m - U.h a))
      (k2 * m - U.h m + (U.h b - U.h m))
    linarith
  · have e1 := bound m b hm hb hmb x hx
    have e2 := le_max_right (k1 * a - U.h a + (U.h m - U.h a))
      (k2 * m - U.h m + (U.h b - U.h m))
    linarith

namespace InfoStructure

variable {ι : Type*} [Fintype ι] {P : InfoStructure ι} {U : Utility} {U0 psi : ℝ}

/-- An optimal profile of utility levels: feasible, and cheapest among **all** feasible profiles. -/
def IsLevelMin (P : InfoStructure ι) (U : Utility) (U0 psi : ℝ) (v : ι → ℝ) : Prop :=
  P.LevelFeasible U U0 psi v ∧ ∀ w, P.LevelFeasible U U0 psi w → P.levelCost U v ≤ P.levelCost U w

theorem isCostMin_iff_levelMin {t : ι → ℝ} (ht : ∀ i, t i ∈ U.transfers) :
    P.IsCostMin U U0 psi t ↔ P.IsLevelMin U U0 psi fun i => U.u (t i) := isCostMin_iff ht

theorem isLevelMin_iff {v : ι → ℝ} (hv : ∀ i, v i ∈ U.levels) :
    P.IsCostMin U U0 psi (fun i => U.h (v i)) ↔ P.IsLevelMin U U0 psi v := isCostMin_h_iff hv

/-- Mixtures of feasible profiles are feasible: the constraints are linear in utility levels
(p. 159). -/
theorem LevelFeasible.mix {v w : ι → ℝ} (hv : P.LevelFeasible U U0 psi v)
    (hw : P.LevelFeasible U U0 psi w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.LevelFeasible U U0 psi fun i => a * v i + b * w i := by
  have e : ∀ p : ι → ℝ, ∑ i, p i * (a * v i + b * w i) =
      a * ∑ i, p i * v i + b * ∑ i, p i * w i := by
    intro p
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb' : b = 1 - a := by linarith
  refine ⟨fun i => U.levels_convex (hv.1 i) (hw.1 i) ha hb hab, ?_, ?_⟩
  · rw [e, e]
    have h1 := mul_le_mul_of_nonneg_left hv.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2.1 hb
    have : a * psi + b * psi = psi := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [e]
    have h1 := mul_le_mul_of_nonneg_left hv.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2.2 hb
    have h3 : a * psi + b * psi = psi := by rw [← add_mul, hab, one_mul]
    have h4 : a * U0 + b * U0 = U0 := by rw [← add_mul, hab, one_mul]
    linarith

/-- **The optimal contract of a strictly risk-averse agent is unique** (in utility levels): the
objective of the transformed program is strictly convex (pp. 159 and 166). -/
theorem isLevelMin_unique (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) {v w : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) (hw : P.IsLevelMin U U0 psi w) : v = w := by
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hf := hv.1.mix hw.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h1 := hv.2 _ hf
  have h2 := hw.2 _ hv.1
  have hlt : P.levelCost U (fun i => 1 / 2 * v i + 1 / 2 * w i) <
      ∑ i, P.p1 i * (1 / 2 * U.h (v i) + 1 / 2 * U.h (w i)) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · exact mul_le_mul_of_nonneg_left (U.h_convex.2 (hv.1.1 i) (hw.1.1 i)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) (hp i).le
    · exact mul_lt_mul_of_pos_left (hU.2 (hv.1.1 k) (hw.1.1 k) hk
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)) (hp k)
  have e : ∑ i, P.p1 i * (1 / 2 * U.h (v i) + 1 / 2 * U.h (w i)) =
      1 / 2 * P.levelCost U v + 1 / 2 * P.levelCost U w := by
    unfold levelCost
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at hlt
  linarith

/-- **Uniqueness of the optimal contract**, in transfers. -/
theorem isCostMin_unique (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) {s t : ι → ℝ}
    (hs : P.IsCostMin U U0 psi s) (ht : P.IsCostMin U U0 psi t) : s = t := by
  have h := isLevelMin_unique hU hp ((isCostMin_iff_levelMin hs.1.1).1 hs)
    ((isCostMin_iff_levelMin ht.1.1).1 ht)
  funext i
  rw [← U.h_u _ (hs.1.1 i), ← U.h_u _ (ht.1.1 i)]
  exact congrArg U.h (congrFun h i)

/-- A profile that induces effort is not constant (p. 166: "a constant wage does not satisfy the
incentive constraint"). -/
theorem LevelFeasible.not_const (hpsi : 0 < psi) {v : ι → ℝ} (hv : P.LevelFeasible U U0 psi v)
    (a : ℝ) : ∃ i, v i ≠ a := by
  by_contra hcon
  push Not at hcon
  have h := hv.2.1
  simp only [hcon, P.sum_p0_const, P.sum_p1_const] at h
  linarith

/-- **The incentive constraint binds** at the optimum (p. 166), with no assumption on
differentiability or on the range of `u`: otherwise a little more insurance would be cheaper. -/
theorem ic_binds (hU : U.RiskAverse) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {v : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) : ∑ i, P.dp i * v i = psi := by
  have hge : psi ≤ ∑ i, P.dp i * v i := by rw [P.sum_dp_mul]; linarith [hv.1.2.1]
  by_contra hne
  have hgt : psi < ∑ i, P.dp i * v i := lt_of_le_of_ne hge (Ne.symm hne)
  set D := ∑ i, P.dp i * v i with hD
  have hD0 : 0 < D := hpsi.trans hgt
  set m := ∑ i, P.p1 i * v i with hm
  obtain ⟨hmL, -⟩ := jensen (P := P) hv.1.1
  -- mix `v` with the constant `m`
  set a := psi / D with ha
  have ha0 : 0 < a := div_pos hpsi hD0
  have ha1 : a < 1 := (div_lt_one hD0).2 hgt
  have e : ∀ q : ι → ℝ, ∑ i, q i = 1 →
      ∑ i, q i * (a * v i + (1 - a) * m) = a * ∑ i, q i * v i + (1 - a) * m := by
    intro q hq
    have : ∀ i, q i * (a * v i + (1 - a) * m) = a * (q i * v i) + q i * ((1 - a) * m) :=
      fun i => by ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hq, one_mul]
  have haD : a * D = psi := div_mul_cancel₀ _ hD0.ne'
  have hDe : D = m - ∑ i, P.p0 i * v i := by rw [hD, P.sum_dp_mul]
  have hf : P.LevelFeasible U U0 psi fun i => a * v i + (1 - a) * m := by
    refine ⟨fun i => U.levels_convex (hv.1.1 i) hmL ha0.le (sub_pos.2 ha1).le (by ring), ?_, ?_⟩
    · rw [e _ P.p0_sum, e _ P.p1_sum, ← hm]
      rw [hDe] at haD; linarith
    · rw [e _ P.p1_sum, ← hm]
      linarith [hv.1.2.2]
  obtain ⟨k, hk⟩ := hv.1.not_const hpsi m
  have hcost : P.levelCost U (fun i => a * v i + (1 - a) * m) <
      a * P.levelCost U v + (1 - a) * U.h m := by
    have : a * P.levelCost U v + (1 - a) * U.h m =
        ∑ i, P.p1 i * (a * U.h (v i) + (1 - a) * U.h m) := by
      have : ∀ i, P.p1 i * (a * U.h (v i) + (1 - a) * U.h m) =
          a * (P.p1 i * U.h (v i)) + P.p1 i * ((1 - a) * U.h m) := fun i => by ring
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.p1_sum, one_mul]; rfl
    rw [this]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · exact mul_le_mul_of_nonneg_left (U.h_convex.2 (hv.1.1 i) hmL ha0.le
        (sub_pos.2 ha1).le (by ring)) (hp i).le
    · exact mul_lt_mul_of_pos_left (hU.2 (hv.1.1 k) hmL hk ha0 (sub_pos.2 ha1) (by ring)) (hp k)
  have h1 := hv.2 _ hf
  have h2 := mul_le_mul_of_nonneg_left (jensen (P := P) hv.1.1).2 (sub_pos.2 ha1).le
  rw [← hm] at h2
  linarith

/-- **The participation constraint binds** (pp. 160 and 166) if every utility level of the contract
can be lowered a little; otherwise see `Binary.proposition_4_4_bounded_utility`. -/
theorem pc_binds [Nonempty ι] (hp : ∀ i, 0 < P.p1 i) {v : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) (hlow : ∀ i, ∃ w ∈ U.levels, w < v i) :
    ∑ i, P.p1 i * v i = U0 + psi := by
  by_contra hne
  have hgt : 0 < ∑ i, P.p1 i * v i - psi - U0 := by
    refine lt_of_le_of_ne (by linarith [hv.1.2.2]) fun h => hne (by linarith)
  choose w hw hwv using hlow
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => v i - w i)
    Finset.univ_nonempty
  set ε := min (v k - w k) (∑ i, P.p1 i * v i - psi - U0) with hε
  have hε0 : 0 < ε := lt_min (sub_pos.2 (hwv k)) hgt
  have hε1 : ∀ i, w i ≤ v i - ε := fun i => by
    have := hk i (Finset.mem_univ i)
    linarith [min_le_left (v k - w k) (∑ i, P.p1 i * v i - psi - U0)]
  have hmem : ∀ i, v i - ε ∈ U.levels := fun i =>
    U.mem_of_between (hw i) (hv.1.1 i) (hε1 i) (by linarith)
  have hf : P.LevelFeasible U U0 psi fun i => v i - ε := by
    refine ⟨hmem, ?_, ?_⟩
    · simp only [mul_sub, Finset.sum_sub_distrib, P.sum_p0_const, P.sum_p1_const]
      linarith [hv.1.2.1]
    · simp only [mul_sub, Finset.sum_sub_distrib, P.sum_p1_const]
      linarith [min_le_right (v k - w k) (∑ i, P.p1 i * v i - psi - U0)]
  have h1 := hv.2 _ hf
  have h2 : P.levelCost U (fun i => v i - ε) < P.levelCost U v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left ((U.h_lt_iff (hmem i) (hv.1.1 i)).2 (by linarith)) (hp i)
  linarith

/-- An interior level can be lowered. -/
theorem exists_lower_of_interior {x : ℝ} (hx : x ∈ interior U.levels) : ∃ w ∈ U.levels, w < x := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨x - ε / 2, interior_subset (hb ?_), by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
    abs_of_pos (by linarith)]
  linarith

/-- **Existence of the optimal contract.** If some contract induces effort, every outcome is
possible with effort, the agent is strictly risk averse and the levels of bounded cost form closed
sets, then an optimal contract exists. -/
theorem exists_isLevelMin (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hp : ∀ i, 0 < P.p1 i)
    (hpsi : 0 < psi) (hf : ∃ v, P.LevelFeasible U U0 psi v) :
    ∃ v, P.IsLevelMin U U0 psi v := by
  obtain ⟨v0, hv0⟩ := hf
  -- two different levels exist
  have htwo : ∃ a ∈ U.levels, ∃ b ∈ U.levels, a < b := by
    obtain ⟨hmL, -⟩ := jensen (P := P) hv0.1
    obtain ⟨k, hk⟩ := hv0.not_const hpsi (∑ i, P.p1 i * v0 i)
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨_, hv0.1 k, _, hmL, h⟩
    · exact ⟨_, hmL, _, hv0.1 k, h⟩
  obtain ⟨a, ha, b, hb, hab⟩ := htwo
  obtain ⟨k1, k2, c, hk1, hk12, hline⟩ := hU.two_slopes ha hb hab
  set K := P.levelCost U v0 with hK
  set R := (K + c - k1 * (U0 + psi)) / (k2 - k1) with hR
  have hk : 0 < k2 - k1 := sub_pos.2 hk12
  -- bounds on feasible profiles that cost at most `K`
  have hpos : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K →
      ∑ i, P.p1 i * max (v i) 0 ≤ R := by
    intro v hv hc
    rw [hR, le_div_iff₀ hk]
    have h1 : ∑ i, P.p1 i * (k1 * v i + (k2 - k1) * max (v i) 0 - c) ≤ P.levelCost U v := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
      obtain ⟨h2, h3⟩ := hline _ (hv.1 i)
      rcases le_total (v i) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h2 : ∑ i, P.p1 i * (k1 * v i + (k2 - k1) * max (v i) 0 - c) =
        k1 * ∑ i, P.p1 i * v i + (k2 - k1) * ∑ i, P.p1 i * max (v i) 0 - c := by
      have : ∀ i, P.p1 i * (k1 * v i + (k2 - k1) * max (v i) 0 - c) =
          k1 * (P.p1 i * v i) + (k2 - k1) * (P.p1 i * max (v i) 0) - P.p1 i * c :=
        fun i => by ring
      simp only [this]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        P.sum_p1_const]
    have h3 := mul_le_mul_of_nonneg_left
      (show U0 + psi ≤ ∑ i, P.p1 i * v i by linarith [hv.2.2]) hk1.le
    linarith
  set lo : ι → ℝ := fun i => (U0 + psi - R) / P.p1 i with hlo
  set hi : ι → ℝ := fun i => R / P.p1 i with hhi
  have hbox : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K →
      ∀ i, lo i ≤ v i ∧ v i ≤ hi i := by
    intro v hv hc i
    have h1 := hpos v hv hc
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ P.p1 j * max (v j) 0 :=
      fun j _ => mul_nonneg (hp j).le (le_max_right _ _)
    constructor
    · rw [hlo, div_le_iff₀ (hp i)]
      have h2 : ∑ j, P.p1 j * v j - P.p1 i * v i ≤ ∑ j, P.p1 j * max (v j) 0 := by
        have h3 : P.p1 i * max (v i) 0 - P.p1 i * v i ≤
            ∑ j, (P.p1 j * max (v j) 0 - P.p1 j * v j) :=
          Finset.single_le_sum (f := fun j => P.p1 j * max (v j) 0 - P.p1 j * v j)
            (fun j _ => sub_nonneg.2
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (hp j).le)) (Finset.mem_univ i)
        rw [Finset.sum_sub_distrib] at h3
        linarith [hnn i (Finset.mem_univ i)]
      linarith [hv.2.2, mul_comm (v i) (P.p1 i)]
    · rw [hhi, le_div_iff₀ (hp i)]
      have h2 := Finset.single_le_sum hnn (Finset.mem_univ i)
      have h3 := mul_le_mul_of_nonneg_left (le_max_left (v i) 0) (hp i).le
      linarith [mul_comm (v i) (P.p1 i)]
  set g : ι → ℝ := fun i => k1 * lo i - c with hg
  set Kb : ι → ℝ := fun i => g i + (K - ∑ j, P.p1 j * g j) / P.p1 i with hKb
  have hcap : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K →
      ∀ i, U.h (v i) ≤ Kb i := by
    intro v hv hc i
    have h1 : ∀ j, g j ≤ U.h (v j) := fun j => by
      have h2 := (hline _ (hv.1 j)).1
      have h3 := mul_le_mul_of_nonneg_left (hbox v hv hc j).1 hk1.le
      simp only [hg]; linarith
    have h2 : P.p1 i * (U.h (v i) - g i) ≤ ∑ j, P.p1 j * (U.h (v j) - g j) :=
      Finset.single_le_sum (f := fun j => P.p1 j * (U.h (v j) - g j))
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (h1 j))) (Finset.mem_univ i)
    simp only [mul_sub, Finset.sum_sub_distrib] at h2
    have h3 : U.h (v i) - g i ≤ (K - ∑ j, P.p1 j * g j) / P.p1 i := by
      rw [le_div_iff₀ (hp i)]
      unfold levelCost at hc
      linarith [mul_comm (U.h (v i) - g i) (P.p1 i), mul_sub (P.p1 i) (U.h (v i)) (g i)]
    simp only [hKb]; linarith
  -- the compact set
  let A : Set (ι → ℝ) := (Set.univ.pi fun i =>
      {x | x ∈ U.levels ∧ U.h x ≤ Kb i} ∩ Set.Icc (lo i) (hi i)) ∩
    {v | ∑ i, P.p0 i * v i ≤ ∑ i, P.p1 i * v i - psi ∧ U0 ≤ ∑ i, P.p1 i * v i - psi}
  have hAcomp : IsCompact A := by
    refine (isCompact_univ_pi fun i => ?_).inter_right ?_
    · exact isCompact_Icc.inter_left (hcl (Kb i))
    · have c0 : Continuous fun v : ι → ℝ => ∑ i, P.p0 i * v i := by fun_prop
      have c1 : Continuous fun v : ι → ℝ => ∑ i, P.p1 i * v i - psi := by fun_prop
      exact (isClosed_le c0 c1).inter (isClosed_le continuous_const c1)
  have hAmem : ∀ v, P.LevelFeasible U U0 psi v → P.levelCost U v ≤ K → v ∈ A :=
    fun v hv hc => ⟨fun i _ => ⟨⟨hv.1 i, hcap v hv hc i⟩, hbox v hv hc i⟩, hv.2⟩
  have hAfeas : ∀ v ∈ A, P.LevelFeasible U U0 psi v :=
    fun v hv => ⟨fun i => (hv.1 i (Set.mem_univ i)).1.1, hv.2⟩
  have hcont : ContinuousOn (P.levelCost U) A := by
    unfold levelCost
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    exact U.h_continuousOn.comp (continuous_apply i).continuousOn fun v hv => (hAfeas v hv).1 i
  obtain ⟨v, hvA, hvmin⟩ := hAcomp.exists_isMinOn ⟨v0, hAmem v0 hv0 le_rfl⟩ hcont
  refine ⟨v, hAfeas v hvA, fun w hw => ?_⟩
  rcases le_total (P.levelCost U w) K with h | h
  · exact hvmin (hAmem w hw h)
  · exact le_trans (hvmin (hAmem v0 hv0 le_rfl)) h

/-- **Existence and uniqueness** of the optimal contract, in transfers. -/
theorem exists_isCostMin (hU : U.RiskAverse) (hcl : U.ClosedSublevels) (hp : ∀ i, 0 < P.p1 i)
    (hpsi : 0 < psi) (hf : ∃ t, P.IncentiveFeasible U U0 psi t) :
    ∃! t, P.IsCostMin U U0 psi t := by
  obtain ⟨t0, ht0⟩ := hf
  obtain ⟨v, hv⟩ := exists_isLevelMin hU hcl hp hpsi ⟨_, ht0.levels⟩
  exact ⟨_, (isLevelMin_iff hv.1.1).2 hv, fun t ht =>
    isCostMin_unique hU hp ht ((isLevelMin_iff hv.1.1).2 hv)⟩

/-- When every utility level is available, effort can be induced if and only if it changes the
distribution of outcomes. -/
theorem feasible_iff_of_univ (hL : U.levels = Set.univ) (hpsi : 0 < psi) :
    (∃ v, P.LevelFeasible U U0 psi v) ↔ P.p0 ≠ P.p1 := by
  constructor
  · rintro ⟨v, hv⟩ h
    have := hv.2.1
    rw [h] at this; linarith
  · intro h
    have hsq : 0 < ∑ i, P.dp i * P.dp i := by
      obtain ⟨k, hk⟩ := exists_dp_pos h
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_pos hk hk⟩
    set a := psi / ∑ i, P.dp i * P.dp i with ha
    set m := ∑ i, P.p1 i * (a * P.dp i)
    have hsum : ∀ q : ι → ℝ, ∑ i, q i = 1 → ∑ i, q i * (a * P.dp i + (U0 + psi - m)) =
        ∑ i, q i * (a * P.dp i) + (U0 + psi - m) := by
      intro q hq
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hq, one_mul]
    have hd : ∑ i, P.p1 i * (a * P.dp i) - ∑ i, P.p0 i * (a * P.dp i) = psi := by
      rw [← P.sum_dp_mul]
      have : ∀ i, P.dp i * (a * P.dp i) = a * (P.dp i * P.dp i) := fun i => by ring
      simp only [this]
      rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hsq.ne'
    refine ⟨fun i => a * P.dp i + (U0 + psi - m), fun i => by rw [hL]; trivial, ?_, ?_⟩
    · rw [hsum _ P.p0_sum, hsum _ P.p1_sum]; linarith
    · rw [hsum _ P.p1_sum]; change U0 ≤ m + _ - psi; linarith

/-- **The first-order conditions (4.46)-(4.48)** (p. 166). Let `v` be an optimal profile of utility
levels, interior, for a strictly risk-averse agent with a differentiable utility. Then there are
multipliers with `1 / u'(tᵢ) = μ + λ (πᵢ₁ - πᵢ₀) / πᵢ₁` for all `i`, where
`μ = E[1 / u'(t)] > 0` and `λ ψ = cov(u(t), 1 / u'(t))`, and **`λ > 0`**. -/
theorem equation_4_46_4_48 [Nonempty ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {v : ι → ℝ}
    (hv : P.IsLevelMin U U0 psi v) (hint : ∀ i, v i ∈ interior U.levels) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      (∀ i, 1 / du (U.h (v i)) = mu + lam * P.lr i) ∧
      mu = ∑ i, P.p1 i * (1 / du (U.h (v i))) ∧
      lam * psi = ∑ i, P.p1 i * (v i * (1 / du (U.h (v i)))) -
        (∑ i, P.p1 i * v i) * ∑ i, P.p1 i * (1 / du (U.h (v i))) := by
  have hic := ic_binds hU hp hpsi hv
  set H : ι → ℝ := fun i => 1 / du (U.h (v i)) with hH
  have hder : ∀ i, HasDerivAt U.h (H i) (v i) := fun i => U.hasDerivAt_h hdu (hint i)
  -- directional derivatives vanish
  have hdir : ∀ z : ι → ℝ, ∑ i, P.p1 i * z i = 0 → ∑ i, P.dp i * z i = 0 →
      ∑ i, P.p1 i * H i * z i = 0 := by
    intro z hz1 hz2
    have hline : ∀ i, HasDerivAt (fun s : ℝ => v i + s * z i) (z i) 0 := fun i => by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (v i)
    have hF : HasDerivAt (fun s : ℝ => P.levelCost U fun i => v i + s * z i)
        (∑ i, P.p1 i * (H i * z i)) 0 := by
      unfold levelCost
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
      have h1 : HasDerivAt U.h (H i) (v i + 0 * z i) := by simpa using hder i
      exact h1.comp (0 : ℝ) (hline i)
    have hev : ∀ᶠ s : ℝ in nhds 0, ∀ i, v i + s * z i ∈ U.levels := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc : Filter.Tendsto (fun s : ℝ => v i + s * z i) (nhds 0) (nhds (v i)) := by
        simpa using (hline i).continuousAt.tendsto
      exact hc.eventually (mem_interior_iff_mem_nhds.1 (hint i))
    have hmin : IsLocalMin (fun s : ℝ => P.levelCost U fun i => v i + s * z i) 0 := by
      filter_upwards [hev] with s hs
      have hz0 : ∑ i, P.p0 i * z i = 0 := by rw [P.sum_dp_mul] at hz2; linarith
      have e : ∀ q : ι → ℝ, ∑ i, q i * z i = 0 →
          ∑ i, q i * (v i + s * z i) = ∑ i, q i * v i := by
        intro q hq
        have : ∀ i, q i * (v i + s * z i) = q i * v i + s * (q i * z i) := fun i => by ring
        simp only [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq, mul_zero, add_zero]
      have := hv.2 (fun i => v i + s * z i)
        ⟨hs, by rw [e _ hz0, e _ hz1]; exact hv.1.2.1, by rw [e _ hz1]; exact hv.1.2.2⟩
      simpa using this
    have := hmin.hasDerivAt_eq_zero hF
    simpa [mul_assoc] using this
  -- hence the gradient is a combination of the constraint gradients
  let L : (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] ℝ) := fun q => ∑ i, q i • LinearMap.proj i
  have hLa : ∀ q z, L q z = ∑ i, q i * z i := fun q z => by simp [L]
  obtain ⟨mu, lam, hml⟩ := exists_multipliers (L fun i => P.p1 i * H i) (L P.p1) (L P.dp)
    (fun z h1 h2 => by rw [hLa] at h1 h2 ⊢; exact hdir z h1 h2)
  simp only [hLa] at hml
  have hfoc : ∀ i, H i = mu + lam * P.lr i := by
    classical
    intro i
    have := hml (Pi.single i 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at this
    have h2 : P.p1 i * H i = P.p1 i * (mu + lam * P.lr i) := by
      rw [this, mul_add, mul_left_comm (P.p1 i) lam, P.p1_mul_lr (hp i)]; ring
    exact mul_left_cancel₀ (hp i).ne' h2
  have hmu : mu = ∑ i, P.p1 i * H i := by
    have := hml fun _ => 1
    simp only [mul_one, P.p1_sum, P.dp_sum, mul_zero, add_zero] at this
    exact this.symm
  have hHpos : ∀ i, 0 < H i := fun i => Utility.inv_marginal_pos hdu (hint i)
  have hmupos : 0 < mu := by
    rw [hmu]
    exact Finset.sum_pos (fun i _ => mul_pos (hp i) (hHpos i)) Finset.univ_nonempty
  have hcov : lam * psi = ∑ i, P.p1 i * (v i * H i) -
      (∑ i, P.p1 i * v i) * ∑ i, P.p1 i * H i := by
    have := hml v
    rw [hic, ← hmu] at *
    have e : ∑ i, P.p1 i * (v i * H i) = ∑ i, P.p1 i * H i * v i :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e, this]; ring
  refine ⟨lam, mu, ?_, hmupos, hfoc, hmu, hcov⟩
  -- the covariance is positive
  set m := ∑ i, P.p1 i * v i with hm
  have hmint : m ∈ interior U.levels := by
    have := U.levels_convex.interior.sum_mem (fun i (_ : i ∈ Finset.univ) => (hp i).le) P.p1_sum
      fun i _ => hint i
    simpa [smul_eq_mul] using this
  obtain ⟨k, hk⟩ := hv.1.not_const hpsi m
  have hprod : ∀ i, 0 ≤ (H i - 1 / du (U.h m)) * (v i - m) ∧
      (v i ≠ m → 0 < (H i - 1 / du (U.h m)) * (v i - m)) := by
    intro i
    rcases lt_trichotomy (v i) m with h | h | h
    · have := mul_pos_of_neg_of_neg
        (sub_neg.2 (Utility.inv_marginal_lt hU hdu (hint i) hmint h)) (sub_neg.2 h)
      exact ⟨this.le, fun _ => this⟩
    · rw [h]; simp
    · have := mul_pos (sub_pos.2 (Utility.inv_marginal_lt hU hdu hmint (hint i) h)) (sub_pos.2 h)
      exact ⟨this.le, fun _ => this⟩
  have hsum : 0 < ∑ i, P.p1 i * ((H i - 1 / du (U.h m)) * (v i - m)) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (hprod i).1)
      ⟨k, Finset.mem_univ k, mul_pos (hp k) ((hprod k).2 hk)⟩
  have hexp : ∑ i, P.p1 i * ((H i - 1 / du (U.h m)) * (v i - m)) = lam * psi := by
    have : ∀ i, P.p1 i * ((H i - 1 / du (U.h m)) * (v i - m)) =
        P.p1 i * (v i * H i) - m * (P.p1 i * H i) -
          (1 / du (U.h m) * (P.p1 i * v i) - P.p1 i * (1 / du (U.h m) * m)) := fun i => by ring
    simp only [this]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, P.sum_p1_const, ← hm, hcov]
    ring
  rw [hexp] at hsum
  exact (mul_pos_iff_of_pos_right hpsi).1 hsum

/-- **The Kuhn-Tucker conditions are sufficient** (p. 159): a feasible interior profile with
nonnegative multipliers, (4.46) and complementary slackness is optimal among all feasible
profiles. Risk aversion need not be strict. -/
theorem kt_sufficient {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) {v : ι → ℝ}
    (hf : P.LevelFeasible U U0 psi v) (hint : ∀ i, v i ∈ interior U.levels) {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hfoc : ∀ i, 1 / du (U.h (v i)) = mu + lam * P.lr i)
    (h1 : lam * (∑ i, P.dp i * v i - psi) = 0)
    (h2 : mu * (∑ i, P.p1 i * v i - psi - U0) = 0) : P.IsLevelMin U U0 psi v := by
  refine ⟨hf, fun w hw => ?_⟩
  have htan : P.levelCost U v + ∑ i, P.p1 i * ((mu + lam * P.lr i) * (w i - v i)) ≤
      P.levelCost U w := by
    unfold levelCost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := MWG.PrincipalAgent.tpa_tangent_ge_convex U.h_convex (hf.1 i) (hw.1 i)
      (U.hasDerivAt_h hdu (hint i)).hasDerivWithinAt
    rw [hfoc] at this
    have := mul_le_mul_of_nonneg_left this (hp i).le
    linarith
  have e : ∑ i, P.p1 i * ((mu + lam * P.lr i) * (w i - v i)) =
      mu * (∑ i, P.p1 i * w i - ∑ i, P.p1 i * v i) +
        lam * (∑ i, P.dp i * w i - ∑ i, P.dp i * v i) := by
    have : ∀ i, P.p1 i * ((mu + lam * P.lr i) * (w i - v i)) =
        mu * (P.p1 i * w i - P.p1 i * v i) + lam * (P.dp i * w i - P.dp i * v i) := by
      intro i; rw [← P.p1_mul_lr (hp i)]; ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
  have h3 : psi ≤ ∑ i, P.dp i * w i := by rw [P.sum_dp_mul]; linarith [hw.2.1]
  have h4 := mul_le_mul_of_nonneg_left h3 hlam
  have h5 := mul_le_mul_of_nonneg_left
    (show U0 + psi ≤ ∑ i, P.p1 i * w i by linarith [hw.2.2]) hmu
  rw [e] at htan
  linarith

/-- **Kuhn-Tucker conditions are necessary and sufficient** (pp. 159 and 166) at an interior
feasible profile. -/
theorem kt_iff [Nonempty ι] (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du)
    (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {v : ι → ℝ} (hf : P.LevelFeasible U U0 psi v)
    (hint : ∀ i, v i ∈ interior U.levels) :
    P.IsLevelMin U U0 psi v ↔ ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧
      (∀ i, 1 / du (U.h (v i)) = mu + lam * P.lr i) ∧
      lam * (∑ i, P.dp i * v i - psi) = 0 ∧ mu * (∑ i, P.p1 i * v i - psi - U0) = 0 := by
  constructor
  · intro h
    obtain ⟨lam, mu, h1, h2, h3, -, -⟩ := equation_4_46_4_48 hU hdu hp hpsi h hint
    refine ⟨lam, mu, h1.le, h2.le, h3, by rw [ic_binds hU hp hpsi h, sub_self, mul_zero], ?_⟩
    rw [pc_binds hp h fun i => exists_lower_of_interior (hint i)]; ring
  · rintro ⟨lam, mu, h1, h2, h3, h4, h5⟩
    exact kt_sufficient hdu hp hf hint h1 h2 h3 h4 h5

/-- **Payments are ordered as the likelihood ratios** (p. 166): at an interior optimum
`tᵢ < tⱼ` exactly when `(πᵢ₁ - πᵢ₀) / πᵢ₁ < (πⱼ₁ - πⱼ₀) / πⱼ₁`, with equal payments exactly at equal
ratios. -/
theorem claim_4_payment_order [Nonempty ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {t : ι → ℝ}
    (ht : P.IsCostMin U U0 psi t) (hint : ∀ i, U.u (t i) ∈ interior U.levels) (i j : ι) :
    (t i < t j ↔ P.lr i < P.lr j) ∧ (t i = t j ↔ P.lr i = P.lr j) := by
  obtain ⟨lam, mu, h1, -, h3, -, -⟩ := equation_4_46_4_48 hU hdu hp hpsi
    ((isCostMin_iff_levelMin ht.1.1).1 ht) hint
  have key : ∀ i j, t i < t j ↔ P.lr i < P.lr j := by
    intro i j
    rw [← U.u_strictMono.lt_iff_lt (ht.1.1 i) (ht.1.1 j),
      ← Utility.inv_marginal_lt_iff hU hdu (hint i) (hint j), h3, h3, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ h1]
  refine ⟨key i j, ?_⟩
  have a := key i j
  have b := key j i
  constructor
  · intro h
    exact le_antisymm (not_lt.1 fun h' => (b.2 h').ne h.symm) (not_lt.1 fun h' => (a.2 h').ne h)
  · intro h
    exact le_antisymm (not_lt.1 fun h' => (b.1 h').ne h.symm) (not_lt.1 fun h' => (a.1 h').ne h)

/-- **Payments are nondecreasing in output exactly under MLRP** (p. 166), at an interior optimum of
a strictly risk-averse agent; strictly increasing exactly when the likelihood ratio is. -/
theorem claim_4_monotone_iff_mlrp [Nonempty ι] [LinearOrder ι] (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i) (hpsi : 0 < psi) {t : ι → ℝ}
    (ht : P.IsCostMin U U0 psi t) (hint : ∀ i, U.u (t i) ∈ interior U.levels) :
    (Monotone t ↔ P.MLRP) ∧ (StrictMono t ↔ StrictMono P.lr) := by
  have key := fun i j => (claim_4_payment_order hU hdu hp hpsi ht hint i j).1
  constructor
  · constructor <;> intro h a b hab
    · exact not_lt.1 fun h' => absurd ((key b a).2 h') (not_lt.2 (h hab))
    · exact not_lt.1 fun h' => absurd ((key b a).1 h') (not_lt.2 (h hab))
  · constructor <;> intro h a b hab
    · exact (key a b).1 (h hab)
    · exact (key a b).2 (h hab)

/-- **Section 4.6.2, summary** (pp. 165-166) for a strictly risk-averse agent whose utility takes
all real values (for example `logUtility`). If every outcome is possible with effort and effort
changes the distribution, there is exactly one optimal contract; both constraints bind; (4.46) holds
with positive multipliers; and payments are nondecreasing exactly under MLRP. -/
theorem section_4_6_2 [Nonempty ι] [LinearOrder ι] (hU : U.RiskAverse) (hcl : U.ClosedSublevels)
    (hL : U.levels = Set.univ) {du : ℝ → ℝ} (hdu : U.HasMarginal du) (hp : ∀ i, 0 < P.p1 i)
    (hpsi : 0 < psi) (hne : P.p0 ≠ P.p1) :
    (∃! t, P.IsCostMin U U0 psi t) ∧ ∀ t, P.IsCostMin U U0 psi t →
      ∑ i, P.p1 i * U.u (t i) - psi = ∑ i, P.p0 i * U.u (t i) ∧
      ∑ i, P.p1 i * U.u (t i) - psi = U0 ∧
      (∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧ ∀ i, 1 / du (t i) = mu + lam * P.lr i) ∧
      (Monotone t ↔ P.MLRP) := by
  have hint : ∀ x : ℝ, x ∈ interior U.levels := fun x => by rw [hL]; simp
  obtain ⟨v, hv⟩ := (feasible_iff_of_univ (P := P) (U0 := U0) hL hpsi).2 hne
  refine ⟨exists_isCostMin hU hcl hp hpsi ⟨_, hv.contract⟩, fun t ht => ?_⟩
  have hm := (isCostMin_iff_levelMin ht.1.1).1 ht
  have h1 := ic_binds hU hp hpsi hm
  have h2 := pc_binds hp hm fun i => exists_lower_of_interior (hint _)
  rw [P.sum_dp_mul] at h1
  obtain ⟨lam, mu, l1, l2, l3, -, -⟩ := equation_4_46_4_48 hU hdu hp hpsi hm fun i => hint _
  refine ⟨by linarith, by linarith, ⟨lam, mu, l1, l2, fun i => ?_⟩,
    (claim_4_monotone_iff_mlrp hU hdu hp hpsi ht fun i => hint _).1⟩
  have := l3 i
  rwa [U.h_u _ (ht.1.1 i)] at this

/-- **The example of p. 165 with a strictly risk-averse agent**, here `u(t) = log(1 + t)`: the
unique optimal contract pays the same after the equally informative outputs `q₁` and `q₃`, and
less after `q₂`. -/
theorem example_4_6_risk_averse (hpsi : 0 < psi) :
    (∃! t, nonMonotoneExample.IsCostMin logUtility U0 psi t) ∧
      ∀ t, nonMonotoneExample.IsCostMin logUtility U0 psi t → t 0 = t 2 ∧ t 1 < t 0 := by
  obtain ⟨l0, l1, l2, -⟩ := example_4_6_not_mlrp
  have hint : ∀ x : ℝ, x ∈ interior logUtility.levels := fun x => by
    change x ∈ interior Set.univ; simp
  have hne : nonMonotoneExample.p0 ≠ nonMonotoneExample.p1 := fun h => by
    have := congrFun h 0
    norm_num [nonMonotoneExample] at this
  refine ⟨(section_4_6_2 logUtility_riskAverse logUtility_closed rfl logUtility_marginal
    nonMonotoneExample_p1_pos hpsi hne).1, fun t ht => ?_⟩
  have key := claim_4_payment_order logUtility_riskAverse logUtility_marginal
    nonMonotoneExample_p1_pos hpsi ht fun i => hint _
  exact ⟨(key 0 2).2.2 (by rw [l0, l2]), (key 1 0).1.2 (by rw [l0, l1]; norm_num)⟩

end InfoStructure

/-- **Kuhn-Tucker conditions in the two-outcome model** (pp. 159-160): at an interior profile that
satisfies (4.24)-(4.25), the conditions (4.28)-(4.29) with nonnegative multipliers and
complementary slackness are necessary and sufficient for optimality. -/
theorem claim_4_kuhn_tucker {B : Binary} {U : Utility} {U0 : ℝ} (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {v : Pair} (hf : B.LevelFeasible U U0 v)
    (hint : v.InSet (interior U.levels)) :
    B.IsCostMin U U0 (v.map U.h) ↔ ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧
      1 / du (U.h v.hi) = mu + lam * (B.dp / B.p1) ∧
      1 / du (U.h v.lo) = mu - lam * (B.dp / (1 - B.p1)) ∧
      lam * (v.mean B.p1 - v.mean B.p0 - B.psi) = 0 ∧
      mu * (v.mean B.p1 - B.psi - U0) = 0 := by
  have e : (v.map U.h).toFun = fun b => U.h (v.toFun b) := by funext b; cases b <;> rfl
  have hf' := Binary.levelFeasible_iff_info.1 hf
  have hint' : ∀ b, v.toFun b ∈ interior U.levels := fun b => by
    cases b
    · exact hint.2
    · exact hint.1
  rw [Binary.isCostMin_iff_info, e, InfoStructure.isLevelMin_iff hf'.1,
    InfoStructure.kt_iff hU hdu B.toInfo_p1_pos B.psi_pos hf' hint']
  refine exists_congr fun lam => exists_congr fun mu => ?_
  rw [Bool.forall_bool, B.toInfo_lr.1, B.toInfo_lr.2, InfoStructure.sum_dp_mul, B.toInfo_sum1,
    B.toInfo_sum0, mul_neg, ← sub_eq_add_neg]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

end Incentives.MoralHazard
