/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.EffortConditions
import IncentivesMoralHazard.Quadratic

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
