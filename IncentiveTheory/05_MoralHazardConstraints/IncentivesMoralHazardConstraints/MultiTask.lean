/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.EffortConditions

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
