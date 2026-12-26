/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazardConstraints.MultiTask
import IncentivesMoralHazard.LimitedLiability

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
