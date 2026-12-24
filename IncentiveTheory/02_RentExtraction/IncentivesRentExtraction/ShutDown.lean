/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OptimalContract

/-!
# Shut-down of the inefficient type

Laffont and Martimort, Section 2.7.3 (pp. 53-54), (2.30)-(2.32) and footnote 11.

* `claim_2_shutdown`: in the basic model the inefficient type is shut down iff (2.28) has no
  positive solution, and the optimal menu is then `(θL qL, qL)`, `(0, 0)`, without rents.
* `equation_2_30_31`: (2.30) is equivalent to (2.31). `claim_2_31_never`: in the basic model (no
  fixed cost, zero reservation utility) (2.31) fails whenever `qSB > 0`; the Inada condition is not
  needed for this. `claim_2_inada`: the Inada condition gives `qSB > 0`.
* Reservation utility `U0` and fixed cost `F`: menus in which each type may be left without a
  contract (`ExMenu`). `equation_2_32`: exclusion of the inefficient type is optimal among all
  such menus iff (2.32) holds; `footnote_2_11`: for `ν` close to one it is, even under the Inada
  condition.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable {M : BasicModel}

/-- **Section 2.7.3** (Laffont-Martimort, p. 53). If (2.28) has no positive solution, equivalently
`S' ≤ θH + ν/(1 - ν) Δθ` everywhere, then `qSB = 0`: the optimal menu consists of the complete
information contract `(θL qL, qL)` for the efficient type and the null contract, and no rent is
paid. -/
theorem claim_2_shutdown :
    (M.qSB = 0 ↔ ¬ ∃ q, 0 < q ∧ M.S' q = M.θH + M.ν / (1 - M.ν) * M.Δθ) ∧
      (M.qSB = 0 ↔ ∀ q, 0 < q → M.S' q ≤ M.θH + M.ν / (1 - M.ν) * M.Δθ) ∧
      (M.qSB = 0 → ∀ m, M.Optimal m ↔ m = ⟨M.θL * M.qL, M.qL, 0, 0⟩) := by
  refine ⟨?_, ?_, fun h m => ?_⟩
  · have h := (qSB_pos_iff (M := M)).2
    have h2 : M.qSB = 0 ↔ ¬ 0 < M.qSB := ⟨fun h => h ▸ lt_irrefl _,
      fun h => le_antisymm (not_lt.1 h) M.qSB_nonneg⟩
    rw [h2, h]; rfl
  · have h := (M.surplus.net M.cV).max_zero_iff M.qSB_spec
    simp only [sub_nonpos] at h
    exact h
  · rw [proposition_2_1_optimal_iff, sbMenu, h]; simp

/-- **(2.30), (2.31)** (Laffont-Martimort, p. 53). For any output `qi` of the inefficient type, the
shut-down menu does at least as well as the menu with outputs `qL`, `qi` iff the expected rent
exceeds the expected surplus from the inefficient type. -/
theorem equation_2_30_31 (qi : ℝ) :
    M.ν * (M.S M.qL - M.θL * M.qL) ≥
        M.ν * (M.S M.qL - M.θL * M.qL - M.Δθ * qi) + (1 - M.ν) * (M.S qi - M.θH * qi) ↔
      M.ν * M.Δθ * qi ≥ (1 - M.ν) * (M.S qi - M.θH * qi) := by
  constructor <;> intro h <;> linarith

/-- **Remark, p. 54** (Laffont-Martimort). At a positive second-best output the virtual surplus is
`S(q) - S'(q) q > 0`, so (2.31) fails and shut-down is not optimal. Only `S(0) = 0` and strict
concavity are used, not the Inada condition: with zero reservation utility and no fixed cost,
(2.31) holds only when `qSB = 0`. -/
theorem claim_2_31_never (h : 0 < M.qSB) :
    0 < M.S M.qSB - (M.θH + M.ν / (1 - M.ν) * M.Δθ) * M.qSB ∧
      ¬ M.ν * M.Δθ * M.qSB ≥ (1 - M.ν) * (M.S M.qSB - M.θH * M.qSB) := by
  have h1 := M.surplus.sub_deriv_mul_pos h
  rw [equation_2_28 h] at h1
  refine ⟨h1, fun h2 => ?_⟩
  have h3 := mul_pos M.one_sub_ν_pos h1
  have h4 : (1 - M.ν) * (M.S M.qSB - (M.θH + M.ν / (1 - M.ν) * M.Δθ) * M.qSB) =
      (1 - M.ν) * (M.S M.qSB - M.θH * M.qSB) - M.ν * M.Δθ * M.qSB := by
    have := M.one_sub_ν_pos.ne'
    field_simp; ring
  linarith

/-- **Remark, p. 54** (Laffont-Martimort). Under the Inada condition `S'(0) = +∞` the inefficient
type always produces a positive amount. -/
theorem claim_2_inada (h : Inada M.S') : 0 < M.qSB := qSB_pos_iff.1.2 (h.exists_gt _)

/-- A menu in which each type may be left without a contract (`none`); otherwise a type is offered
a pair `(t, q)`. -/
structure ExMenu where
  ce : Option (ℝ × ℝ)
  ci : Option (ℝ × ℝ)

/-- Utility of a type with marginal cost `θ`: `t - θ q - F` from a contract, `U0` without one. -/
def exUtility (U0 F θ : ℝ) : Option (ℝ × ℝ) → ℝ
  | none => U0
  | some c => c.1 - θ * c.2 - F

/-- The principal's gain from one type: `S(q) - t` with a contract, `0` without one. -/
def exGain (S : ℝ → ℝ) : Option (ℝ × ℝ) → ℝ
  | none => 0
  | some c => S c.2 - c.1

variable (M) in
/-- Incentive feasibility with possible exclusion: nonnegative outputs, each type weakly prefers his
own allocation to the other one and to his reservation utility `U0`. -/
def ExFeasible (U0 F : ℝ) (m : ExMenu) : Prop :=
  ((∀ c, m.ce = some c → 0 ≤ c.2) ∧ ∀ c, m.ci = some c → 0 ≤ c.2) ∧
    (exUtility U0 F M.θL m.ci ≤ exUtility U0 F M.θL m.ce ∧
      exUtility U0 F M.θH m.ce ≤ exUtility U0 F M.θH m.ci) ∧
    U0 ≤ exUtility U0 F M.θL m.ce ∧ U0 ≤ exUtility U0 F M.θH m.ci

variable (M) in
/-- The principal's expected payoff with possible exclusion. -/
def exPayoff (m : ExMenu) : ℝ := M.ν * exGain M.S m.ce + (1 - M.ν) * exGain M.S m.ci

variable (M) in
/-- The menu that excludes the inefficient type and pays the efficient one `θL qL + U0 + F`. -/
noncomputable def exShut (U0 F : ℝ) : ExMenu := ⟨some (M.θL * M.qL + U0 + F, M.qL), none⟩

variable (M) in
/-- The second-best menu with both types active, for reservation utility `U0` and fixed cost
`F`. -/
noncomputable def exBoth (U0 F : ℝ) : ExMenu :=
  ⟨some (M.θL * M.qL + M.Δθ * M.qSB + U0 + F, M.qL), some (M.θH * M.qSB + U0 + F, M.qSB)⟩

theorem exShut_feasible (U0 F : ℝ) : M.ExFeasible U0 F (M.exShut U0 F) := by
  have := mul_nonneg M.Δθ_pos.le M.qL_nonneg
  unfold Δθ at this
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [exShut, Option.some.injEq] at hc; subst hc; exact M.qL_nonneg
  · simp [exShut] at hc
  all_goals simp only [exShut, exUtility]; linarith

theorem exBoth_feasible (U0 F : ℝ) : M.ExFeasible U0 F (M.exBoth U0 F) := by
  have h1 := mul_nonneg M.Δθ_pos.le M.qSB_nonneg
  have h2 := mul_le_mul_of_nonneg_left (qSB_lt_qL (M := M)).1 M.Δθ_pos.le
  unfold Δθ at h1 h2
  refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [exBoth, Option.some.injEq] at hc; subst hc; exact M.qL_nonneg
  · simp only [exBoth, Option.some.injEq] at hc; subst hc; exact M.qSB_nonneg
  all_goals simp only [exBoth, exUtility, Δθ]; linarith

theorem exShut_payoff (U0 F : ℝ) :
    M.exPayoff (M.exShut U0 F) = M.ν * (M.S M.qL - M.θL * M.qL - (U0 + F)) := by
  simp only [exPayoff, exShut, exGain]; ring

theorem exBoth_payoff (U0 F : ℝ) :
    M.exPayoff (M.exBoth U0 F) = M.ν * (M.S M.qL - M.θL * M.qL - (U0 + F)) +
      (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB - (U0 + F)) := by
  have := M.one_sub_ν_pos.ne'
  simp only [exPayoff, exBoth, exGain, cV]
  field_simp; ring

/-- Every menu with possible exclusion earns at most the better of the two candidates, when trade
with the efficient type is worth its cost `U0 + F ≥ 0`. -/
theorem exPayoff_le {U0 F : ℝ} (hK : 0 ≤ U0 + F)
    (hW : 0 ≤ M.S M.qL - M.θL * M.qL - (U0 + F)) {m : ExMenu} (hf : M.ExFeasible U0 F m) :
    M.exPayoff m ≤ max (M.exPayoff (M.exShut U0 F)) (M.exPayoff (M.exBoth U0 F)) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hf
  obtain ⟨ce, ci⟩ := m
  have hν := M.ν_pos.le
  have hν' := M.one_sub_ν_pos.le
  rw [exShut_payoff, exBoth_payoff]
  have hnn := mul_nonneg hν hW
  rcases ce with _ | ⟨te, qe⟩ <;> rcases ci with _ | ⟨ti, qi⟩
  · refine le_trans ?_ (le_max_left _ _)
    simp only [exPayoff, exGain, mul_zero, add_zero]; exact hnn
  · refine le_trans ?_ (le_max_left _ _)
    have hq := h2 _ rfl
    simp only [exUtility] at h3 h4 h5 h6
    simp only at hq
    have hq0 : qi = 0 := by
      refine le_antisymm ?_ hq
      by_contra hc
      have := mul_pos M.Δθ_pos (not_le.1 hc)
      unfold Δθ at this; linarith
    subst hq0
    simp only [exPayoff, exGain, mul_zero, zero_add, M.surplus.zero]
    have : (1 - M.ν) * (0 - ti) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν' (by linarith)
    linarith
  · refine le_trans ?_ (le_max_left _ _)
    have hq := h1 _ rfl
    simp only [exUtility] at h3 h4 h5 h6
    have h7 := M.qL_spec.2 qe hq
    simp only [exPayoff, exGain, mul_zero, add_zero] at h7 ⊢
    exact mul_le_mul_of_nonneg_left (by linarith) hν
  · refine le_trans ?_ (le_max_right _ _)
    have hq := h1 _ rfl
    have hq' := h2 _ rfl
    simp only [exUtility] at h3 h4 h5 h6
    simp only at hq hq'
    have h7 := mul_le_mul_of_nonneg_left (M.qL_spec.2 qe hq) hν
    have h8 := mul_le_mul_of_nonneg_left (M.qSB_spec.2 qi hq') hν'
    have h9 := mul_le_mul_of_nonneg_left (show M.Δθ * qi + (U0 + F) ≤ te - M.θL * qe by
      unfold Δθ; linarith) hν
    have h10 := mul_le_mul_of_nonneg_left (show U0 + F ≤ ti - M.θH * qi by linarith) hν'
    have h11 : (1 - M.ν) * (M.S qi - M.cV * qi) =
        (1 - M.ν) * (M.S qi - M.θH * qi) - M.ν * M.Δθ * qi := by
      have := M.one_sub_ν_pos.ne'
      unfold cV; field_simp; ring
    simp only [exPayoff, exGain] at h7 h8 ⊢
    linarith

/-- **(2.32)** (Laffont-Martimort, p. 54). Let both types have reservation utility `U0` and let a
producing agent bear a fixed cost `F`, with `U0 + F ≥ 0`, and suppose trade with the efficient type
is worthwhile. Among all menus that may exclude types, shutting down the inefficient type is optimal
iff `ν/(1 - ν) Δθ qSB + (U0 + F) ≥ S(qSB) - θH qSB`, and keeping both types active is optimal iff
the reverse inequality holds. With `F = 0` this is (2.32); with `U0 = 0` it is the fixed cost
variant. -/
theorem equation_2_32 {U0 F : ℝ} (hK : 0 ≤ U0 + F)
    (hW : 0 ≤ M.S M.qL - M.θL * M.qL - (U0 + F)) :
    (IsBest (M.ExFeasible U0 F) M.exPayoff (M.exShut U0 F) ↔
        M.ν / (1 - M.ν) * M.Δθ * M.qSB + (U0 + F) ≥ M.S M.qSB - M.θH * M.qSB) ∧
      (IsBest (M.ExFeasible U0 F) M.exPayoff (M.exBoth U0 F) ↔
        M.ν / (1 - M.ν) * M.Δθ * M.qSB + (U0 + F) ≤ M.S M.qSB - M.θH * M.qSB) := by
  have hc : M.cV * M.qSB = M.θH * M.qSB + M.ν / (1 - M.ν) * M.Δθ * M.qSB := by
    unfold cV; ring
  have hs := M.exShut_payoff U0 F
  have hb := M.exBoth_payoff U0 F
  have hpos := M.one_sub_ν_pos
  constructor
  · constructor
    · intro h
      have h1 := h.2 _ (exBoth_feasible U0 F)
      rw [hs, hb] at h1
      have h2 : (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB - (U0 + F)) ≤ (1 - M.ν) * 0 := by linarith
      have := (mul_le_mul_iff_right₀ hpos).1 h2
      linarith
    · intro h
      refine ⟨exShut_feasible U0 F, fun m hm => (exPayoff_le hK hW hm).trans (max_le le_rfl ?_)⟩
      rw [hs, hb]
      have := mul_nonpos_of_nonneg_of_nonpos hpos.le
        (show M.S M.qSB - M.cV * M.qSB - (U0 + F) ≤ 0 by linarith)
      linarith
  · constructor
    · intro h
      have h1 := h.2 _ (exShut_feasible U0 F)
      rw [hs, hb] at h1
      have h2 : (1 - M.ν) * 0 ≤ (1 - M.ν) * (M.S M.qSB - M.cV * M.qSB - (U0 + F)) := by linarith
      have := (mul_le_mul_iff_right₀ hpos).1 h2
      linarith
    · intro h
      refine ⟨exBoth_feasible U0 F, fun m hm => (exPayoff_le hK hW hm).trans (max_le ?_ le_rfl)⟩
      rw [hs, hb]
      have := mul_nonneg hpos.le
        (show 0 ≤ M.S M.qSB - M.cV * M.qSB - (U0 + F) by linarith)
      linarith

variable (M) in
/-- The model `M` with another probability `ν` of the efficient type. -/
def withν (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : BasicModel :=
  { M with ν := ν, ν_pos := h0, ν_lt := h1 }

/-- The odds `ν/(1 - ν)` go to infinity as `ν` goes to one. -/
theorem odds_tendsto : Filter.Tendsto (fun ν : ℝ => ν / (1 - ν))
    (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have h1 : Filter.Tendsto (fun ν : ℝ => 1 - ν) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Filter.Tendsto (fun ν : ℝ => 1 - ν) (nhds 1) (nhds (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 (Set.mem_Iio.1 hx)
  have h2 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp h1
  have h3 : Filter.Tendsto (fun ν : ℝ => ν) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  simp only [div_eq_mul_inv]
  exact h3.pos_mul_atTop one_pos h2

/-- **Footnote 11** (Laffont-Martimort, p. 54), limits. As `ν → 1` the second-best output goes to
zero, and so do the surplus `S(q) - θH q` and the rent term `ν/(1 - ν) Δθ q`. -/
theorem footnote_2_11_limits {q : ℝ → ℝ}
    (hq : ∀ ν, 0 < ν → ν < 1 → q ν = output M.S (M.θH + ν / (1 - ν) * M.Δθ)) :
    Filter.Tendsto q (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
      Filter.Tendsto (fun ν => M.S (q ν) - M.θH * q ν) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
      Filter.Tendsto (fun ν => ν / (1 - ν) * M.Δθ * q ν)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hev : ∀ᶠ ν : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < ν ∧ ν < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℝ))] with ν h1 h2 using ⟨h2, h1⟩
  have hspec : ∀ᶠ ν : ℝ in nhdsWithin 1 (Set.Iio 1),
      OutputMax (fun x => M.S x - (M.θH + ν / (1 - ν) * M.Δθ) * x) (q ν) := by
    filter_upwards [hev] with ν hν
    rw [hq ν hν.1 hν.2]; exact (M.withν ν hν.1 hν.2).qSB_spec
  have hc : Filter.Tendsto (fun ν : ℝ => M.θH + ν / (1 - ν) * M.Δθ) (nhdsWithin 1 (Set.Iio 1))
      Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ (odds_tendsto.atTop_mul_const M.Δθ_pos)
  have h1 := M.surplus.output_tendsto_zero hc hspec
  have hS : Filter.Tendsto (fun ν => M.S (q ν)) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h2 := M.surplus.cont 0 (Set.mem_Ici.2 le_rfl)
    rw [ContinuousWithinAt, M.surplus.zero] at h2
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [hspec] with ν hν using hν.1
  have h2 : Filter.Tendsto (fun ν => M.S (q ν) - M.θH * q ν) (nhdsWithin 1 (Set.Iio 1))
      (nhds 0) := by simpa using hS.sub (h1.const_mul M.θH)
  refine ⟨h1, h2, squeeze_zero' ?_ ?_ h2⟩
  · filter_upwards [hev, hspec] with ν hν hs
    exact mul_nonneg (mul_nonneg (div_nonneg hν.1.le (by linarith [hν.2])) M.Δθ_pos.le) hs.1
  · filter_upwards [hspec] with ν hs
    have := hs.2 0 le_rfl
    simp only [M.surplus.zero, mul_zero, sub_zero] at this
    linarith

/-- **p. 54 and footnote 11** (Laffont-Martimort). If `U0 + F > 0` and trade with the efficient type
is worthwhile, then for all `ν` close enough to one (2.32) holds strictly and shut-down of the
inefficient type is optimal, whether or not the Inada condition holds. -/
theorem footnote_2_11 {U0 F : ℝ} (hK : 0 < U0 + F)
    (hW : 0 ≤ M.S M.qL - M.θL * M.qL - (U0 + F)) :
    ∃ ν0 < 1, ∀ ν (h0 : 0 < ν) (h1 : ν < 1), ν0 < ν →
      M.S (M.withν ν h0 h1).qSB - M.θH * (M.withν ν h0 h1).qSB <
          ν / (1 - ν) * M.Δθ * (M.withν ν h0 h1).qSB + (U0 + F) ∧
        IsBest ((M.withν ν h0 h1).ExFeasible U0 F) (M.withν ν h0 h1).exPayoff
          ((M.withν ν h0 h1).exShut U0 F) := by
  have hl := footnote_2_11_limits (M := M)
    (q := fun ν => output M.S (M.θH + ν / (1 - ν) * M.Δθ)) (fun _ _ _ => rfl)
  have h3 := hl.2.1.eventually (gt_mem_nhds hK)
  obtain ⟨ν0, hν0, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1 h3
  refine ⟨ν0, hν0, fun ν h0 h1 hν => ?_⟩
  have h4 : M.S (M.withν ν h0 h1).qSB - M.θH * (M.withν ν h0 h1).qSB < U0 + F := hsub ⟨hν, h1⟩
  have h5 : 0 ≤ ν / (1 - ν) * M.Δθ * (M.withν ν h0 h1).qSB :=
    mul_nonneg (mul_nonneg (div_nonneg h0.le (by linarith)) M.Δθ_pos.le)
      (M.withν ν h0 h1).qSB_nonneg
  have h6 : M.S (M.withν ν h0 h1).qSB - M.θH * (M.withν ν h0 h1).qSB <
      ν / (1 - ν) * M.Δθ * (M.withν ν h0 h1).qSB + (U0 + F) := by linarith
  exact ⟨h6, ((M.withν ν h0 h1).equation_2_32 hK.le hW).1.2 h6.le⟩

end BasicModel

end Incentives.RentExtraction
