/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.Signals

/-!
# Permanent and correlated outputs under moral hazard

The moral hazard counterparts of permanent and of correlated types, from the introduction.

Laffont and Martimort, footnote 3 (pp. 290-291): the moral hazard counterpart of permanent types.
The agent chooses effort once; the output that results is repeated in every one of `N` periods. The
optimal contract is a static contract: the payments are the same in all periods, and they are those
of Chapter 4 for the disutility `ψ` and the reservation utility divided by the sum of the discount
factors, which is also the weight of the returns.

Page 291: with outputs correlated over time, the sufficient statistic theorem of Section 4.7.1
implies that the first output is used in the compensation of period 2
(`claim_8_correlated_outputs`). -/

namespace Incentives.FullCommitment

open Incentives.MoralHazard

/-- The technology of Chapter 4 with the disutility of effort divided by `D`. -/
noncomputable def perPeriod (B : Binary) {D : ℝ} (hD : 0 < D) : Binary :=
  ⟨B.p0, B.p1, B.psi / D, B.p0_nonneg, B.p0_lt_p1, B.p1_lt_one, div_pos B.psi_pos hD⟩

/-- Contracts in utility levels when one effort fixes the output of all `N` periods: the levels are
available, effort is better than no effort over the whole relationship, and the agent gets `U0`. -/
def PermanentFeasible (B : Binary) (U : Utility) (δ U0 : ℝ) {N : ℕ} (x : Fin N → Pair) : Prop :=
  (∀ t, (x t).InSet U.levels) ∧
    ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean B.p0 ≤
      ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean B.p1 - B.psi ∧
    U0 ≤ ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean B.p1 - B.psi

/-- **Footnote 3** (Laffont-Martimort, pp. 290-291). With one initial effort and a permanent output,
let `D = 1 + δ + ⋯ + δ^(N-1)`. The static second-best contract of Chapter 4 for the disutility `ψ/D`
and the reservation utility `U0/D`, paid in every period, is feasible and costs the least among
**all** contracts whose payments may change over time. The least discounted cost is `D` times the
static second-best cost, and the discounted returns are `D` times the static returns. -/
theorem footnote_8_3 (B : Binary) (U : Utility) {δ U0 : ℝ} (h0 : 0 < δ) {N : ℕ} {D : ℝ}
    (hD : 0 < D) (hDs : ∑ t : Fin N, δ ^ (t : ℕ) = D)
    (hb : ((perPeriod B hD).binding (U0 / D)).InSet U.levels) :
    PermanentFeasible B U δ U0 (fun _ : Fin N => (perPeriod B hD).binding (U0 / D)) ∧
      ∑ t : Fin N, δ ^ (t : ℕ) * (((perPeriod B hD).binding (U0 / D)).map U.h).mean B.p1 =
        D * (perPeriod B hD).secondBestCost U (U0 / D) ∧
      (∀ x : Fin N → Pair, PermanentFeasible B U δ U0 x →
        D * (perPeriod B hD).secondBestCost U (U0 / D) ≤
          ∑ t : Fin N, δ ^ (t : ℕ) * ((x t).map U.h).mean B.p1) ∧
      ∀ S : Pair, ∑ t : Fin N, δ ^ (t : ℕ) * S.mean B.p1 = D * S.mean B.p1 := by
  have hconst : ∀ a : ℝ, ∑ t : Fin N, δ ^ (t : ℕ) * a = D * a := fun a => by
    rw [← Finset.sum_mul, hDs]
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  set y := (perPeriod B hD).binding (U0 / D) with hy
  have m1 : y.mean B.p1 = B.psi / D + U0 / D := by
    simp only [hy, Binary.binding, perPeriod, Pair.mean]; ring
  have m0 : y.mean B.p1 - y.mean B.p0 = B.psi / D := by
    rw [Pair.mean_sub_mean]
    simp only [hy, Binary.binding, perPeriod, Binary.dp]
    have : B.p1 - B.p0 ≠ 0 := hd.ne'
    field_simp
    ring
  have e1 : D * (B.psi / D) = B.psi := mul_div_cancel₀ _ hD.ne'
  have e2 : D * (U0 / D) = U0 := mul_div_cancel₀ _ hD.ne'
  refine ⟨⟨fun _ => hb, ?_, ?_⟩, hconst _, fun x hx => ?_, fun S => hconst _⟩
  · rw [hconst, hconst]
    have : D * (y.mean B.p1 - y.mean B.p0) = B.psi := by rw [m0, e1]
    linarith
  · rw [hconst, m1, mul_add, e1, e2]; linarith
  · obtain ⟨h1, h2, h3⟩ := hx
    -- the average levels over time
    let w : Fin N → ℝ := fun t => δ ^ (t : ℕ) / D
    have hw0 : ∀ t ∈ Finset.univ, 0 ≤ w t := fun t _ => (div_pos (pow_pos h0 _) hD).le
    have hw1 : ∑ t, w t = 1 := by
      simp only [w, ← Finset.sum_div, hDs]; exact div_self hD.ne'
    let z : Pair := ⟨∑ t, w t * (x t).hi, ∑ t, w t * (x t).lo⟩
    have hzL : z.InSet U.levels :=
      ⟨U.levels_convex.sum_mem hw0 hw1 fun t _ => (h1 t).1,
        U.levels_convex.sum_mem hw0 hw1 fun t _ => (h1 t).2⟩
    have hzm : ∀ p, D * z.mean p = ∑ t : Fin N, δ ^ (t : ℕ) * (x t).mean p := by
      intro p
      simp only [z, w, Pair.mean, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp
    have hzf : z.mean (perPeriod B hD).p0 ≤ z.mean (perPeriod B hD).p1 - (perPeriod B hD).psi ∧
        U0 / D ≤ z.mean (perPeriod B hD).p1 - (perPeriod B hD).psi := by
      change z.mean B.p0 ≤ z.mean B.p1 - B.psi / D ∧ U0 / D ≤ z.mean B.p1 - B.psi / D
      constructor <;> refine le_of_mul_le_mul_left ?_ hD <;> rw [mul_sub, e1, hzm]
      · rw [hzm]; exact h2
      · rw [e2]; exact h3
    have hcheap := (Binary.binding_cheapest hb ⟨hzL, hzf.1, hzf.2⟩).1
    refine (mul_le_mul_of_nonneg_left hcheap hD.le).trans ?_
    have j1 := U.h_convex.map_sum_le hw0 hw1 fun t _ => (h1 t).1
    have j2 := U.h_convex.map_sum_le hw0 hw1 fun t _ => (h1 t).2
    simp only [smul_eq_mul] at j1 j2
    have k1 := mul_le_mul_of_nonneg_left j1 hp.le
    have k2 := mul_le_mul_of_nonneg_left j2 hq.le
    refine (mul_le_mul_of_nonneg_left (add_le_add k1 k2) hD.le).trans (le_of_eq ?_)
    simp only [w, Pair.mean, Pair.map, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp

/-- The outputs of the two periods `(q₂, q₁)` when effort matters in period 2: the first output is
high with probability `m`, and the second one is then high with probability `f0 q₁` without effort
and `f1 q₁` with effort. The outputs are correlated when these depend on `q₁`. -/
def correlatedOutputs (m : ℝ) (f0 f1 : Bool → ℝ) (hm : 0 ≤ m ∧ m ≤ 1)
    (h0 : ∀ s, 0 ≤ f0 s ∧ f0 s ≤ 1) (h1 : ∀ s, 0 ≤ f1 s ∧ f1 s ≤ 1) :
    InfoStructure (Bool × Bool) where
  p0 := fun y => (if y.2 then m else 1 - m) * (if y.1 then f0 y.2 else 1 - f0 y.2)
  p1 := fun y => (if y.2 then m else 1 - m) * (if y.1 then f1 y.2 else 1 - f1 y.2)
  p0_nonneg := fun y => by
    have a := sub_nonneg.2 hm.2
    have b := sub_nonneg.2 (h0 y.2).2
    refine mul_nonneg ?_ ?_ <;> split_ifs <;>
      first | exact hm.1 | exact a | exact (h0 _).1 | exact b
  p1_nonneg := fun y => by
    have a := sub_nonneg.2 hm.2
    have b := sub_nonneg.2 (h1 y.2).2
    refine mul_nonneg ?_ ?_ <;> split_ifs <;>
      first | exact hm.1 | exact a | exact (h1 _).1 | exact b
  p0_sum := by simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]; ring
  p1_sum := by simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]; ring

/-- **Correlated outputs** (Laffont-Martimort, p. 291): "a simple corollary of the Sufficient
Statistics Theorem of Section 4.7.1 that the current performances should be used in future
compensations". Consider the least-cost contract that induces the effort of period 2, planned at the
start, with payments that may depend on both outputs. At an interior optimum the payment of period 2
ignores the first output if and only if the second output is independent of the first one, with and
without effort. -/
theorem claim_8_correlated_outputs {U : Utility} (hU : U.RiskAverse) {du : ℝ → ℝ}
    (hdu : U.HasMarginal du) {m : ℝ} {f0 f1 : Bool → ℝ} (hm : 0 < m ∧ m < 1)
    (h0 : ∀ s, 0 ≤ f0 s) (h01 : ∀ s, f0 s < f1 s) (h1 : ∀ s, f1 s < 1) {U0 psi : ℝ}
    (hpsi : 0 < psi) {t : Bool × Bool → ℝ}
    (ht : (correlatedOutputs m f0 f1 ⟨hm.1.le, hm.2.le⟩
      (fun s => ⟨h0 s, ((h01 s).trans (h1 s)).le⟩)
      (fun s => ⟨(h0 s).trans (h01 s).le, (h1 s).le⟩)).IsCostMin U U0 psi t)
    (hint : ∀ y, U.u (t y) ∈ interior U.levels) :
    (∀ q s s', t (q, s) = t (q, s')) ↔ f0 true = f0 false ∧ f1 true = f1 false := by
  have hf1 : ∀ s, 0 < f1 s := fun s => (h0 s).trans_lt (h01 s)
  have hq : ∀ s, 0 < 1 - f1 s := fun s => sub_pos.2 (h1 s)
  have hm' := sub_pos.2 hm.2
  set Q := correlatedOutputs m f0 f1 ⟨hm.1.le, hm.2.le⟩
      (fun s => ⟨h0 s, ((h01 s).trans (h1 s)).le⟩)
      (fun s => ⟨(h0 s).trans (h01 s).le, (h1 s).le⟩) with hQ
  have hp : ∀ y, 0 < Q.p1 y := by
    rintro ⟨_ | _, _ | _⟩ <;> simp only [hQ, correlatedOutputs, ↓reduceIte, Bool.false_eq_true]
    · exact mul_pos hm' (hq _)
    · exact mul_pos hm.1 (hq _)
    · exact mul_pos hm' (hf1 _)
    · exact mul_pos hm.1 (hf1 _)
  have key := InfoStructure.proposition_4_7_iff hU hdu hp hpsi ht hint
  have l1 : ∀ s, Q.lr (true, s) = 1 - f0 s / f1 s := by
    intro s
    have := (hf1 s).ne'
    have := hm.1.ne'
    cases s <;> simp only [InfoStructure.lr, hQ, correlatedOutputs, ↓reduceIte,
      Bool.false_eq_true] <;> field_simp
  have l2 : ∀ s, Q.lr (false, s) = 1 - (1 - f0 s) / (1 - f1 s) := by
    intro s
    have := (hq s).ne'
    have := hm.1.ne'
    cases s <;> simp only [InfoStructure.lr, hQ, correlatedOutputs, ↓reduceIte,
      Bool.false_eq_true] <;> field_simp
  constructor
  · intro h
    have a1 := (key true).1 (h true) true false
    have a2 := (key false).1 (h false) true false
    rw [l1, l1, sub_right_inj, div_eq_div_iff (hf1 _).ne' (hf1 _).ne'] at a1
    rw [l2, l2, sub_right_inj, div_eq_div_iff (hq _).ne' (hq _).ne'] at a2
    -- `a1`: f0 T f1 F = f0 F f1 T; `a2`: the same for the complements
    have e1 : f0 true - f0 false = f1 true - f1 false := by linarith
    have e2 : (f1 true - f1 false) * (f1 false - f0 false) = 0 := by
      have : f0 true = f1 true - f1 false + f0 false := by linarith
      rw [this] at a1; linarith
    have e3 := (mul_eq_zero.1 e2).resolve_right (sub_pos.2 (h01 false)).ne'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e0, e1⟩ q
    refine (key q).2 fun s s' => ?_
    have f : ∀ s, f0 s = f0 false ∧ f1 s = f1 false := fun s => by
      cases s
      · exact ⟨rfl, rfl⟩
      · exact ⟨e0, e1⟩
    cases q
    · rw [l2, l2, (f s).1, (f s).2, (f s').1, (f s').2]
    · rw [l1, l1, (f s).1, (f s).2, (f s').1, (f s').2]

end Incentives.FullCommitment
