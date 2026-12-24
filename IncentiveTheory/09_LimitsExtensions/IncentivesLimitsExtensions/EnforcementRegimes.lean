/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.Enforcement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Limits to enforcement: regimes and the probability of enforcement (Section 9.3)

Laffont and Martimort, pp. 336-337.

* `EnforcementModel.claim_9_regime_sufficient`, `EnforcementModel.claim_9_regime_costly`: when the
  regime (9.28) gives the solution.
* `EnforcementModel.equation_9_31`: the corrected loss, `equation_9_31_printed_false`.
* `EnforcementModel.claim_9_probability`, `equation_9_29_printed_false`: what "sufficiently convex"
  has to mean.
* `quadraticEnforcement`, `sqrtEnforcement`: instances.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

namespace EnforcementModel

variable (E : EnforcementModel)

/-- **When the regime (9.28) gives the solution** (Laffont-Martimort, pp. 336-337): if `p` maximises
`pl/(1-p) - (1-ν) c(p)` and `pl/(1-p) ≤ ν Δθ q̄^SB`, the contract `enforced p` is optimal among all
feasible contracts. -/
theorem claim_9_regime_sufficient {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1)
    (hmax : ∀ x, 0 ≤ x → x < 1 →
      E.relief x - (1 - E.base.ν) * E.c x ≤ E.relief p - (1 - E.base.ν) * E.c p)
    (h28 : E.relief p ≤ E.base.ν * E.base.Δθ * E.base.qSB) : E.Optimal (E.enforced p) := by
  refine ⟨E.enforced_feasible h0 h1, fun K hK => ?_⟩
  rw [E.enforced_payoff, E.enforcedValue_le.2 h28]
  have h2 := (E.enforced_bound hK).1
  have h3 := (E.enforcedValue_le (p := K.p)).1
  have h4 := hmax K.p hK.p_mem.1 hK.p_mem.2
  linarith

/-- **(9.31), corrected** (Laffont-Martimort, p. 337). The loss relative to full enforcement in the
regime (9.28) is `L^EP = L^SB + (1-ν) c(p) - pl/(1-p)`, and `L^EP < L^SB`. The draft prints the last
two terms with the opposite signs. -/
theorem equation_9_31 (hq : 0 < E.base.qH) {K : EnforcedContract} (h : E.Optimal K) :
    E.base.firstBestValue - E.payoff K < E.base.firstBestValue - E.selfValue ∧
      (E.base.ν * E.base.Δθ * K.qi > E.relief K.p →
        E.base.firstBestValue - E.payoff K = (E.base.firstBestValue - E.selfValue) +
          (1 - E.base.ν) * E.c K.p - E.relief K.p) := by
  refine ⟨by linarith [(E.optimal_properties hq h).2.2.2.2.2.1], fun h28 => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h1⟩ := E.equation_9_28_30 hq h h28
  rw [h1, E.selfValue_eq]
  ring

/-- **(9.31) as printed is false** (Laffont-Martimort, p. 337) at every optimal contract in the
regime (9.28): the printed right-hand side is not the loss, and it exceeds `L^SB`. -/
theorem equation_9_31_printed_false (hq : 0 < E.base.qH) {K : EnforcedContract} (h : E.Optimal K)
    (h28 : E.base.ν * E.base.Δθ * K.qi > E.relief K.p) :
    E.base.firstBestValue - E.payoff K ≠ (E.base.firstBestValue - E.selfValue) -
        (1 - E.base.ν) * E.c K.p + E.relief K.p ∧
      E.base.firstBestValue - E.selfValue < (E.base.firstBestValue - E.selfValue) -
        (1 - E.base.ν) * E.c K.p + E.relief K.p := by
  obtain ⟨h1, h2⟩ := E.equation_9_31 hq h
  have h3 := h2 h28
  exact ⟨by linarith, by linarith⟩

/-- The same model with the cost of enforcement multiplied by `k > 0`. -/
def scaleCost (k : ℝ) (hk : 0 < k) : EnforcementModel :=
  { E with
    c := fun p => k * E.c p
    c' := fun p => k * E.c' p
    cost :=
      { zero := by simp [E.cost.zero]
        cont := continuousOn_const.mul E.cost.cont
        deriv := fun p h0 h1 => (E.cost.deriv p h0 h1).const_mul k
        pos := fun p h0 h1 => mul_pos hk (E.cost.pos p h0 h1)
        convex := fun x hx y hy hxy => mul_lt_mul_of_pos_left (E.cost.convex hx hy hxy) hk
        inadaZero := by simpa using E.cost.inadaZero.const_mul k
        inadaOne := E.cost.inadaOne.const_mul_atTop hk } }

/-- **The regime (9.28) occurs when enforcement is costly enough** (Laffont-Martimort, pp. 336-337):
if `q̄^SB > 0`, then for every sufficiently large factor `k`, every optimal contract of the model
with the cost `k c` satisfies (9.28). -/
theorem claim_9_regime_costly (hqSB : 0 < E.base.qSB) : ∃ k0, 0 < k0 ∧ ∀ k (hk : 0 < k), k0 ≤ k →
    ∀ K, (E.scaleCost k hk).Optimal K →
      E.base.ν * E.base.Δθ * K.qi > (E.scaleCost k hk).relief K.p := by
  have hqH : 0 < E.base.qH := hqSB.trans_le E.base.claim_2_downward.1
  have hν' := E.base.one_sub_ν_pos
  set x1 := E.base.ν * E.base.Δθ * E.base.qSB with hx1
  have hx10 : 0 < x1 := mul_pos E.rate_pos hqSB
  have hd : 0 < E.l + x1 := add_pos E.l_pos hx10
  set p1 := x1 / (E.l + x1) with hp1
  have hp10 : 0 < p1 := div_pos hx10 hd
  have hp11 : p1 < 1 := (div_lt_one hd).2 (by linarith [E.l_pos])
  have hc1 : 0 < E.c p1 := by
    have := E.cost.strictMonoOn ⟨le_rfl, one_pos⟩ ⟨hp10.le, hp11⟩ hp10
    rwa [E.cost.zero] at this
  set L := E.base.firstBestValue - E.selfValue with hL
  have hL0 : 0 < L := E.equation_9_21.2.2 hqH
  refine ⟨L / ((1 - E.base.ν) * E.c p1), div_pos hL0 (mul_pos hν' hc1), fun k hk hk0 K hK => ?_⟩
  set F := E.scaleCost k hk with hF
  obtain ⟨h1, -, -, h2, -, h3, h4⟩ := F.optimal_properties hqH hK
  have hKp := hK.1.p_mem
  have h5 : K.p < p1 := by
    by_contra hc
    push Not at hc
    have h6 : E.c p1 ≤ E.c K.p := E.cost.strictMonoOn.monotoneOn ⟨hp10.le, hp11⟩ hKp hc
    have h7 := (F.enforcedValue_cap K.p).1
    have e1 : F.c K.p = k * E.c K.p := rfl
    have e2 : F.base.firstBestValue = E.base.firstBestValue := rfl
    have e3 : F.selfValue = E.selfValue := rfl
    have e4 : F.base.ν = E.base.ν := rfl
    rw [e1, e2, e4] at h7
    rw [h4, e3] at h3
    rw [div_le_iff₀ (mul_pos hν' hc1)] at hk0
    have h8 : k * ((1 - E.base.ν) * E.c p1) ≤ (1 - E.base.ν) * (k * E.c K.p) := by
      have := mul_le_mul_of_nonneg_left h6 (mul_pos hk hν').le
      linarith
    linarith
  have h6 : F.relief K.p < x1 := by
    have h1p : 0 < 1 - K.p := by linarith [hKp.2]
    have e : F.relief K.p = K.p * E.l / (1 - K.p) := rfl
    rw [e, div_lt_iff₀ h1p]
    rw [hp1, lt_div_iff₀ hd] at h5
    linarith
  refine h6.trans_le ?_
  have h7 : E.base.qSB ≤ K.qi := by
    rw [h2]; exact (F.bestOutput_mem _).1
  exact mul_le_mul_of_nonneg_left h7 E.rate_pos.le

/-- **What "sufficiently convex" has to mean** (Laffont-Martimort, p. 336). Suppose that
`(1 - p)² c'(p)` is strictly increasing on `(0, 1)` and unbounded. Then for every `l > 0` equation
(9.29) has exactly one solution `p^EP` in `(0, 1)`, it is the only maximiser of
`pl/(1-p) - (1-ν) c(p)` on `[0, 1)`, and it increases strictly with the assets `l`. -/
theorem claim_9_probability {c c' : ℝ → ℝ} (hc : EnforcementCost c c')
    (hconv : StrictMonoOn (fun p => (1 - p) ^ 2 * c' p) (Set.Ioo 0 1))
    (htop : ∀ B : ℝ, ∃ p, 0 < p ∧ p < 1 ∧ B < (1 - p) ^ 2 * c' p) {ν : ℝ} (hν : ν < 1) :
    ∃ P : ℝ → ℝ, (∀ l, 0 < l → (0 < P l ∧ P l < 1) ∧
        l / ((1 - ν) * (1 - P l) ^ 2) = c' (P l) ∧
        (∀ p, 0 < p → p < 1 → l / ((1 - ν) * (1 - p) ^ 2) = c' p → p = P l) ∧
        ∀ p, 0 ≤ p → p < 1 → p ≠ P l →
          p * l / (1 - p) - (1 - ν) * c p < P l * l / (1 - P l) - (1 - ν) * c (P l)) ∧
      StrictMonoOn P (Set.Ioi 0) := by
  have hν' : 0 < 1 - ν := by linarith
  have hiff : ∀ l p, 0 < p → p < 1 →
      (l / ((1 - ν) * (1 - p) ^ 2) = c' p ↔ (1 - p) ^ 2 * c' p = l / (1 - ν)) := by
    intro l p _ h1
    have h1p : 0 < 1 - p := by linarith
    have h2 : (0 : ℝ) < (1 - p) ^ 2 := by positivity
    rw [div_eq_iff (by positivity), eq_div_iff hν'.ne']
    constructor <;> intro h <;> linarith
  have hd : ∀ l p, 0 < p → p < 1 → HasDerivAt (fun p => p * l / (1 - p) - (1 - ν) * c p)
      (l / (1 - p) ^ 2 - (1 - ν) * c' p) p := by
    intro l p h0 h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    have e1 : HasDerivAt (fun p : ℝ => p * l) l p := by
      simpa using (hasDerivAt_id p).mul_const l
    have e2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    refine ((e1.div e2 h1p).sub ((hc.deriv p h0 h1).const_mul (1 - ν))).congr_deriv ?_
    congr 2
    ring
  have hsign : ∀ l p, 0 < p → p < 1 → l / (1 - p) ^ 2 - (1 - ν) * c' p =
      (1 - ν) / (1 - p) ^ 2 * (l / (1 - ν) - (1 - p) ^ 2 * c' p) := by
    intro l p _ h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    field_simp
  have hex : ∀ l, 0 < l → ∃ p, 0 < p ∧ p < 1 ∧ (1 - p) ^ 2 * c' p = l / (1 - ν) := by
    intro l hl
    obtain ⟨b, hb0, hb1, hb⟩ := htop (l / (1 - ν))
    have h1 := hc.inadaZero.eventually (gt_mem_nhds (div_pos hl hν'))
    obtain ⟨a, ha1, ha2⟩ := (h1.and (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb0)
      fun _ h => h)).exists
    have ha3 : (1 - a) ^ 2 * c' a < l / (1 - ν) := by
      have h2 := hc.pos a ha2.1 (ha2.2.trans hb1)
      have h3 : (1 - a) ^ 2 ≤ 1 := by nlinarith [ha2.1, ha2.2]
      nlinarith
    have hsub : ∀ x ∈ Set.Icc a b, 0 < x ∧ x < 1 := fun x hx =>
      ⟨ha2.1.trans_le hx.1, hx.2.trans_lt hb1⟩
    have hda := fun x (hx : x ∈ Set.Icc a b) =>
      (hd l x (hsub x hx).1 (hsub x hx).2).hasDerivWithinAt (s := Set.Icc a b)
    have hpa : 0 < l / (1 - a) ^ 2 - (1 - ν) * c' a := by
      rw [hsign l a ha2.1 (ha2.2.trans hb1)]
      have : 0 < 1 - a := by linarith [ha2.2]
      exact mul_pos (by positivity) (by linarith)
    have hpb : l / (1 - b) ^ 2 - (1 - ν) * c' b < 0 := by
      rw [hsign l b hb0 hb1]
      have : 0 < 1 - b := by linarith
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    obtain ⟨p, hp, hp0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt ha2.2.le hda hpa hpb
    have hp' := hsub p ⟨hp.1.le, hp.2.le⟩
    refine ⟨p, hp'.1, hp'.2, ?_⟩
    have hp0' := (hsign l p hp'.1 hp'.2).symm.trans hp0
    have h1p : 0 < 1 - p := by linarith [hp'.2]
    have h2 : (1 - ν) / (1 - p) ^ 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 hp0').resolve_left h2]
  classical
  refine ⟨fun l => if h : 0 < l then (hex l h).choose else 0, fun l hl => ?_, ?_⟩
  · simp only [hl, ↓reduceDIte]
    obtain ⟨h0, h1, h2⟩ := (hex l hl).choose_spec
    set p0 := (hex l hl).choose
    refine ⟨⟨h0, h1⟩, (hiff l p0 h0 h1).2 h2, fun p hp0 hp1 hp => ?_, fun p hp0 hp1 hne => ?_⟩
    · exact hconv.injOn ⟨hp0, hp1⟩ ⟨h0, h1⟩ (((hiff l p hp0 hp1).1 hp).trans h2.symm)
    · have hcont : ContinuousOn (fun p => p * l / (1 - p) - (1 - ν) * c p) (Set.Ico 0 1) :=
        ((continuousOn_id.mul continuousOn_const).div (continuousOn_const.sub continuousOn_id)
          fun x hx h => by
        have h' : 1 - x = 0 := h
        linarith [hx.2]).sub
            (continuousOn_const.mul hc.cont)
      rcases lt_or_gt_of_ne hne with h3 | h3
      · refine strictMonoOn_of_deriv_pos (convex_Icc p p0)
          (hcont.mono fun x hx => ⟨hp0.trans hx.1, hx.2.trans_lt h1⟩) (fun x hx => ?_)
          (Set.left_mem_Icc.2 h3.le) (Set.right_mem_Icc.2 h3.le) h3
        rw [interior_Icc] at hx
        have hx0 := hp0.trans_lt hx.1
        have hx1 := hx.2.trans h1
        have : 0 < 1 - x := by linarith
        rw [(hd l x hx0 hx1).deriv, hsign l x hx0 hx1, ← h2]
        exact mul_pos (by positivity) (sub_pos.2 (hconv ⟨hx0, hx1⟩ ⟨h0, h1⟩ hx.2))
      · refine strictAntiOn_of_deriv_neg (convex_Icc p0 p)
          (hcont.mono fun x hx => ⟨h0.le.trans hx.1, hx.2.trans_lt hp1⟩) (fun x hx => ?_)
          (Set.left_mem_Icc.2 h3.le) (Set.right_mem_Icc.2 h3.le) h3
        rw [interior_Icc] at hx
        have hx0 := h0.trans hx.1
        have hx1 := hx.2.trans hp1
        have : 0 < 1 - x := by linarith
        rw [(hd l x hx0 hx1).deriv, hsign l x hx0 hx1, ← h2]
        exact mul_neg_of_pos_of_neg (by positivity)
          (sub_neg.2 (hconv ⟨h0, h1⟩ ⟨hx0, hx1⟩ hx.1))
  · intro l hl m hm hlm
    have hl' : 0 < l := hl
    have hm' : 0 < m := hm
    simp only [hl', hm', ↓reduceDIte]
    obtain ⟨a0, a1, a2⟩ := (hex l hl').choose_spec
    obtain ⟨b0, b1, b2⟩ := (hex m hm').choose_spec
    refine (hconv.lt_iff_lt ⟨a0, a1⟩ ⟨b0, b1⟩).1 ?_
    rw [a2, b2]
    exact div_lt_div_of_pos_right hlm hν'

end EnforcementModel

/-- An instance: `c(p) = p² / (1 - p)²`. It is sufficiently convex: `(1 - p)² c'(p) = 2p / (1 - p)`.
-/
theorem quadraticEnforcement :
    EnforcementCost (fun p => p ^ 2 / (1 - p) ^ 2) (fun p => 2 * p / (1 - p) ^ 3) ∧
      StrictMonoOn (fun p : ℝ => (1 - p) ^ 2 * (2 * p / (1 - p) ^ 3)) (Set.Ioo 0 1) ∧
      ∀ B : ℝ, ∃ p, 0 < p ∧ p < 1 ∧ B < (1 - p) ^ 2 * (2 * p / (1 - p) ^ 3) := by
  have e : ∀ p : ℝ, p < 1 → (1 - p) ^ 2 * (2 * p / (1 - p) ^ 3) = 2 * p / (1 - p) := by
    intro p hp
    have : (1 : ℝ) - p ≠ 0 := by linarith
    field_simp
  refine ⟨⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    positivity
  · intro p _ h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    have e1 : HasDerivAt (fun p : ℝ => p ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    have e2 : HasDerivAt (fun p : ℝ => (1 - p) ^ 2) (-(2 * (1 - p))) p := by
      refine (((hasDerivAt_id p).const_sub 1).pow 2).congr_deriv ?_
      simp only [id]; ring
    refine (e1.div e2 (by positivity)).congr_deriv ?_
    field_simp
    ring
  · intro p h0 h1
    have : 0 < 1 - p := by linarith
    positivity
  · intro x hx y hy hxy
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    refine div_lt_div₀ (by linarith) ?_ (by linarith [hy.1]) (by positivity)
    exact pow_le_pow_left₀ hy1.le (by linarith) 3
  · have h1 : ContinuousAt (fun p : ℝ => 2 * p / (1 - p) ^ 3) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h2 := h1.tendsto
    simp only [mul_zero, sub_zero, one_pow, div_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : Filter.Tendsto (fun p : ℝ => (1 - p) ^ 3) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun p : ℝ => (1 - p) ^ 3) 1 := by fun_prop
        have h2 := this.tendsto
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        have : 0 < 1 - p := by linarith [Set.mem_Iio.1 hp]
        exact Set.mem_Ioi.2 (by positivity)
    have h3 : Filter.Tendsto (fun p : ℝ => 2 * p) (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * 1)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    simp only [div_eq_mul_inv]
    exact Filter.Tendsto.pos_mul_atTop (by norm_num) h3 (tendsto_inv_nhdsGT_zero.comp h1)
  · intro x hx y hy hxy
    simp only
    rw [e x hx.2, e y hy.2]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  · intro B
    set m := |B| + 1 with hm
    have hm0 : 0 < m := by positivity
    refine ⟨m / (m + 1), by positivity, (div_lt_one (by linarith)).2 (by linarith), ?_⟩
    rw [e _ ((div_lt_one (by linarith)).2 (by linarith))]
    have e2 : 2 * (m / (m + 1)) / (1 - m / (m + 1)) = 2 * m := by field_simp; ring
    rw [e2]
    linarith [le_abs_self B, abs_nonneg B]

/-- **(9.29) under the printed assumptions alone** (Laffont-Martimort, pp. 335-336). The cost
`c(p) = - ln(1 - p) - p` satisfies all assumptions of p. 335, with `c'(p) = p/(1 - p)`; but
`(1 - p)² c'(p) = p (1 - p)`, so (9.29) has no solution when `l/(1-ν) > 1/4`, and two solutions when
`l/(1-ν) = 3/16`. The qualification "sufficiently convex" cannot be omitted. -/
theorem equation_9_29_printed_false :
    EnforcementCost (fun p => -Real.log (1 - p) - p) (fun p => p / (1 - p)) ∧
      (∀ l ν : ℝ, ν < 1 → 1 / 4 < l / (1 - ν) → ¬ ∃ p, 0 < p ∧ p < 1 ∧
        l / ((1 - ν) * (1 - p) ^ 2) = p / (1 - p)) ∧
      ∀ l ν : ℝ, ν < 1 → l / (1 - ν) = 3 / 16 →
        l / ((1 - ν) * (1 - 1 / 4) ^ 2) = 1 / 4 / (1 - 1 / 4) ∧
          l / ((1 - ν) * (1 - 3 / 4) ^ 2) = 3 / 4 / (1 - 3 / 4) := by
  refine ⟨⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ContinuousOn.sub (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun x hx => ?_))
      continuousOn_id
    linarith [hx.2]
  · intro p _ h1
    have h1p : (1 : ℝ) - p ≠ 0 := by linarith
    have e1 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    refine ((e1.log h1p).neg.sub (hasDerivAt_id p)).congr_deriv ?_
    field_simp
    ring
  · intro p h0 h1
    exact div_pos h0 (by linarith)
  · intro x hx y hy hxy
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    simp only
    rw [div_lt_div_iff₀ hx1 hy1]
    nlinarith
  · have h1 : ContinuousAt (fun p : ℝ => p / (1 - p)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h2 := h1.tendsto
    simp only [sub_zero, div_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : Filter.Tendsto (fun p : ℝ => 1 - p) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Filter.Tendsto (fun p : ℝ => 1 - p) (nhds 1) (nhds (1 - 1)) :=
          Continuous.tendsto (by fun_prop) 1
        rw [sub_self] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact Set.mem_Ioi.2 (by linarith [Set.mem_Iio.1 hp])
    have h3 : Filter.Tendsto (fun p : ℝ => p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    simp only [div_eq_mul_inv]
    exact Filter.Tendsto.pos_mul_atTop one_pos h3 (tendsto_inv_nhdsGT_zero.comp h1)
  · rintro l ν hν hl ⟨p, h0, h1, h⟩
    have hν' : 0 < 1 - ν := by linarith
    have h1p : 0 < 1 - p := by linarith
    rw [← div_div, div_eq_div_iff (by positivity) h1p.ne'] at h
    have h2 : l / (1 - ν) = p * (1 - p) := by
      have h3 : (1 - p) * (l / (1 - ν)) = (1 - p) * (p * (1 - p)) := by linarith
      exact mul_left_cancel₀ h1p.ne' h3
    nlinarith [sq_nonneg (p - 1 / 2)]
  · intro l ν _ h
    rw [← div_div, ← div_div, h]
    norm_num

/-- A concrete model: the example of Chapter 2 with the quadratic enforcement cost. -/
noncomputable def sqrtEnforcement (ν l : ℝ) (h0 : 0 < ν) (h1 : ν < 1) (hl : 0 < l) :
    EnforcementModel :=
  ⟨BasicModel.sqrtModel ν h0 h1, _, _, l, quadraticEnforcement.1, hl⟩

end Incentives.LimitsExtensions
