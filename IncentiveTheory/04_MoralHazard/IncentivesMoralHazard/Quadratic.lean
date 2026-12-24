/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.RiskAversion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The quadratic example and the agency cost

Laffont and Martimort, pp. 162-163: `h(u) = u + r u² / 2`, that is
`u(x) = (-1 + √(1 + 2 r x)) / r`.

* `quadUtility`: `h` increases only on `u ≥ -1 / r`, the range of `u` on `x ≥ -1 / (2 r)`; the
  example is a utility with a lowest level. Hence (4.37) needs `π₀ ψ / Δπ ≤ 1 / r`
  (`equation_4_37`); otherwise `equation_4_37_outside_range` gives the true, larger, cost.
* `equation_4_38`, `equation_4_39`, `claim_4_agency_cost_monotone`: the agency cost and its
  comparative statics.
* `claim_4_eta_printed_false`: the agency cost is not an increasing function of the book's index
  `η = π₁ (1 - π₁) / Δπ`; the right index is `π₁ (1 - π₁) / (Δπ)²`.
* `claim_4_variance`, `footnote_4_6`.
-/

namespace Incentives.MoralHazard

/-- **The quadratic specification** (p. 162): `h(v) = v + r v² / 2` on `v ≥ -1/r` and
`u(x) = (-1 + √(1 + 2 r x)) / r` on `x ≥ -1/(2r)`, with `r > 0`. -/
noncomputable def quadUtility (r : ℝ) (hr : 0 < r) : Utility where
  transfers := Set.Ici (-(1 / (2 * r)))
  levels := Set.Ici (-(1 / r))
  u := fun x => (-1 + Real.sqrt (1 + 2 * r * x)) / r
  h := fun v => v + r * v ^ 2 / 2
  transfers_convex := convex_Ici _
  u_mem := fun x _ => by
    rw [Set.mem_Ici, neg_div' r 1, div_le_div_iff_of_pos_right hr]
    linarith [Real.sqrt_nonneg (1 + 2 * r * x)]
  h_mem := fun v _ => by
    have : v + r * v ^ 2 / 2 + 1 / (2 * r) = (r * v + 1) ^ 2 / (2 * r) := by field_simp; ring
    have h0 : 0 ≤ (r * v + 1) ^ 2 / (2 * r) := by positivity
    rw [Set.mem_Ici]; linarith
  h_u := fun x hx => by
    have h0 : 0 ≤ 1 + 2 * r * x := by
      have := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hx) (by linarith : 0 ≤ 2 * r)
      rw [mul_neg, mul_one_div_cancel (by positivity : 2 * r ≠ 0)] at this
      linarith
    have hs := Real.sq_sqrt h0
    set s := Real.sqrt (1 + 2 * r * x)
    field_simp
    linear_combination hs
  u_h := fun v hv => by
    have h0 : 0 ≤ 1 + r * v := by
      have := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hv) hr.le
      rw [mul_neg, mul_one_div_cancel hr.ne'] at this
      linarith
    rw [show 1 + 2 * r * (v + r * v ^ 2 / 2) = (1 + r * v) ^ 2 by ring, Real.sqrt_sq h0]
    field_simp; ring
  h_strictMono := fun v hv w hw hvw => by
    have h1 := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hv) hr.le
    rw [mul_neg, mul_one_div_cancel hr.ne'] at h1
    have h2 := mul_lt_mul_of_pos_left hvw hr
    have h3 : 0 < (w - v) * (1 + r * (v + w) / 2) :=
      mul_pos (sub_pos.2 hvw) (by linarith)
    simp only; nlinarith
  h_convex := ⟨convex_Ici _, fun v _ w _ a b ha hb hab => by
    have hb' : b = 1 - a := by linarith
    subst hb'
    have h0 : 0 ≤ r / 2 * (a * (1 - a)) * (v - w) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (mul_nonneg ha hb)) (sq_nonneg _)
    simp only [smul_eq_mul]; nlinarith⟩

theorem quadUtility_riskAverse {r : ℝ} (hr : 0 < r) : (quadUtility r hr).RiskAverse := by
  refine ⟨convex_Ici _, fun v _ w _ hvw a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have h0 : 0 < r / 2 * (a * (1 - a)) * (v - w) ^ 2 :=
    mul_pos (mul_pos (by linarith) (mul_pos ha hb)) (by have := sub_ne_zero.2 hvw; positivity)
  simp only [smul_eq_mul, quadUtility]; nlinarith

theorem quadUtility_normalized {r : ℝ} (hr : 0 < r) : (quadUtility r hr).Normalized := by
  refine ⟨?_, by simp [quadUtility]⟩
  have : 0 < 1 / (2 * r) := by positivity
  simp only [quadUtility, Set.mem_Ici]; linarith

theorem quadUtility_closed {r : ℝ} (hr : 0 < r) : (quadUtility r hr).ClosedSublevels :=
  Utility.closedSublevels_of_min (a := -(1 / (2 * r))) (Set.mem_Ici.2 le_rfl) (fun _ ht => ht)
    fun K => ⟨max K (-(1 / (2 * r))), Set.mem_Ici.2 (le_max_right _ _), le_max_left _ _⟩

/-- The marginal utility of the quadratic example is `1 / √(1 + 2 r x)`. -/
theorem quadUtility_marginal {r : ℝ} (hr : 0 < r) :
    (quadUtility r hr).HasMarginal fun x => 1 / Real.sqrt (1 + 2 * r * x) := by
  intro x hx
  have hx' : -(1 / (2 * r)) < x := by
    have : x ∈ interior (Set.Ici (-(1 / (2 * r)))) := hx
    rwa [interior_Ici] at this
  have h0 : 0 < 1 + 2 * r * x := by
    have := mul_lt_mul_of_pos_left hx' (by linarith : 0 < 2 * r)
    rw [mul_neg, mul_one_div_cancel (by positivity : 2 * r ≠ 0)] at this
    linarith
  refine ⟨?_, one_div_pos.2 (Real.sqrt_pos.2 h0)⟩
  have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * r * x) (2 * r) x := by
    simpa using ((hasDerivAt_id' x).const_mul (2 * r)).const_add 1
  have h2 := ((h1.sqrt h0.ne').const_add (-1)).div_const r
  refine h2.congr_deriv ?_
  field_simp

/-- **Footnote 6** (p. 162): `r` is the agent's degree of absolute risk aversion at zero:
`u'(0) = 1` and `u''(0) = -r`. -/
theorem footnote_4_6 {r : ℝ} (hr : 0 < r) :
    HasDerivAt (quadUtility r hr).u 1 0 ∧
      HasDerivAt (fun x => 1 / Real.sqrt (1 + 2 * r * x)) (-r) 0 := by
  constructor
  · have h0 : (0 : ℝ) ∈ interior (quadUtility r hr).transfers := by
      change (0 : ℝ) ∈ interior (Set.Ici (-(1 / (2 * r))))
      have : 0 < 1 / (2 * r) := by positivity
      rw [interior_Ici, Set.mem_Ioi]; linarith
    simpa using (quadUtility_marginal hr 0 h0).1
  · have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * r * x) (2 * r) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * r)).const_add 1
    have h2 := (h1.sqrt (by norm_num)).inv (by norm_num)
    simp only [one_div]
    refine h2.congr_deriv ?_
    norm_num

/-- The expected cost of a utility lottery with mean `m` and spread `d` in the quadratic example. -/
theorem quad_cost (r p m d : ℝ) :
    p * ((m + (1 - p) * d) + r * (m + (1 - p) * d) ^ 2 / 2) +
      (1 - p) * ((m - p * d) + r * (m - p * d) ^ 2 / 2) =
      m + r * m ^ 2 / 2 + r * (p * (1 - p) * d ^ 2) / 2 := by ring

/-- **(4.37)** (p. 162), with the condition it needs: if `π₀ ψ / Δπ ≤ 1 / r` the unique optimal
contract inducing effort costs `ψ + r ψ² / 2 + r ψ² π₁ (1 - π₁) / (2 (Δπ)²)`. -/
theorem equation_4_37 {r : ℝ} (hr : 0 < r) (B : Binary) (hrange : B.p0 / B.dp * B.psi ≤ 1 / r) :
    B.IsCostMin (quadUtility r hr) 0 (B.bindingContract (quadUtility r hr) 0) ∧
      B.secondBestCost (quadUtility r hr) 0 =
        B.psi + r * B.psi ^ 2 / 2 + r * B.psi ^ 2 * (B.p1 * (1 - B.p1)) / (2 * B.dp ^ 2) := by
  have hlo : -(1 / r) ≤ (B.binding 0).lo := by
    rw [(equation_4_12_4_13 B).1]; linarith
  constructor
  · exact Binary.binding_isCostMin ⟨Set.mem_Ici.2 (hlo.trans (B.binding_lt 0).le),
      Set.mem_Ici.2 hlo⟩
  · have hd := B.dp_pos.ne'
    simp only [Binary.secondBestCost, quadUtility]
    rw [zero_add, quad_cost]
    field_simp

/-- **(4.37) outside its range.** If `π₀ ψ / Δπ > 1 / r` the level (4.33) is below the lowest
utility level `-1/r`. The unique optimal contract then pays `-1/(2r)` after the low output, leaves
the agent a rent, and costs strictly more than the right side of (4.37). -/
theorem equation_4_37_outside_range {r : ℝ} (hr : 0 < r) (B : Binary)
    (hrange : 1 / r < B.p0 / B.dp * B.psi) {c : Pair}
    (hc : B.IsCostMin (quadUtility r hr) 0 c) :
    c.lo = -(1 / (2 * r)) ∧ 0 < (c.map (quadUtility r hr).u).mean B.p1 - B.psi ∧
      B.psi + r * B.psi ^ 2 / 2 + r * B.psi ^ 2 * (B.p1 * (1 - B.p1)) / (2 * B.dp ^ 2) <
        c.mean B.p1 := by
  have hl : -(1 / r) ∈ (quadUtility r hr).levels := Set.mem_Ici.2 le_rfl
  have hhi : -(1 / r) + B.psi / B.dp ∈ (quadUtility r hr).levels :=
    Set.mem_Ici.2 (by linarith [B.spread_pos])
  have hgt : (B.binding 0).lo < -(1 / r) := by
    rw [(equation_4_12_4_13 B).1]; linarith
  obtain ⟨-, h2, -, h4, h5⟩ :=
    Binary.proposition_4_4_bounded_utility hl (fun v hv => hv) hhi hgt
  have hcc := h2 c hc
  rw [← hcc] at h4 h5
  refine ⟨?_, h5, ?_⟩
  · rw [hcc]; simp only [quadUtility]; field_simp; norm_num
  · set d := B.psi / B.dp with hd
    have hdd : (B.p1 - B.p0) * d = B.psi := B.dp_mul_spread
    have hmgt : B.psi < -(1 / r) + B.p1 * d := by
      have : B.p0 / B.dp * B.psi = B.p0 * d := by rw [hd]; ring
      rw [this] at hrange; nlinarith
    have hcost : c.mean B.p1 = (-(1 / r) + B.p1 * d) + r * (-(1 / r) + B.p1 * d) ^ 2 / 2 +
        r * (B.p1 * (1 - B.p1) * d ^ 2) / 2 := by
      rw [← quad_cost, hcc]
      simp only [quadUtility, Pair.mean]
      ring
    have hform : B.psi + r * B.psi ^ 2 / 2 +
        r * B.psi ^ 2 * (B.p1 * (1 - B.p1)) / (2 * B.dp ^ 2) =
        B.psi + r * B.psi ^ 2 / 2 + r * (B.p1 * (1 - B.p1) * d ^ 2) / 2 := by
      have := B.dp_pos.ne'
      rw [hd]; field_simp
    rw [hcost, hform]
    have hpsi := B.psi_pos
    have hsq : B.psi ^ 2 < (-(1 / r) + B.p1 * d) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_left hsq hr
    linarith

/-- **(4.38)** (p. 162): the first-best cost is `ψ + r ψ² / 2`. -/
theorem equation_4_38 {r : ℝ} (hr : 0 < r) (B : Binary) :
    (B.Accepts (quadUtility r hr) 0 true (Pair.const (B.psi + r * B.psi ^ 2 / 2))) ∧
      ∀ c, B.Accepts (quadUtility r hr) 0 true c → B.psi + r * B.psi ^ 2 / 2 ≤ c.mean B.p1 := by
  have hm : 0 + B.psi ∈ (quadUtility r hr).levels := by
    have : 0 < 1 / r := by positivity
    exact Set.mem_Ici.2 (by linarith [B.psi_pos])
  obtain ⟨h1, h2, -⟩ := Binary.claim_4_first_best_contract (B := B) hm
  rw [zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- The agency cost (4.39) as a function of the parameters. -/
noncomputable def quadAgencyCost (r psi p1 dp : ℝ) : ℝ :=
  r * psi ^ 2 * (p1 * (1 - p1)) / (2 * dp ^ 2)

/-- **(4.39)** (p. 162): `AC = C^SB - C^FB = r ψ² π₁ (1 - π₁) / (2 (Δπ)²)`. -/
theorem equation_4_39 {r : ℝ} (hr : 0 < r) (B : Binary)
    (hrange : B.p0 / B.dp * B.psi ≤ 1 / r) :
    B.secondBestCost (quadUtility r hr) 0 - (quadUtility r hr).h B.psi =
      quadAgencyCost r B.psi B.p1 B.dp := by
  rw [(equation_4_37 hr B hrange).2]
  simp only [quadUtility, quadAgencyCost]; ring

/-- **Comparative statics of the agency cost** (pp. 162-163): it increases strictly with `r`, with
`ψ` and with the index `π₁ (1 - π₁) / (Δπ)²`, whatever the probabilities that generate it. -/
theorem claim_4_agency_cost_monotone {r r' psi psi' p1 p1' dp dp' : ℝ} (hr : 0 < r)
    (hpsi : 0 < psi) (hp : 0 < p1) (hp' : p1 < 1) (hdp : 0 < dp) :
    (r < r' → quadAgencyCost r psi p1 dp < quadAgencyCost r' psi p1 dp) ∧
    (psi < psi' → quadAgencyCost r psi p1 dp < quadAgencyCost r psi' p1 dp) ∧
    (p1 * (1 - p1) / dp ^ 2 < p1' * (1 - p1') / dp' ^ 2 ↔
      quadAgencyCost r psi p1 dp < quadAgencyCost r psi p1' dp') := by
  have hq : 0 < p1 * (1 - p1) := mul_pos hp (sub_pos.2 hp')
  have e : ∀ a b p d : ℝ, quadAgencyCost a b p d = a * b ^ 2 / 2 * (p * (1 - p) / d ^ 2) := by
    intro a b p d; unfold quadAgencyCost
    rw [div_mul_div_comm]
  have hK : 0 < p1 * (1 - p1) / dp ^ 2 := by positivity
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [e, e]
    have := mul_lt_mul_of_pos_right h (pow_pos hpsi 2)
    exact mul_lt_mul_of_pos_right (by linarith) hK
  · rw [e, e]
    have h2 : psi ^ 2 < psi' ^ 2 := pow_lt_pow_left₀ h hpsi.le two_ne_zero
    have := mul_lt_mul_of_pos_left h2 hr
    exact mul_lt_mul_of_pos_right (by linarith) hK
  · rw [e, e]
    exact (mul_lt_mul_iff_right₀ (by positivity)).symm

/-- **The index `η` as printed** (p. 162), `η = π₁ (1 - π₁) / Δπ`, does not order agency costs:
with `(π₀, π₁) = (1/4, 1/2)` it is larger than with `(1/100, 11/100)`, but the agency cost is
smaller, for all `r, ψ > 0`. -/
theorem claim_4_eta_printed_false {r psi : ℝ} (hr : 0 < r) (hpsi : 0 < psi) :
    (11 / 100 : ℝ) * (1 - 11 / 100) / (11 / 100 - 1 / 100) <
      (1 / 2 : ℝ) * (1 - 1 / 2) / (1 / 2 - 1 / 4) ∧
    quadAgencyCost r psi (1 / 2) (1 / 2 - 1 / 4) <
      quadAgencyCost r psi (11 / 100) (11 / 100 - 1 / 100) := by
  refine ⟨by norm_num, ?_⟩
  exact (claim_4_agency_cost_monotone (p1' := 11 / 100) (dp' := 11 / 100 - 1 / 100)
    (r' := r) (psi' := psi) hr hpsi (by norm_num) (by norm_num)
    (by norm_num)).2.2.1 (by norm_num)

/-- **The variance of measured performance** (p. 163) is `π₁ (1 - π₁) (Δq)²`; it is largest at
`π₁ = 1/2`, and only there when the outputs differ. With `Δπ` fixed the index of the agency cost is
largest at the same point; with `π₁` fixed it falls with `Δπ`. -/
theorem claim_4_variance (q : Pair) (hq : q.lo < q.hi) (p dp : ℝ) (hdp : 0 < dp) :
    (q.map fun x => x ^ 2).mean p - q.mean p ^ 2 = p * (1 - p) * (q.hi - q.lo) ^ 2 ∧
    p * (1 - p) * (q.hi - q.lo) ^ 2 ≤ 1 / 2 * (1 - 1 / 2) * (q.hi - q.lo) ^ 2 ∧
    (p * (1 - p) * (q.hi - q.lo) ^ 2 = 1 / 2 * (1 - 1 / 2) * (q.hi - q.lo) ^ 2 ↔ p = 1 / 2) ∧
    p * (1 - p) / dp ^ 2 ≤ 1 / 2 * (1 - 1 / 2) / dp ^ 2 ∧
    (0 < p → p < 1 → ∀ dp', dp < dp' → p * (1 - p) / dp' ^ 2 < p * (1 - p) / dp ^ 2) := by
  have h1 : p * (1 - p) ≤ 1 / 2 * (1 - 1 / 2) := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hD : 0 < (q.hi - q.lo) ^ 2 := pow_pos (sub_pos.2 hq) 2
  refine ⟨by simp only [Pair.mean, Pair.map]; ring, mul_le_mul_of_nonneg_right h1 hD.le,
    ⟨fun h => ?_, fun h => by rw [h]⟩, div_le_div_of_nonneg_right h1 (by positivity),
    fun h0 h2 dp' hdp' => ?_⟩
  · have h3 := mul_right_cancel₀ hD.ne' h
    have h4 : (p - 1 / 2) ^ 2 = 0 := by linear_combination -h3
    have := pow_eq_zero_iff two_ne_zero |>.1 h4
    linarith
  · exact div_lt_div_of_pos_left (mul_pos h0 (sub_pos.2 h2)) (pow_pos hdp 2)
      (pow_lt_pow_left₀ hdp' hdp.le two_ne_zero)

end Incentives.MoralHazard
