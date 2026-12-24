/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.TypeDependent
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Applications of type-dependent participation constraints

Laffont and Martimort, Section 3.4.2 (pp. 112-116).

* State dependent fixed costs: `equation_3_36`.
* Bypass: `bypassModel`, `claim_3_bypass_range`, `claim_3_bypass_no_countervailing`.
* Downsizing the public sector: `equation_3_44` (the change to full costs),
  `claim_3_downsizing_iff`, `claim_3_downsizing_exists`, `claim_3_downsizing_smaller`.
* International trade and protection: `equation_3_50`, `claim_3_trade_case_3`.

Corrections. The middle terms of (3.42) and (3.43) are misprinted, and `Δθ` in (3.46), (3.47) should
be the difference of the full costs; `equation_3_44` has the correct forms. On p. 115 the rent of
the worker with the high full cost depends on the employment probability `p` of the *other* worker,
not on `p̄`, and it is `p` that is increased. In the second case on p. 115 (the worker with the low
production cost has the higher full cost) the text says that `p̄` is decreased; since the roles of
the types are exchanged, `p̄` is increased, which agrees with the conclusion of the text that
downsizing decreases. -/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **State dependent fixed costs, (3.36), (3.37)** (Laffont-Martimort, p. 112). With fixed costs
`FL` and `FH` the participation constraints are `U_e ≥ FL`, `U_i ≥ FH`. A contract is optimal iff
the contract with both rents reduced by `FH` is optimal in the model of Section 3.4.1 with
`U0 = FL - FH`. So all five cases apply. -/
theorem equation_3_36 {M : OutsideModel} {FL FH : ℝ} {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost FL FH) K ↔
      M.prog.IsOptimal (exPost (FL - FH) 0) ⟨K.Ue - FH, K.qe, K.Ui - FH, K.qi⟩ := by
  have hf : ∀ K : RentContract ℝ, M.prog.Feasible (exPost FL FH) K ↔
      M.prog.Feasible (exPost (FL - FH) 0) ⟨K.Ue - FH, K.qe, K.Ui - FH, K.qi⟩ := by
    intro K
    unfold Program.Feasible Program.IC exPost
    simp only
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hp : ∀ K : RentContract ℝ, M.prog.payoff ⟨K.Ue - FH, K.qe, K.Ui - FH, K.qi⟩ =
      M.prog.payoff K + FH := fun K => by unfold Program.payoff; ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hf K).1 h1, fun K' hK' => ?_⟩
    have e : K' = ⟨(K'.Ue + FH) - FH, K'.qe, (K'.Ui + FH) - FH, K'.qi⟩ := by
      obtain ⟨a, b, c, d⟩ := K'; simp
    have h3 := h2 ⟨K'.Ue + FH, K'.qe, K'.Ui + FH, K'.qi⟩ ((hf _).2 (by simpa using hK'))
    have h4 := hp ⟨K'.Ue + FH, K'.qe, K'.Ui + FH, K'.qi⟩
    simp only at h4
    rw [← e] at h4
    rw [hp K, h4]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(hf K).2 h1, fun K' hK' => ?_⟩
    have := h2 _ ((hf K').1 hK')
    rw [hp, hp] at this
    linarith

/-- **Bypass** (Laffont-Martimort, p. 113). Consumers have utility `θ v(q) - t`, with taste `θ₁`
(the low value) or `θ₂ > θ₁`; the variable is `x = v(q)`, `g(x)` is the quantity that gives `v(q) =
x`, and the network's cost is `c q`. The consumer with the high taste has the role of the efficient
type: the network's profit from a consumer is `(-c g(x)) - (-θ) x - U`. `ν` is the probability of
the high taste. -/
def bypassModel (g g' : ℝ → ℝ) (hg : ConcaveFn (fun x => -g x) (fun x => -g' x)) (c θ₁ θ₂ ν : ℝ)
    (hc : 0 < c) (hθ : θ₁ < θ₂) (h0 : 0 < ν) (h1 : ν < 1) (ha : ∃ b, 0 < b ∧ θ₂ < c * g' b) :
    OutsideModel :=
  ⟨fun x => c * -g x, fun x => c * -g' x, -θ₂, -θ₁, ν, hg.const_mul hc, neg_lt_neg hθ, h0, h1,
    ha.imp fun b hb => ⟨hb.1, by linarith [hb.2]⟩⟩

/-- **(3.38), (3.39)** (Laffont-Martimort, p. 113). The bypass technology has fixed cost `s` and
marginal cost `d`; `x₁`, `x₂` are the choices of the two consumers when they use it. The difference
`U0` of their bypass utilities lies between `(θ₂ - θ₁) x₁` and `(θ₂ - θ₁) x₂`; the fixed cost
cancels. -/
theorem claim_3_bypass_range {g : ℝ → ℝ} {d s θ₁ θ₂ x₁ x₂ : ℝ}
    (h1 : OutputMax (fun x => θ₁ * x - s - d * g x) x₁)
    (h2 : OutputMax (fun x => θ₂ * x - s - d * g x) x₂) :
    (θ₂ - θ₁) * x₁ ≤ (θ₂ * x₂ - s - d * g x₂) - (θ₁ * x₁ - s - d * g x₁) ∧
      (θ₂ * x₂ - s - d * g x₂) - (θ₁ * x₁ - s - d * g x₁) ≤ (θ₂ - θ₁) * x₂ := by
  have a := h1.2 x₂ h2.1
  have b := h2.2 x₁ h1.1
  simp only at a b
  constructor <;> linarith

/-- **When bypass causes countervailing incentives** (Laffont-Martimort, p. 113). If the marginal
cost `d` of the bypass technology is at least the network's marginal cost `c`, then at every optimal
menu that serves both consumers, the consumer with the low taste gets only his bypass utility: there
are no countervailing incentives. They require a network that is less efficient at the margin. -/
theorem claim_3_bypass_no_countervailing {g g' : ℝ → ℝ}
    {hg : ConcaveFn (fun x => -g x) (fun x => -g' x)} {c d s θ₁ θ₂ ν : ℝ} {hc : 0 < c}
    {hθ : θ₁ < θ₂} {h0 : 0 < ν} {h1 : ν < 1} {ha : ∃ b, 0 < b ∧ θ₂ < c * g' b}
    (hm : StrictMonoOn g (Set.Ici 0)) (hcd : c ≤ d) {x₁ x₂ : ℝ}
    (hx₁ : OutputMax (fun x => θ₁ * x - s - d * g x) x₁)
    (hx₂ : OutputMax (fun x => θ₂ * x - s - d * g x) x₂) {K : RentContract ℝ}
    (hK : (bypassModel g g' hg c θ₁ θ₂ ν hc hθ h0 h1 ha).prog.IsOptimal
      (exPost (θ₂ * x₂ - s - d * g x₂) (θ₁ * x₁ - s - d * g x₁)) K) :
    K.Ui = θ₁ * x₁ - s - d * g x₁ := by
  set M := bypassModel g g' hg c θ₁ θ₂ ν hc hθ h0 h1 ha with hM
  set S₁ := θ₁ * x₁ - s - d * g x₁
  set S₂ := θ₂ * x₂ - s - d * g x₂
  have hr : S₂ - S₁ ≤ (θ₂ - θ₁) * x₂ := (claim_3_bypass_range hx₁ hx₂).2
  have hq := M.qL_spec
  have hle : x₂ ≤ M.qL := by
    have a1 : c * -g x₂ - -θ₂ * x₂ ≤ c * -g M.qL - -θ₂ * M.qL := hq.2 x₂ hx₂.1
    have a2 := hx₂.2 M.qL hq.1
    simp only at a2
    rcases hcd.lt_or_eq with h | h
    · by_contra hlt
      have a3 := hm hq.1 hx₂.1 (not_le.1 hlt)
      have a4 := mul_pos (sub_pos.2 h) (sub_pos.2 a3)
      nlinarith
    · subst h
      refine le_of_eq (conc_eq M.conc (c := M.cL) (q := x₂) ⟨hx₂.1, fun x hx => ?_⟩).symm
      have a3 := hx₂.2 x hx
      simp only at a3
      change c * -g x - -θ₂ * x ≤ c * -g x₂ - -θ₂ * x₂
      linarith
  have hD : M.Δ = θ₂ - θ₁ := by change -θ₁ - -θ₂ = _; ring
  have e : S₂ = S₁ + (S₂ - S₁) := by ring
  rw [e] at hK
  by_contra hne
  have hlt : S₁ < K.Ui := lt_of_le_of_ne hK.1.2.2.2 (Ne.symm hne)
  obtain ⟨h2, h3⟩ := (OutsideModel.claim_3_rent_positive_iff hK).1 hlt
  have h4 := mul_le_mul_of_nonneg_left (hle.trans (OutsideModel.qCI_spec h2).2.1) M.Δ_pos.le
  rw [hD] at h3 h4
  linarith

/-- Instance of the bypass model: `v(q) = √q`, so that `g(x) = x²`. -/
theorem claim_3_bypass_instance : ConcaveFn (fun x : ℝ => -x ^ 2) (fun x => -(2 * x)) ∧
    StrictMonoOn (fun x : ℝ => x ^ 2) (Set.Ici 0) ∧ ∃ b : ℝ, 0 < b ∧ 2 < 1 * (2 * b) := by
  refine ⟨⟨by fun_prop, fun q _ => ?_, fun x _ y _ h => by linarith⟩,
    fun x hx y _ h => pow_lt_pow_left₀ h hx two_ne_zero, 2, by norm_num, by norm_num⟩
  have := (hasDerivAt_pow 2 q).neg
  exact this.congr_deriv (by norm_num)

/-- **Downsizing: the change to full costs, (3.40)-(3.49)** (Laffont-Martimort, p. 114), with the
misprints of (3.42), (3.43), (3.46), (3.47) corrected. A worker with production cost `θL` has the
outside utility `v`, one with cost `θH` the outside utility `0`; `(tL, pL)`, `(tH, pH)` are
transfers and employment probabilities. With the full cost `f = θL + v` and the net rents `U = tL -
pL f`, `Uh = tH - pH θH`, the constraints are those of Section 3.4.1. -/
theorem equation_3_44 {θL θH v rL rH tL pL tH pH : ℝ} :
    (tL - pL * θL + (1 - pL) * v ≥ rL ↔ tL - pL * (θL + v) ≥ rL - v) ∧
    (tL - pL * θL + (1 - pL) * v ≥ tH - pH * θL + (1 - pH) * v ↔
      tL - pL * (θL + v) ≥ (tH - pH * θH) + pH * (θH - (θL + v))) ∧
    (tH - pH * θH ≥ tL - pL * θH ↔
      tH - pH * θH ≥ (tL - pL * (θL + v)) - pL * (θH - (θL + v))) ∧
    rL - v = rH + (rL - rH - v) := by
  refine ⟨?_, ?_, ?_, by ring⟩ <;> constructor <;> intro h <;> linarith

/-- **p. 114** (Laffont-Martimort). If the public firm's rents differ by the difference in
production costs, `rL - rH = θH - θL`, then `U0` is the difference of the full costs: the
reservation utility of the worker with the low full cost exceeds the other's by exactly `θH - (θL +
v)`. If this is negative, the same holds with the roles of the workers exchanged. -/
theorem claim_3_downsizing_reservation {θL θH v rL rH : ℝ} (h : rL - rH = θH - θL) :
    rL - v = rH + (θH - (θL + v)) ∧ rH = (rL - v) + ((θL + v) - θH) := by
  constructor <;> linarith

/-- Downsizing: contracts `(U₁, p₁)` for the worker with the low full cost `k₁` and `(U₂, p₂)` for
the worker with the high full cost `k₂`, in net rents; employment probabilities in `[0, 1]`;
reservation utilities `u + (k₂ - k₁)` and `u`. -/
def DownsizingFeasible (k₁ k₂ u : ℝ) (K : RentContract ℝ) : Prop :=
  ((0 ≤ K.qe ∧ K.qe ≤ 1) ∧ 0 ≤ K.qi ∧ K.qi ≤ 1) ∧
  (K.Ui + (k₂ - k₁) * K.qi ≤ K.Ue ∧ K.Ue - (k₂ - k₁) * K.qe ≤ K.Ui) ∧
  u + (k₂ - k₁) ≤ K.Ue ∧ u ≤ K.Ui

/-- The public firm's objective: the value `R` of total employment minus expected payments. -/
def downsizingPayoff (R : ℝ → ℝ) (k₁ k₂ ν : ℝ) (K : RentContract ℝ) : ℝ :=
  R (ν * K.qe + (1 - ν) * K.qi) - ν * (K.Ue + k₁ * K.qe) - (1 - ν) * (K.Ui + k₂ * K.qi)

/-- **Downsizing under complete information** (Laffont-Martimort, p. 115). If `ν p*` maximises
`R(n) - k₁ n` and `p* ≤ 1`, the first best employs a proportion `p*` of the workers with the low
full cost and none of the others. -/
theorem claim_3_downsizing_firstBest {R : ℝ → ℝ} {k₁ k₂ ν ps : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hk : k₁ < k₂) (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps)) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hne : (p₁, p₂) ≠ (ps, 0)) :
    R (ν * p₁ + (1 - ν) * p₂) - ν * (k₁ * p₁) - (1 - ν) * (k₂ * p₂) <
      R (ν * ps + (1 - ν) * 0) - ν * (k₁ * ps) - (1 - ν) * (k₂ * 0) := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hz : 0 ≤ ν * p₁ + (1 - ν) * p₂ := add_nonneg (mul_nonneg h0.le hp₁) (mul_nonneg hn.le hp₂)
  have a := hs.le hz
  rw [mul_zero, add_zero]
  rcases hp₂.lt_or_eq with h | h
  · have := mul_pos (mul_pos hn (sub_pos.2 hk)) h
    linarith
  · subst h
    have h2 : p₁ ≠ ps := fun h => hne (by rw [h])
    have h3 : ν * p₁ + (1 - ν) * 0 ≠ ν * ps := by
      rw [mul_zero, add_zero]; exact fun h => h2 (mul_left_cancel₀ h0.ne' h)
    have b := hs.2 _ hz h3
    simp only at b
    linarith

/-- **Downsizing under asymmetric information** (Laffont-Martimort, pp. 114-115 and Figure 3.10). A
contract is optimal among all incentive-feasible contracts iff no worker with the high full cost
is employed, the employment probability of the others maximises `R(ν p) - ν k₁ p + (1 - ν) Δ p` on
`[0, 1]`, and the rents are `u + Δ` for the worker with the low full cost and `u + Δ (1 - p)` for
the other, where `Δ = k₂ - k₁`: the inefficient type's incentive constraint always binds. -/
theorem claim_3_downsizing_iff {R R' : ℝ → ℝ} (hR : ConcaveFn R R') {k₁ k₂ u ν ps : ℝ} (h0 : 0 < ν)
    (h1 : ν < 1) (hk : k₁ < k₂) (hps : ps ≤ 1) (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps))
    {K : RentContract ℝ} :
    IsBest (DownsizingFeasible k₁ k₂ u) (downsizingPayoff R k₁ k₂ ν) K ↔
      K.qi = 0 ∧ (0 ≤ K.qe ∧ K.qe ≤ 1) ∧
      (∀ p, 0 ≤ p → p ≤ 1 → R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p ≤
        R (ν * K.qe) - ν * k₁ * K.qe + (1 - ν) * (k₂ - k₁) * K.qe) ∧
      K.Ue = u + (k₂ - k₁) ∧ K.Ui = u + (k₂ - k₁) * (1 - K.qe) := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < k₂ - k₁ := sub_pos.2 hk
  have hnD := mul_pos hn hD
  have cand : ∀ p, 0 ≤ p → p ≤ 1 →
      DownsizingFeasible k₁ k₂ u ⟨u + (k₂ - k₁), p, u + (k₂ - k₁) * (1 - p), 0⟩ ∧
      downsizingPayoff R k₁ k₂ ν ⟨u + (k₂ - k₁), p, u + (k₂ - k₁) * (1 - p), 0⟩ =
        R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p - (u + (k₂ - k₁)) := by
    intro p p0 p1
    have a := mul_nonneg hD.le p0
    have b := mul_nonneg hD.le (sub_nonneg.2 p1)
    refine ⟨⟨⟨⟨p0, p1⟩, le_rfl, zero_le_one⟩, ⟨?_, ?_⟩, le_rfl, ?_⟩, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp only; linarith
    · simp only [downsizingPayoff, mul_zero, add_zero]; ring
  have bound : ∀ K, DownsizingFeasible k₁ k₂ u K → ∃ p, 0 ≤ p ∧ p ≤ 1 ∧
      downsizingPayoff R k₁ k₂ ν K + ν * (K.Ue - (u + (k₂ - k₁))) +
        (1 - ν) * (K.Ui - (u + (k₂ - k₁) * (1 - K.qe))) + (1 - ν) * (k₂ - k₁) * K.qi ≤
        R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p - (u + (k₂ - k₁)) := by
    rintro ⟨U1, p1, U2, p2⟩ ⟨⟨⟨a1, a2⟩, a3, a4⟩, -, -, -⟩
    simp only at a1 a2 a3 a4 ⊢
    have n0 : 0 ≤ ν * p1 + (1 - ν) * p2 := add_nonneg (mul_nonneg h0.le a1) (mul_nonneg hn.le a3)
    rcases le_or_gt (ν * p1 + (1 - ν) * p2) ν with hle | hgt
    · refine ⟨(ν * p1 + (1 - ν) * p2) / ν, div_nonneg n0 h0.le, (div_le_one h0).2 hle, ?_⟩
      have e : ν * ((ν * p1 + (1 - ν) * p2) / ν) = ν * p1 + (1 - ν) * p2 := by field_simp
      have e2 : p1 ≤ (ν * p1 + (1 - ν) * p2) / ν := by
        rw [le_div_iff₀ h0]; linarith [mul_nonneg hn.le a3]
      have e3 := mul_le_mul_of_nonneg_left e2 hnD.le
      have e4 : ν * k₁ * ((ν * p1 + (1 - ν) * p2) / ν) = k₁ * (ν * p1 + (1 - ν) * p2) := by
        field_simp
      rw [e, e4]
      simp only [downsizingPayoff]
      linarith
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      have c1 : R (ν * p1 + (1 - ν) * p2) - k₁ * (ν * p1 + (1 - ν) * p2) ≤ R ν - k₁ * ν := by
        have hc := (hR.sub_linear k₁).strictConcaveOn.concaveOn
        have h3 : ν * ps ≤ ν := by linarith [mul_le_mul_of_nonneg_left hps h0.le]
        have h4 := hc.min_le_of_mem_Icc (x := ν * ps) (y := ν * p1 + (1 - ν) * p2) (z := ν)
          hs.1 n0 ⟨h3, hgt.le⟩
        rwa [min_eq_right (hs.le n0)] at h4
      have c2 := mul_le_mul_of_nonneg_left a2 hnD.le
      simp only [downsizingPayoff]
      rw [mul_one]
      linarith
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨p, p0, p1, hp⟩ := bound K hf
    have h2 := hmax _ (cand p p0 p1).1
    rw [(cand p p0 p1).2] at h2
    obtain ⟨⟨a1, a2, a3⟩, ⟨-, a4⟩, a5, -⟩ := id hf
    have b1 := mul_nonneg h0.le (sub_nonneg.2 a5)
    have b0 : u + (k₂ - k₁) * (1 - K.qe) ≤ K.Ui := by linarith
    have b2 := mul_nonneg hn.le (sub_nonneg.2 b0)
    have b3 := mul_nonneg hnD.le a2
    have c1 := (mul_eq_zero.1 (show ν * (K.Ue - (u + (k₂ - k₁))) =
      0 by linarith)).resolve_left h0.ne'
    have c2 := (mul_eq_zero.1 (show (1 - ν) * (K.Ui - (u + (k₂ - k₁) * (1 - K.qe))) = 0 by
      linarith)).resolve_left hn.ne'
    have c3 := (mul_eq_zero.1 (show (1 - ν) * (k₂ - k₁) * K.qi =
      0 by linarith)).resolve_left hnD.ne'
    refine ⟨c3, a1, fun x x0 x1 => ?_, sub_eq_zero.1 c1, sub_eq_zero.1 c2⟩
    have h3 := hmax _ (cand x x0 x1).1
    rw [(cand x x0 x1).2] at h3
    have e : K = ⟨u + (k₂ - k₁), K.qe, u + (k₂ - k₁) * (1 - K.qe), 0⟩ := by
      obtain ⟨a, b, c, d⟩ := K
      simp only at c1 c2 c3
      simp only [RentContract.mk.injEq, true_and]
      exact ⟨sub_eq_zero.1 c1, sub_eq_zero.1 c2, c3⟩
    rw [e, (cand K.qe a1.1 a1.2).2] at h3
    linarith
  · rintro ⟨a1, a2, a3, a4, a5⟩
    have e : K = ⟨u + (k₂ - k₁), K.qe, u + (k₂ - k₁) * (1 - K.qe), 0⟩ := by
      obtain ⟨a, b, c, d⟩ := K
      simp only [RentContract.mk.injEq, true_and]
      exact ⟨a4, a5, a1⟩
    have hc := cand K.qe a2.1 a2.2
    rw [← e] at hc
    refine ⟨hc.1, fun K' hf => ?_⟩
    obtain ⟨p, p0, p1, hp⟩ := bound K' hf
    obtain ⟨⟨-, b2, -⟩, ⟨-, b4⟩, b5, -⟩ := hf
    have d1 := mul_nonneg h0.le (sub_nonneg.2 b5)
    have d0 : u + (k₂ - k₁) * (1 - K'.qe) ≤ K'.Ui := by linarith
    have d2 := mul_nonneg hn.le (sub_nonneg.2 d0)
    have d3 := mul_nonneg hnD.le b2
    rw [hc.2]
    have := a3 p p0 p1
    linarith

/-- An optimal downsizing contract exists. -/
theorem claim_3_downsizing_exists {R R' : ℝ → ℝ} (hR : ConcaveFn R R') {k₁ k₂ u ν ps : ℝ}
    (h0 : 0 < ν) (h1 : ν < 1) (hk : k₁ < k₂) (hps : ps ≤ 1)
    (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps)) :
    ∃ K, IsBest (DownsizingFeasible k₁ k₂ u) (downsizingPayoff R k₁ k₂ ν) K := by
  have hc : ContinuousOn (fun p => R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p)
      (Set.Icc 0 1) := by
    refine ((hR.cont.comp (by fun_prop) fun p hp => mul_nonneg h0.le hp.1).sub (by fun_prop)).add
      (by fun_prop)
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hc
  exact ⟨⟨u + (k₂ - k₁), p, u + (k₂ - k₁) * (1 - p), 0⟩,
    (claim_3_downsizing_iff hR h0 h1 hk hps hs).2
      ⟨rfl, hp, fun x x0 x1 => hmax ⟨x0, x1⟩, rfl, rfl⟩⟩

/-- **"Downsizing decreases under asymmetric information"** (Laffont-Martimort, p. 115). If the
first best keeps a proportion `p* ∈ (0, 1)` of the workers with the low full cost, every optimal
contract under asymmetric information keeps strictly more of them, and none of the others; the
worker with the high full cost gets the rent `u + Δ (1 - p)`. By `claim_3_downsizing_reservation`
this applies both when the worker with the low production cost has the lower full cost and when he
has the higher one. -/
theorem claim_3_downsizing_smaller {R R' : ℝ → ℝ} (hR : ConcaveFn R R') {k₁ k₂ u ν ps : ℝ}
    (h0 : 0 < ν) (h1 : ν < 1) (hk : k₁ < k₂) (hp0 : 0 < ps) (hps : ps < 1)
    (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps)) {K : RentContract ℝ}
    (hK : IsBest (DownsizingFeasible k₁ k₂ u) (downsizingPayoff R k₁ k₂ ν) K) :
    ps < K.qe ∧ K.qi = 0 ∧ K.Ui = u + (k₂ - k₁) * (1 - K.qe) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := (claim_3_downsizing_iff hR h0 h1 hk hps.le hs).1 hK
  have hnD : 0 < (1 - ν) * (k₂ - k₁) := mul_pos (sub_pos.2 h1) (sub_pos.2 hk)
  refine ⟨?_, a1, a5⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h | h
  · have b1 := a3 ps hp0.le hps.le
    have b2 := hs.le (mul_nonneg h0.le a2.1)
    have b3 := mul_lt_mul_of_pos_left h hnD
    linarith
  · rw [h] at a3
    have hd1 := (hR.deriv (ν * ps) (mul_pos h0 hp0)).comp ps ((hasDerivAt_id' ps).const_mul ν)
    have hd2 := (hd1.sub ((hasDerivAt_id' ps).const_mul (ν * k₁))).add
      ((hasDerivAt_id' ps).const_mul ((1 - ν) * (k₂ - k₁)))
    have hl : IsLocalMax (((R ∘ fun p => ν * p) - fun p => ν * k₁ * p) +
        fun p => (1 - ν) * (k₂ - k₁) * p) ps := by
      filter_upwards [Ioo_mem_nhds hp0 hps] with p hp
      exact a3 p hp.1.le hp.2.le
    have e := hl.hasDerivAt_eq_zero hd2
    have hf : R' (ν * ps) = k₁ :=
      (conc_iff_foc hR (mul_pos h0 hp0)).1 ⟨hs.1, fun x hx => hs.le hx⟩
    rw [hf] at e
    linarith

/-- **International trade** (Laffont-Martimort, pp. 115-116). For each type: a rent `U`, domestic
output `q` and imports `z`. The regulator's payoff is
`S(q + z) - pw z - θ q²/2 - w U` with `w = 1 - α` the net social cost of rents. -/
structure TradeContract where
  Ue : ℝ
  qe : ℝ
  ze : ℝ
  Ui : ℝ
  qi : ℝ
  zi : ℝ

/-- Feasible trade contracts: nonnegative quantities, incentive constraints for the cost
`θ q²/2`, and participation with reservation utilities `ue`, `ui`. -/
def TradeFeasible (θL θH ue ui : ℝ) (K : TradeContract) : Prop :=
  ((0 ≤ K.qe ∧ 0 ≤ K.ze) ∧ 0 ≤ K.qi ∧ 0 ≤ K.zi) ∧
  (K.Ui + (θH - θL) * (K.qi ^ 2 / 2) ≤ K.Ue ∧ K.Ue - (θH - θL) * (K.qe ^ 2 / 2) ≤ K.Ui) ∧
  ue ≤ K.Ue ∧ ui ≤ K.Ui

/-- The regulator's expected payoff. -/
noncomputable def tradePayoff (S : ℝ → ℝ) (pw θL θH ν w : ℝ) (K : TradeContract) : ℝ :=
  ν * (S (K.qe + K.ze) - pw * K.ze - θL * (K.qe ^ 2 / 2) - w * K.Ue) +
    (1 - ν) * (S (K.qi + K.zi) - pw * K.zi - θH * (K.qi ^ 2 / 2) - w * K.Ui)

/-- `p q - a q²/2` is maximised at `q = p/a`, with value `p²/(2a)`, and only there. -/
theorem quad_max {p a : ℝ} (ha : 0 < a) (q : ℝ) : p * q - a * (q ^ 2 / 2) ≤ p ^ 2 / (2 * a) ∧
    (p ^ 2 / (2 * a) ≤ p * q - a * (q ^ 2 / 2) → q = p / a) := by
  have e : p ^ 2 / (2 * a) - (p * q - a * (q ^ 2 / 2)) = a / 2 * (q - p / a) ^ 2 := by
    field_simp; ring
  have h := mul_nonneg (half_pos ha).le (sq_nonneg (q - p / a))
  refine ⟨by linarith, fun h2 => ?_⟩
  have h3 : a / 2 * (q - p / a) ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h3).resolve_left (half_pos ha).ne'))

/-- The value of consumption and imports: for domestic output `q` and imports `z`,
`S(q + z) - pw z ≤ (S(Q) - pw Q) + pw q`, with equality iff `q + z = Q`. -/
theorem import_max {S : ℝ → ℝ} {pw Q : ℝ} (hQ : StrictMax (fun x => S x - pw * x) Q) {q z : ℝ}
    (h : 0 ≤ q + z) : S (q + z) - pw * z ≤ S Q - pw * Q + pw * q ∧
      (S Q - pw * Q + pw * q ≤ S (q + z) - pw * z → z = Q - q) := by
  have a := hQ.le h
  refine ⟨by linarith, fun h2 => ?_⟩
  have := hQ.eq h (by linarith)
  linarith

/-- **A public enterprise without outside option, (3.50)** (Laffont-Martimort, p. 116). Let `Q` be
national consumption at the world price and suppose that some goods are imported (`pw/θL ≤ Q`). With
`0 < w = 1 - α`, a contract is optimal iff `qe = pw/θL` (first best),
`(θH + ν/(1 - ν) w Δθ) qi = pw`, imports fill the gap to `Q`, and the rents are `Δθ qi²/2` and `0`.
-/
theorem equation_3_50 {S : ℝ → ℝ} {pw Q θL θH ν w : ℝ} (hp : 0 < pw) (hL : 0 < θL) (hH : θL < θH)
    (h0 : 0 < ν) (h1 : ν < 1) (hw : 0 < w) (hQ : StrictMax (fun x => S x - pw * x) Q)
    (hz : pw / θL ≤ Q) {K : TradeContract} :
    IsBest (TradeFeasible θL θH 0 0) (tradePayoff S pw θL θH ν w) K ↔
      K.qe = pw / θL ∧ K.qi = pw / (θH + ν / (1 - ν) * w * (θH - θL)) ∧
      K.ze = Q - K.qe ∧ K.zi = Q - K.qi ∧
      K.Ue = (θH - θL) * (K.qi ^ 2 / 2) ∧ K.Ui = 0 := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < θH - θL := sub_pos.2 hH
  set a := θH + ν / (1 - ν) * w * (θH - θL) with ha
  have hk : 0 < ν / (1 - ν) * w * (θH - θL) := by positivity
  have haL : θL < a := by linarith
  have ha0 : 0 < a := hL.trans haL
  have ea : (1 - ν) * a = (1 - ν) * θH + ν * w * (θH - θL) := by rw [ha]; field_simp
  clear_value a
  have hy : pw / a ≤ pw / θL := div_le_div_of_nonneg_left hp.le hL haL.le
  have hy0 : 0 < pw / a := div_pos hp ha0
  set C := S Q - pw * Q
  let K₀ : TradeContract := ⟨(θH - θL) * ((pw / a) ^ 2 / 2), pw / θL, Q - pw / θL, 0, pw / a,
    Q - pw / a⟩
  have hsq : (pw / a) ^ 2 ≤ (pw / θL) ^ 2 := pow_le_pow_left₀ hy0.le hy 2
  have hf0 : TradeFeasible θL θH 0 0 K₀ := by
    refine ⟨⟨⟨(div_pos hp hL).le, sub_nonneg.2 hz⟩, hy0.le, sub_nonneg.2 (hy.trans hz)⟩, ⟨?_, ?_⟩,
      by positivity, le_rfl⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith [mul_le_mul_of_nonneg_left hsq hD.le]
  have hv : tradePayoff S pw θL θH ν w K₀ =
      ν * (C + pw ^ 2 / (2 * θL)) + (1 - ν) * (C + pw ^ 2 / (2 * a)) := by
    have e1 : pw * (pw / θL) - θL * ((pw / θL) ^ 2 / 2) = pw ^ 2 / (2 * θL) := by
      field_simp; ring
    have e2 : pw * (pw / a) - a * ((pw / a) ^ 2 / 2) = pw ^ 2 / (2 * a) := by field_simp; ring
    rw [← e1, ← e2]
    simp only [tradePayoff, K₀, add_sub_cancel]
    linear_combination ((pw / a) ^ 2 / 2) * ea
  have key : ∀ K, TradeFeasible θL θH 0 0 K →
      tradePayoff S pw θL θH ν w K ≤ tradePayoff S pw θL θH ν w K₀ ∧
      (tradePayoff S pw θL θH ν w K₀ ≤ tradePayoff S pw θL θH ν w K → K = K₀) := by
    rintro ⟨Ue, qe, ze, Ui, qi, zi⟩ ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨c1, -⟩, -, c4⟩
    simp only at b1 b2 b3 b4 c1 c4
    obtain ⟨d1, d2⟩ := import_max hQ (add_nonneg b1 b2)
    obtain ⟨d3, d4⟩ := import_max hQ (add_nonneg b3 b4)
    obtain ⟨f1, f2⟩ := quad_max (p := pw) hL qe
    obtain ⟨f3, f4⟩ := quad_max (p := pw) ha0 qi
    have hνw := mul_pos h0 hw
    have g1 := mul_le_mul_of_nonneg_left d1 h0.le
    have g2 := mul_le_mul_of_nonneg_left d3 hn.le
    have g3 := mul_le_mul_of_nonneg_left f1 h0.le
    have g4 := mul_le_mul_of_nonneg_left f3 hn.le
    have g5 := mul_nonneg hνw.le (sub_nonneg.2 c1)
    have g6 := mul_nonneg hw.le c4
    have e4 : (1 - ν) * (pw * qi - a * (qi ^ 2 / 2)) =
        (1 - ν) * (pw * qi) - ((1 - ν) * θH + ν * w * (θH - θL)) * (qi ^ 2 / 2) := by
      rw [← ea]; ring
    rw [hv]
    simp only [tradePayoff]
    refine ⟨by linarith, fun he => ?_⟩
    have r1 := d2 (le_of_mul_le_mul_left (by linarith) h0)
    have r2 := d4 (le_of_mul_le_mul_left (by linarith) hn)
    have r3 := f2 (le_of_mul_le_mul_left (by linarith) h0)
    have r4 := f4 (le_of_mul_le_mul_left (by linarith) hn)
    have r5 := (mul_eq_zero.1 (show ν * w * (Ue - (Ui + (θH - θL) * (qi ^ 2 / 2))) = 0 by
      linarith)).resolve_left hνw.ne'
    have r6 := (mul_eq_zero.1 (show w * Ui = 0 by linarith)).resolve_left hw.ne'
    subst r6
    have r7 : Ue = (θH - θL) * (qi ^ 2 / 2) := by linarith
    simp only [K₀, r1, r2, r7, r3, r4]
  constructor
  · intro h
    rw [(key K h.1).2 (h.2 _ hf0)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨Ue, qe, ze, Ui, qi, zi⟩ := K
    simp only
    rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hf0, fun K' h => (key K' h).1⟩

/-- **A private enterprise that can move abroad, (3.51), (3.52)** (Laffont-Martimort, p. 116). The
reservation utilities are the competitive profits `max_q pw q - θ q²/2 = pw²/(2θ)`. Their difference
`U0` lies strictly between the rents generated by the two first-best outputs, and we are in Case 3:
a contract is optimal iff both outputs are first best, imports fill the gap, and both types get
exactly their reservation utility. -/
theorem claim_3_trade_case_3 {S : ℝ → ℝ} {pw Q θL θH ν w : ℝ} (hp : 0 < pw) (hL : 0 < θL)
    (hH : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hw : 0 < w)
    (hQ : StrictMax (fun x => S x - pw * x) Q) (hz : pw / θL ≤ Q) :
    ((θH - θL) * ((pw / θH) ^ 2 / 2) < pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) ∧
      pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) < (θH - θL) * ((pw / θL) ^ 2 / 2) ∧
      pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) = pw ^ 2 * (θH - θL) / (2 * θH * θL)) ∧
    ∀ K, IsBest (TradeFeasible θL θH (pw ^ 2 / (2 * θL)) (pw ^ 2 / (2 * θH)))
      (tradePayoff S pw θL θH ν w) K ↔
        K = ⟨pw ^ 2 / (2 * θL), pw / θL, Q - pw / θL, pw ^ 2 / (2 * θH), pw / θH, Q - pw / θH⟩ := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < θH - θL := sub_pos.2 hH
  have hH0 : 0 < θH := hL.trans hH
  have e0 : pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) = pw ^ 2 * (θH - θL) / (2 * θH * θL) := by
    field_simp
  have i1 : (θH - θL) * ((pw / θH) ^ 2 / 2) < pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) := by
    have : pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) - (θH - θL) * ((pw / θH) ^ 2 / 2) =
        pw ^ 2 * (θH - θL) ^ 2 / (2 * θL * θH ^ 2) := by field_simp
    have h2 : 0 < pw ^ 2 * (θH - θL) ^ 2 / (2 * θL * θH ^ 2) := by positivity
    linarith
  have i2 : pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) < (θH - θL) * ((pw / θL) ^ 2 / 2) := by
    have : (θH - θL) * ((pw / θL) ^ 2 / 2) - (pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH)) =
        pw ^ 2 * (θH - θL) ^ 2 / (2 * θH * θL ^ 2) := by field_simp
    have h2 : 0 < pw ^ 2 * (θH - θL) ^ 2 / (2 * θH * θL ^ 2) := by positivity
    linarith
  refine ⟨⟨i1, i2, e0⟩, ?_⟩
  set C := S Q - pw * Q
  set K₀ : TradeContract :=
    ⟨pw ^ 2 / (2 * θL), pw / θL, Q - pw / θL, pw ^ 2 / (2 * θH), pw / θH, Q - pw / θH⟩ with hK₀
  have hf0 : TradeFeasible θL θH (pw ^ 2 / (2 * θL)) (pw ^ 2 / (2 * θH)) K₀ := by
    have hy : pw / θH ≤ pw / θL := div_le_div_of_nonneg_left hp.le hL hH.le
    refine ⟨⟨⟨(div_pos hp hL).le, sub_nonneg.2 hz⟩, (div_pos hp hH0).le,
      sub_nonneg.2 (hy.trans hz)⟩, ⟨?_, ?_⟩, le_rfl, le_rfl⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith
  have hv : tradePayoff S pw θL θH ν w K₀ =
      ν * (C + pw ^ 2 / (2 * θL) - w * (pw ^ 2 / (2 * θL))) +
        (1 - ν) * (C + pw ^ 2 / (2 * θH) - w * (pw ^ 2 / (2 * θH))) := by
    simp only [tradePayoff, K₀, add_sub_cancel, C]
    field_simp
    ring
  have key : ∀ K, TradeFeasible θL θH (pw ^ 2 / (2 * θL)) (pw ^ 2 / (2 * θH)) K →
      tradePayoff S pw θL θH ν w K ≤ tradePayoff S pw θL θH ν w K₀ ∧
      (tradePayoff S pw θL θH ν w K₀ ≤ tradePayoff S pw θL θH ν w K → K = K₀) := by
    rintro ⟨Ue, qe, ze, Ui, qi, zi⟩ ⟨⟨⟨b1, b2⟩, b3, b4⟩, -, c3, c4⟩
    simp only at b1 b2 b3 b4 c3 c4
    obtain ⟨d1, d2⟩ := import_max hQ (add_nonneg b1 b2)
    obtain ⟨d3, d4⟩ := import_max hQ (add_nonneg b3 b4)
    obtain ⟨f1, f2⟩ := quad_max (p := pw) hL qe
    obtain ⟨f3, f4⟩ := quad_max (p := pw) hH0 qi
    have hνw := mul_pos h0 hw
    have hnw := mul_pos hn hw
    have g1 := mul_le_mul_of_nonneg_left d1 h0.le
    have g2 := mul_le_mul_of_nonneg_left d3 hn.le
    have g3 := mul_le_mul_of_nonneg_left f1 h0.le
    have g4 := mul_le_mul_of_nonneg_left f3 hn.le
    have g5 := mul_le_mul_of_nonneg_left c3 hνw.le
    have g6 := mul_le_mul_of_nonneg_left c4 hnw.le
    rw [hv]
    simp only [tradePayoff]
    refine ⟨by linarith, fun he => ?_⟩
    have r1 := d2 (le_of_mul_le_mul_left (by linarith) h0)
    have r2 := d4 (le_of_mul_le_mul_left (by linarith) hn)
    have r3 := f2 (le_of_mul_le_mul_left (by linarith) h0)
    have r4 := f4 (le_of_mul_le_mul_left (by linarith) hn)
    have r5 := le_antisymm (le_of_mul_le_mul_left (by linarith) hνw) c3
    have r6 := le_antisymm (le_of_mul_le_mul_left (by linarith) hnw) c4
    rw [hK₀, r1, r2, r5, r6, r3, r4]
  intro K
  constructor
  · intro h; exact (key K h.1).2 (h.2 _ hf0)
  · rintro rfl; exact ⟨hf0, fun K' h => (key K' h).1⟩

/-- Instance for the downsizing results: `R(n) = 2√n`, `ν = 1/2`, costs `2` and `3`: the first best
employs half of the workers with the low full cost. -/
theorem claim_3_downsizing_instance : ConcaveFn (fun q => 2 * √q) (fun q => 1 / √q) ∧
    StrictMax (fun n => 2 * √n - 2 * n) (1 / 2 * (1 / 2)) := by
  have hc := sqrtSurplus.1.concaveFn
  refine ⟨hc, ?_⟩
  have h := conc_strictMax hc (sqrtSurplus.2.2.exists_lt two_pos)
  have e : output (fun q => 2 * √q) 2 = 1 / 2 * (1 / 2) := by
    refine conc_eq_of_foc hc (by norm_num) ?_
    rw [Real.sqrt_mul_self (by norm_num)]; norm_num
  rwa [e] at h

end Incentives.ParticipationConstraints
