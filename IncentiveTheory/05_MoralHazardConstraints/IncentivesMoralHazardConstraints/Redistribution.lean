/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMoralHazard.InsuranceContracts

/-!
# Redistribution and moral hazard

Laffont and Martimort, Section 5.5 (pp. 224-226). A government chooses transfers for a population of
identical agents, balances its budget on average, and maximizes the utility of an agent.

* `fullInsurance_best`: with verifiable effort, or without effort, full insurance is the only best
  scheme, (5.94)-(5.95).
* `scheme_iff`: the schemes that induce effort are the competitive insurance contracts of Chapter 4
  with wealth `q̄` and loss `q̄ - q̲`.
* `equation_5_98_5_99`: existence and uniqueness of the optimal scheme; both constraints bind.
* `equation_5_96_5_97`: its multipliers; the printed formula of `λ` lacks a denominator.
* `claim_5_less_effort`: (5.100) is strictly more stringent than (5.102);
  `claim_5_less_effort_instance`: an economy in which effort is only first-best optimal.
-/

namespace Incentives.MoralHazardConstraints

open Incentives.MoralHazard

variable {B : Binary} {U : Utility} {q : Pair}

/-- The redistributive schemes that induce effort: admissible transfers, the budget constraint
(5.92) and the incentive constraint (5.93), whose left side has the probability `π₁` twice. -/
def SchemeFeasible (B : Binary) (U : Utility) (q t : Pair) : Prop :=
  t.InSet U.transfers ∧ 0 ≤ B.p1 * (q.hi - t.hi) + (1 - B.p1) * (q.lo - t.lo) ∧
    (t.map U.u).mean B.p0 ≤ (t.map U.u).mean B.p1 - B.psi

/-- A scheme that maximizes the utility of the agents among all schemes that induce effort. -/
def IsBestScheme (B : Binary) (U : Utility) (q t : Pair) : Prop :=
  SchemeFeasible B U q t ∧ ∀ s, SchemeFeasible B U q s →
    (s.map U.u).mean B.p1 - B.psi ≤ (t.map U.u).mean B.p1 - B.psi

/-- **Equations (5.94)-(5.95)** (Laffont-Martimort, p. 225): with a probability `p` of success, a
scheme with a balanced budget gives at most the utility of the average output, and for a risk-averse
agent and `0 < p < 1` only full insurance reaches it. With `p = π₁` this is the scheme with
verifiable effort, with `p = π₀` the one without effort. -/
theorem fullInsurance_best {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hq : q.mean p ∈ U.transfers) :
    ((Pair.const (q.mean p)).map U.u).mean p = U.u (q.mean p) ∧
      (∀ t : Pair, t.InSet U.transfers → t.mean p ≤ q.mean p →
        (t.map U.u).mean p ≤ U.u (q.mean p)) ∧
      (U.RiskAverse → 0 < p → p < 1 → ∀ t : Pair, t.InSet U.transfers → t.mean p ≤ q.mean p →
        U.u (q.mean p) ≤ (t.map U.u).mean p → t = Pair.const (q.mean p)) := by
  have hv : ∀ t : Pair, t.InSet U.transfers → (t.map U.u).InSet U.levels := fun t ht =>
    ⟨U.u_mem _ ht.1, U.u_mem _ ht.2⟩
  have key : ∀ t : Pair, t.InSet U.transfers → t.mean p ≤ q.mean p →
      (t.map U.u).mean p ≤ U.u (q.mean p) := by
    intro t ht hb
    obtain ⟨hm, hj⟩ := U.jensen_pair h0 h1 (hv t ht)
    rw [Binary.map_h_map_u ht] at hj
    refine (U.h_le_iff hm (U.u_mem _ hq)).1 ?_
    rw [U.h_u _ hq]; exact hj.trans hb
  refine ⟨Pair.mean_const _ _, key, fun hU hp hp1 t ht hb hge => ?_⟩
  have heq := le_antisymm (key t ht hb) hge
  have hsame : t.hi = t.lo := by
    by_contra hne
    have hne' : (t.map U.u).hi ≠ (t.map U.u).lo := fun h =>
      hne (by rw [← U.h_u _ ht.1, ← U.h_u _ ht.2]; exact congrArg U.h h)
    have := hU.jensen_pair_lt hp hp1 (hv t ht) hne'
    rw [Binary.map_h_map_u ht, heq, U.h_u _ hq] at this
    linarith
  have h3 : U.u t.lo = U.u (q.mean p) := by
    rw [← heq]; simp only [Pair.map, Pair.mean, hsame]; ring
  have h4 : t.lo = q.mean p := U.u_strictMono.injOn ht.2 hq h3
  ext
  · exact hsame.trans h4
  · exact h4

/-- **Equation (5.94)** (Laffont-Martimort, p. 225): with verifiable effort the first-order
conditions `u'(t̄) = μ` and `u'(t̲) = μ` have a multiplier iff the scheme is full insurance, and the
multiplier is then positive. -/
theorem equation_5_94 (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {t : Pair}
    (ht : t.InSet (interior U.transfers)) (hv : (t.map U.u).InSet (interior U.levels)) :
    ((∃ mu, B.p1 * du t.hi = mu * B.p1 ∧ (1 - B.p1) * du t.lo = mu * (1 - B.p1)) ↔ t.hi = t.lo) ∧
      ∀ mu, B.p1 * du t.hi = mu * B.p1 → 0 < mu := by
  have hp := B.p1_pos.ne'
  have hq := (sub_pos.2 B.p1_lt_one).ne'
  have k1 := U.h_u _ (interior_subset ht.1)
  have k2 := U.h_u _ (interior_subset ht.2)
  refine ⟨⟨?_, fun h => ⟨du t.hi, mul_comm _ _, by rw [h, mul_comm]⟩⟩, fun mu h => ?_⟩
  · rintro ⟨mu, h1, h2⟩
    have e1 : du t.hi = mu := mul_left_cancel₀ hp (h1.trans (mul_comm _ _))
    have e2 : du t.lo = mu := mul_left_cancel₀ hq (h2.trans (mul_comm _ _))
    have h3 := (Utility.inv_marginal_eq_iff hU hdu hv.1 hv.2).1 (by
      simp only [Pair.map, k1, k2, e1, e2])
    rw [← k1, ← k2]; exact congrArg U.h h3
  · have e1 : du t.hi = mu := mul_left_cancel₀ hp (h.trans (mul_comm _ _))
    rw [← e1]; exact (hdu _ ht.1).2

/-- **The link with Section 4.10.5** (p. 226): in utility levels, the schemes that induce effort are
the insurance contracts of Chapter 4 for wealth `q̄` and loss `q̄ - q̲`. -/
theorem scheme_iff {t : Pair} (ht : t.InSet U.transfers) :
    (SchemeFeasible B U q t ↔ CompetitiveFeasible B U q.hi (q.hi - q.lo) (t.map U.u)) ∧
      (IsBestScheme B U q t ↔ IsCompetitive B U q.hi (q.hi - q.lo) (t.map U.u)) := by
  have h1 : ∀ s : Pair, s.InSet U.transfers →
      (SchemeFeasible B U q s ↔ CompetitiveFeasible B U q.hi (q.hi - q.lo) (s.map U.u)) := by
    intro s hs
    have e1 : U.h (s.map U.u).hi = s.hi := U.h_u _ hs.1
    have e2 : U.h (s.map U.u).lo = s.lo := U.h_u _ hs.2
    unfold SchemeFeasible CompetitiveFeasible
    rw [e1, e2, Binary.level_ic_iff, sub_sub_cancel]
    constructor
    · rintro ⟨-, a, b⟩; exact ⟨⟨U.u_mem _ hs.1, U.u_mem _ hs.2⟩, b, a⟩
    · rintro ⟨-, a, b⟩; exact ⟨hs, b, a⟩
  refine ⟨h1 t ht, ?_⟩
  unfold IsBestScheme IsCompetitive
  rw [h1 t ht]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h s hs => h _ ((h1 s hs.1).1 hs)⟩
  have hs : (v.map U.h).InSet U.transfers := ⟨U.h_mem _ hv.1.1, U.h_mem _ hv.1.2⟩
  have := h _ ((h1 _ hs).2 (by rw [Binary.map_u_map_h hv.1]; exact hv))
  rwa [Binary.map_u_map_h hv.1] at this

/-- **Equations (5.98)-(5.99)** (Laffont-Martimort, p. 226), with existence and uniqueness. Let
punishments be unbounded, the average output `Q = π₁ q̄ + (1 - π₁) q̲` be an admissible transfer and
the level `u(Q) + (1 - π₁) ψ/Δπ` be available. Then exactly one scheme is best among all schemes
that induce effort. Its budget and incentive constraints bind, `t̄ > t̲`, and the agents get less
than `u(Q) - ψ`, which is what they get with verifiable effort, (5.101). -/
theorem equation_5_98_5_99 (hU : U.RiskAverse) (hdeep : U.DeepPunishment)
    (hQ : q.mean B.p1 ∈ U.transfers)
    (hhi : U.u (q.mean B.p1) + (1 - B.p1) * (B.psi / B.dp) ∈ U.levels) :
    ∃ t, IsBestScheme B U q t ∧ (∀ s, IsBestScheme B U q s → s = t) ∧
      t.mean B.p1 = q.mean B.p1 ∧ U.u t.hi - U.u t.lo = B.psi / B.dp ∧ t.lo < t.hi ∧
      (t.map U.u).mean B.p1 - B.psi < U.u (q.mean B.p1) - B.psi ∧
      ∃ UM, t = B.bindingContract U UM ∧ (B.binding UM).InSet U.levels ∧
        (t.map U.u).mean B.p1 - B.psi = UM := by
  have eQ : q.hi - (q.hi - q.lo) * (1 - B.p1) = q.mean B.p1 := by unfold Pair.mean; ring
  obtain ⟨UM, hb, hC, -⟩ := competitive_exists (B := B) hdeep (w := q.hi) (d := q.hi - q.lo)
    (by rw [eQ]; exact hQ) (by rw [eQ]; exact hhi)
  obtain ⟨h1, h2, h3, h4, h5⟩ := equation_4_87 hU hb hC
  have hin : (B.bindingContract U UM).InSet U.transfers := ⟨U.h_mem _ hb.1, U.h_mem _ hb.2⟩
  have e : (B.bindingContract U UM).map U.u = B.binding UM := Binary.map_u_map_h hb
  have hloss := (claim_4_competitive_loss hU (by rw [eQ]; exact hQ) hb hC).2
  rw [eQ] at hloss
  refine ⟨B.bindingContract U UM, (scheme_iff hin).2.2 (by rw [e]; exact h1), fun s hs => ?_,
    ?_, ?_, (U.h_lt_iff hb.2 hb.1).2 (B.binding_lt UM), by rw [e, h3]; exact hloss,
    UM, rfl, hb, by rw [e]; exact h3⟩
  · have := h2 _ ((scheme_iff hs.1.1).2.1 hs)
    rw [← Binary.map_h_map_u hs.1.1, this]; rfl
  · rw [← Binary.secondBestCost_eq, hC, eQ]
  · have a := congrArg Pair.hi e
    have b := congrArg Pair.lo e
    simp only [Pair.map] at a b
    rw [a, b]; exact h4

/-- **Equations (5.96)-(5.97)** (Laffont-Martimort, pp. 225-226): for marginal utilities
`a = u'(t̄)` and `b = u'(t̲)` with `0 < a < b` (that is `t̄ > t̲`) the two first-order conditions
have exactly one solution, `μ = a b/D > 0` and `λ = π₁ (1 - π₁)(b - a)/(Δπ D) > 0` with
`D = π₁ b + (1 - π₁) a`. The book prints `λ` without `D`; that value solves (5.96) only if
`D = 1`. -/
theorem equation_5_96_5_97 (B : Binary) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let D := B.p1 * b + (1 - B.p1) * a
    let mu := a * b / D
    let lam := B.p1 * (1 - B.p1) * (b - a) / (B.dp * D)
    0 < mu ∧ 0 < lam ∧
      (∀ l m : ℝ, (a * (B.p1 + l * B.dp) = B.p1 * m ∧
        b * (1 - B.p1 - l * B.dp) = (1 - B.p1) * m) ↔ l = lam ∧ m = mu) ∧
      (a * (B.p1 + B.p1 * (1 - B.p1) / B.dp * (b - a) * B.dp) = B.p1 * mu ↔ D = 1) := by
  intro D mu lam
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hd := B.dp_pos
  have hD : 0 < D := add_pos (mul_pos hp (ha.trans hab)) (mul_pos hq ha)
  have e1 : lam * B.dp * D = B.p1 * (1 - B.p1) * (b - a) := by simp only [lam]; field_simp
  have e2 : mu * D = a * b := div_mul_cancel₀ _ hD.ne'
  have s1 : a * (B.p1 + lam * B.dp) = B.p1 * mu := by
    refine mul_right_cancel₀ hD.ne' ?_
    linear_combination a * e1 - B.p1 * e2
  have s2 : b * (1 - B.p1 - lam * B.dp) = (1 - B.p1) * mu := by
    refine mul_right_cancel₀ hD.ne' ?_
    linear_combination (-b) * e1 - (1 - B.p1) * e2
  refine ⟨div_pos (mul_pos ha (ha.trans hab)) hD,
    div_pos (mul_pos (mul_pos hp hq) (sub_pos.2 hab)) (mul_pos hd hD), fun l m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2⟩
    have k1 : m * D = a * b := by linear_combination (-b) * h1 - a * h2
    have k2 : m = mu := mul_right_cancel₀ hD.ne' (k1.trans e2.symm)
    refine ⟨?_, k2⟩
    rw [k2, ← s1] at h1
    exact mul_right_cancel₀ hd.ne' (add_left_cancel (mul_left_cancel₀ ha.ne' h1))
  · rintro ⟨rfl, rfl⟩; exact ⟨s1, s2⟩
  · rw [← s1]
    have k3 : B.p1 * (1 - B.p1) / B.dp * (b - a) * B.dp = lam * B.dp * D := by
      rw [e1]; field_simp
    rw [k3]
    have hl : 0 < lam * B.dp := mul_pos (div_pos (mul_pos (mul_pos hp hq) (sub_pos.2 hab))
      (mul_pos hd hD)) hd
    constructor
    · intro h
      have h1 := add_left_cancel (mul_left_cancel₀ ha.ne' h)
      exact mul_left_cancel₀ hl.ne' (h1.trans (mul_one _).symm)
    · intro h; rw [h, mul_one]

/-- The multipliers at the optimal scheme are those of `equation_5_96_5_97`: marginal utility is
smaller after a success. -/
theorem scheme_marginals (hU : U.RiskAverse) {du : ℝ → ℝ} (hdu : U.HasMarginal du) {UM : ℝ}
    (hb : (B.binding UM).InSet (interior U.levels)) :
    0 < du (B.bindingContract U UM).hi ∧
      du (B.bindingContract U UM).hi < du (B.bindingContract U UM).lo := by
  have h1 := (hdu _ (U.h_mem_interior hb.1)).2
  have h2 := (hdu _ (U.h_mem_interior hb.2)).2
  have h3 := Utility.inv_marginal_lt hU hdu hb.2 hb.1 (B.binding_lt UM)
  exact ⟨h1, (one_div_lt_one_div h2 h1).1 h3⟩

/-- **Moral hazard reduces effort** (Laffont-Martimort, p. 226). `V₁` is the utility of the agents
at the best scheme that induces effort and `u(π₀ q̄ + (1 - π₀) q̲)` their utility without effort. If
effort is optimal under moral hazard, (5.100), it is strictly optimal in the first best, (5.102). -/
theorem claim_5_less_effort (hU : U.RiskAverse) (hdeep : U.DeepPunishment)
    (hQ : q.mean B.p1 ∈ U.transfers)
    (hhi : U.u (q.mean B.p1) + (1 - B.p1) * (B.psi / B.dp) ∈ U.levels) {t : Pair}
    (ht : IsBestScheme B U q t)
    (h : U.u (q.mean B.p0) ≤ (t.map U.u).mean B.p1 - B.psi) :
    U.u (q.mean B.p0) < U.u (q.mean B.p1) - B.psi := by
  obtain ⟨s, -, hs, -, -, -, hlt, -⟩ := equation_5_98_5_99 hU hdeep hQ hhi
  rw [hs t ht] at h
  exact h.trans_lt hlt

/-- **An economy in which moral hazard removes effort**: `u(t) = log(1 + t)`, `π₀ = 0`, `π₁ = 1/2`,
`ψ = log 2`, outputs `5/2` and `0`. The best scheme that induces effort gives the agents
`log(9/10) < 0`, less than the utility `0` without effort, while with verifiable effort they would
get `log(9/8) > 0`. -/
theorem claim_5_less_effort_instance :
    ∃ (B : Binary) (q : Pair) (t : Pair), IsBestScheme B logUtility q t ∧
      (t.map logUtility.u).mean B.p1 - B.psi = Real.log (9 / 10) ∧
      logUtility.u (q.mean B.p1) - B.psi = Real.log (9 / 8) ∧
      (t.map logUtility.u).mean B.p1 - B.psi < logUtility.u (q.mean B.p0) ∧
      logUtility.u (q.mean B.p0) < logUtility.u (q.mean B.p1) - B.psi := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : Binary := ⟨0, 1 / 2, Real.log 2, le_rfl, by norm_num, by norm_num, hl⟩
  let q : Pair := ⟨5 / 2, 0⟩
  have e2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have e9 : Real.exp (Real.log (9 / 10)) = 9 / 10 := Real.exp_log (by norm_num)
  have hdp : B.dp = 1 / 2 := by simp only [B, Binary.dp]; norm_num
  have hC : B.secondBestCost logUtility (Real.log (9 / 10)) = q.mean B.p1 := by
    rw [secondBestCost_log]
    have a : (B.binding (Real.log (9 / 10))).hi =
        Real.log (9 / 10) + (Real.log 2 + Real.log 2) := by
      simp only [Binary.binding, hdp]; simp only [B]; ring
    have b : (B.binding (Real.log (9 / 10))).lo = Real.log (9 / 10) := by
      simp only [Binary.binding, hdp]; simp only [B]; ring
    rw [a, b, Real.exp_add, Real.exp_add, e2, e9]
    simp only [B, q, Pair.mean]; norm_num
  have hin : ∀ R, (B.binding R).InSet logUtility.levels := fun R => ⟨Set.mem_univ _, Set.mem_univ _⟩
  have eQ : q.hi - (q.hi - q.lo) * (1 - B.p1) = q.mean B.p1 := by unfold Pair.mean; ring
  obtain ⟨h1, -, h3, -⟩ := equation_4_87 (B := B) (w := q.hi) (d := q.hi - q.lo)
    logUtility_riskAverse (hin (Real.log (9 / 10))) (by rw [eQ]; exact hC)
  have e : (B.bindingContract logUtility (Real.log (9 / 10))).map logUtility.u =
    B.binding (Real.log (9 / 10)) := Binary.map_u_map_h (hin _)
  have ht : (B.bindingContract logUtility (Real.log (9 / 10))).InSet logUtility.transfers :=
    ⟨logUtility.h_mem _ (Set.mem_univ _), logUtility.h_mem _ (Set.mem_univ _)⟩
  have u0 : logUtility.u (q.mean B.p0) = 0 := by
    change Real.log (1 + (0 * (5 / 2) + (1 - 0) * 0)) = 0
    norm_num
  have u1 : logUtility.u (q.mean B.p1) - B.psi = Real.log (9 / 8) := by
    change Real.log (1 + (1 / 2 * (5 / 2) + (1 - 1 / 2) * 0)) - Real.log 2 = _
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  refine ⟨B, q, _, (scheme_iff ht).2.2 (by rw [e]; exact h1), by rw [e]; exact h3, u1, ?_, ?_⟩
  · rw [e, h3, u0]; exact Real.log_neg (by norm_num) (by norm_num)
  · rw [u0, u1]; exact Real.log_pos (by norm_num)

end Incentives.MoralHazardConstraints
