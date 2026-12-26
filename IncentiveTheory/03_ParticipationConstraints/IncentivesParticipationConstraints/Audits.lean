/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.BasicModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Audit mechanisms: Proposition 3.6

Laffont and Martimort, Sections 3.7.1 and 3.7.2 (pp. 127-131). The principal observes the true type
with probability `p` at the cost `c(p)` and punishes a detected lie.

* `AuditCost c c'`: `c(0) = 0`, `c' > 0`, `c'` strictly increasing, `c'(0) = 0`, `c'(1) = +∞`.
* `claim_3_audit_revelation`: the Revelation Principle for mechanisms with audit.
* `AuditFeasible P`: (3.85), (3.86), (3.91), (3.92) and the bounds on punishments, either
  (3.87)-(3.88) (`Punishments.exogenous`) or (3.89)-(3.90) (`Punishments.endogenous`).
* `audit_exogenous`, `proposition_3_6_exogenous`: exogenous punishments when
  (3.91) is slack or just binds, as printed. `proposition_3_6_exogenous_binding`: the other case,
  which the book only describes: a smaller distortion and a lower probability of audit.
* `proposition_3_6_endogenous_optimal_iff`, `proposition_3_6_endogenous`: endogenous punishments;
  the reduced problem is not jointly concave, so existence is proved by compactness and (3.95),
  (3.97) are necessary conditions.
* `claim_3_audit_commitment`: the remark on commitment (p. 131).

Optimality is among all mechanisms with nonnegative outputs and audit probabilities in `[0, 1]`; the
two constraints dropped in the book are kept. Punishments have no sign restriction: with endogenous
punishments (3.90) can force a negative `P̄`, because `t - θ̄ q < 0` at the optimum; since `p = 0`
this is immaterial. For endogenous punishments the statement needs a positive output of the
inefficient type, which holds if `q̄SB > 0`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open scoped Topology

/-- **p. 127** (Laffont-Martimort). The cost of auditing with probability `p`: increasing, strictly
convex, with the Inada conditions `c'(0) = 0` and `c'(1) = +∞`. -/
structure AuditCost (c c' : ℝ → ℝ) : Prop where
  zero : c 0 = 0
  cont : ContinuousOn c (Set.Icc 0 1)
  deriv : ∀ p, 0 < p → p < 1 → HasDerivAt c (c' p) p
  mono : StrictMonoOn c' (Set.Ioo 0 1)
  low : Filter.Tendsto c' (𝓝[>] 0) (𝓝 0)
  high : Filter.Tendsto c' (𝓝[<] 1) Filter.atTop

namespace AuditCost

variable {c c' : ℝ → ℝ} (h : AuditCost c c')

include h

/-- The convex function `c` lies strictly above its tangents. -/
theorem tangent {p x : ℝ} (h0 : 0 < p) (h1 : p < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne : x ≠ p) :
    c p + c' p * (x - p) < c x := by
  have hd : ∀ y, 0 < y → y < 1 → HasDerivAt (fun y => c y - c' p * y) (c' y - c' p) y :=
    fun y y0 y1 => ((h.deriv y y0 y1).sub ((hasDerivAt_id' y).const_mul (c' p))).congr_deriv (by
      ring)
  have hc : ContinuousOn (fun y => c y - c' p * y) (Set.Icc 0 1) := h.cont.sub (by fun_prop)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha : StrictAntiOn (fun y => c y - c' p * y) (Set.Icc 0 p) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hc.mono (Set.Icc_subset_Icc_right h1.le)) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hd y hy.1 (hy.2.trans h1)).deriv]
      exact sub_neg.2 (h.mono ⟨hy.1, hy.2.trans h1⟩ ⟨h0, h1⟩ hy.2)
    have := ha ⟨hx0, hlt.le⟩ ⟨h0.le, le_rfl⟩ hlt
    simp only at this
    linarith
  · have ha : StrictMonoOn (fun y => c y - c' p * y) (Set.Icc p 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hc.mono (Set.Icc_subset_Icc_left h0.le)) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hd y (h0.trans hy.1) hy.2).deriv]
      exact sub_pos.2 (h.mono ⟨h0, h1⟩ ⟨h0.trans hy.1, hy.2⟩ hy.1)
    have := ha ⟨le_rfl, h1.le⟩ ⟨hgt.le, hx1⟩ hgt
    simp only at this
    linarith

/-- The marginal cost of audit is positive. -/
theorem marginal_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < c' p := by
  have h2 : (0 : ℝ) ≤ c' (p / 2) := by
    refine le_of_tendsto h.low ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos h0)] with y hy
    exact (h.mono ⟨hy.1, by linarith [hy.2]⟩ ⟨half_pos h0, by linarith⟩ hy.2).le
  exact h2.trans_lt (h.mono ⟨half_pos h0, by linarith⟩ ⟨h0, h1⟩ (half_lt_self h0))

/-- An audit with positive probability is costly. -/
theorem pos {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) : 0 < c p := by
  have hq : 0 < p / 2 := half_pos h0
  have hq1 : p / 2 < 1 := by linarith
  have a := h.tangent hq hq1 le_rfl zero_le_one hq.ne
  have b := h.tangent hq hq1 h0.le h1 (by linarith)
  have d := h.marginal_pos hq hq1
  have e : 0 < c (p / 2) := by
    have h2 := half_pos hq
    have a' := h.tangent h2 (by linarith) hq.le hq1.le (by linarith)
    have b' := h.marginal_pos h2 (by linarith)
    have hm : MonotoneOn c (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.cont (fun y hy => ?_) fun y hy => ?_
      · rw [interior_Icc] at hy
        exact (h.deriv y hy.1 hy.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hy
        rw [(h.deriv y hy.1 hy.2).deriv]; exact (h.marginal_pos hy.1 hy.2).le
    have g := hm ⟨le_rfl, zero_le_one⟩ ⟨h2.le, by linarith⟩ h2.le
    rw [h.zero] at g
    have := mul_pos b' (show 0 < p / 2 - p / 2 / 2 by linarith)
    linarith
  have := mul_pos d (show 0 < p - p / 2 by linarith)
  linarith

theorem nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ c p := by
  rcases h0.lt_or_eq with h2 | h2
  · exact (h.pos h2 h1).le
  · rw [← h2, h.zero]

/-- The Inada conditions keep the audit probability interior: if the gross benefit `f` increases at
least linearly near 0 and at most linearly near 1, a maximiser of `f - c` on `[0, 1]` lies in `(0,
1)`. -/
theorem interior {f : ℝ → ℝ} {p a r M : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ x, 0 ≤ x → x ≤ 1 → f x - c x ≤ f p - c p) (ha : 0 < a) (hr : 0 < r)
    (h0 : ∀ x, 0 < x → x < r → a * x ≤ f x - f 0)
    (h1 : ∀ x, 1 / 2 ≤ x → x < 1 → f 1 - f x ≤ M * (1 - x)) : 0 < p ∧ p < 1 := by
  constructor
  · refine lt_of_le_of_ne hp.1 fun he => ?_
    obtain ⟨x, hx1, hx2⟩ := ((h.low.eventually (gt_mem_nhds ha)).and
      (Ioo_mem_nhdsGT (lt_min hr one_pos))).exists
    have x1 := hx2.2.trans_le (min_le_left _ _)
    have x2 := hx2.2.trans_le (min_le_right _ _)
    have b1 := h.tangent hx2.1 x2 le_rfl zero_le_one hx2.1.ne
    have b2 := hmax x hx2.1.le x2.le
    have b3 := h0 x hx2.1 x1
    have b4 := mul_lt_mul_of_pos_right hx1 hx2.1
    rw [← he] at b2
    rw [h.zero] at b1 b2
    linarith
  · refine lt_of_le_of_ne hp.2 fun he => ?_
    obtain ⟨x, hx1, hx2⟩ := ((h.high.eventually (Filter.eventually_gt_atTop M)).and
      (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
    have b1 := h.tangent (by linarith [hx2.1]) hx2.2 zero_le_one le_rfl hx2.2.ne'
    have b2 := hmax x (by linarith [hx2.1]) hx2.2.le
    have b3 := h1 x hx2.1.le hx2.2
    have b4 := mul_lt_mul_of_pos_right hx1 (sub_pos.2 hx2.2)
    rw [he] at b2
    linarith

/-- For a marginal benefit `k > 0` the equation `c'(p) = k` has exactly one solution in `(0, 1)`,
and it is the strict maximiser of `k p - c(p)` on `[0, 1]`. -/
theorem exists_foc {k : ℝ} (hk : 0 < k) : ∃ p, 0 < p ∧ p < 1 ∧ c' p = k := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, le_rfl, zero_le_one⟩ (f := fun x => k * x - c x) ((by fun_prop : ContinuousOn _ _).sub
      h.cont)
  obtain ⟨p0, p1⟩ := h.interior (f := fun x => k * x) (a := k) (r := 1) (M := k) hp
    (fun x x0 x1 => hmax (a := x) ⟨x0, x1⟩) hk one_pos (fun x _ _ => by simp) fun x _ _ => by
      linarith
  refine ⟨p, p0, p1, ?_⟩
  have hl : IsLocalMax (fun x => k * x - c x) p := by
    filter_upwards [Ioo_mem_nhds p0 p1] with x hx using hmax (a := x) ⟨hx.1.le, hx.2.le⟩
  have := hl.hasDerivAt_eq_zero (((hasDerivAt_id' p).const_mul k).sub (h.deriv p p0 p1))
  linarith

theorem strict_max {k p x : ℝ} (h0 : 0 < p) (h1 : p < 1) (hk : c' p = k) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ p) : k * x - c x < k * p - c p := by
  have := h.tangent h0 h1 hx0 hx1 hne
  rw [hk] at this
  linarith

theorem le_max {k p x : ℝ} (h0 : 0 < p) (h1 : p < 1) (hk : c' p = k) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    k * x - c x ≤ k * p - c p := by
  rcases eq_or_ne x p with rfl | hne
  · exact le_rfl
  · exact (h.strict_max h0 h1 hk hx0 hx1 hne).le

end AuditCost

/-- Instance: `c(p) = 1 - √(1 - p²)` satisfies all the assumptions. -/
theorem auditCost_circle :
    AuditCost (fun p => 1 - √(1 - p ^ 2)) (fun p => p / √(1 - p ^ 2)) := by
  have hpos : ∀ p : ℝ, 0 < p → p < 1 → 0 < 1 - p ^ 2 := fun p h0 h1 => by nlinarith
  refine ⟨by simp, by fun_prop, fun p h0 h1 => ?_, fun p hp q hq hpq => ?_, ?_, ?_⟩
  · have h2 := hpos p h0 h1
    have h3 : HasDerivAt (fun p : ℝ => 1 - p ^ 2) (-(2 * p)) p := by
      have := (hasDerivAt_pow 2 p).const_sub 1
      exact this.congr_deriv (by push_cast; ring)
    refine ((h3.sqrt h2.ne').const_sub 1).congr_deriv ?_
    have := Real.sqrt_pos.2 h2
    field_simp
  · have h2 := hpos q hq.1 hq.2
    exact div_lt_div₀ hpq (Real.sqrt_le_sqrt (by nlinarith [hp.1])) hq.1.le (Real.sqrt_pos.2 h2)
  · have : ContinuousAt (fun p : ℝ => p / √(1 - p ^ 2)) 0 :=
      continuousAt_id.div (by fun_prop) (by simp)
    have h2 := this.tendsto
    simp only [zero_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : Filter.Tendsto (fun p : ℝ => √(1 - p ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun p : ℝ => √(1 - p ^ 2)) 1 := by fun_prop
        have h2 := this.tendsto
        simp only [one_pow, sub_self, Real.sqrt_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p hp
        exact Real.sqrt_pos.2 (hpos p hp.1 hp.2)
    have h2 : Filter.Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    refine (h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)).congr fun p => ?_
    rw [Function.comp_apply, div_eq_mul_inv]

/-- **The Revelation Principle with audit** (Laffont-Martimort, p. 128). In an arbitrary mechanism
with message space `M` a report `m` leads to the transfer `t m`, the output `q m`, an audit with
probability `p m`, and a punishment `P θ m` in `[0, l]` if the audit reveals the type `θ`. If `s` is
an optimal reporting strategy, there is a direct mechanism with the same outputs and audit
probabilities, with punishments at most `l` that are zero after a truthful report, in which
truth-telling is optimal and every type gets the same utility. -/
theorem claim_3_audit_revelation {Θ M : Type*} (cost : Θ → ℝ) (t q p : M → ℝ) (P : Θ → M →
  ℝ) (l : ℝ)
    (hP : ∀ θ m, 0 ≤ P θ m ∧ P θ m ≤ l) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) (s : Θ → M)
    (hs : ∀ θ m, t m - cost θ * q m - p m * P θ m ≤
      t (s θ) - cost θ * q (s θ) - p (s θ) * P θ (s θ)) :
    ∃ (T : Θ → ℝ) (R : Θ → Θ → ℝ), (∀ θ, R θ θ = 0) ∧ (∀ θ θ', R θ θ' ≤ l) ∧
      (∀ θ, T θ ≤ t (s θ)) ∧
      ∀ θ, T θ - cost θ * q (s θ) = t (s θ) - cost θ * q (s θ) - p (s θ) * P θ (s θ) ∧
        ∀ θ', T θ' - cost θ * q (s θ') - p (s θ') * R θ θ' ≤ T θ - cost θ * q (s θ) := by
  refine ⟨fun θ => t (s θ) - p (s θ) * P θ (s θ), fun θ θ' => P θ (s θ') - P θ' (s θ'),
    fun θ => sub_self _, fun θ θ' => ?_, fun θ => ?_, fun θ => ⟨by ring, fun θ' => ?_⟩⟩
  · linarith [(hP θ (s θ')).2, (hP θ' (s θ')).1]
  · linarith [mul_nonneg (hp (s θ)).1 (hP θ (s θ)).1]
  · have := hs θ (s θ')
    simp only
    linarith

/-- An audit mechanism in rents and outputs, p. 127. `pe`, `pi` are the probabilities of auditing a
report "efficient", "inefficient"; `Pe` is the punishment of an efficient agent who lies (it applies
after the report "inefficient") and `Pi` that of an inefficient agent who lies. -/
structure AuditMechanism where
  Ue : ℝ
  qe : ℝ
  pe : ℝ
  Pe : ℝ
  Ui : ℝ
  qi : ℝ
  pi : ℝ
  Pi : ℝ

/-- The upper bounds on the punishments `Pe` and `Pi` as functions of the mechanism. -/
structure Punishments where
  e : AuditMechanism → ℝ
  i : AuditMechanism → ℝ

/-- (3.87) and (3.88): exogenous punishments. -/
def Punishments.exogenous (l : ℝ) : Punishments := ⟨fun _ => l, fun _ => l⟩

/-- (3.89) and (3.90): a lying agent can lose at most his benefit from the lie, `t̄ - θ q̄ = Ū + Δθ
q̄` and `t - θ̄ q = U - Δθ q`. -/
def Punishments.endogenous (B : BasicModel) : Punishments :=
  ⟨fun K => K.Ui + B.Δθ * K.qi, fun K => K.Ue - B.Δθ * K.qe⟩

/-- Incentive-feasible audit mechanisms: nonnegative outputs, probabilities, (3.85), (3.86), the
bounds on punishments, (3.91), (3.92). -/
def AuditFeasible (B : BasicModel) (R : Punishments) (K : AuditMechanism) : Prop :=
  ((0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (0 ≤ K.pe ∧ K.pe ≤ 1) ∧ (0 ≤ K.pi ∧ K.pi ≤ 1)) ∧
    (K.Ui + B.Δθ * K.qi - K.pi * K.Pe ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe - K.pe * K.Pi ≤ K.Ui) ∧
    (K.Pe ≤ R.e K ∧ K.Pi ≤ R.i K) ∧ 0 ≤ K.Ue ∧ 0 ≤ K.Ui

/-- The principal's expected payoff net of the audit costs. -/
def auditPayoff (B : BasicModel) (c : ℝ → ℝ) (K : AuditMechanism) : ℝ :=
  B.ν * (B.S K.qe - B.θL * K.qe - K.Ue - c K.pe) +
    (1 - B.ν) * (B.S K.qi - B.θH * K.qi - K.Ui - c K.pi)

variable {B : BasicModel} {c c' : ℝ → ℝ}

/-! ## Exogenous punishments -/

/-- **Exogenous punishments: sufficiency of the Kuhn-Tucker conditions.** Let `0 < m ≤ ν` (the
multiplier of the constraints on the efficient type's rent) and let `y`, `p` satisfy `S'(y) = θ̄ + m
Δθ/(1 - ν)` (as a maximiser), `c'(p) = m l/(1 - ν)`, `Δθ y - l p ≥ 0` with complementary slackness.
Then a mechanism is optimal iff it is feasible with `q = q*`, `q̄ = y`, `p̄ = p`, `p = 0`, `Ū = 0`,
`U = Δθ y - l p`; and such a mechanism exists. In every optimal mechanism the punishment `P` is
maximal. -/
theorem audit_exogenous (hc : AuditCost c c') {l m y p : ℝ} (hm : 0 < m)
    (hmν : m ≤ B.ν) (hy : OutputMax (fun x => B.S x - (B.θH + m * B.Δθ / (1 - B.ν)) * x) y)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : c' p = m * l / (1 - B.ν)) (hU : 0 ≤ B.Δθ * y - l * p)
    (hcs : (B.ν - m) * (B.Δθ * y - l * p) = 0) :
    (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
      AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * y - l * p) ∧
    IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c)
      ⟨B.Δθ * y - l * p, B.qL, 0, l, 0, y, p, l⟩ ∧
    ∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K → K.Pe = l := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hyL : y ≤ B.qL := by
    refine (conc_anti B.surplus.concaveFn ?_ B.qH_spec hy).trans
      (BasicModel.claim_2_firstBest_order (M := B)).1
    have := div_nonneg (mul_pos hm hD).le hn.le
    linarith
  set V := B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S y - B.θH * y - c p) -
    B.ν * (B.Δθ * y - l * p) with hV
  have e1 : ∀ x, (1 - B.ν) * (B.S x - (B.θH + m * B.Δθ / (1 - B.ν)) * x) =
      (1 - B.ν) * (B.S x - B.θH * x) - m * (B.Δθ * x) := by intro x; field_simp; ring
  have e2 : ∀ x, (1 - B.ν) * (m * l / (1 - B.ν) * x - c x) =
      m * (l * x) - (1 - B.ν) * c x := by intro x; field_simp
  have bound : ∀ K, AuditFeasible B (.exogenous l) K → auditPayoff B c K ≤ V ∧
      (V ≤ auditPayoff B c K → (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * y - l * p) := by
    rintro K ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩, ⟨b1, -⟩, ⟨b2, -⟩, b3, b4⟩
    change K.Pe ≤ l at b2
    have r1 := mul_le_mul_of_nonneg_left b2 a5
    have r2 : K.Ui + B.Δθ * K.qi - l * K.pi ≤ K.Ue := by linarith
    have r3 := mul_le_mul_of_nonneg_left r2 hm.le
    have r4 := mul_nonneg (sub_nonneg.2 hmν) b3
    have q1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe a1) hν.le
    have q2 := mul_le_mul_of_nonneg_left (hy.2 K.qi a2) hn.le
    have q3 := mul_le_mul_of_nonneg_left (hc.le_max hp0 hp1 hp a5 a6) hn.le
    have q4 := mul_nonneg hν.le (hc.nonneg a3 a4)
    have q5 := mul_nonneg hn.le b4
    have q6 := mul_nonneg hm.le b4
    simp only at q1 q2
    rw [e1, e1] at q2
    rw [e2, e2] at q3
    unfold auditPayoff
    refine ⟨by linarith, fun he => ?_⟩
    have c1 : K.qe = B.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec a1 hne) hν
      linarith
    have c2 : K.qi = y := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn hy a2 hne) hn
      rw [e1, e1] at this
      linarith
    have c3 : K.pi = p := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (hc.strict_max hp0 hp1 hp a5 a6 hne) hn
      rw [e2, e2] at this
      linarith
    have c4 : K.pe = 0 := by
      by_contra hne
      have := mul_pos hν (hc.pos (lt_of_le_of_ne a3 (Ne.symm hne)) a4)
      linarith
    have c5 : K.Ui = 0 := by
      by_contra hne
      have := mul_pos hn (lt_of_le_of_ne b4 (Ne.symm hne))
      linarith
    rw [c1, c2, c3, c4, c5, hc.zero] at he
    rw [c2, c3, c5] at r2
    refine ⟨⟨c1, c2⟩, ⟨c4, c3⟩, c5, le_antisymm (le_of_mul_le_mul_left ?_ hν) (by linarith)⟩
    linarith
  have hf : AuditFeasible B (.exogenous l) ⟨B.Δθ * y - l * p, B.qL, 0, l, 0, y, p, l⟩ := by
    refine ⟨⟨⟨B.qL_nonneg, hy.1⟩, ⟨le_rfl, zero_le_one⟩, hp0.le, hp1.le⟩, ⟨?_, ?_⟩,
      ⟨le_rfl, le_rfl⟩, hU, le_rfl⟩
    · simp only; linarith
    · have hl : 0 < l := by
        have := hc.marginal_pos hp0 hp1
        rw [hp, div_pos_iff_of_pos_right hn] at this
        exact (mul_pos_iff_of_pos_left hm).1 this
      have := mul_pos hl hp0
      have := mul_le_mul_of_nonneg_left hyL hD.le
      simp only; linarith
  have hv : auditPayoff B c ⟨B.Δθ * y - l * p, B.qL, 0, l, 0, y, p, l⟩ = V := by
    unfold auditPayoff; simp only [hc.zero]; rw [hV]; ring
  have key : ∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
      AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * y - l * p := by
    intro K
    constructor
    · intro hK
      have := hK.2 _ hf
      rw [hv] at this
      exact ⟨hK.1, (bound K hK.1).2 this⟩
    · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩
      refine ⟨h1, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
      unfold auditPayoff
      rw [h2, h3, h4, h5, h6, h7, hc.zero, hV]; ring
  refine ⟨key, (key _).2 ⟨hf, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, fun K hK => ?_⟩
  obtain ⟨⟨-, ⟨b1, -⟩, ⟨b2, -⟩, -⟩, ⟨-, h3⟩, ⟨-, h5⟩, h6, h7⟩ := (key K).1 hK
  rw [h3, h5, h6, h7] at b1
  exact le_antisymm b2 (le_of_mul_le_mul_left (by linarith) hp0)

/-- **Proposition 3.6, exogenous punishments** (Laffont-Martimort, pp. 129-131). For `l > 0` let `p`
be the solution of (3.96), `c'(p) = ν l/(1 - ν)`, and assume `l p ≤ Δθ q̄SB` (with `<`, (3.91) is
slack). The optimal mechanisms are the feasible ones with `q = q*`, `q̄ = q̄SB` as without audit, no
audit of the efficient type, `p̄ = p`, `Ū = 0` and `U = Δθ q̄SB - l p`; one exists, and `P = l`. -/
theorem proposition_3_6_exogenous (hc : AuditCost c c') {l p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : c' p = B.ν / (1 - B.ν) * l) (hU : l * p ≤ B.Δθ * B.qSB) :
    (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
      AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = B.qSB) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * B.qSB - l * p) ∧
    (∃ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K) ∧
    (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K → K.Pe = l) ∧
    (0 < B.qSB → B.S' B.qSB = B.θH + B.ν / (1 - B.ν) * B.Δθ) := by
  have hs : OutputMax (fun x => B.S x - (B.θH + B.ν * B.Δθ / (1 - B.ν)) * x) B.qSB := by
    have := B.qSB_spec
    unfold BasicModel.cV at this
    rwa [div_mul_eq_mul_div] at this
  obtain ⟨h1, h2, h3⟩ := audit_exogenous hc B.ν_pos le_rfl hs hp0 hp1
    (hp.trans (div_mul_eq_mul_div _ _ _)) (sub_nonneg.2 hU) (by rw [sub_self, zero_mul])
  exact ⟨h1, ⟨_, h2⟩, h3, fun h => (conc_iff_foc B.surplus.concaveFn h).1 B.qSB_spec⟩

/-- **Exogenous punishments when (3.91) binds** (Laffont-Martimort, pp. 130-131, stated there in
words). Let `p` solve (3.96) and suppose `Δθ q̄SB < l p` and `q̄* > 0`. The optimal mechanisms leave
no rent, `U = Ū = 0`; the output `y` and the audit probability `r` are given by `Δθ y = l r` and
`S'(y) = θ̄ + (Δθ/l) c'(r)`; the output distortion is smaller, `q̄SB < y < q̄*`, and the probability
of audit is lower, `r < p`. -/
theorem proposition_3_6_exogenous_binding (hc : AuditCost c c') {l p : ℝ} (hl : 0 < l) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : c' p = B.ν / (1 - B.ν) * l) (hU : B.Δθ * B.qSB < l * p) (hH : 0 < B.qH) :
    ∃ y r, (B.Δθ * y = l * r ∧ B.S' y = B.θH + B.Δθ / l * c' r) ∧ (B.qSB < y ∧ y < B.qH) ∧
      (0 < r ∧ r < p) ∧
      (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
        AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = r) ∧
          K.Ui = 0 ∧ K.Ue = 0) ∧
      (∃ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K) ∧
      ∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K → K.Pe = l := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hS := B.surplus.concaveFn
  set k := l / B.Δθ with hk
  have k0 : 0 < k := div_pos hl hD
  have hWH : 0 < B.S B.qH - B.θH * B.qH := by
    have := conc_strict hS B.qH_spec le_rfl hH.ne
    simpa [B.surplus.zero] using this
  let f : ℝ → ℝ := fun x => B.S (k * x) - B.θH * (k * x)
  have hfc : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    exact hS.cont.comp (by fun_prop) fun x hx => mul_nonneg k0.le hx.1
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, le_rfl, zero_le_one⟩ (hfc.sub hc.cont)
  obtain ⟨r0, r1⟩ := hc.interior (f := f) (a := k * ((B.S B.qH - B.θH * B.qH) / B.qH))
    (r := B.qH / k) (M := B.S' (k * (1 / 2)) * k) hr (fun x x0 x1 => hmax (a := x) ⟨x0, x1⟩)
    (by positivity) (by positivity) (fun x x0 x1 => by
      have a1 : 0 < k * x := by positivity
      have a2 : k * x < B.qH := (lt_div_iff₀' k0).1 x1
      have a3 := (hS.sub_linear B.θH).strictConcaveOn.concaveOn.2 hH.le
        (Set.self_mem_Ici (a := (0 : ℝ))) (show 0 ≤ k * x / B.qH by positivity)
        (sub_nonneg.2 ((div_le_one hH).2 a2.le)) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, B.surplus.zero, sub_zero] at a3
      rw [div_mul_cancel₀ _ hH.ne'] at a3
      simp only [f, mul_zero, B.surplus.zero, sub_zero]
      calc _ = k * x / B.qH * (B.S B.qH - B.θH * B.qH) := by ring
        _ ≤ _ := a3) fun x x0 x1 => by
      have a0 : 0 < k * x := mul_pos k0 (by linarith)
      have a1 := hS.le_tangent a0 (show (0 : ℝ) ≤ k * 1 by linarith)
      have a2 : B.S' (k * x) ≤ B.S' (k * (1 / 2)) :=
        hS.anti.antitoneOn (show 0 < k * (1 / 2) by positivity) a0
          (mul_le_mul_of_nonneg_left x0 k0.le)
      have a3 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ k * (1 - x) by
        exact mul_nonneg k0.le (by linarith))
      have a4 := mul_nonneg B.θH_pos.le (mul_nonneg k0.le (sub_nonneg.2 x1.le))
      simp only [f]
      linarith
  have hy0 : 0 < k * r := mul_pos k0 r0
  have hfoc : c' r = (B.S' (k * r) - B.θH) * k := by
    have hl : IsLocalMax (fun x => f x - c x) r := by
      filter_upwards [Ioo_mem_nhds r0 r1] with x hx using hmax (a := x) ⟨hx.1.le, hx.2.le⟩
    have d1 : HasDerivAt (fun x => k * x) k r := by simpa using (hasDerivAt_id' r).const_mul k
    have d2 : HasDerivAt f ((B.S' (k * r) - B.θH) * k) r :=
      ((hS.sub_linear B.θH).deriv _ hy0).comp r d1
    have := hl.hasDerivAt_eq_zero (d2.sub (hc.deriv r r0 r1))
    linarith
  set m := (1 - B.ν) * c' r / l with hm
  have hm0 : 0 < m := div_pos (mul_pos hn (hc.marginal_pos r0 r1)) hl
  have e1 : B.S' (k * r) = B.θH + m * B.Δθ / (1 - B.ν) := by
    have : m * B.Δθ / (1 - B.ν) = c' r / k := by rw [hm, hk]; field_simp
    rw [this, hfoc]; field_simp; ring
  have e2 : c' r = m * l / (1 - B.ν) := by rw [hm]; field_simp
  have e3 : B.Δθ * (k * r) = l * r := by rw [hk]; field_simp
  clear_value m
  have hmax2 := (conc_iff_foc hS hy0).2 e1
  have hmν : m < B.ν := by
    by_contra hcon
    rw [not_lt] at hcon
    have b1 : p ≤ r := by
      refine (hc.mono.le_iff_le ⟨hp0, hp1⟩ ⟨r0, r1⟩).1 ?_
      rw [hp, e2, div_mul_eq_mul_div]
      gcongr
    have b2 : k * r ≤ B.qSB := by
      refine conc_anti hS ?_ B.qSB_spec hmax2
      unfold BasicModel.cV
      rw [div_mul_eq_mul_div]
      gcongr
    have b3 := mul_le_mul_of_nonneg_left b2 hD.le
    have b4 := mul_le_mul_of_nonneg_left b1 hl.le
    linarith
  obtain ⟨h1, h2, h3⟩ := audit_exogenous hc hm0 hmν.le hmax2 r0 r1 e2
    (by rw [e3, sub_self]) (by rw [e3, sub_self, mul_zero])
  rw [e3, sub_self] at h1 h2
  refine ⟨k * r, r, ⟨e3, ?_⟩, ⟨?_, ?_⟩, ⟨r0, ?_⟩, h1, ⟨_, h2⟩, h3⟩
  · rw [hfoc, hk]; field_simp; ring
  · by_contra hcon
    rw [not_lt] at hcon
    have := conc_strictAnti hS (c := B.θH + m * B.Δθ / (1 - B.ν)) (d := B.cV) (by
      unfold BasicModel.cV
      rw [div_mul_eq_mul_div]
      gcongr) hmax2 B.qSB_spec hy0
    linarith
  · refine conc_strictAnti hS ?_ B.qH_spec hmax2 hH
    have : 0 < m * B.Δθ / (1 - B.ν) := by positivity
    linarith
  · refine (hc.mono.lt_iff_lt ⟨r0, r1⟩ ⟨hp0, hp1⟩).1 ?_
    rw [hp, e2, div_mul_eq_mul_div]
    gcongr

/-! ## Endogenous punishments -/

/-- The part of the reduced problem (P') that depends on the inefficient type's output and audit
probability, with endogenous punishments. -/
def endogenousValue (B : BasicModel) (c : ℝ → ℝ) (y p : ℝ) : ℝ :=
  (1 - B.ν) * (B.S y - B.θH * y - c p) - B.ν * ((1 - p) * (B.Δθ * y))

/-- `(y, p)` maximises the reduced problem over `y ≥ 0`, `0 ≤ p ≤ 1`. -/
def EndogenousMax (B : BasicModel) (c : ℝ → ℝ) (y p : ℝ) : Prop :=
  (0 ≤ y ∧ 0 ≤ p ∧ p ≤ 1) ∧ ∀ y' p', 0 ≤ y' → 0 ≤ p' → p' ≤ 1 →
    endogenousValue B c y' p' ≤ endogenousValue B c y p

/-- Outputs above `q̄*` are not better than `q̄*`, and worse unless equal. -/
theorem endogenousValue_cut {y p : ℝ} (h1 : p ≤ 1) (hy : B.qH < y) :
    endogenousValue B c y p < endogenousValue B c B.qH p := by
  have a := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec
    (B.qH_nonneg.trans hy.le) hy.ne') B.one_sub_ν_pos
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.le
    B.Δθ_pos.le) (sub_nonneg.2 h1)) B.ν_pos.le
  unfold endogenousValue; linarith

theorem endogenousMax_exists (hc : AuditCost c c') : ∃ y p, EndogenousMax B c y p := by
  have hcont : ContinuousOn (fun x : ℝ × ℝ => endogenousValue B c x.1 x.2)
      (Set.Icc 0 B.qH ×ˢ Set.Icc 0 1) := by
    unfold endogenousValue
    have h1 : ContinuousOn (fun x : ℝ × ℝ => B.S x.1) (Set.Icc 0 B.qH ×ˢ Set.Icc 0 1) :=
      B.surplus.concaveFn.cont.comp continuousOn_fst fun x hx => hx.1.1
    have h2 : ContinuousOn (fun x : ℝ × ℝ => c x.2) (Set.Icc 0 B.qH ×ˢ Set.Icc 0 1) :=
      hc.cont.comp continuousOn_snd fun x hx => hx.2
    refine ContinuousOn.sub (continuousOn_const.mul ((h1.sub ?_).sub h2)) ?_
    · fun_prop
    · fun_prop
  obtain ⟨⟨y, p⟩, ⟨hy, hp⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, B.qH_nonneg⟩, le_rfl, zero_le_one⟩ hcont
  refine ⟨y, p, ⟨hy.1, hp.1, hp.2⟩, fun y' p' h1 h2 h3 => ?_⟩
  rcases le_or_gt y' B.qH with h | h
  · exact hmax (a := (y', p')) ⟨⟨h1, h⟩, h2, h3⟩
  · exact (endogenousValue_cut h3 h).le.trans
      (hmax (a := (B.qH, p')) ⟨⟨B.qH_nonneg, le_rfl⟩, h2, h3⟩)

/-- **Endogenous punishments, complete characterisation** (Laffont-Martimort, pp. 129-130). A
mechanism is optimal iff it is feasible, `q = q*`, the efficient type is not audited, `Ū = 0`,
`U = (1 - p̄) Δθ q̄`, and `(q̄, p̄)` maximises the reduced problem. An optimal mechanism exists. -/
theorem proposition_3_6_endogenous_optimal_iff (hc : AuditCost c c') :
    (∀ K, IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K ↔
      AuditFeasible B (.endogenous B) K ∧ (K.qe = B.qL ∧ K.pe = 0) ∧
        (K.Ui = 0 ∧ K.Ue = (1 - K.pi) * (B.Δθ * K.qi)) ∧ EndogenousMax B c K.qi K.pi) ∧
    ∃ K, IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  obtain ⟨y, p, ⟨y0, p0, p1⟩, hmax⟩ := endogenousMax_exists (B := B) hc
  have hyL : y ≤ B.qL := by
    refine (not_lt.1 fun h => ?_ : y ≤ B.qH).trans (BasicModel.claim_2_firstBest_order (M := B)).1
    exact absurd (hmax B.qH p B.qH_nonneg p0 p1) (not_le.2 (endogenousValue_cut p1 h))
  set V := B.ν * (B.S B.qL - B.θL * B.qL) + endogenousValue B c y p with hV
  have bound : ∀ K, AuditFeasible B (.endogenous B) K → auditPayoff B c K ≤ V ∧
      (V ≤ auditPayoff B c K → (K.qe = B.qL ∧ K.pe = 0) ∧
        (K.Ui = 0 ∧ K.Ue = (1 - K.pi) * (B.Δθ * K.qi)) ∧ EndogenousMax B c K.qi K.pi) := by
    rintro K ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩, ⟨b1, -⟩, ⟨b2, -⟩, b3, b4⟩
    change K.Pe ≤ K.Ui + B.Δθ * K.qi at b2
    have r1 := mul_le_mul_of_nonneg_left b2 a5
    have r0 := mul_nonneg (sub_nonneg.2 a6) b4
    have r2 : (1 - K.pi) * (B.Δθ * K.qi) ≤ K.Ue := by linarith
    have r3 := mul_le_mul_of_nonneg_left r2 hν.le
    have q1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe a1) hν.le
    have q2 := hmax K.qi K.pi a2 a5 a6
    have q4 := mul_nonneg hν.le (hc.nonneg a3 a4)
    have q5 := mul_nonneg hn.le b4
    simp only at q1
    have q6 : auditPayoff B c K ≤ B.ν * (B.S B.qL - B.θL * B.qL) + endogenousValue B c K.qi K.pi :=
      by
      unfold auditPayoff endogenousValue; linarith
    refine ⟨by linarith, fun he => ?_⟩
    have c0 : endogenousValue B c K.qi K.pi = endogenousValue B c y p := by linarith
    have he' : B.ν * (B.S B.qL - B.θL * B.qL) + endogenousValue B c K.qi K.pi ≤
      auditPayoff B c K := by rw [c0]; exact he
    unfold auditPayoff endogenousValue at he'
    have c1 : K.qe = B.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec a1 hne) hν
      linarith
    have c4 : K.pe = 0 := by
      by_contra hne
      have := mul_pos hν (hc.pos (lt_of_le_of_ne a3 (Ne.symm hne)) a4)
      linarith
    have c5 : K.Ui = 0 := by
      by_contra hne
      have := mul_pos hn (lt_of_le_of_ne b4 (Ne.symm hne))
      linarith
    rw [c1, c4, c5, hc.zero] at he'
    exact ⟨⟨c1, c4⟩, ⟨c5, le_antisymm (le_of_mul_le_mul_left (by linarith) hν) r2⟩,
      ⟨a2, a5, a6⟩, fun y' p' h1 h2 h3 => (hmax y' p' h1 h2 h3).trans c0.ge⟩
  let K₀ : AuditMechanism := ⟨(1 - p) * (B.Δθ * y), B.qL, 0, B.Δθ * y, 0, y, p,
    (1 - p) * (B.Δθ * y) - B.Δθ * B.qL⟩
  have hf : AuditFeasible B (.endogenous B) K₀ := by
    have m0 := mul_nonneg hD.le y0
    have m1 := mul_nonneg p0 m0
    have m2 := mul_le_mul_of_nonneg_left hyL hD.le
    refine ⟨⟨⟨B.qL_nonneg, y0⟩, ⟨le_rfl, zero_le_one⟩, p0, p1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, le_rfl⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith
    · change B.Δθ * y ≤ 0 + B.Δθ * y; linarith
    · exact le_rfl
    · exact mul_nonneg (sub_nonneg.2 p1) m0
  have hv : auditPayoff B c K₀ = V := by
    unfold auditPayoff; simp only [K₀, hc.zero]; rw [hV]; unfold endogenousValue; ring
  refine ⟨fun K => ⟨fun hK => ?_, ?_⟩, K₀, hf, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩
  · have := hK.2 _ hf
    rw [hv] at this
    exact ⟨hK.1, (bound K hK.1).2 this⟩
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    refine ⟨h1, fun K' hK' => (bound K' hK').1.trans ?_⟩
    have := h6.2 y p y0 p0 p1
    have e : auditPayoff B c K = B.ν * (B.S B.qL - B.θL * B.qL) +
        endogenousValue B c K.qi K.pi := by
      unfold auditPayoff; rw [h2, h3, h4, h5, hc.zero]; unfold endogenousValue; ring
    rw [e]; linarith

/-- **Proposition 3.6, endogenous punishments, with (3.93), (3.95), (3.97)** (Laffont-Martimort,
pp. 129-130). At every optimal mechanism in which the inefficient type produces, in particular
whenever `q̄SB > 0`: the punishment is maximal, `P = Δθ q̄`; the inefficient type is audited with a
probability in `(0, 1)` given by (3.97); (3.95) holds; and `q̄SB ≤ q̄ < q̄*`, with `q̄SB < q̄` if
`q̄SB > 0`. -/
theorem proposition_3_6_endogenous (hc : AuditCost c c') {K : AuditMechanism}
    (hK : IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K) :
    (K.qe = B.qL ∧ K.pe = 0) ∧ (B.qSB ≤ K.qi ∧ (0 < B.qSB → B.qSB < K.qi)) ∧
    (0 < K.qi → K.Pe = B.Δθ * K.qi ∧ (0 < K.pi ∧ K.pi < 1) ∧ K.qi < B.qH ∧
      B.S' K.qi = B.θH + B.ν / (1 - B.ν) * ((1 - K.pi) * B.Δθ) ∧
      c' K.pi = B.ν / (1 - B.ν) * (B.Δθ * K.qi)) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hS := B.surplus.concaveFn
  obtain ⟨hf, h1, ⟨h2, h3⟩, ⟨y0, p0, p1⟩, hmax⟩ :=
    ((proposition_3_6_endogenous_optimal_iff hc).1 K).1 hK
  have hy : OutputMax (fun x => B.S x - (B.θH + B.ν / (1 - B.ν) * ((1 - K.pi) * B.Δθ)) * x)
      K.qi := by
    refine ⟨y0, fun x hx => le_of_mul_le_mul_left ?_ hn⟩
    have e : ∀ x, (1 - B.ν) * (B.S x - (B.θH + B.ν / (1 - B.ν) * ((1 - K.pi) * B.Δθ)) * x) =
        endogenousValue B c x K.pi + (1 - B.ν) * c K.pi := by
      intro x; unfold endogenousValue; field_simp; ring
    simp only
    rw [e, e]
    linarith [hmax x K.pi hx p0 p1]
  have ho := B.odds_pos
  have hle : B.qSB ≤ K.qi := by
    refine conc_anti hS ?_ hy B.qSB_spec
    unfold BasicModel.cV
    have := mul_nonneg ho.le (mul_nonneg p0 hD.le)
    linarith
  have main : 0 < K.qi → 0 < K.pi ∧ K.pi < 1 ∧ c' K.pi = B.ν / (1 - B.ν) * (B.Δθ * K.qi) := by
    intro hq
    obtain ⟨r, r0, r1, hr⟩ := hc.exists_foc (mul_pos ho (mul_pos hD hq))
    have : K.pi = r := by
      by_contra hne
      have a := mul_lt_mul_of_pos_left (hc.strict_max r0 r1 hr p0 p1 hne) hn
      have b := hmax K.qi r y0 r0.le r1.le
      have e : ∀ x, (1 - B.ν) * (B.ν / (1 - B.ν) * (B.Δθ * K.qi) * x - c x) =
          endogenousValue B c K.qi x - (1 - B.ν) * (B.S K.qi - B.θH * K.qi) +
            B.ν * (B.Δθ * K.qi) := by
        intro x; unfold endogenousValue; field_simp; ring
      rw [e, e] at a
      linarith
    rw [this]; exact ⟨r0, r1, hr⟩
  refine ⟨h1, ⟨hle, fun h => ?_⟩, fun hq => ?_⟩
  · have hq := h.trans_le hle
    obtain ⟨a1, a2, -⟩ := main hq
    refine conc_strictAnti hS ?_ hy B.qSB_spec hq
    unfold BasicModel.cV
    have := mul_pos ho (mul_pos a1 hD)
    linarith
  · obtain ⟨a1, a2, a3⟩ := main hq
    have hH : 0 < B.qH := by
      refine hq.trans_le (conc_anti hS ?_ B.qH_spec hy)
      have := mul_pos ho (mul_pos (sub_pos.2 a2) hD)
      linarith
    refine ⟨?_, ⟨a1, a2⟩, ?_, (conc_iff_foc hS hq).1 hy, a3⟩
    · obtain ⟨-, ⟨b1, -⟩, ⟨b2, -⟩, -⟩ := hf
      change K.Pe ≤ K.Ui + B.Δθ * K.qi at b2
      rw [h2, zero_add] at b1 b2
      rw [h3] at b1
      exact le_antisymm b2 (le_of_mul_le_mul_left (by linarith) a1)
    · refine conc_strictAnti hS ?_ B.qH_spec hy hH
      have := mul_pos ho (mul_pos (sub_pos.2 a2) hD)
      linarith

/-- **The commitment assumption** (Laffont-Martimort, p. 131). At an optimal mechanism with
endogenous punishments and `q̄ > 0`, not carrying out the audit after the report "inefficient" would
raise the principal's payoff by `(1 - ν) c(p̄) > 0`; but if the efficient type anticipates that, he
gains from lying: (3.85) with `p̄ = 0` fails. -/
theorem claim_3_audit_commitment (hc : AuditCost c c') {K : AuditMechanism}
    (hK : IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K) (hq : 0 < K.qi) :
    auditPayoff B c { K with pi := 0 } = auditPayoff B c K + (1 - B.ν) * c K.pi ∧
      0 < (1 - B.ν) * c K.pi ∧ K.Ue < K.Ui + B.Δθ * K.qi := by
  obtain ⟨-, ⟨a1, a2⟩, -⟩ := (proposition_3_6_endogenous hc hK).2.2 hq
  obtain ⟨-, -, ⟨h2, h3⟩, -⟩ := ((proposition_3_6_endogenous_optimal_iff hc).1 K).1 hK
  refine ⟨?_, mul_pos B.one_sub_ν_pos (hc.pos a1 a2.le), ?_⟩
  · unfold auditPayoff; simp only [hc.zero]; ring
  · rw [h2, h3]
    have := mul_pos a1 (mul_pos B.Δθ_pos hq)
    linarith

/-- Concrete instance for both kinds of punishments: `S(q) = 2√q`, costs 1 and 2, `ν = 1/2`,
`c(p) = 1 - √(1 - p²)`. With `l = 1/10` the optimal mechanism with exogenous punishments has the
output `q̄SB = 1/9` and a positive rent; with endogenous punishments the optimal output exceeds
`1/9`. -/
theorem claim_3_audit_instance : let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let c : ℝ → ℝ := fun p => 1 - √(1 - p ^ 2)
    (∃ K, IsBest (AuditFeasible B (.exogenous (1 / 10))) (auditPayoff B c) K ∧ K.qi = 1 / 9 ∧
      0 < K.Ue ∧ 0 < K.pi) ∧
    ∃ K, IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K ∧ 1 / 9 < K.qi ∧
      0 < K.pi := by
  intro B c
  have hc := auditCost_circle
  have hD : B.Δθ = 1 := by norm_num [B, BasicModel.sqrtModel, BasicModel.Δθ]
  have hν : B.ν = 1 / 2 := rfl
  have hH : B.θH = 2 := rfl
  have hq : B.qSB = 1 / 9 := by
    refine conc_eq_of_foc B.surplus.concaveFn (by norm_num) ?_
    change 1 / √(1 / 9) = B.cV
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold BasicModel.cV; rw [hD, hH, hν]; norm_num
  constructor
  · obtain ⟨p, p0, p1, hp⟩ := hc.exists_foc (k := B.ν / (1 - B.ν) * (1 / 10)) (by
      rw [hν]; norm_num)
    obtain ⟨h1, ⟨K, hK⟩, -⟩ := proposition_3_6_exogenous (B := B) hc p0 p1 hp (by
      rw [hD, hq]; linarith)
    obtain ⟨-, ⟨-, h3⟩, ⟨-, h5⟩, -, h7⟩ := (h1 K).1 hK
    refine ⟨K, hK, h3.trans hq, ?_, by rw [h5]; exact p0⟩
    rw [h7, hD, hq]; linarith
  · obtain ⟨K, hK⟩ := (proposition_3_6_endogenous_optimal_iff (B := B) hc).2
    obtain ⟨-, ⟨-, h2⟩, h3⟩ := proposition_3_6_endogenous hc hK
    have h4 := h2 (by rw [hq]; norm_num)
    rw [hq] at h4
    exact ⟨K, hK, h4, (h3 (by linarith)).2.1.1⟩

end Incentives.ParticipationConstraints
