/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.StaticApproaches
import TIOShortRunPriceCompetition.RationingRules
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Order.Compact

/-!
# Efficient market sharing with asymmetric costs (Tirole, Exercise 6.1, pp. 242, 271-272)

Tirole's Exercise 6.1*** (§6.1.3, p. 242) and its answer (pp. 271-272, Figure 6.7). Two firms
with unit costs `c₁ < c₂` may not make side payments. Given a profit target `Π̄²` for firm 2,
an efficient market-sharing allocation is a common price `p` and shares `s₁ + s₂ = 1` maximising
`Π¹ = (p − c₁)s₁D(p)` subject to `Π² = (p − c₂)s₂D(p) ≥ Π̄²` (6.1). Write
`Φᵢ(p) = (p − cᵢ)D(p)` (`saIndustryProfit` of `StaticApproaches`).

The setting `MsSetting` assumes `D` differentiable, `Φ₁` and `Φ₂` concave on `ℝ` (Tirole:
"`(p − c)D(p)` concave for all `p` and `c`", used only at `c₁`, `c₂`), `D ≥ 0` at prices up to
`c₂`, monopoly prices `pᵐ(c₁)`, `pᵐ(c₂)` (`IsSaMonopolyPrice`) and `Πᵐ(c₂) > 0`. The linear
demand `D(p) = 1 − p` with `c₁ = 0`, `c₂ = 1/2` is an instance (`msSetting_linear`).

* with side payments firm 1 would produce everything at `pᵐ(c₁)` (`exercise_6_1_contract`).
* (6.1) and the substitution of `s₁` (`eq_6_1`): for `Π̄² > 0` an allocation is efficient iff
  its price maximises `Φ₁(p)(1 − Π̄²/Φ₂(p))` on `{p : Φ₂(p) ≥ Π̄²}` and the constraint binds.
* (i) the objective is concave, hence quasi-concave, on that set (`exercise_6_1_i`); an optimum
  exists (`exercise_6_1_i_exists`); the first-order condition as printed holds at the optimum
  (`exercise_6_1_i_foc`); `pᵐ(c₁) < pᵐ(c₂)` (`exercise_6_1_i_pm`) and, for
  `0 < Π̄² < Πᵐ(c₂)`, `Φ₁' < 0 < Φ₂'` and `pᵐ(c₁) < p < pᵐ(c₂)` (`exercise_6_1_i_bounds`).
* (ii) the printed first-order condition (`exercise_6_1_ii`).
* (iii) the share formula (`exercise_6_1_iii_share`), `p` and `s₂` strictly increase with the
  target (`exercise_6_1_iii`), and the endpoints `Π̄² = 0`, `Π̄² = Πᵐ(c₂)`
  (`exercise_6_1_iii_zero`, `exercise_6_1_iii_top`).
* (iv) the Pareto frontier `Π̄² ↦ max Π¹` (`msFrontier`) is strictly convex
  (`exercise_6_1_iv`), with the envelope supporting line of slope `−Φ₁/Φ₂`
  (`exercise_6_1_iv_envelope`) and slopes increasing in the target (`exercise_6_1_iv_slope`);
  Figure 6.7 (`figure_6_7`); the drastic case `pᵐ(c₁) < c₂` (`exercise_6_1_iv_drastic`).
* (v) tossing a coin over who is monopolist beats every deterministic allocation that gives firm
  2 the same expected profit (`exercise_6_1_v`).
* (vi) with different prices and efficient rationing (Ch 5, `effResid`) a Pareto-efficient
  allocation in which both firms sell has equal prices (`exercise_6_1_vi`).

Departures (docs/corrections.md): shares are required to be nonnegative; Tirole's
second-derivative argument for quasi-concavity is replaced by a proof that the objective is
concave on the feasible set; the envelope derivative is proved in supporting-line form; (vi) is
stated for Pareto efficiency with `D` continuous.
-/

namespace TIO.DynamicPriceCompetition

open MWG.MarketPower TIO.ShortRunPriceCompetition

/-! ### The model (6.1) -/

/-- A market-sharing allocation (Tirole, Exercise 6.1, p. 242): a common price `p` and market
shares `s₁`, `s₂`; firm `i` produces `qᵢ = sᵢD(p)`. -/
structure MsAlloc where
  /-- The common price. -/
  p : ℝ
  /-- Firm 1's market share. -/
  s₁ : ℝ
  /-- Firm 2's market share. -/
  s₂ : ℝ

/-- Firm profit `(p − c)sD(p)` in a market-sharing allocation (Tirole, (6.1), p. 242). -/
def msProfit (D : ℝ → ℝ) (c p s : ℝ) : ℝ := (p - c) * s * D p

/-- Feasibility in (6.1): nonnegative shares summing to one and firm 2's profit at least the
target `tgt = Π̄²`. -/
def IsMsFeasible (D : ℝ → ℝ) (c₂ tgt : ℝ) (x : MsAlloc) : Prop :=
  0 ≤ x.s₁ ∧ 0 ≤ x.s₂ ∧ x.s₁ + x.s₂ = 1 ∧ tgt ≤ msProfit D c₂ x.p x.s₂

/-- An efficient market-sharing allocation (Tirole, (6.1), p. 242): a feasible allocation
maximising firm 1's profit. -/
def IsMsEfficient (D : ℝ → ℝ) (c₁ c₂ tgt : ℝ) (x : MsAlloc) : Prop :=
  IsMsFeasible D c₂ tgt x ∧
    ∀ y, IsMsFeasible D c₂ tgt y → msProfit D c₁ y.p y.s₁ ≤ msProfit D c₁ x.p x.s₁

/-- The objective after substituting `s₁` (Tirole, p. 271): `Φ₁(p)(1 − Π̄²/Φ₂(p))`. -/
noncomputable def msObjective (D : ℝ → ℝ) (c₁ c₂ tgt p : ℝ) : ℝ :=
  saIndustryProfit D c₁ p * (1 - tgt / saIndustryProfit D c₂ p)

/-- The assumptions of Exercise 6.1 (Tirole, p. 242): `c₁ < c₂`, `D` differentiable with
derivative `D'`, `Φᵢ(p) = (p − cᵢ)D(p)` concave, demand nonnegative at prices up to `c₂`,
monopoly prices `pm₁ = pᵐ(c₁)`, `pm₂ = pᵐ(c₂)`, and a positive monopoly profit `Πᵐ(c₂)`. -/
structure MsSetting (D D' : ℝ → ℝ) (c₁ c₂ pm₁ pm₂ : ℝ) : Prop where
  cost_lt : c₁ < c₂
  hasDeriv : ∀ p, HasDerivAt D (D' p) p
  concave₁ : ConcaveOn ℝ Set.univ (saIndustryProfit D c₁)
  concave₂ : ConcaveOn ℝ Set.univ (saIndustryProfit D c₂)
  demand_nonneg : ∀ p, p ≤ c₂ → 0 ≤ D p
  monopoly₁ : IsSaMonopolyPrice D c₁ pm₁
  monopoly₂ : IsSaMonopolyPrice D c₂ pm₂
  profit₂_pos : 0 < saIndustryProfit D c₂ pm₂

variable {D D' : ℝ → ℝ} {c₁ c₂ pm₁ pm₂ : ℝ}

theorem msProfit_eq (D : ℝ → ℝ) (c p s : ℝ) : msProfit D c p s = s * saIndustryProfit D c p := by
  unfold msProfit saIndustryProfit
  ring

/-- `Φ₁ − Φ₂ = (c₂ − c₁)D`. -/
theorem ms_phi_sub (D : ℝ → ℝ) (c₁ c₂ p : ℝ) :
    saIndustryProfit D c₁ p - saIndustryProfit D c₂ p = (c₂ - c₁) * D p := by
  unfold saIndustryProfit
  ring

/-- `Φᵢ'(p) = D(p) + (p − cᵢ)D'(p)`. -/
theorem ms_phi_hasDerivAt {d p : ℝ} (hD : HasDerivAt D d p) (c : ℝ) :
    HasDerivAt (saIndustryProfit D c) (D p + (p - c) * d) p := by
  have h := ((hasDerivAt_id p).sub_const c).mul hD
  convert h using 1
  · funext x
    simp [saIndustryProfit]
  · simp

theorem ms_continuous (S : MsSetting D D' c₁ c₂ pm₁ pm₂) : Continuous D :=
  continuous_iff_continuousAt.2 fun p => (S.hasDeriv p).continuousAt

theorem ms_phi_continuous (S : MsSetting D D' c₁ c₂ pm₁ pm₂) (c : ℝ) :
    Continuous (saIndustryProfit D c) :=
  (continuous_id.sub continuous_const).mul (ms_continuous S)

/-- Where `Φ₂ > 0`, the price exceeds `c₂` and demand is positive. -/
theorem ms_pos_of_phi₂_pos (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {p : ℝ}
    (h : 0 < saIndustryProfit D c₂ p) : c₂ < p ∧ 0 < D p := by
  have hp : c₂ < p := by
    by_contra hp
    have hp' : p ≤ c₂ := not_lt.1 hp
    have : saIndustryProfit D c₂ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (S.demand_nonneg p hp')
    linarith
  exact ⟨hp, pos_of_mul_pos_right h (sub_pos.2 hp).le⟩

/-- Where `Φ₂ > 0`, `Φ₂ < Φ₁`. -/
theorem ms_phi₂_lt_phi₁ (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {p : ℝ}
    (h : 0 < saIndustryProfit D c₂ p) : saIndustryProfit D c₂ p < saIndustryProfit D c₁ p := by
  have h1 := ms_phi_sub D c₁ c₂ p
  have h2 := mul_pos (sub_pos.2 S.cost_lt) (ms_pos_of_phi₂_pos S h).2
  linarith

/-- **Claim** (Tirole, Exercise 6.1, p. 242). With side payments, industry profit is maximised by
letting firm 1 produce everything at `pᵐ(c₁)`: no market-sharing allocation gives a total profit
above `Πᵐ(c₁)`, which `(pᵐ(c₁), 1, 0)` attains. -/
theorem exercise_6_1_contract (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) :
    msProfit D c₁ x.p x.s₁ + msProfit D c₂ x.p x.s₂ ≤ saIndustryProfit D c₁ pm₁ ∧
      msProfit D c₁ pm₁ 1 + msProfit D c₂ pm₁ 0 = saIndustryProfit D c₁ pm₁ := by
  obtain ⟨h1, h2, hs, -⟩ := hx
  refine ⟨?_, by simp [msProfit_eq]⟩
  rw [msProfit_eq, msProfit_eq]
  have hA := S.monopoly₁ x.p
  have hB := S.monopoly₂ x.p
  have hC := ms_phi₂_lt_phi₁ S S.profit₂_pos
  have hD := S.monopoly₁ pm₂
  have e1 := mul_le_mul_of_nonneg_left hA h1
  have e2 := mul_le_mul_of_nonneg_left
    (show saIndustryProfit D c₂ x.p ≤ saIndustryProfit D c₁ pm₁ by linarith) h2
  have e3 : x.s₁ * saIndustryProfit D c₁ pm₁ + x.s₂ * saIndustryProfit D c₁ pm₁ =
      saIndustryProfit D c₁ pm₁ := by rw [← add_mul, hs, one_mul]
  linarith

/-! ### One-variable facts about concave functions -/

/-- The tangent line lies above a differentiable concave function. -/
theorem ms_tangent {f : ℝ → ℝ} {d x : ℝ} (hf : ConcaveOn ℝ Set.univ f) (hd : HasDerivAt f d x)
    (y : ℝ) : f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hf.neg.le_slope_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy hd.neg
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
    simp only [Pi.neg_apply] at h
    linarith
  · simp
  · have h := hf.neg.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) hyx hd.neg
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hyx)] at h
    simp only [Pi.neg_apply] at h
    linarith

/-- The derivative of a concave function is antitone. -/
theorem ms_deriv_anti {f : ℝ → ℝ} {d e x y : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hd : HasDerivAt f d x) (he : HasDerivAt f e y) (hxy : x ≤ y) : e ≤ d := by
  rcases hxy.lt_or_eq with h | rfl
  · have h1 := ms_tangent hf hd y
    have h2 := ms_tangent hf he x
    nlinarith
  · exact le_of_eq (he.unique hd)

/-- At a global maximum the derivative vanishes. -/
theorem ms_deriv_eq_zero_of_max {f : ℝ → ℝ} {d m : ℝ} (hm : ∀ q, f q ≤ f m)
    (hd : HasDerivAt f d m) : d = 0 :=
  IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hm) hd

/-- A concave function with a negative derivative at `p` is past its maximiser. -/
theorem ms_lt_of_deriv_neg {f : ℝ → ℝ} {d m p : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hd : HasDerivAt f d p) (hneg : d < 0) : m < p := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h' | rfl
  · have := ms_tangent hf hd m
    have := hm p
    nlinarith
  · have := ms_deriv_eq_zero_of_max hm hd
    linarith

/-- A concave function with a positive derivative at `p` is before its maximiser. -/
theorem ms_lt_of_deriv_pos {f : ℝ → ℝ} {d m p : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hd : HasDerivAt f d p) (hpos : 0 < d) : p < m := by
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h' | h'
  · have := ms_tangent hf hd m
    have := hm p
    nlinarith
  · subst h'
    have := ms_deriv_eq_zero_of_max hm hd
    linarith

/-- A concave function is nondecreasing to the left of a maximiser. -/
theorem ms_mono_left {f : ℝ → ℝ} {m x y : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hxy : x ≤ y) (hym : y ≤ m) : f x ≤ f y := by
  rcases hxy.lt_or_eq with h | rfl
  · have hxm : 0 < m - x := by linarith
    have ha : 0 ≤ (m - y) / (m - x) := div_nonneg (by linarith) hxm.le
    have hb : 0 ≤ (y - x) / (m - x) := div_nonneg (by linarith) hxm.le
    have hab : (m - y) / (m - x) + (y - x) / (m - x) = 1 := by
      field_simp
      ring
    have h1 := hf.2 (Set.mem_univ x) (Set.mem_univ m) ha hb hab
    have hy : ((m - y) / (m - x)) • x + ((y - x) / (m - x)) • m = y := by
      simp only [smul_eq_mul]
      field_simp [hxm.ne']
      ring
    rw [hy] at h1
    simp only [smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hm x) hb
    have h3 := congrArg (· * f x) hab
    simp only [add_mul, one_mul] at h3
    linarith
  · exact le_rfl

/-- A concave function is nonincreasing to the right of a maximiser. -/
theorem ms_anti_right {f : ℝ → ℝ} {m x y : ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hm : ∀ q, f q ≤ f m) (hmy : m ≤ y) (hyx : y ≤ x) : f x ≤ f y := by
  rcases hyx.lt_or_eq with h | rfl
  · have hxm : 0 < x - m := by linarith
    have ha : 0 ≤ (x - y) / (x - m) := div_nonneg (by linarith) hxm.le
    have hb : 0 ≤ (y - m) / (x - m) := div_nonneg (by linarith) hxm.le
    have hab : (x - y) / (x - m) + (y - m) / (x - m) = 1 := by
      field_simp
      ring
    have h1 := hf.2 (Set.mem_univ m) (Set.mem_univ x) ha hb hab
    have hy : ((x - y) / (x - m)) • m + ((y - m) / (x - m)) • x = y := by
      simp only [smul_eq_mul]
      field_simp [hxm.ne']
      ring
    rw [hy] at h1
    simp only [smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hm x) ha
    have h3 := congrArg (· * f x) hab
    simp only [add_mul, one_mul] at h3
    linarith
  · exact le_rfl

/-! ### Substituting `s₁`: (6.1) as a one-variable problem -/

/-- Every feasible allocation with a positive target has `Φ₂(p) ≥ Π̄²` and gives firm 1 at most
`Φ₁(p)(1 − Π̄²/Φ₂(p))`. -/
theorem ms_feasible_bound (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t) {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) :
    t ≤ saIndustryProfit D c₂ x.p ∧ msProfit D c₁ x.p x.s₁ ≤ msObjective D c₁ c₂ t x.p := by
  obtain ⟨h1, h2, hs, hπ⟩ := hx
  rw [msProfit_eq] at hπ
  have hpos : 0 < saIndustryProfit D c₂ x.p :=
    pos_of_mul_pos_right (lt_of_lt_of_le ht hπ) h2
  have hle : t ≤ saIndustryProfit D c₂ x.p := by nlinarith
  refine ⟨hle, ?_⟩
  have hΦ₁ := ms_phi₂_lt_phi₁ S hpos
  have hdiv : t / saIndustryProfit D c₂ x.p ≤ x.s₂ := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [msProfit_eq]
  unfold msObjective
  have : x.s₁ ≤ 1 - t / saIndustryProfit D c₂ x.p := by linarith
  nlinarith

/-- For `0 ≤ Π̄² ≤ Φ₂(p)` with `Φ₂(p) > 0`, the binding shares `s₂ = Π̄²/Φ₂(p)` are feasible and
give firm 1 exactly `Φ₁(p)(1 − Π̄²/Φ₂(p))`. -/
theorem ms_feasible_of {t p : ℝ} (ht : 0 ≤ t) (hp : t ≤ saIndustryProfit D c₂ p)
    (hpos : 0 < saIndustryProfit D c₂ p) :
    IsMsFeasible D c₂ t ⟨p, 1 - t / saIndustryProfit D c₂ p, t / saIndustryProfit D c₂ p⟩ ∧
      msProfit D c₁ p (1 - t / saIndustryProfit D c₂ p) = msObjective D c₁ c₂ t p := by
  have h1 : t / saIndustryProfit D c₂ p ≤ 1 := (div_le_one hpos).2 hp
  refine ⟨⟨by linarith, div_nonneg ht hpos.le, by ring, ?_⟩, ?_⟩
  · rw [msProfit_eq]
    field_simp
    exact le_rfl
  · rw [msProfit_eq]
    unfold msObjective
    ring

/-- **Equation (6.1)** (Tirole, Exercise 6.1, p. 242, and p. 271). For a positive target `Π̄²`,
an allocation solves (6.1) iff its price maximises `Φ₁(p)(1 − Π̄²/Φ₂(p))` over
`{p : Φ₂(p) ≥ Π̄²}` and the constraint binds: `s₂ = Π̄²/Φ₂(p)`, `s₁ = 1 − s₂`. -/
theorem eq_6_1 (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t) (x : MsAlloc) :
    IsMsEfficient D c₁ c₂ t x ↔
      t ≤ saIndustryProfit D c₂ x.p ∧
        (∀ q, t ≤ saIndustryProfit D c₂ q → msObjective D c₁ c₂ t q ≤ msObjective D c₁ c₂ t x.p) ∧
        x.s₂ = t / saIndustryProfit D c₂ x.p ∧ x.s₁ = 1 - t / saIndustryProfit D c₂ x.p := by
  constructor
  · rintro ⟨hx, hmax⟩
    obtain ⟨hle, hb⟩ := ms_feasible_bound S ht hx
    have hpos : 0 < saIndustryProfit D c₂ x.p := lt_of_lt_of_le ht hle
    have hq : ∀ q, t ≤ saIndustryProfit D c₂ q →
        msObjective D c₁ c₂ t q ≤ msProfit D c₁ x.p x.s₁ := fun q hq => by
      obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) ht.le hq (lt_of_lt_of_le ht hq)
      rw [← he]
      exact hmax _ hf
    have heq : msProfit D c₁ x.p x.s₁ = msObjective D c₁ c₂ t x.p := le_antisymm hb (hq _ hle)
    have hΦ₁ := ms_phi₂_lt_phi₁ S hpos
    rw [msProfit_eq] at heq
    unfold msObjective at heq
    have hs₁ : x.s₁ = 1 - t / saIndustryProfit D c₂ x.p := by
      have := mul_right_cancel₀ (ne_of_gt (lt_trans hpos hΦ₁))
        (heq.trans (mul_comm _ _))
      exact this
    refine ⟨hle, fun q hq' => (hq q hq').trans hb, ?_, hs₁⟩
    have := hx.2.2.1
    linarith
  · rintro ⟨hle, hmax, hs₂, hs₁⟩
    have hpos : 0 < saIndustryProfit D c₂ x.p := lt_of_lt_of_le ht hle
    obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) ht.le hle hpos
    obtain ⟨p, s₁, s₂⟩ := x
    simp only at hs₁ hs₂ hf he hmax hle ⊢
    subst hs₁ hs₂
    refine ⟨hf, fun y hy => ?_⟩
    obtain ⟨hyle, hyb⟩ := ms_feasible_bound S ht hy
    rw [he]
    exact hyb.trans (hmax _ hyle)

/-- On `{Φ₂ > 0}` the objective is `Φ₁(p) − Π̄² − Π̄²(c₂ − c₁)/(p − c₂)`. -/
theorem ms_objective_eq (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t p : ℝ}
    (h : 0 < saIndustryProfit D c₂ p) :
    msObjective D c₁ c₂ t p = saIndustryProfit D c₁ p - t - t * (c₂ - c₁) * (p - c₂)⁻¹ := by
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S h
  have h1 : p - c₂ ≠ 0 := (sub_pos.2 hp).ne'
  unfold msObjective saIndustryProfit
  field_simp
  ring

/-- `p ↦ (p − c)⁻¹` is convex on `(c, ∞)`. -/
theorem ms_inv_convex (c : ℝ) : ConvexOn ℝ (Set.Ioi c) fun p => (p - c)⁻¹ := by
  have h := ((convexOn_zpow (𝕜 := ℝ) (-1)).translate_right (-c))
  refine (h.subset ?_ (convex_Ioi c)).congr ?_
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_Ioi] at hz ⊢
    linarith
  · intro z _
    simp only [Function.comp_apply, zpow_neg, zpow_one]
    ring

/-- **Exercise 6.1 (i)** (Tirole, p. 242; answer p. 271). For a positive target, the objective
`Φ₁(p)(1 − Π̄²/Φ₂(p))` obtained by substituting `s₁` is concave on the feasible prices
`{p : Φ₂(p) ≥ Π̄²}`, and hence quasi-concave there. -/
theorem exercise_6_1_i (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t) :
    ConcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (msObjective D c₁ c₂ t) ∧
      QuasiconcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (msObjective D c₁ c₂ t) := by
  have hF : Convex ℝ {p | t ≤ saIndustryProfit D c₂ p} := by
    simpa using S.concave₂.convex_ge t
  have hsub : {p | t ≤ saIndustryProfit D c₂ p} ⊆ Set.Ioi c₂ := fun p hp =>
    (ms_pos_of_phi₂_pos S (lt_of_lt_of_le ht hp)).1
  have hk : ConvexOn ℝ {p | t ≤ saIndustryProfit D c₂ p}
      (fun p => (t * (c₂ - c₁)) • (p - c₂)⁻¹) :=
    ((ms_inv_convex c₂).subset hsub hF).smul
      (mul_nonneg ht.le (sub_pos.2 S.cost_lt).le)
  have h1 : ConcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (saIndustryProfit D c₁) :=
    S.concave₁.subset (Set.subset_univ _) hF
  have h2 := (h1.sub (convexOn_const t hF)).sub hk
  have h3 : ConcaveOn ℝ {p | t ≤ saIndustryProfit D c₂ p} (msObjective D c₁ c₂ t) := by
    refine h2.congr fun p hp => ?_
    rw [ms_objective_eq S (lt_of_lt_of_le ht hp)]
    simp only [Pi.sub_apply, smul_eq_mul]
  exact ⟨h3, h3.quasiconcaveOn⟩

/-- The derivative of the objective (Tirole, p. 271):
`Φ₁'(1 − Π̄²/Φ₂) + Φ₁Π̄²Φ₂'/Φ₂²`, with `Φᵢ' = D + (p − cᵢ)D'`. -/
theorem ms_objective_hasDerivAt {d p : ℝ} (hD : HasDerivAt D d p) (t : ℝ)
    (hne : saIndustryProfit D c₂ p ≠ 0) :
    HasDerivAt (msObjective D c₁ c₂ t)
      ((D p + (p - c₁) * d) * (1 - t / saIndustryProfit D c₂ p) +
        saIndustryProfit D c₁ p * t * (D p + (p - c₂) * d) / saIndustryProfit D c₂ p ^ 2) p := by
  have h1 := ms_phi_hasDerivAt hD c₁
  have h2 := ms_phi_hasDerivAt hD c₂
  have h3 := ((hasDerivAt_const p t).div h2 hne).const_sub 1
  have h4 := h1.mul h3
  convert h4 using 1
  · funext x
    simp [msObjective]
  · simp only [Pi.div_apply]
    field_simp
    ring

/-- The two printed forms of the first-order condition agree: the book's
`Φ₁'(1 − Π̄²/Φ₂) + Φ₁Π̄²Φ₂'/Φ₂²` equals `[(p − c₁)D' + D] + (c₂ − c₁)Π̄²/(p − c₂)²`. -/
theorem ms_foc_eq {d p t : ℝ} (hD : D p ≠ 0) (hp : p - c₂ ≠ 0) :
    (D p + (p - c₁) * d) * (1 - t / saIndustryProfit D c₂ p) +
        saIndustryProfit D c₁ p * t * (D p + (p - c₂) * d) / saIndustryProfit D c₂ p ^ 2 =
      ((p - c₁) * d + D p) + (c₂ - c₁) * t / (p - c₂) ^ 2 := by
  unfold saIndustryProfit
  field_simp
  ring

/-- `Π¹` at `p = pᵐ(c₂)` is positive for a target below `Πᵐ(c₂)`. -/
theorem ms_objective_pm₂_pos (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ}
    (htm : t < saIndustryProfit D c₂ pm₂) : 0 < msObjective D c₁ c₂ t pm₂ := by
  have hΦ := ms_phi₂_lt_phi₁ S S.profit₂_pos
  unfold msObjective
  have : t / saIndustryProfit D c₂ pm₂ < 1 := (div_lt_one S.profit₂_pos).2 htm
  exact mul_pos (lt_trans S.profit₂_pos hΦ) (by linarith)

/-- For `0 < Π̄² < Πᵐ(c₂)` the constraint `s₂ ≤ 1` is slack at the optimum: `Φ₂(p) > Π̄²`. -/
theorem ms_efficient_interior (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    t < saIndustryProfit D c₂ x.p := by
  obtain ⟨hle, hmax, -, -⟩ := (eq_6_1 S ht x).1 hx
  refine lt_of_le_of_ne hle fun h => ?_
  have h1 := hmax pm₂ htm.le
  have h2 := ms_objective_pm₂_pos (c₁ := c₁) S htm
  unfold msObjective at h1
  rw [← h, div_self ht.ne', sub_self, mul_zero] at h1
  unfold msObjective at h2
  linarith

/-- **Exercise 6.1 (i), first-order condition** (Tirole, p. 242; answer p. 271). For
`0 < Π̄² < Πᵐ(c₂)`, at an efficient allocation
`Φ₁'(p)(1 − Π̄²/Φ₂(p)) + Φ₁(p)Π̄²Φ₂'(p)/Φ₂(p)² = 0`. -/
theorem exercise_6_1_i_foc (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    (D x.p + (x.p - c₁) * D' x.p) * (1 - t / saIndustryProfit D c₂ x.p) +
        saIndustryProfit D c₁ x.p * t * (D x.p + (x.p - c₂) * D' x.p) /
          saIndustryProfit D c₂ x.p ^ 2 = 0 := by
  have hint := ms_efficient_interior S ht htm hx
  obtain ⟨-, hmax, -, -⟩ := (eq_6_1 S ht x).1 hx
  have hU : IsOpen {q | t < saIndustryProfit D c₂ q} :=
    isOpen_lt continuous_const (ms_phi_continuous S c₂)
  have hloc : IsLocalMax (msObjective D c₁ c₂ t) x.p :=
    Filter.eventually_of_mem (hU.mem_nhds hint) fun q hq => hmax q (le_of_lt hq)
  exact hloc.hasDerivAt_eq_zero
    (ms_objective_hasDerivAt (S.hasDeriv x.p) t (lt_trans ht hint).ne')

/-- **Exercise 6.1 (ii)** (Tirole, p. 242). For `0 < Π̄² < Πᵐ(c₂)`, at an efficient allocation
`[(p − c₁)D'(p) + D(p)] + (c₂ − c₁)Π̄²/(p − c₂)² = 0`. -/
theorem exercise_6_1_ii (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    ((x.p - c₁) * D' x.p + D x.p) + (c₂ - c₁) * t / (x.p - c₂) ^ 2 = 0 := by
  have hint := ms_efficient_interior S ht htm hx
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S (lt_trans ht hint)
  rw [← ms_foc_eq hDp.ne' (sub_pos.2 hp).ne']
  exact exercise_6_1_i_foc S ht htm hx

/-- **Claim** (Tirole, p. 271, "because `p₁ᵐ < p₂ᵐ`"; Ch 1). In the setting of Exercise 6.1 the
low-cost monopoly price is strictly below the high-cost one. -/
theorem exercise_6_1_i_pm (S : MsSetting D D' c₁ c₂ pm₁ pm₂) : pm₁ < pm₂ := by
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S S.profit₂_pos
  have h2 := ms_deriv_eq_zero_of_max S.monopoly₂ (ms_phi_hasDerivAt (S.hasDeriv pm₂) c₂)
  have hd : D' pm₂ < 0 := by nlinarith
  refine ms_lt_of_deriv_neg S.concave₁ S.monopoly₁ (ms_phi_hasDerivAt (S.hasDeriv pm₂) c₁) ?_
  nlinarith [S.cost_lt]

/-- **Exercise 6.1 (i), price bounds** (Tirole, p. 242; answer p. 271). For
`0 < Π̄² < Πᵐ(c₂)`, at an efficient allocation `Φ₁'(p) < 0 < Φ₂'(p)` (the derivatives have
opposite signs) and `pᵐ(c₁) < p < pᵐ(c₂)`. -/
theorem exercise_6_1_i_bounds (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    D x.p + (x.p - c₁) * D' x.p < 0 ∧ 0 < D x.p + (x.p - c₂) * D' x.p ∧
      pm₁ < x.p ∧ x.p < pm₂ := by
  have hint := ms_efficient_interior S ht htm hx
  have hpos : 0 < saIndustryProfit D c₂ x.p := lt_trans ht hint
  obtain ⟨hp, -⟩ := ms_pos_of_phi₂_pos S hpos
  have hii := exercise_6_1_ii S ht htm hx
  have hfrac : 0 < (c₂ - c₁) * t / (x.p - c₂) ^ 2 :=
    div_pos (mul_pos (sub_pos.2 S.cost_lt) ht) (pow_pos (sub_pos.2 hp) 2)
  have h1 : D x.p + (x.p - c₁) * D' x.p < 0 := by linarith
  have hfoc := exercise_6_1_i_foc S ht htm hx
  have hslack : 0 < 1 - t / saIndustryProfit D c₂ x.p := by
    have := (div_lt_one hpos).2 hint
    linarith
  have hK : 0 < saIndustryProfit D c₁ x.p * t / saIndustryProfit D c₂ x.p ^ 2 :=
    div_pos (mul_pos (lt_trans hpos (ms_phi₂_lt_phi₁ S hpos)) ht) (pow_pos hpos 2)
  have hA := mul_neg_of_neg_of_pos h1 hslack
  have hre : saIndustryProfit D c₁ x.p * t * (D x.p + (x.p - c₂) * D' x.p) /
      saIndustryProfit D c₂ x.p ^ 2 = saIndustryProfit D c₁ x.p * t /
        saIndustryProfit D c₂ x.p ^ 2 * (D x.p + (x.p - c₂) * D' x.p) := by ring
  rw [hre] at hfoc
  have h2 : 0 < D x.p + (x.p - c₂) * D' x.p :=
    pos_of_mul_pos_right (by linarith) hK.le
  exact ⟨h1, h2,
    ms_lt_of_deriv_neg S.concave₁ S.monopoly₁ (ms_phi_hasDerivAt (S.hasDeriv x.p) c₁) h1,
    ms_lt_of_deriv_pos S.concave₂ S.monopoly₂ (ms_phi_hasDerivAt (S.hasDeriv x.p) c₂) h2⟩

/-- Firm 1 never earns more than its monopoly profit in a market-sharing allocation. -/
theorem ms_profit₁_le_monopoly (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) : msProfit D c₁ x.p x.s₁ ≤ saIndustryProfit D c₁ pm₁ := by
  obtain ⟨h1, h2, hs, -⟩ := hx
  rw [msProfit_eq]
  have hm := S.monopoly₁ x.p
  have h0 := S.monopoly₁.profit_nonneg
  rcases le_or_gt 0 (saIndustryProfit D c₁ x.p) with h | h
  · nlinarith
  · nlinarith

/-- Comparison of objective values used for existence. -/
theorem ms_objective_le_of (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t q r : ℝ} (ht : 0 < t)
    (hq : t ≤ saIndustryProfit D c₂ q) (h1 : saIndustryProfit D c₁ q ≤ saIndustryProfit D c₁ r)
    (h2 : saIndustryProfit D c₂ q ≤ saIndustryProfit D c₂ r) :
    msObjective D c₁ c₂ t q ≤ msObjective D c₁ c₂ t r := by
  have hq0 : 0 < saIndustryProfit D c₂ q := lt_of_lt_of_le ht hq
  have hΦ := ms_phi₂_lt_phi₁ S hq0
  have hf : 0 ≤ 1 - t / saIndustryProfit D c₂ q := by
    have := (div_le_one hq0).2 hq
    linarith
  have hfr : t / saIndustryProfit D c₂ r ≤ t / saIndustryProfit D c₂ q :=
    div_le_div_of_nonneg_left ht.le hq0 h2
  unfold msObjective
  exact mul_le_mul h1 (by linarith) hf (by linarith)

/-- **Exercise 6.1 (i), existence** (Tirole, p. 271, "we do have an optimum"). For every target
`0 ≤ Π̄² ≤ Πᵐ(c₂)` an efficient market-sharing allocation exists. -/
theorem exercise_6_1_i_exists (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 ≤ t)
    (htm : t ≤ saIndustryProfit D c₂ pm₂) : ∃ x, IsMsEfficient D c₁ c₂ t x := by
  rcases ht.lt_or_eq with ht | rfl
  · have hpm := exercise_6_1_i_pm S
    set K := Set.Icc pm₁ pm₂ ∩ {q | t ≤ saIndustryProfit D c₂ q} with hKdef
    have hK : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (ms_phi_continuous S c₂))
    have hne : K.Nonempty := ⟨pm₂, ⟨hpm.le, le_rfl⟩, htm⟩
    have hcont : ContinuousOn (msObjective D c₁ c₂ t) K := by
      have : ContinuousOn
          (fun q => saIndustryProfit D c₁ q * (1 - t / saIndustryProfit D c₂ q)) K :=
        (ms_phi_continuous S c₁).continuousOn.mul (continuousOn_const.sub
          (continuousOn_const.div (ms_phi_continuous S c₂).continuousOn
            fun q hq => (lt_of_lt_of_le ht hq.2).ne'))
      exact this
    obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn hne hcont
    have hmax : ∀ q, t ≤ saIndustryProfit D c₂ q →
        msObjective D c₁ c₂ t q ≤ msObjective D c₁ c₂ t p := by
      intro q hq
      rcases lt_or_ge q pm₁ with h | h
      · have hm₁F : t ≤ saIndustryProfit D c₂ pm₁ :=
          hq.trans (ms_mono_left S.concave₂ S.monopoly₂ h.le hpm.le)
        refine (ms_objective_le_of S ht hq (S.monopoly₁ q)
          (ms_mono_left S.concave₂ S.monopoly₂ h.le hpm.le)).trans ?_
        exact isMaxOn_iff.1 hpmax pm₁ ⟨⟨le_rfl, hpm.le⟩, hm₁F⟩
      rcases le_or_gt q pm₂ with h' | h'
      · exact isMaxOn_iff.1 hpmax q ⟨⟨h, h'⟩, hq⟩
      · refine (ms_objective_le_of S ht hq
          (ms_anti_right S.concave₁ S.monopoly₁ hpm.le h'.le) (S.monopoly₂ q)).trans ?_
        exact isMaxOn_iff.1 hpmax pm₂ ⟨⟨hpm.le, le_rfl⟩, htm⟩
    have hpF : t ≤ saIndustryProfit D c₂ p := hpK.2
    exact ⟨⟨p, 1 - t / saIndustryProfit D c₂ p, t / saIndustryProfit D c₂ p⟩,
      (eq_6_1 S ht _).2 ⟨hpF, hmax, rfl, rfl⟩⟩
  · refine ⟨⟨pm₁, 1, 0⟩, ⟨le_rfl.trans zero_le_one, le_rfl, by norm_num, ?_⟩, fun y hy => ?_⟩
    · simp [msProfit]
    · have := ms_profit₁_le_monopoly S hy
      simpa [msProfit_eq] using this

/-! ### (iii) Comparative statics in the target -/

/-- **Exercise 6.1 (iii), share formula** (Tirole, p. 271). For `0 < Π̄² < Πᵐ(c₂)`, at an
efficient allocation `s₂ = −(p − c₂)Φ₁'(p)/((c₂ − c₁)D(p))`. -/
theorem exercise_6_1_iii_share (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    (htm : t < saIndustryProfit D c₂ pm₂) {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    x.s₂ = -(x.p - c₂) * (D x.p + (x.p - c₁) * D' x.p) / ((c₂ - c₁) * D x.p) := by
  have hint := ms_efficient_interior S ht htm hx
  obtain ⟨hp, hDp⟩ := ms_pos_of_phi₂_pos S (lt_trans ht hint)
  obtain ⟨-, -, hs₂, -⟩ := (eq_6_1 S ht x).1 hx
  have hii := exercise_6_1_ii S ht htm hx
  have hpc : x.p - c₂ ≠ 0 := (sub_pos.2 hp).ne'
  have hc : c₂ - c₁ ≠ 0 := (sub_pos.2 S.cost_lt).ne'
  field_simp at hii
  rw [hs₂]
  unfold saIndustryProfit
  rw [div_eq_div_iff (mul_ne_zero hpc hDp.ne') (mul_ne_zero hc hDp.ne')]
  linear_combination D x.p * hii

/-- **Exercise 6.1 (iii)** (Tirole, p. 242; answer p. 271). As the target `Π̄²` grows within
`(0, Πᵐ(c₂))`, both the efficient price and firm 2's efficient share strictly grow. -/
theorem exercise_6_1_iii (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < saIndustryProfit D c₂ pm₂) {x y : MsAlloc} (hx : IsMsEfficient D c₁ c₂ a x)
    (hy : IsMsEfficient D c₁ c₂ b y) : x.p < y.p ∧ x.s₂ < y.s₂ := by
  have hb0 : 0 < b := ha.trans hab
  have ham : a < saIndustryProfit D c₂ pm₂ := hab.trans hb
  have hix := ms_efficient_interior S ha ham hx
  have hiy := ms_efficient_interior S hb0 hb hy
  obtain ⟨hpx, hDx⟩ := ms_pos_of_phi₂_pos S (lt_trans ha hix)
  obtain ⟨hpy, hDy⟩ := ms_pos_of_phi₂_pos S (lt_trans hb0 hiy)
  have hc := sub_pos.2 S.cost_lt
  have hiix := exercise_6_1_ii S ha ham hx
  have hiiy := exercise_6_1_ii S hb0 hb hy
  have hderx := ms_phi_hasDerivAt (S.hasDeriv x.p) c₁
  have hdery := ms_phi_hasDerivAt (S.hasDeriv y.p) c₁
  have hlt : x.p < y.p := by
    by_contra h
    have hyx : y.p ≤ x.p := not_lt.1 h
    have h1 := ms_deriv_anti S.concave₁ hdery hderx hyx
    have hsq : (y.p - c₂) ^ 2 ≤ (x.p - c₂) ^ 2 :=
      pow_le_pow_left₀ (sub_pos.2 hpy).le (by linarith) 2
    have h2 : (c₂ - c₁) * b / (x.p - c₂) ^ 2 ≤ (c₂ - c₁) * b / (y.p - c₂) ^ 2 :=
      div_le_div_of_nonneg_left (mul_pos hc hb0).le (pow_pos (sub_pos.2 hpy) 2) hsq
    have h3 : (c₂ - c₁) * a / (x.p - c₂) ^ 2 < (c₂ - c₁) * b / (x.p - c₂) ^ 2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hc) (pow_pos (sub_pos.2 hpx) 2)
    linarith
  refine ⟨hlt, ?_⟩
  have hbx := exercise_6_1_i_bounds S ha ham hx
  have hby := exercise_6_1_i_bounds S hb0 hb hy
  have hanti := ms_deriv_anti S.concave₁ hderx hdery hlt.le
  -- demand falls between the two prices
  have hDlt : D y.p < D x.p := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope D D' hlt
      (ms_continuous S).continuousOn fun z _ => S.hasDeriv z
    have hξΦ : 0 < saIndustryProfit D c₂ ξ :=
      lt_of_lt_of_le (lt_trans ha hix)
        (ms_mono_left S.concave₂ S.monopoly₂ hξ.1.le (hξ.2.trans hby.2.2.2).le)
    obtain ⟨hξp, hDξ⟩ := ms_pos_of_phi₂_pos S hξΦ
    have hξd := ms_deriv_anti S.concave₁ hderx (ms_phi_hasDerivAt (S.hasDeriv ξ) c₁) hξ.1.le
    have hD'ξ : D' ξ < 0 := by nlinarith [hbx.1]
    rw [eq_div_iff (sub_pos.2 hlt).ne'] at hslope
    nlinarith [sub_pos.2 hlt]
  rw [exercise_6_1_iii_share S ha ham hx, exercise_6_1_iii_share S hb0 hb hy,
    div_lt_div_iff₀ (mul_pos hc hDx) (mul_pos hc hDy)]
  have hn : (x.p - c₂) * -(D x.p + (x.p - c₁) * D' x.p) <
      (y.p - c₂) * -(D y.p + (y.p - c₁) * D' y.p) := by
    nlinarith [hbx.1, sub_pos.2 hpx]
  have hn0 : 0 < (x.p - c₂) * -(D x.p + (x.p - c₁) * D' x.p) :=
    mul_pos (sub_pos.2 hpx) (by linarith [hbx.1])
  have e1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hDlt hc) hn0
  have e2 := mul_lt_mul_of_pos_right hn (mul_pos hc hDx)
  nlinarith [e1, e2]

/-- **Exercise 6.1 (iii), target zero** (Tirole, p. 271). For `Π̄² = 0`, `(pᵐ(c₁), 1, 0)` is
efficient, and every efficient allocation has `s₁ = 1`, `s₂ = 0` and a monopoly price for `c₁`. -/
theorem exercise_6_1_iii_zero (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    IsMsEfficient D c₁ c₂ 0 ⟨pm₁, 1, 0⟩ ∧
      ∀ x, IsMsEfficient D c₁ c₂ 0 x → x.s₁ = 1 ∧ x.s₂ = 0 ∧ IsSaMonopolyPrice D c₁ x.p := by
  have hA : IsMsEfficient D c₁ c₂ 0 ⟨pm₁, 1, 0⟩ :=
    ⟨⟨zero_le_one, le_rfl, by norm_num, by simp [msProfit]⟩, fun y hy => by
      simpa [msProfit_eq] using ms_profit₁_le_monopoly S hy⟩
  refine ⟨hA, fun x hx => ?_⟩
  have h1 := hx.2 _ hA.1
  have h2 := ms_profit₁_le_monopoly S hx.1
  simp only [msProfit_eq, one_mul] at h1 h2
  obtain ⟨hs₁, hs₂, hs, -⟩ := hx.1
  have hpos : 0 < saIndustryProfit D c₁ pm₁ :=
    lt_of_lt_of_le (lt_trans S.profit₂_pos (ms_phi₂_lt_phi₁ S S.profit₂_pos)) (S.monopoly₁ pm₂)
  have hm := S.monopoly₁ x.p
  have hΦx : 0 < saIndustryProfit D c₁ x.p := by
    by_contra h
    nlinarith
  have hs1 : x.s₁ = 1 := by nlinarith
  refine ⟨hs1, by linarith, fun q => ?_⟩
  rw [hs1, one_mul] at h1
  exact (S.monopoly₁ q).trans h1

/-- **Exercise 6.1 (iii), target `Πᵐ(c₂)`** (Tirole, p. 271). For `Π̄² = Πᵐ(c₂)` every feasible
allocation has `s₂ = 1`, `s₁ = 0` and a monopoly price for `c₂`, and `(pᵐ(c₂), 0, 1)` is
efficient. (The book writes the target as `Π̄ᵐ(c₂)`, a notational slip for `Πᵐ(c₂)`.) -/
theorem exercise_6_1_iii_top (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    IsMsEfficient D c₁ c₂ (saIndustryProfit D c₂ pm₂) ⟨pm₂, 0, 1⟩ ∧
      ∀ x, IsMsFeasible D c₂ (saIndustryProfit D c₂ pm₂) x →
        x.s₂ = 1 ∧ x.s₁ = 0 ∧ IsSaMonopolyPrice D c₂ x.p := by
  have hall : ∀ x, IsMsFeasible D c₂ (saIndustryProfit D c₂ pm₂) x →
      x.s₂ = 1 ∧ x.s₁ = 0 ∧ IsSaMonopolyPrice D c₂ x.p := by
    intro x hx
    obtain ⟨hs₁, hs₂, hs, hπ⟩ := hx
    rw [msProfit_eq] at hπ
    have hm := S.monopoly₂ x.p
    have h0 := S.profit₂_pos
    have hΦ : 0 < saIndustryProfit D c₂ x.p :=
      pos_of_mul_pos_right (lt_of_lt_of_le h0 hπ) hs₂
    have hs2 : x.s₂ = 1 := by nlinarith
    refine ⟨hs2, by linarith, fun q => ?_⟩
    rw [hs2, one_mul] at hπ
    exact (S.monopoly₂ q).trans hπ
  refine ⟨⟨⟨le_rfl, zero_le_one, by norm_num, by simp [msProfit_eq]⟩, fun y hy => ?_⟩, hall⟩
  rw [(hall y hy).2.1]
  simp [msProfit]

/-! ### (iv) The Pareto frontier -/

/-- The values of firm 1's profit over the allocations feasible for the target `tgt`. -/
def msValues (D : ℝ → ℝ) (c₁ c₂ tgt : ℝ) : Set ℝ :=
  {v | ∃ x, IsMsFeasible D c₂ tgt x ∧ msProfit D c₁ x.p x.s₁ = v}

/-- The (constrained) Pareto frontier of Figure 6.7 (Tirole, p. 271): the highest profit of
firm 1 given the target `Π̄²` for firm 2. -/
noncomputable def msFrontier (D : ℝ → ℝ) (c₁ c₂ tgt : ℝ) : ℝ := sSup (msValues D c₁ c₂ tgt)

theorem ms_values_bdd (S : MsSetting D D' c₁ c₂ pm₁ pm₂) (t : ℝ) :
    BddAbove (msValues D c₁ c₂ t) :=
  ⟨saIndustryProfit D c₁ pm₁, by
    rintro v ⟨x, hx, rfl⟩
    exact ms_profit₁_le_monopoly S hx⟩

theorem ms_le_frontier (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) : msProfit D c₁ x.p x.s₁ ≤ msFrontier D c₁ c₂ t :=
  le_csSup (ms_values_bdd S t) ⟨x, hx, rfl⟩

/-- The frontier is attained by every efficient allocation. -/
theorem ms_frontier_eq {t : ℝ} {x : MsAlloc}
    (hx : IsMsEfficient D c₁ c₂ t x) : msFrontier D c₁ c₂ t = msProfit D c₁ x.p x.s₁ := by
  have hg : IsGreatest (msValues D c₁ c₂ t) (msProfit D c₁ x.p x.s₁) :=
    ⟨⟨x, hx.1, rfl⟩, by
      rintro v ⟨y, hy, rfl⟩
      exact hx.2 y hy⟩
  exact hg.csSup_eq

/-- A feasible allocation attaining the frontier is efficient. -/
theorem ms_efficient_of_frontier (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} {x : MsAlloc}
    (hx : IsMsFeasible D c₂ t x) (h : msProfit D c₁ x.p x.s₁ = msFrontier D c₁ c₂ t) :
    IsMsEfficient D c₁ c₂ t x :=
  ⟨hx, fun _ hy => h ▸ ms_le_frontier S hy⟩

/-- Every price with `Φ₂(p) > 0` gives an affine minorant `Φ₁(p)(1 − t/Φ₂(p))` of the frontier
on `[0, Πᵐ(c₂)]`. -/
theorem ms_line_le_frontier (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t p : ℝ} (ht : 0 ≤ t)
    (htm : t ≤ saIndustryProfit D c₂ pm₂) (hp : 0 < saIndustryProfit D c₂ p) :
    saIndustryProfit D c₁ p * (1 - t / saIndustryProfit D c₂ p) ≤ msFrontier D c₁ c₂ t := by
  rcases le_or_gt t (saIndustryProfit D c₂ p) with h | h
  · obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) ht h hp
    have := ms_le_frontier S hf
    rw [he] at this
    exact this
  · have hΦ := ms_phi₂_lt_phi₁ S hp
    have h1 : 1 < t / saIndustryProfit D c₂ p := (one_lt_div hp).2 h
    have hB : IsMsFeasible D c₂ t ⟨pm₂, 0, 1⟩ :=
      ⟨le_rfl, zero_le_one, by norm_num, by simpa [msProfit_eq] using htm⟩
    have h0 := ms_le_frontier (c₁ := c₁) S hB
    simp only [msProfit_eq, zero_mul] at h0
    nlinarith

/-- The frontier at a positive target equals the objective at any efficient price. -/
theorem ms_frontier_eq_objective (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) :
    msFrontier D c₁ c₂ t = msObjective D c₁ c₂ t x.p := by
  obtain ⟨hle, -, -, hs₁⟩ := (eq_6_1 S ht x).1 hx
  rw [ms_frontier_eq hx, hs₁]
  exact (ms_feasible_of ht.le hle (lt_of_lt_of_le ht hle)).2

theorem ms_frontier_strict_aux (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {x₀ x₁ a b : ℝ}
    (h0 : 0 ≤ x₀) (hlt : x₀ < x₁) (h1 : x₁ ≤ saIndustryProfit D c₂ pm₂) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) :
    msFrontier D c₁ c₂ (a * x₀ + b * x₁) <
      a * msFrontier D c₁ c₂ x₀ + b * msFrontier D c₁ c₂ x₁ := by
  obtain rfl : b = 1 - a := by linarith
  set t := a * x₀ + (1 - a) * x₁ with htdef
  have htx₀ : x₀ < t := by nlinarith
  have htx₁ : t < x₁ := by nlinarith
  have ht : 0 < t := by linarith
  have htm : t < saIndustryProfit D c₂ pm₂ := by linarith
  obtain ⟨z, hz⟩ := exercise_6_1_i_exists S ht.le htm.le
  have hint := ms_efficient_interior S ht htm hz
  have hpos : 0 < saIndustryProfit D c₂ z.p := lt_trans ht hint
  obtain ⟨hp, -⟩ := ms_pos_of_phi₂_pos S hpos
  have hV : msFrontier D c₁ c₂ t =
      saIndustryProfit D c₁ z.p * (1 - t / saIndustryProfit D c₂ z.p) :=
    ms_frontier_eq_objective S ht hz
  have hL₁ := ms_line_le_frontier (c₁ := c₁) S (h0.trans hlt.le) h1 hpos
  have hL₀ := ms_line_le_frontier (c₁ := c₁) S h0 (hlt.le.trans h1) hpos
  have hii := exercise_6_1_ii S ht htm hz
  have hstrict : saIndustryProfit D c₁ z.p * (1 - x₀ / saIndustryProfit D c₂ z.p) <
      msFrontier D c₁ c₂ x₀ := by
    refine lt_of_le_of_ne hL₀ fun heq => ?_
    obtain ⟨hf, he⟩ := ms_feasible_of (c₁ := c₁) h0 (htx₀.trans hint).le hpos
    have heff := ms_efficient_of_frontier S hf (he.trans (by rw [msObjective]; exact heq))
    rcases h0.lt_or_eq with hx₀ | hx₀
    · have hii₀ := exercise_6_1_ii S hx₀ (htx₀.trans htm) heff
      simp only at hii₀
      have hq : 0 < (z.p - c₂) ^ 2 := pow_pos (sub_pos.2 hp) 2
      have he2 : (c₂ - c₁) * t / (z.p - c₂) ^ 2 = (c₂ - c₁) * x₀ / (z.p - c₂) ^ 2 := by
        linarith
      rw [div_left_inj' hq.ne'] at he2
      have := mul_left_cancel₀ (sub_pos.2 S.cost_lt).ne' he2
      linarith
    · subst hx₀
      have hmono := ((exercise_6_1_iii_zero S).2 _ heff).2.2
      have hd := ms_deriv_eq_zero_of_max hmono (ms_phi_hasDerivAt (S.hasDeriv z.p) c₁)
      have hfrac : 0 < (c₂ - c₁) * t / (z.p - c₂) ^ 2 :=
        div_pos (mul_pos (sub_pos.2 S.cost_lt) ht) (pow_pos (sub_pos.2 hp) 2)
      linarith
  have hlin : saIndustryProfit D c₁ z.p * (1 - t / saIndustryProfit D c₂ z.p) =
      a * (saIndustryProfit D c₁ z.p * (1 - x₀ / saIndustryProfit D c₂ z.p)) +
        (1 - a) * (saIndustryProfit D c₁ z.p * (1 - x₁ / saIndustryProfit D c₂ z.p)) := by
    rw [htdef]
    ring
  have ha1 : 0 < 1 - a := hb
  rw [hV, hlin]
  nlinarith [mul_lt_mul_of_pos_left hstrict ha, mul_le_mul_of_nonneg_left hL₁ ha1.le]

/-- **Exercise 6.1 (iv)** (Tirole, p. 242; answer p. 271). The (constrained) Pareto frontier
`Π̄² ↦ max Π¹` is strictly convex on `[0, Πᵐ(c₂)]`. -/
theorem exercise_6_1_iv (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    StrictConvexOn ℝ (Set.Icc 0 (saIndustryProfit D c₂ pm₂)) (msFrontier D c₁ c₂) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases hxy.lt_or_gt with h | h
  · exact ms_frontier_strict_aux S hx.1 h hy.2 ha hb hab
  · have := ms_frontier_strict_aux (c₁ := c₁) S hy.1 h hx.2 hb ha (by linarith)
    have e : a * x + b * y = b * y + a * x := by ring
    rw [e]
    linarith

/-- The frontier is convex (Tirole, p. 242, (iv) as printed). -/
theorem exercise_6_1_iv_convex (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    ConvexOn ℝ (Set.Icc 0 (saIndustryProfit D c₂ pm₂)) (msFrontier D c₁ c₂) :=
  (exercise_6_1_iv S).convexOn

/-- **Exercise 6.1 (iv), envelope** (Tirole, p. 271, "`dΠ¹/dΠ̄² = −Φ₁(p)/Φ₂(p)`"). At a
positive target, the line through the frontier with slope `−Φ₁(p)/Φ₂(p)` (at an efficient
price `p`) supports the frontier from below on `[0, Πᵐ(c₂)]`. -/
theorem exercise_6_1_iv_envelope (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {t : ℝ} (ht : 0 < t)
    {x : MsAlloc} (hx : IsMsEfficient D c₁ c₂ t x) {t' : ℝ} (ht' : 0 ≤ t')
    (ht'm : t' ≤ saIndustryProfit D c₂ pm₂) :
    msFrontier D c₁ c₂ t -
        saIndustryProfit D c₁ x.p / saIndustryProfit D c₂ x.p * (t' - t) ≤
      msFrontier D c₁ c₂ t' := by
  obtain ⟨hle, -, -, -⟩ := (eq_6_1 S ht x).1 hx
  have hpos : 0 < saIndustryProfit D c₂ x.p := lt_of_lt_of_le ht hle
  have hL := ms_line_le_frontier (c₁ := c₁) S ht' ht'm hpos
  rw [ms_frontier_eq_objective S ht hx]
  unfold msObjective
  calc _ = saIndustryProfit D c₁ x.p * (1 - t' / saIndustryProfit D c₂ x.p) := by
        field_simp
        ring
    _ ≤ _ := hL

/-- **Exercise 6.1 (iv), second derivative** (Tirole, p. 271, "`d²Π¹/dΠ̄²² > 0`"). The
envelope slope `−Φ₁(p)/Φ₂(p)` at the efficient price strictly increases with the target in
`(0, Πᵐ(c₂))`. -/
theorem exercise_6_1_iv_slope (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < saIndustryProfit D c₂ pm₂) {x y : MsAlloc}
    (hx : IsMsEfficient D c₁ c₂ a x) (hy : IsMsEfficient D c₁ c₂ b y) :
    -(saIndustryProfit D c₁ x.p / saIndustryProfit D c₂ x.p) <
      -(saIndustryProfit D c₁ y.p / saIndustryProfit D c₂ y.p) := by
  have hlt := (exercise_6_1_iii S ha hab hb hx hy).1
  have hix := ms_efficient_interior S ha (hab.trans hb) hx
  have hiy := ms_efficient_interior S (ha.trans hab) hb hy
  obtain ⟨hpx, hDx⟩ := ms_pos_of_phi₂_pos S (lt_trans ha hix)
  obtain ⟨hpy, hDy⟩ := ms_pos_of_phi₂_pos S (lt_trans (ha.trans hab) hiy)
  rw [neg_lt_neg_iff]
  unfold saIndustryProfit
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.2 hpy) hDy) (mul_pos (sub_pos.2 hpx) hDx)]
  have hc := sub_pos.2 S.cost_lt
  have key : (y.p - c₁) * (x.p - c₂) < (x.p - c₁) * (y.p - c₂) := by
    nlinarith [mul_pos hc (sub_pos.2 hlt)]
  have := mul_lt_mul_of_pos_right key (mul_pos hDx hDy)
  nlinarith [this]

/-- **Figure 6.7** (Tirole, p. 271). The frontier runs from `A = (0, Πᵐ(c₁))` to
`B = (Πᵐ(c₂), 0)`, is strictly decreasing, and lies strictly below the chord `AB` at interior
targets; along it the price and firm 2's share increase (`exercise_6_1_iii`). -/
theorem figure_6_7 (S : MsSetting D D' c₁ c₂ pm₁ pm₂) :
    msFrontier D c₁ c₂ 0 = saIndustryProfit D c₁ pm₁ ∧
      msFrontier D c₁ c₂ (saIndustryProfit D c₂ pm₂) = 0 ∧
      StrictAntiOn (msFrontier D c₁ c₂) (Set.Icc 0 (saIndustryProfit D c₂ pm₂)) ∧
      ∀ t, 0 < t → t < saIndustryProfit D c₂ pm₂ →
        msFrontier D c₁ c₂ t <
          (1 - t / saIndustryProfit D c₂ pm₂) * saIndustryProfit D c₁ pm₁ := by
  have hA : msFrontier D c₁ c₂ 0 = saIndustryProfit D c₁ pm₁ := by
    rw [ms_frontier_eq (exercise_6_1_iii_zero S).1, msProfit_eq, one_mul]
  have hB : msFrontier D c₁ c₂ (saIndustryProfit D c₂ pm₂) = 0 := by
    rw [ms_frontier_eq (exercise_6_1_iii_top S).1]
    simp [msProfit]
  have h0 := S.profit₂_pos
  refine ⟨hA, hB, fun a ha b hb hab => ?_, fun t ht htm => ?_⟩
  · have hb0 : 0 < b := lt_of_le_of_lt ha.1 hab
    obtain ⟨y, hy⟩ := exercise_6_1_i_exists S hb0.le hb.2
    obtain ⟨hle, -, -, -⟩ := (eq_6_1 S hb0 y).1 hy
    have hpos : 0 < saIndustryProfit D c₂ y.p := lt_of_lt_of_le hb0 hle
    have hΦ := ms_phi₂_lt_phi₁ S hpos
    have hL := ms_line_le_frontier (c₁ := c₁) S ha.1 (hab.le.trans hb.2) hpos
    rw [ms_frontier_eq_objective S hb0 hy]
    unfold msObjective
    have : a / saIndustryProfit D c₂ y.p < b / saIndustryProfit D c₂ y.p :=
      div_lt_div_of_pos_right hab hpos
    nlinarith
  · set lam := t / saIndustryProfit D c₂ pm₂ with hlam
    have hl0 : 0 < lam := div_pos ht h0
    have hl1 : lam < 1 := (div_lt_one h0).2 htm
    have hx0 : (0 : ℝ) ∈ Set.Icc 0 (saIndustryProfit D c₂ pm₂) := ⟨le_rfl, h0.le⟩
    have hy0 : saIndustryProfit D c₂ pm₂ ∈ Set.Icc 0 (saIndustryProfit D c₂ pm₂) :=
      ⟨h0.le, le_rfl⟩
    have hl' : 0 < 1 - lam := by linarith
    have h := (exercise_6_1_iv (c₁ := c₁) S).2 hx0 hy0 h0.ne hl' hl0 (by ring)
    have ht' : (1 - lam) • (0 : ℝ) + lam • saIndustryProfit D c₂ pm₂ = t := by
      simp only [smul_eq_mul, mul_zero, zero_add, hlam]
      field_simp
    rw [ht', hA, hB] at h
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    exact h

/-- **Claim** (Tirole, p. 271, parenthetical on Schmalensee 1987). If the low-cost firm's
monopoly price is below its rival's marginal cost, the low-cost firm cannot gain from colluding:
no market-sharing allocation gives it more than `Πᵐ(c₁)`, which it earns by charging
`pᵐ(c₁)` in Bertrand competition against any rival price `p₂ ≥ c₂`. -/
theorem exercise_6_1_iv_drastic (S : MsSetting D D' c₁ c₂ pm₁ pm₂) (hlt : pm₁ < c₂) :
    (∀ t x, IsMsFeasible D c₂ t x → msProfit D c₁ x.p x.s₁ ≤ saIndustryProfit D c₁ pm₁) ∧
      ∀ p₂, c₂ ≤ p₂ → mbProfit D c₁ pm₁ p₂ = saIndustryProfit D c₁ pm₁ := by
  refine ⟨fun t x hx => ms_profit₁_le_monopoly S hx, fun p₂ hp₂ => ?_⟩
  have h : pm₁ < p₂ := lt_of_lt_of_le hlt hp₂
  simp [mbProfit, h, saIndustryProfit]

/-! ### (v) Randomisation beats deterministic market sharing -/

/-- **Exercise 6.1 (v)** (Tirole, p. 242; answer pp. 271-272). Tossing a coin that makes firm 1
the monopolist (`(pᵐ(c₁), 1, 0)`) with probability `λ` and firm 2 (`(pᵐ(c₂), 0, 1)`) with
probability `1 − λ`, `0 < λ < 1`, gives firm 2 the expected profit `Π̄² = (1 − λ)Πᵐ(c₂)` and
firm 1 the expected profit `λΠᵐ(c₁)` (the chord `AB`), strictly more than any deterministic
market-sharing allocation meeting the same target. -/
theorem exercise_6_1_v (S : MsSetting D D' c₁ c₂ pm₁ pm₂) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) :
    lam * msProfit D c₂ pm₁ 0 + (1 - lam) * msProfit D c₂ pm₂ 1 =
        (1 - lam) * saIndustryProfit D c₂ pm₂ ∧
      lam * msProfit D c₁ pm₁ 1 + (1 - lam) * msProfit D c₁ pm₂ 0 =
        lam * saIndustryProfit D c₁ pm₁ ∧
      ∀ x, IsMsFeasible D c₂ ((1 - lam) * saIndustryProfit D c₂ pm₂) x →
        msProfit D c₁ x.p x.s₁ < lam * saIndustryProfit D c₁ pm₁ := by
  refine ⟨by simp [msProfit_eq], by simp [msProfit_eq], fun x hx => ?_⟩
  have h0 := S.profit₂_pos
  obtain ⟨hA, hB, -, hchord⟩ := figure_6_7 S
  have ht : 0 < (1 - lam) * saIndustryProfit D c₂ pm₂ := mul_pos (by linarith) h0
  have htm : (1 - lam) * saIndustryProfit D c₂ pm₂ < saIndustryProfit D c₂ pm₂ := by nlinarith
  have h := hchord _ ht htm
  have hr : 1 - (1 - lam) * saIndustryProfit D c₂ pm₂ / saIndustryProfit D c₂ pm₂ = lam := by
    field_simp
    ring
  rw [hr] at h
  have := ms_le_frontier S hx
  linarith

/-! ### (vi) Different prices under efficient rationing -/

/-- An allocation in which prices may differ (Tirole, Exercise 6.1 (vi), p. 242): firm `i`
charges `pᵢ` and sells `qᵢ`. -/
structure ErAlloc where
  /-- Firm 1's price. -/
  p₁ : ℝ
  /-- Firm 1's sales. -/
  q₁ : ℝ
  /-- Firm 2's price. -/
  p₂ : ℝ
  /-- Firm 2's sales. -/
  q₂ : ℝ

/-- Feasibility under efficient rationing (Ch 5, `effResid`): the low-price firm sells at most
demand at its price, the high-price firm at most the residual demand `max(D(p) − q, 0)`, and at a
common price total sales are at most demand. -/
def IsErFeasible (D : ℝ → ℝ) (x : ErAlloc) : Prop :=
  0 ≤ x.q₁ ∧ 0 ≤ x.q₂ ∧
    (x.p₁ < x.p₂ → x.q₁ ≤ D x.p₁ ∧ x.q₂ ≤ effResid D x.q₁ x.p₂) ∧
    (x.p₂ < x.p₁ → x.q₂ ≤ D x.p₂ ∧ x.q₁ ≤ effResid D x.q₂ x.p₁) ∧
    (x.p₁ = x.p₂ → x.q₁ + x.q₂ ≤ D x.p₁)

/-- Profit `(p − c)q`. -/
def erProfit (c p q : ℝ) : ℝ := (p - c) * q

/-- Pareto efficiency among deterministic allocations under efficient rationing. -/
def IsErParetoEfficient (D : ℝ → ℝ) (c₁ c₂ : ℝ) (x : ErAlloc) : Prop :=
  IsErFeasible D x ∧ ¬ ∃ y, IsErFeasible D y ∧
    erProfit c₁ x.p₁ x.q₁ ≤ erProfit c₁ y.p₁ y.q₁ ∧ erProfit c₂ x.p₂ x.q₂ ≤ erProfit c₂ y.p₂ y.q₂ ∧
    (erProfit c₁ x.p₁ x.q₁ < erProfit c₁ y.p₁ y.q₁ ∨ erProfit c₂ x.p₂ x.q₂ < erProfit c₂ y.p₂ y.q₂)

/-- **Exercise 6.1 (vi), the improvement** (Tirole, p. 272). If the low-price firm sells
`ql > 0` at `pl < ph` and the high-price firm sells `qh > 0` out of the residual demand
`D(ph) − ql`, the low-price firm can raise its price to some `p' ∈ (pl, ph)`, still sell `ql`
(and leave the rival's residual demand unchanged), and strictly gain. -/
theorem exercise_6_1_vi_raise {D : ℝ → ℝ} {pl ph ql qh c : ℝ} (hD : ContinuousAt D ph)
    (hlt : pl < ph) (hql : 0 < ql) (hqh : 0 < qh) (hres : qh ≤ effResid D ql ph) :
    ∃ p', pl < p' ∧ p' < ph ∧ ql ≤ D p' ∧ erProfit c pl ql < erProfit c p' ql := by
  have hgt : ql < D ph := by
    unfold effResid at hres
    rcases le_max_iff.1 hres with h | h <;> linarith
  have hev : ∀ᶠ p in nhds ph, ql < D p := hD.eventually (lt_mem_nhds hgt)
  have hI : ∀ᶠ p in nhdsWithin ph (Set.Iio ph), p ∈ Set.Ioo pl ph := Ioo_mem_nhdsLT hlt
  obtain ⟨p, hp, hpI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hI).exists
  refine ⟨p, hpI.1, hpI.2, hp.le, ?_⟩
  unfold erProfit
  nlinarith [hpI.1]

/-- **Exercise 6.1 (vi)** (Tirole, p. 242; answer p. 272). With `D` continuous, under efficient
rationing a Pareto-efficient deterministic allocation in which both firms sell charges identical
prices. -/
theorem exercise_6_1_vi {D : ℝ → ℝ} {c₁ c₂ : ℝ} (hD : Continuous D) {x : ErAlloc}
    (hx : IsErParetoEfficient D c₁ c₂ x) (hq₁ : 0 < x.q₁) (hq₂ : 0 < x.q₂) : x.p₁ = x.p₂ := by
  obtain ⟨hf, hnot⟩ := hx
  obtain ⟨h1, h2, hlt, hgt, -⟩ := hf
  rcases lt_trichotomy x.p₁ x.p₂ with h | h | h
  · obtain ⟨hd, hr⟩ := hlt h
    obtain ⟨p', hp1, hp2, hpd, hgain⟩ :=
      exercise_6_1_vi_raise (c := c₁) hD.continuousAt h hq₁ hq₂ hr
    refine absurd ⟨⟨p', x.q₁, x.p₂, x.q₂⟩, ⟨h1, h2, fun _ => ⟨hpd, hr⟩,
      fun h' => absurd h' (not_lt.2 hp2.le), fun h' => absurd h' hp2.ne⟩,
      hgain.le, le_rfl, Or.inl hgain⟩ hnot
  · exact h
  · obtain ⟨hd, hr⟩ := hgt h
    obtain ⟨p', hp1, hp2, hpd, hgain⟩ :=
      exercise_6_1_vi_raise (c := c₂) hD.continuousAt h hq₂ hq₁ hr
    refine absurd ⟨⟨x.p₁, x.q₁, p', x.q₂⟩, ⟨h1, h2, fun h' => absurd h' (not_lt.2 hp2.le),
      fun _ => ⟨hpd, hr⟩, fun h' => absurd h'.symm hp2.ne⟩,
      le_rfl, hgain.le, Or.inr hgain⟩ hnot

/-! ### Concrete instances -/

/-- The linear demand `D(p) = 1 − p`. -/
def msLinDemand (p : ℝ) : ℝ := 1 - p

theorem msLin_concave (c : ℝ) : ConcaveOn ℝ Set.univ (saIndustryProfit msLinDemand c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [saIndustryProfit, msLinDemand, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

theorem msLin_monopoly (c : ℝ) : IsSaMonopolyPrice msLinDemand c ((1 + c) / 2) := by
  intro p
  simp only [saIndustryProfit, msLinDemand]
  nlinarith [sq_nonneg (p - (1 + c) / 2)]

/-- The hypotheses of Exercise 6.1 hold for `D(p) = 1 − p`, `c₁ = 0`, `c₂ = 1/2`,
`pᵐ(c₁) = 1/2`, `pᵐ(c₂) = 3/4`. -/
theorem msSetting_linear :
    MsSetting msLinDemand (fun _ => -1) 0 (1 / 2) (1 / 2) (3 / 4) where
  cost_lt := by norm_num
  hasDeriv p := (hasDerivAt_id p).const_sub 1
  concave₁ := msLin_concave 0
  concave₂ := msLin_concave (1 / 2)
  demand_nonneg p hp := by
    simp only [msLinDemand]
    linarith
  monopoly₁ := by simpa using msLin_monopoly 0
  monopoly₂ := by
    have h := msLin_monopoly (1 / 2)
    norm_num at h
    exact h
  profit₂_pos := by norm_num [saIndustryProfit, msLinDemand]

/-- An instance of the drastic case `pᵐ(c₁) < c₂`: `D(p) = 1 − p`, `c₁ = 0`, `c₂ = 3/5`,
`pᵐ(c₂) = 4/5`. -/
theorem msSetting_linear_drastic :
    MsSetting msLinDemand (fun _ => -1) 0 (3 / 5) (1 / 2) (4 / 5) ∧ (1 / 2 : ℝ) < 3 / 5 := by
  refine ⟨⟨by norm_num, fun p => (hasDerivAt_id p).const_sub 1,
    msLin_concave 0, msLin_concave (3 / 5), fun p hp => ?_, by simpa using msLin_monopoly 0,
    ?_, by norm_num [saIndustryProfit, msLinDemand]⟩, by norm_num⟩
  · simp only [msLinDemand]
    linarith
  · have h := msLin_monopoly (3 / 5)
    norm_num at h
    exact h

/-- An instance for (vi): with `D(p) = 1 − p` and zero costs, equal prices `1/2` and equal
sales `1/4` form a Pareto-efficient allocation in which both firms sell. -/
theorem msLin_pareto_instance :
    IsErParetoEfficient msLinDemand 0 0 ⟨1 / 2, 1 / 4, 1 / 2, 1 / 4⟩ := by
  refine ⟨⟨by norm_num, by norm_num, fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _), fun _ => by norm_num [msLinDemand]⟩, ?_⟩
  rintro ⟨⟨p₁, q₁, p₂, q₂⟩, ⟨h1, h2, hlt, hgt, heq⟩, hA, hB, hC⟩
  simp only [erProfit, sub_zero] at hA hB hC hlt hgt heq h1 h2
  -- total profit never exceeds the monopoly revenue `1/4`
  have htot : p₁ * q₁ + p₂ * q₂ ≤ 1 / 4 := by
    rcases lt_trichotomy p₁ p₂ with h | h | h
    · obtain ⟨hd, hr⟩ := hlt h
      unfold effResid msLinDemand at hr
      unfold msLinDemand at hd
      rcases le_max_iff.1 hr with hr | hr
      · nlinarith [sq_nonneg (p₂ - 1 / 2), sq_nonneg (p₁ - 1 / 2)]
      · nlinarith [sq_nonneg (p₁ - 1 / 2)]
    · subst h
      have := heq rfl
      unfold msLinDemand at this
      rcases le_or_gt 0 p₁ with hp | hp
      · nlinarith [mul_le_mul_of_nonneg_left this hp, sq_nonneg (p₁ - 1 / 2)]
      · nlinarith [mul_nonneg h1 (neg_nonneg.2 hp.le), mul_nonneg h2 (neg_nonneg.2 hp.le)]
    · obtain ⟨hd, hr⟩ := hgt h
      unfold effResid msLinDemand at hr
      unfold msLinDemand at hd
      rcases le_max_iff.1 hr with hr | hr
      · nlinarith [sq_nonneg (p₁ - 1 / 2), sq_nonneg (p₂ - 1 / 2)]
      · nlinarith [sq_nonneg (p₂ - 1 / 2)]
  rcases hC with hC | hC <;> norm_num at hA hB hC <;> linarith

end TIO.DynamicPriceCompetition
